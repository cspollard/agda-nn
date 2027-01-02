# agda-nn build.
#
# Libraries: agda-reals is the submodule lib/agda-reals (pinned), found
# through a project-local libraries file, not ~/.agda/libraries; the
# stdlib and agda-categories entries are copied from there.  Nothing here
# imports agda-categories, but agda-reals.agda-lib depends on it, and Agda
# refuses to load a library with an unregistered dependency.
LIBS := $(CURDIR)/build/libraries
REALS := lib/agda-reals/agda-reals.agda-lib
# qbs, for the statistical library stats/ only (agda-nn-stats.agda-lib).
# Its own submodule lib/agda-reals stays empty: the one above is used.
QBS := lib/qbs/qbs.agda-lib
# agda-build, which `make check` uses (agda-build.conf).  The other targets
# still use scripts/check-each.py.
AGDA_BUILD := lib/agda-build/bootstrap.sh

# Type-checking must fit in 2 GB of heap; each module should check in
# under a minute (check-each.py lists those that do not).
AGDA := agda --library-file=$(LIBS) +RTS -M2G -c -RTS
# One Agda process per module: a single process checking the tree from
# cold keeps every module's memory and can exceed the cap.
CHECK := python3 scripts/check-each.py

$(LIBS): $(HOME)/.agda/libraries $(REALS)
	@mkdir -p $(dir $@)
	@grep -E '(standard-library|agda-categories)\.agda-lib' $(HOME)/.agda/libraries > $@
	@echo $(CURDIR)/$(REALS) >> $@

$(REALS):
	git submodule update --init lib/agda-reals

$(QBS):
	git submodule update --init lib/qbs

$(AGDA_BUILD):
	git submodule update --init lib/agda-build

.PHONY: check check-stats goals live live-stop html profile layout style upstream docs-check test-harness clean

check: $(AGDA_BUILD)
	bin=$$($(AGDA_BUILD)) && $$bin setup && $$bin check

# The statistical library, with the part of qbs that it imports.
check-stats: $(LIBS) $(QBS)
	$(CHECK) $$(find stats/Stats -name '*.agda' -o -name '*.lagda.md' | sort) -- $(AGDA)

# The goals: stats/Goals.agda, the one module that may contain postulates.  It
# proves the main goals from the open parts, so it says whether the plan is
# complete.  The parts left are listed last.
goals: $(LIBS) $(QBS)
	$(CHECK) stats/Goals.agda -- $(AGDA)
	@python3 -I scripts/open-goals.py stats/Goals.agda

# One module, in an Agda process that stays alive between calls: for the
# edits in between, not in place of the two targets above.
#   make -s live F=stats/Stats/Guide.lagda.md [T=seconds]
T ?= 100
live: $(LIBS) $(QBS)
	@python3 -I scripts/live.py --timeout $(T) $(F) -- $(AGDA)

live-stop:
	@python3 -I scripts/live.py --stop

# The site, in build/html: the landing page docs/index.md, the guide
# (stats/Stats/Guide.lagda.md), and every module as a clickable page.  The
# modules are checked first, one process per module; then one process per
# root writes the pages.  The statistical library has several roots, as one
# process has no room for all of it.
STATS_ROOTS := Stats/Everything.agda Stats/EverythingTraining.agda Stats/EverythingLikelihood.agda Stats/Guide.lagda.md
PANDOC ?= pandoc
HTML := $(CURDIR)/build/html
PAGES := $(AGDA) --html --html-highlight=auto --html-dir=$(HTML)
RENDER := $(PANDOC) --standalone -f markdown -t html5 --css Agda.css --css guide.css

html: $(LIBS) $(QBS)
	@command -v $(PANDOC) >/dev/null || { echo "make html: pandoc not found (it renders the guide); install it or set PANDOC=..." >&2; exit 1; }
	$(CHECK) src/AgdaNN/Everything.agda $(STATS_ROOTS:%=stats/%) -- $(AGDA)
	rm -rf $(HTML)
	$(PAGES) src/AgdaNN/Everything.agda
	cd stats && for f in $(STATS_ROOTS); do $(PAGES) $$f || exit 1; done
	$(RENDER) --metadata pagetitle="PAIRS in Agda" -o $(HTML)/Stats.Guide.html $(HTML)/Stats.Guide.md
	$(RENDER) --metadata pagetitle="agda-nn" -o $(HTML)/index.html docs/index.md
	cp scripts/guide.css $(HTML)/guide.css
	python3 -I scripts/guide-links.py $(HTML)/Stats.Guide.html
	python3 -I scripts/guide-links.py $(HTML)/index.html
	rm $(HTML)/Stats.Guide.md

# Per-module type-checking times, this library from scratch.  Only for a
# new baseline: `make check` times each module that it checks.
profile: $(LIBS)
	rm -rf _build
	$(CHECK) src/AgdaNN/Everything.agda -- $(AGDA)

# What the modules may import, and that AgdaNN.Everything has them all.
layout: $(REALS)
	python3 -I test/layout.py

# The agda-reals upstream ledger (UPSTREAM.md) against src/Upstream.
upstream: $(REALS)
	python3 test/upstream.py

# No `with`, `rewrite`, `instance`, `postulate` or holes, and all --safe.
style:
	python3 -I test/style.py

# The documents' links, module names and make targets, the layout, the style
# rules and the upstream ledger.  Seconds, no Agda; .githooks/pre-commit runs it.
docs-check: layout style upstream
	python3 -I test/docs_check.py

# The checks reject what they should.
test-harness:
	python3 -I test/docs_check_test.py
	python3 -I test/layout_test.py
	python3 -I test/style_test.py
	python3 -I test/guide_links_test.py
	python3 -I test/check_each_test.py
	python3 -I test/live_test.py

clean:
	rm -rf build _build stats/_build
