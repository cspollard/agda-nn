# Style and engineering guidelines

These rules apply to every change, by people or by agents. They are
binding: a change that breaks one is not finished. They are agda-mlir's
rules, cut down to what applies to this library.

## Design

- **Networks are mathematical objects.** A network here is a function
  over an abstract field, given by its weights. The programs of the same
  shape, and the proofs that they compute the same function
  (`UAT.Link.*`), are in
  [agda-mlir](https://github.com/cspollard/agda-mlir).
- **Scalars are abstract.** Proofs are over agda-reals' ordered Heyting
  fields and pseudo-ordered lattices. Never use Agda floats for reals.
- **Laws are hypotheses, never postulates.** What a theorem needs beyond
  the field and the lattice is an argument, preferably one of
  agda-reals' abstract structures (`IsArchimedean`, `IsCauchyComplete`,
  `IsNaturalExp`, `IsLog`, `IsTrig`, …). Ask for one only when a proof
  uses it, so that each theorem assumes only what it needs.
- **Statements before proofs.** A theorem's statement is a definition of
  type `Set`, type-checked before its proof. The other conventions
  (precisions, families, boxes, case splits on the order) are in
  [UAT.md §1](../UAT.md#1-conventions).

## Agda rules

- `{-# OPTIONS --without-K --safe #-}` on every module but `stats/Goals.agda`
  ("Goals", below). (Not
  `--cubical-compatible`: agda-mlir, which imports these modules, is
  `--without-K`.)
- **No `with` clauses and no `rewrite`.** Use helper functions,
  `let` on records, and explicit `trans`/`cong`/`subst` proofs.
- **No instance arguments**: no `instance` blocks and no `⦃ … ⦄`,
  including the stdlib's (`NonZero` for `_/_` and `_%_`: use
  `UAT.Graph.Digits`). Pass evidence explicitly.
- **No postulates, and no holes in committed code.** The one exception for
  postulates is `stats/Goals.agda`.
- **Ring solving:** the reflective `RingSolver` fails on abstract rings.
  Use agda-reals' non-reflective `Data.Real.Abstract.Solver.Ring`.
- **Names and fixity:** declare fixity for every new operator. Rename
  imports that clash (for example, `refl` of a setoid as `≈refl`)
  instead of qualifying everywhere.

## Goals

`stats/Goals.agda` states where the work is going. It is the only module that
is not `--safe`; Agda lets no safe module import it, and `make layout` reports
any other postulate and any import of it.

- A goal and each of its parts is a **statement in a safe module**, as
  elsewhere. `Goals` only postulates that the open parts hold, and **proves**
  the main goals from them, so Agda checks that the plan is complete.
- **Before a postulate is added**, check it by hand or with numbers, and
  record that in UAT.md: from a false postulate everything follows.
- **When a part is proved**, in the safe library, its postulate becomes an
  import. **When a part is split**, its postulate becomes a proof from smaller
  ones. A main goal with no postulates left moves into the safe library.
- Never cite something as proved because `Goals` checks. README.md and the
  guide list only what the safe library has.

## Resource limits

- Type-checking must fit in **2 GB of heap**. The Makefile passes
  `+RTS -M2G -c`; pass both to every `agda` that you call yourself
  (`-c`, the compacting collector, needs no second copy of the live
  data). `make check` (agda-build, `agda-build.conf`) passes them
  too. The make targets check one module per Agda process
  (agda-build for `check`, `scripts/check-each.py` for the rest), because
  one process keeps the memory of
  every module it has checked; do the same rather than checking
  `AgdaNN.Everything` from cold.
- **While working on a module**, check it with `make -s live F=FILE`: one
  Agda process, with the same cap, stays alive and has the imports loaded.
  It is one process for all who call it, and counts as one of the two that
  this machine has room for; `make live-stop` ends it. It does not replace
  `make check` and `make check-stats`: only those measure time and heap from
  a new process.
- **Every module must type-check in under 60 s.** `make check`
  and `make check-stats` print the time of each module they check, loading
  its dependencies included, and list those over the limit; time such a
  module again alone, as a busy machine is slower. Unchanged modules are
  skipped, so do not run `make profile` (this library from scratch) for a
  change: it is for a new baseline, after a new Agda or new flags.
  On 2026-12-24 a cold check, agda-reals included, took 9 min and at most
  2.0 GB; the slowest module was `UAT.SetD` (15 s).
  Split a module that approaches the limit.
- **Measure small first.** Before a large run, measure time and peak
  memory on a small input with `/usr/bin/time -l`. Run large jobs one at
  a time, not in parallel. The machine is shared.
- **Disk:** scratch output goes in `build/scratch/`, which is not
  tracked. `make clean` removes `build/` and `_build/`.

## Libraries and environment

- **What may be imported:** the standard library, agda-reals'
  `Data.Real.*`, and this library. `make layout` checks it. In
  particular nothing from agda-categories or agda-mlir. Only the modules
  of `stats/` may import qbs (`QBS.*`), and nothing in `src/` may import
  them: whoever uses `agda-nn` should not need qbs.
- **A new module** goes under `src/UAT/` or `src/Upstream/`, with an
  import in `src/AgdaNN/Everything.agda`; `make layout` reports one that
  is missing. A statement that needs qbs goes under `stats/Stats/`; put what
  can be stated without it in `src/`. Import it in `Stats.EverythingTraining` if it is
  about approximation or training, in `Stats.EverythingLikelihood` if it is about real
  likelihoods and any embedder, else in `Stats.Everything`.
- The versions are stdlib 2.3 and agda-reals as the pinned submodule
  `lib/agda-reals`. agda-categories must also be registered, because
  agda-reals' library file names it. They are found through the generated
  `build/libraries`. **Never edit `~/.agda/libraries`**, and never change
  the submodule's contents.
- **Moving the pin of agda-reals.** Do it deliberately, in a commit of
  its own that says what it brings. Run `make upstream` afterwards: it
  reports the staged lemmas that agda-reals now has. agda-mlir must use
  the same commit of agda-reals, so move the pin here first.
- **Moving the pin of qbs** (`lib/qbs`). Move it with the change that needs
  it, and run `make check-stats`. qbs has a submodule agda-reals of its own;
  leave that empty and keep the two pins of agda-reals equal.
- **Lemmas for agda-reals.** A lemma that is only about agda-reals'
  structures (ordered Heyting fields, pseudo-orders and lattices,
  `∣_∣`, `Σ[<]`) goes in `src/Upstream/`, in the module that mirrors its
  agda-reals target, with a row in [UPSTREAM.md](../UPSTREAM.md); not in
  the module that first needs it. Lemmas that agda-mlir needs are staged
  here too. Before writing one, search agda-reals for it (including under
  another name). `Upstream.*` imports only the standard library,
  agda-reals and `Upstream.*`.
- **Requests to qbs and agda-reals.** When a proof lacks a lemma that belongs
  in one of them, or proves one, add a row to "Requests" in
  [UPSTREAM.md](../UPSTREAM.md). The user makes the requests.
- **No downloads without explicit permission.**

## Documentation

- [UAT.md](../UAT.md) records the work as it happens: what was done, how
  it was measured, and what comes next. Update §0 when a phase moves.
- New make targets go in README.md.
- Comments in Agda explain *why*. A module's header comment states
  what it proves or provides.

## Tests

- **A check must be able to fail.** When a script guards against a
  specific problem, give it a case that breaks it on purpose
  (`make test-harness`).

## Before committing

Enable the hook once per clone; it runs `make docs-check` on every
commit:

```
git config core.hooksPath .githooks
```

All of these must pass, and the results go in the commit message or
in UAT.md.  CI runs each of them on a pull request:

```
make check                   # what changed and what imports it; none over 60 s
make docs-check              # links, module names, make targets, layout, style, upstream
make test-harness            # the checks can fail
make check-stats             # the same for stats/ and qbs
```

`docs-check` includes `make style`, which rejects `with`, `rewrite`,
`instance`, `postulate`, holes (`{!`, `?`) and a module that is not
`--safe`.  Agda itself refuses holes and unsolved metas in a `--safe`
module.
