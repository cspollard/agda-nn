# Notes for Claude sessions and agents

Read [docs/STYLE.md](docs/STYLE.md) before changing anything; its rules are binding.
[README.md](README.md) lists the make targets; [UAT.md](UAT.md) holds the plan, the statements
and the record of what was done.

Key rules (details in STYLE.md):
- No `with` clauses, no `rewrite`, no instance arguments, no postulates.
  Every module is `--without-K --safe`.
- Type-checking stays within 2 GB of heap; every module checks in under 60 s
  (`make check` and `make check-stats` skip unchanged modules and list slow ones). Measure small inputs first, and run large jobs one at a time.
- Proofs are over abstract scalars; never use Agda floats for reals.
- Import only the standard library, agda-reals' `Data.Real.*` and this library
  (`make layout`). Only `stats/`, a library of its own, may import qbs (`QBS.*`);
  check it with `make check-stats`. What relates the networks to the compiler (`UAT.Link.*`) is in
  [agda-mlir](https://github.com/cspollard/agda-mlir).
- Never edit `~/.agda/libraries` or the contents of `lib/agda-reals`. Lemmas that
  belong in agda-reals are staged in `src/Upstream/` and listed in
  [UPSTREAM.md](UPSTREAM.md) (`make upstream` checks the two agree).
- agda-mlir's `UAT.Link.*` builds on these modules: renaming a module or a lemma can
  break it.
- No downloads without the user's explicit permission.
- Commit only when the user asks, and only after the checklist in STYLE.md
  ("Before committing") passes.
- Leave alone any untracked files you did not create. Scratch files go in `build/scratch/`.
