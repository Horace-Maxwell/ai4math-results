# Lean package of Paper 33

The files of `lean/Research/TaskV/FEIReadOnce/` (Paper 33: for read-once AND/OR formulas with literals and constants,
the drop `D_i` of the Fourier entropy, in natural logarithms, when one coordinate is fixed satisfies
`D_i < (π²/2) I_i` at every coordinate of positive influence, and the constant cannot be lowered, so the supremum of
`D_i/I_i` is `π²/2` and is not attained; an answer to a question of Y. Shmalo, with a method transferred from his own
work; the general Fourier entropy–influence conjecture remains open), 12 files: the statement file `Challenge.lean`,
the file `Semantics.lean` of nine examples compiled with it, 9 proof modules and the check file `CheckSharp.lean`.
They are the source files of the second of Codex's two acceptance runs below, apart from its root module; the statement
file imports the statement file `lean/Research/TaskV/FEI/Challenge.lean` of Paper 30, which is unchanged.

- `package-manifest.json`: the SHA-256 and the imports of the 12 modules, the Lean toolchain, the Mathlib commit, the
  entry point imported by `lean/Research.lean` (`Research.TaskV.FEIReadOnce.CheckSharp`), the three theorems it checks
  (`Fei.ReadOnceDrop.check_upper`, `check_lower` and `exact_supremum`) with their axioms, the two statement files with
  their frozen and repository SHA-256 and the freeze time, and the imported file of Paper 30. For each file it also
  gives the SHA-256 of the file Codex accepted. The files in the repository have module names under
  `Research.TaskV.FEIReadOnce`, keep the namespace `Fei.ReadOnceDrop` (so the checked names are unchanged), and differ
  from the accepted files only in their `import` lines (`Fei.Challenge` → `Research.TaskV.FEI.Challenge` and
  `ReadOnceDrop.X` → `Research.TaskV.FEIReadOnce.X`); every file imports a project module, so none of them is byte for
  byte the accepted file, and their SHA-256 differ from the frozen and accepted ones. The imported
  `lean/Research/TaskV/FEI/Challenge.lean` (SHA-256 `b277a582…53c6`) is byte for byte the file Codex's runs imported as
  `Fei.Challenge`. Codex's packages also had a root module `ReadOnceDrop` (`ReadOnceDrop.lean`, in the archive below),
  the earlier check file `CheckStrictUpper.lean` (used in the earlier acceptance run below) and seven `*Audit.lean` files,
  which neither acceptance run built; none of these is in the repository.
- Statement files, written by Codex: `Challenge.lean` (frozen SHA-256 `d842aa5b…7947`, repository `ddfbf9bd…ea5a`;
  `Formula`, `Formula.vars`, `Formula.ReadOnce`, `Formula.eval`, `entropyNatLog`, `fixCoord`, `influenceAt`, `drop`
  and the targets `StrictUpper` and `SharpFromBelow`, using `Cube`, `value`, `character`, `coeff` and `mass` of the
  file of Paper 30) and `Semantics.lean` (frozen SHA-256 `33342a3b…a442`, repository `e2016e8d…3dd2`; nine examples:
  the accepted and rejected read-once conditions, a negated literal, four values of `fixCoord` and the two-variable AND
  with `I = 1/2` and `D = ln 4`). They were written on 27 November 2026 (file times 01:02–01:04 UTC) and compiled with
  no diagnostics (`STATEMENT-PREFLIGHT.json`, 01:04–01:05 UTC). Before the freeze, two Claude Code agents (model Claude
  Opus 5.5) that had written none of the files reviewed them: `REVIEW-CLAUDE-PROOF-01.md` (the written proof
  `PROOF.md`, 02:22–02:26 UTC, APPROVE) and `REVIEW-CLAUDE-STATEMENT-01.md` (the statement files against Shmalo's
  question and definitions, dated 02:24:06 UTC, APPROVE, with two advisory notes: the strict inequality of
  `StrictUpper` is stronger than the question requires, and the freeze record should also pin the source file of the
  imported module). Codex then revised the written proof editorially (`PROOF-v2.md`; the approval refers to the
  original bytes of `PROOF.md`) and froze the statements at 02:44:15 UTC (`FROZEN.json`: the SHA-256 of the two
  statement files, of the imported `Fei/Challenge.lean` and its compiled file, of the written proofs, the two reviews
  and the compilation receipt). According to the file times, every proof file was created after the freeze (the
  earliest, `WalshPair.lean`, at 02:54:37 UTC). The statement files were not changed afterwards. `exact_supremum` (the
  supremum, Corollary C of the paper) and the set `attainableRatios` were written after the freeze and are not frozen.
  The conversion to bits, the reduction from Shmalo's class of formulas, the consequence for the entropy `H` and the
  remarks of Section 7 of the paper are not stated in these files. The accepted `.lean` files themselves are not in
  this package; their SHA-256 are in `package-manifest.json`, `FROZEN.json` and the `pins.json` of each run.
- `codex-acceptance-logs.tar.gz`: Codex's two acceptance runs on the author's Mac with Lean 4.34.1 and the pinned
  Mathlib, which was taken from a shared prebuilt cache and not rebuilt, on 27 November 2026, by
  `accept_strict_upper.py` and `accept_sharp.py`, whose SHA-256 are recorded in the run's `pins.json`; each run used two
  new empty directories one after the other, built every local module from source with warnings treated as errors
  (`lake --old --no-cache --wfail`) and ran `leanchecker` without `--fresh`, so the replay covers the project modules
  and not Mathlib:
  - Theorem A (`acceptance/strict-upper-2026-11-27T185033Z`): 12 modules (the imported file of Paper 30, the statement
    and example files, the 7 proof modules up to `CutoffLimit`, `CheckStrictUpper` and the root module), 18:50:33–19:00:55
    and 19:00:55–19:09:23 UTC, 29 commands per directory (the Lean version, the search path and a check of the Mathlib
    cache, each module built separately, one build of the whole package, each module replayed with `leanchecker`, and
    an audit of the axioms of 8 theorems). An attempt started at 18:50:14 UTC (`acceptance/strict-upper-2026-11-27T185014Z`)
    stopped at its lowest module, whose `import Mathlib` could not be resolved because its Lake configuration did not
    make Mathlib available (exit code 1); it produced no outputs and is kept on record.
  - Both theorems (`acceptance/sharp-both-2026-11-27T203837Z`): 14 modules (the imported file of Paper 30, the
    statement and example files, the 9 proof modules, `CheckSharp` and the root module), 20:38:37–20:42:19 and
    20:42:19–20:46:17 UTC, 9 commands per directory (the Lean version, the search path, the cache check, builds of
    `KernelShape`, `Semantics` and `CheckSharp`, one build of the whole package, one `leanchecker` pass whose output is
    exactly one `replaying` line for each of the 14 modules, and an audit of the axioms of 10 theorems, among them
    `strictUpper`, `sharpFromBelow`, `check_upper`, `check_lower` and `exact_supremum`).

  In both runs every command ended with exit code 0, the two directories produced identical `.olean` files (equal
  `result.json`; `PASS.json` records `matching_artifact_maps`), and every audited theorem depends on exactly
  `propext`, `Classical.choice` and `Quot.sound`. The largest memory use of a single step was about 6.0 GB. No project
  file in the import closure of `CheckSharp` uses `sorry`, `native_decide`, `bv_decide`, the tactic `decide`, an `axiom`
  declaration or `set_option`; the tactic `decide` occurs only in `Semantics.lean`, which `CheckSharp` does not import.
  The archive also holds the records of the runs (`PASS.json`, `pins.json`, `replay.json`, the lock records, and for
  each directory `result.json`, the Lake configuration, the root module and all logs), the freeze record and the
  compilation receipt named above, the written proofs (`PROOF.md`, `PROOF-v2.md`), the review request and brief, the
  two reviews before the freeze, Codex's handoff (`FINAL-HANDOFF.md`), its check of the path identity on 341 formulas
  (`check_path.py`, `check-path.json`), its literature record at the freeze (`freeze-literature-20261127.json`), the
  task that started the work (`task-CONTINUE-FEI-BRAUER-MOORE.md`, a Codex task in Chinese, which also names two other
  problems that are not part of this paper), the two final reviews (`FINAL-CLAUDE-REVIEW-STRICT-UPPER-01.md`,
  `FINAL-CLAUDE-REVIEW-SHARP-01.md`) and the search for prior work (`PRIOR-CLAUDE-SHARP-01.md`). The development
  receipts of the earlier rounds are not included. `<workspace>` replaces the local project directory and
  `<claude-scratch>` the reviewers' scratch directory; nothing else is changed. The build directories themselves are
  not included.
- `receipt.json` and `repository-recheck-logs.tar.gz`: the 12 repository files and the imported
  `lean/Research/TaskV/FEI/Challenge.lean` compiled with `lean` and replayed with `leanchecker` again, module by module,
  in two new empty directories on the author's Mac (28 November 2026, 18:33–18:38 and 18:38–18:41 UTC): all 13
  compiled and passed `leanchecker` in each directory, with no warning and no error, and identical `.olean` files.
  `CheckSharp.lean` prints the axioms of 10 theorems, which are exactly `propext`, `Classical.choice` and `Quot.sound`
  in both directories (`receipt.json`). The archive holds the logs, the recheck script (`mac_compile_generic.py`), the
  script that moved the files into the repository (`integrate_generic.py`) and its records
  (`feireadonce-integration.json`, `feireadonce-compile-integration.json`), and the list of the accepted source files
  (`fei-readonce-receipt.json`, from the `pins.json` of the second run).
- The whole project, with these files, was rebuilt for version 1.28.0 (`logs/clean-replay-v1.28.0-receipt.json`).

The statement files, the proofs and the acceptance scripts were written by OpenAI Codex (model GPT-6.2-Astra). The
final reviews were done by Claude Code agents (model Claude Opus 5.5) that had written none of the files, on 27
November 2026: for Theorem A (`FINAL-CLAUDE-REVIEW-STRICT-UPPER-01.md`, dated 19:29:41 UTC) and for Theorem B, the
joint check and `exact_supremum` (`FINAL-CLAUDE-REVIEW-SHARP-01.md`, dated 21:12:14 UTC); a further Claude Code agent
searched for prior work (`PRIOR-CLAUDE-SHARP-01.md`, 21:13:46–21:29:15 UTC). The reviewers recomputed the hashes,
checked the receipts and read the build logs, read the statements, the written proofs and the proof files, and tested
the statements and the construction with programs of their own; they did not recompile the formalization. Both
decisions were PASS, with no blocking remarks and with advisory notes on the written account, which the paper takes
into account. Claude Code moved the files into the repository, changed their `import` lines and ran the recheck above.
The package is not checked with comparator or nanoda. No human mathematician has read the proofs.
