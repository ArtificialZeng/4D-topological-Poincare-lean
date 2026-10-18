# Actual compilation support for the original-puncture consumer

Ready. This is build support, not an independent review, acceptance receipt, or new mathematical proof.

Use official Lean4.35 with:

```
LEAN_PATH=/Users/zeng/Lean4D-worktrees/codex/research/git_codex/original_puncture_compile_support/objects:/Users/zeng/Lean4D-worktrees/codex/research/git_codex/original_puncture_compile_support/overlay
```

A consumer's own output prefix may be prepended. `environment.json` records the exact command and final exit0. `Imports.lean` successfully imports OriginalPointEndData, OriginalEndNormalization, OriginalChartCompression, WholeOriginalHolesPushOff, PushOffConjugation and Mathlib.Geometry.Manifold.HasGroupoid together. `logs/imports-03-final.log` contains the successful actual result and four terminal axiom prints, all limited to propext/Classical.choice/Quot.sound.

The initial actual compile failed because the first DifferentialGeometry namespace directory hid NewmanProblem in a later accepted center prefix. The single union overlay fixes that name lookup. Each selected module's available companions come from the same provider as its main file. Old prefixes remain read-only; no reference source was rebuilt. The earlier import failure is preserved in logs/imports-01.log.

OriginalEndNormalization's full unchanged DS019 source was then compiled once on this union into objects/OriginalEndNormalization.olean, with exit0 and empty diagnostics. See DS019-build.json and logs/DS019-current-union.log. DS013 EndCenterControl resolves to the DS020 reference object already compiled against joint. The DS013 author a256 vs prior peer02dc object difference was not treated as source drift or a mathematical blocker. DS018 reuses its independently compiled object; whole-hole/DS016 objects come from the supplied whole-hole single overlay. Accepted original-center objects and missing old dependencies are reused; same-source object-version differences alone caused no actual Lean failure.

No all-owned/native/hash audit or 158-module source upgrade was performed. Source/module reconciliation for any later milestone remains separate. This support prefix has been delivered to proper_joint_review; its existing objects and links will not be changed during that consumer build. No author consumer source, Git state, old cache, or policy was modified.
