# Production handoff

Source: `OriginalPunctureWholeHoles.lean`.
Public theorem: `OriginalPunctureWholeHoles.exists_original_puncture_whole_holes_pushoff`.
Normal build: `build-01/run.json`, exit0, raw `build-01/compile.log` (two retained style hints).

Reproducible normal build command is recorded verbatim in the run JSON; `build.py` invokes official Lean4.35.0 with autoImplicit=false. Actual environment:

```
LEAN_PATH=/Users/zeng/Lean4D-worktrees/codex/research/git_codex/original_puncture_whole_holes/objects:/Users/zeng/Lean4D-worktrees/codex/research/git_codex/original_puncture_compile_support/objects:/Users/zeng/Lean4D-worktrees/codex/research/git_codex/original_puncture_compile_support/overlay
```

This is the actual successfully tested unified namespace environment, not a prospective mixed cache. The support scope compiled the real imports, including DS019 and Mathlib.Geometry.Manifold.HasGroupoid, without a reference-library audit/rebuild. No target fallback or supplied desired Ψ is part of the theorem.

Result scope: same original p, same original puncture topology/metric, same whole original closed unit chart holes. Countability and bounded end coordinates are produced. Full S2/recognition remains separate. No further tests or native freeze were launched; root owns later milestone validation and Git.
