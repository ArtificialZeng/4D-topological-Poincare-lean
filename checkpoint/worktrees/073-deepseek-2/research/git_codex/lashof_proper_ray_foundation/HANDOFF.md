# Immutable proper ray handoff

Status: AUTHOR_VERIFIED; not independent/opposite/root acceptance.

Use `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lashof_proper_ray_foundation/ProperRay.lean` / namespace `LashofProperRay`:

```lean
obtain ⟨r, hr0, hproper⟩ :=
  LashofProperRay.exists_proper_ray (M := M) p
```

Required classes are exactly T2, second countable, locally compact, locally path connected, connected, noncompact, plus the original topology. `r : C(Set.Ici (0 : ℝ), M)`; `hr0` fixes the original given point; `hproper : IsProperMap r`. No embedding, curve, chart metric, cover, or tube input is present. For a noncompact complementary component, the application must separately supply these original topology instances for that actual component.

Source SHA `5e811aa887be5d1743822d9cff17a995057d7c047f5ea1bba2f8a3e9d8dc6fb0`; verification `ad0eccf15e0e02fd73b10b20a8171c2c247c48f6c011fbf4b2056ca27e70e4fa`. Official fresh target object: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lashof_proper_ray_foundation/evidence/objects/ProperRay.olean`. Fresh support objects: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lashof_proper_ray_foundation/evidence/support-objects`. Environment: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lashof_proper_ray_foundation/evidence/environment.json`; actual loader, source/main pairs and all-owned census are in the same evidence directory. Use these two prefixes in the recorded order. No original/development target fallback is used by the formal run.

Gate: fresh1 authored + fresh4 verbatim support, all15 authored/all154 total, zero diagnostics, standard three axioms only, no unsafe/partial/implemented_by. 5532 actual loader modules, 11068 fixed hash controls. Reused 5527 old main/source pairs: 5506 exact prior snapshot matches, 21 current native snapshot-only pairs explicitly NOT_RECONFIRMED (see REPORT and native-current-only-provenance.json). No whole-history rebuild or acceptance claim.

Remaining geometric consumer: make the needed curves embedded/locally flat/disjoint with locally finite support, then construct tubes and the actual source-omission open embedding. This theorem does not assert any of those properties. Frozen prior scopes remain read only. No Git or Claude operations.
