# HANDOFF — CL-ACTUAL-FINITE-STAGE-ATLAS

Status: **DONE (author-compiled; milestone review separate).**
- ACK `c3c89b095`, freeze `b94b1c86b`, proof `4f238add9`; this handoff commit follows.
- The final frozen target is proved with NO input. Root's star input is discharged by
  `ActualStageStarNeighborhood.starNeighborhoodTarget_holds` (Codex `ce4bad56b` / `62df57f25`).
- Gate-002: ALL47, std3, both exact raw consumers, zero warnings. Gate-001 (exit 1) is kept and disclosed in REPORT.

## Consumer API

Import `FiniteStageAtlas` from this scope's `objects/`. `LEAN_PATH` = this scope's `objects`, then
`actual_corrected_finite_atlas/objects`, then root's star environment (36 entries); see
`environment/environment.json`.

- `Poincare4D.ActualFiniteStageAtlasProof.finiteStageAtlasTarget_holds : finiteStageAtlasTarget`.
- `…Proof.chartedSpace T N` (`@[instance_reducible]` def; use it with `letI`).
- `…Proof.manifoldBoundary_eq`: `(𝓡∂ 4).boundary (Stage T N) = retainedStageBoundary T N`.
- `…Proof.manifoldInterior_eq`, `…Proof.isManifold_zero`, `…Proof.secondCountableSpace`, and `…Proof.consequences`
  (all four).
- In `ActualFiniteStageAtlasAssembly`:
  - `finiteStageAssemblyTarget_holds`, the conditional on the exact frozen star target;
  - `star_chart` and `exists_compatible_chart`.
- In `ActualFiniteStageOffSeam`:
  - `offSeamSet`, `isOpen_offSeamSet`, `offSeam_subset_range`, `offSeam_boundary_iff` and `offSeam_chart`;
  - the classification `same_level`, `adjacent_level` and `far_levels`;
  - `exists_block`, `explicit_mem_child_range`, `seam_mem_starOpenSet` and `isOpenEmbedding_restrict`.

## Pitfalls for successors

- `nodeBlock`, `disjoint_regions`, `region_nested` and `block` are in `CassonDesignRealization.ArbitraryTree`.
  `levelSet`, `block_not_mem_two_levels` and `homeomorph` are in `…ArbitraryTree.InfiniteCorrected`.
- `stageBlock` equality gives `nodeBlock` equality via `congrArg (fun x => (InfiniteCorrected.homeomorph T (inclusion T N x)).val)`.
- After `rcases f with ⟨f,hfN⟩` on a `Fin (N+1)` level, `omega` treats `↑⟨f,hfN⟩` as an atom; run `dsimp only` first.
- To transport along `T.children d ((T.children d).symm ⟨v,k⟩) = ⟨v,k⟩`, generalize the pair as a variable and
  `subst` (`explicit_mem_child_range`).
- Any closure check on Stage producers will meet the canonical `ConnellyCollaring` development through `nodeBlock`.
  Use the exact upstream check of Gate-002, not a blanket name ban.

## Remaining (not done here)

Smooth/Kirby/framing; 4.3/4.4/5.1; mapping cylinder/annuli/reembedding; infinite Casson/shrinking; DET; proper
infinite cancellation; the SAME-W product. The original theorem is incomplete.

No push. No other model, agent or account was used.
