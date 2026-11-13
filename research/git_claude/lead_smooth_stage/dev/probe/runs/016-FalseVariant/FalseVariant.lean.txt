import SmoothStageSanity

/-! DELIBERATELY FALSE (archived rejection). The variant "every closed seam is covered by the canonical block
charts" would make seam rounding unnecessary. It is refuted officially by
`SmoothStageLead.false_variant_refuted`; this probe must FAIL. -/
open Poincare4D.SmoothStageLead in
theorem seam_needs_no_rounding :
    ∀ (T : Poincare4D.FiniteBranchingPlumbingTower.LevelTree) (m : ℕ) (s : SeamIndex T m),
      closedSeam T m s ⊆ interiorRegion T m := by
  intro T m s x hx
  exact (closedSeam_subset_blockBoundary s hx)
