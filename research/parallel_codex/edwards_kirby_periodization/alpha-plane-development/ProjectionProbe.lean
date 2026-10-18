import CylinderQuotient
open Set Topology Function
open EdwardsKirbyPeriodization

example (s t : CylinderOrbitFibers.Short) :
    shortCircleProjection s = shortCircleProjection t ↔
      (s : ℝ) = t ∨ ((s : ℝ) = -4 ∧ (t : ℝ) = 4) ∨
      ((s : ℝ) = 4 ∧ (t : ℝ) = -4) := by
  have he := shortProjection_eq_iff (s, (())) (t, (()))
  simpa [shortProjection, shortCircleProjection, CylinderOrbitFibers.top,
    CylinderOrbitFibers.bottom, Prod.mk.injEq, Subtype.ext_iff, or_comm, or_left_comm] using he
