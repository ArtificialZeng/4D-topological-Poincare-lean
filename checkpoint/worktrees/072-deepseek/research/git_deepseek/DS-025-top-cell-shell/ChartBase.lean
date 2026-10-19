import DerivedChartNormBridge

noncomputable section
open Set Metric Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyDerivedHandlePair LashofNormChartBridge

namespace DSTopCellShell

abbrev E4 := EuclideanSpace ℝ (Fin 4)

def roundE4Equiv : RoundFactors 4 ≃ₜ E4 :=
  Homeomorph.prodUnique E4 (EuclideanSpace ℝ (Fin 0))

theorem roundE4Equiv_apply (p : RoundFactors 4) : roundE4Equiv p = p.1 := rfl

/-- The second coordinate space `E(Fin (4-4)) = E(Fin 0)` is a point. -/
theorem subsingleton_roundSecond : Subsingleton (EuclideanSpace ℝ (Fin (4 - 4))) := by
  have h : (4 - 4 : ℕ) = 0 := rfl
  rw [h]
  infer_instance

attribute [local instance] subsingleton_roundSecond

theorem roundE4Equiv_symm_apply (y : E4) : roundE4Equiv.symm y = (y, 0) := by
  refine Prod.ext ?_ ?_
  · rfl
  · show ((Homeomorph.prodUnique E4 (EuclideanSpace ℝ (Fin 0))).symm y).2 =
      (0 : EuclideanSpace ℝ (Fin 0))
    rw [Homeomorph.prodUnique_symm_apply_snd]
    exact Subsingleton.elim _ _

/-- The factor removal sends the unit closed ball onto the round core. -/
theorem roundE4Equiv_symm_image_ball :
    roundE4Equiv.symm '' closedBall (0 : E4) 1 = roundCore 4 := by
  ext p
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa [roundE4Equiv_symm_apply] using hy
    · rw [roundE4Equiv_symm_apply]
      simp
  · rintro ⟨h1, h2⟩
    refine ⟨p.1, ?_, ?_⟩
    · simpa using h1
    · rw [roundE4Equiv_symm_apply]
      refine Prod.ext rfl ?_
      exact Subsingleton.elim _ _

/-- The factor removal sends the unit sphere onto the round attaching set. -/
theorem roundE4Equiv_symm_image_sphere :
    roundE4Equiv.symm '' sphere (0 : E4) 1 = roundAttaching 4 := by
  ext p
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa [roundE4Equiv_symm_apply] using hy
    · rw [roundE4Equiv_symm_apply]
      simp
  · rintro ⟨h1, h2⟩
    refine ⟨p.1, ?_, ?_⟩
    · simpa using h1
    · rw [roundE4Equiv_symm_apply]
      refine Prod.ext rfl ?_
      exact Subsingleton.elim _ _

end DSTopCellShell
