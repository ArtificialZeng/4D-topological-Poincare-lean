import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The model identification `E4 ≃ₜ ℝ × ℝ³`

The reference engulfing producer is stated for `EuclideanSpace ℝ (Fin n)` charts, while the
normal-tube charts use the model `ℝ × EuclideanSpace ℝ (Fin k)`.  This file supplies the
homeomorphism between the two finite-product models (the pinned Mathlib has no
`Homeomorph.piFinSucc`, so it is assembled from `PiLp.homeomorph` and `Fin.consEquiv`). -/

open scoped Topology

namespace DSCellEngulfing

/-- Reassociation `(Fin (n+1) → ℝ) ≃ₜ ℝ × (Fin n → ℝ)` by `Fin.cons`/`Fin.tail`. -/
noncomputable def piFinSuccHomeomorph (n : ℕ) :
    (Fin (n + 1) → ℝ) ≃ₜ (ℝ × (Fin n → ℝ)) where
  toEquiv := (Fin.consEquiv (fun _ : Fin (n + 1) => ℝ)).symm
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · exact continuous_apply 0
    · exact continuous_pi fun i => continuous_apply i.succ
  continuous_invFun := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ ?_ i
    · exact continuous_fst
    · intro j
      exact (continuous_apply j).comp continuous_snd

/-- **The model identification** `E4 ≃ₜ ℝ × ℝ³`. -/
noncomputable def e4_equiv_prod : EuclideanSpace ℝ (Fin 4) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3)) :=
  (PiLp.homeomorph 2 (fun _ : Fin 4 => ℝ)).trans
    ((piFinSuccHomeomorph 3).trans
      (Homeomorph.prodCongr (Homeomorph.refl ℝ)
        (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm))

end DSCellEngulfing
