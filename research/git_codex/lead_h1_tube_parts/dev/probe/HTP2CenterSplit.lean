import HTP2CenterCoordinates
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap Classical
namespace Poincare4D.H1.Handle

/-- Separate the first normal coordinate (physical height) from the remaining coordinates. -/
def htp2_normalSplit (n : ℕ) : Disk (n+1) ≃L[ℝ] (ℝ × Disk n) :=
  (EuclideanSpace.equiv (Fin (n+1)) ℝ).trans
    ((show (Fin (n+1) → ℝ) ≃ₗ[ℝ] (ℝ × (Fin n → ℝ)) from
      { toFun := fun v => (v 0, Fin.tail v)
        invFun := fun q => Fin.cons q.1 q.2
        left_inv := by intro v; ext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
        right_inv := by intro q; ext <;> rfl
        map_add' := by intro v w; rfl
        map_smul' := by intro t v; rfl }).toContinuousLinearEquiv.trans
      (ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
        (EuclideanSpace.equiv (Fin n) ℝ).symm))

theorem htp2_normalSplit_first (n : ℕ) (z : Disk (n+1)) :
    (htp2_normalSplit n z).1 = fc z := by
  simp [htp2_normalSplit,fc]
  rfl

/-- Split in the exact frozen normal dimension. -/
def htp2_split (k : ℕ) (hk : k ≤ 2) : Disk (5-k) ≃L[ℝ] (ℝ × Disk (4-k)) := by
  have h : 5-k = (4-k)+1 := by omega
  rw [h]
  exact htp2_normalSplit (4-k)

theorem htp2_split_first (k : ℕ) (hk : k ≤ 2) (z : Disk (5-k)) :
    (htp2_split k hk z).1 = fc z := by
  interval_cases k <;> exact htp2_normalSplit_first _ z
end Poincare4D.H1.Handle
