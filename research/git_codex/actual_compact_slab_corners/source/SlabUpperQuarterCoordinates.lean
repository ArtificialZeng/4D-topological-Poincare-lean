import SlabQuarterCoordinates

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCompactSlabCorners
open ActualRegularFootOpenCornerChart

def quarterRightChart (δ : ℝ) (hδ : 0<δ) : OpenPartialHomeomorph (BandFoot δ) Corner5 :=
  letI : Fact ((0:ℝ)<δ) := ⟨hδ⟩
  (bandFootProduct δ).toOpenPartialHomeomorph.trans
    ((IccRightChart 0 δ).prod (OpenPartialHomeomorph.refl _))

theorem quarterRightChart_source (δ : ℝ) (hδ : 0<δ) (q : BandFoot δ) :
    q∈(quarterRightChart δ hδ).source ↔ 0<q.val.1.1 := by
  change (True ∧ (0<q.val.1.1 ∧ True)) ↔ _
  tauto

theorem quarterRightChart_readout (δ : ℝ) (hδ : 0<δ) (q : BandFoot δ) :
    ((quarterRightChart δ hδ q).1.val 0=δ-q.val.1.1) ∧
      (quarterRightChart δ hδ q).2.1=q.val.1.2 ∧
      (quarterRightChart δ hδ q).2.2.val 0=(q.val.2:ℝ) := by
  exact ⟨rfl,rfl,by simp [quarterRightChart,bandFootProduct,nonnegativeHalfLine]⟩

theorem quarterRightChart_inverse_readout (δ : ℝ) (hδ : 0<δ) (u : Corner5)
    (hu : u∈(quarterRightChart δ hδ).target) :
    ((quarterRightChart δ hδ).symm u).val=
      ((δ-u.1.val 0,u.2.1),⟨u.2.2.val 0,u.2.2.property⟩) := by
  have h := (quarterRightChart δ hδ).right_inv hu
  have hr := quarterRightChart_readout δ hδ ((quarterRightChart δ hδ).symm u)
  rw [h] at hr
  apply Prod.ext
  · apply Prod.ext
    · linarith [hr.1]
    · exact hr.2.1.symm
  · exact Subtype.ext hr.2.2.symm

/-- Ordinary affine height recentering, preserving the actual foot and
physical inward normal independently. -/
def footHeightShift (t : ℝ) : OpenFootModel ≃ₜ OpenFootModel where
  toFun q := ((q.1.1+t,q.1.2),q.2)
  invFun q := ((q.1.1-t,q.1.2),q.2)
  left_inv q := by exact Prod.ext (Prod.ext (by dsimp;ring) rfl) rfl
  right_inv q := by exact Prod.ext (Prod.ext (by dsimp;ring) rfl) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end Poincare4D.ActualCompactSlabCorners
