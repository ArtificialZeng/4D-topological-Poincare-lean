import ActualJetSigns
noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualOrientedPlumbingSigns
open ActualGlobalPlumbingCompatibility ActualTriangularPlumbingIsotopy
open ManifoldRelativeImmersion ActualImmersionSelfPairs OriginalRawGenericWhitneyFilling

theorem positive_iff_of_product (a b : ℝ) (h : 0 < a*b) : (0<a ↔ 0<b) := by
  rcases mul_pos_iff.mp h with h | h <;> constructor <;> intro hp <;> linarith

theorem reflection_planeTwist (C : TriangularChange) :
    reflection C = KinkyPlumbing.planeTwist (decide (normalDet C < 0)) := by
  rcases lt_or_gt_of_ne (normal_det_ne_zero C) with hn | hp
  · simp [reflection,KinkyPlumbing.planeTwist,hn,not_lt.mpr hn.le]
  · simp [reflection,KinkyPlumbing.planeTwist,hp,not_lt.mpr hp.le]

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ} [ContractibleSpace S]

theorem actual_normal_positive_iff (P : IsolatedDoublePointPacket d S)
    (G : CompatiblePlumbingData d S P) (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (i : P.representatives) :
    (0 < normalDet (G.jets.left i).change ↔ 0 < normalDet (G.jets.right i).change) :=
  positive_iff_of_product _ _ (actual_jet_sign_product P G.jets oX i)

theorem actual_reflection_eq (P : IsolatedDoublePointPacket d S)
    (G : CompatiblePlumbingData d S P) (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (i : P.representatives) : reflection (G.jets.left i).change = reflection (G.jets.right i).change := by
  have h := actual_normal_positive_iff P G oX i
  by_cases hl : 0 < normalDet (G.jets.left i).change
  · have hr := h.mp hl
    simp only [reflection,if_pos hl,if_pos hr]
  · have hr : ¬ 0 < normalDet (G.jets.right i).change := fun hh => hl (h.mpr hh)
    simp only [reflection,if_neg hl,if_neg hr]

theorem actual_endpoint_signedSwap (P : IsolatedDoublePointPacket d S)
    (G : CompatiblePlumbingData d S P) (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (i : P.representatives) (u w : ℂ) :
    (reflection (G.jets.left i).change w,reflection (G.jets.right i).change u) =
      KinkyPlumbing.signedSwap (decide (normalDet (G.jets.left i).change < 0)) (u,w) := by
  rw [← actual_reflection_eq P G oX i,reflection_planeTwist]
  rfl
end Poincare4D.ActualOrientedPlumbingSigns
