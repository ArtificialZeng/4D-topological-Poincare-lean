import CP3BasePositiveTarget
import PhysicalPositiveCompatibilityCore
import IncomingChildInverseCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set Function Filter Topology
open scoped ContDiff
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (Ambient)

theorem positive_compatibility_of_actual_inverse_coordinates
    {S₁ S₂ : Set Ambient} {X : Type*} (f : S₁ → X) (g : S₂ → X) (F Q : Ambient → Ambient)
    (h : ∀ (p : S₁) (q : S₂), f p=g q →
      ContDiffAt ℝ ∞ F q ∧ ContDiffAt ℝ ∞ Q p ∧ Q (F q)=q ∧ (p : Ambient)=F q ∧
      0<LinearMap.det (fderiv ℝ F q).toLinearMap ∧ 0<LinearMap.det (fderiv ℝ Q p).toLinearMap) :
    positiveCompatOn f g ∧ positiveCompatOn g f := by
  constructor
  · apply positiveCompatOn_of_pointwise Q
    intro p q he
    obtain ⟨_,hQ,hInv,hEq,_,hPos⟩ := h p q he
    exact ⟨hQ,by rw [hEq,hInv],hPos⟩
  · apply positiveCompatOn_of_pointwise F
    intro q p he
    obtain ⟨hF,_,_,hEq,hPos,_⟩ := h p q he.symm
    exact ⟨hF,hEq,hPos⟩

/-- One actual child-coordinate window argument works on all three literal child chart source families. -/
theorem positive_child_window_compatibility {S₁ S₂ : Set Ambient} {X : Type*}
    (f : S₁ → X) (g : S₂ → X) (n : ℕ) (m : ℤ) (δ c : ℝ) (hδ : 0<δ)
    (hw : ∀ q : S₂, |2*Real.pi*(q : Ambient).1.re-c|<Real.pi/2)
    (hr : ∀ q : S₂, (q : Ambient).1.im<FiniteKinkPorts.outerRadius n)
    (he : ∀ (p : S₁) (q : S₂), f p=g q → (p : Ambient)=childCoord n m δ q) :
    positiveCompatOn f g ∧ positiveCompatOn g f := by
  apply positive_compatibility_of_actual_inverse_coordinates f g (childCoord n m δ) (childInvJ n m δ c)
  intro p q hpq
  have hEq := he p q hpq
  have hdom := childCoord_mem_domJ n m δ (hw q) (hr q)
  refine ⟨(contDiff_childCoord _ _ _).contDiffAt,?_,?_,hEq,?_,?_⟩
  · rw [hEq]
    exact (contDiffOn_childInvJ _ _ _ _).contDiffAt ((isOpen_childDomJ _).mem_nhds hdom)
  · exact childInvJ_childCoord n m hδ (by linarith [hw q,Real.pi_pos]) (hr q)
  · exact child_coordinate_det_positive n m δ q hδ (sub_pos.mpr (hr q))
  · rw [hEq]
    exact childInverseWindowOrientationTarget_holds n m δ c hδ q (hw q) (hr q)

/-- Actual CP3 parent compatibility from the actual block positive producer and an actual signed inverse.
All source equations are discharged at the original literal intersection by its caller. -/
theorem positive_parent_block_coordinate_compatibility
    {n : ℕ} (sign : Fin n → Bool) (b : Option (FiniteKinkPorts.Label n)) (a : FiniteKinkPorts.Label n)
    {S : Set Ambient} {X : Type*} (f : blockSrc b → X) (g : S → X) (F Q : Ambient → Ambient)
    (hGeo : ∀ (p : blockSrc b) (q : S), f p=g q →
      (q : Ambient).1.im<0 ∧ ∃ hs : F q ∈ blockSrc (some a),
        blockMap sign b p=blockMap sign (some a) ⟨F q,hs⟩)
    (hF : ∀ q : S, (q : Ambient).1.im<0 → ContDiffAt ℝ ∞ F q)
    (hQ : ∀ q : S, (q : Ambient).1.im<0 → ContDiffAt ℝ ∞ Q (F q))
    (hInv : ∀ q : S, (q : Ambient).1.im<0 → Q (F q)=q)
    (hpF : ∀ q : S, (q : Ambient).1.im<0 → 0<LinearMap.det (fderiv ℝ F q).toLinearMap)
    (hpQ : ∀ q : S, (q : Ambient).1.im<0 → 0<LinearMap.det (fderiv ℝ Q (F q)).toLinearMap) :
    positiveCompatOn f g ∧ positiveCompatOn g f := by
  obtain ⟨τ₁,hτ₁,he₁,hp₁⟩ := ActualBlockPositivePhysicalChanges.actualBlockPositivePhysicalChangesTarget_holds n sign b (some a)
  obtain ⟨τ₂,hτ₂,he₂,hp₂⟩ := ActualBlockPositivePhysicalChanges.actualBlockPositivePhysicalChangesTarget_holds n sign (some a) b
  have hO₁ := isOpen_physical_overlap ((blockFamily sign).isOpen_src b)
    ((blockFamily sign).emb b).continuous ((blockFamily sign).emb (some a))
  have hO₂ := isOpen_physical_overlap ((blockFamily sign).isOpen_src (some a))
    ((blockFamily sign).emb (some a)).continuous ((blockFamily sign).emb b)
  constructor
  · apply positiveCompatOn_of_pointwise (Q ∘ τ₁)
    intro p q hpq
    obtain ⟨him,hs,hb⟩ := hGeo p q hpq
    have hB : p.val ∈ overlapDom (blockMap sign) b (some a) := ⟨p.2,⟨F q,hs⟩,hb.symm⟩
    have heq := he₁ p ⟨F q,hs⟩ hb
    have hC := hτ₁.contDiffAt (hO₁.mem_nhds hB)
    have hQa : ContDiffAt ℝ ∞ Q (τ₁ p) := by rw [← heq];exact hQ q him
    refine ⟨hQa.comp _ hC,?_,?_⟩
    · change (q : Ambient)=Q (τ₁ p)
      rw [← heq,hInv q him]
    · apply physical_comp_det_positive τ₁ Q
      · exact hC.differentiableAt (by simp)
      · exact hQa.differentiableAt (by simp)
      · exact hp₁ p hB
      · rw [← heq]
        exact hpQ q him
  · apply positiveCompatOn_of_pointwise (τ₂ ∘ F)
    intro q p hpq
    obtain ⟨him,hs,hb⟩ := hGeo p q hpq.symm
    have hB : F q ∈ overlapDom (blockMap sign) (some a) b := ⟨hs,p,hb⟩
    have hC := hτ₂.contDiffAt (hO₂.mem_nhds hB)
    refine ⟨hC.comp _ (hF q him),he₂ ⟨F q,hs⟩ p hb.symm,?_⟩
    apply physical_comp_det_positive F τ₂
    · exact (hF q him).differentiableAt (by simp)
    · exact hC.differentiableAt (by simp)
    · exact hpF q him
    · exact hp₂ (F q) hB

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.positive_child_window_compatibility
#print axioms Poincare4D.ActualOriginalIncomingOrientation.positive_parent_block_coordinate_compatibility
