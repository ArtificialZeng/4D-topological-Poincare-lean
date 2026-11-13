import SBA5R3RimFacts
import SBA5R3ChildGeometry
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.SBA5.R3
open GlobalSelfPlumbing (Ambient normalRadius)
open SmoothStageLead (H4 Compat)
open InteriorHalfSpace (E4)
open SBase (rimDomain rimF rimG outsideCoords)
variable {n : ℕ}

theorem rim_formula_compat_face (sign : Fin n → Bool) (η α β : ℝ) (hη : η < normalRadius)
    (R : SBase.Chart sign)
    (hR : SBase.Formula sign (rimDomain η) (SBase.rimCoord n α β) (SBase.OutsideRep sign) R)
    (e : SBase.Chart sign) (A : SBase.OutsideCoordinates sign e)
    (hFace : ∀ o : FiniteKinkPorts.Outside n, FiniteKinkPlumbing.outsideInclusion sign o ∈ e.source →
      ‖(o.1 : ℂ)‖ < FiniteKinkPorts.outerRadius n) : Compat R e := by
  let F := SBase.rimFaceExt true n α β
  have inv := rim_formula_inverse sign η α β R hR
  have hExt : ∀ y∈(𝓡∂ 4).symm ⁻¹' (R.symm ≫ₕ e).source ∩ range (𝓡∂ 4),
      ContDiffAt ℝ ∞ F y ∧ F y = rimF n α β y := by
    intro y hy
    have hu := hy.1
    rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hu
    have hyv : ((𝓡∂ 4).symm y).val = y := (𝓡∂ 4).right_inv hy.2
    let u : rimDomain η := ⟨(𝓡∂ 4).symm y,hR.1 ▸ hu.1⟩
    have huval : u.val.val = y := hyv
    obtain ⟨o,ho,hx⟩ := inv _ hu.1
    have hos : FiniteKinkPlumbing.outsideInclusion sign o ∈ e.source := by rw [← hx]; exact hu.2
    have hb := hFace o hos
    change outsideCoords o = rimF n α β u.val.val at ho
    change ‖(outsideCoords o).1‖ < FiniteKinkPorts.outerRadius n at hb
    rw [ho,(rim_norms (n := n) hη α β u).1] at hb
    have hp : 0 < (SBase.rimDepths u).1 := by linarith
    have heq := SBase.rimFaceExt_eq true n α β u.val hp
    change 0 < (SBase.rimDepthsE u.val.val).1 at hp
    rw [huval] at hp heq
    exact ⟨SBase.rimFaceExt_smooth true n α β y hp,heq⟩
  have fwd : ContDiffOn ℝ ∞ ((𝓡∂ 4) ∘ (R.symm ≫ₕ e) ∘ (𝓡∂ 4).symm)
      ((𝓡∂ 4).symm ⁻¹' (R.symm ≫ₕ e).source ∩ range (𝓡∂ 4)) := by
    have hs : ContDiffOn ℝ ∞ (A.G ∘ F)
        ((𝓡∂ 4).symm ⁻¹' (R.symm ≫ₕ e).source ∩ range (𝓡∂ 4)) := by
      intro y hy
      have hu := hy.1
      rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hu
      have hyv : ((𝓡∂ 4).symm y).val = y := (𝓡∂ 4).right_inv hy.2
      obtain ⟨o,ho,hx⟩ := inv _ hu.1
      have hos : FiniteKinkPlumbing.outsideInclusion sign o ∈ e.source := by rw [← hx]; exact hu.2
      have hg := A.smooth_forward o hos
      change outsideCoords o = rimF n α β (((𝓡∂ 4).symm y).val) at ho
      rw [ho,hyv,← (hExt y hy).2] at hg
      exact (hg.comp y (hExt y hy).1).contDiffWithinAt
    apply hs.congr
    intro y hy
    rw [SBase.outside_transition_formula sign R e _ _ inv A.forward y hy]
    exact congrArg A.G (hExt y hy).2.symm
  have rev : ContDiffOn ℝ ∞ ((𝓡∂ 4) ∘ (e.symm ≫ₕ R) ∘ (𝓡∂ 4).symm)
      ((𝓡∂ 4).symm ⁻¹' (e.symm ≫ₕ R).source ∩ range (𝓡∂ 4)) := by
    have hs : ContDiffOn ℝ ∞ (rimG n α β ∘ A.F)
        ((𝓡∂ 4).symm ⁻¹' (e.symm ≫ₕ R).source ∩ range (𝓡∂ 4)) := by
      intro y hy
      have hu := hy.1
      rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hu
      have hyv : ((𝓡∂ 4).symm y).val = y := (𝓡∂ 4).right_inv hy.2
      obtain ⟨o,ho,hx⟩ := A.inverse _ hu.1
      have hos : FiniteKinkPlumbing.outsideInclusion sign o ∈ R.source := by rw [← hx]; exact hu.2
      have hg := rim_formula_forward_smooth sign η α β hη R hR o hos
      change outsideCoords o = A.F (((𝓡∂ 4).symm y).val) at ho
      rw [ho,hyv] at hg
      exact (hg.comp y (A.smooth_inverse y hu.1 hy.2)).contDiffWithinAt
    exact hs.congr (fun y hy => SBase.outside_transition_formula sign e R _ _ A.inverse
      (rim_formula_forward sign η α β hη R hR) y hy)
  refine mem_groupoid_of_pregroupoid.mpr ⟨fwd,?_⟩
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,OpenPartialHomeomorph.symm_symm]
  exact rev

theorem child_rim_formula_compat (sign : Fin n → Bool) {δ ε : ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε : ε < 1/16) (τ θ : ℝ)
    (η α β : ℝ) (hη : η < normalRadius) (e : SBase.Chart sign)
    (he : SBase.Formula sign (rimDomain η) (SBase.rimCoord n α β) (SBase.OutsideRep sign) e) :
    Compat (SBase.childChart sign hδ hε0 hε τ θ) e :=
  (rim_formula_compat_face sign η α β hη e he _
    (SBase.childOutsideCoordinates sign hδ hε0 hε τ θ)
    (child_source_base_lt sign hδ hε0 hε τ θ)).symm
end Poincare4D.SBA5.R3
