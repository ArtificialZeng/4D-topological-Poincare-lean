import B7CylinderTransition

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.B7CylinderRim

open InteriorHalfSpace (E4)
open GlobalSelfPlumbing (Ambient)
open ThreeStageSmoothAtlas (blockSrc)
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open SmoothStageLead B7Thinning B7RetainedScale B7IdentityScale
open B7AngularRepair (Rooms)
open B7OuterCollar (CylinderCoords OuterRooms cylinderPoint verticalFormula)
open SSRimCharts (rimChart polar)

variable {Q : LevelTree} {I : Rooms Q} {W : OuterRooms I} {k : RootPort Q}
  {E : Extension Q k} (A : Band W k E)

def rescale (c : ℝ) (v : CylinderCoords) : CylinderCoords := (v.1,c*v.2)

theorem rescale_contDiff (c : ℝ) : ContDiff ℝ ∞ (rescale c) :=
  contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)

theorem rescale_inverse {c : ℝ} (hc : c ≠ 0) (v : CylinderCoords) :
    rescale c⁻¹ (rescale c v) = v := by
  refine Prod.ext rfl ?_
  change c⁻¹ * (c*v.2) = v.2
  rw [← mul_assoc,inv_mul_cancel₀ hc,one_mul]

theorem rescale_rank {c : ℝ} (hc : c ≠ 0) (v : CylinderCoords) :
    Injective (fderiv ℝ (rescale c) v) :=
  injective_fderiv_of_eventual_left_inverse (rescale_contDiff c).contDiffAt
    (rescale_contDiff c⁻¹).contDiffAt (Eventually.of_forall (rescale_inverse hc))

def outsideRootFormula (k : RootPort Q) (τ α₀ c : ℝ) : E4 → E4 :=
  toRim none k τ 0 outsideForward ∘ rescale c ∘ fromRim none k τ 0 (outsideInverse α₀)

theorem outsideRootFormula_smooth_rank (τ α₀ c : ℝ) (hc : 0 < c) (v : CylinderCoords)
    (h : LocalRead (toRim none k τ 0 outsideForward) (fromRim none k τ 0 (outsideInverse α₀)) v)
    (h' : LocalRead (toRim none k τ 0 outsideForward) (fromRim none k τ 0 (outsideInverse α₀))
      (rescale c v)) :
    let y := toRim none k τ 0 outsideForward v
    ContDiffAt ℝ ∞ (outsideRootFormula k τ α₀ c) y ∧
      Injective (fderiv ℝ (outsideRootFormula k τ α₀ c) y) := by
  let y := toRim none k τ 0 outsideForward v
  let read := fromRim none k τ 0 (outsideInverse α₀)
  have hz : read y = v := h.return_point
  have hm : ContDiffAt ℝ ∞ (rescale c ∘ read) y :=
    (rescale_contDiff c).contDiffAt.comp y h.inverse
  have ht : ContDiffAt ℝ ∞ (toRim none k τ 0 outsideForward) ((rescale c ∘ read) y) := by
    rw [comp_apply,hz]
    exact h'.forward
  refine ⟨ht.comp y hm,?_⟩
  unfold outsideRootFormula
  rw [fderiv_comp y (ht.differentiableAt (by simp)) (hm.differentiableAt (by simp)),
    fderiv_comp y ((rescale_contDiff c).contDiffAt.differentiableAt (by simp))
      (h.inverse.differentiableAt (by simp))]
  have hOuter : Injective (fderiv ℝ (toRim none k τ 0 outsideForward) ((rescale c ∘ read) y)) := by
    rw [comp_apply,hz]
    exact h'.forward_rank
  exact hOuter.comp ((rescale_rank hc.ne' (read y)).comp h.inverse_rank)

variable (G : GeometricTower Q 3) (pin : BlockPin G)

include pin in
/-- On the literal old root and its constant-scale image, the outside
carrier inverse returns the same base phase and complex direction with
the exact old and patched time. The carrier memberships are explicit. -/
theorem paired_outside_reads (τ α₀ α : ℝ) (b : baseWindow A τ) (t : unitInterval)
    (o : FiniteKinkPorts.Outside (Kinks Q))
    (ho : (pointOf A τ b).val = FiniteKinkPlumbing.outsideInclusion (RootSign Q) o)
    (hp : (o.2 : ℂ) = polar N α) (ha : |α-α₀| < Real.pi) (ht : 0 < t.val)
    {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    (hx : nativePoint A G τ (b,t) ∈ (rimChart (collar Q k) τ 0).source)
    (hy : nativePoint A G τ (b,constTime c hc.le hc'.le t) ∈ (rimChart (collar Q k) τ 0).source)
    (hcar : outsideForward ((α,(o.1 : ℂ)),t.val) ∈ blockSrc (none : CarrierLabel Q))
    (hcar' : outsideForward (rescale c ((α,(o.1 : ℂ)),t.val)) ∈ blockSrc (none : CarrierLabel Q)) :
    let x := cylinderPoint G (pointOf A τ b) t
    let v : CylinderCoords := ((α,(o.1 : ℂ)),t.val)
    let f := toRim none k τ 0 outsideForward
    let g := fromRim none k τ 0 (outsideInverse α₀)
    let y := ((rimChart (collar Q k) τ 0) (rootIn Q x)).val
    let y' := ((rimChart (collar Q k) τ 0) (rootMap A hc hc' G x)).val
    f v = y ∧ f (rescale c v) = y' ∧ g y = v ∧ g y' = rescale c v ∧
      LocalRead f g v ∧ LocalRead f g (rescale c v) ∧
      outsideRootFormula k τ α₀ c y = y' ∧
      ContDiffAt ℝ ∞ (outsideRootFormula k τ α₀ c) y ∧
      Injective (fderiv ℝ (outsideRootFormula k τ α₀ c) y) := by
  let v : CylinderCoords := ((α,(o.1 : ℂ)),t.val)
  let f := toRim none k τ 0 outsideForward
  let g := fromRim none k τ 0 (outsideInverse α₀)
  let t' := constTime c hc.le hc'.le t
  have e : nativePoint A G τ (b,t) = carrierPoint (none : CarrierLabel Q) ⟨outsideForward v,hcar⟩ :=
    outside_stage_read G pin _ t o ho α hp hcar
  have e' : nativePoint A G τ (b,t') =
      carrierPoint (none : CarrierLabel Q) ⟨outsideForward (rescale c v),hcar'⟩ :=
    outside_stage_read G pin _ t' o ho α hp hcar'
  have h : LocalRead f g v := outside_transition k τ 0 α₀ v ⟨ha,ht⟩ hcar (e ▸ hx)
  have h' : LocalRead f g (rescale c v) :=
    outside_transition k τ 0 α₀ (rescale c v) ⟨ha,mul_pos hc ht⟩ hcar' (e' ▸ hy)
  have r₁ : f v = ((rimChart (collar Q k) τ 0) (nativePoint A G τ (b,t))).val := by
    rw [e]
    exact toRim_read none k τ 0 outsideForward v hcar
  have r₂ : f (rescale c v) =
      ((rimChart (collar Q k) τ 0) (rootMap A hc hc' G (cylinderPoint G (pointOf A τ b) t))).val := by
    rw [native_formula,e']
    exact toRim_read none k τ 0 outsideForward _ hcar'
  refine ⟨r₁,r₂,?_,?_,h,h',?_,?_⟩
  · change g ((rimChart (collar Q k) τ 0) (nativePoint A G τ (b,t))).val = v
    rw [← r₁]
    exact h.return_point
  · rw [← r₂]
    exact h'.return_point
  · change f (rescale c (g ((rimChart (collar Q k) τ 0) (nativePoint A G τ (b,t))).val)) = _
    rw [← r₁,h.return_point]
    exact r₂
  · let y := ((rimChart (collar Q k) τ 0) (nativePoint A G τ (b,t))).val
    change ContDiffAt ℝ ∞ (outsideRootFormula k τ α₀ c) y ∧
      Injective (fderiv ℝ (outsideRootFormula k τ α₀ c) y)
    rw [show y = f v from r₁.symm]
    exact outsideRootFormula_smooth_rank (k := k) τ α₀ c hc v h h'

end Poincare4D.B7CylinderRim
