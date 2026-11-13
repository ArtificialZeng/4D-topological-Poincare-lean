import SBA5AssemblyR2
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
namespace Poincare4D.SBA5.R2
open GlobalSelfPlumbing (Ambient normalRadius)
open SmoothStageLead
open SBase (childClosed childOutside outsideCoords)
open ThreeStageSmoothAtlas (childInvJ childDomJ)
variable {n : ℕ}

def closedChildWindow (δ ε τ : ℝ) : Set Ambient := childClosed δ ε ∩ phaseWindow τ
def wideWindow (ε τ : ℝ) : Set Ambient := {q | q.1.im < ε ∧ |q.1.re-τ| < 1/4}

theorem wideWindow_open (ε τ : ℝ) : IsOpen (wideWindow ε τ) :=
  (isOpen_lt (Complex.continuous_im.comp continuous_fst) continuous_const).inter
    (isOpen_lt (((Complex.continuous_re.comp continuous_fst).sub continuous_const).abs) continuous_const)

def closedOutsideTarget (tw : ℤ) (δ ε τ : ℝ) : Set (FiniteKinkPorts.Outside n) :=
  outsideCoords ⁻¹' (childDomJ (2*Real.pi*τ) ∩ childInvJ n tw δ (2*Real.pi*τ) ⁻¹' wideWindow ε τ)

theorem closedOutsideTarget_open (tw : ℤ) (δ ε τ : ℝ) :
    IsOpen (closedOutsideTarget (n := n) tw δ ε τ) :=
  ((ThreeStageSmoothAtlas.contDiffOn_childInvJ n tw δ (2*Real.pi*τ)).continuousOn.isOpen_inter_preimage
    (ThreeStageSmoothAtlas.isOpen_childDomJ _) (wideWindow_open ε τ)).preimage SBase.continuous_outsideCoords

theorem closed_window_bound {δ ε τ : ℝ} (q : closedChildWindow δ ε τ) :
    |2*Real.pi*q.val.1.re-2*Real.pi*τ| < Real.pi/2 := by
  have h : |q.val.1.re-τ| < (1/4 : ℝ) := q.property.2
  rw [← mul_sub,abs_mul,abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
  nlinarith [Real.pi_pos]

theorem closedOutside_target (tw : ℤ) {δ ε τ : ℝ} (hδ : 0 < δ) (hε : ε < 1/16)
    (q : closedChildWindow δ ε τ) :
    childOutside (n := n) tw hδ hε q q.property.1 ∈ closedOutsideTarget tw δ ε τ := by
  have hwin := closed_window_bound q
  have hR := SBase.child_R_bound (n := n) hε q.property.1
  have hinv : childInvJ n tw δ (2*Real.pi*τ) (childCoord n tw δ q) = q :=
    ThreeStageSmoothAtlas.childInvJ_childCoord n tw hδ (hwin.trans (by linarith [Real.pi_pos])) hR
  change childCoord n tw δ q ∈ childDomJ (2*Real.pi*τ) ∧
    childInvJ n tw δ (2*Real.pi*τ) (childCoord n tw δ q) ∈ wideWindow ε τ
  rw [hinv]
  exact ⟨ThreeStageSmoothAtlas.childCoord_mem_domJ n tw δ hwin hR,q.property.1.2.1,q.property.2⟩

theorem closedOutside_inv_mem (tw : ℤ) {δ ε τ : ℝ} (hδ : 0 < δ)
    (o : closedOutsideTarget (n := n) tw δ ε τ) :
    childInvJ n tw δ (2*Real.pi*τ) (outsideCoords o.val) ∈ closedChildWindow δ ε τ := by
  let q := childInvJ n tw δ (2*Real.pi*τ) (outsideCoords o.val)
  have hp : q ∈ wideWindow ε τ := o.property.2
  have he := ThreeStageSmoothAtlas.childCoord_childInvJ n tw hδ (2*Real.pi*τ) (outsideCoords o.val)
  have him : q.1.im = FiniteKinkPorts.outerRadius n-‖(o.val.1 : ℂ)‖ := by
    simp [q,childInvJ,outsideCoords,Complex.div_im]
  have hbase : ‖(o.val.1 : ℂ)‖ ≤ FiniteKinkPorts.outerRadius n :=
    mem_closedBall_zero_iff.mp o.val.1.property.1
  have hs : 0 < normalRadius/δ := div_pos (by norm_num [normalRadius]) hδ
  have hn : ‖q.2‖ ≤ δ := by
    have he2 : ‖(childCoord n tw δ q).2‖ = ‖(o.val.2 : ℂ)‖ := congrArg (fun z : Ambient => ‖z.2‖) he
    rw [SBase.child_normal_norm tw hδ] at he2
    have hn0 := mem_closedBall_zero_iff.mp o.val.2.property
    have hd : normalRadius/δ*δ = normalRadius := div_mul_cancel₀ _ hδ.ne'
    by_contra h
    have hm := mul_lt_mul_of_pos_left (lt_of_not_ge h) hs
    rw [hd,he2] at hm
    exact (not_lt_of_ge hn0) hm
  exact ⟨⟨by rw [him]; linarith,hp.1,hn⟩,hp.2⟩

def closedOutsideHomeo (tw : ℤ) {δ ε τ : ℝ} (hδ : 0 < δ) (hε : ε < 1/16) :
    closedChildWindow δ ε τ ≃ₜ closedOutsideTarget (n := n) tw δ ε τ where
  toFun q := ⟨childOutside tw hδ hε q q.property.1,closedOutside_target tw hδ hε q⟩
  invFun o := ⟨childInvJ n tw δ (2*Real.pi*τ) (outsideCoords o.val),closedOutside_inv_mem tw hδ o⟩
  left_inv q := by
    apply Subtype.ext
    exact ThreeStageSmoothAtlas.childInvJ_childCoord n tw hδ
      ((closed_window_bound q).trans (by linarith [Real.pi_pos])) (SBase.child_R_bound hε q.property.1)
  right_inv o := by
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg Prod.fst (ThreeStageSmoothAtlas.childCoord_childInvJ n tw hδ _ (outsideCoords o.val))
    · exact congrArg Prod.snd (ThreeStageSmoothAtlas.childCoord_childInvJ n tw hδ _ (outsideCoords o.val))
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk <;> apply Continuous.subtype_mk
    · exact (continuous_fst.comp ((ThreeStageSmoothAtlas.contDiff_childCoord n tw δ).continuous.comp continuous_subtype_val))
    · exact (continuous_snd.comp ((ThreeStageSmoothAtlas.contDiff_childCoord n tw δ).continuous.comp continuous_subtype_val))
  continuous_invFun := by
    apply Continuous.subtype_mk
    have hc : Continuous (fun o : closedOutsideTarget (n := n) tw δ ε τ =>
      (⟨outsideCoords o.val,o.property.1⟩ : childDomJ (2*Real.pi*τ))) :=
        (SBase.continuous_outsideCoords.comp continuous_subtype_val).subtype_mk _
    exact ((ThreeStageSmoothAtlas.contDiffOn_childInvJ n tw δ (2*Real.pi*τ)).continuousOn.domRestrict).comp hc

theorem closedChildOutside_open (tw : ℤ) {δ ε τ : ℝ} (hδ : 0 < δ) (hε : ε < 1/16) :
    IsOpenEmbedding (fun q : closedChildWindow δ ε τ => childOutside (n := n) tw hδ hε q q.property.1) :=
  (closedOutsideTarget_open tw δ ε τ).isOpenEmbedding_subtypeVal.comp (closedOutsideHomeo tw hδ hε).isOpenEmbedding

theorem childHalf_closed_open (sign : Fin n → Bool) {δ : ℝ} (hδ : 0 < δ) (C : ChildHalf sign δ)
    {ε : ℝ} (hle : ε ≤ C.ε) (hε : ε < 1/16) (τ : ℝ) :
    IsOpenEmbedding (fun q : closedChildWindow δ ε τ => C.G q) := by
  let f := fun q : closedChildWindow δ ε τ => childOutside (n := n) (FiniteCorrectedOuterMark.correction sign) hδ hε q q.property.1
  have hf := closedChildOutside_open (n := n) (τ := τ) (FiniteCorrectedOuterMark.correction sign) hδ hε
  have hS : ∀ q, f q ∈ FiniteKinkPlumbing.outerOpen n := fun q =>
    SBase.childOutside_outerOpen _ hδ hε q q.property.1
  have he := (FiniteKinkPlumbing.isOpenEmbedding_outerOpenMap sign).comp (SBase.open_codRestrict f hf _ hS)
  have hfun : (fun q : closedChildWindow δ ε τ => C.G q) =
      FiniteKinkPlumbing.outerOpenMap sign ∘ (fun q => (⟨f q,hS q⟩ : FiniteKinkPlumbing.outerOpen n)) := by
    funext q
    apply outsideRep_unique sign (C.coordinates.1 q ⟨q.property.1.1,lt_of_lt_of_le q.property.1.2.1 hle,q.property.1.2.2⟩)
    exact ⟨f q,rfl,rfl⟩
  rw [hfun]
  exact he
end Poincare4D.SBA5.R2
