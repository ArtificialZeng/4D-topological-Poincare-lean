import SBaseChildChart

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.SBase
open SmoothStageLead (H4 Compat childPiece phaseWindow argNear)
open GlobalSelfPlumbing (Ambient normalRadius)
open InteriorHalfSpace (E4 modelChart)
open GlobalPlumbingInteriorAtlas (ambientEquiv)
open ThreeStageSmoothAtlas (expMap logMap)
variable {n : ℕ}

theorem piece_positive {δ ε τ θ : ℝ} {q : Ambient}
    (hq : q ∈ childPiece δ ε θ ∩ phaseWindow τ) : q ∈ childPositive δ ε τ :=
  ⟨⟨⟨hq.1.2.1.le, (abs_lt.mp hq.1.1.1).2,
    hq.1.1.2.2.resolve_left (not_le_of_gt hq.1.2.1)⟩, hq.1.2.1⟩, hq.2⟩

theorem childChart_reads (sign : Fin n → Bool) {δ ε : ℝ} (hδ : 0 < δ) (hε0 : 0 < ε) (hε : ε < 1/16)
    (τ θ : ℝ) (x : Block sign) (hx : x ∈ (childChart sign hδ hε0 hε τ θ).source) :
    x ∈ FiniteKinkBoundary.boundarySet sign ↔ (childChart sign hδ hε0 hε τ θ x).val 0 = 0 := by
  rw [childChart_source] at hx
  obtain ⟨q,hq,rfl⟩ := hx
  rw [childChart_apply _ _ _ _ _ _ _ hq]
  change childMap sign hδ hε0 hε q ∈ FiniteKinkBoundary.boundarySet sign ↔ δ - ‖q.2‖ = 0
  rw [childMap_boundary sign hδ hε0 hε q (piece_positive hq).1.1 hq.1.2.1]
  constructor <;> intro h <;> linarith

/-- Ambient coordinate data sufficient for two boundary charts carried by the
same injective outside representative. Smoothness is required at actual points. -/
structure OutsideCoordinates (sign : Fin n → Bool) (e : Chart sign) where
  F : E4 → Ambient
  G : Ambient → E4
  inverse : ∀ u ∈ e.target, OutsideRep sign (F u.val) (e.symm u)
  forward : ∀ o : FiniteKinkPorts.Outside n,
    FiniteKinkPlumbing.outsideInclusion sign o ∈ e.source →
    (e (FiniteKinkPlumbing.outsideInclusion sign o)).val = G (outsideCoords o)
  smooth_inverse : ∀ y : E4, (𝓡∂ 4).symm y ∈ e.target → y ∈ range (𝓡∂ 4) → ContDiffAt ℝ ∞ F y
  smooth_forward : ∀ o : FiniteKinkPorts.Outside n,
    FiniteKinkPlumbing.outsideInclusion sign o ∈ e.source → ContDiffAt ℝ ∞ G (outsideCoords o)

theorem outside_coordinates_transition (sign : Fin n → Bool) {e e' : Chart sign}
    (A : OutsideCoordinates sign e) (B : OutsideCoordinates sign e') :
    ContDiffOn ℝ ∞ ((𝓡∂ 4) ∘ (e.symm ≫ₕ e') ∘ (𝓡∂ 4).symm)
      ((𝓡∂ 4).symm ⁻¹' (e.symm ≫ₕ e').source ∩ range (𝓡∂ 4)) := by
  let S := (𝓡∂ 4).symm ⁻¹' (e.symm ≫ₕ e').source ∩ range (𝓡∂ 4)
  have info (y : E4) (hy : y ∈ S) :
      (∀ f : E4 → E4, f = B.G ∘ A.F → ContDiffAt ℝ ∞ f y) ∧
      (((𝓡∂ 4) ∘ (e.symm ≫ₕ e') ∘ (𝓡∂ 4).symm) y = B.G (A.F y)) := by
    have hu := hy.1
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hu
    have hyv : ((𝓡∂ 4).symm y).val = y := (𝓡∂ 4).right_inv hy.2
    obtain ⟨o, ho, hx⟩ := A.inverse _ hu.1
    have hos : FiniteKinkPlumbing.outsideInclusion sign o ∈ e'.source := by rw [← hx]; exact hu.2
    change outsideCoords o = A.F (((𝓡∂ 4).symm y).val) at ho
    have hG := B.smooth_forward o hos
    rw [ho, hyv] at hG
    refine ⟨?_, ?_⟩
    · intro f hf
      rw [hf]
      exact hG.comp y (A.smooth_inverse y hu.1 hy.2)
    · change (e' (e.symm ((𝓡∂ 4).symm y))).val = _
      rw [hx, B.forward o hos, ho, hyv]
  have hs : ContDiffOn ℝ ∞ (B.G ∘ A.F) S := fun y hy => ((info y hy).1 _ rfl).contDiffWithinAt
  exact hs.congr fun y hy => (info y hy).2

theorem outside_coordinates_compat (sign : Fin n → Bool) {e e' : Chart sign}
    (A : OutsideCoordinates sign e) (B : OutsideCoordinates sign e') : Compat e e' := by
  refine mem_groupoid_of_pregroupoid.mpr ⟨outside_coordinates_transition sign A B, ?_⟩
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  exact outside_coordinates_transition sign B A

theorem blockPatch_compat (sign : Fin n → Bool) (i j : Option (FiniteKinkPorts.Label n)) :
    Compat (blockPatch sign i).half (blockPatch sign j).half := by
  obtain ⟨f,hf,he⟩ := (ThreeStageSmoothAtlas.blockFamily sign).trans i j
  obtain ⟨g,hg,he'⟩ := (ThreeStageSmoothAtlas.blockFamily sign).trans j i
  exact SmoothStageLead.AmbientPatch.half_compat (blockPatch sign i) (blockPatch sign j) f g hf hg
    (fun p q h => he p q (Subtype.ext h)) (fun p q h => he' p q (Subtype.ext h))

def sheetQE (δ : ℝ) (y : E4) : Ambient :=
  (Complex.equivRealProdCLM.symm (y 1, y 2), (δ - y 0) • ThreeStageSmoothAtlas.expI (y 3))

def childF (n : ℕ) (tw : ℤ) (δ : ℝ) (y : E4) : Ambient :=
  ThreeStageSmoothAtlas.childCoord n tw δ (sheetQE δ y)

def childG (n : ℕ) (tw : ℤ) (δ τ θ : ℝ) (z : Ambient) : E4 :=
  let q := ThreeStageSmoothAtlas.childInvJ n tw δ (2 * Real.pi * τ) z
  !₂[δ - ‖q.2‖, q.1.re, q.1.im, argNear θ q.2]

theorem childF_smooth (n : ℕ) (tw : ℤ) (δ : ℝ) : ContDiff ℝ ∞ (childF n tw δ) := by
  apply (ThreeStageSmoothAtlas.contDiff_childCoord n tw δ).comp
  unfold sheetQE
  have hc := ThreeStageSmoothAtlas.contDiff_expI
  fun_prop

theorem child_outside_info (sign : Fin n → Bool) {δ ε : ℝ} (hδ : 0 < δ) (hε0 : 0 < ε) (hε : ε < 1/16)
    (τ θ : ℝ) (o : FiniteKinkPorts.Outside n)
    (ho : FiniteKinkPlumbing.outsideInclusion sign o ∈ (childChart sign hδ hε0 hε τ θ).source) :
    ∃ q ∈ childPiece δ ε θ ∩ phaseWindow τ,
      outsideCoords o = ThreeStageSmoothAtlas.childCoord n (FiniteCorrectedOuterMark.correction sign) δ q ∧
      childMap sign hδ hε0 hε q = FiniteKinkPlumbing.outsideInclusion sign o := by
  rw [childChart_source] at ho
  obtain ⟨q,hq,he⟩ := ho
  refine ⟨q,hq,?_,he⟩
  have hh := childMap_eq sign hδ hε0 hε q (piece_positive hq).1.1
  have ho' := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective (hh.symm.trans he)
  exact (congrArg outsideCoords ho').symm

def childOutsideCoordinates (sign : Fin n → Bool) {δ ε : ℝ} (hδ : 0 < δ) (hε0 : 0 < ε) (hε : ε < 1/16)
    (τ θ : ℝ) : OutsideCoordinates sign (childChart sign hδ hε0 hε τ θ) where
  F := childF n (FiniteCorrectedOuterMark.correction sign) δ
  G := childG n (FiniteCorrectedOuterMark.correction sign) δ τ θ
  inverse u hu := by
    rw [childChart_target] at hu
    let q := sheetQ δ u
    have hq : q ∈ childClosed δ ε := (piece_positive (sheetQ_piece hε0 ⟨u,hu⟩)).1.1
    refine ⟨childOutside (FiniteCorrectedOuterMark.correction sign) hδ hε q hq, ?_, ?_⟩
    · rfl
    · exact (childChart_symm_apply sign hδ hε0 hε τ θ u hu).trans (childMap_eq sign hδ hε0 hε q hq)
  forward o ho := by
    obtain ⟨q,hq,hcoords,he⟩ := child_outside_info sign hδ hε0 hε τ θ o ho
    have hwin := child_window_bound (piece_positive hq)
    have hinv := ThreeStageSmoothAtlas.childInvJ_childCoord n (FiniteCorrectedOuterMark.correction sign) hδ
      (hwin.trans (by linarith [Real.pi_pos])) (child_R_bound hε (piece_positive hq).1.1)
    rw [← he, childChart_apply sign hδ hε0 hε τ θ q hq]
    unfold childG
    rw [hcoords, hinv]
  smooth_inverse y _ _ := (childF_smooth n (FiniteCorrectedOuterMark.correction sign) δ).contDiffAt
  smooth_forward o ho := by
    obtain ⟨q,hq,hcoords,he⟩ := child_outside_info sign hδ hε0 hε τ θ o ho
    let tw := FiniteCorrectedOuterMark.correction sign
    let inv := ThreeStageSmoothAtlas.childInvJ n tw δ (2 * Real.pi * τ)
    have hwin := child_window_bound (piece_positive hq)
    have hR : q.1.im < FiniteKinkPorts.outerRadius n := child_R_bound hε (piece_positive hq).1.1
    have hinv : inv (outsideCoords o) = q := by
      rw [hcoords]
      exact ThreeStageSmoothAtlas.childInvJ_childCoord n tw hδ (hwin.trans (by linarith [Real.pi_pos])) hR
    have hdom : outsideCoords o ∈ ThreeStageSmoothAtlas.childDomJ (2 * Real.pi * τ) := by
      rw [hcoords]
      exact ThreeStageSmoothAtlas.childCoord_mem_domJ n tw δ hwin hR
    have hi : ContDiffAt ℝ ∞ inv (outsideCoords o) :=
      (ThreeStageSmoothAtlas.contDiffOn_childInvJ n tw δ (2 * Real.pi * τ)).contDiffAt
        ((ThreeStageSmoothAtlas.isOpen_childDomJ _).mem_nhds hdom)
    have hz : q.2 ≠ 0 := fun h => Complex.slitPlane_ne_zero hq.1.2.2 (by rw [h, zero_mul])
    have hn : ContDiffAt ℝ ∞ (fun z : Ambient => ‖(inv z).2‖) (outsideCoords o) :=
      (contDiffAt_norm ℝ (by rw [hinv]; exact hz)).comp _ (contDiffAt_snd.comp _ hi)
    have ha : ContDiffAt ℝ ∞ (fun z : Ambient => argNear θ (inv z).2) (outsideCoords o) :=
      (ThreeStageSmoothAtlas.cda_argAt θ (by rw [hinv]; exact hq.1.2.2)).comp _ (contDiffAt_snd.comp _ hi)
    change ContDiffAt ℝ ∞ (fun z : Ambient => !₂[δ - ‖(inv z).2‖, (inv z).1.re,
      (inv z).1.im, argNear θ (inv z).2]) (outsideCoords o)
    apply (contDiffAt_piLp 2).mpr
    intro i
    fin_cases i
    · exact contDiffAt_const.sub hn
    · exact Complex.reCLM.contDiff.contDiffAt.comp _ (contDiffAt_fst.comp _ hi)
    · exact Complex.imCLM.contDiff.contDiffAt.comp _ (contDiffAt_fst.comp _ hi)
    · exact ha

def noneOutsideCoordinates (sign : Fin n → Bool) : OutsideCoordinates sign (blockPatch sign none).half where
  F := fun y => ambientEquiv.symm (logMap y)
  G := fun z => expMap (ambientEquiv z)
  inverse u hu := by
    obtain ⟨p,rfl⟩ := (blockPatch sign none).half_target_mem hu
    refine ⟨FiniteNormalGerms.outsideLift p, ?_, ?_⟩
    · change p.val = ambientEquiv.symm (logMap ((modelChart (ambientEquiv p.val)).val))
      rw [ThreeStageSmoothAtlas.modelChart_val, SmoothStageLead.AmbientPatch.logMap_expMap,
        ContinuousLinearEquiv.symm_apply_apply]
    · exact (blockPatch sign none).half_symm_apply p
  forward o ho := by
    rw [SmoothStageLead.AmbientPatch.half_source] at ho
    obtain ⟨p,hp⟩ := ho
    have he : FiniteNormalGerms.outsideLift p = o :=
      (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective hp
    have hc : p.val = outsideCoords o := congrArg outsideCoords he
    rw [← hp, SmoothStageLead.AmbientPatch.half_apply, ThreeStageSmoothAtlas.modelChart_val, hc]
  smooth_inverse y hy hyr := by
    have hp := (blockPatch sign none).half_target_pos hy
    have he : ((𝓡∂ 4).symm y).val = y := (𝓡∂ 4).right_inv hyr
    rw [he] at hp
    have hl := ThreeStageSmoothAtlas.contDiffOn_logMap.contDiffAt
      ((isOpen_lt continuous_const (by fun_prop)).mem_nhds hp)
    exact ambientEquiv.symm.contDiff.contDiffAt.comp y hl
  smooth_forward _ _ :=
    (ThreeStageSmoothAtlas.contDiff_expMap.comp ambientEquiv.contDiff).contDiffAt

theorem blockPatch_source_interior (sign : Fin n → Bool) (i : Option (FiniteKinkPorts.Label n))
    {x : Block sign} (hx : x ∈ (blockPatch sign i).half.source) :
    x ∉ FiniteKinkBoundary.boundarySet sign := by
  rw [SmoothStageLead.AmbientPatch.half_source] at hx
  obtain ⟨p,rfl⟩ := hx
  exact (ThreeStageSmoothAtlas.blockMap sign i p).property

theorem good_of_none (sign : Fin n → Bool) (e : Chart sign)
    (hr : ∀ x ∈ e.source, x ∈ FiniteKinkBoundary.boundarySet sign ↔ (e x).val 0 = 0)
    (hc : Compat e (blockPatch sign none).half)
    (hi : ∀ x ∈ e.source, x ∉ FiniteKinkBoundary.boundarySet sign → x ∈ (blockPatch sign none).half.source) :
    GoodChart sign e := by
  refine ⟨hr, fun i => SmoothStageLead.compat_of_local ?_⟩
  intro y hy
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hy
  have hx : e.symm y ∈ e.source := e.map_target hy.1
  exact ⟨(blockPatch sign none).half, hi _ hx (blockPatch_source_interior sign i hy.2),
    hc, blockPatch_compat sign none i⟩

theorem childChart_good (sign : Fin n → Bool) {δ ε : ℝ} (hδ : 0 < δ) (hε0 : 0 < ε) (hε : ε < 1/16)
    (τ θ : ℝ) : GoodChart sign (childChart sign hδ hε0 hε τ θ) := by
  apply good_of_none sign _ (childChart_reads sign hδ hε0 hε τ θ)
    (outside_coordinates_compat sign (childOutsideCoordinates sign hδ hε0 hε τ θ) (noneOutsideCoordinates sign))
  intro x hx hnb
  rw [childChart_source] at hx
  obtain ⟨q,hq,rfl⟩ := hx
  have hcl := (piece_positive hq).1.1
  have hn : ‖q.2‖ < δ := lt_of_le_of_ne hcl.2.2 (by
    intro he
    apply hnb
    exact (childMap_boundary sign hδ hε0 hε q hcl hq.1.2.1).mpr he)
  obtain ⟨h,he⟩ := (childMap_coordinates sign hδ hε0 hε).2 q hcl hq.1.2.1 hn
  rw [SmoothStageLead.AmbientPatch.half_source]
  exact ⟨⟨_,h⟩,he.symm⟩

def normalF (θ : ℝ) (y : E4) : Ambient :=
  (Complex.equivRealProdCLM.symm (y 1, y 2), (normalRadius - y 0) • ThreeStageSmoothAtlas.expI (θ + y 3))
def normalG (θ : ℝ) (z : Ambient) : E4 :=
  !₂[normalRadius - ‖z.2‖, z.1.re, z.1.im, argNear θ z.2 - θ]

theorem polar_slit {r a c : ℝ} (hr : 0 < r) (ha : |a-c| < Real.pi) :
    (r • (Circle.exp a : ℂ)) * (Circle.exp (-c) : ℂ) ∈ Complex.slitPlane := by
  have harg := ThreeStageSmoothAtlas.argAt_polar hr ha
  have hb : Complex.arg ((r • (Circle.exp a : ℂ)) * (Circle.exp (-c) : ℂ)) < Real.pi := by
    change c + Complex.arg ((r • (Circle.exp a : ℂ)) * (Circle.exp (-c) : ℂ)) = a at harg
    linarith [(abs_lt.mp ha).2]
  apply Complex.mem_slitPlane_iff_arg.mpr
  refine ⟨ne_of_lt hb, mul_ne_zero ?_ (Circle.coe_ne_zero _)⟩
  exact smul_ne_zero hr.ne' (Circle.coe_ne_zero _)

theorem normalG_F {θ η : ℝ} {c : ℂ} (hη : η < normalRadius) (u : normalDomain (n := n) c η) :
    normalG θ (normalF θ u.val.val) = u.val.val := by
  have hr : 0 < normalRadius - u.val.val 0 := sub_pos.mpr (u.property.1.trans hη)
  have hn : ‖(normalF θ u.val.val).2‖ = normalRadius - u.val.val 0 := by
    rw [normalF, norm_smul, ThreeStageSmoothAtlas.norm_expI, mul_one, Real.norm_of_nonneg hr.le]
  have ha : argNear θ (normalF θ u.val.val).2 = θ + u.val.val 3 :=
    ThreeStageSmoothAtlas.argAt_polar hr (by simpa using u.property.2.2.2)
  ext i
  fin_cases i
  · change normalRadius - ‖(normalF θ u.val.val).2‖ = u.val.val 0
    rw [hn]
    ring
  · rfl
  · rfl
  · change argNear θ (normalF θ u.val.val).2 - θ = u.val.val 3
    rw [ha]
    ring

theorem normal_info (sign : Fin n → Bool) (c : ℂ) (θ η : ℝ) (e : Chart sign)
    (ht : e.target = normalDomain (n := n) c η)
    (hf : ∀ u ∈ normalDomain (n := n) c η, OutsideRep sign (normalF θ u.val) (e.symm u))
    (o : FiniteKinkPorts.Outside n) (ho : FiniteKinkPlumbing.outsideInclusion sign o ∈ e.source) :
    outsideCoords o = normalF θ (e (FiniteKinkPlumbing.outsideInclusion sign o)).val := by
  have hv := e.map_source ho
  rw [ht] at hv
  obtain ⟨op,hc,hx⟩ := hf _ hv
  have hh : op = o := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective (hx.symm.trans (e.left_inv ho))
  exact (congrArg outsideCoords hh).symm.trans hc

def normalOutsideCoordinates (sign : Fin n → Bool) (c : ℂ) (θ η : ℝ) (hη : η < normalRadius)
    (e : Chart sign) (ht : e.target = normalDomain (n := n) c η)
    (hf : ∀ u ∈ normalDomain (n := n) c η, OutsideRep sign (normalF θ u.val) (e.symm u)) : OutsideCoordinates sign e where
  F := normalF θ
  G := normalG θ
  inverse u hu := hf u (by rwa [← ht])
  forward o ho := by
    rw [normal_info sign c θ η e ht hf o ho]
    exact (normalG_F hη ⟨e (FiniteKinkPlumbing.outsideInclusion sign o), by rw [← ht]; exact e.map_source ho⟩).symm
  smooth_inverse y _ _ := by
    have hc := ThreeStageSmoothAtlas.contDiff_expI
    unfold normalF
    fun_prop
  smooth_forward o ho := by
    let u : normalDomain (n := n) c η := ⟨e (FiniteKinkPlumbing.outsideInclusion sign o), by rw [← ht]; exact e.map_source ho⟩
    have hc : outsideCoords o = normalF θ u.val.val := normal_info sign c θ η e ht hf o ho
    have hr : 0 < normalRadius - u.val.val 0 := sub_pos.mpr (u.property.1.trans hη)
    have hz : (outsideCoords o).2 ≠ 0 := by rw [hc]; exact smul_ne_zero hr.ne' (Circle.coe_ne_zero _)
    have hs : (outsideCoords o).2 * (Circle.exp (-θ) : ℂ) ∈ Complex.slitPlane := by
      rw [hc]
      exact polar_slit hr (by simpa using u.property.2.2.2)
    have hn : ContDiffAt ℝ ∞ (fun z : Ambient => ‖z.2‖) (outsideCoords o) :=
      (contDiffAt_norm ℝ hz).comp _ contDiffAt_snd
    have ha : ContDiffAt ℝ ∞ (fun z : Ambient => argNear θ z.2) (outsideCoords o) :=
      (ThreeStageSmoothAtlas.cda_argAt θ hs).comp _ contDiffAt_snd
    apply (contDiffAt_piLp 2).mpr
    intro i
    fin_cases i
    · exact contDiffAt_const.sub hn
    · exact Complex.reCLM.contDiff.contDiffAt.comp _ contDiffAt_fst
    · exact Complex.imCLM.contDiff.contDiffAt.comp _ contDiffAt_fst
    · exact ha.sub contDiffAt_const

theorem childChart_normal_compat (sign : Fin n → Bool) {δ ε : ℝ} (hδ : 0 < δ) (hε0 : 0 < ε) (hε : ε < 1/16)
    (τ θ cθ η : ℝ) (c : ℂ) (e : Chart sign) (hη : η < normalRadius)
    (he : NormalChart sign c cθ η e) : Compat (childChart sign hδ hε0 hε τ θ) e :=
  outside_coordinates_compat sign (childOutsideCoordinates sign hδ hε0 hε τ θ)
    (normalOutsideCoordinates sign c cθ η hη e he.1 he.2.1)

theorem a4_holds : A4 := by
  intro n sign δ hδ
  let ε := min (δ/2) (1/32)
  have hp : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have hd : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have he : ε < 1/16 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨ε,hp,hd,he,childMap sign hδ hp he,childMap_coordinates sign hδ hp he,
    fun _ => childMap_open sign hδ hp he, childMap_trace sign hδ hp he, childMap_boundary sign hδ hp he, ?_⟩
  intro τ θ
  refine ⟨childChart sign hδ hp he τ θ, childChart_source sign hδ hp he τ θ,
    childChart_apply sign hδ hp he τ θ, childChart_good sign hδ hp he τ θ, ?_⟩
  intro c θ' η e _ hη hn
  exact childChart_normal_compat sign hδ hp he τ θ θ' η c e hη hn

end Poincare4D.SBase

