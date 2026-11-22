import H2NBallCollars
import H2NWallReadR2
import A2XSmooth

/-! T4(b), short slabs (geometry & collars): explicit diffeomorphism from `BallCyl`
to any single coordinate-ball slab `ballSlab`, transporting `CorneredPiece` and
all three `CollaredFace`s (`lower`, `upper`, `side`). -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace WithLp
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K DifferentialGeometry.Topology TriadContractR5
open Poincare4D.H2K.CoordinateFootprint
open CompactTriadInterface (Corner5 triadModel CollaredFace)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

local instance : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩

/-- Single coordinate-ball short slab at index `i`. -/
def ballSlab (O : AnchoredOutput seed) (i : ℕ) (B : H2L.CoordinateFootprint (P ⊕ U)) : RelTriad U :=
  footprintTriad (boundaryCollar U) B.carrier B.compact collarZero (shortDepth O i) (shortDepth_pos O i)

/-- Explicit smooth parameterization `Ball4 → B.carrier`. -/
def ballToBase (B : H2L.CoordinateFootprint (P ⊕ U)) (u : Ball4) : P ⊕ U :=
  (chartAt Euclidean4 B.centre).symm (chartAt Euclidean4 B.centre B.centre + B.radius • u.val)

theorem ballToBase_mem (B : H2L.CoordinateFootprint (P ⊕ U)) (u : Ball4) :
    ballToBase B u ∈ B.carrier := by
  let e := chartAt Euclidean4 B.centre
  refine ⟨e B.centre + B.radius • u.val,?_,rfl⟩
  rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg B.positive.le]
  have hu : ‖u.val‖ ≤ 1 := mem_closedBall_zero_iff.1 u.property
  nlinarith [B.positive]

theorem ballToBase_mem_target (B : H2L.CoordinateFootprint (P ⊕ U)) (u : Ball4) :
    chartAt Euclidean4 B.centre B.centre + B.radius • u.val ∈ (chartAt Euclidean4 B.centre).target := by
  apply B.target
  rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg B.positive.le]
  nlinarith [mem_closedBall_zero_iff.1 u.property,B.positive]

private def ballToBaseInv (B : H2L.CoordinateFootprint (P ⊕ U)) (p : B.carrier) : Ball4 :=
  ⟨B.radius⁻¹ • (chartAt Euclidean4 B.centre p.val - chartAt Euclidean4 B.centre B.centre),by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (inv_nonneg.2 B.positive.le)]
    have hd := (markFootprintDepth_read B (mark_footprint_source B p.property)).1 p.property
    unfold markFootprintDepth at hd
    have hn : ‖chartAt Euclidean4 B.centre p.val - chartAt Euclidean4 B.centre B.centre‖ ≤ B.radius := by
      nlinarith [norm_nonneg (chartAt Euclidean4 B.centre p.val - chartAt Euclidean4 B.centre B.centre),B.positive]
    calc B.radius⁻¹ * ‖chartAt Euclidean4 B.centre p.val - chartAt Euclidean4 B.centre B.centre‖
        ≤ B.radius⁻¹ * B.radius := mul_le_mul_of_nonneg_left hn (inv_nonneg.2 B.positive.le)
      _ = 1 := inv_mul_cancel₀ B.positive.ne'⟩

def ballToBaseHomeo (B : H2L.CoordinateFootprint (P ⊕ U)) : Ball4 ≃ₜ B.carrier where
  toFun u := ⟨ballToBase B u,ballToBase_mem B u⟩
  invFun := ballToBaseInv B
  left_inv u := by
    apply Subtype.ext; dsimp only [ballToBase,ballToBaseInv]
    rw [(chartAt Euclidean4 B.centre).right_inv (ballToBase_mem_target B u),add_sub_cancel_left,
      smul_smul,inv_mul_cancel₀ B.positive.ne',one_smul]
  right_inv p := by
    apply Subtype.ext; dsimp only [ballToBase,ballToBaseInv]
    rw [smul_smul,mul_inv_cancel₀ B.positive.ne',one_smul,add_sub_cancel,
      (chartAt Euclidean4 B.centre).left_inv (mark_footprint_source B p.property)]
  continuous_toFun := ((chartAt Euclidean4 B.centre).continuousOn_symm.comp_continuous
    (continuous_const.add (continuous_subtype_val.const_smul B.radius)) (ballToBase_mem_target B)).subtype_mk _
  continuous_invFun := ((((chartAt Euclidean4 B.centre).continuousOn.comp_continuous continuous_subtype_val
    (fun p => mark_footprint_source B p.property)).sub continuous_const).const_smul B.radius⁻¹).subtype_mk _

theorem ballToBase_frontier_iff (B : H2L.CoordinateFootprint (P ⊕ U)) (u : Ball4) :
    ballToBase B u ∈ frontier B.carrier ↔ ‖u.val‖ = 1 := by
  let e := chartAt Euclidean4 B.centre
  have hmem := ballToBase_mem B u; have hsrc := mark_footprint_source B hmem
  have hdiff : e (ballToBase B u) - e B.centre = B.radius • u.val := by
    dsimp only [ballToBase]; rw [e.right_inv (ballToBase_mem_target B u),add_sub_cancel_left]
  have hdepth : markFootprintDepth B (ballToBase B u) = B.radius ^ 2 * (1 - ‖u.val‖ ^ 2) := by
    unfold markFootprintDepth; rw [hdiff,norm_smul,Real.norm_of_nonneg B.positive.le]; ring
  constructor
  · intro hf; have hz := markFootprintDepth_zero B hf; rw [hdepth] at hz
    have h1 : 1 - ‖u.val‖ ^ 2 = 0 := (mul_eq_zero.1 hz).resolve_left (pow_ne_zero 2 B.positive.ne')
    nlinarith [norm_nonneg u.val]
  · intro hu; refine ⟨subset_closure hmem,fun hint => ?_⟩
    obtain ⟨V,hVB,hV,huV⟩ := mem_interior.1 hint
    have heV : IsOpen (e '' (V ∩ e.source)) := e.isOpen_image_of_subset_source (hV.inter e.open_source) inter_subset_right
    have hz0 : e B.centre + B.radius • u.val ∈ e '' (V ∩ e.source) :=
      ⟨ballToBase B u,⟨huV,hsrc⟩,e.right_inv (ballToBase_mem_target B u)⟩
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.1 heV _ hz0
    let w : Euclidean4 := e B.centre + (B.radius + ε / 2) • u.val
    have hw : w ∈ e '' (V ∩ e.source) := hball (by
      rw [Metric.mem_ball,dist_eq_norm,show w - (e B.centre + B.radius • u.val) = (ε / 2) • u.val by dsimp [w]; rw [add_smul]; abel,
        norm_smul,hu,mul_one,Real.norm_of_nonneg (by linarith)]; linarith)
    obtain ⟨q,⟨hqV,hqS⟩,hqE⟩ := hw
    have hqD := (markFootprintDepth_read B hqS).1 (hVB hqV)
    unfold markFootprintDepth at hqD
    rw [hqE,add_sub_cancel_left,norm_smul,hu,mul_one,Real.norm_of_nonneg (by linarith [B.positive])] at hqD
    nlinarith [B.positive]

def unitToWidth (d : WidthTwo) (hd : 0 < (d : ℝ)) (t : unitInterval) : WidthTwo :=
  ⟨(d : ℝ) * (t : ℝ),⟨mul_nonneg hd.le t.property.1,
    (mul_le_of_le_one_right hd.le t.property.2).trans d.property.2⟩⟩

def unitToWidthHomeo (d : WidthTwo) (hd : 0 < (d : ℝ)) : unitInterval ≃ₜ Icc collarZero d where
  toFun t := ⟨unitToWidth d hd t,⟨mul_nonneg hd.le t.property.1,mul_le_of_le_one_right hd.le t.property.2⟩⟩
  invFun a := ⟨(a.val : ℝ) / (d : ℝ),⟨div_nonneg a.property.1 hd.le,(div_le_one hd).2 a.property.2⟩⟩
  left_inv t := Subtype.ext (mul_div_cancel_left₀ (t : ℝ) hd.ne')
  right_inv a := Subtype.ext (Subtype.ext (mul_div_cancel₀ (a.val : ℝ) hd.ne'))
  continuous_toFun := ((continuous_const.mul continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).div_const _).subtype_mk _

def ballSlabHomeo (O : AnchoredOutput seed) (i : ℕ) (B : H2L.CoordinateFootprint (P ⊕ U)) :
    BallCyl ≃ₜ (ballSlab O i B).carrier :=
  ((ballToBaseHomeo B).prodCongr (unitToWidthHomeo (shortDepth O i) (shortDepth_pos O i))).trans
    ((Homeomorph.Set.prod B.carrier (Icc collarZero (shortDepth O i))).symm.trans
      ((boundaryCollar U).embedding.homeomorphImage (B.carrier ×ˢ Icc collarZero (shortDepth O i))))

theorem ballSlabHomeo_val (O : AnchoredOutput seed) (i : ℕ) (B : H2L.CoordinateFootprint (P ⊕ U))
    (x : BallCyl) : (ballSlabHomeo O i B x).val =
      (boundaryCollar U).map (ballToBase B x.1,unitToWidth (shortDepth O i) (shortDepth_pos O i) x.2) := rfl

private theorem ballToBase_smooth (B : H2L.CoordinateFootprint (P ⊕ U)) :
    ContMDiff (𝓡∂ 4) 𝓘(ℝ,Euclidean4) ∞ (ballToBase B) := fun u =>
  ((contMDiffOn_chart_symm (I := 𝓘(ℝ,Euclidean4)) (x := B.centre)).contMDiffAt
    ((chartAt Euclidean4 B.centre).open_target.mem_nhds (ballToBase_mem_target B u))).comp u
    (((contDiff_const (c := chartAt Euclidean4 B.centre B.centre)).add
      ((contDiff_const (c := B.radius)).smul contDiff_id)).contMDiff.contMDiffAt.comp u (ballVal_smooth u))

private theorem unitToWidth_smooth (d : WidthTwo) (hd : 0 < (d : ℝ)) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (unitToWidth d hd) :=
  contMDiff_iff_comp_subtypeVal_Icc.2 ⟨(continuous_const.mul continuous_subtype_val).subtype_mk _,
    contMDiff_const.mul contMDiff_subtypeVal_Icc⟩

private theorem ballSlab_val_tangent (O : AnchoredOutput seed) (i : ℕ)
    (B : H2L.CoordinateFootprint (P ⊕ U)) (x : BallCyl) :
    Injective (mfderiv triadModel nativeModel (fun y : BallCyl => (ballSlabHomeo O i B y).val) x) := by
  let e := chartAt Euclidean4 B.centre
  let d := shortDepth O i; let hd := shortDepth_pos O i
  have hB : Injective (mfderiv (𝓡∂ 4) 𝓘(ℝ,Euclidean4) (ballToBase B) x.1) := by
    have hcomp := mfderiv_comp (I := 𝓡∂ 4) (I' := 𝓘(ℝ,Euclidean4)) (I'' := 𝓘(ℝ,Euclidean4)) x.1
      ((contMDiffOn_chart (I := 𝓘(ℝ,Euclidean4)) (n := ∞) (x := B.centre)).contMDiffAt
        (e.open_source.mem_nhds (mark_footprint_source B (ballToBase_mem B x.1))) |>.mdifferentiableAt (by simp))
      ((ballToBase_smooth B x.1).mdifferentiableAt (by simp))
    have heq : (e ∘ ballToBase B) = fun v : Ball4 => e B.centre + B.radius • v.val :=
      funext fun v => e.right_inv (ballToBase_mem_target B v)
    rw [heq] at hcomp
    have hlin : mfderiv (𝓡∂ 4) 𝓘(ℝ,Euclidean4) (fun v : Ball4 => e B.centre + B.radius • v.val) x.1 =
        B.radius • mfderiv (𝓡∂ 4) 𝓘(ℝ,Euclidean4) (Subtype.val : Ball4 → Euclidean4) x.1 := by
      have hL : HasFDerivAt (fun w : Euclidean4 => e B.centre + B.radius • w)
          (B.radius • ContinuousLinearMap.id ℝ Euclidean4) x.1.val :=
        ((hasFDerivAt_id x.1.val).const_smul B.radius).const_add (e B.centre)
      have hc := mfderiv_comp (I := 𝓡∂ 4) (I' := 𝓘(ℝ,Euclidean4)) (I'' := 𝓘(ℝ,Euclidean4)) x.1
        hL.differentiableAt.mdifferentiableAt ((ballVal_smooth x.1).mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv,hL.fderiv] at hc; exact hc
    intro u v huv
    have h1 := congrArg (fun L => L u) (hcomp.symm.trans hlin)
    have h2 := congrArg (fun L => L v) (hcomp.symm.trans hlin)
    exact ballVal_tangent x.1 (smul_right_injective _ B.positive.ne'
      (h1.symm.trans ((congrArg (mfderiv _ _ e (ballToBase B x.1)) huv).trans h2)))
  have hW : Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1) (unitToWidth d hd) x.2) := by
    have hd0 : (0 : ℝ) < (d : ℝ) := hd
    let Ld : ℝ →L[ℝ] ℝ := (d : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let Li : ℝ →L[ℝ] ℝ := (d : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ
    have h1 := mfderiv_comp (I := 𝓡∂ 1) (I' := 𝓡∂ 1) (I'' := 𝓘(ℝ)) x.2
      ((contMDiff_subtypeVal_Icc (n := ∞) (unitToWidth d hd x.2)).mdifferentiableAt (by simp))
      ((unitToWidth_smooth d hd x.2).mdifferentiableAt (by simp))
    have h2 := mfderiv_comp (I := 𝓡∂ 1) (I' := 𝓘(ℝ)) (I'' := 𝓘(ℝ)) x.2
      Ld.hasFDerivAt.differentiableAt.mdifferentiableAt ((contMDiff_subtypeVal_Icc (n := ∞) x.2).mdifferentiableAt (by simp))
    have hLi := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (I'' := 𝓘(ℝ)) (x.2 : ℝ)
      Li.hasFDerivAt.differentiableAt.mdifferentiableAt Ld.hasFDerivAt.differentiableAt.mdifferentiableAt
    have hinv : (Li ∘ Ld) = id := funext fun r => by simp [Li,Ld,inv_mul_cancel_left₀ hd0.ne']
    rw [hinv,mfderiv_id] at hLi
    obtain ⟨L,hL⟩ := (isImmersionOfComplement_subtypeVal_Icc (n := ∞)).isDiffImmersionAt (by simp) x.2
    intro u v huv
    have h3 : (mfderiv 𝓘(ℝ) 𝓘(ℝ) Ld (x.2 : ℝ)) (mfderiv (𝓡∂ 1) 𝓘(ℝ) Subtype.val x.2 u) =
        (mfderiv 𝓘(ℝ) 𝓘(ℝ) Ld (x.2 : ℝ)) (mfderiv (𝓡∂ 1) 𝓘(ℝ) Subtype.val x.2 v) :=
      (congrArg (fun f => f u) (h1.symm.trans h2)).symm.trans
        ((congrArg (mfderiv _ _ Subtype.val _) huv).trans (congrArg (fun f => f v) (h1.symm.trans h2)))
    have h4 := congrArg (mfderiv 𝓘(ℝ) 𝓘(ℝ) Li (Ld (x.2 : ℝ))) h3
    have hlu := congrArg (fun f => f (mfderiv (𝓡∂ 1) 𝓘(ℝ) Subtype.val x.2 u)) hLi
    have hlv := congrArg (fun f => f (mfderiv (𝓡∂ 1) 𝓘(ℝ) Subtype.val x.2 v)) hLi
    exact Function.LeftInverse.injective hL (hlu.trans (h4.trans hlv.symm))
  have hcol : Injective (mfderiv nativeModel nativeModel (boundaryCollar U).map
      (ballToBase B x.1,unitToWidth d hd x.2)) := by
    cases hp : ballToBase B x.1 with
    | inl p =>
      obtain ⟨L,hL⟩ := bottomStrip_split U (p,unitToWidth d hd x.2)
      have hcomp := mfderiv_comp (I := nativeModel) (I' := nativeModel) (I'' := nativeModel) (p,unitToWidth d hd x.2)
        ((boundaryCollar_smooth U (Sum.inl p,unitToWidth d hd x.2)).mdifferentiableAt (by simp))
        ((((ContMDiff.inl (I := 𝓘(ℝ,Euclidean4)) (n := ∞)).prodMap contMDiff_id) (p,unitToWidth d hd x.2)).mdifferentiableAt (by simp))
      rw [mfderiv_prodMap (hasMFDerivAt_inl.mdifferentiableAt) mdifferentiableAt_id,
        hasMFDerivAt_inl.mfderiv,mfderiv_id] at hcomp
      exact Function.LeftInverse.injective (g := L) (fun v => by
        change L (mfderiv nativeModel nativeModel (boundaryCollar U).map _ v) = v
        have hv : ((boundaryCollar U).map ∘ Prod.map Sum.inl id) = bottomStrip U := rfl
        rw [hv] at hcomp; have h1 := congrArg (fun f => f v) hcomp
        change mfderiv nativeModel nativeModel (bottomStrip U) (p,unitToWidth d hd x.2) v =
          mfderiv nativeModel nativeModel (boundaryCollar U).map (Sum.inl p,unitToWidth d hd x.2) v at h1
        rw [← h1]; exact hL v)
    | inr u =>
      obtain ⟨L,hL⟩ := topStrip_split U (u,unitToWidth d hd x.2)
      have hcomp := mfderiv_comp (I := nativeModel) (I' := nativeModel) (I'' := nativeModel) (u,unitToWidth d hd x.2)
        ((boundaryCollar_smooth U (Sum.inr u,unitToWidth d hd x.2)).mdifferentiableAt (by simp))
        ((((ContMDiff.inr (I := 𝓘(ℝ,Euclidean4)) (n := ∞)).prodMap contMDiff_id) (u,unitToWidth d hd x.2)).mdifferentiableAt (by simp))
      rw [mfderiv_prodMap (hasMFDerivAt_inr.mdifferentiableAt) mdifferentiableAt_id,
        hasMFDerivAt_inr.mfderiv,mfderiv_id] at hcomp
      exact Function.LeftInverse.injective (g := L) (fun v => by
        change L (mfderiv nativeModel nativeModel (boundaryCollar U).map _ v) = v
        have hv : ((boundaryCollar U).map ∘ Prod.map Sum.inr id) = topStrip U := rfl
        rw [hv] at hcomp; have h1 := congrArg (fun f => f v) hcomp
        change mfderiv nativeModel nativeModel (topStrip U) (u,unitToWidth d hd x.2) v =
          mfderiv nativeModel nativeModel (boundaryCollar U).map (Sum.inr u,unitToWidth d hd x.2) v at h1
        rw [← h1]; exact hL v)
  have hm := mfderiv_comp (I := triadModel) (I' := nativeModel) (I'' := nativeModel) x
    ((boundaryCollar_smooth U _).mdifferentiableAt (by simp))
    (((ballToBase_smooth B).prodMap (unitToWidth_smooth d hd) x).mdifferentiableAt (by simp))
  rw [mfderiv_prodMap ((ballToBase_smooth B x.1).mdifferentiableAt (by simp))
    ((unitToWidth_smooth d hd x.2).mdifferentiableAt (by simp))] at hm
  rw [show (fun y : BallCyl => (ballSlabHomeo O i B y).val) =
      (boundaryCollar U).map ∘ Prod.map (ballToBase B) (unitToWidth d hd) from funext (ballSlabHomeo_val O i B),hm]
  exact hcol.comp fun ⟨a₁,a₂⟩ ⟨b₁,b₂⟩ h => Prod.ext (hB (congrArg Prod.fst h)) (hW (congrArg Prod.snd h))

def ballSlab_piece (O : AnchoredOutput seed) (i : ℕ) (B : H2L.CoordinateFootprint (P ⊕ U)) :
    CorneredPiece (ballSlab O i B).carrier := by
  let e := ballSlabHomeo O i B
  letI : ChartedSpace Corner5 (ballSlab O i B).carrier := carrierCharts (H := Corner5) e
  haveI hM : IsManifold triadModel ∞ (ballSlab O i B).carrier := carrier_manifold triadModel e
  let hD := carrierDiffeomorph triadModel e
  have hval : (Subtype.val : (ballSlab O i B).carrier → W U) =
      (fun y : BallCyl => (e y).val) ∘ hD.symm := funext fun x => by
    obtain ⟨y,rfl⟩ := e.surjective x; change (e y).val = (e (e.symm (e y))).val; rw [e.symm_apply_apply]
  have hf_sm : ContMDiff triadModel nativeModel ∞ (fun y : BallCyl => (e y).val) := by
    rw [show (fun y : BallCyl => (e y).val) =
      (boundaryCollar U).map ∘ Prod.map (ballToBase B) (unitToWidth _ (shortDepth_pos O i)) from funext (ballSlabHomeo_val O i B)]
    exact (boundaryCollar_smooth U).comp ((ballToBase_smooth B).prodMap (unitToWidth_smooth _ (shortDepth_pos O i)))
  refine ⟨inferInstance,hM,by rw [hval]; exact hf_sm.comp hD.symm.contMDiff,?_⟩
  intro x u v huv
  have h1 := mfderiv_comp (I := triadModel) (I' := triadModel) (I'' := nativeModel) x
    ((hf_sm (hD.symm x)).mdifferentiableAt (by simp)) ((hD.symm.contMDiff x).mdifferentiableAt (by simp))
  rw [← hval] at h1
  have hmid := ballSlab_val_tangent O i B (hD.symm x)
    ((congrArg (fun L => L u) h1).symm.trans (huv.trans (congrArg (fun L => L v) h1)))
  have hinv := mfderiv_comp (I := triadModel) (I' := triadModel) (I'' := triadModel) x
    ((hD.contMDiff (hD.symm x)).mdifferentiableAt (by simp)) ((hD.symm.contMDiff x).mdifferentiableAt (by simp))
  rw [show (hD ∘ hD.symm) = id from funext hD.apply_symm_apply,mfderiv_id] at hinv
  exact (congrArg (fun L => L u) hinv).trans
    ((congrArg (mfderiv triadModel triadModel hD (hD.symm x)) hmid).trans (congrArg (fun L => L v) hinv).symm)

def transportCollaredFace {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace Corner5 X] [IsManifold triadModel ∞ X] (e : X ≃ₜ Y) {A : Set X} {FA : Set Y}
    (hFA : ∀ x : X, e x ∈ FA ↔ x ∈ A) (C : CollaredFace X A) :
    letI := carrierCharts (H := Corner5) e; CollaredFace Y FA := by
  letI := carrierCharts (H := Corner5) e
  haveI : IsManifold triadModel ∞ Y := carrier_manifold triadModel e
  let hD := carrierDiffeomorph triadModel e
  letI := C.charts; haveI : IsManifold (𝓡∂ 4) ∞ A := C.manifold
  let eF : A ≃ₜ FA :=
    { toFun := fun a => ⟨e a.val,(hFA a.val).2 a.property⟩
      invFun := fun b => ⟨e.symm b.val,(hFA (e.symm b.val)).1 (by rw [e.apply_symm_apply]; exact b.property)⟩
      left_inv := fun a => Subtype.ext (e.symm_apply_apply a.val)
      right_inv := fun b => Subtype.ext (e.apply_symm_apply b.val)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  letI : ChartedSpace (EuclideanHalfSpace 4) FA := carrierCharts (H := EuclideanHalfSpace 4) eF
  haveI hMF : IsManifold (𝓡∂ 4) ∞ FA := carrier_manifold (𝓡∂ 4) eF
  let hDF := carrierDiffeomorph (𝓡∂ 4) eF
  have hsm : ContMDiff (𝓡∂ 4) triadModel ∞ (Subtype.val : FA → Y) := by
    rw [show (Subtype.val : FA → Y) = hD ∘ Subtype.val ∘ hDF.symm from funext fun b => by
      obtain ⟨a,rfl⟩ := eF.surjective b; change e a.val = e (eF.symm (eF a)).val; rw [eF.symm_apply_apply]]
    exact hD.contMDiff.comp (C.smooth.comp hDF.symm.contMDiff)
  let col : OpenPartialHomeomorph Y (FA × EuclideanHalfSpace 1) :=
    (e.symm.toOpenPartialHomeomorph.trans C.collar).trans (eF.prodCongr (Homeomorph.refl _)).toOpenPartialHomeomorph
  have hfwd : ContMDiffOn triadModel triadModel ∞ col col.source :=
    (hDF.prodCongr (Diffeomorph.refl (𝓡∂ 1) _ ∞)).contMDiff.comp_contMDiffOn
      (C.forward_smooth.comp hD.symm.contMDiff.contMDiffOn fun _ hx => hx.1.2)
  have hinv : ContMDiffOn triadModel triadModel ∞ col.symm col.target :=
    hD.contMDiff.comp_contMDiffOn (C.inverse_smooth.comp
      (hDF.prodCongr (Diffeomorph.refl (𝓡∂ 1) _ ∞)).symm.contMDiff.contMDiffOn fun _ hx => hx.2.1)
  have hzi : ∀ b : FA, (b,CompactTriadInterface.collarZero) ∈ col.target := fun b => ⟨trivial,C.zero_in (eF.symm b),trivial⟩
  have hze : ∀ b : FA, col.symm (b,CompactTriadInterface.collarZero) = b.val := fun b => by
    obtain ⟨a,rfl⟩ := eF.surjective b
    change e (C.collar.symm (eF.symm (eF a),CompactTriadInterface.collarZero)) = e a.val
    rw [eF.symm_apply_apply,C.zero_eq]
  have hfi : ∀ y ∈ col.source, y ∈ FA ↔ (col y).2.val 0 = 0 := fun y hy => by
    obtain ⟨x,rfl⟩ := e.surjective y
    have hx : x ∈ C.collar.source := by simpa [col] using hy.1.2
    have hc : (col (e x)).2 = (C.collar x).2 := by
      change (C.collar (e.symm (e x))).2 = (C.collar x).2; rw [e.symm_apply_apply]
    rw [hc]; exact (hFA x).trans (C.face_iff x hx)
  exact ⟨inferInstance,hMF,hsm,collaredFace_tangent_of_collar hsm col hzi hze hfwd,col,hzi,hze,hfi,hfwd,hinv⟩

def ballSlab_lowerCollar (O : AnchoredOutput seed) (i : ℕ) (B : H2L.CoordinateFootprint (P ⊕ U)) :
    letI := (ballSlab_piece O i B).charts
    CollaredFace (ballSlab O i B).carrier {x | x.val ∈ (ballSlab O i B).lower} :=
  transportCollaredFace (ballSlabHomeo O i B) (fun x => by
    simp only [mem_ofPred_eq,ballSlabHomeo_val]
    have hd0 : (0 : ℝ) < (shortDepth O i : ℝ) := shortDepth_pos O i
    constructor
    · rintro ⟨⟨p,a⟩,⟨_,rfl⟩,he⟩
      have ha : unitToWidth (shortDepth O i) (shortDepth_pos O i) x.2 = collarZero :=
        congrArg Prod.snd ((boundaryCollar U).embedding.injective he).symm
      exact Subtype.ext ((mul_eq_zero.1 (congrArg Subtype.val ha)).resolve_left hd0.ne')
    · intro h; refine ⟨(ballToBase B x.1,collarZero),⟨ballToBase_mem B x.1,rfl⟩,?_⟩
      exact congrArg (boundaryCollar U).map (Prod.ext rfl (Subtype.ext (by simp [unitToWidth,h,collarZero]))) ) ballCyl_lowerCollar

def ballSlab_upperCollar (O : AnchoredOutput seed) (i : ℕ) (B : H2L.CoordinateFootprint (P ⊕ U)) :
    letI := (ballSlab_piece O i B).charts
    CollaredFace (ballSlab O i B).carrier {x | x.val ∈ (ballSlab O i B).upper} :=
  transportCollaredFace (ballSlabHomeo O i B) (fun x => by
    simp only [mem_ofPred_eq,ballSlabHomeo_val]
    have hd0 : (0 : ℝ) < (shortDepth O i : ℝ) := shortDepth_pos O i
    constructor
    · rintro ⟨⟨p,a⟩,⟨_,rfl⟩,he⟩
      have ha : unitToWidth (shortDepth O i) (shortDepth_pos O i) x.2 = shortDepth O i :=
        congrArg Prod.snd ((boundaryCollar U).embedding.injective he).symm
      have h1 : (shortDepth O i : ℝ) * (x.2 : ℝ) = (shortDepth O i : ℝ) * 1 := by simpa [unitToWidth] using congrArg Subtype.val ha
      exact Subtype.ext (mul_left_cancel₀ hd0.ne' h1)
    · intro h; refine ⟨(ballToBase B x.1,shortDepth O i),⟨ballToBase_mem B x.1,rfl⟩,?_⟩
      exact congrArg (boundaryCollar U).map (Prod.ext rfl (Subtype.ext (by simp [unitToWidth,h]))) ) ballCyl_upperCollar

def ballSlab_sideCollar (O : AnchoredOutput seed) (i : ℕ) (B : H2L.CoordinateFootprint (P ⊕ U)) :
    letI := (ballSlab_piece O i B).charts
    CollaredFace (ballSlab O i B).carrier {x | x.val ∈ (ballSlab O i B).side} :=
  transportCollaredFace (ballSlabHomeo O i B) (fun x => by
    simp only [mem_ofPred_eq,ballSlabHomeo_val]; rw [← ballToBase_frontier_iff B x.1]
    constructor
    · rintro ⟨⟨p,a⟩,⟨hp,_⟩,he⟩
      have hp' : p = ballToBase B x.1 := congrArg Prod.fst ((boundaryCollar U).embedding.injective he)
      exact hp' ▸ hp
    · intro hf; exact ⟨(ballToBase B x.1,unitToWidth (shortDepth O i) (shortDepth_pos O i) x.2),
        ⟨hf,mul_nonneg (shortDepth_pos O i).le x.2.property.1,
          mul_le_of_le_one_right (shortDepth_pos O i).le x.2.property.2⟩,rfl⟩) ballCyl_sideCollar

end Poincare4D.H2N
