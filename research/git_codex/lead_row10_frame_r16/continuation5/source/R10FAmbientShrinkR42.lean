import R10FChartShrinkR42
import R10FPlacementFamily

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.R10F.R42

/- The identity extension is the accepted CompactIdentityExtension proof,
   used here for the actual finite tower rather than the old tube. -/

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable (O : Opens X)

/-- Actual identity extension of an old open-set map. -/
def identityExtension (q : O→O) (x : X) : X :=
  if hx : x∈O then (q ⟨x,hx⟩).val else x

omit [ChartedSpace (EuclideanHalfSpace 4) X] in
@[simp] theorem identityExtension_on (q : O→O) (x : O) :
    identityExtension O q x.val=(q x).val := by simp [identityExtension,x.property]

omit [ChartedSpace (EuclideanHalfSpace 4) X] in
theorem identityExtension_off (q : O→O) (K : Set X)
    (hfix : ∀x : O,x.val∉K→q x=x) (x : X) (hx : x∉K) :
    identityExtension O q x=x := by
  by_cases hO : x∈O
  · simpa only [identityExtension,dite_eq_left hO] using congrArg Subtype.val (hfix ⟨x,hO⟩ hx)
  · simp only [identityExtension,dite_eq_right hO]

theorem identityExtension_smooth
    (q : O ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ O) (K : Set X)
    (hK : IsClosed K) (hKO : K⊆O) (hfix : ∀x : O,x.val∉K→q x=x) :
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (identityExtension O q) := by
  intro x
  by_cases hx : x∈O
  · apply (contMDiffAt_subtype_iff (I:=𝓡∂ 4) (I':=𝓡∂ 4)
      (U:=O) (x:=⟨x,hx⟩)).mp
    have heq : (fun y : O=>identityExtension O q y.val)=(fun y : O=>(q y).val) := by
      funext y
      exact identityExtension_on O q y
    rw [heq]
    exact ((contMDiff_subtype_val (U:=O)).comp q.contMDiff).contMDiffAt
  · have hxK : x∉K := fun h=>hx (hKO h)
    apply contMDiffAt_id.congr_of_eventuallyEq
    filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
    exact identityExtension_off O q K hfix y hy

/-- A genuine compactly supported open diffeomorphism extends to a genuine
ambient diffeomorphism. The original target is never assumed boundaryless. -/
def extendCompactDiffeomorph
    (q : O ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ O) (K : Set X)
    (hK : IsClosed K) (hKO : K⊆O) (hfix : ∀x : O,x.val∉K→q x=x) :
    X ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ X where
  toFun := identityExtension O q
  invFun := identityExtension O q.symm
  left_inv x := by
    by_cases hx : x∈O
    · simp only [identityExtension,dite_eq_left hx]
      have hy : (q ⟨x,hx⟩).val∈O := (q ⟨x,hx⟩).property
      rw [dite_eq_left hy]
      exact congrArg Subtype.val (q.symm_apply_apply ⟨x,hx⟩)
    · simp only [identityExtension,dite_eq_right hx]
  right_inv x := by
    by_cases hx : x∈O
    · simp only [identityExtension,dite_eq_left hx]
      have hy : (q.symm ⟨x,hx⟩).val∈O := (q.symm ⟨x,hx⟩).property
      rw [dite_eq_left hy]
      exact congrArg Subtype.val (q.apply_symm_apply ⟨x,hx⟩)
    · simp only [identityExtension,dite_eq_right hx]
  contMDiff_toFun := identityExtension_smooth O q K hK hKO hfix
  contMDiff_invFun := identityExtension_smooth O q.symm K hK hKO (by
    intro x hx
    apply q.injective
    change q (q.symm x)=q x
    rw [q.apply_symm_apply,hfix x hx])

section Metric
open Metric
open R41 (FourBall ClosedFourBall)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

variable {Y : Type} [MetricSpace Y] [ChartedSpace (EuclideanHalfSpace 4) Y]
  (U : Opens Y) (e : E₄ ≃ₘ⟮𝓘(ℝ,E₄),𝓡∂ 4⟯ U)

include e in
def chartBall (s : ℝ) (hs : 0 < s) : ClosedFourBall Y where
  chart := ⟨fun x => (e (s • x.val)).val,
    continuous_subtype_val.comp (e.continuous.comp
      ((Homeomorph.smulOfNeZero s hs.ne' : E₄ ≃ₜ E₄).continuous.comp continuous_subtype_val))⟩
  embedding := by
    let : CompactSpace FourBall := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hEmb : IsEmbedding (fun x : FourBall => (e (s • x.val)).val) :=
      IsEmbedding.subtypeVal.comp (e.toHomeomorph.isEmbedding.comp
      ((Homeomorph.smulOfNeZero s hs.ne' : E₄ ≃ₜ E₄).isEmbedding.comp IsEmbedding.subtypeVal))
    exact ⟨hEmb, (isCompact_range hEmb.continuous).isClosed⟩

theorem chartBall_range {s : ℝ} (hs : 0 < s) :
    range (chartBall U e s hs).chart = (fun x => (e x).val) '' closedBall 0 s := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨s • x.val, ?_, rfl⟩
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    exact mul_le_of_le_one_right hs.le (mem_closedBall_zero_iff.mp x.property)
  · rintro ⟨x,hx,rfl⟩
    have h : ‖s⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
      calc
        s⁻¹ * ‖x‖ ≤ s⁻¹ * s :=
          mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (inv_nonneg.mpr hs.le)
        _ = 1 := inv_mul_cancel₀ hs.ne'
    refine ⟨⟨s⁻¹ • x,mem_closedBall_zero_iff.mpr h⟩, ?_⟩
    change (e (s • (s⁻¹ • x))).val = (e x).val
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]

include e in
/-- Carry any compact set in the interior chart into a small marked
closed ball by an ambient smooth motion supported inside that chart. -/
theorem shrink_chart_compact {K : Set Y} (hK : IsCompact K) (hKU : K ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : Y ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ Y) (B : ClosedFourBall Y),
      EqOn G id (U : Set Y)ᶜ ∧ range B.chart ⊆ U ∧
      (∀ y z, y ∈ range B.chart → z ∈ range B.chart → dist y z < ε) ∧
      G '' K ⊆ range B.chart := by
  let j : E₄ → Y := fun x => (e x).val
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.comp e.toHomeomorph.isEmbedding
  have hjr : range j = U := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact (e x).property
    · intro hy
      exact ⟨e.symm ⟨y,hy⟩, congrArg Subtype.val (e.apply_symm_apply ⟨y,hy⟩)⟩
  have hc : IsCompact (j ⁻¹' K) :=
    hj.isInducing.isCompact_preimage' hK (hjr.symm ▸ hKU)
  obtain ⟨w,hw,hwj⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_ball.preimage hj.continuous).mem_nhds
      (show j 0 ∈ ball (j 0) (ε/2) from mem_ball_self (by linarith)))
  let s := w/2
  have hs : 0 < s := by dsimp [s]; linarith
  have hsw : s < w := by dsimp [s]; linarith
  obtain ⟨r,hsr,hKr⟩ := hc.isBounded.subset_closedBall_lt s 0
  have hr : 0 < r := hs.trans hsr
  have hd : 0 < s / r := div_pos hs hr
  have hd1 : s / r ≤ 1 := (div_le_one hr).mpr hsr.le
  obtain ⟨f,S,hS,_,hf,hfix⟩ :=
    exists_supported_dilation (E := E₄) (show r < r+1 by linarith) hd hd1
  let q : U ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ U := (e.symm.trans f).trans e
  have hSJ : j '' S ⊆ U := by
    rintro _ ⟨x,_,rfl⟩
    exact (e x).property
  have hq : ∀ x : U, x.val ∉ j '' S → q x = x := by
    intro x hx
    have hn : e.symm x ∉ S := by
      intro h
      exact hx ⟨e.symm x,h,congrArg Subtype.val (e.apply_symm_apply x)⟩
    change e (f (e.symm x)) = x
    rw [hfix hn]
    exact e.apply_symm_apply x
  let G := extendCompactDiffeomorph U q (j '' S) (hS.image hj.continuous).isClosed hSJ hq
  let B := chartBall U e s hs
  have hB : range B.chart = j '' closedBall 0 s := chartBall_range U e hs
  refine ⟨G,B, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact identityExtension_off U q (j '' S) hq x (fun h => hx (hSJ h))
  · rw [hB]
    rintro _ ⟨x,_,rfl⟩
    exact (e x).property
  · rw [hB]
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    have hx' : dist (j x) (j 0) < ε/2 :=
      hwj (closedBall_subset_ball hsw hx)
    have hy' : dist (j y) (j 0) < ε/2 :=
      hwj (closedBall_subset_ball hsw hy)
    have ht := dist_triangle_right (j x) (j y) (j 0)
    linarith
  · rw [hB]
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,rfl⟩ : y ∈ range j := hjr.symm ▸ hKU hy
    refine ⟨f x, ?_, ?_⟩
    · rw [hf (hKr hy), mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hd]
      calc
        (s/r) * ‖x‖ ≤ (s/r) * r :=
          mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hKr hy)) hd.le
        _ = s := div_mul_cancel₀ s hr.ne'
    · change j (f x) = identityExtension U q (e x).val
      rw [identityExtension_on]
      change j (f x) = (e (f (e.symm (e x)))).val
      rw [e.symm_apply_apply]

end Metric
end Poincare4D.R10F.R42
