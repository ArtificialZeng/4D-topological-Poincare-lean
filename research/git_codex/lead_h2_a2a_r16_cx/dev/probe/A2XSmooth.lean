import A2XCollar
import Mathlib.Geometry.Manifold.Instances.Icc

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Manifold
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.A2X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology

local instance widthTwo_lt : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩

private theorem bottomHeight_smooth : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ bottomHeight := by
  apply contMDiff_iff_comp_subtypeVal_Icc.mpr
  refine ⟨bottomHeight_embedding.continuous, ?_⟩
  change ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (fun a : WidthTwo => (a : ℝ) / 8)
  exact contMDiff_subtypeVal_Icc.div_const 8

private theorem topHeight_smooth : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ topHeight := by
  apply contMDiff_iff_comp_subtypeVal_Icc.mpr
  refine ⟨topHeight_embedding.continuous, ?_⟩
  change ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (fun a : WidthTwo => 1 - (a : ℝ) / 8)
  exact contMDiff_const.sub (contMDiff_subtypeVal_Icc.div_const 8)

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] (U : Opens P)

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped

local notation "I₅" => ModelWithCorners.prod (𝓘(ℝ, Euclidean4)) (𝓡∂ 1)
local notation "I₄" => 𝓘(ℝ, Euclidean4)

/-- Smoothness in the capped cylinder's inherited product atlas. -/
theorem bottomStrip_smooth : ContMDiff I₅ I₅ ∞ (bottomStrip U) := by
  change ContMDiff I₅ I₅ ∞ (fun z => (bottomStrip U z : CappedBoundary.cappedOpen U))
  apply (ContMDiff.subtypeVal_comp_iff (CappedBoundary.cappedOpen U) _).mp
  change ContMDiff I₅ I₅ ∞ (Prod.map (@id P) bottomHeight)
  exact contMDiff_id.prodMap bottomHeight_smooth

/-- Smoothness with the open cap's inherited atlas in the horizontal variable. -/
theorem topStrip_smooth : ContMDiff I₅ I₅ ∞ (topStrip U) := by
  change ContMDiff I₅ I₅ ∞ (fun z => (topStrip U z : CappedBoundary.cappedOpen U))
  apply (ContMDiff.subtypeVal_comp_iff (CappedBoundary.cappedOpen U) _).mp
  change ContMDiff I₅ I₅ ∞ (Prod.map (Subtype.val : U → P) topHeight)
  exact contMDiff_subtype_val.prodMap topHeight_smooth

/-- The single collar map is smooth for the sum and product manifold atlas on
its domain and the inherited capped atlas on its target. -/
theorem boundaryCollar_smooth :
    ContMDiff I₅ I₅ ∞ ((boundaryCollar U).map : (P ⊕ U) × WidthTwo → W U) := by
  rintro ⟨p | u, a⟩
  · let proj : (P ⊕ U) × WidthTwo → P × WidthTwo :=
      Prod.map (Sum.elim id (fun _ => p)) id
    have hproj : ContMDiff I₅ I₅ ∞ proj :=
      (contMDiff_id.sumElim contMDiff_const).prodMap contMDiff_id
    apply ((bottomStrip_smooth U).comp hproj).contMDiffAt.congr_of_eventuallyEq
    have hopen : IsOpen (Prod.fst ⁻¹' range (Sum.inl : P → P ⊕ U)) :=
      (IsOpenEmbedding.inl (X := P) (Y := U)).isOpen_range.preimage
        (continuous_fst (Y := WidthTwo))
    filter_upwards [hopen.mem_nhds
      (show (Sum.inl p, a) ∈ Prod.fst ⁻¹' range (Sum.inl : P → P ⊕ U) from
        mem_range_self p)] with z hz
    rcases z with ⟨q | v, b⟩
    · rfl
    · obtain ⟨x, hx⟩ := hz
      cases hx
  · let proj : (P ⊕ U) × WidthTwo → U × WidthTwo :=
      Prod.map (Sum.elim (fun _ => u) id) id
    have hproj : ContMDiff I₅ I₅ ∞ proj :=
      (contMDiff_const.sumElim contMDiff_id).prodMap contMDiff_id
    apply ((topStrip_smooth U).comp hproj).contMDiffAt.congr_of_eventuallyEq
    have hopen : IsOpen (Prod.fst ⁻¹' range (Sum.inr : U → P ⊕ U)) :=
      (IsOpenEmbedding.inr (X := P) (Y := U)).isOpen_range.preimage
        (continuous_fst (Y := WidthTwo))
    filter_upwards [hopen.mem_nhds
      (show (Sum.inr u, a) ∈ Prod.fst ⁻¹' range (Sum.inr : U → P ⊕ U) from
        mem_range_self u)] with z hz
    rcases z with ⟨q | v, b⟩
    · obtain ⟨x, hx⟩ := hz
      cases hx
    · rfl

/-- A real-valued affine normal coordinate has split differential on the width-two
interval, including its endpoints. -/
private theorem affine_normal_immersion (c m : ℝ) (hm : m ≠ 0) (a : WidthTwo) :
    IsDiffImmersionAt (𝓡∂ 1) 𝓘(ℝ) (fun s : WidthTwo => c + m * (s : ℝ)) a := by
  let f : WidthTwo → ℝ := fun s => c + m * (s : ℝ)
  let g : ℝ → ℝ := fun t => (t - c) / m
  have hf : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ f :=
    contMDiff_const.add (contMDiff_const.mul contMDiff_subtypeVal_Icc)
  have hg : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ g :=
    (contMDiff_id.sub contMDiff_const).div_const m
  apply IsDiffImmersionAt.of_comp (g := g) (hf.mdifferentiableAt (by simp))
    (hg.mdifferentiableAt (by simp))
  have he : g ∘ f = (Subtype.val : WidthTwo → ℝ) := by
    funext s
    change (c + m * (s : ℝ) - c) / m = (s : ℝ)
    field_simp
    ring
  rw [he]
  exact (isImmersionOfComplement_subtypeVal_Icc (n := ∞)).isDiffImmersionAt (by simp) a

private theorem projectedStrip_smooth :
    ContMDiff I₅ (ModelWithCorners.prod I₄ 𝓘(ℝ)) ∞
      (fun x : W U => (x.val.1, level U x)) := by
  have h : ContMDiff I₅ I₅ ∞ (Subtype.val : CappedBoundary.cappedOpen U → P × unitInterval) :=
    contMDiff_subtype_val
  exact (contMDiff_id.prodMap contMDiff_subtypeVal_Icc).comp h

/-- The bottom strip differential has a continuous left inverse, even at height 2. -/
theorem bottomStrip_split (z : P × WidthTwo) :
    IsDiffImmersionAt I₅ I₅ (bottomStrip U) z := by
  apply IsDiffImmersionAt.of_comp (g := fun x : W U => (x.val.1, level U x))
    ((bottomStrip_smooth U).mdifferentiableAt (by simp))
    ((projectedStrip_smooth U).mdifferentiableAt (by simp))
  have hid : IsImmersion I₄ I₄ ∞ (@id P) := IsImmersion.id
  have h := hid.isDiffImmersionAt (by simp) z.1
  have he : ((fun x : W U => (x.val.1, level U x)) ∘ bottomStrip U) =
      Prod.map (@id P) (fun a : WidthTwo => 0 + 1/8 * (a : ℝ)) := by
    funext s
    change (s.1, (s.2 : ℝ) / 8) = (s.1, 0 + 1/8 * (s.2 : ℝ))
    congr 1
    ring
  rw [he]
  have hv := affine_normal_immersion 0 (1/8) (by norm_num) z.2
  rw [isDiffImmersionAt_iff, mfderiv_prodMap h.mdifferentiableAt hv.mdifferentiableAt]
  exact ContinuousLinearMap.HasLeftInverse.prodMap h hv

/-- The top strip differential has a continuous left inverse, even at height 2. -/
theorem topStrip_split (z : U × WidthTwo) :
    IsDiffImmersionAt I₅ I₅ (topStrip U) z := by
  apply IsDiffImmersionAt.of_comp (g := fun x : W U => (x.val.1, level U x))
    ((topStrip_smooth U).mdifferentiableAt (by simp))
    ((projectedStrip_smooth U).mdifferentiableAt (by simp))
  have h := (IsImmersion.of_opens (I := I₄) (n := ∞) U).isDiffImmersionAt (by simp) z.1
  have he : ((fun x : W U => (x.val.1, level U x)) ∘ topStrip U) =
      Prod.map (Subtype.val : U → P) (fun a : WidthTwo => 1 + -(1/8) * (a : ℝ)) := by
    funext s
    change (s.1.val, 1 - (s.2 : ℝ) / 8) = (s.1.val, 1 + -(1/8) * (s.2 : ℝ))
    congr 1
    ring
  rw [he]
  have hv := affine_normal_immersion 1 (-(1/8)) (by norm_num) z.2
  rw [isDiffImmersionAt_iff, mfderiv_prodMap h.mdifferentiableAt hv.mdifferentiableAt]
  exact ContinuousLinearMap.HasLeftInverse.prodMap h hv

end Poincare4D.A2X
