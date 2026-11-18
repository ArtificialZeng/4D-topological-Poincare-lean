import B2SOriginalMixedFlow
import B2SOriginalMixedLift

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}
  {X : OneCrossing C} (B : OriginalCommonRegularTube X)

omit [T2Space P] in
private theorem mfderiv_lift_projection {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : W U} {p : W U → W U} {j : W U → Fin 5 → ℝ}
    (hp : MDifferentiableAt fiveModel fiveModel p x)
    (hj : MDifferentiableAt fiveModel 𝓘(ℝ, Fin 5 → ℝ) j (p x))
    (M : (Fin 5 → ℝ) →L[ℝ] E) (a : ℝ)
    {F : ℝ × (Fin 5 → ℝ) → E} {g : W U → E}
    (hF : HasFDerivAt F (a • M.comp (ContinuousLinearMap.snd ℝ ℝ (Fin 5 → ℝ)))
      (S.f x, j (p x)))
    (hEq : g =ᶠ[𝓝 x] fun y => F (S.f y, j (p y)))
    (v : TangentSpace fiveModel x) :
    mfderiv fiveModel 𝓘(ℝ,E) g x v =
      a • ((mfderiv fiveModel 𝓘(ℝ,E) (M ∘ j) (p x))
        (mfderiv fiveModel fiveModel p x v)) := by
  have hf : MDifferentiableAt fiveModel 𝓘(ℝ,ℝ) S.f x :=
    (original_height_smooth_five S).contMDiffAt.mdifferentiableAt (by simp)
  have hcomp := hj.hasMFDerivAt.comp x hp.hasMFDerivAt
  have hpair : HasMFDerivAt fiveModel 𝓘(ℝ, ℝ × (Fin 5 → ℝ))
      (fun y => (S.f y, j (p y))) x
      ((mfderiv fiveModel 𝓘(ℝ,ℝ) S.f x).prod
        ((mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) j (p x)).comp
          (mfderiv fiveModel fiveModel p x))) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hf.hasMFDerivAt.prodMk hcomp
  have hg := hF.hasMFDerivAt.comp x hpair
  have hL := M.hasFDerivAt.hasMFDerivAt.comp (p x) hj.hasMFDerivAt
  rw [(hg.congr_of_eventuallyEq_abuse hEq).mfderiv, hL.mfderiv]
  rfl

omit [T2Space P] in
private theorem chart_symm_differentiable_in_patch {p x : W U}
    (d : MorseNormalChart fiveModel S.f p) {Q : Set (Fin 5 → ℝ)}
    (hQ : ∀ y ∈ Q, morseNorm 5 y ≤ d.R) (hx : x ∈ d.χ '' Q) :
    MDifferentiableAt fiveModel 𝓘(ℝ,Fin 5 → ℝ) d.χ.symm x := by
  obtain ⟨y,hy,he⟩ := hx
  exact d.mdifferentiableAt_symm ⟨y,d.mem_ball_of_le (hQ y hy),he⟩

private theorem sqrt_ratio {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hd : 0 < d)
    (h : a ^ 2 = 2 * b) : a / Real.sqrt (2 * d) = Real.sqrt (b / d) := by
  rw [← Real.sqrt_sq ha, h, ← Real.sqrt_div (by positivity : 0 ≤ 2 * b)]
  congr 1
  field_simp

namespace OriginalCommonRegularTube

variable (B : OriginalCommonRegularTube X)

/-- The full mixed derivative at a crossing point already drops the height
term in each lift. Section projection still has its variable phase here. -/
theorem mixed_deriv_on_orbit {x : W U} (hx : x ∈ B.domain) (hγ : x ∈ range X.gamma)
    (v : TangentSpace fiveModel x) :
    mixedDifferential B x v =
      (lowerMixedScale B x • mfderiv fiveModel 𝓘(ℝ,LowerMixed C) (lowerSectionMixedRead C)
        (C.flow.π B.cp x) (mfderiv fiveModel fiveModel (C.flow.π B.cp) x v),
       upperMixedScale B x • mfderiv fiveModel 𝓘(ℝ,UpperMixed C) (upperSectionMixedRead C)
        (C.flow.π B.cq x) (mfderiv fiveModel fiveModel (C.flow.π B.cq) x v)) := by
  let dp := lowerChart C
  let dq := upperNativeChart C
  let yp := dp.χ.symm (C.flow.π B.cp x)
  let yq := dq.χ.symm (C.flow.π B.cq x)
  have hp := hx.1.1
  have hq := hx.1.2
  have hicp := Ioo_subset_Icc_self B.lower.sectionData.cut_mem
  have hicq := Ioo_subset_Icc_self B.upper.cut_mem
  have hpp := chart_symm_differentiable_in_patch dp
    (fun _ hy => hy.1.le.trans B.lower.sectionData.radius_le) hp.2
  have hqq := chart_symm_differentiable_in_patch dq
    (fun _ hy => hy.1.le.trans B.upper.radius_le) hq.2
  have hpos := (lowerModelProjection_mem C B.lower.sectionData.radius_le hp).2
  have hneg : negPart dq.hk yq ≠ 0 := by
    obtain ⟨y,hy,he⟩ := hq.2
    change negPart dq.hk (dq.χ.symm (C.flow.π B.cq x)) ≠ 0
    rw [← he, dq.χ.left_inv (dq.hsrc y (hy.1.le.trans B.upper.radius_le))]
    exact hy.2
  have hpzero : negPart dp.hk yp = 0 := by
    change negPart dp.hk (dp.χ.symm (C.flow.π B.cp x)) = 0
    rw [(lowerTube_projection_eq_cut_iff B.lower hp).mpr hγ]
    change negPart dp.hk (lowerCoordinates X B.lower.sectionData.τ) = 0
    rw [B.lower.anchor_ray, ModelField.negPart_recombine]
  have hqzero : posPart dq.hk yq = 0 := by
    obtain ⟨t, rfl⟩ := hγ
    change posPart dq.hk (dq.χ.symm (C.flow.π B.cq (X.gamma t))) = 0
    rw [originalProjection_crossing C X hicq hq.1.2 B.upper.section_height]
    exact upperOrbit_posPart_zero B.upper le_rfl
  have hsP : S.f C.p < S.f x := B.lower.sectionData.cut_lower.trans hp.1.1
  have hsQ : S.f x < S.f C.q := hq.1.1.trans B.upper.cut_lt
  have hP := hasFDerivAt_lowerLift_neg dp.hk hsP hpos hpzero
  have hQ := hasFDerivAt_upperLift_pos dq.hk hsQ hneg hqzero
  have hPheight := lowerModelProjection_height C B.lower.sectionData.radius_le hicp hp
  have hQheight := upperModelProjection_height C B.upper.radius_le hicq hq
  change morseNormalForm dp.hk (S.f C.p) yp = B.cp at hPheight
  change morseNormalForm dq.hk (S.f C.q) yq = B.cq at hQheight
  rw [morseNormalForm_split, hpzero, norm_zero] at hPheight
  rw [morseNormalForm_split, hqzero, norm_zero] at hQheight
  have haP : ‖posPart dp.hk yp‖ / Real.sqrt (2 * (S.f x - S.f C.p)) = lowerMixedScale B x :=
    sqrt_ratio (norm_nonneg _) (sub_pos.mpr B.lower.sectionData.cut_lower) (sub_pos.mpr hsP)
      (by linarith)
  have haQ : ‖negPart dq.hk yq‖ / Real.sqrt (2 * (S.f C.q - S.f x)) = upperMixedScale B x :=
    sqrt_ratio (norm_nonneg _) (sub_pos.mpr B.upper.cut_lt) (sub_pos.mpr hsQ)
      (by linarith)
  rw [haP] at hP
  rw [haQ] at hQ
  have hEqP : lowerMixedRead B =ᶠ[𝓝 x] fun y =>
      negPart dp.hk (LowerModel.modelLift dp.hk (S.f C.p) (S.f y) (dp.χ.symm (C.flow.π B.cp y))) := by
    filter_upwards [B.open_tube.mem_nhds hx] with y hy
    exact congrArg (negPart dp.hk) (lowerExtendedModelChart_on_tube C B.lower.sectionData.radius_le
      hicp B.lower.sectionData.cut_lower hy.1.1)
  have hEqQ : upperMixedRead B =ᶠ[𝓝 x] fun y =>
      posPart dq.hk (UpperModel.modelLift dq.hk (S.f C.q) (S.f y) (dq.χ.symm (C.flow.π B.cq y))) := by
    filter_upwards [B.open_tube.mem_nhds hx] with y hy
    exact congrArg (posPart dq.hk) (upperExtendedModelChart_on_tube C B.upper.radius_le
      hicq B.upper.cut_lt hy.1.2)
  have hπp : MDifferentiableAt fiveModel fiveModel (C.flow.π B.cp) x :=
    B.projection_smooth.1.contMDiffAt.mdifferentiableAt (by simp)
  have hπq : MDifferentiableAt fiveModel fiveModel (C.flow.π B.cq) x :=
    B.projection_smooth.2.contMDiffAt.mdifferentiableAt (by simp)
  have hep := mfderiv_lift_projection hπp hpp (ModelField.negPartL dp.hk) _ hP hEqP v
  have heq := mfderiv_lift_projection hπq hqq (ModelField.posPartL dq.hk) _ hQ hEqQ v
  exact Prod.ext hep heq

theorem mixed_deriv_on_oldHeightKernel {x : W U} (hx : x ∈ B.domain)
    (hγ : x ∈ range X.gamma) : OriginalMixedRestriction B x := by
  intro v hv
  rw [B.mixed_deriv_on_orbit hx hγ,
    originalProjection_deriv_on_heightKernel C B.cp x v hv,
    originalProjection_deriv_on_heightKernel C B.cq x v hv]
  rfl

omit [T2Space P] in
theorem mixed_scales_pos {x : W U} (hx : x ∈ B.domain) :
    0 < lowerMixedScale B x ∧ 0 < upperMixedScale B x := by
  have h := B.height_mem hx
  exact ⟨Real.sqrt_pos.2 (div_pos (sub_pos.mpr B.lower.sectionData.cut_lower)
      (sub_pos.mpr (B.lower.sectionData.cut_lower.trans h.1))),
    Real.sqrt_pos.2 (div_pos (sub_pos.mpr B.upper.cut_lt)
      (sub_pos.mpr (h.2.trans B.upper.cut_lt)))⟩

theorem mixed_kernel_eq {x : W U} (hx : x ∈ B.domain) (hγ : x ∈ range X.gamma) :
    OriginalMixedKernelEquality B x := by
  ext v
  change (v ∈ oldHeightKernel S x ∧ mixedDifferential B x v = 0) ↔
    (v ∈ oldHeightKernel S x ∧ transportedMixedDifferential B x v = 0)
  by_cases hv : v ∈ oldHeightKernel S x
  · have hscale := B.mixed_scales_pos hx
    simp only [hv, true_and, B.mixed_deriv_on_oldHeightKernel hx hγ v hv]
    let z := transportedMixedDifferential B x v
    change (lowerMixedScale B x • z.1, upperMixedScale B x • z.2) = 0 ↔ z = 0
    constructor
    · intro he
      have hp : lowerMixedScale B x • z.1 = 0 := congrArg Prod.fst he
      have hq : upperMixedScale B x • z.2 = 0 := congrArg Prod.snd he
      exact Prod.ext ((smul_eq_zero.mp hp).resolve_left hscale.1.ne')
        ((smul_eq_zero.mp hq).resolve_left hscale.2.ne')
    · intro he
      simp only [he, Prod.fst_zero, Prod.snd_zero, smul_zero]
      rfl
  · simp only [hv, false_and]

end OriginalCommonRegularTube

end Poincare4D.B2S
