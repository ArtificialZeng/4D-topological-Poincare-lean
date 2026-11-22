import B2SOriginalUpperModelRegularValue
import NativeModelFlowExits

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S} {X : OneCrossing C}

private theorem upperRay_height_smooth : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ S.f :=
  fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.smooth

private theorem crossing_continuous (X : OneCrossing C) : Continuous X.gamma :=
  (C.flow.integral (X.gamma 0)).continuous.congr fun t => by simpa using (X.orbit t 0).symm

theorem upper_crossing_height_strictAnti [T2Space P] (X : OneCrossing C) : StrictAnti (S.f ∘ X.gamma) := by
  have hf := upperRay_height_smooth (S := S)
  have hanti : Antitone (S.f ∘ X.gamma) := by
    intro a b hab
    change S.f (X.gamma b) ≤ S.f (X.gamma a)
    rw [← show b - a + a = b by ring, X.orbit]
    exact C.flow.f_flow_le hf _ (sub_nonneg.mpr hab)
  have hlevels (t : ℝ) : S.f (X.gamma t) ∈ Icc (S.f C.p) (S.f C.q) :=
    ⟨le_of_tendsto (hf.continuous.continuousAt.tendsto.comp X.lower_limit)
        ((eventually_ge_atTop t).mono fun _ h => hanti h),
      ge_of_tendsto (hf.continuous.continuousAt.tendsto.comp X.upper_limit)
        ((eventually_le_atBot t).mono fun _ h => hanti h)⟩
  have hn (t : ℝ) : X.gamma t ∉ ({C.p, C.q} : Finset (W U)) := by
    intro h
    have hconst (s : ℝ) : X.gamma s = X.gamma t := by
      rw [← show s - t + t = s by ring, X.orbit]
      exact C.flow.flow_crit h _
    have hp : Tendsto X.gamma atTop (𝓝 (X.gamma t)) :=
      tendsto_const_nhds.congr (fun s => (hconst s).symm)
    have hq : Tendsto X.gamma atBot (𝓝 (X.gamma t)) :=
      tendsto_const_nhds.congr (fun s => (hconst s).symm)
    exact C.distinct ((tendsto_nhds_unique X.lower_limit hp).trans
      (tendsto_nhds_unique X.upper_limit hq).symm)
  apply strictAnti_of_deriv_neg
  intro t
  have hfun : (fun s => S.f (C.flow.flow s (X.gamma 0))) = S.f ∘ X.gamma := by
    funext s
    rw [Function.comp_apply, ← X.orbit, add_zero]
  have hd := C.flow.hasDerivAt_f_flow hf (X.gamma 0) t
  rw [hfun, ← X.orbit, add_zero] at hd
  rw [hd.deriv]
  exact C.strip.neg _ ⟨C.window.2.1.le.trans (hlevels t).1, (hlevels t).2.trans C.window.2.2.2.1.le⟩ (hn t)

def upperOrbitCoord (X : OneCrossing C) (t : ℝ) : Fin 5 → ℝ :=
  (upperNativeChart C).χ.symm (X.gamma t)

private theorem upperOrbitCoord_tendsto (X : OneCrossing C) :
    Tendsto (upperOrbitCoord X) atBot (𝓝 0) := by
  let d := upperNativeChart C
  have h0 : d.χ.symm C.q = 0 := by
    exact (congrArg (fun x : W U => d.χ.symm x) d.hχ0).symm.trans
      (d.χ.left_inv (d.hball d.zero_mem_ball))
  have h := (d.contMDiffAt_symm d.p_mem_image_ball).continuousAt.tendsto.comp X.upper_limit
  rwa [h0] at h

private theorem upperOrbit_model_deriv (X : OneCrossing C) {t : ℝ}
    (ht : X.gamma t ∈ upperNativeModelBall C) :
    HasDerivAt (upperOrbitCoord X)
      (ModelField.modelField (upperNativeChart C).k (upperNativeChart C).r₀ (upperOrbitCoord X t)) t := by
  let hq : C.q ∈ ({C.p, C.q} : Finset (W U)) := by simp
  have hfun : (fun s => C.flow.flow s (X.gamma 0)) = X.gamma := by
    funext s
    rw [← X.orbit, add_zero]
  have ht' : C.flow.flow t (X.gamma 0) ∈ upperNativeModelBall C := by
    rwa [congrFun hfun t]
  have hd := C.flow.hasDerivAt_symm_flow hq ht'
  let d := upperNativeChart C
  change HasDerivAt (d.χ.symm ∘ fun s => C.flow.flow s (X.gamma 0))
    (ModelField.modelField d.k d.r₀ ((d.χ.symm ∘ fun s => C.flow.flow s (X.gamma 0)) t)) t at hd
  rwa [hfun] at hd

private theorem upperOrbit_posPart_zero_of_confined (X : OneCrossing C) {b t : ℝ}
    (h : ∀ s ≤ b, X.gamma s ∈ upperNativeModelBall C) (ht : t ≤ b) :
    posPart (upperNativeChart C).hk (upperOrbitCoord X t) = 0 := by
  let d := upperNativeChart C
  have hlim : Tendsto (fun s => ‖posPart d.hk (upperOrbitCoord X s)‖ ^ 2) atBot (𝓝 0) := by
    have := (((continuous_posPart d.hk).norm.pow 2).continuousAt.tendsto.comp
      (upperOrbitCoord_tendsto X))
    simpa [Function.comp_def, ← ModelField.posPartL_apply] using this
  have hle (s : ℝ) (hs : s ≤ t) :
      ‖posPart d.hk (upperOrbitCoord X t)‖ ^ 2 ≤ ‖posPart d.hk (upperOrbitCoord X s)‖ ^ 2 :=
    ModelField.normSq_posPart_antitoneOn d.hk d.hr₀
      (fun u hu => upperOrbit_model_deriv X (h u (hu.2.trans ht)))
      (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
  have hzero := ge_of_tendsto hlim ((eventually_le_atBot t).mono hle)
  have hn : ‖posPart d.hk (upperOrbitCoord X t)‖ = 0 := by
    nlinarith [sq_nonneg ‖posPart d.hk (upperOrbitCoord X t)‖]
  exact norm_eq_zero.mp hn

private theorem upperCut_mem_closed_core [T2Space P] (T : OriginalUpperModelTube X) :
    X.gamma T.τ ∈ (upperNativeChart C).χ '' {y | morseNorm 5 y ≤ C.strip.rm C.q (by simp) / 2} := by
  let d := upperNativeChart C
  let hq : C.q ∈ ({C.p, C.q} : Finset (W U)) := by simp
  let R := C.strip.rm C.q hq
  let K := d.χ '' {y | morseNorm 5 y ≤ R / 2}
  have hR : R < d.R' := C.strip.rm_lt_R' C.q hq
  have hRp : 0 < R := C.strip.rm_pos C.q hq
  have hclosed : IsClosed K := (d.isCompact_image_le (show R / 2 < d.R' by linarith)).isClosed
  have hlim : Tendsto (fun t : ℝ => X.gamma (t + T.τ)) (𝓝[>] (0 : ℝ)) (𝓝 (X.gamma T.τ)) := by
    have hγ : Continuous (fun t : ℝ => X.gamma (t + T.τ)) :=
      (crossing_continuous X).comp (continuous_id.add continuous_const)
    simpa only [zero_add] using (hγ.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine hclosed.mem_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT T.time_pos] with t ht
  exact image_mono (fun _ hy => (show _ < R / 2 from hy).le) (T.orbit t ht).2.1

/-- The literal original orbit stays in its upper model ball all the way to
the actual chosen cut, including the entire backward tail. -/
theorem upperOrbit_confined_to_cut [T2Space P] (T : OriginalUpperModelTube X) :
    ∀ t ≤ T.τ, X.gamma t ∈ upperNativeModelBall C := by
  let d := upperNativeChart C
  let hq : C.q ∈ ({C.p,C.q} : Finset (W U)) := by simp
  let R := C.strip.rm C.q hq
  have hRp : 0 < R := C.strip.rm_pos C.q hq
  have hRR : R ≤ d.R := (C.strip.hrm C.q hq).2
  have hqB : C.q ∈ upperNativeModelBall C := d.p_mem_image_lt hRp
  obtain ⟨b, hb⟩ := eventually_atBot.mp
    (X.upper_limit.eventually ((C.strip.isOpen_modelBall C.q hq).mem_nhds hqB))
  let ε := S.f C.q - T.cq
  have hε : 0 < ε := sub_pos.mpr T.cut_lt
  obtain ⟨z, hz, hez⟩ := upperCut_mem_closed_core T
  have hzR : morseNorm 5 z ≤ d.R := (show morseNorm 5 z ≤ R / 2 from hz).trans (by linarith)
  have hnf := d.hnorm z hzR
  rw [hez, T.section_height, morseNormalForm_split] at hnf
  have hεR : 2 * ε < R ^ 2 := by
    have hs := morseNorm_sq_eq_negPart_add_posPart d.hk z
    have hbnd := pow_le_pow_left₀ (ModelField.morseNorm_nonneg z) (show morseNorm 5 z ≤ R / 2 from hz) 2
    dsimp [ε]
    nlinarith [sq_nonneg ‖posPart d.hk z‖, sq_pos_of_pos hRp]
  intro t ht
  let a := min b (min (T.τ - 1) t)
  have ha : a ≤ b := min_le_left _ _
  have hat : a ≤ t := (min_le_right _ _).trans (min_le_right _ _)
  have haτ : a < T.τ := by
    have := (min_le_right b (min (T.τ - 1) t)).trans (min_le_left (T.τ - 1) t)
    linarith
  obtain ⟨y, hy, hey⟩ := hb a ha
  have hyR : morseNorm 5 y ≤ d.R := (show morseNorm 5 y < R from hy).le.trans hRR
  change d.χ y = X.gamma a at hey
  have hy0 : upperOrbitCoord X a = y := by
    change d.χ.symm (X.gamma a) = y
    rw [← hey, d.χ.left_inv (d.hsrc y hyR)]
  have hp : posPart d.hk y = 0 := hy0 ▸ upperOrbit_posPart_zero_of_confined X hb ha
  have hanti := upper_crossing_height_strictAnti X
  have hya : morseNormalForm d.hk (S.f C.q) y = S.f (X.gamma a) := (d.hnorm y hyR).symm.trans (congrArg S.f hey)
  have hyabove : S.f C.q - ε ≤ morseNormalForm d.hk (S.f C.q) y := by
    rw [hya, show S.f C.q - ε = T.cq by dsimp [ε]; ring, ← T.section_height]
    exact (hanti haτ).le
  have hyneg : negPart d.hk y ≠ 0 := by
    intro h
    have hlt := hanti (show a - 1 < a by linarith)
    have hh : S.f (X.gamma (a - 1)) ≤ S.f C.q :=
      ge_of_tendsto ((upperRay_height_smooth (S := S)).continuous.continuousAt.tendsto.comp X.upper_limit)
        ((eventually_le_atBot (a - 1)).mono fun _ h => hanti.antitone h)
    rw [morseNormalForm_split, hp, h] at hya
    simp only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_self, mul_zero, add_zero] at hya
    change S.f (X.gamma a) < S.f (X.gamma (a - 1)) at hlt
    linarith
  have hyB : 2 * ε + 2 * ‖posPart d.hk y‖ ^ 2 < R ^ 2 := by simpa [hp] using hεR
  obtain ⟨u, hu, huf, hstay, -⟩ := C.flow.exists_exit_desc (upperRay_height_smooth (S := S)) hq hε
    (y := y) hyB hyneg hyabove
  change S.f (C.flow.flow u (d.χ y)) = S.f C.q - ε at huf
  rw [hey, ← X.orbit, show S.f C.q - ε = T.cq by dsimp [ε]; ring, ← T.section_height] at huf
  have htime : u + a = T.τ := hanti.injective huf
  have hut : t - a ∈ Icc 0 u := ⟨sub_nonneg.mpr hat, by linarith⟩
  have hmem := hstay (t - a) hut
  change C.flow.flow (t - a) (d.χ y) ∈ d.χ '' {z | morseNorm 5 z ^ 2 ≤ 2 * ε + 2 * ‖posPart d.hk y‖ ^ 2} at hmem
  rw [hey, ← X.orbit, show t - a + a = t by ring] at hmem
  refine image_mono (fun w hw => ?_) hmem
  have hw' : morseNorm 5 w ^ 2 ≤ 2 * ε + 2 * ‖posPart d.hk y‖ ^ 2 := hw
  rw [hp, norm_zero] at hw'
  exact (pow_lt_pow_iff_left₀ (ModelField.morseNorm_nonneg w) hRp.le two_ne_zero).mp
    (hw'.trans_lt (by linarith))

theorem crossing_height_lt_upper [T2Space P] (X : OneCrossing C) (t : ℝ) :
    S.f (X.gamma t) < S.f C.q := by
  have hf := upperRay_height_smooth (S := S)
  have ha := upper_crossing_height_strictAnti X
  have h : S.f (X.gamma (t - 1)) ≤ S.f C.q :=
    ge_of_tendsto (hf.continuous.continuousAt.tendsto.comp X.upper_limit)
      ((eventually_le_atBot (t - 1)).mono fun _ h => ha.antitone h)
  exact (ha (show t - 1 < t by linarith)).trans_le h

theorem upperOrbit_posPart_zero [T2Space P] (T : OriginalUpperModelTube X)
    {t : ℝ} (ht : t ≤ T.τ) :
    posPart (upperNativeChart C).hk (upperOrbitCoord X t) = 0 :=
  upperOrbit_posPart_zero_of_confined X (upperOrbit_confined_to_cut T) ht

theorem upperOrbit_negPart_norm [T2Space P] (T : OriginalUpperModelTube X)
    {t : ℝ} (ht : t ≤ T.τ) :
    ‖negPart (upperNativeChart C).hk (upperOrbitCoord X t)‖ =
      Real.sqrt (2 * (S.f C.q - S.f (X.gamma t))) := by
  let d := upperNativeChart C
  let hq : C.q ∈ ({C.p,C.q} : Finset (W U)) := by simp
  have hn : S.f (X.gamma t) = morseNormalForm d.hk (S.f C.q) (upperOrbitCoord X t) :=
    d.f_eq_nf_symm (C.strip.modelBall_subset_image_le C.q hq (upperOrbit_confined_to_cut T t ht))
  rw [morseNormalForm_split, upperOrbit_posPart_zero T ht] at hn
  have he : 2 * (S.f C.q - S.f (X.gamma t)) =
      ‖negPart d.hk (upperOrbitCoord X t)‖ ^ 2 := by
    simp only [norm_zero] at hn
    linarith
  rw [he, Real.sqrt_sq (norm_nonneg _)]

theorem upperOrbit_negPart_ne_zero [T2Space P] (T : OriginalUpperModelTube X)
    {t : ℝ} (ht : t ≤ T.τ) :
    negPart (upperNativeChart C).hk (upperOrbitCoord X t) ≠ 0 := by
  apply norm_pos_iff.mp
  rw [upperOrbit_negPart_norm T ht]
  exact Real.sqrt_pos.2 (by linarith [crossing_height_lt_upper X t])

/-- The selected negative unit direction is read in the literal chart at the actual cut. -/
def upperSectionDirection (T : OriginalUpperModelTube X) :
    EuclideanSpace ℝ (Fin (upperNativeChart C).k) :=
  ‖negPart (upperNativeChart C).hk (upperOrbitCoord X T.τ)‖⁻¹ •
    negPart (upperNativeChart C).hk (upperOrbitCoord X T.τ)

theorem upperSectionDirection_norm [T2Space P] (T : OriginalUpperModelTube X) :
    ‖upperSectionDirection T‖ = 1 := by
  have hp := norm_pos_iff.mpr (upperOrbit_negPart_ne_zero T le_rfl)
  rw [upperSectionDirection, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
    inv_mul_cancel₀ hp.ne']

private theorem upperOrbit_neg_scaling [T2Space P] (T : OriginalUpperModelTube X)
    {t : ℝ} (ht : t ≤ T.τ) :
    ∃ l : ℝ, 0 < l ∧ negPart (upperNativeChart C).hk (upperOrbitCoord X T.τ) =
      l • negPart (upperNativeChart C).hk (upperOrbitCoord X t) := by
  let d := upperNativeChart C
  let γ := upperOrbitCoord X
  have hγ (s : ℝ) (hs : s ∈ Icc t T.τ) : HasDerivAt γ (ModelField.modelField d.k d.r₀ (γ s)) s :=
    upperOrbit_model_deriv X (upperOrbit_confined_to_cut T s hs.2)
  have hθ : ContinuousOn (fun s => ModelField.theta d.r₀ (γ s)) (Icc t T.τ) :=
    (ModelField.continuous_theta d.hr₀).comp_continuousOn (ModelField.continuousOn_curve hγ)
  let a : ℝ → ℝ := fun s => ModelField.theta d.r₀ (γ (projIcc t T.τ ht s))
  have ha : Continuous a :=
    hθ.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun s => Subtype.mem _
  let F : ℝ → ℝ := fun s => ∫ u in t..s, a u
  have hF (s : ℝ) : HasDerivAt F (a s) s := (ha.integral_hasStrictDerivAt t s).hasDerivAt
  have hG (s : ℝ) (hs : s ∈ Icc t T.τ) :
      HasDerivAt (fun u => Real.exp (-F u) • negPart d.hk (γ u)) 0 s := by
    convert ((hF s).neg.exp).smul (ModelField.hasDerivAt_negPart_curve d.hk hγ hs) using 1
    simp only [a, projIcc_of_mem ht hs]
    module
  have he := constant_of_has_deriv_right_zero (HasDerivAt.continuousOn hG)
    (fun s hs => (hG s (Ico_subset_Icc_self hs)).hasDerivWithinAt) T.τ (right_mem_Icc.mpr ht)
  have hF0 : F t = 0 := intervalIntegral.integral_same
  simp only [hF0, neg_zero, Real.exp_zero, one_smul] at he
  refine ⟨Real.exp (F T.τ), Real.exp_pos _, ?_⟩
  change negPart d.hk (γ T.τ) = _
  rw [← he, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

theorem upperOrbit_normalized_direction [T2Space P] (T : OriginalUpperModelTube X)
    {t : ℝ} (ht : t ≤ T.τ) :
    ‖negPart (upperNativeChart C).hk (upperOrbitCoord X t)‖⁻¹ •
      negPart (upperNativeChart C).hk (upperOrbitCoord X t) = upperSectionDirection T := by
  obtain ⟨l, hl, h⟩ := upperOrbit_neg_scaling T ht
  rw [upperSectionDirection, h, norm_smul, Real.norm_of_nonneg hl.le, mul_inv, smul_smul]
  congr 1
  field_simp

theorem upperOrbitCoord_radial [T2Space P] (T : OriginalUpperModelTube X)
    {t : ℝ} (ht : t ≤ T.τ) :
    upperOrbitCoord X t = recombine (upperNativeChart C).hk
      (Real.sqrt (2 * (S.f C.q - S.f (X.gamma t))) • upperSectionDirection T) 0 := by
  let d := upperNativeChart C
  conv_lhs => rw [← recombine_decompose d.hk (upperOrbitCoord X t)]
  rw [upperOrbit_posPart_zero T ht, ← upperOrbit_negPart_norm T ht,
    ← upperOrbit_normalized_direction T ht, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr (upperOrbit_negPart_ne_zero T ht)), one_smul]

theorem upperSection_anchor [T2Space P] (T : OriginalUpperModelTube X) :
    upperOrbitCoord X T.τ = recombine (upperNativeChart C).hk
      (Real.sqrt (2 * (S.f C.q - T.cq)) • upperSectionDirection T) 0 := by
  rw [← T.section_height]
  exact upperOrbitCoord_radial T le_rfl

theorem upperCut_mem_core [T2Space P] (T : OriginalUpperModelTube X) :
    X.gamma T.τ ∈ upperNativeCore C := by
  let d := upperNativeChart C
  let hq : C.q ∈ ({C.p,C.q} : Finset (W U)) := by simp
  let R := C.strip.rm C.q hq
  have hR : 0 < R := C.strip.rm_pos C.q hq
  have hR' : R ≤ d.R := (C.strip.hrm C.q hq).2
  have hR2 : R / 2 < R := by linarith
  let u := T.δ / 2
  have hu : u ∈ Ioo 0 T.δ := ⟨by dsimp [u]; linarith [T.time_pos], by dsimp [u]; linarith [T.time_pos]⟩
  have hstay (s : ℝ) (hs : s ∈ Icc T.τ (u + T.τ)) : X.gamma s ∈ upperNativeModelBall C := by
    rcases eq_or_lt_of_le hs.1 with he | he
    · rw [← he]
      exact upperOrbit_confined_to_cut T _ le_rfl
    · have h : s - T.τ ∈ Ioo 0 T.δ := ⟨by linarith, by linarith [hs.2, hu.2]⟩
      have hh := (T.orbit _ h).2.1
      rw [show s - T.τ + T.τ = s by ring] at hh
      exact image_mono (fun _ hy => (show _ < R / 2 from hy).trans hR2) hh
  have hle := ModelField.normSq_negPart_monotoneOn d.hk d.hr₀
    (fun s hs => upperOrbit_model_deriv X (hstay s hs))
    (left_mem_Icc.mpr (by linarith [hu.1])) (right_mem_Icc.mpr (by linarith [hu.1]))
    (show T.τ ≤ u + T.τ by linarith [hu.1])
  obtain ⟨y, hy, hey⟩ := (T.orbit u hu).2.1
  have hy' : morseNorm 5 y < R / 2 := hy
  have hyR : morseNorm 5 y ≤ d.R := ((hy'.trans hR2).le.trans hR')
  change d.χ y = X.gamma (u + T.τ) at hey
  have he : upperOrbitCoord X (u + T.τ) = y := by
    change d.χ.symm (X.gamma (u + T.τ)) = y
    rw [← hey, d.χ.left_inv (d.hsrc y hyR)]
  have hh : ‖negPart d.hk (upperOrbitCoord X T.τ)‖ ^ 2 ≤ ‖negPart d.hk y‖ ^ 2 := by
    simpa only [he] using hle
  have hτ := morseNorm_sq_eq_negPart_add_posPart d.hk (upperOrbitCoord X T.τ)
  rw [upperOrbit_posPart_zero T le_rfl, norm_zero] at hτ
  have hySq := morseNorm_sq_eq_negPart_add_posPart d.hk y
  have hi : morseNorm 5 (upperOrbitCoord X T.τ) ^ 2 < (R / 2) ^ 2 := by
    have hY := pow_lt_pow_left₀ hy' (ModelField.morseNorm_nonneg y) (n := 2) two_ne_zero
    nlinarith [sq_nonneg ‖posPart d.hk y‖]
  have hnorm := (pow_lt_pow_iff_left₀
    (ModelField.morseNorm_nonneg (upperOrbitCoord X T.τ)) (by positivity : 0 ≤ R / 2) two_ne_zero).mp hi
  exact d.mem_image_of_symm_mem
    (C.strip.modelBall_subset_image_ball C.q hq (upperOrbit_confined_to_cut T _ le_rfl)) hnorm

theorem upperSection_extended_anchor [T2Space P] (T : OriginalUpperModelTube X) :
    upperExtendedModelChart C T.cq (X.gamma T.τ) = recombine (upperNativeChart C).hk
      (Real.sqrt (2 * (S.f C.q - T.cq)) • upperSectionDirection T) 0 := by
  rw [upperExtendedModelChart, ite_eq_left (upperCut_mem_core T)]
  exact upperSection_anchor T

end Poincare4D.B2S
