import RadialBand
import CutoffRadialSmooth
import RelativeSpatialFamilyPatch
import RadialSuspensionTarget
import ActualDeepSuspension
import ActualJointPatch
import InteriorModelOnCore

/-!
# CL-ACTUAL-FREE-FACE-LEVEL-ISOTOPY: L2/L3 proof (actual radial suspension)

Proves `radialSuspensionTarget` (frozen at `ee878456a`, `SUSPENSION_TARGET_FREEZE.sha256` `adf11d5f…`).

1. **Closed-interval uniqueness** (`integralCurve_eq_flow_on_Icc`). A candidate integral curve on `[0, T]` through
   interior points agrees with a complete flow. The candidate is extended by the flow on both sides; then Mathlib's
   open-interval uniqueness applies. This is needed because the suspension time speed is `1` only on `[0, 1]`.
2. **Model field** (`radialNormalized`). For the full-cutoff model family `F_t` (`jointModel`, smooth):
   - the seed is `(0, v)` and the rate is `ρ = d_y F_t (0, v)`;
   - the normalized field `ν = −ρ⁻¹ (0, v)` has `d_y F_t (ν) = −1`.
   Implicit differentiation of the radial root gives `φ'·ρ = −2wτ'` (`root_derivative_identity`).
3. **SAME chart** (`chartFamilyField`). `ν` is pushed through the actual `χ`. It is a smooth section of the native
   tangent bundle over `W × ℝ` on the open `familyDomain`, where `ρ > 0`. It is exactly normalized wherever the actual
   family is the model family (`chartFamilyField_rate`).
4. **Corridor facts** (Codex L1, `actual_cutoff_radial_root`, consumed). The root `w(t, ‖u‖²)` gives the compact
   corridor `(χ(u, √w y), t)`. It lies in the formula ball (`‖m‖² ≤ 2b < R₁²`) with `ρ ≥ w ≥ b/5`.
5. **Patch and suspension.**
   - Codex `relativeSpatialFamilyTarget_holds` (consumed) patches the chart field into the actual spatial family field
     on the WHOLE compact corridor.
   - `exists_suspension_in_open_retaining` reproduces Codex's `exists_general_comparison_suspension_in_open` with the
     extra output `S.normalized = V`.
6. **Trajectory** (`radial_trajectory`, `radial_suspension_endpoint`).
   - On the corridor `S.χ = 1` and the time speed is `1`.
   - The spatial field is `τ'·ν`, and the explicit curve is an integral curve.
   - Uniqueness gives `E(χ(u, √C y)) = χ(u, √(‖u‖² + b/2) y)`.
7. **Actual data** (`normalizedFamily_chart_formula`, `radialSuspensionTarget_holds`).
   - The actual normalized family IS the model family on the interior chart's formula ball. This uses the old-map
     selection `jointFunction_eventually_selected_on_oldMap` and DeepSeek `original_correction_on_core`.
   - The cutoff lies in `{g > c − b}`, which gives the deep fixing.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualFreeFaceLevelIsotopy
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

section Uniqueness
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]

/-- Integral-curve uniqueness on a CLOSED time interval `[0, T]` against a complete flow, for a candidate through
interior points. The candidate is extended by the flow itself on both sides; Mathlib's open-interval uniqueness then
applies. -/
theorem integralCurve_eq_flow_on_Icc {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x => (⟨x, v x⟩ : TangentBundle I M)))
    (Φ : M → ℝ → M) (hΦ : ∀ x, IsMIntegralCurve (Φ x) v) (hΦ0 : ∀ x, Φ x 0 = x)
    {T : ℝ} (hT : 0 < T) (γ : ℝ → M) (hγ : IsMIntegralCurveOn γ v (Icc 0 T))
    (hγi : ∀ t ∈ Icc 0 T, I.IsInteriorPoint (γ t)) :
    ∀ t ∈ Icc 0 T, γ t = Φ (γ 0) t := by
  set x := γ 0 with hx
  have hint : IsOpen {p : M | I.IsInteriorPoint p} := ModelWithCorners.isOpen_interior (n := 1) one_ne_zero
  obtain ⟨δ₁, hδ₁, hb₁⟩ : ∃ δ > 0, ∀ t, |t| < δ → I.IsInteriorPoint (Φ x t) := by
    have hc := (hΦ x).continuous
    have hm : Φ x ⁻¹' {p | I.IsInteriorPoint p} ∈ 𝓝 (0:ℝ) :=
      hc.continuousAt.preimage_mem_nhds (hint.mem_nhds (by rw [hΦ0]; exact hγi 0 ⟨le_rfl, hT.le⟩))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hm
    exact ⟨δ, hδ, fun t ht => hball (by simpa [Real.dist_eq] using ht)⟩
  obtain ⟨δ₂, hδ₂, hb₂⟩ : ∃ δ > 0, ∀ t, |t| < δ → I.IsInteriorPoint (Φ (γ T) t) := by
    have hc := (hΦ (γ T)).continuous
    have hm : Φ (γ T) ⁻¹' {p | I.IsInteriorPoint p} ∈ 𝓝 (0:ℝ) :=
      hc.continuousAt.preimage_mem_nhds (hint.mem_nhds (by rw [hΦ0]; exact hγi T ⟨hT.le, le_rfl⟩))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hm
    exact ⟨δ, hδ, fun t ht => hball (by simpa [Real.dist_eq] using ht)⟩
  set δ := min δ₁ δ₂ with hδdef
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let γ' : ℝ → M := fun t => if t < 0 then Φ x t else if t ≤ T then γ t else Φ (γ T) (t - T)
  have hγ'mid : ∀ t ∈ Icc 0 T, γ' t = γ t := by
    intro t ht
    simp only [γ', ite_eq_right (not_lt.mpr ht.1), ite_eq_left ht.2]
  have hγ'left : ∀ t ≤ 0, γ' t = Φ x t := by
    intro t ht
    rcases lt_or_eq_of_le ht with h | h
    · simp only [γ', ite_eq_left h]
    · subst h; rw [hγ'mid 0 ⟨le_rfl, hT.le⟩, hΦ0]
  have hγ'right : ∀ t, T ≤ t → γ' t = Φ (γ T) (t - T) := by
    intro t ht
    rcases lt_or_eq_of_le ht with h | h
    · simp only [γ', ite_eq_right (not_lt.mpr (hT.le.trans h.le)), ite_eq_right (not_le.mpr h)]
    · subst h; rw [hγ'mid _ ⟨hT.le, le_rfl⟩, sub_self, hΦ0]
  have hΦT : IsMIntegralCurve (fun t => Φ (γ T) (t - T)) v := by
    have h := (hΦ (γ T)).comp_add (-T)
    convert h using 1
    funext t; simp [sub_eq_add_neg]
  -- the extended candidate is an integral curve on the open interval
  have hcurve : IsMIntegralCurveOn γ' v (Ioo (-δ) (T + δ)) := by
    intro t ht
    apply HasMFDerivAt.hasMFDerivWithinAt
    rcases lt_trichotomy t 0 with h0 | h0 | h0
    · have hev : γ' =ᶠ[𝓝 t] Φ x := by
        filter_upwards [Iio_mem_nhds h0] with s hs
        exact hγ'left s (le_of_lt hs)
      rw [show γ' t = Φ x t from hγ'left t h0.le]
      exact (hΦ x t).congr_of_eventuallyEq hev
    · subst h0
      have hl : HasMFDerivWithinAt 𝓘(ℝ,ℝ) I γ' (Iic 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ' 0))) := by
        rw [hγ'left 0 le_rfl]
        refine ((hΦ x 0).hasMFDerivWithinAt).congr_of_eventuallyEq ?_ (hγ'left 0 le_rfl)
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact hγ'left s hs
      have hr : HasMFDerivWithinAt 𝓘(ℝ,ℝ) I γ' (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ' 0))) := by
        rw [hγ'mid 0 ⟨le_rfl, hT.le⟩]
        refine ((hγ 0 ⟨le_rfl, hT.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hT)).congr_of_eventuallyEq
          ?_ (hγ'mid 0 ⟨le_rfl, hT.le⟩)
        filter_upwards [Icc_mem_nhdsGE hT] with s hs
        exact hγ'mid s hs
      have hu := hl.union hr
      rw [Iic_union_Ici] at hu
      exact hasMFDerivWithinAt_univ.mp hu
    · rcases lt_trichotomy t T with hT' | hT' | hT'
      · have hev : γ' =ᶠ[𝓝 t] γ := by
          filter_upwards [Icc_mem_nhds h0 hT'] with s hs
          exact hγ'mid s hs
        rw [hγ'mid t ⟨h0.le, hT'.le⟩]
        exact ((hγ t ⟨h0.le, hT'.le⟩).hasMFDerivAt (Icc_mem_nhds h0 hT')).congr_of_eventuallyEq hev
      · subst hT'
        have hl : HasMFDerivWithinAt 𝓘(ℝ,ℝ) I γ' (Iic t) t ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ' t))) := by
          rw [hγ'mid t ⟨h0.le, le_rfl⟩]
          refine ((hγ t ⟨h0.le, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE h0)).congr_of_eventuallyEq
            ?_ (hγ'mid t ⟨h0.le, le_rfl⟩)
          filter_upwards [Icc_mem_nhdsLE h0] with s hs
          exact hγ'mid s hs
        have hr : HasMFDerivWithinAt 𝓘(ℝ,ℝ) I γ' (Ici t) t ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ' t))) := by
          have he : γ' t = Φ (γ t) (t - t) := hγ'right t le_rfl
          rw [he]
          refine ((hΦT t).hasMFDerivWithinAt).congr_of_eventuallyEq ?_ he
          filter_upwards [self_mem_nhdsWithin] with s hs
          exact hγ'right s hs
        have hu := hl.union hr
        rw [Iic_union_Ici] at hu
        exact hasMFDerivWithinAt_univ.mp hu
      · have hev : γ' =ᶠ[𝓝 t] (fun t => Φ (γ T) (t - T)) := by
          filter_upwards [Ioi_mem_nhds hT'] with s hs
          exact hγ'right s (le_of_lt hs)
        rw [show γ' t = Φ (γ T) (t - T) from hγ'right t hT'.le]
        exact (hΦT t).congr_of_eventuallyEq hev
  have hinterior : ∀ t ∈ Ioo (-δ) (T + δ), I.IsInteriorPoint (γ' t) := by
    intro t ht
    by_cases h0 : t < 0
    · rw [hγ'left t h0.le]
      exact hb₁ t (by rw [abs_lt]; constructor <;> linarith [ht.1, min_le_left δ₁ δ₂])
    · by_cases hT' : t ≤ T
      · rw [hγ'mid t ⟨not_lt.mp h0, hT'⟩]; exact hγi t ⟨not_lt.mp h0, hT'⟩
      · rw [hγ'right t (le_of_lt (not_le.mp hT'))]
        exact hb₂ _ (by rw [abs_lt]; constructor <;> linarith [ht.2, min_le_right δ₁ δ₂, not_le.mp hT'])
  have h0 : (0:ℝ) ∈ Ioo (-δ) (T + δ) := ⟨by linarith, by linarith⟩
  have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff h0 hinterior hv hcurve
    ((hΦ x).isMIntegralCurveOn _) (by rw [hΦ0, hγ'mid 0 ⟨le_rfl, hT.le⟩])
  intro t ht
  rw [← hγ'mid t ht]
  exact heq ⟨by linarith [ht.1], by linarith [ht.2]⟩
end Uniqueness

section ModelFamily
open ProperMorseHandleCharts ActualSmoothMorseNormalProducts
variable (c ε r δ R₀ R₁ : ℝ)

theorem contDiff_normalForm (hk : 2 ≤ 5) (c : ℝ) : ContDiff ℝ ∞ (morseNormalForm hk c) := by
  have h : morseNormalForm hk c = fun y => c + (1 / 2) * (‖posL hk y‖ ^ 2 - ‖negL hk y‖ ^ 2) := by
    funext y; exact morseNormalForm_split hk c y
  rw [h]
  exact contDiff_const.add (contDiff_const.mul
    (((contDiff_norm_sq ℝ).comp (posL hk).contDiff).sub ((contDiff_norm_sq ℝ).comp (negL hk).contDiff)))

/-- The full-cutoff model family as a joint function of time and model point. -/
def jointModel (z : ℝ × MorseModel 5) : ℝ := modelSublevelFamily two_le_five c ε r δ R₀ R₁ z.1 z.2

theorem contDiff_jointModel : ContDiff ℝ ∞ (jointModel c ε r δ R₀ R₁) := by
  unfold jointModel modelSublevelFamily
  have hR := contDiff_modelRoundedFunction two_le_five c ε r δ R₀ R₁
  have hN := contDiff_normalForm two_le_five c
  exact ((contDiff_const.sub contDiff_fst).mul ((hR.comp contDiff_snd).sub contDiff_const)).add
    (contDiff_fst.mul (((hN.comp contDiff_snd).sub contDiff_const).sub contDiff_const))

/-- The positive radial seed `(0, v)`. -/
def radialSeed (y : MorseModel 5) : MorseModel 5 := recombine two_le_five 0 (posPart two_le_five y)

theorem contDiff_radialSeed : ContDiff ℝ ∞ radialSeed :=
  (contDiff_recombine_zero two_le_five).comp (posL two_le_five).contDiff

/-- The model radial rate `d_y F_t (0, v)`. -/
def radialRate (z : ℝ × MorseModel 5) : ℝ :=
  fderiv ℝ (fun y => modelSublevelFamily two_le_five c ε r δ R₀ R₁ z.1 y) z.2 (radialSeed z.2)

theorem contDiff_radialRate : ContDiff ℝ ∞ (radialRate c ε r δ R₀ R₁) := by
  have h1 : ContDiff ℝ ∞ (fun z : ℝ × MorseModel 5 =>
      fderiv ℝ (fun y => modelSublevelFamily two_le_five c ε r δ R₀ R₁ z.1 y) z.2) := by
    have hu : ContDiff ℝ ∞ (Function.uncurry fun (z : ℝ × MorseModel 5) (y : MorseModel 5) =>
        modelSublevelFamily two_le_five c ε r δ R₀ R₁ z.1 y) :=
      (contDiff_jointModel c ε r δ R₀ R₁).comp (contDiff_fst.fst.prodMk contDiff_snd)
    exact hu.fderiv contDiff_snd (by simp)
  exact h1.clm_apply (contDiff_radialSeed.comp contDiff_snd)

/-- The time-dependent normalized model radial field `-(rate)⁻¹ • (0, v)`. -/
def radialNormalized (z : ℝ × MorseModel 5) : MorseModel 5 :=
  -(radialRate c ε r δ R₀ R₁ z)⁻¹ • radialSeed z.2

theorem contDiffOn_radialNormalized :
    ContDiffOn ℝ ∞ (radialNormalized c ε r δ R₀ R₁) {z | radialRate c ε r δ R₀ R₁ z ≠ 0} := by
  exact (((contDiff_radialRate c ε r δ R₀ R₁).contDiffOn.inv fun z hz => hz).neg).smul
    (contDiff_radialSeed.comp contDiff_snd).contDiffOn

theorem radialNormalized_rate (z : ℝ × MorseModel 5) (hz : radialRate c ε r δ R₀ R₁ z ≠ 0) :
    fderiv ℝ (fun y => modelSublevelFamily two_le_five c ε r δ R₀ R₁ z.1 y) z.2
      (radialNormalized c ε r δ R₀ R₁ z) = -1 := by
  unfold radialNormalized
  rw [map_smul, smul_eq_mul]
  change -(radialRate c ε r δ R₀ R₁ z)⁻¹ * radialRate c ε r δ R₀ R₁ z = -1
  rw [neg_mul, inv_mul_cancel₀ hz]
end ModelFamily

section ChartFamily
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts ActualSmoothMorseNormalProducts
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {c : ℝ}
variable (D : MorseChart 5 2 two_le_five c fiveModel g) (ε r δ R₀ R₁ : ℝ)

/-- The SAME-chart pushforward of the normalized model radial field, at each time. -/
def chartFamilyField (z : CappedCylinder (U:Set P) × ℝ) : TangentSpace nativeModel z.1 :=
  mfderivWithin 𝓘(ℝ, MorseModel 5) nativeModel D.χ (Metric.ball 0 D.smoothRadius) (D.χ.symm z.1)
    (radialNormalized c ε r δ R₀ R₁ (z.2, D.χ.symm z.1))

/-- The open chart ball of the family formula. -/
def formulaBall (Rf : ℝ) : Set (MorseModel 5) :=
  Metric.ball 0 D.smoothRadius ∩ {y | morseNorm 5 y < Rf}

/-- The open domain of the normalized radial family field: the formula ball, with positive model radial rate. -/
def familyDomain (Rf : ℝ) : Set (CappedCylinder (U:Set P) × ℝ) :=
  {z | z.1 ∈ D.χ '' formulaBall D Rf ∧ 0 < radialRate c ε r δ R₀ R₁ (z.2, D.χ.symm z.1)}

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem formulaBall_subset_source {Rf : ℝ} (hRf : Rf ≤ D.R) : formulaBall D Rf ⊆ D.χ.source :=
  fun y hy => D.closedBall_subset_source y (le_of_lt (lt_of_lt_of_le hy.2 hRf))

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem isOpen_formulaBall (Rf : ℝ) : IsOpen (formulaBall D Rf) :=
  Metric.isOpen_ball.inter (isOpen_lt (continuous_norm.comp (PiLp.continuous_toLp 2 _)) continuous_const)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem isOpen_familyDomain {Rf : ℝ} (hRf : Rf ≤ D.R) : IsOpen (familyDomain D ε r δ R₀ R₁ Rf) := by
  have hO : IsOpen (D.χ '' formulaBall D Rf) :=
    D.χ.isOpen_image_of_subset_source (isOpen_formulaBall D Rf) (formulaBall_subset_source D hRf)
  have hcont : ContinuousOn (fun z : CappedCylinder (U:Set P) × ℝ =>
      radialRate c ε r δ R₀ R₁ (z.2, D.χ.symm z.1)) ((D.χ '' formulaBall D Rf) ×ˢ univ) := by
    refine (contDiff_radialRate c ε r δ R₀ R₁).continuous.comp_continuousOn
      (continuous_snd.continuousOn.prodMk ?_)
    refine (D.χ.continuousOn_symm.comp continuous_fst.continuousOn ?_)
    rintro z ⟨⟨y, hy, hz⟩, -⟩
    rw [← hz]; exact D.χ.map_source (formulaBall_subset_source D hRf hy)
  have hset : familyDomain D ε r δ R₀ R₁ Rf = ((D.χ '' formulaBall D Rf) ×ˢ univ) ∩
      (fun z : CappedCylinder (U:Set P) × ℝ => radialRate c ε r δ R₀ R₁ (z.2, D.χ.symm z.1)) ⁻¹' Ioi 0 := by
    ext z
    simp only [familyDomain, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true, mem_preimage, mem_Ioi]
  rw [hset]
  exact hcont.isOpen_inter_preimage (hO.prod isOpen_univ) (isOpen_Ioi (a := (0:ℝ)))

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem familyDomain_mem {Rf : ℝ} {z : CappedCylinder (U:Set P) × ℝ} (hz : z ∈ familyDomain D ε r δ R₀ R₁ Rf) :
    ∃ y ∈ formulaBall D Rf, z.1 = D.χ y := by
  obtain ⟨y, hy, hzy⟩ := hz.1; exact ⟨y, hy, hzy.symm⟩

theorem chartFamilyField_smoothOn {Rf : ℝ} (hRf : Rf ≤ D.R) :
    ContMDiffOn (nativeModel.prod 𝓘(ℝ,ℝ)) nativeModel.tangent ∞
      (fun z => (⟨z.1, chartFamilyField D ε r δ R₀ R₁ z⟩ : TangentBundle nativeModel (CappedCylinder (U:Set P))))
      (familyDomain D ε r δ R₀ R₁ Rf) := by
  have hT := (chart_native_smooth D).contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    (Metric.isOpen_ball.uniqueMDiffOn)
  have hmaps1 : MapsTo (fun z : CappedCylinder (U:Set P) × ℝ => z.1) (familyDomain D ε r δ R₀ R₁ Rf)
      (D.χ '' Metric.ball 0 D.smoothRadius) := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := familyDomain_mem D ε r δ R₀ R₁ hz
    exact ⟨y, hy.1, hzy.symm⟩
  have h1 : ContMDiffOn (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ, MorseModel 5) ∞ (fun z => D.χ.symm z.1)
      (familyDomain D ε r δ R₀ R₁ Rf) :=
    (chart_native_symm_smooth D).comp contMDiff_fst.contMDiffOn hmaps1
  have hpair : ContMDiffOn (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ, ℝ × MorseModel 5) ∞
      (fun z : CappedCylinder (U:Set P) × ℝ => (z.2, D.χ.symm z.1)) (familyDomain D ε r δ R₀ R₁ Rf) :=
    contMDiff_snd.contMDiffOn.prodMk_space h1
  have hmaps2 : MapsTo (fun z : CappedCylinder (U:Set P) × ℝ => (z.2, D.χ.symm z.1))
      (familyDomain D ε r δ R₀ R₁ Rf) {z | radialRate c ε r δ R₀ R₁ z ≠ 0} :=
    fun z hz => ne_of_gt hz.2
  have h2 : ContMDiffOn (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ, MorseModel 5) ∞
      (fun z : CappedCylinder (U:Set P) × ℝ => radialNormalized c ε r δ R₀ R₁ (z.2, D.χ.symm z.1))
      (familyDomain D ε r δ R₀ R₁ Rf) :=
    (contDiffOn_radialNormalized c ε r δ R₀ R₁).contMDiffOn.comp hpair hmaps2
  have h12 := h1.prodMk_space h2
  rw [modelWithCornersSelf_prod] at h12
  have hS : ContMDiffOn (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ, MorseModel 5).tangent ∞
      (fun z : CappedCylinder (U:Set P) × ℝ => (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, MorseModel 5)).symm
        (D.χ.symm z.1, radialNormalized c ε r δ R₀ R₁ (z.2, D.χ.symm z.1))) (familyDomain D ε r δ R₀ R₁ Rf) :=
    contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp_contMDiffOn h12
  have hcomp := hT.comp hS (fun z hz => by
    obtain ⟨y, hy, hzy⟩ := familyDomain_mem D ε r δ R₀ R₁ hz
    show D.χ.symm z.1 ∈ Metric.ball 0 D.smoothRadius
    rw [hzy, D.χ.left_inv (formulaBall_subset_source D hRf hy)]; exact hy.1)
  refine hcomp.congr ?_
  intro z hz
  obtain ⟨y, hy, hzy⟩ := familyDomain_mem D ε r δ R₀ R₁ hz
  obtain ⟨z1, t⟩ := z
  simp only at hzy
  subst hzy
  have hys : D.χ.symm (D.χ y) = y := D.χ.left_inv (formulaBall_subset_source D hRf hy)
  show (⟨D.χ y, chartFamilyField D ε r δ R₀ R₁ (D.χ y, t)⟩ : TangentBundle nativeModel _) =
    tangentMapWithin 𝓘(ℝ, MorseModel 5) nativeModel D.χ (Metric.ball 0 D.smoothRadius)
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, MorseModel 5)).symm
        (D.χ.symm (D.χ y), radialNormalized c ε r δ R₀ R₁ (t, D.χ.symm (D.χ y))))
  unfold chartFamilyField
  rw [hys]
  rfl

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem chartFamilyField_apply {Rf : ℝ} (hRf : Rf ≤ D.R) {y : MorseModel 5} (hy : y ∈ formulaBall D Rf)
    (t : ℝ) :
    chartFamilyField D ε r δ R₀ R₁ (D.χ y, t) =
      mfderiv 𝓘(ℝ, MorseModel 5) nativeModel D.χ y (radialNormalized c ε r δ R₀ R₁ (t, y)) := by
  have hys : D.χ.symm (D.χ y) = y := D.χ.left_inv (formulaBall_subset_source D hRf hy)
  unfold chartFamilyField
  rw [hys, mfderivWithin_of_isOpen Metric.isOpen_ball hy.1]

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Exact normalization: wherever the actual family is the model family on the formula ball, the SAME-chart field
has spatial rate `-1`. -/
theorem chartFamilyField_rate {Rf : ℝ} (hRf : Rf ≤ D.R) (Hf : CappedCylinder (U:Set P) × ℝ → ℝ)
    (hH : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ Hf)
    (hform : ∀ y, morseNorm 5 y < Rf → ∀ s, Hf (D.χ y, s) = modelSublevelFamily two_le_five c ε r δ R₀ R₁ s y)
    (z : CappedCylinder (U:Set P) × ℝ) (hz : z ∈ familyDomain D ε r δ R₀ R₁ Rf) :
    mfderiv nativeModel 𝓘(ℝ,ℝ) (fun x => Hf (x, z.2)) z.1 (chartFamilyField D ε r δ R₀ R₁ z) = -1 := by
  obtain ⟨y, hy, hzy⟩ := familyDomain_mem D ε r δ R₀ R₁ hz
  have hrate := hz.2
  obtain ⟨z1, t⟩ := z
  simp only at hzy hrate ⊢
  subst hzy
  have hys : D.χ.symm (D.χ y) = y := D.χ.left_inv (formulaBall_subset_source D hRf hy)
  rw [hys] at hrate
  rw [chartFamilyField_apply D ε r δ R₀ R₁ hRf hy t]
  have hgd : MDifferentiableAt nativeModel 𝓘(ℝ,ℝ) (fun x => Hf (x, t)) (D.χ y) :=
    ((hH.comp (contMDiff_id.prodMk contMDiff_const)) (D.χ y)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp y hgd (chart_mdifferentiableAt D hy.1)
  have h1 : mfderiv nativeModel 𝓘(ℝ,ℝ) (fun x => Hf (x, t)) (D.χ y)
      (mfderiv 𝓘(ℝ, MorseModel 5) nativeModel D.χ y (radialNormalized c ε r δ R₀ R₁ (t, y))) =
      mfderiv 𝓘(ℝ, MorseModel 5) 𝓘(ℝ,ℝ) ((fun x => Hf (x, t)) ∘ D.χ) y
        (radialNormalized c ε r δ R₀ R₁ (t, y)) := by
    rw [hcomp]; rfl
  rw [h1, mfderiv_eq_fderiv]
  have heq : ((fun x => Hf (x, t)) ∘ D.χ) =ᶠ[𝓝 y]
      (fun y => modelSublevelFamily two_le_five c ε r δ R₀ R₁ t y) := by
    have hopen : IsOpen {y : MorseModel 5 | morseNorm 5 y < Rf} :=
      isOpen_lt (continuous_norm.comp (PiLp.continuous_toLp 2 _)) continuous_const
    filter_upwards [hopen.mem_nhds hy.2] with y' hy'
    exact hform y' hy' t
  show fderiv ℝ ((fun x => Hf (x, t)) ∘ D.χ) y (radialNormalized c ε r δ R₀ R₁ (t, y)) = -1
  rw [heq.fderiv_eq]
  exact radialNormalized_rate c ε r δ R₀ R₁ (t, y) (ne_of_gt hrate)
end ChartFamily

section Implicit
open ProperMorseHandleCharts ActualSmoothMorseNormalProducts
variable (c ε r δ R₀ R₁ : ℝ)

theorem recombine_zero_smul (a : ℝ) (b : EuclideanSpace ℝ (Fin (5 - 2))) :
    recombine two_le_five (0 : EuclideanSpace ℝ (Fin 2)) (a • b) = a • recombine two_le_five 0 b := by
  funext i
  by_cases h : i.val < 2
  · simp [recombine, h]
  · simp [recombine, h]

theorem hasDerivAt_recombine_smul (n₀ : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin (5 - 2)))
    {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => recombine two_le_five n₀ (f s • y)) (recombine two_le_five 0 (f' • y)) t := by
  rw [hasDerivAt_pi]
  intro i
  by_cases h : i.val < 2
  · simp only [recombine, h, dite_true]
    exact hasDerivAt_const t _
  · simp only [recombine, h, dite_false]
    simpa [PiLp.smul_apply] using hf.smul_const (y ⟨i.val - 2, by have := i.isLt; omega⟩)

/-- The time rate of the model family at `(t, m)`. -/
def timeRate (z : ℝ × MorseModel 5) : ℝ := fderiv ℝ (jointModel c ε r δ R₀ R₁) z (1, 0)

theorem hasDerivAt_jointModel_time (z : ℝ × MorseModel 5) :
    HasDerivAt (fun s => modelSublevelFamily two_le_five c ε r δ R₀ R₁ s z.2) (timeRate c ε r δ R₀ R₁ z) z.1 := by
  have hd : HasFDerivAt (jointModel c ε r δ R₀ R₁) (fderiv ℝ (jointModel c ε r δ R₀ R₁) z) z :=
    ((contDiff_jointModel c ε r δ R₀ R₁).differentiable (by simp) z).hasFDerivAt
  have hc : HasDerivAt (fun s : ℝ => ((s, z.2) : ℝ × MorseModel 5)) ((1 : ℝ), (0 : MorseModel 5)) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
  have := hd.comp_hasDerivAt (x := z.1) hc
  exact this

theorem radialRate_eq_fderiv (z : ℝ × MorseModel 5) :
    radialRate c ε r δ R₀ R₁ z = fderiv ℝ (jointModel c ε r δ R₀ R₁) z (0, radialSeed z.2) := by
  have hd : HasFDerivAt (jointModel c ε r δ R₀ R₁) (fderiv ℝ (jointModel c ε r δ R₀ R₁) z) z :=
    ((contDiff_jointModel c ε r δ R₀ R₁).differentiable (by simp) z).hasFDerivAt
  have hi : HasFDerivAt (fun y : MorseModel 5 => ((z.1, y) : ℝ × MorseModel 5))
      (ContinuousLinearMap.inr ℝ ℝ (MorseModel 5)) z.2 := hasFDerivAt_prodMk_right z.1 z.2
  have h := hd.comp z.2 hi
  unfold radialRate
  rw [show (fun y => modelSublevelFamily two_le_five c ε r δ R₀ R₁ z.1 y) =
    jointModel c ε r δ R₀ R₁ ∘ fun y => (z.1, y) from rfl, h.fderiv]
  rfl

/-- Implicit differentiation of the radial root: `φ' · ρ = -2 w τ'`. -/
theorem root_derivative_identity (n₀ : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin (5 - 2)))
    {φ : ℝ → ℝ} {φ' t : ℝ} (hφ : HasDerivAt φ φ' t) (hpos : 0 < φ t)
    (hzero : ∀ᶠ s in 𝓝 t, modelSublevelFamily two_le_five c ε r δ R₀ R₁ s
      (recombine two_le_five n₀ (Real.sqrt (φ s) • y)) = 0) :
    φ' * radialRate c ε r δ R₀ R₁ (t, recombine two_le_five n₀ (Real.sqrt (φ t) • y)) =
      -2 * φ t * timeRate c ε r δ R₀ R₁ (t, recombine two_le_five n₀ (Real.sqrt (φ t) • y)) := by
  set m := recombine two_le_five n₀ (Real.sqrt (φ t) • y) with hm
  have hsq : HasDerivAt (fun s => Real.sqrt (φ s)) (φ' / (2 * Real.sqrt (φ t))) t :=
    hφ.sqrt hpos.ne'
  have hcurve := hasDerivAt_recombine_smul n₀ y hsq
  have hd : HasFDerivAt (jointModel c ε r δ R₀ R₁) (fderiv ℝ (jointModel c ε r δ R₀ R₁) (t, m)) (t, m) :=
    ((contDiff_jointModel c ε r δ R₀ R₁).differentiable (by simp) _).hasFDerivAt
  have hc : HasDerivAt (fun s => ((s, recombine two_le_five n₀ (Real.sqrt (φ s) • y)) : ℝ × MorseModel 5))
      ((1 : ℝ), recombine two_le_five 0 ((φ' / (2 * Real.sqrt (φ t))) • y)) t :=
    (hasDerivAt_id t).prodMk hcurve
  have hG := hd.comp_hasDerivAt (x := t) hc
  have hG0 : HasDerivAt (fun s => jointModel c ε r δ R₀ R₁ (s, recombine two_le_five n₀ (Real.sqrt (φ s) • y)))
      0 t := (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq (by
        filter_upwards [hzero] with s hs
        exact hs)
  have huniq := hG.unique hG0
  -- split the derivative into its time and radial parts
  have hsplit : ((1 : ℝ), recombine two_le_five 0 ((φ' / (2 * Real.sqrt (φ t))) • y)) =
      ((1 : ℝ), (0 : MorseModel 5)) + ((0 : ℝ), (φ' / (2 * φ t)) • radialSeed m) := by
    have hS : Real.sqrt (φ t) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have hseed : radialSeed m = recombine two_le_five 0 (Real.sqrt (φ t) • y) := by
      unfold radialSeed; rw [hm, posPart_recombine]
    rw [hseed, ← recombine_zero_smul, smul_smul]
    ext <;> simp
    have hw : Real.sqrt (φ t) * Real.sqrt (φ t) = φ t := Real.mul_self_sqrt hpos.le
    have : φ' / (2 * Real.sqrt (φ t)) = φ' / (2 * φ t) * Real.sqrt (φ t) := by
      rw [eq_comm, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
      linear_combination (2*φ') * hw
    rw [this]
  rw [hsplit, map_add] at huniq
  have h2 : fderiv ℝ (jointModel c ε r δ R₀ R₁) (t, m) ((0 : ℝ), (φ' / (2 * φ t)) • radialSeed m) =
      (φ' / (2 * φ t)) * radialRate c ε r δ R₀ R₁ (t, m) := by
    rw [radialRate_eq_fderiv, show ((0 : ℝ), (φ' / (2 * φ t)) • radialSeed m) =
      (φ' / (2 * φ t)) • ((0 : ℝ), radialSeed (t, m).2) by ext <;> simp, map_smul, smul_eq_mul]
  rw [h2] at huniq
  change timeRate c ε r δ R₀ R₁ (t, m) + φ' / (2 * φ t) * radialRate c ε r δ R₀ R₁ (t, m) = 0 at huniq
  have hφ0 : φ t ≠ 0 := hpos.ne'
  field_simp at huniq
  linarith
end Implicit

section Trajectory
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts ActualSmoothMorseNormalProducts
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment NativeCriticalAttachment ActualJointRoundingContract
open NativeJointSuspension ActualCutoffRadialRoot
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {c : ℝ}
variable (D : MorseChart 5 2 two_le_five c fiveModel g) {η : ℝ} (q : RoundingData D η)
  {b : ℝ} (hb : 0 < b) (hq : Ratios q b)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem prod_isInteriorPoint {x : CappedCylinder (U:Set P)} (hx : nativeModel.IsInteriorPoint x) (t : ℝ) :
    (nativeModel.prod 𝓘(ℝ,ℝ)).IsInteriorPoint (x, t) := by
  show (x, t) ∈ ModelWithCorners.interior (CappedCylinder (U:Set P) × ℝ)
  rw [ModelWithCorners.interior_prod]
  exact ⟨hx, by simp [ModelWithCorners.interior_eq_univ]⟩

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- The L1 facts on the actual corridor: positive root, norm inside the formula ball, positive radial rate. -/
theorem corridor_facts {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖^2 ≤ 3*b/4)
    (y : EuclideanSpace ℝ (Fin 3)) (hy : ‖y‖ = 1) :
    b/5 ≤ radialRoot q b hb hq t (‖u‖^2) ∧
      modelSublevelFamily two_le_five c q.ε q.r q.δ q.R₀ q.R₁ t
        (radialPoint u y (radialRoot q b hb hq t (‖u‖^2))) = 0 ∧
      radialPoint u y (radialRoot q b hb hq t (‖u‖^2)) ∈ formulaBall D q.R₁ ∧
      0 < radialRate c q.ε q.r q.δ q.R₀ q.R₁ (t, radialPoint u y (radialRoot q b hb hq t (‖u‖^2))) := by
  have hspec := radialRoot_spec q hb hq (sq_nonneg ‖u‖) hu ht
  have hw0 : 0 ≤ radialRoot q b hb hq t (‖u‖^2) := by
    have := (cap_bounds q hb hq hu); linarith [hspec.1.1, this.1]
  obtain ⟨w, hwI, hw5, hwpos, hweq, hwuniq, h2b, hbounds⟩ :=
    actualCutoffRadialTarget_holds (D := D) q b hb hq t u ht hu
  have hzero : ∀ y' : EuclideanSpace ℝ (Fin 3), ‖y'‖ = 1 →
      modelSublevelFamily (by decide : 2 ≤ 5) c q.ε q.r q.δ q.R₀ q.R₁ t
        (radialPoint u y' (radialRoot q b hb hq t (‖u‖^2))) = 0 := by
    intro y' hy'
    rw [actual_model_eq_scalar q t u y' hy' hw0]; exact hspec.2
  have hweq' : radialRoot q b hb hq t (‖u‖^2) = w := hwuniq _ hspec.1 hzero
  obtain ⟨hn2, hρ, -⟩ := hbounds y hy
  rw [← hweq'] at hn2 hρ hw5
  refine ⟨hw5, hzero y hy, ⟨?_, ?_⟩, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right]
    have hR := q.R₂_smooth
    have hR1 := q.R₁_R₂
    have hR0 : 0 < q.R₁ := lt_of_le_of_lt q.R₀_nonneg q.R₀_R₁
    have hlt : morseNorm 5 (radialPoint u y (radialRoot q b hb hq t (‖u‖^2))) < q.R₁ :=
      (pow_lt_pow_iff_left₀ (norm_nonneg _) hR0.le two_ne_zero).1 (lt_of_le_of_lt hn2 h2b)
    exact lt_of_le_of_lt (norm_le_morseNorm _) (by linarith)
  · show morseNorm 5 _ < q.R₁
    have hR0 : 0 < q.R₁ := lt_of_le_of_lt q.R₀_nonneg q.R₀_R₁
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hR0.le two_ne_zero).1 (lt_of_le_of_lt hn2 h2b)
  · exact lt_of_lt_of_le (by linarith) hρ
/-- **L3 core: the actual suspension trajectory.** If the normalized field of a suspension `S` of `Hf` equals the
SAME-chart normalized radial field on the corridor, then the actual flow from the free-face point
`χ(u, √C(‖u‖²) y)` follows `(χ(u, √w(t) y), t)` for `t ∈ [0, 1]`, with `w` the L1 root. -/
theorem radial_trajectory (hint : ∀ x ∈ D.χ.target, nativeModel.IsInteriorPoint x)
    (Hf : CappedCylinder (U:Set P) × ℝ → ℝ) (hH : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ Hf)
    (hform : ∀ y, morseNorm 5 y < q.R₁ → ∀ s, Hf (D.χ y, s) = modelSublevelFamily two_le_five c q.ε q.r q.δ q.R₀ q.R₁ s y)
    {ε' : ℝ} (S : GeneralComparisonSuspension U Hf ε')
    (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖^2 ≤ 3*b/4) (y : EuclideanSpace ℝ (Fin 3)) (hy : ‖y‖ = 1)
    (hV : ∀ t ∈ Icc (0:ℝ) 1, S.normalized.V (D.χ (radialPoint u y (radialRoot q b hb hq t (‖u‖^2))), t) =
      chartFamilyField D q.ε q.r q.δ q.R₀ q.R₁ (D.χ (radialPoint u y (radialRoot q b hb hq t (‖u‖^2))), t)) :
    ∀ t ∈ Icc (0:ℝ) 1, S.dynamics.flow (D.χ (radialPoint u y (cap q (‖u‖^2))), 0) t =
      (D.χ (radialPoint u y (radialRoot q b hb hq t (‖u‖^2))), t) := by
  have hR₁ : q.R₁ ≤ D.R := le_of_lt (lt_of_lt_of_le q.R₁_R₂ q.R₂_le)
  set a := ‖u‖^2 with ha
  let wr : ℝ → ℝ := fun t => radialRoot q b hb hq t a
  let Γ : ℝ → CappedCylinder (U:Set P) × ℝ := fun t => (D.χ (radialPoint u y (wr t)), t)
  have hΓint : ∀ t ∈ Icc (0:ℝ) 1, (nativeModel.prod 𝓘(ℝ,ℝ)).IsInteriorPoint (Γ t) := by
    intro t ht
    obtain ⟨-, -, hball, -⟩ := corridor_facts D q hb hq ht u hu y hy
    exact prod_isInteriorPoint (hint _ (D.χ.map_source (formulaBall_subset_source D hR₁ hball))) t
  have hΓ : IsMIntegralCurveOn Γ S.Z (Icc 0 1) := by
    intro t ht
    obtain ⟨hw5, hzero0, hball, hrate⟩ := corridor_facts D q hb hq ht u hu y hy
    have hwpos : 0 < wr t := lt_of_lt_of_le (by linarith) hw5
    set m := radialPoint u y (wr t) with hm
    -- the local IFT extension of the root
    obtain ⟨φ, hφc, hφeq, hφev⟩ := actualCutoffRadialSmoothTarget_holds (D := D) q b hb hq (t, u) ⟨ht, hu⟩
    let φs : ℝ → ℝ := fun s => φ (s, u)
    have hφd : HasFDerivAt φ (fderiv ℝ φ (t, u)) (t, u) := (hφc.differentiableAt (by simp)).hasFDerivAt
    have hpath : HasDerivAt (fun s : ℝ => ((s, u) : ℝ × EuclideanSpace ℝ (Fin 2))) ((1:ℝ), (0 : EuclideanSpace ℝ (Fin 2))) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t u)
    have hφs : HasDerivAt φs (fderiv ℝ φ (t, u) (1, 0)) t := hφd.comp_hasDerivAt t hpath
    set φ' := fderiv ℝ φ (t, u) (1, 0) with hφ'
    have hev : ∀ᶠ s in 𝓝 t, 0 < φs s ∧ ((s, u) ∈ parameterSet b → φs s = jointRoot q b hb hq (s, u)) ∧
        ∀ y' : EuclideanSpace ℝ (Fin 3), ‖y'‖ = 1 →
          modelSublevelFamily (by decide : 2 ≤ 5) c q.ε q.r q.δ q.R₀ q.R₁ s (radialPoint u y' (φs s)) = 0 :=
      hpath.continuousAt.tendsto.eventually hφev
    have hφt : φs t = wr t := hφeq
    have hzero : ∀ᶠ s in 𝓝 t, modelSublevelFamily two_le_five c q.ε q.r q.δ q.R₀ q.R₁ s
        (recombine two_le_five u (Real.sqrt (φs s) • y)) = 0 := by
      filter_upwards [hev] with s hs
      exact hs.2.2 y hy
    have hid := root_derivative_identity c q.ε q.r q.δ q.R₀ q.R₁ u y hφs (by rw [hφt]; exact hwpos) hzero
    rw [hφt] at hid
    change φ' * radialRate c q.ε q.r q.δ q.R₀ q.R₁ (t, m) = -2 * wr t * timeRate c q.ε q.r q.δ q.R₀ q.R₁ (t, m) at hid
    -- the curve agrees with the extension inside the closed interval
    have hwr_ev : wr =ᶠ[𝓝[Icc 0 1] t] φs := by
      filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with s hs hsI
      exact (hs.2.1 ⟨hsI, hu⟩).symm
    have hcurve : HasDerivAt (fun s => recombine two_le_five u (Real.sqrt (φs s) • y))
        (recombine two_le_five 0 ((φ' / (2 * Real.sqrt (φs t))) • y)) t :=
      hasDerivAt_recombine_smul u y (hφs.sqrt (by rw [hφt]; exact hwpos.ne'))
    rw [hφt] at hcurve
    have hmw : HasDerivWithinAt (fun s => radialPoint u y (wr s))
        (recombine two_le_five 0 ((φ' / (2 * Real.sqrt (wr t))) • y)) (Icc 0 1) t := by
      refine hcurve.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [radialPoint, wr, hφt])
      filter_upwards [hwr_ev] with s hs
      simp only [radialPoint]; rw [hs]
    have hmM : HasMFDerivWithinAt 𝓘(ℝ,ℝ) 𝓘(ℝ, MorseModel 5) (fun s => radialPoint u y (wr s)) (Icc 0 1) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (recombine two_le_five 0 ((φ' / (2 * Real.sqrt (wr t))) • y))) :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 hmw.hasFDerivWithinAt
    have hχ := (chart_mdifferentiableAt D hball.1).hasMFDerivAt
    have hγ := hχ.comp_hasMFDerivWithinAt t hmM
    have hpair := hγ.prodMk (hasMFDerivWithinAt_id (I := 𝓘(ℝ,ℝ)) (x := t) (s := Icc 0 1))
    -- the actual suspension field at the curve
    have hHzero : Hf (Γ t) = 0 := by
      show Hf (D.χ m, t) = 0
      rw [hform m hball.2 t]; exact hzero0
    have hstrip : |Hf (Γ t)| ≤ 2 * ε' := by
      rw [hHzero, abs_zero]; exact mul_nonneg (by norm_num) S.positive.le
    have hχone : S.χ (Γ t) = 1 := S.χ_one (Γ t) hstrip ht
    have hactive : (Γ t).1 ∈ S.active := by
      rw [S.active_eq]
      exact ⟨Γ t, subset_tsupport _ (by rw [Function.mem_support, hχone]; exact one_ne_zero), rfl⟩
    have htime : (S.Z (Γ t)).2 = 1 := S.time_unit_active (Γ t) hactive ht
    have hdt : parameterDerivative nativeModel Hf (Γ t) = timeRate c q.ε q.r q.δ q.R₀ q.R₁ (t, m) := by
      have h1 := parameterDerivative_hasDerivAt nativeModel Hf hH (Γ t)
      have h2 : HasDerivAt (fun s => Hf ((Γ t).1, s)) (timeRate c q.ε q.r q.δ q.R₀ q.R₁ (t, m)) t := by
        have h3 := hasDerivAt_jointModel_time c q.ε q.r q.δ q.R₀ q.R₁ (t, m)
        refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
        show Hf (D.χ m, s) = modelSublevelFamily two_le_five c q.ε q.r q.δ q.R₀ q.R₁ s m
        exact hform m hball.2 s
      exact h1.unique h2
    have hspatial : (S.Z (Γ t)).1 = timeRate c q.ε q.r q.δ q.R₀ q.R₁ (t, m) •
        mfderiv 𝓘(ℝ, MorseModel 5) nativeModel D.χ m (radialNormalized c q.ε q.r q.δ q.R₀ q.R₁ (t, m)) := by
      rw [S.point_formula]
      show S.χ (Γ t) • parameterDerivative nativeModel Hf (Γ t) • S.normalized.V (Γ t) = _
      rw [hχone, one_smul, hdt, hV t ht, chartFamilyField_apply D q.ε q.r q.δ q.R₀ q.R₁ hR₁ hball t]
    -- the model velocity identity
    have hvel : recombine two_le_five 0 ((φ' / (2 * Real.sqrt (wr t))) • y) =
        timeRate c q.ε q.r q.δ q.R₀ q.R₁ (t, m) • radialNormalized c q.ε q.r q.δ q.R₀ q.R₁ (t, m) := by
      have hρ : radialRate c q.ε q.r q.δ q.R₀ q.R₁ (t, m) ≠ 0 := ne_of_gt hrate
      have hS : Real.sqrt (wr t) ≠ 0 := (Real.sqrt_pos.2 hwpos).ne'
      have hseed : radialSeed m = recombine two_le_five 0 (Real.sqrt (wr t) • y) := by
        unfold radialSeed; rw [hm]; simp only [radialPoint, posPart_recombine]
      have hφ'eq : φ' = -2 * wr t * timeRate c q.ε q.r q.δ q.R₀ q.R₁ (t, m) /
          radialRate c q.ε q.r q.δ q.R₀ q.R₁ (t, m) := by
        rw [eq_div_iff hρ]; linarith [hid]
      have hscal : φ' / (2 * Real.sqrt (wr t)) = timeRate c q.ε q.r q.δ q.R₀ q.R₁ (t, m) *
          (-(radialRate c q.ε q.r q.δ q.R₀ q.R₁ (t, m))⁻¹ * Real.sqrt (wr t)) := by
        rw [hφ'eq, show -2 * wr t * timeRate c q.ε q.r q.δ q.R₀ q.R₁ (t, m) /
            radialRate c q.ε q.r q.δ q.R₀ q.R₁ (t, m) / (2 * Real.sqrt (wr t)) =
          -(timeRate c q.ε q.r q.δ q.R₀ q.R₁ (t, m) / radialRate c q.ε q.r q.δ q.R₀ q.R₁ (t, m)) *
            (wr t / Real.sqrt (wr t)) by field_simp, Real.div_sqrt]
        ring
      unfold radialNormalized
      rw [hseed, smul_smul, ← recombine_zero_smul, smul_smul, hscal]
      congr 2; ring
    have hZ : S.Z (Γ t) = (timeRate c q.ε q.r q.δ q.R₀ q.R₁ (t, m) •
        mfderiv 𝓘(ℝ, MorseModel 5) nativeModel D.χ m (radialNormalized c q.ε q.r q.δ q.R₀ q.R₁ (t, m)), 1) :=
      Prod.ext hspatial htime
    rw [hZ]
    refine hpair.congr_mfderiv ?_
    apply ContinuousLinearMap.ext_ring
    show ((mfderiv 𝓘(ℝ, MorseModel 5) nativeModel D.χ m
        ((1:ℝ) • recombine two_le_five 0 ((φ' / (2 * Real.sqrt (wr t))) • y))), (1:ℝ)) =
      (1:ℝ) • (timeRate c q.ε q.r q.δ q.R₀ q.R₁ (t, m) •
        mfderiv 𝓘(ℝ, MorseModel 5) nativeModel D.χ m (radialNormalized c q.ε q.r q.δ q.R₀ q.R₁ (t, m)), (1:ℝ))
    rw [one_smul, one_smul, hvel]
    exact Prod.ext ((mfderiv 𝓘(ℝ, MorseModel 5) nativeModel D.χ m).map_smul _ _) rfl
  have hmain := integralCurve_eq_flow_on_Icc (I := nativeModel.prod 𝓘(ℝ,ℝ)) (S.smooth.of_le (by simp))
    S.dynamics.flow S.dynamics.solves S.dynamics.initial one_pos Γ hΓ hΓint
  intro t ht
  have h0 : Γ 0 = (D.χ (radialPoint u y (cap q a)), 0) := by
    show (D.χ (radialPoint u y (radialRoot q b hb hq 0 a)), (0:ℝ)) = _
    rw [radialRoot_zero q hb hq (sq_nonneg _) hu]
  rw [← h0]
  exact (hmain t ht).symm
end Trajectory

section RetainedSuspension
open ProperCobordism BoundaryCompatibleSeed NativeComparisonTransport NativeJointSuspension
open ActualJointDeepTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P)

/-- Codex's `ActualJointDeepTransport.exists_general_comparison_suspension_in_open`, reproduced with the SAME
construction (whose `normalized` field is literally the given `V`) and the strengthened output `S.normalized = V`,
which the original existential statement hides. -/
theorem exists_suspension_in_open_retaining
    [SigmaCompactSpace (CappedCylinder (U : Set P))]
    (H : CappedCylinder (U : Set P) × ℝ → ℝ)
    (hH : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ H)
    (ε : ℝ) (hε : 0 < ε)
    (hK : IsCompact {z : CappedCylinder (U : Set P) × ℝ |
      |H z| ≤ 2*ε ∧ z.2 ∈ Icc (0:ℝ) 1})
    (V : SpatialFamilyField U H {z | |H z| ≤ 2*ε ∧ z.2 ∈ Icc (0:ℝ) 1}) :
    ∀ (O : Set (CappedCylinder (U : Set P) × ℝ)), IsOpen O →
      {z | |H z| ≤ 2*ε ∧ z.2 ∈ Icc (0:ℝ) 1} ⊆ O →
      ∃ S : GeneralComparisonSuspension U H ε, tsupport S.χ ⊆ O ∧ S.normalized = V := by
  intro O hO hKO
  let W := CappedCylinder (U : Set P)
  let K : Set (W×ℝ) := {z | |H z| ≤ 2*ε ∧ z.2 ∈ Icc (0:ℝ) 1}
  obtain ⟨χ,hχsm,hχbounds,hχone,hχcompact,hχsub⟩ := exists_native_compact_cutoff
    (nativeModel.prod 𝓘(ℝ,ℝ)) K O hK hO hKO
  let A : Set W := Prod.fst '' tsupport χ
  have hAc : IsCompact A := hχcompact.image continuous_fst
  obtain ⟨ρ,hρsm,hρbounds,hρone,hρcompact,_⟩ := exists_native_compact_cutoff
    (nativeModel.prod 𝓘(ℝ,ℝ)) (A ×ˢ Icc (-1:ℝ) 2) univ
    (hAc.prod isCompact_Icc) isOpen_univ (subset_univ _)
  let dt : W×ℝ → ℝ := parameterDerivative nativeModel H
  have hdt : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ dt :=
    parameterDerivative_smooth nativeModel H hH
  let Z : (z:W×ℝ) → TangentSpace (nativeModel.prod 𝓘(ℝ,ℝ)) z :=
    fun z => (χ z • (dt z • V.V z),ρ z*temporalCutoff z.2)
  have hZsm : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) (nativeModel.prod 𝓘(ℝ,ℝ)).tangent ∞
      (fun z => (⟨z,Z z⟩ : TangentBundle (nativeModel.prod 𝓘(ℝ,ℝ)) (W×ℝ))) := by
    simpa only [mul_smul] using suspension_field_smooth nativeModel V.V V.lift_smooth
      (fun z => χ z*dt z) (fun z => ρ z*temporalCutoff z.2) (hχsm.mul hdt)
      (hρsm.mul (temporalCutoff_smooth.comp (contMDiff_snd (M:=W))))
  have hχout : ∀ z:W×ℝ, z.1 ∉ A → χ z = 0 := by
    intro z hz
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact hz ⟨z,h,rfl⟩
  have hKA : ∀ z∈K, z.1 ∈ A := by
    intro z hz
    refine ⟨z,subset_closure ?_,rfl⟩
    change χ z ≠ 0
    rw [hχone z hz]
    exact one_ne_zero
  have hρunit : ∀ z:W×ℝ, z.1 ∈ A → z.2 ∈ Icc (0:ℝ) 1 →
      ρ z*temporalCutoff z.2 = 1 := by
    intro z hz hs
    rw [hρone z ⟨hz,⟨by linarith [hs.1],by linarith [hs.2]⟩⟩,
      temporalCutoff_one hs,one_mul]
  refine ⟨{
    positive := hε
    H_smooth := hH
    normalized := V
    χ := χ
    ρ := ρ
    χ_smooth := hχsm
    ρ_smooth := hρsm
    χ_bounds := hχbounds
    ρ_bounds := hρbounds
    χ_compact := hχcompact
    ρ_compact := hρcompact
    χ_one := fun z hz hs => hχone z ⟨hz,hs⟩
    active := A
    active_eq := rfl
    active_compact := hAc
    ρ_one := fun z hz hs => hρone z ⟨hz,hs⟩
    Z := Z
    point_formula := fun _ => rfl
    smooth := hZsm
    compact_support := suspension_support_compact V.V dt χ ρ hχcompact hρcompact
    tangent_ends := ?_
    level_rate_zero := ?_
    time_bounds := ?_
    time_unit_active := hρunit
    spatial_zero_outside := ?_ },hχsub,rfl⟩
  · intro z hz
    change (mfderiv nativeModel 𝓘(ℝ,ℝ) (height U) z.1 (χ z • (dt z • V.V z)) : ℝ) = 0
    rw [map_smul,map_smul,V.tangent_ends z hz,smul_zero,smul_zero]
  · intro z hz hs
    have hkz : z∈K := ⟨hz,hs⟩
    have hr : NormedSpace.fromTangentSpace (H z)
        (mfderiv nativeModel 𝓘(ℝ,ℝ) (fun x => H (x,z.2)) z.1 (dt z • V.V z)) = -dt z := by
      rw [map_smul,map_smul]
      have hn : NormedSpace.fromTangentSpace (H z)
          (mfderiv nativeModel 𝓘(ℝ,ℝ) (fun x => H (x,z.2)) z.1 (V.V z)) = -1 := V.rate z hkz
      rw [hn,smul_eq_mul,mul_neg_one]
    change (mfderiv (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) H z
      (χ z • (dt z • V.V z),ρ z*temporalCutoff z.2) : ℝ) = 0
    rw [hχone z hkz,one_smul,hρunit z (hKA z hkz) hs]
    exact (joint_rate nativeModel H hH z (dt z)
      (parameterDerivative_hasDerivAt nativeModel H hH z) (dt z • V.V z) 1).trans
      (by rw [hr,one_mul,neg_add_cancel]; rfl)
  · intro z
    exact ⟨mul_nonneg (hρbounds z).1 (temporalCutoff_bounds z.2).1,
      (mul_le_of_le_one_left (temporalCutoff_bounds z.2).1 (hρbounds z).2).trans
        (temporalCutoff_bounds z.2).2⟩
  · intro z hz
    change χ z • (dt z • V.V z) = 0
    rw [hχout z hz,zero_smul]

end RetainedSuspension

section Endpoint
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts ActualSmoothMorseNormalProducts
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment NativeCriticalAttachment ActualJointRoundingContract
open NativeJointSuspension ActualCutoffRadialRoot ActualRelativeSpatialFamilyPatch
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}

theorem continuous_radialPoint :
    Continuous (fun q : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) × ℝ => radialPoint q.1.1 q.1.2 q.2) :=
  (continuous_recombine (by decide : 2 ≤ 5)).comp (continuous_fst.fst.prodMk
    (continuous_snd.sqrt.smul continuous_fst.snd))

/-- **L2/L3 for a chart.** The SAME-chart normalized radial field is patched into the given spatial family field
(Codex `relativeSpatialFamilyTarget_holds`) on the WHOLE compact corridor. The suspension is built from it, retaining
its normalized field, with cutoff in `O`. Its literal endpoint sends every free-face model point to the outgoing
radial point. -/
theorem radial_suspension_endpoint {k : ℕ} {hk : k ≤ 5} (hk2 : k = 2) {c' : ℝ}
    (D : MorseChart 5 k hk c' fiveModel g) {η : ℝ} (q : RoundingData D η) {b : ℝ} (hb : 0 < b)
    (hq : Ratios q b) (hint : ∀ x ∈ D.χ.target, nativeModel.IsInteriorPoint x)
    (Hf : CappedCylinder (U:Set P) × ℝ → ℝ) (hH : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ Hf)
    (hform : ∀ y, morseNorm 5 y < q.R₁ → ∀ s, Hf (D.χ y, s) = modelSublevelFamily hk c' q.ε q.r q.δ q.R₀ q.R₁ s y)
    [SigmaCompactSpace (CappedCylinder (U:Set P))] {ε' : ℝ} (hε' : 0 < ε')
    (hK : IsCompact {z : CappedCylinder (U:Set P) × ℝ | |Hf z| ≤ 2*ε' ∧ z.2 ∈ Icc (0:ℝ) 1})
    (V₀ : SpatialFamilyField U Hf {z | |Hf z| ≤ 2*ε' ∧ z.2 ∈ Icc (0:ℝ) 1})
    (O : Set (CappedCylinder (U:Set P) × ℝ)) (hO : IsOpen O)
    (hKO : {z : CappedCylinder (U:Set P) × ℝ | |Hf z| ≤ 2*ε' ∧ z.2 ∈ Icc (0:ℝ) 1} ⊆ O) :
    ∃ S : GeneralComparisonSuspension U Hf ε', tsupport S.χ ⊆ O ∧
      ∀ (x : EuclideanSpace ℝ (Fin k)), ‖x‖ ≤ 1 → ∀ (y : EuclideanSpace ℝ (Fin (5-k))), ‖y‖ = 1 →
        S.endpointHomeomorph (D.χ (recombine hk (Real.sqrt (2*q.ε+q.r^2) • x)
          (Real.sqrt (smoothCap q.ε q.r q.δ ((2*q.ε+q.r^2)*‖x‖^2)) • y))) =
        D.χ (recombine hk (Real.sqrt (2*q.ε+q.r^2) • x)
          (Real.sqrt ((2*q.ε+q.r^2)*‖x‖^2 + 2*q.ε) • y)) := by
  subst hk2
  have hR₁ : q.R₁ ≤ D.R := le_of_lt (lt_of_lt_of_le q.R₁_R₂ q.R₂_le)
  -- the compact corridor
  let Kp : Set ((ℝ × EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 3)) :=
    (Icc (0:ℝ) 1 ×ˢ Metric.closedBall 0 (Real.sqrt (3*b/4))) ×ˢ Metric.sphere 0 1
  let M : (ℝ × EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 3) → CappedCylinder (U:Set P) × ℝ :=
    fun p => (D.χ (radialPoint p.1.2 p.2 (jointRoot q b hb hq p.1)), p.1.1)
  have hKp : IsCompact Kp := (isCompact_Icc.prod (isCompact_closedBall _ _)).prod (isCompact_sphere _ _)
  have hpar : ∀ p ∈ Kp, p.1 ∈ parameterSet b := by
    rintro ⟨⟨t, u⟩, y⟩ ⟨⟨ht, hu⟩, -⟩
    refine ⟨ht, ?_⟩
    have h1 : ‖u‖ ≤ Real.sqrt (3*b/4) := by simpa using hu
    have h2 := pow_le_pow_left₀ (norm_nonneg u) h1 2
    rwa [Real.sq_sqrt (by positivity)] at h2
  have hfacts : ∀ p ∈ Kp, radialPoint p.1.2 p.2 (jointRoot q b hb hq p.1) ∈ formulaBall D q.R₁ ∧
      0 < radialRate c' q.ε q.r q.δ q.R₀ q.R₁ (p.1.1, radialPoint p.1.2 p.2 (jointRoot q b hb hq p.1)) := by
    intro p hp
    obtain ⟨-, -, hball, hrate⟩ := corridor_facts D q hb hq (hpar p hp).1 p.1.2 (hpar p hp).2 p.2
      (by simpa using hp.2)
    exact ⟨hball, hrate⟩
  have hMc : ContinuousOn M Kp := by
    have hroot : ContinuousOn (fun p : (ℝ × EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 3) =>
        jointRoot q b hb hq p.1) Kp :=
      (jointRoot_contDiffOn q b hb hq).continuousOn.comp continuous_fst.continuousOn hpar
    have hrad : ContinuousOn (fun p : (ℝ × EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 3) =>
        radialPoint p.1.2 p.2 (jointRoot q b hb hq p.1)) Kp :=
      continuous_radialPoint.comp_continuousOn
        ((continuous_fst.snd.prodMk continuous_snd).continuousOn.prodMk hroot)
    refine ContinuousOn.prodMk ?_ continuous_fst.fst.continuousOn
    exact D.χ.continuousOn.comp hrad (fun p hp => formulaBall_subset_source D hR₁ (hfacts p hp).1)
  let Kc := M '' Kp
  have hKc : IsCompact Kc := hKp.image_of_continuousOn hMc
  have hKcG : Kc ⊆ familyDomain D q.ε q.r q.δ q.R₀ q.R₁ q.R₁ := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨⟨_, (hfacts p hp).1, rfl⟩, ?_⟩
    show 0 < radialRate c' q.ε q.r q.δ q.R₀ q.R₁ (p.1.1, D.χ.symm (D.χ (radialPoint p.1.2 p.2 (jointRoot q b hb hq p.1))))
    rw [D.χ.left_inv (formulaBall_subset_source D hR₁ (hfacts p hp).1)]
    exact (hfacts p hp).2
  have hGint : ∀ z ∈ familyDomain D q.ε q.r q.δ q.R₀ q.R₁ q.R₁, nativeModel.IsInteriorPoint z.1 := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := familyDomain_mem D q.ε q.r q.δ q.R₀ q.R₁ hz
    rw [hzy]; exact hint _ (D.χ.map_source (formulaBall_subset_source D hR₁ hy))
  obtain ⟨patch⟩ := relativeSpatialFamilyTarget_holds U Hf _ V₀ Kc (familyDomain D q.ε q.r q.δ q.R₀ q.R₁ q.R₁)
    hKc (isOpen_familyDomain D q.ε q.r q.δ q.R₀ q.R₁ hR₁) hKcG hGint (chartFamilyField D q.ε q.r q.δ q.R₀ q.R₁)
    (chartFamilyField_smoothOn D q.ε q.r q.δ q.R₀ q.R₁ hR₁)
    (fun z hz => chartFamilyField_rate D q.ε q.r q.δ q.R₀ q.R₁ hR₁ Hf hH hform z hz)
  obtain ⟨S, hSO, hSV⟩ := exists_suspension_in_open_retaining U Hf hH ε' hε' hK patch.field O hO hKO
  refine ⟨S, hSO, ?_⟩
  intro x hx y hy
  set u : EuclideanSpace ℝ (Fin 2) := Real.sqrt (2*q.ε+q.r^2) • x with hudef
  have hεb : q.ε = b/4 := hq.1
  have hr2 : q.r^2 = b/4 := by rw [hq.2.1, div_pow, Real.sq_sqrt hb.le]; ring
  have hun : ‖u‖^2 = (2*q.ε+q.r^2)*‖x‖^2 := by
    have he := q.ε_pos
    rw [hudef, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity)]
  have hu : ‖u‖^2 ≤ 3*b/4 := by
    rw [hun, hεb, hr2]
    have : ‖x‖^2 ≤ 1 := by nlinarith [norm_nonneg x]
    nlinarith
  have hV : ∀ t ∈ Icc (0:ℝ) 1, S.normalized.V (D.χ (radialPoint u y (radialRoot q b hb hq t (‖u‖^2))), t) =
      chartFamilyField D q.ε q.r q.δ q.R₀ q.R₁ (D.χ (radialPoint u y (radialRoot q b hb hq t (‖u‖^2))), t) := by
    intro t ht
    rw [hSV]
    apply patch.agreement
    apply patch.room_contains
    refine ⟨((t, u), y), ⟨⟨ht, ?_⟩, by simpa using hy⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Real.le_sqrt_of_sq_le hu
  have htraj := radial_trajectory D q hb hq hint Hf hH hform S u hu y hy hV 1 ⟨zero_le_one, le_rfl⟩
  rw [GeneralComparisonSuspension.endpointHomeomorph_point]
  have hstart : D.χ (recombine (by decide : 2 ≤ 5) (Real.sqrt (2*q.ε+q.r^2) • x)
      (Real.sqrt (smoothCap q.ε q.r q.δ ((2*q.ε+q.r^2)*‖x‖^2)) • y)) = D.χ (radialPoint u y (cap q (‖u‖^2))) := by
    rw [hun]; rfl
  rw [hstart, htraj, radialRoot_one q hb hq (sq_nonneg _) hu]
  show D.χ (radialPoint u y (‖u‖^2 + b/2)) = _
  rw [hun, show b/2 = 2*q.ε by rw [hεb]; ring]
  rfl
end Endpoint

section Assembly
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract HCAllStrataCriticalValueContract
open ActualJointGlobalRegularFamily NativeJointSuspension ActualTubeCorrection RelativeMarkedTrace
open ActualThreeStratumJointPatch
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The ACTUAL chart formula: on the formula ball of the interior chart, the actual normalized family is the
literal full-cutoff model family, at every time. -/
theorem normalizedFamily_chart_formula {F : JointFamily U g f₀ f₁ u v N} {c ρ : ℝ} (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (y : MorseModel 5) (hy : morseNorm 5 y < (A.qI p).R₁) (s : ℝ) :
    normalizedFamily A ((A.DI p).χ y, s) =
      modelSublevelFamily (F.interior.hk p.val) (g p.val.val) (A.qI p).ε (A.qI p).r (A.qI p).δ (A.qI p).R₀
        (A.qI p).R₁ s y := by
  have hx : (A.DI p).χ y ∈ range (oldMap F c (.inl p)) :=
    kernel_subset_oldMap A (.inl p) ⟨y, hy.le, rfl⟩
  have hsel := (jointFunction_eventually_selected_on_oldMap A (.inl p) _ hx).self_of_nhds s
  have hR2 : morseNorm 5 y < (A.qI p).R₂ := lt_trans hy (A.qI p).R₁_R₂
  have hcore := ActualInteriorModelOnCore.original_correction_on_core (D := A.DI p) (q := A.qI p) s hR2
  have hnf : g ((A.DI p).χ y) = morseNormalForm (F.interior.hk p.val) (g p.val.val) y :=
    (A.DI p).normalForm_on y (le_of_lt (lt_of_lt_of_le hR2 (A.qI p).R₂_le))
  have hε : (A.qI p).ε = A.b/4 := (A.ratiosI p).1
  have hcp : g p.val.val = c := p.property
  show jointFunction A ((A.DI p).χ y, s) - c + A.b/4*(1 - 2*s) = _
  rw [hsel]
  change g _ + ActualInteriorMorseCorrection.interiorCorrection (D := A.DI p) (q := A.qI p) ((A.DI p).χ y, s) - c +
    A.b/4*(1 - 2*s) = _
  rw [hcore, hnf, hε]
  linarith [hcp]

/-- **L2/L3 PROVED: the actual radial suspension.** -/
theorem radialSuspensionTarget_holds :
    radialSuspensionTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) := by
  intro F hends c hc η hη hg hsub hbottom htop p hk2
  obtain ⟨ρ, hρ, hρη, A, hH, hone, hK, ⟨V₀⟩⟩ :=
    ActualUnconditionalSpatialFamilyField.exists_actual_spatial_family_field F hends c hc η hη hg hsub hbottom htop
  let _ : SigmaCompactSpace (CappedCylinder (U : Set P)) :=
    ActualGlobalSpatialFamilyField.sigmaCompactSpace_of_compact_sublevels hsub
  have hint : ∀ x ∈ (A.DI p).χ.target, nativeModel.IsInteriorPoint x := by
    intro x hx; rw [(A.sameI p).1] at hx; exact F.interior.interior p.val x hx
  let O : Set (CappedCylinder (U : Set P) × ℝ) := {z | c - A.b < g z.1}
  have hO : IsOpen O := isOpen_lt continuous_const (hg.continuous.comp continuous_fst)
  have hKO : {z : CappedCylinder (U:Set P) × ℝ | |normalizedFamily A z| ≤ 2*(A.b/200) ∧ z.2 ∈ Icc (0:ℝ) 1} ⊆ O :=
    fun z hz => ActualJointDeepTransport.normalized_strip_above_deep A z hz
  obtain ⟨S, hSO, hend⟩ := radial_suspension_endpoint hk2 (A.DI p) (A.qI p) A.positive (A.ratiosI p) hint
    (normalizedFamily A) hH (normalizedFamily_chart_formula A p) (div_pos A.positive (by norm_num)) hK V₀ O hO hKO
  have hactive (x : CappedCylinder (U : Set P)) (hx : g x ≤ c - A.b) : x ∉ S.active := by
    rw [S.active_eq]
    rintro ⟨z, hz, hzx⟩
    have h := hSO hz
    change c - A.b < g z.1 at h
    rw [hzx] at h
    exact (not_lt_of_ge hx) h
  refine ⟨ρ, hρ, hρη, A, hH, hone, S, hactive, fun x hx => ⟨S.dynamics.spatial_stationary_outside x
    (hactive x hx) 0 1, S.dynamics.spatial_stationary_outside x (hactive x hx) 1 (-1)⟩, ?_⟩
  intro q hq
  exact hend q.1 q.1.2 q.2 hq
end Assembly

end Poincare4D.ActualFreeFaceLevelIsotopy

#print axioms Poincare4D.ActualFreeFaceLevelIsotopy.radial_trajectory
#print axioms Poincare4D.ActualFreeFaceLevelIsotopy.radial_suspension_endpoint
#print axioms Poincare4D.ActualFreeFaceLevelIsotopy.radialSuspensionTarget_holds
