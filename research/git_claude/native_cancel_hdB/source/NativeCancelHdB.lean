import NativeCancelHdBTarget

/-!
# CL-NATIVE-CANCEL-HDB: actual pChartZ radial homogeneity and the oriented p-ball hdB

Root dispatch `8981d63d5`, with the exact specification at Codex `c82d1c966`. This is the native port of reference
- `stable435/.../Cancellation/Setup/CancelTransverse.lean:1138-1276` (the `p`-ball, orthogonality, and homogeneity
  on positive contracting rays);
- `CancelField.lean:2103-2133` (`w_eq_sheet_ζ`) and `2470-2592` (`exists_dB_neg_level`, `flowedSheet_ζ`,
  `exists_dB_neg`).

It works on the actual native `D`/`F`/charts and my actual `Z` (`dabc46d6`) and level transition (`df7899d2`). It
does NOT use the reference `IndexZeroCancellingPair` or `D.flow`. No homogeneity, derivative, defect or hdB
certificate is an input.

* **Stage 1, `pChartZ_orth` and `pChartZ_smul`.**
  - Orthogonality `∑ yᵢ Zᵢ = 0` comes from the constant `p`-level along the actual deformation.
  - Homogeneity `pChartZ (t • y) = t • pChartZ y` for `0 < t ≤ 1`, with both actual tube endpoints. It comes from
    differentiating the actual equality `χ⁻¹ (G r xt) = t • χ⁻¹ (G r x)`. That equality is obtained from the actual
    index-zero flow ray (`native_flow_ray_of_index_zero`), the actual projection invariance (`F.π_flow`), and
    fixed-level radial uniqueness.
* **Stage 2, the level sign.**
  - My `LevelTransition.native_level_transition` gives `pChartZ (Y v) = −DY(v) v` and `0 < ⟪T v, DT(v) v⟫`.
  - A positive axial coordinate near `y₀`, the explicit dot decomposition and orthogonality give a positive axial
    component of `Z`. Hence the literal differential is strictly negative.
* **Stage 3, the whole oriented `p`-ball.**
  - With `k_q = 1` and the selected sign, `w x = transitionSheet ν u₀ (ζ x)`, so `H (ζ x) = F.flow (g x − c₁) x`.
  - The two actual `p`-coordinates are compared by the positive ray, in the contracting direction.
  - Stage 1 and the degree-zero scalar identity `dB(e, t•y, t•w) = dB(e, y, w)` finish.

The final checks prove EXACTLY root's `nativePChartZRadialTarget` and `nativeCancelHdBTarget`.

Not done here: δ/τ, the full CancelConsts, GPT's axis-cone, DS186's chart push, the cancellation field, and the
cancellation itself.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.CancelHdB
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets NativeLevelTransitionTargets NativeCancelHdBTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
  {crit : Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-! ## Scalar algebra of the literal axial differential -/

theorem axialDefectDifferential_apply (e y w : Fin 5 → ℝ) :
    axialDefectDifferential e y w =
      (∑ i, y i * e i) / morseNorm 5 y ^ 3 * (∑ i, w i * y i) - (morseNorm 5 y)⁻¹ * ∑ i, w i * e i := by
  simp only [axialDefectDifferential, sub_apply, smul_apply,
    smul_eq_mul, LevelTransition.axialL_apply, LevelTransition.transitionAxial_eq_sum]

/-- The degree-zero identity `dB(e, t•y, t•w) = dB(e, y, w)` (reference `axialDefectDeriv_smul`), as pure scalar
algebra on the literal displayed differential. -/
theorem axialDefectDifferential_smul {e : Fin 5 → ℝ} {t : ℝ} (ht : 0 < t) {y : Fin 5 → ℝ} (hy : y ≠ 0)
    (w : Fin 5 → ℝ) : axialDefectDifferential e (t • y) (t • w) = axialDefectDifferential e y w := by
  rw [axialDefectDifferential_apply, axialDefectDifferential_apply]
  have hρ : 0 < morseNorm 5 y := lt_of_le_of_ne (ModelField.morseNorm_nonneg y)
    fun h => hy ((ModelField.morseNorm_eq_zero_iff y).1 h.symm)
  have h1 : ∑ i, (t • y) i * e i = t * ∑ i, y i * e i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  have h2 : ∑ i, (t • w) i * (t • y) i = t ^ 2 * ∑ i, w i * y i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  have h3 : ∑ i, (t • w) i * e i = t * ∑ i, w i * e i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [h1, h2, h3, IndexZeroFlowRay.morseNorm_smul', abs_of_pos ht]
  field_simp

/-- The explicit dot decomposition along a unit axis (reference `dot_decomp`), in coordinates. -/
theorem sum_decomp {e : Fin 5 → ℝ} (he : ∑ i, e i ^ 2 = 1) (a b : Fin 5 → ℝ) :
    ∑ i, a i * b i = ∑ i, transitionPerp e a i * transitionPerp e b i +
      (∑ i, a i * e i) * (∑ i, b i * e i) := by
  simp only [transitionPerp, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, LevelTransition.transitionAxial_eq_sum]
  set α := ∑ i, a i * e i with hα
  set β := ∑ i, b i * e i with hβ
  have key : ∀ i, (a i - α * e i) * (b i - β * e i) =
      a i * b i - β * (a i * e i) - α * (b i * e i) + α * β * e i ^ 2 := fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← hα, ← hβ, he]
  ring

omit [T2Space P] in
/-- **The level sign, as pure vector algebra** (reference `exists_dB_neg_level`, final step). From orthogonality,
`Z = −DY(v) v`, a positive axial coordinate and the positive transverse inner product, the literal differential
is strictly negative. -/
theorem level_dB_neg_of (e₁ y Z DYvv : Fin 5 → ℝ) (he₁sum : ∑ i, e₁ i ^ 2 = 1) (hy0 : y ≠ 0)
    (horth : ∑ i, y i * Z i = 0) (hZ : Z = -DYvv) (hyax : 0 < ∑ i, y i * e₁ i)
    (hin : 0 < ∑ i, transitionPerp e₁ y i * transitionPerp e₁ DYvv i) :
    axialDefectDifferential e₁ y Z < 0 := by
  have hdec := sum_decomp he₁sum y Z
  have hperpZ : ∀ i, transitionPerp e₁ Z i = -transitionPerp e₁ DYvv i := by
    intro i
    subst hZ
    simp only [transitionPerp, LevelTransition.transitionAxial_eq_sum, Pi.sub_apply, Pi.smul_apply,
      Pi.neg_apply, smul_eq_mul]
    rw [show ∑ j, -DYvv j * e₁ j = -∑ j, DYvv j * e₁ j by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring]
    ring
  have hsumperp : ∑ i, transitionPerp e₁ y i * transitionPerp e₁ Z i =
      -∑ i, transitionPerp e₁ y i * transitionPerp e₁ DYvv i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hperpZ i]; ring
  have haxZ : 0 < ∑ i, Z i * e₁ i := by
    have hprod : (∑ i, y i * e₁ i) * (∑ i, Z i * e₁ i) =
        ∑ i, transitionPerp e₁ y i * transitionPerp e₁ DYvv i := by
      linarith [hdec, hsumperp, horth]
    have hpos : 0 < (∑ i, y i * e₁ i) * (∑ i, Z i * e₁ i) := by rw [hprod]; exact hin
    exact pos_of_mul_pos_right hpos hyax.le
  have hρ : 0 < morseNorm 5 y := lt_of_le_of_ne (ModelField.morseNorm_nonneg y)
    fun h => hy0 ((ModelField.morseNorm_eq_zero_iff y).1 h.symm)
  rw [axialDefectDifferential_apply]
  have horth' : ∑ i, Z i * y i = 0 := by
    rw [← horth]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [horth', mul_zero, zero_sub, neg_lt_zero]
  exact mul_pos (inv_pos.2 hρ) haxZ

variable {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
  {p q : CappedCylinder (U:Set P)} (hp : p ∈ crit) (hq : q ∈ crit)

/-! ## Band transport and the p chart -/

omit [T2Space P] in
theorem band_level_transport (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {lo hi c₂ : ℝ}
    (hreg : g ⁻¹' Ioo lo hi ⊆ F.regularFlowDomain c₂) {x z : CappedCylinder (U:Set P)} {T : ℝ}
    (hx : g x ∈ Ioo lo hi) (hz : g z ∈ Ioo lo hi) (hzT : g z = g x - T) :
    g (F.flow T x) = g x - T := by
  have hxab : g x ∈ Ioo a b := (hreg hx).1
  have hzab : g z ∈ Ioo a b := (hreg hz).1
  have hxT : g x - T ∈ Ioo lo hi := by rw [← hzT]; exact hz
  exact F.f_flow_eq_sub_of_levels hg (x := x) (T := T) ⟨hxab.1.le, hxab.2.le⟩
    (by rw [← hzT]; exact ⟨hzab.1.le, hzab.2.le⟩)
    (by
      intro y hy r' hr' hmem
      have hyI : g y ∈ Ioo lo hi := (Set.ordConnected_Ioo.uIcc_subset hx hxT) hy
      exact TransverseField.band_not_mem_closedSmallBall F hreg hyI r' hr'
        (D.smallBall_subset_closedSmallBall r' hr' hmem))
    _ right_mem_uIcc

omit [T2Space P] in
theorem chart_p_symm_eq {y : Fin 5 → ℝ} (hy : morseNorm 5 y < D.rm p hp) :
    (D.chart p hp).χ.symm ((D.chart p hp).χ y) = y :=
  (D.chart p hp).χ.left_inv ((D.chart p hp).hsrc y (hy.le.trans (D.hrm p hp).2))

omit [T2Space P] in
theorem chart_p_mem_image_ball {y : Fin 5 → ℝ} (hy : morseNorm 5 y < D.rm p hp) :
    (D.chart p hp).χ y ∈ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' :=
  ⟨y, mem_ball_of_morseNorm_lt (hy.trans (D.rm_lt_R' p hp)), rfl⟩

omit [T2Space P] in
theorem chart_p_injective {y z : Fin 5 → ℝ} (hy : morseNorm 5 y < D.rm p hp)
    (hz : morseNorm 5 z < D.rm p hp) (h : (D.chart p hp).χ y = (D.chart p hp).χ z) : y = z := by
  have := congrArg (D.chart p hp).χ.symm h
  rwa [chart_p_symm_eq hp hy, chart_p_symm_eq hp hz] at this

theorem morseNorm_smul_pos {t : ℝ} (ht : 0 < t) (y : Fin 5 → ℝ) : morseNorm 5 (t • y) = t * morseNorm 5 y := by
  rw [IndexZeroFlowRay.morseNorm_smul', abs_of_pos ht]

/-- If the actual flow sends `χ_p y` to the `p`-level of `t • y`, it is exactly `χ_p (t • y)`: the actual
index-zero flow ray plus fixed-level radial uniqueness. -/
theorem flow_eq_chart_smul (hkp : (D.chart p hp).k = 0) {y : Fin 5 → ℝ} (hy : morseNorm 5 y < D.rm p hp)
    (hy0 : y ≠ 0) {s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 < t)
    (hlev : g (F.flow s ((D.chart p hp).χ y)) = g p + t ^ 2 * morseNorm 5 y ^ 2 / 2) :
    F.flow s ((D.chart p hp).χ y) = (D.chart p hp).χ (t • y) := by
  obtain ⟨l, hl0, hl1, hl⟩ := IndexZeroFlowRay.native_flow_ray_of_index_zero F hp hkp hy hs0
  have hρ : 0 < morseNorm 5 y := lt_of_le_of_ne (ModelField.morseNorm_nonneg y)
    fun h => hy0 ((ModelField.morseNorm_eq_zero_iff y).1 h.symm)
  have hf2 : g ((D.chart p hp).χ (l • y)) = g p + l ^ 2 * morseNorm 5 y ^ 2 / 2 := by
    rw [LevelTransition.index_zero_level (hkp := hkp) hp (by
      rw [morseNorm_smul_pos hl0]; nlinarith [(D.hrm p hp).2, ModelField.morseNorm_nonneg y]),
      morseNorm_smul_pos hl0]
    ring
  rw [hl, hf2] at hlev
  have hny2 : 0 < morseNorm 5 y ^ 2 := by positivity
  have hl2' : (l ^ 2 - t ^ 2) * morseNorm 5 y ^ 2 = 0 := by linarith
  have hl2 : l ^ 2 = t ^ 2 := by
    have := (mul_eq_zero.1 hl2').resolve_right hny2.ne'
    linarith
  have hlt : l = t := (sq_eq_sq₀ hl0.le ht0.le).1 hl2
  rw [hl, hlt]

/-! ## Stage 1: actual orthogonality and radial homogeneity of pChartZ -/

omit [T2Space P] in
theorem hasDerivAt_symm_G_p (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {lo hi c₂ ν : ℝ} (hν : 0 < ν)
    {y : Fin 5 → ℝ} (hy : morseNorm 5 y < D.rm p hp)
    (hx : (D.chart p hp).χ y ∈ nativeTransverseTube F hq lo hi c₂) :
    HasDerivAt (fun r => (D.chart p hp).χ.symm (nativeLevelDeformation F hq c₂ ν r ((D.chart p hp).χ y)))
      (pChartZ F hp hq c₂ ν y) 0 :=
  TransverseField.hasDerivAt_G F hq hg hν hx
    (((D.chart p hp).contMDiffAt_symm (chart_p_mem_image_ball hp hy)).mdifferentiableAt (by simp))

omit [T2Space P] in
theorem eventually_G_mem_pBall (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {lo hi c₂ ν : ℝ} (hν : 0 < ν)
    {y : Fin 5 → ℝ} (hy : morseNorm 5 y < D.rm p hp)
    (hx : (D.chart p hp).χ y ∈ nativeTransverseTube F hq lo hi c₂) :
    ∀ᶠ r in 𝓝 (0:ℝ), nativeLevelDeformation F hq c₂ ν r ((D.chart p hp).χ y) ∈
      (D.chart p hp).χ '' {z | morseNorm 5 z < D.rm p hp} :=
  (TransverseField.mdifferentiableAt_G_curve F hq hg hν hx).continuousAt.preimage_mem_nhds
    ((D.isOpen_modelBall p hp).mem_nhds (by
      show nativeLevelDeformation F hq c₂ ν 0 ((D.chart p hp).χ y) ∈
        (D.chart p hp).χ '' {z | morseNorm 5 z < D.rm p hp}
      rw [TransverseField.G_zero F hq hν hx]
      exact ⟨y, hy, rfl⟩))

omit [T2Space P] in
/-- **Actual orthogonality** (port of reference `transverseField_chart_p_orth`). -/
theorem pChartZ_orth (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {lo hi c₂ ν : ℝ} (hν : 0 < ν)
    (hc₂ : c₂ = g q - ν) (hreg : g ⁻¹' Ioo lo hi ⊆ F.regularFlowDomain c₂) (hc₂ab : c₂ ∈ Ioo a b)
    (hc₂lh : c₂ ∈ Ioo lo hi) (hkp : (D.chart p hp).k = 0) {y : Fin 5 → ℝ} (hy : morseNorm 5 y < D.rm p hp)
    (hx : (D.chart p hp).χ y ∈ nativeTransverseTube F hq lo hi c₂) :
    ∑ i, y i * pChartZ F hp hq c₂ ν y i = 0 := by
  have hρ := hasDerivAt_symm_G_p F hp hq hg hν hy hx
  have h1 := (LevelTransitionCone.hasDerivAt_morseNorm_sq_half hρ).const_add (g p)
  have h2 : HasDerivAt (fun r => g p + morseNorm 5 ((D.chart p hp).χ.symm
      (nativeLevelDeformation F hq c₂ ν r ((D.chart p hp).χ y))) ^ 2 / 2) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (g ((D.chart p hp).χ y))).congr_of_eventuallyEq ?_
    filter_upwards [TransverseField.eventually_G F hq hg hν hc₂ hreg hc₂ab hc₂lh hx,
      eventually_G_mem_pBall F hp hq hg hν hy hx] with r hr hr'
    obtain ⟨z, hz, hzG⟩ := hr'
    have hz' : (D.chart p hp).χ.symm (nativeLevelDeformation F hq c₂ ν r ((D.chart p hp).χ y)) = z := by
      rw [← hzG, chart_p_symm_eq hp hz]
    rw [hz', ← LevelTransition.index_zero_level (hkp := hkp) hp (hz.le.trans (D.hrm p hp).2), hzG, hr.2.1]
  have := h1.unique h2
  rw [TransverseField.G_zero F hq hν hx, chart_p_symm_eq hp hy] at this
  exact this

/-- **Actual radial homogeneity on positive contracting rays** (port of reference
`transverseField_chart_p_smul`). -/
theorem pChartZ_smul (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {lo hi c₂ ν : ℝ} (hν : 0 < ν)
    (hc₂ : c₂ = g q - ν) (hreg : g ⁻¹' Ioo lo hi ⊆ F.regularFlowDomain c₂) (hc₂ab : c₂ ∈ Ioo a b)
    (hc₂lh : c₂ ∈ Ioo lo hi) (hkp : (D.chart p hp).k = 0)
    (hlo : g p + (D.chart p hp).r₀ ^ 2 / 2 < lo) {y : Fin 5 → ℝ} (hy : morseNorm 5 y < D.rm p hp)
    (hx : (D.chart p hp).χ y ∈ nativeTransverseTube F hq lo hi c₂) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hxt : (D.chart p hp).χ (t • y) ∈ nativeTransverseTube F hq lo hi c₂) :
    pChartZ F hp hq c₂ ν (t • y) = t • pChartZ F hp hq c₂ ν y := by
  have hR : D.rm p hp ≤ (D.chart p hp).R := (D.hrm p hp).2
  have hny : 0 ≤ morseNorm 5 y := ModelField.morseNorm_nonneg y
  have htyR : morseNorm 5 (t • y) < D.rm p hp := by rw [morseNorm_smul_pos ht0]; nlinarith
  have hfx : g ((D.chart p hp).χ y) = g p + morseNorm 5 y ^ 2 / 2 :=
    LevelTransition.index_zero_level (hkp := hkp) hp (hy.le.trans hR)
  have hfxt : g ((D.chart p hp).χ (t • y)) = g p + t ^ 2 * morseNorm 5 y ^ 2 / 2 := by
    rw [LevelTransition.index_zero_level (hkp := hkp) hp (htyR.le.trans hR), morseNorm_smul_pos ht0]; ring
  have hxI : g ((D.chart p hp).χ y) ∈ Ioo lo hi := hx.1
  have hxtI : g ((D.chart p hp).χ (t • y)) ∈ Ioo lo hi := hxt.1
  have hy0 : y ≠ 0 := by
    intro h0
    have h := hxI.1
    rw [hfx, h0, morseNorm_zero] at h
    nlinarith [sq_nonneg (D.chart p hp).r₀]
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have hs0 : 0 ≤ g ((D.chart p hp).χ y) - g ((D.chart p hp).χ (t • y)) := by
    rw [hfx, hfxt]; nlinarith [mul_nonneg (sq_nonneg (morseNorm 5 y)) (sub_nonneg.2 ht2)]
  set s := g ((D.chart p hp).χ y) - g ((D.chart p hp).χ (t • y)) with hs
  -- the actual flow carries χ y to χ (t • y)
  have hxt_flow : F.flow s ((D.chart p hp).χ y) = (D.chart p hp).χ (t • y) := by
    refine flow_eq_chart_smul F hp hkp hy hy0 hs0 ht0 ?_
    rw [band_level_transport F hg hreg hxI hxtI (by rw [hs]; ring), hs, hfxt]
    ring
  have hc₂Icc : c₂ ∈ Icc a b := ⟨hc₂ab.1.le, hc₂ab.2.le⟩
  have hcU := TransverseField.smallBall_level_ne F hreg hc₂lh
  have hw : nativeTransverseCoordinates F hq c₂ ((D.chart p hp).χ (t • y)) =
      nativeTransverseCoordinates F hq c₂ ((D.chart p hp).χ y) := by
    unfold nativeTransverseCoordinates
    rw [← hxt_flow, F.π_flow hg hc₂Icc hcU (hreg hxI) (by rw [hxt_flow]; exact hreg hxtI)]
  have hG : ∀ r, nativeLevelDeformation F hq c₂ ν r ((D.chart p hp).χ (t • y)) =
      F.flow s (nativeLevelDeformation F hq c₂ ν r ((D.chart p hp).χ y)) := by
    intro r
    unfold nativeLevelDeformation
    rw [hw, F.add]
    congr 1
    rw [hs]; ring
  have hev : (fun r => (D.chart p hp).χ.symm
        (nativeLevelDeformation F hq c₂ ν r ((D.chart p hp).χ (t • y)))) =ᶠ[𝓝 (0 : ℝ)]
      (fun r => t • (D.chart p hp).χ.symm (nativeLevelDeformation F hq c₂ ν r ((D.chart p hp).χ y))) := by
    filter_upwards [TransverseField.eventually_G F hq hg hν hc₂ hreg hc₂ab hc₂lh hx,
      eventually_G_mem_pBall F hp hq hg hν hy hx] with r hr hr'
    obtain ⟨z, hz, hzG⟩ := hr'
    have hz' : (D.chart p hp).χ.symm (nativeLevelDeformation F hq c₂ ν r ((D.chart p hp).χ y)) = z := by
      rw [← hzG, chart_p_symm_eq hp hz]
    have hfz : g ((D.chart p hp).χ z) = g ((D.chart p hp).χ y) := by rw [hzG, hr.2.1]
    have hnz : morseNorm 5 z = morseNorm 5 y := by
      rw [LevelTransition.index_zero_level (hkp := hkp) hp (hz.le.trans hR), hfx] at hfz
      have h1 := ModelField.morseNorm_nonneg z
      nlinarith
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, morseNorm_zero] at hnz
      exact hy0 ((ModelField.morseNorm_eq_zero_iff y).1 hnz.symm)
    have hzI : g ((D.chart p hp).χ z) ∈ Ioo lo hi := by rw [hfz]; exact hxI
    have hflowz : F.flow s ((D.chart p hp).χ z) = (D.chart p hp).χ (t • z) := by
      refine flow_eq_chart_smul F hp hkp hz hz0 hs0 ht0 ?_
      rw [band_level_transport F hg hreg hzI hxtI (by rw [hfz, hs]; ring), hfz, hs, hfxt, hnz]
      ring
    have htz : morseNorm 5 (t • z) < D.rm p hp := by
      rw [morseNorm_smul_pos ht0, hnz]; nlinarith
    show (D.chart p hp).χ.symm (nativeLevelDeformation F hq c₂ ν r ((D.chart p hp).χ (t • y))) =
      t • (D.chart p hp).χ.symm (nativeLevelDeformation F hq c₂ ν r ((D.chart p hp).χ y))
    rw [hG r, hz', ← hzG, hflowz, chart_p_symm_eq hp htz]
  have h1 := hasDerivAt_symm_G_p F hp hq hg hν htyR hxt
  have h2 := (hasDerivAt_symm_G_p F hp hq hg hν hy hx).const_smul t
  have h3 := h2.congr_of_eventuallyEq hev
  exact h1.unique h3

/-! ## Stage 3 geometry: the oriented sheet identification -/

omit [T2Space P] in
/-- With `k_q = 1` and the selected sign, the actual `q`-coordinates of a tube point are a sheet point (reference
`w_eq_sheet_ζ`). -/
theorem w_eq_sheet_ζ (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {lo hi c₂ ν : ℝ} (hν : 0 < ν)
    (hc₂ : c₂ = g q - ν) (hreg : g ⁻¹' Ioo lo hi ⊆ F.regularFlowDomain c₂) (hc₂ab : c₂ ∈ Ioo a b)
    (hkq : (D.chart q hq).k = 1) {u₀ : Fin 5 → ℝ} (hu₀pos : posPart (D.chart q hq).hk u₀ = 0)
    (hu₀sq : morseNorm 5 u₀ ^ 2 = 2 * ν) {σ : ℝ}
    (hσu₀ : 0 < σ * negativeCoordinate (D.chart q hq).hk hkq u₀) {x : CappedCylinder (U:Set P)}
    (hx : x ∈ nativeTransverseTube F hq lo hi c₂)
    (hσx : 0 < σ * negativeCoordinate (D.chart q hq).hk hkq (nativeTransverseCoordinates F hq c₂ x)) :
    nativeTransverseCoordinates F hq c₂ x =
      transitionSheet (D:=D) hq ν u₀ (nativeTransverseZeta F hq c₂ x) := by
  apply LevelTransition.eq_of_parts hq
  · set i₀ : Fin (D.chart q hq).k := ⟨0, by omega⟩ with hi₀
    have hi : ∀ i : Fin (D.chart q hq).k, i = i₀ := fun i => Fin.ext (by
      have := i.isLt
      simp only [hi₀]
      omega)
    have hone : ∀ z : EuclideanSpace ℝ (Fin (D.chart q hq).k), ‖z‖ ^ 2 = z i₀ ^ 2 := by
      intro z
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Fintype.sum_eq_single i₀ fun i hne => absurd (hi i) hne
    have hnw := TransverseField.normSq_negPart_w F hq hg hc₂ hreg hc₂ab hx
    have hns := LevelTransition.normSq_negPart_sheet hq hν hu₀pos hu₀sq (nativeTransverseZeta F hq c₂ x)
    rw [hone] at hnw hns
    set A := negPart (D.chart q hq).hk (nativeTransverseCoordinates F hq c₂ x) i₀ with hA
    set B := negPart (D.chart q hq).hk (transitionSheet (D:=D) hq ν u₀ (nativeTransverseZeta F hq c₂ x)) i₀
      with hB
    have hζ : posPart (D.chart q hq).hk (nativeTransverseCoordinates F hq c₂ x) =
        nativeTransverseZeta F hq c₂ x := rfl
    rw [hζ] at hnw
    have hAB : A ^ 2 = B ^ 2 := by linarith
    have hσA : 0 < σ * A := hσx
    have hcpos : 0 < Real.sqrt (2 * ν + ‖nativeTransverseZeta F hq c₂ x‖ ^ 2) / Real.sqrt (2 * ν) :=
      div_pos (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by positivity))
    have hBeq : B = Real.sqrt (2 * ν + ‖nativeTransverseZeta F hq c₂ x‖ ^ 2) / Real.sqrt (2 * ν) *
        negativeCoordinate (D.chart q hq).hk hkq u₀ := by
      rw [hB, LevelTransition.negPart_sheet, PiLp.smul_apply, smul_eq_mul]
      rfl
    have hσB : 0 < σ * B := by
      rw [hBeq, show σ * (Real.sqrt (2 * ν + ‖nativeTransverseZeta F hq c₂ x‖ ^ 2) / Real.sqrt (2 * ν) *
        negativeCoordinate (D.chart q hq).hk hkq u₀) = Real.sqrt (2 * ν + ‖nativeTransverseZeta F hq c₂ x‖ ^ 2) /
          Real.sqrt (2 * ν) * (σ * negativeCoordinate (D.chart q hq).hk hkq u₀) by ring]
      exact mul_pos hcpos hσu₀
    have hAeqB : A = B := by
      have hprod : (A - B) * (A + B) = 0 := by ring_nf; linarith
      rcases mul_eq_zero.1 hprod with h | h
      · linarith
      · exfalso
        have : σ * A = -(σ * B) := by rw [show A = -B by linarith]; ring
        linarith
    ext i
    rw [hi i]
    exact hAeqB
  · rw [LevelTransition.posPart_sheet]
    rfl

omit [T2Space P] in
/-- The flowed sheet at `ζ x` is the actual flow of `x` to level `c₁` (reference `flowedSheet_ζ`). -/
theorem flowedSheet_ζ (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {lo hi c₁ c₂ ν : ℝ} (hν : 0 < ν)
    (hc₂ : c₂ = g q - ν) (hreg : g ⁻¹' Ioo lo hi ⊆ F.regularFlowDomain c₂) (hc₂ab : c₂ ∈ Ioo a b)
    (hkq : (D.chart q hq).k = 1) {u₀ : Fin 5 → ℝ} (hu₀pos : posPart (D.chart q hq).hk u₀ = 0)
    (hu₀sq : morseNorm 5 u₀ ^ 2 = 2 * ν) {σ : ℝ}
    (hσu₀ : 0 < σ * negativeCoordinate (D.chart q hq).hk hkq u₀) {x : CappedCylinder (U:Set P)}
    (hx : x ∈ nativeTransverseTube F hq lo hi c₂)
    (hσx : 0 < σ * negativeCoordinate (D.chart q hq).hk hkq (nativeTransverseCoordinates F hq c₂ x)) :
    flowedTransitionSheet F hq c₁ c₂ ν u₀ (nativeTransverseZeta F hq c₂ x) = F.flow (g x - c₁) x := by
  unfold flowedTransitionSheet
  rw [← w_eq_sheet_ζ F hq hg hν hc₂ hreg hc₂ab hkq hu₀pos hu₀sq hσu₀ hx hσx,
    (TransverseField.tube_w_spec F hq hx).2]
  unfold RelativeGradientFlow.π
  rw [F.add]
  congr 1
  ring

/-! ## The main oriented p-ball hdB -/

/-- **The actual oriented p-ball hdB** (native port of reference `exists_dB_neg_level` and `exists_dB_neg`). -/
theorem native_cancel_hdB (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hkp : (D.chart p hp).k = 0)
    (hkq : (D.chart q hq).k = 1) {ε ν γ lo hi c₁ c₂ : ℝ} (_hε : 0 < ε) (hν : 0 < ν) (hγ : 0 < γ)
    (h2γ : 2 * γ < 3 * ε) (h3ε : 3 * ε < D.rm p hp ^ 2) (hlo : g p + (D.chart p hp).r₀ ^ 2 / 2 < lo)
    (hc₁ : c₁ = g p + γ) (hc₂ : c₂ = g q - ν) (hord : lo < c₁ ∧ c₁ < c₂ ∧ c₂ < hi)
    (hc₁ab : c₁ ∈ Ioo a b) (hc₂ab : c₂ ∈ Ioo a b) (hreg : g ⁻¹' Ioo lo hi ⊆ F.regularFlowDomain c₂)
    {u₀ y₀ : Fin 5 → ℝ} (hu₀ : morseNorm 5 u₀ < D.rm q hq) (hu₀pos : posPart (D.chart q hq).hk u₀ = 0)
    (hu₀sq : morseNorm 5 u₀ ^ 2 = 2 * ν) (hy₀ : morseNorm 5 y₀ < D.rm p hp)
    (hy₀sq : morseNorm 5 y₀ ^ 2 = 2 * γ)
    (hflow : F.flow (c₂ - c₁) ((D.chart q hq).χ u₀) = (D.chart p hp).χ y₀) {σ : ℝ}
    (hσu₀ : 0 < σ * negativeCoordinate (D.chart q hq).hk hkq u₀) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ y : Fin 5 → ℝ, morseNorm 5 y ^ 2 < 3 * ε →
        (D.chart p hp).χ y ∈ nativeTransverseTube F hq lo hi c₂ →
        0 < σ * negativeCoordinate (D.chart q hq).hk hkq
          (nativeTransverseCoordinates F hq c₂ ((D.chart p hp).χ y)) →
        0 < ‖nativeTransverseZeta F hq c₂ ((D.chart p hp).χ y)‖ →
        ‖nativeTransverseZeta F hq c₂ ((D.chart p hp).χ y)‖ < δ₀ →
        axialDefectDifferential (transitionAxis y₀) y (pChartZ F hp hq c₂ ν y) < 0 := by
  obtain ⟨hY0, he₁, _hT0, r, hr, hYsm, _hTsm, hpt, _hDYinj, _haxial, _hDTinj, δL, hδL, hδLr, hposI⟩ :=
    LevelTransition.native_level_transition hq F hp hg hkp hν hγ hc₁ hc₂ hord hc₁ab hc₂ab hreg hu₀
      hu₀pos hu₀sq hy₀ hy₀sq hflow
  set e₁ : Fin 5 → ℝ := transitionAxis y₀ with he₁def
  have hc₂lh : c₂ ∈ Ioo lo hi := ⟨by linarith [hord.1, hord.2.1], hord.2.2⟩
  have hrm2 : ∀ y : Fin 5 → ℝ, morseNorm 5 y ^ 2 < 3 * ε → morseNorm 5 y < D.rm p hp := fun y hy => by
    have h1 := ModelField.morseNorm_nonneg y
    have h2 := (D.rm_pos p hp).le
    nlinarith
  have he₁sum : ∑ i, e₁ i ^ 2 = 1 := by rw [← LevelTransitionCone.morseNorm_sq_eq_sum, he₁]; norm_num
  have hy₀pos : 0 < morseNorm 5 y₀ := by
    rcases (ModelField.morseNorm_nonneg y₀).eq_or_lt with h | h
    · exfalso; rw [← h] at hy₀sq; nlinarith
    · exact h
  -- a positive axial coordinate near y₀ = Y 0
  have hax0 : 0 < ∑ i, pChartTransition F hp hq c₁ c₂ ν u₀ 0 i * e₁ i := by
    rw [hY0, he₁def, transitionAxis]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hs : ∑ i, y₀ i * ((morseNorm 5 y₀)⁻¹ * y₀ i) = (morseNorm 5 y₀)⁻¹ * ∑ i, y₀ i ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs, ← LevelTransitionCone.morseNorm_sq_eq_sum]
    have : (morseNorm 5 y₀)⁻¹ * morseNorm 5 y₀ ^ 2 = morseNorm 5 y₀ := by field_simp
    rw [this]; exact hy₀pos
  have hYcont0 : ContinuousAt (pChartTransition F hp hq c₁ c₂ ν u₀) 0 :=
    hYsm.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hr)
  have haxc : ContinuousAt (fun v => ∑ i, pChartTransition F hp hq c₁ c₂ ν u₀ v i * e₁ i) 0 := by
    have hfun : (fun v => ∑ i, pChartTransition F hp hq c₁ c₂ ν u₀ v i * e₁ i) =
        fun v => LevelTransition.axialL e₁ (pChartTransition F hp hq c₁ c₂ ν u₀ v) := by
      funext v; rw [LevelTransition.axialL_apply, LevelTransition.transitionAxial_eq_sum]
    rw [hfun]
    exact (LevelTransition.axialL e₁).continuous.continuousAt.comp hYcont0
  obtain ⟨rax, hrax, hballax⟩ := Metric.mem_nhds_iff.1 (haxc.preimage_mem_nhds (isOpen_Ioi.mem_nhds hax0))
  -- Stage 2: the level sign
  have hlevel : ∀ v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k)), v ≠ 0 → ‖v‖ < min δL rax →
      axialDefectDifferential e₁ (pChartTransition F hp hq c₁ c₂ ν u₀ v)
        (pChartZ F hp hq c₂ ν (pChartTransition F hp hq c₁ c₂ ν u₀ v)) < 0 := by
    intro v hv0 hvδ
    have hvL : ‖v‖ < δL := hvδ.trans_le (min_le_left _ _)
    have hvr : ‖v‖ < r := hvL.trans_le hδLr
    have hvax : ‖v‖ < rax := hvδ.trans_le (min_le_right _ _)
    obtain ⟨_hsheet, hHp, hYsq, _hQ, _hζ, hZ⟩ := hpt v hvr
    set y := pChartTransition F hp hq c₁ c₂ ν u₀ v with hydef
    have hyrm : morseNorm 5 y < D.rm p hp := hrm2 y (by rw [hYsq]; exact h2γ)
    have hχY : (D.chart p hp).χ y = flowedTransitionSheet F hq c₁ c₂ ν u₀ v :=
      (D.chart p hp).symm_image_eq (D.modelBall_subset_image_ball p hp hHp)
    have hytube : (D.chart p hp).χ y ∈ nativeTransverseTube F hq lo hi c₂ := by
      rw [hχY]
      exact LevelTransition.H_mem_tube hq F hg hν hc₂ hord hc₁ab hc₂ab hreg hu₀pos hu₀sq _hsheet
    have horth := pChartZ_orth F hp hq hg hν hc₂ hreg hc₂ab hc₂lh hkp hyrm hytube
    have hyax : 0 < ∑ i, y i * e₁ i := hballax (show v ∈ Metric.ball 0 rax by simpa using hvax)
    -- the transverse inner product in coordinates
    have hYd : DifferentiableAt ℝ (pChartTransition F hp hq c₁ c₂ ν u₀) v :=
      (hYsm.contDiffAt (Metric.isOpen_ball.mem_nhds (by simpa using hvr))).differentiableAt (by simp)
    have hTeq : transverseTransition F hp hq c₁ c₂ ν u₀ y₀ =
        (EuclideanSpace.equiv (Fin 5) ℝ).symm ∘ (LevelTransition.perpL e₁) ∘
          pChartTransition F hp hq c₁ c₂ ν u₀ := by
      funext v'
      unfold transverseTransition
      rw [← he₁def, LevelTransition.transitionPerp_eq]
      rfl
    have hDT : fderiv ℝ (transverseTransition F hp hq c₁ c₂ ν u₀ y₀) v v =
        (EuclideanSpace.equiv (Fin 5) ℝ).symm
          (LevelTransition.perpL e₁ (fderiv ℝ (pChartTransition F hp hq c₁ c₂ ν u₀) v v)) := by
      have hd : HasFDerivAt (transverseTransition F hp hq c₁ c₂ ν u₀ y₀)
          ((EuclideanSpace.equiv (Fin 5) ℝ).symm.toContinuousLinearMap.comp
            ((LevelTransition.perpL e₁).comp (fderiv ℝ (pChartTransition F hp hq c₁ c₂ ν u₀) v))) v := by
        rw [hTeq]
        exact (EuclideanSpace.equiv (Fin 5) ℝ).symm.hasFDerivAt.comp v
          ((LevelTransition.perpL e₁).hasFDerivAt.comp v hYd.hasFDerivAt)
      rw [hd.fderiv]
      rfl
    have hin := hposI v hv0 hvL
    have hTv : transverseTransition F hp hq c₁ c₂ ν u₀ y₀ v =
        (EuclideanSpace.equiv (Fin 5) ℝ).symm (transitionPerp e₁ y) := by
      unfold transverseTransition; rw [← he₁def]
    rw [hTv, hDT, LevelTransition.perpL_apply] at hin
    have hin' : 0 < ∑ i, transitionPerp e₁ y i *
        transitionPerp e₁ (fderiv ℝ (pChartTransition F hp hq c₁ c₂ ν u₀) v v) i := by
      have h := LevelTransition.transitionAxial_eq_sum
        (transitionPerp e₁ (fderiv ℝ (pChartTransition F hp hq c₁ c₂ ν u₀) v v)) (transitionPerp e₁ y)
      unfold transitionAxial at h
      rw [← h]; exact hin
    have hy0 : y ≠ 0 := by
      intro h0
      rw [h0, morseNorm_zero] at hYsq
      nlinarith
    exact level_dB_neg_of e₁ y (pChartZ F hp hq c₂ ν y)
      (fderiv ℝ (pChartTransition F hp hq c₁ c₂ ν u₀) v v) he₁sum hy0 horth hZ hyax hin'
  -- Stage 3: the whole oriented p-ball
  refine ⟨min δL rax, lt_min hδL hrax, fun y hy hx hσx hζ0 hζδ => ?_⟩
  set v := nativeTransverseZeta F hq c₂ ((D.chart p hp).χ y) with hvdef
  have hv0 : v ≠ 0 := norm_pos_iff.1 hζ0
  have hvr : ‖v‖ < r := (hζδ.trans_le (min_le_left _ _)).trans_le hδLr
  obtain ⟨hsheet, hHp, hYsq, _hQ, _hζ', _hZ'⟩ := hpt v hvr
  have hB := hlevel v hv0 hζδ
  have hHx : flowedTransitionSheet F hq c₁ c₂ ν u₀ v = F.flow (g ((D.chart p hp).χ y) - c₁) ((D.chart p hp).χ y) :=
    flowedSheet_ζ F hq hg hν hc₂ hreg hc₂ab hkq hu₀pos hu₀sq hσu₀ hx hσx
  set y' := pChartTransition F hp hq c₁ c₂ ν u₀ v with hy'def
  have hy' : (D.chart p hp).χ y' = flowedTransitionSheet F hq c₁ c₂ ν u₀ v :=
    (D.chart p hp).symm_image_eq (D.modelBall_subset_image_ball p hp hHp)
  have hyrm : morseNorm 5 y < D.rm p hp := hrm2 y hy
  have hy'rm : morseNorm 5 y' < D.rm p hp := hrm2 y' (by rw [hYsq]; exact h2γ)
  have hx'T : (D.chart p hp).χ y' ∈ nativeTransverseTube F hq lo hi c₂ := by
    rw [hy']
    exact LevelTransition.H_mem_tube hq F hg hν hc₂ hord hc₁ab hc₂ab hreg hu₀pos hu₀sq hsheet
  have hy0 : y ≠ 0 := by
    intro h0
    have h := (show g ((D.chart p hp).χ y) ∈ Ioo lo hi from hx.1).1
    rw [LevelTransition.index_zero_level (hkp := hkp) hp (hyrm.le.trans (D.hrm p hp).2), h0,
      morseNorm_zero] at h
    nlinarith [sq_nonneg (D.chart p hp).r₀]
  have hy'0 : y' ≠ 0 := by
    intro h0
    rw [h0, morseNorm_zero] at hYsq
    nlinarith
  rcases le_or_gt c₁ (g ((D.chart p hp).χ y)) with hle | hlt
  · obtain ⟨l, hl0, hl1, hl⟩ := IndexZeroFlowRay.native_flow_ray_of_index_zero F hp hkp hyrm
      (t := g ((D.chart p hp).χ y) - c₁) (by linarith)
    have hlyrm : morseNorm 5 (l • y) < D.rm p hp := by
      rw [morseNorm_smul_pos hl0]; nlinarith [ModelField.morseNorm_nonneg y]
    have hly : y' = l • y := chart_p_injective hp hy'rm hlyrm (by rw [hy', hHx, hl])
    have hZ : pChartZ F hp hq c₂ ν (l • y) = l • pChartZ F hp hq c₂ ν y :=
      pChartZ_smul F hp hq hg hν hc₂ hreg hc₂ab hc₂lh hkp hlo hyrm hx hl0 hl1 (by rw [← hly]; exact hx'T)
    rw [← axialDefectDifferential_smul hl0 hy0 (pChartZ F hp hq c₂ ν y), ← hZ, ← hly]
    exact hB
  · obtain ⟨l, hl0, hl1, hl⟩ := IndexZeroFlowRay.native_flow_ray_of_index_zero F hp hkp hy'rm
      (t := c₁ - g ((D.chart p hp).χ y)) (by linarith)
    have hback : F.flow (c₁ - g ((D.chart p hp).χ y)) ((D.chart p hp).χ y') = (D.chart p hp).χ y := by
      rw [hy', hHx, F.add, show g ((D.chart p hp).χ y) - c₁ + (c₁ - g ((D.chart p hp).χ y)) = 0 by ring,
        F.flow_zero]
    have hly'rm : morseNorm 5 (l • y') < D.rm p hp := by
      rw [morseNorm_smul_pos hl0]; nlinarith [ModelField.morseNorm_nonneg y']
    have hly : y = l • y' := chart_p_injective hp hyrm hly'rm (by rw [← hback, hl])
    have hZ : pChartZ F hp hq c₂ ν (l • y') = l • pChartZ F hp hq c₂ ν y' :=
      pChartZ_smul F hp hq hg hν hc₂ hreg hc₂ab hc₂lh hkp hlo hy'rm hx'T hl0 hl1 (by rw [← hly]; exact hx)
    rw [hly, hZ, axialDefectDifferential_smul hl0 hy'0]
    exact hB

/-! ## The exact targets -/

/-- Stage 1 proves EXACTLY root's `NativeCancelHdBTargets.nativePChartZRadialTarget`. -/
theorem nativePChartZRadialTarget_holds :
    NativeCancelHdBTargets.nativePChartZRadialTarget (P := P) (U := U) (g := g) (a := a) (b := b) := by
  unfold NativeCancelHdBTargets.nativePChartZRadialTarget
  intro p q D F hg hp hq hkp _hkq ν lo hi hν hc₂ab hc₂lh hlo hreg y t hy hx ht0 ht1 hxt
  exact pChartZ_smul F hp hq hg hν rfl hreg hc₂ab hc₂lh hkp hlo hy hx ht0 ht1 hxt

/-- The oriented p-ball hdB proves EXACTLY root's `NativeCancelHdBTargets.nativeCancelHdBTarget`. -/
theorem nativeCancelHdBTarget_holds :
    NativeCancelHdBTargets.nativeCancelHdBTarget (P := P) (U := U) (g := g) (a := a) (b := b) := by
  unfold NativeCancelHdBTargets.nativeCancelHdBTarget
  intro p q D F hg hp hq hkp hkq ε ν γ lo hi hε hν hγ h2γ h3ε hlo c₁ c₂ hord hc₁ab hc₂ab hreg u₀ y₀ hu₀
    hu₀pos hu₀sq hy₀ hy₀sq hflow σ _hσ hσu₀
  exact native_cancel_hdB F hp hq hg hkp hkq hε hν hγ h2γ h3ε hlo rfl rfl hord hc₁ab hc₂ab hreg hu₀ hu₀pos
    hu₀sq hy₀ hy₀sq hflow hσu₀

end Poincare4D.NativeRelativeCriticalSwap.CancelHdB
