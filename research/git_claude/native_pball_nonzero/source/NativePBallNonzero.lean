import NativePBallNonzeroTarget
import NativeCancellationBuffers

/-!
# CL-NATIVE-PBALL-NONZERO: the actual local p-chart cancellation formula is nonzero on the whole p-ball

Root dispatch `27acf6192`, spec `3049fb2f6`, root CP1 pointer `f560e2645`. This is the native port of reference
`stable435/.../Cancellation/Setup/CancelField.lean:1603-1787` (`cancellationField_ne_zero_p`). It also ports the
helpers that proof consumes: `axis_of_ζ_eq_zero_p`, `axis_p_mem_orientedChartTube`, `eq_norm_smul_e₁_of_eq_smul`,
`βm_mul_ψm_eq_zero`, `f_q_sub_ε_lt_hi₁` and `transverseField_eq_zero_of_pTransverseField_eq_zero`.

It works on the actual native `D`/`F`/charts, the SAME canonical `C` and the SAME produced constants `k`. No axis
identification, level bound, positive-λ certificate or nonzero conclusion is an input.

**Actual inputs consumed.**
- DS184's frozen producer `CancellationBufferTargets.nativeCancellationBuffers`, on the SAME `D`/`F`/`g`/`ε`. It
  gives the whole regular band `g⁻¹(Icc (c₁−η) (c₂+η)) ⊆ F.regularFlowDomain c₂`, closed-small-ball avoidance on that
  band, and the canonical scale inequalities. `C`'s equations tie them to `C.data`.
- My actual lemmas:
  - `CancelHdB`: `w_eq_sheet_ζ`, `pChartZ_orth`, `band_level_transport`, `flow_eq_chart_smul`;
  - `LevelTransition`: `sheet_zero`, `index_zero_level`;
  - `TransverseField`: `Z_eq_zero_iff`, `tube_w_spec`.
- `k.hdB` (through `C.e₁_eq`), and root's actual axis inclusion `C.data.axis_mem_orientedConeDomain`.
- The frozen reference model `NativeCancelModel`: `ψp_add_plateau`, `βp_smul_self`, `axis_ineq_p`,
  `pPerturbationField_add_model_ne_zero`, `axialDefectDeriv_self`, `axialDefectDeriv_e₁_neg`, and the cut/plateau
  support facts.

**CP1, the actual axis identification.**
- On the oriented tube, `ζ = 0` gives `w x = sheet ν u₀ 0 = u₀`, so `π c₂ x = χ_q u₀`.
- With the SAME `C.data.entry`, the orbit of `x` passes through `χ_p y₀`. The actual index-zero flow ray, together with
  fixed-level radial uniqueness, forces `y = ‖y‖ • axis`.
- The level bound `g x ≤ g q − ε` uses the two actual `q`-arms at level `g q − ε`. Both flow back onto the level-`c₂`
  arm sphere, and they do so injectively, so one of them reaches `χ_q u₀`. Above level `g q − ε`, backward confinement
  would then place `x` in the `q`-chart ball, which contradicts chart disjointness.

**CP2, the oriented tube with `ζ ≠ 0`.**
- `Z ≠ 0`, so `pChartZ y ≠ 0`: the chart derivative is invertible.
- On the axis (`perpSq = 0`), a positive axial coordinate is impossible by the general actual axis lemma: there
  `π = χ_q u₀`, so `ζ = 0`. A negative axial coordinate is impossible by the `Z` and axis components of the equation.
- Off the axis, `k.hdB` (with `‖ζ‖ < δ'` from `βm' ≠ 0`) and `axialDefectDeriv_e₁_neg` force every coefficient to
  vanish.
- `λ > 0` is derived from `ν − η > 0`.

**CP3, outside the oriented tube.**
- `ψp = 1` and `ψp = 0` are the reference model cases.
- In between, the vector equation puts `y` on the positive axis, inside the annulus `[ρA, ρB]`. Root's actual axis
  inclusion then puts `χ_p y` in the oriented tube.

The final check proves EXACTLY root's `NativePBallNonzeroTargets.nativePBallNonzeroTarget`, with its explicit
Hausdorff binder.

Not done here: the ambient total field `S` and its pullback identity, the `q`-ball (DS187), compact support, and the
cancellation itself. Not claimed: Whitney/DET, a product, Poincaré.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.PBallNonzero
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets NativeLevelTransitionTargets NativeCancelHdBTargets
open NativeFullCancelConstsTargets CancelBufferCone CancelAxisTube NativePBallNonzeroTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
  {crit : Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-! ## Scalar and vector algebra of the literal formula -/

theorem pb_dot_eq_sum (y z : Fin 5 → ℝ) : CancelModel.dot y z = ∑ i, y i * z i :=
  LevelTransition.transitionAxial_eq_sum z y

/-- The reference model's `axialDefectDeriv` is the literal native `axialDefectDifferential`. -/
theorem pb_defect_eq (e y w : Fin 5 → ℝ) :
    CancelModel.axialDefectDeriv e y w = axialDefectDifferential e y w := by
  rw [CancelModel.axialDefectDeriv_apply, CancelHdB.axialDefectDifferential_apply, CancelModel.axial,
    pb_dot_eq_sum, pb_dot_eq_sum, pb_dot_eq_sum]
  have h1 : ∑ i, y i * w i = ∑ i, w i * y i := Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h2 : ∑ i, e i * w i = ∑ i, w i * e i := Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h1, h2]

theorem pb_axis_vec (θ ρ m s : ℝ) {y e : Fin 5 → ℝ} (hy : y = ρ • e) :
    -(θ • y) + (m * (1 - s)) • e + (2 * s) • -(-(θ • y)) =
      (θ * ρ * (2 * s - 1) + m * (1 - s)) • e := by
  subst hy
  rw [neg_neg, smul_smul, smul_smul, ← neg_smul, ← add_smul, ← add_smul]
  congr 1
  ring

/-- The `ζ = 0` branch of the literal formula, once the actual axis, level and support facts are known
(reference `CancelField.lean:1638-1665`). -/
theorem pb_zeta_zero_formula_ne {θ m lam bp pp bm s b' s' : ℝ} {y e Zv : Fin 5 → ℝ} (he0 : e ≠ 0)
    (hy : y = morseNorm 5 y • e) (hθa : 0 < θ * morseNorm 5 y) (hθm : θ * morseNorm 5 y < m)
    (hbp : bp = 1) (hbm : bm = 1) (hpp : pp = 1 - s) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hZ : Zv = 0) :
    -(θ • y) + (m * (bp * pp)) • e + ((2 * (bm * s)) • -(-(θ • y)) + (2 * (lam * (b' * s'))) • Zv) ≠ 0 := by
  rw [hZ, smul_zero, add_zero, hbm, hbp, one_mul, one_mul, hpp, pb_axis_vec θ (morseNorm 5 y) m s hy]
  exact smul_ne_zero (CancelModel.axis_ineq_p hθa hθm hs0 hs1).ne' he0

/-- Outside the tube, a zero of `model + pPerturbation` lies on the positive axis (reference
`eq_norm_smul_e₁_of_eq_smul`). -/
theorem pb_outside_axis {θ m A : ℝ} {y e : Fin 5 → ℝ} (he : morseNorm 5 e = 1) (hθ : 0 < θ)
    (hmA : 0 ≤ m * A) (h0 : -(θ • y) + (m * A) • e = 0) : y = morseNorm 5 y • e := by
  have h1 : θ • y = (m * A) • e := by rw [neg_add_eq_zero] at h0; exact h0
  have hy : y = (θ⁻¹ * (m * A)) • e := by
    rw [mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hθ.ne', one_smul]
  have hb : 0 ≤ θ⁻¹ * (m * A) := mul_nonneg (inv_pos.2 hθ).le hmA
  have hn : morseNorm 5 y = θ⁻¹ * (m * A) := by
    rw [hy, IndexZeroFlowRay.morseNorm_smul', he, mul_one, abs_of_nonneg hb]
  rw [hn]
  exact hy

/-- The oriented-tube branch with `ζ ≠ 0` (reference `CancelField.lean:1666-1757`). Its two geometric inputs are
`hdB`, the actual defect sign, and `haxis`: no positive-axis point of the tube has `ζ ≠ 0`. -/
theorem pb_tube_formula_ne {θ m lam A Bc Cm : ℝ} {y e Zv : Fin 5 → ℝ} (he : morseNorm 5 e = 1)
    (hy0 : y ≠ 0) (hθ : 0 < θ) (hm : 0 < m) (hlam : 0 < lam) (hA : 0 ≤ A) (hBc : 0 ≤ Bc)
    (hBC : Bc = 0 → Cm = 0) (hZ : Zv ≠ 0) (horth : CancelModel.dot y Zv = 0)
    (hdB : Bc ≠ 0 → CancelModel.axialDefectDeriv e y Zv < 0)
    (haxis : ∀ s : ℝ, 0 < s → y = s • e → False) :
    -(θ • y) + (m * A) • e + ((2 * Cm) • -(-(θ • y)) + (2 * (lam * Bc)) • Zv) ≠ 0 := by
  intro h0
  by_cases hperp : CancelModel.perpSq e y = 0
  · have hyax : y = CancelModel.axial e y • e := CancelModel.eq_smul_of_perpSq_eq_zero he hperp
    have ha0 : CancelModel.axial e y ≠ 0 := by
      intro h
      apply hy0
      rw [hyax, h, zero_smul]
    rcases lt_or_gt_of_ne ha0 with haneg | hapos
    · -- a negative axial coordinate: the `Zv` and `e` components of the equation contradict
      have hZe : CancelModel.dot e Zv = 0 := by
        have h1 : CancelModel.dot y Zv = CancelModel.axial e y * CancelModel.dot e Zv := by
          calc CancelModel.dot y Zv = CancelModel.dot (CancelModel.axial e y • e) Zv := by rw [← hyax]
            _ = CancelModel.axial e y * CancelModel.dot e Zv := CancelModel.dot_smul_left _ _ _
        rw [horth] at h1
        exact (mul_eq_zero.1 h1.symm).resolve_left ha0
      have hd1 := congrArg (CancelModel.dotL Zv) h0
      simp only [map_add, map_neg, map_smul, map_zero, smul_eq_mul, CancelModel.dotL_apply, neg_neg] at hd1
      rw [CancelModel.dot_comm Zv y, horth, CancelModel.dot_comm Zv e, hZe, CancelModel.dot_self] at hd1
      have hZn : 0 < morseNorm 5 Zv := CancelModel.morseNorm_pos hZ
      have hBc0 : Bc = 0 := by
        have h2 : lam * Bc * morseNorm 5 Zv ^ 2 = 0 := by linear_combination hd1 / 2
        rcases mul_eq_zero.1 h2 with h | h
        · exact (mul_eq_zero.1 h).resolve_left hlam.ne'
        · exact absurd h (pow_pos hZn 2).ne'
      have hd2 := congrArg (CancelModel.dotL e) h0
      simp only [map_add, map_neg, map_smul, map_zero, smul_eq_mul, CancelModel.dotL_apply, neg_neg] at hd2
      have hey : CancelModel.dot e y = CancelModel.axial e y := CancelModel.dot_comm e y
      rw [hey, hBc0, hBC hBc0, hZe, CancelModel.dot_self, he] at hd2
      simp only [one_pow, mul_one, mul_zero, zero_mul, add_zero] at hd2
      nlinarith [mul_pos hθ (neg_pos.2 haneg), mul_nonneg hm.le hA]
    · exact haxis _ hapos hyax
  · have hperp' : 0 < CancelModel.perpSq e y :=
      lt_of_le_of_ne (CancelModel.perpSq_nonneg he y) (Ne.symm hperp)
    have hLe := CancelModel.axialDefectDeriv_e₁_neg he hy0 hperp'
    have hLy := CancelModel.axialDefectDeriv_self e hy0
    have hL := congrArg (CancelModel.axialDefectDeriv e y) h0
    simp only [map_add, map_neg, map_smul, map_zero, smul_eq_mul, neg_neg, hLy, mul_zero, neg_zero,
      zero_add] at hL
    have hA_ : m * A * CancelModel.axialDefectDeriv e y e ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hm.le hA) hLe.le
    have hB_ : 2 * (lam * Bc) * CancelModel.axialDefectDeriv e y Zv ≤ 0 := by
      by_cases hne : Bc = 0
      · rw [hne]; simp
      · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hdB hne).le
    have hAz : A = 0 := by
      by_contra hne
      have : m * A * CancelModel.axialDefectDeriv e y e < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hm (lt_of_le_of_ne hA (Ne.symm hne))) hLe
      linarith
    have hBz : Bc = 0 := by
      by_contra hne
      have hBpos : 0 < Bc := lt_of_le_of_ne hBc (Ne.symm hne)
      have : 2 * (lam * Bc) * CancelModel.axialDefectDeriv e y Zv < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (hdB hne)
      linarith
    rw [hAz, hBz, hBC hBz] at h0
    simp only [mul_zero, zero_smul, add_zero] at h0
    exact hy0 ((smul_eq_zero.1 (neg_eq_zero.1 h0)).resolve_left hθ.ne')

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Native copy of reference `MorseNormalChart.mfderiv_chart_symm_apply` (`Rearrangement/Transversality.lean:69`). -/
theorem pb_chart_mfderiv_symm_apply {p : CappedCylinder (U:Set P)} (d : MorseNormalChart fiveModel g p)
    {y : Fin 5 → ℝ} (hy : y ∈ Metric.ball (0 : Fin 5 → ℝ) d.R') (v : TangentSpace fiveModel (d.χ y)) :
    mfderiv 𝓘(ℝ, Fin 5 → ℝ) fiveModel d.χ y (mfderiv fiveModel 𝓘(ℝ, Fin 5 → ℝ) d.χ.symm (d.χ y) v) = v := by
  have hcomp := mfderiv_comp (I' := 𝓘(ℝ, Fin 5 → ℝ)) (d.χ y)
    (d.mdifferentiableAt_chart (d.symm_mem_ball (mem_image_of_mem _ hy)))
    (d.mdifferentiableAt_symm (mem_image_of_mem _ hy))
  have hev : (d.χ ∘ d.χ.symm) =ᶠ[𝓝 (d.χ y)] id :=
    eventuallyEq_of_mem (d.isOpen_image_ball.mem_nhds (mem_image_of_mem _ hy))
      fun x hx => d.symm_image_eq hx
  have h1 := hev.mfderiv_eq (I := fiveModel) (I' := fiveModel)
  rw [mfderiv_id] at h1
  have h2 := DFunLike.congr_fun (hcomp.symm.trans h1) v
  rw [d.χ.left_inv (d.hball hy)] at h2
  exact h2

variable {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
  {p q : CappedCylinder (U:Set P)} (hp : p ∈ crit) (hq : q ∈ crit)

/-- `pChartZ y = 0` forces the actual transverse field to vanish (reference
`transverseField_eq_zero_of_pTransverseField_eq_zero`). -/
theorem pb_chartZ_ne_zero {c₂ ν : ℝ} {y : Fin 5 → ℝ} (hy : morseNorm 5 y < D.rm p hp)
    (hZ : nativeTransverseField F hq c₂ ν ((D.chart p hp).χ y) ≠ 0) :
    pChartZ F hp hq c₂ ν y ≠ 0 := by
  intro h
  apply hZ
  have h1 := pb_chart_mfderiv_symm_apply (D.chart p hp)
    (mem_ball_of_morseNorm_lt (hy.trans (D.rm_lt_R' p hp)))
    (nativeTransverseField F hq c₂ ν ((D.chart p hp).χ y))
  unfold pChartZ at h
  rw [h] at h1
  rw [← h1]
  exact map_zero _

/-! ## CP1: the actual axis identification -/

/-- The actual `ζ` of a point whose actual projection is the selected arm point vanishes. -/
theorem pb_zeta_zero_of_pi (B : AxisData D F hp hq) {x : CappedCylinder (U:Set P)}
    (hπ : F.π (g q - B.ν) x = (D.chart q hq).χ B.u₀) :
    nativeTransverseZeta F hq (g q - B.ν) x = 0 := by
  unfold nativeTransverseZeta nativeTransverseCoordinates
  rw [hπ, (D.chart q hq).χ.left_inv ((D.chart q hq).hsrc B.u₀ (B.u_mem.le.trans (D.hrm q hq).2)), B.u_pure]

/-- **CP1, start.** On the actual oriented tube, `ζ = 0` forces the actual projection to be the selected arm point:
`w x = sheet ν u₀ 0 = u₀`, by my actual `w_eq_sheet_ζ` and `sheet_zero`. -/
theorem pb_pi_of_zeta_zero (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (B : AxisData D F hp hq) {σ : ℝ}
    (hσ : 0 < σ * B.qUq B.u₀) (hreg : g ⁻¹' Ioo B.lo B.hi ⊆ F.regularFlowDomain (g q - B.ν))
    (hc₂ab : g q - B.ν ∈ Ioo a b) {x : CappedCylinder (U:Set P)} (hx : x ∈ B.orientedTube σ)
    (hζ : nativeTransverseZeta F hq (g q - B.ν) x = 0) :
    F.π (g q - B.ν) x = (D.chart q hq).χ B.u₀ := by
  have hw := CancelHdB.w_eq_sheet_ζ F hq hg B.hν rfl hreg hc₂ab B.hkq B.u_pure B.u_sq hσ hx.1 hx.2
  rw [hζ, LevelTransition.sheet_zero hq B.hν B.u_pure] at hw
  rw [← (TransverseField.tube_w_spec F hq hx.1).2, hw]

/-- **CP1, axis.** A `p`-point whose actual projection is the selected arm point lies on the actual axis. Its orbit is
the SAME orbit as `B.entry`. The actual index-zero flow ray, with fixed-level radial uniqueness
(`flow_eq_chart_smul`), compares it with the actual base point `y₀`. -/
theorem pb_axis_of_pi [T2Space P] (B : AxisData D F hp hq) {y : Fin 5 → ℝ}
    (hy : morseNorm 5 y < D.rm p hp) (hy0 : y ≠ 0)
    (hπ : F.π (g q - B.ν) ((D.chart p hp).χ y) = (D.chart q hq).χ B.u₀) :
    y = morseNorm 5 y • B.axis := by
  have hkp := B.hkp
  have hρ : 0 < morseNorm 5 y := CancelModel.morseNorm_pos hy0
  have hρ₀ : 0 < morseNorm 5 B.y₀ := B.y_norm_pos
  have hy₀0 : B.y₀ ≠ 0 := fun h => by
    have := (ModelField.morseNorm_eq_zero_iff B.y₀).2 h
    linarith
  have hfx : g ((D.chart p hp).χ y) = g p + morseNorm 5 y ^ 2 / 2 :=
    LevelTransition.index_zero_level (hkp := hkp) hp (hy.le.trans (D.hrm p hp).2)
  have hfy₀ : g ((D.chart p hp).χ B.y₀) = g p + B.γ := by
    rw [LevelTransition.index_zero_level (hkp := hkp) hp (B.y_mem.le.trans (D.hrm p hp).2), B.y_sq]
    ring
  -- the actual orbit identity through the base point, from `hπ` and the SAME `B.entry`
  have horb : F.flow (g ((D.chart p hp).χ y) - (g p + B.γ)) ((D.chart p hp).χ y) =
      (D.chart p hp).χ B.y₀ := by
    rw [← B.entry, ← hπ]
    unfold RelativeGradientFlow.π
    rw [F.add]
    congr 1
    ring
  have hax : ∀ t : ℝ, t • B.y₀ = (t * morseNorm 5 B.y₀) • B.axis := by
    intro t
    show t • B.y₀ = (t * morseNorm 5 B.y₀) • ((morseNorm 5 B.y₀)⁻¹ • B.y₀)
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hρ₀.ne', mul_one]
  rcases le_or_gt (g p + B.γ) (g ((D.chart p hp).χ y)) with hle | hlt
  · -- the base point lies downstream of `χ_p y` on the actual orbit
    have ht0 : 0 < morseNorm 5 B.y₀ / morseNorm 5 y := div_pos hρ₀ hρ
    have hflow := CancelHdB.flow_eq_chart_smul F hp hkp hy hy0
      (show 0 ≤ g ((D.chart p hp).χ y) - (g p + B.γ) by linarith) ht0 (by
        rw [horb, hfy₀, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hρ.ne'), B.y_sq]
        ring)
    rw [horb] at hflow
    have hty : morseNorm 5 ((morseNorm 5 B.y₀ / morseNorm 5 y) • y) < D.rm p hp := by
      rw [CancelHdB.morseNorm_smul_pos ht0, div_mul_cancel₀ _ hρ.ne']
      exact B.y_mem
    have h1 := CancelHdB.chart_p_injective hp B.y_mem hty hflow
    calc y = ((morseNorm 5 B.y₀ / morseNorm 5 y)⁻¹ * (morseNorm 5 B.y₀ / morseNorm 5 y)) • y := by
          rw [inv_mul_cancel₀ ht0.ne', one_smul]
      _ = (morseNorm 5 B.y₀ / morseNorm 5 y)⁻¹ • B.y₀ := by rw [← smul_smul, ← h1]
      _ = ((morseNorm 5 B.y₀ / morseNorm 5 y)⁻¹ * morseNorm 5 B.y₀) • B.axis := hax _
      _ = morseNorm 5 y • B.axis := by rw [inv_div, div_mul_cancel₀ _ hρ₀.ne']
  · -- `χ_p y` lies downstream of the base point on the actual orbit
    have hx : (D.chart p hp).χ y =
        F.flow (-(g ((D.chart p hp).χ y) - (g p + B.γ))) ((D.chart p hp).χ B.y₀) := by
      rw [← horb, F.flow_neg_flow]
    have ht0 : 0 < morseNorm 5 y / morseNorm 5 B.y₀ := div_pos hρ hρ₀
    have hflow := CancelHdB.flow_eq_chart_smul F hp hkp B.y_mem hy₀0
      (show 0 ≤ -(g ((D.chart p hp).χ y) - (g p + B.γ)) by linarith) ht0 (by
        rw [← hx, hfx, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hρ₀.ne')])
    rw [← hx] at hflow
    have hty : morseNorm 5 ((morseNorm 5 y / morseNorm 5 B.y₀) • B.y₀) < D.rm p hp := by
      rw [CancelHdB.morseNorm_smul_pos ht0, div_mul_cancel₀ _ hρ₀.ne']
      exact hy
    have h1 := CancelHdB.chart_p_injective hp hy hty hflow
    calc y = (morseNorm 5 y / morseNorm 5 B.y₀) • B.y₀ := h1
      _ = (morseNorm 5 y / morseNorm 5 B.y₀ * morseNorm 5 B.y₀) • B.axis := hax _
      _ = morseNorm 5 y • B.axis := by rw [div_mul_cancel₀ _ hρ₀.ne']

/-- **CP1, level** (reference `axis_of_ζ_eq_zero_p`, second half). A `p`-point whose actual projection is the selected
arm point lies at level `≤ g q − ε`.
- The two actual `q`-arms at level `g q − ε` flow back onto the level-`(g q − ν)` arm sphere, injectively, so one of
  them reaches `χ_q u₀`.
- Above level `g q − ε`, the point would then lie in the `q`-chart ball by backward confinement. This contradicts chart
  disjointness. -/
theorem pb_level_le_of_pi [T2Space P] (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hkq : (D.chart q hq).k = 1) (hpq : p ≠ q) {ε ν : ℝ} (hν : 0 < ν) (hνε : ν < ε)
    (hεrm : 2 * ε < D.rm q hq ^ 2) (hab : Icc (g q - ε) (g q - ν) ⊆ Icc a b)
    (havoid : ∀ z, g z ∈ Icc (g q - ε) (g q - ν) → ∀ r hr, z ∉ D.closedSmallBall r hr)
    {u₀ : Fin 5 → ℝ} (hu₀pos : posPart (D.chart q hq).hk u₀ = 0)
    (hu₀sq : morseNorm 5 u₀ ^ 2 = 2 * ν) {y : Fin 5 → ℝ} (hy : morseNorm 5 y < D.rm p hp)
    (hπ : F.π (g q - ν) ((D.chart p hp).χ y) = (D.chart q hq).χ u₀) :
    g ((D.chart p hp).χ y) ≤ g q - ε := by
  have hε : 0 < ε := hν.trans hνε
  have hrm0 := D.rm_pos q hq
  have hR : 2 * ε ≤ (D.chart q hq).R ^ 2 := by
    have h1 := (D.hrm q hq).2
    have h2 := mul_le_mul h1 h1 hrm0.le (hrm0.le.trans h1)
    nlinarith
  have hA : ∀ i : Fin 2, NativeBridgeArmGeometry.armPt (D.chart q hq) hkq ε i ∈
      (D.chart q hq).leftModelSphere ε :=
    fun i => NativeBridgeArmGeometry.armPt_mem_leftModelSphere (D.chart q hq) hkq hε.le i
  have hArm : ∀ i : Fin 2,
      morseNorm 5 (NativeBridgeArmGeometry.armPt (D.chart q hq) hkq ε i) < D.rm q hq := by
    intro i
    have h1 := (D.chart q hq).morseNorm_sq_of_mem_leftModelSphere (hA i)
    exact (pow_lt_pow_iff_left₀ (ModelField.morseNorm_nonneg _) hrm0.le two_ne_zero).1 (by linarith)
  -- (1) each actual arm flows back by `ν − ε` onto the level-`(g q − ν)` arm sphere
  have hback : ∀ i : Fin 2, ∃ z, z ∈ (D.chart q hq).leftModelSphere ν ∧
      F.flow (ν - ε) ((D.chart q hq).χ (NativeBridgeArmGeometry.armPt (D.chart q hq) hkq ε i)) =
        (D.chart q hq).χ z := by
    intro i
    have hgA : g ((D.chart q hq).χ (NativeBridgeArmGeometry.armPt (D.chart q hq) hkq ε i)) = g q - ε :=
      (D.chart q hq).f_chart_of_mem_leftModelSphere hR (hA i)
    obtain ⟨z, ⟨hzA, hzpos⟩, hz⟩ := F.flow_mem_of_posPart_eq_zero hq (hArm i) (hA i).1
      (show ν - ε ≤ 0 by linarith)
    have hlev := F.f_flow_eq_sub_of_levels hg
      (x := (D.chart q hq).χ (NativeBridgeArmGeometry.armPt (D.chart q hq) hkq ε i)) (T := ν - ε)
      (by rw [hgA]; exact hab ⟨le_rfl, by linarith⟩)
      (by rw [hgA]; exact hab ⟨by linarith, by linarith⟩)
      (by
        intro w hw r hr hm
        rw [hgA, uIcc_of_le (show g q - ε ≤ g q - ε - (ν - ε) by linarith)] at hw
        exact havoid w ⟨hw.1, by linarith [hw.2]⟩ r hr (D.smallBall_subset_closedSmallBall r hr hm))
      (ν - ε) right_mem_uIcc
    rw [hgA, ← hz] at hlev
    have hzR : morseNorm 5 z ≤ (D.chart q hq).R := hzA.trans ((hArm i).le.trans (D.hrm q hq).2)
    rw [(D.chart q hq).hnorm z hzR, morseNormalForm_split] at hlev
    have hp0 : ‖posPart (D.chart q hq).hk z‖ ^ 2 = 0 := by simp [hzpos]
    exact ⟨z, ⟨hzpos, by linarith⟩, hz.symm⟩
  -- (2) the two actual arms are distinct, so their back-flows are distinct arm points
  have hA01 : NativeBridgeArmGeometry.armPt (D.chart q hq) hkq ε 0 ≠
      NativeBridgeArmGeometry.armPt (D.chart q hq) hkq ε 1 := by
    intro h
    have hs := Real.sqrt_pos.2 (show (0:ℝ) < 2 * ε by linarith)
    have e0 : negPart (D.chart q hq).hk (NativeBridgeArmGeometry.armPt (D.chart q hq) hkq ε 0)
        ⟨0, by omega⟩ = Real.sqrt (2 * ε) := by
      simp [NativeBridgeArmGeometry.armPt, ModelField.negPart_recombine]
    have e1 : negPart (D.chart q hq).hk (NativeBridgeArmGeometry.armPt (D.chart q hq) hkq ε 1)
        ⟨0, by omega⟩ = -Real.sqrt (2 * ε) := by
      simp [NativeBridgeArmGeometry.armPt, ModelField.negPart_recombine]
    rw [h] at e0
    linarith
  obtain ⟨z₀, hz₀s, hz₀⟩ := hback 0
  obtain ⟨z₁, hz₁s, hz₁⟩ := hback 1
  have hz01 : z₀ ≠ z₁ := by
    intro h
    apply hA01
    have h2 : F.flow (ν - ε) ((D.chart q hq).χ (NativeBridgeArmGeometry.armPt (D.chart q hq) hkq ε 0)) =
        F.flow (ν - ε) ((D.chart q hq).χ (NativeBridgeArmGeometry.armPt (D.chart q hq) hkq ε 1)) := by
      rw [hz₀, hz₁, h]
    exact CancelHdB.chart_p_injective hq (hArm 0) (hArm 1) (F.flow_injective (ν - ε) h2)
  have hu₀s : u₀ ∈ (D.chart q hq).leftModelSphere ν :=
    ⟨hu₀pos, LevelTransition.normSq_negPart_u₀ hq hu₀pos hu₀sq⟩
  have c0 := NativeBridgeArmGeometry.eq_armPt_of_mem_leftModelSphere (D.chart q hq) hkq hν hz₀s
  have c1 := NativeBridgeArmGeometry.eq_armPt_of_mem_leftModelSphere (D.chart q hq) hkq hν hz₁s
  have cu := NativeBridgeArmGeometry.eq_armPt_of_mem_leftModelSphere (D.chart q hq) hkq hν hu₀s
  have key : z₀ = u₀ ∨ z₁ = u₀ := by
    by_contra hne
    push Not at hne
    obtain ⟨hn0, hn1⟩ := hne
    apply hz01
    rcases cu with hu | hu
    · rw [hu] at hn0 hn1
      rw [c0.resolve_left hn0, c1.resolve_left hn1]
    · rw [hu] at hn0 hn1
      rw [c0.resolve_right hn0, c1.resolve_right hn1]
  -- (3) one actual arm reaches the selected arm point `χ_q u₀`
  obtain ⟨A, hAs, hArmA, hAflow⟩ : ∃ A, A ∈ (D.chart q hq).leftModelSphere ε ∧
      morseNorm 5 A < D.rm q hq ∧ F.flow (ν - ε) ((D.chart q hq).χ A) = (D.chart q hq).χ u₀ := by
    rcases key with h | h
    · exact ⟨_, hA 0, hArm 0, by rw [hz₀, h]⟩
    · exact ⟨_, hA 1, hArm 1, by rw [hz₁, h]⟩
  -- (4) above level `g q − ε`, backward confinement puts `χ_p y` in the `q`-chart ball
  by_contra hgt
  push Not at hgt
  have hx : (D.chart p hp).χ y =
      F.flow (-(g ((D.chart p hp).χ y) - (g q - ν))) ((D.chart q hq).χ u₀) := by
    rw [← hπ]
    unfold RelativeGradientFlow.π
    rw [F.flow_neg_flow]
  rw [← hAflow, F.add] at hx
  have hmem := F.flow_mem_of_posPart_eq_zero hq hArmA hAs.1
    (show ν - ε + -(g ((D.chart p hp).χ y) - (g q - ν)) ≤ 0 by linarith)
  rw [← hx] at hmem
  obtain ⟨z, ⟨hzA, -⟩, hzx⟩ := hmem
  have hzrm : morseNorm 5 z < D.rm q hq := hzA.trans_lt hArmA
  have hq' : (D.chart p hp).χ y ∈ (D.chart q hq).χ '' Metric.ball 0 (D.chart q hq).R' := by
    rw [← hzx]
    exact CancelHdB.chart_p_mem_image_ball hq hzrm
  exact Set.disjoint_left.1 (D.disjoint p hp q hq hpq) (CancelHdB.chart_p_mem_image_ball hp hy) hq'

/-- **General actual axis lemma**, for CP2 (reference `axis_p_mem_orientedChartTube`, `ray_eq_flow_z₀`). A positive
axis point of the `p`-ball at a band level has the selected arm point as its actual projection. It lies on the SAME
actual orbit as `B.entry`, through the actual index-zero flow ray. -/
theorem pb_pi_of_axis_band [T2Space P] (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (B : AxisData D F hp hq)
    {lo hi : ℝ} (hreg : g ⁻¹' Ioo lo hi ⊆ F.regularFlowDomain (g q - B.ν))
    (hc₁ : g p + B.γ ∈ Ioo lo hi) {y : Fin 5 → ℝ} {s : ℝ} (hs0 : 0 < s) (hys : y = s • B.axis)
    (hy : morseNorm 5 y < D.rm p hp) (hband : g ((D.chart p hp).χ y) ∈ Ioo lo hi) :
    F.π (g q - B.ν) ((D.chart p hp).χ y) = (D.chart q hq).χ B.u₀ := by
  subst hys
  have hkp := B.hkp
  have hρ₀ : 0 < morseNorm 5 B.y₀ := B.y_norm_pos
  have hsn : morseNorm 5 (s • B.axis) = s := by
    rw [CancelHdB.morseNorm_smul_pos hs0, B.axis_norm, mul_one]
  have hfx : g ((D.chart p hp).χ (s • B.axis)) = g p + s ^ 2 / 2 := by
    rw [LevelTransition.index_zero_level (hkp := hkp) hp (hy.le.trans (D.hrm p hp).2), hsn]
  have hfy₀ : g ((D.chart p hp).χ B.y₀) = g p + B.γ := by
    rw [LevelTransition.index_zero_level (hkp := hkp) hp (B.y_mem.le.trans (D.hrm p hp).2), B.y_sq]
    ring
  have hy₀0 : B.y₀ ≠ 0 := fun h => by
    have := (ModelField.morseNorm_eq_zero_iff B.y₀).2 h
    linarith
  have hsa0 : s • B.axis ≠ 0 := fun h => by
    have := (ModelField.morseNorm_eq_zero_iff (s • B.axis)).2 h
    linarith
  have hπ₀ : F.π (g q - B.ν) ((D.chart p hp).χ B.y₀) = (D.chart q hq).χ B.u₀ := by
    unfold RelativeGradientFlow.π
    rw [hfy₀, ← B.entry, F.add, show g q - B.ν - (g p + B.γ) + (g p + B.γ - (g q - B.ν)) = 0 by ring,
      F.flow_zero]
  have hc₁' : g ((D.chart p hp).χ B.y₀) ∈ Ioo lo hi := by rw [hfy₀]; exact hc₁
  rcases le_or_gt (morseNorm 5 B.y₀) s with hle | hlt
  · have hT0 : 0 ≤ (s ^ 2 - 2 * B.γ) / 2 := by
      have := pow_le_pow_left₀ hρ₀.le hle 2
      rw [B.y_sq] at this
      linarith
    have hlevT : g (F.flow ((s ^ 2 - 2 * B.γ) / 2) ((D.chart p hp).χ (s • B.axis))) = g p + B.γ := by
      rw [CancelHdB.band_level_transport F hg hreg (x := (D.chart p hp).χ (s • B.axis))
        (z := (D.chart p hp).χ B.y₀) (T := (s ^ 2 - 2 * B.γ) / 2) hband hc₁' (by rw [hfy₀, hfx]; ring), hfx]
      ring
    have hflow := CancelHdB.flow_eq_chart_smul F hp hkp hy hsa0 hT0 (div_pos hρ₀ hs0) (by
      rw [hlevT, hsn, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hs0.ne'), B.y_sq]
      ring)
    rw [smul_smul, div_mul_cancel₀ _ hs0.ne', B.base_axis] at hflow
    unfold RelativeGradientFlow.π
    rw [show g ((D.chart p hp).χ (s • B.axis)) - (g q - B.ν) =
        (s ^ 2 - 2 * B.γ) / 2 + (g ((D.chart p hp).χ B.y₀) - (g q - B.ν)) by rw [hfx, hfy₀]; ring,
      ← F.add, hflow]
    exact hπ₀
  · have hT0 : 0 ≤ (2 * B.γ - s ^ 2) / 2 := by
      have := pow_lt_pow_left₀ hlt hs0.le two_ne_zero
      rw [B.y_sq] at this
      linarith
    have hlevT : g (F.flow ((2 * B.γ - s ^ 2) / 2) ((D.chart p hp).χ B.y₀)) = g p + s ^ 2 / 2 := by
      rw [CancelHdB.band_level_transport F hg hreg (x := (D.chart p hp).χ B.y₀)
        (z := (D.chart p hp).χ (s • B.axis)) (T := (2 * B.γ - s ^ 2) / 2) hc₁' hband
        (by rw [hfy₀, hfx]; ring), hfy₀]
      ring
    have hflow := CancelHdB.flow_eq_chart_smul F hp hkp B.y_mem hy₀0 hT0 (div_pos hs0 hρ₀) (by
      rw [hlevT, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hρ₀.ne')])
    have hsy : (s / morseNorm 5 B.y₀) • B.y₀ = s • B.axis := by
      show (s / morseNorm 5 B.y₀) • B.y₀ = s • ((morseNorm 5 B.y₀)⁻¹ • B.y₀)
      rw [smul_smul, div_eq_mul_inv]
    rw [hsy] at hflow
    rw [← hflow]
    unfold RelativeGradientFlow.π
    rw [hlevT, F.add, show (2 * B.γ - s ^ 2) / 2 + (g p + s ^ 2 / 2 - (g q - B.ν)) =
        g ((D.chart p hp).χ B.y₀) - (g q - B.ν) by rw [hfy₀]; ring]
    exact hπ₀

/-! ## The whole p-ball -/

/-- **The actual local p-chart cancellation formula is nonzero on the WHOLE p-ball** (native port of reference
`cancellationField_ne_zero_p`). It proves EXACTLY root's `NativePBallNonzeroTargets.nativePBallNonzeroTarget`, with
the target's explicit Hausdorff binder. -/
theorem nativePBallNonzeroTarget_holds [T2Space P] :
    nativePBallNonzeroTarget (P := P) (U := U) (g := g) (a := a) (b := b) := by
  unfold nativePBallNonzeroTarget
  intro p q D F hg hp hq ε hε hchart hlt C k y hy
  -- 0. DS184's actual buffers on the SAME `D`/`F`/`g`/`ε`, tied to `C` by its canonical equations
  have hBuf := CancellationBufferTargets.nativeCancellationBuffers D F hg hp hq hε hchart hlt
  dsimp only at hBuf
  obtain ⟨heps₁, heps₂, -, hη0, hηl, hηr, hlevl, hlevr, hstl, hstr, -, -, -, -, -, havoid, htube, -⟩ := hBuf
  have hηe : bufferEta D hp hq ε = min (((D.chart p hp).r₀ ^ 2 / 2 + ε) / 2 - (D.chart p hp).r₀ ^ 2 / 2)
      (((D.chart q hq).r₀ ^ 2 / 2 + ε) / 2 - (D.chart q hq).r₀ ^ 2 / 2) / 2 := rfl
  have hγe : C.data.γ = ((D.chart p hp).r₀ ^ 2 / 2 + ε) / 2 := C.gamma_eq
  have hνe : C.data.ν = ((D.chart q hq).r₀ ^ 2 / 2 + ε) / 2 := C.nu_eq
  rw [← hηe] at hη0 hηl hηr hlevl hlevr hstl hstr havoid htube
  rw [← hγe] at heps₁ hηl hlevl hstl havoid htube
  rw [← hνe] at heps₂ hηr hlevr hstr havoid htube
  have hlo : C.data.lo = g p + C.data.γ - bufferEta D hp hq ε := by rw [C.lo_eq, C.gamma_eq]
  have hhi : C.data.hi = g q - C.data.ν + bufferEta D hp hq ε := by rw [C.hi_eq, C.nu_eq]
  -- 1. raw numeric facts; `λ > 0` is derived, not assumed
  have hrp0 : 0 < (D.chart p hp).r₀ := (D.chart p hp).hr₀
  have hrq0 : 0 < (D.chart q hq).r₀ := (D.chart q hq).hr₀
  have hrq2 := (hchart q hq).1
  have hrmp := (hchart p hp).2
  have hrmq := (hchart q hq).2
  have hγε : C.data.γ < ε := heps₁.2.1
  have hνε : C.data.ν < ε := heps₂.2.1
  have hν0 : 0 < C.data.ν := C.data.hν
  have hc_lt : g p + C.data.γ < g q - C.data.ν := C.data.levels
  have hpq : p ≠ q := fun h => by rw [h] at hlt; linarith
  have hyrm : morseNorm 5 y < D.rm p hp :=
    (pow_lt_pow_iff_left₀ (ModelField.morseNorm_nonneg y) (D.rm_pos p hp).le two_ne_zero).1 (by linarith)
  have hfx : g ((D.chart p hp).χ y) = g p + morseNorm 5 y ^ 2 / 2 :=
    LevelTransition.index_zero_level (hkp := C.data.hkp) hp (hyrm.le.trans (D.hrm p hp).2)
  have hreg : g ⁻¹' Ioo C.data.lo C.data.hi ⊆ F.regularFlowDomain (g q - C.data.ν) := by
    intro z hz
    have hz' : g z ∈ Ioo C.data.lo C.data.hi := hz
    rw [hlo, hhi] at hz'
    exact htube (show g z ∈ Icc (g p + C.data.γ - bufferEta D hp hq ε) (g q - C.data.ν + bufferEta D hp hq ε)
      from ⟨hz'.1.le, hz'.2.le⟩)
  have hc₂ab : g q - C.data.ν ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hc₂lh : g q - C.data.ν ∈ Ioo C.data.lo C.data.hi := by
    rw [hlo, hhi]; exact ⟨by linarith, by linarith⟩
  have hc₁lh : g p + C.data.γ ∈ Ioo C.data.lo C.data.hi := by
    rw [hlo, hhi]; exact ⟨by linarith, by linarith⟩
  have hab : Icc (g q - ε) (g q - C.data.ν) ⊆ Icc a b :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hav : ∀ z, g z ∈ Icc (g q - ε) (g q - C.data.ν) → ∀ r hr, z ∉ D.closedSmallBall r hr :=
    fun z hz r hr => havoid z ⟨by linarith [hz.1], by linarith [hz.2]⟩ r hr
  have hηρ : 0 ≤ 2 * C.data.γ - bufferEta D hp hq ε / 2 := by linarith [sq_nonneg (D.chart p hp).r₀]
  have hρAsq : C.data.ρA ^ 2 = 2 * C.data.γ - bufferEta D hp hq ε / 2 := by
    have : C.data.ρA = Real.sqrt (2 * C.data.γ - bufferEta D hp hq ε / 2) := by
      rw [C.rhoA_eq, C.gamma_eq]; rfl
    rw [this, Real.sq_sqrt hηρ]
  have hρBsq : C.data.ρB ^ 2 = 2 * C.data.γ + bufferEta D hp hq ε / 2 := by
    have : C.data.ρB = Real.sqrt (2 * C.data.γ + bufferEta D hp hq ε / 2) := by
      rw [C.rhoB_eq, C.gamma_eq]; rfl
    rw [this, Real.sq_sqrt (by linarith)]
  have hρA0 : 0 < C.data.ρA := C.data.rhoA_pos
  have hρB0 : 0 ≤ C.data.ρB := by rw [C.rhoB_eq]; exact Real.sqrt_nonneg _
  have hρAB : C.data.ρA < C.data.ρB := by
    by_contra h
    push Not at h
    nlinarith [mul_le_mul h h hρB0 hρA0.le]
  have hm'0 : 0 < 3 / (D.chart p hp).r₀ + 3 / (D.chart q hq).r₀ + 1 := by positivity
  have hm'gt : 3 / (D.chart p hp).r₀ < 3 / (D.chart p hp).r₀ + 3 / (D.chart q hq).r₀ + 1 := by
    have : 0 < 3 / (D.chart q hq).r₀ := by positivity
    linarith
  have hm : ∀ z : Fin 5 → ℝ, ModelField.theta (D.chart p hp).r₀ z * morseNorm 5 z <
      3 / (D.chart p hp).r₀ + 3 / (D.chart q hq).r₀ + 1 :=
    fun z => CancelModel.theta_mul_morseNorm_lt hrp0 hm'gt z
  have he₁ : morseNorm 5 C.e₁ = 1 := C.e₁_unit
  have he₁0 : C.e₁ ≠ 0 := fun h => by
    have := (ModelField.morseNorm_eq_zero_iff C.e₁).2 h
    linarith
  have hlam : 0 < 1 / (C.data.ν - bufferEta D hp hq ε) + 1 := by
    have h1 : 0 < C.data.ν - bufferEta D hp hq ε := by linarith [sq_nonneg (D.chart q hq).r₀]
    have h2 := one_div_pos.2 h1
    linarith
  have hδsq : k.δ ^ 2 < (2 * k.δ) ^ 2 := by nlinarith [k.hδ]
  have hδ'sq : (2 * k.δ) ^ 2 < k.δ' ^ 2 := pow_lt_pow_left₀ k.hδδ' (by linarith [k.hδ]) two_ne_zero
  have hθ : 0 < ModelField.theta (D.chart p hp).r₀ y := ModelField.theta_pos hrp0 y
  have hmf : ModelField.modelField 0 (D.chart p hp).r₀ y =
      -(ModelField.theta (D.chart p hp).r₀ y • y) := CancelModel.modelField_index_zero _ _
  -- 2. the literal formula
  simp only [pChartCancellationModel]
  have hpert : CancelModel.pPerturbationField (3 / (D.chart p hp).r₀ + 3 / (D.chart q hq).r₀ + 1) k.δ k.τ
      C.data.ρA C.data.ρB C.e₁ y = ((3 / (D.chart p hp).r₀ + 3 / (D.chart q hq).r₀ + 1) *
        (CancelModel.βp k.δ k.τ C.e₁ y * CancelModel.ψp C.data.ρA C.data.ρB y)) • C.e₁ := rfl
  by_cases hT : (D.chart p hp).χ y ∈ C.data.orientedTube C.σ
  · rw [ite_eq_left hT]
    have hgx : C.data.lo < g ((D.chart p hp).χ y) ∧ g ((D.chart p hp).χ y) < C.data.hi := hT.1.1
    have hr₀y : (D.chart p hp).r₀ < morseNorm 5 y := by
      have h1 := hgx.1
      rw [hfx, hlo] at h1
      exact (pow_lt_pow_iff_left₀ hrp0.le (ModelField.morseNorm_nonneg y) two_ne_zero).1 (by linarith)
    have hy0 : y ≠ 0 := fun h => by
      have := (ModelField.morseNorm_eq_zero_iff y).2 h
      linarith
    have hθa : 0 < ModelField.theta (D.chart p hp).r₀ y * morseNorm 5 y := mul_pos hθ (by linarith)
    by_cases hζ : nativeTransverseZeta F hq (g q - C.data.ν) ((D.chart p hp).χ y) = 0
    · -- CP1: the actual axis identification and level bound
      have hπ := pb_pi_of_zeta_zero F hp hq hg C.data C.sigma_forward hreg hc₂ab hT hζ
      have hyax : y = morseNorm 5 y • C.e₁ := by
        rw [C.e₁_eq]
        exact pb_axis_of_pi F hp hq C.data hyrm hy0 hπ
      have hfle := pb_level_le_of_pi F hp hq hg C.data.hkq hpq hν0 hνε (by linarith) hab hav
        C.data.u_pure C.data.u_sq hyrm hπ
      have hZx : nativeTransverseField F hq (g q - C.data.ν) C.data.ν ((D.chart p hp).χ y) = 0 :=
        (TransverseField.Z_eq_zero_iff F hq hg hν0 rfl hreg hc₂ab hc₂lh hT.1).2 hζ
      have hZv : pChartZ F hp hq (g q - C.data.ν) C.data.ν y = 0 := by
        unfold pChartZ
        rw [hZx]
        exact map_zero _
      have hβm : CancelModel.cut (k.δ ^ 2) ((2 * k.δ) ^ 2)
          (‖nativeTransverseZeta F hq (g q - C.data.ν) ((D.chart p hp).χ y)‖ ^ 2) = 1 :=
        CancelModel.cut_eq_one hδsq (by rw [hζ, norm_zero]; nlinarith [sq_nonneg k.δ])
      have hβp : CancelModel.βp k.δ k.τ C.e₁ y = 1 := by
        rw [hyax]
        exact CancelModel.βp_smul_self he₁ k.hδ (by linarith [ModelField.morseNorm_nonneg y, k.hδ])
      have hνη : C.data.ν + bufferEta D hp hq ε / 4 < ε := by linarith
      have hψsum := CancelModel.ψp_add_plateau (n := 5) (fp := g p)
        (lo₁ := g p + C.data.γ - bufferEta D hp hq ε / 4) (lo₂ := g p + C.data.γ + bufferEta D hp hq ε / 4)
        (hi₁ := g q - C.data.ν - bufferEta D hp hq ε / 4) (hi₂ := g q - C.data.ν + bufferEta D hp hq ε / 4)
        (ρa := C.data.ρA) (ρb := C.data.ρB) (by linarith) (by linarith) (by rw [hρAsq]; ring)
        (by rw [hρBsq]; ring) (y := y) (by rw [← hfx]; linarith)
      rw [← hfx] at hψsum
      have hψp : CancelModel.ψp C.data.ρA C.data.ρB y = 1 - CancelModel.plateau
          (g p + C.data.γ - bufferEta D hp hq ε / 4) (g p + C.data.γ + bufferEta D hp hq ε / 4)
          (g q - C.data.ν - bufferEta D hp hq ε / 4) (g q - C.data.ν + bufferEta D hp hq ε / 4)
          (g ((D.chart p hp).χ y)) := by linarith
      rw [hmf, hpert]
      exact pb_zeta_zero_formula_ne he₁0 hyax hθa (hm y) hβp hβm hψp (CancelModel.plateau_nonneg _ _ _ _ _)
        (CancelModel.plateau_le_one _ _ _ _ _) hZv
    · -- CP2: the oriented tube with `ζ ≠ 0`
      have hZx : nativeTransverseField F hq (g q - C.data.ν) C.data.ν ((D.chart p hp).χ y) ≠ 0 :=
        fun h => hζ ((TransverseField.Z_eq_zero_iff F hq hg hν0 rfl hreg hc₂ab hc₂lh hT.1).1 h)
      have hZp := pb_chartZ_ne_zero F hp hq hyrm hZx
      have horth : CancelModel.dot y (pChartZ F hp hq (g q - C.data.ν) C.data.ν y) = 0 := by
        rw [pb_dot_eq_sum]
        exact CancelHdB.pChartZ_orth F hp hq hg hν0 rfl hreg hc₂ab hc₂lh C.data.hkp hyrm hT.1
      rw [hmf, hpert]
      refine pb_tube_formula_ne he₁ hy0 hθ hm'0 hlam
        (mul_nonneg (CancelModel.βp_nonneg _) (CancelModel.ψp_nonneg _))
        (mul_nonneg (CancelModel.cut_nonneg _ _ _) (CancelModel.plateau_nonneg _ _ _ _ _)) ?_ hZp horth ?_ ?_
      · -- support nesting: `βm' ψm' = 0 → βm ψm = 0` (reference `βm_mul_ψm_eq_zero`)
        intro hBc
        by_contra hCm
        obtain ⟨hβ, hψ⟩ := mul_ne_zero_iff.1 hCm
        have h1 := CancelModel.cut_eq_one hδ'sq (CancelModel.lt_of_cut_ne_zero hδsq hβ).le
        have h2 := CancelModel.plateau_lt_of_ne_zero (by linarith) (by linarith) hψ
        have h3 := CancelModel.plateau_eq_one (lo₁ := g p + C.data.γ - bufferEta D hp hq ε / 2)
          (hi₂ := g q - C.data.ν + bufferEta D hp hq ε / 2) (by linarith) (by linarith) h2.1.le h2.2.le
        rw [h1, h3, mul_one] at hBc
        exact one_ne_zero hBc
      · -- the actual defect sign: `k.hdB`, with `‖ζ‖ < δ'` from `βm' ≠ 0`
        intro hne
        obtain ⟨h1, -⟩ := mul_ne_zero_iff.1 hne
        have hlt := CancelModel.lt_of_cut_ne_zero hδ'sq h1
        rw [pb_defect_eq, C.e₁_eq]
        exact k.hdB y hy hT (norm_pos_iff.2 hζ)
          ((pow_lt_pow_iff_left₀ (norm_nonneg _) k.hδ'.le two_ne_zero).1 hlt)
      · -- a positive-axis tube point has `ζ = 0`, by the general actual axis lemma
        intro s hs hys
        apply hζ
        have hys' : y = s • C.data.axis := by rw [← C.e₁_eq]; exact hys
        exact pb_zeta_zero_of_pi F hp hq C.data
          (pb_pi_of_axis_band F hp hq hg C.data hreg hc₁lh hs hys' hyrm hT.1.1)
  · -- CP3: outside the actual oriented tube
    rw [ite_eq_right hT, add_zero]
    by_cases hψ : CancelModel.ψp C.data.ρA C.data.ρB y = 1
    · exact CancelModel.pPerturbationField_add_model_ne_zero hrp0 he₁ k.hδ hm hψ
    have hρA : C.data.ρA < morseNorm 5 y := by
      by_contra h
      push Not at h
      exact hψ (CancelModel.ψp_eq_one hρA0.le hρAB h)
    have hy0 : y ≠ 0 := fun h => by
      have := (ModelField.morseNorm_eq_zero_iff y).2 h
      linarith
    rcases le_or_gt C.data.ρB (morseNorm 5 y) with hρB | hρB
    · rw [hpert, CancelModel.ψp_eq_zero hρA0.le hρAB hρB, mul_zero, mul_zero, zero_smul, add_zero, hmf]
      exact neg_ne_zero.2 (smul_ne_zero hθ.ne' hy0)
    · intro h0
      rw [hpert, hmf] at h0
      have hyax := pb_outside_axis he₁ hθ
        (mul_nonneg hm'0.le (mul_nonneg (CancelModel.βp_nonneg y) (CancelModel.ψp_nonneg y))) h0
      rw [C.e₁_eq] at hyax
      have hmem := (C.data.axis_mem_orientedConeDomain hg C.sigma_forward k.hδ' ⟨hρA.le, hρB.le⟩).1
      rw [← hyax] at hmem
      exact hT hmem

end Poincare4D.NativeRelativeCriticalSwap.PBallNonzero
