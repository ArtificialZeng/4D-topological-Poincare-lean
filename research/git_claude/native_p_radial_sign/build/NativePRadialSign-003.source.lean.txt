import NativePRadialSignTarget
import NativePBallNonzero

/-!
# CL-NATIVE-P-RADIAL-SIGN: the actual p-side radial Lyapunov sign

Native successor of reference `CancelFlow.lean:1608–1695` on the SAME original `W`, the SAME
canonical cone `C`, the SAME full constants `K` with the explicit already-produced `G : NativeGood`,
and the literal parameters `k = GoodCancelConsts.parameters C K …`. The velocity is literally Codex's
`PChartFlowRates.actualPVelocity k y` (the pullback of the actual assembled field); the rate is the
literal `NativePChartRadialDefect.radialDefectRate`.

* `ρs` and the weight bound `w ≤ 1/10` are taken from my `PAngularControl.nativePAngularControlTarget_holds`.
* origin: Codex's `radialDefectRate_zero`, and `radialDefect 0 = 0`.
* `y ≠ 0`: the rate is linear in the velocity. With `N = ‖y‖`, `A = axial e₁ y`, `θ = theta r₀ y > 0`,
  `modelField 0 = −θ y` and `pModel = c e₁` (`c = m′ βp ψp ≥ 0`), the rate is
  `−2(1−2w)θ N (N−A) − c (N−A)²/N − z·axial(Z)·N`. Here `⟨y, Z⟩ = 0` is my `CancelHdB.pChartZ_orth`, and
  `z·axial Z ≥ 0` holds because:
  - the literal `β′` vanishes unless `‖ζ‖ < δ′`;
  - `ζ = 0` forces `Z = 0` (my `Z_eq_zero_iff`);
  - otherwise the actual `K.hdB` with `axialDefectDifferential_apply` gives `axial Z > 0`.
  Cauchy–Schwarz gives `A ≤ N`, so the rate is `≤ 0`, and rate `0` forces `N = A`, i.e. `radialDefect = N(N−A) = 0`.

No rate/zero-set certificate, nonzero `y`, Boundaryless, chart identity or replacement field is a
premise. Not proved here: finite exit, p escape, q-side work, cancellation, a product, DET, Freedman.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.PRadialSign
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-! ## The literal rate is linear in the velocity -/

theorem rate_add (e y u v : Fin 5→ℝ) :
    NativePChartRadialDefect.radialDefectRate e y (u+v) =
      NativePChartRadialDefect.radialDefectRate e y u+NativePChartRadialDefect.radialDefectRate e y v := by
  unfold NativePChartRadialDefect.radialDefectRate
  rw [CancelModel.dot_add_right, CancelModel.axial_add]
  ring

theorem rate_smul (e y v : Fin 5→ℝ) (c : ℝ) :
    NativePChartRadialDefect.radialDefectRate e y (c•v) =
      c*NativePChartRadialDefect.radialDefectRate e y v := by
  unfold NativePChartRadialDefect.radialDefectRate
  rw [CancelModel.dot_smul_right, CancelModel.axial_smul]
  ring

theorem rate_neg (e y v : Fin 5→ℝ) :
    NativePChartRadialDefect.radialDefectRate e y (-v) =
      -NativePChartRadialDefect.radialDefectRate e y v := by
  unfold NativePChartRadialDefect.radialDefectRate
  rw [CancelModel.dot_neg_right, CancelModel.axial_neg]
  ring

theorem rate_zero_vel (e y : Fin 5→ℝ) :
    NativePChartRadialDefect.radialDefectRate e y 0 = 0 := by
  unfold NativePChartRadialDefect.radialDefectRate
  rw [CancelModel.dot_zero_right, CancelModel.axial_zero]
  ring

/-- Rate of the radial direction itself. -/
theorem rate_self (e y : Fin 5→ℝ) (hy0 : y≠0) :
    NativePChartRadialDefect.radialDefectRate e y y =
      2*morseNorm 5 y*(morseNorm 5 y-CancelModel.axial e y) := by
  have hN := CancelModel.morseNorm_pos hy0
  unfold NativePChartRadialDefect.radialDefectRate
  rw [CancelModel.dot_self]
  field_simp
  ring

/-- Rate of the unit axis. -/
theorem rate_axis (e y : Fin 5→ℝ) (he : morseNorm 5 e=1) (hy0 : y≠0) :
    NativePChartRadialDefect.radialDefectRate e y e =
      -((morseNorm 5 y-CancelModel.axial e y)^2/morseNorm 5 y) := by
  have hN := CancelModel.morseNorm_pos hy0
  have h1 : CancelModel.axial e e = 1 := by
    rw [CancelModel.axial, CancelModel.dot_self, he]; norm_num
  have h2 : CancelModel.dot y e = CancelModel.axial e y := rfl
  unfold NativePChartRadialDefect.radialDefectRate
  rw [h1, h2]
  field_simp
  ring

/-- Rate of a velocity orthogonal to `y`. -/
theorem rate_orth (e y Z : Fin 5→ℝ) (hZ : CancelModel.dot y Z=0) :
    NativePChartRadialDefect.radialDefectRate e y Z = -(CancelModel.axial e Z*morseNorm 5 y) := by
  unfold NativePChartRadialDefect.radialDefectRate
  rw [hZ]
  ring

/-- The sign and zero set of the reference three-term formula. -/
theorem sign_of_formula {N A θ c W T r : ℝ} (hN : 0<N) (hAN : A≤N) (hθ : 0<θ) (hc : 0≤c)
    (hW : W≤1/10) (hT : 0≤T)
    (hr : r = -(2*((1-2*W)*θ)*N*(N-A))-c*(N-A)^2/N-T) :
    r≤0 ∧ (r=0 → N^2-A*N=0) := by
  have hW' : 0<1-2*W := by linarith
  have hNA : 0≤N-A := by linarith
  have h1 : 0≤2*((1-2*W)*θ)*N*(N-A) := by positivity
  have h2 : 0≤c*(N-A)^2/N := by positivity
  refine ⟨by rw [hr]; linarith, fun h0 => ?_⟩
  have h1' : 2*((1-2*W)*θ)*N*(N-A)=0 := by rw [hr] at h0; linarith
  have hpos : 0<2*((1-2*W)*θ)*N := by positivity
  have hz : N-A=0 := by
    rcases mul_eq_zero.1 h1' with h | h
    · exact absurd h hpos.ne'
    · exact h
  have : N^2-A*N = N*(N-A) := by ring
  rw [this, hz, mul_zero]

/-- **CL-NATIVE-P-RADIAL-SIGN.** On the SAME original data and already-Good constants, with the
actual angular radius `ρs`: the literal radial-defect rate of the actual p velocity is `≤ 0` on the
whole inner-or-angular closed region (origin and axes included), and rate `0` forces the actual
radial defect to vanish. -/
theorem nativePRadialSignTarget_holds [T2Space P] :
    PRadialSignTargets.nativePRadialSignTarget (P := P) (U := U) (g := g) (a := a) (b := b) := by
  unfold PRadialSignTargets.nativePRadialSignTarget
  intro p q D F hg hp hq ε hε hchart hlt C K G k
  -- 1. the actual angular radius and weight bound on the SAME data
  obtain ⟨ρs, hAs, hsB, hψp, hw⟩ :=
    PAngularControl.nativePAngularControlTarget_holds (P := P) (U := U) (g := g) (a := a) (b := b)
      D F hg hp hq hε hchart hlt C K G
  refine ⟨ρs, hAs, hsB, hψp, fun y hy => ⟨hw y hy, ?_⟩⟩
  -- 2. the origin
  by_cases hy0 : y = 0
  · subst hy0
    refine ⟨by rw [NativePChartRadialDefect.radialDefectRate_zero], fun _ => ?_⟩
    unfold NativePChartRadialDefect.radialDefect
    rw [CancelModel.axial_zero, morseNorm_zero]
    ring
  -- 3. canonical facts
  have hyB : morseNorm 5 y≤C.data.ρB := by
    rcases hy with h | h
    · exact h.trans hsB.le
    · exact h.2.1
  have hN := CancelModel.morseNorm_pos hy0
  have he : morseNorm 5 C.e₁ = 1 := C.e₁_unit
  have hAN : CancelModel.axial C.e₁ y≤morseNorm 5 y := by
    have h := CancelModel.abs_dot_le y C.e₁
    rw [he, mul_one] at h
    exact (abs_le.1 h).2
  have hθ : 0<ModelField.theta k.rp y := ModelField.theta_pos (D.chart p hp).hr₀ y
  have hM : ModelField.modelField 0 k.rp y = -(ModelField.theta k.rp y•y) :=
    CancelModel.modelField_index_zero _ _
  have hpM : k.pModel y = (k.mprime*(CancelModel.βp k.middle.δ k.τ k.e₁ y*
      CancelModel.ψp k.ρA k.ρB y))•C.e₁ := rfl
  have hmp : 0<k.mprime := by
    have h1 := div_pos (by norm_num : (0:ℝ)<3) (D.chart p hp).hr₀
    have h2 := div_pos (by norm_num : (0:ℝ)<3) (D.chart q hq).hr₀
    have : k.mprime = 3/(D.chart p hp).r₀+3/(D.chart q hq).r₀+1 := rfl
    rw [this]
    linarith
  have hc : 0≤k.mprime*(CancelModel.βp k.middle.δ k.τ k.e₁ y*CancelModel.ψp k.ρA k.ρB y) :=
    mul_nonneg hmp.le (mul_nonneg (CancelModel.βp_nonneg _) (CancelModel.ψp_nonneg _))
  unfold PChartFlowRates.actualPVelocity
  unfold NativePChartRadialDefect.radialDefect
  split_ifs with hT
  · -- inside the actual oriented tube
    have hw' : k.middle.β ((D.chart p hp).χ y)*k.middle.ψ ((D.chart p hp).χ y)≤1/10 := by
      have := hw y hy
      unfold PAngularControlTargets.pReversalWeight at this
      split_ifs at this with h'
      · exact this
      · exact absurd hT h'
    have hc₂lh : k.middle.c₂∈Ioo (k.middle.c₁-k.middle.η) (k.middle.c₂+k.middle.η) :=
      ⟨by linarith [k.middle.hc, k.middle.hη], by linarith [k.middle.hη]⟩
    have hyrm : morseNorm 5 y<D.rm p hp := hyB.trans_lt C.data.right
    have hZsum : ∑ i, y i*k.pChartZ y i = 0 :=
      CancelHdB.pChartZ_orth F hp hq hg k.middle.hν k.middle.hc₂ k.middle.hreg k.middle.hc₂ab
        hc₂lh C.data.hkp hyrm hT.1
    have hZorth : CancelModel.dot y (k.pChartZ y) = 0 := by
      rw [PBallNonzero.pb_dot_eq_sum]
      exact hZsum
    -- sign of the transverse term
    have hlam : 0<k.middle.lam := by
      have hlamdef : k.middle.lam = 1/(C.data.ν-bufferEta D hp hq ε)+1 := rfl
      have hη := GoodWidthNumeric.bufferEta_le_upper (D := D) (hp := hp) (hq := hq) ε
      have hu : upperEps D hq ε = ((D.chart q hq).r₀^2/2+ε)/2 := rfl
      have hr := sq_nonneg (D.chart q hq).r₀
      have hνη : 0<C.data.ν-bufferEta D hp hq ε := by rw [C.nu_eq]; rw [hu] at hη ⊢; linarith
      have := one_div_pos.2 hνη
      rw [hlamdef]
      linarith
    have hz0 : 0≤2*(k.middle.lam*(k.middle.β' ((D.chart p hp).χ y)*
        k.middle.ψ' ((D.chart p hp).χ y))) :=
      mul_nonneg (by norm_num) (mul_nonneg hlam.le
        (mul_nonneg (k.middle.β'_nonneg _) (k.middle.ψ'_nonneg _)))
    have hzax : 0≤2*(k.middle.lam*(k.middle.β' ((D.chart p hp).χ y)*
        k.middle.ψ' ((D.chart p hp).χ y)))*CancelModel.axial C.e₁ (k.pChartZ y) := by
      by_cases hβ' : k.middle.β' ((D.chart p hp).χ y) = 0
      · rw [hβ']; simp
      have h2δ : (2*K.δ)^2<K.δ'^2 := by
        have h1 := K.hδδ'
        have h2 := K.hδ
        nlinarith
      have hlt2 : ‖k.middle.ζ ((D.chart p hp).χ y)‖^2<K.δ'^2 :=
        CancelModel.lt_of_cut_ne_zero h2δ hβ'
      have hζlt : ‖k.middle.ζ ((D.chart p hp).χ y)‖<K.δ' := by
        by_contra h
        push Not at h
        have := K.hδ'
        nlinarith [norm_nonneg (k.middle.ζ ((D.chart p hp).χ y))]
      by_cases hζ0 : k.middle.ζ ((D.chart p hp).χ y) = 0
      · have hZ0 : NativeTransverseFieldTargets.nativeTransverseField F hq k.middle.c₂ k.middle.ν ((D.chart p hp).χ y) = 0 :=
          (TransverseField.Z_eq_zero_iff F hq hg k.middle.hν k.middle.hc₂ k.middle.hreg
            k.middle.hc₂ab hc₂lh hT.1).2 hζ0
        have hZ : k.pChartZ y = 0 := by
          unfold NativeCancelFieldAssembly.Parameters.pChartZ
          rw [hZ0]
          exact map_zero _
        rw [hZ, CancelModel.axial_zero, mul_zero]
      · have hζpos : 0<‖k.middle.ζ ((D.chart p hp).χ y)‖ := norm_pos_iff.2 hζ0
        have hlo : C.data.lo = g p+C.data.γ-bufferEta D hp hq ε := by rw [C.lo_eq, C.gamma_eq]
        have hhi : C.data.hi = g q-C.data.ν+bufferEta D hp hq ε := by rw [C.hi_eq, C.nu_eq]
        have hT' : (D.chart p hp).χ y∈C.data.orientedTube C.σ := by
          unfold CancelAxisTube.AxisData.orientedTube
          rw [hlo, hhi]
          exact hT
        have hy3 : morseNorm 5 y^2<3*ε := by
          have hB2 : C.data.ρB^2 = 2*lowerEps D hp ε+bufferEta D hp hq ε/2 := by
            have hl : lowerEps D hp ε = ((D.chart p hp).r₀^2/2+ε)/2 := rfl
            have hrp0 := sq_nonneg (D.chart p hp).r₀
            have hη0 := GoodWidthNumeric.bufferEta_pos_of_chart (D := D) (hp := hp) (hq := hq) hchart
            rw [C.rhoB_eq]
            unfold rhoB
            exact Real.sq_sqrt (by rw [hl]; linarith)
          have hηl : bufferEta D hp hq ε≤(lowerEps D hp ε-(D.chart p hp).r₀^2/2)/2 := by
            have := min_le_left (lowerEps D hp ε-(D.chart p hp).r₀^2/2)
              (upperEps D hq ε-(D.chart q hq).r₀^2/2)
            unfold bufferEta
            linarith
          have hl : lowerEps D hp ε = ((D.chart p hp).r₀^2/2+ε)/2 := rfl
          have hrp := (hchart p hp).1
          have hN2 : morseNorm 5 y^2≤C.data.ρB^2 :=
            pow_le_pow_left₀ (ModelField.morseNorm_nonneg y) hyB 2
          rw [hl] at hηl hB2
          linarith
        have hdB : NativeCancelHdBTargets.axialDefectDifferential C.data.axis y (k.pChartZ y)<0 :=
          K.hdB y hy3 hT' hζpos hζlt
        rw [CancelHdB.axialDefectDifferential_apply] at hdB
        have hsum0 : ∑ i, k.pChartZ y i*y i = 0 := by
          rw [← hZsum]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hsum0, mul_zero, zero_sub] at hdB
        have hS : 0<∑ i, k.pChartZ y i*C.data.axis i := by
          have hNinv : 0<(morseNorm 5 y)⁻¹ := inv_pos.2 hN
          by_contra h
          push Not at h
          have := mul_nonpos_of_nonneg_of_nonpos hNinv.le h
          linarith
        have hax : 0<CancelModel.axial C.e₁ (k.pChartZ y) := by
          rw [CancelModel.axial, PBallNonzero.pb_dot_eq_sum, C.e₁_eq]
          exact hS
        exact mul_nonneg hz0 hax.le
    -- the literal rate formula and the sign
    have hrate : NativePChartRadialDefect.radialDefectRate C.e₁ y
        (ModelField.modelField 0 k.rp y+k.pModel y+
          ((2*(k.middle.β ((D.chart p hp).χ y)*k.middle.ψ ((D.chart p hp).χ y)))•
              (-ModelField.modelField 0 k.rp y)+
            (2*(k.middle.lam*(k.middle.β' ((D.chart p hp).χ y)*k.middle.ψ' ((D.chart p hp).χ y))))•
              k.pChartZ y)) =
        -(2*((1-2*(k.middle.β ((D.chart p hp).χ y)*k.middle.ψ ((D.chart p hp).χ y)))*
            ModelField.theta k.rp y)*morseNorm 5 y*(morseNorm 5 y-CancelModel.axial C.e₁ y))-
          k.mprime*(CancelModel.βp k.middle.δ k.τ k.e₁ y*CancelModel.ψp k.ρA k.ρB y)*
            (morseNorm 5 y-CancelModel.axial C.e₁ y)^2/morseNorm 5 y-
          2*(k.middle.lam*(k.middle.β' ((D.chart p hp).χ y)*k.middle.ψ' ((D.chart p hp).χ y)))*
            CancelModel.axial C.e₁ (k.pChartZ y)*morseNorm 5 y := by
      rw [hM, hpM]
      simp only [rate_add, rate_smul, rate_neg, rate_self C.e₁ y hy0, rate_axis C.e₁ y he hy0,
        rate_orth C.e₁ y (k.pChartZ y) hZorth]
      ring
    have hTnn : 0≤2*(k.middle.lam*(k.middle.β' ((D.chart p hp).χ y)*k.middle.ψ' ((D.chart p hp).χ y)))*
        CancelModel.axial C.e₁ (k.pChartZ y)*morseNorm 5 y := mul_nonneg hzax hN.le
    exact sign_of_formula hN hAN hθ hc hw' hTnn hrate
  · -- outside the actual oriented tube: the weight and transverse term vanish
    have hrate : NativePChartRadialDefect.radialDefectRate C.e₁ y
        (ModelField.modelField 0 k.rp y+k.pModel y+0) =
        -(2*((1-2*0)*ModelField.theta k.rp y)*morseNorm 5 y*(morseNorm 5 y-CancelModel.axial C.e₁ y))-
          k.mprime*(CancelModel.βp k.middle.δ k.τ k.e₁ y*CancelModel.ψp k.ρA k.ρB y)*
            (morseNorm 5 y-CancelModel.axial C.e₁ y)^2/morseNorm 5 y-0 := by
      rw [hM, hpM, add_zero]
      simp only [rate_add, rate_smul, rate_neg, rate_self C.e₁ y hy0, rate_axis C.e₁ y he hy0]
      ring
    exact sign_of_formula hN hAN hθ hc (by norm_num) le_rfl hrate

#print axioms nativePRadialSignTarget_holds

end Poincare4D.NativeRelativeCriticalSwap.PRadialSign
