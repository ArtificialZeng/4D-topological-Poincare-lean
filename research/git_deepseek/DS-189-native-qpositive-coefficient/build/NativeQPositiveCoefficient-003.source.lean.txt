import NativeQPositiveCoefficientTarget

/-! DS189: the actual q-ball positive-coordinate coefficient on the SAME
canonical field parameters is nonzero.  The proof uses only the literal
q-chart normal form, the oriented middle-tube height, and the raw numerical
fields of the actual `NativeMiddleField.Parameters`.  No hstay, zeta scaling,
qZ differential formula, posPart nonzero premise or desired sign certificate
is assumed. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveCoefficientTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets CanonicalCancelConsts NativeCancelOutsideTargets
open NativeMiddleField
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {p q : CappedCylinder (U:Set P)}
  {D : GradientLikeStrip fiveModel g a b {p,q}} {F : RelativeGradientFlow D}
  {hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))}

/-- The elementary `thetaDen` estimate: the chart weight times the square of
the Morse norm is at most one.  Ported from the reference cancellation
setup; no cancellation-field infrastructure is used. -/
theorem theta_mul_morseNorm_sq_le {n : ℕ} {r₀ : ℝ} (hr₀ : 0<r₀) (y : Fin n→ℝ) :
    ModelField.theta r₀ y * morseNorm n y^2 ≤ 1 := by
  have hden := ModelField.thetaDen_pos hr₀ y
  have hb := ModelField.bump_nonneg r₀ y
  have h1 : morseNorm n y^2 ≤ ModelField.thetaDen r₀ y := by
    unfold ModelField.thetaDen
    nlinarith [sq_nonneg r₀]
  rw [ModelField.theta, inv_mul_le_iff₀ hden, mul_one]
  exact h1

/-- CP1, literal q-chart normal form: a point of the actual oriented middle
tube whose chart coordinates lie in the raw `3ε` ball has a strictly larger
negative square than positive square, with the actual `ν-η` gap. -/
theorem negPart_sq_gt_posPart_sq_add
    (M : Parameters D F hq) (hνη : 0<M.ν-M.η)
    {y : Fin 5→ℝ} (hyrm : morseNorm 5 y < D.rm q hq)
    (hx : (D.chart q hq).χ y∈M.orientedTube) :
    ‖posPart (D.chart q hq).hk y‖^2 + 2*(M.ν-M.η) <
      ‖negPart (D.chart q hq).hk y‖^2 := by
  have hyR : morseNorm 5 y ≤ (D.chart q hq).R := hyrm.le.trans (D.hrm q hq).2
  have hgx : g ((D.chart q hq).χ y) < M.c₂+M.η := by
    have h1 : (D.chart q hq).χ y ∈ g ⁻¹' Ioo (M.c₁-M.η) (M.c₂+M.η) := hx.1.1
    exact h1.2
  rw [(D.chart q hq).hnorm y hyR,
    morseNormalForm_split (D.chart q hq).hk (g q) y, M.hc₂] at hgx
  nlinarith

/-- CP2 numerical core: the literal kappa is at least one. -/
theorem one_le_kappa {ζsq ν : ℝ} (hz : 0≤ζsq) (hν : 0<ν) :
    1 ≤ (2*ζsq+2*ν)/(ζsq+2*ν) := by
  have hden : 0<ζsq+2*ν := by linarith
  rw [le_div_iff₀ hden]
  nlinarith

/-- CP3 algebraic core, exactly the reference `hK` split.  `d` is the actual
`ν-η`, `A=βψ`, `B=β'ψ'`, `u=‖negPart y‖²`, `v=‖posPart y‖²`. -/
theorem coefficient_core_ne_zero
    {θ A B lam κ u v d : ℝ}
    (hθ : 0<θ) (hA0 : 0≤A) (hA1 : A≤1) (hB0 : 0≤B)
    (hAne : A≠0 → B=1)
    (hlam0 : 0<lam) (hκ1 : 1≤κ)
    (hd : 0<d) (hlamd : 1<lam*d)
    (hv0 : 0≤v) (hu : 0<u)
    (huv : v+2*d<u)
    (hN : θ*(u+v)≤1) :
    -θ + -(2*A*(-θ)) + 2*(lam*B)*((-κ)*(u/(u+v))) ≠ 0 := by
  intro h0
  have hκ0 : 0<κ := lt_of_lt_of_le zero_lt_one hκ1
  have hNpos : 0<u+v := by linarith
  have hNne : u+v≠0 := hNpos.ne'
  have hb0 : 0<u/(u+v) := div_pos hu hNpos
  have hK : θ*(2*A-1) + 2*(lam*B)*((-κ)*(u/(u+v))) = 0 := by
    linear_combination h0
  by_cases hA : A≤1/2
  · have h1 : θ*(2*A-1)≤0 := by nlinarith
    have h2 : 2*(lam*B)*((-κ)*(u/(u+v)))≤0 := by
      have hp : 0≤2*(lam*B)*(κ*(u/(u+v))) := by positivity
      nlinarith
    have h3 : θ*(2*A-1) = 0 := by linarith
    have h4 : A = 1/2 := by
      rcases mul_eq_zero.mp h3 with h | h
      · exact absurd h hθ.ne'
      · linarith
    have hB1 : B = 1 := hAne (by linarith)
    have h5 : 2*(lam*B)*((-κ)*(u/(u+v))) = 0 := by linarith
    rw [hB1] at h5
    have hzero : 2*(lam*1)*κ*(u/(u+v)) = 0 := by nlinarith
    have hbzero : u/(u+v) = 0 := by
      have hpos : 0<2*(lam*1)*κ := by positivity
      exact (mul_eq_zero.mp hzero).resolve_left hpos.ne'
    linarith
  · push Not at hA
    have hA0' : A≠0 := by linarith
    have hB1 : B = 1 := hAne hA0'
    rw [hB1] at hK
    have e1 : θ*(2*A-1)*(u+v) = 2*lam*κ*u := by
      have hm := congrArg (fun t => t*(u+v)) hK
      field_simp [hNne] at hm
      linarith [hm]
    have hleft : θ*(2*A-1)*(u+v)≤1 := by
      have h2A0 : 0≤2*A-1 := by linarith
      have h2A1 : 2*A-1≤1 := by linarith
      calc θ*(2*A-1)*(u+v) = (2*A-1)*(θ*(u+v)) := by ring
        _ ≤ 1*1 := mul_le_mul h2A1 hN (by positivity) (by norm_num)
        _ = 1 := one_mul 1
    have hright : 4<2*lam*κ*u := by
      have h2d : 2*d<u := by linarith
      have hc : 0<lam*κ := mul_pos hlam0 hκ0
      have hstep : lam*κ*(2*d)<lam*κ*u := mul_lt_mul_of_pos_left h2d hc
      have hstep2 : 1<lam*κ*d := by
        have hle : lam*d≤lam*κ*d := by
          calc lam*d = lam*d*1 := by ring
            _ ≤ lam*d*κ := mul_le_mul_of_nonneg_left hκ1 (by positivity)
            _ = lam*κ*d := by ring
        linarith
      nlinarith
    linarith

/-- The literal coefficient of `qPositiveCoefficient` is nonzero from the
actual CP1 bound and the two same-C parameter facts. -/
theorem qPositiveCoefficient_ne_zero_of_actual
    (M : Parameters D F hq) (hνη : 0<M.ν-M.η)
    (hlam : 1<M.lam*(M.ν-M.η))
    {y : Fin 5→ℝ}
    (hu : ‖posPart (D.chart q hq).hk y‖^2 + 2*(M.ν-M.η) <
      ‖negPart (D.chart q hq).hk y‖^2) :
    qPositiveCoefficient M y ≠ 0 := by
  let x := (D.chart q hq).χ y
  have hθ : 0<ModelField.theta (D.chart q hq).r₀ y :=
    ModelField.theta_pos (D.chart q hq).hr₀ y
  have hA0 : 0≤M.β x*M.ψ x := mul_nonneg (M.β_nonneg x) (M.ψ_nonneg x)
  have hA1 : M.β x*M.ψ x≤1 := by
    calc M.β x*M.ψ x ≤ 1*1 :=
          mul_le_mul (M.β_le_one x) (M.ψ_le_one x) (M.ψ_nonneg x) zero_le_one
      _ = 1 := one_mul 1
  have hB0 : 0≤M.β' x*M.ψ' x := mul_nonneg (M.β'_nonneg x) (M.ψ'_nonneg x)
  have hAne : M.β x*M.ψ x≠0 → M.β' x*M.ψ' x = 1 := by
    intro hA
    rcases mul_ne_zero_iff.1 hA with ⟨hβ,hψ⟩
    rw [M.β'_eq_one_of_β_ne_zero hβ, M.ψ'_eq_one_of_ψ_ne_zero hψ]
    exact one_mul 1
  have hlam0 : 0<M.lam := pos_of_mul_pos_right (by linarith [hlam]) hνη.le
  have hκ1 : 1≤(2*‖nativeTransverseZeta F hq M.c₂ x‖^2+2*M.ν)/
      (‖nativeTransverseZeta F hq M.c₂ x‖^2+2*M.ν) := one_le_kappa (sq_nonneg _) M.hν
  have hv0 : 0≤‖posPart (D.chart q hq).hk y‖^2 := by positivity
  have hu0 : 0<‖negPart (D.chart q hq).hk y‖^2 := by linarith
  have hN : ModelField.theta (D.chart q hq).r₀ y *
      (‖negPart (D.chart q hq).hk y‖^2 + ‖posPart (D.chart q hq).hk y‖^2) ≤ 1 := by
    have h := theta_mul_morseNorm_sq_le (D.chart q hq).hr₀ y
    rwa [morseNorm_sq_eq_negPart_add_posPart (D.chart q hq).hk] at h
  have hcore := coefficient_core_ne_zero (θ := ModelField.theta (D.chart q hq).r₀ y)
    (A := M.β x*M.ψ x) (B := M.β' x*M.ψ' x) (lam := M.lam)
    (κ := (2*‖nativeTransverseZeta F hq M.c₂ x‖^2+2*M.ν)/
      (‖nativeTransverseZeta F hq M.c₂ x‖^2+2*M.ν))
    (u := ‖negPart (D.chart q hq).hk y‖^2)
    (v := ‖posPart (D.chart q hq).hk y‖^2) (d := M.ν-M.η)
    hθ hA0 hA1 hB0 hAne hlam0 hκ1 hνη hlam hv0 hu0 hu hN
  simpa only [qPositiveCoefficient, x] using hcore

/-- Exact DS189 target: the literal positive-coordinate coefficient on the
actual canonical middle field never vanishes on the actual oriented middle
tube.  This is only the numerical coefficient producer; qZ calculus, CP2/CP3
and whole-field nonzero statements remain separate. -/
theorem nativeQPositiveCoefficientTarget_proof [_instT2 : T2Space P] :
    nativeQPositiveCoefficientTarget (P := P) (U := U) (g := g) (a := a) (b := b) := by
  intro p q D F hp hq hg ε hε hchart hlt C
  dsimp only
  intro y hy hx
  change qPositiveCoefficient (C.middleParameters hg hε hchart hlt) y ≠ 0
  have hνη : 0<(C.middleParameters hg hε hchart hlt).ν-
      (C.middleParameters hg hε hchart hlt).η :=
    C.middleParameters_nu_sub_eta_pos hg hε hchart hlt
  have hlam : 1<(C.middleParameters hg hε hchart hlt).lam*
      ((C.middleParameters hg hε hchart hlt).ν-(C.middleParameters hg hε hchart hlt).η) := by
    have hb := C.middleParameters_lam_bound hg hε hchart hlt
    have hm := mul_lt_mul_of_pos_right hb hνη
    rwa [one_div, inv_mul_cancel₀ hνη.ne'] at hm
  have hyrm : morseNorm 5 y < D.rm q hq := by
    apply lt_of_pow_lt_pow_left₀ 2 (D.rm_pos q hq).le
    have h8 := (hchart q hq).2
    nlinarith [hε]
  have hu := negPart_sq_gt_posPart_sq_add (C.middleParameters hg hε hchart hlt) hνη hyrm hx
  exact qPositiveCoefficient_ne_zero_of_actual (C.middleParameters hg hε hchart hlt) hνη hlam hu

end Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveCoefficientTargets
