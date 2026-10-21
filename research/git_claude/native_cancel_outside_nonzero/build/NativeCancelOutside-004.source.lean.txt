import NativeCancelOutsideTarget
import NativePBallNonzero

/-!
# CL-NATIVE-CANCEL-OUTSIDE-NONZERO: the same actual field `S` is nonzero outside both model balls

Packet `554bb359f`, spec `1aaf42f24`. This is the native port of reference
`stable435/.../Cancellation/Setup/CancelField.lean:1961-2003` (`cancellationField_ne_zero_outside`). It works on the
SAME actual `S = V + pPush + qPush + localizedMiddle` from `canonicalFieldParameters`, on the actual native `D`/`F`.

No zero-orbit, axis capture, coefficient or nonzero certificate is an input.

**Actual inputs consumed.**
- The push support `NativeCancelPushTargets.nativeCancelPushTarget_proof` and DS185's
  `NativeCancelSupportTargets.nativeCancelSupportTarget_proof`. Outside the two actual `‖y‖² < 3ε` chart balls,
  both pushes vanish.
- The actual middle coefficients (`NativeMiddleField`) and the canonical `lam_pos`.
- DS184's whole regular band.
- My actual `TransverseField.df_Z` and `Z_eq_zero_iff`.
- My frozen p-ball helper `PBallNonzero.pb_pi_of_zeta_zero` (commit `3d06fd3f0`), imported and not copied. It gives
  `ζ = 0 ⇒ π c₂ x = χ_q u₀` from `w_eq_sheet_ζ`, `sheet_zero` and the SAME `C.cone.data.entry`.

**CP1, the coefficients and the ζ = 0 orbit.**
- `S = 0` in the oriented tube gives `df(S) = 0`. With `df(V) = −1` (`D.unit` on the band) and `df(Z) = 0`, this
  forces `βψ = ½`.
- So `β′ψ′ = 1`, and `λ > 0` forces `Z = 0`.
- Hence `ζ = 0` and `β = 1`, so `ψ = ½`: `x` lies at a fade level.
- `outside_orbit` gives the actual orbit through `χ_p y₀`.

**CP2, buffered axis capture.**
- **p side** (`outside_p_capture`). At `g x ≤ lo₂ = g p + ρB²/2`, `x` is the forward flow of `χ_p(ρB • axis)`, the SAME
  entry orbit (`axis_eq_flow_entry`). So, by the actual index-zero ray, `x = χ_p(l • ρB • axis)` with `0 < l ≤ 1`, and
  `ρB² < 3ε`.
- **q side** (`outside_q_capture`). One of the two actual `q`-arms at level `g q − ε` flows back onto `χ_q u₀`
  (`outside_arm_to_u₀`). Above level `g q − ε`, backward confinement (nonpositive time only) gives
  `x = χ_q z` with `‖z‖² ≤ 2ε`.

**CP3.**
- In the oriented tube, the fade level contradicts CP2: `hi₁ > g q − ε` because `ν + η/4 < ε`.
- Off the tube, `S = V`, and `D.neg` excludes zeros on the closed strip away from `p` and `q`.

The final check proves EXACTLY root's `NativeCancelOutsideTargets.nativeCancelOutsideTarget`, with its explicit
Hausdorff binder.

Not claimed: the ambient combination with the p-ball and q-ball, the 0/1 cancellation, Whitney/DET, a product, or
Poincaré.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.CancelOutside
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets NativeLevelTransitionTargets
open CanonicalCancelConsts CancelBufferCone CancelAxisTube NativeCancelOutsideTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
  {crit : Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
  {p q : CappedCylinder (U:Set P)} (hp : p ∈ crit) (hq : q ∈ crit)

/-! ## CP1: the actual ζ = 0 orbit -/

/-- A point whose actual projection is the selected arm point lies on the SAME actual orbit as `B.entry`. -/
theorem outside_orbit (B : AxisData D F hp hq) {x : CappedCylinder (U:Set P)}
    (hπ : F.π (g q - B.ν) x = (D.chart q hq).χ B.u₀) :
    F.flow (g x - (g p + B.γ)) x = (D.chart p hp).χ B.y₀ := by
  rw [← B.entry, ← hπ]
  unfold RelativeGradientFlow.π
  rw [F.add]
  congr 1
  ring

/-! ## CP2: buffered axis capture -/

/-- **p-side capture.** Below level `lo₂ = g p + ρB²/2`, such a point is the actual index-zero forward flow of
`χ_p(ρB • axis)`, which lies on the SAME entry orbit. So it lies on the actual axis at radius `≤ ρB`. -/
theorem outside_p_capture [T2Space P] (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (B : AxisData D F hp hq)
    {x : CappedCylinder (U:Set P)} (hπ : F.π (g q - B.ν) x = (D.chart q hq).χ B.u₀)
    (hx : g x ≤ g p + B.ρB ^ 2 / 2) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ x = (D.chart p hp).χ (l • (B.ρB • B.axis)) := by
  have hρB : B.ρB ∈ Icc B.ρA B.ρB := ⟨B.base_bounds.1.trans B.base_bounds.2, le_rfl⟩
  have hentry := B.axis_eq_flow_entry hg hρB
  have horb := outside_orbit F hp hq B hπ
  have hx' : x = F.flow (-(g x - (g p + B.γ))) ((D.chart p hp).χ B.y₀) := by
    rw [← horb, F.flow_neg_flow]
  have hy₀ : (D.chart p hp).χ B.y₀ =
      F.flow (-(B.γ - B.ρB ^ 2 / 2)) ((D.chart p hp).χ (B.ρB • B.axis)) := by
    rw [hentry, F.flow_neg_flow]
  rw [hy₀, F.add] at hx'
  have hρrm : morseNorm 5 (B.ρB • B.axis) < D.rm p hp := by
    rw [B.axis_radius_norm hρB]
    exact B.right
  have ht : 0 ≤ -(B.γ - B.ρB ^ 2 / 2) + -(g x - (g p + B.γ)) := by linarith
  obtain ⟨l, hl0, hl1, hl⟩ := IndexZeroFlowRay.native_flow_ray_of_index_zero F hp B.hkp hρrm ht
  exact ⟨l, hl0, hl1, hx'.trans hl⟩

/-- The actual arm transport (internal step of my p-ball `pb_level_le_of_pi`, exported here). One of the two actual
`q`-arms at level `g q − ε` flows back, by time `ν − ε ≤ 0`, exactly onto the selected arm point `χ_q u₀`. -/
theorem outside_arm_to_u₀ [T2Space P] (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hkq : (D.chart q hq).k = 1) {ε ν : ℝ} (hν : 0 < ν) (hνε : ν < ε)
    (hεrm : 2 * ε < D.rm q hq ^ 2) (hab : Icc (g q - ε) (g q - ν) ⊆ Icc a b)
    (havoid : ∀ z, g z ∈ Icc (g q - ε) (g q - ν) → ∀ r hr, z ∉ D.closedSmallBall r hr)
    {u₀ : Fin 5 → ℝ} (hu₀pos : posPart (D.chart q hq).hk u₀ = 0)
    (hu₀sq : morseNorm 5 u₀ ^ 2 = 2 * ν) :
    ∃ A : Fin 5 → ℝ, A ∈ (D.chart q hq).leftModelSphere ε ∧ morseNorm 5 A < D.rm q hq ∧
      F.flow (ν - ε) ((D.chart q hq).χ A) = (D.chart q hq).χ u₀ := by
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
  rcases key with h | h
  · exact ⟨_, hA 0, hArm 0, by rw [hz₀, h]⟩
  · exact ⟨_, hA 1, hArm 1, by rw [hz₁, h]⟩

/-- **q-side capture.** Above level `g q − ε`, a point whose actual projection is the selected arm point lies in the
actual `q`-chart ball `‖z‖² ≤ 2ε`. This uses backward confinement from the actual arm, for nonpositive time only. -/
theorem outside_q_capture [T2Space P] (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hkq : (D.chart q hq).k = 1) {ε ν : ℝ} (hν : 0 < ν) (hνε : ν < ε)
    (hεrm : 2 * ε < D.rm q hq ^ 2) (hab : Icc (g q - ε) (g q - ν) ⊆ Icc a b)
    (havoid : ∀ z, g z ∈ Icc (g q - ε) (g q - ν) → ∀ r hr, z ∉ D.closedSmallBall r hr)
    {u₀ : Fin 5 → ℝ} (hu₀pos : posPart (D.chart q hq).hk u₀ = 0)
    (hu₀sq : morseNorm 5 u₀ ^ 2 = 2 * ν) {x : CappedCylinder (U:Set P)}
    (hπ : F.π (g q - ν) x = (D.chart q hq).χ u₀) (hgt : g q - ε < g x) :
    ∃ z : Fin 5 → ℝ, morseNorm 5 z ^ 2 ≤ 2 * ε ∧ x = (D.chart q hq).χ z := by
  obtain ⟨A, hAs, hArmA, hAflow⟩ :=
    outside_arm_to_u₀ F hq hg hkq hν hνε hεrm hab havoid hu₀pos hu₀sq
  have hx : x = F.flow (-(g x - (g q - ν))) ((D.chart q hq).χ u₀) := by
    rw [← hπ]
    unfold RelativeGradientFlow.π
    rw [F.flow_neg_flow]
  rw [← hAflow, F.add] at hx
  have hmem := F.flow_mem_of_posPart_eq_zero hq hArmA hAs.1
    (show ν - ε + -(g x - (g q - ν)) ≤ 0 by linarith)
  rw [← hx] at hmem
  obtain ⟨z, ⟨hzA, -⟩, hzx⟩ := hmem
  refine ⟨z, ?_, hzx.symm⟩
  have h1 := (D.chart q hq).morseNorm_sq_of_mem_leftModelSphere hAs
  have h2 := pow_le_pow_left₀ (ModelField.morseNorm_nonneg z) hzA 2
  linarith

end Poincare4D.NativeRelativeCriticalSwap.CancelOutside

namespace Poincare4D.NativeRelativeCriticalSwap.CancelOutside
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets NativeLevelTransitionTargets
open CanonicalCancelConsts CancelBufferCone CancelAxisTube NativeCancelOutsideTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold' : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-! ## CP3: the same actual `S` outside both model balls -/

/-- **The same actual field `S` is nonzero outside both actual model balls** (native port of reference
`cancellationField_ne_zero_outside`). It proves EXACTLY root's
`NativeCancelOutsideTargets.nativeCancelOutsideTarget`, with the target's explicit Hausdorff binder. -/
theorem nativeCancelOutsideTarget_holds [T2Space P] :
    nativeCancelOutsideTarget (P := P) (U := U) (g := g) (a := a) (b := b) := by
  unfold nativeCancelOutsideTarget
  intro p q D F hp hq hg ε hε hchart hlt C k x hxab hxp hxq
  -- 0. DS184's actual buffers on the SAME `D`/`F`/`g`/`ε`, tied to `C` by its canonical equations
  have hBuf := CancellationBufferTargets.nativeCancellationBuffers D F hg hp hq hε hchart hlt
  dsimp only at hBuf
  obtain ⟨heps₁, heps₂, -, hη0, hηl, hηr, hlevl, hlevr, hstl, hstr, -, -, -, -, -, havoid, -, -⟩ := hBuf
  have hηe : bufferEta D hp hq ε = min (((D.chart p hp).r₀ ^ 2 / 2 + ε) / 2 - (D.chart p hp).r₀ ^ 2 / 2)
      (((D.chart q hq).r₀ ^ 2 / 2 + ε) / 2 - (D.chart q hq).r₀ ^ 2 / 2) / 2 := rfl
  have hγe : C.cone.data.γ = ((D.chart p hp).r₀ ^ 2 / 2 + ε) / 2 := C.cone.gamma_eq
  have hνe : C.cone.data.ν = ((D.chart q hq).r₀ ^ 2 / 2 + ε) / 2 := C.cone.nu_eq
  rw [← hηe] at hη0 hηl hηr hlevl hlevr hstl hstr havoid
  rw [← hγe] at heps₁ hηl hlevl hstl havoid
  rw [← hνe] at heps₂ hηr hlevr hstr havoid
  have hlo : C.cone.data.lo = g p + C.cone.data.γ - bufferEta D hp hq ε := by
    rw [C.cone.lo_eq, C.cone.gamma_eq]
  have hhi : C.cone.data.hi = g q - C.cone.data.ν + bufferEta D hp hq ε := by
    rw [C.cone.hi_eq, C.cone.nu_eq]
  have hrq2 := (hchart q hq).1
  have hrp2 := (hchart p hp).1
  have hrmq := (hchart q hq).2
  have hγε : C.cone.data.γ < ε := heps₁.2.1
  have hνε : C.cone.data.ν < ε := heps₂.2.1
  have hν0 : 0 < C.cone.data.ν := C.cone.data.hν
  -- 1. both actual pushes vanish outside the two balls (actual push support and DS185's support bound)
  have S := NativeCancelSupportTargets.nativeCancelSupportTarget_proof (P := P) (U := U) (g := g) (a := a)
    (b := b) (p := p) (q := q)
  specialize S D F hg hp hq k.hkp k.middle.hkq hε hchart hlt
  dsimp only at S
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hK⟩ := S
  have hK' := hK k.middle.δ k.τ k.middle.σ k.e₁ k.middle.hδ k.h4δ k.hτ k.hτ2 k.he₁ k.middle.hσ
  obtain ⟨-, -, hKp, hKq, -⟩ := hK'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hout, -, -, -⟩ :=
    NativeCancelPushTargets.nativeCancelPushTarget_proof D F k.hg hp hq k.hkp k.middle.hkq
      k.hε k.hchart k.hgap k.middle.δ k.τ k.middle.σ k.e₁
      k.middle.hδ k.h4δ k.hτ k.hτ2 k.he₁ k.middle.hσ
  have hbase : k.baseField x = D.V x := by
    refine (hout x ?_).2.2
    rintro (⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩)
    · exact hxp ⟨y, (hKp y hy).1, hyx⟩
    · exact hxq ⟨y, (hKq y hy).2.1, hyx⟩
  have hfield : k.field x = D.V x + k.middle.localizedMiddle x := by
    show k.baseField x + k.middle.localizedMiddle x = _
    rw [hbase]
  -- 2. `x` is neither critical point
  have h0ball : morseNorm 5 (0 : Fin 5 → ℝ) ^ 2 < 3 * ε := by
    rw [(ModelField.morseNorm_eq_zero_iff (0 : Fin 5 → ℝ)).2 rfl, zero_pow two_ne_zero]
    linarith
  have hxp' : x ≠ p := fun h => hxp (by rw [h]; exact ⟨0, h0ball, (D.chart p hp).hχ0⟩)
  have hxq' : x ≠ q := fun h => hxq (by rw [h]; exact ⟨0, h0ball, (D.chart q hq).hχ0⟩)
  have hxc : x ∉ ({p, q} : Finset (CappedCylinder (U:Set P))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hxp', hxq'⟩
  rw [hfield]
  by_cases hT : x ∈ k.middle.orientedTube
  · -- the actual oriented tube
    rw [k.middle.localizedMiddle_of_mem hT]
    intro h0
    unfold NativeMiddleField.Parameters.middle at h0
    have hc₂lh : k.middle.c₂ ∈ Ioo (k.middle.c₁ - k.middle.η) (k.middle.c₂ + k.middle.η) :=
      ⟨by linarith [k.middle.hc, k.middle.hη], by linarith [k.middle.hη]⟩
    have hVu : dfV fiveModel g D.V x = -1 := D.unit x hxab fun r hr hm =>
      TransverseField.band_not_mem_closedSmallBall F k.middle.hreg hT.1.1 r hr
        (D.smallBall_subset_closedSmallBall r hr hm)
    have hZ0 : dfV fiveModel g (nativeTransverseField F hq k.middle.c₂ k.middle.ν) x = 0 :=
      TransverseField.df_Z F hq hg k.middle.hν k.middle.hc₂ k.middle.hreg k.middle.hc₂ab hc₂lh hT.1
    -- CP1: `df(S) = 0` forces `βψ = 1/2`, hence `β'ψ' = 1`, `Z = 0`, `ζ = 0`, `β = 1`, `ψ = 1/2`
    have hdf := congrArg (dfL fiveModel g x) h0
    rw [map_add, map_add, map_smul, map_smul, map_neg, map_zero, dfL_apply, dfL_apply, hVu, hZ0] at hdf
    simp only [smul_eq_mul, mul_zero, add_zero, mul_one, neg_neg] at hdf
    have hC12 : k.middle.β x * k.middle.ψ x = 1 / 2 := by linarith
    have hβ0 : k.middle.β x ≠ 0 := fun h => by rw [h, zero_mul] at hC12; norm_num at hC12
    have hψ0 : k.middle.ψ x ≠ 0 := fun h => by rw [h, mul_zero] at hC12; norm_num at hC12
    have hβ' := k.middle.β'_eq_one_of_β_ne_zero hβ0
    have hψ' := k.middle.ψ'_eq_one_of_ψ_ne_zero hψ0
    have hlam : 0 < k.middle.lam := C.middleParameters_lam_pos hg hε hchart hlt
    rw [hC12, hβ', hψ'] at h0
    have hZ : nativeTransverseField F hq k.middle.c₂ k.middle.ν x = 0 := by
      rw [show (2:ℝ) * (1 / 2) = 1 by norm_num, one_smul, mul_one, mul_one, add_neg_cancel_left] at h0
      exact (smul_eq_zero.1 h0).resolve_left (by positivity)
    have hζ : nativeTransverseZeta F hq k.middle.c₂ x = 0 :=
      (TransverseField.Z_eq_zero_iff F hq hg k.middle.hν k.middle.hc₂ k.middle.hreg k.middle.hc₂ab hc₂lh
        hT.1).1 hZ
    have hβ1 : k.middle.β x = 1 := by
      unfold NativeMiddleField.Parameters.β NativeMiddleField.Parameters.ζ
      rw [hζ, norm_zero]
      exact CancelModel.cut_eq_one k.middle.δ_sq_lt_two (by nlinarith [sq_nonneg k.middle.δ])
    have hψ12 : k.middle.ψ x = 1 / 2 := by rw [hβ1, one_mul] at hC12; exact hC12
    have hfade : g x < k.middle.lo₂ ∨ k.middle.hi₁ < g x := by
      by_contra hcon
      push Not at hcon
      have h1 : k.middle.ψ x = 1 :=
        CancelModel.plateau_eq_one k.middle.lo₁_lt_lo₂ k.middle.hi₁_lt_hi₂ hcon.1 hcon.2
      rw [hψ12] at h1
      norm_num at h1
    -- the same oriented tube of `C.cone.data`, and its actual projection to the selected arm point
    have hT' : x ∈ C.cone.data.orientedTube C.cone.σ := by
      unfold AxisData.orientedTube
      rw [hlo, hhi]
      exact hT
    have hreg' : g ⁻¹' Ioo C.cone.data.lo C.cone.data.hi ⊆ F.regularFlowDomain (g q - C.cone.data.ν) := by
      rw [hlo, hhi]
      exact k.middle.hreg
    have hπ := PBallNonzero.pb_pi_of_zeta_zero F hp hq hg C.cone.data C.cone.sigma_forward hreg'
      k.middle.hc₂ab hT' hζ
    -- CP2: either fade end is captured by a model ball
    rcases hfade with hlt2 | hgt1
    · have hρBsq : C.cone.data.ρB ^ 2 = 2 * C.cone.data.γ + bufferEta D hp hq ε / 2 := by
        have : C.cone.data.ρB = Real.sqrt (2 * C.cone.data.γ + bufferEta D hp hq ε / 2) := by
          rw [C.cone.rhoB_eq, C.cone.gamma_eq]; rfl
        rw [this, Real.sq_sqrt (by linarith)]
      have hlo₂ : g x < g p + C.cone.data.γ + bufferEta D hp hq ε / 4 := hlt2
      obtain ⟨l, hl0, hl1, hxl⟩ := outside_p_capture F hp hq hg C.cone.data hπ (by rw [hρBsq]; linarith)
      apply hxp
      refine ⟨l • (C.cone.data.ρB • C.cone.data.axis), ?_, hxl.symm⟩
      have hρB : C.cone.data.ρB ∈ Icc C.cone.data.ρA C.cone.data.ρB :=
        ⟨C.cone.data.base_bounds.1.trans C.cone.data.base_bounds.2, le_rfl⟩
      have hρB0 : 0 < C.cone.data.ρB := C.cone.data.rhoA_pos.trans_le hρB.1
      show morseNorm 5 (l • (C.cone.data.ρB • C.cone.data.axis)) ^ 2 < 3 * ε
      rw [CancelHdB.morseNorm_smul_pos hl0, C.cone.data.axis_radius_norm hρB]
      have h1 : l * C.cone.data.ρB ≤ C.cone.data.ρB := by nlinarith
      have h2 : (l * C.cone.data.ρB) ^ 2 ≤ C.cone.data.ρB ^ 2 :=
        pow_le_pow_left₀ (mul_pos hl0 hρB0).le h1 2
      nlinarith [sq_nonneg (D.chart p hp).r₀]
    · have hhi₁ : g q - C.cone.data.ν - bufferEta D hp hq ε / 4 < g x := hgt1
      have hab : Icc (g q - ε) (g q - C.cone.data.ν) ⊆ Icc a b :=
        fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hav : ∀ z, g z ∈ Icc (g q - ε) (g q - C.cone.data.ν) → ∀ r hr, z ∉ D.closedSmallBall r hr :=
        fun z hz r hr => havoid z ⟨by linarith [hz.1], by linarith [hz.2]⟩ r hr
      obtain ⟨z, hz, hxz⟩ := outside_q_capture F hq hg C.cone.data.hkq hν0 hνε (by linarith) hab hav
        C.cone.data.u_pure C.cone.data.u_sq hπ (by linarith)
      exact hxq ⟨z, show morseNorm 5 z ^ 2 < 3 * ε by linarith, hxz.symm⟩
  · -- off the oriented tube, `S = V`, and `D.neg` excludes its zeros away from `p`, `q`
    rw [k.middle.localizedMiddle_of_notMem hT, add_zero]
    intro hV
    have h1 := D.neg x hxab hxc
    rw [hV] at h1
    simp at h1

end Poincare4D.NativeRelativeCriticalSwap.CancelOutside
