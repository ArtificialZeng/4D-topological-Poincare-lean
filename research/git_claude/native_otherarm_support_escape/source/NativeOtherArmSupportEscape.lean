import NativeOtherArmSupportEscapeTarget

/-!
# CL-NATIVE-OTHERARM-FULL-SUPPORT-ESCAPE: robust opposite-arm escape avoiding the ENTIRE actual carrier

Packet `98df8e78b`, setup `34e4143b9`. This is the native counterpart of reference
`stable435/.../Cancellation/Flow/CancelGoodExists.lean:136-239` (`exists_T₂`, `exists_ρ₁`) together with its
consumer `406-446`. It works on the SAME actual `S` carrier: the actual p-chart support, the actual q-chart support
and the actual closed middle tube.

No closed-tube basin, nonbasin, avoidance, neighbourhood or Good certificate is an input. The width ceiling `r` is an
OUTPUT.

**CP1, the middle carrier.** `r = δ₀` comes from the actual closed-tube basin family of DS193's recovery
`NativeMiddleTubeBasinTargets.nativeMiddleTubeBasinTarget_proof` (`ac28bedf9`), which is imported and not reproved.
For `K.δ' ≤ r`, the SAME `k.middle.carrier` is literally `canonicalClosedMiddleTube C K.δ'`, so it lies in the p
basin. My CP0 (`555d90d8a`) puts the opposite arm outside that basin, and flow invariance excludes the middle carrier
at every time.

**CP2, the push carriers.**
- `pK ⊆ {‖y‖ ≤ ρB}` with `ρB < rm` (DS185's raw radii), so `χ_p '' pK` lies in the CLOSED p-model ball. My CP1
  avoidance excludes it.
- On the actual q support domain, the normal form, `uq² ≤ uB²` and `uB² < 2ε` give `g > g q − ε` strictly. The
  opposite orbit starts at `g q − ε` and `g` is antitone along it, so it never meets `χ_q '' qK`.

**CP3, robust avoidance.**
- `k.carrier` is closed by the existing `isClosed_carrier`.
- The finite exit `T₂` and joint flow continuity on the compact `Icc 0 T₂` give an open neighbourhood of the opposite
  arm.
- `robust_sheet_of_avoid` then gives `ρ₁`. It is my earlier opposite-sheet mechanism, generalized from the closed p
  ball to an arbitrary closed avoided set: the actual `transitionSheet ε (armPt ε (i+1))`, continuous and uniquely
  reconstructing each point from the 1-D sign, together with the product bound.

Not claimed: Good itself, escape of the new field, cancellation, Whitney/DET, a product or Freedman.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.OtherArmSupportEscape
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeLevelTransitionTargets CancelBufferCone CancelAxisTube NativeOtherArmEscapeTargets
open CanonicalCancelConsts NativeFullCancelConstsTargets NativeCancelOutsideTargets
open NativeOtherArmSupportEscapeTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {p q : CappedCylinder (U:Set P)}

/-- **Opposite-sheet robustness for an arbitrary closed avoided set.** This is my earlier other-arm CP2 mechanism
(`555d90d8a`), stated for any closed `Z`. If the actual opposite-arm segment over `Icc 0 T₂` avoids `Z` and exits at
`T₂`, a uniform `ρ₁` makes every opposite ε-sheet point do the same. -/
theorem robust_sheet_of_avoid [T2Space P] (D : GradientLikeStrip fiveModel g a b {p,q})
    (F : RelativeGradientFlow D) (hp : p ∈ ({p,q} : Finset (CappedCylinder (U:Set P))))
    (hq : q ∈ ({p,q} : Finset (CappedCylinder (U:Set P)))) (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {ε : ℝ} (hε : 0 < ε) (hchart : ∀ r hr, (D.chart r hr).r₀^2 < 2*ε ∧ 8*ε < D.rm r hr^2)
    (C : CanonicalBufferCone D F hp hq ε) {Z : Set (CappedCylinder (U:Set P))} (hZ : IsClosed Z)
    {T₂ : ℝ} (havoid : ∀ s ∈ Icc 0 T₂, F.flow s (otherArmPoint D F hp hq C) ∉ Z)
    (hexit : g (F.flow T₂ (otherArmPoint D F hp hq C)) < a) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ ^ 2 ≤ ε ∧ ∀ y : Fin 5 → ℝ,
      morseNormalForm (D.chart q hq).hk (g q) y = g q - ε →
      C.σ * CancelModel.uq (D.chart q hq).hk C.data.hkq y < 0 →
      4 * (‖negPart (D.chart q hq).hk y‖ ^ 2 * ‖posPart (D.chart q hq).hk y‖ ^ 2) ≤ ρ₁ ^ 4 →
      (∀ s ∈ Icc 0 T₂, F.flow s ((D.chart q hq).χ y) ∉ Z) ∧ g (F.flow T₂ ((D.chart q hq).χ y)) < a := by
  set z := otherArmPoint D F hp hq C with hz
  set A := NativeBridgeArmGeometry.armPt (D.chart q hq) C.data.hkq ε (C.arm_index + 1) with hA
  have hAs : A ∈ (D.chart q hq).leftModelSphere ε :=
    NativeBridgeArmGeometry.armPt_mem_leftModelSphere (D.chart q hq) C.data.hkq hε.le _
  have hApos : posPart (D.chart q hq).hk A = 0 := hAs.1
  have hAsq : morseNorm 5 A ^ 2 = 2 * ε := (D.chart q hq).morseNorm_sq_of_mem_leftModelSphere hAs
  have hrmq0 := D.rm_pos q hq
  have hArm : morseNorm 5 A < D.rm q hq :=
    (pow_lt_pow_iff_left₀ (ModelField.morseNorm_nonneg _) hrmq0.le two_ne_zero).1
      (by linarith [(hchart q hq).2])
  set N : Set (CappedCylinder (U:Set P)) :=
    {x | (∀ s ∈ Icc 0 T₂, F.flow s x ∉ Z) ∧ g (F.flow T₂ x) < a} with hN
  have hN₁ : ∀ᶠ x in 𝓝 z, ∀ s ∈ Icc 0 T₂, F.flow s x ∉ Z := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := z)
      (P := fun x s => F.flow s x ∉ Z) fun s hs => ?_
    have hopen : IsOpen {w : CappedCylinder (U:Set P) × ℝ | F.flow w.2 w.1 ∉ Z} :=
      hZ.isOpen_compl.preimage (F.smooth.continuous.comp (continuous_snd.prodMk continuous_fst))
    exact hopen.mem_nhds (havoid s hs)
  have hN₂ : ∀ᶠ x in 𝓝 z, g (F.flow T₂ x) < a :=
    (isOpen_lt (hg.continuous.comp (F.continuous_flow T₂)) continuous_const).mem_nhds hexit
  have hNz : N ∈ 𝓝 z := hN₁.and hN₂
  have hS0 : transitionSheet (D:=D) hq ε A 0 = A := LevelTransition.sheet_zero hq hε hApos
  have hAsrc : A ∈ (D.chart q hq).χ.source := (D.chart q hq).hsrc A (hArm.le.trans (D.hrm q hq).2)
  have hcontS : ContinuousAt (fun v => (D.chart q hq).χ (transitionSheet (D:=D) hq ε A v)) 0 := by
    refine ContinuousAt.comp (f := transitionSheet (D:=D) hq ε A) ?_
      (LevelTransition.contDiff_sheet (D := D) hq hε A).continuous.continuousAt
    rw [hS0]
    exact (D.chart q hq).χ.continuousAt hAsrc
  have hpre : (fun v => (D.chart q hq).χ (transitionSheet (D:=D) hq ε A v)) ⁻¹' N ∈
      𝓝 (0 : EuclideanSpace ℝ (Fin (5 - (D.chart q hq).k))) := by
    refine hcontS.preimage_mem_nhds ?_
    show N ∈ 𝓝 ((D.chart q hq).χ (transitionSheet (D:=D) hq ε A 0))
    rw [hS0]
    exact hNz
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 hpre
  have hρ₁0 : 0 < min r (Real.sqrt ε) := lt_min hr (Real.sqrt_pos.2 hε)
  have hρ₁r : min r (Real.sqrt ε) ≤ r := min_le_left _ _
  have hρ₁ε : min r (Real.sqrt ε) ^ 2 ≤ ε := by
    have h1 : min r (Real.sqrt ε) ≤ Real.sqrt ε := min_le_right _ _
    have h2 := Real.sq_sqrt hε.le
    nlinarith [Real.sqrt_nonneg ε]
  refine ⟨min r (Real.sqrt ε), hρ₁0, hρ₁ε, ?_⟩
  intro y hnf hu hprod
  set ρ₁ := min r (Real.sqrt ε) with hρ₁
  have hneg : ‖negPart (D.chart q hq).hk y‖ ^ 2 = 2 * ε + ‖posPart (D.chart q hq).hk y‖ ^ 2 := by
    rw [morseNormalForm_split] at hnf
    linarith
  have hv : ‖posPart (D.chart q hq).hk y‖ ^ 2 ≤ ρ₁ ^ 2 / 8 := by
    rw [hneg] at hprod
    have h1 : ρ₁ ^ 4 = ρ₁ ^ 2 * ρ₁ ^ 2 := by ring
    rw [h1] at hprod
    have h2 : ρ₁ ^ 2 * ρ₁ ^ 2 ≤ ρ₁ ^ 2 * ε := mul_le_mul_of_nonneg_left hρ₁ε (sq_nonneg _)
    nlinarith [sq_nonneg ‖posPart (D.chart q hq).hk y‖]
  have hvr : posPart (D.chart q hq).hk y ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin (5 - (D.chart q hq).k))) r := by
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖posPart (D.chart q hq).hk y‖ ^ 2 < ρ₁ ^ 2 := by nlinarith
    exact ((pow_lt_pow_iff_left₀ (norm_nonneg _) hρ₁0.le two_ne_zero).1 h1).trans_le hρ₁r
  have hyS : y = transitionSheet (D:=D) hq ε A (posPart (D.chart q hq).hk y) := by
    apply LevelTransition.eq_of_parts hq
    · set i₀ : Fin (D.chart q hq).k := ⟨0, by have := C.data.hkq; omega⟩ with hi₀
      have hi : ∀ i : Fin (D.chart q hq).k, i = i₀ := fun i => Fin.ext (by
        have := i.isLt
        have := C.data.hkq
        simp only [hi₀]
        omega)
      have hone : ∀ w : EuclideanSpace ℝ (Fin (D.chart q hq).k), ‖w‖ ^ 2 = w i₀ ^ 2 := by
        intro w
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Fintype.sum_eq_single i₀ fun i hne => absurd (hi i) hne
      have hns := LevelTransition.normSq_negPart_sheet hq hε hApos hAsq (posPart (D.chart q hq).hk y)
      rw [hone] at hneg hns
      set Y := negPart (D.chart q hq).hk y i₀ with hY
      set S := negPart (D.chart q hq).hk (transitionSheet (D:=D) hq ε A (posPart (D.chart q hq).hk y)) i₀
        with hS
      have hYS : Y ^ 2 = S ^ 2 := by linarith
      have hσY : C.σ * Y < 0 := hu
      have hcpos : 0 < Real.sqrt (2 * ε + ‖posPart (D.chart q hq).hk y‖ ^ 2) / Real.sqrt (2 * ε) :=
        div_pos (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by positivity))
      have hSeq : S = Real.sqrt (2 * ε + ‖posPart (D.chart q hq).hk y‖ ^ 2) / Real.sqrt (2 * ε) *
          negPart (D.chart q hq).hk A i₀ := by
        rw [hS, LevelTransition.negPart_sheet, PiLp.smul_apply, smul_eq_mul]
      have hσA : C.σ * negPart (D.chart q hq).hk A i₀ < 0 := by
        have hsq := Real.sqrt_pos.2 (show (0:ℝ) < 2 * ε by linarith)
        have hcoord : negPart (D.chart q hq).hk A i₀ =
            (if C.arm_index + 1 = 0 then 1 else -1) * Real.sqrt (2 * ε) :=
          GoodPairScale.armPt_negPart_coord (D.chart q hq) C.data.hkq ε (C.arm_index + 1)
        rw [hcoord, C.sigma_eq]
        rcases OtherArmEscape.fin2_zero_or_one C.arm_index with h | h <;> simp [h] <;> linarith
      have hσS : C.σ * S < 0 := by
        rw [hSeq]
        calc C.σ * (Real.sqrt (2 * ε + ‖posPart (D.chart q hq).hk y‖ ^ 2) / Real.sqrt (2 * ε) *
              negPart (D.chart q hq).hk A i₀)
            = Real.sqrt (2 * ε + ‖posPart (D.chart q hq).hk y‖ ^ 2) / Real.sqrt (2 * ε) *
              (C.σ * negPart (D.chart q hq).hk A i₀) := by ring
          _ < 0 := mul_neg_of_pos_of_neg hcpos hσA
      have hYeqS : Y = S := by
        have hprod' : (Y - S) * (Y + S) = 0 := by ring_nf; linarith
        rcases mul_eq_zero.1 hprod' with h | h
        · linarith
        · exfalso
          have : C.σ * Y = -(C.σ * S) := by rw [show Y = -S by linarith]; ring
          linarith
      ext i
      rw [hi i]
      exact hYeqS
    · rw [LevelTransition.posPart_sheet]
  have hyN : (D.chart q hq).χ (transitionSheet (D:=D) hq ε A (posPart (D.chart q hq).hk y)) ∈ N := hrN hvr
  rw [← hyS] at hyN
  exact hyN

/-- **The same-`C` opposite original ε-arm avoids the ENTIRE actual carrier robustly** for every full-constants record
narrower than the produced ceiling. It proves EXACTLY root's
`NativeOtherArmSupportEscapeTargets.nativeOtherArmSupportEscapeTarget`, with the explicit Hausdorff binder. -/
theorem nativeOtherArmSupportEscapeTarget_holds [T2Space P] :
    nativeOtherArmSupportEscapeTarget (P := P) (U := U) (g := g) (a := a) (b := b) := by
  unfold nativeOtherArmSupportEscapeTarget
  intro p q D F hp hq hg ε hε hgood hchart hlt C
  -- CP1: the honest width ceiling from the actual closed-tube basin family (DS193 recovery)
  obtain ⟨δ₀, hδ₀, -, -, hsub⟩ :=
    NativeMiddleTubeBasinTargets.nativeMiddleTubeBasinTarget_proof D F hg hp hq hε hchart hlt C
  refine ⟨δ₀, hδ₀, fun K hK => ?_⟩
  intro CC k
  -- the opposite arm: nonbasin, antitone, closed-p-ball avoidance, finite strict exit (my CP0/CP1)
  obtain ⟨hnb, hanti, hpball, T₂, hT₂, hT₂a⟩ := OtherArmEscape.nativeOtherArmFiniteEscapeTarget_holds
    (P := P) (U := U) (g := g) (a := a) (b := b) (p := p) (q := q) D F hp hq hg hε hgood hchart hlt C
  have hmid : k.middle.carrier ⊆ F.indexZeroBasin p hp := hsub K.δ' K.hδ' hK
  -- CP2: the actual push carriers
  have S := NativeCancelSupportTargets.nativeCancelSupportTarget_proof (P := P) (U := U) (g := g) (a := a)
    (b := b) (p := p) (q := q)
  specialize S D F hg hp hq k.hkp k.middle.hkq hε hchart hlt
  dsimp only at S
  obtain ⟨-, -, -, -, -, -, -, -, ⟨-, -, -, -, hρBrm, -⟩, ⟨-, -, -, huB2, -, -⟩, -, -, -, -, -, -, hK'⟩ := S
  obtain ⟨-, -, hKp, hKq, -⟩ := hK' k.middle.δ k.τ k.middle.σ k.e₁ k.middle.hδ k.h4δ k.hτ k.hτ2 k.he₁ k.middle.hσ
  have hρBrm' : k.ρB < D.rm p hp := hρBrm
  have huB2' : k.uB ^ 2 < 2 * ε := huB2
  have hpK : ∀ y ∈ k.pK, (D.chart p hp).χ y ∈ closedPModelBall D hp := fun y hy =>
    ⟨y, (show morseNorm 5 y ≤ D.rm p hp from (hy.1 : morseNorm 5 y ≤ k.ρB).trans hρBrm'.le), rfl⟩
  have hqK : ∀ y ∈ k.qK, g q - ε < g ((D.chart q hq).χ y) := by
    intro y hy
    have hyR : morseNorm 5 y ≤ (D.chart q hq).R := (hKq y hy).2.2.2
    have hnf := (D.chart q hq).hnorm y hyR
    rw [morseNormalForm_split] at hnf
    set i₀ : Fin (D.chart q hq).k := ⟨0, by have := C.data.hkq; omega⟩ with hi₀
    have hi : ∀ i : Fin (D.chart q hq).k, i = i₀ := fun i => Fin.ext (by
      have := i.isLt
      have := C.data.hkq
      simp only [hi₀]
      omega)
    have hone : ‖negPart (D.chart q hq).hk y‖ ^ 2 =
        NativeCancelSupportTargets.supportUq (D.chart q hq).hk k.middle.hkq y ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Fintype.sum_eq_single i₀ fun i hne => absurd (hi i) hne
    have huq : NativeCancelSupportTargets.supportUq (D.chart q hq).hk k.middle.hkq y ^ 2 ≤ k.uB ^ 2 := hy.1
    nlinarith [sq_nonneg ‖posPart (D.chart q hq).hk y‖]
  -- the opposite orbit starts at level `g q − ε`
  have hR : 2 * ε ≤ (D.chart q hq).R ^ 2 := by
    have h1 := (D.hrm q hq).2
    have h0 := D.rm_pos q hq
    have h2 := mul_le_mul h1 h1 h0.le (h0.le.trans h1)
    nlinarith [(hchart q hq).2]
  have hz : g (otherArmPoint D F hp hq C) = g q - ε :=
    (D.chart q hq).f_chart_of_mem_leftModelSphere hR
      (NativeBridgeArmGeometry.armPt_mem_leftModelSphere (D.chart q hq) C.data.hkq hε.le (C.arm_index + 1))
  -- the whole actual carrier is avoided along the opposite orbit
  have havoid : ∀ s ∈ Icc 0 T₂, F.flow s (otherArmPoint D F hp hq C) ∉ k.carrier := by
    intro s hs hmem
    rcases hmem with (⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩) | hM
    · exact hpball s hs.1 (by rw [← hyx]; exact hpK y hy)
    · have h1 := hqK y hy
      rw [hyx] at h1
      have h2 : g (F.flow s (otherArmPoint D F hp hq C)) ≤ g (F.flow 0 (otherArmPoint D F hp hq C)) :=
        hanti hs.1
      rw [F.flow_zero, hz] at h2
      linarith
    · exact hnb ((F.flow_mem_indexZeroBasin_iff C.data.hkp s).1 (hmid hM))
  -- CP3: robust uniform opposite-sheet avoidance of the closed carrier
  obtain ⟨ρ₁, hρ₁0, hρ₁ε, hρ₁⟩ :=
    robust_sheet_of_avoid D F hp hq hg hε hchart C k.isClosed_carrier havoid hT₂a
  exact ⟨ρ₁, T₂, hρ₁0, hT₂, hρ₁ε, hT₂a, hρ₁⟩

end Poincare4D.NativeRelativeCriticalSwap.OtherArmSupportEscape
