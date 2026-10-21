import NativeBridgeProducer
import NativeModelFlowExits

/-!
# CL-NATIVE-GOODPAIR-SCALE: actual native arm-scale transport, and `nativeGoodPairAt` at every smaller scale

Root dispatch `2dfda8f88`. The consumer is the same-`W` index-0/1 pair isolation / lowering port (reference
`Cancellation/Setup/Isolate.lean`, `goodPair_of_le` line 1268 and `exists_lower_q` 1408ff), which selects a smaller
cancellation scale. This module supplies the native same-actual-flow arm transport that port needs. It is NOT the
isolation or the cancellation itself.

The setting is the original native one: `D : GradientLikeStrip fiveModel g a b crit`, the actual
`F : RelativeGradientFlow D` and `hg`. There is no `Boundaryless`, no old `D.flow`, and no desired-transport input.
The read-only native suppliers are:
- `F.exists_exit_desc` (`NativeModelFlowExits`);
- `F.hasDerivAt_symm_flow_Icc` (`NativeModelFlowConfinement`);
- `NativeBridgeArmGeometry.armPt`, `armPt_mem_leftModelSphere` and `eq_armPt_of_mem_leftModelSphere`;
- `F.flow_mem_indexZeroBasin_iff` (`NativeIndexZeroBasinTube`).

* **`GoodPairScale.armPt_negPart_coord`.** The negative coordinate of the actual native `armPt`, ported from
  reference `Isolate.lean:988`.
* **CP1, `RelativeGradientFlow.exists_native_flow_armPt_eq`.** For `0 < ε' ≤ ε` and `2ε < rm²`, the actual flow
  carries the `ε'`-arm point `i` to the `ε`-arm point with the SAME `i`. This is the native port of reference
  `Isolate.lean:1151-1266`:
  - `F.exists_exit_desc` reaches level `g q − ε` with the orbit confined in the original model ball;
  - the model ODE keeps the positive part zero;
  - the one-dimensional negative coordinate never vanishes, so by the intermediate value theorem it keeps its sign.
* **CP2, `RelativeGradientFlow.nativeGoodPairAt_of_le`.** `F.nativeGoodPairAt ε p q` implies
  `F.nativeGoodPairAt ε' p q`. This uses CP1 for both `i` and `i + 1`, together with the actual flow invariance of
  the original native `indexZeroBasin` (reference `goodPair_of_le`, line 1268).
  - Root's exact definition is preserved: one arm IN and one NOT IN the same native basin.
  - No isolated or cancellable pair is concluded.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit:Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

namespace GoodPairScale

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- The negative coordinate of the actual native arm point (port of reference `Isolate.lean:988`). -/
theorem armPt_negPart_coord {q : CappedCylinder (U:Set P)} (d : MorseNormalChart fiveModel g q) (hk : d.k = 1)
    (ε : ℝ) (i : Fin 2) :
    negPart d.hk (NativeBridgeArmGeometry.armPt d hk ε i) ⟨0, by omega⟩ =
      (if i = 0 then 1 else -1) * Real.sqrt (2 * ε) := by
  unfold NativeBridgeArmGeometry.armPt
  rw [ModelField.negPart_recombine]
  split_ifs <;> simp

end GoodPairScale

namespace RelativeGradientFlow

variable {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)

/-- **CP1: actual native arm-scale transport** (native port of reference `Isolate.lean:1151-1266`). The actual flow
carries the `ε'`-arm point `i` of an index-one critical point to its `ε`-arm point with the SAME `i`. -/
theorem exists_native_flow_armPt_eq (hg : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) {q : CappedCylinder (U:Set P)}
    (hq : q ∈ crit) (hk : (D.chart q hq).k = 1) {ε ε' : ℝ} (hε' : 0 < ε') (hε'ε : ε' ≤ ε)
    (hrm : 2 * ε < D.rm q hq ^ 2) (i : Fin 2) :
    ∃ t : ℝ, 0 ≤ t ∧ F.flow t ((D.chart q hq).χ (NativeBridgeArmGeometry.armPt (D.chart q hq) hk ε' i)) =
      (D.chart q hq).χ (NativeBridgeArmGeometry.armPt (D.chart q hq) hk ε i) := by
  set d := D.chart q hq with hd
  have hε : 0 < ε := hε'.trans_le hε'ε
  set y := NativeBridgeArmGeometry.armPt d hk ε' i with hy
  have hymem : y ∈ d.leftModelSphere ε' := NativeBridgeArmGeometry.armPt_mem_leftModelSphere d hk hε'.le i
  have hyv : posPart d.hk y = 0 := hymem.1
  have hyu : ‖negPart d.hk y‖ ^ 2 = 2 * ε' := hymem.2
  have hu0 : negPart d.hk y ≠ 0 := by
    intro h
    rw [h, norm_zero] at hyu
    linarith
  have hrm0 := D.rm_pos q hq
  have hball : 2 * ε + 2 * ‖posPart d.hk y‖ ^ 2 < D.rm q hq ^ 2 := by
    rw [hyv, norm_zero]; linarith
  have hlevel : g q - ε ≤ morseNormalForm d.hk (g q) y := by
    rw [d.nf_of_mem_leftModelSphere hymem]; linarith
  obtain ⟨t, ht0, hft, hstay, -⟩ := F.exists_exit_desc hg hq hε hball hu0 hlevel
  rw [hyv, norm_zero] at hstay
  set x := d.χ y with hx
  have hSsub : {z : Fin 5 → ℝ | morseNorm 5 z ^ 2 ≤ 2 * ε + 2 * 0 ^ 2} ⊆
      {z | morseNorm 5 z < D.rm q hq} := fun z hz => by
    have hz' : morseNorm 5 z ^ 2 ≤ 2 * ε + 2 * 0 ^ 2 := hz
    exact lt_of_pow_lt_pow_left₀ 2 hrm0.le (by linarith)
  have hODE : ∀ s ∈ Icc 0 t, F.flow s x ∈ d.χ '' {z | morseNorm 5 z < D.rm q hq} :=
    fun s hs => image_mono hSsub (hstay s hs)
  have hγ := F.hasDerivAt_symm_flow_Icc hq hODE
  have hyrm : morseNorm 5 y < D.rm q hq := by
    apply lt_of_pow_lt_pow_left₀ 2 hrm0.le
    rw [morseNorm_sq_eq_negPart_add_posPart d.hk, hyu, hyv, norm_zero]
    linarith
  have hyR : morseNorm 5 y ≤ d.R := hyrm.le.trans (D.hrm q hq).2
  have hγ0 : d.χ.symm (F.flow 0 x) = y := by
    rw [F.flow_zero, hx, d.χ.left_inv (d.hsrc y hyR)]
  set z := d.χ.symm (F.flow t x) with hz
  have htO := hODE t (right_mem_Icc.2 ht0)
  have hzrm : morseNorm 5 z < D.rm q hq :=
    d.symm_mem (d.lt_subset_ball (D.rm_lt_R' q hq).le) htO
  have hzx : d.χ z = F.flow t x := d.symm_image_eq (D.modelBall_subset_image_ball q hq htO)
  have hzv : posPart d.hk z = 0 := by
    have hanti := ModelField.normSq_posPart_antitoneOn d.hk d.hr₀ hγ (left_mem_Icc.2 ht0)
      (right_mem_Icc.2 ht0) ht0
    beta_reduce at hanti
    rw [hγ0, hyv, norm_zero] at hanti
    have h0 : ‖posPart d.hk z‖ = 0 := by nlinarith [norm_nonneg (posPart d.hk z)]
    exact norm_eq_zero.1 h0
  have hzu : ‖negPart d.hk z‖ ^ 2 = 2 * ε := by
    have hfe : g (F.flow t x) = morseNormalForm d.hk (g q) z :=
      d.f_eq_nf_symm (D.modelBall_subset_image_le q hq htO)
    rw [hft, morseNormalForm_split, hzv, norm_zero] at hfe
    linarith
  have hzS : z ∈ d.leftModelSphere ε := ⟨hzv, hzu⟩
  have hi : ∀ j : Fin d.k, j = ⟨0, by omega⟩ := fun j => Fin.ext (by have := j.isLt; omega)
  set u : ℝ → ℝ := fun s => negPart d.hk (d.χ.symm (F.flow s x)) ⟨0, by omega⟩ with hu
  have huc : ContinuousOn u (Icc 0 t) := by
    have h1 : ContinuousOn (fun s => d.χ.symm (F.flow s x)) (Icc 0 t) := by
      refine ContinuousOn.comp (g := d.χ.symm) (d.hχsymm.continuousOn) ?_ ?_
      · exact (F.native_integral x).continuous.continuousOn
      · intro s hs
        exact D.modelBall_subset_image_ball q hq (hODE s hs)
    have h2 : Continuous fun w : Fin 5 → ℝ => negPart d.hk w ⟨0, by omega⟩ :=
      (continuous_apply _).comp ((PiLp.continuous_ofLp (p := 2)
        (β := fun _ : Fin d.k => ℝ)).comp d.continuous_negPart)
    exact h2.comp_continuousOn h1
  have hnz : ∀ s ∈ Icc 0 t, u s ≠ 0 := by
    intro s hs hus
    have hneg : negPart d.hk (d.χ.symm (F.flow s x)) = 0 := by
      ext j
      rw [hi j]
      exact hus
    have hγ' : ∀ s' ∈ Icc s t, HasDerivAt (fun s => d.χ.symm (F.flow s x))
        (ModelField.modelField d.k d.r₀ (d.χ.symm (F.flow s' x))) s' :=
      fun s' hs' => hγ s' ⟨hs.1.trans hs'.1, hs'.2⟩
    have := ModelField.negPart_eq_zero_of_left d.hk d.hr₀ hγ' hneg hs.2 t (right_mem_Icc.2 hs.2)
    rw [← hz] at this
    rw [this, norm_zero] at hzu
    linarith
  have hu0' : u 0 = (if i = 0 then 1 else -1) * Real.sqrt (2 * ε') := by
    change negPart d.hk (d.χ.symm (F.flow 0 x)) ⟨0, by omega⟩ = _
    rw [hγ0]
    exact GoodPairScale.armPt_negPart_coord d hk ε' i
  have hs' : 0 < Real.sqrt (2 * ε') := Real.sqrt_pos.2 (by linarith)
  have hs : 0 < Real.sqrt (2 * ε) := Real.sqrt_pos.2 (by linarith)
  rcases NativeBridgeArmGeometry.eq_armPt_of_mem_leftModelSphere d hk hε hzS with hz0 | hz1
  · have hut : u t = Real.sqrt (2 * ε) := by
      change negPart d.hk z ⟨0, by omega⟩ = _
      rw [hz0, GoodPairScale.armPt_negPart_coord d hk ε 0, ite_eq_left rfl, one_mul]
    have hi0 : i = 0 := by
      by_contra hi
      have hi1 : i = 1 := by fin_cases i <;> first | rfl | exact absurd rfl hi
      have hu0neg : u 0 < 0 := by
        rw [hu0', hi1, ite_eq_right (by decide), neg_one_mul]
        exact neg_lt_zero.2 hs'
      have hutpos : 0 < u t := by rw [hut]; exact hs
      obtain ⟨s, hsI, hs0⟩ := intermediate_value_Icc ht0 huc ⟨hu0neg.le, hutpos.le⟩
      exact hnz s hsI hs0
    refine ⟨t, ht0, ?_⟩
    rw [← hzx, hz0, hi0]
  · have hut : u t = -Real.sqrt (2 * ε) := by
      change negPart d.hk z ⟨0, by omega⟩ = _
      rw [hz1, GoodPairScale.armPt_negPart_coord d hk ε 1, ite_eq_right (by decide), neg_one_mul]
    have hi1 : i = 1 := by
      by_contra hi
      have hi0 : i = 0 := by fin_cases i <;> first | rfl | exact absurd rfl hi
      have hu0pos : 0 < u 0 := by
        rw [hu0', hi0, ite_eq_left rfl, one_mul]
        exact hs'
      have hutneg : u t < 0 := by rw [hut]; exact neg_lt_zero.2 hs
      obtain ⟨s, hsI, hs0⟩ := intermediate_value_Icc' ht0 huc ⟨hutneg.le, hu0pos.le⟩
      exact hnz s hsI hs0
    refine ⟨t, ht0, ?_⟩
    rw [← hzx, hz1, hi1]

/-- **CP2: `nativeGoodPairAt` at every smaller scale** (native port of reference `Isolate.lean:1268`, `goodPair_of_le`).
Root's EXACT definition is preserved, including one arm IN and one arm NOT IN the same original native
`indexZeroBasin`. -/
theorem nativeGoodPairAt_of_le (hg : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) {ε ε' : ℝ} (hε' : 0 < ε') (hε'ε : ε' ≤ ε)
    {p q : CappedCylinder (U:Set P)} {hp : p ∈ crit} {hq : q ∈ crit}
    (hrm : 2 * ε < D.rm q hq ^ 2) (hgood : F.nativeGoodPairAt ε p q hp hq) :
    F.nativeGoodPairAt ε' p q hp hq := by
  obtain ⟨hkp, hk, i, hi, hi'⟩ := hgood
  refine ⟨hkp, hk, i, ?_, ?_⟩
  · obtain ⟨t, -, ht⟩ := F.exists_native_flow_armPt_eq hg hq hk hε' hε'ε hrm i
    rw [← F.flow_mem_indexZeroBasin_iff hkp t, ht]
    exact hi
  · obtain ⟨t, -, ht⟩ := F.exists_native_flow_armPt_eq hg hq hk hε' hε'ε hrm (i + 1)
    rw [← F.flow_mem_indexZeroBasin_iff hkp t, ht]
    exact hi'

end RelativeGradientFlow

end Poincare4D.NativeRelativeCriticalSwap
