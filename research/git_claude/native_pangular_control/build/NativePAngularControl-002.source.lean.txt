import NativePAngularControlTarget
import NativeLevelTransition

/-!
# CL-NATIVE-PANGULAR-CONTROL: actual p-side reversal weight control

Native successor of reference `CancelFlow.lean:1246–1285` (`exists_ρs`) and `1620–1649`
(`pReversalWeight_le_of_mem_pInnerAngularRegion`), on the SAME original bounded `W`, the SAME
canonical cone `C`, the SAME already-Good full constants `K` and the literal assembled-field parameters
`k = GoodCancelConsts.parameters C K …`.

* `ρs`: the canonical equalities `C.rhoA_eq`/`C.rhoB_eq` give `ρA² = 2·lowerEps − η/2 < ρB² = 2·lowerEps + η/2`
  with `η = bufferEta > 0`; continuity of the existing `CancelModel.cut` at `ρA²` (value `1`) yields
  `ρA ≤ ρs < ρB` with `ψp ≥ 9/10` on `N ≤ ρs`.
* inner branch `N(y) ≤ ρs`: the actual index-zero level `g(χ_p y) = g p + N²/2`
  (`LevelTransition.index_zero_level`, valid as `N ≤ ρB < rm ≤ R`), the literal middle plateau levels
  `lo₁ = g p + γ − η/4`, `lo₂ = g p + γ + η/4` (`γ = lowerEps`), so `ρA² = 2(lo₁ − g p)`, `ρB² = 2(lo₂ − g p)`,
  and the raw gap `g p + ρB²/2 ≤ hi₁`; the existing `CancelModel.ψp_add_plateau` gives `ψp + ψ = 1`, hence
  `β ψ ≤ ψ = 1 − ψp ≤ 1/10`.
* annular/angular branch: the actual unrestricted `G.hζmin` forces `‖ζ‖ ≥ 2δ`, so the literal
  `β = cut(δ², (2δ)², ‖ζ‖²) = 0`.
* outside the actual oriented tube the literal weight is `0`.

No ρs, weight bound, chart/plateau identity, compactness, flow or exit certificate is a premise; `G` is
the target's own explicit binder. Not proved here: p-entry, radial-defect differentiation, finite exit,
q-side work, all-points escape, cancellation, a product, DET, Freedman.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.PAngularControl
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

/-- Reference `exists_ρs`: a cutoff radius strictly inside the annulus on whose ball `ψp ≥ 9/10`. -/
theorem exists_ρs_cut {ρa ρb : ℝ} (hρa : 0<ρa) (hab : ρa<ρb) :
    ∃ ρ : ℝ, ρa≤ρ ∧ ρ<ρb ∧
      ∀ y : Fin 5→ℝ, morseNorm 5 y≤ρ → 9/10≤CancelModel.ψp ρa ρb y := by
  have hAB : ρa^2<ρb^2 := by nlinarith
  have hc : ContinuousAt (CancelModel.cut (ρa^2) (ρb^2)) (ρa^2) :=
    (CancelModel.contDiff_cut _ _).continuous.continuousAt
  have h1 : CancelModel.cut (ρa^2) (ρb^2) (ρa^2)=1 := CancelModel.cut_eq_one hAB le_rfl
  have hev : ∀ᶠ t in 𝓝 (ρa^2), 9/10<CancelModel.cut (ρa^2) (ρb^2) t :=
    hc (Ioi_mem_nhds (by rw [h1]; norm_num))
  obtain ⟨w, hw, hball⟩ := Metric.mem_nhds_iff.1 hev
  set w' : ℝ := min (w/2) ((ρb^2-ρa^2)/2) with hw'def
  have hw'0 : 0<w' := lt_min (by positivity) (by linarith)
  have hw'1 : w'≤w/2 := min_le_left _ _
  have hw'2 : w'≤(ρb^2-ρa^2)/2 := min_le_right _ _
  refine ⟨Real.sqrt (ρa^2+w'), ?_, ?_, fun y hy => ?_⟩
  · calc ρa = Real.sqrt (ρa^2) := (Real.sqrt_sq hρa.le).symm
      _ ≤ Real.sqrt (ρa^2+w') := Real.sqrt_le_sqrt (by linarith)
  · calc Real.sqrt (ρa^2+w') < Real.sqrt (ρb^2) := Real.sqrt_lt_sqrt (by positivity) (by linarith)
      _ = ρb := Real.sqrt_sq (hρa.trans hab).le
  · have hy2 : morseNorm 5 y^2≤ρa^2+w' := by
      have := pow_le_pow_left₀ (ModelField.morseNorm_nonneg y) hy 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have hmono := CancelModel.cut_antitone hAB hy2
    have hmem : ρa^2+w'∈Metric.ball (ρa^2) w := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hw'0]
      linarith
    have := hball hmem
    exact le_trans this.le hmono

/-- **CL-NATIVE-PANGULAR-CONTROL.** Actual p-side reversal weight control for the SAME already-Good
full constants: a cutoff radius `ρs ∈ [ρA, ρB)` with `ψp ≥ 9/10` on its ball, and the literal middle
reversal weight `≤ 1/10` on the inner ball and on the angular part of the annulus. -/
theorem nativePAngularControlTarget_holds [T2Space P] :
    PAngularControlTargets.nativePAngularControlTarget
      (P := P) (U := U) (g := g) (a := a) (b := b) := by
  unfold PAngularControlTargets.nativePAngularControlTarget
  intro p q D F hg hp hq ε hε hchart hlt C K G k
  -- canonical radii and buffer facts
  have hη : 0<bufferEta D hp hq ε := GoodWidthNumeric.bufferEta_pos_of_chart hchart
  have hl : lowerEps D hp ε = ((D.chart p hp).r₀^2/2+ε)/2 := rfl
  have hu : upperEps D hq ε = ((D.chart q hq).r₀^2/2+ε)/2 := rfl
  have hrp := (hchart p hp).1
  have hrq := (hchart q hq).1
  have hrp0 := sq_nonneg (D.chart p hp).r₀
  have hrq0 := sq_nonneg (D.chart q hq).r₀
  have hηl : bufferEta D hp hq ε≤(lowerEps D hp ε-(D.chart p hp).r₀^2/2)/2 := by
    have := min_le_left (lowerEps D hp ε-(D.chart p hp).r₀^2/2)
      (upperEps D hq ε-(D.chart q hq).r₀^2/2)
    unfold bufferEta
    linarith
  have hA2 : C.data.ρA^2 = 2*lowerEps D hp ε-bufferEta D hp hq ε/2 := by
    rw [C.rhoA_eq]
    unfold rhoA
    exact Real.sq_sqrt (by rw [hl]; linarith)
  have hB2 : C.data.ρB^2 = 2*lowerEps D hp ε+bufferEta D hp hq ε/2 := by
    rw [C.rhoB_eq]
    unfold rhoB
    exact Real.sq_sqrt (by rw [hl]; linarith)
  have hA0 : 0<C.data.ρA := C.data.rhoA_pos
  have hB0 : 0≤C.data.ρB := by rw [C.rhoB_eq]; exact Real.sqrt_nonneg _
  have hAB : C.data.ρA<C.data.ρB := by
    by_contra h
    push Not at h
    nlinarith [mul_le_mul h h hB0 hA0.le]
  have hBrm : C.data.ρB<D.rm p hp := by
    by_contra h
    push Not at h
    have hrm := D.rm_pos p hp
    have h8 := (hchart p hp).2
    nlinarith [mul_le_mul h h hrm.le (hrm.le.trans h)]
  -- 1. the cutoff radius
  obtain ⟨ρs, hAs, hsB, hψp⟩ := exists_ρs_cut hA0 hAB
  refine ⟨ρs, hAs, hsB, hψp, ?_⟩
  -- 2. the two-case reversal weight bound
  intro y hy
  have hyB : morseNorm 5 y≤C.data.ρB := by
    rcases hy with h | h
    · exact h.trans hsB.le
    · exact h.2.1
  unfold PAngularControlTargets.pReversalWeight
  split_ifs with hT
  · rcases hy with h | ⟨h1, h2, h3⟩
    · -- inner ball: ψ = 1 - ψp ≤ 1/10 and β ≤ 1
      have hyR : morseNorm 5 y≤(D.chart p hp).R := hyB.trans (hBrm.le.trans (D.hrm p hp).2)
      have hlev : g ((D.chart p hp).χ y) = g p+morseNorm 5 y^2/2 :=
        LevelTransition.index_zero_level hp (hkp := C.data.hkp) hyR
      have hN2 : morseNorm 5 y^2≤C.data.ρB^2 :=
        pow_le_pow_left₀ (ModelField.morseNorm_nonneg y) hyB 2
      have hγ : C.data.γ = lowerEps D hp ε := C.gamma_eq
      have hν : C.data.ν = upperEps D hq ε := C.nu_eq
      have hψdef : k.middle.ψ ((D.chart p hp).χ y) =
          CancelModel.plateau (g p+C.data.γ-bufferEta D hp hq ε/4)
            (g p+C.data.γ+bufferEta D hp hq ε/4) (g q-C.data.ν-bufferEta D hp hq ε/4)
            (g q-C.data.ν+bufferEta D hp hq ε/4) (g ((D.chart p hp).χ y)) := rfl
      have hsum := CancelModel.ψp_add_plateau (fp := g p)
        (lo₁ := g p+C.data.γ-bufferEta D hp hq ε/4) (lo₂ := g p+C.data.γ+bufferEta D hp hq ε/4)
        (hi₁ := g q-C.data.ν-bufferEta D hp hq ε/4) (hi₂ := g q-C.data.ν+bufferEta D hp hq ε/4)
        (by linarith) (by linarith) (by rw [hA2, hγ]; ring) (by rw [hB2, hγ]; ring)
        (y := y) (by rw [hγ, hν] at *; rw [hu]; rw [hl] at hηl hB2; linarith)
      rw [← hlev, ← hψdef] at hsum
      have hψp' := hψp y h
      have hβ1 := k.middle.β_le_one ((D.chart p hp).χ y)
      have hψ0 := k.middle.ψ_nonneg ((D.chart p hp).χ y)
      have hle := mul_le_of_le_one_left hψ0 hβ1
      linarith
    · -- angular annulus: G.hζmin forces ‖ζ‖ ≥ 2δ, hence β = 0
      have hz := G.hζmin y (hAs.trans h1) h2 h3 hT
      have hδ := K.hδ
      have hβ0 : k.middle.β ((D.chart p hp).χ y) = 0 := by
        show CancelModel.cut (K.δ^2) ((2*K.δ)^2)
          (‖k.middle.ζ ((D.chart p hp).χ y)‖^2) = 0
        apply CancelModel.cut_eq_zero
        · nlinarith
        · exact pow_le_pow_left₀ (by linarith) hz 2
      rw [hβ0, zero_mul]
      norm_num
  · norm_num

#print axioms nativePAngularControlTarget_holds

end Poincare4D.NativeRelativeCriticalSwap.PAngularControl
