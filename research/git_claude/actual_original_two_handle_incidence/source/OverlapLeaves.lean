import TwoHandleOverlapLeaves

/-!
# CL-ACTUAL-ORIGINAL-TWO-HANDLE-INCIDENCE: the two reverse level leaves

Proves the frozen `suspensionEndpointLevelIffTarget` and `cutCellInitialLevelIffTarget` (`TwoHandleOverlapLeaves`,
`c174d481`). The SAME explicit maps of `CrossingFreeFace` are followed in reverse; nothing is assumed.

1. **Suspension endpoint** (`endpoint_level_iff`).
   - Active point: the zero-band argument `scalar_zero_of_band_derivative` from `t₀ = 1` back to `0` (and
     forward).
   - Inactive point: the endpoint fixes it (`spatial_stationary_outside`), and `χ_one` forbids BOTH zero levels.
   - The `≤ 0` transport (`endpoint_sublevel_iff`) is NOT used as a substitute for the zero iff.
2. **Comparison cell at zero time** (`comparisonCell_zero`). The gauge is `‖pos‖/R`, so the energy gives
   `‖pos‖² = r² (‖pos z‖/R)²`.
3. **Cone rounding** (`coneRound_level_iff`).
   - On the zero-time half ellipsoid with `‖pos‖² ≤ r²`, the initial family equals
     `smoothCap(a)/(2r²) (‖pos‖² − r²)`.
   - The factor is CHECKED positive: `smoothCap(a) ≥ r² − δ > 0` for `a ≤ 2ε + r²` (`smoothCap_pos`).
4. **Actual cut** (`actualCut_level_iff`) and **native step** (`pasting_level_iff`). For the original zero-time
   point `(x, 0)`, `‖pos‖² = r² ‖x.2‖²`, so the zero level holds iff `‖x.2‖ = 1`. The native equation is the one
   of `pasting_free_face_level`, with `q.ε = b/4`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualTwoHandleOverlapLeavesProof
open ProperCobordism NativeComparisonTransport NativeSuspensionFlow NativeJointSuspension
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Analysis.ODE

section Level
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U : Opens P} {H : CappedCylinder (U:Set P) × ℝ → ℝ} {ε : ℝ}

/-- The actual suspension endpoint carries the zero level of the initial parameter EXACTLY onto the zero level of
the final parameter. Active points: the zero-band argument, forward or backward in time. Inactive points: the
endpoint fixes them, and the cutoff-one law forbids either zero level. -/
theorem endpoint_level_iff (S : GeneralComparisonSuspension U H ε) (x : CappedCylinder (U:Set P)) :
    H (S.endpointHomeomorph x, 1) = 0 ↔ H (x, 0) = 0 := by
  let F := S.dynamics
  have hL : 0 < 2*ε := mul_pos (by norm_num) S.positive
  have hact : ∀ t ∈ Icc (0:ℝ) 1, H (x, t) = 0 → x ∈ S.active := by
    intro t ht h
    have hχ := S.χ_one (x, t) (by rw [h, abs_zero]; exact hL.le) ht
    have hmem : (x, t) ∈ tsupport S.χ :=
      subset_closure (by rw [mem_support, hχ]; exact one_ne_zero)
    rw [S.active_eq]
    exact ⟨(x, t), hmem, rfl⟩
  rw [GeneralComparisonSuspension.endpointHomeomorph_point]
  change H (F.forward x, 1) = 0 ↔ H (x, 0) = 0
  by_cases hxA : x ∈ S.active
  · have hd (u : ℝ) := hasDerivAt_df_comp_integralCurve H S.H_smooth S.Z (F.solves (x, 0)) u
    have hz : ∀ u ∈ Icc (0:ℝ) 1, |H (F.flow (x, 0) u)| ≤ 2*ε →
        deriv (fun t => H (F.flow (x, 0) t)) u = 0 := by
      intro u hu hb
      change deriv (H ∘ F.flow (x, 0)) u = 0
      rw [(hd u).deriv]
      exact S.level_rate_zero _ hb (F.time_forward_bounds x hu)
    have hdiff : Differentiable ℝ (fun t => H (F.flow (x, 0) t)) := fun u => (hd u).differentiableAt
    have hflow : F.flow (x, 0) 1 = (F.forward x, 1) := Prod.ext rfl (F.time_forward x hxA (by norm_num))
    constructor
    · intro h1
      have h1' : H (F.flow (x, 0) 1) = 0 := by rw [hflow]; exact h1
      have h0 := scalar_zero_of_band_derivative (f := fun t => H (F.flow (x, 0) t)) hdiff hL hz
        ⟨zero_le_one, le_rfl⟩ h1' 0 ⟨le_rfl, zero_le_one⟩
      change H (F.flow (x, 0) 0) = 0 at h0
      rw [F.initial] at h0
      exact h0
    · intro h0
      have h0' : H (F.flow (x, 0) 0) = 0 := by rw [F.initial]; exact h0
      have h1 := scalar_zero_of_band_derivative (f := fun t => H (F.flow (x, 0) t)) hdiff hL hz
        ⟨le_rfl, zero_le_one⟩ h0' 1 ⟨zero_le_one, le_rfl⟩
      change H (F.flow (x, 0) 1) = 0 at h1
      rw [hflow] at h1
      exact h1
  · have hf : F.forward x = x := F.spatial_stationary_outside x hxA 0 1
    rw [hf]
    exact ⟨fun h => (hxA (hact 1 ⟨zero_le_one, le_rfl⟩ h)).elim,
      fun h => (hxA (hact 0 ⟨le_rfl, zero_le_one⟩ h)).elim⟩
end Level


section Model
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open EndLocalRounding EndRoundingSameCut CommonEndCutProducer PositiveConeGauge
variable {n k : ℕ} (hk : k ≤ n)

/-- The cap of the actual rounding is at least `r² − δ > 0` below the outer wall. -/
theorem smoothCap_pos {ε r δ a : ℝ} (hδ : 0 < δ) (ha : a ≤ 2*ε + r^2) :
    r^2 - δ ≤ smoothCap ε r δ a := by
  unfold smoothCap
  set st := Real.smoothTransition ((a - (r ^ 2 + 2 * ε - δ)) / (2 * δ)) with hst
  have h0 := Real.smoothTransition.nonneg ((a - (r ^ 2 + 2 * ε - δ)) / (2 * δ))
  have h1 := Real.smoothTransition.le_one ((a - (r ^ 2 + 2 * ε - δ)) / (2 * δ))
  rcases le_or_gt a (r ^ 2 + 2 * ε - δ) with hle | hlt
  · have hz : st = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    rw [hz]
    linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (show 0 ≤ -(a - 2 * ε - r ^ 2) by linarith)]

/-- **Reverse cone-rounding test.** On the zero-time half ellipsoid with `‖pos‖² ≤ r²`, the actual cone rounding
lands on the zero level of the rounded initial family EXACTLY on the ellipsoid boundary `‖pos‖² = r²`. The factor
`smoothCap > 0` is checked, not cancelled. -/
theorem coneRound_level_iff (c ε r δ R₀ R₁ : ℝ) (hε : 0 ≤ ε) (hδ : 0 < δ) (hδr : δ < r^2) (hRR : R₀ < R₁)
    (hR₀ : 0 ≤ R₀) (hbig : 2*(r^2+2*ε+δ) ≤ R₀^2) (y : MorseModel n × ℝ)
    (hy : y ∈ halfEllipsoid hk ε r) (ht : y.2 = 0) (hp : ‖posPart hk y.1‖^2 ≤ r^2) :
    endFamily hk c ε r δ R₀ R₁ 0 (coneRound hk ε r δ y) = 0 ↔ ‖posPart hk y.1‖^2 = r^2 := by
  have hr2 : 0 < r^2 := lt_trans hδ hδr
  have ha : ‖negPart hk y.1‖^2 ≤ 2*ε + r^2 := by
    have := hy.2.2; rw [ht] at this; linarith
  have hB : modelSharpUnionBound ε r (‖negPart hk y.1‖^2) = r^2 := by
    unfold modelSharpUnionBound; exact max_eq_left (by linarith)
  have hpos : ‖posPart hk (modelSharpUnionRound hk ε r δ y.1)‖^2 =
      smoothCap ε r δ (‖negPart hk y.1‖^2) / r^2 * ‖posPart hk y.1‖^2 := by
    rw [modelSharpUnionRound_posPart_norm_sq hk ε r δ hδ hδr, hB]
  have hneg : negPart hk (modelSharpUnionRound hk ε r δ y.1) = negPart hk y.1 :=
    modelSharpUnionRound_negPart hk ε r δ y.1
  have hC : smoothCap ε r δ (‖negPart hk y.1‖^2) ≤ r^2 :=
    smoothCap_le_max_sub.trans (max_le le_rfl (by linarith))
  have hCpos : 0 < smoothCap ε r δ (‖negPart hk y.1‖^2) := by
    have := smoothCap_pos (ε := ε) hδ ha; linarith
  have hfrac1 : smoothCap ε r δ (‖negPart hk y.1‖^2) / r^2 ≤ 1 := (div_le_one hr2).2 hC
  have hfrac0 : 0 ≤ smoothCap ε r δ (‖negPart hk y.1‖^2) / r^2 := div_nonneg hCpos.le hr2.le
  have hround : coneRound hk ε r δ y = (modelSharpUnionRound hk ε r δ y.1, 0) := by
    unfold coneRound; rw [ht, mul_zero]
  have hprod : smoothCap ε r δ (‖negPart hk y.1‖^2) / r^2 * ‖posPart hk y.1‖^2 ≤ r^2 :=
    (mul_le_of_le_one_left (sq_nonneg _) hfrac1).trans hp
  have hnorm : morseNorm n (modelSharpUnionRound hk ε r δ y.1)^2 + 2*(0:ℝ) ≤ R₀^2 := by
    rw [morseNorm_sq_eq_negPart_add_posPart hk, hneg, hpos]
    linarith
  have hval : endFamily hk c ε r δ R₀ R₁ 0 (coneRound hk ε r δ y) =
      smoothCap ε r δ (‖negPart hk y.1‖^2) / (2 * r^2) * (‖posPart hk y.1‖^2 - r^2) := by
    rw [hround]
    show (1 - 0) * (endRounded hk c ε r δ R₀ R₁ (modelSharpUnionRound hk ε r δ y.1, 0) - c) +
      0 * (morseNormalForm hk c (modelSharpUnionRound hk ε r δ y.1) + 0 - c - ε) = _
    rw [endRounded_inner hk c ε r δ R₀ R₁ hRR hR₀ (modelSharpUnionRound hk ε r δ y.1, 0) hnorm]
    unfold modelAttachedFunction
    rw [hpos, hneg]
    have hrne : r ≠ 0 := by
      rintro rfl
      simp at hr2
    field_simp
    ring
  rw [hval]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (div_pos hCpos (by positivity)).ne'
    · linarith
  · intro h
    rw [h, sub_self, mul_zero]

/-- Zero-time comparison cell: the positive part has squared norm `r² (‖pos z‖/R)²`. -/
theorem comparisonCell_zero (ε R h r : ℝ) (hε : 0 < ε) (hR : 0 < R) (hh : 0 < h) (hr : 0 < r)
    (z : OriginalCap hk ε R h) (ht : z.1.2 = 0) :
    (comparisonCell hk ε R h r hε hR hh hr z).2 = 0 ∧
      ‖posPart hk (comparisonCell hk ε R h r hε hR hh hr z).1‖^2 = r^2 * (‖posPart hk z.1.1‖ / R)^2 ∧
      comparisonCell hk ε R h r hε hR hh hr z ∈ halfEllipsoid hk ε r := by
  let Z0 : filledCap hk ε := ⟨z.1, ⟨z.2.1, z.2.2.2.2⟩⟩
  let j := gaugeHomeomorph (m := n-k) R h r hR hh hr 1
  have hc : comparisonCell hk ε R h r hε hR hh hr z = (capTransport hk ε hε j Z0).1 := rfl
  have hcp := capTransport_positive hk ε hε j Z0
  let W : PositiveCoordinates (n-k) := capPositive hk ε Z0
  have hW1 : ‖W.1‖ = ‖posPart hk z.1.1‖ := rfl
  have hW2 : W.2 = 0 := NNReal.eq ht
  have hgauge : PositiveConeGauge.gauge R h W = ‖posPart hk z.1.1‖ / R := by
    unfold PositiveConeGauge.gauge
    rw [hW1, hW2]
    simp only [NNReal.coe_zero, zero_div, Real.sqrt_zero]
    exact max_eq_left (div_nonneg (norm_nonneg _) hR.le)
  have henergy : energy (forward R h r 1 W) = r^2 * (‖posPart hk z.1.1‖ / R)^2 := by
    rw [forward_one_energy, hgauge]
  have htime : (forward R h r 1 W).2 = 0 := (forward_boundary_iff R h r hR hh hr 1 W).2 hW2
  have hjW : j W = forward R h r 1 W := rfl
  have hcp1 : (capPositive hk ε (capTransport hk ε hε j Z0)).1 = (j W).1 := congrArg Prod.fst hcp
  have hcp2 : ((capPositive hk ε (capTransport hk ε hε j Z0)).2 : ℝ) = ((j W).2 : ℝ) :=
    congrArg (fun w : PositiveCoordinates (n-k) => (w.2 : ℝ)) hcp
  have hpos' : posPart hk (comparisonCell hk ε R h r hε hR hh hr z).1 = (j W).1 := by
    rw [hc]; exact hcp1
  have ht' : (comparisonCell hk ε R h r hε hR hh hr z).2 = ((j W).2 : ℝ) := by
    rw [hc]; exact hcp2
  refine ⟨?_, ?_, (actualRectangularCapHomeomorph hk ε R h r hε hR hh hr z).2⟩
  · rw [ht', hjW, htime]; rfl
  · rw [hpos', hjW]
    have : energy (forward R h r 1 W) = ‖(forward R h r 1 W).1‖^2 + 2*((forward R h r 1 W).2 : ℝ) := rfl
    rw [this, htime] at henergy
    simpa using henergy

end Model


section CutValue
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open EndLocalRounding EndRoundingSameCut CommonEndCutProducer ActualBoundedEndPair BoundedModelEndPair
open NativeCriticalAttachment ActualCompactCollarScaleContract
variable {n k : ℕ} (hk : k ≤ n) (c : ℝ)
variable {center η : ℝ} {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
variable {I : ModelWithCorners ℝ (MorseModel n) H} {f : X → ℝ}
variable {chart : MorseChart n k hk center I f}
variable (d : CutData) (hR : 0 < d.R) (q : RoundingData chart η)
variable (S : CollarScaleData q.ε q.r q.R₂ (sourceEnergy d)) (heq : d.δ = q.ε)

include heq in
/-- **Reverse actual cut comparison.** The actual cut comparison sends a zero-time point `(x, 0)` of the ORIGINAL
cut cell onto the zero level of the actual rounded initial family EXACTLY when `‖x.2‖ = 1`. -/
theorem actualCut_level_iff (x : StandardHandle k (n-k))
    (hmem : boxCapMap hk d.δ (d.R*d.s) (d.e*d.s/2) (x, 0) ∈ cutSource hk c d) :
    endFamily hk c q.ε q.r q.δ q.R₀ q.R₁ 0 (actualCutHomeomorph hk c d hR q S heq ⟨_, hmem⟩).val = 0 ↔
      ‖(x.2 : EuclideanSpace ℝ (Fin (n-k)))‖ = 1 := by
  let C := actualConfig hk d hR q S
  have hr0 : C.r₀ = d.R*d.s := rfl
  have hr1 : C.r₁ = q.r := rfl
  have hcap : boxCapMap hk d.δ (d.R*d.s) (d.e*d.s/2) (x, 0) ∈ rectangularCap hk d.δ C.r₀ C.h :=
    boxCapMap_mem hk d.δ (d.R*d.s) (d.e*d.s/2) d.δ_pos.le C.r₀_pos.le C.h_pos.le (x, 0)
  let z : OriginalCap hk d.δ C.r₀ C.h := ⟨_, hcap⟩
  have hbig' : 2*(C.r₁^2+2*d.δ+q.δ) ≤ q.R₀^2 := by rw [hr1, heq]; exact q.big
  have hδr' : q.δ < C.r₁^2 := by rw [hr1]; exact q.δ_lt
  have h1a : (actualCutHomeomorph hk c d hR q S heq ⟨_, hmem⟩).val =
      (boundedModelInitialHomeomorph hk c d.δ d.δ_pos C S.depth S.depth_pos q.δ q.R₀ q.R₁ q.δ_pos
        hδr' q.R₀_R₁ q.R₀_nonneg hbig' ⟨z.1, Or.inr z.2⟩).val := by
    change (boundedModelInitialHomeomorph hk c d.δ d.δ_pos C S.depth S.depth_pos q.δ q.R₀ q.R₁ q.δ_pos
      hδr' q.R₀_R₁ q.R₀_nonneg hbig' ⟨z.1, _⟩).val = _
    rfl
  have h1 : (actualCutHomeomorph hk c d hR q S heq ⟨_, hmem⟩).val =
      coneRound hk d.δ C.r₁ q.δ (boundedModelEndPairHomeomorph hk c d.δ d.δ_pos C S.depth S.depth_pos
        ⟨z.1, Or.inr z.2⟩).val := by
    exact h1a.trans (boundedModelInitial_apply hk c d.δ d.δ_pos C S.depth S.depth_pos q.δ q.R₀ q.R₁ q.δ_pos
      hδr' q.R₀_R₁ q.R₀_nonneg hbig' _)
  have hcell := boundedModelEndPair_cell hk c d.δ d.δ_pos C S.depth S.depth_pos z
  have hval : (actualCutHomeomorph hk c d hR q S heq ⟨_, hmem⟩).val =
      coneRound hk d.δ C.r₁ q.δ (comparisonCell hk d.δ C.r₀ C.h C.r₁ d.δ_pos C.r₀_pos C.h_pos C.r₁_pos z) :=
    by rw [h1, hcell]
  have hx1 : ‖(x.2 : EuclideanSpace ℝ (Fin (n-k)))‖ ≤ 1 := x.2.2
  have hpos : ‖posPart hk z.1.1‖ = C.r₀ * ‖(x.2 : EuclideanSpace ℝ (Fin (n-k)))‖ := by
    show ‖posPart hk (boxCapMap hk d.δ (d.R*d.s) (d.e*d.s/2) (x, 0)).1‖ = _
    rw [boxCapMap_pos, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hR d.s_pos), hr0]
  have ht : z.1.2 = 0 := by
    show (boxCapMap hk d.δ (d.R*d.s) (d.e*d.s/2) (x, 0)).2 = 0
    simp [boxCapMap]
  obtain ⟨ht', hp', hy'⟩ :=
    comparisonCell_zero hk d.δ C.r₀ C.h C.r₁ d.δ_pos C.r₀_pos C.h_pos C.r₁_pos z ht
  have hp'' : ‖posPart hk (comparisonCell hk d.δ C.r₀ C.h C.r₁ d.δ_pos C.r₀_pos C.h_pos C.r₁_pos z).1‖^2 =
      C.r₁^2 * ‖(x.2 : EuclideanSpace ℝ (Fin (n-k)))‖^2 := by
    rw [hp', hpos, mul_div_cancel_left₀ _ C.r₀_pos.ne']
  have hr1pos : 0 < C.r₁^2 := pow_pos C.r₁_pos 2
  have hle : ‖posPart hk (comparisonCell hk d.δ C.r₀ C.h C.r₁ d.δ_pos C.r₀_pos C.h_pos C.r₁_pos z).1‖^2 ≤
      C.r₁^2 := by
    rw [hp'']
    have : ‖(x.2 : EuclideanSpace ℝ (Fin (n-k)))‖^2 ≤ 1 := by
      have h0 := norm_nonneg (x.2 : EuclideanSpace ℝ (Fin (n-k)))
      nlinarith
    nlinarith
  rw [hval, ← heq]
  refine (coneRound_level_iff hk c d.δ C.r₁ q.δ q.R₀ q.R₁ d.δ_pos.le q.δ_pos hδr' q.R₀_R₁ q.R₀_nonneg
    hbig' _ hy' ht' hle).trans ?_
  rw [hp'']
  constructor
  · intro h
    have h2 : ‖(x.2 : EuclideanSpace ℝ (Fin (n-k)))‖^2 = 1 := by
      have := mul_left_cancel₀ hr1pos.ne' (h.trans (mul_one _).symm)
      exact this
    have h0 := norm_nonneg (x.2 : EuclideanSpace ℝ (Fin (n-k)))
    nlinarith
  · intro h
    rw [h, one_pow, mul_one]
end CutValue


section Native
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open EndLocalRounding EndRoundingSameCut CommonEndCutProducer ActualBoundedEndPair
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract ActualJointGlobalRegularFamily
open ControlledAllStrataAttachment ActualNativeInteriorPair ActualAllStrataPairPasting ControlledDeepPairScale
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}
variable (A : JointRoundings F c η)

/-- **Reverse pasting test.** The actual `P` sends an interior ORIGINAL cut-cell point onto the actual rounded
initial zero level EXACTLY when the point is on the cut free face. -/
theorem pasting_level_iff (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (q : cellSpace F c (.inl p)) :
    normalizedFamily A ((controlledAllStrataPastingHomeomorph A
      ⟨A.cut.allCellMap ⟨.inl p, q⟩, Or.inr ⟨⟨.inl p, q⟩, rfl⟩⟩).val, 0) = 0 ↔
        q ∈ RelativeMarkedTrace.cutFreeFace F c p := by
  have hx : A.cut.allCellMap ⟨.inl p, q⟩ ∈ allRegion A (.inl p) := allCell_subset_region A (.inl p) ⟨q, rfl⟩
  rw [controlledAllStrataPastingHomeomorph_on_region A (.inl p) _ hx]
  let z := interiorCellPhysical A p q
  have hsrc : nativeInteriorSourceMap A p z = A.cut.allCellMap ⟨.inl p, q⟩ := nativeInteriorSource_original_cell A p q
  have hy : A.cut.allCellMap ⟨.inl p, q⟩ ∈ ((nativeInteriorRegion A p ∩ {x | g x ≤ c - A.b/4}) ∪
      range (A.cut.cellMap (.inl p)) : Set (CappedCylinder (U:Set P))) := Or.inr ⟨q, rfl⟩
  rw [CrossingFreeFace.regionPair_inl_val A p _ hy]
  have he : (⟨A.cut.allCellMap ⟨.inl p, q⟩, hy⟩ : ((nativeInteriorRegion A p ∩ {x | g x ≤ c - A.b/4}) ∪
      range (A.cut.cellMap (.inl p)) : Set (CappedCylinder (U:Set P)))) =
      ⟨nativeInteriorSourceMap A p z, (Set.ext_iff.mp (nativeInteriorSource_range_eq A p) _).mp ⟨z, rfl⟩⟩ :=
    Subtype.ext hsrc.symm
  rw [he, controlledInteriorLiteralPair_apply]
  let w := controlledInteriorFaceHomeomorph A p z
  have htgt : nativeInteriorTargetMap A p w = nativeInteriorPoint A p (interiorTargetCoordinate A p w) := rfl
  rw [htgt, normalizedFamily_on_interiorRegion A p _ ⟨_, rfl⟩]
  have hinit := nativeInterior_initial_value A p (interiorTargetCoordinate A p w)
  rw [← endFamily_boundary] at hinit
  have hw2 : (w.1.1 : DifferentialGeometry.Topology.Morse.MorseModel 5 × ℝ).2 = 0 := w.2
  have hcoord : ((interiorTargetCoordinate A p w).1, (0:ℝ)) = (w.1.1 : DifferentialGeometry.Topology.Morse.MorseModel 5 × ℝ) :=
    Prod.ext rfl hw2.symm
  have hmem : boxCapMap (F.interior.hk p.val) (interiorCut A p).δ ((interiorCut A p).R*(interiorCut A p).s)
      ((interiorCut A p).e*(interiorCut A p).s/2) (q, 0) ∈ cutSource (F.interior.hk p.val) c (interiorCut A p) := by
    rw [← original_parameters_boxCap]
    exact Or.inr ⟨(q, 0), rfl⟩
  have hz : z.1.1 = ⟨_, hmem⟩ := Subtype.ext (original_parameters_boxCap (F.interior.hk p.val) (interiorCut A p) (q, 0))
  have hwval : (w.1.1 : DifferentialGeometry.Topology.Morse.MorseModel 5 × ℝ) =
      (actualCutHomeomorph (F.interior.hk p.val) c (interiorCut A p) (interiorCut_radius_pos A p) (A.qI p)
        ((controlledCompactCollarScales A).interior p) (interiorCut_epsilon A p) ⟨_, hmem⟩).val := by
    show (actualCutHomeomorph (F.interior.hk p.val) c (interiorCut A p) (interiorCut_radius_pos A p) (A.qI p)
        ((controlledCompactCollarScales A).interior p) (interiorCut_epsilon A p) z.1.1).val = _
    rw [hz]
  have hiff := actualCut_level_iff (F.interior.hk p.val) c (interiorCut A p) (interiorCut_radius_pos A p) (A.qI p)
    ((controlledCompactCollarScales A).interior p) (interiorCut_epsilon A p) q hmem
  rw [hcoord, hwval] at hinit
  have hε : (A.qI p).ε = A.b/4 := (interiorCut_epsilon A p).symm.trans ((A.cut.δ_eq _).trans A.cut_eq)
  rw [← hε, hinit]
  exact hiff
end Native

end Poincare4D.ActualTwoHandleOverlapLeavesProof

open Poincare4D.ActualTwoHandleOverlapLeavesProof in
/-- **`suspensionEndpointLevelIffTarget`, PROVED.** -/
theorem Poincare4D.ActualTwoHandleOverlapLeavesProof.suspensionEndpointLevelIff_holds :
    Poincare4D.ActualOriginalTwoHandleOverlapNext.suspensionEndpointLevelIffTarget := by
  intro P _ _ _ _ U H ε S x
  exact endpoint_level_iff S x

open Poincare4D.ActualTwoHandleOverlapLeavesProof in
/-- **`cutCellInitialLevelIffTarget`, PROVED.** -/
theorem Poincare4D.ActualTwoHandleOverlapLeavesProof.cutCellInitialLevelIff_holds :
    Poincare4D.ActualOriginalTwoHandleOverlapNext.cutCellInitialLevelIffTarget := by
  intro P _ _ _ U g f₀ f₁ u v c η N F A p q
  exact pasting_level_iff A p q

#print axioms Poincare4D.ActualTwoHandleOverlapLeavesProof.suspensionEndpointLevelIff_holds
#print axioms Poincare4D.ActualTwoHandleOverlapLeavesProof.cutCellInitialLevelIff_holds
