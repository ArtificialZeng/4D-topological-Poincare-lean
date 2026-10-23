import ReferencePairModel

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open Set Function Topology Filter Metric

namespace Poincare4D.ActualOpenCollaredFootprint
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open Poincare4D.Geometric23Cancellation Poincare4D.Geometric23Cancellation.StandardPair
open Poincare4D.Geometric23Cancellation.ReferencePair

/-! ## CP1: the literal model intermediate frontier -/

/-- The model intermediate frontier (the frozen `referenceIntermediateFrontier`, literally). -/
def modelFrontier : Set Pt := frontier (slab Base ∪ H2) ∩ {p | 0 ≤ p.2}

/-- The fixed reference faces (the frozen `referenceMarkedFaces`, literally). -/
def modelFaces : Set Pt :=
  range (fun p : ClosedCell 2 × CellBoundary 3 => (φ2 (p.1, cellBoundaryInclusion 3 p.2) : Pt)) ∪
  range (fun p : CellBoundary 3 × ClosedCell 2 => (φ3 (cellBoundaryInclusion 3 p.1, p.2) : Pt))

theorem isClosed_H2 : IsClosed H2 := by
  have h1 : Continuous fun p : Pt => p.2 := continuous_snd
  have h2 : Continuous fun p : Pt => ‖p.1.1‖ + p.2 := (continuous_fst.comp continuous_fst).norm.add continuous_snd
  have h3 : Continuous fun p : Pt => ‖p.1.2‖ := (continuous_snd.comp continuous_fst).norm
  have h4 : Continuous fun p : Pt => 2 - p.2 / 2 := continuous_const.sub (h1.div_const 2)
  exact (isClosed_le continuous_const h1).inter ((isClosed_le continuous_const h2).inter
    ((isClosed_le h2 continuous_const).inter (isClosed_le h3 h4)))

theorem isClosed_slab : IsClosed (slab Base) :=
  (isClosed_le continuous_const continuous_snd).inter (isClosed_le continuous_snd continuous_const)

theorem isClosed_S : IsClosed (slab Base ∪ H2) := isClosed_slab.union isClosed_H2

/-- A point of `slab ∪ H2` with `t ≥ 0` that is a limit of outside points is in the model frontier. -/
theorem mem_modelFrontier_of_curve {p : Pt} (hp : p ∈ slab Base ∪ H2) (ht : 0 ≤ p.2) (q : ℝ → Pt)
    (hq : Continuous q) (hq0 : q 0 = p) (hout : ∀ δ : ℝ, 0 < δ → δ < 1 → q δ ∉ slab Base ∪ H2) :
    p ∈ modelFrontier := by
  refine ⟨?_, ht⟩
  rw [frontier_eq_closure_inter_closure, isClosed_S.closure_eq]
  refine ⟨hp, ?_⟩
  have hT : Tendsto q (𝓝[>] (0:ℝ)) (𝓝 p) := hq0 ▸ hq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto hT
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with δ hδ
  exact hout δ hδ.1 hδ.2

/-- The LOWER escape curve, for points with `‖a‖ + t ≤ 1`, `t ≥ 0`. -/
def lowerCurve (p : Pt) (δ : ℝ) : Pt := (((1 - δ) • p.1.1, p.1.2), (1 - δ) * p.2 + δ / 4)

/-- The UPPER escape curve: raise `t`. -/
def upperCurve (p : Pt) (δ : ℝ) : Pt := (p.1, p.2 + δ)

theorem continuous_lowerCurve (p : Pt) : Continuous (lowerCurve p) := by
  unfold lowerCurve; fun_prop

theorem continuous_upperCurve (p : Pt) : Continuous (upperCurve p) := by
  unfold upperCurve; fun_prop

theorem lowerCurve_out {p : Pt} (ht : 0 ≤ p.2) (h1 : ‖p.1.1‖ + p.2 ≤ 1) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    lowerCurve p δ ∉ slab Base ∪ H2 := by
  rintro (⟨_, hs⟩ | ⟨_, hH, _, _⟩)
  · have : (1 - δ) * p.2 + δ / 4 ≤ 0 := hs
    nlinarith
  · have hH' : 1 ≤ ‖(1 - δ) • p.1.1‖ + ((1 - δ) * p.2 + δ / 4) := hH
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)] at hH'
    nlinarith

theorem upperCurve_out {p : Pt} (ht : 0 ≤ p.2) (h : 2 ≤ ‖p.1.1‖ + p.2 ∨ 2 - p.2 / 2 ≤ ‖p.1.2‖)
    (δ : ℝ) (hδ : 0 < δ) : upperCurve p δ ∉ slab Base ∪ H2 := by
  rintro (⟨_, hs⟩ | ⟨_, _, hH2, hH3⟩)
  · have : p.2 + δ ≤ 0 := hs
    linarith
  · have h2' : ‖p.1.1‖ + (p.2 + δ) ≤ 2 := hH2
    have h3' : ‖p.1.2‖ ≤ 2 - (p.2 + δ) / 2 := hH3
    rcases h with h | h <;> linarith

theorem lowerCurve_zero (p : Pt) : lowerCurve p 0 = p := by
  simp [lowerCurve]

theorem upperCurve_zero (p : Pt) : upperCurve p 0 = p := by
  simp [upperCurve]

/-- The chart2 coordinates. -/
theorem chart2_t (x : E2 × (ℝ × E2)) : (chart2 x).2 = (1 - ‖x.1‖) * (1 + x.2.1) := rfl
theorem chart2_a (x : E2 × (ℝ × E2)) : (chart2 x).1.1 = (1 + x.2.1) • x.1 := rfl
theorem chart2_c (x : E2 × (ℝ × E2)) : (chart2 x).1.2 = (2 - (1 - ‖x.1‖) * (1 + x.2.1) / 2) • x.2.2 := rfl

/-- **CP1(a).** The fixed reference faces lie in the literal intermediate frontier. -/
theorem modelFaces_subset : modelFaces ⊆ modelFrontier := by
  rintro _ (⟨⟨N, y⟩, rfl⟩ | ⟨⟨m, w⟩, rfl⟩)
  · -- the outgoing face: the free boundary of `H2`
    set x : E2 × (ℝ × E2) := ((N : E2), ((cylBall.symm (cellBoundaryInclusion 3 y) : cyl) : ℝ × E2)) with hx
    have hxd : x ∈ handle2Dom :=
      ⟨N.2, (cylBall.symm (cellBoundaryInclusion 3 y)).2.1, (cylBall.symm (cellBoundaryInclusion 3 y)).2.2.1,
        (cylBall.symm (cellBoundaryInclusion 3 y)).2.2.2⟩
    have hbd : x.2 ∈ cylBoundary := by
      have := (cylBall_boundary (cylBall.symm (cellBoundaryInclusion 3 y))).mpr (by
        rw [cylBall.apply_symm_apply]; exact y.2)
      exact this
    have hp : (φ2 ((N, cellBoundaryInclusion 3 y) : StandardHandle 2 3) : Pt) = chart2 x := φ2_apply _
    show (φ2 ((N, cellBoundaryInclusion 3 y) : StandardHandle 2 3) : Pt) ∈ modelFrontier
    rw [hp]
    have hH : chart2 x ∈ H2 := chart2_mem hxd
    have ht : 0 ≤ (chart2 x).2 := hH.1
    have hsum : ‖(chart2 x).1.1‖ + (chart2 x).2 = 1 + x.2.1 := chart2_sum hxd
    have hs0 : 0 ≤ 1 - (1 - ‖x.1‖) * (1 + x.2.1) / 2 := by
      have := hxd.2.2.1; have := hxd.1; nlinarith [norm_nonneg x.1, hxd.2.1]
    obtain ⟨_, hb⟩ := hbd
    rcases hb with h0 | h1 | hv
    · exact mem_modelFrontier_of_curve (Or.inr hH) ht _ (continuous_lowerCurve _) (lowerCurve_zero _)
        (lowerCurve_out ht (by rw [hsum, h0]; norm_num))
    · exact mem_modelFrontier_of_curve (Or.inr hH) ht _ (continuous_upperCurve _) (upperCurve_zero _)
        (upperCurve_out ht (Or.inl (by rw [hsum, h1]; norm_num)))
    · refine mem_modelFrontier_of_curve (Or.inr hH) ht _ (continuous_upperCurve _) (upperCurve_zero _)
        (upperCurve_out ht (Or.inr ?_))
      rw [chart2_c, chart2_t, norm_smul, Real.norm_eq_abs, hv, mul_one]
      have h2 : 0 ≤ 2 - (1 - ‖x.1‖) * (1 + x.2.1) / 2 := by linarith
      rw [abs_of_nonneg h2]
  · -- the incoming face: the inner surface of `H2` and the slab-top disk
    set z : E2 × ℝ := ((coneBall.symm (cellBoundaryInclusion 3 m) : cone3) : E2 × ℝ) with hz
    have hzc : z ∈ cone3 := (coneBall.symm (cellBoundaryInclusion 3 m)).2
    have hbd : z ∈ cone3Boundary :=
      (coneBall_boundary (coneBall.symm (cellBoundaryInclusion 3 m))).mpr (by
        rw [coneBall.apply_symm_apply]; exact m.2)
    have hp : (φ3 ((cellBoundaryInclusion 3 m, w) : StandardHandle 3 2) : Pt) = chart3 (z, (w : E2)) := φ3_apply _
    show (φ3 ((cellBoundaryInclusion 3 m, w) : StandardHandle 3 2) : Pt) ∈ modelFrontier
    rw [hp]
    have ht : 0 ≤ (chart3 (z, (w : E2))).2 := hzc.1
    have hsum : ‖(chart3 (z, (w : E2))).1.1‖ + (chart3 (z, (w : E2))).2 ≤ 1 := hzc.2
    have hmem : chart3 (z, (w : E2)) ∈ slab Base ∪ H2 := by
      obtain ⟨_, h0 | h1⟩ := hbd
      · left
        refine ⟨?_, ?_⟩
        · show -1 ≤ z.2
          rw [h0]; norm_num
        · show z.2 ≤ 0
          rw [h0]
      · right
        have hw : 0 ≤ 2 - z.2 / 2 := by linarith [hzc.2, norm_nonneg z.1]
        refine ⟨hzc.1, ?_, ?_, ?_⟩
        · show 1 ≤ ‖z.1‖ + z.2
          rw [h1]
        · show ‖z.1‖ + z.2 ≤ 2
          rw [h1]; norm_num
        · show ‖(2 - z.2 / 2) • (w : E2)‖ ≤ 2 - z.2 / 2
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
          exact mul_le_of_le_one_right hw w.2
    exact mem_modelFrontier_of_curve hmem ht _ (continuous_lowerCurve _) (lowerCurve_zero _)
      (lowerCurve_out ht hsum)

end Poincare4D.ActualOpenCollaredFootprint
