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
    (δ : ℝ) (hδ : 0 < δ) (_hδ1 : δ < 1) : upperCurve p δ ∉ slab Base ∪ H2 := by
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
    obtain ⟨_, hb⟩ := hbd
    rcases hb with h0 | h1 | hv
    · exact mem_modelFrontier_of_curve (Or.inr hH) ht _ (continuous_lowerCurve _) (lowerCurve_zero _)
        (lowerCurve_out ht (by rw [hsum, h0]; norm_num))
    · exact mem_modelFrontier_of_curve (Or.inr hH) ht _ (continuous_upperCurve _) (upperCurve_zero _)
        (upperCurve_out ht (Or.inl (by rw [hsum, h1]; norm_num)))
    · refine mem_modelFrontier_of_curve (Or.inr hH) ht _ (continuous_upperCurve _) (upperCurve_zero _)
        (upperCurve_out ht (Or.inr ?_))
      rw [chart2_c, chart2_t, norm_smul, Real.norm_eq_abs, hv, mul_one]
      exact le_abs_self _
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


/-! ## CP1: the frontier inside and outside the bidisk `max ‖a‖ ‖c‖ ≤ 2` -/

/-- The bidisk gauge of the base. -/
def gauge (p : Pt) : ℝ := max ‖p.1.1‖ ‖p.1.2‖ / 2

theorem continuous_gauge : Continuous gauge := by
  unfold gauge; fun_prop

theorem gauge_lt_one_iff (p : Pt) : gauge p < 1 ↔ ‖p.1.1‖ < 2 ∧ ‖p.1.2‖ < 2 := by
  unfold gauge; rw [div_lt_one (by norm_num), max_lt_iff]

theorem one_le_gauge_iff (p : Pt) : 1 ≤ gauge p ↔ 2 ≤ ‖p.1.1‖ ∨ 2 ≤ ‖p.1.2‖ := by
  unfold gauge; rw [one_le_div (by norm_num), le_max_iff]

theorem gauge_le_one_iff (p : Pt) : gauge p ≤ 1 ↔ ‖p.1.1‖ ≤ 2 ∧ ‖p.1.2‖ ≤ 2 := by
  unfold gauge; rw [div_le_one (by norm_num), max_le_iff]

theorem mem_H2_of_frontier {p : Pt} (hp : p ∈ modelFrontier) (ht : 0 < p.2) : p ∈ H2 := by
  have h := frontier_subset_closure hp.1
  rw [isClosed_S.closure_eq] at h
  rcases h with hs | hH
  · exact absurd hs.2 (not_le.mpr ht)
  · exact hH

theorem gauge_lt_one_of_H2 {p : Pt} (hp : p ∈ H2) (ht : 0 < p.2) : gauge p < 1 := by
  obtain ⟨_, _, h2, h3⟩ := hp
  rw [gauge_lt_one_iff]
  constructor <;> linarith

/-- **Outside the open bidisk, the frontier is EXACTLY the slab top.** -/
theorem frontier_t_zero {p : Pt} (hp : p ∈ modelFrontier) (hg : 1 ≤ gauge p) : p.2 = 0 := by
  rcases eq_or_lt_of_le (show (0:ℝ) ≤ p.2 from hp.2) with h | h
  · exact h.symm
  · exact absurd (gauge_lt_one_of_H2 (mem_H2_of_frontier hp h) h) (not_lt.mpr hg)

theorem mem_frontier_of_t_zero {p : Pt} (ht : p.2 = 0) (hg : 1 ≤ gauge p) : p ∈ modelFrontier := by
  refine mem_modelFrontier_of_curve (Or.inl ⟨by rw [ht]; norm_num, ht.le⟩) ht.ge _ (continuous_upperCurve _)
    (upperCurve_zero _) (upperCurve_out ht.ge ?_)
  rw [ht]
  rcases (one_le_gauge_iff p).mp hg with h | h
  · left; linarith
  · right; linarith

/-- A slab-top point over the closed unit `a`-disk is an incoming reference point (the bottom of the cone). -/
theorem faces_of_bottom {a c : E2} (ha : ‖a‖ ≤ 1) (hc : ‖c‖ ≤ 2) : (((a, c), (0:ℝ)) : Pt) ∈ modelFaces := by
  have hz : ((a, (0:ℝ)) : E2 × ℝ) ∈ cone3 := ⟨le_rfl, by simpa using ha⟩
  have hzb : ((a, (0:ℝ)) : E2 × ℝ) ∈ cone3Boundary := ⟨hz, Or.inl rfl⟩
  have hnorm := (coneBall_boundary ⟨(a, 0), hz⟩).mp hzb
  let m : CellBoundary 3 := ⟨((coneBall ⟨(a, 0), hz⟩ : ClosedCell 3) : E3), hnorm⟩
  have hm : cellBoundaryInclusion 3 m = coneBall ⟨(a, 0), hz⟩ := Subtype.ext rfl
  have hw : ‖(1/2 : ℝ) • c‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
  refine Or.inr ⟨(m, ⟨(1/2 : ℝ) • c, by simpa using hw⟩), ?_⟩
  show (φ3 ((cellBoundaryInclusion 3 m, ⟨(1/2 : ℝ) • c, _⟩) : StandardHandle 3 2) : Pt) = _
  rw [φ3_apply, hm, coneBall.symm_apply_apply]
  show (((a, (2 - (0:ℝ)/2) • ((1/2 : ℝ) • c)), (0:ℝ)) : Pt) = _
  rw [smul_smul]; norm_num

/-- A boundary point of `H2` (any equality case) is an outgoing reference point. -/
theorem faces_of_H2_boundary {p : Pt} (hp : p ∈ H2)
    (h : ‖p.1.1‖ + p.2 = 1 ∨ ‖p.1.1‖ + p.2 = 2 ∨ ‖p.1.2‖ = 2 - p.2 / 2) : p ∈ modelFaces := by
  have hx := inv2_mem hp
  have hcp := chart2_inv2 hp
  set x := inv2 p with hxdef
  have hcyl : x.2 ∈ cyl := ⟨hx.2.1, hx.2.2.1, hx.2.2.2⟩
  have hw : 0 < 2 - p.2 / 2 := by linarith [hp.2.2.1, norm_nonneg p.1.1]
  have hbd : x.2 ∈ cylBoundary := by
    refine ⟨hcyl, ?_⟩
    show ‖p.1.1‖ + p.2 - 1 = 0 ∨ ‖p.1.1‖ + p.2 - 1 = 1 ∨ ‖(2 - p.2 / 2)⁻¹ • p.1.2‖ = 1
    rcases h with h | h | h
    · left; linarith
    · right; left; linarith
    · right; right
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw), h, inv_mul_cancel₀ hw.ne']
  have hnorm := (cylBall_boundary ⟨x.2, hcyl⟩).mp hbd
  let y : CellBoundary 3 := ⟨((cylBall ⟨x.2, hcyl⟩ : ClosedCell 3) : E3), hnorm⟩
  have hy : cellBoundaryInclusion 3 y = cylBall ⟨x.2, hcyl⟩ := Subtype.ext rfl
  refine Or.inl ⟨(⟨x.1, by simpa using hx.1⟩, y), ?_⟩
  show (φ2 ((⟨x.1, _⟩, cellBoundaryInclusion 3 y) : StandardHandle 2 3) : Pt) = _
  rw [φ2_apply, hy, cylBall.symm_apply_apply]
  exact hcp

/-- **CP1(b), surjectivity.** Inside the open bidisk the frontier consists of reference points. -/
theorem faces_of_frontier {p : Pt} (hp : p ∈ modelFrontier) (hg : gauge p < 1) : p ∈ modelFaces := by
  rcases eq_or_lt_of_le (show (0:ℝ) ≤ p.2 from hp.2) with ht | ht
  · -- the slab top
    have ht' : p.2 = 0 := ht.symm
    rw [gauge_lt_one_iff] at hg
    by_cases ha : ‖p.1.1‖ ≤ 1
    · have h := faces_of_bottom ha hg.2.le
      rwa [← ht'] at h
    · exfalso
      push Not at ha
      -- the open foot interior is interior to `slab ∪ H2`
      set η := min (1/2) (min ((2 - ‖p.1.1‖)/2) ((2 - ‖p.1.2‖)/2)) with hη
      have hη0 : 0 < η := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
      have hη1 : η ≤ 1/2 := min_le_left _ _
      have hηa : η ≤ (2 - ‖p.1.1‖)/2 := (min_le_right _ _).trans (min_le_left _ _)
      have hηc : η ≤ (2 - ‖p.1.2‖)/2 := (min_le_right _ _).trans (min_le_right _ _)
      let O : Set Pt := {q | |q.2| < η ∧ 1 < ‖q.1.1‖ ∧ ‖q.1.1‖ + η < 2 ∧ ‖q.1.2‖ + η < 2}
      have hO : IsOpen O := by
        have c1 : Continuous fun q : Pt => |q.2| := continuous_snd.abs
        have c2 : Continuous fun q : Pt => ‖q.1.1‖ := (continuous_fst.comp continuous_fst).norm
        have c3 : Continuous fun q : Pt => ‖q.1.2‖ := (continuous_snd.comp continuous_fst).norm
        exact (isOpen_lt c1 continuous_const).inter ((isOpen_lt continuous_const c2).inter
          ((isOpen_lt (c2.add continuous_const) continuous_const).inter
            (isOpen_lt (c3.add continuous_const) continuous_const)))
      have hpO : p ∈ O := ⟨by rw [ht', abs_zero]; exact hη0, ha, by linarith, by linarith⟩
      have hOS : O ⊆ slab Base ∪ H2 := by
        rintro q ⟨h1, h2, h3, h4⟩
        rcases le_or_gt q.2 0 with hq | hq
        · left
          exact ⟨by linarith [neg_abs_le q.2], hq⟩
        · right
          rw [abs_of_pos hq] at h1
          exact ⟨hq.le, by linarith, by linarith, by linarith⟩
      have hint : p ∈ interior (slab Base ∪ H2) := (hO.subset_interior_iff.mpr hOS) hpO
      exact hp.1.2 hint
  · -- a point of `H2` above the slab: one of the defining inequalities is an equality
    have hH := mem_H2_of_frontier hp ht
    apply faces_of_H2_boundary hH
    by_contra hne
    push Not at hne
    obtain ⟨h1, h2, h3⟩ := hne
    obtain ⟨_, k1, k2, k3⟩ := hH
    let O : Set Pt := {q | 0 < q.2 ∧ 1 < ‖q.1.1‖ + q.2 ∧ ‖q.1.1‖ + q.2 < 2 ∧ ‖q.1.2‖ < 2 - q.2 / 2}
    have hO : IsOpen O := by
      have c1 : Continuous fun q : Pt => q.2 := continuous_snd
      have c2 : Continuous fun q : Pt => ‖q.1.1‖ + q.2 := (continuous_fst.comp continuous_fst).norm.add c1
      have c3 : Continuous fun q : Pt => ‖q.1.2‖ := (continuous_snd.comp continuous_fst).norm
      exact (isOpen_lt continuous_const c1).inter ((isOpen_lt continuous_const c2).inter
        ((isOpen_lt c2 continuous_const).inter (isOpen_lt c3 (continuous_const.sub (c1.div_const 2)))))
    have hpO : p ∈ O := ⟨ht, lt_of_le_of_ne k1 (Ne.symm h1), lt_of_le_of_ne k2 h2, lt_of_le_of_ne k3 h3⟩
    have hOS : O ⊆ slab Base ∪ H2 := fun q hq => Or.inr ⟨hq.1.le, hq.2.1.le, hq.2.2.1.le, hq.2.2.2.le⟩
    exact hp.1.2 ((hO.subset_interior_iff.mpr hOS) hpO)

theorem gauge_le_one_of_faces {p : Pt} (hp : p ∈ modelFaces) : gauge p ≤ 1 := by
  rw [gauge_le_one_iff]
  rcases hp with ⟨⟨N, y⟩, rfl⟩ | ⟨⟨m, w⟩, rfl⟩
  · have hH := (φ2 ((N, cellBoundaryInclusion 3 y) : StandardHandle 2 3)).2
    obtain ⟨h0, _, h2, h3⟩ := hH
    constructor <;> linarith
  · show ‖(φ3 ((cellBoundaryInclusion 3 m, w) : StandardHandle 3 2) : Pt).1.1‖ ≤ 2 ∧
      ‖(φ3 ((cellBoundaryInclusion 3 m, w) : StandardHandle 3 2) : Pt).1.2‖ ≤ 2
    have hH := (φ3 ((cellBoundaryInclusion 3 m, w) : StandardHandle 3 2)).2
    obtain ⟨h0, h1, h2⟩ := hH
    constructor <;> linarith [norm_nonneg (φ3 ((cellBoundaryInclusion 3 m, w) : StandardHandle 3 2) : Pt).1.1]

/-- The rim set of the reference union: the boundary of the bidisk in the slab top. -/
def modelRim : Set Pt := {p | p.2 = 0 ∧ gauge p = 1}

theorem modelRim_subset_faces : modelRim ⊆ modelFaces := by
  rintro p ⟨ht, hg⟩
  have hle := (gauge_le_one_iff p).mp hg.le
  by_cases ha : ‖p.1.1‖ ≤ 1
  · have h := faces_of_bottom ha hle.2
    rwa [← ht] at h
  · push Not at ha
    apply faces_of_H2_boundary
    · exact ⟨ht.ge, by rw [ht]; linarith, by rw [ht]; linarith, by rw [ht]; linarith⟩
    · rcases (one_le_gauge_iff p).mp hg.ge with h | h
      · right; left; rw [ht]; linarith
      · right; right; rw [ht]; linarith

theorem faces_inter_rim {p : Pt} (hp : p ∈ modelFaces) (hg : 1 ≤ gauge p) : p ∈ modelRim :=
  ⟨frontier_t_zero (modelFaces_subset hp) hg, le_antisymm (gauge_le_one_of_faces hp) hg⟩


/-! ## CP1: the model neighborhood and its explicit radial collar -/

/-- The model collar region of width `ε`: an annular shell of the bidisk in the slab top. -/
def modelCollar (ε : ℝ) : Set Pt := {p | p.2 = 0 ∧ 1 ≤ gauge p ∧ gauge p < 1 + ε}

/-- The model neighborhood, OPEN in the literal intermediate frontier. -/
def modelNbhd (ε : ℝ) : Set Pt := modelFrontier ∩ {p | gauge p < 1 + ε}

theorem modelNbhd_eq {ε : ℝ} (hε : 0 < ε) : modelNbhd ε = modelFaces ∪ modelCollar ε := by
  ext p
  constructor
  · rintro ⟨hF, hg⟩
    rcases lt_or_ge (gauge p) 1 with h | h
    · exact Or.inl (faces_of_frontier hF h)
    · exact Or.inr ⟨frontier_t_zero hF h, h, hg⟩
  · rintro (h | ⟨ht, h1, h2⟩)
    · exact ⟨modelFaces_subset h, lt_of_le_of_lt (gauge_le_one_of_faces h) (by linarith)⟩
    · exact ⟨mem_frontier_of_t_zero ht h1, h2⟩

theorem faces_inter_collar {ε : ℝ} (hε : 0 < ε) : modelFaces ∩ modelCollar ε = modelRim := by
  ext p
  constructor
  · rintro ⟨h, _, h1, _⟩
    exact faces_inter_rim h h1
  · intro h
    have hg : gauge p = 1 := h.2
    refine ⟨modelRim_subset_faces h, h.1, hg.ge, ?_⟩
    rw [hg]
    linarith

/-- Scaling the base. -/
def scaleBase (r : ℝ) (p : Pt) : Pt := ((r • p.1.1, r • p.1.2), p.2)

theorem gauge_scaleBase {r : ℝ} (hr : 0 ≤ r) (p : Pt) : gauge (scaleBase r p) = r * gauge p := by
  unfold gauge scaleBase
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
  rw [← mul_max_of_nonneg _ _ hr]; ring

theorem continuous_scaleBase : Continuous fun q : ℝ × Pt => scaleBase q.1 q.2 := by
  unfold scaleBase; fun_prop

theorem scaleBase_scaleBase (r r' : ℝ) (p : Pt) : scaleBase r (scaleBase r' p) = scaleBase (r * r') p := by
  simp [scaleBase, smul_smul]

theorem scaleBase_one (p : Pt) : scaleBase 1 p = p := by simp [scaleBase]

/-- **The explicit model collar**: `(rim point, r) ↦ (1 + r) • rim point`, in the slab top. -/
def modelCollarHomeo (ε : ℝ) : (modelRim × Set.Ico (0:ℝ) ε) ≃ₜ modelCollar ε where
  toFun q := ⟨scaleBase (1 + q.2.val) q.1.val, q.1.2.1, by
      rw [gauge_scaleBase (by linarith [q.2.2.1]), q.1.2.2, mul_one]; linarith [q.2.2.1], by
      rw [gauge_scaleBase (by linarith [q.2.2.1]), q.1.2.2, mul_one]; linarith [q.2.2.2]⟩
  invFun p := (⟨scaleBase (gauge p.val)⁻¹ p.val, p.2.1, by
      have h1 : 0 < gauge p.val := lt_of_lt_of_le one_pos p.2.2.1
      rw [gauge_scaleBase (inv_nonneg.mpr h1.le), inv_mul_cancel₀ h1.ne']⟩,
    ⟨gauge p.val - 1, by linarith [p.2.2.1], by linarith [p.2.2.2]⟩)
  left_inv q := by
    have hr : 0 ≤ 1 + q.2.val := by linarith [q.2.2.1]
    have hg : gauge (scaleBase (1 + q.2.val) q.1.val) = 1 + q.2.val := by
      rw [gauge_scaleBase hr, q.1.2.2, mul_one]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show scaleBase (gauge (scaleBase (1 + q.2.val) q.1.val))⁻¹ (scaleBase (1 + q.2.val) q.1.val) = q.1.val
      rw [hg, scaleBase_scaleBase, inv_mul_cancel₀ (by linarith [q.2.2.1]), scaleBase_one]
    · show gauge (scaleBase (1 + q.2.val) q.1.val) - 1 = q.2.val
      rw [hg]; ring
  right_inv p := by
    have h1 : 0 < gauge p.val := lt_of_lt_of_le one_pos p.2.2.1
    apply Subtype.ext
    show scaleBase (1 + (gauge p.val - 1)) (scaleBase (gauge p.val)⁻¹ p.val) = p.val
    rw [scaleBase_scaleBase, show 1 + (gauge p.val - 1) = gauge p.val by ring, mul_inv_cancel₀ h1.ne',
      scaleBase_one]
  continuous_toFun := by
    apply Continuous.subtype_mk
    have h1 : Continuous fun q : modelRim × Set.Ico (0:ℝ) ε => (1 + q.2.val, q.1.val) :=
      (continuous_const.add (continuous_subtype_val.comp continuous_snd)).prodMk
        (continuous_subtype_val.comp continuous_fst)
    exact continuous_scaleBase.comp h1
  continuous_invFun := by
    have hg : Continuous fun p : modelCollar ε => gauge p.val := continuous_gauge.comp continuous_subtype_val
    have hg0 : ∀ p : modelCollar ε, gauge p.val ≠ 0 := fun p => (lt_of_lt_of_le one_pos p.2.2.1).ne'
    refine Continuous.prodMk ?_ ?_
    · apply Continuous.subtype_mk
      exact continuous_scaleBase.comp ((hg.inv₀ hg0).prodMk continuous_subtype_val)
    · exact (hg.sub continuous_const).subtype_mk _

theorem modelCollarHomeo_apply (ε : ℝ) (q : modelRim × Set.Ico (0:ℝ) ε) :
    (modelCollarHomeo ε q : Pt) = scaleBase (1 + q.2.val) q.1.val := rfl

theorem modelCollarHomeo_zero (ε : ℝ) (q : modelRim) (h : (0:ℝ) ∈ Set.Ico (0:ℝ) ε) :
    (modelCollarHomeo ε (q, ⟨0, h⟩) : Pt) = q.val := by
  rw [modelCollarHomeo_apply, add_zero, scaleBase_one]

/-! ## CP1: the reference face rims -/

theorem φ2_gauge_lt {N : ClosedCell 2} (hN : ‖(N : E2)‖ < 1) (y : CellBoundary 3) :
    gauge (φ2 ((N, cellBoundaryInclusion 3 y) : StandardHandle 2 3) : Pt) < 1 := by
  have hH := (φ2 ((N, cellBoundaryInclusion 3 y) : StandardHandle 2 3)).2
  apply gauge_lt_one_of_H2 hH
  rw [φ2_apply, chart2_t]
  have h0 := (cylBall.symm (cellBoundaryInclusion 3 y)).2.1
  exact mul_pos (by linarith) (by linarith)

theorem φ2_rim {N : ClosedCell 2} (hN : ‖(N : E2)‖ = 1) (y : CellBoundary 3)
    (hy : ¬ (((cylBall.symm (cellBoundaryInclusion 3 y) : cyl) : ℝ × E2).1 = 0 ∧
      ‖((cylBall.symm (cellBoundaryInclusion 3 y) : cyl) : ℝ × E2).2‖ < 1)) :
    (φ2 ((N, cellBoundaryInclusion 3 y) : StandardHandle 2 3) : Pt) ∈ modelRim := by
  set x : ℝ × E2 := ((cylBall.symm (cellBoundaryInclusion 3 y) : cyl) : ℝ × E2) with hx
  have hcyl : x ∈ cyl := (cylBall.symm (cellBoundaryInclusion 3 y)).2
  have hbd : x ∈ cylBoundary := (cylBall_boundary (cylBall.symm (cellBoundaryInclusion 3 y))).mpr (by
    rw [cylBall.apply_symm_apply]; exact y.2)
  have hp : (φ2 ((N, cellBoundaryInclusion 3 y) : StandardHandle 2 3) : Pt) = chart2 ((N : E2), x) := φ2_apply _
  rw [hp]
  have ht : (chart2 ((N : E2), x)).2 = 0 := by rw [chart2_t, hN]; ring
  refine ⟨ht, le_antisymm ?_ ?_⟩
  · rw [gauge_le_one_iff, chart2_a, chart2_c, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hN]
    obtain ⟨h0, h1, hv⟩ := hcyl
    constructor
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [show (2 - (1 - 1) * (1 + x.1) / 2) = (2:ℝ) by ring, abs_of_pos (by norm_num)]; linarith
  · rw [one_le_gauge_iff, chart2_a, chart2_c, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hN]
    obtain ⟨⟨h0, h1, hv⟩, hb⟩ := hbd
    rw [show (2 - (1 - 1) * (1 + x.1) / 2) = (2:ℝ) by ring, abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 + x.1)]
    rcases hb with hs | hs | hv1
    · right
      have : ‖x.2‖ = 1 := by
        by_contra hne
        exact hy ⟨hs, lt_of_le_of_ne hv hne⟩
      rw [this]; norm_num
    · left; rw [hs]; norm_num
    · right; rw [hv1]; norm_num

theorem φ3_gauge_lt (m : CellBoundary 3) {w : ClosedCell 2} (hw : ‖(w : E2)‖ < 1) :
    gauge (φ3 ((cellBoundaryInclusion 3 m, w) : StandardHandle 3 2) : Pt) < 1 := by
  set z : E2 × ℝ := ((coneBall.symm (cellBoundaryInclusion 3 m) : cone3) : E2 × ℝ) with hz
  have hzc : z ∈ cone3 := (coneBall.symm (cellBoundaryInclusion 3 m)).2
  have hp : (φ3 ((cellBoundaryInclusion 3 m, w) : StandardHandle 3 2) : Pt) = chart3 (z, (w : E2)) := φ3_apply _
  rw [hp, gauge_lt_one_iff]
  have hw0 : 0 ≤ 2 - z.2 / 2 := by linarith [hzc.2, norm_nonneg z.1]
  show ‖z.1‖ < 2 ∧ ‖(2 - z.2 / 2) • (w : E2)‖ < 2
  refine ⟨by linarith [hzc.2, hzc.1], ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw0]
  calc (2 - z.2 / 2) * ‖(w : E2)‖ ≤ 2 * ‖(w : E2)‖ := mul_le_mul_of_nonneg_right (by linarith [hzc.1]) (norm_nonneg _)
    _ < 2 := by linarith

theorem φ3_rim (m : CellBoundary 3) {w : ClosedCell 2} (hw : ‖(w : E2)‖ = 1)
    (hm : ¬ (‖((coneBall.symm (cellBoundaryInclusion 3 m) : cone3) : E2 × ℝ).1‖ +
      ((coneBall.symm (cellBoundaryInclusion 3 m) : cone3) : E2 × ℝ).2 = 1 ∧
      0 < ((coneBall.symm (cellBoundaryInclusion 3 m) : cone3) : E2 × ℝ).2)) :
    (φ3 ((cellBoundaryInclusion 3 m, w) : StandardHandle 3 2) : Pt) ∈ modelRim := by
  set z : E2 × ℝ := ((coneBall.symm (cellBoundaryInclusion 3 m) : cone3) : E2 × ℝ) with hz
  have hzc : z ∈ cone3 := (coneBall.symm (cellBoundaryInclusion 3 m)).2
  have hbd : z ∈ cone3Boundary :=
    (coneBall_boundary (coneBall.symm (cellBoundaryInclusion 3 m))).mpr (by
      rw [coneBall.apply_symm_apply]; exact m.2)
  have hz2 : z.2 = 0 := by
    rcases hbd.2 with h | h
    · exact h
    · by_contra hne
      exact hm ⟨h, lt_of_le_of_ne hzc.1 (Ne.symm hne)⟩
  have hp : (φ3 ((cellBoundaryInclusion 3 m, w) : StandardHandle 3 2) : Pt) = chart3 (z, (w : E2)) := φ3_apply _
  rw [hp]
  refine ⟨hz2, ?_⟩
  show max ‖z.1‖ ‖(2 - z.2 / 2) • (w : E2)‖ / 2 = 1
  rw [hz2, norm_smul, Real.norm_eq_abs, hw]
  have ha : ‖z.1‖ ≤ 1 := by linarith [hzc.2]
  rw [show (2 - (0:ℝ) / 2) = 2 by ring, abs_of_pos (by norm_num : (0:ℝ) < 2), mul_one,
    max_eq_right (by linarith)]
  norm_num

end Poincare4D.ActualOpenCollaredFootprint
