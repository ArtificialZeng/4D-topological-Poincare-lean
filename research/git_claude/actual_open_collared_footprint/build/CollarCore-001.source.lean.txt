import ReferencePairModel

/-!
# CL-ACTUAL-OPEN-COLLARED-FOOTPRINT: the collar core (CP1 model, CP2/CP3 abstract)

**CP1, the literal model intermediate frontier** `frontier (slab Base ∪ H2) ∩ {t ≥ 0}`.
- The bidisk gauge `max ‖a‖ ‖c‖ / 2`. On the frontier, `gauge ≥ 1` forces the slab top `t = 0`
  (`frontier_t_zero`); `gauge < 1` forces the fixed faces (`faces_of_frontier`).
- `modelFaces_subset`: the fixed faces lie in the frontier. The rim is `{t = 0, gauge = 1}` = faces ∩ {gauge ≥ 1}.
- The model collar is the radial bidisk scaling `scaleBase (1 + r)` of the rim, and
  `modelNbhd ε = frontier ∩ {gauge < 1 + ε} = faces ∪ collar` (`modelNbhd_eq`). This is an open set of the
  FOUR-dimensional frontier, not of `Pt`.
- `φ2_rim`/`φ3_rim`/`φ2_gauge_lt`/`φ3_gauge_lt`: which fixed face points are rim points, from `cylBall`/`coneBall`.

**CP2, abstract outward collars of two meeting tubes** (`TwoTubes`). Two open normal tubes `α₂ : B(λ) × S₂`,
`α₃ : S₃ × B(λ)` with an EXACT product seam `α₂ N y = α₃ m w ↔ y = κ w ∧ m = ρ N` on the ENLARGED balls `λ > 1`.
- The four compact rim pieces (outgoing/incoming, cap/far) carry a collar radius `r ∈ [0, ε]`.
- At the double rim `‖N‖ = 1 = ‖w‖` the outgoing and incoming collars are combined by the corner profile
  `σ r s = s + r (1 - s/ell)₊` and the radial reparametrization `ω`, so that the two collars have the SAME fibres
  (`Φ_eq_iff`).
- The collar map `Φ` is continuous, surjects onto `Om ε \ Xo`, and leaves the closed union exactly when `r > 0`.

**CP3, abstract glue** (`exists_glue`). A homeomorphism `Q` of the closed union onto the fixed faces, rim to rim
and core to core, extends to `Om ε ≃ₜ modelNbhd ε`.
- The collar part comes from `exists_range_homeomorph`: same fibres on a compact parameter space.
- Pasting is over two closed covers.

Nothing here is a hypothesis about the original data; the seam on the enlarged balls is produced downstream.
-/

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


local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- **Two open normal tubes with an OPEN-MARGIN seam.** `α₂` is the outgoing tube `(N, y)`, `α₃` the incoming tube
`(m, w)`, both open embeddings on normal radius `< lam`. They meet EXACTLY along the seam `y = κ w`, `m = ρ N`, for
every normal parameter below `lam`, not only on the closed unit box. -/
structure TwoTubes (W S₂ S₃ : Type*) [TopologicalSpace W] [TopologicalSpace S₂] [TopologicalSpace S₃] where
  lam : ℝ
  one_lt : 1 < lam
  α₂ : E2 → S₂ → W
  α₃ : S₃ → E2 → W
  κ : E2 → S₂
  ρ : E2 → S₃
  emb₂ : IsOpenEmbedding (fun p : ball (0:E2) lam × S₂ => α₂ p.1 p.2)
  emb₃ : IsOpenEmbedding (fun p : S₃ × ball (0:E2) lam => α₃ p.1 p.2)
  embκ : IsOpenEmbedding (fun w : ball (0:E2) lam => κ w)
  embρ : IsOpenEmbedding (fun N : ball (0:E2) lam => ρ N)
  seam : ∀ (N w : E2) (y : S₂) (m : S₃), ‖N‖ < lam → ‖w‖ < lam → (α₂ N y = α₃ m w ↔ y = κ w ∧ m = ρ N)

namespace TwoTubes
variable {W S₂ S₃ : Type*} [TopologicalSpace W] [TopologicalSpace S₂] [TopologicalSpace S₃]
variable (T : TwoTubes W S₂ S₃)

theorem mem_ball_of_le {r : ℝ} {v : E2} (hv : ‖v‖ ≤ r) (hr : r < T.lam) : v ∈ ball (0:E2) T.lam := by
  rw [mem_ball_zero_iff]; linarith

theorem α₂_inj {N N' : E2} {y y' : S₂} (hN : ‖N‖ < T.lam) (hN' : ‖N'‖ < T.lam)
    (h : T.α₂ N y = T.α₂ N' y') : N = N' ∧ y = y' := by
  have := T.emb₂.injective (a₁ := (⟨N, mem_ball_zero_iff.mpr hN⟩, y)) (a₂ := (⟨N', mem_ball_zero_iff.mpr hN'⟩, y')) h
  exact ⟨congrArg (fun q : ball (0:E2) T.lam × S₂ => (q.1 : E2)) this, congrArg Prod.snd this⟩

theorem α₃_inj {w w' : E2} {m m' : S₃} (hw : ‖w‖ < T.lam) (hw' : ‖w'‖ < T.lam)
    (h : T.α₃ m w = T.α₃ m' w') : m = m' ∧ w = w' := by
  have := T.emb₃.injective (a₁ := (m, ⟨w, mem_ball_zero_iff.mpr hw⟩)) (a₂ := (m', ⟨w', mem_ball_zero_iff.mpr hw'⟩)) h
  exact ⟨congrArg Prod.fst this, congrArg (fun q : S₃ × ball (0:E2) T.lam => (q.2 : E2)) this⟩

theorem κ_inj {w w' : E2} (hw : ‖w‖ < T.lam) (hw' : ‖w'‖ < T.lam) (h : T.κ w = T.κ w') : w = w' := by
  have := T.embκ.injective (a₁ := ⟨w, mem_ball_zero_iff.mpr hw⟩) (a₂ := ⟨w', mem_ball_zero_iff.mpr hw'⟩) h
  exact congrArg Subtype.val this

theorem ρ_inj {N N' : E2} (hN : ‖N‖ < T.lam) (hN' : ‖N'‖ < T.lam) (h : T.ρ N = T.ρ N') : N = N' := by
  have := T.embρ.injective (a₁ := ⟨N, mem_ball_zero_iff.mpr hN⟩) (a₂ := ⟨N', mem_ball_zero_iff.mpr hN'⟩) h
  exact congrArg Subtype.val this

/-- The actual closed union `X`, its open part `Xo`, and the `ε`-extended open union. -/
def X : Set W := {p | ∃ N y, ‖N‖ ≤ 1 ∧ T.α₂ N y = p} ∪ {p | ∃ m w, ‖w‖ ≤ 1 ∧ T.α₃ m w = p}
def Xo : Set W := {p | ∃ N y, ‖N‖ < 1 ∧ T.α₂ N y = p} ∪ {p | ∃ m w, ‖w‖ < 1 ∧ T.α₃ m w = p}
def Om (ε : ℝ) : Set W := {p | ∃ N y, ‖N‖ < 1 + ε ∧ T.α₂ N y = p} ∪ {p | ∃ m w, ‖w‖ < 1 + ε ∧ T.α₃ m w = p}

theorem isOpen_tube₂ {r : ℝ} (hr : r ≤ T.lam) : IsOpen {p : W | ∃ N y, ‖N‖ < r ∧ T.α₂ N y = p} := by
  have h := T.emb₂.isOpenMap {q : ball (0:E2) T.lam × S₂ | ‖(q.1 : E2)‖ < r}
    (isOpen_lt ((continuous_subtype_val.comp continuous_fst).norm) continuous_const)
  convert h using 1
  ext p
  constructor
  · rintro ⟨N, y, hN, rfl⟩
    exact ⟨(⟨N, mem_ball_zero_iff.mpr (lt_of_lt_of_le hN hr)⟩, y), hN, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.1, q.2, hq, rfl⟩

theorem isOpen_tube₃ {r : ℝ} (hr : r ≤ T.lam) : IsOpen {p : W | ∃ m w, ‖w‖ < r ∧ T.α₃ m w = p} := by
  have h := T.emb₃.isOpenMap {q : S₃ × ball (0:E2) T.lam | ‖(q.2 : E2)‖ < r}
    (isOpen_lt ((continuous_subtype_val.comp continuous_snd).norm) continuous_const)
  convert h using 1
  ext p
  constructor
  · rintro ⟨m, w, hw, rfl⟩
    exact ⟨(m, ⟨w, mem_ball_zero_iff.mpr (lt_of_lt_of_le hw hr)⟩), hw, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.1, q.2, hq, rfl⟩

theorem isOpen_Xo : IsOpen T.Xo := (T.isOpen_tube₂ T.one_lt.le).union (T.isOpen_tube₃ T.one_lt.le)

theorem isOpen_Om {ε : ℝ} (hε : 1 + ε ≤ T.lam) : IsOpen (T.Om ε) := (T.isOpen_tube₂ hε).union (T.isOpen_tube₃ hε)

/-! ## The four compact rim pieces, parametrized WITHOUT inverse maps -/

/-- The transition width (half the margin). -/
def ell : ℝ := (T.lam - 1) / 2
/-- The collar width (a quarter of the margin). -/
def eps : ℝ := (T.lam - 1) / 4

theorem ell_pos : 0 < T.ell := by unfold ell; linarith [T.one_lt]
theorem eps_pos : 0 < T.eps := by unfold eps; linarith [T.one_lt]
theorem eps_lt_ell : T.eps < T.ell := by unfold eps ell; linarith [T.one_lt]
theorem one_add_ell_lt : 1 + T.ell < T.lam := by unfold ell; linarith [T.one_lt]
theorem ell_add_eps : 1 + T.ell + T.eps < T.lam := by unfold ell eps; linarith [T.one_lt]

/-- Outgoing rim, CAP part: `(u, w)` with `‖u‖ = 1`, `1 ≤ ‖w‖ ≤ 1 + ell`; the point is `α₂ u (κ w)`. -/
def P2c : Set (E2 × E2) := {q | ‖q.1‖ = 1 ∧ 1 ≤ ‖q.2‖ ∧ ‖q.2‖ ≤ 1 + T.ell}
/-- Outgoing rim, FAR part: `(u, y)` with `y` off the open `(1 + ell)`-cap. -/
def P2f : Set (E2 × S₂) := {q | ‖q.1‖ = 1 ∧ ∀ w : E2, ‖w‖ < 1 + T.ell → q.2 ≠ T.κ w}
/-- Incoming rim, CAP part: `(N, w)` with `1 ≤ ‖N‖ ≤ 1 + ell`, `‖w‖ = 1`; the point is `α₃ (ρ N) w`. -/
def P3c : Set (E2 × E2) := {q | 1 ≤ ‖q.1‖ ∧ ‖q.1‖ ≤ 1 + T.ell ∧ ‖q.2‖ = 1}
/-- Incoming rim, FAR part. -/
def P3f : Set (S₃ × E2) := {q | (∀ N : E2, ‖N‖ < 1 + T.ell → q.1 ≠ T.ρ N) ∧ ‖q.2‖ = 1}

/-! ## The corner transition: `σ r s = s + r (1 - s/ell)₊` and the radial reparametrization `ω` -/

/-- The radial push profile: `r` at the corner `s = 0`, the identity for `s ≥ ell`, linear between. -/
def σ (r s : ℝ) : ℝ := s + r * max 0 (1 - s / T.ell)

theorem σ_low {r s : ℝ} (hs : s ≤ T.ell) : T.σ r s = s * (1 - r / T.ell) + r := by
  have h : 0 ≤ 1 - s / T.ell := by rw [sub_nonneg, div_le_one T.ell_pos]; exact hs
  unfold σ; rw [max_eq_right h]
  field_simp
  ring

theorem σ_high {r s : ℝ} (hs : T.ell ≤ s) : T.σ r s = s := by
  have h : 1 - s / T.ell ≤ 0 := by rw [sub_nonpos, one_le_div T.ell_pos]; exact hs
  unfold σ; rw [max_eq_left h, mul_zero, add_zero]

theorem σ_zero (s : ℝ) : T.σ 0 s = s := by unfold σ; ring

theorem σ_corner (r : ℝ) : T.σ r 0 = r := by rw [T.σ_low T.ell_pos.le]; ring

theorem σ_nonneg {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) : 0 ≤ T.σ r s := by
  unfold σ; have := le_max_left 0 (1 - s / T.ell); nlinarith

theorem le_σ {r s : ℝ} (hr : 0 ≤ r) : s ≤ T.σ r s := by
  unfold σ; have := le_max_left 0 (1 - s / T.ell); nlinarith

theorem σ_pos {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (h : 0 < r ∨ 0 < s) : 0 < T.σ r s := by
  rcases eq_or_lt_of_le hs with hs0 | hs0
  · rw [← hs0, T.σ_corner]
    rcases h with h | h
    · exact h
    · rw [← hs0] at h; exact absurd h (lt_irrefl 0)
  · exact lt_of_lt_of_le hs0 (T.le_σ hr)

theorem ell_mul (r : ℝ) : T.ell * (1 - r / T.ell) = T.ell - r := by
  have hne := T.ell_pos.ne'
  have h3 : T.ell * (r / T.ell) = r := by field_simp
  rw [mul_sub, mul_one, h3]

theorem σ_lt_ell {r s : ℝ} (hr : r < T.ell) (_hs0 : 0 ≤ s) (hs : s < T.ell) : T.σ r s < T.ell := by
  rw [T.σ_low hs.le]
  have h1 : 0 < 1 - r / T.ell := by rw [sub_pos, div_lt_one T.ell_pos]; exact hr
  have h2 := T.ell_mul r
  nlinarith

theorem σ_le {r s : ℝ} (hr : 0 ≤ r) (hs0 : 0 ≤ s) : T.σ r s ≤ max (s + r) T.ell := by
  rcases le_or_gt s T.ell with hl | hl
  · rw [T.σ_low hl]
    have : s * (1 - r / T.ell) ≤ s := by
      have : 0 ≤ s * (r / T.ell) := mul_nonneg hs0 (div_nonneg hr T.ell_pos.le)
      nlinarith
    exact le_trans (by linarith) (le_max_left _ _)
  · rw [T.σ_high hl.le]; exact le_trans (by linarith) (le_max_left _ _)

theorem σ_strictMono {r : ℝ} (hr0 : 0 ≤ r) (hr : r < T.ell) {s s' : ℝ} (hs : 0 ≤ s) (hss : s < s') :
    T.σ r s < T.σ r s' := by
  have h1 : 0 < 1 - r / T.ell := by rw [sub_pos, div_lt_one T.ell_pos]; exact hr
  rcases le_or_gt s' T.ell with h' | h'
  · rw [T.σ_low (hss.le.trans h'), T.σ_low h']; nlinarith
  · rcases le_or_gt s T.ell with h | h
    · rw [T.σ_low h, T.σ_high h'.le]
      have : s * (1 - r / T.ell) + r ≤ T.ell := by
        have h2 := T.ell_mul r
        nlinarith
      linarith
    · rw [T.σ_high h.le, T.σ_high h'.le]; exact hss

theorem σ_inj {r : ℝ} (hr0 : 0 ≤ r) (hr : r < T.ell) {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s')
    (h : T.σ r s = T.σ r s') : s = s' := by
  rcases lt_trichotomy s s' with h1 | h1 | h1
  · exact absurd h (T.σ_strictMono hr0 hr hs h1).ne
  · exact h1
  · exact absurd h.symm (T.σ_strictMono hr0 hr hs' h1).ne

/-- The radial reparametrization of the cap annulus. -/
def ω (r : ℝ) (w : E2) : E2 := ((1 + T.σ r (‖w‖ - 1)) / max ‖w‖ (1/2)) • w

theorem ω_eq {r : ℝ} {w : E2} (hw : 1 ≤ ‖w‖) : T.ω r w = ((1 + T.σ r (‖w‖ - 1)) / ‖w‖) • w := by
  unfold ω; rw [max_eq_left (by linarith)]

theorem ω_norm {r : ℝ} (hr : 0 ≤ r) {w : E2} (hw : 1 ≤ ‖w‖) : ‖T.ω r w‖ = 1 + T.σ r (‖w‖ - 1) := by
  have h0 : 0 ≤ ‖w‖ - 1 := by linarith
  have h1 := T.σ_nonneg hr h0
  have h2 : 0 ≤ (1 + T.σ r (‖w‖ - 1)) / ‖w‖ := div_nonneg (by linarith) (by linarith)
  rw [T.ω_eq hw, norm_smul, Real.norm_eq_abs, abs_of_nonneg h2, div_mul_cancel₀ _ (by linarith)]

theorem ω_corner (r : ℝ) {w : E2} (hw : ‖w‖ = 1) : T.ω r w = (1 + r) • w := by
  rw [T.ω_eq hw.ge, hw, sub_self, T.σ_corner, div_one]

theorem ω_zero {w : E2} (hw : 1 ≤ ‖w‖) : T.ω 0 w = w := by
  rw [T.ω_eq hw, T.σ_zero, show 1 + (‖w‖ - 1) = ‖w‖ by ring, div_self (by linarith), one_smul]

theorem ω_high (r : ℝ) {w : E2} (hw : 1 + T.ell ≤ ‖w‖) : T.ω r w = w := by
  rw [T.ω_eq (by linarith [T.ell_pos]), T.σ_high (by linarith), show 1 + (‖w‖ - 1) = ‖w‖ by ring,
    div_self (by linarith [T.ell_pos]), one_smul]

theorem ω_inj {r : ℝ} (hr0 : 0 ≤ r) (hr : r < T.ell) {w w' : E2} (hw : 1 ≤ ‖w‖) (hw' : 1 ≤ ‖w'‖)
    (h : T.ω r w = T.ω r w') : w = w' := by
  have hn := congrArg norm h
  rw [T.ω_norm hr0 hw, T.ω_norm hr0 hw'] at hn
  have hs := T.σ_inj hr0 hr (by linarith) (by linarith) (by linarith : T.σ r (‖w‖ - 1) = T.σ r (‖w'‖ - 1))
  have hnn : ‖w‖ = ‖w'‖ := by linarith
  rw [T.ω_eq hw, T.ω_eq hw', hnn] at h
  have h0 : 0 ≤ ‖w'‖ - 1 := by linarith
  have h1 := T.σ_nonneg hr0 h0
  have hc : (1 + T.σ r (‖w'‖ - 1)) / ‖w'‖ ≠ 0 := div_ne_zero (by linarith) (by linarith)
  exact smul_right_injective E2 hc h

theorem ω_norm_le {r : ℝ} (hr : 0 ≤ r) (hre : r ≤ T.eps) {w : E2} (hw : 1 ≤ ‖w‖) (hw2 : ‖w‖ ≤ 1 + T.ell) :
    ‖T.ω r w‖ < T.lam := by
  rw [T.ω_norm hr hw]
  have h := T.σ_le hr (show 0 ≤ ‖w‖ - 1 by linarith)
  have h2 : max (‖w‖ - 1 + r) T.ell ≤ T.ell + T.eps := max_le (by linarith) (by linarith [T.eps_pos])
  linarith [T.ell_add_eps]

theorem continuous_ω : Continuous fun q : ℝ × E2 => T.ω q.1 q.2 := by
  have hn : Continuous fun q : ℝ × E2 => 1 + T.σ q.1 (‖q.2‖ - 1) := by unfold σ; fun_prop
  have hd : Continuous fun q : ℝ × E2 => max ‖q.2‖ (1/2 : ℝ) := by fun_prop
  have hf : Continuous fun q : ℝ × E2 => (1 + T.σ q.1 (‖q.2‖ - 1)) / max ‖q.2‖ (1/2 : ℝ) :=
    hn.div hd (fun q => (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne')
  exact hf.smul continuous_snd


/-! ## The collar parameter space: the four rim pieces, each with its collar radius `r ∈ [0, eps]` -/

def Q2c : Set ((E2 × E2) × ℝ) := {x | x.1 ∈ T.P2c ∧ 0 ≤ x.2 ∧ x.2 ≤ T.eps}
def Q2f : Set ((E2 × S₂) × ℝ) := {x | x.1 ∈ T.P2f ∧ 0 ≤ x.2 ∧ x.2 ≤ T.eps}
def Q3c : Set ((E2 × E2) × ℝ) := {x | x.1 ∈ T.P3c ∧ 0 ≤ x.2 ∧ x.2 ≤ T.eps}
def Q3f : Set ((S₃ × E2) × ℝ) := {x | x.1 ∈ T.P3f ∧ 0 ≤ x.2 ∧ x.2 ≤ T.eps}

/-- The collar parameter space. -/
abbrev QQ := (T.Q2c ⊕ T.Q2f) ⊕ (T.Q3c ⊕ T.Q3f)

def Φ2c (q : T.Q2c) : W := T.α₂ ((1 + q.1.2) • q.1.1.1) (T.κ (T.ω q.1.2 q.1.1.2))
def Φ2f (q : T.Q2f) : W := T.α₂ ((1 + q.1.2) • q.1.1.1) q.1.1.2
def Φ3c (q : T.Q3c) : W := T.α₃ (T.ρ (T.ω q.1.2 q.1.1.1)) ((1 + q.1.2) • q.1.1.2)
def Φ3f (q : T.Q3f) : W := T.α₃ q.1.1.1 ((1 + q.1.2) • q.1.1.2)

/-- **The collar map.** Far from the corner it pushes the normal radius; on the cap annulus it ALSO moves the sphere
parameter by `ω`, so that at the double-rim corner both pushes are the same diagonal (min-collar) push. -/
def Φ : T.QQ → W := Sum.elim (Sum.elim T.Φ2c T.Φ2f) (Sum.elim T.Φ3c T.Φ3f)

/-- The rim point (radius forgotten). -/
def base : T.QQ → W :=
  Sum.elim (Sum.elim (fun q : T.Q2c => T.α₂ q.1.1.1 (T.κ q.1.1.2)) (fun q : T.Q2f => T.α₂ q.1.1.1 q.1.1.2))
    (Sum.elim (fun q : T.Q3c => T.α₃ (T.ρ q.1.1.1) q.1.1.2) (fun q : T.Q3f => T.α₃ q.1.1.1 q.1.1.2))

/-- The collar radius. -/
def rad : T.QQ → ℝ :=
  Sum.elim (Sum.elim (fun q : T.Q2c => q.1.2) (fun q : T.Q2f => q.1.2))
    (Sum.elim (fun q : T.Q3c => q.1.2) (fun q : T.Q3f => q.1.2))

theorem rad_nonneg (q : T.QQ) : 0 ≤ T.rad q := by
  rcases q with (q | q) | (q | q) <;> exact q.2.2.1

theorem rad_le (q : T.QQ) : T.rad q ≤ T.eps := by
  rcases q with (q | q) | (q | q) <;> exact q.2.2.2

theorem norm_push {r : ℝ} (hr : 0 ≤ r) {u : E2} (hu : ‖u‖ = 1) : ‖(1 + r) • u‖ = 1 + r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), hu, mul_one]

theorem push_lt {r : ℝ} (hr : 0 ≤ r) (hre : r ≤ T.eps) {u : E2} (hu : ‖u‖ = 1) : ‖(1 + r) • u‖ < T.lam := by
  rw [norm_push hr hu]; linarith [T.ell_add_eps, T.ell_pos]

theorem push_lt_ell {r : ℝ} (hr : 0 ≤ r) (hre : r ≤ T.eps) {u : E2} (hu : ‖u‖ = 1) :
    ‖(1 + r) • u‖ < 1 + T.ell := by
  rw [norm_push hr hu]; linarith [T.eps_lt_ell]

theorem lt_lam_of_le_ell {v : E2} (hv : ‖v‖ ≤ 1 + T.ell) : ‖v‖ < T.lam := lt_of_le_of_lt hv T.one_add_ell_lt

theorem unit_of_push {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') {u u' : E2} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1)
    (h : (1 + r) • u = (1 + r') • u') : r = r' ∧ u = u' := by
  have hn := congrArg norm h
  rw [norm_push hr hu, norm_push hr' hu'] at hn
  have hrr : r = r' := by linarith
  subst hrr
  exact ⟨rfl, smul_right_injective E2 (by linarith : (1 + r) ≠ 0) h⟩

/-- Cap-annulus norm bound after the push. -/
theorem ω_ge_ell {r : ℝ} (hr0 : 0 ≤ r) (hr : r < T.ell) {w : E2} (hw1 : 1 ≤ ‖w‖) (hw2 : ‖w‖ ≤ 1 + T.ell)
    (h : 1 + T.ell ≤ ‖T.ω r w‖) : ‖w‖ = 1 + T.ell := by
  rw [T.ω_norm hr0 hw1] at h
  by_contra hne
  have hlt : ‖w‖ - 1 < T.ell := by
    have : ‖w‖ < 1 + T.ell := lt_of_le_of_ne hw2 hne
    linarith
  have := T.σ_lt_ell hr (by linarith) hlt
  linarith


/-! ## The fibres of the collar map: same rim point and same radius -/

theorem far2 {y : S₂} (hy : ∀ w : E2, ‖w‖ < 1 + T.ell → y ≠ T.κ w) {w : E2} (hw : ‖w‖ < 1 + T.ell) :
    y ≠ T.κ w := hy w hw

/-- The corner computation: two pushes meeting through the seam force the corner and equal radii. -/
theorem corner_solve {r r' : ℝ} (hr0 : 0 ≤ r) (hre : r ≤ T.eps) (hr0' : 0 ≤ r') (hre' : r' ≤ T.eps)
    {w N : E2} (hw1 : 1 ≤ ‖w‖) (hw2 : ‖w‖ ≤ 1 + T.ell) (hN1 : 1 ≤ ‖N‖) (hN2 : ‖N‖ ≤ 1 + T.ell)
    (h1 : ‖T.ω r w‖ = 1 + r') (h2 : ‖T.ω r' N‖ = 1 + r) : ‖w‖ = 1 ∧ ‖N‖ = 1 ∧ r = r' := by
  rw [T.ω_norm hr0 hw1, T.σ_low (by linarith)] at h1
  rw [T.ω_norm hr0' hN1, T.σ_low (by linarith)] at h2
  have hk : 0 < 1 - r / T.ell := by rw [sub_pos, div_lt_one T.ell_pos]; linarith [T.eps_lt_ell]
  have hk' : 0 < 1 - r' / T.ell := by rw [sub_pos, div_lt_one T.ell_pos]; linarith [T.eps_lt_ell]
  have hs : 0 ≤ ‖w‖ - 1 := by linarith
  have hs' : 0 ≤ ‖N‖ - 1 := by linarith
  have hsum : (‖w‖ - 1) * (1 - r / T.ell) + (‖N‖ - 1) * (1 - r' / T.ell) = 0 := by linarith
  have ha : (‖w‖ - 1) * (1 - r / T.ell) = 0 := by nlinarith [mul_nonneg hs hk.le, mul_nonneg hs' hk'.le]
  have hb : (‖N‖ - 1) * (1 - r' / T.ell) = 0 := by linarith
  have hw : ‖w‖ - 1 = 0 := (mul_eq_zero.mp ha).resolve_right hk.ne'
  have hN : ‖N‖ - 1 = 0 := (mul_eq_zero.mp hb).resolve_right hk'.ne'
  refine ⟨by linarith, by linarith, ?_⟩
  rw [hw] at h1; linarith

theorem fib_2c_2c (c c' : T.Q2c) (h : T.Φ (.inl (.inl c)) = T.Φ (.inl (.inl c'))) :
    T.rad (.inl (.inl c)) = T.rad (.inl (.inl c')) ∧ T.base (.inl (.inl c)) = T.base (.inl (.inl c')) := by
  obtain ⟨⟨⟨u, w⟩, r⟩, ⟨hu, hw1, hw2⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨u', w'⟩, r'⟩, ⟨hu', hw1', hw2'⟩, hr0', hre'⟩ := c'
  change T.α₂ ((1 + r) • u) (T.κ (T.ω r w)) = T.α₂ ((1 + r') • u') (T.κ (T.ω r' w')) at h
  obtain ⟨h1, h2⟩ := T.α₂_inj (T.push_lt hr0 hre hu) (T.push_lt hr0' hre' hu') h
  obtain ⟨rfl, rfl⟩ := unit_of_push hr0 hr0' hu hu' h1
  have h3 := T.κ_inj (T.ω_norm_le hr0 hre hw1 hw2) (T.ω_norm_le hr0 hre hw1' hw2') h2
  have h4 := T.ω_inj hr0 (lt_of_le_of_lt hre T.eps_lt_ell) hw1 hw1' h3
  subst h4
  exact ⟨rfl, rfl⟩

theorem fib_2c_2f (c : T.Q2c) (c' : T.Q2f) (h : T.Φ (.inl (.inl c)) = T.Φ (.inl (.inr c'))) :
    T.rad (.inl (.inl c)) = T.rad (.inl (.inr c')) ∧ T.base (.inl (.inl c)) = T.base (.inl (.inr c')) := by
  obtain ⟨⟨⟨u, w⟩, r⟩, ⟨hu, hw1, hw2⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨u', y'⟩, r'⟩, ⟨hu', hy'⟩, hr0', hre'⟩ := c'
  change T.α₂ ((1 + r) • u) (T.κ (T.ω r w)) = T.α₂ ((1 + r') • u') y' at h
  obtain ⟨h1, h2⟩ := T.α₂_inj (T.push_lt hr0 hre hu) (T.push_lt hr0' hre' hu') h
  obtain ⟨rfl, rfl⟩ := unit_of_push hr0 hr0' hu hu' h1
  have hge : 1 + T.ell ≤ ‖T.ω r w‖ := by
    by_contra hlt
    exact hy' (T.ω r w) (not_le.mp hlt) h2.symm
  have hwe := T.ω_ge_ell hr0 (lt_of_le_of_lt hre T.eps_lt_ell) hw1 hw2 hge
  rw [T.ω_high r hwe.ge] at h2
  refine ⟨rfl, ?_⟩
  change T.α₂ u (T.κ w) = T.α₂ u y'
  rw [h2]

theorem fib_2f_2f (c c' : T.Q2f) (h : T.Φ (.inl (.inr c)) = T.Φ (.inl (.inr c'))) :
    T.rad (.inl (.inr c)) = T.rad (.inl (.inr c')) ∧ T.base (.inl (.inr c)) = T.base (.inl (.inr c')) := by
  obtain ⟨⟨⟨u, y⟩, r⟩, ⟨hu, hy⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨u', y'⟩, r'⟩, ⟨hu', hy'⟩, hr0', hre'⟩ := c'
  change T.α₂ ((1 + r) • u) y = T.α₂ ((1 + r') • u') y' at h
  obtain ⟨h1, h2⟩ := T.α₂_inj (T.push_lt hr0 hre hu) (T.push_lt hr0' hre' hu') h
  obtain ⟨rfl, rfl⟩ := unit_of_push hr0 hr0' hu hu' h1
  subst h2
  exact ⟨rfl, rfl⟩

theorem fib_3c_3c (c c' : T.Q3c) (h : T.Φ (.inr (.inl c)) = T.Φ (.inr (.inl c'))) :
    T.rad (.inr (.inl c)) = T.rad (.inr (.inl c')) ∧ T.base (.inr (.inl c)) = T.base (.inr (.inl c')) := by
  obtain ⟨⟨⟨N, w⟩, r⟩, ⟨hN1, hN2, hw⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨N', w'⟩, r'⟩, ⟨hN1', hN2', hw'⟩, hr0', hre'⟩ := c'
  change T.α₃ (T.ρ (T.ω r N)) ((1 + r) • w) = T.α₃ (T.ρ (T.ω r' N')) ((1 + r') • w') at h
  obtain ⟨h2, h1⟩ := T.α₃_inj (T.push_lt hr0 hre hw) (T.push_lt hr0' hre' hw') h
  obtain ⟨rfl, rfl⟩ := unit_of_push hr0 hr0' hw hw' h1
  have h3 := T.ρ_inj (T.ω_norm_le hr0 hre hN1 hN2) (T.ω_norm_le hr0 hre hN1' hN2') h2
  have h4 := T.ω_inj hr0 (lt_of_le_of_lt hre T.eps_lt_ell) hN1 hN1' h3
  subst h4
  exact ⟨rfl, rfl⟩

theorem fib_3c_3f (c : T.Q3c) (c' : T.Q3f) (h : T.Φ (.inr (.inl c)) = T.Φ (.inr (.inr c'))) :
    T.rad (.inr (.inl c)) = T.rad (.inr (.inr c')) ∧ T.base (.inr (.inl c)) = T.base (.inr (.inr c')) := by
  obtain ⟨⟨⟨N, w⟩, r⟩, ⟨hN1, hN2, hw⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨m', w'⟩, r'⟩, ⟨hm', hw'⟩, hr0', hre'⟩ := c'
  change T.α₃ (T.ρ (T.ω r N)) ((1 + r) • w) = T.α₃ m' ((1 + r') • w') at h
  obtain ⟨h2, h1⟩ := T.α₃_inj (T.push_lt hr0 hre hw) (T.push_lt hr0' hre' hw') h
  obtain ⟨rfl, rfl⟩ := unit_of_push hr0 hr0' hw hw' h1
  have hge : 1 + T.ell ≤ ‖T.ω r N‖ := by
    by_contra hlt
    exact hm' (T.ω r N) (not_le.mp hlt) h2.symm
  have hNe := T.ω_ge_ell hr0 (lt_of_le_of_lt hre T.eps_lt_ell) hN1 hN2 hge
  rw [T.ω_high r hNe.ge] at h2
  refine ⟨rfl, ?_⟩
  change T.α₃ (T.ρ N) w = T.α₃ m' w
  rw [h2]

theorem fib_3f_3f (c c' : T.Q3f) (h : T.Φ (.inr (.inr c)) = T.Φ (.inr (.inr c'))) :
    T.rad (.inr (.inr c)) = T.rad (.inr (.inr c')) ∧ T.base (.inr (.inr c)) = T.base (.inr (.inr c')) := by
  obtain ⟨⟨⟨m, w⟩, r⟩, ⟨hm, hw⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨m', w'⟩, r'⟩, ⟨hm', hw'⟩, hr0', hre'⟩ := c'
  change T.α₃ m ((1 + r) • w) = T.α₃ m' ((1 + r') • w') at h
  obtain ⟨h2, h1⟩ := T.α₃_inj (T.push_lt hr0 hre hw) (T.push_lt hr0' hre' hw') h
  obtain ⟨rfl, rfl⟩ := unit_of_push hr0 hr0' hw hw' h1
  subst h2
  exact ⟨rfl, rfl⟩

theorem fib_2c_3c (c : T.Q2c) (c' : T.Q3c) (h : T.Φ (.inl (.inl c)) = T.Φ (.inr (.inl c'))) :
    T.rad (.inl (.inl c)) = T.rad (.inr (.inl c')) ∧ T.base (.inl (.inl c)) = T.base (.inr (.inl c')) := by
  obtain ⟨⟨⟨u, w⟩, r⟩, ⟨hu, hw1, hw2⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨N', w'⟩, r'⟩, ⟨hN1', hN2', hw'⟩, hr0', hre'⟩ := c'
  change T.α₂ ((1 + r) • u) (T.κ (T.ω r w)) = T.α₃ (T.ρ (T.ω r' N')) ((1 + r') • w') at h
  obtain ⟨h1, h2⟩ := (T.seam _ _ _ _ (T.push_lt hr0 hre hu) (T.push_lt hr0' hre' hw')).mp h
  have h3 := T.κ_inj (T.ω_norm_le hr0 hre hw1 hw2) (T.push_lt hr0' hre' hw') h1
  have h4 := T.ρ_inj (T.ω_norm_le hr0' hre' hN1' hN2') (T.push_lt hr0 hre hu) h2
  have hn3 : ‖T.ω r w‖ = 1 + r' := by rw [h3, norm_push hr0' hw']
  have hn4 : ‖T.ω r' N'‖ = 1 + r := by rw [h4, norm_push hr0 hu]
  obtain ⟨hw, hN, rfl⟩ := T.corner_solve hr0 hre hr0' hre' hw1 hw2 hN1' hN2' hn3 hn4
  rw [T.ω_corner r hw] at h3
  rw [T.ω_corner r hN] at h4
  have hww : w = w' := smul_right_injective E2 (by linarith : (1 + r) ≠ 0) h3
  have hNu : N' = u := smul_right_injective E2 (by linarith : (1 + r) ≠ 0) h4
  subst hww hNu
  refine ⟨rfl, ?_⟩
  change T.α₂ N' (T.κ w) = T.α₃ (T.ρ N') w
  exact (T.seam _ _ _ _ (by rw [hN]; exact T.one_lt) (by rw [hw]; exact T.one_lt)).mpr ⟨rfl, rfl⟩

theorem fib_2c_3f (c : T.Q2c) (c' : T.Q3f) (h : T.Φ (.inl (.inl c)) = T.Φ (.inr (.inr c'))) : False := by
  obtain ⟨⟨⟨u, w⟩, r⟩, ⟨hu, hw1, hw2⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨m', w'⟩, r'⟩, ⟨hm', hw'⟩, hr0', hre'⟩ := c'
  change T.α₂ ((1 + r) • u) (T.κ (T.ω r w)) = T.α₃ m' ((1 + r') • w') at h
  obtain ⟨_, h2⟩ := (T.seam _ _ _ _ (T.push_lt hr0 hre hu) (T.push_lt hr0' hre' hw')).mp h
  exact hm' _ (T.push_lt_ell hr0 hre hu) h2

theorem fib_2f_3c (c : T.Q2f) (c' : T.Q3c) (h : T.Φ (.inl (.inr c)) = T.Φ (.inr (.inl c'))) : False := by
  obtain ⟨⟨⟨u, y⟩, r⟩, ⟨hu, hy⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨N', w'⟩, r'⟩, ⟨hN1', hN2', hw'⟩, hr0', hre'⟩ := c'
  change T.α₂ ((1 + r) • u) y = T.α₃ (T.ρ (T.ω r' N')) ((1 + r') • w') at h
  obtain ⟨h1, _⟩ := (T.seam _ _ _ _ (T.push_lt hr0 hre hu) (T.push_lt hr0' hre' hw')).mp h
  exact hy _ (T.push_lt_ell hr0' hre' hw') h1

theorem fib_2f_3f (c : T.Q2f) (c' : T.Q3f) (h : T.Φ (.inl (.inr c)) = T.Φ (.inr (.inr c'))) : False := by
  obtain ⟨⟨⟨u, y⟩, r⟩, ⟨hu, hy⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨m', w'⟩, r'⟩, ⟨hm', hw'⟩, hr0', hre'⟩ := c'
  change T.α₂ ((1 + r) • u) y = T.α₃ m' ((1 + r') • w') at h
  obtain ⟨h1, _⟩ := (T.seam _ _ _ _ (T.push_lt hr0 hre hu) (T.push_lt hr0' hre' hw')).mp h
  exact hy _ (T.push_lt_ell hr0' hre' hw') h1

/-- **Fibres of the collar map.** -/
theorem Φ_fibre {q q' : T.QQ} (h : T.Φ q = T.Φ q') : T.rad q = T.rad q' ∧ T.base q = T.base q' := by
  rcases q with (c | c) | (c | c) <;> rcases q' with (c' | c') | (c' | c')
  · exact T.fib_2c_2c c c' h
  · exact T.fib_2c_2f c c' h
  · exact T.fib_2c_3c c c' h
  · exact (T.fib_2c_3f c c' h).elim
  · obtain ⟨h1, h2⟩ := T.fib_2c_2f c' c h.symm; exact ⟨h1.symm, h2.symm⟩
  · exact T.fib_2f_2f c c' h
  · exact (T.fib_2f_3c c c' h).elim
  · exact (T.fib_2f_3f c c' h).elim
  · obtain ⟨h1, h2⟩ := T.fib_2c_3c c' c h.symm; exact ⟨h1.symm, h2.symm⟩
  · exact (T.fib_2f_3c c' c h.symm).elim
  · exact T.fib_3c_3c c c' h
  · exact T.fib_3c_3f c c' h
  · exact (T.fib_2c_3f c' c h.symm).elim
  · exact (T.fib_2f_3f c' c h.symm).elim
  · obtain ⟨h1, h2⟩ := T.fib_3c_3f c' c h.symm; exact ⟨h1.symm, h2.symm⟩
  · exact T.fib_3f_3f c c' h


/-! ## The collar map is constant on rim fibres -/

theorem one_lt_lam' : (1:ℝ) < T.lam := T.one_lt

theorem con_2c_2c (c c' : T.Q2c) (hr : T.rad (.inl (.inl c)) = T.rad (.inl (.inl c')))
    (hb : T.base (.inl (.inl c)) = T.base (.inl (.inl c'))) : T.Φ (.inl (.inl c)) = T.Φ (.inl (.inl c')) := by
  obtain ⟨⟨⟨u, w⟩, r⟩, ⟨hu, hw1, hw2⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨u', w'⟩, r'⟩, ⟨hu', hw1', hw2'⟩, hr0', hre'⟩ := c'
  change r = r' at hr
  change T.α₂ u (T.κ w) = T.α₂ u' (T.κ w') at hb
  obtain ⟨rfl, h2⟩ := T.α₂_inj (by rw [hu]; exact T.one_lt) (by rw [hu']; exact T.one_lt) hb
  have := T.κ_inj (T.lt_lam_of_le_ell hw2) (T.lt_lam_of_le_ell hw2') h2
  subst hr this
  rfl

theorem con_2c_2f (c : T.Q2c) (c' : T.Q2f) (hr : T.rad (.inl (.inl c)) = T.rad (.inl (.inr c')))
    (hb : T.base (.inl (.inl c)) = T.base (.inl (.inr c'))) : T.Φ (.inl (.inl c)) = T.Φ (.inl (.inr c')) := by
  obtain ⟨⟨⟨u, w⟩, r⟩, ⟨hu, hw1, hw2⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨u', y'⟩, r'⟩, ⟨hu', hy'⟩, hr0', hre'⟩ := c'
  change r = r' at hr
  change T.α₂ u (T.κ w) = T.α₂ u' y' at hb
  obtain ⟨rfl, h2⟩ := T.α₂_inj (by rw [hu]; exact T.one_lt) (by rw [hu']; exact T.one_lt) hb
  have hwe : ‖w‖ = 1 + T.ell := by
    by_contra hne
    exact hy' w (lt_of_le_of_ne hw2 hne) h2.symm
  subst hr
  change T.α₂ ((1 + r) • u) (T.κ (T.ω r w)) = T.α₂ ((1 + r) • u) y'
  rw [T.ω_high r hwe.ge, h2]

theorem con_2c_3c (c : T.Q2c) (c' : T.Q3c) (hr : T.rad (.inl (.inl c)) = T.rad (.inr (.inl c')))
    (hb : T.base (.inl (.inl c)) = T.base (.inr (.inl c'))) : T.Φ (.inl (.inl c)) = T.Φ (.inr (.inl c')) := by
  obtain ⟨⟨⟨u, w⟩, r⟩, ⟨hu, hw1, hw2⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨N', w'⟩, r'⟩, ⟨hN1', hN2', hw'⟩, hr0', hre'⟩ := c'
  change r = r' at hr
  change T.α₂ u (T.κ w) = T.α₃ (T.ρ N') w' at hb
  obtain ⟨h1, h2⟩ := (T.seam _ _ _ _ (by rw [hu]; exact T.one_lt) (by rw [hw']; exact T.one_lt)).mp hb
  have hww : w = w' := T.κ_inj (T.lt_lam_of_le_ell hw2) (by rw [hw']; exact T.one_lt) h1
  have hNu : N' = u := T.ρ_inj (T.lt_lam_of_le_ell hN2') (by rw [hu]; exact T.one_lt) h2
  have hu1 : ‖u‖ = 1 := hu
  subst hr
  have hw1' : ‖w‖ = 1 := by rw [hww]; exact hw'
  change T.α₂ ((1 + r) • u) (T.κ (T.ω r w)) = T.α₃ (T.ρ (T.ω r N')) ((1 + r) • w')
  rw [hNu, ← hww, T.ω_corner r hw1', T.ω_corner r hu1]
  exact (T.seam _ _ _ _ (T.push_lt hr0 hre hu1) (T.push_lt hr0 hre hw1')).mpr ⟨rfl, rfl⟩

theorem con_2c_3f (c : T.Q2c) (c' : T.Q3f) (hb : T.base (.inl (.inl c)) = T.base (.inr (.inr c'))) : False := by
  obtain ⟨⟨⟨u, w⟩, r⟩, ⟨hu, hw1, hw2⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨m', w'⟩, r'⟩, ⟨hm', hw'⟩, hr0', hre'⟩ := c'
  change T.α₂ u (T.κ w) = T.α₃ m' w' at hb
  obtain ⟨_, h2⟩ := (T.seam _ _ _ _ (by rw [hu]; exact T.one_lt) (by rw [hw']; exact T.one_lt)).mp hb
  exact hm' u (by rw [hu]; linarith [T.ell_pos]) h2

theorem con_2f_3c (c : T.Q2f) (c' : T.Q3c) (hb : T.base (.inl (.inr c)) = T.base (.inr (.inl c'))) : False := by
  obtain ⟨⟨⟨u, y⟩, r⟩, ⟨hu, hy⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨N', w'⟩, r'⟩, ⟨hN1', hN2', hw'⟩, hr0', hre'⟩ := c'
  change T.α₂ u y = T.α₃ (T.ρ N') w' at hb
  obtain ⟨h1, _⟩ := (T.seam _ _ _ _ (by rw [hu]; exact T.one_lt) (by rw [hw']; exact T.one_lt)).mp hb
  exact hy w' (by rw [hw']; linarith [T.ell_pos]) h1

theorem con_2f_3f (c : T.Q2f) (c' : T.Q3f) (hb : T.base (.inl (.inr c)) = T.base (.inr (.inr c'))) : False := by
  obtain ⟨⟨⟨u, y⟩, r⟩, ⟨hu, hy⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨m', w'⟩, r'⟩, ⟨hm', hw'⟩, hr0', hre'⟩ := c'
  change T.α₂ u y = T.α₃ m' w' at hb
  obtain ⟨h1, _⟩ := (T.seam _ _ _ _ (by rw [hu]; exact T.one_lt) (by rw [hw']; exact T.one_lt)).mp hb
  exact hy w' (by rw [hw']; linarith [T.ell_pos]) h1

theorem con_2f_2f (c c' : T.Q2f) (hr : T.rad (.inl (.inr c)) = T.rad (.inl (.inr c')))
    (hb : T.base (.inl (.inr c)) = T.base (.inl (.inr c'))) : T.Φ (.inl (.inr c)) = T.Φ (.inl (.inr c')) := by
  obtain ⟨⟨⟨u, y⟩, r⟩, ⟨hu, hy⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨u', y'⟩, r'⟩, ⟨hu', hy'⟩, hr0', hre'⟩ := c'
  change r = r' at hr
  change T.α₂ u y = T.α₂ u' y' at hb
  obtain ⟨rfl, rfl⟩ := T.α₂_inj (by rw [hu]; exact T.one_lt) (by rw [hu']; exact T.one_lt) hb
  subst hr
  rfl

theorem con_3c_3c (c c' : T.Q3c) (hr : T.rad (.inr (.inl c)) = T.rad (.inr (.inl c')))
    (hb : T.base (.inr (.inl c)) = T.base (.inr (.inl c'))) : T.Φ (.inr (.inl c)) = T.Φ (.inr (.inl c')) := by
  obtain ⟨⟨⟨N, w⟩, r⟩, ⟨hN1, hN2, hw⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨N', w'⟩, r'⟩, ⟨hN1', hN2', hw'⟩, hr0', hre'⟩ := c'
  change r = r' at hr
  change T.α₃ (T.ρ N) w = T.α₃ (T.ρ N') w' at hb
  obtain ⟨h2, rfl⟩ := T.α₃_inj (by rw [hw]; exact T.one_lt) (by rw [hw']; exact T.one_lt) hb
  have := T.ρ_inj (T.lt_lam_of_le_ell hN2) (T.lt_lam_of_le_ell hN2') h2
  subst hr this
  rfl

theorem con_3c_3f (c : T.Q3c) (c' : T.Q3f) (hr : T.rad (.inr (.inl c)) = T.rad (.inr (.inr c')))
    (hb : T.base (.inr (.inl c)) = T.base (.inr (.inr c'))) : T.Φ (.inr (.inl c)) = T.Φ (.inr (.inr c')) := by
  obtain ⟨⟨⟨N, w⟩, r⟩, ⟨hN1, hN2, hw⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨m', w'⟩, r'⟩, ⟨hm', hw'⟩, hr0', hre'⟩ := c'
  change r = r' at hr
  change T.α₃ (T.ρ N) w = T.α₃ m' w' at hb
  obtain ⟨h2, rfl⟩ := T.α₃_inj (by rw [hw]; exact T.one_lt) (by rw [hw']; exact T.one_lt) hb
  have hNe : ‖N‖ = 1 + T.ell := by
    by_contra hne
    exact hm' N (lt_of_le_of_ne hN2 hne) h2.symm
  subst hr
  change T.α₃ (T.ρ (T.ω r N)) ((1 + r) • w) = T.α₃ m' ((1 + r) • w)
  rw [T.ω_high r hNe.ge, h2]

theorem con_3f_3f (c c' : T.Q3f) (hr : T.rad (.inr (.inr c)) = T.rad (.inr (.inr c')))
    (hb : T.base (.inr (.inr c)) = T.base (.inr (.inr c'))) : T.Φ (.inr (.inr c)) = T.Φ (.inr (.inr c')) := by
  obtain ⟨⟨⟨m, w⟩, r⟩, ⟨hm, hw⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨m', w'⟩, r'⟩, ⟨hm', hw'⟩, hr0', hre'⟩ := c'
  change r = r' at hr
  change T.α₃ m w = T.α₃ m' w' at hb
  obtain ⟨rfl, rfl⟩ := T.α₃_inj (by rw [hw]; exact T.one_lt) (by rw [hw']; exact T.one_lt) hb
  subst hr
  rfl

/-- **The collar map descends to the rim:** equal rim point and radius give the same collar point. -/
theorem Φ_congr {q q' : T.QQ} (hr : T.rad q = T.rad q') (hb : T.base q = T.base q') : T.Φ q = T.Φ q' := by
  rcases q with (c | c) | (c | c) <;> rcases q' with (c' | c') | (c' | c')
  · exact T.con_2c_2c c c' hr hb
  · exact T.con_2c_2f c c' hr hb
  · exact T.con_2c_3c c c' hr hb
  · exact (T.con_2c_3f c c' hb).elim
  · exact (T.con_2c_2f c' c hr.symm hb.symm).symm
  · exact T.con_2f_2f c c' hr hb
  · exact (T.con_2f_3c c c' hb).elim
  · exact (T.con_2f_3f c c' hb).elim
  · exact (T.con_2c_3c c' c hr.symm hb.symm).symm
  · exact (T.con_2f_3c c' c hb.symm).elim
  · exact T.con_3c_3c c c' hr hb
  · exact T.con_3c_3f c c' hr hb
  · exact (T.con_2c_3f c' c hb.symm).elim
  · exact (T.con_2f_3f c' c hb.symm).elim
  · exact (T.con_3c_3f c' c hr.symm hb.symm).symm
  · exact T.con_3f_3f c c' hr hb

theorem Φ_eq_iff {q q' : T.QQ} : T.Φ q = T.Φ q' ↔ T.rad q = T.rad q' ∧ T.base q = T.base q' :=
  ⟨T.Φ_fibre, fun h => T.Φ_congr h.1 h.2⟩


/-! ## The collar fills `Om ∖ Xo`, and leaves `X` for `r > 0` -/

theorem unit_exists {v : E2} (hv : 1 ≤ ‖v‖) : ∃ u : E2, ‖u‖ = 1 ∧ (1 + (‖v‖ - 1)) • u = v := by
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
  · rw [show 1 + (‖v‖ - 1) = ‖v‖ by ring, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]

/-- Inverting the transition: every `v` with `1 + r ≤ ‖v‖ < 1 + ell` is `ω r v₁` for a cap-annulus `v₁`. -/
theorem ω_solve {r : ℝ} (hr0 : 0 ≤ r) (_hr : r ≤ T.eps) {v : E2} (hv1 : 1 + r ≤ ‖v‖) (hv2 : ‖v‖ < 1 + T.ell) :
    ∃ v₁ : E2, 1 ≤ ‖v₁‖ ∧ ‖v₁‖ ≤ 1 + T.ell ∧ T.ω r v₁ = v := by
  have hk : 0 < 1 - r / T.ell := by rw [sub_pos, div_lt_one T.ell_pos]; linarith [T.eps_lt_ell]
  have hv0 : 0 < ‖v‖ := by linarith
  set s := (‖v‖ - 1 - r) / (1 - r / T.ell) with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hk.le
  have hsk : s * (1 - r / T.ell) = ‖v‖ - 1 - r := by rw [hs]; field_simp
  have hsl : s ≤ T.ell := by
    have h2 := T.ell_mul r
    by_contra hlt
    push Not at hlt
    have : T.ell * (1 - r / T.ell) < s * (1 - r / T.ell) := mul_lt_mul_of_pos_right hlt hk
    linarith
  set v₁ := ((1 + s) / ‖v‖) • v with hv₁
  have hn : ‖v₁‖ = 1 + s := by
    rw [hv₁, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hv0), div_mul_cancel₀ _ hv0.ne']
  refine ⟨v₁, by linarith, by linarith, ?_⟩
  rw [T.ω_eq (by linarith), hn, show 1 + s - 1 = s by ring, T.σ_low hsl, hsk, hv₁, smul_smul]
  have h1s : (1 + s) ≠ 0 := by linarith
  rw [show (1 + (‖v‖ - 1 - r + r)) = ‖v‖ by ring, div_mul_div_comm, mul_comm ‖v‖ (1 + s),
    div_self (mul_ne_zero h1s hv0.ne'), one_smul]

theorem base_mem_X (q : T.QQ) : T.base q ∈ T.X := by
  rcases q with (⟨⟨⟨u, w⟩, r⟩, ⟨hu, _, _⟩, _⟩ | ⟨⟨⟨u, y⟩, r⟩, ⟨hu, _⟩, _⟩) |
    (⟨⟨⟨N, w⟩, r⟩, ⟨_, _, hw⟩, _⟩ | ⟨⟨⟨m, w⟩, r⟩, ⟨_, hw⟩, _⟩)
  · exact Or.inl ⟨u, T.κ w, hu.le, rfl⟩
  · exact Or.inl ⟨u, y, hu.le, rfl⟩
  · exact Or.inr ⟨T.ρ N, w, hw.le, rfl⟩
  · exact Or.inr ⟨m, w, hw.le, rfl⟩

/-- A push of radius `r > 0` leaves the closed union. -/
theorem Φ_not_mem_X {q : T.QQ} (hq : 0 < T.rad q) : T.Φ q ∉ T.X := by
  rcases q with (⟨⟨⟨u, w⟩, r⟩, ⟨hu, hw1, hw2⟩, hr0, hre⟩ | ⟨⟨⟨u, y⟩, r⟩, ⟨hu, hy⟩, hr0, hre⟩) |
    (⟨⟨⟨N, w⟩, r⟩, ⟨hN1, hN2, hw⟩, hr0, hre⟩ | ⟨⟨⟨m, w⟩, r⟩, ⟨hm, hw⟩, hr0, hre⟩)
  all_goals change 0 < r at hq
  · change T.α₂ ((1 + r) • u) (T.κ (T.ω r w)) ∉ T.X
    rintro (⟨N', y', hN', h⟩ | ⟨m', w', hw', h⟩)
    · obtain ⟨h1, _⟩ := T.α₂_inj (lt_of_le_of_lt hN' T.one_lt) (T.push_lt hr0 hre hu) h
      have := congrArg norm h1
      rw [norm_push hr0 hu] at this; linarith
    · obtain ⟨h1, _⟩ := (T.seam _ _ _ _ (T.push_lt hr0 hre hu) (lt_of_le_of_lt hw' T.one_lt)).mp h.symm
      have h3 := T.κ_inj (T.ω_norm_le hr0 hre hw1 hw2) (lt_of_le_of_lt hw' T.one_lt) h1
      have hn := congrArg norm h3
      rw [T.ω_norm hr0 hw1] at hn
      have := T.σ_pos hr0 (show 0 ≤ ‖w‖ - 1 by linarith) (Or.inl hq)
      linarith
  · change T.α₂ ((1 + r) • u) y ∉ T.X
    rintro (⟨N', y', hN', h⟩ | ⟨m', w', hw', h⟩)
    · obtain ⟨h1, _⟩ := T.α₂_inj (lt_of_le_of_lt hN' T.one_lt) (T.push_lt hr0 hre hu) h
      have := congrArg norm h1
      rw [norm_push hr0 hu] at this; linarith
    · obtain ⟨h1, _⟩ := (T.seam _ _ _ _ (T.push_lt hr0 hre hu) (lt_of_le_of_lt hw' T.one_lt)).mp h.symm
      exact hy w' (by linarith [T.ell_pos]) h1
  · change T.α₃ (T.ρ (T.ω r N)) ((1 + r) • w) ∉ T.X
    rintro (⟨N', y', hN', h⟩ | ⟨m', w', hw', h⟩)
    · obtain ⟨_, h2⟩ := (T.seam _ _ _ _ (lt_of_le_of_lt hN' T.one_lt) (T.push_lt hr0 hre hw)).mp h
      have h3 := T.ρ_inj (T.ω_norm_le hr0 hre hN1 hN2) (lt_of_le_of_lt hN' T.one_lt) h2
      have hn := congrArg norm h3
      rw [T.ω_norm hr0 hN1] at hn
      have := T.σ_pos hr0 (show 0 ≤ ‖N‖ - 1 by linarith) (Or.inl hq)
      linarith
    · obtain ⟨_, h1⟩ := T.α₃_inj (lt_of_le_of_lt hw' T.one_lt) (T.push_lt hr0 hre hw) h
      have := congrArg norm h1
      rw [norm_push hr0 hw] at this; linarith
  · change T.α₃ m ((1 + r) • w) ∉ T.X
    rintro (⟨N', y', hN', h⟩ | ⟨m', w', hw', h⟩)
    · obtain ⟨_, h2⟩ := (T.seam _ _ _ _ (lt_of_le_of_lt hN' T.one_lt) (T.push_lt hr0 hre hw)).mp h
      exact hm N' (by linarith [T.ell_pos]) h2
    · obtain ⟨_, h1⟩ := T.α₃_inj (lt_of_le_of_lt hw' T.one_lt) (T.push_lt hr0 hre hw) h
      have := congrArg norm h1
      rw [norm_push hr0 hw] at this; linarith

theorem Φ_rad_zero {q : T.QQ} (hq : T.rad q = 0) : T.Φ q = T.base q := by
  rcases q with (⟨⟨⟨u, w⟩, r⟩, ⟨hu, hw1, hw2⟩, hr0, hre⟩ | ⟨⟨⟨u, y⟩, r⟩, ⟨hu, hy⟩, hr0, hre⟩) |
    (⟨⟨⟨N, w⟩, r⟩, ⟨hN1, hN2, hw⟩, hr0, hre⟩ | ⟨⟨⟨m, w⟩, r⟩, ⟨hm, hw⟩, hr0, hre⟩)
  all_goals change r = 0 at hq
  all_goals subst hq
  · change T.α₂ ((1 + 0) • u) (T.κ (T.ω 0 w)) = T.α₂ u (T.κ w)
    rw [T.ω_zero hw1, add_zero, one_smul]
  · change T.α₂ ((1 + 0) • u) y = T.α₂ u y
    rw [add_zero, one_smul]
  · change T.α₃ (T.ρ (T.ω 0 N)) ((1 + 0) • w) = T.α₃ (T.ρ N) w
    rw [T.ω_zero hN1, add_zero, one_smul]
  · change T.α₃ m ((1 + 0) • w) = T.α₃ m w
    rw [add_zero, one_smul]

theorem base_not_mem_Xo (q : T.QQ) : T.base q ∉ T.Xo := by
  rcases q with (⟨⟨⟨u, w⟩, r⟩, ⟨hu, hw1, hw2⟩, hr0, hre⟩ | ⟨⟨⟨u, y⟩, r⟩, ⟨hu, hy⟩, hr0, hre⟩) |
    (⟨⟨⟨N, w⟩, r⟩, ⟨hN1, hN2, hw⟩, hr0, hre⟩ | ⟨⟨⟨m, w⟩, r⟩, ⟨hm, hw⟩, hr0, hre⟩)
  · change T.α₂ u (T.κ w) ∉ T.Xo
    rintro (⟨N', y', hN', h⟩ | ⟨m', w', hw', h⟩)
    · obtain ⟨h1, _⟩ := T.α₂_inj (lt_trans hN' T.one_lt) (by rw [hu]; exact T.one_lt) h
      rw [h1] at hN'; linarith
    · obtain ⟨h1, _⟩ := (T.seam _ _ _ _ (by rw [hu]; exact T.one_lt) (lt_trans hw' T.one_lt)).mp h.symm
      have := T.κ_inj (T.lt_lam_of_le_ell hw2) (lt_trans hw' T.one_lt) h1
      rw [this] at hw1; linarith
  · change T.α₂ u y ∉ T.Xo
    rintro (⟨N', y', hN', h⟩ | ⟨m', w', hw', h⟩)
    · obtain ⟨h1, _⟩ := T.α₂_inj (lt_trans hN' T.one_lt) (by rw [hu]; exact T.one_lt) h
      rw [h1] at hN'; linarith
    · obtain ⟨h1, _⟩ := (T.seam _ _ _ _ (by rw [hu]; exact T.one_lt) (lt_trans hw' T.one_lt)).mp h.symm
      exact hy w' (by linarith [T.ell_pos]) h1
  · change T.α₃ (T.ρ N) w ∉ T.Xo
    rintro (⟨N', y', hN', h⟩ | ⟨m', w', hw', h⟩)
    · obtain ⟨_, h2⟩ := (T.seam _ _ _ _ (lt_trans hN' T.one_lt) (by rw [hw]; exact T.one_lt)).mp h
      have := T.ρ_inj (T.lt_lam_of_le_ell hN2) (lt_trans hN' T.one_lt) h2
      rw [this] at hN1; linarith
    · obtain ⟨_, h1⟩ := T.α₃_inj (lt_trans hw' T.one_lt) (by rw [hw]; exact T.one_lt) h
      rw [h1] at hw'; linarith
  · change T.α₃ m w ∉ T.Xo
    rintro (⟨N', y', hN', h⟩ | ⟨m', w', hw', h⟩)
    · obtain ⟨_, h2⟩ := (T.seam _ _ _ _ (lt_trans hN' T.one_lt) (by rw [hw]; exact T.one_lt)).mp h
      exact hm N' (by linarith [T.ell_pos]) h2
    · obtain ⟨_, h1⟩ := T.α₃_inj (lt_trans hw' T.one_lt) (by rw [hw]; exact T.one_lt) h
      rw [h1] at hw'; linarith

theorem Φ_not_mem_Xo (q : T.QQ) : T.Φ q ∉ T.Xo := by
  rcases eq_or_lt_of_le (T.rad_nonneg q) with h | h
  · rw [T.Φ_rad_zero h.symm]; exact T.base_not_mem_Xo q
  · exact fun hx => T.Φ_not_mem_X h ((Or.elim hx (fun ⟨N, y, hN, e⟩ => Or.inl ⟨N, y, hN.le, e⟩)
      (fun ⟨m, w, hw, e⟩ => Or.inr ⟨m, w, hw.le, e⟩)))

theorem Φ_mem_Om {q : T.QQ} (hq : T.rad q < T.eps) : T.Φ q ∈ T.Om T.eps := by
  rcases q with (⟨⟨⟨u, w⟩, r⟩, ⟨hu, hw1, hw2⟩, hr0, hre⟩ | ⟨⟨⟨u, y⟩, r⟩, ⟨hu, hy⟩, hr0, hre⟩) |
    (⟨⟨⟨N, w⟩, r⟩, ⟨hN1, hN2, hw⟩, hr0, hre⟩ | ⟨⟨⟨m, w⟩, r⟩, ⟨hm, hw⟩, hr0, hre⟩)
  all_goals change r < T.eps at hq
  · exact Or.inl ⟨_, _, by rw [norm_push hr0 hu]; linarith, rfl⟩
  · exact Or.inl ⟨_, _, by rw [norm_push hr0 hu]; linarith, rfl⟩
  · exact Or.inr ⟨_, _, by rw [norm_push hr0 hw]; linarith, rfl⟩
  · exact Or.inr ⟨_, _, by rw [norm_push hr0 hw]; linarith, rfl⟩


/-- A cap-2 parameter with push radius `r`, solving for the cap point. -/
theorem exists_cap2 {r : ℝ} (hr0 : 0 ≤ r) (hre : r < T.eps) {u w₀ : E2} (hu : ‖u‖ = 1)
    (hw1 : 1 + r ≤ ‖w₀‖) (hw2 : ‖w₀‖ < 1 + T.ell) :
    ∃ q : T.QQ, T.rad q < T.eps ∧ T.Φ q = T.α₂ ((1 + r) • u) (T.κ w₀) := by
  obtain ⟨w₁, h1, h2, h3⟩ := T.ω_solve hr0 hre.le hw1 hw2
  exact ⟨.inl (.inl ⟨((u, w₁), r), ⟨hu, h1, h2⟩, hr0, hre.le⟩), hre, by
    change T.α₂ ((1 + r) • u) (T.κ (T.ω r w₁)) = _
    rw [h3]⟩

theorem exists_cap3 {r : ℝ} (hr0 : 0 ≤ r) (hre : r < T.eps) {w N₀ : E2} (hw : ‖w‖ = 1)
    (hN1 : 1 + r ≤ ‖N₀‖) (hN2 : ‖N₀‖ < 1 + T.ell) :
    ∃ q : T.QQ, T.rad q < T.eps ∧ T.Φ q = T.α₃ (T.ρ N₀) ((1 + r) • w) := by
  obtain ⟨N₁, h1, h2, h3⟩ := T.ω_solve hr0 hre.le hN1 hN2
  exact ⟨.inr (.inl ⟨((N₁, w), r), ⟨h1, h2, hw⟩, hr0, hre.le⟩), hre, by
    change T.α₃ (T.ρ (T.ω r N₁)) ((1 + r) • w) = _
    rw [h3]⟩

/-- **The collar fills `Om ∖ Xo`.** -/
theorem exists_Φ {p : W} (hp : p ∈ T.Om T.eps) (hpo : p ∉ T.Xo) : ∃ q : T.QQ, T.rad q < T.eps ∧ T.Φ q = p := by
  have hεl := T.eps_lt_ell
  rcases hp with ⟨N, y, hN, rfl⟩ | ⟨m, w, hw, rfl⟩
  · -- outgoing chart
    have hN1 : 1 ≤ ‖N‖ := by
      by_contra h; exact hpo (Or.inl ⟨N, y, not_le.mp h, rfl⟩)
    obtain ⟨u, hu, hNu⟩ := unit_exists hN1
    set r := ‖N‖ - 1 with hr
    have hr0 : 0 ≤ r := by linarith
    have hre : r < T.eps := by linarith
    by_cases hy : ∃ w₀ : E2, ‖w₀‖ < 1 + T.ell ∧ y = T.κ w₀
    · obtain ⟨w₀, hw₀, rfl⟩ := hy
      have hw₀1 : 1 ≤ ‖w₀‖ := by
        by_contra h
        have h' : ‖w₀‖ < 1 := not_le.mp h
        have hs := (T.seam N w₀ (T.κ w₀) (T.ρ N) (by linarith [T.ell_add_eps, T.ell_pos])
          (by linarith [T.one_add_ell_lt])).mpr ⟨rfl, rfl⟩
        exact hpo (Or.inr ⟨T.ρ N, w₀, h', hs.symm⟩)
      rcases le_or_gt (1 + r) ‖w₀‖ with hrw | hrw
      · obtain ⟨q, hq, hΦ⟩ := T.exists_cap2 hr0 hre hu hrw hw₀
        exact ⟨q, hq, by rw [hΦ, hNu]⟩
      · -- the incoming collar near the corner
        obtain ⟨wh, hwh, hwu⟩ := unit_exists hw₀1
        have hseam := (T.seam N w₀ (T.κ w₀) (T.ρ N) (by linarith [T.ell_add_eps, T.ell_pos])
          (by linarith [T.one_add_ell_lt])).mpr ⟨rfl, rfl⟩
        obtain ⟨q, hq, hΦ⟩ := T.exists_cap3 (r := ‖w₀‖ - 1) (by linarith) (by linarith) hwh
          (show 1 + (‖w₀‖ - 1) ≤ ‖N‖ by linarith) (by linarith)
        exact ⟨q, hq, by rw [hΦ, hwu, hseam]⟩
    · push Not at hy
      exact ⟨.inl (.inr ⟨((u, y), r), ⟨hu, fun w₀ hw₀ => hy w₀ hw₀⟩, hr0, hre.le⟩), hre, by
        change T.α₂ ((1 + r) • u) y = _
        rw [hNu]⟩
  · -- incoming chart
    have hw1 : 1 ≤ ‖w‖ := by
      by_contra h; exact hpo (Or.inr ⟨m, w, not_le.mp h, rfl⟩)
    obtain ⟨wh, hwh, hwu⟩ := unit_exists hw1
    set r := ‖w‖ - 1 with hr
    have hr0 : 0 ≤ r := by linarith
    have hre : r < T.eps := by linarith
    by_cases hm : ∃ N₀ : E2, ‖N₀‖ < 1 + T.ell ∧ m = T.ρ N₀
    · obtain ⟨N₀, hN₀, rfl⟩ := hm
      have hN₀1 : 1 ≤ ‖N₀‖ := by
        by_contra h
        have h' : ‖N₀‖ < 1 := not_le.mp h
        have hs := (T.seam N₀ w (T.κ w) (T.ρ N₀) (by linarith [T.one_add_ell_lt])
          (by linarith [T.ell_add_eps, T.ell_pos])).mpr ⟨rfl, rfl⟩
        exact hpo (Or.inl ⟨N₀, T.κ w, h', hs⟩)
      rcases le_or_gt (1 + r) ‖N₀‖ with hrN | hrN
      · obtain ⟨q, hq, hΦ⟩ := T.exists_cap3 hr0 hre hwh hrN hN₀
        exact ⟨q, hq, by rw [hΦ, hwu]⟩
      · obtain ⟨u, hu, hNu⟩ := unit_exists hN₀1
        have hseam := (T.seam N₀ w (T.κ w) (T.ρ N₀) (by linarith [T.one_add_ell_lt])
          (by linarith [T.ell_add_eps, T.ell_pos])).mpr ⟨rfl, rfl⟩
        obtain ⟨q, hq, hΦ⟩ := T.exists_cap2 (r := ‖N₀‖ - 1) (by linarith) (by linarith) hu
          (show 1 + (‖N₀‖ - 1) ≤ ‖w‖ by linarith) (by linarith)
        exact ⟨q, hq, by rw [hΦ, hNu, hseam]⟩
    · push Not at hm
      exact ⟨.inr (.inr ⟨((m, wh), r), ⟨fun N₀ hN₀ => hm N₀ hN₀, hwh⟩, hr0, hre.le⟩), hre, by
        change T.α₃ m ((1 + r) • wh) = _
        rw [hwu]⟩


/-! ## Continuity and compactness of the collar parameter space -/

theorem continuous_ω_comp {X : Type*} [TopologicalSpace X] {f : X → ℝ} {g : X → E2} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => T.ω (f x) (g x) := by
  have hn : Continuous fun x => 1 + T.σ (f x) (‖g x‖ - 1) := by
    unfold σ
    exact continuous_const.add ((hg.norm.sub continuous_const).add (hf.mul (continuous_const.max
      (continuous_const.sub ((hg.norm.sub continuous_const).div_const _)))))
  have hd : Continuous fun x => max ‖g x‖ (1/2 : ℝ) := hg.norm.max continuous_const
  have hq : Continuous fun x => (1 + T.σ (f x) (‖g x‖ - 1)) / max ‖g x‖ (1/2 : ℝ) :=
    hn.div hd (fun x => (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne')
  exact hq.smul hg

theorem continuous_Φ2c : Continuous T.Φ2c := by
  have hA : Continuous fun q : T.Q2c => (⟨(1 + q.1.2) • q.1.1.1, mem_ball_zero_iff.mpr
      (T.push_lt q.2.2.1 q.2.2.2 q.2.1.1)⟩ : ball (0:E2) T.lam) := by
    apply Continuous.subtype_mk; fun_prop
  have hB : Continuous fun q : T.Q2c => (⟨T.ω q.1.2 q.1.1.2, mem_ball_zero_iff.mpr
      (T.ω_norm_le q.2.2.1 q.2.2.2 q.2.1.2.1 q.2.1.2.2)⟩ : ball (0:E2) T.lam) := by
    apply Continuous.subtype_mk
    exact T.continuous_ω_comp (by fun_prop) (by fun_prop)
  exact T.emb₂.continuous.comp (hA.prodMk (T.embκ.continuous.comp hB))

theorem continuous_Φ2f : Continuous T.Φ2f := by
  have hA : Continuous fun q : T.Q2f => (⟨(1 + q.1.2) • q.1.1.1, mem_ball_zero_iff.mpr
      (T.push_lt q.2.2.1 q.2.2.2 q.2.1.1)⟩ : ball (0:E2) T.lam) := by
    apply Continuous.subtype_mk; fun_prop
  have hY : Continuous fun q : T.Q2f => q.1.1.2 := (continuous_snd.comp continuous_fst).comp continuous_subtype_val
  exact T.emb₂.continuous.comp (hA.prodMk hY)

theorem continuous_Φ3c : Continuous T.Φ3c := by
  have hA : Continuous fun q : T.Q3c => (⟨(1 + q.1.2) • q.1.1.2, mem_ball_zero_iff.mpr
      (T.push_lt q.2.2.1 q.2.2.2 q.2.1.2.2)⟩ : ball (0:E2) T.lam) := by
    apply Continuous.subtype_mk; fun_prop
  have hB : Continuous fun q : T.Q3c => (⟨T.ω q.1.2 q.1.1.1, mem_ball_zero_iff.mpr
      (T.ω_norm_le q.2.2.1 q.2.2.2 q.2.1.1 q.2.1.2.1)⟩ : ball (0:E2) T.lam) := by
    apply Continuous.subtype_mk
    exact T.continuous_ω_comp (by fun_prop) (by fun_prop)
  exact T.emb₃.continuous.comp ((T.embρ.continuous.comp hB).prodMk hA)

theorem continuous_Φ3f : Continuous T.Φ3f := by
  have hA : Continuous fun q : T.Q3f => (⟨(1 + q.1.2) • q.1.1.2, mem_ball_zero_iff.mpr
      (T.push_lt q.2.2.1 q.2.2.2 q.2.1.2)⟩ : ball (0:E2) T.lam) := by
    apply Continuous.subtype_mk; fun_prop
  have hM : Continuous fun q : T.Q3f => q.1.1.1 := (continuous_fst.comp continuous_fst).comp continuous_subtype_val
  exact T.emb₃.continuous.comp (hM.prodMk hA)

theorem continuous_Φ : Continuous T.Φ :=
  (T.continuous_Φ2c.sumElim T.continuous_Φ2f).sumElim (T.continuous_Φ3c.sumElim T.continuous_Φ3f)

theorem continuous_rad : Continuous T.rad :=
  ((continuous_snd.comp continuous_subtype_val).sumElim (continuous_snd.comp continuous_subtype_val)).sumElim
    ((continuous_snd.comp continuous_subtype_val).sumElim (continuous_snd.comp continuous_subtype_val))

theorem isOpen_capImage₂ : IsOpen {y : S₂ | ∃ w : E2, ‖w‖ < 1 + T.ell ∧ y = T.κ w} := by
  have h := T.embκ.isOpenMap {w : ball (0:E2) T.lam | ‖(w : E2)‖ < 1 + T.ell}
    (isOpen_lt (continuous_subtype_val.norm) continuous_const)
  convert h using 1
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨w, mem_ball_zero_iff.mpr (lt_trans hw T.one_add_ell_lt)⟩, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hw, rfl⟩

theorem isOpen_capImage₃ : IsOpen {m : S₃ | ∃ N : E2, ‖N‖ < 1 + T.ell ∧ m = T.ρ N} := by
  have h := T.embρ.isOpenMap {w : ball (0:E2) T.lam | ‖(w : E2)‖ < 1 + T.ell}
    (isOpen_lt (continuous_subtype_val.norm) continuous_const)
  convert h using 1
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨w, mem_ball_zero_iff.mpr (lt_trans hw T.one_add_ell_lt)⟩, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hw, rfl⟩

theorem isCompact_Icc_eps : IsCompact (Icc (0:ℝ) T.eps) := isCompact_Icc

theorem isCompact_Q2c : IsCompact T.Q2c := by
  have hK : IsCompact ((sphere (0:E2) 1 ×ˢ closedBall (0:E2) (1 + T.ell)) ×ˢ Icc (0:ℝ) T.eps) :=
    ((isCompact_sphere _ _).prod (isCompact_closedBall _ _)).prod isCompact_Icc
  refine hK.of_isClosed_subset ?_ ?_
  · have c1 : Continuous fun x : (E2 × E2) × ℝ => ‖x.1.1‖ := by fun_prop
    have c2 : Continuous fun x : (E2 × E2) × ℝ => ‖x.1.2‖ := by fun_prop
    have c3 : Continuous fun x : (E2 × E2) × ℝ => x.2 := continuous_snd
    exact ((isClosed_eq c1 continuous_const).inter ((isClosed_le continuous_const c2).inter
      (isClosed_le c2 continuous_const))).inter ((isClosed_le continuous_const c3).inter
      (isClosed_le c3 continuous_const))
  · rintro x ⟨⟨h1, h2, h3⟩, h4, h5⟩
    exact ⟨⟨mem_sphere_zero_iff_norm.mpr h1, mem_closedBall_zero_iff.mpr h3⟩, h4, h5⟩

theorem isCompact_Q3c : IsCompact T.Q3c := by
  have hK : IsCompact ((closedBall (0:E2) (1 + T.ell) ×ˢ sphere (0:E2) 1) ×ˢ Icc (0:ℝ) T.eps) :=
    ((isCompact_closedBall _ _).prod (isCompact_sphere _ _)).prod isCompact_Icc
  refine hK.of_isClosed_subset ?_ ?_
  · have c1 : Continuous fun x : (E2 × E2) × ℝ => ‖x.1.1‖ := by fun_prop
    have c2 : Continuous fun x : (E2 × E2) × ℝ => ‖x.1.2‖ := by fun_prop
    have c3 : Continuous fun x : (E2 × E2) × ℝ => x.2 := continuous_snd
    exact ((isClosed_le continuous_const c1).inter ((isClosed_le c1 continuous_const).inter
      (isClosed_eq c2 continuous_const))).inter ((isClosed_le continuous_const c3).inter
      (isClosed_le c3 continuous_const))
  · rintro x ⟨⟨h1, h2, h3⟩, h4, h5⟩
    exact ⟨⟨mem_closedBall_zero_iff.mpr h2, mem_sphere_zero_iff_norm.mpr h3⟩, h4, h5⟩

theorem isCompact_Q2f [CompactSpace S₂] : IsCompact T.Q2f := by
  have hK : IsCompact ((sphere (0:E2) 1 ×ˢ (univ : Set S₂)) ×ˢ Icc (0:ℝ) T.eps) :=
    ((isCompact_sphere _ _).prod isCompact_univ).prod isCompact_Icc
  refine hK.of_isClosed_subset ?_ ?_
  · have c1 : Continuous fun x : (E2 × S₂) × ℝ => ‖x.1.1‖ := by fun_prop
    have c3 : Continuous fun x : (E2 × S₂) × ℝ => x.2 := continuous_snd
    have hcl : IsClosed {x : (E2 × S₂) × ℝ | ∀ w : E2, ‖w‖ < 1 + T.ell → x.1.2 ≠ T.κ w} := by
      have := (T.isOpen_capImage₂.isClosed_compl).preimage (continuous_snd.comp continuous_fst :
        Continuous fun x : (E2 × S₂) × ℝ => x.1.2)
      convert this using 1
      ext x
      simp only [Set.mem_ofPred_eq, mem_preimage, mem_compl_iff, not_exists, not_and]
      exact ⟨fun h w hw e => h w hw e, fun h w hw e => h w hw e⟩
    exact ((isClosed_eq c1 continuous_const).inter hcl).inter ((isClosed_le continuous_const c3).inter
      (isClosed_le c3 continuous_const))
  · rintro x ⟨⟨h1, _⟩, h4, h5⟩
    exact ⟨⟨mem_sphere_zero_iff_norm.mpr h1, mem_univ _⟩, h4, h5⟩

theorem isCompact_Q3f [CompactSpace S₃] : IsCompact T.Q3f := by
  have hK : IsCompact (((univ : Set S₃) ×ˢ sphere (0:E2) 1) ×ˢ Icc (0:ℝ) T.eps) :=
    (isCompact_univ.prod (isCompact_sphere _ _)).prod isCompact_Icc
  refine hK.of_isClosed_subset ?_ ?_
  · have c2 : Continuous fun x : (S₃ × E2) × ℝ => ‖x.1.2‖ := by fun_prop
    have c3 : Continuous fun x : (S₃ × E2) × ℝ => x.2 := continuous_snd
    have hcl : IsClosed {x : (S₃ × E2) × ℝ | ∀ N : E2, ‖N‖ < 1 + T.ell → x.1.1 ≠ T.ρ N} := by
      have := (T.isOpen_capImage₃.isClosed_compl).preimage (continuous_fst.comp continuous_fst :
        Continuous fun x : (S₃ × E2) × ℝ => x.1.1)
      convert this using 1
      ext x
      simp only [Set.mem_ofPred_eq, mem_preimage, mem_compl_iff, not_exists, not_and]
      exact ⟨fun h w hw e => h w hw e, fun h w hw e => h w hw e⟩
    exact (hcl.inter (isClosed_eq c2 continuous_const)).inter ((isClosed_le continuous_const c3).inter
      (isClosed_le c3 continuous_const))
  · rintro x ⟨⟨_, h2⟩, h4, h5⟩
    exact ⟨⟨mem_univ _, mem_sphere_zero_iff_norm.mpr h2⟩, h4, h5⟩

instance compactSpace_QQ [CompactSpace S₂] [CompactSpace S₃] : CompactSpace T.QQ := by
  have := isCompact_iff_compactSpace.mp T.isCompact_Q2c
  have := isCompact_iff_compactSpace.mp T.isCompact_Q2f
  have := isCompact_iff_compactSpace.mp T.isCompact_Q3c
  have := isCompact_iff_compactSpace.mp T.isCompact_Q3f
  infer_instance


theorem continuous_base : Continuous T.base := by
  refine (?_ : Continuous _).sumElim (?_ : Continuous _) |>.sumElim ((?_ : Continuous _).sumElim (?_ : Continuous _))
  · have hA : Continuous fun q : T.Q2c => (⟨q.1.1.1, mem_ball_zero_iff.mpr
        (by rw [q.2.1.1]; exact T.one_lt)⟩ : ball (0:E2) T.lam) := by
      apply Continuous.subtype_mk; fun_prop
    have hB : Continuous fun q : T.Q2c => (⟨q.1.1.2, mem_ball_zero_iff.mpr
        (T.lt_lam_of_le_ell q.2.1.2.2)⟩ : ball (0:E2) T.lam) := by
      apply Continuous.subtype_mk; fun_prop
    exact T.emb₂.continuous.comp (hA.prodMk (T.embκ.continuous.comp hB))
  · have hA : Continuous fun q : T.Q2f => (⟨q.1.1.1, mem_ball_zero_iff.mpr
        (by rw [q.2.1.1]; exact T.one_lt)⟩ : ball (0:E2) T.lam) := by
      apply Continuous.subtype_mk; fun_prop
    exact T.emb₂.continuous.comp (hA.prodMk ((continuous_snd.comp continuous_fst).comp continuous_subtype_val))
  · have hA : Continuous fun q : T.Q3c => (⟨q.1.1.2, mem_ball_zero_iff.mpr
        (by rw [q.2.1.2.2]; exact T.one_lt)⟩ : ball (0:E2) T.lam) := by
      apply Continuous.subtype_mk; fun_prop
    have hB : Continuous fun q : T.Q3c => (⟨q.1.1.1, mem_ball_zero_iff.mpr
        (T.lt_lam_of_le_ell q.2.1.2.1)⟩ : ball (0:E2) T.lam) := by
      apply Continuous.subtype_mk; fun_prop
    exact T.emb₃.continuous.comp ((T.embρ.continuous.comp hB).prodMk hA)
  · have hA : Continuous fun q : T.Q3f => (⟨q.1.1.2, mem_ball_zero_iff.mpr
        (by rw [q.2.1.2]; exact T.one_lt)⟩ : ball (0:E2) T.lam) := by
      apply Continuous.subtype_mk; fun_prop
    exact T.emb₃.continuous.comp (((continuous_fst.comp continuous_fst).comp continuous_subtype_val).prodMk hA)

theorem X_subset_Om : T.X ⊆ T.Om T.eps := by
  rintro p (⟨N, y, hN, rfl⟩ | ⟨m, w, hw, rfl⟩)
  · exact Or.inl ⟨N, y, by linarith [T.eps_pos], rfl⟩
  · exact Or.inr ⟨m, w, by linarith [T.eps_pos], rfl⟩

theorem Xo_subset_X : T.Xo ⊆ T.X := by
  rintro p (⟨N, y, hN, rfl⟩ | ⟨m, w, hw, rfl⟩)
  · exact Or.inl ⟨N, y, hN.le, rfl⟩
  · exact Or.inr ⟨m, w, hw.le, rfl⟩

/-- **The rim of the actual union is EXACTLY the parametrized rim.** -/
theorem diff_subset_range_base {p : W} (hp : p ∈ T.X) (hpo : p ∉ T.Xo) : ∃ q : T.QQ, T.base q = p := by
  have h0 : (0:ℝ) ≤ T.eps := T.eps_pos.le
  rcases hp with ⟨N, y, hN, rfl⟩ | ⟨m, w, hw, rfl⟩
  · have hN1 : ‖N‖ = 1 := by
      by_contra h; exact hpo (Or.inl ⟨N, y, lt_of_le_of_ne hN h, rfl⟩)
    by_cases hy : ∃ w₀ : E2, ‖w₀‖ < 1 + T.ell ∧ y = T.κ w₀
    · obtain ⟨w₀, hw₀, rfl⟩ := hy
      have hw₀1 : 1 ≤ ‖w₀‖ := by
        by_contra h
        have hs := (T.seam N w₀ (T.κ w₀) (T.ρ N) (by rw [hN1]; exact T.one_lt)
          (by linarith [T.one_add_ell_lt])).mpr ⟨rfl, rfl⟩
        exact hpo (Or.inr ⟨T.ρ N, w₀, not_le.mp h, hs.symm⟩)
      exact ⟨.inl (.inl ⟨((N, w₀), 0), ⟨hN1, hw₀1, hw₀.le⟩, le_rfl, h0⟩), rfl⟩
    · push Not at hy
      exact ⟨.inl (.inr ⟨((N, y), 0), ⟨hN1, fun w₀ hw₀ => hy w₀ hw₀⟩, le_rfl, h0⟩), rfl⟩
  · have hw1 : ‖w‖ = 1 := by
      by_contra h; exact hpo (Or.inr ⟨m, w, lt_of_le_of_ne hw h, rfl⟩)
    by_cases hm : ∃ N₀ : E2, ‖N₀‖ < 1 + T.ell ∧ m = T.ρ N₀
    · obtain ⟨N₀, hN₀, rfl⟩ := hm
      have hN₀1 : 1 ≤ ‖N₀‖ := by
        by_contra h
        have hs := (T.seam N₀ w (T.κ w) (T.ρ N₀) (by linarith [T.one_add_ell_lt])
          (by rw [hw1]; exact T.one_lt)).mpr ⟨rfl, rfl⟩
        exact hpo (Or.inl ⟨N₀, T.κ w, not_le.mp h, hs⟩)
      exact ⟨.inr (.inl ⟨((N₀, w), 0), ⟨hN₀1, hN₀.le, hw1⟩, le_rfl, h0⟩), rfl⟩
    · push Not at hm
      exact ⟨.inr (.inr ⟨((m, w), 0), ⟨fun N₀ hN₀ => hm N₀ hN₀, hw1⟩, le_rfl, h0⟩), rfl⟩

theorem isCompact_ball_part : IsCompact {v : ball (0:E2) T.lam | ‖(v : E2)‖ ≤ 1} := by
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  convert isCompact_closedBall (0:E2) 1 using 1
  ext v
  constructor
  · rintro ⟨v, hv, rfl⟩; exact mem_closedBall_zero_iff.mpr hv
  · intro hv
    have hv' := mem_closedBall_zero_iff.mp hv
    exact ⟨⟨v, mem_ball_zero_iff.mpr (lt_of_le_of_lt hv' T.one_lt)⟩, hv', rfl⟩

theorem isCompact_X [CompactSpace S₂] [CompactSpace S₃] : IsCompact T.X := by
  have h2 := (T.isCompact_ball_part.prod (isCompact_univ : IsCompact (univ : Set S₂))).image T.emb₂.continuous
  have h3 := ((isCompact_univ : IsCompact (univ : Set S₃)).prod T.isCompact_ball_part).image T.emb₃.continuous
  convert h2.union h3 using 1
  ext p
  constructor
  · rintro (⟨N, y, hN, rfl⟩ | ⟨m, w, hw, rfl⟩)
    · exact Or.inl ⟨(⟨N, mem_ball_zero_iff.mpr (lt_of_le_of_lt hN T.one_lt)⟩, y), ⟨hN, mem_univ _⟩, rfl⟩
    · exact Or.inr ⟨(m, ⟨w, mem_ball_zero_iff.mpr (lt_of_le_of_lt hw T.one_lt)⟩), ⟨mem_univ _, hw⟩, rfl⟩
  · rintro (⟨q, ⟨hq, _⟩, rfl⟩ | ⟨q, ⟨_, hq⟩, rfl⟩)
    · exact Or.inl ⟨q.1, q.2, hq, rfl⟩
    · exact Or.inr ⟨q.1, q.2, hq, rfl⟩

end TwoTubes

/-! ## Two maps of a compact space with the same fibres have homeomorphic ranges -/

theorem exists_range_homeomorph {A B C : Type*} [TopologicalSpace A] [CompactSpace A] [TopologicalSpace B]
    [T2Space B] [TopologicalSpace C] [T2Space C] (f : A → B) (g : A → C) (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ a a', f a = f a' ↔ g a = g a') :
    ∃ H : range f ≃ₜ range g, ∀ a, H ⟨f a, a, rfl⟩ = ⟨g a, a, rfl⟩ := by
  have qf : Topology.IsQuotientMap (rangeFactorization f) :=
    (hf.rangeFactorization.isClosedMap).isQuotientMap hf.rangeFactorization rangeFactorization_surjective
  have qg : Topology.IsQuotientMap (rangeFactorization g) :=
    (hg.rangeFactorization.isClosedMap).isQuotientMap hg.rangeFactorization rangeFactorization_surjective
  let sf := Function.surjInv (rangeFactorization_surjective (f := f))
  let sg := Function.surjInv (rangeFactorization_surjective (f := g))
  have hsf : ∀ b, rangeFactorization f (sf b) = b := Function.surjInv_eq _
  have hsg : ∀ c, rangeFactorization g (sg c) = c := Function.surjInv_eq _
  let h₁ : range f → range g := fun b => rangeFactorization g (sf b)
  let h₂ : range g → range f := fun c => rangeFactorization f (sg c)
  have e₁ : ∀ a, h₁ (rangeFactorization f a) = rangeFactorization g a := by
    intro a
    apply Subtype.ext
    exact (hfg _ _).mp (congrArg Subtype.val (hsf (rangeFactorization f a)))
  have e₂ : ∀ a, h₂ (rangeFactorization g a) = rangeFactorization f a := by
    intro a
    apply Subtype.ext
    exact (hfg _ _).mpr (congrArg Subtype.val (hsg (rangeFactorization g a)))
  have c₁ : Continuous h₁ := by
    rw [qf.continuous_iff]
    have : h₁ ∘ rangeFactorization f = rangeFactorization g := funext e₁
    rw [this]; exact hg.rangeFactorization
  have c₂ : Continuous h₂ := by
    rw [qg.continuous_iff]
    have : h₂ ∘ rangeFactorization g = rangeFactorization f := funext e₂
    rw [this]; exact hf.rangeFactorization
  have li : Function.LeftInverse h₂ h₁ := by
    intro b
    obtain ⟨a, rfl⟩ := rangeFactorization_surjective (f := f) b
    rw [e₁, e₂]
  have ri : Function.RightInverse h₂ h₁ := by
    intro c
    obtain ⟨a, rfl⟩ := rangeFactorization_surjective (f := g) c
    rw [e₂, e₁]
  let H : range f ≃ₜ range g :=
    { toFun := h₁
      invFun := h₂
      left_inv := li
      right_inv := ri
      continuous_toFun := c₁
      continuous_invFun := c₂ }
  exact ⟨H, fun a => e₁ a⟩


/-! ## CP3: the glued neighborhood homeomorphism -/

namespace TwoTubes
variable {W S₂ S₃ : Type*} [TopologicalSpace W] [TopologicalSpace S₂] [TopologicalSpace S₃]
variable (T : TwoTubes W S₂ S₃)

/-- Replace the collar radius of a parameter. -/
def withRad (q : T.QQ) (r : ℝ) (hr0 : 0 ≤ r) (hre : r ≤ T.eps) : T.QQ :=
  match q with
  | .inl (.inl c) => .inl (.inl ⟨(c.1.1, r), c.2.1, hr0, hre⟩)
  | .inl (.inr c) => .inl (.inr ⟨(c.1.1, r), c.2.1, hr0, hre⟩)
  | .inr (.inl c) => .inr (.inl ⟨(c.1.1, r), c.2.1, hr0, hre⟩)
  | .inr (.inr c) => .inr (.inr ⟨(c.1.1, r), c.2.1, hr0, hre⟩)

theorem base_withRad (q : T.QQ) (r : ℝ) (hr0 : 0 ≤ r) (hre : r ≤ T.eps) :
    T.base (T.withRad q r hr0 hre) = T.base q := by
  rcases q with (c | c) | (c | c) <;> rfl

theorem rad_withRad (q : T.QQ) (r : ℝ) (hr0 : 0 ≤ r) (hre : r ≤ T.eps) :
    T.rad (T.withRad q r hr0 hre) = r := by
  rcases q with (c | c) | (c | c) <;> rfl

/-- The model collar, read through `Q`, on the collar parameter space. -/
def colQ (Q : T.X ≃ₜ modelFaces) (q : T.QQ) : Pt := scaleBase (1 + T.rad q) (Q ⟨T.base q, T.base_mem_X q⟩)

theorem continuous_colQ (Q : T.X ≃ₜ modelFaces) : Continuous (T.colQ Q) := by
  have h1 : Continuous fun q : T.QQ => (Q ⟨T.base q, T.base_mem_X q⟩ : Pt) :=
    continuous_subtype_val.comp (Q.continuous.comp (T.continuous_base.subtype_mk _))
  exact continuous_scaleBase.comp ((continuous_const.add T.continuous_rad).prodMk h1)

theorem gauge_colQ (Q : T.X ≃ₜ modelFaces) (hQrim : ∀ q : T.QQ, (Q ⟨T.base q, T.base_mem_X q⟩ : Pt) ∈ modelRim)
    (q : T.QQ) : gauge (T.colQ Q q) = 1 + T.rad q := by
  rw [colQ, gauge_scaleBase (by linarith [T.rad_nonneg q]), (hQrim q).2, mul_one]

theorem colQ_t (Q : T.X ≃ₜ modelFaces) (hQrim : ∀ q : T.QQ, (Q ⟨T.base q, T.base_mem_X q⟩ : Pt) ∈ modelRim)
    (q : T.QQ) : (T.colQ Q q).2 = 0 := (hQrim q).1

theorem colQ_fibre (Q : T.X ≃ₜ modelFaces) (hQrim : ∀ q : T.QQ, (Q ⟨T.base q, T.base_mem_X q⟩ : Pt) ∈ modelRim)
    (q q' : T.QQ) : T.colQ Q q = T.colQ Q q' ↔ T.rad q = T.rad q' ∧ T.base q = T.base q' := by
  constructor
  · intro h
    have hg := congrArg gauge h
    rw [T.gauge_colQ Q hQrim, T.gauge_colQ Q hQrim] at hg
    have hr : T.rad q = T.rad q' := by linarith
    refine ⟨hr, ?_⟩
    have h2 := congrArg (scaleBase (1 + T.rad q)⁻¹) h
    unfold colQ at h2
    rw [scaleBase_scaleBase, scaleBase_scaleBase, hr, inv_mul_cancel₀ (by linarith [T.rad_nonneg q']),
      scaleBase_one, scaleBase_one] at h2
    have h3 := Q.injective (Subtype.ext h2)
    exact congrArg Subtype.val h3
  · rintro ⟨hr, hb⟩
    unfold colQ
    have : (⟨T.base q, T.base_mem_X q⟩ : T.X) = ⟨T.base q', T.base_mem_X q'⟩ := Subtype.ext hb
    rw [hr, this]

theorem mem_range_Φ {p : W} (hp : p ∈ T.Om T.eps) (hpX : p ∉ T.X) : p ∈ range T.Φ := by
  obtain ⟨q, _, hq⟩ := T.exists_Φ hp (fun h => hpX (T.Xo_subset_X h))
  exact ⟨q, hq⟩

theorem mem_range_colQ (Q : T.X ≃ₜ modelFaces)
    (hQcore : ∀ x : T.X, (Q x : Pt) ∈ modelRim → x.val ∉ T.Xo) {z : Pt} (hz : z ∈ modelCollar T.eps) :
    ∃ q : T.QQ, T.rad q < T.eps ∧ T.colQ Q q = z := by
  obtain ⟨ht, hg1, hg2⟩ := hz
  have hgp : 0 < gauge z := lt_of_lt_of_le one_pos hg1
  set b := scaleBase (gauge z)⁻¹ z with hb
  have hbrim : b ∈ modelRim := ⟨ht, by rw [hb, gauge_scaleBase (inv_nonneg.mpr hgp.le), inv_mul_cancel₀ hgp.ne']⟩
  let x := Q.symm ⟨b, modelRim_subset_faces hbrim⟩
  have hQx : (Q x : Pt) = b := by simp [x]
  have hxo : x.val ∉ T.Xo := hQcore x (by rw [hQx]; exact hbrim)
  obtain ⟨q₀, hq₀⟩ := T.diff_subset_range_base x.2 hxo
  have hr0 : 0 ≤ gauge z - 1 := by linarith
  have hre : gauge z - 1 < T.eps := by linarith
  refine ⟨T.withRad q₀ (gauge z - 1) hr0 hre.le, by rw [T.rad_withRad]; exact hre, ?_⟩
  unfold colQ
  have hx' : (⟨T.base (T.withRad q₀ (gauge z - 1) hr0 hre.le), T.base_mem_X _⟩ : T.X) = x := by
    apply Subtype.ext
    show T.base (T.withRad q₀ (gauge z - 1) hr0 hre.le) = x.val
    rw [T.base_withRad]; exact hq₀
  rw [hx', hQx, T.rad_withRad, hb, scaleBase_scaleBase, show 1 + (gauge z - 1) = gauge z by ring,
    mul_inv_cancel₀ hgp.ne', scaleBase_one]


variable [T2Space W] [CompactSpace S₂] [CompactSpace S₃]

/-- **CP3 (abstract).** The SAME closed-union `Q` extends to a homeomorphism of the OPEN `ε`-extended actual union onto
the OPEN model neighborhood in the literal intermediate frontier: `Q` on the closed union, and on the outside the
actual collar matched to the radial model collar through `Q`. -/
theorem exists_glue (Q : T.X ≃ₜ modelFaces)
    (hQrim : ∀ q : T.QQ, (Q ⟨T.base q, T.base_mem_X q⟩ : Pt) ∈ modelRim)
    (hQcore : ∀ x : T.X, (Q x : Pt) ∈ modelRim → x.val ∉ T.Xo) :
    ∃ e : T.Om T.eps ≃ₜ modelNbhd T.eps, ∀ (x : W) (hx : x ∈ T.X),
      (e ⟨x, T.X_subset_Om hx⟩ : Pt) = (Q ⟨x, hx⟩ : Pt) := by
  classical
  obtain ⟨H, hH⟩ := exists_range_homeomorph T.Φ (T.colQ Q) T.continuous_Φ (T.continuous_colQ Q)
    (fun a a' => T.Φ_eq_iff.trans (T.colQ_fibre Q hQrim a a').symm)
  have hεpos := T.eps_pos
  have hXcl : IsClosed T.X := T.isCompact_X.isClosed
  have hFcl : IsClosed modelFaces := by
    have : CompactSpace T.X := isCompact_iff_compactSpace.mp T.isCompact_X
    have : CompactSpace modelFaces := Q.compactSpace
    exact (isCompact_iff_compactSpace.mpr this).isClosed
  -- the collar homeomorphism on its two parametrizations
  have hHΦ : ∀ (p : W) (h : p ∈ range T.Φ) (q : T.QQ), T.Φ q = p → (H ⟨p, h⟩ : Pt) = T.colQ Q q := by
    rintro p h q rfl; exact congrArg Subtype.val (hH q)
  have hHs : ∀ (z : Pt) (h : z ∈ range (T.colQ Q)) (q : T.QQ), T.colQ Q q = z → (H.symm ⟨z, h⟩ : W) = T.Φ q := by
    rintro z h q rfl
    have := congrArg Subtype.val (H.symm_apply_apply ⟨T.Φ q, q, rfl⟩)
    rw [hH q] at this
    exact this
  have hHinv : ∀ (a : range T.Φ) (b : range (T.colQ Q)), (b : Pt) = (H a : Pt) → (H.symm b : W) = a := fun a b h => by
    rw [Subtype.ext h, H.symm_apply_apply]
  have hHinv' : ∀ (a : range (T.colQ Q)) (b : range T.Φ), (b : W) = (H.symm a : W) → (H b : Pt) = a := fun a b h => by
    rw [Subtype.ext h, H.apply_symm_apply]
  have hQinv : ∀ (a : T.X) (b : modelFaces), (b : Pt) = (Q a : Pt) → (Q.symm b : W) = a := fun a b h => by
    rw [Subtype.ext h, Q.symm_apply_apply]
  have hQinv' : ∀ (a : modelFaces) (b : T.X), (b : W) = (Q.symm a : W) → (Q b : Pt) = a := fun a b h => by
    rw [Subtype.ext h, Q.apply_symm_apply]
  have hr0 : ∀ q : T.QQ, T.Φ q ∈ T.X → T.rad q = 0 := fun q hq => by
    by_contra hne
    exact T.Φ_not_mem_X (lt_of_le_of_ne (T.rad_nonneg q) (Ne.symm hne)) hq
  have hcol0 : ∀ q : T.QQ, T.rad q = 0 → T.colQ Q q = (Q ⟨T.base q, T.base_mem_X q⟩ : Pt) := fun q hr => by
    rw [colQ, hr, add_zero, scaleBase_one]
  have hfr0 : ∀ q : T.QQ, T.colQ Q q ∈ modelFaces → T.rad q = 0 := fun q hq => by
    have h1 := gauge_le_one_of_faces hq
    rw [T.gauge_colQ Q hQrim] at h1
    linarith [T.rad_nonneg q]
  -- memberships
  have hnf : ∀ z : modelNbhd T.eps, z.val ∉ modelFaces → 1 ≤ gauge z.val := fun z hz => by
    by_contra hlt; exact hz (faces_of_frontier z.2.1 (not_le.mp hlt))
  have hKs : ∀ z : Pt, z ∈ modelNbhd T.eps → 1 ≤ gauge z → z ∈ range (T.colQ Q) := by
    intro z hz hg
    have hzc : z ∈ modelCollar T.eps := ⟨frontier_t_zero hz.1 hg, hg, hz.2⟩
    obtain ⟨q, _, hq⟩ := T.mem_range_colQ Q hQcore hzc
    exact ⟨q, hq⟩
  have hK : ∀ p : W, p ∈ T.Om T.eps → p ∉ T.Xo → p ∈ range T.Φ := fun p hp hpo => by
    obtain ⟨q, _, hq⟩ := T.exists_Φ hp hpo; exact ⟨q, hq⟩
  have hHmem : ∀ (p : W) (h : p ∈ range T.Φ), p ∈ T.Om T.eps → p ∉ T.Xo →
      (H ⟨p, h⟩ : Pt) ∈ modelNbhd T.eps := by
    intro p h hp hpo
    obtain ⟨q, hq, hqp⟩ := T.exists_Φ hp hpo
    rw [hHΦ p h q hqp, modelNbhd_eq hεpos]
    refine Or.inr ⟨T.colQ_t Q hQrim q, ?_, ?_⟩ <;> rw [T.gauge_colQ Q hQrim]
    · linarith [T.rad_nonneg q]
    · linarith
  have hHsmem : ∀ (z : Pt) (h : z ∈ range (T.colQ Q)), z ∈ modelNbhd T.eps → (H.symm ⟨z, h⟩ : W) ∈ T.Om T.eps := by
    intro z h hz
    obtain ⟨q, hq⟩ := id h
    have hrq : T.rad q < T.eps := by
      have : gauge z < 1 + T.eps := hz.2
      rw [← hq, T.gauge_colQ Q hQrim] at this
      linarith
    rw [hHs z h q hq]
    exact T.Φ_mem_Om hrq
  have hHnf : ∀ (p : W) (h : p ∈ range T.Φ), p ∉ T.X → (H ⟨p, h⟩ : Pt) ∉ modelFaces := by
    intro p h hpX hf
    obtain ⟨q, hq⟩ := id h
    rw [hHΦ p h q hq] at hf
    have hr := hfr0 q hf
    exact hpX (by rw [← hq, T.Φ_rad_zero hr]; exact T.base_mem_X q)
  have hHsX : ∀ (z : Pt) (h : z ∈ range (T.colQ Q)), z ∉ modelFaces → (H.symm ⟨z, h⟩ : W) ∉ T.X := by
    intro z h hz hX
    obtain ⟨q, hq⟩ := id h
    rw [hHs z h q hq] at hX
    have hr := hr0 q hX
    exact hz (by rw [← hq, hcol0 q hr]; exact (Q _).2)
  -- the collar branch agrees with `Q` on the rim
  have hrim_agree : ∀ (p : W) (hpX : p ∈ T.X) (h : p ∈ range T.Φ), (H ⟨p, h⟩ : Pt) = (Q ⟨p, hpX⟩ : Pt) := by
    intro p hpX h
    obtain ⟨q, hq⟩ := id h
    have hr := hr0 q (by rw [hq]; exact hpX)
    rw [hHΦ p h q hq, hcol0 q hr]
    have : (⟨T.base q, T.base_mem_X q⟩ : T.X) = ⟨p, hpX⟩ := Subtype.ext ((T.Φ_rad_zero hr).symm.trans hq)
    rw [this]
  have hrim_agree' : ∀ (z : Pt) (hz : z ∈ modelFaces) (h : z ∈ range (T.colQ Q)),
      (H.symm ⟨z, h⟩ : W) = (Q.symm ⟨z, hz⟩ : W) := by
    intro z hz h
    obtain ⟨q, hq⟩ := id h
    have hr := hfr0 q (by rw [hq]; exact hz)
    rw [hHs z h q hq]
    have : (⟨z, hz⟩ : modelFaces) = Q ⟨T.base q, T.base_mem_X q⟩ := Subtype.ext (hq.symm.trans (hcol0 q hr))
    rw [this, Q.symm_apply_apply, T.Φ_rad_zero hr]
  -- the two maps
  obtain ⟨f, hf1, hf2⟩ : ∃ f : T.Om T.eps → modelNbhd T.eps,
      (∀ p (hp : p.val ∈ T.X), (f p : Pt) = (Q ⟨p.val, hp⟩ : Pt)) ∧
      (∀ p (hp : p.val ∉ T.X), (f p : Pt) = (H ⟨p.val, T.mem_range_Φ p.2 hp⟩ : Pt)) :=
    ⟨fun p => if hp : p.val ∈ T.X then ⟨Q ⟨p.val, hp⟩, by rw [modelNbhd_eq hεpos]; exact Or.inl (Q _).2⟩
      else ⟨H ⟨p.val, T.mem_range_Φ p.2 hp⟩, hHmem _ _ p.2 (fun h => hp (T.Xo_subset_X h))⟩,
      fun p hp => by simp [hp], fun p hp => by simp [hp]⟩
  obtain ⟨g, hg1, hg2⟩ : ∃ g : modelNbhd T.eps → T.Om T.eps,
      (∀ z (hz : z.val ∈ modelFaces), (g z : W) = (Q.symm ⟨z.val, hz⟩ : W)) ∧
      (∀ z (hz : z.val ∉ modelFaces), (g z : W) = (H.symm ⟨z.val, hKs z.val z.2 (hnf z hz)⟩ : W)) :=
    ⟨fun z => if hz : z.val ∈ modelFaces then ⟨Q.symm ⟨z.val, hz⟩, T.X_subset_Om (Q.symm _).2⟩
      else ⟨H.symm ⟨z.val, hKs z.val z.2 (hnf z hz)⟩, hHsmem _ _ z.2⟩,
      fun z hz => by simp [hz], fun z hz => by simp [hz]⟩
  -- inverse laws
  have hgf : ∀ p, g (f p) = p := by
    intro p
    apply Subtype.ext
    by_cases hp : p.val ∈ T.X
    · have hq : (f p : Pt) ∈ modelFaces := by rw [hf1 p hp]; exact (Q _).2
      rw [hg1 (f p) hq]
      exact hQinv ⟨p.val, hp⟩ _ (hf1 p hp)
    · have hq : (f p : Pt) ∉ modelFaces := by rw [hf2 p hp]; exact hHnf _ _ hp
      rw [hg2 (f p) hq]
      exact hHinv ⟨p.val, T.mem_range_Φ p.2 hp⟩ ⟨(f p : Pt), hKs _ (f p).2 (hnf (f p) hq)⟩ (hf2 p hp)
  have hfg : ∀ z, f (g z) = z := by
    intro z
    apply Subtype.ext
    by_cases hz : z.val ∈ modelFaces
    · have hX : (g z : W) ∈ T.X := by rw [hg1 z hz]; exact (Q.symm _).2
      rw [hf1 (g z) hX]
      exact hQinv' ⟨z.val, hz⟩ _ (hg1 z hz)
    · have hX : (g z : W) ∉ T.X := by rw [hg2 z hz]; exact hHsX _ _ hz
      rw [hf2 (g z) hX]
      exact hHinv' ⟨z.val, hKs z.val z.2 (hnf z hz)⟩ ⟨(g z : W), T.mem_range_Φ (g z).2 hX⟩ (hg2 z hz)
  -- continuity of `f` by pasting over the closed cover {in X} ∪ {outside the open core}
  have hfc : Continuous f := by
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    have hA1 : IsClosed {p : T.Om T.eps | p.val ∈ T.X} := hXcl.preimage continuous_subtype_val
    have hA2 : IsClosed {p : T.Om T.eps | p.val ∉ T.Xo} :=
      T.isOpen_Xo.isClosed_compl.preimage continuous_subtype_val
    have c1 : ContinuousOn (fun p => (f p : Pt)) {p : T.Om T.eps | p.val ∈ T.X} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : ({p : T.Om T.eps | p.val ∈ T.X}.domRestrict fun p => (f p : Pt)) =
          fun a => (Q ⟨a.val.val, a.2⟩ : Pt) := funext fun a => hf1 a.val a.2
      rw [this]
      exact continuous_subtype_val.comp
        (Q.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
    have c2 : ContinuousOn (fun p => (f p : Pt)) {p : T.Om T.eps | p.val ∉ T.Xo} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : ({p : T.Om T.eps | p.val ∉ T.Xo}.domRestrict fun p => (f p : Pt)) =
          fun a => (H ⟨a.val.val, hK _ a.val.2 a.2⟩ : Pt) := by
        funext a
        show (f a.val : Pt) = _
        by_cases hX : a.val.val ∈ T.X
        · rw [hf1 a.val hX, hrim_agree _ hX]
        · rw [hf2 a.val hX]
      rw [this]
      exact continuous_subtype_val.comp
        (H.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
    have hcov : {p : T.Om T.eps | p.val ∈ T.X} ∪ {p : T.Om T.eps | p.val ∉ T.Xo} = Set.univ := by
      ext p
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      by_cases h : p.val ∈ T.Xo
      · exact Or.inl (T.Xo_subset_X h)
      · exact Or.inr h
    have := c1.union_of_isClosed c2 hA1 hA2
    rw [hcov, continuousOn_univ] at this
    exact this
  -- continuity of `g` over the closed cover {in the faces} ∪ {gauge ≥ 1}
  have hgc : Continuous g := by
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    have hB1 : IsClosed {z : modelNbhd T.eps | z.val ∈ modelFaces} := hFcl.preimage continuous_subtype_val
    have hB2 : IsClosed {z : modelNbhd T.eps | 1 ≤ gauge z.val} :=
      isClosed_le continuous_const (continuous_gauge.comp continuous_subtype_val)
    have c1 : ContinuousOn (fun z => (g z : W)) {z : modelNbhd T.eps | z.val ∈ modelFaces} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : ({z : modelNbhd T.eps | z.val ∈ modelFaces}.domRestrict fun z => (g z : W)) =
          fun a => (Q.symm ⟨a.val.val, a.2⟩ : W) := funext fun a => hg1 a.val a.2
      rw [this]
      exact continuous_subtype_val.comp
        (Q.symm.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
    have c2 : ContinuousOn (fun z => (g z : W)) {z : modelNbhd T.eps | 1 ≤ gauge z.val} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : ({z : modelNbhd T.eps | 1 ≤ gauge z.val}.domRestrict fun z => (g z : W)) =
          fun a => (H.symm ⟨a.val.val, hKs _ a.val.2 a.2⟩ : W) := by
        funext a
        show (g a.val : W) = _
        by_cases hF : a.val.val ∈ modelFaces
        · rw [hg1 a.val hF, hrim_agree' _ hF]
        · rw [hg2 a.val hF]
      rw [this]
      exact continuous_subtype_val.comp
        (H.symm.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
    have hcov : {z : modelNbhd T.eps | z.val ∈ modelFaces} ∪ {z : modelNbhd T.eps | 1 ≤ gauge z.val} =
        Set.univ := by
      ext z
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      by_cases h : z.val ∈ modelFaces
      · exact Or.inl h
      · exact Or.inr (hnf z h)
    have := c1.union_of_isClosed c2 hB1 hB2
    rw [hcov, continuousOn_univ] at this
    exact this
  exact ⟨⟨⟨f, g, hgf, hfg⟩, hfc, hgc⟩, fun x hx => hf1 ⟨x, T.X_subset_Om hx⟩ hx⟩

end TwoTubes
end Poincare4D.ActualOpenCollaredFootprint
