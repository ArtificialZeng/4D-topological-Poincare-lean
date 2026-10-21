import NativeFiniteShrinkAll

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

/-!
# DS-174: one common epsilon and initial stage setup

This module produces, from the actual original capped native data, one positive
common epsilon together with a genuinely shrunk `GradientLikeStrip E` and a
genuine `RelativeGradientFlow E`.  The scalar epsilon is chosen internally from
the finitely many positive endpoint gaps, ordered critical-value gaps, chart
radii and model radii.  No setup certificate is assumed.

The finite shrinking stage is exactly DS-172's
`NativeFiniteShrinkAll.exists_uniform_shrink_native`; this file only supplies
its numerical input and records the exact retained-data and end-support laws.
-/

namespace Poincare4D.NativeCommonEpsilonSetup

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open Poincare4D.NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b:ℝ}
  {crit:Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- A finite positive minimum, with the empty-set case handled by `1`.
This is the short finite-minimum lemma validated in the root packet
(`RootValidatedAPI.lean`) and copied here with credit. -/
private theorem exists_pos_le_finset {α:Type*} (T:Finset α) (f:α→ℝ)
    (hf:∀x∈T,0<f x) : ∃r:ℝ,0<r ∧ ∀x∈T,r≤f x := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | insert x T hx ih =>
    obtain ⟨r,hr,hT⟩ := ih (fun y hy => hf y (Finset.mem_insert_of_mem hy))
    refine ⟨min r (f x),lt_min hr (hf x (Finset.mem_insert_self x T)),?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hT y hy)

/-- DS-174 output: one common epsilon, the actually shrunk field `E` and a
genuine relative gradient flow `FE`, with every numerical, retained-data,
support and index property required by the task. -/
theorem exists_common_epsilon_setup
    (D : GradientLikeStrip fiveModel g a b crit)
    (hg : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g)
    (htan : NativeFlow.TangentToEnds U (toNativeField D.V))
    (hint : ∀ (p : CappedCylinder (U:Set P)) (hp : p ∈ crit)
      (x : CappedCylinder (U:Set P)),
      x ∈ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' →
      nativeModel.IsInteriorPoint x)
    (hinj : Set.InjOn g (↑crit : Set (CappedCylinder (U:Set P))))
    (hidx : ∀ (p : CappedCylinder (U:Set P)) (hp : p ∈ crit)
      (q : CappedCylinder (U:Set P)) (hq : q ∈ crit),
      (D.chart p hp).k < (D.chart q hq).k → g p < g q) :
    ∃ (eps : ℝ) (E : GradientLikeStrip fiveModel g a b crit)
      (FE : RelativeGradientFlow E),
      0 < eps ∧
      (∀ (p : CappedCylinder (U:Set P)) (hp : p ∈ crit)
        (q : CappedCylinder (U:Set P)) (hq : q ∈ crit),
        g p < g q → g p + 40*eps < g q) ∧
      (∀ (p : CappedCylinder (U:Set P)) (hp : p ∈ crit),
        a + 40*eps < g p ∧ g p + 40*eps < b) ∧
      (∀ (p : CappedCylinder (U:Set P)) (hp : p ∈ crit),
        2*eps ≤ (E.chart p hp).R ^ 2 ∧
        (E.chart p hp).r₀ ^ 2 < eps/2 ∧
        65*eps < (E.rm p hp) ^ 2) ∧
      (∀ (p : CappedCylinder (U:Set P)) (hp : p ∈ crit),
        (E.chart p hp).χ = (D.chart p hp).χ ∧
        (E.chart p hp).k = (D.chart p hp).k ∧
        (E.chart p hp).R = (D.chart p hp).R ∧
        (E.chart p hp).R' = (D.chart p hp).R') ∧
      (∀ (p : CappedCylinder (U:Set P)) (hp : p ∈ crit),
        E.rm p hp = D.rm p hp) ∧
      (∀ (p : CappedCylinder (U:Set P)) (hp : p ∈ crit),
        (E.chart p hp).r₀ ≤ (D.chart p hp).r₀) ∧
      NativeFlow.TangentToEnds U (toNativeField E.V) ∧
      (∀ x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)),
        E.V x = D.V x) ∧
      (∀ (p : CappedCylinder (U:Set P)) (hp : p ∈ crit)
        (x : CappedCylinder (U:Set P)),
        x ∈ (E.chart p hp).χ '' Metric.ball 0 (E.chart p hp).R' →
        nativeModel.IsInteriorPoint x) ∧
      Set.InjOn g (↑crit : Set (CappedCylinder (U:Set P))) ∧
      (∀ (m : CappedCylinder (U:Set P)) (hm : m ∈ crit)
        (q : CappedCylinder (U:Set P)) (hq : q ∈ crit)
        (q' : CappedCylinder (U:Set P)) (hq' : q' ∈ crit),
        q ∈ crit.filter (fun q => morseIndex fiveModel g q = 1) →
        q' ∈ crit.filter (fun q => morseIndex fiveModel g q = 1) →
        g q < g m → g m < g q' →
        m ∈ crit.filter (fun q => morseIndex fiveModel g q = 1)) := by
  classical
  -- CP0: finite positive endpoint gaps.
  obtain ⟨ra, hra_pos, hra_le⟩ := exists_pos_le_finset crit
    (fun p => min (g p - a) (b - g p))
    (fun p hp => by
      have hioo := D.f_mem_Ioo p hp
      exact lt_min (sub_pos.mpr hioo.1) (sub_pos.mpr hioo.2))
  -- CP1: finite positive ordered critical-value gaps.
  obtain ⟨rg, hrg_pos, hrg_le⟩ := exists_pos_le_finset
    ((crit.product crit).filter (fun pq => g pq.1 < g pq.2))
    (fun pq => g pq.2 - g pq.1)
    (fun pq hpq => by
      exact sub_pos.mpr (Finset.mem_filter.mp hpq).2)
  -- CP2: finite positive chart outer-radius squares.
  obtain ⟨rR, hrR_pos, hrR_le⟩ := exists_pos_le_finset crit.attach
    (fun p => (D.chart p.val p.property).R ^ 2)
    (fun p hp => by
      have hR : 0 < (D.chart p.val p.property).R := by
        linarith [(D.chart p.val p.property).hr₀, (D.chart p.val p.property).hr₀R]
      exact pow_pos hR 2)
  -- CP3: finite positive actual model-radius squares.
  obtain ⟨rmv, hrmv_pos, hrmv_le⟩ := exists_pos_le_finset crit.attach
    (fun p => (D.rm p.val p.property) ^ 2)
    (fun p hp => by
      have h2 : 2 * (D.chart p.val p.property).r₀ < D.rm p.val p.property :=
        (D.hrm p.val p.property).1
      have hpos : 0 < D.rm p.val p.property := by
        linarith [(D.chart p.val p.property).hr₀, h2]
      exact pow_pos hpos 2)
  -- CP4: the common epsilon.
  let m : ℝ := min (min ra rg) (min rR rmv)
  let eps : ℝ := m / 160
  have hm_pos : 0 < m :=
    lt_min (lt_min hra_pos hrg_pos) (lt_min hrR_pos hrmv_pos)
  have heps_pos : 0 < eps := by
    exact div_pos hm_pos (by norm_num)
  have h160 : 160 * eps = m := by
    dsimp [eps]
    field_simp
  have h160_ra : 160 * eps ≤ ra := by
    rw [h160]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have h160_rg : 160 * eps ≤ rg := by
    rw [h160]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have h160_rR : 160 * eps ≤ rR := by
    rw [h160]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have h160_rm : 160 * eps ≤ rmv := by
    rw [h160]
    exact (min_le_right _ _).trans (min_le_right _ _)
  -- CP5: the three numerical consequences of the choice of epsilon.
  have h_gap : ∀ (p : CappedCylinder (U:Set P)) (hp : p ∈ crit)
      (q : CappedCylinder (U:Set P)) (hq : q ∈ crit),
      g p < g q → g p + 40*eps < g q := by
    intro p hp q hq hpq
    have hle : rg ≤ g q - g p :=
      hrg_le (p,q) (by simp [hp, hq, hpq])
    nlinarith [heps_pos, h160_rg, hle]
  have h_endpoint : ∀ (p : CappedCylinder (U:Set P)) (hp : p ∈ crit),
      a + 40*eps < g p ∧ g p + 40*eps < b := by
    intro p hp
    constructor
    · have hle : ra ≤ g p - a := (hra_le p hp).trans (min_le_left _ _)
      nlinarith [heps_pos, h160_ra, hle]
    · have hle : ra ≤ b - g p := (hra_le p hp).trans (min_le_right _ _)
      nlinarith [heps_pos, h160_ra, hle]
  have h_R2 : ∀ (p : CappedCylinder (U:Set P)) (hp : p ∈ crit),
      2*eps ≤ (D.chart p hp).R ^ 2 := by
    intro p hp
    have hle : rR ≤ (D.chart p hp).R ^ 2 :=
      hrR_le ⟨p,hp⟩ (by simp)
    nlinarith [heps_pos, h160_rR, hle]
  have h_rm2 : ∀ (p : CappedCylinder (U:Set P)) (hp : p ∈ crit),
      65*eps < (D.rm p hp) ^ 2 := by
    intro p hp
    have hle : rmv ≤ (D.rm p hp) ^ 2 :=
      hrmv_le ⟨p,hp⟩ (by simp)
    nlinarith [heps_pos, h160_rm, hle]
  -- CP6: DS-172's genuinely produced shrink and relative flow.
  obtain ⟨rho, E, FE, hrho, hrho_le, hrho_sq, hEchart, hEr₀, hEr₀_sq,
      hErm, hEV, htanE, hFEinit, hto⟩ :=
    NativeFiniteShrinkAll.exists_uniform_shrink_native (D := D) hg htan hint
      (lambda := eps/2) (by positivity)
  -- CP7: retained chart/rm data and the new r₀ bound.
  have hEr₀_le : ∀ (p : CappedCylinder (U:Set P)) (hp : p ∈ crit),
      (E.chart p hp).r₀ ≤ (D.chart p hp).r₀ := by
    intro p hp
    rw [hEr₀ p hp]
    linarith [hrho, hrho_le p hp]
  have h_crit : ∀ (p : CappedCylinder (U:Set P)) (hp : p ∈ crit),
      2*eps ≤ (E.chart p hp).R ^ 2 ∧
      (E.chart p hp).r₀ ^ 2 < eps/2 ∧ 65*eps < (E.rm p hp) ^ 2 := by
    intro p hp
    refine ⟨?_, hEr₀_sq p hp, ?_⟩
    · rw [(hEchart p hp).2.2.1]
      exact h_R2 p hp
    · rw [hErm p hp]
      exact h_rm2 p hp
  -- CP8: the original hint transfers through the retained chart and outer radius.
  have hEhint : ∀ (p : CappedCylinder (U:Set P)) (hp : p ∈ crit)
      (x : CappedCylinder (U:Set P)),
      x ∈ (E.chart p hp).χ '' Metric.ball 0 (E.chart p hp).R' →
        nativeModel.IsInteriorPoint x := by
    intro p hp x hx
    rw [(hEchart p hp).1, (hEchart p hp).2.2.2] at hx
    exact hint p hp x hx
  -- CP9: boundary points avoid the half-ball supports, so the support law
  -- gives the raw field equality on both actual physical ends.
  have hendV : ∀ x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)),
      E.V x = D.V x := by
    intro x hx
    apply hEV x
    intro p hp hxhalf
    have hxfull : x ∈ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' :=
      image_mono (GradientLikeStrip.half_r₀_ball_subset (D := D) (p := p) (hp := hp)) hxhalf
    have hbdy : x ∈ nativeModel.boundary (CappedCylinder (U:Set P)) := by
      rw [CappedBoundary.boundary_eq_ends (E := Euclidean4) U]
      exact hx
    exact (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp
      (hint p hp x hxfull) hbdy
  -- CP10: the middle critical point has index one, from the original
  -- index-height order and the chart/index equality.  No extra `hmid` input.
  have hmid : ∀ (m : CappedCylinder (U:Set P)) (hm : m ∈ crit)
      (q : CappedCylinder (U:Set P)) (hq : q ∈ crit)
      (q' : CappedCylinder (U:Set P)) (hq' : q' ∈ crit),
      q ∈ crit.filter (fun q => morseIndex fiveModel g q = 1) →
      q' ∈ crit.filter (fun q => morseIndex fiveModel g q = 1) →
      g q < g m → g m < g q' →
      m ∈ crit.filter (fun q => morseIndex fiveModel g q = 1) := by
    intro m hm q hq q' hq' hq1 hq1' hqm hmq'
    have hqidx : morseIndex fiveModel g q = 1 := (Finset.mem_filter.mp hq1).2
    have hq'idx : morseIndex fiveModel g q' = 1 := (Finset.mem_filter.mp hq1').2
    have hkq : (D.chart q hq).k = 1 := by
      rw [← (D.chart q hq).hkidx]
      exact hqidx
    have hkq' : (D.chart q' hq').k = 1 := by
      rw [← (D.chart q' hq').hkidx]
      exact hq'idx
    have hmk : (D.chart m hm).k = 1 := by
      rcases lt_trichotomy (D.chart m hm).k 1 with hlt | heq | hgt
      · have hltq : (D.chart m hm).k < (D.chart q hq).k := by omega
        have hcontra := hidx m hm q hq hltq
        linarith
      · exact heq
      · have hltm : (D.chart q' hq').k < (D.chart m hm).k := by omega
        have hcontra := hidx q' hq' m hm hltm
        linarith
    refine Finset.mem_filter.mpr ⟨hm, ?_⟩
    rw [(D.chart m hm).hkidx]
    exact hmk
  exact ⟨eps, E, FE, heps_pos, h_gap, h_endpoint, h_crit, hEchart,
    hErm, hEr₀_le, htanE, hendV, hEhint, hinj, hmid⟩

end Poincare4D.NativeCommonEpsilonSetup
