import I5XCollarPeriodicSmoothing
import H1I3MiddleWindows
import Mathlib.Topology.Piecewise

noncomputable section
set_option autoImplicit false
open Set Function Metric Filter Topology TopologicalSpace
open scoped ContinuousMap
namespace Poincare4D.H1.Handle.I5X
open I3Middle

variable {M Z : Type} [TopologicalSpace M] [MetricSpace Z] {G : Set M}

structure TimedWindow (L : C(Z,M)) (G : Set M) where
  chart : ConvexWindow M G
  support : Set Z
  closed_support : IsClosed support
  read_support : MapsTo L support chart.region
  core : Set Z
  open_core : IsOpen core
  weight : C(Z,ℝ)
  weight_bounds : ∀ t, weight t ∈ Icc 0 1
  one_on_core : ∀ t ∈ core, weight t = 1
  zero_off_support : ∀ t ∉ support, weight t = 0

theorem timed_window_at (L : C(Z,M)) (W : ConvexWindow M G) {t : Z}
    (ht : L t ∈ W.region) : ∃ V : TimedWindow L G, t ∈ V.core := by
  obtain ⟨r,hr,hrV⟩ := Metric.isOpen_iff.mp (W.open_region.preimage L.continuous) t ht
  let a := r/3
  have ha : 0 < a := by dsimp [a]; linarith
  have ha2 : 2*a < r := by dsimp [a]; linarith
  let w := fun v : Z => max 0 (min 1 (2-dist v t/a))
  have hw : Continuous w := continuous_const.max
    (continuous_const.min (continuous_const.sub ((continuous_id.dist continuous_const).div_const a)))
  refine ⟨⟨W,closedBall t (2*a),isClosed_closedBall,?_,ball t a,isOpen_ball,
    ⟨w,hw⟩,?_,?_,?_⟩,mem_ball_self ha⟩
  · intro v hv
    exact hrV ((mem_closedBall.mp hv).trans_lt ha2)
  · intro v
    exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  · intro v hv
    have h : dist v t/a < 1 := (div_lt_iff₀ ha).mpr (by simpa only [one_mul] using (mem_ball.mp hv))
    change max 0 (min 1 (2-dist v t/a)) = 1
    rw [min_eq_left (by linarith),max_eq_right zero_le_one]
  · intro v hv
    have h : 2 ≤ dist v t/a := (le_div_iff₀ ha).mpr (le_of_lt (not_le.mp
      (fun h => hv (mem_closedBall.mpr h))))
    change max 0 (min 1 (2-dist v t/a)) = 0
    rw [max_eq_left ((min_le_right _ _).trans (by linarith))]

theorem finite_timed_windows (L : C(Z,M)) {J : Set Z} (hJ : IsCompact J)
    (hlocal : ∀ t ∈ J, ∃ W : ConvexWindow M G, L t ∈ W.region) :
    ∃ (W : J → TimedWindow L G) (s : Finset J),
      ∀ t ∈ J, ∃ j ∈ s, (W j).weight t = 1 := by
  classical
  have h (t : J) : ∃ V : TimedWindow L G, t.val ∈ V.core := by
    obtain ⟨W,hW⟩ := hlocal t.val t.property
    exact timed_window_at L W hW
  choose W hW using h
  obtain ⟨s,hs⟩ := hJ.elim_finite_subcover (fun j => (W j).core)
    (fun j => (W j).open_core) (fun t ht => mem_iUnion.mpr ⟨⟨t,ht⟩,hW ⟨t,ht⟩⟩)
  refine ⟨W,s,?_⟩
  intro t ht
  obtain ⟨j,hj,hcore⟩ := mem_iUnion₂.mp (hs ht)
  exact ⟨j,hj,(W j).one_on_core t hcore⟩

end Poincare4D.H1.Handle.I5X
