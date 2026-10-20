import NeatTubeData
import ActualFilledRegularTailIdentity
import RetainedClosedComponents

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.ActualOriginalNeatTube
open ManifoldArcRealization RegularEmbeddedArcTube WholeNeatTubeCompactControl

/-- Actual connected level-disk saturation, independent of any supplied
calibration/inverse certificate. The SAME actual anchor is essential. -/
theorem closed_ball_level_mem_retained {X : Type} [TopologicalSpace X]
    (r : ℝ) (hr : 0 ≤ r)
    (k : Metric.closedBall (0 : Fin 3 → ℝ) r → X) (hk : Continuous k)
    (g : X → ℝ) (a : ℝ) (hlevel : ∀ v, g (k v) = a)
    (hanchor : k ⟨0, Metric.mem_closedBall_self hr⟩ ∈
      RetainedClosedComponents.retained {x : X | a ≤ g x}) :
    ∀ v, k v ∈ RetainedClosedComponents.retained {x : X | a ≤ g x} := by
  letI : PreconnectedSpace (Metric.closedBall (0 : Fin 3 → ℝ) r) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : Fin 3 → ℝ) r).isPreconnected
  have hpc : IsPreconnected (k '' (univ : Set (Metric.closedBall (0 : Fin 3 → ℝ) r))) :=
    isPreconnected_univ.image k hk.continuousOn
  have hmem : k ⟨0, Metric.mem_closedBall_self hr⟩ ∈
      k '' (univ : Set (Metric.closedBall (0 : Fin 3 → ℝ) r)) :=
    ⟨⟨0, Metric.mem_closedBall_self hr⟩, mem_univ _, rfl⟩
  have hraw : k '' (univ : Set (Metric.closedBall (0 : Fin 3 → ℝ) r)) ⊆
      {x : X | a ≤ g x} := by
    rintro _ ⟨v, _, rfl⟩
    exact (hlevel v).ge
  have hcc := hpc.subset_connectedComponentIn hmem hraw
  intro v
  exact RetainedClosedComponents.component_subset_retained hanchor
    (hcc ⟨v, mem_univ _, rfl⟩)

open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ActualFilledRegularTailIdentity
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- Reusable SAME-R whole-foot frontier theorem for ANY actual N.
Only the two true original axis anchors are needed beyond the NeatTube data. -/
theorem original_bottom_neat_tube_feet_frontier
    (R : OriginalRealization U) (m : ℕ) {D : Set P} {p q : P}
    {T : RegularArcTube D p q}
    (N : NeatTube T R.bottom_function (R.inputs.level m)
      {x : P | bottom (U : Set P) x ∈ retainedSet R m})
    (hanchor0 : bottom (U : Set P) (T.center 0) ∈ retainedSet R m)
    (hanchor1 : bottom (U : Set P) (T.center 1) ∈ retainedSet R m) :
    ∀ v : Metric.closedBall (0 : Fin 3 → ℝ) N.radius,
      bottom (U : Set P) (N.map (⟨0, by constructor <;> norm_num⟩, v)) ∈
        frontier (retainedSet R m) ∧
      bottom (U : Set P) (N.map (⟨1, by constructor <;> norm_num⟩, v)) ∈
        frontier (retainedSet R m) := by
  let k0 : Metric.closedBall (0 : Fin 3 → ℝ) N.radius → CappedCylinder (U : Set P) :=
    fun v => bottom (U : Set P) (N.map (⟨0, by constructor <;> norm_num⟩, v))
  let k1 : Metric.closedBall (0 : Fin 3 → ℝ) N.radius → CappedCylinder (U : Set P) :=
    fun v => bottom (U : Set P) (N.map (⟨1, by constructor <;> norm_num⟩, v))
  have hc0 : Continuous k0 := (bottom (U : Set P)).continuous.comp
    (N.embedding.continuous.comp (by fun_prop))
  have hc1 : Continuous k1 := (bottom (U : Set P)).continuous.comp
    (N.embedding.continuous.comp (by fun_prop))
  have hl0 : ∀ v, R.function (k0 v) = R.inputs.level m :=
    fun v => (R.bottom_baseline _).trans (N.feet_level v).1
  have hl1 : ∀ v, R.function (k1 v) = R.inputs.level m :=
    fun v => (R.bottom_baseline _).trans (N.feet_level v).2
  have ha0 : k0 ⟨0, Metric.mem_closedBall_self N.radius_pos.le⟩ ∈
      RetainedClosedComponents.retained {x : CappedCylinder (U : Set P) |
        R.inputs.level m ≤ R.function x} := by
    dsimp only [k0]
    rw [N.map_axis]
    exact hanchor0
  have ha1 : k1 ⟨0, Metric.mem_closedBall_self N.radius_pos.le⟩ ∈
      RetainedClosedComponents.retained {x : CappedCylinder (U : Set P) |
        R.inputs.level m ≤ R.function x} := by
    dsimp only [k1]
    rw [N.map_axis]
    exact hanchor1
  have hr0 := closed_ball_level_mem_retained N.radius N.radius_pos.le k0 hc0
    R.function (R.inputs.level m) hl0 ha0
  have hr1 := closed_ball_level_mem_retained N.radius N.radius_pos.le k1 hc1
    R.function (R.inputs.level m) hl1 ha1
  intro v
  constructor
  · rw [original_retained_frontier_eq_level_inter R m]
    exact ⟨hr0 v, hl0 v⟩
  · rw [original_retained_frontier_eq_level_inter R m]
    exact ⟨hr1 v, hl1 v⟩

/-- Reusable SAME-R whole-foot frontier theorem for ANY actual N.
Only the two true original axis anchors are needed beyond the NeatTube data. -/
theorem original_top_neat_tube_feet_frontier
    (R : OriginalRealization U) (m : ℕ) {D : Set U} {p q : U}
    {T : RegularArcTube D p q}
    (N : NeatTube T R.top_function (R.inputs.level m)
      {x : U | top (U : Set P) x ∈ retainedSet R m})
    (hanchor0 : top (U : Set P) (T.center 0) ∈ retainedSet R m)
    (hanchor1 : top (U : Set P) (T.center 1) ∈ retainedSet R m) :
    ∀ v : Metric.closedBall (0 : Fin 3 → ℝ) N.radius,
      top (U : Set P) (N.map (⟨0, by constructor <;> norm_num⟩, v)) ∈
        frontier (retainedSet R m) ∧
      top (U : Set P) (N.map (⟨1, by constructor <;> norm_num⟩, v)) ∈
        frontier (retainedSet R m) := by
  let k0 : Metric.closedBall (0 : Fin 3 → ℝ) N.radius → CappedCylinder (U : Set P) :=
    fun v => top (U : Set P) (N.map (⟨0, by constructor <;> norm_num⟩, v))
  let k1 : Metric.closedBall (0 : Fin 3 → ℝ) N.radius → CappedCylinder (U : Set P) :=
    fun v => top (U : Set P) (N.map (⟨1, by constructor <;> norm_num⟩, v))
  have hc0 : Continuous k0 := (top (U : Set P)).continuous.comp
    (N.embedding.continuous.comp (by fun_prop))
  have hc1 : Continuous k1 := (top (U : Set P)).continuous.comp
    (N.embedding.continuous.comp (by fun_prop))
  have hl0 : ∀ v, R.function (k0 v) = R.inputs.level m :=
    fun v => (R.top_baseline _).trans (N.feet_level v).1
  have hl1 : ∀ v, R.function (k1 v) = R.inputs.level m :=
    fun v => (R.top_baseline _).trans (N.feet_level v).2
  have ha0 : k0 ⟨0, Metric.mem_closedBall_self N.radius_pos.le⟩ ∈
      RetainedClosedComponents.retained {x : CappedCylinder (U : Set P) |
        R.inputs.level m ≤ R.function x} := by
    dsimp only [k0]
    rw [N.map_axis]
    exact hanchor0
  have ha1 : k1 ⟨0, Metric.mem_closedBall_self N.radius_pos.le⟩ ∈
      RetainedClosedComponents.retained {x : CappedCylinder (U : Set P) |
        R.inputs.level m ≤ R.function x} := by
    dsimp only [k1]
    rw [N.map_axis]
    exact hanchor1
  have hr0 := closed_ball_level_mem_retained N.radius N.radius_pos.le k0 hc0
    R.function (R.inputs.level m) hl0 ha0
  have hr1 := closed_ball_level_mem_retained N.radius N.radius_pos.le k1 hc1
    R.function (R.inputs.level m) hl1 ha1
  intro v
  constructor
  · rw [original_retained_frontier_eq_level_inter R m]
    exact ⟨hr0 v, hl0 v⟩
  · rw [original_retained_frontier_eq_level_inter R m]
    exact ⟨hr1 v, hl1 v⟩

/-- SAME original bottom crossing tube, with no G/calibration/radius input.
The entire closed tube is embedded and interior-outside the actual retained
physical tail, and BOTH WHOLE feet lie in its actual ambient frontier. -/
theorem exists_original_bottom_neat_tube
    (R : OriginalRealization U) (m : ℕ) {D : Set P} {p q : P}
    (T : RegularArcTube D p q) (hD : IsOpen D)
    (h0 : R.bottom_function (T.center 0) = R.inputs.level m)
    (h1 : R.bottom_function (T.center 1) = R.inputs.level m)
    (hanchor0 : bottom (U : Set P) (T.center 0) ∈ retainedSet R m)
    (hanchor1 : bottom (U : Set P) (T.center 1) ∈ retainedSet R m)
    (hcore : ∀ t ∈ Ioo (0 : ℝ) 1, bottom (U : Set P) (T.center t) ∉ retainedSet R m)
    (hd0 : deriv (fun t => R.bottom_function (T.center t)) 0 < 0)
    (hd1 : 0 < deriv (fun t => R.bottom_function (T.center t)) 1) :
    ∃ N : NeatTube T R.bottom_function (R.inputs.level m)
        {x : P | bottom (U : Set P) x ∈ retainedSet R m},
      ∀ v : Metric.closedBall (0 : Fin 3 → ℝ) N.radius,
        bottom (U : Set P) (N.map (⟨0, by constructor <;> norm_num⟩, v)) ∈
          frontier (retainedSet R m) ∧
        bottom (U : Set P) (N.map (⟨1, by constructor <;> norm_num⟩, v)) ∈
          frontier (retainedSet R m) := by
  have hclosed : IsClosed (retainedSet R m) := by
    rw [original_retained_eq_compl_interior_filledHull R m]
    exact isOpen_interior.isClosed_compl
  have hSclosed : IsClosed {x : P | bottom (U : Set P) x ∈ retainedSet R m} :=
    hclosed.preimage (bottom (U : Set P)).continuous
  have hraw : {x : P | bottom (U : Set P) x ∈ retainedSet R m} ⊆
      {x : P | R.inputs.level m ≤ R.bottom_function x} := by
    intro x hx
    have hx' := hx.1
    change R.inputs.level m ≤ R.function (bottom (U : Set P) x) at hx'
    rwa [R.bottom_baseline] at hx'
  obtain ⟨N⟩ := exists_neat_tube T hD hSclosed R.data.bottom_smooth
    (R.inputs.level m) hraw hcore h0 h1 hd0 hd1
  exact ⟨N, original_bottom_neat_tube_feet_frontier R m N hanchor0 hanchor1⟩

/-- Literal original top physical end U. No transport of the type of a
bottom tube is used, and the top baseline identifies the SAME ambient level. -/
theorem exists_original_top_neat_tube
    (R : OriginalRealization U) (m : ℕ) {D : Set U} {p q : U}
    (T : RegularArcTube D p q) (hD : IsOpen D)
    (h0 : R.top_function (T.center 0) = R.inputs.level m)
    (h1 : R.top_function (T.center 1) = R.inputs.level m)
    (hanchor0 : top (U : Set P) (T.center 0) ∈ retainedSet R m)
    (hanchor1 : top (U : Set P) (T.center 1) ∈ retainedSet R m)
    (hcore : ∀ t ∈ Ioo (0 : ℝ) 1, top (U : Set P) (T.center t) ∉ retainedSet R m)
    (hd0 : deriv (fun t => R.top_function (T.center t)) 0 < 0)
    (hd1 : 0 < deriv (fun t => R.top_function (T.center t)) 1) :
    ∃ N : NeatTube T R.top_function (R.inputs.level m)
        {x : U | top (U : Set P) x ∈ retainedSet R m},
      ∀ v : Metric.closedBall (0 : Fin 3 → ℝ) N.radius,
        top (U : Set P) (N.map (⟨0, by constructor <;> norm_num⟩, v)) ∈
          frontier (retainedSet R m) ∧
        top (U : Set P) (N.map (⟨1, by constructor <;> norm_num⟩, v)) ∈
          frontier (retainedSet R m) := by
  have hclosed : IsClosed (retainedSet R m) := by
    rw [original_retained_eq_compl_interior_filledHull R m]
    exact isOpen_interior.isClosed_compl
  have hSclosed : IsClosed {x : U | top (U : Set P) x ∈ retainedSet R m} :=
    hclosed.preimage (top (U : Set P)).continuous
  have hraw : {x : U | top (U : Set P) x ∈ retainedSet R m} ⊆
      {x : U | R.inputs.level m ≤ R.top_function x} := by
    intro x hx
    have hx' := hx.1
    change R.inputs.level m ≤ R.function (top (U : Set P) x) at hx'
    rwa [R.top_baseline] at hx'
  obtain ⟨N⟩ := exists_neat_tube T hD hSclosed R.data.top_smooth
    (R.inputs.level m) hraw hcore h0 h1 hd0 hd1
  exact ⟨N, original_top_neat_tube_feet_frontier R m N hanchor0 hanchor1⟩


end Poincare4D.ActualOriginalNeatTube
