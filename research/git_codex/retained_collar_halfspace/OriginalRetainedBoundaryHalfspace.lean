import SourceSafeRetainedHalfspaceChart

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.OriginalRetainedBoundaryHalfspace
open ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube
  CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart RetainedClosedComponents
  ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ActualFilledRegularTailIdentity

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- SAME original bottom data produce a whole charted neat tube and actual
two-sided retained halfspace collars on its entire two closed feet. No G,
germ, halfspace or ambient-chart certificate is a final hypothesis. -/
theorem exists_original_bottom_retained_halfspace_tube
    (R : OriginalRealization U) (m : ℕ) {D : Set P} {p q : P}
    (T : RegularArcTube D p q) (hD : IsOpen D)
    (h0 : R.bottom_function (T.center 0) = R.inputs.level m)
    (h1 : R.bottom_function (T.center 1) = R.inputs.level m)
    (hanchor0 : bottom (U : Set P) (T.center 0) ∈ retainedSet R m)
    (hanchor1 : bottom (U : Set P) (T.center 1) ∈ retainedSet R m)
    (hcore : ∀ t ∈ Ioo (0 : ℝ) 1,
      bottom (U : Set P) (T.center t) ∉ retainedSet R m)
    (hd0 : deriv (fun t => R.bottom_function (T.center t)) 0 < 0)
    (hd1 : 0 < deriv (fun t => R.bottom_function (T.center t)) 1) :
    ∃ C : CollaredNeatTube T R.bottom_function (R.inputs.level m)
        {x : P | bottom (U : Set P) x ∈ retainedSet R m},
      Nonempty (RetainedHalfspaceChart C R.function (bottom (U : Set P))) ∧
      ∀ v : Metric.closedBall (0 : Fin 3 → ℝ) C.neat.radius,
        bottom (U : Set P) (C.neat.map (⟨0,by constructor <;> norm_num⟩,v)) ∈
          frontier (retainedSet R m) ∧
        bottom (U : Set P) (C.neat.map (⟨1,by constructor <;> norm_num⟩,v)) ∈
          frontier (retainedSet R m) := by
  have hclosed : IsClosed (retainedSet R m) := by
    rw [original_retained_eq_compl_interior_filledHull R m]
    exact isOpen_interior.isClosed_compl
  have hSclosed : IsClosed {x : P | bottom (U : Set P) x ∈ retainedSet R m} :=
    hclosed.preimage (bottom (U : Set P)).continuous
  have hraw : {x : P | bottom (U : Set P) x ∈ retainedSet R m} ⊆
      {x : P | R.inputs.level m ≤ R.bottom_function x} := by
    intro x hx
    have hx' : R.inputs.level m ≤ R.function (bottom (U : Set P) x) := hx.1
    rwa [R.bottom_baseline] at hx'
  obtain ⟨C⟩ := exists_collared_neat_tube T hD hSclosed R.data.bottom_smooth
    (R.inputs.level m) hraw hcore h0 h1 hd0 hd1
  obtain ⟨C',_,_,_,_,H⟩ := exists_source_safe_retained_halfspace_chart (M := P) (T := T)
    R.function (bottom (U : Set P)) (bottom (U : Set P)).continuous
    R.bottom_baseline C hD R.data.bottom_smooth h0 h1 hanchor0 hanchor1 hd0 hd1
  exact ⟨C',H,original_bottom_neat_tube_feet_frontier R m C'.neat hanchor0 hanchor1⟩

/-- Literal SAME original top physical end U, with the SAME ambient W
retained set and original level. No bottom/top type substitution is made. -/
theorem exists_original_top_retained_halfspace_tube
    (R : OriginalRealization U) (m : ℕ) {D : Set U} {p q : U}
    (T : RegularArcTube D p q) (hD : IsOpen D)
    (h0 : R.top_function (T.center 0) = R.inputs.level m)
    (h1 : R.top_function (T.center 1) = R.inputs.level m)
    (hanchor0 : top (U : Set P) (T.center 0) ∈ retainedSet R m)
    (hanchor1 : top (U : Set P) (T.center 1) ∈ retainedSet R m)
    (hcore : ∀ t ∈ Ioo (0 : ℝ) 1,
      top (U : Set P) (T.center t) ∉ retainedSet R m)
    (hd0 : deriv (fun t => R.top_function (T.center t)) 0 < 0)
    (hd1 : 0 < deriv (fun t => R.top_function (T.center t)) 1) :
    ∃ C : CollaredNeatTube T R.top_function (R.inputs.level m)
        {x : U | top (U : Set P) x ∈ retainedSet R m},
      Nonempty (RetainedHalfspaceChart C R.function (top (U : Set P))) ∧
      ∀ v : Metric.closedBall (0 : Fin 3 → ℝ) C.neat.radius,
        top (U : Set P) (C.neat.map (⟨0,by constructor <;> norm_num⟩,v)) ∈
          frontier (retainedSet R m) ∧
        top (U : Set P) (C.neat.map (⟨1,by constructor <;> norm_num⟩,v)) ∈
          frontier (retainedSet R m) := by
  have hclosed : IsClosed (retainedSet R m) := by
    rw [original_retained_eq_compl_interior_filledHull R m]
    exact isOpen_interior.isClosed_compl
  have hSclosed : IsClosed {x : U | top (U : Set P) x ∈ retainedSet R m} :=
    hclosed.preimage (top (U : Set P)).continuous
  have hraw : {x : U | top (U : Set P) x ∈ retainedSet R m} ⊆
      {x : U | R.inputs.level m ≤ R.top_function x} := by
    intro x hx
    have hx' : R.inputs.level m ≤ R.function (top (U : Set P) x) := hx.1
    rwa [R.top_baseline] at hx'
  obtain ⟨C⟩ := exists_collared_neat_tube T hD hSclosed R.data.top_smooth
    (R.inputs.level m) hraw hcore h0 h1 hd0 hd1
  obtain ⟨C',_,_,_,_,H⟩ := exists_source_safe_retained_halfspace_chart (M := U) (T := T)
    R.function (top (U : Set P)) (top (U : Set P)).continuous
    R.top_baseline C hD R.data.top_smooth h0 h1 hanchor0 hanchor1 hd0 hd1
  exact ⟨C',H,original_top_neat_tube_feet_frontier R m C'.neat hanchor0 hanchor1⟩

end Poincare4D.OriginalRetainedBoundaryHalfspace
