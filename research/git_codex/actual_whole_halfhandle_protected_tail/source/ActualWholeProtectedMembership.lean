import OriginalSmoothRetainedHalfhandleFamily

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualWholeHalfhandleProtectedTail
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube
  CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart RetainedClosedComponents
  ActualWholeCalibratedHalfhandle ActualCompactEndCollar RetainedCollarHalfspace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U} {m : ℕ}

/-- The ENTIRE saved actual native vertical interval lies in the protected
original tail. Its true physical anchor is used for component saturation. -/
theorem bottom_collar_mem_protected_tail
    {D : Set P} {p q : P} {T : RegularArcTube D p q}
    {C : CollaredNeatTube T R.bottom_function (R.inputs.level m)
      {x | bottom (U:Set P) x ∈ retainedSet R m}}
    {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}
    (F : BottomWholeCalibratedHalfhandle R C H) (j : ℕ)
    (hD : ∀ x ∈ D, bottom (U:Set P) x ∈ retainedSet R j)
    (z : ClosedArcTubeDomain F.base.radius) (u : unitInterval) :
    F.collar.map (z,u) ∈ retainedSet R j := by
  have hzD : F.base.map z ∈ D := F.base.tube.image_mem z
  have hanchor := hD (F.base.map z) hzD
  have hbase : R.inputs.level j ≤ R.bottom_function (F.base.map z) := by
    have hh : R.inputs.level j ≤ R.function (bottom (U:Set P) (F.base.map z)) := hanchor.1
    rwa [R.bottom_baseline] at hh
  let vert : unitInterval → CappedCylinder (U:Set P) := fun t => F.collar.map (z,t)
  have hc : Continuous vert := F.collar.continuous.comp
    (continuous_const.prodMk continuous_id)
  have ha : vert 0 ∈ retained {w | R.inputs.level j ≤ R.function w} := by
    change F.collar.map (z,0) ∈ retainedSet R j
    rw [F.collar.zero]
    exact hanchor
  have hraw : ∀ t ∈ (univ:Set unitInterval), R.inputs.level j ≤ R.function (vert t) := by
    intro t _
    change R.inputs.level j ≤ R.function (F.collar.map (z,t))
    rw [F.collar.height]
    exact le_add_of_le_of_nonneg hbase (mul_nonneg F.collar.width_pos.le t.property.1)
  exact image_preconnected_mem_retained (K:=(univ:Set unitInterval)) isPreconnected_univ
    hc.continuousOn (mem_univ _) ha hraw u (mem_univ _)

/-- Every point of the chosen WHOLE actual halfhandle is protected, not just its base. -/
theorem bottom_whole_mem_protected_tail
    {D : Set P} {p q : P} {T : RegularArcTube D p q}
    {C : CollaredNeatTube T R.bottom_function (R.inputs.level m)
      {x | bottom (U:Set P) x ∈ retainedSet R m}}
    {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}
    (F : BottomWholeCalibratedHalfhandle R C H) (j : ℕ)
    (hD : ∀ x ∈ D, bottom (U:Set P) x ∈ retainedSet R j)
    (z : WholeHalfHandleDomain F.base.radius) : F.map z ∈ retainedSet R j :=
  bottom_collar_mem_protected_tail F j hD (F.parameters.map z).1 (F.parameters.map z).2

/-- The ENTIRE saved actual native vertical interval lies in the protected
original tail. Its true physical anchor is used for component saturation. -/
theorem top_collar_mem_protected_tail
    {D : Set U} {p q : U} {T : RegularArcTube D p q}
    {C : CollaredNeatTube T R.top_function (R.inputs.level m)
      {x | top (U:Set P) x ∈ retainedSet R m}}
    {H : RetainedHalfspaceChart C R.function (top (U:Set P))}
    (F : TopWholeCalibratedHalfhandle R C H) (j : ℕ)
    (hD : ∀ x ∈ D, top (U:Set P) x ∈ retainedSet R j)
    (z : ClosedArcTubeDomain F.base.radius) (u : unitInterval) :
    F.collar.map (z,u) ∈ retainedSet R j := by
  have hzD : F.base.map z ∈ D := F.base.tube.image_mem z
  have hanchor := hD (F.base.map z) hzD
  have hbase : R.inputs.level j ≤ R.top_function (F.base.map z) := by
    have hh : R.inputs.level j ≤ R.function (top (U:Set P) (F.base.map z)) := hanchor.1
    rwa [R.top_baseline] at hh
  let vert : unitInterval → CappedCylinder (U:Set P) := fun t => F.collar.map (z,t)
  have hc : Continuous vert := F.collar.continuous.comp
    (continuous_const.prodMk continuous_id)
  have ha : vert 0 ∈ retained {w | R.inputs.level j ≤ R.function w} := by
    change F.collar.map (z,0) ∈ retainedSet R j
    rw [F.collar.zero]
    exact hanchor
  have hraw : ∀ t ∈ (univ:Set unitInterval), R.inputs.level j ≤ R.function (vert t) := by
    intro t _
    change R.inputs.level j ≤ R.function (F.collar.map (z,t))
    rw [F.collar.height]
    exact le_add_of_le_of_nonneg hbase (mul_nonneg F.collar.width_pos.le t.property.1)
  exact image_preconnected_mem_retained (K:=(univ:Set unitInterval)) isPreconnected_univ
    hc.continuousOn (mem_univ _) ha hraw u (mem_univ _)

/-- Every point of the chosen WHOLE actual halfhandle is protected, not just its base. -/
theorem top_whole_mem_protected_tail
    {D : Set U} {p q : U} {T : RegularArcTube D p q}
    {C : CollaredNeatTube T R.top_function (R.inputs.level m)
      {x | top (U:Set P) x ∈ retainedSet R m}}
    {H : RetainedHalfspaceChart C R.function (top (U:Set P))}
    (F : TopWholeCalibratedHalfhandle R C H) (j : ℕ)
    (hD : ∀ x ∈ D, top (U:Set P) x ∈ retainedSet R j)
    (z : WholeHalfHandleDomain F.base.radius) : F.map z ∈ retainedSet R j :=
  top_collar_mem_protected_tail F j hD (F.parameters.map z).1 (F.parameters.map z).2

end Poincare4D.ActualWholeHalfhandleProtectedTail
