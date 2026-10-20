import ActualWholeProtectedMembership
import OriginalRetainedStrictInterior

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
  ActualWholeCalibratedHalfhandle ActualCompactEndCollar

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U} {m : ℕ}

/-- With a genuinely interior physical base, the ENTIRE saved vertical
interval is interior to the original protected tail. -/
theorem bottom_collar_mem_protected_interior
    {D : Set P} {p q : P} {T : RegularArcTube D p q}
    {C : CollaredNeatTube T R.bottom_function (R.inputs.level m)
      {x | bottom (U:Set P) x ∈ retainedSet R m}}
    {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}
    (F : BottomWholeCalibratedHalfhandle R C H) (j : ℕ)
    (hD : ∀ x ∈ D, bottom (U:Set P) x ∈ interior (retainedSet R j))
    (z : ClosedArcTubeDomain F.base.radius) (u : unitInterval) :
    F.collar.map (z,u) ∈ interior (retainedSet R j) := by
  have hzD : F.base.map z ∈ D := F.base.tube.image_mem z
  by_cases hu : u=0
  · rw [hu,F.collar.zero]
    exact hD _ hzD
  have hmem : F.collar.map (z,u) ∈ retainedSet R j :=
    bottom_collar_mem_protected_tail F j (fun x hx => interior_subset (hD x hx)) z u
  have hune : (u:ℝ) ≠ 0 := by
    intro h
    exact hu (Subtype.ext h)
  have hup : 0 < (u:ℝ) := lt_of_le_of_ne u.property.1 (Ne.symm hune)
  have hanchor : bottom (U:Set P) (F.base.map z) ∈ retainedSet R j :=
    interior_subset (hD _ hzD)
  have hbase : R.inputs.level j ≤ R.bottom_function (F.base.map z) := by
    have hh : R.inputs.level j ≤ R.function (bottom (U:Set P) (F.base.map z)) := hanchor.1
    rwa [R.bottom_baseline] at hh
  have hstrict : R.inputs.level j < R.function (F.collar.map (z,u)) := by
    rw [F.collar.height]
    exact lt_add_of_le_of_pos hbase (mul_pos F.collar.width_pos hup)
  exact original_retained_strict_mem_interior R j _ hmem hstrict

/-- The WHOLE chosen actual five-dimensional image lies in the original tail interior. -/
theorem bottom_whole_mem_protected_interior
    {D : Set P} {p q : P} {T : RegularArcTube D p q}
    {C : CollaredNeatTube T R.bottom_function (R.inputs.level m)
      {x | bottom (U:Set P) x ∈ retainedSet R m}}
    {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}
    (F : BottomWholeCalibratedHalfhandle R C H) (j : ℕ)
    (hD : ∀ x ∈ D, bottom (U:Set P) x ∈ interior (retainedSet R j))
    (z : WholeHalfHandleDomain F.base.radius) : F.map z ∈ interior (retainedSet R j) :=
  bottom_collar_mem_protected_interior F j hD (F.parameters.map z).1 (F.parameters.map z).2

/-- With a genuinely interior physical base, the ENTIRE saved vertical
interval is interior to the original protected tail. -/
theorem top_collar_mem_protected_interior
    {D : Set U} {p q : U} {T : RegularArcTube D p q}
    {C : CollaredNeatTube T R.top_function (R.inputs.level m)
      {x | top (U:Set P) x ∈ retainedSet R m}}
    {H : RetainedHalfspaceChart C R.function (top (U:Set P))}
    (F : TopWholeCalibratedHalfhandle R C H) (j : ℕ)
    (hD : ∀ x ∈ D, top (U:Set P) x ∈ interior (retainedSet R j))
    (z : ClosedArcTubeDomain F.base.radius) (u : unitInterval) :
    F.collar.map (z,u) ∈ interior (retainedSet R j) := by
  have hzD : F.base.map z ∈ D := F.base.tube.image_mem z
  by_cases hu : u=0
  · rw [hu,F.collar.zero]
    exact hD _ hzD
  have hmem : F.collar.map (z,u) ∈ retainedSet R j :=
    top_collar_mem_protected_tail F j (fun x hx => interior_subset (hD x hx)) z u
  have hune : (u:ℝ) ≠ 0 := by
    intro h
    exact hu (Subtype.ext h)
  have hup : 0 < (u:ℝ) := lt_of_le_of_ne u.property.1 (Ne.symm hune)
  have hanchor : top (U:Set P) (F.base.map z) ∈ retainedSet R j :=
    interior_subset (hD _ hzD)
  have hbase : R.inputs.level j ≤ R.top_function (F.base.map z) := by
    have hh : R.inputs.level j ≤ R.function (top (U:Set P) (F.base.map z)) := hanchor.1
    rwa [R.top_baseline] at hh
  have hstrict : R.inputs.level j < R.function (F.collar.map (z,u)) := by
    rw [F.collar.height]
    exact lt_add_of_le_of_pos hbase (mul_pos F.collar.width_pos hup)
  exact original_retained_strict_mem_interior R j _ hmem hstrict

/-- The WHOLE chosen actual five-dimensional image lies in the original tail interior. -/
theorem top_whole_mem_protected_interior
    {D : Set U} {p q : U} {T : RegularArcTube D p q}
    {C : CollaredNeatTube T R.top_function (R.inputs.level m)
      {x | top (U:Set P) x ∈ retainedSet R m}}
    {H : RetainedHalfspaceChart C R.function (top (U:Set P))}
    (F : TopWholeCalibratedHalfhandle R C H) (j : ℕ)
    (hD : ∀ x ∈ D, top (U:Set P) x ∈ interior (retainedSet R j))
    (z : WholeHalfHandleDomain F.base.radius) : F.map z ∈ interior (retainedSet R j) :=
  top_collar_mem_protected_interior F j hD (F.parameters.map z).1 (F.parameters.map z).2

end Poincare4D.ActualWholeHalfhandleProtectedTail
