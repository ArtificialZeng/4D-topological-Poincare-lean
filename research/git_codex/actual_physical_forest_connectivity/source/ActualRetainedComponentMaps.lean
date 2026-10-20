import ActualPhysicalFiniteComponents
import ActualFilledRegularTailIdentity
import FiniteFibreForest

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualPhysicalForestConnectivity
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ActualFilledRegularTailIdentity ActualFiniteBoundaryComponentSelection

/-- The ordinary quotient map on connected components induced by a genuine
continuous map. Its relation-respect proof uses actual connected images. -/
def componentMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) : ConnectedComponents X → ConnectedComponents Y :=
  Quotient.map f (by
    intro x y hxy
    change connectedComponent x = connectedComponent y at hxy
    change connectedComponent (f x) = connectedComponent (f y)
    have hy : y ∈ connectedComponent x := by rw [hxy]; exact mem_connectedComponent
    exact connectedComponent_eq (f.continuous.mapsTo_connectedComponent x hy))

@[simp] theorem componentMap_mk {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (x : X) :
    componentMap f (ConnectedComponents.mk x) = ConnectedComponents.mk (f x) := rfl

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U)

/-- Actual retained tails are antitone in the ORIGINAL stage index. The
proof uses the already-proved literal filled-hull identity and exhaustion
inclusion; it does not assume an inclusion of the desired improved tails. -/
theorem original_retained_stage_antitone {m n : ℕ} (hmn : m ≤ n) :
    retainedSet R n ⊆ retainedSet R m := by
  rw [original_retained_eq_compl_interior_filledHull R n,
    original_retained_eq_compl_interior_filledHull R m]
  exact compl_subset_compl.mpr (interior_mono
    (FilledCompactHull.filledHull_mono (R.exhaustion.subset hmn)))

variable {X : Type} [TopologicalSpace X]

/-- The literal trace of an original retained stage under a physical-end map. -/
def physicalTrace (e : C(X,CappedCylinder (U:Set P))) (n : ℕ) : Set X :=
  e ⁻¹' retainedSet R n

/-- SAME-stage physical inclusion into the actual W retained tail. -/
def physicalToW (e : C(X,CappedCylinder (U:Set P))) (n : ℕ) :
    C(physicalTrace R e n, retainedSet R n) where
  toFun x := ⟨e x.val, x.property⟩
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _

/-- Genuine deep-to-middle physical inclusion from the original stage order. -/
def physicalToMiddle (e : C(X,CappedCylinder (U:Set P)))
    {m n : ℕ} (hmn : m ≤ n) : C(physicalTrace R e n, physicalTrace R e m) where
  toFun x := ⟨x.val, original_retained_stage_antitone R hmn x.property⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- Natural component map to SAME deep W. No middle-to-deep inference is made. -/
def physicalComponentToW (e : C(X,CappedCylinder (U:Set P))) (n : ℕ) :
    ConnectedComponents (physicalTrace R e n) → ConnectedComponents (retainedSet R n) :=
  componentMap (physicalToW R e n)

/-- Natural component map induced by genuine deep-to-middle physical inclusion. -/
def physicalComponentToMiddle (e : C(X,CappedCylinder (U:Set P)))
    {m n : ℕ} (hmn : m ≤ n) :
    ConnectedComponents (physicalTrace R e n) → ConnectedComponents (physicalTrace R e m) :=
  componentMap (physicalToMiddle R e hmn)

@[simp] theorem physicalComponentToW_mk (e : C(X,CappedCylinder (U:Set P)))
    (n : ℕ) (x : physicalTrace R e n) :
    physicalComponentToW R e n (ConnectedComponents.mk x) =
      ConnectedComponents.mk (physicalToW R e n x) := rfl

@[simp] theorem physicalComponentToMiddle_mk (e : C(X,CappedCylinder (U:Set P)))
    {m n : ℕ} (hmn : m ≤ n) (x : physicalTrace R e n) :
    physicalComponentToMiddle R e hmn (ConnectedComponents.mk x) =
      ConnectedComponents.mk (physicalToMiddle R e hmn x) := rfl

/-- Actual bottom finite index supply; no finite-components hypothesis is added. -/
theorem original_bottom_component_index_finite (n : ℕ) :
    Finite (ConnectedComponents (physicalTrace R (bottom (U:Set P)) n)) :=
  original_bottom_retained_finite_components R n

/-- Actual U-valued top finite index supply. -/
theorem original_top_component_index_finite (n : ℕ) :
    Finite (ConnectedComponents (physicalTrace R (top (U:Set P)) n)) :=
  original_top_retained_finite_components R n

end Poincare4D.ActualPhysicalForestConnectivity
