import SimultaneousProductDiffeomorphism
import LevelSlices
import DifferentialGeometry.Topology.Attachment.Homeomorph

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualLevelIsotopySlabExtension

/-- Genuine previously proved compact ambient isotopy data. This is NOT a
desired sublevel map or a desired slab product. -/
structure CompactLevelIsotopy (X : Type) [TopologicalSpace X] where
  maps : ℝ→X≃ₜX
  zero : ∀x,maps 0 x=x
  joint : Continuous (fun p : X×ℝ=>maps p.2 p.1)
  joint_inverse : Continuous (fun p : X×ℝ=>(maps p.2).symm p.1)
  support : Set X
  compact_support : IsCompact support
  stationary : ∀t x,x∉support→maps t x=x

namespace CompactLevelIsotopy
variable {X : Type} [TopologicalSpace X] (I : CompactLevelIsotopy X)

theorem preserves_set_of_fixed (Q : Set X) (hf : ∀t x,x∈Q→I.maps t x=x)
    (t : ℝ) (x : X) : I.maps t x∈Q ↔ x∈Q := by
  constructor
  · intro h
    have heq : I.maps t x=x := (I.maps t).injective (hf t (I.maps t x) h)
    exact heq ▸ h
  · intro h
    rwa [hf t x h]

end CompactLevelIsotopy

open SimultaneousFiniteAmbientTransversality ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

variable {ι κ X : Type} [Fintype ι] [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [T2Space X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r : ι→ℝ} {O : ι→Opens X}
  {T : ∀i,NormalSphereProduct (r i) ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O i}
  {C : Set X} {f : κ→CellBoundary 3→X} {ε : ι→ℝ}

/-- The actual frozen simultaneous ambient family supplies ALL isotopy data
without a desired-family certificate. No smoothness is assigned to a TOP slab. -/
def compactLevelIsotopyOfSimultaneous (D : FiniteParallelData r O T C f ε) :
    CompactLevelIsotopy X where
  maps t := (simultaneousAmbient D t).toHomeomorph
  zero := simultaneousAmbient_zero D
  joint := (simultaneousAmbient_joint_smooth D).continuous
  joint_inverse := (simultaneousAmbient_joint_inverse_smooth D).continuous
  support := simultaneousCore D
  compact_support := simultaneousCore_compact D
  stationary := simultaneousAmbient_stationary D

end Poincare4D.ActualLevelIsotopySlabExtension
