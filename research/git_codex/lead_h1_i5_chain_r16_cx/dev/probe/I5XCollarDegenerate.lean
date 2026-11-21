import DGPI5
import I5XBoundaryWitnessModel
import I5XInteriorLoops

noncomputable section
set_option autoImplicit false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap FundamentalGroupoid

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- The zero-generator branch retains its exact normal-generation hypothesis. -/
theorem i5CollaredGenerators_zero {X : Set (W U)} (N : NeatFrontier U X) (B : Set (W U))
    (base : Fin 0 → frontier X) (loop : ∀ i, Path (base i) (base i))
    (hgen : I5C.GeneratesPi1Normal base loop) : Nonempty (DGP.I5CollaredGenerators N B 0) := by
  refine ⟨{
    collar := fun i => Fin.elim0 i
    disjoint := fun i => Fin.elim0 i
    generator := fun i => Fin.elim0 i
    generates := ?_
    boundary := fun i => Fin.elim0 i
    extend_smooth := fun i => Fin.elim0 i
    radial := fun i => Fin.elim0 i }⟩
  simpa [I5C.GeneratesPi1Normal] using hgen

/-- The two physical faces of the capped native cylinder are disjoint. -/
theorem collar_physical_faces_disjoint :
    Disjoint (range (bottom (U : Set P))) (range (top (U : Set P))) := by
  apply disjoint_left.mpr
  rintro w ⟨p, rfl⟩ ⟨u, h⟩
  have h01 := congrArg (fun z : W U => (z.val.2 : ℝ)) h
  exact one_ne_zero h01

end Poincare4D.H1.Handle.I5X
