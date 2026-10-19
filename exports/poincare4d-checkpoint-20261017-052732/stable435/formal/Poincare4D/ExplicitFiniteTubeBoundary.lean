import Poincare4D.ExplicitFiniteGeneratorTubes
import Poincare4D.FiniteKinkBoundaryDefs

/-! The entire transported product tubes, including their transverse edges,
lie in the actual literal finite-kink boundary. The full-source boundary
compatibility is proved on all representatives of the common adjunction. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ExplicitFiniteGeneratorTubes
open Set Metric Topology ContinuousMap GlobalSelfPlumbing
open DifferentialGeometry.Topology
open FiniteKinkGeneratorTubes
open TwoKinkGeneratorTubes (corridor oldOutside)
variable {n:ℕ}

theorem tube_mem_boundary (sign : Fin n→Bool) (k : Fin n) (p : SolidTorus sign k) :
    tube sign k p∈FiniteKinkBoundary.boundarySet sign := by
  apply (actualMap_mem_boundary_iff sign (coordinateLift sign k p)).mpr
  rw [coordinateLift_spec]
  exact (ExplicitProtectedTube.tube (sign k) (p.1,diskInclusion sign k p.2)).2

def boundaryTube (sign : Fin n→Bool) (k : Fin n) : C(SolidTorus sign k,FiniteKinkBoundary.BoundarySpace sign) :=
  ⟨fun p=>⟨tube sign k p,tube_mem_boundary sign k p⟩,(tube sign k).continuous.subtype_mk _⟩

theorem isClosedEmbedding_boundaryTube (sign : Fin n→Bool) (k : Fin n) :
    IsClosedEmbedding (boundaryTube sign k) :=
  (boundaryTube sign k).continuous.isClosedEmbedding
    (fun _ _ h=>(isClosedEmbedding_tube sign k).injective (congrArg Subtype.val h))

theorem disjoint_boundaryTubes (sign : Fin n→Bool) :
    Pairwise (fun k j=>Disjoint (range (boundaryTube sign k)) (range (boundaryTube sign j))) := by
  intro k j hkj
  rw [disjoint_left]
  rintro _ ⟨p,rfl⟩ ⟨q,h⟩
  exact Set.disjoint_left.mp (disjoint_tubes sign hkj) ⟨p,rfl⟩ ⟨q,congrArg Subtype.val h⟩

end Poincare4D.ExplicitFiniteGeneratorTubes
