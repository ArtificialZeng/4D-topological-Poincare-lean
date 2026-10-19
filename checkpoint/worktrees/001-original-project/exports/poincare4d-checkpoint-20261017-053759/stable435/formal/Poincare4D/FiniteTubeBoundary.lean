import Poincare4D.FiniteGeneratorTubes
import Poincare4D.FiniteKinkBoundaryDefs

/-! The entire transported product tubes, including their transverse edges,
lie in the actual literal finite-kink boundary. The full-source boundary
compatibility is proved on all representatives of the common adjunction. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteKinkGeneratorTubes
open Set Metric Topology ContinuousMap GlobalSelfPlumbing
open DifferentialGeometry.Topology
open TwoKinkGeneratorTubes (corridor oldOutside)
variable {n:ℕ}

theorem corridor_norm_lt_three {z:Plane} (hz:z∈corridor) : ‖z‖<3 :=
  (Complex.norm_le_abs_re_add_abs_im z).trans_lt (by linarith [hz.1,hz.2])

def modelBoundary (sign : Fin n→Bool) : Set (Σ k,Space (sign k)) :=
  {p | p.2∈GlobalPlumbingBoundaryDefs.boundarySet (sign p.1)}

/-- Full representativewise physical-boundary identification, not just a
central-circle or chart-center calculation. -/
theorem actualMap_mem_boundary_iff (sign : Fin n→Bool) (x : CommonSpace sign) :
    actualMap sign x∈FiniteKinkBoundary.boundarySet sign ↔ oldMap sign x∈modelBoundary sign := by
  induction x using Quot.ind with
  | mk x=>
    cases x with
    | inl x=>
      rcases x with ⟨k,p⟩
      change FiniteKinkPlumbing.localInclusion sign k p∈
          FiniteKinkBoundary.boundarySet sign ↔
        localInclusion (sign k) p∈GlobalPlumbingBoundaryDefs.boundarySet (sign k)
      rw [FiniteKinkBoundary.localInclusion_mem_iff,GlobalPlumbingBoundaryDefs.localInclusion_mem_iff]
    | inr x=>
      rcases x with ⟨k,p⟩
      change FiniteKinkPlumbing.outsideInclusion sign (translatedOutside k p)∈FiniteKinkBoundary.boundarySet sign ↔
        outsideInclusion (sign k) (oldOutside p)∈GlobalPlumbingBoundaryDefs.boundarySet (sign k)
      rw [FiniteKinkBoundary.outsideInclusion_mem_iff,GlobalPlumbingBoundaryDefs.outsideInclusion_mem_iff]
      change ¬(‖translation k p.1‖<FiniteKinkPorts.outerRadius n ∧ ‖(p.2:Plane)‖<normalRadius) ↔
        ¬(‖(p.1:Plane)‖<3 ∧ ‖(p.2:Plane)‖<normalRadius)
      simp only [translation_norm_lt_outer k p.1.2,corridor_norm_lt_three p.1.2,true_and]

theorem tube_mem_boundary (sign : Fin n→Bool) (k : Fin n) (p : SolidTorus sign k) :
    tube sign k p∈FiniteKinkBoundary.boundarySet sign := by
  apply (actualMap_mem_boundary_iff sign (coordinateLift sign k p)).mpr
  rw [coordinateLift_spec]
  exact (BoundaryProtectedTube.tube (sign k) (p.1,diskInclusion sign k p.2)).2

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

end Poincare4D.FiniteKinkGeneratorTubes
