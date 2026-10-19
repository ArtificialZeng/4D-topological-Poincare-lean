import Poincare4D.TwoKinkGeneratorTubes
import Poincare4D.TwoKinkBoundaryDefs

/-! The entire transported product tubes, including their transverse edges,
lie in the actual literal two-kink boundary. The full-source boundary
compatibility is proved on all representatives of the common adjunction. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoKinkGeneratorTubes
open Set Metric Topology ContinuousMap GlobalSelfPlumbing
open DifferentialGeometry.Topology

def modelBoundary (sign : Bool→Bool) : Set (Σ k,Space (sign k)) :=
  {p | p.2∈GlobalPlumbingBoundaryDefs.boundarySet (sign p.1)}

theorem corridor_norm_lt_three {z : Plane} (hz : z∈corridor) : ‖z‖<3 :=
  (Complex.norm_le_abs_re_add_abs_im z).trans_lt (by linarith [hz.1,hz.2])

theorem shiftedCompression_norm_lt_three (k : Bool) {z : Plane} (hz : z∈corridor) :
    ‖shiftedCompression k z‖<3 := by
  have hn := Complex.norm_le_abs_re_add_abs_im (shiftedCompression k z)
  rw [shiftedCompression_re,shiftedCompression_im] at hn
  have ht := abs_add_le (groupCenter k).re (squeeze z.re)
  have hg : |(groupCenter k).re|=1 := by cases k <;> norm_num [groupCenter]
  rw [hg] at ht
  have hs := squeeze_bound hz.1
  linarith [hz.2]

/-- Full representativewise physical-boundary identification, not just a
central-circle or chart-center calculation. -/
theorem actualMap_mem_boundary_iff (sign : Bool→Bool) (x : CommonSpace sign) :
    actualMap sign x∈TwoKinkBoundary.boundarySet sign ↔ oldMap sign x∈modelBoundary sign := by
  induction x using Quot.ind with
  | mk x=>
    cases x with
    | inl x=>
      rcases x with ⟨k,p⟩
      change TwoKinkPlumbing.localInclusion sign k (LocalPlumbingPortSwap.localPortSwap (sign k) p)∈
          TwoKinkBoundary.boundarySet sign ↔
        localInclusion (sign k) p∈GlobalPlumbingBoundaryDefs.boundarySet (sign k)
      rw [TwoKinkBoundary.localInclusion_mem_iff,GlobalPlumbingBoundaryDefs.localInclusion_mem_iff,
        LocalPlumbingPortSwap.localPortSwap_mem_localBoundary_iff]
    | inr x=>
      rcases x with ⟨k,p⟩
      change TwoKinkPlumbing.outsideInclusion sign (compressedOutside k p)∈TwoKinkBoundary.boundarySet sign ↔
        outsideInclusion (sign k) (oldOutside p)∈GlobalPlumbingBoundaryDefs.boundarySet (sign k)
      rw [TwoKinkBoundary.outsideInclusion_mem_iff,GlobalPlumbingBoundaryDefs.outsideInclusion_mem_iff]
      change ¬(‖shiftedCompression k p.1‖<3 ∧ ‖(p.2:Plane)‖<normalRadius) ↔
        ¬(‖(p.1:Plane)‖<3 ∧ ‖(p.2:Plane)‖<normalRadius)
      simp only [shiftedCompression_norm_lt_three k p.1.2,corridor_norm_lt_three p.1.2,true_and]

theorem tube_mem_boundary (sign : Bool→Bool) (k : Bool) (p : SolidTorus sign k) :
    tube sign k p∈TwoKinkBoundary.boundarySet sign := by
  apply (actualMap_mem_boundary_iff sign (coordinateLift sign k p)).mpr
  rw [coordinateLift_spec]
  exact (BoundaryProtectedTube.tube (sign k) (p.1,diskInclusion sign k p.2)).2

def boundaryTube (sign : Bool→Bool) (k : Bool) : C(SolidTorus sign k,TwoKinkBoundary.BoundarySpace sign) :=
  ⟨fun p=>⟨tube sign k p,tube_mem_boundary sign k p⟩,(tube sign k).continuous.subtype_mk _⟩

theorem isClosedEmbedding_boundaryTube (sign : Bool→Bool) (k : Bool) :
    IsClosedEmbedding (boundaryTube sign k) :=
  (boundaryTube sign k).continuous.isClosedEmbedding
    (fun _ _ h=>(isClosedEmbedding_tube sign k).injective (congrArg Subtype.val h))

theorem disjoint_boundaryTubes (sign : Bool→Bool) :
    Pairwise (fun k j=>Disjoint (range (boundaryTube sign k)) (range (boundaryTube sign j))) := by
  intro k j hkj
  rw [disjoint_left]
  rintro _ ⟨p,rfl⟩ ⟨q,h⟩
  exact Set.disjoint_left.mp (disjoint_tubes sign hkj) ⟨p,rfl⟩ ⟨q,congrArg Subtype.val h⟩

end Poincare4D.TwoKinkGeneratorTubes
