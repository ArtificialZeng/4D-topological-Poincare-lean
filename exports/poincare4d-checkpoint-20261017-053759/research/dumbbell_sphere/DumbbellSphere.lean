import Poincare4D.CutDumbbell
import Poincare4D.SphereCutTube
import Poincare4D.CocoreBall

/-! The actual joining adjunction is closed embedded in the same S3.
Both feet are parameterized by genuine closed Euclidean three-balls and
the entire tube endpoint disks lie on their two-sphere boundaries.
The joining union is not yet recognized as a ball or a standard pair. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CutDumbbell
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology ActualParentKirbyBridge

theorem dumbbell_mem_sphere (negative : Bool) (x : closedBall (0:CutParentBall.E4) 1)
    (hx : x ∈ dumbbellSet negative) : (x:CutParentBall.E4) ∈ sphere (0:CutParentBall.E4) 1 := by
  rcases hx with ⟨p,rfl⟩ | ⟨⟨b,p⟩,rfl⟩
  · exact CutTubeBoundary.ballTube_mem_sphere negative p
  · exact CutParentCocore.ballCocore_mem_sphere negative b p

instance instCompactJoiningSpace (negative : Bool) : CompactSpace (JoiningSpace negative) :=
  (isQuotientMap_adjunctionMk (endInclusion negative) (footAttachment negative)).surjective.compactSpace
    (continuous_adjunctionMk (endInclusion negative) (footAttachment negative))

def sphereInclusion (negative : Bool) :
    C(JoiningSpace negative,sphere (0:CutParentBall.E4) 1) where
  toFun p := ⟨inclusion negative p,dumbbell_mem_sphere negative _
    ((range_inclusion negative).subset (mem_range_self p))⟩
  continuous_toFun := (continuous_subtype_val.comp (inclusion negative).continuous).subtype_mk _

theorem isClosedEmbedding_sphereInclusion (negative : Bool) :
    IsClosedEmbedding (sphereInclusion negative) := by
  apply (sphereInclusion negative).continuous.isClosedEmbedding
  intro p q h
  exact (isClosedEmbedding_inclusion negative).injective
    (Subtype.ext (congrArg (fun x : sphere (0:CutParentBall.E4) 1 => (x:CutParentBall.E4)) h))

theorem sphereInclusion_tube (negative : Bool) (x : Cylinder negative) :
    sphereInclusion negative (adjunctionCell (endInclusion negative) (footAttachment negative) x) =
      CutTubeBoundary.sphereTube negative x := rfl

theorem sphereInclusion_feet (negative : Bool) (b : Bool) (p : Cocore) :
    sphereInclusion negative (adjunctionLower (i:=endInclusion negative)
      (footAttachment negative) (b,p)) = CutParentCocore.sphereCocore negative b p := rfl

/-- These ball maps parameterize the same actual complete co-core copies. -/
def footBall (negative b : Bool) :
    C(closedBall (0:CocoreBall.E3) 1,sphere (0:CutParentBall.E4) 1) :=
  (CutParentCocore.sphereCocore negative b).comp
    ⟨CocoreBall.parameterization,CocoreBall.parameterization.continuous⟩

theorem isClosedEmbedding_footBall (negative b : Bool) : IsClosedEmbedding (footBall negative b) :=
  (CutParentCocore.isClosedEmbedding_sphereCocore negative b).comp
    CocoreBall.parameterization.isClosedEmbedding

theorem range_footBall (negative b : Bool) :
    range (footBall negative b) = range (CutParentCocore.sphereCocore negative b) := by
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨CocoreBall.parameterization x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨CocoreBall.homeomorph x,congrArg (CutParentCocore.sphereCocore negative b)
      (CocoreBall.parameterization_homeomorph x)⟩

theorem disjoint_footBall (negative : Bool) :
    Disjoint (range (footBall negative false)) (range (footBall negative true)) := by
  rw [range_footBall,range_footBall]
  exact CutParentCocore.disjoint_sphereCocore negative

/-- The same whole attaching disk, expressed in the actual ball parameters. -/
def endDisk (negative : Bool) :
    C(CutGeneratorLift.NormalDisk negative,closedBall (0:CocoreBall.E3) 1) :=
  ⟨fun w => CocoreBall.homeomorph (tubeCutDisk negative w),
    CocoreBall.homeomorph.continuous.comp (tubeCutDisk negative).continuous⟩

theorem isClosedEmbedding_endDisk (negative : Bool) : IsClosedEmbedding (endDisk negative) :=
  CocoreBall.homeomorph.isClosedEmbedding.comp (isClosedEmbedding_tubeCutDisk negative)

theorem endDisk_mem_sphere (negative : Bool) (w : CutGeneratorLift.NormalDisk negative) :
    (endDisk negative w:CocoreBall.E3) ∈ sphere (0:CocoreBall.E3) 1 :=
  CocoreBall.tubeCutDisk_mem_sphere negative w

theorem footBall_endDisk (negative b : Bool) (w : CutGeneratorLift.NormalDisk negative) :
    footBall negative b (endDisk negative w) =
      CutParentCocore.sphereCocore negative b (tubeCutDisk negative w) :=
  congrArg (CutParentCocore.sphereCocore negative b)
    (CocoreBall.parameterization_homeomorph (tubeCutDisk negative w))

theorem sphereTube_zero_footBall (negative : Bool) (w : CutGeneratorLift.NormalDisk negative) :
    CutTubeBoundary.sphereTube negative (0,w) = footBall negative false (endDisk negative w) := by
  rw [footBall_endDisk,CutTubeBoundary.sphereTube_zero]

theorem sphereTube_one_footBall (negative : Bool) (w : CutGeneratorLift.NormalDisk negative) :
    CutTubeBoundary.sphereTube negative (1,w) = footBall negative true (endDisk negative w) := by
  rw [footBall_endDisk,CutTubeBoundary.sphereTube_one]

theorem sphereTube_intersection_footBall (negative b : Bool) :
    range (CutTubeBoundary.sphereTube negative) ∩ range (footBall negative b) =
      range (fun w => footBall negative b (endDisk negative w)) := by
  simp only [range_footBall,footBall_endDisk]
  exact CutTubeBoundary.sphereTube_intersection_sphereCocore negative b

end Poincare4D.CutDumbbell
