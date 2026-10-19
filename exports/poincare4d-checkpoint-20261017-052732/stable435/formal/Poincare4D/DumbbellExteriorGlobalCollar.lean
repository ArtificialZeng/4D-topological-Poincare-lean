import Poincare4D.CollarBoundaryTransport
import Poincare4D.DumbbellExteriorLocalCollar

/-! A genuine global exterior collar of the same actual marked dumbbell.
Every local input is provided by the already proved ambient half-space
charts.  The original S2 marking is retained point by point. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.DumbbellExteriorGlobalCollar
open Set Metric Topology unitInterval
open DumbbellExteriorLocalCollar
abbrev BoundaryParameters := sphere (0:CocoreBall.E3) 1

def boundaryMap (negative:Bool) : C(Boundary negative,Exterior negative) :=
  ⟨boundaryInclusion negative,continuous_boundaryInclusion negative⟩

/-- This application constructs the whole exterior collar; no global
collar data, embedding or openness is supplied as an additional input. -/
theorem exists_boundary_collar (negative:Bool) :
    ∃c:C(Boundary negative×I,Exterior negative),IsClosedEmbedding c ∧
      (∀b:Boundary negative,c (b,0)=boundaryInclusion negative b) ∧
      (∀p:Boundary negative×I,c p∈range (boundaryInclusion negative)↔p.2=0) ∧
      IsOpen (c '' {p:Boundary negative×I | (p.2:ℝ)<1}) := by
  apply CollarBoundaryTransport.exists_global_collar (boundaryMap negative)
    (isClosedEmbedding_boundaryInclusion negative)
  intro b
  obtain ⟨U,hU,hb,h,hh,hzero,hboundary,hopen⟩:=exists_exterior_local_collar negative b
  refine ⟨U,hU,hb,h,hh,hzero,?_,hopen⟩
  intro p
  change h p∈range (boundaryInclusion negative)↔p.2=0
  rw [mem_range_boundaryInclusion_iff]
  exact hboundary p

/-- A particular collar selected from the proved geometric construction. -/
def collar (negative:Bool) : C(Boundary negative×I,Exterior negative) :=
  (exists_boundary_collar negative).choose

theorem isClosedEmbedding_collar (negative:Bool) : IsClosedEmbedding (collar negative) :=
  (exists_boundary_collar negative).choose_spec.1

theorem collar_zero (negative:Bool) (b:Boundary negative) :
    collar negative (b,0)=boundaryInclusion negative b :=
  (exists_boundary_collar negative).choose_spec.2.1 b

theorem collar_mem_boundary_iff (negative:Bool) (p:Boundary negative×I) :
    collar negative p∈range (boundaryInclusion negative)↔p.2=0 :=
  (exists_boundary_collar negative).choose_spec.2.2.1 p

theorem isOpen_collar_initial (negative:Bool) :
    IsOpen (collar negative '' {p:Boundary negative×I | (p.2:ℝ)<1}) :=
  (exists_boundary_collar negative).choose_spec.2.2.2

/-- The original S2 parameterization of this exact literal frontier. -/
def boundaryCoordinates (negative:Bool) : BoundaryParameters ≃ₜ Boundary negative :=
  CutDumbbell.boundaryHomeomorph negative

@[simp] theorem boundaryCoordinates_value (negative:Bool) (b:BoundaryParameters) :
    (boundaryCoordinates negative b:S3)=CutDumbbell.sphereBoundary negative b := rfl

/-- The same exterior collar in the original ball's S2 coordinates. -/
def exteriorTubeInExterior (negative:Bool) : C(BoundaryParameters×I,Exterior negative) :=
  (collar negative).comp
    ⟨(boundaryCoordinates negative).prodCongr (Homeomorph.refl I),
      ((boundaryCoordinates negative).prodCongr (Homeomorph.refl I)).continuous⟩

def exteriorTube (negative:Bool) : C(BoundaryParameters×I,S3) :=
  ⟨fun p=>(exteriorTubeInExterior negative p).val,
    continuous_subtype_val.comp (exteriorTubeInExterior negative).continuous⟩

theorem isClosedEmbedding_exteriorTubeInExterior (negative:Bool) :
    IsClosedEmbedding (exteriorTubeInExterior negative) :=
  (isClosedEmbedding_collar negative).comp
    (((boundaryCoordinates negative).prodCongr (Homeomorph.refl I)).isClosedEmbedding)

theorem isClosedEmbedding_exteriorTube (negative:Bool) :
    IsClosedEmbedding (exteriorTube negative) :=
  isOpen_interior.isClosed_compl.isClosedEmbedding_subtypeVal.comp
    (isClosedEmbedding_exteriorTubeInExterior negative)

theorem exteriorTube_zero (negative:Bool) (b:BoundaryParameters) :
    exteriorTube negative (b,0)=CutDumbbell.sphereBoundary negative b := by
  change (collar negative (boundaryCoordinates negative b,0):S3)=_
  rw [collar_zero]
  rfl

theorem exteriorTube_mem_marked_iff (negative:Bool) (p:BoundaryParameters×I) :
    exteriorTube negative p∈range (CutDumbbell.sphereBoundary negative)↔p.2=0 := by
  change (exteriorTubeInExterior negative p:S3)∈range (CutDumbbell.sphereBoundary negative)↔p.2=0
  rw [←mem_range_boundaryInclusion_iff negative (exteriorTubeInExterior negative p)]
  exact collar_mem_boundary_iff negative (boundaryCoordinates negative p.1,p.2)

theorem exteriorTube_mem_frontier_iff (negative:Bool) (p:BoundaryParameters×I) :
    exteriorTube negative p∈frontier (ballImage negative)↔p.2=0 := by
  change exteriorTube negative p∈Boundary negative↔p.2=0
  rw [boundary_eq_marked negative]
  exact exteriorTube_mem_marked_iff negative p

theorem exteriorTube_not_mem_interior (negative:Bool) (p:BoundaryParameters×I) :
    exteriorTube negative p∉interior (ballImage negative) :=
  (exteriorTubeInExterior negative p).property

/-- Every positive exterior time lies strictly outside the entire
original closed ball, not merely outside its interior. -/
theorem exteriorTube_mem_ball_iff (negative:Bool) (p:BoundaryParameters×I) :
    exteriorTube negative p∈range (CutDumbbell.sphereBall negative)↔p.2=0 := by
  have hclosed:IsClosed (ballImage negative):=(CutDumbbell.isClosedEmbedding_sphereBall negative).isClosed_range
  have hfront:exteriorTube negative p∈frontier (ballImage negative)↔
      exteriorTube negative p∈ballImage negative := by
    rw [hclosed.frontier_eq]
    simp only [mem_sdiff,exteriorTube_not_mem_interior,not_false_eq_true,and_true]
  exact hfront.symm.trans (exteriorTube_mem_frontier_iff negative p)

theorem exteriorTube_positive_outside (negative:Bool) (p:BoundaryParameters×I)
    (ht:0<(p.2:ℝ)) : exteriorTube negative p∉range (CutDumbbell.sphereBall negative) := by
  rw [exteriorTube_mem_ball_iff]
  intro he
  have hh:=congrArg Subtype.val he
  exact (ne_of_gt ht) hh

/-- Openness is in the whole actual compact exterior subspace, not
only in the image of the collar. -/
theorem isOpen_exteriorTube_initial (negative:Bool) :
    IsOpen (exteriorTubeInExterior negative '' {p:BoundaryParameters×I | (p.2:ℝ)<1}) := by
  change IsOpen (((collar negative).comp
    ⟨(boundaryCoordinates negative).prodCongr (Homeomorph.refl I),
      ((boundaryCoordinates negative).prodCongr (Homeomorph.refl I)).continuous⟩)
        '' {p:BoundaryParameters×I | (p.2:ℝ)<1})
  rw [CollarBoundaryTransport.image_initial_baseHomeomorph]
  exact isOpen_collar_initial negative

end Poincare4D.DumbbellExteriorGlobalCollar
