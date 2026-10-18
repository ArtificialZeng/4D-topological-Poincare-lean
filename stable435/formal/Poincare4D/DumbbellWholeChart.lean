import Poincare4D.OuterRadialCoordinates
import DifferentialGeometry.Topology.ClosedCover
import DifferentialGeometry.Topology.FixedPoint.Brouwer

/-! A whole Euclidean chart extending the same actual marked dumbbell
ball.  The outside formula uses the actual constructed exterior collar. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.DumbbellWholeChart
open Set Metric Topology unitInterval
open DifferentialGeometry.Topology
open scoped Manifold

def outerMap (negative:Bool) : C(outerRegion,S3) :=
  (DumbbellExteriorGlobalCollar.exteriorTube negative).comp outerParameters

theorem outerMap_on_sphere (negative:Bool) (x:outerRegion)
    (hx:‖(x:E3)‖=1) :
    outerMap negative x=CutDumbbell.sphereBall negative
      ⟨(x:E3),mem_closedBall_zero_iff.mpr hx.le⟩ := by
  have ht:outerTime x=0 := (outerTime_eq_zero_iff x).mpr hx
  change DumbbellExteriorGlobalCollar.exteriorTube negative (outerDirection x,outerTime x)=_
  rw [ht,DumbbellExteriorGlobalCollar.exteriorTube_zero]
  change CutDumbbell.sphereBall negative _=CutDumbbell.sphereBall negative _
  congr 1
  exact Subtype.ext (outerDirection_eq_self x hx)

theorem injective_outerMap (negative:Bool) : Function.Injective (outerMap negative) :=
  (DumbbellExteriorGlobalCollar.isClosedEmbedding_exteriorTube negative).injective.comp
    injective_outerParameters

private def pieces (b:Bool) : Set E3 := if b then outerRegion else ClosedUnitBall

private def pieceMap (negative:Bool) (b:Bool) : C(pieces b,S3) := by
  cases b
  · exact CutDumbbell.sphereBall negative
  · exact outerMap negative

private theorem piece_agreement (negative:Bool) (i j:Bool) (x:E3)
    (hi:x∈pieces i) (hj:x∈pieces j) :
    pieceMap negative i ⟨x,hi⟩=pieceMap negative j ⟨x,hj⟩ := by
  have hm (hc:x∈ClosedUnitBall) (ho:x∈outerRegion) :
      outerMap negative ⟨x,ho⟩=CutDumbbell.sphereBall negative ⟨x,hc⟩ := by
    have hn:‖x‖=1 := le_antisymm (mem_closedBall_zero_iff.mp hc) ho
    exact outerMap_on_sphere negative ⟨x,ho⟩ hn
  cases i <;> cases j
  · rfl
  · exact (hm hi hj).symm
  · exact hm hj hi
  · rfl

private theorem pieces_cover : ⋃b,pieces b=univ := by
  apply eq_univ_of_forall
  intro x
  rcases le_total ‖x‖ 1 with h|h
  · exact mem_iUnion.mpr ⟨false,mem_closedBall_zero_iff.mpr h⟩
  · exact mem_iUnion.mpr ⟨true,h⟩

private theorem pieces_closed (b:Bool) : IsClosed (pieces b) := by
  cases b
  · exact isClosed_closedBall
  · exact isClosed_outerRegion

/-- The full map is obtained by genuine closed pasting; in particular,
there is no division by the norm near the origin. -/
def wholeChart (negative:Bool) : C(E3,S3) :=
  ContinuousMap.liftClosedCover pieces (pieceMap negative) (piece_agreement negative)
    pieces_cover pieces_closed (locallyFinite_of_finite _)

/-- The complete original ball parameterization is unchanged point by point. -/
theorem wholeChart_closedBall (negative:Bool) (x:ClosedUnitBall) :
    wholeChart negative (x:E3)=CutDumbbell.sphereBall negative x :=
  ContinuousMap.liftClosedCover_coe (S:=pieces) (φ:=pieceMap negative)
    (hφ:=piece_agreement negative) (hcov:=pieces_cover)
    (hclosed:=pieces_closed) (hfinite:=locallyFinite_of_finite _) (i:=false) x

theorem wholeChart_outer (negative:Bool) (x:outerRegion) :
    wholeChart negative (x:E3)=
      DumbbellExteriorGlobalCollar.exteriorTube negative (outerDirection x,outerTime x) :=
  ContinuousMap.liftClosedCover_coe (S:=pieces) (φ:=pieceMap negative)
    (hφ:=piece_agreement negative) (hcov:=pieces_cover)
    (hclosed:=pieces_closed) (hfinite:=locallyFinite_of_finite _) (i:=true) x

theorem wholeChart_sphere (negative:Bool) (x:UnitSphere) :
    wholeChart negative (x:E3)=CutDumbbell.sphereBoundary negative x :=
  wholeChart_closedBall negative ⟨(x:E3),sphere_subset_closedBall x.property⟩

private theorem mixed_injective (negative:Bool) (d:ClosedUnitBall) (x:outerRegion)
    (h:CutDumbbell.sphereBall negative d=outerMap negative x) : (d:E3)=(x:E3) := by
  have hm:DumbbellExteriorGlobalCollar.exteriorTube negative (outerParameters x)∈
      range (CutDumbbell.sphereBall negative) := ⟨d,h⟩
  have ht:outerTime x=0 :=
    (DumbbellExteriorGlobalCollar.exteriorTube_mem_ball_iff negative (outerParameters x)).mp hm
  have hn:= (outerTime_eq_zero_iff x).mp ht
  have ho:=outerMap_on_sphere negative x hn
  exact congrArg (fun y:ClosedUnitBall=>(y:E3))
    ((CutDumbbell.isClosedEmbedding_sphereBall negative).injective (h.trans ho))

theorem injective_wholeChart (negative:Bool) : Function.Injective (wholeChart negative) := by
  intro x y h
  by_cases hx:‖x‖≤1
  · let dx:ClosedUnitBall:=⟨x,mem_closedBall_zero_iff.mpr hx⟩
    rw [wholeChart_closedBall negative dx] at h
    by_cases hy:‖y‖≤1
    · let dy:ClosedUnitBall:=⟨y,mem_closedBall_zero_iff.mpr hy⟩
      rw [wholeChart_closedBall negative dy] at h
      exact congrArg (fun z:ClosedUnitBall=>(z:E3))
        ((CutDumbbell.isClosedEmbedding_sphereBall negative).injective h)
    · let oy:outerRegion:=⟨y,(lt_of_not_ge hy).le⟩
      rw [wholeChart_outer negative oy] at h
      exact mixed_injective negative dx oy h
  · let ox:outerRegion:=⟨x,(lt_of_not_ge hx).le⟩
    rw [wholeChart_outer negative ox] at h
    by_cases hy:‖y‖≤1
    · let dy:ClosedUnitBall:=⟨y,mem_closedBall_zero_iff.mpr hy⟩
      rw [wholeChart_closedBall negative dy] at h
      exact (mixed_injective negative dy ox h.symm).symm
    · let oy:outerRegion:=⟨y,(lt_of_not_ge hy).le⟩
      rw [wholeChart_outer negative oy] at h
      exact congrArg (fun z:outerRegion=>(z:E3)) (injective_outerMap negative h)

/-- Invariance of domain is applied to every open source subset, so the
conclusion is an actual open map in the whole original S3. -/
theorem isOpenMap_wholeChart (negative:Bool) : IsOpenMap (wholeChart negative) := by
  intro U hU
  have h:=isOpen_range_of_isOpen_of_continuous_injective (𝓡 3) hU
    (fun x:U=>wholeChart negative (x:E3))
    ((wholeChart negative).continuous.comp continuous_subtype_val)
    ((injective_wholeChart negative).comp Subtype.val_injective)
  have hr:range (fun x:U=>wholeChart negative (x:E3))=wholeChart negative '' U := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  rw [hr] at h
  exact h

theorem isOpenEmbedding_wholeChart (negative:Bool) : IsOpenEmbedding (wholeChart negative) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (wholeChart negative).continuous
    (injective_wholeChart negative) (isOpenMap_wholeChart negative)

theorem image_closedBall (negative:Bool) :
    wholeChart negative '' closedBall (0:E3) 1=range (CutDumbbell.sphereBall negative) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,wholeChart_closedBall negative ⟨x,hx⟩ |>.symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x,x.property,wholeChart_closedBall negative x⟩

theorem image_sphere (negative:Bool) :
    wholeChart negative '' sphere (0:E3) 1=range (CutDumbbell.sphereBoundary negative) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,wholeChart_sphere negative ⟨x,hx⟩ |>.symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x,x.property,wholeChart_sphere negative x⟩

end Poincare4D.DumbbellWholeChart
