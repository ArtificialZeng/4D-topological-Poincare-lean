import Poincare4D.SpanHeightCover
import Poincare4D.SigmaAdjunction
import DifferentialGeometry.Topology.Attachment.Reparametrization

/-! The actual low star separates into disjoint open stars indexed by the
actual child components. The mapping-cylinder/Sigma homeomorphism is built
from the literal quotient; no component connectivity or atlas is assumed. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.SpanOpenCover.Indexed
open Set Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology MappingCylinderHomotopy DoubleCylinderHomotopyEquiv
variable {ι : Type*} {A B : ι → Type*} [∀k,TopologicalSpace (A k)] [∀k,TopologicalSpace (B k)]
variable {P : Type*} [TopologicalSpace P]
variable (i : ∀k,C(A k,B k)) (f : C((Σk,A k),P))

def familyMap : C((Σk,A k),(Σk,B k)) :=
  ⟨fun a=>⟨a.1,i a.1 a.2⟩,continuous_sigma fun k=>continuous_sigmaMk.comp (i k).continuous⟩

def cylinderSigmaHomeomorph : MappingCylinder (familyMap i)≃ₜΣk,MappingCylinder (i k) :=
  (adjunctionHomeomorphOfCellEquiv (fun a : Σk,A k=>(a,(0:I))) (familyMap i)
    (Homeomorph.sigmaProdDistrib (X:=A) (Y:=I))).trans
      (SigmaAdjunction.homeomorph (fun _k a=>(a,(0:I))) (fun k=>i k))

theorem cylinderSigma_original (k : ι) (b : B k) :
    cylinderSigmaHomeomorph i (mappingCylinderOriginal (familyMap i) ⟨k,b⟩)=
      ⟨k,mappingCylinderOriginal (i k) b⟩ := rfl

theorem cylinderSigma_product (k : ι) (a : A k) (t : I) :
    cylinderSigmaHomeomorph i (mappingCylinderProduct (familyMap i) (⟨k,a⟩,t))=
      ⟨k,mappingCylinderProduct (i k) (a,t)⟩ := rfl

theorem cylinderSigma_height (x : MappingCylinder (familyMap i)) :
    mappingCylinderHeight (i (cylinderSigmaHomeomorph i x).1) (cylinderSigmaHomeomorph i x).2=
      mappingCylinderHeight (familyMap i) x := by
  induction x using Quot.ind with
  | mk x=>
    cases x with
    | inl a=>rcases a with ⟨⟨k,a⟩,t⟩; rfl
    | inr b=>rcases b with ⟨k,b⟩; rfl

theorem cylinderSigma_symm_height (k : ι) (x : MappingCylinder (i k)) :
    mappingCylinderHeight (familyMap i) ((cylinderSigmaHomeomorph i).symm ⟨k,x⟩)=
      mappingCylinderHeight (i k) x := by
  have h:=cylinderSigma_height i ((cylinderSigmaHomeomorph i).symm ⟨k,x⟩)
  rw [Homeomorph.apply_symm_apply] at h
  exact h.symm

theorem cylinderSigma_symm_product (k : ι) (a : A k) (t : I) :
    (cylinderSigmaHomeomorph i).symm ⟨k,mappingCylinderProduct (i k) (a,t)⟩=
      mappingCylinderProduct (familyMap i) (⟨k,a⟩,t) := by
  apply (cylinderSigmaHomeomorph i).injective
  rw [Homeomorph.apply_symm_apply,cylinderSigma_product]

theorem cylinderSigma_symm_original (k : ι) (b : B k) :
    (cylinderSigmaHomeomorph i).symm ⟨k,mappingCylinderOriginal (i k) b⟩=
      mappingCylinderOriginal (familyMap i) ⟨k,b⟩ := by
  apply (cylinderSigmaHomeomorph i).injective
  rw [Homeomorph.apply_symm_apply,cylinderSigma_original]

theorem component_mem_low (k : ι) (x : Low (i k)) :
    (cylinderSigmaHomeomorph i).symm ⟨k,x.val⟩∈Low (familyMap i) := by
  change (mappingCylinderHeight (familyMap i) ((cylinderSigmaHomeomorph i).symm ⟨k,x.val⟩):ℝ)<2/3
  rw [cylinderSigma_symm_height]
  exact x.property

def componentLowMap (k : ι) (x : Low (i k)) : Low (familyMap i) :=
  ⟨(cylinderSigmaHomeomorph i).symm ⟨k,x.val⟩,component_mem_low i k x⟩

theorem isOpenEmbedding_componentLowMap (k : ι) : IsOpenEmbedding (componentLowMap i k) := by
  apply IsOpenEmbedding.of_comp (componentLowMap i k) (isOpen_low (familyMap i)).isOpenEmbedding_subtypeVal
  exact (cylinderSigmaHomeomorph i).symm.isOpenEmbedding.comp
    ((@IsOpenEmbedding.sigmaMk ι (fun k=>MappingCylinder (i k)) (fun _=>inferInstance) k).comp
      (isOpen_low (i k)).isOpenEmbedding_subtypeVal)

def starMap (k : ι) : Low (i k) → Span (familyMap i) f :=
  lowMap (familyMap i) f ∘ componentLowMap i k

theorem isOpenEmbedding_starMap (k : ι) : IsOpenEmbedding (starMap i f k) :=
  (isOpenEmbedding_lowMap (familyMap i) f).comp (isOpenEmbedding_componentLowMap i k)

def starRegion (k : ι) : Set (Span (familyMap i) f) := range (starMap i f k)

theorem isOpen_starRegion (k : ι) : IsOpen (starRegion i f k) :=
  (isOpenEmbedding_starMap i f k).isOpen_range

theorem starRegion_subset_childRegion (k : ι) :
    starRegion i f k⊆childRegion (familyMap i) f := by
  rintro _ ⟨x,rfl⟩
  exact (componentLowMap i k x).property

theorem pairwise_disjoint_starRegion : Pairwise (fun k l=>Disjoint (starRegion i f k) (starRegion i f l)) := by
  intro k l hkl
  rw [disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨y,h⟩
  have he:= (isOpenEmbedding_lowMap (familyMap i) f).injective h
  have hk:=congrArg (fun z : Low (familyMap i)=>(cylinderSigmaHomeomorph i z.val).1) he
  have hlk:l=k:=by simpa only [componentLowMap,Homeomorph.apply_symm_apply] using hk
  exact hkl hlk.symm

theorem union_starRegions : (⋃k,starRegion i f k)=childRegion (familyMap i) f := by
  apply subset_antisymm
  · exact iUnion_subset fun k=>starRegion_subset_childRegion i f k
  · intro z hz
    obtain ⟨x,rfl⟩:z∈range (lowMap (familyMap i) f):=by rw [range_lowMap]; exact hz
    rcases hx:cylinderSigmaHomeomorph i x.val with ⟨k,y⟩
    have hy:y∈Low (i k):=by
      change (mappingCylinderHeight (i k) y:ℝ)<2/3
      have hh:=cylinderSigma_height i x.val
      rw [hx] at hh
      rw [hh]
      exact x.property
    apply mem_iUnion.mpr
    refine ⟨k,⟨⟨y,hy⟩,?_⟩⟩
    apply congrArg (lowMap (familyMap i) f)
    apply Subtype.ext
    change (cylinderSigmaHomeomorph i).symm ⟨k,y⟩=x.val
    rw [←hx,Homeomorph.symm_apply_apply]

theorem stars_cover : parentRegion (familyMap i) f ∪ (⋃k,starRegion i f k)=univ := by
  rw [union_starRegions,regions_cover]

def starHomeomorph (k : ι) : Low (i k)≃ₜstarRegion i f k :=
  (isOpenEmbedding_starMap i f k).isEmbedding.toHomeomorph

def starEquiv (k : ι) : starRegion i f k≃ₕB k :=
  (starHomeomorph i f k).symm.toHomotopyEquiv.trans (lowEquiv (i k))

/-- This only transfers path connectivity through an actual homotopy
equivalence. It is not a continuously varying choice of paths. -/
theorem pathConnectedSpace_of_equiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace Y] (e : X≃ₕY) : PathConnectedSpace X where
  nonempty:=⟨e.invFun (Classical.choice (PathConnectedSpace.nonempty (X:=Y)))⟩
  joined x y:=⟨(e.left_inv.some.evalAt x).symm.trans
    (((PathConnectedSpace.somePath (e x) (e y)).map e.invFun.continuous).trans
      (e.left_inv.some.evalAt y))⟩

theorem pathConnected_starRegion (k : ι) [PathConnectedSpace (B k)] :
    PathConnectedSpace (starRegion i f k) := pathConnectedSpace_of_equiv (starEquiv i f k)

theorem pathConnected_parentRegion [PathConnectedSpace P] :
    PathConnectedSpace (parentRegion (familyMap i) f) :=
  pathConnectedSpace_of_equiv (parentEquiv (familyMap i) f)

theorem starMap_product (k : ι) (a : A k) (t : I) (ht : (t:ℝ)<2/3) :
    starMap i f k ⟨mappingCylinderProduct (i k) (a,t),ht⟩=
      cell (familyMap i) f (mappingCylinderProduct (familyMap i) (⟨k,a⟩,t)) := by
  change cell (familyMap i) f ((cylinderSigmaHomeomorph i).symm
    ⟨k,mappingCylinderProduct (i k) (a,t)⟩)=_
  rw [cylinderSigma_symm_product]

theorem starMap_original (k : ι) (b : B k) :
    starMap i f k (lowOriginal (i k) b)=
      childInclusion (familyMap i) f ⟨k,b⟩ := by
  change cell (familyMap i) f ((cylinderSigmaHomeomorph i).symm
    ⟨k,mappingCylinderOriginal (i k) b⟩)=_
  rw [cylinderSigma_symm_original]
  rfl

end Poincare4D.SpanOpenCover.Indexed
