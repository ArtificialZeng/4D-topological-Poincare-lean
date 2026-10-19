import Poincare4D.IndexedSpanStars
import Poincare4D.SpanMiddleCoordinates

/-! Each actual parent/leaf overlap is the genuine component cylinder
A_k times the open middle interval. This follows from actual quotient
representatives and height, not a supplied path-connectivity hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.SpanOpenCover.Indexed
open Set Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology MappingCylinderHomotopy DoubleCylinderHomotopyEquiv
open SpanMiddleCoordinates
variable {ι : Type*} {A B : ι → Type*} [∀k,TopologicalSpace (A k)] [∀k,TopologicalSpace (B k)]
variable {P : Type*} [TopologicalSpace P]
variable (i : ∀k,C(A k,B k)) (f : C((Σk,A k),P))

theorem height_starMap (k : ι) (x : Low (i k)) :
    height (familyMap i) f (starMap i f k x)=mappingCylinderHeight (i k) x.val :=
  cylinderSigma_symm_height i k x.val

def overlapMap (k : ι) : A k × MiddleTime → Span (familyMap i) f :=
  starMap i f k ∘ middleToLow (i k)

theorem overlapMap_product (k : ι) (a : A k) (t : MiddleTime) :
    overlapMap i f k (a,t)=cell (familyMap i) f
      (mappingCylinderProduct (familyMap i) (⟨k,a⟩,t.val)) :=
  starMap_product i f k a t.val t.property.2

theorem isOpenEmbedding_overlapMap (k : ι) : IsOpenEmbedding (overlapMap i f k) :=
  (isOpenEmbedding_starMap i f k).comp (isOpenEmbedding_middleToLow (i k))

theorem overlapMap_mem (k : ι) (p : A k × MiddleTime) :
    overlapMap i f k p∈parentRegion (familyMap i) f ∩ starRegion i f k := by
  constructor
  · change (1:ℝ)/3<(height (familyMap i) f (overlapMap i f k p):ℝ)
    rw [overlapMap_product]
    exact p.2.property.1
  · exact ⟨middleToLow (i k) p,rfl⟩

theorem range_overlapMap (k : ι) :
    range (overlapMap i f k)=parentRegion (familyMap i) f ∩ starRegion i f k := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact overlapMap_mem i f k p
  · rintro ⟨hx,⟨y,rfl⟩⟩
    have hy : (1:ℝ)/3<(mappingCylinderHeight (i k) y.val:ℝ) := by
      change (1:ℝ)/3<(height (familyMap i) f (starMap i f k y):ℝ) at hx
      simpa only [height_starMap] using hx
    obtain ⟨z,hz⟩:=Quot.exists_rep y.val
    cases z with
    | inl a=>
      change mappingCylinderProduct (i k) a=y.val at hz
      have h1 : (1:ℝ)/3<(a.2:ℝ) := by
        simpa only [←hz,mappingCylinderHeight_product] using hy
      have h2 : (a.2:ℝ)<2/3 := by
        have hh : (mappingCylinderHeight (i k) y.val:ℝ)<2/3 := y.property
        simpa only [←hz,mappingCylinderHeight_product] using hh
      refine ⟨(a.1,⟨a.2,h1,h2⟩),?_⟩
      apply congrArg (starMap i f k)
      exact Subtype.ext hz
    | inr b=>
      change mappingCylinderOriginal (i k) b=y.val at hz
      rw [←hz,mappingCylinderHeight_original] at hy
      norm_num at hy

def overlapToRegion (k : ι) (p : A k × MiddleTime) :
    ↥(parentRegion (familyMap i) f ∩ starRegion i f k) :=
  ⟨overlapMap i f k p,overlapMap_mem i f k p⟩

theorem isOpenEmbedding_overlapToRegion (k : ι) : IsOpenEmbedding (overlapToRegion i f k) := by
  apply IsOpenEmbedding.of_comp (overlapToRegion i f k)
    ((isOpen_parentRegion (familyMap i) f).inter (isOpen_starRegion i f k)).isOpenEmbedding_subtypeVal
  exact isOpenEmbedding_overlapMap i f k

theorem surjective_overlapToRegion (k : ι) : Surjective (overlapToRegion i f k) := by
  intro x
  obtain ⟨p,hp⟩:x.val∈range (overlapMap i f k):=by rw [range_overlapMap]; exact x.property
  exact ⟨p,Subtype.ext hp⟩

def overlapHomeomorph (k : ι) :
    (A k × MiddleTime)≃ₜ↥(parentRegion (familyMap i) f ∩ starRegion i f k) :=
  (Equiv.ofBijective (overlapToRegion i f k)
    ⟨(isOpenEmbedding_overlapToRegion i f k).injective,surjective_overlapToRegion i f k⟩).toHomeomorphOfContinuousOpen
      (isOpenEmbedding_overlapToRegion i f k).continuous (isOpenEmbedding_overlapToRegion i f k).isOpenMap

theorem overlapHomeomorph_apply (k : ι) (p : A k × MiddleTime) :
    (overlapHomeomorph i f k p).val=cell (familyMap i) f
      (mappingCylinderProduct (familyMap i) (⟨k,p.1⟩,p.2.val)) :=
  overlapMap_product i f k p.1 p.2

theorem pathConnected_overlap (k : ι) [PathConnectedSpace (A k)] :
    PathConnectedSpace ↥(parentRegion (familyMap i) f ∩ starRegion i f k) :=
  (overlapHomeomorph i f k).pathConnectedSpace

end Poincare4D.SpanOpenCover.Indexed
