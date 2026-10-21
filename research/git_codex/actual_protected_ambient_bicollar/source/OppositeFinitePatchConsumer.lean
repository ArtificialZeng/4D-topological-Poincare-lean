import OppositeFrontierCollarTransport
import FinitePushHomeomorph
import ConnellyCollarExtraction

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualProtectedAmbientBicollar
open DifferentialGeometry.Topology ProperCobordism OriginalCountableMorseDecomposition
  ActualCofinalFiniteAugmentation ActualCofinalPhysicalHalfhandles ActualProtectedCollarSupports
  ActualFrontierClosedCollarData ClosedFrontierOneSidedCollar ActualOppositePhysicalFrontier
  ConnellyFiniteCoverLowering ConnellyFinitePushAssembly ConnellyCollarExtraction

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

/-- The literal frontier inclusion for this SAME already selected original F,
on the actual opposite physical closed side. This is supplied, not an extra map input. -/
def outsideBoundaryInclusion (F : CofinalFamily R) (n : ℕ) :
    C(frontier (oppositePhysicalTail F n),oppositePhysicalTail F n) :=
  frontierInclusion (oppositePhysicalTail_isClosed F n)

theorem outsideBoundaryInclusion_isClosedEmbedding (F : CofinalFamily R) (n : ℕ) :
    IsClosedEmbedding (outsideBoundaryInclusion F n) :=
  frontierInclusion_isClosedEmbedding _

/-- The explicit finite-patch consumer: actual finite pushes and extraction
construct the outside collar from the given honest finite local data. This does
not assert that a finite cover or its peaked cutoffs have already been supplied.
The unconditional producer in the next module must discharge these arguments. -/
theorem exists_opposite_collar_of_finite_patches (F : CofinalFamily R) (n : ℕ)
    (m : ℕ) (centers : Fin m → frontier (oppositePhysicalTail F n))
    (d : ∀i,ClosedCollarPatch (oppositePhysicalTail F n) (oppositePhysicalTail_isClosed F n)
      (actualBand F n) (centers i))
    (hbd : ∀i (q : (d i).carrier × I),
      (d i).collar q∈range (frontierInA (oppositePhysicalTail_isClosed F n)) ↔(q.2:ℝ)=0)
    (hbot : ∀i (q : (d i).carrier × I),
      ((d i).collar q:CappedCylinder (U:Set P))∈range (bottom (U:Set P)) ↔
        (q.1:CappedCylinder (U:Set P))∈range (bottom (U:Set P)))
    (htop : ∀i (q : (d i).carrier × I),
      ((d i).collar q:CappedCylinder (U:Set P))∈range (top (U:Set P)) ↔
        (q.1:CappedCylinder (U:Set P))∈range (top (U:Set P)))
    (l : Fin m → C(frontier (oppositePhysicalTail F n),ℝ))
    (hs : ∀i,tsupport (l i)⊆(d i).inner)
    (hl : ∀i b,l i b∈Icc (0:ℝ) 1)
    (hpeak : ∀b,∃i,l i b=1) :
    ∃c : C(frontier (oppositePhysicalTail F n)×CollarTime,oppositePhysicalTail F n),
      IsOpenEmbedding c ∧
      (∀b,c (b,zeroTime)=outsideBoundaryInclusion F n b) ∧
      (∀q,c q∈range (outsideBoundaryInclusion F n) ↔ (q.2:ℝ)=0) ∧
      (range (fun q=>(c q : CappedCylinder (U:Set P))) ⊆ actualBand F n) ∧
      (∀q,(c q:CappedCylinder (U:Set P))∈range (bottom (U:Set P)) ↔
        (q.1:CappedCylinder (U:Set P))∈range (bottom (U:Set P))) ∧
      (∀q,(c q:CappedCylinder (U:Set P))∈range (top (U:Set P)) ↔
        (q.1:CappedCylinder (U:Set P))∈range (top (U:Set P))) := by
  let e := outsideBoundaryInclusion F n
  have he : IsClosedEmbedding e := outsideBoundaryInclusion_isClosedEmbedding F n
  let K : Fin m→Set (frontier (oppositePhysicalTail F n)) := fun i=>(d i).carrier
  have hK : ∀i,IsClosed (K i) := fun i=>(d i).carrier_compact.isClosed
  let h : ∀i,C(K i×I,oppositePhysicalTail F n) := fun i=>(d i).collar
  have hz : ∀i (b : K i),h i (b,0)=e b.val := fun i b=>(d i).zero b
  have hb : ∀i (q : K i×I),h i q∈range e ↔q.2=0 := by
    intro i q
    constructor
    · intro hq
      apply Subtype.ext
      exact (hbd i q).mp hq
    · intro hq
      exact (hbd i q).mpr (congrArg Subtype.val hq)
  let V : Fin m→Set (frontier (oppositePhysicalTail F n)) := fun i=>(d i).inner
  have hV : ∀i,IsOpen (V i) := fun i=>(d i).inner_open
  have hVK : ∀i,V i⊆K i := fun i=>(d i).inner_subset
  have hopen : ∀i,IsOpen (h i '' {q : K i×I | q.1.val∈V i ∧ (q.2:ℝ)<1}) :=
    fun i=>(d i).open_image
  have hsupport : ∀i b,b∉V i→l i b=0 := fun i _ hb=>cutoff_zero_of_not_mem (hs i) hb
  let G := finitePushHomeomorph e he K hK h hz (fun i=>(d i).closedEmbedding) hb
    V hV hVK hopen l hl hsupport hpeak
  have hgraph (b : frontier (oppositePhysicalTail F n)) : G (e b)=mappingCylinderProduct e (b,1) :=
    finitePushHomeomorph_graph e he K hK h hz (fun i=>(d i).closedEmbedding) hb
      V hV hVK hopen l hl hsupport hpeak b
  let OX : Set (oppositePhysicalTail F n) := Subtype.val ⁻¹' actualBand F n
  have hO : ∀i (q : K i×I),h i q∈OX := fun i q=>(d i).controlled q
  have hfix (x : oppositePhysicalTail F n) (hx : x∉OX) : G x=mappingCylinderOriginal e x :=
    finitePushHomeomorph_fixed_outside e he K hK h hz (fun i=>(d i).closedEmbedding) hb
      V hV hVK hopen l hl hsupport hpeak OX hO x hx
  let Eb : Set (oppositePhysicalTail F n) := Subtype.val ⁻¹' range (bottom (U:Set P))
  let Et : Set (oppositePhysicalTail F n) := Subtype.val ⁻¹' range (top (U:Set P))
  have hEb : ∀i (q : K i×I),h i q∈Eb ↔ e q.1.val∈Eb := fun i q=>hbot i q
  have hEt : ∀i (q : K i×I),h i q∈Et ↔ e q.1.val∈Et := fun i q=>htop i q
  have hGb (x : oppositePhysicalTail F n) : G x∈mappingCylinderRetract e ⁻¹' Eb ↔x∈Eb :=
    finitePushHomeomorph_marked_iff e he K hK h hz (fun i=>(d i).closedEmbedding) hb
      V hV hVK hopen l hl hsupport hpeak Eb hEb x
  have hGt (x : oppositePhysicalTail F n) : G x∈mappingCylinderRetract e ⁻¹' Et ↔x∈Et :=
    finitePushHomeomorph_marked_iff e he K hK h hz (fun i=>(d i).closedEmbedding) hb
      V hV hVK hopen l hl hsupport hpeak Et hEt x
  let c := extractedCollar e G
  refine ⟨c,isOpenEmbedding_extractedCollar e G he.isEmbedding,
    extractedCollar_zero e G hgraph,extractedCollar_boundary_iff e G he.isEmbedding hgraph,
    ?_,?_,?_⟩
  · rintro w ⟨q,rfl⟩
    exact range_extractedCollar_subset e G OX hfix ⟨q,rfl⟩
  · intro q
    exact extractedCollar_marker e G Eb hGb q
  · intro q
    exact extractedCollar_marker e G Et hGt q

end Poincare4D.ActualProtectedAmbientBicollar
