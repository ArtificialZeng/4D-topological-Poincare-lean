import ActualFinitePhysicalCollarCover
import FinitePushHomeomorph
import ConnellyCollarExtraction

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualGlobalProtectedCollar
open DifferentialGeometry.Topology ProperCobordism OriginalCountableMorseDecomposition
  ActualCofinalFiniteAugmentation ActualCofinalPhysicalHalfhandles ActualProtectedCollarSupports
  ActualFrontierClosedCollarData ClosedFrontierOneSidedCollar ActualFinitePhysicalCollarCover
  ConnellyFiniteCoverLowering ConnellyFinitePushAssembly ConnellyCollarExtraction

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

/-- The literal frontier inclusion for this SAME already selected original F,
at the actual next physical level. This is supplied, not an extra map input. -/
def protectedBoundaryInclusion (F : CofinalFamily R) (n : ℕ) :
    C(frontier (physicalTail F (n+1)),physicalTail F (n+1)) :=
  frontierInclusion (physicalTail_closed F (n+1))

theorem protectedBoundaryInclusion_isClosedEmbedding (F : CofinalFamily R) (n : ℕ) :
    IsClosedEmbedding (protectedBoundaryInclusion F n) :=
  frontierInclusion_isClosedEmbedding _

/-- Genuine global protected one-sided collar of the actual physical frontier.
The SAME original F, its level n+1 and the original band at n are retained.
Finite charts, cutoffs, actual finite pushes and terminal extraction are all
proved suppliers. BOTH physical markers concern the SAME constructed collar. -/
theorem exists_actual_global_protected_collar (F : CofinalFamily R) (n : ℕ) :
    ∃c : C(frontier (physicalTail F (n+1))×CollarTime,physicalTail F (n+1)),
      IsOpenEmbedding c ∧
      (∀b,c (b,zeroTime)=protectedBoundaryInclusion F n b) ∧
      (∀q,c q∈range (protectedBoundaryInclusion F n) ↔ (q.2:ℝ)=0) ∧
      (range (fun q=>(c q : CappedCylinder (U:Set P))) ⊆ actualBand F n) ∧
      (∀q,(c q:CappedCylinder (U:Set P))∈range (bottom (U:Set P)) ↔
        (q.1:CappedCylinder (U:Set P))∈range (bottom (U:Set P))) ∧
      (∀q,(c q:CappedCylinder (U:Set P))∈range (top (U:Set P)) ↔
        (q.1:CappedCylinder (U:Set P))∈range (top (U:Set P))) := by
  obtain ⟨m,centers,d,_hcover,hbd,hbot,htop,l,hs,hl,hpeak⟩ :=
    exists_actual_finite_physical_collar_cover F n
  let e := protectedBoundaryInclusion F n
  have he : IsClosedEmbedding e := protectedBoundaryInclusion_isClosedEmbedding F n
  let K : Fin m→Set (frontier (physicalTail F (n+1))) := fun i=>(d i).carrier
  have hK : ∀i,IsClosed (K i) := fun i=>(d i).carrier_compact.isClosed
  let h : ∀i,C(K i×I,physicalTail F (n+1)) := fun i=>(d i).collar
  have hz : ∀i (b : K i),h i (b,0)=e b.val := fun i b=>(d i).zero b
  have hb : ∀i (q : K i×I),h i q∈range e ↔q.2=0 := by
    intro i q
    constructor
    · intro hq
      apply Subtype.ext
      exact (hbd i q).mp hq
    · intro hq
      exact (hbd i q).mpr (congrArg Subtype.val hq)
  let V : Fin m→Set (frontier (physicalTail F (n+1))) := fun i=>(d i).inner
  have hV : ∀i,IsOpen (V i) := fun i=>(d i).inner_open
  have hVK : ∀i,V i⊆K i := fun i=>(d i).inner_subset
  have hopen : ∀i,IsOpen (h i '' {q : K i×I | q.1.val∈V i ∧ (q.2:ℝ)<1}) :=
    fun i=>(d i).open_image
  have hsupport : ∀i b,b∉V i→l i b=0 := fun i _ hb=>cutoff_zero_of_not_mem (hs i) hb
  let G := finitePushHomeomorph e he K hK h hz (fun i=>(d i).closedEmbedding) hb
    V hV hVK hopen l hl hsupport hpeak
  have hgraph (b : frontier (physicalTail F (n+1))) : G (e b)=mappingCylinderProduct e (b,1) :=
    finitePushHomeomorph_graph e he K hK h hz (fun i=>(d i).closedEmbedding) hb
      V hV hVK hopen l hl hsupport hpeak b
  let OX : Set (physicalTail F (n+1)) := Subtype.val ⁻¹' actualBand F n
  have hO : ∀i (q : K i×I),h i q∈OX := fun i q=>(d i).controlled q
  have hfix (x : physicalTail F (n+1)) (hx : x∉OX) : G x=mappingCylinderOriginal e x :=
    finitePushHomeomorph_fixed_outside e he K hK h hz (fun i=>(d i).closedEmbedding) hb
      V hV hVK hopen l hl hsupport hpeak OX hO x hx
  let Eb : Set (physicalTail F (n+1)) := Subtype.val ⁻¹' range (bottom (U:Set P))
  let Et : Set (physicalTail F (n+1)) := Subtype.val ⁻¹' range (top (U:Set P))
  have hEb : ∀i (q : K i×I),h i q∈Eb ↔ e q.1.val∈Eb := fun i q=>hbot i q
  have hEt : ∀i (q : K i×I),h i q∈Et ↔ e q.1.val∈Et := fun i q=>htop i q
  have hGb (x : physicalTail F (n+1)) : G x∈mappingCylinderRetract e ⁻¹' Eb ↔x∈Eb :=
    finitePushHomeomorph_marked_iff e he K hK h hz (fun i=>(d i).closedEmbedding) hb
      V hV hVK hopen l hl hsupport hpeak Eb hEb x
  have hGt (x : physicalTail F (n+1)) : G x∈mappingCylinderRetract e ⁻¹' Et ↔x∈Et :=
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

end Poincare4D.ActualGlobalProtectedCollar
