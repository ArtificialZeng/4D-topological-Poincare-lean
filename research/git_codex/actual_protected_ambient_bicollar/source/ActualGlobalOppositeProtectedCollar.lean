import ActualFiniteOppositePhysicalCollarCover
import OppositeFinitePatchConsumer

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualProtectedAmbientBicollar
open DifferentialGeometry.Topology ProperCobordism OriginalCountableMorseDecomposition
  ActualCofinalFiniteAugmentation ActualCofinalPhysicalHalfhandles ActualProtectedCollarSupports
  ActualFrontierClosedCollarData ClosedFrontierOneSidedCollar ActualOppositePhysicalFrontier
  ActualFiniteOppositePhysicalCollarCover
  ConnellyFiniteCoverLowering ConnellyFinitePushAssembly ConnellyCollarExtraction

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

/-- The actual opposite collar is internally constructed from DS159's honest
finite patches and peaked cutoffs, using the SAME original F, opposite side,
original band, and BOTH literal physical markers. No collar or cover is assumed. -/
theorem exists_actual_global_protected_opposite_collar (F : CofinalFamily R) (n : ℕ) :
    ∃c : C(frontier (oppositePhysicalTail F n)×CollarTime,oppositePhysicalTail F n),
      IsOpenEmbedding c ∧
      (∀b,c (b,zeroTime)=outsideBoundaryInclusion F n b) ∧
      (∀q,c q∈range (outsideBoundaryInclusion F n) ↔ (q.2:ℝ)=0) ∧
      (range (fun q=>(c q : CappedCylinder (U:Set P))) ⊆ actualBand F n) ∧
      (∀q,(c q:CappedCylinder (U:Set P))∈range (bottom (U:Set P)) ↔
        (q.1:CappedCylinder (U:Set P))∈range (bottom (U:Set P))) ∧
      (∀q,(c q:CappedCylinder (U:Set P))∈range (top (U:Set P)) ↔
        (q.1:CappedCylinder (U:Set P))∈range (top (U:Set P))) := by
  obtain ⟨m,centers,d,_hcover,hbd,hbot,htop,l,hs,hl,hpeak⟩ :=
    exists_actual_finite_opposite_physical_collar_cover F n
  exact exists_opposite_collar_of_finite_patches F n m centers d hbd hbot htop l hs hl hpeak

end Poincare4D.ActualProtectedAmbientBicollar
