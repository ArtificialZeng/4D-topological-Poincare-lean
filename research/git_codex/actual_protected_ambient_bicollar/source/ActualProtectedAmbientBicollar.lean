import ActualGlobalOppositeProtectedCollar
import ActualPairFromOutsideCollar

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualProtectedAmbientBicollar
open ProperCobordism OriginalCountableMorseDecomposition
  ActualCofinalFiniteAugmentation ActualCofinalPhysicalHalfhandles
  ActualFrontierClosedCollarData ActualProtectedCollarSupports
  ActualOppositePhysicalFrontier CollarPairAmbientGluing

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

/-- Genuine protected ambient bicollar of the SAME actual physical frontier.
Both one-sided collars are internally constructed on the SAME original F/n;
the opposite frontier is transferred by its proved set equality, without
changing its underlying boundary point. No desired collar, finite cover,
compact-space instance, new family or product structure is an extra premise.
This theorem is not an ambient isotopy, exchange, Whitney/DET or product result. -/
theorem exists_actual_protected_ambient_bicollar (F : CofinalFamily R) (n : ℕ) :
    ∃c : C(frontier (physicalTail F (n+1)) × SignedTime, CappedCylinder (U:Set P)),
      IsOpenEmbedding c ∧
      (∀b,c (b,signedZero)=b.val) ∧
      (∀q,c q∈frontier (physicalTail F (n+1)) ↔ (q.2:ℝ)=0) ∧
      range c⊆actualBand F n ∧
      (∀q,c q∈range (bottom (U:Set P)) ↔
        (q.1:CappedCylinder (U:Set P))∈range (bottom (U:Set P))) ∧
      (∀q,c q∈range (top (U:Set P)) ↔
        (q.1:CappedCylinder (U:Set P))∈range (top (U:Set P))) := by
  obtain ⟨cC,hcC,hzC,hbC,hOC,hbotC,htopC⟩ :=
    exists_actual_global_protected_opposite_collar F n
  have hzC' (b : frontier (oppositePhysicalTail F n)) :
      (cC (b,halfZero):CappedCylinder (U:Set P))=b.val := by
    exact (congrArg Subtype.val (hzC b)).trans (frontierInclusion_coe _ b)
  have hbC' (q : frontier (oppositePhysicalTail F n) × HalfTime) :
      (cC q:CappedCylinder (U:Set P))∈frontier (oppositePhysicalTail F n) ↔
        (q.2:ℝ)=0 := by
    have h := hbC q
    change cC q ∈ range (frontierInclusion (oppositePhysicalTail_isClosed F n)) ↔
      (q.2:ℝ)=0 at h
    rw [frontierInclusion_range] at h
    exact h
  exact exists_actual_ambient_bicollar_of_outside_collar F n cC hcC hzC' hbC'
    (fun q=>hOC ⟨q,rfl⟩) hbotC htopC

end Poincare4D.ActualProtectedAmbientBicollar
