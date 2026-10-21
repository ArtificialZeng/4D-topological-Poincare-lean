import OppositeFrontierCollarTransport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualProtectedAmbientBicollar
open ProperCobordism OriginalCountableMorseDecomposition
  ActualCofinalFiniteAugmentation ActualCofinalPhysicalHalfhandles
  ActualProtectedCollarSupports ActualOppositePhysicalFrontier CollarPairAmbientGluing

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

/-- A typed conditional consumer, explicitly named for its remaining outside
collar input. The actual producer must discharge these arguments before the
unconditional ambient bicollar is available. No outside collar is asserted here. -/
theorem exists_actual_ambient_bicollar_of_outside_collar (F : CofinalFamily R) (n : ℕ)
    (cC : C(frontier (oppositePhysicalTail F n) × HalfTime, oppositePhysicalTail F n))
    (hcC : IsOpenEmbedding cC)
    (hzC : ∀b,(cC (b,halfZero):CappedCylinder (U:Set P))=b.val)
    (hbC : ∀q,(cC q:CappedCylinder (U:Set P))∈frontier (oppositePhysicalTail F n) ↔
      (q.2:ℝ)=0)
    (hOC : ∀q,(cC q:CappedCylinder (U:Set P))∈actualBand F n)
    (hbotC : ∀q,(cC q:CappedCylinder (U:Set P))∈range (bottom (U:Set P)) ↔
      (q.1:CappedCylinder (U:Set P))∈range (bottom (U:Set P)))
    (htopC : ∀q,(cC q:CappedCylinder (U:Set P))∈range (top (U:Set P)) ↔
      (q.1:CappedCylinder (U:Set P))∈range (top (U:Set P))) :
    ∃c : C(frontier (physicalTail F (n+1)) × SignedTime, CappedCylinder (U:Set P)),
      IsOpenEmbedding c ∧
      (∀b,c (b,signedZero)=b.val) ∧
      (∀q,c q∈frontier (physicalTail F (n+1)) ↔ (q.2:ℝ)=0) ∧
      range c⊆actualBand F n ∧
      (∀q,c q∈range (bottom (U:Set P)) ↔
        (q.1:CappedCylinder (U:Set P))∈range (bottom (U:Set P))) ∧
      (∀q,c q∈range (top (U:Set P)) ↔
        (q.1:CappedCylinder (U:Set P))∈range (top (U:Set P))) := by
  obtain ⟨cA,hcA,hzA,hbA,hOA,hbotA,htopA,_rest⟩ :=
    exists_actual_opposite_physical_frontier F n
  let cC' := transportOutsideCollar F n cC
  let D : ClosedCollarPair (physicalTail F (n+1)) (oppositePhysicalTail F n)
      (frontier (physicalTail F (n+1))) := {
    left_closed := physicalTail_closed F (n+1)
    right_closed := oppositePhysicalTail_isClosed F n
    cover := physicalTail_union_oppositePhysicalTail F n
    intersection := physicalTail_inter_oppositePhysicalTail F n
    left := cA
    right := cC'
    left_openEmbedding := hcA
    right_openEmbedding := transportOutsideCollar_isOpenEmbedding F n cC hcC
    left_zero := hzA
    right_zero := transportOutsideCollar_zero F n cC hzC
    left_boundary := hbA
    right_boundary := transportOutsideCollar_boundary F n cC hbC }
  obtain ⟨c,hc,hz,hb,_hr,hO,hbottom,htop⟩ := exists_ambient_collar_two_markers D
    (actualBand F n) (range (bottom (U:Set P))) (range (top (U:Set P)))
    hOA (transportOutsideCollar_control F n cC _ hOC)
    hbotA (transportOutsideCollar_marker F n cC _ hbotC)
    htopA (transportOutsideCollar_marker F n cC _ htopC)
  exact ⟨c,hc,hz,hb,hO,hbottom,htop⟩

end Poincare4D.ActualProtectedAmbientBicollar
