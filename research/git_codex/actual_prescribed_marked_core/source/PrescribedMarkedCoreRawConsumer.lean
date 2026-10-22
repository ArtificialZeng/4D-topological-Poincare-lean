import PrescribedMarkedCoreComposer
import WholeFiniteCutConsumers

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualPrescribedMarkedCore
open ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualRelativeGermPlumbing ActualDoublePointNormalForm
open ActualPrescribedThickeningNextSpec ActualPrescribedPlumbingNextSpec
open ActualGlobalPlumbingPasting ManifoldRelativeImmersion
open OriginalRawGenericWhitneyFilling ActualImmersionSelfPairs ActualDoublePointPlumbing
open ActualFinitePlumbingRooms ActualRelativeGermFinite ActualGlobalPlumbingCompatibility
open ActualTriangularPlumbingIsotopy

open ActualSelectedTriangularNormalization ActualSelectedPrescribedSigns
open ActualSourceNormalTransport ActualFrameFromThickening

open ActualNormalizedPrescribedCompatibleData ActualMarkedOriginalCoreAssembly
open ActualPlumbingCutPresentation ActualLocalSignedQuotient ActualRealizedPlumbingCut
open ActualPlumbingCollisionClassification DifferentialGeometry.Topology
open WholeWhitneyCollar ActualWhitneyCircle ActualCollarImmersionBridge
open ActualWholeWhitneyBoundarySection CollarFillingInsertion
open ActualWholeFiniteCutComparison ActualOriginalOuterMark
open ActualOriginalLensRoundRooms ActualOriginalLensCutBridge

variable {X:Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d:ℂ→X} {O:Set ℂ} {u:∀z:ℂ,TangentSpace JFour (d z)}


open ActualPrescribedMarkedCoreSpec
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

theorem given_compatible_marked_core_expanded_raw_consumer :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d:ℂ→X) (O:Set ℂ) (u:∀z:ℂ,TangentSpace JFour (d z))
    (Tn:PrescribedThickening d complexLens O u)
    (P:IsolatedDoublePointPacket d complexLens)
    (C:Diff) (signs:P.representatives→Bool)
    (G:CompatiblePlumbingData d complexLens P)
    (e:Lens≃ₜClosedDisk) (he:BoundaryComparison e),
    G.H=Tn.H ∘ C →
    (∀z∈frontier complexLens,∀w:ℂ,C (z,w)=(z,w)) →
    (∀i,plumbingTransition (G.jets.left i).change (G.jets.right i).change=
      KinkyPlumbing.signedSwap (signs i)) →
    markedPrescribedCoreOutput Tn P C signs G e he := givenCompatibleMarkedCoreTarget_holds

theorem given_normalized_marked_core_expanded_raw_consumer :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d:ℂ→X) (hd:ContMDiff IPlane JFour ∞ d)
    (hi:∀z∈complexLens,JFour.IsInteriorPoint (d z)) (O:Set ℂ)
    (u:∀z:ℂ,TangentSpace JFour (d z))
    (hu:ContMDiffOn IPlane JFour.tangent ∞
      (fun z=>(⟨d z,u z⟩:TangentBundle JFour X)) O)
    (Tn:PrescribedThickening d complexLens O u)
    (P:IsolatedDoublePointPacket d complexLens)
    (δ ε:ℝ) (C:Diff) (signs:P.representatives→Bool)
    (e:Lens≃ₜClosedDisk) (he:BoundaryComparison e),
    normalizedCompatibleOutput hd hi hu Tn P δ ε C signs →
    normalizedPrescribedMarkedCoreOutput hd hi hu Tn P δ ε C signs e he := givenNormalizedMarkedCoreTarget_holds

theorem prescribed_marked_core_expanded_raw_consumer :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d)
    (hi : ∀ z∈complexLens,JFour.IsInteriorPoint (d z)) (O : Set ℂ)
    (u : ∀ z:ℂ,TangentSpace JFour (d z))
    (hu : ContMDiffOn IPlane JFour.tangent ∞
      (fun z=>(⟨d z,u z⟩ : TangentBundle JFour X)) O)
    (Tn : PrescribedThickening d complexLens O u) (P : IsolatedDoublePointPacket d complexLens)
    (δ ρ:ℝ), 0<δ → 0<ρ → ρ<Tn.radius →
    (∀ i:P.representatives,sourceClosedBall i.val.val.1 δ⊆interior complexLens ∧
      sourceClosedBall i.val.val.2 δ⊆interior complexLens) →
    ∀ (J : ∀ i:P.representatives,SameHPairNormalization Tn P i δ ρ)
      (_oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
      (e:Lens≃ₜClosedDisk) (he:BoundaryComparison e),
    ∃ a b η:ℝ,0<a ∧ a≤δ ∧ 0<b ∧ b≤ρ ∧ 0<η ∧
    ∃ N : ∀ k:BranchLabel P,
      BranchGermExtension (selectedBranch Tn P J k) (branchCenter k) complexLens a b,
    ∃ Z : FiniteAssembly (fun k=>translatedFamily (N k))
      (fun k=>shift (branchCenter k) '' branchRoom a b)
      (fun k=>shift (branchCenter k) '' (N k).Q) complexLens
      (Tn.omega ×ˢ ball (0:ℂ) Tn.radius),
    ∃ s ε:ℝ,0<s ∧ s≤a ∧ s≤b ∧ s≤η ∧ 0<ε ∧ ε<s ∧
    ∃ M : ∀ k:BranchLabel P,
      SourceNormalization (selectedChange Tn P J k) (branchRoom s s) ε,
    ∃ A : FiniteAssembly (fun k=>translated (branchCenter k) (M k))
      (fun k=>shift (branchCenter k) '' branchRoom s s)
      (fun k=>shift (branchCenter k) '' (M k).Q) complexLens
      (Tn.omega ×ˢ ball (0:ℂ) Tn.radius),
    (∀ k t,t∈Icc (0:ℝ) 1 → ∀ p,p∈(M k).V →
      secondStageMap Tn Z.K A.K t (shift (branchCenter k) p)=
        branchMap P k (triangularPath (selectedChange Tn P J k) t p)) ∧
    (∀ i p,p∈branchCore ε →
      secondStageMap Tn Z.K A.K 1 (shift i.val.val.1 p)=
        H0 (P.normal_form i) (p.1,KinkyPlumbing.planeTwist (decide (normalDet (J i).left_jet.change<0)) p.2)) ∧
    (∀ i p,p∈branchCore ε →
      secondStageMap Tn Z.K A.K 1 (shift i.val.val.2 p)=
        H1 (P.normal_form i) (p.1,KinkyPlumbing.planeTwist (decide (normalDet (J i).left_jet.change<0)) p.2)) ∧
    (∀ i p,p∈branchCore ε →
      (p.1,KinkyPlumbing.planeTwist (decide (normalDet (J i).left_jet.change<0)) p.2)∈(P.normal_form i).chart.target ∧
      (KinkyPlumbing.planeTwist (decide (normalDet (J i).left_jet.change<0)) p.2,p.1)∈(P.normal_form i).chart.target) ∧
    (∀ i p,p∈branchCore ε → ∀ q,q∈branchCore ε →
      (secondStageMap Tn Z.K A.K 1 (shift i.val.val.1 p)=
        secondStageMap Tn Z.K A.K 1 (shift i.val.val.2 q) ↔
          q=KinkyPlumbing.signedSwap (decide (normalDet (J i).left_jet.change<0)) p)) ∧
    normalizedPrescribedMarkedCoreOutput hd hi hu Tn P δ ε (secondStageChange Z.K A.K 1)
      (fun i=>decide (normalDet (J i).left_jet.change<0)) e he := prescribedMarkedCoreTarget_holds

end Poincare4D.ActualPrescribedMarkedCore
