import OriginalCutADTarget
import OriginalCutFullConsumers

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval Classical
namespace Poincare4D.ActualPlumbingCutPresentation
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge ActualImmersionSelfPairs
open ActualFiniteTripleExclusion OriginalRawGenericWhitneyFilling
open NormalTubeParallelTransversality ActualWhitneyCircle ActualOpenEdgeWhitney
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
open SameRichCollarGenericDisk ActualGlobalPlumbingCompatibility
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}

open ActualPlumbingCollisionClassification
theorem originalADCutPresentationTarget_holds : originalADCutPresentationTarget := by
  intro X _ _ _ _ r s O T Q S a b A D rmax hrmax hD
  obtain ⟨γL,γR,E,W,hG,e,he,F,hFL,hFR,N,hNo,hNf,hNC,hagree,B,⟨G⟩⟩ :=
    ActualGlobalPlumbingPasting.originalADPlumbingTarget_holds X r s O T Q S a b A D hD
  have hc := actualOriginalCutPresentationTarget_holds X B.beta (planeCoordinates⁻¹'lens)
    (compact_coordinate_preimage isCompact_lens) B.points G rmax hrmax
  exact ⟨γL,γR,E,W,hG,e,he,F,hFL,hFR,N,hNo,hNf,hNC,hagree,B,G,hc⟩

/-- Literal original A/D-only consumer retains the SAME rich W, F, protected
beta, actual packet and G. The entire original source frontier is marked pointwise. -/
theorem expanded_original_AD_full_cut_consumer :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (D : C(ClosedDisk,X)) (rmax : ℝ) (hrmax : 0<rmax),
    (∀ z : Circle, D ⟨z.val,sphere_subset_closedBall z.property⟩=circleMap A.arcs.pair z) →
    ∃ (γL γR : ℝ → CellBoundary 3)
      (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
      (W : OpenWholeCollar O T Q S a b E),
      RichBoundaryGeometry W ∧ ∃ e : Lens ≃ₜ ClosedDisk,
      BoundaryComparison e ∧ ∃ F : C(Lens,X),
      (∀ t : unitInterval, F (lensDiam t)=A.arcs.leftExtension t) ∧
      (∀ t : unitInterval, F (lensUpper t)=A.arcs.rightExtension t) ∧
      ∃ N : Set WholeWhitneyCollar.Plane, IsOpen N ∧ frontier lens⊆N ∧ N⊆W.collar.neighborhood ∧
      (∀ z : Lens, z.val∈N → F z=W.collar.map z.val) ∧
      ∃ B : ProtectedGenericDisk W.collar F N,
      ∃ G : CompatiblePlumbingData B.beta (planeCoordinates⁻¹'lens) B.points,
      ∃ (cutA cutR : ℝ) (ha : CutRadius G cutA),0<cutR ∧ cutR<min rmax G.rho ∧
      (∀ (i : B.points.representatives) (p q : CompactParameters (planeCoordinates⁻¹'lens) cutR),stepAt G i p.val q.val →
        dist p.val.1 i.val.val.1<cutA/2 ∧ dist q.val.1 i.val.val.2<cutA/2) ∧
      IsClosedEmbedding (localPort G (r:=cutR) ha) ∧
      IsClosedEmbedding (outsidePort G (r:=cutR) ha) ∧
      Pairwise (fun l k : Label B.points=>Disjoint
        (range (fun x=>outsidePort G ha (⟨l,x⟩ : Trace B.points cutA cutR)))
        (range (fun x=>outsidePort G ha (⟨k,x⟩ : Trace B.points cutA cutR)))) ∧
      Pairwise (fun l k : Label B.points=>Disjoint
        (range (fun x=>localPort G ha (⟨l,x⟩ : Trace B.points cutA cutR)))
        (range (fun x=>localPort G ha (⟨k,x⟩ : Trace B.points cutA cutR)))) ∧
      ∃ h : ActualCutAdjunction G cutR ha ≃ₜ PrescribedPlumbingQuotient G cutR,
        (∀ p : Outside G cutA cutR,h (adjunctionLower (i:=localPort G ha) (outsidePort G ha) p)=Quotient.mk _ (outsideParameter G p)) ∧
        (∀ (i : B.points.representatives) (p : LocalDomain G i cutA cutR),
          h (adjunctionCell _ _ ⟨i,Quotient.mk _ p⟩)=Quotient.mk _ p.val) ∧
        (∀ (p : CompactParameters (planeCoordinates⁻¹'lens) cutR) (hp : p.val.1∈frontier (planeCoordinates⁻¹'lens)),
          h (adjunctionLower (i:=localPort G ha) (outsidePort G ha) (originalBoundaryOutside G ha p hp))=Quotient.mk _ p)
 := originalADCutPresentationTarget_holds

end Poincare4D.ActualPlumbingCutPresentation
