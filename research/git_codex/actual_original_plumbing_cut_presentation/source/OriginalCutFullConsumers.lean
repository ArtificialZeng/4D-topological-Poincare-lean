import OriginalCutFullRawTarget
import OriginalCutHomeomorphism
import GlobalPlumbingConsumers

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualPlumbingCutPresentation
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling

open ActualGlobalPlumbingCompatibility
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

open ActualPlumbingCollisionClassification DifferentialGeometry.Topology
/-- The unchanged full original target, including every actual port field. -/
theorem exact_full_original_cut_consumer : actualOriginalCutPresentationTarget :=
  actualOriginalCutPresentationTarget_holds

theorem rawActualOriginalCutPresentationTarget_holds : rawActualOriginalCutPresentationTarget := by
  intro X _ _ _ _ d hd S hS _ hr hi P hcenters rmax hrmax
  obtain ⟨G⟩ := ActualGlobalPlumbingPasting.exact_old_full_raw_target_holds X d hd S hS hr hi P hcenters
  exact ⟨G,actualOriginalCutPresentationTarget_holds X d S hS P G rmax hrmax⟩

/-- Literal ORIGINAL d/S/P producer, with G chosen once and the full actual
homeomorphism, BOTH generator laws and ENTIRE frontier marking as OUTPUT. -/
theorem expanded_original_full_cut_consumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (hS : IsCompact S)
    [ContractibleSpace S]
    (hr : ∀ z∈S, Injective (mfderiv IPlane JFour d z))
    (hi : ∀ z∈S, JFour.IsInteriorPoint (d z)) (P : IsolatedDoublePointPacket d S)
    (hcenters : ∀ i : P.representatives,i.val.val.1∈interior S ∧ i.val.val.2∈interior S)
    (rmax : ℝ) (hrmax : 0<rmax),
    ∃ G : CompatiblePlumbingData d S P,
    ∃ (a r : ℝ) (ha : CutRadius G a),0<r ∧ r<min rmax G.rho ∧
      (∀ (i : P.representatives) (p q : CompactParameters S r),stepAt G i p.val q.val →
        dist p.val.1 i.val.val.1<a/2 ∧ dist q.val.1 i.val.val.2<a/2) ∧
      IsClosedEmbedding (localPort G (r:=r) ha) ∧
      IsClosedEmbedding (outsidePort G (r:=r) ha) ∧
      Pairwise (fun l k : Label P=>Disjoint
        (range (fun x=>outsidePort G ha (⟨l,x⟩ : Trace P a r)))
        (range (fun x=>outsidePort G ha (⟨k,x⟩ : Trace P a r)))) ∧
      Pairwise (fun l k : Label P=>Disjoint
        (range (fun x=>localPort G ha (⟨l,x⟩ : Trace P a r)))
        (range (fun x=>localPort G ha (⟨k,x⟩ : Trace P a r)))) ∧
      ∃ h : ActualCutAdjunction G r ha ≃ₜ PrescribedPlumbingQuotient G r,
        (∀ p : Outside G a r,h (adjunctionLower (i:=localPort G ha) (outsidePort G ha) p)=Quotient.mk _ (outsideParameter G p)) ∧
        (∀ (i : P.representatives) (p : LocalDomain G i a r),
          h (adjunctionCell _ _ ⟨i,Quotient.mk _ p⟩)=Quotient.mk _ p.val) ∧
        (∀ (p : CompactParameters S r) (hp : p.val.1∈frontier S),
          h (adjunctionLower (i:=localPort G ha) (outsidePort G ha) (originalBoundaryOutside G ha p hp))=Quotient.mk _ p)
 := rawActualOriginalCutPresentationTarget_holds

end Poincare4D.ActualPlumbingCutPresentation
