import OriginalCutDefinitions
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
/-- Exact intended full cut presentation, with only the radius membership
proofs made explicit so its SAME-point ports are well typed. -/
def actualOriginalCutPresentationTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (hS : IsCompact S)
    (P : IsolatedDoublePointPacket d S) (G : CompatiblePlumbingData d S P)
    (rmax : ℝ) (hrmax : 0<rmax),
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

end Poincare4D.ActualPlumbingCutPresentation
