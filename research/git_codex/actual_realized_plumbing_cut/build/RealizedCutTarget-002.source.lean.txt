import OriginalCutFullConsumers
import PlumbingCollisionQuotient
noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRealizedPlumbingCut
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersedNormalThickening
open ActualDoublePointPlumbing ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualPlumbingCollisionClassification
open ActualPlumbingCutPresentation DifferentialGeometry.Topology

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket d S}

/-- Actual embedded cut, with the literal old quotient and all original markings. -/
structure RealizedCut (G : CompatiblePlumbingData d S P) (a r : ℝ) (ha : CutRadius G a) where
  cut : ActualCutAdjunction G r ha ≃ₜ PrescribedPlumbingQuotient G r
  realization : PrescribedPlumbingQuotient G r → X
  realization_closed : IsClosedEmbedding realization
  realization_mk : ∀ p : CompactParameters S r, realization (Quotient.mk _ p) = G.H p.val
  cut_closed : IsClosedEmbedding (realization ∘ cut)
  outside : ∀ p : Outside G a r,
    cut (adjunctionLower (i:=localPort G ha) (outsidePort G ha) p) = Quotient.mk _ (outsideParameter G p)
  localCell : ∀ (i : P.representatives) (p : LocalDomain G i a r),
    cut (adjunctionCell _ _ ⟨i,Quotient.mk _ p⟩) = Quotient.mk _ p.val
  frontier : ∀ (p : CompactParameters S r) (hp : p.val.1∈frontier S),
    realization (cut (adjunctionLower (i:=localPort G ha) (outsidePort G ha)
      (originalBoundaryOutside G ha p hp))) = G.H p.val
  zero : ∀ p : CompactParameters S r, p.val.2=0 → realization (Quotient.mk _ p) = d p.val.1

def actualRealizedCutTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (hS : IsCompact S)
    (P : IsolatedDoublePointPacket d S) (G : CompatiblePlumbingData d S P)
    (rmax : ℝ), 0<rmax →
    ∃ (a r : ℝ) (ha : CutRadius G a), 0<r ∧ r<min rmax G.rho ∧
      (∀ (i : P.representatives) (p q : CompactParameters S r), stepAt G i p.val q.val →
        dist p.val.1 i.val.val.1<a/2 ∧ dist q.val.1 i.val.val.2<a/2) ∧
      IsClosedEmbedding (localPort G (r:=r) ha) ∧
      IsClosedEmbedding (outsidePort G (r:=r) ha) ∧
      Pairwise (fun l k : Label P => Disjoint
        (range (fun x => outsidePort G ha (⟨l,x⟩ : Trace P a r)))
        (range (fun x => outsidePort G ha (⟨k,x⟩ : Trace P a r)))) ∧
      Pairwise (fun l k : Label P => Disjoint
        (range (fun x => localPort G ha (⟨l,x⟩ : Trace P a r)))
        (range (fun x => localPort G ha (⟨k,x⟩ : Trace P a r)))) ∧
      Nonempty (RealizedCut G a r ha)
end Poincare4D.ActualRealizedPlumbingCut
