import RealizedCutTarget
noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCutRadiusStrictBridge
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersedNormalThickening
open ActualDoublePointPlumbing ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualPlumbingCollisionClassification
open ActualPlumbingCutPresentation DifferentialGeometry.Topology

open ActualRealizedPlumbingCut

/-! Frozen explicit targets: no successful radius or cut input. -/
def strictCutAtRadiusTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (hS : IsCompact S)
    (P : IsolatedDoublePointPacket d S) (G : CompatiblePlumbingData d S P)
    (a : ℝ) (ha : CutRadius G a) (rmax : ℝ), 0<rmax →
    ∃ r : ℝ, 0<r ∧ r<min rmax G.rho ∧ r/2<a ∧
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

def strictRealizedCutTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (hS : IsCompact S)
    (P : IsolatedDoublePointPacket d S) (G : CompatiblePlumbingData d S P)
    (rmax : ℝ), 0<rmax →
    ∃ (a r : ℝ) (ha : CutRadius G a), 0<r ∧ r<min rmax G.rho ∧ r/2<a ∧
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
end Poincare4D.ActualCutRadiusStrictBridge
