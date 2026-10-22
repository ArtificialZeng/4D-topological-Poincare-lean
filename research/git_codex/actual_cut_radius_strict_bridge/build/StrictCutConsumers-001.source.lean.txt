import StrictCutCore
import StrictCutRawTarget
noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCutRadiusStrictBridge
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersedNormalThickening
open ActualDoublePointPlumbing ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualPlumbingCollisionClassification
open ActualPlumbingCutPresentation DifferentialGeometry.Topology ActualRealizedPlumbingCut

theorem rawStrictRealizedCutTarget_holds : rawStrictRealizedCutTarget := by
  intro X _ _ _ _ d hd S hS _ hr hi P hcenters rmax hrmax
  obtain ⟨G⟩ := ActualGlobalPlumbingPasting.exact_old_full_raw_target_holds X d hd S hS hr hi P hcenters
  exact ⟨G,strictRealizedCutTarget_holds X d S hS P G rmax hrmax⟩

/-- Literal original input consumer. G is produced once and retained. -/
theorem expanded_original_strict_cut_consumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (hS : IsCompact S)
    [ContractibleSpace S]
    (hr : ∀ z∈S, Injective (mfderiv IPlane JFour d z))
    (hi : ∀ z∈S, JFour.IsInteriorPoint (d z)) (P : IsolatedDoublePointPacket d S)
    (hcenters : ∀ i : P.representatives, i.val.val.1∈interior S ∧ i.val.val.2∈interior S)
    (rmax : ℝ), 0<rmax →
    ∃ G : CompatiblePlumbingData d S P,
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
      Nonempty (RealizedCut G a r ha) := rawStrictRealizedCutTarget_holds

/-- Exact prescribed-radius and same-G target consumers. -/
theorem exact_prescribed_radius_consumer : strictCutAtRadiusTarget := strictCutAtRadiusTarget_holds
theorem exact_same_G_strict_consumer : strictRealizedCutTarget := strictRealizedCutTarget_holds

/-- Empty double-point packets still have a genuine strict radius and same-H realization. -/
theorem empty_representatives_still_strict
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (hS : IsCompact S)
    (P : IsolatedDoublePointPacket d S) [IsEmpty P.representatives]
    (G : CompatiblePlumbingData d S P) (rmax : ℝ) (hrmax : 0<rmax) :
    ∃ (a r : ℝ) (ha : CutRadius G a), 0<r ∧ r/2<a ∧ Nonempty (RealizedCut G a r ha) := by
  obtain ⟨a,r,ha,hr,_,hhalf,_,_,_,_,_,hR⟩ :=
    strictRealizedCutTarget_holds X d S hS P G rmax hrmax
  exact ⟨a,r,ha,hr,hhalf,hR⟩
end Poincare4D.ActualCutRadiusStrictBridge
