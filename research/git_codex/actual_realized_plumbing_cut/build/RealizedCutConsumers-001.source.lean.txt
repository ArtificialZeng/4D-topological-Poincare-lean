import RealizedCutCore
import RealizedCutRawTarget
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

theorem rawRealizedCutTarget_holds : rawRealizedCutTarget := by
  intro X _ _ _ _ d hd S hS _ hr hi P hcenters rmax hrmax
  obtain ⟨G⟩ := ActualGlobalPlumbingPasting.exact_old_full_raw_target_holds X d hd S hS hr hi P hcenters
  exact ⟨G,actualRealizedCutTarget_holds X d S hS P G rmax hrmax⟩

/-- Literal original input consumer. G is produced once and retained. -/
theorem expanded_original_realized_cut_consumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (hS : IsCompact S)
    [ContractibleSpace S]
    (hr : ∀ z∈S, Injective (mfderiv IPlane JFour d z))
    (hi : ∀ z∈S, JFour.IsInteriorPoint (d z)) (P : IsolatedDoublePointPacket d S)
    (hcenters : ∀ i : P.representatives, i.val.val.1∈interior S ∧ i.val.val.2∈interior S)
    (rmax : ℝ), 0<rmax →
    ∃ G : CompatiblePlumbingData d S P,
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
      Nonempty (RealizedCut G a r ha) := rawRealizedCutTarget_holds

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket d S}
  {G : CompatiblePlumbingData d S P} {a r : ℝ} {ha : CutRadius G a}

theorem realized_outside (R : RealizedCut G a r ha) (p : Outside G a r) :
    R.realization (R.cut (adjunctionLower (i:=localPort G ha) (outsidePort G ha) p)) =
      G.H (outsideParameter G p).val := by
  rw [R.outside p, R.realization_mk]

theorem realized_local_cell (R : RealizedCut G a r ha)
    (i : P.representatives) (p : LocalDomain G i a r) :
    R.realization (R.cut (adjunctionCell _ _ ⟨i,Quotient.mk _ p⟩)) = G.H p.val.val := by
  rw [R.localCell i p, R.realization_mk]
end Poincare4D.ActualRealizedPlumbingCut
