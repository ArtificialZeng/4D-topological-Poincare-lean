import OriginalCutCompactAssembly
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
variable {d : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket d S}

theorem local_domains_pairwise (G : CompatiblePlumbingData d S P) {a : ℝ} (r : ℝ) (ha : CutRadius G a) :
    Pairwise (fun i j : P.representatives=>Disjoint (localDomainSet G i a r) (localDomainSet G j a r)) := by
  have hsub : ∀ i (p : CompactParameters S r),p∈localDomainSet G i a r →
      p.val.1∈sourceClosedBall i.val.val.1 G.jets.rooms.radius ∪ sourceClosedBall i.val.val.2 G.jets.rooms.radius := by
    intro i p hp
    rcases hp with hp | hp
    · exact Or.inl (mem_original_source_room ((hp.trans ha.lt_delta.le).trans G.delta_room))
    · exact Or.inr (mem_original_source_room ((hp.trans ha.lt_delta.le).trans G.delta_room))
  intro i j hij
  rw [Set.disjoint_left]
  intro p hp hq
  exact Set.disjoint_left.mp (G.jets.rooms.source_pairwise hij) (hsub i p hp) (hsub j p hq)

theorem parameter_on_original_port (G : CompatiblePlumbingData d S P) {a r : ℝ} (ha : CutRadius G a)
    (l : Label P) (p : CompactParameters S r) (hd : dist p.val.1 (center l)=a) :
    ∃ t : Trace P a r,t.1=l ∧ portParameter G ha t=p := by
  let u : sphere (0:ℂ) a := ⟨p.val.1-center l,by simpa only [mem_sphere,dist_eq_norm,sub_zero] using hd⟩
  refine ⟨⟨l,u,⟨p.val.2,p.property.2⟩⟩,rfl,?_⟩
  apply Subtype.ext
  apply Prod.ext
  · change center l+(p.val.1-center l)=p.val.1
    abel
  · rfl

theorem outside_local_overlap_port (G : CompatiblePlumbingData d S P) {a r : ℝ} (ha : CutRadius G a)
    (i : P.representatives) (p : CompactParameters S r)
    (ho : p∈range (outsideParameter G (a:=a))) (hi : p∈localDomainSet G i a r) :
    ∃ t : Trace P a r,t.1.1=i ∧ portParameter G ha t=p := by
  have hge : ∀ l : Label P,a≤dist p.val.1 (center l) := by
    obtain ⟨o,rfl⟩ := ho
    exact o.1.property
  rcases hi with hi | hi
  · obtain ⟨t,ht,hp⟩ := parameter_on_original_port G ha (i,false) p (le_antisymm hi (hge (i,false)))
    exact ⟨t,congrArg Prod.fst ht,hp⟩
  · obtain ⟨t,ht,hp⟩ := parameter_on_original_port G ha (i,true) p (le_antisymm hi (hge (i,true)))
    exact ⟨t,congrArg Prod.fst ht,hp⟩

end Poincare4D.ActualPlumbingCutPresentation
