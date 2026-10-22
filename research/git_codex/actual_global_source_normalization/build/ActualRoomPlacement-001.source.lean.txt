import TranslatedFactors
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
open scoped ContDiff Manifold
namespace Poincare4D.ActualGlobalSourceNormalization
open ActualGlobalPlumbingCompatibility ActualGlobalPlumbingPasting
open ActualFinitePlumbingRooms ManifoldRelativeImmersion OriginalRawGenericWhitneyFilling
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket d S}

def placedRoom (G : CompatiblePlumbingData d S P) (k : BranchLabel P) : Set Ambient :=
  shift (branchCenter k) '' originalRoom G

theorem placedRoom_source (G : CompatiblePlumbingData d S P) (k : BranchLabel P)
    {p : Ambient} (hp : p ∈ placedRoom G k) :
    p.1 ∈ sourceClosedBall (branchCenter k) G.jets.rooms.radius := by
  rcases hp with ⟨q,hq,rfl⟩
  exact ⟨q.1,(closedBall_subset_closedBall G.delta_room) (ball_subset_closedBall hq.1),rfl⟩

theorem placedRoom_pairwise (G : CompatiblePlumbingData d S P) :
    Pairwise (fun k l : BranchLabel P => Disjoint (placedRoom G k) (placedRoom G l)) := by
  intro k l hkl
  apply Set.disjoint_left.mpr
  intro p hp hq
  exact Set.disjoint_left.mp (actual_branch_rooms_pairwise G.jets hkl)
    (placedRoom_source G k hp) (placedRoom_source G l hq)

theorem placedRoom_sub (G : CompatiblePlumbingData d S P) (k : BranchLabel P) :
    placedRoom G k ⊆ originalDomain G ∩ (interior S ×ˢ (univ : Set ℂ)) := by
  rintro p ⟨q,hq,rfl⟩
  rcases k with ⟨i,b⟩
  cases b
  · exact ⟨⟨G.left_source_room i ⟨q.1,hq.1,rfl⟩,hq.2⟩,
      ⟨(G.source_interior i).1 ⟨q.1,ball_subset_closedBall hq.1,rfl⟩,mem_univ _⟩⟩
  · exact ⟨⟨G.right_source_room i ⟨q.1,hq.1,rfl⟩,hq.2⟩,
      ⟨(G.source_interior i).2 ⟨q.1,ball_subset_closedBall hq.1,rfl⟩,mem_univ _⟩⟩
end Poincare4D.ActualGlobalSourceNormalization
