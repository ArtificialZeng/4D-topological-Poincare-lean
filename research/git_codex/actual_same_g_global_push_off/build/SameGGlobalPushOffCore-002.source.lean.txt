import SameGGlobalPushOffAlgebra
import PushOffAggregateCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGGlobalPushOff
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualDoublePointPlumbing
open ActualGlobalPlumbingCompatibility ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling
open ActualSameGPushOffCells ActualPlumbingCollisionClassification ActualSameGPushOffAggregate

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket cap S}
  (G : CompatiblePlumbingData cap S P)

def GlobalCollisionLaw (delta : ℂ) : Prop :=
  ∀ u∈S,∀ z∈S,cap z=G.H (u,delta) ↔
    ∃ i : P.representatives,
      (u=i.val.val.1+leftOffset G i delta ∧ z=leftSource G i delta) ∨
      (u=i.val.val.2+rightOffset G i delta ∧ z=rightSource G i delta)

/-- Actual compact collision room, not an assumed exclusion of off-cell hits.
The final producer below supplies this room from the old actual theorem. -/
theorem global_collision_from_room (D : SameGPushOffCellsData G)
    (O : Set ℂ) (r : ℝ) (hr : 0 < r) (hSO : S⊆O)
    (hclass : ∀ p∈O ×ˢ ball (0:ℂ) r,∀ q∈O ×ˢ ball (0:ℂ) r,
      G.H p=G.H q ↔ p=q ∨ originalPlumbingStep G p q ∨ originalPlumbingStep G q p)
    (delta : ℂ) (hd : delta∈ball (0:ℂ) D.epsilon) (hdr : delta∈ball (0:ℂ) r)
    (hne : delta≠0) : GlobalCollisionLaw G delta := by
  intro u hu z hz
  constructor
  · intro h
    have he : G.H (u,delta)=G.H (z,0) :=
      h.symm.trans (G.zero z (G.source_sub hz)).symm
    have hh := (hclass (u,delta) ⟨hSO hu,hdr⟩ (z,0) ⟨hSO hz,mem_ball_self hr⟩).mp he
    rcases hh with heq|hl|hr
    · exact False.elim (hne (congrArg Prod.snd heq))
    · obtain ⟨i,hi,hz⟩ := step_push_to_zero G u z delta hl
      exact ⟨i,Or.inl ⟨hi,hz⟩⟩
    · obtain ⟨i,hi,hz⟩ := step_zero_to_push G u z delta hr
      exact ⟨i,Or.inr ⟨hi,hz⟩⟩
  · rintro ⟨i,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩
    · exact (D.left_actual i delta hd).symm
    · exact (D.right_actual i delta hd).symm

theorem indexed_sources_mem (D : SameGPushOffCellsData G) (delta : ℂ)
    (hd : delta∈ball (0:ℂ) D.epsilon) (a : P.representatives × Bool) :
    (indexedSourcePair G delta a).1∈S ∧ (indexedSourcePair G delta a).2∈S := by
  rcases a with ⟨i,b⟩
  cases b
  · refine ⟨interior_subset (D.left_source_interior i delta hd),?_⟩
    apply interior_subset
    apply (G.source_interior i).1
    refine ⟨leftOffset G i delta,?_,rfl⟩
    exact ball_subset_closedBall (ball_subset_ball D.s_lt_delta.le (D.left_offset_small i delta hd))
  · refine ⟨interior_subset (D.right_source_interior i delta hd),?_⟩
    apply interior_subset
    apply (G.source_interior i).2
    refine ⟨rightOffset G i delta,?_,rfl⟩
    exact ball_subset_closedBall (ball_subset_ball D.s_lt_delta.le (D.right_offset_small i delta hd))

theorem indexed_physical (D : SameGPushOffCellsData G) (delta : ℂ)
    (hd : delta∈ball (0:ℂ) D.epsilon) (a : P.representatives × Bool) :
    cap (indexedSourcePair G delta a).1=physicalIndex G delta a := by
  rcases a with ⟨i,b⟩
  cases b
  · exact (D.left_actual i delta hd).symm
  · exact (D.right_actual i delta hd).symm

theorem indexed_sources_injective (D : SameGPushOffCellsData G) (delta : ℂ)
    (hd : delta∈ball (0:ℂ) D.epsilon) (hne : delta≠0) :
    Injective (indexedSourcePair G delta) := by
  intro a b he
  apply physical_index_injective_of_cells G D delta hd hne
  calc
    physicalIndex G delta a=cap (indexedSourcePair G delta a).1 := (indexed_physical G D delta hd a).symm
    _=cap (indexedSourcePair G delta b).1 := congrArg (fun p : ℂ × ℂ => cap p.1) he
    _=physicalIndex G delta b := indexed_physical G D delta hd b

theorem global_hits_eq_range (D : SameGPushOffCellsData G) (delta : ℂ)
    (hd : delta∈ball (0:ℂ) D.epsilon) (hLaw : GlobalCollisionLaw G delta) :
    globalSourceHits G delta=range (indexedSourcePair G delta) := by
  ext p
  constructor
  · rintro ⟨hz,hu,h⟩
    obtain ⟨i,hi⟩ := (hLaw p.2 hu p.1 hz).mp h
    rcases hi with ⟨hu,hz⟩|⟨hu,hz⟩
    · refine ⟨(i,false),?_⟩
      change (leftSource G i delta,i.val.val.1+leftOffset G i delta)=p
      exact Prod.ext hz.symm hu.symm
    · refine ⟨(i,true),?_⟩
      change (rightSource G i delta,i.val.val.2+rightOffset G i delta)=p
      exact Prod.ext hz.symm hu.symm
  · rintro ⟨a,rfl⟩
    refine ⟨(indexed_sources_mem G D delta hd a).1,(indexed_sources_mem G D delta hd a).2,?_⟩
    rcases a with ⟨i,b⟩
    cases b
    · exact (D.left_actual i delta hd).symm
    · exact (D.right_actual i delta hd).symm

theorem global_physical_eq_union (D : SameGPushOffCellsData G) (delta : ℂ)
    (hd : delta∈ball (0:ℂ) D.epsilon)
    (hPairs : globalSourceHits G delta=range (indexedSourcePair G delta)) :
    globalPhysicalHits G delta=physicalUnion G delta := by
  change cap '' (Prod.fst '' globalSourceHits G delta)=_
  rw [hPairs]
  have hi : cap '' (Prod.fst '' range (indexedSourcePair G delta))=
      range (fun a => cap (indexedSourcePair G delta a).1) := by
    ext x
    constructor
    · rintro ⟨z,⟨p,⟨a,rfl⟩,rfl⟩,rfl⟩
      exact ⟨a,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨(indexedSourcePair G delta a).1,⟨indexedSourcePair G delta a,⟨a,rfl⟩,rfl⟩,rfl⟩
  rw [hi]
  change range (fun a => cap (indexedSourcePair G delta a).1)=_
  have he : (fun a => cap (indexedSourcePair G delta a).1)=physicalIndex G delta :=
    funext (indexed_physical G D delta hd)
  rw [he]
  exact physical_index_range G delta

theorem global_source_finite (delta : ℂ)
    (hPairs : globalSourceHits G delta=range (indexedSourcePair G delta)) :
    (globalSourceHits G delta).Finite := by
  let : Fintype P.representatives := P.representatives_finite.fintype
  rw [hPairs]
  exact Set.finite_range _

theorem global_source_count (D : SameGPushOffCellsData G) (delta : ℂ)
    (hd : delta∈ball (0:ℂ) D.epsilon) (hne : delta≠0)
    (hPairs : globalSourceHits G delta=range (indexedSourcePair G delta)) :
    (globalSourceHits G delta).ncard=2*Nat.card P.representatives := by
  rw [hPairs,Set.ncard_range_of_injective (indexed_sources_injective G D delta hd hne),Nat.card_prod]
  have hBool : Nat.card Bool=2 := by rw [Nat.card_eq_fintype_card,Fintype.card_bool]
  rw [hBool,Nat.mul_comm]

end Poincare4D.ActualSameGGlobalPushOff
#print axioms Poincare4D.ActualSameGGlobalPushOff.global_collision_from_room
#print axioms Poincare4D.ActualSameGGlobalPushOff.global_source_count
