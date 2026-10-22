import FiniteBranchGermAdapter
import BranchGermCore
import FinitePlumbingRooms

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRelativeGermFinite
open ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualRelativeGermPlumbing ActualDoublePointNormalForm
open ActualPrescribedThickeningNextSpec ActualPrescribedPlumbingNextSpec
open ActualGlobalPlumbingPasting ManifoldRelativeImmersion
open OriginalRawGenericWhitneyFilling ActualImmersionSelfPairs ActualDoublePointPlumbing
open ActualFinitePlumbingRooms

/-- Same actual finite packet, with no new jet/frame chosen. This merely reads
both kinds of disjointness from the existing finite-room producer. -/
theorem packet_branch_rooms_disjoint
    {X:Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {d:ℂ→X} {S:Set ℂ} {P:IsolatedDoublePointPacket d S}
    (R:FinitePlumbingRooms P) :
    Pairwise (fun k l:BranchLabel P=>Disjoint
      (sourceClosedBall (branchCenter k) R.radius)
      (sourceClosedBall (branchCenter l) R.radius)) := by
  have hsub : ∀ k:BranchLabel P,sourceClosedBall (branchCenter k) R.radius⊆
      sourceClosedBall k.1.val.val.1 R.radius ∪ sourceClosedBall k.1.val.val.2 R.radius := by
    rintro ⟨i,b⟩
    cases b
    · exact fun _ h=>Or.inl h
    · exact fun _ h=>Or.inr h
  rintro ⟨i,b⟩ ⟨j,c⟩ hne
  by_cases hij:i=j
  · subst j
    cases b <;> cases c
    · exact False.elim (hne rfl)
    · exact R.source_disjoint i
    · exact (R.source_disjoint i).symm
    · exact False.elim (hne rfl)
  · exact (R.source_pairwise hij).mono (hsub (i,b)) (hsub (j,c))

/-- The original selected nonlinear germs supply all local extensions internally.
The finite composition itself is the previously proved generic consumer. -/
theorem selectedSameJGermGlobalTarget_holds : selectedSameJGermGlobalTarget := by
  intro X _ _ _ _ d hd S _hS O u Tn P δ ρ hδ hρ hρT hsrc J
  letI : Fintype P.representatives := P.representatives_finite.fintype
  obtain ⟨R⟩ := finitePlumbingRooms_of_packet hd P
  let a := min δ R.radius / 2
  have ha : 0<a := half_pos (lt_min hδ R.radius_pos)
  have haδ : a≤δ := (half_le_self (le_of_lt (lt_min hδ R.radius_pos))).trans (min_le_left _ _)
  have haR : a≤R.radius := (half_le_self (le_of_lt (lt_min hδ R.radius_pos))).trans (min_le_right _ _)
  have hdom : ∀ k:BranchLabel P,branchRoom a ρ⊆(selectedBranch Tn P J k).source := by
    rintro ⟨i,b⟩ p hp
    have hp' : p∈branchRoom δ ρ := ⟨hp.1.trans_le haδ,hp.2⟩
    cases b
    · exact (J i).left_domain hp'
    · exact (J i).right_domain hp'
  have haxis : ∀ k:BranchLabel P,∀ z∈ball (0:ℂ) a,
      selectedBranch Tn P J k (z,0)=(z,0) := by
    rintro ⟨i,b⟩ z hz
    cases b
    · exact (J i).left_axis z (hz.trans_le haδ)
    · exact (J i).right_axis z (hz.trans_le haδ)
  have hdf : ∀ k:BranchLabel P,
      fderiv ℝ (selectedBranch Tn P J k) (0,0)=ContinuousLinearMap.id ℝ (ℂ × ℂ) := by
    rintro ⟨i,b⟩
    cases b
    · exact (J i).left_center_jet
    · exact (J i).right_center_jet
  have hsrca : ∀ k:BranchLabel P,sourceClosedBall (branchCenter k) a⊆interior S := by
    rintro ⟨i,b⟩ z ⟨v,hv,rfl⟩
    have hv' : v∈closedBall (0:ℂ) δ := closedBall_subset_closedBall haδ hv
    cases b
    · exact (hsrc i).1 ⟨v,hv',rfl⟩
    · exact (hsrc i).2 ⟨v,hv',rfl⟩
  have hN : ∀ k:BranchLabel P,Nonempty
      (BranchGermExtension (selectedBranch Tn P J k) (branchCenter k) S a ρ) := by
    intro k
    exact branch_germ_extension _ _ _ ha hρ (hdom k) (haxis k) (hdf k) (hsrca k)
  let N := fun k:BranchLabel P=>Classical.choice (hN k)
  have hplace : ∀ k:BranchLabel P,shift (branchCenter k) '' branchRoom a ρ⊆
      (Tn.omega ×ˢ ball (0:ℂ) Tn.radius) ∩ (interior S ×ˢ (univ:Set ℂ)) := by
    rintro ⟨i,b⟩ p ⟨q,hq,rfl⟩
    have hq0 : (q.1,0)∈branchRoom δ ρ := ⟨hq.1.trans_le haδ,mem_ball_self hρ⟩
    cases b
    · have hh := (J i).left_room (q.1,0) ((J i).left_domain hq0)
      rw [(J i).left_axis q.1 hq0.1] at hh
      exact ⟨⟨hh.1.1,hq.2.trans hρT⟩,⟨hh.1.2,mem_univ _⟩⟩
    · have hh := (J i).right_room (q.1,0) ((J i).right_domain hq0)
      rw [(J i).right_axis q.1 hq0.1] at hh
      exact ⟨⟨hh.1.1,hq.2.trans hρT⟩,⟨hh.1.2,mem_univ _⟩⟩
  have hdisj : Pairwise (fun k l:BranchLabel P=>Disjoint
      (shift (branchCenter k) '' branchRoom a ρ) (shift (branchCenter l) '' branchRoom a ρ)) := by
    intro k l hkl
    apply Set.disjoint_left.mpr
    rintro p ⟨q,hq,rfl⟩ ⟨q',hq',he⟩
    have hp : (shift (branchCenter k) q).1∈sourceClosedBall (branchCenter k) R.radius :=
      ⟨q.1,closedBall_subset_closedBall haR (ball_subset_closedBall hq.1),rfl⟩
    have hp' : (shift (branchCenter k) q).1∈sourceClosedBall (branchCenter l) R.radius := by
      rw [←he]
      exact ⟨q'.1,closedBall_subset_closedBall haR (ball_subset_closedBall hq'.1),rfl⟩
    exact Set.disjoint_left.mp (packet_branch_rooms_disjoint R hkl) hp hp'
  obtain ⟨Z⟩ := assemble_given_branch_extensions (selectedBranch Tn P J)
    branchCenter S a ρ N (Tn.omega ×ˢ ball (0:ℂ) Tn.radius) hplace hdisj
  obtain ⟨ε,hε,hεN⟩ := finite_common_positive_radius (fun k=>(N k).epsilon) (fun k=>(N k).epsilon_pos)
  have hcoreN : ∀ k:BranchLabel P,branchCore ε⊆branchCore (N k).epsilon := by
    intro k p hp
    exact ⟨closedBall_subset_closedBall (hεN k).le hp.1,
      closedBall_subset_closedBall (hεN k).le hp.2⟩
  have hcore : ∀ k:BranchLabel P,branchCore ε⊆branchRoom a ρ := by
    intro k
    exact (hcoreN k).trans (branchCore_subset_room (N k).epsilon_delta (N k).epsilon_rho)
  have heq : ∀ k p,p∈branchCore ε → Z.K 1 (shift (branchCenter k) p)=
      shift (branchCenter k) (selectedBranch Tn P J k p) := by
    intro k p hp
    rw [(Z.room k 1 _ ⟨p,hcore k hp,rfl⟩).1,translatedFamily_shift,(N k).matching p (hcoreN k hp)]
  refine ⟨a,ρ,ε,ha,haδ,hρ,le_rfl,hε,N,Z,hεN,hdisj,?_,heq,?_,?_⟩
  · intro k t p hp
    rw [(Z.room k t _ ⟨p,hp,rfl⟩).1,translatedFamily_shift]
  · intro i p hp
    have h := heq (i,false) p hp
    change Z.K 1 (shift i.val.val.1 p)=shift i.val.val.1 ((J i).left p) at h
    rw [h]
    exact (J i).left_matches p (hdom (i,false) (hcore (i,false) hp))
  · intro i p hp
    have h := heq (i,true) p hp
    change Z.K 1 (shift i.val.val.2 p)=shift i.val.val.2 ((J i).right p) at h
    rw [h]
    exact (J i).right_matches p (hdom (i,true) (hcore (i,true) hp))

end Poincare4D.ActualRelativeGermFinite
#print axioms Poincare4D.ActualRelativeGermFinite.selectedSameJGermGlobalTarget_holds
