import FrameThickeningAssemblyTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFrameFromThickening
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualGlobalPlumbingCompatibility ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing ActualFinitePlumbingRooms
open OriginalRawGenericWhitneyFilling

/-- The SAME sign in both changes gives the actual signed swap. -/
theorem canonical_transition (σ : Bool) :
    plumbingTransition (canonicalChange σ) (canonicalChange σ) = KinkyPlumbing.signedSwap σ := by
  apply ContinuousLinearEquiv.ext
  funext p
  apply (canonicalChange σ).Lambda.injective
  change (canonicalChange σ).Lambda
      ((canonicalChange σ).Lambda.symm (((canonicalChange σ).Lambda p).swap)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change (KinkyPlumbing.planeTwist σ p.2,p.1) =
    (KinkyPlumbing.planeTwist σ p.2,KinkyPlumbing.planeTwist σ (KinkyPlumbing.planeTwist σ p.1))
  rw [KinkyPlumbing.planeTwist_involutive]

/-- G reconstructs both maps and all branch jets from F, preserving the original rooms. -/
theorem actualNormalizedPacketFromEndpointsTarget_holds : actualNormalizedPacketFromEndpointsTarget := by
  intro X _ _ _ _ d hd S P G ε hε σ F hFd hF0 hFr hleft hright
  let Ω := G.Omega ∩ G.jets.free.Omega
  let δ := min G.delta (ε/2)
  let ρ := min G.rho (ε/2)
  have hΩ : IsOpen Ω := G.open_Omega.inter G.jets.free.open_Omega
  have hSΩ : S ⊆ Ω := fun z hz => ⟨G.source_sub hz,G.jets.free.source_sub hz⟩
  have hδ : 0 < δ := lt_min G.delta_pos (half_pos hε)
  have hρ : 0 < ρ := lt_min G.rho_pos (half_pos hε)
  have hδold : δ ≤ G.delta := min_le_left _ _
  have hρold : ρ ≤ G.rho := min_le_left _ _
  have hδε : δ ≤ ε := (min_le_right _ _).trans (half_le_self hε.le)
  have hρε : ρ ≤ ε := (min_le_right _ _).trans (half_le_self hε.le)
  have hdom : Ω ×ˢ ball (0 : ℂ) ρ ⊆ G.Omega ×ˢ ball (0 : ℂ) G.rho :=
    fun p hp => ⟨hp.1.1,lt_of_lt_of_le hp.2 hρold⟩
  obtain ⟨E,hEF,hEΩ,hEρ,hcolumns⟩ := actualFrameFromThickeningTarget_holds
    X d hd S Ω hΩ hSΩ ρ hρ F (hFd.mono hdom)
    (fun z hz => hF0 z hz.1) (fun p hp => hFr p (hdom hp))
    (fun z hz => G.jets.free.source_rank z hz.2)
    (fun z hz => G.jets.free.source_interior z hz.2)
  have hsource (i : P.representatives) :
      sourceClosedBall i.val.val.1 δ ⊆ interior S ∧ sourceClosedBall i.val.val.2 δ ⊆ interior S := by
    constructor
    · rintro z ⟨u,hu,rfl⟩
      exact (G.source_interior i).1 ⟨u,closedBall_subset_closedBall hδold hu,rfl⟩
    · rintro z ⟨u,hu,rfl⟩
      exact (G.source_interior i).2 ⟨u,closedBall_subset_closedBall hδold hu,rfl⟩
  have hLroom (i : P.representatives) :
      (fun u : ℂ => i.val.val.1+u) '' ball 0 δ ⊆ Ω := by
    rintro z ⟨u,hu,rfl⟩
    exact hSΩ (interior_subset ((hsource i).1 ⟨u,ball_subset_closedBall hu,rfl⟩))
  have hRroom (i : P.representatives) :
      (fun u : ℂ => i.val.val.2+u) '' ball 0 δ ⊆ Ω := by
    rintro z ⟨u,hu,rfl⟩
    exact hSΩ (interior_subset ((hsource i).2 ⟨u,ball_subset_closedBall hu,rfl⟩))
  have hsmall (u w : ℂ) (hu : u ∈ ball (0 : ℂ) δ) (hw : w ∈ ball (0 : ℂ) ρ) :
      (u,w) ∈ closedPolydisk ε := ⟨hu.le.trans hδε,hw.le.trans hρε⟩
  have hL (i : P.representatives) :
      ∃ B : BranchJet E.H d i.val.val.1 (H0 (P.normal_form i)),
        B.change = canonicalChange (σ i) ∧ B.source_radius = δ ∧ B.normal_radius = ρ := by
    apply actualPrescribedBranchJetTarget_holds X d S E i.val.val.1 δ ρ hδ hρ
      (by rw [hEρ]) (by rw [hEΩ]; exact hLroom i) _ (canonicalChange (σ i))
    intro u hu w hw
    rw [hEF]
    exact hleft i (u,w) (hsmall u w hu hw)
  have hR (i : P.representatives) :
      ∃ B : BranchJet E.H d i.val.val.2 (H1 (P.normal_form i)),
        B.change = canonicalChange (σ i) ∧ B.source_radius = δ ∧ B.normal_radius = ρ := by
    apply actualPrescribedBranchJetTarget_holds X d S E i.val.val.2 δ ρ hδ hρ
      (by rw [hEρ]) (by rw [hEΩ]; exact hRroom i) _ (canonicalChange (σ i))
    intro u hu w hw
    rw [hEF]
    exact hright i (u,w) (hsmall u w hu hw)
  let J : PlumbingJetData d S P := {
    free := E
    rooms := G.jets.rooms
    left := fun i => (hL i).choose
    right := fun i => (hR i).choose }
  have hLC (i : P.representatives) : (J.left i).change = canonicalChange (σ i) :=
    (hL i).choose_spec.1
  have hRC (i : P.representatives) : (J.right i).change = canonicalChange (σ i) :=
    (hR i).choose_spec.1
  let G' : CompatiblePlumbingData d S P := {
    jets := J
    Omega := Ω
    open_Omega := hΩ
    source_sub := hSΩ
    rho := ρ
    rho_pos := hρ
    delta := δ
    delta_pos := hδ
    delta_room := hδold.trans G.delta_room
    source_interior := hsource
    H := F
    smooth := hFd.mono hdom
    zero := fun z hz => hF0 z hz.1
    rank := fun p hp => hFr p (hdom hp)
    left_source_room := hLroom
    right_source_room := hRroom
    left_matches := by
      intro i u hu w hw
      rw [hLC]
      exact hleft i (u,w) (hsmall u w hu hw)
    right_matches := by
      intro i u hu w hw
      rw [hRC]
      exact hright i (u,w) (hsmall u w hu hw)
    actual_transition := actual_local_transition J }
  refine ⟨G',rfl,hEF,rfl,hEΩ,rfl,hEρ,rfl,rfl,hLC,hRC,?_⟩
  intro i
  rw [hLC,hRC]
  exact canonical_transition (σ i)

end Poincare4D.ActualFrameFromThickening
