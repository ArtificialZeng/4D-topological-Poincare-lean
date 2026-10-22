import NormalizedCompatibleTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNormalizedPrescribedCompatibleData
open ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualRelativeGermPlumbing ActualDoublePointNormalForm
open ActualPrescribedThickeningNextSpec ActualPrescribedPlumbingNextSpec
open ActualGlobalPlumbingPasting ManifoldRelativeImmersion
open OriginalRawGenericWhitneyFilling ActualImmersionSelfPairs ActualDoublePointPlumbing
open ActualFinitePlumbingRooms ActualRelativeGermFinite ActualGlobalPlumbingCompatibility
open ActualTriangularPlumbingIsotopy

open ActualSelectedTriangularNormalization ActualSelectedPrescribedSigns
open ActualSourceNormalTransport ActualFrameFromThickening

variable {X:Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d:ℂ→X} {S O:Set ℂ} {u:∀z:ℂ,TangentSpace JFour (d z)}

/-- Direct canonical compatible data from the actual free map and the actual
local endpoint formulas. No old CompatiblePlumbingData is supplied or used. -/
theorem compatible_from_actual_free
    (hd:ContMDiff IPlane JFour ∞ d) (P:IsolatedDoublePointPacket d S)
    (E:FreeImmersion d S) (δ ε:ℝ) (hδ:0<δ) (hε:0<ε)
    (hsource:∀i:P.representatives,sourceClosedBall i.val.val.1 δ⊆interior S ∧
      sourceClosedBall i.val.val.2 δ⊆interior S)
    (σ:P.representatives→Bool)
    (hleft:∀i:P.representatives,∀p∈branchCore ε,
      E.H (i.val.val.1+p.1,p.2)=H0 (P.normal_form i) ((canonicalChange (σ i)).Lambda p))
    (hright:∀i:P.representatives,∀p∈branchCore ε,
      E.H (i.val.val.2+p.1,p.2)=H1 (P.normal_form i) ((canonicalChange (σ i)).Lambda p)) :
    ∃G:CompatiblePlumbingData d S P,
      G.jets.free=E ∧ G.H=E.H ∧ G.Omega=E.Omega ∧
      G.rho≤E.rho ∧ G.rho<ε ∧ G.delta≤δ ∧ G.delta<ε ∧
      (∀i,(G.jets.left i).change=canonicalChange (σ i) ∧
        (G.jets.right i).change=canonicalChange (σ i) ∧
        (G.jets.left i).source_radius=G.delta ∧ (G.jets.right i).source_radius=G.delta ∧
        (G.jets.left i).normal_radius=G.rho ∧ (G.jets.right i).normal_radius=G.rho) ∧
      ∀i,plumbingTransition (G.jets.left i).change (G.jets.right i).change=
        KinkyPlumbing.signedSwap (σ i) := by
  let R:FinitePlumbingRooms P:=Classical.choice (finitePlumbingRooms_of_packet hd P)
  let Δ:=min δ (min R.radius (ε/2))
  let r:=min E.rho (ε/2)
  have hΔ:0<Δ:=lt_min hδ (lt_min R.radius_pos (half_pos hε))
  have hr:0<r:=lt_min E.rho_pos (half_pos hε)
  have hΔδ:Δ≤δ:=min_le_left _ _
  have hΔR:Δ≤R.radius:=(min_le_right _ _).trans (min_le_left _ _)
  have hΔε:Δ<ε:=((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hε)
  have hrE:r≤E.rho:=min_le_left _ _
  have hrε:r<ε:=(min_le_right _ _).trans_lt (half_lt_self hε)
  have hdom:E.Omega ×ˢ ball (0:ℂ) r⊆E.Omega ×ˢ ball (0:ℂ) E.rho:=
    Set.prod_mono Subset.rfl (ball_subset_ball hrE)
  have hsrc (i:P.representatives):sourceClosedBall i.val.val.1 Δ⊆interior S ∧
      sourceClosedBall i.val.val.2 Δ⊆interior S:=by
    constructor
    · rintro z ⟨u,hu,rfl⟩
      exact (hsource i).1 ⟨u,closedBall_subset_closedBall hΔδ hu,rfl⟩
    · rintro z ⟨u,hu,rfl⟩
      exact (hsource i).2 ⟨u,closedBall_subset_closedBall hΔδ hu,rfl⟩
  have hLroom (i:P.representatives):(fun u:ℂ=>i.val.val.1+u) '' ball 0 Δ⊆E.Omega:=by
    rintro z ⟨u,hu,rfl⟩
    exact E.source_sub (interior_subset ((hsrc i).1 ⟨u,ball_subset_closedBall hu,rfl⟩))
  have hRroom (i:P.representatives):(fun u:ℂ=>i.val.val.2+u) '' ball 0 Δ⊆E.Omega:=by
    rintro z ⟨u,hu,rfl⟩
    exact E.source_sub (interior_subset ((hsrc i).2 ⟨u,ball_subset_closedBall hu,rfl⟩))
  have hsmall (a w:ℂ) (ha:a∈ball (0:ℂ) Δ) (hw:w∈ball (0:ℂ) r):
      (a,w)∈branchCore ε:=⟨ha.le.trans hΔε.le,hw.le.trans hrε.le⟩
  have hL (i:P.representatives):∃B:BranchJet E.H d i.val.val.1 (H0 (P.normal_form i)),
      B.change=canonicalChange (σ i) ∧ B.source_radius=Δ ∧ B.normal_radius=r:=by
    apply actualPrescribedBranchJetTarget_holds X d S E i.val.val.1 Δ r hΔ hr hrE
      (hLroom i) _ (canonicalChange (σ i))
    intro a ha w hw
    exact hleft i (a,w) (hsmall a w ha hw)
  have hR (i:P.representatives):∃B:BranchJet E.H d i.val.val.2 (H1 (P.normal_form i)),
      B.change=canonicalChange (σ i) ∧ B.source_radius=Δ ∧ B.normal_radius=r:=by
    apply actualPrescribedBranchJetTarget_holds X d S E i.val.val.2 Δ r hΔ hr hrE
      (hRroom i) _ (canonicalChange (σ i))
    intro a ha w hw
    exact hright i (a,w) (hsmall a w ha hw)
  let J:PlumbingJetData d S P:={
    free:=E
    rooms:=R
    left:=fun i=>(hL i).choose
    right:=fun i=>(hR i).choose }
  have hLC (i:P.representatives):(J.left i).change=canonicalChange (σ i):=(hL i).choose_spec.1
  have hRC (i:P.representatives):(J.right i).change=canonicalChange (σ i):=(hR i).choose_spec.1
  let G:CompatiblePlumbingData d S P:={
    jets:=J
    Omega:=E.Omega
    open_Omega:=E.open_Omega
    source_sub:=E.source_sub
    rho:=r
    rho_pos:=hr
    delta:=Δ
    delta_pos:=hΔ
    delta_room:=hΔR
    source_interior:=hsrc
    H:=E.H
    smooth:=E.smooth.mono hdom
    zero:=E.zero
    rank:=fun p hp=>E.rank p (hdom hp)
    left_source_room:=hLroom
    right_source_room:=hRroom
    left_matches:=by
      intro i a ha w hw
      rw [hLC]
      exact hleft i (a,w) (hsmall a w ha hw)
    right_matches:=by
      intro i a ha w hw
      rw [hRC]
      exact hright i (a,w) (hsmall a w ha hw)
    actual_transition:=actual_local_transition J }
  refine ⟨G,rfl,rfl,rfl,hrE,hrε,hΔδ,hΔε,?_,?_⟩
  · intro i
    exact ⟨hLC i,hRC i,(hL i).choose_spec.2.1,(hR i).choose_spec.2.1,
      (hL i).choose_spec.2.2,(hR i).choose_spec.2.2⟩
  · intro i
    rw [hLC,hRC]
    exact canonical_transition (σ i)

end Poincare4D.ActualNormalizedPrescribedCompatibleData
#print axioms Poincare4D.ActualNormalizedPrescribedCompatibleData.compatible_from_actual_free
