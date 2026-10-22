import BranchGermMain

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRelativeGermPlumbing
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing ActualFinitePlumbingRooms
open OriginalRawGenericWhitneyFilling ActualPrescribedThickeningNextSpec
open ActualPrescribedPlumbingNextSpec ActualSameHNonlinearPlumbing

/-- Expanded original-data consumer; no germ extension or new normalization
success is accepted as a hypothesis. -/
theorem same_h_original_raw_branch_extensions :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (_hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (_hS : IsCompact S) (_hi : ∀ z∈S,JFour.IsInteriorPoint (d z))
    (O : Set ℂ) (u : ∀ z:ℂ,TangentSpace JFour (d z))
    (_hu : ContMDiffOn IPlane JFour.tangent ∞
      (fun z=>(⟨d z,u z⟩ : TangentBundle JFour X)) O)
    (Tn : PrescribedThickening d S O u) (P : IsolatedDoublePointPacket d S)
    (_hcenters : ∀ i:P.representatives,i.val.val.1∈interior S ∧ i.val.val.2∈interior S),
    ∃ δ ρ : ℝ,0<δ ∧ 0<ρ ∧ ρ<Tn.radius ∧
      (∀ i:P.representatives,sourceClosedBall i.val.val.1 δ⊆interior S ∧
        sourceClosedBall i.val.val.2 δ⊆interior S) ∧
      ∃ J : ∀ i:P.representatives,SameHPairNormalization Tn P i δ ρ,
      ∀ i:P.representatives,
        ∃ L : BranchGermExtension (J i).left i.val.val.1 S δ ρ,
        ∃ R : BranchGermExtension (J i).right i.val.val.2 S δ ρ,
          (∀ p∈branchCore L.epsilon,
            centeredH Tn.H i.val.val.1 (L.D 1 p)=
              H0 (P.normal_form i) ((J i).left_jet.change.Lambda p)) ∧
          (∀ p∈branchCore R.epsilon,
            centeredH Tn.H i.val.val.2 (R.D 1 p)=
              H1 (P.normal_form i) ((J i).right_jet.change.Lambda p)) := by
  exact sameHPrescribedBranchExtensionsTarget_holds

/-- Consume a caller's SAME already-produced normalization, allowing its
room to have been shrunk for finite disjoint-support assembly. -/
theorem same_h_existing_pair_extensions
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {d : ℂ→X} {S O:Set ℂ} {u:∀ z:ℂ,TangentSpace JFour (d z)}
    (Tn:PrescribedThickening d S O u) (P:IsolatedDoublePointPacket d S)
    (i:P.representatives) {δ ρ:ℝ} (hδ:0<δ) (hρ:0<ρ)
    (J:SameHPairNormalization Tn P i δ ρ)
    (hleft:sourceClosedBall i.val.val.1 δ⊆interior S)
    (hright:sourceClosedBall i.val.val.2 δ⊆interior S) :
    ∃ L : BranchGermExtension J.left i.val.val.1 S δ ρ,
    ∃ R : BranchGermExtension J.right i.val.val.2 S δ ρ,
      (∀ p∈branchCore L.epsilon,
        centeredH Tn.H i.val.val.1 (L.D 1 p)=
          H0 (P.normal_form i) (J.left_jet.change.Lambda p)) ∧
      (∀ p∈branchCore R.epsilon,
        centeredH Tn.H i.val.val.2 (R.D 1 p)=
          H1 (P.normal_form i) (J.right_jet.change.Lambda p)) := by
  obtain ⟨L⟩ := branch_germ_extension J.left i.val.val.1 S hδ hρ
    J.left_domain J.left_axis J.left_center_jet hleft
  obtain ⟨R⟩ := branch_germ_extension J.right i.val.val.2 S hδ hρ
    J.right_domain J.right_axis J.right_center_jet hright
  refine ⟨L,R,?_,?_⟩
  · intro p hp
    rw [L.matching p hp]
    exact J.left_matches p (J.left_domain
      (branchCore_subset_room L.epsilon_delta L.epsilon_rho hp))
  · intro p hp
    rw [R.matching p hp]
    exact J.right_matches p (J.right_domain
      (branchCore_subset_room R.epsilon_delta R.epsilon_rho hp))

end Poincare4D.ActualRelativeGermPlumbing
#print axioms Poincare4D.ActualRelativeGermPlumbing.same_h_original_raw_branch_extensions
#print axioms Poincare4D.ActualRelativeGermPlumbing.same_h_existing_pair_extensions
