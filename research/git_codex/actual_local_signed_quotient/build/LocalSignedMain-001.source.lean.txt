import LocalSignedRadial

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualLocalSignedQuotient
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualGlobalPlumbingCompatibility ActualPlumbingCutPresentation
open OriginalRawGenericWhitneyFilling ActualPlumbingCollisionClassification
open DifferentialGeometry.Topology

/-- CP2: exact actual quotient comparison and EVERY full outer-port parameter. -/
theorem actualLocalSignedTarget_holds : actualLocalSignedTarget := by
  intro X _ _ _ _ d S P G i a r ha hr hba σ hσ ψ hψ0 hA hB hc
  obtain ⟨U⟩ := unscaledLocalSignedTarget_holds X d S P G i a r ha hr hba σ hσ
  let T := tubeTransport ψ a (r/2) _ _ hA hB
  let sph := sphereTransport ψ a _ hA
  let disk := setTransport ψ (closedBall 0 (r/2)) (closedBall 0 GlobalSelfPlumbing.normalRadius) hB
  let R := radialPlumbingHomeomorph ψ a (r/2) hba.le hA hB hc σ
  let E := U.equiv.trans R
  have hleft (z : Tube a r) : E (Quotient.mk _ (leftParameter G i a r ha z)) =
      adjunctionLower (i := KinkyPlumbing.closedPortInclusion (by norm_num))
        (KinkyPlumbing.closedPortTransition σ (by norm_num)) (T z) := by
    change R (U.equiv (Quotient.mk _ (leftParameter G i a r ha z))) = _
    rw [U.left_eq]
    rfl
  have hright (z : Tube a r) : E (Quotient.mk _ (rightParameter G i a r ha z)) =
      adjunctionCell (KinkyPlumbing.closedPortInclusion (by norm_num))
        (KinkyPlumbing.closedPortTransition σ (by norm_num)) (T z) := by
    change R (U.equiv (Quotient.mk _ (rightParameter G i a r ha z))) = _
    rw [U.right_eq]
    rfl
  refine ⟨{
    tube := T
    tube_apply := fun _ => rfl
    sphere := sph
    sphere_apply := fun _ => rfl
    disk := disk
    disk_apply := fun _ => rfl
    zero_fixed := hψ0
    equiv := E
    left_eq := hleft
    right_eq := hright
    left_port := ?_
    right_port := ?_ }⟩
  · intro u w
    let z : Tube a r := ⟨(u.val,w.val),
      ⟨(mem_sphere_zero_iff_norm.mp u.property).le,mem_closedBall_zero_iff.mp w.property⟩⟩
    have hp : localPortParameter G ha (⟨(i,false),(u,w)⟩ : Trace P a r) =
        leftParameter G i a r ha z := by
      apply Subtype.ext
      apply Subtype.ext
      rfl
    rw [hp,hleft]
    rfl
  · intro u w
    let z : Tube a r := ⟨(u.val,w.val),
      ⟨(mem_sphere_zero_iff_norm.mp u.property).le,mem_closedBall_zero_iff.mp w.property⟩⟩
    have hp : localPortParameter G ha (⟨(i,true),(u,w)⟩ : Trace P a r) =
        rightParameter G i a r ha z := by
      apply Subtype.ext
      apply Subtype.ext
      rfl
    rw [hp,hright]
    rfl

end Poincare4D.ActualLocalSignedQuotient
