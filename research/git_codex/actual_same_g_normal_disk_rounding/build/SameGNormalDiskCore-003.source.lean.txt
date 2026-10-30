import SameGNormalDiskTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGNormalDiskRounding
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualAnnularNormalJetIsotopy
open ActualSameGAnnularJetRoom ActualContinuousNormalDiskRounding

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c β a}
  {R : MarkedBoundaryRefinement cap g C c β a S} {U : Set X}
  (Dov : SameGMarkedOverlap cap g C P G c β a S R U)

theorem circle_normal_continuous : Continuous (circleNormalBlock Dov) := by
  have hd := (actual_xi_smooth Dov).fderiv_of_isOpen
    (isOpen_thickening.prod isOpen_ball) (m:=∞) (by simp)
  have hD : Continuous (fun θ : Circle => fderiv ℝ Dov.coordinates ((θ:ℂ),0)) :=
    hd.continuousOn.comp_continuous (continuous_subtype_val.prodMk continuous_const)
      (fun θ => ⟨actual_circle_in_base Dov θ.property,mem_ball_self Dov.placed.placed.child.radius_pos⟩)
  exact continuous_const.clm_comp (hD.clm_comp continuous_const)

theorem circle_normal_invertible (θ : Circle) : (circleNormalBlock Dov θ).IsInvertible :=
  normal_invertible isOpen_thickening Dov.placed.placed.child.radius_pos
    (actual_xi_smooth Dov) Dov.zero (actual_circle_in_base Dov θ.property)
    (actual_xi_native_invertible Dov θ.val (actual_circle_in_base Dov θ.property))

theorem closed_circle_tube_embedding (hfree : G.jets.free.H=G.H)
    (σ : ℝ) (hσ : σ<Dov.tube.radius) : IsClosedEmbedding
    (fun p : Circle × closedBall (0:ℂ) σ => G.H (p.1.val,p.2.val)) := by
  let F : (Circle × closedBall (0:ℂ) σ) →
      (Dov.tube.base ×ˢ ball (0:ℂ) Dov.tube.radius) := fun p =>
    ⟨(p.1.val,p.2.val),Dov.tube.source_contains p.1.property,
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp p.2.property).trans_lt hσ)⟩
  have hFcont : Continuous F :=
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  have hFinj : Injective F := by
    intro p q hpq
    apply Prod.ext
    · exact Subtype.ext (congrArg (fun z => z.val.1) hpq)
    · exact Subtype.ext (congrArg (fun z => z.val.2) hpq)
  have hcont := Dov.tube.open_embedding.continuous.comp hFcont
  have hinj := Dov.tube.open_embedding.injective.comp hFinj
  have hh := hcont.isClosedEmbedding hinj
  change IsClosedEmbedding (fun p : Circle × closedBall (0:ℂ) σ => G.jets.free.H (p.1.val,p.2.val)) at hh
  rw [hfree] at hh
  exact hh

theorem closed_circle_tube_in_U (hfree : G.jets.free.H=G.H)
    (σ : ℝ) (hσ : σ<Dov.tube.radius) : range
    (fun p : Circle × closedBall (0:ℂ) σ => G.H (p.1.val,p.2.val)) ⊆ U := by
  rintro _ ⟨p,rfl⟩
  have hh := Dov.tube.image_in
    (show (p.1.val,p.2.val)∈Dov.tube.base ×ˢ ball (0:ℂ) Dov.tube.radius from
      ⟨Dov.tube.source_contains p.1.property,
       mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp p.2.property).trans_lt hσ)⟩)
  change G.jets.free.H (p.1.val,p.2.val)∈U at hh
  rw [hfree] at hh
  exact hh

/-- The actual original normal operator supplies every generic continuity and
invertibility premise; the successful rounding theorem is explicit only here. -/
theorem sameGNormalDiskRounding_of_rounding (hGeneric : continuousNormalDiskRoundingTarget) :
    sameGNormalDiskRoundingTarget := by
  intro X _ _ _ _ cap g C P G hfree c β a S R U Dov
  obtain ⟨Q⟩ := hGeneric Circle (circleNormalBlock Dov)
    (circle_normal_continuous Dov) (circle_normal_invertible Dov)
  let σ := Dov.tube.radius/2
  have hσ : 0<σ := half_pos Dov.tube.radius_pos
  have hσlt : σ<Dov.tube.radius := half_lt_self Dov.tube.radius_pos
  let E : (Circle × closedBall (0:ℂ) σ) ≃ₜ (Circle × closedBall (0:ℂ) σ) := {
    toEquiv := Equiv.prodCongrRight (fun θ => (Q.disk σ hσ θ).toEquiv)
    continuous_toFun := continuous_fst.prodMk (Q.disk_joint_forward σ hσ)
    continuous_invFun := continuous_fst.prodMk (Q.disk_joint_inverse σ hσ) }
  have hE : ∀ p,E p=(p.1,Q.disk σ hσ p.1 p.2) := fun _ => rfl
  have hEi : ∀ p,E.symm p=(p.1,(Q.disk σ hσ p.1).symm p.2) := fun _ => rfl
  have hZero : ∀ θ : Circle,E (θ,⟨0,mem_closedBall_self hσ.le⟩)=(θ,⟨0,mem_closedBall_self hσ.le⟩) := by
    intro θ
    rw [hE]
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (Q.disk σ hσ θ ⟨0,mem_closedBall_self hσ.le⟩).val=0
      rw [Q.disk_apply]
      simp [radialized,radialRound]
  refine ⟨{
    rounding := Q
    sigma := σ
    sigma_eq := rfl
    sigma_pos := hσ
    sigma_lt := hσlt
    parameter := E
    parameter_formula := hE
    parameter_inverse_formula := hEi
    parameter_radial := ?_
    parameter_inverse_radial := ?_
    parameter_zero := hZero
    physical_closed_embedding := ?_
    physical_in_U := ?_
    physical_formula := ?_
    physical_zero := ?_
  }⟩
  · intro p
    exact Q.disk_apply σ hσ p.1 p.2
  · intro p
    exact Q.disk_symm_apply σ hσ p.1 p.2
  · exact (closed_circle_tube_embedding Dov hfree σ hσlt).comp E.isClosedEmbedding
  · rintro _ ⟨p,rfl⟩
    exact closed_circle_tube_in_U Dov hfree σ hσlt ⟨E p,rfl⟩
  · intro p
    change G.H (p.1.val,(Q.disk σ hσ p.1 p.2).val)=_
    rw [Q.disk_apply]
    rfl
  · intro θ
    rw [hZero]
    have hh := Dov.tube.zero θ.val (Dov.tube.source_contains θ.property)
    change G.jets.free.H (θ.val,0)=cap θ.val at hh
    rw [hfree] at hh
    exact hh

end Poincare4D.ActualSameGNormalDiskRounding
#print axioms Poincare4D.ActualSameGNormalDiskRounding.sameGNormalDiskRounding_of_rounding
