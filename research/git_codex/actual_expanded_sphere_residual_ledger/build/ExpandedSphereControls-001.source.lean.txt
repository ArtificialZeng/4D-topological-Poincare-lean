import ExpandedSpherePartition

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualExpandedSphereResidualLedger
open ManifoldRelativeImmersion (IPlane JFour)
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility
open ActualSameGMixedHitContinuation ActualOriginalFiniteMixedPlumbing
open ActualMaskedTwoCapSphere

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap g : ℂ → X} {P : IsolatedDoublePointPacket cap sourceDisk}

/-- One genuine common normal-parameter radius. Only the existing family/e
are restricted: expanded-source exhaustion and physical reserved-point
avoidance are both discharged by their real previously proved producers. -/
theorem common_masked_parameter_control
    (hc : ContMDiff IPlane JFour ∞ cap) (hg : Continuous g)
    (G : CompatiblePlumbingData cap sourceDisk P) (χ : ℂ → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχrange : ∀ z : ℂ,χ z∈Icc (0:ℝ) 1)
    (hsupport : tsupport χ⊆G.Omega)
    (r R eta0 : ℝ) (hr : 0<r) (hrR : r<R) (heta0 : 0<eta0) (hetaG : eta0<G.rho)
    (e : ∀ v : ball (0:ℂ) eta0,
      cutIndex cap g r ≃ MixedPairs (maskedParallel G χ v.val) g sourceDisk (closedBall (0:ℂ) r))
    (he : Continuous (fun p : ball (0:ℂ) eta0 × cutIndex cap g r=>(e p.1 p.2).val))
    (hphysical : ∀ (v w : ball (0:ℂ) eta0) (i j : cutIndex cap g r),
      maskedParallel G χ v.val (e v i).val.1=maskedParallel G χ w.val (e w j).val.1 →
      i=j ∧ v=w)
    (hstrict : ∀ z∈sourceDisk,∀ y∈closedBall (0:ℂ) R,cap z=g y → ‖y‖<r)
    (y0 : closedBall (0:ℂ) R) :
    ∃ (eta : ℝ) (_heta : 0<eta) (hetarho : eta<eta0),
      ∃ E : ∀ v : ball (0:ℂ) eta,
        cutIndex cap g r ≃ MixedPairs (maskedParallel G χ v.val) g sourceDisk (closedBall (0:ℂ) R),
        (∀ (v : ball (0:ℂ) eta) (j : cutIndex cap g r),
          (E v j).val=(e ⟨v.val,ball_subset_ball hetarho.le v.property⟩ j).val) ∧
        ∀ (v : ball (0:ℂ) eta),v.val≠0 →
          ∀ z∈sourceDisk,maskedParallel G χ v.val z≠g (y0:ℂ) := by
  have hzero := maskedParallel_zero G χ hsupport
  have hj := maskedParallel_joint_smooth hc G χ hχ hχrange hsupport
  have hfull := masked_joint_positive G χ hj
  let inc : ball (0:ℂ) eta0 → ball (0:ℂ) G.rho :=
    fun v=>⟨v.val,ball_subset_ball hetaG.le v.property⟩
  have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
  have hfamily : Continuous (fun p : ball (0:ℂ) eta0 × ℂ=>maskedParallel G χ p.1.val p.2) :=
    hfull.comp ((hinc.comp continuous_fst).prodMk continuous_snd)
  have hstrict0 : ∀ z∈sourceDisk,∀ y∈closedBall (0:ℂ) R,
      maskedParallel G χ 0 z=g y → ‖y‖<r := by
    simpa only [hzero] using hstrict
  obtain ⟨a,ha,ha0,_hneg,_htime,_hinside,_hAnn,eA,heA,_heA0,_heAC⟩ :=
    ActualExpandedOpposingAnnulus.actual_expanded_opposing_annulus X
      (maskedParallel G χ) g r R eta0 hr hrR heta0 hfamily hg hstrict0
      (cutIndex cap g r) e he
  obtain ⟨b,hb,_hb0,havoid⟩ :=
    ActualReservedUnitPhysicalAvoidance.actual_reserved_unit_physical_avoidance X
      (maskedParallel G χ) g r R eta0 hr hrR heta0 hfamily hstrict0
      (cutIndex cap g r) e (fun v w i j h=>(hphysical v w i j h).2) y0.val y0.property
  let eta : ℝ := min a b / 2
  have hmin : 0<min a b := lt_min ha hb
  have heta : 0<eta := half_pos hmin
  have hetaA : eta<a := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hetaB : eta<b := (half_lt_self hmin).trans_le (min_le_right _ _)
  have hetaOld : eta<eta0 := hetaA.trans ha0
  let E : ∀ v : ball (0:ℂ) eta,
      cutIndex cap g r ≃ MixedPairs (maskedParallel G χ v.val) g sourceDisk (closedBall (0:ℂ) R) :=
    fun v=>eA ⟨v.val,ball_subset_ball hetaA.le v.property⟩
  refine ⟨eta,heta,hetaOld,E,?_,?_⟩
  · intro v j
    exact heA ⟨v.val,ball_subset_ball hetaA.le v.property⟩ j
  · intro v hv z hz
    exact havoid v.val (ball_subset_ball hetaB.le v.property) hv z hz

end Poincare4D.ActualExpandedSphereResidualLedger
#print axioms Poincare4D.ActualExpandedSphereResidualLedger.common_masked_parameter_control
