import RoundMarkerTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualRoundMarkerPullback
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualSameGProtectedAmbientCollar
open ActualSameGNormalDiskRounding ActualSameGInverseNormalDiskControl
open ActualUnitCapWholeOuterMark ActualOriginalFiniteSourceFootNormalization
open ActualRealizedPlumbingCut ActualWholeFiniteCutComparison ActualPlumbingCutPresentation
open ActualProtectedMarkedWholeCut ActualSameGMarkedRadialGauge
open ActualContinuousNormalDiskRounding ActualProtectedRoundMarkedWholeCut
open ActualSameGNormalInverseComparison

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c β a}
  {R : MarkedBoundaryRefinement cap g C c β a S} {U : Set X}
  {Dov : SameGMarkedOverlap cap g C P G c β a S R U}
  {B : ProtectedAmbientCollar Dov} {W : SameGMarkedRadialGauge Dov}
  {n : ℕ} {κ : P.representatives ≃ Fin n} {sign : Fin n → Bool}
  {aCut rCut : ℝ} {haCut : CutRadius G aCut} {Rc : RealizedCut G aCut rCut haCut}
  (Q : ProtectedRoundMarkedWholeCutData Dov B W n κ sign aCut rCut haCut Rc)

theorem actual_parameter_inverse_base (p : Circle × closedBall (0:ℂ) (rCut/2)) :
    (Q.parameter.symm p).1=p.1 := by
  calc
    (Q.parameter.symm p).1=(Q.parameter (Q.parameter.symm p)).1 := (Q.parameter_fst _).symm
    _=p.1 := congrArg Prod.fst (Q.parameter.apply_symm_apply p)

theorem actual_parameter_inverse_normal (p : Circle × closedBall (0:ℂ) (rCut/2)) :
    ((Q.parameter.symm p).2:ℂ)=radialRound (circleNormalBlock Dov p.1) p.2.val := by
  have he := Q.parameter_snd (Q.parameter.symm p)
  rw [Q.parameter.apply_symm_apply,actual_parameter_inverse_base Q p] at he
  calc
    ((Q.parameter.symm p).2:ℂ)=radialRound (circleNormalBlock Dov p.1)
        (radialRound (circleNormalBlock Dov p.1).inverse (Q.parameter.symm p).2.val) :=
      (radialRound_inverse_right (circle_normal_invertible Dov p.1) _).symm
    _=radialRound (circleNormalBlock Dov p.1) p.2.val := congrArg _ he.symm

theorem actual_pointwise_physical (p : Circle × closedBall (0:ℂ) (rCut/2)) :
    combinedAmbient B W 1
      (realizedMap Rc Q.comparison.equiv (FiniteKinkPlumbing.outerMark sign (pulledOuter Q p)))=
        markedBoundaryPhysical c β (p.1.val,p.2.val) := by
  have he := Q.outer_round (Q.parameter.symm p).1 (Q.parameter.symm p).2
  rw [actual_parameter_inverse_base Q p,actual_parameter_inverse_normal Q p,
    radialRound_inverse (circle_normal_invertible Dov p.1)] at he
  simpa only [pulledOuter,actual_parameter_inverse_base Q p] using he

def actualUnitDirection (Dov : SameGMarkedOverlap cap g C P G c β a S R U) : C(Circle,Circle) where
  toFun theta := ⟨radialRound (circleNormalBlock Dov theta) 1, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [radialRound_norm (circle_normal_invertible Dov theta),norm_one]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (joint_radialized (circle_normal_continuous Dov)
      (circle_normal_invertible Dov)).comp (continuous_id.prodMk continuous_const)

def actualSourceDirection (Dov : SameGMarkedOverlap cap g C P G c β a S R U) : C(Circle,Circle) where
  toFun phi := conjugateCircle (actualUnitDirection Dov (conjugateCircle phi))
  continuous_toFun := by
    have hc : Continuous conjugateCircle := continuous_subtype_val.star.subtype_mk _
    exact hc.comp ((actualUnitDirection Dov).continuous.comp hc)

theorem actual_unit_pullback (hr : 0 < rCut) (theta : Circle) :
    ((Q.parameter.symm (theta,unitNormalPoint rCut hr)).2:ℂ)=
      (rCut/2) • (actualUnitDirection Dov theta).val := by
  rw [actual_parameter_inverse_normal]
  exact radialRound_smul_nonneg _ _ (half_pos hr).le _

theorem actual_source_marker_base (hr : 0 < rCut) (theta : Circle) :
    ((pulledOuter Q (theta,unitNormalPoint rCut hr)).1:ℂ)=
      FiniteKinkPorts.outerRadius n • star theta.val := by
  change FiniteKinkPorts.outerRadius n • star (Q.parameter.symm (theta,unitNormalPoint rCut hr)).1.val=_
  rw [actual_parameter_inverse_base]

theorem actual_source_marker_normal (hr : 0 < rCut) (theta : Circle) :
    ((pulledOuter Q (theta,unitNormalPoint rCut hr)).2:ℂ)=
      GlobalSelfPlumbing.normalRadius • star (actualUnitDirection Dov theta).val := by
  change Q.χ ((Q.parameter.symm (theta,unitNormalPoint rCut hr)).2:ℂ)=_
  rw [Q.inner_normal _ (mem_closedBall_zero_iff.mp (Q.parameter.symm (theta,unitNormalPoint rCut hr)).2.property),
    actual_unit_pullback Q hr theta,star_smul,smul_smul]
  rw [star_trivial,div_mul_cancel₀ _ (ne_of_gt (half_pos hr))]

end Poincare4D.ActualRoundMarkerPullback
#print axioms Poincare4D.ActualRoundMarkerPullback.actual_pointwise_physical
#print axioms Poincare4D.ActualRoundMarkerPullback.actual_source_marker_normal
