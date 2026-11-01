import ActualPreferredChartFrame
import DifferentialGeometry.Topology.Manifold.OrientationTransportVariation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option diagnostics false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeEndpointOrientation
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open OpenEqOnWhitneyCollar ActualEndpointWhitneyDeterminants
open ActualEndpointIntersectionCoefficients ActualSphereCoorientationIndex
open ActualOrientedPlumbingSigns ActualIntersectionSign ManifoldRelativeImmersion
open CleanSphereArcs ActualWhitneyCircle
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

open ActualNativeOrientationNextSpec

open CanonicalSphereArcNormal
open ActualMorseSphereNormalFraming (openInclusionDerivative)


variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}

open DifferentialGeometry.Topology.Manifold

theorem native_orientation_map_trans (F C : NativeFour ≃L[ℝ] NativeFour)
    (o : Orientation ℝ NativeFour (Fin (Module.finrank ℝ NativeFour))) :
    Orientation.map _ (F.trans C).toLinearEquiv o=
      Orientation.map _ C.toLinearEquiv (Orientation.map _ F.toLinearEquiv o) := by
  have h : (F.trans C).toLinearEquiv=F.toLinearEquiv.trans C.toLinearEquiv := by
    apply LinearEquiv.ext
    intro v
    rfl
  rw [h]
  simpa only [tangentOrientationEquiv_self] using
    tangentOrientationEquiv_trans F.toLinearEquiv C.toLinearEquiv o

#check native_orientation_map_trans

/-- Genuine auxiliary-sign local constancy on a parameter space staying in one
preferred ambient chart; the actual coordinate-frame continuity is proved internally. -/
theorem auxiliary_sign_in_chart_locallyConstant
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    {Y : Type} [TopologicalSpace Y] (τ : Y → Icc (0:ℝ) 1) (hτ : Continuous τ)
    (p : X) (hp : ∀ y, wholeTube Q S (b,γR (τ y))∈(chartAt (EuclideanHalfSpace 4) p).source) :
    IsLocallyConstant (fun y => auxiliaryOrientationSign oX E (τ y) (τ y).property) := by
  let q : Y → X := fun y => wholeTube Q S (b,γR (τ y))
  let C : Y → NativeFour ≃L[ℝ] NativeFour := fun y => preferredChartTangentEquiv JFour p (q y) (hp y)
  let F : Y → NativeFour ≃L[ℝ] NativeFour := fun y =>
    (rightNativeFrame E (τ y) (τ y).property).trans (C y)
  let o := fun y => Orientation.map _ (C y).toLinearEquiv ((ambientSmoothOrientation oX).val (q y))
  have hq : Continuous q := (wholeTube_smooth Q S).continuous.comp
    (continuous_const.prodMk ((local_ribbon_curve_smooth E.edges.F.V).continuous.comp
      (continuous_subtype_val.comp hτ)))
  have ho0 := ((ambientSmoothOrientation oX).property p).comp_continuous
    (f := fun y : Y => (⟨q y,hp y⟩ : (chartAt (EuclideanHalfSpace 4) p).source))
    (hq.subtype_mk hp)
  have ho : IsLocallyConstant o := ho0
  have hF : Continuous (fun y => (F y : NativeFour →L[ℝ] NativeFour)) := by
    dsimp only [F,C,q]
    exact actual_preferred_chart_frame_continuous E τ hτ p hp
  have heq : ∀ y, auxiliaryOrientationSign oX E (τ y) (τ y).property=
      if o y=Orientation.map _ (F y).toLinearEquiv standardNativeOrientation then 1 else -1 := by
    intro y
    have hi : ((ambientSmoothOrientation oX).val (q y)=
        Orientation.map _ (rightNativeFrame E (τ y) (τ y).property).toLinearEquiv standardNativeOrientation) ↔
        o y=Orientation.map _ (F y).toLinearEquiv standardNativeOrientation := by
      dsimp only [o,F]
      rw [native_orientation_map_trans]
      exact (Orientation.map _ (C y).toLinearEquiv).injective.eq_iff.symm
    change (if (ambientSmoothOrientation oX).val (q y)=_ then (1:ℤ) else -1)=_
    rw [hi]
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro y
  have hf := tangentOrientationEquiv_eventually_eq F y hF.continuousAt standardNativeOrientation
  simp only [tangentOrientationEquiv_self] at hf
  filter_upwards [ho.eventually_eq y,hf] with z hz hframe
  rw [heq z,heq y,hz,hframe]

#check auxiliary_sign_in_chart_locallyConstant

/-- The exact missing producer, for the original frame and supplied ambient orientation. -/
theorem auxiliary_orientation_sign_locallyConstant
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    IsLocallyConstant (fun t : Icc (0:ℝ) 1 => auxiliaryOrientationSign oX E t t.property) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro t
  let q : Icc (0:ℝ) 1 → X := fun u => wholeTube Q S (b,γR u)
  let U : Set (Icc (0:ℝ) 1) := q ⁻¹' (chartAt (EuclideanHalfSpace 4) (q t)).source
  have hq : Continuous q := (wholeTube_smooth Q S).continuous.comp
    (continuous_const.prodMk ((local_ribbon_curve_smooth E.edges.F.V).continuous.comp continuous_subtype_val))
  have hU : IsOpen U := hq.isOpen_preimage _ (chartAt _ (q t)).open_source
  have ht : t∈U := mem_chart_source _ (q t)
  have h := auxiliary_sign_in_chart_locallyConstant oX E
    (Subtype.val : U → Icc (0:ℝ) 1) continuous_subtype_val (q t) (fun y => y.property)
  have hh := h.eventually_eq (⟨t,ht⟩ : U)
  have hh' : ∀ᶠ (u : Icc (0:ℝ) 1) in 𝓝[U] t,
      auxiliaryOrientationSign oX E u u.property=auxiliaryOrientationSign oX E t t.property :=
    (eventually_nhds_subtype_iff U ⟨t,ht⟩ (fun u : Icc (0:ℝ) 1 =>
      auxiliaryOrientationSign oX E u u.property=auxiliaryOrientationSign oX E t t.property)).mp hh
  rwa [hU.nhdsWithin_eq ht] at hh'

end Poincare4D.ActualNativeEndpointOrientation
#print axioms Poincare4D.ActualNativeEndpointOrientation.auxiliary_orientation_sign_locallyConstant
