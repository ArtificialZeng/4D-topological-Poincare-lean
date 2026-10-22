import OriginalGermTarget
import NativeLaws
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTwistFitting
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set ActualBoundaryTwistStrip.Plane}
  {B : ProtectedGenericDisk W.collar F N}



theorem strict_native_fit (room : NativeRoom A E W F N B) (τ : ℝ)
    (U : Set X) (hU : IsOpen U) (hc : room.chart ActualNativeTwistRoom.center∈U) :
    ∃ ε : ℝ, ∃ V : Set ActualBoundaryTwistStrip.Plane, fittingData room U τ ε V ∧
      ∀ q∈V, |time τ ε q-1/2|<room.delta ∧ |ε*q.2|<room.delta := by
  obtain ⟨ε,V,hf⟩ := native_fit room τ U hU hc
  rcases hf with ⟨he,hV,hrect,hL,hsource,himage,hbox⟩
  let D : Set ActualBoundaryTwistStrip.Plane := {q | |time τ ε q-1/2|<room.delta ∧ |ε*q.2|<room.delta}
  have hD : IsOpen D := by
    have h1 : Continuous (fun q : ActualBoundaryTwistStrip.Plane=>|time τ ε q-1/2|) := by unfold time; fun_prop
    have h2 : Continuous (fun q : ActualBoundaryTwistStrip.Plane=>|ε*q.2|) := by fun_prop
    simpa only [D,Set.setOf_and] using (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)
  refine ⟨ε,V∩D,?_,fun _ hq=>hq.2⟩
  refine ⟨he,hV.inter hD,?_,hL,fun q hq=>hsource q hq.1,himage,hbox⟩
  intro q hq
  exact ⟨hrect hq,(hbox q hq).1,(hbox q hq).2.1⟩

theorem original_germ_laws (room : NativeRoom A E W F N B) {τ ε : ℝ}
    {V : Set ActualBoundaryTwistStrip.Plane} (hn : nativeLaws room τ ε V)
    (hbox : ∀ q∈V, |time τ ε q-1/2|<room.delta ∧ |ε*q.2|<room.delta) :
    originalGermLaws room τ ε V := by
  have hb : EqOn (nativeBaseline room τ ε)
      (fun q=>B.beta (planeCoordinates.symm (oldSource τ ε q))) V := by
    intro q hq
    have hh := hbox q hq
    simpa [nativeBaseline,affine_baseline,oldSource] using (room.baseline _ _ hh.1 hh.2).2.2
  refine ⟨hbox,hb,?_⟩
  intro sg q hq
  exact ((hn.1 sg).2.2.1 hq).trans (hb hq.1)

/-- The intermediate original NativeRoom remains an explicit input. -/
theorem fullNativeTwistFittingTarget_holds (room : NativeRoom A E W F N B) :
    fullNativeTwistFittingTarget room := by
  intro U hU hc
  obtain ⟨_,_,_,τ,h0,h1,ht,hp,hpg,hpn,hpc⟩ := positiveBoundaryTwistTarget_holds
  obtain ⟨σ,_,_,_,_,hu⟩ := crossing_parameter
  have he : τ=σ := (hu τ).mp ht
  have huniq : ∀ u : ℝ, flatTime u=1/4 ↔ u=τ := by simpa only [he] using hu
  obtain ⟨ε,V,hf,hbox⟩ := strict_native_fit room τ U hU hc
  have hn := native_laws room h0 h1 ht huniq hf
  exact ⟨τ,h0,h1,ht,hp,hpg,hpn,hpc,ε,V,hf,hn,original_germ_laws room hn hbox⟩

theorem nativeTwistFittingTarget_holds (room : NativeRoom A E W F N B) :
    nativeTwistFittingTarget room := by
  intro U hU hc
  obtain ⟨τ,h0,h1,ht,hp,hpg,hpn,hpc,ε,V,hf,hn,_⟩ := fullNativeTwistFittingTarget_holds room U hU hc
  exact ⟨τ,h0,h1,ht,hp,hpg,hpn,hpc,ε,V,hf,hn⟩
end Poincare4D.ActualNativeTwistFitting
