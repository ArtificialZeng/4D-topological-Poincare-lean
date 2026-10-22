import NegativeStrip
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualGlobalBoundaryTwistInsertion
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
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




theorem extension_domain (room : NativeRoom A E W F N B) {U : Set X} {τ ε : ℝ}
    {V : Set ActualBoundaryTwistStrip.Plane} (hf : fittingData room U τ ε V) :
    ∃ η : ℝ, 0<η ∧ ∃ D : Set ActualBoundaryTwistStrip.Plane,
      IsOpen D ∧ rectangle⊆D ∧ sourceSupport η⊆D ∧ D⊆V ∧
      ∀ sg q, q∈D → affine τ ε (cutPatch (negativeCutoff η) sg q)∈room.chart.source := by
  obtain ⟨η,hη,hstrip⟩ := both_signs_negative_strip room hf
  let f := fun sg=>affine τ ε ∘ cutPatch (negativeCutoff η) sg
  let D : Set ActualBoundaryTwistStrip.Plane := V ∩ (f false) ⁻¹' room.chart.source ∩ (f true) ⁻¹' room.chart.source
  have hcont : ∀ sg, Continuous (f sg) := fun sg=>(affine_smooth τ ε).continuous.comp
    (cutPatch_smooth _ (negativeCutoff_smooth η) sg).continuous
  have hopen : IsOpen D := ((hf.2.1.inter (room.chart.open_source.preimage (hcont false))).inter
    (room.chart.open_source.preimage (hcont true)))
  have hrect : rectangle⊆D := by
    intro q hq
    have hs := hf.2.2.2.2.1 q (hf.2.2.1 hq)
    refine ⟨⟨hf.2.2.1 hq,?_⟩,?_⟩
    · change affine τ ε (cutPatch (negativeCutoff η) false q)∈room.chart.source
      rw [cutPatch_positive hη false q hq.2.1]; exact hs.2 false
    · change affine τ ε (cutPatch (negativeCutoff η) true q)∈room.chart.source
      rw [cutPatch_positive hη true q hq.2.1]; exact hs.2 true
  have hsupport : sourceSupport η⊆D := by
    intro q hq
    by_cases hv : 0≤q.2
    · exact hrect ⟨⟨by linarith [hq.1.1],by linarith [hq.1.2]⟩,⟨hv,by linarith [hq.2.2]⟩⟩
    · have hu : q.1∈Icc (0:ℝ) 1 := ⟨by linarith [hq.1.1],by linarith [hq.1.2]⟩
      have hv0 : q.2∈Icc (-η) 0 := ⟨hq.2.1,le_of_not_ge hv⟩
      have hl := negativeCutoff_bounds η q.2
      have hm := hstrip false q.1 hu q.2 hv0 (negativeCutoff η q.2) hl
      have hp := hstrip true q.1 hu q.2 hv0 (negativeCutoff η q.2) hl
      exact ⟨⟨hm.1,hm.2⟩,hp.2⟩
  exact ⟨η,hη,D,hopen,hrect,hsupport,fun _ hq=>hq.1.1,
    fun sg q hq=>by cases sg; exact hq.1.2; exact hq.2⟩

/-- Actual original selected fitting and actual smooth negative extension, without room/strip inputs. -/
theorem original_negative_extension (U : Set X) (hU : IsOpen U)
    (hc : A.arcs.leftExtension (1/2)∈U) :
    ∃ (room : NativeRoom A E W F N B) (τ ε η : ℝ) (V D : Set ActualBoundaryTwistStrip.Plane),
      1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧
      fittingData room U τ ε V ∧ nativeLaws room τ ε V ∧ originalGermLaws room τ ε V ∧
      0<η ∧ IsOpen D ∧ rectangle⊆D ∧ sourceSupport η⊆D ∧ D⊆V ∧
      (∀ sg, ContDiff ℝ ∞ (cutPatch (negativeCutoff η) sg)) ∧
      (∀ sg q, q∈D → affine τ ε (cutPatch (negativeCutoff η) sg q)∈room.chart.source) ∧
      (∀ sg q, 0≤q.2 → cutPatch (negativeCutoff η) sg q=patch sg q) ∧
      (∀ sg q, q∉sourceSupport η → cutPatch (negativeCutoff η) sg q=straightBaseline q) := by
  obtain ⟨room,τ,ε,V,h0,h1,ht,hp,hf,hn,hg⟩ := selected_original_room_fitting (B:=B) U hU hc
  obtain ⟨η,hη,D,hD,hrect,hK,hDV,hsource⟩ := extension_domain room hf
  exact ⟨room,τ,ε,η,V,D,h0,h1,ht,hp,hf,hn,hg,hη,hD,hrect,hK,hDV,
    fun sg=>cutPatch_smooth _ (negativeCutoff_smooth η) sg,hsource,
    fun sg q hq=>cutPatch_positive hη sg q hq,fun sg q hq=>cutPatch_off_support hη sg q hq⟩
end Poincare4D.ActualGlobalBoundaryTwistInsertion
