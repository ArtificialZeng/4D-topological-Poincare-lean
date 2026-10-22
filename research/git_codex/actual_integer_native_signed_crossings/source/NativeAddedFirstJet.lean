import NativeNormalJet

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualIntegerSignedCrossing
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull
open ActualNativeTwistFitting ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch
open ActualIntegerFrequencyTwistPatch ActualGlobalBoundaryTwistInsertion
open ActualIntegerGlobalInsertionSpec ActualIntegerGlobalInsertion
open ActualIntegerLedgerNextSpec ActualIntegerPostInsertionLedger
open ActualTransverseSphereCornerChart
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)}
  {N : Set ActualBoundaryTwistStrip.Plane} {B : ProtectedGenericDisk W.collar F N}


theorem native_added_coordinates (room : NativeRoom A E W F N B)
    {Ui : Set X} {τ ε η : ℝ} {m : ℤ} {V D Vg : Set ActualBoundaryTwistStrip.Plane}
    (hf : multiFittingLaws room Ui τ ε m V)
    (hil : multiInsertionLaws room Ui τ ε η m V D Vg)
    (q : ActualBoundaryTwistStrip.Plane) (hq : q∈addedSource m) :
    affine τ ε (multiPatch m q)∈room.chart.source ∧
    affine τ ε (multiPatch m q)=![time τ ε q,ε/2,0,0] ∧
    multiReplacement room τ ε η D m (sourceMap τ ε q)=room.chart (affine τ ε (multiPatch m q)) := by
  have hdata := hq
  rw [added_source_eq] at hdata
  have hx := multi_crossing_value m hdata.2.2
  have hparams : IsOpen D ∧ rectangle⊆D ∧ D⊆V := by
    rcases hil with ⟨_,hD,hr,_,hDV,_⟩;exact ⟨hD,hr,hDV⟩
  refine ⟨(hf.2.2.2.2.1 q (hf.2.2.1 hq.1)).2.1,?_,?_⟩
  · have hqm : q=(q.1,1/2) := Prod.ext rfl hdata.2.1
    rw [hqm,hx]
    ext i
    fin_cases i <;> simp [affine,time,div_eq_mul_inv]
  · exact multi_replacement_rectangle room m hf.1 hil.1 hparams.2.1 q hq.1

/-- Full native normal reading retaining the source derivative, not just its range. -/
theorem native_added_first_jet (room : NativeRoom A E W F N B)
    {Ui : Set X} {τ ε η : ℝ} {m : ℤ} {V D Vg : Set ActualBoundaryTwistStrip.Plane}
    (hf : multiFittingLaws room Ui τ ε m V)
    (hil : multiInsertionLaws room Ui τ ε η m V D Vg)
    (q : ActualBoundaryTwistStrip.Plane) (hq : q∈addedSource m)
    (w : ActualBoundaryTwistStrip.Plane) :
    nativeNormalReading O T (multiReplacement room τ ε η D m) (sourceMap τ ε q)
      (fderiv ℝ (sourceMap τ ε) q w)=
      (ε*(-Real.pi*(m:ℝ)*deriv flatTime q.1*w.1)) • E.edges.F.P.normal (time τ ε q)+
      (ε*(Real.pi*(m:ℝ)*deriv flatTime q.1*w.1/2+w.2/2)) •
        normalQuarterTurn (E.edges.F.P.normal (time τ ε q)) := by
  obtain ⟨hs,hx,hrep⟩ := native_added_coordinates room hf hil q hq
  have hparams : IsOpen D ∧ rectangle⊆D ∧ D⊆V := by
    rcases hil with ⟨_,hD,hr,_,hDV,_⟩;exact ⟨hD,hr,hDV⟩
  have hinv := fderiv_comp q
    ((inverseSource_smooth τ ε).differentiable (by simp) (x:=sourceMap τ ε q))
    ((sourceMap_smooth τ ε).differentiable (by simp) (x:=q))
  have hid : inverseSource τ ε ∘ sourceMap τ ε=id := funext (inverse_source hf.1)
  rw [hid,fderiv_id] at hinv
  have hw : fderiv ℝ (inverseSource τ ε) (sourceMap τ ε q)
      (fderiv ℝ (sourceMap τ ε) q w)=w := (DFunLike.congr_fun hinv w).symm
  have hd := multi_plateau_derivative room m hf hil.1 hparams.1 hparams.2.2 q
    (multi_plateau_rectangle hil.1 hparams.2.1 hq.1)
  have hcast : (tangentSpaceCast JFour (multiNative room τ ε m q)
      (multiReplacement room τ ε η D m (sourceMap τ ε q)) :
      TangentSpace JFour (multiNative room τ ε m q) →L[ℝ]
      TangentSpace JFour (multiReplacement room τ ε η D m (sourceMap τ ε q)))=
      ContinuousLinearMap.id ℝ (TangentSpace JFour (multiNative room τ ε m q)) := by
    rw [hrep];rfl
  rw [hcast,ContinuousLinearMap.id_comp] at hd
  change mfderiv JFour 𝓘(ℝ,E2) (ambientNormal O T)
    (multiReplacement room τ ε η D m (sourceMap τ ε q))
    (mfderiv IPlane JFour (multiReplacement room τ ε η D m) (sourceMap τ ε q)
      (fderiv ℝ (sourceMap τ ε) q w))=_
  rw [hd]
  change mfderiv JFour 𝓘(ℝ,E2) (ambientNormal O T)
    (multiReplacement room τ ε η D m (sourceMap τ ε q))
    (mfderiv sourceModel JFour room.chart (affine τ ε (multiPatch m q))
      (fderiv ℝ (affine τ ε ∘ multiPatch m) q
        (fderiv ℝ (inverseSource τ ε) (sourceMap τ ε q)
          (fderiv ℝ (sourceMap τ ε) q w))))=_
  rw [hw,hrep,room_normal_jet room _ _ hs (by rw [hx];rfl) (by rw [hx];rfl)]
  have hdata := hq
  rw [added_source_eq] at hdata
  have hqm : q=(q.1,1/2) := Prod.ext rfl hdata.2.1
  have hmd : fderiv ℝ (multiSheetReading m) q w=
      (-Real.pi*(m:ℝ)*deriv flatTime q.1*w.1,Real.pi*(m:ℝ)*deriv flatTime q.1*w.1/2+w.2/2) := by
    conv_lhs => rw [hqm]
    exact multi_crossing_derivative m hdata.2.2 w.1 w.2
  have hp := DFunLike.congr_fun (integer_scaled_normal_derivative m τ ε q) w
  change ((fderiv ℝ (affine τ ε ∘ multiPatch m) q w) 2,
    (fderiv ℝ (affine τ ε ∘ multiPatch m) q w) 3)=ε • fderiv ℝ (multiSheetReading m) q w at hp
  rw [hmd] at hp
  have hp2 := congrArg Prod.fst hp
  have hp3 := congrArg Prod.snd hp
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hp2 hp3
  rw [hp2,hp3,hx]
  rfl

end Poincare4D.ActualIntegerSignedCrossing
#print axioms Poincare4D.ActualIntegerSignedCrossing.native_added_first_jet
