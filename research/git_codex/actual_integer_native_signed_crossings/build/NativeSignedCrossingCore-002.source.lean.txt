import NativeAddedFirstJet
import SignedDeterminantAlgebra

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


theorem native_added_det (room : NativeRoom A E W F N B)
    {Ui : Set X} {τ ε η : ℝ} {m : ℤ} {V D Vg : Set ActualBoundaryTwistStrip.Plane}
    (hf : multiFittingLaws room Ui τ ε m V)
    (hil : multiInsertionLaws room Ui τ ε η m V D Vg)
    (q : ActualBoundaryTwistStrip.Plane) (hq : q∈addedSource m) :
    nativeCoorientedDet O T (multiReplacement room τ ε η D m) (sourceMap τ ε q)=
      (-Real.pi*(m:ℝ)*deriv flatTime q.1/(2*edgeScale (time τ ε q)))*
        normalDet (E.edges.F.P.normal (time τ ε q))
          (normalQuarterTurn (E.edges.F.P.normal (time τ ε q))) := by
  let L := nativeNormalReading O T (multiReplacement room τ ε η D m) (sourceMap τ ε q)
  have htrans := source_normal_det L τ ε q
  change normalDet (L (fderiv ℝ (sourceMap τ ε) q (1,0)))
    (L (fderiv ℝ (sourceMap τ ε) q (0,1)))=
      (ε^2*edgeScale (time τ ε q))*nativeCoorientedDet O T
        (multiReplacement room τ ε η D m) (sourceMap τ ε q) at htrans
  have h1 := native_added_first_jet room hf hil q hq (1,0)
  have h2 := native_added_first_jet room hf hil q hq (0,1)
  have heq : (ε^2*edgeScale (time τ ε q))*nativeCoorientedDet O T
      (multiReplacement room τ ε η D m) (sourceMap τ ε q)=
      ε^2*((-Real.pi*(m:ℝ)*deriv flatTime q.1/2)*
        normalDet (E.edges.F.P.normal (time τ ε q))
          (normalQuarterTurn (E.edges.F.P.normal (time τ ε q)))) := by
    rw [←htrans]
    dsimp only [L]
    rw [h1,h2]
    simp [normalDet]
    ring
  have hc : edgeScale (time τ ε q)*nativeCoorientedDet O T
      (multiReplacement room τ ε η D m) (sourceMap τ ε q)=
      (-Real.pi*(m:ℝ)*deriv flatTime q.1/2)*
        normalDet (E.edges.F.P.normal (time τ ε q))
          (normalQuarterTurn (E.edges.F.P.normal (time τ ε q))) := by
    apply (mul_left_cancel₀ (pow_ne_zero 2 hf.1.ne'))
    nlinarith [heq]
  calc
    _ = ((-Real.pi*(m:ℝ)*deriv flatTime q.1/2)*
        normalDet (E.edges.F.P.normal (time τ ε q))
          (normalQuarterTurn (E.edges.F.P.normal (time τ ε q)))) /
          edgeScale (time τ ε q) :=
      (eq_div_iff (edge_scale_pos _).ne').mpr (by nlinarith [hc])
    _ = _ := by field_simp

theorem native_added_sign (room : NativeRoom A E W F N B)
    {Ui : Set X} {τ ε η : ℝ} {m : ℤ} {V D Vg : Set ActualBoundaryTwistStrip.Plane}
    (hf : multiFittingLaws room Ui τ ε m V)
    (hil : multiInsertionLaws room Ui τ ε η m V D Vg)
    (q : ActualBoundaryTwistStrip.Plane) (hq : q∈addedSource m) :
    nativeCoorientedSign O T (multiReplacement room τ ε η D m) (sourceMap τ ε q)=
      -((SignType.sign m : SignType) : ℤ) := by
  have hdata := hq
  rw [added_source_eq] at hdata
  obtain ⟨hm,_hl,_hr,hclock⟩ := sine_one_frequency_and_clock m hdata.2.2
  have hnormal := normal_quarter_turn_det_pos (E.edges.F.P.normal_ne_zero (time τ ε q))
  have hden : 0<2*edgeScale (time τ ε q) := mul_pos (by norm_num) (edge_scale_pos _)
  unfold nativeCoorientedSign
  rw [native_added_det room hf hil q hq]
  rcases lt_or_gt_of_ne hm with hmneg | hmpos
  · have hmr : (m:ℝ)<0 := by exact_mod_cast hmneg
    have hval : 0<(-Real.pi*(m:ℝ)*deriv flatTime q.1/(2*edgeScale (time τ ε q)))*
        normalDet (E.edges.F.P.normal (time τ ε q))
          (normalQuarterTurn (E.edges.F.P.normal (time τ ε q))) :=
      mul_pos (div_pos (mul_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos Real.pi_pos) hmr) hclock) hden) hnormal
    rw [sign_eq_one_iff.mpr hval,sign_eq_neg_one_iff.mpr hmneg]
    norm_num
  · have hmr : 0<(m:ℝ) := by exact_mod_cast hmpos
    have hval : (-Real.pi*(m:ℝ)*deriv flatTime q.1/(2*edgeScale (time τ ε q)))*
        normalDet (E.edges.F.P.normal (time τ ε q))
          (normalQuarterTurn (E.edges.F.P.normal (time τ ε q)))<0 :=
      mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) hmr) hclock) hden) hnormal
    rw [sign_eq_neg_one_iff.mpr hval,sign_eq_one_iff.mpr hmpos]
    norm_num

/-- Original disk versus original sphere signed coefficient in the given tube coorientation. -/
theorem nativeSignedIntegerSheetCrossingTarget_holds :
    nativeSignedIntegerSheetCrossingTarget (A:=A) (E:=E) (W:=W) (F:=F) (N:=N) (B:=B) := by
  intro room Ui τ ε η m V D Vg hf hil
  dsimp only
  have hcross := nativeIntegerSheetCrossingTarget_holds room Ui τ ε η m V D Vg hf hil
  refine ⟨hcross,?_,?_⟩
  · intro q _ q' _ heq
    apply (sourceHomeomorph τ ε hf.1).injective
    exact congrArg Prod.fst heq
  · intro q hq
    obtain ⟨hs,hx,hrep⟩ := native_added_coordinates room hf hil q hq
    have hmem : multiReplacement room τ ε η D m (sourceMap τ ε q)∈O := by
      rw [hrep]
      exact room.target_tube (room.chart.map_source hs)
    refine ⟨hmem,(hcross q hq).1,?_,native_added_first_jet room hf hil q hq,
      native_added_det room hf hil q hq,native_added_sign room hf hil q hq⟩
    rw [hrep,room_normal_value room _ hs,hx]
    simp

end Poincare4D.ActualIntegerSignedCrossing
#print axioms Poincare4D.ActualIntegerSignedCrossing.nativeSignedIntegerSheetCrossingTarget_holds
