import MovingCornerCoefficients

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualSmoothPrescribedBoundaryGerm
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualZeroCornerLowerDeterminant
open ActualZeroCornerSignConstancy ActualOneCornerLowerCoefficient
open ActualImmersionSelfPairs ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open SameRichCollarGenericDisk ActualCollarImmersionBridge ActualTransverseSphereCornerChart
open PrescribedCornerNormalFrame PrescribedLocalCornerPatch
open ActualWholeWhitneyBoundarySection ActualIntegerFramingObstruction
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
open ActualWholeBoundaryInteger ActualNativeTwistRoom ActualNativeTwistFitting
open ActualFramingCoordinateNaturality
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}


variable {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}


open ActualPrescribedFramingConsumerSpec


open ActualZeroFramingNextSpec

/-- Compactness is for the actual physical polynomial lens frontier. -/
theorem physicalFrontier_compact : IsCompact (frontier lens) := by
  have hb : IsCompact ((Icc (0:ℝ) 1) ×ˢ Icc (0:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  apply hb.of_isClosed_subset isClosed_frontier
  intro p hp
  have hm : p∈lens := by simpa only [CollarFillingInsertion.isClosed_lens.closure_eq] using hp.1
  refine ⟨hm.1,hm.2.1,?_⟩
  have ht0 := hm.1.1
  have ht1 := hm.1.2
  have hy := hm.2.2
  nlinarith [sq_nonneg p.1]

theorem prescribedAnchor_closed : IsClosed {p : Frontier | prescribedAnchor E p} := by
  have hc : Continuous (fun p : Frontier=>p.val.1) := continuous_fst.comp continuous_subtype_val
  unfold prescribedAnchor
  exact (isClosed_le hc (continuous_const : Continuous (fun _ : Frontier=>endpointRoom E/8))).union
    ((isClosed_le (continuous_const : Continuous (fun _ : Frontier=>1-endpointRoom E/8)) hc).union
      ((isClosed_le (continuous_const : Continuous (fun _ : Frontier=>endpointRoom E)) hc).inter
        (isClosed_le hc (continuous_const : Continuous (fun _ : Frontier=>1-endpointRoom E)))))

variable {B : ProtectedGenericDisk W.collar F N} {B' : InsertedDisk (X:=X)}
  {theta : WholeBoundarySection B} {room : NativeRoom A E W F N B}
  {τ ε : ℝ} {sg : Bool} {U : Set X} {V : Set ActualBoundaryTwistStrip.Plane}
variable (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
  {e : Lens ≃ₜ ClosedDisk} {he : BoundaryComparison e}
  (D' : ActualIntegerFramingData B'.beta B'.smooth complexLens
    (sameSourceDiskHomeo e) (insertedSigma G e he))

def prescribedCoefficient (p : Frontier) : ℂ :=
  (D'.diskCoordinates ⟨frontierBase p,
    Submodule.Quotient.mk (transportedPrescribedLift B B' theta p)⟩).2

theorem prescribedCoefficient_continuous : Continuous (prescribedCoefficient G D') :=
  (D'.diskCoordinates.continuousOn.comp_continuous G.new_quotient_continuous
    (fun p=>D'.diskCoordinates.mem_source.mpr (by rw [D'.disk_baseSet]; trivial))).snd

theorem prescribedCoefficient_nonzero (p : Frontier) : prescribedCoefficient G D' p≠0 := by
  let _ := D'.disk_linear
  let L := D'.diskCoordinates.linearEquivAt ℝ (frontierBase p)
    (by rw [D'.disk_baseSet]; trivial)
  have hv : L (Submodule.Quotient.mk (transportedPrescribedLift B B' theta p))=
      prescribedCoefficient G D' p :=
    D'.diskCoordinates.linearEquivAt_apply (R:=ℝ) _ _ _
  intro hz
  apply G.new_quotient_nonzero p
  apply L.injective
  exact hv.trans (hz.trans (map_zero L).symm)

/-- A genuine uniform positive margin of the ORIGINAL prescribed class;
no lower-bound or positivity-success field is a caller input. -/
theorem prescribedCoefficient_uniform_margin :
    ∃ δ : ℝ,0<δ ∧ ∀ p : Frontier,2*δ≤‖prescribedCoefficient G D' p‖ := by
  letI : CompactSpace Frontier := isCompact_iff_compactSpace.mp physicalFrontier_compact
  have hn : Continuous (fun p : Frontier=>‖prescribedCoefficient G D' p‖) :=
    (prescribedCoefficient_continuous G D').norm
  obtain ⟨p,_hp,hmin⟩ := isCompact_univ.exists_isMinOn
    (show (univ : Set Frontier).Nonempty from ⟨lowerFrontier 0,mem_univ _⟩) hn.continuousOn
  refine ⟨‖prescribedCoefficient G D' p‖/2,half_pos (norm_pos_iff.mpr (prescribedCoefficient_nonzero G D' p)),?_⟩
  intro q
  have hm : ‖prescribedCoefficient G D' p‖≤‖prescribedCoefficient G D' q‖ := hmin (mem_univ q)
  linarith
end Poincare4D.ActualSmoothPrescribedBoundaryGerm
