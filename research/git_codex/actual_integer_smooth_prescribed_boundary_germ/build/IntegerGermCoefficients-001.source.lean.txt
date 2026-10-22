import IntegerGermGeometry

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualIntegerSmoothPrescribedBoundaryGerm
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


open ActualPrescribedFramingConsumerSpec ActualIntegerGlobalInsertionSpec

open ActualIntegerPrescribedSection ActualZeroFramingNextSpec

open ActualIntegerSmoothGermNextSpec ActualSmoothPrescribedBoundaryGerm
open ActualMiddleGermNextSpec ActualSmoothNormalTrivialization ActualSmoothNormalQuotientBundle
set_option linter.style.haveILetI false

variable {B : ProtectedGenericDisk W.collar F N} {B' : InsertedDisk (X:=X)}
  {theta : WholeBoundarySection B} {room : NativeRoom A E W F N B}
  {τ ε : ℝ} {m : ℤ} {U : Set X} {V : Set ActualBoundaryTwistStrip.Plane}
variable (G : IntegerGermGeometry B B' theta room τ ε m U V)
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
/-- Produce actual global continuous complex coefficients equal to the
original prescribed class on the WHOLE physical Frontier. Zero off Frontier
is allowed; no extension-success or nonzero-extension input is accepted. -/
theorem prescribedCoefficient_continuous_extension :
    ∃ f : C(ℂ,ℂ),∀ p : Frontier,f (frontierBase p)=prescribedCoefficient G D' p := by
  let a : C(Frontier,ℝ) := ⟨fun p=>(prescribedCoefficient G D' p).re,
    Complex.continuous_re.comp (prescribedCoefficient_continuous G D')⟩
  let b : C(Frontier,ℝ) := ⟨fun p=>(prescribedCoefficient G D' p).im,
    Complex.continuous_im.comp (prescribedCoefficient_continuous G D')⟩
  obtain ⟨fr,hr⟩ := a.exists_extension frontierBase_isClosedEmbedding
  obtain ⟨fi,hi⟩ := b.exists_extension frontierBase_isClosedEmbedding
  let f : C(ℂ,ℂ) := ⟨fun z=>(fr z:ℂ)+(fi z:ℂ)*Complex.I,
    (Complex.continuous_ofReal.comp fr.continuous).add
      ((Complex.continuous_ofReal.comp fi.continuous).mul continuous_const)⟩
  refine ⟨f,?_⟩
  intro p
  have hfr : fr (frontierBase p)=(prescribedCoefficient G D' p).re := ContinuousMap.congr_fun hr p
  have hfi : fi (frontierBase p)=(prescribedCoefficient G D' p).im := ContinuousMap.congr_fun hi p
  apply Complex.ext <;> simp [f,hfr,hfi]
/-- SAME arbitrary integer section coordinates, by coordinate restriction only. -/
theorem originalCoefficient_disk_value (u : ∀ z : ℂ,TangentSpace JFour (B'.beta z)) (z : complexLens) :
    originalCoefficient D'.coordinates u z=(D'.diskCoordinates ⟨z,Submodule.Quotient.mk (u z)⟩).2 := by
  rw [D'.coordinate_restrict,globalTrivialization_apply]
  exact originalCoefficient_on_room D'.coordinates u ⟨z,D'.coordinates.room.contains z.property⟩

theorem zero_anchor_coefficient (side : Bool) (t : unitInterval) (ht : (t:ℝ)≤endpointRoom E/8) :
    originalCoefficient D'.coordinates (zeroSourceField E B'.beta)
      (frontierBase (physicalEdge side t))=prescribedCoefficient G D' (physicalEdge side t) := by
  obtain ⟨q,hq,hv⟩ := prescribed_zero_anchor G side t ht
  obtain ⟨_hp,hi⟩ := zero_anchor_source_inverse side t ht q hq
  rw [originalCoefficient_disk_value G D']
  have hi' : sourceCornerHomeoZero.symm (planeCoordinates (frontierBase (physicalEdge side t)).val)=
      cornerAxis side q := by
    simpa only [frontierBase,planeCoordinates.apply_symm_apply] using hi
  have hvec : zeroSourceField E B'.beta (frontierBase (physicalEdge side t))=
      transportedPrescribedLift B B' theta (physicalEdge side t) := by
    unfold zeroSourceField
    rw [hi']
    exact hv.symm
  rw [hvec]
  rfl

theorem one_anchor_coefficient (side : Bool) (t : unitInterval) (ht : 1-endpointRoom E/8≤(t:ℝ)) :
    originalCoefficient D'.coordinates (oneSourceField E B'.beta)
      (frontierBase (physicalEdge side t))=prescribedCoefficient G D' (physicalEdge side t) := by
  obtain ⟨q,hq,hv⟩ := prescribed_one_anchor G side t ht
  obtain ⟨_hp,hi⟩ := one_anchor_source_inverse side t ht q hq
  rw [originalCoefficient_disk_value G D']
  have hi' : sourceCornerHomeoOne.symm (planeCoordinates (frontierBase (physicalEdge side t)).val)=
      cornerAxis side q := by
    simpa only [frontierBase,planeCoordinates.apply_symm_apply] using hi
  have hvec : oneSourceField E B'.beta (frontierBase (physicalEdge side t))=
      transportedPrescribedLift B B' theta (physicalEdge side t) := by
    unfold oneSourceField
    rw [hi']
    exact hv.symm
  rw [hvec]
  rfl

end Poincare4D.ActualIntegerSmoothPrescribedBoundaryGerm
