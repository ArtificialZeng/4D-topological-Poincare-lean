import InsertedIntegerTarget
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualInsertedPrescribedInteger
open ActualTwistedWholePrescribedSection ActualNativeTwistFitting
open ActualWholeBoundaryInteger ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming ActualWhitneyCircle
open ActualWholeWhitneyBoundarySection ActualImmersionNormalFrame ActualNormalQuotientBundle
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge
open SameRichCollarGenericDisk ActualLowerWhitneyRepresentative CanonicalSphereArcNormal
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualNativeTwistRoom
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ→CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set (ℝ×ℝ)}
  {B : ProtectedGenericDisk W.collar F N}


local notation "insInverse" => ActualGlobalBoundaryTwistInsertion.inverseSource
local notation "insSource" => ActualGlobalBoundaryTwistInsertion.sourceMap
local notation "insSupport" => ActualGlobalBoundaryTwistInsertion.sourceSupport
local notation "insReplacement" => ActualGlobalBoundaryTwistInsertion.replacement

/-- Argument order is deliberately explicit: predecessor epsilon/tau,
C4 tau/epsilon. These are the SAME literal original source coordinates. -/
theorem inverse_source_order (ε τ : ℝ) :
    ActualTwistedWholePrescribedSection.inverseSource ε τ=insInverse τ ε := rfl

theorem native_patch_order (room : NativeRoom A E W F N B) (ε τ : ℝ) (sg : Bool) :
    ActualTwistedPrescribedLowerSection.nativePatch room ε τ sg=
      ActualNativeTwistFitting.nativePatch room τ ε sg := rfl

def unchangedSet (τ ε η : ℝ) : Set ℂ := (insInverse τ ε) ⁻¹' (insSupport η)ᶜ

def changedSet (τ ε η : ℝ) (D : Set ActualBoundaryTwistStrip.Plane) : Set ℂ :=
  (insInverse τ ε) ⁻¹' (D ∩ {q | -η/2<q.2})

theorem support_closed (η : ℝ) : IsClosed (insSupport η) :=
  (isCompact_Icc.prod isCompact_Icc).isClosed

theorem unchangedSet_open (τ ε η : ℝ) : IsOpen (unchangedSet τ ε η) :=
  (support_closed η).isOpen_compl.preimage
    (ActualGlobalBoundaryTwistInsertion.inverseSource_smooth τ ε).continuous

theorem changedSet_open (τ ε η : ℝ) {D : Set ActualBoundaryTwistStrip.Plane}
    (hD : IsOpen D) : IsOpen (changedSet τ ε η D) :=
  (hD.inter (isOpen_lt continuous_const continuous_snd)).preimage
    (ActualGlobalBoundaryTwistInsertion.inverseSource_smooth τ ε).continuous

theorem unchanged_open_formula (room : NativeRoom A E W F N B) {τ ε η : ℝ}
    {V D : Set ActualBoundaryTwistStrip.Plane} (he : 0<ε) (hη : 0<η)
    (hg : originalGermLaws room τ ε V) (hDV : D⊆V) (sg : Bool) :
    EqOn (insReplacement room τ ε η D sg) B.beta (unchangedSet τ ε η) := by
  intro z hz
  exact ActualGlobalBoundaryTwistInsertion.replacement_old room he hη hg hDV sg z hz

theorem changed_open_formula (room : NativeRoom A E W F N B) {τ ε η : ℝ}
    {D : Set ActualBoundaryTwistStrip.Plane} (hη : 0<η) (sg : Bool) :
    EqOn (insReplacement room τ ε η D sg)
      (ActualTwistedPrescribedLowerSection.nativePatch room ε τ sg ∘
        ActualTwistedWholePrescribedSection.inverseSource ε τ) (changedSet τ ε η D) := by
  intro z hz
  rw [ActualGlobalBoundaryTwistInsertion.replacement_local room sg hz.1]
  rw [ActualGlobalBoundaryTwistInsertion.cutPatch,
    ActualGlobalBoundaryTwistInsertion.negativeCutoff_one hη hz.2.le]
  simp only [one_smul,add_sub_cancel]
  rfl

theorem changed_open_source (room : NativeRoom A E W F N B) {τ ε η : ℝ}
    {U : Set X} {V D : Set ActualBoundaryTwistStrip.Plane}
    (hf : fittingData room U τ ε V) (hDV : D⊆V) (sg : Bool) :
    ∀ z∈changedSet τ ε η D,ActualTwistedWholePrescribedSection.inverseSource ε τ z∈
      ActualTwistedPrescribedLowerSection.patchSource room ε τ sg := by
  intro z hz
  exact (hf.2.2.2.2.1 _ (hDV hz.1)).2 sg

end Poincare4D.ActualInsertedPrescribedInteger
