import IntegerGenericity
import NativeCrossing
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualIntegerPostInsertionLedger
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


open ActualIntegerFrequencyTwistPatch ActualGlobalBoundaryTwistInsertion
open ActualOriginalDiskIsolation ActualImmersionSelfPairs ActualFiniteTripleExclusion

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


open ActualIntegerGlobalInsertionSpec
open CleanSphereArcs ActualWhitneyCircle SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries SignedWhitneyFillings

open ActualIntegerLedgerNextSpec ActualIntegerGlobalInsertion
open ActualTwistIncidenceLedger ActualGlobalPostInsertionLedger ActualPostInsertionSelfpairSpec
open ActualTwistInsertionDispatch ActualNativeSheetCrossing ActualSheetCrossingTransversalitySpec
theorem integer_old_baseline_first_sheet (room : NativeRoom A E W F N B) (m : ℤ) {U : Set X} {τ ε : ℝ}
    {V : Set ActualBoundaryTwistStrip.Plane} (hf : multiFittingLaws room U τ ε m V)
    (q : ActualBoundaryTwistStrip.Plane) (hq : q∈rectangle) :
    B.beta (sourceMap τ ε q)∈range (normalSlice O T a) ↔ q.2=0 := by
  have hb : nativeBaseline room τ ε q=B.beta (sourceMap τ ε q) := hf.2.2.2.1.2.1 (hf.2.2.1 hq)
  rw [←hb]
  change room.chart (affine τ ε (straightBaseline q))∈range (normalSlice O T a) ↔ _
  rw [room.sheet _ (hf.2.2.2.2.1 q (hf.2.2.1 hq)).1]
  simp [affine,straightBaseline,hf.1.ne']

theorem integer_source_added_iff {τ ε : ℝ} (he : 0<ε) (m : ℤ) (q : ActualBoundaryTwistStrip.Plane) :
    sourceMap τ ε q∈sourceMap τ ε '' addedSource m ↔ q∈addedSource m := by
  constructor
  · rintro ⟨p,hp,heq⟩
    exact ((sourceHomeomorph τ ε he).injective heq) ▸ hp
  · intro hq;exact mem_image_of_mem _ hq

theorem integer_whole_sheet_ledgers (room : NativeRoom A E W F N B) (m : ℤ) {U : Set X} {τ ε η : ℝ}
    {V D : Set ActualBoundaryTwistStrip.Plane} (hf : multiFittingLaws room U τ ε m V)
    (hOther : Disjoint U (range (normalSlice Q S b))) (hη : 0<η) (hDV : D⊆V) (hrect : rectangle⊆D) :
    (∀ z∈complexLens,
      (multiReplacement room τ ε η D m z∈range (normalSlice O T a) ↔
        B.beta z∈range (normalSlice O T a) ∨ z∈sourceMap τ ε '' addedSource m)) ∧
    (∀ z∈sourceMap τ ε '' addedSource m, B.beta z∉range (normalSlice O T a)) ∧
    (∀ z∈complexLens,
      (multiReplacement room τ ε η D m z∈range (normalSlice Q S b) ↔ B.beta z∈range (normalSlice Q S b))) := by
  refine ⟨?_,?_,?_⟩
  · intro z hz
    by_cases hr : z∈insertedRectangle τ ε
    · obtain ⟨q,hq,rfl⟩ := hr
      rw [integer_old_baseline_first_sheet room m hf q hq,integer_source_added_iff hf.1 m]
      exact multi_native_sheet_incidence room m hf hη hrect q hq
    · have hnz : z∉sourceMap τ ε '' addedSource m := by
        rintro ⟨q,hq,rfl⟩
        exact hr ⟨q,hq.1,rfl⟩
      rw [integer_replacement_outside_rectangle room m hf hη hf.2.2.2.1 hDV ⟨hz,hr⟩]
      simp only [hnz,or_false]
  · rintro z ⟨q,hq,rfl⟩
    rw [integer_old_baseline_first_sheet room m hf q hq.1]
    exact ne_of_gt hq.2.1
  · intro z hz
    by_cases hr : z∈insertedRectangle τ ε
    · obtain ⟨q,hq,rfl⟩ := hr
      have hnew : multiNative room τ ε m q∉range (normalSlice Q S b) :=
        fun h=>Set.disjoint_left.mp hOther ((hf.2.2.2.2.1 q (hf.2.2.1 hq)).2.2.2) h
      have hold : B.beta (sourceMap τ ε q)∉range (normalSlice Q S b) := by
        have hb : nativeBaseline room τ ε q=B.beta (sourceMap τ ε q) := hf.2.2.2.1.2.1 (hf.2.2.1 hq)
        rw [←hb]
        exact fun h=>Set.disjoint_left.mp hOther ((hf.2.2.2.2.1 q (hf.2.2.1 hq)).2.2.1) h
      rw [multi_replacement_rectangle room m hf.1 hη hrect q hq]
      simp only [hnew,hold]
    · rw [integer_replacement_outside_rectangle room m hf hη hf.2.2.2.1 hDV ⟨hz,hr⟩]

theorem integerPostInsertionLedger_holds (room : NativeRoom A E W F N B) (m : ℤ) {U : Set X} {τ ε η : ℝ}
    {V D Vg : Set ActualBoundaryTwistStrip.Plane} (hf : multiFittingLaws room U τ ε m V)
    (hil : multiInsertionLaws room U τ ε η m V D Vg)
    (hdis : Disjoint U (B.beta '' (complexLens \ sourcePatch room.delta)))
    (hOther : Disjoint U (range (normalSlice Q S b))) :
    integerPostInsertionLedger room τ ε m (multiReplacement room τ ε η D m) := by
  have hg := hf.2.2.2.1
  have hη := hil.1
  have hparams : rectangle⊆D ∧ D⊆V := by
    rcases hil with ⟨_,_,hr,_,hDV,_⟩;exact ⟨hr,hDV⟩
  have hr := hparams.1
  have hDV := hparams.2
  have hgen := integer_replacement_genericity room m hf hg hdis hη hDV hr
  have hsheet := integer_whole_sheet_ledgers room m hf hOther hη hDV hr
  refine ⟨integer_old_pair_endpoints_outside room m hf hg hdis,
    integer_replacement_outside_rectangle room m hf hη hg hDV,?_,
    integer_replacement_selfPairs room m hf hg hdis hη hDV hr,
    integer_replacement_old_pair_germs room m hf hg hdis hη hDV,
    hgen.1,hgen.2.1,hgen.2.2.1,hgen.2.2.2,hsheet.1,hsheet.2.1,hsheet.2.2⟩
  intro q hq z hz
  rw [multi_replacement_rectangle room m hf.1 hη hr q hq]
  exact integer_same_fitting_collision room m hf hdis q hq z hz
#print axioms integerPostInsertionLedger_holds
end Poincare4D.ActualIntegerPostInsertionLedger
