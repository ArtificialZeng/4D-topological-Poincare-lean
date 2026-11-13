import EdgeCalibrationSpecialization
import EdgeCalibrationCorrected
import EdgeCalibrationTwist

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
namespace Poincare4D.EdgeCalibration
open PlacementContract FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open GlobalSelfPlumbing FramingInvariant DifferentialGeometry.Topology

def expected_erase_relation : Prop :=
  ∀ (s σ : Fin 1 → Bool) (x y : NativeSource (oneData s σ))
    (h : nativeRelation (oneData s σ) x y),
  oneRelation s σ (eraseSource s σ x) (eraseSource s σ y)

def expected_unerase_relation : Prop :=
  ∀ (s σ : Fin 1 → Bool) (x y : OneSource s)
    (h : oneRelation s σ x y),
  nativeRelation (oneData s σ) ((eraseSource s σ).symm x) ((eraseSource s σ).symm y)

def expected_eraseQuotient_parent : Prop :=
  ∀ (s σ : Fin 1 → Bool) (x : Block s),
  eraseQuotient s σ (Quot.mk _ (Sum.inl x)) = Quot.mk _ (Sum.inl x)

def expected_calibrated_of_native : Prop :=
  ∀ (s σ : Fin 1 → Bool) (h : NativeCalibrated (oneData s σ)),
  Calibrated s σ

def expected_native_of_calibration : Prop :=
  ∀ (T : LevelTree) (d : ℕ) (v : Vertex T d)
    (Z : ZeroFramingCalibration T),
  NativeCalibrated (nodeData T d v)

def expected_specialization_holds : Prop :=
  specializationStatement

def expected_normalization_holds : Prop :=
  normalizationStatement

def expected_calibration_at_one_one_node : Prop :=
  ∀ (T : LevelTree) (d : ℕ) (v : Vertex T d)
    (Z : ZeroFramingCalibration T) (hn : T.kinkCount d v = 1)
    (hc : ∀ k, childCount T d ⟨v,k⟩ = 1),
  ∃ s σ : Fin 1 → Bool, nodeData T d v = oneData s σ ∧ Calibrated s σ

def expected_unary_nodeData : Prop :=
  ∀ (s σ : Fin 1 → Bool),
  nodeData (unaryTree s σ) 0 (rootVertex (unaryTree s σ)) = oneData s σ

def expected_target_of_all_calibrations : Prop :=
  ∀ (h : ∀ T : LevelTree, Nonempty (ZeroFramingCalibration T)),
  edgeCalibrationOneOneTarget

def expected_correctedEvaluation_continuous : Prop :=
  ∀ (s : Fin 1 → Bool),
  Continuous (correctedEvaluation s)

def expected_correctedEvaluation_relation : Prop :=
  ∀ (s : Fin 1 → Bool) (x y : OneSource s)
    (h : correctedRelation s x y),
  correctedEvaluation s x = correctedEvaluation s y

def expected_correctedDescend_continuous : Prop :=
  ∀ (s : Fin 1 → Bool),
  Continuous (correctedDescend s)

def expected_correctedDescend_surjective : Prop :=
  ∀ (s : Fin 1 → Bool),
  Function.Surjective (correctedDescend s)

def expected_corrected_mixed : Prop :=
  ∀ (s : Fin 1 → Bool) (p : Block s) (x : Handle 1)
    (h : block s p = cap s 0 1 x),
  Quot.mk (correctedRelation s) (Sum.inl p) = Quot.mk _ (Sum.inr x)

def expected_correctedDescend_injective : Prop :=
  ∀ (s : Fin 1 → Bool),
  Function.Injective (correctedDescend s)

def expected_correctedHomeomorph_outer : Prop :=
  ∀ (s : Fin 1 → Bool) (a : FiniteKinkPorts.OuterTorus 1),
  correctedHomeomorph s (correctedParentMark s a) = standardMark 1 a

def expected_edgeCalibrationOneOneCorrected_holds : Prop :=
  edgeCalibrationOneOneCorrectedTarget

def expected_rawFromComparison_holds : Prop :=
  rawFromComparisonStatement

def expected_oneKinkCorrection_holds : Prop :=
  oneKinkCorrectionStatement

def expected_oneKinkCorrectionNonzero_holds : Prop :=
  oneKinkCorrectionNonzeroStatement

def expected_normalLoopObstruction_holds : Prop :=
  normalLoopObstructionStatement

def expected_normalWinding_refl : Prop :=
  ∀ {r : ℝ} (w : PuncturedDisk r),
  normalWinding (Path.refl w) = 0

def expected_diskExtensionObstruction_holds : Prop :=
  diskExtensionObstructionStatement

end Poincare4D.EdgeCalibration
