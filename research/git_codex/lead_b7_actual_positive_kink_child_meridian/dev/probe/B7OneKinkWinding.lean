import B7NormalizeChildWinding
import ActualMeridianDetector
import StageNegativeCorner
import Lean

/-! Pull the exact one-kink boundary detector back along the original positive rays. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.B7ChildOutgoing

open FiniteBranchingPlumbingTower (LevelTree PortIndex rootVertex)
open DifferentialGeometry.Topology (loopCircle)
open PlacementContractR3 (GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)
open GlobalSelfPlumbing (normalRadius)
open GlobalPlumbingPushOff (NormalDisk)
open B7ChildRootCore (markInBlock markedNormal markedMeridianClass)
open FramingInvariant (PuncturedDisk rotatedNormal rotatedNormal_coe positivePoint)
open ActualReembeddingContract (PositiveBoundary positiveBoundary)
open ActualLowSpinePi1Proof (rayHomeo rayHomeo_one oneTime)
open PreferredFramingTraceObligation (oneSign positiveNormal basedDetectorAngle
  basedDetectorAngle_meridianMap meridianMap phaseCoordinate_zero outerPunctured_original)
open FiniteCorrectedOuterMark (correctedMark markingTwist_base markingTwist_normal_parameter)
open FiniteOuterTorusTwist (phaseCoordinate)

abbrev BlockExterior {n : ℕ} (s : Fin n → Bool) := ↥((range (FiniteKinkCore.coreDisk s))ᶜ)

def toRawBoundary {n : ℕ} (s : Fin n → Bool) :
    C(PositiveBoundary s, PreferredFramingTraceObligation.Exterior s) := by
  have hb (x : PositiveBoundary s) : x.val ∈ FiniteKinkBoundary.boundarySet s :=
    closure_minimal sdiff_subset (FiniteKinkBoundary.isClosed_boundarySet s) x.property
  have hc (x : PositiveBoundary s) :
      (⟨x.val,hb x⟩ : ActualFiniteRawBoundaryFilling.RawBoundary s) ∉
        PreferredFramingTraceObligation.outerCoreSet s := by
    rintro ⟨θ,hθ⟩
    have hh := (rayHomeo s (x,oneTime)).property
    rw [rayHomeo_one] at hh
    have h := congrArg Subtype.val hθ
    rw [ActualFiniteRawBoundaryFilling.boundaryCore_original] at h
    let z := (FiniteOuterCoordinates.circleCoordinate n).symm θ
    exact hh ⟨⟨z.val,sphere_subset_closedBall z.property⟩,
      (FiniteKinkCore.core_outerCircle s z).trans h⟩
  exact ⟨fun x => ⟨⟨x.val,hb x⟩,hc x⟩,(continuous_subtype_val.subtype_mk hb).subtype_mk hc⟩

def readRawBoundary {n : ℕ} (s : Fin n → Bool) :
    C(BlockExterior s, PreferredFramingTraceObligation.Exterior s) :=
  (toRawBoundary s).comp ⟨fun x => ((rayHomeo s).symm x).1,
    continuous_fst.comp (rayHomeo s).symm.continuous⟩

theorem readRawBoundary_of_positive {n : ℕ} (s : Fin n → Bool) (x : BlockExterior s)
    (hx : x.val ∈ positiveBoundary s) : ((readRawBoundary s x).val).val = x.val := by
  have h : rayHomeo s (⟨x.val,hx⟩,oneTime) = x :=
    Subtype.ext (rayHomeo_one s ⟨x.val,hx⟩)
  conv_lhs => rw [← h]
  change (((toRawBoundary s) ((rayHomeo s).symm (rayHomeo s (⟨x.val,hx⟩,oneTime))).1).val).val = x.val
  rw [Homeomorph.symm_apply_apply]
  rfl

theorem corrected_zeroPhase {n : ℕ} (s : Fin n → Bool) (w : NormalDisk) :
    correctedMark s ((FiniteOuterCoordinates.circleCoordinate n).symm 0,w) =
      FiniteKinkPlumbing.outerMark s ((FiniteOuterCoordinates.circleCoordinate n).symm 0,w) := by
  apply congrArg (FiniteKinkPlumbing.outerMark s)
  apply Prod.ext
  · exact markingTwist_base s _
  · apply Subtype.ext
    rw [markingTwist_normal_parameter,phaseCoordinate_zero,one_zpow,Circle.coe_one,one_mul]

def blockFiber {n : ℕ} (s : Fin n → Bool) : C(PuncturedDisk normalRadius,BlockExterior s) := by
  let z := (FiniteOuterCoordinates.circleCoordinate n).symm 0
  let f := fun w : PuncturedDisk normalRadius => FiniteKinkPlumbing.outerMark s (z,w.val)
  have h (w) : f w ∉ range (FiniteKinkCore.coreDisk s) := FinitePeripheralHomotopy.outerMark_not_mem_core s z w
  exact ⟨fun w => ⟨f w,h w⟩,
    ((FiniteKinkPlumbing.isClosedEmbedding_outerMark s).continuous.comp
      (continuous_const.prodMk continuous_subtype_val)).subtype_mk h⟩

private theorem norm_rimNormal (θ : loopCircle) :
    ‖(rotatedNormal normalRadius 1 positiveNormal θ).val.val‖ = normalRadius := by
  rw [rotatedNormal_coe,zpow_one,norm_mul,Circle.norm_coe,one_mul]
  norm_num [positiveNormal,positivePoint,abs_of_pos (show 0 < normalRadius by norm_num [normalRadius])]

theorem radial_at_full_radius (b : Bool) (θ : loopCircle) :
    readRawBoundary (oneSign b)
      (blockFiber (oneSign b) (rotatedNormal normalRadius 1 positiveNormal θ)) =
      meridianMap (oneSign b) θ := by
  apply Subtype.ext
  apply Subtype.ext
  rw [readRawBoundary_of_positive]
  · rfl
  · change FiniteKinkPlumbing.outerMark (oneSign b)
      ((FiniteOuterCoordinates.circleCoordinate 1).symm 0,
        (rotatedNormal normalRadius 1 positiveNormal θ).val) ∈ positiveBoundary (oneSign b)
    rw [← corrected_zeroPhase]
    exact (ActualStageNegativeCornerProof.block_rim_iff _ _).2 (norm_rimNormal θ)

private def radiusAt (t : unitInterval) : ℝ := (3 / 4 + (t : ℝ) / 4) * normalRadius

private def radialRotation : C(unitInterval × loopCircle,PuncturedDisk normalRadius) := by
  have hd : 0 < normalRadius := by norm_num [normalRadius]
  have hnorm (p : unitInterval × loopCircle) : 0 < radiusAt p.1 ∧ radiusAt p.1 ≤ normalRadius := by
    obtain ⟨h0,h1⟩ := p.1.property
    constructor
    · apply mul_pos _ hd
      linarith
    · exact mul_le_of_le_one_left hd.le (by linarith)
  let z := fun p : unitInterval × loopCircle => (phaseCoordinate p.2 : ℂ) * (radiusAt p.1 : ℂ)
  have hmod (p) : ‖z p‖ = radiusAt p.1 := by
    simp [z,Complex.norm_real,abs_of_pos (hnorm p).1]
  have hz : Continuous z :=
    (continuous_subtype_val.comp (phaseCoordinate.continuous.comp continuous_snd)).mul
      (Complex.continuous_ofReal.comp
        ((continuous_const.add ((continuous_subtype_val.comp continuous_fst).div_const _)).mul continuous_const))
  have hb (p : unitInterval × loopCircle) : z p ∈ closedBall (0 : ℂ) normalRadius := by
    rw [mem_closedBall,dist_zero_right,hmod]
    exact (hnorm p).2
  have hne (p : unitInterval × loopCircle) : (⟨z p,hb p⟩ : NormalDisk).val ≠ 0 := by
    change z p ≠ 0
    exact norm_ne_zero_iff.mp (by rw [hmod]; exact (hnorm p).1.ne')
  exact ⟨fun p => ⟨⟨z p,hb p⟩,hne p⟩,(hz.subtype_mk hb).subtype_mk hne⟩

private theorem radialRotation_zero (θ : loopCircle) :
    radialRotation (0,θ) = rotatedNormal normalRadius 1 markedNormal θ := by
  apply Subtype.ext
  apply Subtype.ext
  rw [rotatedNormal_coe,zpow_one]
  change (phaseCoordinate θ : ℂ) * (radiusAt 0 : ℂ) =
    (phaseCoordinate θ : ℂ) * ((3 / 4 * normalRadius : ℝ) : ℂ)
  norm_num [radiusAt]

private theorem radialRotation_one (θ : loopCircle) :
    radialRotation (1,θ) = rotatedNormal normalRadius 1 positiveNormal θ := by
  apply Subtype.ext
  apply Subtype.ext
  rw [rotatedNormal_coe,zpow_one]
  change (phaseCoordinate θ : ℂ) * (radiusAt 1 : ℂ) = (phaseCoordinate θ : ℂ) * (normalRadius : ℂ)
  norm_num [radiusAt]

theorem block_winding_of_oneSign (b : Bool) :
    ∃ f : C(BlockExterior (oneSign b),loopCircle),
      winding (f.comp ((blockFiber (oneSign b)).comp (rotatedNormal normalRadius 1 markedNormal))) = 1 := by
  let f := (basedDetectorAngle b).comp (readRawBoundary (oneSign b))
  let g := f.comp (blockFiber (oneSign b))
  refine ⟨f,?_⟩
  have hh : (f.comp ((blockFiber (oneSign b)).comp (rotatedNormal normalRadius 1 markedNormal))).Homotopic
      (ContinuousMap.id loopCircle) := by
    refine ⟨⟨g.comp radialRotation,?_,?_⟩⟩
    · intro θ
      exact congrArg g (radialRotation_zero θ)
    · intro θ
      change basedDetectorAngle b (readRawBoundary (oneSign b)
        (blockFiber (oneSign b) (radialRotation (1,θ)))) = θ
      rw [radialRotation_one,radial_at_full_radius,basedDetectorAngle_meridianMap]
  exact (winding_homotopic_eq hh).trans winding_id

theorem block_winding_of_count_one {n : ℕ} (s : Fin n → Bool) (hk : n = 1) :
    ∃ f : C(BlockExterior s,loopCircle),
      winding (f.comp ((blockFiber s).comp (rotatedNormal normalRadius 1 markedNormal))) = 1 := by
  subst n
  let b := s 0
  have h : s = oneSign b := funext fun k => congrArg s (Fin.eq_zero k)
  rw [h]
  exact block_winding_of_oneSign b

variable {Q : LevelTree} (a : PortIndex Q 0)
local notation "T" => B7A.tree Q a
local notation "sign" => (T).sign 0 (rootVertex T)

private def blockHomeo : FiniteKinkPlumbing.Space sign ≃ₜ ↥(range (rootBlock T)) :=
  (SmoothStageLead.isEmbedding_blockIn T 2 0 (Nat.zero_le _) (rootVertex T)).toHomeomorph

private def blockRead : C(↥(rootExterior T),BlockExterior sign) := by
  let e := blockHomeo a
  let r : C(↥(rootExterior T),FiniteKinkPlumbing.Space sign) :=
    ⟨fun x => e.symm ⟨x.val,x.property.1⟩,e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have h (x : ↥(rootExterior T)) : r x ∈ (range (FiniteKinkCore.coreDisk sign))ᶜ := by
    rintro ⟨p,hp⟩
    apply x.property.2
    refine ⟨p,?_⟩
    change rootBlock T (FiniteKinkCore.coreDisk sign p) = x.val
    rw [hp]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x.val,x.property.1⟩)
  exact ⟨fun x => ⟨r x,h x⟩,r.continuous.subtype_mk h⟩

private theorem blockRead_mark :
    (blockRead a).comp (markedCircleAtRoot a) =
      (blockFiber sign).comp (rotatedNormal normalRadius 1 markedNormal) := by
  apply ContinuousMap.ext
  intro θ
  apply Subtype.ext
  let z := (rotatedNormal normalRadius 1 markedNormal θ).val
  have h : (⟨(markedCircleAtRoot a θ).val,(markedCircleAtRoot a θ).property.1⟩ :
      ↥(range (rootBlock T))) = blockHomeo a (markInBlock a z) := Subtype.ext rfl
  change (blockHomeo a).symm ⟨(markedCircleAtRoot a θ).val,(markedCircleAtRoot a θ).property.1⟩ =
    FiniteKinkPlumbing.outerMark sign ((FiniteOuterCoordinates.circleCoordinate _).symm 0,z)
  rw [h,Homeomorph.symm_apply_apply]
  exact corrected_zeroPhase sign z

theorem rootCandidate_of_oneKink (hk : (T).kinkCount 0 (rootVertex T) = 1) :
    ∃ f : C(↥(rootExterior T),loopCircle), winding (f.comp (markedCircleAtRoot a)) = 1 := by
  obtain ⟨f,hf⟩ := block_winding_of_count_one sign hk
  refine ⟨f.comp (blockRead a),?_⟩
  change winding (f.comp ((blockRead a).comp (markedCircleAtRoot a))) = 1
  rw [blockRead_mark]
  exact hf

theorem markedMeridian_nontrivial_of_oneKink (G : GeometricTower Q 3) (pin : BlockPin G)
    (hk : (T).kinkCount 0 (rootVertex T) = 1) :
    markedMeridianClass G pin a ≠ 1 := by
  obtain ⟨f,hf⟩ := rootCandidate_of_oneKink a hk
  apply markedMeridian_detected_by_root_winding a G pin f
  rw [hf]
  norm_num

theorem compareRight_not_bijective_of_oneKink (G : GeometricTower Q 3) (pin : BlockPin G)
    (h41 : theorem41Strong) (L : Set (PortIndex Q 0)) (hk : (T).kinkCount 0 (rootVertex T) = 1) :
    ¬ Function.Bijective (B7RestrictedPort.compareRight h41 G pin L a) := by
  obtain ⟨f,hf⟩ := rootCandidate_of_oneKink a hk
  apply compareRight_obstructed_by_winding a G pin h41 L (normalizedCandidate a f)
  · rw [normalized_incoming_winding,hf]
    norm_num
  · exact normalized_outgoing_zero a f

end Poincare4D.B7ChildOutgoing

open Lean Elab Command
open Poincare4D Poincare4D.B7ChildOutgoing
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex rootVertex)
open Poincare4D.PlacementContractR3 (GeometricTower)
open Poincare4D.Thm51Rows34.R2 (BlockPin)
open Poincare4D.Row4Design (theorem41Strong)

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let roots := env.constants.map₂.toList.map Prod.fst |>.toArray
  unless roots.contains ``compareRight_not_bijective_of_oneKink do
    throwError "Current ownership read failed"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in roots do
    let some info := env.find? name | throwError "Missing owned constant {name}"
    if info.isAxiom || info.isUnsafe || info.isPartial ||
        (Lean.Compiler.getImplementedBy? env name).isSome then
      throwError "Unaccepted owned constant {name}"
    logInfo m!"OWNED_PASS {name} private={isPrivateName name}"
  -- Every owned constant is a root of this traversal, so the axiom and
  -- safety checks apply to each owned constant as well as their union.
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut pending := roots
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      let some info := env.find? name | throwError "Missing closure constant {name}"
      if info.isUnsafe || info.isPartial then
        throwError "Unsafe or partial closure constant {name}"
      if info.isAxiom then
        unless allowed.contains name do
          throwError "Nonstandard closure axiom {name}"
        axioms := axioms.insert name
      let values := match info with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | .recInfo v => v.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match info with
        | .inductInfo v => v.all ++ v.ctors
        | .ctorInfo v => [v.induct]
        | .recInfo v => v.all ++ v.rules.map RecursorRule.ctor
        | _ => []
      for dependency in structural do
        unless seen.contains dependency do
          pending := pending.push dependency
      for expression in values.push info.type do
        for dependency in expression.getUsedConstants do
          unless seen.contains dependency do
            pending := pending.push dependency
  for (name, moduleName) in #[
      (``PreferredFramingTraceObligation.basedDetectorAngle_meridianMap, `ActualMeridianDetector),
      (``ActualStageNegativeCornerProof.block_rim_iff, `StageNegativeCorner),
      (``ActualLowSpinePi1Proof.rayHomeo_one, `LowSpineCollar),
      (``B7ChildOutgoing.normalized_incoming_winding, `B7NormalizeChildWinding),
      (``B7ChildRootCore.markedBase_is_anchor, `B7ChildMarkedMeridian)] do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing supplier module {moduleName}"
    unless seen.contains name && (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
      throwError "Missing exact supplier {name} from {moduleName} in owned closure"
    logInfo m!"SUPPLIER_PASS {name} {moduleName}"
  unless allowed.all axioms.contains do
    throwError "Unexpected closure axiom set {axioms.toList}"
  logInfo m!"CLOSURE_PASS owned={roots.size} constants={seen.size} axioms={axioms.toList}"
  let contracts : Array (Name × TSyntax `term) := #[
    (``markedMeridian_nontrivial_of_oneKink, ← `(
      ∀ {Q : LevelTree} (a : PortIndex Q 0) (G : GeometricTower Q 3) (pin : BlockPin G),
        (B7A.tree Q a).kinkCount 0 (rootVertex (B7A.tree Q a)) = 1 →
          B7ChildRootCore.markedMeridianClass G pin a ≠ 1)),
    (``compareRight_not_bijective_of_oneKink, ← `(
      ∀ {Q : LevelTree} (a : PortIndex Q 0) (G : GeometricTower Q 3) (pin : BlockPin G)
         (h41 : theorem41Strong) (L : Set (PortIndex Q 0)),
        (B7A.tree Q a).kinkCount 0 (rootVertex (B7A.tree Q a)) = 1 →
          ¬ Function.Bijective (B7RestrictedPort.compareRight h41 G pin L a)))]
  let binderInfos := fun (type : Expr) => Id.run do
    let mut type := type
    let mut infos : Array BinderInfo := #[]
    while let .forallE _ _ body info := type.consumeMData do
      infos := infos.push info
      type := body
    return infos
  for (name, syntaxType) in contracts do
    let some info := env.find? name | throwError "Missing declaration {name}"
    let expected ← liftTermElabM do
      let type ← Term.elabType syntaxType
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars type
    unless info.levelParams.isEmpty && !expected.hasMVar && binderInfos info.type == binderInfos expected &&
        (← liftTermElabM <| Meta.isDefEq info.type expected) do
      throwError "Exact type mismatch for {name}:\nactual: {info.type}\nexpected: {expected}"
    logInfo m!"EXACT_TYPE_PASS {name}"

