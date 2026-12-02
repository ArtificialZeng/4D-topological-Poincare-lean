import B7ArbitraryDetectorBoundary
import B7OneKinkWinding

/-! The finite signed detector on the exact original child's root exterior, and
its value on the surviving marked circle. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.B7ArbitraryDetector

open B7ChildOutgoing
open B7ChildRootCore (markInBlock markedNormal markedMeridianClass)
open FiniteBranchingPlumbingTower (LevelTree PortIndex rootVertex)
open DifferentialGeometry.Topology (loopCircle)
open PlacementContractR3 (GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)
open GlobalSelfPlumbing (normalRadius)
open GlobalPlumbingPushOff (NormalDisk)
open FramingInvariant (PuncturedDisk rotatedNormal rotatedNormal_coe positivePoint)
open ActualReembeddingContract (positiveBoundary)
open PreferredFramingTraceObligation (positiveNormal meridianMap)
open FiniteOuterTorusTwist (phaseCoordinate)

private theorem norm_rimNormal (θ : loopCircle) :
    ‖(rotatedNormal normalRadius 1 positiveNormal θ).val.val‖ = normalRadius := by
  rw [rotatedNormal_coe,zpow_one,norm_mul,Circle.norm_coe,one_mul]
  norm_num [positiveNormal,positivePoint,abs_of_pos (show 0 < normalRadius by norm_num [normalRadius])]

theorem radial_at_full_radius {n : ℕ} (s : Fin n → Bool) (θ : loopCircle) :
    readRawBoundary s (blockFiber s (rotatedNormal normalRadius 1 positiveNormal θ)) =
      meridianMap s θ := by
  apply Subtype.ext
  apply Subtype.ext
  rw [readRawBoundary_of_positive]
  · rfl
  · change FiniteKinkPlumbing.outerMark s
      ((FiniteOuterCoordinates.circleCoordinate n).symm 0,
        (rotatedNormal normalRadius 1 positiveNormal θ).val) ∈ positiveBoundary s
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

def blockDetector {n : ℕ} (s : Fin n → Bool) : C(BlockExterior s,loopCircle) :=
  (angleDetector s).comp (readRawBoundary s)

theorem blockDetector_winding {n : ℕ} (s : Fin n → Bool) :
    winding ((blockDetector s).comp ((blockFiber s).comp (rotatedNormal normalRadius 1 markedNormal))) = 1 := by
  let g := (blockDetector s).comp (blockFiber s)
  have hh : ((blockDetector s).comp ((blockFiber s).comp (rotatedNormal normalRadius 1 markedNormal))).Homotopic
      (ContinuousMap.id loopCircle) := by
    refine ⟨⟨g.comp radialRotation,?_,?_⟩⟩
    · intro θ
      exact congrArg g (radialRotation_zero θ)
    · intro θ
      change angleDetector s (readRawBoundary s (blockFiber s (radialRotation (1,θ)))) = θ
      rw [radialRotation_one,radial_at_full_radius,angleDetector_meridian]
  exact (winding_homotopic_eq hh).trans winding_id

variable {Q : LevelTree} (a : PortIndex Q 0)
local notation "T" => B7A.tree Q a
local notation "sign" => (T).sign 0 (rootVertex T)

def readBlockExterior : C(↥(rootExterior T),BlockExterior sign) := by
  let r := readRootBlock a
  have h (x : ↥(rootExterior T)) : r x ∈ (range (FiniteKinkCore.coreDisk sign))ᶜ := by
    obtain ⟨p,hp⟩ := x.property.1
    have hr : r x = p := readRootBlock_eq a x p hp.symm
    intro hx
    obtain ⟨z,hz⟩ := hx
    exact x.property.2 ⟨z, (congrArg (rootBlock T) (hz.trans hr)).trans hp⟩
  exact ⟨fun x => ⟨r x,h x⟩,r.continuous.subtype_mk h⟩

theorem readBlockExterior_mark :
    (readBlockExterior a).comp (markedCircleAtRoot a) =
      (blockFiber sign).comp (rotatedNormal normalRadius 1 markedNormal) := by
  apply ContinuousMap.ext
  intro θ
  apply Subtype.ext
  let z := (rotatedNormal normalRadius 1 markedNormal θ).val
  exact (readRootBlock_eq a (markedCircleAtRoot a θ) (markInBlock a z) rfl).trans
    (corrected_zeroPhase sign z)

def rootDetector : C(↥(rootExterior T),loopCircle) := (blockDetector sign).comp (readBlockExterior a)

theorem rootDetector_winding :
    winding ((rootDetector a).comp (markedCircleAtRoot a)) = 1 := by
  change winding ((blockDetector sign).comp ((readBlockExterior a).comp (markedCircleAtRoot a))) = 1
  rw [readBlockExterior_mark]
  exact blockDetector_winding sign

theorem rootCandidate_of_multipleKinks (_ : 1 < (T).kinkCount 0 (rootVertex T)) :
    ∃ f : C(↥(rootExterior T),loopCircle), winding (f.comp (markedCircleAtRoot a)) = 1 :=
  ⟨rootDetector a,rootDetector_winding a⟩

theorem markedMeridian_nontrivial (G : GeometricTower Q 3) (pin : BlockPin G) :
    markedMeridianClass G pin a ≠ 1 := by
  apply markedMeridian_detected_by_root_winding a G pin (rootDetector a)
  rw [rootDetector_winding]
  norm_num

theorem compareRight_not_bijective (G : GeometricTower Q 3) (pin : BlockPin G)
    (h41 : theorem41Strong) (L : Set (PortIndex Q 0)) :
    ¬ Function.Bijective (B7RestrictedPort.compareRight h41 G pin L a) := by
  apply compareRight_obstructed_by_winding a G pin h41 L (normalizedCandidate a (rootDetector a))
  · rw [normalized_incoming_winding,rootDetector_winding]
    norm_num
  · exact normalized_outgoing_zero a (rootDetector a)

end Poincare4D.B7ArbitraryDetector
