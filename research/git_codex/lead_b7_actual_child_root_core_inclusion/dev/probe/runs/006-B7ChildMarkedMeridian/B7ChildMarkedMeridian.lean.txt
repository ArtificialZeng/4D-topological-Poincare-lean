import B7ChildRootCoreGeometry
import Mathlib.Analysis.Convex.Contractible

/-! The original root marking supplies a normal meridian and its filling in the full branch. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.B7ChildRootCore

open FiniteBranchingPlumbingTower (LevelTree PortIndex rootVertex)
open PlacementContractR3 (GeometricTower Stage RootTorus rootMark)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong branchSet)
open B7RestrictedPort (oldChildCoreComplement childExteriorAnchor)
open B7RestrictedRoof (coverInput annularAnchor)
open B7RoofCover (seam seam_delta_pos)
open SmoothStageLead (SeamIndex)
open GlobalSelfPlumbing (normalRadius)
open GlobalPlumbingPushOff (NormalDisk)
open FramingInvariant (PuncturedDisk positivePoint normalRotationLoop)
open DifferentialGeometry.Topology (loopCircle)

variable {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G) (a : PortIndex Q 0)

local notation "T" => B7A.tree Q a
local notation "K" => oldChildCoreComplement G pin a
local notation "B" => branchSet Q 2 a
local notation "s" => ChildSign Q a
local notation "Cₐ" => (coverInput G pin).collar a
local notation "δ" => (seam Q a).val.delta
local notation "rₐ" => ((3 / 4 : ℝ) * normalRadius)

def markedNormal : PuncturedDisk normalRadius :=
  positivePoint normalRadius rₐ (by norm_num [normalRadius]) (by norm_num [normalRadius])

def markParameter (Q : LevelTree) (a : PortIndex Q 0) (w : NormalDisk) :
    RootTorus (B7A.tree Q a) :=
  ((FiniteOuterCoordinates.circleCoordinate _).symm (0 : loopCircle),w)

def markInBlock : C(NormalDisk,FiniteKinkPlumbing.Space s) :=
  ⟨fun w => FiniteCorrectedOuterMark.correctedMark s (markParameter Q a w),
    (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark s).continuous.comp
      (continuous_const.prodMk continuous_id)⟩

theorem markInBlock_off (w : PuncturedDisk normalRadius) :
    markInBlock a w.val ∉ range (FiniteKinkCore.coreDisk s) := by
  let p := markParameter Q a w.val
  let q := FiniteCorrectedOuterMark.markingTwist s p
  have hq : (q.2 : ℂ) ≠ 0 := by
    intro hz
    have he := FiniteCorrectedOuterMark.markingTwist_norm s p
    change ‖(q.2 : ℂ)‖ = ‖(w.val : ℂ)‖ at he
    rw [hz, norm_zero] at he
    exact w.property (norm_eq_zero.mp he.symm)
  exact FinitePeripheralHomotopy.outerMark_not_mem_core s q.1 ⟨q.2,hq⟩

def normalMarkInComplement : C(PuncturedDisk normalRadius,↥K) :=
  (blockIntoComplement G pin a).comp
    ⟨fun w => ⟨markInBlock a w.val,markInBlock_off a w⟩,
      ((markInBlock a).continuous.comp continuous_subtype_val).subtype_mk _⟩

def normalMarkInBranch : C(NormalDisk,↥B) :=
  (blockIntoBranch a).comp (markInBlock a)

def oldCoreInclusion : C(↥K,↥B) := ContinuousMap.inclusion sdiff_subset

theorem normalMarkInComplement_read (w : PuncturedDisk normalRadius) :
    (normalMarkInComplement G pin a w).val =
      B7A.into Q a 2 (rootMark T 2 (markParameter Q a w.val)) :=
  (originalRootMark_read a _).symm

theorem originalSeam_mark_read (w : NormalDisk) :
    (seam Q a).val.childMark ((FiniteOuterCoordinates.circleCoordinate _).symm (0 : loopCircle),w) =
      B7A.into Q a 2 (rootMark T 2 (markParameter Q a w)) := by
  let s' : SeamIndex Q 3 := ⟨0,by decide,B7A.vertex Q a 0 (rootVertex T)⟩
  have he : s' = (seam Q a).val := by
    change (⟨0,_,B7A.vertex Q a 0 (rootVertex T)⟩ : SeamIndex Q 3) =
      ⟨0,_,(Q.children 0).symm a⟩
    rw [B7A.root_vertex]
  exact (congrArg (fun r : SeamIndex Q 3 =>
    r.childMark ((FiniteOuterCoordinates.circleCoordinate _).symm (0 : loopCircle),w)) he).symm.trans
      (originalRootMark_read a _).symm

variable (h41 : theorem41Strong)

theorem annularAnchor_originalMark :
    (annularAnchor h41 G pin a).val =
      B7A.into Q a 2 (rootMark T 2 (markParameter Q a markedNormal.val)) := by
  let z : ℂ := ↑((3 / 4 : ℝ) * δ)
  have hd : 0 < δ := seam_delta_pos (coverInput G pin) a
  have hz : ‖z‖ ≤ δ := by
    change ‖(((3 / 4 : ℝ) * δ : ℝ) : ℂ)‖ ≤ δ
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    linarith
  have hq := B7Parent.zeroCoord_mem_model Cₐ (t := 0) (z := z)
    (hz.trans_lt (lt_add_of_pos_right _ (Cₐ).ε_pos))
  obtain ⟨p,hphase,hnormal,he⟩ := (Cₐ).seam ((0 : ℝ),z) hq (Complex.ofReal_im 0) hz
  have hp : p = ((FiniteOuterCoordinates.circleCoordinate _).symm (0 : loopCircle),markedNormal.val) := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simpa using hphase
    · change (p.2 : ℂ) = ((rₐ : ℝ) : ℂ)
      rw [hnormal]
      change (normalRadius / δ) • z = ((rₐ : ℝ) : ℂ)
      have hscale : (normalRadius / δ) * ((3 / 4 : ℝ) * δ) = rₐ := by
        field_simp [hd.ne']
      simpa only [z, Complex.real_smul, ← Complex.ofReal_mul] using
        congrArg (fun x : ℝ => (x : ℂ)) hscale
  change B7Parent.zeroRead Cₐ (0,z) = _
  exact he.trans ((congrArg (seam Q a).val.childMark hp).trans (originalSeam_mark_read a markedNormal.val))

def markedBase : ↥K := normalMarkInComplement G pin a markedNormal

theorem markedBase_is_anchor (h : B7WholeExterior.childExterior h41 G pin a ⊆ K) :
    markedBase G pin a = Set.inclusion h (childExteriorAnchor h41 G pin a) := by
  apply Subtype.ext
  exact (normalMarkInComplement_read G pin a markedNormal).trans
    (annularAnchor_originalMark G pin a h41).symm

def markedMeridian : Path (markedBase G pin a) (markedBase G pin a) :=
  (normalRotationLoop normalRadius 1 markedNormal).map (normalMarkInComplement G pin a).continuous

theorem markedMeridian_read (t : unitInterval) :
    (markedMeridian G pin a t).val = B7A.into Q a 2
      (rootMark T 2 (markParameter Q a (normalRotationLoop normalRadius 1 markedNormal t).val)) :=
  normalMarkInComplement_read G pin a _

def markedMeridianClass : FundamentalGroup ↥K (markedBase G pin a) :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (markedMeridian G pin a))

/-- Filling the full normal disk of the original root mark kills the loop in the old branch. -/
theorem markedMeridian_killed :
    FundamentalGroup.map (oldCoreInclusion G pin a) (markedBase G pin a)
      (markedMeridianClass G pin a) = 1 := by
  let nd : C(PuncturedDisk normalRadius,NormalDisk) :=
    ⟨Subtype.val,continuous_subtype_val⟩
  let p := (normalRotationLoop normalRadius 1 markedNormal).map nd.continuous
  let f := normalMarkInBranch a
  let : ContractibleSpace NormalDisk :=
    (convex_closedBall (0 : ℂ) normalRadius).contractibleSpace ⟨markedNormal.val.val,markedNormal.val.property⟩
  have hc : p.Homotopic (Path.refl markedNormal.val) := SimplyConnectedSpace.paths_homotopic _ _
  have hd := hc.map f
  have he : (markedMeridian G pin a).map (oldCoreInclusion G pin a).continuous =
      p.map f.continuous := Path.ext rfl
  change FundamentalGroup.map (oldCoreInclusion G pin a) (markedBase G pin a)
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (markedMeridian G pin a))) = 1
  calc
    _ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((markedMeridian G pin a).map (oldCoreInclusion G pin a).continuous)) :=
      ActualLowSpinePi1Proof.map_fromPath _ _
    _ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.map f.continuous)) :=
      congrArg (fun q : Path (f markedNormal.val) (f markedNormal.val) =>
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) he
    _ = 1 := congrArg FundamentalGroup.fromPath (Quotient.sound hd)

end Poincare4D.B7ChildRootCore
