import B7OutgoingWindingExtension

/-! Transport the outgoing winding criterion to the original surviving annular basepoint. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7ChildOutgoing

open FiniteBranchingPlumbingTower (LevelTree PortIndex Vertex rootVertex)
open DifferentialGeometry.Topology (loopCircle)
open PlacementContractR3 (GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)
open B7ChildRootCore (ChildSign markInBlock markedNormal markInBlock_off markedBase markedMeridian
  markedMeridianClass markedMeridian_killed markedBase_is_anchor oldCoreCoordinates
  normalMarkInComplement)
open B7RestrictedPort (oldChildCoreComplement childExteriorAnchor compareRight compareRight_core_condition)
open GlobalSelfPlumbing (normalRadius)
open FramingInvariant (PuncturedDisk baseCircleLoop rotatedNormal rotatedNormal_zero)

variable {Q : LevelTree} (a : PortIndex Q 0)
local notation "T" => B7A.tree Q a
local notation "R" => rootExterior T

private def incomingNormalCircle : C(loopCircle,PuncturedDisk normalRadius) :=
  rotatedNormal normalRadius 1 markedNormal

def markedCircleAtRoot : C(loopCircle,↥R) := by
  let c := incomingNormalCircle
  let b := (rootBlock T).comp ((markInBlock a).comp
    ⟨fun θ => (c θ).val,continuous_subtype_val.comp c.continuous⟩)
  have hb (θ : loopCircle) : b θ ∈ R := by
    refine ⟨mem_range_self _,?_⟩
    rintro ⟨p,hp⟩
    have hh := (SmoothStageLead.isEmbedding_blockIn T 2 0 (Nat.zero_le _) (rootVertex T)).injective hp
    exact (markInBlock_off a (c θ)) ⟨p,hh⟩
  exact ⟨fun θ => ⟨b θ,hb θ⟩,b.continuous.subtype_mk hb⟩

variable (G : GeometricTower Q 3) (pin : BlockPin G)
local notation "K" => oldChildCoreComplement G pin a

def markedCircleInOld : C(loopCircle,↥K) :=
  (normalMarkInComplement G pin a).comp incomingNormalCircle

theorem markedCircleInOld_zero :
    markedCircleInOld a G pin 0 = markedBase G pin a :=
  congrArg (normalMarkInComplement G pin a) (rotatedNormal_zero normalRadius 1 markedNormal)

theorem markedCircleInOld_path :
    (baseCircleLoop.map (markedCircleInOld a G pin).continuous).cast
      (markedCircleInOld_zero a G pin).symm (markedCircleInOld_zero a G pin).symm =
      markedMeridian G pin a :=
  Path.ext rfl

def coreCoordMap : C(Exterior T,↥K) :=
  ⟨oldCoreCoordinates G pin a,(oldCoreCoordinates G pin a).continuous⟩

theorem markedCircle_same :
    ((coreCoordMap a G pin).comp (rootToExterior a)).comp
      (markedCircleAtRoot a) = markedCircleInOld a G pin := by
  apply ContinuousMap.ext
  intro θ
  apply Subtype.ext
  exact B7A.into_block Q a 2 0 (Nat.zero_le _) (rootVertex T) _

theorem markedWinding_zero_of_killed (F : C(↥K,loopCircle))
    (h : markedMeridianClass G pin a = 1) : winding (F.comp (markedCircleInOld a G pin)) = 0 := by
  have he : Path.Homotopic.Quotient.mk (markedMeridian G pin a) =
      Path.Homotopic.Quotient.mk (Path.refl (markedBase G pin a)) :=
    congrArg FundamentalGroup.toPath h
  have hh := Path.Homotopic.Quotient.eq.mp he
  let e := markedCircleInOld_zero a G pin
  have hpath : (baseCircleLoop.map (markedCircleInOld a G pin).continuous).Homotopic
      (Path.refl (markedCircleInOld a G pin 0)) := by
    have hd := hh.pathCast e e
    have hl : (markedMeridian G pin a).cast e e =
        baseCircleLoop.map (markedCircleInOld a G pin).continuous := Path.ext rfl
    have hr : (Path.refl (markedBase G pin a)).cast e e =
        Path.refl (markedCircleInOld a G pin 0) := Path.ext (funext fun _ => e.symm)
    exact hl ▸ hr ▸ hd
  have hmap := hpath.map F
  have hn : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (baseCircleLoop.map (F.comp (markedCircleInOld a G pin)).continuous)) = 1 := by
    exact congrArg FundamentalGroup.fromPath (Quotient.sound hmap)
  unfold winding
  rw [hn]
  exact congrArg Multiplicative.toAdd (map_one (AddCircle.windingNumberIso (F (markedCircleInOld a G pin 0))))

/-- A winding read on the actual signed root exterior, with all its
outgoing longitude values zero, detects the original marked meridian. -/
theorem markedMeridian_detected_of_outgoing_zero
    (f : C(↥R,loopCircle))
    (hf : winding (f.comp (markedCircleAtRoot a)) ≠ 0)
    (hw : ∀ w : Vertex T 1, outgoingLongitudeWinding a f w = 0) :
    markedMeridianClass G pin a ≠ 1 := by
  obtain ⟨F,hF⟩ := (winding_candidate_extends_iff a f).2 hw
  let e : C(↥K,Exterior T) :=
    ⟨(oldCoreCoordinates G pin a).symm,(oldCoreCoordinates G pin a).symm.continuous⟩
  let g := F.comp e
  have hread : g.comp (markedCircleInOld a G pin) = f.comp (markedCircleAtRoot a) := by
    have he (z : loopCircle) := DFunLike.congr_fun (markedCircle_same a G pin) z
    apply ContinuousMap.ext
    intro z
    change F (e (markedCircleInOld a G pin z)) = f (markedCircleAtRoot a z)
    rw [← he]
    change F ((oldCoreCoordinates G pin a).symm
      (oldCoreCoordinates G pin a (rootToExterior a (markedCircleAtRoot a z)))) = _
    rw [Homeomorph.symm_apply_apply]
    exact DFunLike.congr_fun hF (markedCircleAtRoot a z)
  intro hnil
  have hw := markedWinding_zero_of_killed a G pin g hnil
  rw [hread] at hw
  exact hf hw

theorem compareRight_obstructed_by_winding
    (h41 : theorem41Strong) (L : Set (PortIndex Q 0)) (f : C(↥R,loopCircle))
    (hf : winding (f.comp (markedCircleAtRoot a)) ≠ 0)
    (hw : ∀ w : Vertex T 1, outgoingLongitudeWinding a f w = 0) :
    ¬ Function.Bijective (compareRight h41 G pin L a) := by
  intro hb
  obtain ⟨h,hh⟩ := compareRight_core_condition h41 G pin L a
  have hi := (hh.mp hb).injective
  rw [← markedBase_is_anchor G pin a h41 h] at hi
  have hnil := hi ((markedMeridian_killed G pin a).trans (map_one _).symm)
  exact markedMeridian_detected_of_outgoing_zero a G pin f hf hw hnil

end Poincare4D.B7ChildOutgoing
