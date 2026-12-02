import B7ChildMarkedMeridian
import R34Instances

/-! A marked meridian obstructs the actual comparison for a zero-kink child root. -/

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

open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex rootVertex rootVertex_unique)
open PlacementContractR3 (GeometricTower Stage)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong branchSet)
open B7RestrictedPort (oldChildCoreComplement childExteriorAnchor compareRight compareRight_core_condition)
open GlobalSelfPlumbing (normalRadius)
open GlobalPlumbingPushOff (NormalDisk)
open FramingInvariant (PuncturedDisk normalRotationLoop normalWinding normalWinding_rotation
  normalWinding_homotopic baseCircleLoop)
open FiniteOuterTorusTwist (phaseCoordinate)
open Reembedding44.ZeroKinkCoreComplement (zeroSign wholeCoordinates mem_core_iff)

abbrev ChildCount (Q : LevelTree) (a : PortIndex Q 0) :=
  (B7A.tree Q a).kinkCount 0 (rootVertex (B7A.tree Q a))

private theorem noPositiveVertex {T : LevelTree} (h : T.kinkCount 0 (rootVertex T) = 0)
    (d : ℕ) (v : Vertex T (d+1)) : False := by
  induction d with
  | zero =>
    let p := T.children 0 v
    have hv : p.1 = rootVertex T := rootVertex_unique T p.1
    have he : T.kinkCount 0 p.1 = 0 := by rw [hv,h]
    have hn : p.2.val < 0 := by simpa only [he] using p.2.isLt
    exact (Nat.not_lt_zero p.2.val) hn
  | succ d ih =>
    exact ih (T.children (d+1) v).1

variable {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G) (a : PortIndex Q 0)
local notation "T" => B7A.tree Q a
local notation "K" => oldChildCoreComplement G pin a
local notation "B" => branchSet Q 2 a
local notation "S" => ChildSign Q a
local notation "N" => ((3 / 4 : ℝ) * normalRadius)

theorem sourceRootBlock_surjective_of_zero (h : ChildCount Q a = 0) :
    Function.Surjective (sourceRootBlock Q a) := by
  intro x
  obtain ⟨d,hd⟩ := mem_iUnion.mp x.property
  obtain ⟨v,p,hp⟩ := mem_iUnion.mp hd
  rcases d with ⟨_ | n,hn⟩
  · have he := rootVertex_unique T v
    subst v
    exact ⟨p,Subtype.ext hp⟩
  · exact (noPositiveVertex h n v).elim

def blockComplementHomeo_of_zero (h : ChildCount Q a = 0) :
    ↥((range (FiniteKinkCore.coreDisk S))ᶜ) ≃ₜ ↥K := by
  let f := blockIntoComplement G pin a
  have he : IsEmbedding f := by
    have he₀ := SmoothStageLead.isEmbedding_blockIn Q 3 1 (by decide)
      (B7A.vertex Q a 0 (rootVertex T))
    apply IsEmbedding.of_comp (g := Subtype.val) f.continuous continuous_subtype_val
    exact he₀.comp IsEmbedding.subtypeVal
  have hs : Function.Surjective f := by
    intro x
    have hx : x.val ∈ range (B7A.into Q a 2) := (B7A.into_range Q a 2).symm ▸ x.property.1
    obtain ⟨y,hy⟩ := hx
    obtain ⟨p,rfl⟩ := sourceRootBlock_surjective_of_zero a h y
    have hp : originalChildBlock Q a p = x.val :=
      (B7A.into_block Q a 2 0 (Nat.zero_le _) (rootVertex T) p).symm.trans hy
    have hn : p ∉ range (FiniteKinkCore.coreDisk S) :=
      (originalChildBlock_mem_complement_iff G pin a p).mp (hp ▸ x.property)
    exact ⟨⟨p,hn⟩,Subtype.ext hp⟩
  exact (Equiv.ofBijective f ⟨he.injective,hs⟩).toHomeomorphOfIsInducing he.isInducing

private def zeroBlockCoordinates {n : ℕ} (s : Fin n → Bool) (h : n = 0) :
    FiniteKinkPlumbing.Space s ≃ₜ FiniteKinkCore.SourceDisk n × NormalDisk := by
  subst n
  have hs : s = zeroSign := Subsingleton.elim _ _
  subst s
  exact wholeCoordinates

private theorem zeroBlock_mem_core {n : ℕ} (s : Fin n → Bool) (h : n = 0)
    (p : FiniteKinkPlumbing.Space s) :
    p ∈ range (FiniteKinkCore.coreDisk s) ↔
      ((zeroBlockCoordinates s h p).2 : ℂ) = 0 := by
  subst n
  have hs : s = zeroSign := Subsingleton.elim _ _
  subst s
  exact mem_core_iff p

private theorem zeroBlock_mark_snd {n : ℕ} (s : Fin n → Bool) (h : n = 0)
    (p : FiniteKinkPorts.OuterTorus n) :
    (zeroBlockCoordinates s h (FiniteCorrectedOuterMark.correctedMark s p)).2 = p.2 := by
  subst n
  have hs : s = zeroSign := Subsingleton.elim _ _
  subst s
  rw [FiniteCorrectedOuterMark.correctedMark_zero_kinks]
  exact (Thm51Rows34.whole_outside (FiniteKinkPorts.outerMark p)).2

def oldCoreNormalRead_of_zero (h : ChildCount Q a = 0) : C(↥K,PuncturedDisk normalRadius) := by
  let v := (blockComplementHomeo_of_zero G pin a h).symm
  let E := zeroBlockCoordinates S h
  exact ⟨fun p => ⟨(E (v p).val).2, fun he =>
      (v p).property ((zeroBlock_mem_core S h (v p).val).mpr he)⟩,
    ((continuous_snd.comp E.continuous).comp (continuous_subtype_val.comp v.continuous)).subtype_mk _⟩

theorem oldCoreNormalRead_mark (h : ChildCount Q a = 0) (w : PuncturedDisk normalRadius) :
    oldCoreNormalRead_of_zero G pin a h (normalMarkInComplement G pin a w) = w := by
  let e := blockComplementHomeo_of_zero G pin a h
  let p : ↥((range (FiniteKinkCore.coreDisk S))ᶜ) :=
    ⟨markInBlock a w.val,markInBlock_off a w⟩
  apply Subtype.ext
  change (zeroBlockCoordinates S h (e.symm (e p)).val).2 = w.val
  rw [Homeomorph.symm_apply_apply]
  exact zeroBlock_mark_snd S h (markParameter Q a w.val)

private theorem normalRotation_zero :
    normalRotationLoop normalRadius 0 markedNormal = Path.refl markedNormal := by
  apply Path.ext
  funext t
  apply Subtype.ext
  apply Subtype.ext
  change (((phaseCoordinate (baseCircleLoop t)) ^ (0 : ℤ) : Circle) : ℂ) * (markedNormal.val : ℂ) = _
  simp

theorem markedMeridian_nontrivial_of_zero (h : ChildCount Q a = 0) :
    markedMeridianClass G pin a ≠ 1 := by
  intro hnil
  have hq : Path.Homotopic.Quotient.mk (markedMeridian G pin a) =
      Path.Homotopic.Quotient.mk (Path.refl (markedBase G pin a)) :=
    congrArg FundamentalGroup.toPath hnil
  have hp := Path.Homotopic.Quotient.eq.mp hq
  let f := oldCoreNormalRead_of_zero G pin a h
  have hf : f (markedBase G pin a) = markedNormal := oldCoreNormalRead_mark G pin a h markedNormal
  obtain ⟨H⟩ := hp.map f
  have hlo : ((markedMeridian G pin a).map f.continuous).cast hf.symm hf.symm =
      normalRotationLoop normalRadius 1 markedNormal := by
    apply Path.ext
    funext t
    exact oldCoreNormalRead_mark G pin a h (normalRotationLoop normalRadius 1 markedNormal t)
  have hhi : ((Path.refl (markedBase G pin a)).map f.continuous).cast hf.symm hf.symm =
      Path.refl markedNormal := by
    apply Path.ext
    funext t
    exact hf
  have hh : (normalRotationLoop normalRadius 1 markedNormal).Homotopic
      (normalRotationLoop normalRadius 0 markedNormal) := by
    rw [normalRotation_zero, ← hlo, ← hhi]
    exact ⟨H.pathCast hf.symm hf.symm⟩
  have hw := normalWinding_homotopic hh
  change normalWinding (normalRotationLoop normalRadius 1
    (FramingInvariant.positivePoint normalRadius N _ _)) =
      normalWinding (normalRotationLoop normalRadius 0
        (FramingInvariant.positivePoint normalRadius N _ _)) at hw
  rw [normalWinding_rotation, normalWinding_rotation] at hw
  exact one_ne_zero hw

variable (h41 : theorem41Strong) (F : Set (PortIndex Q 0))

theorem markedKernel_at_actual_anchor_of_zero (hz : ChildCount Q a = 0)
    (h : B7WholeExterior.childExterior h41 G pin a ⊆ K) :
    ∃ g : FundamentalGroup ↥K (Set.inclusion h (childExteriorAnchor h41 G pin a)),
      g ≠ 1 ∧ FundamentalGroup.map (oldCoreInclusion G pin a)
        (Set.inclusion h (childExteriorAnchor h41 G pin a)) g = 1 := by
  rw [← markedBase_is_anchor G pin a h41 h]
  exact ⟨markedMeridianClass G pin a,markedMeridian_nontrivial_of_zero G pin a hz,
    markedMeridian_killed G pin a⟩

theorem compareRight_not_bijective_of_zero (hz : ChildCount Q a = 0) :
    ¬ Function.Bijective (compareRight h41 G pin F a) := by
  intro hb
  obtain ⟨h, hw⟩ := compareRight_core_condition h41 G pin F a
  obtain ⟨g, hg, hm⟩ := markedKernel_at_actual_anchor_of_zero G pin a h41 hz h
  exact hg ((hw.mp hb).injective (hm.trans (map_one _).symm))

end Poincare4D.B7ChildRootCore
