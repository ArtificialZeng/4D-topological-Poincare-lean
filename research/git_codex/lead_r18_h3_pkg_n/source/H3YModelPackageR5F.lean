import H3YModelMiddleR5F

/-! # H3YModelPackageR5F — T1/T2/T3 B-active MODEL inhabitant & obstruction-free check (MODEL)
HONESTY LABEL: this is a MODEL in `ModelFour`. It shows that the contract R5F is not contradictory
on a B-active configuration. It is NOT the anchored H2/H3 object and closes no leaf of H3. -/
noncomputable section
set_option autoImplicit false

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace Poincare4D.H3Y

open Poincare4D.H3Y.Model
open Poincare4D.CompactTriadInterface (Sphere2)

private def mOrigD (i : ℕ) : Fin (MS.X3 i) → C(Sphere2, MS.M2 i) :=
  fun _ => (homeoC (lvl (mXHeight i))).comp modelM2Sphere

def bActiveModelPassR5F : PassR5F MS bActiveModelMiddleR5F where
  basis _ := LinearEquiv.refl ℤ _
  matching _ := Equiv.refl _
  delta _ _ _ := rfl
  descending := mOrigD
  embedded i _ := (lvl (mXHeight i)).isClosedEmbedding.comp modelM2Sphere_closedEmbedding
  pass_off_plus_collar := bActiveModelMiddleR5F.origD_off_plus_collar
  pass_off_minus_collar := bActiveModelMiddleR5F.origD_off_minus_collar
  pass_negligible i := by
    rcases i with _ | _ | k
    · have hE : {x : MS.M2 0 | (∃ k, x ∈ range (mOrigD 0 k)) ∨ ∃ α, x ∈ MS.augA 0 α} = lvl (mXHeight 0) '' range modelM2Sphere := by
        ext x; constructor
        · rintro (⟨_, s, rfl⟩ | ⟨_, s, rfl⟩) <;> exact ⟨modelM2Sphere s, mem_range_self s, rfl⟩
        · rintro ⟨_, ⟨s, rfl⟩, rfl⟩; exact Or.inl ⟨0, s, rfl⟩
      rw [hE]; exact pi1Negligible_homeo (lvl (mXHeight 0)) modelFour_simplyConnected modelM2_compl_simplyConnected
    · have hE : {x : MS.M2 (0 + 1) | (∃ k, x ∈ range (mOrigD (0 + 1) k)) ∨ ∃ α, x ∈ MS.augA (0 + 1) α} = lvl (mXHeight 1) '' range modelM2Sphere := by
        ext x; constructor
        · rintro (⟨_, s, rfl⟩ | ⟨_, s, rfl⟩) <;> exact ⟨modelM2Sphere s, mem_range_self s, rfl⟩
        · rintro ⟨_, ⟨s, rfl⟩, rfl⟩; exact Or.inl ⟨⟨0, Nat.zero_lt_one⟩, s, rfl⟩
      rw [hE]; exact pi1Negligible_homeo (lvl (mXHeight 1)) modelFour_simplyConnected modelM2_compl_simplyConnected
    · have hE : {x : MS.M2 (k + 2) | (∃ k', x ∈ range (mOrigD (k + 2) k')) ∨ ∃ α, x ∈ MS.augA (k + 2) α} = ∅ := by
        ext x; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_or, not_exists]
        exact ⟨fun k' => k'.elim0, fun α => α.elim0⟩
      rw [hE]; exact pi1Negligible_empty_lvl (mXHeight (k + 2))

def bActiveModelTowersR5F : TowersR5F MS bActiveModelMiddleR5F bActiveModelPassR5F where
  Xcount _ := 0
  Xtree _ j := j.elim0
  XtowerCarrier _ j := j.elim0
  Xcollar _ j := j.elim0
  Xradius _ j := j.elim0
  Xradius_ok _ j := j.elim0
  negligible i := by
    have hEq : {x : MS.M2 i | (∃ k, x ∈ range (bActiveModelPassR5F.descending i k)) ∨ (∃ α, x ∈ MS.augA i α) ∨
        ∃ t : Fin 0, x ∈ (t.elim0 : Set (MS.M2 i))} =
        {x : MS.M2 i | (∃ k, x ∈ range (bActiveModelPassR5F.descending i k)) ∨ ∃ α, x ∈ MS.augA i α} := by
      ext x; simp only [mem_setOf_eq]; exact ⟨fun h => h.elim Or.inl (fun h2 => h2.elim Or.inr (fun ⟨t, _⟩ => t.elim0)),
        fun h => h.elim Or.inl (fun h2 => Or.inr (Or.inl h2))⟩
    rw [hEq]; exact bActiveModelPassR5F.pass_negligible i
  X_off_D _ t := t.elim0
  X_off_A _ t := t.elim0
  X_off_plus _ t := t.elim0
  X_off_minus _ t := t.elim0
  X_off_plus_collar _ _ _ t := t.elim0
  X_off_minus_collar _ _ _ t := t.elim0
  minusSourceFraming i j := match i, j with
    | 0, _ => ⟨(homeoC (lvl (mXHeight 0))).comp modelGluedDisk, _, _, modelFraming_mapHomeo (lvl (mXHeight 0)), modelFraming_mapHomeo_defect_zero (lvl (mXHeight 0))⟩
    | _ + 1, j => j.elim0
  minusTargetFraming i j := match i, j with
    | 0, _ => ⟨(homeoC (lvl (mBHeight 1))).comp modelGluedDisk, modelFraming_mapHomeo (lvl (mBHeight 1)), modelFraming_mapHomeo_defect_zero (lvl (mBHeight 1))⟩
    | _ + 1, j => j.elim0
  Xframing _ j := j.elim0

/-- T2 GATE ROOT (MODEL ONLY): coherent B-active MODEL inhabitant of `PackageR5F`.
Connected middle, 6 ≥ 5 slabs, one B1 tower with two distinct opposite-sign physical hits,
Point 1 normalized heights pinned to `cuts 1`, Point 2 zero-defect Whitney framing, Row 10
`frame_in_tower`. Rules out a contradictory R5F contract; NOT the actual anchored H2/H3 object. -/
def bActiveModelPackageR5F : PackageR5F bActiveModelSceneR5F where
  middle := bActiveModelMiddleR5F
  ident i v α := congrArg v ((exchEquiv i).symm_apply_apply α).symm
  pass := bActiveModelPassR5F
  towers := bActiveModelTowersR5F

theorem bActiveModel_is_active : ActivePackageR5F bActiveModelSceneR5F :=
  ⟨⟨0, Nat.zero_lt_one⟩, ⟨bActiveModelPackageR5F⟩⟩

/-- T1 GATE ROOT (MODEL ONLY): `ActivePackageR5F` is inhabited by the coherent B-active MODEL
scene `bActiveModelSceneR5F` in `ModelFour`. Rules out a contradictory R5F contract; NOT the
anchored H2/H3 object and closes no leaf of H3. -/
theorem activePackageR5F_inhabited :
    ∃ S : Poincare4D.H3Y.H3SceneR5F, Poincare4D.H3Y.ActivePackageR5F S :=
  ⟨bActiveModelSceneR5F, bActiveModel_is_active⟩

/-- T2 COMPILED OBSTRUCTION-FREE CHECK (MODEL ONLY): applies every `sceneR5F_*` obstruction check
from `H3YChecksR5F` directly to `bActiveModelPackageR5F`, proving none of the obstructions in
`CHANGES_R5F.md` applies to this coherent B-active MODEL inhabitant. -/
theorem bActiveModel_obstruction_free :
    5 ≤ bActiveModelSceneR5F.slabCount ∧
    (0 < bActiveModelSceneR5F.Bcount 1) ∧
    (∀ i, PathConnectedSpace (bActiveModelSceneR5F.Xmiddle i)) ∧
    (bActiveModelPackageR5F.middle.Bpair 1 0).first ≠ (bActiveModelPackageR5F.middle.Bpair 1 0).second ∧
    (∀ i x, bActiveModelSceneR5F.charBHeight i x = bActiveModelSceneR5F.Bcut1 i) ∧
    (∀ i x, bActiveModelSceneR5F.charXHeight i x = bActiveModelSceneR5F.Xcut1 i) ∧
    (∀ i, Bijective (bActiveModelSceneR5F.unverifiedMap i)) ∧
    (∀ i j, RelativeGaugeExtension (rootR_pos _)
      (bActiveModelPackageR5F.towers.minusSourceFraming i j).read.seamGauge
      (bActiveModelPackageR5F.towers.minusSourceFraming i j).read.outerGauge) ∧
    (∀ i j, RelativeGaugeExtension (rootR_pos _)
      (bActiveModelPackageR5F.towers.minusTargetFraming i j).read.seamGauge
      (bActiveModelPackageR5F.towers.minusTargetFraming i j).read.outerGauge) ∧
    (∀ i j, range (bActiveModelPackageR5F.middle.BminusCollar i j).frame ⊆
      bActiveModelPackageR5F.middle.BminusCarrier i j) :=
  ⟨Nat.le_succ 5,
   Nat.zero_lt_one,
   bActiveModelPackageR5F.middle.middle_connected,
   (bActiveModelPackageR5F.middle.Bpair 1 0).distinct,
   fun _ _ => rfl,
   fun _ _ => rfl,
   fun _ => ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩,
   fun i j => ((bActiveModelPackageR5F.towers.minusSourceFraming i j).read.defect_zero_iff_extension).mp
     (bActiveModelPackageR5F.towers.minusSourceFraming i j).defect_zero,
   fun i j => ((bActiveModelPackageR5F.towers.minusTargetFraming i j).read.defect_zero_iff_extension).mp
     (bActiveModelPackageR5F.towers.minusTargetFraming i j).defect_zero,
   fun i j => (bActiveModelPackageR5F.middle.BminusCollar i j).frame_in_tower⟩

#print axioms activePackageR5F_inhabited
#print axioms bActiveModelPackageR5F
#print axioms bActiveModel_is_active
#print axioms bActiveModel_obstruction_free
end Poincare4D.H3Y
