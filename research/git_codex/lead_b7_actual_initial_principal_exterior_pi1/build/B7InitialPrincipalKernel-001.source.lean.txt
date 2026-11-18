import B7InitialPrincipal
import B7PrincipalFillStep
import B7PrincipalCorner

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7InitialPrincipal

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)
open B7Roof (positiveFace)
open B7WholeExterior (positiveExterior)
open B7AnnularAccess (cornerFree outsideRoofPoint survivingOutsideFace)
open B7RestrictedRoof (outside)
open B7Shared (OutsidePoint sharedPoint loopClass)
open B7RestrictedPort (mapOfEq_same)

section Algebra
variable {M N P : Type} [Group M] [Group N] [Group P]
theorem kernel_comp_injective (f : M →* N) (g : N →* P) (hg : Function.Injective g) :
    (g.comp f).ker = f.ker := by
  ext x
  change g (f x) = 1 ↔ f x = 1
  rw [← map_one g]
  exact ⟨fun h => hg h,congrArg g⟩
end Algebra

section Inclusion
variable {X : Type} [TopologicalSpace X]

theorem equal_inclusion_bijective {A B : Set X} (e : A = B) (x : ↥A) :
    Function.Bijective (inclPi1 e.le x) :=
  B7Exterior.equiv_pi1 (Homeomorph.setCongr e).toHomotopyEquiv x

theorem inclPi1_self_ker {A : Set X} (x : ↥A) :
    (inclPi1 (Subset.rfl : A ⊆ A) x).ker = ⊥ := by
  rw [MonoidHom.ker_eq_bot_iff]
  exact (equal_inclusion_bijective rfl x).injective
end Inclusion

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)

theorem basedFilled_surj_kernel (x : ↥(positiveExterior Q)) (F : Finset (PortIndex Q 0)) :
    Function.Surjective (basedFilled G pin F x) ∧
      (basedFilled G pin F x).ker = Subgroup.normalClosure
        (⋃ a : ↥F, phaseZeroRelations h41 G pin x a.val) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have he : positiveExterior Q = filled G pin ∅ := (filled_empty G pin).symm
    have hb : Function.Bijective (basedFilled G pin ∅ x) := equal_inclusion_bijective he x
    exact ⟨hb.surjective, by
      rw [(MonoidHom.ker_eq_bot_iff _).2 hb.injective]
      simp⟩
  | insert a F ha IH =>
    let A := filled G pin F
    let B := portTube G pin a
    let f := basedFilled G pin F x
    let g := inclPi1 (subset_union_left : A ⊆ A ∪ B) (incl (positive_in_filled G pin F) x)
    obtain ⟨sg,kg⟩ := fill_one h41 G pin F a ha x
    change Function.Surjective g at sg
    change g.ker = _ at kg
    let F' := insert a F
    let e : A ∪ B = filled G pin F' := (filled_insert G pin F a).symm
    let v := inclPi1 e.le (incl (subset_union_left : positiveExterior Q ⊆ A) x |> incl
      (subset_union_left : A ⊆ A ∪ B))
    have hv : Function.Bijective v := equal_inclusion_bijective e _
    have hcomp : basedFilled G pin F' x = v.comp (g.comp f) :=
      (inclPi1_comp ((positive_in_filled G pin F).trans
        (subset_union_left : A ⊆ A ∪ B)) e.le x).trans (congrArg (v.comp ·)
          (inclPi1_comp (positive_in_filled G pin F) subset_union_left x))
    rw [hcomp]
    refine ⟨hv.surjective.comp (sg.comp IH.1),?_⟩
    rw [kernel_comp_injective _ _ hv.injective,
      ker_comp_eq_normalClosure f g IH.1 _ kg, show f.ker = _ from IH.2]
    rw [Subgroup.normalClosure_union,Subgroup.normalClosure_idempotent,← Subgroup.normalClosure_union]
    congr 1
    ext y
    simp only [mem_iUnion,Subtype.exists,mem_union,Finset.mem_insert]
    aesop

def exteriorToFacePi1 (x : ↥(positiveExterior Q)) :
    FundamentalGroup ↥(positiveExterior Q) x →*
      FundamentalGroup ↥(positiveFace Q) (faceInclusion Q x) :=
  FundamentalGroup.map (faceInclusion Q) x

/-- Filling the actual port tubes gives the entire old positive-face group.
The kernel is the normal closure of the original annular classes whose marked
phase is null, transported by the actual surviving root paths. -/
theorem exteriorToFace_surj_kernel (x : ↥(positiveExterior Q)) :
    Function.Surjective (exteriorToFacePi1 x) ∧
      (exteriorToFacePi1 x).ker = Subgroup.normalClosure
        (⋃ a : PortIndex Q 0, phaseZeroRelations h41 G pin x a) := by
  let F : Finset (PortIndex Q 0) := Finset.univ
  let f := basedFilled G pin F x
  let h : filled G pin F = cornerFree Q := filled_univ h41 G pin
  let g := inclPi1 h.le (incl (positive_in_filled G pin F) x)
  let k := FundamentalGroup.map (cornerInclusion Q) (incl h.le (incl (positive_in_filled G pin F) x))
  have sb := basedFilled_surj_kernel h41 G pin x F
  have hb : Function.Bijective g := equal_inclusion_bijective h _
  have hk : Function.Bijective k := corner_inclusion_pi1_bijective Q _
  have hc : exteriorToFacePi1 x = k.comp (g.comp f) :=
    (inclPi1_comp ((positive_in_filled G pin F).trans h.le)
      (sdiff_subset : cornerFree Q ⊆ positiveFace Q) x).trans
        (congrArg (k.comp ·) (inclPi1_comp (positive_in_filled G pin F) h.le x))
  rw [hc]
  refine ⟨hk.surjective.comp (hb.surjective.comp sb.1),?_⟩
  rw [kernel_comp_injective _ _ hk.injective,kernel_comp_injective _ _ hb.injective,
    show f.ker = _ from sb.2]
  congr 1
  ext y
  simp [F]

variable (p : OutsidePoint Q) (hp : (outsideRoofPoint Q p).val ∈ outside h41 G pin)
local notation "x" => survivingOutsideFace h41 G pin p hp

theorem facePi1_surj_kernel :
    Function.Surjective (facePi1 h41 G pin p hp) ∧
      (facePi1 h41 G pin p hp).ker = Subgroup.normalClosure
        (⋃ a : PortIndex Q 0, phaseZeroRelations h41 G pin x a) := by
  unfold facePi1
  rw [mapOfEq_same]
  exact exteriorToFace_surj_kernel h41 G pin x

theorem principalPi1_surjective : Function.Surjective (principalPi1 h41 G pin p hp) := by
  intro y
  obtain ⟨z,hz⟩ := (facePi1_surj_kernel h41 G pin p hp).1 (oldRead h41 G pin p y)
  obtain ⟨w,rfl⟩ := (restrictedRead_bijective h41 G pin p hp).surjective z
  apply Exists.intro w
  apply (oldRead_bijective h41 G pin p).injective
  exact (DFunLike.congr_fun (pi1_natural h41 G pin p hp) w).symm.trans hz

theorem facePi1_bijective_iff_phaseZero :
    Function.Bijective (facePi1 h41 G pin p hp) ↔
      ∀ a : PortIndex Q 0, phaseZeroRelations h41 G pin x a ⊆ {1} := by
  have h := facePi1_surj_kernel h41 G pin p hp
  rw [Function.Bijective,and_iff_left h.1,← MonoidHom.ker_eq_bot_iff,h.2,
    Subgroup.normalClosure_eq_bot_iff,iUnion_subset_iff]

theorem principalPi1_kernel_read :
    (principalPi1 h41 G pin p hp).ker =
      (Subgroup.normalClosure (⋃ a : PortIndex Q 0, phaseZeroRelations h41 G pin x a)).comap
        (restrictedRead h41 G pin p hp) := by
  rw [← (facePi1_surj_kernel h41 G pin p hp).2]
  ext w
  change principalPi1 h41 G pin p hp w = 1 ↔
    facePi1 h41 G pin p hp (restrictedRead h41 G pin p hp w) = 1
  have e := DFunLike.congr_fun (pi1_natural h41 G pin p hp) w
  change facePi1 h41 G pin p hp (restrictedRead h41 G pin p hp w) =
    oldRead h41 G pin p (principalPi1 h41 G pin p hp w) at e
  constructor
  · intro h
    exact e.trans ((congrArg (oldRead h41 G pin p) h).trans (map_one _))
  · intro h
    apply (oldRead_bijective h41 G pin p).injective
    exact e.symm.trans (h.trans (map_one _).symm)

theorem principalPi1_bijective_iff_phaseZero :
    Function.Bijective (principalPi1 h41 G pin p hp) ↔
      ∀ a : PortIndex Q 0, phaseZeroRelations h41 G pin x a ⊆ {1} := by
  have e : Function.Bijective (principalPi1 h41 G pin p hp) ↔
      Function.Bijective (facePi1 h41 G pin p hp) := by
    constructor
    · intro h
      exact ⟨(principalPi1_injective_iff h41 G pin p hp).1 h.1,
        (facePi1_surj_kernel h41 G pin p hp).1⟩
    · intro h
      exact ⟨(principalPi1_injective_iff h41 G pin p hp).2 h.1,
        principalPi1_surjective h41 G pin p hp⟩
  exact e.trans (facePi1_bijective_iff_phaseZero h41 G pin p hp)

theorem normalMeridian_killed (a : PortIndex Q 0) :
    facePi1 h41 G pin p hp
      (relationRead h41 G pin x a (loopClass (normalMeridian h41 G pin a))) = 1 := by
  change _ ∈ (facePi1 h41 G pin p hp).ker
  rw [(facePi1_surj_kernel h41 G pin p hp).2]
  apply Subgroup.subset_normalClosure
  apply mem_iUnion.mpr
  refine ⟨a,(Set.ext_iff.mp (phaseZeroRelations_eq h41 G pin x a) _).2 ?_⟩
  exact ⟨_,normalMeridian_killed_in_tube h41 G pin a,rfl⟩

end Poincare4D.B7InitialPrincipal
