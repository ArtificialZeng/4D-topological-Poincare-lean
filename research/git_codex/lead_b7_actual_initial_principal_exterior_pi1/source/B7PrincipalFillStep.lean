import B7PrincipalFillCover
import B7PrincipalOpenUnion
import B7WhiskerBaseChange

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7InitialPrincipal

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (GeometricTower Stage)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)
open B7Roof (positiveFace)
open B7WholeExterior (positiveExterior)
open B7AnnularAccess (anchorFace rootAnnularPath)
open B7Shared (pull pull_map)

section Transport
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem map_ker_change (f : C(X,Y)) {b c : X} (p : Path b c) :
    (FundamentalGroup.map f b).ker =
      ((FundamentalGroup.map f c).ker.map (pull p).toMonoidHom) := by
  ext g
  obtain ⟨v,rfl⟩ := (pull p).surjective g
  change FundamentalGroup.map f b (pull p v) = 1 ↔
    ∃ w : FundamentalGroup X c, w ∈ (FundamentalGroup.map f c).ker ∧ pull p w = pull p v
  rw [pull_map, ← map_one (pull (p.map f.continuous))]
  constructor
  · exact fun h => ⟨v,(pull (p.map f.continuous)).injective h,rfl⟩
  · rintro ⟨w,hw,hwv⟩
    have e : w = v := (pull p).injective hwv
    subst w
    exact congrArg (pull (p.map f.continuous)) hw

theorem map_surj_change (f : C(X,Y)) {b c : X} (p : Path b c)
    (h : Function.Surjective (FundamentalGroup.map f c)) :
    Function.Surjective (FundamentalGroup.map f b) := by
  intro z
  obtain ⟨z',rfl⟩ := (pull (p.map f.continuous)).surjective z
  obtain ⟨v,rfl⟩ := h z'
  exact ⟨pull p v,pull_map p f v⟩
end Transport

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)

def tubeFace (a : PortIndex Q 0) : ↥(positiveExterior Q) :=
  incl inter_subset_left (tubeAnchor h41 G pin a)

theorem tubeFace_original (a : PortIndex Q 0) : tubeFace h41 G pin a = anchorFace h41 G pin a :=
  Subtype.ext (tubeAnchor_original h41 G pin a)

def tubeWhisker (x : ↥(positiveExterior Q)) (a : PortIndex Q 0) :
    Path x (tubeFace h41 G pin a) :=
  (rootAnnularPath h41 G pin x a).cast rfl (tubeFace_original h41 G pin a)

def relationRead (x : ↥(positiveExterior Q)) (a : PortIndex Q 0) :
    FundamentalGroup ↥(exteriorTube G pin a) (tubeAnchor h41 G pin a) →*
      FundamentalGroup ↥(positiveExterior Q) x :=
  (pull (tubeWhisker h41 G pin x a)).toMonoidHom.comp
    (inclPi1 inter_subset_left (tubeAnchor h41 G pin a))

def phaseZeroRelations (x : ↥(positiveExterior Q)) (a : PortIndex Q 0) :
    Set (FundamentalGroup ↥(positiveExterior Q) x) :=
  relationRead h41 G pin x a ''
    ((FundamentalGroup.map (exteriorPhase h41 G pin a) (tubeAnchor h41 G pin a)).ker : Set _)

theorem phaseZeroRelations_eq (x : ↥(positiveExterior Q)) (a : PortIndex Q 0) :
    phaseZeroRelations h41 G pin x a =
      relationRead h41 G pin x a ''
        ((inclPi1 inter_subset_right (tubeAnchor h41 G pin a)).ker : Set _) := by
  unfold phaseZeroRelations
  congr 1
  ext z
  exact (tube_pi1_kernel h41 G pin a _ z).symm

def basedFilled (F : Finset (PortIndex Q 0)) (x : ↥(positiveExterior Q)) :
    FundamentalGroup ↥(positiveExterior Q) x →*
      FundamentalGroup ↥(filled G pin F) (incl (positive_in_filled G pin F) x) :=
  inclPi1 (positive_in_filled G pin F) x

/-- One actual solid-tube filling at the original common point. -/
theorem fill_one (F : Finset (PortIndex Q 0)) (a : PortIndex Q 0) (ha : a ∉ F)
    (x : ↥(positiveExterior Q)) :
    let A := filled G pin F
    let B := portTube G pin a
    let f := inclPi1 (subset_union_left : A ⊆ A ∪ B) (incl (positive_in_filled G pin F) x)
    Function.Surjective f ∧
      f.ker = Subgroup.normalClosure (basedFilled G pin F x '' phaseZeroRelations h41 G pin x a) := by
  dsimp only
  let A := filled G pin F
  let B := portTube G pin a
  let T := exteriorTube G pin a
  let t := tubeAnchor h41 G pin a
  let eq : A ∩ B = T := fill_overlap h41 G pin F a ha
  let e : ↥T ≃ₜ ↥(A ∩ B) := Homeomorph.setCongr eq.symm
  let b := e t
  let q := (tubeWhisker h41 G pin x a).map (incl (positive_in_filled G pin F)).continuous
  have hrel : A ∪ B ⊆ positiveFace Q :=
    union_subset ((filled_in_cornerFree h41 G pin F).trans sdiff_subset)
      ((portTube_safe h41 G pin a).trans sdiff_subset)
  let k := incl hrel
  have hA : IsOpen (Subtype.val ⁻¹' A : Set ↥(A ∪ B)) :=
    (filled_relOpen h41 G pin F).preimage k.continuous
  have hB : IsOpen (Subtype.val ⁻¹' B : Set ↥(A ∪ B)) :=
    (portTube_relOpen G pin a).preimage k.continuous
  letI : PathConnectedSpace ↥A := filled_pathConnected h41 G pin F x
  letI : PathConnectedSpace ↥B := tube_pathConnected h41 G pin a
  letI : PathConnectedSpace ↥T := exteriorTube_pathConnected h41 G pin a
  letI : PathConnectedSpace ↥(A ∩ B) := e.pathConnectedSpace
  let eπ := FundamentalGroup.map e.toHomotopyEquiv.toFun t
  have heπ : Function.Bijective eπ := B7Exterior.equiv_pi1 e.toHomotopyEquiv t
  have er : (inclPi1 inter_subset_right b).comp eπ = inclPi1 inter_subset_right t :=
    (B7Exterior.pi1_map_comp e.toHomotopyEquiv.toFun (incl inter_subset_right) t).symm
  have surjRight : Function.Surjective (inclPi1 inter_subset_right b) := by
    intro z
    obtain ⟨v,hv⟩ := tube_pi1_surjective h41 G pin a t z
    exact ⟨eπ v,(DFunLike.congr_fun er v).trans hv⟩
  obtain ⟨surj,ker⟩ := open_union_left b hA hB surjRight
  refine ⟨map_surj_change (incl subset_union_left) q surj,?_⟩
  change (FundamentalGroup.map (incl (subset_union_left : A ⊆ A ∪ B)) _).ker = _
  rw [map_ker_change (incl (subset_union_left : A ⊆ A ∪ B)) q]
  change ((inclPi1 (subset_union_left : A ⊆ A ∪ B) (incl inter_subset_left b)).ker.map
    (pull q).toMonoidHom) = _
  rw [ker, Subgroup.map_normalClosure _ _ (pull q).surjective, phaseZeroRelations_eq]
  congr 1
  ext z
  have el : (inclPi1 inter_subset_left b).comp eπ =
      (inclPi1 (positive_in_filled G pin F) (tubeFace h41 G pin a)).comp (inclPi1 inter_subset_left t) :=
    (B7Exterior.pi1_map_comp e.toHomotopyEquiv.toFun (incl inter_subset_left) t).symm.trans
      (B7Exterior.pi1_map_comp (incl inter_subset_left) (incl (positive_in_filled G pin F)) t)
  have comm (v : FundamentalGroup ↥T t) :
      pull q (inclPi1 inter_subset_left b (eπ v)) =
        basedFilled G pin F x (relationRead h41 G pin x a v) := by
    rw [show inclPi1 inter_subset_left b (eπ v) =
        inclPi1 (positive_in_filled G pin F) (tubeFace h41 G pin a)
          (inclPi1 inter_subset_left t v) from DFunLike.congr_fun el v]
    exact (pull_map (tubeWhisker h41 G pin x a) (incl (positive_in_filled G pin F)) _).symm
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    obtain ⟨w,rfl⟩ := heπ.surjective v
    have hw : inclPi1 inter_subset_right t w = 1 := (DFunLike.congr_fun er w).symm.trans hv
    exact ⟨relationRead h41 G pin x a w,⟨w,hw,rfl⟩,(comm w).symm⟩
  · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
    have hv : inclPi1 inter_subset_right b (eπ w) = 1 := (DFunLike.congr_fun er w).trans hw
    exact ⟨_,⟨eπ w,hv,rfl⟩,comm w⟩

end Poincare4D.B7InitialPrincipal
