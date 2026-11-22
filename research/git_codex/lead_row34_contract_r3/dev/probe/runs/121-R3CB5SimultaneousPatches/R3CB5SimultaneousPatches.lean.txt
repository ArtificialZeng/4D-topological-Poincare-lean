import R3CB5CrossPatch

noncomputable section
set_option autoImplicit false
open Set Function Topology
namespace Poincare4D.Row34R3
open Thm51Rows34
open Thm51Rows34.R2 (intersectionSign)
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open GlobalSelfPlumbing (LocalPatch normalRadius portRadius)

private theorem normal_le_port : normalRadius ≤ portRadius := by norm_num [normalRadius,portRadius]

private theorem finite_disjoint_windows {ι X : Type*} [Finite ι] [TopologicalSpace X] [T2Space X]
    {x : ι → X} (hinj : Injective x) (O : ι → Set X)
    (hO : ∀ i, IsOpen (O i)) (hx : ∀ i, x i ∈ O i) :
    ∃ U : ι → Set X, (∀ i, IsOpen (U i) ∧ x i ∈ U i ∧ U i ⊆ O i) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) := by
  have sep (i j : ι) (h : i ≠ j) :
      ∃ V W : Set X, IsOpen V ∧ IsOpen W ∧ x i ∈ V ∧ x j ∈ W ∧ Disjoint V W :=
    t2_separation (fun he => h (hinj he))
  choose V W hV hW hxV hxW hd using sep
  let U (i : ι) := O i ∩ ⋂ j : {j // i ≠ j}, V i j.val j.property ∩ W j.val i j.property.symm
  refine ⟨U,fun i => ⟨(hO i).inter (isOpen_iInter_of_finite fun j =>
      (hV i j.val j.property).inter (hW j.val i j.property.symm)),
    ⟨hx i,mem_iInter.mpr fun j => ⟨hxV i j.val j.property,hxW j.val i j.property.symm⟩⟩,
    inter_subset_left⟩,?_⟩
  intro i j h
  exact (hd i j h).mono (fun _ hp => (mem_iInter.mp hp.2 ⟨j,h⟩).1)
    (fun _ hp => (mem_iInter.mp hp.2 ⟨i,h.symm⟩).2)

namespace B5
variable {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E)

abbrev KinkIndex := Σ a : PortIndex Q 1, Fin (M.crossings a).count

def kinkCenter (i : KinkIndex M) : Complement Q :=
  M.core i.1 ((M.crossings i.1).first i.2)

def kinkNegative (i : KinkIndex M) : Bool :=
  decide (intersectionSign (M.immersion i.1) (M.immersion i.1)
    ((M.crossings i.1).first i.2) ((M.crossings i.1).second i.2) = -1)

theorem kinkCenter_injective : Injective (kinkCenter M) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ he
  by_cases hab : a = b
  · subst b
    have hij : i = j := (M.crossings a).simple i j he
    subst j
    rfl
  · exact False.elim (disjoint_left.mp (M.disjoint a b hab) (mem_range_self _)
      ⟨_,he.symm⟩)

/-- Choose all signed normal-crossing patches at once, in pairwise disjoint
windows. Any requested open neighborhood at each crossing may be imposed. -/
theorem simultaneous_signed_patches
    (O : KinkIndex M → Set (Complement Q)) (hO : ∀ i, IsOpen (O i))
    (hx : ∀ i, kinkCenter M i ∈ O i) :
    ∃ e : ∀ i : KinkIndex M, C(LocalPatch (kinkNegative M i),Complement Q),
      (∀ i, IsEmbedding (e i) ∧ range (e i) ⊆ O i ∧
        ∀ p, e i p ∈ movedUnion M ↔
          (KinkyPlumbing.closedRealization (kinkNegative M i) normal_le_port p).1 = 0 ∨
          (KinkyPlumbing.closedRealization (kinkNegative M i) normal_le_port p).2 = 0) ∧
      Pairwise (fun i j => Disjoint (range (e i)) (range (e j))) := by
  obtain ⟨U,hU,hsep⟩ := finite_disjoint_windows (kinkCenter_injective M) O hO hx
  have hpatch (i : KinkIndex M) :
      ∃ e : C(LocalPatch (kinkNegative M i),Complement Q), IsEmbedding e ∧
        range e ⊆ U i ∧
        ∀ p, e p ∈ movedUnion M ↔
          (KinkyPlumbing.closedRealization (kinkNegative M i) normal_le_port p).1 = 0 ∨
          (KinkyPlumbing.closedRealization (kinkNegative M i) normal_le_port p).2 = 0 :=
    signedKinkPatch_at_doublePoint M i.1 i.2 _ (hU i).1 (hU i).2.1
  choose e he using hpatch
  exact ⟨e,fun i => ⟨(he i).1,(he i).2.1.trans (hU i).2.2,(he i).2.2⟩,
    fun i j hij => (hsep hij).mono (he i).2.1 (he j).2.1⟩

end B5
end Poincare4D.Row34R3
