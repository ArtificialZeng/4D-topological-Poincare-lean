import I5XStatements
import Mathlib.Topology.Separation.Regular

noncomputable section
set_option autoImplicit false

open Set Function Topology TopologicalSpace

namespace Poincare4D.H1.Handle.I5X

/-- The finite covering data needed for a finite fundamental-group presentation
of generators. An overlapping pair fits in one simply connected open set. -/
structure FinitePathCover (A : Type) [TopologicalSpace A] where
  count : ℕ
  sets : Fin count → Set A
  open_sets : ∀ i, IsOpen (sets i)
  path_sets : ∀ i, IsPathConnected (sets i)
  covers : ∀ x, ∃ i, x ∈ sets i
  overlap : ∀ i j, (sets i ∩ sets j).Nonempty →
    ∃ V : Set A, SimplyConnectedSpace V ∧ sets i ∪ sets j ⊆ V

/-- A compact regular space with simply connected neighborhoods has a finite
path-connected cover with the required overlap control. -/
theorem nonempty_finitePathCover_of_compact {A : Type} [TopologicalSpace A]
    [RegularSpace A] [CompactSpace A] [LocallyPathConnectedSpace A]
    (hSC : ∀ x : A, ∃ U : Set A, IsOpen U ∧ x ∈ U ∧ SimplyConnectedSpace U) :
    Nonempty (FinitePathCover A) := by
  classical
  choose U hU hxU hsc using hSC
  have hs (x : A) : ∃ V : Set A, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U x := by
    obtain ⟨V, hV, hx, hu⟩ := (isCompact_singleton (x := x)).exists_isOpen_closure_subset
      (by rw [nhdsSet_singleton]; exact (hU x).mem_nhds (hxU x))
    exact ⟨V, hV, singleton_subset_iff.mp hx, hu⟩
  choose V hV hxV hclV using hs
  have hcover : (univ : Set A) ⊆ ⋃ x, V x := fun x _ => mem_iUnion.mpr ⟨x, hxV x⟩
  obtain ⟨c, hc⟩ := isCompact_univ.elim_finite_subcover V hV hcover
  have hc₁ (x : A) : ∃ i : c, x ∈ V i.val := by
    have hx := hc (mem_univ x)
    simp only [mem_iUnion] at hx
    obtain ⟨i, hi, hxi⟩ := hx
    exact ⟨⟨i, hi⟩, hxi⟩
  let test (x : A) (i : c) : Set A :=
    if x ∈ U i.val then U i.val else (closure (V i.val))ᶜ
  have hopen (x : A) (i : c) : IsOpen (test x i) := by
    dsimp [test]
    split
    · exact hU i.val
    · exact isClosed_closure.isOpen_compl
  have hself (x : A) (i : c) : x ∈ test x i := by
    dsimp [test]
    split_ifs with h
    · exact h
    · exact fun hv => h (hclV i.val hv)
  have hw (x : A) : ∃ W : Set A, IsOpen W ∧ IsPathConnected W ∧ x ∈ W ∧
      (∃ i : c, W ⊆ V i.val) ∧ ∀ i : c, W ⊆ test x i := by
    obtain ⟨i, hi⟩ := hc₁ x
    let O := V i.val ∩ ⋂ k : c, test x k
    have hO : IsOpen O := (hV _).inter (isOpen_iInter_of_finite (hopen x))
    have hx : x ∈ O := ⟨hi, mem_iInter.mpr (hself x)⟩
    let W := pathComponentIn O x
    have hsub : W ⊆ O := pathComponentIn_subset
    exact ⟨W, hO.pathComponentIn x, isPathConnected_pathComponentIn hx,
      mem_pathComponentIn_self hx, ⟨i, hsub.trans inter_subset_left⟩,
      fun k => hsub.trans (inter_subset_right.trans (iInter_subset _ k))⟩
  choose W hW hpW hxW hWV hWT using hw
  obtain ⟨d, hd⟩ := isCompact_univ.elim_finite_subcover W hW
    (fun x _ => mem_iUnion.mpr ⟨x, hxW x⟩)
  let e : Fin (Fintype.card d) ≃ d := (Fintype.equivFin d).symm
  let sets : Fin (Fintype.card d) → Set A := fun i => W (e i).val
  refine ⟨⟨Fintype.card d, sets, fun i => hW _, fun i => hpW _, ?_, ?_⟩⟩
  · intro x
    have hx := hd (mem_univ x)
    simp only [mem_iUnion] at hx
    obtain ⟨i, hi, hxi⟩ := hx
    exact ⟨e.symm ⟨i, hi⟩, by simpa [sets] using hxi⟩
  · intro i j ⟨z, hi, hj⟩
    let a := (e i).val
    let b := (e j).val
    obtain ⟨k, hak⟩ := hWV a
    have hbU : b ∈ U k.val := by
      by_contra hn
      have hz := hWT b k hj
      simp only [test, ite_eq_right hn] at hz
      exact hz (subset_closure (hak hi))
    refine ⟨U k.val, hsc k.val, union_subset (hak.trans (subset_closure.trans (hclV k.val))) ?_⟩
    simpa only [test, ite_eq_left hbU] using hWT b k

end Poincare4D.H1.Handle.I5X
