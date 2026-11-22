import I3CLocalPathNull
import I5XCompactCover

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace

namespace Poincare4D.H1.Handle.I3C

/-- The compact-region version of the two-layer I5 path cover. The last
property makes the overlap with the high open set compatible with the old
side deformation, which is controlled on the larger set. -/
structure CompactRelativeCover (A : Type) [TopologicalSpace A] (K B E : Set A) where
  count : ℕ
  patch : Fin count → Set A
  open_patch : ∀ i, IsOpen (patch i)
  path_patch : ∀ i, IsPathConnected (patch i)
  covers : K ⊆ ⋃ i, patch i
  pair_agrees : ∀ i j, (patch i ∩ patch j).Nonempty → PathsAgreeIn (patch i ∪ patch j)
  high_overlap : ∀ i, (patch i ∩ E).Nonempty → patch i ⊆ B

/-- The I5 finite double refinement restricts to a compact subset and works
with path equivalence in the whole space instead of local simple connectivity. -/
theorem compactRelativeCover_of_compact {A : Type} [TopologicalSpace A]
    [RegularSpace A] [LocallyPathConnectedSpace A] {K B E : Set A}
    (hK : IsCompact K) (hB : IsOpen B) (hEB : closure E ⊆ B)
    (hBasis : ∀ (x : A) (G : Set A), IsOpen G → x ∈ G →
      ∃ V : Set A, IsOpen V ∧ x ∈ V ∧ V ⊆ G ∧ PathsAgreeIn V) :
    Nonempty (CompactRelativeCover A K B E) := by
  classical
  have hChoose (x : K) : ∃ U : Set A, IsOpen U ∧ x.val ∈ U ∧ PathsAgreeIn U ∧
      (U ⊆ B ∨ Disjoint U E) := by
    by_cases hx : x.val ∈ B
    · obtain ⟨U,hU,hxU,hUB,hP⟩ := hBasis x B hB hx
      exact ⟨U,hU,hxU,hP,Or.inl hUB⟩
    · have hxE : x.val ∈ (closure E)ᶜ := fun hxE => hx (hEB hxE)
      obtain ⟨U,hU,hxU,hUE,hP⟩ := hBasis x (closure E)ᶜ isClosed_closure.isOpen_compl hxE
      exact ⟨U,hU,hxU,hP,Or.inr (Set.disjoint_left.mpr fun _ h₁ h₂ => hUE h₁ (subset_closure h₂))⟩
  choose U hU hxU hAgree hHigh using hChoose
  have hs (x : K) : ∃ V : Set A, IsOpen V ∧ x.val ∈ V ∧ closure V ⊆ U x := by
    obtain ⟨V,hV,hx,hsub⟩ := (isCompact_singleton (x := x.val)).exists_isOpen_closure_subset
      (by rw [nhdsSet_singleton]; exact (hU x).mem_nhds (hxU x))
    exact ⟨V,hV,singleton_subset_iff.mp hx,hsub⟩
  choose V hV hxV hclV using hs
  obtain ⟨c,hc⟩ := hK.elim_finite_subcover V hV
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hxV ⟨x,hx⟩⟩)
  have hc₁ (x : K) : ∃ i : c, x.val ∈ V i.val := by
    have hx := hc x.property
    simp only [mem_iUnion] at hx
    obtain ⟨i,hi,hxi⟩ := hx
    exact ⟨⟨i,hi⟩,hxi⟩
  let test (x : K) (i : c) : Set A :=
    if x.val ∈ U i.val then U i.val else (closure (V i.val))ᶜ
  have hOp (x : K) (i : c) : IsOpen (test x i) := by
    dsimp [test]
    split
    · exact hU i.val
    · exact isClosed_closure.isOpen_compl
  have hSelf (x : K) (i : c) : x.val ∈ test x i := by
    dsimp [test]
    split_ifs with h
    · exact h
    · exact fun hv => h (hclV i.val hv)
  have hw (x : K) : ∃ W : Set A, IsOpen W ∧ IsPathConnected W ∧ x.val ∈ W ∧
      (∃ i : c, W ⊆ V i.val) ∧ ∀ i : c, W ⊆ test x i := by
    obtain ⟨i,hi⟩ := hc₁ x
    let O := V i.val ∩ ⋂ k : c, test x k
    have hO : IsOpen O := (hV _).inter (isOpen_iInter_of_finite (hOp x))
    have hx : x.val ∈ O := ⟨hi, mem_iInter.mpr (hSelf x)⟩
    let W := pathComponentIn O x.val
    have hsub : W ⊆ O := pathComponentIn_subset
    exact ⟨W,hO.pathComponentIn x.val,isPathConnected_pathComponentIn hx,
      mem_pathComponentIn_self hx,⟨i,hsub.trans inter_subset_left⟩,
      fun k => hsub.trans (inter_subset_right.trans (iInter_subset _ k))⟩
  choose W hW hpW hxW hWV hWT using hw
  obtain ⟨d,hd⟩ := hK.elim_finite_subcover W hW
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hxW ⟨x,hx⟩⟩)
  let e : Fin (Fintype.card d) ≃ d := (Fintype.equivFin d).symm
  let sets : Fin (Fintype.card d) → Set A := fun i => W (e i).val
  refine ⟨⟨Fintype.card d,sets,fun i => hW _,fun i => hpW _,?_,?_,?_⟩⟩
  · intro x hx
    have h := hd hx
    simp only [mem_iUnion] at h
    obtain ⟨i,hi,hxi⟩ := h
    exact mem_iUnion.mpr ⟨e.symm ⟨i,hi⟩,by simpa [sets] using hxi⟩
  · intro i j ⟨z,hi,hj⟩
    let a := (e i).val
    let b := (e j).val
    obtain ⟨k,hak⟩ := hWV a
    have hbU : b.val ∈ U k.val := by
      by_contra hn
      have hz := hWT b k hj
      simp only [test, ite_eq_right hn] at hz
      exact hz (subset_closure (hak hi))
    have hSub : W a ∪ W b ⊆ U k.val := union_subset
      (hak.trans (subset_closure.trans (hclV k.val)))
      (by simpa only [test, ite_eq_left hbU] using hWT b k)
    change PathsAgreeIn (W a ∪ W b)
    intro x y p q hp hq
    exact hAgree k.val p q (hp.trans hSub) (hq.trans hSub)
  · intro i hi
    obtain ⟨k,hki⟩ := hWV (e i).val
    have hiU : sets i ⊆ U k.val := hki.trans (subset_closure.trans (hclV k.val))
    rcases hHigh k.val with h | h
    · exact hiU.trans h
    · obtain ⟨z,hz⟩ := hi
      exact (Set.disjoint_left.mp h (hiU hz.1) hz.2).elim

end Poincare4D.H1.Handle.I3C
