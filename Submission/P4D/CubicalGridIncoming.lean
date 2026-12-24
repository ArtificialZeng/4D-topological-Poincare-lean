import Submission.P4D.Port436
import Submission.P4D.LashofHandleContract

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual closed rectangular-grid cells and their entire incoming overlaps.
The ordering is time first, then spatial coordinates, with no compatibility input. -/
noncomputable section
set_option autoImplicit false
open Set Topology Function LashofHandleContract

namespace LashofCubicalGrid

abbrev GridIndex (k N : ℕ) := Fin (k+1) → Fin N

/-- Coordinate0 is time; the other coordinates are the original spatial cube. -/
def timeFirst (k : ℕ) : (Cube k × unitInterval) ≃ₜ Cube (k+1) where
  toFun z := Fin.cons z.2 z.1
  invFun x := (Fin.tail x,x 0)
  left_inv z := rfl
  right_inv x := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  continuous_toFun := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_snd
    · exact (continuous_apply j).comp continuous_fst
  continuous_invFun := by
    apply Continuous.prodMk
    · exact continuous_pi (fun i => continuous_apply i.succ)
    · exact continuous_apply 0

@[simp] theorem timeFirst_time (k : ℕ) (z : Cube k × unitInterval) :
    timeFirst k z 0 = z.2 := rfl
@[simp] theorem timeFirst_space (k : ℕ) (z : Cube k × unitInterval) (i : Fin k) :
    timeFirst k z i.succ = z.1 i := rfl

/-- The literal lexicographic order, with the first coordinate=time. -/
def Earlier {k N : ℕ} (b a : GridIndex k N) : Prop :=
  ∃ j : Fin (k+1), (∀ i, i < j → b i = a i) ∧ (b j : ℕ) < a j

theorem earlier_irrefl {k N : ℕ} (a : GridIndex k N) : ¬ Earlier a a := by
  rintro ⟨j,_,h⟩
  exact (lt_irrefl (a j : ℕ)) h

theorem earlier_trans {k N : ℕ} {a b c : GridIndex k N}
    (hab : Earlier a b) (hbc : Earlier b c) : Earlier a c := by
  obtain ⟨i,hi,ha⟩ := hab
  obtain ⟨j,hj,hb⟩ := hbc
  rcases lt_trichotomy i j with hij | rfl | hji
  · refine ⟨i,fun l hl => (hi l hl).trans (hj l (hl.trans hij)),?_⟩
    simpa only [hj i hij] using ha
  · exact ⟨i,fun l hl => (hi l hl).trans (hj l hl),ha.trans hb⟩
  · refine ⟨j,fun l hl => (hi l (hl.trans hji)).trans (hj l hl),?_⟩
    simpa only [hi j hji] using hb

/-- Every two different grid indices have an actual first differing coordinate. -/
theorem earlier_or_eq_or_reverse {k N : ℕ} (a b : GridIndex k N) :
    Earlier a b ∨ a = b ∨ Earlier b a := by
  classical
  by_cases he : a = b
  · exact Or.inr (Or.inl he)
  let S : Finset (Fin (k+1)) := Finset.univ.filter (fun i => a i ≠ b i)
  have hS : S.Nonempty := by
    by_contra hn
    apply he
    funext i
    by_contra hi
    exact hn ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let j := S.min' hS
  have hj : a j ≠ b j := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hp (i : Fin (k+1)) (hi : i < j) : a i = b i := by
    by_contra hn
    have hm : j ≤ i := Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    exact (not_lt.mpr hm) hi
  rcases lt_or_gt_of_ne (Fin.val_ne_iff.mpr hj) with hab | hba
  · exact Or.inl ⟨j,hp,hab⟩
  · exact Or.inr (Or.inr ⟨j,fun i hi => (hp i hi).symm,hba⟩)

/-- All coordinates of the actual CLOSED cell, including every shared face. -/
def cell {k N : ℕ} (a : GridIndex k N) : Set (Cube (k+1)) :=
  {x | ∀ i, (a i : ℝ) ≤ (N : ℝ)*(x i : ℝ) ∧ (N : ℝ)*(x i : ℝ) ≤ (a i : ℝ)+1}

theorem isClosed_cell {k N : ℕ} (a : GridIndex k N) : IsClosed (cell a) := by
  have hc (i : Fin (k+1)) : Continuous (fun x : Cube (k+1) => (N : ℝ)*(x i : ℝ)) := by fun_prop
  have h : IsClosed (⋂ i : Fin (k+1),
      {x : Cube (k+1) | (a i : ℝ) ≤ (N : ℝ)*(x i : ℝ) ∧
        (N : ℝ)*(x i : ℝ) ≤ (a i : ℝ)+1}) :=
    isClosed_iInter (fun i => (isClosed_le continuous_const (hc i)).inter
      (isClosed_le (hc i) continuous_const))
  simpa only [cell,Set.iInter_ofPred] using h

theorem isCompact_cell {k N : ℕ} (a : GridIndex k N) : IsCompact (cell a) :=
  (isClosed_cell a).isCompact

/-- A concrete index for every point, including the coordinate value1. -/
def cellIndex {k N : ℕ} (hN : 0 < N) (x : Cube (k+1)) : GridIndex k N :=
  fun i => ⟨min ⌊(N : ℝ)*(x i : ℝ)⌋₊ (N-1),by
    have hpred : N-1 < N := by omega
    exact lt_of_le_of_lt (min_le_right _ _) hpred⟩

theorem mem_cell_cellIndex {k N : ℕ} (hN : 0 < N) (x : Cube (k+1)) :
    x ∈ cell (cellIndex hN x) := by
  intro i
  have hNR : (0 : ℝ) ≤ N := by positivity
  have hy : 0 ≤ (N : ℝ)*(x i : ℝ) := mul_nonneg hNR (x i).property.1
  have hyN : (N : ℝ)*(x i : ℝ) ≤ N := by nlinarith [(x i).property.2]
  change ((min ⌊(N : ℝ)*(x i : ℝ)⌋₊ (N-1) : ℕ) : ℝ) ≤ _ ∧ _ ≤
    ((min ⌊(N : ℝ)*(x i : ℝ)⌋₊ (N-1) : ℕ) : ℝ)+1
  constructor
  · exact (show ((min ⌊(N : ℝ)*(x i : ℝ)⌋₊ (N-1) : ℕ) : ℝ) ≤
      (⌊(N : ℝ)*(x i : ℝ)⌋₊ : ℝ) by exact_mod_cast (min_le_left _ _)).trans (Nat.floor_le hy)
  · by_cases hm : ⌊(N : ℝ)*(x i : ℝ)⌋₊ ≤ N-1
    · rw [min_eq_left hm]
      exact (Nat.lt_floor_add_one _).le
    · rw [min_eq_right (le_of_not_ge hm)]
      have hpred : ((N-1 : ℕ) : ℝ)+1 = N := by
        exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ N))
      rw [hpred]
      exact hyN

/-- The actual finite closed-cell family covers the WHOLE original cube. -/
theorem iUnion_cell_eq_univ {k N : ℕ} (hN : 0 < N) :
    (⋃ a : GridIndex k N, cell a) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  exact Set.mem_iUnion.mpr ⟨cellIndex hN x,mem_cell_cellIndex hN x⟩

def originalFront (k : ℕ) : Set (Cube (k+1)) := {x | x 0 = 0}

def earlierUnion {k N : ℕ} (a : GridIndex k N) : Set (Cube (k+1)) :=
  {x | ∃ b : GridIndex k N, Earlier b a ∧ x ∈ cell b}

/-- The bottom time facet is always incoming; spatial facets require positive index. -/
def incomingFacets {k N : ℕ} (a : GridIndex k N) : Set (Cube (k+1)) :=
  {x | x ∈ cell a ∧ ((N : ℝ)*(x 0 : ℝ) = (a 0 : ℝ) ∨
    ∃ i : Fin k, 0 < (a i.succ : ℕ) ∧ (N : ℝ)*(x i.succ : ℝ) = (a i.succ : ℝ))}

private def previousIndex {k N : ℕ} (a : GridIndex k N) (j : Fin (k+1))
    (_hj : 0 < (a j : ℕ)) : GridIndex k N :=
  Function.update a j ⟨(a j : ℕ)-1,by have := (a j).isLt; omega⟩

private theorem previousIndex_earlier {k N : ℕ} (a : GridIndex k N) (j : Fin (k+1))
    (hj : 0 < (a j : ℕ)) : Earlier (previousIndex a j hj) a := by
  refine ⟨j,?_,?_⟩
  · intro i hi
    exact Function.update_of_ne (ne_of_lt hi) _ _
  · simp only [previousIndex,Function.update_self]
    omega

private theorem mem_previousIndex {k N : ℕ} (a : GridIndex k N) (j : Fin (k+1))
    (hj : 0 < (a j : ℕ)) {x : Cube (k+1)} (hx : x ∈ cell a)
    (hface : (N : ℝ)*(x j : ℝ) = (a j : ℝ)) :
    x ∈ cell (previousIndex a j hj) := by
  intro i
  by_cases hi : i = j
  · subst i
    have hc : (((a j : ℕ)-1 : ℕ) : ℝ)+1 = (a j : ℝ) := by
      exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ (a j : ℕ)))
    simp only [previousIndex,Function.update_self]
    change (((a j : ℕ)-1 : ℕ) : ℝ) ≤ (N : ℝ)*(x j : ℝ) ∧
      (N : ℝ)*(x j : ℝ) ≤ (((a j : ℕ)-1 : ℕ) : ℝ)+1
    rw [hface]
    exact ⟨by linarith,by linarith⟩
  · simpa only [previousIndex,Function.update_of_ne hi] using hx i

/-- Exact actual incoming overlap, not an assumed compatible parameter cover. -/
theorem cell_inter_previous_eq_incoming {k N : ℕ} (hN : 0 < N)
    (a : GridIndex k N) :
    cell a ∩ (originalFront k ∪ earlierUnion a) = incomingFacets a := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  ext x
  constructor
  · rintro ⟨hx,hfront | ⟨b,⟨j,hbefore,hba⟩,hb⟩⟩
    · refine ⟨hx,Or.inl ?_⟩
      change x 0 = 0 at hfront
      have ha := (hx 0).1
      rw [hfront] at ha
      have ha0R : (a 0 : ℝ) = 0 := by
        apply le_antisymm
        · simpa using ha
        · exact_mod_cast (Nat.zero_le (a 0 : ℕ))
      have ha0 : (a 0 : ℕ) = 0 := by exact_mod_cast ha0R
      simp [hfront,ha0]
    · have hnat : (b j : ℕ)+1 ≤ a j := by omega
      have hreal : (b j : ℝ)+1 ≤ (a j : ℝ) := by exact_mod_cast hnat
      have hface : (N : ℝ)*(x j : ℝ) = (a j : ℝ) :=
        le_antisymm ((hb j).2.trans hreal) (hx j).1
      have hpos : 0 < (a j : ℕ) := by omega
      refine ⟨hx,?_⟩
      revert hpos hface
      refine Fin.cases ?_ (fun i => ?_) j
      · intro hface _; exact Or.inl hface
      · intro hface hpos; exact Or.inr ⟨i,hpos,hface⟩
  · rintro ⟨hx,ht | ⟨i,hpos,hface⟩⟩
    · refine ⟨hx,?_⟩
      by_cases hz : (a 0 : ℕ) = 0
      · left
        change x 0 = 0
        apply Subtype.ext
        change (x 0 : ℝ) = 0
        have he : (N : ℝ)*(x 0 : ℝ) = 0 := by simpa [hz] using ht
        exact (mul_eq_zero.mp he).resolve_left hNR.ne'
      · right
        have hp : 0 < (a 0 : ℕ) := by omega
        exact ⟨previousIndex a 0 hp,previousIndex_earlier a 0 hp,
          mem_previousIndex a 0 hp hx ht⟩
    · exact ⟨hx,Or.inr ⟨previousIndex a i.succ hpos,
        previousIndex_earlier a i.succ hpos,mem_previousIndex a i.succ hpos hx hface⟩⟩

/-- The SAME closed grid cell in the original Cube k×I parameter coordinates. -/
def parameterCell {k N : ℕ} (a : GridIndex k N) : Set (Cube k × unitInterval) :=
  timeFirst k ⁻¹' cell a

/-- Whole overlap transported to the actual recorded parameter pair. -/
theorem parameterCell_inter_previous {k N : ℕ} (hN : 0 < N) (a : GridIndex k N) :
    parameterCell a ∩ (Set.range (front k) ∪
      {z | ∃ b : GridIndex k N, Earlier b a ∧ z ∈ parameterCell b}) =
    {z | z ∈ parameterCell a ∧ ((N : ℝ)*(z.2 : ℝ) = (a 0 : ℝ) ∨
      ∃ i : Fin k, 0 < (a i.succ : ℕ) ∧ (N : ℝ)*(z.1 i : ℝ) = (a i.succ : ℝ))} := by
  have h := cell_inter_previous_eq_incoming hN a
  ext z
  have he := Set.ext_iff.mp h (timeFirst k z)
  change (z ∈ parameterCell a ∧ (z.2 = 0 ∨
    ∃ b : GridIndex k N, Earlier b a ∧ z ∈ parameterCell b)) ↔
    (z ∈ parameterCell a ∧ ((N : ℝ)*(z.2 : ℝ) = (a 0 : ℝ) ∨
      ∃ i : Fin k, 0 < (a i.succ : ℕ) ∧ (N : ℝ)*(z.1 i : ℝ) = (a i.succ : ℝ))) at he
  have hf : z ∈ Set.range (front k) ↔ z.2 = 0 := by
    constructor
    · rintro ⟨p,rfl⟩
      rfl
    · intro hz
      exact ⟨z.1,Prod.ext rfl hz.symm⟩
  simpa only [mem_inter_iff,mem_union,mem_ofPred_eq,hf] using he

end LashofCubicalGrid
