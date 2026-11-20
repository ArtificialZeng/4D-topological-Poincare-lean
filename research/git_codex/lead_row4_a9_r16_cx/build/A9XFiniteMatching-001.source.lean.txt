import R4DAssembly

noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace Poincare4D.A9X

variable {I L : Type*} [Fintype I] [DecidableEq I] [DecidableEq L]

private theorem signs_card {s : I → ℤ} (hs : ∀ i, s i = 1 ∨ s i = -1)
    (K : Finset I) (hK : ∑ i ∈ K, s i = 0) :
    (K.filter fun i => s i = 1).card = (K.filter fun i => s i = -1).card := by
  have hneg : K.filter (fun i => ¬ s i = 1) = K.filter (fun i => s i = -1) := by
    ext i
    simp only [Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1,(hs i).resolve_left h.2⟩
    · rintro ⟨hi,hn⟩
      exact ⟨hi,by rw [hn]; norm_num⟩
  have hposSum : ∑ i ∈ K.filter (fun i => s i = 1), s i =
      ((K.filter fun i => s i = 1).card : ℤ) := by
    calc
      ∑ i ∈ K.filter (fun i => s i = 1), s i = ∑ _i ∈ K.filter (fun i => s i = 1), (1 : ℤ) :=
        Finset.sum_congr rfl fun _ h => (Finset.mem_filter.mp h).2
      _ = _ := by simp
  have hnegSum : ∑ i ∈ K.filter (fun i => s i = -1), s i =
      -((K.filter fun i => s i = -1).card : ℤ) := by
    calc
      ∑ i ∈ K.filter (fun i => s i = -1), s i = ∑ _i ∈ K.filter (fun i => s i = -1), (-1 : ℤ) :=
        Finset.sum_congr rfl fun _ h => (Finset.mem_filter.mp h).2
      _ = _ := by simp
  have h := Finset.sum_filter_add_sum_filter_not K (fun i => s i = 1) s
  rw [hneg,hposSum,hnegSum,hK] at h
  exact_mod_cast (by linarith : ((K.filter fun i => s i = 1).card : ℤ) =
    ((K.filter fun i => s i = -1).card : ℤ))

/-- A labelwise cancellation determines an involution on a finite set
with no fixed points among the surviving signed indices. -/
theorem balancedMatching (s : I → ℤ) (label : I → L) (K : Finset I)
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hK : ∀ g, ∑ i ∈ K.filter (fun i => label i = g), s i = 0) :
    ∃ partner : I → I, Function.Involutive partner ∧
      (∀ i, partner i = i ↔ i ∉ K) ∧
      (∀ i, label (partner i) = label i) ∧
      ∀ i ∈ K, s (partner i) = -s i := by
  classical
  let P (g : L) := (K.filter fun i => label i = g).filter fun i => s i = 1
  let N (g : L) := (K.filter fun i => label i = g).filter fun i => s i = -1
  let e (g : L) : P g ≃ N g := Finset.equivOfCardEq (signs_card hs _ (hK g))
  have hp (g : L) (i : I) : i ∈ P g ↔ i ∈ K ∧ label i = g ∧ s i = 1 := by
    simp [P,and_assoc]
  have hn (g : L) (i : I) : i ∈ N g ↔ i ∈ K ∧ label i = g ∧ s i = -1 := by
    simp [N,and_assoc]
  let partner (i : I) : I :=
    if hi : i ∈ K then
      if h : s i = 1 then
        (e (label i) ⟨i,(hp _ _).mpr ⟨hi,rfl,h⟩⟩).val
      else
        ((e (label i)).symm ⟨i,(hn _ _).mpr ⟨hi,rfl,(hs i).resolve_left h⟩⟩).val
    else i
  have p_eval (g : L) (i : P g) : partner i.val = (e g i).val := by
    rcases i with ⟨i,hiP⟩
    obtain ⟨hi,hg,hs⟩ := (hp g i).mp hiP
    subst g
    simp only [partner,dite_eq_left hi,dite_eq_left hs]
  have n_eval (g : L) (i : N g) : partner i.val = ((e g).symm i).val := by
    rcases i with ⟨i,hiN⟩
    obtain ⟨hi,hg,hs⟩ := (hn g i).mp hiN
    have hne : s i ≠ 1 := by rw [hs]; norm_num
    subst g
    simp only [partner,dite_eq_left hi,dite_eq_right hne]
  have actual (i : I) (hi : i ∈ K) :
      partner (partner i) = i ∧ label (partner i) = label i ∧ s (partner i) = -s i := by
    rcases hs i with hiS | hiS
    · let x : P (label i) := ⟨i,(hp _ _).mpr ⟨hi,rfl,hiS⟩⟩
      let y := e (label i) x
      have hxy : partner i = y.val := p_eval _ x
      rw [hxy]
      refine ⟨?_,((hn _ _).mp y.property).2.1,?_⟩
      · simpa [y,x] using n_eval (label i) y
      · rw [hiS]
        exact ((hn _ _).mp y.property).2.2
    · let x : N (label i) := ⟨i,(hn _ _).mpr ⟨hi,rfl,hiS⟩⟩
      let y := (e (label i)).symm x
      have hxy : partner i = y.val := n_eval _ x
      rw [hxy]
      refine ⟨?_,((hp _ _).mp y.property).2.1,?_⟩
      · simpa [y,x] using p_eval (label i) y
      · rw [hiS,neg_neg]
        exact ((hp _ _).mp y.property).2.2
  have fixed (i : I) (hi : i ∉ K) : partner i = i := dite_eq_right hi
  refine ⟨partner, ?_, ?_, ?_, fun i hi => (actual i hi).2.2⟩
  · intro i
    by_cases hi : i ∈ K
    · exact (actual i hi).1
    · rw [fixed i hi, fixed i hi]
  · intro i
    refine ⟨?_, fixed i⟩
    intro h hi
    have hsign := (actual i hi).2.2
    rw [h] at hsign
    rcases hs i with h | h <;> rw [h] at hsign <;> norm_num at hsign
  · intro i
    by_cases hi : i ∈ K
    · exact (actual i hi).2.1
    · rw [fixed i hi]

end Poincare4D.A9X
