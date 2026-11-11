import IdealNullFactorsOpen
noncomputable section
set_option autoImplicit false
namespace Poincare4D.AnnularLayers
open Set Metric Topology Filter
open Poincare4D.IdealDesign
open DS045CantorGapIntervals

def flipWord (b : Bool) (n : ℕ) : List Bool := List.replicate (n+1) b ++ [!b]

theorem wordMap_replicate (b : Bool) (n : ℕ) (x : ℝ) :
    wordMap (List.replicate n b) x = if b then 1+(x-1)*(1/3)^n else x*(1/3)^n := by
  induction n with
  | zero => cases b <;> simp [wordMap]
  | succ n ih =>
    rw [List.replicate_succ,wordMap_cons_eq,ih,pow_succ]
    cases b <;> simp <;> ring

theorem flip_false_cell (n : ℕ) : cellN (flipWord false n) =
    Icc ((19/10 : ℝ)*(1/3)^(n+2)) ((31/10 : ℝ)*(1/3)^(n+2)) := by
  unfold cellN
  congr 1 <;> simp [flipWord,wordMap_append,wordMap_replicate,wordMap,cellPad,pow_succ] <;> ring

theorem flip_true_cell (n : ℕ) : cellN (flipWord true n) =
    Icc (1-(31/10 : ℝ)*(1/3)^(n+2)) (1-(19/10 : ℝ)*(1/3)^(n+2)) := by
  unfold cellN
  congr 1 <;> simp [flipWord,wordMap_append,wordMap_replicate,wordMap,cellPad,pow_succ] <;> ring

theorem flip_cell_inside (b : Bool) (n : ℕ) : cellN (flipWord b n) ⊆ Ioo (0 : ℝ) 1 := by
  have hp : 0 < (1/3 : ℝ)^(n+2) := pow_pos (by norm_num) _
  have hsmall : (1/3 : ℝ)^(n+2) ≤ 1/9 := by
    have hh := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/3) (by norm_num : (1/3 : ℝ) ≤ 1) (show 2 ≤ n+2 by omega)
    norm_num at hh ⊢
    exact hh
  cases b
  · rw [flip_false_cell]
    intro t ht; constructor <;> nlinarith [ht.1,ht.2]
  · rw [flip_true_cell]
    intro t ht; constructor <;> nlinarith [ht.1,ht.2]

theorem flip_pow_sep {m n : ℕ} (hmn : m < n) :
    (1/3 : ℝ)^(n+2) ≤ (1/3 : ℝ)^(m+2)/3 := by
  have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/3) (by norm_num : (1/3 : ℝ) ≤ 1) (show m+3 ≤ n+2 by omega)
  calc (1/3 : ℝ)^(n+2) ≤ (1/3 : ℝ)^(m+3) := h
    _ = (1/3 : ℝ)^(m+2)/3 := by rw [show m+3=m+2+1 from rfl,pow_succ]; ring

theorem flip_cells_disjoint (i j : Bool × ℕ) (hij : i ≠ j) :
    Disjoint (cellN (flipWord i.1 i.2)) (cellN (flipWord j.1 j.2)) := by
  obtain ⟨b,m⟩ := i
  obtain ⟨c,n⟩ := j
  rw [Set.disjoint_left]
  intro t ht hu
  have hmpos := pow_pos (by norm_num : (0 : ℝ) < 1/3) (m+2)
  have hnpos := pow_pos (by norm_num : (0 : ℝ) < 1/3) (n+2)
  have hmle : (1/3 : ℝ)^(m+2) ≤ 1/9 := by
    convert pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/3) (by norm_num : (1/3 : ℝ) ≤ 1) (show 2 ≤ m+2 by omega) using 1 <;> norm_num
  have hnle : (1/3 : ℝ)^(n+2) ≤ 1/9 := by
    convert pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/3) (by norm_num : (1/3 : ℝ) ≤ 1) (show 2 ≤ n+2 by omega) using 1 <;> norm_num
  cases b <;> cases c
  · rw [flip_false_cell] at ht hu
    have hmn : m ≠ n := fun he => hij (by simp [he])
    rcases lt_or_gt_of_ne hmn with h | h
    · have hh := flip_pow_sep h; nlinarith [ht.1,ht.2,hu.1,hu.2]
    · have hh := flip_pow_sep h; nlinarith [ht.1,ht.2,hu.1,hu.2]
  · rw [flip_false_cell] at ht
    rw [flip_true_cell] at hu
    nlinarith [ht.1,ht.2,hu.1,hu.2]
  · rw [flip_true_cell] at ht
    rw [flip_false_cell] at hu
    nlinarith [ht.1,ht.2,hu.1,hu.2]
  · rw [flip_true_cell] at ht hu
    have hmn : m ≠ n := fun he => hij (by simp [he])
    rcases lt_or_gt_of_ne hmn with h | h
    · have hh := flip_pow_sep h; nlinarith [ht.1,ht.2,hu.1,hu.2]
    · have hh := flip_pow_sep h; nlinarith [ht.1,ht.2,hu.1,hu.2]

theorem flip_cells_locallyFinite :
    LocallyFinite (fun i : Bool × ℕ => Subtype.val ⁻¹' cellN (flipWord i.1 i.2) : (Bool × ℕ) → Set ↥(Ioo (0 : ℝ) 1)) := by
  intro t
  let O : Set ↥(Ioo (0 : ℝ) 1) := {z | (t : ℝ)/2 < z ∧ (z : ℝ) < (1+t)/2}
  have ho : IsOpen O := (isOpen_lt continuous_const continuous_subtype_val).inter
    (isOpen_lt continuous_subtype_val continuous_const)
  have htO : t ∈ O := by
    change (t : ℝ)/2 < (t : ℝ) ∧ (t : ℝ) < (1+t)/2
    constructor <;> linarith [t.2.1,t.2.2]
  have hO : O ∈ 𝓝 t := ho.mem_nhds htO
  have hlim : Tendsto (fun n : ℕ => (31/10 : ℝ)*(1/3)^(n+2)) atTop (𝓝 0) := by
    have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/3) (by norm_num : (1/3 : ℝ) < 1)).mul_const ((1/3 : ℝ)^2)
    have hh0 : Tendsto (fun n : ℕ => (1/3 : ℝ)^n*(1/3)^2) atTop (𝓝 0) := by simpa using hh
    have hh' : Tendsto (fun n : ℕ => (31/10 : ℝ)*((1/3)^n*(1/3)^2)) atTop (𝓝 ((31/10)*0)) := tendsto_const_nhds.mul hh0
    simpa [pow_add] using hh'
  have hd : 0 < min ((t : ℝ)/2) ((1-t)/2) := by apply lt_min <;> linarith [t.2.1,t.2.2]
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hd))
  refine ⟨O,hO,((Set.toFinite (univ : Set Bool)).prod (Set.finite_Iio N)).subset ?_⟩
  rintro ⟨b,n⟩ ⟨z,hz,hzo⟩
  refine ⟨mem_univ _,?_⟩
  change n < N
  by_contra hn
  have hh := hN n (le_of_not_gt hn)
  change (z : ℝ) ∈ cellN (flipWord b n) at hz
  cases b
  · rw [flip_false_cell] at hz
    have hbound := hh.trans_le (min_le_left _ _)
    change (t : ℝ)/2 < (z : ℝ) ∧ (z : ℝ) < (1+t)/2 at hzo
    linarith [hz.2,hzo.1]
  · rw [flip_true_cell] at hz
    have hbound := hh.trans_le (min_le_right _ _)
    change (t : ℝ)/2 < (z : ℝ) ∧ (z : ℝ) < (1+t)/2 at hzo
    linarith [hz.1,hzo.2]
end Poincare4D.AnnularLayers
