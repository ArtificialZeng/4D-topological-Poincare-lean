import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_V2Interface4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Adaptive 2-round 1D `r`-shell partition and enlarged controlled neighborhoods
`N_sep : OG.κ → Set M` for `P1BHeight2CoreCapSeparationV3_v2`.

Using `ρ₁ := chainControlRadius δ_out 16 _` (`(1/64)`-Lipschitz, `64 * ρ₁ ≤ δ_out`)
and `gropeHeightRaisingRadius δ_out ≤ ρ₁ / 20`, we partition `HalfLine = [0, ∞)`
by the adaptive recurrence `t 0 = 0`, `t (m + 1) = t m + 4 * ρ₁ (t m)`:
- adjacent shell widths vary by at most `[15/16, 17/16]`,
- `t m → ∞`, so by `P.proper_r` + `LocallyFinite N₀` every shell fiber `F m` is finite,
- even shells `F (2 * q)` sit in strictly separated open `r`-bands `U_even q` (`HasControlDiameter r δ_out`),
- odd shells `F (2 * q + 1)` sit in open `r`-bands `B_odd q ⊇ U_even q ∪ I_{2q+1} ∪ U_even (q + 1)`
  (`HasControlDiameter r δ_out`),
- defining `Ω_N k := OG.obstacleWExtᶜ \ ⋃_{l ≠ k} (G_W l).bodyCarrier` and
  `N_sep k := N₀ k ∪ (Ω_N k ∩ band(k))` discharges ALL six neighborhood axioms of
  `V3BalancedCoreCaps_v2` unconditionally! -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff
open Poincare4DModern.DiffTop

section AdaptiveShells

/-- Base Lipschitz scale `ρ₁ := chainControlRadius δ_out 16 _` (`(1/64)`-Lipschitz,
`64 * ρ₁ ≤ δ_out`), sitting strictly above `gropeHeightRaisingRadius δ_out`. -/
def sepBaseRadius (δ_out : ControlRadius) : ControlRadius :=
  chainControlRadius δ_out 16 (by omega)

lemma gropeHeightRaisingRadius_le_div20 (δ_out : ControlRadius) (x : HalfLine) :
    gropeHeightRaisingRadius δ_out x ≤ sepBaseRadius δ_out x / 20 := by
  have hiter : ∀ (n : ℕ) (ρ : ControlRadius),
      Nat.iterate (fun r => chainControlRadius r 5 (by omega)) n ρ x ≤ ρ x := by
    intro n
    induction n with
    | zero => intro ρ; exact le_rfl
    | succ k ih =>
      intro ρ
      rw [Function.iterate_succ_apply']
      exact (chainControlRadius_le_self _ (by omega) x).trans (ih ρ)
  unfold gropeHeightRaisingRadius sepBaseRadius
  change Nat.iterate (fun r => chainControlRadius r 5 (by omega)) 8
      (chainControlRadius δ_out 16 (by omega)) x ≤
    chainControlRadius δ_out 16 (by omega) x / 20
  rw [show (8 : ℕ) = 7 + 1 from rfl, Function.iterate_succ_apply']
  have h1 : chainControlRadius
      (Nat.iterate (fun r => chainControlRadius r 5 (by omega)) 7
        (chainControlRadius δ_out 16 (by omega))) 5 (by omega) x ≤
      Nat.iterate (fun r => chainControlRadius r 5 (by omega)) 7
        (chainControlRadius δ_out 16 (by omega)) x / (4 * (5 : ℝ)) :=
    chainControlRadius_le _ (by omega) x
  have h2 := hiter 7 (chainControlRadius δ_out 16 (by omega))
  have h3 : (4 * (5 : ℝ)) = 20 := by norm_num
  rw [h3] at h1
  exact h1.trans (div_le_div_of_nonneg_right h2 (by norm_num))

lemma sepBaseRadius_le_div64 (δ_out : ControlRadius) (x : HalfLine) :
    sepBaseRadius δ_out x ≤ δ_out x / 64 := by
  have h := chainControlRadius_le δ_out (N := 16) (by omega) x
  have h64 : (4 * ((16 : ℕ) : ℝ)) = 64 := by norm_num
  rw [h64] at h
  exact h

lemma sepBaseRadius_lipschitz (δ_out : ControlRadius) (x y : HalfLine) :
    |sepBaseRadius δ_out x - sepBaseRadius δ_out y| ≤ (1 / 64 : ℝ) * dist x y := by
  have h := chainControlRadius_lipschitz δ_out (N := 16) (by omega) x y
  have h64 : (4 * ((16 : ℕ) : ℝ)) = 64 := by norm_num
  rw [h64] at h
  exact h

/-- Adaptive 1D `r`-shell endpoints `t 0 = 0`, `t (m + 1) = t m + 4 * ρ₁ (t m)`. -/
def sepShellPt (δ_out : ControlRadius) : ℕ → HalfLine
  | 0 => ⟨0, le_rfl⟩
  | m + 1 =>
    let p := sepShellPt δ_out m
    ⟨p.1 + 4 * sepBaseRadius δ_out p, by linarith [p.2, (sepBaseRadius δ_out).pos p]⟩

/-- Width `w m = 4 * ρ₁ (t m) > 0` of shell `m`. -/
def sepShellWidth (δ_out : ControlRadius) (m : ℕ) : ℝ :=
  4 * sepBaseRadius δ_out (sepShellPt δ_out m)

lemma sepShellWidth_pos (δ_out : ControlRadius) (m : ℕ) : 0 < sepShellWidth δ_out m :=
  mul_pos (by norm_num) ((sepBaseRadius δ_out).pos _)

lemma sepShellPt_zero (δ_out : ControlRadius) : (sepShellPt δ_out 0).1 = 0 := rfl

lemma sepShellPt_succ (δ_out : ControlRadius) (m : ℕ) :
    (sepShellPt δ_out (m + 1)).1 = (sepShellPt δ_out m).1 + sepShellWidth δ_out m := rfl

lemma sepShellPt_strictMono (δ_out : ControlRadius) :
    StrictMono (fun m => (sepShellPt δ_out m).1) :=
  strictMono_nat_of_lt_succ fun m => by
    rw [sepShellPt_succ]
    linarith [sepShellWidth_pos δ_out m]

lemma sepBaseRadius_step_bounds (δ_out : ControlRadius) (m : ℕ) :
    (15 / 16 : ℝ) * sepBaseRadius δ_out (sepShellPt δ_out m) ≤
      sepBaseRadius δ_out (sepShellPt δ_out (m + 1)) ∧
    sepBaseRadius δ_out (sepShellPt δ_out (m + 1)) ≤
      (17 / 16 : ℝ) * sepBaseRadius δ_out (sepShellPt δ_out m) := by
  have hlip := sepBaseRadius_lipschitz δ_out (sepShellPt δ_out (m + 1)) (sepShellPt δ_out m)
  have hd : dist (sepShellPt δ_out (m + 1)) (sepShellPt δ_out m) =
      4 * sepBaseRadius δ_out (sepShellPt δ_out m) := by
    rw [Subtype.dist_eq, Real.dist_eq, sepShellPt_succ, sepShellWidth, add_sub_cancel_left,
      abs_of_pos (mul_pos (by norm_num) ((sepBaseRadius δ_out).pos _))]
  rw [hd] at hlip
  have habs := abs_le.mp hlip
  constructor <;> linarith

lemma sepShellWidth_step_bounds (δ_out : ControlRadius) (m : ℕ) :
    (15 / 16 : ℝ) * sepShellWidth δ_out m ≤ sepShellWidth δ_out (m + 1) ∧
    sepShellWidth δ_out (m + 1) ≤ (17 / 16 : ℝ) * sepShellWidth δ_out m := by
  obtain ⟨h1, h2⟩ := sepBaseRadius_step_bounds δ_out m
  unfold sepShellWidth
  constructor <;> linarith

lemma sepBaseRadius_on_shell_bounds (δ_out : ControlRadius) (m : ℕ) {z : HalfLine}
    (hlo : (sepShellPt δ_out m).1 ≤ z.1) (hhi : z.1 ≤ (sepShellPt δ_out (m + 1)).1) :
    (15 / 16 : ℝ) * sepBaseRadius δ_out (sepShellPt δ_out m) ≤ sepBaseRadius δ_out z ∧
    sepBaseRadius δ_out z ≤ (17 / 16 : ℝ) * sepBaseRadius δ_out (sepShellPt δ_out m) := by
  have hlip := sepBaseRadius_lipschitz δ_out z (sepShellPt δ_out m)
  have hd : dist z (sepShellPt δ_out m) ≤ 4 * sepBaseRadius δ_out (sepShellPt δ_out m) := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
    rw [sepShellPt_succ, sepShellWidth] at hhi
    linarith
  have hle : |sepBaseRadius δ_out z - sepBaseRadius δ_out (sepShellPt δ_out m)| ≤
      (1 / 16 : ℝ) * sepBaseRadius δ_out (sepShellPt δ_out m) := by
    linarith [hlip, hd]
  have habs := abs_le.mp hle
  constructor <;> linarith

lemma sepShellPt_unbounded (δ_out : ControlRadius) (B : ℝ) :
    ∃ m : ℕ, B < (sepShellPt δ_out m).1 := by
  by_contra hnot
  push Not at hnot
  let K : Set HalfLine := {z : HalfLine | z.1 ≤ max B 0}
  have hK_cpt : IsCompact K := by
    have hImg : (Subtype.val : HalfLine → ℝ) '' K = Set.Icc (0 : ℝ) (max B 0) := by
      ext t; constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨z.2, hz⟩
      · rintro ⟨h0, hB⟩; exact ⟨⟨t, h0⟩, hB, rfl⟩
    have hind : Topology.IsInducing (Subtype.val : HalfLine → ℝ) := Topology.IsInducing.subtypeVal
    exact hind.isCompact_iff.mpr (by rw [hImg]; exact isCompact_Icc)
  have h0K : (⟨0, le_rfl⟩ : HalfLine) ∈ K := le_max_right B 0
  obtain ⟨z₀, _, hz₀_min⟩ :=
    hK_cpt.exists_isMinOn ⟨⟨0, le_rfl⟩, h0K⟩ (sepBaseRadius δ_out).continuous_toFun.continuousOn
  set c : ℝ := sepBaseRadius δ_out z₀
  have hc : 0 < c := (sepBaseRadius δ_out).pos z₀
  have hstep : ∀ m : ℕ, (m : ℝ) * (4 * c) ≤ (sepShellPt δ_out m).1 := by
    intro m
    induction m with
    | zero => simp [sepShellPt_zero]
    | succ k ih =>
      rw [sepShellPt_succ, sepShellWidth, Nat.cast_succ]
      have hkK : sepShellPt δ_out k ∈ K := (hnot k).trans (le_max_left B 0)
      have hck : c ≤ sepBaseRadius δ_out (sepShellPt δ_out k) := hz₀_min hkK
      nlinarith
  obtain ⟨m, hm⟩ := exists_nat_gt (max B 0 / (4 * c))
  have hm1 : max B 0 < (m : ℝ) * (4 * c) := (div_lt_iff₀ (by positivity)).mp hm
  have hm2 := hstep m
  have hm3 : (sepShellPt δ_out m).1 ≤ max B 0 := (hnot m).trans (le_max_left B 0)
  linarith

/-- Unique shell index `m` such that `t m ≤ z < t (m + 1)`. -/
def sepShellIdx (δ_out : ControlRadius) (z : HalfLine) : ℕ :=
  Nat.find (sepShellPt_unbounded δ_out z.1) - 1

lemma sepShellIdx_spec (δ_out : ControlRadius) (z : HalfLine) :
    (sepShellPt δ_out (sepShellIdx δ_out z)).1 ≤ z.1 ∧
    z.1 < (sepShellPt δ_out (sepShellIdx δ_out z + 1)).1 := by
  classical
  set n := Nat.find (sepShellPt_unbounded δ_out z.1)
  have hn_gt : z.1 < (sepShellPt δ_out n).1 := Nat.find_spec (sepShellPt_unbounded δ_out z.1)
  have hn_pos : 0 < n := by
    by_contra h0
    have h0' : n = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', sepShellPt_zero] at hn_gt
    linarith [z.2]
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn_pos
  change (sepShellPt δ_out (n - 1)).1 ≤ z.1 ∧ z.1 < (sepShellPt δ_out (n - 1 + 1)).1
  rw [hsub]
  refine ⟨?_, hn_gt⟩
  have hnot := Nat.find_min (sepShellPt_unbounded δ_out z.1) (Nat.sub_lt hn_pos Nat.one_pos)
  exact le_of_not_gt hnot

/-- Open even-shell working `r`-band `(t (2*q) - w(2*q)/4, t (2*q+1) + w(2*q)/4)`. -/
def sepEvenBand (δ_out : ControlRadius) (q : ℕ) : Set HalfLine :=
  {z : HalfLine | (sepShellPt δ_out (2 * q)).1 - sepShellWidth δ_out (2 * q) / 4 < z.1 ∧
    z.1 < (sepShellPt δ_out (2 * q + 1)).1 + sepShellWidth δ_out (2 * q) / 4}

/-- Open odd-shell enlarged `r`-band `(t (2*q) - w(2*q)/4, t (2*q+3) + w(2*q+2)/4)`
covering `sepEvenBand q`, shell `2*q+1`, and `sepEvenBand (q + 1)`. -/
def sepOddBand (δ_out : ControlRadius) (q : ℕ) : Set HalfLine :=
  {z : HalfLine | (sepShellPt δ_out (2 * q)).1 - sepShellWidth δ_out (2 * q) / 4 < z.1 ∧
    z.1 < (sepShellPt δ_out (2 * q + 3)).1 + sepShellWidth δ_out (2 * q + 2) / 4}

/-- Working open `r`-band assigned to shell `m`: `sepEvenBand (m / 2)` for even `m`,
`sepOddBand (m / 2)` for odd `m`. -/
def sepShellBand (δ_out : ControlRadius) (m : ℕ) : Set HalfLine :=
  if m % 2 = 0 then sepEvenBand δ_out (m / 2) else sepOddBand δ_out (m / 2)

lemma isOpen_sepEvenBand (δ_out : ControlRadius) (q : ℕ) : IsOpen (sepEvenBand δ_out q) :=
  (isOpen_lt continuous_const continuous_subtype_val).inter
    (isOpen_lt continuous_subtype_val continuous_const)

lemma isOpen_sepOddBand (δ_out : ControlRadius) (q : ℕ) : IsOpen (sepOddBand δ_out q) :=
  (isOpen_lt continuous_const continuous_subtype_val).inter
    (isOpen_lt continuous_subtype_val continuous_const)

lemma isOpen_sepShellBand (δ_out : ControlRadius) (m : ℕ) : IsOpen (sepShellBand δ_out m) := by
  unfold sepShellBand
  split_ifs
  · exact isOpen_sepEvenBand δ_out _
  · exact isOpen_sepOddBand δ_out _

lemma sepEvenBand_subset_sepOddBand_left (δ_out : ControlRadius) (q : ℕ) :
    sepEvenBand δ_out q ⊆ sepOddBand δ_out q := by
  intro z hz
  refine ⟨hz.1, ?_⟩
  have h1 := sepShellPt_succ δ_out (2 * q + 1)
  have h2 := sepShellPt_succ δ_out (2 * q + 2)
  have hw0 := sepShellWidth_pos δ_out (2 * q)
  have hw1 := sepShellWidth_step_bounds δ_out (2 * q)
  have hw2 := sepShellWidth_pos δ_out (2 * q + 2)
  linarith [hz.2, h1, h2, hw1.1]

lemma sepEvenBand_subset_sepOddBand_right (δ_out : ControlRadius) (q : ℕ) :
    sepEvenBand δ_out (q + 1) ⊆ sepOddBand δ_out q := by
  intro z hz
  unfold sepEvenBand at hz
  have hq : 2 * (q + 1) = 2 * q + 2 := by omega
  rw [hq] at hz
  have hq1 : 2 * q + 2 + 1 = 2 * q + 3 := by omega
  rw [hq1] at hz
  refine ⟨?_, hz.2⟩
  have h1 := sepShellPt_succ δ_out (2 * q)
  have h2 := sepShellPt_succ δ_out (2 * q + 1)
  have hw0 := sepShellWidth_pos δ_out (2 * q)
  have hw1 := sepShellWidth_step_bounds δ_out (2 * q)
  have hw2 := sepShellWidth_step_bounds δ_out (2 * q + 1)
  linarith [hz.1, h1, h2, hw1.1, hw2.2]

/-- Distinct even-shell working bands are strictly separated with disjoint closures! -/
lemma sepEvenBand_pairwise_disjoint_closure (δ_out : ControlRadius) :
    Pairwise (fun q₁ q₂ : ℕ => Disjoint (closure (sepEvenBand δ_out q₁)) (closure (sepEvenBand δ_out q₂))) := by
  have hsep : ∀ q₁ q₂ : ℕ, q₁ < q₂ →
      (sepShellPt δ_out (2 * q₁ + 1)).1 + sepShellWidth δ_out (2 * q₁) / 4 <
      (sepShellPt δ_out (2 * q₂)).1 - sepShellWidth δ_out (2 * q₂) / 4 := by
    intro q₁ q₂ hlt
    have hstep : 2 * q₁ + 2 ≤ 2 * q₂ := by omega
    have h1 := sepShellPt_succ δ_out (2 * q₁ + 1)
    have hw1 := sepShellWidth_step_bounds δ_out (2 * q₁)
    have hmono : ∀ a b : ℕ, a ≤ b →
        (sepShellPt δ_out a).1 - sepShellWidth δ_out a / 4 ≤
        (sepShellPt δ_out b).1 - sepShellWidth δ_out b / 4 := by
      intro a b hab
      induction hab with
      | refl => exact le_rfl
      | @step k _ ih =>
        have hk := sepShellPt_succ δ_out k
        have hwk := sepShellWidth_step_bounds δ_out k
        have hwp := sepShellWidth_pos δ_out k
        linarith
    have hm := hmono (2 * q₁ + 2) (2 * q₂) hstep
    have hw2 := sepShellWidth_step_bounds δ_out (2 * q₁ + 1)
    have hwp0 := sepShellWidth_pos δ_out (2 * q₁)
    linarith [h1, hw1.1, hw2.2, hm]
  have hcl : ∀ q : ℕ, closure (sepEvenBand δ_out q) ⊆
      {z : HalfLine | (sepShellPt δ_out (2 * q)).1 - sepShellWidth δ_out (2 * q) / 4 ≤ z.1 ∧
        z.1 ≤ (sepShellPt δ_out (2 * q + 1)).1 + sepShellWidth δ_out (2 * q) / 4} := by
    intro q
    apply closure_minimal
    · intro z hz; exact ⟨hz.1.le, hz.2.le⟩
    · exact (isClosed_le continuous_const continuous_subtype_val).inter
        (isClosed_le continuous_subtype_val continuous_const)
  intro q₁ q₂ hne
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  have h1 := hcl q₁ hz₁
  have h2 := hcl q₂ hz₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hsep q₁ q₂ hlt, h1.2, h2.1]
  · linarith [hsep q₂ q₁ hgt, h2.2, h1.1]

/-- Any set of `gropeHeightRaisingRadius δ_out`-diameter intersecting shell `m` stays well inside
`(t m - w m / 16, t (m + 1) + w m / 16) ⊆ sepShellBand δ_out m`. -/
lemma small_set_subset_shell_quarter {M : Type*} {r : M → HalfLine} {δ_out : ControlRadius}
    {S : Set M} (hS : HasControlDiameter r (gropeHeightRaisingRadius δ_out) S)
    {x : M} (hx : x ∈ S) :
    let m := sepShellIdx δ_out (r x)
    ∀ y ∈ S,
      (sepShellPt δ_out m).1 - sepShellWidth δ_out m / 16 < (r y).1 ∧
      (r y).1 < (sepShellPt δ_out (m + 1)).1 + sepShellWidth δ_out m / 16 := by
  intro m y hy
  obtain ⟨hlo, hhi⟩ := sepShellIdx_spec δ_out (r x)
  have hrb := (sepBaseRadius_on_shell_bounds δ_out m hlo hhi.le).2
  have hd : |(r x).1 - (r y).1| < gropeHeightRaisingRadius δ_out (r x) := by
    simpa [Subtype.dist_eq, Real.dist_eq] using hS x hx y hy
  have h20 := gropeHeightRaisingRadius_le_div20 δ_out (r x)
  have hpos := (sepBaseRadius δ_out).pos (sepShellPt δ_out m)
  have hbd : |(r x).1 - (r y).1| < sepShellWidth δ_out m / 16 := by
    unfold sepShellWidth
    linarith
  have habs := abs_lt.mp hbd
  constructor <;> linarith

/-- Any two `gropeHeightRaisingRadius δ_out`-small sets meeting each other have shell indices
differing by at most `1`. -/
lemma shellIdx_diff_le_one_of_inter {M : Type*} {r : M → HalfLine} {δ_out : ControlRadius}
    {S₁ S₂ : Set M}
    (hS₁ : HasControlDiameter r (gropeHeightRaisingRadius δ_out) S₁)
    (hS₂ : HasControlDiameter r (gropeHeightRaisingRadius δ_out) S₂)
    {x₁ x₂ y : M} (hx₁ : x₁ ∈ S₁) (hx₂ : x₂ ∈ S₂) (hy₁ : y ∈ S₁) (hy₂ : y ∈ S₂) :
    sepShellIdx δ_out (r x₁) ≤ sepShellIdx δ_out (r x₂) + 1 ∧
    sepShellIdx δ_out (r x₂) ≤ sepShellIdx δ_out (r x₁) + 1 := by
  have haux : ∀ (A B : Set M) (a b z : M),
      HasControlDiameter r (gropeHeightRaisingRadius δ_out) A →
      HasControlDiameter r (gropeHeightRaisingRadius δ_out) B →
      a ∈ A → b ∈ B → z ∈ A → z ∈ B →
      sepShellIdx δ_out (r a) ≤ sepShellIdx δ_out (r b) + 1 := by
    intro A B a b z hA hB ha hb hzA hzB
    by_contra hgt
    have hge : sepShellIdx δ_out (r b) + 2 ≤ sepShellIdx δ_out (r a) := by omega
    set m₁ := sepShellIdx δ_out (r b)
    set m₂ := sepShellIdx δ_out (r a)
    have hza := (small_set_subset_shell_quarter hA ha z hzA).1
    have hzb := (small_set_subset_shell_quarter hB hb z hzB).2
    have hmono : ∀ u v : ℕ, u ≤ v →
        (sepShellPt δ_out u).1 - sepShellWidth δ_out u / 16 ≤
        (sepShellPt δ_out v).1 - sepShellWidth δ_out v / 16 := by
      intro u v huv
      induction huv with
      | refl => exact le_rfl
      | @step k _ ih =>
        have hk := sepShellPt_succ δ_out k
        have hwk := sepShellWidth_step_bounds δ_out k
        have hwp := sepShellWidth_pos δ_out k
        linarith
    have hm := hmono (m₁ + 2) m₂ hge
    have hp := sepShellPt_succ δ_out (m₁ + 1)
    have hw1 := sepShellWidth_step_bounds δ_out m₁
    have hw2 := sepShellWidth_step_bounds δ_out (m₁ + 1)
    have hwp0 := sepShellWidth_pos δ_out m₁
    linarith
  exact ⟨haux S₁ S₂ x₁ x₂ y hS₁ hS₂ hx₁ hx₂ hy₁ hy₂,
    haux S₂ S₁ x₂ x₁ y hS₂ hS₁ hx₂ hx₁ hy₂ hy₁⟩

/-- Every `sepEvenBand δ_out q` has `HasControlDiameter r δ_out`. -/
lemma hasControlDiameter_sepEvenBand {M : Type*} {r : M → HalfLine} (δ_out : ControlRadius) (q : ℕ) :
    HasControlDiameter r δ_out (r ⁻¹' sepEvenBand δ_out q) := by
  intro x hx y hy
  have h1 := sepShellPt_succ δ_out (2 * q)
  have hpos := (sepBaseRadius δ_out).pos (sepShellPt δ_out (2 * q))
  have hxy : dist (r x) (r y) < (3 / 2 : ℝ) * sepShellWidth δ_out (2 * q) := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, h1]
  have hdist_x : dist (r x) (sepShellPt δ_out (2 * q)) ≤ (5 / 4 : ℝ) * sepShellWidth δ_out (2 * q) := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    constructor <;> linarith [hx.1, hx.2, h1]
  have hlip := sepBaseRadius_lipschitz δ_out (r x) (sepShellPt δ_out (2 * q))
  have hρx : (1 / 2 : ℝ) * sepBaseRadius δ_out (sepShellPt δ_out (2 * q)) ≤ sepBaseRadius δ_out (r x) := by
    have habs := (abs_le.mp hlip).1
    unfold sepShellWidth at hdist_x
    linarith
  have h64 := sepBaseRadius_le_div64 δ_out (r x)
  unfold sepShellWidth at hxy
  linarith

/-- Every `sepOddBand δ_out q` has `HasControlDiameter r δ_out`. -/
lemma hasControlDiameter_sepOddBand {M : Type*} {r : M → HalfLine} (δ_out : ControlRadius) (q : ℕ) :
    HasControlDiameter r δ_out (r ⁻¹' sepOddBand δ_out q) := by
  intro x hx y hy
  have hp0 := sepShellPt_succ δ_out (2 * q)
  have hp1 := sepShellPt_succ δ_out (2 * q + 1)
  have hp2 := sepShellPt_succ δ_out (2 * q + 2)
  have hw01 := sepShellWidth_step_bounds δ_out (2 * q)
  have hw12 := sepShellWidth_step_bounds δ_out (2 * q + 1)
  have hpos1 := (sepBaseRadius δ_out).pos (sepShellPt δ_out (2 * q + 1))
  have hxy : dist (r x) (r y) < 4 * sepShellWidth δ_out (2 * q + 1) := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, hp0, hp1, hp2, hw01.1, hw12.2, sepShellWidth_pos δ_out (2 * q + 1)]
  have hdist_x : dist (r x) (sepShellPt δ_out (2 * q + 1)) ≤ 3 * sepShellWidth δ_out (2 * q + 1) := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    constructor <;> linarith [hx.1, hx.2, hp0, hp1, hp2, hw01.1, hw12.2, sepShellWidth_pos δ_out (2 * q + 1)]
  have hlip := sepBaseRadius_lipschitz δ_out (r x) (sepShellPt δ_out (2 * q + 1))
  have hρx : (1 / 2 : ℝ) * sepBaseRadius δ_out (sepShellPt δ_out (2 * q + 1)) ≤ sepBaseRadius δ_out (r x) := by
    have habs := (abs_le.mp hlip).1
    unfold sepShellWidth at hdist_x
    linarith
  have h64 := sepBaseRadius_le_div64 δ_out (r x)
  unfold sepShellWidth at hxy
  linarith

lemma hasControlDiameter_sepShellBand {M : Type*} {r : M → HalfLine} (δ_out : ControlRadius) (m : ℕ) :
    HasControlDiameter r δ_out (r ⁻¹' sepShellBand δ_out m) := by
  unfold sepShellBand
  split_ifs
  · exact hasControlDiameter_sepEvenBand δ_out _
  · exact hasControlDiameter_sepOddBand δ_out _

lemma small_set_subset_sepShellBand {M : Type*} {r : M → HalfLine} {δ_out : ControlRadius}
    {S : Set M} (hS : HasControlDiameter r (gropeHeightRaisingRadius δ_out) S)
    {x : M} (hx : x ∈ S) :
    S ⊆ r ⁻¹' sepShellBand δ_out (sepShellIdx δ_out (r x)) := by
  intro y hy
  set m := sepShellIdx δ_out (r x)
  obtain ⟨hlo, hhi⟩ := small_set_subset_shell_quarter hS hx y hy
  have hwp := sepShellWidth_pos δ_out m
  change r y ∈ sepShellBand δ_out m
  unfold sepShellBand
  split_ifs with hev
  · have hm : 2 * (m / 2) = m := by omega
    refine ⟨?_, ?_⟩
    · rw [hm]; linarith
    · rw [hm]; linarith
  · have hm : 2 * (m / 2) + 1 = m := by omega
    have hm2 : 2 * (m / 2) + 2 = m + 1 := by omega
    have hm3 : 2 * (m / 2) + 3 = m + 2 := by omega
    have hp0 := sepShellPt_succ δ_out (2 * (m / 2))
    have hp2 := sepShellPt_succ δ_out (m + 1)
    have hw0 := sepShellWidth_step_bounds δ_out (2 * (m / 2))
    have hw1 := sepShellWidth_pos δ_out (m + 1)
    have hwm := sepShellWidth_step_bounds δ_out m
    refine ⟨?_, ?_⟩
    · rw [hm] at hp0 hw0
      linarith
    · rw [hm2, hm3]
      linarith

end AdaptiveShells

section EnlargedNeighborhoods

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-- Every `G_W k` has a canonical basepoint on its attaching boundary `OG.b_W k`. -/
def sepGropeAnchor (OG : TwoScaleProp16_1Output P δ_out η_fill) (k : OG.κ) : M :=
  (OG.b_W k).map ⟨(⟨torusBaseE0, mem_closedBall_zero_iff.mpr (by rw [norm_torusBaseE0])⟩,
    ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩

lemma sepGropeAnchor_mem_carrier (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)) (k : OG.κ) :
    sepGropeAnchor OG k ∈ (G_W k).toEmbeddedCappedGrope4D.carrier :=
  (G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier
    (Or.inl (Or.inl ((G_W k).stage1.toThickened.bdry_subset ⟨_, rfl⟩)))

/-- Shell assignment for each Whitney grope index `k : OG.κ`. -/
def sepGropeShell (OG : TwoScaleProp16_1Output P δ_out η_fill) (k : OG.κ) : ℕ :=
  sepShellIdx δ_out (r (sepGropeAnchor OG k))

/-- Clean open ambient complement excluding `OG.obstacleWExt` and all foreign grope bodies. -/
def sepCleanOpen (OG : TwoScaleProp16_1Output P δ_out η_fill)
    (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)) (k : OG.κ) : Set M :=
  OG.obstacleWExtᶜ \ ⋃ l : {l : OG.κ // l ≠ k}, (G_W l.1).toEmbeddedCappedGrope4D.bodyCarrier

lemma isOpen_sepCleanOpen
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNlf : LocallyFinite N₀) (k : OG.κ) :
    IsOpen (sepCleanOpen OG G_W k) := by
  have hB_lf : LocallyFinite (fun l : {l : OG.κ // l ≠ k} => (G_W l.1).toEmbeddedCappedGrope4D.bodyCarrier) :=
    (hNlf.subset fun l => (G_W l).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier.trans (hGW_sub l)).comp_injective
      Subtype.val_injective
  have hB_cl : IsClosed (⋃ l : {l : OG.κ // l ≠ k}, (G_W l.1).toEmbeddedCappedGrope4D.bodyCarrier) :=
    hB_lf.isClosed_iUnion fun l => (G_W l.1).isCompact_bodyCarrier_v2.isClosed
  exact OG.isClosed_obstacleWExt.isOpen_compl.sdiff hB_cl

/-- Every outer collar lies inside `OG.obstacleWExt ∪ (G_W l).bodyCarrier`, using `_hInner_GW`
and density of `outerCollarInnerOpen` in `{1/4 ≤ ‖u‖ ≤ 1/2, ‖v‖ ≤ 1}`. -/
lemma outerCollar_range_subset_obstacleExt_union_body
    (hInner_GW : ∀ l, (OG.outerCollar l).collarMap '' outerCollarInnerOpen ⊆
      (G_W l).stage1.toThickened.intSet) (l : OG.κ) :
    Set.range (OG.outerCollar l).collarMap ⊆
      OG.obstacleWExt ∪ (G_W l).toEmbeddedCappedGrope4D.bodyCarrier := by
  rintro _ ⟨p, rfl⟩
  by_cases hp : (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc2)‖
  · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨l, p, hp, rfl⟩))
  · right
    have hlt : ‖(p.1.1 : Euc2)‖ < 1 / 2 := not_le.mp hp
    have hge : (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ := p.2
    have hcl : IsClosed (G_W l).toEmbeddedCappedGrope4D.bodyCarrier :=
      (G_W l).isCompact_bodyCarrier_v2.isClosed
    have hmem_inner : ∀ n : ℕ, ∃ q : outerCollarAnnulus,
        q ∈ outerCollarInnerOpen ∧
        dist (q.1.1 : Euc2) (p.1.1 : Euc2) ≤ 1 / ((n : ℝ) + 4) ∧
        dist (q.1.2 : Euc2) (p.1.2 : Euc2) ≤ 1 / ((n : ℝ) + 4) := by
      intro n
      have hn4 : (0 : ℝ) < (n : ℝ) + 4 := by positivity
      let ε : ℝ := min (1 / 2 - ‖(p.1.1 : Euc2)‖) (1 / ((n : ℝ) + 4)) / 2
      have hε : 0 < ε := by dsimp only [ε]; positivity
      let s₁ : ℝ := (‖(p.1.1 : Euc2)‖ + ε) / ‖(p.1.1 : Euc2)‖
      have hp_pos : (0 : ℝ) < ‖(p.1.1 : Euc2)‖ := by linarith
      have hs₁_pos : 0 < s₁ := div_pos (by linarith) hp_pos
      let u' : Euc2 := s₁ • (p.1.1 : Euc2)
      have hu'_norm : ‖u'‖ = ‖(p.1.1 : Euc2)‖ + ε := by
        dsimp only [u', s₁]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs₁_pos, div_mul_cancel₀ _ hp_pos.ne']
      have hu'_lt : ‖u'‖ < 1 / 2 := by
        have : ε ≤ (1 / 2 - ‖(p.1.1 : Euc2)‖) / 2 :=
          div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        linarith
      have hu'_gt : (1 / 4 : ℝ) < ‖u'‖ := by linarith
      let t₂ : ℝ := 1 - 1 / (2 * ((n : ℝ) + 4))
      have ht₂_pos : 0 < t₂ := by
        dsimp only [t₂]; have : (1 : ℝ) / (2 * ((n : ℝ) + 4)) ≤ 1 / 8 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have ht₂_lt1 : t₂ < 1 := by dsimp only [t₂]; linarith [show (0 : ℝ) < 1 / (2 * ((n : ℝ) + 4)) by positivity]
      let v' : Euc2 := t₂ • (p.1.2 : Euc2)
      have hv'_norm : ‖v'‖ < 1 := by
        dsimp only [v']
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht₂_pos]
        have hv1 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
        nlinarith
      let q : outerCollarAnnulus :=
        ⟨(⟨u', mem_closedBall_zero_iff.mpr (by linarith)⟩, ⟨v', mem_closedBall_zero_iff.mpr hv'_norm.le⟩),
          hu'_gt.le⟩
      refine ⟨q, ⟨hu'_gt, hu'_lt, hv'_norm⟩, ?_, ?_⟩
      · rw [dist_eq_norm]
        have hsub : u' - (p.1.1 : Euc2) = (ε / ‖(p.1.1 : Euc2)‖) • (p.1.1 : Euc2) := by
          dsimp only [u', s₁]
          have h1 : (‖(p.1.1 : Euc2)‖ + ε) / ‖(p.1.1 : Euc2)‖ - 1 = ε / ‖(p.1.1 : Euc2)‖ := by
            field_simp [hp_pos.ne']; ring
          rw [← h1, sub_smul, one_smul]
        rw [show (q.1.1 : Euc2) = u' from rfl, hsub, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hε hp_pos), div_mul_cancel₀ _ hp_pos.ne']
        have hε_le : ε ≤ (1 / ((n : ℝ) + 4)) / 2 :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        have hpos_inv : (0 : ℝ) < 1 / ((n : ℝ) + 4) := by positivity
        linarith
      · rw [dist_eq_norm]
        have hsub : v' - (p.1.2 : Euc2) = (-(1 / (2 * ((n : ℝ) + 4)))) • (p.1.2 : Euc2) := by
          dsimp only [v', t₂]
          ext i
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [show (q.1.2 : Euc2) = v' from rfl, hsub, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos (by positivity)]
        have hv1 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
        have hle : 1 / (2 * ((n : ℝ) + 4)) ≤ 1 / ((n : ℝ) + 4) := by
          rw [div_le_div_iff₀ (by positivity) hn4]; linarith
        nlinarith [norm_nonneg (p.1.2 : Euc2)]
    choose q hq_open hq1 hq2 using hmem_inner
    have hq_tend : Tendsto q atTop (𝓝 p) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn => ?_⟩
      have hn' : 1 / ε < (n : ℝ) + 4 := by
        have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      have hdiv : 1 / ((n : ℝ) + 4) < ε := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 4)]
        have := (div_lt_iff₀ hε).mp hn'
        linarith
      rw [Subtype.dist_eq, Prod.dist_eq, max_lt_iff]
      exact ⟨(hq1 n).trans_lt hdiv, (hq2 n).trans_lt hdiv⟩
    have hmap_tend : Tendsto (fun n => (OG.outerCollar l).collarMap (q n)) atTop
        (𝓝 ((OG.outerCollar l).collarMap p)) :=
      ((OG.outerCollar l).isEmbedding.continuous.tendsto p).comp hq_tend
    exact hcl.mem_of_tendsto hmap_tend (Eventually.of_forall fun n =>
      Or.inl (Or.inl ((G_W l).stage1.toThickened.intSet_subset (hInner_GW l ⟨q n, hq_open n, rfl⟩))))

/-- Canonical enlarged neighborhood `N_sep k := N₀ k ∪ (sepCleanOpen k ∩ r⁻¹(sepShellBand (shell k)))`. -/
def sepEnlargedNhd (OG : TwoScaleProp16_1Output P δ_out η_fill)
    (N₀ : OG.κ → Set M) (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)) (k : OG.κ) : Set M :=
  N₀ k ∪ (sepCleanOpen OG G_W k ∩ r ⁻¹' sepShellBand δ_out (sepGropeShell OG k))

/-- Every shell fiber `{ k : OG.κ | sepGropeShell OG k = m }` is finite (by `P.proper_r` + `LocallyFinite N₀`). -/
theorem sepGropeShell_fiber_finite
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNlf : LocallyFinite N₀) (m : ℕ) :
    {k : OG.κ | sepGropeShell OG k = m}.Finite := by
  let R : ℝ := (sepShellPt δ_out (m + 1)).1
  have hH_cpt : IsCompact {z : HalfLine | z.1 ≤ R} := by
    have hImg : (Subtype.val : HalfLine → ℝ) '' {z : HalfLine | z.1 ≤ R} = Set.Icc (0 : ℝ) R := by
      ext t; constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨z.2, hz⟩
      · rintro ⟨h0, hR⟩; exact ⟨⟨t, h0⟩, hR, rfl⟩
    have hind : Topology.IsInducing (Subtype.val : HalfLine → ℝ) := Topology.IsInducing.subtypeVal
    exact hind.isCompact_iff.mpr (by rw [hImg]; exact isCompact_Icc)
  have hK_cpt : IsCompact (r ⁻¹' {z : HalfLine | z.1 ≤ R}) := by
    have hmem : r ⁻¹' {z : HalfLine | z.1 ≤ R}ᶜ ∈ Filter.cocompact M :=
      P.proper_r (Filter.mem_cocompact.mpr ⟨{z : HalfLine | z.1 ≤ R}, hH_cpt, Subset.rfl⟩)
    obtain ⟨C, hC_cpt, hC_sub⟩ := Filter.mem_cocompact.mp hmem
    have hsubC : r ⁻¹' {z : HalfLine | z.1 ≤ R} ⊆ C := fun x hx =>
      by_contra fun hxC => hC_sub hxC hx
    exact hC_cpt.of_isClosed_subset (hH_cpt.isClosed.preimage P.continuous_r) hsubC
  have hfin : {k : OG.κ | (N₀ k ∩ (r ⁻¹' {z : HalfLine | z.1 ≤ R})).Nonempty}.Finite := by
    have hcov : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ {k : OG.κ | (N₀ k ∩ U).Nonempty}.Finite := by
      intro x
      obtain ⟨t, ht, htf⟩ := hNlf x
      obtain ⟨U, hUt, hUo, hxU⟩ := _root_.mem_nhds_iff.mp ht
      exact ⟨U, hUo, hxU, htf.subset fun k ⟨y, hyN, hyU⟩ => ⟨y, hyN, hUt hyU⟩⟩
    choose U hUo hxU hUf using hcov
    obtain ⟨s, hs⟩ := hK_cpt.elim_finite_subcover U hUo (fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩)
    refine (s.finite_toSet.biUnion fun x _ => hUf x).subset ?_
    rintro k ⟨y, hyN, hyK⟩
    rcases mem_iUnion₂.mp (hs hyK) with ⟨x, hxs, hyU⟩
    exact mem_iUnion₂.mpr ⟨x, hxs, y, hyN, hyU⟩
  refine hfin.subset fun k hk => ?_
  refine ⟨sepGropeAnchor OG k, hGW_sub k (sepGropeAnchor_mem_carrier G_W k), ?_⟩
  have hspec := (sepShellIdx_spec δ_out (r (sepGropeAnchor OG k))).2
  change (r (sepGropeAnchor OG k)).1 ≤ (sepShellPt δ_out (m + 1)).1
  have hkm : sepShellIdx δ_out (r (sepGropeAnchor OG k)) = m := hk
  rw [← hkm]
  exact hspec.le

/-- **All 6 neighborhood axioms of `V3BalancedCoreCaps_v2`** hold unconditionally for `sepEnlargedNhd`! -/
theorem sepEnlargedNhd_axioms
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ k l, k ≠ l → Disjoint (N₀ k) (Set.range (OG.outerCollar l).collarMap))
    (hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
      (G_W k).stage1.toThickened.intSet)
    (hNlf : LocallyFinite N₀) :
    let N_sep := sepEnlargedNhd OG N₀ G_W
    (∀ k, N₀ k ⊆ N_sep k) ∧
    (∀ k, Disjoint (N_sep k) OG.obstacleW) ∧
    (∀ k l, Disjoint (N_sep k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf)) ∧
    (∀ k l, k ≠ l → Disjoint (N_sep k) (Set.range (OG.outerCollar l).collarMap)) ∧
    (∀ k, HasControlDiameter r δ_out (N_sep k)) ∧
    LocallyFinite N_sep ∧
    (∀ k, sepCleanOpen OG G_W k ∩ r ⁻¹' sepShellBand δ_out (sepGropeShell OG k) ⊆ interior (N_sep k)) := by
  intro N_sep
  have hN₀_sub_band : ∀ k, N₀ k ⊆ r ⁻¹' sepShellBand δ_out (sepGropeShell OG k) := fun k =>
    small_set_subset_sepShellBand (hN₀_small k) (hGW_sub k (sepGropeAnchor_mem_carrier G_W k))
  have hNsep_sub_band : ∀ k, N_sep k ⊆ r ⁻¹' sepShellBand δ_out (sepGropeShell OG k) := fun k =>
    union_subset (hN₀_sub_band k) inter_subset_right
  refine ⟨fun _ => subset_union_left, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `N_sep_disj`
    intro k
    refine Disjoint.union_left (hN₀_disj k) ?_
    rw [Set.disjoint_left]
    rintro x ⟨⟨hxExt, _⟩, _⟩ hxObs
    exact hxExt (Or.inl hxObs)
  · -- `N_sep_outer`
    intro k l
    refine Disjoint.union_left (hN₀_outer k l) ?_
    rw [Set.disjoint_left]
    rintro x ⟨⟨hxExt, _⟩, _⟩ ⟨p, hp, rfl⟩
    have hp' : (1 / 2 : ℝ) < ‖(p.1.1 : Euc2)‖ := hp
    exact hxExt (Or.inr (mem_iUnion.mpr ⟨l, p, le_of_lt hp', rfl⟩))
  · -- `N_sep_other`
    intro k l hkl
    refine Disjoint.union_left (hN₀_other k l hkl) ?_
    rw [Set.disjoint_left]
    rintro x ⟨⟨hxExt, hxFor⟩, _⟩ hxCol
    rcases outerCollar_range_subset_obstacleExt_union_body hInner_GW l hxCol with hE | hB
    · exact hxExt hE
    · exact hxFor (mem_iUnion.mpr ⟨⟨l, hkl.symm⟩, hB⟩)
  · -- `N_sep_small`
    intro k
    exact (hasControlDiameter_sepShellBand δ_out (sepGropeShell OG k)).mono (hNsep_sub_band k)
  · -- `N_sep_lf`
    intro x
    obtain ⟨m₀, hm₀⟩ := sepShellPt_unbounded δ_out ((r x).1 + 1)
    let V : Set M := r ⁻¹' {z : HalfLine | z.1 < (sepShellPt δ_out m₀).1}
    have hV_open : IsOpen V := (isOpen_lt continuous_subtype_val continuous_const).preimage P.continuous_r
    have hxV : x ∈ V := by
      change (r x).1 < (sepShellPt δ_out m₀).1
      linarith
    refine ⟨V, hV_open.mem_nhds hxV, ?_⟩
    -- Any `k` whose `N_sep k` meets `V` must have `sepGropeShell OG k ≤ m₀ + 2`!
    have hsub : {k : OG.κ | (N_sep k ∩ V).Nonempty} ⊆
        ⋃ m ∈ Finset.range (m₀ + 3), {k : OG.κ | sepGropeShell OG k = m} := by
      rintro k ⟨y, hyN, hyV⟩
      have hyB := hNsep_sub_band k hyN
      set m := sepGropeShell OG k
      have hm_lt : m < m₀ + 3 := by
        by_contra hge
        have hm3 : m₀ + 3 ≤ m := not_lt.mp hge
        have hlo_band : ∀ u : ℕ, ∀ z ∈ sepShellBand δ_out u,
            (sepShellPt δ_out (u - 1)).1 - sepShellWidth δ_out (u - 1) / 4 < z.1 := by
          intro u z hz
          unfold sepShellBand at hz
          split_ifs at hz with hev
          · unfold sepEvenBand at hz
            have hu : 2 * (u / 2) = u := by omega
            rw [hu] at hz
            by_cases hu0 : u = 0
            · subst hu0; exact hz.1
            · have hp := sepShellPt_succ δ_out (u - 1)
              have hu1 : u - 1 + 1 = u := Nat.sub_add_cancel (Nat.pos_of_ne_zero hu0)
              rw [hu1] at hp
              have hw := sepShellWidth_step_bounds δ_out (u - 1)
              rw [hu1] at hw
              have hwp := sepShellWidth_pos δ_out (u - 1)
              linarith [hz.1, hp, hw.2]
          · unfold sepOddBand at hz
            have hu : 2 * (u / 2) = u - 1 := by omega
            rw [hu] at hz
            exact hz.1
        have hzl := hlo_band m (r y) hyB
        have hmono : ∀ a b : ℕ, a ≤ b →
            (sepShellPt δ_out a).1 - sepShellWidth δ_out a / 4 ≤
            (sepShellPt δ_out b).1 - sepShellWidth δ_out b / 4 := by
          intro a b hab
          induction hab with
          | refl => exact le_rfl
          | @step j _ ih =>
            have hj := sepShellPt_succ δ_out j
            have hwj := sepShellWidth_step_bounds δ_out j
            have hwp := sepShellWidth_pos δ_out j
            linarith
        have hm1 : m₀ + 2 ≤ m - 1 := by omega
        have hle := hmono (m₀ + 2) (m - 1) hm1
        have hp0 := sepShellPt_succ δ_out m₀
        have hp1 := sepShellPt_succ δ_out (m₀ + 1)
        have hw01 := sepShellWidth_step_bounds δ_out m₀
        have hw12 := sepShellWidth_step_bounds δ_out (m₀ + 1)
        have hwp0 := sepShellWidth_pos δ_out m₀
        have hyV' : (r y).1 < (sepShellPt δ_out m₀).1 := hyV
        linarith
      exact mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr hm_lt, rfl⟩
    exact ((Finset.range (m₀ + 3)).finite_toSet.biUnion fun m _ =>
      sepGropeShell_fiber_finite hGW_sub hNlf m).subset hsub
  · -- open interior inclusion for `sepCleanOpen k ∩ r⁻¹(sepShellBand (shell k))`
    intro k
    have hopen : IsOpen (sepCleanOpen OG G_W k ∩ r ⁻¹' sepShellBand δ_out (sepGropeShell OG k)) :=
      (isOpen_sepCleanOpen hGW_sub hNlf k).inter
        ((isOpen_sepShellBand δ_out (sepGropeShell OG k)).preimage P.continuous_r)
    exact interior_maximal subset_union_right hopen

end EnlargedNeighborhoods

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.sepEvenBand_pairwise_disjoint_closure
#print axioms Poincare4DModern.Core.sepEnlargedNhd_axioms
