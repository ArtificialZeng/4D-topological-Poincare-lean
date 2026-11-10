import IdealStageShrinkTarget
import IdealStages
import LocalLevelUnclasp
import WhiteheadStages

/-!
# Ideal design I5b: the stages of a path design shrink (proof)

Proof of the frozen `idealStageShrinkTarget` by the library criterion `shrinksInside_of_localLevelStages`
(Freedman Theorem 7.4 Addendum D for level-type stages).

A chart of depth `i` belongs to a word `e` of length `i`, a digit `d`, a tube `p ∈ P e` and the first step `st` of a
tube below `p` over `e ++ [d]`. Its spatial part is the placement `pathMap p ∘ outer st`: the unit disc goes onto the
sub-solid-torus of the port of `st`, and the tubes below go into the standard level tube (`tubeChart_mem_levelTube`).
Its height part is the window homeomorphism `winH`: it carries `[-1/32, 0]` onto the padded cell of `e ++ [d]` and
`[-1, 1]` into a slightly larger window inside the padded cell of `e`. The windows of the two digits are disjoint;
the discs of two different first steps are disjoint by (anti).

Not claimed: the decomposition space and the quotient map (I5c), control relative to the disks, Steps 2–3,
Theorem 8.1, standardness, DET, Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric Real
open Poincare4D.BingShrinking (ShrinksInside shrinksInside_of_localLevelStages)
open Poincare4D.BingShrinking.Whitehead (stageT Ambient tubeChart solidTorus localTube levelTube levelProd
  levelProd_apply tubeChart_mem_levelTube)
open Poincare4D.ActualDesignOpenCharts (gaugeH twistH childA childC)
open Poincare4D.ActualTypeIIHatchMeridian (childA_eq childC_eq)
open DS045CantorGapIntervals (wordMap wordMap_eq wordMap_mono wordMap_append finite_length_eq)

/-! ### The squeeze of the level line -/

/-- The clamp to `[-1/32, 0]`. -/
def clampW (t : ℝ) : ℝ := max (-(1 / 32)) (min t 0)

theorem clampW_of_le {t : ℝ} (h : t ≤ -(1 / 32)) : clampW t = -(1 / 32) := by
  unfold clampW
  rw [min_eq_left (by linarith), max_eq_left h]

theorem clampW_of_mem {t : ℝ} (h1 : -(1 / 32) ≤ t) (h2 : t ≤ 0) : clampW t = t := by
  unfold clampW
  rw [min_eq_left h2, max_eq_right h1]

theorem clampW_of_ge {t : ℝ} (h : 0 ≤ t) : clampW t = 0 := by
  unfold clampW
  rw [min_eq_right h, max_eq_right (by norm_num)]

theorem clampW_mem (t : ℝ) : -(1 / 32) ≤ clampW t ∧ clampW t ≤ 0 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

theorem continuous_clampW : Continuous clampW :=
  continuous_const.max (continuous_id.min continuous_const)

/-- Slope `1` on `[-1/32, 0]`, slope `1/256` outside. -/
def squeezeFun (t : ℝ) : ℝ := t / 256 + 255 / 256 * clampW t

/-- The inverse: slope `1` on `[-1/32, 0]`, slope `256` outside. -/
def squeezeInv (s : ℝ) : ℝ := 256 * s - 255 * clampW s

theorem clampW_squeezeFun (t : ℝ) : clampW (squeezeFun t) = clampW t := by
  rcases le_total t (-(1 / 32)) with h | h
  · rw [clampW_of_le h]
    apply clampW_of_le
    unfold squeezeFun
    rw [clampW_of_le h]
    linarith
  · rcases le_total t 0 with h0 | h0
    · have e : squeezeFun t = t := by
        unfold squeezeFun
        rw [clampW_of_mem h h0]
        ring
      rw [e]
    · rw [clampW_of_ge h0]
      apply clampW_of_ge
      unfold squeezeFun
      rw [clampW_of_ge h0]
      linarith

theorem clampW_squeezeInv (s : ℝ) : clampW (squeezeInv s) = clampW s := by
  rcases le_total s (-(1 / 32)) with h | h
  · rw [clampW_of_le h]
    apply clampW_of_le
    unfold squeezeInv
    rw [clampW_of_le h]
    linarith
  · rcases le_total s 0 with h0 | h0
    · have e : squeezeInv s = s := by
        unfold squeezeInv
        rw [clampW_of_mem h h0]
        ring
      rw [e]
    · rw [clampW_of_ge h0]
      apply clampW_of_ge
      unfold squeezeInv
      rw [clampW_of_ge h0]
      linarith

/-- The squeeze as a homeomorphism of the line. -/
def squeezeH : ℝ ≃ₜ ℝ where
  toFun := squeezeFun
  invFun := squeezeInv
  left_inv t := by
    show squeezeInv (squeezeFun t) = t
    unfold squeezeInv
    rw [clampW_squeezeFun]
    unfold squeezeFun
    ring
  right_inv s := by
    show squeezeFun (squeezeInv s) = s
    unfold squeezeFun
    rw [clampW_squeezeInv]
    unfold squeezeInv
    ring
  continuous_toFun := (continuous_id.div_const _).add (continuous_const.mul continuous_clampW)
  continuous_invFun := (continuous_const.mul continuous_id).sub (continuous_const.mul continuous_clampW)

theorem squeezeFun_of_mem {t : ℝ} (h1 : -(1 / 32) ≤ t) (h2 : t ≤ 0) : squeezeFun t = t := by
  unfold squeezeFun
  rw [clampW_of_mem h1 h2]
  ring

theorem squeezeFun_bounds (t : ℝ) (ht : |t| ≤ 1) :
    -(1 / 32) - 1 / 256 ≤ squeezeFun t ∧ squeezeFun t ≤ 1 / 256 := by
  have h := clampW_mem t
  have h1 := abs_le.1 ht
  unfold squeezeFun
  constructor <;> linarith [h.1, h.2, h1.1, h1.2]

/-- The affine map `s ↦ A + L (s + 1/32)`. -/
def affW (A L : ℝ) (hL : L ≠ 0) : ℝ ≃ₜ ℝ where
  toFun s := A + L * (s + 1 / 32)
  invFun y := (y - A) / L - 1 / 32
  left_inv s := by
    show (A + L * (s + 1 / 32) - A) / L - 1 / 32 = s
    have h : (A + L * (s + 1 / 32) - A) / L = s + 1 / 32 := by
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hL]
    rw [h]
    ring
  right_inv y := by
    show A + L * ((y - A) / L - 1 / 32 + 1 / 32) = y
    have h : L * ((y - A) / L) = y - A := by field_simp
    rw [sub_add_cancel, h]
    ring
  continuous_toFun := continuous_const.add (continuous_const.mul (continuous_id.add continuous_const))
  continuous_invFun := ((continuous_id.sub continuous_const).div_const _).sub continuous_const

/-- **The window homeomorphism**: `[-1/32, 0]` goes onto `[A, B]`, and `[-1, 1]` into
`[A - (B - A)/8, B + (B - A)/8]`. -/
def winH (A B : ℝ) (h : A < B) : ℝ ≃ₜ ℝ :=
  squeezeH.trans (affW A (32 * (B - A)) (mul_pos (by norm_num) (sub_pos.2 h)).ne')

theorem winH_apply (A B : ℝ) (h : A < B) (t : ℝ) :
    winH A B h t = A + 32 * (B - A) * (squeezeFun t + 1 / 32) := rfl

theorem winH_surj (A B : ℝ) (h : A < B) {y : ℝ} (hy : y ∈ Icc A B) :
    ∃ t : ℝ, -(1 / 32) ≤ t ∧ t ≤ 0 ∧ winH A B h t = y := by
  have hL : (0 : ℝ) < 32 * (B - A) := mul_pos (by norm_num) (sub_pos.2 h)
  have h1 : -(1 / 32) ≤ (y - A) / (32 * (B - A)) - 1 / 32 := by
    have : 0 ≤ (y - A) / (32 * (B - A)) := div_nonneg (by linarith [hy.1]) hL.le
    linarith
  have h2 : (y - A) / (32 * (B - A)) - 1 / 32 ≤ 0 := by
    have : (y - A) / (32 * (B - A)) ≤ 1 / 32 := by
      rw [div_le_iff₀ hL]
      linarith [hy.2]
    linarith
  refine ⟨(y - A) / (32 * (B - A)) - 1 / 32, h1, h2, ?_⟩
  rw [winH_apply, squeezeFun_of_mem h1 h2]
  have e : 32 * (B - A) * ((y - A) / (32 * (B - A))) = y - A := by
    field_simp
  rw [sub_add_cancel, e]
  ring

theorem winH_bounds (A B : ℝ) (h : A < B) {t : ℝ} (ht : |t| ≤ 1) :
    A - (B - A) / 8 ≤ winH A B h t ∧ winH A B h t ≤ B + (B - A) / 8 := by
  have hBA : 0 < B - A := sub_pos.2 h
  obtain ⟨h1, h2⟩ := squeezeFun_bounds t ht
  rw [winH_apply]
  constructor
  · nlinarith [mul_nonneg hBA.le (by linarith : (0 : ℝ) ≤ squeezeFun t + 1 / 32 + 1 / 256)]
  · nlinarith [mul_nonneg hBA.le (by linarith : (0 : ℝ) ≤ 1 / 256 - squeezeFun t)]

/-! ### The height windows of the two digits -/

/-- The ends of the padded cell. -/
def loN (e : List Bool) : ℝ := wordMap e 0 - cellPad e.length
def hiN (e : List Bool) : ℝ := wordMap e 1 + cellPad e.length

theorem loN_lt_hiN (e : List Bool) : loN e < hiN e := by
  have h1 := wordMap_mono e (show (0 : ℝ) ≤ 1 by norm_num)
  have h2 := cellPad_pos e.length
  unfold loN hiN
  linarith

/-- The window of the digit `d` in the padded cell of `e`. -/
def winLo (e : List Bool) (d : Bool) : ℝ := loN (e ++ [d]) - (hiN (e ++ [d]) - loN (e ++ [d])) / 8
def winHi (e : List Bool) (d : Bool) : ℝ := hiN (e ++ [d]) + (hiN (e ++ [d]) - loN (e ++ [d])) / 8

theorem cellPad_succ (n : ℕ) : cellPad (n + 1) = (1 / 3 : ℝ) ^ n / 30 := by
  unfold cellPad
  rw [pow_succ]
  ring

theorem wordMap_affine (e : List Bool) (x : ℝ) :
    wordMap e x = wordMap e 0 + x * (1 / 3 : ℝ) ^ e.length := by
  rw [wordMap_eq e x, wordMap_eq e 0, one_div, inv_pow]
  ring

theorem loN_eq (e : List Bool) : loN e = wordMap e 0 - (1 / 3 : ℝ) ^ e.length / 10 := rfl

theorem hiN_eq (e : List Bool) :
    hiN e = wordMap e 0 + (1 / 3 : ℝ) ^ e.length + (1 / 3 : ℝ) ^ e.length / 10 := by
  have h : cellPad e.length = (1 / 3 : ℝ) ^ e.length / 10 := rfl
  unfold hiN
  rw [wordMap_affine e 1, h]
  ring

theorem loN_concat (e : List Bool) (d : Bool) :
    loN (e ++ [d]) = wordMap e 0 + (if d = true then (2 : ℝ) else 0) / 3 * (1 / 3 : ℝ) ^ e.length -
      (1 / 3 : ℝ) ^ e.length / 30 := by
  have hlen : (e ++ [d]).length = e.length + 1 := by simp
  have h1 : wordMap (e ++ [d]) 0 = wordMap e ((if d = true then (2 : ℝ) else 0) / 3) := by
    rw [wordMap_append, wordMap_cons_eq]
    show wordMap e (((if d = true then (2 : ℝ) else 0) + 0) / 3) = _
    rw [add_zero]
  unfold loN
  rw [hlen, h1, wordMap_affine e ((if d = true then (2 : ℝ) else 0) / 3), cellPad_succ]

theorem hiN_concat (e : List Bool) (d : Bool) :
    hiN (e ++ [d]) = wordMap e 0 + ((if d = true then (2 : ℝ) else 0) + 1) / 3 * (1 / 3 : ℝ) ^ e.length +
      (1 / 3 : ℝ) ^ e.length / 30 := by
  have hlen : (e ++ [d]).length = e.length + 1 := by simp
  have h1 : wordMap (e ++ [d]) 1 = wordMap e (((if d = true then (2 : ℝ) else 0) + 1) / 3) := by
    rw [wordMap_append, wordMap_cons_eq]
    show wordMap e (((if d = true then (2 : ℝ) else 0) + 1) / 3) = _
    rfl
  unfold hiN
  rw [hlen, h1, wordMap_affine e (((if d = true then (2 : ℝ) else 0) + 1) / 3), cellPad_succ]

theorem win_arith (e : List Bool) (d : Bool) : loN e ≤ winLo e d ∧ winHi e d ≤ hiN e := by
  have hδ : (0 : ℝ) < (1 / 3 : ℝ) ^ e.length := by positivity
  unfold winLo winHi
  rw [loN_concat, hiN_concat, loN_eq, hiN_eq]
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte]
    constructor <;> linarith
  · simp only [↓reduceIte]
    constructor <;> linarith

theorem win_sep (e : List Bool) : winHi e false < winLo e true := by
  have hδ : (0 : ℝ) < (1 / 3 : ℝ) ^ e.length := by positivity
  unfold winLo winHi
  rw [loN_concat, hiN_concat, loN_concat, hiN_concat]
  simp only [Bool.false_eq_true, ↓reduceIte]
  linarith

/-! ### The charts of the tubes -/

/-- The chart of a path as an open partial homeomorphism. -/
def pathChart (l : List Step) : OpenPartialHomeomorph (Real.Angle × ℂ) (Real.Angle × ℂ) :=
  l.foldr (fun st f => f.trans (stepMap st)) (OpenPartialHomeomorph.refl _)

theorem pathChart_cons (st : Step) (l : List Step) : pathChart (st :: l) = (pathChart l).trans (stepMap st) :=
  rfl

theorem pathChart_apply : ∀ (l : List Step) (x : Real.Angle × ℂ), pathChart l x = pathMap l x
  | [], _ => rfl
  | st :: l, x => by
    rw [pathChart_cons, OpenPartialHomeomorph.coe_trans, Function.comp_apply, pathChart_apply l x, pathMap_cons]
    rfl

theorem openT_subset_pathChart_source : ∀ l : List Step, openT ⊆ (pathChart l).source
  | [] => fun _ _ => mem_univ _
  | st :: l => by
    intro x hx
    rw [pathChart_cons, OpenPartialHomeomorph.trans_source]
    refine ⟨openT_subset_pathChart_source l hx, ?_⟩
    show pathChart l x ∈ (stepMap st).source
    rw [pathChart_apply]
    exact stageT_subset_source (fun _ => st.s) st.k (openT_subset_stageT (pathMap_mapsTo_openT l hx))

/-- The placement of the capsule of `p ++ [st]` as an open partial homeomorphism. -/
def placeChart (p : List Step) (st : Step) : OpenPartialHomeomorph (Real.Angle × ℂ) (Real.Angle × ℂ) :=
  (outerH st).toOpenPartialHomeomorph.trans (pathChart p)

theorem placeChart_apply (p : List Step) (st : Step) (x : Real.Angle × ℂ) :
    placeChart p st x = pathMap p (outer st x) := by
  unfold placeChart
  rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, Homeomorph.toOpenPartialHomeomorph_apply,
    pathChart_apply, outerH_apply]

theorem mem_placeChart_source {p : List Step} {st : Step} {x : Real.Angle × ℂ} (h : outer st x ∈ openT) :
    x ∈ (placeChart p st).source := by
  unfold placeChart
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨mem_univ _, openT_subset_pathChart_source p h⟩

/-! ### The unit discs of the ports -/

theorem outer_unit_mem_openT (st : Step) {x : Real.Angle × ℂ} (hx : ‖x.2‖ ≤ 1) : outer st x ∈ openT := by
  obtain ⟨n, k, s⟩ := st
  refine ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩
  have h1 : ‖(outer ⟨n, k, s⟩ x).2 - childA k‖ = childC (n := n) * ‖x.2‖ := norm_outer_sub ⟨n, k, s⟩ x
  have hk : (k.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast k.isLt
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hA : ‖childA k‖ = 2 * (k.val : ℝ) / ((n : ℝ) + 1) := by
    rw [childA_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hC : childC (n := n) = 7 / (16 * ((n : ℝ) + 1)) := childC_eq
  have h2 : ‖(outer ⟨n, k, s⟩ x).2‖ ≤ ‖childA k‖ + childC (n := n) * ‖x.2‖ := by
    calc ‖(outer ⟨n, k, s⟩ x).2‖ = ‖childA k + ((outer ⟨n, k, s⟩ x).2 - childA k)‖ := by rw [add_sub_cancel]
      _ ≤ ‖childA k‖ + ‖(outer ⟨n, k, s⟩ x).2 - childA k‖ := norm_add_le _ _
      _ = _ := by rw [h1]
  have h3 : childC (n := n) * ‖x.2‖ ≤ childC (n := n) * 1 :=
    mul_le_mul_of_nonneg_left hx (childC_pos (n := n)).le
  have h4 : 2 * (k.val : ℝ) / ((n : ℝ) + 1) + 7 / (16 * ((n : ℝ) + 1)) < 2 := by
    have e : (7 : ℝ) / (16 * ((n : ℝ) + 1)) = 7 / 16 / ((n : ℝ) + 1) := (div_div _ _ _).symm
    rw [e, ← add_div, div_lt_iff₀ hn]
    linarith
  show ‖(outer ⟨n, k, s⟩ x).2‖ < 2
  rw [hA] at h2
  rw [hC] at h2 h3
  linarith

theorem outer_unit_ne {st st' : Step} (hn : st.n = st'.n) (hk : (st.k : ℕ) ≠ (st'.k : ℕ))
    {x x' : Real.Angle × ℂ} (hx : ‖x.2‖ ≤ 1) (hx' : ‖x'.2‖ ≤ 1) : outer st x ≠ outer st' x' := by
  obtain ⟨n, k, s⟩ := st
  obtain ⟨n', k', s'⟩ := st'
  have hn' : n = n' := hn
  subst hn'
  have hk' : (k : ℕ) ≠ (k' : ℕ) := hk
  intro heq
  have hz : (outer ⟨n, k, s⟩ x).2 = (outer ⟨n, k', s'⟩ x').2 := by rw [heq]
  have e1 : ‖(outer ⟨n, k, s⟩ x).2 - childA k‖ = childC (n := n) * ‖x.2‖ := norm_outer_sub ⟨n, k, s⟩ x
  have e2 : ‖(outer ⟨n, k', s'⟩ x').2 - childA k'‖ = childC (n := n) * ‖x'.2‖ := norm_outer_sub ⟨n, k', s'⟩ x'
  have h1 : ‖(outer ⟨n, k, s⟩ x).2 - childA k‖ ≤ childC (n := n) := by
    rw [e1]
    have := mul_le_mul_of_nonneg_left hx (childC_pos (n := n)).le
    linarith
  have h2 : ‖(outer ⟨n, k', s'⟩ x').2 - childA k'‖ ≤ childC (n := n) := by
    rw [e2]
    have := mul_le_mul_of_nonneg_left hx' (childC_pos (n := n)).le
    linarith
  have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hd : ‖childA k - childA k'‖ ≤ 2 * childC (n := n) := by
    calc ‖childA k - childA k'‖
        = ‖((outer ⟨n, k', s'⟩ x').2 - childA k') - ((outer ⟨n, k, s⟩ x).2 - childA k)‖ := by
          rw [hz]
          congr 1
          ring
      _ ≤ ‖(outer ⟨n, k', s'⟩ x').2 - childA k'‖ + ‖(outer ⟨n, k, s⟩ x).2 - childA k‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have hkk : (1 : ℝ) ≤ |(k.val : ℝ) - (k'.val : ℝ)| := by
    have hne : (k.val : ℤ) ≠ (k'.val : ℤ) := fun e => hk' (by exact_mod_cast e)
    have : (1 : ℤ) ≤ |(k.val : ℤ) - (k'.val : ℤ)| := Int.one_le_abs (sub_ne_zero.2 hne)
    exact_mod_cast this
  have hA : ‖childA k - childA k'‖ = 2 * |(k.val : ℝ) - (k'.val : ℝ)| / ((n : ℝ) + 1) := by
    rw [childA_eq, childA_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show 2 * (k.val : ℝ) / ((n : ℝ) + 1) - 2 * (k'.val : ℝ) / ((n : ℝ) + 1) =
        2 * ((k.val : ℝ) - (k'.val : ℝ)) / ((n : ℝ) + 1) by ring, abs_div, abs_mul, abs_of_pos hnpos]
    norm_num
  rw [hA, childC_eq, div_le_iff₀ hnpos] at hd
  have e : 2 * (7 / (16 * ((n : ℝ) + 1))) * ((n : ℝ) + 1) = 7 / 8 := by
    field_simp
    ring
  rw [e] at hd
  linarith

/-! ### The charts of one depth -/

section

variable {P : List Bool → Set (List Step)}

/-- The index set of the charts of depth `i`: a word of length `i`, a digit, a tube over the word and the first
step of a tube below it over the longer word. -/
def chartIdx (P : List Bool → Set (List Step)) (i : ℕ) : Set (List Bool × Bool × List Step × Step) :=
  {c | c.1.length = i ∧ c.2.2.1 ∈ P c.1 ∧ ∃ r : List Step, c.2.2.1 ++ c.2.2.2 :: r ∈ P (c.1 ++ [c.2.1])}

theorem headD_drop_append (p : List Step) (st : Step) (r : List Step) (d : Step) :
    ((p ++ st :: r).drop p.length).headD d = st := by
  induction p with
  | nil => rfl
  | cons a p ih => exact ih

theorem finite_chartIdx (hP : IsPathDesign P) (i : ℕ) : (chartIdx P i).Finite := by
  have h : ((⋃ e ∈ {e : List Bool | e.length = i}, ⋃ d ∈ (univ : Set Bool), ⋃ p ∈ P e,
      (fun st : Step => ((e, d, p, st) : List Bool × Bool × List Step × Step)) ''
        ((fun p' : List Step => (p'.drop p.length).headD ⟨1, 0, false⟩) '' P (e ++ [d]))) :
      Set (List Bool × Bool × List Step × Step)).Finite :=
    (finite_length_eq i).biUnion fun e _ => finite_univ.biUnion fun d _ =>
      (hP.finite e).biUnion fun p _ => ((hP.finite (e ++ [d])).image _).image _
  refine h.subset ?_
  rintro ⟨e, d, p, st⟩ ⟨h1, h2, r, h3⟩
  exact mem_biUnion (show e ∈ {e : List Bool | e.length = i} from h1)
    (mem_biUnion (mem_univ d) (mem_biUnion h2 ⟨st, ⟨p ++ st :: r, h3, headD_drop_append p st r _⟩, rfl⟩))

/-- The chart of an index. -/
def chartOf (c : List Bool × Bool × List Step × Step) : OpenPartialHomeomorph Ambient Ambient :=
  levelProd (placeChart c.2.2.1 c.2.2.2) (winH (loN (c.1 ++ [c.2.1])) (hiN (c.1 ++ [c.2.1])) (loN_lt_hiN _))

theorem chartOf_apply (c : List Bool × Bool × List Step × Step) (q : Ambient) : chartOf c q =
    ((pathMap c.2.2.1 (outer c.2.2.2 (q.1, q.2.2))).1,
      (winH (loN (c.1 ++ [c.2.1])) (hiN (c.1 ++ [c.2.1])) (loN_lt_hiN _) q.2.1,
        (pathMap c.2.2.1 (outer c.2.2.2 (q.1, q.2.2))).2)) := by
  unfold chartOf
  rw [levelProd_apply, placeChart_apply]

theorem chartOf_source (c : List Bool × Bool × List Step × Step) : solidTorus 1 ⊆ (chartOf c).source := by
  intro q hq
  have h1 : ‖q.2.2‖ ≤ 1 := (norm_snd_le q.2).trans hq
  show (q.1, q.2.2) ∈ (placeChart c.2.2.1 c.2.2.2).source
  exact mem_placeChart_source (outer_unit_mem_openT c.2.2.2 (x := (q.1, q.2.2)) h1)

theorem chartOf_mem (c : List Bool × Bool × List Step × Step) {q : Ambient} (hq : q ∈ solidTorus 1) :
    ((chartOf c q).1, (chartOf c q).2.2) ∈ pathMap c.2.2.1 '' stageT ∧
      winLo c.1 c.2.1 ≤ (chartOf c q).2.1 ∧ (chartOf c q).2.1 ≤ winHi c.1 c.2.1 := by
  have h1 : ‖q.2.2‖ ≤ 1 := (norm_snd_le q.2).trans hq
  have h2 : |q.2.1| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le q.2).trans hq
  rw [chartOf_apply]
  refine ⟨⟨outer c.2.2.2 (q.1, q.2.2),
    openT_subset_stageT (outer_unit_mem_openT c.2.2.2 (x := (q.1, q.2.2)) h1), rfl⟩, ?_⟩
  exact winH_bounds _ _ _ h2

theorem chartOf_image_subset_piece (c : List Bool × Bool × List Step × Step) :
    chartOf c '' solidTorus 1 ⊆ piece4 c.1 c.2.2.1 := by
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨h1, h2, h3⟩ := chartOf_mem c hq
  refine ⟨h1, ?_⟩
  show (chartOf c q).2.1 ∈ Icc (loN c.1) (hiN c.1)
  exact ⟨(win_arith c.1 c.2.1).1.trans h2, h3.trans (win_arith c.1 c.2.1).2⟩

/-- Two different first steps below one tube over one word have one valence and different ports. -/
theorem first_step_anti (hP : IsPathDesign P) {e' : List Bool} {p : List Step} {st st' : Step}
    {r r' : List Step} (h1 : p ++ st :: r ∈ P e') (h2 : p ++ st' :: r' ∈ P e') (hne : st ≠ st') :
    st.n = st'.n ∧ (st.k : ℕ) ≠ (st'.k : ℕ) := by
  have hne' : p ++ st :: r ≠ p ++ st' :: r' := by
    intro h
    have h' := List.append_cancel_left h
    rw [List.cons.injEq] at h'
    exact hne h'.1
  obtain ⟨q, a, b, t, t', e1, e2, hn, hk⟩ := hP.anti e' _ h1 _ h2 hne'
  have hab : a ≠ b := by
    rintro rfl
    exact hk rfl
  obtain ⟨a', -, hx, hy⟩ := split_common p e1 e2 hab
  cases a' with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at hx hy
    rw [hx.1, hy.1]
    exact ⟨hn, hk⟩
  | cons x a'' =>
    simp only [List.cons_append, List.cons.injEq] at hx hy
    exact absurd (hx.1.trans hy.1.symm) hne

theorem chartOf_disjoint (hP : IsPathDesign P) {i : ℕ} {c c' : List Bool × Bool × List Step × Step}
    (hc : c ∈ chartIdx P i) (hc' : c' ∈ chartIdx P i) (hne : c ≠ c') :
    Disjoint (chartOf c '' solidTorus 1) (chartOf c' '' solidTorus 1) := by
  obtain ⟨e, d, p, st⟩ := c
  obtain ⟨e', d', p', st'⟩ := c'
  have hl : e.length = i := hc.1
  have hl' : e'.length = i := hc'.1
  have hp : p ∈ P e := hc.2.1
  have hp' : p' ∈ P e' := hc'.2.1
  obtain ⟨r, hr⟩ : ∃ r : List Step, p ++ st :: r ∈ P (e ++ [d]) := hc.2.2
  obtain ⟨r', hr'⟩ : ∃ r : List Step, p' ++ st' :: r ∈ P (e' ++ [d']) := hc'.2.2
  rw [Set.disjoint_left]
  rintro X ⟨q, hq, rfl⟩ ⟨q', hq', hX⟩
  by_cases hep : e = e' ∧ p = p'
  · obtain ⟨he, hpp⟩ := hep
    subst he
    subst hpp
    have h2 : winLo e d ≤ (chartOf (e, d, p, st) q).2.1 := (chartOf_mem (e, d, p, st) hq).2.1
    have h3 : (chartOf (e, d, p, st) q).2.1 ≤ winHi e d := (chartOf_mem (e, d, p, st) hq).2.2
    have h2' : winLo e d' ≤ (chartOf (e, d, p, st) q).2.1 := by
      have h := (chartOf_mem (e, d', p, st') hq').2.1
      rw [hX] at h
      exact h
    have h3' : (chartOf (e, d, p, st) q).2.1 ≤ winHi e d' := by
      have h := (chartOf_mem (e, d', p, st') hq').2.2
      rw [hX] at h
      exact h
    by_cases hd : d = d'
    · subst hd
      have hst : st ≠ st' := by
        rintro rfl
        exact hne rfl
      obtain ⟨hn, hk⟩ := first_step_anti hP hr hr' hst
      have h1 : ‖q.2.2‖ ≤ 1 := (norm_snd_le q.2).trans hq
      have h1' : ‖q'.2.2‖ ≤ 1 := (norm_snd_le q'.2).trans hq'
      rw [chartOf_apply, chartOf_apply] at hX
      have e1' := congrArg Prod.fst hX
      have e2' := congrArg (fun Y : Ambient => Y.2.2) hX
      have e1 : (pathMap p (outer st' (q'.1, q'.2.2))).1 = (pathMap p (outer st (q.1, q.2.2))).1 := e1'
      have e2 : (pathMap p (outer st' (q'.1, q'.2.2))).2 = (pathMap p (outer st (q.1, q.2.2))).2 := e2'
      have h4 : outer st' (q'.1, q'.2.2) = outer st (q.1, q.2.2) :=
        pathMap_injOn p (openT_subset_stageT (outer_unit_mem_openT st' (x := (q'.1, q'.2.2)) h1'))
          (openT_subset_stageT (outer_unit_mem_openT st (x := (q.1, q.2.2)) h1)) (Prod.ext e1 e2)
      exact outer_unit_ne hn hk (x := (q.1, q.2.2)) (x' := (q'.1, q'.2.2)) h1 h1' h4.symm
    · have hsep := win_sep e
      cases d <;> cases d'
      · exact hd rfl
      · linarith
      · linarith
      · exact hd rfl
  · have h1 : chartOf (e, d, p, st) q ∈ piece4 e p := chartOf_image_subset_piece (e, d, p, st) ⟨q, hq, rfl⟩
    have h2 : chartOf (e, d, p, st) q ∈ piece4 e' p' :=
      chartOf_image_subset_piece (e', d', p', st') ⟨q', hq', hX⟩
    refine Set.disjoint_left.1 (piece4_disjoint hP (hl.trans hl'.symm) hp hp' ?_) h1 h2
    by_contra hcon
    exact hep ⟨by_contra fun h => hcon (Or.inl h), by_contra fun h => hcon (Or.inr h)⟩

/-- A piece of the next depth lies in the charted local tube of its first step. -/
theorem piece_subset_chart (e : List Bool) (d : Bool) (p : List Step) (st : Step) (r : List Step) :
    piece4 (e ++ [d]) (p ++ st :: r) ⊆ chartOf (e, d, p, st) '' localTube := by
  rintro X ⟨⟨y, hy, hXy⟩, hX2⟩
  obtain ⟨τ, hτ1, hτ2, hτ⟩ := winH_surj (loN (e ++ [d])) (hiN (e ++ [d])) (loN_lt_hiN _) hX2
  have hy' : pathMap r y ∈ stageT := pathMap_mapsTo r hy
  have hu : ‖(twistH (gaugeH st.s (pathMap r y))).2‖ ≤ 2 := by
    rw [norm_twist_gauge]
    exact mem_closedBall_zero_iff.1 hy'.2
  have hw : tubeChart (twistH (gaugeH st.s (pathMap r y))) ∈ levelTube (1 / 64) := tubeChart_mem_levelTube hu
  have hpath : pathMap (p ++ st :: r) y =
      pathMap p (outer st (tubeChart (twistH (gaugeH st.s (pathMap r y))))) := by
    rw [pathMap_append, Function.comp_apply, pathMap_cons, Function.comp_apply, stepMap_eq]
  have h5 : pathMap p (outer st (tubeChart (twistH (gaugeH st.s (pathMap r y))))) = (X.1, X.2.2) := by
    rw [← hpath]
    exact hXy
  refine ⟨((tubeChart (twistH (gaugeH st.s (pathMap r y)))).1,
    (τ, (tubeChart (twistH (gaugeH st.s (pathMap r y)))).2)), ⟨hw, hτ1, hτ2⟩, ?_⟩
  rw [chartOf_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show (pathMap p (outer st (tubeChart (twistH (gaugeH st.s (pathMap r y)))))).1 = X.1
    rw [h5]
  · show winH (loN (e ++ [d])) (hiN (e ++ [d])) (loN_lt_hiN _) τ = X.2.1
    exact hτ
  · show (pathMap p (outer st (tubeChart (twistH (gaugeH st.s (pathMap r y)))))).2 = X.2.2
    rw [h5]

end

/-- **The stages of a path design shrink.** -/
theorem idealStageShrink_holds : idealStageShrinkTarget := by
  intro P hP
  refine shrinksInside_of_localLevelStages (fun i => ?_)
  have hfin : Finite ↥(chartIdx P i) := (finite_chartIdx hP i).to_subtype
  let E : Fin (Nat.card ↥(chartIdx P i)) ≃ ↥(chartIdx P i) := (Finite.equivFin ↥(chartIdx P i)).symm
  refine ⟨Nat.card ↥(chartIdx P i), fun k => chartOf (E k).1, fun k => chartOf_source _, fun k => ?_, ?_, ?_⟩
  · refine (chartOf_image_subset_piece _).trans ?_
    intro X hX
    exact mem_stage4.2 ⟨(E k).1.1, (E k).2.1, (E k).1.2.2.1, (E k).2.2.1, hX⟩
  · intro k k' hkk
    exact chartOf_disjoint hP (E k).2 (E k').2 (fun h => hkk (E.injective (Subtype.ext h)))
  · intro x hx
    obtain ⟨e', he', p', hp', hx'⟩ := mem_stage4.1 hx
    have hcomp : connectedComponentIn (stage4 P (i + 1)) x ⊆ piece4 e' p' := by
      rw [← he']
      exact component_stage4 hP hp' hx'
    obtain ⟨e, d, rfl⟩ : ∃ (e : List Bool) (d : Bool), e' = e ++ [d] := by
      rcases List.eq_nil_or_concat e' with h | ⟨e, d, h⟩
      · rw [h] at he'
        simp at he'
      · exact ⟨e, d, by rw [h, List.concat_eq_append]⟩
    obtain ⟨p, hp, r, hr, rfl⟩ := hP.ext e d p' hp'
    obtain ⟨st, r', rfl⟩ := List.exists_cons_of_ne_nil hr
    have hlen : e.length = i := by
      simp only [List.length_append, List.length_cons, List.length_nil] at he'
      omega
    have hc : (e, d, p, st) ∈ chartIdx P i := ⟨hlen, hp, r', hp'⟩
    refine ⟨E.symm ⟨(e, d, p, st), hc⟩, hcomp.trans ?_⟩
    show piece4 (e ++ [d]) (p ++ st :: r') ⊆ chartOf (E (E.symm ⟨(e, d, p, st), hc⟩)).1 '' localTube
    rw [Equiv.apply_symm_apply]
    exact piece_subset_chart e d p st r'

end Poincare4D.IdealDesign
