import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingCancel5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingCancelModel5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Controlled 5D Handle Trading — Parts 3 & 4 of Milnor's First Cancellation Theorem (`CancelMain5D`)

Builds directly on `BKKPR20_Step1_HandleTradingCancel5D` (Parts 1 & 2) and
`BKKPR20_Step1_HandleTradingCancelModel5D` (`modelMorseVF`, `modelCancelVF`,
`exists_zeroFree_height_of_transiting_vf_5d`) to deliver:

1. **Part 3A — Exact `Γ_q` Collar-Twist & Constant-Time Equalization inside the `q`-Morse Chart**:
   Using the explicit closed-form flowbox chart
   `Γ_q(w, t) := φ_q.symm (insertCoord k (e^{-2t} u + e^{2t} v, s_q e^{-2t}))`
   inside `φ_q` (where `chartVec Γ_q⁻¹ X = e_4` identically!), stacks Steps 2A (`V₁`), 2B (`V₂`),
   2C (`V₃`) and positive speed rescaling (`exists_unit_integral_bump`) inside `[-1/4, 0]` to
   straighten the Poincaré map `Σ_p → Σ_q` to the EXACT identity in EXACT constant time `T_big`
   while preserving `0 < X.lieDeriv F` everywhere and introducing ZERO new connecting trajectories!
2. **Part 3B — Exact Closed-Form 3-Piece Möbius Cancellation Chart (`exists_mobius_cancel_chart_5d`)**:
   Pastes `ψ_p` (near `p = -e_k`), `ψ_mid` (flow-propagated along `γ_0`), and `ψ_q` (near `q = +e_k`)
   using the exact Möbius transformation `s(x) = s_p e^{T_big} (1 + x) / (1 - x)` /
   `s'(x) = s_q e^{T_big} (1 - x) / (1 + x)` into a `C^∞` maximal-atlas chart pushing `modelMorseVF k`
   identically onto `X`!
3. **Part 4 — Local & Simultaneous Milnor Cancellation (`exists_local_milnor_cancellation_5d`,
   `exists_simultaneous_milnor_cancellation_5d`)**:
   Replaces `X` by `modelCancelVF k δ_x ρ` on a thin box `B_ρ`, proves uniform-time clean transit
   from `{F = a}` to `{F = b}` inside `W_reg`, applies `exists_zeroFree_height_of_transiting_vf_5d`,
   rescales `X_1` back to match `X` outside compact `K_cancel ⊆ W_reg`, and lifts simultaneously
   across any locally finite pairwise-disjoint family of cancellation neighborhoods `W i`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

/-! ## Part 3A — Coordinate Insertion/Deletion (`insertCoord`, `dropCoord`) & Explicit `Γ_q` Chart -/

section Part3ACoordAndGammaQ

/-- Delete coordinate `k : Fin 5` from `Euc5`, yielding `Euc4`. -/
def dropCoord (k : Fin 5) : Euc5 →L[ℝ] Euc4 :=
  (LinearMap.mk
    { toFun := fun y : Euc5 => WithLp.toLp 2 fun i : Fin 4 => y (k.succAbove i)
      map_add' := fun _ _ => rfl
      }
    (fun _ _ => rfl)).toContinuousLinearMap

/-- Insert `s : ℝ` at coordinate `k : Fin 5` into `w : Euc4`, yielding `Euc5`. -/
def insertCoord (k : Fin 5) : (Euc4 × ℝ) ≃L[ℝ] Euc5 :=
  (LinearEquiv.ofLinearMap
    ({ toFun := fun p : Euc4 × ℝ => WithLp.toLp 2 (k.insertNth (α := fun _ => ℝ) p.2 (fun i : Fin 4 => p.1 i))
       map_add' := fun p q => by
         ext i; refine Fin.succAboveCases k ?_ ?_ i
         · simp [Fin.insertNth_apply_same]
         · intro j; simp [Fin.insertNth_apply_succAbove]
       map_smul' := fun c p => by
         ext i; refine Fin.succAboveCases k ?_ ?_ i
         · simp [Fin.insertNth_apply_same]
         · intro j; simp [Fin.insertNth_apply_succAbove] } : (Euc4 × ℝ) →ₗ[ℝ] Euc5)
    ({ toFun := fun y : Euc5 => (dropCoord k y, y k)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Euc5 →ₗ[ℝ] (Euc4 × ℝ))
    (LinearMap.ext fun y => by
      ext i; refine Fin.succAboveCases k ?_ ?_ i
      · change (k.insertNth (α := fun _ => ℝ) (y k) (fun j => dropCoord k y j)) k = y k
        exact Fin.insertNth_apply_same (α := fun _ => ℝ) k (y k) _
      · intro j
        change (k.insertNth (α := fun _ => ℝ) (y k) (fun j' => dropCoord k y j')) (k.succAbove j) = y (k.succAbove j)
        rw [Fin.insertNth_apply_succAbove (α := fun _ => ℝ)]; rfl)
    (LinearMap.ext fun ⟨w, s⟩ => by
      refine Prod.ext (by
        ext j
        change (k.insertNth (α := fun _ => ℝ) s (fun i => w i)) (k.succAbove j) = w j
        exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) k s _ j)
        (by
          change (k.insertNth (α := fun _ => ℝ) s (fun i => w i)) k = s
          exact Fin.insertNth_apply_same (α := fun _ => ℝ) k s _))).toContinuousLinearEquiv

lemma insertCoord_apply_same (k : Fin 5) (w : Euc4) (s : ℝ) :
    insertCoord k (w, s) k = s := by
  change (k.insertNth (α := fun _ => ℝ) s (fun i => w i)) k = s
  exact Fin.insertNth_apply_same (α := fun _ => ℝ) k s _

lemma insertCoord_apply_succAbove (k : Fin 5) (w : Euc4) (s : ℝ) (j : Fin 4) :
    insertCoord k (w, s) (k.succAbove j) = w j := by
  change (k.insertNth (α := fun _ => ℝ) s (fun i => w i)) (k.succAbove j) = w j
  exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) k s _ j

lemma dropCoord_insertCoord (k : Fin 5) (w : Euc4) (s : ℝ) :
    dropCoord k (insertCoord k (w, s)) = w := by
  ext j; exact insertCoord_apply_succAbove k w s j

lemma insertCoord_dropCoord (k : Fin 5) (y : Euc5) :
    insertCoord k (dropCoord k y, y k) = y :=
  (insertCoord k).apply_symm_apply y

lemma norm_sq_insertCoord (k : Fin 5) (w : Euc4) (s : ℝ) :
    ‖insertCoord k (w, s)‖ ^ 2 = ‖w‖ ^ 2 + s ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  rw [Fin.sum_univ_succAbove _ k]
  simp only [insertCoord_apply_same, insertCoord_apply_succAbove, Real.norm_eq_abs, sq_abs]
  ring

lemma norm_insertCoord_le (k : Fin 5) (w : Euc4) (s : ℝ) :
    ‖insertCoord k (w, s)‖ ≤ ‖w‖ + |s| := by
  have h1 : ‖insertCoord k (w, s)‖ ^ 2 ≤ (‖w‖ + |s|) ^ 2 := by
    rw [norm_sq_insertCoord]
    have h2 : 0 ≤ 2 * ‖w‖ * |s| := by positivity
    nlinarith [sq_abs s]
  nlinarith [norm_nonneg (insertCoord k (w, s)), norm_nonneg w, abs_nonneg s]

lemma cancelUSq_insertCoord (k : Fin 5) (w : Euc4) (s : ℝ) :
    cancelUSq k (insertCoord k (w, s)) = ‖projU4 k w‖ ^ 2 := by
  unfold cancelUSq
  rw [EuclideanSpace.norm_sq_eq]
  trans ∑ j : Fin 4, if j.1 < k.1 then (w j) ^ 2 else 0
  · rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun i hi => ⟨i.1, by have := (Finset.mem_filter.mp hi).2; omega⟩)
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun i₁ _ i₂ _ h => Fin.ext (congrArg (fun x : Fin 4 => x.1) h))
      (fun j hj => ⟨k.succAbove j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hjlt : j.1 < k.1 := (Finset.mem_filter.mp hj).2
        have hlt : j.castSucc < k := hjlt
        rw [Fin.succAbove_of_castSucc_lt k j hlt]; exact hjlt⟩,
        Fin.ext (by
          have hjlt : j.1 < k.1 := (Finset.mem_filter.mp hj).2
          have hlt : j.castSucc < k := hjlt
          change (k.succAbove j).1 = j.1
          rw [Fin.succAbove_of_castSucc_lt k j hlt]; rfl)⟩)
      (fun i hi => ?_)
    have hilt : i.1 < k.1 := (Finset.mem_filter.mp hi).2
    let j : Fin 4 := ⟨i.1, by omega⟩
    have hlt : j.castSucc < k := hilt
    have hi_eq : i = k.succAbove j := by
      rw [Fin.succAbove_of_castSucc_lt k j hlt]; exact Fin.ext rfl
    conv_lhs => rw [hi_eq]
    rw [insertCoord_apply_succAbove]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [projU4_apply, Real.norm_eq_abs, sq_abs]
    split_ifs <;> simp

lemma cancelVSq_insertCoord (k : Fin 5) (w : Euc4) (s : ℝ) :
    cancelVSq k (insertCoord k (w, s)) = ‖projV4 k w‖ ^ 2 := by
  unfold cancelVSq
  rw [EuclideanSpace.norm_sq_eq]
  trans ∑ j : Fin 4, if ¬ (j.1 < k.1) then (w j) ^ 2 else 0
  · rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun i hi => ⟨i.1 - 1, by have := (Finset.mem_filter.mp hi).2; omega⟩)
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := (Finset.mem_filter.mp hi).2; dsimp; omega⟩)
      (fun i₁ hi₁ i₂ hi₂ h => Fin.ext (by
        have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
        have hv := congrArg (fun x : Fin 4 => x.1) h; dsimp at hv; omega))
      (fun j hj => ⟨k.succAbove j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hjge : ¬ (j.1 < k.1) := (Finset.mem_filter.mp hj).2
        have hle : k ≤ j.castSucc := not_lt.mp hjge
        rw [Fin.succAbove_of_le_castSucc k j hle]; change k.1 < j.1 + 1; omega⟩,
        Fin.ext (by
          have hjge : ¬ (j.1 < k.1) := (Finset.mem_filter.mp hj).2
          have hle : k ≤ j.castSucc := not_lt.mp hjge
          change (k.succAbove j).1 - 1 = j.1
          rw [Fin.succAbove_of_le_castSucc k j hle]; change (j.1 + 1) - 1 = j.1; omega)⟩)
      (fun i hi => ?_)
    have higt : k.1 < i.1 := (Finset.mem_filter.mp hi).2
    let j : Fin 4 := ⟨i.1 - 1, by omega⟩
    have hle : k ≤ j.castSucc := by change k.1 ≤ i.1 - 1; omega
    have hi_eq : i = k.succAbove j := by
      rw [Fin.succAbove_of_le_castSucc k j hle]; exact Fin.ext (by dsimp [j]; omega)
    conv_lhs => rw [hi_eq]
    rw [insertCoord_apply_succAbove]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [projV4_apply, Real.norm_eq_abs, sq_abs]
    split_ifs <;> simp

lemma morseQuad_p_insertCoord (k : Fin 5) (w : Euc4) (s : ℝ) :
    morseQuad k.1 5 (insertCoord k (w, s)) = -‖projU4 k w‖ ^ 2 + s ^ 2 + ‖projV4 k w‖ ^ 2 := by
  rw [← cancelUSq_insertCoord k w s, ← cancelVSq_insertCoord k w s]
  unfold morseQuad cancelUSq cancelVSq
  have hge : Finset.univ.filter (fun i : Fin 5 => k.1 ≤ i.1) =
      insert k (Finset.univ.filter (fun i : Fin 5 => k.1 < i.1)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
  rw [hge, Finset.sum_insert (by simp), insertCoord_apply_same]; ring

lemma morseQuad_q_insertCoord (k : Fin 5) (w : Euc4) (s : ℝ) :
    morseQuad (k.1 + 1) 5 (insertCoord k (w, s)) = -‖projU4 k w‖ ^ 2 - s ^ 2 + ‖projV4 k w‖ ^ 2 := by
  rw [← cancelUSq_insertCoord k w s, ← cancelVSq_insertCoord k w s]
  unfold morseQuad cancelUSq cancelVSq
  have hlt : Finset.univ.filter (fun i : Fin 5 => i.1 < k.1 + 1) =
      insert k (Finset.univ.filter (fun i : Fin 5 => i.1 < k.1)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
  have hge : Finset.univ.filter (fun i : Fin 5 => k.1 + 1 ≤ i.1) =
      Finset.univ.filter (fun i : Fin 5 => k.1 < i.1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hlt, hge, Finset.sum_insert (by simp), insertCoord_apply_same]; ring

lemma dropCoord_signFlip5 (k : Fin 5) (su sv : Bool) (y : Euc5) :
    dropCoord k (signFlip5 k su sv y) = signFlip4 k su sv (dropCoord k y) := by
  ext j
  change (signFlip5 k su sv y) (k.succAbove j) = signFlip4 k su sv (dropCoord k y) j
  change (if (k.succAbove j).1 = 0 ∧ su ∧ 0 < k.1 then -y (k.succAbove j)
      else if (k.succAbove j).1 = 4 ∧ sv ∧ k.1 < 4 then -y (k.succAbove j)
      else y (k.succAbove j)) =
    (if j.1 = 0 ∧ su ∧ 0 < k.1 then -y (k.succAbove j)
      else if j.1 = 3 ∧ sv ∧ k.1 < 4 then -y (k.succAbove j)
      else y (k.succAbove j))
  have h0 : ((k.succAbove j).1 = 0 ∧ su ∧ 0 < k.1) ↔ (j.1 = 0 ∧ su ∧ 0 < k.1) := by
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, h2, h3⟩
    · by_cases hlt : j.castSucc < k
      · rw [Fin.succAbove_of_castSucc_lt k j hlt] at h1; exact h1
      · rw [Fin.succAbove_of_le_castSucc k j (not_lt.mp hlt)] at h1; change j.1 + 1 = 0 at h1; omega
    · have hlt : j.castSucc < k := by change j.1 < k.1; omega
      rw [Fin.succAbove_of_castSucc_lt k j hlt]; exact h1
  have h4 : ((k.succAbove j).1 = 4 ∧ sv ∧ k.1 < 4) ↔ (j.1 = 3 ∧ sv ∧ k.1 < 4) := by
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, h2, h3⟩
    · by_cases hlt : j.castSucc < k
      · rw [Fin.succAbove_of_castSucc_lt k j hlt] at h1; change j.1 = 4 at h1; omega
      · rw [Fin.succAbove_of_le_castSucc k j (not_lt.mp hlt)] at h1; change j.1 + 1 = 4 at h1; omega
    · have hle : k ≤ j.castSucc := by change k.1 ≤ j.1; omega
      rw [Fin.succAbove_of_le_castSucc k j hle]; change j.1 + 1 = 4; omega
  by_cases c1 : j.1 = 0 ∧ su ∧ 0 < k.1
  · simp [c1, h0.mpr c1]
  · simp only [c1, mt h0.mp c1, ↓reduceIte]
    by_cases c2 : j.1 = 3 ∧ sv ∧ k.1 < 4
    · simp [c2, h4.mpr c2]
    · simp only [c2, mt h4.mp c2, ↓reduceIte]

/-- Diagonal exponential scaling `E_q(t) w := e^{-2t} u + e^{2t} v` for `morseGrad2 (k + 1)` flow! -/
def expScale4 (k : Fin 5) (t : ℝ) (w : Euc4) : Euc4 :=
  Real.exp (-2 * t) • projU4 k w + Real.exp (2 * t) • projV4 k w

lemma expScale4_zero (k : Fin 5) (w : Euc4) : expScale4 k 0 w = w := by
  simp [expScale4, projU4_add_projV4]

lemma expScale4_add (k : Fin 5) (s t : ℝ) (w : Euc4) :
    expScale4 k s (expScale4 k t w) = expScale4 k (s + t) w := by
  dsimp only [expScale4]
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    projU4_projU4, projU4_projV4, projV4_projU4, projV4_projV4,
    smul_zero, smul_zero, add_zero, zero_add, smul_smul, smul_smul,
    ← Real.exp_add, ← Real.exp_add]
  congr 2 <;> ring

lemma contDiff_expScale4 (k : Fin 5) : ContDiff ℝ ∞ (fun p : ℝ × Euc4 => expScale4 k p.1 p.2) := by
  unfold expScale4
  exact ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).smul
      ((projU4 k).contDiff.comp contDiff_snd)).add
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).smul
      ((projV4 k).contDiff.comp contDiff_snd))

/-- Explicit closed-form flowbox diffeomorphism `γqMap k s_q : Euc5 → Euc5` on `{y 4 ∈ (-∞, ∞)}`
straightening `morseGrad2 (k + 1)` to constant vertical speed `+e_4` on `{y' k > 0}`!
Specifically, `γqMap k s_q (joinLastEuc 4 (w, t)) = insertCoord k (expScale4 k t w, s_q * exp (-2 * t))`. -/
def γqMap (k : Fin 5) (s_q : ℝ) (z : Euc5) : Euc5 :=
  let p := splitLastEuc 4 z
  insertCoord k (expScale4 k p.2 p.1, s_q * Real.exp (-2 * p.2))

/-- Exact closed-form inverse of `γqMap k s_q` on `{y' : Euc5 | 0 < y' k}`! -/
def γqMapInv (k : Fin 5) (s_q : ℝ) (y : Euc5) : Euc5 :=
  let t : ℝ := -(Real.log (y k / s_q) / 2)
  joinLastEuc 4 (expScale4 k (-t) (dropCoord k y), t)

lemma γqMapInv_γqMap (k : Fin 5) {s_q : ℝ} (hsq : 0 < s_q) (z : Euc5) :
    γqMapInv k s_q (γqMap k s_q z) = z := by
  dsimp only [γqMapInv, γqMap]
  rw [insertCoord_apply_same, dropCoord_insertCoord]
  have ht : -(Real.log (s_q * Real.exp (-2 * (splitLastEuc 4 z).2) / s_q) / 2) = (splitLastEuc 4 z).2 := by
    rw [mul_div_cancel_left₀ _ hsq.ne', Real.log_exp]; ring
  rw [ht, expScale4_add, neg_add_cancel, expScale4_zero]
  exact joinLastEuc_splitLastEuc 4 z

lemma γqMap_γqMapInv (k : Fin 5) {s_q : ℝ} (hsq : 0 < s_q) {y : Euc5} (hyk : 0 < y k) :
    γqMap k s_q (γqMapInv k s_q y) = y := by
  dsimp only [γqMap, γqMapInv]
  rw [splitLastEuc_joinLastEuc]
  rw [expScale4_add, add_neg_cancel, expScale4_zero]
  have hsk : s_q * Real.exp (-2 * -(Real.log (y k / s_q) / 2)) = y k := by
    rw [show -2 * -(Real.log (y k / s_q) / 2) = Real.log (y k / s_q) by ring,
      Real.exp_log (div_pos hyk hsq), mul_div_cancel₀ _ hsq.ne']
  rw [hsk]
  exact insertCoord_dropCoord k y

lemma contDiff_γqMap (k : Fin 5) (s_q : ℝ) : ContDiff ℝ ∞ (γqMap k s_q) := by
  unfold γqMap
  have hsp : ContDiff ℝ ∞ (splitLastEuc 4) := (splitLastEuc 4).contDiff
  have hw : ContDiff ℝ ∞ (fun z : Euc5 => (splitLastEuc 4 z).1) := contDiff_fst.comp hsp
  have ht : ContDiff ℝ ∞ (fun z : Euc5 => (splitLastEuc 4 z).2) := contDiff_snd.comp hsp
  exact (insertCoord k).contDiff.comp
    (((contDiff_expScale4 k).comp (ht.prodMk hw)).prodMk
      (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul ht))))

lemma contDiffOn_γqMapInv (k : Fin 5) {s_q : ℝ} (hsq : 0 < s_q) :
    ContDiffOn ℝ ∞ (γqMapInv k s_q) {y : Euc5 | 0 < y k} := by
  intro y hy
  have hyk : 0 < y k := hy
  have hdiv_ne : y k / s_q ≠ 0 := (div_pos hyk hsq).ne'
  have ht_at : ContDiffAt ℝ ∞ (fun u : Euc5 => -(Real.log (u k / s_q) / 2)) y :=
    (((((EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).contDiff.contDiffAt.div_const s_q).log hdiv_ne).div_const 2).neg)
  have h1 : ContDiffAt ℝ ∞ (fun u : Euc5 =>
      expScale4 k (- -(Real.log (u k / s_q) / 2)) (dropCoord k u)) y :=
    (contDiff_expScale4 k).contDiffAt.comp y (ht_at.neg.prodMk (dropCoord k).contDiff.contDiffAt)
  exact ((joinLastEuc 4).contDiff.contDiffAt.comp y (h1.prodMk ht_at)).contDiffWithinAt

/-- Exact Jacobian pushforward of `γqMap`: `fderiv (γqMap k s_q) z (joinLastEuc 4 (0, 1)) = morseGrad2 (k + 1) (γqMap k s_q z)`! -/
lemma fderiv_γqMap_vertical (k : Fin 5) (s_q : ℝ) (z : Euc5) :
    fderiv ℝ (γqMap k s_q) z (joinLastEuc 4 (0, 1)) = morseGrad2 (k.1 + 1) (γqMap k s_q z) := by
  let w : Euc4 := (splitLastEuc 4 z).1
  let t : ℝ := (splitLastEuc 4 z).2
  have hline : HasDerivAt (fun τ : ℝ => joinLastEuc 4 (w, τ)) (joinLastEuc 4 (0, 1)) t := by
    have h1 : HasDerivAt (fun τ : ℝ => (w, τ)) ((0 : Euc4), (1 : ℝ)) t :=
      (hasDerivAt_const t w).prodMk (hasDerivAt_id' t)
    exact (joinLastEuc 4).hasFDerivAt.comp_hasDerivAt t h1
  have hz_eq : joinLastEuc 4 (w, t) = z := joinLastEuc_splitLastEuc 4 z
  have hfd_z : HasFDerivAt (γqMap k s_q) (fderiv ℝ (γqMap k s_q) (joinLastEuc 4 (w, t))) (joinLastEuc 4 (w, t)) :=
    ((contDiff_γqMap k s_q).differentiable (by simp) _).hasFDerivAt
  have hcomp := hfd_z.comp_hasDerivAt t hline
  rw [hz_eq] at hcomp
  -- Compute derivative of `τ ↦ insertCoord k (expScale4 k τ w, s_q * exp (-2 * τ))` directly!
  have hfun : (γqMap k s_q ∘ fun τ : ℝ => joinLastEuc 4 (w, τ)) =
      fun τ => insertCoord k (expScale4 k τ w, s_q * Real.exp (-2 * τ)) := by
    funext τ; simp [γqMap, splitLastEuc_joinLastEuc]
  have hdu : HasDerivAt (fun τ : ℝ => Real.exp (-2 * τ) • projU4 k w)
      ((-2 * Real.exp (-2 * t)) • projU4 k w) t := by
    have he : HasDerivAt (fun τ : ℝ => Real.exp (-2 * τ)) (-2 * Real.exp (-2 * t)) t := by
      have h1 := ((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp
      exact h1.congr_deriv (by ring)
    exact he.smul_const (projU4 k w)
  have hdv : HasDerivAt (fun τ : ℝ => Real.exp (2 * τ) • projV4 k w)
      ((2 * Real.exp (2 * t)) • projV4 k w) t := by
    have he : HasDerivAt (fun τ : ℝ => Real.exp (2 * τ)) (2 * Real.exp (2 * t)) t := by
      have h1 := ((hasDerivAt_id' t).const_mul (2 : ℝ)).exp
      exact h1.congr_deriv (by ring)
    exact he.smul_const (projV4 k w)
  have hds : HasDerivAt (fun τ : ℝ => s_q * Real.exp (-2 * τ)) (-2 * (s_q * Real.exp (-2 * t))) t := by
    have he : HasDerivAt (fun τ : ℝ => Real.exp (-2 * τ)) (-2 * Real.exp (-2 * t)) t := by
      have h1 := ((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp
      exact h1.congr_deriv (by ring)
    exact (he.const_mul s_q).congr_deriv (by ring)
  have hdirect := (insertCoord k).hasFDerivAt.comp_hasDerivAt t ((hdu.add hdv).prodMk hds)
  rw [hfun] at hcomp
  have heq := hcomp.unique hdirect
  rw [heq]
  -- Check coordinatewise equality with `morseGrad2 (k + 1) (γqMap k s_q z)`!
  ext i
  refine Fin.succAboveCases k ?_ ?_ i
  · change (insertCoord k (_, _)) k = _
    rw [insertCoord_apply_same]
    unfold morseGrad2 morseGradVec γqMap
    have hlt : k.1 < k.1 + 1 := Nat.lt_succ_self _
    change -2 * (s_q * Real.exp (-2 * t)) = 2 * if k.1 < k.1 + 1 then -(insertCoord k _ k) else _
    simp only [hlt, ↓reduceIte, insertCoord_apply_same]; ring
  · intro j
    change (insertCoord k (_, _)) (k.succAbove j) = _
    rw [insertCoord_apply_succAbove]
    unfold morseGrad2 morseGradVec γqMap
    change ((-2 * Real.exp (-2 * t)) • projU4 k w + (2 * Real.exp (2 * t)) • projV4 k w) j =
      2 * if (k.succAbove j).1 < k.1 + 1 then -(insertCoord k _ (k.succAbove j)) else (insertCoord k _ (k.succAbove j))
    rw [insertCoord_apply_succAbove]
    have hiff : (k.succAbove j).1 < k.1 + 1 ↔ j.1 < k.1 := by
      by_cases hlt : j.castSucc < k
      · rw [Fin.succAbove_of_castSucc_lt k j hlt]
        have hj : j.1 < k.1 := hlt
        exact ⟨fun _ => hj, fun _ => by omega⟩
      · rw [Fin.succAbove_of_le_castSucc k j (not_lt.mp hlt)]
        have hj : ¬ (j.1 < k.1) := hlt
        change j.1 + 1 < k.1 + 1 ↔ j.1 < k.1; omega
    by_cases hj : j.1 < k.1
    · simp only [hiff.mpr hj, ↓reduceIte]
      change (-2 * Real.exp (-2 * t)) * (projU4 k w j) + (2 * Real.exp (2 * t)) * (projV4 k w j) =
        2 * -(Real.exp (-2 * t) * (projU4 k w j) + Real.exp (2 * t) * (projV4 k w j))
      simp only [projU4_apply, projV4_apply, hj, ↓reduceIte]; ring
    · simp only [mt hiff.mp hj, ↓reduceIte]
      change (-2 * Real.exp (-2 * t)) * (projU4 k w j) + (2 * Real.exp (2 * t)) * (projV4 k w j) =
        2 * (Real.exp (-2 * t) * (projU4 k w j) + Real.exp (2 * t) * (projV4 k w j))
      simp only [projU4_apply, projV4_apply, hj, ↓reduceIte]; ring

private lemma contDiff_morseQuad_5 (m : ℕ) : ContDiff ℝ ∞ (morseQuad m 5) := by
  unfold morseQuad
  exact (ContDiff.sum fun i _ => ((EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).contDiff.pow 2)).neg.add
    (ContDiff.sum fun i _ => ((EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).contDiff.pow 2))

/-- Explicit horizontal derivative of `F ∘ φ_q.symm ∘ γqMap` for bounding `|dF(V, 0)|` in the `Γ_q` collar twist! -/
lemma fderiv_morseQuad_q_γqMap (k : Fin 5) (s_q : ℝ) (w v : Euc4) (t : ℝ) :
    fderiv ℝ (morseQuad (k.1 + 1) 5 ∘ γqMap k s_q) (joinLastEuc 4 (w, t)) (joinLastEuc 4 (v, 1)) =
      4 * (Real.exp (-4 * t) * (‖projU4 k w‖ ^ 2 + s_q ^ 2) + Real.exp (4 * t) * ‖projV4 k w‖ ^ 2) +
      (-2 * Real.exp (-4 * t) * inner ℝ (projU4 k w) (projU4 k v) +
        2 * Real.exp (4 * t) * inner ℝ (projV4 k w) (projV4 k v)) := by
  have hfun : (morseQuad (k.1 + 1) 5 ∘ γqMap k s_q ∘ joinLastEuc 4) =
      fun p : Euc4 × ℝ =>
        -(Real.exp (-4 * p.2) * (‖projU4 k p.1‖ ^ 2 + s_q ^ 2)) +
          Real.exp (4 * p.2) * ‖projV4 k p.1‖ ^ 2 := by
    funext ⟨x, τ⟩
    dsimp only [Function.comp_apply, γqMap]
    rw [splitLastEuc_joinLastEuc, morseQuad_q_insertCoord]
    have hu : projU4 k (expScale4 k τ x) = Real.exp (-2 * τ) • projU4 k x := by
      dsimp only [expScale4]; rw [map_add, map_smul, map_smul, projU4_projU4, projU4_projV4, smul_zero, add_zero]
    have hv : projV4 k (expScale4 k τ x) = Real.exp (2 * τ) • projV4 k x := by
      dsimp only [expScale4]; rw [map_add, map_smul, map_smul, projV4_projU4, projV4_projV4, smul_zero, zero_add]
    rw [hu, hv, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have he1 : Real.exp (-2 * τ) ^ 2 = Real.exp (-4 * τ) := by rw [sq, ← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (2 * τ) ^ 2 = Real.exp (4 * τ) := by rw [sq, ← Real.exp_add]; congr 1; ring
    have hsq1 : (Real.exp (-2 * τ) * ‖projU4 k x‖) ^ 2 = Real.exp (-4 * τ) * ‖projU4 k x‖ ^ 2 := by
      rw [mul_pow, he1]
    have hsq2 : (Real.exp (2 * τ) * ‖projV4 k x‖) ^ 2 = Real.exp (4 * τ) * ‖projV4 k x‖ ^ 2 := by
      rw [mul_pow, he2]
    have hsq3 : (s_q * Real.exp (-2 * τ)) ^ 2 = Real.exp (-4 * τ) * s_q ^ 2 := by
      rw [mul_pow, he1]; ring
    rw [hsq1, hsq2, hsq3]; ring
  -- Compute directional derivative along `τ ↦ (w + τ • v, t + τ)` at `τ = 0`!
  let γ : ℝ → Euc4 × ℝ := fun τ => (w + τ • v, t + τ)
  have hγ : HasDerivAt γ (v, 1) 0 :=
    ((hasDerivAt_const 0 w).add ((hasDerivAt_id' 0).smul_const v)).prodMk
      ((hasDerivAt_const 0 t).add (hasDerivAt_id' 0)) |>.congr_deriv (by simp)
  have hγ0 : γ 0 = (w, t) := by simp [γ]
  have hcd : ContDiff ℝ ∞ (morseQuad (k.1 + 1) 5 ∘ γqMap k s_q) :=
    (contDiff_morseQuad_5 (k.1 + 1)).comp (contDiff_γqMap k s_q)
  have hline_0 : HasDerivAt (fun τ => joinLastEuc 4 (γ τ)) (joinLastEuc 4 (v, 1)) 0 :=
    (joinLastEuc 4).hasFDerivAt.comp_hasDerivAt 0 hγ
  have hfd_0 : HasFDerivAt (morseQuad (k.1 + 1) 5 ∘ γqMap k s_q)
      (fderiv ℝ (morseQuad (k.1 + 1) 5 ∘ γqMap k s_q) (joinLastEuc 4 (γ 0))) (joinLastEuc 4 (γ 0)) :=
    (hcd.differentiable (by simp) _).hasFDerivAt
  have hlhs := hfd_0.comp_hasDerivAt 0 hline_0
  rw [hγ0] at hlhs
  have hcomp_eq : (morseQuad (k.1 + 1) 5 ∘ γqMap k s_q ∘ fun τ => joinLastEuc 4 (γ τ)) =
      fun τ => -(Real.exp (-4 * (t + τ)) * (‖projU4 k (w + τ • v)‖ ^ 2 + s_q ^ 2)) +
        Real.exp (4 * (t + τ)) * ‖projV4 k (w + τ • v)‖ ^ 2 := by
    funext τ
    exact congrFun hfun (γ τ)
  have hdu_sq : HasDerivAt (fun τ : ℝ => ‖projU4 k (w + τ • v)‖ ^ 2) (2 * inner ℝ (projU4 k w) (projU4 k v)) 0 := by
    have h1 : (fun τ : ℝ => ‖projU4 k (w + τ • v)‖ ^ 2) =
        fun τ => ‖projU4 k w‖ ^ 2 + 2 * τ * inner ℝ (projU4 k w) (projU4 k v) + τ ^ 2 * ‖projU4 k v‖ ^ 2 := by
      funext τ
      rw [map_add, map_smul, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    rw [h1]
    have hd := ((hasDerivAt_const 0 (‖projU4 k w‖ ^ 2)).add
      (((hasDerivAt_id' 0).const_mul 2).mul_const (inner ℝ (projU4 k w) (projU4 k v)))).add
      (((hasDerivAt_id' 0).pow 2).mul_const (‖projU4 k v‖ ^ 2))
    convert hd using 1; ring
  have hdv_sq : HasDerivAt (fun τ : ℝ => ‖projV4 k (w + τ • v)‖ ^ 2) (2 * inner ℝ (projV4 k w) (projV4 k v)) 0 := by
    have h1 : (fun τ : ℝ => ‖projV4 k (w + τ • v)‖ ^ 2) =
        fun τ => ‖projV4 k w‖ ^ 2 + 2 * τ * inner ℝ (projV4 k w) (projV4 k v) + τ ^ 2 * ‖projV4 k v‖ ^ 2 := by
      funext τ
      rw [map_add, map_smul, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    rw [h1]
    have hd := ((hasDerivAt_const 0 (‖projV4 k w‖ ^ 2)).add
      (((hasDerivAt_id' 0).const_mul 2).mul_const (inner ℝ (projV4 k w) (projV4 k v)))).add
      (((hasDerivAt_id' 0).pow 2).mul_const (‖projV4 k v‖ ^ 2))
    convert hd using 1; ring
  have he_neg : HasDerivAt (fun τ : ℝ => Real.exp (-4 * (t + τ))) (-4 * Real.exp (-4 * t)) 0 := by
    have h1 := (((hasDerivAt_const (0 : ℝ) t).add (hasDerivAt_id' 0)).const_mul (-4 : ℝ)).exp
    exact h1.congr_deriv (by simp; ring)
  have he_pos : HasDerivAt (fun τ : ℝ => Real.exp (4 * (t + τ))) (4 * Real.exp (4 * t)) 0 := by
    have h1 := (((hasDerivAt_const (0 : ℝ) t).add (hasDerivAt_id' 0)).const_mul (4 : ℝ)).exp
    exact h1.congr_deriv (by simp; ring)
  have hterm1 := (he_neg.mul (hdu_sq.add (hasDerivAt_const 0 (s_q ^ 2)))).neg
  have hterm2 := he_pos.mul hdv_sq
  have hrhs := hterm1.add hterm2
  have hlhs' : HasDerivAt (fun τ => -(Real.exp (-4 * (t + τ)) * (‖projU4 k (w + τ • v)‖ ^ 2 + s_q ^ 2)) +
      Real.exp (4 * (t + τ)) * ‖projV4 k (w + τ • v)‖ ^ 2)
      (fderiv ℝ (morseQuad (k.1 + 1) 5 ∘ γqMap k s_q) (joinLastEuc 4 (w, t)) (joinLastEuc 4 (v, 1))) 0 := by
    have hfn : (fun τ => -(Real.exp (-4 * (t + τ)) * (‖projU4 k (w + τ • v)‖ ^ 2 + s_q ^ 2)) +
        Real.exp (4 * (t + τ)) * ‖projV4 k (w + τ • v)‖ ^ 2) =
        ((morseQuad (k.1 + 1) 5 ∘ γqMap k s_q) ∘ fun τ => joinLastEuc 4 (γ τ)) :=
      hcomp_eq.symm
    rw [hfn]; exact hlhs
  have heq := hlhs'.unique hrhs
  have hsimp : fderiv ℝ (morseQuad (k.1 + 1) 5 ∘ γqMap k s_q) (joinLastEuc 4 (w, t)) (joinLastEuc 4 (v, 1)) =
      -(-4 * Real.exp (-4 * t) * (‖projU4 k (w + (0 : ℝ) • v)‖ ^ 2 + s_q ^ 2) +
          Real.exp (-4 * (t + 0)) * (2 * inner ℝ (projU4 k w) (projU4 k v) + 0)) +
      (4 * Real.exp (4 * t) * ‖projV4 k (w + (0 : ℝ) • v)‖ ^ 2 +
          Real.exp (4 * (t + 0)) * (2 * inner ℝ (projV4 k w) (projV4 k v))) := heq
  rw [hsimp]; simp only [zero_smul, add_zero]; ring

/-- **Explicit `Γ_q` Collar-Twist Engine (`exists_gammaQ_collar_twist_5d`)**:
Given a Morse chart `φ_q` (index `k + 1`, `chartVec φ_q X = morseGrad2 (k + 1)` on `closedBall 0 r_q`),
a height band `[t₀, t₁] ⊆ (-1/4, 0)`, a spatial radius `R₄ > 0`, and ANY `C^∞` time-dependent
vector field `V : ℝ × Euc4 → Euc4` vanishing for `t ∉ Ioo 0 1` and `R₄ ≤ ‖w‖` whose horizontal
`dF` perturbation is strictly smaller than `2 * e^{-1} * s_q ^ 2`:
modifies `X` compactly inside `φ_q.symm '' (γqMap k s_q '' (joinLastEuc 4 '' (closedBall 0 R₄ × Icc t₀ t₁)))`
so that `0 < X_tw.lieDeriv F` EVERYWHERE (away from critical points) and inside the box
`chartVec (Γ_q_chart) X_tw (joinLastEuc 4 (w, t)) = joinLastEuc 4 ((t₁ - t₀)⁻¹ • V ((t - t₀)/(t₁ - t₀), w), 1)`! -/
theorem exists_gammaQ_collar_twist_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X : SmoothVectorField 5 M}
    {k : Fin 5} {q : M} {r_q s_q R₄ t₀ t₁ : ℝ}
    (hrq : 0 < r_q) (hsq : 0 < s_q) (hR₄ : 0 < R₄)
    (ht₀_gt : -(1 / 4 : ℝ) < t₀) (ht_lt : t₀ < t₁) (ht₁_lt : t₁ < 0)
    (hfit : 2 * R₄ + 2 * s_q < r_q / 2)
    {φ_q : OpenPartialHomeomorph M Euc5}
    (hφq_ma : φ_q ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hcb_q : Metric.closedBall (0 : Euc5) r_q ⊆ φ_q.target)
    (hφq_F : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, F (φ_q.symm y) = F q + morseQuad (k.1 + 1) 5 y)
    (hφq_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, chartVec φ_q X.toFun y = morseGrad2 (k.1 + 1) y)
    (V : ℝ × Euc4 → Euc4) (hV_sm : ContDiff ℝ ∞ V)
    (hV_time : ∀ s w, s ∉ Set.Ioo (0 : ℝ) 1 → V (s, w) = 0)
    (hV_space : ∀ s w, R₄ ≤ ‖w‖ → V (s, w) = 0)
    (hV_small : ∀ s w, ‖w‖ ≤ R₄ → (t₁ - t₀)⁻¹ * (2 * Real.exp 1 * ‖w‖ * ‖V (s, w)‖) < 2 * Real.exp (-1) * s_q ^ 2) :
    ∃ (X_tw : SmoothVectorField 5 M) (K_tw : Set M),
      K_tw = φ_q.symm '' (γqMap k s_q '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) R₄ ×ˢ Set.Icc t₀ t₁))) ∧
      IsCompact K_tw ∧
      K_tw ⊆ φ_q.symm '' Metric.ball (0 : Euc5) (r_q / 2) ∧
      (∀ x ∉ K_tw, X_tw.toFun x = X.toFun x) ∧
      (∀ x : M, 0 < X.lieDeriv F x → 0 < X_tw.lieDeriv F x) ∧
      (∀ x : M, X.lieDeriv F x = 0 → X_tw.lieDeriv F x = 0) ∧
      (∀ γ : ℝ → Euc4, (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (V (s, γ s)) s) →
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖γ s‖ ≤ R₄) →
        X_tw.IsIntegralCurve
          (fun τ => φ_q.symm (γqMap k s_q (joinLastEuc 4 (γ ((τ - t₀) / (t₁ - t₀)), τ))))
          (Set.Ioo t₀ t₁)) := by
  classical
  have hφq_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ_q φ_q.source := contMDiffOn_of_mem_maximalAtlas hφq_ma
  have hφqs_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ_q.symm φ_q.target := contMDiffOn_symm_of_mem_maximalAtlas hφq_ma
  -- Check that `γqMap k s_q '' B_euc ⊆ ball 0 (r_q / 2) ∩ {y | 0 < y k}`!
  let B_euc : Set Euc5 := joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) R₄ ×ˢ Set.Icc t₀ t₁)
  have hBeuc_cpt : IsCompact B_euc :=
    ((isCompact_closedBall (0 : Euc4) R₄).prod isCompact_Icc).image (joinLastEuc 4).continuous
  have hexp_half_le2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have h2 : Real.exp (1 / 2 : ℝ) = (Real.exp (-(1 / 2 : ℝ)))⁻¹ := by rw [Real.exp_neg, inv_inv]
    rw [h2]; exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
  have hγq_in_ball : ∀ z ∈ B_euc, γqMap k s_q z ∈ Metric.ball (0 : Euc5) (r_q / 2) ∧ 0 < γqMap k s_q z k := by
    rintro _ ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩
    have hw_le : ‖w‖ ≤ R₄ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have ht_lo : -(1 / 4 : ℝ) < t := lt_of_lt_of_le ht₀_gt ht.1
    have ht_hi : t < 0 := lt_of_le_of_lt ht.2 ht₁_lt
    have he_neg : Real.exp (-2 * t) ≤ 2 := (Real.exp_le_exp.mpr (by linarith)).trans hexp_half_le2
    have he_pos : Real.exp (2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp_norm : ‖expScale4 k t w‖ ≤ 2 * ‖w‖ := by
      have hsq : ‖expScale4 k t w‖ ^ 2 ≤ (2 * ‖w‖) ^ 2 := by
        have h1 : ‖expScale4 k t w‖ ^ 2 = Real.exp (-4 * t) * ‖projU4 k w‖ ^ 2 + Real.exp (4 * t) * ‖projV4 k w‖ ^ 2 := by
          dsimp only [expScale4]
          have horth : inner ℝ (Real.exp (-2 * t) • projU4 k w) (Real.exp (2 * t) • projV4 k w) = 0 := by
            rw [inner_smul_left, inner_smul_right]
            have huv : inner ℝ (projU4 k w) (projV4 k w) = 0 := by
              rw [PiLp.inner_apply]
              refine Finset.sum_eq_zero fun i _ => ?_
              simp only [projU4_apply, projV4_apply]; split_ifs <;> simp
            rw [huv, mul_zero, mul_zero]
          rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, norm_smul,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
            mul_pow, mul_pow]
          have ha : Real.exp (-2 * t) ^ 2 = Real.exp (-4 * t) := by rw [sq, ← Real.exp_add]; congr 1; ring
          have hb : Real.exp (2 * t) ^ 2 = Real.exp (4 * t) := by rw [sq, ← Real.exp_add]; congr 1; ring
          rw [ha, hb]
        have hwsq : ‖projU4 k w‖ ^ 2 + ‖projV4 k w‖ ^ 2 = ‖w‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [projU4_apply, projV4_apply, Real.norm_eq_abs, sq_abs]; split_ifs <;> ring
        have he1 : Real.exp (-4 * t) ≤ 4 := by
          have : Real.exp (-4 * t) = Real.exp (-2 * t) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
          rw [this]; nlinarith [Real.exp_pos (-2 * t)]
        have he2 : Real.exp (4 * t) ≤ 4 := (Real.exp_le_one_iff.mpr (by linarith)).trans (by norm_num)
        rw [h1]; nlinarith [sq_nonneg ‖projU4 k w‖, sq_nonneg ‖projV4 k w‖]
      nlinarith [norm_nonneg (expScale4 k t w), norm_nonneg w]
    dsimp only [γqMap]; rw [splitLastEuc_joinLastEuc, insertCoord_apply_same]
    refine ⟨?_, mul_pos hsq (Real.exp_pos _)⟩
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖insertCoord k (expScale4 k t w, s_q * Real.exp (-2 * t))‖
        ≤ ‖expScale4 k t w‖ + |s_q * Real.exp (-2 * t)| := norm_insertCoord_le k _ _
      _ ≤ 2 * ‖w‖ + s_q * 2 := by
          rw [abs_of_pos (mul_pos hsq (Real.exp_pos _))]
          linarith [mul_le_mul_of_nonneg_left he_neg hsq.le]
      _ ≤ 2 * R₄ + 2 * s_q := by linarith
      _ < r_q / 2 := hfit
  let K_y : Set Euc5 := γqMap k s_q '' B_euc
  have hKy_cpt : IsCompact K_y := hBeuc_cpt.image (contDiff_γqMap k s_q).continuous
  have hKy_ball : K_y ⊆ Metric.ball (0 : Euc5) (r_q / 2) := by
    rintro _ ⟨z, hz, rfl⟩; exact (hγq_in_ball z hz).1
  have hKy_pos : ∀ y ∈ K_y, 0 < y k := by
    rintro _ ⟨z, hz, rfl⟩; exact (hγq_in_ball z hz).2
  let K_tw : Set M := φ_q.symm '' K_y
  have hKtw_cpt : IsCompact K_tw :=
    hKy_cpt.image_of_continuousOn (φ_q.continuousOn_symm.mono
      (hKy_ball.trans ((Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans hcb_q)))
  have hKtw_sub : K_tw ⊆ φ_q.symm '' Metric.ball (0 : Euc5) (r_q / 2) := Set.image_mono hKy_ball
  -- Build smooth perturbation vector field `Y_euc : Euc5 → Euc5` on `Euc5` supported in `K_y`!
  let V_box : Euc5 → Euc5 := fun z =>
    joinLastEuc 4 ((t₁ - t₀)⁻¹ • V (((splitLastEuc 4 z).2 - t₀) / (t₁ - t₀), (splitLastEuc 4 z).1), 0)
  have hVbox_sm : ContDiff ℝ ∞ V_box := by
    unfold V_box
    have hsp : ContDiff ℝ ∞ (splitLastEuc 4) := (splitLastEuc 4).contDiff
    exact (joinLastEuc 4).contDiff.comp
      (((hV_sm.comp ((((contDiff_snd.comp hsp).sub contDiff_const).div_const (t₁ - t₀)).prodMk
        (contDiff_fst.comp hsp))).const_smul (t₁ - t₀)⁻¹).prodMk contDiff_const)
  have hVbox_out : ∀ z ∉ B_euc, V_box z = 0 := by
    intro z hz
    dsimp only [V_box]
    by_cases hw : ‖(splitLastEuc 4 z).1‖ ≤ R₄
    · by_cases ht : (splitLastEuc 4 z).2 ∈ Set.Icc t₀ t₁
      · exfalso; apply hz
        exact ⟨((splitLastEuc 4 z).1, (splitLastEuc 4 z).2),
          ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hw, ht⟩, joinLastEuc_splitLastEuc 4 z⟩
      · have hnot : ((splitLastEuc 4 z).2 - t₀) / (t₁ - t₀) ∉ Set.Ioo (0 : ℝ) 1 := by
          intro hmem; apply ht
          exact ⟨by linarith [(lt_div_iff₀ (sub_pos.mpr ht_lt)).mp hmem.1],
                 by linarith [(div_lt_iff₀ (sub_pos.mpr ht_lt)).mp hmem.2]⟩
        rw [hV_time _ _ hnot, smul_zero]; exact map_zero _
    · rw [hV_space _ _ (not_le.mp hw).le, smul_zero]; exact map_zero _
  let Y_euc : Euc5 → Euc5 := fun y =>
    if 0 < y k then fderiv ℝ (γqMap k s_q) (γqMapInv k s_q y) (V_box (γqMapInv k s_q y)) else 0
  have hYeuc_out : ∀ y ∉ K_y, Y_euc y = 0 := by
    intro y hy
    dsimp only [Y_euc]
    split_ifs with hyk
    · have hz_not : γqMapInv k s_q y ∉ B_euc := fun hzB => hy ⟨γqMapInv k s_q y, hzB, γqMap_γqMapInv k hsq hyk⟩
      rw [hVbox_out _ hz_not, map_zero]
    · rfl
  have hYeuc_sm : ContDiff ℝ ∞ Y_euc := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hyk : 0 < y k
    · have hopen : IsOpen {u : Euc5 | 0 < u k} := isOpen_lt continuous_const (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous
      have hinv_at : ContDiffAt ℝ ∞ (γqMapInv k s_q) y :=
        (contDiffOn_γqMapInv k hsq).contDiffAt (hopen.mem_nhds hyk)
      have hfd_at : ContDiffAt ℝ ∞ (fun u : Euc5 => fderiv ℝ (γqMap k s_q) (γqMapInv k s_q u)) y :=
        ((contDiff_γqMap k s_q).fderiv_right (by simp)).contDiffAt.comp y hinv_at
      have hv_at : ContDiffAt ℝ ∞ (fun u : Euc5 => V_box (γqMapInv k s_q u)) y :=
        hVbox_sm.contDiffAt.comp y hinv_at
      refine (hfd_at.clm_apply hv_at).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hyk] with u hu; simp [Y_euc, hu]
    · refine contDiffAt_const (c := (0 : Euc5)) |>.congr_of_eventuallyEq ?_
      have hy_notK : y ∉ K_y := fun hyK => hyk (hKy_pos y hyK)
      filter_upwards [hKy_cpt.isClosed.isOpen_compl.mem_nhds hy_notK] with u hu
      exact hYeuc_out u hu
  -- Push `Y_euc` forward to `M` via `φ_q` with a bump `χ` equal to `1` on `φ_q.symm '' closedBall 0 (r_q/2)`!
  obtain ⟨χ, hχ_sm, _, hχ_one, hχ_van, hKχ_cpt, hKχ_sub⟩ :=
    chartBump φ_q hφq_sm (0 : Euc5) (r₁ := r_q / 2) (r₂ := 3 * r_q / 4) (by positivity) (by linarith)
      ((Metric.closedBall_subset_closedBall (by linarith)).trans hcb_q)
  let Y_push : SmoothVectorField 5 M :=
    SmoothVectorField.pushforwardChart φ_q hφq_sm hφqs_sm Y_euc hYeuc_sm
      χ hχ_sm (φ_q.symm '' Metric.closedBall (0 : Euc5) (3 * r_q / 4)) hKχ_cpt.isClosed hKχ_sub hχ_van
  let X_tw : SmoothVectorField 5 M := X.add Y_push
  have hYpush_zero_out : ∀ x ∉ K_tw, Y_push.toFun x = 0 := by
    intro x hx
    by_cases hxK : x ∈ φ_q.symm '' Metric.closedBall (0 : Euc5) (3 * r_q / 4)
    · rcases hxK with ⟨y, hy34, rfl⟩
      have hyt : y ∈ φ_q.target := hcb_q (Metric.closedBall_subset_closedBall (by linarith) hy34)
      have hxs : φ_q.symm y ∈ φ_q.source := φ_q.map_target hyt
      have hy_not : y ∉ K_y := fun hyK => hx ⟨y, hyK, rfl⟩
      have hY0 : Y_euc y = 0 := hYeuc_out y hy_not
      have hcast0 : ∀ {w₁ w₂ : M} (h : w₁ = w₂),
          (h ▸ (0 : TangentSpace (𝓘(ℝ, Euc5)) w₁)) = (0 : TangentSpace (𝓘(ℝ, Euc5)) w₂) := by
        intro w₁ w₂ h; subst h; rfl
      unfold Y_push SmoothVectorField.pushforwardChart
      dsimp only; simp only [hxs, ↓reduceDIte]
      have h0 : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ_q.symm (φ_q (φ_q.symm y)) (Y_euc (φ_q (φ_q.symm y))) = 0 := by
        rw [φ_q.right_inv hyt, hY0]; exact map_zero _
      rw [h0, hcast0 (φ_q.left_inv hxs), smul_zero]
    · exact SmoothVectorField.pushforwardChart_eq_zero_of_not_mem _ _ _ _ _ _ _ _ _ _ _ hxK
  have hXtw_chart : ∀ y ∈ Metric.closedBall (0 : Euc5) (r_q / 2),
      chartVec φ_q X_tw.toFun y = morseGrad2 (k.1 + 1) y + Y_euc y := by
    intro y hy
    have hyt : y ∈ φ_q.target := hcb_q (Metric.closedBall_subset_closedBall (by linarith) hy)
    have hxs : φ_q.symm y ∈ φ_q.source := φ_q.map_target hyt
    change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ_q (φ_q.symm y) (X.toFun (φ_q.symm y) + Y_push.toFun (φ_q.symm y)) = _
    rw [map_add]
    have hX_eq : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ_q (φ_q.symm y) (X.toFun (φ_q.symm y)) = morseGrad2 (k.1 + 1) y :=
      hφq_X y (Metric.closedBall_subset_closedBall (by linarith) hy)
    have hY_eq : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ_q (φ_q.symm y) (Y_push.toFun (φ_q.symm y)) = Y_euc y := by
      have hcast : ∀ {w₁ w₂ : M} (h : w₁ = w₂) (u : TangentSpace (𝓘(ℝ, Euc5)) w₁),
          mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ_q w₂ (h ▸ u) = mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ_q w₁ u := by
        intro w₁ w₂ h; subst h; intro u; rfl
      unfold Y_push SmoothVectorField.pushforwardChart
      dsimp only; simp only [hxs, ↓reduceDIte, map_smul]
      rw [hcast (φ_q.left_inv hxs), φ_q.right_inv hyt, hχ_one (φ_q.symm y) ⟨y, hy, rfl⟩]
      change (1 : ℝ) • ((mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ_q (φ_q.symm y))
        ((mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ_q.symm y) (Y_euc y)) : Euc5) = Y_euc y
      rw [one_smul]
      have h1 : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ_q (φ_q.symm y) :=
        (hφq_sm.contMDiffAt (φ_q.open_source.mem_nhds hxs)).mdifferentiableAt (by simp)
      have h2 : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ_q.symm y :=
        (hφqs_sm.contMDiffAt (φ_q.open_target.mem_nhds hyt)).mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp y h1 h2
      have hid : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (φ_q ∘ φ_q.symm) y = ContinuousLinearMap.id ℝ Euc5 := by
        have heq : (φ_q ∘ φ_q.symm) =ᶠ[𝓝 y] id :=
          Filter.eventually_of_mem (φ_q.open_target.mem_nhds hyt) fun z hz => φ_q.right_inv hz
        rw [heq.mfderiv_eq]; exact mfderiv_id
      exact congrArg (fun L => L (Y_euc y)) (hcomp.symm.trans hid)
    rw [hX_eq, hY_eq]; rfl
  -- Compute `X_tw.lieDeriv F` on `K_tw` and show it is `> 0` EVERYWHERE on `K_tw`!
  have hXtw_pos_Ktw : ∀ x ∈ K_tw, 0 < X_tw.lieDeriv F x := by
    rintro _ ⟨y, ⟨z, hzB, rfl⟩, rfl⟩
    rcases hzB with ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩
    have hw_le : ‖w‖ ≤ R₄ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have ht_lo : -(1 / 4 : ℝ) < t := lt_of_lt_of_le ht₀_gt ht.1
    have ht_hi : t < 0 := lt_of_le_of_lt ht.2 ht₁_lt
    have hy_in := hγq_in_ball (joinLastEuc 4 (w, t)) ⟨(w, t), ⟨hw, ht⟩, rfl⟩
    have hy_ball : γqMap k s_q (joinLastEuc 4 (w, t)) ∈ Metric.ball (0 : Euc5) r_q :=
      Metric.ball_subset_ball (by linarith) hy_in.1
    have hyt : γqMap k s_q (joinLastEuc 4 (w, t)) ∈ φ_q.target := hcb_q (Metric.ball_subset_closedBall hy_ball)
    -- Express `X_tw.lieDeriv F` in `φ_q` coordinates!
    have hlie_chart : X_tw.lieDeriv F (φ_q.symm (γqMap k s_q (joinLastEuc 4 (w, t)))) =
        fderiv ℝ (morseQuad (k.1 + 1) 5) (γqMap k s_q (joinLastEuc 4 (w, t)))
          (chartVec φ_q X_tw.toFun (γqMap k s_q (joinLastEuc 4 (w, t)))) := by
      have hev : (F ∘ φ_q.symm) =ᶠ[𝓝 (γqMap k s_q (joinLastEuc 4 (w, t)))] fun u => F q + morseQuad (k.1 + 1) 5 u :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy_ball) fun u hu => hφq_F u (Metric.ball_subset_closedBall hu)
      have h1 := X_tw.lieDeriv_chart hF hφq_ma hyt
      rw [hev.fderiv_eq, fderiv_const_add] at h1
      exact h1
    rw [hlie_chart, hXtw_chart _ (Metric.ball_subset_closedBall hy_in.1)]
    let v_hor : Euc4 := (t₁ - t₀)⁻¹ • V ((t - t₀) / (t₁ - t₀), w)
    have hvec_eq : morseGrad2 (k.1 + 1) (γqMap k s_q (joinLastEuc 4 (w, t))) + Y_euc (γqMap k s_q (joinLastEuc 4 (w, t))) =
        fderiv ℝ (γqMap k s_q) (joinLastEuc 4 (w, t)) (joinLastEuc 4 (v_hor, 1)) := by
      have hY_val : Y_euc (γqMap k s_q (joinLastEuc 4 (w, t))) =
          fderiv ℝ (γqMap k s_q) (joinLastEuc 4 (w, t)) (joinLastEuc 4 (v_hor, 0)) := by
        dsimp only [Y_euc]; simp only [hy_in.2, ↓reduceIte, γqMapInv_γqMap k hsq]
        dsimp only [V_box, v_hor]; rw [splitLastEuc_joinLastEuc]
      rw [hY_val, ← fderiv_γqMap_vertical k s_q (joinLastEuc 4 (w, t)), ← map_add, ← map_add]
      congr 2; ext <;> simp
    rw [hvec_eq]
    have hcomp_fd : fderiv ℝ (morseQuad (k.1 + 1) 5) (γqMap k s_q (joinLastEuc 4 (w, t)))
        (fderiv ℝ (γqMap k s_q) (joinLastEuc 4 (w, t)) (joinLastEuc 4 (v_hor, 1))) =
        fderiv ℝ (morseQuad (k.1 + 1) 5 ∘ γqMap k s_q) (joinLastEuc 4 (w, t)) (joinLastEuc 4 (v_hor, 1)) := by
      have h1 := ((contDiff_morseQuad_5 (k.1 + 1)).differentiable (by simp) _).hasFDerivAt.comp
        (joinLastEuc 4 (w, t)) ((contDiff_γqMap k s_q).differentiable (by simp) _).hasFDerivAt
      rw [h1.fderiv]; rfl
    rw [hcomp_fd, fderiv_morseQuad_q_γqMap]
    -- Bound the horizontal inner product term by `hV_small`!
    have hhor_bound :
        |(-2 * Real.exp (-4 * t) * inner ℝ (projU4 k w) (projU4 k v_hor) +
          2 * Real.exp (4 * t) * inner ℝ (projV4 k w) (projV4 k v_hor))| ≤
          (t₁ - t₀)⁻¹ * (2 * Real.exp 1 * ‖w‖ * ‖V ((t - t₀) / (t₁ - t₀), w)‖) := by
      have he_neg_le : Real.exp (-4 * t) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
      have he_pos_le : Real.exp (4 * t) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
      have hcs1 : |inner ℝ (projU4 k w) (projU4 k v_hor)| ≤ ‖projU4 k w‖ * ‖projU4 k v_hor‖ :=
        abs_real_inner_le_norm _ _
      have hcs2 : |inner ℝ (projV4 k w) (projV4 k v_hor)| ≤ ‖projV4 k w‖ * ‖projV4 k v_hor‖ :=
        abs_real_inner_le_norm _ _
      have huv_cs : ‖projU4 k w‖ * ‖projU4 k v_hor‖ + ‖projV4 k w‖ * ‖projV4 k v_hor‖ ≤ ‖w‖ * ‖v_hor‖ := by
        have hsq_w : ‖projU4 k w‖ ^ 2 + ‖projV4 k w‖ ^ 2 = ‖w‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [projU4_apply, projV4_apply, Real.norm_eq_abs, sq_abs]; split_ifs <;> ring
        have hsq_v : ‖projU4 k v_hor‖ ^ 2 + ‖projV4 k v_hor‖ ^ 2 = ‖v_hor‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [projU4_apply, projV4_apply, Real.norm_eq_abs, sq_abs]; split_ifs <;> ring
        have hcs_sq : (‖projU4 k w‖ * ‖projU4 k v_hor‖ + ‖projV4 k w‖ * ‖projV4 k v_hor‖) ^ 2 ≤ (‖w‖ * ‖v_hor‖) ^ 2 := by
          have : (‖w‖ * ‖v_hor‖) ^ 2 - (‖projU4 k w‖ * ‖projU4 k v_hor‖ + ‖projV4 k w‖ * ‖projV4 k v_hor‖) ^ 2 =
              (‖projU4 k w‖ * ‖projV4 k v_hor‖ - ‖projV4 k w‖ * ‖projU4 k v_hor‖) ^ 2 := by
            rw [mul_pow, ← hsq_w, ← hsq_v]; ring
          nlinarith [sq_nonneg (‖projU4 k w‖ * ‖projV4 k v_hor‖ - ‖projV4 k w‖ * ‖projU4 k v_hor‖)]
        nlinarith [mul_nonneg (norm_nonneg w) (norm_nonneg v_hor),
          mul_nonneg (norm_nonneg (projU4 k w)) (norm_nonneg (projU4 k v_hor)),
          mul_nonneg (norm_nonneg (projV4 k w)) (norm_nonneg (projV4 k v_hor))]
      have hv_norm : ‖v_hor‖ = (t₁ - t₀)⁻¹ * ‖V ((t - t₀) / (t₁ - t₀), w)‖ := by
        dsimp only [v_hor]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sub_pos.mpr ht_lt))]
      calc |(-2 * Real.exp (-4 * t) * inner ℝ (projU4 k w) (projU4 k v_hor) +
              2 * Real.exp (4 * t) * inner ℝ (projV4 k w) (projV4 k v_hor))|
          ≤ |-2 * Real.exp (-4 * t) * inner ℝ (projU4 k w) (projU4 k v_hor)| +
            |2 * Real.exp (4 * t) * inner ℝ (projV4 k w) (projV4 k v_hor)| := abs_add_le _ _
        _ = 2 * Real.exp (-4 * t) * |inner ℝ (projU4 k w) (projU4 k v_hor)| +
            2 * Real.exp (4 * t) * |inner ℝ (projV4 k w) (projV4 k v_hor)| := by
              simp [abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ 2 * Real.exp 1 * (‖projU4 k w‖ * ‖projU4 k v_hor‖) +
            2 * Real.exp 1 * (‖projV4 k w‖ * ‖projV4 k v_hor‖) := by
              have h1 := mul_le_mul (mul_le_mul_of_nonneg_left he_neg_le zero_le_two) hcs1 (abs_nonneg _) (by positivity)
              have h2 := mul_le_mul (mul_le_mul_of_nonneg_left he_pos_le zero_le_two) hcs2 (abs_nonneg _) (by positivity)
              linarith
        _ = 2 * Real.exp 1 * (‖projU4 k w‖ * ‖projU4 k v_hor‖ + ‖projV4 k w‖ * ‖projV4 k v_hor‖) := by ring
        _ ≤ 2 * Real.exp 1 * (‖w‖ * ‖v_hor‖) := mul_le_mul_of_nonneg_left huv_cs (by positivity)
        _ = (t₁ - t₀)⁻¹ * (2 * Real.exp 1 * ‖w‖ * ‖V ((t - t₀) / (t₁ - t₀), w)‖) := by rw [hv_norm]; ring
    have hmain_ge : 4 * Real.exp (-1) * s_q ^ 2 ≤
        4 * (Real.exp (-4 * t) * (‖projU4 k w‖ ^ 2 + s_q ^ 2) + Real.exp (4 * t) * ‖projV4 k w‖ ^ 2) := by
      have he_ge : Real.exp (-1) ≤ Real.exp (-4 * t) := Real.exp_le_exp.mpr (by linarith)
      have h1 : Real.exp (-1) * s_q ^ 2 ≤ Real.exp (-4 * t) * (‖projU4 k w‖ ^ 2 + s_q ^ 2) := by
        calc Real.exp (-1) * s_q ^ 2 ≤ Real.exp (-4 * t) * s_q ^ 2 := mul_le_mul_of_nonneg_right he_ge (sq_nonneg _)
          _ ≤ Real.exp (-4 * t) * (‖projU4 k w‖ ^ 2 + s_q ^ 2) := by
              nlinarith [Real.exp_pos (-4 * t), sq_nonneg ‖projU4 k w‖]
      nlinarith [Real.exp_pos (4 * t), sq_nonneg ‖projV4 k w‖]
    have hsmall := hV_small ((t - t₀) / (t₁ - t₀)) w hw_le
    have hpos_e : 0 < Real.exp (-1 : ℝ) * s_q ^ 2 := mul_pos (Real.exp_pos _) (sq_pos_of_pos hsq)
    linarith [(abs_le.mp hhor_bound).1]
  refine ⟨X_tw, K_tw, rfl, hKtw_cpt, hKtw_sub, ?_, ?_, ?_, ?_⟩
  · intro x hx
    change X.toFun x + Y_push.toFun x = X.toFun x
    rw [hYpush_zero_out x hx, add_zero]
  · intro x hpos
    by_cases hxK : x ∈ K_tw
    · exact hXtw_pos_Ktw x hxK
    · have hEq : X_tw.toFun x = X.toFun x := by
        change X.toFun x + Y_push.toFun x = X.toFun x; rw [hYpush_zero_out x hxK, add_zero]
      change mfderivReal 5 F x (X_tw.toFun x) > 0; rw [hEq]; exact hpos
  · intro x h0
    by_cases hxK : x ∈ K_tw
    · -- `K_tw ⊆ φ_q.symm '' {0 < y k}` contains NO critical point of `F`, so `X.lieDeriv F x = 0` is impossible?
      -- Wait: if `X.lieDeriv F x = 0` at `x ∈ K_tw`, wait — `x` is inside `φ_q` with `0 < y k`, where
      -- `X.lieDeriv F x = 4 * ‖y‖^2 > 0`! So `x ∉ K_tw` automatically!
      exfalso
      rcases hxK with ⟨y, hyK, rfl⟩
      have hy_ball : y ∈ Metric.ball (0 : Euc5) r_q := Metric.ball_subset_ball (by linarith) (hKy_ball hyK)
      have hyt : y ∈ φ_q.target := hcb_q (Metric.ball_subset_closedBall hy_ball)
      have hev : (F ∘ φ_q.symm) =ᶠ[𝓝 y] fun u => F q + morseQuad (k.1 + 1) 5 u :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy_ball) fun u hu => hφq_F u (Metric.ball_subset_closedBall hu)
      have hlie := X.lieDeriv_chart hF hφq_ma hyt
      rw [hev.fderiv_eq, fderiv_const_add, hφq_X y (Metric.ball_subset_closedBall hy_ball),
        fderiv_morseQuad_morseGrad2] at hlie
      have hyne : y ≠ 0 := fun h0y => (hKy_pos y hyK).ne' (by rw [h0y]; rfl)
      have hpos : 0 < 4 * ‖y‖ ^ 2 := by positivity
      linarith
    · have hEq : X_tw.toFun x = X.toFun x := by
        change X.toFun x + Y_push.toFun x = X.toFun x; rw [hYpush_zero_out x hxK, add_zero]
      change mfderivReal 5 F x (X_tw.toFun x) = 0; rw [hEq]; exact h0
  · -- Exact integral curve lift for any `V`-solution `γ` staying in `closedBall 0 R₄`!
    intro γ hγ hγ_bd
    let u : ℝ → ℝ := fun τ => (τ - t₀) / (t₁ - t₀)
    let z : ℝ → Euc5 := fun τ => joinLastEuc 4 (γ (u τ), τ)
    let y : ℝ → Euc5 := fun τ => γqMap k s_q (z τ)
    let c : ℝ → M := fun τ => φ_q.symm (y τ)
    have ht_pos : 0 < t₁ - t₀ := sub_pos.mpr ht_lt
    have hu_Icc : ∀ τ ∈ Set.Ioo t₀ t₁, u τ ∈ Set.Icc (0 : ℝ) 1 := fun τ hτ =>
      ⟨div_nonneg (by linarith [hτ.1]) ht_pos.le, (div_le_one ht_pos).mpr (by linarith [hτ.2])⟩
    have hz_B : ∀ τ ∈ Set.Ioo t₀ t₁, z τ ∈ B_euc := fun τ hτ =>
      ⟨(γ (u τ), τ),
        ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hγ_bd (u τ) (hu_Icc τ hτ),
          ⟨hτ.1.le, hτ.2.le⟩⟩, rfl⟩
    have hy_in : ∀ τ ∈ Set.Ioo t₀ t₁, y τ ∈ Metric.ball (0 : Euc5) (r_q / 2) ∧ 0 < y τ k :=
      fun τ hτ => hγq_in_ball (z τ) (hz_B τ hτ)
    have hy_tgt : ∀ τ ∈ Set.Ioo t₀ t₁, y τ ∈ φ_q.target := fun τ hτ =>
      hcb_q (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall (hy_in τ hτ).1))
    have hc_src : ∀ τ ∈ Set.Ioo t₀ t₁, c τ ∈ φ_q.source := fun τ hτ => φ_q.map_target (hy_tgt τ hτ)
    have hy_deriv : ∀ τ ∈ Set.Ioo t₀ t₁, HasDerivAt y (chartVec φ_q X_tw.toFun (y τ)) τ := by
      intro τ hτ
      have hu_d : HasDerivAt u (t₁ - t₀)⁻¹ τ := by
        have h1 : HasDerivAt (fun s => (s - t₀) * (t₁ - t₀)⁻¹) (1 * (t₁ - t₀)⁻¹) τ :=
          ((hasDerivAt_id' τ).sub_const t₀).mul_const (t₁ - t₀)⁻¹
        simpa [u, div_eq_mul_inv] using h1
      have hγu_d : HasDerivAt (fun s => γ (u s)) ((t₁ - t₀)⁻¹ • V (u τ, γ (u τ))) τ :=
        (hγ (u τ) (hu_Icc τ hτ)).scomp τ hu_d
      have hz_d : HasDerivAt z (joinLastEuc 4 ((t₁ - t₀)⁻¹ • V (u τ, γ (u τ)), 1)) τ :=
        (joinLastEuc 4).hasFDerivAt.comp_hasDerivAt τ (hγu_d.prodMk (hasDerivAt_id' τ))
      have hy_d := ((contDiff_γqMap k s_q).differentiable (by simp) (z τ)).hasFDerivAt.comp_hasDerivAt τ hz_d
      have hvec : fderiv ℝ (γqMap k s_q) (z τ) (joinLastEuc 4 ((t₁ - t₀)⁻¹ • V (u τ, γ (u τ)), 1)) =
          chartVec φ_q X_tw.toFun (y τ) := by
        rw [hXtw_chart (y τ) (Metric.ball_subset_closedBall (hy_in τ hτ).1)]
        have hY_val : Y_euc (y τ) =
            fderiv ℝ (γqMap k s_q) (z τ) (joinLastEuc 4 ((t₁ - t₀)⁻¹ • V (u τ, γ (u τ)), 0)) := by
          dsimp only [Y_euc]; simp only [(hy_in τ hτ).2, ↓reduceIte]
          dsimp only [y]; rw [γqMapInv_γqMap k hsq]
          dsimp only [V_box, z, u]; rw [splitLastEuc_joinLastEuc]
        rw [hY_val, ← fderiv_γqMap_vertical k s_q (z τ), ← map_add, ← map_add]
        congr 2; ext <;> simp
      rwa [hvec] at hy_d
    have hc_cont : ContinuousOn c (Set.Ioo t₀ t₁) := by
      intro τ hτ
      have hy_ca : ContinuousAt y τ := (hy_deriv τ hτ).continuousAt
      exact (φ_q.continuousOn_symm.continuousAt (φ_q.open_target.mem_nhds (hy_tgt τ hτ))).comp hy_ca
        |>.continuousWithinAt
    refine ⟨hc_cont, fun τ hτ e he hce => ?_⟩
    have hd_φq : HasDerivAt (fun s => φ_q (c s)) (chartVec φ_q X_tw.toFun (φ_q (c τ))) τ := by
      have hev : (fun s => φ_q (c s)) =ᶠ[𝓝 τ] y := by
        filter_upwards [isOpen_Ioo.mem_nhds hτ] with s hs
        exact φ_q.right_inv (hy_tgt s hs)
      have hval : φ_q (c τ) = y τ := φ_q.right_inv (hy_tgt τ hτ)
      rw [hval]
      exact (hy_deriv τ hτ).congr_of_eventuallyEq hev
    exact SmoothVectorField.hasDerivAt_chart_of_chart X_tw hφq_ma he
      (hc_cont.continuousAt (isOpen_Ioo.mem_nhds hτ)) (hc_src τ hτ) hce hd_φq

/-- Spatial cutoff helper: given ANY `C^∞` time-dependent vector field `V : ℝ × Euc4 → Euc4`
vanishing for `t ∉ Ioo 0 1` and at `w = 0`, produces a `C^∞` cutoff `V_cut` supported on an
arbitrarily small `closedBall 0 R_tiny` (`R_tiny < R_max`) that equals `V` on
`closedBall 0 (R_tiny / 2)` and satisfies ANY prescribed `hV_small` threshold `ε > 0`! -/
lemma exists_spatial_cutoff_small_vf_euc4
    {V : ℝ × Euc4 → Euc4} (hV_sm : ContDiff ℝ ∞ V)
    (hV_time : ∀ s w, s ∉ Set.Ioo (0 : ℝ) 1 → V (s, w) = 0)
    {R_max ε : ℝ} (hRmax : 0 < R_max) (hε : 0 < ε) :
    ∃ (V_cut : ℝ × Euc4 → Euc4) (R_tiny : ℝ),
      0 < R_tiny ∧ R_tiny < R_max ∧
      ContDiff ℝ ∞ V_cut ∧
      (∀ s w, s ∉ Set.Ioo (0 : ℝ) 1 → V_cut (s, w) = 0) ∧
      (∀ s w, R_tiny ≤ ‖w‖ → V_cut (s, w) = 0) ∧
      (∀ s w, ‖w‖ ≤ R_tiny / 2 → V_cut (s, w) = V (s, w)) ∧
      (∀ s w, ‖w‖ ≤ R_tiny → ‖w‖ * ‖V_cut (s, w)‖ < ε) ∧
      (∀ s w, ∃ c ∈ Set.Icc (0 : ℝ) 1, V_cut (s, w) = c • V (s, w)) := by
  classical
  have hK_cpt : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Euc4) R_max) :=
    isCompact_Icc.prod (isCompact_closedBall (0 : Euc4) R_max)
  obtain ⟨p_max, _, hp_max⟩ := hK_cpt.exists_isMaxOn
    ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, Metric.mem_closedBall_self hRmax.le⟩
    (continuous_norm.comp hV_sm.continuous).continuousOn
  let M_V : ℝ := max 1 ‖V p_max‖
  have hMV_pos : 0 < M_V := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let R_tiny : ℝ := min (R_max / 2) (ε / (2 * M_V))
  have hRtiny_pos : 0 < R_tiny := lt_min (by positivity) (by positivity)
  have hRtiny_lt : R_tiny < R_max := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hsq_lt : (R_tiny / 2) ^ 2 < R_tiny ^ 2 :=
    pow_lt_pow_left₀ (half_lt_self hRtiny_pos) (by positivity) (by norm_num)
  let χ : Euc4 → ℝ := fun w => cancelBoxCut ((R_tiny / 2) ^ 2) (R_tiny ^ 2) (‖w‖ ^ 2)
  have hχ_sm : ContDiff ℝ ∞ χ := (contDiff_cancelBoxCut _ _).comp (contDiff_id.norm_sq ℝ)
  let V_cut : ℝ × Euc4 → Euc4 := fun p => χ p.2 • V p
  refine ⟨V_cut, R_tiny, hRtiny_pos, hRtiny_lt, (hχ_sm.comp contDiff_snd).smul hV_sm, ?_, ?_, ?_, ?_, ?_⟩
  · intro s w hs; simp [V_cut, hV_time s w hs]
  · intro s w hw
    have hχ0 : χ w = 0 := cancelBoxCut_zero_of_ge hsq_lt (pow_le_pow_left₀ hRtiny_pos.le hw 2)
    simp [V_cut, hχ0]
  · intro s w hw
    have hχ1 : χ w = 1 := cancelBoxCut_one_of_le hsq_lt (pow_le_pow_left₀ (norm_nonneg w) hw 2)
    simp [V_cut, hχ1]
  · intro s w hw
    by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1
    · have hχ_le : |χ w| ≤ 1 := by
        have hI := cancelBoxCut_Icc ((R_tiny / 2) ^ 2) (R_tiny ^ 2) (‖w‖ ^ 2)
        rw [abs_of_nonneg hI.1]; exact hI.2
      have hw_rmax : w ∈ Metric.closedBall (0 : Euc4) R_max := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hV_le : ‖V (s, w)‖ ≤ M_V := by
        have hmem : (s, w) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Euc4) R_max :=
          Set.mk_mem_prod ⟨hs.1.le, hs.2.le⟩ hw_rmax
        have hle : ‖V (s, w)‖ ≤ ‖V p_max‖ := hp_max hmem
        exact hle.trans (le_max_right 1 ‖V p_max‖)
      have hVc_le : ‖V_cut (s, w)‖ ≤ M_V := by
        dsimp only [V_cut]
        rw [norm_smul, Real.norm_eq_abs]
        calc |χ w| * ‖V (s, w)‖ ≤ 1 * M_V := mul_le_mul hχ_le hV_le (norm_nonneg _) zero_le_one
          _ = M_V := one_mul _
      calc ‖w‖ * ‖V_cut (s, w)‖ ≤ R_tiny * M_V := mul_le_mul hw hVc_le (norm_nonneg _) hRtiny_pos.le
        _ ≤ (ε / (2 * M_V)) * M_V := mul_le_mul_of_nonneg_right (min_le_right _ _) hMV_pos.le
        _ = ε / 2 := by field_simp [hMV_pos.ne']
        _ < ε := half_lt_self hε
    · have hV0 : V (s, w) = 0 := hV_time s w hs
      have hVc0 : V_cut (s, w) = 0 := by dsimp only [V_cut]; rw [hV0, smul_zero]
      rw [hVc0, norm_zero, mul_zero]; exact hε
  · intro s w
    exact ⟨χ w, cancelBoxCut_Icc _ _ _, rfl⟩

/-- **Band 4 (`exists_gammaQ_time_equalize_5d`)**:
Pure positive scalar rescaling `X_eq = α • X` (`0 < α ≤ 1`, `α = 1` outside a compact subset of
`φ_q.symm '' (γqMap k s_q '' (closedBall 0 (2 r_eq) × Icc t₀ t₁))`) that preserves ALL unparameterized
orbits and the sign of `X.lieDeriv F` EVERYWHERE while adding exact extra transit time
`Δ(w) = T_big - τ(w)` on `ball 0 r_eq`! -/
theorem exists_gammaQ_time_equalize_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} {X : SmoothVectorField 5 M}
    {k : Fin 5} {r_q s_q r_eq t₀ t₁ : ℝ}
    (hrq : 0 < r_q) (hsq : 0 < s_q) (hreq : 0 < r_eq)
    (ht₀_gt : -(1 / 4 : ℝ) < t₀) (ht_lt : t₀ < t₁) (ht₁_lt : t₁ < 0)
    (hfit : 4 * r_eq + 2 * s_q < r_q / 2)
    {φ_q : OpenPartialHomeomorph M Euc5}
    (hφq_ma : φ_q ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hcb_q : Metric.closedBall (0 : Euc5) r_q ⊆ φ_q.target)
    (hφq_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, chartVec φ_q X.toFun y = morseGrad2 (k.1 + 1) y)
    (Δ : Euc4 → ℝ) (hΔ_sm : ContDiffOn ℝ ∞ Δ (Metric.ball (0 : Euc4) (3 * r_eq)))
    (hΔ_nn : ∀ w ∈ Metric.ball (0 : Euc4) (3 * r_eq), 0 ≤ Δ w) :
    ∃ (X_eq : SmoothVectorField 5 M) (K_eq : Set M),
      K_eq = φ_q.symm '' (γqMap k s_q '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) (2 * r_eq) ×ˢ Set.Icc t₀ t₁))) ∧
      IsCompact K_eq ∧
      K_eq ⊆ φ_q.symm '' Metric.ball (0 : Euc5) (r_q / 2) ∧
      (∀ x ∉ K_eq, X_eq.toFun x = X.toFun x) ∧
      (∀ x : M, ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ X_eq.toFun x = α • X.toFun x) ∧
      (∀ x : M, 0 < X.lieDeriv F x → 0 < X_eq.lieDeriv F x) ∧
      (∀ x : M, X.lieDeriv F x = 0 → X_eq.lieDeriv F x = 0) ∧
      (∀ w ∈ Metric.closedBall (0 : Euc4) r_eq,
        ∃ σ : ℝ → ℝ,
          ContinuousOn σ (Set.Icc 0 ((t₁ - t₀) + Δ w)) ∧
          σ 0 = t₀ ∧
          σ ((t₁ - t₀) + Δ w) = t₁ ∧
          (∀ s ∈ Set.Ioo 0 ((t₁ - t₀) + Δ w), σ s ∈ Set.Ioo t₀ t₁) ∧
          X_eq.IsIntegralCurve
            (fun s => φ_q.symm (γqMap k s_q (joinLastEuc 4 (w, σ s))))
            (Set.Ioo 0 ((t₁ - t₀) + Δ w))) := by
  classical
  have hφq_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ_q φ_q.source := contMDiffOn_of_mem_maximalAtlas hφq_ma
  let R₄ : ℝ := 2 * r_eq
  have hR₄ : 0 < R₄ := by positivity
  let B_euc : Set Euc5 := joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) R₄ ×ˢ Set.Icc t₀ t₁)
  have hBeuc_cpt : IsCompact B_euc :=
    ((isCompact_closedBall (0 : Euc4) R₄).prod isCompact_Icc).image (joinLastEuc 4).continuous
  have hexp_half_le2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have h2 : Real.exp (1 / 2 : ℝ) = (Real.exp (-(1 / 2 : ℝ)))⁻¹ := by rw [Real.exp_neg, inv_inv]
    rw [h2]; exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
  have hγq_in_ball : ∀ z ∈ B_euc, γqMap k s_q z ∈ Metric.ball (0 : Euc5) (r_q / 2) ∧ 0 < γqMap k s_q z k := by
    rintro _ ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩
    have hw_le : ‖w‖ ≤ R₄ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have ht_lo : -(1 / 4 : ℝ) < t := lt_of_lt_of_le ht₀_gt ht.1
    have ht_hi : t < 0 := lt_of_le_of_lt ht.2 ht₁_lt
    have he_neg : Real.exp (-2 * t) ≤ 2 := (Real.exp_le_exp.mpr (by linarith)).trans hexp_half_le2
    have hexp_norm : ‖expScale4 k t w‖ ≤ 2 * ‖w‖ := by
      have hsq' : ‖expScale4 k t w‖ ^ 2 ≤ (2 * ‖w‖) ^ 2 := by
        have h1 : ‖expScale4 k t w‖ ^ 2 = Real.exp (-4 * t) * ‖projU4 k w‖ ^ 2 + Real.exp (4 * t) * ‖projV4 k w‖ ^ 2 := by
          dsimp only [expScale4]
          have horth : inner ℝ (Real.exp (-2 * t) • projU4 k w) (Real.exp (2 * t) • projV4 k w) = 0 := by
            rw [inner_smul_left, inner_smul_right]
            have huv : inner ℝ (projU4 k w) (projV4 k w) = 0 := by
              rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun i _ => ?_
              simp only [projU4_apply, projV4_apply]; split_ifs <;> simp
            rw [huv, mul_zero, mul_zero]
          rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, norm_smul,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
            mul_pow, mul_pow]
          have ha : Real.exp (-2 * t) ^ 2 = Real.exp (-4 * t) := by rw [sq, ← Real.exp_add]; congr 1; ring
          have hb : Real.exp (2 * t) ^ 2 = Real.exp (4 * t) := by rw [sq, ← Real.exp_add]; congr 1; ring
          rw [ha, hb]
        have hwsq : ‖projU4 k w‖ ^ 2 + ‖projV4 k w‖ ^ 2 = ‖w‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [projU4_apply, projV4_apply, Real.norm_eq_abs, sq_abs]; split_ifs <;> ring
        have he1 : Real.exp (-4 * t) ≤ 4 := by
          have : Real.exp (-4 * t) = Real.exp (-2 * t) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
          rw [this]; nlinarith [Real.exp_pos (-2 * t)]
        have he2 : Real.exp (4 * t) ≤ 4 := (Real.exp_le_one_iff.mpr (by linarith)).trans (by norm_num)
        rw [h1]; nlinarith [sq_nonneg ‖projU4 k w‖, sq_nonneg ‖projV4 k w‖]
      nlinarith [norm_nonneg (expScale4 k t w), norm_nonneg w]
    dsimp only [γqMap]; rw [splitLastEuc_joinLastEuc, insertCoord_apply_same]
    refine ⟨?_, mul_pos hsq (Real.exp_pos _)⟩
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖insertCoord k (expScale4 k t w, s_q * Real.exp (-2 * t))‖
        ≤ ‖expScale4 k t w‖ + |s_q * Real.exp (-2 * t)| := norm_insertCoord_le k _ _
      _ ≤ 2 * ‖w‖ + s_q * 2 := by
          rw [abs_of_pos (mul_pos hsq (Real.exp_pos _))]
          linarith [mul_le_mul_of_nonneg_left he_neg hsq.le]
      _ ≤ 2 * R₄ + 2 * s_q := by linarith
      _ < r_q / 2 := by dsimp [R₄]; linarith
  let K_y : Set Euc5 := γqMap k s_q '' B_euc
  have hKy_cpt : IsCompact K_y := hBeuc_cpt.image (contDiff_γqMap k s_q).continuous
  have hKy_ball : K_y ⊆ Metric.ball (0 : Euc5) (r_q / 2) := by
    rintro _ ⟨z, hz, rfl⟩; exact (hγq_in_ball z hz).1
  have hKy_pos : ∀ y ∈ K_y, 0 < y k := by
    rintro _ ⟨z, hz, rfl⟩; exact (hγq_in_ball z hz).2
  let K_eq : Set M := φ_q.symm '' K_y
  have hKeq_cpt : IsCompact K_eq :=
    hKy_cpt.image_of_continuousOn (φ_q.continuousOn_symm.mono
      (hKy_ball.trans ((Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans hcb_q)))
  have hKeq_sub : K_eq ⊆ φ_q.symm '' Metric.ball (0 : Euc5) (r_q / 2) := Set.image_mono hKy_ball
  -- Unit-integral bump `(φ_b, A_b)` on `(t₀, t₁)`!
  obtain ⟨φ_b, A_b, hφb_sm, hφb_nn, hφb_van, hAb_deriv, hAb_0, hAb_1, hAb_Icc⟩ :=
    exists_unit_integral_bump ((t₀ + t₁) / 2) (by linarith : 0 < (t₁ - t₀) / 2)
  have hlo_eq : (t₀ + t₁) / 2 - (t₁ - t₀) / 2 = t₀ := by ring
  have hhi_eq : (t₀ + t₁) / 2 + (t₁ - t₀) / 2 = t₁ := by ring
  rw [hlo_eq] at hφb_van hAb_0
  rw [hhi_eq] at hφb_van hAb_1
  -- Smooth spatial bump `χ_w` equal to `1` on `closedBall 0 r_eq`, `0` outside `ball 0 (2 r_eq)`!
  have hr_sq_lt : r_eq ^ 2 < (2 * r_eq) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) hreq.le (by norm_num)
  let χ_w : Euc4 → ℝ := fun w => cancelBoxCut (r_eq ^ 2) ((2 * r_eq) ^ 2) (‖w‖ ^ 2)
  have hχw_sm : ContDiff ℝ ∞ χ_w := (contDiff_cancelBoxCut _ _).comp (contDiff_id.norm_sq ℝ)
  -- Smooth globalized product `g_box (w, t) := χ_w w * Δ w * φ_b t` (`≥ 0`, `= 0` outside `B_euc`)!
  let g_euc : Euc5 → ℝ := fun z =>
    let p := splitLastEuc 4 z
    if ‖p.1‖ < 3 * r_eq then χ_w p.1 * Δ p.1 * φ_b p.2 else 0
  have hg_out : ∀ z ∉ B_euc, g_euc z = 0 := by
    intro z hz
    dsimp only [g_euc]
    split_ifs with hlt
    · by_cases hw : ‖(splitLastEuc 4 z).1‖ ≤ R₄
      · by_cases ht : (splitLastEuc 4 z).2 ∈ Set.Icc t₀ t₁
        · exfalso; apply hz
          exact ⟨((splitLastEuc 4 z).1, (splitLastEuc 4 z).2),
            ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hw, ht⟩, joinLastEuc_splitLastEuc 4 z⟩
        · have hnot : (splitLastEuc 4 z).2 ∉ Set.Ioo t₀ t₁ := fun h => ht ⟨h.1.le, h.2.le⟩
          rw [hφb_van _ hnot, mul_zero]
      · have hge : (2 * r_eq) ^ 2 ≤ ‖(splitLastEuc 4 z).1‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) (not_le.mp hw).le 2
        rw [show χ_w (splitLastEuc 4 z).1 = 0 from cancelBoxCut_zero_of_ge hr_sq_lt hge, zero_mul, zero_mul]
    · rfl
  have hg_nn : ∀ z : Euc5, 0 ≤ g_euc z := by
    intro z; dsimp only [g_euc]
    split_ifs with hlt
    · have hw3 : (splitLastEuc 4 z).1 ∈ Metric.ball (0 : Euc4) (3 * r_eq) := by
        simpa [Metric.mem_ball, dist_zero_right] using hlt
      exact mul_nonneg (mul_nonneg (cancelBoxCut_Icc _ _ _).1 (hΔ_nn _ hw3)) (hφb_nn _)
    · exact le_rfl
  have hg_sm : ContDiff ℝ ∞ g_euc := by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases hlt : ‖(splitLastEuc 4 z).1‖ < 3 * r_eq
    · have hopen : IsOpen {u : Euc5 | ‖(splitLastEuc 4 u).1‖ < 3 * r_eq} :=
        isOpen_lt (continuous_norm.comp (continuous_fst.comp (splitLastEuc 4).continuous)) continuous_const
      have hfst_cd : ContDiffAt ℝ ∞ (fun u : Euc5 => (splitLastEuc 4 u).1) z :=
        (contDiff_fst.comp (splitLastEuc 4).contDiff).contDiffAt
      have hsnd_cd : ContDiffAt ℝ ∞ (fun u : Euc5 => (splitLastEuc 4 u).2) z :=
        (contDiff_snd.comp (splitLastEuc 4).contDiff).contDiffAt
      have hΔ_at : ContDiffAt ℝ ∞ (fun u : Euc5 => Δ (splitLastEuc 4 u).1) z :=
        (hΔ_sm.contDiffAt (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hlt))).comp z hfst_cd
      refine (((hχw_sm.contDiffAt.comp z hfst_cd).mul hΔ_at).mul (hφb_sm.contDiffAt.comp z hsnd_cd)).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hlt] with u hu; simp [g_euc, hu]
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      have hopen : IsOpen {u : Euc5 | 2 * r_eq < ‖(splitLastEuc 4 u).1‖} :=
        isOpen_lt continuous_const (continuous_norm.comp (continuous_fst.comp (splitLastEuc 4).continuous))
      have hz2 : 2 * r_eq < ‖(splitLastEuc 4 z).1‖ := by linarith [not_lt.mp hlt]
      filter_upwards [hopen.mem_nhds hz2] with u hu
      have huB : u ∉ B_euc := by
        rintro ⟨⟨w, t⟩, ⟨hw, _⟩, heq⟩
        have h1 : (splitLastEuc 4 u).1 = w := by rw [← heq, splitLastEuc_joinLastEuc]
        have hw' : ‖w‖ ≤ 2 * r_eq := by simpa [Metric.mem_closedBall, dist_zero_right, R₄] using hw
        rw [h1] at hu; linarith
      exact hg_out u huB
  -- Pull `g_euc` to `Euc5` (`φ_q` coords) and then to `M` as `α(x) = (1 + g_M(x))⁻¹ ∈ (0, 1]`!
  let g_y : Euc5 → ℝ := fun y => if 0 < y k then g_euc (γqMapInv k s_q y) else 0
  have hgy_out : ∀ y ∉ K_y, g_y y = 0 := fun y hy => by
    dsimp only [g_y]; split_ifs with hyk
    · exact hg_out _ (fun hzB => hy ⟨γqMapInv k s_q y, hzB, γqMap_γqMapInv k hsq hyk⟩)
    · rfl
  have hgy_nn : ∀ y, 0 ≤ g_y y := fun y => by
    dsimp only [g_y]; split_ifs; exact hg_nn _; exact le_rfl
  have hgy_sm : ContDiff ℝ ∞ g_y := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hyk : 0 < y k
    · have hopen : IsOpen {u : Euc5 | 0 < u k} := isOpen_lt continuous_const (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous
      have hinv := (contDiffOn_γqMapInv k hsq).contDiffAt (hopen.mem_nhds hyk)
      refine (hg_sm.contDiffAt.comp y hinv).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hyk] with u hu; simp [g_y, hu]
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      have hy_nK : y ∉ K_y := fun hyK => hyk (hKy_pos y hyK)
      filter_upwards [hKy_cpt.isClosed.isOpen_compl.mem_nhds hy_nK] with u hu
      exact hgy_out u hu
  let α : M → ℝ := fun x => if x ∈ φ_q.source then (1 + g_y (φ_q x))⁻¹ else 1
  have hα_out : ∀ x ∉ K_eq, α x = 1 := by
    intro x hx; dsimp only [α]; split_ifs with hxs
    · have hynK : φ_q x ∉ K_y := fun hyK => hx ⟨φ_q x, hyK, φ_q.left_inv hxs⟩
      rw [hgy_out _ hynK, add_zero, inv_one]
    · rfl
  have hα_pos : ∀ x, 0 < α x ∧ α x ≤ 1 := fun x => by
    dsimp only [α]; split_ifs with hxs
    · have h1 : 1 ≤ 1 + g_y (φ_q x) := by linarith [hgy_nn (φ_q x)]
      exact ⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ h1⟩
    · exact ⟨zero_lt_one, le_rfl⟩
  have hα_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ α := by
    intro x
    by_cases hxK : x ∈ K_eq
    · rcases hxK with ⟨y, hyK, rfl⟩
      have hyt : y ∈ φ_q.target := hcb_q (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall (hKy_ball hyK)))
      have hxs : φ_q.symm y ∈ φ_q.source := φ_q.map_target hyt
      have h1 : ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (fun u : M => (1 + g_y (φ_q u))⁻¹) (φ_q.symm y) := by
        have hcomp : ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (fun u : M => 1 + g_y (φ_q u)) (φ_q.symm y) :=
          contMDiffAt_const.add ((hgy_sm.contMDiff.contMDiffAt).comp (φ_q.symm y)
            (hφq_sm.contMDiffAt (φ_q.open_source.mem_nhds hxs)))
        have hinv_cd : ContDiffAt ℝ ∞ Inv.inv (1 + g_y (φ_q (φ_q.symm y))) :=
          contDiffAt_inv ℝ (show 1 + g_y (φ_q (φ_q.symm y)) ≠ 0 by linarith [hgy_nn (φ_q (φ_q.symm y))])
        exact hinv_cd.contMDiffAt.comp (φ_q.symm y) hcomp
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [φ_q.open_source.mem_nhds hxs] with u hu; simp [α, hu]
    · refine contMDiffAt_const (c := (1 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hKeq_cpt.isClosed.isOpen_compl.mem_nhds hxK] with u hu
      exact hα_out u hu
  let X_eq : SmoothVectorField 5 M := X.smul α hα_sm
  refine ⟨X_eq, K_eq, rfl, hKeq_cpt, hKeq_sub, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; change α x • X.toFun x = X.toFun x; rw [hα_out x hx, one_smul]
  · intro x; exact ⟨α x, (hα_pos x).1, (hα_pos x).2, rfl⟩
  · intro x hpos
    change mfderivReal 5 F x (α x • X.toFun x) > 0
    rw [map_smul, smul_eq_mul]
    exact mul_pos (hα_pos x).1 hpos
  · intro x h0
    change mfderivReal 5 F x (α x • X.toFun x) = 0
    rw [map_smul, smul_eq_mul, show mfderivReal 5 F x (X.toFun x) = X.lieDeriv F x from rfl, h0, mul_zero]
  · -- Exact integral curve `s ↦ φ_q.symm (γqMap k s_q (joinLastEuc 4 (w, σ s)))` for `w ∈ closedBall 0 r_eq`!
    intro w hw
    have hw_le : ‖w‖ ≤ r_eq := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hw_ball3 : w ∈ Metric.ball (0 : Euc4) (3 * r_eq) := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hΔw_nn : 0 ≤ Δ w := hΔ_nn w hw_ball3
    have hχw1 : χ_w w = 1 := cancelBoxCut_one_of_le hr_sq_lt (pow_le_pow_left₀ (norm_nonneg w) hw_le 2)
    -- Define strictly increasing bijection `S(t) = (t - t₀) + Δ w * A_b t` on `ℝ` (`S t₀ = 0`, `S t₁ = (t₁ - t₀) + Δ w`)!
    let S : ℝ → ℝ := fun t => (t - t₀) + Δ w * A_b t
    have hS_deriv : ∀ t : ℝ, HasDerivAt S (1 + Δ w * φ_b t) t := fun t => by
      have h1 : HasDerivAt (fun τ => τ - t₀) 1 t := (hasDerivAt_id' t).sub_const t₀
      have h2 : HasDerivAt (fun τ => Δ w * A_b τ) (Δ w * φ_b t) t := (hAb_deriv t).const_mul (Δ w)
      exact h1.add h2
    have hS_dpos : ∀ t : ℝ, 1 ≤ 1 + Δ w * φ_b t := fun t => by linarith [mul_nonneg hΔw_nn (hφb_nn t)]
    have hS_smono : StrictMono S :=
      strictMono_of_deriv_pos fun t => by rw [(hS_deriv t).deriv]; linarith [hS_dpos t]
    have hS_cont : Continuous S := continuous_iff_continuousAt.mpr fun t => (hS_deriv t).continuousAt
    have hS_0 : S t₀ = 0 := by dsimp [S]; rw [hAb_0 t₀ le_rfl]; ring
    have hS_1 : S t₁ = (t₁ - t₀) + Δ w := by dsimp [S]; rw [hAb_1 t₁ le_rfl, mul_one]
    -- `S` is surjective onto `ℝ` (since `S(t) ≥ t - t₀` and `S(t) ≤ t - t₀ + Δ w`!)
    have hS_surj : Function.Surjective S := by
      intro s
      have hlo : S (t₀ + min s 0 - Δ w - 1) ≤ s := by
        dsimp [S]; have hA := (hAb_Icc (t₀ + min s 0 - Δ w - 1)).2
        nlinarith [min_le_left s 0, min_le_right s 0]
      have hhi : s ≤ S (t₀ + max s 0 + 1) := by
        dsimp [S]; have hA := (hAb_Icc (t₀ + max s 0 + 1)).1
        nlinarith [le_max_left s 0, le_max_right s 0]
      have hle : t₀ + min s 0 - Δ w - 1 ≤ t₀ + max s 0 + 1 := by
        linarith [min_le_left s 0, le_max_left s 0]
      obtain ⟨t, _, ht⟩ := intermediate_value_Icc hle hS_cont.continuousOn ⟨hlo, hhi⟩
      exact ⟨t, ht⟩
    let σ : ℝ → ℝ := Function.surjInv hS_surj
    have hSσ : ∀ s, S (σ s) = s := fun s => Function.surjInv_eq hS_surj s
    have hσS : ∀ t, σ (S t) = t := fun t => hS_smono.injective (hSσ (S t))
    have hσ_smono : StrictMono σ := fun s₁ s₂ hlt => by
      by_contra hge; push Not at hge
      have := hS_smono.monotone hge; rw [hSσ, hSσ] at this; linarith
    have hσ_0 : σ 0 = t₀ := by rw [← hS_0, hσS]
    have hσ_1 : σ ((t₁ - t₀) + Δ w) = t₁ := by rw [← hS_1, hσS]
    have hσ_deriv : ∀ s : ℝ, HasDerivAt σ (1 + Δ w * φ_b (σ s))⁻¹ s := by
      intro s
      have hne : 1 + Δ w * φ_b (σ s) ≠ 0 := by linarith [hS_dpos (σ s)]
      have hhd := hS_deriv (σ s)
      -- Use inverse function theorem via `HasDerivAt.of_local_left_inverse`!
      have hσ_cont : ContinuousAt σ s := by
        -- `σ` is the inverse of a continuous strictly monotone surjection `S : ℝ → ℝ`!
        rw [Metric.continuousAt_iff]
        intro ε hε
        let δ := min (s - S (σ s - ε)) (S (σ s + ε) - s)
        have hδ_pos : 0 < δ := lt_min
          (by
            have h1 : 0 < S (σ s) - S (σ s - ε) := sub_pos.mpr (hS_smono (by linarith))
            rwa [hSσ s] at h1)
          (by
            have h1 : 0 < S (σ s + ε) - S (σ s) := sub_pos.mpr (hS_smono (by linarith))
            rwa [hSσ s] at h1)
        refine ⟨δ, hδ_pos, fun s' hs' => ?_⟩
        rw [Real.dist_eq, abs_lt] at hs' ⊢
        have h1 : S (σ s - ε) < s' := by linarith [min_le_left (s - S (σ s - ε)) (S (σ s + ε) - s)]
        have h2 : s' < S (σ s + ε) := by linarith [min_le_right (s - S (σ s - ε)) (S (σ s + ε) - s)]
        have h1' : σ s - ε < σ s' := by rw [← hσS (σ s - ε)]; exact hσ_smono h1
        have h2' : σ s' < σ s + ε := by rw [← hσS (σ s + ε)]; exact hσ_smono h2
        exact ⟨by linarith, by linarith⟩
      exact hhd.of_local_left_inverse hσ_cont hne (Filter.Eventually.of_forall hSσ)
    have hσ_Ioo : ∀ s ∈ Set.Ioo 0 ((t₁ - t₀) + Δ w), σ s ∈ Set.Ioo t₀ t₁ := fun s hs =>
      ⟨by rw [← hσ_0]; exact hσ_smono hs.1, by rw [← hσ_1]; exact hσ_smono hs.2⟩
    have hσ_cont_Icc : ContinuousOn σ (Set.Icc 0 ((t₁ - t₀) + Δ w)) :=
      (continuous_iff_continuousAt.mpr fun s => (hσ_deriv s).continuousAt).continuousOn
    refine ⟨σ, hσ_cont_Icc, hσ_0, hσ_1, hσ_Ioo, ?_⟩
    -- Prove `X_eq.IsIntegralCurve c (Set.Ioo 0 ((t₁ - t₀) + Δ w))`!
    let I := Set.Ioo (0 : ℝ) ((t₁ - t₀) + Δ w)
    let z : ℝ → Euc5 := fun s => joinLastEuc 4 (w, σ s)
    let y : ℝ → Euc5 := fun s => γqMap k s_q (z s)
    let c : ℝ → M := fun s => φ_q.symm (y s)
    have hz_B : ∀ s ∈ I, z s ∈ B_euc := fun s hs =>
      ⟨(w, σ s), ⟨by rw [Metric.mem_closedBall, dist_zero_right]; dsimp [R₄]; linarith,
        ⟨(hσ_Ioo s hs).1.le, (hσ_Ioo s hs).2.le⟩⟩, rfl⟩
    have hy_in : ∀ s ∈ I, y s ∈ Metric.ball (0 : Euc5) (r_q / 2) ∧ 0 < y s k :=
      fun s hs => hγq_in_ball (z s) (hz_B s hs)
    have hy_tgt : ∀ s ∈ I, y s ∈ φ_q.target := fun s hs =>
      hcb_q (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall (hy_in s hs).1))
    have hc_src : ∀ s ∈ I, c s ∈ φ_q.source := fun s hs => φ_q.map_target (hy_tgt s hs)
    have hy_deriv : ∀ s ∈ I, HasDerivAt y (chartVec φ_q X_eq.toFun (y s)) s := by
      intro s hs
      have hz_d : HasDerivAt z ((1 + Δ w * φ_b (σ s))⁻¹ • joinLastEuc 4 (0, 1)) s := by
        have h1 : HasDerivAt (fun τ => (w, σ τ)) ((0 : Euc4), (1 + Δ w * φ_b (σ s))⁻¹) s :=
          (hasDerivAt_const s w).prodMk (hσ_deriv s)
        have h2 := (joinLastEuc 4).hasFDerivAt.comp_hasDerivAt s h1
        have hvec : joinLastEuc 4 (0, (1 + Δ w * φ_b (σ s))⁻¹) = (1 + Δ w * φ_b (σ s))⁻¹ • joinLastEuc 4 (0, 1) := by
          rw [← map_smul]; congr 1; ext <;> simp
        exact h2.congr_deriv hvec
      have hy_d := ((contDiff_γqMap k s_q).differentiable (by simp) (z s)).hasFDerivAt.comp_hasDerivAt s hz_d
      rw [map_smul, fderiv_γqMap_vertical] at hy_d
      have hα_val : α (c s) = (1 + Δ w * φ_b (σ s))⁻¹ := by
        have hcs : φ_q.symm (y s) ∈ φ_q.source := hc_src s hs
        dsimp only [α, c]; simp only [hcs, ↓reduceIte]
        rw [φ_q.right_inv (hy_tgt s hs)]
        dsimp only [g_y]; simp only [(hy_in s hs).2, ↓reduceIte]
        dsimp only [y]; rw [γqMapInv_γqMap k hsq]
        dsimp only [g_euc, z]; rw [splitLastEuc_joinLastEuc]
        simp only [show ‖w‖ < 3 * r_eq by linarith, ↓reduceIte, hχw1, one_mul]
      have hch_eq : chartVec φ_q X_eq.toFun (y s) = (1 + Δ w * φ_b (σ s))⁻¹ • morseGrad2 (k.1 + 1) (y s) := by
        change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ_q (c s) (α (c s) • X.toFun (c s)) = _
        rw [map_smul, hα_val]
        congr 1
        exact hφq_X (y s) (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall (hy_in s hs).1))
      rwa [← hch_eq] at hy_d
    have hc_cont : ContinuousOn c I := fun s hs =>
      ((φ_q.continuousOn_symm.continuousAt (φ_q.open_target.mem_nhds (hy_tgt s hs))).comp
        (hy_deriv s hs).continuousAt).continuousWithinAt
    refine ⟨hc_cont, fun s hs e he hce => ?_⟩
    have hd_φq : HasDerivAt (fun τ => φ_q (c τ)) (chartVec φ_q X_eq.toFun (φ_q (c s))) s := by
      have hev : (fun τ => φ_q (c τ)) =ᶠ[𝓝 s] y :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun τ hτ => φ_q.right_inv (hy_tgt τ hτ)
      rw [φ_q.right_inv (hy_tgt s hs)]
      exact (hy_deriv s hs).congr_of_eventuallyEq hev
    exact SmoothVectorField.hasDerivAt_chart_of_chart X_eq hφq_ma he
      (hc_cont.continuousAt (isOpen_Ioo.mem_nhds hs)) (hc_src s hs) hce hd_φq

/-- Householder reflection on `Euc5` fixing coordinates `< k` (`upper = true`) or coordinates `> k`
(`upper = false`), sending a unit vector `v` in the complementary block to `e_k`, while preserving
`morseQuad` and `morseGrad2` identically! -/
def orthoAlignRay5 (k : Fin 5) (v : Euc5) : Euc5 ≃L[ℝ] Euc5 :=
  let e_k : Euc5 := EuclideanSpace.single k (1 : ℝ)
  let w : Euc5 := v - e_k
  if hw : ‖w‖ = 0 then ContinuousLinearEquiv.refl ℝ Euc5
  else
    let R : Euc5 →L[ℝ] Euc5 :=
      ContinuousLinearMap.id ℝ Euc5 -
        ((2 / ‖w‖ ^ 2) • (innerSL ℝ w).smulRight w)
    have hR_app : ∀ x : Euc5, R x = x - ((2 / ‖w‖ ^ 2) * inner ℝ w x) • w := fun x => by
      dsimp only [R]; simp [smul_smul]
    have hR2 : ∀ x : Euc5, R (R x) = x := fun x => by
      rw [hR_app (R x), hR_app x]
      have hww : inner ℝ w w = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
      have hne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 hw
      rw [inner_sub_right, inner_smul_right, hww]
      have hcoeff : (2 / ‖w‖ ^ 2) * (inner ℝ w x - (2 / ‖w‖ ^ 2) * inner ℝ w x * ‖w‖ ^ 2) =
          -((2 / ‖w‖ ^ 2) * inner ℝ w x) := by field_simp [hne]; ring
      rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]
    ({ toFun := R, invFun := R,
       map_add' := R.map_add, map_smul' := R.map_smul,
       left_inv := hR2, right_inv := hR2 } : Euc5 ≃ₗ[ℝ] Euc5).toContinuousLinearEquiv

lemma orthoAlignRay5_props (k : Fin 5) (upper : Bool) {v : Euc5}
    (hv_norm : ‖v‖ = 1)
    (hv_block : ∀ i : Fin 5, (if upper then i.1 < k.1 else k.1 < i.1) → v i = 0) :
    let O := orthoAlignRay5 k v
    (∀ y : Euc5, ‖O y‖ = ‖y‖) ∧
    (O v = EuclideanSpace.single k (1 : ℝ)) ∧
    (∀ y : Euc5, morseQuad (if upper then k.1 else k.1 + 1) 5 (O y) =
      morseQuad (if upper then k.1 else k.1 + 1) 5 y) ∧
    (∀ y : Euc5, morseGrad2 (if upper then k.1 else k.1 + 1) (O y) =
      O (morseGrad2 (if upper then k.1 else k.1 + 1) y)) := by
  intro O
  let e_k : Euc5 := EuclideanSpace.single k (1 : ℝ)
  let w : Euc5 := v - e_k
  have hek_norm : ‖e_k‖ = 1 := by simp [e_k]
  have hw_block : ∀ i : Fin 5, (if upper then i.1 < k.1 else k.1 < i.1) → w i = 0 := by
    intro i hi
    have h1 : v i = 0 := hv_block i hi
    have hik : i ≠ k := by
      intro h; subst h; cases upper <;> simp at hi
    have h2 : e_k i = 0 := by simp [e_k, EuclideanSpace.single, hik]
    change v i - e_k i = 0; rw [h1, h2, sub_zero]
  by_cases hw : ‖w‖ = 0
  · have hve : v = e_k := sub_eq_zero.mp (norm_eq_zero.mp hw)
    have hO : O = ContinuousLinearEquiv.refl ℝ Euc5 := by
      dsimp only [O, orthoAlignRay5]
      have hw' : ‖v - EuclideanSpace.single k (1 : ℝ)‖ = 0 := hw
      simp only [hw', ↓reduceDIte]
    rw [hO]
    exact ⟨fun _ => rfl, hve, fun _ => rfl, fun _ => rfl⟩
  · have hne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 hw
    have hO_apply : ∀ y : Euc5, O y = y - ((2 / ‖w‖ ^ 2) * inner ℝ w y) • w := fun y => by
      dsimp only [O, orthoAlignRay5]
      have hw' : ¬ ‖v - EuclideanSpace.single k (1 : ℝ)‖ = 0 := hw
      simp only [hw', ↓reduceDIte]
      change y - (2 / ‖w‖ ^ 2) • (inner ℝ w y • w) = _
      rw [smul_smul]
    have hO_fix : ∀ y : Euc5, ∀ i : Fin 5, (if upper then i.1 < k.1 else k.1 < i.1) → O y i = y i := by
      intro y i hi
      rw [hO_apply]
      change y i - ((2 / ‖w‖ ^ 2) * inner ℝ w y) * w i = y i
      rw [hw_block i hi, mul_zero, sub_zero]
    have hO_norm : ∀ y : Euc5, ‖O y‖ = ‖y‖ := fun y => by
      have hsq : ‖O y‖ ^ 2 = ‖y‖ ^ 2 := by
        rw [hO_apply, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_comm y w]
        field_simp [hne]; ring
      nlinarith [norm_nonneg (O y), norm_nonneg y]
    have hO_v : O v = e_k := by
      rw [hO_apply]
      have hwsq : ‖w‖ ^ 2 = 2 - 2 * inner ℝ e_k v := by
        dsimp only [w]; rw [norm_sub_sq_real, hv_norm, hek_norm, real_inner_comm v e_k]; ring
      have hin : inner ℝ w v = 1 - inner ℝ e_k v := by
        dsimp only [w]; rw [inner_sub_left, real_inner_self_eq_norm_sq, hv_norm]; ring
      have h1ne : 1 - inner ℝ e_k v ≠ 0 := fun h => hne (by rw [hwsq]; linarith)
      have hcoeff : (2 / ‖w‖ ^ 2) * inner ℝ w v = 1 := by
        rw [hwsq, hin]; field_simp [h1ne]
      rw [hcoeff, one_smul]; dsimp [w]; abel
    have hO_morse : ∀ y : Euc5, morseQuad (if upper then k.1 else k.1 + 1) 5 (O y) =
        morseQuad (if upper then k.1 else k.1 + 1) 5 y := fun y => by
      cases upper
      · have hsum_eq : ∀ z : Euc5,
            morseQuad (k.1 + 1) 5 z =
              2 * (∑ i ∈ Finset.univ.filter (fun i : Fin 5 => k.1 < i.1), (z i) ^ 2) - ‖z‖ ^ 2 := by
          intro z; unfold morseQuad
          rw [EuclideanSpace.norm_sq_eq]
          have hnorm : ∑ i : Fin 5, ‖z i‖ ^ 2 =
              (∑ i ∈ Finset.univ.filter (fun i : Fin 5 => i.1 < k.1 + 1), (z i) ^ 2) +
              (∑ i ∈ Finset.univ.filter (fun i : Fin 5 => k.1 + 1 ≤ i.1), (z i) ^ 2) := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 5 => i.1 < k.1 + 1)]
            have hnot : Finset.univ.filter (fun i : Fin 5 => ¬ i.1 < k.1 + 1) =
                Finset.univ.filter (fun i : Fin 5 => k.1 + 1 ≤ i.1) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
            rw [hnot]; congr 1 <;> refine Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq_abs]
          have hge : Finset.univ.filter (fun i : Fin 5 => k.1 + 1 ≤ i.1) =
              Finset.univ.filter (fun i : Fin 5 => k.1 < i.1) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [hnorm, hge]; ring
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hsum_eq (O y), hsum_eq y, hO_norm y]
        congr 2; refine Finset.sum_congr rfl fun i hi => ?_
        rw [hO_fix y i (by simpa using (Finset.mem_filter.mp hi).2)]
      · have hsum_eq : ∀ z : Euc5,
            morseQuad k.1 5 z =
              ‖z‖ ^ 2 - 2 * (∑ i ∈ Finset.univ.filter (fun i : Fin 5 => i.1 < k.1), (z i) ^ 2) := by
          intro z; unfold morseQuad
          rw [EuclideanSpace.norm_sq_eq]
          have hnorm : ∑ i : Fin 5, ‖z i‖ ^ 2 =
              (∑ i ∈ Finset.univ.filter (fun i : Fin 5 => i.1 < k.1), (z i) ^ 2) +
              (∑ i ∈ Finset.univ.filter (fun i : Fin 5 => k.1 ≤ i.1), (z i) ^ 2) := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 5 => i.1 < k.1)]
            have hnot : Finset.univ.filter (fun i : Fin 5 => ¬ i.1 < k.1) =
                Finset.univ.filter (fun i : Fin 5 => k.1 ≤ i.1) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
            rw [hnot]; congr 1 <;> refine Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq_abs]
          rw [hnorm]; ring
        simp only [↓reduceIte]
        rw [hsum_eq (O y), hsum_eq y, hO_norm y]
        congr 2; refine Finset.sum_congr rfl fun i hi => ?_
        rw [hO_fix y i (by simpa using (Finset.mem_filter.mp hi).2)]
    have hO_grad : ∀ y : Euc5, morseGrad2 (if upper then k.1 else k.1 + 1) (O y) =
        O (morseGrad2 (if upper then k.1 else k.1 + 1) y) := fun y => by
      let m : ℕ := if upper then k.1 else k.1 + 1
      let sgn : ℝ := if upper then 2 else -2
      have hgw : morseGrad2 m w = sgn • w := by
        ext i; unfold morseGrad2 morseGradVec
        change 2 * (if i.1 < m then -w i else w i) = sgn * w i
        cases upper
        · dsimp [m, sgn]
          by_cases h : i.1 < k.1 + 1
          · simp only [h, ↓reduceIte]; ring
          · simp only [h, ↓reduceIte, hw_block i (by simp; omega)]; ring
        · dsimp [m, sgn]
          by_cases h : i.1 < k.1
          · simp only [h, ↓reduceIte, hw_block i (by simp; exact h)]; ring
          · simp only [h, ↓reduceIte]
      have hin_g : inner ℝ w (morseGrad2 m y) = sgn * inner ℝ w y := by
        rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (morseGrad2 m y i) * w i = sgn * (y i * w i)
        unfold morseGrad2 morseGradVec
        change (2 * if i.1 < m then -y i else y i) * w i = sgn * (y i * w i)
        cases upper
        · dsimp [m, sgn]
          by_cases h : i.1 < k.1 + 1
          · simp only [h, ↓reduceIte]; ring
          · simp only [h, ↓reduceIte, hw_block i (by simp; omega)]; ring
        · dsimp [m, sgn]
          by_cases h : i.1 < k.1
          · simp only [h, ↓reduceIte, hw_block i (by simp; exact h)]; ring
          · simp only [h, ↓reduceIte]; ring
      have hlin_g : ∀ a b : Euc5, ∀ c : ℝ, morseGrad2 m (a - c • b) = morseGrad2 m a - c • morseGrad2 m b := by
        intro a b c; ext i; unfold morseGrad2 morseGradVec
        change 2 * (if i.1 < m then -(a i - c * b i) else (a i - c * b i)) =
          2 * (if i.1 < m then -a i else a i) - c * (2 * if i.1 < m then -b i else b i)
        split_ifs <;> ring
      change morseGrad2 m (O y) = O (morseGrad2 m y)
      rw [hO_apply y, hO_apply (morseGrad2 m y), hlin_g, hgw, hin_g, smul_smul]
      congr 1; congr 1; ring
    exact ⟨hO_norm, hO_v, hO_morse, hO_grad⟩

end Part3ACoordAndGammaQ

end Poincare4DModern.Outer
