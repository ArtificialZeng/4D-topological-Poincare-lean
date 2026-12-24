import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18TMinus4D
import Submission.P4D.Poincare4DModern.Core.ControlRadiusArithmetic
import Submission.P4D.Poincare4DModern.DiffTop.GuidingArcChart4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# `[0, ∞)` 3-Color Slab Partition & Smooth 4D Frenet C-Curve Tubing (`BKKPR17_18SlabAndTube4D`)

Provides two reusable smooth 4D geometric engines for BKKPR Chapters 17 & 18:
1. **Part 1 — `[0, ∞)` 3-Color Slab Partition (`exists_three_color_slab_partition`)**:
   Decomposes any locally finite, `(1/4)`-Lipschitz-controlled family `{A k}` (on a proper control
   map `r : M → HalfLine`) into 3 colors `n % 3 ∈ {0, 1, 2}` such that distinct slabs of the same
   color have strictly disjoint open `r`-slab neighborhoods and each slab contains only finitely
   many indices `k`. This reduces infinite locally finite Ch. 17/18 multi-component surgeries to
   3 parallel bounded-hop passes of finite induction!
2. **Part 2 — Smooth 4D Frenet C-Curve Revolution Tube (`tubeNeck4D`)**:
   Explicit `C^∞` embedded 4D tubing annulus `{1/2 ≤ ‖u‖ ≤ 1} × D² ↪ Euc4` with arbitrary radius
   `R_end > 0` and arbitrary guiding-arc length `L > 0`, staying strictly in `{(euc4ToEuc2Prod z).1 ≠ 0}`
   (completely avoiding the transverse sheet `{u = 0}`!), globally injective with bijective `fderiv`,
   and matching exact affine seams at `‖u‖ = 1` (`v_0 = 0`) and `‖u‖ = 1/2` (`v_0 = L`, normal flipped).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

/-! ## Part 1 — `[0, ∞)` 3-Color Slab Partition for Locally Finite Controlled Families -/

section ThreeColorSlabPartition

/-- Recursive cutpoint sequence `cut 0 = 0`, `cut (n + 1) = cut n + 2 * ρ (cut n) + 1` on `[0, ∞)`. -/
def slabCutReal (ρ : ControlRadius) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    let t := slabCutReal ρ n
    t + 2 * ρ ⟨max 0 t, le_max_left 0 t⟩ + 1

lemma slabCutReal_nonneg (ρ : ControlRadius) : ∀ n : ℕ, 0 ≤ slabCutReal ρ n
  | 0 => le_rfl
  | n + 1 => by
    dsimp only [slabCutReal]
    have h0 := slabCutReal_nonneg ρ n
    have hρ := (ρ.pos ⟨max 0 (slabCutReal ρ n), le_max_left _ _⟩).le
    linarith only [h0, hρ]

/-- Cutpoints viewed as elements of `HalfLine = {x : ℝ // 0 ≤ x}`. -/
def slabCut (ρ : ControlRadius) (n : ℕ) : HalfLine :=
  ⟨slabCutReal ρ n, slabCutReal_nonneg ρ n⟩

lemma slabCut_zero (ρ : ControlRadius) : (slabCut ρ 0 : ℝ) = 0 := rfl

lemma slabCut_succ (ρ : ControlRadius) (n : ℕ) :
    (slabCut ρ (n + 1) : ℝ) = (slabCut ρ n : ℝ) + 2 * ρ (slabCut ρ n) + 1 := by
  change slabCutReal ρ (n + 1) = slabCutReal ρ n + 2 * ρ ⟨slabCutReal ρ n, slabCutReal_nonneg ρ n⟩ + 1
  dsimp only [slabCutReal]
  have hmax : (⟨max 0 (slabCutReal ρ n), le_max_left 0 (slabCutReal ρ n)⟩ : HalfLine) =
      ⟨slabCutReal ρ n, slabCutReal_nonneg ρ n⟩ :=
    Subtype.ext (max_eq_right (slabCutReal_nonneg ρ n))
  rw [hmax]

lemma slabCut_ge_nat (ρ : ControlRadius) : ∀ n : ℕ, (n : ℝ) ≤ (slabCut ρ n : ℝ)
  | 0 => by simp [slabCut_zero]
  | n + 1 => by
    rw [slabCut_succ, Nat.cast_succ]
    have ih := slabCut_ge_nat ρ n
    have hρ := (ρ.pos (slabCut ρ n)).le
    linarith only [ih, hρ]

lemma slabCut_strictMono (ρ : ControlRadius) : StrictMono (fun n => (slabCut ρ n : ℝ)) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rw [slabCut_succ]
  have hρ := ρ.pos (slabCut ρ n)
  linarith only [hρ]

/-- Open `r`-slab neighborhood `slabOpen ρ r n ⊆ M` containing every set `A k` anchored in
`[slabCut ρ n, slabCut ρ (n + 1))`. -/
def slabOpen {M : Type*} (r : M → HalfLine) (ρ : ControlRadius) (n : ℕ) : Set M :=
  if n = 0 then
    {x : M | (r x : ℝ) < (slabCut ρ 2 : ℝ)}
  else
    {x : M | (slabCut ρ (n - 1) : ℝ) < (r x : ℝ) ∧ (r x : ℝ) < (slabCut ρ (n + 2) : ℝ)}

lemma isOpen_slabOpen {M : Type*} [TopologicalSpace M] {r : M → HalfLine} (hr : Continuous r)
    (ρ : ControlRadius) (n : ℕ) : IsOpen (slabOpen r ρ n) := by
  unfold slabOpen
  split_ifs
  · exact isOpen_lt (continuous_subtype_val.comp hr) continuous_const
  · exact (isOpen_lt continuous_const (continuous_subtype_val.comp hr)).inter
      (isOpen_lt (continuous_subtype_val.comp hr) continuous_const)

lemma slabOpen_disjoint_of_mod3 {M : Type*} (r : M → HalfLine) (ρ : ControlRadius)
    {n₁ n₂ : ℕ} (hne : n₁ ≠ n₂) (hmod : n₁ % 3 = n₂ % 3) :
    Disjoint (slabOpen r ρ n₁) (slabOpen r ρ n₂) := by
  have hlt_case : ∀ a b : ℕ, a + 3 ≤ b → Disjoint (slabOpen r ρ a) (slabOpen r ρ b) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro x hxa hxb
    have hb0 : b ≠ 0 := by omega
    have hxb' : (slabCut ρ (b - 1) : ℝ) < (r x : ℝ) := by
      simp only [slabOpen, hb0, ↓reduceIte] at hxb; exact hxb.1
    have hxa' : (r x : ℝ) < (slabCut ρ (a + 2) : ℝ) := by
      by_cases ha0 : a = 0
      · subst ha0; simp only [slabOpen, ↓reduceIte] at hxa; exact hxa
      · simp only [slabOpen, ha0, ↓reduceIte] at hxa; exact hxa.2
    have hle : (slabCut ρ (a + 2) : ℝ) ≤ (slabCut ρ (b - 1) : ℝ) :=
      (slabCut_strictMono ρ).monotone (by omega)
    linarith only [hxa', hxb', hle]
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt_case n₁ n₂ (by omega)
  · exact (hlt_case n₂ n₁ (by omega)).symm

/-- For any `(1/4)`-Lipschitz `ControlRadius` `ρ`, every `t ∈ [slabCut ρ n, slabCut ρ (n + 1))`
satisfies `t + ρ t < slabCut ρ (n + 2)` and (for `n ≥ 1`) `slabCut ρ (n - 1) < t - ρ t`. -/
lemma slabCut_neighborhood_bounds {ρ : ControlRadius}
    (hlip : ∀ x y : HalfLine, |ρ x - ρ y| ≤ (1 / 4 : ℝ) * dist x y)
    {n : ℕ} {t : HalfLine}
    (hlo : (slabCut ρ n : ℝ) ≤ (t : ℝ)) (hhi : (t : ℝ) < (slabCut ρ (n + 1) : ℝ)) :
    (t : ℝ) + ρ t < (slabCut ρ (n + 2) : ℝ) ∧
    (n ≠ 0 → (slabCut ρ (n - 1) : ℝ) < (t : ℝ) - ρ t) := by
  constructor
  · have hstep := hlip t (slabCut ρ (n + 1))
    have hdist : dist t (slabCut ρ (n + 1)) = (slabCut ρ (n + 1) : ℝ) - (t : ℝ) := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (by linarith only [hhi])]; ring
    rw [hdist] at hstep
    have hρ_le : ρ t ≤ ρ (slabCut ρ (n + 1)) + (1 / 4 : ℝ) * ((slabCut ρ (n + 1) : ℝ) - (t : ℝ)) :=
      by linarith only [(abs_le.mp hstep).2]
    have hnext := slabCut_succ ρ (n + 1)
    have hρ_pos := ρ.pos (slabCut ρ (n + 1))
    linarith only [hρ_le, hnext, hhi, hρ_pos]
  · intro hn0
    have hsucc : (n - 1) + 1 = n := by omega
    have hstep1 := hlip t (slabCut ρ n)
    have hdist1 : dist t (slabCut ρ n) = (t : ℝ) - (slabCut ρ n : ℝ) := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith only [hlo])]
    rw [hdist1] at hstep1
    have hρ_t : ρ t ≤ ρ (slabCut ρ n) + (1 / 4 : ℝ) * ((t : ℝ) - (slabCut ρ n : ℝ)) :=
      by linarith only [(abs_le.mp hstep1).2]
    have hstep2 := hlip (slabCut ρ n) (slabCut ρ (n - 1))
    have hprev_lt : (slabCut ρ (n - 1) : ℝ) < (slabCut ρ n : ℝ) :=
      slabCut_strictMono ρ (by omega)
    have hdist2 : dist (slabCut ρ n) (slabCut ρ (n - 1)) =
        (slabCut ρ n : ℝ) - (slabCut ρ (n - 1) : ℝ) := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (by linarith only [hprev_lt])]
    rw [hdist2] at hstep2
    have hρ_n : ρ (slabCut ρ n) ≤ ρ (slabCut ρ (n - 1)) +
        (1 / 4 : ℝ) * ((slabCut ρ n : ℝ) - (slabCut ρ (n - 1) : ℝ)) :=
      by linarith only [(abs_le.mp hstep2).2]
    have hcut_prev : (slabCut ρ n : ℝ) =
        (slabCut ρ (n - 1) : ℝ) + 2 * ρ (slabCut ρ (n - 1)) + 1 := by
      have := slabCut_succ ρ (n - 1); rwa [hsucc] at this
    have hρ_prev_pos := ρ.pos (slabCut ρ (n - 1))
    linarith only [hρ_t, hρ_n, hcut_prev, hlo, hρ_prev_pos]

/-- **Master `[0, ∞)` 3-Color Slab Partition Theorem (`exists_three_color_slab_partition`)**:
Given a continuous proper control map `r : M → HalfLine`, a `(1/4)`-Lipschitz `ControlRadius` `ρ`,
and a locally finite family `A : κ → Set M` of nonempty `< ρ`-controlled sets, assigns every
`k : κ` to a slab `slab k : ℕ` such that:
1. `A k ⊆ slabOpen r ρ (slab k)` for EVERY `k`,
2. For each `n : ℕ`, the set `{k : κ | slab k = n}` is **FINITE**, and
3. Distinct slabs of the same color (`n₁ ≠ n₂`, `n₁ % 3 = n₂ % 3`) have strictly disjoint open
   neighborhoods `slabOpen r ρ n₁` and `slabOpen r ρ n₂`! -/
theorem exists_three_color_slab_partition
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {r : M → HalfLine} (hr_cont : Continuous r)
    (hr_proper : Filter.Tendsto r (Filter.cocompact M) (Filter.cocompact HalfLine))
    {ρ : ControlRadius} (hρ_lip : ∀ x y : HalfLine, |ρ x - ρ y| ≤ (1 / 4 : ℝ) * dist x y)
    {κ : Type*} (A : κ → Set M)
    (hA_ne : ∀ k, (A k).Nonempty)
    (hA_small : ∀ k, HasControlDiameter r ρ (A k))
    (hA_lf : LocallyFinite A) :
    ∃ slab : κ → ℕ,
      (∀ k, A k ⊆ slabOpen r ρ (slab k)) ∧
      (∀ n : ℕ, {k : κ | slab k = n}.Finite) ∧
      (∀ n₁ n₂ : ℕ, n₁ ≠ n₂ → n₁ % 3 = n₂ % 3 →
        Disjoint (slabOpen r ρ n₁) (slabOpen r ρ n₂)) := by
  classical
  have hex_slab : ∀ k : κ, ∃ n : ℕ,
      ∃ y₀ ∈ A k, (slabCut ρ n : ℝ) ≤ (r y₀ : ℝ) ∧ (r y₀ : ℝ) < (slabCut ρ (n + 1) : ℝ) := by
    intro k
    obtain ⟨y₀, hy₀⟩ := hA_ne k
    have hbd : ∃ m : ℕ, (r y₀ : ℝ) < (slabCut ρ m : ℝ) := by
      obtain ⟨m, hm⟩ := exists_nat_gt (r y₀ : ℝ)
      exact ⟨m, lt_of_lt_of_le hm (slabCut_ge_nat ρ m)⟩
    let m₀ := Nat.find hbd
    have hm₀_lt : (r y₀ : ℝ) < (slabCut ρ m₀ : ℝ) := Nat.find_spec hbd
    have hm₀_pos : 0 < m₀ := by
      by_contra h0
      have hm0 : m₀ = 0 := by omega
      rw [hm0, slabCut_zero] at hm₀_lt
      linarith only [hm₀_lt, (r y₀).2]
    refine ⟨m₀ - 1, y₀, hy₀, ?_, ?_⟩
    · have hmin : ¬ ((r y₀ : ℝ) < (slabCut ρ (m₀ - 1) : ℝ)) :=
        Nat.find_min hbd (by omega)
      exact le_of_not_gt hmin
    · rwa [show (m₀ - 1) + 1 = m₀ by omega]
  choose slab y₀ hy₀_mem hy₀_lo hy₀_hi using hex_slab
  refine ⟨slab, ?_, ?_, fun n₁ n₂ hne hmod => slabOpen_disjoint_of_mod3 r ρ hne hmod⟩
  · intro k x hxA
    have hdist : dist (r x) (r (y₀ k)) < ρ (r (y₀ k)) := hA_small k (y₀ k) (hy₀_mem k) x hxA |> fun h => by
      rwa [dist_comm] at h
    have habs : |(r x : ℝ) - (r (y₀ k) : ℝ)| < ρ (r (y₀ k)) := by
      simpa [Subtype.dist_eq, Real.dist_eq] using hdist
    have hbounds := slabCut_neighborhood_bounds hρ_lip (hy₀_lo k) (hy₀_hi k)
    unfold slabOpen
    split_ifs with h0
    · have hhi0 : (r (y₀ k) : ℝ) + ρ (r (y₀ k)) < (slabCut ρ 2 : ℝ) := by
        simpa [h0] using hbounds.1
      change (r x : ℝ) < (slabCut ρ 2 : ℝ)
      linarith only [(abs_lt.mp habs).2, hhi0]
    · change (slabCut ρ (slab k - 1) : ℝ) < (r x : ℝ) ∧ (r x : ℝ) < (slabCut ρ (slab k + 2) : ℝ)
      exact ⟨by linarith only [(abs_lt.mp habs).1, hbounds.2 h0],
        by linarith only [(abs_lt.mp habs).2, hbounds.1]⟩
  · intro n
    let K_hl : Set HalfLine := (Subtype.val : HalfLine → ℝ) ⁻¹' Set.Icc (0 : ℝ) (slabCut ρ (n + 1) : ℝ)
    have hK_hl_cpt : IsCompact K_hl :=
      (Topology.IsClosedEmbedding.subtypeVal isClosed_Ici).isCompact_preimage isCompact_Icc
    have hpre_cpt : IsCompact (r ⁻¹' K_hl) :=
      (isProperMap_iff_tendsto_cocompact.mpr ⟨hr_cont, hr_proper⟩).isCompact_preimage hK_hl_cpt
    obtain ⟨U_fin, hU_sub, hU_fin, hU_cov⟩ := hpre_cpt.elim_finite_subcover_image
      (fun x _ => isOpen_interior)
      (fun x _ => mem_iUnion₂.mpr ⟨x, ‹_›, mem_interior_iff_mem_nhds.mpr (hA_lf x).choose_spec.1⟩)
    refine (hU_fin.biUnion fun x _ => (hA_lf x).choose_spec.2).subset ?_
    intro k hk
    have hy₀_pre : y₀ k ∈ r ⁻¹' K_hl := by
      refine ⟨(r (y₀ k)).2, ?_⟩
      have := hy₀_hi k; rw [hk] at this; exact this.le
    rcases mem_iUnion₂.mp (hU_cov hy₀_pre) with ⟨x, hxU, hy₀_int⟩
    exact mem_iUnion₂.mpr ⟨x, hxU, ⟨y₀ k, hy₀_mem k, interior_subset hy₀_int⟩⟩

/-- Any `chainControlRadius ε N hN` (`1 ≤ N`) satisfies the `(1/4)`-Lipschitz hypothesis of
`exists_three_color_slab_partition`. -/
lemma chainControlRadius_quarter_lipschitz (ε : ControlRadius) {N : ℕ} (hN : 1 ≤ N)
    (x y : HalfLine) :
    |chainControlRadius ε N hN x - chainControlRadius ε N hN y| ≤ (1 / 4 : ℝ) * dist x y := by
  have h := chainControlRadius_lipschitz ε hN x y
  have hle : (1 : ℝ) / (4 * (N : ℝ)) ≤ 1 / 4 := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hN1])
  exact h.trans (mul_le_mul_of_nonneg_right hle dist_nonneg)

end ThreeColorSlabPartition

/-! ## Part 2 — Smooth 4D Frenet C-Curve Revolution Tube (`tubeNeck4D`) -/

section SmoothFrenetTube4D

/-- Symmetrized `C^∞` transition function `0 → 1` on `[0, 1]` satisfying `symSmoothTransition (1 - t) = 1 - symSmoothTransition t`. -/
def symSmoothTransition (t : ℝ) : ℝ :=
  (Real.smoothTransition t + (1 - Real.smoothTransition (1 - t))) / 2

lemma contDiff_symSmoothTransition : ContDiff ℝ ∞ symSmoothTransition := by
  unfold symSmoothTransition
  exact (Real.smoothTransition.contDiff.add
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)))).div_const 2

lemma symSmoothTransition_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : symSmoothTransition t = 0 := by
  unfold symSmoothTransition
  rw [Real.smoothTransition.zero_of_nonpos ht, Real.smoothTransition.one_of_one_le (by linarith only [ht])]
  ring

lemma symSmoothTransition_one_of_one_le {t : ℝ} (ht : 1 ≤ t) : symSmoothTransition t = 1 := by
  unfold symSmoothTransition
  rw [Real.smoothTransition.one_of_one_le ht, Real.smoothTransition.zero_of_nonpos (by linarith only [ht])]
  ring

lemma symSmoothTransition_symm (t : ℝ) :
    symSmoothTransition (1 - t) = 1 - symSmoothTransition t := by
  unfold symSmoothTransition
  rw [show (1 : ℝ) - (1 - t) = t by ring]
  ring

lemma symSmoothTransition_bounds (t : ℝ) :
    0 ≤ symSmoothTransition t ∧ symSmoothTransition t ≤ 1 := by
  unfold symSmoothTransition
  have h1 := Real.smoothTransition.nonneg t
  have h2 := Real.smoothTransition.le_one t
  have h3 := Real.smoothTransition.nonneg (1 - t)
  have h4 := Real.smoothTransition.le_one (1 - t)
  constructor <;> linarith only [h1, h2, h3, h4]

lemma symSmoothTransition_mono : Monotone symSmoothTransition := by
  intro a b hab
  unfold symSmoothTransition
  have h1 : Real.smoothTransition a ≤ Real.smoothTransition b := Real.smoothTransition.monotone hab
  have h2 : Real.smoothTransition (1 - b) ≤ Real.smoothTransition (1 - a) :=
    Real.smoothTransition.monotone (by linarith only [hab])
  linarith only [h1, h2]

lemma symSmoothTransition_pos_of_pos {t : ℝ} (ht : 0 < t) : 0 < symSmoothTransition t := by
  unfold symSmoothTransition
  have h1 : 0 < Real.smoothTransition t := Real.smoothTransition.pos_of_pos ht
  have h2 : Real.smoothTransition (1 - t) ≤ 1 := Real.smoothTransition.le_one (1 - t)
  linarith only [h1, h2]

lemma symSmoothTransition_lt_one_of_lt_one {t : ℝ} (ht : t < 1) : symSmoothTransition t < 1 := by
  have h := symSmoothTransition_pos_of_pos (show 0 < 1 - t by linarith only [ht])
  rw [symSmoothTransition_symm] at h
  linarith only [h]

/-- Smooth turning angle `ψ : ℝ → [0, π]` equal to `0` on `(-∞, 1/4]`, strictly in `(0, π)` on
`(1/4, 3/4)`, equal to `π` on `[3/4, ∞)`, and symmetric `ψ (1 - t) = π - ψ t`. -/
def tubeAngle (t : ℝ) : ℝ :=
  Real.pi * symSmoothTransition (2 * t - 1 / 2)

lemma contDiff_tubeAngle : ContDiff ℝ ∞ tubeAngle :=
  contDiff_const.mul (contDiff_symSmoothTransition.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

lemma tubeAngle_eq_zero {t : ℝ} (ht : t ≤ 1 / 4) : tubeAngle t = 0 := by
  unfold tubeAngle
  rw [symSmoothTransition_zero_of_nonpos (by linarith only [ht]), mul_zero]

lemma tubeAngle_eq_pi {t : ℝ} (ht : 3 / 4 ≤ t) : tubeAngle t = Real.pi := by
  unfold tubeAngle
  rw [symSmoothTransition_one_of_one_le (by linarith only [ht]), mul_one]

lemma tubeAngle_symm (t : ℝ) : tubeAngle (1 - t) = Real.pi - tubeAngle t := by
  unfold tubeAngle
  rw [show 2 * (1 - t) - 1 / 2 = 1 - (2 * t - 1 / 2) by ring, symSmoothTransition_symm]
  ring

lemma tubeAngle_bounds (t : ℝ) : 0 ≤ tubeAngle t ∧ tubeAngle t ≤ Real.pi := by
  unfold tubeAngle
  have hb := symSmoothTransition_bounds (2 * t - 1 / 2)
  exact ⟨mul_nonneg Real.pi_pos.le hb.1, by nlinarith only [hb.2, Real.pi_pos]⟩

lemma tubeAngle_mem_Ioo {t : ℝ} (h1 : 1 / 4 < t) (h2 : t < 3 / 4) :
    0 < tubeAngle t ∧ tubeAngle t < Real.pi := by
  unfold tubeAngle
  have hp := symSmoothTransition_pos_of_pos (show 0 < 2 * t - 1 / 2 by linarith only [h1])
  have hl := symSmoothTransition_lt_one_of_lt_one (show 2 * t - 1 / 2 < 1 by linarith only [h2])
  exact ⟨mul_pos Real.pi_pos hp, by nlinarith only [hl, Real.pi_pos]⟩

lemma tubeAngle_mono : Monotone tubeAngle := by
  intro a b hab
  unfold tubeAngle
  exact mul_le_mul_of_nonneg_left (symSmoothTransition_mono (by linarith only [hab])) Real.pi_pos.le

lemma sin_tubeAngle_nonneg (t : ℝ) : 0 ≤ Real.sin (tubeAngle t) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (tubeAngle_bounds t).1 (tubeAngle_bounds t).2

lemma sin_tubeAngle_pos {t : ℝ} (h1 : 1 / 4 < t) (h2 : t < 3 / 4) : 0 < Real.sin (tubeAngle t) :=
  Real.sin_pos_of_pos_of_lt_pi (tubeAngle_mem_Ioo h1 h2).1 (tubeAngle_mem_Ioo h1 h2).2

lemma deriv_tubeAngle_bound : ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, |deriv tubeAngle t| ≤ M := by
  have hcd : ContDiff ℝ 1 tubeAngle := contDiff_tubeAngle.of_le (WithTop.coe_le_coe.mpr le_top)
  have hcont : Continuous (fun t => |deriv tubeAngle t|) := hcd.continuous_deriv le_rfl |>.abs
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t => ?_⟩
  by_cases h1 : t < 1 / 4
  · have hev : tubeAngle =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds h1) fun s hs => tubeAngle_eq_zero hs.le
    rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_trans zero_le_one (le_max_right _ _)
  · by_cases h2 : 3 / 4 < t
    · have hev : tubeAngle =ᶠ[𝓝 t] fun _ => Real.pi :=
        Filter.eventually_of_mem (Ioi_mem_nhds h2) fun s hs => tubeAngle_eq_pi hs.le
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_trans zero_le_one (le_max_right _ _)
    · push Not at h1 h2
      have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith only [h1], by linarith only [h2]⟩
      have hb := hB t ht
      rw [Real.norm_eq_abs, abs_abs] at hb
      exact hb.trans (le_max_left _ _)

/-- Unit-speed `C^∞` C-curve horizontal coordinate `tubeR0 t = -∫₀ᵗ cos(tubeAngle u) du`. -/
def tubeR0 (t : ℝ) : ℝ :=
  -∫ u in (0 : ℝ)..t, Real.cos (tubeAngle u)

/-- Unit-speed `C^∞` C-curve vertical coordinate `tubeS0 t = ∫₀ᵗ sin(tubeAngle u) du`. -/
def tubeS0 (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, Real.sin (tubeAngle u)

lemma hasDerivAt_tubeR0 (t : ℝ) : HasDerivAt tubeR0 (-Real.cos (tubeAngle t)) t := by
  have hcont : Continuous (fun u => Real.cos (tubeAngle u)) :=
    Real.continuous_cos.comp contDiff_tubeAngle.continuous
  have h := intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 t) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  exact h.neg

lemma hasDerivAt_tubeS0 (t : ℝ) : HasDerivAt tubeS0 (Real.sin (tubeAngle t)) t := by
  have hcont : Continuous (fun u => Real.sin (tubeAngle u)) :=
    Real.continuous_sin.comp contDiff_tubeAngle.continuous
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 t) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

lemma contDiff_tubeR0 : ContDiff ℝ ∞ tubeR0 := by
  rw [contDiff_infty]
  intro n
  cases n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun t => (hasDerivAt_tubeR0 t).continuousAt
  | succ k =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hasDerivAt_tubeR0 t).differentiableAt, by simp, ?_⟩
    have hEq : deriv tubeR0 = fun t => -Real.cos (tubeAngle t) :=
      funext fun t => (hasDerivAt_tubeR0 t).deriv
    rw [hEq]
    exact ((Real.contDiff_cos.comp contDiff_tubeAngle).neg).of_le (WithTop.coe_le_coe.mpr le_top)

lemma contDiff_tubeS0 : ContDiff ℝ ∞ tubeS0 := by
  rw [contDiff_infty]
  intro n
  cases n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun t => (hasDerivAt_tubeS0 t).continuousAt
  | succ k =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hasDerivAt_tubeS0 t).differentiableAt, by simp, ?_⟩
    have hEq : deriv tubeS0 = fun t => Real.sin (tubeAngle t) :=
      funext fun t => (hasDerivAt_tubeS0 t).deriv
    rw [hEq]
    exact (Real.contDiff_sin.comp contDiff_tubeAngle).of_le (WithTop.coe_le_coe.mpr le_top)

lemma tubeR0_zero : tubeR0 0 = 0 := by unfold tubeR0; simp
lemma tubeS0_zero : tubeS0 0 = 0 := by unfold tubeS0; simp

lemma tubeR0_one : tubeR0 1 = 0 := by
  unfold tubeR0
  have h1 : ∫ u in (0 : ℝ)..1, Real.cos (tubeAngle (1 - u)) =
      ∫ u in (0 : ℝ)..1, Real.cos (tubeAngle u) := by
    have h := intervalIntegral.integral_comp_sub_left (fun u => Real.cos (tubeAngle u)) (1 : ℝ)
      (a := (0 : ℝ)) (b := 1)
    simpa using h
  have h2 : ∫ u in (0 : ℝ)..1, Real.cos (tubeAngle (1 - u)) =
      -(∫ u in (0 : ℝ)..1, Real.cos (tubeAngle u)) := by
    have hcongr : ∫ u in (0 : ℝ)..1, Real.cos (tubeAngle (1 - u)) =
        ∫ u in (0 : ℝ)..1, (-Real.cos (tubeAngle u)) :=
      intervalIntegral.integral_congr fun u _ => by rw [tubeAngle_symm, Real.cos_pi_sub]
    rw [hcongr, intervalIntegral.integral_neg]
  linarith only [h1, h2]

/-- Total vertical height `tubeHeight := tubeS0 1 > 0` of the unit-speed C-curve. -/
def tubeHeight : ℝ := tubeS0 1

lemma tubeHeight_pos : 0 < tubeHeight := by
  unfold tubeHeight tubeS0
  have hcont : Continuous (fun u => Real.sin (tubeAngle u)) :=
    Real.continuous_sin.comp contDiff_tubeAngle.continuous
  have hpos : 0 < Real.sin (tubeAngle (1 / 2)) := sin_tubeAngle_pos (by norm_num) (by norm_num)
  exact intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
    (fun u _ => sin_tubeAngle_nonneg u) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hpos⟩

lemma tubeR0_eq_neg_of_le_quarter {t : ℝ} (ht : t ≤ 1 / 4) : tubeR0 t = -t := by
  unfold tubeR0
  have hcongr : ∫ u in (0 : ℝ)..t, Real.cos (tubeAngle u) = ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hu14 : u ≤ 1 / 4 := by
      rcases Set.mem_uIcc.mp hu with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith only [h, ht]
    rw [tubeAngle_eq_zero hu14, Real.cos_zero]
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]

lemma tubeS0_eq_zero_of_le_quarter {t : ℝ} (ht : t ≤ 1 / 4) : tubeS0 t = 0 := by
  unfold tubeS0
  have hcongr : ∫ u in (0 : ℝ)..t, Real.sin (tubeAngle u) = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hu14 : u ≤ 1 / 4 := by
      rcases Set.mem_uIcc.mp hu with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith only [h, ht]
    rw [tubeAngle_eq_zero hu14, Real.sin_zero]
  rw [hcongr, intervalIntegral.integral_zero]

lemma tubeR0_eq_sub_one_of_ge_three_quarters {t : ℝ} (ht : 3 / 4 ≤ t) : tubeR0 t = t - 1 := by
  have hsplit : ∫ u in (0 : ℝ)..t, Real.cos (tubeAngle u) =
      (∫ u in (0 : ℝ)..1, Real.cos (tubeAngle u)) + ∫ u in (1 : ℝ)..t, Real.cos (tubeAngle u) := by
    symm
    exact intervalIntegral.integral_add_adjacent_intervals
      ((Real.continuous_cos.comp contDiff_tubeAngle.continuous).intervalIntegrable (μ := MeasureTheory.volume) 0 1)
      ((Real.continuous_cos.comp contDiff_tubeAngle.continuous).intervalIntegrable (μ := MeasureTheory.volume) 1 t)
  have h1 : ∫ u in (0 : ℝ)..1, Real.cos (tubeAngle u) = 0 := by
    have := tubeR0_one; unfold tubeR0 at this; linarith only [this]
  have hcongr : ∫ u in (1 : ℝ)..t, Real.cos (tubeAngle u) = ∫ _ in (1 : ℝ)..t, (-1 : ℝ) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hu34 : 3 / 4 ≤ u := by
      rcases Set.mem_uIcc.mp hu with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith only [h, ht]
    rw [tubeAngle_eq_pi hu34, Real.cos_pi]
  unfold tubeR0
  rw [hsplit, h1, zero_add, hcongr, intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma tubeS0_eq_height_of_ge_three_quarters {t : ℝ} (ht : 3 / 4 ≤ t) : tubeS0 t = tubeHeight := by
  have hsplit : ∫ u in (0 : ℝ)..t, Real.sin (tubeAngle u) =
      (∫ u in (0 : ℝ)..1, Real.sin (tubeAngle u)) + ∫ u in (1 : ℝ)..t, Real.sin (tubeAngle u) := by
    symm
    exact intervalIntegral.integral_add_adjacent_intervals
      ((Real.continuous_sin.comp contDiff_tubeAngle.continuous).intervalIntegrable (μ := MeasureTheory.volume) 0 1)
      ((Real.continuous_sin.comp contDiff_tubeAngle.continuous).intervalIntegrable (μ := MeasureTheory.volume) 1 t)
  have hcongr : ∫ u in (1 : ℝ)..t, Real.sin (tubeAngle u) = ∫ _ in (1 : ℝ)..t, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hu34 : 3 / 4 ≤ u := by
      rcases Set.mem_uIcc.mp hu with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith only [h, ht]
    rw [tubeAngle_eq_pi hu34, Real.sin_pi]
  change ∫ u in (0 : ℝ)..t, Real.sin (tubeAngle u) = ∫ u in (0 : ℝ)..1, Real.sin (tubeAngle u)
  rw [hsplit, hcongr, intervalIntegral.integral_zero, add_zero]

lemma tubeR0_symm (t : ℝ) : tubeR0 (1 - t) = tubeR0 t := by
  have hconst := is_const_of_deriv_eq_zero
    (f := fun x => tubeR0 (1 - x) - tubeR0 x)
    (fun s => (((hasDerivAt_tubeR0 (1 - s)).comp s ((hasDerivAt_const s 1).sub (hasDerivAt_id s))).sub
      (hasDerivAt_tubeR0 s)).differentiableAt)
    (fun s => by
      have h1 : HasDerivAt (fun x => tubeR0 (1 - x)) ((-Real.cos (tubeAngle (1 - s))) * (0 - 1)) s :=
        (hasDerivAt_tubeR0 (1 - s)).comp s ((hasDerivAt_const s 1).sub (hasDerivAt_id s))
      have h2 : HasDerivAt (fun x => tubeR0 (1 - x) - tubeR0 x)
          ((-Real.cos (tubeAngle (1 - s))) * (0 - 1) - (-Real.cos (tubeAngle s))) s :=
        h1.sub (hasDerivAt_tubeR0 s)
      rw [h2.deriv, tubeAngle_symm, Real.cos_pi_sub]; ring)
  have h0 := hconst t 0
  simp only [sub_zero, tubeR0_one, tubeR0_zero] at h0
  linarith only [h0]

lemma tubeR0_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    -(1 / 2 : ℝ) ≤ tubeR0 t ∧ tubeR0 t ≤ 0 := by
  have hhalf_ge : ∀ s, 0 ≤ s → s ≤ 1 / 2 → -(1 / 2 : ℝ) ≤ tubeR0 s ∧ tubeR0 s ≤ 0 := by
    intro s hs0 hs12
    have hcos_nn : ∀ u ∈ Set.Icc (0 : ℝ) s, 0 ≤ Real.cos (tubeAngle u) := by
      intro u hu
      have hu12 : u ≤ 1 / 2 := hu.2.trans hs12
      have hle : tubeAngle u ≤ Real.pi / 2 := by
        have hm := tubeAngle_mono hu12
        have hmid : tubeAngle (1 / 2) = Real.pi / 2 := by
          have := tubeAngle_symm (1 / 2); norm_num at this; linarith only [this]
        linarith only [hm, hmid]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith only [(tubeAngle_bounds u).1, Real.pi_pos], hle⟩
    have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..s, Real.cos (tubeAngle u) :=
      intervalIntegral.integral_nonneg hs0 hcos_nn
    have hint_le : ∫ u in (0 : ℝ)..s, Real.cos (tubeAngle u) ≤ s := by
      have hcont := (Real.continuous_cos.comp contDiff_tubeAngle.continuous).intervalIntegrable
        (μ := MeasureTheory.volume) 0 s
      have hle := intervalIntegral.integral_mono_on hs0 hcont
        (intervalIntegrable_const (μ := MeasureTheory.volume))
        (fun u _ => Real.cos_le_one (tubeAngle u))
      simpa using hle
    unfold tubeR0; constructor <;> linarith only [hint_nn, hint_le, hs12]
  by_cases hs : t ≤ 1 / 2
  · exact hhalf_ge t ht0 hs
  · rw [← tubeR0_symm t]
    exact hhalf_ge (1 - t) (by linarith only [ht1]) (by linarith only [hs])

lemma tubeS0_mono : Monotone tubeS0 :=
  monotone_of_deriv_nonneg (fun t => (hasDerivAt_tubeS0 t).differentiableAt)
    (fun t => by rw [(hasDerivAt_tubeS0 t).deriv]; exact sin_tubeAngle_nonneg t)

lemma tubeS0_strictMonoOn_mid : StrictMonoOn tubeS0 (Set.Icc (1 / 4 : ℝ) (3 / 4)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_tubeS0.continuous.continuousOn fun t ht => ?_
  rw [interior_Icc] at ht
  rw [(hasDerivAt_tubeS0 t).deriv]
  exact sin_tubeAngle_pos ht.1 ht.2

lemma tubeS0_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ tubeS0 t ∧ tubeS0 t ≤ tubeHeight :=
  ⟨tubeS0_zero ▸ tubeS0_mono ht0, tubeS0_mono ht1⟩

/-- The unit-speed `C^∞` C-curve `t ↦ (tubeR0 t, tubeS0 t)` is injective on `[0, 1]`. -/
lemma tubeCurve_injOn : Set.InjOn (fun t : ℝ => (tubeR0 t, tubeS0 t)) (Set.Icc (0 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ hEq
  have hR : tubeR0 t₁ = tubeR0 t₂ := congrArg Prod.fst hEq
  have hS : tubeS0 t₁ = tubeS0 t₂ := congrArg Prod.snd hEq
  have hmid_gt0 : ∀ t, 1 / 4 < t → t ≤ 1 → 0 < tubeS0 t := fun t h1 h2 => by
    have hlt : tubeS0 (1 / 4) < tubeS0 (min t (3 / 4)) :=
      tubeS0_strictMonoOn_mid ⟨by norm_num, by norm_num⟩
        ⟨by linarith only [min_le_right t (3 / 4), lt_min h1 (by norm_num : (1 / 4 : ℝ) < 3 / 4)],
         min_le_right _ _⟩
        (lt_min h1 (by norm_num))
    rw [tubeS0_eq_zero_of_le_quarter le_rfl] at hlt
    exact lt_of_lt_of_le hlt (tubeS0_mono (min_le_left _ _))
  have hmid_ltH : ∀ t, 0 ≤ t → t < 3 / 4 → tubeS0 t < tubeHeight := fun t h1 h2 => by
    have hlt : tubeS0 (max t (1 / 4)) < tubeS0 (3 / 4) :=
      tubeS0_strictMonoOn_mid
        ⟨le_max_right _ _, max_le h2.le (by norm_num)⟩
        ⟨by norm_num, by norm_num⟩
        (max_lt h2 (by norm_num))
    rw [tubeS0_eq_height_of_ge_three_quarters le_rfl] at hlt
    exact lt_of_le_of_lt (tubeS0_mono (le_max_left _ _)) hlt
  by_cases ha1 : t₁ ≤ 1 / 4
  · have hS1 : tubeS0 t₁ = 0 := tubeS0_eq_zero_of_le_quarter ha1
    have ha2 : t₂ ≤ 1 / 4 := by
      by_contra h; push Not at h
      linarith only [hS, hS1, hmid_gt0 t₂ h ht₂.2]
    rw [tubeR0_eq_neg_of_le_quarter ha1, tubeR0_eq_neg_of_le_quarter ha2] at hR
    linarith only [hR]
  · push Not at ha1
    by_cases hb1 : 3 / 4 ≤ t₁
    · have hS1 : tubeS0 t₁ = tubeHeight := tubeS0_eq_height_of_ge_three_quarters hb1
      have hb2 : 3 / 4 ≤ t₂ := by
        by_contra h; push Not at h
        linarith only [hS, hS1, hmid_ltH t₂ ht₂.1 h]
      rw [tubeR0_eq_sub_one_of_ge_three_quarters hb1, tubeR0_eq_sub_one_of_ge_three_quarters hb2] at hR
      linarith only [hR]
    · push Not at hb1
      have ha2 : 1 / 4 < t₂ := by
        by_contra h; push Not at h
        linarith only [hS, tubeS0_eq_zero_of_le_quarter h, hmid_gt0 t₁ ha1 ht₁.2]
      have hb2 : t₂ < 3 / 4 := by
        by_contra h; push Not at h
        linarith only [hS, tubeS0_eq_height_of_ge_three_quarters h, hmid_ltH t₁ ht₁.1 hb1]
      exact tubeS0_strictMonoOn_mid.injOn ⟨ha1.le, hb1.le⟩ ⟨ha2.le, hb2.le⟩ hS

/-- Unit-speed 2D Frenet tubular neighborhood map `(t, w) ↦ (tubeR0 t + w * sin ψ, tubeS0 t + w * cos ψ)`. -/
def tubeFrenet2D (t w : ℝ) : ℝ × ℝ :=
  (tubeR0 t + w * Real.sin (tubeAngle t), tubeS0 t + w * Real.cos (tubeAngle t))

/-- Universal Frenet tubular width `w_max > 0` on which `tubeFrenet2D` is globally injective on
`[0, 1] × [-w_max, w_max]` AND satisfies `|w * deriv tubeAngle t| ≤ 1/2` everywhere! -/
theorem exists_tubeFrenet2D_width :
    ∃ w_max : ℝ, 0 < w_max ∧ w_max ≤ 1 / 8 ∧
      (∀ t w : ℝ, |w| ≤ w_max → |w * deriv tubeAngle t| ≤ 1 / 2) ∧
      Set.InjOn (Function.uncurry tubeFrenet2D)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-w_max) w_max) := by
  obtain ⟨M, hM0, hM⟩ := deriv_tubeAngle_bound
  let δ₀ : ℝ := Real.pi / (4 * M)
  have hδ₀_pos : 0 < δ₀ := by positivity
  -- Compactness lower bound on `‖γ(t₁) - γ(t₂)‖` for `|t₁ - t₂| ≥ δ₀`:
  let K_far : Set (ℝ × ℝ) :=
    (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∩ {p : ℝ × ℝ | δ₀ ≤ |p.1 - p.2|}
  have hKfar_cpt : IsCompact K_far :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_const (continuous_fst.sub continuous_snd).abs)
  let dFun : ℝ × ℝ → ℝ := fun p =>
    Real.sqrt ((tubeR0 p.1 - tubeR0 p.2) ^ 2 + (tubeS0 p.1 - tubeS0 p.2) ^ 2)
  have hdFun_cont : Continuous dFun :=
    ((((contDiff_tubeR0.continuous.comp continuous_fst).sub
        (contDiff_tubeR0.continuous.comp continuous_snd)).pow 2).add
      (((contDiff_tubeS0.continuous.comp continuous_fst).sub
        (contDiff_tubeS0.continuous.comp continuous_snd)).pow 2)).sqrt
  have hd_min_ex : ∃ d_min : ℝ, 0 < d_min ∧ ∀ p ∈ K_far, d_min ≤ dFun p := by
    by_cases hne : K_far.Nonempty
    · obtain ⟨p₀, hp₀K, hp₀_min⟩ := hKfar_cpt.exists_isMinOn hne hdFun_cont.continuousOn
      have hp₀_ne : p₀.1 ≠ p₀.2 := by
        intro hEq
        have h1 : δ₀ ≤ |p₀.1 - p₀.2| := hp₀K.2
        rw [hEq, sub_self, abs_zero] at h1
        linarith only [h1, hδ₀_pos]
      have hd_pos : 0 < dFun p₀ := by
        dsimp only [dFun]
        apply Real.sqrt_pos.mpr
        by_contra hle; push Not at hle
        have h1 : tubeR0 p₀.1 = tubeR0 p₀.2 := by
          have : (tubeR0 p₀.1 - tubeR0 p₀.2) ^ 2 ≤ 0 := by nlinarith only [hle, sq_nonneg (tubeS0 p₀.1 - tubeS0 p₀.2)]
          nlinarith only [this, sq_nonneg (tubeR0 p₀.1 - tubeR0 p₀.2)]
        have h2 : tubeS0 p₀.1 = tubeS0 p₀.2 := by
          have : (tubeS0 p₀.1 - tubeS0 p₀.2) ^ 2 ≤ 0 := by nlinarith only [hle, sq_nonneg (tubeR0 p₀.1 - tubeR0 p₀.2)]
          nlinarith only [this, sq_nonneg (tubeS0 p₀.1 - tubeS0 p₀.2)]
        exact hp₀_ne (tubeCurve_injOn hp₀K.1.1 hp₀K.1.2 (Prod.ext h1 h2))
      exact ⟨dFun p₀, hd_pos, fun p hp => hp₀_min hp⟩
    · exact ⟨1, zero_lt_one, fun p hp => False.elim (hne ⟨p, hp⟩)⟩
  obtain ⟨d_min, hdmin_pos, hdmin⟩ := hd_min_ex
  let w_max : ℝ := min (1 / 8) (min (1 / (4 * M)) (d_min / 3))
  have hw_pos : 0 < w_max := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hw_le8 : w_max ≤ 1 / 8 := min_le_left _ _
  have hw_leM : w_max ≤ 1 / (4 * M) := (min_le_right _ _).trans (min_le_left _ _)
  have hw_led : w_max ≤ d_min / 3 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨w_max, hw_pos, hw_le8, ?_, ?_⟩
  · intro t w hw
    rw [abs_mul]
    have h1 := hM t
    have h2 : |w| ≤ 1 / (4 * M) := hw.trans hw_leM
    calc |w| * |deriv tubeAngle t| ≤ (1 / (4 * M)) * M :=
          mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
      _ = 1 / 4 := by field_simp [hM0.ne']
      _ ≤ 1 / 2 := by norm_num
  · rintro ⟨t₁, w₁⟩ ⟨ht₁, hw₁⟩ ⟨t₂, w₂⟩ ⟨ht₂, hw₂⟩ hEq
    have hR : tubeR0 t₁ + w₁ * Real.sin (tubeAngle t₁) = tubeR0 t₂ + w₂ * Real.sin (tubeAngle t₂) :=
      congrArg Prod.fst hEq
    have hS : tubeS0 t₁ + w₁ * Real.cos (tubeAngle t₁) = tubeS0 t₂ + w₂ * Real.cos (tubeAngle t₂) :=
      congrArg Prod.snd hEq
    have hw₁a : |w₁| ≤ w_max := abs_le.mpr hw₁
    have hw₂a : |w₂| ≤ w_max := abs_le.mpr hw₂
    have ht_eq : t₁ = t₂ := by
      by_contra hne
      by_cases hfar : δ₀ ≤ |t₁ - t₂|
      · have hd := hdmin (t₁, t₂) ⟨⟨ht₁, ht₂⟩, hfar⟩
        have hdiffR : tubeR0 t₁ - tubeR0 t₂ = w₂ * Real.sin (tubeAngle t₂) - w₁ * Real.sin (tubeAngle t₁) := by
          linarith only [hR]
        have hdiffS : tubeS0 t₁ - tubeS0 t₂ = w₂ * Real.cos (tubeAngle t₂) - w₁ * Real.cos (tubeAngle t₁) := by
          linarith only [hS]
        have hsq : (tubeR0 t₁ - tubeR0 t₂) ^ 2 + (tubeS0 t₁ - tubeS0 t₂) ^ 2 ≤ (|w₁| + |w₂|) ^ 2 := by
          rw [hdiffR, hdiffS]
          have hsc1 := Real.sin_sq_add_cos_sq (tubeAngle t₁)
          have hsc2 := Real.sin_sq_add_cos_sq (tubeAngle t₂)
          have hcos := Real.cos_sub (tubeAngle t₂) (tubeAngle t₁)
          have hcos_ge : -1 ≤ Real.cos (tubeAngle t₂ - tubeAngle t₁) := Real.neg_one_le_cos _
          have hcs : -(2 * |w₁| * |w₂|) ≤ 2 * w₁ * w₂ * Real.cos (tubeAngle t₂ - tubeAngle t₁) := by
            have hab : |2 * w₁ * w₂ * Real.cos (tubeAngle t₂ - tubeAngle t₁)| ≤ 2 * |w₁| * |w₂| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              have hc1 := Real.abs_cos_le_one (tubeAngle t₂ - tubeAngle t₁)
              exact mul_le_of_le_one_right (by positivity) hc1
            linarith only [(abs_le.mp hab).1]
          have hexp : (w₂ * Real.sin (tubeAngle t₂) - w₁ * Real.sin (tubeAngle t₁)) ^ 2 +
              (w₂ * Real.cos (tubeAngle t₂) - w₁ * Real.cos (tubeAngle t₁)) ^ 2 =
              w₂ ^ 2 * (Real.sin (tubeAngle t₂) ^ 2 + Real.cos (tubeAngle t₂) ^ 2) +
              w₁ ^ 2 * (Real.sin (tubeAngle t₁) ^ 2 + Real.cos (tubeAngle t₁) ^ 2) -
              2 * w₁ * w₂ * (Real.cos (tubeAngle t₂) * Real.cos (tubeAngle t₁) +
                Real.sin (tubeAngle t₂) * Real.sin (tubeAngle t₁)) := by ring
          rw [hexp, hsc1, hsc2, ← hcos, mul_one, mul_one]
          have hwsq1 : w₁ ^ 2 = |w₁| ^ 2 := (sq_abs w₁).symm
          have hwsq2 : w₂ ^ 2 = |w₂| ^ 2 := (sq_abs w₂).symm
          nlinarith only [hcs, hwsq1, hwsq2]
        have hd_le : dFun (t₁, t₂) ≤ |w₁| + |w₂| := by
          dsimp only [dFun]
          exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
        linarith only [hd, hd_le, hw₁a, hw₂a, hw_led, hdmin_pos]
      · push Not at hfar
        -- Project onto `T(t₁) = (-cos ψ₁, sin ψ₁)`!
        let g : ℝ → ℝ := fun s =>
          -(Real.cos (tubeAngle t₁)) * tubeR0 s + Real.sin (tubeAngle t₁) * tubeS0 s
        have hg_deriv : ∀ s : ℝ, HasDerivAt g (Real.cos (tubeAngle s - tubeAngle t₁)) s := fun s => by
          have h1 := ((hasDerivAt_tubeR0 s).const_mul (-Real.cos (tubeAngle t₁))).add
            ((hasDerivAt_tubeS0 s).const_mul (Real.sin (tubeAngle t₁)))
          refine h1.congr_deriv ?_
          rw [Real.cos_sub]; ring
        -- Mean Value Theorem for `tubeAngle`: `|tubeAngle s - tubeAngle t₁| ≤ M * |s - t₁|`.
        have hψ_lip : ∀ s : ℝ, |tubeAngle s - tubeAngle t₁| ≤ M * |s - t₁| := fun s => by
          have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
            (f := tubeAngle) (s := Set.univ) (C := M)
            (fun x _ => (contDiff_tubeAngle.differentiable (by simp) x))
            (fun x _ => by simpa [Real.norm_eq_abs] using hM x)
            convex_univ (mem_univ t₁) (mem_univ s)
          simpa [Real.norm_eq_abs] using hmv
        -- On the segment between `t₁` and `t₂`, `|tubeAngle s - tubeAngle t₁| ≤ π / 4`, so `cos ≥ 1 / 2`!
        have hg_lower : (1 / 2 : ℝ) * |t₂ - t₁| ≤ |g t₂ - g t₁| := by
          have hstep : ∀ a b : ℝ, a ≤ b → (∀ s ∈ Set.Icc a b, (1 / 2 : ℝ) ≤ deriv g s) →
              (1 / 2 : ℝ) * (b - a) ≤ g b - g a := fun a b hab hge => by
            have hmono : MonotoneOn (fun s => g s - (1 / 2 : ℝ) * s) (Set.Icc a b) := by
              refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
                (Continuous.continuousOn (by
                  exact ((continuous_const.mul contDiff_tubeR0.continuous).add
                    (continuous_const.mul contDiff_tubeS0.continuous)).sub (continuous_const.mul continuous_id)))
                (fun s _ => ((hg_deriv s).sub ((hasDerivAt_id s).const_mul (1 / 2 : ℝ))).differentiableAt.differentiableWithinAt)
                (fun s hs => ?_)
              have hs_icc : s ∈ Set.Icc a b := interior_subset hs
              have hder : HasDerivAt (fun x => g x - (1 / 2 : ℝ) * x) (deriv g s - 1 / 2) s := by
                have h := (hg_deriv s).sub ((hasDerivAt_id s).const_mul (1 / 2 : ℝ))
                rw [mul_one, ← (hg_deriv s).deriv] at h; exact h
              rw [hder.deriv]; linarith only [hge s hs_icc]
            have := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
            linarith only [this]
          have hcos_ge : ∀ s : ℝ, |s - t₁| ≤ |t₂ - t₁| → (1 / 2 : ℝ) ≤ deriv g s := fun s hs => by
            rw [(hg_deriv s).deriv]
            have h1 : |tubeAngle s - tubeAngle t₁| ≤ Real.pi / 4 := by
              have h2 := hψ_lip s
              have h3 : |t₂ - t₁| < δ₀ := by rwa [abs_sub_comm]
              have h4 : M * |s - t₁| ≤ M * δ₀ := mul_le_mul_of_nonneg_left (hs.trans h3.le) hM0.le
              have h5 : M * δ₀ = Real.pi / 4 := by dsimp only [δ₀]; field_simp [hM0.ne']
              linarith only [h2, h4, h5]
            have hcos_pi3 : (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
            rw [hcos_pi3, ← Real.cos_abs (tubeAngle s - tubeAngle t₁)]
            exact Real.strictAntiOn_cos.antitoneOn
              ⟨abs_nonneg _, (h1.trans (by linarith only [Real.pi_pos]))⟩
              ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
              (h1.trans (by linarith only [Real.pi_pos]))
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 := hstep t₁ t₂ hlt.le fun s hs => hcos_ge s (by
              rw [abs_of_nonneg (by linarith only [hs.1]), abs_of_pos (by linarith only [hlt])]; linarith only [hs.2])
            rw [abs_of_pos (by linarith only [hlt])]
            exact h1.trans (le_abs_self _)
          · have h1 := hstep t₂ t₁ hgt.le fun s hs => hcos_ge s (by
              rw [abs_of_nonpos (by linarith only [hs.2]), abs_of_neg (by linarith only [hgt])]; linarith only [hs.1])
            rw [abs_of_neg (by linarith only [hgt]), abs_sub_comm]
            exact (by linarith only [h1] : (1 / 2 : ℝ) * -(t₂ - t₁) ≤ g t₁ - g t₂).trans (le_abs_self _)
        -- On the other hand, from `hR` and `hS`, `g t₂ - g t₁ = w₂ * sin(ψ(t₂) - ψ(t₁))`!
        have hg_eq : g t₂ - g t₁ = w₂ * Real.sin (tubeAngle t₂ - tubeAngle t₁) := by
          dsimp only [g]
          have hsub1 : tubeR0 t₂ - tubeR0 t₁ = w₁ * Real.sin (tubeAngle t₁) - w₂ * Real.sin (tubeAngle t₂) := by
            linarith only [hR]
          have hsub2 : tubeS0 t₂ - tubeS0 t₁ = w₁ * Real.cos (tubeAngle t₁) - w₂ * Real.cos (tubeAngle t₂) := by
            linarith only [hS]
          have hcalc : -(Real.cos (tubeAngle t₁)) * tubeR0 t₂ + Real.sin (tubeAngle t₁) * tubeS0 t₂ -
              (-(Real.cos (tubeAngle t₁)) * tubeR0 t₁ + Real.sin (tubeAngle t₁) * tubeS0 t₁) =
              -(Real.cos (tubeAngle t₁)) * (tubeR0 t₂ - tubeR0 t₁) +
                Real.sin (tubeAngle t₁) * (tubeS0 t₂ - tubeS0 t₁) := by ring
          rw [hcalc, hsub1, hsub2, Real.sin_sub]; ring
        have hg_upper : |g t₂ - g t₁| ≤ (1 / 4 : ℝ) * |t₂ - t₁| := by
          rw [hg_eq, abs_mul]
          have hsin : |Real.sin (tubeAngle t₂ - tubeAngle t₁)| ≤ |tubeAngle t₂ - tubeAngle t₁| :=
            Real.abs_sin_le_abs
          have hlip := hψ_lip t₂
          have hw2M : |w₂| ≤ 1 / (4 * M) := hw₂a.trans hw_leM
          calc |w₂| * |Real.sin (tubeAngle t₂ - tubeAngle t₁)|
              ≤ (1 / (4 * M)) * (M * |t₂ - t₁|) :=
                mul_le_mul hw2M (hsin.trans hlip) (abs_nonneg _) (by positivity)
            _ = (1 / 4 : ℝ) * |t₂ - t₁| := by field_simp [hM0.ne']
        have hpos_dt : 0 < |t₂ - t₁| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
        linarith only [hg_lower, hg_upper, hpos_dt]
    subst ht_eq
    have hw_eq : w₁ = w₂ := by
      have h1 : (w₁ - w₂) * Real.sin (tubeAngle t₁) = 0 := by linarith only [hR]
      have h2 : (w₁ - w₂) * Real.cos (tubeAngle t₁) = 0 := by linarith only [hS]
      have hsq : (w₁ - w₂) ^ 2 * (Real.sin (tubeAngle t₁) ^ 2 + Real.cos (tubeAngle t₁) ^ 2) = 0 := by
        nlinarith only [h1, h2]
      rw [Real.sin_sq_add_cos_sq, mul_one] at hsq
      nlinarith only [hsq]
    exact Prod.ext rfl hw_eq

/-- Universal positive Frenet tube width `tubeMaxWidth ∈ (0, 1/8]`. -/
def tubeMaxWidth : ℝ := exists_tubeFrenet2D_width.choose

lemma tubeMaxWidth_pos : 0 < tubeMaxWidth := exists_tubeFrenet2D_width.choose_spec.1
lemma tubeMaxWidth_le : tubeMaxWidth ≤ 1 / 8 := exists_tubeFrenet2D_width.choose_spec.2.1
lemma tubeMaxWidth_curv (t w : ℝ) (hw : |w| ≤ tubeMaxWidth) :
    |w * deriv tubeAngle t| ≤ 1 / 2 := exists_tubeFrenet2D_width.choose_spec.2.2.1 t w hw
lemma tubeFrenet2D_injOn :
    Set.InjOn (Function.uncurry tubeFrenet2D)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-tubeMaxWidth) tubeMaxWidth) :=
  exists_tubeFrenet2D_width.choose_spec.2.2.2

/-- **Explicit Smooth 4D C-Curve Revolution Tube (`tubeNeck4D R_end L wScale`)**:
Maps the 4D annulus `{1/2 ≤ ‖u‖ ≤ 1} × D²` smoothly and injectively into `Euc4` with:
- `‖u‖ = 1` → `(R_end • u, (wScale * (L / tubeHeight) * v 0, wScale * (L / tubeHeight) * v 1))`
- `‖u‖ = 1/2` → `(R_end • (2 • u), (L - wScale * (L / tubeHeight) * v 0, wScale * (L / tubeHeight) * v 1))`
- `(euc4ToEuc2Prod (tubeNeck4D ... z)).1 ≠ 0` EVERYWHERE (100% disjoint from `{u = 0}`!)! -/
def tubeNeck4D (R_end L wScale : ℝ) (z : Euc4) : Euc4 :=
  let u := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  let r := ‖u‖
  let t := 2 * (1 - r)
  let lamR := R_end / 2
  let lamS := L / tubeHeight
  let rad := R_end + lamR * (tubeR0 t + wScale * v 0 * Real.sin (tubeAngle t))
  let s0 := lamS * (tubeS0 t + wScale * v 0 * Real.cos (tubeAngle t))
  let s1 := lamS * wScale * v 1
  euc2ProdToEuc4 ((rad * r⁻¹) • u, WithLp.toLp 2 ![s0, s1])

private def pairToEuc2CLM : (ℝ × ℝ) →L[ℝ] Euc2 :=
  ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap.comp
    ({ toFun := fun p => ![p.1, p.2]
       map_add' := fun a b => by ext i; fin_cases i <;> rfl
       map_smul' := fun c a => by ext i; fin_cases i <;> rfl } : (ℝ × ℝ) →ₗ[ℝ] (Fin 2 → ℝ))).toContinuousLinearMap

private lemma pairToEuc2CLM_apply (p : ℝ × ℝ) :
    pairToEuc2CLM p = (WithLp.toLp 2 ![p.1, p.2] : Euc2) := by
  ext i; fin_cases i <;> simp [pairToEuc2CLM]

lemma tubeNeck4D_contDiffOn (R_end L wScale : ℝ) :
    ContDiffOn ℝ ∞ (tubeNeck4D R_end L wScale) {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} := by
  unfold tubeNeck4D
  let U : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0}
  have hu : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) U :=
    euc4FstCLM.contDiff.contDiffOn
  have hv0 : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2 0) U :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffOn
  have hv1 : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2 1) U :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffOn
  have hr : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) U :=
    hu.norm ℝ fun z hz => hz
  have hrinv : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖⁻¹) U :=
    hr.inv fun z hz => norm_ne_zero_iff.mpr hz
  have ht : ContDiffOn ℝ ∞ (fun z : Euc4 => 2 * (1 - ‖(euc4ToEuc2Prod z).1‖)) U :=
    contDiffOn_const.mul (contDiffOn_const.sub hr)
  have hψ : ContDiffOn ℝ ∞ (fun z : Euc4 => tubeAngle (2 * (1 - ‖(euc4ToEuc2Prod z).1‖))) U :=
    contDiff_tubeAngle.comp_contDiffOn ht
  have hR0 : ContDiffOn ℝ ∞ (fun z : Euc4 => tubeR0 (2 * (1 - ‖(euc4ToEuc2Prod z).1‖))) U :=
    contDiff_tubeR0.comp_contDiffOn ht
  have hS0 : ContDiffOn ℝ ∞ (fun z : Euc4 => tubeS0 (2 * (1 - ‖(euc4ToEuc2Prod z).1‖))) U :=
    contDiff_tubeS0.comp_contDiffOn ht
  have hrad : ContDiffOn ℝ ∞ (fun z : Euc4 =>
      R_end + (R_end / 2) * (tubeR0 (2 * (1 - ‖(euc4ToEuc2Prod z).1‖)) +
        wScale * (euc4ToEuc2Prod z).2 0 * Real.sin (tubeAngle (2 * (1 - ‖(euc4ToEuc2Prod z).1‖))))) U :=
    contDiffOn_const.add (contDiffOn_const.mul
      (hR0.add ((contDiffOn_const.mul hv0).mul (Real.contDiff_sin.comp_contDiffOn hψ))))
  have hs0 : ContDiffOn ℝ ∞ (fun z : Euc4 =>
      (L / tubeHeight) * (tubeS0 (2 * (1 - ‖(euc4ToEuc2Prod z).1‖)) +
        wScale * (euc4ToEuc2Prod z).2 0 * Real.cos (tubeAngle (2 * (1 - ‖(euc4ToEuc2Prod z).1‖))))) U :=
    contDiffOn_const.mul
      (hS0.add ((contDiffOn_const.mul hv0).mul (Real.contDiff_cos.comp_contDiffOn hψ)))
  have hs1 : ContDiffOn ℝ ∞ (fun z : Euc4 => (L / tubeHeight) * wScale * (euc4ToEuc2Prod z).2 1) U :=
    contDiffOn_const.mul hv1
  have hfst : ContDiffOn ℝ ∞ (fun z : Euc4 =>
      ((R_end + (R_end / 2) * (tubeR0 (2 * (1 - ‖(euc4ToEuc2Prod z).1‖)) +
        wScale * (euc4ToEuc2Prod z).2 0 * Real.sin (tubeAngle (2 * (1 - ‖(euc4ToEuc2Prod z).1‖))))) *
        ‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod z).1) U :=
    (hrad.mul hrinv).smul hu
  have hsnd : ContDiffOn ℝ ∞ (fun z : Euc4 =>
      (WithLp.toLp 2 ![(L / tubeHeight) * (tubeS0 (2 * (1 - ‖(euc4ToEuc2Prod z).1‖)) +
          wScale * (euc4ToEuc2Prod z).2 0 * Real.cos (tubeAngle (2 * (1 - ‖(euc4ToEuc2Prod z).1‖)))),
        (L / tubeHeight) * wScale * (euc4ToEuc2Prod z).2 1] : Euc2)) U := by
    have hmk : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (WithLp.toLp 2 ![p.1, p.2] : Euc2)) := by
      have hlin : (fun p : ℝ × ℝ => (WithLp.toLp 2 ![p.1, p.2] : Euc2)) = pairToEuc2CLM := by
        funext p; exact (pairToEuc2CLM_apply p).symm
      rw [hlin]; exact pairToEuc2CLM.contDiff
    exact hmk.comp_contDiffOn (hs0.prodMk hs1)
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn (hfst.prodMk hsnd)

/-- Radial factor of `tubeNeck4D` is strictly positive (`≥ R_end / 2`) on the entire annulus! -/
lemma tubeNeck4D_rad_pos {R_end wScale : ℝ} (hR : 0 < R_end)
    (hw0 : 0 < wScale) (hw : wScale ≤ tubeMaxWidth)
    {z : Euc4} (hr1 : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖) (hr2 : ‖(euc4ToEuc2Prod z).1‖ ≤ 1)
    (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    (1 / 2 : ℝ) * R_end ≤
      R_end + (R_end / 2) * (tubeR0 (2 * (1 - ‖(euc4ToEuc2Prod z).1‖)) +
        wScale * (euc4ToEuc2Prod z).2 0 * Real.sin (tubeAngle (2 * (1 - ‖(euc4ToEuc2Prod z).1‖)))) := by
  have ht0 : 0 ≤ 2 * (1 - ‖(euc4ToEuc2Prod z).1‖) := by linarith only [hr2]
  have ht1 : 2 * (1 - ‖(euc4ToEuc2Prod z).1‖) ≤ 1 := by linarith only [hr1]
  have hR0 := (tubeR0_bounds ht0 ht1).1
  have hv0_abs : |(euc4ToEuc2Prod z).2 0| ≤ 1 := by
    have h2 : |(euc4ToEuc2Prod z).2 0| ≤ ‖(euc4ToEuc2Prod z).2‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((euc4ToEuc2Prod z).2) (0 : Fin 2)
    linarith only [h2, hv]
  have hsin_le : |Real.sin (tubeAngle (2 * (1 - ‖(euc4ToEuc2Prod z).1‖)))| ≤ 1 := Real.abs_sin_le_one _
  have hw8 : wScale ≤ 1 / 8 := hw.trans tubeMaxWidth_le
  have hterm : -(1 / 8 : ℝ) ≤ wScale * (euc4ToEuc2Prod z).2 0 *
      Real.sin (tubeAngle (2 * (1 - ‖(euc4ToEuc2Prod z).1‖))) := by
    have habs : |wScale * (euc4ToEuc2Prod z).2 0 *
        Real.sin (tubeAngle (2 * (1 - ‖(euc4ToEuc2Prod z).1‖)))| ≤ 1 / 8 := by
      rw [abs_mul, abs_mul, abs_of_pos hw0]
      have hmul1 : wScale * |(euc4ToEuc2Prod z).2 0| ≤ 1 / 8 := by nlinarith only [hw8, hw0, hv0_abs]
      exact (mul_le_of_le_one_right (by positivity) hsin_le).trans hmul1
    linarith only [(abs_le.mp habs).1]
  nlinarith only [hR, hR0, hterm]

lemma tubeNeck4D_fst_ne_zero {R_end L wScale : ℝ} (hR : 0 < R_end)
    (hw0 : 0 < wScale) (hw : wScale ≤ tubeMaxWidth)
    {z : Euc4} (hr1 : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖) (hr2 : ‖(euc4ToEuc2Prod z).1‖ ≤ 1)
    (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    (euc4ToEuc2Prod (tubeNeck4D R_end L wScale z)).1 ≠ 0 := by
  have hrad := tubeNeck4D_rad_pos hR hw0 hw hr1 hr2 hv
  have hrad_pos : 0 < R_end + (R_end / 2) * (tubeR0 (2 * (1 - ‖(euc4ToEuc2Prod z).1‖)) +
      wScale * (euc4ToEuc2Prod z).2 0 * Real.sin (tubeAngle (2 * (1 - ‖(euc4ToEuc2Prod z).1‖)))) := by
    linarith only [hrad, hR]
  have hu_ne : (euc4ToEuc2Prod z).1 ≠ 0 := norm_ne_zero_iff.mp (by linarith only [hr1])
  dsimp only [tubeNeck4D]
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  exact smul_ne_zero (mul_ne_zero hrad_pos.ne' (inv_ne_zero (norm_ne_zero_iff.mpr hu_ne))) hu_ne

/-- Exact outer seam (`‖u‖ = 1`) formula for `tubeNeck4D`: matches `(R_end • u, (L / tubeHeight) * wScale • v)`! -/
lemma tubeNeck4D_outer_seam (R_end L wScale : ℝ) {z : Euc4}
    (hr1 : ‖(euc4ToEuc2Prod z).1‖ = 1) :
    tubeNeck4D R_end L wScale z =
      euc2ProdToEuc4 (R_end • (euc4ToEuc2Prod z).1, ((L / tubeHeight) * wScale) • (euc4ToEuc2Prod z).2) := by
  dsimp only [tubeNeck4D]
  rw [hr1, sub_self, mul_zero, tubeAngle_eq_zero (by norm_num), Real.sin_zero, Real.cos_zero,
    tubeR0_zero, tubeS0_zero, inv_one, mul_one, mul_zero, add_zero, mul_zero, add_zero, zero_add, mul_one]
  apply congrArg euc2ProdToEuc4; apply Prod.ext
  · rfl
  · ext i; fin_cases i <;> simp [mul_assoc]

/-- Exact inner seam (`‖u‖ = 1/2`) formula for `tubeNeck4D`: matches
`(R_end • (2 • u), (L, 0) + (L / tubeHeight) * wScale • (-v 0, v 1))`! -/
lemma tubeNeck4D_inner_seam (R_end L wScale : ℝ) {z : Euc4}
    (hr1 : ‖(euc4ToEuc2Prod z).1‖ = 1 / 2) :
    tubeNeck4D R_end L wScale z =
      euc2ProdToEuc4 (R_end • ((2 : ℝ) • (euc4ToEuc2Prod z).1),
        WithLp.toLp 2 ![L - (L / tubeHeight) * wScale * (euc4ToEuc2Prod z).2 0,
          (L / tubeHeight) * wScale * (euc4ToEuc2Prod z).2 1]) := by
  dsimp only [tubeNeck4D]
  have ht1 : 2 * (1 - (1 / 2 : ℝ)) = 1 := by norm_num
  rw [hr1, ht1, tubeAngle_eq_pi (by norm_num), Real.sin_pi, Real.cos_pi,
    tubeR0_one, show tubeS0 1 = tubeHeight from rfl]
  have h1 : ((R_end + R_end / 2 * (0 + wScale * (euc4ToEuc2Prod z).2 0 * 0)) * (1 / 2 : ℝ)⁻¹) •
      (euc4ToEuc2Prod z).1 = R_end • (2 : ℝ) • (euc4ToEuc2Prod z).1 := by
    rw [smul_smul]; congr 1; ring
  have h2 : (WithLp.toLp 2 ![(L / tubeHeight) * (tubeHeight + wScale * (euc4ToEuc2Prod z).2 0 * -1),
      (L / tubeHeight) * wScale * (euc4ToEuc2Prod z).2 1] : Euc2) =
      WithLp.toLp 2 ![L - (L / tubeHeight) * wScale * (euc4ToEuc2Prod z).2 0,
        (L / tubeHeight) * wScale * (euc4ToEuc2Prod z).2 1] := by
    ext i; fin_cases i
    · change (L / tubeHeight) * (tubeHeight + wScale * (euc4ToEuc2Prod z).2 0 * -1) =
        L - (L / tubeHeight) * wScale * (euc4ToEuc2Prod z).2 0
      have hH : tubeHeight ≠ 0 := tubeHeight_pos.ne'
      field_simp [hH]; ring
    · simp [Matrix.cons_val_one]
  exact congrArg euc2ProdToEuc4 (Prod.ext h1 h2)

/-- **Global Injectivity of `tubeNeck4D`** on the entire 4D annulus `{1/2 ≤ ‖u‖ ≤ 1, ‖v‖ ≤ 1}`! -/
theorem tubeNeck4D_injOn {R_end L wScale : ℝ} (hR : 0 < R_end) (hL : 0 < L)
    (hw0 : 0 < wScale) (hw : wScale ≤ tubeMaxWidth) :
    Set.InjOn (tubeNeck4D R_end L wScale)
      {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
  rintro z₁ ⟨h1l, h1u, hv1⟩ z₂ ⟨h2l, h2u, hv2⟩ hEq
  have hrad1 := tubeNeck4D_rad_pos hR hw0 hw h1l h1u hv1
  have hrad2 := tubeNeck4D_rad_pos hR hw0 hw h2l h2u hv2
  set u₁ := (euc4ToEuc2Prod z₁).1
  set v₁ := (euc4ToEuc2Prod z₁).2
  set u₂ := (euc4ToEuc2Prod z₂).1
  set v₂ := (euc4ToEuc2Prod z₂).2
  set t₁ := 2 * (1 - ‖u₁‖)
  set t₂ := 2 * (1 - ‖u₂‖)
  set rad₁ := R_end + (R_end / 2) * (tubeR0 t₁ + wScale * v₁ 0 * Real.sin (tubeAngle t₁))
  set rad₂ := R_end + (R_end / 2) * (tubeR0 t₂ + wScale * v₂ 0 * Real.sin (tubeAngle t₂))
  have hrad1_pos : 0 < rad₁ := by linarith only [hrad1, hR]
  have hrad2_pos : 0 < rad₂ := by linarith only [hrad2, hR]
  have hfst : (rad₁ * ‖u₁‖⁻¹) • u₁ = (rad₂ * ‖u₂‖⁻¹) • u₂ := by
    have h := congrArg (fun w => (euc4ToEuc2Prod w).1) hEq
    simpa only [tubeNeck4D, euc4ToEuc2Prod_euc2ProdToEuc4] using h
  have hsnd := congrArg (fun w => (euc4ToEuc2Prod w).2) hEq
  simp only [tubeNeck4D, euc4ToEuc2Prod_euc2ProdToEuc4] at hsnd
  have hnorm1 : ‖(rad₁ * ‖u₁‖⁻¹) • u₁‖ = rad₁ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hrad1_pos (inv_pos.mpr (by linarith only [h1l]))),
      mul_assoc, inv_mul_cancel₀ (by linarith only [h1l] : ‖u₁‖ ≠ 0), mul_one]
  have hnorm2 : ‖(rad₂ * ‖u₂‖⁻¹) • u₂‖ = rad₂ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hrad2_pos (inv_pos.mpr (by linarith only [h2l]))),
      mul_assoc, inv_mul_cancel₀ (by linarith only [h2l] : ‖u₂‖ ≠ 0), mul_one]
  have hrad_eq : rad₁ = rad₂ := by rw [← hnorm1, ← hnorm2, hfst]
  have hθ_eq : ‖u₁‖⁻¹ • u₁ = ‖u₂‖⁻¹ • u₂ := by
    have h1 : rad₁ • (‖u₁‖⁻¹ • u₁) = rad₂ • (‖u₂‖⁻¹ • u₂) := by
      rw [smul_smul, smul_smul]; exact hfst
    rw [hrad_eq] at h1
    exact smul_right_injective Euc2 hrad2_pos.ne' h1
  have hR_eq : tubeR0 t₁ + (wScale * v₁ 0) * Real.sin (tubeAngle t₁) =
      tubeR0 t₂ + (wScale * v₂ 0) * Real.sin (tubeAngle t₂) := by
    have hsub : (R_end / 2) * (tubeR0 t₁ + wScale * v₁ 0 * Real.sin (tubeAngle t₁)) =
        (R_end / 2) * (tubeR0 t₂ + wScale * v₂ 0 * Real.sin (tubeAngle t₂)) := by
      dsimp only [rad₁, rad₂] at hrad_eq; linarith only [hrad_eq]
    have h := mul_left_cancel₀ (by positivity : R_end / 2 ≠ 0) hsub
    linarith only [h]
  have hS_eq : tubeS0 t₁ + (wScale * v₁ 0) * Real.cos (tubeAngle t₁) =
      tubeS0 t₂ + (wScale * v₂ 0) * Real.cos (tubeAngle t₂) := by
    have h0 := congrArg (fun x : Euc2 => x 0) hsnd
    simp only [Matrix.cons_val_zero] at h0
    have hlamS : L / tubeHeight ≠ 0 := div_ne_zero hL.ne' tubeHeight_pos.ne'
    have h := mul_left_cancel₀ hlamS h0
    linarith only [h]
  have hv1_eq : v₁ 1 = v₂ 1 := by
    have h1 := congrArg (fun x : Euc2 => x 1) hsnd
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    have hcoeff : (L / tubeHeight) * wScale ≠ 0 :=
      mul_ne_zero (div_ne_zero hL.ne' tubeHeight_pos.ne') hw0.ne'
    exact mul_left_cancel₀ hcoeff h1
  have hv10_le : |wScale * v₁ 0| ≤ tubeMaxWidth := by
    rw [abs_mul, abs_of_pos hw0]
    have hle1 : |v₁ 0| ≤ ‖v₁‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v₁ (0 : Fin 2)
    have hle : |v₁ 0| ≤ 1 := hle1.trans hv1
    nlinarith only [hw, hw0, hle]
  have hv20_le : |wScale * v₂ 0| ≤ tubeMaxWidth := by
    rw [abs_mul, abs_of_pos hw0]
    have hle2 : |v₂ 0| ≤ ‖v₂‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v₂ (0 : Fin 2)
    have hle : |v₂ 0| ≤ 1 := hle2.trans hv2
    nlinarith only [hw, hw0, hle]
  have hFrenet := tubeFrenet2D_injOn
    (⟨⟨by linarith only [h1u], by linarith only [h1l]⟩, abs_le.mp hv10_le⟩ :
      (t₁, wScale * v₁ 0) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-tubeMaxWidth) tubeMaxWidth)
    (⟨⟨by linarith only [h2u], by linarith only [h2l]⟩, abs_le.mp hv20_le⟩ :
      (t₂, wScale * v₂ 0) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-tubeMaxWidth) tubeMaxWidth)
    (Prod.ext hR_eq hS_eq)
  have ht_eq : t₁ = t₂ := congrArg Prod.fst hFrenet
  have hv0_eq : v₁ 0 = v₂ 0 := mul_left_cancel₀ hw0.ne' (congrArg Prod.snd hFrenet)
  have hnorm_u_eq : ‖u₁‖ = ‖u₂‖ := by dsimp only [t₁, t₂] at ht_eq; linarith only [ht_eq]
  have hu_eq : u₁ = u₂ := by
    have h1 := congrArg (‖u₁‖ • ·) hθ_eq
    rw [smul_smul, mul_inv_cancel₀ (by linarith only [h1l] : ‖u₁‖ ≠ 0), one_smul,
      hnorm_u_eq, smul_smul, mul_inv_cancel₀ (by linarith only [h2l] : ‖u₂‖ ≠ 0), one_smul] at h1
    exact h1
  have hv_eq : v₁ = v₂ := by ext i; fin_cases i; exact hv0_eq; exact hv1_eq
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
  exact congrArg euc2ProdToEuc4 (Prod.ext hu_eq hv_eq)

/-- **Bijective Differential (`Function.Bijective (fderiv ℝ (tubeNeck4D ...))`)** everywhere on
the annulus `{1/2 ≤ ‖u‖ ≤ 1, ‖v‖ ≤ 1}`! -/
theorem tubeNeck4D_bijective_fderiv {R_end L wScale : ℝ} (hR : 0 < R_end) (hL : 0 < L)
    (hw0 : 0 < wScale) (hw : wScale ≤ tubeMaxWidth)
    {z : Euc4} (hr1 : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖) (hr2 : ‖(euc4ToEuc2Prod z).1‖ ≤ 1)
    (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    Function.Bijective (fderiv ℝ (tubeNeck4D R_end L wScale) z) := by
  -- Prove injectivity of `fderiv ℝ (tubeNeck4D ...) z` by computing directional derivatives along
  -- the orthogonal basis `e_r = (θ, 0)`, `e_θ = (θ^⊥, 0)`, `e_2 = (0, e_0)`, `e_3 = (0, e_1)`!
  set u := (euc4ToEuc2Prod z).1
  set v := (euc4ToEuc2Prod z).2
  set r := ‖u‖
  have hr_pos : 0 < r := by linarith only [hr1]
  set θ : Euc2 := r⁻¹ • u
  have hθ_norm : ‖θ‖ = 1 := by
    dsimp only [θ]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos, inv_mul_cancel₀ hr_pos.ne']
  set θp : Euc2 := WithLp.toLp 2 ![-(θ 1), θ 0]
  have hθ_orth : θ 0 * θp 0 + θ 1 * θp 1 = 0 := by simp [θp]; ring
  have hθ_sq : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq θ
    rw [Fin.sum_univ_two, hθ_norm] at h
    simp only [Real.norm_eq_abs, sq_abs, one_pow] at h
    linarith only [h]
  set t := 2 * (1 - r)
  set ψ := tubeAngle t
  set lamR := R_end / 2
  set lamS := L / tubeHeight
  set w := wScale * v 0
  set rad := R_end + lamR * (tubeR0 t + w * Real.sin ψ)
  have hrad_pos : 0 < rad := by
    have h := tubeNeck4D_rad_pos hR hw0 hw hr1 hr2 hv
    dsimp only [rad, lamR, t, ψ, w]
    linarith only [h, hR]
  have hw_le : |w| ≤ tubeMaxWidth := by
    dsimp only [w]; rw [abs_mul, abs_of_pos hw0]
    have hle0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (0 : Fin 2)
    have hle : |v 0| ≤ 1 := hle0.trans hv
    nlinarith only [hw, hw0, hle]
  have hcurv : 1 / 2 ≤ 1 - w * deriv tubeAngle t := by
    have := (abs_le.mp (tubeMaxWidth_curv t w hw_le)).2
    linarith only [this]
  have hU_open : IsOpen {x : Euc4 | (euc4ToEuc2Prod x).1 ≠ 0} :=
    isOpen_ne.preimage euc4FstCLM.continuous
  have hz_U : z ∈ {x : Euc4 | (euc4ToEuc2Prod x).1 ≠ 0} := norm_ne_zero_iff.mp hr_pos.ne'
  have hdiff : DifferentiableAt ℝ (tubeNeck4D R_end L wScale) z :=
    ((tubeNeck4D_contDiffOn R_end L wScale).contDiffAt (hU_open.mem_nhds hz_U)).differentiableAt (by simp)
  -- Helper: compute `fderiv` along any `C^1` curve `γ` with `γ 0 = z` and `γ' 0 = ξ`.
  have hdir : ∀ (γ : ℝ → Euc4) (ξ η : Euc4), γ 0 = z → HasDerivAt γ ξ (0 : ℝ) →
      HasDerivAt (tubeNeck4D R_end L wScale ∘ γ) η (0 : ℝ) →
      fderiv ℝ (tubeNeck4D R_end L wScale) z ξ = η := fun γ ξ η hγ0 hγd hcomp => by
    have h0 : HasFDerivAt (tubeNeck4D R_end L wScale) (fderiv ℝ (tubeNeck4D R_end L wScale) z) (γ 0) := by
      rw [hγ0]; exact hdiff.hasFDerivAt
    exact (h0.comp_hasDerivAt (0 : ℝ) hγd).unique hcomp
  -- Direction 1: radial `γ₁(s) = ((r + s) • θ, v)`, `ξ₁ = (θ, 0)`.
  have hξ1 : fderiv ℝ (tubeNeck4D R_end L wScale) z (euc2ProdToEuc4 (θ, 0)) =
      euc2ProdToEuc4 ((2 * lamR * (1 - w * deriv tubeAngle t) * Real.cos ψ) • θ,
        WithLp.toLp 2 ![-(2 * lamS * (1 - w * deriv tubeAngle t) * Real.sin ψ), 0]) := by
    let γ₁ : ℝ → Euc4 := fun s => euc2ProdToEuc4 ((r + s) • θ, v)
    have hγ₁0 : γ₁ 0 = z := by
      dsimp only [γ₁, θ]; rw [add_zero, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod z
    have hγ₁d : HasDerivAt γ₁ (euc2ProdToEuc4 (θ, 0)) (0 : ℝ) := by
      have h1 : HasDerivAt (fun s : ℝ => (r + s) • θ) θ (0 : ℝ) :=
        (((hasDerivAt_const (0 : ℝ) r).add (hasDerivAt_id (0 : ℝ))).smul_const θ).congr_deriv
          (by simp)
      exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (h1.prodMk (hasDerivAt_const (0 : ℝ) v))
    refine hdir γ₁ _ _ hγ₁0 hγ₁d ?_
    have hev : (tubeNeck4D R_end L wScale ∘ γ₁) =ᶠ[𝓝 (0 : ℝ)] fun s =>
        let ts := 2 * (1 - (r + s))
        euc2ProdToEuc4
          ((R_end + lamR * (tubeR0 ts + w * Real.sin (tubeAngle ts))) • θ,
           WithLp.toLp 2 ![lamS * (tubeS0 ts + w * Real.cos (tubeAngle ts)), lamS * wScale * v 1]) := by
      filter_upwards [Ioi_mem_nhds (show -r < 0 by linarith only [hr_pos])] with s hs
      have hs' : -r < s := hs
      have hrs_pos : 0 < r + s := by linarith only [hs']
      have hnorm : ‖(r + s) • θ‖ = r + s := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrs_pos, hθ_norm, mul_one]
      change tubeNeck4D R_end L wScale (euc2ProdToEuc4 ((r + s) • θ, v)) = _
      dsimp only [tubeNeck4D]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, hnorm, smul_smul, mul_assoc, inv_mul_cancel₀ hrs_pos.ne', mul_one]
    rw [hev.hasDerivAt_iff]
    have hts : HasDerivAt (fun s : ℝ => 2 * (1 - (r + s))) (-2) (0 : ℝ) := by
      have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
        ((hasDerivAt_const (0 : ℝ) r).add (hasDerivAt_id (0 : ℝ)))).const_mul 2
      exact h.congr_deriv (by ring)
    have hψd : HasDerivAt (fun s : ℝ => tubeAngle (2 * (1 - (r + s)))) (deriv tubeAngle t * (-2)) (0 : ℝ) := by
      have h0 : 2 * (1 - (r + (0 : ℝ))) = t := by dsimp only [t]; ring
      have h1 : HasDerivAt tubeAngle (deriv tubeAngle t) (2 * (1 - (r + (0 : ℝ)))) := by
        rw [h0]; exact (contDiff_tubeAngle.differentiable (by simp) t).hasDerivAt
      change HasDerivAt (tubeAngle ∘ fun s : ℝ => 2 * (1 - (r + s))) _ (0 : ℝ)
      exact h1.comp (0 : ℝ) hts
    have hR0d : HasDerivAt (fun s : ℝ => tubeR0 (2 * (1 - (r + s)))) ((-Real.cos ψ) * (-2)) (0 : ℝ) := by
      have h0 : 2 * (1 - (r + (0 : ℝ))) = t := by dsimp only [t]; ring
      have h1 : HasDerivAt tubeR0 (-Real.cos ψ) (2 * (1 - (r + (0 : ℝ)))) := by
        rw [h0]; exact hasDerivAt_tubeR0 t
      change HasDerivAt (tubeR0 ∘ fun s : ℝ => 2 * (1 - (r + s))) _ (0 : ℝ)
      exact h1.comp (0 : ℝ) hts
    have hS0d : HasDerivAt (fun s : ℝ => tubeS0 (2 * (1 - (r + s)))) ((Real.sin ψ) * (-2)) (0 : ℝ) := by
      have h0 : 2 * (1 - (r + (0 : ℝ))) = t := by dsimp only [t]; ring
      have h1 : HasDerivAt tubeS0 (Real.sin ψ) (2 * (1 - (r + (0 : ℝ)))) := by
        rw [h0]; exact hasDerivAt_tubeS0 t
      exact h1.comp (0 : ℝ) hts
    have hsin_d : HasDerivAt (fun s : ℝ => Real.sin (tubeAngle (2 * (1 - (r + s)))))
        (Real.cos ψ * (deriv tubeAngle t * (-2))) (0 : ℝ) := by
      have h0 : tubeAngle (2 * (1 - (r + (0 : ℝ)))) = ψ := by dsimp only [ψ, t]; ring_nf
      have h1 : HasDerivAt Real.sin (Real.cos ψ) (tubeAngle (2 * (1 - (r + (0 : ℝ))))) := by
        rw [h0]; exact Real.hasDerivAt_sin ψ
      exact h1.comp (0 : ℝ) hψd
    have hcos_d : HasDerivAt (fun s : ℝ => Real.cos (tubeAngle (2 * (1 - (r + s)))))
        ((-Real.sin ψ) * (deriv tubeAngle t * (-2))) (0 : ℝ) := by
      have h0 : tubeAngle (2 * (1 - (r + (0 : ℝ)))) = ψ := by dsimp only [ψ, t]; ring_nf
      have h1 : HasDerivAt Real.cos (-Real.sin ψ) (tubeAngle (2 * (1 - (r + (0 : ℝ))))) := by
        rw [h0]; exact Real.hasDerivAt_cos ψ
      exact h1.comp (0 : ℝ) hψd
    have hrad_d : HasDerivAt (fun s : ℝ => R_end + lamR * (tubeR0 (2 * (1 - (r + s))) +
        w * Real.sin (tubeAngle (2 * (1 - (r + s))))))
        (2 * lamR * (1 - w * deriv tubeAngle t) * Real.cos ψ) (0 : ℝ) := by
      have h := (hasDerivAt_const (0 : ℝ) R_end).add ((hR0d.add (hsin_d.const_mul w)).const_mul lamR)
      exact h.congr_deriv (by ring)
    have hs0_d : HasDerivAt (fun s : ℝ => lamS * (tubeS0 (2 * (1 - (r + s))) +
        w * Real.cos (tubeAngle (2 * (1 - (r + s))))))
        (-(2 * lamS * (1 - w * deriv tubeAngle t) * Real.sin ψ)) (0 : ℝ) := by
      have h := (hS0d.add (hcos_d.const_mul w)).const_mul lamS
      exact h.congr_deriv (by ring)
    have h2d : HasDerivAt (fun s : ℝ => (WithLp.toLp 2 ![lamS * (tubeS0 (2 * (1 - (r + s))) +
        w * Real.cos (tubeAngle (2 * (1 - (r + s))))), lamS * wScale * v 1] : Euc2))
        (WithLp.toLp 2 ![-(2 * lamS * (1 - w * deriv tubeAngle t) * Real.sin ψ), 0]) (0 : ℝ) := by
      have hc := pairToEuc2CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hs0_d.prodMk (hasDerivAt_const (0 : ℝ) (lamS * wScale * v 1)))
      simpa only [Function.comp_def, pairToEuc2CLM_apply] using hc
    exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hrad_d.smul_const θ).prodMk h2d)
  -- Direction 2: tangential `γ₂(s) = (r • (cos s • θ + sin s • θp), v)`, `ξ₂ = (r • θp, 0)`.
  have hξ2 : fderiv ℝ (tubeNeck4D R_end L wScale) z (euc2ProdToEuc4 (r • θp, 0)) =
      euc2ProdToEuc4 (rad • θp, 0) := by
    let γ₂ : ℝ → Euc4 := fun s => euc2ProdToEuc4 (r • (Real.cos s • θ + Real.sin s • θp), v)
    have hγ₂0 : γ₂ 0 = z := by
      dsimp only [γ₂, θ]
      rw [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, smul_smul,
        mul_inv_cancel₀ hr_pos.ne', one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod z
    have hrot_d : HasDerivAt (fun s : ℝ => Real.cos s • θ + Real.sin s • θp) θp (0 : ℝ) := by
      have h := ((Real.hasDerivAt_cos (0 : ℝ)).smul_const θ).add
        ((Real.hasDerivAt_sin (0 : ℝ)).smul_const θp)
      exact h.congr_deriv (by simp [Real.sin_zero, Real.cos_zero])
    have hγ₂d : HasDerivAt γ₂ (euc2ProdToEuc4 (r • θp, 0)) (0 : ℝ) :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((hrot_d.const_smul r).prodMk (hasDerivAt_const (0 : ℝ) v))
    refine hdir γ₂ _ _ hγ₂0 hγ₂d ?_
    have hnorm_rot : ∀ s : ℝ, ‖r • (Real.cos s • θ + Real.sin s • θp)‖ = r := fun s => by
      have hsq : ‖Real.cos s • θ + Real.sin s • θp‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs, θp,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        have hsc := Real.sin_sq_add_cos_sq s
        nlinarith only [hθ_sq, hsc]
      have hu1 : ‖Real.cos s • θ + Real.sin s • θp‖ = 1 :=
        by nlinarith only [hsq, norm_nonneg (Real.cos s • θ + Real.sin s • θp)]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, hu1, mul_one]
    have hcomp_eq : (tubeNeck4D R_end L wScale ∘ γ₂) = fun s =>
        euc2ProdToEuc4 (rad • (Real.cos s • θ + Real.sin s • θp),
          WithLp.toLp 2 ![lamS * (tubeS0 t + w * Real.cos ψ), lamS * wScale * v 1]) := by
      funext s
      change tubeNeck4D R_end L wScale (euc2ProdToEuc4 (r • (Real.cos s • θ + Real.sin s • θp), v)) = _
      dsimp only [tubeNeck4D]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, hnorm_rot s, smul_smul, mul_assoc, inv_mul_cancel₀ hr_pos.ne', mul_one]
    rw [hcomp_eq]
    exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hrot_d.const_smul rad).prodMk (hasDerivAt_const (0 : ℝ) _))
  -- Direction 3: `γ₃(s) = (u, v + (s, 0))`, `ξ₃ = (0, (1, 0))`.
  have hξ3 : fderiv ℝ (tubeNeck4D R_end L wScale) z (euc2ProdToEuc4 (0, WithLp.toLp 2 ![(1 : ℝ), 0])) =
      euc2ProdToEuc4 ((lamR * wScale * Real.sin ψ) • θ,
        WithLp.toLp 2 ![lamS * wScale * Real.cos ψ, 0]) := by
    let e0 : Euc2 := WithLp.toLp 2 ![(1 : ℝ), 0]
    let γ₃ : ℝ → Euc4 := fun s => euc2ProdToEuc4 (u, v + s • e0)
    have hγ₃0 : γ₃ 0 = z := by
      dsimp only [γ₃]; rw [zero_smul, add_zero]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
    have hγ₃d : HasDerivAt γ₃ (euc2ProdToEuc4 (0, e0)) (0 : ℝ) := by
      have hv_d : HasDerivAt (fun s : ℝ => v + s • e0) e0 (0 : ℝ) :=
        ((hasDerivAt_const (0 : ℝ) v).add ((hasDerivAt_id (0 : ℝ)).smul_const e0)).congr_deriv
          (by simp)
      exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) u).prodMk hv_d)
    refine hdir γ₃ _ _ hγ₃0 hγ₃d ?_
    have hcomp_eq : (tubeNeck4D R_end L wScale ∘ γ₃) = fun s =>
        euc2ProdToEuc4 ((rad + s * (lamR * wScale * Real.sin ψ)) • θ,
          WithLp.toLp 2 ![lamS * (tubeS0 t + w * Real.cos ψ) + s * (lamS * wScale * Real.cos ψ),
            lamS * wScale * v 1]) := by
      funext s
      change tubeNeck4D R_end L wScale (euc2ProdToEuc4 (u, v + s • e0)) = _
      dsimp only [tubeNeck4D]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hv0s : (v + s • e0) 0 = v 0 + s := by simp [e0]
      have hv1s : (v + s • e0) 1 = v 1 := by simp [e0]
      rw [hv0s, hv1s]
      apply congrArg euc2ProdToEuc4; apply Prod.ext
      · dsimp only [θ, rad, lamR, w, ψ, t, r]; rw [smul_smul]; congr 1; ring
      · ext i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
          dsimp only [lamS, w, ψ, t, r]; ring
        · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
          dsimp only [lamS]
    rw [hcomp_eq]
    have hf1 : HasDerivAt (fun s : ℝ => (rad + s * (lamR * wScale * Real.sin ψ)) • θ)
        ((lamR * wScale * Real.sin ψ) • θ) (0 : ℝ) :=
      (((hasDerivAt_const (0 : ℝ) rad).add
        ((hasDerivAt_id (0 : ℝ)).mul_const (lamR * wScale * Real.sin ψ))).smul_const θ).congr_deriv
        (by simp)
    have hf2 : HasDerivAt (fun s : ℝ => (WithLp.toLp 2 ![lamS * (tubeS0 t + w * Real.cos ψ) +
        s * (lamS * wScale * Real.cos ψ), lamS * wScale * v 1] : Euc2))
        (WithLp.toLp 2 ![lamS * wScale * Real.cos ψ, 0]) (0 : ℝ) := by
      have h0' : HasDerivAt (fun s : ℝ => lamS * (tubeS0 t + w * Real.cos ψ) +
          s * (lamS * wScale * Real.cos ψ)) (lamS * wScale * Real.cos ψ) (0 : ℝ) :=
        ((hasDerivAt_const (0 : ℝ) _).add
          ((hasDerivAt_id (0 : ℝ)).mul_const (lamS * wScale * Real.cos ψ))).congr_deriv (by simp)
      have hc := pairToEuc2CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (h0'.prodMk (hasDerivAt_const (0 : ℝ) (lamS * wScale * v 1)))
      simpa only [Function.comp_def, pairToEuc2CLM_apply] using hc
    exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hf1.prodMk hf2)
  -- Direction 4: `γ₄(s) = (u, v + (0, s))`, `ξ₄ = (0, (0, 1))`.
  have hξ4 : fderiv ℝ (tubeNeck4D R_end L wScale) z (euc2ProdToEuc4 (0, WithLp.toLp 2 ![(0 : ℝ), 1])) =
      euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, lamS * wScale]) := by
    let e1 : Euc2 := WithLp.toLp 2 ![(0 : ℝ), 1]
    let γ₄ : ℝ → Euc4 := fun s => euc2ProdToEuc4 (u, v + s • e1)
    have hγ₄0 : γ₄ 0 = z := by
      dsimp only [γ₄]; rw [zero_smul, add_zero]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
    have hγ₄d : HasDerivAt γ₄ (euc2ProdToEuc4 (0, e1)) (0 : ℝ) := by
      have hv_d : HasDerivAt (fun s : ℝ => v + s • e1) e1 (0 : ℝ) :=
        ((hasDerivAt_const (0 : ℝ) v).add ((hasDerivAt_id (0 : ℝ)).smul_const e1)).congr_deriv
          (by simp)
      exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) u).prodMk hv_d)
    refine hdir γ₄ _ _ hγ₄0 hγ₄d ?_
    have hcomp_eq : (tubeNeck4D R_end L wScale ∘ γ₄) = fun s =>
        euc2ProdToEuc4 (rad • θ,
          WithLp.toLp 2 ![lamS * (tubeS0 t + w * Real.cos ψ), lamS * wScale * v 1 + s * (lamS * wScale)]) := by
      funext s
      change tubeNeck4D R_end L wScale (euc2ProdToEuc4 (u, v + s • e1)) = _
      dsimp only [tubeNeck4D]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hv0s : (v + s • e1) 0 = v 0 := by simp [e1]
      have hv1s : (v + s • e1) 1 = v 1 + s := by simp [e1]
      rw [hv0s, hv1s]
      apply congrArg euc2ProdToEuc4; apply Prod.ext
      · dsimp only [θ, rad, lamR, w, ψ, t, r]; rw [smul_smul]
      · ext i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
          dsimp only [lamS, w, ψ, t, r]
        · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
          dsimp only [lamS]; ring
    rw [hcomp_eq]
    have hf2 : HasDerivAt (fun s : ℝ => (WithLp.toLp 2 ![lamS * (tubeS0 t + w * Real.cos ψ),
        lamS * wScale * v 1 + s * (lamS * wScale)] : Euc2))
        (WithLp.toLp 2 ![0, lamS * wScale]) (0 : ℝ) := by
      have h1' : HasDerivAt (fun s : ℝ => lamS * wScale * v 1 + s * (lamS * wScale)) (lamS * wScale) (0 : ℝ) :=
        ((hasDerivAt_const (0 : ℝ) _).add
          ((hasDerivAt_id (0 : ℝ)).mul_const (lamS * wScale))).congr_deriv (by simp)
      have hc := pairToEuc2CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) (lamS * (tubeS0 t + w * Real.cos ψ))).prodMk h1')
      simpa only [Function.comp_def, pairToEuc2CLM_apply] using hc
    exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) (rad • θ)).prodMk hf2)
  -- Now prove `Injective (fderiv ℝ (tubeNeck4D ...) z)` by expanding any `ξ` in the orthogonal basis!
  have hinj : Function.Injective (fderiv ℝ (tubeNeck4D R_end L wScale) z) := by
    rw [injective_iff_map_eq_zero]
    intro ξ hξ0
    let a : ℝ := (euc4ToEuc2Prod ξ).1 0 * θ 0 + (euc4ToEuc2Prod ξ).1 1 * θ 1
    let b : ℝ := ((euc4ToEuc2Prod ξ).1 0 * θp 0 + (euc4ToEuc2Prod ξ).1 1 * θp 1) / r
    let c : ℝ := (euc4ToEuc2Prod ξ).2 0
    let d : ℝ := (euc4ToEuc2Prod ξ).2 1
    have hξ_eq : ξ = a • euc2ProdToEuc4 (θ, 0) + b • euc2ProdToEuc4 (r • θp, 0) +
        c • euc2ProdToEuc4 (0, WithLp.toLp 2 ![(1 : ℝ), 0]) +
        d • euc2ProdToEuc4 (0, WithLp.toLp 2 ![(0 : ℝ), 1]) := by
      ext i
      fin_cases i
      · simp only [euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc4, mkEuc2, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, a, b, θp, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero,
          PiLp.zero_apply, WithLp.ofLp_toLp, Fin.zero_eta, Fin.isValue]
        have hrne : r ≠ 0 := hr_pos.ne'
        field_simp [hrne]; linear_combination -ξ 0 * hθ_sq
      · simp only [euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc4, mkEuc2, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, a, b, θp, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero,
          PiLp.zero_apply, WithLp.ofLp_toLp, Fin.mk_one, Fin.isValue]
        have hrne : r ≠ 0 := hr_pos.ne'
        field_simp [hrne]; linear_combination -ξ 1 * hθ_sq
      · simp [euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc4, mkEuc2, c, d]
      · simp [euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc4, mkEuc2, c, d]
    rw [hξ_eq, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      hξ1, hξ2, hξ3, hξ4] at hξ0
    have hfst_apply : ∀ w : Euc4, euc4FstCLM w = (euc4ToEuc2Prod w).1 := fun _ => rfl
    have hsnd_apply : ∀ w : Euc4, euc4SndCLM w = (euc4ToEuc2Prod w).2 := fun _ => rfl
    have hf1 : a • (2 * lamR * (1 - w * deriv tubeAngle t) * Real.cos ψ) • θ +
        b • rad • θp + c • (lamR * wScale * Real.sin ψ) • θ = 0 := by
      have h := congrArg euc4FstCLM hξ0
      rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, map_zero] at h
      simp only [hfst_apply, euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero, add_zero] at h
      exact h
    have hf2 : a • (WithLp.toLp 2 ![-(2 * lamS * (1 - w * deriv tubeAngle t) * Real.sin ψ), 0] : Euc2) +
        c • (WithLp.toLp 2 ![lamS * wScale * Real.cos ψ, 0] : Euc2) +
        d • (WithLp.toLp 2 ![0, lamS * wScale] : Euc2) = 0 := by
      have h := congrArg euc4SndCLM hξ0
      rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, map_zero] at h
      simp only [hsnd_apply, euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero, add_zero] at h
      exact h
    have hrew : (a * (2 * lamR * (1 - w * deriv tubeAngle t) * Real.cos ψ) +
        c * (lamR * wScale * Real.sin ψ)) • θ + (b * rad) • θp = 0 := by
      calc _ = a • (2 * lamR * (1 - w * deriv tubeAngle t) * Real.cos ψ) • θ +
            b • rad • θp + c • (lamR * wScale * Real.sin ψ) • θ := by module
        _ = 0 := hf1
    have hdot_θ : ((a * (2 * lamR * (1 - w * deriv tubeAngle t) * Real.cos ψ) +
        c * (lamR * wScale * Real.sin ψ)) • θ + (b * rad) • θp) 0 * θ 0 +
      ((a * (2 * lamR * (1 - w * deriv tubeAngle t) * Real.cos ψ) +
        c * (lamR * wScale * Real.sin ψ)) • θ + (b * rad) • θp) 1 * θ 1 = 0 := by
      rw [hrew]; simp
    have hdot_θp : ((a * (2 * lamR * (1 - w * deriv tubeAngle t) * Real.cos ψ) +
        c * (lamR * wScale * Real.sin ψ)) • θ + (b * rad) • θp) 0 * θp 0 +
      ((a * (2 * lamR * (1 - w * deriv tubeAngle t) * Real.cos ψ) +
        c * (lamR * wScale * Real.sin ψ)) • θ + (b * rad) • θp) 1 * θp 1 = 0 := by
      rw [hrew]; simp
    have heq_rad : a * (2 * lamR * (1 - w * deriv tubeAngle t) * Real.cos ψ) +
        c * (lamR * wScale * Real.sin ψ) = 0 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hdot_θ
      linear_combination hdot_θ -
        (a * (2 * lamR * (1 - w * deriv tubeAngle t) * Real.cos ψ) +
          c * (lamR * wScale * Real.sin ψ)) * hθ_sq - (b * rad) * hθ_orth
    have heq_b : b = 0 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hdot_θp
      have hθp_sq : θp 0 ^ 2 + θp 1 ^ 2 = 1 := by simp [θp]; linarith only [hθ_sq]
      have hbr : b * rad = 0 := by
        linear_combination hdot_θp -
          (a * (2 * lamR * (1 - w * deriv tubeAngle t) * Real.cos ψ) +
            c * (lamR * wScale * Real.sin ψ)) * hθ_orth - (b * rad) * hθp_sq
      exact (mul_eq_zero.mp hbr).resolve_right hrad_pos.ne'
    have heq_s0 : a * (-(2 * lamS * (1 - w * deriv tubeAngle t) * Real.sin ψ)) +
        c * (lamS * wScale * Real.cos ψ) = 0 := by
      have h0 := congrArg (fun x : Euc2 => x 0) hf2
      simpa [Matrix.cons_val_zero] using h0
    have heq_d : d = 0 := by
      have h1 := congrArg (fun x : Euc2 => x 1) hf2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, zero_add] at h1
      exact (mul_eq_zero.mp h1).resolve_right (mul_ne_zero (div_ne_zero hL.ne' tubeHeight_pos.ne') hw0.ne')
    have heq_rad' : a * (2 * (1 - w * deriv tubeAngle t) * Real.cos ψ) + c * (wScale * Real.sin ψ) = 0 := by
      have h : lamR * (a * (2 * (1 - w * deriv tubeAngle t) * Real.cos ψ) + c * (wScale * Real.sin ψ)) = 0 := by
        linarith only [heq_rad]
      exact (mul_eq_zero.mp h).resolve_left (by positivity : lamR ≠ 0)
    have heq_s0' : -(a * (2 * (1 - w * deriv tubeAngle t) * Real.sin ψ)) + c * (wScale * Real.cos ψ) = 0 := by
      have h : lamS * (-(a * (2 * (1 - w * deriv tubeAngle t) * Real.sin ψ)) + c * (wScale * Real.cos ψ)) = 0 := by
        linarith only [heq_s0]
      exact (mul_eq_zero.mp h).resolve_left (div_ne_zero hL.ne' tubeHeight_pos.ne')
    have hsc := Real.sin_sq_add_cos_sq ψ
    have heq_a : a = 0 := by
      have hcomb : a * (2 * (1 - w * deriv tubeAngle t)) * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) = 0 := by
        linear_combination Real.cos ψ * heq_rad' - Real.sin ψ * heq_s0'
      rw [add_comm, hsc, mul_one] at hcomb
      exact (mul_eq_zero.mp hcomb).resolve_right (by linarith only [hcurv])
    have heq_c : c = 0 := by
      have hcomb : c * wScale * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) = 0 := by
        linear_combination Real.sin ψ * heq_rad' + Real.cos ψ * heq_s0'
      rw [hsc, mul_one] at hcomb
      exact (mul_eq_zero.mp hcomb).resolve_right hw0.ne'
    rw [hξ_eq, heq_a, heq_b, heq_c, heq_d]
    simp
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

end SmoothFrenetTube4D

end Poincare4DModern.Core
