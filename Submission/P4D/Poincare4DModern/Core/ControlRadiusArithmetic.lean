import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.Prop16GeometricSurgery

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Variable-Scale Control-Radius Arithmetic & Disjoint Controlled Neighborhoods
(Freedman–Quinn §§5.7–5.8, §7.6; BKKPR §§11.4, 16.2)

This module provides unconditional variable-radius control arithmetic over `HalfLine = [0, ∞)`
used throughout both the 4D Controlled Disc Embedding Theorem (Pillar 1) and the 5D Controlled
Proper h-Cobordism Theorem (Pillar 2):

1. **Inf-Convolution Slowly-Varying Control Radii (`exists_lipschitz_controlRadius`)**:
   Given ANY `ε : ControlRadius` and ANY constants `C > 0`, `L > 0`, constructs an explicit
   `L`-Lipschitz `δ : ControlRadius` via the inf-convolution
   `δ(x) = inf_{z ≥ 0} (ε(z) / C + L · |x - z|)`,
   proving `0 < δ x ≤ ε x / C` and `|δ x - δ y| ≤ L · dist x y` unconditionally!
2. **Finite-Chain & Star-Union Scale Budgeting (`exists_chain_controlRadius`)**:
   For ANY `ε : ControlRadius` and ANY chain length `N ≥ 1`, produces a slowly-varying
   `δ : ControlRadius` such that:
   - any `N`-step `< δ`-chain `p₀, ..., p_N` satisfies `dist (r p₀) (r p_N) < ε (r p₀)`
     (linear scale factor `4 * N`, zero exponential blowup!),
   - any star union `A ∪ ⋃ j, B_j` of `< δ`-diameter sets meeting `A` has `HasControlDiameter r ε`.
3. **Disjoint Controlled Compact Neighborhoods (`exists_disjoint_controlled_compact_nbhds`)**:
   For ANY locally finite, pairwise disjoint family of compact sets `A : ι → Set M` avoiding a
   closed obstacle `K` in a locally compact metrizable space `M` with proper continuous
   `r : M → HalfLine` and `HasControlDiameter r δ (A i)`, unconditionally constructs compact
   neighborhoods `N : ι → Set M` with `A i ⊆ interior (N i)`, `Disjoint (N i) K`,
   `Pairwise (Disjoint on N)`, `LocallyFinite N`, and `HasControlDiameter r ε (N i)`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter

/-! ## Part 1 — Inf-Convolution `L`-Lipschitz Control Radii -/

section LipschitzControlRadius

private def infConvArg (ε : ControlRadius) (C L : ℝ) (x z : HalfLine) : ℝ :=
  ε z / C + L * dist x z

private lemma continuous_infConvArg (ε : ControlRadius) (C L : ℝ) (x : HalfLine) :
    Continuous (infConvArg ε C L x) :=
  (ε.continuous_toFun.div_const C).add (continuous_const.mul (continuous_const.dist continuous_id))

private lemma infConvArg_pos (ε : ControlRadius) {C L : ℝ} (hC : 0 < C) (hL : 0 < L)
    (x z : HalfLine) : 0 < infConvArg ε C L x z := by
  unfold infConvArg
  have h1 : 0 < ε z / C := div_pos (ε.pos z) hC
  have h2 : 0 ≤ L * dist x z := mul_nonneg hL.le dist_nonneg
  linarith

private lemma isCompact_halfLine_Iic (R : ℝ) :
    IsCompact {z : HalfLine | z.1 ≤ R} := by
  have hImg : (Subtype.val : HalfLine → ℝ) '' {z : HalfLine | z.1 ≤ R} = Set.Icc (0 : ℝ) R := by
    ext t
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.2, hz⟩
    · rintro ⟨ht0, htR⟩
      exact ⟨⟨t, ht0⟩, htR, rfl⟩
  have hind : Topology.IsInducing (Subtype.val : HalfLine → ℝ) :=
    Topology.IsInducing.subtypeVal (t := {t : ℝ | 0 ≤ t})
  exact hind.isCompact_iff.mpr (by rw [hImg]; exact isCompact_Icc)

/-- Inf-convolution of `ε / C` with slope `L`: `x ↦ ⨅ z : HalfLine, (ε z / C + L * dist x z)`. -/
def infConvFun (ε : ControlRadius) (C L : ℝ) (x : HalfLine) : ℝ :=
  ⨅ z : HalfLine, infConvArg ε C L x z

private lemma bddBelow_infConvArg (ε : ControlRadius) {C L : ℝ} (hC : 0 < C) (hL : 0 < L)
    (x : HalfLine) : BddBelow (Set.range (infConvArg ε C L x)) :=
  ⟨0, by rintro _ ⟨z, rfl⟩; exact (infConvArg_pos ε hC hL x z).le⟩

lemma infConvFun_le (ε : ControlRadius) {C L : ℝ} (hC : 0 < C) (hL : 0 < L)
    (x z : HalfLine) : infConvFun ε C L x ≤ infConvArg ε C L x z :=
  ciInf_le (bddBelow_infConvArg ε hC hL x) z

lemma infConvFun_le_div (ε : ControlRadius) {C L : ℝ} (hC : 0 < C) (hL : 0 < L)
    (x : HalfLine) : infConvFun ε C L x ≤ ε x / C := by
  have h := infConvFun_le ε hC hL x x
  simpa [infConvArg, dist_self] using h

lemma infConvFun_pos (ε : ControlRadius) {C L : ℝ} (hC : 0 < C) (hL : 0 < L)
    (x : HalfLine) : 0 < infConvFun ε C L x := by
  let R : ℝ := x.1 + (ε x / C) / L + 1
  let K : Set HalfLine := {z : HalfLine | z.1 ≤ R}
  have hK_cpt : IsCompact K := isCompact_halfLine_Iic R
  have hxK : x ∈ K := by
    change x.1 ≤ x.1 + (ε x / C) / L + 1
    have hpos : 0 < (ε x / C) / L := div_pos (div_pos (ε.pos x) hC) hL
    linarith
  obtain ⟨z₀, hz₀K, hz₀_min⟩ :=
    hK_cpt.exists_isMinOn ⟨x, hxK⟩ (continuous_infConvArg ε C L x).continuousOn
  have hm_pos : 0 < infConvArg ε C L x z₀ := infConvArg_pos ε hC hL x z₀
  have hle : infConvArg ε C L x z₀ ≤ infConvFun ε C L x := by
    refine le_ciInf fun z => ?_
    by_cases hzK : z ∈ K
    · exact hz₀_min hzK
    · have hzR : R < z.1 := not_le.mp hzK
      have hdist : (ε x / C) / L < dist x z := by
        rw [Subtype.dist_eq, Real.dist_eq]
        have h1 : (ε x / C) / L + 1 < z.1 - x.1 := by dsimp [R] at hzR; linarith
        have h2 : z.1 - x.1 ≤ |x.1 - z.1| := by
          rw [abs_sub_comm]; exact le_abs_self _
        linarith
      have hmul : ε x / C < L * dist x z := by
        have := (div_lt_iff₀ hL).mp hdist
        linarith
      have hminx : infConvArg ε C L x z₀ ≤ infConvArg ε C L x x := hz₀_min hxK
      have hxval : infConvArg ε C L x x = ε x / C := by simp [infConvArg]
      have hposz : 0 < ε z / C := div_pos (ε.pos z) hC
      unfold infConvArg at *
      linarith
  linarith

lemma infConvFun_lipschitz (ε : ControlRadius) {C L : ℝ} (hC : 0 < C) (hL : 0 < L)
    (x y : HalfLine) : |infConvFun ε C L x - infConvFun ε C L y| ≤ L * dist x y := by
  have hbound : ∀ u v : HalfLine, infConvFun ε C L u ≤ infConvFun ε C L v + L * dist u v := by
    intro u v
    have h1 : infConvFun ε C L u - L * dist u v ≤ infConvFun ε C L v := by
      refine le_ciInf fun z => ?_
      have hle := infConvFun_le ε hC hL u z
      have htri : dist u z ≤ dist u v + dist v z := dist_triangle u v z
      unfold infConvArg at hle ⊢
      nlinarith
    linarith
  rw [abs_le]
  constructor
  · have h := hbound y x
    rw [dist_comm] at h
    linarith
  · have h := hbound x y
    linarith

lemma continuous_infConvFun (ε : ControlRadius) {C L : ℝ} (hC : 0 < C) (hL : 0 < L) :
    Continuous (infConvFun ε C L) := by
  rw [Metric.continuous_iff]
  intro x η hη
  refine ⟨η / L, div_pos hη hL, fun y hy => ?_⟩
  rw [Real.dist_eq]
  have hlip := infConvFun_lipschitz ε hC hL y x
  rw [dist_comm] at hlip
  calc |infConvFun ε C L y - infConvFun ε C L x|
      ≤ L * dist x y := hlip
    _ < L * (η / L) := mul_lt_mul_of_pos_left (by rwa [dist_comm]) hL
    _ = η := mul_div_cancel₀ η hL.ne'

/-- **Unconditional Inf-Convolution `L`-Lipschitz Control Radius**:
For ANY `ε : ControlRadius` and ANY `C > 0`, `L > 0`, constructs an `L`-Lipschitz
`δ : ControlRadius` satisfying `∀ x, δ x ≤ ε x / C` and `∀ x y, |δ x - δ y| ≤ L * dist x y`! -/
def lipschitzControlRadius (ε : ControlRadius) {C L : ℝ} (hC : 0 < C) (hL : 0 < L) :
    ControlRadius where
  toFun := infConvFun ε C L
  continuous_toFun := continuous_infConvFun ε hC hL
  pos := infConvFun_pos ε hC hL

theorem exists_lipschitz_controlRadius (ε : ControlRadius) {C L : ℝ} (hC : 0 < C) (hL : 0 < L) :
    ∃ δ : ControlRadius,
      (∀ x : HalfLine, δ x ≤ ε x / C) ∧
      (∀ x y : HalfLine, |δ x - δ y| ≤ L * dist x y) :=
  ⟨lipschitzControlRadius ε hC hL,
    fun x => infConvFun_le_div ε hC hL x,
    fun x y => infConvFun_lipschitz ε hC hL x y⟩

end LipschitzControlRadius

/-! ## Part 2 — Linear-Factor Finite-Chain & Star-Union Scale Budgeting -/

section ChainScaleBudgeting

/-- A `ControlRadius` `δ` is **chain-valid for `(ε, N)`** (`N ≥ 1`) when `4 * N * δ x ≤ ε x` and
`δ` is `(1 / (4 * N))`-Lipschitz. Every `N`-step `< δ`-chain stays strictly inside `ε`! -/
def chainControlRadius (ε : ControlRadius) (N : ℕ) (hN : 1 ≤ N) : ControlRadius :=
  lipschitzControlRadius ε (C := 4 * (N : ℝ)) (L := 1 / (4 * (N : ℝ)))
    (by positivity) (by positivity)

lemma chainControlRadius_le (ε : ControlRadius) {N : ℕ} (hN : 1 ≤ N) (x : HalfLine) :
    chainControlRadius ε N hN x ≤ ε x / (4 * (N : ℝ)) :=
  infConvFun_le_div ε (by positivity) (by positivity) x

lemma chainControlRadius_lipschitz (ε : ControlRadius) {N : ℕ} (hN : 1 ≤ N) (x y : HalfLine) :
    |chainControlRadius ε N hN x - chainControlRadius ε N hN y| ≤
      (1 / (4 * (N : ℝ))) * dist x y :=
  infConvFun_lipschitz ε (by positivity) (by positivity) x y

lemma chainControlRadius_mul_lt (ε : ControlRadius) {N : ℕ} (hN : 1 ≤ N) (x : HalfLine) :
    (2 * (N : ℝ)) * chainControlRadius ε N hN x < ε x := by
  have hle := chainControlRadius_le ε hN x
  have h4N : (0 : ℝ) < 4 * (N : ℝ) := by positivity
  have hmul : (4 * (N : ℝ)) * chainControlRadius ε N hN x ≤ ε x :=
    (le_div_iff₀' h4N).mp hle
  have hpos : 0 < (2 * (N : ℝ)) * chainControlRadius ε N hN x :=
    mul_pos (by positivity) ((chainControlRadius ε N hN).pos x)
  linarith

lemma chainControlRadius_near_le (ε : ControlRadius) {N : ℕ} (hN : 1 ≤ N)
    {x y : HalfLine} (hxy : dist x y ≤ (2 * (N : ℝ)) * chainControlRadius ε N hN x) :
    chainControlRadius ε N hN y ≤ (3 / 2 : ℝ) * chainControlRadius ε N hN x := by
  have hlip := chainControlRadius_lipschitz ε hN y x
  rw [dist_comm] at hlip
  have h4N : (0 : ℝ) < 4 * (N : ℝ) := by positivity
  have hstep : (1 / (4 * (N : ℝ))) * dist x y ≤ (1 / 2 : ℝ) * chainControlRadius ε N hN x := by
    calc (1 / (4 * (N : ℝ))) * dist x y
        ≤ (1 / (4 * (N : ℝ))) * ((2 * (N : ℝ)) * chainControlRadius ε N hN x) :=
          mul_le_mul_of_nonneg_left hxy (by positivity)
      _ = (1 / 2 : ℝ) * chainControlRadius ε N hN x := by
          field_simp [h4N.ne']
          ring
  linarith [(abs_le.mp hlip).2]

lemma chainControlRadius_step_bound (ε : ControlRadius) {N : ℕ} (hN : 1 ≤ N)
    {k : ℕ} (hk : k ≤ N) (p : Fin (k + 1) → HalfLine)
    (hstep : ∀ i : Fin k, dist (p i.castSucc) (p i.succ) <
      chainControlRadius ε N hN (p i.castSucc)) :
    dist (p 0) (p ⟨k, Nat.lt_succ_self k⟩) ≤ (2 * (k : ℝ)) * chainControlRadius ε N hN (p 0) := by
  induction k with
  | zero =>
    simp [dist_self]
  | succ m ih =>
    have hm : m ≤ N := Nat.le_of_succ_le hk
    let p' : Fin (m + 1) → HalfLine := fun i => p i.castSucc
    have hp'_step : ∀ i : Fin m, dist (p' i.castSucc) (p' i.succ) <
        chainControlRadius ε N hN (p' i.castSucc) := fun i => hstep i.castSucc
    have hprev : dist (p 0) (p ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩) ≤
        (2 * (m : ℝ)) * chainControlRadius ε N hN (p 0) := ih hm p' hp'_step
    have hle2N : dist (p 0) (p ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩) ≤
        (2 * (N : ℝ)) * chainControlRadius ε N hN (p 0) := by
      have hmN : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hm
      nlinarith [(chainControlRadius ε N hN).pos (p 0)]
    have hδm : chainControlRadius ε N hN (p ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩) ≤
        (3 / 2 : ℝ) * chainControlRadius ε N hN (p 0) :=
      chainControlRadius_near_le ε hN hle2N
    have hlast : dist (p ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩)
        (p ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) <
        chainControlRadius ε N hN (p ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩) :=
      hstep ⟨m, Nat.lt_succ_self m⟩
    have htri := dist_triangle (p 0)
      (p ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩)
      (p ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)
    push_cast
    linarith [(chainControlRadius ε N hN).pos (p 0)]

/-- **Finite-Chain Control Diameter Theorem**:
If any two points `x, y ∈ S` are joined by an `N`-step chain of `< chainControlRadius ε N hN` hops,
then `HasControlDiameter r ε S`! -/
theorem hasControlDiameter_of_chain {M : Type*} {r : M → HalfLine}
    {ε : ControlRadius} {N : ℕ} (hN : 1 ≤ N) {S : Set M}
    (hchain : ∀ x ∈ S, ∀ y ∈ S, ∃ p : Fin (N + 1) → M,
      p 0 = x ∧ p ⟨N, Nat.lt_succ_self N⟩ = y ∧
      ∀ i : Fin N, dist (r (p i.castSucc)) (r (p i.succ)) <
        chainControlRadius ε N hN (r (p i.castSucc))) :
    HasControlDiameter r ε S := by
  intro x hx y hy
  obtain ⟨p, hp0, hpN, hstep⟩ := hchain x hx y hy
  have hle := chainControlRadius_step_bound ε hN le_rfl (fun i => r (p i)) hstep
  rw [hp0, hpN] at hle
  exact lt_of_le_of_lt hle (chainControlRadius_mul_lt ε hN (r x))

/-- **3-Step Star-Union Control Diameter Theorem**:
If `A` and every `B j` have `HasControlDiameter r (chainControlRadius ε 3 _)` and every `B j`
intersects `A`, then `A ∪ ⋃ j, B j` has `HasControlDiameter r ε`! -/
theorem hasControlDiameter_star_union {M ι : Type*} {r : M → HalfLine}
    {ε : ControlRadius} {A : Set M} {B : ι → Set M}
    (hA : HasControlDiameter r (chainControlRadius ε 3 (by omega)) A)
    (hB : ∀ j, HasControlDiameter r (chainControlRadius ε 3 (by omega)) (B j))
    (hmeet : ∀ j, (A ∩ B j).Nonempty) :
    HasControlDiameter r ε (A ∪ ⋃ j, B j) := by
  let δ := chainControlRadius ε 3 (by omega)
  have hmem_hop : ∀ x ∈ A ∪ ⋃ j, B j, ∃ a ∈ A, dist (r x) (r a) < δ (r x) ∧
      dist (r a) (r x) < δ (r a) := by
    intro x hx
    rcases hx with hxA | hxU
    · exact ⟨x, hxA, by rw [dist_self]; exact δ.pos _, by rw [dist_self]; exact δ.pos _⟩
    · rcases mem_iUnion.mp hxU with ⟨j, hxBj⟩
      obtain ⟨a, haA, haBj⟩ := hmeet j
      exact ⟨a, haA, hB j x hxBj a haBj, hB j a haBj x hxBj⟩
  refine hasControlDiameter_of_chain (N := 3) (by omega) fun x hx y hy => ?_
  obtain ⟨ax, haxA, hxa, _⟩ := hmem_hop x hx
  obtain ⟨ay, hayA, _, hay⟩ := hmem_hop y hy
  refine ⟨![x, ax, ay, y], rfl, rfl, fun i => ?_⟩
  fin_cases i
  · exact hxa
  · exact hA ax haxA ay hayA
  · exact hay

/-- Monotonicity of `HasControlDiameter` under pointwise smaller control radius. -/
lemma hasControlDiameter_mono_radius {M : Type*} {r : M → HalfLine} {δ ε : ControlRadius}
    (hle : ∀ t : HalfLine, δ t ≤ ε t) {S : Set M} (hS : HasControlDiameter r δ S) :
    HasControlDiameter r ε S :=
  fun x hx y hy => lt_of_lt_of_le (hS x hx y hy) (hle (r x))

end ChainScaleBudgeting

/-! ## Part 3 — Unconditional Disjoint Controlled Compact Neighborhoods -/

section DisjointControlledNeighborhoods

/-- **Unconditional Disjoint Controlled Compact Neighborhoods**:
In ANY locally compact metrizable space `M` with proper continuous `r : M → HalfLine`, closed
obstacle `K : Set M`, and ANY locally finite, pairwise disjoint family of compact sets
`A : ι → Set M` with `Disjoint (A i) K` and `HasControlDiameter r (chainControlRadius ε 3 _) (A i)`,
there exist compact neighborhoods `N : ι → Set M` satisfying:
1. `∀ i, IsCompact (N i)`,
2. `∀ i, A i ⊆ interior (N i)`,
3. `∀ i, Disjoint (N i) K`,
4. `Pairwise (Disjoint on N)`,
5. `LocallyFinite N`, and
6. `∀ i, HasControlDiameter r ε (N i)`! -/
theorem exists_disjoint_controlled_compact_nbhds
    {M ι : Type*} [MetricSpace M] [LocallyCompactSpace M]
    {r : M → HalfLine} (hr_cont : Continuous r)
    (hr_prop : Tendsto r (cocompact M) (cocompact HalfLine))
    {K : Set M} (hK_closed : IsClosed K)
    {ε : ControlRadius}
    {A : ι → Set M}
    (hA_cpt : ∀ i, IsCompact (A i))
    (hA_disjK : ∀ i, Disjoint (A i) K)
    (hA_pw : Pairwise (Disjoint on A))
    (hA_lf : LocallyFinite A)
    (hA_small : ∀ i, HasControlDiameter r (chainControlRadius ε 3 (by omega)) (A i)) :
    ∃ N : ι → Set M,
      (∀ i, IsCompact (N i)) ∧
      (∀ i, A i ⊆ interior (N i)) ∧
      (∀ i, Disjoint (N i) K) ∧
      Pairwise (Disjoint on N) ∧
      LocallyFinite N ∧
      (∀ i, HasControlDiameter r ε (N i)) := by
  classical
  let δ := chainControlRadius ε 3 (by omega)
  -- For each `i`, the union of `K` and all other `A j` (`j ≠ i`) is closed and disjoint from `A i`.
  have hF_closed : ∀ i : ι, IsClosed (K ∪ ⋃ j : {j : ι // j ≠ i}, A j.1) := by
    intro i
    refine hK_closed.union ?_
    have hlf_sub : LocallyFinite (fun j : {j : ι // j ≠ i} => A j.1) :=
      hA_lf.comp_injective Subtype.val_injective
    exact hlf_sub.isClosed_iUnion fun j => (hA_cpt j.1).isClosed
  have hF_disj : ∀ i : ι, Disjoint (A i) (K ∪ ⋃ j : {j : ι // j ≠ i}, A j.1) := by
    intro i
    refine Disjoint.union_right (hA_disjK i) ?_
    refine disjoint_iUnion_right.mpr fun j => hA_pw j.2.symm
  -- Around each point `x ∈ A i`, choose a radius `ρ > 0` with compact closedBall avoiding `F i`
  -- and keeping `r` within `< δ` from both endpoints (using continuity of `r` and `δ`).
  have hpt : ∀ (i : ι) (x : M), x ∈ A i →
      ∃ ρ : ℝ, 0 < ρ ∧
        IsCompact (Metric.closedBall x ρ) ∧
        Disjoint (Metric.closedBall x ρ) (K ∪ ⋃ j : {j : ι // j ≠ i}, A j.1) ∧
        (∀ y ∈ Metric.closedBall x ρ,
          dist (r x) (r y) < δ (r x) ∧ dist (r y) (r x) < δ (r y)) := by
    intro i x hx
    have hx_notF : x ∉ (K ∪ ⋃ j : {j : ι // j ≠ i}, A j.1) :=
      Set.disjoint_left.mp (hF_disj i) hx
    have hopen_notF : IsOpen (K ∪ ⋃ j : {j : ι // j ≠ i}, A j.1)ᶜ := (hF_closed i).isOpen_compl
    obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.isOpen_iff.mp hopen_notF x hx_notF
    obtain ⟨C, hC_cpt, hC_nhds⟩ := exists_compact_mem_nhds x
    obtain ⟨ρ₂, hρ₂_pos, hρ₂_sub⟩ := Metric.mem_nhds_iff.mp hC_nhds
    have hopen_r : IsOpen {y : M | dist (r x) (r y) < δ (r x) ∧ dist (r y) (r x) < δ (r y)} :=
      (isOpen_lt (continuous_const.dist hr_cont) continuous_const).inter
        (isOpen_lt (hr_cont.dist continuous_const) (δ.continuous_toFun.comp hr_cont))
    have hx_r : x ∈ {y : M | dist (r x) (r y) < δ (r x) ∧ dist (r y) (r x) < δ (r y)} := by
      simp [dist_self, δ.pos]
    obtain ⟨ρ₃, hρ₃_pos, hρ₃_sub⟩ := Metric.isOpen_iff.mp hopen_r x hx_r
    let ρ : ℝ := min (min ρ₁ ρ₂) ρ₃ / 2
    have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
    have hρ_lt1 : ρ < ρ₁ := by
      have : min (min ρ₁ ρ₂) ρ₃ ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
      dsimp [ρ]; linarith
    have hρ_lt2 : ρ < ρ₂ := by
      have : min (min ρ₁ ρ₂) ρ₃ ≤ ρ₂ := (min_le_left _ _).trans (min_le_right _ _)
      dsimp [ρ]; linarith
    have hρ_lt3 : ρ < ρ₃ := by
      have : min (min ρ₁ ρ₂) ρ₃ ≤ ρ₃ := min_le_right _ _
      dsimp [ρ]; linarith
    refine ⟨ρ, hρ_pos, ?_, ?_, ?_⟩
    · exact hC_cpt.of_isClosed_subset isClosed_closedBall
        ((Metric.closedBall_subset_ball hρ_lt2).trans hρ₂_sub)
    · rw [Set.disjoint_left]
      intro y hy
      exact hρ₁_sub (Metric.closedBall_subset_ball hρ_lt1 hy)
    · intro y hy
      exact hρ₃_sub (Metric.closedBall_subset_ball hρ_lt3 hy)
  -- For each `i`, cover compact `A i` by finitely many third-radius open balls.
  have hcover : ∀ i : ι, ∃ (s : Finset M) (rad : M → ℝ),
      (∀ x ∈ s, x ∈ A i) ∧
      (∀ x ∈ s, 0 < rad x) ∧
      (∀ x ∈ s, IsCompact (Metric.closedBall x (rad x))) ∧
      (∀ x ∈ s, Disjoint (Metric.closedBall x (rad x)) (K ∪ ⋃ j : {j : ι // j ≠ i}, A j.1)) ∧
      (∀ x ∈ s, ∀ y ∈ Metric.closedBall x (rad x),
        dist (r x) (r y) < δ (r x) ∧ dist (r y) (r x) < δ (r y)) ∧
      A i ⊆ ⋃ x ∈ s, Metric.ball x (rad x / 3) := by
    intro i
    let ρ : M → ℝ := fun x => if hx : x ∈ A i then (hpt i x hx).choose else 1
    have hρ_spec : ∀ x (hx : x ∈ A i),
        0 < ρ x ∧ IsCompact (Metric.closedBall x (ρ x)) ∧
        Disjoint (Metric.closedBall x (ρ x)) (K ∪ ⋃ j : {j : ι // j ≠ i}, A j.1) ∧
        (∀ y ∈ Metric.closedBall x (ρ x),
          dist (r x) (r y) < δ (r x) ∧ dist (r y) (r x) < δ (r y)) := fun x hx => by
      simpa [ρ, hx] using (hpt i x hx).choose_spec
    have hcov : A i ⊆ ⋃ x ∈ A i, Metric.ball x (ρ x / 3) := fun x hx =>
      mem_biUnion hx (Metric.mem_ball_self (by linarith [(hρ_spec x hx).1]))
    obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
      (hA_cpt i).elim_finite_subcover_image (fun x _ => Metric.isOpen_ball) hcov
    refine ⟨ht_fin.toFinset, ρ,
      fun x hx => ht_sub (ht_fin.mem_toFinset.mp hx),
      fun x hx => (hρ_spec x (ht_sub (ht_fin.mem_toFinset.mp hx))).1,
      fun x hx => (hρ_spec x (ht_sub (ht_fin.mem_toFinset.mp hx))).2.1,
      fun x hx => (hρ_spec x (ht_sub (ht_fin.mem_toFinset.mp hx))).2.2.1,
      fun x hx => (hρ_spec x (ht_sub (ht_fin.mem_toFinset.mp hx))).2.2.2, ?_⟩
    intro y hy
    rcases mem_iUnion₂.mp (ht_cov hy) with ⟨x, hxt, hyx⟩
    exact mem_iUnion₂.mpr ⟨x, ht_fin.mem_toFinset.mpr hxt, hyx⟩
  choose s rad hs_mem hs_pos hs_cpt hs_disj hs_r hs_cov using hcover
  let N : ι → Set M := fun i => ⋃ x ∈ s i, Metric.closedBall x (rad i x / 3)
  have hN_cpt : ∀ i, IsCompact (N i) := fun i =>
    (s i).isCompact_biUnion fun x hx =>
      (hs_cpt i x hx).of_isClosed_subset isClosed_closedBall
        (Metric.closedBall_subset_closedBall (by linarith [hs_pos i x hx]))
  have hN_int : ∀ i, A i ⊆ interior (N i) := fun i => by
    have hopen : IsOpen (⋃ x ∈ s i, Metric.ball x (rad i x / 3)) :=
      isOpen_biUnion fun _ _ => Metric.isOpen_ball
    have hsub : (⋃ x ∈ s i, Metric.ball x (rad i x / 3)) ⊆ N i :=
      iUnion₂_mono fun _ _ => Metric.ball_subset_closedBall
    exact (hs_cov i).trans (interior_maximal hsub hopen)
  have hN_disjK : ∀ i, Disjoint (N i) K := fun i => by
    refine disjoint_iUnion₂_left.mpr fun x hx => ?_
    have hsub : Metric.closedBall x (rad i x / 3) ⊆ Metric.closedBall x (rad i x) :=
      Metric.closedBall_subset_closedBall (by linarith [hs_pos i x hx])
    exact ((hs_disj i x hx).mono_left hsub).mono_right subset_union_left
  have hN_pw : Pairwise (Disjoint on N) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro z hzi hzj
    rcases mem_iUnion₂.mp hzi with ⟨x, hxs, hzx⟩
    rcases mem_iUnion₂.mp hzj with ⟨y, hys, hzy⟩
    have hdx : dist z x ≤ rad i x / 3 := Metric.mem_closedBall.mp hzx
    have hdy : dist z y ≤ rad j y / 3 := Metric.mem_closedBall.mp hzy
    have hxy : dist x y ≤ rad i x / 3 + rad j y / 3 := by
      calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
        _ = dist z x + dist z y := by rw [dist_comm x z]
        _ ≤ rad i x / 3 + rad j y / 3 := add_le_add hdx hdy
    by_cases hle : rad j y ≤ rad i x
    · have hy_in : y ∈ Metric.closedBall x (rad i x) := by
        rw [Metric.mem_closedBall, dist_comm]
        linarith [hs_pos i x hxs]
      have hy_F : y ∈ K ∪ ⋃ k : {k : ι // k ≠ i}, A k.1 :=
        Or.inr (mem_iUnion.mpr ⟨⟨j, hij.symm⟩, hs_mem j y hys⟩)
      exact Set.disjoint_left.mp (hs_disj i x hxs) hy_in hy_F
    · have hx_in : x ∈ Metric.closedBall y (rad j y) := by
        rw [Metric.mem_closedBall]
        linarith [hs_pos j y hys]
      have hx_F : x ∈ K ∪ ⋃ k : {k : ι // k ≠ j}, A k.1 :=
        Or.inr (mem_iUnion.mpr ⟨⟨i, hij⟩, hs_mem i x hxs⟩)
      exact Set.disjoint_left.mp (hs_disj j y hys) hx_in hx_F
  have hN_small : ∀ i, HasControlDiameter r ε (N i) := by
    intro i
    refine hasControlDiameter_of_chain (N := 3) (by omega) fun u hu v hv => ?_
    rcases mem_iUnion₂.mp hu with ⟨x, hxs, hux⟩
    rcases mem_iUnion₂.mp hv with ⟨y, hys, hvy⟩
    have hux' : u ∈ Metric.closedBall x (rad i x) :=
      Metric.closedBall_subset_closedBall (by linarith [hs_pos i x hxs]) hux
    have hvy' : v ∈ Metric.closedBall y (rad i y) :=
      Metric.closedBall_subset_closedBall (by linarith [hs_pos i y hys]) hvy
    refine ⟨![u, x, y, v], rfl, rfl, fun k => ?_⟩
    fin_cases k
    · exact (hs_r i x hxs u hux').2
    · exact hA_small i x (hs_mem i x hxs) y (hs_mem i y hys)
    · exact (hs_r i y hys v hvy').1
  have hN_lf : LocallyFinite N := by
    refine locallyFinite_of_proper_r_proximity hr_cont hr_prop hA_lf ?_
    intro R
    obtain ⟨M₀, _, hM₀⟩ := exists_bound_controlRadius_on_Iic δ R
    refine ⟨R + M₀, fun i u hu huR => ?_⟩
    rcases mem_iUnion₂.mp hu with ⟨x, hxs, hux⟩
    have hux' : u ∈ Metric.closedBall x (rad i x) :=
      Metric.closedBall_subset_closedBall (by linarith [hs_pos i x hxs]) hux
    have hdist : dist (r u) (r x) < δ (r u) := (hs_r i x hxs u hux').2
    have hδu : δ (r u) ≤ M₀ := hM₀ (r u) huR
    have hrx : (r x).1 ≤ R + M₀ := by
      have habs : |(r u).1 - (r x).1| < δ (r u) := by
        simpa [Subtype.dist_eq, Real.dist_eq] using hdist
      linarith [(abs_lt.mp habs).1]
    exact ⟨x, hs_mem i x hxs, hrx⟩
  exact ⟨N, hN_cpt, hN_int, hN_disjK, hN_pw, hN_lf, hN_small⟩

end DisjointControlledNeighborhoods

end Poincare4DModern.Core
