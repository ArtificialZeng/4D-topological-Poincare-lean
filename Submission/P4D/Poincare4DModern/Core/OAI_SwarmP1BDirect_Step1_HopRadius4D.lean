import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirectV2_WitnessAndSublemmas4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_Depth1Shared4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 — Exact `N₀`-Hop Rooms & `gropeHeightRaisingRadius` Chain Budget
(`OAI_SwarmP1BDirect_Step1_HopRadius4D`)

Proves unconditionally:
1. `step1_chainControlRadius_compose_le`: composing `chainControlRadius` multiplies the divisor
   and shrinks the Lipschitz constant by `4 * N`, yielding exact `gropeHeightRaisingRadius δ_out`
   control bound `step1_gropeHeightRaisingRadius_le_chain` (409.6B-step budget; 6.4B-step budget
   inside `chainControlRadius δ_out 16`!).
2. `step1HopRoom D n k`: open `n`-hop expansion of `step1BaseRoom D k := interior (D.N₀ k) \ OG.obstacleWExt`,
   with monotonicity, openness, obstacle avoidance, exact additive 1-hop triangle inequality
   (`step1_hopRoom_oneHop_sub`), local finiteness (via `P.proper_r` + `D.hNlf`), and exact
   `(2 * n + 1)`-chain `HasControlDiameter` (`step1_hopRoom_hasControlDiameter`).
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

/-! ## Section 1 — Exact Composition Arithmetic for `chainControlRadius` -/

lemma step1_le_chainControlRadius_of_bound_lip
    {ε g : ControlRadius} {K : ℕ} (hK : 1 ≤ K)
    (hle : ∀ z : HalfLine, g z ≤ ε z / (4 * (K : ℝ)))
    (hlip : ∀ x y : HalfLine, |g x - g y| ≤ (1 / (4 * (K : ℝ))) * dist x y)
    (x : HalfLine) :
    g x ≤ chainControlRadius ε K hK x := by
  change g x ≤ infConvFun ε (4 * (K : ℝ)) (1 / (4 * (K : ℝ))) x
  unfold infConvFun
  refine le_ciInf fun z => ?_
  change g x ≤ ε z / (4 * (K : ℝ)) + (1 / (4 * (K : ℝ))) * dist x z
  have h1 := (abs_le.mp (hlip x z)).2
  have h2 := hle z
  linarith only [h1, h2]

lemma step1_chainControlRadius_eq_div_of_lip
    {ε : ControlRadius} {N : ℕ} (hN : 1 ≤ N)
    {L : ℝ} (hL_le : L ≤ 1)
    (hlip : ∀ x y : HalfLine, |ε x - ε y| ≤ L * dist x y)
    (x : HalfLine) :
    chainControlRadius ε N hN x = ε x / (4 * (N : ℝ)) := by
  have h4N : (0 : ℝ) < 4 * (N : ℝ) := by positivity
  refine le_antisymm (chainControlRadius_le ε hN x) ?_
  change ε x / (4 * (N : ℝ)) ≤ infConvFun ε (4 * (N : ℝ)) (1 / (4 * (N : ℝ))) x
  unfold infConvFun
  refine le_ciInf fun z => ?_
  change ε x / (4 * (N : ℝ)) ≤ ε z / (4 * (N : ℝ)) + (1 / (4 * (N : ℝ))) * dist x z
  have hxz : ε x - ε z ≤ L * dist x z := (abs_le.mp (hlip x z)).2
  have hxz1 : ε x - ε z ≤ dist x z := hxz.trans (by nlinarith only [hL_le, dist_nonneg (x := x) (y := z)])
  have hdiv : ε x / (4 * (N : ℝ)) ≤ (ε z + dist x z) / (4 * (N : ℝ)) :=
    div_le_div_of_nonneg_right (by linarith only [hxz1]) h4N.le
  linarith only [hdiv, show (ε z + dist x z) / (4 * (N : ℝ)) = ε z / (4 * (N : ℝ)) + 1 / (4 * (N : ℝ)) * dist x z by ring]

lemma step1_chainControlRadius_iterate_bound_lip (ρ : ControlRadius)
    (hρ_lip : ∀ x y : HalfLine, |ρ x - ρ y| ≤ (1 / 64 : ℝ) * dist x y) :
    ∀ n : ℕ,
      (∀ z : HalfLine, (Nat.iterate (fun σ => chainControlRadius σ 5 (by omega)) n ρ) z =
        ρ z / (20 : ℝ) ^ n) ∧
      (∀ x y : HalfLine,
        |(Nat.iterate (fun σ => chainControlRadius σ 5 (by omega)) n ρ) x -
          (Nat.iterate (fun σ => chainControlRadius σ 5 (by omega)) n ρ) y| ≤
        (1 / (64 * (20 : ℝ) ^ n)) * dist x y)
  | 0 => ⟨fun z => by simp, fun x y => by simpa using hρ_lip x y⟩
  | n + 1 => by
    obtain ⟨heq, hlip⟩ := step1_chainControlRadius_iterate_bound_lip ρ hρ_lip n
    have hL_le : (1 / (64 * (20 : ℝ) ^ n) : ℝ) ≤ 1 := by
      have hpos : (1 : ℝ) ≤ 64 * (20 : ℝ) ^ n := by
        have h1 : (1 : ℝ) ≤ (20 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        linarith only [h1]
      exact div_le_one_of_le₀ hpos (by positivity)
    have hstep (z : HalfLine) :
        (Nat.iterate (fun σ => chainControlRadius σ 5 (by omega)) (n + 1) ρ) z =
          ρ z / (20 : ℝ) ^ (n + 1) := by
      rw [Function.iterate_succ_apply']
      rw [step1_chainControlRadius_eq_div_of_lip (N := 5) (by omega) hL_le hlip z, heq z]
      rw [div_div, pow_succ]; norm_num
    refine ⟨hstep, fun x y => ?_⟩
    rw [hstep x, hstep y, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (20 : ℝ) ^ (n + 1))]
    have hxy := hρ_lip x y
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (20 : ℝ) ^ (n + 1))]
    have hpos : (0 : ℝ) < (20 : ℝ) ^ (n + 1) := by positivity
    calc |ρ x - ρ y| ≤ (1 / 64 : ℝ) * dist x y := hxy
      _ = (1 / (64 * (20 : ℝ) ^ (n + 1))) * dist x y * (20 : ℝ) ^ (n + 1) := by field_simp [hpos.ne']

/-- Exact control-radius budget for `gropeHeightRaisingRadius δ_out`: fits inside
`chainControlRadius (chainControlRadius δ_out 16 _) K` for every `1 ≤ K ≤ 6_400_000_000`
(`4 * K ≤ 20^8 = 25_600_000_000`). -/
theorem step1_gropeHeightRaisingRadius_le_chain16
    (δ_out : ControlRadius) {K : ℕ} (hK : 1 ≤ K) (hK_le : K ≤ 6_400_000_000) (x : HalfLine) :
    gropeHeightRaisingRadius δ_out x ≤
      chainControlRadius (chainControlRadius δ_out 16 (by omega)) K hK x := by
  let ρ := chainControlRadius δ_out 16 (by omega)
  have hρ_lip : ∀ a b : HalfLine, |ρ a - ρ b| ≤ (1 / 64 : ℝ) * dist a b := fun a b => by
    have h := chainControlRadius_lipschitz δ_out (N := 16) (by omega) a b
    have hc : (1 / (4 * ((16 : ℕ) : ℝ)) : ℝ) = 1 / 64 := by norm_num
    rwa [hc] at h
  obtain ⟨heq, hlip⟩ := step1_chainControlRadius_iterate_bound_lip ρ hρ_lip 8
  refine step1_le_chainControlRadius_of_bound_lip hK (fun z => ?_) (fun a b => ?_) x
  · change (Nat.iterate (fun σ => chainControlRadius σ 5 (by omega)) 8 ρ) z ≤ ρ z / (4 * (K : ℝ))
    rw [heq z]
    refine div_le_div_of_nonneg_left (ρ.pos z).le (by positivity) ?_
    have hKr : (K : ℝ) ≤ 6_400_000_000 := by exact_mod_cast hK_le
    linarith only [hKr, show ((20 : ℝ) ^ 8) = 25_600_000_000 by norm_num]
  · refine (hlip a b).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hKr : (K : ℝ) ≤ 6_400_000_000 := by exact_mod_cast hK_le
    linarith only [hKr, show (64 * (20 : ℝ) ^ 8) = 1_638_400_000_000 by norm_num]

/-! ## Section 2 — Exact `n`-Hop Graph Expansion of `step1BaseRoom D` -/

section HopRooms

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

/-- Base open room `interior (D.N₀ k) \ OG.obstacleWExt`. -/
def step1BaseRoom (D : P1BDirectPreparedData ε P OG) (k : OG.κ) : Set M :=
  interior (D.N₀ k) \ OG.obstacleWExt

/-- Graph adjacency on `OG.κ`: `step1BaseRoom D k` meets `step1BaseRoom D l`. -/
def step1HopAdj (D : P1BDirectPreparedData ε P OG) (k l : OG.κ) : Prop :=
  (step1BaseRoom D k ∩ step1BaseRoom D l).Nonempty

/-- Inductive reachability in at most `n` `step1BaseRoom`-overlap hops. -/
inductive step1HopReach (D : P1BDirectPreparedData ε P OG) : ℕ → OG.κ → OG.κ → Prop
  | refl (n : ℕ) (k : OG.κ) : step1HopReach D n k k
  | step {n : ℕ} {k l m : OG.κ} :
      step1HopAdj D k l → step1HopReach D n l m → step1HopReach D (n + 1) k m

lemma step1HopReach_mono {D : P1BDirectPreparedData ε P OG} {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂)
    {k l : OG.κ} (h : step1HopReach D n₁ k l) : step1HopReach D n₂ k l := by
  induction h generalizing n₂ with
  | refl _ k => exact .refl n₂ k
  | @step n a b c hab _ ih =>
    cases n₂ with
    | zero => omega
    | succ m => exact .step hab (ih (by omega))

lemma step1HopReach_trans {D : P1BDirectPreparedData ε P OG} {n₁ n₂ : ℕ} {a b c : OG.κ}
    (h1 : step1HopReach D n₁ a b) (h2 : step1HopReach D n₂ b c) :
    step1HopReach D (n₁ + n₂) a c := by
  induction h1 with
  | refl n a => exact step1HopReach_mono (Nat.le_add_left n₂ n) h2
  | @step n a d b had _ ih =>
    rw [show n + 1 + n₂ = (n + n₂) + 1 by omega]
    exact .step had (ih h2)

lemma step1HopReach_symm {D : P1BDirectPreparedData ε P OG} {n : ℕ} {a b : OG.κ}
    (h : step1HopReach D n a b) : step1HopReach D n b a := by
  induction h with
  | refl n a => exact .refl n a
  | @step n a d b had _ ih =>
    have hda : step1HopAdj D d a := by rcases had with ⟨x, hxa, hxd⟩; exact ⟨x, hxd, hxa⟩
    exact step1HopReach_trans ih (.step hda (.refl 0 a))

/-- Open `n`-hop room centered at `k : OG.κ`. -/
def step1HopRoom (D : P1BDirectPreparedData ε P OG) (n : ℕ) (k : OG.κ) : Set M :=
  ⋃ (l : OG.κ) (_ : step1HopReach D n k l), step1BaseRoom D l

lemma step1BaseRoom_isOpen (D : P1BDirectPreparedData ε P OG) (k : OG.κ) :
    IsOpen (step1BaseRoom D k) :=
  isOpen_interior.sdiff OG.isClosed_obstacleWExt

lemma step1BaseRoom_subset_hopRoom (D : P1BDirectPreparedData ε P OG) (n : ℕ) (k : OG.κ) :
    step1BaseRoom D k ⊆ step1HopRoom D n k :=
  fun _ hx => mem_iUnion₂.mpr ⟨k, .refl n k, hx⟩

lemma step1HopRoom_isOpen (D : P1BDirectPreparedData ε P OG) (n : ℕ) (k : OG.κ) :
    IsOpen (step1HopRoom D n k) :=
  isOpen_iUnion fun l => isOpen_iUnion fun _ => step1BaseRoom_isOpen D l

lemma step1HopRoom_sub_ext (D : P1BDirectPreparedData ε P OG) (n : ℕ) (k : OG.κ) :
    step1HopRoom D n k ⊆ OG.obstacleWExtᶜ :=
  iUnion₂_subset fun _ _ _ hx => hx.2

lemma step1HopRoom_disj_K (D : P1BDirectPreparedData ε P OG) (n : ℕ) (k : OG.κ) :
    Disjoint (step1HopRoom D n k) OG.obstacleW :=
  Set.disjoint_left.mpr fun _ hx hK => (step1HopRoom_sub_ext D n k hx) (Or.inl hK)

lemma step1HopRoom_mono (D : P1BDirectPreparedData ε P OG) {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) (k : OG.κ) :
    step1HopRoom D n₁ k ⊆ step1HopRoom D n₂ k :=
  iUnion₂_subset fun l hl _ hx => mem_iUnion₂.mpr ⟨l, step1HopReach_mono hle hl, hx⟩

/-- Exact additive triangle inequality for `step1HopRoom` expansions! -/
lemma step1HopRoom_jump (D : P1BDirectPreparedData ε P OG)
    {m r₁ r₂ : ℕ} {k l : OG.κ} {x y : M}
    (hxk : x ∈ step1HopRoom D m k) (hxl : x ∈ step1HopRoom D r₁ l)
    (hyl : y ∈ step1HopRoom D r₂ l) :
    y ∈ step1HopRoom D (m + r₁ + r₂ + 1) k := by
  rcases mem_iUnion₂.mp hxk with ⟨k', hkk', hxk'⟩
  rcases mem_iUnion₂.mp hxl with ⟨l₁, hll₁, hxl₁⟩
  rcases mem_iUnion₂.mp hyl with ⟨l₂, hll₂, hyl₂⟩
  have hmid : step1HopReach D (m + 1) k l₁ :=
    step1HopReach_trans hkk' (.step ⟨x, hxk', hxl₁⟩ (.refl 0 l₁))
  have hkl : step1HopReach D (m + 1 + r₁) k l :=
    step1HopReach_trans hmid (step1HopReach_symm hll₁)
  have hkl2 : step1HopReach D (m + 1 + r₁ + r₂) k l₂ :=
    step1HopReach_trans hkl hll₂
  exact mem_iUnion₂.mpr ⟨l₂, step1HopReach_mono (by omega) hkl2, hyl₂⟩

/-- Every `step1HopReach D n k l` yields an `(n + 1)`-step point chain of `< gropeHeightRaisingRadius` hops. -/
private lemma step1HopReach_chain (D : P1BDirectPreparedData ε P OG) :
    ∀ {n : ℕ} {k l : OG.κ} (_ : step1HopReach D n k l) {x y : M}
      (_ : x ∈ step1BaseRoom D k) (_ : y ∈ step1BaseRoom D l),
      ∃ p : Fin (n + 2) → M, p 0 = x ∧ p ⟨n + 1, Nat.lt_succ_self _⟩ = y ∧
        ∀ i : Fin (n + 1), dist (r (p i.castSucc)) (r (p i.succ)) <
          gropeHeightRaisingRadius (p1bDeltaOut ε) (r (p i.castSucc))
  | 0, k, _, .refl 0 _, x, y, hx, hy =>
    ⟨![x, y], rfl, rfl, fun i => by
      fin_cases i
      exact D.hN₀_small k x (interior_subset hx.1) y (interior_subset hy.1)⟩
  | n + 1, k, _, .refl _ _, x, y, hx, hy =>
    ⟨fun i => if i.1 = 0 then x else y, rfl, by simp, fun i => by
      by_cases hi : i.1 = 0
      · simp only [Fin.val_castSucc, hi, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        exact D.hN₀_small k x (interior_subset hx.1) y (interior_subset hy.1)
      · simp only [Fin.val_castSucc, hi, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          dist_self]
        exact (gropeHeightRaisingRadius (p1bDeltaOut ε)).pos _⟩
  | n + 1, k, m, .step ⟨z, hzk, hzl⟩ hlm, x, y, hx, hy => by
    obtain ⟨q, hq0, hqend, hqstep⟩ := step1HopReach_chain D hlm hzl hy
    refine ⟨Fin.cons x q, rfl, by simpa [Fin.cons] using hqend, fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · change dist (r x) (r (q 0)) < _
      rw [hq0]
      exact D.hN₀_small k x (interior_subset hx.1) z (interior_subset hzk.1)
    · simpa [Fin.cons] using hqstep j

/-- **Exact `(2 * n + 1)`-Chain Control Diameter Theorem for `step1HopRoom D n k`**! -/
theorem step1HopRoom_hasControlDiameter (D : P1BDirectPreparedData ε P OG)
    {n : ℕ} (hn : 2 * n + 1 ≤ 6_400_000_000) (k : OG.κ) :
    HasControlDiameter r (chainControlRadius (p1bDeltaOut ε) 16 (by omega)) (step1HopRoom D n k) := by
  let N := 2 * n + 1
  have hN1 : 1 ≤ N := by omega
  have hρ_le : ∀ t : HalfLine, gropeHeightRaisingRadius (p1bDeltaOut ε) t ≤
      chainControlRadius (chainControlRadius (p1bDeltaOut ε) 16 (by omega)) N hN1 t :=
    fun t => step1_gropeHeightRaisingRadius_le_chain16 (p1bDeltaOut ε) hN1 hn t
  refine hasControlDiameter_of_chain hN1 fun x hx y hy => ?_
  rcases mem_iUnion₂.mp hx with ⟨a, hka, hxa⟩
  rcases mem_iUnion₂.mp hy with ⟨b, hkb, hyb⟩
  have hab : step1HopReach D (2 * n) a b :=
    step1HopReach_mono (by omega) (step1HopReach_trans (step1HopReach_symm hka) hkb)
  obtain ⟨p, hp0, hpend, hstep⟩ := step1HopReach_chain D hab hxa hyb
  exact ⟨p, hp0, hpend, fun i => lt_of_lt_of_le (hstep i) (hρ_le _)⟩

/-- Local finiteness of `step1HopRoom D n` via `P.proper_r` + `D.hNlf` + control diameter! -/
theorem step1HopRoom_locallyFinite (D : P1BDirectPreparedData ε P OG)
    {n : ℕ} (hn : 2 * n + 1 ≤ 6_400_000_000) :
    LocallyFinite (step1HopRoom D n) := by
  let δ := chainControlRadius (p1bDeltaOut ε) 16 (by omega)
  have hdiam (k : OG.κ) : HasControlDiameter r δ (step1HopRoom D n k) :=
    step1HopRoom_hasControlDiameter D hn k
  have hfin_adj (k : OG.κ) : {l : OG.κ | step1HopAdj D k l}.Finite := by
    by_cases hne : (step1BaseRoom D k).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      let R : ℝ := (r x₀).1 + δ (r x₀) + 1
      have hK_cpt : IsCompact (r ⁻¹' {z : HalfLine | z.1 ≤ R}) := by
        have hH_cpt : IsCompact {z : HalfLine | z.1 ≤ R} := by
          have heq : {z : HalfLine | z.1 ≤ R} = Subtype.val ⁻¹' Set.Icc (0 : ℝ) R := by
            ext z; simp [z.2]
          rw [heq]
          exact (Topology.IsClosedEmbedding.subtypeVal isClosed_Ici).isCompact_preimage isCompact_Icc
        obtain ⟨C, hC_cpt, hC_sub⟩ := Filter.mem_cocompact.mp
          (P.proper_r (Filter.mem_cocompact.mpr ⟨{z : HalfLine | z.1 ≤ R}, hH_cpt, Subset.rfl⟩))
        exact hC_cpt.of_isClosed_subset
          (hH_cpt.isClosed.preimage P.continuous_r)
          (fun y hy => by_contra fun hyC => hC_sub hyC hy)
      have hsub : {l : OG.κ | step1HopAdj D k l} ⊆ {l : OG.κ | (D.N₀ l ∩ (r ⁻¹' {z : HalfLine | z.1 ≤ R})).Nonempty} := by
        rintro l ⟨y, hyk, hyl⟩
        refine ⟨y, interior_subset hyl.1, ?_⟩
        have hlt := hdiam k x₀ (step1BaseRoom_subset_hopRoom D n k hx₀) y (step1BaseRoom_subset_hopRoom D n k hyk)
        have hd : |(r x₀).1 - (r y).1| < δ (r x₀) := by simpa [Subtype.dist_eq, Real.dist_eq] using hlt
        change (r y).1 ≤ (r x₀).1 + δ (r x₀) + 1
        linarith [(abs_lt.mp hd).1]
      exact (step1_locallyFinite_finite_hits D.hNlf hK_cpt).subset hsub
    · exact Set.finite_empty.subset fun l ⟨y, hyk, _⟩ => hne ⟨y, hyk⟩
  let hfin_reach : ∀ m (k : OG.κ), {l : OG.κ | step1HopReach D m k l}.Finite :=
    Nat.rec
      (fun k => (Set.finite_singleton k).subset fun l h => by cases h; rfl)
      (fun _ ih k => ((Set.finite_singleton k).union
        ((hfin_adj k).biUnion fun a _ => ih a)).subset fun l h => by
        cases h with
        | refl => exact Or.inl rfl
        | step hka ham => exact Or.inr (mem_iUnion₂.mpr ⟨_, hka, ham⟩))
  intro x
  obtain ⟨U, hU_nhds, hU_fin⟩ := D.hNlf x
  refine ⟨U, hU_nhds, (hU_fin.biUnion fun l _ => hfin_reach n l).subset ?_⟩
  rintro k ⟨y, hyH, hyU⟩
  rcases mem_iUnion₂.mp hyH with ⟨l, hkl, hyl⟩
  exact mem_iUnion₂.mpr ⟨l, ⟨y, interior_subset hyl.1, hyU⟩, step1HopReach_symm hkl⟩

/-- Base-room hop sequences for `a = 0..7` raising `(1,1) → (8,9) → (8,8)` (height 9)! -/
def step1RaiseHopPair : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | 1 => (5, 3)
  | n + 2 =>
    let p := step1RaiseHopPair (n + 1)
    let rA_sep := 4 * p.1 + 3 * p.2 + 3
    let rB_new := rA_sep + 4 * p.2 + 2
    (rB_new + 2 * rA_sep + 1, rA_sep)

/-- Exact height-9 hop radius after `a = 7` round (`(8, 1) → (8, 9) → (8, 8)`). -/
def step1Height9HopRadius : ℕ :=
  let p := step1RaiseHopPair 7
  let rA_sep := 4 * p.1 + 3 * p.2 + 3
  let rB_new := rA_sep + 4 * p.2 + 2
  max rB_new (rA_sep + 2 * rB_new + 1)

lemma step1RaiseHopPair_ge : ∀ n : ℕ, (step1RaiseHopPair n).2 ≤ (step1RaiseHopPair n).1
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    dsimp only [step1RaiseHopPair]
    omega

lemma step1Height9HopRadius_le : 2 * step1Height9HopRadius + 1 ≤ 6_400_000_000 := by
  decide

end HopRooms

end Poincare4DModern.Core
