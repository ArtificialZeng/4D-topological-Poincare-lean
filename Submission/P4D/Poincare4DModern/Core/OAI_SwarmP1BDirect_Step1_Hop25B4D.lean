import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_HopRadius4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1A — Tight 25B-Hop Control-Diameter Bound (`OAI_SwarmP1BDirect_Step1_Hop25B4D`)

Eliminates the extra factor of `4` lost by nesting `chainControlRadius (chainControlRadius δ 16) K`
in `HopRadius4D.lean` (which gave `K ≤ 6_400_000_000`), using `step1_chainControlRadius_iterate_bound_lip`
directly to prove:
- `step1HopRoom_hasControlDiameter_25B`: for any `2 * n + 1 ≤ 25_000_000_000`,
  `HasControlDiameter r (chainControlRadius (p1bDeltaOut ε) 16 _) (step1HopRoom D n k)`!
- `step1HopRoom_locallyFinite_25B`: `LocallyFinite (step1HopRoom D n)` for `2 * n + 1 ≤ 25_000_000_000`!
- `step1RaiseHopPairExact` / `step1Height9HopRadiusExact = 11_906_852_802` with
  `2 * step1Height9HopRadiusExact + 1 = 23_813_705_605 ≤ 25_000_000_000`!

This accommodates the exact BKKPR Lemma 17.4 push-off of both `C_A` and `C_B` off `Δ_ext`
(`rB1 = rB + 2*rA + 1`, `rA_sep = 8*rA + 3*rB + 5`), exact Lemma 17.5 (`rB_up = rA_sep + 4*rB1 + 2`),
and zero-hop `Sub5` truncation (`B := Empty` in `step1_multiGrope_contract_and_pushOff`).
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators

section Hop25B

private lemma step1_hasControlDiameter_of_gropeChain_25B
    {M : Type} [MetricSpace M] {r : M → HalfLine} (δ_out : ControlRadius)
    {K : ℕ} (hK_le : K ≤ 25_000_000_000)
    (p : Fin (K + 1) → M)
    (hstep : ∀ i : Fin K, dist (r (p i.castSucc)) (r (p i.succ)) <
      gropeHeightRaisingRadius δ_out (r (p i.castSucc))) :
    dist (r (p 0)) (r (p ⟨K, Nat.lt_succ_self K⟩)) <
      chainControlRadius δ_out 16 (by omega) (r (p 0)) := by
  let ρ := chainControlRadius δ_out 16 (by omega)
  let g := gropeHeightRaisingRadius δ_out
  have hρ_lip : ∀ a b : HalfLine, |ρ a - ρ b| ≤ (1 / 64 : ℝ) * dist a b := fun a b => by
    have h := chainControlRadius_lipschitz δ_out (N := 16) (by omega) a b
    have hc : (1 / (4 * ((16 : ℕ) : ℝ)) : ℝ) = 1 / 64 := by norm_num
    rwa [hc] at h
  obtain ⟨heq, hlip⟩ := step1_chainControlRadius_iterate_bound_lip ρ hρ_lip 8
  have hg_pos : 0 < g (r (p 0)) := g.pos _
  have hbound : ∀ (m : ℕ) (hm : m ≤ K),
      dist (r (p 0)) (r (p ⟨m, Nat.lt_succ_of_le hm⟩)) ≤
        (m : ℝ) * ((51 / 50 : ℝ) * g (r (p 0))) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hmK : m < K := Nat.lt_of_succ_le hm
      have hprev := ih hmK.le
      let i : Fin K := ⟨m, hmK⟩
      have hsi : dist (r (p i.castSucc)) (r (p i.succ)) < g (r (p i.castSucc)) := hstep i
      have hgi : g (r (p i.castSucc)) ≤ (51 / 50 : ℝ) * g (r (p 0)) := by
        have hdiff := (abs_le.mp (hlip (r (p i.castSucc)) (r (p 0)))).2
        have hdist_sym : dist (r (p i.castSucc)) (r (p 0)) = dist (r (p 0)) (r (p i.castSucc)) :=
          dist_comm _ _
        have hmr : (m : ℝ) ≤ 25_000_000_000 := by
          exact_mod_cast (hmK.le.trans hK_le)
        have hpow : (64 * (20 : ℝ) ^ 8) = 1_638_400_000_000 := by norm_num
        have hsub : g (r (p i.castSucc)) - g (r (p 0)) ≤
            (1 / 1_638_400_000_000 : ℝ) * ((m : ℝ) * ((51 / 50 : ℝ) * g (r (p 0)))) := by
          calc g (r (p i.castSucc)) - g (r (p 0))
              ≤ (1 / (64 * (20 : ℝ) ^ 8)) * dist (r (p i.castSucc)) (r (p 0)) := hdiff
            _ = (1 / 1_638_400_000_000 : ℝ) * dist (r (p 0)) (r (p i.castSucc)) := by rw [hpow, hdist_sym]
            _ ≤ _ := mul_le_mul_of_nonneg_left hprev (by positivity)
        have hcoeff : (1 / 1_638_400_000_000 : ℝ) * ((m : ℝ) * (51 / 50 : ℝ)) ≤ 1 / 50 := by
          nlinarith only [hmr]
        nlinarith only [hsub, hcoeff, hg_pos]
      have htri : dist (r (p 0)) (r (p ⟨m + 1, Nat.lt_succ_of_le hm⟩)) ≤
          dist (r (p 0)) (r (p ⟨m, Nat.lt_succ_of_le hmK.le⟩)) +
            dist (r (p i.castSucc)) (r (p i.succ)) :=
        dist_triangle (r (p 0)) (r (p i.castSucc)) (r (p i.succ))
      push_cast
      linarith only [htri, hprev, hsi, hgi]
  have hK_bd := hbound K le_rfl
  have hg0 : g (r (p 0)) = ρ (r (p 0)) / 25_600_000_000 := by
    change (Nat.iterate (fun σ => chainControlRadius σ 5 (by omega)) 8 ρ) (r (p 0)) = _
    rw [heq (r (p 0))]; norm_num
  have hKr : (K : ℝ) ≤ 25_000_000_000 := by exact_mod_cast hK_le
  have hρ0 : 0 < ρ (r (p 0)) := ρ.pos _
  rw [hg0] at hK_bd
  nlinarith only [hK_bd, hKr, hρ0]

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

private lemma step1HopReach_chain_25B (D : P1BDirectPreparedData ε P OG) :
    ∀ {n : ℕ} {k l : OG.κ} (_ : step1HopReach D n k l) {x y : M}
      (_ : x ∈ step1BaseRoom D k) (_ : y ∈ step1BaseRoom D l),
      ∃ p : Fin (n + 2) → M, p 0 = x ∧ p ⟨n + 1, Nat.lt_succ_self _⟩ = y ∧
        ∀ i : Fin (n + 1), dist (r (p i.castSucc)) (r (p i.succ)) <
          gropeHeightRaisingRadius (p1bDeltaOut ε) (r (p i.castSucc))
  | 0, k, _, .refl 0 _, x, y, hx, hy =>
    ⟨![x, y], rfl, rfl, fun i => by
      fin_cases i; exact D.hN₀_small k x (interior_subset hx.1) y (interior_subset hy.1)⟩
  | n + 1, k, _, .refl _ _, x, y, hx, hy =>
    ⟨fun i => if i.1 = 0 then x else y, rfl, by simp, fun i => by
      by_cases hi : i.1 = 0
      · simp only [Fin.val_castSucc, hi, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        exact D.hN₀_small k x (interior_subset hx.1) y (interior_subset hy.1)
      · simp only [Fin.val_castSucc, hi, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          dist_self]
        exact (gropeHeightRaisingRadius (p1bDeltaOut ε)).pos _⟩
  | n + 1, k, _, .step ⟨z, hzk, hzl⟩ hlm, x, y, hx, hy => by
    obtain ⟨q, hq0, hqend, hqstep⟩ := step1HopReach_chain_25B D hlm hzl hy
    refine ⟨Fin.cons x q, rfl, by simpa [Fin.cons] using hqend, fun i => Fin.cases ?_ (fun j => ?_) i⟩
    · change dist (r x) (r (q 0)) < _; rw [hq0]
      exact D.hN₀_small k x (interior_subset hx.1) z (interior_subset hzk.1)
    · simpa [Fin.cons] using hqstep j

/-- **Tight 25B-Hop Control Diameter Theorem**: for every `2 * n + 1 ≤ 25_000_000_000`,
`step1HopRoom D n k` has control diameter `chainControlRadius (p1bDeltaOut ε) 16`! -/
theorem step1HopRoom_hasControlDiameter_25B (D : P1BDirectPreparedData ε P OG)
    {n : ℕ} (hn : 2 * n + 1 ≤ 25_000_000_000) (k : OG.κ) :
    HasControlDiameter r (chainControlRadius (p1bDeltaOut ε) 16 (by omega)) (step1HopRoom D n k) := by
  intro x hx y hy
  rcases mem_iUnion₂.mp hx with ⟨a, hka, hxa⟩
  rcases mem_iUnion₂.mp hy with ⟨b, hkb, hyb⟩
  have hab : step1HopReach D (2 * n) a b :=
    step1HopReach_mono (by omega) (step1HopReach_trans (step1HopReach_symm hka) hkb)
  obtain ⟨p, hp0, hpend, hstep⟩ := step1HopReach_chain_25B D hab hxa hyb
  have h := step1_hasControlDiameter_of_gropeChain_25B (p1bDeltaOut ε) hn p hstep
  rwa [hp0, hpend] at h

/-- **Tight 25B-Hop Local Finiteness Theorem** for `step1HopRoom D n` (`2 * n + 1 ≤ 25_000_000_000`). -/
theorem step1HopRoom_locallyFinite_25B (D : P1BDirectPreparedData ε P OG)
    {n : ℕ} (hn : 2 * n + 1 ≤ 25_000_000_000) :
    LocallyFinite (step1HopRoom D n) := by
  let δ := chainControlRadius (p1bDeltaOut ε) 16 (by omega)
  have hdiam (k : OG.κ) : HasControlDiameter r δ (step1HopRoom D n k) :=
    step1HopRoom_hasControlDiameter_25B D hn k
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
      refine (step1_locallyFinite_finite_hits D.hNlf hK_cpt).subset fun l ⟨y, hyk, hyl⟩ => ?_
      refine ⟨y, interior_subset hyl.1, ?_⟩
      have hlt := hdiam k x₀ (step1BaseRoom_subset_hopRoom D n k hx₀) y
        (step1BaseRoom_subset_hopRoom D n k hyk)
      have hd : |(r x₀).1 - (r y).1| < δ (r x₀) := by simpa [Subtype.dist_eq, Real.dist_eq] using hlt
      change (r y).1 ≤ (r x₀).1 + δ (r x₀) + 1
      linarith [(abs_lt.mp hd).1]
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

/-- Exact hop schedule for the 8-round BKKPR leapfrog `(1,1) → (8,9) → (8,8)` (height 9)
with Lemma 17.4 pushing both `C_A` and `C_B` off `Δ_ext` (`rB1 = rB + 2*rA + 1`,
`rA_sep = 8*rA + 3*rB + 5`), Lemma 17.5 (`rB_up = rA_sep + 4*rB1 + 2`), and zero-hop `Sub5`. -/
def step1RaiseHopPairExact : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
    let p := step1RaiseHopPairExact n
    let rB1 := p.2 + 2 * p.1 + 1
    let rA_sep := 8 * p.1 + 3 * p.2 + 5
    let rB_up := rA_sep + 4 * rB1 + 2
    (rB_up, rA_sep)

/-- Exact height-9 hop radius (`11_906_852_802`). -/
def step1Height9HopRadiusExact : ℕ :=
  (step1RaiseHopPairExact 8).1

lemma step1RaiseHopPairExact_ge : ∀ n : ℕ, (step1RaiseHopPairExact n).2 ≤ (step1RaiseHopPairExact n).1
  | 0 => by decide
  | n + 1 => by dsimp only [step1RaiseHopPairExact]; omega

lemma step1Height9HopRadiusExact_le : 2 * step1Height9HopRadiusExact + 1 ≤ 25_000_000_000 := by
  decide

lemma step1RaiseHopPairExact_budget {n : ℕ} (hn : n ≤ 7) :
    let p := step1RaiseHopPairExact n
    let rB1 := p.2 + 2 * p.1 + 1
    let rA_sep := 8 * p.1 + 3 * p.2 + 5
    2 * (rA_sep + 4 * rB1 + 2) + 1 ≤ 25_000_000_000 := by
  interval_cases n <;> decide

end Hop25B

#print axioms step1HopRoom_hasControlDiameter_25B
#print axioms step1HopRoom_locallyFinite_25B

end Poincare4DModern.Core
