import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_DepthTree4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1A — Sublemma 1A.6: 2-Color Adaptive `r`-Shell Separation (`9 → 7`)
(`OAI_SwarmP1BDirect_Step1_Sub6ShellSep4D`)

Unconditionally proves 2nd-level Sublemma 1A.6 (`Step1A_Sub6_ShellSep9To7`) from
`OAI_SwarmP1BDirect_Step1_Sub1Reduction4D.lean`:
- **Section 1**: Adaptive 1D `r`-shell partition `s6Pt δ_out` of width `8 * ρ(t m)` where
  `ρ := chainControlRadius δ_out 16 _` (`(1/64)`-Lipschitz, `64 * ρ ≤ δ_out`), with uniform open
  bands `s6Band δ_out m := (t m - 3 * ρ(t m), t(m+1) + 3 * ρ(t m))` (`HasControlDiameter r δ_out`,
  disjoint for `|m₁ - m₂| ≥ 2`, containing `D.N₀ k`, `W k`, and `step1_oneHop W (W k)`).
- **Section 2**: Three-phase `9 → 7` separation (Step A: Even `9 → 8` pushing Odd `9 → 9`;
  Step B: per-even-shell finite sequential `8 → 7` avoiding `Z_odd`; Step C: per-odd-shell finite
  sequential `9 → 7` avoiding `Z_even`; Step D: `step1_locallyFinite_disjoint_open_nbhds`
  intersected with `OG.obstacleWExtᶜ` → `P1BDirectHeight7PreData D`), proving
  **`step1A_sub6_shellSep9To7_uncond : Poincare4DModern.Core.Step1A_Sub6_ShellSep9To7`**.

Complete proof, strictly standard Lean foundational axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

/-! ## Section 1 — Adaptive 1D `r`-Shells of Width `8 * ρ(t m)` -/

section AdaptiveShells8

private def s6Rho (δ_out : ControlRadius) : ControlRadius :=
  chainControlRadius δ_out 16 (by omega)

private lemma s6Rho_le_div64 (δ_out : ControlRadius) (x : HalfLine) :
    s6Rho δ_out x ≤ δ_out x / 64 := by
  have h := chainControlRadius_le δ_out (N := 16) (by omega) x
  have h64 : (4 * ((16 : ℕ) : ℝ)) = 64 := by norm_num
  rwa [h64] at h

private lemma s6Rho_lip (δ_out : ControlRadius) (x y : HalfLine) :
    |s6Rho δ_out x - s6Rho δ_out y| ≤ (1 / 64 : ℝ) * dist x y := by
  have h := chainControlRadius_lipschitz δ_out (N := 16) (by omega) x y
  have h64 : (4 * ((16 : ℕ) : ℝ)) = 64 := by norm_num
  rwa [h64] at h

private lemma s6GropeRad_le_rho (δ_out : ControlRadius) (x : HalfLine) :
    gropeHeightRaisingRadius δ_out x ≤ s6Rho δ_out x :=
  (step1_gropeHeightRaisingRadius_le_chain16 δ_out (K := 1) (by omega) (by omega) x).trans
    (chainControlRadius_le_self (s6Rho δ_out) (by omega) x)

/-- Adaptive shell endpoints `t 0 = 0`, `t (m + 1) = t m + 8 * ρ (t m)`. -/
private def s6Pt (δ_out : ControlRadius) : ℕ → HalfLine
  | 0 => ⟨0, le_rfl⟩
  | m + 1 =>
    let p := s6Pt δ_out m
    ⟨p.1 + 8 * s6Rho δ_out p, by linarith [p.2, (s6Rho δ_out).pos p]⟩

private lemma s6Pt_zero (δ_out : ControlRadius) : (s6Pt δ_out 0).1 = 0 := rfl

private lemma s6Pt_succ (δ_out : ControlRadius) (m : ℕ) :
    (s6Pt δ_out (m + 1)).1 = (s6Pt δ_out m).1 + 8 * s6Rho δ_out (s6Pt δ_out m) := rfl

private lemma s6Rho_step_bounds (δ_out : ControlRadius) (m : ℕ) :
    (7 / 8 : ℝ) * s6Rho δ_out (s6Pt δ_out m) ≤ s6Rho δ_out (s6Pt δ_out (m + 1)) ∧
    s6Rho δ_out (s6Pt δ_out (m + 1)) ≤ (9 / 8 : ℝ) * s6Rho δ_out (s6Pt δ_out m) := by
  have hlip := s6Rho_lip δ_out (s6Pt δ_out (m + 1)) (s6Pt δ_out m)
  have hd : dist (s6Pt δ_out (m + 1)) (s6Pt δ_out m) = 8 * s6Rho δ_out (s6Pt δ_out m) := by
    rw [Subtype.dist_eq, Real.dist_eq, s6Pt_succ, add_sub_cancel_left,
      abs_of_pos (mul_pos (by norm_num) ((s6Rho δ_out).pos _))]
  rw [hd] at hlip
  have habs := abs_le.mp hlip
  constructor <;> linarith

private lemma s6Rho_on_shell (δ_out : ControlRadius) (m : ℕ) {z : HalfLine}
    (hlo : (s6Pt δ_out m).1 ≤ z.1) (hhi : z.1 ≤ (s6Pt δ_out (m + 1)).1) :
    s6Rho δ_out z ≤ (9 / 8 : ℝ) * s6Rho δ_out (s6Pt δ_out m) := by
  have hlip := s6Rho_lip δ_out z (s6Pt δ_out m)
  have hd : dist z (s6Pt δ_out m) ≤ 8 * s6Rho δ_out (s6Pt δ_out m) := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
    rw [s6Pt_succ] at hhi; linarith
  have habs := abs_le.mp (hlip.trans (show (1 / 64 : ℝ) * dist z (s6Pt δ_out m) ≤ (1 / 8 : ℝ) * s6Rho δ_out (s6Pt δ_out m) by linarith))
  linarith

private lemma s6Pt_unbounded (δ_out : ControlRadius) (B : ℝ) :
    ∃ m : ℕ, B < (s6Pt δ_out m).1 := by
  by_contra hnot
  push Not at hnot
  let K : Set HalfLine := {z : HalfLine | z.1 ≤ max B 0}
  have hK_cpt : IsCompact K := by
    have heq : K = Subtype.val ⁻¹' Set.Icc (0 : ℝ) (max B 0) := by
      ext z; simp [K, z.2]
    rw [heq]
    exact (Topology.IsClosedEmbedding.subtypeVal isClosed_Ici).isCompact_preimage isCompact_Icc
  obtain ⟨z₀, _, hz₀_min⟩ :=
    hK_cpt.exists_isMinOn ⟨⟨0, le_rfl⟩, le_max_right B 0⟩ (s6Rho δ_out).continuous_toFun.continuousOn
  set c : ℝ := s6Rho δ_out z₀
  have hc : 0 < c := (s6Rho δ_out).pos z₀
  have hstep : ∀ m : ℕ, (m : ℝ) * (8 * c) ≤ (s6Pt δ_out m).1 := by
    intro m
    induction m with
    | zero => simp [s6Pt_zero]
    | succ k ih =>
      rw [s6Pt_succ, Nat.cast_succ]
      have hck : c ≤ s6Rho δ_out (s6Pt δ_out k) := hz₀_min ((hnot k).trans (le_max_left B 0))
      nlinarith
  obtain ⟨m, hm⟩ := exists_nat_gt (max B 0 / (8 * c))
  have hm1 : max B 0 < (m : ℝ) * (8 * c) := (div_lt_iff₀ (by positivity)).mp hm
  linarith [hstep m, (hnot m).trans (le_max_left B 0)]

private def s6Idx (δ_out : ControlRadius) (z : HalfLine) : ℕ :=
  Nat.find (s6Pt_unbounded δ_out z.1) - 1

private lemma s6Idx_spec (δ_out : ControlRadius) (z : HalfLine) :
    (s6Pt δ_out (s6Idx δ_out z)).1 ≤ z.1 ∧ z.1 < (s6Pt δ_out (s6Idx δ_out z + 1)).1 := by
  classical
  set n := Nat.find (s6Pt_unbounded δ_out z.1)
  have hn_gt : z.1 < (s6Pt δ_out n).1 := Nat.find_spec (s6Pt_unbounded δ_out z.1)
  have hn_pos : 0 < n := by
    by_contra h0
    have h0' : n = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', s6Pt_zero] at hn_gt
    linarith [z.2]
  change (s6Pt δ_out (n - 1)).1 ≤ z.1 ∧ z.1 < (s6Pt δ_out (n - 1 + 1)).1
  rw [Nat.sub_add_cancel hn_pos]
  exact ⟨le_of_not_gt (Nat.find_min (s6Pt_unbounded δ_out z.1) (Nat.sub_lt hn_pos Nat.one_pos)), hn_gt⟩

/-- Uniform open shell band `(t m - 3 * ρ(t m), t(m+1) + 3 * ρ(t m))` covering `D.N₀ k`, `W k`,
and `step1_oneHop W (W k)` while keeping `|m₁ - m₂| ≥ 2` strictly disjoint! -/
private def s6Band (δ_out : ControlRadius) (m : ℕ) : Set HalfLine :=
  {z : HalfLine | (s6Pt δ_out m).1 - 3 * s6Rho δ_out (s6Pt δ_out m) < z.1 ∧
    z.1 < (s6Pt δ_out (m + 1)).1 + 3 * s6Rho δ_out (s6Pt δ_out m)}

private lemma isOpen_s6Band (δ_out : ControlRadius) (m : ℕ) : IsOpen (s6Band δ_out m) :=
  (isOpen_lt continuous_const continuous_subtype_val).inter
    (isOpen_lt continuous_subtype_val continuous_const)

private lemma hasControlDiameter_s6Band {M : Type*} {r : M → HalfLine}
    (δ_out : ControlRadius) (m : ℕ) :
    HasControlDiameter r δ_out (r ⁻¹' s6Band δ_out m) := by
  intro x hx y hy
  have hp := s6Pt_succ δ_out m
  have hpos := (s6Rho δ_out).pos (s6Pt δ_out m)
  have hxy : dist (r x) (r y) < 14 * s6Rho δ_out (s6Pt δ_out m) := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, hp]
  have hxm : dist (r x) (s6Pt δ_out m) ≤ 16 * s6Rho δ_out (s6Pt δ_out m) := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    constructor <;> linarith [hx.1, hx.2, hp, hpos]
  have hlip := s6Rho_lip δ_out (r x) (s6Pt δ_out m)
  have hρx : (3 / 4 : ℝ) * s6Rho δ_out (s6Pt δ_out m) ≤ s6Rho δ_out (r x) := by
    have habs := (abs_le.mp hlip).1
    linarith
  linarith [s6Rho_le_div64 δ_out (r x), hxy, hρx, hpos]

private lemma s6Band_lower_mono (δ_out : ControlRadius) :
    Monotone (fun m => (s6Pt δ_out m).1 - 3 * s6Rho δ_out (s6Pt δ_out m)) :=
  monotone_nat_of_le_succ fun k => by
    have hk := s6Pt_succ δ_out k
    have hstep := (s6Rho_step_bounds δ_out k).2
    have hpos := (s6Rho δ_out).pos (s6Pt δ_out k)
    linarith

private lemma s6Band_lower_gt_prev (δ_out : ControlRadius) (k : ℕ) :
    (s6Pt δ_out k).1 < (s6Pt δ_out (k + 1)).1 - 3 * s6Rho δ_out (s6Pt δ_out (k + 1)) := by
  have hk := s6Pt_succ δ_out k
  have hstep := (s6Rho_step_bounds δ_out k).2
  have hpos := (s6Rho δ_out).pos (s6Pt δ_out k)
  linarith

private lemma s6Band_disjoint_of_add_two_le (δ_out : ControlRadius) {m₁ m₂ : ℕ}
    (h : m₁ + 2 ≤ m₂) :
    Disjoint (s6Band δ_out m₁) (s6Band δ_out m₂) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  have hm := s6Band_lower_mono δ_out h
  have hp := s6Pt_succ δ_out (m₁ + 1)
  have hb1 := (s6Rho_step_bounds δ_out m₁).1
  have hb2 := (s6Rho_step_bounds δ_out (m₁ + 1)).2
  have hpos := (s6Rho δ_out).pos (s6Pt δ_out (m₁ + 1))
  linarith [hz₁.2, hz₂.1, hm, hp, hb1, hb2, hpos]

private lemma s6Band_disjoint_of_same_parity_ne (δ_out : ControlRadius) {m₁ m₂ : ℕ}
    (hp : m₁ % 2 = m₂ % 2) (hne : m₁ ≠ m₂) :
    Disjoint (s6Band δ_out m₁) (s6Band δ_out m₂) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact s6Band_disjoint_of_add_two_le δ_out (by omega)
  · exact (s6Band_disjoint_of_add_two_le δ_out (by omega)).symm

private lemma s6Band_mem_of_diam {M : Type*} {r : M → HalfLine} {δ_out : ControlRadius}
    {S : Set M} (hS : HasControlDiameter r (s6Rho δ_out) S) {x₀ y : M}
    (hx₀ : x₀ ∈ S) (hy : y ∈ S) :
    r y ∈ s6Band δ_out (s6Idx δ_out (r x₀)) := by
  set m := s6Idx δ_out (r x₀)
  obtain ⟨hlo, hhi⟩ := s6Idx_spec δ_out (r x₀)
  have hρx := s6Rho_on_shell δ_out m hlo hhi.le
  have hpos := (s6Rho δ_out).pos (s6Pt δ_out m)
  have hd : |(r x₀).1 - (r y).1| < s6Rho δ_out (r x₀) := by
    simpa [Subtype.dist_eq, Real.dist_eq] using hS x₀ hx₀ y hy
  have habs := abs_lt.mp hd
  exact ⟨by linarith, by linarith⟩

private lemma s6Band_mem_of_two_step {M : Type*} {r : M → HalfLine} {δ_out : ControlRadius}
    {S₁ S₂ : Set M}
    (hS₁ : HasControlDiameter r (s6Rho δ_out) S₁)
    (hS₂ : HasControlDiameter r (s6Rho δ_out) S₂)
    {x₀ z y : M} (hx₀ : x₀ ∈ S₁) (hz₁ : z ∈ S₁) (hz₂ : z ∈ S₂) (hy : y ∈ S₂) :
    r y ∈ s6Band δ_out (s6Idx δ_out (r x₀)) := by
  set m := s6Idx δ_out (r x₀)
  obtain ⟨hlo, hhi⟩ := s6Idx_spec δ_out (r x₀)
  have hp := s6Pt_succ δ_out m
  have hpos := (s6Rho δ_out).pos (s6Pt δ_out m)
  have hρx := s6Rho_on_shell δ_out m hlo hhi.le
  have hd1 : |(r x₀).1 - (r z).1| < s6Rho δ_out (r x₀) := by
    simpa [Subtype.dist_eq, Real.dist_eq] using hS₁ x₀ hx₀ z hz₁
  have hzm : dist (r z) (s6Pt δ_out m) ≤ 16 * s6Rho δ_out (s6Pt δ_out m) := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    have ha1 := abs_lt.mp hd1
    constructor <;> linarith
  have hρz : s6Rho δ_out (r z) ≤ (5 / 4 : ℝ) * s6Rho δ_out (s6Pt δ_out m) := by
    have ha := (abs_le.mp (s6Rho_lip δ_out (r z) (s6Pt δ_out m))).2
    linarith
  have hd2 : |(r z).1 - (r y).1| < s6Rho δ_out (r z) := by
    simpa [Subtype.dist_eq, Real.dist_eq] using hS₂ z hz₂ y hy
  have ha1 := abs_lt.mp hd1
  have ha2 := abs_lt.mp hd2
  exact ⟨by linarith, by linarith⟩

private lemma s6Band_locallyFinite {M : Type*} [TopologicalSpace M] {r : M → HalfLine}
    (hr : Continuous r) (δ_out : ControlRadius) {κ : Type*} (sh : κ → ℕ)
    (hfin : ∀ m : ℕ, {k : κ | sh k = m}.Finite) :
    LocallyFinite (fun k : κ => r ⁻¹' s6Band δ_out (sh k)) := by
  intro x
  let U : Set M := r ⁻¹' {z : HalfLine | z.1 < (r x).1 + 1}
  have hU_open : IsOpen U := (isOpen_lt continuous_subtype_val continuous_const).preimage hr
  have hxU : x ∈ U := by change (r x).1 < (r x).1 + 1; linarith
  obtain ⟨M₀, hM₀⟩ := s6Pt_unbounded δ_out ((r x).1 + 1)
  refine ⟨U, hU_open.mem_nhds hxU, ((Set.finite_Iic M₀).biUnion fun m _ => hfin m).subset ?_⟩
  rintro k ⟨y, hyB, hyU⟩
  refine mem_iUnion₂.mpr ⟨sh k, ?_, rfl⟩
  by_contra hgt
  simp only [Set.mem_Iic] at hgt
  have hge : M₀ + 1 ≤ sh k := by omega
  have hlow := (s6Band_lower_gt_prev δ_out M₀).trans_le (s6Band_lower_mono δ_out hge)
  have hyU' : (r y).1 < (r x).1 + 1 := hyU
  linarith [hyB.1, hlow, hM₀, hyU']

end AdaptiveShells8


section Sub6Proof

private lemma s6_cast_stage {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}
    {m n : ℕ} (h : m + 1 = n + 1) (G : SmoothModelGrope4D b (m + 1)) :
    (h ▸ G : SmoothModelGrope4D b (n + 1)).stage = G.stage := by
  have hmn : m = n := Nat.succ.inj h
  subst hmn; rfl

private lemma s6_cast_bodyCarrier {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}
    {m n : ℕ} (h : m = n) (G : SmoothModelGrope4D b m) :
    SmoothModelGrope4D.bodyCarrier (h ▸ G : SmoothModelGrope4D b n) =
      SmoothModelGrope4D.bodyCarrier G := by
  subst h; rfl

private lemma s6_cast_openCapsCarrier {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}
    {m n : ℕ} (h : m = n) (G : SmoothModelGrope4D b m) :
    SmoothModelGrope4D.openCapsCarrier (h ▸ G : SmoothModelGrope4D b n) =
      SmoothModelGrope4D.openCapsCarrier G := by
  subst h; rfl

private lemma s6_cast_children_sub {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}
    {m n : ℕ} (h : m + 1 = n + 1) (G : SmoothModelGrope4D b (m + 1)) {S : Set M}
    (hsub : ∀ j, SmoothModelGrope4D.carrier (G.childA j) ⊆ S ∧
      SmoothModelGrope4D.carrier (G.childB j) ⊆ S) :
    ∀ j, SmoothModelGrope4D.carrier ((h ▸ G : SmoothModelGrope4D b (n + 1)).childA j) ⊆ S ∧
      SmoothModelGrope4D.carrier ((h ▸ G : SmoothModelGrope4D b (n + 1)).childB j) ⊆ S := by
  have hmn : m = n := Nat.succ.inj h
  subst hmn; exact hsub

private theorem step1A_shellSep_core
    (d : ℕ)
    (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG)
    (r9 : ℕ)
    (hdiam : ∀ k, HasControlDiameter r (s6Rho (p1bDeltaOut ε)) (step1HopRoom D r9 k))
    (hW_lf : LocallyFinite (step1HopRoom D r9))
    (Gtop : ∀ k : OG.κ, SmoothModelGrope4D (OG.b_W k) (d + 3))
    (hStage : ∀ k, (Gtop k).stage = (D.G_W k).stage1)
    (hBody_pw : Pairwise fun k₁ k₂ =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (Gtop k₁)) (SmoothModelGrope4D.bodyCarrier (Gtop k₂)))
    (hOpen_body : ∀ k₁ k₂,
      Disjoint (SmoothModelGrope4D.openCapsCarrier (Gtop k₁)) (SmoothModelGrope4D.bodyCarrier (Gtop k₂)))
    (hDualA : ∀ k j, Disjoint (step1DualUnion D) (SmoothModelGrope4D.carrier ((Gtop k).childA j)))
    (hDualB : ∀ k j, Disjoint (step1DualUnion D) (SmoothModelGrope4D.carrier ((Gtop k).childB j)))
    (hCar_sub : ∀ k, SmoothModelGrope4D.carrier (Gtop k) \ Set.range (OG.b_W k).map ⊆
      step1HopRoom D r9 k) :
    ∃ (Gout : ∀ k : OG.κ, SmoothModelGrope4D (OG.b_W k) (d + 1)) (U : OG.κ → Set M),
      (∀ k, (Gout k).stage = (D.G_W k).stage1) ∧
      (∀ k, IsOpen (U k)) ∧
      (Pairwise fun k l => Disjoint (U k) (U l)) ∧
      (∀ k, U k ⊆ OG.obstacleWExtᶜ) ∧
      (∀ k, HasControlDiameter r (p1bDeltaOut ε) (U k)) ∧
      (LocallyFinite fun k => U k ∪ Set.range (OG.outerCollar k).collarMap) ∧
      (∀ k, SmoothModelGrope4D.carrier (Gout k) \ Set.range (OG.b_W k).map ⊆ U k) ∧
      (∀ k, Disjoint ((D.Q.dual k).framing '' {p : SphereS2 × ClosedD2 | p.1 ∉ Set.range (D.Q.patch k)})
        (SmoothModelGrope4D.carrier (Gout k))) ∧
      (∀ k j, Disjoint (Set.range (D.Q.dual k).framing)
        (SmoothModelGrope4D.carrier ((Gout k).childA j) ∪ SmoothModelGrope4D.carrier ((Gout k).childB j))) ∧
      (∀ k l, k ≠ l → Disjoint (Set.range (D.Q.dual k).framing)
        (SmoothModelGrope4D.carrier (Gout l))) := by
  classical
  let δ_out := p1bDeltaOut ε
  let W := step1HopRoom D r9
  have : Countable OG.κ := step1_countable_kappa D
  -- Canonical anchor `anchor k ∈ step1BaseRoom D k ⊆ D.N₀ k ∩ W k` and adaptive shell `sh k`.
  let anchor : OG.κ → M := fun k => Classical.choose (step1_stage1_anchor D k)
  have hAnc_base : ∀ k, anchor k ∈ step1BaseRoom D k :=
    fun k => Classical.choose_spec (step1_stage1_anchor D k)
  have hAnc_W : ∀ k, anchor k ∈ W k := fun k => step1BaseRoom_subset_hopRoom D r9 k (hAnc_base k)
  have hAnc_N0 : ∀ k, anchor k ∈ D.N₀ k := fun k => interior_subset (hAnc_base k).1
  let sh : OG.κ → ℕ := fun k => s6Idx δ_out (r (anchor k))
  let Band : ℕ → Set M := fun m => r ⁻¹' s6Band δ_out m
  have hBand_open : ∀ m, IsOpen (Band m) := fun m => (isOpen_s6Band δ_out m).preimage P.continuous_r
  have hW_sub_band : ∀ k, W k ⊆ Band (sh k) := fun k _ hy =>
    s6Band_mem_of_diam (hdiam k) (hAnc_W k) hy
  have hOneHop_sub_band : ∀ k, step1_oneHop W (W k) ⊆ Band (sh k) := fun k y hy => by
    rcases hy with hyW | hyU
    · exact hW_sub_band k hyW
    · rcases mem_iUnion₂.mp hyU with ⟨l, ⟨z, hzk, hzl⟩, hyl⟩
      exact s6Band_mem_of_two_step (hdiam k) (hdiam l) (hAnc_W k) hzk hzl hyl
  have hN0_sub_band : ∀ k, D.N₀ k ⊆ Band (sh k) := fun k _ hy =>
    s6Band_mem_of_diam
      (fun a ha b hb => lt_of_lt_of_le (D.hN₀_small k a ha b hb) (s6GropeRad_le_rho δ_out _))
      (hAnc_N0 k) hy
  have hSh_fin : ∀ m : ℕ, {k : OG.κ | sh k = m}.Finite := fun m =>
    (step1_locallyFinite_finite_hits hW_lf (step1_sublevel_isCompact P (s6Pt δ_out (m + 1)).1)).subset
      fun k hk => ⟨anchor k, hAnc_W k, by
        have hspec := (s6Idx_spec δ_out (r (anchor k))).2
        change (r (anchor k)).1 ≤ (s6Pt δ_out (m + 1)).1
        rw [show s6Idx δ_out (r (anchor k)) = m from hk] at hspec
        exact hspec.le⟩
  have hBand_lf : LocallyFinite (fun k => Band (sh k)) :=
    s6Band_locallyFinite P.continuous_r δ_out sh hSh_fin
  have hStage1_sub_N0 : ∀ k, (D.G_W k).stage1.toThickened.thickening ⊆ D.N₀ k := fun k =>
    ((subset_union_left.trans subset_union_left).trans
      (D.G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier).trans (D.hGW_sub k)
  have hStage1_sdiff_band : ∀ k,
      (D.G_W k).stage1.toThickened.thickening \ Set.range (OG.b_W k).map ⊆
        Band (sh k) \ OG.obstacleWExt := fun k y hy =>
    ⟨hW_sub_band k (step1BaseRoom_subset_hopRoom D r9 k (step1_stage1_sdiff_bdy_sub_baseRoom D k hy)),
      (step1_stage1_sdiff_bdy_sub_baseRoom D k hy).2⟩
  -- Shared closed obstacle `Z_base := OG.obstacleWExt ∪ step1DualUnion D`.
  let Z_base : Set M := OG.obstacleWExt ∪ step1DualUnion D
  have hZbase_cl : IsClosed Z_base := OG.isClosed_obstacleWExt.union (step1_isClosed_dualUnion D)
  let Wc : OG.κ → Set M := fun k => W k \ step1DualUnion D
  have hWc_open : ∀ k, IsOpen (Wc k) := fun k =>
    (step1HopRoom_isOpen D r9 k).sdiff (step1_isClosed_dualUnion D)
  have hWc_sub_W : ∀ k, Wc k ⊆ W k := fun _ => sdiff_subset
  have hWc_Zbase : ∀ k, Disjoint (Wc k) Z_base := fun k =>
    Disjoint.union_right
      (Set.disjoint_left.mpr fun _ hx hE => step1HopRoom_sub_ext D r9 k hx.1 hE)
      disjoint_sdiff_self_left
  have hGtop_ch_Wc : ∀ k j,
      SmoothModelGrope4D.carrier ((Gtop k).childA j) ⊆ Wc k ∧
      SmoothModelGrope4D.carrier ((Gtop k).childB j) ⊆ Wc k := fun k j =>
    ⟨fun y hy => ⟨hCar_sub k ⟨(step1_grope_child_carrier_sub_carrier (Gtop k) j).1 hy,
        Set.disjoint_left.mp (p1bStep1B_child_carrier_disj_bdy (Gtop k) j).1 hy⟩,
      Set.disjoint_right.mp (hDualA k j) hy⟩,
     fun y hy => ⟨hCar_sub k ⟨(step1_grope_child_carrier_sub_carrier (Gtop k) j).2 hy,
        Set.disjoint_left.mp (p1bStep1B_child_carrier_disj_bdy (Gtop k) j).2 hy⟩,
      Set.disjoint_right.mp (hDualB k j) hy⟩⟩
  -- **Step A**: Even/Odd split (`(0+1)+((d+1)+1) = d+3 → d+2` on Even, `d+3 → d+3` on Odd).
  let κEv := {k : OG.κ // sh k % 2 = 0}
  let κOd := {k : OG.κ // sh k % 2 ≠ 0}
  have hLF_stOd : LocallyFinite (fun l : κOd => (Gtop l.1).stage.toThickened.thickening) :=
    (D.hNlf.comp_injective Subtype.val_injective).subset fun l => by
      dsimp only [Function.comp_apply]; rw [hStage l.1]; exact hStage1_sub_N0 l.1
  have hLF_WcEv : LocallyFinite (fun k : κEv => Wc k.1) :=
    (hW_lf.subset hWc_sub_W).comp_injective Subtype.val_injective
  have hLF_WcOd : LocallyFinite (fun l : κOd => Wc l.1) :=
    (hW_lf.subset hWc_sub_W).comp_injective Subtype.val_injective
  have hFin_ev_od : ∀ k : κEv, {l : κOd | (Wc l.1 ∩ Wc k.1).Nonempty}.Finite := fun k =>
    (step1_finite_hits_of_hasControlDiameter P (hdiam k.1) hLF_WcOd).subset
      fun l ⟨x, hxl, hxk⟩ => ⟨x, hxk.1, hxl⟩
  have hNat_ev : (0 + 1) + ((d + 1) + 1) = d + 3 := by omega
  let GtopEv : ∀ k : κEv, SmoothModelGrope4D (OG.b_W k.1) ((0 + 1) + ((d + 1) + 1)) :=
    fun k => hNat_ev.symm ▸ Gtop k.1
  have hGtopEv_eq : ∀ (k : κEv), (GtopEv k).stage = (D.G_W k.1).stage1 := fun k =>
    (s6_cast_stage hNat_ev.symm (Gtop k.1)).trans (hStage k.1)
  obtain ⟨GEv1, GOd1, hEv1_st, hEv1_bd, hEv1_ch, hEv1_open, hOd1_st, hOd1_bd, hOd1_ch, hOd1_open,
      hEO_disj⟩ :=
    step1_partition_contract_and_pushOff P.orient hZbase_cl 0 (d + 1) (d + 2)
      (fun k : κEv => GtopEv k) (fun k : κEv => Wc k.1)
      (fun k => hWc_open k.1) (fun k => (step1HopRoom_disj_K D r9 k.1).mono_left sdiff_subset)
      (fun k => hWc_Zbase k.1)
      (fun k => s6_cast_children_sub hNat_ev.symm (Gtop k.1) (hGtop_ch_Wc k.1))
      (fun l : κOd => Gtop l.1) (fun l : κOd => Wc l.1)
      (fun l => hWc_open l.1) (fun l => (step1HopRoom_disj_K D r9 l.1).mono_left sdiff_subset)
      (fun l => hWc_Zbase l.1) (fun l => hGtop_ch_Wc l.1)
      (fun k₁ k₂ hne => by
        dsimp only [GtopEv]
        rw [s6_cast_bodyCarrier, s6_cast_bodyCarrier]
        exact hBody_pw (Subtype.val_injective.ne hne))
      (fun l₁ l₂ hne => hBody_pw (Subtype.val_injective.ne hne))
      (fun k l => by
        have hne : k.1 ≠ l.1 := fun h => l.2 (h ▸ k.2)
        dsimp only [GtopEv]; rw [s6_cast_bodyCarrier]; exact hBody_pw hne)
      (fun k₁ k₂ => by
        dsimp only [GtopEv]
        rw [s6_cast_openCapsCarrier, s6_cast_bodyCarrier]
        exact hOpen_body k₁.1 k₂.1)
      (fun k l => by
        dsimp only [GtopEv]; rw [s6_cast_openCapsCarrier]; exact hOpen_body k.1 l.1)
      (fun l k => by
        dsimp only [GtopEv]; rw [s6_cast_bodyCarrier]; exact hOpen_body l.1 k.1)
      (fun l₁ l₂ => hOpen_body l₁.1 l₂.1)
      hLF_WcEv hLF_WcOd
      (by
        refine (D.hNlf.subset fun k => hStage1_sub_N0 k).comp_injective Subtype.val_injective
          |>.subset fun k => ?_
        dsimp only [Function.comp_apply]
        rw [hGtopEv_eq k])
      hLF_stOd hFin_ev_od
  have hEv1_st_D : ∀ k : κEv, (GEv1 k).stage = (D.G_W k.1).stage1 :=
    fun k => (hEv1_st k).trans (hGtopEv_eq k)
  have hOd1_st_D : ∀ l : κOd, (GOd1 l).stage = (D.G_W l.1).stage1 :=
    fun l => (hOd1_st l).trans (hStage l.1)
  have hOd1_ch_sub : ∀ l : κOd, ∀ j,
      SmoothModelGrope4D.carrier ((GOd1 l).childA j) ⊆ Band (sh l.1) \ Z_base ∧
      SmoothModelGrope4D.carrier ((GOd1 l).childB j) ⊆ Band (sh l.1) \ Z_base := by
    have honeHop_le : ∀ l : κOd,
        step1_oneHop (fun k : κEv => Wc k.1) (Wc l.1) ⊆ Band (sh l.1) \ Z_base := fun l y hy => by
      have hB : y ∈ Band (sh l.1) := by
        apply hOneHop_sub_band l.1
        rcases hy with h | h
        · exact Or.inl h.1
        · rcases mem_iUnion₂.mp h with ⟨k, ⟨x, hxl, hxk⟩, hyk⟩
          exact Or.inr (mem_iUnion₂.mpr ⟨k.1, ⟨x, hxl.1, hxk.1⟩, hyk.1⟩)
      have hZ : y ∉ Z_base := by
        rcases hy with h | h
        · exact Set.disjoint_left.mp (hWc_Zbase l.1) h
        · rcases mem_iUnion₂.mp h with ⟨k, _, hyk⟩
          exact Set.disjoint_left.mp (hWc_Zbase k.1) hyk
      exact ⟨hB, hZ⟩
    intro l j
    exact ⟨(hOd1_ch l j).1.trans (honeHop_le l), (hOd1_ch l j).2.trans (honeHop_le l)⟩
  let Z_odd : Set M := ⋃ l : κOd, SmoothModelGrope4D.carrier (GOd1 l)
  have hZodd_cl : IsClosed Z_odd := by
    have hsub : ∀ l : κOd, SmoothModelGrope4D.carrier (GOd1 l) ⊆ Band (sh l.1) := fun l y hy => by
      by_cases hb : y ∈ Set.range (OG.b_W l.1).map
      · exact hN0_sub_band l.1 (hStage1_sub_N0 l.1 ((D.G_W l.1).stage1.toThickened.bdry_subset hb))
      · exact (step1_carrier_sdiff_of_stage_and_children (GOd1 l)
          (by rw [hOd1_st_D l]; exact (hStage1_sdiff_band l.1).trans sdiff_subset)
          (fun j => ⟨(hOd1_ch_sub l j).1.trans sdiff_subset, (hOd1_ch_sub l j).2.trans sdiff_subset⟩))
          ⟨hy, hb⟩
    exact ((hBand_lf.comp_injective Subtype.val_injective).subset hsub).isClosed_iUnion
      fun l => (step1_isCompact_gropeCarrier (GOd1 l)).isClosed
  -- **Step B**: Per-even-shell finite sequential separation `d + 2 → d + 1` inside `Band (2q) \ (Z_base ∪ Z_odd)`.
  have hEv_shell_ex : ∀ q : ℕ,
      ∃ Gq : ∀ k : {k : κEv // sh k.1 = 2 * q}, SmoothModelGrope4D (OG.b_W k.1.1) (d + 1),
        (∀ k, (Gq k).stage = (D.G_W k.1.1).stage1) ∧
        (∀ k j, SmoothModelGrope4D.carrier ((Gq k).childA j) ⊆ Band (2 * q) \ (Z_base ∪ Z_odd) ∧
          SmoothModelGrope4D.carrier ((Gq k).childB j) ⊆ Band (2 * q) \ (Z_base ∪ Z_odd)) ∧
        (Pairwise fun k₁ k₂ =>
          Disjoint (SmoothModelGrope4D.carrier (Gq k₁)) (SmoothModelGrope4D.carrier (Gq k₂))) := by
    intro q
    let Fib := {k : κEv // sh k.1 = 2 * q}
    have hFib_fin : Finite Fib := by
      have hs : {k : OG.κ | sh k = 2 * q}.Finite := hSh_fin (2 * q)
      have : Finite {k : OG.κ // sh k = 2 * q} := hs.to_subtype
      exact Finite.of_injective (fun x : Fib => (⟨x.1.1, x.2⟩ : {k : OG.κ // sh k = 2 * q}))
        fun a b h => Subtype.ext (Subtype.ext (Subtype.mk.inj h))
    let Room : Set M := Band (2 * q) \ (Z_base ∪ Z_odd)
    have hNat_b : (0 + 1) + (d + 1) = d + 2 := by omega
    let Gin : ∀ k : Fib, SmoothModelGrope4D (OG.b_W k.1.1) ((0 + 1) + (d + 1)) :=
      fun k => hNat_b.symm ▸ GEv1 k.1
    obtain ⟨Gq, hst, hch, hpw⟩ :=
      step1_finite_seq_contract_separate P.orient 0 d hFib_fin
        (hZbase_cl.union hZodd_cl) ((hBand_open (2 * q)).sdiff (hZbase_cl.union hZodd_cl))
        (Set.disjoint_left.mpr fun _ hx hK => hx.2 (Or.inl (Or.inl (Or.inl hK))))
        disjoint_sdiff_self_left Gin
        (fun k => by
          have hch1 : ∀ j, SmoothModelGrope4D.carrier ((GEv1 k.1).childA j) ⊆ Room ∧
              SmoothModelGrope4D.carrier ((GEv1 k.1).childB j) ⊆ Room := fun j =>
            ⟨fun y hy => ⟨k.2 ▸ hW_sub_band k.1.1 ((hEv1_ch k.1 j).1 hy).1, by
                rintro (hZ | hO)
                · exact Set.disjoint_left.mp (hWc_Zbase k.1.1) ((hEv1_ch k.1 j).1 hy) hZ
                · rcases mem_iUnion.mp hO with ⟨l, hl⟩
                  exact Set.disjoint_left.mp (hEO_disj k.1 l)
                    ((step1_grope_child_carrier_sub_carrier (GEv1 k.1) j).1 hy) hl⟩,
             fun y hy => ⟨k.2 ▸ hW_sub_band k.1.1 ((hEv1_ch k.1 j).2 hy).1, by
                rintro (hZ | hO)
                · exact Set.disjoint_left.mp (hWc_Zbase k.1.1) ((hEv1_ch k.1 j).2 hy) hZ
                · rcases mem_iUnion.mp hO with ⟨l, hl⟩
                  exact Set.disjoint_left.mp (hEO_disj k.1 l)
                    ((step1_grope_child_carrier_sub_carrier (GEv1 k.1) j).2 hy) hl⟩⟩
          exact s6_cast_children_sub hNat_b.symm (GEv1 k.1) hch1)
        (fun k₁ k₂ hne => by
          have hpw1 : Disjoint (SmoothModelGrope4D.bodyCarrier (GEv1 k₁.1))
              (SmoothModelGrope4D.bodyCarrier (GEv1 k₂.1)) := by
            refine Disjoint.mono (hEv1_bd k₁.1) (hEv1_bd k₂.1) ?_
            have hne' : k₁.1.1 ≠ k₂.1.1 := fun h => hne (Subtype.ext (Subtype.ext h))
            dsimp only [GtopEv]
            rw [s6_cast_bodyCarrier, s6_cast_bodyCarrier]
            exact hBody_pw hne'
          exact hpw1.mono (s6_cast_bodyCarrier hNat_b.symm (GEv1 k₁.1)).subset
            (s6_cast_bodyCarrier hNat_b.symm (GEv1 k₂.1)).subset)
        (fun k₁ k₂ =>
          (hEv1_open k₁.1 k₂.1).mono (s6_cast_openCapsCarrier hNat_b.symm (GEv1 k₁.1)).subset
            (s6_cast_bodyCarrier hNat_b.symm (GEv1 k₂.1)).subset)
    refine ⟨Gq, fun k => (hst k).trans ?_, hch, hpw⟩
    exact (s6_cast_stage hNat_b.symm (GEv1 k.1)).trans (hEv1_st_D k.1)
  choose GEvQ hEvQ_st hEvQ_ch hEvQ_pw using hEv_shell_ex
  let GEv2 : ∀ k : κEv, SmoothModelGrope4D (OG.b_W k.1) (d + 1) :=
    fun k => GEvQ (sh k.1 / 2) ⟨k, by have := k.2; omega⟩
  have hEv2_st : ∀ k : κEv, (GEv2 k).stage = (D.G_W k.1).stage1 := fun k => hEvQ_st _ _
  have hEv2_ch : ∀ k : κEv, ∀ j,
      SmoothModelGrope4D.carrier ((GEv2 k).childA j) ⊆ Band (sh k.1) \ (Z_base ∪ Z_odd) ∧
      SmoothModelGrope4D.carrier ((GEv2 k).childB j) ⊆ Band (sh k.1) \ (Z_base ∪ Z_odd) := fun k j => by
    have hq : 2 * (sh k.1 / 2) = sh k.1 := by have := k.2; omega
    simpa only [hq] using hEvQ_ch (sh k.1 / 2) ⟨k, hq.symm⟩ j
  have hEv2_sdiff : ∀ k : κEv,
      SmoothModelGrope4D.carrier (GEv2 k) \ Set.range (OG.b_W k.1).map ⊆
        Band (sh k.1) \ OG.obstacleWExt := fun k =>
    step1_carrier_sdiff_of_stage_and_children (GEv2 k)
      (by rw [hEv2_st k]; exact hStage1_sdiff_band k.1)
      (fun j => ⟨fun y hy => ⟨((hEv2_ch k j).1 hy).1, fun hE => ((hEv2_ch k j).1 hy).2 (Or.inl (Or.inl hE))⟩,
                 fun y hy => ⟨((hEv2_ch k j).2 hy).1, fun hE => ((hEv2_ch k j).2 hy).2 (Or.inl (Or.inl hE))⟩⟩)
  have hEv2_pw : Pairwise fun k₁ k₂ : κEv =>
      Disjoint (SmoothModelGrope4D.carrier (GEv2 k₁)) (SmoothModelGrope4D.carrier (GEv2 k₂)) := by
    intro k₁ k₂ hne
    by_cases hq : sh k₁.1 / 2 = sh k₂.1 / 2
    · have hEv2_eq : ∀ (k : κEv) {q : ℕ} (hq' : sh k.1 / 2 = q),
          GEv2 k = GEvQ q ⟨k, by have := k.2; omega⟩ := by
        intro k q hq'; subst hq'; rfl
      rw [hEv2_eq k₁ rfl, hEv2_eq k₂ hq.symm]
      exact hEvQ_pw (sh k₁.1 / 2) (fun h => hne (congrArg Subtype.val h))
    · have hsh_ne : sh k₁.1 ≠ sh k₂.1 := fun h => hq (by rw [h])
      exact step1_carrier_disj_of_sdiff_disj
        (p1bStep1B_bdyW_subset_obstacleWExt k₁.1) (p1bStep1B_bdyW_subset_obstacleWExt k₂.1)
        (OG.b_W_pw (Subtype.val_injective.ne hne))
        ((hEv2_sdiff k₁).trans fun _ h => h.2) ((hEv2_sdiff k₂).trans fun _ h => h.2)
        (((s6Band_disjoint_of_same_parity_ne δ_out (k₁.2.trans k₂.2.symm) hsh_ne).preimage r).mono
          ((hEv2_sdiff k₁).trans sdiff_subset) ((hEv2_sdiff k₂).trans sdiff_subset))
  have hEv2_disj_Od1 : ∀ (k : κEv) (l : κOd),
      Disjoint (SmoothModelGrope4D.carrier (GEv2 k)) (SmoothModelGrope4D.carrier (GOd1 l)) := by
    intro k l
    rw [Set.disjoint_left]
    rintro y (((hyS | hyBA) | hyBB) | (hyCA | hyCB)) hyl
    · have hyS' : y ∈ (GEv1 k).stage.toThickened.thickening := by
        rw [hEv1_st_D k, ← hEv2_st k]; exact hyS
      exact Set.disjoint_left.mp (hEO_disj k l) (Or.inl (Or.inl (Or.inl hyS'))) hyl
    · rcases mem_iUnion.mp hyBA with ⟨j, hj⟩
      exact ((hEv2_ch k j).1 (Or.inl hj)).2 (Or.inr (mem_iUnion.mpr ⟨l, hyl⟩))
    · rcases mem_iUnion.mp hyBB with ⟨j, hj⟩
      exact ((hEv2_ch k j).2 (Or.inl hj)).2 (Or.inr (mem_iUnion.mpr ⟨l, hyl⟩))
    · rcases mem_iUnion.mp hyCA with ⟨j, hj⟩
      exact ((hEv2_ch k j).1 (Or.inr hj)).2 (Or.inr (mem_iUnion.mpr ⟨l, hyl⟩))
    · rcases mem_iUnion.mp hyCB with ⟨j, hj⟩
      exact ((hEv2_ch k j).2 (Or.inr hj)).2 (Or.inr (mem_iUnion.mpr ⟨l, hyl⟩))
  let Z_even : Set M := ⋃ k : κEv, SmoothModelGrope4D.carrier (GEv2 k)
  have hZeven_cl : IsClosed Z_even := by
    have hsub : ∀ k : κEv, SmoothModelGrope4D.carrier (GEv2 k) ⊆ Band (sh k.1) := fun k y hy => by
      by_cases hb : y ∈ Set.range (OG.b_W k.1).map
      · exact hN0_sub_band k.1 (hStage1_sub_N0 k.1 ((D.G_W k.1).stage1.toThickened.bdry_subset hb))
      · exact (hEv2_sdiff k ⟨hy, hb⟩).1
    exact ((hBand_lf.comp_injective Subtype.val_injective).subset hsub).isClosed_iUnion
      fun k => (step1_isCompact_gropeCarrier (GEv2 k)).isClosed
  -- **Step C**: Per-odd-shell finite sequential separation `d + 3 → d + 1` inside `Band (2q+1) \ (Z_base ∪ Z_even)`.
  have hOd_shell_ex : ∀ q : ℕ,
      ∃ Gq : ∀ l : {l : κOd // sh l.1 = 2 * q + 1}, SmoothModelGrope4D (OG.b_W l.1.1) (d + 1),
        (∀ l, (Gq l).stage = (D.G_W l.1.1).stage1) ∧
        (∀ l j, SmoothModelGrope4D.carrier ((Gq l).childA j) ⊆ Band (2 * q + 1) \ (Z_base ∪ Z_even) ∧
          SmoothModelGrope4D.carrier ((Gq l).childB j) ⊆ Band (2 * q + 1) \ (Z_base ∪ Z_even)) ∧
        (Pairwise fun l₁ l₂ =>
          Disjoint (SmoothModelGrope4D.carrier (Gq l₁)) (SmoothModelGrope4D.carrier (Gq l₂))) := by
    intro q
    let Fib := {l : κOd // sh l.1 = 2 * q + 1}
    have hFib_fin : Finite Fib := by
      have hs : {k : OG.κ | sh k = 2 * q + 1}.Finite := hSh_fin (2 * q + 1)
      have : Finite {k : OG.κ // sh k = 2 * q + 1} := hs.to_subtype
      exact Finite.of_injective (fun x : Fib => (⟨x.1.1, x.2⟩ : {k : OG.κ // sh k = 2 * q + 1}))
        fun a b h => Subtype.ext (Subtype.ext (Subtype.mk.inj h))
    let Room : Set M := Band (2 * q + 1) \ (Z_base ∪ Z_even)
    have hNat_c : (1 + 1) + (d + 1) = d + 3 := by omega
    let Gin : ∀ l : Fib, SmoothModelGrope4D (OG.b_W l.1.1) ((1 + 1) + (d + 1)) :=
      fun l => hNat_c.symm ▸ GOd1 l.1
    obtain ⟨Gq, hst, hch, hpw⟩ :=
      step1_finite_seq_contract_separate P.orient 1 d hFib_fin
        (hZbase_cl.union hZeven_cl) ((hBand_open (2 * q + 1)).sdiff (hZbase_cl.union hZeven_cl))
        (Set.disjoint_left.mpr fun _ hx hK => hx.2 (Or.inl (Or.inl (Or.inl hK))))
        disjoint_sdiff_self_left Gin
        (fun l => by
          have hch1 : ∀ j, SmoothModelGrope4D.carrier ((GOd1 l.1).childA j) ⊆ Room ∧
              SmoothModelGrope4D.carrier ((GOd1 l.1).childB j) ⊆ Room := fun j =>
            ⟨fun y hy => ⟨l.2 ▸ ((hOd1_ch_sub l.1 j).1 hy).1, by
                rintro (hZ | hE)
                · exact ((hOd1_ch_sub l.1 j).1 hy).2 hZ
                · rcases mem_iUnion.mp hE with ⟨k, hk⟩
                  exact Set.disjoint_left.mp (hEv2_disj_Od1 k l.1) hk
                    ((step1_grope_child_carrier_sub_carrier (GOd1 l.1) j).1 hy)⟩,
             fun y hy => ⟨l.2 ▸ ((hOd1_ch_sub l.1 j).2 hy).1, by
                rintro (hZ | hE)
                · exact ((hOd1_ch_sub l.1 j).2 hy).2 hZ
                · rcases mem_iUnion.mp hE with ⟨k, hk⟩
                  exact Set.disjoint_left.mp (hEv2_disj_Od1 k l.1) hk
                    ((step1_grope_child_carrier_sub_carrier (GOd1 l.1) j).2 hy)⟩⟩
          exact s6_cast_children_sub hNat_c.symm (GOd1 l.1) hch1)
        (fun l₁ l₂ hne => by
          have hpw1 : Disjoint (SmoothModelGrope4D.bodyCarrier (GOd1 l₁.1))
              (SmoothModelGrope4D.bodyCarrier (GOd1 l₂.1)) := by
            rw [hOd1_bd l₁.1, hOd1_bd l₂.1]
            exact hBody_pw fun h => hne (Subtype.ext (Subtype.ext h))
          exact hpw1.mono (s6_cast_bodyCarrier hNat_c.symm (GOd1 l₁.1)).subset
            (s6_cast_bodyCarrier hNat_c.symm (GOd1 l₂.1)).subset)
        (fun l₁ l₂ =>
          (hOd1_open l₁.1 l₂.1).mono (s6_cast_openCapsCarrier hNat_c.symm (GOd1 l₁.1)).subset
            (s6_cast_bodyCarrier hNat_c.symm (GOd1 l₂.1)).subset)
    refine ⟨Gq, fun l => (hst l).trans ?_, hch, hpw⟩
    exact (s6_cast_stage hNat_c.symm (GOd1 l.1)).trans (hOd1_st_D l.1)
  choose GOdQ hOdQ_st hOdQ_ch hOdQ_pw using hOd_shell_ex
  let GOd2 : ∀ l : κOd, SmoothModelGrope4D (OG.b_W l.1) (d + 1) :=
    fun l => GOdQ (sh l.1 / 2) ⟨l, by have := l.2; omega⟩
  have hOd2_st : ∀ l : κOd, (GOd2 l).stage = (D.G_W l.1).stage1 := fun l => hOdQ_st _ _
  have hOd2_ch : ∀ l : κOd, ∀ j,
      SmoothModelGrope4D.carrier ((GOd2 l).childA j) ⊆ Band (sh l.1) \ (Z_base ∪ Z_even) ∧
      SmoothModelGrope4D.carrier ((GOd2 l).childB j) ⊆ Band (sh l.1) \ (Z_base ∪ Z_even) := fun l j => by
    have hq : 2 * (sh l.1 / 2) + 1 = sh l.1 := by have := l.2; omega
    simpa only [hq] using hOdQ_ch (sh l.1 / 2) ⟨l, hq.symm⟩ j
  have hOd2_sdiff : ∀ l : κOd,
      SmoothModelGrope4D.carrier (GOd2 l) \ Set.range (OG.b_W l.1).map ⊆
        Band (sh l.1) \ OG.obstacleWExt := fun l =>
    step1_carrier_sdiff_of_stage_and_children (GOd2 l)
      (by rw [hOd2_st l]; exact hStage1_sdiff_band l.1)
      (fun j => ⟨fun y hy => ⟨((hOd2_ch l j).1 hy).1, fun hE => ((hOd2_ch l j).1 hy).2 (Or.inl (Or.inl hE))⟩,
                 fun y hy => ⟨((hOd2_ch l j).2 hy).1, fun hE => ((hOd2_ch l j).2 hy).2 (Or.inl (Or.inl hE))⟩⟩)
  have hOd2_pw : Pairwise fun l₁ l₂ : κOd =>
      Disjoint (SmoothModelGrope4D.carrier (GOd2 l₁)) (SmoothModelGrope4D.carrier (GOd2 l₂)) := by
    intro l₁ l₂ hne
    by_cases hq : sh l₁.1 / 2 = sh l₂.1 / 2
    · have hOd2_eq : ∀ (l : κOd) {q : ℕ} (hq' : sh l.1 / 2 = q),
          GOd2 l = GOdQ q ⟨l, by have := l.2; omega⟩ := by
        intro l q hq'; subst hq'; rfl
      rw [hOd2_eq l₁ rfl, hOd2_eq l₂ hq.symm]
      exact hOdQ_pw (sh l₁.1 / 2) (fun h => hne (congrArg Subtype.val h))
    · have hpar : sh l₁.1 % 2 = sh l₂.1 % 2 := by have := l₁.2; have := l₂.2; omega
      have hsh_ne : sh l₁.1 ≠ sh l₂.1 := fun h => hq (by rw [h])
      exact step1_carrier_disj_of_sdiff_disj
        (p1bStep1B_bdyW_subset_obstacleWExt l₁.1) (p1bStep1B_bdyW_subset_obstacleWExt l₂.1)
        (OG.b_W_pw (Subtype.val_injective.ne hne))
        ((hOd2_sdiff l₁).trans fun _ h => h.2) ((hOd2_sdiff l₂).trans fun _ h => h.2)
        (((s6Band_disjoint_of_same_parity_ne δ_out hpar hsh_ne).preimage r).mono
          ((hOd2_sdiff l₁).trans sdiff_subset) ((hOd2_sdiff l₂).trans sdiff_subset))
  have hEv2_disj_Od2 : ∀ (k : κEv) (l : κOd),
      Disjoint (SmoothModelGrope4D.carrier (GEv2 k)) (SmoothModelGrope4D.carrier (GOd2 l)) := by
    intro k l
    rw [Set.disjoint_right]
    rintro y (((hyS | hyBA) | hyBB) | (hyCA | hyCB)) hyk
    · have hyS' : y ∈ (GOd1 l).stage.toThickened.thickening := by
        rw [hOd1_st_D l, ← hOd2_st l]; exact hyS
      exact Set.disjoint_left.mp (hEv2_disj_Od1 k l) hyk (Or.inl (Or.inl (Or.inl hyS')))
    · rcases mem_iUnion.mp hyBA with ⟨j, hj⟩
      exact ((hOd2_ch l j).1 (Or.inl hj)).2 (Or.inr (mem_iUnion.mpr ⟨k, hyk⟩))
    · rcases mem_iUnion.mp hyBB with ⟨j, hj⟩
      exact ((hOd2_ch l j).2 (Or.inl hj)).2 (Or.inr (mem_iUnion.mpr ⟨k, hyk⟩))
    · rcases mem_iUnion.mp hyCA with ⟨j, hj⟩
      exact ((hOd2_ch l j).1 (Or.inr hj)).2 (Or.inr (mem_iUnion.mpr ⟨k, hyk⟩))
    · rcases mem_iUnion.mp hyCB with ⟨j, hj⟩
      exact ((hOd2_ch l j).2 (Or.inr hj)).2 (Or.inr (mem_iUnion.mpr ⟨k, hyk⟩))
  -- **Step D**: Merge Even + Odd into `Gout` and isolate with `step1_locallyFinite_disjoint_open_nbhds`!
  let Gout : ∀ k : OG.κ, SmoothModelGrope4D (OG.b_W k) (d + 1) :=
    fun k => if h : sh k % 2 = 0 then GEv2 ⟨k, h⟩ else GOd2 ⟨k, h⟩
  have hOut_st : ∀ k, (Gout k).stage = (D.G_W k).stage1 := fun k => by
    dsimp only [Gout]; split_ifs with h
    · exact hEv2_st ⟨k, h⟩
    · exact hOd2_st ⟨k, h⟩
  have hOut_ch_dual : ∀ k j,
      Disjoint (step1DualUnion D) (SmoothModelGrope4D.carrier ((Gout k).childA j)) ∧
      Disjoint (step1DualUnion D) (SmoothModelGrope4D.carrier ((Gout k).childB j)) := fun k => by
    by_cases h : sh k % 2 = 0
    · have hG : Gout k = GEv2 ⟨k, h⟩ := by simp [Gout, h]
      rw [hG]
      intro j; constructor <;> rw [Set.disjoint_right] <;> intro y hy hD
      · exact ((hEv2_ch ⟨k, h⟩ j).1 hy).2 (Or.inl (Or.inr hD))
      · exact ((hEv2_ch ⟨k, h⟩ j).2 hy).2 (Or.inl (Or.inr hD))
    · have hG : Gout k = GOd2 ⟨k, h⟩ := by simp [Gout, h]
      rw [hG]
      intro j; constructor <;> rw [Set.disjoint_right] <;> intro y hy hD
      · exact ((hOd2_ch ⟨k, h⟩ j).1 hy).2 (Or.inl (Or.inr hD))
      · exact ((hOd2_ch ⟨k, h⟩ j).2 hy).2 (Or.inl (Or.inr hD))
  have hOut_sdiff : ∀ k,
      SmoothModelGrope4D.carrier (Gout k) \ Set.range (OG.b_W k).map ⊆
        Band (sh k) \ OG.obstacleWExt := fun k => by
    dsimp only [Gout]; split_ifs with h
    · exact hEv2_sdiff ⟨k, h⟩
    · exact hOd2_sdiff ⟨k, h⟩
  have hOut_sub_band : ∀ k, SmoothModelGrope4D.carrier (Gout k) ⊆ Band (sh k) := fun k y hy => by
    by_cases hb : y ∈ Set.range (OG.b_W k).map
    · exact hN0_sub_band k (hStage1_sub_N0 k ((D.G_W k).stage1.toThickened.bdry_subset hb))
    · exact (hOut_sdiff k ⟨hy, hb⟩).1
  have hOut_pw : Pairwise fun k₁ k₂ =>
      Disjoint (SmoothModelGrope4D.carrier (Gout k₁)) (SmoothModelGrope4D.carrier (Gout k₂)) := by
    intro k₁ k₂ hne
    dsimp only [Gout]; split_ifs with h1 h2 h2
    · exact hEv2_pw (fun h => hne (congrArg Subtype.val h))
    · exact hEv2_disj_Od2 ⟨k₁, h1⟩ ⟨k₂, h2⟩
    · exact (hEv2_disj_Od2 ⟨k₂, h2⟩ ⟨k₁, h1⟩).symm
    · exact hOd2_pw (fun h => hne (congrArg Subtype.val h))
  obtain ⟨O, hO_open, hO_cov, hO_sub, hO_pw⟩ :=
    step1_locallyFinite_disjoint_open_nbhds
      (fun k => SmoothModelGrope4D.carrier (Gout k))
      (fun k => Band (sh k))
      (fun k => step1_isCompact_gropeCarrier (Gout k))
      (fun k => hBand_open (sh k))
      hOut_sub_band hOut_pw (hBand_lf.subset hOut_sub_band)
  let U : OG.κ → Set M := fun k => O k \ OG.obstacleWExt
  have hU_sub_band : ∀ k, U k ⊆ Band (sh k) := fun k => sdiff_subset.trans (hO_sub k)
  refine ⟨Gout, U, hOut_st,
    fun k => (hO_open k).sdiff OG.isClosed_obstacleWExt,
    fun k₁ k₂ hne => (hO_pw hne).mono sdiff_subset sdiff_subset,
    fun _ _ h => h.2,
    fun k x hx y hy => hasControlDiameter_s6Band δ_out (sh k) x (hU_sub_band k hx) y (hU_sub_band k hy),
    step1_locallyFinite_union_pair (hBand_lf.subset hU_sub_band) OG.outerCollar_lf,
    fun k y ⟨hyC, hynb⟩ => ⟨hO_cov k hyC, (hOut_sdiff k ⟨hyC, hynb⟩).2⟩,
    fun k => ?_, fun k j => ?_, fun k l hne => ?_⟩
  · -- `dual_outside_patch_clear`
    rw [Set.disjoint_right]
    rintro y (((hyS | hyBA) | hyBB) | (hyCA | hyCB)) hyD
    · have hyS' : y ∈ (D.G_W k).stage1.toThickened.thickening := by rwa [← hOut_st k]
      exact Set.disjoint_left.mp (D.Q.dual_outside_patch_clear k) hyD (Or.inl (Or.inl hyS'))
    · rcases mem_iUnion.mp hyBA with ⟨j, hj⟩
      exact Set.disjoint_left.mp (hOut_ch_dual k j).1
        (mem_iUnion.mpr ⟨k, image_subset_range _ _ hyD⟩) (Or.inl hj)
    · rcases mem_iUnion.mp hyBB with ⟨j, hj⟩
      exact Set.disjoint_left.mp (hOut_ch_dual k j).2
        (mem_iUnion.mpr ⟨k, image_subset_range _ _ hyD⟩) (Or.inl hj)
    · rcases mem_iUnion.mp hyCA with ⟨j, hj⟩
      exact Set.disjoint_left.mp (hOut_ch_dual k j).1
        (mem_iUnion.mpr ⟨k, image_subset_range _ _ hyD⟩) (Or.inr hj)
    · rcases mem_iUnion.mp hyCB with ⟨j, hj⟩
      exact Set.disjoint_left.mp (hOut_ch_dual k j).2
        (mem_iUnion.mpr ⟨k, image_subset_range _ _ hyD⟩) (Or.inr hj)
  · -- `dual_higher_clear`
    have hk_sub : Set.range (D.Q.dual k).framing ⊆ step1DualUnion D :=
      subset_iUnion (fun l => Set.range (D.Q.dual l).framing) k
    exact Disjoint.union_right ((hOut_ch_dual k j).1.mono_left hk_sub)
      ((hOut_ch_dual k j).2.mono_left hk_sub)
  · -- `dual_foreign_clear`
    have hk_sub : Set.range (D.Q.dual k).framing ⊆ step1DualUnion D :=
      subset_iUnion (fun i => Set.range (D.Q.dual i).framing) k
    rw [Set.disjoint_right]
    rintro y (((hyS | hyBA) | hyBB) | (hyCA | hyCB)) hyD
    · have hyS' : y ∈ (D.G_W l).stage1.toThickened.thickening := by rwa [← hOut_st l]
      exact Set.disjoint_left.mp (D.Q.dual_foreign_body_clear k l hne) hyD (Or.inl (Or.inl hyS'))
    · rcases mem_iUnion.mp hyBA with ⟨j, hj⟩
      exact Set.disjoint_left.mp (hOut_ch_dual l j).1 (hk_sub hyD) (Or.inl hj)
    · rcases mem_iUnion.mp hyBB with ⟨j, hj⟩
      exact Set.disjoint_left.mp (hOut_ch_dual l j).2 (hk_sub hyD) (Or.inl hj)
    · rcases mem_iUnion.mp hyCA with ⟨j, hj⟩
      exact Set.disjoint_left.mp (hOut_ch_dual l j).1 (hk_sub hyD) (Or.inr hj)
    · rcases mem_iUnion.mp hyCB with ⟨j, hj⟩
      exact Set.disjoint_left.mp (hOut_ch_dual l j).2 (hk_sub hyD) (Or.inr hj)

private theorem step1A_shellSep_succ
    (d n8 : ℕ) (hn8 : n8 = d.succ.succ)
    (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG)
    (r9 : ℕ)
    (hdiam : ∀ k, HasControlDiameter r (s6Rho (p1bDeltaOut ε)) (step1HopRoom D r9 k))
    (hW_lf : LocallyFinite (step1HopRoom D r9))
    (Gtop : ∀ k : OG.κ, SmoothModelGrope4D (OG.b_W k) n8.succ)
    (hStage : ∀ k, (Gtop k).stage = (D.G_W k).stage1)
    (hBody_pw : Pairwise fun k₁ k₂ =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (Gtop k₁)) (SmoothModelGrope4D.bodyCarrier (Gtop k₂)))
    (hOpen_body : ∀ k₁ k₂,
      Disjoint (SmoothModelGrope4D.openCapsCarrier (Gtop k₁)) (SmoothModelGrope4D.bodyCarrier (Gtop k₂)))
    (hDualA : ∀ k j, Disjoint (step1DualUnion D) (SmoothModelGrope4D.carrier ((Gtop k).childA j)))
    (hDualB : ∀ k j, Disjoint (step1DualUnion D) (SmoothModelGrope4D.carrier ((Gtop k).childB j)))
    (hCar_sub : ∀ k, SmoothModelGrope4D.carrier (Gtop k) \ Set.range (OG.b_W k).map ⊆
      step1HopRoom D r9 k) :
    ∃ (Gout : ∀ k : OG.κ, SmoothModelGrope4D (OG.b_W k) d.succ) (U : OG.κ → Set M),
      (∀ k, (Gout k).stage = (D.G_W k).stage1) ∧
      (∀ k, IsOpen (U k)) ∧
      (Pairwise fun k l => Disjoint (U k) (U l)) ∧
      (∀ k, U k ⊆ OG.obstacleWExtᶜ) ∧
      (∀ k, HasControlDiameter r (p1bDeltaOut ε) (U k)) ∧
      (LocallyFinite fun k => U k ∪ Set.range (OG.outerCollar k).collarMap) ∧
      (∀ k, SmoothModelGrope4D.carrier (Gout k) \ Set.range (OG.b_W k).map ⊆ U k) ∧
      (∀ k, Disjoint ((D.Q.dual k).framing '' {p : SphereS2 × ClosedD2 | p.1 ∉ Set.range (D.Q.patch k)})
        (SmoothModelGrope4D.carrier (Gout k))) ∧
      (∀ k j, Disjoint (Set.range (D.Q.dual k).framing)
        (SmoothModelGrope4D.carrier ((Gout k).childA j) ∪ SmoothModelGrope4D.carrier ((Gout k).childB j))) ∧
      (∀ k l, k ≠ l → Disjoint (Set.range (D.Q.dual k).framing)
        (SmoothModelGrope4D.carrier (Gout l))) := by
  subst hn8
  exact step1A_shellSep_core d ε P OG D r9 hdiam hW_lf Gtop hStage hBody_pw hOpen_body
    hDualA hDualB hCar_sub

/-- **UNCONDITIONAL**: 2nd-level Sublemma 1A.6 (`Poincare4DModern.Core.Step1A_Sub6_ShellSep9To7`). -/
theorem step1A_sub6_shellSep9To7_uncond : Poincare4DModern.Core.Step1A_Sub6_ShellSep9To7 := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D r9 hdiam hW_lf F9
  obtain ⟨G7, U, hst, hUo, hUpw, hUext, hUsm, hUlf, hcar, hdOut, hdHi, hdFor⟩ :=
    step1A_shellSep_succ (nat_lit 6) (nat_lit 8) rfl ε P OG D r9 hdiam hW_lf
      F9.G9 F9.stage1_eq F9.body_pw F9.openCaps_disj_body
      F9.dual_higherA_clear F9.dual_higherB_clear F9.carrier_sdiff_sub
  exact ⟨⟨G7, hst, U, hUo, hUpw, hUext, hUsm, hUlf, hcar, hdOut, hdHi, hdFor⟩⟩

end Sub6Proof

#print axioms step1A_sub6_shellSep9To7_uncond

end Poincare4DModern.Core
