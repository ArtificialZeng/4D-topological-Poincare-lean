import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusTwoRoundS2_02A_TubeStretch

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Two-Round Stage-2 — Non-Circular Zero-Pre-Budget Round-2 Contraction Closer
(`BKKPR15_16Stage4_SwarmTorusTwoRoundS2_02_Round2Contraction`)

Completely eliminates the `SwarmFreshDualPreBaseBudget` circularity between Stage-1 thinning
(`S1.B.a`, `S1.ρ`) and Round-2 contraction spheres `D_round2` (built via
`exists_swarmGuide_contraction_of_capB` from Round-2 regularly homotoped B-caps `M_B` AFTER `S1`
and `S2` are constructed!).

## Main Theorems (100% Unconditional, 0 `sorry`, Standard Axioms Only)
1. **Retained-Base Open Tube & Obstacle-Free Shell (`swarmTwoRound_retainedBase_shell_clear`)**:
   Uses `(S1.B.base l).chartOK (S1.ρ l)` directly (global `InjOn` + `bijective fderiv` of
   `F_l := (S1.B.base l).F (S1.ρ l)` on `Retained_l × ClosedD2`) to produce an open embedding tube
   around any compact interior subset `P ⊆ {p₁ | ‖p₁‖ < 1/2 ∧ ∀ j, δ_l j < ‖p₁ - u_j‖}` whose
   outer normal shell `(1 < ‖u‖ < 1 + τ)` lies inside `O_small` and avoids `swarmFreshExterior OG G l`
   as well as all own Stage-1 tori and Stage-2 bodies.
2. **All-Foreign Retained-Base Radial Push-Off (`swarmTwoRound_pushOff_all_foreign_retainedBases`)**:
   Composes finitely many disjoint-support 4D tube radial-stretch diffeomorphisms (each supported
   strictly inside `O_small \ E_except l`, fixing `S1.B.swarmRetainedBase S1.ρ k` and all obstacles
   pointwise!) to push a locally straightened sphere off EVERY foreign retained base
   `S1.B.swarmRetainedBase S1.ρ l` (`l ≠ k`).
3. **Zero-Pre-Budget Fresh Dual Global Closure (`swarm_twoRound_freshDual_unconditional_of_disjoint_spheres`)**:
   For **ANY** `S1 : SwarmTorusStage1NeckHandoff Qv hLift` (NO `a_fresh`, NO `ρ_fresh`, NO pre-base
   budget!), **ANY** `S2 : SwarmTorusStage2BranchHandoff S1 (swarmGuidePieceRadius η_fill)`, and
   **ANY** `D : ∀ k, SwarmGuideContractionSphere Qv k (swarmGuideDualCoreRadius η_fill)` whose cores
   avoid Stage-1 tori and Stage-2 carriers, unconditionally emits
   `Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound G)`!
4. **Obligation 2B Round-2 Contraction Closer & Master Non-Circular Reductions**:
   - `swarm_twoRound_freshDual_of_round2_capB`
   - `swarm_twoRound_torus_v4_canon_of_disjoint_spheres`
   - `swarm_twoRound_torus_v4_canon_of_round2_capB`
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

/-! ## Section 1: Retained-Base Open Tube & Obstacle-Free Shell Lemma -/

section RetainedBaseTube

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- For ANY `S1 : SwarmTorusStage1NeckHandoff Qv hLift`, any label `l`, and any retained handle
point `p` with `‖p.1‖ < 1/2`, its image under `F_l := (S1.B.base l).F (S1.ρ l)` avoids the ENTIRE
`Set.range (Qv.Q.S.outerCollar l).collarMap` (both outer half and inner half!). -/
lemma swarmTwoRound_retainedBase_avoid_own_collar
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ)
    (p : StandardHandle)
    (hp_ret : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖)
    (hp_half : ‖(p.1 : Euc 2)‖ < 1 / 2) :
    (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) ∉ Set.range (Qv.Q.S.outerCollar l).collarMap := by
  rintro ⟨q, hq⟩
  by_cases hq_half : (1 / 2 : ℝ) ≤ ‖(q.1.1 : Euc 2)‖
  · have hcol := ((S1.B.base l).collarOK (S1.ρ l).1 (S1.ρ l).2.1 (S1.ρ l).2.2).1 p (by linarith)
    exact hcol ⟨q, hq_half, hq⟩
  · push Not at hq_half
    have hmatch := Qv.Q.inner_match l q hq_half.le
    let p_in : StandardHandle := preparedInnerHandle q hq_half.le
    have hpin_norm : ‖(p_in.1 : Euc 2)‖ = 2 * ‖(q.1.1 : Euc 2)‖ := by
      change ‖(2 : ℝ) • (q.1.1 : Euc 2)‖ = _
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hpin_ge : (1 / 2 : ℝ) ≤ ‖(p_in.1 : Euc 2)‖ := by
      have hq_lo : (1 / 4 : ℝ) ≤ ‖(q.1.1 : Euc 2)‖ := q.2
      linarith
    have hpin_ret : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖(p_in.1 : Euc 2) - (S1.C l).u j‖ := fun j => by
      have hhalf := (S1.C l).size_half (S1.δ l) j
      have htri := norm_add_le ((p_in.1 : Euc 2) - (S1.C l).u j) ((S1.C l).u j)
      rw [sub_add_cancel] at htri
      linarith
    have hpin_thin : (S1.B.base l).F (S1.ρ l) (handleToEuc4 p_in) = (Qv.Q.S.whitney l).framing p_in := by
      change (Qv.Q.S.whitney l).extMap (preparedThinMap (S1.ρ l).1 (S1.B.a l)
        (euc2ProdToEuc4 (p_in.1.1, p_in.2.1))) = _
      rw [preparedThinMap_product_eq_v3,
        thinNormalScale_eq_one (by linarith [(S1.B.a_room l).2]) (by linarith [(S1.B.a_room l).2]),
        one_smul]
      exact (Qv.Q.S.whitney l).extMap_eq p_in
    have hEq_F : (S1.B.base l).F (S1.ρ l) (handleToEuc4 p_in) =
        (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) := by
      rw [hpin_thin, ← hmatch, hq]
    have hInj := ((S1.B.base l).chartOK (S1.ρ l)).2.2.2.2.1
    have hEq_h := hInj ⟨p_in, hpin_ret, rfl⟩ ⟨p, hp_ret, rfl⟩ hEq_F
    have hEq_p : p_in = p := isEmbedding_handleToEuc4.injective hEq_h
    rw [hEq_p] at hpin_ge
    linarith

/-- For any `p` in the retained interior (`∀ j, δ_l j < ‖p.1 - u_j‖`), `F_l (handleToEuc4 p)` avoids
every Stage-1 torus `(S1.t l).torusMap j '' modelPuncturedTorus4D`. -/
lemma swarmTwoRound_retainedBase_avoid_own_tori
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ)
    (p : StandardHandle)
    (hp_strict : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖(p.1 : Euc 2) - (S1.C l).u j‖)
    (j : Fin (S1.C l).g) :
    (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) ∉ (S1.t l).torusMap j '' modelPuncturedTorus4D := by
  intro hmem
  have hp_ret : ∀ i : Fin (S1.C l).g, (S1.δ l).1 i ≤ ‖(p.1 : Euc 2) - (S1.C l).u i‖ :=
    fun i => (hp_strict i).le
  have hinter : (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) ∈
      ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {q : StandardHandle |
        ∀ i, (S1.δ l).1 i ≤ ‖(q.1 : Euc 2) - (S1.C l).u i‖})) ∩
      ((S1.t l).torusMap j '' modelPuncturedTorus4D) :=
    ⟨⟨handleToEuc4 p, ⟨p, hp_ret, rfl⟩, rfl⟩, hmem⟩
  rw [(S1.t l).hbase_inter_torus j] at hinter
  rcases hinter with ⟨_, ⟨q, hq_eq, rfl⟩, hF_eq⟩
  have hq_ret : ∀ i : Fin (S1.C l).g, (S1.δ l).1 i ≤ ‖(q.1 : Euc 2) - (S1.C l).u i‖ := fun i => by
    by_cases hij : i = j
    · subst hij; exact hq_eq.ge
    · have hgap := (S1.C l).size_gap (S1.δ l) hij
      have htri := norm_add_le ((q.1 : Euc 2) - (S1.C l).u i) ((S1.C l).u j - (q.1 : Euc 2))
      have hsub : ((q.1 : Euc 2) - (S1.C l).u i) + ((S1.C l).u j - (q.1 : Euc 2)) =
          (S1.C l).u j - (S1.C l).u i := by abel
      rw [hsub, norm_sub_rev ((S1.C l).u j) ((S1.C l).u i), norm_sub_rev ((S1.C l).u j) (q.1 : Euc 2)] at htri
      have hq_eq' : ‖(q.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j := hq_eq
      linarith
  have hInj := ((S1.B.base l).chartOK (S1.ρ l)).2.2.2.2.1
  have hEq_p : q = p := isEmbedding_handleToEuc4.injective
    (hInj ⟨q, hq_ret, rfl⟩ ⟨p, hp_ret, rfl⟩ hF_eq)
  rw [hEq_p] at hq_eq
  exact (hp_strict j).ne' hq_eq

private lemma swarmTwoRound02_torusBasisA_mem (p : attachingRegion) :
    torusBasisAMap p ∈ modelPuncturedTorus4D := by
  have hrot : ∀ x : ℝ, |x| ≤ 1 →
      (1 / 16 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * x) torusAntiE0 - torusBaseE0‖ ^ 2 := fun x hx => by
    rw [euc2_norm_sq_expand]
    simp only [PiLp.sub_apply, rotAngle2D, torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero, add_zero]
    have hcs := Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * x)
    have hcos : 0 < Real.cos ((1 / 8 : ℝ) * x) := by
      apply Real.cos_pos_of_mem_Ioo
      have ha : |(1 / 8 : ℝ) * x| ≤ 1 / 8 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
      have hpi : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
      constructor <;> linarith [abs_le.mp ha]
    nlinarith
  have hna : ‖torusAntiE0‖ = 1 := by
    have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
    nlinarith [norm_nonneg torusAntiE0]
  refine ⟨((⟨p.1.1.1, p.2⟩, ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, hna]⟩),
    ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0, by
      rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩), ⟨?_, trivial⟩, rfl⟩
  change (1 / 16 : ℝ) ≤ _ + _
  have hx0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
  linarith [hrot ((p.1.2 : Euc 2) 0) hx0, sq_nonneg ‖(p.1.1 : Euc 2) - torusBaseE0‖]

private lemma swarmTwoRound02_torusBasisB_mem (p : attachingRegion) :
    torusBasisBMap p ∈ modelPuncturedTorus4D := by
  have hrot : ∀ x : ℝ, |x| ≤ 1 →
      (1 / 16 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * x) torusAntiE0 - torusBaseE0‖ ^ 2 := fun x hx => by
    rw [euc2_norm_sq_expand]
    simp only [PiLp.sub_apply, rotAngle2D, torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero, add_zero]
    have hcs := Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * x)
    have hcos : 0 < Real.cos ((1 / 8 : ℝ) * x) := by
      apply Real.cos_pos_of_mem_Ioo
      have ha : |(1 / 8 : ℝ) * x| ≤ 1 / 8 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
      have hpi : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
      constructor <;> linarith [abs_le.mp ha]
    nlinarith
  have hna : ‖torusAntiE0‖ = 1 := by
    have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
    nlinarith [norm_nonneg torusAntiE0]
  refine ⟨((⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, hna]⟩, ⟨p.1.1.1, p.2⟩),
    ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0, by
      rw [mem_closedBall_zero_iff, norm_rotAngle2D, hna]⟩), ⟨?_, trivial⟩, rfl⟩
  change (1 / 16 : ℝ) ≤ _ + _
  have hx0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
  linarith [hrot ((p.1.2 : Euc 2) 0) hx0, sq_nonneg ‖(p.1.1 : Euc 2) - torusBaseE0‖]

/-- For any `S1`, `S2`, and `(A, hPieces)` from `swarm_guide_stage2_and_pieceControl`, the closed
obstacle `E_except l` (everything EXCEPT `S1.B.swarmRetainedBase S1.ρ l`) is closed and disjoint
from `F_l '' (P_v × ClosedD2)` for every compact `P_v ⊆ {v | ‖v‖ < 1/2 ∧ ∀ j, δ_l j < ‖v - u_j‖}`.
Produces an open embedding neighborhood `W_l` of `R_l`, smooth 2D bump `(B_v, K_v, χ)` around `P_v`,
and `τ > 0` keeping `F_l '' (K_v × closedBall 0 (1 + τ))` inside `W_l`, inside `O_small`, and
completely disjoint from `E_except l`! -/
theorem swarmTwoRound_retainedBase_shell_clear
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift)
    (S2 : SwarmTorusStage2BranchHandoff S1 (swarmGuidePieceRadius η_fill))
    (A : ∀ m, Stage2BasisAttachments (S1.T m).stage)
    (hA_eq : ∀ m j, (A m).A j = S2.GA m j)
    (hB_eq : ∀ m j, (A m).B j = S2.GB m j)
    (hPieces : Prop16_2GropePieceControl Qv.Q.toOG_twoRound S1.T A)
    (l : Qv.Q.S.κ)
    {O_small : Set M} (hO_open : IsOpen O_small) (hNl_O : S1.B.N l ⊆ O_small)
    {P_v : Set (Euc 2)} (hPv_cpt : IsCompact P_v)
    (hPv_in : ∀ v ∈ P_v, ‖v‖ < 1 / 2 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖v - (S1.C l).u j‖) :
    let OG := Qv.Q.toOG_twoRound
    let G m := (A m).grope.toSmoothModelHeight2Grope4D (A m).finiteTopCapDoublePoints
    let F_l := (S1.B.base l).F (S1.ρ l)
    let E_except : Set M :=
      swarmFreshExterior OG G l ∪
        (⋃ j, (S1.t l).torusMap j '' modelPuncturedTorus4D) ∪
        (⋃ j, (S2.GA l j).bodyCarrier) ∪ (⋃ j, (S2.GB l j).bodyCarrier)
    ∃ (W_l : Set Euc4) (B_v K_v : Set (Euc 2)) (χ : Euc 2 → ℝ) (τ : ℝ),
      IsOpen W_l ∧
      (handleToEuc4 '' {p : StandardHandle | ∀ j, (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖}) ⊆ W_l ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_l W_l ∧
      (∀ z ∈ W_l, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_l z) ∘ F_l) z)) ∧
      Set.InjOn F_l W_l ∧
      IsOpen B_v ∧ IsCompact K_v ∧ P_v ⊆ B_v ∧ B_v ⊆ K_v ∧
      (∀ v ∈ K_v, ‖v‖ < 1 / 2 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖v - (S1.C l).u j‖) ∧
      ContDiff ℝ ∞ χ ∧ (∀ v, 0 ≤ χ v ∧ χ v ≤ 1) ∧ (∀ v ∈ P_v, χ v = 1) ∧ (∀ v, v ∉ B_v → χ v = 0) ∧
      0 < τ ∧
      euc2ProdToEuc4 '' (K_v ×ˢ closedBall (0 : Euc 2) (1 + τ)) ⊆ W_l ∧
      F_l '' (euc2ProdToEuc4 '' (K_v ×ˢ closedBall (0 : Euc 2) (1 + τ))) ⊆ O_small ∧
      Disjoint (F_l '' (euc2ProdToEuc4 '' (K_v ×ˢ closedBall (0 : Euc 2) (1 + τ)))) E_except ∧
      (∀ z ∈ euc2ProdToEuc4 '' (K_v ×ˢ closedBall (0 : Euc 2) (1 + τ)),
        1 < ‖euc4SndCLM z‖ → F_l z ∉ S1.B.swarmRetainedBase S1.ρ l) := by
  classical
  let OG := Qv.Q.toOG_twoRound
  let G m := (A m).grope.toSmoothModelHeight2Grope4D (A m).finiteTopCapDoublePoints
  have hG_body (m : Qv.Q.S.κ) : (G m).toEmbeddedCappedGrope4D.bodyCarrier = (A m).grope.bodyCarrier :=
    SmoothModelGrope4D.toSmoothModelHeight2Grope4D_bodyCarrier _ _
  have hG_caps (m : Qv.Q.S.κ) : (G m).toEmbeddedCappedGrope4D.capsCarrier = (A m).grope.capsCarrier := rfl
  let F_l := (S1.B.base l).F (S1.ρ l)
  let R_l : Set Euc4 := handleToEuc4 '' {p : StandardHandle |
    ∀ j, (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖}
  let E_except : Set M :=
    swarmFreshExterior OG G l ∪
      (⋃ j, (S1.t l).torusMap j '' modelPuncturedTorus4D) ∪
      (⋃ j, (S2.GA l j).bodyCarrier) ∪ (⋃ j, (S2.GB l j).bodyCarrier)
  have hClosed_all := swarm_final_grope_closed_obstacles OG S1.T A hPieces
  have hE_cl : IsClosed E_except := by
    refine ((((hClosed_all l).2).union ?_).union ?_).union ?_
    · exact isClosed_iUnion_of_finite fun j =>
        (swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
          (((S1.t l).htor_cd j).continuousOn.mono ((S1.t l).htor_dom j))).isClosed
    · exact isClosed_iUnion_of_finite fun j => (S2.GA l j).isCompact_bodyCarrier.isClosed
    · exact isClosed_iUnion_of_finite fun j => (S2.GB l j).isCompact_bodyCarrier.isClosed
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hR_cl : IsClosed {p : StandardHandle | ∀ j, (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖} := by
    have hEq : {p : StandardHandle | ∀ j, (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖} =
        ⋂ j : Fin (S1.C l).g, {p : StandardHandle | (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖} := by
      ext p; simp
    rw [hEq]
    exact isClosed_iInter fun j => isClosed_le continuous_const
      ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
  have hR_cpt : IsCompact R_l := hR_cl.isCompact.image isEmbedding_handleToEuc4.continuous
  obtain ⟨hUF_open, hF_cd, hF_bij, hR_UF, hF_inj, hF_obs, _, _⟩ := (S1.B.base l).chartOK (S1.ρ l)
  obtain ⟨W_l, _, hWl_open, hR_Wl, hWl_UF, hWl_inj, _, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn hUF_open hR_cpt hR_UF hF_cd hF_bij hF_inj
  let V_int : Set (Euc 2) :=
    {v : Euc 2 | ‖v‖ < 1 / 2 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖v - (S1.C l).u j‖}
  have hVint_open : IsOpen V_int := by
    have hEq : V_int = ball (0 : Euc 2) (1 / 2) ∩
        ⋂ j : Fin (S1.C l).g, {v : Euc 2 | (S1.δ l).1 j < ‖v - (S1.C l).u j‖} := by
      ext v; simp [V_int, Metric.mem_ball, dist_zero_right]
    rw [hEq]
    exact isOpen_ball.inter (isOpen_iInter_of_finite fun j =>
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
  obtain ⟨B_v, K_v, χ, hBv_open, hKv_cpt, hPv_Bv, hBv_Kv, hKv_Vint, hχ_cd, hχ_bounds, hχ_one, hχ_zero⟩ :=
    exists_smooth_bump_euc2 hPv_cpt hVint_open hPv_in
  let K_block : Set Euc4 := euc2ProdToEuc4 '' (K_v ×ˢ ClosedD2)
  have hKblock_cpt : IsCompact K_block :=
    (hKv_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hKblock_sub_R : K_block ⊆ R_l := by
    rintro _ ⟨⟨v, u⟩, ⟨hv, hu⟩, rfl⟩
    have hv1 : ‖v‖ ≤ 1 := (hKv_Vint hv).1.le.trans (by norm_num)
    exact ⟨(⟨v, mem_closedBall_zero_iff.mpr hv1⟩, ⟨u, hu⟩), fun j => ((hKv_Vint hv).2 j).le, rfl⟩
  have hKblock_O : F_l '' K_block ⊆ O_small := fun y hy =>
    hNl_O (S1.B.swarmRetainedBase_sub S1.ρ l (Set.image_mono hKblock_sub_R hy))
  have hKblock_disj_tori : ∀ j : Fin (S1.C l).g,
      Disjoint (F_l '' K_block) ((S1.t l).torusMap j '' modelPuncturedTorus4D) := fun j => by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨⟨v, u⟩, ⟨hv, hu⟩, rfl⟩, rfl⟩ hmem
    have hv1 : ‖v‖ ≤ 1 := (hKv_Vint hv).1.le.trans (by norm_num)
    exact swarmTwoRound_retainedBase_avoid_own_tori S1 l
      (⟨v, mem_closedBall_zero_iff.mpr hv1⟩, ⟨u, hu⟩) (hKv_Vint hv).2 j hmem
  have hKblock_disj_GA : ∀ j : Fin (S1.T l).stage.toThickened.genus,
      Disjoint (F_l '' K_block) (S2.GA l j).bodyCarrier := fun j => by
    rw [Set.disjoint_left]
    intro y hyK hyGA
    have hyT : y ∈ (S1.T l).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq l]
      exact Or.inl (Set.image_mono hKblock_sub_R hyK)
    have hseam : y ∈ Set.range ((S1.T l).stage.toThickened.basisA j).map := by
      rw [← S2.seamA l j]; exact ⟨hyGA, hyT⟩
    obtain ⟨hG_eq, _, hA_map, _⟩ := S1.stage1_basis_props l
    rcases hseam with ⟨p, rfl⟩
    let j0 : Fin (S1.C l).g := j.cast hG_eq
    have hcast : j0.cast hG_eq.symm = j := Fin.ext rfl
    have hmem_tor : ((S1.T l).stage.toThickened.basisA j).map p ∈
        (S1.t l).torusMap j0 '' modelPuncturedTorus4D := by
      rw [← hcast, hA_map j0 p]
      exact ⟨torusBasisAMap p, swarmTwoRound02_torusBasisA_mem p, rfl⟩
    exact Set.disjoint_left.mp (hKblock_disj_tori j0) hyK hmem_tor
  have hKblock_disj_GB : ∀ j : Fin (S1.T l).stage.toThickened.genus,
      Disjoint (F_l '' K_block) (S2.GB l j).bodyCarrier := fun j => by
    rw [Set.disjoint_left]
    intro y hyK hyGB
    have hyT : y ∈ (S1.T l).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq l]
      exact Or.inl (Set.image_mono hKblock_sub_R hyK)
    have hseam : y ∈ Set.range ((S1.T l).stage.toThickened.basisB j).map := by
      rw [← S2.seamB l j]; exact ⟨hyGB, hyT⟩
    obtain ⟨hG_eq, _, _, hB_map⟩ := S1.stage1_basis_props l
    rcases hseam with ⟨p, rfl⟩
    let j0 : Fin (S1.C l).g := j.cast hG_eq
    have hcast : j0.cast hG_eq.symm = j := Fin.ext rfl
    have hmem_tor : ((S1.T l).stage.toThickened.basisB j).map p ∈
        (S1.t l).torusMap j0 '' modelPuncturedTorus4D := by
      rw [← hcast, hB_map j0 p]
      exact ⟨torusBasisBMap p, swarmTwoRound02_torusBasisB_mem p, rfl⟩
    exact Set.disjoint_left.mp (hKblock_disj_tori j0) hyK hmem_tor
  have hKblock_disj_E : Disjoint (F_l '' K_block) E_except := by
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_
      (disjoint_iUnion_right.mpr hKblock_disj_tori))
      (disjoint_iUnion_right.mpr hKblock_disj_GA))
      (disjoint_iUnion_right.mpr hKblock_disj_GB)
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_) ?_
    · exact hF_obs.mono_left (Set.image_mono hKblock_sub_R)
    · refine disjoint_iUnion_right.mpr fun m => ?_
      rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨⟨v, u⟩, ⟨hv, hu⟩, rfl⟩, rfl⟩ hCol
      have hv1 : ‖v‖ ≤ 1 := (hKv_Vint hv).1.le.trans (by norm_num)
      let p : StandardHandle := (⟨v, mem_closedBall_zero_iff.mpr hv1⟩, ⟨u, hu⟩)
      by_cases hlm : l = m
      · subst hlm
        exact swarmTwoRound_retainedBase_avoid_own_collar S1 l p
          (fun j => ((hKv_Vint hv).2 j).le) (hKv_Vint hv).1 hCol
      · exact ((S1.B.base l).collarOK (S1.ρ l).1 (S1.ρ l).2.1 (S1.ρ l).2.2).2 m hlm p hCol
    · refine disjoint_iUnion_right.mpr fun m => ?_
      rw [Set.disjoint_left]
      intro y hyK hyCap
      change y ∈ (G m).toEmbeddedCappedGrope4D.capsCarrier at hyCap
      rw [hG_caps m] at hyCap
      have hCap_split : (A m).grope.capsCarrier ⊆ (A m).grope.openCapsCarrier ∪
          ((⋃ j, (S2.GA m j).bodyCarrier) ∪ (⋃ j, (S2.GB m j).bodyCarrier)) := by
        rintro z (hA | hB)
        · rcases mem_iUnion.mp hA with ⟨j, hAA | hAB⟩
          · rcases mem_iUnion.mp hAA with ⟨r, ⟨p, rfl⟩⟩
            by_cases hp : (p.1 : Euc 2) ∈ OpenD2
            · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨j, Or.inl (mem_iUnion.mpr ⟨r, ⟨p, hp, rfl⟩⟩)⟩))
            · have hpn : ‖(p.1 : Euc 2)‖ = 1 :=
                le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
                  (le_of_not_gt fun h => hp (mem_ball_zero_iff.mpr h))
              let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hpn⟩
              have hb : (((A m).A j).childA r).disc.framing p ∈
                  Set.range (((A m).A j).stage.toThickened.basisA r).map :=
                ⟨q, ((((A m).A j).childA r).disc.agrees_boundary q).symm⟩
              refine Or.inr (Or.inl (mem_iUnion.mpr ⟨j, ?_⟩))
              rw [← hA_eq m j]; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨r, hb⟩))
          · rcases mem_iUnion.mp hAB with ⟨r, ⟨p, rfl⟩⟩
            by_cases hp : (p.1 : Euc 2) ∈ OpenD2
            · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨j, Or.inr (mem_iUnion.mpr ⟨r, ⟨p, hp, rfl⟩⟩)⟩))
            · have hpn : ‖(p.1 : Euc 2)‖ = 1 :=
                le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
                  (le_of_not_gt fun h => hp (mem_ball_zero_iff.mpr h))
              let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hpn⟩
              have hb : (((A m).A j).childB r).disc.framing p ∈
                  Set.range (((A m).A j).stage.toThickened.basisB r).map :=
                ⟨q, ((((A m).A j).childB r).disc.agrees_boundary q).symm⟩
              refine Or.inr (Or.inl (mem_iUnion.mpr ⟨j, ?_⟩))
              rw [← hA_eq m j]; exact Or.inr (mem_iUnion.mpr ⟨r, hb⟩)
        · rcases mem_iUnion.mp hB with ⟨j, hBA | hBB⟩
          · rcases mem_iUnion.mp hBA with ⟨r, ⟨p, rfl⟩⟩
            by_cases hp : (p.1 : Euc 2) ∈ OpenD2
            · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inl (mem_iUnion.mpr ⟨r, ⟨p, hp, rfl⟩⟩)⟩))
            · have hpn : ‖(p.1 : Euc 2)‖ = 1 :=
                le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
                  (le_of_not_gt fun h => hp (mem_ball_zero_iff.mpr h))
              let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hpn⟩
              have hb : (((A m).B j).childA r).disc.framing p ∈
                  Set.range (((A m).B j).stage.toThickened.basisA r).map :=
                ⟨q, ((((A m).B j).childA r).disc.agrees_boundary q).symm⟩
              refine Or.inr (Or.inr (mem_iUnion.mpr ⟨j, ?_⟩))
              rw [← hB_eq m j]; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨r, hb⟩))
          · rcases mem_iUnion.mp hBB with ⟨r, ⟨p, rfl⟩⟩
            by_cases hp : (p.1 : Euc 2) ∈ OpenD2
            · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inr (mem_iUnion.mpr ⟨r, ⟨p, hp, rfl⟩⟩)⟩))
            · have hpn : ‖(p.1 : Euc 2)‖ = 1 :=
                le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
                  (le_of_not_gt fun h => hp (mem_ball_zero_iff.mpr h))
              let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hpn⟩
              have hb : (((A m).B j).childB r).disc.framing p ∈
                  Set.range (((A m).B j).stage.toThickened.basisB r).map :=
                ⟨q, ((((A m).B j).childB r).disc.agrees_boundary q).symm⟩
              refine Or.inr (Or.inr (mem_iUnion.mpr ⟨j, ?_⟩))
              rw [← hB_eq m j]; exact Or.inr (mem_iUnion.mpr ⟨r, hb⟩)
      have hyBodyL : y ∈ (A l).grope.bodyCarrier := by
        left; left
        change y ∈ (S1.T l).stage.toThickened.thickening
        rw [S1.stage1_thickening_eq l]
        exact Or.inl (Set.image_mono hKblock_sub_R hyK)
      rcases hCap_split hyCap with hyOpen | (hyA | hyB)
      · by_cases hml : m = l
        · subst hml
          rcases hyOpen with hOA | hOB
          · rcases mem_iUnion.mp hOA with ⟨j, hj⟩
            exact Set.disjoint_left.mp ((A m).openCapsAvoidBody (.inl j)) hj hyBodyL
          · rcases mem_iUnion.mp hOB with ⟨j, hj⟩
            exact Set.disjoint_left.mp ((A m).openCapsAvoidBody (.inr j)) hj hyBodyL
        · exact Set.disjoint_left.mp (hPieces.openCapsAvoidForeignBody m l hml) hyOpen hyBodyL
      · rcases mem_iUnion.mp hyA with ⟨j, hj⟩
        by_cases hml : m = l
        · subst hml; exact Set.disjoint_left.mp (hKblock_disj_GA j) hyK hj
        · have hsub : (S2.GA m j).bodyCarrier ⊆ (A m).grope.bodyCarrier := by
            rw [← hA_eq m j]
            exact (subset_iUnion (fun j' => ((A m).A j').bodyCarrier) j).trans
              (subset_union_right.trans subset_union_left)
          exact Set.disjoint_left.mp (hPieces.bodyPairwise hml) (hsub hj) hyBodyL
      · rcases mem_iUnion.mp hyB with ⟨j, hj⟩
        by_cases hml : m = l
        · subst hml; exact Set.disjoint_left.mp (hKblock_disj_GB j) hyK hj
        · have hsub : (S2.GB m j).bodyCarrier ⊆ (A m).grope.bodyCarrier := by
            rw [← hB_eq m j]
            exact (subset_iUnion (fun j' => ((A m).B j').bodyCarrier) j).trans subset_union_right
          exact Set.disjoint_left.mp (hPieces.bodyPairwise hml) (hsub hj) hyBodyL
    · refine disjoint_iUnion_right.mpr fun ⟨m, hlm⟩ => ?_
      rw [Set.disjoint_left]
      intro y hyK hyBodyM
      change y ∈ (G m).toEmbeddedCappedGrope4D.bodyCarrier at hyBodyM
      rw [hG_body m] at hyBodyM
      have hyBodyL : y ∈ (A l).grope.bodyCarrier := by
        left; left
        change y ∈ (S1.T l).stage.toThickened.thickening
        rw [S1.stage1_thickening_eq l]
        exact Or.inl (Set.image_mono hKblock_sub_R hyK)
      exact Set.disjoint_left.mp (hPieces.bodyPairwise hlm) hyBodyL hyBodyM
  let U_good : Set Euc4 := W_l ∩ F_l ⁻¹' (O_small ∩ E_exceptᶜ)
  have hUgood_open : IsOpen U_good :=
    (hF_cd.continuousOn.mono hWl_UF).isOpen_inter_preimage hWl_open (hO_open.inter hE_cl.isOpen_compl)
  have hKblock_Ugood : K_block ⊆ U_good := fun z hz =>
    ⟨hR_Wl (hKblock_sub_R hz), hKblock_O ⟨z, hz, rfl⟩,
      Set.disjoint_left.mp hKblock_disj_E ⟨z, hz, rfl⟩⟩
  obtain ⟨d, hd_pos, hth⟩ := hKblock_cpt.exists_thickening_subset_open hUgood_open hKblock_Ugood
  let τ : ℝ := d / 2
  have hτ_pos : 0 < τ := half_pos hd_pos
  have hShell_Ugood : euc2ProdToEuc4 '' (K_v ×ˢ closedBall (0 : Euc 2) (1 + τ)) ⊆ U_good := by
    rintro _ ⟨⟨v, u⟩, ⟨hv, hu⟩, rfl⟩
    apply hth
    by_cases hu1 : ‖u‖ ≤ 1
    · exact Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (v, u),
        ⟨(v, u), ⟨hv, mem_closedBall_zero_iff.mpr hu1⟩, rfl⟩, by simpa using hd_pos⟩
    · push Not at hu1
      have hupos : 0 < ‖u‖ := by linarith
      let u0 : Euc 2 := ‖u‖⁻¹ • u
      have hu0 : u0 ∈ ClosedD2 := by
        rw [mem_closedBall_zero_iff]; dsimp only [u0]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hupos.le), inv_mul_cancel₀ hupos.ne']
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (v, u0), ⟨(v, u0), ⟨hv, hu0⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hsub := norm_euc2ProdToEuc4_sub_le v u v u0
      rw [sub_self, norm_zero, zero_add] at hsub
      have hu_diff : u - u0 = (1 - ‖u‖⁻¹) • u := by
        dsimp only [u0]; rw [sub_smul, one_smul]
      have hu_diff_norm : ‖u - u0‖ = ‖u‖ - 1 := by
        rw [hu_diff, norm_smul, Real.norm_of_nonneg (by
          have : ‖u‖⁻¹ ≤ 1 := (inv_le_one₀ hupos).mpr hu1.le; linarith)]
        rw [sub_mul, one_mul, inv_mul_cancel₀ hupos.ne']
      have hu_le : ‖u‖ ≤ 1 + τ := mem_closedBall_zero_iff.mp hu
      dsimp only [τ] at hu_le
      linarith
  refine ⟨W_l, B_v, K_v, χ, τ, hWl_open, hR_Wl, hF_cd.mono hWl_UF, fun z hz => hF_bij z (hWl_UF hz),
    hWl_inj, hBv_open, hKv_cpt, hPv_Bv, hBv_Kv, hKv_Vint, hχ_cd, hχ_bounds, hχ_one, hχ_zero,
    hτ_pos, hShell_Ugood.trans inter_subset_left,
    by rintro _ ⟨z, hz, rfl⟩; exact (hShell_Ugood hz).2.1,
    Set.disjoint_left.mpr (by rintro _ ⟨z, hz, rfl⟩; exact (hShell_Ugood hz).2.2), ?_⟩
  intro z hz hgt hmem
  rcases hmem with ⟨_, ⟨p, hp_ret, rfl⟩, hEq⟩
  have hzW : z ∈ W_l := (hShell_Ugood hz).1
  have hpW : handleToEuc4 p ∈ W_l := hR_Wl ⟨p, hp_ret, rfl⟩
  have hzeq : handleToEuc4 p = z := hWl_inj hpW hzW hEq
  rw [← hzeq] at hgt
  have h1 : ‖euc4SndCLM (handleToEuc4 p)‖ ≤ 1 := by
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).2‖ ≤ 1
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact mem_closedBall_zero_iff.mp p.2.2
  linarith

end RetainedBaseTube

/-! ## Section 2: Single-Label & All-Foreign Retained-Base Radial Push-Off -/

section ForeignPushOff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 800000 in
/-- Push a compact core set `K_core ⊆ O_small` (avoiding `outerCollar l`, Stage-1 tori on `l`, and
the retained Whitney core of `l`) completely off `S1.B.swarmRetainedBase S1.ρ l` via a global
`SmoothDiffeo4D M` fixing every point of `E_except l` (in particular, fixing every other retained
base `S1.B.swarmRetainedBase S1.ρ m`, `m ≠ l`, every collar, obstacle, cap, torus, and Stage-2
body!) and mapping `O_small` into `O_small`. -/
theorem swarmTwoRound_pushOff_single_foreign_retainedBase
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift)
    (S2 : SwarmTorusStage2BranchHandoff S1 (swarmGuidePieceRadius η_fill))
    (A : ∀ m, Stage2BasisAttachments (S1.T m).stage)
    (hA_eq : ∀ m j, (A m).A j = S2.GA m j)
    (hB_eq : ∀ m j, (A m).B j = S2.GB m j)
    (hPieces : Prop16_2GropePieceControl Qv.Q.toOG_twoRound S1.T A)
    (l : Qv.Q.S.κ)
    {O_small : Set M} (hO_open : IsOpen O_small) (hNl_O : S1.B.N l ⊆ O_small)
    {K_core : Set M} (hKcore_cpt : IsCompact K_core)
    (hKcore_whit : Disjoint K_core ((Qv.Q.S.whitney l).core ''
      {x : ClosedD2 | ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖(x : Euc 2) - (S1.C l).u j‖}))
    (hKcore_col : Disjoint K_core (Set.range (Qv.Q.S.outerCollar l).collarMap))
    (hKcore_tor : ∀ j, Disjoint K_core ((S1.t l).torusMap j '' modelPuncturedTorus4D)) :
    let OG := Qv.Q.toOG_twoRound
    let G m := (A m).grope.toSmoothModelHeight2Grope4D (A m).finiteTopCapDoublePoints
    let E_except : Set M :=
      swarmFreshExterior OG G l ∪
        (⋃ j, (S1.t l).torusMap j '' modelPuncturedTorus4D) ∪
        (⋃ j, (S2.GA l j).bodyCarrier) ∪ (⋃ j, (S2.GB l j).bodyCarrier)
    ∃ Ψ : SmoothDiffeo4D M,
      (∀ y : M, y ∈ E_except → Ψ y = y) ∧
      (∀ y : M, y ∉ O_small → Ψ y = y) ∧
      MapsTo Ψ O_small O_small ∧
      Disjoint (Ψ '' K_core) (S1.B.swarmRetainedBase S1.ρ l) := by
  classical
  let OG := Qv.Q.toOG_twoRound
  let G m := (A m).grope.toSmoothModelHeight2Grope4D (A m).finiteTopCapDoublePoints
  let F_l := (S1.B.base l).F (S1.ρ l)
  let E_except : Set M :=
    swarmFreshExterior OG G l ∪
      (⋃ j, (S1.t l).torusMap j '' modelPuncturedTorus4D) ∪
      (⋃ j, (S2.GA l j).bodyCarrier) ∪ (⋃ j, (S2.GB l j).bodyCarrier)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let H : Set StandardHandle :=
    {p : StandardHandle | (∀ j, (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖) ∧
      F_l (handleToEuc4 p) ∈ K_core}
  by_cases hH_empty : H = ∅
  · refine ⟨SmoothDiffeo4D.refl M, fun _ _ => rfl, fun _ _ => rfl, fun _ h => h, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨_, ⟨p, hp, rfl⟩, hEq⟩
    have hpH : p ∈ H := ⟨hp, by change (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) ∈ K_core; rwa [hEq]⟩
    rw [hH_empty] at hpH; exact hpH
  · have hH_ne : H.Nonempty := Set.nonempty_iff_ne_empty.mpr hH_empty
    have hF_cont : ContinuousOn F_l (handleToEuc4 '' {p : StandardHandle |
        ∀ j, (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖}) :=
      (((S1.B.base l).chartOK (S1.ρ l)).2.1.continuousOn).mono
        (((S1.B.base l).chartOK (S1.ρ l)).2.2.2.1)
    have hH_cl : IsClosed H := by
      let R_h : Set StandardHandle :=
        {p : StandardHandle | ∀ j, (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖}
      have hRh_cl : IsClosed R_h := by
        have hEq : R_h = ⋂ j : Fin (S1.C l).g,
            {p : StandardHandle | (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖} := by ext p; simp [R_h]
        rw [hEq]
        exact isClosed_iInter fun j => isClosed_le continuous_const
          ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
      have hH_eq : H = R_h ∩ (fun p : StandardHandle => F_l (handleToEuc4 p)) ⁻¹' K_core := rfl
      rw [hH_eq]
      have hcont_sub : ContinuousOn (fun p : StandardHandle => F_l (handleToEuc4 p)) R_h :=
        hF_cont.comp isEmbedding_handleToEuc4.continuous.continuousOn (fun p hp => ⟨p, hp, rfl⟩)
      exact hcont_sub.preimage_isClosed_of_isClosed hRh_cl hKcore_cpt.isClosed
    have hH_cpt : IsCompact H := hH_cl.isCompact
    have hH_props : ∀ p ∈ H, ‖(p.1 : Euc 2)‖ < 1 / 2 ∧
        (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖(p.1 : Euc 2) - (S1.C l).u j‖) ∧
        0 < ‖(p.2 : Euc 2)‖ := by
      intro p ⟨hp_ret, hp_K⟩
      refine ⟨?_, ?_, ?_⟩
      · by_contra! hge
        have hcol : F_l (handleToEuc4 p) ∈ Set.range (Qv.Q.S.outerCollar l).collarMap := by
          let s_val := thinNormalScale (S1.ρ l).1 (2 * S1.B.a l) (2 * ‖(p.1 : Euc 2)‖)
          have hρ_le1 : (S1.ρ l).1 ≤ 1 := (S1.ρ l).2.2.trans (S1.B.base l).ρmax_le
          have hs0 : 0 ≤ s_val := (S1.ρ l).2.1.le.trans (thinNormalScale_bounds hρ_le1 _).1
          have hs1 : s_val ≤ 1 := (thinNormalScale_bounds hρ_le1 _).2
          let v' : ClosedD2 := ⟨s_val • p.2.1, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_of_nonneg hs0]
            exact (mul_le_of_le_one_right hs0 (mem_closedBall_zero_iff.mp p.2.2)).trans hs1)⟩
          have hEq : F_l (handleToEuc4 p) = (Qv.Q.S.whitney l).framing (p.1, v') := by
            change (Qv.Q.S.whitney l).extMap (preparedThinMap (S1.ρ l).1 (S1.B.a l)
              (euc2ProdToEuc4 (p.1.1, p.2.1))) = _
            rw [preparedThinMap_product_eq_v3]
            exact (Qv.Q.S.whitney l).extMap_eq (p.1, v')
          rw [hEq]
          exact Qv.Q.protected_band_subset_collar l ⟨(p.1, v'), hge, rfl⟩
        exact Set.disjoint_left.mp hKcore_col hp_K hcol
      · intro j
        refine lt_of_le_of_ne (hp_ret j) (fun hEq => ?_)
        have hmem : F_l (handleToEuc4 p) ∈
            F_l '' (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j}) :=
          ⟨handleToEuc4 p, ⟨p, hEq.symm, rfl⟩, rfl⟩
        rw [← (S1.t l).hbase_inter_torus j] at hmem
        exact Set.disjoint_left.mp (hKcore_tor j) hp_K hmem.2
      · by_contra! hle
        have hp20 : (p.2 : Euc 2) = 0 := norm_le_zero_iff.mp hle
        have hcore : F_l (handleToEuc4 p) = (Qv.Q.S.whitney l).core p.1 := by
          change (Qv.Q.S.whitney l).extMap (preparedThinMap (S1.ρ l).1 (S1.B.a l)
            (euc2ProdToEuc4 (p.1.1, p.2.1))) = _
          rw [preparedThinMap_product_eq_v3, hp20, smul_zero]
          exact (Qv.Q.S.whitney l).extMap_eq (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
        exact Set.disjoint_left.mp hKcore_whit hp_K ⟨p.1, hp_ret, hcore.symm⟩
    obtain ⟨p_min, hp_min_H, hMin⟩ := hH_cpt.exists_isMinOn hH_ne
      ((continuous_subtype_val.comp continuous_snd).norm).continuousOn
    let ε_min : ℝ := ‖(p_min.2 : Euc 2)‖
    have hε_min_pos : 0 < ε_min := (hH_props p_min hp_min_H).2.2
    have hMin_le : ∀ p ∈ H, ε_min ≤ ‖(p.2 : Euc 2)‖ := fun p hp => hMin hp
    let P_v : Set (Euc 2) := (fun p : StandardHandle => (p.1 : Euc 2)) '' H
    have hPv_cpt : IsCompact P_v := hH_cpt.image (continuous_subtype_val.comp continuous_fst)
    have hPv_in : ∀ v ∈ P_v, ‖v‖ < 1 / 2 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖v - (S1.C l).u j‖ := by
      rintro _ ⟨p, hp, rfl⟩; exact ⟨(hH_props p hp).1, (hH_props p hp).2.1⟩
    obtain ⟨W_l, B_v, K_v, χ, τ, hWl_open, _, hFl_cd, hFl_bij, hWl_inj,
      hBv_open, hKv_cpt, hPv_Bv, hBv_Kv, hKv_in, hχ_cd, hχ_bounds, hχ_one, hχ_zero,
      hτ_pos, hShell_Wl, hShell_O, hShell_E, hShell_out⟩ :=
      swarmTwoRound_retainedBase_shell_clear S1 S2 A hA_eq hB_eq hPieces l hO_open hNl_O hPv_cpt hPv_in
    let R_mid : ℝ := 1 + τ / 2
    let R_out : ℝ := 1 + τ
    obtain ⟨Ξ, r_n, hrn_pos, hrn_le, _, hΞ_supp, hΞ_norm, _, hΞ_push⟩ :=
      exists_swarmTwoRound_tubeRadialStretch4D hχ_cd hχ_bounds hχ_zero
        (R_mid := R_mid) (R_out := R_out) (r_req := ε_min / 2)
        (by dsimp only [R_mid]; linarith) (by dsimp only [R_mid, R_out]; linarith) (half_pos hε_min_pos)
    let B_dom : Set Euc4 := euc2ProdToEuc4 '' (B_v ×ˢ ball (0 : Euc 2) R_out)
    let K_supp : Set Euc4 := euc2ProdToEuc4 '' (K_v ×ˢ closedBall (0 : Euc 2) R_out)
    have hBdom_open : IsOpen B_dom := by
      have hEq : B_dom = euc4ToEuc2Prod ⁻¹' (B_v ×ˢ ball (0 : Euc 2) R_out) := by
        ext z; constructor
        · rintro ⟨⟨v, u⟩, hvu, rfl⟩; simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hvu
        · intro hz; exact ⟨euc4ToEuc2Prod z, hz, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      rw [hEq]; exact (hBv_open.prod isOpen_ball).preimage euc4ToEuc2Prod_contDiff.continuous
    have hKsupp_cpt : IsCompact K_supp :=
      (hKv_cpt.prod (isCompact_closedBall (0 : Euc 2) R_out)).image euc2ProdToEuc4CLM.continuous
    have hBK : B_dom ⊆ K_supp := Set.image_mono (Set.prod_mono hBv_Kv ball_subset_closedBall)
    have hΞ_id : ∀ z, z ∉ B_dom → Ξ.toEquiv z = z := fun z hz => by
      apply hΞ_supp z
      by_contra hnot; push Not at hnot
      apply hz
      exact ⟨(euc4FstCLM z, euc4SndCLM z), ⟨hnot.1, mem_ball_zero_iff.mpr hnot.2⟩,
        euc2ProdToEuc4_euc4ToEuc2Prod z⟩
    obtain ⟨Ψ, hΨ_K, hΨ_out, hΨ_maps⟩ :=
      exists_smoothDiffeo4D_of_compact_supported hWl_open hBdom_open hKsupp_cpt hBK hShell_Wl
        hFl_cd hFl_bij hWl_inj Ξ hΞ_id
    have hB_img_sub : F_l '' B_dom ⊆ F_l '' K_supp := Set.image_mono hBK
    refine ⟨Ψ, ?_, ?_, ?_, ?_⟩
    · intro y hyE
      exact hΨ_out y fun hyB => Set.disjoint_left.mp hShell_E (hB_img_sub hyB) hyE
    · intro y hyO
      exact hΨ_out y fun hyB => hyO (hShell_O (hB_img_sub hyB))
    · intro y hyO
      by_cases hyB : y ∈ F_l '' B_dom
      · exact hShell_O (hB_img_sub (hΨ_maps hyB))
      · rwa [hΨ_out y hyB]
    · rw [Set.disjoint_left]
      rintro _ ⟨y, hyK, rfl⟩ hyRet
      by_cases hyB : y ∈ F_l '' B_dom
      · rcases hyB with ⟨z, hzB, rfl⟩
        rw [hΨ_K z (hBK hzB)] at hyRet
        have hΞz_K : Ξ.toEquiv z ∈ K_supp := by
          have : Ξ.toEquiv z ∈ B_dom := by
            by_contra hnot
            exact hnot ((Ξ.toEquiv.injective (hΞ_id (Ξ.toEquiv z) hnot)).symm ▸ hzB)
          exact hBK this
        by_cases hnorm1 : 1 < ‖euc4SndCLM z‖
        · exact hShell_out (Ξ.toEquiv z) hΞz_K (hnorm1.trans_le (hΞ_norm z)) hyRet
        · push Not at hnorm1
          rcases hzB with ⟨⟨v, u⟩, ⟨hvB, _⟩, rfl⟩
          have hu1 : ‖u‖ ≤ 1 := by
            simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hnorm1
          have hvK : v ∈ K_v := hBv_Kv hvB
          let p : StandardHandle :=
            (⟨v, mem_closedBall_zero_iff.mpr ((hKv_in v hvK).1.le.trans (by norm_num))⟩,
             ⟨u, mem_closedBall_zero_iff.mpr hu1⟩)
          have hpH : p ∈ H := ⟨fun j => ((hKv_in v hvK).2 j).le, hyK⟩
          have hχ1 : χ v = 1 := hχ_one v ⟨p, hpH, rfl⟩
          have hu_ge : ε_min ≤ ‖u‖ := hMin_le p hpH
          have hlt_u : (1 / R_mid) * r_n < ‖u‖ := by
            have h1R : 1 / R_mid ≤ 1 := div_le_one_of_le₀ (by dsimp only [R_mid]; linarith) (by dsimp only [R_mid]; linarith)
            have h1 : (1 / R_mid) * r_n ≤ r_n := mul_le_of_le_one_left hrn_pos.le h1R
            linarith
          have hpush : 1 < ‖euc4SndCLM (Ξ.toEquiv (euc2ProdToEuc4 (v, u)))‖ :=
            hΞ_push v u 1 hχ1 zero_lt_one (by dsimp only [R_mid]; linarith) hlt_u
          exact hShell_out _ hΞz_K hpush hyRet
      · rw [hΨ_out y hyB] at hyRet
        rcases hyRet with ⟨_, ⟨p, hp_ret, rfl⟩, hEq⟩
        have hpH : p ∈ H := ⟨hp_ret, by change (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) ∈ K_core; rwa [hEq]⟩
        have hvB : (p.1 : Euc 2) ∈ B_v := hPv_Bv ⟨p, hpH, rfl⟩
        have huB : (p.2 : Euc 2) ∈ ball (0 : Euc 2) R_out :=
          mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp p.2.2).trans_lt (by dsimp only [R_out]; linarith))
        exact hyB ⟨handleToEuc4 p, ⟨(p.1.1, p.2.1), ⟨hvB, huB⟩, rfl⟩, hEq⟩

set_option maxHeartbeats 800000 in
/-- Compose single-label push-offs over ALL finitely many foreign labels `l ∈ S_hit` (`l ≠ k`),
yielding ONE global `SmoothDiffeo4D M` fixing `S1.B.swarmRetainedBase S1.ρ k` and all obstacles
(collars, caps, Stage-1 tori, Stage-2 bodies) pointwise, preserving `O_small`, and pushing compact
`K_core` completely off EVERY foreign retained base `S1.B.swarmRetainedBase S1.ρ l` (`l ≠ k`)! -/
theorem swarmTwoRound_pushOff_all_foreign_retainedBases
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift)
    (S2 : SwarmTorusStage2BranchHandoff S1 (swarmGuidePieceRadius η_fill))
    (A : ∀ m, Stage2BasisAttachments (S1.T m).stage)
    (hA_eq : ∀ m j, (A m).A j = S2.GA m j)
    (hB_eq : ∀ m j, (A m).B j = S2.GB m j)
    (hPieces : Prop16_2GropePieceControl Qv.Q.toOG_twoRound S1.T A)
    (k : Qv.Q.S.κ)
    {O_small : Set M} (hO_open : IsOpen O_small)
    (S_hit : Finset Qv.Q.S.κ)
    (hS_ne : ∀ l ∈ S_hit, l ≠ k)
    (hS_O : ∀ l ∈ S_hit, S1.B.N l ⊆ O_small)
    {K_core : Set M} (hKcore_cpt : IsCompact K_core)
    (hKcore_O : K_core ⊆ O_small)
    (hKcore_obs : Disjoint K_core (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hKcore_col : ∀ m, Disjoint K_core (Set.range (Qv.Q.S.outerCollar m).collarMap))
    (hKcore_caps : ∀ m, Disjoint K_core ((A m).grope.capsCarrier))
    (hKcore_tor : ∀ m j, Disjoint K_core ((S1.t m).torusMap j '' modelPuncturedTorus4D))
    (hKcore_s2 : ∀ m j, Disjoint K_core ((S2.GA m j).bodyCarrier ∪ (S2.GB m j).bodyCarrier))
    (hKcore_whit_for : ∀ l, l ≠ k → Disjoint K_core ((Qv.Q.S.whitney l).core ''
      {x : ClosedD2 | ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖(x : Euc 2) - (S1.C l).u j‖}))
    (hKcore_unhit : ∀ l, l ≠ k → l ∉ S_hit → Disjoint K_core (S1.B.swarmRetainedBase S1.ρ l)) :
    let OG := Qv.Q.toOG_twoRound
    let G m := (A m).grope.toSmoothModelHeight2Grope4D (A m).finiteTopCapDoublePoints
    ∃ Ψ : SmoothDiffeo4D M,
      (∀ y ∈ S1.B.swarmRetainedBase S1.ρ k, Ψ y = y) ∧
      (∀ y ∈ stage3WhitneyObstacle P Qv.Q.S.F', Ψ y = y) ∧
      MapsTo Ψ O_small O_small ∧
      Ψ '' K_core ⊆ O_small ∧
      Disjoint (Ψ '' K_core) (swarmFreshExterior OG G k) ∧
      (∀ j, Disjoint (Ψ '' K_core) ((S1.t k).torusMap j '' modelPuncturedTorus4D)) ∧
      (∀ j, Disjoint (Ψ '' K_core) ((S2.GA k j).bodyCarrier ∪ (S2.GB k j).bodyCarrier)) := by
  classical
  let OG := Qv.Q.toOG_twoRound
  let G m := (A m).grope.toSmoothModelHeight2Grope4D (A m).finiteTopCapDoublePoints
  have hG_body (m : Qv.Q.S.κ) : (G m).toEmbeddedCappedGrope4D.bodyCarrier = (A m).grope.bodyCarrier :=
    SmoothModelGrope4D.toSmoothModelHeight2Grope4D_bodyCarrier _ _
  have hG_caps (m : Qv.Q.S.κ) : (G m).toEmbeddedCappedGrope4D.capsCarrier = (A m).grope.capsCarrier := rfl
  let E_thin : Set M :=
    OG.obstacleW ∪ (⋃ m, Set.range (OG.outerCollar m).collarMap) ∪
      (⋃ m, (G m).toEmbeddedCappedGrope4D.capsCarrier) ∪
      (⋃ m, ⋃ j, (S1.t m).torusMap j '' modelPuncturedTorus4D) ∪
      (⋃ m, ⋃ j, (S2.GA m j).bodyCarrier ∪ (S2.GB m j).bodyCarrier)
  have hEthin_in_Eexcept (l : Qv.Q.S.κ) :
      E_thin ⊆ swarmFreshExterior OG G l ∪
        (⋃ j, (S1.t l).torusMap j '' modelPuncturedTorus4D) ∪
        (⋃ j, (S2.GA l j).bodyCarrier) ∪ (⋃ j, (S2.GB l j).bodyCarrier) := by
    rintro y ((((hObs | hCol) | hCap) | hTor) | hS2)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hObs)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hCol)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hCap))))
    · rcases mem_iUnion.mp hTor with ⟨m, hm⟩
      by_cases hml : m = l
      · subst hml; exact Or.inl (Or.inl (Or.inr hm))
      · refine Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨m, Ne.symm hml⟩, ?_⟩))))
        change y ∈ (G m).toEmbeddedCappedGrope4D.bodyCarrier
        rw [hG_body m]
        left; left
        change y ∈ (S1.T m).stage.toThickened.thickening
        rw [S1.stage1_thickening_eq m]
        exact Or.inr hm
    · rcases mem_iUnion.mp hS2 with ⟨m, hm⟩
      rcases mem_iUnion.mp hm with ⟨j, hjA | hjB⟩
      · by_cases hml : m = l
        · subst hml; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hjA⟩))
        · refine Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨m, Ne.symm hml⟩, ?_⟩))))
          change y ∈ (G m).toEmbeddedCappedGrope4D.bodyCarrier
          rw [hG_body m]
          left; right; refine mem_iUnion.mpr ⟨j, ?_⟩
          change y ∈ ((A m).A j).bodyCarrier; rwa [hA_eq m j]
      · by_cases hml : m = l
        · subst hml; exact Or.inr (mem_iUnion.mpr ⟨j, hjB⟩)
        · refine Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨m, Ne.symm hml⟩, ?_⟩))))
          change y ∈ (G m).toEmbeddedCappedGrope4D.bodyCarrier
          rw [hG_body m]
          right; refine mem_iUnion.mpr ⟨j, ?_⟩
          change y ∈ ((A m).B j).bodyCarrier; rwa [hB_eq m j]
  have hRet_in_Eexcept (l m : Qv.Q.S.κ) (hlm : l ≠ m) :
      S1.B.swarmRetainedBase S1.ρ m ⊆ swarmFreshExterior OG G l ∪
        (⋃ j, (S1.t l).torusMap j '' modelPuncturedTorus4D) ∪
        (⋃ j, (S2.GA l j).bodyCarrier) ∪ (⋃ j, (S2.GB l j).bodyCarrier) := by
    intro y hy
    refine Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨m, hlm⟩, ?_⟩))))
    change y ∈ (G m).toEmbeddedCappedGrope4D.bodyCarrier
    rw [hG_body m]
    left; left
    change y ∈ (S1.T m).stage.toThickened.thickening
    rw [S1.stage1_thickening_eq m]
    exact Or.inl hy
  have hWhitRet_sub_Ret (m : Qv.Q.S.κ) :
      (Qv.Q.S.whitney m).core ''
        {x : ClosedD2 | ∀ j : Fin (S1.C m).g, (S1.δ m).1 j ≤ ‖(x : Euc 2) - (S1.C m).u j‖} ⊆
      S1.B.swarmRetainedBase S1.ρ m := by
    rintro _ ⟨x, hx, rfl⟩
    let p : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    refine ⟨handleToEuc4 p, ⟨p, hx, rfl⟩, ?_⟩
    change (Qv.Q.S.whitney m).extMap (preparedThinMap (S1.ρ m).1 (S1.B.a m)
      (euc2ProdToEuc4 (x.1, 0))) = (Qv.Q.S.whitney m).core x
    rw [preparedThinMap_product_eq_v3, smul_zero]
    exact (Qv.Q.S.whitney m).extMap_eq p
  -- Induct on finite subsets `s ⊆ S_hit`:
  have hInd : ∀ s : Finset Qv.Q.S.κ, (∀ l ∈ s, l ≠ k) → (∀ l ∈ s, S1.B.N l ⊆ O_small) →
      ∃ Ψ : SmoothDiffeo4D M,
        (∀ y ∈ S1.B.swarmRetainedBase S1.ρ k, Ψ y = y) ∧
        (∀ y ∈ E_thin, Ψ y = y) ∧
        (∀ m, m ∉ s → ∀ y ∈ S1.B.swarmRetainedBase S1.ρ m, Ψ y = y) ∧
        MapsTo Ψ O_small O_small ∧
        (∀ l ∈ s, Disjoint (Ψ '' K_core) (S1.B.swarmRetainedBase S1.ρ l)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ _
      exact ⟨SmoothDiffeo4D.refl M, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl,
        fun _ h => h, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert l s hls ih =>
      intro hne_ins hO_ins
      have hne_s : ∀ m ∈ s, m ≠ k := fun m hm => hne_ins m (Finset.mem_insert_of_mem hm)
      have hO_s : ∀ m ∈ s, S1.B.N m ⊆ O_small := fun m hm => hO_ins m (Finset.mem_insert_of_mem hm)
      obtain ⟨Ψ₁, hΨ₁_k, hΨ₁_E, hΨ₁_rest, hΨ₁_O, hΨ₁_disj⟩ := ih hne_s hO_s
      have hlk : l ≠ k := hne_ins l (Finset.mem_insert_self l s)
      have hNl_O : S1.B.N l ⊆ O_small := hO_ins l (Finset.mem_insert_self l s)
      have hK1_cpt : IsCompact (Ψ₁ '' K_core) := hKcore_cpt.image Ψ₁.continuous
      have hK1_whit : Disjoint (Ψ₁ '' K_core) ((Qv.Q.S.whitney l).core ''
          {x : ClosedD2 | ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖(x : Euc 2) - (S1.C l).u j‖}) := by
        rw [Set.disjoint_left]
        rintro _ ⟨y, hyK, rfl⟩ hyW
        have hfix : Ψ₁ (Ψ₁ y) = Ψ₁ y := hΨ₁_rest l hls (Ψ₁ y) (hWhitRet_sub_Ret l hyW)
        have hy_eq : Ψ₁ y = y := Ψ₁.injective hfix
        rw [hy_eq] at hyW
        exact Set.disjoint_left.mp (hKcore_whit_for l hlk) hyK hyW
      have hK1_col : Disjoint (Ψ₁ '' K_core) (Set.range (Qv.Q.S.outerCollar l).collarMap) := by
        rw [Set.disjoint_left]
        rintro _ ⟨y, hyK, rfl⟩ hyC
        have hfix : Ψ₁ (Ψ₁ y) = Ψ₁ y :=
          hΨ₁_E (Ψ₁ y) (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hyC⟩)))))
        have hy_eq : Ψ₁ y = y := Ψ₁.injective hfix
        rw [hy_eq] at hyC
        exact Set.disjoint_left.mp (hKcore_col l) hyK hyC
      have hK1_tor : ∀ j, Disjoint (Ψ₁ '' K_core) ((S1.t l).torusMap j '' modelPuncturedTorus4D) := by
        intro j
        rw [Set.disjoint_left]
        rintro _ ⟨y, hyK, rfl⟩ hyT
        have hfix : Ψ₁ (Ψ₁ y) = Ψ₁ y :=
          hΨ₁_E (Ψ₁ y) (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨j, hyT⟩⟩)))
        have hy_eq : Ψ₁ y = y := Ψ₁.injective hfix
        rw [hy_eq] at hyT
        exact Set.disjoint_left.mp (hKcore_tor l j) hyK hyT
      obtain ⟨Ψ₂, hΨ₂_Eexc, _, hΨ₂_O, hΨ₂_disj⟩ :=
        swarmTwoRound_pushOff_single_foreign_retainedBase S1 S2 A hA_eq hB_eq hPieces l
          hO_open hNl_O hK1_cpt hK1_whit hK1_col hK1_tor
      refine ⟨Ψ₁.trans Ψ₂, ?_, ?_, ?_, hΨ₂_O.comp hΨ₁_O, ?_⟩
      · intro y hy
        change Ψ₂ (Ψ₁ y) = y
        rw [hΨ₁_k y hy]
        exact hΨ₂_Eexc y (hRet_in_Eexcept l k hlk hy)
      · intro y hy
        change Ψ₂ (Ψ₁ y) = y
        rw [hΨ₁_E y hy]
        exact hΨ₂_Eexc y (hEthin_in_Eexcept l hy)
      · intro m hm y hy
        have hml : m ≠ l := fun h => hm (h ▸ Finset.mem_insert_self l s)
        have hms : m ∉ s := fun h => hm (Finset.mem_insert_of_mem h)
        change Ψ₂ (Ψ₁ y) = y
        rw [hΨ₁_rest m hms y hy]
        exact hΨ₂_Eexc y (hRet_in_Eexcept l m hml.symm hy)
      · intro m hm
        have hImg : (Ψ₁.trans Ψ₂) '' K_core = Ψ₂ '' (Ψ₁ '' K_core) := by
          ext z; simp [SmoothDiffeo4D.trans]
        rw [hImg]
        rcases Finset.mem_insert.mp hm with rfl | hms
        · exact hΨ₂_disj
        · have hlm : l ≠ m := fun h => hls (h ▸ hms)
          rw [Set.disjoint_left]
          rintro _ ⟨z, hz1, rfl⟩ hzRet
          have hfix : Ψ₂ (Ψ₂ z) = Ψ₂ z := hΨ₂_Eexc (Ψ₂ z) (hRet_in_Eexcept l m hlm hzRet)
          have hzeq : Ψ₂ z = z := Ψ₂.injective hfix
          rw [hzeq] at hzRet
          exact Set.disjoint_left.mp (hΨ₁_disj m hms) hz1 hzRet
  obtain ⟨Ψ, hΨ_k, hΨ_E, hΨ_rest, hΨ_O, hΨ_disj⟩ := hInd S_hit hS_ne hS_O
  have hImg_disj_Ethin : Disjoint (Ψ '' K_core) E_thin := by
    rw [Set.disjoint_left]
    rintro _ ⟨y, hyK, rfl⟩ hyE
    have hy_eq : Ψ y = y := Ψ.injective (hΨ_E (Ψ y) hyE)
    rw [hy_eq] at hyE
    rcases hyE with (((hObs | hCol) | hCap) | hTor) | hS2
    · exact Set.disjoint_left.mp hKcore_obs hyK hObs
    · rcases mem_iUnion.mp hCol with ⟨m, hm⟩
      exact Set.disjoint_left.mp (hKcore_col m) hyK hm
    · rcases mem_iUnion.mp hCap with ⟨m, hm⟩
      rw [hG_caps m] at hm
      exact Set.disjoint_left.mp (hKcore_caps m) hyK hm
    · rcases mem_iUnion.mp hTor with ⟨m, hm⟩
      rcases mem_iUnion.mp hm with ⟨j, hj⟩
      exact Set.disjoint_left.mp (hKcore_tor m j) hyK hj
    · rcases mem_iUnion.mp hS2 with ⟨m, hm⟩
      rcases mem_iUnion.mp hm with ⟨j, hj⟩
      exact Set.disjoint_left.mp (hKcore_s2 m j) hyK hj
  refine ⟨Ψ, hΨ_k, fun y hy => hΨ_E y (Or.inl (Or.inl (Or.inl (Or.inl hy)))),
    hΨ_O, by rintro _ ⟨y, hy, rfl⟩; exact hΨ_O (hKcore_O hy), ?_, ?_, ?_⟩
  · -- Disjointness from `swarmFreshExterior OG G k`:
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_) ?_
    · exact hImg_disj_Ethin.mono_right (subset_union_left.trans (subset_union_left.trans
        (subset_union_left.trans subset_union_left)))
    · exact hImg_disj_Ethin.mono_right (subset_union_right.trans (subset_union_left.trans
        (subset_union_left.trans subset_union_left)))
    · exact hImg_disj_Ethin.mono_right (subset_union_right.trans (subset_union_left.trans
        subset_union_left))
    · refine disjoint_iUnion_right.mpr fun ⟨m, hkm⟩ => ?_
      let m' : Qv.Q.S.κ := m
      have hBodyEq : (G m').toEmbeddedCappedGrope4D.bodyCarrier =
          (S1.B.swarmRetainedBase S1.ρ m' ∪ ⋃ j, (S1.t m').torusMap j '' modelPuncturedTorus4D) ∪
            (⋃ j, (S2.GA m' j).bodyCarrier) ∪ (⋃ j, (S2.GB m' j).bodyCarrier) := by
        rw [hG_body m']
        change (S1.T m').stage.toThickened.thickening ∪ (⋃ j, ((A m').A j).bodyCarrier) ∪
          (⋃ j, ((A m').B j).bodyCarrier) = _
        rw [S1.stage1_thickening_eq m']
        simp only [hA_eq, hB_eq]
      change Disjoint (Ψ '' K_core) (G m').toEmbeddedCappedGrope4D.bodyCarrier
      rw [hBodyEq]
      refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_) ?_
      · by_cases hms : m ∈ S_hit
        · exact hΨ_disj m hms
        · rw [Set.disjoint_left]
          rintro _ ⟨y, hyK, rfl⟩ hyRet
          have hy_eq : Ψ y = y := Ψ.injective (hΨ_rest m hms (Ψ y) hyRet)
          rw [hy_eq] at hyRet
          exact Set.disjoint_left.mp (hKcore_unhit m hkm.symm hms) hyK hyRet
      · exact hImg_disj_Ethin.mono_right ((subset_iUnion (fun l => ⋃ j, (S1.t l).torusMap j '' modelPuncturedTorus4D) m).trans
          (subset_union_right.trans subset_union_left))
      · refine disjoint_iUnion_right.mpr fun j => hImg_disj_Ethin.mono_right ?_
        exact subset_union_left.trans ((subset_iUnion (fun j' => (S2.GA m j').bodyCarrier ∪ (S2.GB m j').bodyCarrier) j).trans
          ((subset_iUnion (fun l => ⋃ j', (S2.GA l j').bodyCarrier ∪ (S2.GB l j').bodyCarrier) m).trans subset_union_right))
      · refine disjoint_iUnion_right.mpr fun j => hImg_disj_Ethin.mono_right ?_
        exact subset_union_right.trans ((subset_iUnion (fun j' => (S2.GA m j').bodyCarrier ∪ (S2.GB m j').bodyCarrier) j).trans
          ((subset_iUnion (fun l => ⋃ j', (S2.GA l j').bodyCarrier ∪ (S2.GB l j').bodyCarrier) m).trans subset_union_right))
  · intro j
    exact hImg_disj_Ethin.mono_right ((subset_iUnion (fun j' => (S1.t k).torusMap j' '' modelPuncturedTorus4D) j).trans
      ((subset_iUnion (fun l => ⋃ j', (S1.t l).torusMap j' '' modelPuncturedTorus4D) k).trans
        (subset_union_right.trans subset_union_left)))
  · intro j
    exact hImg_disj_Ethin.mono_right ((subset_iUnion (fun j' => (S2.GA k j').bodyCarrier ∪ (S2.GB k j').bodyCarrier) j).trans
      ((subset_iUnion (fun l => ⋃ j', (S2.GA l j').bodyCarrier ∪ (S2.GB l j').bodyCarrier) k).trans subset_union_right))

end ForeignPushOff

/-! ## Section 3: Unconditional Zero-Pre-Budget Fresh Dual Global Closure -/

section UnconditionalFreshDual

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 2400000 in
/-- **Zero-Pre-Budget, 100% Non-Circular Fresh Dual Global Closure
(`swarm_twoRound_freshDual_unconditional_of_disjoint_spheres`)**:
Given **ANY** `S1 : SwarmTorusStage1NeckHandoff Qv hLift` (with NO `a_fresh`, NO `ρ_fresh`, NO
pre-base budget!), **ANY** `S2 : SwarmTorusStage2BranchHandoff S1 (swarmGuidePieceRadius η_fill)`,
and **ANY** `D : ∀ k, SwarmGuideContractionSphere Qv k (swarmGuideDualCoreRadius η_fill)` whose
cores avoid Stage-1 tori and Stage-2 carriers, unconditionally produces
`Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound G)`! -/
theorem swarm_twoRound_freshDual_unconditional_of_disjoint_spheres
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
    {hLift : SwarmCliffordModelLiftEq Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift)
    (S2 : SwarmTorusStage2BranchHandoff S1 (swarmGuidePieceRadius η_fill))
    (A : ∀ k, Stage2BasisAttachments (S1.T k).stage)
    (hA_eq : ∀ k j, (A k).A j = S2.GA k j)
    (hB_eq : ∀ k j, (A k).B j = S2.GB k j)
    (hPieces : Prop16_2GropePieceControl Qv.Q.toOG_twoRound S1.T A)
    (hTight : ∀ k, HasControlDiameter r (swarmGuideGropeTightRadius η_fill)
      ((A k).grope.bodyCarrier ∪ (A k).grope.openCapsCarrier))
    (D : ∀ k : Qv.Q.S.κ, SwarmGuideContractionSphere Qv k (swarmGuideDualCoreRadius η_fill))
    (hTor_clear : ∀ k l j,
      Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) (Set.range (D k).sphere.core))
    (hStage2_clear : ∀ k l,
      (∀ j, Disjoint (S2.GA l j).carrier (Set.range (D k).sphere.core)) ∧
      (∀ j, Disjoint (S2.GB l j).carrier (Set.range (D k).sphere.core))) :
    Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound
      (fun k => (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints)) := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  let OG := Qv.Q.toOG_twoRound
  let G k := (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints
  have hG_body (l : Qv.Q.S.κ) : (G l).toEmbeddedCappedGrope4D.bodyCarrier = (A l).grope.bodyCarrier :=
    SmoothModelGrope4D.toSmoothModelHeight2Grope4D_bodyCarrier _ _
  have hG_caps (l : Qv.Q.S.κ) : (G l).toEmbeddedCappedGrope4D.capsCarrier = (A l).grope.capsCarrier := rfl
  have hClosed := swarm_final_grope_closed_obstacles OG S1.T A hPieces
  have hBodyEq (l : Qv.Q.S.κ) :
      (G l).toEmbeddedCappedGrope4D.bodyCarrier =
        (S1.B.swarmRetainedBase S1.ρ l ∪ ⋃ j, (S1.t l).torusMap j '' modelPuncturedTorus4D) ∪
          (⋃ j, (S2.GA l j).bodyCarrier) ∪ (⋃ j, (S2.GB l j).bodyCarrier) := by
    rw [hG_body l]
    change (S1.T l).stage.toThickened.thickening ∪ (⋃ j, ((A l).A j).bodyCarrier) ∪
      (⋃ j, ((A l).B j).bodyCarrier) = _
    rw [S1.stage1_thickening_eq l]
    simp only [hA_eq, hB_eq]
  have hCapsSub (l : Qv.Q.S.κ) :
      (A l).grope.capsCarrier ⊆ (⋃ j, (S2.GA l j).carrier) ∪ (⋃ j, (S2.GB l j).carrier) := by
    rintro y (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      exact Or.inl (mem_iUnion.mpr ⟨j, by rw [← hA_eq l j]; exact Or.inr hj⟩)
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      exact Or.inr (mem_iUnion.mpr ⟨j, by rw [← hB_eq l j]; exact Or.inr hj⟩)
  have hq_in_G (l : Qv.Q.S.κ) : Qv.Q.q l ∈ (G l).toEmbeddedCappedGrope4D.carrier := by
    obtain ⟨_, _, _, _, _, hq_ret⟩ := S1.B.swarm_private_hit_retained S1.ρ l
    exact (G l).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier
      (by rw [hBodyEq l]; exact Or.inl (Or.inl (Or.inl hq_ret)))
  have hG_tight (l : Qv.Q.S.κ) :
      HasControlDiameter r (swarmGuideGropeTightRadius η_fill) (G l).toEmbeddedCappedGrope4D.carrier := by
    simp only [G, SmoothModelGrope4D.toSmoothModelHeight2Grope4D_carrier]
    exact (hTight l).mono (stage4_grope_carrier_subset_body_union_openCaps _)
  have hlocal (k : OG.κ) :
      ∃ (DF : CInfFramedSphere M OG.obstacleWExt) (p : C(ClosedD2, SphereS2))
        (c : Euc 2) (s : ℝ),
        (∀ q : SphereS2, ∀ v : ClosedD2, Function.Bijective
          (fderiv ℝ (chartAt Euc4 (DF.framing (q, v)) ∘ sphereLocalFramedMap4D DF q)
            (euc2ProdToEuc4 (sphereLocalCoord4D q, v.1)))) ∧
        IsEmbedding p ∧ p ⟨0, mem_closedBall_self zero_le_one⟩ = swarmContractionHitPole ∧
        0 < s ∧ ‖c‖ + s < 1 ∧
        (∀ j : Fin (G k).stage1.toThickened.genus,
          punctureRadius (G k).stage1.toThickened.genus + s <
            ‖c - punctureCenter (G k).stage1.toThickened.genus j‖) ∧
        (∀ u v : ClosedD2, DF.framing (p u, v) =
          (G k).stage1.baseMap (euc2ProdToEuc4 (c + s • v.1, u.1))) ∧
        Disjoint (DF.framing '' {q : SphereS2 × ClosedD2 | q.1 ∉ range p})
          (G k).toEmbeddedCappedGrope4D.bodyCarrier ∧
        Disjoint (range DF.framing) (swarmFreshExterior OG G k) ∧
        HasControlDiameter r (stage4GropeTargetRadius_A3 η_fill)
          ((G k).toEmbeddedCappedGrope4D.carrier ∪ range DF.framing) := by
    -- Step 0: Collect the finite set `S_hit` of foreign labels `l ≠ k` whose `S1.B.N l` meets `D k.core`,
    -- and build joint control open set `O_small` containing `D k.framing ∪ S1.B.N k ∪ ⋃ l ∈ S_hit, S1.B.N l`!
    have hD_core_cpt : IsCompact (Set.range (D k).sphere.core) :=
      isCompact_range (D k).sphere.core.continuous
    have hHit_fin : {l : Qv.Q.S.κ | l ≠ k ∧ (S1.B.N l ∩ Set.range (D k).sphere.core).Nonempty}.Finite :=
      (S1.B.N_lf.finite_nonempty_inter_compact hD_core_cpt).subset (fun _ h => h.2)
    let S_hit : Finset Qv.Q.S.κ := hHit_fin.toFinset
    have hS_ne : ∀ l ∈ S_hit, l ≠ k := fun l hl => (hHit_fin.mem_toFinset.mp hl).1
    let K_push : Set M :=
      Set.range (D k).sphere.framing ∪ S1.B.N k ∪ ⋃ l ∈ S_hit, S1.B.N l
    have hKpush_cpt : IsCompact K_push :=
      ((isCompact_range (D k).sphere.framing.continuous).union (S1.B.N_compact k)).union
        (S_hit.isCompact_biUnion fun l _ => S1.B.N_compact l)
    have hKpush_small : HasControlDiameter r (swarmGuidePieceRadius η_fill) K_push := by
      let B_idx := Unit ⊕ {l : Qv.Q.S.κ // l ∈ S_hit}
      let B_set : B_idx → Set M := Sum.elim (fun _ => S1.B.N k) (fun l => S1.B.N l.1)
      have hB_sm : ∀ i : B_idx, HasControlDiameter r (swarmGuideDualCoreRadius η_fill) (B_set i) := by
        rintro (_ | ⟨l, _⟩)
        · exact hasControlDiameter_mono_radius (swarmGuide_twoRound_loopFill_le_dualCore η_fill) (S1.B.N_small k)
        · exact hasControlDiameter_mono_radius (swarmGuide_twoRound_loopFill_le_dualCore η_fill) (S1.B.N_small l)
      have hB_meet : ∀ i : B_idx, (Set.range (D k).sphere.framing ∩ B_set i).Nonempty := by
        rintro (_ | ⟨l, hl⟩)
        · obtain ⟨_, _, _, _, _, hq_ret⟩ := S1.B.swarm_private_hit_retained S1.ρ k
          exact ⟨Qv.Q.q k, (D k).sphere.range_core_subset ⟨swarmContractionHitPole, (D k).hit_eq⟩,
            S1.B.swarmRetainedBase_sub S1.ρ k hq_ret⟩
        · obtain ⟨y, hyN, hyC⟩ := (hHit_fin.mem_toFinset.mp hl).2
          exact ⟨y, (D k).sphere.range_core_subset hyC, hyN⟩
      refine (hasControlDiameter_star_union (D k).framing_small hB_sm hB_meet).mono ?_
      rintro y ((hyF | hyNk) | hyS)
      · exact Or.inl hyF
      · exact Or.inr (mem_iUnion.mpr ⟨.inl (), hyNk⟩)
      · rcases mem_iUnion₂.mp hyS with ⟨l, hl, hyl⟩
        exact Or.inr (mem_iUnion.mpr ⟨.inr ⟨l, hl⟩, hyl⟩)
    obtain ⟨N_O, _, hKpush_int, _, _, _, hNO_small⟩ :=
      exists_disjoint_controlled_compact_nbhds P.continuous_r P.proper_r isClosed_empty
        (A := fun _ : Unit => K_push) (fun _ => hKpush_cpt) (fun _ => disjoint_empty _)
        (fun a b hab => (hab (Subsingleton.elim a b)).elim) (locallyFinite_of_finite _)
        (fun _ => hKpush_small)
    let O_small : Set M := interior (N_O ())
    have hO_open : IsOpen O_small := isOpen_interior
    have hKpush_O : K_push ⊆ O_small := hKpush_int ()
    have hNk_O : S1.B.N k ⊆ O_small := (subset_union_right.trans subset_union_left).trans hKpush_O
    have hS_O : ∀ l ∈ S_hit, S1.B.N l ⊆ O_small := fun l hl =>
      ((subset_biUnion_of_mem hl).trans subset_union_right).trans hKpush_O
    have hDcore_O : Set.range (D k).sphere.core ⊆ O_small :=
      ((D k).sphere.range_core_subset.trans (subset_union_left.trans subset_union_left)).trans hKpush_O
    have hO_joint : HasControlDiameter r (stage4GropeTargetRadius_A3 η_fill)
        ((G k).toEmbeddedCappedGrope4D.carrier ∪ O_small) := by
      have hO_tight : HasControlDiameter r (swarmGuideGropeTightRadius η_fill) O_small :=
        (hNO_small ()).mono interior_subset
      have hq_O : Qv.Q.q k ∈ O_small :=
        hDcore_O ⟨swarmContractionHitPole, (D k).hit_eq⟩
      refine (hasControlDiameter_star_union (A := (G k).toEmbeddedCappedGrope4D.carrier)
        (B := fun _ : Unit => O_small) (hG_tight k) (fun _ => hO_tight)
        (fun _ => ⟨Qv.Q.q k, hq_in_G k, hq_O⟩)).mono ?_
      rintro y (hy | hy)
      · exact Or.inl hy
      · exact Or.inr (mem_iUnion.mpr ⟨(), hy⟩)
    -- Step 1: Local germ straightening of `(D k).sphere` at `(x_k, 0)` in `F_k := (S1.B.base k).F (S1.ρ k)`
    -- inside a tiny open ball `U_germ ⊆ S1.B.swarmRetainedBase S1.ρ k` avoiding all obstacles & sphere barrier!
    obtain ⟨x_k, hxk_eq, hxk_pos, hxk_room, hprivate⟩ := Qv.Q.private_hit_room k
    let F_k : Euc4 → M := (S1.B.base k).F (S1.ρ k)
    let z₀ : Euc4 := euc2ProdToEuc4 (x_k.1, 0)
    have hFk_core (y : ClosedD2) : F_k (euc2ProdToEuc4 (y.1, 0)) = (Qv.Q.S.whitney k).core y := by
      change (Qv.Q.S.whitney k).extMap (preparedThinMap (S1.ρ k).1 (S1.B.a k)
        (euc2ProdToEuc4 (y.1, 0))) = _
      rw [preparedThinMap_product_eq_v3, smul_zero]
      exact (Qv.Q.S.whitney k).extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hFkz₀ : F_k z₀ = Qv.Q.q k := (hFk_core x_k).trans hxk_eq
    have hxk_in_Vint : ‖(x_k : Euc 2)‖ < 1 / 2 ∧
        ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖(x_k : Euc 2) - (S1.C k).u j‖ :=
      ⟨hxk_room.trans (Qv.Q.bandStart_lt_half k),
        fun j => ((S1.δ k).2 j).2.trans_lt ((S1.C k).private_hit_clear x_k hxk_eq j)⟩
    -- Open embedding domain `W_k0` of `F_k` containing `R_k`:
    obtain ⟨W_k0, _, _, _, _, hWk0_open, hRk_Wk0, hFk_cd0, hFk_bij0, hWk0_inj,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
      swarmTwoRound_retainedBase_shell_clear S1 S2 A hA_eq hB_eq hPieces k hO_open hNk_O
        (P_v := {x_k.1}) isCompact_singleton (by rintro _ rfl; exact hxk_in_Vint)
    have hz₀_in_Rk : z₀ ∈ handleToEuc4 '' {p : StandardHandle |
        ∀ j, (S1.δ k).1 j ≤ ‖(p.1 : Euc 2) - (S1.C k).u j‖} :=
      ⟨(x_k, ⟨0, mem_closedBall_self zero_le_one⟩), fun j => (hxk_in_Vint.2 j).le, rfl⟩
    obtain ⟨r_w, hr_w_pos, hB_rw_Wk0⟩ := Metric.isOpen_iff.mp hWk0_open z₀ (hRk_Wk0 hz₀_in_Rk)
    have hgap_pos : ∃ r_g : ℝ, 0 < r_g ∧
        ∀ j : Fin (S1.C k).g, r_g < ‖(x_k : Euc 2) - (S1.C k).u j‖ - (S1.δ k).1 j := by
      let S_fin : Finset (Fin (S1.C k).g) := Finset.univ
      by_cases hne : S_fin.Nonempty
      · obtain ⟨j₀, _, hj₀⟩ := S_fin.exists_min_image
          (fun j => ‖(x_k : Euc 2) - (S1.C k).u j‖ - (S1.δ k).1 j) hne
        have hpos : 0 < ‖(x_k : Euc 2) - (S1.C k).u j₀‖ - (S1.δ k).1 j₀ := sub_pos.mpr (hxk_in_Vint.2 j₀)
        exact ⟨(‖(x_k : Euc 2) - (S1.C k).u j₀‖ - (S1.δ k).1 j₀) / 2, half_pos hpos,
          fun j => by linarith [hj₀ j (Finset.mem_univ j)]⟩
      · exact ⟨1, zero_lt_one, fun j => (hne ⟨j, Finset.mem_univ j⟩).elim⟩
    obtain ⟨r_g, hr_g_pos, hr_g_lt⟩ := hgap_pos
    let r_loc : ℝ := min (min r_w (1 / 2)) (min (Qv.Q.bandStart k - ‖(x_k : Euc 2)‖) r_g)
    have hr_loc_pos : 0 < r_loc :=
      lt_min (lt_min hr_w_pos (by norm_num)) (lt_min (sub_pos.mpr hxk_room) hr_g_pos)
    have hB_loc_Wk0 : ball z₀ r_loc ⊆ W_k0 :=
      (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hB_rw_Wk0
    have hB_loc_Ret : ball z₀ r_loc ⊆ handleToEuc4 '' {p : StandardHandle |
        ∀ j, (S1.δ k).1 j ≤ ‖(p.1 : Euc 2) - (S1.C k).u j‖} := by
      intro z hz
      have hdist : ‖z - z₀‖ < r_loc := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have h1 : ‖euc4FstCLM z - x_k.1‖ < r_loc := by
        have hle : ‖euc4FstCLM (z - z₀)‖ ≤ ‖z - z₀‖ := by
          have hsq : ‖euc4FstCLM (z - z₀)‖ ^ 2 ≤ ‖z - z₀‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
            simp [euc4FstCLM, euc4ToEuc2Prod, mkEuc2]
            nlinarith [sq_nonneg ((z - z₀).ofLp 2), sq_nonneg ((z - z₀).ofLp 3)]
          nlinarith [norm_nonneg (euc4FstCLM (z - z₀)), norm_nonneg (z - z₀)]
        have hf : euc4FstCLM (z - z₀) = euc4FstCLM z - x_k.1 := by
          rw [map_sub]; congr 1
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (x_k.1, 0))).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [← hf]; exact hle.trans_lt hdist
      have h2 : ‖euc4SndCLM z‖ < r_loc := by
        have hle : ‖euc4SndCLM (z - z₀)‖ ≤ ‖z - z₀‖ := by
          have hsq : ‖euc4SndCLM (z - z₀)‖ ^ 2 ≤ ‖z - z₀‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
            simp [euc4SndCLM, euc4ToEuc2Prod, mkEuc2]
            nlinarith [sq_nonneg ((z - z₀).ofLp 0), sq_nonneg ((z - z₀).ofLp 1)]
          nlinarith [norm_nonneg (euc4SndCLM (z - z₀)), norm_nonneg (z - z₀)]
        have hs : euc4SndCLM (z - z₀) = euc4SndCLM z := by
          rw [map_sub]; simp [z₀, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [← hs]; exact hle.trans_lt hdist
      have hfst1 : ‖euc4FstCLM z‖ ≤ 1 := by
        have htri := norm_add_le (euc4FstCLM z - x_k.1) x_k.1
        rw [sub_add_cancel] at htri
        have hle_b : r_loc ≤ Qv.Q.bandStart k - ‖(x_k : Euc 2)‖ :=
          (min_le_right _ _).trans (min_le_left _ _)
        linarith [Qv.Q.bandStart_lt_half k]
      have hsnd1 : ‖euc4SndCLM z‖ ≤ 1 := h2.le.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (by norm_num))
      refine ⟨(⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr hfst1⟩,
               ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr hsnd1⟩), fun j => ?_, ?_⟩
      · have htri := norm_add_le (euc4FstCLM z - (S1.C k).u j) (x_k.1 - euc4FstCLM z)
        have hsub : (euc4FstCLM z - (S1.C k).u j) + (x_k.1 - euc4FstCLM z) = x_k.1 - (S1.C k).u j := by abel
        rw [hsub, norm_sub_rev x_k.1 (euc4FstCLM z)] at htri
        have hle_g : r_loc ≤ r_g := (min_le_right _ _).trans (min_le_right _ _)
        linarith [hr_g_lt j]
      · exact euc2ProdToEuc4_euc4ToEuc2Prod z
    -- Open germ neighborhood `U_germ := F_k '' ball z₀ (r_loc / 2)` (wait: intersect with `(K_far)ᶜ` and `E_thinᶜ`!):
    let K_far : Set ClosedD2 := {y : ClosedD2 | r_loc / 2 ≤ ‖(y : Euc 2) - x_k.1‖}
    have hKfar_cl : IsClosed ((Qv.Q.S.whitney k).core '' K_far) :=
      ((isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)).isCompact.image
        (Qv.Q.S.whitney k).core.continuous).isClosed
    have hq_not_Kfar : Qv.Q.q k ∉ (Qv.Q.S.whitney k).core '' K_far := by
      rintro ⟨y, hy, hEq⟩
      have hyx : y = x_k := congrArg Prod.snd (hprivate k y hEq)
      subst hyx; change r_loc / 2 ≤ ‖(y : Euc 2) - y.1‖ at hy
      rw [sub_self, norm_zero] at hy; linarith
    let E_k_exc : Set M :=
      swarmFreshExterior OG G k ∪
        (⋃ j, (S1.t k).torusMap j '' modelPuncturedTorus4D) ∪
        (⋃ j, (S2.GA k j).bodyCarrier) ∪ (⋃ j, (S2.GB k j).bodyCarrier)
    have hEk_exc_cl : IsClosed E_k_exc := by
      refine ((((hClosed k).2).union ?_).union ?_).union ?_
      · exact isClosed_iUnion_of_finite fun j =>
          (swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
            (((S1.t k).htor_cd j).continuousOn.mono ((S1.t k).htor_dom j))).isClosed
      · exact isClosed_iUnion_of_finite fun j => (S2.GA k j).isCompact_bodyCarrier.isClosed
      · exact isClosed_iUnion_of_finite fun j => (S2.GB k j).isCompact_bodyCarrier.isClosed
    have hSbdry_cl : IsClosed (F_k '' sphere z₀ (r_loc / 2)) :=
      ((isCompact_sphere z₀ (r_loc / 2)).image_of_continuousOn
        (hFk_cd0.continuousOn.mono ((sphere_subset_closedBall.trans
          (closedBall_subset_ball (half_lt_self hr_loc_pos))).trans hB_loc_Wk0))).isClosed
    have hq_not_Sbdry : Qv.Q.q k ∉ F_k '' sphere z₀ (r_loc / 2) := by
      rintro ⟨z, hz, hEq⟩
      have hz_b : z ∈ ball z₀ r_loc := by
        rw [mem_ball]; rw [mem_sphere] at hz; linarith
      have hzz := hWk0_inj (hB_loc_Wk0 hz_b) (hB_loc_Wk0 (mem_ball_self hr_loc_pos)) (hEq.trans hFkz₀.symm)
      rw [hzz, mem_sphere, dist_self] at hz; linarith
    have hq_not_Ek : Qv.Q.q k ∉ E_k_exc := by
      have hq_in_D : Qv.Q.q k ∈ Set.range (D k).sphere.core := ⟨swarmContractionHitPole, (D k).hit_eq⟩
      rintro (((hExt | hTor) | hGA) | hGB)
      · rcases hExt with ((hObsCol | hCaps) | hFor)
        · rcases hObsCol with hObs | hCol
          · exact Set.disjoint_left.mp (D k).sphere.disjoint_K ((D k).sphere.range_core_subset hq_in_D) hObs
          · rcases mem_iUnion.mp hCol with ⟨m, hm⟩
            exact Set.disjoint_left.mp ((D k).avoids_collars m) ((D k).sphere.range_core_subset hq_in_D) hm
        · rcases mem_iUnion.mp hCaps with ⟨m, hm⟩
          change Qv.Q.q k ∈ (G m).toEmbeddedCappedGrope4D.capsCarrier at hm
          rw [hG_caps m] at hm
          rcases hCapsSub m hm with hA | hB
          · rcases mem_iUnion.mp hA with ⟨j, hj⟩
            exact Set.disjoint_left.mp ((hStage2_clear k m).1 j) hj hq_in_D
          · rcases mem_iUnion.mp hB with ⟨j, hj⟩
            exact Set.disjoint_left.mp ((hStage2_clear k m).2 j) hj hq_in_D
        · rcases mem_iUnion.mp hFor with ⟨⟨m, hkm⟩, hm⟩
          obtain ⟨_, _, _, _, _, hq_ret⟩ := S1.B.swarm_private_hit_retained S1.ρ k
          have hq_body : Qv.Q.q k ∈ (A k).grope.bodyCarrier := by
            left; left; change _ ∈ (S1.T k).stage.toThickened.thickening
            rw [S1.stage1_thickening_eq k]; exact Or.inl hq_ret
          change Qv.Q.q k ∈ (G m).toEmbeddedCappedGrope4D.bodyCarrier at hm
          rw [hG_body m] at hm
          exact Set.disjoint_left.mp (hPieces.bodyPairwise hkm) hq_body hm
      · rcases mem_iUnion.mp hTor with ⟨j, hj⟩
        exact Set.disjoint_left.mp (hTor_clear k k j) hj hq_in_D
      · rcases mem_iUnion.mp hGA with ⟨j, hj⟩
        exact Set.disjoint_left.mp ((hStage2_clear k k).1 j) (Or.inl hj) hq_in_D
      · rcases mem_iUnion.mp hGB with ⟨j, hj⟩
        exact Set.disjoint_left.mp ((hStage2_clear k k).2 j) (Or.inl hj) hq_in_D
    let U_loc_ball : Set M := F_k '' ball z₀ (r_loc / 2)
    have hUloc_open : IsOpen U_loc_ball :=
      isOpen_image_of_contMDiffOn_bijective_fderiv hWk0_open hFk_cd0 hFk_bij0 isOpen_ball
        ((ball_subset_ball (half_lt_self hr_loc_pos).le).trans hB_loc_Wk0)
    have hUloc_sub_ret : U_loc_ball ⊆ S1.B.swarmRetainedBase S1.ρ k :=
      Set.image_mono ((ball_subset_ball (half_lt_self hr_loc_pos).le).trans hB_loc_Ret)
    let U_germ : Set M :=
      U_loc_ball ∩ O_small ∩ E_k_excᶜ ∩ ((Qv.Q.S.whitney k).core '' K_far)ᶜ ∩
        (F_k '' sphere z₀ (r_loc / 2))ᶜ
    have hUgerm_open : IsOpen U_germ :=
      (((hUloc_open.inter hO_open).inter hEk_exc_cl.isOpen_compl).inter hKfar_cl.isOpen_compl).inter
        hSbdry_cl.isOpen_compl
    have hq_Ugerm : Qv.Q.q k ∈ U_germ :=
      ⟨⟨⟨⟨⟨z₀, mem_ball_self (half_pos hr_loc_pos), hFkz₀⟩,
        hDcore_O ⟨swarmContractionHitPole, (D k).hit_eq⟩⟩, hq_not_Ek⟩, hq_not_Kfar⟩, hq_not_Sbdry⟩
    -- Build `L : SwarmGermStraighteningData F_k x_k.1 U_germ ...`:
    obtain ⟨y_tr, hy_tr, htr⟩ := (D k).hit_transverse
    have hyx : y_tr = x_k := congrArg Prod.snd (hprivate k y_tr hy_tr)
    rw [hyx] at htr
    have htr' := swarm_reflected_hit_transverse_local (D k).sphere swarmContractionHitPole htr
    have hshift : IsManifoldTransverseAt 4
        (fun u : Euc 2 => F_k (euc2ProdToEuc4 (x_k.1 + u, 0)))
        (sphereLocalCoreMap4D (D k).sphere swarmContractionHitPole) 0
        (sphereLocalCoord4D swarmContractionHitPole) := by
      have hfun_eq : (fun u : Euc 2 => F_k (euc2ProdToEuc4 (x_k.1 + u, 0))) =
          fun u : Euc 2 => discCoreMap4D (Qv.Q.S.whitney k) (x_k.1 + u) := by
        funext u
        change (Qv.Q.S.whitney k).extMap (preparedThinMap (S1.ρ k).1 (S1.B.a k)
          (euc2ProdToEuc4 (x_k.1 + u, 0))) = _
        rw [preparedThinMap_product_eq_v3, smul_zero]; rfl
      rw [hfun_eq]
      intro heq
      have heq' : discCoreMap4D (Qv.Q.S.whitney k) x_k.1 =
          sphereLocalCoreMap4D (D k).sphere swarmContractionHitPole
            (sphereLocalCoord4D swarmContractionHitPole) := by
        simpa [add_zero] using heq
      have hh := htr' heq'
      let e := chartAt Euc4 (discCoreMap4D (Qv.Q.S.whitney k) x_k.1)
      change LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D (Qv.Q.S.whitney k)) x_k.1).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (e ∘ sphereLocalCoreMap4D (D k).sphere swarmContractionHitPole)
          (sphereLocalCoord4D swarmContractionHitPole)).toLinearMap = ⊤ at hh
      change LinearMap.range (fderiv ℝ ((chartAt Euc4 (discCoreMap4D (Qv.Q.S.whitney k) (x_k.1 + 0))) ∘
        fun u : Euc 2 => discCoreMap4D (Qv.Q.S.whitney k) (x_k.1 + u)) 0).toLinearMap ⊔ _ = ⊤
      simp only [add_zero]
      change LinearMap.range (fderiv ℝ (fun u : Euc 2 =>
        (e ∘ discCoreMap4D (Qv.Q.S.whitney k)) (x_k.1 + u)) 0).toLinearMap ⊔ _ = ⊤
      rw [fderiv_comp_add_left, add_zero]
      exact hh
    have hregD := (D k).regular swarmContractionHitPole ⟨0, mem_closedBall_self zero_le_one⟩
    rw [← (D k).sphere.extMap_eq] at hregD
    have hγ0 : (D k).sphere.extMap (swarmContractionHitPole.1, 0) = F_k z₀ :=
      (((D k).sphere.extMap_eq swarmContractionHitPole ⟨0, mem_closedBall_self zero_le_one⟩).trans
        (D k).hit_eq).trans hFkz₀.symm
    obtain ⟨L⟩ := exists_core_and_blend_germ_in_chart (UF_W := W_k0)
      hWk0_open (hRk_Wk0 hz₀_in_Rk) hFk_cd0 hFk_bij0 hUgerm_open
      (by change F_k z₀ ∈ U_germ; rw [hFkz₀]; exact hq_Ugerm)
      swarmContractionHitPole (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
      (D k).sphere.contMDiff_extMap.contMDiffOn hγ0 hregD hshift
    -- Sphere-barrier bound: EVERY `z ∈ ball 0 L.R_chart` satisfies `‖z‖ < r_loc / 2`!
    have hBarrier : ∀ z ∈ ball (0 : Euc4) L.R_chart, ‖z‖ < r_loc / 2 := by
      intro z hz
      by_contra! hge
      have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (half_pos hr_loc_pos) hge
      let t : ℝ := (r_loc / 2) / ‖z‖
      have ht_pos : 0 < t := div_pos (half_pos hr_loc_pos) hz_pos
      have htz_norm : ‖t • z‖ = r_loc / 2 := by
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le, div_mul_cancel₀ _ hz_pos.ne']
      have htz_ball : t • z ∈ ball (0 : Euc4) L.R_chart := by
        rw [mem_ball_zero_iff, htz_norm]; exact hge.trans_lt (mem_ball_zero_iff.mp hz)
      have hmem_U := L.hΦ_U (t • z) htz_ball
      exact hmem_U.2 ⟨z₀ + t • z, by rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, htz_norm],
        (L.hΦ_eq (t • z)).symm⟩
    have hK_disj_L : Disjoint (L.Φ '' L.W_Φ) (stage3WhitneyObstacle P Qv.Q.S.F') := by
      rw [Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ hObs
      exact (L.hΦ_U z (L.hW_sub hz)).1.1.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hObs))))))
    obtain ⟨D₁_raw, r_v_raw, hr_v_raw_pos, hD₁raw_reg, hD₁raw_core, _, hD₁raw_patch⟩ :=
      exists_straightened_sphere_from_germ L (D k).sphere (D k).regular (c_η := 1) (δ_w := 1)
        zero_lt_one zero_lt_one (fun _ _ _ _ => by simp) hK_disj_L
    -- Shrink `D₁_raw`'s normal bundle so the straightened patch lies strictly inside `U_germ ⊆ S1.B.swarmRetainedBase S1.ρ k`!
    obtain ⟨d_ann, hd_ann_pos, hAnn_W⟩ : ∃ d : ℝ, 0 < d ∧
        ∀ u : Euc 2, ‖u‖ ≤ L.r_patch → ∀ v : Euc 2, ‖v‖ < d → euc2ProdToEuc4 (v, u) ∈ L.W_Φ := by
      let K_u : Set Euc4 := (fun u : Euc 2 => euc2ProdToEuc4 (0, u)) '' closedBall (0 : Euc 2) L.r_patch
      have hKu_cpt : IsCompact K_u :=
        (isCompact_closedBall (0 : Euc 2) L.r_patch).image
          (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk continuous_id))
      obtain ⟨d, hd, hth⟩ := hKu_cpt.exists_thickening_subset_open L.hW_open
        (by rintro _ ⟨u, hu, rfl⟩; exact L.hu_in_W u hu)
      refine ⟨d, hd, fun u hu v hv => hth (Metric.mem_thickening_iff.mpr
        ⟨euc2ProdToEuc4 (0, u), ⟨u, mem_closedBall_zero_iff.mpr hu, rfl⟩, ?_⟩)⟩
      rw [dist_eq_norm]
      have hsub := norm_euc2ProdToEuc4_sub_le v u 0 u
      rw [sub_zero, sub_self, norm_zero, add_zero] at hsub
      exact hsub.trans_lt hv
    let s_p : ℝ := min 1 (d_ann / (2 * r_v_raw))
    have hs_p_pos : 0 < s_p := lt_min zero_lt_one (by positivity)
    have hs_p_le1 : s_p ≤ 1 := min_le_left _ _
    let r_v1 : ℝ := s_p * r_v_raw
    have hr_v1_pos : 0 < r_v1 := mul_pos hs_p_pos hr_v_raw_pos
    have hr_v1_lt : r_v1 < d_ann := by
      dsimp only [r_v1]
      have h1 : s_p ≤ d_ann / (2 * r_v_raw) := min_le_right _ _
      have h2 : s_p * r_v_raw ≤ d_ann / 2 := by
        have := mul_le_mul_of_nonneg_right h1 hr_v_raw_pos.le
        rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ hr_v_raw_pos.ne'] at this
      linarith
    obtain ⟨D₁, hD₁_fr, hD₁_reg⟩ := exists_regular_sphere_normal_reparam_M D₁_raw
      (swarmNormalScale2D s_p hs_p_pos) (swarmNormalScale2D_mapsTo_closedD2 hs_p_pos hs_p_le1) hD₁raw_reg
    have hD₁_core : ∀ q : SphereS2, D₁.core q = L.Ψ ((D k).sphere.core q) := fun q => by
      change D₁.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = _
      rw [hD₁_fr]; simp [swarmNormalScale2D, smul_zero]; exact hD₁raw_core q
    have hD₁_patch : ∀ (u : Euc 2) (hu : u ∈ closedBall (0 : Euc 2) L.r_patch) (v : ClosedD2),
        D₁.framing (⟨L.patch₀ u, L.hpatch₀_S2 u hu⟩, v) =
          F_k (euc2ProdToEuc4 (x_k.1 + r_v1 • v.1, u)) ∧
        D₁.framing (⟨L.patch₀ u, L.hpatch₀_S2 u hu⟩, v) ∈ U_germ := by
      intro u hu v
      rw [hD₁_fr, hD₁raw_patch u hu]
      have hrv : r_v_raw • (swarmNormalScale2D s_p hs_p_pos).toEquiv v.1 = r_v1 • v.1 := by
        simp [swarmNormalScale2D, r_v1, smul_smul, mul_comm]
      rw [hrv]
      refine ⟨rfl, ?_⟩
      have hvn : ‖r_v1 • v.1‖ < d_ann := by
        rw [norm_smul, Real.norm_of_nonneg hr_v1_pos.le]
        exact (mul_le_of_le_one_right hr_v1_pos.le (mem_closedBall_zero_iff.mp v.2)).trans_lt hr_v1_lt
      have hW := hAnn_W u (mem_closedBall_zero_iff.mp hu) (r_v1 • v.1) hvn
      have hU := L.hΦ_U _ (L.hW_sub hW)
      rw [L.hΦ_eq] at hU
      have harg : euc2ProdToEuc4 (x_k.1, 0) + euc2ProdToEuc4 (r_v1 • v.1, u) =
          euc2ProdToEuc4 (x_k.1 + r_v1 • v.1, u) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rwa [harg] at hU
    have hD₁_core_sub : ∀ q : SphereS2, D₁.core q ∈ U_germ ∪ Set.range (D k).sphere.core := fun q => by
      rw [hD₁_core]
      by_cases hW : (D k).sphere.core q ∈ L.Φ '' L.W_Φ
      · left
        rcases L.hΨ_maps hW with ⟨z, hz, hEq⟩
        rw [← hEq]; exact L.hΦ_U z (L.hW_sub hz)
      · right; rw [L.hΨ_supp _ hW]; exact ⟨q, rfl⟩
    -- Prove `D₁.core '' A_out` is compact and disjoint from `Set.range (Qv.Q.S.whitney k).core`!
    let A_out : Set SphereS2 := {q : SphereS2 | q.1 ∉ L.patch₀ '' ball (0 : Euc 2) L.r_patch}
    have hAout_cpt : IsCompact A_out :=
      swarmGuide_isCompact_offPatch_sphere L (D k).sphere (D k).regular
        zero_lt_one zero_lt_one (fun _ _ _ _ => rfl) hK_disj_L
    have hD₁_Aout_disj_own_core : Disjoint (D₁.core '' A_out) (Set.range (Qv.Q.S.whitney k).core) := by
      rw [Set.disjoint_left]
      rintro y ⟨q, hq_out, rfl⟩ ⟨y₀, hy₀⟩
      rw [hD₁_core] at hy₀
      by_cases hW : (D k).sphere.core q ∈ L.Φ '' L.W_Φ
      · rcases hW with ⟨z, hzW, hzeq⟩
        rcases L.hΨ_maps ⟨z, hzW, hzeq⟩ with ⟨w, hwW, hwEq⟩
        have hy_U : (Qv.Q.S.whitney k).core y₀ ∈ U_germ := by
          rw [hy₀, ← hwEq]; exact L.hΦ_U w (L.hW_sub hwW)
        have hy_near : ‖(y₀ : Euc 2) - x_k.1‖ < r_loc / 2 := by
          by_contra! hge; exact hy_U.1.2 ⟨y₀, hge, rfl⟩
        have hwy_eq : F_k (z₀ + w) = F_k (euc2ProdToEuc4 (y₀.1, 0)) := by
          change (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (x_k.1, 0) + w) = _
          rw [← L.hΦ_eq w, hwEq, ← hy₀, hFk_core y₀]
        have hw_ball : z₀ + w ∈ ball z₀ r_loc := by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
          exact (hBarrier w (L.hW_sub hwW)).trans (half_lt_self hr_loc_pos)
        have hy_ball : euc2ProdToEuc4 (y₀.1, 0) ∈ ball z₀ r_loc := by
          rw [mem_ball, dist_eq_norm]
          have hsub := norm_euc2ProdToEuc4_sub_le y₀.1 0 x_k.1 0
          rw [sub_self, norm_zero, add_zero] at hsub
          exact (hsub.trans_lt hy_near).trans (half_lt_self hr_loc_pos)
        have hzw_eq := hWk0_inj (hB_loc_Wk0 hw_ball) (hB_loc_Wk0 hy_ball) hwy_eq
        have hw_snd : euc4SndCLM w = 0 := by
          have hs := congrArg euc4SndCLM hzw_eq
          simp only [map_add, z₀, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
            AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, zero_add] at hs
          exact hs
        have hz_snd : euc4SndCLM z = 0 := by
          rw [← L.hΨ_snd z hzW, hzeq, ← hwEq, L.hleft w hwW, hw_snd]
        have hz_fst_norm : ‖euc4FstCLM z‖ < r_loc / 2 := by
          have hle : ‖euc4FstCLM z‖ ≤ ‖z‖ := by
            have hsq : ‖euc4FstCLM z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
              simp [euc4FstCLM, euc4ToEuc2Prod, mkEuc2]
              nlinarith [sq_nonneg (z.ofLp 2), sq_nonneg (z.ofLp 3)]
            nlinarith [norm_nonneg (euc4FstCLM z), norm_nonneg z]
          exact hle.trans_lt (hBarrier z (L.hW_sub hzW))
        have hy'_norm : ‖x_k.1 + euc4FstCLM z‖ ≤ 1 := by
          have htri := norm_add_le x_k.1 (euc4FstCLM z)
          have hle_b : r_loc ≤ Qv.Q.bandStart k - ‖(x_k : Euc 2)‖ :=
            (min_le_right _ _).trans (min_le_left _ _)
          linarith [Qv.Q.bandStart_lt_half k]
        let y' : ClosedD2 := ⟨x_k.1 + euc4FstCLM z, mem_closedBall_zero_iff.mpr hy'_norm⟩
        have hD_hit : (Qv.Q.S.whitney k).core y' = (D k).sphere.core q := by
          rw [← hzeq, L.hΦ_eq z, ← hFk_core y']
          congr 1; ext i; fin_cases i
          · simp [y', euc2ProdToEuc4, euc4FstCLM, euc4ToEuc2Prod]
          · simp [y', euc2ProdToEuc4, euc4FstCLM, euc4ToEuc2Prod]
          · have h0 : (euc4SndCLM z) 0 = 0 := by rw [hz_snd]; rfl
            simpa [z₀, euc2ProdToEuc4, euc4SndCLM, euc4ToEuc2Prod] using h0.symm
          · have h1 : (euc4SndCLM z) 1 = 0 := by rw [hz_snd]; rfl
            simpa [z₀, euc2ProdToEuc4, euc4SndCLM, euc4ToEuc2Prod] using h1.symm
        have hqp := ((D k).unique_whitney_hit k y' q hD_hit).2.2
        exact hq_out ⟨0, mem_ball_self L.hr_patch, by rw [L.hpatch₀_0, ← hqp]⟩
      · rw [L.hΨ_supp _ hW] at hy₀
        have hqp := ((D k).unique_whitney_hit k y₀ q hy₀).2.2
        exact hq_out ⟨0, mem_ball_self L.hr_patch, by rw [L.hpatch₀_0, ← hqp]⟩
    -- Step 2: Push `D₁` off ALL foreign retained bases `S1.B.swarmRetainedBase S1.ρ l` (`l ≠ k`)
    -- via `swarmTwoRound_pushOff_all_foreign_retainedBases` (fixing `S1.B.swarmRetainedBase S1.ρ k ⊇ U_germ`!)
    have hU_sub_ret : U_germ ⊆ S1.B.swarmRetainedBase S1.ρ k :=
      (((inter_subset_left.trans inter_subset_left).trans inter_subset_left).trans inter_subset_left).trans hUloc_sub_ret
    have hU_disj_for_N (l : Qv.Q.S.κ) (hlk : l ≠ k) : Disjoint U_germ (S1.B.N l) :=
      (S1.B.N_separated hlk.symm).mono_left (hU_sub_ret.trans (S1.B.swarmRetainedBase_sub S1.ρ k))
    have hD₁_core_cpt : IsCompact (Set.range D₁.core) := isCompact_range D₁.core.continuous
    have hD₁_core_O : Set.range D₁.core ⊆ O_small := by
      rintro _ ⟨q, rfl⟩
      rcases hD₁_core_sub q with hU | hD
      · exact hU.1.1.1.2
      · exact hDcore_O hD
    have hD₁_core_obs : Disjoint (Set.range D₁.core) (stage3WhitneyObstacle P Qv.Q.S.F') := by
      rw [Set.disjoint_left]
      rintro _ ⟨q, rfl⟩ hObs
      rcases hD₁_core_sub q with hU | hD
      · exact hU.1.1.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hObs))))))
      · exact Set.disjoint_left.mp (D k).sphere.disjoint_K ((D k).sphere.range_core_subset hD) hObs
    have hD₁_core_col (m : Qv.Q.S.κ) : Disjoint (Set.range D₁.core) (Set.range (Qv.Q.S.outerCollar m).collarMap) := by
      rw [Set.disjoint_left]
      rintro _ ⟨q, rfl⟩ hCol
      rcases hD₁_core_sub q with hU | hD
      · exact hU.1.1.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, hCol⟩)))))))
      · exact Set.disjoint_left.mp ((D k).avoids_collars m) ((D k).sphere.range_core_subset hD) hCol
    have hD₁_core_caps (m : Qv.Q.S.κ) : Disjoint (Set.range D₁.core) (A m).grope.capsCarrier := by
      rw [Set.disjoint_left]
      rintro _ ⟨q, rfl⟩ hCap
      rcases hD₁_core_sub q with hU | hD
      · exact hU.1.1.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, hCap⟩))))))
      · rcases hCapsSub m hCap with hA | hB
        · rcases mem_iUnion.mp hA with ⟨j, hj⟩
          exact Set.disjoint_left.mp ((hStage2_clear k m).1 j) hj hD
        · rcases mem_iUnion.mp hB with ⟨j, hj⟩
          exact Set.disjoint_left.mp ((hStage2_clear k m).2 j) hj hD
    have hD₁_core_tor (m : Qv.Q.S.κ) (j : Fin (S1.C m).g) :
        Disjoint (Set.range D₁.core) ((S1.t m).torusMap j '' modelPuncturedTorus4D) := by
      rw [Set.disjoint_left]
      rintro _ ⟨q, rfl⟩ hTor
      rcases hD₁_core_sub q with hU | hD
      · by_cases hmk : m = k
        · subst hmk; exact hU.1.1.2 (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hTor⟩))))
        · refine hU.1.1.2 (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨m, Ne.symm hmk⟩, ?_⟩)))))
          change D₁.core q ∈ (G m).toEmbeddedCappedGrope4D.bodyCarrier
          rw [hG_body m]
          left; left; change _ ∈ (S1.T m).stage.toThickened.thickening
          rw [S1.stage1_thickening_eq m]; exact Or.inr (mem_iUnion.mpr ⟨j, hTor⟩)
      · exact Set.disjoint_left.mp (hTor_clear k m j) hTor hD
    have hD₁_core_s2 (m : Qv.Q.S.κ) (j : Fin (S1.T m).stage.toThickened.genus) :
        Disjoint (Set.range D₁.core) ((S2.GA m j).bodyCarrier ∪ (S2.GB m j).bodyCarrier) := by
      rw [Set.disjoint_left]
      rintro _ ⟨q, rfl⟩ (hGA | hGB)
      · rcases hD₁_core_sub q with hU | hD
        · by_cases hmk : m = k
          · subst hmk; exact hU.1.1.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hGA⟩)))
          · refine hU.1.1.2 (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨m, Ne.symm hmk⟩, ?_⟩)))))
            change D₁.core q ∈ (G m).toEmbeddedCappedGrope4D.bodyCarrier
            rw [hG_body m]
            left; right; refine mem_iUnion.mpr ⟨j, ?_⟩
            change D₁.core q ∈ ((A m).A j).bodyCarrier; rwa [hA_eq m j]
        · exact Set.disjoint_left.mp ((hStage2_clear k m).1 j) (Or.inl hGA) hD
      · rcases hD₁_core_sub q with hU | hD
        · by_cases hmk : m = k
          · subst hmk; exact hU.1.1.2 (Or.inr (mem_iUnion.mpr ⟨j, hGB⟩))
          · refine hU.1.1.2 (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨m, Ne.symm hmk⟩, ?_⟩)))))
            change D₁.core q ∈ (G m).toEmbeddedCappedGrope4D.bodyCarrier
            rw [hG_body m]
            right; refine mem_iUnion.mpr ⟨j, ?_⟩
            change D₁.core q ∈ ((A m).B j).bodyCarrier; rwa [hB_eq m j]
        · exact Set.disjoint_left.mp ((hStage2_clear k m).2 j) (Or.inl hGB) hD
    have hD₁_core_whit_for (l : Qv.Q.S.κ) (hlk : l ≠ k) :
        Disjoint (Set.range D₁.core) ((Qv.Q.S.whitney l).core ''
          {x : ClosedD2 | ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖(x : Euc 2) - (S1.C l).u j‖}) := by
      rw [Set.disjoint_left]
      rintro _ ⟨q, rfl⟩ ⟨x, hx, hxEq⟩
      rcases hD₁_core_sub q with hU | hD
      · have hxRet : (Qv.Q.S.whitney l).core x ∈ S1.B.swarmRetainedBase S1.ρ l := by
          let p : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
          refine ⟨handleToEuc4 p, ⟨p, hx, rfl⟩, ?_⟩
          change (Qv.Q.S.whitney l).extMap (preparedThinMap (S1.ρ l).1 (S1.B.a l)
            (euc2ProdToEuc4 (x.1, 0))) = _
          rw [preparedThinMap_product_eq_v3, smul_zero]; exact (Qv.Q.S.whitney l).extMap_eq p
        exact Set.disjoint_left.mp (hU_disj_for_N l hlk) hU (S1.B.swarmRetainedBase_sub S1.ρ l (hxEq ▸ hxRet))
      · rcases hD with ⟨q', hq'⟩
        exact hlk ((D k).unique_whitney_hit l x q' (hxEq.trans hq'.symm)).1
    have hD₁_core_unhit (l : Qv.Q.S.κ) (hlk : l ≠ k) (hlS : l ∉ S_hit) :
        Disjoint (Set.range D₁.core) (S1.B.swarmRetainedBase S1.ρ l) := by
      rw [Set.disjoint_left]
      rintro _ ⟨q, rfl⟩ hyRet
      rcases hD₁_core_sub q with hU | hD
      · exact Set.disjoint_left.mp (hU_disj_for_N l hlk) hU (S1.B.swarmRetainedBase_sub S1.ρ l hyRet)
      · exact hlS (hHit_fin.mem_toFinset.mpr ⟨hlk, ⟨_, S1.B.swarmRetainedBase_sub S1.ρ l hyRet, hD⟩⟩)
    obtain ⟨Ψ_for, hΨf_k, hΨf_obs, hΨf_O, hD₂core_O, hD₂core_ext, hD₂core_tor, hD₂core_s2⟩ :=
      swarmTwoRound_pushOff_all_foreign_retainedBases S1 S2 A hA_eq hB_eq hPieces k
        hO_open S_hit hS_ne hS_O hD₁_core_cpt hD₁_core_O hD₁_core_obs hD₁_core_col
        hD₁_core_caps hD₁_core_tor hD₁_core_s2 hD₁_core_whit_for hD₁_core_unhit
    have hClear_D₂ : Disjoint (Ψ_for '' Set.range D₁.framing) (stage3WhitneyObstacle P Qv.Q.S.F') := by
      rw [Set.disjoint_left]
      rintro _ ⟨y, hy, rfl⟩ hObs
      have hfix := hΨf_obs (Ψ_for y) hObs
      have hy_eq : Ψ_for y = y := Ψ_for.injective hfix
      rw [hy_eq] at hObs
      exact Set.disjoint_left.mp D₁.disjoint_K hy hObs
    obtain ⟨D₂, hD₂_fr, _, hD₂_reg⟩ := exists_regular_sphere_mapDiffeo_M D₁ Ψ_for hClear_D₂ hD₁_reg
    have hD₂_core_eq : ∀ q : SphereS2, D₂.core q = Ψ_for (D₁.core q) := fun q => hD₂_fr q _
    have hD₂_core_range : Set.range D₂.core = Ψ_for '' Set.range D₁.core := by
      ext y; simp [hD₂_core_eq]
    have hD₂_patch : ∀ (u : Euc 2) (hu : u ∈ closedBall (0 : Euc 2) L.r_patch) (v : ClosedD2),
        D₂.framing (⟨L.patch₀ u, L.hpatch₀_S2 u hu⟩, v) =
          F_k (euc2ProdToEuc4 (x_k.1 + r_v1 • v.1, u)) := by
      intro u hu v
      rw [hD₂_fr, hΨf_k _ (hU_sub_ret (hD₁_patch u hu v).2)]
      exact (hD₁_patch u hu v).1
    -- Step 3: Own-label simultaneous radial stretch + off-patch push-off on `k`!
    have hD₂_Aout_disj_own_core : Disjoint (D₂.core '' A_out) ((Qv.Q.S.whitney k).core ''
        {x : ClosedD2 | ∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖(x : Euc 2) - (S1.C k).u j‖}) := by
      rw [Set.disjoint_left]
      rintro _ ⟨q, hq, rfl⟩ ⟨x, hx, hxEq⟩
      rw [hD₂_core_eq] at hxEq
      have hxRet : (Qv.Q.S.whitney k).core x ∈ S1.B.swarmRetainedBase S1.ρ k := by
        let p : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
        refine ⟨handleToEuc4 p, ⟨p, hx, rfl⟩, ?_⟩
        change (Qv.Q.S.whitney k).extMap (preparedThinMap (S1.ρ k).1 (S1.B.a k)
          (euc2ProdToEuc4 (x.1, 0))) = _
        rw [preparedThinMap_product_eq_v3, smul_zero]; exact (Qv.Q.S.whitney k).extMap_eq p
      have hfix : Ψ_for (Ψ_for (D₁.core q)) = Ψ_for (D₁.core q) := hΨf_k _ (hxEq ▸ hxRet)
      have h1 : Ψ_for (D₁.core q) = D₁.core q := Ψ_for.injective hfix
      rw [h1] at hxEq
      exact Set.disjoint_left.mp hD₁_Aout_disj_own_core ⟨q, hq, rfl⟩ ⟨x, hxEq⟩
    let H_k : Set StandardHandle :=
      {p : StandardHandle | (∀ j, (S1.δ k).1 j ≤ ‖(p.1 : Euc 2) - (S1.C k).u j‖) ∧
        F_k (handleToEuc4 p) ∈ D₂.core '' A_out}
    have hD₂Aout_cpt : IsCompact (D₂.core '' A_out) := hAout_cpt.image D₂.core.continuous
    have hHk_cl : IsClosed H_k := by
      let R_h : Set StandardHandle :=
        {p : StandardHandle | ∀ j, (S1.δ k).1 j ≤ ‖(p.1 : Euc 2) - (S1.C k).u j‖}
      have hRh_cl : IsClosed R_h := by
        have hEq : R_h = ⋂ j : Fin (S1.C k).g,
            {p : StandardHandle | (S1.δ k).1 j ≤ ‖(p.1 : Euc 2) - (S1.C k).u j‖} := by ext p; simp [R_h]
        rw [hEq]
        exact isClosed_iInter fun j => isClosed_le continuous_const
          ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
      have hcont_sub : ContinuousOn (fun p : StandardHandle => F_k (handleToEuc4 p)) R_h :=
        (hFk_cd0.continuousOn.mono hRk_Wk0).comp isEmbedding_handleToEuc4.continuous.continuousOn
          (fun p hp => ⟨p, hp, rfl⟩)
      exact hcont_sub.preimage_isClosed_of_isClosed hRh_cl hD₂Aout_cpt.isClosed
    have hHk_cpt : IsCompact H_k := hHk_cl.isCompact
    have hHk_props : ∀ p ∈ H_k, ‖(p.1 : Euc 2)‖ < 1 / 2 ∧
        (∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖(p.1 : Euc 2) - (S1.C k).u j‖) ∧
        0 < ‖(p.2 : Euc 2)‖ := by
      intro p ⟨hp_ret, hp_A⟩
      have hp_D2 : F_k (handleToEuc4 p) ∈ Set.range D₂.core := by
        rcases hp_A with ⟨q, _, hq⟩; exact ⟨q, hq⟩
      rw [hD₂_core_range] at hp_D2
      refine ⟨?_, ?_, ?_⟩
      · by_contra! hge
        have hcol : F_k (handleToEuc4 p) ∈ Set.range (Qv.Q.S.outerCollar k).collarMap := by
          let s_val := thinNormalScale (S1.ρ k).1 (2 * S1.B.a k) (2 * ‖(p.1 : Euc 2)‖)
          have hρ_le1 : (S1.ρ k).1 ≤ 1 := (S1.ρ k).2.2.trans (S1.B.base k).ρmax_le
          have hs0 : 0 ≤ s_val := (S1.ρ k).2.1.le.trans (thinNormalScale_bounds hρ_le1 _).1
          have hs1 : s_val ≤ 1 := (thinNormalScale_bounds hρ_le1 _).2
          let v' : ClosedD2 := ⟨s_val • p.2.1, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_of_nonneg hs0]
            exact (mul_le_of_le_one_right hs0 (mem_closedBall_zero_iff.mp p.2.2)).trans hs1)⟩
          have hEq : F_k (handleToEuc4 p) = (Qv.Q.S.whitney k).framing (p.1, v') := by
            change (Qv.Q.S.whitney k).extMap (preparedThinMap (S1.ρ k).1 (S1.B.a k)
              (euc2ProdToEuc4 (p.1.1, p.2.1))) = _
            rw [preparedThinMap_product_eq_v3]; exact (Qv.Q.S.whitney k).extMap_eq (p.1, v')
          rw [hEq]; exact Qv.Q.protected_band_subset_collar k ⟨(p.1, v'), hge, rfl⟩
        exact Set.disjoint_left.mp hD₂core_ext hp_D2
          (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨k, hcol⟩))))
      · intro j
        refine lt_of_le_of_ne (hp_ret j) (fun hEq => ?_)
        have hmem : F_k (handleToEuc4 p) ∈
            F_k '' (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc 2) - (S1.C k).u j‖ = (S1.δ k).1 j}) :=
          ⟨handleToEuc4 p, ⟨p, hEq.symm, rfl⟩, rfl⟩
        rw [← (S1.t k).hbase_inter_torus j] at hmem
        exact Set.disjoint_left.mp (hD₂core_tor j) hp_D2 hmem.2
      · by_contra! hle
        have hp20 : (p.2 : Euc 2) = 0 := norm_le_zero_iff.mp hle
        have hcore : F_k (handleToEuc4 p) = (Qv.Q.S.whitney k).core p.1 := by
          change (Qv.Q.S.whitney k).extMap (preparedThinMap (S1.ρ k).1 (S1.B.a k)
            (euc2ProdToEuc4 (p.1.1, p.2.1))) = _
          rw [preparedThinMap_product_eq_v3, hp20, smul_zero]
          exact (Qv.Q.S.whitney k).extMap_eq (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
        exact Set.disjoint_left.mp hD₂_Aout_disj_own_core hp_A ⟨p.1, hp_ret, hcore.symm⟩
    obtain ⟨ε_k, hε_k_pos, hε_k_min⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ H_k, ε ≤ ‖(p.2 : Euc 2)‖ := by
      by_cases hne : H_k.Nonempty
      · obtain ⟨p₀, hp₀, hmin⟩ := hHk_cpt.exists_isMinOn hne
          ((continuous_subtype_val.comp continuous_snd).norm).continuousOn
        exact ⟨‖(p₀.2 : Euc 2)‖, (hHk_props p₀ hp₀).2.2, fun p hp => hmin hp⟩
      · exact ⟨1, zero_lt_one, fun p hp => (hne ⟨p, hp⟩).elim⟩
    -- Small closed disc `closedBall x_k.1 r_v_small ⊆ V_int k` around `x_k.1`:
    let r_v_small : ℝ := min (r_v1 / 2) (r_loc / 4)
    have hrv_small_pos : 0 < r_v_small := lt_min (half_pos hr_v1_pos) (by linarith)
    let P_k : Set (Euc 2) := ((fun p : StandardHandle => (p.1 : Euc 2)) '' H_k) ∪
      closedBall x_k.1 r_v_small
    have hPk_cpt : IsCompact P_k :=
      (hHk_cpt.image (continuous_subtype_val.comp continuous_fst)).union (isCompact_closedBall _ _)
    have hPk_in : ∀ v ∈ P_k, ‖v‖ < 1 / 2 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖v - (S1.C k).u j‖ := by
      rintro v (⟨p, hp, rfl⟩ | hv)
      · exact ⟨(hHk_props p hp).1, (hHk_props p hp).2.1⟩
      · have hd : ‖v - x_k.1‖ ≤ r_v_small := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv
        have hr_le_b : r_loc ≤ Qv.Q.bandStart k - ‖(x_k : Euc 2)‖ :=
          (min_le_right _ _).trans (min_le_left _ _)
        have hr_le_g : r_loc ≤ r_g := (min_le_right _ _).trans (min_le_right _ _)
        have hsm_le : r_v_small ≤ r_loc / 4 := min_le_right _ _
        refine ⟨?_, fun j => ?_⟩
        · have htri := norm_add_le (v - x_k.1) x_k.1
          rw [sub_add_cancel] at htri
          linarith [Qv.Q.bandStart_lt_half k]
        · have htri := norm_add_le (v - (S1.C k).u j) (x_k.1 - v)
          have hsub : (v - (S1.C k).u j) + (x_k.1 - v) = x_k.1 - (S1.C k).u j := by abel
          rw [hsub, norm_sub_rev x_k.1 v] at htri
          linarith [hr_g_lt j]
    obtain ⟨W_k, B_vk, K_vk, χ_k, τ_k, hWk_open, _, hFk_cd, hFk_bij, hWk_inj,
      hBvk_open, hKvk_cpt, hPk_Bvk, hBvk_Kvk, hKvk_in, hχk_cd, hχk_bounds, hχk_one, hχk_zero,
      hτk_pos, hShell_Wk, hShell_O, hShell_E, hShell_out⟩ :=
      swarmTwoRound_retainedBase_shell_clear S1 S2 A hA_eq hB_eq hPieces k hO_open hNk_O hPk_cpt hPk_in
    let R_mid : ℝ := 1 + τ_k / 2
    let R_out : ℝ := 1 + τ_k
    obtain ⟨Ξ_k, r_n, hrn_pos, hrn_le, _, hΞk_supp, hΞk_norm, hΞk_lin, hΞk_push⟩ :=
      exists_swarmTwoRound_tubeRadialStretch4D hχk_cd hχk_bounds hχk_zero
        (R_mid := R_mid) (R_out := R_out) (r_req := min (L.r_patch / 2) (ε_k / 2))
        (by dsimp only [R_mid]; linarith) (by dsimp only [R_mid, R_out]; linarith)
        (lt_min (half_pos L.hr_patch) (half_pos hε_k_pos))
    let B_dom_k : Set Euc4 := euc2ProdToEuc4 '' (B_vk ×ˢ ball (0 : Euc 2) R_out)
    let K_supp_k : Set Euc4 := euc2ProdToEuc4 '' (K_vk ×ˢ closedBall (0 : Euc 2) R_out)
    have hBdomk_open : IsOpen B_dom_k := by
      have hEq : B_dom_k = euc4ToEuc2Prod ⁻¹' (B_vk ×ˢ ball (0 : Euc 2) R_out) := by
        ext z; constructor
        · rintro ⟨⟨v, u⟩, hvu, rfl⟩; simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hvu
        · intro hz; exact ⟨euc4ToEuc2Prod z, hz, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      rw [hEq]; exact (hBvk_open.prod isOpen_ball).preimage euc4ToEuc2Prod_contDiff.continuous
    have hKsuppk_cpt : IsCompact K_supp_k :=
      (hKvk_cpt.prod (isCompact_closedBall (0 : Euc 2) R_out)).image euc2ProdToEuc4CLM.continuous
    have hBKk : B_dom_k ⊆ K_supp_k := Set.image_mono (Set.prod_mono hBvk_Kvk ball_subset_closedBall)
    have hΞk_id : ∀ z, z ∉ B_dom_k → Ξ_k.toEquiv z = z := fun z hz => by
      apply hΞk_supp z
      by_contra hnot; push Not at hnot
      apply hz
      exact ⟨(euc4FstCLM z, euc4SndCLM z), ⟨hnot.1, mem_ball_zero_iff.mpr hnot.2⟩,
        euc2ProdToEuc4_euc4ToEuc2Prod z⟩
    obtain ⟨Ψ_k, hΨk_K, hΨk_out, hΨk_maps⟩ :=
      exists_smoothDiffeo4D_of_compact_supported hWk_open hBdomk_open hKsuppk_cpt hBKk hShell_Wk
        hFk_cd hFk_bij hWk_inj Ξ_k hΞk_id
    have hBk_img_sub : F_k '' B_dom_k ⊆ F_k '' K_supp_k := Set.image_mono hBKk
    have hΨk_fix_E : ∀ y ∈ E_k_exc, Ψ_k y = y := fun y hy =>
      hΨk_out y fun hyB => Set.disjoint_left.mp hShell_E (hBk_img_sub hyB) hy
    have hClear_D₃ : Disjoint (Ψ_k '' Set.range D₂.framing) (stage3WhitneyObstacle P Qv.Q.S.F') := by
      rw [Set.disjoint_left]
      rintro _ ⟨y, hy, rfl⟩ hObs
      have hy_eq : Ψ_k y = y := Ψ_k.injective
        (hΨk_fix_E (Ψ_k y) (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hObs)))))))
      rw [hy_eq] at hObs
      exact Set.disjoint_left.mp D₂.disjoint_K hy hObs
    obtain ⟨D₃_raw, hD₃raw_fr, _, hD₃raw_reg⟩ := exists_regular_sphere_mapDiffeo_M D₂ Ψ_k hClear_D₃ hD₂_reg
    -- Shrink `D₃_raw` normal bundle by `s_v := min 1 (r_v_small / r_v1)` so `r_v2 := s_v * r_v1 ≤ r_v_small`!
    let s_v : ℝ := min 1 (r_v_small / r_v1)
    have hs_v_pos : 0 < s_v := lt_min zero_lt_one (div_pos hrv_small_pos hr_v1_pos)
    have hs_v_le1 : s_v ≤ 1 := min_le_left _ _
    let r_v2 : ℝ := s_v * r_v1
    have hr_v2_pos : 0 < r_v2 := mul_pos hs_v_pos hr_v1_pos
    have hr_v2_le : r_v2 ≤ r_v_small := by
      dsimp only [r_v2]
      have h1 : s_v ≤ r_v_small / r_v1 := min_le_right _ _
      have := mul_le_mul_of_nonneg_right h1 hr_v1_pos.le
      rwa [div_mul_cancel₀ _ hr_v1_pos.ne'] at this
    obtain ⟨D₃, hD₃_fr, hD₃_reg⟩ := exists_regular_sphere_normal_reparam_M D₃_raw
      (swarmNormalScale2D s_v hs_v_pos) (swarmNormalScale2D_mapsTo_closedD2 hs_v_pos hs_v_le1) hD₃raw_reg
    have hD₃_core : ∀ q : SphereS2, D₃.core q = Ψ_k (D₂.core q) := fun q => by
      change D₃.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = _
      rw [hD₃_fr, hD₃raw_fr]; simp [swarmNormalScale2D, smul_zero]; rfl
    have hrn_le_patch : r_n ≤ L.r_patch := (hrn_le.trans (min_le_left _ _)).trans (half_lt_self L.hr_patch).le
    have hrn_le_eps : r_n ≤ ε_k / 2 := hrn_le.trans (min_le_right _ _)
    -- Exact stretched patch formula on `closedBall 0 r_n`!
    have hD₃_patch : ∀ (u : Euc 2) (hu : u ∈ closedBall (0 : Euc 2) r_n) (v : ClosedD2),
        D₃.framing (⟨L.patch₀ u, L.hpatch₀_S2 u (closedBall_subset_closedBall hrn_le_patch hu)⟩, v) =
          F_k (euc2ProdToEuc4 (x_k.1 + r_v2 • v.1, (R_mid / r_n) • u)) := by
      intro u hu v
      rw [hD₃_fr, hD₃raw_fr, hD₂_patch u (closedBall_subset_closedBall hrn_le_patch hu)]
      have hrv : r_v1 • (swarmNormalScale2D s_v hs_v_pos).toEquiv v.1 = r_v2 • v.1 := by
        simp [swarmNormalScale2D, r_v2, smul_smul, mul_comm]
      rw [hrv]
      have hv_Pk : x_k.1 + r_v2 • v.1 ∈ P_k := Or.inr (by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr_v2_pos.le]
        exact (mul_le_of_le_one_right hr_v2_pos.le (mem_closedBall_zero_iff.mp v.2)).trans hr_v2_le)
      have hz_K : euc2ProdToEuc4 (x_k.1 + r_v2 • v.1, u) ∈ K_supp_k := by
        refine ⟨(x_k.1 + r_v2 • v.1, u), ⟨hBvk_Kvk (hPk_Bvk hv_Pk), ?_⟩, rfl⟩
        rw [mem_closedBall_zero_iff]
        have hu_le : ‖u‖ ≤ r_n := mem_closedBall_zero_iff.mp hu
        have hu_lt : ‖u‖ ≤ 1 := by
          have hu_le_L : ‖u‖ ≤ L.r_patch := hu_le.trans hrn_le_patch
          -- `u ∈ ball 0 L.R_chart` has `‖u‖ < r_loc / 2 < 1`:
          have h0u := hBarrier (euc2ProdToEuc4 (0, u)) (L.hW_sub (L.hu_in_W u (closedBall_subset_closedBall hrn_le_patch hu)))
          have hnorm_u : ‖u‖ = ‖euc2ProdToEuc4 (0, u)‖ := by
            have hsq : ‖u‖ ^ 2 = ‖euc2ProdToEuc4 (0, u)‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
              simp [euc2ProdToEuc4]
            nlinarith [norm_nonneg u, norm_nonneg (euc2ProdToEuc4 (0, u))]
          have hrloc_le : r_loc ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
          linarith
        dsimp only [R_out]; linarith
      rw [hΨk_K _ hz_K, hΞk_lin _ _ (hχk_one _ hv_Pk) (mem_closedBall_zero_iff.mp hu)]
    -- Check `D₃.core '' A_out₃` avoids closed `(G k).bodyCarrier` AND ALL `D₃.core` lies in `O_small \ swarmFreshExterior OG G k`!
    let A_out₃ : Set SphereS2 := {q : SphereS2 | q.1 ∉ L.patch₀ '' ball (0 : Euc 2) r_n}
    have hAout₃_cpt : IsCompact A_out₃ :=
      swarmTwoRound_isCompact_subPatch_compl L (D k).sphere (D k).regular
        zero_lt_one zero_lt_one (fun _ _ _ _ => rfl) hK_disj_L hrn_pos hrn_le_patch
    have hD₃_core_ext : ∀ q : SphereS2, D₃.core q ∈ O_small ∧ D₃.core q ∉ E_k_exc := by
      intro q
      rw [hD₃_core]
      have hq2_O : D₂.core q ∈ O_small := hD₂core_O (hD₂_core_range ▸ ⟨q, rfl⟩)
      have hq2_not_E : D₂.core q ∉ E_k_exc := by
        have hq2_mem : D₂.core q ∈ Ψ_for '' Set.range D₁.core := hD₂_core_range ▸ ⟨q, rfl⟩
        rintro (((hExt | hTor) | hGA) | hGB)
        · exact Set.disjoint_left.mp hD₂core_ext hq2_mem hExt
        · rcases mem_iUnion.mp hTor with ⟨j, hj⟩
          exact Set.disjoint_left.mp (hD₂core_tor j) hq2_mem hj
        · rcases mem_iUnion.mp hGA with ⟨j, hj⟩
          exact Set.disjoint_left.mp (hD₂core_s2 j) hq2_mem (Or.inl hj)
        · rcases mem_iUnion.mp hGB with ⟨j, hj⟩
          exact Set.disjoint_left.mp (hD₂core_s2 j) hq2_mem (Or.inr hj)
      by_cases hB : D₂.core q ∈ F_k '' B_dom_k
      · exact ⟨hShell_O (hBk_img_sub (hΨk_maps hB)),
          Set.disjoint_left.mp hShell_E (hBk_img_sub (hΨk_maps hB))⟩
      · rw [hΨk_out _ hB]; exact ⟨hq2_O, hq2_not_E⟩
    have hD₃_Aout₃_clear : ∀ q ∈ A_out₃, D₃.core q ∉ (G k).toEmbeddedCappedGrope4D.bodyCarrier := by
      intro q hq_out₃ hBody
      have hnotE := (hD₃_core_ext q).2
      rw [hBodyEq k] at hBody
      rcases hBody with ((hRet | hTor) | hGA) | hGB
      · -- `D₃.core q ∈ S1.B.swarmRetainedBase S1.ρ k`: impossible!
        rw [hD₃_core] at hRet
        by_cases hq_inL : q.1 ∈ L.patch₀ '' ball (0 : Euc 2) L.r_patch
        · rcases hq_inL with ⟨u, hu_L, hu_eq⟩
          have hu_ge_rn : r_n ≤ ‖u‖ := by
            by_contra! hlt; exact hq_out₃ ⟨u, mem_ball_zero_iff.mpr hlt, hu_eq⟩
          have hq_sub : q = ⟨L.patch₀ u, L.hpatch₀_S2 u (ball_subset_closedBall hu_L)⟩ := Subtype.ext hu_eq.symm
          have hD2_u : D₂.core q = F_k (euc2ProdToEuc4 (x_k.1, u)) := by
            change D₂.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = _
            rw [hq_sub, hD₂_patch u (ball_subset_closedBall hu_L)]
            simp [smul_zero]
          rw [hD2_u] at hRet
          have hx_Pk : x_k.1 ∈ P_k := Or.inr (mem_closedBall_self hrv_small_pos.le)
          have hu_lt1 : ‖u‖ < 1 := by
            have h0u := hBarrier (euc2ProdToEuc4 (0, u)) (L.hW_sub (L.hu_in_W u (ball_subset_closedBall hu_L)))
            have hnorm_u : ‖u‖ = ‖euc2ProdToEuc4 (0, u)‖ := by
              have hsq : ‖u‖ ^ 2 = ‖euc2ProdToEuc4 (0, u)‖ ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
                simp [euc2ProdToEuc4]
              nlinarith [norm_nonneg u, norm_nonneg (euc2ProdToEuc4 (0, u))]
            have hrloc_le : r_loc ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
            linarith
          have hz_B : euc2ProdToEuc4 (x_k.1, u) ∈ B_dom_k :=
            ⟨(x_k.1, u), ⟨hPk_Bvk hx_Pk, mem_ball_zero_iff.mpr (by dsimp only [R_out]; linarith)⟩, rfl⟩
          rw [hΨk_K _ (hBKk hz_B)] at hRet
          have hΞz_K : Ξ_k.toEquiv (euc2ProdToEuc4 (x_k.1, u)) ∈ K_supp_k := hBKk (by
            by_contra hnot
            exact hnot ((Ξ_k.toEquiv.injective (hΞk_id _ hnot)).symm ▸ hz_B))
          have hlt_u : (1 / R_mid) * r_n < ‖u‖ := by
            have h1R : 1 / R_mid < 1 := by
              rw [div_lt_one (by dsimp only [R_mid]; linarith)]; dsimp only [R_mid]; linarith
            have : (1 / R_mid) * r_n < r_n := mul_lt_of_lt_one_left hrn_pos h1R
            linarith
          have hpush := hΞk_push x_k.1 u 1 (hχk_one _ hx_Pk) zero_lt_one (by dsimp only [R_mid]; linarith) hlt_u
          exact hShell_out _ hΞz_K hpush hRet
        · -- `q ∈ A_out`: identical push-off contradiction!
          by_cases hB : D₂.core q ∈ F_k '' B_dom_k
          · rcases hB with ⟨z, hzB, hzEq⟩
            rw [← hzEq, hΨk_K z (hBKk hzB)] at hRet
            have hΞz_K : Ξ_k.toEquiv z ∈ K_supp_k := hBKk (by
              by_contra hnot
              exact hnot ((Ξ_k.toEquiv.injective (hΞk_id _ hnot)).symm ▸ hzB))
            by_cases hnorm1 : 1 < ‖euc4SndCLM z‖
            · exact hShell_out _ hΞz_K (hnorm1.trans_le (hΞk_norm z)) hRet
            · push Not at hnorm1
              rcases hzB with ⟨⟨v, u⟩, ⟨hvB, _⟩, rfl⟩
              have hu1 : ‖u‖ ≤ 1 := by simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hnorm1
              have hvK := hBvk_Kvk hvB
              let p : StandardHandle :=
                (⟨v, mem_closedBall_zero_iff.mpr ((hKvk_in v hvK).1.le.trans (by norm_num))⟩,
                 ⟨u, mem_closedBall_zero_iff.mpr hu1⟩)
              have hpH : p ∈ H_k := ⟨fun j => ((hKvk_in v hvK).2 j).le, ⟨q, hq_inL, hzEq.symm⟩⟩
              have hχ1 : χ_k v = 1 := hχk_one v (Or.inl ⟨p, hpH, rfl⟩)
              have hu_ge : ε_k ≤ ‖u‖ := hε_k_min p hpH
              have hlt_u : (1 / R_mid) * r_n < ‖u‖ := by
                have h1R : 1 / R_mid ≤ 1 := div_le_one_of_le₀ (by dsimp only [R_mid]; linarith)
                  (by dsimp only [R_mid]; linarith)
                have h1 : (1 / R_mid) * r_n ≤ r_n := mul_le_of_le_one_left hrn_pos.le h1R
                linarith
              have hpush := hΞk_push v u 1 hχ1 zero_lt_one (by dsimp only [R_mid]; linarith) hlt_u
              exact hShell_out _ hΞz_K hpush hRet
          · rw [hΨk_out _ hB] at hRet
            rcases hRet with ⟨_, ⟨p, hp_ret, rfl⟩, hEq⟩
            have hpH : p ∈ H_k := ⟨hp_ret, ⟨q, hq_inL, hEq.symm⟩⟩
            have hvB : (p.1 : Euc 2) ∈ B_vk := hPk_Bvk (Or.inl ⟨p, hpH, rfl⟩)
            have huB : (p.2 : Euc 2) ∈ ball (0 : Euc 2) R_out :=
              mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp p.2.2).trans_lt (by dsimp only [R_out]; linarith))
            exact hB ⟨handleToEuc4 p, ⟨(p.1.1, p.2.1), ⟨hvB, huB⟩, rfl⟩, hEq⟩
      · exact hnotE (Or.inl (Or.inl (Or.inr hTor)))
      · exact hnotE (Or.inl (Or.inr hGA))
      · exact hnotE (Or.inr hGB)
    -- Step 4: Two normal-tube shrinks + `exists_normalized_patch_fibre_v3` → exact product meridian!
    obtain ⟨s1, hs1, _, D_s1, hDs1_fr, hDs1_reg, hDs1_body⟩ :=
      exists_shrink_sphere_into_open D₃ hD₃_reg hAout₃_cpt (hClosed k).1.isOpen_compl
        (by rintro _ ⟨q, hq, rfl⟩; exact hD₃_Aout₃_clear q hq)
    let O_all : Set M := (swarmFreshExterior OG G k)ᶜ ∩ O_small
    have hOall_open : IsOpen O_all := (hClosed k).2.isOpen_compl.inter hO_open
    obtain ⟨s2, hs2, _, D_s2, hDs2_fr, hDs2_reg, hDs2_all⟩ :=
      exists_shrink_sphere_into_open D_s1 hDs1_reg isCompact_univ hOall_open
        (by
          rintro _ ⟨q, -, rfl⟩
          have hcore : D_s1.core q = D₃.core q := by
            change D_s1.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = _
            rw [hDs1_fr]; simp [smul_zero]; rfl
          rw [hcore]
          exact ⟨fun hExt => (hD₃_core_ext q).2 (Or.inl (Or.inl (Or.inl hExt))), (hD₃_core_ext q).1⟩)
    -- Normalize via `(S1.T k).swarm_normalization`!
    obtain ⟨ψ, hfix, hmap, hbase⟩ := (S1.T k).swarm_normalization
    have hxgap (j : Fin (S1.C k).g) : (S1.δ k).1 j < ‖(x_k : Euc 2) - (S1.C k).u j‖ := hxk_in_Vint.2 j
    let r_v_cur : ℝ := s2 * (s1 * r_v2)
    have hrv_cur_pos : 0 < r_v_cur := mul_pos hs2 (mul_pos hs1 hr_v2_pos)
    obtain ⟨R_norm, hR_norm, hRoom⟩ := (S1.T k).swarm_normalized_patch_room ψ hfix hmap
      (hxk_room.trans ((Qv.Q.bandStart_lt_half k).trans (by norm_num))) hxgap hrv_small_pos
    let s3 : ℝ := min 1 (r_v_small / (2 * r_v_cur))
    have hs3_pos : 0 < s3 := lt_min zero_lt_one (by positivity)
    have hs3_le1 : s3 ≤ 1 := min_le_left _ _
    let r_v3 : ℝ := s3 * r_v_cur
    have hr_v3_pos : 0 < r_v3 := mul_pos hs3_pos hrv_cur_pos
    have hr_v3_lt : r_v3 < r_v_small := by
      dsimp only [r_v3]
      have h1 : s3 ≤ r_v_small / (2 * r_v_cur) := min_le_right _ _
      have h2 : s3 * r_v_cur ≤ r_v_small / 2 := by
        have := mul_le_mul_of_nonneg_right h1 hrv_cur_pos.le
        rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ hrv_cur_pos.ne'] at this
      linarith
    obtain ⟨D_s3, hDs3_fr, hDs3_reg⟩ := exists_regular_sphere_normal_reparam_M D_s2
      (swarmNormalScale2D s3 hs3_pos) (swarmNormalScale2D_mapsTo_closedD2 hs3_pos hs3_le1) hDs2_reg
    obtain ⟨s_fin, hs_fin_pos, hs_fin_lt, a, _, ha_maps, ha_eq⟩ :=
      exists_normalized_patch_fibre_v3 ψ x_k.1 hr_v3_pos hR_norm
    obtain ⟨D_fin, hDf_fr, hDf_reg⟩ := exists_regular_sphere_normal_reparam_M D_s3 a ha_maps hDs3_reg
    have hDf_to_D3 : ∀ (q : SphereS2) (v : ClosedD2),
        ∃ v₃ : ClosedD2, v₃.1 = (s1 * (s2 * s3)) • a.toEquiv v.1 ∧ D_fin.framing (q, v) = D₃.framing (q, v₃) := by
      intro q v; rw [hDf_fr, hDs3_fr, hDs2_fr, hDs1_fr]
      exact ⟨_, by simp [swarmNormalScale2D, smul_smul], rfl⟩
    have hDf_to_Ds1 : ∀ (q : SphereS2) (v : ClosedD2),
        ∃ v' : ClosedD2, D_fin.framing (q, v) = D_s1.framing (q, v') := fun q v => by
      rw [hDf_fr, hDs3_fr, hDs2_fr]; exact ⟨_, rfl⟩
    have hDf_to_Ds2 : ∀ (q : SphereS2) (v : ClosedD2),
        ∃ v' : ClosedD2, D_fin.framing (q, v) = D_s2.framing (q, v') := fun q v => by
      rw [hDf_fr, hDs3_fr]; exact ⟨_, rfl⟩
    -- Embedded patch `patch_fin u := ⟨L.patch₀ (r_exact • u.1), _⟩` where `r_exact := r_n / R_mid`!
    let r_exact : ℝ := r_n / R_mid
    have hr_exact_pos : 0 < r_exact := div_pos hrn_pos (by dsimp only [R_mid]; linarith)
    have hr_exact_lt_rn : r_exact < r_n := by
      dsimp only [r_exact]; rw [div_lt_iff₀ (by dsimp only [R_mid]; linarith)]
      dsimp only [R_mid]; nlinarith
    have hp_maps : ∀ u : ClosedD2, r_exact • u.1 ∈ closedBall (0 : Euc 2) r_n := fun u => by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr_exact_pos.le]
      exact (mul_le_of_le_one_right hr_exact_pos.le (mem_closedBall_zero_iff.mp u.2)).trans hr_exact_lt_rn.le
    have hp_cont : Continuous (fun u : ClosedD2 =>
        (⟨L.patch₀ (r_exact • u.1), L.hpatch₀_S2 _ (closedBall_subset_closedBall hrn_le_patch (hp_maps u))⟩ : SphereS2)) := by
      refine Continuous.subtype_mk ?_ _
      refine L.hpatch₀_cd.continuousOn.comp_continuous (continuous_subtype_val.const_smul r_exact) fun u => ?_
      have hcb := mem_closedBall_zero_iff.mp (closedBall_subset_closedBall hrn_le_patch (hp_maps u))
      rw [mem_ball_zero_iff]; linarith [L.hr_patch]
    let patch_fin : C(ClosedD2, SphereS2) := ⟨_, hp_cont⟩
    have hp_inj : Injective patch_fin := fun u₁ u₂ hEq => by
      have hv : L.patch₀ (r_exact • u₁.1) = L.patch₀ (r_exact • u₂.1) := congrArg Subtype.val hEq
      have hsm := L.hpatch₀_inj (closedBall_subset_closedBall hrn_le_patch (hp_maps u₁))
        (closedBall_subset_closedBall hrn_le_patch (hp_maps u₂)) hv
      exact Subtype.ext (smul_right_injective (Euc 2) hr_exact_pos.ne' hsm)
    have hp_emb : IsEmbedding patch_fin := (patch_fin.continuous.isClosedEmbedding hp_inj).isEmbedding
    have hp_center : patch_fin ⟨0, mem_closedBall_self zero_le_one⟩ = swarmContractionHitPole := by
      apply Subtype.ext; change L.patch₀ (r_exact • (0 : Euc 2)) = swarmContractionHitPole.1
      rw [smul_zero, L.hpatch₀_0]
    have hAvoid : Disjoint (Set.range D_fin.framing) (swarmFreshExterior OG G k) := by
      rw [Set.disjoint_left]
      rintro _ ⟨⟨q, v⟩, rfl⟩ hE
      obtain ⟨v', hv'⟩ := hDf_to_Ds2 q v
      rw [hv'] at hE
      exact (hDs2_all ⟨(q, v'), ⟨trivial, trivial⟩, rfl⟩).1 hE
    have hSubO : Set.range D_fin.framing ⊆ O_small := by
      rintro _ ⟨⟨q, v⟩, rfl⟩
      obtain ⟨v', hv'⟩ := hDf_to_Ds2 q v
      rw [hv']; exact (hDs2_all ⟨(q, v'), ⟨trivial, trivial⟩, rfl⟩).2
    obtain ⟨hroom, hgap, _⟩ := hRoom s_fin hs_fin_pos hs_fin_lt
    let DF' := swarmFreshSphereWeaken OG G k D_fin hAvoid
    refine ⟨DF', patch_fin, ψ.toEquiv.symm x_k.1, s_fin, hDf_reg, hp_emb, hp_center,
      hs_fin_pos, hroom, hgap, ?_, ?_, hAvoid, hO_joint.mono (union_subset_union Subset.rfl hSubO)⟩
    · -- Exact product meridian matching `(G k).stage1.baseMap`!
      intro u v
      change D_fin.framing (patch_fin u, v) = (S1.T k).stage.baseMap _
      rw [hbase]
      obtain ⟨v₃, hv₃_eq, hfr⟩ := hDf_to_D3 (patch_fin u) v
      rw [hfr]
      change D₃.framing (⟨L.patch₀ (r_exact • u.1), _⟩, v₃) = _
      rw [hD₃_patch (r_exact • u.1) (hp_maps u) v₃, hv₃_eq]
      have hrv_eq : r_v2 • ((s1 * (s2 * s3)) • a.toEquiv v.1) = r_v3 • a.toEquiv v.1 := by
        rw [smul_smul]; congr 1; dsimp only [r_v3, r_v_cur]; ring
      have hu_eq : (R_mid / r_n) • (r_exact • u.1) = u.1 := by
        rw [smul_smul]; dsimp only [r_exact]
        have h1 : (R_mid / r_n) * (r_n / R_mid) = 1 := by
          field_simp [hrn_pos.ne', (show (0 : ℝ) < R_mid by dsimp only [R_mid]; linarith).ne']
        rw [h1, one_smul]
      rw [hrv_eq, hu_eq, ha_eq v.1]; rfl
    · -- Off-patch clearance from `(G k).bodyCarrier`!
      rw [Set.disjoint_left]
      rintro _ ⟨⟨q, v⟩, hq_not, rfl⟩ hBody
      by_cases hq_in : q.1 ∈ L.patch₀ '' ball (0 : Euc 2) r_n
      · rcases hq_in with ⟨u, hu_b, hu_eq⟩
        have hu_gt : r_exact < ‖u‖ := by
          by_contra! hle
          apply hq_not
          let u' : ClosedD2 := ⟨r_exact⁻¹ • u, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_exact_pos.le),
              inv_mul_eq_div, div_le_one hr_exact_pos]; exact hle⟩
          refine ⟨u', Subtype.ext ?_⟩
          change L.patch₀ (r_exact • (r_exact⁻¹ • u)) = q.1
          rw [smul_smul, mul_inv_cancel₀ hr_exact_pos.ne', one_smul, hu_eq]
        obtain ⟨v₃, hv₃_eq, hfr⟩ := hDf_to_D3 q v
        have hq_sub : q = ⟨L.patch₀ u, L.hpatch₀_S2 u (closedBall_subset_closedBall hrn_le_patch (ball_subset_closedBall hu_b))⟩ :=
          Subtype.ext hu_eq.symm
        change D_fin.framing (q, v) ∈ _ at hBody
        rw [hfr, hq_sub, hD₃_patch u (ball_subset_closedBall hu_b) v₃, hv₃_eq] at hBody
        have hrv_eq : r_v2 • ((s1 * (s2 * s3)) • a.toEquiv v.1) = r_v3 • a.toEquiv v.1 := by
          rw [smul_smul]; congr 1; dsimp only [r_v3, r_v_cur]; ring
        rw [hrv_eq] at hBody
        have hv_Pk : x_k.1 + r_v3 • a.toEquiv v.1 ∈ P_k := Or.inr (by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr_v3_pos.le]
          exact (mul_le_of_le_one_right hr_v3_pos.le (mem_closedBall_zero_iff.mp (ha_maps v.2))).trans hr_v3_lt.le)
        have hu'_gt1 : 1 < ‖(R_mid / r_n) • u‖ := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by dsimp only [R_mid]; linarith) hrn_pos.le)]
          have h1 : (R_mid / r_n) * r_exact = 1 := by
            dsimp only [r_exact]
            field_simp [hrn_pos.ne', (show (0 : ℝ) < R_mid by dsimp only [R_mid]; linarith).ne']
          nlinarith [div_pos (show (0 : ℝ) < R_mid by dsimp only [R_mid]; linarith) hrn_pos]
        have hu'_le : ‖(R_mid / r_n) • u‖ ≤ R_out := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by dsimp only [R_mid]; linarith) hrn_pos.le)]
          have hu_lt : ‖u‖ < r_n := mem_ball_zero_iff.mp hu_b
          have hle_mid : (R_mid / r_n) * ‖u‖ ≤ R_mid := by
            have := mul_le_mul_of_nonneg_left hu_lt.le
              (div_nonneg (show (0 : ℝ) ≤ R_mid by dsimp only [R_mid]; linarith) hrn_pos.le)
            rwa [div_mul_cancel₀ _ hrn_pos.ne'] at this
          dsimp only [R_mid, R_out] at hle_mid ⊢; linarith
        have hz_K : euc2ProdToEuc4 (x_k.1 + r_v3 • a.toEquiv v.1, (R_mid / r_n) • u) ∈ K_supp_k :=
          ⟨(x_k.1 + r_v3 • a.toEquiv v.1, (R_mid / r_n) • u),
            ⟨hBvk_Kvk (hPk_Bvk hv_Pk), mem_closedBall_zero_iff.mpr hu'_le⟩, rfl⟩
        rw [hBodyEq k] at hBody
        rcases hBody with ((hRet | hTor) | hGA) | hGB
        · exact hShell_out _ hz_K (by simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hu'_gt1) hRet
        · exact Set.disjoint_left.mp hShell_E ⟨_, hz_K, rfl⟩ (Or.inl (Or.inl (Or.inr hTor)))
        · exact Set.disjoint_left.mp hShell_E ⟨_, hz_K, rfl⟩ (Or.inl (Or.inr hGA))
        · exact Set.disjoint_left.mp hShell_E ⟨_, hz_K, rfl⟩ (Or.inr hGB)
      · obtain ⟨v', hv'⟩ := hDf_to_Ds1 q v
        change D_fin.framing (q, v) ∈ _ at hBody
        rw [hv'] at hBody
        exact hDs1_body ⟨(q, v'), ⟨hq_in, trivial⟩, rfl⟩ hBody
  choose DF patch c s hReg hEmb hCenter hPos hRoom hGap hMer hClose hAvoid hSmall using hlocal
  have hForeign (k l : OG.κ) (hne : k ≠ l) :
      Disjoint (range (DF k).framing) (G l).toEmbeddedCappedGrope4D.bodyCarrier :=
    (hAvoid k).mono_right ((subset_iUnion (fun l : {l : OG.κ // k ≠ l} =>
      (G l.1).toEmbeddedCappedGrope4D.bodyCarrier) ⟨l, hne⟩).trans subset_union_right)
  have hCaps (k l : OG.κ) :
      Disjoint (range (DF k).framing) (G l).toEmbeddedCappedGrope4D.capsCarrier :=
    (hAvoid k).mono_right ((subset_iUnion (fun l => (G l).toEmbeddedCappedGrope4D.capsCarrier) l).trans
      (subset_union_right.trans subset_union_left))
  have hCol (k l : OG.κ) :
      Disjoint (range (DF k).framing) (range (OG.outerCollar l).collarMap) :=
    (hAvoid k).mono_right ((subset_iUnion (fun l => range (OG.outerCollar l).collarMap) l).trans
      (subset_union_right.trans (subset_union_left.trans subset_union_left)))
  exact ⟨P1AStage4FreshDualData.ofGeneralProductMeridians OG G DF hReg patch
    (fun _ => swarmContractionHitPole) hEmb hCenter c s hPos hRoom hGap hMer hClose
    hForeign hCaps (fun k => hCol k k) hSmall (fun k l _ => hCol k l)⟩

end UnconditionalFreshDual

/-! ## Section 4: Obligation 2B Round-2 Contraction Closer & Master Non-Circular Reductions -/

section Round2ContractionCloser

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Obligation 2B Round-2 Contraction Sphere & Fresh-Dual Closer (`swarm_twoRound_freshDual_of_round2_capB`)**:
Given **ANY** `S1 : SwarmTorusStage1NeckHandoff Qv hLift` (NO pre-base budget!), **ANY**
`S2 : SwarmTorusStage2BranchHandoff S1 (swarmGuidePieceRadius η_fill)` (with Stage-1 tori and
Stage-2 carriers avoiding `Qv.swarmClosedTorusCarrier k`), and ANY Round-2 smooth regular B-caps
`M_B k` (agreeing with `scaledEmbed ∘ swarmModelMeridianB` on `{1/2 ≤ ‖u‖ ≤ 1}`, avoiding collars,
Whitney cores, Stage-1 tori, and Stage-2 carriers, with control diameter
`chainControlRadius (swarmGuideDualCoreRadius η_fill) 3`), unconditionally constructs the Round-2
contraction spheres `D_round2 k` via `exists_swarmGuide_contraction_of_capB` AND emits
`Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound G)`! -/
theorem swarm_twoRound_freshDual_of_round2_capB
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
    {hLift : SwarmCliffordModelLiftEq Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift)
    (S2 : SwarmTorusStage2BranchHandoff S1 (swarmGuidePieceRadius η_fill))
    (A : ∀ k, Stage2BasisAttachments (S1.T k).stage)
    (hA_eq : ∀ k j, (A k).A j = S2.GA k j)
    (hB_eq : ∀ k j, (A k).B j = S2.GB k j)
    (hPieces : Prop16_2GropePieceControl Qv.Q.toOG_twoRound S1.T A)
    (hTight : ∀ k, HasControlDiameter r (swarmGuideGropeTightRadius η_fill)
      ((A k).grope.bodyCarrier ∪ (A k).grope.openCapsCarrier))
    (M_B : ∀ k : Qv.Q.S.κ, SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
      (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))))
    (hMB_collar : ∀ k (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      (M_B k).disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p))
    (hMB_collars : ∀ k l : Qv.Q.S.κ,
      Disjoint (Set.range (M_B k).disc.framing) (Set.range (Qv.Q.S.outerCollar l).collarMap))
    (hMB_whitney : ∀ k l : Qv.Q.S.κ,
      Disjoint (Set.range (M_B k).disc.framing) (Set.range (Qv.Q.S.whitney l).core))
    (hMB_small : ∀ k, HasControlDiameter r
      (chainControlRadius (swarmGuideDualCoreRadius η_fill) 3 (by omega))
      (Set.range (M_B k).disc.framing))
    (hTor_clear : ∀ k l j,
      Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (Qv.swarmClosedTorusCarrier k ∪ Set.range (M_B k).disc.framing))
    (hStage2_clear : ∀ k l,
      (∀ j, Disjoint (S2.GA l j).carrier (Qv.swarmClosedTorusCarrier k ∪ Set.range (M_B k).disc.framing)) ∧
      (∀ j, Disjoint (S2.GB l j).carrier (Qv.swarmClosedTorusCarrier k ∪ Set.range (M_B k).disc.framing))) :
    Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound
      (fun k => (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints)) := by
  classical
  have hChart_small : ∀ t, stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      chainControlRadius (swarmGuideDualCoreRadius η_fill) 3 (by omega) t := fun t =>
    (stage4PieceRadius_le_fill (stage4TwoRoundEta_v4 η_fill) t).trans
      ((swarmTorusTwoRoundChainBudget η_fill t).trans (by
        unfold swarmGuideDualCoreRadius swarmGuidePieceRadius
        exact le_rfl))
  have hBuildD (k : Qv.Q.S.κ) :
      ∃ D : SwarmGuideContractionSphere Qv k (swarmGuideDualCoreRadius η_fill),
        Set.range D.sphere.core ⊆ Qv.swarmClosedTorusCarrier k ∪ Set.range (M_B k).disc.framing := by
    obtain ⟨D, _, hsub⟩ := exists_swarmGuide_contraction_of_capB Qv hLift k (M_B k)
      (hMB_collar k) (hMB_collars k) (hMB_whitney k) (hMB_small k) hChart_small
    exact ⟨D, hsub⟩
  choose D hD_sub using hBuildD
  exact swarm_twoRound_freshDual_unconditional_of_disjoint_spheres Qv S1 S2 A hA_eq hB_eq
    hPieces hTight D
    (fun k l j => (hTor_clear k l j).mono_right (hD_sub k))
    (fun k l => ⟨fun j => ((hStage2_clear k l).1 j).mono_right (hD_sub k),
      fun j => ((hStage2_clear k l).2 j).mono_right (hD_sub k)⟩)

/-- **Master Non-Circular General Reduction (`swarm_twoRound_torus_v4_canon_of_disjoint_spheres`)**:
Discharges `P1AStage4TorusAttachments_v4_canon` unconditionally from ANY `S1`, `S2`, and
contraction spheres `D` whose cores avoid Stage-1 tori and Stage-2 carriers — with **ZERO**
pre-base budget (`SwarmFreshDualPreBaseBudget`), **ZERO** `a_fresh`/`ρ_fresh` constraints on `S1`,
and **ZERO** `U_germ` assumptions! -/
theorem swarm_twoRound_torus_v4_canon_of_disjoint_spheres
    (hData : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq Qv),
      ∃ (S1 : SwarmTorusStage1NeckHandoff Qv hLift)
        (S2 : SwarmTorusStage2BranchHandoff S1 (swarmGuidePieceRadius η_fill))
        (D : ∀ k : Qv.Q.S.κ, SwarmGuideContractionSphere Qv k (swarmGuideDualCoreRadius η_fill)),
        (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) (Set.range (D k).sphere.core)) ∧
        (∀ k l,
          (∀ j, Disjoint (S2.GA l j).carrier (Set.range (D k).sphere.core)) ∧
          (∀ j, Disjoint (S2.GB l j).carrier (Set.range (D k).sphere.core)))) :
    P1AStage4TorusAttachments_v4_canon := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift
  obtain ⟨S1, S2, D, hTor, hS2⟩ := hData η_fill Qv hLift
  obtain ⟨A, hA_eq, hB_eq, _, _, ⟨hPieces⟩, hTight⟩ := swarm_guide_stage2_and_pieceControl S1 S2
  have hFresh := swarm_twoRound_freshDual_unconditional_of_disjoint_spheres Qv S1 S2 A
    (fun k j => congrFun (hA_eq k) j) (fun k j => congrFun (hB_eq k) j)
    hPieces hTight D hTor hS2
  exact ⟨S1.δ, S1.B, S1.ρ, S1.t, A, ⟨hPieces⟩, hFresh⟩

/-- Pure-DAG, zero-circularity two-round Stage-1 + Stage-2 + Round-2 B-cap package targeting
`P1AStage4TorusAttachments_v4_canon` directly! Notice `S1` is completely unconstrained by `S2` or
`M_B`, `S2` is built from `S1`, and `M_B` is built from `(S1, S2)`! -/
structure SwarmTwoRoundStage1Stage2CapBData
    {η η_branch η_capB : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v4 η P)
    (hLift : SwarmCliffordModelLiftEq Qv) where
  S1 : SwarmTorusStage1NeckHandoff Qv hLift
  S2 : SwarmTorusStage2BranchHandoff S1 η_branch
  M_B : ∀ k : Qv.Q.S.κ, SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
    (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)))
  hMB_collar : ∀ k (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
    (M_B k).disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p)
  hMB_collars : ∀ k l : Qv.Q.S.κ,
    Disjoint (Set.range (M_B k).disc.framing) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  hMB_whitney : ∀ k l : Qv.Q.S.κ,
    Disjoint (Set.range (M_B k).disc.framing) (Set.range (Qv.Q.S.whitney l).core)
  hMB_small : ∀ k, HasControlDiameter r η_capB (Set.range (M_B k).disc.framing)
  hTor_clear : ∀ k l j,
    Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (Qv.swarmClosedTorusCarrier k ∪ Set.range (M_B k).disc.framing)
  hStage2_clear : ∀ k l,
    (∀ j, Disjoint (S2.GA l j).carrier (Qv.swarmClosedTorusCarrier k ∪ Set.range (M_B k).disc.framing)) ∧
    (∀ j, Disjoint (S2.GB l j).carrier (Qv.swarmClosedTorusCarrier k ∪ Set.range (M_B k).disc.framing))

/-- **Master Non-Circular Round-2 B-Cap Reduction (`swarm_twoRound_torus_v4_canon_of_round2_capB`)**:
Unconditionally discharges `P1AStage4TorusAttachments_v4_canon` from `SwarmTwoRoundStage1Stage2CapBData`
(Stage-1 necks `S1` → general multi-punctured Stage-2 branches `S2` → Round-2 B-caps `M_B`)! -/
theorem swarm_twoRound_torus_v4_canon_of_round2_capB
    (hClosure : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq Qv),
      Nonempty (SwarmTwoRoundStage1Stage2CapBData
        (η_branch := swarmGuidePieceRadius η_fill)
        (η_capB := chainControlRadius (swarmGuideDualCoreRadius η_fill) 3 (by omega))
        Qv hLift)) :
    P1AStage4TorusAttachments_v4_canon := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift
  obtain ⟨W⟩ := hClosure η_fill Qv hLift
  obtain ⟨A, hA_eq, hB_eq, _, _, ⟨hPieces⟩, hTight⟩ := swarm_guide_stage2_and_pieceControl W.S1 W.S2
  have hFresh := swarm_twoRound_freshDual_of_round2_capB Qv W.S1 W.S2 A
    (fun k j => congrFun (hA_eq k) j) (fun k j => congrFun (hB_eq k) j) hPieces hTight
    W.M_B W.hMB_collar W.hMB_collars W.hMB_whitney W.hMB_small W.hTor_clear W.hStage2_clear
  exact ⟨W.S1.δ, W.S1.B, W.S1.ρ, W.S1.t, A, ⟨hPieces⟩, hFresh⟩

end Round2ContractionCloser

#print axioms swarmTwoRound_retainedBase_avoid_own_collar
#print axioms swarmTwoRound_retainedBase_avoid_own_tori
#print axioms swarmTwoRound_retainedBase_shell_clear
#print axioms swarmTwoRound_pushOff_single_foreign_retainedBase
#print axioms swarmTwoRound_pushOff_all_foreign_retainedBases
#print axioms swarm_twoRound_freshDual_unconditional_of_disjoint_spheres
#print axioms swarm_twoRound_freshDual_of_round2_capB
#print axioms swarm_twoRound_torus_v4_canon_of_disjoint_spheres
#print axioms swarm_twoRound_torus_v4_canon_of_round2_capB

end Poincare4DModern.Core
