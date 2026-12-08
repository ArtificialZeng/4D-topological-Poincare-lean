import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_OutCor_04B0_TightWidePlan4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_27_WideBodyData4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_24_ReserveChildACorridor4D
import Batteries.Tactic.OpenPrivate

/-!
# Frontier #3 `Sub2.5` `ChildA` — Module R2B_09D2: Sharp Wide Plans & Obstacle-Avoiding Wide Bodies
(`BKKPR15_16Stage4_SwarmP1AF3_R2B_09D2_SharpWidePlanAndAvoidBody4D`)

Exports the two sharp wide-body construction primitives needed to inhabit `R2BSub25ChildAShellSpecV3`
on the ACTUAL selected-wide Case-A body (with ZERO pre-thinning of `G` and ZERO edits to frozen files):
1. **`R2BSharpShellBounds Plan`** + **`r2b_09d2_exists_globalShellPlan_sharp`** +
   **`r2b_09d2_exists_wideGlobalPlan_sharp_with_margin`** +
   **`r2b_09d2_exists_wideGlobalPlan_sharp_limitClear`**:
   Extends `OutCorTightShellBounds` with the exact `τ_min`-separation and `ε_t1 ≤ τ_min / 16` bounds
   already proved inside `OutCor_04A`, while honoring an arbitrary torus-indexed ceiling `b`.
2. **`r2b_09d2_exists_wideBodyData_avoid`**:
   Adapts `CdxUltra25_27.cdxUltra25_exists_wideBodyData` by intersecting each Voronoi base neighborhood
   `U_base x` with `Z_obsᶜ` for an arbitrary closed obstacle `Z_obs` disjoint from
   `cdxUltra25_genericCoreSeamUnion G`, guaranteeing EVERY kept base `(B.branch x).C' '' K_base x`
   is 100% disjoint from `Z_obs`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private s2b_framedDiskBoundary_of_glued from Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2C2_GlobalBodyFamily4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-! ## Section 1: Pre-Plan `τ_min` and Sharp Wide Global Shell Plans -/

section SharpPlans

/-- Pre-plan per-branch `τ`-spacing `1 / (64 * (|inPunc y| + 1))`, depending ONLY on `Sel`. -/
def r2bTauMin
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : ℝ :=
  1 / (64 * (((s2b_inPunc_finite Sel y).toFinset.card : ℝ) + 1))

lemma r2bTauMin_bounds
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    0 < r2bTauMin Sel y ∧ r2bTauMin Sel y ≤ 1 / 64 := by
  have hm_ge : (1 : ℝ) ≤ ((s2b_inPunc_finite Sel y).toFinset.card : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (s2b_inPunc_finite Sel y).toFinset.card]
  refine ⟨by dsimp only [r2bTauMin]; positivity, ?_⟩
  dsimp only [r2bTauMin]
  rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 64)]
  linarith only [hm_ge]

/-- Sharp shell-parameter bounds extending `OutCorTightShellBounds Plan` with exact `τ_min`
spacing, `τ`-proximity, `ε_t1 ≤ τ_min / 16`, and `ε_t0 ≤ ε_s / 8`. -/
structure R2BSharpShellBounds
    {η η_cap η_pre2 η_sep η_tor : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
    {ρ_B : Qv.Q.S.κ → ℝ}
    (Plan : S2BGlobalShellPlan η_tor Qv hLift S1 sep G Sel V ρ_B) : Prop where
  toTight : OutCorTightShellBounds Plan
  hτ_min_eq : ∀ y, Plan.τ_min y = r2bTauMin Sel y
  hτ_close : ∀ p, |Plan.τ_star p - Plan.τ_p p| < Plan.τ_min (Sel.partner p.1 p.2).1 / 4
  hτ_sep : ∀ p₁ p₂, (Sel.partner p₁.1 p₁.2).1 = (Sel.partner p₂.1 p₂.2).1 → p₁ ≠ p₂ →
    Plan.τ_min (Sel.partner p₁.1 p₁.2).1 ≤ |Plan.τ_p p₁ - Plan.τ_p p₂|
  hεt1_le16 : ∀ p, Plan.ε_t1 p ≤ Plan.τ_min (Sel.partner p.1 p.2).1 / 16
  hεt0_le8 : ∀ p, Plan.ε_t0 p ≤ Plan.ε_s p / 8

omit [SecondCountableTopology M] in
private lemma r2b_09d2_exists_rW_collar
    {T : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C : SmoothCap4D b} {isB : Bool} (tr : S2BCollarTransition T V_inj C isB) :
    ∃ r_W : ℝ, 1 / 2 ≤ r_W ∧ r_W < 1 ∧
      ∀ u : ClosedD2, r_W ≤ ‖(u : Euc 2)‖ → euc2ProdToEuc4 (u.1, 0) ∈ tr.W_col := by
  obtain ⟨δ, hδ0, hδ⟩ := s2bAttachingCompact_isCompact.exists_thickening_subset_open tr.hW_open tr.hAtt_sub
  refine ⟨max (1 / 2) (1 - δ / 2), le_max_left _ _, max_lt (by norm_num) (by linarith only [hδ0]), fun u hu => ?_⟩
  have hu_pos : 0 < ‖(u : Euc 2)‖ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hu)
  have hu_le1 : ‖(u : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
  let θ : Euc 2 := ‖(u : Euc 2)‖⁻¹ • (u : Euc 2)
  have hθ : ‖θ‖ = 1 := by
    dsimp only [θ]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  apply hδ; refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (θ, 0),
    ⟨by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hθ,
     by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; norm_num⟩, ?_⟩
  rw [dist_eq_norm]
  have hsub : euc2ProdToEuc4 (u.1, 0) - euc2ProdToEuc4 (θ, 0) = euc2ProdToEuc4 ((‖(u : Euc 2)‖ - 1) • θ, 0) := by
    have hu_eq : (u : Euc 2) - θ = (‖(u : Euc 2)‖ - 1) • θ := by
      dsimp only [θ]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
    rw [← hu_eq]; ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4]
  rw [hsub]
  have hsq : ‖euc2ProdToEuc4 ((‖(u : Euc 2)‖ - 1) • θ, 0)‖ ^ 2 = (1 - ‖(u : Euc 2)‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [euc2ProdToEuc4, mkEuc4, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    have h1 : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq θ; rw [Fin.sum_univ_two, hθ] at this; simpa [Real.norm_eq_abs] using this.symm
    nlinarith only [h1]
  have hnm : ‖euc2ProdToEuc4 ((‖(u : Euc 2)‖ - 1) • θ, 0)‖ = 1 - ‖(u : Euc 2)‖ := by
    nlinarith only [hsq, hu_le1, norm_nonneg (euc2ProdToEuc4 ((‖(u : Euc 2)‖ - 1) • θ, 0))]
  rw [hnm]; linarith only [(le_max_right _ _).trans hu, hδ0]

set_option maxHeartbeats 3000000 in
/-- Sharp global shell plan honoring an arbitrary torus-indexed ceiling `a` AND certifying
`R2BSharpShellBounds Plan`. -/
theorem r2b_09d2_exists_globalShellPlan_sharp
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise (Disjoint on fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall))
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
    {ρ_B : Qv.Q.S.κ → ℝ} (hρB_cl : IsClosed (s2bThinCapBdyB Qv ρ_B))
    (hρB_disj : ∀ k j, S1.isParTorus k j →
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (s2bThinCapBdyB Qv ρ_B))
    (a : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ) (ha : ∀ t, 0 < a t) :
    ∃ Plan : S2BGlobalShellPlan (stage4TwoRoundEta_v4 η_fill) Qv hLift S1 sep G Sel V ρ_B,
      (∀ p, Plan.ε_s p < a (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)) ∧
      R2BSharpShellBounds Plan := by
  classical
  let Idx := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  let TorIdx := SwarmV5.SwarmStage1ParPunctureIdx S1
  let tr : ∀ y : Idx, S2BCollarTransition ((S1.t y.1).torusMap (s2bParBranchTorusIdx y).2.1)
      (V.V_inj (s2bParBranchTorusIdx y)) (G.C y) y.2.1.isRight :=
    fun y => Classical.choice (s2b_exists_parBranch_collarTransition G V y)
  let inPuncFin (y : Idx) : Finset (S2BPuncIdx Sel) := (s2b_inPunc_finite Sel y).toFinset
  let mY (y : Idx) : ℕ := (inPuncFin y).card
  let eY (y : Idx) : Fin (mY y) ≃ {p : S2BPuncIdx Sel // (Sel.partner p.1 p.2).1 = y} :=
    ((inPuncFin y).equivFin.symm).trans
      (Equiv.subtypeEquivRight fun _ => Set.Finite.mem_toFinset (s2b_inPunc_finite Sel y))
  let ptsY (y : Idx) : Finset ClosedD2 := Sel.P y ∪ (inPuncFin y).image fun p => (Sel.partner p.1 p.2).2
  let maxNormY (y : Idx) : ℝ := if hne : (ptsY y).Nonempty then (ptsY y).sup' hne (fun u => ‖(u : Euc 2)‖) else 0
  have hmaxNorm_lt (y : Idx) : maxNormY y < G.r_col y := by
    dsimp only [maxNormY]; split_ifs with hne
    · rw [Finset.sup'_lt_iff]; intro u hu
      rcases Finset.mem_union.mp hu with huP | huV
      · exact Sel.P_lt_rcol y u huP
      · rcases Finset.mem_image.mp huV with ⟨p, hp, rfl⟩
        have hpy : (Sel.partner p.1 p.2).1 = y := (s2b_inPunc_finite Sel y).mem_toFinset.mp hp
        have hlt := Sel.partner_lt_rcol p.1 p.2; rwa [hpy] at hlt
    · linarith only [(G.hr_col y).1]
  have hnorm_le_max (y : Idx) {u : ClosedD2} (hu : u ∈ ptsY y) : ‖(u : Euc 2)‖ ≤ maxNormY y := by
    dsimp only [maxNormY]; rw [dite_eq_left ⟨u, hu⟩]; exact Finset.le_sup' (fun w : ClosedD2 => ‖(w : Euc 2)‖) hu
  let r_lo (y : Idx) : ℝ := (max (1 / 2) (maxNormY y) + 1) / 2
  let r_1 (y : Idx) : ℝ := (r_lo y + 1) / 2
  have hmax_lt1 (y : Idx) : max (1 / 2) (maxNormY y) < 1 := max_lt (by norm_num) ((hmaxNorm_lt y).trans (G.hr_col y).2)
  have hrlo_ge (y : Idx) : 1 / 2 ≤ r_lo y := by dsimp only [r_lo]; linarith only [le_max_left (1 / 2 : ℝ) (maxNormY y), hmax_lt1 y]
  have hrlo_gt_max (y : Idx) : maxNormY y < r_lo y := by dsimp only [r_lo]; linarith only [le_max_right (1 / 2 : ℝ) (maxNormY y), hmax_lt1 y]
  have hrlo_lt1 (y : Idx) : r_lo y < 1 := by dsimp only [r_lo]; linarith only [hmax_lt1 y]
  have hrlo_lt_r1 (y : Idx) : r_lo y < r_1 y := by dsimp only [r_1]; linarith only [hrlo_lt1 y]
  have hr1_lt1 (y : Idx) : r_1 y < 1 := by dsimp only [r_1]; linarith only [hrlo_lt1 y]
  have hP_lt_rlo (y : Idx) : ∀ u ∈ Sel.P y, ‖(u : Euc 2)‖ < r_lo y := fun u hu =>
    (hnorm_le_max y (Finset.mem_union_left _ hu)).trans_lt (hrlo_gt_max y)
  have hPart_lt_rlo (p : S2BPuncIdx Sel) : ‖((Sel.partner p.1 p.2).2 : Euc 2)‖ < r_lo (Sel.partner p.1 p.2).1 := by
    set y := (Sel.partner p.1 p.2).1
    exact (hnorm_le_max y (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨p, (s2b_inPunc_finite Sel y).mem_toFinset.mpr rfl, rfl⟩))).trans_lt (hrlo_gt_max y)
  let τ_min (y : Idx) : ℝ := r2bTauMin Sel y
  have hτmin (y : Idx) : 0 < τ_min y ∧ τ_min y ≤ 1 / 64 := r2bTauMin_bounds Sel y
  let τ_fin (y : Idx) (i : Fin (mY y)) : ℝ := ((i.1 : ℝ) + 1) / (64 * ((mY y : ℝ) + 1))
  have hτfin_inj (y : Idx) : Function.Injective (τ_fin y) := fun i j hEq => by
    have h1 : (i.1 : ℝ) + 1 = (j.1 : ℝ) + 1 := (div_left_inj' (by positivity : (64 * ((mY y : ℝ) + 1)) ≠ 0)).mp hEq
    exact Fin.ext (Nat.cast_injective (add_right_cancel h1))
  have hτfin_mem (y : Idx) (i : Fin (mY y)) : τ_fin y i ∈ Set.Ioc (0 : ℝ) (1 / 64) := by
    have hi_le : (i.1 : ℝ) + 1 ≤ (mY y : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right i.2.le 1
    refine ⟨by dsimp only [τ_fin]; positivity, ?_⟩
    dsimp only [τ_fin]; rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 64)]; linarith only [hi_le]
  have hτfin_ge (y : Idx) (i : Fin (mY y)) : τ_min y ≤ τ_fin y i :=
    div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) i.1]) (by positivity)
  have hτfin_sep (y : Idx) {i j : Fin (mY y)} (hne : i ≠ j) :
      τ_min y ≤ |τ_fin y i - τ_fin y j| := by
    have hden : (0 : ℝ) < 64 * ((mY y : ℝ) + 1) := by positivity
    have hsub : τ_fin y i - τ_fin y j = ((i.1 : ℝ) - (j.1 : ℝ)) / (64 * ((mY y : ℝ) + 1)) := by
      dsimp only [τ_fin]; ring
    rw [hsub, abs_div, abs_of_pos hden]
    change 1 / (64 * ((mY y : ℝ) + 1)) ≤ |(i.1 : ℝ) - (j.1 : ℝ)| / (64 * ((mY y : ℝ) + 1))
    refine div_le_div_of_nonneg_right ?_ hden.le
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h1 : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have h1 : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  have hStrip_ex (y : Idx) := s2b_exists_multi_ray_strips_2d (hrlo_ge y) (hrlo_lt_r1 y) (hr1_lt1 y)
    (v := fun i : Fin (mY y) => ((Sel.partner (eY y i).1.1 (eY y i).1.2).2 : Euc 2))
    (fun i j hEq => (eY y).injective (Subtype.ext (s2b_partner_snd_inj Sel
      (Prod.ext ((eY y i).2.trans (eY y j).2.symm) (Subtype.ext hEq)))))
    (fun i => by rw [mem_ball_zero_iff]; have hlt := hPart_lt_rlo (eY y i).1; rwa [(eY y i).2] at hlt)
    ((Sel.P y).finite_toSet.image Subtype.val)
    (fun z ⟨u, hu, hzu⟩ => by rw [← hzu, mem_ball_zero_iff]; exact hP_lt_rlo y u hu)
    (fun i ⟨u, hu, huEq⟩ => by
      have hnot := Sel.partner_not_P (eY y i).1.1 (eY y i).1.2; rw [(eY y i).2] at hnot
      exact hnot (Subtype.ext huEq ▸ hu))
    (τ_fin y) (hτfin_inj y) (hτfin_mem y)
  choose H_y ε_strip hH_cd hHinv_cd hH_out hH_lt hH_ray_fin hεstrip0 hεstrip_le hRay_pw_fin hRay_off_fin using hStrip_ex
  let idxY (p : S2BPuncIdx Sel) : Fin (mY (Sel.partner p.1 p.2).1) := (eY (Sel.partner p.1 p.2).1).symm ⟨p, rfl⟩
  have hidxY_eq (p : S2BPuncIdx Sel) : (eY (Sel.partner p.1 p.2).1 (idxY p)).1 = p :=
    congrArg Subtype.val ((eY (Sel.partner p.1 p.2).1).apply_symm_apply ⟨p, rfl⟩)
  let τ_p (p : S2BPuncIdx Sel) : ℝ := τ_fin (Sel.partner p.1 p.2).1 (idxY p)
  have hτp_mem (p : S2BPuncIdx Sel) : τ_p p ∈ Set.Ioc (0 : ℝ) (1 / 64) := hτfin_mem _ _
  have hτp_ge (p : S2BPuncIdx Sel) : τ_min (Sel.partner p.1 p.2).1 ≤ τ_p p := hτfin_ge _ _
  have hH_ray (p : S2BPuncIdx Sel) :
      H_y (Sel.partner p.1 p.2).1 ((r_lo (Sel.partner p.1 p.2).1 / 2) • rotAngle2D (τ_p p) torusAntiE0) =
        (Sel.partner p.1 p.2).2.1 := by
    dsimp only [τ_p]; have h1 := hH_ray_fin (Sel.partner p.1 p.2).1 (idxY p); dsimp only at h1; rw [h1, hidxY_eq p]
  have hτ_eq_any {p : S2BPuncIdx Sel} {y : Idx} (hy : (Sel.partner p.1 p.2).1 = y) :
      τ_p p = τ_fin y ((eY y).symm ⟨p, hy⟩) := by subst hy; rfl
  have hτ_sep : ∀ p₁ p₂ : S2BPuncIdx Sel, (Sel.partner p₁.1 p₁.2).1 = (Sel.partner p₂.1 p₂.2).1 → p₁ ≠ p₂ →
      τ_min (Sel.partner p₁.1 p₁.2).1 ≤ |τ_p p₁ - τ_p p₂| := by
    intro p₁ p₂ hy hne; set y := (Sel.partner p₁.1 p₁.2).1
    have hi_ne : (eY y).symm ⟨p₁, rfl⟩ ≠ (eY y).symm ⟨p₂, hy.symm⟩ := fun h =>
      hne (by have h' := congrArg (fun k => (eY y k).1) h; simpa using h')
    rw [hτ_eq_any rfl, hτ_eq_any hy.symm]
    exact hτfin_sep y hi_ne
  have hRay_pw : ∀ p₁ p₂ : S2BPuncIdx Sel, (Sel.partner p₁.1 p₁.2).1 = (Sel.partner p₂.1 p₂.2).1 → p₁ ≠ p₂ →
      let y := (Sel.partner p₁.1 p₁.2).1
      ∀ s₁ s₂ : Euc 2, -ε_strip y ≤ s₁ 0 → |s₁ 1| ≤ ε_strip y → -ε_strip y ≤ s₂ 0 → |s₂ 1| ≤ ε_strip y →
        s2bRayAffFun (r_lo y / 2) (rotAngle2D (τ_p p₁) torusAntiE0) s₁ ≠
        s2bRayAffFun (r_lo y / 2) (rotAngle2D (τ_p p₂) torusAntiE0) s₂ := by
    intro p₁ p₂ hy hne; set y := (Sel.partner p₁.1 p₁.2).1
    have hi_ne : (eY y).symm ⟨p₁, rfl⟩ ≠ (eY y).symm ⟨p₂, hy.symm⟩ := fun h =>
      hne (by have h' := congrArg (fun k => (eY y k).1) h; simpa using h')
    rw [hτ_eq_any rfl, hτ_eq_any hy.symm]; exact hRay_pw_fin y _ _ hi_ne
  have hRay_off_P : ∀ p (s : Euc 2), let y := (Sel.partner p.1 p.2).1;
      -(ε_strip y) ≤ s 0 → |s 1| ≤ ε_strip y →
      H_y y (s2bRayAffFun (r_lo y / 2) (rotAngle2D (τ_p p) torusAntiE0) s) ∉ (Subtype.val '' (Sel.P y : Set ClosedD2)) :=
    fun p s hs0 hs1 => hRay_off_fin (Sel.partner p.1 p.2).1 (idxY p) s hs0 hs1
  have hθp_n (p : S2BPuncIdx Sel) : ‖rotAngle2D (τ_p p) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hUnif_ex (p : S2BPuncIdx Sel) := s2b_exists_cap_uniform_strip_params (G.C (Sel.partner p.1 p.2).1)
    (by linarith only [hrlo_ge (Sel.partner p.1 p.2).1] : 0 < r_lo (Sel.partner p.1 p.2).1 / 2)
    (by linarith only [hrlo_ge (Sel.partner p.1 p.2).1, hrlo_lt_r1 (Sel.partner p.1 p.2).1] : r_lo (Sel.partner p.1 p.2).1 / 2 < r_1 (Sel.partner p.1 p.2).1)
    (hr1_lt1 (Sel.partner p.1 p.2).1) (hεstrip0 (Sel.partner p.1 p.2).1) (hεstrip_le (Sel.partner p.1 p.2).1)
    (hθp_n p) (H_y (Sel.partner p.1 p.2).1) (hH_cd (Sel.partner p.1 p.2).1) (hHinv_cd (Sel.partner p.1 p.2).1)
    (hH_out (Sel.partner p.1 p.2).1) (hH_lt (Sel.partner p.1 p.2).1)
    (fun x₁ x₂ hx₁ hx₂ hEq => by
      set y := (Sel.partner p.1 p.2).1
      have hnotP : ∀ x : ClosedD2, (x.1 ∈ H_y y '' (s2bRayAffFun (r_lo y / 2) (rotAngle2D (τ_p p) torusAntiE0) ''
          {s : Euc 2 | s 0 ∈ Set.Icc (-(ε_strip y)) (1 - r_lo y / 2) ∧ |s 1| ≤ ε_strip y}) ∨ r_1 y ≤ ‖x.1‖) → x ∉ Sel.P y := by
        intro x hx hmem; rcases hx with ⟨_, ⟨s, hs, rfl⟩, hxEq⟩ | hr1x
        · exact hRay_off_P p s hs.1.1 hs.2 ⟨x, hmem, hxEq.symm⟩
        · linarith only [hP_lt_rlo y x hmem, hrlo_lt_r1 y, hr1x]
      by_contra hne; exact Sel.self_inj_off_P y x₁ x₂ (hnotP x₁ hx₁) (hnotP x₂ hx₂) hne hEq)
  choose R_Ψ ε_Ψ hRΨ0 hRΨ1 hεΨ0 hεΨ_le _hΨ_cd hUnif_hit using hUnif_ex
  have hStart_ex (p : S2BPuncIdx Sel) :=
    let y := (Sel.partner p.1 p.2).1
    let hU0 := hUnif_hit p (by linarith only [hr1_lt1 y] : r_1 y < (r_1 y + 1) / 2) (by linarith only [hr1_lt1 y] : (r_1 y + 1) / 2 < 1)
    s2b_exists_start_transition_4d (G.C p.1) (G.C y) (Sel.partner_hit p.1 p.2)
      ((manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
        (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact Sel.partner_hit p.1 p.2)).mp (Sel.partner_transv p.1 p.2))
      ((s2bRayAff (r_lo y / 2) (hθp_n p)).trans (H_y y))
      ((hH_cd y).comp (contDiff_s2bRayAffFun _ _)) ((contDiff_s2bRayAffInv _ _).comp (hHinv_cd y))
      (by
        change H_y y (s2bRayAffFun (r_lo y / 2) (rotAngle2D (τ_p p) torusAntiE0) 0) = _
        have h0 : (0 : Euc 2) = WithLp.toLp 2 ![(0 : ℝ), 0] := by ext i; fin_cases i <;> simp
        rw [h0, s2bRayAffFun_axis, add_zero]; exact hH_ray p)
      hU0.1
      (by
        refine ⟨by rw [map_zero, norm_zero]; exact hRΨ0 p, ⟨by rw [map_zero]; change -(ε_Ψ p) < 0; linarith only [hεΨ0 p],
          by rw [map_zero]; change (0 : ℝ) < ((r_1 y + 1) / 2 - r_lo y / 2) + ε_Ψ p; linarith only [hrlo_ge y, hrlo_lt_r1 y, hr1_lt1 y, hεΨ0 p]⟩,
          by rw [map_zero]; simp [hεΨ0 p]⟩) hU0.2.1 hU0.2.2
  choose r_Hs H_start hrHs0 hHs_cd_raw hHs0 hHs_bij hAs_bij hHs_axis_raw hHs_lift_raw using hStart_ex
  have hHit_ex (p : S2BPuncIdx Sel) :=
    let y := (Sel.partner p.1 p.2).1
    s2b_exists_collar_hit (tr y)
      (by rw [abs_of_pos (hτp_mem p).1]; linarith only [(hτp_mem p).2] : |τ_p p| < 1 / 32)
      (lt_min (lt_min (hRΨ0 p) (hεΨ0 p)) (by linarith only [hr1_lt1 y] : 0 < (1 - r_1 y) / 2))
      (by linarith only [(hτmin y).1] : 0 < τ_min y / 4)
      (by linarith only [hrlo_ge y, hrlo_lt_r1 y, hr1_lt1 y] : 1 / 2 ≤ (r_1 y + 1) / 2)
      (by linarith only [hr1_lt1 y] : (r_1 y + 1) / 2 < 1)
  choose r_H_hit r_col_hit hrHh0 hrHh_le hrlo_rcol hrcol_lt1 hRay_W_col hHitBuilder using hHit_ex
  let r_H (p : S2BPuncIdx Sel) : ℝ := min (min (r_Hs p) (r_H_hit p)) ((1 - ‖(p.2.1 : Euc 2)‖) / 2)
  have hrH0 (p : S2BPuncIdx Sel) : 0 < r_H p :=
    lt_min (lt_min (hrHs0 p) (hrHh0 p)) (by have h1 : ‖(p.2.1 : Euc 2)‖ < 1 := (Sel.P_lt_rcol p.1 p.2.1 p.2.2).trans (G.hr_col p.1).2; linarith only [h1])
  have hrH_le (p : S2BPuncIdx Sel) : r_H p ≤ 1 / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (hrHh_le p)
  have hrH_in (p : S2BPuncIdx Sel) : ‖(p.2.1 : Euc 2)‖ + r_H p / 2 < 1 := by
    have h1 : ‖(p.2.1 : Euc 2)‖ < 1 := (Sel.P_lt_rcol p.1 p.2.1 p.2.2).trans (G.hr_col p.1).2
    have h2 : r_H p ≤ (1 - ‖(p.2.1 : Euc 2)‖) / 2 := min_le_right _ _; linarith only [h1, h2]
  have hFar_ex (p : S2BPuncIdx Sel) := s2b_cap_core_disj_shell_far (V.hVinj_inj (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1))
    (tr (Sel.partner p.1 p.2).1) (hrH0 p)
  choose r_far_p δ_far_p _hrf_ge hrf_lt1 hδfar0 hFar_spec using hFar_ex
  have hOpp_ex_y (y : Idx) : ∃ r_opp : ℝ, 1 / 2 ≤ r_opp ∧ r_opp < 1 ∧
      ∀ (u : ClosedD2), r_opp ≤ ‖(u : Euc 2)‖ → ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ}, S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
        ∀ (sgn : Bool), τ_min y / 2 ≤ τ → ε_t1 ≤ (τ_min y / 2) / 4 →
          (s2bShellPinched y.2.1.isRight τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D ⊆ V.V_inj (s2bParBranchTorusIdx y)) →
          (G.C (s2bOppBranch y)).disc.core u ∉ (S1.t (s2bParBranchTorusIdx y).1).torusMap (s2bParBranchTorusIdx y).2.1 ''
            (s2bShellPinched y.2.1.isRight τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D) := by
    rcases y with ⟨k, ⟨j | j, h⟩⟩
    · exact s2b_opp_cap_core_disj_shell (V.hVinj_inj _) (tr ⟨k, ⟨.inr j, h⟩⟩)
        (by linarith only [(hτmin ⟨k, ⟨.inl j, h⟩⟩).1]) (by linarith only [(hτmin ⟨k, ⟨.inl j, h⟩⟩).2])
    · exact s2b_opp_cap_core_disj_shell (V.hVinj_inj _) (tr ⟨k, ⟨.inl j, h⟩⟩)
        (by linarith only [(hτmin ⟨k, ⟨.inr j, h⟩⟩).1]) (by linarith only [(hτmin ⟨k, ⟨.inr j, h⟩⟩).2])
  choose r_opp_p _hro_ge hro_lt1 hOpp_spec using fun p : S2BPuncIdx Sel => hOpp_ex_y (Sel.partner p.1 p.2).1
  choose r_W _hrW_ge hrW_lt1 hrW_mem using fun y : Idx => r2b_09d2_exists_rW_collar (tr y)
  let r_far_cap (y : Idx) : ℝ := if hne : (inPuncFin y).Nonempty then max (r_W y) ((inPuncFin y).sup' hne r_far_p) else r_W y
  have hrfar_lt (y : Idx) : r_far_cap y < 1 := by
    dsimp only [r_far_cap]; split_ifs with hne
    · exact max_lt (hrW_lt1 y) ((Finset.sup'_lt_iff hne).mpr fun p _ => hrf_lt1 p)
    · exact hrW_lt1 y
  have hrfar_W (y : Idx) (u : ClosedD2) (hu : r_far_cap y ≤ ‖(u : Euc 2)‖) : euc2ProdToEuc4 (u.1, 0) ∈ (tr y).W_col :=
    hrW_mem y u (le_trans (by dsimp only [r_far_cap]; split_ifs; exact le_max_left _ _; exact le_rfl) hu)
  have hrfar_le (p : S2BPuncIdx Sel) : r_far_p p ≤ r_far_cap (Sel.partner p.1 p.2).1 := by
    set y := (Sel.partner p.1 p.2).1; have hp : p ∈ inPuncFin y := (s2b_inPunc_finite Sel y).mem_toFinset.mpr rfl
    dsimp only [r_far_cap]; rw [dite_eq_left ⟨p, hp⟩]; exact le_trans (Finset.le_sup' r_far_p hp) (le_max_right _ _)
  let r_opp_cap (y : Idx) : ℝ :=
    if hne : (inPuncFin (s2bOppBranch y)).Nonempty then max (1 / 2) ((inPuncFin (s2bOppBranch y)).sup' hne r_opp_p) else 1 / 2
  have hropp_lt (y : Idx) : r_opp_cap y < 1 := by
    dsimp only [r_opp_cap]; split_ifs with hne
    · exact max_lt (by norm_num) ((Finset.sup'_lt_iff hne).mpr fun p _ => hro_lt1 p)
    · norm_num
  have hropp_le (p : S2BPuncIdx Sel) : r_opp_p p ≤ r_opp_cap (s2bOppBranch (Sel.partner p.1 p.2).1) := by
    set y := (Sel.partner p.1 p.2).1
    have hp : p ∈ inPuncFin (s2bOppBranch (s2bOppBranch y)) := by
      have hopp2 : s2bOppBranch (s2bOppBranch y) = y := by rcases y with ⟨k, ⟨j | j, h⟩⟩ <;> rfl
      rw [hopp2]; exact (s2b_inPunc_finite Sel y).mem_toFinset.mpr rfl
    dsimp only [r_opp_cap]; rw [dite_eq_left ⟨p, hp⟩]; exact le_trans (Finset.le_sup' r_opp_p hp) (le_max_right _ _)
  have hTh_ex (t : TorIdx) (isB : Bool) := s2b_stage1Shell_threshold P.continuous_r (R_target := stage4TwoRoundEta_v4 η_fill)
    (V.hVinj_open t) (((S1.t t.1).htor_cd t.2.1).mono (V.hVinj_dom t))
    (fun z hz => (S1.t t.1).htor_bij t.2.1 z (V.hVinj_dom t hz)) (V.hMod_Vinj t) ((V.hVinj_inj t).mono (V.hMod_Vinj t)) isB
    (s2b_isClosed_shellObs Qv hLift hFull S1 sep G hρB_cl r_far_cap r_opp_cap t isB)
    (s2b_torusAway_disj_shellObs Qv hLift hCorner_pw hCr_sub S1 hClear sep G hρB_disj hrfar_lt hropp_lt t isB)
    ((V.hUtor_small t).mono ((Set.image_mono (fun _ hz => hz.1)).trans (V.hUtor_sub t)))
  choose ε_th V_th hεth0 _hεth64 _hVth_open _hMod_Vth hVth_sub _hVth_inj hTh_spec using hTh_ex
  have hColOpp_ex (t : TorIdx) (isB : Bool) : let y_opp := s2bBranchOfTor sep.hG_eq t (!isB)
      ∃ δ_col : ℝ, 0 < δ_col ∧ δ_col < 1 / 2 ∧
        ∀ {θ w_in : Euc 2} {δ_v : ℝ}, ‖θ‖ = 1 → ‖w_in‖ ≤ 1 → 0 < δ_v → δ_v < δ_col →
          let q := s2bCollarOutPt (!isB) θ w_in δ_v
          q ∈ (tr y_opp).V_col ∧ max (G.r_col y_opp) (3 / 4) < ‖euc4FstCLM ((tr y_opp).H_inv q)‖ ∧
          ‖euc4FstCLM ((tr y_opp).H_inv q)‖ < 1 ∧ ‖euc4FstCLM ((tr y_opp).H_inv q) - θ‖ < 1 / 16 ∧
          ‖euc4SndCLM ((tr y_opp).H_inv q) - w_in‖ < 1 / 16 := by
    intro y_opp
    obtain ⟨δ, hδ0, hδ1, hspec⟩ := s2b_collar_pullback_into_open (tr y_opp)
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 4) (le_max_right (G.r_col y_opp) (3 / 4)))
      (max_lt (G.hr_col y_opp).2 (by norm_num : (3 / 4 : ℝ) < 1)) (by norm_num : (0 : ℝ) < 1 / 16)
    have hyr : y_opp.2.1.isRight = !isB := s2bBranchOfTor_isRight sep.hG_eq t (!isB)
    exact ⟨δ, hδ0, hδ1, fun hθ hw hdv0 hdv1 => by simpa only [hyr] using hspec hθ hw hdv0 hdv1⟩
  choose δ_col_opp hδcol_opp_spec using hColOpp_ex
  let inTorFin (t : TorIdx) : Finset (S2BPuncIdx Sel) := (s2b_inTor_finite Sel t).toFinset
  let nT (t : TorIdx) : ℕ := (inTorFin t).card
  let eT (t : TorIdx) : Fin (nT t) ≃ {p : S2BPuncIdx Sel // s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t} :=
    ((inTorFin t).equivFin.symm).trans (Equiv.subtypeEquivRight fun _ => Set.Finite.mem_toFinset (s2b_inTor_finite Sel t))
  let ε_base (t : TorIdx) : ℝ :=
    min (min (ε_th t false) (ε_th t true))
      (min (min ((δ_col_opp t false) / 2) ((δ_col_opp t true) / 2))
        (if hne : (inTorFin t).Nonempty then (inTorFin t).inf' hne δ_far_p else 1))
  have hεbase0 (t : TorIdx) : 0 < ε_base t := by
    refine lt_min (lt_min (hεth0 t false) (hεth0 t true))
      (lt_min (lt_min (half_pos (hδcol_opp_spec t false).1) (half_pos (hδcol_opp_spec t true).1)) ?_)
    split_ifs with hne; exact (Finset.lt_inf'_iff hne).mpr fun p _ => hδfar0 p; norm_num
  let ShellTuple := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
  let PSpec (p : S2BPuncIdx Sel) (ε_max : ℝ) (a : ShellTuple) : Prop :=
    let y := (Sel.partner p.1 p.2).1
    let r_hit := a.1; let τ_s := a.2.1; let φ_s := a.2.2.1; let s_s := a.2.2.2.1
    let ε_s := a.2.2.2.2.1; let δ_t := a.2.2.2.2.2
    r_col_hit p < r_hit ∧ r_hit < 1 ∧ 0 < ε_s ∧ ε_s < ε_max ∧ ε_s ≤ 1 / 64 ∧
    |τ_s - τ_p p| < τ_min y / 4 ∧ |τ_s| ≤ 1 / 32 ∧
    |φ_s| < min (τ_min y / 4) ε_max ∧ |φ_s| ≤ 1 / 64 ∧
    |s_s| < min (τ_min y / 4) ε_max ∧ |s_s| ≤ 1 / 64 ∧ 0 < δ_t ∧ δ_t ≤ ε_s / 16 ∧
    ∀ {ε_t0 ε_t1 : ℝ}, 0 < ε_t0 → ε_t0 ≤ ε_t1 → ε_t1 < δ_t → ∀ sgn : Bool,
      let S := s2bShellPinched y.2.1.isRight τ_s φ_s s_s ε_s ε_t0 ε_t1 sgn
      S2BShellParams τ_s φ_s s_s ε_s ε_t0 ε_t1 ∧
      S (torusChordMap 0) = (tr y).H (euc2ProdToEuc4 (r_hit • rotAngle2D (τ_p p) torusAntiE0, 0)) ∧
      (∀ w ∈ Metric.ball (0 : Euc4) (r_H_hit p), S (torusChordMap w) ∈ (tr y).V_col ∧
        ‖(tr y).H_inv (S (torusChordMap w)) - euc2ProdToEuc4 (r_hit • rotAngle2D (τ_p p) torusAntiE0, 0)‖ <
          min (min (R_Ψ p) (ε_Ψ p)) ((1 - r_1 y) / 2)) ∧
      Function.Bijective (euc4SndCLM.comp ((fderiv ℝ ((tr y).H_inv ∘ S ∘ torusChordMap) 0).comp
        (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))) ∧
      (∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H_hit p → euc4SndCLM ((tr y).H_inv (S (torusChordMap (euc2ProdToEuc4 (u, 0))))) ≠ 0) ∧
      (∀ r ∈ Set.Icc (r_col_hit p) r_hit, (tr y).H (euc2ProdToEuc4 (r • rotAngle2D (τ_p p) torusAntiE0, 0)) ∉
        S '' (swarmFullThickTorus4D ∩
          {z : Euc4 | (r_H_hit p / 2) ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}))
  have hTorChoice (t : TorIdx) := s2b_fin_seq_halving (nT t) (α := fun _ => ShellTuple)
    (val := fun _ a => a.2.2.2.2.1) (P := fun i ε_max a => PSpec (eT t i).1 ε_max a)
    (min (a t) (ε_base t)) (lt_min (ha t) (hεbase0 t)) (fun i ε_max hεm => by
      obtain ⟨rh, τs, φs, ss, εs, δt, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
        hHitBuilder (eT t i).1 ε_max hεm
      exact ⟨(rh, τs, φs, ss, εs, δt), ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩, h3, h4⟩)
  choose fTor bTor hbTor hfTor hSepTor using hTorChoice
  let idxT (p : S2BPuncIdx Sel) : Fin (nT (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)) :=
    (eT (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)).symm ⟨p, rfl⟩
  have hidxT_eq (p : S2BPuncIdx Sel) : (eT (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (idxT p)).1 = p :=
    congrArg Subtype.val ((eT _).apply_symm_apply ⟨p, rfl⟩)
  let tup (p : S2BPuncIdx Sel) : ShellTuple := fTor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (idxT p)
  let bnd (p : S2BPuncIdx Sel) : ℝ := bTor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (idxT p)
  let r_hit (p : S2BPuncIdx Sel) : ℝ := (tup p).1
  let τ_star (p : S2BPuncIdx Sel) : ℝ := (tup p).2.1
  let φ_star (p : S2BPuncIdx Sel) : ℝ := (tup p).2.2.1
  let s_star (p : S2BPuncIdx Sel) : ℝ := (tup p).2.2.2.1
  let ε_s (p : S2BPuncIdx Sel) : ℝ := (tup p).2.2.2.2.1
  let δ_t (p : S2BPuncIdx Sel) : ℝ := (tup p).2.2.2.2.2
  let ε_t0 (p : S2BPuncIdx Sel) : ℝ := min (δ_t p / 2) (min (ε_s p / 8) (τ_min (Sel.partner p.1 p.2).1 / 16))
  let ε_t1 (p : S2BPuncIdx Sel) : ℝ := ε_t0 p
  have hPspec (p : S2BPuncIdx Sel) : PSpec p (bnd p) (tup p) := by
    have h := (hfTor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (idxT p)).1; rwa [hidxT_eq p] at h
  have hεb_le (p : S2BPuncIdx Sel) : bnd p ≤ ε_base (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) :=
    ((hbTor _ _).2).trans (min_le_right _ _)
  have hεceiling (p : S2BPuncIdx Sel) : ε_s p < a (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) :=
    (hPspec p).2.2.2.1.trans_le (((hbTor _ _).2).trans (min_le_left _ _))
  have hεt0_pos (p : S2BPuncIdx Sel) : 0 < ε_t0 p :=
    lt_min (half_pos (hPspec p).2.2.2.2.2.2.2.2.2.2.2.1)
      (lt_min (by linarith only [(hPspec p).2.2.1]) (by linarith only [(hτmin (Sel.partner p.1 p.2).1).1]))
  have hεt0_lt_δt (p : S2BPuncIdx Sel) : ε_t0 p < δ_t p :=
    (min_le_left _ _).trans_lt (half_lt_self (hPspec p).2.2.2.2.2.2.2.2.2.2.2.1)
  have hPbuild (p : S2BPuncIdx Sel) (sgn : Bool) :=
    (hPspec p).2.2.2.2.2.2.2.2.2.2.2.2.2 (hεt0_pos p) le_rfl (hεt0_lt_δt p) sgn
  have hεs_lt_th (p : S2BPuncIdx Sel) :
      ε_s p < ε_th (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (Sel.partner p.1 p.2).1.2.1.isRight := by
    have hlt : ε_s p < ε_base (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) := (hPspec p).2.2.2.1.trans_le (hεb_le p)
    cases (Sel.partner p.1 p.2).1.2.1.isRight
    · exact hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    · exact hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hTh_p (p : S2BPuncIdx Sel) (sgn : Bool) :=
    hTh_spec (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (Sel.partner p.1 p.2).1.2.1.isRight
      (hPbuild p sgn).1 sgn (hεs_lt_th p)
  have hbnd_le_far (p : S2BPuncIdx Sel) : bnd p ≤ δ_far_p p := by
    set t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    have hp_in : p ∈ inTorFin t := (s2b_inTor_finite Sel t).mem_toFinset.mpr rfl
    refine (hεb_le p).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ?_))
    rw [dite_eq_left ⟨p, hp_in⟩]; exact Finset.inf'_le δ_far_p hp_in
  have hS_sub_Vinj (p : S2BPuncIdx Sel) (sgn : Bool) :
      s2bShellPinched (Sel.partner p.1 p.2).1.2.1.isRight (τ_star p) (φ_star p) (s_star p)
        (ε_s p) (ε_t0 p) (ε_t1 p) sgn '' swarmFullThickTorus4D ⊆ V.V_inj (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) :=
    (hTh_p p sgn).2.2.1.trans (hVth_sub _ _)
  let ε_min_tor (t : TorIdx) : ℝ := if hne : (inTorFin t).Nonempty then (inTorFin t).inf' hne (fun p => ε_s p - ε_t0 p) else 1 / 64
  have hεmin_pos (t : TorIdx) : 0 < ε_min_tor t := by
    dsimp only [ε_min_tor]; split_ifs with hne
    · rw [Finset.lt_inf'_iff hne]; intro p _
      have h1 : ε_t0 p ≤ ε_s p / 8 := (min_le_right _ _).trans (min_le_left _ _); linarith only [(hPspec p).2.2.1, h1]
    · norm_num
  have hεmin_le (p : S2BPuncIdx Sel) : ε_min_tor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) ≤ ε_s p - ε_t0 p := by
    set t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    have hp : p ∈ inTorFin t := (s2b_inTor_finite Sel t).mem_toFinset.mpr rfl
    dsimp only [ε_min_tor]; rw [dite_eq_left ⟨p, hp⟩]; exact Finset.inf'_le (fun q => ε_s q - ε_t0 q) hp
  have hRadial : ∀ p₁ p₂ : S2BPuncIdx Sel, p₁ ≠ p₂ →
      s2bParBranchTorusIdx (Sel.partner p₁.1 p₁.2).1 = s2bParBranchTorusIdx (Sel.partner p₂.1 p₂.2).1 →
      ε_t0 p₁ + ε_t0 p₂ < |ε_s p₁ - ε_s p₂| := by
    intro p₁ p₂ hne ht
    set t₁ := s2bParBranchTorusIdx (Sel.partner p₁.1 p₁.2).1
    let i₁ : Fin (nT t₁) := (eT t₁).symm ⟨p₁, rfl⟩; let i₂ : Fin (nT t₁) := (eT t₁).symm ⟨p₂, ht.symm⟩
    have hi_ne : i₁ ≠ i₂ := fun h => hne (by have h' := congrArg (fun k => (eT t₁ k).1) h; simpa [i₁, i₂] using h')
    have h1_le : ε_t0 p₁ ≤ ε_s p₁ / 8 := (min_le_right _ _).trans (min_le_left _ _)
    have h2_le : ε_t0 p₂ ≤ ε_s p₂ / 8 := (min_le_right _ _).trans (min_le_left _ _)
    have hεs_of : ∀ {p : S2BPuncIdx Sel} {t : TorIdx} (h : s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t),
        ε_s p = (fTor t ((eT t).symm ⟨p, h⟩)).2.2.2.2.1 := by rintro p t rfl; rfl
    rcases lt_or_gt_of_ne hi_ne with hlt | hgt
    · have hs := hSepTor t₁ i₁ i₂ hlt; rw [← hεs_of rfl, ← hεs_of ht.symm] at hs
      have hdiff : ε_s p₁ / 2 < ε_s p₁ - ε_s p₂ := by linarith only [hs]
      have habs : ε_s p₁ - ε_s p₂ ≤ |ε_s p₁ - ε_s p₂| := le_abs_self _
      linarith only [h1_le, h2_le, hs, hdiff, habs, (hPspec p₁).2.2.1, (hPspec p₂).2.2.1]
    · have hs := hSepTor t₁ i₂ i₁ hgt; rw [← hεs_of rfl, ← hεs_of ht.symm] at hs
      have hdiff : ε_s p₂ / 2 < ε_s p₂ - ε_s p₁ := by linarith only [hs]
      have habs : ε_s p₂ - ε_s p₁ ≤ |ε_s p₁ - ε_s p₂| := by rw [abs_sub_comm]; exact le_abs_self _
      linarith only [h1_le, h2_le, hs, hdiff, habs, (hPspec p₁).2.2.1, (hPspec p₂).2.2.1]
  have hτ_ge_half (p : S2BPuncIdx Sel) : τ_min (Sel.partner p.1 p.2).1 / 2 ≤ τ_star p := by
    have h1 := (abs_lt.mp (hPspec p).2.2.2.2.2.1).1
    linarith only [h1, hτp_ge p, (hτmin (Sel.partner p.1 p.2).1).1]
  refine ⟨{
    tr := tr, r_lo := r_lo, r_1 := r_1, hr_lo_ge := hrlo_ge, hr_lo_r1 := hrlo_lt_r1, hr_1_lt1 := hr1_lt1,
    hP_lt_rlo := hP_lt_rlo, hPart_lt_rlo := hPart_lt_rlo, H_y := H_y, ε_strip := ε_strip, τ_min := τ_min,
    hH_cd := hH_cd, hHinv_cd := hHinv_cd, hH_out := hH_out, hH_lt := hH_lt,
    hεstrip := fun y => ⟨hεstrip0 y, hεstrip_le y⟩, hτmin := hτmin,
    τ_p := τ_p, hτp_mem := hτp_mem, hτp_ge := hτp_ge, hH_ray := hH_ray, hRay_pw := hRay_pw, hRay_off_P := hRay_off_P,
    R_Ψ := R_Ψ, ε_Ψ := ε_Ψ, hRΨ := fun p => ⟨hRΨ0 p, hRΨ1 p⟩, hεΨ := fun p => ⟨hεΨ0 p, hεΨ_le p⟩,
    r_H := r_H, H_start := H_start, hrH := fun p => ⟨hrH0 p, hrH_le p⟩, hrH_in := hrH_in,
    hHs_cd := fun p => (hHs_cd_raw p).mono (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))),
    hHs0 := hHs0, hHs_bij := hHs_bij, hAs_bij := hAs_bij,
    hHs_axis := fun p u hu0 hu => hHs_axis_raw p u hu0 (hu.trans_le ((min_le_left _ _).trans (min_le_left _ _))),
    r_col_hit := r_col_hit, r_hit := r_hit, τ_star := τ_star, φ_star := φ_star, s_star := s_star,
    ε_s := ε_s, ε_t0 := ε_t0, ε_t1 := ε_t1, hp_params := fun p => (hPbuild p false).1,
    hr1_rcol := fun p => lt_trans (by linarith only [hr1_lt1 (Sel.partner p.1 p.2).1]) (hrlo_rcol p),
    hrcol_rhit := fun p => (hPspec p).1, hrhit_lt1 := fun p => (hPspec p).2.1,
    hUΨ_open := fun p => (hUnif_hit p (lt_trans (by linarith only [hr1_lt1 (Sel.partner p.1 p.2).1])
      ((hrlo_rcol p).trans (hPspec p).1)) (hPspec p).2.1).1,
    hΨ_bij := fun p => (hUnif_hit p (lt_trans (by linarith only [hr1_lt1 (Sel.partner p.1 p.2).1])
      ((hrlo_rcol p).trans (hPspec p).1)) (hPspec p).2.1).2.1,
    hΨ_inj := fun p => (hUnif_hit p (lt_trans (by linarith only [hr1_lt1 (Sel.partner p.1 p.2).1])
      ((hrlo_rcol p).trans (hPspec p).1)) (hPspec p).2.1).2.2,
    hHs_lift := fun p w hw => by
      obtain ⟨hU0, hEq⟩ := hHs_lift_raw p w (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hw)
      have hmid_lt_hit : (r_1 (Sel.partner p.1 p.2).1 + 1) / 2 < r_hit p := (hrlo_rcol p).trans (hPspec p).1
      exact ⟨⟨hU0.1, ⟨hU0.2.1.1, by linarith only [hU0.2.1.2, hmid_lt_hit]⟩, hU0.2.2⟩, hEq⟩,
    hRay_hit_W := fun p => hRay_W_col p (r_hit p) ⟨(hPspec p).1.le, (hPspec p).2.1.le⟩,
    hS_dom_V := fun p sgn => ⟨_, (hTh_p p sgn).1, (hTh_p p sgn).2.1, inter_subset_left,
      fun _ ⟨z, hz, hzeq⟩ => hzeq ▸ hVth_sub _ _ hz.2⟩,
    hS_hit := fun p sgn => (hPbuild p sgn).2.1,
    hS_ball_V := fun p sgn w hw => by
      obtain ⟨hV, hd⟩ := (hPbuild p sgn).2.2.1 w (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hw)
      exact ⟨hV, hd.trans_le (min_le_min le_rfl (by linarith only [hrlo_rcol p]))⟩,
    hAe_bij := fun p sgn => (hPbuild p sgn).2.2.2.1,
    hHe_axis := fun p sgn u hu0 hu =>
      (hPbuild p sgn).2.2.2.2.1 u hu0 (hu.trans_le ((min_le_left _ _).trans (min_le_right _ _))),
    hCore_disj_far := fun p sgn => by
      set y := (Sel.partner p.1 p.2).1; set t := s2bParBranchTorusIdx y
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hmem
      by_cases hu : r_far_p p ≤ ‖(u : Euc 2)‖
      · exact hFar_spec p u hu (hPbuild p sgn).1 sgn
          ((hPspec p).2.2.2.2.2.2.2.1.trans_le ((min_le_right _ _).trans (hbnd_le_far p)))
          ((hPspec p).2.2.2.2.2.2.2.2.2.1.trans_le ((min_le_right _ _).trans (hbnd_le_far p)))
          ((hPspec p).2.2.2.1.trans_le (hbnd_le_far p)) (hS_sub_Vinj p sgn) hmem
      · push Not at hu; rcases hmem with ⟨_, ⟨z, ⟨hz_full, _⟩, rfl⟩, hEq⟩
        refine Set.disjoint_left.mp (hTh_p p sgn).2.2.2.2.2.2.2.1 ⟨z, hz_full, hEq⟩
          (Or.inr (mem_iUnion.mpr ⟨y, ?_⟩))
        rw [ite_eq_left (s2b_eq_branchOfTor_of_torusIdx (hG_eq := sep.hG_eq) (t := t) rfl)]
        exact ⟨u, hu.le.trans (hrfar_le p), rfl⟩,
    r_far_cap := r_far_cap, r_opp_cap := r_opp_cap, hr_far_lt := hrfar_lt, hr_far_W := hrfar_W,
    hr_opp_lt := hropp_lt,
    hShell_disj_ownMod := fun p sgn => (hTh_p p sgn).2.2.2.2.2.2.1,
    hShell_disj_obs := fun p sgn => (hTh_p p sgn).2.2.2.2.2.2.2.1,
    hShell_disj_otherCap := fun p sgn x hxy => by
      set y := (Sel.partner p.1 p.2).1; set t := s2bParBranchTorusIdx y
      have hy_self : y = s2bBranchOfTor sep.hG_eq t y.2.1.isRight := s2b_eq_branchOfTor_of_torusIdx rfl
      have hy_opp : s2bOppBranch y = s2bBranchOfTor sep.hG_eq t (!y.2.1.isRight) := by
        conv_lhs => rw [hy_self]; exact s2bOppBranch_branchOfTor sep.hG_eq t y.2.1.isRight
      rw [Set.disjoint_left]; rintro _ hSh ⟨u, rfl⟩
      by_cases hxopp : x = s2bOppBranch y
      · subst hxopp
        by_cases hu : r_opp_p p ≤ ‖(u : Euc 2)‖
        · have hεt1_le : ε_t1 p ≤ (τ_min y / 2) / 4 := by
            have h1 : ε_t1 p ≤ τ_min y / 16 := (min_le_right _ _).trans (min_le_right _ _); linarith only [h1, (hτmin y).1]
          exact hOpp_spec p u hu (hPbuild p sgn).1 sgn (hτ_ge_half p) hεt1_le (hS_sub_Vinj p sgn)
            (by simpa only [Set.image_comp] using hSh)
        · push Not at hu
          refine Set.disjoint_left.mp (hTh_p p sgn).2.2.2.2.2.2.2.1 hSh (Or.inr (mem_iUnion.mpr ⟨s2bOppBranch y, ?_⟩))
          rw [ite_eq_right (by rw [← hy_self]; exact hxy), ite_eq_left hy_opp]
          exact ⟨u, hu.le.trans (hropp_le p), rfl⟩
      · refine Set.disjoint_left.mp (hTh_p p sgn).2.2.2.2.2.2.2.1 hSh (Or.inr (mem_iUnion.mpr ⟨x, ?_⟩))
        rw [ite_eq_right (by rwa [← hy_self]), ite_eq_right (by rwa [← hy_opp])]; exact ⟨u, rfl⟩,
    hShell_pw := fun p₁ p₂ hne sgn₁ sgn₂ => by
      set t₁ := s2bParBranchTorusIdx (Sel.partner p₁.1 p₁.2).1
      set t₂ := s2bParBranchTorusIdx (Sel.partner p₂.1 p₂.2).1
      by_cases ht : t₁ = t₂
      · have hMid_disj := s2bShellMid_disj_of_eps_sep (Sel.partner p₁.1 p₁.2).1.2.1.isRight
          (Sel.partner p₂.1 p₂.2).1.2.1.isRight (hPbuild p₁ sgn₁).1 (hPbuild p₂ sgn₂).1 sgn₁ sgn₂ (hRadial p₁ p₂ hne ht)
        rw [← s2bShellPinched_image_fullThick, ← s2bShellPinched_image_fullThick] at hMid_disj
        have hInj_eq : ∀ {t a : TorIdx} (h : a = t) {z₁ z₂ : Euc4}, z₁ ∈ V.V_inj t → z₂ ∈ V.V_inj a →
            (S1.t a.1).torusMap a.2.1 z₂ = (S1.t t.1).torusMap t.2.1 z₁ → z₂ = z₁ := by
          intro t a h z₁ z₂ hz₁ hz₂ heq; subst h; exact V.hVinj_inj a hz₂ hz₁ heq
        rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
        exact Set.disjoint_left.mp hMid_disj ⟨z₁, hz₁, rfl⟩
          ⟨z₂, hz₂, hInj_eq ht.symm (hS_sub_Vinj p₁ sgn₁ ⟨z₁, hz₁, rfl⟩) (hS_sub_Vinj p₂ sgn₂ ⟨z₂, hz₂, rfl⟩) hEq⟩
      · exact (V.hUtor_pw ht).mono
          (by rw [Set.image_comp]; exact (Set.image_mono (hS_sub_Vinj p₁ sgn₁)).trans (V.hVinj_Utor t₁))
          (by rw [Set.image_comp]; exact (Set.image_mono (hS_sub_Vinj p₂ sgn₂)).trans (V.hVinj_Utor t₂)),
    hShell_small := fun p sgn => (hTh_p p sgn).2.2.2.2.2.2.2.2,
    ε_min_tor := ε_min_tor, hεmin_pos := hεmin_pos, hεmin_le := hεmin_le,
    δ_col_opp := δ_col_opp, hδcol_opp := hδcol_opp_spec,
    hShell_col_opp := fun p => by
      have hlt : ε_s p < ε_base (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) := (hPspec p).2.2.2.1.trans_le (hεb_le p)
      have h1 : ε_t0 p ≤ ε_s p / 8 := (min_le_right _ _).trans (min_le_left _ _)
      have hcol : ε_s p < δ_col_opp (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (Sel.partner p.1 p.2).1.2.1.isRight / 2 := by
        cases (Sel.partner p.1 p.2).1.2.1.isRight
        · exact hlt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
        · exact hlt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
      linarith only [h1, hcol, (hPspec p).2.2.1] },
    hεceiling,
    { toTight :=
        { hτ_pos := fun p => lt_of_lt_of_le (half_pos (hτmin (Sel.partner p.1 p.2).1).1) (hτ_ge_half p)
          hτ_tight := fun p => (hPspec p).2.2.2.2.2.2.1
          hφ_tight := fun p => (hPspec p).2.2.2.2.2.2.2.2.1
          hs_tight := fun p => (hPspec p).2.2.2.2.2.2.2.2.2.2.1
          htilt := fun p => by
            have hτ := (hPspec p).2.2.2.2.2.2.1; have hp := (hPbuild p false).1
            linarith [hp.hεt1_le, hp.hεs_le]
          hrad_sep := hRadial }
      hτ_min_eq := fun _ => rfl
      hτ_close := fun p => (hPspec p).2.2.2.2.2.1
      hτ_sep := hτ_sep
      hεt1_le16 := fun p => (min_le_right _ _).trans (min_le_right _ _)
      hεt0_le8 := fun p => (min_le_right _ _).trans (min_le_left _ _) }⟩

set_option maxHeartbeats 2500000 in
/-- Sharp wide Case-A global shell plan with arbitrary ceiling `b` (no limit guard needed). -/
theorem r2b_09d2_exists_wideGlobalPlan_sharp_with_margin
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
    {ρ_B : Qv.Q.S.κ → ℝ}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hExt : V0Stage1ExtClear S1)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hρB_cl : IsClosed (s2bThinCapBdyB Qv ρ_B))
    (hρB_disj : ∀ k j, S1.isParTorus k j →
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (s2bThinCapBdyB Qv ρ_B))
    (b : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ) (hb : ∀ j, 0 < b j) :
    ∃ W : CdxUltra25WideGlobalPlan Sel V ρ_B,
      R2BSharpShellBounds W.old ∧
      ∀ p, W.old.ε_s p < b (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) := by
  classical
  let T := SwarmV5.SwarmStage1ParPunctureIdx S1
  let t (p : S2BPuncIdx Sel) : T := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
  have hFixed (j : T) :=
    cdxUltra25_exists_wideCaseA_fixed_clear hFull hCr hClear hExt sep j.1 j.2.1 j.2.2
  choose a₁ ha₁ hFix using hFixed
  obtain ⟨a₂, ha₂, hPw⟩ := cdxUltra25_exists_wideCaseA_family_pw S1
  obtain ⟨a₃, ha₃, _, _, _, hZcl, hZclear⟩ := cdxUltra25_highBand_closed_neighborhood_family G
  let Z : Set M := ⋃ j : T, (S1.t j.1).torusMap j.2.1 '' Metric.cthickening (a₃ j) cdxUltra25_highBandTorus
  let a (j : T) := min (min (a₁ j) (a₂ j)) (min (a₃ j) (b j))
  have ha (j : T) : 0 < a j := lt_min (lt_min (ha₁ j) (ha₂ j)) (lt_min (ha₃ j) (hb j))
  obtain ⟨Plan, hsmall, hSharp⟩ := r2b_09d2_exists_globalShellPlan_sharp Qv hLift
    hFull.cornerChart_imgBall_pairwise_disjoint hFull hCr outCaps S1 hClear sep G Sel V hρB_cl hρB_disj a ha
  have hTight := hSharp.toTight
  have hsa₁ (p : S2BPuncIdx Sel) : Plan.ε_s p < a₁ (t p) :=
    (hsmall p).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hsa₂ (p : S2BPuncIdx Sel) : Plan.ε_s p < a₂ (t p) :=
    (hsmall p).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hsa₃ (p : S2BPuncIdx Sel) : Plan.ε_s p ≤ a₃ (t p) :=
    (hsmall p).le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsb (p : S2BPuncIdx Sel) : Plan.ε_s p < b (t p) :=
    (hsmall p).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hChanged (p : S2BPuncIdx Sel) (s : Bool) (z : Euc4) (hz : z ∈ swarmParTorusOpenDom)
      (hne : cdxUltra25_widePlanTEnd Plan p s z ≠ s2bPlanTEnd Plan p s z) :
      cdxUltra25_widePlanTEnd Plan p s z ∈ Z := by
    let j := t p
    have hD : cdxUltra25_widePinchedA (Plan.τ_star p) (Plan.φ_star p) (Plan.s_star p)
        (Plan.ε_s p) (Plan.ε_t0 p) (Plan.ε_t1 p) s z ≠
        s2bShellPinched false (Plan.τ_star p) (Plan.φ_star p) (Plan.s_star p)
          (Plan.ε_s p) (Plan.ε_t0 p) (Plan.ε_t1 p) s z := by
      intro h; apply hne; unfold cdxUltra25_widePlanTEnd s2bPlanTEnd
      simp only [Function.comp_apply, hCaseA p, h]
    exact mem_iUnion.mpr ⟨j, _, cdxUltra25_widePinchedA_changed_mem_highBand
      (Plan.hp_params p) s (hTight.htilt p) (hsa₃ p) hz hD, rfl⟩
  have hZ_core (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      Disjoint Z (Set.range (G.C x).disc.core) :=
    hZclear.mono_right (fun _ hx => mem_iUnion.mpr ⟨x, Or.inl hx⟩)
  refine ⟨{
    old := Plan
    tilt := hTight.htilt
    Z := Z
    hZclosed := hZcl
    hZclear := hZclear
    band_sub := by
      intro p; dsimp only; rintro _ ⟨z, hz, rfl⟩
      exact mem_iUnion.mpr ⟨t p, z, Metric.cthickening_mono (hsa₃ p) _ hz, rfl⟩
    changed := hChanged
    regular := fun p s => hFix (t p) (Plan.hp_params p) s (hTight.htilt p) (hsa₁ p)
    shell_pw := by
      intro p q hpq s u
      let signs (x : S2BPuncIdx Sel) : Bool := if x = p then s else u
      have h := hPw t Plan.τ_star Plan.φ_star Plan.s_star Plan.ε_s Plan.ε_t0 Plan.ε_t1 signs
        Plan.hp_params hTight.htilt hsa₂ hTight.hrad_sep hpq
      simpa [Function.onFun, cdxUltra25_widePlanTEnd, signs, hpq.symm, t] using h
    core_far := by
      intro p s; rw [Set.disjoint_left]; rintro _ hCore ⟨z, hz, rfl⟩
      by_cases heq : cdxUltra25_widePlanTEnd Plan p s z = s2bPlanTEnd Plan p s z
      · apply Set.disjoint_left.mp (Plan.hCore_disj_far p s) hCore
        rw [← Set.image_comp]; exact ⟨z, hz, heq.symm⟩
      · exact Set.disjoint_left.mp (hZ_core _)
          (hChanged p s z (swarmFullThickTorus4D_subset_openDom hz.1) heq) hCore
    core_other := by
      intro p s x hx; rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hCore
      by_cases heq : cdxUltra25_widePlanTEnd Plan p s z = s2bPlanTEnd Plan p s z
      · exact Set.disjoint_left.mp (Plan.hShell_disj_otherCap p s x hx) ⟨z, hz, heq.symm⟩ hCore
      · exact Set.disjoint_left.mp (hZ_core x)
          (hChanged p s z (swarmFullThickTorus4D_subset_openDom hz) heq) hCore
  }, hSharp, hsb⟩

/-- Sharp wide Case-A global shell plan under `cdxUltra25_selectedLimitClear Sel` and ceiling `b`. -/
theorem r2b_09d2_exists_wideGlobalPlan_sharp_limitClear
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
    {ρ_B : Qv.Q.S.κ → ℝ}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hExt : V0Stage1ExtClear S1)
    (hGuard : cdxUltra25_selectedLimitClear Sel)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hρB_cl : IsClosed (s2bThinCapBdyB Qv ρ_B))
    (hρB_disj : ∀ k j, S1.isParTorus k j →
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (s2bThinCapBdyB Qv ρ_B))
    (b : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ) (hb : ∀ j, 0 < b j) :
    ∃ W : CdxUltra25WideGlobalPlan Sel V ρ_B,
      R2BSharpShellBounds W.old ∧
      (∀ p, W.old.ε_s p < b (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)) ∧
      (∀ p s, Disjoint (cdxUltra25_widePlanTEnd W.old p s '' swarmParTorusOpenDom)
        (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1)) := by
  classical
  let T := SwarmV5.SwarmStage1ParPunctureIdx S1
  have hMargins (t : T) : ∃ a : ℝ, 0 < a ∧
      (∀ p : S2BPuncIdx Sel, s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t →
        ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ}, S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
        ∀ sgn : Bool, |τ| + (5 / 4 : ℝ) * ε_t1 ≤ 1 / 16 → ε_s < a →
        Disjoint (((S1.t t.1).torusMap t.2.1 ∘ cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn) ''
          swarmParTorusOpenDom) (SwarmV5Close.v5cStage1ExtObstacle S1 t.1)) := by
    by_cases he : ∃ p : S2BPuncIdx Sel, s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t
    · obtain ⟨p, hp⟩ := he
      have h := cdxUltra25_selectedLimit_clear_ext hGuard p
      dsimp only at h; rw [hp] at h
      obtain ⟨a, ha, hS⟩ := cdxUltra25_wideCaseA_clear_limit_guard t.1 t.2.1
        (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 t.1) h
      exact ⟨a, ha, fun _ _ => hS⟩
    · exact ⟨1, one_pos, fun p hp => (he ⟨p, hp⟩).elim⟩
  choose a ha hSpec using hMargins
  obtain ⟨W, hSharp, hsmall⟩ := r2b_09d2_exists_wideGlobalPlan_sharp_with_margin hFull hCr hClear hExt hCaseA
    hρB_cl hρB_disj (fun j => min (a j) (b j)) (fun j => lt_min (ha j) (hb j))
  refine ⟨W, hSharp, fun p => (hsmall p).trans_le (min_le_right _ _), fun p s => ?_⟩
  let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
  let F := cdxUltra25_widePlanTEnd W.old p s '' swarmParTorusOpenDom
  have hTarget : Disjoint F (SwarmV5Close.v5cStage1ExtObstacle S1 t.1) :=
    hSpec t p rfl (W.old.hp_params p) s (W.tilt p) ((hsmall p).trans_le (min_le_left _ _))
  have hStage (l : Qv.Q.S.κ) : Disjoint F (S1.T l).stage.toThickened.thickening :=
    (W.regular p s).2.2.2.1.mono_right (fun _ h => Or.inl (Or.inr (mem_iUnion.mpr ⟨l, h⟩)))
  have hCollar (l : Qv.Q.S.κ) : Disjoint F ((Qv.Q.S.outerCollar l).collarMap '' outerCollarClosedHalf) := by
    by_cases hl : l = t.1
    · rw [hl]; exact hTarget.mono_right (SwarmV5Close.v5cStage1ExtObstacle_ownCollar_sub S1 t.1)
    · exact hTarget.mono_right
        ((Set.image_subset_range _ _).trans (SwarmV5Close.v5cStage1ExtObstacle_foreignCollar_sub S1 (Ne.symm hl)))
  exact cdxUltra25_ext_clear_transfer t.1 hTarget hStage hCollar p.1.1

end SharpPlans

/-! ## Section 2: Obstacle-Avoiding Wide Body Family (`r2b_09d2_exists_wideBodyData_avoid`) -/

section AvoidBody

set_option maxHeartbeats 6000000 in
/-- Builds `B : CdxUltra25WideBodyData GN` on the ORIGINAL generic family `G` such that EVERY
kept base `(B.branch x).C' '' K_base x` is additionally disjoint from an arbitrary closed
obstacle `Z_obs` avoiding `cdxUltra25_genericCoreSeamUnion G`! -/
theorem r2b_09d2_exists_wideBodyData_avoid
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise (Disjoint on fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall))
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hExt : V0Stage1ExtClear S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
    {ρ_B : Qv.Q.S.κ → ℝ} (hρB_cl : IsClosed (s2bThinCapBdyB Qv ρ_B))
    (hρB_disj : ∀ k j, S1.isParTorus k j →
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (s2bThinCapBdyB Qv ρ_B))
    (W : CdxUltra25WideGlobalPlan Sel V ρ_B)
    (GN : CdxUltra25WideGluedNeckAndOuterData W)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (Z_obs : Set M) (hZobs_cl : IsClosed Z_obs)
    (hZobs_core : Disjoint Z_obs (cdxUltra25_genericCoreSeamUnion G)) :
    ∃ B : CdxUltra25WideBodyData GN,
      ∀ x, Disjoint
        ((B.branch x).C'.disc.framing '' {p : StandardHandle | ∀ j : Fin (B.branch x).g,
          (GN.glued ⟨x, (B.branch x).puncEquiv j⟩).r ≤ ‖(p.1 : Euc 2) - (((B.branch x).puncEquiv j).1 : Euc 2)‖})
        Z_obs := by
  let Plan := W.old
  have hThinB_sub : s2bThinCapBdyB Qv ρ_B ⊆ v6StepDKbB Qv := by
    intro z hz
    obtain ⟨m, hm⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨m, Set.image_subset_range _ _ hm⟩
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp
      (isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  let Idx := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  have hBdy_tor (x : Idx) :
      Set.range (s2bParBdry x).map ⊆
        (S1.t x.1).torusMap (s2bParBranchTorusIdx x).2.1 '' modelPuncturedTorus4D := by
    rintro _ ⟨q, rfl⟩
    rcases x with ⟨kx, ⟨jx | jx, hx⟩⟩
    · exact ⟨torusBasisAMap q, s2bCollarOutPt_mem_model false q, rfl⟩
    · exact ⟨torusBasisBMap q, s2bCollarOutPt_mem_model true q, rfl⟩
  have hBdy_T (x : Idx) : Set.range (s2bParBdry x).map ⊆ (S1.T x.1).stage.toThickened.thickening := fun y hy =>
    S1.stage1_thickening_eq x.1 ▸ Or.inr (mem_iUnion.mpr ⟨(s2bParBranchTorusIdx x).2.1, hBdy_tor x hy⟩)
  have hBdy_disj_ret (x : Idx) : Disjoint (Set.range (s2bParBdry x).map) (S1.B.swarmRetainedBase S1.ρ x.1) := by
    rcases x with ⟨kx, ⟨jx | jx, hx⟩⟩
    · refine (s2b_stage1ParTorus_away_clear_retBase S1 kx (jx.cast (sep.hG_eq kx)) true).mono_left ?_
      rintro _ ⟨q, rfl⟩
      refine ⟨torusBasisAMap q, ⟨s2bCollarOutPt_mem_model false q, (1 / 8 : ℝ) * (q.1.2 : Euc 2) 0, ?_, ?_⟩, rfl⟩
      · have h1 : |(q.1.2 : Euc 2) 0| ≤ 1 :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith only [h1]
      · simp only [↓reduceIte, torusBasisAMap]
        set v := rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusBaseE0
        have hv : ‖v‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
        exact (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp q.2)
          (by rw [norm_rotAngle2D, norm_torusAntiE0]) hv.le).2.1
    · refine (s2b_stage1ParTorus_away_clear_retBase S1 kx (jx.cast (sep.hG_eq kx)) false).mono_left ?_
      rintro _ ⟨q, rfl⟩
      refine ⟨torusBasisBMap q, ⟨s2bCollarOutPt_mem_model true q, (1 / 8 : ℝ) * (q.1.2 : Euc 2) 0, ?_, ?_⟩, rfl⟩
      · have h1 : |(q.1.2 : Euc 2) 0| ≤ 1 :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith only [h1]
      · simp only [Bool.false_eq_true, ↓reduceIte, torusBasisBMap]
        set v := rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusAntiE0
        have hv : ‖v‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
        exact (torusThickInv_leftInverse (by rw [norm_rotAngle2D, norm_torusAntiE0])
          (mem_sphere_zero_iff_norm.mp q.2) hv.le).1
  let K_base (x : Idx) : Set ClosedD2 :=
    {u : ClosedD2 | ∀ p : Sel.P x, (GN.glued ⟨x, p⟩).r ≤ ‖(u : Euc 2) - (p.1 : Euc 2)‖}
  have hKbase_cl (x : Idx) : IsClosed (K_base x) := by
    have hEq : K_base x = ⋂ p : Sel.P x, {u : ClosedD2 | (GN.glued ⟨x, p⟩).r ≤ ‖(u : Euc 2) - (p.1 : Euc 2)‖} := by
      ext u; simp [K_base]
    rw [hEq]
    exact isClosed_iInter fun p =>
      isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm
  have hKbase_notP (x : Idx) {u : ClosedD2} (hu : u ∈ K_base x) : u ∉ Sel.P x := fun hmem => by
    have hle := hu ⟨u, hmem⟩; rw [sub_self, norm_zero] at hle; linarith only [hle, (GN.glued ⟨x, ⟨u, hmem⟩⟩).hr_pos]
  let KeepCoreBdy (x : Idx) : Set M := (G.C x).disc.core '' K_base x ∪ Set.range (s2bParBdry x).map
  have hKeep_cpt (x : Idx) : IsCompact (KeepCoreBdy x) :=
    ((hKbase_cl x).isCompact.image (G.C x).disc.core.continuous).union
      (isCompact_range (s2bParBdry x).isEmbedding.continuous)
  have hKeep_ne (x : Idx) : (KeepCoreBdy x).Nonempty := ⟨(s2bParBdry x).map extra05E_baseAttPt, Or.inr ⟨_, rfl⟩⟩
  have hKeep_lf : LocallyFinite KeepCoreBdy :=
    G.lf.subset fun x => union_subset ((Set.image_subset_range _ _).trans (G.C x).disc.range_core_subset)
      (by rintro _ ⟨q, rfl⟩; exact ⟨q.1, (G.C x).disc.agrees_boundary q⟩)
  have hKeep_pw : Pairwise (Disjoint on KeepCoreBdy) := fun x₁ x₂ hne => by
    dsimp only [Function.onFun]
    have hB_pw := s2b_parBdry_pw S1 (hG_eq := sep.hG_eq) hne
    rw [Set.disjoint_left]
    rintro pt (⟨u₁, hu₁, rfl⟩ | hB₁) (⟨u₂, hu₂, hEq⟩ | hB₂)
    · exact Sel.pair_disj_off_P x₁ x₂ hne u₁ u₂ (hKbase_notP x₁ hu₁) (hKbase_notP x₂ hu₂) hEq.symm
    · by_cases h1 : (u₁ : Euc 2) ∈ OpenD2
      · exact G.open_disj x₁ u₁ h1 (Or.inl (Or.inl (mem_iUnion.mpr ⟨x₂.1, hBdy_T x₂ hB₂⟩)))
      · have hn1 : ‖(u₁ : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u₁.2)
          (le_of_not_gt fun h => h1 (mem_ball_zero_iff.mpr h))
        let q : attachingRegion := ⟨(u₁, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hn1⟩
        exact Set.disjoint_left.mp hB_pw ⟨q, ((G.C x₁).disc.agrees_boundary q).symm⟩ hB₂
    · by_cases h2 : (u₂ : Euc 2) ∈ OpenD2
      · rw [← hEq] at hB₁
        exact G.open_disj x₂ u₂ h2 (Or.inl (Or.inl (mem_iUnion.mpr ⟨x₁.1, hBdy_T x₁ hB₁⟩)))
      · have hn2 : ‖(u₂ : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u₂.2)
          (le_of_not_gt fun h => h2 (mem_ball_zero_iff.mpr h))
        let q : attachingRegion := ⟨(u₂, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hn2⟩
        exact Set.disjoint_left.mp hB_pw hB₁ ⟨q, ((G.C x₂).disc.agrees_boundary q).symm.trans hEq⟩
    · exact Set.disjoint_left.mp hB_pw hB₁ hB₂
  obtain ⟨U_vor, hUvor_open, hUvor_sub, hUvor_pw⟩ :=
    exists_pairwise_disjoint_open_nhds_of_locallyFinite_closed_Boost KeepCoreBdy hKeep_lf
      (fun x => (hKeep_cpt x).isClosed) hKeep_ne hKeep_pw
  let U_base (x : Idx) := (U_vor x ∩ (SwarmV5Close.v5cStage1ExtObstacle S1 x.1)ᶜ) ∩ Z_obsᶜ
  have hKeep_ext (x : Idx) : Disjoint (KeepCoreBdy x) (SwarmV5Close.v5cStage1ExtObstacle S1 x.1) :=
    Disjoint.union_left
      ((G.core_disj x).mono (Set.image_subset_range _ _) subset_union_left)
      (cdxUltra25_parallel_seam_disj_stage1Ext hClear.2.2.1 x)
  have hKeep_obs (x : Idx) : Disjoint (KeepCoreBdy x) Z_obs :=
    hZobs_core.symm.mono_left (fun _ hp => mem_iUnion.mpr ⟨x, by
      rcases hp with h | h
      · exact Or.inl (Set.image_subset_range _ _ h)
      · exact Or.inr h⟩)
  have hUbase_open (x : Idx) : IsOpen (U_base x) :=
    ((hUvor_open x).inter (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 x.1).isOpen_compl).inter hZobs_cl.isOpen_compl
  have hUbase_sub (x : Idx) : KeepCoreBdy x ⊆ U_base x := fun _ h =>
    ⟨⟨hUvor_sub x h, Set.disjoint_left.mp (hKeep_ext x) h⟩, Set.disjoint_left.mp (hKeep_obs x) h⟩
  have hUbase_pw : Pairwise (Disjoint on U_base) := fun _ _ hne =>
    (hUvor_pw hne).mono (inter_subset_left.trans inter_subset_left) (inter_subset_left.trans inter_subset_left)
  have hAllOuter_cl : IsClosed (⋃ p : S2BPuncIdx Sel, GN.outerShell p) :=
    GN.hOuter_lf.isClosed_iUnion fun p => (GN.hOuter_cpt p).isClosed
  let Z_base (x : Idx) : Set M :=
    (U_base x)ᶜ ∪
    (⋃ p : S2BPuncIdx Sel, GN.outerShell p) ∪
    (⋃ p : {p : S2BPuncIdx Sel // p.1 ≠ x}, (GN.glued p.1).K_neck) ∪
    (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∪
    s2bLocalFillGropeUnion S1 ∪
    extra05E_crescentUnion Qv ∪
    s2bThinCapBdyB Qv ρ_B ∪
    ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf ∪
      ⋃ l : {l : Qv.Q.S.κ // l ≠ x.1}, Set.range (Qv.Q.S.outerCollar l.1).collarMap) ∪
    (⋃ l : {l : Qv.Q.S.κ // l ≠ x.1}, (S1.T l.1).stage.toThickened.thickening) ∪
    S1.B.swarmRetainedBase S1.ρ x.1 ∪
    (⋃ j' : {j' : Fin (S1.C x.1).g // j' ≠ (s2bParBranchTorusIdx x).2.1},
      (S1.t x.1).torusMap j'.1 '' modelPuncturedTorus4D)
  have hZbase_cl (x : Idx) : IsClosed (Z_base x) := by
    have h1 : IsClosed (U_base x)ᶜ := (hUbase_open x).isClosed_compl
    have h3 : IsClosed (⋃ p : {p : S2BPuncIdx Sel // p.1 ≠ x}, (GN.glued p.1).K_neck) :=
      (GN.hKneck_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun p => (GN.glued p.1).hK_compact.isClosed
    have h8 : IsClosed ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf ∪
        ⋃ l : {l : Qv.Q.S.κ // l ≠ x.1}, Set.range (Qv.Q.S.outerCollar l.1).collarMap) :=
      (isCompact_outerCollarClosedHalf.image (Qv.Q.S.outerCollar x.1).isEmbedding.continuous).isClosed.union
        ((Qv.Q.S.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun l =>
          (isCompact_range (Qv.Q.S.outerCollar l.1).isEmbedding.continuous).isClosed)
    have h9 : IsClosed (⋃ l : {l : Qv.Q.S.κ // l ≠ x.1}, (S1.T l.1).stage.toThickened.thickening) :=
      ((s2b_stage1_thickening_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion fun l =>
        (S1.T l.1).stage.toThickened.isCompact_thickening.isClosed
    have h11 : IsClosed (⋃ j' : {j' : Fin (S1.C x.1).g // j' ≠ (s2bParBranchTorusIdx x).2.1},
        (S1.t x.1).torusMap j'.1 '' modelPuncturedTorus4D) :=
      isClosed_iUnion_of_finite fun j' =>
        (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
          (((S1.t x.1).htor_cd j'.1).continuousOn.mono ((S1.t x.1).htor_dom j'.1))).isClosed
    exact (((((((((h1.union hAllOuter_cl).union h3).union (s2b_isClosed_iUnion_MA1_exactDualCore sep)).union
      (s2bLocalFillGropeUnion_isClosed S1)).union (extra05E_crescentUnion_isClosed Qv hLift hFull)).union
      hρB_cl).union h8).union h9).union (s2b_isCompact_swarmRetainedBase S1 x.1).isClosed).union h11
  have hKeep_disj_Zbase (x : Idx) : Disjoint (KeepCoreBdy x) (Z_base x) := by
    have hZbase_bdy : Disjoint (Set.range (s2bParBdry x).map) (Z_base x) := by
      rw [Set.disjoint_left]; rintro pt hB hz
      rcases hz with ((((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | (h8a | h8b)) | h9) | h10) | h11)
      · exact h1 (hUbase_sub x (Or.inr hB))
      · rcases mem_iUnion.mp h2 with ⟨p, hp⟩; exact Set.disjoint_left.mp (GN.hOuter_disj_bdy p x) hp hB
      · rcases mem_iUnion.mp h3 with ⟨p, hp⟩
        exact Set.disjoint_left.mp (GN.hKneck_disj_zopen p.1) hp (Or.inl (Or.inl (mem_iUnion.mpr ⟨x.1, hBdy_T x hB⟩)))
      · rcases mem_iUnion.mp h4 with ⟨m, hm⟩
        exact Set.disjoint_left.mp (sep.hM1_clear_stage1Tor m x.1 (s2bParBranchTorusIdx x).2.1) (hBdy_tor x hB) hm
      · exact Set.disjoint_left.mp (s2b_stage1ParTorus_clear_localFillGrope S1 (s2bParBranchTorusIdx x).2.2) (hBdy_tor x hB) h5
      · exact Set.disjoint_left.mp (s2b_stage1ParTorus_clear_crescent Qv hLift hCorner_pw hCr_sub hClear (s2bParBranchTorusIdx x).2.2)
          (hBdy_tor x hB) h6
      · exact Set.disjoint_left.mp (hρB_disj x.1 (s2bParBranchTorusIdx x).2.1 (s2bParBranchTorusIdx x).2.2) (hBdy_tor x hB) h7
      · exact Set.disjoint_left.mp (S1.torus_own_collar x.1 (s2bParBranchTorusIdx x).2.1) (hBdy_tor x hB) h8a
      · rcases mem_iUnion.mp h8b with ⟨⟨l, hne⟩, hl⟩
        exact Set.disjoint_left.mp (S1.torus_foreign_collar x.1 l hne.symm (s2bParBranchTorusIdx x).2.1) (hBdy_tor x hB) hl
      · rcases mem_iUnion.mp h9 with ⟨⟨l, hne⟩, hl⟩
        exact Set.disjoint_left.mp (S1.stage1_pw hne.symm) (hBdy_T x hB) hl
      · exact Set.disjoint_left.mp (hBdy_disj_ret x) hB h10
      · rcases mem_iUnion.mp h11 with ⟨⟨j', hne⟩, hj'⟩
        exact Set.disjoint_left.mp ((S1.t x.1).htor_pw hne.symm) (hBdy_tor x hB) hj'
    rw [Set.disjoint_left]; rintro pt (⟨u, hu, rfl⟩ | hB) hz
    · rcases hz with ((((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | (h8a | h8b)) | h9) | h10) | h11)
      · exact h1 (hUbase_sub x (Or.inl ⟨u, hu, rfl⟩))
      · rcases mem_iUnion.mp h2 with ⟨p, hp⟩; exact Set.disjoint_left.mp (GN.hOuter_disj_core p x) hp ⟨u, rfl⟩
      · rcases mem_iUnion.mp h3 with ⟨⟨p, hne⟩, hp⟩
        exact Set.disjoint_left.mp (GN.hKneck_disj_core_other p x hne.symm) hp ⟨u, rfl⟩
      · exact Set.disjoint_left.mp (G.core_disj x) ⟨u, rfl⟩ (Or.inr h4)
      · refine Set.disjoint_left.mp (G.core_disj x) ⟨u, rfl⟩ (Or.inl (Or.inl (Or.inr ?_)))
        rcases mem_iUnion.mp h5 with ⟨⟨k₂, j₂⟩, hy₂⟩
        refine mem_iUnion.mpr ⟨k₂, mem_iUnion.mpr ⟨j₂, ?_⟩⟩
        cases hk2 : S1.kind k₂ j₂ with
        | parallelTorus => simp [hk2] at hy₂
        | localFill _ fill _ _ _ _ _ _ =>
          simp only [hk2] at hy₂ ⊢
          obtain ⟨_, ⟨q, ⟨hq1, _⟩, rfl⟩, hqEq⟩ := (union_subset fill.hGA_sub fill.hGB_sub) hy₂
          exact ⟨handleToEuc4 q, ⟨q, hq1.le, rfl⟩, hqEq⟩
      · by_cases hopen : (u : Euc 2) ∈ OpenD2
        · exact G.open_disj x u hopen (Or.inr h6)
        · have hn1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2)
            (le_of_not_gt fun h => hopen (mem_ball_zero_iff.mpr h))
          let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hn1⟩
          exact Set.disjoint_left.mp hZbase_bdy ⟨q, ((G.C x).disc.agrees_boundary q).symm⟩
            (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h6))))))
      · by_cases hopen : (u : Euc 2) ∈ OpenD2
        · refine G.open_disj x u hopen (Or.inl (Or.inr (Or.inl (Or.inr ?_))))
          rcases mem_iUnion.mp h7 with ⟨m, q, _, hqEq⟩
          exact mem_iUnion.mpr ⟨m, Or.inr ⟨q, hqEq⟩⟩
        · have hn1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2)
            (le_of_not_gt fun h => hopen (mem_ball_zero_iff.mpr h))
          let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hn1⟩
          exact Set.disjoint_left.mp hZbase_bdy ⟨q, ((G.C x).disc.agrees_boundary q).symm⟩
            (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h7)))))
      · exact Set.disjoint_left.mp (G.core_disj x) ⟨u, rfl⟩ (Or.inl (Or.inr (Or.inl h8a)))
      · exact Set.disjoint_left.mp (G.core_disj x) ⟨u, rfl⟩ (Or.inl (Or.inr (Or.inr h8b)))
      · exact Set.disjoint_left.mp (G.core_disj x) ⟨u, rfl⟩ (Or.inl (Or.inl (Or.inl h9)))
      · by_cases hopen : (u : Euc 2) ∈ OpenD2
        · exact G.open_disj x u hopen (Or.inl (Or.inl (mem_iUnion.mpr ⟨x.1, S1.stage1_thickening_eq x.1 ▸ Or.inl h10⟩)))
        · have hn1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2)
            (le_of_not_gt fun h => hopen (mem_ball_zero_iff.mpr h))
          let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hn1⟩
          exact Set.disjoint_left.mp hZbase_bdy ⟨q, ((G.C x).disc.agrees_boundary q).symm⟩ (Or.inl (Or.inr h10))
      · by_cases hopen : (u : Euc 2) ∈ OpenD2
        · rcases mem_iUnion.mp h11 with ⟨⟨j', _⟩, hj'⟩
          exact G.open_disj x u hopen (Or.inl (Or.inl (mem_iUnion.mpr ⟨x.1,
            S1.stage1_thickening_eq x.1 ▸ Or.inr (mem_iUnion.mpr ⟨j', hj'⟩)⟩)))
        · have hn1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2)
            (le_of_not_gt fun h => hopen (mem_ball_zero_iff.mpr h))
          let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hn1⟩
          exact Set.disjoint_left.mp hZbase_bdy ⟨q, ((G.C x).disc.agrees_boundary q).symm⟩ (Or.inr h11)
    · exact Set.disjoint_left.mp hZbase_bdy hB hz
  have hBranch_ex (x : Idx) :
      Nonempty { B : CdxUltra25WideBranchBodyData GN x //
        Disjoint (B.C'.disc.framing '' {p : StandardHandle | ∀ j : Fin B.g,
          (GN.glued ⟨x, B.puncEquiv j⟩).r ≤ ‖(p.1 : Euc 2) - ((B.puncEquiv j).1 : Euc 2)‖}) (Z_base x) } := by
    let g : ℕ := (Sel.P x).card
    let eP : Fin g ≃ Sel.P x := (Sel.P x).equivFin.symm
    obtain ⟨r_Zb, ρ_Zb, hrZb_lo, hrZb_lt1, hρZb0, hρZb1, hThin_Zb⟩ :=
      s2b_exists_thinNormal_disj_closed (G.C x) (hKbase_cl x) (hZbase_cl x)
        ((hKeep_disj_Zbase x).mono_left subset_union_left)
        ((hKeep_disj_Zbase x).mono_left subset_union_right)
    set t_x := s2bParBranchTorusIdx x
    obtain ⟨r_ow, ρ_ow, _hrow_lo, hrow_lt1, hρow0, hρow1, hThin_twoWalls⟩ :=
      cdxUltra25_generic_open_base_twoWall_thresholds Qv hLift hCorner_pw outCaps S1 hClear hExt sep G x
    have hThin_ow {ρ' r₀ : ℝ} (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1)
        (hr0 : 0 < r₀) (hr1 : r₀ < 1) (hrle : r_ow ≤ r₀) (hρle : ρ' ≤ ρ_ow) :
        Disjoint (((G.C x).thinNormal hρ'0 hρ'1 hr0 hr1).disc.framing ''
          {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
          ((S1.t x.1).torusMap t_x.2.1 '' modelPuncturedTorus4D) :=
      (hThin_twoWalls hρ'0 hρ'1 hr0 hr1 hrle hρle).mono_right subset_union_right
    have hThin_wall {ρ' r₀ : ℝ} (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1)
        (hr0 : 0 < r₀) (hr1 : r₀ < 1) (hrle : r_ow ≤ r₀) (hρle : ρ' ≤ ρ_ow) :
        Disjoint (((G.C x).thinNormal hρ'0 hρ'1 hr0 hr1).disc.framing ''
          {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) (v0AllCapBdy Qv) :=
      (hThin_twoWalls hρ'0 hρ'1 hr0 hr1 hrle hρle).mono_right subset_union_left
    obtain ⟨r_out, ρ_out, _hrout_lo, hrout_lt1, hρout0, hρout1, hThin_out⟩ :=
      s2b_exists_thinNormal_disj_closed (G.C x) isClosed_univ hAllOuter_cl
        (by rw [Set.disjoint_left]; rintro _ ⟨u, _, rfl⟩ hO
            rcases mem_iUnion.mp hO with ⟨p, hp⟩
            exact Set.disjoint_left.mp (GN.hOuter_disj_core p x) hp ⟨u, rfl⟩)
        (by rw [Set.disjoint_left]; rintro _ hB hO
            rcases mem_iUnion.mp hO with ⟨p, hp⟩
            exact Set.disjoint_left.mp (GN.hOuter_disj_bdy p x) hp hB)
    have hKown_ex (j : Fin g) :
        ∃ (r_j ρ_j : ℝ), 1 / 2 ≤ r_j ∧ r_j < 1 ∧ 0 < ρ_j ∧ ρ_j ≤ 1 ∧
          ∀ {ρ' r₀ : ℝ} (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1) (hr0 : 0 < r₀) (hr1 : r₀ < 1),
            r_j ≤ r₀ → ρ' ≤ ρ_j →
            Disjoint (((G.C x).thinNormal hρ'0 hρ'1 hr0 hr1).disc.framing ''
              {p : StandardHandle | Plan.r_H ⟨x, eP j⟩ / 2 ≤ ‖(p.1 : Euc 2) - ((eP j).1 : Euc 2)‖})
              (GN.glued ⟨x, eP j⟩).K_neck :=
      s2b_exists_thinNormal_disj_closed (G.C x)
        (isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm)
        (GN.glued ⟨x, eP j⟩).hK_compact.isClosed
        (GN.hKneck_disj_core_own_far ⟨x, eP j⟩).symm
        ((GN.hKneck_disj_zopen ⟨x, eP j⟩).mono_right
          (fun _ h => Or.inl (Or.inl (mem_iUnion.mpr ⟨x.1, hBdy_T x h⟩)))).symm
    choose r_kj ρ_kj _hrkj_lo hrkj_lt1 hρkj0 _hρkj1 hThin_kj using hKown_ex
    have hTor_clear_all (j : Fin g) {ρ' : ℝ} (hρ'0 : 0 < ρ') (hρ'le : ρ' ≤ GN.ρ_cap ⟨x, eP j⟩) :
        let p : S2BPuncIdx Sel := ⟨x, eP j⟩
        let Tset : Set M := (GN.glued p).torusMap ρ' '' modelPuncturedTorus4D
        Disjoint Tset (S1.T x.1).stage.toThickened.thickening ∧
        Disjoint Tset (stage3WhitneyObstacle P Qv.Q.S.F') ∧
        (∀ l, l ≠ x.1 → Disjoint Tset (S1.T l).stage.toThickened.thickening) ∧
        Disjoint Tset ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf) ∧
        (∀ l, l ≠ x.1 → Disjoint Tset (Set.range (Qv.Q.S.outerCollar l).collarMap)) ∧
        Disjoint Tset (s2bLocalFillGropeUnion S1) ∧
        (∀ m, Disjoint Tset (Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
        Disjoint Tset (extra05E_crescentUnion Qv) ∧
        Disjoint Tset (v6StepDKbB Qv) := by
      intro p Tset
      have hsub := GN.hTorus_sub_neck_outer p hρ'0 hρ'le
      let tp := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
      have hReg := (W.regular p (GN.glued p).sgnV1).2.2.2.1.mono_left
        ((GN.hOuter_sub_shell p).trans (Set.image_mono swarmFullThickTorus4D_subset_openDom))
      have hSh_T (l : Qv.Q.S.κ) : Disjoint (GN.outerShell p) (S1.T l).stage.toThickened.thickening :=
        hReg.mono_right ((subset_iUnion (fun l => (S1.T l).stage.toThickened.thickening) l).trans
          (subset_union_right.trans subset_union_left))
      have hFix : Disjoint (GN.outerShell p) (cdxUltra25_fixedShellObs sep tp.1 tp.2.1) :=
        hReg.mono_right subset_union_right
      have hNo : Disjoint (GN.outerShell p) (v0Stage4Obs_noCapBdy Qv) :=
        hFix.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))
      have hSh_B : Disjoint (GN.outerShell p) (v6StepDKbB Qv) :=
        hReg.mono_right (subset_union_left.trans subset_union_left)
      have hSh_col (l : Qv.Q.S.κ) : Disjoint (GN.outerShell p) (Set.range (Qv.Q.S.outerCollar l).collarMap) := by
        by_cases hlt : l = tp.1
        · subst hlt
          refine Disjoint.mono_right (s2b_outerCollar_subset_closedHalf_union_retBase Qv S1 tp.1)
            (Disjoint.union_right
              (hNo.mono_right (fun _ h => Or.inl (Or.inr (mem_iUnion.mpr ⟨tp.1, h⟩))))
              (hFix.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inr h))))))
        · exact hFix.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            (Or.inr (mem_iUnion.mpr ⟨⟨l, hlt⟩, h⟩)))))))
      have hK_col (l : Qv.Q.S.κ) : Disjoint (GN.glued p).K_neck (Set.range (Qv.Q.S.outerCollar l).collarMap) :=
        Disjoint.mono_right (s2b_outerCollar_subset_closedHalf_union_retBase Qv S1 l)
          (Disjoint.union_right
            ((GN.hKneck_disj_zopen p).mono_right fun _ h =>
              Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, h⟩))))))
            ((GN.hKneck_disj_zopen p).mono_right fun _ h =>
              Or.inl (Or.inl (mem_iUnion.mpr ⟨l, S1.stage1_thickening_eq l ▸ Or.inl h⟩))))
      have hK_B : Disjoint (GN.glued p).K_neck (v6StepDKbB Qv) :=
        (GN.hKneck_disj_zopen p).mono_right (fun _ h =>
          Or.inl (Or.inr (Or.inl (Or.inr (r2b_v6StepDKbB_subset_v0AllCapBdy Qv h)))))
      refine ⟨(Disjoint.union_left ((GN.hKneck_disj_zopen p).mono_right fun _ h => Or.inl (Or.inl (mem_iUnion.mpr ⟨x.1, h⟩)))
          (hSh_T x.1)).mono_left hsub,
        (Disjoint.union_left ((GN.hKneck_disj_zopen p).mono_right fun _ h => Or.inl (Or.inr (Or.inl (Or.inl (Or.inl h)))))
          (hNo.mono_right (fun _ h => Or.inl (Or.inl h)))).mono_left hsub,
        fun l _ => (Disjoint.union_left ((GN.hKneck_disj_zopen p).mono_right fun _ h => Or.inl (Or.inl (mem_iUnion.mpr ⟨l, h⟩)))
          (hSh_T l)).mono_left hsub,
        ((Disjoint.union_left (hK_col x.1) (hSh_col x.1)).mono_right (Set.image_subset_range _ _)).mono_left hsub,
        fun l _ => (Disjoint.union_left (hK_col l) (hSh_col l)).mono_left hsub,
        (Disjoint.union_left (GN.hKneck_disj_localFill p)
          (hFix.mono_right (fun _ h => Or.inl (Or.inl (Or.inr h))))).mono_left hsub,
        fun m => (Disjoint.union_left (GN.hKneck_disj_MA1_exact p m)
          (hFix.mono_right (fun _ h => Or.inl (Or.inr (mem_iUnion.mpr ⟨m, h⟩))))).mono_left hsub,
        (Disjoint.union_left ((GN.hKneck_disj_zopen p).mono_right fun _ h => Or.inr h)
          (hFix.mono_right (fun _ h => Or.inr h))).mono_left hsub,
        (Disjoint.union_left hK_B hSh_B).mono_left hsub⟩
    have hBody_diam {C' : SmoothCap4D (s2bParBdry x)} (hSub : Set.range C'.disc.framing ⊆ Set.range (G.C x).disc.framing)
        {ρ' : ℝ} (hρ'0 : 0 < ρ') (hρ'le : ∀ j : Fin g, ρ' ≤ GN.ρ_cap ⟨x, eP j⟩) :
        HasControlDiameter r (extra05E_r1BodyRadius η_fill)
          (C'.disc.framing '' {p : StandardHandle | ∀ j : Fin g,
              (GN.glued ⟨x, eP j⟩).r ≤ ‖(p.1 : Euc 2) - ((eP j).1 : Euc 2)‖} ∪
            ⋃ j : Fin g, (GN.glued ⟨x, eP j⟩).torusMap ρ' '' modelPuncturedTorus4D) := by
      have hCx_small : HasControlDiameter r (extra05_r1WhitRadius η_fill) (Set.range (G.C x).disc.framing) := by
        rcases x with ⟨kx, ⟨jx | jx, hx⟩⟩
        · exact (sep.hCpar_small kx jx hx).1.mono (G.sub ⟨kx, ⟨.inl jx, hx⟩⟩)
        · exact (sep.hCpar_small kx jx hx).2.mono (G.sub ⟨kx, ⟨.inr jx, hx⟩⟩)
      let T_arm (j : Fin g) : Set M := GN.W_arm (Sel.partner x (eP j)).1
      let S_sh (j : Fin g) : Set M := cdxUltra25_widePlanTEnd Plan ⟨x, eP j⟩ (GN.glued ⟨x, eP j⟩).sgnV1 '' swarmFullThickTorus4D
      refine extra05E_sub25_bodyCarrier_small η_fill hCx_small (T_arm := T_arm) (S_shell := S_sh)
        (fun j => GN.hWarm_small _) (fun j => ((W.regular ⟨x, eP j⟩ (GN.glued ⟨x, eP j⟩).sgnV1).2.2.2.2.1).mono
          (Set.image_mono swarmFullThickTorus4D_subset_openDom))
        (fun j => ⟨(G.C x).disc.core (eP j).1, (G.C x).disc.range_core_subset ⟨(eP j).1, rfl⟩,
          GN.hWarm_sub _ ((G.C (Sel.partner x (eP j)).1).disc.range_core_subset
            ⟨(Sel.partner x (eP j)).2, (Sel.partner_hit x (eP j)).symm⟩)⟩)
        (fun j => ?_) ?_
      · set p : S2BPuncIdx Sel := ⟨x, eP j⟩
        set y := (Sel.partner p.1 p.2).1
        have hch0 : torusChordMap 0 ∈ swarmFullThickTorus4D := by
          have hcs : chordS1 0 = torusBaseE0 := by ext i; fin_cases i <;> simp [chordS1, torusBaseE0]
          have hc : torusChordMap (0 : Euc4) = torusThickMap torusBaseE0 torusBaseE0 0 := by
            unfold torusChordMap
            have h0 : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by ext i <;> fin_cases i <;> rfl
            rw [h0]; simp only [PiLp.zero_apply, hcs]
          rw [hc]
          exact ⟨torusBaseE0, torusBaseE0, 0, norm_torusBaseE0, norm_torusBaseE0, by simp, rfl⟩
        refine ⟨cdxUltra25_widePlanTEnd Plan p (GN.glued p).sgnV1 (torusChordMap 0), ?_, ⟨torusChordMap 0, hch0, rfl⟩⟩
        have hCenterEq : cdxUltra25_widePlanTEnd Plan p (GN.glued p).sgnV1 (torusChordMap 0) =
            s2bPlanTEnd Plan p (GN.glued p).sgnV1 (torusChordMap 0) := by
          unfold cdxUltra25_widePlanTEnd s2bPlanTEnd
          simp only [Function.comp_apply, hCaseA p]
          rw [cdxUltra25_widePinchedA_fixes_chord_ball (Plan.hp_params p) (GN.glued p).sgnV1 (by simp : ‖(0 : Euc4)‖ ≤ 1 / 4)]
        rw [hCenterEq]
        have hhit := Plan.hS_hit p (GN.glued p).sgnV1
        have hGH := (Plan.tr y).hGH _ (Plan.hRay_hit_W p)
        have hu_mem : ‖Plan.r_hit p • rotAngle2D (Plan.τ_p p) torusAntiE0‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith only [Plan.hr_lo_ge y, Plan.hr_lo_r1 y, Plan.hr1_rcol p, Plan.hrcol_rhit p]),
            norm_rotAngle2D, norm_torusAntiE0, mul_one]
          exact (Plan.hrhit_lt1 p).le
        let u_hit : ClosedD2 := ⟨Plan.r_hit p • rotAngle2D (Plan.τ_p p) torusAntiE0, mem_closedBall_zero_iff.mpr hu_mem⟩
        have hEq : s2bPlanTEnd Plan p (GN.glued p).sgnV1 (torusChordMap 0) = (G.C y).disc.core u_hit := by
          change (S1.t (s2bParBranchTorusIdx y).1).torusMap (s2bParBranchTorusIdx y).2.1
            (s2bShellPinched y.2.1.isRight (Plan.τ_star p) (Plan.φ_star p) (Plan.s_star p)
              (Plan.ε_s p) (Plan.ε_t0 p) (Plan.ε_t1 p) (GN.glued p).sgnV1 (torusChordMap 0)) = _
          rw [hhit]
          exact hGH.trans ((G.C y).disc.extMap_eq (u_hit, ⟨0, mem_closedBall_self zero_le_one⟩))
        rw [hEq]; exact GN.hWarm_sub y ((G.C y).disc.range_core_subset ⟨u_hit, rfl⟩)
      · refine union_subset ((Set.image_subset_range _ _).trans (hSub.trans subset_union_left))
          (iUnion_subset fun j => ((GN.hTorus_sub_neck_outer ⟨x, eP j⟩ hρ'0 (hρ'le j)).trans
            (union_subset_union (GN.hKneck_Warm ⟨x, eP j⟩) (GN.hOuter_sub_shell ⟨x, eP j⟩))).trans
            ((subset_iUnion (fun l => T_arm l ∪ S_sh l) j).trans subset_union_right))
    by_cases hg0 : g = 0
    · have hEmpty : IsEmpty (Fin g) := ⟨fun j => Nat.not_lt_zero j.1 (hg0 ▸ j.2)⟩
      have hCore_inj : Set.InjOn (G.C x).disc.core Set.univ := fun u _ v _ hEq => by
        by_contra hne
        have hu : u ∉ Sel.P x := fun h => hEmpty.false (eP.symm ⟨u, h⟩)
        have hv : v ∉ Sel.P x := fun h => hEmpty.false (eP.symm ⟨v, h⟩)
        exact Sel.self_inj_off_P x u v hu hv hne hEq
      obtain ⟨r_inj, ρ_inj, _hrinj0, hrinj1, hρinj0, _hρinj1, hThinInj⟩ :=
        (G.C x).exists_thinNormal_injOn_punctured_v5 isClosed_univ hCore_inj
      let r₀ : ℝ := max (max r_Zb r_ow) r_inj
      let ρ' : ℝ := min (min ρ_Zb ρ_ow) ρ_inj
      have hr0_pos : 0 < r₀ := lt_of_lt_of_le (by linarith only [hrZb_lo]) ((le_max_left _ _).trans (le_max_left _ _))
      have hr0_lt1 : r₀ < 1 := max_lt (max_lt hrZb_lt1 hrow_lt1) hrinj1
      have hρ'0 : 0 < ρ' := lt_min (lt_min hρZb0 hρow0) hρinj0
      have hρ'1 : ρ' ≤ 1 := ((min_le_left _ _).trans (min_le_left _ _)).trans hρZb1
      let C' : SmoothCap4D (s2bParBdry x) := (G.C x).thinNormal hρ'0 hρ'1 hr0_pos hr0_lt1
      have hSub_G : Set.range C'.disc.framing ⊆ Set.range (G.C x).disc.framing :=
        (G.C x).thinNormal_range_subset hρ'0 hρ'1 hr0_pos hr0_lt1
      have hZb_disj : Disjoint (Set.range C'.disc.framing) (Z_base x) := by
        have hEq : Set.range C'.disc.framing = C'.disc.framing '' {p : StandardHandle | p.1 ∈ K_base x} := by
          ext y; constructor
          · rintro ⟨p, rfl⟩; exact ⟨p, fun q => (hEmpty.false (eP.symm q)).elim, rfl⟩
          · rintro ⟨p, _, rfl⟩; exact ⟨p, rfl⟩
        rw [hEq]
        exact hThin_Zb hρ'0 hρ'1 hr0_pos hr0_lt1 ((le_max_left _ _).trans (le_max_left _ _))
          ((min_le_left _ _).trans (min_le_left _ _))
      have hBody_eq_range :
          C'.disc.framing '' {p : StandardHandle | ∀ j : Fin g,
              (GN.glued ⟨x, eP j⟩).r ≤ ‖(p.1 : Euc 2) - ((eP j).1 : Euc 2)‖} ∪
            ⋃ j : Fin g, (GN.glued ⟨x, eP j⟩).torusMap ρ' '' modelPuncturedTorus4D =
          Set.range C'.disc.framing := by
        ext y; constructor
        · rintro (⟨p, _, rfl⟩ | hU)
          · exact ⟨p, rfl⟩
          · rcases mem_iUnion.mp hU with ⟨j, _⟩; exact (hEmpty.false j).elim
        · rintro ⟨p, rfl⟩; exact Or.inl ⟨p, fun j => (hEmpty.false j).elim, rfl⟩
      refine ⟨⟨{
        C' := C', hSub_G := hSub_G, g := g, puncEquiv := eP, ρ_x := ρ', hρx0 := hρ'0
        hρx_le := fun j => (hEmpty.false j).elim
        hu_in := fun j => (hEmpty.false j).elim
        hu_disj := fun j => (hEmpty.false j).elim
        hC_inj := (hThinInj hρ'0 hρ'1 hr0_pos hr0_lt1 (le_max_right _ _) (min_le_right _ _)).mono (by
          rintro _ ⟨p, _, rfl⟩; exact ⟨p, trivial, rfl⟩)
        hseam_glue := fun j => (hEmpty.false j).elim
        hbase_inter_torus := fun j => (hEmpty.false j).elim
        hseam_open := fun j => (hEmpty.false j).elim
        bA := fun j => (hEmpty.false j).elim
        bB := fun j => (hEmpty.false j).elim
        hbA_eq := fun j => (hEmpty.false j).elim
        hbB_eq := fun j => (hEmpty.false j).elim
        bodyEnv := _
        hBody_eq := rfl
        hBody_cpt := hBody_eq_range ▸ isCompact_range C'.disc.framing.continuous
        hBody_small := hBody_diam hSub_G hρ'0 (fun j => (hEmpty.false j).elim)
        hC_open_lower := by
          rw [S1.stage1_thickening_eq x.1]
          refine Disjoint.union_right
            (hZb_disj.mono (Set.image_subset_range _ _) (fun _ h => Or.inl (Or.inr h)))
            (disjoint_iUnion_right.mpr fun j' => ?_)
          by_cases hj : j' = t_x.2.1
          · subst hj
            exact (hThin_ow hρ'0 hρ'1 hr0_pos hr0_lt1 ((le_max_right _ _).trans (le_max_left _ _))
              ((min_le_left _ _).trans (min_le_right _ _))).mono_left (Set.image_mono fun _ h => h.1)
          · exact hZb_disj.mono (Set.image_subset_range _ _)
              (fun _ h => Or.inr (mem_iUnion.mpr ⟨⟨j', hj⟩, h⟩))
        htor_lower := fun j => (hEmpty.false j).elim
        htor_K := fun j => (hEmpty.false j).elim
        htor_pw := fun j => (hEmpty.false j).elim
        hBody_clear_foreign_stage1 := fun l hne => hBody_eq_range ▸
          hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hne⟩, h⟩))))
        hBody_clear_ownCollar := hBody_eq_range ▸
          hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h)))))
        hBody_clear_foreignCollar := fun l hne => hBody_eq_range ▸
          hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨l, hne⟩, h⟩))))))
        hBody_clear_localFill := hBody_eq_range ▸
          hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
        hBody_clear_MA1_exact := fun m => hBody_eq_range ▸
          hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, h⟩)))))))))
        hBody_clear_crescent := hBody_eq_range ▸
          hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
        hBody_clear_thinB := hBody_eq_range ▸
          hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
        hBody_clear_whitObs := hBody_eq_range ▸ C'.disc.disjoint_K
        hBase_clear_ext := hZb_disj.mono (Set.image_subset_range _ _)
          (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            (Or.inl (fun hu => hu.1.2 h)))))))))))
        hC_open_capBdy :=
          (hThin_wall hρ'0 hρ'1 hr0_pos hr0_lt1 ((le_max_right _ _).trans (le_max_left _ _))
            ((min_le_left _ _).trans (min_le_right _ _))).mono_left (Set.image_mono fun _ h => h.1)
        hOpenBody_clear_bB := Disjoint.union_left
          ((hThin_wall hρ'0 hρ'1 hr0_pos hr0_lt1 ((le_max_right _ _).trans (le_max_left _ _))
            ((min_le_left _ _).trans (min_le_right _ _))).mono (Set.image_mono fun _ h => h.1)
              (r2b_v6StepDKbB_subset_v0AllCapBdy Qv))
          (disjoint_iUnion_left.mpr fun j => (hEmpty.false j).elim) },
        hZb_disj.mono_left (Set.image_subset_range _ _)⟩⟩
    · have hg1 : 1 ≤ g := Nat.one_le_iff_ne_zero.mpr hg0
      have hFin_ne : (Finset.univ : Finset (Fin g)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hg1⟩⟩
      let r_ext : ℝ := max (max (max r_Zb r_ow) r_out) (Finset.univ.sup' hFin_ne r_kj)
      let ρ_ext : ℝ := min (min (min ρ_Zb ρ_ow) ρ_out)
        (min (Finset.univ.inf' hFin_ne ρ_kj) (Finset.univ.inf' hFin_ne fun j => GN.ρ_cap ⟨x, eP j⟩))
      have hrext0 : 0 < r_ext :=
        lt_of_lt_of_le (by linarith only [hrZb_lo]) (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
      have hrext1 : r_ext < 1 := max_lt (max_lt (max_lt hrZb_lt1 hrow_lt1) hrout_lt1)
        ((Finset.sup'_lt_iff hFin_ne).mpr fun j _ => hrkj_lt1 j)
      have hρext0 : 0 < ρ_ext := lt_min (lt_min (lt_min hρZb0 hρow0) hρout0)
        (lt_min ((Finset.lt_inf'_iff hFin_ne).mpr fun j _ => hρkj0 j)
          ((Finset.lt_inf'_iff hFin_ne).mpr fun j _ => GN.hρcap0 ⟨x, eP j⟩))
      have hρext1 : ρ_ext ≤ 1 := (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans hρZb1
      have hρext_cap (j : Fin g) : ρ_ext ≤ GN.ρ_cap ⟨x, eP j⟩ :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j)))
      obtain ⟨ρ', r₀, hρ'0, hρ'1, hr0, hr1, hr_ext_le, hρ_ext_le, _hρ_max, hu_in, hC_inj,
          hseam_glue, hbase_inter, hseam_open⟩ :=
        s2b_pushed_punctured_cap_body_of_glued (G.C x) hg1 (fun j => ((eP j).1 : Euc 2))
          (fun j => GN.glued ⟨x, eP j⟩)
          (fun j => Plan.hrH_in ⟨x, eP j⟩)
          (fun j₁ j₂ hne => GN.hr_gap x (eP j₁) (eP j₂) (fun h => hne (eP.injective h)))
          (fun u hu v hv hEq => by
            by_contra hne
            have huP : u ∉ Sel.P x := fun h => hu (eP.symm ⟨u, h⟩) (congrArg (fun q : Sel.P x => q.1.1) (eP.apply_symm_apply ⟨u, h⟩)).symm
            have hvP : v ∉ Sel.P x := fun h => hv (eP.symm ⟨v, h⟩) (congrArg (fun q : Sel.P x => q.1.1) (eP.apply_symm_apply ⟨v, h⟩)).symm
            exact Sel.self_inj_off_P x u v huP hvP hne hEq)
          hrext0 hrext1 hρext0 hρext1
          (fun hρ0 hρ1 h0 h1 hrle hρle j =>
            (hThin_kj j hρ0 hρ1 h0 h1
              ((Finset.le_sup' r_kj (Finset.mem_univ j)).trans ((le_max_right _ _).trans hrle))
              (hρle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ j)))))).mono_left
              (Set.image_mono fun (p : StandardHandle) (h : Plan.r_H ⟨x, eP j⟩ / 2 < ‖(p.1 : Euc 2) - ((eP j).1 : Euc 2)‖) => h.le))
          (fun hρ0 hρ1 h0 h1 hrle hρle j =>
            (hThin_out hρ0 hρ1 h0 h1
              (((le_max_right _ _).trans (le_max_left _ _)).trans hrle)
              (hρle.trans ((min_le_left _ _).trans (min_le_right _ _)))).mono
              (by rintro _ ⟨p, rfl⟩; exact ⟨p, trivial, rfl⟩)
              (fun pt hpt => mem_iUnion.mpr ⟨⟨x, eP j⟩, by
                rw [GN.hOuter_eq ⟨x, eP j⟩]
                rcases hpt with hFar | ⟨_, ⟨w, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩
                · exact Or.inl hFar
                · exact Or.inr ⟨torusChordMap w, ⟨w, ⟨h1, h2, h3.trans (hρle.trans (hρext_cap j))⟩, rfl⟩, rfl⟩⟩))
      let C' : SmoothCap4D (s2bParBdry x) := (G.C x).thinNormal hρ'0 hρ'1 hr0 hr1
      have hSub_G : Set.range C'.disc.framing ⊆ Set.range (G.C x).disc.framing :=
        (G.C x).thinNormal_range_subset hρ'0 hρ'1 hr0 hr1
      have hρ'_cap (j : Fin g) : ρ' ≤ GN.ρ_cap ⟨x, eP j⟩ := hρ_ext_le.trans (hρext_cap j)
      have hZb_disj : Disjoint
          (C'.disc.framing '' {p : StandardHandle | ∀ j : Fin g,
            (GN.glued ⟨x, eP j⟩).r ≤ ‖(p.1 : Euc 2) - ((eP j).1 : Euc 2)‖}) (Z_base x) := by
        refine (hThin_Zb hρ'0 hρ'1 hr0 hr1
          ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hr_ext_le)
          (hρ_ext_le.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)))).mono_left ?_
        refine Set.image_mono fun p hp q => ?_
        have h := hp (eP.symm q); rwa [eP.apply_symm_apply] at h
      have hBdy_ex (j : Fin g) := s2b_framedDiskBoundary_of_glued
        ((GN.glued ⟨x, eP j⟩).htor_open hρ'0 ((hρ'_cap j).trans (GN.hρcap_le_max _)))
        ((GN.glued ⟨x, eP j⟩).htor_dom hρ'0 ((hρ'_cap j).trans (GN.hρcap_le_max _)))
        ((GN.glued ⟨x, eP j⟩).htor_cd hρ'0 ((hρ'_cap j).trans (GN.hρcap_le_max _)))
        ((GN.glued ⟨x, eP j⟩).htor_bij hρ'0 ((hρ'_cap j).trans (GN.hρcap_le_max _)))
        ((GN.glued ⟨x, eP j⟩).htor_inj hρ'0 ((hρ'_cap j).trans (GN.hρcap_le_max _)))
        (hTor_clear_all j hρ'0 (hρ'_cap j)).2.1
      choose bA bB hbA_eq hbB_eq using hBdy_ex
      have hBase_cpt : IsCompact (C'.disc.framing '' {p : StandardHandle | ∀ j : Fin g,
          (GN.glued ⟨x, eP j⟩).r ≤ ‖(p.1 : Euc 2) - ((eP j).1 : Euc 2)‖}) := by
        have hcl : IsClosed {p : StandardHandle | ∀ j : Fin g,
            (GN.glued ⟨x, eP j⟩).r ≤ ‖(p.1 : Euc 2) - ((eP j).1 : Euc 2)‖} := by
          have hEq : {p : StandardHandle | ∀ j : Fin g,
              (GN.glued ⟨x, eP j⟩).r ≤ ‖(p.1 : Euc 2) - ((eP j).1 : Euc 2)‖} =
              ⋂ j : Fin g, {p : StandardHandle | (GN.glued ⟨x, eP j⟩).r ≤ ‖(p.1 : Euc 2) - ((eP j).1 : Euc 2)‖} := by
            ext p; simp
          rw [hEq]
          exact isClosed_iInter fun j =>
            isClosed_le continuous_const ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
        exact hcl.isCompact.image C'.disc.framing.continuous
      have hTor_cpt (j : Fin g) : IsCompact ((GN.glued ⟨x, eP j⟩).torusMap ρ' '' modelPuncturedTorus4D) :=
        s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
          (((GN.glued ⟨x, eP j⟩).htor_cd hρ'0 ((hρ'_cap j).trans (GN.hρcap_le_max _))).continuousOn.mono
            ((GN.glued ⟨x, eP j⟩).htor_dom hρ'0 ((hρ'_cap j).trans (GN.hρcap_le_max _))))
      refine ⟨⟨{
        C' := C', hSub_G := hSub_G, g := g, puncEquiv := eP, ρ_x := ρ', hρx0 := hρ'0
        hρx_le := hρ'_cap, hu_in := hu_in
        hu_disj := fun j₁ j₂ hne => GN.hr_gap x (eP j₁) (eP j₂) (fun h => hne (eP.injective h))
        hC_inj := hC_inj, hseam_glue := hseam_glue, hbase_inter_torus := hbase_inter, hseam_open := hseam_open
        bA := bA, bB := bB, hbA_eq := hbA_eq, hbB_eq := hbB_eq
        bodyEnv := _, hBody_eq := rfl
        hBody_cpt := hBase_cpt.union (isCompact_iUnion hTor_cpt)
        hBody_small := hBody_diam hSub_G hρ'0 hρ'_cap
        hC_open_lower := by
          rw [S1.stage1_thickening_eq x.1]
          refine Disjoint.union_right
            (hZb_disj.mono (Set.image_mono fun _ h => h.2) (fun _ h => Or.inl (Or.inr h)))
            (disjoint_iUnion_right.mpr fun j' => ?_)
          by_cases hj : j' = t_x.2.1
          · subst hj
            exact (hThin_ow hρ'0 hρ'1 hr0 hr1
              ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hr_ext_le)
              (hρ_ext_le.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)))).mono_left
              (Set.image_mono fun _ h => h.1)
          · exact hZb_disj.mono (Set.image_mono fun _ h => h.2)
              (fun _ h => Or.inr (mem_iUnion.mpr ⟨⟨j', hj⟩, h⟩))
        htor_lower := fun j => (hTor_clear_all j hρ'0 (hρ'_cap j)).1
        htor_K := fun j => (hTor_clear_all j hρ'0 (hρ'_cap j)).2.1
        htor_pw := fun j₁ j₂ hne => by
          have hpne : (⟨x, eP j₁⟩ : S2BPuncIdx Sel) ≠ ⟨x, eP j₂⟩ := fun h => hne (eP.injective (eq_of_heq (Sigma.mk.inj h).2))
          refine (Disjoint.union_left
            (Disjoint.union_right (GN.hKneck_pw hpne) (GN.hKneck_disj_outer_ne _ _ hpne))
            (Disjoint.union_right (GN.hKneck_disj_outer_ne _ _ hpne.symm).symm (GN.hOuter_pw hpne))).mono
            (GN.hTorus_sub_neck_outer _ hρ'0 (hρ'_cap j₁)) (GN.hTorus_sub_neck_outer _ hρ'0 (hρ'_cap j₂))
        hBody_clear_foreign_stage1 := fun l hne => Disjoint.union_left
          (hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hne⟩, h⟩)))))
          (disjoint_iUnion_left.mpr fun j => (hTor_clear_all j hρ'0 (hρ'_cap j)).2.2.1 l hne)
        hBody_clear_ownCollar := Disjoint.union_left
          (hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h))))))
          (disjoint_iUnion_left.mpr fun j => (hTor_clear_all j hρ'0 (hρ'_cap j)).2.2.2.1)
        hBody_clear_foreignCollar := fun l hne => Disjoint.union_left
          (hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨l, hne⟩, h⟩)))))))
          (disjoint_iUnion_left.mpr fun j => (hTor_clear_all j hρ'0 (hρ'_cap j)).2.2.2.2.1 l hne)
        hBody_clear_localFill := Disjoint.union_left
          (hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))
          (disjoint_iUnion_left.mpr fun j => (hTor_clear_all j hρ'0 (hρ'_cap j)).2.2.2.2.2.1)
        hBody_clear_MA1_exact := fun m => Disjoint.union_left
          (hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, h⟩))))))))))
          (disjoint_iUnion_left.mpr fun j => (hTor_clear_all j hρ'0 (hρ'_cap j)).2.2.2.2.2.2.1 m)
        hBody_clear_crescent := Disjoint.union_left
          (hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
          (disjoint_iUnion_left.mpr fun j => (hTor_clear_all j hρ'0 (hρ'_cap j)).2.2.2.2.2.2.2.1)
        hBody_clear_thinB := Disjoint.union_left
          (hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
          (disjoint_iUnion_left.mpr fun j => ((hTor_clear_all j hρ'0 (hρ'_cap j)).2.2.2.2.2.2.2.2).mono_right hThinB_sub)
        hBody_clear_whitObs := Disjoint.union_left
          (C'.disc.disjoint_K.mono_left (Set.image_subset_range _ _))
          (disjoint_iUnion_left.mpr fun j => (hTor_clear_all j hρ'0 (hρ'_cap j)).2.1)
        hBase_clear_ext := hZb_disj.mono_right
          (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            (Or.inl (fun hu => hu.1.2 h)))))))))))
        hC_open_capBdy :=
          (hThin_wall hρ'0 hρ'1 hr0 hr1
              ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hr_ext_le)
              (hρ_ext_le.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)))).mono_left
              (Set.image_mono fun _ h => h.1)
        hOpenBody_clear_bB := Disjoint.union_left
          ((hThin_wall hρ'0 hρ'1 hr0 hr1
              ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hr_ext_le)
              (hρ_ext_le.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)))).mono
              (Set.image_mono fun _ h => h.1) (r2b_v6StepDKbB_subset_v0AllCapBdy Qv))
          (disjoint_iUnion_left.mpr fun j => (hTor_clear_all j hρ'0 (hρ'_cap j)).2.2.2.2.2.2.2.2) }, hZb_disj⟩⟩
  let branch (x : Idx) : CdxUltra25WideBranchBodyData GN x := (Classical.choice (hBranch_ex x)).1
  have hBase_Zb (x : Idx) :
      Disjoint ((branch x).C'.disc.framing '' {p : StandardHandle | ∀ j : Fin (branch x).g,
        (GN.glued ⟨x, (branch x).puncEquiv j⟩).r ≤ ‖(p.1 : Euc 2) - (((branch x).puncEquiv j).1 : Euc 2)‖})
        (Z_base x) := (Classical.choice (hBranch_ex x)).2
  have hBody_pw : Pairwise (Disjoint on fun x : Idx => (branch x).bodyEnv) := by
    intro x₁ x₂ hne
    dsimp only [Function.onFun]
    rw [(branch x₁).hBody_eq, (branch x₂).hBody_eq]
    have hB1_U : (branch x₁).C'.disc.framing '' {p : StandardHandle | ∀ j : Fin (branch x₁).g,
        (GN.glued ⟨x₁, (branch x₁).puncEquiv j⟩).r ≤ ‖(p.1 : Euc 2) - (((branch x₁).puncEquiv j).1 : Euc 2)‖} ⊆
        U_base x₁ := fun y hy => by
      by_contra hnot; exact Set.disjoint_left.mp (hBase_Zb x₁) hy
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hnot))))))))))
    have hB2_U : (branch x₂).C'.disc.framing '' {p : StandardHandle | ∀ j : Fin (branch x₂).g,
        (GN.glued ⟨x₂, (branch x₂).puncEquiv j⟩).r ≤ ‖(p.1 : Euc 2) - (((branch x₂).puncEquiv j).1 : Euc 2)‖} ⊆
        U_base x₂ := fun y hy => by
      by_contra hnot; exact Set.disjoint_left.mp (hBase_Zb x₂) hy
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hnot))))))))))
    refine Disjoint.union_left
      (Disjoint.union_right ((hUbase_pw hne).mono hB1_U hB2_U)
        (disjoint_iUnion_right.mpr fun j₂ => ?_))
      (disjoint_iUnion_left.mpr fun j₁ => Disjoint.union_right ?_
        (disjoint_iUnion_right.mpr fun j₂ => ?_))
    · let p₂ : S2BPuncIdx Sel := ⟨x₂, (branch x₂).puncEquiv j₂⟩
      have hKsub : (GN.glued p₂).K_neck ⊆ Z_base x₁ := fun _ h =>
        Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨p₂, hne.symm⟩, h⟩)))))))))
      have hOsub : GN.outerShell p₂ ⊆ Z_base x₁ := fun _ h =>
        Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨p₂, h⟩))))))))))
      refine (Disjoint.union_right ((hBase_Zb x₁).mono_right hKsub)
        ((hBase_Zb x₁).mono_right hOsub)).mono_right
        (GN.hTorus_sub_neck_outer p₂ (branch x₂).hρx0 ((branch x₂).hρx_le j₂))
    · let p₁ : S2BPuncIdx Sel := ⟨x₁, (branch x₁).puncEquiv j₁⟩
      have hKsub : (GN.glued p₁).K_neck ⊆ Z_base x₂ := fun _ h =>
        Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨p₁, hne⟩, h⟩)))))))))
      have hOsub : GN.outerShell p₁ ⊆ Z_base x₂ := fun _ h =>
        Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨p₁, h⟩))))))))))
      refine (Disjoint.union_right ((hBase_Zb x₂).mono_right hKsub)
        ((hBase_Zb x₂).mono_right hOsub)).symm.mono_left
        (GN.hTorus_sub_neck_outer p₁ (branch x₁).hρx0 ((branch x₁).hρx_le j₁))
    · let p₁ : S2BPuncIdx Sel := ⟨x₁, (branch x₁).puncEquiv j₁⟩
      let p₂ : S2BPuncIdx Sel := ⟨x₂, (branch x₂).puncEquiv j₂⟩
      have hpne : p₁ ≠ p₂ := fun h => hne (congrArg Sigma.fst h)
      refine (Disjoint.union_left
        (Disjoint.union_right (GN.hKneck_pw hpne) (GN.hKneck_disj_outer_ne p₁ p₂ hpne))
        (Disjoint.union_right (GN.hKneck_disj_outer_ne p₂ p₁ hpne.symm).symm (GN.hOuter_pw hpne))).mono
        (GN.hTorus_sub_neck_outer p₁ (branch x₁).hρx0 ((branch x₁).hρx_le j₁))
        (GN.hTorus_sub_neck_outer p₂ (branch x₂).hρx0 ((branch x₂).hρx_le j₂))
  have hBody_lf : LocallyFinite (fun x : Idx => (branch x).bodyEnv) := by
    refine s2b_lf_of_finite_fiber_and_control P.continuous_r P.proper_r
      (fun x : Idx => x.1) (fun k => ?_) (s2b_stage1_thickening_lf S1)
      (fun x => ?_) (fun x => (branch x).hBody_small)
    · let f : {i : Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus //
          S1.isParTorus k ((Sum.elim id id i).cast (sep.hG_eq k))} → Idx := fun p => ⟨k, p⟩
      refine (Set.finite_range f).subset ?_
      rintro ⟨k', p⟩ hk'; change k' = k at hk'; subst hk'; exact ⟨p, rfl⟩
    · refine ⟨(s2bParBdry x).map extra05E_baseAttPt, ?_, hBdy_T x ⟨extra05E_baseAttPt, rfl⟩⟩
      rw [(branch x).hBody_eq]; left
      refine ⟨extra05E_baseAttPt.1, fun j => ?_, (branch x).C'.disc.agrees_boundary extra05E_baseAttPt⟩
      have h1 : ‖(extra05E_baseAttPt.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp extra05E_baseAttPt.2
      have htri := norm_sub_norm_le (extra05E_baseAttPt.1.1 : Euc 2) (((branch x).puncEquiv j).1 : Euc 2)
      linarith only [htri, h1, (branch x).hu_in j]
  refine ⟨{
    branch := branch
    hBody_pw := hBody_pw
    hBody_lf := hBody_lf
    hBody_union_cl := hBody_lf.isClosed_iUnion fun x => (branch x).hBody_cpt.isClosed }, fun x => ?_⟩
  exact (hBase_Zb x).mono_right (fun _ hz =>
    Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (fun hu => hu.2 hz)))))))))))

end AvoidBody

#print axioms Poincare4DModern.Core.r2b_09d2_exists_globalShellPlan_sharp
#print axioms Poincare4DModern.Core.r2b_09d2_exists_wideGlobalPlan_sharp_with_margin
#print axioms Poincare4DModern.Core.r2b_09d2_exists_wideGlobalPlan_sharp_limitClear
#print axioms Poincare4DModern.Core.r2b_09d2_exists_wideBodyData_avoid

end Poincare4DModern.Core
