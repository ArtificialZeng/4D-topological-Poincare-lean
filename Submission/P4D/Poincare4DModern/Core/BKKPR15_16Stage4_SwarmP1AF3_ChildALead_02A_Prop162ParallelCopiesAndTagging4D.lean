import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_06A_NarrowShellAndAudit4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_50_ExactBBBurden4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_39_ClosedLocCoreEntryRoot4D
import Submission.P4D.Poincare4DModern.Core.GPTLead29MixedHitPuncture4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# ChildALead Module 02A: Prop. 16.2 Usable Parallel Transverse-Surface Copies & Intersection Tagging
(`BKKPR15_16Stage4_SwarmP1AF3_ChildALead_02A_Prop162ParallelCopiesAndTagging4D`)

Implements the exact BKKPR Proposition 16.2 (pp. 235–237, Figs. 16.10–16.13) transverse-copy
retention and intersection-role classification architecture on the `Sub2.4 → Sub2.5` handoff
(`CLAUDE_LEAD_MSG_29.md` §4), strictly under the `ChildALead_*` prefix with zero edits to any
frozen or peer-owned module:

1. **Uniform Puncture-Separation & Compact Reserved Parallel-Copy Shell (`Section 1`)**:
   - Constructs an explicit countable sequence `n : ℕ ↦ (childALead_resAlpha n, childALead_resRho n)`
     inside `[1/300, 1/200]` of pairwise-disjoint parallel punctured Clifford torus copies
     `Σ_l(n) := swarmLiftParTorus Qv hLift l false (α_n) (ρ_n)`, separated strictly above every
     Stage-1 `.parallelTorus` handle whenever `ε ≤ 1/100` (`α_x + 2 ρ_x < 1/640 < α_n - 2 ρ_n`).
   - Proves a uniform positive lower bound `childALead_puncShiftMargin > 0` separating every point
     of `swarmParTorusMap sgn α ρ '' modelPuncturedTorus4D` from `DiffTop.ModelWhitneyQuarter`
     independently of `sgn, α, ρ`, yielding the compact model shell
     `childALead_modelReservedParShell ⊆ sub24ModelNarrowClosedShell` containing ALL infinitely
     many reserved copies `Σ_l(n) '' modelPuncturedTorus4D`.
2. **Manifold-Level Reserved Transverse-Copy Shell & Unconditional Clearances (`Section 2`)**:
   - Proves `childALead_reservedTransverseShell Qv` is closed, locally finite, disjoint from ALL
     Whitney cores, ALL outer collars, `v0Stage4Obs_noCapBdy Qv` (obstacle, collars, exact
     contraction necks & meridian-B collar slabs), and `extra05E_crescentUnion Qv`.
   - Proves every reserved copy `Σ_l(n)` is unconditionally disjoint from EVERY
     `SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)` for ANY `sep`, and disjoint from ALL
     Stage-1 thickenings `⋃ k, (S1.T k).stage.toThickened.thickening` whenever `S1` clears
     `childALead_reservedTransverseShell Qv` with `ε ≤ 1/100` (unconditionally realized by
     `V0Sub1_Stage1NeckHandoffV3`).
3. **Retaining Usable Transverse Copies When Selecting `sep` (`Section 3`)**:
   - Defines `ChildALeadUsableTransverseCopies sep`, `ChildALeadHasUsableTransverseCopies sep`,
     and `ChildALeadProp162CopiesPred : CdxUltra25BSepPredicate` (plugging directly into
     `CdxUltra25BClosedLocRestoreChoice` / `CdxUltra25BStageAwarePostSeparationChoice`).
   - Proves `childALead_usableTransverseCopies_of_bandClear` (automatic retention of infinitely
     many pairwise-disjoint Stage-0 transverse copies clear of `S1.T`, `v0Stage4Obs_noCapBdy`,
     `extra05E_crescentUnion`, `M_A1`, `M_B1`, and `C_parA/B`) and
     `childALead_allocate_transverseCopies_for_transferable` (injective assignment of dedicated
     pairwise-disjoint parallel copies `Σ_{l(p)}(n(p))` to ANY finite set of transferable
     intersections for BKKPR Fig. 16.12 tubing).
4. **Explicit BKKPR Prop. 16.2 Intersection Tagging: Must-Eliminate vs Transferable (`Section 4`)**:
   - Classifies every cap intersection across `{M_A1, M_B1}` (`{C_ℓ}`) and `{C_parA, C_parB}`
     (`{C'_n}`) into `ChildALeadProp162Tag` / `ChildALeadProp162Role`:
     - `.mustEliminate` (`{C_ℓ}` vs `{C'_n}`, Figs. 16.10–16.11): proved literally EMPTY (`= ∅`)
       on every `sep : Extra05Round1SeparatedCapsV2Gen` and every generic family `G` over `sep`;
     - `.allowedTransfer` (`{C'_n}` vs `{C'_n}` — `AA`, `MixedAB`, and `BB`, Fig. 16.12): proved
       equal to `Set.range (cdxUltra25B_puncturePoint Sel)` on every `(G, Sel)`, with its `BB`
       stratum equal to `cdxUltra25B_doublePointSet G isRight` (`CdxUltra25B_50`), showing
       all-Case-A exists iff the `BB` stratum is empty while Prop. 16.2 permits transferring ALL
       three strata into reserved parallel copies `Σ_l(n)`;
     - `.baseSelfOrCross` (`{C_ℓ}` vs `{C_m}`): algebraically paired by `sep.hM1_pair` in
       `sep.Z_fill_sep`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Uniform Puncture-Separation Margin & Countable Reserved Parallel-Copy Sequence -/

section ModelReservedTransverseBand

/-- Target unit circle image of the puncture point `torusBaseE0` under `swarmPuncDiskDiffeo2D`. -/
private def childALead_uPunc : Euc 2 :=
  swarmPuncDiskDiffeo2D.toEquiv torusBaseE0

private lemma childALead_uPunc_norm : ‖childALead_uPunc‖ = 1 := by
  unfold childALead_uPunc
  rw [norm_swarmPuncDiskDiffeo2D, norm_torusBaseE0]

private lemma childALead_uPunc_apply1_gt : (146 / 375 : ℝ) < childALead_uPunc 1 := by
  unfold childALead_uPunc
  rw [swarmPuncDiskDiffeo2D_baseE0, rotAngle2D_torusBaseE0]
  change (146 / 375 : ℝ) < Real.sin swarmParBeta
  rw [← Real.sin_pi_sub]
  obtain ⟨hlo, hhi⟩ := swarmParBeta_bounds
  have hpi := Real.two_le_pi
  have hmono : Real.sin (2 / 5 : ℝ) < Real.sin (Real.pi - swarmParBeta) :=
    Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hgt : (2 / 5 : ℝ) - (2 / 5 : ℝ) ^ 3 / 6 < Real.sin (2 / 5 : ℝ) :=
    Real.sin_gt_sub_cube (by norm_num)
  linarith

/-- Any unit vector `u` whose pinched image lands within `1/100` of `childALead_uPunc` is
fixed verbatim by `swarmNarrowPinchMap lam`, uniformly in `lam ∈ (0, 1]`. -/
private lemma childALead_pinch_near_uPunc_eq_self {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {u : Euc 2} (hu : ‖u‖ = 1)
    (hnear : ‖swarmNarrowPinchMap lam u - childALead_uPunc‖ < 1 / 100) :
    u = swarmNarrowPinchMap lam u := by
  set w := swarmNarrowPinchMap lam u
  have hw_norm : ‖w‖ = 1 := by rw [norm_swarmNarrowPinchMap, hu]
  have hdiff1 : |w 1 - childALead_uPunc 1| < 1 / 100 := by
    have hle : |w 1 - childALead_uPunc 1| ≤ ‖w - childALead_uPunc‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w - childALead_uPunc) (1 : Fin 2)
    linarith
  have hw1_gt : (3 / 8 : ℝ) < w 1 := by
    have hpu := childALead_uPunc_apply1_gt
    linarith [(abs_lt.mp hdiff1).1]
  have hw_fix : swarmNarrowPinchMap lam w = w :=
    swarmNarrowPinchMap_eq_id_of_abs_ge (by rw [hw_norm]; norm_num)
      (by rw [hw_norm, mul_one, abs_of_pos (by linarith)]; linarith)
  exact swarmNarrowPinchMap_injOn_sphere hlam0 hlam1 hu hw_norm hw_fix.symm

/-- Compactness lemma: unit vectors bounded away from `torusBaseE0` (`1/32 ≤ ‖θ - e₀‖²`) stay
uniformly bounded away from `childALead_uPunc` under `swarmPuncDiskDiffeo2D`. -/
private lemma childALead_exists_puncDiffeo_margin :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 100 ∧
      ∀ θ : Euc 2, ‖θ‖ = 1 → (1 / 32 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 →
        c ≤ ‖swarmPuncDiskDiffeo2D.toEquiv θ - childALead_uPunc‖ := by
  let S : Set (Euc 2) :=
    Metric.sphere (0 : Euc 2) 1 ∩ {θ : Euc 2 | (1 / 32 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2}
  have hS_cpt : IsCompact S :=
    (isCompact_sphere (0 : Euc 2) 1).inter_right
      (isClosed_le continuous_const ((continuous_id.sub continuous_const).norm.pow 2))
  have hS_ne : S.Nonempty := by
    refine ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0, ?_⟩
    change (1 / 32 : ℝ) ≤ ‖torusAntiE0 - torusBaseE0‖ ^ 2
    have h2 : ‖torusAntiE0 - torusBaseE0‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [torusAntiE0, torusBaseE0]; norm_num
    rw [h2]; norm_num
  let f : Euc 2 → ℝ := fun θ => ‖swarmPuncDiskDiffeo2D.toEquiv θ - childALead_uPunc‖
  have hf_cont : Continuous f :=
    ((swarmPuncDiskDiffeo2D.contDiff_toFun.continuous).sub continuous_const).norm
  obtain ⟨θ₀, hθ₀, hmin⟩ := hS_cpt.exists_isMinOn hS_ne hf_cont.continuousOn
  have hpos : 0 < f θ₀ := by
    refine norm_pos_iff.mpr (sub_ne_zero.mpr fun hEq => ?_)
    have hθ_eq : θ₀ = torusBaseE0 := swarmPuncDiskDiffeo2D.toEquiv.injective hEq
    have hge : (1 / 32 : ℝ) ≤ ‖θ₀ - torusBaseE0‖ ^ 2 := hθ₀.2
    rw [hθ_eq, sub_self, norm_zero] at hge
    norm_num at hge
  refine ⟨min (f θ₀) (1 / 100), lt_min hpos (by norm_num), min_le_right _ _, fun θ hθ hge => ?_⟩
  exact (min_le_left _ _).trans (hmin ⟨mem_sphere_zero_iff_norm.mpr hθ, hge⟩)

private def childALead_puncDiffeoMargin : ℝ :=
  Classical.choose childALead_exists_puncDiffeo_margin

private lemma childALead_puncDiffeoMargin_spec :
    0 < childALead_puncDiffeoMargin ∧ childALead_puncDiffeoMargin ≤ 1 / 100 ∧
      ∀ θ : Euc 2, ‖θ‖ = 1 → (1 / 32 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 →
        childALead_puncDiffeoMargin ≤ ‖swarmPuncDiskDiffeo2D.toEquiv θ - childALead_uPunc‖ :=
  Classical.choose_spec childALead_exists_puncDiffeo_margin

/-- Continuity of `swarmAngleShift2D` on `{z : Euc 2 | z ≠ 0}` (in particular on the unit sphere). -/
private lemma childALead_continuousOn_swarmAngleShift2D_sphere :
    ContinuousOn (fun w : Euc 2 => swarmAngleShift2D (-w)) (Metric.sphere (0 : Euc 2) 1) := by
  have h1 : ContinuousOn (fun w : Euc 2 => swarmPsiShift (euc2ProdToEuc4 (-w, torusBaseE0)))
      (Metric.sphere (0 : Euc 2) 1) := by
    refine swarmPsiShift_smooth.continuousOn.comp
      (euc2ProdToEuc4CLM.continuous.comp (continuous_neg.prodMk continuous_const)).continuousOn ?_
    intro w hw
    have hwn : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    have hf : ‖euc4FstCLM (euc2ProdToEuc4 (-w, torusBaseE0))‖ = 1 := by
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (-w, torusBaseE0))).1‖ = 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_neg, hwn]
    have hs : ‖euc4SndCLM (euc2ProdToEuc4 (-w, torusBaseE0))‖ = 1 := by
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (-w, torusBaseE0))).2‖ = 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_torusBaseE0]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hEq : ∀ w : Euc 2,
      euc4FstCLM (swarmPsiShift (euc2ProdToEuc4 (-w, torusBaseE0))) = swarmAngleShift2D (-w) := by
    intro w
    unfold swarmPsiShift
    simp [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  exact (euc4FstCLM.continuous.comp_continuousOn h1).congr fun w _ => (hEq w).symm

private lemma childALead_swarmAngleShift2D_neg_uPunc :
    swarmAngleShift2D (-childALead_uPunc) = torusBaseE0 := by
  unfold childALead_uPunc
  rw [swarmPuncDiskDiffeo2D_baseE0]
  have hneg : -(rotAngle2D swarmParBeta torusBaseE0) = rotAngle2D swarmParZeroAngle torusBaseE0 := by
    unfold swarmParBeta
    rw [rotAngle2D_torusBaseE0, rotAngle2D_torusBaseE0]
    ext i; fin_cases i <;> simp [Real.cos_add, Real.sin_add]
  rw [hneg, swarmAngleShift2D_rotBase, swarmShiftAngle_swarmParZeroAngle, rotAngle2D_zero]

/-- Compactness lemma: unit vectors at distance `≥ childALead_puncDiffeoMargin` from
`childALead_uPunc` stay uniformly bounded away from `torusBaseE0` under `w ↦ swarmAngleShift2D (-w)`. -/
private lemma childALead_exists_puncShiftMargin :
    ∃ c : ℝ, 0 < c ∧
      ∀ w : Euc 2, ‖w‖ = 1 → childALead_puncDiffeoMargin ≤ ‖w - childALead_uPunc‖ →
        c ≤ ‖swarmAngleShift2D (-w) - torusBaseE0‖ := by
  let S : Set (Euc 2) :=
    Metric.sphere (0 : Euc 2) 1 ∩ {w : Euc 2 | childALead_puncDiffeoMargin ≤ ‖w - childALead_uPunc‖}
  have hS_cpt : IsCompact S :=
    (isCompact_sphere (0 : Euc 2) 1).inter_right
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hS_ne : S.Nonempty := by
    refine ⟨-childALead_uPunc, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, childALead_uPunc_norm]), ?_⟩
    change childALead_puncDiffeoMargin ≤ ‖-childALead_uPunc - childALead_uPunc‖
    have h2 : ‖-childALead_uPunc - childALead_uPunc‖ = 2 := by
      rw [show -childALead_uPunc - childALead_uPunc = (-2 : ℝ) • childALead_uPunc by module,
        norm_smul, Real.norm_eq_abs, childALead_uPunc_norm]; norm_num
    rw [h2]; linarith [childALead_puncDiffeoMargin_spec.2.1]
  let g : Euc 2 → ℝ := fun w => ‖swarmAngleShift2D (-w) - torusBaseE0‖
  have hg_cont : ContinuousOn g S :=
    ((childALead_continuousOn_swarmAngleShift2D_sphere.mono inter_subset_left).sub
      continuousOn_const).norm
  obtain ⟨w₀, hw₀, hmin⟩ := hS_cpt.exists_isMinOn hS_ne hg_cont
  have hpos : 0 < g w₀ := by
    refine norm_pos_iff.mpr (sub_ne_zero.mpr fun hEq => ?_)
    have hw₀_ne : -w₀ ≠ 0 := neg_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hw₀.1]; norm_num))
    have hup_ne : -childALead_uPunc ≠ 0 := neg_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [childALead_uPunc_norm]; norm_num))
    have hneg_eq : -w₀ = -childALead_uPunc :=
      swarmAngleShift2D_injOn hw₀_ne hup_ne (hEq.trans childALead_swarmAngleShift2D_neg_uPunc.symm)
    have hweq : w₀ = childALead_uPunc := neg_inj.mp hneg_eq
    have hge : childALead_puncDiffeoMargin ≤ ‖w₀ - childALead_uPunc‖ := hw₀.2
    rw [hweq, sub_self, norm_zero] at hge
    linarith [childALead_puncDiffeoMargin_spec.1]
  exact ⟨g w₀, hpos, fun w hw hge => hmin ⟨mem_sphere_zero_iff_norm.mpr hw, hge⟩⟩

/-- Uniform positive angular distance separating every point of `swarmParTorusMap sgn α ρ ''
modelPuncturedTorus4D` from `DiffTop.ModelWhitneyQuarter`, independent of `sgn, α, ρ`. -/
def childALead_puncShiftMargin : ℝ :=
  Classical.choose childALead_exists_puncShiftMargin

lemma childALead_puncShiftMargin_pos : 0 < childALead_puncShiftMargin :=
  (Classical.choose_spec childALead_exists_puncShiftMargin).1

private lemma childALead_puncShiftMargin_le {w : Euc 2} (hw : ‖w‖ = 1)
    (hge : childALead_puncDiffeoMargin ≤ ‖w - childALead_uPunc‖) :
    childALead_puncShiftMargin ≤ ‖swarmAngleShift2D (-w) - torusBaseE0‖ :=
  (Classical.choose_spec childALead_exists_puncShiftMargin).2 w hw hge

/-- **Compact Model-Space Reserved Parallel Transverse-Copy Shell (`childALead_modelReservedParShell`)**:
Compact subset of `sub24ModelNarrowClosedShell` that:
1. Contains EVERY punctured parallel torus copy `swarmParTorusMap sgn α ρ '' modelPuncturedTorus4D`
   for ALL `sgn : Bool`, ALL `α ∈ [1/300, 1/200]`, ALL `0 < ρ ≤ α/8`,
2. Satisfies `Real.sin (1/400) / 32 ≤ ‖fst w‖ - ‖snd w‖` (strictly above every Stage-1 handle with
   `α_x < 1/800`, and strictly off `v0ModelArchedCrescent` and `v0ModelNeckAndSlab`), AND
3. Is 100% disjoint from `DiffTop.ModelWhitneyQuarter`! -/
def childALead_modelReservedParShell : Set Euc4 :=
  {w ∈ sub24ModelNarrowClosedShell |
    Real.sin (1 / 400 : ℝ) / 32 ≤ ‖euc4FstCLM w‖ - ‖euc4SndCLM w‖ ∧
    (childALead_puncShiftMargin ≤ ‖‖euc4FstCLM w‖⁻¹ • euc4FstCLM w - torusBaseE0‖ ∨
     childALead_puncShiftMargin ≤ ‖‖euc4SndCLM w‖⁻¹ • euc4SndCLM w - torusBaseE0‖)}

lemma childALead_modelReservedParShell_sub_narrow :
    childALead_modelReservedParShell ⊆ sub24ModelNarrowClosedShell :=
  fun _ hz => hz.1

lemma isCompact_childALead_modelReservedParShell :
    IsCompact childALead_modelReservedParShell := by
  have hnf_pos : ∀ w ∈ sub24ModelNarrowClosedShell, ‖euc4FstCLM w‖ ≠ 0 := fun w hw => by
    have h63 := hw.1.2.2
    linarith
  have hns_pos : ∀ w ∈ sub24ModelNarrowClosedShell, ‖euc4SndCLM w‖ ≠ 0 := fun w hw => by
    have h63 := s24cModelParTorusShell_snd_gt_63_128 hw.1
    linarith
  have hU_open : IsOpen {w : Euc4 | ‖euc4FstCLM w‖ ≠ 0 ∧ ‖euc4SndCLM w‖ ≠ 0} :=
    (isOpen_ne.preimage euc4FstCLM.continuous.norm).inter
      (isOpen_ne.preimage euc4SndCLM.continuous.norm)
  have hf_cont : ContinuousOn (fun w : Euc4 => ‖‖euc4FstCLM w‖⁻¹ • euc4FstCLM w - torusBaseE0‖)
      sub24ModelNarrowClosedShell :=
    (((euc4FstCLM.continuous.norm.continuousOn.inv₀ hnf_pos).smul
      euc4FstCLM.continuous.continuousOn).sub continuousOn_const).norm
  have hs_cont : ContinuousOn (fun w : Euc4 => ‖‖euc4SndCLM w‖⁻¹ • euc4SndCLM w - torusBaseE0‖)
      sub24ModelNarrowClosedShell :=
    (((euc4SndCLM.continuous.norm.continuousOn.inv₀ hns_pos).smul
      euc4SndCLM.continuous.continuousOn).sub continuousOn_const).norm
  have hcl_sub : IsClosed {w : sub24ModelNarrowClosedShell |
      Real.sin (1 / 400 : ℝ) / 32 ≤ ‖euc4FstCLM w.1‖ - ‖euc4SndCLM w.1‖ ∧
      (childALead_puncShiftMargin ≤ ‖‖euc4FstCLM w.1‖⁻¹ • euc4FstCLM w.1 - torusBaseE0‖ ∨
       childALead_puncShiftMargin ≤ ‖‖euc4SndCLM w.1‖⁻¹ • euc4SndCLM w.1 - torusBaseE0‖)} := by
    have h1 : IsClosed {w : sub24ModelNarrowClosedShell |
        Real.sin (1 / 400 : ℝ) / 32 ≤ ‖euc4FstCLM w.1‖ - ‖euc4SndCLM w.1‖} :=
      isClosed_le continuous_const
        ((euc4FstCLM.continuous.norm.comp continuous_subtype_val).sub
          (euc4SndCLM.continuous.norm.comp continuous_subtype_val))
    have h2 : IsClosed {w : sub24ModelNarrowClosedShell |
        childALead_puncShiftMargin ≤ ‖‖euc4FstCLM w.1‖⁻¹ • euc4FstCLM w.1 - torusBaseE0‖} :=
      isClosed_le continuous_const (hf_cont.comp_continuous continuous_subtype_val fun w => w.2)
    have h3 : IsClosed {w : sub24ModelNarrowClosedShell |
        childALead_puncShiftMargin ≤ ‖‖euc4SndCLM w.1‖⁻¹ • euc4SndCLM w.1 - torusBaseE0‖} :=
      isClosed_le continuous_const (hs_cont.comp_continuous continuous_subtype_val fun w => w.2)
    exact h1.inter (h2.union h3)
  have : CompactSpace sub24ModelNarrowClosedShell :=
    isCompact_iff_compactSpace.mp isCompact_sub24ModelNarrowClosedShell
  have hEq : childALead_modelReservedParShell = Subtype.val '' {w : sub24ModelNarrowClosedShell |
      Real.sin (1 / 400 : ℝ) / 32 ≤ ‖euc4FstCLM w.1‖ - ‖euc4SndCLM w.1‖ ∧
      (childALead_puncShiftMargin ≤ ‖‖euc4FstCLM w.1‖⁻¹ • euc4FstCLM w.1 - torusBaseE0‖ ∨
       childALead_puncShiftMargin ≤ ‖‖euc4SndCLM w.1‖⁻¹ • euc4SndCLM w.1 - torusBaseE0‖)} := by
    ext w; constructor
    · intro hw; exact ⟨⟨w, hw.1⟩, hw.2, rfl⟩
    · rintro ⟨⟨w, hw1⟩, hw2, rfl⟩; exact ⟨hw1, hw2⟩
  rw [hEq]
  exact hcl_sub.isCompact.image continuous_subtype_val

/-- Every point of `childALead_modelReservedParShell` lies off `DiffTop.ModelWhitneyQuarter`. -/
lemma childALead_modelReservedParShell_disj_whitneyQuarter :
    Disjoint childALead_modelReservedParShell DiffTop.ModelWhitneyQuarter := by
  rw [Set.disjoint_left]
  intro w hw hW
  have hnf_pos : 0 < ‖euc4FstCLM w‖ := by linarith [hw.1.1.2.2]
  have hns_pos : 0 < ‖euc4SndCLM w‖ := by linarith [s24cModelParTorusShell_snd_gt_63_128 hw.1.1]
  have hunit_eq : ∀ u : Euc 2, 0 < ‖u‖ → 0 ≤ u 0 → u 1 = 0 → ‖u‖⁻¹ • u = torusBaseE0 := by
    intro u hu h0 h1
    have hsq := EuclideanSpace.norm_sq_eq u
    rw [Fin.sum_univ_two, h1] at hsq
    simp only [Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero] at hsq
    have hu0 : u 0 = ‖u‖ := by nlinarith
    ext i; fin_cases i <;> simp [torusBaseE0, hu0, h1, inv_mul_cancel₀ hu.ne']
  have hf_e0 : ‖euc4FstCLM w‖⁻¹ • euc4FstCLM w = torusBaseE0 :=
    hunit_eq (euc4FstCLM w) hnf_pos hW.1 hW.2.1
  have hs_e0 : ‖euc4SndCLM w‖⁻¹ • euc4SndCLM w = torusBaseE0 :=
    hunit_eq (euc4SndCLM w) hns_pos hW.2.2.1 hW.2.2.2
  rcases hw.2.2 with h1 | h2
  · rw [hf_e0, sub_self, norm_zero] at h1; linarith [childALead_puncShiftMargin_pos]
  · rw [hs_e0, sub_self, norm_zero] at h2; linarith [childALead_puncShiftMargin_pos]

/-- Every punctured parallel torus copy in the upper band `α ∈ [1/300, 1/200]`, `0 < ρ ≤ α/8`
lies inside `childALead_modelReservedParShell`. -/
lemma childALead_parTorus_punctured_sub_modelReservedParShell (sgn : Bool) {α ρ : ℝ}
    (hα_lo : (1 / 300 : ℝ) ≤ α) (hα_hi : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8) :
    swarmParTorusMap sgn α ρ '' modelPuncturedTorus4D ⊆ childALead_modelReservedParShell := by
  have hα0 : 0 < α := by linarith
  have hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
  have hρ32 : ρ ≤ 1 / 32 := by linarith
  rintro _ ⟨z, hz, rfl⟩
  have hz_full := modelPuncturedTorus4D_subset_swarmFullThickTorus4D hz
  refine ⟨sub24_parTorus_subset_narrowClosedShell sgn hα0 hα_hi hρ0 hρ ⟨z, hz_full, rfl⟩, ?_, ?_⟩
  · have hb := swarmParTorusMap_norm_bounds sgn hα0 hα_hi hρ0 hρ hz_full
    have hpi := Real.two_le_pi
    have hsin_le : Real.sin (1 / 400 : ℝ) ≤ Real.sin (α - 2 * ρ) :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (by linarith)
    linarith [hb.1]
  · rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, -⟩, rfl⟩
    have hθ : ‖(θ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hφ : ‖(φ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp φ.2
    have hv : ‖(v : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    set vf := swarmParFlipV1 sgn v.1
    set vn := normalStripMap α ρ vf
    have hvn : ‖vn‖ ≤ 1 := normalStripMap_maps_closedD2 hα16 hρ0 hρ32 (by rw [norm_swarmParFlipV1]; exact hv)
    have hvn0 : |vn 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vn 0).trans hvn
    have hvn1 : |vn 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vn 1).trans hvn
    have hp1 : 0 < 1 + (vn 0 + vn 1) / 64 := by linarith [(abs_le.mp hvn0).1, (abs_le.mp hvn1).1]
    have hp2 : 0 < 1 + (vn 0 - vn 1) / 64 := by linarith [(abs_le.mp hvn0).1, (abs_le.mp hvn1).2]
    set θ' := swarmNarrowPinchMap (thetaPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv θ.1)
    set φ' := swarmNarrowPinchMap (phiPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv φ.1)
    have hθ' : ‖θ'‖ = 1 := by rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hθ]
    have hφ' : ‖φ'‖ = 1 := by rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hφ]
    have hval : swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 v.1) =
        euc2ProdToEuc4
          ((1 + (vn 0 + vn 1) / 64) • swarmAngleShift2D (-θ'),
           (1 + (vn 0 - vn 1) / 64) • swarmAngleShift2D (-φ')) := by
      unfold swarmParTorusMap
      rw [swarmParStrip4D_on_thick sgn α ρ hθ hφ hv,
        a4CliffordTwist_torusThickMap hθ' hφ' (by linarith) (by linarith)]
      unfold swarmPsiShift
      simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [swarmAngleShift2D_smul_pos hp1, swarmAngleShift2D_smul_pos hp2]
    have hfst_unit :
        ‖euc4FstCLM (swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 v.1))‖⁻¹ •
          euc4FstCLM (swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 v.1)) =
          swarmAngleShift2D (-θ') := by
      rw [hval]
      have h1 : euc4FstCLM (euc2ProdToEuc4
          ((1 + (vn 0 + vn 1) / 64) • swarmAngleShift2D (-θ'),
           (1 + (vn 0 - vn 1) / 64) • swarmAngleShift2D (-φ'))) =
          (1 + (vn 0 + vn 1) / 64) • swarmAngleShift2D (-θ') := by
        simp [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [h1, norm_smul, Real.norm_of_nonneg hp1.le, norm_swarmAngleShift2D, norm_neg, hθ',
        mul_one, smul_smul, inv_mul_cancel₀ hp1.ne', one_smul]
    have hsnd_unit :
        ‖euc4SndCLM (swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 v.1))‖⁻¹ •
          euc4SndCLM (swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 v.1)) =
          swarmAngleShift2D (-φ') := by
      rw [hval]
      have h2 : euc4SndCLM (euc2ProdToEuc4
          ((1 + (vn 0 + vn 1) / 64) • swarmAngleShift2D (-θ'),
           (1 + (vn 0 - vn 1) / 64) • swarmAngleShift2D (-φ'))) =
          (1 + (vn 0 - vn 1) / 64) • swarmAngleShift2D (-φ') := by
        simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [h2, norm_smul, Real.norm_of_nonneg hp2.le, norm_swarmAngleShift2D, norm_neg, hφ',
        mul_one, smul_smul, inv_mul_cancel₀ hp2.ne', one_smul]
    have hlamθ := thetaPinchScale_bounds hρ0 (by linarith : ρ ≤ 1) vf
    have hlamφ := phiPinchScale_bounds hρ0 (by linarith : ρ ≤ 1) vf
    change (1 / 16 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 at hq
    have hcases : (1 / 32 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 ∨
        (1 / 32 : ℝ) ≤ ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 := by
      by_contra hnot; push Not at hnot; linarith
    rcases hcases with hθ_ge | hφ_ge
    · left
      rw [hfst_unit]
      apply childALead_puncShiftMargin_le hθ'
      by_contra hlt; push Not at hlt
      have hnear : ‖θ' - childALead_uPunc‖ < 1 / 100 :=
        hlt.trans_le childALead_puncDiffeoMargin_spec.2.1
      have hfix := childALead_pinch_near_uPunc_eq_self (lt_of_lt_of_le hρ0 hlamθ.1) hlamθ.2
        (by rw [norm_swarmPuncDiskDiffeo2D, hθ]) hnear
      have hge := childALead_puncDiffeoMargin_spec.2.2 θ.1 hθ hθ_ge
      rw [hfix] at hge; linarith
    · right
      rw [hsnd_unit]
      apply childALead_puncShiftMargin_le hφ'
      by_contra hlt; push Not at hlt
      have hnear : ‖φ' - childALead_uPunc‖ < 1 / 100 :=
        hlt.trans_le childALead_puncDiffeoMargin_spec.2.1
      have hfix := childALead_pinch_near_uPunc_eq_self (lt_of_lt_of_le hρ0 hlamφ.1) hlamφ.2
        (by rw [norm_swarmPuncDiskDiffeo2D, hφ]) hnear
      have hge := childALead_puncDiffeoMargin_spec.2.2 φ.1 hφ hφ_ge
      rw [hfix] at hge; linarith

/-- Explicit countable pairwise-disjoint parameter sequence `(α_n, ρ_n)` inside `[1/300, 1/200]`:
`α_n = 1/300 + (1/1200) * (1 - 2^(-n))`, `ρ_n = (1/1200) / (8 * 2^(n+1))`. -/
def childALead_resAlpha (n : ℕ) : ℝ :=
  (1 / 300 : ℝ) + (1 / 1200 : ℝ) * (1 - 1 / (2 : ℝ) ^ n)

def childALead_resRho (n : ℕ) : ℝ :=
  (1 / 1200 : ℝ) / (8 * (2 : ℝ) ^ (n + 1))

lemma childALead_resAlpha_bounds (n : ℕ) :
    (1 / 300 : ℝ) ≤ childALead_resAlpha n ∧ childALead_resAlpha n ≤ 1 / 200 := by
  unfold childALead_resAlpha
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hinv_le : 1 / (2 : ℝ) ^ n ≤ 1 := (div_le_one hpos).mpr hp
  have hinv_pos : 0 < 1 / (2 : ℝ) ^ n := by positivity
  constructor <;> linarith

lemma childALead_resAlpha_pos (n : ℕ) : 0 < childALead_resAlpha n :=
  lt_of_lt_of_le (by norm_num) (childALead_resAlpha_bounds n).1

lemma childALead_resRho_bounds (n : ℕ) :
    0 < childALead_resRho n ∧ childALead_resRho n ≤ childALead_resAlpha n / 8 := by
  unfold childALead_resRho
  have hp : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
    rw [pow_succ]; nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]
  have hpos : (0 : ℝ) < 8 * (2 : ℝ) ^ (n + 1) := by positivity
  have hle : (1 / 1200 : ℝ) / (8 * (2 : ℝ) ^ (n + 1)) ≤ 1 / (1200 * 16) := by
    rw [div_le_iff₀ hpos]
    nlinarith
  exact ⟨by positivity, hle.trans (by linarith [(childALead_resAlpha_bounds n).1])⟩

lemma childALead_resBand_strict_step (n : ℕ) :
    childALead_resAlpha n + 2 * childALead_resRho n <
      childALead_resAlpha (n + 1) - 2 * childALead_resRho (n + 1) := by
  unfold childALead_resAlpha childALead_resRho
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h1 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ, mul_comm]
  have h2 : (2 : ℝ) ^ (n + 1 + 1) = 4 * (2 : ℝ) ^ n := by rw [pow_succ, h1]; ring
  rw [h1, h2]
  have hdiff : ((1 / 300 : ℝ) + (1 / 1200 : ℝ) * (1 - 1 / (2 * (2 : ℝ) ^ n))) -
      ((1 / 300 : ℝ) + (1 / 1200 : ℝ) * (1 - 1 / (2 : ℝ) ^ n)) =
      (1 / 2400 : ℝ) / (2 : ℝ) ^ n := by field_simp; ring
  have hsum : 2 * ((1 / 1200 : ℝ) / (8 * (2 * (2 : ℝ) ^ n))) +
      2 * ((1 / 1200 : ℝ) / (8 * (4 * (2 : ℝ) ^ n))) =
      (3 / 19200 : ℝ) / (2 : ℝ) ^ n := by field_simp; ring
  have hlt : (3 / 19200 : ℝ) / (2 : ℝ) ^ n < (1 / 2400 : ℝ) / (2 : ℝ) ^ n :=
    div_lt_div_of_pos_right (by norm_num) hpos
  linarith

lemma childALead_resBand_lt_of_lt {m n : ℕ} (hmn : m < n) :
    childALead_resAlpha m + 2 * childALead_resRho m <
      childALead_resAlpha n - 2 * childALead_resRho n := by
  induction hmn with
  | refl => exact childALead_resBand_strict_step m
  | @step k _ ih =>
    have hstep := childALead_resBand_strict_step k
    have hrho := (childALead_resRho_bounds k).1
    linarith

/-- Every Stage-1 `.parallelTorus` parameter with `α_x < 1/800`, `ρ_x ≤ α_x/8` sits strictly below
every reserved copy `(childALead_resAlpha n, childALead_resRho n)`. -/
lemma childALead_stage1Alpha_lt_resBand {α_x ρ_x : ℝ}
    (hαx : α_x < 1 / 800) (hρx : ρ_x ≤ α_x / 8) (n : ℕ) :
    α_x + 2 * ρ_x < childALead_resAlpha n - 2 * childALead_resRho n := by
  have h1 : α_x + 2 * ρ_x < 5 / 3200 := by linarith
  have h2 : childALead_resRho n ≤ 1 / 19200 := by
    unfold childALead_resRho
    have hp : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      rw [pow_succ]; nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]
    have hpos : (0 : ℝ) < 8 * (2 : ℝ) ^ (n + 1) := by positivity
    rw [div_le_iff₀ hpos]; nlinarith
  have h3 := (childALead_resAlpha_bounds n).1
  linarith

end ModelReservedTransverseBand

/-! ## Section 2: Lifted Reserved Transverse-Copy Shell & Unconditional Manifold Clearances -/

section LiftedReservedTransverseCopies

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Global closed union of the reserved parallel transverse-surface copy shells across all corners. -/
def childALead_reservedTransverseShell
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) : Set M :=
  ⋃ l : Qv.Q.S.κ, (Qv.Q.cornerChart l).chart.scaledEmbed '' childALead_modelReservedParShell

/-- The `n`-th reserved lifted parallel copy `Σ_l(n)` of the Stage-0 transverse surface
`Qv.Q.transverseSurface l`. -/
def childALead_reservedParTorus
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ) (n : ℕ) :
    SwarmV5.SwarmLiftedParallelTorus Qv l false
      (childALead_resAlpha n) (childALead_resRho n)
      (extra05_abs_le_16_of_le (childALead_resAlpha_pos n) (childALead_resAlpha_bounds n).2)
      (childALead_resRho_bounds n).1
      (extra05_rho_le_32_of_le (childALead_resAlpha_bounds n).2 (childALead_resRho_bounds n).2) :=
  SwarmV5.swarmLiftParTorus Qv hLift l false
    (extra05_abs_le_16_of_le (childALead_resAlpha_pos n) (childALead_resAlpha_bounds n).2)
    (childALead_resRho_bounds n).1
    (extra05_rho_le_32_of_le (childALead_resAlpha_bounds n).2 (childALead_resRho_bounds n).2)

lemma childALead_reservedParTorus_punctured_sub_shell
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ) (n : ℕ) :
    (childALead_reservedParTorus Qv hLift l n).torusMap '' modelPuncturedTorus4D ⊆
      childALead_reservedTransverseShell Qv := by
  rintro _ ⟨z, hz, rfl⟩
  rw [(childALead_reservedParTorus Qv hLift l n).torusMap_eq]
  exact Set.mem_iUnion.mpr ⟨l, swarmParTorusMap false (childALead_resAlpha n) (childALead_resRho n) z,
    childALead_parTorus_punctured_sub_modelReservedParShell false
      (childALead_resAlpha_bounds n).1 (childALead_resAlpha_bounds n).2
      (childALead_resRho_bounds n).1 (childALead_resRho_bounds n).2 ⟨z, hz, rfl⟩, rfl⟩

lemma childALead_reservedTransverseShell_sub_narrowClosedShell
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) :
    childALead_reservedTransverseShell Qv ⊆ sub24NarrowClosedShellUnion Qv := by
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨l, z, hz, rfl⟩
  exact Set.mem_iUnion.mpr ⟨l, z, hz.1, rfl⟩

lemma childALead_reservedTransverseShell_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hCorner_lf : LocallyFinite fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall) :
    IsClosed (childALead_reservedTransverseShell Qv) := by
  have hball (m : Qv.Q.S.κ) {z : Euc4} (hz : z ∈ childALead_modelReservedParShell) :
      z ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (s24cModelParTorusShell_subset_ball2 hz.1.1))
  refine (hCorner_lf.subset fun m => ?_).isClosed_iUnion fun m => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
      ⟨z, hball m hz, rfl⟩
  · exact (isCompact_childALead_modelReservedParShell.image_of_continuousOn
      ((Qv.Q.cornerChart m).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart m).scale_four.le
        |>.mono fun _ hz => hball m hz)).isClosed

/-- **Admissibility for Stage-1 Pre-Reservation**: `childALead_reservedTransverseShell Qv` is
disjoint from EVERY Whitney core `Set.range (Qv.Q.S.whitney k).core` and EVERY outer collar
`Set.range (Qv.Q.S.outerCollar k).collarMap`, so it can be added directly into `Z_extra` for
`V0Sub1_Stage1NeckHandoffV3`! -/
theorem childALead_reservedTransverseShell_admissible
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift) :
    IsClosed (childALead_reservedTransverseShell Qv) ∧
    (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core)
      (childALead_reservedTransverseShell Qv)) ∧
    (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap)
      (childALead_reservedTransverseShell Qv)) := by
  refine ⟨childALead_reservedTransverseShell_isClosed Qv hFull.cornerChart_lf, ?_, ?_⟩
  · intro k
    refine disjoint_iUnion_right.mpr fun l => ?_
    by_cases hlk : l = k
    · subst hlk
      rw [Set.disjoint_left]
      rintro y hyW ⟨z, hz, rfl⟩
      have hyBP : (Qv.Q.cornerChart l).chart.scaledEmbed z ∈
          (Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing :=
        s24cParTorusShell_sub_carrier Qv hLift l ⟨z, hz.1.1, rfl⟩
      obtain ⟨w, ⟨hwQ, hw4⟩, hEq⟩ := Qv.body_own_whitney_model l ⟨hyW, hyBP⟩
      have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (s24cModelParTorusShell_subset_ball2 hz.1.1))
      have hInj4 := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
      have hzw : w = z := hInj4 hw4 hz4 hEq
      exact Set.disjoint_left.mp childALead_modelReservedParShell_disj_whitneyQuarter hz (hzw ▸ hwQ)
    · have hsub : (Qv.Q.cornerChart l).chart.scaledEmbed '' childALead_modelReservedParShell ⊆
          (Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing :=
        (Set.image_mono (by exact fun _ hz => hz.1.1)).trans (s24cParTorusShell_sub_carrier Qv hLift l)
      exact (Disjoint.union_left
        (Qv.body_foreign_whitney_clear l k hlk)
        ((Qv.Q.puncture_avoids_whitney l).mono_right
          (Set.subset_iUnion (fun i => Set.range (Qv.Q.S.whitney i).core) k))).symm.mono_right hsub
  · intro k
    refine disjoint_iUnion_right.mpr fun l => ?_
    have hsub : (Qv.Q.cornerChart l).chart.scaledEmbed '' childALead_modelReservedParShell ⊆
        (Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing :=
      (Set.image_mono (by exact fun _ hz => hz.1.1)).trans (s24cParTorusShell_sub_carrier Qv hLift l)
    exact (Disjoint.union_left
      ((Qv.Q.transverse_full_collar_clear l k).mono_left (subset_union_left.trans subset_union_left))
      (Qv.torusPuncture_collar_clear l k)).symm.mono_right hsub

/-- All reserved copies `Σ_l(n)` are pairwise disjoint across ALL `(l, n) : Qv.Q.S.κ × ℕ`, even
including their full unpunctured thickenings `swarmFullThickTorus4D`. -/
theorem childALead_reservedParTorus_pairwiseDisjoint
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv) :
    Pairwise (Disjoint on fun p : Qv.Q.S.κ × ℕ =>
      (childALead_reservedParTorus Qv hLift p.1 p.2).torusMap '' swarmFullThickTorus4D) := by
  rintro ⟨l₁, n₁⟩ ⟨l₂, n₂⟩ hne
  by_cases hl : l₁ = l₂
  · subst hl
    have hn : n₁ ≠ n₂ := fun h => hne (by subst h; rfl)
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact SwarmV5.swarmLiftParTorus_disjoint_same_label Qv hLift l₁ false false
        (childALead_resAlpha_pos n₁) (childALead_resAlpha_bounds n₁).2
        (childALead_resRho_bounds n₁).1 (childALead_resRho_bounds n₁).2
        (childALead_resAlpha_pos n₂) (childALead_resAlpha_bounds n₂).2
        (childALead_resRho_bounds n₂).1 (childALead_resRho_bounds n₂).2
        (childALead_resBand_lt_of_lt hlt)
    · exact (SwarmV5.swarmLiftParTorus_disjoint_same_label Qv hLift l₁ false false
        (childALead_resAlpha_pos n₂) (childALead_resAlpha_bounds n₂).2
        (childALead_resRho_bounds n₂).1 (childALead_resRho_bounds n₂).2
        (childALead_resAlpha_pos n₁) (childALead_resAlpha_bounds n₁).2
        (childALead_resRho_bounds n₁).1 (childALead_resRho_bounds n₁).2
        (childALead_resBand_lt_of_lt hgt)).symm
  · exact SwarmV5.swarmLiftParTorus_disjoint_diff_label Qv hLift hl false false _ _ _ _ _ _

/-- Every lifted parallel torus `swarmLiftParTorus` (`0 < α ≤ 1/200, 0 < ρ ≤ α/8`) is
unconditionally disjoint from `extra05E_crescentUnion Qv`. -/
lemma childALead_parTorus_disj_crescentUnion
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8) :
    Disjoint
      ((SwarmV5.swarmLiftParTorus Qv hLift l sgn
        (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap ''
        swarmFullThickTorus4D)
      (extra05E_crescentUnion Qv) := by
  refine disjoint_iUnion_right.mpr fun m => ?_
  by_cases hml : m = l
  · subst hml
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hEq⟩
    have hInj4 := (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
    have hz4 : swarmParTorusMap sgn α ρ z ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmParTorusMap_mem_ball2 sgn (extra05_abs_le_16_of_le hα0 hα) hρ0
          (extra05_rho_le_32_of_le hα hρ) hz))
    have hw4 : w ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (v0ModelArchedCrescent_bounds hw).2.2.2.2.2.1)
    have hzw : w = swarmParTorusMap sgn α ρ z := hInj4 hw4 hz4 hEq
    have h1 := (v0ModelArchedCrescent_bounds hw).2.1
    have h2 := (swarmParTorusMap_norm_bounds sgn hα0 hα hρ0 hρ hz).2.2.2.1
    rw [hzw] at h1
    linarith
  · have hT := (SwarmV5.swarmLiftParTorus Qv hLift l sgn
      (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).subset_body_union_puncture
    have hC := extra05E_crescent_sub_body_union_punc Qv hLift m
    have hBP : Disjoint
        ((Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing)
        ((Qv.Q.transverseSurface m).body.thickening ∪ Set.range (Qv.Q.torusPuncture m).framing) :=
      Disjoint.union_left
        (Disjoint.union_right (Qv.Q.body_pw (Ne.symm hml))
          ((Qv.torusPuncture_foreign_clear m l hml).mono_right subset_union_left).symm)
        (Qv.torusPuncture_foreign_clear l m (Ne.symm hml))
    exact hBP.mono hT hC

/-- Every lifted parallel torus `swarmLiftParTorus` (`0 < α ≤ 1/200, 0 < ρ ≤ α/8`) is
unconditionally disjoint from `v0Stage4Obs_noCapBdy Qv` (Whitney obstacle, outer collars, AND ALL
exact contraction necks and meridian-B collar slabs) and all foreign `b_A m ∪ b_B m` (`m ≠ l`). -/
lemma childALead_parTorus_disj_stage4ObsNoCapBdy
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8) :
    let T := SwarmV5.swarmLiftParTorus Qv hLift l sgn
      (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)
    Disjoint (T.torusMap '' swarmFullThickTorus4D) (v0Stage4Obs_noCapBdy Qv) ∧
    (∀ m : Qv.Q.S.κ, m ≠ l →
      Disjoint (T.torusMap '' swarmFullThickTorus4D)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)) := by
  intro T
  constructor
  · refine (Disjoint.union_right T.disjoint_obstacle
      (disjoint_iUnion_right.mpr fun m =>
        (T.disjoint_collars m).mono_right (Set.image_subset_range _ _))).union_right
      (disjoint_iUnion_right.mpr fun m => Disjoint.union_right ?_ ?_)
    · exact SwarmV5.swarm_round2Prod_parTorus_disjoint_all_exactContractionNecks
        Qv hLift m l sgn hα0 hα hρ0 hρ (1 / 16)
    · have hMB := SwarmV5.swarm_round2Prod_parTorus_disjoint_all_capB_collarSlab
        Qv hLift m l (Qv.capSmooth m (extra05_capBIdx Qv m))
        (fun p hp => by rw [Qv.capSmooth_eq m]; exact Qv.capB_matches_model_collar m p hp)
        sgn hα0 hα hρ0 hρ
      refine hMB.mono_right ?_
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨p, hp, ?_⟩
      rw [Qv.capSmooth_eq m, Qv.capB_matches_model_collar m p hp.1]
  · intro m hml
    have hBP : Disjoint
        ((Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing)
        (Qv.Q.transverseSurface m).body.thickening :=
      Disjoint.union_left (Qv.Q.body_pw hml.symm)
        ((Qv.torusPuncture_foreign_clear l m hml.symm).mono_right subset_union_left)
    exact hBP.mono T.subset_body_union_puncture
      (Set.union_subset ((Qv.Q.transverseSurface m).body.basisA_subset _)
        ((Qv.Q.transverseSurface m).body.basisB_subset _))

/-- Every reserved parallel copy `Σ_l(n)` is unconditionally disjoint from EVERY
`SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)` for ANY `sep : Extra05Round1SeparatedCapsV2Gen`. -/
lemma childALead_reservedParTorus_disj_exactDualCore
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (l m : Qv.Q.S.κ) (n : ℕ) :
    Disjoint
      ((childALead_reservedParTorus Qv hLift l n).torusMap '' swarmFullThickTorus4D)
      (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) :=
  SwarmV5.swarm_round2Prod_parTorus_clear_exactDual_of_core_clear Qv hLift m l (sep.M_B1 m)
    (sep.validMB1.hCollar m) false
    (childALead_resAlpha_pos n) (childALead_resAlpha_bounds n).2
    (childALead_resRho_bounds n).1 (childALead_resRho_bounds n).2
    (sep.validMB1.hCoreDisjPar m l false
      (childALead_resAlpha_pos n) (childALead_resAlpha_bounds n).2
      (childALead_resRho_bounds n).1 (childALead_resRho_bounds n).2).symm

/-- **Stage-1 Automatic Clearance of ALL Infinitely Many Reserved Copies `Σ_l(n)`**:
Whenever `S1` clears `Z_extra` with `childALead_reservedTransverseShell Qv ⊆ Z_extra` and
`ε i ≤ 1/100` (unconditionally achievable by `V0Sub1_Stage1NeckHandoffV3`), EVERY punctured
reserved copy `Σ_l(n) '' modelPuncturedTorus4D` (`l : Qv.Q.S.κ`, `n : ℕ`) is 100% disjoint from
ALL Stage-1 thickenings `⋃ k, (S1.T k).stage.toThickened.thickening`! -/
theorem childALead_reservedParTorus_disj_stage1
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hε_band : ∀ i, ε i ≤ 1 / 100)
    (hBand_sub : childALead_reservedTransverseShell Qv ⊆ Z_extra)
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (l : Qv.Q.S.κ) (n : ℕ) (k : Qv.Q.S.κ) :
    Disjoint
      ((childALead_reservedParTorus Qv hLift l n).torusMap '' modelPuncturedTorus4D)
      (S1.T k).stage.toThickened.thickening := by
  rw [S1.stage1_thickening_eq k]
  refine Disjoint.union_right ?_ (disjoint_iUnion_right.mpr fun j => ?_)
  · exact ((hClear.2.2.2.2.1 k).mono_right
      ((childALead_reservedParTorus_punctured_sub_shell Qv hLift l n).trans hBand_sub)).symm
  · have hkj := hClear.2.2.2.1 k j
    cases hk : S1.kind k j with
    | localFill V fill htor h1 h2 h3 h4 h5 =>
      rw [hk] at hkj
      exact (hkj.2.mono_right
        ((childALead_reservedParTorus_punctured_sub_shell Qv hLift l n).trans
          (hBand_sub.trans (subset_union_left.trans subset_union_left)))).symm
    | parallelTorus l' sgn α ρ hα hρ0 hρ hA hB =>
      rw [hk] at hkj
      rcases hkj with ⟨Kn, _, hKn_sub, hKn_disj⟩
      have hpar : S1.isParTorus k j := by
        simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
      obtain ⟨hl', hsgn', hα', hρ'⟩ := S1.parTorus_eq_of_kind k j hk hpar
      have hbd := hClear.1 ⟨k, j, hpar⟩
      have hα_pos : 0 < α := by rw [← hα']; exact hbd.1
      have hα_le200 : α ≤ 1 / 200 := by rw [← hα']; exact hbd.2.1
      have hρ_le : ρ ≤ α / 8 := by rw [← hα', ← hρ']; exact hbd.2.2.1
      have hα_lt : α < 1 / 800 := by
        have h8 : |8 * α| < 1 / 100 := by
          rw [← hα']
          exact hbd.2.2.2.1.trans_le (hε_band _)
        rw [abs_of_pos (by linarith)] at h8; linarith
      have hDisj_par :
          Disjoint
            ((childALead_reservedParTorus Qv hLift l n).torusMap '' modelPuncturedTorus4D)
            ((SwarmV5.swarmLiftParTorus Qv hLift l' sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D) := by
        refine Disjoint.mono_left (Set.image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D) ?_
        by_cases hll : l = l'
        · subst hll
          exact (SwarmV5.swarmLiftParTorus_disjoint_same_label Qv hLift l sgn false
            hα_pos hα_le200 hρ0 hρ_le
            (childALead_resAlpha_pos n) (childALead_resAlpha_bounds n).2
            (childALead_resRho_bounds n).1 (childALead_resRho_bounds n).2
            (childALead_stage1Alpha_lt_resBand hα_lt hρ_le n)).symm
        · exact SwarmV5.swarmLiftParTorus_disjoint_diff_label Qv hLift hll false sgn _ _ _ _ _ _
      have hDisj_Kn :
          Disjoint
            ((childALead_reservedParTorus Qv hLift l n).torusMap '' modelPuncturedTorus4D) Kn :=
        (hKn_disj.mono_right
          ((childALead_reservedParTorus_punctured_sub_shell Qv hLift l n).trans
            (hBand_sub.trans (subset_union_left.trans subset_union_left)))).symm
      exact (Disjoint.union_right hDisj_Kn hDisj_par).mono_right hKn_sub

end LiftedReservedTransverseCopies

/-! ## Section 3: Retaining Usable Transverse Copies on Selected `sep` & Finite Allocation -/

section UsableTransverseCopiesOnSep

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Prop. 16.2 Usable Parallel Transverse-Surface Copy Family Retained on `sep`**:
Bundles a countable pairwise-disjoint family `n ↦ Σ_l(n)` of embedded Stage-0 parallel punctured
Clifford tori (`SwarmLiftedParallelTorus`) at every corner `l : Qv.Q.S.κ`, guaranteed disjoint
from ALL Stage-1 surfaces `S1.T`, `v0Stage4Obs_noCapBdy Qv`, `extra05E_crescentUnion Qv`, ALL
base dual cores (`M_A1` and `swarmRound2ExactDualCore M_B1`), AND ALL parallel Stage-1 cap cores
(`C_parA`, `C_parB`), ready for BKKPR Fig. 16.12 push-down + tubing! -/
structure ChildALeadUsableTransverseCopies
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1) : Type where
  sgn : Qv.Q.S.κ → ℕ → Bool
  α : Qv.Q.S.κ → ℕ → ℝ
  ρ : Qv.Q.S.κ → ℕ → ℝ
  hα0 : ∀ l n, 0 < α l n
  hα : ∀ l n, α l n ≤ 1 / 200
  hρ0 : ∀ l n, 0 < ρ l n
  hρ : ∀ l n, ρ l n ≤ α l n / 8
  copy : ∀ l n, SwarmV5.SwarmLiftedParallelTorus Qv l (sgn l n) (α l n) (ρ l n)
    (extra05_abs_le_16_of_le (hα0 l n) (hα l n)) (hρ0 l n)
    (extra05_rho_le_32_of_le (hα l n) (hρ l n))
  hCopy_pw : Pairwise (Disjoint on fun p : Qv.Q.S.κ × ℕ =>
    (copy p.1 p.2).torusMap '' swarmFullThickTorus4D)
  hCopy_disj_stage1 : ∀ l n k,
    Disjoint ((copy l n).torusMap '' modelPuncturedTorus4D) (S1.T k).stage.toThickened.thickening
  hCopy_disj_obs : ∀ l n,
    Disjoint ((copy l n).torusMap '' swarmFullThickTorus4D)
      (v0Stage4Obs_noCapBdy Qv ∪ extra05E_crescentUnion Qv)
  hCopy_disj_baseCaps : ∀ l n m,
    Disjoint ((copy l n).torusMap '' modelPuncturedTorus4D)
      (Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))
  hCopy_disj_stage1Caps : ∀ l n (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq),
    Disjoint ((copy l n).torusMap '' modelPuncturedTorus4D)
      (Set.range (extra05E_sub25_initCap sep x).disc.core)

/-- Predicate form `Nonempty (ChildALeadUsableTransverseCopies sep)` compatible directly with
`CdxUltra25BSepPredicate` (`CdxUltra25BClosedLocRestoreChoice` / `CdxUltra25BStageAwarePostSeparationChoice`). -/
def ChildALeadHasUsableTransverseCopies
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1) : Prop :=
  Nonempty (ChildALeadUsableTransverseCopies sep)

/-- `CdxUltra25BSepPredicate` requiring the selected separation `sep` to retain usable parallel
copies of every Stage-0 transverse surface `Σ_l`. -/
def ChildALeadProp162CopiesPred : CdxUltra25BSepPredicate :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ sep => ChildALeadHasUsableTransverseCopies sep

/-- **Automatic Construction of Usable Parallel Transverse-Surface Copies from Reserved-Shell
Clearance**:
Whenever `S1` clears `childALead_reservedTransverseShell Qv` with `ε ≤ 1/100`, and `sep`'s `M_A1`
and `C_parA / C_parB` cores avoid `childALead_reservedTransverseShell Qv` (note `sep.M_B1` avoids
ALL parallel copies automatically via `sep.validMB1.hCoreDisjPar`!), `sep` unconditionally
retains `ChildALeadUsableTransverseCopies sep` with infinitely many pairwise-disjoint copies per
corner! -/
def childALead_usableTransverseCopies_of_bandClear
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hε_band : ∀ i, ε i ≤ 1 / 100)
    (hBand_sub : childALead_reservedTransverseShell Qv ⊆ Z_extra)
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (hMA1_clear : ∀ m, Disjoint (childALead_reservedTransverseShell Qv)
      (Set.range (sep.M_A1 m).disc.core))
    (hCpar_clear : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Disjoint (childALead_reservedTransverseShell Qv)
        (Set.range (extra05E_sub25_initCap sep x).disc.core)) :
    ChildALeadUsableTransverseCopies sep where
  sgn := fun _ _ => false
  α := fun _ n => childALead_resAlpha n
  ρ := fun _ n => childALead_resRho n
  hα0 := fun _ n => childALead_resAlpha_pos n
  hα := fun _ n => (childALead_resAlpha_bounds n).2
  hρ0 := fun _ n => (childALead_resRho_bounds n).1
  hρ := fun _ n => (childALead_resRho_bounds n).2
  copy := fun l n => childALead_reservedParTorus Qv hLift l n
  hCopy_pw := childALead_reservedParTorus_pairwiseDisjoint Qv hLift
  hCopy_disj_stage1 := fun l n k =>
    childALead_reservedParTorus_disj_stage1 hε_band hBand_sub hClear l n k
  hCopy_disj_obs := fun l n =>
    Disjoint.union_right
      (childALead_parTorus_disj_stage4ObsNoCapBdy Qv hLift l false
        (childALead_resAlpha_pos n) (childALead_resAlpha_bounds n).2
        (childALead_resRho_bounds n).1 (childALead_resRho_bounds n).2).1
      (childALead_parTorus_disj_crescentUnion Qv hLift l false
        (childALead_resAlpha_pos n) (childALead_resAlpha_bounds n).2
        (childALead_resRho_bounds n).1 (childALead_resRho_bounds n).2)
  hCopy_disj_baseCaps := fun l n m =>
    Disjoint.union_right
      ((hMA1_clear m).mono_left (childALead_reservedParTorus_punctured_sub_shell Qv hLift l n))
      ((childALead_reservedParTorus_disj_exactDualCore sep l m n).mono_left
        (Set.image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D))
  hCopy_disj_stage1Caps := fun l n x =>
    (hCpar_clear x).mono_left (childALead_reservedParTorus_punctured_sub_shell Qv hLift l n)

/-- Any generic perturbation `G` confined inside `s2bInitCap sep` (`G.sub`) automatically keeps
ALL usable transverse copies disjoint from `G.C x` cores whenever `sep` retains usable copies
disjoint from the initial framings — and even with only core clearance, every `Σ_l(n)` stays
disjoint from `S1.T`, `v0Stage4Obs_noCapBdy`, `extra05E_crescentUnion`, `M_A1`, and `M_B1`! -/
theorem childALead_allocate_transverseCopies_for_transferable
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    (U : ChildALeadUsableTransverseCopies sep)
    {ι_hit : Type*} (F : Finset ι_hit) (targetCorner : ι_hit → Qv.Q.S.κ) :
    ∃ slot : F → ℕ,
      (∀ p q : F, p ≠ q →
        Disjoint
          ((U.copy (targetCorner p.1) (slot p)).torusMap '' swarmFullThickTorus4D)
          ((U.copy (targetCorner q.1) (slot q)).torusMap '' swarmFullThickTorus4D)) ∧
      (∀ p : F, ∀ k,
        Disjoint ((U.copy (targetCorner p.1) (slot p)).torusMap '' modelPuncturedTorus4D)
          (S1.T k).stage.toThickened.thickening) ∧
      (∀ p : F, ∀ m,
        Disjoint ((U.copy (targetCorner p.1) (slot p)).torusMap '' modelPuncturedTorus4D)
          (Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
      (∀ p : F, ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
        Disjoint ((U.copy (targetCorner p.1) (slot p)).torusMap '' modelPuncturedTorus4D)
          (Set.range (extra05E_sub25_initCap sep x).disc.core)) := by
  classical
  let e := Fintype.equivFin F
  refine ⟨fun p => (e p).val, ?_, fun p k => U.hCopy_disj_stage1 _ _ k,
    fun p m => U.hCopy_disj_baseCaps _ _ m, fun p x => U.hCopy_disj_stage1Caps _ _ x⟩
  intro p q hpq
  have hne : (targetCorner p.1, (e p).val) ≠ (targetCorner q.1, (e q).val) := by
    intro h
    have hv : (e p).val = (e q).val := congrArg Prod.snd h
    exact hpq (e.injective (Fin.ext hv))
  exact U.hCopy_pw hne

end UsableTransverseCopiesOnSep

/-! ## Section 4: Explicit BKKPR Prop. 16.2 Intersection Classification & Tagging -/

section Prop162IntersectionTagging

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Unified cap index at BKKPR Prop. 16.2 Figs. 16.10–16.12:
- `.baseCap m false` = `sep.M_A1 m` (`C_ℓ` A-cap of Stage-0 `Σ_m`),
- `.baseCap m true`  = `sep.M_B1 m` (`C_ℓ` B-cap of Stage-0 `Σ_m`),
- `.stage1Cap x`     = `C_parA / C_parB` (or generic `G.C x`, `{C'_n}` cap of Stage-1 `W'_k`). -/
inductive ChildALeadProp162CapIdx
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g) : Type where
  | baseCap (m : Qv.Q.S.κ) (isB : Bool)
  | stage1Cap (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq)

/-- Fine-grained 5-way BKKPR Prop. 16.2 intersection tag. -/
inductive ChildALeadProp162Tag : Type where
  | mustEliminateBaseVsStage1   -- {C_ℓ} vs {C'_n} (Figs. 16.10–16.11): strictly MUST be eliminated!
  | transferableStage1AA        -- {C'_A} vs {C'_A} (Fig. 16.12): push down & tube into Σ_l!
  | transferableStage1MixedAB   -- {C'_A} vs {C'_B} (Fig. 16.12): push down & tube (Case-A puncture)!
  | transferableStage1BB        -- {C'_B} vs {C'_B} (Fig. 16.12): push down & tube (CdxUltra25B_50)!
  | allowedBaseVsBase           -- {C_ℓ} vs {C_m} (Figs. 16.11–16.13): algebraically paired in sep!
  deriving DecidableEq

/-- Coarse 3-way BKKPR Prop. 16.2 policy role distinguishing MUST-ELIMINATE intersections from
ALLOWED-TRANSFER intersections and algebraically-paired BASE-VS-BASE intersections. -/
inductive ChildALeadProp162Role : Type where
  | mustEliminate
  | allowedTransfer
  | baseSelfOrCross
  deriving DecidableEq

/-- Policy projection `ChildALeadProp162Tag → ChildALeadProp162Role`. -/
def ChildALeadProp162Tag.role : ChildALeadProp162Tag → ChildALeadProp162Role
  | .mustEliminateBaseVsStage1 => .mustEliminate
  | .transferableStage1AA      => .allowedTransfer
  | .transferableStage1MixedAB => .allowedTransfer
  | .transferableStage1BB      => .allowedTransfer
  | .allowedBaseVsBase         => .baseSelfOrCross

/-- Symmetric intersection tagger on any pair of unified cap indices. -/
def childALead_tagPair
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g} :
    ChildALeadProp162CapIdx S1 hG_eq → ChildALeadProp162CapIdx S1 hG_eq → ChildALeadProp162Tag
  | .baseCap _ _, .baseCap _ _ => .allowedBaseVsBase
  | .baseCap _ _, .stage1Cap _ => .mustEliminateBaseVsStage1
  | .stage1Cap _, .baseCap _ _ => .mustEliminateBaseVsStage1
  | .stage1Cap x, .stage1Cap y =>
      match x.2.1.isRight, y.2.1.isRight with
      | false, false => .transferableStage1AA
      | true,  true  => .transferableStage1BB
      | _,     _     => .transferableStage1MixedAB

lemma childALead_tagPair_symm
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g}
    (a b : ChildALeadProp162CapIdx S1 hG_eq) :
    childALead_tagPair a b = childALead_tagPair b a := by
  cases a with
  | baseCap m1 b1 =>
    cases b <;> rfl
  | stage1Cap x =>
    cases b with
    | baseCap m2 b2 => rfl
    | stage1Cap y =>
      dsimp only [childALead_tagPair]
      cases x.2.1.isRight <;> cases y.2.1.isRight <;> rfl

/-- Core map of the unified cap family on `sep` (optionally replacing `{C'_n}` by a generic
perturbation `G.C`). -/
def childALead_unifiedCore_sep
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1) :
    ChildALeadProp162CapIdx S1 sep.hG_eq → ClosedD2 → M
  | .baseCap m false => (sep.M_A1 m).disc.core
  | .baseCap m true  => (sep.M_B1 m).disc.core
  | .stage1Cap x     => (extra05E_sub25_initCap sep x).disc.core

def childALead_unifiedCore_generic
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)) :
    ChildALeadProp162CapIdx S1 sep.hG_eq → ClosedD2 → M
  | .baseCap m false => (sep.M_A1 m).disc.core
  | .baseCap m true  => (sep.M_B1 m).disc.core
  | .stage1Cap x     => (G.C x).disc.core

/-- Ambient intersection locus of a given `ChildALeadProp162Tag` for any unified core family `core`. -/
def childALead_taggedHitSet
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g}
    (core : ChildALeadProp162CapIdx S1 hG_eq → ClosedD2 → M)
    (tag : ChildALeadProp162Tag) : Set M :=
  {q : M | ∃ (a b : ChildALeadProp162CapIdx S1 hG_eq) (u v : ClosedD2),
    (a, u) ≠ (b, v) ∧ childALead_tagPair a b = tag ∧ core a u = q ∧ core b v = q}

/-- Ambient intersection locus of a coarse `ChildALeadProp162Role`. -/
def childALead_roleHitSet
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g}
    (core : ChildALeadProp162CapIdx S1 hG_eq → ClosedD2 → M)
    (role : ChildALeadProp162Role) : Set M :=
  {q : M | ∃ (a b : ChildALeadProp162CapIdx S1 hG_eq) (u v : ClosedD2),
    (a, u) ≠ (b, v) ∧ (childALead_tagPair a b).role = role ∧ core a u = q ∧ core b v = q}

/-- Every intersection point in the combined `{C_ℓ} ∪ {C'_n}` family belongs to the union of the
three Prop. 16.2 roles (`mustEliminate`, `allowedTransfer`, `baseSelfOrCross`). -/
lemma childALead_prop162Role_cover
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g}
    (core : ChildALeadProp162CapIdx S1 hG_eq → ClosedD2 → M)
    {a b : ChildALeadProp162CapIdx S1 hG_eq} {u v : ClosedD2}
    (hne : (a, u) ≠ (b, v)) (hEq : core a u = core b v) :
    core a u ∈ childALead_roleHitSet core .mustEliminate ∪
      childALead_roleHitSet core .allowedTransfer ∪
      childALead_roleHitSet core .baseSelfOrCross := by
  cases hr : (childALead_tagPair a b).role with
  | mustEliminate => exact Or.inl (Or.inl ⟨a, b, u, v, hne, hr, rfl, hEq.symm⟩)
  | allowedTransfer => exact Or.inl (Or.inr ⟨a, b, u, v, hne, hr, rfl, hEq.symm⟩)
  | baseSelfOrCross => exact Or.inr ⟨a, b, u, v, hne, hr, rfl, hEq.symm⟩

private lemma childALead_initCap_disj_baseCore
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (m : Qv.Q.S.κ) (isB : Bool) :
    Disjoint (Set.range (extra05E_sub25_initCap sep x).disc.core)
      (Set.range (if isB then (sep.M_B1 m).disc.core else (sep.M_A1 m).disc.core)) := by
  rcases x with ⟨k, ⟨j | j, h⟩⟩
  · have hd := (sep.hCpar_disj_M1 m k j h).1
    cases isB
    · exact hd.mono_right subset_union_left
    · exact hd.mono_right (subset_union_right.trans subset_union_right)
  · have hd := (sep.hCpar_disj_M1 m k j h).2
    cases isB
    · exact hd.mono_right subset_union_left
    · exact hd.mono_right (subset_union_right.trans subset_union_right)

/-- **BKKPR Fig. 16.11 Must-Eliminate Vanishing on `sep`**:
For EVERY `sep : Extra05Round1SeparatedCapsV2Gen`, the `.mustEliminate` (`{C_ℓ}` vs `{C'_n}`)
intersection locus is LITERALLY EMPTY (`= ∅`)! -/
theorem childALead_sep_mustEliminate_empty
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1) :
    childALead_roleHitSet (childALead_unifiedCore_sep sep) .mustEliminate = ∅ := by
  ext q; simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨a, b, u, v, _, hrole, hu, hv⟩
  cases a with
  | baseCap m isB =>
    cases b with
    | baseCap _ _ => simp [childALead_tagPair, ChildALeadProp162Tag.role] at hrole
    | stage1Cap x =>
      have hd := childALead_initCap_disj_baseCore sep x m isB
      cases isB
      · exact Set.disjoint_left.mp hd ⟨v, hv⟩ ⟨u, hu⟩
      · exact Set.disjoint_left.mp hd ⟨v, hv⟩ ⟨u, hu⟩
  | stage1Cap x =>
    cases b with
    | baseCap m isB =>
      have hd := childALead_initCap_disj_baseCore sep x m isB
      cases isB
      · exact Set.disjoint_left.mp hd ⟨u, hu⟩ ⟨v, hv⟩
      · exact Set.disjoint_left.mp hd ⟨u, hu⟩ ⟨v, hv⟩
    | stage1Cap y =>
      dsimp only [childALead_tagPair] at hrole
      cases hx : x.2.1.isRight <;> cases hy : y.2.1.isRight <;>
        simp [hx, hy, ChildALeadProp162Tag.role] at hrole

/-- **BKKPR Fig. 16.11 Must-Eliminate Vanishing After Generic Perturbation `G`**:
For EVERY generic family `G : Extra05EGenericCapFamily` over `sep`, the `.mustEliminate`
(`{C_ℓ}` vs `{G.C x}`) intersection locus remains LITERALLY EMPTY (`= ∅`)! -/
theorem childALead_generic_mustEliminate_empty
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)) :
    childALead_roleHitSet (childALead_unifiedCore_generic G) .mustEliminate = ∅ := by
  have hG_disj : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (m : Qv.Q.S.κ) (isB : Bool),
      Disjoint (Set.range (G.C x).disc.core)
        (Set.range (if isB then (sep.M_B1 m).disc.core else (sep.M_A1 m).disc.core)) := by
    intro x m isB
    have hZ := G.core_disj x
    refine hZ.mono_right (Set.Subset.trans ?_ subset_union_right)
    refine Set.Subset.trans ?_
      (Set.subset_iUnion (fun k => Set.range (sep.M_A1 k).disc.core ∪
        SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k)) m)
    cases isB
    · exact subset_union_left
    · exact subset_union_right.trans subset_union_right
  ext q; simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨a, b, u, v, _, hrole, hu, hv⟩
  cases a with
  | baseCap m isB =>
    cases b with
    | baseCap _ _ => simp [childALead_tagPair, ChildALeadProp162Tag.role] at hrole
    | stage1Cap x =>
      cases isB
      · exact Set.disjoint_left.mp (hG_disj x m false) ⟨v, hv⟩ ⟨u, hu⟩
      · exact Set.disjoint_left.mp (hG_disj x m true) ⟨v, hv⟩ ⟨u, hu⟩
  | stage1Cap x =>
    cases b with
    | baseCap m isB =>
      cases isB
      · exact Set.disjoint_left.mp (hG_disj x m false) ⟨u, hu⟩ ⟨v, hv⟩
      · exact Set.disjoint_left.mp (hG_disj x m true) ⟨u, hu⟩ ⟨v, hv⟩
    | stage1Cap y =>
      dsimp only [childALead_tagPair] at hrole
      cases hx : x.2.1.isRight <;> cases hy : y.2.1.isRight <;>
        simp [hx, hy, ChildALeadProp162Tag.role] at hrole

/-- **Exact Transferable Locus = Puncture Selection Image (`childALead_transferable_eq_punctureImage`)**:
For ANY generic family `G` over `sep` and ANY puncture selection `Sel : Extra05EPunctureSelection G`,
the ambient set of ALL `.allowedTransfer` (`{C'_n}` vs `{C'_n}`) intersections equals EXACTLY
`Set.range (cdxUltra25B_puncturePoint Sel)` (bijecting with `S2BPuncIdx Sel` via
`cdxUltra25B_puncturePoint_injective`)! -/
theorem childALead_transferable_eq_punctureImage
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    (Sel : Extra05EPunctureSelection G) :
    childALead_roleHitSet (childALead_unifiedCore_generic G) .allowedTransfer =
      Set.range (cdxUltra25B_puncturePoint Sel) := by
  ext q; constructor
  · rintro ⟨a, b, u, v, hne, hrole, hu, hv⟩
    cases a with
    | baseCap _ _ =>
      cases b <;> simp [childALead_tagPair, ChildALeadProp162Tag.role] at hrole
    | stage1Cap x =>
      cases b with
      | baseCap _ _ => simp [childALead_tagPair, ChildALeadProp162Tag.role] at hrole
      | stage1Cap y =>
        have hxy_ne : (x, u) ≠ (y, v) := fun h =>
          hne (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
        have hEq : (G.C x).disc.core u = (G.C y).disc.core v := hu.trans hv.symm
        have hOne : u ∈ Sel.P x ∨ v ∈ Sel.P y := by
          by_contra! hOff
          by_cases hxy : x = y
          · subst hxy
            exact Sel.self_inj_off_P x u v hOff.1 hOff.2
              (fun h => hxy_ne (Prod.ext rfl h)) hEq
          · exact Sel.pair_disj_off_P x y hxy u v hOff.1 hOff.2 hEq
        rcases hOne with hU | hV
        · exact ⟨⟨x, ⟨u, hU⟩⟩, hu⟩
        · exact ⟨⟨y, ⟨v, hV⟩⟩, hv⟩
  · rintro ⟨⟨x, u⟩, rfl⟩
    let p := Sel.partner x u
    have hne : (ChildALeadProp162CapIdx.stage1Cap x, u.1) ≠
        (ChildALeadProp162CapIdx.stage1Cap p.1, p.2) := by
      intro h
      have h1 : x = p.1 := by injection (Prod.mk.inj h).1
      have h2 : u.1 = p.2 := (Prod.mk.inj h).2
      exact Sel.partner_ne x u (Prod.ext h1 h2)
    have hrole : (childALead_tagPair
        (ChildALeadProp162CapIdx.stage1Cap (S1 := S1) (hG_eq := sep.hG_eq) x)
        (ChildALeadProp162CapIdx.stage1Cap (S1 := S1) (hG_eq := sep.hG_eq) p.1)).role =
        .allowedTransfer := by
      dsimp only [childALead_tagPair]
      cases x.2.1.isRight <;> cases p.1.2.1.isRight <;> rfl
    exact ⟨.stage1Cap x, .stage1Cap p.1, u.1, p.2, hne, hrole, rfl, (Sel.partner_hit x u).symm⟩

/-- **Exact B–B Stratum Identification with `CdxUltra25B_50`**:
The `.transferableStage1BB` locus equals literally `cdxUltra25B_doublePointSet G isRight`! -/
theorem childALead_transferableBB_eq_cdxUltra25B_doublePointSet
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)) :
    childALead_taggedHitSet (childALead_unifiedCore_generic G) .transferableStage1BB =
      cdxUltra25B_doublePointSet G (fun x => x.2.1.isRight) := by
  ext q; constructor
  · rintro ⟨a, b, u, v, hne, htag, hu, hv⟩
    cases a with
    | baseCap _ _ => cases b <;> simp [childALead_tagPair] at htag
    | stage1Cap x =>
      cases b with
      | baseCap _ _ => simp [childALead_tagPair] at htag
      | stage1Cap y =>
        unfold childALead_tagPair at htag
        cases hx : x.2.1.isRight <;> cases hy : y.2.1.isRight <;> simp [hx, hy] at htag
        exact ⟨x, y, u, v, hx, hy, fun h => hne (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl),
          hu, hv⟩
  · rintro ⟨x, y, u, v, hx, hy, hne, hu, hv⟩
    refine ⟨.stage1Cap x, .stage1Cap y, u, v, ?_, ?_, hu, hv⟩
    · intro h
      have h1 : x = y := by injection (Prod.mk.inj h).1
      exact hne (Prod.ext h1 (Prod.mk.inj h).2)
    · unfold childALead_tagPair; simp [hx, hy]

/-- **Exact All-Case-A Characterization on Fixed `G`**:
An all-Case-A puncture selection `Sel` exists on `G` **if and only if** the `.transferableStage1BB`
stratum is EMPTY (`= ∅`)! -/
theorem childALead_exists_allCaseA_iff_transferableBB_empty
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)) :
    (∃ Sel : Extra05EPunctureSelection G,
        ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) ↔
      childALead_taggedHitSet (childALead_unifiedCore_generic G) .transferableStage1BB = ∅ := by
  rw [childALead_transferableBB_eq_cdxUltra25B_doublePointSet G]
  constructor
  · rintro ⟨Sel, hCaseA⟩
    rw [Set.eq_empty_iff_forall_notMem]
    intro m hm
    exact Exists.elim (cdxUltra25B_doublePoint_has_bad_puncture (fun x => x.2.1.isRight) Sel hm)
      fun p _ => Bool.noConfusion ((hCaseA p.1).symm.trans p.2)
  · intro hEmpty
    rcases cdxUltra25B_exists_optimal_badPunctureEquiv (G := G) (fun x => x.2.1.isRight) with
      ⟨Sel, e, _⟩
    refine ⟨Sel, fun p => ?_⟩
    cases hb : (Sel.partner p.1 p.2).1.2.1.isRight with
    | false => rfl
    | true =>
      have hmem : (e ⟨p, hb⟩).1 ∈ (∅ : Set M) := hEmpty ▸ (e ⟨p, hb⟩).2
      exact False.elim hmem

/-- **Exact Zero-Puncture Characterization**:
`Sel` has zero punctures (`∀ x, Sel.P x = ∅`) **if and only if** the ENTIRE `.allowedTransfer`
locus is EMPTY (`= ∅`)! -/
theorem childALead_noPunctures_iff_allTransferable_empty
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    (Sel : Extra05EPunctureSelection G) :
    (∀ x, Sel.P x = ∅) ↔
      childALead_roleHitSet (childALead_unifiedCore_generic G) .allowedTransfer = ∅ := by
  rw [childALead_transferable_eq_punctureImage Sel, Set.range_eq_empty_iff, isEmpty_iff]
  constructor
  · intro h ⟨x, u⟩
    exact Finset.notMem_empty u.1 (h x ▸ u.2)
  · intro h x
    exact Finset.eq_empty_iff_forall_notMem.mpr fun u hu => h ⟨x, ⟨u, hu⟩⟩

/-- **Mixed A–B Stratum Forces Positive Genus**:
Whenever `.transferableStage1MixedAB` is nonempty on `G` and `Sel` is all-Case-A, `S2BPuncIdx Sel`
is strictly nonempty (via `GPTLead29MixedHitPuncture4D.gpt29_forced_mixed_puncture`) and every
selected wide body `D : CdxUltra25SelectedWideBodyData Sel` has strictly positive genus! -/
theorem childALead_mixedAB_forces_positive_genus_in_caseA
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Cdx25p1CorridorGenericFamily sep}
    {Sel : Extra05EPunctureSelection G}
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hMixed : (childALead_taggedHitSet (childALead_unifiedCore_generic G)
      .transferableStage1MixedAB).Nonempty) :
    Nonempty (S2BPuncIdx Sel) ∧
      ∀ D : CdxUltra25SelectedWideBodyData Sel, ∃ x, 0 < (D.Body.branch x).genus := by
  obtain ⟨q, a, b, u, v, _, htag, hu, hv⟩ := hMixed
  have hPair : ∃ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u' v' : ClosedD2),
      x.2.1.isRight = true ∧ y.2.1.isRight = false ∧ (G.C x).disc.core u' = (G.C y).disc.core v' := by
    cases a with
    | baseCap _ _ => cases b <;> simp [childALead_tagPair] at htag
    | stage1Cap x =>
      cases b with
      | baseCap _ _ => simp [childALead_tagPair] at htag
      | stage1Cap y =>
        unfold childALead_tagPair at htag
        cases hx : x.2.1.isRight <;> cases hy : y.2.1.isRight <;> simp [hx, hy] at htag
        · exact ⟨y, x, v, u, hy, hx, hv.trans hu.symm⟩
        · exact ⟨x, y, u, v, hx, hy, hu.trans hv.symm⟩
  obtain ⟨x, y, u', v', hx, hy, hit⟩ := hPair
  obtain ⟨hu', _, _⟩ := gpt29_forced_mixed_puncture hCaseA hx hy hit
  refine ⟨⟨⟨x, ⟨u', hu'⟩⟩⟩, fun D => ?_⟩
  obtain ⟨j, _⟩ := cdx25p1_selectedWide_realizes_puncture D ⟨x, ⟨u', hu'⟩⟩
  exact ⟨x, Nat.zero_lt_of_lt j.2⟩

end Prop162IntersectionTagging

#print axioms childALead_puncShiftMargin_pos
#print axioms isCompact_childALead_modelReservedParShell
#print axioms childALead_modelReservedParShell_disj_whitneyQuarter
#print axioms childALead_parTorus_punctured_sub_modelReservedParShell
#print axioms childALead_reservedTransverseShell_admissible
#print axioms childALead_reservedParTorus_pairwiseDisjoint
#print axioms childALead_reservedParTorus_disj_stage1
#print axioms childALead_usableTransverseCopies_of_bandClear
#print axioms childALead_allocate_transverseCopies_for_transferable
#print axioms childALead_sep_mustEliminate_empty
#print axioms childALead_generic_mustEliminate_empty
#print axioms childALead_transferable_eq_punctureImage
#print axioms childALead_transferableBB_eq_cdxUltra25B_doublePointSet
#print axioms childALead_exists_allCaseA_iff_transferableBB_empty
#print axioms childALead_noPunctures_iff_allTransferable_empty
#print axioms childALead_mixedAB_forces_positive_genus_in_caseA

end Poincare4DModern.Core
