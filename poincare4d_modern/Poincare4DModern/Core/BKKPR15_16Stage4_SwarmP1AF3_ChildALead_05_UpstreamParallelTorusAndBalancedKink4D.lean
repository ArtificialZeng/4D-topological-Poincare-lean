import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildALead_04_UpstreamPositiveGenusAudit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_67B_Stage1CentralKinkRoom4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_67C_ConcreteExactSepOrGuardHit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_06C3_CloseSub24NoPar4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_70C_NativeCapKink4D

/-!
# Frontier #3 `Sub2.5` `ChildA` Lead — Module 05: Zero-Hypothesis `.parallelTorus` Upstream & Balanced-2-Kink `Cdx25P1_52` Validation
(`BKKPR15_16Stage4_SwarmP1AF3_ChildALead_05_UpstreamParallelTorusAndBalancedKink4D`)

Directly resolves the two remaining positive-genus upstream targets from **Msg 32 (`GPT32-JOINT`)**
and **Msg 33 §2 (`GPT33-SAME-D-EXIT`)** with strict provenance separation:

1. **Section 1 — Central Normal-Fiber Thinning (`childALead05_whitney_to_smoothCap_thin`)**:
   - Upgrades any prepared Whitney disc `Qv.Q.S.whitney k₀` to a literal `SmoothCap4D (Qv.Q.S.b_W k₀)`
     by smoothly thinning only the inner normal fiber `{‖u‖ ≤ Qv.Q.bandStart k₀}` while keeping the
     core map `discCoreMap4D` identically unchanged and keeping the full framing unchanged on
     `{b_mid ≤ ‖u‖}` (for any `Qv.Q.bandStart k₀ < b_mid`).

2. **Section 2 — Zero-Hypothesis Whitney-Core 2-Kink & Forced `.parallelTorus` Upstream on `a4WitnessDETInput`**:
   - `childALead_05_whitney_kink_preserves_v5_and_extraFull`: on ANY prepared `(Qv, hLift, hFull)`
     and ANY `k₀ : Qv.Q.S.κ`, uses `cdxUltra25_exists_central_kink_room Qv k₀` +
     `exists_cap_insert_balanced_2kink_4d` to insert a balanced local 2-kink directly into the
     **Whitney core** `(Qv.Q.S.whitney k₀).core` inside `{bandStart k₀ < ‖u‖ < 1/2}`, preserving ALL
     fields of `P1APreparedStage3Output_v5 η P`, `SwarmCliffordModelLiftEq_v5 Qv'`, AND
     `SwarmP1AStage3ExtraFull η P Qv' hLift'`, while creating a genuine Whitney-core self-collision
     `a ≠ b ∧ (Qv'.Q.S.whitney k₀).core a = (Qv'.Q.S.whitney k₀).core b`.
   - `childALead_05_upstream_a4_actual_parallelTorus_and_noPar_sep`: **ZERO-HYPOTHESIS** theorem on
     `a4WitnessDETInput` (sharing `CdxUltra25_PositiveJointUpstream4D` L25) constructing legal
     `(Qv', hLift', outCaps', probe', ε', S1')` with `V0Stage1ClearV3_ClosedLoc`, an **ACTUAL**
     `.parallelTorus` branch `S1'.isParTorus k₀ j₀` (forced via
     `cdxUltra25_positiveJoint_stage1_collision_forces_parallel` from the genuine Whitney-core
     collision, NOT from `F'`!), AND `Nonempty (Extra05Round1SeparatedCapsV2_NoPar η_fill Qv' hLift' outCaps' S1')`.
   - `childALead_05_upstream_a4_actual_parallelTorus_exactSep_or_guardHit`: **ZERO-HYPOTHESIS**
     upgrade of `CdxUltra25_67C_ConcreteExactSepOrGuardHit4D` onto that colliding `Qv'`, so BOTH
     branches carry an **ACTUAL** `S1'.isParTorus k₀ j₀` (eliminating vacuous `¬ S1.isParTorus` in
     the exact-separator branch!).

3. **Section 3 — All-Case-A Balanced-2-Kink Puncture Derivation & Direct `Cdx25P1_52` Validation**:
   - `childALead_05_no_BB_hits_of_caseA_selection`: any all-Case-A `(G, Sel, hCaseA)` forces zero
     B–B hits (neither B–B cross-hits nor B self-hits).
   - `childALead_05_caseA_select_of_no_BB_hits`: every generic cap family `G` with zero B–B hits
     admits an all-Case-A puncture selection `Sel : Extra05EPunctureSelection G`
     (`∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false`) via an A-before-B strict
     total order.
   - `childALead_05_kink_branchA_of_no_BB_hits_fires_cdx25p1_52` &
     `childALead_05_kink_branchA_of_caseA_fires_cdx25p1_52`: on ANY `ClosedLoc` `(Qv, hLift, hFull,
     outCaps, probe, ε, S1, sep)` with `S1.isParTorus k j` and ANY B–B-hit-free `G` (in particular,
     ANY all-Case-A `(G, Sel, hCaseA)`, even with `Sel.P = ∅`!), inserts a balanced 2-kink on the
     A-branch `x_A` respecting the **REAL nonempty `s2bZcore sep`**, builds `(G', Sel', hCaseA')`
     with a **DERIVED** actual puncture `p : S2BPuncIdx Sel'` (`p.1 = x_A`, no externally postulated
     `p`!), and feeds `p` directly into compiled
     `Cdx25P1_52.cdx25p1_positive_actual_childA_and_meridian_endpoints` to validate the full
     `(D, j, CA, 0 < (D.B.branch p.1).g, PathSpec, OutCor, coreEntry, Sph, A, Cdx25BWideExitReady)`
     payload on that identical selected wide body `D`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-! ## Section 1: Central Normal-Fiber Thinning (`SmoothCap4D (Qv.Q.S.b_W k₀)`) -/

section WhitneySmoothCapThin

private lemma childALead05_euc2ProdToEuc4_dist_zero (u v : Euc 2) :
    dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (u, 0)) = ‖v‖ := by
  rw [dist_eq_norm]
  have hsq : ‖euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, 0)‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp [euc2ProdToEuc4]
  nlinarith [norm_nonneg (euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, 0)), norm_nonneg v]

private lemma childALead05_bW_subset_outerCollarClosedHalf
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k₀ : Qv.Q.S.κ) :
    Set.range (Qv.Q.S.b_W k₀).map ⊆
      (Qv.Q.S.outerCollar k₀).collarMap '' outerCollarClosedHalf := by
  rintro _ ⟨q, rfl⟩
  let p_col : outerCollarAnnulus :=
    ⟨(⟨(1 / 2 : ℝ) • (q.1.1 : Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
          mem_sphere_zero_iff_norm.mp q.2]; norm_num⟩, q.1.2), by
      change (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℝ) • (q.1.1 : Euc 2)‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp q.2]
      norm_num⟩
  refine ⟨p_col, ?_, (Qv.Q.S.outerCollar k₀).seam_eq q⟩
  change (1 / 2 : ℝ) ≤ ‖(1 / 2 : ℝ) • (q.1.1 : Euc 2)‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp q.2]
  norm_num

/-- Smoothly thins the normal fiber of `Qv.Q.S.whitney k₀` inside `{‖u‖ ≤ Qv.Q.bandStart k₀}` while
keeping the core map `discCoreMap4D` identically fixed and keeping the full framing fixed on
`{b_mid ≤ ‖u‖}`, producing a genuine `SmoothCap4D (Qv.Q.S.b_W k₀)`. -/
private lemma childALead05_whitney_to_smoothCap_thin
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k₀ : Qv.Q.S.κ)
    {b_mid : ℝ} (hb_gt : Qv.Q.bandStart k₀ < b_mid) (hb_lt : b_mid < 1) :
    ∃ W_thin : SmoothCap4D (Qv.Q.S.b_W k₀),
      W_thin.disc.core = (Qv.Q.S.whitney k₀).core ∧
      discCoreMap4D W_thin.disc = discCoreMap4D (Qv.Q.S.whitney k₀) ∧
      (∀ p : StandardHandle, b_mid ≤ ‖(p.1 : Euc 2)‖ →
        W_thin.disc.framing p = (Qv.Q.S.whitney k₀).framing p) ∧
      Set.range W_thin.disc.framing ⊆ Set.range (Qv.Q.S.whitney k₀).framing := by
  let W := Qv.Q.S.whitney k₀
  let K_bdy : Set M := Set.range (Qv.Q.S.b_W k₀).map
  have hKbdy_sub : K_bdy ⊆ (Qv.Q.S.outerCollar k₀).collarMap '' outerCollarClosedHalf :=
    childALead05_bW_subset_outerCollarClosedHalf Qv k₀
  have hcpt_D2 : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hcpt_att : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp
      (isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  have hKbdy_cl : IsClosed K_bdy :=
    (isCompact_range (Qv.Q.S.b_W k₀).isEmbedding.continuous).isClosed
  let O : Set Euc4 := W.extMap ⁻¹' K_bdyᶜ
  have hO_open : IsOpen O := hKbdy_cl.isOpen_compl.preimage W.contMDiff_extMap.continuous
  let A : Set Euc4 := (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) ''
    Metric.closedBall (0 : Euc 2) (Qv.Q.bandStart k₀)
  have hA_cpt : IsCompact A :=
    (isCompact_closedBall (0 : Euc 2) (Qv.Q.bandStart k₀)).image
      (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))
  have hA_sub : A ⊆ O := by
    rintro _ ⟨u, hu, rfl⟩
    have hu_le : ‖u‖ ≤ Qv.Q.bandStart k₀ := mem_closedBall_zero_iff.mp hu
    have hu_lt1 : ‖u‖ < 1 := hu_le.trans_lt ((Qv.Q.bandStart_lt_half k₀).trans (by norm_num))
    let uD : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu_lt1.le⟩
    change W.extMap (handleToEuc4 (uD, ⟨0, mem_closedBall_self zero_le_one⟩)) ∉ K_bdy
    rw [W.extMap_eq (uD, ⟨0, mem_closedBall_self zero_le_one⟩)]
    exact fun h => Qv.Q.central_core_clear k₀ uD hu_lt1 (hKbdy_sub h)
  obtain ⟨ε₀, hε₀, hThick⟩ := hA_cpt.exists_thickening_subset_open hO_open hA_sub
  let δ_n : ℝ := min (ε₀ / 2) 1
  have hδn_pos : 0 < δ_n := lt_min (half_pos hε₀) one_pos
  have hδn_le1 : δ_n ≤ 1 := min_le_right _ _
  have hδn_lt : δ_n < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  let b0 : ℝ := Qv.Q.bandStart k₀
  have hb0_pos : 0 < b0 := Qv.Q.bandStart_pos k₀
  have hden_pos : 0 < b_mid ^ 2 - b0 ^ 2 := by nlinarith
  let χ : Euc 2 → ℝ := fun u =>
    δ_n + (1 - δ_n) * Real.smoothTransition ((‖u‖ ^ 2 - b0 ^ 2) / (b_mid ^ 2 - b0 ^ 2))
  have hχ_cd : ContDiff ℝ ∞ χ := by
    have hsq : ContDiff ℝ ∞ (fun u : Euc 2 => ‖u‖ ^ 2) := by
      have heq : (fun u : Euc 2 => ‖u‖ ^ 2) = fun u => u 0 ^ 2 + u 1 ^ 2 := by
        funext u; rw [euc2_norm_sq_expand]
      rw [heq]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
    exact contDiff_const.add (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp ((hsq.sub contDiff_const).div_const _)))
  have hχ_bounds : ∀ u : Euc 2, δ_n ≤ χ u ∧ χ u ≤ 1 := fun u => by
    dsimp only [χ]
    have h0 := Real.smoothTransition.nonneg ((‖u‖ ^ 2 - b0 ^ 2) / (b_mid ^ 2 - b0 ^ 2))
    have h1 := Real.smoothTransition.le_one ((‖u‖ ^ 2 - b0 ^ 2) / (b_mid ^ 2 - b0 ^ 2))
    constructor <;> nlinarith
  have hχ_in : ∀ u : Euc 2, ‖u‖ ≤ b0 → χ u = δ_n := fun u hu => by
    dsimp only [χ]
    have hle : (‖u‖ ^ 2 - b0 ^ 2) / (b_mid ^ 2 - b0 ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg u]) hden_pos.le
    rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero, add_zero]
  have hχ_out : ∀ u : Euc 2, b_mid ≤ ‖u‖ → χ u = 1 := fun u hu => by
    dsimp only [χ]
    have hge : 1 ≤ (‖u‖ ^ 2 - b0 ^ 2) / (b_mid ^ 2 - b0 ^ 2) := by
      rw [one_le_div hden_pos]; nlinarith [norm_nonneg u]
    rw [Real.smoothTransition.one_of_one_le hge]; ring
  let S_thin : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, χ (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).2)
  have hS_cd : ContDiff ℝ ∞ S_thin :=
    euc2ProdToEuc4CLM.contDiff.comp
      (euc4FstCLM.contDiff.prodMk ((hχ_cd.comp euc4FstCLM.contDiff).smul euc4SndCLM.contDiff))
  have hS_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ S_thin z) := fun z => by
    let u := (euc4ToEuc2Prod z).1
    let w := (euc4ToEuc2Prod z).2
    have h1 : HasFDerivAt (fun x : Euc4 => (euc4ToEuc2Prod x).1) euc4FstCLM z := euc4FstCLM.hasFDerivAt
    have hχd : HasFDerivAt (χ ∘ fun x : Euc4 => (euc4ToEuc2Prod x).1)
        ((fderiv ℝ χ u).comp euc4FstCLM) z :=
      (hχ_cd.differentiable (by simp) u).hasFDerivAt.comp z h1
    have h2 := hχd.smul euc4SndCLM.hasFDerivAt
    have hfd := (euc2ProdToEuc4CLM.hasFDerivAt.comp z (h1.prodMk h2)).fderiv
    have hS_eq : S_thin = euc2ProdToEuc4CLM ∘
        fun x : Euc4 => ((euc4ToEuc2Prod x).1,
          ((χ ∘ fun y => (euc4ToEuc2Prod y).1) • (euc4SndCLM : Euc4 → Euc 2)) x) := rfl
    have hinj : Function.Injective (fderiv ℝ S_thin z) := fun v₁ v₂ hv => by
      rw [hS_eq, hfd] at hv
      have hpr : (euc4FstCLM v₁,
            ((χ u • euc4SndCLM + ((fderiv ℝ χ u).comp euc4FstCLM).smulRight w) v₁)) =
          (euc4FstCLM v₂,
            ((χ u • euc4SndCLM + ((fderiv ℝ χ u).comp euc4FstCLM).smulRight w) v₂)) :=
        euc4ProdCLE.symm.injective hv
      have hf1 : (euc4ToEuc2Prod v₁).1 = (euc4ToEuc2Prod v₂).1 := (Prod.mk.inj hpr).1
      have hf2 := (Prod.mk.inj hpr).2
      simp only [add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, smul_apply] at hf2
      have hχ12 : (fderiv ℝ χ u) (euc4FstCLM v₁) = (fderiv ℝ χ u) (euc4FstCLM v₂) :=
        congrArg (fderiv ℝ χ u) hf1
      rw [hχ12] at hf2
      have hsm : χ u • euc4SndCLM v₁ = χ u • euc4SndCLM v₂ := add_right_cancel hf2
      have hpos : 0 < χ u := lt_of_lt_of_le hδn_pos (hχ_bounds u).1
      have hs12 : (euc4ToEuc2Prod v₁).2 = (euc4ToEuc2Prod v₂).2 :=
        smul_right_injective (Euc 2) hpos.ne' hsm
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod v₁, ← euc2ProdToEuc4_euc4ToEuc2Prod v₂]
      exact congrArg euc2ProdToEuc4 (Prod.ext hf1 hs12)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let sh (p : StandardHandle) : StandardHandle :=
    (p.1, ⟨χ p.1.1 • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (hδn_pos.le.trans (hχ_bounds p.1.1).1)]
      have h2 := mem_closedBall_zero_iff.mp p.2.2
      nlinarith [(hχ_bounds p.1.1).2, norm_nonneg (p.2 : Euc 2)])⟩)
  have hS_handle (p : StandardHandle) : S_thin (handleToEuc4 p) = handleToEuc4 (sh p) := by
    dsimp only [S_thin, handleToEuc4, sh]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  let f_ext : Euc4 → M := W.extMap ∘ S_thin
  have hf_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f_ext :=
    W.contMDiff_extMap.comp hS_cd.contMDiff
  have hhandle_cont : Continuous handleToEuc4 :=
    continuous_euc2ProdToEuc4.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have hhandle_inj : Function.Injective handleToEuc4 := fun p q hEq => by
    have hpr : ((p.1 : Euc 2), (p.2 : Euc 2)) = ((q.1 : Euc 2), (q.2 : Euc 2)) := by
      have h := congrArg euc4ToEuc2Prod hEq
      simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hpr)) (Subtype.ext (congrArg Prod.snd hpr))
  let f_frame : C(StandardHandle, M) :=
    ⟨fun p => W.framing (sh p),
      by
        have hEq : (fun p : StandardHandle => W.framing (sh p)) =
            fun p => f_ext (handleToEuc4 p) := funext fun p => by
          change W.framing (sh p) = W.extMap (S_thin (handleToEuc4 p))
          rw [hS_handle, W.extMap_eq]
        rw [hEq]
        exact hf_cd.continuous.comp hhandle_cont⟩
  have hbij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (f_ext (handleToEuc4 p)) ∘ f_ext) (handleToEuc4 p)) := fun p => by
    let z := handleToEuc4 p
    let c := chartAt Euc4 (W.extMap (S_thin z))
    have hdiff_W : DifferentiableAt ℝ (c ∘ W.extMap) (S_thin z) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source _ _))).comp (S_thin z)
          W.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hdiff_S : DifferentiableAt ℝ S_thin z := hS_cd.differentiable (by simp) z
    have hcomp : fderiv ℝ (c ∘ (W.extMap ∘ S_thin)) z =
        (fderiv ℝ (c ∘ W.extMap) (S_thin z)).comp (fderiv ℝ S_thin z) :=
      fderiv_comp z hdiff_W hdiff_S
    change Function.Bijective (fderiv ℝ (c ∘ (W.extMap ∘ S_thin)) z)
    rw [hcomp]
    have hW_bij : Function.Bijective (fderiv ℝ (c ∘ W.extMap) (S_thin z)) := by
      have hz' : S_thin z = handleToEuc4 (sh p) := hS_handle p
      change Function.Bijective
        (fderiv ℝ (chartAt Euc4 (W.extMap (S_thin z)) ∘ W.extMap) (S_thin z))
      rw [hz']
      exact Qv.Q.S.whitney_bij_fderiv k₀ (sh p)
    exact hW_bij.comp (hS_bij z)
  let disc_thin : CInfFramedDisc (Qv.Q.S.b_W k₀) := {
    framing := f_frame
    locally_injective := fun p => by
      obtain ⟨t, ht_pos, hInj⟩ := locally_injective_of_bijective_fderiv_4D hf_cd.contMDiffAt (hbij p)
      refine ⟨handleToEuc4 ⁻¹' Metric.ball (handleToEuc4 p) t,
        (isOpen_ball.preimage hhandle_cont).mem_nhds (Metric.mem_ball_self ht_pos), ?_⟩
      intro a ha b hb hEq
      have hEq_ext : f_ext (handleToEuc4 a) = f_ext (handleToEuc4 b) := by
        change W.extMap (S_thin (handleToEuc4 a)) = W.extMap (S_thin (handleToEuc4 b))
        rw [hS_handle, hS_handle, W.extMap_eq, W.extMap_eq]; exact hEq
      exact hhandle_inj (hInj ha hb hEq_ext)
    agrees_boundary := fun p => by
      have hp1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
      have hsh : sh p.1 = p.1 := by
        refine Prod.ext rfl (Subtype.ext ?_)
        change χ p.1.1 • p.1.2.1 = p.1.2.1
        rw [hχ_out p.1.1 (by linarith), one_smul]
      change W.framing (sh p.1) = (Qv.Q.S.b_W k₀).map p
      rw [hsh]
      exact W.agrees_boundary p
    disjoint_K := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, rfl⟩ hxK
      exact Set.disjoint_left.mp W.disjoint_K ⟨sh p, rfl⟩ hxK
    extMap := f_ext
    contMDiff_extMap := hf_cd
    extMap_eq := fun p => by
      change W.extMap (S_thin (handleToEuc4 p)) = W.framing (sh p)
      rw [hS_handle, W.extMap_eq]
  }
  have hopen_disj : Disjoint (disc_thin.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      K_bdy := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hxB
    have hp_lt1 : ‖(p.1 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hp
    by_cases hle : ‖(p.1 : Euc 2)‖ ≤ b0
    · have hχp : χ p.1.1 = δ_n := hχ_in p.1.1 hle
      have hdist : dist (handleToEuc4 (sh p)) (euc2ProdToEuc4 (p.1.1, 0)) < ε₀ := by
        change dist (euc2ProdToEuc4 (p.1.1, χ p.1.1 • p.2.1)) (euc2ProdToEuc4 (p.1.1, 0)) < ε₀
        rw [childALead05_euc2ProdToEuc4_dist_zero, hχp, norm_smul,
          Real.norm_of_nonneg hδn_pos.le]
        have h2 : ‖(p.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
        nlinarith [norm_nonneg (p.2 : Euc 2)]
      have hmemTh : handleToEuc4 (sh p) ∈ Metric.thickening ε₀ A :=
        Metric.mem_thickening_iff.mpr
          ⟨euc2ProdToEuc4 (p.1.1, 0), ⟨p.1.1, mem_closedBall_zero_iff.mpr hle, rfl⟩, hdist⟩
      have hO : handleToEuc4 (sh p) ∈ O := hThick hmemTh
      change W.extMap (handleToEuc4 (sh p)) ∉ K_bdy at hO
      rw [W.extMap_eq] at hO
      exact hO hxB
    · have hge : b0 ≤ ‖(p.1 : Euc 2)‖ := le_of_not_ge hle
      exact Qv.Q.band_own_clear k₀ (sh p) hge hp_lt1 (hKbdy_sub hxB)
  refine ⟨{ disc := disc_thin, bij_fderiv := hbij, open_disj_bdy := hopen_disj }, ?_, ?_, ?_, ?_⟩
  · ext u
    change W.framing (sh (u, ⟨0, mem_closedBall_self zero_le_one⟩)) = W.core u
    have hsh0 : sh (u, ⟨0, mem_closedBall_self zero_le_one⟩) =
        (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      refine Prod.ext rfl (Subtype.ext ?_); change χ u.1 • (0 : Euc 2) = 0; simp
    rw [hsh0]; rfl
  · funext u
    change W.extMap (S_thin (euc2ProdToEuc4 (u, 0))) = W.extMap (euc2ProdToEuc4 (u, 0))
    have hS0 : S_thin (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
      dsimp only [S_thin]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
    rw [hS0]
  · intro p hp
    have hsh : sh p = p := by
      refine Prod.ext rfl (Subtype.ext ?_)
      change χ p.1.1 • p.2.1 = p.2.1
      rw [hχ_out p.1.1 hp, one_smul]
    change W.framing (sh p) = W.framing p
    rw [hsh]
  · rintro _ ⟨p, rfl⟩
    exact ⟨sh p, rfl⟩

end WhitneySmoothCapThin

/-! ## Section 2: Zero-Hypothesis Whitney-Core 2-Kink (`Qv → Qv'`) & Forced `.parallelTorus` Upstream -/

section WhitneyKinkAndParallelUpstream

omit [SecondCountableTopology M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma childALead05_isManifoldTransverseAt_congr_left
    {α α' β : Euc 2 → M} {x y : Euc 2} (hEq : α' =ᶠ[𝓝 x] α)
    (hTr : IsManifoldTransverseAt 4 α β x y) :
    IsManifoldTransverseAt 4 α' β x y := by
  unfold IsManifoldTransverseAt
  intro hxy
  have hx : α' x = α x := hEq.self_of_nhds
  have htr0 := hTr (hx.symm.trans hxy)
  have hf : fderiv ℝ (chartAt Euc4 (α' x) ∘ α') x = fderiv ℝ (chartAt Euc4 (α x) ∘ α) x := by
    rw [hx]
    exact (hEq.fun_comp (chartAt Euc4 (α x))).fderiv_eq
  dsimp only
  rw [hf, hx]
  exact htr0

omit [SecondCountableTopology M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma childALead05_isManifoldTransverseAt_congr_right
    {α β β' : Euc 2 → M} {x y : Euc 2} (hEq : β' =ᶠ[𝓝 y] β)
    (hTr : IsManifoldTransverseAt 4 α β x y) :
    IsManifoldTransverseAt 4 α β' x y := by
  intro hxy
  have hy : β' y = β y := hEq.self_of_nhds
  have htr0 := hTr (hxy.trans hy)
  have hf : fderiv ℝ (chartAt Euc4 (α x) ∘ β') y = fderiv ℝ (chartAt Euc4 (α x) ∘ β) y :=
    (hEq.fun_comp (chartAt Euc4 (α x))).fderiv_eq
  simpa [IsManifoldTransverseAt, hf] using htr0

/-- **Balanced 2-Kink on a Prepared Whitney Disc Preserves Full `v5` + `hLift` + `ExtraFull`**:
On ANY prepared `(Qv, hLift, hFull)` and ANY `k₀ : Qv.Q.S.κ`, inserts a balanced local 2-kink into
`(Qv.Q.S.whitney k₀)` inside `{bandStart k₀ < ‖u‖ < 1/2}`, preserving EVERY field of
`P1APreparedStage3Output_v5`, `SwarmCliffordModelLiftEq_v5`, and `SwarmP1AStage3ExtraFull` while
creating a genuine **Whitney-core self-collision** `a ≠ b ∧ (Qv'.Q.S.whitney k₀).core a = (Qv'.Q.S.whitney k₀).core b`. -/
theorem childALead_05_whitney_kink_preserves_v5_and_extraFull
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (k₀ : Qv.Q.S.κ) :
    ∃ (Qv' : P1APreparedStage3Output_v5 η P)
      (hLift' : SwarmCliffordModelLiftEq_v5 Qv')
      (k' : Qv'.Q.S.κ) (a b : ClosedD2),
      SwarmP1AStage3ExtraFull η P Qv' hLift' ∧
      a ≠ b ∧
      (Qv'.Q.S.whitney k').core a = (Qv'.Q.S.whitney k').core b := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := inferInstance
  let _ : CompactSpace outerCollarAnnulus := by
    have hcl : IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc 2)‖} :=
      isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  obtain ⟨u₀, hu₀_gt, hu₀_lt, hu₀_not_bad, hu₀_tr, hu₀_col, hu₀_punc⟩ :=
    cdxUltra25_exists_central_kink_room Qv k₀
  let W := Qv.Q.S.whitney k₀
  have hu₀_pos : 0 < ‖(u₀ : Euc 2)‖ := (Qv.Q.bandStart_pos k₀).trans hu₀_gt
  let b_mid : ℝ := (Qv.Q.bandStart k₀ + ‖(u₀ : Euc 2)‖) / 2
  have hbmid_gt : Qv.Q.bandStart k₀ < b_mid := by dsimp only [b_mid]; linarith
  have hbmid_lt_u₀ : b_mid < ‖(u₀ : Euc 2)‖ := by dsimp only [b_mid]; linarith
  have hbmid_lt1 : b_mid < 1 := by linarith
  obtain ⟨W_thin, hWthin_core, hWthin_coreMap, hWthin_outer, hWthin_range⟩ :=
    childALead05_whitney_to_smoothCap_thin Qv k₀ hbmid_gt hbmid_lt1
  let δ : ℝ := (1 / 2 - ‖(u₀ : Euc 2)‖) / 4
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  let b_small : ℝ := ‖(u₀ : Euc 2)‖ + δ
  let b_new : ℝ := ‖(u₀ : Euc 2)‖ + 3 * δ
  have hbsmall_gt_u₀ : ‖(u₀ : Euc 2)‖ < b_small := by dsimp only [b_small]; linarith
  have hbnew_lt_half : b_new < 1 / 2 := by dsimp only [b_new, δ]; linarith
  have hbsmall_lt_bnew : b_small < b_new := by dsimp only [b_small, b_new]; linarith
  have hbmid_lt_bsmall : b_mid < b_small := hbmid_lt_u₀.trans hbsmall_gt_u₀
  -- Build the closed avoidance set `Z_avoid`:
  let Z1 : Set M := W.framing '' {p : StandardHandle | b_small ≤ ‖(p.1 : Euc 2)‖}
  let Z2 : Set M := ⋃ l : Qv.Q.S.κ, (Qv.Q.transverseSurface l).carrier
  let Z3 : Set M := ⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.torusPuncture l).framing
  let Z4 : Set M := ⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap
  let Z5 : Set M := ⋃ l : {l : Qv.Q.S.κ // l ≠ k₀}, Set.range (Qv.Q.S.whitney l.1).core
  let Z6 : Set M := W.core '' {v : ClosedD2 | ‖(v : Euc 2)‖ ≤ Qv.Q.bandStart k₀}
  let Z_avoid : Set M := ((((Z1 ∪ Z2) ∪ Z3) ∪ Z4) ∪ Z5) ∪ Z6
  have hZ1_cl : IsClosed Z1 :=
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
      W.framing.continuous).isClosed
  have hZ2_cl : IsClosed Z2 :=
    Qv.Q.transverse_lf.isClosed_iUnion fun l => (Qv.Q.transverseSurface l).isCompact_carrier.isClosed
  have hPunc_lf : LocallyFinite fun l : Qv.Q.S.κ => Set.range (Qv.Q.torusPuncture l).framing :=
    hFull.cornerChart_lf.subset fun l =>
      (Qv.Q.puncture_chart l).trans
        ((Qv.Q.clifford l).tubNhd_subset.trans
          ((Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le))
  have hZ3_cl : IsClosed Z3 :=
    hPunc_lf.isClosed_iUnion fun l => (isCompact_range (Qv.Q.torusPuncture l).framing.continuous).isClosed
  have hZ4_cl : IsClosed Z4 :=
    Qv.Q.S.outerCollar_lf.isClosed_iUnion fun l =>
      (isCompact_range (Qv.Q.S.outerCollar l).isEmbedding.continuous).isClosed
  have hZ5_cl : IsClosed Z5 :=
    ((Qv.Q.S.whitney_lf.subset fun l => (Qv.Q.S.whitney l).range_core_subset).comp_injective
      Subtype.val_injective).isClosed_iUnion fun l =>
      (isCompact_range (Qv.Q.S.whitney l.1).core.continuous).isClosed
  have hZ6_cl : IsClosed Z6 :=
    ((isClosed_le continuous_subtype_val.norm continuous_const).isCompact.image
      W.core.continuous).isClosed
  have hZ_cl : IsClosed Z_avoid :=
    ((((hZ1_cl.union hZ2_cl).union hZ3_cl).union hZ4_cl).union hZ5_cl).union hZ6_cl
  have hu₀_open : (u₀ : Euc 2) ∈ OpenD2 := mem_ball_zero_iff.mpr (hu₀_lt.trans (by norm_num))
  have hu₀_eq : (⟨u₀.1, ball_subset_closedBall hu₀_open⟩ : ClosedD2) = u₀ := Subtype.ext rfl
  have hu₀_avoid : W_thin.disc.core ⟨u₀.1, ball_subset_closedBall hu₀_open⟩ ∉ Z_avoid := by
    rw [hWthin_core, hu₀_eq]
    rintro (((((h1 | h2) | h3) | h4) | h5) | h6)
    · rcases h1 with ⟨p, hp, hpEq⟩
      change b_small ≤ ‖(p.1 : Euc 2)‖ at hp
      have hp_band : Qv.Q.bandStart k₀ ≤ ‖(p.1 : Euc 2)‖ := by linarith
      by_cases hp2 : (p.2 : Euc 2) = 0
      · have hp_core : W.core p.1 = W.core u₀ := by
          have hp2' : p.2 = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext hp2
          change W.framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) = W.core u₀
          rw [← hp2']; exact hpEq
        have hne : (k₀, u₀) ≠ (k₀, p.1) := by
          intro h; have h2 : u₀ = p.1 := congrArg Prod.snd h; rw [← h2] at hp; linarith
        exact hu₀_not_bad ⟨k₀, p.1, hne, hp_core.symm⟩
      · have heq_p := Qv.Q.band_regular_injective k₀ p (u₀, ⟨0, mem_closedBall_self zero_le_one⟩)
          (Or.inr hp_band) (Or.inl rfl) (Or.inl hp2) hpEq
        exact hp2 (by rw [heq_p])
    · obtain ⟨l, hl⟩ := mem_iUnion.mp h2; exact hu₀_tr l hl
    · obtain ⟨l, hl⟩ := mem_iUnion.mp h3; exact hu₀_punc l hl
    · obtain ⟨l, hl⟩ := mem_iUnion.mp h4; exact hu₀_col l hl
    · obtain ⟨⟨l, hlk⟩, ⟨v, hv⟩⟩ := mem_iUnion.mp h5
      exact hu₀_not_bad ⟨l, v, fun h => hlk.symm (congrArg Prod.fst h), hv.symm⟩
    · rcases h6 with ⟨v, hv, hvEq⟩
      change ‖(v : Euc 2)‖ ≤ Qv.Q.bandStart k₀ at hv
      have hne : (k₀, u₀) ≠ (k₀, v) := by
        intro h; have h2 : u₀ = v := congrArg Prod.snd h; rw [← h2] at hv; linarith
      exact hu₀_not_bad ⟨k₀, v, hne, hvEq.symm⟩
  -- Insert a balanced 2-kink on `W_thin` at `u₀`:
  have hSign : ∀ x y : ClosedD2, x ≠ y → W_thin.disc.core x = W_thin.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D W_thin.disc)
        (discCoreMap4D W_thin.disc) x.1 y.1 ≠ 0 := fun x y hxy hEq => by
    rw [hWthin_coreMap]
    rw [hWthin_core] at hEq
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
      ((W.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).trans
        (hEq.trans (W.extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)).symm))).mpr
      (Qv.crossGeneric_v4.1 k₀ k₀ x y (fun h => hxy (congrArg Prod.snd h)))
  have hFin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ W_thin.disc.core p.1 = W_thin.disc.core p.2}.Finite := by
    simpa [hWthin_core] using Qv.Q.S.whitney_finite_dp k₀
  have hNT : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      W_thin.disc.core x = W_thin.disc.core y → W_thin.disc.core x ≠ W_thin.disc.core z := by
    intro x y z hxy hxz hyz hEq
    rw [hWthin_core] at hEq ⊢
    exact Qv.crossGeneric_v4.2 k₀ k₀ k₀ x y z
      (fun h => hxy (congrArg Prod.snd h))
      (fun h => hxz (congrArg Prod.snd h))
      (fun h => hyz (congrArg Prod.snd h)) hEq
  have hNoDP : ∀ v : ClosedD2, (v : Euc 2) ≠ u₀.1 →
      W_thin.disc.core v ≠ W_thin.disc.core ⟨u₀.1, ball_subset_closedBall hu₀_open⟩ := by
    intro v hv hEq
    rw [hWthin_core, hu₀_eq] at hEq
    exact hu₀_not_bad ⟨k₀, v, fun h => hv (congrArg (fun p : Qv.Q.S.κ × ClosedD2 => (p.2 : Euc 2)) h).symm, hEq.symm⟩
  obtain ⟨ρ, D', hρ_pos, _, hD'_fr, hD'_core, hOldAvoid, hNewAvoid, hD'_sub, _,
      hD'_sign, hD'_fin, hD'_nt, _, a_dp, b_dp, hab_ne, hab_hit⟩ :=
    cdxUltra25_exists_cap_insert_balanced_2kink_4d P.orient W_thin hSign hFin hNT hu₀_open hNoDP hZ_cl hu₀_avoid
  -- Deduce `ρ < δ` directly from `Z1 ⊆ Z_avoid`!
  have hρ_lt_δ : ρ < δ := by
    by_contra! hδ_le
    let e_dir : Euc 2 := ‖(u₀ : Euc 2)‖⁻¹ • (u₀ : Euc 2)
    have he_norm : ‖e_dir‖ = 1 := by
      dsimp only [e_dir]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu₀_pos.le)]
      exact inv_mul_cancel₀ hu₀_pos.ne'
    let x_vec : Euc 2 := (u₀ : Euc 2) + δ • e_dir
    have hx_norm : ‖x_vec‖ = b_small := by
      have hx_eq : x_vec = (1 + δ * ‖(u₀ : Euc 2)‖⁻¹) • (u₀ : Euc 2) := by
        dsimp only [x_vec, e_dir]; rw [smul_smul, add_smul, one_smul]
      rw [hx_eq, norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
        mul_assoc, inv_mul_cancel₀ hu₀_pos.ne', mul_one]
    have hx_cl : x_vec ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by rw [hx_norm]; linarith)
    let xD : ClosedD2 := ⟨x_vec, hx_cl⟩
    have hx_dist : ‖(xD : Euc 2) - u₀.1‖ ≤ ρ := by
      change ‖(u₀.1 + δ • e_dir) - u₀.1‖ ≤ ρ
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ_pos.le, he_norm, mul_one]
      exact hδ_le
    have hnot := hOldAvoid xD hx_dist
    rw [hWthin_core] at hnot
    exact hnot (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
      ⟨(xD, ⟨0, mem_closedBall_self zero_le_one⟩), by change b_small ≤ ‖x_vec‖; rw [hx_norm], rfl⟩)))))
  -- Helper lemmas for `D'` vs `W`:
  have hD'_core_out (x : ClosedD2) (hx : ρ ≤ ‖(x : Euc 2) - u₀.1‖) : D'.disc.core x = W.core x :=
    (hD'_core x hx).trans (congrArg (fun f : C(ClosedD2, M) => f x) hWthin_core)
  have hD'_fr_band (p : StandardHandle) (hp : b_new ≤ ‖(p.1 : Euc 2)‖) :
      D'.disc.framing p = W.framing p := by
    have hdist : 2 * ρ ≤ ‖(p.1 : Euc 2) - u₀.1‖ := by
      have ht := norm_add_le ((p.1 : Euc 2) - u₀.1) u₀.1
      rw [sub_add_cancel] at ht
      dsimp only [b_new] at hp; linarith
    have hmid : b_mid ≤ ‖(p.1 : Euc 2)‖ := by linarith
    exact (hD'_fr p hdist).trans (hWthin_outer p hmid)
  have hD'_range_sub : Set.range D'.disc.framing ⊆ Set.range W.framing :=
    hD'_sub.trans hWthin_range
  have hD'_avoid_new (x : ClosedD2) (hx : ‖(x : Euc 2) - u₀.1‖ < ρ) : D'.disc.core x ∉ Z_avoid :=
    hNewAvoid x hx
  have hW_avoid_old (x : ClosedD2) (hx : ‖(x : Euc 2) - u₀.1‖ ≤ ρ) : W.core x ∉ Z_avoid := by
    have := hOldAvoid x hx; rwa [hWthin_core] at this
  have hD'_core_in_open (x : ClosedD2) (hx : ‖(x : Euc 2) - u₀.1‖ < ρ) : ‖(x : Euc 2)‖ < b_small := by
    have ht := norm_add_le ((x : Euc 2) - u₀.1) u₀.1
    rw [sub_add_cancel] at ht
    dsimp only [b_small]; linarith
  -- Construct updated `S' : Stage3CleanDualOutput P (stage4PieceRadius_A3 η)`:
  let W_fam : ∀ k : Qv.Q.S.κ, CInfFramedDisc (Qv.Q.S.b_W k) :=
    Function.update Qv.Q.S.whitney k₀ D'.disc
  have hWfam_self : W_fam k₀ = D'.disc := Function.update_self k₀ D'.disc Qv.Q.S.whitney
  have hWfam_ne {k : Qv.Q.S.κ} (hk : k ≠ k₀) : W_fam k = Qv.Q.S.whitney k :=
    Function.update_of_ne hk D'.disc Qv.Q.S.whitney
  have hD'_dp_lt_bsmall : ∀ (x y : ClosedD2), x ≠ y → D'.disc.core x = D'.disc.core y →
      ‖(x : Euc 2) - u₀.1‖ < ρ → ‖(x : Euc 2)‖ < b_small ∧ ‖(y : Euc 2)‖ < b_small := by
    intro x y _ hEq hx
    refine ⟨hD'_core_in_open x hx, ?_⟩
    by_contra! hy_ge
    have hy_out : ρ ≤ ‖(y : Euc 2) - u₀.1‖ := by
      have ht := norm_add_le ((y : Euc 2) - u₀.1) u₀.1
      rw [sub_add_cancel] at ht; dsimp only [b_small] at hy_ge; linarith
    have hy_inZ : D'.disc.core y ∈ Z1 := by
      rw [hD'_core_out y hy_out]
      exact ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), hy_ge, rfl⟩
    exact hD'_avoid_new x hx (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hEq ▸ hy_inZ))))))
  let S' : Stage3CleanDualOutput P (stage4PieceRadius_A3 η) := {
    F' := Qv.Q.S.F'
    G' := Qv.Q.S.G'
    F'_bij := Qv.Q.S.F'_bij
    F'_dp_open := Qv.Q.S.F'_dp_open
    F'_small := Qv.Q.S.F'_small
    G'_small := Qv.Q.S.G'_small
    FG'_lf := Qv.Q.S.FG'_lf
    F'_int_disj_bdy := Qv.Q.S.F'_int_disj_bdy
    F'_disj_bdy_ne := Qv.Q.S.F'_disj_bdy_ne
    G'_bij := Qv.Q.S.G'_bij
    G'_disj_bdy := Qv.Q.S.G'_disj_bdy
    geom_dual_diag := Qv.Q.S.geom_dual_diag
    geom_dual_diag_unique := Qv.Q.S.geom_dual_diag_unique
    geom_dual_off_diag := Qv.Q.S.geom_dual_off_diag
    geom_dual_transverse := Qv.Q.S.geom_dual_transverse
    FF_ne_balanced := Qv.Q.S.FF_ne_balanced
    FF_self_balanced := Qv.Q.S.FF_self_balanced
    no_triple := Qv.Q.S.no_triple
    κ := Qv.Q.S.κ
    whitneyPair := Qv.Q.S.whitneyPair
    whitneyPair_covers := Qv.Q.S.whitneyPair_covers
    b_W := Qv.Q.S.b_W
    b_W_pw := Qv.Q.S.b_W_pw
    whitney := W_fam
    whitney_small := fun k => by
      by_cases hk : k = k₀
      · rw [hk, hWfam_self]
        exact fun x hx y hy => Qv.Q.S.whitney_small k₀ x (hD'_range_sub hx) y (hD'_range_sub hy)
      · rw [hWfam_ne hk]; exact Qv.Q.S.whitney_small k
    whitney_lf := Qv.Q.S.whitney_lf.subset fun k => by
      by_cases hk : k = k₀
      · rw [hk, hWfam_self]; exact hD'_range_sub
      · rw [hWfam_ne hk]
    whitney_bij_fderiv := fun k p => by
      by_cases hk : k = k₀
      · rw [hk, hWfam_self]; exact D'.bij_fderiv p
      · rw [hWfam_ne hk]; exact Qv.Q.S.whitney_bij_fderiv k p
    whitney_dp_open := fun k x y hxy hEq => by
      by_cases hk : k = k₀
      · rw [hk, hWfam_self] at hEq
        by_cases hx : ‖(x : Euc 2) - u₀.1‖ < ρ
        · obtain ⟨h1, h2⟩ := hD'_dp_lt_bsmall x y hxy hEq hx
          exact ⟨mem_ball_zero_iff.mpr (by linarith), mem_ball_zero_iff.mpr (by linarith)⟩
        · by_cases hy : ‖(y : Euc 2) - u₀.1‖ < ρ
          · obtain ⟨h1, h2⟩ := hD'_dp_lt_bsmall y x hxy.symm hEq.symm hy
            exact ⟨mem_ball_zero_iff.mpr (by linarith), mem_ball_zero_iff.mpr (by linarith)⟩
          · rw [hD'_core_out x (not_lt.mp hx), hD'_core_out y (not_lt.mp hy)] at hEq
            exact Qv.Q.S.whitney_dp_open k₀ x y hxy hEq
      · rw [hWfam_ne hk] at hEq; exact Qv.Q.S.whitney_dp_open k x y hxy hEq
    whitney_finite_dp := fun k => by
      by_cases hk : k = k₀
      · rw [hk, hWfam_self]; exact hD'_fin
      · rw [hWfam_ne hk]; exact Qv.Q.S.whitney_finite_dp k
    b_W_K := Qv.Q.S.b_W_K
    outerCollar := Qv.Q.S.outerCollar
    whitneyPair_in_collar := Qv.Q.S.whitneyPair_in_collar
    outerCollar_small := Qv.Q.S.outerCollar_small
    outerCollar_lf := Qv.Q.S.outerCollar_lf
    outerCollar_pw := Qv.Q.S.outerCollar_pw
    outerCollar_avoid_bdy := Qv.Q.S.outerCollar_avoid_bdy
    movingDisc := Qv.Q.S.movingDisc
    movingPatch := Qv.Q.S.movingPatch
    movingPatch_open := Qv.Q.S.movingPatch_open
    moving_inj := Qv.Q.S.moving_inj
  }
  -- Lift `pushTubes` and `charts` (independent of `S.whitney`):
  let pushTubes' : S'.Stage3FramingPushoutTubes := {
    tube := fun i => {
      base := (Qv.Q.pushTubes.tube i).base
      base_open := (Qv.Q.pushTubes.tube i).base_open
      base_subset := (Qv.Q.pushTubes.tube i).base_subset
      radius := (Qv.Q.pushTubes.tube i).radius
      radius_gt_one := (Qv.Q.pushTubes.tube i).radius_gt_one
      map := (Qv.Q.pushTubes.tube i).map
      isOpenEmbedding := (Qv.Q.pushTubes.tube i).isOpenEmbedding
      extends_framing := (Qv.Q.pushTubes.tube i).extends_framing
      fixed_on_axis := (Qv.Q.pushTubes.tube i).fixed_on_axis
      small := (Qv.Q.pushTubes.tube i).small
    }
    pairwise_disjoint := Qv.Q.pushTubes.pairwise_disjoint
    covers := Qv.Q.pushTubes.covers
    avoids_inner_half := Qv.Q.pushTubes.avoids_inner_half
  }
  let charts' : S'.OuterCollarMatchesTwistedModel := {
    moving_sheet := Qv.Q.charts.moving_sheet
    moving_frontier := Qv.Q.charts.moving_frontier
    collisions_covered := Qv.Q.charts.collisions_covered
    stationary_sheet := Qv.Q.charts.stationary_sheet
    stationary_injective := Qv.Q.charts.stationary_injective
  }
  -- Helper: `x_q` from `private_hit_room k₀` lies strictly outside `B(u₀, ρ)` because `Z6 ⊆ Z_avoid`:
  have hLe_bandStart_gt_ρ (x : ClosedD2) (hx : ‖(x : Euc 2)‖ ≤ Qv.Q.bandStart k₀) :
      ρ < ‖(x : Euc 2) - u₀.1‖ := by
    by_contra! hle
    exact hW_avoid_old x hle (Or.inr ⟨x, hx, rfl⟩)
  -- Helper: foreign Whitney hits on `k₀` occur strictly outside `B(u₀, ρ)`:
  have hCross_gt_ρ {l : Qv.Q.S.κ} (hl : l ≠ k₀) (x y : ClosedD2)
      (hEq : D'.disc.core x = (Qv.Q.S.whitney l).core y) :
      W.core x = (Qv.Q.S.whitney l).core y ∧ ρ < ‖(x : Euc 2) - u₀.1‖ := by
    have hge : ρ ≤ ‖(x : Euc 2) - u₀.1‖ := by
      by_contra! hlt
      exact hD'_avoid_new x hlt (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hl⟩, y, hEq.symm⟩)))
    have hEq' : W.core x = (Qv.Q.S.whitney l).core y := (hD'_core_out x hge).symm.trans hEq
    refine ⟨hEq', ?_⟩
    by_contra! hle
    exact hW_avoid_old x hle (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hl⟩, y, hEq'.symm⟩)))
  have hNhds_out {x : ClosedD2} (hx : ρ < ‖(x : Euc 2) - u₀.1‖) (hx_open : (x : Euc 2) ∈ OpenD2) :
      discCoreMap4D D'.disc =ᶠ[𝓝 x.1] discCoreMap4D W := by
    have hO : IsOpen (OpenD2 ∩ {v : Euc 2 | ρ < ‖v - u₀.1‖}) :=
      isOpen_ball.inter (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
    filter_upwards [hO.mem_nhds ⟨hx_open, hx⟩] with v ⟨hvO, hvgt⟩
    rw [discCoreMap4D_eq_core D'.disc ⟨v, ball_subset_closedBall hvO⟩,
      discCoreMap4D_eq_core W ⟨v, ball_subset_closedBall hvO⟩]
    exact hD'_core_out ⟨v, ball_subset_closedBall hvO⟩ hvgt.le
  -- Helper: `D'.disc.core` agrees with `W.core` wherever hitting `transverseSurface l` or `torusPuncture l`:
  have hD'_hit_Z23 (x : ClosedD2) (h : D'.disc.core x ∈ Z2 ∪ Z3) :
      ρ ≤ ‖(x : Euc 2) - u₀.1‖ ∧ D'.disc.core x = W.core x := by
    have hge : ρ ≤ ‖(x : Euc 2) - u₀.1‖ := by
      by_contra! hlt
      rcases h with h2 | h3
      · exact hD'_avoid_new x hlt (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2)))))
      · exact hD'_avoid_new x hlt (Or.inl (Or.inl (Or.inl (Or.inr h3))))
    exact ⟨hge, hD'_core_out x hge⟩
  -- Updated `bandStart'`:
  let bandStart' : Qv.Q.S.κ → ℝ := Function.update Qv.Q.bandStart k₀ b_new
  have hBS_self : bandStart' k₀ = b_new := Function.update_self k₀ b_new Qv.Q.bandStart
  have hBS_ne {k : Qv.Q.S.κ} (hk : k ≠ k₀) : bandStart' k = Qv.Q.bandStart k :=
    Function.update_of_ne hk b_new Qv.Q.bandStart
  let Q' : P1APreparedStage3Output_piece_v5 η P := {
    S := S'
    pushTubes := pushTubes'
    charts := charts'
    excision := Qv.Q.excision
    q := Qv.Q.q
    q_core := fun k => by
      by_cases hk : k = k₀
      · rw [hk]; change Qv.Q.q k₀ ∈ Set.range (W_fam k₀).core; rw [hWfam_self]
        obtain ⟨x_q, hxq_eq, _, hxq_lt, _⟩ := Qv.Q.private_hit_room k₀
        exact ⟨x_q, (hD'_core_out x_q (hLe_bandStart_gt_ρ x_q hxq_lt.le).le).trans hxq_eq⟩
      · change Qv.Q.q k ∈ Set.range (W_fam k).core; rw [hWfam_ne hk]; exact Qv.Q.q_core k
    q_clean := fun k l hkl => by
      by_cases hl : l = k₀
      · rw [hl] at hkl ⊢; change Qv.Q.q k ∉ Set.range (W_fam k₀).core; rw [hWfam_self]
        rintro ⟨x, hx⟩
        have hqk_Z2 : Qv.Q.q k ∈ Z2 := mem_iUnion.mpr ⟨k,
          Or.inl (Or.inl ((Qv.Q.transverseSurface k).body.coreSurface_subset
            ((Set.mem_inter_iff _ _ _).mp (by rw [Qv.Q.body_hit k]; rfl)).1))⟩
        have hxW := (hD'_hit_Z23 x (Or.inl (hx.symm ▸ hqk_Z2))).2
        exact Qv.Q.q_clean k k₀ hkl ⟨x, hxW.symm.trans hx⟩
      · change Qv.Q.q k ∉ Set.range (W_fam l).core; rw [hWfam_ne hl]; exact Qv.Q.q_clean k l hkl
    collarDomain := Qv.Q.collarDomain
    collarExt := Qv.Q.collarExt
    collarDomain_open := Qv.Q.collarDomain_open
    collarDomain_contains := Qv.Q.collarDomain_contains
    collarExt_smooth := Qv.Q.collarExt_smooth
    collarExt_regular := Qv.Q.collarExt_regular
    collarExt_eq := Qv.Q.collarExt_eq
    inner_match := fun k p hp => by
      by_cases hk : k = k₀
      · rw [hk]; change (Qv.Q.S.outerCollar k₀).collarMap p = (W_fam k₀).framing (preparedInnerHandle p hp)
        rw [hWfam_self, hD'_fr_band (preparedInnerHandle p hp)]
        · exact Qv.Q.inner_match k₀ p hp
        · have hge_half : (1 / 2 : ℝ) ≤ ‖((preparedInnerHandle p hp).1 : Euc 2)‖ := by
            change (1 / 2 : ℝ) ≤ ‖(2 : ℝ) • (p.1.1 : Euc 2)‖
            rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            have h4 : (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := p.2
            linarith
          linarith
      · change (Qv.Q.S.outerCollar k).collarMap p = (W_fam k).framing (preparedInnerHandle p hp)
        rw [hWfam_ne hk]; exact Qv.Q.inner_match k p hp
    cornerSide := Qv.Q.cornerSide
    cornerChart := Qv.Q.cornerChart
    clifford := Qv.Q.clifford
    clifford_torus := Qv.Q.clifford_torus
    clifford_capA := Qv.Q.clifford_capA
    clifford_capB := Qv.Q.clifford_capB
    b_Sigma := Qv.Q.b_Sigma
    transverseSurface := Qv.Q.transverseSurface
    genus_one := Qv.Q.genus_one
    torusPuncture := Qv.Q.torusPuncture
    puncture_core_embedding := Qv.Q.puncture_core_embedding
    puncture_core_in_torus := Qv.Q.puncture_core_in_torus
    body_eq := Qv.Q.body_eq
    puncture_avoids_whitney := fun k => by
      rw [Set.disjoint_right]
      rintro y hyW hyP
      obtain ⟨l, x, rfl⟩ := mem_iUnion.mp hyW
      by_cases hl : l = k₀
      · rw [hl] at hyP; change (W_fam k₀).core x ∈ _ at hyP; rw [hWfam_self] at hyP
        have hxW := (hD'_hit_Z23 x (Or.inr (mem_iUnion.mpr ⟨k, hyP⟩))).2
        exact Set.disjoint_left.mp (Qv.Q.puncture_avoids_whitney k) hyP
          (mem_iUnion.mpr ⟨k₀, x, hxW.symm⟩)
      · change (W_fam l).core x ∈ _ at hyP; rw [hWfam_ne hl] at hyP
        exact Set.disjoint_left.mp (Qv.Q.puncture_avoids_whitney k) hyP
          (mem_iUnion.mpr ⟨l, x, rfl⟩)
    puncture_avoids_basis := Qv.Q.puncture_avoids_basis
    body_chart := Qv.Q.body_chart
    puncture_chart := Qv.Q.puncture_chart
    transverse_small := Qv.Q.transverse_small
    transverse_lf := Qv.Q.transverse_lf
    body_pw := Qv.Q.body_pw
    body_hit := fun k => by
      by_cases hk : k = k₀
      · rw [hk]; change (Qv.Q.transverseSurface k₀).body.coreSurface ∩ Set.range (W_fam k₀).core = {Qv.Q.q k₀}
        rw [hWfam_self]
        ext y; constructor
        · rintro ⟨hyB, x, rfl⟩
          have hyZ2 : D'.disc.core x ∈ Z2 :=
            mem_iUnion.mpr ⟨k₀, Or.inl (Or.inl ((Qv.Q.transverseSurface k₀).body.coreSurface_subset hyB))⟩
          have hxW := (hD'_hit_Z23 x (Or.inl hyZ2)).2
          rw [← Qv.Q.body_hit k₀]
          exact ⟨hyB, x, hxW.symm⟩
        · intro hy; rw [Set.mem_singleton_iff] at hy; subst hy
          refine ⟨((Set.mem_inter_iff _ _ _).mp (by rw [Qv.Q.body_hit k₀]; rfl)).1, ?_⟩
          obtain ⟨x_q, hxq_eq, _, hxq_lt, _⟩ := Qv.Q.private_hit_room k₀
          exact ⟨x_q, (hD'_core_out x_q (hLe_bandStart_gt_ρ x_q hxq_lt.le).le).trans hxq_eq⟩
      · change (Qv.Q.transverseSurface k).body.coreSurface ∩ Set.range (W_fam k).core = {Qv.Q.q k}
        rw [hWfam_ne hk]; exact Qv.Q.body_hit k
    body_off_diag := fun k l hkl => by
      by_cases hl : l = k₀
      · rw [hl] at hkl ⊢; change Disjoint _ (Set.range (W_fam k₀).core); rw [hWfam_self, Set.disjoint_right]
        rintro _ ⟨x, rfl⟩ hyB
        have hyZ2 : D'.disc.core x ∈ Z2 :=
          mem_iUnion.mpr ⟨k, Or.inl (Or.inl ((Qv.Q.transverseSurface k).body.coreSurface_subset hyB))⟩
        have hxW := (hD'_hit_Z23 x (Or.inl hyZ2)).2
        exact Set.disjoint_left.mp (Qv.Q.body_off_diag k k₀ hkl) hyB ⟨x, hxW.symm⟩
      · change Disjoint _ (Set.range (W_fam l).core); rw [hWfam_ne hl]; exact Qv.Q.body_off_diag k l hkl
    body_transverse := fun k => by
      by_cases hk : k = k₀
      · rw [hk]
        obtain ⟨x_t, hxt_core, hxt_q, hxt_tr⟩ := Qv.Q.body_transverse k₀
        obtain ⟨x_q, hxq_core, _, hxq_lt, hxq_uniq⟩ := Qv.Q.private_hit_room k₀
        have hxeq : x_t = x_q := congrArg Prod.snd (hxq_uniq k₀ x_t hxt_core)
        subst hxeq
        have hgt := hLe_bandStart_gt_ρ x_t hxq_lt.le
        have hx_open : (x_t : Euc 2) ∈ OpenD2 :=
          mem_ball_zero_iff.mpr (hxq_lt.trans ((Qv.Q.bandStart_lt_half k₀).trans (by norm_num)))
        refine ⟨x_t, ?_, hxt_q, ?_⟩
        · change (W_fam k₀).core x_t = Qv.Q.q k₀
          rw [hWfam_self]; exact (hD'_core_out x_t hgt.le).trans hxt_core
        · change IsManifoldTransverseAt 4 (discCoreMap4D (W_fam k₀)) _ x_t.1 0
          rw [hWfam_self]
          exact childALead05_isManifoldTransverseAt_congr_left (hNhds_out hgt hx_open) hxt_tr
      · obtain ⟨x_t, hxt_core, hxt_q, hxt_tr⟩ := Qv.Q.body_transverse k
        refine ⟨x_t, ?_, hxt_q, ?_⟩
        · change (W_fam k).core x_t = Qv.Q.q k; rw [hWfam_ne hk]; exact hxt_core
        · change IsManifoldTransverseAt 4 (discCoreMap4D (W_fam k)) _ x_t.1 0
          rw [hWfam_ne hk]; exact hxt_tr
    meridian := Qv.Q.meridian
    meridian_radius := Qv.Q.meridian_radius
    meridian_normal := Qv.Q.meridian_normal
    meridian_radius_near := Qv.Q.meridian_radius_near
    meridian_normal_near := Qv.Q.meridian_normal_near
    meridian_core_eq := Qv.Q.meridian_core_eq
    meridian_unique_sheet_hit := Qv.Q.meridian_unique_sheet_hit
    meridian_tubed := Qv.Q.meridian_tubed
    meridian_dual_tube := Qv.Q.meridian_dual_tube
    meridian_tubed_clear := Qv.Q.meridian_tubed_clear
    final_cap_whitney_clear := fun k j => by
      rw [Set.disjoint_right]
      rintro y hyW hyCap
      obtain ⟨l, x, rfl⟩ := mem_iUnion.mp hyW
      by_cases hl : l = k₀
      · rw [hl] at hyCap; change (W_fam k₀).core x ∈ _ at hyCap; rw [hWfam_self] at hyCap
        have hyZ2 : D'.disc.core x ∈ Z2 := by
          cases j with
          | inl j => exact mem_iUnion.mpr ⟨k, Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hyCap⟩))⟩
          | inr j => exact mem_iUnion.mpr ⟨k, Or.inr (mem_iUnion.mpr ⟨j, hyCap⟩)⟩
        have hxW := (hD'_hit_Z23 x (Or.inl hyZ2)).2
        exact Set.disjoint_left.mp (Qv.Q.final_cap_whitney_clear k j) hyCap
          (mem_iUnion.mpr ⟨k₀, x, hxW.symm⟩)
      · change (W_fam l).core x ∈ _ at hyCap; rw [hWfam_ne hl] at hyCap
        exact Set.disjoint_left.mp (Qv.Q.final_cap_whitney_clear k j) hyCap
          (mem_iUnion.mpr ⟨l, x, rfl⟩)
    transverse_outer_clear := Qv.Q.transverse_outer_clear
    caps_alg_trivial_distinct := Qv.Q.caps_alg_trivial_distinct
    caps_self_trivial := Qv.Q.caps_self_trivial
    central_core_clear := fun k x hx => by
      by_cases hk : k = k₀
      · rw [hk]; change (W_fam k₀).core x ∉ _; rw [hWfam_self]
        intro hmem
        have hge : ρ ≤ ‖(x : Euc 2) - u₀.1‖ := by
          by_contra! hlt
          exact hD'_avoid_new x hlt (Or.inl (Or.inl (Or.inr
            (mem_iUnion.mpr ⟨k₀, Set.image_subset_range _ _ hmem⟩))))
        rw [hD'_core_out x hge] at hmem
        exact Qv.Q.central_core_clear k₀ x hx hmem
      · change (W_fam k).core x ∉ _; rw [hWfam_ne hk]; exact Qv.Q.central_core_clear k x hx
    foreign_core_clear := fun k l hkl => by
      by_cases hk : k = k₀
      · rw [hk] at hkl ⊢; change Disjoint (Set.range (W_fam k₀).core) _; rw [hWfam_self, Set.disjoint_left]
        rintro _ ⟨x, rfl⟩ hmem
        have hge : ρ ≤ ‖(x : Euc 2) - u₀.1‖ := by
          by_contra! hlt
          exact hD'_avoid_new x hlt (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hmem⟩))))
        rw [hD'_core_out x hge] at hmem
        exact Set.disjoint_left.mp (Qv.Q.foreign_core_clear k₀ l hkl) ⟨x, rfl⟩ hmem
      · change Disjoint (Set.range (W_fam k).core) _; rw [hWfam_ne hk]
        exact Qv.Q.foreign_core_clear k l hkl
    bandStart := bandStart'
    bandStart_pos := fun k => by
      by_cases hk : k = k₀
      · rw [hk, hBS_self]; dsimp only [b_new]; linarith
      · rw [hBS_ne hk]; exact Qv.Q.bandStart_pos k
    bandStart_lt_half := fun k => by
      by_cases hk : k = k₀
      · rw [hk, hBS_self]; exact hbnew_lt_half
      · rw [hBS_ne hk]; exact Qv.Q.bandStart_lt_half k
    band_regular_injective := fun k p q hp hq hnz hEq => by
      by_cases hk : k = k₀
      · rw [hk] at hp hq hEq
        rw [hBS_self] at hp hq
        change (W_fam k₀).framing p = (W_fam k₀).framing q at hEq
        rw [hWfam_self] at hEq
        -- Symmetry helper: if `p.2 ≠ 0` then `b_new ≤ ‖p.1‖`, so `D'.framing p = W.framing p ∈ Z1`.
        have hAux : ∀ (p₁ p₂ : StandardHandle),
            ((p₁.2 : Euc 2) = 0 ∨ b_new ≤ ‖(p₁.1 : Euc 2)‖) →
            ((p₂.2 : Euc 2) = 0 ∨ b_new ≤ ‖(p₂.1 : Euc 2)‖) →
            (p₁.2 : Euc 2) ≠ 0 → D'.disc.framing p₁ = D'.disc.framing p₂ → p₁ = p₂ := by
          intro p₁ p₂ hp₁ hp₂ hp₁_nz hE
          have hb1 : b_new ≤ ‖(p₁.1 : Euc 2)‖ := hp₁.resolve_left hp₁_nz
          have hf1 : D'.disc.framing p₁ = W.framing p₁ := hD'_fr_band p₁ hb1
          have hW1_Z1 : W.framing p₁ ∈ Z1 :=
            ⟨p₁, by change b_small ≤ ‖(p₁.1 : Euc 2)‖; dsimp only [b_small, b_new] at hb1 ⊢; linarith, rfl⟩
          have hb1_old : Qv.Q.bandStart k₀ ≤ ‖(p₁.1 : Euc 2)‖ := by
            dsimp only [b_new] at hb1; linarith
          rcases hp₂ with hp₂_z | hb2
          · have hp₂_eq : p₂ = (p₂.1, ⟨0, mem_closedBall_self zero_le_one⟩) :=
              Prod.ext rfl (Subtype.ext hp₂_z)
            have hge : ρ ≤ ‖(p₂.1 : Euc 2) - u₀.1‖ := by
              by_contra! hlt
              have hcore_eq : D'.disc.core p₂.1 = W.framing p₁ := by
                change D'.disc.framing (p₂.1, ⟨0, mem_closedBall_self zero_le_one⟩) = _
                rw [← hp₂_eq, ← hE, hf1]
              exact hD'_avoid_new p₂.1 hlt
                (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hcore_eq.symm ▸ hW1_Z1))))))
            have hf2 : D'.disc.framing p₂ = W.framing p₂ := by
              rw [hp₂_eq]; exact hD'_core_out p₂.1 hge
            exact Qv.Q.band_regular_injective k₀ p₁ p₂ (Or.inr hb1_old) (Or.inl hp₂_z) (Or.inl hp₁_nz)
              (hf1.symm.trans (hE.trans hf2))
          · have hf2 : D'.disc.framing p₂ = W.framing p₂ := hD'_fr_band p₂ hb2
            have hb2_old : Qv.Q.bandStart k₀ ≤ ‖(p₂.1 : Euc 2)‖ := by
              dsimp only [b_new] at hb2; linarith
            exact Qv.Q.band_regular_injective k₀ p₁ p₂ (Or.inr hb1_old) (Or.inr hb2_old) (Or.inl hp₁_nz)
              (hf1.symm.trans (hE.trans hf2))
        rcases hnz with hp_nz | hq_nz
        · exact hAux p q hp hq hp_nz hEq
        · exact (hAux q p hq hp hq_nz hEq.symm).symm
      · rw [hBS_ne hk] at hp hq
        change (W_fam k).framing p = (W_fam k).framing q at hEq
        rw [hWfam_ne hk] at hEq
        exact Qv.Q.band_regular_injective k p q hp hq hnz hEq
    band_own_clear := fun k p hp hp1 => by
      by_cases hk : k = k₀
      · rw [hk] at hp ⊢; rw [hBS_self] at hp
        change (W_fam k₀).framing p ∉ _; rw [hWfam_self, hD'_fr_band p hp]
        exact Qv.Q.band_own_clear k₀ p (by linarith) hp1
      · rw [hBS_ne hk] at hp; change (W_fam k).framing p ∉ _; rw [hWfam_ne hk]
        exact Qv.Q.band_own_clear k p hp hp1
    band_foreign_clear := fun k l hkl p hp => by
      by_cases hk : k = k₀
      · rw [hk] at hkl hp ⊢; rw [hBS_self] at hp
        change (W_fam k₀).framing p ∉ _; rw [hWfam_self, hD'_fr_band p hp]
        exact Qv.Q.band_foreign_clear k₀ l hkl p (by linarith)
      · rw [hBS_ne hk] at hp; change (W_fam k).framing p ∉ _; rw [hWfam_ne hk]
        exact Qv.Q.band_foreign_clear k l hkl p hp
    private_hit_room := fun k => by
      obtain ⟨x_q, hxq_core, hxq_pos, hxq_lt, hxq_uniq⟩ := Qv.Q.private_hit_room k
      refine ⟨x_q, ?_, hxq_pos, ?_, ?_⟩
      · by_cases hk : k = k₀
        · rw [hk] at hxq_core hxq_lt ⊢; change (W_fam k₀).core x_q = Qv.Q.q k₀; rw [hWfam_self]
          exact (hD'_core_out x_q (hLe_bandStart_gt_ρ x_q hxq_lt.le).le).trans hxq_core
        · change (W_fam k).core x_q = Qv.Q.q k; rw [hWfam_ne hk]; exact hxq_core
      · by_cases hk : k = k₀
        · rw [hk] at hxq_lt ⊢; rw [hBS_self]; linarith
        · rw [hBS_ne hk]; exact hxq_lt
      · intro l y hy
        by_cases hl : l = k₀
        · rw [hl] at hy ⊢; change (W_fam k₀).core y = Qv.Q.q k at hy; rw [hWfam_self] at hy
          have hqk_Z2 : Qv.Q.q k ∈ Z2 := mem_iUnion.mpr ⟨k,
            Or.inl (Or.inl ((Qv.Q.transverseSurface k).body.coreSurface_subset
              ((Set.mem_inter_iff _ _ _).mp (by rw [Qv.Q.body_hit k]; rfl)).1))⟩
          have hyW := (hD'_hit_Z23 y (Or.inl (hy.symm ▸ hqk_Z2))).2
          exact hxq_uniq k₀ y (hyW.symm.trans hy)
        · change (W_fam l).core y = Qv.Q.q k at hy; rw [hWfam_ne hl] at hy
          exact hxq_uniq l y hy
    transverse_model := Qv.Q.transverse_model
    transverse_model_eq := Qv.Q.transverse_model_eq
    transverse_cap_smooth := Qv.Q.transverse_cap_smooth
    transverse_full_collar_clear := Qv.Q.transverse_full_collar_clear
  }
  -- Verify `Q'.CrossGeneric_v4` and `Q'.BadCentral`:
  have hCross' : Q'.CrossGeneric_v4 := by
    constructor
    · intro k l x y hne
      by_cases hk : k = k₀
      · rw [hk] at hne ⊢
        by_cases hl : l = k₀
        · rw [hl] at hne ⊢
          change IsManifoldTransverseAt 4 (discCoreMap4D (W_fam k₀)) (discCoreMap4D (W_fam k₀)) x.1 y.1
          rw [hWfam_self]
          intro hEq_map
          have hEq : D'.disc.core x = D'.disc.core y := by
            rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq_map
          have hxy : x ≠ y := fun h => hne (by rw [h])
          exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq_map).mp
            (hD'_sign x y hxy hEq) hEq_map
        · change IsManifoldTransverseAt 4 (discCoreMap4D (W_fam k₀)) (discCoreMap4D (W_fam l)) x.1 y.1
          rw [hWfam_self, hWfam_ne hl]
          intro hEq_map
          have hEq : D'.disc.core x = (Qv.Q.S.whitney l).core y := by
            rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq_map
          obtain ⟨hEq_old, hgt⟩ := hCross_gt_ρ hl x y hEq
          have hx_open : (x : Euc 2) ∈ OpenD2 :=
            mem_ball_zero_iff.mpr ((Qv.badCentral k₀ x ⟨l, y, hne, hEq_old⟩).trans (by norm_num))
          exact childALead05_isManifoldTransverseAt_congr_left (hNhds_out hgt hx_open)
            (Qv.crossGeneric_v4.1 k₀ l x y hne) hEq_map
      · by_cases hl : l = k₀
        · rw [hl] at hne ⊢
          change IsManifoldTransverseAt 4 (discCoreMap4D (W_fam k)) (discCoreMap4D (W_fam k₀)) x.1 y.1
          rw [hWfam_ne hk, hWfam_self]
          intro hEq_map
          have hEq : D'.disc.core y = (Qv.Q.S.whitney k).core x := by
            rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq_map.symm
          obtain ⟨hEq_old, hgt⟩ := hCross_gt_ρ hk y x hEq
          have hy_open : (y : Euc 2) ∈ OpenD2 :=
            mem_ball_zero_iff.mpr ((Qv.badCentral k₀ y ⟨k, x, hne.symm, hEq_old⟩).trans (by norm_num))
          exact childALead05_isManifoldTransverseAt_congr_right (hNhds_out hgt hy_open)
            (Qv.crossGeneric_v4.1 k k₀ x y hne) hEq_map
        · change IsManifoldTransverseAt 4 (discCoreMap4D (W_fam k)) (discCoreMap4D (W_fam l)) x.1 y.1
          rw [hWfam_ne hk, hWfam_ne hl]
          exact Qv.crossGeneric_v4.1 k l x y hne
    · -- No triple points across `W_fam`:
      have hRestore : ∀ (k l : Qv.Q.S.κ), k ≠ l → ∀ (x y : ClosedD2),
          (W_fam k).core x = (W_fam l).core y → (W_fam k).core x = (Qv.Q.S.whitney k).core x := by
        intro k l hkl x y hEq
        by_cases hk : k = k₀
        · rw [hk] at hkl hEq ⊢; rw [hWfam_self, hWfam_ne (Ne.symm hkl)] at hEq
          rw [hWfam_self]
          exact hD'_core_out x (hCross_gt_ρ (Ne.symm hkl) x y hEq).2.le
        · rw [hWfam_ne hk]
      intro k l m x y z hxy hxz hyz he hf
      change (W_fam k).core x = (W_fam l).core y at he
      change (W_fam k).core x = (W_fam m).core z at hf
      by_cases hkl : k = l
      · rcases hkl with rfl
        by_cases hkm : k = m
        · rcases hkm with rfl
          by_cases hk : k = k₀
          · rw [hk] at hxy hxz hyz he hf; rw [hWfam_self] at he hf
            exact hD'_nt x y z (fun h => hxy (by rw [h])) (fun h => hxz (by rw [h]))
              (fun h => hyz (by rw [h])) he hf
          · rw [hWfam_ne hk] at he hf
            exact Qv.crossGeneric_v4.2 k k k x y z hxy hxz hyz he hf
        · have h1 := hRestore k m hkm x z hf
          have h2 := hRestore k m hkm y z (he.symm.trans hf)
          have h3 := hRestore m k (Ne.symm hkm) z x hf.symm
          exact Qv.crossGeneric_v4.2 k k m x y z hxy hxz hyz
            (h1.symm.trans (he.trans h2)) (h1.symm.trans (hf.trans h3))
      · have h1 := hRestore k l hkl x y he
        have h2 := hRestore l k (Ne.symm hkl) y x he.symm
        by_cases hkm : k = m
        · rcases hkm with rfl
          have h3 := hRestore k l hkl z y (hf.symm.trans he)
          exact Qv.crossGeneric_v4.2 k l k x y z hxy hxz hyz
            (h1.symm.trans (he.trans h2)) (h1.symm.trans (hf.trans h3))
        · have h3 := hRestore m k (Ne.symm hkm) z x hf.symm
          exact Qv.crossGeneric_v4.2 k l m x y z hxy hxz hyz
            (h1.symm.trans (he.trans h2)) (h1.symm.trans (hf.trans h3))
  have hBadCentral' : Q'.BadCentral := by
    rintro k x ⟨l, y, hne, hEq⟩
    change (W_fam k).core x = (W_fam l).core y at hEq
    by_cases hk : k = k₀
    · rw [hk] at hne hEq
      by_cases hl : l = k₀
      · rw [hl] at hne hEq; rw [hWfam_self] at hEq
        have hxy : x ≠ y := fun h => hne (by rw [h])
        by_cases hx : ‖(x : Euc 2) - u₀.1‖ < ρ
        · exact (hD'_dp_lt_bsmall x y hxy hEq hx).1.trans (by linarith)
        · by_cases hy : ‖(y : Euc 2) - u₀.1‖ < ρ
          · exact (hD'_dp_lt_bsmall y x hxy.symm hEq.symm hy).2.trans (by linarith)
          · rw [hD'_core_out x (not_lt.mp hx), hD'_core_out y (not_lt.mp hy)] at hEq
            exact Qv.badCentral k₀ x ⟨k₀, y, hne, hEq⟩
      · rw [hWfam_self, hWfam_ne hl] at hEq
        exact Qv.badCentral k₀ x ⟨l, y, hne, (hCross_gt_ρ hl x y hEq).1⟩
    · by_cases hl : l = k₀
      · rw [hl] at hne hEq; rw [hWfam_ne hk, hWfam_self] at hEq
        exact Qv.badCentral k x ⟨k₀, y, hne, (hCross_gt_ρ hk y x hEq.symm).1.symm⟩
      · rw [hWfam_ne hk, hWfam_ne hl] at hEq
        exact Qv.badCentral k x ⟨l, y, hne, hEq⟩
  let Qv' : P1APreparedStage3Output_v5 η P := {
    Q := Q'
    torusPuncture_cap := Qv.torusPuncture_cap
    torusPuncture_cap_eq := Qv.torusPuncture_cap_eq
    torusPuncture_inj := Qv.torusPuncture_inj
    torusPuncture_open_disj_body := Qv.torusPuncture_open_disj_body
    torusPuncture_seam_smooth := Qv.torusPuncture_seam_smooth
    torusPuncture_collar_clear := Qv.torusPuncture_collar_clear
    torusPuncture_foreign_clear := Qv.torusPuncture_foreign_clear
    cap_foreign_body_clear := Qv.cap_foreign_body_clear
    cap_puncture_clear := Qv.cap_puncture_clear
    crossGeneric_v4 := hCross'
    badCentral := hBadCentral'
    body_foreign_whitney_clear := fun k l hkl => by
      by_cases hl : l = k₀
      · rw [hl] at hkl ⊢; change Disjoint _ (Set.range (W_fam k₀).core); rw [hWfam_self, Set.disjoint_right]
        rintro _ ⟨x, rfl⟩ hyB
        have hyZ2 : D'.disc.core x ∈ Z2 :=
          mem_iUnion.mpr ⟨k, Or.inl (Or.inl hyB)⟩
        have hxW := (hD'_hit_Z23 x (Or.inl hyZ2)).2
        exact Set.disjoint_left.mp (Qv.body_foreign_whitney_clear k k₀ hkl) hyB ⟨x, hxW.symm⟩
      · change Disjoint _ (Set.range (W_fam l).core); rw [hWfam_ne hl]
        exact Qv.body_foreign_whitney_clear k l hkl
    body_own_whitney_model := fun k => by
      by_cases hk : k = k₀
      · rw [hk]; change Set.range (W_fam k₀).core ∩ _ ⊆ _; rw [hWfam_self]
        rintro y ⟨⟨x, rfl⟩, hyBP⟩
        have hyZ23 : D'.disc.core x ∈ Z2 ∪ Z3 := by
          rcases hyBP with hyB | hyP
          · exact Or.inl (mem_iUnion.mpr ⟨k₀, Or.inl (Or.inl hyB)⟩)
          · exact Or.inr (mem_iUnion.mpr ⟨k₀, hyP⟩)
        have hxW := (hD'_hit_Z23 x hyZ23).2
        exact Qv.body_own_whitney_model k₀ ⟨⟨x, hxW.symm⟩, hyBP⟩
      · change Set.range (W_fam k).core ∩ _ ⊆ _; rw [hWfam_ne hk]
        exact Qv.body_own_whitney_model k
    clifford_model := Qv.clifford_model
    clifford_model_bSigma_map := Qv.clifford_model_bSigma_map
    clifford_model_thickening_eq := Qv.clifford_model_thickening_eq
    clifford_model_puncture_eq := Qv.clifford_model_puncture_eq
    clifford_model_basisA_map := Qv.clifford_model_basisA_map
    clifford_model_basisB_map := Qv.clifford_model_basisB_map
    capB_matches_model_collar := Qv.capB_matches_model_collar
    capSmooth := Qv.capSmooth
    capSmooth_eq := Qv.capSmooth_eq
    cap_transverse := Qv.cap_transverse
    cap_inter_central := Qv.cap_inter_central
    caps_alg_trivial_distinct_signed := Qv.caps_alg_trivial_distinct_signed
    caps_self_trivial_signed := Qv.caps_self_trivial_signed
  }
  let hLift' : SwarmCliffordModelLiftEq_v5 Qv' := {
    body_thickening_eq := hLift.body_thickening_eq
    puncture_framing_eq := hLift.puncture_framing_eq
    basisA_map_eq := hLift.basisA_map_eq
    basisB_map_eq := hLift.basisB_map_eq
  }
  have hFull' : SwarmP1AStage3ExtraFull η P Qv' hLift' := {
    capA_matches_model_collar := hFull.capA_matches_model_collar
    cap_inner_disj_own_body := hFull.cap_inner_disj_own_body
    cornerChart_imgBall_pairwise_disjoint := hFull.cornerChart_imgBall_pairwise_disjoint
    cornerChart_lf := hFull.cornerChart_lf
    cap_outer_meridian_disj := hFull.cap_outer_meridian_disj
  }
  exact ⟨Qv', hLift', k₀, a_dp, b_dp, hFull', hab_ne, by
    change (W_fam k₀).core a_dp = (W_fam k₀).core b_dp
    rw [hWfam_self]; exact hab_hit⟩

/-- **ZERO-HYPOTHESIS Actual `.parallelTorus` Upstream + `NoPar` Separator on `a4WitnessDETInput`**:
Starts from shared `CdxUltra25_PositiveJointUpstream4D` L25, inserts a balanced local 2-kink into
the Whitney core via `childALead_05_whitney_kink_preserves_v5_and_extraFull`, runs
`s24c_06c3_sub24_v3_closedLoc_noPar_uncond` + `v0d_sub1_stage1NeckHandoffV3_closedLoc_uncond`, and
fires `cdxUltra25_positiveJoint_stage1_collision_forces_parallel` to deliver an **ACTUAL**
`.parallelTorus` branch `S1'.isParTorus k₀ j₀` (real Whitney-core collision, NOT `F'`!) together
with `V0Stage1ClearV3_ClosedLoc` and `Extra05Round1SeparatedCapsV2_NoPar` on that exact `S1'`. -/
theorem childALead_05_upstream_a4_actual_parallelTorus_and_noPar_sep :
    let η_fill : ControlRadius := constControlRadius 1 one_pos
    let η := stage4TwoRoundEta_v4 η_fill
    let P := a4WitnessDETInput (p1aPieceInputRadius η)
    ∃ (Qv' : P1APreparedStage3Output_v5 η P)
      (hLift' : SwarmCliffordModelLiftEq_v5 Qv')
      (outCaps' : Sub24OutwardCaps Qv' hLift')
      (probe' : Sub24ForeignBaseProbe Qv' hLift')
      (ε' : SwarmV5.SwarmV4CapLabel Qv' → ℝ)
      (S1' : SwarmV5.SwarmTorusStage1NeckHandoff Qv' hLift')
      (k₀ : Qv'.Q.S.κ) (j₀ : Fin (S1'.C k₀).g),
      S1'.isParTorus k₀ j₀ ∧
      0 < (S1'.T k₀).stage.toThickened.genus ∧
      SwarmP1AStage3ExtraFull η P Qv' hLift' ∧
      (∀ i, 0 < ε' i ∧ ε' i ≤ 1 / 4) ∧
      (∀ l, ε' ⟨l, extra05_capAIdx Qv' l⟩ ≤ outCaps'.toF3S2.deltaInjA l / 2) ∧
      V0Stage1ClearV3_ClosedLoc ε'
        (outCaps'.toF3S2.clean.carrierUnion ∪ probe'.Z_probe ∪ extra05E_crescentUnion Qv') S1' ∧
      Nonempty (Extra05Round1SeparatedCapsV2_NoPar η_fill Qv' hLift' outCaps' S1') := by
  intro η_fill η P
  obtain ⟨Qv, hLift, _, _, _, _, ⟨k_init⟩, _, hFull, _, _, _⟩ :=
    cdxUltra25_positiveJoint_actual_nonempty_stage1
  obtain ⟨Qv', hLift', k₀, a_dp, b_dp, hFull', hab_ne, hab_hit⟩ :=
    childALead_05_whitney_kink_preserves_v5_and_extraFull Qv hLift hFull k_init
  obtain ⟨oc⟩ := sub24_outwardCaps_uncond Qv' hLift' hFull'
  obtain ⟨probe⟩ := sub24_exists_foreignBaseProbe Qv' hLift' hFull'
  obtain ⟨Z_sub24, hZ24_cl, hZ24_whit, hZ24_col, h24_build⟩ :=
    s24c_06c3_sub24_v3_closedLoc_noPar_uncond η_fill Qv' hLift' hFull' oc probe
  obtain ⟨ε₀, hε₀, hSlabFill⟩ := sub24_slabClear_nativeFill_r1SlabQuarter Qv' hLift' hFull'
  let ε : SwarmV5.SwarmV4CapLabel Qv' → ℝ := fun i =>
    match i.2 with
    | Sum.inl _ => min (ε₀ i) (oc.toF3S2.deltaInjA i.1 / 2)
    | Sum.inr _ => ε₀ i
  have hε_bounds : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4 := fun ⟨k, c⟩ => by
    cases c with
    | inl j => exact ⟨lt_min (hε₀ ⟨k, Sum.inl j⟩).1 (half_pos (oc.toF3S2.deltaInjA_pos k)),
        (min_le_left _ _).trans (hε₀ ⟨k, Sum.inl j⟩).2⟩
    | inr j => exact hε₀ ⟨k, Sum.inr j⟩
  have hε_le_ε₀ : ∀ i, ε i ≤ ε₀ i := fun ⟨k, c⟩ => by
    cases c with
    | inl j => exact min_le_left _ _
    | inr j => exact le_rfl
  have hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv' l⟩ ≤ oc.toF3S2.deltaInjA l / 2 :=
    fun l => min_le_right _ _
  let Z_core : Set Euc4 :=
    oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv'
  let Z_extra : Set Euc4 := Z_core ∪ Z_sub24
  have hZcore_cl : IsClosed Z_core :=
    (oc.toF3S2.carrierUnion_closed.union probe.hClosed).union
      (extra05E_crescentUnion_isClosed Qv' hLift' hFull')
  have hZextra_cl : IsClosed Z_extra := hZcore_cl.union hZ24_cl
  have hZextra_whit : ∀ k : Qv'.Q.S.κ, Disjoint (Set.range (Qv'.Q.S.whitney k).core) Z_extra := fun k =>
    (((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_whitney m k).symm
          (oc.toF3S2.clean.capB_disj_whitney m k).symm).union_right
      (probe.hDisj_whitney k)).union_right
      (extra05E_crescentUnion_disj_whitney Qv' hLift' k)).union_right
      (hZ24_whit k)
  have hZextra_col : ∀ k : Qv'.Q.S.κ, Disjoint (Set.range (Qv'.Q.S.outerCollar k).collarMap) Z_extra := fun k =>
    (((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_collar m k).symm
          (oc.toF3S2.clean.capB_disj_collar m k).symm).union_right
      (probe.hDisj_collar k)).union_right
      (extra05E_crescentUnion_disj_collar Qv' hLift' k)).union_right
      (hZ24_col k)
  obtain ⟨S1', hClear⟩ := v0d_sub1_stage1NeckHandoffV3_closedLoc_uncond
    η_fill Qv' hLift' ε (fun i => (hε_bounds i).1) Z_extra hZextra_cl hZextra_whit hZextra_col
  let F := extra05E_combinedCapFamily hε_bounds S1'
    (fun x => ⟨(hClear.1.1.1 x).2.2.2.1, (hClear.1.1.1 x).2.2.2.2⟩)
  let F₀ : SwarmV5.SwarmSelectedParSubcapFamily Qv' ε₀ := {
    Idx := F.Idx, label := F.label, finite_fiber := F.finite_fiber,
    sgn := F.sgn, offset := F.offset, width := F.width,
    offset_le := F.offset_le,
    offset_lt := fun a => lt_of_lt_of_le (F.offset_lt a) (hε_le_ε₀ (F.label a)),
    width_pos := F.width_pos, width_le := F.width_le
  }
  obtain ⟨pair, Z_slab, hZsl_cl, hZsl_disj, hZsl_disc⟩ := hSlabFill F₀
  obtain ⟨sep_noPar⟩ := h24_build hε_bounds hεA S1' hClear pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  obtain ⟨i₁, i₂, _, _, hParOr⟩ := cdxUltra25_positiveJoint_stage1_collision_forces_parallel S1'
    (k := k₀) (l := k₀) (u := a_dp) (v := b_dp)
    (fun h => hab_ne (congrArg Prod.snd h)) hab_hit
  obtain ⟨j₀, hj₀_par⟩ : ∃ j₀ : Fin (S1'.C k₀).g, S1'.isParTorus k₀ j₀ := by
    rcases hParOr with h1 | h2
    · exact ⟨i₁, h1⟩
    · exact ⟨i₂, h2⟩
  obtain ⟨hg, _⟩ := S1'.stage1_basis_props k₀
  have hpos : 0 < (S1'.T k₀).stage.toThickened.genus := by rw [hg]; exact (S1'.C k₀).hg
  exact ⟨Qv', hLift', oc, probe, ε, S1', k₀, j₀, hj₀_par, hpos, hFull', hε_bounds, hεA,
    v0Stage1ClearV3_closedLoc_mono_Z subset_union_left hClear, ⟨sep_noPar⟩⟩

/-- **ZERO-HYPOTHESIS Actual `.parallelTorus` Exact-Separator-or-Guard-Hit Dichotomy on `a4WitnessDETInput`**:
Runs the `CdxUltra25_67C_ConcreteExactSepOrGuardHit4D` pipeline on the colliding `Qv'` from
`childALead_05_whitney_kink_preserves_v5_and_extraFull`, so `S1'.isParTorus k₀ j₀` holds
**UNCONDITIONALLY IN BOTH BRANCHES** (eliminating vacuous `¬ S1.isParTorus` in the exact-`sep` branch!). -/
theorem childALead_05_upstream_a4_actual_parallelTorus_exactSep_or_guardHit :
    let η_fill : ControlRadius := constControlRadius 1 one_pos
    let η := stage4TwoRoundEta_v4 η_fill
    let P := a4WitnessDETInput (p1aPieceInputRadius η)
    ∃ (Qv' : P1APreparedStage3Output_v5 η P)
      (hLift' : SwarmCliffordModelLiftEq_v5 Qv')
      (outCaps' : Sub24OutwardCaps Qv' hLift')
      (probe' : Sub24ForeignBaseProbe Qv' hLift')
      (ε' : SwarmV5.SwarmV4CapLabel Qv' → ℝ)
      (S1' : SwarmV5.SwarmTorusStage1NeckHandoff Qv' hLift')
      (k₀ : Qv'.Q.S.κ) (j₀ : Fin (S1'.C k₀).g),
      S1'.isParTorus k₀ j₀ ∧
      0 < (S1'.T k₀).stage.toThickened.genus ∧
      SwarmP1AStage3ExtraFull η P Qv' hLift' ∧
      (∀ i, 0 < ε' i ∧ ε' i ≤ 1 / 4) ∧
      (∀ l, ε' ⟨l, extra05_capAIdx Qv' l⟩ ≤ outCaps'.toF3S2.deltaInjA l / 2) ∧
      V0Stage1ClearV3_ClosedLoc ε'
        (outCaps'.toF3S2.clean.carrierUnion ∪ probe'.Z_probe ∪ extra05E_crescentUnion Qv') S1' ∧
      (Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv' hLift' outCaps' S1') ∨
        ∃ (Z_slab : Set Euc4) (C0 : Sub24Stage0CleanFamily η_fill Qv' hLift' outCaps' S1' Z_slab)
          (B : S24CStepBRawCollars η_fill Qv' hLift' outCaps' S1' Z_slab C0)
          (D : S24CInnerHitsFinWhitneyFamily η_fill Qv' hLift' outCaps' S1' Z_slab C0 B ∅)
          (i : B.Idx),
          IsClosed Z_slab ∧ Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv') ∧
          S1'.isParTorus (B.parIdx i).1.1 (B.parIdx i).1.2.1 ∧
          (cdx24WhitneyBHitParams D i).Nonempty ∧
          (cdx24WhitneyGuardContacts D i).Nonempty) := by
  intro η_fill η P
  obtain ⟨Qv, hLift, _, _, _, _, ⟨k_init⟩, _, hFull, _, _, _⟩ :=
    cdxUltra25_positiveJoint_actual_nonempty_stage1
  obtain ⟨Qv', hLift', k₀, a_dp, b_dp, hFull', hab_ne, hab_hit⟩ :=
    childALead_05_whitney_kink_preserves_v5_and_extraFull Qv hLift hFull k_init
  obtain ⟨oc⟩ := sub24_outwardCaps_uncond Qv' hLift' hFull'
  obtain ⟨probe⟩ := sub24_exists_foreignBaseProbe Qv' hLift' hFull'
  let Z_sub24 : Set Euc4 := s24cAngZoneUnion Qv'
  have hZ24_cl := s24cAngZoneUnion_isClosed Qv' hFull'.cornerChart_lf
  have hZ24_whit := s24cAngZoneUnion_disj_whitney Qv' hLift'
  have hZ24_col := s24cAngZoneUnion_disj_collar Qv' hLift'
  obtain ⟨ε₀, hε₀, hSlabFill⟩ := sub24_slabClear_nativeFill_r1SlabQuarter Qv' hLift' hFull'
  let ε : SwarmV5.SwarmV4CapLabel Qv' → ℝ := fun i =>
    match i.2 with
    | Sum.inl _ => min (ε₀ i) (oc.toF3S2.deltaInjA i.1 / 2)
    | Sum.inr _ => ε₀ i
  have hε_bounds : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4 := fun ⟨k, c⟩ => by
    cases c with
    | inl j => exact ⟨lt_min (hε₀ ⟨k, Sum.inl j⟩).1 (half_pos (oc.toF3S2.deltaInjA_pos k)),
        (min_le_left _ _).trans (hε₀ ⟨k, Sum.inl j⟩).2⟩
    | inr j => exact hε₀ ⟨k, Sum.inr j⟩
  have hε_le_ε₀ : ∀ i, ε i ≤ ε₀ i := fun ⟨k, c⟩ => by
    cases c with
    | inl j => exact min_le_left _ _
    | inr j => exact le_rfl
  have hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv' l⟩ ≤ oc.toF3S2.deltaInjA l / 2 :=
    fun l => min_le_right _ _
  let Z_core : Set Euc4 :=
    oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv'
  let Z_extra : Set Euc4 := Z_core ∪ Z_sub24
  have hZcore_cl : IsClosed Z_core :=
    (oc.toF3S2.carrierUnion_closed.union probe.hClosed).union
      (extra05E_crescentUnion_isClosed Qv' hLift' hFull')
  have hZextra_cl : IsClosed Z_extra := hZcore_cl.union hZ24_cl
  have hZextra_whit : ∀ k : Qv'.Q.S.κ, Disjoint (Set.range (Qv'.Q.S.whitney k).core) Z_extra := fun k =>
    (((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_whitney m k).symm
          (oc.toF3S2.clean.capB_disj_whitney m k).symm).union_right
      (probe.hDisj_whitney k)).union_right
      (extra05E_crescentUnion_disj_whitney Qv' hLift' k)).union_right
      (hZ24_whit k)
  have hZextra_col : ∀ k : Qv'.Q.S.κ, Disjoint (Set.range (Qv'.Q.S.outerCollar k).collarMap) Z_extra := fun k =>
    (((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_collar m k).symm
          (oc.toF3S2.clean.capB_disj_collar m k).symm).union_right
      (probe.hDisj_collar k)).union_right
      (extra05E_crescentUnion_disj_collar Qv' hLift' k)).union_right
      (hZ24_col k)
  obtain ⟨S1', hClear⟩ := v0d_sub1_stage1NeckHandoffV3_closedLoc_uncond
    η_fill Qv' hLift' ε (fun i => (hε_bounds i).1) Z_extra hZextra_cl hZextra_whit hZextra_col
  let F := extra05E_combinedCapFamily hε_bounds S1'
    (fun x => ⟨(hClear.1.1.1 x).2.2.2.1, (hClear.1.1.1 x).2.2.2.2⟩)
  let F₀ : SwarmV5.SwarmSelectedParSubcapFamily Qv' ε₀ := {
    Idx := F.Idx, label := F.label, finite_fiber := F.finite_fiber,
    sgn := F.sgn, offset := F.offset, width := F.width,
    offset_le := F.offset_le,
    offset_lt := fun a => lt_of_lt_of_le (F.offset_lt a) (hε_le_ε₀ (F.label a)),
    width_pos := F.width_pos, width_le := F.width_le
  }
  obtain ⟨pair, Z_slab, hZsl_cl, hZsl_disj, hZsl_disc⟩ := hSlabFill F₀
  have hCar_sub : oc.toF3S2.clean.carrierUnion ⊆ Z_extra :=
    Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)
  have hProbe_sub : probe.Z_probe ⊆ Z_extra :=
    Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_left)
  have hCresc_sub : extra05E_crescentUnion Qv' ⊆ Z_extra :=
    Set.subset_union_right.trans Set.subset_union_left
  have hAng_sub : s24cAngZoneUnion Qv' ⊆ Z_extra := Set.subset_union_right
  have hClear_car : P1AStage4Stage1Clear ε oc.toF3S2.clean.carrierUnion S1' :=
    extra05E_stage1Clear_mono_Z hCar_sub hClear.1.1
  have hS1_f3s2 : F3S2Stage1ClearHyp oc.toF3S2.clean ε S1' := {
    par_bounds := hClear_car.1
    tor_exact_clear := hClear_car.2.1
    kind_clear := hClear_car.2.2.1
    extra_clear := hClear_car.2.2.2.1
    retained_disj_outCaps := hClear_car.2.2.2.2.1
    retained_disj_origCaps := hClear_car.2.2.2.2.2
  }
  have hS1_probe : ∀ l, Disjoint (S1'.B.swarmRetainedBase S1'.ρ l) probe.Z_probe :=
    fun l => (hClear.1.1.2.2.2.2.1 l).mono_right hProbe_sub
  have hS1_ang : SwarmV5Geom.SwarmV5GeomStage1ExtraClear S1' (s24cAngZoneUnion Qv') :=
    (extra05E_stage1Clear_mono_Z hAng_sub hClear.1.1).2.2.2.1
  obtain ⟨sph⟩ := s24c_exists_round1Spheres_all Qv' hLift' hFull' oc probe S1'
    hS1_f3s2 hS1_probe hS1_ang (fun _ => ∅)
    (fun _ => isClosed_empty) (fun _ => disjoint_empty _)
    (fun _ => disjoint_empty _) (fun _ => disjoint_empty _)
  obtain ⟨C0⟩ := sub24_stage0_clean_family_exists Qv' hLift' hFull' oc hε_bounds hεA S1'
    hClear_car pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  obtain ⟨B⟩ := s24c_stageB_collar_and_raw_fill Qv' hLift' hFull' oc S1' hClear_car C0
  obtain ⟨D_sub⟩ := cdx24_stepE1_innerHits_empty_of_parTorSweepStep Qv' hLift' hFull' oc probe
    hCar_sub hProbe_sub hCresc_sub S1' hClear C0 B sph
    (cdx24_parTorSweepStep_of_wallPreclear cdx24_twoWallPreclear_uncond Qv' hLift' hFull' oc probe
      hCar_sub hProbe_sub hCresc_sub S1' hClear sph)
  let D := sub24_innerHits_to_s24c D_sub
  obtain ⟨i₁, i₂, _, _, hParOr⟩ := cdxUltra25_positiveJoint_stage1_collision_forces_parallel S1'
    (k := k₀) (l := k₀) (u := a_dp) (v := b_dp)
    (fun h => hab_ne (congrArg Prod.snd h)) hab_hit
  obtain ⟨j₀, hj₀_par⟩ : ∃ j₀ : Fin (S1'.C k₀).g, S1'.isParTorus k₀ j₀ := by
    rcases hParOr with h1 | h2
    · exact ⟨i₁, h1⟩
    · exact ⟨i₂, h2⟩
  obtain ⟨hg, _⟩ := S1'.stage1_basis_props k₀
  have hpos : 0 < (S1'.T k₀).stage.toThickened.genus := by rw [hg]; exact (S1'.C k₀).hg
  refine ⟨Qv', hLift', oc, probe, ε, S1', k₀, j₀, hj₀_par, hpos, hFull', hε_bounds, hεA,
    v0Stage1ClearV3_closedLoc_mono_Z subset_union_left hClear, ?_⟩
  by_cases hGood : ∀ i, (cdx24WhitneyBHitParams D i).Nonempty →
      Disjoint ((D.W i).wCore '' parabLens2D) (cdx24ExactClosedParGuardUnion Qv')
  · left
    apply cdx24_exact_sep_of_Bhit_core_clear hFull' hClear_car hZsl_cl hZsl_disj isClosed_empty D
    rintro i ⟨l, p, v, hp, he⟩
    exact hGood i ⟨p, l, v, hp, he⟩
  · right
    push Not at hGood
    obtain ⟨i, hHit, hCont⟩ := hGood
    obtain ⟨y, ⟨p, hp, rfl⟩, hy⟩ := Set.not_disjoint_iff.mp hCont
    exact ⟨Z_slab, C0, B, D, i, hZsl_cl, hZsl_disj, (B.parIdx i).1.2.2, hHit, ⟨p, hp, hy⟩⟩

end WhitneyKinkAndParallelUpstream

/-! ## Section 3: All-Case-A Puncture Selection + Balanced-2-Kink `Cdx25P1_52` Validation -/

section CaseABalancedKinkCdx25P152

/-- Any all-Case-A puncture selection `(G, Sel, hCaseA)` forces `G` to have ZERO B–B hits
(neither B–B cross-hits nor B-branch self-hits). -/
theorem childALead_05_no_BB_hits_of_caseA_selection
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Cdx25p1CorridorGenericFamily sep}
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) :
    ∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u v : ClosedD2),
      x.2.1.isRight = true → y.2.1.isRight = true → (x, u) ≠ (y, v) →
      (G.C x).disc.core u ≠ (G.C y).disc.core v := by
  intro x y u v hx hy hne hEq
  have hnot_x : u ∉ Sel.P x := by
    intro hu
    have huniq := Sel.partner_unique x ⟨u, hu⟩ y v ((Sel.partner_hit x ⟨u, hu⟩).symm.trans hEq)
    rcases huniq with h1 | h2
    · exact hne h1.symm
    · have hA := hCaseA ⟨x, u, hu⟩
      have h1 : (Sel.partner x ⟨u, hu⟩).1 = y := (congrArg Prod.fst h2).symm
      rw [h1, hy] at hA; exact Bool.false_ne_true hA.symm
  have hnot_y : v ∉ Sel.P y := by
    intro hv
    have huniq := Sel.partner_unique y ⟨v, hv⟩ x u ((Sel.partner_hit y ⟨v, hv⟩).symm.trans hEq.symm)
    rcases huniq with h1 | h2
    · exact hne h1
    · have hA := hCaseA ⟨y, v, hv⟩
      have h1 : (Sel.partner y ⟨v, hv⟩).1 = x := (congrArg Prod.fst h2).symm
      rw [h1, hx] at hA; exact Bool.false_ne_true hA.symm
  by_cases hxy : x = y
  · subst hxy
    exact Sel.self_inj_off_P x u v hnot_x hnot_y (fun h => hne (by rw [h])) hEq
  · exact Sel.pair_disj_off_P x y hxy u v hnot_x hnot_y hEq

/-- A-before-B strict total order on `SwarmOblig2BParBranchIdx × ClosedD2`: every A-branch precedes
every B-branch, and within the same parity follows `extra05E_hitLt`. -/
private def childALead05_caseAHitLt
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g}
    (enum : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq → ℕ)
    (a b : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq × ClosedD2) : Prop :=
  (a.1.2.1.isRight = false ∧ b.1.2.1.isRight = true) ∨
    (a.1.2.1.isRight = b.1.2.1.isRight ∧ extra05E_hitLt enum a b)

private lemma childALead05_caseAHitLt_asymm
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g}
    {enum : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq → ℕ}
    {a b : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq × ClosedD2}
    (h1 : childALead05_caseAHitLt enum a b) (h2 : childALead05_caseAHitLt enum b a) : False := by
  rcases h1 with ⟨ha, hb⟩ | ⟨heq, hlt⟩ <;> rcases h2 with ⟨hb', ha'⟩ | ⟨heq', hlt'⟩
  · rw [ha] at ha'; exact Bool.false_ne_true ha'
  · rw [ha, hb] at heq'; exact Bool.false_ne_true heq'.symm
  · rw [hb', ha'] at heq; exact Bool.false_ne_true heq.symm
  · exact extra05E_hitLt_asymm hlt hlt'

private lemma childALead05_caseAHitLt_trichotomy
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g}
    {enum : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq → ℕ}
    (henum : Function.Injective enum)
    {a b : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq × ClosedD2} (hne : a ≠ b) :
    childALead05_caseAHitLt enum a b ∨ childALead05_caseAHitLt enum b a := by
  cases ha : a.1.2.1.isRight <;> cases hb : b.1.2.1.isRight
  · rcases extra05E_hitLt_trichotomy henum hne with h | h
    · exact Or.inl (Or.inr ⟨by rw [ha, hb], h⟩)
    · exact Or.inr (Or.inr ⟨by rw [ha, hb], h⟩)
  · exact Or.inl (Or.inl ⟨ha, hb⟩)
  · exact Or.inr (Or.inl ⟨hb, ha⟩)
  · rcases extra05E_hitLt_trichotomy henum hne with h | h
    · exact Or.inl (Or.inr ⟨by rw [ha, hb], h⟩)
    · exact Or.inr (Or.inr ⟨by rw [ha, hb], h⟩)

/-- **Canonical All-Case-A Puncture Selection for Any B–B-Hit-Free Generic Cap Family**:
Whenever `G` has zero B–B hits, choosing the partner by the A-before-B strict total order produces
a valid `Sel : Extra05EPunctureSelection G` with every partner on an A-branch (`hCaseA`). -/
theorem childALead_05_caseA_select_of_no_BB_hits
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    (G : Cdx25p1CorridorGenericFamily sep)
    (hNoBB : ∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u v : ClosedD2),
      x.2.1.isRight = true → y.2.1.isRight = true → (x, u) ≠ (y, v) →
      (G.C x).disc.core u ≠ (G.C y).disc.core v) :
    ∃ Sel : Extra05EPunctureSelection G,
      ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false := by
  classical
  let Idx := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let Pset (x : Idx) : Set ClosedD2 :=
    {u : ClosedD2 | ∃ (y : Idx) (v : ClosedD2),
      childALead05_caseAHitLt G.enum (y, v) (x, u) ∧ (G.C x).disc.core u = (G.C y).disc.core v}
  have hNear_fin (x : Idx) :
      {y : Idx | (Set.range (G.C y).disc.framing ∩ Set.range (G.C x).disc.framing).Nonempty}.Finite :=
    extra05E_lf_finite_inter_compact G.lf (isCompact_range (G.C x).disc.framing.continuous)
  have hPset_fin (x : Idx) : (Pset x).Finite := by
    let Near := {y : Idx | (Set.range (G.C y).disc.framing ∩ Set.range (G.C x).disc.framing).Nonempty}
    have hSub : Pset x ⊆
        (Prod.fst '' {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (G.C x).disc.core p.1 = (G.C x).disc.core p.2}) ∪
        (⋃ y ∈ Near, if x = y then (∅ : Set ClosedD2) else
          Prod.fst '' {p : ClosedD2 × ClosedD2 | (G.C x).disc.core p.1 = (G.C y).disc.core p.2}) := by
      rintro u ⟨y, v, hlt, hEq⟩
      by_cases hxy : x = y
      · subst hxy
        have huv : u ≠ v := fun h => by subst h; exact childALead05_caseAHitLt_asymm hlt hlt
        exact Or.inl ⟨(u, v), ⟨huv, hEq⟩, rfl⟩
      · have hyN : y ∈ Near :=
          ⟨(G.C x).disc.core u,
            (G.C y).disc.range_core_subset ⟨v, hEq.symm⟩,
            (G.C x).disc.range_core_subset ⟨u, rfl⟩⟩
        refine Or.inr (mem_iUnion₂.mpr ⟨y, hyN, ?_⟩)
        simp only [hxy, ↓reduceIte]; exact ⟨(u, v), hEq, rfl⟩
    refine ((G.self_fin x).image Prod.fst |>.union ((hNear_fin x).biUnion fun y _ => ?_)).subset hSub
    split_ifs with hxy
    · exact Set.finite_empty
    · exact (G.pair_fin x y hxy).image Prod.fst
  let P_fn (x : Idx) : Finset ClosedD2 := (hPset_fin x).toFinset
  have hmemP {x : Idx} {u : ClosedD2} : u ∈ P_fn x ↔ u ∈ Pset x := Set.Finite.mem_toFinset (hPset_fin x)
  have hP_ex (x : Idx) (u : P_fn x) :
      ∃ q : Idx × ClosedD2, childALead05_caseAHitLt G.enum q (x, u.1) ∧
        (G.C x).disc.core u.1 = (G.C q.1).disc.core q.2 := by
    obtain ⟨y, v, hlt, hEq⟩ := hmemP.mp u.2; exact ⟨(y, v), hlt, hEq⟩
  let partner (x : Idx) (u : P_fn x) : Idx × ClosedD2 := (hP_ex x u).choose
  have hpart_lt (x : Idx) (u : P_fn x) : childALead05_caseAHitLt G.enum (partner x u) (x, u.1) :=
    (hP_ex x u).choose_spec.1
  have hpart_hit (x : Idx) (u : P_fn x) :
      (G.C x).disc.core u.1 = (G.C (partner x u).1).disc.core (partner x u).2 :=
    (hP_ex x u).choose_spec.2
  have hpart_ne (x : Idx) (u : P_fn x) : (x, u.1) ≠ partner x u := fun h => by
    have hlt := hpart_lt x u; rw [← h] at hlt; exact childALead05_caseAHitLt_asymm hlt hlt
  have hpart_unique (x : Idx) (u : P_fn x) (z : Idx) (w : ClosedD2)
      (hEq : (G.C (partner x u).1).disc.core (partner x u).2 = (G.C z).disc.core w) :
      (z, w) = (x, u.1) ∨ (z, w) = partner x u := by
    by_contra h; push Not at h
    exact G.no_triple x (partner x u).1 z u.1 (partner x u).2 w
      (hpart_ne x u) (Ne.symm h.1) (Ne.symm h.2) (hpart_hit x u) ((hpart_hit x u).trans hEq)
  let Sel : Extra05EPunctureSelection G := {
    P := P_fn
    P_lt_rcol := fun x u hu => by
      obtain ⟨y, v, hlt, hEq⟩ := hmemP.mp hu
      by_cases hxy : x = y
      · subst hxy
        have huv : u ≠ v := fun h => by subst h; exact childALead05_caseAHitLt_asymm hlt hlt
        exact (G.hit_lt_rcol_self x u v huv hEq).1
      · exact (G.hit_lt_rcol_pair x y hxy u v hEq).1
    partner := partner
    partner_hit := hpart_hit
    partner_ne := hpart_ne
    partner_not_P := fun x u hmem => by
      obtain ⟨z, w, hlt_zw, hEq_zw⟩ := hmemP.mp hmem
      rcases hpart_unique x u z w hEq_zw with hzx | hzp
      · rw [hzx] at hlt_zw; exact childALead05_caseAHitLt_asymm hlt_zw (hpart_lt x u)
      · rw [hzp] at hlt_zw; exact childALead05_caseAHitLt_asymm hlt_zw hlt_zw
    partner_lt_rcol := fun x u => by
      by_cases hxy : x = (partner x u).1
      · have huv : u.1 ≠ (partner x u).2 := fun h => hpart_ne x u (Prod.ext hxy h)
        have hEq : (G.C x).disc.core u.1 = (G.C x).disc.core (partner x u).2 := by
          have := hpart_hit x u; rwa [← hxy] at this
        simpa [← hxy] using (G.hit_lt_rcol_self x u.1 (partner x u).2 huv hEq).2
      · exact (G.hit_lt_rcol_pair x (partner x u).1 hxy u.1 (partner x u).2 (hpart_hit x u)).2
    partner_transv := fun x u => by
      by_cases hxy : x = (partner x u).1
      · have huv : u.1 ≠ (partner x u).2 := fun h => hpart_ne x u (Prod.ext hxy h)
        have hEq : (G.C x).disc.core u.1 = (G.C x).disc.core (partner x u).2 := by
          have := hpart_hit x u; rwa [← hxy] at this
        have htr := G.self_tr x u.1 (partner x u).2 huv hEq
        have hmap : discCoreMap4D (G.C (partner x u).1).disc = discCoreMap4D (G.C x).disc := by
          rw [← hxy]
        rwa [hmap]
      · exact G.pair_tr x (partner x u).1 hxy u.1 (partner x u).2 (hpart_hit x u)
    partner_unique := hpart_unique
    self_inj_off_P := fun x u v hu hv huv hEq => by
      rcases childALead05_caseAHitLt_trichotomy G.enum_inj
          (show (x, u) ≠ (x, v) from fun h => huv (congrArg Prod.snd h)) with hlt | hlt
      · exact hv (hmemP.mpr ⟨x, u, hlt, hEq.symm⟩)
      · exact hu (hmemP.mpr ⟨x, v, hlt, hEq⟩)
    pair_disj_off_P := fun x y hxy u v hu hv hEq => by
      rcases childALead05_caseAHitLt_trichotomy G.enum_inj
          (show (x, u) ≠ (y, v) from fun h => hxy (congrArg Prod.fst h)) with hlt | hlt
      · exact hv (hmemP.mpr ⟨x, u, hlt, hEq.symm⟩)
      · exact hu (hmemP.mpr ⟨y, v, hlt, hEq⟩)
    partner_set_fin := fun y => by
      let Near := {x : Idx | (Set.range (G.C x).disc.framing ∩ Set.range (G.C y).disc.framing).Nonempty}
      have hSub : {v : ClosedD2 | ∃ (x : Idx) (u : P_fn x), partner x u = (y, v)} ⊆
          (Prod.snd '' {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (G.C y).disc.core p.1 = (G.C y).disc.core p.2}) ∪
          (⋃ x ∈ Near, if x = y then (∅ : Set ClosedD2) else
            Prod.snd '' {p : ClosedD2 × ClosedD2 | (G.C x).disc.core p.1 = (G.C y).disc.core p.2}) := by
        rintro v ⟨x, u, hEqP⟩
        have hhit : (G.C x).disc.core u.1 = (G.C y).disc.core v := by
          have := hpart_hit x u; rwa [hEqP] at this
        by_cases hxy : x = y
        · subst hxy
          have huv : u.1 ≠ v := fun h => hpart_ne x u (by rw [hEqP, h])
          exact Or.inl ⟨(u.1, v), ⟨huv, hhit⟩, rfl⟩
        · have hxN : x ∈ Near :=
            ⟨(G.C x).disc.core u.1,
              (G.C x).disc.range_core_subset ⟨u.1, rfl⟩,
              (G.C y).disc.range_core_subset ⟨v, hhit.symm⟩⟩
          refine Or.inr (mem_iUnion₂.mpr ⟨x, hxN, ?_⟩)
          simp only [hxy, ↓reduceIte]; exact ⟨(u.1, v), hhit, rfl⟩
      refine ((G.self_fin y).image Prod.snd |>.union ((hNear_fin y).biUnion fun x _ => ?_)).subset hSub
      split_ifs with hxy
      · exact Set.finite_empty
      · exact (G.pair_fin x y hxy).image Prod.snd
  }
  refine ⟨Sel, fun p => ?_⟩
  cases hR : (Sel.partner p.1 p.2).1.2.1.isRight
  · rfl
  · exfalso
    have hlt := hpart_lt p.1 p.2
    have hxR : p.1.2.1.isRight = true := by
      rcases hlt with ⟨hF, _⟩ | ⟨hEqR, _⟩
      · rw [hR] at hF; exact (Bool.false_ne_true hF.symm).elim
      · exact hEqR.symm.trans hR
    exact hNoBB p.1 (Sel.partner p.1 p.2).1 p.2.1 (Sel.partner p.1 p.2).2 hxR hR
      (hpart_ne p.1 p.2) (hpart_hit p.1 p.2)

/-- **Msg 33 §2 Direct Balanced-2-Kink Derivation of `p : S2BPuncIdx Sel'` → Full `Cdx25P1_52` Validation**:
On ANY `ClosedLoc` `(Qv, hLift, hFull, outCaps, probe, ε, S1, sep)` carrying `S1.isParTorus k j`
and ANY B–B-hit-free generic family `G : Cdx25p1CorridorGenericFamily sep` (in particular, ANY
all-Case-A `(G, Sel, hCaseA)`, even with `Sel.P = ∅`!):
1. Picks the explicit A-branch `x_A` (`x_A.2.1.isRight = false`) and certifies the REAL nonempty
   core obstacle `(s2bZcore sep x_A).Nonempty` (`GPTLead32PositiveObstacle4D`),
2. Inserts a balanced local 2-kink (`exists_cap_insert_balanced_2kink_4d`) on `G.C x_A` respecting
   ALL real obstacles (`s2bZopen Qv S1`, `s2bZcore sep`, `s2bInitCap sep`) and keeping zero B–B hits,
3. Constructs `(G', Sel', hCaseA')` with a **DERIVED** actual Stage-2 puncture `p : S2BPuncIdx Sel'`
   (`p.1 = x_A`, ZERO externally postulated `p`!), and
4. Directly feeds `(G', Sel', hCaseA', p)` into compiled
   `Cdx25P1_52.cdx25p1_positive_actual_childA_and_meridian_endpoints`, validating the entire
   `(D, j, CA, 0 < (D.B.branch p.1).g, PathSpec, OutCor, coreEntry, Sph, A, Cdx25BWideExitReady)`
   payload on that identical selected wide body `D`! -/
theorem childALead_05_kink_branchA_of_no_BB_hits_fires_cdx25p1_52
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g} (hpar : S1.isParTorus k j)
    (G : Cdx25p1CorridorGenericFamily sep)
    (hNoBB : ∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u v : ClosedD2),
      x.2.1.isRight = true → y.2.1.isRight = true → (x, u) ≠ (y, v) →
      (G.C x).disc.core u ≠ (G.C y).disc.core v) :
    ∃ (G' : Cdx25p1CorridorGenericFamily sep) (Sel' : Extra05EPunctureSelection G')
      (p : S2BPuncIdx Sel'),
      (∀ q : S2BPuncIdx Sel', (Sel'.partner q.1 q.2).1.2.1.isRight = false) ∧
      p.1.2.1.isRight = false ∧
      (s2bZcore sep p.1).Nonempty ∧
      ∃ (D : CdxUltra25SelectedWideBodyData Sel') (j_g : Fin (D.Body.branch p.1).genus)
        (CA : Extra05ESub25ChildAData D.Body),
        cdx25p1_selectedPunc D p.1 j_g = p ∧
        0 < (D.B.branch p.1).g ∧
        Nonempty (Cdx25p1ChildAPathSpec D.Body) ∧
        Nonempty (Sub25SealOutCorBodyCert D.Body) ∧
        (∀ z (l : Fin (D.B.branch z).g), CdxUltra25WideCoreEntryCap D.B z ((D.B.branch z).bA l)) ∧
        let i : Cdx25p1SelectedBodyPuncIdx D := ⟨p.1, j_g⟩
        let t := cdx25p1_selectedPartnerTorus D i
        ∃ (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
            (⋃ z, (D.B.branch z).bodyEnv) t.1)
          (a : Euc 2) (δ R d : ℝ) (A : Cdx25B2RegularAnnulus M),
          0 < δ ∧ 1 < R ∧
          (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = Sph.b_punc.map q) ∧
          (∀ q : attachingRegion,
            A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              (S1.B.base t.1).F (S1.ρ t.1)
                (euc2ProdToEuc4 (a + δ • q.1.2.1, R • q.1.1.1))) ∧
          Disjoint (A.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs D.B p.1) ∧
          Disjoint (A.F '' cdx25B_annulus)
            (stage3WhitneyObstacle P Qv.Q.S.F' ∪
              ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
          Disjoint (A.F '' cdx25B_annulus)
            (Sph.D_sph.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) ∧
          HasControlDiameter r (cdx25B_directIncomingRadius η_fill) (A.F '' cdx25B_annulus) ∧
          Cdx25BWideExitReady D.B p.1 (D.f p.1 j_g) Sph d ∧
          Disjoint (cdx25p1_nativeExit D i d '' cdx25B_annulus)
            (cdx25p1_actualChildAFullUnion D CA) ∧
          Disjoint (cdx25p1_nativeExit D i d '' cdx25B_annulus)
            (A.F '' cdx25B_annulus) := by
  classical
  let I := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let jT : Fin (S1.T k).stage.toThickened.genus := j.cast (sep.hG_eq k).symm
  have hpar' : S1.isParTorus k (jT.cast (sep.hG_eq k)) := by simpa [jT] using hpar
  let x : I := ⟨k, ⟨Sum.inl jT, hpar'⟩⟩
  have hx_isA : x.2.1.isRight = false := rfl
  let D := G.C x
  -- Find an interior non-DP point `u₀` on `G.C x`:
  let SelfBad : Set (Euc 2) := (fun p : ClosedD2 × ClosedD2 => (p.1 : Euc 2)) ''
    {p | p.1 ≠ p.2 ∧ D.disc.core p.1 = D.disc.core p.2}
  let CrossBad : Set (Euc 2) := Subtype.val ''
    {u : ClosedD2 | ∃ y : I, y ≠ x ∧ D.disc.core u ∈ Set.range (G.C y).disc.core}
  have hSelfFin : SelfBad.Finite := (G.self_fin x).image _
  have hCrossFin : CrossBad.Finite := (cdxUltra25B_otherCoreParameters_finite (G := G) x).image _
  have hInf : (Metric.ball (0 : Euc 2) (1 / 2)).Infinite := by
    apply ((Set.Ioo_infinite (show (0 : ℝ) < 1 / 2 by norm_num)).image
      (f := fun t : ℝ => WithLp.toLp 2 ![t, 0])
      (fun a _ b _ h => by simpa using congrArg (fun z : Euc 2 => z 0) h)).mono
    rintro _ ⟨t, ht, rfl⟩
    rw [mem_ball_zero_iff]
    have hsq : ‖WithLp.toLp 2 ![t, (0 : ℝ)]‖ ^ 2 = t ^ 2 := by rw [euc2_norm_sq_expand]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![t, (0 : ℝ)]), ht.1, ht.2]
  obtain ⟨u₀, huHalf, huBad⟩ := (hInf.sdiff (hSelfFin.union hCrossFin)).nonempty
  have huNorm : ‖u₀‖ < 1 / 2 := mem_ball_zero_iff.mp huHalf
  have huOpen : u₀ ∈ OpenD2 := mem_ball_zero_iff.mpr (huNorm.trans (by norm_num))
  let u : ClosedD2 := ⟨u₀, ball_subset_closedBall huOpen⟩
  have hNoSelf (v : ClosedD2) (hv : (v : Euc 2) ≠ u₀) : D.disc.core v ≠ D.disc.core u := fun h =>
    huBad (Or.inl ⟨(u, v), ⟨fun hm => hv (congrArg Subtype.val hm.symm), h.symm⟩, rfl⟩)
  let Other := ⋃ y : {y : I // y ≠ x}, Set.range (G.C y.1).disc.core
  let Outer := D.disc.core '' {v : ClosedD2 | G.r_col x ≤ ‖(v : Euc 2)‖}
  let Z := ((s2bZopen Qv S1 ∪ s2bZcore sep x) ∪ Other) ∪ Outer
  have hOpenCl : IsClosed (s2bZopen Qv S1) :=
    (((s2b_stage1_thickening_lf S1).isClosed_iUnion fun l =>
      (S1.T l).stage.toThickened.isCompact_thickening.isClosed).union
      (v0Stage4Obs_isClosed Qv hLift)).union (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hCoreCl : IsClosed (s2bZcore sep x) :=
    (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 x.1).union (s2b_isClosed_iUnion_MA1_exactDualCore sep)
  have hOtherCl : IsClosed Other :=
    ((G.lf.subset fun i => (G.C i).disc.range_core_subset).comp_injective
      Subtype.val_injective).isClosed_iUnion fun y =>
        (isCompact_range (G.C y.1).disc.core.continuous).isClosed
  have hOuterCl : IsClosed Outer :=
    ((isClosed_le continuous_const continuous_subtype_val.norm).isCompact.image
      D.disc.core.continuous).isClosed
  have hZCl : IsClosed Z := ((hOpenCl.union hCoreCl).union hOtherCl).union hOuterCl
  have huAvoid : D.disc.core u ∉ Z := by
    rintro (((ho | hc) | ht) | hb)
    · exact G.open_disj x u huOpen ho
    · exact Set.disjoint_left.mp (G.core_disj x) ⟨u, rfl⟩ hc
    · obtain ⟨y, hy⟩ := mem_iUnion.mp ht
      exact huBad (Or.inr ⟨u, ⟨y.1, y.2, hy⟩, rfl⟩)
    · obtain ⟨v, hv, heq⟩ := hb
      by_cases hvu : (v : Euc 2) = u₀
      · change G.r_col x ≤ ‖(v : Euc 2)‖ at hv; rw [hvu] at hv; linarith [(G.hr_col x).1]
      · exact hNoSelf v hvu heq
  obtain ⟨ρ, D', hρ, hρu, hFr, hCore, hOldAvoid, hNewAvoid, hSub, _, hTr, hFin, hNT, _, hHit⟩ :=
    cdxUltra25_exists_cap_insert_balanced_2kink_4d P.orient D (G.self_tr x) (G.self_fin x)
      (fun a b c hab hac hbc he => G.no_triple x x x a b c
        (fun h => hab (congrArg Prod.snd h)) (fun h => hac (congrArg Prod.snd h))
        (fun h => hbc (congrArg Prod.snd h)) he)
      huOpen hNoSelf hZCl huAvoid
  let C := Function.update G.C x D'
  have hCx : C x = D' := Function.update_self x D' G.C
  have hCne (i : I) (hi : i ≠ x) : C i = G.C i := Function.update_of_ne hi D' G.C
  let R := max (G.r_col x) ((‖u₀‖ + 2 * ρ + 1) / 2)
  have hR0 : G.r_col x ≤ R := le_max_left _ _
  have hRlt : R < 1 := max_lt (G.hr_col x).2 (by linarith)
  have hRsupport : ‖u₀‖ + 2 * ρ < R :=
    (show ‖u₀‖ + 2 * ρ < (‖u₀‖ + 2 * ρ + 1) / 2 by linarith).trans_le (le_max_right _ _)
  let rcol : I → ℝ := Function.update G.r_col x R
  have hrx : rcol x = R := Function.update_self x R G.r_col
  have hrne (i : I) (hi : i ≠ x) : rcol i = G.r_col i := Function.update_of_ne hi R G.r_col
  have hrge (i : I) : G.r_col i ≤ rcol i := by
    by_cases hi : i = x
    · subst i; rwa [hrx]
    · rw [hrne i hi]
  have hFrOut (v : Euc 2) (hv : R ≤ ‖v‖) : 2 * ρ ≤ ‖v - u₀‖ := by
    have ht := norm_add_le (v - u₀) u₀; rw [sub_add_cancel] at ht; linarith
  have hCrossNew (y : I) (hy : y ≠ x) (a b : ClosedD2)
      (he : D'.disc.core a = (G.C y).disc.core b) :
      D.disc.core a = (G.C y).disc.core b ∧ ρ < ‖(a : Euc 2) - u₀‖ := by
    have hge : ρ ≤ ‖(a : Euc 2) - u₀‖ := by
      by_contra! hlt
      exact hNewAvoid a hlt (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨y, hy⟩, b, he.symm⟩)))
    have he' := (hCore a hge).symm.trans he
    refine ⟨he', ?_⟩
    by_contra! hle
    exact hOldAvoid a hle (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨y, hy⟩, b, he'.symm⟩)))
  have hCrossOld (y : I) (hy : y ≠ x) (a b : ClosedD2)
      (he : D.disc.core a = (G.C y).disc.core b) :
      D'.disc.core a = (G.C y).disc.core b := by
    have hgt : ρ < ‖(a : Euc 2) - u₀‖ := by
      by_contra! hle
      exact hOldAvoid a hle (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨y, hy⟩, b, he.symm⟩)))
    exact (hCore a hgt.le).trans he
  have hPairEq (i j : I) (hij : i ≠ j) (a b : ClosedD2) :
      (C i).disc.core a = (C j).disc.core b ↔ (G.C i).disc.core a = (G.C j).disc.core b := by
    by_cases hi : i = x
    · subst i; rw [hCx, hCne j (Ne.symm hij)]
      exact ⟨fun h => (hCrossNew j (Ne.symm hij) a b h).1, hCrossOld j (Ne.symm hij) a b⟩
    · by_cases hj : j = x
      · subst j; rw [hCne i hi, hCx]
        exact ⟨fun h => (hCrossNew i hi b a h.symm).1.symm, fun h => (hCrossOld i hi b a h.symm).symm⟩
      · rw [hCne i hi, hCne j hj]
  have hRestore (i j : I) (hij : i ≠ j) (a b : ClosedD2)
      (he : (C i).disc.core a = (C j).disc.core b) :
      (C i).disc.core a = (G.C i).disc.core a := by
    by_cases hi : i = x
    · subst i; rw [hCx, hCne j (Ne.symm hij)] at he; rw [hCx]
      exact hCore a (hCrossNew j (Ne.symm hij) a b he).2.le
    · rw [hCne i hi]
  have hNhds (y : I) (hy : y ≠ x) (a b : ClosedD2)
      (he : D'.disc.core a = (G.C y).disc.core b) :
      discCoreMap4D D'.disc =ᶠ[𝓝 a.1] discCoreMap4D D.disc := by
    obtain ⟨he', hgt⟩ := hCrossNew y hy a b he
    have hO : IsOpen (OpenD2 ∩ {q : Euc 2 | ρ < ‖q - u₀‖}) :=
      isOpen_ball.inter (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
    have hao : (a : Euc 2) ∈ OpenD2 := mem_ball_zero_iff.mpr
      ((G.hit_lt_rcol_pair x y (Ne.symm hy) a b he').1.trans (G.hr_col x).2)
    filter_upwards [hO.mem_nhds ⟨hao, hgt⟩] with q ⟨hq, hqgt⟩
    rw [discCoreMap4D_eq_core D'.disc ⟨q, ball_subset_closedBall hq⟩,
      discCoreMap4D_eq_core D.disc ⟨q, ball_subset_closedBall hq⟩]
    exact hCore ⟨q, ball_subset_closedBall hq⟩ hqgt.le
  have hNewSelfBound (a b : ClosedD2) (hab : a ≠ b)
      (he : D'.disc.core a = D'.disc.core b) : ‖(a : Euc 2)‖ < R := by
    by_contra! hge
    have ha := hFrOut a.1 hge
    have ha' := hCore a (by linarith)
    by_cases hb : ρ ≤ ‖(b : Euc 2) - u₀‖
    · have he' := ha'.symm.trans (he.trans (hCore b hb))
      exact (not_lt_of_ge (hR0.trans hge)) (G.hit_lt_rcol_self x a b hab he').1
    · exact hNewAvoid b (lt_of_not_ge hb) (Or.inr ⟨a, hR0.trans hge, ha'.symm.trans he⟩)
  let G' : Cdx25p1CorridorGenericFamily sep := {
    C := C
    r_col := rcol
    hr_col := fun i => by
      refine ⟨(G.hr_col i).1.trans (hrge i), ?_⟩
      by_cases hi : i = x
      · subst i; rw [hrx]; exact hRlt
      · rw [hrne i hi]; exact (G.hr_col i).2
    sub := fun i => by
      by_cases hi : i = x
      · subst i; rw [hCx]; exact hSub.trans (G.sub x)
      · rw [hCne i hi]; exact G.sub i
    collar := fun i p hp => by
      by_cases hi : i = x
      · subst i; rw [hrx] at hp; rw [hCx, hFr p (hFrOut _ hp)]; exact G.collar x p (hR0.trans hp)
      · rw [hCne i hi]; exact G.collar i p ((hrge i).trans hp)
    open_disj := fun i a ha => by
      by_cases hi : i = x
      · subst i; rw [hCx]
        by_cases hg : ρ ≤ ‖(a : Euc 2) - u₀‖
        · rw [hCore a hg]; exact G.open_disj x a ha
        · exact fun hz => hNewAvoid a (lt_of_not_ge hg) (Or.inl (Or.inl (Or.inl hz)))
      · rw [hCne i hi]; exact G.open_disj i a ha
    core_disj := fun i => by
      by_cases hi : i = x
      · subst i; rw [hCx, Set.disjoint_left]; rintro z ⟨a, rfl⟩ hz
        by_cases hg : ρ ≤ ‖(a : Euc 2) - u₀‖
        · exact Set.disjoint_left.mp (G.core_disj x) ⟨a, (hCore a hg).symm⟩ hz
        · exact hNewAvoid a (lt_of_not_ge hg) (Or.inl (Or.inl (Or.inr hz)))
      · rw [hCne i hi]; exact G.core_disj i
    self_tr := fun i a b hab he => by
      by_cases hi : i = x
      · subst i; rw [hCx] at he ⊢; exact hTr a b hab he
      · rw [hCne i hi] at he ⊢; exact G.self_tr i a b hab he
    pair_tr := fun i j hij a b he => by
      have he' := (hPairEq i j hij a b).mp he
      by_cases hi : i = x
      · subst i; rw [hCx, hCne j (Ne.symm hij)] at he ⊢
        rw [manifoldTransverseSign4D_congr_nhds P.orient (hNhds j (Ne.symm hij) a b he) EventuallyEq.rfl]
        exact G.pair_tr x j hij a b he'
      · by_cases hj : j = x
        · subst j; rw [hCne i hi, hCx] at he ⊢
          rw [manifoldTransverseSign4D_congr_nhds P.orient EventuallyEq.rfl (hNhds i hi b a he.symm)]
          exact G.pair_tr i x hij a b he'
        · rw [hCne i hi, hCne j hj]; exact G.pair_tr i j hij a b he'
    no_triple := fun i j k_t a b c hab hac hbc he hf => by
      by_cases hij : i = j
      · subst j
        by_cases hik : i = k_t
        · subst k_t
          by_cases hi : i = x
          · subst i; rw [hCx] at he hf
            exact hNT a b c (fun h => hab (congrArg (Prod.mk x) h))
              (fun h => hac (congrArg (Prod.mk x) h))
              (fun h => hbc (congrArg (Prod.mk x) h)) he hf
          · rw [hCne i hi] at he hf; exact G.no_triple i i i a b c hab hac hbc he hf
        · have h1 := hRestore i k_t hik a c hf
          have h2 := hRestore i k_t hik b c (he.symm.trans hf)
          have h3 := hRestore k_t i (Ne.symm hik) c a hf.symm
          exact G.no_triple i i k_t a b c hab hac hbc
            (h1.symm.trans (he.trans h2)) (h1.symm.trans (hf.trans h3))
      · have h1 := hRestore i j hij a b he
        have h2 := hRestore j i (Ne.symm hij) b a he.symm
        by_cases hik : i = k_t
        · subst k_t
          have h3 := hRestore i j hij c b (hf.symm.trans he)
          exact G.no_triple i j i a b c hab hac hbc
            (h1.symm.trans (he.trans h2)) (h1.symm.trans (hf.trans h3))
        · have h3 := hRestore k_t i (Ne.symm hik) c a hf.symm
          exact G.no_triple i j k_t a b c hab hac hbc
            (h1.symm.trans (he.trans h2)) (h1.symm.trans (hf.trans h3))
    self_fin := fun i => by
      by_cases hi : i = x
      · subst i; rw [hCx]; exact hFin
      · rw [hCne i hi]; exact G.self_fin i
    pair_fin := fun i j hij => (G.pair_fin i j hij).subset fun p hp => (hPairEq i j hij p.1 p.2).mp hp
    hit_lt_rcol_self := fun i a b hab he => by
      by_cases hi : i = x
      · subst i; rw [hCx] at he; rw [hrx]
        exact ⟨hNewSelfBound a b hab he, hNewSelfBound b a hab.symm he.symm⟩
      · rw [hCne i hi] at he; rw [hrne i hi]; exact G.hit_lt_rcol_self i a b hab he
    hit_lt_rcol_pair := fun i j hij a b he => by
      obtain ⟨ha, hb⟩ := G.hit_lt_rcol_pair i j hij a b ((hPairEq i j hij a b).mp he)
      exact ⟨ha.trans_le (hrge i), hb.trans_le (hrge j)⟩
    lf := G.lf.subset fun i => by
      by_cases hi : i = x
      · subst i; rw [hCx]; exact hSub
      · rw [hCne i hi]
    enum := G.enum
    enum_inj := G.enum_inj
  }
  -- `G'` STILL has zero B–B hits because `x` is an A-branch (`x.2.1.isRight = false`)!
  have hNoBB' : ∀ (y z : I) (a b : ClosedD2),
      y.2.1.isRight = true → z.2.1.isRight = true → (y, a) ≠ (z, b) →
      (G'.C y).disc.core a ≠ (G'.C z).disc.core b := by
    intro y z a b hy hz hne
    have hyx : y ≠ x := fun h => by rw [h, hx_isA] at hy; exact Bool.false_ne_true hy
    have hzx : z ≠ x := fun h => by rw [h, hx_isA] at hz; exact Bool.false_ne_true hz
    change (C y).disc.core a ≠ (C z).disc.core b
    rw [hCne y hyx, hCne z hzx]
    exact hNoBB y z a b hy hz hne
  obtain ⟨Sel', hCaseA'⟩ := childALead_05_caseA_select_of_no_BB_hits G' hNoBB'
  -- Derive an actual puncture `p : S2BPuncIdx Sel'` with `p.1 = x` from the inserted balanced 2-kink:
  obtain ⟨a_k, b_k, hab_k, hEq_k⟩ := hHit
  have hEq_k' : (G'.C x).disc.core a_k = (G'.C x).disc.core b_k := by
    change (C x).disc.core a_k = (C x).disc.core b_k; rwa [hCx]
  have hPx_ne : (Sel'.P x).Nonempty := by
    by_contra hnone
    exact Sel'.self_inj_off_P x a_k b_k (fun ha => hnone ⟨a_k, ha⟩)
      (fun hb => hnone ⟨b_k, hb⟩) hab_k hEq_k'
  obtain ⟨u_p, hu_p⟩ := hPx_ne
  let p : S2BPuncIdx Sel' := ⟨x, u_p, hu_p⟩
  exact ⟨G', Sel', p, hCaseA', hx_isA, gpt32_actual_core_obstacle_nonempty sep x,
    cdx25p1_positive_actual_childA_and_meridian_endpoints
      hFull probe hε hεA hClear hCaseA' p⟩

/-- Corollary taking ANY all-Case-A `(G, Sel, hCaseA)` (even vacuous `Sel.P = ∅`!) on ANY `sep`
with `S1.isParTorus k j`, deriving a genuine all-Case-A puncture `(G', Sel', hCaseA', p)` under the
real nonempty `s2bZcore sep` and firing full `Cdx25P1_52.cdx25p1_positive_actual_childA_and_meridian_endpoints`. -/
theorem childALead_05_kink_branchA_of_caseA_fires_cdx25p1_52
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g} (hpar : S1.isParTorus k j)
    (G : Cdx25p1CorridorGenericFamily sep)
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) :
    ∃ (G' : Cdx25p1CorridorGenericFamily sep) (Sel' : Extra05EPunctureSelection G')
      (p : S2BPuncIdx Sel'),
      (∀ q : S2BPuncIdx Sel', (Sel'.partner q.1 q.2).1.2.1.isRight = false) ∧
      p.1.2.1.isRight = false ∧
      (s2bZcore sep p.1).Nonempty ∧
      ∃ (D : CdxUltra25SelectedWideBodyData Sel') (j_g : Fin (D.Body.branch p.1).genus)
        (CA : Extra05ESub25ChildAData D.Body),
        cdx25p1_selectedPunc D p.1 j_g = p ∧
        0 < (D.B.branch p.1).g ∧
        Nonempty (Cdx25p1ChildAPathSpec D.Body) ∧
        Nonempty (Sub25SealOutCorBodyCert D.Body) ∧
        (∀ z (l : Fin (D.B.branch z).g), CdxUltra25WideCoreEntryCap D.B z ((D.B.branch z).bA l)) ∧
        let i : Cdx25p1SelectedBodyPuncIdx D := ⟨p.1, j_g⟩
        let t := cdx25p1_selectedPartnerTorus D i
        ∃ (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
            (⋃ z, (D.B.branch z).bodyEnv) t.1)
          (a : Euc 2) (δ R d : ℝ) (A : Cdx25B2RegularAnnulus M),
          0 < δ ∧ 1 < R ∧
          (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = Sph.b_punc.map q) ∧
          (∀ q : attachingRegion,
            A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              (S1.B.base t.1).F (S1.ρ t.1)
                (euc2ProdToEuc4 (a + δ • q.1.2.1, R • q.1.1.1))) ∧
          Disjoint (A.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs D.B p.1) ∧
          Disjoint (A.F '' cdx25B_annulus)
            (stage3WhitneyObstacle P Qv.Q.S.F' ∪
              ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
          Disjoint (A.F '' cdx25B_annulus)
            (Sph.D_sph.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) ∧
          HasControlDiameter r (cdx25B_directIncomingRadius η_fill) (A.F '' cdx25B_annulus) ∧
          Cdx25BWideExitReady D.B p.1 (D.f p.1 j_g) Sph d ∧
          Disjoint (cdx25p1_nativeExit D i d '' cdx25B_annulus)
            (cdx25p1_actualChildAFullUnion D CA) ∧
          Disjoint (cdx25p1_nativeExit D i d '' cdx25B_annulus)
            (A.F '' cdx25B_annulus) :=
  childALead_05_kink_branchA_of_no_BB_hits_fires_cdx25p1_52
    Qv hLift hFull outCaps probe hε hεA S1 hClear sep hpar G
    (childALead_05_no_BB_hits_of_caseA_selection Sel hCaseA)

end CaseABalancedKinkCdx25P152

#print axioms Poincare4DModern.Core.childALead_05_whitney_kink_preserves_v5_and_extraFull
#print axioms Poincare4DModern.Core.childALead_05_upstream_a4_actual_parallelTorus_and_noPar_sep
#print axioms Poincare4DModern.Core.childALead_05_upstream_a4_actual_parallelTorus_exactSep_or_guardHit
#print axioms Poincare4DModern.Core.childALead_05_no_BB_hits_of_caseA_selection
#print axioms Poincare4DModern.Core.childALead_05_caseA_select_of_no_BB_hits
#print axioms Poincare4DModern.Core.childALead_05_kink_branchA_of_no_BB_hits_fires_cdx25p1_52
#print axioms Poincare4DModern.Core.childALead_05_kink_branchA_of_caseA_fires_cdx25p1_52

end Poincare4DModern.Core
