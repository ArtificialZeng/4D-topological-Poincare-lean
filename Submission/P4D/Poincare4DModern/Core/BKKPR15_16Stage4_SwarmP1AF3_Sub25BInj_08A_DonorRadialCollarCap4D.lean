import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_TransferThinLiteral4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# `Sub25BInj_08A`: Exact-Inner Radial-Collar Cap Extension for Thinned Prop. 16.2 Donors

Constructs literal `SmoothCap4D` top caps attached to a normal-thinned Stage-0 parallel donor
torus `F := T.torusMap ∘ torusNormalScale d` (`0 < d < 1`, e.g. `d = 1/2`), bridging the
`b_B`-seam obstruction: `sub25BInj_thinDonorBoundary` builds `FramedDiskBoundary M Kobs` for
`F ∘ torusBasis{A,B}Map`, and `sub25BInj_donor_extendCapByRadialCollar_exactInner` glues any
outer-injective full-width cap `C` to `T.torusMap ∘ thinCollarModel4D d side` via
`glueSmooth4DAlongSeamWithInner_injOn` + `radExpand4D` (without `radStretch4D`), preserving
`C` **identically** on `{‖p.1‖ ≤ 1/2} × D²`, inner core germs, and `doublePoints` verbatim.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section ThinDonorCollarCap

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {l : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ}
  {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32}

private lemma sub25BInj_basis_normV_eq_one (side : Bool) (p : attachingRegion) :
    ‖torusThickInvV (if side then torusBasisBMap p else torusBasisAMap p)‖ = 1 := by
  have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte, torusBasisAMap]
    have hφ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D, norm_torusAntiE0]
    have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0‖ = 1 := by
      rw [norm_rotAngle2D, norm_torusBaseE0]
    rw [(torusThickInv_leftInverse hp1 hφ hv.le).2.2, hv]
  · simp only [↓reduceIte, torusBasisBMap]
    exact cdxUltra25_transfer_BSeam_normV p

private lemma sub25BInj_basis_mem_model (side : Bool) (p : attachingRegion) :
    (if side then torusBasisBMap p else torusBasisAMap p) ∈ modelPuncturedTorus4D := by
  cases side
  · exact (torusBasis_mem_and_not_bdry.1 p).1
  · exact (torusBasis_mem_and_not_bdry.2 p).1

private lemma sub25BInj_scale54_mem_band (p : attachingRegion) :
    euc2ProdToEuc4 ((5 / 4 : ℝ) • p.1.1.1, p.1.2.1) ∈ thinCollarBand := by
  have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hn : ‖(5 / 4 : ℝ) • p.1.1.1‖ = 5 / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one]
  change 1 ≤ _ ∧ _ ≤ 5 / 4 ∧ _ ≤ 1
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hn]
  exact ⟨by norm_num, le_rfl, mem_closedBall_zero_iff.mp p.1.2.2⟩

/-- Exact framed disk boundary `F ∘ torusBasis{A,B}Map` on a normal-thinned Stage-0 parallel
donor torus `F := T.torusMap ∘ torusNormalScale d` (`0 < d < 1`). -/
def sub25BInj_thinDonorBoundary
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα hρ0 hρ)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (side : Bool) :
    FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F') where
  map p := T.torusMap (torusNormalScale d (if side then torusBasisBMap p else torusBasisAMap p))
  isEmbedding := by
    let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
    let _ : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
      (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage
        (continuous_subtype_val.comp continuous_fst) : IsClosed attachingRegion).isCompact)
    let sc54 : attachingRegion → Euc4 := fun p => euc2ProdToEuc4 ((5 / 4 : ℝ) • p.1.1.1, p.1.2.1)
    have hsc54_cont : Continuous sc54 :=
      euc2ProdToEuc4CLM.continuous.comp
        (((continuous_const_smul (5 / 4 : ℝ)).comp
          (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
    have hsc54_inj : Function.Injective sc54 := fun p q hEq => by
      have h1 := congrArg (fun z => (euc4ToEuc2Prod z).1) hEq
      have h2 := congrArg (fun z => (euc4ToEuc2Prod z).2) hEq
      simp only [sc54, euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
      exact Subtype.ext (Prod.ext (Subtype.ext (smul_right_injective Euc2 (by norm_num : (5 / 4 : ℝ) ≠ 0) h1))
        (Subtype.ext h2))
    have hmap_eq : ∀ p : attachingRegion,
        T.torusMap (torusNormalScale d (if side then torusBasisBMap p else torusBasisAMap p)) =
          T.torusMap (thinCollarModel4D d side (sc54 p)) := fun p => by
      rw [← thinCollarModel4D_at_five_fourths d side p]
    have hcont : Continuous fun p : attachingRegion =>
        T.torusMap (torusNormalScale d (if side then torusBasisBMap p else torusBasisAMap p)) := by
      rw [show (fun p : attachingRegion =>
          T.torusMap (torusNormalScale d (if side then torusBasisBMap p else torusBasisAMap p))) =
          fun p => T.torusMap (thinCollarModel4D d side (sc54 p)) from funext hmap_eq]
      refine T.htor_cd.continuousOn.comp_continuous
        ((thinCollarModel4D_contDiffOn d side).continuousOn.comp_continuous hsc54_cont fun p =>
          thinCollarDom_of_band hd0 hd1 (sub25BInj_scale54_mem_band p).1
            (sub25BInj_scale54_mem_band p).2.1 (sub25BInj_scale54_mem_band p).2.2)
        fun p => T.htor_dom (thinCollarModel4D_mem_torus hd0 hd1 side
          (sub25BInj_scale54_mem_band p).1 (sub25BInj_scale54_mem_band p).2.1
          (sub25BInj_scale54_mem_band p).2.2)
    have hinj : Function.Injective fun p : attachingRegion =>
        T.torusMap (torusNormalScale d (if side then torusBasisBMap p else torusBasisAMap p)) := fun p q hEq => by
      dsimp only at hEq; rw [hmap_eq p, hmap_eq q] at hEq
      have hpB := sub25BInj_scale54_mem_band p; have hqB := sub25BInj_scale54_mem_band q
      exact hsc54_inj (thinCollarModel4D_injOn hd1 side
        (thinCollarDom_of_band hd0 hd1 hpB.1 hpB.2.1 hpB.2.2)
        (thinCollarDom_of_band hd0 hd1 hqB.1 hqB.2.1 hqB.2.2)
        (T.htor_inj (thinCollarModel4D_mem_torus hd0 hd1 side hpB.1 hpB.2.1 hpB.2.2)
          (thinCollarModel4D_mem_torus hd0 hd1 side hqB.1 hqB.2.1 hqB.2.2) hEq))
    exact (hcont.isClosedEmbedding hinj).isEmbedding
  disjoint_obstacle := by
    refine T.disjoint_obstacle.mono_left ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨_, modelPuncturedTorus4D_subset_swarmFullThickTorus4D
      (torusNormalScale_mem_torus hd0 hd1.le (sub25BInj_basis_mem_model side p)), rfl⟩

lemma sub25BInj_thinDonorBoundary_range_subset
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα hρ0 hρ)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (side : Bool) :
    Set.range (sub25BInj_thinDonorBoundary T hd0 hd1 side).map ⊆
      (T.torusMap ∘ torusNormalScale d) '' modelPuncturedTorus4D := by
  rintro _ ⟨p, rfl⟩; exact ⟨_, sub25BInj_basis_mem_model side p, rfl⟩

/-- Opaque-parameter verification of the exact-inner, outer-containment, and double-point
invariants for any glued radial-collar cap `C_ext`. Keeping `C_ext` and `F_glue` opaque prevents
definitional unfolding of the smooth glue proof inside `isDefEq`. -/
private lemma sub25BInj_donor_radialCollar_invariants
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα hρ0 hρ)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (side : Bool)
    {b_orig : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (C : SmoothCap4D b_orig)
    (hC_open_disj : Disjoint
      (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (T.torusMap '' modelPuncturedTorus4D))
    (hC_dp_inner : ∀ x y : ClosedD2, x ≠ y → C.disc.core x = C.disc.core y →
      ‖(x : Euc2)‖ < 1 / 2 ∧ ‖(y : Euc2)‖ < 1 / 2)
    (V_seam : Set M)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ8 : δ ≤ 1 / 8)
    (W U_C : Set Euc4) (F_glue : Euc4 → M)
    (hUC_sub : {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_C)
    (hUin_W : ∀ z ∈ U_C, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ → z ∈ W)
    (hHandle_W : ∀ p : StandardHandle, radExpand4D (handleToEuc4 p) ∈ W)
    (hFg_in : ∀ z ∈ W, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ → F_glue z = C.disc.extMap z)
    (hFg_seam : ∀ z : Euc4, 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      F_glue z ∈ V_seam ∧ F_glue z ∉ C.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ ≤ 1 / 2})
    (hFg_img : ∀ z : Euc4, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      ∃ w' ∈ thinCollarBand, T.torusMap (thinCollarModel4D d side w') = F_glue z)
    (hFg_band_lt54 : ∀ {rz : Euc4}, 1 < ‖(euc4ToEuc2Prod rz).1‖ → ‖(euc4ToEuc2Prod rz).1‖ < 5 / 4 →
      ‖(euc4ToEuc2Prod rz).2‖ ≤ 1 →
      ∃ w' ∈ thinCollarBand, ‖(euc4ToEuc2Prod w').1‖ < 5 / 4 ∧
        T.torusMap (thinCollarModel4D d side w') = F_glue rz)
    (hFg_inj : Set.InjOn F_glue
      ({z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ∪
       thinCollarBand))
    (C_ext : SmoothCap4D (sub25BInj_thinDonorBoundary T hd0 hd1 side))
    (hFram_eq : ∀ p : StandardHandle, C_ext.disc.framing p = F_glue (radExpand4D (handleToEuc4 p)))
    (hExt_ev : ∀ p : StandardHandle, C_ext.disc.extMap =ᶠ[𝓝 (handleToEuc4 p)] (F_glue ∘ radExpand4D)) :
    (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ ≤ 1 / 2 → C_ext.disc.framing p = C.disc.framing p) ∧
    (∀ u : ClosedD2, ‖(u : Euc2)‖ < 1 / 2 →
      discCoreMap4D C_ext.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc) ∧
    (∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc2)‖ → (p.1 : Euc2) ∈ OpenD2 →
      (∃ u : ClosedD2, 1 / 2 ≤ ‖(u : Euc2)‖ ∧ (u : Euc2) ∈ OpenD2 ∧
        C_ext.disc.framing p = C.disc.framing (u, p.2)) ∨
      C_ext.disc.framing p ∈
        (T.torusMap '' (thinCollarModel4D d side ''
          (thinCollarBand ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 5 / 4}))) ∪ V_seam) ∧
    C_ext.disc.doublePoints = C.disc.doublePoints := by
  have hInner_eq : ∀ p : StandardHandle, ‖(p.1 : Euc2)‖ ≤ 1 / 2 →
      C_ext.disc.framing p = C.disc.framing p := fun p hp => by
    rw [hFram_eq p]
    have hrad : radExpand4D (handleToEuc4 p) = handleToEuc4 p :=
      radExpand4D_eq_self_of_le_half (by rw [euc4ToEuc2Prod_handleToEuc4]; exact hp)
    rw [hrad, hFg_in (handleToEuc4 p) (hrad ▸ hHandle_W p)
      (by rw [euc4ToEuc2Prod_handleToEuc4]; linarith), C.disc.extMap_eq p]
  have hInner_germ : ∀ u : ClosedD2, ‖(u : Euc2)‖ < 1 / 2 →
      discCoreMap4D C_ext.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc := fun u hu => by
    let pu : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hcont_z : Continuous (fun v : Euc2 => euc2ProdToEuc4 (v, (0 : Euc2))) :=
      euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)
    have hev1 := hcont_z.continuousAt.eventually (hExt_ev pu)
    have hev2 : ∀ᶠ v : Euc2 in 𝓝 u.1, ‖v‖ < 1 / 2 := (isOpen_lt continuous_norm continuous_const).mem_nhds hu
    filter_upwards [hev1, hev2] with v hv1 hv2
    change C_ext.disc.extMap (euc2ProdToEuc4 (v, 0)) = C.disc.extMap (euc2ProdToEuc4 (v, 0))
    rw [hv1]
    have hrad : radExpand4D (euc2ProdToEuc4 (v, (0 : Euc2))) = euc2ProdToEuc4 (v, 0) :=
      radExpand4D_eq_self_of_le_half (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv2.le)
    have hwv : euc2ProdToEuc4 (v, (0 : Euc2)) ∈ W :=
      hUin_W _ (hUC_sub ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith,
        by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; exact zero_le_one⟩)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
    change F_glue (radExpand4D (euc2ProdToEuc4 (v, 0))) = _
    rw [hrad, hFg_in _ hwv (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)]
  have hOuter_sub : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc2)‖ → (p.1 : Euc2) ∈ OpenD2 →
      (∃ u : ClosedD2, 1 / 2 ≤ ‖(u : Euc2)‖ ∧ (u : Euc2) ∈ OpenD2 ∧
        C_ext.disc.framing p = C.disc.framing (u, p.2)) ∨
      C_ext.disc.framing p ∈
        (T.torusMap '' (thinCollarModel4D d side ''
          (thinCollarBand ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 5 / 4}))) ∪ V_seam := by
    intro p hp_ge hp_open
    let rz := radExpand4D (handleToEuc4 p)
    have hrz_ge : 1 / 2 ≤ ‖(euc4ToEuc2Prod rz).1‖ := by
      simp only [rz, radExpand4D, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_handleToEuc4]
      exact hp_ge.trans (norm_le_norm_radExpand2D p.1.1)
    have hrz_v : ‖(euc4ToEuc2Prod rz).2‖ ≤ 1 := by
      simp only [rz, radExpand4D, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_handleToEuc4]
      exact mem_closedBall_zero_iff.mp p.2.2
    have hrz_lt54 : ‖(euc4ToEuc2Prod rz).1‖ < 5 / 4 := by
      simp only [rz, radExpand4D, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_handleToEuc4]
      exact radExpand2D_norm_lt (mem_ball_zero_iff.mp hp_open)
    by_cases h1 : ‖(euc4ToEuc2Prod rz).1‖ ≤ 1 - δ
    · left
      let u : ClosedD2 := ⟨(euc4ToEuc2Prod rz).1, mem_closedBall_zero_iff.mpr (by linarith)⟩
      refine ⟨u, hrz_ge, mem_ball_zero_iff.mpr (by linarith), ?_⟩
      rw [hFram_eq p, hFg_in rz (hHandle_W p) h1, ← C.disc.extMap_eq (u, p.2)]
      apply congrArg C.disc.extMap
      change rz = euc2ProdToEuc4 ((euc4ToEuc2Prod rz).1, p.2.1)
      simp only [rz, radExpand4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    · push Not at h1; right; rw [hFram_eq p]
      by_cases h2 : ‖(euc4ToEuc2Prod rz).1‖ ≤ 1
      · exact Or.inr (hFg_seam rz h1.le h2 hrz_v).1
      · push Not at h2
        obtain ⟨w', hw', hw'_lt54, hEq'⟩ := hFg_band_lt54 h2 hrz_lt54 hrz_v
        exact Or.inl ⟨thinCollarModel4D d side w', ⟨w', ⟨hw', hw'_lt54⟩, rfl⟩, hEq'⟩
  have hCore_dp_lt_half : ∀ x y : ClosedD2, x ≠ y → C_ext.disc.core x = C_ext.disc.core y →
      ‖(x : Euc2)‖ < 1 / 2 ∧ ‖(y : Euc2)‖ < 1 / 2 := by
    have hhalf_imp (x y : ClosedD2) (hneq : x ≠ y) (hEq : C_ext.disc.core x = C_ext.disc.core y)
        (hx_lt : ‖(x : Euc2)‖ < 1 / 2) : ‖(y : Euc2)‖ < 1 / 2 := by
      by_contra hy_ge; push Not at hy_ge
      let px : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
      let py : StandardHandle := (y, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hFx : C_ext.disc.core x = C.disc.core x := hInner_eq px hx_lt.le
      have hEqG : C.disc.core x = F_glue (radExpand4D (handleToEuc4 py)) := by
        rw [← hFx, hEq]; exact hFram_eq py
      let rzy := radExpand4D (handleToEuc4 py)
      have hrzy_v : ‖(euc4ToEuc2Prod rzy).2‖ ≤ 1 := by
        simp only [rzy, radExpand4D, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_handleToEuc4, py, norm_zero]
        exact zero_le_one
      by_cases h1 : ‖(euc4ToEuc2Prod rzy).1‖ ≤ 1 - δ
      · let y' : ClosedD2 := ⟨radExpand2D y.1, mem_closedBall_zero_iff.mpr (by
            have : ‖radExpand2D y.1‖ ≤ 1 - δ := by
              simpa only [rzy, radExpand4D, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_handleToEuc4, py] using h1
            linarith)⟩
        have hFy : F_glue rzy = C.disc.core y' := by
          rw [hFg_in rzy (hHandle_W py) h1]
          change C.disc.extMap rzy = C.disc.framing (y', ⟨0, mem_closedBall_self zero_le_one⟩)
          rw [← C.disc.extMap_eq (y', ⟨0, mem_closedBall_self zero_le_one⟩)]
          apply congrArg C.disc.extMap
          simp only [rzy, y', radExpand4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, py]
        have hy'ge : 1 / 2 ≤ ‖radExpand2D y.1‖ := hy_ge.trans (norm_le_norm_radExpand2D y.1)
        have hne_y : x ≠ y' := fun h => by
          have hn : ‖(x : Euc2)‖ = ‖(y' : Euc2)‖ := congrArg (fun q : ClosedD2 => ‖(q : Euc2)‖) h
          have hval : (y' : Euc2) = radExpand2D y.1 := rfl
          rw [hval] at hn; linarith
        have hbd : ‖(y' : Euc2)‖ < 1 / 2 := (hC_dp_inner x y' hne_y (hEqG.trans hFy)).2
        have hval : (y' : Euc2) = radExpand2D y.1 := rfl
        rw [hval] at hbd; linarith
      · push Not at h1
        by_cases h2 : ‖(euc4ToEuc2Prod rzy).1‖ ≤ 1
        · exact (hFg_seam rzy h1.le h2 hrzy_v).2 ⟨x, hx_lt.le, hEqG⟩
        · push Not at h2
          have hrzy_hi : ‖(euc4ToEuc2Prod rzy).1‖ ≤ 5 / 4 := by
            simp only [rzy, radExpand4D, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_handleToEuc4, py]
            exact norm_radExpand2D_le_five_fourths (mem_closedBall_zero_iff.mp y.2)
          obtain ⟨w', hw', hEq'⟩ := hFg_img rzy h2.le hrzy_hi hrzy_v
          exact disjoint_left.mp hC_open_disj
            ⟨px, mem_ball_zero_iff.mpr (by linarith), hEqG⟩
            ⟨thinCollarModel4D d side w', thinCollarModel4D_mem_torus hd0 hd1 side hw'.1 hw'.2.1 hw'.2.2, hEq'⟩
    intro x y hneq hEq
    by_cases hx : ‖(x : Euc2)‖ < 1 / 2
    · exact ⟨hx, hhalf_imp x y hneq hEq hx⟩
    · by_cases hy : ‖(y : Euc2)‖ < 1 / 2
      · exact ⟨hhalf_imp y x hneq.symm hEq.symm hy, hy⟩
      · push Not at hx hy
        let px : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
        let py : StandardHandle := (y, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hEqG : F_glue (radExpand4D (handleToEuc4 px)) = F_glue (radExpand4D (handleToEuc4 py)) := by
          have h1 := hFram_eq px; have h2 := hFram_eq py
          exact h1.symm.trans (hEq.trans h2)
        have hmem_dom (u : ClosedD2) (hu : 1 / 2 ≤ ‖(u : Euc2)‖) :
            radExpand4D (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) ∈
              {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ∪
                thinCollarBand := by
          have hge : 1 / 2 ≤ ‖radExpand2D u.1‖ := hu.trans (norm_le_norm_radExpand2D u.1)
          have hhi : ‖radExpand2D u.1‖ ≤ 5 / 4 := norm_radExpand2D_le_five_fourths (mem_closedBall_zero_iff.mp u.2)
          by_cases h1 : ‖radExpand2D u.1‖ ≤ 1
          · exact Or.inl (by simp only [mem_ofPred_eq, radExpand4D, handleToEuc4,
              euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero, zero_le_one, and_true]; exact ⟨hge, h1⟩)
          · exact Or.inr (by simp only [thinCollarBand, mem_ofPred_eq, radExpand4D, handleToEuc4,
              euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero, zero_le_one, and_true]; exact ⟨le_of_not_ge h1, hhi⟩)
        have hpxy := radExpand4D_injective (hFg_inj (hmem_dom x hx) (hmem_dom y hy) hEqG)
        exact False.elim (hneq (congrArg Prod.fst (isEmbedding_handleToEuc4.injective hpxy)))
  have hDP_eq : C_ext.disc.doublePoints = C.disc.doublePoints := by
    have hCoreIn (u : ClosedD2) (hu : ‖(u : Euc2)‖ < 1 / 2) : C_ext.disc.core u = C.disc.core u :=
      hInner_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩) hu.le
    ext ⟨x, y⟩; constructor
    · rintro ⟨hneq, hEq⟩
      have hlt := hCore_dp_lt_half x y hneq hEq
      exact ⟨hneq, by rw [← hCoreIn x hlt.1, ← hCoreIn y hlt.2]; exact hEq⟩
    · rintro ⟨hneq, hEq⟩
      have hlt := hC_dp_inner x y hneq hEq
      exact ⟨hneq, by rw [hCoreIn x hlt.1, hCoreIn y hlt.2]; exact hEq⟩
  exact ⟨hInner_eq, hInner_germ, hOuter_sub, hDP_eq⟩

/-- **Exact-Inner Radial-Collar Cap Extension for Thinned Prop. 16.2 Donors**:
Extends any `C : SmoothCap4D b_orig` (attached to `T.torusMap ∘ torusBasis{A,B}Map`, injective on
the outer half-collar `{1/2 ≤ ‖u‖ ≤ 1, ‖v‖ ≤ 1}`, with open framing disjoint from
`T.torusMap '' modelPuncturedTorus4D` and all double points inside `{‖u‖ < 1/2}`) across the
exposed normal collar `T.torusMap ∘ thinCollarModel4D d side` into a literal
`C_ext : SmoothCap4D (sub25BInj_thinDonorBoundary T hd0 hd1 side)` that agrees **identically**
with `C` on `{‖p.1‖ ≤ 1/2}` (preserving inner core, inner germ, and `doublePoints` verbatim!). -/
theorem sub25BInj_donor_extendCapByRadialCollar_exactInner
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα hρ0 hρ)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (side : Bool)
    {b_orig : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (hb_orig : ∀ p : attachingRegion,
      b_orig.map p = T.torusMap (if side then torusBasisBMap p else torusBasisAMap p))
    (C : SmoothCap4D b_orig)
    (hC_inj_outer : Set.InjOn C.disc.extMap
      {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
    (hC_open_disj : Disjoint
      (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (T.torusMap '' modelPuncturedTorus4D))
    (hC_dp_inner : ∀ x y : ClosedD2, x ≠ y → C.disc.core x = C.disc.core y →
      ‖(x : Euc2)‖ < 1 / 2 ∧ ‖(y : Euc2)‖ < 1 / 2)
    (V_seam : Set M) (hV_open : IsOpen V_seam)
    (hV_disjK : Disjoint V_seam (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hSeam_V : Set.range b_orig.map ⊆ V_seam) :
    let b_thin := sub25BInj_thinDonorBoundary T hd0 hd1 side
    let D_thin := (T.torusMap ∘ torusNormalScale d) '' modelPuncturedTorus4D
    ∃ C_ext : SmoothCap4D b_thin,
      (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ ≤ 1 / 2 → C_ext.disc.framing p = C.disc.framing p) ∧
      (∀ u : ClosedD2, ‖(u : Euc2)‖ < 1 / 2 →
        discCoreMap4D C_ext.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc) ∧
      (∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc2)‖ → (p.1 : Euc2) ∈ OpenD2 →
        (∃ u : ClosedD2, 1 / 2 ≤ ‖(u : Euc2)‖ ∧ (u : Euc2) ∈ OpenD2 ∧
          C_ext.disc.framing p = C.disc.framing (u, p.2)) ∨
        C_ext.disc.framing p ∈
          (T.torusMap '' (thinCollarModel4D d side ''
            (thinCollarBand ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 5 / 4}))) ∪ V_seam) ∧
      Disjoint (C_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) D_thin ∧
      C_ext.disc.doublePoints = C.disc.doublePoints := by
  classical
  intro b_thin D_thin
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  obtain ⟨U_C, hUC_open, hUC_sub, hUC_bij⟩ := C.exists_open_bij_fderiv
  let K_in : Set Euc4 := {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
    ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hKin_cpt : IsCompact K_in := Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
      ((isClosed_le (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
        (isClosed_le (continuous_norm.comp euc4SndCLM.continuous) continuous_const)))
    ((Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 3)).subset fun z hz => by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
      nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2, hz.2.1, hz.2.2])
  let F_out : Euc4 → M := T.torusMap ∘ thinCollarModel4D d side
  let Uout : Set Euc4 := thinCollarDom d ∩ thinCollarModel4D d side ⁻¹' T.torusOpenDom
  have hUout_open : IsOpen Uout :=
    (thinCollarModel4D_contDiffOn d side).continuousOn.isOpen_inter_preimage (isOpen_thinCollarDom d) T.htor_open
  have hBand_dom : thinCollarBand ⊆ thinCollarDom d := fun z hz => thinCollarDom_of_band hd0 hd1 hz.1 hz.2.1 hz.2.2
  have hBand_tor : ∀ z ∈ thinCollarBand, thinCollarModel4D d side z ∈ modelPuncturedTorus4D :=
    fun z hz => thinCollarModel4D_mem_torus hd0 hd1 side hz.1 hz.2.1 hz.2.2
  have hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out Uout :=
    T.htor_cd.comp ((thinCollarModel4D_contDiffOn d side).contMDiffOn.mono inter_subset_left) fun _ hz => hz.2
  have hFout_bij : ∀ z ∈ Uout, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z) := fun z hz => by
    let c := chartAt Euc4 (T.torusMap (thinCollarModel4D d side z))
    have hTcd : ContDiffAt ℝ ∞ (c ∘ T.torusMap) (thinCollarModel4D d side z) :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)).comp _
          (T.htor_cd.contMDiffAt (T.htor_open.mem_nhds hz.2)))
    have hMcd := (thinCollarModel4D_contDiffOn d side).contDiffAt ((isOpen_thinCollarDom d).mem_nhds hz.1)
    change Function.Bijective (fderiv ℝ ((c ∘ T.torusMap) ∘ thinCollarModel4D d side) z)
    rw [fderiv_comp z (hTcd.differentiableAt (by simp)) (hMcd.differentiableAt (by simp))]
    exact (T.htor_bij _ hz.2).comp (thinCollarModel4D_bijective_fderiv hd1 side hz.1)
  have hFout_inj : Set.InjOn F_out thinCollarBand := fun z₁ hz₁ z₂ hz₂ hEq =>
    thinCollarModel4D_injOn hd1 side (hBand_dom hz₁) (hBand_dom hz₂)
      (T.htor_inj (hBand_tor z₁ hz₁) (hBand_tor z₂ hz₂) hEq)
  have hAgree : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      C.disc.extMap z = F_out z := fun z hu hv => by
    let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hu.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hv⟩), mem_sphere_zero_iff_norm.mpr hu⟩
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
    change C.disc.extMap (handleToEuc4 p.1) = T.torusMap (thinCollarModel4D d side (handleToEuc4 p.1))
    rw [C.disc.extMap_eq p.1, C.disc.agrees_boundary p, hb_orig p, thinCollarModel4D_at_one d side p]
  have hFin_open_mem : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ < 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      C.disc.extMap z ∈ C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := fun z hu hv => by
    let p : StandardHandle := (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hu.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hv⟩)
    exact ⟨p, mem_ball_zero_iff.mpr hu, by rw [← C.disc.extMap_eq p]; exact congrArg C.disc.extMap (euc2ProdToEuc4_euc4ToEuc2Prod z)⟩
  have hDthin_sub_tor : D_thin ⊆ T.torusMap '' modelPuncturedTorus4D := by
    rintro _ ⟨w, hw, rfl⟩; exact ⟨torusNormalScale d w, torusNormalScale_mem_torus hd0 hd1.le hw, rfl⟩
  have hDthin_cl : IsClosed D_thin := by
    let _ : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
    let _ : CompactSpace {q : BoundaryS1 × BoundaryS1 // q ∈ torusPunctured2D} :=
      isCompact_iff_compactSpace.mp v0_isCompact_torusPunctured2D
    let fMod : {q : BoundaryS1 × BoundaryS1 // q ∈ torusPunctured2D} × ClosedD2 → Euc4 :=
      fun p => torusThickMap p.1.1.1.1 p.1.1.2.1 p.2.1
    have hf_mem (p) : fMod p ∈ modelPuncturedTorus4D := ⟨(p.1.1, p.2), ⟨p.1.2, trivial⟩, rfl⟩
    rw [show D_thin = Set.range ((T.torusMap ∘ torusNormalScale d) ∘ fMod) by
      ext y; exact ⟨fun ⟨_, ⟨⟨q, v⟩, ⟨hq, _⟩, rfl⟩, hy⟩ => ⟨(⟨q, hq⟩, v), hy⟩,
        fun ⟨p, hy⟩ => ⟨fMod p, hf_mem p, hy⟩⟩]
    exact (isCompact_range (T.htor_cd.continuousOn.comp_continuous
      ((contDiffOn_torusNormalScale d).continuousOn.comp_continuous
        (s32c_torusThickMap_continuous.comp
          (((continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))).prodMk
            (continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))).prodMk
            (continuous_subtype_val.comp continuous_snd)))
        fun p => modelPuncturedTorus4D_subset_openDom (hf_mem p))
      fun p => T.htor_dom (torusNormalScale_mem_torus hd0 hd1.le (hf_mem p)))).isClosed
  let K_core_in : Set M := C.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ ≤ 1 / 2}
  have hKcore_cl : IsClosed K_core_in :=
    ((isClosed_le continuous_subtype_val.norm continuous_const).isCompact.image C.disc.core.continuous).isClosed
  let V' : Set M := V_seam \ (D_thin ∪ K_core_in)
  have hBand_eq : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + (1 / 4 : ℝ) ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} = thinCollarBand := by
    ext z; simp only [thinCollarBand, mem_ofPred_eq]; rw [show (1 : ℝ) + 1 / 4 = 5 / 4 by norm_num]
  obtain ⟨δ, W, F_glue, hδ0, hδ8, hW_open, hUin_W, hKinOut_W, hFg_cd, hFg_bij,
    hFg_in, hFg_out, hFg_seam, hFg_img, hFg_inj⟩ :=
    glueSmooth4DAlongSeamWithInner_injOn (r_in := 1 / 2) (ε₀ := 1 / 4) (ρ := 1)
      le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl
      hUout_open hUC_open (hV_open.sdiff (hDthin_cl.union hKcore_cl)) hKin_cpt (fun _ hz => hUC_sub ⟨hz.2.1, hz.2.2⟩)
      (fun _ hz => hz.2.1) (fun _ hz => hz.2.2) subset_rfl
      (by rw [hBand_eq]; exact fun z hz => ⟨hBand_dom hz, T.htor_dom (hBand_tor z hz)⟩)
      hFout_cd hFout_bij (by rw [hBand_eq]; exact hFout_inj)
      C.disc.contMDiff_extMap.contMDiffOn hUC_bij hC_inj_outer hAgree
      (by rw [hBand_eq, Set.disjoint_left]; rintro _ ⟨z, ⟨hzK, hzlt⟩, rfl⟩ ⟨w, hwB, hEq⟩
          exact disjoint_left.mp hC_open_disj (hFin_open_mem z hzlt hzK.2.2) ⟨thinCollarModel4D d side w, hBand_tor w hwB, hEq⟩)
      (by rintro _ ⟨z, ⟨hu, hv⟩, rfl⟩
          let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hu.le⟩,
            ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hv⟩), mem_sphere_zero_iff_norm.mpr hu⟩
          have hEq : F_out z = b_orig.map p := by
            rw [← hAgree z hu hv, ← euc2ProdToEuc4_euc4ToEuc2Prod z]
            change C.disc.extMap (handleToEuc4 p.1) = _; rw [C.disc.extMap_eq p.1, C.disc.agrees_boundary p]
          rw [hEq]; refine ⟨hSeam_V ⟨p, rfl⟩, ?_⟩
          rintro (⟨w, hw, hwEq⟩ | ⟨u, hu2, huEq⟩)
          · rw [hb_orig p] at hwEq
            have hle := torusNormalScale_normV_le hd0 hd1.le ⟨w, hw, T.htor_inj
              (torusNormalScale_mem_torus hd0 hd1.le hw) (sub25BInj_basis_mem_model side p) hwEq⟩
            rw [sub25BInj_basis_normV_eq_one side p] at hle; linarith
          · change ‖(u : Euc2)‖ ≤ 1 / 2 at hu2
            exact disjoint_left.mp hC_open_disj
              ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr (by linarith), huEq⟩
              (by rw [hb_orig p]; exact ⟨_, sub25BInj_basis_mem_model side p, rfl⟩))
  let G : Euc4 → M := F_glue ∘ radExpand4D
  have hHandle_W : ∀ p : StandardHandle, radExpand4D (handleToEuc4 p) ∈ W := fun p => by
    have hv : ‖(euc4ToEuc2Prod (radExpand4D (handleToEuc4 p))).2‖ ≤ 1 := by
      simp only [radExpand4D, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_handleToEuc4]
      exact mem_closedBall_zero_iff.mp p.2.2
    by_cases h1 : ‖(euc4ToEuc2Prod (radExpand4D (handleToEuc4 p))).1‖ ≤ 1 - δ
    · exact hUin_W _ (hUC_sub ⟨by linarith, hv⟩) h1
    · push Not at h1
      by_cases h2 : ‖(euc4ToEuc2Prod (radExpand4D (handleToEuc4 p))).1‖ ≤ 1
      · exact hKinOut_W (Or.inl ⟨by linarith, h2, hv⟩)
      · have hhi : ‖(euc4ToEuc2Prod (radExpand4D (handleToEuc4 p))).1‖ ≤ 5 / 4 := by
          simp only [radExpand4D, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_handleToEuc4]
          exact norm_radExpand2D_le_five_fourths (mem_closedBall_zero_iff.mp p.1.2)
        exact hKinOut_W (Or.inr ⟨le_of_not_ge h2, by linarith, hv⟩)
  have hG_bij : ∀ z ∈ radExpand4D ⁻¹' W, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z) := fun z hz => by
    let c := chartAt Euc4 (F_glue (radExpand4D z))
    have hcd : ContDiffAt ℝ ∞ (c ∘ F_glue) (radExpand4D z) :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)).comp _
          (hFg_cd.contMDiffAt (hW_open.mem_nhds hz)))
    change Function.Bijective (fderiv ℝ ((c ∘ F_glue) ∘ radExpand4D) z)
    rw [fderiv_comp z (hcd.differentiableAt (by simp)) (contDiff_radExpand4D.differentiable (by simp) z)]
    exact (hFg_bij _ hz).comp (radExpand4D_bijective_fderiv z)
  obtain ⟨Gglob, hGlob_cd, hGlob_ev, hGlob_eq⟩ := extend_contMDiffOn_standardHandle_to_euc4
    (hW_open.preimage contDiff_radExpand4D.continuous) (by rintro _ ⟨p, -, rfl⟩; exact hHandle_W p)
    (hFg_cd.comp contDiff_radExpand4D.contMDiff.contMDiffOn fun _ hz => hz)
  have hGlob_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Gglob (handleToEuc4 p)) ∘ Gglob) (handleToEuc4 p)) := fun p => by
    have hev : (chartAt Euc4 (Gglob (handleToEuc4 p)) ∘ Gglob) =ᶠ[𝓝 (handleToEuc4 p)]
        (chartAt Euc4 (G (handleToEuc4 p)) ∘ G) := by
      rw [hGlob_eq p]; exact (hGlob_ev (handleToEuc4 p) ⟨p, mem_univ p, rfl⟩).mono fun _ hy => congrArg _ hy
    rw [hev.fderiv_eq]; exact hG_bij _ (hHandle_W p)
  have hGlob_inj : ∀ p : StandardHandle, ∃ U ∈ 𝓝 p,
      Set.InjOn (fun q : StandardHandle => Gglob (handleToEuc4 q)) U := fun p => by
    let z₀ := handleToEuc4 p; let e := chartAt Euc4 (Gglob z₀)
    have hcd : ContDiffAt ℝ ∞ (e ∘ Gglob) z₀ :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z₀ hGlob_cd.contMDiffAt)
    let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ Gglob) z₀)
      (LinearMap.ker_eq_bot.mpr (hGlob_bij p).1) (LinearMap.range_eq_top.mpr (hGlob_bij p).2)
    have hstrict : HasStrictFDerivAt (e ∘ Gglob) (L : Euc4 →L[ℝ] Euc4) z₀ := hcd.hasStrictFDerivAt_fderiv (by simp)
    let ph := hstrict.toOpenPartialHomeomorph (e ∘ Gglob)
    exact ⟨handleToEuc4 ⁻¹' ph.source, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds
      (ph.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source),
      fun q₁ hq₁ q₂ hq₂ hEq => isEmbedding_handleToEuc4.injective (ph.injOn hq₁ hq₂ (congrArg e hEq))⟩
  have hGlob_bdry : ∀ p : attachingRegion, Gglob (handleToEuc4 p.1) = b_thin.map p := fun p => by
    rw [hGlob_eq p.1]
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hrad : radExpand4D (handleToEuc4 p.1) = euc2ProdToEuc4 ((5 / 4 : ℝ) • p.1.1.1, p.1.2.1) := by
      simp [radExpand4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
        radExpand2D_eq_five_fourths_of_ge (by linarith : (7 / 8 : ℝ) ≤ ‖(p.1.1 : Euc2)‖)]
    have hn54 : ‖(euc4ToEuc2Prod (radExpand4D (handleToEuc4 p.1))).1‖ = 5 / 4 := by
      rw [hrad, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one]
    change F_glue (radExpand4D (handleToEuc4 p.1)) = b_thin.map p
    rw [hFg_out _ (hHandle_W p.1) (by rw [hn54]; norm_num), hrad]
    change T.torusMap (thinCollarModel4D d side (euc2ProdToEuc4 ((5 / 4 : ℝ) • p.1.1.1, p.1.2.1))) = _
    rw [thinCollarModel4D_at_five_fourths d side p]; rfl
  have hFg_band_lt54 : ∀ {rz : Euc4}, 1 < ‖(euc4ToEuc2Prod rz).1‖ → ‖(euc4ToEuc2Prod rz).1‖ < 5 / 4 →
      ‖(euc4ToEuc2Prod rz).2‖ ≤ 1 →
      ∃ w' ∈ thinCollarBand, ‖(euc4ToEuc2Prod w').1‖ < 5 / 4 ∧ F_out w' = F_glue rz := fun {rz} h2 hlt54 hv => by
    obtain ⟨w', hw', hEq'⟩ := hFg_img rz h2.le (by linarith) hv
    rw [hBand_eq] at hw'
    refine ⟨w', hw', lt_of_le_of_ne hw'.2.1 fun hEq54 => ?_, hEq'⟩
    have hw'_out : F_glue w' = F_out w' :=
      hFg_out w' (hKinOut_W (Or.inr (by rw [hBand_eq]; exact hw'))) (by rw [hEq54]; norm_num)
    have hrz_eq := hFg_inj (Or.inr ⟨h2.le, by linarith, hv⟩) (Or.inr (by rw [hBand_eq]; exact hw'))
      (hEq'.symm.trans hw'_out.symm)
    rw [hrz_eq, hEq54] at hlt54; exact lt_irrefl _ hlt54
  have hGlob_open_props : ∀ p : StandardHandle, (p.1 : Euc2) ∈ OpenD2 →
      Gglob (handleToEuc4 p) ∉ D_thin ∧ Gglob (handleToEuc4 p) ∉ stage3WhitneyObstacle P Qv.Q.S.F' := fun p hp => by
    rw [hGlob_eq p]; let rz := radExpand4D (handleToEuc4 p)
    have hrz_v : ‖(euc4ToEuc2Prod rz).2‖ ≤ 1 := by
      simp only [rz, radExpand4D, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2
    have hrz_lt54 : ‖(euc4ToEuc2Prod rz).1‖ < 5 / 4 := by
      simpa only [rz, radExpand4D, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_handleToEuc4] using
        radExpand2D_norm_lt (mem_ball_zero_iff.mp hp)
    change F_glue rz ∉ D_thin ∧ F_glue rz ∉ stage3WhitneyObstacle P Qv.Q.S.F'
    by_cases h1 : ‖(euc4ToEuc2Prod rz).1‖ ≤ 1 - δ
    · rw [hFg_in rz (hHandle_W p) h1]; have hmem := hFin_open_mem rz (by linarith) hrz_v
      exact ⟨fun hD => disjoint_left.mp hC_open_disj hmem (hDthin_sub_tor hD),
        fun hK => disjoint_left.mp C.disc.disjoint_K (image_subset_range _ _ hmem) hK⟩
    · push Not at h1
      by_cases h2 : ‖(euc4ToEuc2Prod rz).1‖ ≤ 1
      · have hV := hFg_seam rz h1.le h2 hrz_v
        exact ⟨fun hD => hV.2 (Or.inl hD), fun hK => disjoint_left.mp hV_disjK hV.1 hK⟩
      · obtain ⟨w', hw', hw'_lt54, hEq'⟩ := hFg_band_lt54 (lt_of_not_ge h2) hrz_lt54 hrz_v
        rw [← hEq']
        refine ⟨fun ⟨w, hw, hEq⟩ => ?_, fun hK => disjoint_left.mp T.disjoint_obstacle
          ⟨_, modelPuncturedTorus4D_subset_swarmFullThickTorus4D (hBand_tor w' hw'), rfl⟩ hK⟩
        have hle := torusNormalScale_normV_le hd0 hd1.le ⟨w, hw, T.htor_inj
          (torusNormalScale_mem_torus hd0 hd1.le hw) (hBand_tor w' hw') hEq⟩
        linarith [thinCollarModel4D_normV_gt_of_lt hd0 hd1 side hw'.1 hw'_lt54 hw'.2.2]
  have hOpenDisjDthin : Disjoint ((fun p : StandardHandle => Gglob (handleToEuc4 p)) ''
      {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) D_thin := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hD; exact (hGlob_open_props p hp).1 hD
  let C_ext : SmoothCap4D b_thin :=
    { disc :=
        { framing := ⟨fun p => Gglob (handleToEuc4 p), hGlob_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
          agrees_boundary := hGlob_bdry
          disjoint_K := by
            rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
            by_cases hp : (p.1 : Euc2) ∈ OpenD2
            · exact (hGlob_open_props p hp).2 hK
            · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
                (le_of_not_gt fun h => hp (mem_ball_zero_iff.mpr h))
              exact disjoint_left.mp b_thin.disjoint_obstacle
                ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, (hGlob_bdry ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩).symm⟩ hK
          locally_injective := hGlob_inj
          extMap := Gglob
          contMDiff_extMap := hGlob_cd
          extMap_eq := fun _ => rfl }
      bij_fderiv := hGlob_bij
      open_disj_bdy := hOpenDisjDthin.mono_right (sub25BInj_thinDonorBoundary_range_subset T hd0 hd1 side) }
  obtain ⟨hInner_eq, hInner_germ, hOuter_sub, hDP_eq⟩ := sub25BInj_donor_radialCollar_invariants
    T hd0 hd1 side C hC_open_disj hC_dp_inner V_seam δ hδ0 hδ8 W U_C F_glue
    hUC_sub hUin_W hHandle_W hFg_in
    (fun z h1 h2 hv => ⟨(hFg_seam z h1 h2 hv).1, fun h => (hFg_seam z h1 h2 hv).2 (Or.inr h)⟩)
    (fun z h1 h2 hv => by obtain ⟨w', hw', hEq⟩ := hFg_img z h1 (by linarith) hv; rw [hBand_eq] at hw'; exact ⟨w', hw', hEq⟩)
    hFg_band_lt54 (by rw [← hBand_eq]; exact hFg_inj) C_ext hGlob_eq (fun p => hGlob_ev (handleToEuc4 p) ⟨p, mem_univ p, rfl⟩)
  exact ⟨C_ext, hInner_eq, hInner_germ, hOuter_sub, hOpenDisjDthin, hDP_eq⟩

end ThinDonorCollarCap

#print axioms sub25BInj_thinDonorBoundary
#print axioms sub25BInj_donor_extendCapByRadialCollar_exactInner

end Poincare4DModern.Core
