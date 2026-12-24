import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Close_02D1_OutwardCapAHelpers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #63 — Frontier #3 `v5_canon` Closer — Module 02D2A: Outward A-Cap Preparation & Case 1
(`BKKPR15_16Stage4_SwarmTorusV5Close_02D2A_OutwardCapAPrepare4D`)

Defines `V5COutwardCapAData` and provides all shared differential-topology, compactness-thickening,
normal-flip (`v5cFlipLam`), smooth radial upper clamp (`v5cClampU`), U-turn `z 3 > 1/64` clearance,
and Case 1 (`a < 0`, already outward collar) machinery for `02D2_UniversalOutwardCapA4D`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5Close

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace

section OutwardCapAPrepare

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Universal outward A-cap repair package for a single torus index `k`. -/
structure V5COutwardCapAData
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (k : Qv.Q.S.κ) (Z_fix : Set M) where
  delta : ℝ
  delta_pos : 0 < delta
  delta_le : delta ≤ 1 / 16
  nhd_disj : Disjoint ((Qv.Q.cornerChart k).chart.scaledEmbed ''
    {z : Euc4 | SwarmV5Geom.cliffRhoSq z < (SwarmV5Geom.cliffR0 + delta) ^ 2})
    (Z_fix ∪ stage3WhitneyObstacle P Qv.Q.S.F')
  capOut : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (v5cCapAIdx Qv k))
  out_range_sub : Set.range capOut.disc.framing ⊆
    Set.range (Qv.capSmooth k (v5cCapAIdx Qv k)).disc.framing ∪
      (Qv.Q.cornerChart k).chart.scaledEmbed ''
        {z : Euc4 | SwarmV5Geom.cliffRhoSq z < (SwarmV5Geom.cliffR0 + delta) ^ 2}
  out_disj_own_punc : Disjoint (Set.range capOut.disc.framing) (Set.range (Qv.Q.torusPuncture k).framing)
  out_disj_own_whitney : Disjoint (Set.range capOut.disc.framing) (Set.range (Qv.Q.S.whitney k).core)
  out_open_disj_body : Disjoint (capOut.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
    (Qv.Q.transverseSurface k).body.thickening
  out_open_disj_par : ∀ (sgn : Bool) {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
    Disjoint (capOut.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      ((SwarmV5.swarmLiftParTorus Qv hLift k sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D)

lemma euc4FstCLM_handleToEuc4 (p : StandardHandle) :
    euc4FstCLM (handleToEuc4 p) = (p.1 : Euc 2) :=
  euc4FstCLM_euc2ProdToEuc4 (p.1.1, p.2.1)

lemma euc4SndCLM_handleToEuc4 (p : StandardHandle) :
    euc4SndCLM (handleToEuc4 p) = (p.2 : Euc 2) :=
  euc4SndCLM_euc2ProdToEuc4 (p.1.1, p.2.1)

/-- Uniform Lebesgue thickening margin for any compact subset `Kc` of an open set `Uc ⊆ Euc4`. -/
lemma v5c_exists_compact_thickening_subset_open {Kc Uc : Set Euc4}
    (hKc : IsCompact Kc) (hUo : IsOpen Uc) (hsub : Kc ⊆ Uc) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ Kc, Metric.ball z ρ ⊆ Uc := by
  choose r_pt hr_pos hr_sub using fun z : Kc => Metric.isOpen_iff.mp hUo z.1 (hsub z.2)
  obtain ⟨s, hs⟩ := hKc.elim_finite_subcover
    (fun z : Kc => Metric.ball z.1 (r_pt z / 2))
    (fun _ => Metric.isOpen_ball)
    (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨z, hz⟩))⟩)
  let ρ : ℝ := s.fold min (1 / 8 : ℝ) (fun z => r_pt z / 2)
  have hρ0 : 0 < ρ := by
    have hgen : ∀ t : Finset Kc, 0 < t.fold min (1 / 8 : ℝ) (fun z => r_pt z / 2) := fun t => by
      induction t using Finset.induction_on with
      | empty => norm_num
      | @insert a t _ ih => rw [Finset.fold_insert_idem]; exact lt_min (half_pos (hr_pos a)) ih
    exact hgen s
  have hρ_le : ∀ a ∈ s, ρ ≤ r_pt a / 2 := fun a ha => by
    have hgen : ∀ t : Finset Kc, a ∈ t → t.fold min (1 / 8 : ℝ) (fun z => r_pt z / 2) ≤ r_pt a / 2 := by
      intro t ht; induction t using Finset.induction_on with
      | empty => exact (Finset.notMem_empty _ ht).elim
      | @insert b t _ ih =>
        rw [Finset.fold_insert_idem]
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih ht')
    exact hgen s ha
  refine ⟨ρ, hρ0, fun z hz w hw => ?_⟩
  rcases Set.mem_iUnion₂.mp (hs hz) with ⟨a, has, hza⟩
  apply hr_sub a
  rw [Metric.mem_ball] at hza hw ⊢
  have hle := hρ_le a has
  calc dist w a.1 ≤ dist w z + dist z a.1 := dist_triangle w z a.1
    _ < ρ + r_pt a / 2 := add_lt_add hw hza
    _ ≤ r_pt a := by linarith

/-- Compact annulus projection helper: projects `z` with `‖fst z‖ ∈ [a - e, b + e], ‖snd z‖ ≤ 1 + e`
to `z₀` in `{a ≤ ‖fst‖ ≤ b ∧ ‖snd‖ ≤ 1}` within distance `2 * e`. -/
lemma v5c_annulus_proj_dist {a b e : ℝ} (ha : 0 < a) (hb : a ≤ b) (he0 : 0 < e)
    (z : Euc4) (hlo : a - e ≤ ‖euc4FstCLM z‖) (hhi : ‖euc4FstCLM z‖ ≤ b + e)
    (hw : ‖euc4SndCLM z‖ ≤ 1 + e) (hpos_u : 0 < ‖euc4FstCLM z‖) :
    ∃ z₀ : Euc4, (a ≤ ‖euc4FstCLM z₀‖ ∧ ‖euc4FstCLM z₀‖ ≤ b ∧ ‖euc4SndCLM z₀‖ ≤ 1) ∧ ‖z - z₀‖ ≤ 2 * e := by
  let u0 : Euc 2 := if ‖euc4FstCLM z‖ < a then (a / ‖euc4FstCLM z‖) • euc4FstCLM z
    else if b < ‖euc4FstCLM z‖ then (b / ‖euc4FstCLM z‖) • euc4FstCLM z else euc4FstCLM z
  let w0 : Euc 2 := if 1 < ‖euc4SndCLM z‖ then (‖euc4SndCLM z‖⁻¹) • euc4SndCLM z else euc4SndCLM z
  let z₀ : Euc4 := euc2ProdToEuc4 (u0, w0)
  have hu0_bd : a ≤ ‖u0‖ ∧ ‖u0‖ ≤ b ∧ ‖euc4FstCLM z - u0‖ ≤ e := by
    dsimp only [u0]; split_ifs with h1 h2
    · have hn : ‖(a / ‖euc4FstCLM z‖) • euc4FstCLM z‖ = a := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg ha.le hpos_u.le), div_mul_cancel₀ _ hpos_u.ne']
      have hsub : euc4FstCLM z - (a / ‖euc4FstCLM z‖) • euc4FstCLM z = (1 - a / ‖euc4FstCLM z‖) • euc4FstCLM z := by module
      refine ⟨hn.ge, hn.le.trans hb, ?_⟩
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by rw [sub_nonpos, one_le_div hpos_u]; linarith)]
      field_simp [hpos_u.ne']; linarith
    · have hb0 : 0 < b := lt_of_lt_of_le ha hb
      have hn : ‖(b / ‖euc4FstCLM z‖) • euc4FstCLM z‖ = b := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hb0.le hpos_u.le), div_mul_cancel₀ _ hpos_u.ne']
      have hsub : euc4FstCLM z - (b / ‖euc4FstCLM z‖) • euc4FstCLM z = (1 - b / ‖euc4FstCLM z‖) • euc4FstCLM z := by module
      refine ⟨hb.trans hn.ge, hn.le, ?_⟩
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by rw [sub_nonneg, div_le_one hpos_u]; linarith)]
      field_simp [hpos_u.ne']; linarith
    · rw [sub_self, norm_zero]; exact ⟨not_lt.mp h1, not_lt.mp h2, he0.le⟩
  have hw0_bd : ‖w0‖ ≤ 1 ∧ ‖euc4SndCLM z - w0‖ ≤ e := by
    dsimp only [w0]; split_ifs with h1
    · have hw0_pos : 0 < ‖euc4SndCLM z‖ := by linarith
      have hn : ‖‖euc4SndCLM z‖⁻¹ • euc4SndCLM z‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw0_pos.le), inv_mul_cancel₀ hw0_pos.ne']
      have hsub : euc4SndCLM z - ‖euc4SndCLM z‖⁻¹ • euc4SndCLM z = (1 - ‖euc4SndCLM z‖⁻¹) • euc4SndCLM z := by module
      refine ⟨hn.le, ?_⟩
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ h1.le)]
      field_simp [hw0_pos.ne']; linarith
    · rw [sub_self, norm_zero]; exact ⟨not_lt.mp h1, he0.le⟩
  refine ⟨z₀, ⟨by rw [euc4FstCLM_euc2ProdToEuc4]; exact hu0_bd.1,
    by rw [euc4FstCLM_euc2ProdToEuc4]; exact hu0_bd.2.1,
    by rw [euc4SndCLM_euc2ProdToEuc4]; exact hw0_bd.1⟩, ?_⟩
  have hsq := euc4_norm_sq_eq_fst_snd (z - z₀)
  rw [map_sub, map_sub, euc4FstCLM_euc2ProdToEuc4, euc4SndCLM_euc2ProdToEuc4] at hsq
  nlinarith [norm_nonneg (z - z₀), norm_nonneg (euc4FstCLM z - u0), norm_nonneg (euc4SndCLM z - w0),
    hu0_bd.2.2, hw0_bd.2]

/-- Compact box margin keeping any smooth map `f` (bounded by `ball 0 2` on `[1 - δ₂', 1] × D²`)
inside `ball 0 4` on a slightly thickened box `[1 - δ₂', 1 + ρ₂/4] × (1 + ρ₂/4)D²`. -/
lemma v5c_exists_box_margin_uturn {f : Euc4 → Euc4} {δ₂' : ℝ}
    (hδ2'0 : 0 < δ₂') (hδ2'1 : δ₂' < 1 / 2)
    (hf_cont : ContinuousOn f {z : Euc4 | 0 < ‖euc4FstCLM z‖})
    (hf_b2 : ∀ z : Euc4, 1 - δ₂' ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 1 → ‖euc4SndCLM z‖ ≤ 1 →
      f z ∈ Metric.ball (0 : Euc4) 2) :
    ∃ ρ₂ : ℝ, 0 < ρ₂ ∧
      ∀ z : Euc4, 1 - δ₂' ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 1 + ρ₂ / 4 → ‖euc4SndCLM z‖ ≤ 1 + ρ₂ / 4 →
        f z ∈ Metric.ball (0 : Euc4) 4 := by
  let U₂ : Set Euc4 := {z : Euc4 | 0 < ‖euc4FstCLM z‖} ∩ {z : Euc4 | ‖f z‖ < 4}
  have hU₂_open : IsOpen U₂ := by
    have hdom : IsOpen {z : Euc4 | 0 < ‖euc4FstCLM z‖} := isOpen_lt continuous_const euc4FstCLM.continuous.norm
    rw [isOpen_iff_mem_nhds]; intro z ⟨hzdom, hz4⟩
    exact Filter.inter_mem (hdom.mem_nhds hzdom)
      ((hf_cont.continuousAt (hdom.mem_nhds hzdom)).norm.preimage_mem_nhds (Iio_mem_nhds hz4))
  let K₂ : Set Euc4 := {z : Euc4 | 1 - δ₂' ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1}
  have hK₂_cpt : IsCompact K₂ :=
    (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset
      ((isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const))) fun z hz => by
      rw [mem_closedBall_zero_iff]; have hsq := euc4_norm_sq_eq_fst_snd z
      have h1 : ‖euc4FstCLM z‖ ^ 2 ≤ 1 := by nlinarith only [norm_nonneg (euc4FstCLM z), hz.2.1]
      have h2 : ‖euc4SndCLM z‖ ^ 2 ≤ 1 := by nlinarith only [norm_nonneg (euc4SndCLM z), hz.2.2]
      nlinarith only [norm_nonneg z, h1, h2, hsq]
  obtain ⟨ρ₂, hρ₂0, hρ₂_ok⟩ := v5c_exists_compact_thickening_subset_open hK₂_cpt hU₂_open fun z hz =>
    ⟨show 0 < ‖euc4FstCLM z‖ by linarith only [hz.1, hδ2'1],
     show ‖f z‖ < 4 by have h2 := mem_ball_zero_iff.mp (hf_b2 z hz.1 hz.2.1 hz.2.2); linarith only [h2]⟩
  refine ⟨ρ₂, hρ₂0, fun z hlo hhi hw => ?_⟩
  obtain ⟨z₀, hz₀, hd⟩ := v5c_annulus_proj_dist (a := 1 - δ₂') (b := 1) (e := ρ₂ / 4)
    (by linarith only [hδ2'1]) (by linarith only [hδ2'0]) (by linarith only [hρ₂0])
    z (by linarith only [hlo, hρ₂0]) hhi hw (by linarith only [hlo, hδ2'1])
  have hball : z ∈ Metric.ball z₀ ρ₂ := by rw [Metric.mem_ball, dist_eq_norm]; linarith only [hd, hρ₂0]
  exact mem_ball_zero_iff.mpr (hρ₂_ok z₀ hz₀ hball).2

omit [SecondCountableTopology M] in
lemma v5c_locally_injective_of_bij_fderiv
    {ext : Euc4 → M} (hext_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ext)
    (hbij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (ext (handleToEuc4 p)) ∘ ext) (handleToEuc4 p)))
    (p : StandardHandle) :
    ∃ U ∈ 𝓝 p, Set.InjOn (fun q : StandardHandle => ext (handleToEuc4 q)) U := by
  let z₀ := handleToEuc4 p
  let e := chartAt Euc4 (ext z₀)
  have he_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (ext z₀) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
  have hcd : ContDiffAt ℝ ∞ (e ∘ ext) z₀ :=
    contMDiffAt_iff_contDiffAt.mp (he_sm.comp z₀ (hext_sm z₀))
  have hsfd : HasStrictFDerivAt (e ∘ ext) (fderiv ℝ (e ∘ ext) z₀) z₀ :=
    (hcd.hasStrictFDerivAt_fderiv (by simp)).congr_fderiv rfl
  let eL : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ ext) z₀).toLinearMap (hbij p)).toContinuousLinearEquiv
  have hsfd' : HasStrictFDerivAt (e ∘ ext) (eL : Euc4 →L[ℝ] Euc4) z₀ := hsfd
  let φ := hsfd'.toOpenPartialHomeomorph (e ∘ ext)
  have hmem : z₀ ∈ φ.source := hsfd'.mem_toOpenPartialHomeomorph_source
  have hcont_h : Continuous handleToEuc4 :=
    contDiff_euc2ProdToEuc4.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  refine ⟨handleToEuc4 ⁻¹' φ.source,
    (φ.open_source.preimage hcont_h).mem_nhds hmem, fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
  have hEq' : φ (handleToEuc4 q₁) = φ (handleToEuc4 q₂) := congrArg e hEq
  exact isEmbedding_handleToEuc4.injective (φ.injOn hq₁ hq₂ hEq')

omit [SecondCountableTopology M] in
lemma v5c_comp_openChart4D_bij
    (φ : OpenChart4D_A4 M) {f : Euc4 → Euc4} {z : Euc4}
    (hf : ContDiffAt ℝ ∞ f z) (hz : f z ∈ φ.dom) (hbij : Function.Bijective (fderiv ℝ f z)) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 ((φ.map ∘ f) z) ∘ (φ.map ∘ f)) z) :=
  φ.comp_regular hf hz hbij

omit [SecondCountableTopology M] in
lemma v5c_comp_openChart4D_contMDiffAt
    (φ : OpenChart4D_A4 M) {f : Euc4 → Euc4} {z : Euc4}
    (hf : ContDiffAt ℝ ∞ f z) (hz : f z ∈ φ.dom) :
    ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (φ.map ∘ f) z :=
  (φ.smooth_on.contMDiffAt (φ.isOpen_dom.mem_nhds hz)).comp z hf.contMDiffAt

lemma v5c_capA_core_disj_clifford_torus
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (k : Qv.Q.S.κ) :
    Disjoint (Set.range (Qv.capSmooth k (v5cCapAIdx Qv k)).disc.core) (Qv.Q.clifford k).torus := by
  let jA := v5cCapAIdx Qv k
  let C_A := Qv.capSmooth k jA
  let C := (Qv.Q.cornerChart k).chart
  have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart k).scale_four
  have hInj4 := C.scaledEmbed_injOn hR4.le
  rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hT
  by_cases hu : ‖(u : Euc 2)‖ = 1
  · let p : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu⟩
    have hfr : C_A.disc.core u = C.scaledEmbed (swarmMeridianAExt (handleToEuc4 p.1)) := by
      change C_A.disc.framing p.1 = _
      rw [C_A.disc.agrees_boundary p, hLift.basisA_map_eq k p]
      change C.scaledEmbed ((swarmModelStage.toThickened.basisA swarmModelIdx0).map p) = _
      rw [← swarmModelMeridianA.agrees_boundary p]; rfl
    rw [Qv.Q.clifford_torus k] at hT; rcases hT with ⟨w, hwCT, hwEq⟩
    rw [hfr] at hwEq
    have hcl := v5c_swarmMeridianAExt_clear_pos
      (z := handleToEuc4 p.1)
      (by rw [euc4FstCLM_handleToEuc4]; change ‖(u : Euc 2)‖ ≤ 5 / 4; linarith)
      (by rw [euc4SndCLM_handleToEuc4]; change ‖(0 : Euc 2)‖ ≤ 9 / 8; rw [norm_zero]; norm_num)
    have hzw := hInj4 (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (SwarmV5Geom.v5geom_cliffordTorus_subset_ball2 hwCT)))
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hcl.1)) hwEq
    rw [← hzw, SwarmV5Geom.v5geom_cliffordTorus_rho0 hwCT] at hcl
    exact lt_irrefl 0 hcl.2.2.2
  · have hu_lt : ‖(u : Euc 2)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp u.2) hu
    have hcore_eq : C_A.disc.core u =
        ((Qv.Q.transverseSurface k).capA ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)).core u :=
      congrFun (congrArg DFunLike.coe (Qv.capSmooth_eq k jA)) (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hnot_body : C_A.disc.core u ∉ (Qv.Q.transverseSurface k).body.coreSurface := by
      rw [hcore_eq]
      exact Set.disjoint_left.mp ((Qv.Q.transverseSurface k).capA_int_disjoint_core _) ⟨u, hu_lt, rfl⟩
    rw [Qv.Q.body_eq k] at hnot_body
    have hpunc : C_A.disc.core u ∈ (Qv.Q.torusPuncture k).core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1} := by
      by_contra hnot; exact hnot_body ⟨hT, hnot⟩
    rcases hpunc with ⟨x, _, hxEq⟩
    exact Set.disjoint_left.mp (Qv.cap_puncture_clear k k jA)
      ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
        (congrFun (congrArg DFunLike.coe (Qv.capSmooth_eq k jA)) _).symm⟩
      ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hxEq⟩

/-- Linear normal-fiber reflection/thinning `(u, (w₀, w₁)) ↦ (u, (w₀, -lam0 * w₁))`. -/
def v5cFlipLam (lam0 : ℝ) : Euc4 →L[ℝ] Euc4 :=
  euc2ProdToEuc4CLM.comp
    (euc4FstCLM.prod
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 2 =>
          if i = 0 then (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM
          else (-lam0) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM))))

lemma v5cFlipLam_apply (lam0 : ℝ) (z : Euc4) :
    v5cFlipLam lam0 z = euc2ProdToEuc4 (euc4FstCLM z,
      (WithLp.toLp 2 ![euc4SndCLM z 0, -(lam0 * euc4SndCLM z 1)] : Euc 2)) := by
  ext i; fin_cases i <;>
    simp [v5cFlipLam, euc2ProdToEuc4CLM, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod]

lemma v5cFlipLam_fst (lam0 : ℝ) (z : Euc4) :
    euc4FstCLM (v5cFlipLam lam0 z) = euc4FstCLM z := by
  rw [v5cFlipLam_apply, euc4FstCLM_euc2ProdToEuc4]

lemma v5cFlipLam_snd_norm_le {lam0 : ℝ} (h0 : 0 ≤ lam0) (h1 : lam0 ≤ 1) (z : Euc4) :
    ‖euc4SndCLM (v5cFlipLam lam0 z)‖ ≤ ‖euc4SndCLM z‖ := by
  rw [v5cFlipLam_apply, euc4SndCLM_euc2ProdToEuc4]
  have hsq1 := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 ![euc4SndCLM z 0, -(lam0 * euc4SndCLM z 1)] : Euc 2)
  have hsq2 := EuclideanSpace.norm_sq_eq (euc4SndCLM z)
  rw [Fin.sum_univ_two] at hsq1 hsq2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, neg_sq, mul_pow] at hsq1 hsq2
  have hlam2 : lam0 ^ 2 ≤ 1 := by nlinarith
  nlinarith [norm_nonneg (WithLp.toLp 2 ![euc4SndCLM z 0, -(lam0 * euc4SndCLM z 1)] : Euc 2),
    norm_nonneg (euc4SndCLM z), sq_nonneg (euc4SndCLM z 1)]

lemma v5cFlipLam_bijective {lam0 : ℝ} (hne : lam0 ≠ 0) :
    Function.Bijective (v5cFlipLam lam0) := by
  have hinj : Function.Injective (v5cFlipLam lam0) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have h0 : z 0 = 0 := by
      have := congrArg (fun x : Euc4 => x 0) hz; rw [v5cFlipLam_apply] at this
      simpa [euc2ProdToEuc4, euc4FstCLM, euc4ToEuc2Prod] using this
    have h1 : z 1 = 0 := by
      have := congrArg (fun x : Euc4 => x 1) hz; rw [v5cFlipLam_apply] at this
      simpa [euc2ProdToEuc4, euc4FstCLM, euc4ToEuc2Prod] using this
    have h2 : z 2 = 0 := by
      have := congrArg (fun x : Euc4 => x 2) hz; rw [v5cFlipLam_apply] at this
      simpa [euc2ProdToEuc4, euc4SndCLM, euc4ToEuc2Prod] using this
    have h3 : z 3 = 0 := by
      have := congrArg (fun x : Euc4 => x 3) hz; rw [v5cFlipLam_apply] at this
      have h3' : -(lam0 * z 3) = 0 := by simpa [euc2ProdToEuc4, euc4SndCLM, euc4ToEuc2Prod] using this
      rcases mul_eq_zero.mp (neg_eq_zero.mp h3') with h | h
      · exact absurd h hne
      · exact h
    ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Smooth radial upper clamp on `{0 < ‖fst z‖}`: equals `id` on `‖fst z‖ ≤ R₁` and keeps
`min ‖fst z‖ R₁ ≤ ‖fst (v5cClampU R₁ R₂ z)‖ ≤ R₂`. -/
def v5cClampR (R₁ R₂ r : ℝ) : ℝ :=
  let s := Real.smoothTransition ((r - R₁) / (R₂ - R₁))
  (1 - s) * r + s * R₂

def v5cClampU (R₁ R₂ : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 ((v5cClampR R₁ R₂ ‖euc4FstCLM z‖ / ‖euc4FstCLM z‖) • euc4FstCLM z, euc4SndCLM z)

lemma contDiffOn_v5cClampU (R₁ R₂ : ℝ) :
    ContDiffOn ℝ ∞ (v5cClampU R₁ R₂) {z : Euc4 | 0 < ‖euc4FstCLM z‖} := by
  unfold v5cClampU v5cClampR
  have hr : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖euc4FstCLM z‖) {z : Euc4 | 0 < ‖euc4FstCLM z‖} := by
    have hsq : ContDiff ℝ ∞ (fun z : Euc4 => (z 0) ^ 2 + (z 1) ^ 2) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.pow 2)
    have hnorm_sq : ∀ z : Euc4, ‖euc4FstCLM z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := fun z => by
      have h := EuclideanSpace.norm_sq_eq (euc4FstCLM z)
      rw [Fin.sum_univ_two] at h
      simpa [euc4FstCLM, euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs] using h
    have hEq : Set.EqOn (fun z : Euc4 => ‖euc4FstCLM z‖) (fun z : Euc4 => Real.sqrt ((z 0) ^ 2 + (z 1) ^ 2))
        {z : Euc4 | 0 < ‖euc4FstCLM z‖} := fun z _ => by
      dsimp only; rw [← hnorm_sq z, Real.sqrt_sq (norm_nonneg _)]
    exact (hsq.contDiffOn.sqrt fun z hz => by
      rw [← hnorm_sq z]; exact ne_of_gt (sq_pos_of_pos hz)).congr hEq
  have hs : ContDiffOn ℝ ∞ (fun z : Euc4 =>
      Real.smoothTransition ((‖euc4FstCLM z‖ - R₁) / (R₂ - R₁))) {z : Euc4 | 0 < ‖euc4FstCLM z‖} :=
    Real.smoothTransition.contDiff.comp_contDiffOn ((hr.sub contDiffOn_const).div_const _)
  have hfac : ContDiffOn ℝ ∞ (fun z : Euc4 =>
      ((1 - Real.smoothTransition ((‖euc4FstCLM z‖ - R₁) / (R₂ - R₁))) * ‖euc4FstCLM z‖ +
        Real.smoothTransition ((‖euc4FstCLM z‖ - R₁) / (R₂ - R₁)) * R₂) / ‖euc4FstCLM z‖)
      {z : Euc4 | 0 < ‖euc4FstCLM z‖} :=
    (((contDiffOn_const.sub hs).mul hr).add (hs.mul contDiffOn_const)).div hr fun _ hz => ne_of_gt hz
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
    ((hfac.smul euc4FstCLM.contDiff.contDiffOn).prodMk euc4SndCLM.contDiff.contDiffOn)

lemma v5cClampU_eq_self {R₁ R₂ : ℝ} (h12 : R₁ < R₂) {z : Euc4}
    (h0 : 0 < ‖euc4FstCLM z‖) (hle : ‖euc4FstCLM z‖ ≤ R₁) :
    v5cClampU R₁ R₂ z = z := by
  unfold v5cClampU v5cClampR; dsimp only
  have hs0 : Real.smoothTransition ((‖euc4FstCLM z‖ - R₁) / (R₂ - R₁)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  rw [hs0, sub_zero, one_mul, zero_mul, add_zero, div_self h0.ne', one_smul]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

lemma v5cClampU_bounds {R₁ R₂ : ℝ} (hR1 : 0 < R₁) (h12 : R₁ < R₂) {z : Euc4}
    (h0 : 0 < ‖euc4FstCLM z‖) :
    min ‖euc4FstCLM z‖ R₁ ≤ ‖euc4FstCLM (v5cClampU R₁ R₂ z)‖ ∧
    ‖euc4FstCLM (v5cClampU R₁ R₂ z)‖ ≤ R₂ ∧
    euc4SndCLM (v5cClampU R₁ R₂ z) = euc4SndCLM z := by
  have hs0 : 0 ≤ Real.smoothTransition ((‖euc4FstCLM z‖ - R₁) / (R₂ - R₁)) := Real.smoothTransition.nonneg _
  have hs1 : Real.smoothTransition ((‖euc4FstCLM z‖ - R₁) / (R₂ - R₁)) ≤ 1 := Real.smoothTransition.le_one _
  have hcr_pos : 0 < v5cClampR R₁ R₂ ‖euc4FstCLM z‖ := by
    unfold v5cClampR; dsimp only
    by_cases h1 : Real.smoothTransition ((‖euc4FstCLM z‖ - R₁) / (R₂ - R₁)) = 1
    · rw [h1]; linarith
    · have hlt : Real.smoothTransition ((‖euc4FstCLM z‖ - R₁) / (R₂ - R₁)) < 1 := lt_of_le_of_ne hs1 h1
      nlinarith
  have hnorm : ‖euc4FstCLM (v5cClampU R₁ R₂ z)‖ = v5cClampR R₁ R₂ ‖euc4FstCLM z‖ := by
    unfold v5cClampU
    rw [euc4FstCLM_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (div_nonneg hcr_pos.le h0.le),
      div_mul_cancel₀ _ h0.ne']
  refine ⟨?_, ?_, by unfold v5cClampU; rw [euc4SndCLM_euc2ProdToEuc4]⟩
  · rw [hnorm]; unfold v5cClampR; dsimp only
    by_cases hle : ‖euc4FstCLM z‖ ≤ R₁
    · have h0' : Real.smoothTransition ((‖euc4FstCLM z‖ - R₁) / (R₂ - R₁)) = 0 :=
        Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      rw [h0', sub_zero, one_mul, zero_mul, add_zero]; exact min_le_left _ _
    · push Not at hle
      have hge : R₁ ≤ (1 - Real.smoothTransition ((‖euc4FstCLM z‖ - R₁) / (R₂ - R₁))) * ‖euc4FstCLM z‖ +
          Real.smoothTransition ((‖euc4FstCLM z‖ - R₁) / (R₂ - R₁)) * R₂ := by nlinarith
      exact (min_le_right _ _).trans hge
  · rw [hnorm]; unfold v5cClampR; dsimp only
    by_cases hle : ‖euc4FstCLM z‖ ≤ R₂
    · nlinarith
    · push Not at hle
      have h1' : Real.smoothTransition ((‖euc4FstCLM z‖ - R₁) / (R₂ - R₁)) = 1 :=
        Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith))
      rw [h1']; linarith

lemma v5cUTurnExt4D_z3_gt_1_64 {h δ₂ lam0 : ℝ} {z : Euc4}
    (hw : ‖euc4SndCLM z‖ ≤ 1) (hz3_pos : 0 < (v5cUTurnExt4D h δ₂ lam0 z) 3)
    (hsnd_gt1 : 1 < ‖euc4SndCLM (v5cUTurnExt4D h δ₂ lam0 z)‖) :
    (1 / 64 : ℝ) < (v5cUTurnExt4D h δ₂ lam0 z) 3 := by
  have hw0 : |euc4SndCLM z 0 / 8| ≤ 9 / 64 := by
    have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) 0).trans hw
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hsh_lo : (1 / 48 : ℝ) < swarmShiftAngle (euc4SndCLM z 0 / 8) := by
    have hmono := strictMono_swarmShiftAngle.monotone (abs_le.mp hw0).1
    have hsin : (9 / 64 : ℝ) - (9 / 64 : ℝ) ^ 3 / 6 < Real.sin (9 / 64) :=
      Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 9 / 64)
    have hlo : (1 / 48 : ℝ) < swarmShiftAngle (-(9 / 64)) := by
      unfold swarmShiftAngle; rw [Real.sin_neg]; linarith
    linarith
  have hsh_hi : swarmShiftAngle (euc4SndCLM z 0 / 8) < 1 / 4 := by
    have hmono := strictMono_swarmShiftAngle.monotone (abs_le.mp hw0).2
    have hsin : (9 / 64 : ℝ) - (9 / 64 : ℝ) ^ 3 / 6 < Real.sin (9 / 64) :=
      Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 9 / 64)
    have hhi : swarmShiftAngle (9 / 64) < 1 / 4 := by unfold swarmShiftAngle; linarith
    linarith
  have hsin_gt : (1 / 64 : ℝ) < Real.sin (swarmShiftAngle (euc4SndCLM z 0 / 8)) := by
    have hmono : Real.sin (1 / 48) ≤ Real.sin (swarmShiftAngle (euc4SndCLM z 0 / 8)) :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
        ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩ hsh_lo.le
    have h148 := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 48)
    nlinarith
  set Y := 1 + (v5cUTurnXY h δ₂ lam0 ((1 - ‖euc4FstCLM z‖) / δ₂) (euc4SndCLM z 1)).2
  have hz3_eq : (v5cUTurnExt4D h δ₂ lam0 z) 3 = Y * Real.sin (swarmShiftAngle (euc4SndCLM z 0 / 8)) := by
    unfold v5cUTurnExt4D; dsimp only [Y]; simp [euc2ProdToEuc4, rotAngle2D, torusBaseE0]
  have hsnd_eq : ‖euc4SndCLM (v5cUTurnExt4D h δ₂ lam0 z)‖ = |Y| := by
    unfold v5cUTurnExt4D; dsimp only [Y]
    rw [euc4SndCLM_euc2ProdToEuc4, norm_smul, norm_rotAngle2D, norm_torusBaseE0, mul_one, Real.norm_eq_abs]
  have hY_pos : 0 < Y := by rw [hz3_eq] at hz3_pos; nlinarith [hsin_gt]
  rw [hsnd_eq, abs_of_pos hY_pos] at hsnd_gt1
  rw [hz3_eq]; nlinarith

/-- **Case 1** (`a < 0`): `C_A` is already strictly outward on an inner collar; finishes directly
via `v5c_outward_capA_finish_from_collar`. -/
lemma v5c_outward_capA_case1
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (k : Qv.Q.S.κ) {Z_fix : Set M}
    {δ : ℝ} (hδ0 : 0 < δ) (hδ16 : δ ≤ 1 / 16)
    (hδ_disj : Disjoint ((Qv.Q.cornerChart k).chart.scaledEmbed ''
      {z : Euc4 | SwarmV5Geom.cliffRhoSq z < (SwarmV5Geom.cliffR0 + δ) ^ 2})
      (Z_fix ∪ stage3WhitneyObstacle P Qv.Q.S.F'))
    {W_A W : Set Euc4} {H : Euc4 → Euc4}
    (hWA_ok : ∀ z ∈ W_A, swarmMeridianAExt z ∈ Metric.ball (0 : Euc4) 2 ∧
      Function.Bijective (fderiv ℝ swarmMeridianAExt z))
    (hW_open : IsOpen W) (hAtt_W : v5cAttachingEuc4 ⊆ W)
    (hH_cd : ContDiffOn ℝ ∞ H W)
    (hH_in : ∀ z ∈ W, H z ∈ W_A ∧
      (Qv.Q.cornerChart k).chart.scaledEmbed (swarmMeridianAExt (H z)) =
        (Qv.capSmooth k (v5cCapAIdx Qv k)).disc.extMap z)
    (hH_id : ∀ z ∈ v5cAttachingEuc4, H z = z)
    (hneg : ∀ z ∈ v5cAttachingEuc4,
      inner ℝ (euc4FstCLM z) (euc4FstCLM (fderiv ℝ H z (euc2ProdToEuc4 (euc4FstCLM z, 0)))) < 0) :
    Nonempty (V5COutwardCapAData Qv hLift k Z_fix) := by
  let jA := v5cCapAIdx Qv k
  let C_A := Qv.capSmooth k jA
  obtain ⟨ε₁, hε₁0, hε₁4, hε₁_ok⟩ := v5c_collar_norm_sign_of_radial_deriv hW_open hAtt_W hH_cd hH_id
    (sgn := -1) fun z hz => by have := hneg z hz; linarith
  have hCA_rng : Set.range C_A.disc.framing = Set.range (preparedCapFraming (Qv.Q.transverseSurface k) jA) := by
    rw [Qv.capSmooth_eq k jA]
  obtain ⟨C_outA, hout_sub, hout_punc, hout_whit, hout_body, hout_par⟩ :=
    v5c_outward_capA_finish_from_collar Qv hLift k hδ0 hδ16 hδ_disj C_A (r₁ := 1 - ε₁)
      (by linarith) (by linarith) Set.subset_union_left
      (by rw [hCA_rng]; exact Qv.cap_puncture_clear k k jA)
      ((Qv.Q.final_cap_whitney_clear k jA).mono hCA_rng.subset
        (Set.subset_iUnion (fun l => Set.range (Qv.Q.S.whitney l).core) k))
      (v5c_capA_core_disj_clifford_torus Qv hLift k)
      (fun p hp_lo hp_hi => by
        have h1 : 1 - ε₁ ≤ ‖euc4FstCLM (handleToEuc4 p)‖ := by rw [euc4FstCLM_handleToEuc4]; exact hp_lo
        have h2 : ‖euc4FstCLM (handleToEuc4 p)‖ < 1 := by rw [euc4FstCLM_handleToEuc4]; exact hp_hi
        have h3 : ‖euc4SndCLM (handleToEuc4 p)‖ ≤ 1 := by
          rw [euc4SndCLM_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2
        obtain ⟨hzW, hsign, hw_le⟩ := hε₁_ok (handleToEuc4 p) h1 h2 h3
        obtain ⟨hHWA, hHEq⟩ := hH_in (handleToEuc4 p) hzW
        have hgt1 : 1 < ‖euc4FstCLM (H (handleToEuc4 p))‖ := by
          nlinarith [norm_nonneg (euc4FstCLM (H (handleToEuc4 p)))]
        refine ⟨swarmMeridianAExt (H (handleToEuc4 p)), (hWA_ok _ hHWA).1,
          v5c_swarmMeridianAExt_cliffRhoSq_gt_of_gt_one hgt1 hw_le, ?_⟩
        rw [← C_A.disc.extMap_eq p, ← hHEq])
      (fun p hp1 => by
        have hatt : handleToEuc4 p ∈ v5cAttachingEuc4 :=
          ⟨by rw [euc4FstCLM_handleToEuc4]; exact hp1,
           by rw [euc4SndCLM_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2⟩
        obtain ⟨hHWA, hHEq⟩ := hH_in (handleToEuc4 p) (hAtt_W hatt)
        rw [hH_id _ hatt] at hHWA hHEq
        refine ⟨swarmMeridianAExt (handleToEuc4 p), (hWA_ok _ hHWA).1, ?_, ?_⟩
        · obtain ⟨hn1, hn2⟩ := v5c_swarmMeridianAExt_norms (z := handleToEuc4 p)
            (by rw [euc4SndCLM_handleToEuc4]; exact (mem_closedBall_zero_iff.mp p.2.2).trans (by norm_num))
          rw [euc4FstCLM_handleToEuc4, hp1, one_mul] at hn1
          unfold SwarmV5Geom.cliffRhoSq; rw [hn1, hn2, SwarmV5Geom.cliffR0_sq]
          set c := Real.cos (euc4SndCLM (handleToEuc4 p) 1 / 8)
          set s := Real.sin (euc4SndCLM (handleToEuc4 p) 1 / 8)
          have hsc : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
          nlinarith
        · rw [← C_A.disc.extMap_eq p, ← hHEq])
  exact ⟨⟨δ, hδ0, hδ16, hδ_disj, C_outA, hout_sub, hout_punc, hout_whit, hout_body, hout_par⟩⟩

end OutwardCapAPrepare

#print axioms v5c_outward_capA_case1

end SwarmV5Close

end Poincare4DModern.Core
