import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2C2_GlobalBodyFamily4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_05A1_ChildACollarEntry4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_02_TopCapTransferAndAssembler4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_04B_Assembly_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_04C1_Obstruction16Detour4D

/-!
# Frontier #3 Stage-4 `Sub2.5` — Module 04C2A: Parallel Offset Choice & Sharp Shell Plan
(`BKKPR15_16Stage4_SwarmP1AExtra_05E_04C2A_ParOffsetsAndShellPlan4D`)

Provides the zero-circularity pre-body infrastructure for `05E_04C2B`, `05E_05` (`ChildA`), and
`05E_06` (`ChildB`):

1. **Per-Label Finiteness & Strict Alpha-Band Gap (`extra05E_04C2A_parTorus_target_finite`,
   `extra05E_04C2A_parTorus_alpha_gap`)**:
   - Only finitely many Stage-1 `.parallelTorus` punctures target any fixed Clifford torus `l`.
   - Any two distinct `.parallelTorus` punctures targeting the same `l` have strictly separated
     normal bands `ρ₁ + ρ₂ < |8 * α₁ - 8 * α₂|`.
2. **Simultaneous Parallel Offset & Boundary-Collar Clearance Choice (`Extra05EParOffsetChoice`,
   `extra05E_04C2A_exists_parOffsetChoice`)**:
   - Picks `o_A l > 0` (`< α_min l`, `< deltaInjA l / 8`) and `o_B l < 0` (`-o_B l < α_min l`)
     so `M_B1 l`'s C-detour stays strictly in `w₁ < 0` (never crossing `w₁ = 0` = `v0ModelOuterSlab`!)
     while simultaneously transferring `hHit_inner`, `hHit_transv`, and `SwarmFilledPairing` at
     `extra05_r1CapRadius η_fill` via `05E_02.extra05E_parSubCap_simultaneous_transfer`.
   - Picks `r_bdy_clear l ∈ [3/4, 1)` isolating the outer collar of `M_A1 l` and `M_B1 l` from
     all foreign `G.C z` cores, inner `G.C z` cores on `l`, foreign `M_B1 m` cores, and foreign
     `exactNeckAndSlab Qv m`.
3. **Sharp Global Shell Plan (`Extra05EShellPlan`, `extra05E_04C2A_exists_shellPlan`)**:
   - Wraps `S2BGlobalShellPlan` together with the 9 sharp shell bounds (`|τ_star - τ_p| < τ_min/4`,
     `τ_min ≤ |τ_p₁ - τ_p₂|`, `|τ_star| ≤ 1/32`, `|φ_star| ≤ 1/64`, `|s_star| ≤ 1/64`,
     `ε_t1 ≤ τ_min/8`, `ε_t0 ≤ ε_s/8`, `2 ε_t0₁ + 2 ε_t0₂ < |ε_s₁ - ε_s₂|`, `ε_s + 2 ε_t0 < δ_col_opp`),
     opposite-collar pullback strictly beyond `r_bdy_clear l_y`, and `ChildB` meridian slide-arc
     margin `ε_mer t ∈ (0, ε_min_tor t / 2)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Per-Label Finiteness, Alpha-Band Gap & Parallel Offset Choice -/

section ParOffsetsAndCollarClear

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Exact `basisA` parallel-subcap boundary identity for any Stage-1 `.parallelTorus` puncture. -/
private lemma extra05E_04C2A_parTorus_basisA_eq
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hj : S1.isParTorus k j) (p : attachingRegion) :
    let l := S1.parTorusLabel k j hj
    let sgn := S1.parTorusSgn k j hj
    let α := S1.parTorusAlpha k j hj
    have hb := S1.parTorus_bounds k j hj
    (S1.t k).torusMap j (torusBasisAMap p) =
      ((Qv.capSmooth l (extra05_capAIdx Qv l)).swarmParSubCap sgn
        (show |8 * α| ≤ 1 / 2 by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith [hb.1])
        hb.2.1 hb.2.2).disc.framing p.1 := by
  cases hk : S1.kind k j with
  | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hj
  | parallelTorus l₀ sgn₀ α₀ ρ₀ hα₀ hρ₀0 hρ₀ hbasisA _ =>
    obtain ⟨hl, hsgn, hα, hρ⟩ := S1.parTorus_eq_of_kind k j hk hj
    subst l₀; subst sgn₀; subst α₀; subst ρ₀; exact hbasisA p

/-- Exact `basisB` parallel-subcap boundary identity for any Stage-1 `.parallelTorus` puncture. -/
private lemma extra05E_04C2A_parTorus_basisB_eq
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hj : S1.isParTorus k j) (p : attachingRegion) :
    let l := S1.parTorusLabel k j hj
    let sgn := S1.parTorusSgn k j hj
    let α := S1.parTorusAlpha k j hj
    have hb := S1.parTorus_bounds k j hj
    (S1.t k).torusMap j (torusBasisBMap p) =
      ((Qv.capSmooth l (extra05_capBIdx Qv l)).swarmParSubCap sgn
        (show |-(8 * α)| ≤ 1 / 2 by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith [hb.1])
        hb.2.1 hb.2.2).disc.framing p.1 := by
  cases hk : S1.kind k j with
  | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hj
  | parallelTorus l₀ sgn₀ α₀ ρ₀ hα₀ hρ₀0 hρ₀ _ hbasisB =>
    obtain ⟨hl, hsgn, hα, hρ⟩ := S1.parTorus_eq_of_kind k j hk hj
    subst l₀; subst sgn₀; subst α₀; subst ρ₀; exact hbasisB p

/-- Every `swarmRound2ModelExactNeckAndSlab Qv m` lies inside `(Qv.Q.cornerChart m).chart.imgBall`. -/
private lemma extra05E_04C2A_neckSlab_sub_imgBall
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (m : Qv.Q.S.κ) :
    SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ⊆ (Qv.Q.cornerChart m).chart.imgBall := by
  rintro x (⟨u, hu, rfl⟩ | ⟨z, ⟨p, hp, rfl⟩, rfl⟩)
  · exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
      ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (v0ModelNeckAndSlab_subset_ball2 (Or.inl ⟨u, hu, rfl⟩))), rfl⟩
  · exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
      ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩)), rfl⟩

/-- Every `swarmRound2ModelExactNeckAndSlab Qv m` is compact. -/
private lemma extra05E_04C2A_neckSlab_isCompact
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (m : Qv.Q.S.κ) :
    IsCompact (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  have hne_cl : IsClosed (swarmContractionNeck : Set SphereS2) :=
    isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs continuous_const
  have hNeck_cpt : IsCompact v0ModelExactNeck :=
    hne_cl.isCompact.image ((contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp
      (continuous_subtype_val.prodMk continuous_const))
  have hsl_cl : IsClosed {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} :=
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
      (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)) continuous_const)
  have hSlab_cpt : IsCompact v0ModelOuterSlab :=
    hsl_cl.isCompact.image swarmModelMeridianB.framing.continuous
  have hEq : SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m =
      (Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelNeckAndSlab := by
    ext x; constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨z, ⟨p, hp, rfl⟩, rfl⟩)
      · exact ⟨_, Or.inl ⟨u, hu, rfl⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨p, hp, rfl⟩, rfl⟩
    · rintro ⟨z, (⟨u, hu, rfl⟩ | ⟨p, hp, rfl⟩), rfl⟩
      · exact Or.inl ⟨u, hu, rfl⟩
      · exact Or.inr ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  rw [hEq]
  exact (hNeck_cpt.union hSlab_cpt).image_of_continuousOn
    (((Qv.Q.cornerChart m).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart m).scale_four.le).mono
      fun z hz => Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (v0ModelNeckAndSlab_subset_ball2 hz)))

omit [SecondCountableTopology M] in
/-- Open regular neighborhood around any compact subset of `handleToEuc4 '' univ` for a `SmoothCap4D`. -/
private lemma extra05E_04C2A_open_bij_nhds
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    {K_c : Set Euc4} (hK_sub : K_c ⊆ Set.range handleToEuc4) :
    ∃ U_reg : Set Euc4, IsOpen U_reg ∧ K_c ⊆ U_reg ∧
      ∀ w ∈ U_reg, Function.Bijective (fderiv ℝ (chartAt Euc4 (C.disc.extMap w) ∘ C.disc.extMap) w) := by
  have hpt : ∀ z ∈ K_c, ∃ V : Set Euc4, IsOpen V ∧ z ∈ V ∧
      ∀ w ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 (C.disc.extMap w) ∘ C.disc.extMap) w) := by
    intro z hz
    rcases hK_sub hz with ⟨p, rfl⟩
    let e := chartAt Euc4 (C.disc.extMap (handleToEuc4 p))
    have hsrc : C.disc.extMap (handleToEuc4 p) ∈ e.source := mem_chart_source Euc4 _
    let Ue : Set Euc4 := C.disc.extMap ⁻¹' e.source
    have hUe_open : IsOpen Ue := e.open_source.preimage C.disc.contMDiff_extMap.continuous
    have hef_cd : ContDiffOn ℝ ∞ (e ∘ C.disc.extMap) Ue := by
      intro w hw
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ C.disc.extMap) w :=
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds hw)).comp w (C.disc.contMDiff_extMap w)
      exact (contMDiffAt_iff_contDiffAt.mp h1).contDiffWithinAt
    let V : Set Euc4 := {w : Euc4 | w ∈ Ue ∧ Function.Bijective (fderiv ℝ (e ∘ C.disc.extMap) w)}
    have hV_open : IsOpen V := s2b_isOpen_bijective_fderiv hUe_open hef_cd
    have hp_V : handleToEuc4 p ∈ V := ⟨hsrc, C.bij_fderiv p⟩
    refine ⟨V, hV_open, hp_V, fun w hw => ?_⟩
    obtain ⟨hw_esrc, hbij_e⟩ := hw
    let e' := chartAt Euc4 (C.disc.extMap w)
    have hw_tgt : e (C.disc.extMap w) ∈ e.target := e.map_source hw_esrc
    have hw_esrc' : C.disc.extMap w ∈ e'.source := mem_chart_source Euc4 _
    have hw_tgt' : e' (C.disc.extMap w) ∈ e'.target := e'.map_source hw_esrc'
    have htrans_cd : ContDiffAt ℝ ∞ (e' ∘ e.symm) (e (C.disc.extMap w)) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e' ∘ e.symm) (e (C.disc.extMap w)) :=
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e'.open_source.mem_nhds (by rw [e.left_inv hw_esrc]; exact hw_esrc'))).comp _
          ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := C.disc.extMap (handleToEuc4 p))).contMDiffAt
            (e.open_target.mem_nhds hw_tgt))
      exact contMDiffAt_iff_contDiffAt.mp h1
    have htrans_inv_cd : ContDiffAt ℝ ∞ (e ∘ e'.symm) (e' (C.disc.extMap w)) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ e'.symm) (e' (C.disc.extMap w)) :=
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (by rw [e'.left_inv hw_esrc']; exact hw_esrc))).comp _
          ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := C.disc.extMap w)).contMDiffAt
            (e'.open_target.mem_nhds hw_tgt'))
      exact contMDiffAt_iff_contDiffAt.mp h1
    have htr_bij : Function.Bijective (fderiv ℝ (e' ∘ e.symm) (e (C.disc.extMap w))) := by
      have hopen1 : IsOpen (e.target ∩ e.symm ⁻¹' e'.source) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target e'.open_source
      have hopen2 : IsOpen (e'.target ∩ e'.symm ⁻¹' e.source) :=
        e'.continuousOn_symm.isOpen_inter_preimage e'.open_target e.open_source
      have hid1 : ((e ∘ e'.symm) ∘ (e' ∘ e.symm)) =ᶠ[𝓝 (e (C.disc.extMap w))] id := by
        filter_upwards [hopen1.mem_nhds ⟨hw_tgt, by
          change e.symm (e (C.disc.extMap w)) ∈ e'.source; rw [e.left_inv hw_esrc]; exact hw_esrc'⟩] with y hy
        simp only [Function.comp_apply, id_eq]; rw [e'.left_inv hy.2, e.right_inv hy.1]
      have hid2 : ((e' ∘ e.symm) ∘ (e ∘ e'.symm)) =ᶠ[𝓝 (e' (C.disc.extMap w))] id := by
        filter_upwards [hopen2.mem_nhds ⟨hw_tgt', by
          change e'.symm (e' (C.disc.extMap w)) ∈ e.source; rw [e'.left_inv hw_esrc']; exact hw_esrc⟩] with y hy
        simp only [Function.comp_apply, id_eq]; rw [e.left_inv hy.2, e'.right_inv hy.1]
      have hpt1 : (e' ∘ e.symm) (e (C.disc.extMap w)) = e' (C.disc.extMap w) := by
        simp only [Function.comp_apply]; rw [e.left_inv hw_esrc]
      have hpt2 : (e ∘ e'.symm) (e' (C.disc.extMap w)) = e (C.disc.extMap w) := by
        simp only [Function.comp_apply]; rw [e'.left_inv hw_esrc']
      have hcomp1 := fderiv_comp (e (C.disc.extMap w))
        (hpt1.symm ▸ htrans_inv_cd.differentiableAt (by simp))
        (htrans_cd.differentiableAt (by simp))
      rw [hid1.fderiv_eq, fderiv_id] at hcomp1
      have hcomp2 := fderiv_comp (e' (C.disc.extMap w))
        (hpt2.symm ▸ htrans_cd.differentiableAt (by simp))
        (htrans_inv_cd.differentiableAt (by simp))
      rw [hid2.fderiv_eq, fderiv_id] at hcomp2
      exact ⟨fun a b h => by
          have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp1
          have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp1
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
          rw [ha, hb, h],
        fun y => ⟨fderiv ℝ (e ∘ e'.symm) (e' (C.disc.extMap w)) y, by
          have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hcomp2
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hpt2] at hy
          exact hy.symm⟩⟩
    have heq_loc : (e' ∘ C.disc.extMap) =ᶠ[𝓝 w] (e' ∘ e.symm) ∘ (e ∘ C.disc.extMap) := by
      filter_upwards [hUe_open.mem_nhds hw_esrc] with y hy
      simp only [Function.comp_apply]; rw [e.left_inv hy]
    have he_cd_w : ContDiffAt ℝ ∞ (e ∘ C.disc.extMap) w :=
      hef_cd.contDiffAt (hUe_open.mem_nhds hw_esrc)
    rw [heq_loc.fderiv_eq, fderiv_comp w (htrans_cd.differentiableAt (by simp)) (he_cd_w.differentiableAt (by simp))]
    exact htr_bij.comp hbij_e
  choose V hV_open hV_mem hV_bij using hpt
  exact ⟨⋃ z : K_c, V z.1 z.2, isOpen_iUnion fun _ => hV_open _ _,
    fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hV_mem z hz⟩, fun w hw => by
      rcases Set.mem_iUnion.mp hw with ⟨z, hzw⟩; exact hV_bij z.1 z.2 w hzw⟩

/-- Only finitely many Stage-1 `.parallelTorus` punctures target a fixed Clifford torus label `l`. -/
lemma extra05E_04C2A_parTorus_target_finite
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ) :
    {t : SwarmV5.SwarmStage1ParPunctureIdx S1 | S1.parTorusLabel t.1 t.2.1 t.2.2 = l}.Finite := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp
      (isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  let K_bdy : Set M := Set.range (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capAIdx Qv l)).map
  have hK_cpt : IsCompact K_bdy :=
    isCompact_range (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capAIdx Qv l)).isEmbedding.continuous
  have hFin_k : {k : Qv.Q.S.κ | ((S1.T k).stage.toThickened.thickening ∩ K_bdy).Nonempty}.Finite :=
    extra05E_lf_finite_inter_compact (s2b_stage1_thickening_lf S1) hK_cpt
  have hSub : {t : SwarmV5.SwarmStage1ParPunctureIdx S1 | S1.parTorusLabel t.1 t.2.1 t.2.2 = l} ⊆
      ⋃ k ∈ {k : Qv.Q.S.κ | ((S1.T k).stage.toThickened.thickening ∩ K_bdy).Nonempty},
        Set.range (fun j : {j : Fin (S1.C k).g // S1.isParTorus k j} => (⟨k, j⟩ : SwarmV5.SwarmStage1ParPunctureIdx S1)) := by
    rintro ⟨k, ⟨j, hj⟩⟩ hl
    refine mem_iUnion₂.mpr ⟨k, ?_, ⟨j, hj⟩, rfl⟩
    have hA_eq := extra05E_04C2A_parTorus_basisA_eq S1 k j hj extra05E_baseAttPt
    have hmem_T : (S1.t k).torusMap j (torusBasisAMap extra05E_baseAttPt) ∈ (S1.T k).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq k]
      exact Or.inr (mem_iUnion.mpr ⟨j, torusBasisAMap extra05E_baseAttPt,
        s2bCollarOutPt_mem_model false extra05E_baseAttPt, rfl⟩)
    refine ⟨(S1.t k).torusMap j (torusBasisAMap extra05E_baseAttPt), hmem_T, ?_⟩
    rw [hA_eq, ((Qv.capSmooth _ _).swarmParSubCap _ _ _ _).disc.agrees_boundary extra05E_baseAttPt]
    subst hl
    exact ⟨_, rfl⟩
  exact (hFin_k.biUnion fun _ _ => Set.finite_range _).subset hSub

/-- Any two distinct Stage-1 `.parallelTorus` punctures targeting the same Clifford torus `l` have
strictly disjoint normal bands `ρ₁ + ρ₂ < |8 * α₁ - 8 * α₂|`. -/
lemma extra05E_04C2A_parTorus_alpha_gap
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {t₁ t₂ : SwarmV5.SwarmStage1ParPunctureIdx S1} (hne : t₁ ≠ t₂)
    (hl : S1.parTorusLabel t₁.1 t₁.2.1 t₁.2.2 = S1.parTorusLabel t₂.1 t₂.2.1 t₂.2.2) :
    S1.parTorusRho t₁.1 t₁.2.1 t₁.2.2 + S1.parTorusRho t₂.1 t₂.2.1 t₂.2.2 <
      |8 * S1.parTorusAlpha t₁.1 t₁.2.1 t₁.2.2 - 8 * S1.parTorusAlpha t₂.1 t₂.2.1 t₂.2.2| := by
  by_contra hle
  push Not at hle
  set α₁ := S1.parTorusAlpha t₁.1 t₁.2.1 t₁.2.2
  set α₂ := S1.parTorusAlpha t₂.1 t₂.2.1 t₂.2.2
  set ρ₁ := S1.parTorusRho t₁.1 t₁.2.1 t₁.2.2
  set ρ₂ := S1.parTorusRho t₂.1 t₂.2.1 t₂.2.2
  set sgn₁ := S1.parTorusSgn t₁.1 t₁.2.1 t₁.2.2
  set sgn₂ := S1.parTorusSgn t₂.1 t₂.2.1 t₂.2.2
  have hb₁ := S1.parTorus_bounds t₁.1 t₁.2.1 t₁.2.2
  have hb₂ := S1.parTorus_bounds t₂.1 t₂.2.1 t₂.2.2
  have hρ1 : 0 < ρ₁ := hb₁.2.1
  have hρ2 : 0 < ρ₂ := hb₂.2.1
  have hsum_pos : 0 < ρ₁ + ρ₂ := by linarith
  let y_mid : ℝ := (ρ₂ * (8 * α₁) + ρ₁ * (8 * α₂)) / (ρ₁ + ρ₂)
  let s1 : ℝ := if sgn₁ then -1 else 1
  let s2 : ℝ := if sgn₂ then -1 else 1
  have hs1_sq : s1 * s1 = 1 := by dsimp only [s1]; cases sgn₁ <;> norm_num
  have hs2_sq : s2 * s2 = 1 := by dsimp only [s2]; cases sgn₂ <;> norm_num
  have habs_s1 : |s1| = 1 := by dsimp only [s1]; cases sgn₁ <;> norm_num
  have habs_s2 : |s2| = 1 := by dsimp only [s2]; cases sgn₂ <;> norm_num
  let v1 : ℝ := s1 * ((y_mid - 8 * α₁) / ρ₁)
  let v2 : ℝ := s2 * ((y_mid - 8 * α₂) / ρ₂)
  have hv1_abs : |v1| ≤ 1 := by
    dsimp only [v1, y_mid]
    rw [abs_mul, habs_s1, one_mul, abs_div, abs_of_pos hρ1, div_le_one hρ1]
    have hdiff : (ρ₂ * (8 * α₁) + ρ₁ * (8 * α₂)) / (ρ₁ + ρ₂) - 8 * α₁ =
        -(ρ₁ * (8 * α₁ - 8 * α₂)) / (ρ₁ + ρ₂) := by field_simp [hsum_pos.ne']; ring
    rw [hdiff, abs_div, abs_neg, abs_mul, abs_of_pos hρ1, abs_of_pos hsum_pos, div_le_iff₀ hsum_pos]
    nlinarith
  have hv2_abs : |v2| ≤ 1 := by
    dsimp only [v2, y_mid]
    rw [abs_mul, habs_s2, one_mul, abs_div, abs_of_pos hρ2, div_le_one hρ2]
    have hdiff : (ρ₂ * (8 * α₁) + ρ₁ * (8 * α₂)) / (ρ₁ + ρ₂) - 8 * α₂ =
        (ρ₂ * (8 * α₁ - 8 * α₂)) / (ρ₁ + ρ₂) := by field_simp [hsum_pos.ne']; ring
    rw [hdiff, abs_div, abs_mul, abs_of_pos hρ2, abs_of_pos hsum_pos, div_le_iff₀ hsum_pos]
    nlinarith
  let mkAtt (v : ℝ) (hv : |v| ≤ 1) : attachingRegion :=
    ⟨(⟨torusBaseE0, mem_closedBall_zero_iff.mpr norm_torusBaseE0.le⟩,
      ⟨WithLp.toLp 2 ![(0 : ℝ), v], mem_closedBall_zero_iff.mpr (by
        have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), v] : Euc 2)‖ ^ 2 = v ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
        have hv2 : v ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg v]
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), v] : Euc 2)])⟩),
     mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩
  let p₁ := mkAtt v1 hv1_abs
  let p₂ := mkAtt v2 hv2_abs
  have hEq1 := extra05E_04C2A_parTorus_basisA_eq S1 t₁.1 t₁.2.1 t₁.2.2 p₁
  have hEq2 := extra05E_04C2A_parTorus_basisA_eq S1 t₂.1 t₂.2.1 t₂.2.2 p₂
  have h8_1 : |8 * α₁| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith [hb₁.1]
  have h8_2 : |8 * α₂| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith [hb₂.1]
  have hcoord :
      swarmParAttachingCoord sgn₁ h8_1 hb₁.2.1 hb₁.2.2 p₁ =
      swarmParAttachingCoord sgn₂ h8_2 hb₂.2.1 hb₂.2.2 p₂ := by
    apply Subtype.ext; apply Prod.ext
    · rfl
    · apply Subtype.ext; ext i; fin_cases i
      · simp [swarmParAttachingCoord, p₁, p₂, mkAtt]
      · simp only [swarmParAttachingCoord, p₁, p₂, mkAtt, Matrix.cons_val_one]
        have h1 : 8 * α₁ + (if sgn₁ then -ρ₁ else ρ₁) * v1 = y_mid := by
          have : (if sgn₁ then -ρ₁ else ρ₁) = s1 * ρ₁ := by dsimp only [s1]; cases sgn₁ <;> simp
          rw [this]; dsimp only [v1]
          have : s1 * ρ₁ * (s1 * ((y_mid - 8 * α₁) / ρ₁)) = (s1 * s1) * (ρ₁ * ((y_mid - 8 * α₁) / ρ₁)) := by ring
          rw [this, hs1_sq, one_mul, mul_div_cancel₀ _ hρ1.ne']; ring
        have h2 : 8 * α₂ + (if sgn₂ then -ρ₂ else ρ₂) * v2 = y_mid := by
          have : (if sgn₂ then -ρ₂ else ρ₂) = s2 * ρ₂ := by dsimp only [s2]; cases sgn₂ <;> simp
          rw [this]; dsimp only [v2]
          have : s2 * ρ₂ * (s2 * ((y_mid - 8 * α₂) / ρ₂)) = (s2 * s2) * (ρ₂ * ((y_mid - 8 * α₂) / ρ₂)) := by ring
          rw [this, hs2_sq, one_mul, mul_div_cancel₀ _ hρ2.ne']; ring
        exact h1.trans h2.symm
  have hPt_eq : (S1.t t₁.1).torusMap t₁.2.1 (torusBasisAMap p₁) =
      (S1.t t₂.1).torusMap t₂.2.1 (torusBasisAMap p₂) := by
    rw [hEq1, hEq2, ((Qv.capSmooth _ _).swarmParSubCap _ _ _ _).disc.agrees_boundary p₁,
      ((Qv.capSmooth _ _).swarmParSubCap _ _ _ _).disc.agrees_boundary p₂]
    change (preparedCapBoundary (Qv.Q.transverseSurface (S1.parTorusLabel t₁.1 t₁.2.1 t₁.2.2))
        (extra05_capAIdx Qv _)).map (swarmParAttachingCoord sgn₁ h8_1 hb₁.2.1 hb₁.2.2 p₁) =
      (preparedCapBoundary (Qv.Q.transverseSurface (S1.parTorusLabel t₂.1 t₂.2.1 t₂.2.2))
        (extra05_capAIdx Qv _)).map (swarmParAttachingCoord sgn₂ h8_2 hb₂.2.1 hb₂.2.2 p₂)
    rw [hcoord]
    have hmap_eq : ∀ {l₁ l₂ : Qv.Q.S.κ} (_ : l₁ = l₂) (q : attachingRegion),
        (preparedCapBoundary (Qv.Q.transverseSurface l₁) (extra05_capAIdx Qv l₁)).map q =
          (preparedCapBoundary (Qv.Q.transverseSurface l₂) (extra05_capAIdx Qv l₂)).map q := by
      rintro l₁ _ rfl q; rfl
    exact hmap_eq hl _
  have hdisj : Disjoint ((S1.t t₁.1).torusMap t₁.2.1 '' modelPuncturedTorus4D)
      ((S1.t t₂.1).torusMap t₂.2.1 '' modelPuncturedTorus4D) := by
    by_cases hk : t₁.1 = t₂.1
    · rcases t₁ with ⟨k₁, ⟨j₁, hj₁⟩⟩; rcases t₂ with ⟨k₂, ⟨j₂, hj₂⟩⟩
      dsimp only at hk; subst hk
      have hjne : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
      exact (S1.t k₁).htor_pw hjne
    · refine (S1.stage1_pw hk).mono ?_ ?_
      · change _ ⊆ (S1.T t₁.1).stage.toThickened.thickening
        rw [S1.stage1_thickening_eq t₁.1]
        exact (subset_iUnion (fun j => (S1.t t₁.1).torusMap j '' modelPuncturedTorus4D) t₁.2.1).trans subset_union_right
      · change _ ⊆ (S1.T t₂.1).stage.toThickened.thickening
        rw [S1.stage1_thickening_eq t₂.1]
        exact (subset_iUnion (fun j => (S1.t t₂.1).torusMap j '' modelPuncturedTorus4D) t₂.2.1).trans subset_union_right
  exact Set.disjoint_left.mp hdisj
    ⟨torusBasisAMap p₁, s2bCollarOutPt_mem_model false p₁, rfl⟩
    ⟨torusBasisAMap p₂, s2bCollarOutPt_mem_model false p₂, hPt_eq.symm⟩

/-- Simultaneous parallel offset & outer-collar clearance choice for `M_A1` and `M_B1`.
Keeps `o_A l > 0` (`< α_min l`) and `o_B l < 0` (`-o_B l < α_min l`) so `M_B1`'s C-detour stays
strictly in `w₁ < 0` (avoiding `w₁ = 0` = `v0ModelOuterSlab`) while transferring pairings at
`extra05_r1CapRadius η_fill`. -/
structure Extra05EParOffsetChoice
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (η_pair : ControlRadius) where
  o_A : Qv.Q.S.κ → ℝ
  o_B : Qv.Q.S.κ → ℝ
  hoA_pos : ∀ l, 0 < o_A l
  hoA_le : ∀ l, o_A l ≤ min (1 / 64) (outCaps.toF3S2.deltaInjA l / 8)
  hoB_neg : ∀ l, o_B l < 0
  hoB_ge : ∀ l, -(1 / 64 : ℝ) ≤ o_B l
  hoA_lt_α : ∀ t : SwarmV5.SwarmStage1ParPunctureIdx S1,
    o_A (S1.parTorusLabel t.1 t.2.1 t.2.2) < S1.parTorusAlpha t.1 t.2.1 t.2.2
  hoB_lt_α : ∀ t : SwarmV5.SwarmStage1ParPunctureIdx S1,
    -o_B (S1.parTorusLabel t.1 t.2.1 t.2.2) < S1.parTorusAlpha t.1 t.2.1 t.2.2
  hTransferA : ∀ (l k : Qv.Q.S.κ) (sgn : Bool) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
    let ho : |o_A l| ≤ 1 / 2 := by rw [abs_of_pos (hoA_pos l)]; linarith [(hoA_le l).trans (min_le_left _ _)]
    let DA := (sep.M_A1 l).swarmParSubCap sgn ho hρ0 hρ
    (∀ u v : ClosedD2, DA.disc.core u = (sep.M_B1 k).disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2) ∧
    (∀ u v : ClosedD2, DA.disc.core u = (sep.M_B1 k).disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D DA.disc) (discCoreMap4D (sep.M_B1 k).disc) u.1 v.1) ∧
    Nonempty (SwarmV5.SwarmFilledPairing r η_pair (v0Stage4Obs Qv) DA.disc.core (sep.M_B1 k).disc.core
      {p : ClosedD2 × ClosedD2 | DA.disc.core p.1 = (sep.M_B1 k).disc.core p.2}
      (fun p => manifoldTransverseSign4D P.orient (discCoreMap4D DA.disc) (discCoreMap4D (sep.M_B1 k).disc)
        p.1.1 p.2.1))
  hTransferB : ∀ (l k : Qv.Q.S.κ) (sgn : Bool) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
    let ho : |o_B l| ≤ 1 / 2 := by rw [abs_of_neg (hoB_neg l)]; linarith [hoB_ge l]
    let DB := (sep.M_B1 l).swarmParSubCap sgn ho hρ0 hρ
    (∀ u v : ClosedD2, DB.disc.core u = (sep.M_B1 k).disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2) ∧
    (∀ u v : ClosedD2, DB.disc.core u = (sep.M_B1 k).disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D DB.disc) (discCoreMap4D (sep.M_B1 k).disc) u.1 v.1) ∧
    Nonempty (SwarmV5.SwarmFilledPairing r η_pair (v0Stage4Obs Qv) DB.disc.core (sep.M_B1 k).disc.core
      {p : ClosedD2 × ClosedD2 | DB.disc.core p.1 = (sep.M_B1 k).disc.core p.2}
      (fun p => manifoldTransverseSign4D P.orient (discCoreMap4D DB.disc) (discCoreMap4D (sep.M_B1 k).disc)
        p.1.1 p.2.1))
  hInnerA_clear_neckSlab : ∀ l m (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 →
    (sep.M_A1 l).disc.extMap (euc2ProdToEuc4 (u.1, SwarmV5.swarmCapOffset (o_A l))) ∉
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m
  hInnerB_clear_neckSlab : ∀ l m (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 →
    (sep.M_B1 l).disc.extMap (euc2ProdToEuc4 (u.1, SwarmV5.swarmCapOffset (o_B l))) ∉
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m
  hInnerA_clear_capBdy : ∀ l m (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 →
    (sep.M_A1 l).disc.extMap (euc2ProdToEuc4 (u.1, SwarmV5.swarmCapOffset (o_A l))) ∉
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)
  hInnerB_clear_capBdy : ∀ l m (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 →
    (sep.M_B1 l).disc.extMap (euc2ProdToEuc4 (u.1, SwarmV5.swarmCapOffset (o_B l))) ∉
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)
  r_bdy_clear : Qv.Q.S.κ → ℝ
  hr_bdy_ge : ∀ l, 3 / 4 ≤ r_bdy_clear l
  hr_bdy_lt1 : ∀ l, r_bdy_clear l < 1
  hr_bdy_gt_rcol : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
    let t := s2bParBranchTorusIdx x
    G.r_col x < r_bdy_clear (S1.parTorusLabel t.1 t.2.1 t.2.2)
  hColA_clear_forG : ∀ (l : Qv.Q.S.κ) (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq),
    (S1.parTorusLabel (s2bParBranchTorusIdx x).1 (s2bParBranchTorusIdx x).2.1 (s2bParBranchTorusIdx x).2.2 ≠ l ∨
      x.2.1.isRight = true) →
    Disjoint ((sep.M_A1 l).disc.framing '' {p : StandardHandle | r_bdy_clear l ≤ ‖(p.1 : Euc 2)‖})
      (Set.range (G.C x).disc.core)
  hColB_clear_forG : ∀ (l : Qv.Q.S.κ) (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq),
    (S1.parTorusLabel (s2bParBranchTorusIdx x).1 (s2bParBranchTorusIdx x).2.1 (s2bParBranchTorusIdx x).2.2 ≠ l ∨
      x.2.1.isRight = false) →
    Disjoint ((sep.M_B1 l).disc.framing '' {p : StandardHandle | r_bdy_clear l ≤ ‖(p.1 : Euc 2)‖})
      (Set.range (G.C x).disc.core)
  hColA_clear_sameInG : ∀ (l : Qv.Q.S.κ) (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq),
    S1.parTorusLabel (s2bParBranchTorusIdx x).1 (s2bParBranchTorusIdx x).2.1 (s2bParBranchTorusIdx x).2.2 = l →
    x.2.1.isRight = false →
    Disjoint ((sep.M_A1 l).disc.framing '' {p : StandardHandle | r_bdy_clear l ≤ ‖(p.1 : Euc 2)‖})
      ((G.C x).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ G.r_col x})
  hColB_clear_sameInG : ∀ (l : Qv.Q.S.κ) (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq),
    S1.parTorusLabel (s2bParBranchTorusIdx x).1 (s2bParBranchTorusIdx x).2.1 (s2bParBranchTorusIdx x).2.2 = l →
    x.2.1.isRight = true →
    Disjoint ((sep.M_B1 l).disc.framing '' {p : StandardHandle | r_bdy_clear l ≤ ‖(p.1 : Euc 2)‖})
      ((G.C x).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ G.r_col x})
  hColA_clear_MB : ∀ (l m : Qv.Q.S.κ),
    Disjoint ((sep.M_A1 l).disc.framing '' {p : StandardHandle | r_bdy_clear l ≤ ‖(p.1 : Euc 2)‖})
      (Set.range (sep.M_B1 m).disc.core)
  hColB_clear_forMB : ∀ (l m : Qv.Q.S.κ), l ≠ m →
    Disjoint ((sep.M_B1 l).disc.framing '' {p : StandardHandle | r_bdy_clear l ≤ ‖(p.1 : Euc 2)‖})
      (Set.range (sep.M_B1 m).disc.core)
  hColA_clear_neckSlab : ∀ (l m : Qv.Q.S.κ),
    Disjoint ((sep.M_A1 l).disc.framing '' {p : StandardHandle | r_bdy_clear l ≤ ‖(p.1 : Euc 2)‖})
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)
  hColB_clear_forNeckSlab : ∀ (l m : Qv.Q.S.κ), l ≠ m →
    Disjoint ((sep.M_B1 l).disc.framing '' {p : StandardHandle | r_bdy_clear l ≤ ‖(p.1 : Euc 2)‖})
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)

lemma extra05E_04C2A_allCapBdy_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) :
    IsClosed (⋃ m : Qv.Q.S.κ,
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp
      (isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  have hLF : LocallyFinite (fun m : Qv.Q.S.κ =>
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map) := by
    refine Qv.Q.transverse_lf.subset fun m => union_subset ?_ ?_
    · exact ((Qv.Q.transverseSurface m).body.basisA_subset _).trans (subset_union_left.trans subset_union_left)
    · exact ((Qv.Q.transverseSurface m).body.basisB_subset _).trans (subset_union_left.trans subset_union_left)
  exact hLF.isClosed_iUnion fun m =>
    (isCompact_range (preparedCapBoundary _ _).isEmbedding.continuous).isClosed.union
      (isCompact_range (preparedCapBoundary _ _).isEmbedding.continuous).isClosed

omit [SecondCountableTopology M] in
/-- Auxiliary collar-radius threshold: if a closed set `Z_cl` avoids `Set.range b.map` (`‖u‖ = 1`),
there exists `r_c ∈ [3/4, 1)` such that `C.disc.framing '' {r_c ≤ ‖p.1‖}` avoids `Z_cl`. -/
lemma extra05E_04C2A_exists_collar_clear_closed
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) {Z_cl : Set M} (hZ_cl : IsClosed Z_cl)
    (hb_disj : Disjoint (Set.range b.map) Z_cl) :
    ∃ r_c : ℝ, 3 / 4 ≤ r_c ∧ r_c < 1 ∧
      Disjoint (C.disc.framing '' {p : StandardHandle | r_c ≤ ‖(p.1 : Euc 2)‖}) Z_cl := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  let U_c : Set Euc4 := C.disc.extMap ⁻¹' Z_clᶜ
  have hUc_open : IsOpen U_c := hZ_cl.isOpen_compl.preimage C.disc.contMDiff_extMap.continuous
  have hAtt_sub : s2bAttachingCompact ⊆ U_c := by
    intro z hz
    let p_att : attachingRegion :=
      ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.1.le⟩,
        ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2⟩),
       mem_sphere_zero_iff_norm.mpr hz.1⟩
    have hzp : handleToEuc4 p_att.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    change C.disc.extMap z ∉ Z_cl
    rw [← hzp, C.disc.extMap_eq p_att.1, C.disc.agrees_boundary p_att]
    exact Set.disjoint_left.mp hb_disj ⟨p_att, rfl⟩
  obtain ⟨δ, hδ0, hδ⟩ := s2bAttachingCompact_isCompact.exists_thickening_subset_open hUc_open hAtt_sub
  let r_c : ℝ := max (3 / 4) (1 - δ / 2)
  refine ⟨r_c, le_max_left _ _, max_lt (by norm_num) (by linarith), ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩
  rw [← C.disc.extMap_eq p]
  have hp_pos : 0 < ‖(p.1 : Euc 2)‖ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hp)
  have hp_le1 : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
  let θ : Euc 2 := ‖(p.1 : Euc 2)‖⁻¹ • p.1.1
  have hθ_n : ‖θ‖ = 1 := by
    dsimp only [θ]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le), inv_mul_cancel₀ hp_pos.ne']
  refine hδ (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (θ, p.2.1),
    ⟨by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hθ_n],
     by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2⟩, ?_⟩)
  rw [dist_eq_norm]
  have hsub : handleToEuc4 p - euc2ProdToEuc4 (θ, p.2.1) = euc2ProdToEuc4 ((‖(p.1 : Euc 2)‖ - 1) • θ, 0) := by
    have hu : p.1.1 - θ = (‖(p.1 : Euc 2)‖ - 1) • θ := by
      dsimp only [θ]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hp_pos.ne', one_smul]
    change euc2ProdToEuc4 (p.1.1, p.2.1) - euc2ProdToEuc4 (θ, p.2.1) = _
    rw [← hu]; ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4]
  rw [hsub]
  have hsq : ‖euc2ProdToEuc4 ((‖(p.1 : Euc 2)‖ - 1) • θ, (0 : Euc 2))‖ ^ 2 = (1 - ‖(p.1 : Euc 2)‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [euc2ProdToEuc4, mkEuc4, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    have h1 : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq θ; rw [Fin.sum_univ_two, hθ_n] at this
      simpa [Real.norm_eq_abs] using this.symm
    nlinarith only [h1]
  have hnm : ‖euc2ProdToEuc4 ((‖(p.1 : Euc 2)‖ - 1) • θ, (0 : Euc 2))‖ = 1 - ‖(p.1 : Euc 2)‖ := by
    nlinarith only [hsq, hp_le1, norm_nonneg (euc2ProdToEuc4 ((‖(p.1 : Euc 2)‖ - 1) • θ, (0 : Euc 2)))]
  rw [hnm]
  have h2 : 1 - δ / 2 ≤ ‖(p.1 : Euc 2)‖ := (le_max_right _ _).trans hp
  linarith

set_option maxHeartbeats 1600000 in
/-- **Unconditional Existence of `Extra05EParOffsetChoice` (`extra05E_04C2A_exists_parOffsetChoice`)**. -/
theorem extra05E_04C2A_exists_parOffsetChoice
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise (Disjoint on fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall))
    (outCaps : Sub24OutwardCaps Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)) :
    Nonempty (Extra05EParOffsetChoice Qv hLift S1 sep G (extra05_r1CapRadius η_fill)) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp
      (isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  -- Step 1: Simultaneous parallel subcap transfer thresholds `ε_tr l` via `05E_02`.
  have hZobs_cl : IsClosed (v0Stage4Obs Qv) := v0Stage4Obs_isClosed Qv hLift
  obtain ⟨ε_tr, hεtr, hTransfer⟩ :=
    extra05E_parSubCap_simultaneous_transfer sep.M_A1 sep.M_B1 P.orient P.continuous_r P.proper_r
      hZobs_cl (extra05_r1CapRadius η_fill) (s2b_sep_MA1_lf sep) (s2b_sep_MB1_lf sep)
      sep.hM1_hit_inner sep.hM1_hit_transv (fun l k isB => ⟨(sep.hM1_pair l k isB).choose⟩)
  -- Step 2: Per-label minimum `α_min l > 0` across all `.parallelTorus` punctures targeting `l`.
  let targFin (l : Qv.Q.S.κ) : Finset (SwarmV5.SwarmStage1ParPunctureIdx S1) :=
    (extra05E_04C2A_parTorus_target_finite Qv hLift S1 l).toFinset
  let α_min (l : Qv.Q.S.κ) : ℝ :=
    if hne : (targFin l).Nonempty then
      (targFin l).inf' hne (fun t => S1.parTorusAlpha t.1 t.2.1 t.2.2)
    else 1 / 64
  have hαmin_pos (l : Qv.Q.S.κ) : 0 < α_min l := by
    dsimp only [α_min]; split_ifs with hne
    · rw [Finset.lt_inf'_iff hne]; intro t _; exact (hClear.1 t).1
    · norm_num
  have hαmin_le (t : SwarmV5.SwarmStage1ParPunctureIdx S1) :
      α_min (S1.parTorusLabel t.1 t.2.1 t.2.2) ≤ S1.parTorusAlpha t.1 t.2.1 t.2.2 := by
    set l := S1.parTorusLabel t.1 t.2.1 t.2.2
    have ht : t ∈ targFin l := (extra05E_04C2A_parTorus_target_finite Qv hLift S1 l).mem_toFinset.mpr rfl
    dsimp only [α_min]; rw [dite_eq_left ⟨t, ht⟩]
    exact Finset.inf'_le (fun q : SwarmV5.SwarmStage1ParPunctureIdx S1 => S1.parTorusAlpha q.1 q.2.1 q.2.2) ht
  -- Step 3: Per-label inner-disk `{‖u‖ ≤ 1/2}` offset clearance from `Z_ns` and `Z_bdy`.
  let Z_ns : Set M := ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m
  have hZns_cl : IsClosed Z_ns := (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1
  let Z_bdy : Set M := ⋃ m : Qv.Q.S.κ,
    Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
    Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map
  have hZbdy_cl : IsClosed Z_bdy := extra05E_04C2A_allCapBdy_isClosed Qv
  have hMA_half_disj (l : Qv.Q.S.κ) :
      Disjoint ((sep.M_A1 l).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 1 / 2}) (Z_ns ∪ Z_bdy) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ (hns | hbdy)
    · rcases mem_iUnion.mp hns with ⟨m, hm⟩
      by_cases hlt : ‖(u : Euc 2)‖ < 1 / 2
      · exact Set.disjoint_left.mp (sep.hMA1_inner_clear_neckSlab l m) ⟨u, hlt, rfl⟩ hm
      · have hge : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖ := not_lt.mp hlt
        have hEq : (sep.M_A1 l).disc.core u = (outCaps.toF3S2.clean.capA l).disc.core u :=
          sep.hMA1_collar l (u, ⟨0, mem_closedBall_self zero_le_one⟩) hge
        rw [hEq] at hm
        by_cases hlm : l = m
        · subst hlm
          rcases hm with ⟨z, hz, hzEq⟩ | ⟨_, ⟨p, hp, rfl⟩, hpEq⟩
          · have hmemA : (outCaps.toF3S2.clean.capA l).disc.core u ∈
                (outCaps.toF3S2.clean.capA l).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} :=
              ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr (hu.trans_lt (by norm_num)), rfl⟩
            have hBP : (Qv.Q.cornerChart l).chart.scaledEmbed (swarmBlendNeckShifted (1 / 16) (z.1, 0)) ∈
                (Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing := by
              have h1 := v0ModelExactNeck_fst_snd hz
              have hrho : SwarmV5Geom.cliffRhoSq (swarmBlendNeckShifted (1 / 16) (z.1, 0)) ≤ SwarmV5Geom.cliffR0 ^ 2 := by
                have hr1b := swarmR1_bounds (z.1 2)
                unfold SwarmV5Geom.cliffRhoSq SwarmV5Geom.cliffR0
                rw [h1.2.1, h1.2.2.1]
                have hA : (1 - swarmR1 (z.1 2)) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by nlinarith [hr1b.1, hr1b.2]
                have hB : (1 - (1 - swarmBeta (z.1 2) * (1 - swarmG (z.1 2)))) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by
                  nlinarith [h1.2.2.2.1, h1.2.2.2.2.1]
                have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
                nlinarith
              rw [hLift.body_thickening_eq l]
              rcases SwarmV5Geom.cliffRhoSq_le_mem_stage_union_puncture hrho with hB | ⟨q, hq⟩
              · exact Or.inl ⟨_, hB, rfl⟩
              · exact Or.inr ⟨q, by rw [hLift.puncture_framing_eq l q, hq]⟩
            rcases hBP with hB | hP
            · exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capA_open_disj_own_body l) hmemA (hzEq ▸ hB)
            · exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capA_disj_punc l l)
                ((outCaps.toF3S2.clean.capA l).disc.range_core_subset ⟨u, rfl⟩) (hzEq ▸ hP)
          · have hmemB : (outCaps.toF3S2.clean.capB l).disc.framing p =
                (Qv.Q.cornerChart l).chart.scaledEmbed (swarmModelMeridianB.framing p) :=
              outCaps.toF3S2.clean.capB_outer_eq l p hp.1
            exact Set.disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_ownCapB l)
              ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hge, rfl⟩ ⟨p, hmemB.trans hpEq⟩
        · exact Set.disjoint_left.mp (hCorner_pw hlm)
            (outCaps.toF3S2.capA_outer_mem_imgBall l (u, ⟨0, mem_closedBall_self zero_le_one⟩) hge)
            (extra05E_04C2A_neckSlab_sub_imgBall Qv m hm)
    · rcases mem_iUnion.mp hbdy with ⟨m, hm⟩
      by_cases hlt : ‖(u : Euc 2)‖ < 1 / 2
      · exact Set.disjoint_left.mp (sep.hMA1_inner_clear_capBdy l m) ⟨u, hlt, rfl⟩ hm
      · have hge : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖ := not_lt.mp hlt
        have hEq : (sep.M_A1 l).disc.core u = (outCaps.toF3S2.clean.capA l).disc.core u :=
          sep.hMA1_collar l (u, ⟨0, mem_closedBall_self zero_le_one⟩) hge
        rw [hEq] at hm
        by_cases hlm : l = m
        · subst hlm
          rcases hm with ⟨p, hp⟩ | ⟨p, hp⟩
          · have hmemA : (outCaps.toF3S2.clean.capA l).disc.core u ∈
                (outCaps.toF3S2.clean.capA l).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} :=
              ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr (hu.trans_lt (by norm_num)), rfl⟩
            exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capA_open_disj_own_body l) hmemA
              (hp ▸ (Qv.Q.transverseSurface l).body.basisA_subset _ ⟨p, rfl⟩)
          · exact Set.disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_ownCapB l)
              ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hge, rfl⟩
              ⟨p.1, ((outCaps.toF3S2.clean.capB l).disc.agrees_boundary p).trans hp⟩
        · refine Set.disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_foreignCaps l m hlm)
            ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hge, rfl⟩ ?_
          rcases hm with ⟨p, hp⟩ | ⟨p, hp⟩
          · exact Or.inl ⟨p.1, ((Qv.capSmooth m (extra05_capAIdx Qv m)).disc.agrees_boundary p).trans hp⟩
          · exact Or.inr ⟨p.1, ((Qv.capSmooth m (extra05_capBIdx Qv m)).disc.agrees_boundary p).trans hp⟩
  have hMB_half_disj_bdy (l : Qv.Q.S.κ) :
      Disjoint ((sep.M_B1 l).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 1 / 2}) Z_bdy := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ hbdy
    rcases mem_iUnion.mp hbdy with ⟨m, hm⟩
    by_cases hlt : ‖(u : Euc 2)‖ < 1 / 2
    · exact Set.disjoint_left.mp (sep.hMB1_inner_clear_capBdy l m) ⟨u, hlt, rfl⟩ hm
    · have hge : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖ := not_lt.mp hlt
      have hEq : (sep.M_B1 l).disc.core u = (Qv.Q.cornerChart l).chart.scaledEmbed
          (swarmModelMeridianB.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩)) :=
        sep.validMB1.hCollar l (u, ⟨0, mem_closedBall_self zero_le_one⟩) hge
      by_cases hlm : l = m
      · subst hlm
        have hEq_clean : (sep.M_B1 l).disc.core u =
            (outCaps.toF3S2.clean.capB l).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) :=
          hEq.trans (outCaps.toF3S2.clean.capB_outer_eq l (u, ⟨0, mem_closedBall_self zero_le_one⟩) hge).symm
        have hmemB : (sep.M_B1 l).disc.core u ∈
            (outCaps.toF3S2.clean.capB l).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} :=
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr (hu.trans_lt (by norm_num)), hEq_clean.symm⟩
        rcases hm with ⟨p, hp⟩ | ⟨p, hp⟩
        · exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capB_open_disj_own_body l) hmemB
            (hp ▸ (Qv.Q.transverseSurface l).body.basisA_subset _ ⟨p, rfl⟩)
        · exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capB_open_disj_own_body l) hmemB
            (hp ▸ (Qv.Q.transverseSurface l).body.basisB_subset _ ⟨p, rfl⟩)
      · have h1 : (sep.M_B1 l).disc.core u ∈ (Qv.Q.cornerChart l).chart.imgBall := by
          rw [hEq]
          exact (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
            ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (swarmModelMeridianB_framing_subset_ball2 ⟨_, rfl⟩)), rfl⟩
        have h2 : (sep.M_B1 l).disc.core u ∈ (Qv.Q.cornerChart m).chart.imgBall := by
          rcases hm with ⟨p, hp⟩ | ⟨p, hp⟩
          · rw [← hp, hLift.basisA_map_eq m p]
            exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
              ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (by rw [← swarmModelMeridianA.agrees_boundary p]; exact swarmModelMeridianA_framing_subset_ball2 ⟨p.1, rfl⟩)), rfl⟩
          · rw [← hp, hLift.basisB_map_eq m p]
            exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
              ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (by rw [← swarmModelMeridianB.agrees_boundary p]; exact swarmModelMeridianB_framing_subset_ball2 ⟨p.1, rfl⟩)), rfl⟩
        exact Set.disjoint_left.mp (hCorner_pw hlm) h1 h2
  have hOffA_ex (l : Qv.Q.S.κ) : ∃ δ : ℝ, 0 < δ ∧
      ∀ (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 → ∀ (w : Euc 2), ‖w‖ < δ →
        (sep.M_A1 l).disc.extMap (euc2ProdToEuc4 (u.1, w)) ∉ Z_ns ∪ Z_bdy := by
    let K_u : Set Euc4 := (fun u : ClosedD2 => euc2ProdToEuc4 (u.1, 0)) '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 1 / 2}
    have hKu_cpt : IsCompact K_u :=
      (isClosed_le continuous_subtype_val.norm continuous_const).isCompact.image
        (euc2ProdToEuc4CLM.continuous.comp (continuous_subtype_val.prodMk continuous_const))
    have hKu_sub : K_u ⊆ (sep.M_A1 l).disc.extMap ⁻¹' (Z_ns ∪ Z_bdy)ᶜ := by
      rintro _ ⟨u, hu, rfl⟩
      change (sep.M_A1 l).disc.extMap (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) ∉ Z_ns ∪ Z_bdy
      rw [(sep.M_A1 l).disc.extMap_eq]
      exact Set.disjoint_left.mp (hMA_half_disj l) ⟨u, hu, rfl⟩
    obtain ⟨δ, hδ0, hδ⟩ := hKu_cpt.exists_thickening_subset_open
      ((hZns_cl.union hZbdy_cl).isOpen_compl.preimage (sep.M_A1 l).disc.contMDiff_extMap.continuous) hKu_sub
    refine ⟨δ, hδ0, fun u hu w hw => hδ (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u.1, 0), ⟨u, hu, rfl⟩, ?_⟩)⟩
    rw [dist_eq_norm]
    have hsub : euc2ProdToEuc4 (u.1, w) - euc2ProdToEuc4 (u.1, 0) = euc2ProdToEuc4 (0, w) := by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    rw [hsub]
    have hsq : ‖euc2ProdToEuc4 ((0 : Euc 2), w)‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, Real.norm_eq_abs]
    have hnm : ‖euc2ProdToEuc4 ((0 : Euc 2), w)‖ = ‖w‖ := by
      nlinarith [norm_nonneg (euc2ProdToEuc4 ((0 : Euc 2), w)), norm_nonneg w]
    rwa [hnm]
  choose δ_A hδA0 hδA_spec using hOffA_ex
  -- For `M_B1 l`: clean `r2b_injOn_open_nhds_of_compact` around compact `K_slab`!
  have hOffB_ex (l : Qv.Q.S.κ) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 64 ∧
      (∀ (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 → ∀ (w : Euc 2), ‖w‖ < δ →
        (sep.M_B1 l).disc.extMap (euc2ProdToEuc4 (u.1, w)) ∉ Z_bdy) ∧
      (∀ (o : ℝ), -δ < o → o < 0 → ∀ (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 →
        (sep.M_B1 l).disc.extMap (euc2ProdToEuc4 (u.1, SwarmV5.swarmCapOffset o)) ∉ Z_ns) := by
    let K_u : Set Euc4 := (fun u : ClosedD2 => euc2ProdToEuc4 (u.1, 0)) '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 1 / 2}
    have hKu_cpt : IsCompact K_u :=
      (isClosed_le continuous_subtype_val.norm continuous_const).isCompact.image
        (euc2ProdToEuc4CLM.continuous.comp (continuous_subtype_val.prodMk continuous_const))
    have hKu_sub : K_u ⊆ (sep.M_B1 l).disc.extMap ⁻¹' Z_bdyᶜ := by
      rintro _ ⟨u, hu, rfl⟩
      change (sep.M_B1 l).disc.extMap (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) ∉ Z_bdy
      rw [(sep.M_B1 l).disc.extMap_eq]
      exact Set.disjoint_left.mp (hMB_half_disj_bdy l) ⟨u, hu, rfl⟩
    obtain ⟨δ₁, hδ10, hδ1⟩ := hKu_cpt.exists_thickening_subset_open
      (hZbdy_cl.isOpen_compl.preimage (sep.M_B1 l).disc.contMDiff_extMap.continuous) hKu_sub
    -- Compact slab preimage `K_slab := handleToEuc4 '' {1/2 ≤ ‖p.1‖ ∧ p.2 1 = 0}` where `M_B1 l` is injective!
    let K_slab : Set Euc4 :=
      handleToEuc4 '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}
    have hKslab_cpt : IsCompact K_slab :=
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
        (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)) continuous_const)).isCompact.image
        isEmbedding_handleToEuc4.continuous
    have hKslab_inj : Set.InjOn (sep.M_B1 l).disc.extMap K_slab := by
      rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
      rw [(sep.M_B1 l).disc.extMap_eq p₁, (sep.M_B1 l).disc.extMap_eq p₂,
        sep.validMB1.hCollar l p₁ hp₁.1, sep.validMB1.hCollar l p₂ hp₂.1] at hEq
      have hInj4 := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
      have h1 := hInj4
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨p₁, rfl⟩)))
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨p₂, rfl⟩))) hEq
      exact congrArg handleToEuc4 (swarmMeridianB_handle_injective h1)
    obtain ⟨U_reg, hUreg_open, hKslab_Ureg, hUreg_bij⟩ :=
      extra05E_04C2A_open_bij_nhds (sep.M_B1 l) (K_c := K_slab) (by rintro _ ⟨p, _, rfl⟩; exact ⟨p, rfl⟩)
    obtain ⟨δ_s, hδs0, hδs_sub_U, hWslab_inj⟩ :=
      r2b_injOn_open_nhds_of_compact hUreg_open hKslab_cpt hKslab_Ureg
        (sep.M_B1 l).disc.contMDiff_extMap.contMDiffOn hUreg_bij hKslab_inj
    let W_slab : Set Euc4 := Metric.thickening δ_s K_slab
    have hKslab_W : K_slab ⊆ W_slab := Metric.self_subset_thickening hδs0 K_slab
    have hδs_sub : Metric.thickening δ_s K_slab ⊆ W_slab := Subset.rfl
    -- Compact circle `K_half = {‖u‖ = 1/2, w = 0}` avoids closed `Z_neck_and_for := exactNeck l ∪ ⋃ m ≠ l, exactNeckAndSlab m`!
    let Z_nf : Set M :=
      ((Qv.Q.cornerChart l).chart.scaledEmbed '' v0ModelExactNeck) ∪
      ⋃ m : {m : Qv.Q.S.κ // m ≠ l}, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m.1
    have hZnf_cl : IsClosed Z_nf := by
      have hNeck_cpt : IsCompact ((Qv.Q.cornerChart l).chart.scaledEmbed '' v0ModelExactNeck) := by
        have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
        have hne_cl : IsClosed (swarmContractionNeck : Set SphereS2) :=
          isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs continuous_const
        have h1 : IsCompact v0ModelExactNeck :=
          hne_cl.isCompact.image ((contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp
            (continuous_subtype_val.prodMk continuous_const))
        exact h1.image_of_continuousOn
          (((Qv.Q.cornerChart l).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart l).scale_four.le).mono
            fun z hz => Metric.ball_subset_closedBall
              (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (v0ModelNeckAndSlab_subset_ball2 (Or.inl hz))))
      have hFor_cl : IsClosed (⋃ m : {m : Qv.Q.S.κ // m ≠ l}, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m.1) := by
        have hLF : LocallyFinite (fun m : {m : Qv.Q.S.κ // m ≠ l} => SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m.1) :=
          (Qv.swarm_corner_balls_lf.comp_injective Subtype.val_injective).subset fun m => extra05E_04C2A_neckSlab_sub_imgBall Qv m.1
        exact hLF.isClosed_iUnion fun m => (extra05E_04C2A_neckSlab_isCompact Qv m.1).isClosed
      exact hNeck_cpt.isClosed.union hFor_cl
    let K_half : Set Euc4 := (fun u : ClosedD2 => euc2ProdToEuc4 (u.1, 0)) '' {u : ClosedD2 | ‖(u : Euc 2)‖ = 1 / 2}
    have hKhalf_cpt : IsCompact K_half :=
      (isClosed_eq continuous_subtype_val.norm continuous_const).isCompact.image
        (euc2ProdToEuc4CLM.continuous.comp (continuous_subtype_val.prodMk continuous_const))
    have hKhalf_sub : K_half ⊆ (sep.M_B1 l).disc.extMap ⁻¹' Z_nfᶜ := by
      rintro _ ⟨u, hu, rfl⟩ hmem
      let p0 : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hEq : (sep.M_B1 l).disc.extMap (euc2ProdToEuc4 (u.1, 0)) =
          (Qv.Q.cornerChart l).chart.scaledEmbed (swarmModelMeridianB.framing p0) := by
        change (sep.M_B1 l).disc.extMap (handleToEuc4 p0) = _
        rw [(sep.M_B1 l).disc.extMap_eq p0, sep.validMB1.hCollar l p0 hu.ge]
      rw [hEq] at hmem
      rcases hmem with ⟨_, ⟨z, hz, rfl⟩, hzEq⟩ | hfor
      · have hInj4 := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
        have hmod := hInj4
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (v0ModelExactNeck_fst_snd hz).2.2.2.2.2))
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (swarmModelMeridianB_framing_subset_ball2 ⟨p0, rfl⟩))) hzEq
        have h1 : 63 / 64 ≤ ‖euc4SndCLM (swarmBlendNeckShifted (1 / 16) (z.1, 0))‖ := by
          rw [(v0ModelExactNeck_fst_snd hz).2.2.1]; exact (v0ModelExactNeck_fst_snd hz).2.2.2.1
        have h2 : ‖euc4SndCLM (swarmModelMeridianB.framing p0)‖ = 63 / 128 := by
          change ‖euc4SndCLM (swarmMeridianBExt (handleToEuc4 p0))‖ = _
          unfold swarmMeridianBExt
          simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
            euc4ToEuc2Prod_euc2ProdToEuc4, handleToEuc4, p0, PiLp.zero_apply, zero_div,
            Real.cos_zero, Real.sin_zero, sub_zero]
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_swarmDiskShift2D, norm_neg, hu]; norm_num
        rw [hmod, h2] at h1; norm_num at h1
      · rcases mem_iUnion.mp hfor with ⟨⟨m, hml⟩, hm⟩
        have h1 : (Qv.Q.cornerChart l).chart.scaledEmbed (swarmModelMeridianB.framing p0) ∈
            (Qv.Q.cornerChart l).chart.imgBall :=
          (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
            ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (swarmModelMeridianB_framing_subset_ball2 ⟨p0, rfl⟩)), rfl⟩
        exact Set.disjoint_left.mp (hCorner_pw hml.symm) h1 (extra05E_04C2A_neckSlab_sub_imgBall Qv m hm)
    obtain ⟨δ_nf, hδnf0, hδnf_sub⟩ := hKhalf_cpt.exists_thickening_subset_open
      (hZnf_cl.isOpen_compl.preimage (sep.M_B1 l).disc.contMDiff_extMap.continuous) hKhalf_sub
    -- Inner compact disk `{‖u‖ ≤ r_in}` (`r_in < 1/2`) avoids `Z_ns`!
    let δ_half : ℝ := min δ_s δ_nf
    have hδhalf0 : 0 < δ_half := lt_min hδs0 hδnf0
    let r_in : ℝ := max (1 / 4) (1 / 2 - δ_half / 2)
    have hrin_lt : r_in < 1 / 2 := max_lt (by norm_num) (by linarith)
    let K_in : Set Euc4 := (fun u : ClosedD2 => euc2ProdToEuc4 (u.1, 0)) '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ r_in}
    have hKin_cpt : IsCompact K_in :=
      (isClosed_le continuous_subtype_val.norm continuous_const).isCompact.image
        (euc2ProdToEuc4CLM.continuous.comp (continuous_subtype_val.prodMk continuous_const))
    have hKin_sub : K_in ⊆ (sep.M_B1 l).disc.extMap ⁻¹' Z_nsᶜ := by
      rintro _ ⟨u, hu, rfl⟩ hmem
      change (sep.M_B1 l).disc.extMap (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) ∈ Z_ns at hmem
      rw [(sep.M_B1 l).disc.extMap_eq] at hmem
      rcases mem_iUnion.mp hmem with ⟨m, hm⟩
      exact Set.disjoint_left.mp (sep.validMB1.hInner_clear_neckSlab l m) ⟨u, hu.trans_lt hrin_lt, rfl⟩ hm
    obtain ⟨δ_in, hδin0, hδin_sub⟩ := hKin_cpt.exists_thickening_subset_open
      (hZns_cl.isOpen_compl.preimage (sep.M_B1 l).disc.contMDiff_extMap.continuous) hKin_sub
    let δ : ℝ := min (min δ₁ (1 / 64)) (min (δ_half / 4) δ_in)
    have hδ0 : 0 < δ := lt_min (lt_min hδ10 (by norm_num)) (lt_min (by positivity) hδin0)
    refine ⟨δ, hδ0, (min_le_left _ _).trans (min_le_right _ _), fun u hu w hw => ?_, fun o ho_gt ho_neg u hu => ?_⟩
    · refine hδ1 (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u.1, 0), ⟨u, hu, rfl⟩, ?_⟩)
      rw [dist_eq_norm]
      have hsub : euc2ProdToEuc4 (u.1, w) - euc2ProdToEuc4 (u.1, 0) = euc2ProdToEuc4 (0, w) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rw [hsub]
      have hsq : ‖euc2ProdToEuc4 ((0 : Euc 2), w)‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, Real.norm_eq_abs]
      have hnm : ‖euc2ProdToEuc4 ((0 : Euc 2), w)‖ = ‖w‖ := by
        nlinarith [norm_nonneg (euc2ProdToEuc4 ((0 : Euc 2), w)), norm_nonneg w]
      rw [hnm]; exact hw.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    · by_cases hle : ‖(u : Euc 2)‖ ≤ r_in
      · refine hδin_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u.1, 0), ⟨u, hle, rfl⟩, ?_⟩)
        rw [dist_eq_norm]
        have hsub : euc2ProdToEuc4 (u.1, SwarmV5.swarmCapOffset o) - euc2ProdToEuc4 (u.1, 0) =
            euc2ProdToEuc4 (0, SwarmV5.swarmCapOffset o) := by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
        rw [hsub]
        have hsq : ‖euc2ProdToEuc4 ((0 : Euc 2), SwarmV5.swarmCapOffset o)‖ ^ 2 = ‖SwarmV5.swarmCapOffset o‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [euc2ProdToEuc4, Real.norm_eq_abs]
        have hnm : ‖euc2ProdToEuc4 ((0 : Euc 2), SwarmV5.swarmCapOffset o)‖ = |o| := by
          rw [← SwarmV5.swarmCapOffset_norm o]
          nlinarith [norm_nonneg (euc2ProdToEuc4 ((0 : Euc 2), SwarmV5.swarmCapOffset o)), norm_nonneg (SwarmV5.swarmCapOffset o)]
        rw [hnm, abs_of_neg ho_neg]
        exact (by linarith : -o < δ).trans_le ((min_le_right _ _).trans (min_le_right _ _))
      · push Not at hle
        have hu_pos : 0 < ‖(u : Euc 2)‖ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hle.le)
        let u_h : ClosedD2 := ⟨(1 / (2 * ‖(u : Euc 2)‖)) • u.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, mul_inv, inv_mul_cancel_right₀ hu_pos.ne']; norm_num)⟩
        have huh_n : ‖(u_h : Euc 2)‖ = 1 / 2 := by
          change ‖(1 / (2 * ‖(u : Euc 2)‖)) • u.1‖ = 1 / 2
          rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, mul_inv, inv_mul_cancel_right₀ hu_pos.ne']
          norm_num
        have hdist_u : ‖u.1 - u_h.1‖ < δ_half / 2 := by
          have hsub : u.1 - u_h.1 = (1 - 1 / (2 * ‖(u : Euc 2)‖)) • u.1 := by
            dsimp only [u_h]; rw [sub_smul, one_smul]
          rw [hsub, norm_smul, Real.norm_eq_abs]
          have hval : (1 - 1 / (2 * ‖(u : Euc 2)‖)) * ‖(u : Euc 2)‖ = ‖(u : Euc 2)‖ - 1 / 2 := by
            field_simp [hu_pos.ne']
          have hneg : 1 - 1 / (2 * ‖(u : Euc 2)‖) ≤ 0 := by
            rw [sub_nonpos, one_le_div (by positivity)]; linarith
          rw [abs_of_nonpos hneg]
          have : -(1 - 1 / (2 * ‖(u : Euc 2)‖)) * ‖(u : Euc 2)‖ = 1 / 2 - ‖(u : Euc 2)‖ := by linarith
          rw [this]
          have h1 : 1 / 2 - δ_half / 2 ≤ r_in := le_max_right _ _
          linarith
        have hdist_z : dist (euc2ProdToEuc4 (u.1, SwarmV5.swarmCapOffset o)) (euc2ProdToEuc4 (u_h.1, 0)) < δ_half := by
          rw [dist_eq_norm]
          have hsub : euc2ProdToEuc4 (u.1, SwarmV5.swarmCapOffset o) - euc2ProdToEuc4 (u_h.1, 0) =
              euc2ProdToEuc4 (u.1 - u_h.1, SwarmV5.swarmCapOffset o) := by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
          rw [hsub]
          have hsq : ‖euc2ProdToEuc4 (u.1 - u_h.1, SwarmV5.swarmCapOffset o)‖ ^ 2 =
              ‖u.1 - u_h.1‖ ^ 2 + o ^ 2 := by
            have := EuclideanSpace.norm_sq_eq (u.1 - u_h.1)
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; rw [Fin.sum_univ_two] at this
            simp only [euc2ProdToEuc4, mkEuc4, SwarmV5.swarmCapOffset, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs, WithLp.ofLp_toLp] at this ⊢
            linarith
          have ho_bd : -o < δ_half / 4 :=
            (by linarith : -o < δ).trans_le ((min_le_right _ _).trans (min_le_left _ _))
          have ho2 : o ^ 2 < (δ_half / 4) ^ 2 := by nlinarith
          nlinarith [norm_nonneg (euc2ProdToEuc4 (u.1 - u_h.1, SwarmV5.swarmCapOffset o)), norm_nonneg (u.1 - u_h.1)]
        intro hmem
        rcases mem_iUnion.mp hmem with ⟨m, hm⟩
        by_cases hml : m = l
        · subst hml
          rcases hm with ⟨z_n, hz_n, hz_eq⟩ | ⟨_, ⟨p, hp, rfl⟩, hpEq⟩
          · exact hδnf_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u_h.1, 0), ⟨u_h, huh_n, rfl⟩,
              hdist_z.trans_le (min_le_right _ _)⟩) (Or.inl ⟨_, ⟨z_n, hz_n, rfl⟩, hz_eq⟩)
          · have hz_W : euc2ProdToEuc4 (u.1, SwarmV5.swarmCapOffset o) ∈ W_slab :=
              hδs_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u_h.1, 0),
                ⟨(u_h, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨huh_n.ge, rfl⟩, rfl⟩,
                hdist_z.trans_le (min_le_left _ _)⟩)
            have hp_W : handleToEuc4 p ∈ W_slab := hKslab_W ⟨p, hp, rfl⟩
            have hEq_ext : (sep.M_B1 m).disc.extMap (euc2ProdToEuc4 (u.1, SwarmV5.swarmCapOffset o)) =
                (sep.M_B1 m).disc.extMap (handleToEuc4 p) := by
              rw [(sep.M_B1 m).disc.extMap_eq p, sep.validMB1.hCollar m p hp.1]; exact hpEq.symm
            have hEq_z := hWslab_inj hz_W hp_W hEq_ext
            have hw1 := congrArg (fun z : Euc4 => (euc4SndCLM z) 1) hEq_z
            simp only [euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
              euc4ToEuc2Prod_euc2ProdToEuc4, SwarmV5.swarmCapOffset, WithLp.ofLp_toLp,
              Matrix.cons_val_one, Matrix.cons_val_zero, handleToEuc4] at hw1
            rw [hp.2] at hw1; linarith
        · exact hδnf_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u_h.1, 0), ⟨u_h, huh_n, rfl⟩,
            hdist_z.trans_le (min_le_right _ _)⟩) (Or.inr (mem_iUnion.mpr ⟨⟨m, hml⟩, hm⟩))
  choose δ_B hδB0 hδB64 hδB_bdy hδB_ns using hOffB_ex
  let o_A (l : Qv.Q.S.κ) : ℝ :=
    min (min (ε_tr l / 2) (α_min l / 2)) (min (min (1 / 64) (outCaps.toF3S2.deltaInjA l / 8)) (δ_A l / 2))
  let o_B (l : Qv.Q.S.κ) : ℝ :=
    -(min (min (ε_tr l / 2) (α_min l / 2)) (δ_B l / 2))
  have hoA_pos (l : Qv.Q.S.κ) : 0 < o_A l :=
    lt_min (lt_min (half_pos (hεtr l).1) (half_pos (hαmin_pos l)))
      (lt_min (lt_min (by norm_num) (by linarith [outCaps.toF3S2.deltaInjA_pos l])) (half_pos (hδA0 l)))
  have hoA_le (l : Qv.Q.S.κ) : o_A l ≤ min (1 / 64) (outCaps.toF3S2.deltaInjA l / 8) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hoB_neg (l : Qv.Q.S.κ) : o_B l < 0 := by
    dsimp only [o_B]; linarith [lt_min (lt_min (half_pos (hεtr l).1) (half_pos (hαmin_pos l))) (half_pos (hδB0 l))]
  have hoB_ge (l : Qv.Q.S.κ) : -(1 / 64 : ℝ) ≤ o_B l := by
    dsimp only [o_B]
    have h1 : min (min (ε_tr l / 2) (α_min l / 2)) (δ_B l / 2) ≤ 1 / 64 :=
      (min_le_right _ _).trans (by linarith [hδB64 l, hδB0 l])
    linarith
  -- Step 4: Per-label boundary-collar clearance radius `r_bdy_clear l ∈ [3/4, 1)`.
  have hRbdy_ex (l : Qv.Q.S.κ) :
      ∃ r_c : ℝ, 3 / 4 ≤ r_c ∧ r_c < 1 ∧
        (∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
          S1.parTorusLabel (s2bParBranchTorusIdx x).1 (s2bParBranchTorusIdx x).2.1 (s2bParBranchTorusIdx x).2.2 = l →
          G.r_col x < r_c) ∧
        (∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
          (S1.parTorusLabel (s2bParBranchTorusIdx x).1 (s2bParBranchTorusIdx x).2.1 (s2bParBranchTorusIdx x).2.2 ≠ l ∨
            x.2.1.isRight = true) →
          Disjoint ((sep.M_A1 l).disc.framing '' {p : StandardHandle | r_c ≤ ‖(p.1 : Euc 2)‖})
            (Set.range (G.C x).disc.core)) ∧
        (∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
          (S1.parTorusLabel (s2bParBranchTorusIdx x).1 (s2bParBranchTorusIdx x).2.1 (s2bParBranchTorusIdx x).2.2 ≠ l ∨
            x.2.1.isRight = false) →
          Disjoint ((sep.M_B1 l).disc.framing '' {p : StandardHandle | r_c ≤ ‖(p.1 : Euc 2)‖})
            (Set.range (G.C x).disc.core)) ∧
        (∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
          S1.parTorusLabel (s2bParBranchTorusIdx x).1 (s2bParBranchTorusIdx x).2.1 (s2bParBranchTorusIdx x).2.2 = l →
          x.2.1.isRight = false →
          Disjoint ((sep.M_A1 l).disc.framing '' {p : StandardHandle | r_c ≤ ‖(p.1 : Euc 2)‖})
            ((G.C x).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ G.r_col x})) ∧
        (∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
          S1.parTorusLabel (s2bParBranchTorusIdx x).1 (s2bParBranchTorusIdx x).2.1 (s2bParBranchTorusIdx x).2.2 = l →
          x.2.1.isRight = true →
          Disjoint ((sep.M_B1 l).disc.framing '' {p : StandardHandle | r_c ≤ ‖(p.1 : Euc 2)‖})
            ((G.C x).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ G.r_col x})) ∧
        (∀ m : Qv.Q.S.κ,
          Disjoint ((sep.M_A1 l).disc.framing '' {p : StandardHandle | r_c ≤ ‖(p.1 : Euc 2)‖})
            (Set.range (sep.M_B1 m).disc.core)) ∧
        (∀ m : Qv.Q.S.κ, l ≠ m →
          Disjoint ((sep.M_B1 l).disc.framing '' {p : StandardHandle | r_c ≤ ‖(p.1 : Euc 2)‖})
            (Set.range (sep.M_B1 m).disc.core)) ∧
        (∀ m : Qv.Q.S.κ,
          Disjoint ((sep.M_A1 l).disc.framing '' {p : StandardHandle | r_c ≤ ‖(p.1 : Euc 2)‖})
            (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) ∧
        (∀ m : Qv.Q.S.κ, l ≠ m →
          Disjoint ((sep.M_B1 l).disc.framing '' {p : StandardHandle | r_c ≤ ‖(p.1 : Euc 2)‖})
            (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) := by
    let bA_l := preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capAIdx Qv l)
    let bB_l := preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capBIdx Qv l)
    let Idx := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
    let parL (x : Idx) : Qv.Q.S.κ :=
      S1.parTorusLabel (s2bParBranchTorusIdx x).1 (s2bParBranchTorusIdx x).2.1 (s2bParBranchTorusIdx x).2.2
    -- Closed obstacle sets `ZA_l` (disjoint from `bA_l`) and `ZB_l` (disjoint from `bB_l`)!
    let ZA_G (x : Idx) : Set M :=
      if parL x ≠ l ∨ x.2.1.isRight = true then Set.range (G.C x).disc.core
      else (G.C x).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ G.r_col x}
    let ZB_G (x : Idx) : Set M :=
      if parL x ≠ l ∨ x.2.1.isRight = false then Set.range (G.C x).disc.core
      else (G.C x).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ G.r_col x}
    have hZAG_cl : IsClosed (⋃ x, ZA_G x) :=
      (G.lf.subset fun x => by
        dsimp only [ZA_G]; split_ifs
        · exact (G.C x).disc.range_core_subset
        · exact (Set.image_subset_range _ _).trans (G.C x).disc.range_core_subset).isClosed_iUnion fun x => by
        dsimp only [ZA_G]; split_ifs
        · exact (isCompact_range (G.C x).disc.core.continuous).isClosed
        · exact ((isClosed_le continuous_subtype_val.norm continuous_const).isCompact.image
            (G.C x).disc.core.continuous).isClosed
    have hZBG_cl : IsClosed (⋃ x, ZB_G x) :=
      (G.lf.subset fun x => by
        dsimp only [ZB_G]; split_ifs
        · exact (G.C x).disc.range_core_subset
        · exact (Set.image_subset_range _ _).trans (G.C x).disc.range_core_subset).isClosed_iUnion fun x => by
        dsimp only [ZB_G]; split_ifs
        · exact (isCompact_range (G.C x).disc.core.continuous).isClosed
        · exact ((isClosed_le continuous_subtype_val.norm continuous_const).isCompact.image
            (G.C x).disc.core.continuous).isClosed
    have hMB_all_cl : IsClosed (⋃ m : Qv.Q.S.κ, Set.range (sep.M_B1 m).disc.core) :=
      ((s2b_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
        fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed
    have hMB_for_cl : IsClosed (⋃ m : {m : Qv.Q.S.κ // l ≠ m}, Set.range (sep.M_B1 m.1).disc.core) :=
      (((s2b_sep_MB1_lf sep).comp_injective Subtype.val_injective).subset fun m =>
        (sep.M_B1 m.1).disc.range_core_subset).isClosed_iUnion
        fun m => (isCompact_range (sep.M_B1 m.1).disc.core.continuous).isClosed
    have hNS_for_cl : IsClosed (⋃ m : {m : Qv.Q.S.κ // l ≠ m}, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m.1) :=
      ((Qv.swarm_corner_balls_lf.comp_injective Subtype.val_injective).subset fun m =>
        extra05E_04C2A_neckSlab_sub_imgBall Qv m.1).isClosed_iUnion
        fun m => (extra05E_04C2A_neckSlab_isCompact Qv m.1).isClosed
    -- Helper: `Set.range bA_l.map` avoids `ZA_G x`, `M_B1 m`, and `exactNeckAndSlab Qv m`!
    have hbA_disj_G (x : Idx) : Disjoint (Set.range bA_l.map) (ZA_G x) := by
      have hbA_sub_obs : Set.range bA_l.map ⊆ v0Stage4Obs Qv := by
        rintro _ ⟨p, rfl⟩
        exact Or.inl (Or.inr (mem_iUnion.mpr ⟨l, Or.inl ⟨p, rfl⟩⟩))
      have hbA_sub_body : Set.range bA_l.map ⊆ (Qv.Q.transverseSurface l).body.thickening :=
        (Qv.Q.transverseSurface l).body.basisA_subset _
      dsimp only [ZA_G]; split_ifs with hcond
      · rw [Set.disjoint_left]; rintro pt ⟨p, rfl⟩ ⟨u, huEq⟩
        by_cases hu1 : ‖(u : Euc 2)‖ < 1
        · exact G.open_disj x u (mem_ball_zero_iff.mpr hu1) (Or.inl (Or.inr (hbA_sub_obs ⟨p, huEq.symm⟩)))
        · have hu_eq1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu1)
          let p_att : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu_eq1⟩
          have hG_bd : (G.C x).disc.core u = (s2bParBdry x).map p_att := (G.C x).disc.agrees_boundary p_att
          rw [hG_bd] at huEq
          rcases x with ⟨k, ⟨j | j, hj⟩⟩
          · -- `x` is A-cap on `parL x ≠ l`
            have hlne : S1.parTorusLabel k (j.cast (sep.hG_eq k)) hj ≠ l := hcond.resolve_right (by simp)
            have hbp := (S1.stage1_basis_props k).2.2.1 (j.cast (sep.hG_eq k)) p_att
            have hcast : (j.cast (sep.hG_eq k)).cast (S1.stage1_basis_props k).1.symm = j := by ext; rfl
            rw [hcast] at hbp
            have h1 := hbp.trans (extra05E_04C2A_parTorus_basisA_eq S1 k (j.cast (sep.hG_eq k)) hj p_att)
            change ((S1.T k).stage.toThickened.basisA j).map p_att = _ at huEq
            rw [h1, ((Qv.capSmooth _ _).swarmParSubCap _ _ _ _).disc.agrees_boundary p_att] at huEq
            have hmem1 : bA_l.map p ∈ (Qv.Q.transverseSurface l).body.thickening := hbA_sub_body ⟨p, rfl⟩
            have hmem2 : bA_l.map p ∈ (Qv.Q.transverseSurface (S1.parTorusLabel k (j.cast (sep.hG_eq k)) hj)).body.thickening := by
              rw [← huEq]; exact (Qv.Q.transverseSurface _).body.basisA_subset _ ⟨_, rfl⟩
            exact Set.disjoint_left.mp (Qv.Q.body_pw hlne.symm) hmem1 hmem2
          · -- `x` is B-cap on `parL x` (either `≠ l` or `= l`, in both cases `b_B` is disjoint from `b_A`!)
            have hbp := (S1.stage1_basis_props k).2.2.2 (j.cast (sep.hG_eq k)) p_att
            have hcast : (j.cast (sep.hG_eq k)).cast (S1.stage1_basis_props k).1.symm = j := by ext; rfl
            rw [hcast] at hbp
            have h1 := hbp.trans (extra05E_04C2A_parTorus_basisB_eq S1 k (j.cast (sep.hG_eq k)) hj p_att)
            change ((S1.T k).stage.toThickened.basisB j).map p_att = _ at huEq
            rw [h1, ((Qv.capSmooth _ _).swarmParSubCap _ _ _ _).disc.agrees_boundary p_att] at huEq
            by_cases hl_eq : S1.parTorusLabel k (j.cast (sep.hG_eq k)) hj = l
            · have hdisj_AB := (Qv.Q.transverseSurface l).body.basis_pairwiseDisjoint
                (Sum.inl_ne_inr (a := (0 : Fin 1).cast (Qv.Q.genus_one l).symm)
                  (b := (0 : Fin 1).cast (Qv.Q.genus_one l).symm))
              dsimp only [Sum.elim] at hdisj_AB
              refine Set.disjoint_left.mp hdisj_AB ⟨p, rfl⟩ ?_
              change bA_l.map p ∈ _
              rw [← huEq]; revert hl_eq; intro hl_eq; subst hl_eq; exact ⟨_, rfl⟩
            · have hmem1 : bA_l.map p ∈ (Qv.Q.transverseSurface l).body.thickening := hbA_sub_body ⟨p, rfl⟩
              have hmem2 : bA_l.map p ∈ (Qv.Q.transverseSurface (S1.parTorusLabel k (j.cast (sep.hG_eq k)) hj)).body.thickening := by
                rw [← huEq]; exact (Qv.Q.transverseSurface _).body.basisB_subset _ ⟨_, rfl⟩
              exact Set.disjoint_left.mp (Qv.Q.body_pw (Ne.symm hl_eq)) hmem1 hmem2
      · rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ ⟨u, hu, huEq⟩
        exact G.open_disj x u (mem_ball_zero_iff.mpr (hu.trans_lt (G.hr_col x).2))
          (Or.inl (Or.inr (hbA_sub_obs ⟨p, huEq.symm⟩)))
    have hbB_disj_G (x : Idx) : Disjoint (Set.range bB_l.map) (ZB_G x) := by
      have hbB_sub_obs : Set.range bB_l.map ⊆ v0Stage4Obs Qv := by
        rintro _ ⟨p, rfl⟩
        exact Or.inl (Or.inr (mem_iUnion.mpr ⟨l, Or.inr ⟨p, rfl⟩⟩))
      have hbB_sub_body : Set.range bB_l.map ⊆ (Qv.Q.transverseSurface l).body.thickening :=
        (Qv.Q.transverseSurface l).body.basisB_subset _
      dsimp only [ZB_G]; split_ifs with hcond
      · rw [Set.disjoint_left]; rintro pt ⟨p, rfl⟩ ⟨u, huEq⟩
        by_cases hu1 : ‖(u : Euc 2)‖ < 1
        · exact G.open_disj x u (mem_ball_zero_iff.mpr hu1) (Or.inl (Or.inr (hbB_sub_obs ⟨p, huEq.symm⟩)))
        · have hu_eq1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu1)
          let p_att : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu_eq1⟩
          have hG_bd : (G.C x).disc.core u = (s2bParBdry x).map p_att := (G.C x).disc.agrees_boundary p_att
          rw [hG_bd] at huEq
          rcases x with ⟨k, ⟨j | j, hj⟩⟩
          · have hbp := (S1.stage1_basis_props k).2.2.1 (j.cast (sep.hG_eq k)) p_att
            have hcast : (j.cast (sep.hG_eq k)).cast (S1.stage1_basis_props k).1.symm = j := by ext; rfl
            rw [hcast] at hbp
            have h1 := hbp.trans (extra05E_04C2A_parTorus_basisA_eq S1 k (j.cast (sep.hG_eq k)) hj p_att)
            change ((S1.T k).stage.toThickened.basisA j).map p_att = _ at huEq
            rw [h1, ((Qv.capSmooth _ _).swarmParSubCap _ _ _ _).disc.agrees_boundary p_att] at huEq
            by_cases hl_eq : S1.parTorusLabel k (j.cast (sep.hG_eq k)) hj = l
            · have hdisj_AB := (Qv.Q.transverseSurface l).body.basis_pairwiseDisjoint
                (Sum.inl_ne_inr (a := (0 : Fin 1).cast (Qv.Q.genus_one l).symm)
                  (b := (0 : Fin 1).cast (Qv.Q.genus_one l).symm))
              dsimp only [Sum.elim] at hdisj_AB
              refine Set.disjoint_left.mp hdisj_AB.symm ⟨p, rfl⟩ ?_
              change bB_l.map p ∈ _
              rw [← huEq]; revert hl_eq; intro hl_eq; subst hl_eq; exact ⟨_, rfl⟩
            · have hmem1 : bB_l.map p ∈ (Qv.Q.transverseSurface l).body.thickening := hbB_sub_body ⟨p, rfl⟩
              have hmem2 : bB_l.map p ∈ (Qv.Q.transverseSurface (S1.parTorusLabel k (j.cast (sep.hG_eq k)) hj)).body.thickening := by
                rw [← huEq]; exact (Qv.Q.transverseSurface _).body.basisA_subset _ ⟨_, rfl⟩
              exact Set.disjoint_left.mp (Qv.Q.body_pw (Ne.symm hl_eq)) hmem1 hmem2
          · have hlne : S1.parTorusLabel k (j.cast (sep.hG_eq k)) hj ≠ l := hcond.resolve_right (by simp)
            have hbp := (S1.stage1_basis_props k).2.2.2 (j.cast (sep.hG_eq k)) p_att
            have hcast : (j.cast (sep.hG_eq k)).cast (S1.stage1_basis_props k).1.symm = j := by ext; rfl
            rw [hcast] at hbp
            have h1 := hbp.trans (extra05E_04C2A_parTorus_basisB_eq S1 k (j.cast (sep.hG_eq k)) hj p_att)
            change ((S1.T k).stage.toThickened.basisB j).map p_att = _ at huEq
            rw [h1, ((Qv.capSmooth _ _).swarmParSubCap _ _ _ _).disc.agrees_boundary p_att] at huEq
            have hmem1 : bB_l.map p ∈ (Qv.Q.transverseSurface l).body.thickening := hbB_sub_body ⟨p, rfl⟩
            have hmem2 : bB_l.map p ∈ (Qv.Q.transverseSurface (S1.parTorusLabel k (j.cast (sep.hG_eq k)) hj)).body.thickening := by
              rw [← huEq]; exact (Qv.Q.transverseSurface _).body.basisB_subset _ ⟨_, rfl⟩
            exact Set.disjoint_left.mp (Qv.Q.body_pw hlne.symm) hmem1 hmem2
      · rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ ⟨u, hu, huEq⟩
        exact G.open_disj x u (mem_ball_zero_iff.mpr (hu.trans_lt (G.hr_col x).2))
          (Or.inl (Or.inr (hbB_sub_obs ⟨p, huEq.symm⟩)))
    have hbA_disj_MB (m : Qv.Q.S.κ) : Disjoint (Set.range bA_l.map) (Set.range (sep.M_B1 m).disc.core) := by
      rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ ⟨u, huEq⟩
      by_cases hu : ‖(u : Euc 2)‖ < 1 / 2
      · exact Set.disjoint_left.mp (sep.hMB1_inner_clear_capBdy m l) ⟨u, hu, rfl⟩ (Or.inl ⟨p, huEq.symm⟩)
      · have hge : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖ := not_lt.mp hu
        have hEq : (sep.M_B1 m).disc.core u = (outCaps.toF3S2.clean.capB m).disc.core u := by
          change (sep.M_B1 m).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) =
            (outCaps.toF3S2.clean.capB m).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩)
          rw [sep.validMB1.hCollar m (u, ⟨0, mem_closedBall_self zero_le_one⟩) hge,
            outCaps.toF3S2.clean.capB_outer_eq m (u, ⟨0, mem_closedBall_self zero_le_one⟩) hge]
        have hmemA : bA_l.map p ∈ (outCaps.toF3S2.clean.capA l).disc.framing ''
            {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖} :=
          ⟨p.1, by change (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num,
            (outCaps.toF3S2.clean.capA l).disc.agrees_boundary p⟩
        by_cases hlm : l = m
        · subst hlm
          exact Set.disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_ownCapB l) hmemA
            ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hEq.symm.trans huEq⟩
        · exact Set.disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_foreignCaps l m hlm) hmemA
            (Or.inr ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
              (by rw [← outCaps.toF3S2.capB_eq_orig m]; exact hEq.symm.trans huEq)⟩)
    have hbB_disj_forMB (m : Qv.Q.S.κ) (hlm : l ≠ m) :
        Disjoint (Set.range bB_l.map) (Set.range (sep.M_B1 m).disc.core) := by
      rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ ⟨u, huEq⟩
      by_cases hu : ‖(u : Euc 2)‖ < 1 / 2
      · exact Set.disjoint_left.mp (sep.hMB1_inner_clear_capBdy m l) ⟨u, hu, rfl⟩ (Or.inr ⟨p, huEq.symm⟩)
      · have hge : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖ := not_lt.mp hu
        have hEq : (sep.M_B1 m).disc.core u = (Qv.Q.cornerChart m).chart.scaledEmbed
            (swarmModelMeridianB.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩)) :=
          sep.validMB1.hCollar m (u, ⟨0, mem_closedBall_self zero_le_one⟩) hge
        have h1 : bB_l.map p ∈ (Qv.Q.cornerChart l).chart.imgBall := by
          rw [hLift.basisB_map_eq l p]
          exact (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
            ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (by rw [← swarmModelMeridianB.agrees_boundary p]; exact swarmModelMeridianB_framing_subset_ball2 ⟨p.1, rfl⟩)), rfl⟩
        have h2 : bB_l.map p ∈ (Qv.Q.cornerChart m).chart.imgBall := by
          rw [← huEq, hEq]
          exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
            ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (swarmModelMeridianB_framing_subset_ball2 ⟨_, rfl⟩)), rfl⟩
        exact Set.disjoint_left.mp (hCorner_pw hlm) h1 h2
    have hbA_disj_NS (m : Qv.Q.S.κ) :
        Disjoint (Set.range bA_l.map) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
      rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hm
      by_cases hlm : l = m
      · subst hlm
        have hmemA : bA_l.map p ∈ (outCaps.toF3S2.clean.capA l).disc.framing ''
            {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖} :=
          ⟨p.1, by change (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num,
            (outCaps.toF3S2.clean.capA l).disc.agrees_boundary p⟩
        rcases hm with ⟨z, hz, hzEq⟩ | ⟨_, ⟨q, hq, rfl⟩, hqEq⟩
        · have hInj4 := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
          have h1 : bA_l.map p = (Qv.Q.cornerChart l).chart.scaledEmbed (swarmModelMeridianA.framing p.1) := by
            rw [hLift.basisA_map_eq l p, ← swarmModelMeridianA.agrees_boundary p]
          rw [h1] at hzEq
          have hmod := hInj4
            (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (v0ModelExactNeck_fst_snd hz).2.2.2.2.2))
            (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (swarmModelMeridianA_framing_subset_ball2 ⟨p.1, rfl⟩))) hzEq
          have hnf1 : ‖euc4FstCLM (swarmBlendNeckShifted (1 / 16) (z.1, 0))‖ ≤ 1 := by
            rw [(v0ModelExactNeck_fst_snd hz).2.1]; exact (swarmR1_bounds (z.1 2)).2
          have hnf2 : 1 < ‖euc4FstCLM (swarmModelMeridianA.framing p.1)‖ := by
            change 1 < ‖euc4FstCLM (swarmMeridianAExt (handleToEuc4 p.1))‖
            unfold swarmMeridianAExt
            simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
              euc4ToEuc2Prod_euc2ProdToEuc4, handleToEuc4]
            have hw1 : |(p.1.2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
              rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
              have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.1.2.2)
              linarith
            have hcos : 1 / 2 < Real.cos ((p.1.2 : Euc 2) 1 / 8) := by
              have h := Real.one_sub_sq_div_two_le_cos (x := (p.1.2 : Euc 2) 1 / 8)
              have hsq : ((p.1.2 : Euc 2) 1 / 8) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw1 2
              linarith
            have hsin : |Real.sin ((p.1.2 : Euc 2) 1 / 8)| ≤ 1 / 8 := Real.abs_sin_le_abs.trans hw1
            have hcpos : 0 < 1 + (Real.cos ((p.1.2 : Euc 2) 1 / 8) + Real.sin ((p.1.2 : Euc 2) 1 / 8)) / 64 := by
              linarith [(abs_le.mp hsin).1]
            rw [norm_smul, norm_swarmDiskShift2D, norm_neg, mem_sphere_zero_iff_norm.mp p.2, mul_one,
              Real.norm_eq_abs, abs_of_pos hcpos]
            linarith [(abs_le.mp hsin).1]
          rw [hmod] at hnf1; linarith
        · have hmemB : (outCaps.toF3S2.clean.capB l).disc.framing q =
              (Qv.Q.cornerChart l).chart.scaledEmbed (swarmModelMeridianB.framing q) :=
            outCaps.toF3S2.clean.capB_outer_eq l q hq.1
          exact Set.disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_ownCapB l) hmemA ⟨q, hmemB.trans hqEq⟩
      · have h1 : bA_l.map p ∈ (Qv.Q.cornerChart l).chart.imgBall := by
          rw [hLift.basisA_map_eq l p]
          exact (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
            ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (by rw [← swarmModelMeridianA.agrees_boundary p]; exact swarmModelMeridianA_framing_subset_ball2 ⟨p.1, rfl⟩)), rfl⟩
        exact Set.disjoint_left.mp (hCorner_pw hlm) h1 (extra05E_04C2A_neckSlab_sub_imgBall Qv m hm)
    have hbB_disj_forNS (m : Qv.Q.S.κ) (hlm : l ≠ m) :
        Disjoint (Set.range bB_l.map) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
      rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hm
      have h1 : bB_l.map p ∈ (Qv.Q.cornerChart l).chart.imgBall := by
        rw [hLift.basisB_map_eq l p]
        exact (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
          ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (by rw [← swarmModelMeridianB.agrees_boundary p]; exact swarmModelMeridianB_framing_subset_ball2 ⟨p.1, rfl⟩)), rfl⟩
      exact Set.disjoint_left.mp (hCorner_pw hlm) h1 (extra05E_04C2A_neckSlab_sub_imgBall Qv m hm)
    obtain ⟨r_A, hrA34, hrA1, hColA⟩ := extra05E_04C2A_exists_collar_clear_closed (sep.M_A1 l)
      ((hZAG_cl.union hMB_all_cl).union hZns_cl)
      (Disjoint.union_right (Disjoint.union_right (disjoint_iUnion_right.mpr hbA_disj_G)
        (disjoint_iUnion_right.mpr hbA_disj_MB)) (disjoint_iUnion_right.mpr hbA_disj_NS))
    obtain ⟨r_B, hrB34, hrB1, hColB⟩ := extra05E_04C2A_exists_collar_clear_closed (sep.M_B1 l)
      ((hZBG_cl.union hMB_for_cl).union hNS_for_cl)
      (Disjoint.union_right (Disjoint.union_right (disjoint_iUnion_right.mpr hbB_disj_G)
        (disjoint_iUnion_right.mpr fun m => hbB_disj_forMB m.1 m.2))
        (disjoint_iUnion_right.mpr fun m => hbB_disj_forNS m.1 m.2))
    -- Max `G.r_col x` over the finitely many branches `x` targeting `l`!
    let brFin : Finset Idx :=
      (targFin l).image (fun t => s2bBranchOfTor sep.hG_eq t false) ∪
      (targFin l).image (fun t => s2bBranchOfTor sep.hG_eq t true)
    let r_col_max : ℝ := if hne : brFin.Nonempty then brFin.sup' hne G.r_col else 0
    have hrcol_lt1 : r_col_max < 1 := by
      dsimp only [r_col_max]; split_ifs with hne
      · exact (Finset.sup'_lt_iff hne).mpr fun x _ => (G.hr_col x).2
      · norm_num
    let r_c : ℝ := max (max r_A r_B) ((r_col_max + 1) / 2)
    have hrc_ge : 3 / 4 ≤ r_c := hrA34.trans ((le_max_left _ _).trans (le_max_left _ _))
    have hrc_lt1 : r_c < 1 := max_lt (max_lt hrA1 hrB1) (by linarith)
    have hSubA : (sep.M_A1 l).disc.framing '' {p : StandardHandle | r_c ≤ ‖(p.1 : Euc 2)‖} ⊆
        (sep.M_A1 l).disc.framing '' {p : StandardHandle | r_A ≤ ‖(p.1 : Euc 2)‖} :=
      Set.image_mono fun _ hp => ((le_max_left r_A r_B).trans (le_max_left _ _)).trans hp
    have hSubB : (sep.M_B1 l).disc.framing '' {p : StandardHandle | r_c ≤ ‖(p.1 : Euc 2)‖} ⊆
        (sep.M_B1 l).disc.framing '' {p : StandardHandle | r_B ≤ ‖(p.1 : Euc 2)‖} :=
      Set.image_mono fun _ hp => ((le_max_right r_A r_B).trans (le_max_left _ _)).trans hp
    refine ⟨r_c, hrc_ge, hrc_lt1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have ht_in : s2bParBranchTorusIdx x ∈ targFin l :=
        (extra05E_04C2A_parTorus_target_finite Qv hLift S1 l).mem_toFinset.mpr hx
      have hx_in : x ∈ brFin := by
        have hxEq := s2b_eq_branchOfTor_of_torusIdx (hG_eq := sep.hG_eq) (y := x) rfl
        rw [hxEq]; cases x.2.1.isRight
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, ht_in, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, ht_in, rfl⟩)
      have hle : G.r_col x ≤ r_col_max := by
        dsimp only [r_col_max]; rw [dite_eq_left ⟨x, hx_in⟩]; exact Finset.le_sup' G.r_col hx_in
      have h2 : (r_col_max + 1) / 2 ≤ r_c := le_max_right _ _
      linarith
    · intro x hcond
      refine (hColA.mono hSubA (fun _ hy => Or.inl (Or.inl (mem_iUnion.mpr ⟨x, by
        dsimp only [ZA_G]; split_ifs with h <;> [exact hy; exact (h hcond).elim]⟩))))
    · intro x hcond
      refine (hColB.mono hSubB (fun _ hy => Or.inl (Or.inl (mem_iUnion.mpr ⟨x, by
        dsimp only [ZB_G]; split_ifs with h <;> [exact hy; exact (h hcond).elim]⟩))))
    · intro x hxl hA
      refine (hColA.mono hSubA (fun _ hy => Or.inl (Or.inl (mem_iUnion.mpr ⟨x, by
        dsimp only [ZA_G]; rw [ite_eq_right (by push Not; exact ⟨hxl, by simp [hA]⟩)]; exact hy⟩))))
    · intro x hxl hB
      refine (hColB.mono hSubB (fun _ hy => Or.inl (Or.inl (mem_iUnion.mpr ⟨x, by
        dsimp only [ZB_G]; rw [ite_eq_right (by push Not; exact ⟨hxl, by simp [hB]⟩)]; exact hy⟩))))
    · intro m
      exact hColA.mono hSubA (fun _ hy => Or.inl (Or.inr (mem_iUnion.mpr ⟨m, hy⟩)))
    · intro m hlm
      exact hColB.mono hSubB (fun _ hy => Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨m, hlm⟩, hy⟩)))
    · intro m
      exact hColA.mono hSubA (fun _ hy => Or.inr (mem_iUnion.mpr ⟨m, hy⟩))
    · intro m hlm
      exact hColB.mono hSubB (fun _ hy => Or.inr (mem_iUnion.mpr ⟨⟨m, hlm⟩, hy⟩))
  choose r_bdy hr_bdy_ge hr_bdy_lt1 hr_bdy_gt_rcol hColA_forG hColB_forG hColA_inG hColB_inG
    hColA_MB hColB_forMB hColA_NS hColB_forNS using hRbdy_ex
  refine ⟨{
    o_A := o_A, o_B := o_B, hoA_pos := hoA_pos, hoA_le := hoA_le, hoB_neg := hoB_neg, hoB_ge := hoB_ge
    hoA_lt_α := fun t => ((min_le_left _ _).trans (min_le_right _ _)).trans_lt
      ((half_lt_self (hαmin_pos _)).trans_le (hαmin_le t))
    hoB_lt_α := fun t => by
      dsimp only [o_B]; rw [neg_neg]
      exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt
        ((half_lt_self (hαmin_pos _)).trans_le (hαmin_le t))
    hTransferA := fun l k sgn {ρ} hρ0 hρ => by
      have ho_lt : |o_A l| < ε_tr l := by
        rw [abs_of_pos (hoA_pos l)]
        exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self (hεtr l).1)
      have ho_pos : 0 < |o_A l| := abs_pos.mpr (hoA_pos l).ne'
      exact (hTransfer l k sgn (by rw [abs_of_pos (hoA_pos l)]; linarith [(hoA_le l).trans (min_le_left _ _)])
        hρ0 hρ ho_pos ho_lt).1
    hTransferB := fun l k sgn {ρ} hρ0 hρ => by
      have ho_lt : |o_B l| < ε_tr l := by
        rw [abs_of_neg (hoB_neg l)]; dsimp only [o_B]; rw [neg_neg]
        exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self (hεtr l).1)
      have ho_pos : 0 < |o_B l| := abs_pos.mpr (hoB_neg l).ne
      exact (hTransfer l k sgn (by rw [abs_of_neg (hoB_neg l)]; linarith [hoB_ge l])
        hρ0 hρ ho_pos ho_lt).2
    hInnerA_clear_neckSlab := fun l m u hu hmem =>
      hδA_spec l u hu (SwarmV5.swarmCapOffset (o_A l)) (by
        rw [SwarmV5.swarmCapOffset_norm, abs_of_pos (hoA_pos l)]
        exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self (hδA0 l)))
        (Or.inl (mem_iUnion.mpr ⟨m, hmem⟩))
    hInnerB_clear_neckSlab := fun l m u hu hmem =>
      hδB_ns l (o_B l) (by
        dsimp only [o_B]
        have h1 : min (min (ε_tr l / 2) (α_min l / 2)) (δ_B l / 2) < δ_B l :=
          (min_le_right _ _).trans_lt (half_lt_self (hδB0 l))
        linarith) (hoB_neg l) u hu (mem_iUnion.mpr ⟨m, hmem⟩)
    hInnerA_clear_capBdy := fun l m u hu hmem =>
      hδA_spec l u hu.le (SwarmV5.swarmCapOffset (o_A l)) (by
        rw [SwarmV5.swarmCapOffset_norm, abs_of_pos (hoA_pos l)]
        exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self (hδA0 l)))
        (Or.inr (mem_iUnion.mpr ⟨m, hmem⟩))
    hInnerB_clear_capBdy := fun l m u hu hmem =>
      hδB_bdy l u hu.le (SwarmV5.swarmCapOffset (o_B l)) (by
        rw [SwarmV5.swarmCapOffset_norm, abs_of_neg (hoB_neg l)]; dsimp only [o_B]; rw [neg_neg]
        exact (min_le_right _ _).trans_lt (half_lt_self (hδB0 l)))
        (mem_iUnion.mpr ⟨m, hmem⟩)
    r_bdy_clear := r_bdy, hr_bdy_ge := hr_bdy_ge, hr_bdy_lt1 := hr_bdy_lt1
    hr_bdy_gt_rcol := fun x => hr_bdy_gt_rcol _ x rfl
    hColA_clear_forG := hColA_forG, hColB_clear_forG := hColB_forG
    hColA_clear_sameInG := hColA_inG, hColB_clear_sameInG := hColB_inG
    hColA_clear_MB := hColA_MB, hColB_clear_forMB := hColB_forMB
    hColA_clear_neckSlab := hColA_NS, hColB_clear_forNeckSlab := hColB_forNS }⟩

end ParOffsetsAndCollarClear

/-! ## Section 2: Sharp Global Shell Plan (`Extra05EShellPlan`) -/

section SharpGlobalShellPlan

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Compact `ChildB` meridian slide-arc region on `modelPuncturedTorus4D` for torus side `isB`
and lower angular margin `τ_lo > 0`: stays strictly off `Θ = -e₀` and `Φ = -e₀` (avoiding BOTH
`G.C y` and `G.C y_opp` cores!) and strictly off the Stage-1 puncture seam `‖Θ - e₀‖² + ‖Φ - e₀‖² = 1/16`. -/
def extra05E_04C2A_slideArcCompact (isB : Bool) (τ_lo : ℝ) : Set Euc4 :=
  modelPuncturedTorus4D ∩
    {z : Euc4 |
      (∃ τ ∈ Set.Icc τ_lo Real.pi,
        (if isB then torusThickInvPhi z else torusThickInvTheta z) = rotAngle2D τ torusAntiE0) ∧
      (∃ φ ∈ Set.Icc (-(3 / 16 : ℝ)) (3 / 16),
        (if isB then torusThickInvTheta z else torusThickInvPhi z) = rotAngle2D φ torusBaseE0) ∧
      (5 / 16 : ℝ) ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}

lemma extra05E_04C2A_slideArcCompact_isCompact (isB : Bool) {τ_lo : ℝ} :
    IsCompact (extra05E_04C2A_slideArcCompact isB τ_lo) := by
  have hM_sub : modelPuncturedTorus4D ⊆ torusThickOpenDom := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, _, rfl⟩
    have hv := mem_closedBall_zero_iff.mp v.2
    exact (torusThickInv_leftInverse_open (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
      (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (0 : Fin 2)).trans hv).trans_lt (by norm_num))
      (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (1 : Fin 2)).trans hv).trans_lt (by norm_num))).2.2.2
  have hK1 : IsCompact ((fun t : ℝ => rotAngle2D t torusAntiE0) '' Set.Icc τ_lo Real.pi) :=
    isCompact_Icc.image s2b_contDiff_rotAngle2D_anti.continuous
  have hrotB : Continuous (fun t : ℝ => rotAngle2D t torusBaseE0) := by
    have hEq : (fun t : ℝ => rotAngle2D t torusBaseE0) = fun t =>
        (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => match i with | ⟨0, _⟩ => Real.cos t | ⟨1, _⟩ => Real.sin t) := by
      funext t; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
    rw [hEq]; refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Real.continuous_cos
    · exact Real.continuous_sin
  have hK2 : IsCompact ((fun t : ℝ => rotAngle2D t torusBaseE0) '' Set.Icc (-(3 / 16 : ℝ)) (3 / 16)) :=
    isCompact_Icc.image hrotB
  have hθ_c : ContinuousOn torusThickInvTheta modelPuncturedTorus4D :=
    (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn.mono hM_sub
  have hφ_c : ContinuousOn torusThickInvPhi modelPuncturedTorus4D :=
    ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn.mono hM_sub
  have h1_c : ContinuousOn (fun z => if isB then torusThickInvPhi z else torusThickInvTheta z) modelPuncturedTorus4D := by
    cases isB <;> simpa using (by first | exact hθ_c | exact hφ_c)
  have h2_c : ContinuousOn (fun z => if isB then torusThickInvTheta z else torusThickInvPhi z) modelPuncturedTorus4D := by
    cases isB <;> simpa using (by first | exact hφ_c | exact hθ_c)
  have h3_c : ContinuousOn (fun z => ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2)
      modelPuncturedTorus4D :=
    (((hθ_c.sub continuousOn_const).norm.pow 2).add ((hφ_c.sub continuousOn_const).norm.pow 2))
  have hcl1 := h1_c.preimage_isClosed_of_isClosed s2b_isCompact_modelPuncturedTorus4D.isClosed hK1.isClosed
  have hcl2 := h2_c.preimage_isClosed_of_isClosed s2b_isCompact_modelPuncturedTorus4D.isClosed hK2.isClosed
  have hcl3 := h3_c.preimage_isClosed_of_isClosed s2b_isCompact_modelPuncturedTorus4D.isClosed
    (isClosed_Ici (a := (5 / 16 : ℝ) ^ 2))
  have hEq : extra05E_04C2A_slideArcCompact isB τ_lo =
      (modelPuncturedTorus4D ∩ (fun z => if isB then torusThickInvPhi z else torusThickInvTheta z) ⁻¹'
        ((fun t : ℝ => rotAngle2D t torusAntiE0) '' Set.Icc τ_lo Real.pi)) ∩
      (modelPuncturedTorus4D ∩ (fun z => if isB then torusThickInvTheta z else torusThickInvPhi z) ⁻¹'
        ((fun t : ℝ => rotAngle2D t torusBaseE0) '' Set.Icc (-(3 / 16 : ℝ)) (3 / 16))) ∩
      (modelPuncturedTorus4D ∩ (fun z => ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2) ⁻¹'
        Set.Ici ((5 / 16 : ℝ) ^ 2)) := by
    ext z; simp only [extra05E_04C2A_slideArcCompact, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_image, mem_Ici]
    tauto
  rw [hEq]
  exact s2b_isCompact_modelPuncturedTorus4D.of_isClosed_subset ((hcl1.inter hcl2).inter hcl3)
    (inter_subset_left.trans (inter_subset_left.trans inter_subset_left))

/-- Zero-cast opposite-branch collar transition `tr_opp y` for `y : SwarmOblig2BParBranchIdx`. -/
def extra05E_oppTr
    {η η_cap η_pre2 η_sep η_tor : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
    (tr : ∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      S2BCollarTransition ((S1.t y.1).torusMap (s2bParBranchTorusIdx y).2.1)
        (V.V_inj (s2bParBranchTorusIdx y)) (G.C y) y.2.1.isRight)
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    S2BCollarTransition
      ((S1.t (s2bParBranchTorusIdx y).1).torusMap (s2bParBranchTorusIdx y).2.1)
      (V.V_inj (s2bParBranchTorusIdx y))
      (G.C (s2bOppBranch y))
      (!y.2.1.isRight) :=
  match y with
  | ⟨k, ⟨.inl j, h⟩⟩ => tr ⟨k, ⟨.inr j, h⟩⟩
  | ⟨k, ⟨.inr j, h⟩⟩ => tr ⟨k, ⟨.inl j, h⟩⟩

/-- Pure model-level separation: `basisA`/`basisB` at `w = 0` never meets `s2bCollarOutPt (!isB)` at `δ = 0`
because the normal `v`-directions are antipodal (`cos 0 = 1` vs `-cos((1/8) w₁) < 0`). -/
private lemma extra05E_04C2A_basis_ne_opp_collarOutPt0
    (isB : Bool) (p_att : attachingRegion) (hp2 : (p_att.1.2 : Euc 2) = 0)
    (p_out : StandardHandle) (hp_out : ‖(p_out.1 : Euc 2)‖ = 1) :
    (if isB then torusBasisBMap p_att else torusBasisAMap p_att) ≠
      s2bCollarOutPt (!isB) p_out.1.1 p_out.2.1 0 := by
  intro hz_eq
  have hw1_abs : |(1 / 8 : ℝ) * (p_out.2 : Euc 2) 1| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    linarith [(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p_out.2.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp p_out.2.2)]
  have hcos_pos : 0 < Real.cos ((1 / 8 : ℝ) * (p_out.2 : Euc 2) 1) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hw1_abs).1, Real.two_le_pi],
      by linarith [(abs_le.mp hw1_abs).2, Real.two_le_pi]⟩
  have hv_eq := congrArg (fun z => (torusThickInvV z) 0) hz_eq
  cases isB
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, s2bCollarOutPt, add_zero, one_smul] at hv_eq
    have h1 := (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp p_att.2)
      (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0])).2.2
    have h2 := (torusThickInv_leftInverse (by rw [norm_rotAngle2D, norm_torusAntiE0])
      hp_out (by rw [norm_rotAngle2D, norm_torusAntiE0])).2.2
    unfold torusBasisAMap at hv_eq
    rw [h1, h2, hp2, PiLp.zero_apply, mul_zero, rotAngle2D_torusBaseE0, rotAngle2D_torusAntiE0] at hv_eq
    change Real.cos 0 = -Real.cos ((1 / 8 : ℝ) * (p_out.2 : Euc 2) 1) at hv_eq
    rw [Real.cos_zero] at hv_eq; linarith
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, s2bCollarOutPt, add_zero, one_smul] at hv_eq
    have h1 := (torusThickInv_leftInverse (by rw [norm_rotAngle2D, norm_torusAntiE0])
      (mem_sphere_zero_iff_norm.mp p_att.2) (by rw [norm_rotAngle2D, norm_torusAntiE0])).2.2
    have h2 := (torusThickInv_leftInverse hp_out
      (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0])).2.2
    unfold torusBasisBMap at hv_eq
    rw [h1, h2, hp2, PiLp.zero_apply, mul_zero, rotAngle2D_torusBaseE0, rotAngle2D_torusAntiE0] at hv_eq
    change -Real.cos 0 = Real.cos ((1 / 8 : ℝ) * (p_out.2 : Euc 2) 1) at hv_eq
    rw [Real.cos_zero] at hv_eq; linarith

/-- Free-radius collar transition for any `.parallelTorus` branch `x` of a generic cap family `G`. -/
private lemma extra05E_04C2A_exists_parBranch_collarTransition
    {η η_cap η_pre2 η_sep η_tor : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (V : S2BParTorusVoronoiData η_tor Qv hLift S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    Nonempty (S2BCollarTransition ((S1.t x.1).torusMap (s2bParBranchTorusIdx x).2.1)
      (V.V_inj (s2bParBranchTorusIdx x)) (G.C x) x.2.1.isRight) := by
  set t := s2bParBranchTorusIdx x
  refine s2b_exists_collar_transition ((S1.t x.1).htor_cd t.2.1) ((S1.t x.1).htor_bij t.2.1)
    (V.hVinj_open t) (V.hMod_Vinj t) (V.hVinj_dom t) (V.hVinj_inj t) (G.C x) x.2.1.isRight ?_ ?_
  · intro p
    rw [(G.C x).disc.agrees_boundary p]
    rcases x with ⟨k, ⟨j | j, h⟩⟩
    · simp only [s2bParBdry, Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [s2bParBdry, Sum.isRight_inr, ↓reduceIte]; rfl
  · rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ hmem
    exact G.open_disj x u hu (Or.inl (Or.inl (mem_iUnion.mpr ⟨x.1,
      S1.stage1_thickening_eq x.1 ▸ Or.inr (mem_iUnion.mpr ⟨t.2.1, hmem⟩)⟩)))

set_option maxHeartbeats 600000 in
/-- Helper 1 (free-radius): `ChildA` shell-exit threshold `δ_exit` on `s2bTorusAwayCompact`
avoiding `s2bShellObs ∪ Set.range (G.C y_self).disc.core`. -/
private lemma extra05E_04C2A_exists_exit_thresh
    {η η_cap η_pre2 η_sep η_tor : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise (Disjoint on fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall))
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (V : S2BParTorusVoronoiData η_tor Qv hLift S1)
    {ρ_B : Qv.Q.S.κ → ℝ} (hρB_cl : IsClosed (s2bThinCapBdyB Qv ρ_B))
    (hρB_disj : ∀ k j, S1.isParTorus k j →
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (s2bThinCapBdyB Qv ρ_B))
    {r_far_cap r_opp_cap : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ}
    (hrfar_lt : ∀ y, r_far_cap y < 1) (hropp_lt : ∀ y, r_opp_cap y < 1)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1) (isB : Bool) :
    let y_self := s2bBranchOfTor sep.hG_eq t isB
    ∃ δ_ex : ℝ, 0 < δ_ex ∧
      ∀ {θ w_in : Euc 2} {δ_v : ℝ}, ‖θ‖ = 1 → ‖w_in‖ ≤ 1 → 0 < δ_v → δ_v < δ_ex →
        let q := s2bCollarOutPt (!isB) θ w_in δ_v
        q ∈ V.V_inj t ∧
        (S1.t t.1).torusMap t.2.1 q ∉
          (s2bShellObs Qv hLift S1 sep G ρ_B r_far_cap r_opp_cap t isB ∪
            Set.range (G.C y_self).disc.core) := by
  intro y_self
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  let Obs := s2bShellObs Qv hLift S1 sep G ρ_B r_far_cap r_opp_cap t isB ∪
    Set.range (G.C y_self).disc.core
  have hObs_cl : IsClosed Obs :=
    (s2b_isClosed_shellObs Qv hLift hFull S1 sep G hρB_cl r_far_cap r_opp_cap t isB).union
      (isCompact_range (G.C y_self).disc.core.continuous).isClosed
  have hAway_disj_obs : Disjoint ((S1.t t.1).torusMap t.2.1 '' s2bTorusAwayCompact isB)
      (s2bShellObs Qv hLift S1 sep G ρ_B r_far_cap r_opp_cap t isB) :=
    s2b_torusAway_disj_shellObs Qv hLift hCorner_pw hCr_sub S1 hClear sep G hρB_disj hrfar_lt hropp_lt t isB
  let K_out0 : Set Euc4 :=
    (fun p : StandardHandle => s2bCollarOutPt (!isB) p.1.1 p.2.1 0) ''
      {p : StandardHandle | ‖(p.1 : Euc 2)‖ = 1}
  have hKout0_cpt : IsCompact K_out0 :=
    (isClosed_eq (continuous_subtype_val.comp continuous_fst).norm continuous_const).isCompact.image
      ((s2b_contDiff_collarOutPt (!isB)).continuous.comp
        (((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)).prodMk continuous_const))
  have hKout0_sub_away : K_out0 ⊆ s2bTorusAwayCompact isB := by
    rintro _ ⟨p, hp, rfl⟩
    let p_att : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp⟩
    have h0 := s2bCollarOutPt_zero (!isB) p_att
    have hmod : s2bCollarOutPt (!isB) p.1.1 p.2.1 0 ∈ modelPuncturedTorus4D := by
      change s2bCollarOutPt (!isB) p_att.1.1.1 p_att.1.2.1 0 ∈ _
      rw [h0]; exact s2bCollarOutPt_mem_model (!isB) p_att
    have hw0 : |(1 / 8 : ℝ) * (p.2 : Euc 2) 0| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      linarith [(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.2.2)]
    refine ⟨hmod, (1 / 8 : ℝ) * (p.2 : Euc 2) 0, hw0, ?_⟩
    cases isB <;> simp only [Bool.not_false, Bool.not_true, s2bCollarOutPt, Bool.false_eq_true, ↓reduceIte,
      add_zero, one_smul]
    · exact (torusThickInv_leftInverse
        (by rw [norm_rotAngle2D, norm_torusAntiE0]) hp
        (by rw [norm_rotAngle2D, norm_torusAntiE0])).1
    · exact (torusThickInv_leftInverse
        hp (by rw [norm_rotAngle2D, norm_torusAntiE0])
        (by rw [norm_rotAngle2D, norm_torusBaseE0])).2.1
  have hKout0_disj_self : Disjoint ((S1.t t.1).torusMap t.2.1 '' K_out0) (Set.range (G.C y_self).disc.core) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p_out, hp_out, rfl⟩, rfl⟩ ⟨u, huEq⟩
    have hmod : s2bCollarOutPt (!isB) p_out.1.1 p_out.2.1 0 ∈ modelPuncturedTorus4D :=
      (hKout0_sub_away ⟨p_out, hp_out, rfl⟩).1
    by_cases hu1 : ‖(u : Euc 2)‖ < 1
    · exact G.open_disj y_self u (mem_ball_zero_iff.mpr hu1)
        (Or.inl (Or.inl (mem_iUnion.mpr ⟨t.1, by rw [S1.stage1_thickening_eq t.1]; exact Or.inr (mem_iUnion.mpr ⟨t.2.1, _, hmod, huEq.symm⟩)⟩)))
    · have hu_eq1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu1)
      let p_att : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu_eq1⟩
      have hbd : (G.C y_self).disc.core u =
          (S1.t t.1).torusMap t.2.1 (if isB then torusBasisBMap p_att else torusBasisAMap p_att) := by
        change (G.C y_self).disc.framing p_att.1 = _
        rw [(G.C y_self).disc.agrees_boundary p_att]
        cases isB
        · have hbp := (S1.stage1_basis_props t.1).2.2.1 t.2.1 p_att
          have hcast : t.2.1.cast (S1.stage1_basis_props t.1).1.symm = t.2.1.cast (sep.hG_eq t.1).symm := by ext; rfl
          rw [hcast] at hbp; exact hbp
        · have hbp := (S1.stage1_basis_props t.1).2.2.2 t.2.1 p_att
          have hcast : t.2.1.cast (S1.stage1_basis_props t.1).1.symm = t.2.1.cast (sep.hG_eq t.1).symm := by ext; rfl
          rw [hcast] at hbp; exact hbp
      rw [hbd] at huEq
      have hz_eq := (S1.t t.1).htor_inj t.2.1 (s2bCollarOutPt_mem_model isB p_att) hmod huEq
      exact extra05E_04C2A_basis_ne_opp_collarOutPt0 isB p_att rfl p_out hp_out hz_eq
  let U_ok : Set Euc4 := V.V_inj t ∩ ((S1.t t.1).torusMap t.2.1 ⁻¹' Obsᶜ)
  have hUok_open : IsOpen U_ok :=
    (((S1.t t.1).htor_cd t.2.1).continuousOn.mono (V.hVinj_dom t)).isOpen_inter_preimage
      (V.hVinj_open t) hObs_cl.isOpen_compl
  have hKout0_sub : K_out0 ⊆ U_ok := fun z hz =>
    ⟨V.hMod_Vinj t (hKout0_sub_away hz).1, by
      rintro (h1 | h2)
      · exact Set.disjoint_left.mp hAway_disj_obs ⟨z, hKout0_sub_away hz, rfl⟩ h1
      · exact Set.disjoint_left.mp hKout0_disj_self ⟨z, hz, rfl⟩ h2⟩
  obtain ⟨δ, hδ0, hδ⟩ := hKout0_cpt.exists_thickening_subset_open hUok_open hKout0_sub
  refine ⟨δ, hδ0, fun {θ w_in δ_v} hθ hw hdv0 hdv1 => ?_⟩
  let p0 : StandardHandle := (⟨θ, mem_closedBall_zero_iff.mpr hθ.le⟩, ⟨w_in, mem_closedBall_zero_iff.mpr hw⟩)
  have hq0_mem : s2bCollarOutPt (!isB) θ w_in 0 ∈ K_out0 := ⟨p0, hθ, rfl⟩
  have hdist : dist (s2bCollarOutPt (!isB) θ w_in δ_v) (s2bCollarOutPt (!isB) θ w_in 0) < δ := by
    have hsub_lt : ∀ (a b u : Euc 2), ‖a‖ = 1 → ‖b‖ = 1 → ‖u‖ = 1 →
        dist (torusThickMap a b ((1 + δ_v) • u)) (torusThickMap a b ((1 + 0) • u)) < δ := by
      intro a b u ha hb hu
      rw [dist_eq_norm, add_zero, one_smul]
      have hsub : torusThickMap a b ((1 + δ_v) • u) - torusThickMap a b u =
          euc2ProdToEuc4 ((((1 / 4 : ℝ) * δ_v * u 0) • a), (((1 / 4 : ℝ) * δ_v * u 1) • b)) := by
        ext i; fin_cases i <;> simp [torusThickMap, euc2ProdToEuc4] <;> ring
      rw [hsub]
      have hsq : ‖euc2ProdToEuc4 ((((1 / 4 : ℝ) * δ_v * u 0) • a), (((1 / 4 : ℝ) * δ_v * u 1) • b))‖ ^ 2 =
          ((1 / 4 : ℝ) * δ_v) ^ 2 := by
        have h1 : ‖(((1 / 4 : ℝ) * δ_v * u 0) • a)‖ ^ 2 = ((1 / 4 : ℝ) * δ_v) ^ 2 * (u 0) ^ 2 := by
          rw [norm_smul, ha, mul_one, Real.norm_eq_abs, mul_pow, sq_abs]; ring
        have h2 : ‖(((1 / 4 : ℝ) * δ_v * u 1) • b)‖ ^ 2 = ((1 / 4 : ℝ) * δ_v) ^ 2 * (u 1) ^ 2 := by
          rw [norm_smul, hb, mul_one, Real.norm_eq_abs, mul_pow, sq_abs]; ring
        have hu2 : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
          have := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two, hu] at this; simpa [Real.norm_eq_abs] using this.symm
        have hsp : ‖euc2ProdToEuc4 ((((1 / 4 : ℝ) * δ_v * u 0) • a), (((1 / 4 : ℝ) * δ_v * u 1) • b))‖ ^ 2 =
            ‖(((1 / 4 : ℝ) * δ_v * u 0) • a)‖ ^ 2 + ‖(((1 / 4 : ℝ) * δ_v * u 1) • b)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]; simp [euc2ProdToEuc4, Real.norm_eq_abs]; ring
        rw [hsp, h1, h2]; nlinarith
      have hnm : ‖euc2ProdToEuc4 ((((1 / 4 : ℝ) * δ_v * u 0) • a), (((1 / 4 : ℝ) * δ_v * u 1) • b))‖ =
          (1 / 4 : ℝ) * δ_v := by
        nlinarith [norm_nonneg (euc2ProdToEuc4 ((((1 / 4 : ℝ) * δ_v * u 0) • a), (((1 / 4 : ℝ) * δ_v * u 1) • b)))]
      rw [hnm]; linarith
    cases isB <;> simp only [s2bCollarOutPt, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · exact hsub_lt _ _ _ (by rw [norm_rotAngle2D, norm_torusAntiE0]) hθ (by rw [norm_rotAngle2D, norm_torusAntiE0])
    · exact hsub_lt _ _ _ hθ (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0])
  exact hδ (Metric.mem_thickening_iff.mpr ⟨_, hq0_mem, hdist⟩)

set_option maxHeartbeats 600000 in
/-- Helper 2 (free-radius): `ChildB` slide-arc clearance threshold `δ_slide` on `extra05E_04C2A_slideArcCompact`. -/
private lemma extra05E_04C2A_exists_slide_thresh
    {η η_cap η_pre2 η_sep η_tor : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise (Disjoint on fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall))
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (V : S2BParTorusVoronoiData η_tor Qv hLift S1)
    {ρ_B : Qv.Q.S.κ → ℝ} (hρB_cl : IsClosed (s2bThinCapBdyB Qv ρ_B))
    (hρB_disj : ∀ k j, S1.isParTorus k j →
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (s2bThinCapBdyB Qv ρ_B))
    {r_far_cap r_opp_cap : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ}
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1) (isB : Bool)
    {τ_lo : ℝ} (hτlo0 : 0 < τ_lo) :
    let y_self := s2bBranchOfTor sep.hG_eq t isB
    let y_opp := s2bBranchOfTor sep.hG_eq t (!isB)
    ∃ δ_sl : ℝ, 0 < δ_sl ∧
      ∀ {θ φ u_v : Euc 2} {r_v : ℝ},
        ‖θ‖ = 1 → ‖φ‖ = 1 → ‖u_v‖ = 1 →
        (∃ τ ∈ Set.Icc τ_lo Real.pi, (if isB then φ else θ) = rotAngle2D τ torusAntiE0) →
        (∃ α ∈ Set.Icc (-(3 / 16 : ℝ)) (3 / 16), (if isB then θ else φ) = rotAngle2D α torusBaseE0) →
        (5 / 16 : ℝ) ^ 2 ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 →
        1 < r_v → r_v < 1 + δ_sl →
        let z := torusThickMap θ φ (r_v • u_v)
        z ∈ V.V_inj t ∧
        (S1.t t.1).torusMap t.2.1 z ∉
          (s2bShellObs Qv hLift S1 sep G ρ_B r_far_cap r_opp_cap t isB ∪
            Set.range (G.C y_self).disc.core ∪ Set.range (G.C y_opp).disc.core) := by
  intro y_self y_opp
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let Obs_sl := s2bShellObs Qv hLift S1 sep G ρ_B r_far_cap r_opp_cap t isB ∪
    Set.range (G.C y_self).disc.core ∪ Set.range (G.C y_opp).disc.core
  have hObssl_cl : IsClosed Obs_sl :=
    ((s2b_isClosed_shellObs Qv hLift hFull S1 sep G hρB_cl r_far_cap r_opp_cap t isB).union
      (isCompact_range (G.C y_self).disc.core.continuous).isClosed).union
      (isCompact_range (G.C y_opp).disc.core.continuous).isClosed
  have hSlide_disj : Disjoint ((S1.t t.1).torusMap t.2.1 '' extra05E_04C2A_slideArcCompact isB τ_lo) Obs_sl := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, ⟨hz_mod, ⟨τ, hτ_mem, hτ_eq⟩, ⟨α, hα_mem, hα_eq⟩, hQ_ge⟩, rfl⟩ hmem
    have hnot_G : ∀ (side : Bool), (S1.t t.1).torusMap t.2.1 z ∉
        Set.range (G.C (s2bBranchOfTor sep.hG_eq t side)).disc.core := by
      intro side ⟨u, huEq⟩
      by_cases hu1 : ‖(u : Euc 2)‖ < 1
      · exact G.open_disj (s2bBranchOfTor sep.hG_eq t side) u (mem_ball_zero_iff.mpr hu1)
          (Or.inl (Or.inl (mem_iUnion.mpr ⟨t.1, by rw [S1.stage1_thickening_eq t.1]; exact Or.inr (mem_iUnion.mpr ⟨t.2.1, z, hz_mod, huEq.symm⟩)⟩)))
      · have hu_eq1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu1)
        let p_att : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu_eq1⟩
        have hbd : (G.C (s2bBranchOfTor sep.hG_eq t side)).disc.core u =
            (S1.t t.1).torusMap t.2.1 (if side then torusBasisBMap p_att else torusBasisAMap p_att) := by
          change (G.C (s2bBranchOfTor sep.hG_eq t side)).disc.framing p_att.1 = _
          rw [(G.C (s2bBranchOfTor sep.hG_eq t side)).disc.agrees_boundary p_att]
          cases side
          · have hbp := (S1.stage1_basis_props t.1).2.2.1 t.2.1 p_att
            have hcast : t.2.1.cast (S1.stage1_basis_props t.1).1.symm = t.2.1.cast (sep.hG_eq t.1).symm := by ext; rfl
            rw [hcast] at hbp; exact hbp
          · have hbp := (S1.stage1_basis_props t.1).2.2.2 t.2.1 p_att
            have hcast : t.2.1.cast (S1.stage1_basis_props t.1).1.symm = t.2.1.cast (sep.hG_eq t.1).symm := by ext; rfl
            rw [hcast] at hbp; exact hbp
        rw [hbd] at huEq
        have hz_eq := (S1.t t.1).htor_inj t.2.1 (s2bCollarOutPt_mem_model side p_att) hz_mod huEq
        rcases hz_mod with ⟨⟨⟨θm, φm⟩, vm⟩, _, rfl⟩
        have hinv := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θm.2)
          (mem_sphere_zero_iff_norm.mp φm.2) (mem_closedBall_zero_iff.mp vm.2)
        rw [hinv.1, hinv.2.1] at hτ_eq hα_eq
        have hpi := Real.two_le_pi
        cases side <;> cases isB
        · have hinvA := torusThickInv_leftInverse
            (θ := p_att.1.1.1)
            (φ := rotAngle2D ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 0) torusAntiE0)
            (v := rotAngle2D ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 1) torusBaseE0)
            (mem_sphere_zero_iff_norm.mp p_att.2)
            (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0])
          have hφ_eq : rotAngle2D ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 0) torusAntiE0 = rotAngle2D α torusBaseE0 := by
            have h1 := congrArg torusThickInvPhi hz_eq
            simp only [Bool.false_eq_true, ↓reduceIte] at h1 hα_eq
            change torusThickInvPhi (torusBasisAMap p_att) = torusThickInvPhi (torusThickMap θm.1 φm.1 vm.1) at h1
            unfold torusBasisAMap at h1
            rw [hinvA.2.1, hinv.2.1, hα_eq] at h1; exact h1
          have h0 : -Real.cos 0 = Real.cos α := by
            have := congrArg (fun v : Euc 2 => v 0) hφ_eq
            simpa [p_att, rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0] using this
          have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα_mem.1], by linarith [hα_mem.2]⟩
          rw [Real.cos_zero] at h0; linarith
        · have hinvA := torusThickInv_leftInverse
            (θ := p_att.1.1.1)
            (φ := rotAngle2D ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 0) torusAntiE0)
            (v := rotAngle2D ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 1) torusBaseE0)
            (mem_sphere_zero_iff_norm.mp p_att.2)
            (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0])
          have hφ_eq : rotAngle2D ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 0) torusAntiE0 = rotAngle2D τ torusAntiE0 := by
            have h1 := congrArg torusThickInvPhi hz_eq
            simp only [Bool.false_eq_true, ↓reduceIte] at h1 hτ_eq
            change torusThickInvPhi (torusBasisAMap p_att) = torusThickInvPhi (torusThickMap θm.1 φm.1 vm.1) at h1
            unfold torusBasisAMap at h1
            rw [hinvA.2.1, hinv.2.1, hτ_eq] at h1; exact h1
          have h0 : -Real.cos 0 = -Real.cos τ := by
            have := congrArg (fun v : Euc 2 => v 0) hφ_eq
            simpa [p_att, rotAngle2D_torusAntiE0] using this
          rw [Real.cos_zero] at h0
          have hτ_pos : 0 < τ := lt_of_lt_of_le hτlo0 hτ_mem.1
          have hlt1 : Real.cos τ < 1 := by
            rcases lt_or_eq_of_le hτ_mem.2 with hlt | rfl
            · rw [← Real.cos_zero]; exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hτ_pos.le, hτ_mem.2⟩ hτ_pos
            · rw [Real.cos_pi]; norm_num
          linarith
        · have hinvB := torusThickInv_leftInverse
            (θ := rotAngle2D ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 0) torusAntiE0)
            (φ := p_att.1.1.1)
            (v := rotAngle2D ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 1) torusAntiE0)
            (by rw [norm_rotAngle2D, norm_torusAntiE0])
            (mem_sphere_zero_iff_norm.mp p_att.2) (by rw [norm_rotAngle2D, norm_torusAntiE0])
          have hθ_eq : rotAngle2D ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 0) torusAntiE0 = rotAngle2D τ torusAntiE0 := by
            have h1 := congrArg torusThickInvTheta hz_eq
            simp only [Bool.false_eq_true, ↓reduceIte] at h1 hτ_eq
            change torusThickInvTheta (torusBasisBMap p_att) = torusThickInvTheta (torusThickMap θm.1 φm.1 vm.1) at h1
            unfold torusBasisBMap at h1
            rw [hinvB.1, hinv.1, hτ_eq] at h1; exact h1
          have h0 : -Real.cos 0 = -Real.cos τ := by
            have := congrArg (fun v : Euc 2 => v 0) hθ_eq
            simpa [p_att, rotAngle2D_torusAntiE0] using this
          rw [Real.cos_zero] at h0
          have hτ_pos : 0 < τ := lt_of_lt_of_le hτlo0 hτ_mem.1
          have hlt1 : Real.cos τ < 1 := by
            rcases lt_or_eq_of_le hτ_mem.2 with hlt | rfl
            · rw [← Real.cos_zero]; exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hτ_pos.le, hτ_mem.2⟩ hτ_pos
            · rw [Real.cos_pi]; norm_num
          linarith
        · have hinvB := torusThickInv_leftInverse
            (θ := rotAngle2D ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 0) torusAntiE0)
            (φ := p_att.1.1.1)
            (v := rotAngle2D ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 1) torusAntiE0)
            (by rw [norm_rotAngle2D, norm_torusAntiE0])
            (mem_sphere_zero_iff_norm.mp p_att.2) (by rw [norm_rotAngle2D, norm_torusAntiE0])
          have hθ_eq : rotAngle2D ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 0) torusAntiE0 = rotAngle2D α torusBaseE0 := by
            have h1 := congrArg torusThickInvTheta hz_eq
            simp only [↓reduceIte] at h1 hα_eq
            change torusThickInvTheta (torusBasisBMap p_att) = torusThickInvTheta (torusThickMap θm.1 φm.1 vm.1) at h1
            unfold torusBasisBMap at h1
            rw [hinvB.1, hinv.1, hα_eq] at h1; exact h1
          have h0 : -Real.cos 0 = Real.cos α := by
            have := congrArg (fun v : Euc 2 => v 0) hθ_eq
            simpa [p_att, rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0] using this
          have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα_mem.1], by linarith [hα_mem.2]⟩
          rw [Real.cos_zero] at h0; linarith
    rcases hmem with (hShObs | hy1) | hy2
    · rcases hShObs with ((((((((((hK | hOwnCol) | hForCol) | hForS1) | hOthTor) | hRetB) | hLocFill) | hM1) | hCr) | hThinB) | hGC)
      · exact Set.disjoint_left.mp ((S1.t t.1).htor_K t.2.1) ⟨z, hz_mod, rfl⟩ hK
      · exact Set.disjoint_left.mp (S1.torus_own_collar t.1 t.2.1) ⟨z, hz_mod, rfl⟩ hOwnCol
      · rcases mem_iUnion.mp hForCol with ⟨⟨l, hlt⟩, hl⟩
        exact Set.disjoint_left.mp (S1.torus_foreign_collar t.1 l hlt.symm t.2.1) ⟨z, hz_mod, rfl⟩ hl
      · rcases mem_iUnion.mp hForS1 with ⟨⟨l, hlt⟩, hl⟩
        exact Set.disjoint_left.mp (S1.stage1_pw hlt.symm)
          (by change _ ∈ (S1.T t.1).stage.toThickened.thickening; rw [S1.stage1_thickening_eq t.1]
              exact Or.inr (mem_iUnion.mpr ⟨t.2.1, z, hz_mod, rfl⟩)) hl
      · rcases mem_iUnion.mp hOthTor with ⟨⟨j', hj'⟩, hj'm⟩
        exact Set.disjoint_left.mp ((S1.t t.1).htor_pw hj'.symm) ⟨z, hz_mod, rfl⟩ hj'm
      · have hmem_inter : (S1.t t.1).torusMap t.2.1 z ∈
            (S1.B.swarmRetainedBase S1.ρ t.1) ∩ ((S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D) :=
          ⟨hRetB, z, hz_mod, rfl⟩
        dsimp only [P1ASeparatedBaseFamilies_piece_v5.swarmRetainedBase] at hmem_inter
        rw [(S1.t t.1).hbase_inter_torus t.2.1] at hmem_inter
        rcases hmem_inter with ⟨_, ⟨p, hp, rfl⟩, hpEq⟩
        let u_seam : BoundaryS1 :=
          ⟨((S1.δ t.1).1 t.2.1)⁻¹ • ((p.1 : Euc 2) - (S1.C t.1).u t.2.1),
           mem_sphere_zero_iff_norm.mpr (by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ((S1.δ t.1).2 t.2.1).1.le), hp,
              inv_mul_cancel₀ ((S1.δ t.1).2 t.2.1).1.ne'])⟩
        let p_seam : attachingRegion :=
          ⟨(⟨u_seam.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp u_seam.2).le⟩, p.2), u_seam.2⟩
        have hseam := (S1.t t.1).hseam_glue t.2.1 p_seam
        have hu_rec : (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • u_seam.1 = p.1.1 := by
          dsimp only [u_seam]
          rw [smul_smul, mul_inv_cancel₀ ((S1.δ t.1).2 t.2.1).1.ne', one_smul, add_sub_cancel]
        have hp_eq' : (S1.B.base t.1).F (S1.ρ t.1) (handleToEuc4 p) = (S1.t t.1).torusMap t.2.1
            (torusThickMap ((S1.t t.1).seamParam t.2.1 u_seam).1.1.1
              ((S1.t t.1).seamParam t.2.1 u_seam).1.2.1 p.2.1) := by
          convert hseam using 2; exact congrArg handleToEuc4 (Prod.ext (Subtype.ext hu_rec.symm) rfl)
        rw [hp_eq'] at hpEq
        have hz_seam := (S1.t t.1).htor_inj t.2.1
          (by
            refine ⟨(((S1.t t.1).seamParam t.2.1 u_seam).1, p.2), ⟨?_, trivial⟩, rfl⟩
            exact le_of_eq ((S1.t t.1).seamParam t.2.1 u_seam).2.symm) hz_mod hpEq
        have hinv_s := torusThickInv_leftInverse
          (mem_sphere_zero_iff_norm.mp ((S1.t t.1).seamParam t.2.1 u_seam).1.1.2)
          (mem_sphere_zero_iff_norm.mp ((S1.t t.1).seamParam t.2.1 u_seam).1.2.2)
          (mem_closedBall_zero_iff.mp p.2.2)
        rw [← hz_seam, hinv_s.1, hinv_s.2.1] at hQ_ge
        have hseam_val : ‖(((S1.t t.1).seamParam t.2.1 u_seam).1.1 : Euc 2) - torusBaseE0‖ ^ 2 +
            ‖(((S1.t t.1).seamParam t.2.1 u_seam).1.2 : Euc 2) - torusBaseE0‖ ^ 2 = 1 / 16 :=
          ((S1.t t.1).seamParam t.2.1 u_seam).2
        linarith
      · exact Set.disjoint_left.mp (s2b_stage1ParTorus_clear_localFillGrope S1 t.2.2) ⟨z, hz_mod, rfl⟩ hLocFill
      · rcases mem_iUnion.mp hM1 with ⟨m, hm⟩
        exact Set.disjoint_left.mp (sep.hM1_clear_stage1Tor m t.1 t.2.1) ⟨z, hz_mod, rfl⟩ hm
      · exact Set.disjoint_left.mp (s2b_stage1ParTorus_clear_crescent Qv hLift hCorner_pw hCr_sub hClear t.2.2)
          ⟨z, hz_mod, rfl⟩ hCr
      · exact Set.disjoint_left.mp (hρB_disj t.1 t.2.1 t.2.2) ⟨z, hz_mod, rfl⟩ hThinB
      · rcases mem_iUnion.mp hGC with ⟨x, hx⟩
        by_cases hx1 : x = y_self
        · subst hx1; rw [ite_eq_left rfl] at hx; exact hnot_G isB (Set.image_subset_range _ _ hx)
        · by_cases hx2 : x = y_opp
          · subst hx2; rw [ite_eq_right hx1, ite_eq_left rfl] at hx; exact hnot_G (!isB) (Set.image_subset_range _ _ hx)
          · rw [ite_eq_right hx1, ite_eq_right hx2] at hx
            rcases hx with ⟨u, huEq⟩
            by_cases hu1 : ‖(u : Euc 2)‖ < 1
            · exact G.open_disj x u (mem_ball_zero_iff.mpr hu1)
                (Or.inl (Or.inl (mem_iUnion.mpr ⟨t.1, by rw [S1.stage1_thickening_eq t.1]; exact Or.inr (mem_iUnion.mpr ⟨t.2.1, z, hz_mod, huEq.symm⟩)⟩)))
            · have hu_eq1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu1)
              let p_att : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu_eq1⟩
              have hbd : (G.C x).disc.core u = (s2bParBdry x).map p_att := (G.C x).disc.agrees_boundary p_att
              rw [hbd] at huEq
              have ht_ne : s2bParBranchTorusIdx x ≠ t := fun hEq_t => by
                have := s2b_eq_branchOfTor_of_torusIdx hEq_t
                cases hb : x.2.1.isRight <;> rw [hb] at this
                · cases isB
                  · exact hx1 this
                  · exact hx2 this
                · cases isB
                  · exact hx2 this
                  · exact hx1 this
              have hmem_x : (s2bParBdry x).map p_att ∈ (S1.t x.1).torusMap (s2bParBranchTorusIdx x).2.1 '' modelPuncturedTorus4D := by
                rcases x with ⟨kx, ⟨jx | jx, hjx⟩⟩
                · have hbp := (S1.stage1_basis_props kx).2.2.1 (jx.cast (sep.hG_eq kx)) p_att
                  have hcast : (jx.cast (sep.hG_eq kx)).cast (S1.stage1_basis_props kx).1.symm = jx := by ext; rfl
                  rw [hcast] at hbp
                  exact ⟨torusBasisAMap p_att, s2bCollarOutPt_mem_model false p_att, hbp.symm⟩
                · have hbp := (S1.stage1_basis_props kx).2.2.2 (jx.cast (sep.hG_eq kx)) p_att
                  have hcast : (jx.cast (sep.hG_eq kx)).cast (S1.stage1_basis_props kx).1.symm = jx := by ext; rfl
                  rw [hcast] at hbp
                  exact ⟨torusBasisBMap p_att, s2bCollarOutPt_mem_model true p_att, hbp.symm⟩
              by_cases hkx : x.1 = t.1
              · rcases x with ⟨kx, ⟨jx, hjx⟩⟩; dsimp only at hkx; subst hkx
                have hjne : (s2bParBranchTorusIdx ⟨t.1, ⟨jx, hjx⟩⟩).2.1 ≠ t.2.1 := fun h =>
                  ht_ne (Sigma.ext rfl (heq_of_eq (Subtype.ext h)))
                exact Set.disjoint_left.mp ((S1.t t.1).htor_pw hjne) hmem_x ⟨z, hz_mod, huEq.symm⟩
              · exact Set.disjoint_left.mp (S1.stage1_pw hkx)
                  (by change _ ∈ (S1.T x.1).stage.toThickened.thickening; rw [S1.stage1_thickening_eq x.1]
                      exact Or.inr (mem_iUnion.mpr ⟨_, hmem_x⟩))
                  (by change _ ∈ (S1.T t.1).stage.toThickened.thickening; rw [S1.stage1_thickening_eq t.1]
                      exact Or.inr (mem_iUnion.mpr ⟨t.2.1, z, hz_mod, huEq.symm⟩))
    · exact hnot_G isB hy1
    · exact hnot_G (!isB) hy2
  let U_sl : Set Euc4 := V.V_inj t ∩ ((S1.t t.1).torusMap t.2.1 ⁻¹' Obs_slᶜ)
  have hUsl_open : IsOpen U_sl :=
    (((S1.t t.1).htor_cd t.2.1).continuousOn.mono (V.hVinj_dom t)).isOpen_inter_preimage
      (V.hVinj_open t) hObssl_cl.isOpen_compl
  have hSlide_sub : extra05E_04C2A_slideArcCompact isB τ_lo ⊆ U_sl := fun z hz =>
    ⟨V.hMod_Vinj t hz.1, Set.disjoint_left.mp hSlide_disj ⟨z, hz, rfl⟩⟩
  obtain ⟨δ, hδ0, hδ⟩ :=
    (extra05E_04C2A_slideArcCompact_isCompact isB).exists_thickening_subset_open hUsl_open hSlide_sub
  refine ⟨δ, hδ0, fun {θ φ u_v r_v} hθ hφ huv hτ hα hQ hr1 hr2 => ?_⟩
  have hz0_mem : torusThickMap θ φ u_v ∈ extra05E_04C2A_slideArcCompact isB τ_lo := by
    have hinv := torusThickInv_leftInverse hθ hφ huv.le
    refine ⟨⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθ⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφ⟩),
      ⟨u_v, mem_closedBall_zero_iff.mpr huv.le⟩), ⟨by
        change (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2
        norm_num at hQ; linarith, trivial⟩, rfl⟩,
      by rw [hinv.1, hinv.2.1]; exact hτ, by rw [hinv.1, hinv.2.1]; exact hα, by rw [hinv.1, hinv.2.1]; exact hQ⟩
  have hdist : dist (torusThickMap θ φ (r_v • u_v)) (torusThickMap θ φ u_v) < δ := by
    rw [dist_eq_norm]
    have hsub : torusThickMap θ φ (r_v • u_v) - torusThickMap θ φ u_v =
        euc2ProdToEuc4 ((((1 / 4 : ℝ) * (r_v - 1) * u_v 0) • θ), (((1 / 4 : ℝ) * (r_v - 1) * u_v 1) • φ)) := by
      ext i; fin_cases i <;> simp [torusThickMap, euc2ProdToEuc4] <;> ring
    rw [hsub]
    have hsq : ‖euc2ProdToEuc4 ((((1 / 4 : ℝ) * (r_v - 1) * u_v 0) • θ), (((1 / 4 : ℝ) * (r_v - 1) * u_v 1) • φ))‖ ^ 2 =
        ((1 / 4 : ℝ) * (r_v - 1)) ^ 2 := by
      have h1 : ‖(((1 / 4 : ℝ) * (r_v - 1) * u_v 0) • θ)‖ ^ 2 = ((1 / 4 : ℝ) * (r_v - 1)) ^ 2 * (u_v 0) ^ 2 := by
        rw [norm_smul, hθ, mul_one, Real.norm_eq_abs, mul_pow, sq_abs]; ring
      have h2 : ‖(((1 / 4 : ℝ) * (r_v - 1) * u_v 1) • φ)‖ ^ 2 = ((1 / 4 : ℝ) * (r_v - 1)) ^ 2 * (u_v 1) ^ 2 := by
        rw [norm_smul, hφ, mul_one, Real.norm_eq_abs, mul_pow, sq_abs]; ring
      have hu2 : (u_v 0) ^ 2 + (u_v 1) ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq u_v; rw [Fin.sum_univ_two, huv] at this; simpa [Real.norm_eq_abs] using this.symm
      have hsp : ‖euc2ProdToEuc4 ((((1 / 4 : ℝ) * (r_v - 1) * u_v 0) • θ), (((1 / 4 : ℝ) * (r_v - 1) * u_v 1) • φ))‖ ^ 2 =
          ‖(((1 / 4 : ℝ) * (r_v - 1) * u_v 0) • θ)‖ ^ 2 + ‖(((1 / 4 : ℝ) * (r_v - 1) * u_v 1) • φ)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]; simp [euc2ProdToEuc4, Real.norm_eq_abs]; ring
      rw [hsp, h1, h2]; nlinarith
    have hnm : ‖euc2ProdToEuc4 ((((1 / 4 : ℝ) * (r_v - 1) * u_v 0) • θ), (((1 / 4 : ℝ) * (r_v - 1) * u_v 1) • φ))‖ =
        (1 / 4 : ℝ) * (r_v - 1) := by
      nlinarith [norm_nonneg (euc2ProdToEuc4 ((((1 / 4 : ℝ) * (r_v - 1) * u_v 0) • θ), (((1 / 4 : ℝ) * (r_v - 1) * u_v 1) • φ)))]
    rw [hnm]; linarith
  exact hδ (Metric.mem_thickening_iff.mpr ⟨_, hz0_mem, hdist⟩)

omit [SecondCountableTopology M] in
/-- Helper 3: Two-step `childA_exists_collar_entry` wrapper guaranteeing BOTH `c_Lam ≤ 1 - r_near`
AND `C^0`/`C^1` proximity `< min (min (c_Lam / 4096) ((1 - r_near) / 4096)) (τ_lo / 4)` on `p_flat`. -/
private lemma extra05E_04C2A_exists_childA_entry_data
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    {r_near τ_lo : ℝ} (hrn0 : 3 / 4 ≤ r_near) (hrn1 : r_near < 1) (hτlo0 : 0 < τ_lo) :
    let r_lo_in : ℝ := 1 - (1 - r_near) / 64
    ∃ (δ_entry c_Lam : ℝ),
      0 < δ_entry ∧ δ_entry < 1 / 8 ∧ 0 < c_Lam ∧ c_Lam ≤ 1 / 2 ∧ c_Lam ≤ 1 - r_near ∧
      let η_c1 : ℝ := min (min (c_Lam / 4096) ((1 - r_near) / 4096)) (τ_lo / 4)
      ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ},
        S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
        |τ| ≤ 1 / 32 → |φ| ≤ 1 / 64 → |s| ≤ 1 / 64 →
        ε_s + 3 * ε_t0 < δ_entry →
        ∀ (sgn : Bool),
          let E := childA_entryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam
          let K_ent : Set Euc4 :=
            {z : Euc4 | 29 / 32 ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1}
          (∃ U_ent : Set Euc4, IsOpen U_ent ∧ K_ent ⊆ U_ent ∧ ContDiffOn ℝ ∞ E U_ent) ∧
          (∀ p : attachingRegion,
            C_opp.disc.extMap (E (handleToEuc4 p.1)) =
              G (s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap p))) ∧
          (∀ z ∈ K_ent, Function.Bijective (fderiv ℝ E z)) ∧
          (∀ z ∈ K_ent,
            E z ∈ tr.W_col ∧
            r_lo_in < ‖euc4FstCLM (E z)‖ ∧ ‖euc4FstCLM (E z)‖ < 1 ∧ ‖euc4SndCLM (E z)‖ < 15 / 16) ∧
          (∀ z ∈ K_ent, ‖euc4FstCLM z‖ < 1 →
            tr.H (E z) ∉ s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D) ∧
          (∀ z ∈ K_ent, ‖euc4FstCLM z‖ ≤ 15 / 16 →
            let p_flat := childA_flatCollarMap tr τ φ s (ε_s + 3 * ε_t0) ε_t1 sgn z
            E z = euc2ProdToEuc4 (childA_lam c_Lam ‖euc4FstCLM z‖ • euc4FstCLM p_flat, euc4SndCLM p_flat) ∧
            ‖p_flat - euc2ProdToEuc4 (rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)),
              childA_wIn τ s ε_t1 sgn (euc4SndCLM z))‖ < η_c1 ∧
            ‖fderiv ℝ (fun q =>
              tr.H_inv (s2bCollarOutPt (!isB) (‖euc4FstCLM q‖⁻¹ • euc4FstCLM q) (euc4SndCLM q) (ε_s + 3 * ε_t0)) -
                euc2ProdToEuc4 (‖euc4FstCLM q‖⁻¹ • euc4FstCLM q, euc4SndCLM q))
              (euc2ProdToEuc4 (rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)),
                childA_wIn τ s ε_t1 sgn (euc4SndCLM z)))‖ < η_c1) := by
  intro r_lo_in
  have hrlo0 : 1 / 2 ≤ r_lo_in := by dsimp only [r_lo_in]; linarith
  have hrlo1 : r_lo_in < 1 := by dsimp only [r_lo_in]; linarith
  have hη1_pos : (0 : ℝ) < (1 - r_near) / 256 := by linarith
  obtain ⟨δ_1, c_Lam, hδ1_0, hδ1_8, hcLam0, hcLam_le, hSpec1⟩ :=
    childA_exists_collar_entry tr hrlo0 hrlo1 hη1_pos
  have hcLam_gap : c_Lam ≤ 1 - r_near := by
    let ε_test : ℝ := min (1 / 64) (δ_1 / 2)
    have hε0 : 0 < ε_test := lt_min (by norm_num) (half_pos hδ1_0)
    have hε64 : ε_test ≤ 1 / 64 := min_le_left _ _
    have hp_test : S2BShellParams 0 0 0 ε_test (ε_test / 32) (ε_test / 32) :=
      { hεs0 := hε0, hεs_le := hε64, hεt0_pos := by linarith, hεt0_le := le_rfl,
        hεt1_le := by linarith, hτ_abs := by norm_num, hφ_abs := by norm_num, hs_abs := by norm_num }
    have hε3_lt : ε_test + 3 * (ε_test / 32) < δ_1 := by
      have hle : ε_test ≤ δ_1 / 2 := min_le_right _ _; linarith
    have hSp := hSpec1 hp_test (by norm_num) (by norm_num) (by norm_num) hε3_lt false
    let z_test : Euc4 := euc2ProdToEuc4 ((29 / 32 : ℝ) • torusBaseE0, 0)
    have hxf : euc4FstCLM z_test = (29 / 32 : ℝ) • torusBaseE0 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hxs : euc4SndCLM z_test = 0 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hxn : ‖euc4FstCLM z_test‖ = 29 / 32 := by
      rw [hxf, norm_smul, Real.norm_of_nonneg (by norm_num), norm_torusBaseE0, mul_one]
    have hz_ent : z_test ∈ {z : Euc4 | 29 / 32 ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1} :=
      ⟨by rw [hxn], by rw [hxn]; norm_num, by rw [hxs, norm_zero]; norm_num⟩
    have hgt := (hSp.2.2.2.1 z_test hz_ent).2.1
    obtain ⟨hEeq, hC0, _⟩ := hSp.2.2.2.2.2 z_test hz_ent (by rw [hxn]; norm_num)
    set p_flat := childA_flatCollarMap tr 0 0 0 (ε_test + 3 * (ε_test / 32)) (ε_test / 32) false z_test
    have hEfst : euc4FstCLM (childA_entryMap tr 0 0 0 ε_test (ε_test / 32) (ε_test / 32) false c_Lam z_test) =
        childA_lam c_Lam (29 / 32) • euc4FstCLM p_flat := by
      rw [hEeq, hxn]; change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hlam_eq : childA_lam c_Lam (29 / 32) = 1 - (3 / 64 : ℝ) * c_Lam := by
      rw [childA_lam_linear (by norm_num)]; ring
    have hlam_pos : 0 < 1 - (3 / 64 : ℝ) * c_Lam := by linarith
    have hpflat_lt : ‖euc4FstCLM p_flat‖ < 1 + (1 - r_near) / 256 := by
      set q0 := euc2ProdToEuc4 (rotAngle2D 0 (-(‖euc4FstCLM z_test‖⁻¹ • euc4FstCLM z_test)),
        childA_wIn 0 0 (ε_test / 32) false (euc4SndCLM z_test))
      have hq0_n : ‖euc4FstCLM q0‖ = 1 := by
        have h1 : euc4FstCLM q0 = rotAngle2D 0 (-(‖euc4FstCLM z_test‖⁻¹ • euc4FstCLM z_test)) := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [h1, norm_rotAngle2D, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hxn])),
          hxn, inv_mul_cancel₀ (by norm_num)]
      have hdiff_le : ‖euc4FstCLM p_flat - euc4FstCLM q0‖ ≤ ‖p_flat - q0‖ := by
        rw [← map_sub]; exact (euc4FstCLM.le_opNorm (p_flat - q0)).trans (by
          have hop : ‖euc4FstCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
            have hsq : ‖euc4FstCLM v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
              simp only [euc4FstCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
                euc4ToEuc2Prod, mkEuc2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
                Real.norm_eq_abs, sq_abs]
              nlinarith
            nlinarith [norm_nonneg (euc4FstCLM v), norm_nonneg v]
          nlinarith [norm_nonneg (p_flat - q0)])
      have htri : ‖euc4FstCLM p_flat‖ ≤ ‖euc4FstCLM q0‖ + ‖euc4FstCLM p_flat - euc4FstCLM q0‖ := by
        have := norm_add_le (euc4FstCLM q0) (euc4FstCLM p_flat - euc4FstCLM q0)
        simpa [add_sub_cancel] using this
      linarith
    rw [hEfst, hlam_eq, norm_smul, Real.norm_of_nonneg hlam_pos.le] at hgt
    have hmul : (1 - (3 / 64 : ℝ) * c_Lam) * ‖euc4FstCLM p_flat‖ < (1 - (3 / 64 : ℝ) * c_Lam) * (1 + (1 - r_near) / 256) :=
      mul_lt_mul_of_pos_left hpflat_lt hlam_pos
    dsimp only [r_lo_in] at hgt
    nlinarith
  let η_c1 : ℝ := min (min (c_Lam / 4096) ((1 - r_near) / 4096)) (τ_lo / 4)
  have hηc1_pos : 0 < η_c1 := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  obtain ⟨δ_2, _c_Lam2, hδ2_0, _hδ2_8, _hc2_0, _hc2_le, hSpec2⟩ :=
    childA_exists_collar_entry tr hrlo0 hrlo1 hηc1_pos
  refine ⟨min δ_1 δ_2, c_Lam, lt_min hδ1_0 hδ2_0, (min_le_left _ _).trans_lt hδ1_8,
    hcLam0, hcLam_le, hcLam_gap, ?_⟩
  intro _ τ φ s ε_s ε_t0 ε_t1 hp hτ hφ hs hε_lt sgn
  have h1 := hSpec1 hp hτ hφ hs (hε_lt.trans_le (min_le_left _ _)) sgn
  have h2 := hSpec2 hp hτ hφ hs (hε_lt.trans_le (min_le_right _ _)) sgn
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, fun z hz hr15 =>
    ⟨(h1.2.2.2.2.2 z hz hr15).1, (h2.2.2.2.2.2 z hz hr15).2.1, (h2.2.2.2.2.2 z hz hr15).2.2⟩⟩

/-- Sharp global shell plan extending `S2BGlobalShellPlan` with all sharp numerical bounds,
`r_bdy_clear` opposite-collar pullback, pre-verified `ChildA` collar-entry data (`Sub32V2_05A1`),
and `ChildB` meridian slide-arc clearance `ε_mer`. -/
structure Extra05EShellPlan
    {η η_cap η_pre2 η_sep η_pair : ControlRadius} (η_tor : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (V : S2BParTorusVoronoiData η_tor Qv hLift S1)
    (ρ_B : Qv.Q.S.κ → ℝ)
    (PO : Extra05EParOffsetChoice Qv hLift S1 sep G η_pair) where
  base : S2BGlobalShellPlan η_tor Qv hLift S1 sep G Sel V ρ_B
  -- Sharp numerical shell bounds for `ChildA` (`05E_05`) and `ChildB` (`05E_06`)
  hτ_close : ∀ p : S2BPuncIdx Sel,
    |base.τ_star p - base.τ_p p| < base.τ_min (Sel.partner p.1 p.2).1 / 4
  hτ_sep : ∀ p₁ p₂ : S2BPuncIdx Sel,
    (Sel.partner p₁.1 p₁.2).1 = (Sel.partner p₂.1 p₂.2).1 → p₁ ≠ p₂ →
    base.τ_min (Sel.partner p₁.1 p₁.2).1 ≤ |base.τ_p p₁ - base.τ_p p₂|
  hτ_le32 : ∀ p, |base.τ_star p| ≤ 1 / 32
  hφ_le64 : ∀ p, |base.φ_star p| ≤ 1 / 64
  hs_le64 : ∀ p, |base.s_star p| ≤ 1 / 64
  hεt1_le_τmin : ∀ p, base.ε_t1 p ≤ base.τ_min (Sel.partner p.1 p.2).1 / 8
  hεt0_le_eps8 : ∀ p, base.ε_t0 p ≤ base.ε_s p / 8
  hεt0_le_eps16 : ∀ p, base.ε_t0 p ≤ base.ε_s p / 16
  hεt0_le_eps32 : ∀ p, base.ε_t0 p ≤ base.ε_s p / 32
  hεs_gap : ∀ p₁ p₂ : S2BPuncIdx Sel,
    s2bParBranchTorusIdx (Sel.partner p₁.1 p₁.2).1 = s2bParBranchTorusIdx (Sel.partner p₂.1 p₂.2).1 →
    p₁ ≠ p₂ → 2 * base.ε_t0 p₁ + 2 * base.ε_t0 p₂ < |base.ε_s p₁ - base.ε_s p₂|
  hεs_gap3 : ∀ p₁ p₂ : S2BPuncIdx Sel,
    s2bParBranchTorusIdx (Sel.partner p₁.1 p₁.2).1 = s2bParBranchTorusIdx (Sel.partner p₂.1 p₂.2).1 →
    p₁ ≠ p₂ → 3 * base.ε_t0 p₁ + 3 * base.ε_t0 p₂ < |base.ε_s p₁ - base.ε_s p₂|
  hεs_gap4 : ∀ p₁ p₂ : S2BPuncIdx Sel,
    s2bParBranchTorusIdx (Sel.partner p₁.1 p₁.2).1 = s2bParBranchTorusIdx (Sel.partner p₂.1 p₂.2).1 →
    p₁ ≠ p₂ → 4 * base.ε_t0 p₁ + 4 * base.ε_t0 p₂ < |base.ε_s p₁ - base.ε_s p₂|
  hεs_sideA_gt_sideB : ∀ p_A p_B : S2BPuncIdx Sel,
    s2bParBranchTorusIdx (Sel.partner p_A.1 p_A.2).1 = s2bParBranchTorusIdx (Sel.partner p_B.1 p_B.2).1 →
    (Sel.partner p_A.1 p_A.2).1.2.1.isRight = false →
    (Sel.partner p_B.1 p_B.2).1.2.1.isRight = true →
    2 * base.ε_s p_B < base.ε_s p_A
  hShell_col_opp2 : ∀ p : S2BPuncIdx Sel,
    let y := (Sel.partner p.1 p.2).1
    base.ε_s p + 2 * base.ε_t0 p < base.δ_col_opp (s2bParBranchTorusIdx y) y.2.1.isRight
  hShell_col_opp3 : ∀ p : S2BPuncIdx Sel,
    let y := (Sel.partner p.1 p.2).1
    base.ε_s p + 3 * base.ε_t0 p < base.δ_col_opp (s2bParBranchTorusIdx y) y.2.1.isRight
  hShell_col_opp4 : ∀ p : S2BPuncIdx Sel,
    let y := (Sel.partner p.1 p.2).1
    base.ε_s p + 4 * base.ε_t0 p < base.δ_col_opp (s2bParBranchTorusIdx y) y.2.1.isRight
  -- Opposite-cap collar pullback strictly beyond `PO.r_bdy_clear l_y` and `τ_min/4`-close in `w_in`
  hCol_gt_bdyClear : ∀ t isB,
    let y_opp := s2bBranchOfTor sep.hG_eq t (!isB)
    let l_t := S1.parTorusLabel t.1 t.2.1 t.2.2
    ∀ {θ w_in : Euc 2} {δ_v : ℝ}, ‖θ‖ = 1 → ‖w_in‖ ≤ 1 → 0 < δ_v → δ_v < base.δ_col_opp t isB →
      PO.r_bdy_clear l_t < ‖euc4FstCLM ((base.tr y_opp).H_inv (s2bCollarOutPt (!isB) θ w_in δ_v))‖
  hCol_w_close : ∀ t isB,
    let y_self := s2bBranchOfTor sep.hG_eq t isB
    let y_opp := s2bBranchOfTor sep.hG_eq t (!isB)
    ∀ {θ w_in : Euc 2} {δ_v : ℝ}, ‖θ‖ = 1 → ‖w_in‖ ≤ 1 → 0 < δ_v → δ_v < base.δ_col_opp t isB →
      ‖euc4SndCLM ((base.tr y_opp).H_inv (s2bCollarOutPt (!isB) θ w_in δ_v)) - w_in‖ < base.τ_min y_self / 4
  -- Pre-verified `Sub32V2_05A1` collar-entry parameters indexed directly by `y : Idx` (zero casts!)
  r_near : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ
  hr_near_eq : ∀ y,
    let t := s2bParBranchTorusIdx y
    let l_t := S1.parTorusLabel t.1 t.2.1 t.2.2
    r_near y = max (max (G.r_col (s2bOppBranch y)) (3 / 4 : ℝ)) (PO.r_bdy_clear l_t)
  δ_entry : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ
  c_Lam : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ
  hδent_pos : ∀ y, 0 < δ_entry y
  hδent_lt8 : ∀ y, δ_entry y < 1 / 8
  hcLam_pos : ∀ y, 0 < c_Lam y
  hcLam_le_half : ∀ y, c_Lam y ≤ 1 / 2
  hcLam_le_gap : ∀ y, c_Lam y ≤ 1 - r_near y
  hShell_lt_entry : ∀ p : S2BPuncIdx Sel,
    base.ε_s p + 3 * base.ε_t0 p < δ_entry (Sel.partner p.1 p.2).1
  hEntry_spec : ∀ (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
      {τ φ s ε_s ε_t0 ε_t1 : ℝ},
    let t := s2bParBranchTorusIdx y
    let tr_opp := extra05E_oppTr base.tr y
    let r_lo_in : ℝ := 1 - (1 - r_near y) / 64
    let η_c1 : ℝ := min (min (c_Lam y / 4096) ((1 - r_near y) / 4096)) (base.τ_min y / 4)
    S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
    |τ| ≤ 1 / 32 → |φ| ≤ 1 / 64 → |s| ≤ 1 / 64 →
    ε_s + 3 * ε_t0 < δ_entry y →
    ∀ (sgn : Bool),
      let E := childA_entryMap tr_opp τ φ s ε_s ε_t0 ε_t1 sgn (c_Lam y)
      let K_ent : Set Euc4 :=
        {z : Euc4 | 29 / 32 ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1}
      (∃ U_ent : Set Euc4, IsOpen U_ent ∧ K_ent ⊆ U_ent ∧ ContDiffOn ℝ ∞ E U_ent) ∧
      (∀ p : attachingRegion,
        (G.C (s2bOppBranch y)).disc.extMap (E (handleToEuc4 p.1)) =
          (S1.t t.1).torusMap t.2.1 (s2bShellPinched y.2.1.isRight τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap p))) ∧
      (∀ z ∈ K_ent, Function.Bijective (fderiv ℝ E z)) ∧
      (∀ z ∈ K_ent,
        E z ∈ tr_opp.W_col ∧
        r_lo_in < ‖euc4FstCLM (E z)‖ ∧ ‖euc4FstCLM (E z)‖ < 1 ∧ ‖euc4SndCLM (E z)‖ < 15 / 16) ∧
      (∀ z ∈ K_ent, ‖euc4FstCLM z‖ < 1 →
        tr_opp.H (E z) ∉ s2bShellPinched y.2.1.isRight τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D) ∧
      (∀ z ∈ K_ent, ‖euc4FstCLM z‖ ≤ 15 / 16 →
        let p_flat := childA_flatCollarMap tr_opp τ φ s (ε_s + 3 * ε_t0) ε_t1 sgn z
        E z = euc2ProdToEuc4 (childA_lam (c_Lam y) ‖euc4FstCLM z‖ • euc4FstCLM p_flat, euc4SndCLM p_flat) ∧
        ‖p_flat - euc2ProdToEuc4 (rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)),
          childA_wIn τ s ε_t1 sgn (euc4SndCLM z))‖ < η_c1 ∧
        ‖fderiv ℝ (fun q =>
          tr_opp.H_inv (s2bCollarOutPt (!y.2.1.isRight) (‖euc4FstCLM q‖⁻¹ • euc4FstCLM q) (euc4SndCLM q) (ε_s + 3 * ε_t0)) -
            euc2ProdToEuc4 (‖euc4FstCLM q‖⁻¹ • euc4FstCLM q, euc4SndCLM q))
          (euc2ProdToEuc4 (rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)),
            childA_wIn τ s ε_t1 sgn (euc4SndCLM z)))‖ < η_c1)
  -- `ChildA` shell-exit threshold: `(1 + δ_v)` with `δ_v ≤ ε_s + 4 ε_t0` clears `s2bShellObs ∪ G.C y_self`
  hExit_disj_obs : ∀ (p : S2BPuncIdx Sel) {θ w_in : Euc 2} {δ_v : ℝ},
    let y := (Sel.partner p.1 p.2).1
    let t := s2bParBranchTorusIdx y
    ‖θ‖ = 1 → ‖w_in‖ ≤ 1 → 0 < δ_v → δ_v ≤ base.ε_s p + 4 * base.ε_t0 p →
    let q := s2bCollarOutPt (!y.2.1.isRight) θ w_in δ_v
    q ∈ V.V_inj t ∧
    (S1.t t.1).torusMap t.2.1 q ∉
      (s2bShellObs Qv hLift S1 sep G ρ_B base.r_far_cap base.r_opp_cap t y.2.1.isRight ∪
        Set.range (G.C y).disc.core)
  -- `ChildB` meridian slide-arc margin `ε_mer t ∈ (0, ε_min_tor t / 2)`
  ε_mer : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ
  hεmer_pos : ∀ t, 0 < ε_mer t
  hεmer_lt : ∀ t, ε_mer t < base.ε_min_tor t / 2
  hSlide_clear : ∀ (t : SwarmV5.SwarmStage1ParPunctureIdx S1) (isB : Bool)
      {θ φ u_v : Euc 2} {r_v : ℝ},
    ‖θ‖ = 1 → ‖φ‖ = 1 → ‖u_v‖ = 1 →
    (∃ τ ∈ Set.Icc (base.τ_min (s2bBranchOfTor sep.hG_eq t isB) / 2) Real.pi,
      (if isB then φ else θ) = rotAngle2D τ torusAntiE0) →
    (∃ α ∈ Set.Icc (-(3 / 16 : ℝ)) (3 / 16),
      (if isB then θ else φ) = rotAngle2D α torusBaseE0) →
    (5 / 16 : ℝ) ^ 2 ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 →
    1 < r_v → r_v ≤ 1 + (if _ : {p : S2BPuncIdx Sel | s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t}.Nonempty
      then max (ε_mer t) (sSup ((fun p => base.ε_s p) '' {p : S2BPuncIdx Sel | s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t}))
      else ε_mer t) →
    let z := torusThickMap θ φ (r_v • u_v)
    z ∈ V.V_inj t ∧
    (S1.t t.1).torusMap t.2.1 z ∉
      (s2bShellObs Qv hLift S1 sep G ρ_B base.r_far_cap base.r_opp_cap t isB ∪
        Set.range (G.C (s2bBranchOfTor sep.hG_eq t isB)).disc.core ∪
        Set.range (G.C (s2bBranchOfTor sep.hG_eq t (!isB))).disc.core)

set_option maxHeartbeats 800000 in
/-- **Unconditional Free-Radius Existence of `Extra05EShellPlan` (`extra05E_04C2A_exists_shellPlan`)**:
Mirroring `S2B_04B2B.s2b_exists_globalShellPlan` at completely free radii `{η η_cap η_pre2 η_sep η_pair η_tor}`
(zero `whnf` unfolding of `stage4TwoRoundEta_v4`), additionally exports the sharp shell bounds,
`PO.r_bdy_clear` opposite-collar pullback, pre-verified `Sub32V2_05A1` collar-entry data,
`ChildA` exit clearance, and `ChildB` slide-arc clearance. -/
theorem extra05E_04C2A_exists_shellPlan
    {η η_cap η_pre2 η_sep η_pair η_tor : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise (Disjoint on fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall))
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (V : S2BParTorusVoronoiData η_tor Qv hLift S1)
    {ρ_B : Qv.Q.S.κ → ℝ} (hρB_cl : IsClosed (s2bThinCapBdyB Qv ρ_B))
    (hρB_disj : ∀ k j, S1.isParTorus k j →
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (s2bThinCapBdyB Qv ρ_B))
    (PO : Extra05EParOffsetChoice Qv hLift S1 sep G η_pair) :
    Nonempty (Extra05EShellPlan η_tor Qv hLift S1 sep G Sel V ρ_B PO) := by
  classical
  let Idx := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  let TorIdx := SwarmV5.SwarmStage1ParPunctureIdx S1
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  -- Stage A: identical to `S2B_04B2B.s2b_exists_globalShellPlan` (free-radius!)
  have htr_ex (y : Idx) := extra05E_04C2A_exists_parBranch_collarTransition G V y
  let tr : ∀ y : Idx, S2BCollarTransition ((S1.t y.1).torusMap (s2bParBranchTorusIdx y).2.1)
      (V.V_inj (s2bParBranchTorusIdx y)) (G.C y) y.2.1.isRight :=
    fun y => Classical.choice (htr_ex y)
  let inPuncFin (y : Idx) : Finset (S2BPuncIdx Sel) := (s2b_inPunc_finite Sel y).toFinset
  let mY (y : Idx) : ℕ := (inPuncFin y).card
  let eY (y : Idx) : Fin (mY y) ≃ {p : S2BPuncIdx Sel // (Sel.partner p.1 p.2).1 = y} :=
    ((inPuncFin y).equivFin.symm).trans
      (Equiv.subtypeEquivRight fun _ => Set.Finite.mem_toFinset (s2b_inPunc_finite Sel y))
  let ptsY (y : Idx) : Finset ClosedD2 :=
    Sel.P y ∪ (inPuncFin y).image fun p => (Sel.partner p.1 p.2).2
  let maxNormY (y : Idx) : ℝ :=
    if hne : (ptsY y).Nonempty then (ptsY y).sup' hne (fun u => ‖(u : Euc 2)‖) else 0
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
  have hmax_lt1 (y : Idx) : max (1 / 2) (maxNormY y) < 1 :=
    max_lt (by norm_num) ((hmaxNorm_lt y).trans (G.hr_col y).2)
  have hrlo_ge (y : Idx) : 1 / 2 ≤ r_lo y := by dsimp only [r_lo]; linarith only [le_max_left (1 / 2 : ℝ) (maxNormY y), hmax_lt1 y]
  have hrlo_gt_max (y : Idx) : maxNormY y < r_lo y := by dsimp only [r_lo]; linarith only [le_max_right (1 / 2 : ℝ) (maxNormY y), hmax_lt1 y]
  have hrlo_lt1 (y : Idx) : r_lo y < 1 := by dsimp only [r_lo]; linarith only [hmax_lt1 y]
  have hrlo_lt_r1 (y : Idx) : r_lo y < r_1 y := by dsimp only [r_1]; linarith only [hrlo_lt1 y]
  have hr1_lt1 (y : Idx) : r_1 y < 1 := by dsimp only [r_1]; linarith only [hrlo_lt1 y]
  have hP_lt_rlo (y : Idx) : ∀ u ∈ Sel.P y, ‖(u : Euc 2)‖ < r_lo y := fun u hu =>
    (hnorm_le_max y (Finset.mem_union_left _ hu)).trans_lt (hrlo_gt_max y)
  have hPart_lt_rlo (p : S2BPuncIdx Sel) :
      ‖((Sel.partner p.1 p.2).2 : Euc 2)‖ < r_lo (Sel.partner p.1 p.2).1 := by
    set y := (Sel.partner p.1 p.2).1
    have hp_in : p ∈ inPuncFin y := (s2b_inPunc_finite Sel y).mem_toFinset.mpr rfl
    exact (hnorm_le_max y (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp_in, rfl⟩))).trans_lt (hrlo_gt_max y)
  let τ_min (y : Idx) : ℝ := 1 / (64 * ((mY y : ℝ) + 1))
  have hτmin (y : Idx) : 0 < τ_min y ∧ τ_min y ≤ 1 / 64 := by
    have hm_ge : (1 : ℝ) ≤ (mY y : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (mY y)]
    refine ⟨by dsimp only [τ_min]; positivity, ?_⟩
    dsimp only [τ_min]; rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 64)]; linarith only [hm_ge]
  let τ_fin (y : Idx) (i : Fin (mY y)) : ℝ := ((i.1 : ℝ) + 1) / (64 * ((mY y : ℝ) + 1))
  have hτfin_sep (y : Idx) (i j : Fin (mY y)) (hne : i ≠ j) : τ_min y ≤ |τ_fin y i - τ_fin y j| := by
    have hden : (0 : ℝ) < 64 * ((mY y : ℝ) + 1) := by positivity
    dsimp only [τ_min, τ_fin]
    have hdiff : ((i.1 : ℝ) + 1) / (64 * ((mY y : ℝ) + 1)) - ((j.1 : ℝ) + 1) / (64 * ((mY y : ℝ) + 1)) =
        ((i.1 : ℝ) - (j.1 : ℝ)) / (64 * ((mY y : ℝ) + 1)) := by ring
    rw [hdiff, abs_div, abs_of_pos hden, div_le_div_iff_of_pos_right hden]
    have hne_nat : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne_nat with hlt | hgt
    · have h1 : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have h1 : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  have hτfin_inj (y : Idx) : Function.Injective (τ_fin y) := fun i j hEq => by
    by_contra hne; have h := hτfin_sep y i j hne; rw [hEq, sub_self, abs_zero] at h; linarith [(hτmin y).1]
  have hτfin_mem (y : Idx) (i : Fin (mY y)) : τ_fin y i ∈ Set.Ioc (0 : ℝ) (1 / 64) := by
    have hden : (0 : ℝ) < 64 * ((mY y : ℝ) + 1) := by positivity
    have hi_le : (i.1 : ℝ) + 1 ≤ (mY y : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right i.2.le 1
    refine ⟨by dsimp only [τ_fin]; positivity, ?_⟩
    dsimp only [τ_fin]; rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 64)]; linarith only [hi_le]
  have hτfin_ge (y : Idx) (i : Fin (mY y)) : τ_min y ≤ τ_fin y i := by
    have hden : (0 : ℝ) < 64 * ((mY y : ℝ) + 1) := by positivity
    have hi_ge : (1 : ℝ) ≤ (i.1 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i.1]
    exact div_le_div_of_nonneg_right hi_ge hden.le
  have hStrip_ex (y : Idx) := s2b_exists_multi_ray_strips_2d
    (hrlo_ge y) (hrlo_lt_r1 y) (hr1_lt1 y)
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
  choose H_y ε_strip hH_cd hHinv_cd hH_out hH_lt hH_ray_fin hεstrip0 hεstrip_le hRay_pw_fin hRay_off_fin
    using hStrip_ex
  let idxY (p : S2BPuncIdx Sel) : Fin (mY (Sel.partner p.1 p.2).1) :=
    (eY (Sel.partner p.1 p.2).1).symm ⟨p, rfl⟩
  have hidxY_eq (p : S2BPuncIdx Sel) : (eY (Sel.partner p.1 p.2).1 (idxY p)).1 = p :=
    congrArg Subtype.val ((eY (Sel.partner p.1 p.2).1).apply_symm_apply ⟨p, rfl⟩)
  let τ_p (p : S2BPuncIdx Sel) : ℝ := τ_fin (Sel.partner p.1 p.2).1 (idxY p)
  have hτp_mem (p : S2BPuncIdx Sel) : τ_p p ∈ Set.Ioc (0 : ℝ) (1 / 64) := hτfin_mem _ _
  have hτp_ge (p : S2BPuncIdx Sel) : τ_min (Sel.partner p.1 p.2).1 ≤ τ_p p := hτfin_ge _ _
  have hτ_eq_any {p : S2BPuncIdx Sel} {y : Idx} (hy : (Sel.partner p.1 p.2).1 = y) :
      τ_p p = τ_fin y ((eY y).symm ⟨p, hy⟩) := by subst hy; rfl
  have hτp_sep (p₁ p₂ : S2BPuncIdx Sel) (hy : (Sel.partner p₁.1 p₁.2).1 = (Sel.partner p₂.1 p₂.2).1)
      (hne : p₁ ≠ p₂) : τ_min (Sel.partner p₁.1 p₁.2).1 ≤ |τ_p p₁ - τ_p p₂| := by
    set y := (Sel.partner p₁.1 p₁.2).1
    let i₁ : Fin (mY y) := (eY y).symm ⟨p₁, rfl⟩
    let i₂ : Fin (mY y) := (eY y).symm ⟨p₂, hy.symm⟩
    have hi_ne : i₁ ≠ i₂ := fun h => hne (by have h' := congrArg (fun k => (eY y k).1) h; simpa [i₁, i₂] using h')
    rw [hτ_eq_any rfl, hτ_eq_any hy.symm]; exact hτfin_sep y i₁ i₂ hi_ne
  have hH_ray (p : S2BPuncIdx Sel) :
      H_y (Sel.partner p.1 p.2).1 ((r_lo (Sel.partner p.1 p.2).1 / 2) • rotAngle2D (τ_p p) torusAntiE0) =
        (Sel.partner p.1 p.2).2.1 := by
    dsimp only [τ_p]; have h1 := hH_ray_fin (Sel.partner p.1 p.2).1 (idxY p); dsimp only at h1; rw [h1, hidxY_eq p]
  have hRay_pw : ∀ p₁ p₂ : S2BPuncIdx Sel,
      (Sel.partner p₁.1 p₁.2).1 = (Sel.partner p₂.1 p₂.2).1 → p₁ ≠ p₂ →
      let y := (Sel.partner p₁.1 p₁.2).1
      ∀ s₁ s₂ : Euc 2, -ε_strip y ≤ s₁ 0 → |s₁ 1| ≤ ε_strip y →
        -ε_strip y ≤ s₂ 0 → |s₂ 1| ≤ ε_strip y →
        s2bRayAffFun (r_lo y / 2) (rotAngle2D (τ_p p₁) torusAntiE0) s₁ ≠
        s2bRayAffFun (r_lo y / 2) (rotAngle2D (τ_p p₂) torusAntiE0) s₂ := by
    intro p₁ p₂ hy hne; set y := (Sel.partner p₁.1 p₁.2).1
    let i₁ : Fin (mY y) := (eY y).symm ⟨p₁, rfl⟩; let i₂ : Fin (mY y) := (eY y).symm ⟨p₂, hy.symm⟩
    have hi_ne : i₁ ≠ i₂ := fun h => hne (by have h' := congrArg (fun k => (eY y k).1) h; simpa [i₁, i₂] using h')
    rw [hτ_eq_any rfl, hτ_eq_any hy.symm]; exact hRay_pw_fin y i₁ i₂ hi_ne
  have hRay_off_P : ∀ p (s : Euc 2),
      let y := (Sel.partner p.1 p.2).1; -(ε_strip y) ≤ s 0 → |s 1| ≤ ε_strip y →
      H_y y (s2bRayAffFun (r_lo y / 2) (rotAngle2D (τ_p p) torusAntiE0) s) ∉
        (Subtype.val '' (Sel.P y : Set ClosedD2)) := fun p s hs0 hs1 =>
    hRay_off_fin (Sel.partner p.1 p.2).1 (idxY p) s hs0 hs1
  have hθp_n (p : S2BPuncIdx Sel) : ‖rotAngle2D (τ_p p) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hUnif_ex (p : S2BPuncIdx Sel) :=
    s2b_exists_cap_uniform_strip_params (G.C (Sel.partner p.1 p.2).1)
      (by linarith only [hrlo_ge (Sel.partner p.1 p.2).1] : 0 < r_lo (Sel.partner p.1 p.2).1 / 2)
      (by linarith only [hrlo_ge (Sel.partner p.1 p.2).1, hrlo_lt_r1 (Sel.partner p.1 p.2).1] :
        r_lo (Sel.partner p.1 p.2).1 / 2 < r_1 (Sel.partner p.1 p.2).1)
      (hr1_lt1 (Sel.partner p.1 p.2).1) (hεstrip0 (Sel.partner p.1 p.2).1)
      (hεstrip_le (Sel.partner p.1 p.2).1) (hθp_n p)
      (H_y (Sel.partner p.1 p.2).1) (hH_cd (Sel.partner p.1 p.2).1)
      (hHinv_cd (Sel.partner p.1 p.2).1) (hH_out (Sel.partner p.1 p.2).1)
      (hH_lt (Sel.partner p.1 p.2).1)
      (fun x₁ x₂ hx₁ hx₂ hEq => by
        set y := (Sel.partner p.1 p.2).1
        have hnotP : ∀ x : ClosedD2,
            (x.1 ∈ H_y y '' (s2bRayAffFun (r_lo y / 2) (rotAngle2D (τ_p p) torusAntiE0) ''
              {s : Euc 2 | s 0 ∈ Set.Icc (-(ε_strip y)) (1 - r_lo y / 2) ∧ |s 1| ≤ ε_strip y}) ∨
              r_1 y ≤ ‖x.1‖) → x ∉ Sel.P y := by
          intro x hx hmem
          rcases hx with ⟨_, ⟨s, hs, rfl⟩, hxEq⟩ | hr1x
          · exact hRay_off_P p s hs.1.1 hs.2 ⟨x, hmem, hxEq.symm⟩
          · linarith only [hP_lt_rlo y x hmem, hrlo_lt_r1 y, hr1x]
        by_contra hne; exact Sel.self_inj_off_P y x₁ x₂ (hnotP x₁ hx₁) (hnotP x₂ hx₂) hne hEq)
  choose R_Ψ ε_Ψ hRΨ0 hRΨ1 hεΨ0 hεΨ_le _hΨ_cd hUnif_hit using hUnif_ex
  have hStart_ex (p : S2BPuncIdx Sel) :=
    let y := (Sel.partner p.1 p.2).1
    let Φ_p : Euc 2 ≃ₜ Euc 2 := (s2bRayAff (r_lo y / 2) (hθp_n p)).trans (H_y y)
    let hU0 := hUnif_hit p (by linarith only [hr1_lt1 y] : r_1 y < (r_1 y + 1) / 2) (by linarith only [hr1_lt1 y])
    s2b_exists_start_transition_4d (G.C p.1) (G.C y) (Sel.partner_hit p.1 p.2)
      ((manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
        (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact Sel.partner_hit p.1 p.2)).mp
        (Sel.partner_transv p.1 p.2))
      Φ_p ((hH_cd y).comp (contDiff_s2bRayAffFun _ _)) ((contDiff_s2bRayAffInv _ _).comp (hHinv_cd y))
      (by
        change H_y y (s2bRayAffFun (r_lo y / 2) (rotAngle2D (τ_p p) torusAntiE0) 0) = _
        have h0 : (0 : Euc 2) = WithLp.toLp 2 ![(0 : ℝ), 0] := by ext i; fin_cases i <;> simp
        rw [h0, s2bRayAffFun_axis, add_zero]; exact hH_ray p)
      hU0.1
      (by
        refine ⟨by rw [map_zero, norm_zero]; exact hRΨ0 p, ⟨?_, ?_⟩, ?_⟩
        · rw [map_zero]; change -(ε_Ψ p) < 0; linarith only [hεΨ0 p]
        · rw [map_zero]; change (0 : ℝ) < ((r_1 y + 1) / 2 - r_lo y / 2) + ε_Ψ p
          linarith only [hrlo_ge y, hrlo_lt_r1 y, hr1_lt1 y, hεΨ0 p]
        · rw [map_zero]; simp [hεΨ0 p])
      hU0.2.1 hU0.2.2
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
    lt_min (lt_min (hrHs0 p) (hrHh0 p)) (by
      have h1 : ‖(p.2.1 : Euc 2)‖ < 1 := (Sel.P_lt_rcol p.1 p.2.1 p.2.2).trans (G.hr_col p.1).2; linarith only [h1])
  have hrH_le (p : S2BPuncIdx Sel) : r_H p ≤ 1 / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (hrHh_le p)
  have hrH_in (p : S2BPuncIdx Sel) : ‖(p.2.1 : Euc 2)‖ + r_H p / 2 < 1 := by
    have h1 : ‖(p.2.1 : Euc 2)‖ < 1 := (Sel.P_lt_rcol p.1 p.2.1 p.2.2).trans (G.hr_col p.1).2
    have h2 : r_H p ≤ (1 - ‖(p.2.1 : Euc 2)‖) / 2 := min_le_right _ _; linarith only [h1, h2]
  -- Stage B: Uniform far/opp/obstacle/collar/exit/slide thresholds
  have hFar_ex (p : S2BPuncIdx Sel) :=
    s2b_cap_core_disj_shell_far (V.hVinj_inj (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1))
      (tr (Sel.partner p.1 p.2).1) (hrH0 p)
  choose r_far_p δ_far_p _hrf_ge hrf_lt1 hδfar0 hFar_spec using hFar_ex
  have hOpp_ex_y (y : Idx) :
      ∃ r_opp : ℝ, 1 / 2 ≤ r_opp ∧ r_opp < 1 ∧
        ∀ (u : ClosedD2), r_opp ≤ ‖(u : Euc 2)‖ →
          ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ}, S2BShellParams τ φ s ε_s ε_t0 ε_t1 → ∀ (sgn : Bool),
            τ_min y / 2 ≤ τ → ε_t1 ≤ (τ_min y / 2) / 4 →
            (s2bShellPinched y.2.1.isRight τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D ⊆
              V.V_inj (s2bParBranchTorusIdx y)) →
            (G.C (s2bOppBranch y)).disc.core u ∉
              (S1.t (s2bParBranchTorusIdx y).1).torusMap (s2bParBranchTorusIdx y).2.1 ''
                (s2bShellPinched y.2.1.isRight τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D) := by
    rcases y with ⟨k, ⟨j | j, h⟩⟩
    · exact s2b_opp_cap_core_disj_shell (V.hVinj_inj _) (tr ⟨k, ⟨.inr j, h⟩⟩)
        (by linarith only [(hτmin ⟨k, ⟨.inl j, h⟩⟩).1]) (by linarith only [(hτmin ⟨k, ⟨.inl j, h⟩⟩).2])
    · exact s2b_opp_cap_core_disj_shell (V.hVinj_inj _) (tr ⟨k, ⟨.inl j, h⟩⟩)
        (by linarith only [(hτmin ⟨k, ⟨.inr j, h⟩⟩).1]) (by linarith only [(hτmin ⟨k, ⟨.inr j, h⟩⟩).2])
  have hOpp_ex (p : S2BPuncIdx Sel) := hOpp_ex_y (Sel.partner p.1 p.2).1
  choose r_opp_p _hro_ge hro_lt1 hOpp_spec using hOpp_ex
  have hrW_ex (y : Idx) : ∃ r_W : ℝ, 1 / 2 ≤ r_W ∧ r_W < 1 ∧
      ∀ u : ClosedD2, r_W ≤ ‖(u : Euc 2)‖ → euc2ProdToEuc4 (u.1, 0) ∈ (tr y).W_col := by
    obtain ⟨δ, hδ0, hδ⟩ := s2bAttachingCompact_isCompact.exists_thickening_subset_open (tr y).hW_open (tr y).hAtt_sub
    refine ⟨max (1 / 2) (1 - δ / 2), le_max_left _ _, max_lt (by norm_num) (by linarith only [hδ0]), fun u hu => ?_⟩
    have hu_pos : 0 < ‖(u : Euc 2)‖ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hu)
    have hu_le1 : ‖(u : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
    let θ : Euc 2 := ‖(u : Euc 2)‖⁻¹ • (u : Euc 2)
    have hθ : ‖θ‖ = 1 := by dsimp only [θ]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    apply hδ; refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (θ, 0),
      ⟨by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hθ],
       by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; norm_num⟩, ?_⟩
    rw [dist_eq_norm]
    have hsub : euc2ProdToEuc4 (u.1, 0) - euc2ProdToEuc4 (θ, 0) = euc2ProdToEuc4 ((‖(u : Euc 2)‖ - 1) • θ, 0) := by
      have hu_eq : (u : Euc 2) - θ = (‖(u : Euc 2)‖ - 1) • θ := by
        dsimp only [θ]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
      rw [← hu_eq]; ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4]
    rw [hsub]
    have hsq : ‖euc2ProdToEuc4 ((‖(u : Euc 2)‖ - 1) • θ, (0 : Euc 2))‖ ^ 2 = (1 - ‖(u : Euc 2)‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [euc2ProdToEuc4, mkEuc4, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
      have h1 : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq θ; rw [Fin.sum_univ_two, hθ] at this; simpa [Real.norm_eq_abs] using this.symm
      nlinarith only [h1]
    have hnm : ‖euc2ProdToEuc4 ((‖(u : Euc 2)‖ - 1) • θ, (0 : Euc 2))‖ = 1 - ‖(u : Euc 2)‖ := by
      nlinarith only [hsq, hu_le1, norm_nonneg (euc2ProdToEuc4 ((‖(u : Euc 2)‖ - 1) • θ, (0 : Euc 2)))]
    rw [hnm]; linarith only [(le_max_right _ _).trans hu, hδ0]
  choose r_W _hrW_ge hrW_lt1 hrW_mem using hrW_ex
  let r_far_cap (y : Idx) : ℝ :=
    if hne : (inPuncFin y).Nonempty then max (r_W y) ((inPuncFin y).sup' hne r_far_p) else r_W y
  have hrfar_lt (y : Idx) : r_far_cap y < 1 := by
    dsimp only [r_far_cap]; split_ifs with hne
    · exact max_lt (hrW_lt1 y) ((Finset.sup'_lt_iff hne).mpr fun p _ => hrf_lt1 p)
    · exact hrW_lt1 y
  have hrfar_W (y : Idx) (u : ClosedD2) (hu : r_far_cap y ≤ ‖(u : Euc 2)‖) :
      euc2ProdToEuc4 (u.1, 0) ∈ (tr y).W_col := by
    refine hrW_mem y u (le_trans ?_ hu); dsimp only [r_far_cap]; split_ifs <;> [exact le_max_left _ _; exact le_rfl]
  have hrfar_le (p : S2BPuncIdx Sel) : r_far_p p ≤ r_far_cap (Sel.partner p.1 p.2).1 := by
    set y := (Sel.partner p.1 p.2).1
    have hp : p ∈ inPuncFin y := (s2b_inPunc_finite Sel y).mem_toFinset.mpr rfl
    dsimp only [r_far_cap]; rw [dite_eq_left ⟨p, hp⟩]; exact (Finset.le_sup' r_far_p hp).trans (le_max_right _ _)
  let r_opp_cap (y : Idx) : ℝ :=
    if hne : (inPuncFin (s2bOppBranch y)).Nonempty then max (1 / 2) ((inPuncFin (s2bOppBranch y)).sup' hne r_opp_p) else 1 / 2
  have hropp_lt (y : Idx) : r_opp_cap y < 1 := by
    dsimp only [r_opp_cap]; split_ifs with hne
    · exact max_lt (by norm_num) ((Finset.sup'_lt_iff hne).mpr fun p _ => hro_lt1 p)
    · norm_num
  have hropp_le (p : S2BPuncIdx Sel) : r_opp_p p ≤ r_opp_cap (s2bOppBranch (Sel.partner p.1 p.2).1) := by
    set y := (Sel.partner p.1 p.2).1
    have hopp2 : s2bOppBranch (s2bOppBranch y) = y := by rcases y with ⟨k, ⟨j | j, h⟩⟩ <;> rfl
    have hp : p ∈ inPuncFin (s2bOppBranch (s2bOppBranch y)) := by
      rw [hopp2]; exact (s2b_inPunc_finite Sel y).mem_toFinset.mpr rfl
    dsimp only [r_opp_cap]; rw [dite_eq_left ⟨p, hp⟩]; exact (Finset.le_sup' r_opp_p hp).trans (le_max_right _ _)
  -- Stage B.2: Shell threshold `ε_th`, opposite collar pullback beyond `PO.r_bdy_clear`,
  -- pre-verified `Sub32V2_05A1` collar-entry data, exit & slide thresholds!
  have hTh_ex (t : TorIdx) (isB : Bool) :=
    s2b_stage1Shell_threshold P.continuous_r (R_target := η_tor)
      (V.hVinj_open t) (((S1.t t.1).htor_cd t.2.1).mono (V.hVinj_dom t))
      (fun z hz => (S1.t t.1).htor_bij t.2.1 z (V.hVinj_dom t hz))
      (V.hMod_Vinj t) ((V.hVinj_inj t).mono (V.hMod_Vinj t)) isB
      (s2b_isClosed_shellObs Qv hLift hFull S1 sep G hρB_cl r_far_cap r_opp_cap t isB)
      (s2b_torusAway_disj_shellObs Qv hLift hCorner_pw hCr_sub S1 hClear sep G hρB_disj hrfar_lt hropp_lt t isB)
      ((V.hUtor_small t).mono ((Set.image_mono (fun _ hz => hz.1)).trans (V.hUtor_sub t)))
  choose ε_th V_th hεth0 _hεth64 _hVth_open _hMod_Vth hVth_sub _hVth_inj hTh_spec using hTh_ex
  let r_near (y : Idx) : ℝ :=
    let t := s2bParBranchTorusIdx y
    max (max (G.r_col (s2bOppBranch y)) (3 / 4 : ℝ)) (PO.r_bdy_clear (S1.parTorusLabel t.1 t.2.1 t.2.2))
  have hrnear_ge (y : Idx) : 3 / 4 ≤ r_near y :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hrnear_lt1 (y : Idx) : r_near y < 1 :=
    max_lt (max_lt (G.hr_col _).2 (by norm_num)) (PO.hr_bdy_lt1 _)
  -- Opposite-cap collar pullback strictly beyond `r_near` and `τ_min / 4`-close in `w_in`!
  have hColOpp_ex (t : TorIdx) (isB : Bool) :
      let y_self := s2bBranchOfTor sep.hG_eq t isB
      let y_opp := s2bBranchOfTor sep.hG_eq t (!isB)
      let l_t := S1.parTorusLabel t.1 t.2.1 t.2.2
      ∃ δ_col : ℝ, 0 < δ_col ∧ δ_col < 1 / 2 ∧
        ∀ {θ w_in : Euc 2} {δ_v : ℝ}, ‖θ‖ = 1 → ‖w_in‖ ≤ 1 → 0 < δ_v → δ_v < δ_col →
          let q := s2bCollarOutPt (!isB) θ w_in δ_v
          q ∈ (tr y_opp).V_col ∧
          max (G.r_col y_opp) (3 / 4) < ‖euc4FstCLM ((tr y_opp).H_inv q)‖ ∧
          PO.r_bdy_clear l_t < ‖euc4FstCLM ((tr y_opp).H_inv q)‖ ∧
          ‖euc4FstCLM ((tr y_opp).H_inv q)‖ < 1 ∧
          ‖euc4FstCLM ((tr y_opp).H_inv q) - θ‖ < 1 / 16 ∧
          ‖euc4SndCLM ((tr y_opp).H_inv q) - w_in‖ < 1 / 16 ∧
          ‖euc4SndCLM ((tr y_opp).H_inv q) - w_in‖ < τ_min y_self / 4 := by
    intro y_self y_opp l_t
    let r_lo_col : ℝ := max (max (G.r_col y_opp) (3 / 4)) (PO.r_bdy_clear l_t)
    have hlo0 : 0 < r_lo_col := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans (le_max_left _ _))
    have hlo1 : r_lo_col < 1 := max_lt (max_lt (G.hr_col y_opp).2 (by norm_num)) (PO.hr_bdy_lt1 l_t)
    have hisB_eq : y_opp.2.1.isRight = !isB := s2bBranchOfTor_isRight sep.hG_eq t (!isB)
    let δ_w : ℝ := min (1 / 16) (τ_min y_self / 4)
    have hδw0 : 0 < δ_w := lt_min (by norm_num) (by linarith [(hτmin y_self).1])
    obtain ⟨δ, hδ0, hδ1, hspec⟩ := s2b_collar_pullback_into_open (tr y_opp) hlo0 hlo1 hδw0
    refine ⟨δ, hδ0, hδ1, fun hθ hw hdv0 hdv1 => ?_⟩
    have h := hspec hθ hw hdv0 hdv1
    simp only [hisB_eq] at h
    exact ⟨h.1, (le_max_left _ _).trans_lt h.2.1, (le_max_right _ _).trans_lt h.2.1, h.2.2.1,
      h.2.2.2.1.trans_le (min_le_left _ _), h.2.2.2.2.trans_le (min_le_left _ _),
      h.2.2.2.2.trans_le (min_le_right _ _)⟩
  choose δ_col_opp hδcol_opp_spec using hColOpp_ex
  -- Pre-verified `Sub32V2_05A1` collar-entry data via Helper 3 (zero casts!)
  have hEntry_ex (y : Idx) :=
    extra05E_04C2A_exists_childA_entry_data (extra05E_oppTr tr y) (hrnear_ge y) (hrnear_lt1 y) (hτmin y).1
  choose δ_entry c_Lam hδent_pos hδent_lt8 hcLam_pos hcLam_le_half hcLam_le_gap hEntry_spec using hEntry_ex
  -- `ChildA` exit clearance threshold `δ_exit t isB` via Helper 1!
  have hExit_ex (t : TorIdx) (isB : Bool) :=
    extra05E_04C2A_exists_exit_thresh Qv hLift hCorner_pw hFull hCr_sub S1 hClear sep G V
      hρB_cl hρB_disj hrfar_lt hropp_lt t isB
  choose δ_exit hδexit0 hδexit_spec using hExit_ex
  -- `ChildB` slide-arc clearance threshold `δ_slide t isB` via Helper 2!
  have hSlide_ex (t : TorIdx) (isB : Bool) :=
    extra05E_04C2A_exists_slide_thresh Qv hLift hCorner_pw hFull hCr_sub S1 hClear sep G V
      hρB_cl hρB_disj (r_far_cap := r_far_cap) (r_opp_cap := r_opp_cap) t isB
      (half_pos (hτmin (s2bBranchOfTor sep.hG_eq t isB)).1)
  choose δ_slide hδslide0 hδslide_spec using hSlide_ex
  -- Stage C: Per-torus sequential halving over finite `InTor t`, ordering Side A (`false`) BEFORE Side B (`true`)!
  let inTorFin (t : TorIdx) : Finset (S2BPuncIdx Sel) := (s2b_inTor_finite Sel t).toFinset
  let mTA (t : TorIdx) : ℕ := mY (s2bBranchOfTor sep.hG_eq t false)
  let mTB (t : TorIdx) : ℕ := mY (s2bBranchOfTor sep.hG_eq t true)
  let nT (t : TorIdx) : ℕ := mTA t + mTB t
  let eTorSum (t : TorIdx) :
      {p : S2BPuncIdx Sel // (Sel.partner p.1 p.2).1 = s2bBranchOfTor sep.hG_eq t false} ⊕
      {p : S2BPuncIdx Sel // (Sel.partner p.1 p.2).1 = s2bBranchOfTor sep.hG_eq t true} ≃
      {p : S2BPuncIdx Sel // s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t} :=
    { toFun := fun s => match s with
        | .inl ⟨p, hp⟩ => ⟨p, hp ▸ s2bParBranchTorusIdx_branchOfTor sep.hG_eq t false⟩
        | .inr ⟨p, hp⟩ => ⟨p, hp ▸ s2bParBranchTorusIdx_branchOfTor sep.hG_eq t true⟩
      invFun := fun ⟨p, hp⟩ =>
        if hR : (Sel.partner p.1 p.2).1.2.1.isRight then
          .inr ⟨p, (s2b_eq_branchOfTor_of_torusIdx hp).trans (by rw [hR])⟩
        else
          .inl ⟨p, (s2b_eq_branchOfTor_of_torusIdx hp).trans (by simp [hR])⟩
      left_inv := fun s => by
        rcases s with ⟨p, hp⟩ | ⟨p, hp⟩
        · have hR : (Sel.partner p.1 p.2).1.2.1.isRight = false := by
            rw [hp]; exact s2bBranchOfTor_isRight sep.hG_eq t false
          simp [hR]
        · have hR : (Sel.partner p.1 p.2).1.2.1.isRight = true := by
            rw [hp]; exact s2bBranchOfTor_isRight sep.hG_eq t true
          simp [hR]
      right_inv := fun ⟨p, hp⟩ => by
        dsimp only; split_ifs <;> rfl }
  let eT (t : TorIdx) : Fin (nT t) ≃ {p : S2BPuncIdx Sel // s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t} :=
    (finSumFinEquiv.symm.trans (Equiv.sumCongr (eY (s2bBranchOfTor sep.hG_eq t false))
      (eY (s2bBranchOfTor sep.hG_eq t true)))).trans (eTorSum t)
  let ε_base (t : TorIdx) : ℝ :=
    min (min (min (ε_th t false) (ε_th t true)) (min (δ_exit t false / 2) (δ_exit t true / 2)))
      (min (min (min ((δ_col_opp t false) / 2) ((δ_col_opp t true) / 2))
        (min (min (δ_slide t false / 2) (δ_slide t true / 2))
          (min (δ_entry (s2bBranchOfTor sep.hG_eq t false) / 2) (δ_entry (s2bBranchOfTor sep.hG_eq t true) / 2))))
        (if hne : (inTorFin t).Nonempty then (inTorFin t).inf' hne δ_far_p else 1))
  have hεbase0 (t : TorIdx) : 0 < ε_base t := by
    refine lt_min (lt_min (lt_min (hεth0 t false) (hεth0 t true)) (lt_min (half_pos (hδexit0 t false)) (half_pos (hδexit0 t true))))
      (lt_min (lt_min (lt_min (half_pos (hδcol_opp_spec t false).1) (half_pos (hδcol_opp_spec t true).1))
        (lt_min (lt_min (half_pos (hδslide0 t false)) (half_pos (hδslide0 t true)))
          (lt_min (half_pos (hδent_pos _)) (half_pos (hδent_pos _))))) ?_)
    split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun p _ => hδfar0 p
    · norm_num
  let ShellTuple := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
  let PSpec (p : S2BPuncIdx Sel) (ε_max : ℝ) (a : ShellTuple) : Prop :=
    let y := (Sel.partner p.1 p.2).1
    let r_hit := a.1; let τ_s := a.2.1; let φ_s := a.2.2.1; let s_s := a.2.2.2.1
    let ε_s := a.2.2.2.2.1; let δ_t := a.2.2.2.2.2
    r_col_hit p < r_hit ∧ r_hit < 1 ∧ 0 < ε_s ∧ ε_s < ε_max ∧ ε_s ≤ 1 / 64 ∧
    |τ_s - τ_p p| < τ_min y / 4 ∧ |τ_s| ≤ 1 / 32 ∧
    |φ_s| < min (τ_min y / 4) ε_max ∧ |φ_s| ≤ 1 / 64 ∧
    |s_s| < min (τ_min y / 4) ε_max ∧ |s_s| ≤ 1 / 64 ∧
    0 < δ_t ∧ δ_t ≤ ε_s / 16 ∧
    ∀ {ε_t0 ε_t1 : ℝ}, 0 < ε_t0 → ε_t0 ≤ ε_t1 → ε_t1 < δ_t → ∀ sgn : Bool,
      let S := s2bShellPinched y.2.1.isRight τ_s φ_s s_s ε_s ε_t0 ε_t1 sgn
      S2BShellParams τ_s φ_s s_s ε_s ε_t0 ε_t1 ∧
      S (torusChordMap 0) = (tr y).H (euc2ProdToEuc4 (r_hit • rotAngle2D (τ_p p) torusAntiE0, 0)) ∧
      (∀ w ∈ Metric.ball (0 : Euc4) (r_H_hit p),
        S (torusChordMap w) ∈ (tr y).V_col ∧
        ‖(tr y).H_inv (S (torusChordMap w)) - euc2ProdToEuc4 (r_hit • rotAngle2D (τ_p p) torusAntiE0, 0)‖ <
          min (min (R_Ψ p) (ε_Ψ p)) ((1 - r_1 y) / 2)) ∧
      Function.Bijective (euc4SndCLM.comp ((fderiv ℝ ((tr y).H_inv ∘ S ∘ torusChordMap) 0).comp
        (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))) ∧
      (∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H_hit p →
        euc4SndCLM ((tr y).H_inv (S (torusChordMap (euc2ProdToEuc4 (u, 0))))) ≠ 0) ∧
      (∀ r ∈ Set.Icc (r_col_hit p) r_hit,
        (tr y).H (euc2ProdToEuc4 (r • rotAngle2D (τ_p p) torusAntiE0, 0)) ∉
          S '' (swarmFullThickTorus4D ∩
            {z : Euc4 | (r_H_hit p / 2) ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
              ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}))
  have hTorChoice (t : TorIdx) :=
    s2b_fin_seq_halving (nT t) (α := fun _ => ShellTuple)
      (val := fun _ a => a.2.2.2.2.1)
      (P := fun i ε_max a => PSpec (eT t i).1 ε_max a)
      (ε_base t) (hεbase0 t) (fun i ε_max hεm => by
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
  let ε_t0 (p : S2BPuncIdx Sel) : ℝ :=
    min (δ_t p / 2) (min (ε_s p / 8) (τ_min (Sel.partner p.1 p.2).1 / 8))
  let ε_t1 (p : S2BPuncIdx Sel) : ℝ := ε_t0 p
  have hPspec (p : S2BPuncIdx Sel) : PSpec p (bnd p) (tup p) := by
    have h := (hfTor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (idxT p)).1; rwa [hidxT_eq p] at h
  have hεb_le (p : S2BPuncIdx Sel) : bnd p ≤ ε_base (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) := (hbTor _ _).2
  have hεt0_pos (p : S2BPuncIdx Sel) : 0 < ε_t0 p :=
    lt_min (half_pos (hPspec p).2.2.2.2.2.2.2.2.2.2.2.1)
      (lt_min (by linarith only [(hPspec p).2.2.1]) (by linarith only [(hτmin (Sel.partner p.1 p.2).1).1]))
  have hεt0_lt_δt (p : S2BPuncIdx Sel) : ε_t0 p < δ_t p :=
    (min_le_left _ _).trans_lt (half_lt_self (hPspec p).2.2.2.2.2.2.2.2.2.2.2.1)
  have hPbuild (p : S2BPuncIdx Sel) (sgn : Bool) :=
    (hPspec p).2.2.2.2.2.2.2.2.2.2.2.2.2 (hεt0_pos p) le_rfl (hεt0_lt_δt p) sgn
  have hεs_lt_base (p : S2BPuncIdx Sel) : ε_s p < ε_base (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) :=
    (hPspec p).2.2.2.1.trans_le (hεb_le p)
  have hεs_lt_th (p : S2BPuncIdx Sel) :
      ε_s p < ε_th (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (Sel.partner p.1 p.2).1.2.1.isRight := by
    cases (Sel.partner p.1 p.2).1.2.1.isRight
    · exact (hεs_lt_base p).trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
    · exact (hεs_lt_base p).trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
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
        (ε_s p) (ε_t0 p) (ε_t1 p) sgn '' swarmFullThickTorus4D ⊆
        V.V_inj (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) :=
    (hTh_p p sgn).2.2.1.trans (hVth_sub _ _)
  let ε_min_tor (t : TorIdx) : ℝ :=
    if hne : (inTorFin t).Nonempty then (inTorFin t).inf' hne (fun p => ε_s p - ε_t0 p) else 1 / 64
  have hεmin_pos (t : TorIdx) : 0 < ε_min_tor t := by
    dsimp only [ε_min_tor]; split_ifs with hne
    · rw [Finset.lt_inf'_iff hne]; intro p _
      have h1 : ε_t0 p ≤ ε_s p / 8 := (min_le_right _ _).trans (min_le_left _ _)
      linarith only [(hPspec p).2.2.1, h1]
    · norm_num
  have hεmin_le (p : S2BPuncIdx Sel) :
      ε_min_tor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) ≤ ε_s p - ε_t0 p := by
    set t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    have hp : p ∈ inTorFin t := (s2b_inTor_finite Sel t).mem_toFinset.mpr rfl
    dsimp only [ε_min_tor]; rw [dite_eq_left ⟨p, hp⟩]; exact Finset.inf'_le (fun q => ε_s q - ε_t0 q) hp
  have hεt0_le_eps32 (p : S2BPuncIdx Sel) : ε_t0 p ≤ ε_s p / 32 := by
    have h1 : ε_t0 p ≤ δ_t p / 2 := min_le_left _ _
    have h2 : δ_t p ≤ ε_s p / 16 := (hPspec p).2.2.2.2.2.2.2.2.2.2.2.2.1
    linarith only [h1, h2]
  have hεs_gap4 : ∀ p₁ p₂ : S2BPuncIdx Sel,
      s2bParBranchTorusIdx (Sel.partner p₁.1 p₁.2).1 = s2bParBranchTorusIdx (Sel.partner p₂.1 p₂.2).1 →
      p₁ ≠ p₂ → 4 * ε_t0 p₁ + 4 * ε_t0 p₂ < |ε_s p₁ - ε_s p₂| := by
    intro p₁ p₂ ht hne
    set t₁ := s2bParBranchTorusIdx (Sel.partner p₁.1 p₁.2).1
    let i₁ : Fin (nT t₁) := (eT t₁).symm ⟨p₁, rfl⟩
    let i₂ : Fin (nT t₁) := (eT t₁).symm ⟨p₂, ht.symm⟩
    have hi_ne : i₁ ≠ i₂ := fun h => hne (by have h' := congrArg (fun k => (eT t₁ k).1) h; simpa [i₁, i₂] using h')
    have h1_le := hεt0_le_eps32 p₁
    have h2_le := hεt0_le_eps32 p₂
    have hεs_of : ∀ {p : S2BPuncIdx Sel} {t : TorIdx} (h : s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t),
        ε_s p = (fTor t ((eT t).symm ⟨p, h⟩)).2.2.2.2.1 := by rintro p t rfl; rfl
    have hεs1 : ε_s p₁ = (fTor t₁ i₁).2.2.2.2.1 := hεs_of rfl
    have hεs2 : ε_s p₂ = (fTor t₁ i₂).2.2.2.2.1 := hεs_of ht.symm
    rcases lt_or_gt_of_ne hi_ne with hlt | hgt
    · have hs := hSepTor t₁ i₁ i₂ hlt; rw [← hεs1, ← hεs2] at hs
      have hdiff : ε_s p₁ / 2 < ε_s p₁ - ε_s p₂ := by linarith only [hs]
      have habs : ε_s p₁ - ε_s p₂ ≤ |ε_s p₁ - ε_s p₂| := le_abs_self _
      linarith only [h1_le, h2_le, hs, hdiff, habs, (hPspec p₁).2.2.1, (hPspec p₂).2.2.1]
    · have hs := hSepTor t₁ i₂ i₁ hgt; rw [← hεs1, ← hεs2] at hs
      have hdiff : ε_s p₂ / 2 < ε_s p₂ - ε_s p₁ := by linarith only [hs]
      have habs : ε_s p₂ - ε_s p₁ ≤ |ε_s p₁ - ε_s p₂| := by rw [abs_sub_comm]; exact le_abs_self _
      linarith only [h1_le, h2_le, hs, hdiff, habs, (hPspec p₁).2.2.1, (hPspec p₂).2.2.1]
  have hεs_gap3 : ∀ p₁ p₂ : S2BPuncIdx Sel,
      s2bParBranchTorusIdx (Sel.partner p₁.1 p₁.2).1 = s2bParBranchTorusIdx (Sel.partner p₂.1 p₂.2).1 →
      p₁ ≠ p₂ → 3 * ε_t0 p₁ + 3 * ε_t0 p₂ < |ε_s p₁ - ε_s p₂| := fun p₁ p₂ ht hne => by
    linarith only [hεs_gap4 p₁ p₂ ht hne, hεt0_pos p₁, hεt0_pos p₂]
  have hεs_sideA_gt_sideB : ∀ p_A p_B : S2BPuncIdx Sel,
      s2bParBranchTorusIdx (Sel.partner p_A.1 p_A.2).1 = s2bParBranchTorusIdx (Sel.partner p_B.1 p_B.2).1 →
      (Sel.partner p_A.1 p_A.2).1.2.1.isRight = false →
      (Sel.partner p_B.1 p_B.2).1.2.1.isRight = true →
      2 * ε_s p_B < ε_s p_A := by
    intro p_A p_B ht hA hB
    set t₁ := s2bParBranchTorusIdx (Sel.partner p_A.1 p_A.2).1
    let iA : Fin (nT t₁) := (eT t₁).symm ⟨p_A, rfl⟩
    let iB : Fin (nT t₁) := (eT t₁).symm ⟨p_B, ht.symm⟩
    have hiA_lt : iA.1 < mTA t₁ := by
      change (finSumFinEquiv ((Equiv.sumCongr _ _).symm ((eTorSum t₁).symm ⟨p_A, rfl⟩))).1 < mTA t₁
      simp [eTorSum, hA]
    have hiB_ge : mTA t₁ ≤ iB.1 := by
      change mTA t₁ ≤ (finSumFinEquiv ((Equiv.sumCongr _ _).symm ((eTorSum t₁).symm ⟨p_B, ht.symm⟩))).1
      simp [eTorSum, hB]
    have hlt : iA < iB := Nat.lt_of_lt_of_le hiA_lt hiB_ge
    have hεs_of : ∀ {p : S2BPuncIdx Sel} {t : TorIdx} (h : s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t),
        ε_s p = (fTor t ((eT t).symm ⟨p, h⟩)).2.2.2.2.1 := by rintro p t rfl; rfl
    have hs := hSepTor t₁ iA iB hlt
    rw [← hεs_of rfl, ← hεs_of ht.symm] at hs
    exact hs
  have hεs_gap : ∀ p₁ p₂ : S2BPuncIdx Sel,
      s2bParBranchTorusIdx (Sel.partner p₁.1 p₁.2).1 = s2bParBranchTorusIdx (Sel.partner p₂.1 p₂.2).1 →
      p₁ ≠ p₂ → 2 * ε_t0 p₁ + 2 * ε_t0 p₂ < |ε_s p₁ - ε_s p₂| := fun p₁ p₂ ht hne => by
    linarith only [hεs_gap3 p₁ p₂ ht hne, hεt0_pos p₁, hεt0_pos p₂]
  let ε_mer (t : TorIdx) : ℝ := min (ε_min_tor t / 4) (min (δ_slide t false / 4) (δ_slide t true / 4))
  have hεmer_pos (t : TorIdx) : 0 < ε_mer t :=
    lt_min (by linarith [hεmin_pos t]) (lt_min (by linarith [hδslide0 t false]) (by linarith [hδslide0 t true]))
  have hεmer_lt (t : TorIdx) : ε_mer t < ε_min_tor t / 2 :=
    (min_le_left _ _).trans_lt (by linarith [hεmin_pos t])
  let basePlan : S2BGlobalShellPlan η_tor Qv hLift S1 sep G Sel V ρ_B := {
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
    hS_dom_V := fun p sgn =>
      ⟨_, (hTh_p p sgn).1, (hTh_p p sgn).2.1, inter_subset_left, fun _ ⟨z, hz, hzeq⟩ => hzeq ▸ hVth_sub _ _ hz.2⟩,
    hS_hit := fun p sgn => (hPbuild p sgn).2.1,
    hS_ball_V := fun p sgn w hw => by
      obtain ⟨hV, hd⟩ := (hPbuild p sgn).2.2.1 w (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hw)
      have hgap : (1 - r_1 (Sel.partner p.1 p.2).1) / 2 ≤ r_col_hit p - r_1 (Sel.partner p.1 p.2).1 := by
        linarith only [hrlo_rcol p]
      exact ⟨hV, hd.trans_le (min_le_min le_rfl hgap)⟩,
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
      · push Not at hu
        rcases hmem with ⟨_, ⟨z, ⟨hz_full, _⟩, rfl⟩, hEq⟩
        have hObs := (hTh_p p sgn).2.2.2.2.2.2.2.1
        have hy_self : y = s2bBranchOfTor sep.hG_eq t y.2.1.isRight := s2b_eq_branchOfTor_of_torusIdx rfl
        refine Set.disjoint_left.mp hObs ⟨z, hz_full, hEq⟩ (Or.inr (mem_iUnion.mpr ⟨y, ?_⟩))
        rw [ite_eq_left hy_self]; exact ⟨u, hu.le.trans (hrfar_le p), rfl⟩,
    r_far_cap := r_far_cap, r_opp_cap := r_opp_cap, hr_far_lt := hrfar_lt, hr_far_W := hrfar_W, hr_opp_lt := hropp_lt,
    hShell_disj_ownMod := fun p sgn => (hTh_p p sgn).2.2.2.2.2.2.1,
    hShell_disj_obs := fun p sgn => (hTh_p p sgn).2.2.2.2.2.2.2.1,
    hShell_disj_otherCap := fun p sgn x hxy => by
      set y := (Sel.partner p.1 p.2).1; set t := s2bParBranchTorusIdx y
      have hObs := (hTh_p p sgn).2.2.2.2.2.2.2.1
      have hy_self : y = s2bBranchOfTor sep.hG_eq t y.2.1.isRight := s2b_eq_branchOfTor_of_torusIdx rfl
      have hy_opp : s2bOppBranch y = s2bBranchOfTor sep.hG_eq t (!y.2.1.isRight) := by
        conv_lhs => rw [hy_self]; exact s2bOppBranch_branchOfTor sep.hG_eq t y.2.1.isRight
      rw [Set.disjoint_left]; rintro _ hSh ⟨u, rfl⟩
      by_cases hxopp : x = s2bOppBranch y
      · subst hxopp
        by_cases hu : r_opp_p p ≤ ‖(u : Euc 2)‖
        · have hτ_ge : τ_min y / 2 ≤ τ_star p := by
            have h1 := (abs_lt.mp (hPspec p).2.2.2.2.2.1).1; linarith only [h1, hτp_ge p, (hτmin y).1]
          have hεt1_le : ε_t1 p ≤ (τ_min y / 2) / 4 := by
            have h1 : ε_t1 p ≤ τ_min y / 8 := (min_le_right _ _).trans (min_le_right _ _); linarith only [h1]
          exact hOpp_spec p u hu (hPbuild p sgn).1 sgn hτ_ge hεt1_le (hS_sub_Vinj p sgn)
            (by simpa only [Set.image_comp] using hSh)
        · push Not at hu
          refine Set.disjoint_left.mp hObs hSh (Or.inr (mem_iUnion.mpr ⟨s2bOppBranch y, ?_⟩))
          rw [ite_eq_right (by rw [← hy_self]; exact hxy), ite_eq_left hy_opp]
          exact ⟨u, hu.le.trans (hropp_le p), rfl⟩
      · refine Set.disjoint_left.mp hObs hSh (Or.inr (mem_iUnion.mpr ⟨x, ?_⟩))
        rw [ite_eq_right (by rwa [← hy_self]), ite_eq_right (by rwa [← hy_opp])]; exact ⟨u, rfl⟩,
    hShell_pw := fun p₁ p₂ hne sgn₁ sgn₂ => by
      set t₁ := s2bParBranchTorusIdx (Sel.partner p₁.1 p₁.2).1
      set t₂ := s2bParBranchTorusIdx (Sel.partner p₂.1 p₂.2).1
      by_cases ht : t₁ = t₂
      · have hε_sep : ε_t0 p₁ + ε_t0 p₂ < |ε_s p₁ - ε_s p₂| := by
          linarith only [hεs_gap p₁ p₂ ht hne, hεt0_pos p₁, hεt0_pos p₂]
        have hMid_disj := s2bShellMid_disj_of_eps_sep
          (Sel.partner p₁.1 p₁.2).1.2.1.isRight (Sel.partner p₂.1 p₂.2).1.2.1.isRight
          (hPbuild p₁ sgn₁).1 (hPbuild p₂ sgn₂).1 sgn₁ sgn₂ hε_sep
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
    δ_col_opp := δ_col_opp,
    hδcol_opp := fun t isB =>
      ⟨(hδcol_opp_spec t isB).1, (hδcol_opp_spec t isB).2.1, fun hθ hw hdv0 hdv1 =>
        let h := (hδcol_opp_spec t isB).2.2 hθ hw hdv0 hdv1
        ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩⟩,
    hShell_col_opp := fun p => by
      have h1 : ε_t0 p ≤ ε_s p / 8 := (min_le_right _ _).trans (min_le_left _ _)
      have hcol : ε_s p < δ_col_opp (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)
          (Sel.partner p.1 p.2).1.2.1.isRight / 2 := by
        cases (Sel.partner p.1 p.2).1.2.1.isRight
        · exact (hεs_lt_base p).trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans ((min_le_left _ _).trans (min_le_left _ _)))
        · exact (hεs_lt_base p).trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans ((min_le_left _ _).trans (min_le_right _ _)))
      linarith only [h1, hcol, (hPspec p).2.2.1] }
  refine ⟨{
    base := basePlan
    hτ_close := fun p => (hPspec p).2.2.2.2.2.1
    hτ_sep := hτp_sep
    hτ_le32 := fun p => (hPspec p).2.2.2.2.2.2.1
    hφ_le64 := fun p => (hPspec p).2.2.2.2.2.2.2.2.1
    hs_le64 := fun p => (hPspec p).2.2.2.2.2.2.2.2.2.2.1
    hεt1_le_τmin := fun p => (min_le_right _ _).trans (min_le_right _ _)
    hεt0_le_eps8 := fun p => (min_le_right _ _).trans (min_le_left _ _)
    hεt0_le_eps16 := fun p => by linarith only [hεt0_le_eps32 p, (hPspec p).2.2.1]
    hεt0_le_eps32 := hεt0_le_eps32
    hεs_gap := hεs_gap
    hεs_gap3 := hεs_gap3
    hεs_gap4 := hεs_gap4
    hεs_sideA_gt_sideB := hεs_sideA_gt_sideB
    hShell_col_opp2 := fun p => by
      have h1 := hεt0_le_eps32 p
      have hcol : ε_s p < δ_col_opp (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)
          (Sel.partner p.1 p.2).1.2.1.isRight / 2 := by
        cases (Sel.partner p.1 p.2).1.2.1.isRight
        · exact (hεs_lt_base p).trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans ((min_le_left _ _).trans (min_le_left _ _)))
        · exact (hεs_lt_base p).trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans ((min_le_left _ _).trans (min_le_right _ _)))
      linarith only [h1, hcol, (hPspec p).2.2.1]
    hShell_col_opp3 := fun p => by
      have h1 := hεt0_le_eps32 p
      have hcol : ε_s p < δ_col_opp (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)
          (Sel.partner p.1 p.2).1.2.1.isRight / 2 := by
        cases (Sel.partner p.1 p.2).1.2.1.isRight
        · exact (hεs_lt_base p).trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans ((min_le_left _ _).trans (min_le_left _ _)))
        · exact (hεs_lt_base p).trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans ((min_le_left _ _).trans (min_le_right _ _)))
      linarith only [h1, hcol, (hPspec p).2.2.1]
    hShell_col_opp4 := fun p => by
      have h1 := hεt0_le_eps32 p
      have hcol : ε_s p < δ_col_opp (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)
          (Sel.partner p.1 p.2).1.2.1.isRight / 2 := by
        cases (Sel.partner p.1 p.2).1.2.1.isRight
        · exact (hεs_lt_base p).trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans ((min_le_left _ _).trans (min_le_left _ _)))
        · exact (hεs_lt_base p).trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans ((min_le_left _ _).trans (min_le_right _ _)))
      linarith only [h1, hcol, (hPspec p).2.2.1]
    hCol_gt_bdyClear := fun t isB {_ _ _} hθ hw hdv0 hdv1 => ((hδcol_opp_spec t isB).2.2 hθ hw hdv0 hdv1).2.2.1
    hCol_w_close := fun t isB {_ _ _} hθ hw hdv0 hdv1 => ((hδcol_opp_spec t isB).2.2 hθ hw hdv0 hdv1).2.2.2.2.2.2
    r_near := r_near, hr_near_eq := fun _ => rfl
    δ_entry := δ_entry, c_Lam := c_Lam
    hδent_pos := hδent_pos, hδent_lt8 := hδent_lt8
    hcLam_pos := hcLam_pos, hcLam_le_half := hcLam_le_half, hcLam_le_gap := hcLam_le_gap
    hShell_lt_entry := fun p => by
      have h1 := hεt0_le_eps32 p
      have hself : s2bBranchOfTor sep.hG_eq (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)
          (Sel.partner p.1 p.2).1.2.1.isRight = (Sel.partner p.1 p.2).1 :=
        (s2b_eq_branchOfTor_of_torusIdx rfl).symm
      have hent : ε_s p < δ_entry (Sel.partner p.1 p.2).1 / 2 := by
        rw [← hself]
        cases (Sel.partner p.1 p.2).1.2.1.isRight
        · exact (hεs_lt_base p).trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
        · exact (hεs_lt_base p).trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      linarith only [h1, hent, (hPspec p).2.2.1]
    hEntry_spec := fun y {_ _ _ _ _ _} hp hτ hφ hs hε_lt sgn =>
      hEntry_spec y hp hτ hφ hs hε_lt sgn
    hExit_disj_obs := fun p {_ _ _} hθ hw hdv0 hdv_le => by
      have h1 := hεt0_le_eps32 p
      have hex : ε_s p < δ_exit (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)
          (Sel.partner p.1 p.2).1.2.1.isRight / 2 := by
        cases (Sel.partner p.1 p.2).1.2.1.isRight
        · exact (hεs_lt_base p).trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
        · exact (hεs_lt_base p).trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
      have hself : s2bBranchOfTor sep.hG_eq (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)
          (Sel.partner p.1 p.2).1.2.1.isRight = (Sel.partner p.1 p.2).1 :=
        (s2b_eq_branchOfTor_of_torusIdx rfl).symm
      have hres := hδexit_spec (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)
        (Sel.partner p.1 p.2).1.2.1.isRight hθ hw hdv0 (by linarith only [hdv_le, h1, hex, (hPspec p).2.2.1])
      rwa [hself] at hres
    ε_mer := ε_mer, hεmer_pos := hεmer_pos, hεmer_lt := hεmer_lt
    hSlide_clear := fun t isB {_ _ _ _} hθ hφ huv hτ hα hQ hr1 hr2 => by
      have hbd : (if _ : {p : S2BPuncIdx Sel | s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t}.Nonempty
          then max (ε_mer t) (sSup ((fun p => ε_s p) '' {p : S2BPuncIdx Sel | s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t}))
          else ε_mer t) < δ_slide t isB := by
        have hmer_lt : ε_mer t < δ_slide t isB := by
          cases isB
          · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith [hδslide0 t false])
          · exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith [hδslide0 t true])
        split_ifs with hne
        · refine max_lt hmer_lt ?_
          have hfin : (inTorFin t).Nonempty := by
            rcases hne with ⟨p, hp⟩
            exact ⟨p, (s2b_inTor_finite Sel t).mem_toFinset.mpr hp⟩
          have hsup_le : sSup ((fun p => ε_s p) '' {p : S2BPuncIdx Sel | s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t}) ≤
              (inTorFin t).sup' hfin ε_s := by
            refine csSup_le (hne.image _) ?_
            rintro _ ⟨p, hp, rfl⟩
            exact Finset.le_sup' ε_s ((s2b_inTor_finite Sel t).mem_toFinset.mpr hp)
          have hsup_lt : (inTorFin t).sup' hfin ε_s < δ_slide t isB := by
            rw [Finset.sup'_lt_iff]
            intro p hp
            have hpt : s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t :=
              (s2b_inTor_finite Sel t).mem_toFinset.mp hp
            have hlt := hεs_lt_base p
            rw [hpt] at hlt
            have hle_sl : ε_base t ≤ δ_slide t isB / 2 := by
              cases isB
              · exact ((min_le_right _ _).trans (min_le_left _ _)).trans
                  ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
              · exact ((min_le_right _ _).trans (min_le_left _ _)).trans
                  ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
            linarith [hlt, hle_sl, hδslide0 t isB]
          exact lt_of_le_of_lt hsup_le hsup_lt
        · exact hmer_lt
      exact hδslide_spec t isB hθ hφ huv hτ hα hQ hr1 (hr2.trans_lt (by linarith)) }⟩

end SharpGlobalShellPlan

#print axioms extra05E_04C2A_parTorus_target_finite
#print axioms extra05E_04C2A_parTorus_alpha_gap
#print axioms extra05E_04C2A_exists_parOffsetChoice
#print axioms extra05E_04C2A_exists_shellPlan

end Poincare4DModern.Core
