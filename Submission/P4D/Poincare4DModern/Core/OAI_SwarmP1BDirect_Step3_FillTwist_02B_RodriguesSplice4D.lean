import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2B_BdyTwistV2_01_RodMap4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_PushDownChild4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_02A_GermTwist4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Fill & Twist 02B: 4D Rodrigues Boundary-Twist Splice Engine
(`OAI_SwarmP1BDirect_Step3_FillTwist_02B_RodriguesSplice4D`)

General non-spin 4D Rodrigues boundary-twist splice on ANY embedded `.partiallyCapped` Stage-6
`.second` outlet `(st, p)` inside `(W_amb, Φ_emb)`:
1. **`p1bStep3_extract_winding_and_blend`**: aligns normal orientation (`flipV`), extracts the exact
   integer winding degree `w : ℤ`, and blends the collar normal block to `R_w(u)` relative to the
   untwisted (`outletRotation = 1`) Stage-6 `.second` outlet chart `Φ₀`.
2. **`p1bStep3_rodrigues_splice_on_stage6`**: given ANY twisted local collar chart `Ψ_tw` matching
   `Φ_emb ∘ st.surface.chart ∘ swarmNormalGauge h hh ∘ outletChart p .second 1` near `S¹ × {0}`
   (with `h ∘ generatingCircle p .second = l4BodyPush_localizedCirclePow w`, e.g. from
   `p1bStep3_twist_single_outlet_on_sixLevel` or `p1bStep3_twist_grafted_stage6_germ`), splices
   `G_bl` and `p1bStep2V2_rodSurfaceMap` into a global smooth balanced generic `SmoothCap4D` `C_rod`
   inside `Ω_star` carrying:
   - exact twisted collar match + null-winding smooth angle lift `θ` on `{d_t < ‖u‖ < R_t}`,
   - exact `discSelfInterSignSum orient C_rod.disc = 0` and `P1BStep2GenericCap orient C_rod`,
   - full avoidance of any closed `Z_avoid` and all Stage-6 `.first` caps `st.cap q` on `{‖u‖ < 1}`,
   - finite simple transverse `st.surface.sites.regularInterior` hits on `{‖u‖ < r_in}` ONLY
     (zero hits on `{r_in ≤ ‖u‖ < 1}`), ready for `p1bStep2_pushDown_tower_to_root`!
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric Real
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

section RodriguesSpliceEngine

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Compact torus-circle thickening into an open bundle set `O` containing `zeroSection`. -/
private lemma ft02b_exists_torus_tube_radius
    (C : HandleSites) {p : ScaledDisk} (hp : p ∈ C.sites)
    {O : Set (C.ambientSurface × ℂ)} (hO_open : IsOpen O)
    (hArc_O : ∀ θ : unitCircle, (C.torusInclusion p (circleParam 0, θ), (0 : ℂ)) ∈ O) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧
      ∀ (a : ℝ) (θ : unitCircle) (xi : ℂ),
        |a| < δ → ‖xi‖ < δ → (C.torusInclusion p (circleParam a, θ), xi) ∈ O := by
  let g : (ℝ × unitCircle) × ℂ → C.ambientSurface × ℂ :=
    fun q => (C.torusInclusion p (circleParam q.1.1, q.1.2), q.2)
  let U_dom : Set ((ℝ × unitCircle) × ℂ) :=
    {q | |q.1.1| < 1 / 4}
  have hUdom_o : IsOpen U_dom :=
    isOpen_lt (continuous_abs.comp (continuous_fst.comp continuous_fst)) continuous_const
  have hg_cont : ContinuousOn g U_dom := by
    refine ContinuousOn.prodMk ?_ continuous_snd.continuousOn
    have hpair : ContinuousOn (fun q : (ℝ × unitCircle) × ℂ => (circleParam q.1.1, q.1.2)) U_dom :=
      (continuous_circleParam.comp (continuous_fst.comp continuous_fst)).continuousOn.prodMk
        (continuous_snd.comp continuous_fst).continuousOn
    refine (C.diffeoOn_torusInclusion hp).cont.comp hpair fun q hq => ?_
    exact puncturedTorus_subset_chart (p1bStep2V2_torus_mem_puncturedTorus_of_abs_lt hq q.1.2)
  let K0 : Set ((ℝ × unitCircle) × ℂ) := ({(0 : ℝ)} ×ˢ (Set.univ : Set unitCircle)) ×ˢ {(0 : ℂ)}
  have hK0_cpt : IsCompact K0 :=
    (isCompact_singleton.prod isCompact_univ).prod isCompact_singleton
  have hK0_sub : K0 ⊆ U_dom ∩ g ⁻¹' O := by
    rintro ⟨⟨a, θ⟩, xi⟩ ⟨⟨ha, _⟩, hxi⟩
    have ha0 : a = 0 := ha; have hxi0 : xi = 0 := hxi; subst ha0; subst hxi0
    exact ⟨by simp [U_dom], hArc_O θ⟩
  obtain ⟨η, hη_pos, hη_sub⟩ := hK0_cpt.exists_thickening_subset_open
    (hg_cont.isOpen_inter_preimage hUdom_o hO_open) hK0_sub
  refine ⟨min (η / 2) (1 / 8), lt_min (half_pos hη_pos) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), fun a θ xi ha hxi => ?_⟩
  have hmem : ((a, θ), xi) ∈ Metric.thickening η K0 := by
    refine Metric.mem_thickening_iff.mpr ⟨((0, θ), 0), ⟨⟨rfl, mem_univ _⟩, rfl⟩, ?_⟩
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg,
      Real.dist_eq, sub_zero, dist_zero_right]
    have ha' : |a| < η := ha.trans_le ((min_le_left _ _).trans (half_lt_self hη_pos).le)
    have hxi' : ‖xi‖ < η := hxi.trans_le ((min_le_left _ _).trans (half_lt_self hη_pos).le)
    exact max_lt ha' hxi'
  exact (hη_sub hmem).2

/-- Compact arc-restricted torus thickening avoiding any closed set `Z` disjoint from the arc. -/
private lemma ft02b_exists_arc_tube_radius
    (C : HandleSites) {p : ScaledDisk} (hp : p ∈ C.sites)
    {O : Set (C.ambientSurface × ℂ)} (hO_open : IsOpen O)
    (hArc_O : ∀ t ∈ Icc (3 / 16 : ℝ) (5 / 16),
      (C.torusInclusion p (circleParam 0, circleParam t), (0 : ℂ)) ∈ O) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧
      ∀ (a : ℝ) (t : ℝ) (xi : ℂ),
        t ∈ Icc (3 / 16 : ℝ) (5 / 16) → |a| < δ → ‖xi‖ < δ →
        (C.torusInclusion p (circleParam a, circleParam t), xi) ∈ O := by
  let g : (ℝ × ℝ) × ℂ → C.ambientSurface × ℂ :=
    fun q => (C.torusInclusion p (circleParam q.1.1, circleParam q.1.2), q.2)
  let U_dom : Set ((ℝ × ℝ) × ℂ) := {q | |q.1.1| < 1 / 4}
  have hUdom_o : IsOpen U_dom :=
    isOpen_lt (continuous_abs.comp (continuous_fst.comp continuous_fst)) continuous_const
  have hg_cont : ContinuousOn g U_dom := by
    refine ContinuousOn.prodMk ?_ continuous_snd.continuousOn
    have hpair : ContinuousOn (fun q : (ℝ × ℝ) × ℂ => (circleParam q.1.1, circleParam q.1.2)) U_dom :=
      (continuous_circleParam.comp (continuous_fst.comp continuous_fst)).continuousOn.prodMk
        (continuous_circleParam.comp (continuous_snd.comp continuous_fst)).continuousOn
    refine (C.diffeoOn_torusInclusion hp).cont.comp hpair fun q hq => ?_
    exact puncturedTorus_subset_chart (p1bStep2V2_torus_mem_puncturedTorus_of_abs_lt hq _)
  let K0 : Set ((ℝ × ℝ) × ℂ) := ({(0 : ℝ)} ×ˢ Icc (3 / 16 : ℝ) (5 / 16)) ×ˢ {(0 : ℂ)}
  have hK0_cpt : IsCompact K0 :=
    (isCompact_singleton.prod isCompact_Icc).prod isCompact_singleton
  have hK0_sub : K0 ⊆ U_dom ∩ g ⁻¹' O := by
    rintro ⟨⟨a, t⟩, xi⟩ ⟨⟨ha, ht⟩, hxi⟩
    have ha0 : a = 0 := ha; have hxi0 : xi = 0 := hxi; subst ha0; subst hxi0
    exact ⟨by simp [U_dom], hArc_O t ht⟩
  obtain ⟨η, hη_pos, hη_sub⟩ := hK0_cpt.exists_thickening_subset_open
    (hg_cont.isOpen_inter_preimage hUdom_o hO_open) hK0_sub
  refine ⟨min (η / 2) (1 / 8), lt_min (half_pos hη_pos) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), fun a t xi ht ha hxi => ?_⟩
  have hmem : ((a, t), xi) ∈ Metric.thickening η K0 := by
    refine Metric.mem_thickening_iff.mpr ⟨((0, t), 0), ⟨⟨rfl, ht⟩, rfl⟩, ?_⟩
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg,
      Real.dist_eq, sub_zero, dist_zero_right]
    exact max_lt (by linarith [min_le_left (η / 2) (1 / 8)])
      (by linarith [min_le_left (η / 2) (1 / 8)])
  exact (hη_sub hmem).2

/-- On the localized twist arc `t ∈ [3/16, 5/16]`, the `.second` circle of site `p` avoids ALL
`.first` caps `(st.cap q).image` of `st` (including `q = p`, which only touches at `t = 0`). -/
private lemma ft02b_arc_disj_all_first_caps
    (st : TowerStage .partiallyCapped) (p : st.surface.sites.sites)
    (t : ℝ) (ht : t ∈ Icc (3 / 16 : ℝ) (5 / 16))
    (q : ScaledDisk) (hq : q ∈ st.surface.sites.sites) :
    st.surface.parametrization (st.surface.sites.generatingCircle p.1 .second (circleParam t)) ∉
      (st.cap q).image := by
  intro hmem
  have hSurf : st.surface.parametrization (st.surface.sites.generatingCircle p.1 .second (circleParam t)) ∈
      st.surface.image :=
    mem_image_of_mem _ (st.surface.sites.axisCircles_subset_interior
      (st.surface.sites.generatingCircle_axisCircles p.2 .second (circleParam t))).1
  have hBdy : st.surface.parametrization (st.surface.sites.generatingCircle p.1 .second (circleParam t)) ∈
      (st.cap q).attachingBoundary.support :=
    st.contact rfl hq ▸ ⟨hSurf, hmem⟩
  rw [(st.boundaryMatches rfl ⟨q, hq⟩).framedCircle_image_eq, FramedCircle.image_eq_range_circle,
    st.surface.circle_outgoingBoundary] at hBdy
  obtain ⟨u₁, hu₁⟩ := hBdy
  have hxeq := st.surface.embeddingOn_parametrization.injOn
    (st.surface.sites.axisCircles_subset_interior (st.surface.sites.generatingCircle_axisCircles hq .first u₁)).1
    (st.surface.sites.axisCircles_subset_interior (st.surface.sites.generatingCircle_axisCircles p.2 .second (circleParam t))).1
    hu₁
  have htor := st.surface.sites.torusInclusion_eq hq p.2
    (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .first u₁)))
    (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .second (circleParam t))))
    hxeq
  have hcp : circleParam t = circleParam (0 : ℝ) := by
    have h2 := congrArg Prod.snd htor.2
    simpa [TorusFactor.coordinateCircle, circleParam_zero] using h2.symm
  have ht0 : t = 0 := (circleParam_eq_of_close (by
    rw [sub_zero, abs_lt]; constructor <;> linarith [ht.1, ht.2])).mp hcp
  linarith [ht.1]

/-- **Part 1 (`p1bStep3_extract_winding_and_blend`)**:
Given ANY balanced generic `SmoothCap4D b` whose core matches untwisted
`Φ₀ := Φ_emb ∘ st.surface.chart ∘ st.surface.sites.outletChart p.1 .second 1 ∘ complexTwoToEuc4CLE_A8.symm`
on `{d < ‖u‖ < R}`, aligns normal orientation (`flipV`), extracts exact integer winding `w : ℤ`,
and smoothly blends the normal block into `R_w(u)` inside `Ω_star`. -/
theorem p1bStep3_extract_winding_and_blend
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    (hGen : P1BStep2GenericCap orient C)
    (hBal : discSelfInterSignSum orient C.disc = 0)
    (st : TowerStage .partiallyCapped) (p : st.surface.sites.sites)
    {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hst_W : st.support ⊆ W_amb)
    {d R : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hR1 : 1 < R)
    (hCol_match : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
      C.disc.extMap (euc2ProdToEuc4 (u, 0)) =
        Φ_emb (st.surface.chart (st.surface.sites.outletChart p.1 .second 1
          (complexToEuc2CLE_A8.symm u, 0))))
    (hCol_reg : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (C.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C.disc.extMap)
          (euc2ProdToEuc4 (u, 0))))
    {Ω_star : Set M} (hΩ_o : IsOpen Ω_star) (hC_Ω : range C.disc.core ⊆ Ω_star) :
    let Φ₀ : Euc4 → M :=
      Φ_emb ∘ st.surface.chart ∘ st.surface.sites.outletChart p.1 .second 1 ∘
        complexTwoToEuc4CLE_A8.symm
    ∃ (w : ℤ) (a₁ a₄ R₃ ε_bl : ℝ) (G_bl : Euc4 → M)
      (b' : FramedDiskBoundary M K_obs) (D' : SmoothCap4D b'),
      0 < a₁ ∧ a₁ < a₄ ∧ a₄ < 1 ∧ 1 < R₃ ∧ 0 < ε_bl ∧
      discCoreMap4D D'.disc = discCoreMap4D C.disc ∧
      range D'.disc.core = range C.disc.core ∧
      range D'.disc.framing = range C.disc.framing ∧
      P1BStep2GenericCap orient D' ∧
      discSelfInterSignSum orient D'.disc = 0 ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_bl
        {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < R₃ ∧ ‖(euc4ToEuc2Prod q).2‖ < ε_bl} ∧
      (∀ u : Euc2, ‖u‖ < R₃ →
        G_bl (euc2ProdToEuc4 (u, 0)) = discCoreMap4D C.disc u) ∧
      (∀ u v : Euc2, ‖u‖ ≤ a₁ → ‖v‖ < ε_bl →
        G_bl (euc2ProdToEuc4 (u, v)) = D'.disc.extMap (euc2ProdToEuc4 (u, v))) ∧
      (∀ u v : Euc2, a₄ ≤ ‖u‖ → ‖u‖ < R₃ → ‖v‖ < ε_bl →
        G_bl (euc2ProdToEuc4 (u, v)) = Φ₀ (euc2ProdToEuc4 (u,
          l4Disk_complexMulCLM
            (OAIBridge.circlePow w (radialDirection (complexToEuc2CLE_A8.symm u))).val v))) ∧
      (∀ u : Euc2, ‖u‖ < R₃ →
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 (G_bl (euc2ProdToEuc4 (u, 0))) ∘ G_bl)
            (euc2ProdToEuc4 (u, 0)))) ∧
      (∀ u v : Euc2, ‖u‖ ≤ 1 → ‖v‖ < ε_bl →
        G_bl (euc2ProdToEuc4 (u, v)) ∈ Ω_star) := by
  intro Φ₀
  let g := st.surface.outgoingBoundary (p, .second)
  have hgW : g.support ⊆ W_amb :=
    ((st.surface.outgoingBoundary_subset_interior (p, .second)).trans
      (fun _ h => h.1)).trans ((st.body).trans hst_W)
  have hrot1 : st.surface.outletRotation (p, .second) = 1 :=
    st.freeFactorUntwisted (p, .second) (Or.inr rfl)
  have hΦ₀_eq : (Φ_emb ∘ g.chart ∘ complexTwoToEuc4CLE_A8.symm) = Φ₀ := by
    funext q
    change Φ_emb ((st.surface.outgoingBoundary (p, .second)).chart (complexTwoToEuc4CLE_A8.symm q)) = _
    rw [FramedSurface.outgoingBoundary_eq, hrot1]; rfl
  obtain ⟨U₀, V₀, Φ₀_inv, d₀, R₀, ε₀, hU₀_o, hV₀_o, hd₀0, hd₀1, h1R₀, hε₀, hAnn_U₀,
      hΦ₀_cd, hΦ₀_bij, hΦ₀_maps, hΦ₀inv_cd, hΦ₀_left, hΦ₀_right⟩ :=
    p1bStep3_local_collar_chart_of_embedded hW_open hΦ_cd hΦ_reg hΦ_inj g hgW
  rw [hΦ₀_eq] at hΦ₀_cd hΦ₀_bij hΦ₀_maps hΦ₀_left hΦ₀_right
  let d_m := max d d₀
  let R_m := min R R₀
  have hdm0 : 0 < d_m := lt_of_lt_of_le hd0 (le_max_left _ _)
  have hdm1 : d_m < 1 := max_lt hd1 hd₀1
  have h1Rm : 1 < R_m := lt_min hR1 h1R₀
  have hAnn_m : {q : Euc4 | d_m < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R_m ∧
      ‖(euc4ToEuc2Prod q).2‖ < ε₀} ⊆ U₀ := fun _ hq =>
    hAnn_U₀ ⟨lt_of_le_of_lt (le_max_right _ _) hq.1,
      lt_of_lt_of_le hq.2.1 (min_le_right _ _), hq.2.2⟩
  have hMatch (u : Euc2) (h1 : d_m < ‖u‖) (h2 : ‖u‖ < R_m) :
      C.disc.extMap (euc2ProdToEuc4 (u, 0)) = Φ₀ (euc2ProdToEuc4 (u, 0)) := by
    rw [hCol_match u (lt_of_le_of_lt (le_max_left _ _) h1) (lt_of_lt_of_le h2 (min_le_left _ _))]
    have h0 : complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u, 0)) =
        (complexToEuc2CLE_A8.symm u, 0) := by
      apply Prod.ext <;> simp [complexTwoToEuc4CLE_A8]
    change _ = Φ_emb (st.surface.chart (st.surface.sites.outletChart p.1 .second 1
      (complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u, 0)))))
    rw [h0]
  have hReg (u : Euc2) (h1 : d_m < ‖u‖) (h2 : ‖u‖ < R_m) :=
    hCol_reg u (lt_of_le_of_lt (le_max_left _ _) h1) (lt_of_lt_of_le h2 (min_le_left _ _))
  obtain ⟨w, d', R', b', D', θ₀, hd_le, hd'1, h1R', hR'_le, hCore_eq, hRng_core, hRng_fr,
      hDet_pos, hθ_cd, hθ_cs⟩ :=
    p1bStep2_orient_and_extract_winding C hU₀_o hV₀_o hdm0 hdm1 h1Rm hε₀ hAnn_m
      hΦ₀_cd hΦ₀_maps hΦ₀inv_cd hΦ₀_left hΦ₀_right hMatch hReg
  have hAnn' : {q : Euc4 | d' < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R' ∧
      ‖(euc4ToEuc2Prod q).2‖ < ε₀} ⊆ U₀ := fun _ hq =>
    hAnn_m ⟨hd_le.trans_lt hq.1, hq.2.1.trans_le hR'_le, hq.2.2⟩
  have hMatch' (u : Euc2) (h1 : d' < ‖u‖) (h2 : ‖u‖ < R') :
      D'.disc.extMap (euc2ProdToEuc4 (u, 0)) = Φ₀ (euc2ProdToEuc4 (u, 0)) := by
    have he := congrFun hCore_eq u
    change D'.disc.extMap (euc2ProdToEuc4 (u, 0)) = C.disc.extMap (euc2ProdToEuc4 (u, 0)) at he
    rw [he]; exact hMatch u (hd_le.trans_lt h1) (h2.trans_le hR'_le)
  obtain ⟨a₁, a₄, R₃, ε_bl, G_bl, ha₁_gt, ha₁₄, ha₄1, h1R₃, _, hεbl,
      hG_cd, hG_core, hG_in, hG_out, hG_bij, hG_Ω⟩ :=
    p1bStep2_blend_normalBlock_to_rotW D' hU₀_o hV₀_o (hdm0.trans_le hd_le) hd'1 h1R' hε₀ hAnn'
      hΦ₀_cd hΦ₀_bij hΦ₀_maps hΦ₀inv_cd hΦ₀_left hΦ₀_right hMatch' hDet_pos w θ₀ hθ_cd
      (fun u h1 h2 => (hθ_cs u h1 h2).1) (fun u h1 h2 => (hθ_cs u h1 h2).2)
      hΩ_o (hRng_core.symm ▸ hC_Ω)
  obtain ⟨hdp', htr', hnt', hsi'⟩ := l4Disk_preserve_dp_invariants_of_eqCore orient C D'
    (fun u _ => congrFun hCore_eq u) hGen.dp_open hGen.transverse hGen.no_triple
  have hcore_pt (u : ClosedD2) : D'.disc.core u = C.disc.core u := by
    rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core, hCore_eq]
  have hdp_fin' : {q : ClosedD2 × ClosedD2 | q.1 ≠ q.2 ∧ D'.disc.core q.1 = D'.disc.core q.2}.Finite := by
    simpa only [hcore_pt] using hGen.dp_fin
  exact ⟨w, a₁, a₄, R₃, ε_bl, G_bl, b', D',
    (hdm0.trans_le hd_le).trans ha₁_gt, ha₁₄, ha₄1, h1R₃, hεbl,
    hCore_eq, hRng_core, hRng_fr, ⟨hdp', htr', hnt', hdp_fin'⟩, hsi'.trans hBal,
    hG_cd, fun u hu => (hG_core u hu).trans (congrFun hCore_eq u), hG_in, hG_out, hG_bij, hG_Ω⟩

set_option maxHeartbeats 3200000 in
/-- **Part 2 (`p1bStep3_rodrigues_splice_on_stage6`)**:
Splices blended `(G_bl, D', w)` with `p1bStep2V2_rodSurfaceMap` onto ANY twisted collar chart `Ψ_tw`
matching `Φ_emb ∘ st.surface.chart ∘ swarmNormalGauge h hh ∘ outletChart p .second 1` near `S¹ × {0}`,
yielding a balanced generic `SmoothCap4D b_rod` inside `Ω_star` with:
- exact twisted collar match and smooth null-winding angle lift `θ` on `{d_t < ‖u‖ < R_t}`,
- full avoidance of `Z_avoid` and all Stage-6 `.first` caps `st.cap q` on `{‖u‖ < 1}`,
- finite simple transverse `st.surface.sites.regularInterior` hits ONLY on `{‖u‖ < r_in}`! -/
theorem p1bStep3_rodrigues_splice_on_stage6
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    (st : TowerStage .partiallyCapped) (p : st.surface.sites.sites)
    {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hst_W : st.support ⊆ W_amb)
    {w : ℤ} {a₁ a₄ R₃ ε_bl : ℝ} {G_bl : Euc4 → M}
    {b' : FramedDiskBoundary M K_obs} (D' : SmoothCap4D b')
    (_ha₁0 : 0 < a₁) (_ha₁₄ : a₁ < a₄) (ha₄1 : a₄ < 1) (h1R₃ : 1 < R₃) (hεbl : 0 < ε_bl)
    (hGen' : P1BStep2GenericCap orient D')
    (hBal' : discSelfInterSignSum orient D'.disc = 0)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_bl
      {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < R₃ ∧ ‖(euc4ToEuc2Prod q).2‖ < ε_bl})
    (hG_core : ∀ u : Euc2, ‖u‖ < R₃ →
      G_bl (euc2ProdToEuc4 (u, 0)) = discCoreMap4D D'.disc u)
    (hG_out : ∀ u v : Euc2, a₄ ≤ ‖u‖ → ‖u‖ < R₃ → ‖v‖ < ε_bl →
      G_bl (euc2ProdToEuc4 (u, v)) =
        Φ_emb (st.surface.chart (st.surface.sites.outletChart p.1 .second 1
          (complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u,
            l4Disk_complexMulCLM
              (OAIBridge.circlePow w (radialDirection (complexToEuc2CLE_A8.symm u))).val v))))))
    (hG_bij : ∀ u : Euc2, ‖u‖ < R₃ →
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (G_bl (euc2ProdToEuc4 (u, 0))) ∘ G_bl)
          (euc2ProdToEuc4 (u, 0))))
    {Ω_star Z_avoid : Set M} (hΩ_o : IsOpen Ω_star) (hΩ_K : Disjoint Ω_star K_obs)
    (hD'_Ω : range D'.disc.core ⊆ Ω_star)
    (hZ_cl : IsClosed Z_avoid)
    (hD'_open_Z : Disjoint (D'.disc.core '' {u : ClosedD2 | ‖u.1‖ < 1}) Z_avoid)
    (hBdy_Z : Disjoint (Φ_emb '' (st.surface.outgoingBoundary (p, .second)).support) Z_avoid)
    (hD'_open_st : Disjoint (D'.disc.core '' {u : ClosedD2 | ‖u.1‖ < 1}) (Φ_emb '' st.support))
    (h : st.surface.sites.ambientSurface → unitCircle) (h_sm : ∀ x, SmoothAt h x) (hh : Continuous h)
    (hgen : h ∘ st.surface.sites.generatingCircle p.1 .second = l4BodyPush_localizedCirclePow w)
    {Ψ_tw : Euc4 → M} {U_col : Set Euc4} {V_col : Set M} {Φ_inv : M → Euc4}
    (hUcol_o : IsOpen U_col) (hVcol_o : IsOpen V_col)
    {d_c R_c ε_c : ℝ} (hd_c0 : 0 < d_c) (hd_c1 : d_c < 1) (hR_c1 : 1 < R_c) (hε_c0 : 0 < ε_c)
    (hAnn_U : {q : Euc4 | d_c < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R_c ∧
      ‖(euc4ToEuc2Prod q).2‖ < ε_c} ⊆ U_col)
    (hΨ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_tw U_col)
    (hΨ_bij : ∀ q ∈ U_col, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ_tw q) ∘ Ψ_tw) q))
    (hΨ_maps : MapsTo Ψ_tw U_col V_col)
    (hΦinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_inv V_col)
    (hΦ_left : ∀ q ∈ U_col, Φ_inv (Ψ_tw q) = q)
    (hΦ_right : ∀ y ∈ V_col, Ψ_tw (Φ_inv y) = y)
    (hGerm_tw : Ψ_tw =ᶠ[𝓝ˢ (euc2ProdToEuc4 '' (Metric.sphere (0 : Euc2) 1 ×ˢ {(0 : Euc2)}))]
      (Φ_emb ∘ st.surface.chart ∘ swarmNormalGauge h hh ∘ st.surface.sites.outletChart p.1 .second 1 ∘
        complexTwoToEuc4CLE_A8.symm)) :
    ∃ (b_rod : FramedDiskBoundary M K_obs) (C_rod : SmoothCap4D b_rod)
      (d_t r_in R_t : ℝ) (θ : Euc2 → ℝ),
      d_c ≤ d_t ∧ 0 < d_t ∧ d_t < r_in ∧ r_in < 1 ∧ 1 < R_t ∧ R_t ≤ R_c ∧
      range C_rod.disc.framing ⊆ Ω_star ∧
      P1BStep2GenericCap orient C_rod ∧
      discSelfInterSignSum orient C_rod.disc = 0 ∧
      (∀ u : Euc2, d_t < ‖u‖ → ‖u‖ < R_t →
        C_rod.disc.extMap (euc2ProdToEuc4 (u, 0)) = Ψ_tw (euc2ProdToEuc4 (u, 0))) ∧
      (∀ u : Euc2, d_t < ‖u‖ → ‖u‖ < R_t →
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 (C_rod.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C_rod.disc.extMap)
            (euc2ProdToEuc4 (u, 0)))) ∧
      (∀ u : Euc2, d_t < ‖u‖ → ‖u‖ < R_t →
        0 < LinearMap.det
          (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ C_rod.disc.extMap) (euc2ProdToEuc4 (u, 0)))).toLinearMap) ∧
      ContDiffOn ℝ ∞ θ {u : Euc2 | d_t < ‖u‖ ∧ ‖u‖ < R_t} ∧
      (∀ u : Euc2, d_t < ‖u‖ → ‖u‖ < R_t →
        let A := normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ C_rod.disc.extMap) (euc2ProdToEuc4 (u, 0)))
        Real.cos (θ u) = A (euc2BasisFun 0) 0 /
          Real.sqrt ((A (euc2BasisFun 0) 0) ^ 2 + (A (euc2BasisFun 0) 1) ^ 2) ∧
        Real.sin (θ u) = A (euc2BasisFun 0) 1 /
          Real.sqrt ((A (euc2BasisFun 0) 0) ^ 2 + (A (euc2BasisFun 0) 1) ^ 2)) ∧
      Disjoint (C_rod.disc.core '' {u : ClosedD2 | ‖u.1‖ < 1}) Z_avoid ∧
      (∀ q ∈ st.surface.sites.sites,
        Disjoint (C_rod.disc.core '' {u : ClosedD2 | ‖u.1‖ < 1}) (Φ_emb '' (st.cap q).image)) ∧
      Disjoint (C_rod.disc.core '' {u : ClosedD2 | r_in ≤ ‖u.1‖ ∧ ‖u.1‖ < 1})
        (Φ_emb '' st.surface.image) ∧
      Disjoint (C_rod.disc.core '' {u : ClosedD2 | ‖u.1‖ < r_in})
        (C_rod.disc.core '' {u : ClosedD2 | r_in ≤ ‖u.1‖}) ∧
      {u : ClosedD2 | ‖u.1‖ < r_in ∧ C_rod.disc.core u ∈ Φ_emb '' st.surface.image}.Finite ∧
      (∀ u : ClosedD2, ‖u.1‖ < r_in → C_rod.disc.core u ∈ Φ_emb '' st.surface.image →
        (∀ v : ClosedD2, C_rod.disc.core v = C_rod.disc.core u → v = u) ∧
        ∃ x ∈ st.surface.sites.regularInterior,
          Φ_emb (st.surface.parametrization x) = C_rod.disc.core u ∧
          p1bStep2_surfaceOrientedSign4D orient st.surface Φ_emb
            (fun z : Euc2 => discCoreMap4D C_rod.disc (r_in • z)) (r_in⁻¹ • u.1) x ≠ 0) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let C := st.surface.sites
  have hSurf_W : st.surface.image ⊆ W_amb := st.body.trans hst_W
  -- Step 1: Open bundle chart `O_ch` around `C.zeroSection` mapping into `W_amb`.
  obtain ⟨O₀, hO₀_o, hZ_O₀, hO₀_dif⟩ := st.surface.diffeoOn.extends_to_open C.isCompact_zeroSection
  let O_ch : Set (C.ambientSurface × ℂ) := O₀ ∩ st.surface.chart ⁻¹' W_amb
  have hOch_o : IsOpen O_ch := hO₀_dif.cont.isOpen_inter_preimage hO₀_o hW_open
  have hZ_Och : C.zeroSection ⊆ O_ch := fun z hz =>
    ⟨hZ_O₀ hz, hSurf_W (st.surface.image_eq ▸ mem_image_of_mem _ hz)⟩
  have hOch_dif : DiffeoOn st.surface.chart O_ch := hO₀_dif.mono inter_subset_left
  have hOch_W : st.surface.chart '' O_ch ⊆ W_amb := by rintro _ ⟨z, hz, rfl⟩; exact hz.2
  -- Show the `.second` circle maps into `Ω_star \ Z_avoid` (and matches `D'.core` on `‖u‖ = 1`):
  have hBdy_match : ∀ (u : Euc2) (hu1 : ‖u‖ = 1),
      D'.disc.core ⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩ =
        Φ_emb (st.surface.chart (C.torusInclusion p.1 (circleParam 0,
          radialDirection (complexToEuc2CLE_A8.symm u)), (0 : ℂ))) := by
    intro u hu1
    have h1 := (hG_core u (hu1.symm ▸ h1R₃)).symm.trans (hG_out u 0 (hu1.symm ▸ ha₄1.le) (hu1.symm ▸ h1R₃) (by simpa using hεbl))
    rw [discCoreMap4D_eq_core D'.disc ⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩] at h1
    rw [h1]
    have hz : complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u, (0 : Euc2))) =
        (complexToEuc2CLE_A8.symm u, 0) := by
      apply Prod.ext <;> simp [complexTwoToEuc4CLE_A8]
    simp only [map_zero, hz]
    rw [C.outletChart_base .second p.1 1 (complexToEuc2CLE_A8.symm u)]
    simp [complexToEuc2CLE_A8_symm_norm, hu1, HandleSites.generatingCircle,
      TorusFactor.coordinateCircle, circleParam_zero]
  have hBdy_in_O : ∀ θ : unitCircle,
      (C.torusInclusion p.1 (circleParam 0, θ), (0 : ℂ)) ∈ O_ch := fun θ =>
    hZ_Och ⟨C.torus_mem_surface p.2 _ (axes_subset_puncturedTorus
      (by simpa [TorusFactor.coordinateCircle, circleParam_zero] using coordinateCircle_axes .second θ)), rfl⟩
  have hBdy_in_ΩZ : ∀ θ : unitCircle,
      Φ_emb (st.surface.chart (C.torusInclusion p.1 (circleParam 0, θ), (0 : ℂ))) ∈ Ω_star \ Z_avoid := by
    intro θ
    let u : Euc2 := complexToEuc2CLE_A8 θ.val
    have hu1 : ‖u‖ = 1 := by simp [u, complexToEuc2CLE_A8_norm, unitSphere.unit θ]
    have hrad : radialDirection (complexToEuc2CLE_A8.symm u) = θ := by
      simp [u, radialDirection_at]
    have hpt : Φ_emb (st.surface.chart (C.torusInclusion p.1 (circleParam 0, θ), (0 : ℂ))) =
        D'.disc.core ⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩ := by
      rw [hBdy_match u hu1, hrad]
    have hsup : Φ_emb (st.surface.chart (C.torusInclusion p.1 (circleParam 0, θ), (0 : ℂ))) ∈
        Φ_emb '' (st.surface.outgoingBoundary (p, .second)).support := by
      refine ⟨st.surface.parametrization (C.generatingCircle p.1 .second θ), ?_, ?_⟩
      · rw [FramedCircle.image_eq_range_circle, st.surface.circle_outgoingBoundary]
        exact ⟨θ, rfl⟩
      · simp [FramedSurface.parametrization, HandleSites.generatingCircle,
          TorusFactor.coordinateCircle, circleParam_zero]
    exact ⟨hpt ▸ hD'_Ω (mem_range_self _), Set.disjoint_left.mp hBdy_Z hsup⟩
  -- Step 2: Uniform tube radius `δ_O` for `O_ch ∩ (Φ_emb ∘ st.surface.chart)⁻¹ (Ω_star \ Z_avoid)`
  -- and arc tube radius `δ_arc` avoiding all `.first` caps `K_caps`:
  have hΦst_cont : ContinuousOn (Φ_emb ∘ st.surface.chart) O_ch :=
    (hΦ_cd.continuousOn.mono hOch_W).comp hOch_dif.cont (fun _ hz => mem_image_of_mem _ hz)
  let O_ΩZ : Set (C.ambientSurface × ℂ) := O_ch ∩ (Φ_emb ∘ st.surface.chart) ⁻¹' (Ω_star \ Z_avoid)
  have hOΩZ_o : IsOpen O_ΩZ := hΦst_cont.isOpen_inter_preimage hOch_o (hΩ_o.sdiff hZ_cl)
  obtain ⟨δ_O, hδO_pos, hδO_lt, hδO_sub⟩ :=
    ft02b_exists_torus_tube_radius C p.2 hOΩZ_o fun θ => ⟨hBdy_in_O θ, hBdy_in_ΩZ θ⟩
  let K_caps : Set M := Φ_emb '' ⋃ q ∈ C.sites, (st.cap q).image
  have hKcaps_cl : IsClosed K_caps := by
    have hKc : IsCompact (⋃ q ∈ C.sites, (st.cap q).image) :=
      C.finite.isCompact_biUnion fun q _ => (st.cap q).isCompact_image
    have hsub : (⋃ q ∈ C.sites, (st.cap q).image) ⊆ W_amb :=
      iUnion₂_subset fun q hq => ((st.caps rfl hq).trans st.nostrict).trans hst_W
    exact (hKc.image_of_continuousOn (hΦ_cd.continuousOn.mono hsub)).isClosed
  let O_arc : Set (C.ambientSurface × ℂ) := O_ch ∩ (Φ_emb ∘ st.surface.chart) ⁻¹' K_capsᶜ
  have hOarc_o : IsOpen O_arc := hΦst_cont.isOpen_inter_preimage hOch_o hKcaps_cl.isOpen_compl
  obtain ⟨δ_arc, hδarc_pos, _, hδarc_sub⟩ :=
    ft02b_exists_arc_tube_radius C p.2 hOarc_o fun t ht => ⟨hBdy_in_O (circleParam t), by
      rintro ⟨y, hy, hEq⟩
      rcases mem_iUnion₂.mp hy with ⟨q, hq, hyq⟩
      have hsubq : (st.cap q).image ⊆ W_amb := ((st.caps rfl hq).trans st.nostrict).trans hst_W
      have hyEq := hΦ_inj (hsubq hyq) (hBdy_in_O (circleParam t)).2 hEq
      exact ft02b_arc_disj_all_first_caps st p t ht q hq (by
        have hch : st.surface.parametrization (C.generatingCircle p.1 .second (circleParam t)) = y := by
          simpa [FramedSurface.parametrization, HandleSites.generatingCircle,
            TorusFactor.coordinateCircle, circleParam_zero] using hyEq.symm
        exact hch ▸ hyq)⟩
  -- Step 3: Pick `r₀ < 1` strictly past `a₄`, `7/8`, `1 - δ_O / 4`, and ALL double points of `D'`.
  let DPfin : Finset (ClosedD2 × ClosedD2) := hGen'.dp_fin.toFinset
  let r_base : ℝ := max (max a₄ (7 / 8 : ℝ)) (1 - δ_O / 4)
  let r_dp : ℝ := (insert r_base (DPfin.image fun q => max ‖q.1.1‖ ‖q.2.1‖)).max'
    (Finset.insert_nonempty _ _)
  have hrbase_lt1 : r_base < 1 := max_lt (max_lt ha₄1 (by norm_num)) (by linarith)
  have hrdp_lt1 : r_dp < 1 := by
    rw [Finset.max'_lt_iff]; intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxim
    · exact hrbase_lt1
    · rcases Finset.mem_image.mp hxim with ⟨q, hq, rfl⟩
      have hq' := hGen'.dp_fin.mem_toFinset.mp hq
      have hopen := hGen'.dp_open q.1.1 q.1.2 q.2.1 q.2.2 (fun h => hq'.1 (Subtype.ext h))
        (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hq'.2)
      exact max_lt hopen.1 hopen.2
  have hrdp_ge_base : r_base ≤ r_dp := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  let r₀ : ℝ := (r_dp + 1) / 2
  have hr₀_gt_dp : r_dp < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt1 : r₀ < 1 := by dsimp [r₀]; linarith
  have hr₀_gt_a4 : a₄ < r₀ := ((le_max_left _ _).trans ((le_max_left _ _).trans hrdp_ge_base)).trans_lt hr₀_gt_dp
  have hr₀_gt_78 : (7 / 8 : ℝ) < r₀ := ((le_max_right _ _).trans ((le_max_left _ _).trans hrdp_ge_base)).trans_lt hr₀_gt_dp
  have hr₀_gt_δO : 1 - δ_O / 4 < r₀ := ((le_max_right _ _).trans hrdp_ge_base).trans_lt hr₀_gt_dp
  have hDP_lt_r₀ : ∀ x y : ClosedD2, x ≠ y → D'.disc.core x = D'.disc.core y →
      ‖x.1‖ < r₀ ∧ ‖y.1‖ < r₀ := by
    intro x y hne hEq
    have hmem : max ‖x.1‖ ‖y.1‖ ∈ insert r_base (DPfin.image fun q => max ‖q.1.1‖ ‖q.2.1‖) :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(x, y), hGen'.dp_fin.mem_toFinset.mpr ⟨hne, hEq⟩, rfl⟩)
    have hle : max ‖x.1‖ ‖y.1‖ ≤ r_dp := Finset.le_max' _ _ hmem
    exact ⟨((le_max_left _ _).trans hle).trans_lt hr₀_gt_dp,
      ((le_max_right _ _).trans hle).trans_lt hr₀_gt_dp⟩
  -- Compact inner disk `K_in := D'.core '' {‖u‖ ≤ r₀}` avoids the boundary circle:
  let K_in : Set M := D'.disc.core '' {u : ClosedD2 | ‖u.1‖ ≤ r₀}
  have hKin_cl : IsClosed K_in :=
    ((isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const).isCompact.image
      D'.disc.core.continuous).isClosed
  let O_core : Set (C.ambientSurface × ℂ) := O_ch ∩ (Φ_emb ∘ st.surface.chart) ⁻¹' K_inᶜ
  have hOcore_o : IsOpen O_core := hΦst_cont.isOpen_inter_preimage hOch_o hKin_cl.isOpen_compl
  obtain ⟨δ_core, hδcore_pos, _, hδcore_sub⟩ :=
    ft02b_exists_torus_tube_radius C p.2 hOcore_o fun θ => ⟨hBdy_in_O θ, by
      rintro ⟨u, hu_le, huEq⟩
      let w₁ : Euc2 := complexToEuc2CLE_A8 θ.val
      have hw₁1 : ‖w₁‖ = 1 := by simp [w₁, complexToEuc2CLE_A8_norm, unitSphere.unit θ]
      have hrad : radialDirection (complexToEuc2CLE_A8.symm w₁) = θ := by simp [w₁, radialDirection_at]
      let q_bdy : attachingRegion :=
        ⟨(⟨w₁, mem_closedBall_zero_iff.mpr hw₁1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
         mem_sphere_zero_iff_norm.mpr hw₁1⟩
      have hEqb : D'.disc.core u = b'.map q_bdy := by
        rw [huEq, ← hrad]
        change Φ_emb (st.surface.chart _) = _
        rw [← hBdy_match w₁ hw₁1]
        exact D'.disc.agrees_boundary q_bdy
      exact Set.disjoint_left.mp D'.open_disj_bdy
        ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr (hu_le.trans_lt hr₀_lt1), hEqb⟩
        ⟨q_bdy, rfl⟩⟩
  -- Step 4: Find germ radius `δ_germ` where `hGerm_tw` holds around `S¹ × {0}`:
  obtain ⟨U_g, hUg_nhds, hUg_eq⟩ := Filter.eventually_iff_exists_mem.mp hGerm_tw
  obtain ⟨U_g', hUg'_o, hSph_Ug', hUg'_sub⟩ := _root_.mem_nhdsSet_iff_exists.mp hUg_nhds
  have hSph_cpt : IsCompact (euc2ProdToEuc4 '' (Metric.sphere (0 : Euc2) 1 ×ˢ {(0 : Euc2)})) :=
    ((isCompact_sphere (0 : Euc2) 1).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  obtain ⟨δ_g, hδg_pos, hδg_sub⟩ := hSph_cpt.exists_thickening_subset_open hUg'_o hSph_Ug'
  -- Step 5: Choose splice parameters `s_b, s_a, r_lo, r_in, R₁, R₂, r_hi, ρ` with ZERO circularity!
  let s_b : ℝ := min ((1 - r₀) / 2) (min (1 / 16) (min (δ_core / 2) (min (δ_arc / 2)
    (min (1 - d_c) (min (R_c - 1) (min (R₃ - 1) (δ_g / 2)))))))
  have hsb_pos : 0 < s_b := lt_min (by linarith) (lt_min (by norm_num) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (by positivity)))))))
  have hsb_r0 : s_b ≤ (1 - r₀) / 2 := min_le_left _ _
  have hsb_16 : s_b ≤ 1 / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hsb_core : s_b ≤ δ_core / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsb_arc : s_b ≤ δ_arc / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsb_dc : s_b ≤ 1 - d_c := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hsb_Rc : s_b ≤ R_c - 1 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hsb_R3 : s_b ≤ R₃ - 1 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have hsb_dg : s_b ≤ δ_g / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
  let s_a : ℝ := s_b / 2
  have hsa_pos : 0 < s_a := half_pos hsb_pos
  have hab : s_a < s_b := half_lt_self hsb_pos
  let r_lo : ℝ := r₀
  have hrlo_lt_sb : r_lo < 1 - s_b := by dsimp [r_lo]; linarith
  have hrlo_pos : 0 < r_lo := by dsimp [r_lo]; linarith
  let r_in : ℝ := 1 - s_a / 2
  have hrin_gt_sa : 1 - s_a < r_in := by dsimp [r_in]; linarith
  have hrin_lt1 : r_in < 1 := by dsimp [r_in]; linarith
  let R₁ : ℝ := 1 + s_a / 4
  let R₂ : ℝ := 1 + 3 * s_a / 8
  let r_hi : ℝ := 1 + 7 * s_a / 16
  have h1R1 : 1 < R₁ := by dsimp [R₁]; linarith
  have hR1R2 : R₁ < R₂ := by dsimp [R₁, R₂]; linarith
  have hR2rhi : R₂ < r_hi := by dsimp [R₂, r_hi]; linarith
  have hrhi_lt_sa : r_hi < 1 + s_a / 2 := by dsimp [r_hi]; linarith
  let ρ : ℝ := min (ε_bl / 2) (min (δ_O / 4) (1 / 32))
  have hρ_pos : 0 < ρ := lt_min (half_pos hεbl) (lt_min (by positivity) (by norm_num))
  have hρ_εbl : ρ < ε_bl := (min_le_left _ _).trans_lt (half_lt_self hεbl)
  have hρ_δO : ρ ≤ δ_O / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ_32 : ρ ≤ 1 / 32 := (min_le_right _ _).trans (min_le_right _ _)
  -- Verify `rodBundleMap` lands in `O_ΩZ ⊆ O_ch` on `{r_lo < ‖u‖ < r_hi}`!
  have hInO_ann : ∀ z : Euc4, r_lo < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < r_hi →
      p1bStep2V2_rodBundleMap C p.1 w s_a s_b ρ z ∈ O_ΩZ := by
    intro z h1 h2
    have hbd := p1bStep2V2_rodCoords_bounds w s_a s_b hρ_pos z
    have habs : |1 - ‖(euc4ToEuc2Prod z).1‖| < δ_O / 2 := by
      rw [abs_lt]; constructor <;> linarith [h1, h2, hr₀_gt_δO, hsb_r0]
    exact hδO_sub _ _ _ (hbd.1.trans (by linarith)) (hbd.2.trans (by linarith))
  have hsmall_rod : max |1 - r_lo| |1 - r_hi| + ρ ≤ 1 / 4 := by
    have h1 : |1 - r_lo| < 1 / 8 := by rw [abs_lt]; constructor <;> linarith
    have h2 : |1 - r_hi| < 1 / 8 := by rw [abs_lt]; constructor <;> linarith
    have hmax : max |1 - r_lo| |1 - r_hi| ≤ 1 / 8 := max_le h1.le h2.le
    linarith
  obtain ⟨hRod_cd, hRod_reg⟩ := p1bStep2V2_rodSurfaceMap_smooth_and_reg st.surface hW_open
    hΦ_cd hΦ_reg hOch_o hOch_dif hOch_W p.2 w hρ_pos hrlo_pos (by linarith) hsmall_rod
    (fun z h1 h2 => (hInO_ann z h1 h2).1)
  -- Step 6: Global smooth spliced map `G_glob : Euc4 → M`!
  let G_glob : Euc4 → M := fun z =>
    let u := (euc4ToEuc2Prod z).1
    let v := (euc4ToEuc2Prod z).2
    if ‖u‖ ≤ 1 - s_b then
      G_bl (euc2ProdToEuc4 (u, p1bStep2_euc2BallDiffeo 0 ρ v))
    else
      p1bStep2V2_rodSurfaceMap st.surface Φ_emb p.1 w s_a s_b ρ
        (euc2ProdToEuc4 (p1bStep2V2_clampRad R₁ R₂ u, v))
  have hGglob_eq_rod : ∀ z : Euc4, r_lo < ‖(euc4ToEuc2Prod z).1‖ →
      G_glob z = p1bStep2V2_rodSurfaceMap st.surface Φ_emb p.1 w s_a s_b ρ
        (euc2ProdToEuc4 (p1bStep2V2_clampRad R₁ R₂ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) := by
    intro z hlo
    set u := (euc4ToEuc2Prod z).1; set v := (euc4ToEuc2Prod z).2
    dsimp only [G_glob]; split_ifs with hle
    · have hu_ne : u ≠ 0 := norm_pos_iff.mp (hrlo_pos.trans hlo)
      have hcl : p1bStep2V2_clampRad R₁ R₂ u = u :=
        p1bStep2V2_clampRad_eq_id hR1R2 hu_ne (hle.trans (by linarith))
      rw [hcl]
      have hvb_lt : ‖p1bStep2_euc2BallDiffeo 0 ρ v‖ < ε_bl := by
        have h1 := p1bStep2_euc2BallDiffeo_mem_ball 0 hρ_pos v
        rw [Metric.mem_ball, dist_zero_right] at h1; exact h1.trans hρ_εbl
      rw [hG_out u (p1bStep2_euc2BallDiffeo 0 ρ v) (by linarith) (by linarith) hvb_lt]
      simp only [p1bStep2V2_rodSurfaceMap]
      rw [p1bStep2V2_rodBundleMap_eq_untwisted_of_le C p.1 w hab _ (by simpa using hle)]
      have hsymm : complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u,
          l4Disk_complexMulCLM (OAIBridge.circlePow w (radialDirection (complexToEuc2CLE_A8.symm u))).val
            (p1bStep2_euc2BallDiffeo 0 ρ v))) =
          (complexToEuc2CLE_A8.symm u, complexToEuc2CLE_A8.symm
            (l4Disk_complexMulCLM (OAIBridge.circlePow w (radialDirection (complexToEuc2CLE_A8.symm u))).val
              (p1bStep2_euc2BallDiffeo 0 ρ v))) := by
        apply Prod.ext <;> simp [complexTwoToEuc4CLE_A8]
      rw [hsymm]; simp [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
    · rfl
  have hGglob_eq_bl : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ < 1 - s_b →
      G_glob z = G_bl (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, p1bStep2_euc2BallDiffeo 0 ρ (euc4ToEuc2Prod z).2)) := by
    intro z hlt; dsimp only [G_glob]; exact ite_eq_left_iff.mpr fun h => absurd hlt.le h
  have hGglob_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_glob := by
    intro z₀
    by_cases hlt : ‖(euc4ToEuc2Prod z₀).1‖ < 1 - s_b
    · let Φ_in : Euc4 → Euc4 := fun z =>
        euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, p1bStep2_euc2BallDiffeo 0 ρ (euc4ToEuc2Prod z).2)
      have hΦin_cd : ContDiff ℝ ∞ Φ_in :=
        contDiff_euc2ProdToEuc4.comp ((contDiff_fst.comp contDiff_euc4ToEuc2Prod).prodMk
          ((p1bStep2_euc2BallDiffeo_contDiff 0 ρ).comp (contDiff_snd.comp contDiff_euc4ToEuc2Prod)))
      have hO : IsOpen {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 - s_b} :=
        isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const
      have hU_bl : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < R₃ ∧ ‖(euc4ToEuc2Prod q).2‖ < ε_bl} :=
        (isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).inter
          (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const)
      have hvb0 : ‖p1bStep2_euc2BallDiffeo 0 ρ (euc4ToEuc2Prod z₀).2‖ < ε_bl := by
        have h1 := p1bStep2_euc2BallDiffeo_mem_ball 0 hρ_pos (euc4ToEuc2Prod z₀).2
        rw [Metric.mem_ball, dist_zero_right] at h1; exact h1.trans hρ_εbl
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (G_bl ∘ Φ_in) z₀ :=
        (hG_cd.contMDiffAt (hU_bl.mem_nhds ⟨by simpa [Φ_in] using hlt.trans (by linarith),
          by simpa [Φ_in] using hvb0⟩)).comp z₀ hΦin_cd.contDiffAt.contMDiffAt
      exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem (hO.mem_nhds hlt) fun z hz => hGglob_eq_bl z hz)
    · have hlo : r_lo < ‖(euc4ToEuc2Prod z₀).1‖ := by linarith [not_lt.mp hlt]
      let Φ_out : Euc4 → Euc4 := fun z =>
        euc2ProdToEuc4 (p1bStep2V2_clampRad R₁ R₂ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
      have hO : IsOpen {z : Euc4 | r_lo < ‖(euc4ToEuc2Prod z).1‖} :=
        isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm
      have hu0_ne : (euc4ToEuc2Prod z₀).1 ≠ 0 := norm_pos_iff.mp (hrlo_pos.trans hlo)
      have hcl_at : ContDiffAt ℝ ∞ (p1bStep2V2_clampRad R₁ R₂) (euc4ToEuc2Prod z₀).1 :=
        (p1bStep2V2_clampRad_contDiffOn (R_1 := R₁) (R_2 := R₂)).contDiffAt (isOpen_ne.mem_nhds hu0_ne)
      have hfst_cd : ContDiffAt ℝ ∞ (fun z : Euc4 => p1bStep2V2_clampRad R₁ R₂ (euc4ToEuc2Prod z).1) z₀ :=
        ContDiffAt.comp (g := p1bStep2V2_clampRad R₁ R₂) (f := fun z : Euc4 => (euc4ToEuc2Prod z).1)
          z₀ hcl_at (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffAt
      have hΦout_cd : ContDiffAt ℝ ∞ Φ_out z₀ :=
        ContDiffAt.comp (g := euc2ProdToEuc4) z₀ contDiff_euc2ProdToEuc4.contDiffAt
          (hfst_cd.prodMk (contDiff_snd.comp contDiff_euc4ToEuc2Prod).contDiffAt)
      have hcl_bd := p1bStep2V2_clampRad_norm_bounds (by linarith) hR1R2 hu0_ne
      have hAnn_o : IsOpen {z : Euc4 | r_lo < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < r_hi} :=
        (isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm).inter
          (isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const)
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (p1bStep2V2_rodSurfaceMap st.surface Φ_emb p.1 w s_a s_b ρ ∘ Φ_out) z₀ :=
        (hRod_cd.contMDiffAt (hAnn_o.mem_nhds ⟨by simpa [Φ_out] using lt_of_lt_of_le (lt_min hlo (by linarith)) hcl_bd.1,
          by simpa [Φ_out] using hcl_bd.2.trans_lt hR2rhi⟩)).comp z₀ hΦout_cd.contMDiffAt
      exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem (hO.mem_nhds hlo) fun z hz => hGglob_eq_rod z hz)
  have hGglob_eq_rod_near : ∀ u : Euc2, r_lo < ‖u‖ → ‖u‖ < R₁ →
      G_glob =ᶠ[𝓝 (euc2ProdToEuc4 (u, 0))] p1bStep2V2_rodSurfaceMap st.surface Φ_emb p.1 w s_a s_b ρ := by
    intro u h1 h2
    have hO : IsOpen {z : Euc4 | r_lo < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < R₁} :=
      (isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm).inter
        (isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const)
    filter_upwards [hO.mem_nhds ⟨by simpa using h1, by simpa using h2⟩] with z hz
    rw [hGglob_eq_rod z hz.1,
      p1bStep2V2_clampRad_eq_id hR1R2 (norm_pos_iff.mp (hrlo_pos.trans hz.1)) hz.2.le,
      euc2ProdToEuc4_euc4ToEuc2Prod]
  have hGglob_bij : ∀ u : Euc2, ‖u‖ < R₁ →
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (G_glob (euc2ProdToEuc4 (u, 0))) ∘ G_glob)
          (euc2ProdToEuc4 (u, 0))) := by
    intro u hu
    by_cases hlt : ‖u‖ < 1 - s_b
    · let Φ_in : Euc4 → Euc4 := fun z =>
        euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, p1bStep2_euc2BallDiffeo 0 ρ (euc4ToEuc2Prod z).2)
      have hO : IsOpen {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 - s_b} :=
        isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const
      have hev : (chartAt Euc4 (G_glob (euc2ProdToEuc4 (u, 0))) ∘ G_glob) =ᶠ[𝓝 (euc2ProdToEuc4 (u, 0))]
          (chartAt Euc4 (G_bl (euc2ProdToEuc4 (u, 0))) ∘ G_bl) ∘ Φ_in := by
        have h0 : G_glob (euc2ProdToEuc4 (u, 0)) = G_bl (euc2ProdToEuc4 (u, 0)) := by
          rw [hGglob_eq_bl _ (by simpa using hlt)]
          simp [euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep2_euc2BallDiffeo_zero]
        rw [h0]
        filter_upwards [hO.mem_nhds (by simpa using hlt)] with z hz
        exact congrArg _ (hGglob_eq_bl z hz)
      rw [hev.fderiv_eq]
      have hU_bl : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < R₃ ∧ ‖(euc4ToEuc2Prod q).2‖ < ε_bl} :=
        (isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).inter
          (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const)
      have hGbl_d : DifferentiableAt ℝ (chartAt Euc4 (G_bl (euc2ProdToEuc4 (u, 0))) ∘ G_bl) (euc2ProdToEuc4 (u, 0)) :=
        (contMDiffAt_iff_contDiffAt.mp
          ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
            (hG_cd.contMDiffAt (hU_bl.mem_nhds ⟨by simpa using hlt.trans (by linarith), by simpa using hεbl⟩)))).differentiableAt (by simp)
      have hΦin_d : HasFDerivAt Φ_in (euc2ProdToEuc4CLM.comp (euc4FstCLM.prod
          ((fderiv ℝ (p1bStep2_euc2BallDiffeo 0 ρ) 0).comp euc4SndCLM))) (euc2ProdToEuc4 (u, 0)) := by
        have hsnd0 : euc4SndCLM (euc2ProdToEuc4 (u, 0)) = 0 := by
          simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
        have hb : HasFDerivAt (p1bStep2_euc2BallDiffeo 0 ρ) (fderiv ℝ (p1bStep2_euc2BallDiffeo 0 ρ) 0)
            (euc4SndCLM (euc2ProdToEuc4 (u, 0))) := by
          rw [hsnd0]; exact ((p1bStep2_euc2BallDiffeo_contDiff 0 ρ).differentiable (by simp) 0).hasFDerivAt
        exact euc2ProdToEuc4CLM.hasFDerivAt.comp _ (euc4FstCLM.hasFDerivAt.prodMk
          (hb.comp (euc2ProdToEuc4 (u, 0)) euc4SndCLM.hasFDerivAt))
      have hΦin_0 : Φ_in (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
        simp [Φ_in, euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep2_euc2BallDiffeo_zero]
      have hcomp_d := (hΦin_0 ▸ hGbl_d.hasFDerivAt).comp (euc2ProdToEuc4 (u, 0)) hΦin_d
      rw [hΦin_0] at hcomp_d
      rw [hcomp_d.fderiv]
      have hL_bij : Function.Bijective (euc2ProdToEuc4CLM.comp (euc4FstCLM.prod
          ((fderiv ℝ (p1bStep2_euc2BallDiffeo 0 ρ) 0).comp euc4SndCLM))) := by
        let L_in : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (euc4FstCLM.prod
          ((fderiv ℝ (p1bStep2_euc2BallDiffeo 0 ρ) 0).comp euc4SndCLM))
        have hLin_apply : ∀ z : Euc4, L_in z =
            euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, fderiv ℝ (p1bStep2_euc2BallDiffeo 0 ρ) 0 (euc4ToEuc2Prod z).2) :=
          fun _ => rfl
        have hinj : Injective L_in := fun x y hxy => by
          rw [hLin_apply, hLin_apply] at hxy
          have hp := congrArg euc4ToEuc2Prod hxy
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hp
          have h1 := (Prod.mk.inj hp).1
          have h2 := (p1bStep2_euc2BallDiffeo_bijective_fderiv 0 hρ_pos 0).1 (Prod.mk.inj hp).2
          rw [← euc2ProdToEuc4_euc4ToEuc2Prod x, ← euc2ProdToEuc4_euc4ToEuc2Prod y, Prod.ext h1 h2]
        exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      exact (hG_bij u (hlt.trans (by linarith))).comp hL_bij
    · have hlo : r_lo < ‖u‖ := by linarith [not_lt.mp hlt]
      have hev := hGglob_eq_rod_near u hlo hu
      have h0 := hev.self_of_nhds
      rw [h0, (hev.fun_comp (chartAt Euc4 _)).fderiv_eq]
      exact hRod_reg u hlo (hu.trans (by linarith))
  -- Core formula on `‖u‖ ≤ 1 - s_b` and `r_lo < ‖u‖ < R₁`:
  have hGglob_core_le : ∀ u : Euc2, ‖u‖ ≤ 1 - s_b →
      G_glob (euc2ProdToEuc4 (u, 0)) = discCoreMap4D D'.disc u := fun u hu => by
    dsimp only [G_glob]
    rw [ite_eq_left_iff.mpr fun h => absurd (by simpa using hu) h]
    simp [euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep2_euc2BallDiffeo_zero, hG_core u (hu.trans_lt (by linarith))]
  have hGglob_core_ann : ∀ u : Euc2, r_lo < ‖u‖ → ‖u‖ < R₁ →
      G_glob (euc2ProdToEuc4 (u, 0)) = p1bStep2V2_rodSurfaceMap st.surface Φ_emb p.1 w s_a s_b ρ (euc2ProdToEuc4 (u, 0)) :=
    fun u h1 h2 => (hGglob_eq_rod_near u h1 h2).self_of_nhds
  -- Step 7: Build `C_rod` via `p1bStep2_smoothCap_of_global_extMap`!
  have hAnn_inj_all : InjOn (fun u : Euc2 => G_glob (euc2ProdToEuc4 (u, 0)))
      {u : Euc2 | r_lo < ‖u‖ ∧ ‖u‖ < R₁} := fun u₁ hu₁ u₂ hu₂ hEq => by
    dsimp only at hEq
    rw [hGglob_core_ann u₁ hu₁.1 hu₁.2, hGglob_core_ann u₂ hu₂.1 hu₂.2] at hEq
    have hb1 := (hInO_ann (euc2ProdToEuc4 (u₁, 0)) (by simpa using hu₁.1) (by simpa using hu₁.2.trans (by linarith))).1
    have hb2 := (hInO_ann (euc2ProdToEuc4 (u₂, 0)) (by simpa using hu₂.1) (by simpa using hu₂.2.trans (by linarith))).1
    have hch := hΦ_inj (hOch_W ⟨_, hb1, rfl⟩) (hOch_W ⟨_, hb2, rfl⟩) hEq
    have hbm := hOch_dif.injOn hb1 hb2 hch
    exact p1bStep2V2_rodBundleMap_core_injOn C p.2 w hsa_pos hab (by linarith) (by linarith : 1 - r_lo < 1 / 4)
      ⟨by linarith [hu₁.1], hu₁.2.trans (by linarith)⟩
      ⟨by linarith [hu₂.1], hu₂.2.trans (by linarith)⟩ hbm
  let d_i : ℝ := (r_lo + (1 - s_b)) / 2
  have hdi_gt_rlo : r_lo < d_i := by dsimp [d_i]; linarith
  have hdi_lt_sb : d_i < 1 - s_b := by dsimp [d_i]; linarith
  have hBdy_glob_eq : ∀ (w₁ : Euc2) (hw₁ : ‖w₁‖ = 1),
      G_glob (euc2ProdToEuc4 (w₁, 0)) = D'.disc.core ⟨w₁, mem_closedBall_zero_iff.mpr hw₁.le⟩ := fun w₁ hw₁ => by
    rw [hGglob_core_ann w₁ (by linarith) (by linarith), hBdy_match w₁ hw₁]
    simp only [p1bStep2V2_rodSurfaceMap, p1bStep2V2_rodBundleMap, p1bStep2V2_rodCoords,
      euc4ToEuc2Prod_euc2ProdToEuc4, hw₁, sub_self, zero_mul, p1bStep2_euc2BallDiffeo_zero,
      map_zero, PiLp.zero_apply, add_zero, toComplex_zero, Complex.ofReal_zero]; rfl
  obtain ⟨ρ_th, b_rod, C_rod, hρth_pos, hρth_le1, hCrod_ext, hCrod_Ω⟩ :=
    p1bStep2_smoothCap_of_global_extMap G_glob hGglob_cd (d_i := d_i) (by linarith)
      (fun u hu => hGglob_bij u ((mem_closedBall_zero_iff.mp hu).trans_lt h1R1))
      (hAnn_inj_all.mono (show {u : Euc2 | d_i ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ⊆ {u : Euc2 | r_lo < ‖u‖ ∧ ‖u‖ < R₁} from
        fun u hu => ⟨hdi_gt_rlo.trans_le hu.1, hu.2.trans_lt h1R1⟩))
      (by
        rintro u hu ⟨w₁, hw₁, hEq⟩
        dsimp only at hEq
        have hw₁1 : ‖w₁‖ = 1 := mem_sphere_zero_iff_norm.mp hw₁
        rw [hBdy_glob_eq w₁ hw₁1, hGglob_core_le u (hu.trans hdi_lt_sb.le),
          discCoreMap4D_eq_core D'.disc ⟨u, mem_closedBall_zero_iff.mpr (hu.trans (by linarith))⟩] at hEq
        let q_bdy : attachingRegion :=
          ⟨(⟨w₁, mem_closedBall_zero_iff.mpr hw₁1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
           mem_sphere_zero_iff_norm.mpr hw₁1⟩
        exact Set.disjoint_left.mp D'.open_disj_bdy
          ⟨(⟨u, mem_closedBall_zero_iff.mpr (hu.trans (by linarith))⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
            mem_ball_zero_iff.mpr (hu.trans_lt (by linarith)), hEq.symm.trans (D'.disc.agrees_boundary q_bdy)⟩
          ⟨q_bdy, rfl⟩)
      hΩ_o hΩ_K (by
        rintro _ ⟨u, hu, rfl⟩
        dsimp only
        have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
        by_cases hle : ‖u‖ ≤ 1 - s_b
        · rw [hGglob_core_le u hle, discCoreMap4D_eq_core D'.disc ⟨u, hu⟩]
          exact hD'_Ω (mem_range_self _)
        · rw [hGglob_core_ann u (by linarith) (hu1.trans_lt h1R1)]
          exact (hInO_ann (euc2ProdToEuc4 (u, 0)) (by simpa using (show r_lo < ‖u‖ by linarith))
            (by simpa using hu1.trans_lt (by linarith))).2.1)
  have hCrod_core_eq : ∀ u : Euc2, discCoreMap4D C_rod.disc u = G_glob (euc2ProdToEuc4 (u, 0)) := fun u => by
    change C_rod.disc.extMap (euc2ProdToEuc4 (u, 0)) = _
    rw [hCrod_ext]; simp [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hCrod_core_pt : ∀ u : ClosedD2, C_rod.disc.core u = G_glob (euc2ProdToEuc4 (u.1, 0)) := fun u => by
    rw [← discCoreMap4D_eq_core, hCrod_core_eq]
  -- Step 8: Show `C_rod` on `{1 - s_b ≤ ‖u‖ ≤ 1}` avoids `K_in` and `Z_avoid`, so `C_rod`'s double points
  -- are IDENTICAL to `D'`'s double points (all inside `{‖u‖ < r₀}`), preserving generic & balanced!
  have hOuter_avoid_Kin : ∀ u : Euc2, 1 - s_b ≤ ‖u‖ → ‖u‖ ≤ 1 → G_glob (euc2ProdToEuc4 (u, 0)) ∉ K_in := by
    intro u h1 h2
    rw [hGglob_core_ann u (by linarith) (h2.trans_lt h1R1)]
    have hbd := p1bStep2V2_rodCoords_core_bounds w s_a s_b ρ u
    have habs : |1 - ‖u‖| < δ_core := by rw [abs_lt]; constructor <;> linarith
    exact (hδcore_sub _ _ _ (hbd.1.trans_lt habs) (hbd.2.trans_lt habs)).2
  have hDP_iff : ∀ u v : ClosedD2, (u ≠ v ∧ C_rod.disc.core u = C_rod.disc.core v) ↔
      (u ≠ v ∧ D'.disc.core u = D'.disc.core v) := by
    intro u v; constructor
    · rintro ⟨hne, hEq⟩
      rw [hCrod_core_pt, hCrod_core_pt] at hEq
      have hboth : ‖u.1‖ ≤ r₀ ∧ ‖v.1‖ ≤ r₀ := by
        by_contra hnot
        have hcase : ∀ a b : ClosedD2, a ≠ b → G_glob (euc2ProdToEuc4 (a.1, 0)) = G_glob (euc2ProdToEuc4 (b.1, 0)) →
            r₀ < ‖a.1‖ → False := by
          intro a b hab' hE ha_gt
          by_cases hb_gt : r₀ < ‖b.1‖
          · exact hab' (Subtype.ext (hAnn_inj_all ⟨ha_gt, (mem_closedBall_zero_iff.mp a.2).trans_lt h1R1⟩
              ⟨hb_gt, (mem_closedBall_zero_iff.mp b.2).trans_lt h1R1⟩ hE))
          · have hb_le : ‖b.1‖ ≤ r₀ := not_lt.mp hb_gt
            by_cases ha_sb : ‖a.1‖ ≤ 1 - s_b
            · rw [hGglob_core_le a.1 ha_sb, hGglob_core_le b.1 (hb_le.trans (by linarith)),
                discCoreMap4D_eq_core, discCoreMap4D_eq_core] at hE
              linarith [(hDP_lt_r₀ a b hab' hE).1]
            · exact hOuter_avoid_Kin a.1 (le_of_not_ge ha_sb) (mem_closedBall_zero_iff.mp a.2)
                (by rw [hE, hGglob_core_le b.1 (hb_le.trans (by linarith)), discCoreMap4D_eq_core]; exact ⟨b, hb_le, rfl⟩)
        push Not at hnot
        by_cases hu : r₀ < ‖u.1‖
        · exact hcase u v hne hEq hu
        · exact hcase v u hne.symm hEq.symm (hnot (not_lt.mp hu))
      rw [hGglob_core_le u.1 (hboth.1.trans (by linarith)), hGglob_core_le v.1 (hboth.2.trans (by linarith)),
        discCoreMap4D_eq_core, discCoreMap4D_eq_core] at hEq
      exact ⟨hne, hEq⟩
    · rintro ⟨hne, hEq⟩
      have hlt := hDP_lt_r₀ u v hne hEq
      refine ⟨hne, ?_⟩
      rw [hCrod_core_pt, hCrod_core_pt, hGglob_core_le u.1 (hlt.1.le.trans (by linarith)),
        hGglob_core_le v.1 (hlt.2.le.trans (by linarith)), discCoreMap4D_eq_core, discCoreMap4D_eq_core]
      exact hEq
  have hCrod_core_ev_inner : ∀ u : Euc2, ‖u‖ < 1 - s_b →
      discCoreMap4D C_rod.disc =ᶠ[𝓝 u] discCoreMap4D D'.disc := fun u hu => by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hu] with x hx
    rw [hCrod_core_eq x, hGglob_core_le x (le_of_lt hx)]
  have hCrod_gen : P1BStep2GenericCap orient C_rod := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u hu v hv hne hEq
      have h1 := (hDP_iff ⟨u, hu⟩ ⟨v, hv⟩).mp ⟨fun h => hne (congrArg Subtype.val h), by
        rwa [← discCoreMap4D_eq_core C_rod.disc ⟨u, hu⟩, ← discCoreMap4D_eq_core C_rod.disc ⟨v, hv⟩]⟩
      exact hGen'.dp_open u hu v hv hne
        (by rw [discCoreMap4D_eq_core D'.disc ⟨u, hu⟩, discCoreMap4D_eq_core D'.disc ⟨v, hv⟩]; exact h1.2)
    · intro u hu v hv hne hEq
      have h1 := (hDP_iff ⟨u, hu⟩ ⟨v, hv⟩).mp ⟨fun h => hne (congrArg Subtype.val h), by
        rwa [← discCoreMap4D_eq_core C_rod.disc ⟨u, hu⟩, ← discCoreMap4D_eq_core C_rod.disc ⟨v, hv⟩]⟩
      have hlt := hDP_lt_r₀ ⟨u, hu⟩ ⟨v, hv⟩ h1.1 h1.2
      have hEqD : discCoreMap4D D'.disc u = discCoreMap4D D'.disc v := by
        rw [discCoreMap4D_eq_core D'.disc ⟨u, hu⟩, discCoreMap4D_eq_core D'.disc ⟨v, hv⟩]; exact h1.2
      have htr := hGen'.transverse u hu v hv hne hEqD
      have hsign := (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEqD).mpr htr
      have hsign' : manifoldTransverseSign4D orient (discCoreMap4D C_rod.disc) (discCoreMap4D C_rod.disc) u v ≠ 0 := by
        rwa [p1bStep2_manifoldTransverseSign4D_congr_nhds orient
          (hCrod_core_ev_inner u (hlt.1.trans (by linarith)))
          (hCrod_core_ev_inner v (hlt.2.trans (by linarith)))]
      exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mp hsign'
    · intro u hu v hv w₁ hw hEq1 hEq2
      by_contra hnot; push Not at hnot
      have h1 := (hDP_iff ⟨u, hu⟩ ⟨v, hv⟩).mp ⟨fun h => hnot.1 (congrArg Subtype.val h), by
        rwa [← discCoreMap4D_eq_core C_rod.disc ⟨u, hu⟩, ← discCoreMap4D_eq_core C_rod.disc ⟨v, hv⟩]⟩
      have h2 := (hDP_iff ⟨u, hu⟩ ⟨w₁, hw⟩).mp ⟨fun h => hnot.2.1 (congrArg Subtype.val h), by
        rwa [← discCoreMap4D_eq_core C_rod.disc ⟨u, hu⟩, ← discCoreMap4D_eq_core C_rod.disc ⟨w₁, hw⟩]⟩
      rcases hGen'.no_triple u hu v hv w₁ hw
          (by rw [discCoreMap4D_eq_core D'.disc ⟨u, hu⟩, discCoreMap4D_eq_core D'.disc ⟨v, hv⟩]; exact h1.2)
          (by rw [discCoreMap4D_eq_core D'.disc ⟨u, hu⟩, discCoreMap4D_eq_core D'.disc ⟨w₁, hw⟩]; exact h2.2) with h | h | h
      · exact hnot.1 h
      · exact hnot.2.1 h
      · exact hnot.2.2 h
    · have hset : {q : ClosedD2 × ClosedD2 | q.1 ≠ q.2 ∧ C_rod.disc.core q.1 = C_rod.disc.core q.2} =
          {q : ClosedD2 × ClosedD2 | q.1 ≠ q.2 ∧ D'.disc.core q.1 = D'.disc.core q.2} := by
        ext ⟨x, y⟩; exact hDP_iff x y
      rw [hset]; exact hGen'.dp_fin
  have hCrod_bal : discSelfInterSignSum orient C_rod.disc = 0 := by
    have hset : orderedDPSet4D (discCoreMap4D C_rod.disc) = orderedDPSet4D (discCoreMap4D D'.disc) := by
      ext ⟨u, v⟩
      simp only [orderedDPSet4D, mem_ofPred_eq]
      constructor
      · rintro ⟨hu, hv, hne, hEq⟩
        have h1 := (hDP_iff ⟨u, hu⟩ ⟨v, hv⟩).mp ⟨fun h => hne (congrArg Subtype.val h), by
          rwa [← discCoreMap4D_eq_core C_rod.disc ⟨u, hu⟩, ← discCoreMap4D_eq_core C_rod.disc ⟨v, hv⟩]⟩
        exact ⟨hu, hv, hne, by rw [discCoreMap4D_eq_core D'.disc ⟨u, hu⟩, discCoreMap4D_eq_core D'.disc ⟨v, hv⟩]; exact h1.2⟩
      · rintro ⟨hu, hv, hne, hEq⟩
        have h1 := (hDP_iff ⟨u, hu⟩ ⟨v, hv⟩).mpr ⟨fun h => hne (congrArg Subtype.val h), by
          rwa [← discCoreMap4D_eq_core D'.disc ⟨u, hu⟩, ← discCoreMap4D_eq_core D'.disc ⟨v, hv⟩]⟩
        exact ⟨hu, hv, hne, by rw [discCoreMap4D_eq_core C_rod.disc ⟨u, hu⟩, discCoreMap4D_eq_core C_rod.disc ⟨v, hv⟩]; exact h1.2⟩
    have hfinD : (orderedDPSet4D (discCoreMap4D D'.disc)).Finite := by
      refine (hGen'.dp_fin.image (fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1))).subset ?_
      rintro ⟨u, v⟩ ⟨hu, hv, hne, hEq⟩
      exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨fun h => hne (congrArg Subtype.val h), by
        rwa [← discCoreMap4D_eq_core D'.disc ⟨u, hu⟩, ← discCoreMap4D_eq_core D'.disc ⟨v, hv⟩]⟩, rfl⟩
    have hfinC : (orderedDPSet4D (discCoreMap4D C_rod.disc)).Finite := hset ▸ hfinD
    have hfinset_eq : hfinC.toFinset = hfinD.toFinset := by
      ext p; simp only [Set.Finite.mem_toFinset, hset]
    have hsum : ∑ p ∈ hfinC.toFinset,
        manifoldTransverseSign4D orient (discCoreMap4D C_rod.disc) (discCoreMap4D C_rod.disc) p.1 p.2 =
        ∑ p ∈ hfinD.toFinset,
        manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) p.1 p.2 := by
      rw [hfinset_eq]
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨hu, hv, hne, hEq⟩ := hfinD.mem_toFinset.mp hp
      have hlt := hDP_lt_r₀ ⟨p.1, hu⟩ ⟨p.2, hv⟩ (fun h => hne (congrArg Subtype.val h))
        (by rwa [← discCoreMap4D_eq_core D'.disc ⟨p.1, hu⟩, ← discCoreMap4D_eq_core D'.disc ⟨p.2, hv⟩])
      exact p1bStep2_manifoldTransverseSign4D_congr_nhds orient
        (hCrod_core_ev_inner p.1 (hlt.1.trans (by linarith)))
        (hCrod_core_ev_inner p.2 (hlt.2.trans (by linarith)))
    have hBalD : (∑ p ∈ hfinD.toFinset,
        manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) p.1 p.2) / 2 = 0 := by
      have hBal0 : (if h : (orderedDPSet4D (discCoreMap4D D'.disc)).Finite then
          (∑ p ∈ h.toFinset, manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) p.1 p.2) / 2
        else 0) = 0 := hBal'
      rwa [dite_eq_left hfinD] at hBal0
    change (if h : (orderedDPSet4D (discCoreMap4D C_rod.disc)).Finite then
        (∑ p ∈ h.toFinset, manifoldTransverseSign4D orient (discCoreMap4D C_rod.disc) (discCoreMap4D C_rod.disc) p.1 p.2) / 2
      else 0) = 0
    rw [dite_eq_left hfinC, hsum]
    exact hBalD
  -- Step 9: Exact twisted collar match + null-winding angle lift `θ`!
  have hCrod_eq_near_unit : ∀ u₀ : Euc2, ‖u₀‖ = 1 →
      C_rod.disc.extMap =ᶠ[𝓝 (euc2ProdToEuc4 (u₀, 0))]
        fun z => p1bStep2V2_rodSurfaceMap st.surface Φ_emb p.1 w s_a s_b ρ
          (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ_th • (euc4ToEuc2Prod z).2)) := by
    intro u₀ hu₀
    have hO : IsOpen {z : Euc4 | r_lo < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < R₁} :=
      (isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm).inter
        (isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const)
    filter_upwards [hO.mem_nhds ⟨by simpa [hu₀] using (show r_lo < 1 by linarith),
      by simpa [hu₀] using h1R1⟩] with z hz
    rw [hCrod_ext z, hGglob_eq_rod _ (by simpa using hz.1)]
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [p1bStep2V2_clampRad_eq_id hR1R2 (norm_pos_iff.mp (hrlo_pos.trans hz.1)) hz.2.le]
  have hNB_unit : ∀ u₀ : Euc2, ‖u₀‖ = 1 →
      normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ C_rod.disc.extMap) (euc2ProdToEuc4 (u₀, 0))) =
        (ρ_th * ρ) • l4Disk_complexMulCLM
          (Complex.exp (((p1bStep2_rodNullPhase w u₀ : ℝ) : ℂ) * Complex.I)) := fun u₀ hu₀ =>
    p1bStep2V2_rodSurfaceMap_normalBlock_at_unit st.surface hW_open hΦ_cd hΦ_reg
      hOch_o hOch_dif hOch_W p.2 h h_sm hh w hgen hsa_pos hab hρ_pos hρth_pos
      hUcol_o hVcol_o hd_c0 hd_c1 hR_c1 hε_c0 hAnn_U hΨ_cd hΨ_bij hΨ_maps hΦinv_cd
      hΦ_left hΦ_right hGerm_tw C_rod.disc.contMDiff_extMap hCrod_eq_near_unit hBdy_in_O hu₀
  let d_min : ℝ := max (1 - s_a) (max d_c (1 - δ_g / 2))
  let R_max : ℝ := min R₁ (min R_c (1 + δ_g / 2))
  have hdmin0 : 0 < d_min := lt_of_lt_of_le hd_c0 ((le_max_left _ _).trans (le_max_right _ _))
  have hdmin1 : d_min < 1 := max_lt (by linarith) (max_lt hd_c1 (by linarith))
  have h1Rmax : 1 < R_max := lt_min h1R1 (lt_min hR_c1 (by linarith))
  have hCrod_tw_core : ∀ u : Euc2, d_min < ‖u‖ → ‖u‖ < R_max →
      C_rod.disc.extMap (euc2ProdToEuc4 (u, 0)) = Ψ_tw (euc2ProdToEuc4 (u, 0)) := by
    intro u h1 h2
    have h1_sa : 1 - s_a ≤ ‖u‖ := ((le_max_left _ _).trans_lt h1).le
    have h1_rlo : r_lo < ‖u‖ := by linarith
    have h2_R1 : ‖u‖ < R₁ := h2.trans_le (min_le_left _ _)
    have hdist_sph : euc2ProdToEuc4 (u, 0) ∈ U_g' := by
      apply hδg_sub
      have hu_pos : 0 < ‖u‖ := hdmin0.trans h1
      let u1 : Euc2 := ‖u‖⁻¹ • u
      have hu1_norm : ‖u1‖ = 1 := by
        dsimp [u1]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u1, 0),
        ⟨(u1, 0), ⟨mem_sphere_zero_iff_norm.mpr hu1_norm, rfl⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hle := norm_euc2ProdToEuc4_sub_le u 0 u1 0
      rw [sub_self, norm_zero, add_zero] at hle
      have hsub : u - u1 = (‖u‖ - 1) • u1 := by
        dsimp [u1]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
      rw [hsub, norm_smul, hu1_norm, mul_one, Real.norm_eq_abs] at hle
      have h1_dg : 1 - δ_g / 2 < ‖u‖ := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) h1
      have h2_dg : ‖u‖ < 1 + δ_g / 2 := h2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have habs : |‖u‖ - 1| < δ_g := by rw [abs_lt]; constructor <;> linarith
      exact hle.trans_lt habs
    have hgtw := hUg_eq _ (hUg'_sub hdist_sph)
    change Ψ_tw (euc2ProdToEuc4 (u, 0)) =
      Φ_emb (st.surface.chart (swarmNormalGauge h hh
        (C.outletChart p.1 .second 1 (complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u, 0)))))) at hgtw
    have h0 : complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u, 0)) = (complexToEuc2CLE_A8.symm u, 0) := by
      apply Prod.ext <;> simp [complexTwoToEuc4CLE_A8]
    rw [h0] at hgtw
    rw [hgtw, hCrod_ext, euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero, hGglob_core_ann u h1_rlo h2_R1]
    simp only [p1bStep2V2_rodSurfaceMap]
    rw [p1bStep2V2_rodBundleMap_core_eq_twisted_of_ge C p.1 w hab h hh hgen u h1_sa]
  have hCrod_maps_V : ∀ u : Euc2, d_min < ‖u‖ → ‖u‖ < R_max →
      C_rod.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ V_col := fun u h1 h2 => by
    rw [hCrod_tw_core u h1 h2]
    exact hΨ_maps (hAnn_U ⟨by simpa using ((le_max_left _ _).trans (le_max_right _ _)).trans_lt h1,
      by simpa using h2.trans_le ((min_le_right _ _).trans (min_le_left _ _)), by simpa using hε_c0⟩)
  obtain ⟨d_t0, R_t, θ, hdmin_le, hdt0_1, h1Rt, hRt_le, hA_det, hθ_cd, hθ_cs⟩ :=
    p1bStep2V2_collar_angleLift_from_unit_normalBlock hVcol_o hΦinv_cd C_rod.disc.contMDiff_extMap
      hdmin0 hdmin1 h1Rmax hCrod_maps_V w (mul_pos hρth_pos hρ_pos) hNB_unit
  let r_in' : ℝ := max r_in ((d_t0 + 1) / 2)
  have hrin'_gt_sa : 1 - s_a < r_in' := hrin_gt_sa.trans_le (le_max_left _ _)
  have hrin'_gt_dt0 : d_t0 < r_in' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hrin'_lt1 : r_in' < 1 := max_lt hrin_lt1 (by linarith)
  -- Step 10: Verify `Z_avoid`, `.first`-caps avoidance, outer surface clearance, core split, and Stage-6 hits!
  have hCrod_Z : Disjoint (C_rod.disc.core '' {u : ClosedD2 | ‖u.1‖ < 1}) Z_avoid := by
    rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hZ
    rw [hCrod_core_pt u] at hZ
    by_cases hle : ‖u.1‖ ≤ 1 - s_b
    · rw [hGglob_core_le u.1 hle, discCoreMap4D_eq_core] at hZ
      exact Set.disjoint_left.mp hD'_open_Z ⟨u, hu, rfl⟩ hZ
    · rw [hGglob_core_ann u.1 (by linarith) ((mem_closedBall_zero_iff.mp u.2).trans_lt h1R1)] at hZ
      exact (hInO_ann (euc2ProdToEuc4 (u.1, 0)) (by simpa using (show r_lo < ‖u.1‖ by linarith))
        (by simpa using (mem_closedBall_zero_iff.mp u.2).trans_lt (by linarith))).2.2 hZ
  have hCrod_caps : ∀ q ∈ C.sites,
      Disjoint (C_rod.disc.core '' {u : ClosedD2 | ‖u.1‖ < 1}) (Φ_emb '' (st.cap q).image) := by
    intro q hq; rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hmem
    rw [hCrod_core_pt u] at hmem
    by_cases hle : ‖u.1‖ ≤ 1 - s_b
    · rw [hGglob_core_le u.1 hle, discCoreMap4D_eq_core] at hmem
      exact Set.disjoint_left.mp hD'_open_st ⟨u, hu, rfl⟩
        (image_mono ((st.caps rfl hq).trans st.nostrict) hmem)
    · rw [hGglob_core_ann u.1 (by linarith) ((mem_closedBall_zero_iff.mp u.2).trans_lt h1R1)] at hmem
      by_cases harc : radialDirection (complexToEuc2CLE_A8.symm u.1) ∈ circleParam '' Icc (3 / 16 : ℝ) (5 / 16)
      · rcases harc with ⟨t, ht, hteq⟩
        have hbd := p1bStep2V2_rodCoords_core_bounds w s_a s_b ρ u.1
        have habs : |1 - ‖u.1‖| < δ_arc := by rw [abs_lt]; constructor <;> linarith [mem_closedBall_zero_iff.mp u.2]
        have hnot := (hδarc_sub _ t _ ht (hbd.1.trans_lt habs) (hbd.2.trans_lt habs)).2
        have hpt : Φ_emb (st.surface.chart (C.torusInclusion p.1
            (circleParam (p1bStep2V2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u.1, 0))).1, circleParam t),
            toComplex (p1bStep2V2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u.1, 0))).2.1
              (p1bStep2V2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u.1, 0))).2.2)) ∈ K_caps := by
          rw [hteq]
          rcases hmem with ⟨y, hy, hyEq⟩
          exact ⟨y, mem_iUnion₂.mpr ⟨q, hq, hy⟩, hyEq⟩
        exact hnot hpt
      · simp only [p1bStep2V2_rodSurfaceMap] at hmem
        rw [p1bStep2V2_rodBundleMap_core_eq_untwisted_off_arc C p.1 w s_a s_b ρ u.1 harc] at hmem
        have hu_eq : Φ_emb (st.surface.chart (C.outletChart p.1 .second 1 (complexToEuc2CLE_A8.symm u.1, 0))) =
            D'.disc.core u := by
          have h1 := (hG_core u.1 ((mem_closedBall_zero_iff.mp u.2).trans_lt h1R₃)).symm.trans
            (hG_out u.1 0 (by linarith) ((mem_closedBall_zero_iff.mp u.2).trans_lt h1R₃) (by simpa using hεbl))
          rw [discCoreMap4D_eq_core] at h1
          have h0 : complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u.1, (0 : Euc2))) =
              (complexToEuc2CLE_A8.symm u.1, 0) := by
            apply Prod.ext <;> simp [complexTwoToEuc4CLE_A8]
          simpa [map_zero, h0] using h1.symm
        rw [hu_eq] at hmem
        exact Set.disjoint_left.mp hD'_open_st ⟨u, hu, rfl⟩
          (image_mono ((st.caps rfl hq).trans st.nostrict) hmem)
  -- Stage-6 hits via `p1bStep2V2_rodSurfaceMap_stage6_hits`!
  obtain ⟨hHit_fin, hHit_props⟩ := p1bStep2V2_rodSurfaceMap_stage6_hits orient st.surface
    hW_open hΦ_cd hΦ_inj hΦ_reg hSurf_W hOch_o hZ_Och hOch_dif hOch_W p.2 w
    hsa_pos hab (by linarith) hrlo_pos hrlo_lt_sb hrin'_gt_sa hrin'_lt1
    (fun u h1 h2 => (hInO_ann (euc2ProdToEuc4 (u, 0)) (by simpa using h1) (by simpa using h2.trans (by linarith))).1)
  have hSurf_hit_gt_sb : ∀ u : ClosedD2, ‖u.1‖ < 1 → C_rod.disc.core u ∈ Φ_emb '' st.surface.image →
      1 - s_b < ‖u.1‖ := by
    intro u hu1 hmem
    by_contra hle
    rw [hCrod_core_pt u, hGglob_core_le u.1 (not_lt.mp hle), discCoreMap4D_eq_core] at hmem
    exact Set.disjoint_left.mp hD'_open_st ⟨u, hu1, rfl⟩ (image_mono st.body hmem)
  have hOuter_surf_disj : Disjoint (C_rod.disc.core '' {u : ClosedD2 | r_in' ≤ ‖u.1‖ ∧ ‖u.1‖ < 1})
      (Φ_emb '' st.surface.image) := by
    rw [Set.disjoint_left]; rintro _ ⟨u, ⟨hge, hlt⟩, rfl⟩ hmem
    have hgt : 1 - s_b < ‖u.1‖ := hSurf_hit_gt_sb u hlt hmem
    rw [hCrod_core_pt u, hGglob_core_ann u.1 (by linarith) (hlt.trans h1R1)] at hmem
    have hp := hHit_props u.1 ⟨by linarith, hlt, hmem⟩
    linarith [hp.2.1]
  have hCore_split : Disjoint (C_rod.disc.core '' {u : ClosedD2 | ‖u.1‖ < r_in'})
      (C_rod.disc.core '' {u : ClosedD2 | r_in' ≤ ‖u.1‖}) := by
    rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hEq⟩
    have hu' : ‖u.1‖ < r_in' := hu
    have hv' : r_in' ≤ ‖v.1‖ := hv
    have hne : u ≠ v := fun h => by subst h; linarith
    have hdp := (hDP_iff u v).mp ⟨hne, hEq.symm⟩
    have hlt := (hDP_lt_r₀ u v hdp.1 hdp.2).2
    linarith [hsb_r0, hrin'_gt_sa]
  have hCrod_col_reg : ∀ u : Euc2, d_t0 < ‖u‖ → ‖u‖ < R_t →
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (C_rod.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C_rod.disc.extMap)
          (euc2ProdToEuc4 (u, 0))) := by
    intro u h1 h2
    have hR1_gt : ‖u‖ < R₁ := (h2.trans_le hRt_le).trans_le (min_le_left _ _)
    let S_ρ : Euc4 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (ρ_th • euc4SndCLM))
    have hS_apply : ∀ z : Euc4, S_ρ z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ_th • (euc4ToEuc2Prod z).2) :=
      fun _ => rfl
    have hEq_fun : C_rod.disc.extMap = G_glob ∘ S_ρ := funext fun z => by
      rw [Function.comp_apply, hS_apply]; exact hCrod_ext z
    have hS_0 : S_ρ (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
      rw [hS_apply, euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
    have hS_bij : Function.Bijective S_ρ := by
      have hinj : Injective S_ρ := fun x y hxy => by
        rw [hS_apply, hS_apply] at hxy
        have hp := congrArg euc4ToEuc2Prod hxy
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hp
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod x, ← euc2ProdToEuc4_euc4ToEuc2Prod y]
        exact congrArg euc2ProdToEuc4 (Prod.ext (Prod.mk.inj hp).1
          (smul_right_injective Euc2 hρth_pos.ne' (Prod.mk.inj hp).2))
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hG_d : DifferentiableAt ℝ (chartAt Euc4 (G_glob (euc2ProdToEuc4 (u, 0))) ∘ G_glob)
        (euc2ProdToEuc4 (u, 0)) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
          (mem_chart_source Euc4 _))).comp _ hGglob_cd.contMDiffAt)).differentiableAt (by simp)
    rw [hEq_fun, Function.comp_apply, hS_0]
    have hch := (hS_0 ▸ hG_d.hasFDerivAt).comp (euc2ProdToEuc4 (u, 0)) S_ρ.hasFDerivAt
    rw [hS_0] at hch
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (G_glob (euc2ProdToEuc4 (u, 0))) ∘ G_glob) ∘ S_ρ)
      (euc2ProdToEuc4 (u, 0)))
    rw [hch.fderiv]
    exact (hGglob_bij u hR1_gt).comp hS_bij
  refine ⟨b_rod, C_rod, d_t0, r_in', R_t, θ,
    ((le_max_left _ _).trans (le_max_right _ _)).trans hdmin_le,
    hdmin0.trans_le hdmin_le, hrin'_gt_dt0, hrin'_lt1, h1Rt,
    hRt_le.trans ((min_le_right _ _).trans (min_le_left _ _)),
    hCrod_Ω, hCrod_gen, hCrod_bal,
    fun u h1 h2 => hCrod_tw_core u (hdmin_le.trans_lt h1) (h2.trans_le hRt_le),
    hCrod_col_reg, hA_det, hθ_cd, hθ_cs, hCrod_Z, hCrod_caps, hOuter_surf_disj, hCore_split, ?_, ?_⟩
  · refine (hHit_fin.preimage Subtype.val_injective.injOn).subset ?_
    intro u ⟨hu_lt, hmem⟩
    have hgt := hSurf_hit_gt_sb u (hu_lt.trans hrin'_lt1) hmem
    rw [hCrod_core_pt u, hGglob_core_ann u.1 (by linarith) ((hu_lt.trans hrin'_lt1).trans h1R1)] at hmem
    exact ⟨by linarith, hu_lt.trans hrin'_lt1, hmem⟩
  · intro u hu_lt hmem
    have hgt := hSurf_hit_gt_sb u (hu_lt.trans hrin'_lt1) hmem
    have hmem' : p1bStep2V2_rodSurfaceMap st.surface Φ_emb p.1 w s_a s_b ρ (euc2ProdToEuc4 (u.1, 0)) ∈
        Φ_emb '' st.surface.image := by
      rwa [hCrod_core_pt u, hGglob_core_ann u.1 (by linarith) ((hu_lt.trans hrin'_lt1).trans h1R1)] at hmem
    obtain ⟨hu_rad, _, x, hx_reg, hx_eq, hx_sgn⟩ := hHit_props u.1 ⟨by linarith, hu_lt.trans hrin'_lt1, hmem'⟩
    refine ⟨?_, x, hx_reg, hx_eq.trans (by rw [hCrod_core_pt u, hGglob_core_ann u.1 (by linarith) ((hu_lt.trans hrin'_lt1).trans h1R1)]), ?_⟩
    · intro v hvEq
      by_contra hne
      have hdp := (hDP_iff u v).mp ⟨Ne.symm hne, hvEq.symm⟩
      have hlt := (hDP_lt_r₀ u v hdp.1 hdp.2).1
      linarith [hgt, hsb_r0]
    · have hrin'_pos : 0 < r_in' := by linarith
      have hev_sc : (fun z : Euc2 => discCoreMap4D C_rod.disc (r_in' • z)) =ᶠ[𝓝 (r_in'⁻¹ • u.1)]
          (fun z : Euc2 => p1bStep2V2_rodSurfaceMap st.surface Φ_emb p.1 w s_a s_b ρ (euc2ProdToEuc4 (r_in' • z, 0))) := by
        have hsc_c : Continuous (fun z : Euc2 => ‖r_in' • z‖) :=
          (continuous_const_smul r_in').norm
        have hO : IsOpen {z : Euc2 | r_lo < ‖r_in' • z‖ ∧ ‖r_in' • z‖ < R₁} :=
          (isOpen_lt continuous_const hsc_c).inter (isOpen_lt hsc_c continuous_const)
        have hpt : r_in' • (r_in'⁻¹ • u.1) = u.1 := by
          rw [smul_smul, mul_inv_cancel₀ hrin'_pos.ne', one_smul]
        filter_upwards [hO.mem_nhds ⟨by rw [hpt]; linarith, by rw [hpt]; linarith [hu_lt, hrin'_lt1, h1R1]⟩] with z hz
        rw [hCrod_core_eq (r_in' • z), hGglob_core_ann (r_in' • z) hz.1 hz.2]
      rwa [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen orient st.surface Φ_emb x hev_sc]

end RodriguesSpliceEngine

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_extract_winding_and_blend
#print axioms Poincare4DModern.Core.p1bStep3_rodrigues_splice_on_stage6
