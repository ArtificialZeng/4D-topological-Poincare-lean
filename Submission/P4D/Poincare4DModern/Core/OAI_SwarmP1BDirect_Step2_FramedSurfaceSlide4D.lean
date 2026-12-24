import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_FramedSurfaceCharts4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 2 — Module 4A-2a3: Universal OAI FramedSurface Crossing Slides

Slides any interior crossing on an embedded OAI `FramedSurface` to any planar target in `≤ 2`
flat-chart slides while preserving all cap invariants, collar germ, `Z_prot`, an open neighborhood
of finite `X_forbid`, and `p1bStep2_surfaceOrientedSign4D`.
-/

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles

section FramedSurfaceSlideOps

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 800000 in
/-- Helper: given a flat chart `(W, F, inv)` and a smooth arc `γ : ℝ → Euc2` whose image
`F (γ '' [0, 1], 0)` avoids `closure Z_prot`, finite `X_forbid`, and stays in open `Ω_room`,
executes `p1bStep2_slide_cap_along_flatChart` while fixing an open neighborhood of `X_forbid`. -/
lemma p1bStep2_slide_cap_along_arc_in_flatChart
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    {W : Set Euc4} {F : Euc4 → M} {inv : M → Euc4} {r_norm : ℝ}
    (hr_pos : 0 < r_norm) (hW_open : IsOpen W) (hFW_open : IsOpen (F '' W))
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W)
    (hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (F '' W))
    (hleft : ∀ z ∈ W, inv (F z) = z)
    (hright : ∀ y ∈ F '' W, F (inv y) = y)
    {γ : ℝ → Euc2} (hγ_cd : ContDiff ℝ ∞ γ) (hγ_inj : Injective γ) (hγ_imm : ∀ t : ℝ, deriv γ t ≠ 0)
    {U_dom : Set Euc2} (hUdom_open : IsOpen U_dom)
    (hγ_dom : γ '' Icc (0 : ℝ) 1 ⊆ U_dom)
    (hDom_W : ∀ u ∈ U_dom, ∀ w : Euc2, ‖w‖ < r_norm → euc2ProdToEuc4 (u, w) ∈ W)
    {S_tgt Ω_room Z_prot O_bdy X_forbid : Set M}
    (hΩ_open : IsOpen Ω_room) (hO_open : IsOpen O_bdy) (hO_bdy : range b.map ⊆ O_bdy)
    (hO_Z : O_bdy ⊆ Z_prot) (hK_Z : K_obs ⊆ Z_prot)
    (hX_fin : X_forbid.Finite)
    (hOther_X : (range C.disc.core ∩ S_tgt) \ {F (euc2ProdToEuc4 (γ 0, 0))} ⊆ X_forbid)
    (hDom_sub_tgt : ∀ u ∈ U_dom, F (euc2ProdToEuc4 (u, 0)) ∈ S_tgt)
    (hF_tgt_zero : ∀ z ∈ W, F z ∈ S_tgt → (euc4ToEuc2Prod z).2 = 0)
    (hArc_Ω : ∀ t ∈ Icc (0 : ℝ) 1, F (euc2ProdToEuc4 (γ t, 0)) ∈ Ω_room)
    (hArc_Z : ∀ t ∈ Icc (0 : ℝ) 1, F (euc2ProdToEuc4 (γ t, 0)) ∉ closure Z_prot)
    (hArc_X : ∀ t ∈ Icc (0 : ℝ) 1, F (euc2ProdToEuc4 (γ t, 0)) ∉ X_forbid)
    (hp_mem : F (euc2ProdToEuc4 (γ 0, 0)) ∈ range C.disc.core ∩ S_tgt)
    (h_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (h_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v)
    (h_no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc w → u = v ∨ u = w ∨ v = w) :
    let p := F (euc2ProdToEuc4 (γ 0, 0))
    let q := F (euc2ProdToEuc4 (γ 1, 0))
    ∃ (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b) (O_X : Set M),
      IsOpen O_X ∧ X_forbid ⊆ O_X ∧
      (∀ x ∉ Ω_room, Φ x = x) ∧
      (∀ x ∈ Z_prot, Φ x = x) ∧
      (∀ x ∈ O_X, Φ x = x) ∧
      Φ p = q ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ Ω_room ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      range C'.disc.core ∩ S_tgt = ((range C.disc.core ∩ S_tgt) \ {p}) ∪ {q} ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u v) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc w → u = v ∨ u = w ∨ v = w) ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      (∀ u₀ ∈ ClosedD2, discCoreMap4D C.disc u₀ = p →
        manifoldTransverseSign4D orient (discCoreMap4D C'.disc) (fun u => F (euc2ProdToEuc4 (u, 0))) u₀ (γ 1) =
          manifoldTransverseSign4D orient (discCoreMap4D C.disc) (fun u => F (euc2ProdToEuc4 (u, 0))) u₀ (γ 0)) := by
  intro p q
  let Γ : Set Euc2 := γ '' Icc (0 : ℝ) 1
  have hΓ_cpt : IsCompact Γ := isCompact_Icc.image hγ_cd.continuous
  have hΓ_pre : IsPreconnected Γ := isPreconnected_Icc.image γ hγ_cd.continuous.continuousOn
  have hF_cont_dom : ContinuousOn (fun uw : Euc2 × Euc2 => F (euc2ProdToEuc4 uw)) (U_dom ×ˢ ball 0 r_norm) :=
    hF_cd.continuousOn.comp continuous_euc2ProdToEuc4.continuousOn fun uw huw =>
      hDom_W uw.1 huw.1 uw.2 (mem_ball_zero_iff.mp huw.2)
  have hK_arc_cpt : IsCompact ((fun u => F (euc2ProdToEuc4 (u, 0))) '' Γ) := by
    have hc : ContinuousOn (fun u => F (euc2ProdToEuc4 (u, 0))) Γ :=
      hF_cont_dom.comp (continuous_id.prodMk continuous_const).continuousOn
        fun u hu => ⟨hγ_dom hu, mem_ball_self hr_pos⟩
    exact hΓ_cpt.image_of_continuousOn hc
  have hK_disj_X : Disjoint ((fun u => F (euc2ProdToEuc4 (u, 0))) '' Γ) X_forbid := by
    rw [disjoint_left]; rintro _ ⟨u, ⟨t, ht, rfl⟩, rfl⟩ hx; exact hArc_X t ht hx
  obtain ⟨O_X, hOX_open, hX_OX, hK_disj_clOX⟩ :=
    p1bStep2_exists_open_nhd_closure_disjoint hX_fin hK_arc_cpt hK_disj_X
  let Z' : Set M := Z_prot ∪ O_X
  let G_open : Set M := Ω_room ∩ (closure Z_prot)ᶜ ∩ (closure O_X)ᶜ
  have hG_open : IsOpen G_open :=
    (hΩ_open.inter isClosed_closure.isOpen_compl).inter isClosed_closure.isOpen_compl
  -- Build uniform `δ > 0` and `r_shell ∈ (0, r_norm)` around `Γ ×ˢ {0}` mapping into `G_open`:
  have hLoc : ∀ u ∈ Γ, ∃ (ru : ℝ), 0 < ru ∧ ru ≤ r_norm ∧
      ball u (2 * ru) ⊆ U_dom ∧
      ∀ u' ∈ ball u (2 * ru), ∀ w : Euc2, ‖w‖ < ru → F (euc2ProdToEuc4 (u', w)) ∈ G_open := by
    rintro u ⟨t, ht, rfl⟩
    have hmem : (γ t, (0 : Euc2)) ∈ (U_dom ×ˢ ball 0 r_norm) ∩
        (fun uw : Euc2 × Euc2 => F (euc2ProdToEuc4 uw)) ⁻¹' G_open :=
      ⟨⟨hγ_dom ⟨t, ht, rfl⟩, mem_ball_self hr_pos⟩,
        ⟨⟨hArc_Ω t ht, hArc_Z t ht⟩,
          fun hcl => disjoint_left.mp hK_disj_clOX ⟨γ t, ⟨t, ht, rfl⟩, rfl⟩ hcl⟩⟩
    have hOprod : IsOpen ((U_dom ×ˢ ball 0 r_norm) ∩
        (fun uw : Euc2 × Euc2 => F (euc2ProdToEuc4 uw)) ⁻¹' G_open) :=
      hF_cont_dom.isOpen_inter_preimage (hUdom_open.prod isOpen_ball) hG_open
    obtain ⟨U₁, V₁, hU₁, hV₁, huU₁, h0V₁, hUV⟩ := isOpen_prod_iff.mp hOprod (γ t) 0 hmem
    obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.mp hU₁ (γ t) huU₁
    obtain ⟨r₂, hr₂, hb₂⟩ := Metric.isOpen_iff.mp hV₁ 0 h0V₁
    let ru := min (r₁ / 2) (min r₂ r_norm)
    have hru : 0 < ru := lt_min (half_pos hr₁) (lt_min hr₂ hr_pos)
    have hru_r1 : 2 * ru ≤ r₁ := by
      have hle : ru ≤ r₁ / 2 := min_le_left _ _
      linarith
    have hru_r2 : ru ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
    refine ⟨ru, hru, (min_le_right _ _).trans (min_le_right _ _), fun u' hu' => ?_, fun u' hu' w hw => ?_⟩
    · have h1 : u' ∈ ball (γ t) r₁ := Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hu') hru_r1)
      have hmem' := hUV (show (u', (0 : Euc2)) ∈ U₁ ×ˢ V₁ from ⟨hb₁ h1, h0V₁⟩)
      exact hmem'.1.1
    · have h1 : u' ∈ ball (γ t) r₁ := Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hu') hru_r1)
      have h2 : w ∈ ball (0 : Euc2) r₂ := mem_ball_zero_iff.mpr (lt_of_lt_of_le hw hru_r2)
      have hmem' := hUV (show (u', w) ∈ U₁ ×ˢ V₁ from ⟨hb₁ h1, hb₂ h2⟩)
      exact hmem'.2
  choose ru hru_pos hru_le hru_dom hru_G using hLoc
  obtain ⟨F_cov, hcov⟩ := hΓ_cpt.elim_finite_subcover
    (fun x : Γ => ball x.1 (ru x.1 x.2)) (fun _ => isOpen_ball)
    (fun u hu => mem_iUnion.mpr ⟨⟨u, hu⟩, mem_ball_self (hru_pos u hu)⟩)
  let rads : Finset ℝ := insert r_norm (F_cov.image fun x => ru x.1 x.2)
  let δ : ℝ := rads.min' (Finset.insert_nonempty _ _)
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]; intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact hr_pos
    · rcases Finset.mem_image.mp hr' with ⟨x, _, rfl⟩; exact hru_pos x.1 x.2
  have hδ_le_rn : δ ≤ r_norm := Finset.min'_le rads r_norm (Finset.mem_insert_self _ _)
  let U_arc : Set Euc2 := Metric.thickening δ Γ
  have hUarc_open : IsOpen U_arc := Metric.isOpen_thickening
  have hUarc_conn : IsPreconnected U_arc := p1bStep2_isPreconnected_thickening_euc2 hΓ_pre hδ_pos
  have hγU : Γ ⊆ U_arc := Metric.self_subset_thickening hδ_pos Γ
  have hUarc_props : ∀ u ∈ U_arc, u ∈ U_dom ∧ ∀ w : Euc2, ‖w‖ < δ → F (euc2ProdToEuc4 (u, w)) ∈ G_open := by
    intro u hu
    obtain ⟨u₀, hu₀Γ, hdist⟩ := Metric.mem_thickening_iff.mp hu
    obtain ⟨x, hxF, hu₀x⟩ := mem_iUnion₂.mp (hcov hu₀Γ)
    have hδ_le_x : δ ≤ ru x.1 x.2 :=
      Finset.min'_le rads _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hxF))
    have hux : u ∈ ball x.1 (2 * ru x.1 x.2) := by
      rw [Metric.mem_ball]; calc
        dist u x.1 ≤ dist u u₀ + dist u₀ x.1 := dist_triangle u u₀ x.1
        _ < δ + ru x.1 x.2 := add_lt_add hdist (Metric.mem_ball.mp hu₀x)
        _ ≤ 2 * ru x.1 x.2 := by linarith
    exact ⟨hru_dom x.1 x.2 hux, fun w hw => hru_G x.1 x.2 u hux w (lt_of_lt_of_le hw hδ_le_x)⟩
  have hBoxW : ∀ u ∈ U_arc, ∀ w : Euc2, ‖w‖ < δ → euc2ProdToEuc4 (u, w) ∈ W :=
    fun u hu w hw => hDom_W u (hUarc_props u hu).1 w (lt_of_lt_of_le hw hδ_le_rn)
  have hL_G : ∀ y ∈ F '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).1 ∈ U_arc ∧ ‖(euc4ToEuc2Prod z).2‖ < δ / 2},
      y ∈ G_open := by
    rintro _ ⟨z, ⟨_, hz1, hz2⟩, rfl⟩
    have hzeq : z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) :=
      (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
    rw [hzeq]
    exact (hUarc_props _ hz1).2 _ (lt_trans hz2 (half_lt_self hδ_pos))
  have hL_Ω : F '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).1 ∈ U_arc ∧ ‖(euc4ToEuc2Prod z).2‖ < δ / 2} ⊆ Ω_room :=
    fun y hy => (hL_G y hy).1.1
  have hL_Z' : Disjoint (F '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).1 ∈ U_arc ∧ ‖(euc4ToEuc2Prod z).2‖ < δ / 2}) Z' := by
    rw [disjoint_left]; intro y hy hz'
    rcases hz' with hz | hx
    · exact (hL_G y hy).1.2 (subset_closure hz)
    · exact (hL_G y hy).2 (subset_closure hx)
  have hST_Q : S_tgt ∩ (F '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).1 ∈ U_arc ∧ ‖(euc4ToEuc2Prod z).2‖ < δ / 2}) ⊆
      F '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).2 = 0} := by
    rintro _ ⟨hyS, ⟨z, ⟨hzW, _, _⟩, rfl⟩⟩
    exact ⟨z, ⟨hzW, hF_tgt_zero z hzW hyS⟩, rfl⟩
  have hAone : range C.disc.core ∩
      (F '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).1 ∈ U_arc ∧ ‖(euc4ToEuc2Prod z).2‖ < δ / 2}) ∩
      (F '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).2 = 0}) ⊆ {p} := by
    rintro y ⟨⟨hyC, hyL⟩, ⟨z, ⟨hzW, hz2⟩, rfl⟩⟩
    obtain ⟨z', ⟨hz'W, hz'1, hz'2⟩, hEqz⟩ := hyL
    have hzz' : z' = z := by
      have := congrArg inv hEqz; rwa [hleft z' hz'W, hleft z hzW] at this
    have hz1 : (euc4ToEuc2Prod z).1 ∈ U_arc := hzz' ▸ hz'1
    have hzeq : z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0) := by
      rw [← hz2]; exact (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
    have hyS : F z ∈ S_tgt := by rw [hzeq]; exact hDom_sub_tgt _ (hUarc_props _ hz1).1
    by_contra hne
    have hxF : F z ∈ X_forbid := hOther_X ⟨⟨hyC, hyS⟩, hne⟩
    exact (hL_G (F z) ⟨z', ⟨hz'W, hz'1, hz'2⟩, hEqz⟩).2 (subset_closure (hX_OX hxF))
  have hqS : q ∈ S_tgt := hDom_sub_tgt (γ 1) (hγ_dom ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
  obtain ⟨Φ, C', hΦ_out, hΦ_Z', hΦp, hFr_eq, hFr_sub, hCo_eq, hCo_pt, hHit_in, _, hdp, htr, hnt, hsi, hgerm, hsign⟩ :=
    p1bStep2_slide_cap_along_flatChart orient C hW_open hFW_open hF_cd hinv_cd hleft hright
      hγ_cd hγ_inj hγ_imm (by positivity : (0 : ℝ) < δ / 4) (by linarith : δ / 4 < δ / 2)
      (half_lt_self hδ_pos) hUarc_open hUarc_conn hγU hBoxW
      hO_open hO_bdy (hO_Z.trans subset_union_left) (hK_Z.trans subset_union_left)
      hL_Ω hL_Z' hST_Q hp_mem hAone h_dp_open h_tr h_no_triple
  exact ⟨Φ, C', O_X, hOX_open, hX_OX, hΦ_out, fun x hx => hΦ_Z' x (Or.inl hx),
    fun x hx => hΦ_Z' x (Or.inr hx), hΦp, hFr_eq, hFr_sub, hCo_eq, hCo_pt, hHit_in hqS,
    hdp, htr, hnt, hsi, hgerm, hsign⟩

/-- **Planar-to-Planar Crossing Slide (`p1bStep2_slide_plane_to_plane`)**:
Slides a crossing at `S.sites.planeInclusion z₀` to `S.sites.planeInclusion z₁` inside
`ball 0 1 ∩ S.sites.remainingPlane (closedDisk (3/4))`, fixing `Z_prot` and an open neighborhood
of `X_forbid` and preserving all cap invariants and `p1bStep2_surfaceOrientedSign4D`. -/
theorem p1bStep2_slide_plane_to_plane
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    (S : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hImg_sub : S.image ⊆ W_amb)
    {z₀ z₁ : ℂ} (hz₀_ball : z₀ ∈ ball (0 : ℂ) 1) (hz₁_ball : z₁ ∈ ball (0 : ℂ) 1)
    (hz₀_rem : z₀ ∈ S.sites.remainingPlane (closedDisk (3 / 4)))
    (hz₁_rem : z₁ ∈ S.sites.remainingPlane (closedDisk (3 / 4)))
    {Ω_room Z_prot O_bdy X_forbid : Set M}
    (hΩ_open : IsOpen Ω_room) (hImg_Ω : Φ_emb '' S.image ⊆ Ω_room)
    (hO_open : IsOpen O_bdy) (hO_bdy : range b.map ⊆ O_bdy)
    (hO_Z : O_bdy ⊆ Z_prot) (hK_Z : K_obs ⊆ Z_prot)
    (hX_fin : X_forbid.Finite)
    (hZ_disj_pl : Disjoint (closure Z_prot)
      (Φ_emb '' (S.parametrization '' (S.sites.planeInclusion ''
        (ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4)))))))
    (hp_mem : Φ_emb (S.parametrization (S.sites.planeInclusion z₀)) ∈
      range C.disc.core ∩ Φ_emb '' S.image)
    (hOther_X : (range C.disc.core ∩ Φ_emb '' S.image) \
      {Φ_emb (S.parametrization (S.sites.planeInclusion z₀))} ⊆ X_forbid)
    (hp_nX : Φ_emb (S.parametrization (S.sites.planeInclusion z₀)) ∉ X_forbid)
    (hq_nX : Φ_emb (S.parametrization (S.sites.planeInclusion z₁)) ∉ X_forbid)
    (h_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (h_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v)
    (h_no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc w → u = v ∨ u = w ∨ v = w) :
    let p_pt := Φ_emb (S.parametrization (S.sites.planeInclusion z₀))
    let q_pt := Φ_emb (S.parametrization (S.sites.planeInclusion z₁))
    ∃ (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b) (O_X : Set M),
      IsOpen O_X ∧ X_forbid ⊆ O_X ∧
      (∀ x ∉ Ω_room, Φ x = x) ∧
      (∀ x ∈ Z_prot, Φ x = x) ∧
      (∀ x ∈ O_X, Φ x = x) ∧
      Φ p_pt = q_pt ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ Ω_room ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      range C'.disc.core ∩ Φ_emb '' S.image = ((range C.disc.core ∩ Φ_emb '' S.image) \ {p_pt}) ∪ {q_pt} ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u v) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc w → u = v ∨ u = w ∨ v = w) ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      (∀ u₀ ∈ ClosedD2, discCoreMap4D C.disc u₀ = p_pt →
        p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C'.disc) u₀ (S.sites.planeInclusion z₁) =
          p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C.disc) u₀ (S.sites.planeInclusion z₀)) := by
  intro p_pt q_pt
  have hrem_sub_src : S.sites.remainingPlane (closedDisk (3 / 4)) ⊆ S.sites.planeChartSource := fun z hz => by
    rw [HandleSites.planeChartSource, S.sites.remainingPlane_iff]
    intro p hp hmem
    exact S.sites.remainingPlane_iff.mp hz p hp (closedDisk_mem.mpr ((closedDisk_mem.mp hmem).trans (by norm_num)))
  by_cases hEqz : z₀ = z₁
  · subst hEqz
    refine ⟨SmoothDiffeo4D.refl M, C, univ, isOpen_univ, subset_univ _,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, by simp [SmoothDiffeo4D.refl], subset_union_left,
      by simp [SmoothDiffeo4D.refl], fun _ => rfl, ?_, h_dp_open, h_tr, h_no_triple, rfl, EventuallyEq.rfl, fun _ _ _ => rfl⟩
    ext y; simp only [mem_union, Set.mem_sdiff, mem_singleton_iff]
    exact ⟨fun hy => by by_cases h : y = p_pt <;> [exact Or.inr h; exact Or.inl ⟨hy, h⟩],
      by rintro (⟨hy, _⟩ | rfl); exact hy; exact hp_mem⟩
  -- Pull back `X_forbid` to `ball 0 1 ∩ remainingPlane (closedDisk (3/4))`:
  let U_pl_C : Set ℂ := ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4))
  let ψ_pl : ℂ → M := fun z => Φ_emb (S.parametrization (S.sites.planeInclusion z))
  have hψ_inj : InjOn ψ_pl U_pl_C := fun a ha b hb heq => by
    have ha_surf : S.sites.planeInclusion a ∈ S.sites.surface :=
      (S.sites.planeInclusion_mem_surface_iff (hrem_sub_src ha.2)).mpr (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp ha.1).le)
    have hb_surf : S.sites.planeInclusion b ∈ S.sites.surface :=
      (S.sites.planeInclusion_mem_surface_iff (hrem_sub_src hb.2)).mpr (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hb.1).le)
    have h1 := hΦ_inj (hImg_sub (mem_image_of_mem _ ha_surf)) (hImg_sub (mem_image_of_mem _ hb_surf)) heq
    have h2 := S.embeddingOn_parametrization.injOn ha_surf hb_surf h1
    exact S.sites.diffeoOn_planeInclusion.injOn (hrem_sub_src ha.2) (hrem_sub_src hb.2) h2
  let Z_C : Set ℂ := U_pl_C ∩ ψ_pl ⁻¹' X_forbid
  have hZC_fin : Z_C.Finite :=
    Set.Finite.of_finite_image (hX_fin.subset (by rintro _ ⟨z, hz, rfl⟩; exact hz.2))
      (hψ_inj.mono inter_subset_left)
  obtain ⟨γ, hγ_cd, hγ_inj, hγ_imm, hγ0, hγ1, hγ_in⟩ :=
    p1bStep2_planarArc_avoiding_sites S.sites hEqz hz₀_ball hz₁_ball hz₀_rem hz₁_rem
      hZC_fin (fun h => hp_nX h.2) (fun h => hq_nX h.2)
  let Γ : Set Euc2 := γ '' Icc (0 : ℝ) 1
  have hΓ_cpt : IsCompact Γ := isCompact_Icc.image hγ_cd.continuous
  -- Open neighborhood `U_dom` around `Γ` inside `ball 0 1 ∩ remainingPlane (closedDisk (3/4))`
  -- whose closure lies in `closedUnitDisk ∩ planeChartSource`:
  have hUplC_open : IsOpen U_pl_C := by
    have hcomp_cpt : IsCompact (⋃ p ∈ S.sites.sites, p.parametrize '' closedDisk (3 / 4)) :=
      S.sites.finite.isCompact_biUnion fun p _ => (isCompact_closedDisk _).image p.continuous_parametrize
    exact isOpen_ball.inter hcomp_cpt.isClosed.isOpen_compl
  let U_pl_E : Set Euc2 := complexToEuc2CLE_A8.symm ⁻¹' U_pl_C
  have hUplE_open : IsOpen U_pl_E := hUplC_open.preimage complexToEuc2CLE_A8.symm.continuous
  have hΓ_UplE : Γ ⊆ U_pl_E := by
    rintro _ ⟨t, ht, rfl⟩; exact ⟨(hγ_in t ht).1, (hγ_in t ht).2.1⟩
  obtain ⟨ε_k, hεk_pos, hεk_sub⟩ := hΓ_cpt.exists_cthickening_subset_open hUplE_open hΓ_UplE
  let K_pl : Set Euc2 := Metric.cthickening ε_k Γ
  have hKpl_cpt : IsCompact K_pl :=
    isCompact_iff_isClosed_bounded.mpr ⟨isClosed_cthickening, hΓ_cpt.isBounded.cthickening⟩
  obtain ⟨W, inv, r_norm, hr_pos, hW_o, hFW_o, hF_cd, hinv_cd, hleft, hright, _, hF_zero, hBox⟩ :=
    p1bStep2_framedSurface_planeChart S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub hKpl_cpt
      (fun u hu => hrem_sub_src (hεk_sub hu).2)
      (fun u hu => by
        have hlt := mem_ball_zero_iff.mp (hεk_sub hu).1
        rw [complexToEuc2CLE_A8_symm_norm] at hlt; exact hlt.le)
  let U_dom : Set Euc2 := Metric.thickening ε_k Γ
  have hUdom_open : IsOpen U_dom := Metric.isOpen_thickening
  have hUdom_sub : U_dom ⊆ K_pl := Metric.thickening_subset_cthickening ε_k Γ
  have hF0_eq (u : Euc2) :
      p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (u, 0)) = ψ_pl (complexToEuc2CLE_A8.symm u) := by
    simp [p1bStep2_planeChartMap, ψ_pl, FramedSurface.parametrization, HandleSites.thickenedBase]
  have hp_eq : p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (γ 0, 0)) = p_pt := by
    rw [hF0_eq, hγ0, complexToEuc2CLE_A8.symm_apply_apply]
  have hq_eq : p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (γ 1, 0)) = q_pt := by
    rw [hF0_eq, hγ1, complexToEuc2CLE_A8.symm_apply_apply]
  obtain ⟨Φ, C', O_X, hOX_o, hX_OX, hΦ_out, hΦ_Z, hΦ_OX, hΦp, hFr_eq, hFr_sub, hCo_eq, hCo_pt, hHit,
      hdp, htr, hnt, hsi, hgerm, hsign⟩ :=
    p1bStep2_slide_cap_along_arc_in_flatChart orient C hr_pos hW_o hFW_o hF_cd hinv_cd hleft hright
      hγ_cd hγ_inj hγ_imm hUdom_open (Metric.self_subset_thickening hεk_pos Γ)
      (fun u hu w hw => hBox u (hUdom_sub hu) w hw)
      hΩ_open hO_open hO_bdy hO_Z hK_Z hX_fin (hp_eq.symm ▸ hOther_X)
      (fun u hu => by
        rw [hF0_eq]
        have huC := hεk_sub (hUdom_sub hu)
        exact mem_image_of_mem Φ_emb (mem_image_of_mem S.parametrization
          ((S.sites.planeInclusion_mem_surface_iff (hrem_sub_src huC.2)).mpr
            (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp huC.1).le))))
      (fun z hz hm => (hF_zero z hz hm).1)
      (fun t ht => hImg_Ω (by
        rw [hF0_eq]
        exact mem_image_of_mem Φ_emb (mem_image_of_mem S.parametrization
          ((S.sites.planeInclusion_mem_surface_iff (hrem_sub_src (hγ_in t ht).2.1)).mpr
            (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (hγ_in t ht).1).le)))))
      (fun t ht hcl => by
        rw [hF0_eq] at hcl
        exact disjoint_left.mp hZ_disj_pl hcl
          (mem_image_of_mem Φ_emb (mem_image_of_mem S.parametrization
            (mem_image_of_mem S.sites.planeInclusion ⟨(hγ_in t ht).1, (hγ_in t ht).2.1⟩))))
      (fun t ht hx => (hγ_in t ht).2.2 ⟨⟨(hγ_in t ht).1, (hγ_in t ht).2.1⟩,
        show ψ_pl (complexToEuc2CLE_A8.symm (γ t)) ∈ X_forbid by rwa [← hF0_eq]⟩)
      (hp_eq.symm ▸ hp_mem) h_dp_open h_tr h_no_triple
  refine ⟨Φ, C', O_X, hOX_o, hX_OX, hΦ_out, hΦ_Z, hΦ_OX, hp_eq ▸ hq_eq ▸ hΦp,
    hFr_eq, hFr_sub, hCo_eq, hCo_pt, hp_eq ▸ hq_eq ▸ hHit, hdp, htr, hnt, hsi, hgerm, fun u₀ hu₀ hCu₀ => ?_⟩
  rw [p1bStep2_surfaceOrientedSign4D_plane orient S Φ_emb _ u₀ (hrem_sub_src hz₁_rem),
    p1bStep2_surfaceOrientedSign4D_plane orient S Φ_emb _ u₀ (hrem_sub_src hz₀_rem), ← hγ1, ← hγ0]
  exact hsign u₀ hu₀ (hCu₀.trans hp_eq.symm)

/-- **Torus-to-Seam Crossing Slide (`p1bStep2_slide_torus_to_seam`)**:
Slides a crossing on torus handle `p ∈ S.sites.sites` at `w₀ ∈ U_free \ punctureDisk.openDisk`
along a single quadratic arc in `U_free \ punctureDisk.parametrize '' closedDisk (1/2)` to a clean
seam point `θ ∈ unitCircleSet` (`planeInclusion (p.parametrize θ)`), fixing `Z_prot` and an open
neighborhood of `X_forbid` and preserving all cap invariants and `p1bStep2_surfaceOrientedSign4D`. -/
theorem p1bStep2_slide_torus_to_seam
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    (S : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hImg_sub : S.image ⊆ W_amb)
    {p : ScaledDisk} (hp : p ∈ S.sites.sites)
    {U_free : Set ℂ} (hUfree_open : IsOpen U_free) (hUfree_conv : Convex ℝ U_free)
    (hUfree_sq : U_free ⊆ openUnitSquare)
    (hSeam_Ufree : punctureDisk.parametrize '' unitCircleSet ⊆ U_free)
    {w₀ : ℂ} (hw₀_free : w₀ ∈ U_free) (hw₀_out : w₀ ∉ punctureDisk.openDisk)
    {Ω_room Z_prot O_bdy X_forbid : Set M}
    (hΩ_open : IsOpen Ω_room) (hImg_Ω : Φ_emb '' S.image ⊆ Ω_room)
    (hO_open : IsOpen O_bdy) (hO_bdy : range b.map ⊆ O_bdy)
    (hO_Z : O_bdy ⊆ Z_prot) (hK_Z : K_obs ⊆ Z_prot)
    (hX_fin : X_forbid.Finite)
    (hZ_disj_tor : Disjoint (closure Z_prot)
      (Φ_emb '' (S.parametrization '' (S.sites.torusInclusion p ''
        (torusParam '' (U_free \ punctureDisk.parametrize '' closedDisk (1 / 2)))))))
    (hp_mem : Φ_emb (S.parametrization (S.sites.torusInclusion p (torusParam w₀))) ∈
      range C.disc.core ∩ Φ_emb '' S.image)
    (hOther_X : (range C.disc.core ∩ Φ_emb '' S.image) \
      {Φ_emb (S.parametrization (S.sites.torusInclusion p (torusParam w₀)))} ⊆ X_forbid)
    (hp_nX : Φ_emb (S.parametrization (S.sites.torusInclusion p (torusParam w₀))) ∉ X_forbid)
    (h_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (h_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v)
    (h_no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc w → u = v ∨ u = w ∨ v = w) :
    let p_pt := Φ_emb (S.parametrization (S.sites.torusInclusion p (torusParam w₀)))
    ∃ (θ : ℂ) (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b) (O_X : Set M),
      θ ∈ unitCircleSet ∧
      Φ_emb (S.parametrization (S.sites.planeInclusion (p.parametrize θ))) ∉ X_forbid ∧
      IsOpen O_X ∧ X_forbid ⊆ O_X ∧
      (∀ x ∉ Ω_room, Φ x = x) ∧
      (∀ x ∈ Z_prot, Φ x = x) ∧
      (∀ x ∈ O_X, Φ x = x) ∧
      Φ p_pt = Φ_emb (S.parametrization (S.sites.planeInclusion (p.parametrize θ))) ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ Ω_room ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      range C'.disc.core ∩ Φ_emb '' S.image =
        ((range C.disc.core ∩ Φ_emb '' S.image) \ {p_pt}) ∪
          {Φ_emb (S.parametrization (S.sites.planeInclusion (p.parametrize θ)))} ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u v) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc w → u = v ∨ u = w ∨ v = w) ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      (∀ u₀ ∈ ClosedD2, discCoreMap4D C.disc u₀ = p_pt →
        p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C'.disc) u₀
            (S.sites.planeInclusion (p.parametrize θ)) =
          p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C.disc) u₀
            (S.sites.torusInclusion p (torusParam w₀))) := by
  intro p_pt
  -- Note `‖w₀ - squareCenter‖ ≥ 1/64`:
  have hw₀_rad : (1 / 64 : ℝ) ≤ ‖w₀ - squareCenter‖ := by
    by_contra hlt; push Not at hlt
    apply hw₀_out
    refine ⟨(64 : ℝ) • (w₀ - squareCenter), mem_ball_zero_iff.mpr ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]; linarith
    · simp only [ScaledDisk.parametrize, punctureDisk]; rw [smul_smul]; norm_num
  have hw₀_ne : w₀ - squareCenter ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let D_free : Set ℂ := U_free \ punctureDisk.parametrize '' closedDisk (1 / 2)
  have hDfree_open : IsOpen D_free :=
    hUfree_open.sdiff ((isCompact_closedDisk _).image punctureDisk.continuous_parametrize).isClosed
  have hDfree_src : ∀ z ∈ D_free, torusParam z ∈ torusChartSource := fun z hz => by
    rintro ⟨q, hq, heq⟩
    have hqe := torusParam_eq_of_interior
      (openUnitSquare_subset (punctureDisk_mem_openUnitSquare ((closedDisk_mem.mp hq).trans (by norm_num))))
      (hUfree_sq hz.1) heq
    exact hz.2 ⟨q, hq, hqe⟩
  let ψ_tor : ℂ → M := fun z => Φ_emb (S.parametrization (S.sites.torusInclusion p (torusParam z)))
  have hψ_inj : InjOn ψ_tor D_free := fun a ha b hb heq => by
    have ha_s := S.sites.torusInclusion_mem_surface hp (hDfree_src a ha)
    have hb_s := S.sites.torusInclusion_mem_surface hp (hDfree_src b hb)
    have h1 := hΦ_inj (hImg_sub (mem_image_of_mem _ ha_s)) (hImg_sub (mem_image_of_mem _ hb_s)) heq
    have h2 := S.embeddingOn_parametrization.injOn ha_s hb_s h1
    have h3 := (S.sites.diffeoOn_torusInclusion hp).injOn (hDfree_src a ha) (hDfree_src b hb) h2
    exact torusParam_eq_of_interior (openUnitSquare_subset (hUfree_sq ha.1)) (hUfree_sq hb.1) h3
  have hw₀_Dfree : w₀ ∈ D_free := ⟨hw₀_free, fun ⟨q, hq, heq⟩ => by
    have h1 : ‖w₀ - squareCenter‖ = (1 / 64 : ℝ) * ‖q‖ := by
      rw [← heq]; simp [ScaledDisk.parametrize, punctureDisk]
    linarith [closedDisk_mem.mp hq]⟩
  -- Pick a clean seam angle `θ ∈ unitCircleSet` close to `(w₀ - squareCenter) / ‖w₀ - squareCenter‖`:
  let z_dir : ℂ := (‖w₀ - squareCenter‖⁻¹ : ℝ) • (w₀ - squareCenter)
  have hzdir_norm : ‖z_dir‖ = 1 := by
    dsimp [z_dir]; rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne)]
  let θ_seq : ℕ → ℂ := fun n => z_dir * Complex.exp (Complex.I * ((1 / (10 * ((n : ℝ) + 1)) : ℝ) : ℂ))
  have hθ_unit (n : ℕ) : θ_seq n ∈ unitCircleSet := by
    rw [mem_unitCircleSet]; dsimp [θ_seq]
    rw [norm_mul, hzdir_norm, one_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hθ_inj : Injective θ_seq := fun n₁ n₂ heq => by
    have hz0 : z_dir ≠ 0 := norm_ne_zero_iff.mp (by rw [hzdir_norm]; norm_num)
    have h1 := mul_left_cancel₀ hz0 heq
    rw [Complex.exp_eq_exp_iff_exists_int] at h1
    obtain ⟨k, hk⟩ := h1
    have him := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero] at him
    have ha1 : (0 : ℝ) < 1 / (10 * ((n₁ : ℝ) + 1)) := by positivity
    have ha2 : (0 : ℝ) < 1 / (10 * ((n₂ : ℝ) + 1)) := by positivity
    have hb1 : 1 / (10 * ((n₁ : ℝ) + 1)) ≤ 1 / 10 := by
      have : (1 : ℝ) ≤ (n₁ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n₁]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hb2 : 1 / (10 * ((n₂ : ℝ) + 1)) ≤ 1 / 10 := by
      have : (1 : ℝ) ≤ (n₂ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n₂]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hk0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
        nlinarith
    subst hk0; simp only [Int.cast_zero, zero_mul, add_zero] at him
    have hinv : 10 * ((n₁ : ℝ) + 1) = 10 * ((n₂ : ℝ) + 1) := by
      have := congrArg Inv.inv him; simpa using this
    exact Nat.cast_injective (R := ℝ) (by linarith)
  let Z_C : Set ℂ := D_free ∩ ψ_tor ⁻¹' X_forbid
  have hZC_fin : Z_C.Finite :=
    Set.Finite.of_finite_image (hX_fin.subset (by rintro _ ⟨z, hz, rfl⟩; exact hz.2))
      (hψ_inj.mono inter_subset_left)
  let Bad_θ : Set ℂ := punctureDisk.parametrize ⁻¹' (Z_C ∪ {w₀})
  have hBad_fin : Bad_θ.Finite := (hZC_fin.union (finite_singleton w₀)).preimage
    punctureDisk.injective_parametrize.injOn
  have hInf : (range θ_seq).Infinite := infinite_range_of_injective hθ_inj
  obtain ⟨θ, ⟨n, rfl⟩, hθ_notBad⟩ := hInf.exists_notMem_finite hBad_fin
  let θ₀ := θ_seq n
  have hθ₀_unit : θ₀ ∈ unitCircleSet := hθ_unit n
  let w₁ : ℂ := punctureDisk.parametrize θ₀
  have hw₁_free : w₁ ∈ U_free := hSeam_Ufree (mem_image_of_mem _ hθ₀_unit)
  have hw₁_Dfree : w₁ ∈ D_free := ⟨hw₁_free, fun ⟨q, hq, heq⟩ => by
    have hqe := punctureDisk.injective_parametrize heq
    have : ‖θ₀‖ ≤ 1 / 2 := hqe ▸ closedDisk_mem.mp hq
    linarith [mem_unitCircleSet.mp hθ₀_unit]⟩
  have hw₀₁_ne : w₀ ≠ w₁ := fun h => hθ_notBad (Or.inr h.symm)
  have hseam_eq : S.sites.planeInclusion (p.parametrize θ₀) = S.sites.torusInclusion p (torusParam w₁) :=
    S.sites.circle_identification hp hθ₀_unit
  have hq_nX : Φ_emb (S.parametrization (S.sites.planeInclusion (p.parametrize θ₀))) ∉ X_forbid := by
    rw [hseam_eq]; intro hx; exact hθ_notBad (Or.inl ⟨hw₁_Dfree, hx⟩)
  -- Show the closed segment `[w₀, w₁]` lies strictly inside open `D_free`:
  have hSeg_Dfree : segment ℝ w₀ w₁ ⊆ D_free := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨hUfree_conv hw₀_free hw₁_free ha hb hab, ?_⟩
    -- Lower-bound `‖(a • w₀ + b • w₁) - squareCenter‖ > 1/128`:
    rintro ⟨q, hq, heq⟩
    have hnorm_q : ‖(a • w₀ + b • w₁) - squareCenter‖ ≤ 1 / 128 := by
      rw [← heq]; simp only [ScaledDisk.parametrize, punctureDisk, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 64)]
      linarith [closedDisk_mem.mp hq]
    have hdiff : (a • w₀ + b • w₁) - squareCenter =
        a • (w₀ - squareCenter) + b • ((1 / 64 : ℝ) • θ₀) := by
      have : squareCenter = (a + b) • squareCenter := by rw [hab, one_smul]
      conv_lhs => rw [this, add_smul]
      simp only [w₁, ScaledDisk.parametrize, punctureDisk, smul_add, smul_sub]; abel
    -- Check `‖θ₀ - z_dir‖ ≤ 1/10`, hence `Re(⟨z_dir, θ₀⟩) ≥ 7/8`:
    let α_ang : ℝ := 1 / (10 * ((n : ℝ) + 1))
    have hα_pos : 0 < α_ang := by positivity
    have hα_le : α_ang ≤ 1 / 10 := by
      have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hcos_ge : (7 / 8 : ℝ) ≤ Real.cos α_ang := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := α_ang)
      nlinarith
    have hinner_ge : (7 / 8 : ℝ) * (1 / 64) ^ 2 ≤
        inner ℝ (w₀ - squareCenter) ((1 / 64 : ℝ) • θ₀) := by
      have hw0_eq : w₀ - squareCenter = ‖w₀ - squareCenter‖ • z_dir := by
        dsimp [z_dir]; rw [← mul_assoc, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne), Complex.ofReal_one, one_mul]
      have hin : inner ℝ z_dir θ₀ = Real.cos α_ang := by
        rw [Complex.inner]
        have hmul : θ₀ * starRingEnd ℂ z_dir =
            (z_dir * starRingEnd ℂ z_dir) * Complex.exp ((α_ang : ℂ) * Complex.I) := by
          dsimp [θ₀, θ_seq, α_ang]; rw [mul_comm Complex.I]; ring
        rw [hmul, Complex.mul_conj', hzdir_norm, Complex.ofReal_one, one_pow,
          one_mul, Complex.exp_mul_I]
        simp [Complex.add_re, Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
      rw [hw0_eq, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, hin]
      have h1 : (1 / 64 : ℝ) ≤ ‖w₀ - squareCenter‖ := hw₀_rad
      nlinarith
    have hnsq : (7 / 8 : ℝ) * (1 / 64) ^ 2 ≤ ‖a • (w₀ - squareCenter) + b • ((1 / 64 : ℝ) • θ₀)‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, norm_smul,
        Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 64),
        mem_unitCircleSet.mp hθ₀_unit, mul_one, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
      have hsq1 : (1 / 64 : ℝ) ^ 2 ≤ ‖w₀ - squareCenter‖ ^ 2 := by nlinarith
      have hsq2 : (7 / 8 : ℝ) * (1 / 64) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by norm_num
      have hcomb : (a + b) ^ 2 = 1 := by rw [hab]; norm_num
      nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb]
    rw [← hdiff] at hnsq
    have hsq_le : ‖(a • w₀ + b • w₁) - squareCenter‖ ^ 2 ≤ (1 / 128 : ℝ) ^ 2 := by
      nlinarith [norm_nonneg ((a • w₀ + b • w₁) - squareCenter)]
    linarith [hnsq, hsq_le]
  -- Build smooth quadratic arc in `complexToEuc2CLE_A8 '' D_free` avoiding `Z_C`:
  let U_tor_E : Set Euc2 := complexToEuc2CLE_A8.symm ⁻¹' D_free
  have hUtorE_open : IsOpen U_tor_E := hDfree_open.preimage complexToEuc2CLE_A8.symm.continuous
  have hSeg_E : segment ℝ (complexToEuc2CLE_A8 w₀) (complexToEuc2CLE_A8 w₁) ⊆ U_tor_E := by
    rintro u ⟨a, b, ha, hb, hab, rfl⟩
    change complexToEuc2CLE_A8.symm (a • complexToEuc2CLE_A8 w₀ + b • complexToEuc2CLE_A8 w₁) ∈ D_free
    rw [map_add, map_smul, map_smul, complexToEuc2CLE_A8.symm_apply_apply, complexToEuc2CLE_A8.symm_apply_apply]
    exact hSeg_Dfree ⟨a, b, ha, hb, hab, rfl⟩
  let Z_E : Set Euc2 := complexToEuc2CLE_A8 '' Z_C
  obtain ⟨γ, hγ_cd, hγ_inj, hγ_imm, hγ0, hγ1, hγ_U, hγ_Z⟩ :=
    p1bStep2_quadArc_in_open_avoiding_fin hUtorE_open
      (fun h => hw₀₁_ne (complexToEuc2CLE_A8.injective h))
      (fun t ht => hSeg_E ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩)
      (hZC_fin.image _)
      (fun ⟨z, hz, he⟩ => hp_nX (complexToEuc2CLE_A8.injective he ▸ hz.2))
      (fun ⟨z, hz, he⟩ => hθ_notBad (Or.inl (show w₁ ∈ Z_C from complexToEuc2CLE_A8.injective he ▸ hz)))
  let Γ : Set Euc2 := γ '' Icc (0 : ℝ) 1
  have hΓ_cpt : IsCompact Γ := isCompact_Icc.image hγ_cd.continuous
  obtain ⟨ε_k, hεk_pos, hεk_sub⟩ := hΓ_cpt.exists_cthickening_subset_open hUtorE_open hγ_U
  let K_tor : Set Euc2 := Metric.cthickening ε_k Γ
  have hKtor_cpt : IsCompact K_tor :=
    isCompact_iff_isClosed_bounded.mpr ⟨isClosed_cthickening, hΓ_cpt.isBounded.cthickening⟩
  obtain ⟨W, inv, r_norm, hr_pos, hW_o, hFW_o, hF_cd, hinv_cd, hleft, hright, _, hF_zero, hBox⟩ :=
    p1bStep2_framedSurface_torusChart S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub hp hKtor_cpt
      (fun u hu => ⟨hUfree_sq (hεk_sub hu).1, (hεk_sub hu).2⟩)
  let U_dom : Set Euc2 := Metric.thickening ε_k Γ
  have hUdom_open : IsOpen U_dom := Metric.isOpen_thickening
  have hUdom_sub : U_dom ⊆ K_tor := Metric.thickening_subset_cthickening ε_k Γ
  have hF0_eq (u : Euc2) :
      p1bStep2_torusChartMap S Φ_emb p (euc2ProdToEuc4 (u, 0)) = ψ_tor (complexToEuc2CLE_A8.symm u) := by
    simp [p1bStep2_torusChartMap, ψ_tor, FramedSurface.parametrization]
  have hp_eq : p1bStep2_torusChartMap S Φ_emb p (euc2ProdToEuc4 (γ 0, 0)) = p_pt := by
    rw [hF0_eq, hγ0, complexToEuc2CLE_A8.symm_apply_apply]
  have hq_eq : p1bStep2_torusChartMap S Φ_emb p (euc2ProdToEuc4 (γ 1, 0)) =
      Φ_emb (S.parametrization (S.sites.planeInclusion (p.parametrize θ₀))) := by
    rw [hF0_eq, hγ1, complexToEuc2CLE_A8.symm_apply_apply, hseam_eq]
  obtain ⟨Φ, C', O_X, hOX_o, hX_OX, hΦ_out, hΦ_Z, hΦ_OX, hΦp, hFr_eq, hFr_sub, hCo_eq, hCo_pt, hHit,
      hdp, htr, hnt, hsi, hgerm, hsign⟩ :=
    p1bStep2_slide_cap_along_arc_in_flatChart orient C hr_pos hW_o hFW_o hF_cd hinv_cd hleft hright
      hγ_cd hγ_inj hγ_imm hUdom_open (Metric.self_subset_thickening hεk_pos Γ)
      (fun u hu w hw => hBox u (hUdom_sub hu) w hw)
      hΩ_open hO_open hO_bdy hO_Z hK_Z hX_fin (hp_eq.symm ▸ hOther_X)
      (fun u hu => by
        rw [hF0_eq]
        exact mem_image_of_mem Φ_emb (mem_image_of_mem S.parametrization
          (S.sites.torusInclusion_mem_surface hp (hDfree_src _ (hεk_sub (hUdom_sub hu))))))
      hF_zero
      (fun t ht => hImg_Ω (by
        rw [hF0_eq]
        exact mem_image_of_mem Φ_emb (mem_image_of_mem S.parametrization
          (S.sites.torusInclusion_mem_surface hp (hDfree_src _ (hγ_U ⟨t, ht, rfl⟩))))))
      (fun t ht hcl => by
        rw [hF0_eq] at hcl
        exact disjoint_left.mp hZ_disj_tor hcl
          (mem_image_of_mem Φ_emb (mem_image_of_mem S.parametrization
            (mem_image_of_mem (S.sites.torusInclusion p)
              (mem_image_of_mem torusParam (hγ_U ⟨t, ht, rfl⟩))))))
      (fun t ht hx => disjoint_left.mp hγ_Z ⟨t, ht, rfl⟩
        ⟨complexToEuc2CLE_A8.symm (γ t),
          ⟨hγ_U ⟨t, ht, rfl⟩, show ψ_tor (complexToEuc2CLE_A8.symm (γ t)) ∈ X_forbid by rwa [← hF0_eq]⟩,
          complexToEuc2CLE_A8.apply_symm_apply _⟩)
      (hp_eq.symm ▸ hp_mem) h_dp_open h_tr h_no_triple
  refine ⟨θ₀, Φ, C', O_X, hθ₀_unit, hq_nX, hOX_o, hX_OX, hΦ_out, hΦ_Z, hΦ_OX,
    hp_eq ▸ hq_eq ▸ hΦp, hFr_eq, hFr_sub, hCo_eq, hCo_pt, hp_eq ▸ hq_eq ▸ hHit,
    hdp, htr, hnt, hsi, hgerm, fun u₀ hu₀ hCu₀ => ?_⟩
  have hCu₀_tor : discCoreMap4D C.disc u₀ =
      p1bStep2_torusChartMap S Φ_emb p (euc2ProdToEuc4 (complexToEuc2CLE_A8 w₀, 0)) := by
    rw [hCu₀, ← hp_eq, hγ0]
  have hC'u₀_tor : discCoreMap4D C'.disc u₀ =
      p1bStep2_torusChartMap S Φ_emb p (euc2ProdToEuc4 (complexToEuc2CLE_A8 w₁, 0)) := by
    rw [hCo_pt u₀, hCu₀, ← hp_eq, hΦp, hγ1]
  rw [hseam_eq,
    p1bStep2_surfaceOrientedSign4D_torus orient S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub _ u₀ hp
      ⟨hUfree_sq hw₁_Dfree.1, hw₁_Dfree.2⟩ hC'u₀_tor,
    p1bStep2_surfaceOrientedSign4D_torus orient S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub _ u₀ hp
      ⟨hUfree_sq hw₀_Dfree.1, hw₀_Dfree.2⟩ hCu₀_tor,
    ← hγ1, ← hγ0]
  exact congrArg Neg.neg (hsign u₀ hu₀ (hCu₀.trans hp_eq.symm))

/-- **Universal Surface-to-Plane Crossing Slide (`p1bStep2_slide_surface_to_plane`)**:
Slides ANY crossing at `x₀ ∈ S.sites.regularInterior` to any planar target
`z₁ ∈ ball 0 1 ∩ S.sites.remainingPlane (closedDisk (3/4))` in at most 2 flat-chart slides
(torus→seam→plane, or plane→plane), fixing `Z_prot` and an open neighborhood of `X_forbid` and
preserving `dp_open`, `transverse`, `no_triple`, `discSelfInterSignSum`, collar germ, and
`p1bStep2_surfaceOrientedSign4D`. -/
theorem p1bStep2_slide_surface_to_plane
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    (S : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hImg_sub : S.image ⊆ W_amb)
    {x₀ : S.sites.ambientSurface} (hx₀_reg : x₀ ∈ S.sites.regularInterior)
    {z₁ : ℂ} (hz₁_ball : z₁ ∈ ball (0 : ℂ) 1)
    (hz₁_rem : z₁ ∈ S.sites.remainingPlane (closedDisk (3 / 4)))
    (U_free : ScaledDisk → Set ℂ)
    (hUfree_open : ∀ p ∈ S.sites.sites, IsOpen (U_free p))
    (hUfree_conv : ∀ p ∈ S.sites.sites, Convex ℝ (U_free p))
    (hUfree_sq : ∀ p ∈ S.sites.sites, U_free p ⊆ openUnitSquare)
    (hSeam_Ufree : ∀ p ∈ S.sites.sites, punctureDisk.parametrize '' unitCircleSet ⊆ U_free p)
    (hx₀_free : ∀ p ∈ S.sites.sites, ∀ w ∈ openUnitSquare \ punctureDisk.openDisk,
      S.sites.torusInclusion p (torusParam w) = x₀ → w ∈ U_free p)
    {Ω_room Z_prot O_bdy X_forbid : Set M}
    (hΩ_open : IsOpen Ω_room) (hImg_Ω : Φ_emb '' S.image ⊆ Ω_room)
    (hO_open : IsOpen O_bdy) (hO_bdy : range b.map ⊆ O_bdy)
    (hO_Z : O_bdy ⊆ Z_prot) (hK_Z : K_obs ⊆ Z_prot)
    (hX_fin : X_forbid.Finite)
    (hZ_disj_pl : Disjoint (closure Z_prot)
      (Φ_emb '' (S.parametrization '' (S.sites.planeInclusion ''
        (ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4)))))))
    (hZ_disj_tor : ∀ p ∈ S.sites.sites, Disjoint (closure Z_prot)
      (Φ_emb '' (S.parametrization '' (S.sites.torusInclusion p ''
        (torusParam '' (U_free p \ punctureDisk.parametrize '' closedDisk (1 / 2)))))))
    (hp_mem : Φ_emb (S.parametrization x₀) ∈ range C.disc.core ∩ Φ_emb '' S.image)
    (hOther_X : (range C.disc.core ∩ Φ_emb '' S.image) \ {Φ_emb (S.parametrization x₀)} ⊆ X_forbid)
    (hp_nX : Φ_emb (S.parametrization x₀) ∉ X_forbid)
    (hq_nX : Φ_emb (S.parametrization (S.sites.planeInclusion z₁)) ∉ X_forbid)
    (h_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (h_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v)
    (h_no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc w → u = v ∨ u = w ∨ v = w) :
    let p_pt := Φ_emb (S.parametrization x₀)
    let q_pt := Φ_emb (S.parametrization (S.sites.planeInclusion z₁))
    ∃ (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b) (O_X : Set M),
      IsOpen O_X ∧ X_forbid ⊆ O_X ∧
      (∀ x ∉ Ω_room, Φ x = x) ∧
      (∀ x ∈ Z_prot, Φ x = x) ∧
      (∀ x ∈ O_X, Φ x = x) ∧
      Φ p_pt = q_pt ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ Ω_room ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      range C'.disc.core ∩ Φ_emb '' S.image = ((range C.disc.core ∩ Φ_emb '' S.image) \ {p_pt}) ∪ {q_pt} ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u v) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc w → u = v ∨ u = w ∨ v = w) ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      (∀ u₀ ∈ ClosedD2, discCoreMap4D C.disc u₀ = p_pt →
        p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C'.disc) u₀ (S.sites.planeInclusion z₁) =
          p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C.disc) u₀ x₀) := by
  intro p_pt q_pt
  by_cases hpl : ∃ z₀ ∈ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4)),
      S.sites.planeInclusion z₀ = x₀
  · obtain ⟨z₀, ⟨hz₀_b, hz₀_r⟩, rfl⟩ := hpl
    exact p1bStep2_slide_plane_to_plane orient C S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub
      hz₀_b hz₁_ball hz₀_r hz₁_rem hΩ_open hImg_Ω hO_open hO_bdy hO_Z hK_Z hX_fin
      hZ_disj_pl hp_mem hOther_X hp_nX hq_nX h_dp_open h_tr h_no_triple
  · have hpq_ne : p_pt ≠ q_pt := fun hEq => by
      have hz₁_src : z₁ ∈ S.sites.planeChartSource := by
        rw [HandleSites.planeChartSource, S.sites.remainingPlane_iff]
        intro p hp hm
        exact S.sites.remainingPlane_iff.mp hz₁_rem p hp (closedDisk_mem.mpr ((closedDisk_mem.mp hm).trans (by norm_num)))
      have hz₁_surf : S.sites.planeInclusion z₁ ∈ S.sites.surface :=
        (S.sites.planeInclusion_mem_surface_iff hz₁_src).mpr (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz₁_ball).le)
      have h1 := hΦ_inj (hImg_sub (mem_image_of_mem _ hx₀_reg.1.1)) (hImg_sub (mem_image_of_mem _ hz₁_surf)) hEq
      have h2 := S.embeddingOn_parametrization.injOn hx₀_reg.1.1 hz₁_surf h1
      exact hpl ⟨z₁, ⟨hz₁_ball, hz₁_rem⟩, h2.symm⟩
    have htor : ∃ p ∈ S.sites.sites, ∃ w₀ ∈ openUnitSquare \ punctureDisk.openDisk,
        S.sites.torusInclusion p (torusParam w₀) = x₀ := by
      rcases S.sites.mem_surface_iff.mp hx₀_reg.1.1 with ⟨z, hz, rfl⟩ | ⟨p, hp, t, ht, rfl⟩
      · exfalso
        have hz_lt : ‖z‖ < 1 := (S.sites.planeInclusion_mem_interior_iff (S.sites.puncturedDisk_subset_chart hz)).mp hx₀_reg.1
        have hz_rem : z ∈ S.sites.remainingPlane (closedDisk (3 / 4)) := by
          rw [S.sites.remainingPlane_iff]; intro q hq hm
          linarith [S.sites.mem_puncturedPlane_iff.mp hz.2 q hq, closedDisk_mem.mp hm]
        exact hpl ⟨z, ⟨mem_ball_zero_iff.mpr hz_lt, hz_rem⟩, rfl⟩
      · have ht_nax : t ∉ axes :=
          (S.sites.torusInclusion_axisCircles hp (puncturedTorus_subset_chart ht)).not.mp hx₀_reg.2
        have ht_mem : t ∈ torusParam '' (openUnitSquare \ punctureDisk.openDisk) := by
          rw [puncturedTorus_openUnitSquare]; exact ⟨ht, ht_nax⟩
        obtain ⟨w₀, hw₀, rfl⟩ := ht_mem
        exact ⟨p, hp, w₀, hw₀, rfl⟩
    obtain ⟨p, hp, w₀, hw₀, rfl⟩ := htor
    have hw₀_free : w₀ ∈ U_free p := hx₀_free p hp w₀ hw₀ rfl
    let X₁ : Set M := X_forbid ∪ {q_pt}
    obtain ⟨θ, Φ₁, C₁, O_X₁, hθ_unit, hmid_nX₁, hOX₁_o, hX₁_OX₁, hΦ₁_out, hΦ₁_Z, hΦ₁_OX₁, hΦ₁p,
        hFr₁_eq, hFr₁_sub, hCo₁_eq, hCo₁_pt, hHit₁, hdp₁, htr₁, hnt₁, hsi₁, hgerm₁, hsign₁⟩ :=
      p1bStep2_slide_torus_to_seam orient C S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub hp
        (hUfree_open p hp) (hUfree_conv p hp) (hUfree_sq p hp) (hSeam_Ufree p hp) hw₀_free hw₀.2
        hΩ_open hImg_Ω hO_open hO_bdy hO_Z hK_Z (hX_fin.union (finite_singleton q_pt))
        (hZ_disj_tor p hp) hp_mem (hOther_X.trans subset_union_left)
        (fun h => h.elim hp_nX hpq_ne) h_dp_open h_tr h_no_triple
    let z_mid : ℂ := p.parametrize θ
    let mid_pt : M := Φ_emb (S.parametrization (S.sites.planeInclusion z_mid))
    have hzmid_ball : z_mid ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr
      (S.sites.norm_parametrize_lt_one hp (openSeamAnnulus_closedSeamAnnulus (unitCircle_subset_openSeamAnnulus hθ_unit)))
    have hzmid_rem : z_mid ∈ S.sites.remainingPlane (closedDisk (3 / 4)) := by
      have hpd := S.sites.circle_mem_puncturedDisk hp hθ_unit
      rw [S.sites.remainingPlane_iff]; intro q hq hm
      linarith [S.sites.mem_puncturedPlane_iff.mp hpd.2 q hq, closedDisk_mem.mp hm]
    have hmid_mem₁ : mid_pt ∈ range C₁.disc.core ∩ Φ_emb '' S.image := by
      rw [hHit₁]; exact Or.inr rfl
    have hOther₁ : (range C₁.disc.core ∩ Φ_emb '' S.image) \ {mid_pt} ⊆ X_forbid := by
      rw [hHit₁]; rintro y ⟨(hy | rfl), hne⟩
      · exact hOther_X hy
      · exact (hne rfl).elim
    obtain ⟨Φ₂, C₂, O_X₂, hOX₂_o, hX_OX₂, hΦ₂_out, hΦ₂_Z, hΦ₂_OX₂, hΦ₂p,
        hFr₂_eq, hFr₂_sub, hCo₂_eq, hCo₂_pt, hHit₂, hdp₂, htr₂, hnt₂, hsi₂, hgerm₂, hsign₂⟩ :=
      p1bStep2_slide_plane_to_plane orient C₁ S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub
        hzmid_ball hz₁_ball hzmid_rem hz₁_rem hΩ_open hImg_Ω hO_open hO_bdy hO_Z hK_Z hX_fin
        hZ_disj_pl hmid_mem₁ hOther₁ (fun h => hmid_nX₁ (Or.inl h)) hq_nX hdp₁ htr₁ hnt₁
    refine ⟨Φ₁.trans Φ₂, C₂, O_X₁ ∩ O_X₂, hOX₁_o.inter hOX₂_o,
      subset_inter (subset_union_left.trans hX₁_OX₁) hX_OX₂,
      fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_out x hx, hΦ₂_out x hx],
      fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_Z x hx, hΦ₂_Z x hx],
      fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_OX₁ x hx.1, hΦ₂_OX₂ x hx.2],
      by change Φ₂ (Φ₁ p_pt) = q_pt; rw [hΦ₁p, hΦ₂p],
      by rw [hFr₂_eq, hFr₁_eq, ← image_comp]; rfl,
      hFr₂_sub.trans (union_subset hFr₁_sub subset_union_right),
      by rw [hCo₂_eq, hCo₁_eq, ← image_comp]; rfl,
      fun u => by change discCoreMap4D C₂.disc u = Φ₂ (Φ₁ (discCoreMap4D C.disc u)); rw [hCo₂_pt u, hCo₁_pt u],
      ?_, hdp₂, htr₂, hnt₂, hsi₂.trans hsi₁, hgerm₂.trans hgerm₁, fun u₀ hu₀ hCu₀ => ?_⟩
    · rw [hHit₂, hHit₁]
      ext y; simp only [mem_union, Set.mem_sdiff, mem_singleton_iff]
      constructor
      · rintro (⟨(⟨hy, hnp⟩ | rfl), hnm⟩ | rfl)
        · exact Or.inl ⟨hy, hnp⟩
        · exact (hnm rfl).elim
        · exact Or.inr rfl
      · rintro (⟨hy, hnp⟩ | rfl)
        · refine Or.inl ⟨Or.inl ⟨hy, hnp⟩, fun h => hmid_nX₁ (Or.inl (h ▸ hOther_X ⟨hy, hnp⟩))⟩
        · exact Or.inr rfl
    · have hC₁u₀ : discCoreMap4D C₁.disc u₀ = mid_pt := by rw [hCo₁_pt u₀, hCu₀, hΦ₁p]
      exact (hsign₂ u₀ hu₀ hC₁u₀).trans (hsign₁ u₀ hu₀ hCu₀)

end FramedSurfaceSlideOps

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_slide_plane_to_plane
#print axioms Poincare4DModern.Core.p1bStep2_slide_torus_to_seam
#print axioms Poincare4DModern.Core.p1bStep2_slide_surface_to_plane
