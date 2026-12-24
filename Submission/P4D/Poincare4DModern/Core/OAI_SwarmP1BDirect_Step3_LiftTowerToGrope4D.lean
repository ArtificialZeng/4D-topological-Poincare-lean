import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_LiftHelpers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Module 4C-2: Inductive OAI Tower → `SmoothModelGrope4D` Lift

Provides the unified inductive lifting machinery from positive-genus OAI sub-towers into literal
`SmoothModelGrope4D b d`:
1. **`P1BStep3PolarLiftSpec`**: uniform inductive specification across polar-collar widths `η`
   and radii `ρ_base`, tracking compact internal (`K_body ⊆ U_box`) and external (`K_ext ⊆ E_open`)
   carriers.
2. **`p1bStep3_lift_oaiStage6_inner`** (Mode I, purely inside `U_box`) and
   **`p1bStep3_lift_oaiStage6_outer`** (Mode II, using external caps `C_out`): base cases (`d = 0`).
3. **`p1bStep3_lift_oaiTower_step`**: uniform inductive step (`d → d + 1`) assembling a literal
   `SmoothModelGrope4D b (d + 1)` via `p1bStep3_oaiStage_to_smoothModelSurface` and
   `p1bStep3_oai_child_sideSeparatedBoxes` (supporting arbitrary mixed Mode I / Mode II branches).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Inductive Polar Lift Specification & Base Cases (`d = 0`) -/

section PolarLiftSpec

/-- Unified inductive specification for lifting an OAI sub-tower attached along `g` inside
`U_box ⊆ W` (with external cap carriers `E_caps` and open external cap carriers `E_open`) into a
literal `SmoothModelGrope4D b d` for any sufficiently small polar-collar width `η` and radius `ρ_base`. -/
def P1BStep3PolarLiftSpec
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (d : ℕ) (g : FramedCircle) (W U_box : Set complexTwoSpace)
    (Φ : complexTwoSpace → M) (E_caps E_open : Set M) : Prop :=
  ∃ η_max : ℝ, 0 < η_max ∧ η_max ≤ 1 / 2 ∧
    ∀ {η : ℝ}, 0 < η → η < η_max →
      ∃ (ρ_max : ℝ) (K_body : Set complexTwoSpace) (K_ext : Set M),
        0 < ρ_max ∧
        IsCompact K_body ∧ K_body ⊆ U_box ∧
        IsCompact K_ext ∧ K_ext ⊆ E_open ∧
        ∀ (ρ_base : ℝ), 0 < ρ_base → ρ_base < ρ_max →
          ∀ {b : FramedDiskBoundary M K} {TW : Euc4 → Euc4}
            (_hTW_cd : ContDiff ℝ ∞ TW)
            (_hTW_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ TW z))
            (_hTW_inj : Function.Injective TW)
            (_hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
            (_hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2)
            (_hTW_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2 → TW z = z)
            {sgn : ℝ} (_hsgn : |sgn| = 1),
            (∀ p : attachingRegion,
              b.map p = Φ (g.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p.1))))) →
            ∃ G : SmoothModelGrope4D b d,
              SmoothModelGrope4D.bodyCarrier G ⊆ Φ '' W ∧
              (∀ y ∈ SmoothModelGrope4D.bodyCarrier G,
                y ∈ Φ '' K_body ∨
                ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                  y = Φ (g.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) ∧
              SmoothModelGrope4D.capsCarrier G ⊆
                Φ '' K_body ∪ E_caps ∪
                (Φ '' (g.chart ''
                  (p1bStep3_polarCollarMap η ρ_base sgn ''
                    (TW '' (handleToEuc4 '' {p : StandardHandle | 1 - η / 8 ≤ ‖(p.1 : Euc2)‖}))))) ∧
              (∀ y ∈ SmoothModelGrope4D.openCapsCarrier G,
                y ∈ Φ '' K_body ∪ K_ext ∨
                ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1 ∧
                  y = Φ (g.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p)))))

/-- **Base Case `d = 0`, Mode I (Inner-Contracted Stage 6 inside `U_box`)**:
Lifts ANY Stage-6 `r₆ : TowerStage .partiallyCapped` purely internally inside `U_box` (`E_caps = E_open = ∅`). -/
theorem p1bStep3_lift_oaiStage6_inner
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (r₆ : TowerStage .partiallyCapped)
    {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hr₆_W : r₆.support ⊆ W)
    (hW_K : Disjoint (Φ '' W) K)
    (hUbox_o : IsOpen U_box) (hUbox_W : U_box ⊆ W) (hUbox_sub : r₆.interiorSupport ⊆ U_box)
    (hUbox_disj_bdy : Disjoint U_box r₆.surface.attachingBoundary.support) :
    P1BStep3PolarLiftSpec (K := K) 0 r₆.surface.attachingBoundary W U_box Φ ∅ ∅ := by
  obtain ⟨d, hgerm, hd⟩ := p1bStep3_stage6_innerContract r₆ hUbox_o hUbox_sub
  refine ⟨1 / 2, by norm_num, le_rfl, fun {η} hη0 hη1 => ?_⟩
  obtain ⟨K_in, ρ_max, hKin_cpt, hKin_sub, hρ_pos, hCap⟩ :=
    p1bStep3_framedDisk_to_smoothCap r₆.surface.attachingBoundary d hWo hΦ_cd hΦ_bij hΦ_inj hW_K
      hUbox_o hUbox_W (r₆.surface.attachingBoundary_subset_image.trans (subset_union_left.trans hr₆_W))
      hUbox_disj_bdy hd hgerm hη0 hη1
  refine ⟨ρ_max, K_in, ∅, hρ_pos, hKin_cpt, hKin_sub, isCompact_empty, Subset.rfl,
    fun ρ_base hρ0 hρ_lt {b TW} hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id {sgn} hsgn hb_eq => ?_⟩
  obtain ⟨C, hCrng, hCzone⟩ :=
    hCap ρ_base hρ0 hρ_lt hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩; rw [← C.disc.agrees_boundary p]; exact hCrng ⟨p.1, rfl⟩
  · rintro _ ⟨p, rfl⟩
    exact Or.inr ⟨p.1, by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith, hb_eq p⟩
  · rintro _ ⟨p, rfl⟩
    by_cases hp : ‖(p.1 : Euc2)‖ < 1
    · rcases hCzone p hp with hKin | ⟨hge, hEq⟩
      · exact Or.inl (Or.inl hKin)
      · exact Or.inr ⟨_, ⟨_, ⟨_, ⟨_, ⟨p, hge, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hEq.symm⟩
    · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hp)
      let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
      rw [C.disc.agrees_boundary q, hb_eq q]
      exact Or.inr ⟨_, ⟨_, ⟨_, ⟨_, ⟨p, show 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ by linarith, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    have hplt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
    rcases hCzone p hplt with hKin | ⟨hge, hEq⟩
    · exact Or.inl (Or.inl hKin)
    · exact Or.inr ⟨p, hge, hplt, hEq⟩

/-- **Base Case `d = 0`, Mode II (Outer-Contracted Stage 6 with external caps `C_out`)**:
Lifts ANY Stage-6 `r₆ : TowerStage .partiallyCapped` using external caps `C_out o` whose open
interiors avoid `Φ '' r₆.surface.image`. -/
theorem p1bStep3_lift_oaiStage6_outer
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (r₆ : TowerStage .partiallyCapped)
    {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hr₆_W : r₆.support ⊆ W)
    (hW_K : Disjoint (Φ '' W) K)
    (hUbox_o : IsOpen U_box) (hUbox_W : U_box ⊆ W) (hUbox_sub : r₆.interiorSupport ⊆ U_box)
    (hUbox_disj_bdy : Disjoint U_box r₆.surface.attachingBoundary.support)
    {b_out : r₆.Outlet → FramedDiskBoundary M K}
    (C_out : ∀ o : r₆.Outlet, SmoothCap4D (b_out o))
    (hOut_collar : ∀ o : r₆.Outlet,
      ((C_out o).disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle] (Φ ∘ (r₆.outletCircle o).chart))
    (hOut_disj : ∀ o : r₆.Outlet,
      Disjoint ((C_out o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Φ '' r₆.surface.image)) :
    P1BStep3PolarLiftSpec (K := K) 0 r₆.surface.attachingBoundary W U_box Φ
      (⋃ o : r₆.Outlet, Set.range (C_out o).disc.framing)
      (⋃ o : r₆.Outlet, (C_out o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := by
  classical
  obtain ⟨η₀, hη₀_pos, hη₀_half, hη₀_sites⟩ := p1bStep3_sites_exists_eta r₆.surface.sites
  obtain ⟨ρ_w, hρw_pos, hρw_mem⟩ := p1bStep3_polarCollar_mem_open_of_support_sub hWo
    (r₆.surface.attachingBoundary_subset_image.trans (subset_union_left.trans hr₆_W))
  refine ⟨η₀, hη₀_pos, hη₀_half.le, fun {η} hη0 hη_lt => ?_⟩
  have hη1 : η < 1 / 2 := lt_trans hη_lt hη₀_half
  have hη_sites : ∀ p ∈ r₆.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η :=
    fun p hp => by linarith [hη₀_sites p hp]
  obtain ⟨hKs_cpt, hKs_sub, hKs_disj⟩ :=
    p1bStep3_oai_surface_innerCore_compact r₆.surface hη0 hη1 hη_sites
  let K_s0 : Set complexTwoSpace := r₆.surface.chart '' ((r₆.surface.sites.planeInclusion ''
        (r₆.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
      ⋃ p ∈ r₆.surface.sites.sites, r₆.surface.sites.torusInclusion p '' puncturedTorus) ×ˢ
        ({(0 : ℂ)} : Set ℂ))
  have hKs0_cpt : IsCompact K_s0 :=
    (hKs_cpt.prod isCompact_singleton).image_of_continuousOn
      (r₆.surface.diffeoOn.cont.mono (fun _ h => ⟨hKs_sub h.1, h.2⟩))
  have hKs0_sub_U : K_s0 ⊆ U_box := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    have hmem_img : r₆.surface.chart (s, 0) ∈ r₆.surface.image := ⟨s, hKs_sub hs, rfl⟩
    have hnot_bdy : r₆.surface.chart (s, 0) ∉ r₆.surface.attachingBoundary.support :=
      Set.disjoint_left.mp hKs_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩
    exact hUbox_sub (Or.inl ⟨hmem_img, hnot_bdy⟩)
  obtain ⟨O_v, hOv_o, hKs0_Ov, hOv_cl_cpt, hOv_cl_sub⟩ :=
    p1bStep3_compact_sub_open_closure hKs0_cpt hUbox_o hKs0_sub_U
  have hVamb_o : IsOpen (Φ '' O_v) :=
    p1bStep3_open_image_of_contMDiff_bij hWo hΦ_cd hΦ_bij hOv_o
      (subset_closure.trans (hOv_cl_sub.trans hUbox_W))
  have hVamb_K : Disjoint (Φ '' O_v) K :=
    hW_K.mono_left (image_mono (subset_closure.trans (hOv_cl_sub.trans hUbox_W)))
  obtain ⟨K_in_box, K_ext, ρ_max0, hKin_cpt, hKin_sub, hKext_cpt, hKext_sub, hρ0_pos, hOut⟩ :=
    p1bStep3_stage6_outerContract_to_smoothCap r₆ hWo hΦ_cd hΦ_bij hΦ_inj hr₆_W hW_K
      hUbox_o hUbox_W hUbox_sub hUbox_disj_bdy hVamb_o hη0 hη1 hη_sites (image_mono hKs0_Ov) hVamb_K
      C_out hOut_collar hOut_disj
  let K_body : Set complexTwoSpace := K_in_box ∪ closure O_v
  have hKb_cpt : IsCompact K_body := hKin_cpt.union hOv_cl_cpt
  have hKb_sub : K_body ⊆ U_box := union_subset hKin_sub hOv_cl_sub
  refine ⟨min ρ_max0 ρ_w, K_body, K_ext, lt_min hρ0_pos hρw_pos, hKb_cpt, hKb_sub, hKext_cpt, hKext_sub,
    fun ρ_base hρ0 hρ_lt {b TW} hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id {sgn} hsgn hb_eq => ?_⟩
  have hρ_max0 : ρ_base < ρ_max0 := lt_of_lt_of_le hρ_lt (min_le_left _ _)
  have hρ_wlt : ρ_base < ρ_w := lt_of_lt_of_le hρ_lt (min_le_right _ _)
  obtain ⟨C, _, hCopen⟩ :=
    hOut ρ_base hρ0 hρ_max0 hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    rw [hb_eq p]
    exact mem_image_of_mem Φ (hρw_mem hη0 hη1 hρ0 hρ_wlt hsgn hTW_norm hTW_snd p)
  · rintro _ ⟨p, rfl⟩
    exact Or.inr ⟨p.1, by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith, hb_eq p⟩
  · rintro _ ⟨p, rfl⟩
    by_cases hp : ‖(p.1 : Euc2)‖ < 1
    · rcases hCopen _ ⟨p, mem_ball_zero_iff.mpr hp, rfl⟩ with ((hKin | hKext) | hV) | ⟨p', hge, _, hEq⟩
      · exact Or.inl (Or.inl (image_mono subset_union_left hKin))
      · exact Or.inl (Or.inr (by
          rcases mem_iUnion.mp (hKext_sub hKext) with ⟨o, ho⟩
          exact mem_iUnion.mpr ⟨o, image_subset_range _ _ ho⟩))
      · exact Or.inl (Or.inl (image_mono (subset_closure.trans subset_union_right) hV))
      · exact Or.inr ⟨_, ⟨_, ⟨_, ⟨_, ⟨p', hge, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hEq.symm⟩
    · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hp)
      let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
      rw [C.disc.agrees_boundary q, hb_eq q]
      exact Or.inr ⟨_, ⟨_, ⟨_, ⟨_, ⟨p, show 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ by linarith, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  · intro y hy
    rcases hCopen y hy with ((hKin | hKext) | hV) | ⟨p, hge, hlt, hEq⟩
    · exact Or.inl (Or.inl (image_mono subset_union_left hKin))
    · exact Or.inl (Or.inr hKext)
    · exact Or.inl (Or.inl (image_mono (subset_closure.trans subset_union_right) hV))
    · exact Or.inr ⟨p, hge, hlt, hEq⟩

/-! ## Section 3 — Uniform Inductive Step (`d → d + 1`) -/

set_option maxHeartbeats 1600000 in
/-- **Uniform Inductive Lift Step (`d → d + 1`)**:
Given an admissible positive-genus `.uncapped` attachment `Tower.attach r h` inside `U_box ⊆ W`
whose children admit height-`d` polar lifts in arbitrary sub-boxes with closed external cap rooms
`E_caps o ⊇ E_open o` avoiding `Φ '' r.surface.image` and sibling supports `Φ '' (h o').support`,
constructs the height-`(d + 1)` polar lift `P1BStep3PolarLiftSpec (d + 1)`. -/
theorem p1bStep3_lift_oaiTower_step
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {d : ℕ}
    (r : TowerStage .uncapped) (hne : r.surface.sites.sites.Nonempty)
    (h : r.Outlet → Tower) (hadm : (Tower.attach r h).Admissible)
    {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hT_W : (Tower.attach r h).support ⊆ W)
    (hW_K : Disjoint (Φ '' W) K)
    (hUbox_o : IsOpen U_box) (hUbox_W : U_box ⊆ W)
    (hUbox_sub : (Tower.attach r h).interiorSupport ⊆ U_box)
    (_hUbox_disj_bdy : Disjoint U_box r.surface.attachingBoundary.support)
    (E_caps E_open : r.Outlet → Set M)
    (hEc_cl : ∀ o, IsClosed (E_caps o))
    (hEo_sub : ∀ o, E_open o ⊆ E_caps o)
    (hEc_surf : ∀ o, Disjoint (E_caps o) (Φ '' r.surface.image))
    (hEc_sib : ∀ o o', o ≠ o' → Disjoint (E_caps o) (Φ '' (h o').support))
    (hChild : ∀ (o : r.Outlet) (U_c : Set complexTwoSpace),
      IsOpen U_c → U_c ⊆ U_box → (h o).interiorSupport ⊆ U_c →
      Disjoint U_c (h o).attachingBoundary.support →
      P1BStep3PolarLiftSpec (K := K) d (h o).attachingBoundary W U_c Φ (E_caps o) (E_open o)) :
    P1BStep3PolarLiftSpec (K := K) (d + 1) r.surface.attachingBoundary W U_box Φ
      (⋃ o : r.Outlet, E_caps o) (⋃ o : r.Outlet, E_open o) := by
  classical
  let _instO : Fintype r.Outlet := Fintype.ofFinite r.Outlet
  let _instS : Fintype r.surface.sites.sites := r.surface.sites.finite.fintype
  have hr_W : r.surface.image ⊆ W := (subset_union_left.trans (Tower.stage h)).trans hT_W
  obtain ⟨U_c0, ρ_side, hρside_pos, hUc0_o, hUc0_sub, hUc0_int, hUc0_disj, hUc0_pw, hUc0_side⟩ :=
    p1bStep3_oai_child_sideSeparatedBoxes hadm hWo hT_W hUbox_o hUbox_sub
  -- Shrink each child box to avoid all other children's closed external cap carriers `E_caps o`.
  let U_c : r.Outlet → Set complexTwoSpace := fun o' =>
    U_c0 o' ∩ (W ∩ Φ ⁻¹' (⋃ o : {o : r.Outlet // o ≠ o'}, E_caps o.1)ᶜ)
  have hUc_o : ∀ o', IsOpen (U_c o') := fun o' =>
    (hUc0_o o').inter (hΦ_cd.continuousOn.isOpen_inter_preimage hWo
      (isClosed_iUnion_of_finite fun (o : {o : r.Outlet // o ≠ o'}) => hEc_cl o.1).isOpen_compl)
  have hUc_sub : ∀ o', U_c o' ⊆ U_box := fun o' => inter_subset_left.trans (hUc0_sub o')
  have hUc_int : ∀ o', (h o').interiorSupport ⊆ U_c o' := fun o' x hx => by
    refine ⟨hUc0_int o' hx, hT_W (Tower.child_subset h o' ((h o').nostrict hx)), ?_⟩
    intro hmem; rcases mem_iUnion.mp hmem with ⟨⟨o, hne'⟩, ho⟩
    exact Set.disjoint_left.mp (hEc_sib o o' hne') ho ⟨x, (h o').nostrict hx, rfl⟩
  have hUc_disj_r : ∀ o', Disjoint (U_c o') r.support := fun o' =>
    (hUc0_disj o').mono_left inter_subset_left
  have hUc_disj_bdy : ∀ o', Disjoint (U_c o') (h o').attachingBoundary.support := fun o' =>
    (hUc_disj_r o').mono_right ((hadm.entry o').framedCircle_image_eq ▸
      ((r.tips o').trans r.nostrict))
  have hUc_pw : Pairwise (fun o₁ o₂ => Disjoint (U_c o₁) (U_c o₂)) :=
    fun _ _ hne' => (hUc0_pw hne').mono inter_subset_left inter_subset_left
  have hEc_disj_Uc : ∀ o o', o ≠ o' → Disjoint (E_caps o) (Φ '' U_c o') := by
    intro o o' hne'; rw [Set.disjoint_right]
    rintro _ ⟨x, hx, rfl⟩ hmem
    exact hx.2.2 (mem_iUnion.mpr ⟨⟨o, hne'⟩, hmem⟩)
  -- Separate ALL external caps `⋃ o, E_caps o` from `r.surface` BEFORE choosing `η_c`.
  have hEc_open : IsOpen (W ∩ Φ ⁻¹' (⋃ o : r.Outlet, E_caps o)ᶜ) :=
    hΦ_cd.continuousOn.isOpen_inter_preimage hWo (isClosed_iUnion_of_finite hEc_cl).isOpen_compl
  have hEc_surf_sub : r.surface.chart '' (r.surface.sites.surface ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆
      W ∩ Φ ⁻¹' (⋃ o : r.Outlet, E_caps o)ᶜ := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    refine ⟨hr_W ⟨s, hs, rfl⟩, fun hmem => ?_⟩
    rcases mem_iUnion.mp hmem with ⟨o, ho⟩
    exact Set.disjoint_left.mp (hEc_surf o) ho ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  obtain ⟨ρ_ec, hρec_pos, hρec_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r.surface hWo hr_W
      r.surface.sites.isCompact_surface Subset.rfl hEc_open hEc_surf_sub
  have hEc_disj_tube : ∀ o : r.Outlet,
      Disjoint (E_caps o) (Φ '' (r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_ec)))) := by
    intro o; rw [Set.disjoint_right]
    rintro _ ⟨_, hx, rfl⟩ hm
    exact (hρec_sub hx).2 (mem_iUnion.mpr ⟨o, hm⟩)
  -- Gather child lift specs and `SameBoundaryGerm` radii.
  have hSpec_c (o : r.Outlet) :=
    hChild o (U_c o) (hUc_o o) (hUc_sub o) (hUc_int o) (hUc_disj_bdy o)
  choose η_max_c hηc_pos _ hLift_c using hSpec_c
  choose δ_germ hδg_pos hδg_eq using fun o : r.Outlet => p1bStep3_sameBoundaryGerm_polar_eq (hadm.entry o)
  obtain ⟨η₀, hη₀_pos, hη₀_half, hη₀_sites⟩ := p1bStep3_sites_exists_eta r.surface.sites
  obtain ⟨e_r, U_surf, _, _, ρ_tube0, _, _, he_eq, _, hsurf_sub, hρt0_pos, htube_sub0, _⟩ :=
    p1bStep3_oai_stage_openTube r.surface hWo hr_W
  obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
  refine ⟨η₀, hη₀_pos, hη₀_half.le, fun {η} hη0 hη_lt => ?_⟩
  have hη1 : η < 1 / 2 := lt_trans hη_lt hη₀_half
  have hη_sites : ∀ p ∈ r.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η :=
    fun p hp => by linarith [hη₀_sites p hp]
  obtain ⟨ρ_surf, ρ_tube, hρsurf_pos, hρtube_pos, hSurf⟩ :=
    p1bStep3_oaiStage_to_smoothModelSurface r.surface hne hWo hΦ_cd hΦ_bij hΦ_inj hr_W hW_K
      hη0 hη1 hη_sites
  -- Compactly contained open neighborhood `O_surf ⊆ U_box` of the inner core of `r.surface`.
  obtain ⟨hKs_cpt, hKs_sub, hKs_disj⟩ :=
    p1bStep3_oai_surface_innerCore_compact r.surface hη0 hη1 hη_sites
  let K_s0 : Set complexTwoSpace := r.surface.chart '' ((r.surface.sites.planeInclusion ''
        (r.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
      ⋃ p ∈ r.surface.sites.sites, r.surface.sites.torusInclusion p '' puncturedTorus) ×ˢ
        ({(0 : ℂ)} : Set ℂ))
  have hKs0_cpt : IsCompact K_s0 :=
    (hKs_cpt.prod isCompact_singleton).image_of_continuousOn
      (r.surface.diffeoOn.cont.mono (fun _ h => ⟨hKs_sub h.1, h.2⟩))
  have hKs0_sub_U : K_s0 ⊆ U_box := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    have hmem_img : r.surface.chart (s, 0) ∈ r.surface.image := ⟨s, hKs_sub hs, rfl⟩
    have hnot_bdy : r.surface.chart (s, 0) ∉ r.surface.attachingBoundary.support :=
      Set.disjoint_left.mp hKs_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩
    exact hUbox_sub (Tower.stageInterior_subset h (Or.inl ⟨hmem_img, hnot_bdy⟩))
  obtain ⟨O_surf, hOsurf_o, hKs0_Osurf, hOsurf_cl_cpt, hOsurf_cl_sub⟩ :=
    p1bStep3_compact_sub_open_closure hKs0_cpt hUbox_o hKs0_sub_U
  obtain ⟨ρ_Os, hρOs_pos, hρOs_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r.surface hWo hr_W hKs_cpt hKs_sub hOsurf_o hKs0_Osurf
  -- Choose a single uniform child collar width `η_c` smaller than ALL pre-`η_c` separation radii.
  let S_η : Finset ℝ :=
    insert (1 / 4 : ℝ) (insert (ρ_tube / 2) (insert (ρ_tube0 / 2) (insert (4 * ρ_Os)
      (insert (4 * ρ_side) (insert (4 * ρ_ec)
        ((Finset.univ.image fun o : r.Outlet => η_max_c o / 2) ∪
         (Finset.univ.image fun o : r.Outlet => δ_germ o / 2)))))))
  have hSη_ne : S_η.Nonempty := Finset.insert_nonempty _ _
  let η_c : ℝ := S_η.min' hSη_ne
  have hηc0 : 0 < η_c := by
    dsimp only [η_c]; rw [Finset.lt_min'_iff]; intro x hx
    simp only [S_η, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | ⟨o, rfl⟩ | ⟨o, rfl⟩
    · norm_num
    · positivity
    · positivity
    · positivity
    · positivity
    · positivity
    · linarith [hηc_pos o]
    · linarith [hδg_pos o]
  have hηc_4 : η_c ≤ 1 / 4 := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_tube : η_c ≤ ρ_tube / 2 := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_tube0 : η_c ≤ ρ_tube0 / 2 := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_Os : η_c ≤ 4 * ρ_Os := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_side : η_c ≤ 4 * ρ_side := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_ec : η_c ≤ 4 * ρ_ec := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_max : ∀ o : r.Outlet, η_c < η_max_c o := fun o => by
    have h1 : η_c ≤ η_max_c o / 2 := Finset.min'_le S_η _ (by
      simp only [S_η, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨o, rfl⟩)))))))
    linarith [hηc_pos o]
  have hηc_germ : ∀ o : r.Outlet, η_c < δ_germ o := fun o => by
    have h1 : η_c ≤ δ_germ o / 2 := Finset.min'_le S_η _ (by
      simp only [S_η, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨o, rfl⟩)))))))
    linarith [hδg_pos o]
  -- Instantiate child lifts at `η_c`.
  choose ρ_c K_c K_ext_c hρc_pos hKc_cpt hKc_sub hKextc_cpt hKextc_sub hGc using
    fun o : r.Outlet => hLift_c o hηc0 (hηc_max o)
  -- Separate each `K_c o` from `r.surface`'s normal tube (used for `S.thickening`).
  choose ρ_sep_b hρsb_pos hSep_b using fun o : r.Outlet =>
    p1bStep3_oai_compact_disj_surfaceTube r.surface hWo hr_W (hKc_cpt o)
      ((hUc_disj_r o).mono (hKc_sub o) subset_union_left)
  let K_body : Set complexTwoSpace := closure O_surf ∪ ⋃ o : r.Outlet, K_c o
  let K_ext : Set M := ⋃ o : r.Outlet, K_ext_c o
  have hKb_cpt : IsCompact K_body := hOsurf_cl_cpt.union (isCompact_iUnion hKc_cpt)
  have hKb_sub : K_body ⊆ U_box := union_subset hOsurf_cl_sub (iUnion_subset fun o => (hKc_sub o).trans (hUc_sub o))
  have hKext_cpt : IsCompact K_ext := isCompact_iUnion hKextc_cpt
  have hKext_sub : K_ext ⊆ ⋃ o : r.Outlet, E_open o := iUnion_mono hKextc_sub
  let R_all : Finset ℝ :=
    insert ρ_surf (insert (1 / (2 * Real.pi)) (insert δ_pt (insert (ρ_tube / 2)
      (insert (ρ_tube0 / 2) (insert ρ_Os (insert ρ_side (insert ρ_ec
        (insert (4 * (1 - η_c / 8))
          ((Finset.univ.image fun o : r.Outlet => 8 * ρ_c o) ∪
           (Finset.univ.image fun o : r.Outlet => 8 * δ_germ o) ∪
           (Finset.univ.image ρ_sep_b))))))))))
  have hRall_ne : R_all.Nonempty := Finset.insert_nonempty _ _
  let ρ_max : ℝ := R_all.min' hRall_ne
  have hρmax_pos : 0 < ρ_max := by
    dsimp only [ρ_max]; rw [Finset.lt_min'_iff]; intro x hx
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | (⟨o, rfl⟩ | ⟨o, rfl⟩) | ⟨o, rfl⟩
    · exact hρsurf_pos
    · positivity
    · exact hδpt_pos
    · positivity
    · positivity
    · exact hρOs_pos
    · exact hρside_pos
    · exact hρec_pos
    · linarith
    · linarith [hρc_pos o]
    · linarith [hδg_pos o]
    · exact hρsb_pos o
  refine ⟨ρ_max, K_body, K_ext, hρmax_pos, hKb_cpt, hKb_sub, hKext_cpt, hKext_sub,
    fun ρ_base hρ0 hρ_lt {b TW} hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id {sgn} hsgn hb_eq => ?_⟩
  have hρ_surf : ρ_base < ρ_surf := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_pi : ρ_base < 1 / (2 * Real.pi) := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_pt : ρ_base < δ_pt := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_tube : ρ_base < ρ_tube / 2 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_tube0 : ρ_base < ρ_tube0 / 2 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_Os : ρ_base < ρ_Os := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_side : ρ_base < ρ_side := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_ec : ρ_base < ρ_ec := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_rad_c : ρ_base < 4 * (1 - η_c / 8) := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_c_lt : ∀ o : r.Outlet, ρ_base < 8 * ρ_c o := fun o =>
    lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
      simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨o, rfl⟩))))))))))))
  have hρ_g_lt : ∀ o : r.Outlet, ρ_base < 8 * δ_germ o := fun o =>
    lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
      simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨o, rfl⟩))))))))))))
  have hρ_sb_lt : ∀ o : r.Outlet, ρ_base < ρ_sep_b o := fun o =>
    lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
      simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨o, rfl⟩)))))))))))
  obtain ⟨e, S, hG, hS_W, hS_tube, hS_twoZone, _, hS_torNorm, hS_basis, _, _, _⟩ :=
    hSurf ρ_base hρ0 hρ_surf hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
  let ρ_tor : ℝ := ρ_base / 8
  let lam_tor : ℝ := 2 * Real.pi * ρ_tor
  have hρtor_pos : 0 < ρ_tor := by positivity
  have hlam0 : 0 < lam_tor := by positivity
  have hlam1 : lam_tor ≤ 1 := by
    dsimp only [lam_tor, ρ_tor]
    have h1 : 2 * Real.pi * (ρ_base / 8) < 2 * Real.pi * ((1 / (2 * Real.pi)) / 8) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have h2 : 2 * Real.pi * ((1 / (2 * Real.pi)) / 8) = 1 / 8 := by field_simp [Real.pi_ne_zero]
    linarith
  obtain ⟨hH_cd, hH_pos, hH_per⟩ := p1bStep3_pinchBridgeLift_props hlam0 hlam1
  let TW_n : Euc4 → Euc4 := p1bStep3_collarTwistEuc4 η_c (p1bStep3_pinchBridgeLift lam_tor)
  obtain ⟨hTWn_cd, hTWn_bij, hTWn_inj, hTWn_norm, hTWn_snd, hTWn_id⟩ :=
    p1bStep3_collarTwistEuc4_props hηc0 (by linarith) hH_cd hH_pos hH_per
  -- Index map from `Fin S.toThickened.genus ⊕ Fin S.toThickened.genus` to `r.Outlet`.
  let outOf : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus → r.Outlet :=
    Sum.elim (fun j => ⟨(e (j.cast hG), .first), Or.inl rfl⟩)
      (fun j => ⟨(e (j.cast hG), .second), Or.inl rfl⟩)
  let sgnOf : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus → ℝ :=
    Sum.elim (fun _ => sgn) (fun _ => -sgn)
  let bdyOf : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus → FramedDiskBoundary M K :=
    Sum.elim S.toThickened.basisA S.toThickened.basisB
  have houtOf_inj : Function.Injective outOf := by
    rintro (j₁ | j₁) (j₂ | j₂) hEq
    · exact congrArg Sum.inl (Fin.ext (by simpa using congrArg Fin.val (e.injective (congrArg (fun o : r.Outlet => o.1.1) hEq))))
    · exact TorusFactor.noConfusion (congrArg (fun o : r.Outlet => o.1.2) hEq)
    · exact TorusFactor.noConfusion (congrArg (fun o : r.Outlet => o.1.2) hEq)
    · exact congrArg Sum.inr (Fin.ext (by simpa using congrArg Fin.val (e.injective (congrArg (fun o : r.Outlet => o.1.1) hEq))))
  have hsgnOf : ∀ x, |sgnOf x| = 1 := by rintro (j | j) <;> simp [sgnOf, hsgn]
  have hOutChart_eq : ∀ o : r.Outlet,
      (r.outletCircle o).chart = r.surface.chart ∘ r.surface.sites.outletChart o.1.1.1 o.1.2 1 := fun o => by
    rw [TowerStage.outletCircle, r.surface.outgoingBoundary_eq, r.freeFactorUntwisted o.1 o.2]
  have hb_match : ∀ (x : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus) (p : attachingRegion),
      (bdyOf x).map p = Φ ((h (outOf x)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p.1)))) := by
    rintro (j | j) p
    · have h1 := (hS_basis (j.cast hG) η_c hηc0 p).1
      have hcast : (j.cast hG).cast hG.symm = j := Fin.ext rfl
      rw [hcast] at h1
      have hgerm_eq := hδg_eq (outOf (Sum.inl j)) hηc0 (hηc_germ _) hρtor_pos (by dsimp [ρ_tor]; linarith [hρ_g_lt (outOf (Sum.inl j))])
        hsgn hTWn_norm hTWn_snd p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)
      dsimp only [bdyOf, sgnOf]
      simp only [Sum.elim_inl]
      rw [h1, hgerm_eq, hOutChart_eq _, Function.comp_apply]
      dsimp only [outOf, TW_n, lam_tor, ρ_tor]
      rw [p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith) p]
      rfl
    · have h1 := (hS_basis (j.cast hG) η_c hηc0 p).2
      have hcast : (j.cast hG).cast hG.symm = j := Fin.ext rfl
      rw [hcast] at h1
      have hgerm_eq := hδg_eq (outOf (Sum.inr j)) hηc0 (hηc_germ _) hρtor_pos (by dsimp [ρ_tor]; linarith [hρ_g_lt (outOf (Sum.inr j))])
        (by rwa [abs_neg]) hTWn_norm hTWn_snd p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)
      dsimp only [bdyOf, sgnOf]
      simp only [Sum.elim_inr]
      rw [h1, hgerm_eq, hOutChart_eq _, Function.comp_apply]
      dsimp only [outOf, TW_n, lam_tor, ρ_tor]
      rw [p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith) p]
      rfl
  choose G_x hGx_W hGx_body hGx_caps hGx_open using fun x =>
    hGc (outOf x) ρ_tor hρtor_pos (by dsimp [ρ_tor]; linarith [hρ_c_lt (outOf x)])
      hTWn_cd hTWn_bij hTWn_inj hTWn_norm hTWn_snd hTWn_id (hsgnOf x) (hb_match x)
  -- Uniform collar geometry for every child `x` at `1 - η_c / 8 ≤ ‖p.1‖ ≤ 1`.
  have hCol_props : ∀ (x : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus) (p : StandardHandle),
      1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      let o := outOf x
      let w_pol := p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p))
      let t := (o.1.2.outletCoordinates w_pol).1
      let w := (o.1.2.outletCoordinates w_pol).2
      (h o).attachingBoundary.chart w_pol = r.surface.chart (r.surface.sites.torusInclusion o.1.1.1 t, w) ∧
      t ∈ puncturedTorus ∧ ‖w‖ ≤ ρ_side ∧ ‖w‖ ≤ 2 * ρ_ec ∧ ‖w‖ ≤ 2 * ρ_Os ∧
      ‖w‖ < ρ_tube ∧ ‖w‖ < ρ_tube0 ∧
      (o.1.2 = .first → 0 < w.re) ∧ (o.1.2 = .second → w.re < 0) ∧
      (‖(p.1 : Euc2)‖ < 1 → ρ_tor < ‖w‖) := by
    intro x p hge o w_pol t w
    set u_t := (euc4ToEuc2Prod (TW_n (handleToEuc4 p))).1
    set v_t := (euc4ToEuc2Prod (TW_n (handleToEuc4 p))).2
    have hu_lo : 1 - η_c / 8 ≤ ‖u_t‖ := by rw [hTWn_norm]; simpa [handleToEuc4] using hge
    have hu_le : ‖u_t‖ ≤ 1 := by rw [hTWn_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
    have hp2_le : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by
      simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    have hv0 : |v_t 0| ≤ 3 / 2 := by
      dsimp only [v_t]; rw [hTWn_snd]
      have h1 : |(euc4ToEuc2Prod (handleToEuc4 p)).2 0| ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ :=
        Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 (0 : Fin 2)
      linarith
    have hv1 : |v_t 1| ≤ 3 / 2 := by
      dsimp only [v_t]; rw [hTWn_snd]
      have h1 : |(euc4ToEuc2Prod (handleToEuc4 p)).2 1| ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ :=
        Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 (1 : Fin 2)
      linarith
    have hρtor_rad : ρ_tor < (1 - η_c / 8) / 2 := by dsimp [ρ_tor]; linarith
    have hw_eq : w_pol = p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (euc2ProdToEuc4 (u_t, v_t)) := by
      simp [w_pol, u_t, v_t, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hout := p1bStep3_polarCollarMap_outlet_props hηc0 (by linarith) hρtor_pos (hsgnOf x)
      hρtor_rad hu_lo hu_le hv0 hv1 o.1.2
    have hwnorm : ‖w‖ ≤ η_c / 8 + ρ_base / 4 := by
      dsimp only [w]; rw [hw_eq]; have h1 := hout.2.2.1; dsimp only [ρ_tor] at h1; linarith
    have hgerm_eq : (h o).attachingBoundary.chart w_pol =
        r.surface.chart (r.surface.sites.torusInclusion o.1.1.1 t, w) := by
      rw [hδg_eq o hηc0 (hηc_germ o) hρtor_pos (by dsimp [ρ_tor]; linarith [hρ_g_lt o])
        (hsgnOf x) hTWn_norm hTWn_snd p hge, hOutChart_eq o]
      simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one]
      rfl
    refine ⟨hgerm_eq, ?_, by linarith, by linarith, by linarith, by linarith, by linarith,
      by dsimp only [w]; rw [hw_eq]; exact hout.1, by dsimp only [w]; rw [hw_eq]; exact hout.2.1, fun hlt => ?_⟩
    · dsimp only [t]; rw [hw_eq]
      exact hδpt o.1.2 _ _ (lt_of_le_of_lt hout.2.2.2 (by dsimp [ρ_tor]; linarith))
    · dsimp only [w]; rw [hw_eq]
      exact p1bStep3_polarCollarMap_exit_norm_gt hηc0 (by linarith) hρtor_pos (hsgnOf x)
        hρtor_rad hu_lo (by rw [hTWn_norm]; simpa [handleToEuc4] using hlt) hv1 o.1.2
  have hCol_in_Osurf : ∀ x (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      (h (outOf x)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p))) ∈ O_surf := by
    intro x p hge
    obtain ⟨heq, ht, _, _, hOs, _, _, _, _, _⟩ := hCol_props x p hge
    rw [heq]
    exact hρOs_sub ⟨_, ⟨Or.inr (mem_iUnion₂.mpr ⟨(outOf x).1.1.1, (outOf x).1.1.2, _, ht, rfl⟩),
      mem_closedBall_zero_iff.mpr hOs⟩, rfl⟩
  -- Disjointness between distinct children's collars.
  have hCol_pw_disj : ∀ x₁ x₂ (p₁ p₂ : StandardHandle), x₁ ≠ x₂ →
      1 - η_c / 8 ≤ ‖(p₁.1 : Euc2)‖ → 1 - η_c / 8 ≤ ‖(p₂.1 : Euc2)‖ →
      Φ ((h (outOf x₁)).attachingBoundary.chart
          (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x₁) (TW_n (handleToEuc4 p₁)))) ≠
        Φ ((h (outOf x₂)).attachingBoundary.chart
          (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x₂) (TW_n (handleToEuc4 p₂)))) := by
    intro x₁ x₂ p₁ p₂ hne' hge₁ hge₂ hEq
    obtain ⟨heq₁, ht₁, _, _, hOs₁, _, ht0₁, hpos₁, hneg₁, _⟩ := hCol_props x₁ p₁ hge₁
    obtain ⟨heq₂, ht₂, _, _, hOs₂, _, ht0₂, hpos₂, hneg₂, _⟩ := hCol_props x₂ p₂ hge₂
    have hm1W : (h (outOf x₁)).attachingBoundary.chart _ ∈ W :=
      hUbox_W (hOsurf_cl_sub (subset_closure (hCol_in_Osurf x₁ p₁ hge₁)))
    have hm2W : (h (outOf x₂)).attachingBoundary.chart _ ∈ W :=
      hUbox_W (hOsurf_cl_sub (subset_closure (hCol_in_Osurf x₂ p₂ hge₂)))
    have h1 := hΦ_inj hm1W hm2W hEq
    rw [heq₁, heq₂] at h1
    have hs1 : (r.surface.sites.torusInclusion (outOf x₁).1.1.1 _, _) ∈ e_r.source :=
      (htube_sub0 ⟨hsurf_sub (r.surface.sites.torus_mem_surface (outOf x₁).1.1.2 _ ht₁),
        mem_ball_zero_iff.mpr ht0₁⟩).1
    have hs2 : (r.surface.sites.torusInclusion (outOf x₂).1.1.1 _, _) ∈ e_r.source :=
      (htube_sub0 ⟨hsurf_sub (r.surface.sites.torus_mem_surface (outOf x₂).1.1.2 _ ht₂),
        mem_ball_zero_iff.mpr ht0₂⟩).1
    have h2 := e_r.injOn hs1 hs2 (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
    have h3 := r.surface.sites.torusInclusion_eq (outOf x₁).1.1.2 (outOf x₂).1.1.2
      (puncturedTorus_subset_chart ht₁) (puncturedTorus_subset_chart ht₂) (congrArg Prod.fst h2)
    have hw_eq := congrArg Prod.snd h2
    have hne_o : outOf x₁ ≠ outOf x₂ := fun h => hne' (houtOf_inj h)
    have hf_ne : (outOf x₁).1.2 ≠ (outOf x₂).1.2 := fun hf =>
      hne_o (Subtype.ext (Prod.ext (Subtype.ext h3.1) hf))
    cases hf1 : (outOf x₁).1.2 <;> cases hf2 : (outOf x₂).1.2
    · exact hf_ne (hf1.trans hf2.symm)
    · linarith [hpos₁ hf1, hneg₂ hf2, congrArg Complex.re hw_eq]
    · linarith [hneg₁ hf1, hpos₂ hf2, congrArg Complex.re hw_eq]
    · exact hf_ne (hf1.trans hf2.symm)
  -- Disjointness of `Φ '' K_c (outOf x₁)` from `x₂`'s collar (`x₁ ≠ x₂`).
  have hKc_disj_col : ∀ x₁ x₂ (p₂ : StandardHandle), x₁ ≠ x₂ → 1 - η_c / 8 ≤ ‖(p₂.1 : Euc2)‖ →
      Φ ((h (outOf x₂)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x₂) (TW_n (handleToEuc4 p₂)))) ∉ Φ '' K_c (outOf x₁) := by
    intro x₁ x₂ p₂ hne' hge₂ ⟨y, hy, hEq⟩
    have h1 := hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hy)))
      (hUbox_W (hOsurf_cl_sub (subset_closure (hCol_in_Osurf x₂ p₂ hge₂)))) hEq
    obtain ⟨heq₂, ht₂, hside₂, _, _, _, _, hpos₂, hneg₂, _⟩ := hCol_props x₂ p₂ hge₂
    rw [heq₂] at h1
    exact hUc0_side (outOf x₁) (outOf x₂) (fun h => hne' (houtOf_inj h)) _ _ ht₂ hside₂ hpos₂ hneg₂
      (h1 ▸ (hKc_sub _ hy).1)
  -- Child body meets `S.toThickened.thickening` ONLY on `range (bdyOf x).map`.
  have hChild_inter_stage : ∀ x : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus,
      SmoothModelGrope4D.bodyCarrier (G_x x) ∩ S.toThickened.thickening = Set.range (bdyOf x).map := by
    intro x
    apply Subset.antisymm _ (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (G_x x))
      (by rcases x with j | j; exact S.toThickened.basisA_subset j; exact S.toThickened.basisB_subset j))
    rintro y ⟨hy_b, hy_S⟩
    rcases hGx_body x _ hy_b with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
    · exfalso
      have hsub : r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_b (outOf x))) :=
        image_mono (Set.prod_mono Subset.rfl
          (closedBall_subset_closedBall (by linarith [hρ_sb_lt (outOf x)])))
      rcases hS_tube hy_S with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube_sub0 ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by have := mem_closedBall_zero_iff.mp hw; linarith)⟩).2
      have hz_eq := hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hz'W hEq.symm
      exact Set.disjoint_left.mp (hSep_b (outOf x)) hz (hz_eq ▸ hsub hz')
    · by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exfalso
        obtain ⟨heq, ht, _, _, _, htube, _, _, _, hexit⟩ := hCol_props x p hge
        rw [heq] at hy_S
        have hle := hS_torNorm (Sum.elim (fun j => j.cast hG) (fun j => j.cast hG) x) _ _ ht
          (by rcases x with j | j <;> exact hy_S) htube
        dsimp only [ρ_tor] at hexit
        linarith [hexit hlt]
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        exact ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩,
          by simpa [TW_n] using hb_match x ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩⟩
  -- Pairwise disjoint child bodies.
  have hChild_pw : Pairwise (fun x₁ x₂ : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (G_x x₁)) (SmoothModelGrope4D.bodyCarrier (G_x x₂))) := by
    intro x₁ x₂ hne'; rw [Set.disjoint_left]
    intro y hy₁ hy₂
    rcases hGx_body x₁ _ hy₁ with hK₁ | ⟨p₁, hge₁, rfl⟩
    · rcases hGx_body x₂ _ hy₂ with hK₂ | ⟨p₂, hge₂, hEq⟩
      · rcases hK₁ with ⟨z₁, hz₁, rfl⟩; rcases hK₂ with ⟨z₂, hz₂, hEq⟩
        have hz := hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz₁))) (hUbox_W (hUc_sub _ (hKc_sub _ hz₂))) hEq.symm
        exact Set.disjoint_left.mp (hUc_pw fun h => hne' (houtOf_inj h)) (hKc_sub _ hz₁) (hz ▸ hKc_sub _ hz₂)
      · exact hKc_disj_col x₁ x₂ p₂ hne' hge₂ (hEq ▸ hK₁)
    · rcases hGx_body x₂ _ hy₂ with hK₂ | ⟨p₂, hge₂, hEq⟩
      · exact hKc_disj_col x₂ x₁ p₁ hne'.symm hge₁ hK₂
      · exact hCol_pw_disj x₁ x₂ p₁ p₂ hne' hge₁ hge₂ hEq
  -- Every child's `openCapsCarrier` avoids `S.thickening` and ALL child bodies.
  have hChild_open_disj_one : ∀ x y_idx : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus,
      Disjoint (SmoothModelGrope4D.openCapsCarrier (G_x x)) (SmoothModelGrope4D.bodyCarrier (G_x y_idx)) := by
    intro x y_idx
    by_cases hxy : x = y_idx
    · rw [hxy]; exact p1bStep3_grope_openCaps_disj_body (G_x y_idx)
    · rw [Set.disjoint_left]; intro y hy_o hy_b
      rcases hGx_open x _ hy_o with (hKx | hKe) | ⟨p₁, hge₁, _, rfl⟩
      · rcases hGx_body y_idx _ hy_b with hKy | ⟨p₂, hge₂, hEq⟩
        · rcases hKx with ⟨z₁, hz₁, rfl⟩; rcases hKy with ⟨z₂, hz₂, hEq⟩
          have hz := hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz₁))) (hUbox_W (hUc_sub _ (hKc_sub _ hz₂))) hEq.symm
          exact Set.disjoint_left.mp (hUc_pw fun h => hxy (houtOf_inj h)) (hKc_sub _ hz₁) (hz ▸ hKc_sub _ hz₂)
        · exact hKc_disj_col x y_idx p₂ hxy hge₂ (hEq ▸ hKx)
      · rcases hGx_body y_idx _ hy_b with ⟨z₂, hz₂, rfl⟩ | ⟨p₂, hge₂, rfl⟩
        · exact Set.disjoint_left.mp (hEc_disj_Uc (outOf x) (outOf y_idx) fun h => hxy (houtOf_inj h))
            (hEo_sub _ (hKextc_sub _ hKe)) ⟨z₂, hKc_sub _ hz₂, rfl⟩
        · obtain ⟨heq₂, ht₂, _, hec₂, _, _, _, _, _, _⟩ := hCol_props y_idx p₂ hge₂
          rw [heq₂] at hKe
          exact Set.disjoint_left.mp (hEc_disj_tube (outOf x)) (hEo_sub _ (hKextc_sub _ hKe))
            ⟨_, ⟨_, ⟨r.surface.sites.torus_mem_surface (outOf y_idx).1.1.2 _ ht₂,
              mem_closedBall_zero_iff.mpr hec₂⟩, rfl⟩, rfl⟩
      · rcases hGx_body y_idx _ hy_b with hKy | ⟨p₂, hge₂, hEq⟩
        · exact hKc_disj_col y_idx x p₁ (Ne.symm hxy) hge₁ hKy
        · exact hCol_pw_disj x y_idx p₁ p₂ hxy hge₁ hge₂ hEq
  have hChild_open_disj : ∀ x : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus,
      Disjoint (SmoothModelGrope4D.openCapsCarrier (G_x x))
        (S.toThickened.thickening ∪
          (⋃ j, SmoothModelGrope4D.bodyCarrier (G_x (Sum.inl j))) ∪
          (⋃ j, SmoothModelGrope4D.bodyCarrier (G_x (Sum.inr j)))) := by
    intro x
    refine Disjoint.union_right (Disjoint.union_right ?_ (disjoint_iUnion_right.mpr fun j => hChild_open_disj_one x (Sum.inl j)))
      (disjoint_iUnion_right.mpr fun j => hChild_open_disj_one x (Sum.inr j))
    rw [Set.disjoint_left]; intro y hy_o hy_S
    rcases hGx_open x _ hy_o with (⟨z, hz, rfl⟩ | hKe) | ⟨p, hge, hlt, rfl⟩
    · rcases hS_tube hy_S with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube_sub0 ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by have := mem_closedBall_zero_iff.mp hw; linarith)⟩).2
      have hz_eq := hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hz'W hEq.symm
      exact Set.disjoint_left.mp (hSep_b (outOf x)) hz (hz_eq ▸
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_sb_lt (outOf x)]))) hz')
    · exact Set.disjoint_left.mp (hEc_disj_tube (outOf x)) (hEo_sub _ (hKextc_sub _ hKe))
        (image_mono (image_mono (Set.prod_mono Subset.rfl
          (closedBall_subset_closedBall (by linarith [hρ_ec])))) (hS_tube hy_S))
    · obtain ⟨heq, ht, _, _, _, htube, _, _, _, hexit⟩ := hCol_props x p hge
      rw [heq] at hy_S
      have hle := hS_torNorm (Sum.elim (fun j => j.cast hG) (fun j => j.cast hG) x) _ _ ht
        (by rcases x with j | j <;> exact hy_S) htube
      dsimp only [ρ_tor] at hexit
      linarith [hexit hlt]
  -- Assemble the `SmoothModelGrope4D b (d + 1)`!
  let G : SmoothModelGrope4D b (d + 1) :=
    { stage := S
      childA := fun j => G_x (Sum.inl j)
      childB := fun j => G_x (Sum.inr j)
      childA_inter_stage := fun j => hChild_inter_stage (Sum.inl j)
      childB_inter_stage := fun j => hChild_inter_stage (Sum.inr j)
      child_body_pw := fun x₁ x₂ hne' => by
        rcases x₁ with j₁ | j₁ <;> rcases x₂ with j₂ | j₂ <;> exact hChild_pw hne'
      child_openCaps_disj_body := fun x => by
        rcases x with j | j <;> exact hChild_open_disj _ }
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · refine union_subset (union_subset hS_W (iUnion_subset fun j => hGx_W (Sum.inl j)))
      (iUnion_subset fun j => hGx_W (Sum.inr j))
  · intro y hy
    rcases hy with (hyS | hyA) | hyB
    · rcases hS_twoZone y hyS with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩ | hcol
      · refine Or.inl ⟨_, Or.inl (subset_closure (hρOs_sub ⟨(s, w), ⟨hs,
          closedBall_subset_closedBall (by linarith) hw⟩, rfl⟩)), rfl⟩
      · exact Or.inr hcol
    · rcases mem_iUnion.mp hyA with ⟨j, hj⟩
      rcases hGx_body (Sum.inl j) _ hj with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
      · exact Or.inl ⟨z, Or.inr (mem_iUnion.mpr ⟨outOf (Sum.inl j), hz⟩), rfl⟩
      · exact Or.inl ⟨_, Or.inl (subset_closure (hCol_in_Osurf (Sum.inl j) p hge)), rfl⟩
    · rcases mem_iUnion.mp hyB with ⟨j, hj⟩
      rcases hGx_body (Sum.inr j) _ hj with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
      · exact Or.inl ⟨z, Or.inr (mem_iUnion.mpr ⟨outOf (Sum.inr j), hz⟩), rfl⟩
      · exact Or.inl ⟨_, Or.inl (subset_closure (hCol_in_Osurf (Sum.inr j) p hge)), rfl⟩
  · refine union_subset (iUnion_subset fun j y hy => ?_) (iUnion_subset fun j y hy => ?_)
    all_goals
      rename_i j y hy
      rcases (by first | exact hGx_caps (Sum.inl j) hy | exact hGx_caps (Sum.inr j) hy) with (⟨z, hz, rfl⟩ | hEc) | hCol
      · exact Or.inl (Or.inl ⟨z, Or.inr (mem_iUnion.mpr ⟨_, hz⟩), rfl⟩)
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨_, hEc⟩))
      · rcases hCol with ⟨_, ⟨_, ⟨_, ⟨_, ⟨p, hge, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        exact Or.inl (Or.inl ⟨_, Or.inl (subset_closure (hCol_in_Osurf _ p hge)), rfl⟩)
  · intro y hy
    rcases hy with hyA | hyB
    · rcases mem_iUnion.mp hyA with ⟨j, hj⟩
      rcases hGx_open (Sum.inl j) _ hj with (⟨z, hz, rfl⟩ | hKe) | ⟨p, hge, _, rfl⟩
      · exact Or.inl (Or.inl ⟨z, Or.inr (mem_iUnion.mpr ⟨outOf (Sum.inl j), hz⟩), rfl⟩)
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨outOf (Sum.inl j), hKe⟩))
      · exact Or.inl (Or.inl ⟨_, Or.inl (subset_closure (hCol_in_Osurf (Sum.inl j) p hge)), rfl⟩)
    · rcases mem_iUnion.mp hyB with ⟨j, hj⟩
      rcases hGx_open (Sum.inr j) _ hj with (⟨z, hz, rfl⟩ | hKe) | ⟨p, hge, _, rfl⟩
      · exact Or.inl (Or.inl ⟨z, Or.inr (mem_iUnion.mpr ⟨outOf (Sum.inr j), hz⟩), rfl⟩)
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨outOf (Sum.inr j), hKe⟩))
      · exact Or.inl (Or.inl ⟨_, Or.inl (subset_closure (hCol_in_Osurf (Sum.inr j) p hge)), rfl⟩)

end PolarLiftSpec

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_lift_oaiTower_step
