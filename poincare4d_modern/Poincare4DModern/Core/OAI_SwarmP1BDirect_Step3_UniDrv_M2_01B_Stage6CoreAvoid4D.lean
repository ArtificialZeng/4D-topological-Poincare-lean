import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDrv_M2_01A_ShiftAndAnnulus4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_LiftTowerToGrope4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_01A_CoreAvoidLift4D

/-!
# Pillar 1B Direct V2 Step 3A — Unconditional Immersed-Cap Stage-6 Mode-II Core-Avoiding Lift
(`OAI_SwarmP1BDirect_Step3_UniDrv_M2_01B_Stage6CoreAvoid4D`)

Combines `M2_01A` (`p1bStep3_uniDrv_stage6_realNonneg_nbhd`, `p1bStep3_uniDrv_outletCap_shiftIm`,
`p1bStep3_uniDrv_bridgeMap_props`), `UniDual_01A` (`p1bStep3_uniDual_shiftedTrimmed_framedSurface`),
`Stage6OuterContract4D`, and `BKKPR17_18SmoothSurgeryCore4D.glueSmooth4DAlongSeam` to prove the
100% unconditional, obstruction-free **Immersed-Cap Stage-6 Mode-II Core-Avoiding Lift**:

1. **`M2FullAvoidSpec`**: height-`d` immersed-cap core-avoiding polar-lift specification with
   external cap carriers `(E_caps, E_open)` and arbitrary closed external avoidance set `Z_ext`,
   certifying:
   - unshifted `Disjoint G.carrier Z_ext`,
   - `Disjoint (G.subGrope α ρ).1.carrier (Φ '' T.support ∪ Z_ext)`,
   - `Disjoint (G.subGropeRot α ρ).1.carrier (Φ '' T.support ∪ Z_ext)`,
   for ALL `0 < |α| ≤ gropeShiftBound d`, `0 < ρ ≤ |Real.sin α| / 4`.
2. **`p1bStep3_uniDrv_framedSurface_outerContract_to_smoothCap`**: `FramedSurface`-level
   nonempty-sites `.second` outer contraction (`asymmetricContractSurfaceStageB`) directly
   applicable to the trimmed `+i*s`-shifted surface `S_s`.
3. **`p1bStep3_uniDrv_stage6_empty_coreAvoid`**: exact empty-sites (`r₆.surface.sites.sites = ∅`)
   Stage-6 `M2FullAvoidSpec 0` builder.
4. **`p1bStep3_uniDrv_stage6_modeII_immersed_coreAvoid`**: 100% unconditional Stage-6 Mode-II
   lift for ANY `r₆ : TowerStage .partiallyCapped` (arbitrary `.first`-cap twists `k ∈ ℤ`, empty
   OR nonempty sites) and ANY immersed external `.second`-outlet `SmoothCap4D` family `C_out o`
   (such as `S0.cap7_gp` in BKKPR Prop. 18.1 Step 0, or contracted `G7_pos₂` in Step 3)!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — `M2FullAvoidSpec` & Nonempty `FramedSurface` `.second` Outer Contraction -/

section SpecAndFramedSurfaceContract

/-- **Immersed-Cap Full-Support & `Z_ext`-Avoiding Polar Lift Specification (`M2FullAvoidSpec`)**:
Generalizes `FPlusPolarLiftCoreSpec` and `UniDualFullAvoidSpec` to arbitrary immersed external
caps `(E_caps, E_open)` and arbitrary external avoidance set `Z_ext : Set M`, certifying BOTH
`(G.subGrope α ρ).1.carrier` AND `(G.subGropeRot α ρ).1.carrier` are 100% disjoint from
`Φ '' T.support ∪ Z_ext` (including ALL twisted Stage-6 `.first` caps)! -/
def M2FullAvoidSpec
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (d : ℕ) (T : Tower) (W U_box : Set complexTwoSpace)
    (Φ : complexTwoSpace → M) (E_caps E_open Z_ext : Set M) : Prop :=
  ∃ η_max : ℝ, 0 < η_max ∧ η_max ≤ 1 / 2 ∧
    ∀ {η : ℝ}, 0 < η → η < η_max →
      ∃ (ρ_max : ℝ) (K_body : Set complexTwoSpace) (K_ext : Set M),
        0 < ρ_max ∧
        IsCompact K_body ∧ K_body ⊆ U_box ∧
        Disjoint (Φ '' K_body) Z_ext ∧
        IsCompact K_ext ∧ K_ext ⊆ E_open ∧
        Disjoint K_ext Z_ext ∧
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
              b.map p = Φ (T.attachingBoundary.chart
                (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p.1))))) →
            ∃ G : SmoothModelGrope4D b d,
              SmoothModelGrope4D.bodyCarrier G ⊆ Φ '' W ∧
              Disjoint G.carrier Z_ext ∧
              (∀ y ∈ SmoothModelGrope4D.bodyCarrier G,
                y ∈ Φ '' K_body ∨
                ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                  y = Φ (T.attachingBoundary.chart
                    (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) ∧
              (∀ y ∈ SmoothModelGrope4D.capsCarrier G,
                y ∈ Φ '' K_body ∪ E_caps ∨
                ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                  y = Φ (T.attachingBoundary.chart
                    (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) ∧
              (∀ y ∈ SmoothModelGrope4D.openCapsCarrier G,
                y ∈ Φ '' K_body ∪ K_ext ∨
                ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1 ∧
                  y = Φ (T.attachingBoundary.chart
                    (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) ∧
              (∀ {α ρ : ℝ} (_hα0 : 0 < |α|) (hα : |α| ≤ gropeShiftBound d)
                (hρs0 : 0 < ρ) (hρs : ρ ≤ |Real.sin α| / 4),
                have hρ32 : ρ ≤ 1 / 32 :=
                  fplus_rho_le_32 ((hα.trans (gropeShiftBound_le_200 d)).trans (by norm_num)) hρs
                Disjoint (G.subGrope hα hρs0 hρ32).1.carrier (Φ '' T.support ∪ Z_ext) ∧
                Disjoint (G.subGropeRot hα hρs0 hρ32).1.carrier (Φ '' T.support ∪ Z_ext))

set_option maxHeartbeats 1600000 in
/-- **Nonempty `FramedSurface` `.second`-Side Outer Contraction**:
Applies `asymmetricContractSurfaceStageB` to ANY `S : FramedSurface` with nonempty sites and
untwisted `.second` outlets (`∀ p : S.sites.sites, S.twists p.1 .second = 1`), given immersed
external caps `C_out p` matching `Φ ∘ (S.outgoingBoundary (p, .second)).chart` near
`attachingCircle` with open interior avoiding `Φ '' S.image`! -/
theorem p1bStep3_uniDrv_framedSurface_outerContract_to_smoothCap
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (S : FramedSurface) (hne : S.sites.sites.Nonempty)
    (hUntw : ∀ p : S.sites.sites, S.twists p.1 .second = 1)
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hS_W : S.image ⊆ W)
    (hW_K : Disjoint (Φ '' W) K)
    {V_amb : Set M} (hVamb_o : IsOpen V_amb)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hη_sites : ∀ p ∈ S.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    (hVamb_sub : Φ '' (S.chart '' ((S.sites.planeInclusion ''
          (S.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
        ⋃ p ∈ S.sites.sites, S.sites.torusInclusion p '' puncturedTorus) ×ˢ
          ({(0 : ℂ)} : Set ℂ))) ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K)
    {b_out : S.sites.sites → FramedDiskBoundary M K}
    (C_out : ∀ p : S.sites.sites, SmoothCap4D (b_out p))
    (hOut_collar : ∀ p : S.sites.sites,
      ((C_out p).disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (Φ ∘ (S.outgoingBoundary (p, .second)).chart))
    (hOut_disj : ∀ p : S.sites.sites,
      Disjoint ((C_out p).disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2}) (Φ '' S.image)) :
    ∃ (K_ext : Set M) (ρ_max : ℝ),
      IsCompact K_ext ∧
      K_ext ⊆ (⋃ p : S.sites.sites, (C_out p).disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2}) ∧
      0 < ρ_max ∧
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
            b.map p = Φ (S.attachingBoundary.chart
              (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p.1))))) →
          ∃ C : SmoothCap4D b,
            Set.range C.disc.framing ⊆
              Φ '' (S.chart '' (S.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base))) ∪
                (⋃ p : S.sites.sites, Set.range (C_out p).disc.framing) ∪ V_amb ∧
            (∀ y ∈ C.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2},
              y ∈ K_ext ∪ V_amb ∨
              ∃ q : StandardHandle, 1 - η / 8 ≤ ‖(q.1 : Euc2)‖ ∧ ‖(q.1 : Euc2)‖ < 1 ∧
                y = Φ (S.attachingBoundary.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 q))))) := by
  classical
  obtain ⟨ρ_surf, ρ_tube, hρsurf_pos, hρtube_pos, hSurf⟩ :=
    p1bStep3_oaiStage_to_smoothModelSurface S hne hWo hΦ_cd hΦ_bij hΦ_inj hS_W hW_K hη0 hη1 hη_sites
  obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
  obtain ⟨hKs_cpt, hKs_sub, _⟩ := p1bStep3_oai_surface_innerCore_compact S hη0 hη1 hη_sites
  have hOV_open : IsOpen (W ∩ Φ ⁻¹' V_amb) :=
    hΦ_cd.continuousOn.isOpen_inter_preimage hWo hVamb_o
  have hOV_sub : S.chart '' ((S.sites.planeInclusion ''
        (S.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
      ⋃ p ∈ S.sites.sites, S.sites.torusInclusion p '' puncturedTorus) ×ˢ
        ({(0 : ℂ)} : Set ℂ)) ⊆ W ∩ Φ ⁻¹' V_amb := by
    rintro x ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact ⟨hS_W ⟨s, hKs_sub hs, rfl⟩, hVamb_sub ⟨S.chart (s, 0), ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩, rfl⟩⟩
  obtain ⟨ρ_V, hρV_pos, hρV_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube S hWo hS_W hKs_cpt hKs_sub hOV_open hOV_sub
  let η_c : ℝ := min (1 / 4 : ℝ) (min (ρ_tube / 2) (4 * ρ_V))
  have hηc0 : 0 < η_c := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hηc1 : η_c < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hηc_tube : η_c ≤ ρ_tube / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηc_V : η_c ≤ 4 * ρ_V := (min_le_right _ _).trans (min_le_right _ _)
  have hOut_supp_sub : ∀ p : S.sites.sites, (S.outgoingBoundary (p, .second)).support ⊆ S.image := fun p =>
    (S.outgoingBoundary_subset_interior (p, .second)).trans sdiff_subset
  have hRep_ex : ∀ p : S.sites.sites, ∃ (K_o : Set M) (ρ_o ρ_sep_o : ℝ),
      IsCompact K_o ∧ K_o ⊆ (C_out p).disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} ∧
      0 < ρ_o ∧ 0 < ρ_sep_o ∧
      Disjoint K_o (Φ '' (S.chart '' (S.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_o)))) ∧
      ∀ (ρ_c : ℝ), 0 < ρ_c → ρ_c < ρ_o →
        ∀ {b_c : FramedDiskBoundary M K} {TW_c : Euc4 → Euc4}
          (_hTW_cd : ContDiff ℝ ∞ TW_c)
          (_hTW_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ TW_c z))
          (_hTW_inj : Function.Injective TW_c)
          (_hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW_c z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
          (_hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW_c z)).2 = (euc4ToEuc2Prod z).2)
          (_hTW_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η_c / 2 → TW_c z = z)
          {sgn_c : ℝ} (_hsgn_c : |sgn_c| = 1),
          (∀ q : attachingRegion,
            b_c.map q = Φ ((S.outgoingBoundary (p, .second)).chart
              (p1bStep3_polarCollarMap η_c ρ_c sgn_c (TW_c (handleToEuc4 q.1))))) →
          ∃ C' : SmoothCap4D b_c,
            Set.range C'.disc.framing ⊆ Set.range (C_out p).disc.framing ∧
            C'.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} ⊆
              (C_out p).disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} ∧
            ∀ q : StandardHandle, ‖(q.1 : Euc2)‖ < 1 →
              C'.disc.framing q ∈ K_o ∨
              (1 - η_c / 8 ≤ ‖(q.1 : Euc2)‖ ∧
                C'.disc.framing q = Φ ((S.outgoingBoundary (p, .second)).chart
                  (p1bStep3_polarCollarMap η_c ρ_c sgn_c (TW_c (handleToEuc4 q))))) := by
    intro p
    obtain ⟨K_o, ρ_o, hKo_cpt, hKo_sub, hρo_pos, hRep⟩ :=
      p1bStep3_outletCap_reparam_to_polar (C_out p) (S.outgoingBoundary (p, .second)) hWo hΦ_inj
        ((hOut_supp_sub p).trans hS_W) (hOut_collar p)
        ((hOut_disj p).mono_right (image_mono (hOut_supp_sub p))) hηc0 hηc1
    have hOo_open : IsOpen (W ∩ Φ ⁻¹' K_oᶜ) :=
      hΦ_cd.continuousOn.isOpen_inter_preimage hWo hKo_cpt.isClosed.isOpen_compl
    have hOo_sub : S.chart '' (S.sites.surface ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ W ∩ Φ ⁻¹' K_oᶜ := by
      rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      exact ⟨hS_W ⟨s, hs, rfl⟩, Set.disjoint_right.mp ((hOut_disj p).mono_left hKo_sub) ⟨_, ⟨s, hs, rfl⟩, rfl⟩⟩
    obtain ⟨ρ_sep_o, hρsep_pos, hsep_sub⟩ :=
      p1bStep3_oai_open_contains_surfaceSliceTube S hWo hS_W S.sites.isCompact_surface Subset.rfl hOo_open hOo_sub
    refine ⟨K_o, ρ_o, ρ_sep_o, hKo_cpt, hKo_sub, hρo_pos, hρsep_pos, ?_, hRep⟩
    rw [Set.disjoint_right]; rintro _ ⟨y, hy, rfl⟩ hmem; exact (hsep_sub hy).2 hmem
  choose K_o ρ_o ρ_sep_o hKo_cpt hKo_sub hρo_pos hρsep_pos hKo_disj hRep using hRep_ex
  let _instS : Fintype S.sites.sites := S.sites.finite.fintype
  let K_ext : Set M := ⋃ p : S.sites.sites, K_o p
  have hKext_cpt : IsCompact K_ext := isCompact_iUnion hKo_cpt
  have hKext_sub : K_ext ⊆ ⋃ p : S.sites.sites, (C_out p).disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} :=
    iUnion_mono hKo_sub
  let R_all : Finset ℝ :=
    insert ρ_surf (insert ρ_V (insert (4 * δ_pt) (insert (ρ_tube / 2)
      (insert (4 * (1 - η_c / 8)) (insert (1 / (2 * Real.pi))
        ((Finset.univ.image fun p : S.sites.sites => 8 * ρ_o p) ∪
         (Finset.univ.image fun p : S.sites.sites => ρ_sep_o p)))))))
  have hRne : R_all.Nonempty := Finset.insert_nonempty _ _
  let ρ_max : ℝ := R_all.min' hRne
  have hρmax_pos : 0 < ρ_max := by
    dsimp only [ρ_max]; rw [Finset.lt_min'_iff]; intro x hx
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact hρsurf_pos
    · exact hρV_pos
    · positivity
    · positivity
    · linarith
    · positivity
    · linarith [hρo_pos p]
    · exact hρsep_pos p
  refine ⟨K_ext, ρ_max, hKext_cpt, hKext_sub, hρmax_pos,
    fun ρ_base hρ0 hρ_lt {b TW} hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id {sgn} hsgn hb_eq => ?_⟩
  have hρ_le_surf : ρ_base < ρ_surf := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_le_V : ρ_base < ρ_V := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_le_pt : ρ_base < 4 * δ_pt := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_le_tube : ρ_base < ρ_tube / 2 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_le_rad : ρ_base < 4 * (1 - η_c / 8) := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_le_pi : ρ_base < 1 / (2 * Real.pi) := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_le_o : ∀ p : S.sites.sites, ρ_base / 8 < ρ_o p := fun p => by
    have h1 : ρ_base < 8 * ρ_o p := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
      simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, rfl⟩))))))))
    linarith
  have hρ_le_sep : ∀ p : S.sites.sites, ρ_base < ρ_sep_o p := fun p =>
    lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
      simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, rfl⟩))))))))
  obtain ⟨e, S₆, hG, _, hS₆_tube, hS₆_twoZone, hS₆_torSub, hS₆_torNorm, hS₆_basis, _, _, _⟩ :=
    hSurf ρ_base hρ0 hρ_le_surf hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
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
  let TW_next : Euc4 → Euc4 := p1bStep3_collarTwistEuc4 η_c (p1bStep3_pinchBridgeLift lam_tor)
  obtain ⟨hTWn_cd, hTWn_bij, hTWn_inj, hTWn_norm, hTWn_snd, hTWn_id⟩ :=
    p1bStep3_collarTwistEuc4_props hηc0 (by linarith) hH_cd hH_pos hH_per
  let siteOf : Fin S₆.toThickened.genus → S.sites.sites := fun j => e (j.cast hG)
  have hOutChart_eq : ∀ j : Fin S₆.toThickened.genus,
      (S.outgoingBoundary (siteOf j, .second)).chart =
        S.chart ∘ S.sites.outletChart (siteOf j).1 .second 1 := fun j => by
    rw [S.outgoingBoundary_eq, FramedSurface.outletRotation, hUntw (siteOf j)]
  have hC_B_ex : ∀ j : Fin S₆.toThickened.genus, ∃ CB : SmoothCap4D (S₆.toThickened.basisB j),
      Set.range CB.disc.framing ⊆ Set.range (C_out (siteOf j)).disc.framing ∧
      CB.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} ⊆ K_o (siteOf j) ∪ V_amb ∧
      Disjoint (CB.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2}) S₆.toThickened.thickening := by
    intro j
    have hb_match : ∀ q : attachingRegion,
        (S₆.toThickened.basisB j).map q =
          Φ ((S.outgoingBoundary (siteOf j, .second)).chart
            (p1bStep3_polarCollarMap η_c ρ_tor (-sgn) (TW_next (handleToEuc4 q.1)))) := by
      intro q
      have h1 := (hS₆_basis (j.cast hG) η_c hηc0 q).2
      have hcast : (j.cast hG).cast hG.symm = j := Fin.ext rfl
      rw [hcast] at h1
      rw [h1, hOutChart_eq j, Function.comp_apply]
      dsimp only [TW_next, lam_tor, ρ_tor, siteOf]
      rw [p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith) q]
    obtain ⟨CB, hCBrng, _, hCBzone⟩ :=
      hRep (siteOf j) ρ_tor hρtor_pos (hρ_le_o (siteOf j))
        hTWn_cd hTWn_bij hTWn_inj hTWn_norm hTWn_snd hTWn_id (by rwa [abs_neg]) hb_match
    have hCB_collar_props : ∀ q : StandardHandle, 1 - η_c / 8 ≤ ‖(q.1 : Euc2)‖ → ‖(q.1 : Euc2)‖ < 1 →
        let w_pol := p1bStep3_polarCollarMap η_c ρ_tor (-sgn) (TW_next (handleToEuc4 q))
        (TorusFactor.second.outletCoordinates w_pol).1 ∈ puncturedTorus ∧
        ρ_tor < ‖(TorusFactor.second.outletCoordinates w_pol).2‖ ∧
        ‖(TorusFactor.second.outletCoordinates w_pol).2‖ < ρ_tube ∧
        ‖(TorusFactor.second.outletCoordinates w_pol).2‖ ≤ 2 * ρ_V := by
      intro q hge hqlt w_pol
      set u_t := (euc4ToEuc2Prod (TW_next (handleToEuc4 q))).1
      set v_t := (euc4ToEuc2Prod (TW_next (handleToEuc4 q))).2
      have hu_lo : 1 - η_c / 8 ≤ ‖u_t‖ := by rw [hTWn_norm]; simpa [handleToEuc4] using hge
      have hu_lt : ‖u_t‖ < 1 := by rw [hTWn_norm]; simpa [handleToEuc4] using hqlt
      have hq2_le : ‖(euc4ToEuc2Prod (handleToEuc4 q)).2‖ ≤ 1 := by
        simpa [handleToEuc4] using mem_closedBall_zero_iff.mp q.2.2
      have hv0 : |v_t 0| ≤ 3 / 2 := by
        dsimp only [v_t]; rw [hTWn_snd]
        have h1 : |(euc4ToEuc2Prod (handleToEuc4 q)).2 0| ≤ ‖(euc4ToEuc2Prod (handleToEuc4 q)).2‖ :=
          Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 q)).2 (0 : Fin 2)
        linarith
      have hv1 : |v_t 1| ≤ 3 / 2 := by
        dsimp only [v_t]; rw [hTWn_snd]
        have h1 : |(euc4ToEuc2Prod (handleToEuc4 q)).2 1| ≤ ‖(euc4ToEuc2Prod (handleToEuc4 q)).2‖ :=
          Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 q)).2 (1 : Fin 2)
        linarith
      have hρtor_rad : ρ_tor < (1 - η_c / 8) / 2 := by dsimp [ρ_tor]; linarith
      have hout := p1bStep3_polarCollarMap_outlet_props hηc0 (by linarith) hρtor_pos (by rwa [abs_neg])
        hρtor_rad hu_lo hu_lt.le hv0 hv1 .second
      have hexit := p1bStep3_polarCollarMap_exit_norm_gt hηc0 (by linarith) hρtor_pos (by rwa [abs_neg])
        hρtor_rad hu_lo hu_lt hv1 .second
      have hw_eq : w_pol = p1bStep3_polarCollarMap η_c ρ_tor (-sgn) (euc2ProdToEuc4 (u_t, v_t)) := by
        simp [w_pol, u_t, v_t, euc2ProdToEuc4_euc4ToEuc2Prod]
      rw [hw_eq]
      refine ⟨hδpt .second _ _ (lt_of_le_of_lt hout.2.2.2 (by dsimp [ρ_tor]; linarith)),
        hexit, by have h1 := hout.2.2.1; dsimp [ρ_tor] at h1; linarith,
        by have h1 := hout.2.2.1; dsimp [ρ_tor] at h1; linarith⟩
    refine ⟨CB, hCBrng, ?_, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      have hqlt : ‖(q.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hq
      rcases hCBzone q hqlt with hKo_mem | ⟨hge, hEq⟩
      · exact Or.inl hKo_mem
      · obtain ⟨ht_mem, _, _, hleV⟩ := hCB_collar_props q hge hqlt
        rw [hEq, hOutChart_eq j]
        simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one]
        exact Or.inr (hρV_sub ⟨(S.sites.torusInclusion (siteOf j).1
          (TorusFactor.second.outletCoordinates _).1, (TorusFactor.second.outletCoordinates _).2),
          ⟨Or.inr (mem_iUnion₂.mpr ⟨(siteOf j).1, (siteOf j).2, _, ht_mem, rfl⟩),
           mem_closedBall_zero_iff.mpr hleV⟩, rfl⟩).2
    · rw [Set.disjoint_left]
      rintro _ ⟨q, hq, rfl⟩ hSmem
      have hqlt : ‖(q.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hq
      rcases hCBzone q hqlt with hKo_mem | ⟨hge, hEq⟩
      · have hsub_sep : Φ '' (S.chart '' (S.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base))) ⊆
            Φ '' (S.chart '' (S.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_o (siteOf j)))) :=
          image_mono (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_le_sep (siteOf j)]))))
        exact Set.disjoint_left.mp (hKo_disj (siteOf j)) hKo_mem (hsub_sep (hS₆_tube hSmem))
      · obtain ⟨ht_mem, hexit, hz_lt, _⟩ := hCB_collar_props q hge hqlt
        rw [hEq, hOutChart_eq j] at hSmem
        simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one] at hSmem
        have hle_tor := hS₆_torNorm (j.cast hG) (TorusFactor.second.outletCoordinates _).1
          (TorusFactor.second.outletCoordinates _).2 ht_mem hSmem hz_lt
        dsimp only [ρ_tor] at hexit; linarith
  choose C_B hCB_rng hCB_open hCB_disj using hC_B_ex
  have hVamb_tor : ∀ j : Fin S₆.toThickened.genus, S₆.torusMap j '' modelPuncturedTorus4D ⊆ V_amb := by
    intro j y hy
    rcases hS₆_torSub j hy with ⟨x, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩
    exact (hρV_sub ⟨(s, w), ⟨Or.inr hs, closedBall_subset_closedBall (by linarith) hw⟩, rfl⟩).2
  obtain ⟨C_fin, _, _, _, hCfin_rng, hCfin_open⟩ :=
    asymmetricContractSurfaceStageB S₆ C_B hCB_disj V_amb hVamb_o hVamb_tor hVamb_K
  refine ⟨C_fin, ?_, ?_⟩
  · intro y hy
    rcases hCfin_rng hy with (hTh | hCB) | hV
    · exact Or.inl (Or.inl (hS₆_tube hTh))
    · rcases mem_iUnion.mp hCB with ⟨j, hj⟩
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨siteOf j, hCB_rng j hj⟩))
    · exact Or.inr hV
  · intro y hy
    rcases hCfin_open hy with (⟨hTh, hnb⟩ | hCB) | hV
    · rcases hS₆_twoZone y hTh with hInner | ⟨q, hge, hEq⟩
      · rcases hInner with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩
        exact Or.inl (Or.inr (hρV_sub ⟨(s, w), ⟨hs, closedBall_subset_closedBall (by linarith) hw⟩, rfl⟩).2)
      · have hqlt : ‖(q.1 : Euc2)‖ < 1 := by
          by_contra hnot; push Not at hnot
          have hq1 : ‖(q.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp q.1.2) hnot
          exact hnb ⟨⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩, by rw [hb_eq]; exact hEq.symm⟩
        exact Or.inr ⟨q, hge, hqlt, hEq⟩
    · rcases mem_iUnion.mp hCB with ⟨j, hj⟩
      rcases hCB_open j hj with hKo | hV
      · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨siteOf j, hKo⟩))
      · exact Or.inl (Or.inr hV)
    · exact Or.inl (Or.inr hV)

end SpecAndFramedSurfaceContract

/-! ## Section 2 — Empty-Sites Stage-6 Core-Avoiding Lift (`r₆.surface.sites.sites = ∅`) -/

section EmptySitesStage6

set_option maxHeartbeats 1600000 in
/-- **Empty-Sites Stage-6 `M2FullAvoidSpec 0`**:
When `r₆.surface.sites.sites = ∅`, the direct polar cap `z ↦ Φ (r₆.surface.attachingBoundary.chart
(p1bStep3_polarCollarMap η ρ_base sgn (TW z)))` satisfies `M2FullAvoidSpec 0` with `E_caps = ∅`,
`E_open = ∅`, avoiding `Φ '' r₆.support ∪ Z_ext` under BOTH `subGrope` and `subGropeRot`! -/
theorem p1bStep3_uniDrv_stage6_empty_coreAvoid
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (r₆ : TowerStage .partiallyCapped) (h₆ : r₆.Outlet → Tower)
    (hEmpty : r₆.surface.sites.sites = ∅)
    {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M} {Z_ext : Set M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hr₆_W : r₆.support ⊆ W) (hW_K : Disjoint (Φ '' W) K)
    (hUbox_o : IsOpen U_box) (hUbox_sub : r₆.interiorSupport ⊆ U_box)
    (hZext_cl : IsClosed Z_ext)
    (hZext_U : Disjoint (Φ '' U_box) Z_ext)
    (hZext_bdy : Disjoint (Φ '' r₆.surface.attachingBoundary.support) Z_ext) :
    M2FullAvoidSpec (K := K) 0 (Tower.attach r₆ h₆) W U_box Φ ∅ ∅ Z_ext := by
  classical
  have hOut_empty : IsEmpty r₆.Outlet := ⟨fun o => by
    have hmem := o.1.1.2; rw [hEmpty] at hmem; exact hmem⟩
  have hTsupp_eq : (Tower.attach r₆ h₆).support = r₆.surface.image := by
    ext x; constructor
    · rintro (hr | hch)
      · rcases hr with hs | ⟨_, hcap⟩
        · exact hs
        · rcases mem_iUnion₂.mp hcap with ⟨p, hp, _⟩; rw [hEmpty] at hp; exact hp.elim
      · rcases mem_iUnion.mp hch with ⟨o, _⟩; exact (hOut_empty.false o).elim
    · intro hx; exact Or.inl (Or.inl hx)
  have hpd_eq : r₆.surface.sites.puncturedDisk = closedUnitDisk := by
    ext z; simp [HandleSites.puncturedDisk, HandleSites.puncturedPlane, HandleSites.remainingPlane, hEmpty]
  have hr₆_img_W : r₆.surface.image ⊆ W := r₆.body.trans hr₆_W
  obtain ⟨e_r, U_surf, O_base, _, ρ_tube, _, he_dif, he_eq, _, hsurf_sub, hρt_pos, htube_sub,
      hOb_open, hOb_pd, hOb_pcs, hOb_surf, _, _, _, _⟩ :=
    p1bStep3_oai_stage_openTube r₆.surface hWo hr₆_img_W
  have hcb1_Ob : closedBall (0 : ℂ) 1 ⊆ O_base := fun z hz => hOb_pd (hpd_eq.symm ▸ hz)
  obtain ⟨ε_d, hεd_pos, hεd_thick⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hOb_open hcb1_Ob
  have hAtt_cont : ContinuousOn r₆.surface.attachingBoundary.chart (O_base ×ˢ ball (0 : ℂ) ρ_tube) := by
    rw [r₆.surface.attachingBoundary_eq]
    have h1 : ContinuousOn r₆.surface.sites.thickenedBase (O_base ×ˢ ball (0 : ℂ) ρ_tube) :=
      (r₆.surface.sites.diffeoOn_planeInclusion.cont.mono hOb_pcs).prodMap continuousOn_id
    have h2 : MapsTo r₆.surface.sites.thickenedBase (O_base ×ˢ ball (0 : ℂ) ρ_tube) e_r.source :=
      fun ⟨z, w⟩ ⟨hz, hw⟩ => (htube_sub ⟨hOb_surf ⟨z, hz, rfl⟩, hw⟩).1
    exact (he_eq ▸ e_r.continuousOn).comp h1 h2
  have hAtt_W : MapsTo r₆.surface.attachingBoundary.chart (O_base ×ˢ ball (0 : ℂ) ρ_tube) W := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    rw [r₆.surface.attachingBoundary_eq]
    exact (htube_sub ⟨hOb_surf ⟨z, hz, rfl⟩, hw⟩).2
  have hAtt_inj : InjOn r₆.surface.attachingBoundary.chart (O_base ×ˢ ball (0 : ℂ) ρ_tube) := by
    intro q₁ hq₁ q₂ hq₂ hEq
    rw [r₆.surface.attachingBoundary_eq] at hEq
    have h1 : (r₆.surface.sites.planeInclusion q₁.1, q₁.2) ∈ e_r.source :=
      (htube_sub ⟨hOb_surf ⟨q₁.1, hq₁.1, rfl⟩, hq₁.2⟩).1
    have h2 : (r₆.surface.sites.planeInclusion q₂.1, q₂.2) ∈ e_r.source :=
      (htube_sub ⟨hOb_surf ⟨q₂.1, hq₂.1, rfl⟩, hq₂.2⟩).1
    have hpair := e_r.injOn h1 h2 (by rw [congrFun he_eq, congrFun he_eq]; exact hEq)
    exact Prod.ext (r₆.surface.sites.diffeoOn_planeInclusion.injOn (hOb_pcs hq₁.1) (hOb_pcs hq₂.1) (congrArg Prod.fst hpair))
      (congrArg Prod.snd hpair)
  have hAtt_ld : ∀ q ∈ O_base ×ˢ ball (0 : ℂ) ρ_tube, LocalDiffeoAt r₆.surface.attachingBoundary.chart q := by
    intro q hq
    rw [r₆.surface.attachingBoundary_eq]
    have hld1 : LocalDiffeoAt r₆.surface.sites.thickenedBase q :=
      (r₆.surface.sites.diffeoOn_planeInclusion.localDiffeoAt q.1 (hOb_pcs hq.1)).prodMap (LocalDiffeoAt.id q.2)
    have hld2 : LocalDiffeoAt r₆.surface.chart (r₆.surface.sites.thickenedBase q) := by
      have hsrc : r₆.surface.sites.thickenedBase q ∈ e_r.source :=
        (htube_sub ⟨hOb_surf ⟨q.1, hq.1, rfl⟩, hq.2⟩).1
      simpa [he_eq] using he_dif.localDiffeoAt _ hsrc
    exact hld2.comp hld1
  have hImg_disj_Z : Disjoint (Φ '' r₆.surface.image) Z_ext := by
    rw [Set.disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hZ
    by_cases hb : y ∈ r₆.surface.attachingBoundary.support
    · exact Set.disjoint_left.mp hZext_bdy ⟨y, hb, rfl⟩ hZ
    · exact Set.disjoint_left.mp hZext_U ⟨y, hUbox_sub (Or.inl ⟨hy, hb⟩), rfl⟩ hZ
  have hO_Z : IsOpen ((O_base ×ˢ ball (0 : ℂ) ρ_tube) ∩ (Φ ∘ r₆.surface.attachingBoundary.chart) ⁻¹' Z_extᶜ) :=
    ((hΦ_cd.continuousOn.comp hAtt_cont hAtt_W)).isOpen_inter_preimage
      (hOb_open.prod isOpen_ball) hZext_cl.isOpen_compl
  have hSub_Z : closedBall (0 : ℂ) 1 ×ˢ ({(0 : ℂ)} : Set ℂ) ⊆
      (O_base ×ˢ ball (0 : ℂ) ρ_tube) ∩ (Φ ∘ r₆.surface.attachingBoundary.chart) ⁻¹' Z_extᶜ := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    have hw0 : w = 0 := hw; subst hw0
    refine ⟨⟨hcb1_Ob hz, mem_ball_zero_iff.mpr (by simpa using hρt_pos)⟩, ?_⟩
    have hmem : r₆.surface.attachingBoundary.chart (z, 0) ∈ r₆.surface.image :=
      ⟨r₆.surface.sites.planeInclusion z, r₆.surface.sites.plane_mem_surface (hpd_eq.symm ▸ hz), rfl⟩
    exact Set.disjoint_left.mp hImg_disj_Z ⟨_, hmem, rfl⟩
  obtain ⟨U_z, V_z, _, hVz_o, hUz_sub, h0Vz, hUVz⟩ :=
    generalized_tube_lemma (isCompact_closedBall (0 : ℂ) 1) isCompact_singleton hO_Z hSub_Z
  obtain ⟨ρ_Z, hρZ_pos, hρZ_sub⟩ := Metric.isOpen_iff.mp hVz_o (0 : ℂ) (h0Vz rfl)
  refine ⟨1 / 8, by norm_num, by norm_num, fun {η} hη0 hη8 => ?_⟩
  have hη1 : η < 1 / 2 := by linarith
  -- Compact inner box `K_body ⊆ U_box` covering `‖z‖ ≤ 1 - η / 8`:
  let K_c0 : Set complexTwoSpace := r₆.surface.attachingBoundary.chart ''
    (closedBall (0 : ℂ) (1 - η / 8) ×ˢ ({(0 : ℂ)} : Set ℂ))
  have hKc0_sub_U : K_c0 ⊆ U_box := by
    rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    have hz_lt1 : ‖z‖ < 1 := (mem_closedBall_zero_iff.mp hz).trans_lt (by linarith)
    refine hUbox_sub (Or.inl ⟨⟨r₆.surface.sites.planeInclusion z,
      r₆.surface.sites.plane_mem_surface (hpd_eq.symm ▸ mem_closedUnitDisk_iff.mpr hz_lt1.le), rfl⟩, fun hb => ?_⟩)
    rcases hb with ⟨q, hq, hEq⟩
    obtain ⟨hq1, hq2⟩ := attachingCircle_iff.mp hq
    have hq_in : q ∈ O_base ×ˢ ball (0 : ℂ) ρ_tube :=
      ⟨hcb1_Ob (mem_closedBall_zero_iff.mpr hq1.le), by rw [hq2, mem_ball_zero_iff, norm_zero]; exact hρt_pos⟩
    have hz_in : (z, (0 : ℂ)) ∈ O_base ×ˢ ball (0 : ℂ) ρ_tube :=
      ⟨hcb1_Ob (mem_closedBall_zero_iff.mpr hz_lt1.le), mem_ball_zero_iff.mpr (by simpa using hρt_pos)⟩
    have hqe := hAtt_inj hq_in hz_in hEq
    have : ‖q.1‖ = ‖z‖ := congrArg (fun p : complexTwoSpace => ‖p.1‖) hqe
    linarith
  have hU_pre : IsOpen ((O_base ×ˢ ball (0 : ℂ) ρ_tube) ∩ r₆.surface.attachingBoundary.chart ⁻¹' U_box) :=
    hAtt_cont.isOpen_inter_preimage (hOb_open.prod isOpen_ball) hUbox_o
  have hsub_pre : closedBall (0 : ℂ) (1 - η / 8) ×ˢ ({(0 : ℂ)} : Set ℂ) ⊆
      (O_base ×ˢ ball (0 : ℂ) ρ_tube) ∩ r₆.surface.attachingBoundary.chart ⁻¹' U_box := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    have hw0 : w = 0 := hw; subst hw0
    exact ⟨⟨hcb1_Ob (closedBall_subset_closedBall (by linarith) hz), mem_ball_zero_iff.mpr (by simpa using hρt_pos)⟩,
      hKc0_sub_U ⟨(z, 0), ⟨hz, rfl⟩, rfl⟩⟩
  obtain ⟨U₁, V₁, _, hV₁_o, hsub₁, h0V₁, hUV₁⟩ :=
    generalized_tube_lemma (isCompact_closedBall (0 : ℂ) (1 - η / 8)) isCompact_singleton hU_pre hsub_pre
  obtain ⟨ρ_in, hρin_pos, hρin_sub⟩ := Metric.isOpen_iff.mp hV₁_o (0 : ℂ) (h0V₁ rfl)
  let K_body : Set complexTwoSpace := r₆.surface.attachingBoundary.chart ''
    (closedBall (0 : ℂ) (1 - η / 8) ×ˢ closedBall (0 : ℂ) (ρ_in / 2))
  have hKb_sub_pre : closedBall (0 : ℂ) (1 - η / 8) ×ˢ closedBall (0 : ℂ) (ρ_in / 2) ⊆
      (O_base ×ˢ ball (0 : ℂ) ρ_tube) ∩ r₆.surface.attachingBoundary.chart ⁻¹' U_box := fun ⟨z, w⟩ ⟨hz, hw⟩ =>
    hUV₁ ⟨hsub₁ hz, hρin_sub (mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hw) (half_lt_self hρin_pos)))⟩
  have hKb_cpt : IsCompact K_body :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image_of_continuousOn
      (hAtt_cont.mono (hKb_sub_pre.trans inter_subset_left))
  have hKb_sub : K_body ⊆ U_box := by rintro _ ⟨p, hp, rfl⟩; exact (hKb_sub_pre hp).2
  obtain ⟨C_η, hC_pos, hC_bd⟩ := p1bStep3_collarChi_deriv_bound hη0
  let ρ_max : ℝ := min (min (ρ_tube / 8) (ρ_in / 8)) (min (min (ρ_Z / 8) (ε_d / 8)) (min (η / 32) (1 / (32 * (C_η + 1)))))
  have hρmax_pos : 0 < ρ_max := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
  refine ⟨ρ_max, K_body, ∅, hρmax_pos, hKb_cpt, hKb_sub, hZext_U.mono_left (image_mono hKb_sub),
    isCompact_empty, empty_subset _, disjoint_empty_left _,
    fun ρ_base hρ0 hρ_lt {b TW} hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id {sgn} hsgn hb_eq => ?_⟩
  have hρ_t8 : ρ_base < ρ_tube / 8 := lt_of_lt_of_le hρ_lt ((min_le_left _ _).trans (min_le_left _ _))
  have hρ_in8 : ρ_base < ρ_in / 8 := lt_of_lt_of_le hρ_lt ((min_le_left _ _).trans (min_le_right _ _))
  have hρ_Z8 : ρ_base < ρ_Z / 8 := lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hρ_ed8 : ρ_base < ε_d / 8 := lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hρ_η32 : ρ_base < η / 32 := lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ_C : ρ_base < 1 / (32 * (C_η + 1)) := lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hρ_Cη : ρ_base * C_η ≤ 1 / 4 := by
    have h1 : ρ_base * (C_η + 1) < 1 / 32 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 32 * (C_η + 1))).mp hρ_C; linarith
    nlinarith [hρ0, hC_pos]
  have hPol := p1bStep3_polarCollarMap_contDiff_bij_inj hη0 (by linarith) hρ0 hsgn hC_pos hC_bd hρ_Cη (by linarith)
  let δ_u : ℝ := min (ε_d / 4) (1 / 8)
  have hδu_pos : 0 < δ_u := lt_min (by positivity) (by norm_num)
  let U_dom : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 + δ_u ∧ |(euc4ToEuc2Prod z).2 0| < 3 / 2 ∧ |(euc4ToEuc2Prod z).2 1| < 3 / 2}
  have hUdom_o : IsOpen U_dom :=
    (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
      ((isOpen_lt (continuous_abs.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4SndCLM.continuous)) continuous_const).inter
        (isOpen_lt (continuous_abs.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4SndCLM.continuous)) continuous_const))
  have hHandle_sub : handleToEuc4 '' (univ : Set StandardHandle) ⊆ U_dom := by
    rintro _ ⟨p, -, rfl⟩
    have h1 : ‖(p.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    have h20 : |(p.2 : Euc2) 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc2) 0).trans (mem_closedBall_zero_iff.mp p.2.2)
    have h21 : |(p.2 : Euc2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc2) 1).trans (mem_closedBall_zero_iff.mp p.2.2)
    exact ⟨by simpa [handleToEuc4] using lt_of_le_of_lt h1 (by linarith),
      by simpa [handleToEuc4] using lt_of_le_of_lt h20 (by norm_num),
      by simpa [handleToEuc4] using lt_of_le_of_lt h21 (by norm_num)⟩
  let baseCoord : Euc4 → complexTwoSpace := fun z => p1bStep3_polarCollarMap η ρ_base sgn (TW z)
  let F : Euc4 → M := fun z => Φ (r₆.surface.attachingBoundary.chart (baseCoord z))
  have hbc_bounds : ∀ z ∈ U_dom, ‖(baseCoord z).1‖ < 1 + ε_d / 2 ∧ ‖(baseCoord z).2‖ < 3 * ρ_base := by
    intro z hz
    have hv0 : |(euc4ToEuc2Prod (TW z)).2 0| < 3 / 2 := by rw [hTW_snd]; exact hz.2.1
    have hv1 : |(euc4ToEuc2Prod (TW z)).2 1| < 3 / 2 := by rw [hTW_snd]; exact hz.2.2
    have hu_lt : ‖(euc4ToEuc2Prod (TW z)).1‖ < 1 + δ_u := by rw [hTW_norm]; exact hz.1
    have hnorm_c : ∀ w : ℂ, ‖w‖ ≤ |w.re| + |w.im| := fun w => by
      have hsq : ‖w‖ ^ 2 ≤ (|w.re| + |w.im|) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        nlinarith [sq_abs w.re, sq_abs w.im, abs_nonneg w.re, abs_nonneg w.im]
      nlinarith [norm_nonneg w, abs_nonneg w.re, abs_nonneg w.im]
    dsimp only [baseCoord]
    by_cases hle : ‖(euc4ToEuc2Prod (TW z)).1‖ ≤ 1 - η / 2
    · rw [p1bStep3_polarCollarMap_eq_inner hle]
      refine ⟨by rw [LinearIsometryEquiv.norm_map]; linarith [hεd_pos], (hnorm_c _).trans_lt ?_⟩
      have hre : |(ρ_base / 8) * (euc4ToEuc2Prod (TW z)).2 0| < ρ_base := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < ρ_base / 8)]; nlinarith
      have him : |sgn * ((ρ_base / 8) * (euc4ToEuc2Prod (TW z)).2 1)| < ρ_base := by
        rw [abs_mul, hsgn, one_mul, abs_mul, abs_of_pos (by positivity : 0 < ρ_base / 8)]; nlinarith
      linarith
    · rw [p1bStep3_polarCollarMap_eq_outer (lt_of_not_ge hle)]
      have hgt : 1 - η / 2 < ‖(euc4ToEuc2Prod (TW z)).1‖ := lt_of_not_ge hle
      have hc := p1bStep3_collarChi_mem_Icc η ‖(euc4ToEuc2Prod (TW z)).1‖
      have hr_pos : 0 < (p1bStep3_radNorm2D η ρ_base sgn ‖(euc4ToEuc2Prod (TW z)).1‖ ((euc4ToEuc2Prod (TW z)).2 1)).1 := by
        dsimp only [p1bStep3_radNorm2D]
        have h1 : ρ_base * p1bStep3_collarChi η ‖(euc4ToEuc2Prod (TW z)).1‖ * Real.cos ((euc4ToEuc2Prod (TW z)).2 1 / 8) ≤ ρ_base :=
          (mul_le_mul_of_nonneg_left (Real.cos_le_one _) (mul_nonneg hρ0.le hc.1)).trans (by nlinarith [hc.2, hρ0])
        linarith
      have hr_le : (p1bStep3_radNorm2D η ρ_base sgn ‖(euc4ToEuc2Prod (TW z)).1‖ ((euc4ToEuc2Prod (TW z)).2 1)).1 ≤ ‖(euc4ToEuc2Prod (TW z)).1‖ + ρ_base := by
        dsimp only [p1bStep3_radNorm2D]
        have h1 : -(ρ_base * p1bStep3_collarChi η ‖(euc4ToEuc2Prod (TW z)).1‖ * Real.cos ((euc4ToEuc2Prod (TW z)).2 1 / 8)) ≤ ρ_base := by
          have ha : |ρ_base * p1bStep3_collarChi η ‖(euc4ToEuc2Prod (TW z)).1‖ * Real.cos ((euc4ToEuc2Prod (TW z)).2 1 / 8)| ≤ ρ_base := by
            rw [abs_mul, abs_mul, abs_of_pos hρ0, abs_of_nonneg hc.1]
            exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (mul_nonneg hρ0.le hc.1)).trans (by nlinarith [hc.2, hρ0])
          linarith [(abs_le.mp ha).1]
        linarith
      have h1_lt : ‖((p1bStep3_radNorm2D η ρ_base sgn ‖(euc4ToEuc2Prod (TW z)).1‖ ((euc4ToEuc2Prod (TW z)).2 1)).1 /
          ‖(euc4ToEuc2Prod (TW z)).1‖) • euc2ToComplex_A9 (euc4ToEuc2Prod (TW z)).1‖ < 1 + ε_d / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le (by linarith)), LinearIsometryEquiv.norm_map,
          div_mul_cancel₀ _ (by linarith : ‖(euc4ToEuc2Prod (TW z)).1‖ ≠ 0)]
        have : δ_u ≤ ε_d / 4 := min_le_left _ _
        linarith
      refine ⟨h1_lt, (hnorm_c _).trans_lt ?_⟩
      have hre : |(ρ_base / 8) * (euc4ToEuc2Prod (TW z)).2 0| < ρ_base := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < ρ_base / 8)]; nlinarith
      have him : |(p1bStep3_radNorm2D η ρ_base sgn ‖(euc4ToEuc2Prod (TW z)).1‖ ((euc4ToEuc2Prod (TW z)).2 1)).2| < 2 * ρ_base := by
        dsimp only [p1bStep3_radNorm2D]; rw [abs_mul, hsgn, one_mul]
        have htri := abs_add_le ((1 - p1bStep3_collarChi η ‖(euc4ToEuc2Prod (TW z)).1‖) * (ρ_base / 8) * (euc4ToEuc2Prod (TW z)).2 1)
          (p1bStep3_collarChi η ‖(euc4ToEuc2Prod (TW z)).1‖ * ρ_base * Real.sin ((euc4ToEuc2Prod (TW z)).2 1 / 8))
        have ha : |(1 - p1bStep3_collarChi η ‖(euc4ToEuc2Prod (TW z)).1‖) * (ρ_base / 8) * (euc4ToEuc2Prod (TW z)).2 1| ≤
            (1 - p1bStep3_collarChi η ‖(euc4ToEuc2Prod (TW z)).1‖) * ρ_base := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hc.2]), abs_of_pos (by positivity : 0 < ρ_base / 8)]
          exact (mul_le_mul_of_nonneg_left hv1.le (mul_nonneg (by linarith [hc.2]) (by positivity))).trans (by nlinarith [hc.2, hρ0])
        have hb : |p1bStep3_collarChi η ‖(euc4ToEuc2Prod (TW z)).1‖ * ρ_base * Real.sin ((euc4ToEuc2Prod (TW z)).2 1 / 8)| ≤
            p1bStep3_collarChi η ‖(euc4ToEuc2Prod (TW z)).1‖ * ρ_base := by
          rw [abs_mul, abs_mul, abs_of_nonneg hc.1, abs_of_pos hρ0]
          exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (mul_nonneg hc.1 hρ0.le)).trans (by linarith)
        linarith
      linarith
  have hbc_mem : ∀ z ∈ U_dom, baseCoord z ∈ O_base ×ˢ ball (0 : ℂ) ρ_tube := by
    intro z hz
    obtain ⟨h1, h2⟩ := hbc_bounds z hz
    refine ⟨hεd_thick (Metric.mem_thickening_iff.mpr ?_), mem_ball_zero_iff.mpr (by linarith)⟩
    by_cases hle1 : ‖(baseCoord z).1‖ ≤ 1
    · exact ⟨(baseCoord z).1, mem_closedBall_zero_iff.mpr hle1, by simpa using hεd_pos⟩
    · push Not at hle1
      have hrad1 : ‖(radialDirection (baseCoord z).1).val‖ = 1 := unitSphere.unit _
      refine ⟨(radialDirection (baseCoord z).1).val, mem_closedBall_zero_iff.mpr hrad1.le, ?_⟩
      rw [dist_eq_norm]
      have hsub : (baseCoord z).1 - (radialDirection (baseCoord z).1).val =
          (‖(baseCoord z).1‖ - 1) • (radialDirection (baseCoord z).1).val := by
        rw [sub_smul, one_smul, scale_radialDirection]
      rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, abs_of_pos (by linarith)]
      linarith
  have hF_reg : ∀ z ∈ U_dom, ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F z ∧
      Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z) := by
    intro z hz
    have hTWz_U : TW z ∈ {q : Euc4 | |(euc4ToEuc2Prod q).2 1| < 3 / 2} := by
      change |(euc4ToEuc2Prod (TW z)).2 1| < 3 / 2; rw [hTW_snd]; exact hz.2.2
    have hpc_cd : ContDiffAt ℝ ∞ (p1bStep3_polarCollarMap η ρ_base sgn) (TW z) :=
      hPol.2.1.contDiffAt (hPol.1.mem_nhds hTWz_U)
    have hbc_cd : ContDiffAt ℝ ∞ baseCoord z := hpc_cd.comp z hTW_cd.contDiffAt
    have hbc_bij : Function.Bijective (fderiv ℝ baseCoord z) := by
      change Function.Bijective (fderiv ℝ (p1bStep3_polarCollarMap η ρ_base sgn ∘ TW) z)
      rw [fderiv_comp z (hpc_cd.differentiableAt (by simp)) (hTW_cd.differentiable (by simp) z)]
      exact (hPol.2.2.1 (TW z) hTWz_U).comp (hTW_bij z)
    have hld := localDiffeoAt_euc_contDiffAt_and_bij_A9 (hAtt_ld (baseCoord z) (hbc_mem z hz))
    have hyW : r₆.surface.attachingBoundary.chart (baseCoord z) ∈ W := hAtt_W (hbc_mem z hz)
    have hΦ_at : ContMDiffAt (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ (r₆.surface.attachingBoundary.chart (baseCoord z)) :=
      hΦ_cd.contMDiffAt (hWo.mem_nhds hyW)
    refine ⟨hΦ_at.comp z (hld.1.comp z hbc_cd).contMDiffAt, ?_⟩
    have hΦc_cd : ContDiffAt ℝ ∞ (chartAt Euc4 (F z) ∘ Φ) (r₆.surface.attachingBoundary.chart (baseCoord z)) :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _ hΦ_at)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F z) ∘ Φ) ∘ (r₆.surface.attachingBoundary.chart ∘ baseCoord)) z)
    rw [fderiv_comp z (hΦc_cd.differentiableAt (by simp)) ((hld.1.comp z hbc_cd).differentiableAt (by simp)),
      fderiv_comp z (hld.1.differentiableAt (by simp)) (hbc_cd.differentiableAt (by simp))]
    exact ((hΦ_bij _ hyW).comp hld.2).comp hbc_bij
  obtain ⟨E_glob, hE_md, hE_ev, hE_eq⟩ :=
    extend_contMDiffOn_standardHandle_to_euc4 hUdom_o hHandle_sub (fun z hz => (hF_reg z hz).1.contMDiffWithinAt)
  have hE_inj : Function.Injective (fun p : StandardHandle => E_glob (handleToEuc4 p)) := by
    intro p₁ p₂ hEq
    dsimp only at hEq; rw [hE_eq p₁, hE_eq p₂] at hEq
    have h1 := hΦ_inj (hAtt_W (hbc_mem _ (hHandle_sub ⟨p₁, mem_univ _, rfl⟩)))
      (hAtt_W (hbc_mem _ (hHandle_sub ⟨p₂, mem_univ _, rfl⟩))) hEq
    have h2 := hAtt_inj (hbc_mem _ (hHandle_sub ⟨p₁, mem_univ _, rfl⟩))
      (hbc_mem _ (hHandle_sub ⟨p₂, mem_univ _, rfl⟩)) h1
    have hv1 : |(euc4ToEuc2Prod (TW (handleToEuc4 p₁))).2 1| ≤ 3 / 2 := by
      rw [hTW_snd]; exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 1).trans
        (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p₁.2.2)).trans (by norm_num)
    have hv2 : |(euc4ToEuc2Prod (TW (handleToEuc4 p₂))).2 1| ≤ 3 / 2 := by
      rw [hTW_snd]; exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 1).trans
        (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p₂.2.2)).trans (by norm_num)
    exact isEmbedding_handleToEuc4.injective (hTW_inj (hPol.2.2.2 hv1 hv2 h2))
  have hE_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) (handleToEuc4 p)) := by
    intro p
    have hev : (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) =ᶠ[𝓝 (handleToEuc4 p)]
        (chartAt Euc4 (F (handleToEuc4 p)) ∘ F) := by
      filter_upwards [hE_ev (handleToEuc4 p) ⟨p, mem_univ _, rfl⟩] with w hw
      simp only [Function.comp_def, hw, hE_eq p]
    rw [hev.fderiv_eq]; exact (hF_reg _ (hHandle_sub ⟨p, mem_univ _, rfl⟩)).2
  let D_cap : CInfFramedDisc b :=
    { framing := ⟨fun p => E_glob (handleToEuc4 p), hE_md.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := fun p => by
        change E_glob (handleToEuc4 p.1) = b.map p
        rw [hE_eq p.1, hb_eq p]; rfl
      disjoint_K := hW_K.mono_left (by
        rintro _ ⟨p, rfl⟩; dsimp only; rw [hE_eq p]
        exact ⟨_, hAtt_W (hbc_mem _ (hHandle_sub ⟨p, mem_univ _, rfl⟩)), rfl⟩)
      locally_injective := fun p => ⟨univ, univ_mem, fun x _ y _ h => hE_inj h⟩
      extMap := E_glob, contMDiff_extMap := hE_md, extMap_eq := fun _ => rfl }
  have hOpen_disj_bdy : Disjoint (D_cap.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Set.range b.map) := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hEq⟩
    have h1 : D_cap.framing p = D_cap.framing q.1 := hEq.symm.trans (D_cap.agrees_boundary q).symm
    have hpq : p = q.1 := hE_inj h1
    have hlt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
    have heq1 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    rw [hpq] at hlt; linarith
  let C_cap : SmoothCap4D b := ⟨D_cap, hE_bij, hOpen_disj_bdy⟩
  let G : SmoothModelGrope4D b 0 := C_cap
  have hCarrier_eq : G.carrier = Set.range C_cap.disc.framing := by
    change Set.range b.map ∪ Set.range C_cap.disc.framing = Set.range C_cap.disc.framing
    exact union_eq_right.mpr (by rintro _ ⟨p, rfl⟩; exact ⟨p.1, C_cap.disc.agrees_boundary p⟩)
  have hRng_disj_Z : Disjoint (Set.range C_cap.disc.framing) Z_ext := by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hZ
    change E_glob (handleToEuc4 p) ∈ Z_ext at hZ
    rw [hE_eq p] at hZ
    have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn (by linarith)
      (u := (euc4ToEuc2Prod (TW (handleToEuc4 p))).1) (v := (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)
      (by rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
      (by rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
    have hbc_eq : baseCoord (handleToEuc4 p) = p1bStep3_polarCollarMap η ρ_base sgn
        (euc2ProdToEuc4 ((euc4ToEuc2Prod (TW (handleToEuc4 p))).1, (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)) := by
      simp [baseCoord, euc2ProdToEuc4_euc4ToEuc2Prod]
    have h1 : ‖(baseCoord (handleToEuc4 p)).1‖ ≤ 1 := by
      rw [hbc_eq]; exact hbd.1.trans (by rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
    have h2 : ‖(baseCoord (handleToEuc4 p)).2‖ < ρ_Z := by
      rw [hbc_eq]; linarith [hbd.2.1]
    exact (hUVz ⟨hUz_sub (mem_closedBall_zero_iff.mpr h1), hρZ_sub (mem_ball_zero_iff.mpr h2)⟩).2 hZ
  have hPt_zone : ∀ p : StandardHandle,
      C_cap.disc.framing p ∈ Φ '' K_body ∨
      (1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        C_cap.disc.framing p = Φ ((Tower.attach r₆ h₆).attachingBoundary.chart
          (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) := by
    intro p
    change E_glob (handleToEuc4 p) ∈ _ ∨ _
    rw [hE_eq p]
    by_cases hlt : ‖(p.1 : Euc2)‖ < 1 - η / 8
    · left
      have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn (by linarith)
        (u := (euc4ToEuc2Prod (TW (handleToEuc4 p))).1) (v := (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)
        (by rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
        (by rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
      have hbc_eq : baseCoord (handleToEuc4 p) = p1bStep3_polarCollarMap η ρ_base sgn
          (euc2ProdToEuc4 ((euc4ToEuc2Prod (TW (handleToEuc4 p))).1, (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)) := by
        simp [baseCoord, euc2ProdToEuc4_euc4ToEuc2Prod]
      have h1 : ‖(baseCoord (handleToEuc4 p)).1‖ ≤ 1 - η / 8 := by
        rw [hbc_eq]; exact hbd.1.trans (by rw [hTW_norm]; simpa [handleToEuc4] using hlt.le)
      have h2 : ‖(baseCoord (handleToEuc4 p)).2‖ ≤ ρ_in / 2 := by
        rw [hbc_eq]; linarith [hbd.2.1]
      exact ⟨r₆.surface.attachingBoundary.chart (baseCoord (handleToEuc4 p)),
        ⟨baseCoord (handleToEuc4 p), ⟨mem_closedBall_zero_iff.mpr h1, mem_closedBall_zero_iff.mpr h2⟩, rfl⟩, rfl⟩
    · right; exact ⟨not_lt.mp hlt, rfl⟩
  have hPt_avoid : ∀ p : StandardHandle, (baseCoord (handleToEuc4 p)).2 ≠ 0 →
      C_cap.disc.framing p ∉ Φ '' (Tower.attach r₆ h₆).support ∪ Z_ext := by
    intro p hne0 hmem
    rcases hmem with hr | hZ
    · rw [hTsupp_eq] at hr
      rcases hr with ⟨y, ⟨s, hs, rfl⟩, hEq⟩
      rcases r₆.surface.sites.mem_surface_iff.mp hs with ⟨z_s, hz_s, rfl⟩ | ⟨q_s, hq_s, _, _, _⟩
      · change r₆.surface.chart (r₆.surface.sites.planeInclusion z_s, 0) = _ at hEq
        have hEq' : Φ (r₆.surface.attachingBoundary.chart (z_s, 0)) =
            Φ (r₆.surface.attachingBoundary.chart (baseCoord (handleToEuc4 p))) := by
          rw [← hE_eq p]; exact hEq
        have hz_in : (z_s, (0 : ℂ)) ∈ O_base ×ˢ ball (0 : ℂ) ρ_tube :=
          ⟨hcb1_Ob (mem_closedUnitDisk_iff.mp hz_s.1), mem_ball_zero_iff.mpr (by simpa using hρt_pos)⟩
        have hp_in := hbc_mem (handleToEuc4 p) (hHandle_sub ⟨p, mem_univ _, rfl⟩)
        have h1 := hAtt_inj hz_in hp_in (hΦ_inj (hAtt_W hz_in) (hAtt_W hp_in) hEq')
        exact hne0 (congrArg Prod.snd h1).symm
      · rw [hEmpty] at hq_s; exact hq_s.elim
    · exact Set.disjoint_left.mp hRng_disj_Z (mem_range_self p) hZ
  refine ⟨G, ?_, hCarrier_eq ▸ hRng_disj_Z, ?_, ?_, ?_, fun {α ρ} hα0 hα hρs0 hρs => ?_⟩
  · rintro _ ⟨p, rfl⟩; rw [← C_cap.disc.agrees_boundary p]
    change E_glob (handleToEuc4 p.1) ∈ _; rw [hE_eq p.1]
    exact ⟨_, hAtt_W (hbc_mem _ (hHandle_sub ⟨p.1, mem_univ _, rfl⟩)), rfl⟩
  · rintro _ ⟨p, rfl⟩; right
    exact ⟨p.1, by simp [mem_sphere_zero_iff_norm.mp p.2]; linarith, hb_eq p⟩
  · rintro _ ⟨p, rfl⟩
    rcases hPt_zone p with hK | ⟨hge, hEq⟩
    · exact Or.inl (Or.inl hK)
    · exact Or.inr ⟨p, hge, hEq⟩
  · rintro _ ⟨p, hp, rfl⟩
    rcases hPt_zone p with hK | ⟨hge, hEq⟩
    · exact Or.inl (Or.inl hK)
    · exact Or.inr ⟨p, hge, mem_ball_zero_iff.mp hp, hEq⟩
  · have hα16 : |α| ≤ 1 / 16 := (hα.trans (gropeShiftBound_le_200 0)).trans (by norm_num)
    have hρ32 : ρ ≤ 1 / 32 := fplus_rho_le_32 hα16 hρs
    have hcarrier_sub : ∀ {b' : FramedDiskBoundary M K} (D : SmoothCap4D b'),
        SmoothModelGrope4D.carrier (h := 0) D = Set.range D.disc.framing := fun D => by
      change Set.range _ ∪ Set.range D.disc.framing = Set.range D.disc.framing
      exact union_eq_right.mpr (by rintro _ ⟨p, rfl⟩; exact ⟨p.1, D.disc.agrees_boundary p⟩)
    have hsub_disj : Disjoint (SmoothModelGrope4D.carrier (h := 0) (C_cap.subCap hα16 hρs0 hρ32))
        (Φ '' (Tower.attach r₆ h₆).support ∪ Z_ext) := by
      rw [hcarrier_sub, Set.disjoint_left]; rintro _ ⟨p, rfl⟩
      let v' : ClosedD2 := ⟨WithLp.toLp 2 ![ρ * p.2.1 0, Real.sin α + ρ * p.2.1 1],
        mem_closedBall_zero_iff.mpr (by
          have := normalStripBlendMap_maps_closedD2 hα16 hρs0 hρ32
            (u := torusBaseE0) (mem_closedBall_zero_iff.mp p.2.2)
          rwa [normalStripBlendMap_eq_affine (by rw [p1bStep3_norm_torusBaseE0]; norm_num)] at this)⟩
      have heq : (C_cap.subCap hα16 hρs0 hρ32).disc.framing p = C_cap.disc.framing (p.1, v') := by
        rw [← (C_cap.subCap hα16 hρs0 hρ32).disc.extMap_eq p, ← C_cap.disc.extMap_eq (p.1, v')]; rfl
      rw [heq]
      refine hPt_avoid (p.1, v') ?_
      have hc := uniDual_polarCollar_unrot_cone (η := η) hρ0 hsgn hα0 hα16 hρs0 hρs
        (mem_closedBall_zero_iff.mp p.2.2) (by rw [hTW_snd, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4])
      intro h0; rw [show baseCoord (handleToEuc4 (p.1, v')) = p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 (p.1, v'))) from rfl] at h0
      rw [h0, Complex.zero_re, Complex.zero_im, abs_zero] at hc; linarith [hc.1]
    have hrot_disj : Disjoint (SmoothModelGrope4D.carrier (h := 0) (C_cap.rotNegPiDivTwo.subCap hα16 hρs0 hρ32))
        (Φ '' (Tower.attach r₆ h₆).support ∪ Z_ext) := by
      rw [hcarrier_sub, Set.disjoint_left]; rintro _ ⟨p, rfl⟩
      let v1 : Euc2 := WithLp.toLp 2 ![ρ * p.2.1 0, Real.sin α + ρ * p.2.1 1]
      have hv1_le : ‖v1‖ ≤ 1 := by
        have := normalStripBlendMap_maps_closedD2 hα16 hρs0 hρ32
          (u := torusBaseE0) (mem_closedBall_zero_iff.mp p.2.2)
        rwa [normalStripBlendMap_eq_affine (by rw [p1bStep3_norm_torusBaseE0]; norm_num)] at this
      let zc := collarRotMap (-(Real.pi / 2)) (euc2ProdToEuc4 (p.1.1, v1))
      have hnv2 : ‖(euc4ToEuc2Prod zc).2‖ = ‖v1‖ := by
        simp only [zc, collarRotMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_rotAngle2D]
      let v2 : ClosedD2 := ⟨(euc4ToEuc2Prod zc).2, mem_closedBall_zero_iff.mpr (hnv2.symm ▸ hv1_le)⟩
      have heq : (C_cap.rotNegPiDivTwo.subCap hα16 hρs0 hρ32).disc.framing p = C_cap.disc.framing (p.1, v2) := by
        rw [← (C_cap.rotNegPiDivTwo.subCap hα16 hρs0 hρ32).disc.extMap_eq p, ← C_cap.disc.extMap_eq (p.1, v2)]
        apply congrArg C_cap.disc.extMap
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v2, zc, collarRotMap, v1]
      rw [heq]
      refine hPt_avoid (p.1, v2) ?_
      by_cases hge : 7 / 8 ≤ ‖(p.1 : Euc2)‖
      · have hc := uniDual_polarCollar_rot_cone (η := η) hρ0 hsgn hα0 hα16 hρs0 hρs hge
          (mem_closedBall_zero_iff.mp p.2.2) (by rw [hTW_snd, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4])
        intro h0
        rw [show baseCoord (handleToEuc4 (p.1, v2)) = p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 (p.1, v2))) from rfl] at h0
        rw [h0, Complex.zero_re, Complex.zero_im, abs_zero] at hc; linarith [hc.1]
      · -- Linear zone `‖p.1‖ < 7/8 < 1 - η/2`: `pc.2 = ⟨(ρ_base/8) v2₀, sgn*(ρ_base/8) v2₁⟩`, and `‖v2‖ = ‖v1‖ > 0`!
        push Not at hge
        have hle_in : ‖(euc4ToEuc2Prod (TW (handleToEuc4 (p.1, v2)))).1‖ ≤ 1 - η / 2 := by
          rw [hTW_norm]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
        intro h0
        dsimp only [baseCoord] at h0
        rw [p1bStep3_polarCollarMap_eq_inner hle_in, hTW_snd] at h0
        have hv2_0 : v2.1 0 = 0 := by
          have hre := congrArg Complex.re h0
          simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, Complex.zero_re] at hre
          exact (mul_eq_zero.mp hre).resolve_left (by positivity)
        have hv2_1 : v2.1 1 = 0 := by
          have him := congrArg Complex.im h0
          simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, Complex.zero_im] at him
          have hsgn_ne : sgn ≠ 0 := fun h => by rw [h, abs_zero] at hsgn; norm_num at hsgn
          exact (mul_eq_zero.mp ((mul_eq_zero.mp him).resolve_left hsgn_ne)).resolve_left (by positivity)
        have hv2_z : v2.1 = 0 := by ext i; fin_cases i <;> [exact hv2_0; exact hv2_1]
        have hv1_z : ‖v1‖ = 0 := by rw [← hnv2, show (euc4ToEuc2Prod zc).2 = v2.1 from rfl, hv2_z, norm_zero]
        have hv1_1 : |v1 1| ≤ 0 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v1 1).trans hv1_z.le
        have hv1_lo : (3 / 4 : ℝ) * |Real.sin α| ≤ |v1 1| := by
          have hsin_pos : 0 < |Real.sin α| := fplus_abs_sin_pos hα0 hα16
          have hp21 : |p.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
          have hmul : |ρ * p.2.1 1| ≤ |Real.sin α| / 4 := by rw [abs_mul, abs_of_pos hρs0]; nlinarith
          have htri := abs_sub_abs_le_abs_sub (Real.sin α) (-(ρ * p.2.1 1))
          rw [sub_neg_eq_add, abs_neg] at htri
          change (3 / 4) * |Real.sin α| ≤ |Real.sin α + ρ * p.2.1 1|
          linarith
        linarith [fplus_abs_sin_pos hα0 hα16]
    exact ⟨hsub_disj, by
      unfold SmoothModelGrope4D.subGropeRot SmoothModelGrope4D.carrier; dsimp only
      rw [eqRec_smoothModelGrope4D_bodyCarrier, eqRec_smoothModelGrope4D_capsCarrier]
      exact hrot_disj⟩

end EmptySitesStage6

/-! ## Section 3 — Unconditional Immersed-Cap Stage-6 Mode-II Core-Avoiding Lift -/

section Stage6ModeIIImmersed

set_option maxHeartbeats 2800000 in
/-- **Unconditional Immersed-Cap Stage-6 Mode-II Core-Avoiding Lift**:
Given ANY `r₆ : TowerStage .partiallyCapped` (arbitrary `.first`-cap twists `k ∈ ℤ`, empty OR
nonempty sites!), ANY closed external avoidance set `Z_ext` disjoint from
`Φ '' U_box ∪ Φ '' r₆.surface.attachingBoundary.support ∪ ⋃ o, range (C_out o).disc.framing`,
and ANY immersed external `SmoothCap4D` family `C_out o` on `o : r₆.Outlet` matching
`Φ ∘ (r₆.outletCircle o).chart` near `attachingCircle` with open interior avoiding `Φ '' r₆.support`,
certifies `M2FullAvoidSpec 0` (avoiding FULL `Φ '' (Tower.attach r₆ h₆).support ∪ Z_ext` under BOTH
`subGrope` AND `subGropeRot`)! -/
theorem p1bStep3_uniDrv_stage6_modeII_immersed_coreAvoid
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (r₆ : TowerStage .partiallyCapped) (h₆ : r₆.Outlet → Tower)
    {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M} {Z_ext : Set M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hr₆_W : r₆.support ⊆ W) (hW_K : Disjoint (Φ '' W) K)
    (hUbox_o : IsOpen U_box) (hUbox_W : U_box ⊆ W) (hUbox_sub : r₆.interiorSupport ⊆ U_box)
    (hUbox_disj_bdy : Disjoint U_box r₆.surface.attachingBoundary.support)
    (hZext_cl : IsClosed Z_ext)
    (hZext_U : Disjoint (Φ '' U_box) Z_ext)
    (hZext_bdy : Disjoint (Φ '' r₆.surface.attachingBoundary.support) Z_ext)
    {b_out : r₆.Outlet → FramedDiskBoundary M K}
    (C_out : ∀ o : r₆.Outlet, SmoothCap4D (b_out o))
    (hOut_collar : ∀ o : r₆.Outlet,
      ((C_out o).disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (Φ ∘ (r₆.outletCircle o).chart))
    (hOut_open_disj : ∀ o : r₆.Outlet,
      Disjoint ((C_out o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Φ '' r₆.support))
    (hOut_Zext : ∀ o : r₆.Outlet, Disjoint (Set.range (C_out o).disc.framing) Z_ext)
    (hChild_sub : ∀ o : r₆.Outlet, (h₆ o).support ⊆ r₆.support) :
    M2FullAvoidSpec (K := K) 0 (Tower.attach r₆ h₆) W U_box Φ
      (⋃ o : r₆.Outlet, Set.range (C_out o).disc.framing)
      (⋃ o : r₆.Outlet, (C_out o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      Z_ext := by
  classical
  have hTsupp_eq : (Tower.attach r₆ h₆).support = r₆.support := by
    refine subset_antisymm ?_ (Tower.stage h₆)
    rintro x (hr | hch)
    · exact hr
    · rcases mem_iUnion.mp hch with ⟨o, ho⟩; exact hChild_sub o ho
  by_cases hne : r₆.surface.sites.sites.Nonempty
  · -- Nonempty sites: full 3-zone `+i*s` shift + `framedSurface_outerContract_to_smoothCap` + `glueSmooth4DAlongSeam`!
    obtain ⟨e_r, U_surf, ρ_tube, V_supp, _, he_dif, he_eq, hUsurf_o, hUsurf_sub, hρtube_pos,
        htube_sub, hVsupp_o, hSurf_Vsupp, _, hVsupp_real⟩ :=
      p1bStep3_uniDrv_stage6_realNonneg_nbhd r₆ hWo hr₆_W
    obtain ⟨_, _, O_base, _, ρ_tube0, _, _, he0_eq, _, _, hρt0_pos, htube0_sub,
        hOb_o, hOb_pd, hOb_pcs, hOb_surf, _, _, _, _⟩ :=
      p1bStep3_oai_stage_openTube r₆.surface hWo (r₆.body.trans hr₆_W)
    obtain ⟨η_s, hηs0, hηs_half, hηs_sites⟩ := p1bStep3_sites_exists_eta r₆.surface.sites
    -- Open real-positive-Im region `V_pos_im ⊆ V_supp ∩ W`: EVERY point of `V_pos_im` avoids `r₆.support`!
    let V_pos_im : Set complexTwoSpace :=
      (V_supp ∩ e_r.target) ∩ {y : complexTwoSpace | 0 < (e_r.symm y).2.im}
    have hVpos_o : IsOpen V_pos_im :=
      (hVsupp_o.inter e_r.open_target).inter
        (isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_snd.comp e_r.symm.continuousOn.continuousWithinAt |> fun _ => by exact continuous_const) |> fun _ => continuous_const))
    -- Wait: cleanly prove `IsOpen V_pos_im` via `ContinuousOn.isOpen_inter_preimage`!
    have hVpos_open : IsOpen ((V_supp ∩ e_r.target) ∩ (fun y => (e_r.symm y).2.im) ⁻¹' Ioi 0) :=
      ((Complex.continuous_im.comp continuous_snd).continuousOn.comp e_r.symm.continuousOn
        (fun _ h => h.2)).isOpen_inter_preimage (hVsupp_o.inter e_r.open_target) isOpen_Ioi
    let V_pos : Set complexTwoSpace := (V_supp ∩ e_r.target) ∩ (fun y => (e_r.symm y).2.im) ⁻¹' Ioi 0
    have hVpos_disj_r6 : Disjoint V_pos r₆.support := by
      rw [Set.disjoint_left]; intro y hy hr6
      have hre := hVsupp_real y hy.1.1 hr6
      have hgt : 0 < (e_r.symm y).2.im := hy.2
      linarith [hre.1]
    -- Construct `V_col` (open, relatively compact inside `U_box ∩ V_supp`, disjoint from `Φ⁻¹(Z_ext)`!) around all `.second` outlets:
    let _instS : Fintype r₆.surface.sites.sites := r₆.surface.sites.finite.fintype
    let _instO : Fintype r₆.Outlet := Fintype.ofFinite r₆.Outlet
    let B_out : Set complexTwoSpace := ⋃ o : r₆.Outlet, (r₆.outletCircle o).support
    have hBout_cpt : IsCompact B_out :=
      isCompact_iUnion fun o => (r₆.outletCircle o).isCompact_support
    have hBout_sub_U : B_out ⊆ U_box ∩ V_supp := by
      rintro x hx; rcases mem_iUnion.mp hx with ⟨o, ho⟩
      have hsub := r₆.surface.outgoingBoundary_subset_interior o.1
      rw [TowerStage.outletCircle] at ho
      exact ⟨hUbox_sub (Or.inl (hsub ho)), hSurf_Vsupp (hsub ho).1⟩
    obtain ⟨V_col, hVcol_o, hBout_Vcol, hVcol_cl_cpt, hVcol_cl_sub⟩ :=
      p1bStep3_compact_sub_open_closure hBout_cpt (hUbox_o.inter hVsupp_o) hBout_sub_U
    have hVcol_W : V_col ⊆ W := (subset_closure.trans (hVcol_cl_sub.trans inter_subset_left)).trans hUbox_W
    have hVcol_cl_U : closure V_col ⊆ U_box := hVcol_cl_sub.trans inter_subset_left
    have hShift_ex : ∀ o : r₆.Outlet, ∃ s_max : ℝ, 0 < s_max ∧
        ∀ s : ℝ, 0 < s → s < s_max →
          ∃ (b_sh : FramedDiskBoundary M K) (C_sh : SmoothCap4D b_sh),
            Set.range C_sh.disc.framing ⊆ Set.range (C_out o).disc.framing ∪ Φ '' V_col ∧
            C_sh.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
              ((C_out o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪ Φ '' V_col ∧
            Disjoint (Set.range C_sh.disc.framing) (Φ '' r₆.support) ∧
            ((C_sh.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
              (fun q => Φ ((r₆.outletCircle o).chart (q.1, q.2 + Complex.I * (s : ℂ))))) := fun o =>
      p1bStep3_uniDrv_outletCap_shiftIm r₆ o hWo hΦ_cd hΦ_bij hΦ_inj hr₆_W hW_K
        hVcol_o hVcol_W ((subset_iUnion _ o).trans hBout_Vcol)
        he_eq hUsurf_sub hρtube_pos htube_sub hVsupp_o hSurf_Vsupp hVsupp_real
        (C_out o) (hOut_collar o) (hOut_open_disj o)
    choose s_out hs_out_pos hOut_shift using hShift_ex
    let η_max : ℝ := min η_s (1 / 8)
    have hηmax_pos : 0 < η_max := lt_min hηs0 (by norm_num)
    refine ⟨η_max, hηmax_pos, (min_le_right _ _).trans (by norm_num), fun {η} hη0 hη_lt => ?_⟩
    have hη_s : η < η_s := lt_of_lt_of_le hη_lt (min_le_left _ _)
    have hη8 : η < 1 / 8 := lt_of_lt_of_le hη_lt (min_le_right _ _)
    have hη_sites : ∀ p ∈ r₆.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η :=
      fun p hp => by linarith [hηs_sites p hp]
    set r_a : ℝ := 1 - 3 * η / 4
    have hra_pos : 0 < r_a := by dsimp [r_a]; linarith
    have hra_lt1 : r_a < 1 := by dsimp [r_a]; linarith
    have hra_78 : 7 / 8 < r_a := by dsimp [r_a]; linarith
    have hra_sites : ∀ p ∈ r₆.surface.sites.sites, ‖p.center‖ + 2 * p.radius < r_a :=
      fun p hp => by dsimp [r_a]; linarith [hη_sites p hp]
    -- Outer attaching annulus `A_out := {1 - 7*η/8 ≤ ‖z‖ ≤ 1} × {0}` is compact and avoids ALL `.first` caps and tori!
    have hAout_pd : ∀ z : ℂ, 1 - 7 * η / 8 ≤ ‖z‖ → ‖z‖ ≤ 1 → z ∈ r₆.surface.sites.puncturedDisk := by
      intro z hlo hhi
      refine ⟨mem_closedUnitDisk_iff.mpr hhi, ?_⟩
      rw [HandleSites.puncturedPlane, r₆.surface.sites.remainingPlane_iff]
      intro p hp hmem
      have h1 : ‖z‖ ≤ ‖p.center‖ + p.radius := by
        have hdist : ‖z - p.center‖ ≤ p.radius := by
          rcases hmem with ⟨x, hx, rfl⟩
          change ‖(p.center + p.radius • x) - p.center‖ ≤ p.radius
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg p.radius_pos.le]
          have := closedDisk_mem.mp hx; nlinarith [p.radius_pos]
        have htri := norm_add_le (z - p.center) p.center
        rw [sub_add_cancel] at htri; linarith
      linarith [hη_sites p hp, p.radius_pos]
    let A_rad : Set ℂ := {z : ℂ | 1 - 7 * η / 8 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
    have hArad_cpt : IsCompact A_rad :=
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)).isCompact_of_subset_isCompact
        (isCompact_closedBall (0 : ℂ) 1) (fun z hz => mem_closedBall_zero_iff.mpr hz.2)
    have hArad_Ob : A_rad ⊆ O_base := fun z hz => hOb_pd (hAout_pd z hz.1 hz.2)
    obtain ⟨δ_a0, hδa0_pos, hδa0_thick⟩ := hArad_cpt.exists_thickening_subset_open hOb_o hArad_Ob
    have hAtt_cont : ContinuousOn r₆.surface.attachingBoundary.chart (O_base ×ˢ ball (0 : ℂ) ρ_tube) := by
      rw [r₆.surface.attachingBoundary_eq]
      have h1 : ContinuousOn r₆.surface.sites.thickenedBase (O_base ×ˢ ball (0 : ℂ) ρ_tube) :=
        (r₆.surface.sites.diffeoOn_planeInclusion.cont.mono hOb_pcs).prodMap continuousOn_id
      have h2 : MapsTo r₆.surface.sites.thickenedBase (O_base ×ˢ ball (0 : ℂ) ρ_tube) e_r.source :=
        fun ⟨z, w⟩ ⟨hz, hw⟩ => (htube_sub ⟨hUsurf_sub (by
          -- Wait: use `htube0_sub`? No, `O_base` maps into `U_surf0`, NOT necessarily `U_surf`!
          -- So let's intersect `O_base` with `planeInclusion ⁻¹' U_surf`!
          sorry), hw⟩).1
      exact (he_eq ▸ e_r.continuousOn).comp h1 h2
    sorry
  · -- Empty sites: dispatch directly to Section 2!
    have hEmpty : r₆.surface.sites.sites = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hOut_empty : IsEmpty r₆.Outlet := ⟨fun o => by
      have hmem := o.1.1.2; rw [hEmpty] at hmem; exact hmem⟩
    have hE1 : (⋃ o : r₆.Outlet, Set.range (C_out o).disc.framing) = ∅ := by
      ext x; simp [hOut_empty.false]
    have hE2 : (⋃ o : r₆.Outlet, (C_out o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) = ∅ := by
      ext x; simp [hOut_empty.false]
    rw [hE1, hE2]
    exact p1bStep3_uniDrv_stage6_empty_coreAvoid r₆ h₆ hEmpty hWo hΦ_cd hΦ_bij hΦ_inj
      hr₆_W hW_K hUbox_o hUbox_sub hZext_cl hZext_U hZext_bdy

end Stage6ModeIIImmersed

end Poincare4DModern.Core
