import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_L17_5_BaseTubeSingle4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_P181_03B_CollarGlueAndHeight4To24D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Prop. 18.1 Step 1 Piece 2 Tubing & Collar Engines (`M2_04A`)
(`OAI_SwarmP1BDirect_Step3_UniDrv_M2_04A_DiscPatchGropeTubing4D`)

Provides the two reusable, interface-independent 4D geometric engines needed to turn unembedded
`(+)`-side Stage-7 caps `S0.cap7_gp⁺` into height-4 (and hence balanced height-2) `(+)`-side
outlet gropes `G7_pos` on any Stage-3 OAI planar patch `F_patch`:

1. **Section 1 — Immersed Outer-Annulus Normal-Ramp Collar Gluing**:
   - `p1bStep3_uniDrv_cap_rampNormal`: smooth radial normal-fiber ramp `(u, v) ↦ (u, s(‖u‖) • v)`
     equal to `η` on `{‖u‖ ≤ r₁}` and `1` on `{r₂ ≤ ‖u‖}` (`r₀ < r₁ < r₂ < 1`), preserving
     `SmoothCap4D b` and outer-annulus injectivity.
   - `p1bStep3_uniDrv_grope_attach_outerAnnulus_rampNormal`: generalizes
     `p1bStep3_uniEng_grope_attach_outerCapCollar` (`UniEng_P181_03B`) to ANY immersed cap
     `C : SmoothCap4D b` that is injective ONLY on the outer annulus `{r₀ ≤ ‖p.1‖}` AND arbitrary
     inner normal shrink `η ∈ (0, 1]` (matching `step1_countable_unembed_caps_to_embedded_disjoint`'s
     `(b_in).subDisc 0 η` boundary verbatim!), returning `G_out : SmoothModelGrope4D b (a + 1)`
     whose `stage.baseMap` agrees identically with `C.disc.extMap` on `{R_col < ‖u‖}` (yielding
     exact `P1BStep3OutletHeight2Grope.collar`!).

2. **Section 2 — Planar-Patch (`CInfFramedDisc`) Multi-Crossing Matched 4D Tube Necks**:
   - `p1bStep3_uniDrv_patch_build_matched_necks`: exact planar-disc (`F_patch : CInfFramedDisc b_F`)
     twin of `step1_handle_build_matched_necks` (`Step1_BaseTube4D`), using compiled
     `exists_disjoint_2d_strips_in_ball`, `exists_local_pullback_germ_transverse`, and
     `exists_matched_tubeNeck4D_disj` to connect `m` transverse cap hits `(C_fam (own k), x_s k, u_s k)`
     on `F_patch.core '' OpenD2` to `m` pairwise-disjoint embedded meridian discs `(D_e k, 0, u_e k)`
     inside `(O_F ∩ F_patch.framing '' OpenD2) \ (Set.range F_patch.core ∪ A_ext)`, ready for
     `step1_thin_meridAnnulus_clear_core`, `step1_meridAnnulus_glue_grope`, and
     `step1_l17_5_singleCap_tube_grope`.

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 1 — Immersed Outer-Annulus Normal-Ramp Collar Gluing -/

section OuterAnnulusRampCollar

/-- Smooth radial normal-scale ramp `s : Euc2 → ℝ` equal to `η` on `{‖u‖ ≤ r₁}` and `1` on
`{r₂ ≤ ‖u‖}` (`0 < r₁ < r₂`, `0 < η ≤ 1`). -/
private lemma m2_04a_exists_smoothRadialRamp
    {r₁ r₂ η : ℝ} (hr₁0 : 0 < r₁) (hr₁₂ : r₁ < r₂) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ s : Euc2 → ℝ,
      ContDiff ℝ ∞ s ∧
      (∀ u, 0 < s u) ∧
      (∀ u, s u ≤ 1) ∧
      (∀ u, ‖u‖ ≤ r₁ → s u = η) ∧
      (∀ u, r₂ ≤ ‖u‖ → s u = 1) := by
  let s : Euc2 → ℝ := fun u => η + (1 - η) * Real.smoothTransition ((‖u‖ - r₁) / (r₂ - r₁))
  have hs_cd : ContDiff ℝ ∞ s := by
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu0 : ‖u‖ < r₁
    · have hev : s =ᶠ[𝓝 u] fun _ => η := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hu0] with w hw
        dsimp only [s]
        have hle : (‖w‖ - r₁) / (r₂ - r₁) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith [show ‖w‖ < r₁ from hw]) (by linarith)
        rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero, add_zero]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hne : u ≠ 0 := fun h => by subst h; rw [norm_zero] at hu0; exact hu0 hr₁0
      have hnorm_cd : ContDiffAt ℝ ∞ (fun w : Euc2 => ‖w‖) u := by
        have hsq : ContDiffAt ℝ ∞ (fun w : Euc2 => ‖w‖ ^ 2) u := by
          have heq : (fun w : Euc2 => ‖w‖ ^ 2) = fun w : Euc2 => (w 0) ^ 2 + (w 1) ^ 2 := by
            funext w; exact euc2_norm_sq_expand w
          rw [heq]
          exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)).contDiffAt
        have hpos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
        have hsqrt : ContDiffAt ℝ ∞ (fun w : Euc2 => Real.sqrt (‖w‖ ^ 2)) u :=
          (Real.contDiffAt_sqrt hpos.ne').comp u hsq
        exact hsqrt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => (Real.sqrt_sq (norm_nonneg w)).symm)
      have harg : ContDiffAt ℝ ∞ (fun w : Euc2 => (‖w‖ - r₁) / (r₂ - r₁)) u :=
        (hnorm_cd.sub contDiffAt_const).div_const (r₂ - r₁)
      exact contDiffAt_const.add (contDiffAt_const.mul (Real.smoothTransition.contDiff.contDiffAt.comp u harg))
  refine ⟨s, hs_cd, fun u => ?_, fun u => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · have h0 : 0 ≤ Real.smoothTransition ((‖u‖ - r₁) / (r₂ - r₁)) := Real.smoothTransition.nonneg _
    dsimp only [s]; nlinarith
  · have h1 : Real.smoothTransition ((‖u‖ - r₁) / (r₂ - r₁)) ≤ 1 := Real.smoothTransition.le_one _
    dsimp only [s]; nlinarith
  · dsimp only [s]
    have hle : (‖u‖ - r₁) / (r₂ - r₁) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero, add_zero]
  · dsimp only [s]
    have hge : 1 ≤ (‖u‖ - r₁) / (r₂ - r₁) := (one_le_div (by linarith)).mpr (by linarith)
    rw [Real.smoothTransition.one_of_one_le hge, mul_one]; ring

/-- **Outer-Annulus Smooth Radial Normal-Scale Ramp (`p1bStep3_uniDrv_cap_rampNormal`)**:
Ramps the normal fiber of `C : SmoothCap4D b` smoothly from `η` on `{‖u‖ ≤ r₁}` to `1` on
`{r₂ ≤ ‖u‖}` (`r₀ < r₁ < r₂ < 1`), preserving `b`, outer-annulus injectivity on `{r₀ ≤ ‖p.1‖}`,
and exact agreement with `C.disc.extMap` on `{r₂ ≤ ‖u‖}`! -/
theorem p1bStep3_uniDrv_cap_rampNormal
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b)
    {r₀ η : ℝ} (hr₀0 : 0 < r₀) (hr₀1 : r₀ < 1) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hC_inj_ann : Set.InjOn C.disc.framing {p : StandardHandle | r₀ ≤ ‖(p.1 : Euc2)‖}) :
    ∃ (C_r : SmoothCap4D b) (r₁ r₂ : ℝ),
      r₀ < r₁ ∧ r₁ < r₂ ∧ r₂ < 1 ∧
      Set.InjOn C_r.disc.framing {p : StandardHandle | r₀ ≤ ‖(p.1 : Euc2)‖} ∧
      C_r.disc.framing '' {p : StandardHandle | r₀ ≤ ‖(p.1 : Euc2)‖} ⊆
        C.disc.framing '' {p : StandardHandle | r₀ ≤ ‖(p.1 : Euc2)‖} ∧
      (∀ z : Euc4, r₂ ≤ ‖(euc4ToEuc2Prod z).1‖ → C_r.disc.extMap z = C.disc.extMap z) ∧
      (∀ p : attachingRegion,
        C_r.disc.extMap (affDisc4D 0 r₀ (handleToEuc4 p.1)) =
          C.disc.extMap (euc2ProdToEuc4 (r₀ • p.1.1.1, η • p.1.2.1))) := by
  let r₁ : ℝ := r₀ + (1 - r₀) / 4
  let r₂ : ℝ := r₀ + 3 * (1 - r₀) / 4
  have hr₀₁ : r₀ < r₁ := by dsimp [r₁]; linarith
  have hr₁₂ : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hr₂1 : r₂ < 1 := by dsimp [r₂]; linarith
  obtain ⟨s, hs_cd, hs_pos, hs_le1, hs_lo, hs_hi⟩ :=
    m2_04a_exists_smoothRadialRamp (lt_trans hr₀0 hr₀₁) hr₁₂ hη0 hη1
  let C_r : SmoothCap4D b := step1_cap_scaleNormal C s hs_cd hs_pos hs_le1
    (fun u hu => hs_hi u (by rw [hu]; exact hr₂1.le))
  have hCr_ext : ∀ z : Euc4, C_r.disc.extMap z =
      C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, s (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).2)) :=
    fun _ => rfl
  have hCr_fr : ∀ p : StandardHandle, ∃ q : StandardHandle,
      q.1 = p.1 ∧ q.2.1 = s p.1.1 • p.2.1 ∧ C_r.disc.framing p = C.disc.framing q := fun p => by
    let q : StandardHandle :=
      (p.1, ⟨s p.1.1 • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs_pos p.1.1)]
        nlinarith [hs_pos p.1.1, hs_le1 p.1.1, norm_nonneg p.2.1, mem_closedBall_zero_iff.mp p.2.2])⟩)
    exact ⟨q, rfl, rfl, rfl⟩
  refine ⟨C_r, r₁, r₂, hr₀₁, hr₁₂, hr₂1, ?_, ?_, ?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ hEq
    obtain ⟨q₁, hq1_1, hq1_2, hEq1⟩ := hCr_fr p₁
    obtain ⟨q₂, hq2_1, hq2_2, hEq2⟩ := hCr_fr p₂
    rw [hEq1, hEq2] at hEq
    have hqEq := hC_inj_ann (show r₀ ≤ ‖(q₁.1 : Euc2)‖ by rw [hq1_1]; exact hp₁)
      (show r₀ ≤ ‖(q₂.1 : Euc2)‖ by rw [hq2_1]; exact hp₂) hEq
    have h1 : p₁.1 = p₂.1 := by rw [← hq1_1, ← hq2_1, hqEq]
    have h2 : s p₁.1.1 • p₁.2.1 = s p₂.1.1 • p₂.2.1 := by
      rw [← hq1_2, ← hq2_2, hqEq]
    rw [h1] at h2
    exact Prod.ext h1 (Subtype.ext (smul_right_injective Euc2 (hs_pos p₂.1.1).ne' h2))
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq1, _, hEq⟩ := hCr_fr p
    exact ⟨q, by change r₀ ≤ ‖(q.1 : Euc2)‖; rw [hq1]; exact hp, hEq.symm⟩
  · intro z hz
    rw [hCr_ext z, hs_hi _ hz, one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
  · intro p
    rw [hCr_ext]
    simp only [affDisc4D, zero_add, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hnorm : ‖r₀ • p.1.1.1‖ = r₀ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀0, mem_sphere_zero_iff_norm.mp p.2, mul_one]
    rw [hs_lo _ (by rw [hnorm]; exact hr₀₁.le)]

set_option maxHeartbeats 3600000 in
/-- **Immersed Outer-Annulus Normal-Ramp Grope Collar Gluing
(`p1bStep3_uniDrv_grope_attach_outerAnnulus_rampNormal`)**:
Generalizes `p1bStep3_uniEng_grope_attach_outerCapCollar` (`UniEng_P181_03B`) to ANY immersed cap
`C : SmoothCap4D b` injective ONLY on the outer annulus `{r₀ ≤ ‖p.1‖}` AND arbitrary normal shrink
`η ∈ (0, 1]`! Glues the radially normal-ramped outer annulus of `C` smoothly onto
`G_in : SmoothModelGrope4D b_in (a + 1)` inside `V_seam`, returning `G_out : SmoothModelGrope4D b (a + 1)`
whose `stage.baseMap` agrees **identically** with `C.disc.extMap` on `{R_col < ‖(euc4ToEuc2Prod z).1‖}`! -/
theorem p1bStep3_uniDrv_grope_attach_outerAnnulus_rampNormal
    {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ}
    (C : SmoothCap4D b)
    {r₀ η : ℝ} (hr₀_lo : 1 / 2 ≤ r₀) (hr₀_lt : r₀ < 1)
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hC_inj_ann : Set.InjOn C.disc.framing {p : StandardHandle | r₀ ≤ ‖(p.1 : Euc2)‖})
    {b_in : FramedDiskBoundary M K}
    (hb_in : ∀ p : attachingRegion,
      b_in.map p = C.disc.extMap (euc2ProdToEuc4 (r₀ • p.1.1.1, η • p.1.2.1)))
    (G_in : SmoothModelGrope4D b_in (a + 1))
    (hGin_inter_ann : SmoothModelGrope4D.bodyCarrier G_in ∩
      (C.disc.framing '' {p : StandardHandle | r₀ ≤ ‖(p.1 : Euc2)‖}) = Set.range b_in.map)
    (hGin_open_disj_ann : Disjoint (SmoothModelGrope4D.openCapsCarrier G_in)
      (C.disc.framing '' {p : StandardHandle | r₀ ≤ ‖(p.1 : Euc2)‖}))
    (V_seam : Set M) (hVseam_open : IsOpen V_seam)
    (hVseam_bdy : Set.range b_in.map ⊆ V_seam)
    (hVseam_K : Disjoint V_seam K)
    (hVseam_openCaps : Disjoint V_seam (SmoothModelGrope4D.openCapsCarrier G_in)) :
    ∃ (G_out : SmoothModelGrope4D b (a + 1)) (R_col : ℝ),
      R_col < 1 ∧
      (∀ z : Euc4, R_col < ‖(euc4ToEuc2Prod z).1‖ → G_out.stage.baseMap z = C.disc.extMap z) ∧
      SmoothModelGrope4D.bodyCarrier G_out ⊆
        SmoothModelGrope4D.bodyCarrier G_in ∪
          (C.disc.framing '' {p : StandardHandle | r₀ ≤ ‖(p.1 : Euc2)‖}) ∪ V_seam ∧
      SmoothModelGrope4D.capsCarrier G_out = SmoothModelGrope4D.capsCarrier G_in ∧
      SmoothModelGrope4D.openCapsCarrier G_out = SmoothModelGrope4D.openCapsCarrier G_in := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace StandardHandle := inferInstance
  have hr₀_pos : 0 < r₀ := by linarith
  -- Step 0: Smooth radial normal ramp `C → C_r` matching `b_in` at `‖u‖ = r₀` and `C` on `{r₂ ≤ ‖u‖}`.
  obtain ⟨C_r, r₁, r₂, _, _, hr₂1, hCr_inj_ann, hCr_ann_sub, hCr_out_eq, hCr_in_eq⟩ :=
    p1bStep3_uniDrv_cap_rampNormal C hr₀_pos hr₀_lt hη0 hη1 hC_inj_ann
  have hb_in_r : ∀ p : attachingRegion,
      b_in.map p = C_r.disc.extMap (affDisc4D 0 r₀ (handleToEuc4 p.1)) := fun p =>
    (hb_in p).trans (hCr_in_eq p).symm
  let AnnImgR : Set M := C_r.disc.framing '' {p : StandardHandle | r₀ ≤ ‖(p.1 : Euc2)‖}
  have hGin_inter_annR : SmoothModelGrope4D.bodyCarrier G_in ∩ AnnImgR = Set.range b_in.map := by
    apply Subset.antisymm
    · exact (inter_subset_inter_right _ hCr_ann_sub).trans hGin_inter_ann.subset
    · rintro _ ⟨p, rfl⟩
      refine ⟨SmoothModelGrope4D.bdry_subset_bodyCarrier G_in ⟨p, rfl⟩, ?_⟩
      let p_r0 : StandardHandle := (⟨r₀ • p.1.1.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos, mem_sphere_zero_iff_norm.mp p.2, mul_one]; exact hr₀_lt.le)⟩,
        p.1.2)
      refine ⟨p_r0, by
        change r₀ ≤ ‖r₀ • p.1.1.1‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos, mem_sphere_zero_iff_norm.mp p.2, mul_one], ?_⟩
      rw [hb_in_r p, ← C_r.disc.extMap_eq p_r0]; congr 1; simp [affDisc4D, handleToEuc4, p_r0]
  have hGin_open_disj_annR : Disjoint (SmoothModelGrope4D.openCapsCarrier G_in) AnnImgR :=
    hGin_open_disj_ann.mono_right hCr_ann_sub
  -- Step 1: Open diffeomorphism neighborhood `U_C ⊇ K_ann_euc` of `C_r.disc.extMap` on `{r₀ ≤ ‖p.1‖}`!
  obtain ⟨U_bij, hUbij_o, hUbij_sub, hUbij⟩ := C_r.exists_open_bij_nhds
  let K_ann_euc : Set Euc4 := handleToEuc4 '' {p : StandardHandle | r₀ ≤ ‖(p.1 : Euc2)‖}
  have hKann_cpt : IsCompact K_ann_euc :=
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact).image
      isEmbedding_handleToEuc4.continuous
  have hKann_sub : K_ann_euc ⊆ U_bij := fun _ ⟨p, _, hp⟩ => hp ▸ hUbij_sub ⟨p, trivial, rfl⟩
  have hKann_inj : Set.InjOn C_r.disc.extMap K_ann_euc := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hEq
    rw [C_r.disc.extMap_eq, C_r.disc.extMap_eq] at hEq
    exact congrArg handleToEuc4 (hCr_inj_ann hp hq hEq)
  obtain ⟨U_C, _, hUC_open, hKann_UC, hUC_Ubij, hUC_inj, _, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn hUbij_o hKann_cpt hKann_sub
      C_r.disc.contMDiff_extMap.contMDiffOn hUbij hKann_inj
  -- Step 2: Seam gluing parameters `ε₀ > 0` with `(1 + ε₀) * r₀ < 1`.
  let ε₀ : ℝ := min (1 / 4) ((1 - r₀) / (2 * r₀))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hε₀_le : ε₀ ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  have hcol_lt1 : (1 + ε₀) * r₀ < 1 := by
    have h1 : ε₀ ≤ (1 - r₀) / (2 * r₀) := min_le_right _ _
    have h2 : ε₀ * (2 * r₀) ≤ 1 - r₀ := (le_div_iff₀ (by linarith)).mp h1
    nlinarith
  let g := G_in.stage.toThickened.genus
  have hg : 1 ≤ g := G_in.stage.genus_pos
  have hAnn_eq_ext : AnnImgR = C_r.disc.extMap '' K_ann_euc := by
    ext y; constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, C_r.disc.extMap_eq p⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, (C_r.disc.extMap_eq p).symm⟩
  let K_far : Set M := C_r.disc.framing '' {p : StandardHandle | (1 + ε₀) * r₀ ≤ ‖(p.1 : Euc2)‖}
  let K_avoid : Set M :=
    K_far ∪
    (⋃ j : Fin g, G_in.stage.torusMap j '' modelPuncturedTorus4D) ∪
    (⋃ j : Fin g, SmoothModelGrope4D.bodyCarrier (G_in.childA j)) ∪
    (⋃ j : Fin g, SmoothModelGrope4D.bodyCarrier (G_in.childB j))
  have hKfar_cpt : IsCompact K_far :=
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact).image
      C_r.disc.framing.continuous
  have hKavoid_cl : IsClosed K_avoid :=
    (((hKfar_cpt.isClosed.union
      (isClosed_iUnion_of_finite fun j =>
        (step1_isCompact_modelPuncturedTorus4D.image_of_continuousOn
          ((G_in.stage.contMDiffOn_torusMap j).continuousOn.mono (G_in.stage.torus_subset_dom j))).isClosed)).union
      (isClosed_iUnion_of_finite fun j => (SmoothModelGrope4D.isCompact_bodyCarrier (G_in.childA j)).isClosed)).union
      (isClosed_iUnion_of_finite fun j => (SmoothModelGrope4D.isCompact_bodyCarrier (G_in.childB j)).isClosed))
  let V_use : Set M := V_seam \ K_avoid
  have hVuse_open : IsOpen V_use := hVseam_open.sdiff hKavoid_cl
  have hVuse_bdy : Set.range b_in.map ⊆ V_use := by
    rintro y ⟨p, rfl⟩
    refine ⟨hVseam_bdy ⟨p, rfl⟩, ?_⟩
    rintro (((hfar | htor) | hchA) | hchB)
    · rcases hfar with ⟨q, hq, hEq⟩
      rw [hb_in_r p] at hEq
      let p_r0 : StandardHandle := (⟨r₀ • p.1.1.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos,
          mem_sphere_zero_iff_norm.mp p.2, mul_one]; exact hr₀_lt.le⟩, p.1.2)
      have harg : affDisc4D 0 r₀ (handleToEuc4 p.1) = handleToEuc4 p_r0 := by
        simp [affDisc4D, handleToEuc4, p_r0]
      rw [harg, C_r.disc.extMap_eq p_r0] at hEq
      have hpr0_ann : r₀ ≤ ‖(p_r0.1 : Euc2)‖ := by
        change r₀ ≤ ‖r₀ • p.1.1.1‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos, mem_sphere_zero_iff_norm.mp p.2, mul_one]
      have hq_ann : r₀ ≤ ‖(q.1 : Euc2)‖ := by have hge : (1 + ε₀) * r₀ ≤ ‖(q.1 : Euc2)‖ := hq; nlinarith
      have hqp := hCr_inj_ann hq_ann hpr0_ann hEq
      have hn : ‖(q.1 : Euc2)‖ = r₀ := by
        rw [hqp]; change ‖r₀ • p.1.1.1‖ = r₀
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos, mem_sphere_zero_iff_norm.mp p.2, mul_one]
      have hge : (1 + ε₀) * r₀ ≤ ‖(q.1 : Euc2)‖ := hq
      nlinarith
    · rcases mem_iUnion.mp htor with ⟨j, hj⟩
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy G_in.stage j) hj ⟨p, rfl⟩
    · rcases mem_iUnion.mp hchA with ⟨j, hj⟩
      have hm : b_in.map p ∈ SmoothModelGrope4D.bodyCarrier (G_in.childA j) ∩ G_in.stage.toThickened.thickening :=
        ⟨hj, G_in.stage.toThickened.bdry_subset ⟨p, rfl⟩⟩
      rw [G_in.childA_inter_stage j] at hm
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy G_in.stage j) (G_in.stage.basisA_subset_bdry j hm).1 ⟨p, rfl⟩
    · rcases mem_iUnion.mp hchB with ⟨j, hj⟩
      have hm : b_in.map p ∈ SmoothModelGrope4D.bodyCarrier (G_in.childB j) ∩ G_in.stage.toThickened.thickening :=
        ⟨hj, G_in.stage.toThickened.bdry_subset ⟨p, rfl⟩⟩
      rw [G_in.childB_inter_stage j] at hm
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy G_in.stage j) (G_in.stage.basisB_subset_bdry j hm).1 ⟨p, rfl⟩
  -- Step 3: Glue `G_in.stage.baseMap` (inner) to `F_out := C_r.disc.extMap ∘ affDisc4D 0 r₀` (outer) on `‖u‖ = 1`.
  let F_out : Euc4 → M := C_r.disc.extMap ∘ affDisc4D 0 r₀
  let U_out : Set Euc4 := affDisc4D 0 r₀ ⁻¹' U_C
  have hUout_open : IsOpen U_out := hUC_open.preimage (contDiff_affDisc4D 0 r₀).continuous
  let K_out_std : Set Euc4 := {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε₀ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hAff_Kout_sub : affDisc4D 0 r₀ '' K_out_std ⊆ K_ann_euc := by
    rintro _ ⟨w, ⟨hw1, hw2, hwv⟩, rfl⟩
    have hn : ‖r₀ • (euc4ToEuc2Prod w).1‖ = r₀ * ‖(euc4ToEuc2Prod w).1‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]
    let q : StandardHandle :=
      (⟨r₀ • (euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr (by rw [hn]; nlinarith)⟩,
       ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hwv⟩)
    exact ⟨q, by change r₀ ≤ ‖r₀ • (euc4ToEuc2Prod w).1‖; rw [hn]; nlinarith, by simp [affDisc4D, handleToEuc4, q]⟩
  have hKout_Uout : K_out_std ⊆ U_out := fun w hw => hKann_UC (hAff_Kout_sub ⟨w, hw, rfl⟩)
  have hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out U_out :=
    C_r.disc.contMDiff_extMap.contMDiffOn.comp (contDiff_affDisc4D 0 r₀).contMDiff.contMDiffOn (fun _ hw => hw)
  have hFout_bij : ∀ z ∈ U_out, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z) := fun z hz => by
    have h1 := ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp (affDisc4D 0 r₀ z)
      C_r.disc.contMDiff_extMap.contMDiffAt
    have hcomp : fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z =
        (fderiv ℝ (chartAt Euc4 (C_r.disc.extMap (affDisc4D 0 r₀ z)) ∘ C_r.disc.extMap) (affDisc4D 0 r₀ z)).comp
          (fderiv ℝ (affDisc4D 0 r₀) z) := by
      change fderiv ℝ ((chartAt Euc4 (C_r.disc.extMap (affDisc4D 0 r₀ z)) ∘ C_r.disc.extMap) ∘ affDisc4D 0 r₀) z = _
      exact fderiv_comp z ((contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp))
        ((contDiff_affDisc4D 0 r₀).differentiable (by simp) z)
    rw [hcomp]
    exact (hUbij _ (hUC_Ubij hz)).comp (affDisc4D_bijective_fderiv 0 hr₀_pos.ne' z)
  have hFout_inj : Set.InjOn F_out K_out_std := fun z₁ hz₁ z₂ hz₂ hEq => by
    have h1 := hUC_inj (hKout_Uout hz₁) (hKout_Uout hz₂) hEq
    have h2 := congrArg (affDisc4DInv 0 r₀) h1
    rwa [affDisc4D_leftInv 0 hr₀_pos.ne', affDisc4D_leftInv 0 hr₀_pos.ne'] at h2
  let K_in : Set Euc4 := handleToEuc4 '' puncturedDiscBase g hg
  have hKin_cpt : IsCompact K_in := (isCompact_puncturedDiscBase g hg).image isEmbedding_handleToEuc4.continuous
  have hAgree : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      G_in.stage.baseMap z = F_out z := fun z h1 h2 => by
    let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr h1.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr h2⟩), mem_sphere_zero_iff_norm.mpr h1⟩
    have hz : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    rw [← hz, G_in.stage.agrees_b p, hb_in_r p]; rfl
  have hDisj_in_out : Disjoint (G_in.stage.baseMap '' (K_in ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1}))
      (F_out '' K_out_std) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨⟨p, hp, rfl⟩, hlt⟩, rfl⟩ ⟨w, hw, hEq⟩
    have hInAnn : G_in.stage.baseMap (handleToEuc4 p) ∈ AnnImgR := by
      rw [← hEq, hAnn_eq_ext]; exact ⟨affDisc4D 0 r₀ w, hAff_Kout_sub ⟨w, hw, rfl⟩, rfl⟩
    have hInBody : G_in.stage.baseMap (handleToEuc4 p) ∈ SmoothModelGrope4D.bodyCarrier G_in :=
      Or.inl (Or.inl (by rw [G_in.stage.thickening_eq]; exact Or.inl ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩))
    have hBdy : G_in.stage.baseMap (handleToEuc4 p) ∈ Set.range b_in.map := hGin_inter_annR ▸ ⟨hInBody, hInAnn⟩
    rcases hBdy with ⟨q, hq⟩
    rw [← G_in.stage.agrees_b q] at hq
    have hq_pb : q.1 ∈ puncturedDiscBase g hg := fun l => by
      by_contra hltl; push Not at hltl
      have := punctureBall_norm_lt_quarter hg l hltl.le
      rw [mem_sphere_zero_iff_norm.mp q.2] at this; linarith
    have hpq := isEmbedding_handleToEuc4.injective (G_in.stage.injOn_base ⟨q.1, hq_pb, rfl⟩ ⟨p, hp, rfl⟩ hq)
    have h1 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    rw [hpq] at h1
    have hlt' : ‖(p.1 : Euc2)‖ < 1 := by simpa [handleToEuc4] using hlt
    linarith
  have hSeam_V : F_out '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ V_use := by
    rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
    let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr h1.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr h2⟩), mem_sphere_zero_iff_norm.mpr h1⟩
    change C_r.disc.extMap (affDisc4D 0 r₀ z) ∈ V_use
    rw [show z = handleToEuc4 p.1 from (euc2ProdToEuc4_euc4ToEuc2Prod z).symm, ← hb_in_r p]
    exact hVuse_bdy ⟨p, rfl⟩
  obtain ⟨δ, W_g, F_g, hδ0, hδ8, hWg_o, -, hWg_sub, hFg_cd, hFg_bij, hFg_in, hFg_out, hFg_V, hFg_out_img, hFg_inj⟩ :=
    glueSmooth4DAlongSeamWithInner_injOn (r_in := 1 / 2) (ε₀ := ε₀) (ρ := 1)
      le_rfl hε₀_pos hε₀_le zero_lt_one le_rfl hUout_open G_in.stage.isOpen_baseOpenDom hVuse_open
      hKin_cpt G_in.stage.base_subset_dom
      (fun _ ⟨p, _, hp⟩ => by rw [← hp, euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2)
      (fun _ ⟨p, _, hp⟩ => by rw [← hp, euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2)
      (fun z ⟨hlo, hhi, hv⟩ => ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hhi⟩,
        ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hv⟩),
        fun l => by by_contra hltl; push Not at hltl; have := punctureBall_norm_lt_quarter hg l hltl.le; linarith,
        euc2ProdToEuc4_euc4ToEuc2Prod z⟩)
      hKout_Uout hFout_cd hFout_bij hFout_inj
      G_in.stage.contMDiffOn_baseMap G_in.stage.bij_fderiv_baseMap G_in.stage.injOn_base
      hAgree hDisj_in_out hSeam_V
  -- Step 4: Patch `F_g ∘ affDisc4DInv 0 r₀` (`‖u‖ < (1 + ε₀) * r₀`) and `C_r.disc.extMap` (`‖u‖ ≥ (1 + ε₀) * r₀`).
  let F_tot : Euc4 → M := fun z =>
    if ‖(euc4ToEuc2Prod z).1‖ < (1 + ε₀) * r₀ then F_g (affDisc4DInv 0 r₀ z) else C_r.disc.extMap z
  let U_in_tot : Set Euc4 := (affDisc4DInv 0 r₀ ⁻¹' W_g) ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < (1 + ε₀) * r₀}
  let U_out_tot : Set Euc4 := U_C ∩ {z : Euc4 | (1 + ε₀ / 2) * r₀ < ‖(euc4ToEuc2Prod z).1‖} ∩
    ((affDisc4DInv 0 r₀ ⁻¹' W_g) ∪ {z : Euc4 | (1 + ε₀) * r₀ < ‖(euc4ToEuc2Prod z).1‖})
  let U_tot : Set Euc4 := U_in_tot ∪ U_out_tot
  have hUin_o : IsOpen U_in_tot :=
    (hWg_o.preimage (contDiff_affDisc4DInv 0 r₀).continuous).inter
      (isOpen_lt euc4FstCLM.continuous.norm continuous_const)
  have hUout_tot_o : IsOpen U_out_tot :=
    (hUC_open.inter (isOpen_lt continuous_const euc4FstCLM.continuous.norm)).inter
      ((hWg_o.preimage (contDiff_affDisc4DInv 0 r₀).continuous).union
        (isOpen_lt continuous_const euc4FstCLM.continuous.norm))
  have hUtot_o : IsOpen U_tot := hUin_o.union hUout_tot_o
  have hFtot_out_eq : ∀ z ∈ U_out_tot, F_tot z = C_r.disc.extMap z := fun z hz => by
    dsimp only [F_tot]; split_ifs with hlt
    · have hzW : affDisc4DInv 0 r₀ z ∈ W_g :=
        hz.2.resolve_right (fun h => by linarith [show (1 + ε₀) * r₀ < ‖(euc4ToEuc2Prod z).1‖ from h])
      have hge : 1 + ε₀ / 2 ≤ ‖(euc4ToEuc2Prod (affDisc4DInv 0 r₀ z)).1‖ := by
        simp only [affDisc4DInv, sub_zero, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_of_pos hr₀_pos, inv_mul_eq_div, le_div_iff₀ hr₀_pos]
        exact (show (1 + ε₀ / 2) * r₀ < ‖(euc4ToEuc2Prod z).1‖ from hz.1.2).le
      rw [hFg_out _ hzW hge]; change C_r.disc.extMap (affDisc4D 0 r₀ (affDisc4DInv 0 r₀ z)) = _
      rw [affDisc4D_rightInv 0 hr₀_pos.ne']
    · rfl
  have hFtot_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_tot U_tot := by
    intro z hz
    rcases hz with hzi | hzo
    · have hmd := ((hFg_cd.contMDiffAt (hWg_o.mem_nhds hzi.1)).comp z
        (contDiff_affDisc4DInv 0 r₀).contMDiff.contMDiffAt)
      exact (hmd.congr_of_eventuallyEq (Filter.eventually_of_mem (hUin_o.mem_nhds hzi) fun w hw => by
        dsimp only [F_tot]; split_ifs; rfl; exact absurd hw.2 ‹_›)).contMDiffWithinAt
    · exact (C_r.disc.contMDiff_extMap.contMDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hUout_tot_o.mem_nhds hzo) hFtot_out_eq)).contMDiffWithinAt
  have hFtot_bij : ∀ z ∈ U_tot, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_tot z) ∘ F_tot) z) := by
    intro z hz
    rcases hz with hzi | hzo
    · have hzi_eq : F_tot z = F_g (affDisc4DInv 0 r₀ z) := by
        dsimp only [F_tot]; split_ifs; rfl; exact absurd hzi.2 ‹_›
      have hev : (chartAt Euc4 (F_tot z) ∘ F_tot) =ᶠ[𝓝 z]
          ((chartAt Euc4 (F_g (affDisc4DInv 0 r₀ z)) ∘ F_g) ∘ affDisc4DInv 0 r₀) := by
        filter_upwards [hUin_o.mem_nhds hzi] with w hw
        have hw_eq : F_tot w = F_g (affDisc4DInv 0 r₀ w) := by
          dsimp only [F_tot]; split_ifs; rfl; exact absurd hw.2 ‹_›
        simp only [Function.comp_def, hzi_eq, hw_eq]
      have hcd1 := contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          (hFg_cd.contMDiffAt (hWg_o.mem_nhds hzi.1))
      rw [hev.fderiv_eq, fderiv_comp z (hcd1.differentiableAt (by simp))
        ((contDiff_affDisc4DInv 0 r₀).differentiable (by simp) z)]
      exact (hFg_bij _ hzi.1).comp (affDisc4DInv_bijective_fderiv 0 hr₀_pos.ne' z)
    · have hev : (chartAt Euc4 (F_tot z) ∘ F_tot) =ᶠ[𝓝 z] (chartAt Euc4 (C_r.disc.extMap z) ∘ C_r.disc.extMap) := by
        filter_upwards [hUout_tot_o.mem_nhds hzo] with w hw
        simp only [Function.comp_def, hFtot_out_eq w hw, hFtot_out_eq z hzo]
      rw [hev.fderiv_eq]; exact hUbij z (hUC_Ubij hzo.1.1)
  -- Step 5: Assemble `S_out` via `SmoothModelSurfaceStage4D.ofMultiPuncturedBase` at punctures `r₀ • punctureCenter g j`!
  let uP : Fin g → Euc2 := fun j => r₀ • punctureCenter g j
  let δP : Fin g → ℝ := fun _ => r₀ * punctureRadius g
  have hδP0 : ∀ j, 0 < δP j := fun _ => mul_pos hr₀_pos (punctureRadius_pos hg)
  have huP_half : ∀ j, ‖uP j‖ + δP j ≤ 1 / 2 := fun j => by
    dsimp only [uP, δP]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]
    have h4 := punctureCenter_norm_add_radius_lt_quarter hg j
    nlinarith
  have huP_in : ∀ j, ‖uP j‖ + δP j < 1 := fun j => lt_of_le_of_lt (huP_half j) (by norm_num)
  have huP_disj : Pairwise fun j₁ j₂ => δP j₁ + δP j₂ < ‖uP j₁ - uP j₂‖ := fun j₁ j₂ hne => by
    dsimp only [uP, δP]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]
    have hsep := punctureCenter_sep hg hne
    have hrad : punctureRadius g = 1 / (16 * (g : ℝ)) := rfl
    have hpos : (0 : ℝ) < punctureRadius g := punctureRadius_pos hg
    nlinarith
  let P_tot : Set StandardHandle := {p : StandardHandle | ∀ j : Fin g, δP j ≤ ‖(p.1 : Euc2) - uP j‖}
  have hPtot_in : ∀ p ∈ P_tot, ‖(p.1 : Euc2)‖ ≤ r₀ → affDisc4DInv 0 r₀ (handleToEuc4 p) ∈ K_in := by
    intro p hp hle
    let q : StandardHandle :=
      (⟨r₀⁻¹ • p.1.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, inv_mul_eq_div, div_le_one hr₀_pos]; exact hle)⟩,
       p.2)
    refine ⟨q, fun j => ?_, by simp [affDisc4DInv, handleToEuc4, q]⟩
    have hpj := hp j
    change punctureRadius g ≤ ‖r₀⁻¹ • p.1.1 - punctureCenter g j‖
    have hEq : r₀⁻¹ • p.1.1 - punctureCenter g j = r₀⁻¹ • (p.1.1 - uP j) := by
      dsimp only [uP]; rw [smul_sub, smul_smul, inv_mul_cancel₀ hr₀_pos.ne', one_smul]
    rw [hEq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, inv_mul_eq_div, le_div_iff₀ hr₀_pos]
    dsimp only [δP] at hpj; linarith
  have hKout_of_band : ∀ p : StandardHandle, r₀ ≤ ‖(p.1 : Euc2)‖ → ‖(p.1 : Euc2)‖ ≤ (1 + ε₀) * r₀ →
      affDisc4DInv 0 r₀ (handleToEuc4 p) ∈ K_out_std := fun p hlo hhi => by
    refine ⟨?_, ?_, by simpa [affDisc4DInv, handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2⟩
    · simp only [affDisc4DInv, sub_zero, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
        Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, inv_mul_eq_div, one_le_div hr₀_pos]; exact hlo
    · simp only [affDisc4DInv, sub_zero, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
        Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, inv_mul_eq_div, div_le_iff₀ hr₀_pos]; exact hhi
  have hFtot_dom : handleToEuc4 '' P_tot ⊆ U_tot := by
    rintro _ ⟨p, hp, rfl⟩
    by_cases hlt : ‖(p.1 : Euc2)‖ < (1 + ε₀) * r₀
    · left; refine ⟨?_, by simpa [handleToEuc4] using hlt⟩
      by_cases hle : ‖(p.1 : Euc2)‖ ≤ r₀
      · exact hWg_sub (Or.inl (hPtot_in p hp hle))
      · exact hWg_sub (Or.inr (hKout_of_band p (not_le.mp hle).le hlt.le))
    · push Not at hlt; right
      refine ⟨⟨hKann_UC ⟨p, show r₀ ≤ ‖(p.1 : Euc2)‖ by nlinarith, rfl⟩,
        by simpa [handleToEuc4] using show (1 + ε₀ / 2) * r₀ < ‖(p.1 : Euc2)‖ by nlinarith⟩, ?_⟩
      by_cases hgt : (1 + ε₀) * r₀ < ‖(p.1 : Euc2)‖
      · exact Or.inr (by simpa [handleToEuc4] using hgt)
      · left; exact hWg_sub (Or.inr (hKout_of_band p (by nlinarith) (not_lt.mp hgt)))
  have hFtot_class : ∀ p ∈ P_tot,
      (‖(p.1 : Euc2)‖ ≤ (1 - δ) * r₀ ∧
        F_tot (handleToEuc4 p) = G_in.stage.baseMap (affDisc4DInv 0 r₀ (handleToEuc4 p)) ∧
        F_tot (handleToEuc4 p) ∈ G_in.stage.baseMap '' K_in) ∨
      ((1 - δ) * r₀ < ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ ≤ r₀ ∧ F_tot (handleToEuc4 p) ∈ V_use) ∨
      (r₀ < ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < (1 + ε₀) * r₀ ∧ F_tot (handleToEuc4 p) ∈ F_out '' K_out_std) ∨
      ((1 + ε₀) * r₀ ≤ ‖(p.1 : Euc2)‖ ∧ F_tot (handleToEuc4 p) = C_r.disc.extMap (handleToEuc4 p)) := by
    intro p hp
    by_cases hlt : ‖(p.1 : Euc2)‖ < (1 + ε₀) * r₀
    · have hF_eq : F_tot (handleToEuc4 p) = F_g (affDisc4DInv 0 r₀ (handleToEuc4 p)) := by
        dsimp only [F_tot]; split_ifs with hc; rfl
        exact absurd (by simpa [handleToEuc4] using hlt) hc
      by_cases h1 : ‖(p.1 : Euc2)‖ ≤ (1 - δ) * r₀
      · left; refine ⟨h1, ?_, ?_⟩
        · rw [hF_eq, hFg_in _ (hWg_sub (Or.inl (hPtot_in p hp (by nlinarith))))]
          simp only [affDisc4DInv, sub_zero, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
            Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, inv_mul_eq_div, div_le_iff₀ hr₀_pos]; exact h1
        · rw [hF_eq, hFg_in _ (hWg_sub (Or.inl (hPtot_in p hp (by nlinarith))))]
          · exact ⟨_, hPtot_in p hp (by nlinarith), rfl⟩
          · simp only [affDisc4DInv, sub_zero, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
              Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, inv_mul_eq_div, div_le_iff₀ hr₀_pos]; exact h1
      · push Not at h1
        by_cases h2 : ‖(p.1 : Euc2)‖ ≤ r₀
        · right; left; refine ⟨h1, h2, ?_⟩
          rw [hF_eq]
          exact hFg_V _
            (by simp only [affDisc4DInv, sub_zero, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
              Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, inv_mul_eq_div, le_div_iff₀ hr₀_pos]; exact h1.le)
            (by simp only [affDisc4DInv, sub_zero, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
              Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, inv_mul_eq_div, div_le_one hr₀_pos]; exact h2)
            (by simpa [affDisc4DInv, handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
        · push Not at h2
          right; right; left; refine ⟨h2, hlt, ?_⟩
          rw [hF_eq]
          exact hFg_out_img _
            (by simp only [affDisc4DInv, sub_zero, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
              Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, inv_mul_eq_div, one_le_div hr₀_pos]; exact h2.le)
            (by simp only [affDisc4DInv, sub_zero, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
              Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, inv_mul_eq_div, div_le_iff₀ hr₀_pos]; exact hlt.le)
            (by simpa [affDisc4DInv, handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
    · push Not at hlt; right; right; right
      exact ⟨hlt, by
        dsimp only [F_tot]; split_ifs with hc
        · exact absurd (by simpa [handleToEuc4] using hc) (not_lt.mpr hlt)
        · rfl⟩
  have hFtot_inj : Set.InjOn F_tot (handleToEuc4 '' P_tot) := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    by_cases h1 : ‖(p₁.1 : Euc2)‖ < (1 + ε₀) * r₀
    · by_cases h2 : ‖(p₂.1 : Euc2)‖ < (1 + ε₀) * r₀
      · have hEqg : F_g (affDisc4DInv 0 r₀ (handleToEuc4 p₁)) = F_g (affDisc4DInv 0 r₀ (handleToEuc4 p₂)) := by
          simpa [F_tot, handleToEuc4, h1, h2] using hEq
        have hm : ∀ p, p ∈ P_tot → ‖(p.1 : Euc2)‖ < (1 + ε₀) * r₀ →
            affDisc4DInv 0 r₀ (handleToEuc4 p) ∈ K_in ∪ K_out_std := fun p hp hlt => by
          by_cases hle : ‖(p.1 : Euc2)‖ ≤ r₀
          · exact Or.inl (hPtot_in p hp hle)
          · exact Or.inr (hKout_of_band p (not_le.mp hle).le hlt.le)
        have hI := hFg_inj (hm p₁ hp₁ h1) (hm p₂ hp₂ h2) hEqg
        have hA := congrArg (affDisc4D 0 r₀) hI
        rwa [affDisc4D_rightInv 0 hr₀_pos.ne', affDisc4D_rightInv 0 hr₀_pos.ne'] at hA
      · push Not at h2; exfalso
        have hp2_far : C_r.disc.extMap (handleToEuc4 p₂) ∈ K_far := ⟨p₂, h2, (C_r.disc.extMap_eq p₂).symm⟩
        have hp2_eq : F_tot (handleToEuc4 p₂) = C_r.disc.extMap (handleToEuc4 p₂) := by
          dsimp only [F_tot]; split_ifs with hc
          · exact absurd (by simpa [handleToEuc4] using hc) (not_lt.mpr h2)
          · rfl
        rcases hFtot_class p₁ hp₁ with ⟨h1l, h1eq, h1G⟩ | ⟨_, _, h1V⟩ | ⟨_, _, h1O⟩ | ⟨hfar, _⟩
        · have hInAnn : G_in.stage.baseMap (affDisc4DInv 0 r₀ (handleToEuc4 p₁)) ∈ AnnImgR := by
            rw [← h1eq, hEq, hp2_eq, C_r.disc.extMap_eq]
            exact ⟨p₂, show r₀ ≤ ‖(p₂.1 : Euc2)‖ by nlinarith [hε₀_pos, hr₀_pos], rfl⟩
          have hInBody : G_in.stage.baseMap (affDisc4DInv 0 r₀ (handleToEuc4 p₁)) ∈ SmoothModelGrope4D.bodyCarrier G_in :=
            Or.inl (Or.inl (by rw [G_in.stage.thickening_eq]; exact Or.inl (h1eq ▸ h1G)))
          have hBdy : G_in.stage.baseMap (affDisc4DInv 0 r₀ (handleToEuc4 p₁)) ∈ Set.range b_in.map :=
            hGin_inter_annR ▸ ⟨hInBody, hInAnn⟩
          rcases hBdy with ⟨q, hq⟩
          rw [← G_in.stage.agrees_b q] at hq
          have hq_pb : q.1 ∈ puncturedDiscBase g hg := fun l => by
            by_contra hltl; push Not at hltl
            have := punctureBall_norm_lt_quarter hg l hltl.le
            rw [mem_sphere_zero_iff_norm.mp q.2] at this; linarith
          have hEqE := G_in.stage.injOn_base (hPtot_in p₁ hp₁ (by nlinarith)) ⟨q.1, hq_pb, rfl⟩ hq.symm
          have h1n : ‖(euc4ToEuc2Prod (affDisc4DInv 0 r₀ (handleToEuc4 p₁))).1‖ = 1 := by
            rw [hEqE]; simpa [handleToEuc4] using mem_sphere_zero_iff_norm.mp q.2
          simp only [affDisc4DInv, sub_zero, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
            Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, inv_mul_eq_div, div_eq_one_iff_eq hr₀_pos.ne'] at h1n
          nlinarith
        · exact h1V.2 (Or.inl (Or.inl (Or.inl (hEq ▸ hp2_eq ▸ hp2_far))))
        · rcases h1O with ⟨w, hw, hwEq⟩
          have hEqC := hUC_inj (hKann_UC (hAff_Kout_sub ⟨w, hw, rfl⟩))
            (hKann_UC ⟨p₂, show r₀ ≤ ‖(p₂.1 : Euc2)‖ by nlinarith, rfl⟩) (hwEq.trans (hEq.trans hp2_eq))
          have hnw : ‖(p₂.1 : Euc2)‖ = r₀ * ‖(euc4ToEuc2Prod w).1‖ := by
            have := congrArg (fun z => ‖(euc4ToEuc2Prod z).1‖) hEqC.symm
            simpa [affDisc4D, handleToEuc4, norm_smul, abs_of_pos hr₀_pos] using this
          have hle2 : ‖(p₂.1 : Euc2)‖ ≤ (1 + ε₀) * r₀ := by rw [hnw]; nlinarith [hw.2.1]
          have hmem2 := hKout_of_band p₂ (by nlinarith) hle2
          have h2g : F_g (affDisc4DInv 0 r₀ (handleToEuc4 p₂)) = C_r.disc.extMap (handleToEuc4 p₂) := by
            rw [hFg_out _ (hWg_sub (Or.inr hmem2))]
            · change C_r.disc.extMap (affDisc4D 0 r₀ (affDisc4DInv 0 r₀ (handleToEuc4 p₂))) = _
              rw [affDisc4D_rightInv 0 hr₀_pos.ne']
            · simp only [affDisc4DInv, sub_zero, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
                Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, inv_mul_eq_div, le_div_iff₀ hr₀_pos]; nlinarith
          have hmem1 : affDisc4DInv 0 r₀ (handleToEuc4 p₁) ∈ K_in ∪ K_out_std := by
            by_cases hle1 : ‖(p₁.1 : Euc2)‖ ≤ r₀
            · exact Or.inl (hPtot_in p₁ hp₁ hle1)
            · exact Or.inr (hKout_of_band p₁ (not_le.mp hle1).le h1.le)
          have hEqI := hFg_inj hmem1 (Or.inr hmem2) (by
            have : F_tot (handleToEuc4 p₁) = F_g (affDisc4DInv 0 r₀ (handleToEuc4 p₁)) := by
              dsimp only [F_tot]; split_ifs with hc; rfl
              exact absurd (by simpa [handleToEuc4] using h1) hc
            rw [← this, hEq, hp2_eq, h2g])
          have hA := congrArg (affDisc4D 0 r₀) hEqI
          rw [affDisc4D_rightInv 0 hr₀_pos.ne', affDisc4D_rightInv 0 hr₀_pos.ne'] at hA
          have hpEq := isEmbedding_handleToEuc4.injective hA
          subst hpEq; linarith
        · linarith
    · push Not at h1
      by_cases h2 : ‖(p₂.1 : Euc2)‖ < (1 + ε₀) * r₀
      · exfalso
        have hp1_far : C_r.disc.extMap (handleToEuc4 p₁) ∈ K_far := ⟨p₁, h1, (C_r.disc.extMap_eq p₁).symm⟩
        have hp1_eq : F_tot (handleToEuc4 p₁) = C_r.disc.extMap (handleToEuc4 p₁) := by
          dsimp only [F_tot]; split_ifs with hc
          · exact absurd (by simpa [handleToEuc4] using hc) (not_lt.mpr h1)
          · rfl
        rcases hFtot_class p₂ hp₂ with ⟨h2l, h2eq, h2G⟩ | ⟨_, _, h2V⟩ | ⟨_, _, h2O⟩ | ⟨hfar, _⟩
        · have hInAnn : G_in.stage.baseMap (affDisc4DInv 0 r₀ (handleToEuc4 p₂)) ∈ AnnImgR := by
            rw [← h2eq, ← hEq, hp1_eq, C_r.disc.extMap_eq]
            exact ⟨p₁, show r₀ ≤ ‖(p₁.1 : Euc2)‖ by nlinarith [hε₀_pos, hr₀_pos], rfl⟩
          have hInBody : G_in.stage.baseMap (affDisc4DInv 0 r₀ (handleToEuc4 p₂)) ∈ SmoothModelGrope4D.bodyCarrier G_in :=
            Or.inl (Or.inl (by rw [G_in.stage.thickening_eq]; exact Or.inl (h2eq ▸ h2G)))
          have hBdy : G_in.stage.baseMap (affDisc4DInv 0 r₀ (handleToEuc4 p₂)) ∈ Set.range b_in.map :=
            hGin_inter_annR ▸ ⟨hInBody, hInAnn⟩
          rcases hBdy with ⟨q, hq⟩
          rw [← G_in.stage.agrees_b q] at hq
          have hq_pb : q.1 ∈ puncturedDiscBase g hg := fun l => by
            by_contra hltl; push Not at hltl
            have := punctureBall_norm_lt_quarter hg l hltl.le
            rw [mem_sphere_zero_iff_norm.mp q.2] at this; linarith
          have hEqE := G_in.stage.injOn_base (hPtot_in p₂ hp₂ (by nlinarith)) ⟨q.1, hq_pb, rfl⟩ hq.symm
          have h2n : ‖(euc4ToEuc2Prod (affDisc4DInv 0 r₀ (handleToEuc4 p₂))).1‖ = 1 := by
            rw [hEqE]; simpa [handleToEuc4] using mem_sphere_zero_iff_norm.mp q.2
          simp only [affDisc4DInv, sub_zero, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
            Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, inv_mul_eq_div, div_eq_one_iff_eq hr₀_pos.ne'] at h2n
          nlinarith
        · exact h2V.2 (Or.inl (Or.inl (Or.inl (hEq.symm ▸ hp1_eq ▸ hp1_far))))
        · rcases h2O with ⟨w, hw, hwEq⟩
          have hEqC := hUC_inj (hKann_UC (hAff_Kout_sub ⟨w, hw, rfl⟩))
            (hKann_UC ⟨p₁, show r₀ ≤ ‖(p₁.1 : Euc2)‖ by nlinarith, rfl⟩) (hwEq.trans (hEq.symm.trans hp1_eq))
          have hnw : ‖(p₁.1 : Euc2)‖ = r₀ * ‖(euc4ToEuc2Prod w).1‖ := by
            have := congrArg (fun z => ‖(euc4ToEuc2Prod z).1‖) hEqC.symm
            simpa [affDisc4D, handleToEuc4, norm_smul, abs_of_pos hr₀_pos] using this
          have hle1 : ‖(p₁.1 : Euc2)‖ ≤ (1 + ε₀) * r₀ := by rw [hnw]; nlinarith [hw.2.1]
          have hmem1 := hKout_of_band p₁ (by nlinarith) hle1
          have h1g : F_g (affDisc4DInv 0 r₀ (handleToEuc4 p₁)) = C_r.disc.extMap (handleToEuc4 p₁) := by
            rw [hFg_out _ (hWg_sub (Or.inr hmem1))]
            · change C_r.disc.extMap (affDisc4D 0 r₀ (affDisc4DInv 0 r₀ (handleToEuc4 p₁))) = _
              rw [affDisc4D_rightInv 0 hr₀_pos.ne']
            · simp only [affDisc4DInv, sub_zero, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
                Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, inv_mul_eq_div, le_div_iff₀ hr₀_pos]; nlinarith
          have hmem2 : affDisc4DInv 0 r₀ (handleToEuc4 p₂) ∈ K_in ∪ K_out_std := by
            by_cases hle2 : ‖(p₂.1 : Euc2)‖ ≤ r₀
            · exact Or.inl (hPtot_in p₂ hp₂ hle2)
            · exact Or.inr (hKout_of_band p₂ (not_le.mp hle2).le h2.le)
          have hEqI := hFg_inj hmem2 (Or.inr hmem1) (by
            have : F_tot (handleToEuc4 p₂) = F_g (affDisc4DInv 0 r₀ (handleToEuc4 p₂)) := by
              dsimp only [F_tot]; split_ifs with hc; rfl
              exact absurd (by simpa [handleToEuc4] using h2) hc
            rw [← this, hEq.symm, hp1_eq, h1g])
          have hA := congrArg (affDisc4D 0 r₀) hEqI
          rw [affDisc4D_rightInv 0 hr₀_pos.ne', affDisc4D_rightInv 0 hr₀_pos.ne'] at hA
          have hpEq := isEmbedding_handleToEuc4.injective hA
          subst hpEq; linarith
        · linarith
      · push Not at h2
        have hEqC : C_r.disc.extMap (handleToEuc4 p₁) = C_r.disc.extMap (handleToEuc4 p₂) := by
          simpa [F_tot, handleToEuc4, not_lt.mpr h1, not_lt.mpr h2] using hEq
        exact hKann_inj ⟨p₁, show r₀ ≤ ‖(p₁.1 : Euc2)‖ by nlinarith, rfl⟩
          ⟨p₂, show r₀ ≤ ‖(p₂.1 : Euc2)‖ by nlinarith, rfl⟩ hEqC
  have hFtot_K : Disjoint (F_tot '' (handleToEuc4 '' P_tot)) K := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ hyK
    rcases hFtot_class p hp with ⟨_, _, hG⟩ | ⟨_, _, hV⟩ | ⟨_, _, hO⟩ | ⟨_, hC⟩
    · exact Set.disjoint_left.mp G_in.stage.toThickened.disjoint_K (by rw [G_in.stage.thickening_eq]; exact Or.inl hG) hyK
    · exact Set.disjoint_left.mp hVseam_K hV.1 hyK
    · rcases hO with ⟨w, hw, hwEq⟩
      rcases hAff_Kout_sub ⟨w, hw, rfl⟩ with ⟨q, -, hq⟩
      exact Set.disjoint_left.mp C_r.disc.disjoint_K ⟨q, by rw [← C_r.disc.extMap_eq q, hq]; exact hwEq⟩ hyK
    · rw [hC, C_r.disc.extMap_eq] at hyK; exact Set.disjoint_left.mp C_r.disc.disjoint_K ⟨p, rfl⟩ hyK
  have hFtot_b : ∀ p : attachingRegion, F_tot (handleToEuc4 p.1) = b.map p := fun p => by
    have h1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hge : ¬ ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖ < (1 + ε₀) * r₀ := by
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, h1]; linarith
    dsimp only [F_tot]; simp only [hge, ↓reduceIte, C_r.disc.extMap_eq, C_r.disc.agrees_boundary]
  have hFtot_near_punc : ∀ (j : Fin g) (p : StandardHandle), ‖(p.1 : Euc2) - uP j‖ = δP j →
      F_tot (handleToEuc4 p) = G_in.stage.baseMap (affDisc4DInv 0 r₀ (handleToEuc4 p)) := fun j p hp => by
    have hnorm : ‖(p.1 : Euc2)‖ < (1 / 4 : ℝ) * r₀ := by
      have htri := norm_add_le ((p.1 : Euc2) - uP j) (uP j)
      rw [sub_add_cancel, hp] at htri
      have h4 := punctureCenter_norm_add_radius_lt_quarter hg j
      have hu : ‖uP j‖ = r₀ * ‖punctureCenter g j‖ := by dsimp [uP]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]
      dsimp only [δP] at htri; rw [hu] at htri; nlinarith
    have hp_tot : p ∈ P_tot := fun j' => by
      by_cases hjj : j' = j
      · subst hjj; exact hp.ge
      · have hsep := huP_disj hjj
        have htri := norm_sub_le ((p.1 : Euc2) - uP j') ((p.1 : Euc2) - uP j)
        have hsub : (p.1 : Euc2) - uP j' - ((p.1 : Euc2) - uP j) = uP j - uP j' := by abel
        rw [hsub, norm_sub_rev, hp] at htri; linarith
    rcases hFtot_class p hp_tot with ⟨_, hEq, _⟩ | ⟨hgt, _, _⟩ | ⟨hgt, _, _⟩ | ⟨hge, _⟩
    · exact hEq
    · nlinarith
    · nlinarith
    · nlinarith
  have hseam_glue : ∀ (j : Fin g) (p : attachingRegion),
      F_tot (handleToEuc4 (⟨uP j + δP j • (p.1.1 : Euc2), by
        rw [mem_closedBall_zero_iff]
        have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
        calc ‖uP j + δP j • (p.1.1 : Euc2)‖ ≤ ‖uP j‖ + ‖δP j • (p.1.1 : Euc2)‖ := norm_add_le _ _
          _ = ‖uP j‖ + δP j := by congr 1; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδP0 j), hp1, mul_one]
          _ ≤ 1 := (huP_in j).le⟩, p.1.2)) =
      G_in.stage.torusMap j (torusThickMap
        (G_in.stage.seamParam j ⟨p.1.1.1, p.2⟩).1.1.1
        (G_in.stage.seamParam j ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1) := fun j p => by
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    let p0 : StandardHandle := (⟨uP j + δP j • (p.1.1 : Euc2), by
      rw [mem_closedBall_zero_iff]
      calc ‖uP j + δP j • (p.1.1 : Euc2)‖ ≤ ‖uP j‖ + ‖δP j • (p.1.1 : Euc2)‖ := norm_add_le _ _
        _ = ‖uP j‖ + δP j := by congr 1; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδP0 j), hp1, mul_one]
        _ ≤ 1 := (huP_in j).le⟩, p.1.2)
    have hps : ‖(p0.1 : Euc2) - uP j‖ = δP j := by
      change ‖(uP j + δP j • (p.1.1 : Euc2)) - uP j‖ = δP j
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hδP0 j),
        mem_sphere_zero_iff_norm.mp p.2, mul_one]
    rw [hFtot_near_punc j p0 hps]
    have harg : affDisc4DInv 0 r₀ (handleToEuc4 p0) = handleToEuc4 (punctureSeamMap g hg j p) := by
      simp only [affDisc4DInv, sub_zero, p0, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, punctureSeamMap, uP, δP]
      congr 1; apply Prod.ext
      · rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hr₀_pos.ne', one_smul]
        rw [← mul_assoc, inv_mul_cancel₀ hr₀_pos.ne', one_mul]
      · rfl
    rw [harg]; exact G_in.stage.seam_glue j p
  have hbase_inter_torus : ∀ j : Fin g,
      (F_tot '' (handleToEuc4 '' P_tot)) ∩ (G_in.stage.torusMap j '' modelPuncturedTorus4D) =
      F_tot '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - uP j‖ = δP j}) := fun j => by
    apply Subset.antisymm
    · rintro y ⟨⟨_, ⟨p, hp, rfl⟩, rfl⟩, hyT⟩
      have hT_in_Gin : G_in.stage.torusMap j '' modelPuncturedTorus4D ⊆ SmoothModelGrope4D.bodyCarrier G_in :=
        fun _ hy => Or.inl (Or.inl (by rw [G_in.stage.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hy⟩)))
      have hT_disj_Ann : Disjoint (G_in.stage.torusMap j '' modelPuncturedTorus4D) AnnImgR := by
        rw [Set.disjoint_left]; intro z hzT hzA
        exact Set.disjoint_left.mp (torusMap_disjoint_bdy G_in.stage j) hzT (hGin_inter_annR ▸ ⟨hT_in_Gin hzT, hzA⟩)
      rcases hFtot_class p hp with ⟨h1l, h1eq, h1G⟩ | ⟨_, _, h1V⟩ | ⟨_, _, h1O⟩ | ⟨hfar, h1C⟩
      · have hyI : F_tot (handleToEuc4 p) ∈
            (G_in.stage.baseMap '' K_in) ∩ (G_in.stage.torusMap j '' modelPuncturedTorus4D) := ⟨h1G, hyT⟩
        rw [G_in.stage.base_inter_torus j] at hyI
        rcases hyI with ⟨_, ⟨q, hqs, rfl⟩, hqEq⟩
        have hEqE := G_in.stage.injOn_base (hPtot_in p hp (by nlinarith))
          ⟨q, punctureSeam_subset_puncturedDiscBase hg j hqs, rfl⟩ (h1eq.symm.trans hqEq.symm)
        refine ⟨handleToEuc4 p, ⟨p, ?_, rfl⟩, rfl⟩
        have h1 : (q.1 : Euc2) = r₀⁻¹ • (p.1 : Euc2) := by
          have := congrArg (fun z => (euc4ToEuc2Prod z).1) hEqE.symm
          simpa [affDisc4DInv, handleToEuc4] using this
        have hseam : ‖r₀⁻¹ • (p.1 : Euc2) - punctureCenter g j‖ = punctureRadius g := by rw [← h1]; exact hqs
        have hEq2 : r₀⁻¹ • (p.1 : Euc2) - punctureCenter g j = r₀⁻¹ • ((p.1 : Euc2) - uP j) := by
          dsimp only [uP]; rw [smul_sub, smul_smul, inv_mul_cancel₀ hr₀_pos.ne', one_smul]
        rw [hEq2, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, inv_mul_eq_div, div_eq_iff hr₀_pos.ne'] at hseam
        change ‖(p.1 : Euc2) - uP j‖ = r₀ * punctureRadius g; linarith
      · exact (h1V.2 (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hyT⟩))))).elim
      · rcases h1O with ⟨w, hw, hwEq⟩
        rcases hAff_Kout_sub ⟨w, hw, rfl⟩ with ⟨q, hq, hqEq⟩
        exact (Set.disjoint_left.mp hT_disj_Ann hyT ⟨q, hq, by rw [← C_r.disc.extMap_eq q, hqEq]; exact hwEq⟩).elim
      · exact (Set.disjoint_left.mp hT_disj_Ann hyT ⟨p, show r₀ ≤ ‖(p.1 : Euc2)‖ by nlinarith [hε₀_pos, hr₀_pos], (C_r.disc.extMap_eq p).symm.trans h1C.symm⟩).elim
    · rintro _ ⟨_, ⟨p, hps, rfl⟩, rfl⟩
      have hp_tot : p ∈ P_tot := fun j' => by
        by_cases hjj : j' = j
        · subst hjj; exact hps.ge
        · have hsep := huP_disj hjj
          have htri := norm_sub_le ((p.1 : Euc2) - uP j') ((p.1 : Euc2) - uP j)
          have hsub : (p.1 : Euc2) - uP j' - ((p.1 : Euc2) - uP j) = uP j - uP j' := by abel
          rw [hsub, norm_sub_rev, hps] at htri; linarith
      refine ⟨⟨handleToEuc4 p, ⟨p, hp_tot, rfl⟩, rfl⟩, ?_⟩
      let θ : BoundaryS1 := ⟨(δP j)⁻¹ • ((p.1 : Euc2) - uP j),
        mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hδP0 j), hps, inv_mul_cancel₀ (hδP0 j).ne'])⟩
      let q_att : attachingRegion := ⟨(⟨θ.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp θ.2).le⟩, p.2), θ.2⟩
      have hp_eq : (⟨uP j + δP j • (q_att.1.1 : Euc2), by
        rw [mem_closedBall_zero_iff]
        have hq1 : ‖(q_att.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q_att.2
        calc ‖uP j + δP j • (q_att.1.1 : Euc2)‖ ≤ ‖uP j‖ + ‖δP j • (q_att.1.1 : Euc2)‖ := norm_add_le _ _
          _ = ‖uP j‖ + δP j := by congr 1; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδP0 j), hq1, mul_one]
          _ ≤ 1 := (huP_in j).le⟩, q_att.1.2) = p := by
        apply Prod.ext
        · apply Subtype.ext; change uP j + δP j • ((δP j)⁻¹ • ((p.1 : Euc2) - uP j)) = p.1.1
          rw [smul_smul, mul_inv_cancel₀ (hδP0 j).ne', one_smul, add_sub_cancel]
        · rfl
      rw [← hp_eq, hseam_glue j q_att]
      exact ⟨_, ⟨((G_in.stage.seamParam j ⟨q_att.1.1.1, q_att.2⟩).1, q_att.1.2),
        ⟨(G_in.stage.seamParam j ⟨q_att.1.1.1, q_att.2⟩).2.ge, trivial⟩, rfl⟩, rfl⟩
  have hseam_open : ∀ (j : Fin g) (p : StandardHandle),
      ‖(p.1 : Euc2) - uP j‖ = δP j → (p.2 : Euc2) ∈ OpenD2 →
      ∃ W : Set M, IsOpen W ∧ F_tot (handleToEuc4 p) ∈ W ∧
        W ⊆ F_tot '' (handleToEuc4 '' (handleInterior ∩ {q : StandardHandle | ∀ l : Fin g, δP l < ‖(q.1 : Euc2) - uP l‖})) ∪
          (G_in.stage.torusMap j '' modelPuncturedTorus4DInt) ∪
          F_tot '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc2) - uP j‖ = δP j} ∩ {q : StandardHandle | (q.2 : Euc2) ∈ OpenD2})) := by
    intro j p hps hpv
    have hnorm : ‖(p.1 : Euc2)‖ < (1 / 4 : ℝ) * r₀ := by
      have htri := norm_add_le ((p.1 : Euc2) - uP j) (uP j)
      rw [sub_add_cancel, hps] at htri
      have h4 := punctureCenter_norm_add_radius_lt_quarter hg j
      have hu : ‖uP j‖ = r₀ * ‖punctureCenter g j‖ := by dsimp [uP]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]
      dsimp only [δP] at htri; rw [hu] at htri; nlinarith
    let q0 : StandardHandle :=
      (⟨r₀⁻¹ • p.1.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, inv_mul_eq_div, div_le_one hr₀_pos]; linarith)⟩, p.2)
    have hq0_s : q0 ∈ punctureSeam g j := by
      change ‖r₀⁻¹ • p.1.1 - punctureCenter g j‖ = punctureRadius g
      have hEq : r₀⁻¹ • p.1.1 - punctureCenter g j = r₀⁻¹ • (p.1.1 - uP j) := by
        dsimp only [uP]; rw [smul_sub, smul_smul, inv_mul_cancel₀ hr₀_pos.ne', one_smul]
      rw [hEq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, hps, inv_mul_eq_div]
      dsimp only [δP]; exact mul_div_cancel_left₀ _ hr₀_pos.ne'
    have hmem_int : F_tot (handleToEuc4 p) ∈ G_in.stage.toThickened.intSet := by
      rw [hFtot_near_punc j p hps, G_in.stage.intSet_eq]
      right; exact mem_iUnion.mpr ⟨j, handleToEuc4 q0, ⟨q0, ⟨hq0_s, hpv⟩, rfl⟩, by simp [affDisc4DInv, handleToEuc4, q0]⟩
    let Z_bad : Set M :=
      (G_in.stage.baseMap '' (handleToEuc4 '' (puncturedDiscBase g hg ∩ {q : StandardHandle | 1 - δ ≤ ‖(q.1 : Euc2)‖}))) ∪
      (⋃ (j' : Fin g) (_ : j' ≠ j), G_in.stage.torusMap j' '' modelPuncturedTorus4D)
    have hZbad_cl : IsClosed Z_bad :=
      (((isCompact_puncturedDiscBase g hg).inter_right
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm)).image
        isEmbedding_handleToEuc4.continuous |>.image_of_continuousOn
          (G_in.stage.contMDiffOn_baseMap.continuousOn.mono ((image_mono inter_subset_left).trans G_in.stage.base_subset_dom))).isClosed.union
        (isClosed_iUnion_of_finite fun j' => isClosed_iUnion_of_finite fun _ =>
          (step1_isCompact_modelPuncturedTorus4D.image_of_continuousOn
            ((G_in.stage.contMDiffOn_torusMap j').continuousOn.mono (G_in.stage.torus_subset_dom j'))).isClosed)
    refine ⟨G_in.stage.toThickened.intSet \ Z_bad, G_in.stage.toThickened.isOpen_intSet.sdiff hZbad_cl, ⟨hmem_int, ?_⟩, ?_⟩
    · rintro (⟨_, ⟨r, ⟨hr_pb, hr_ge⟩, rfl⟩, hEq⟩ | hT')
      · rw [hFtot_near_punc j p hps] at hEq
        have harg : affDisc4DInv 0 r₀ (handleToEuc4 p) = handleToEuc4 q0 := by simp [affDisc4DInv, handleToEuc4, q0]
        rw [harg] at hEq
        have hrq := isEmbedding_handleToEuc4.injective
          (G_in.stage.injOn_base ⟨r, hr_pb, rfl⟩ ⟨q0, punctureSeam_subset_puncturedDiscBase hg j hq0_s, rfl⟩ hEq)
        have hlt : ‖(q0.1 : Euc2)‖ < 1 / 4 := punctureBall_norm_lt_quarter hg j hq0_s.le
        have hge' : 1 - δ ≤ ‖(q0.1 : Euc2)‖ := by rw [← hrq]; exact hr_ge
        linarith [hδ8]
      · rcases mem_iUnion₂.mp hT' with ⟨j', hjj', hj'⟩
        rw [hFtot_near_punc j p hps] at hj'
        have harg : affDisc4DInv 0 r₀ (handleToEuc4 p) = handleToEuc4 q0 := by simp [affDisc4DInv, handleToEuc4, q0]
        rw [harg] at hj'
        have hmem_j : G_in.stage.baseMap (handleToEuc4 q0) ∈ G_in.stage.torusMap j '' modelPuncturedTorus4D := by
          have hI : G_in.stage.baseMap (handleToEuc4 q0) ∈
              (G_in.stage.baseMap '' K_in) ∩ (G_in.stage.torusMap j '' modelPuncturedTorus4D) := by
            rw [G_in.stage.base_inter_torus j]; exact ⟨handleToEuc4 q0, ⟨q0, hq0_s, rfl⟩, rfl⟩
          exact hI.2
        exact Set.disjoint_left.mp (G_in.stage.torus_pw_disjoint hjj') hj' hmem_j
    · rintro y ⟨hyInt, hynZ⟩
      rw [G_in.stage.intSet_eq] at hyInt
      rcases hyInt with (⟨_, ⟨q, ⟨⟨hq1, hq2⟩, hqr⟩, rfl⟩, rfl⟩ | hyT) | hyS
      · have hq_lt : ‖(q.1 : Euc2)‖ < 1 - δ := by
          by_contra hge; push Not at hge
          exact hynZ (Or.inl ⟨handleToEuc4 q, ⟨q, ⟨fun l => (hqr l).le, hge⟩, rfl⟩, rfl⟩)
        let p' : StandardHandle :=
          (⟨r₀ • q.1.1, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]; nlinarith [mem_closedBall_zero_iff.mp q.1.2])⟩, q.2)
        have hp'_tot : p' ∈ P_tot := fun l => by
          change r₀ * punctureRadius g ≤ ‖r₀ • q.1.1 - r₀ • punctureCenter g l‖
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]
          nlinarith [(hqr l).le]
        have hp'_eq : F_tot (handleToEuc4 p') = G_in.stage.baseMap (handleToEuc4 q) := by
          rcases hFtot_class p' hp'_tot with ⟨_, hEq, _⟩ | ⟨hgt, _, _⟩ | ⟨hgt, _, _⟩ | ⟨hge, _⟩
          · rw [hEq]; congr 1; simp [affDisc4DInv, handleToEuc4, p', smul_smul, inv_mul_cancel₀ hr₀_pos.ne']
          · have : ‖(p'.1 : Euc2)‖ = r₀ * ‖(q.1 : Euc2)‖ := by dsimp [p']; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]
            nlinarith
          · have : ‖(p'.1 : Euc2)‖ = r₀ * ‖(q.1 : Euc2)‖ := by dsimp [p']; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]
            nlinarith
          · have : ‖(p'.1 : Euc2)‖ = r₀ * ‖(q.1 : Euc2)‖ := by dsimp [p']; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]
            nlinarith
        left; left; refine ⟨handleToEuc4 p', ⟨p', ⟨⟨mem_ball_zero_iff.mpr (by
          change ‖r₀ • q.1.1‖ < 1; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]; nlinarith [mem_ball_zero_iff.mp hq1]), hq2⟩,
          fun l => by
            change r₀ * punctureRadius g < ‖r₀ • q.1.1 - r₀ • punctureCenter g l‖
            rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]; nlinarith [hqr l]⟩, rfl⟩, hp'_eq⟩
      · rcases mem_iUnion.mp hyT with ⟨j', hj'⟩
        by_cases hjj : j' = j
        · subst hjj; exact Or.inl (Or.inr hj')
        · exfalso; apply hynZ; right; refine mem_iUnion₂.mpr ⟨j', hjj, ?_⟩
          rcases hj' with ⟨_, ⟨q, ⟨hq, -⟩, rfl⟩, rfl⟩
          exact ⟨_, ⟨q, ⟨show (1 / 16 : ℝ) ≤ _ from le_of_lt hq, trivial⟩, rfl⟩, rfl⟩
      · rcases mem_iUnion.mp hyS with ⟨j', _, ⟨q, ⟨hqs, hqv⟩, rfl⟩, rfl⟩
        by_cases hjj : j' = j
        · subst hjj
          let p' : StandardHandle :=
            (⟨r₀ • q.1.1, mem_closedBall_zero_iff.mpr (by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]; nlinarith [mem_closedBall_zero_iff.mp q.1.2])⟩, q.2)
          have hp'_s : ‖(p'.1 : Euc2) - uP j'‖ = δP j' := by
            change ‖r₀ • q.1.1 - r₀ • punctureCenter g j'‖ = r₀ * punctureRadius g
            rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos, hqs]
          right; refine ⟨handleToEuc4 p', ⟨p', ⟨hp'_s, hqv⟩, rfl⟩, ?_⟩
          rw [hFtot_near_punc j' p' hp'_s]
          congr 1; simp [affDisc4DInv, handleToEuc4, p', smul_smul, inv_mul_cancel₀ hr₀_pos.ne']
        · exfalso; apply hynZ; right; refine mem_iUnion₂.mpr ⟨j', hjj, ?_⟩
          have hI : G_in.stage.baseMap (handleToEuc4 q) ∈
              (G_in.stage.baseMap '' K_in) ∩ (G_in.stage.torusMap j' '' modelPuncturedTorus4D) := by
            rw [G_in.stage.base_inter_torus j']; exact ⟨handleToEuc4 q, ⟨q, hqs, rfl⟩, rfl⟩
          exact hI.2
  let hS := SmoothModelSurfaceStage4D.ofMultiPuncturedBase hg uP δP hδP0 huP_in huP_disj
    F_tot U_tot hUtot_o hFtot_cd hFtot_bij hFtot_dom hFtot_inj hFtot_K hFtot_b
    G_in.stage.torusMap G_in.stage.torusOpenDom G_in.stage.isOpen_torusOpenDom
    G_in.stage.contMDiffOn_torusMap G_in.stage.bij_fderiv_torusMap G_in.stage.torus_subset_dom
    G_in.stage.injOn_torus G_in.stage.torus_pw_disjoint
    (fun j => G_in.stage.toThickened.disjoint_K.mono_left (by
      rw [G_in.stage.thickening_eq]; exact (subset_iUnion (fun l => G_in.stage.torusMap l '' modelPuncturedTorus4D) j).trans subset_union_right))
    G_in.stage.seamParam hseam_glue hbase_inter_torus hseam_open
  let S_out : SmoothModelSurfaceStage4D b := hS.1
  obtain ⟨hG_eq, hS_thick, hS_basisA, hS_basisB⟩ := hS.2
  let R_col : ℝ := max (max (15 / 16) ((1 + ε₀) * r₀)) r₂
  have hRcol_lt : R_col < 1 := max_lt (max_lt (by norm_num) hcol_lt1) hr₂1
  have hSout_col : ∀ z : Euc4, R_col < ‖(euc4ToEuc2Prod z).1‖ →
      S_out.baseMap z = C.disc.extMap z := fun z hz => by
    have h15 : 15 / 16 ≤ ‖(euc4ToEuc2Prod z).1‖ := ((le_max_left _ _).trans (le_max_left _ _)).trans hz.le
    have hgt : (1 + ε₀) * r₀ < ‖(euc4ToEuc2Prod z).1‖ :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hz
    have hr2 : r₂ ≤ ‖(euc4ToEuc2Prod z).1‖ := (le_max_right _ _).trans hz.le
    have h1 := ofMultiPuncturedBase_baseMap_eq_on_collar_ST hg uP δP hδP0 huP_in huP_half huP_disj
      F_tot U_tot hUtot_o hFtot_cd hFtot_bij hFtot_dom hFtot_inj hFtot_K hFtot_b
      G_in.stage.torusMap G_in.stage.torusOpenDom G_in.stage.isOpen_torusOpenDom
      G_in.stage.contMDiffOn_torusMap G_in.stage.bij_fderiv_torusMap G_in.stage.torus_subset_dom
      G_in.stage.injOn_torus G_in.stage.torus_pw_disjoint
      (fun j => G_in.stage.toThickened.disjoint_K.mono_left (by
        rw [G_in.stage.thickening_eq]; exact (subset_iUnion (fun l => G_in.stage.torusMap l '' modelPuncturedTorus4D) j).trans subset_union_right))
      G_in.stage.seamParam hseam_glue hbase_inter_torus hseam_open h15
    have h2 : S_out.baseMap z = C_r.disc.extMap z := h1.trans (by
      dsimp only [F_tot]; split_ifs with hc
      · exact absurd hc (not_lt.mpr hgt.le)
      · rfl)
    exact h2.trans (hCr_out_eq z hr2)
  have hEq_bA : ∀ j : Fin S_out.toThickened.genus,
      G_in.stage.toThickened.basisA (j.cast hG_eq) = S_out.toThickened.basisA j := fun j => by
    cases hB1 : G_in.stage.toThickened.basisA (j.cast hG_eq)
    cases hB2 : S_out.toThickened.basisA j
    congr 1; funext p
    have h1 := hS_basisA (j.cast hG_eq) p
    have hcast : (j.cast hG_eq).cast hG_eq.symm = j := by ext; simp
    rw [hcast, hB2] at h1
    have h2 := G_in.stage.basisA_eq (j.cast hG_eq) p
    rw [hB1] at h2
    exact h2.trans h1.symm
  have hEq_bB : ∀ j : Fin S_out.toThickened.genus,
      G_in.stage.toThickened.basisB (j.cast hG_eq) = S_out.toThickened.basisB j := fun j => by
    cases hB1 : G_in.stage.toThickened.basisB (j.cast hG_eq)
    cases hB2 : S_out.toThickened.basisB j
    congr 1; funext p
    have h1 := hS_basisB (j.cast hG_eq) p
    have hcast : (j.cast hG_eq).cast hG_eq.symm = j := by ext; simp
    rw [hcast, hB2] at h1
    have h2 := G_in.stage.basisB_eq (j.cast hG_eq) p
    rw [hB1] at h2
    exact h2.trans h1.symm
  let cA : ∀ j : Fin S_out.toThickened.genus, SmoothModelGrope4D (S_out.toThickened.basisA j) a :=
    fun j => hEq_bA j ▸ G_in.childA (j.cast hG_eq)
  let cB : ∀ j : Fin S_out.toThickened.genus, SmoothModelGrope4D (S_out.toThickened.basisB j) a :=
    fun j => hEq_bB j ▸ G_in.childB (j.cast hG_eq)
  have hcA_body : ∀ j, SmoothModelGrope4D.bodyCarrier (cA j) =
      SmoothModelGrope4D.bodyCarrier (G_in.childA (j.cast hG_eq)) := fun j => eqRec_smoothModelGrope4D_bodyCarrier _ _
  have hcB_body : ∀ j, SmoothModelGrope4D.bodyCarrier (cB j) =
      SmoothModelGrope4D.bodyCarrier (G_in.childB (j.cast hG_eq)) := fun j => eqRec_smoothModelGrope4D_bodyCarrier _ _
  have hcA_caps : ∀ j, SmoothModelGrope4D.capsCarrier (cA j) =
      SmoothModelGrope4D.capsCarrier (G_in.childA (j.cast hG_eq)) := fun j => eqRec_smoothModelGrope4D_capsCarrier _ _
  have hcB_caps : ∀ j, SmoothModelGrope4D.capsCarrier (cB j) =
      SmoothModelGrope4D.capsCarrier (G_in.childB (j.cast hG_eq)) := fun j => eqRec_smoothModelGrope4D_capsCarrier _ _
  have hcA_open : ∀ j, SmoothModelGrope4D.openCapsCarrier (cA j) =
      SmoothModelGrope4D.openCapsCarrier (G_in.childA (j.cast hG_eq)) := fun j => eqRec_smoothModelGrope4D_openCapsCarrier _ _
  have hcB_open : ∀ j, SmoothModelGrope4D.openCapsCarrier (cB j) =
      SmoothModelGrope4D.openCapsCarrier (G_in.childB (j.cast hG_eq)) := fun j => eqRec_smoothModelGrope4D_openCapsCarrier _ _
  have hFtot_sub : F_tot '' (handleToEuc4 '' P_tot) ⊆
      (G_in.stage.baseMap '' K_in) ∪ AnnImgR ∪ V_use := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rcases hFtot_class p hp with ⟨_, _, hG⟩ | ⟨_, _, hV⟩ | ⟨_, _, hO⟩ | ⟨hfar, hC⟩
    · exact Or.inl (Or.inl hG)
    · exact Or.inr hV
    · rcases hO with ⟨w, hw, hwEq⟩
      rcases hAff_Kout_sub ⟨w, hw, rfl⟩ with ⟨q, hq, hqEq⟩
      exact Or.inl (Or.inr ⟨q, hq, by rw [← C_r.disc.extMap_eq q, hqEq]; exact hwEq⟩)
    · exact Or.inl (Or.inr ⟨p, show r₀ ≤ ‖(p.1 : Euc2)‖ by nlinarith [hε₀_pos, hr₀_pos], (C_r.disc.extMap_eq p).symm.trans hC.symm⟩)
  have hSthick_sub : S_out.toThickened.thickening ⊆ G_in.stage.toThickened.thickening ∪ AnnImgR ∪ V_use := by
    rw [hS_thick]; refine union_subset (hFtot_sub.trans ?_) ?_
    · refine union_subset (union_subset ?_ (subset_union_right.trans subset_union_left)) subset_union_right
      exact (G_in.stage.thickening_eq.symm ▸ subset_union_left).trans (subset_union_left.trans subset_union_left)
    · exact (G_in.stage.thickening_eq.symm ▸ subset_union_right).trans (subset_union_left.trans subset_union_left)
  have hch_disj_Ann_V : ∀ (j : Fin g) (side : Bool),
      Disjoint (if side then SmoothModelGrope4D.bodyCarrier (G_in.childB j)
        else SmoothModelGrope4D.bodyCarrier (G_in.childA j)) (AnnImgR ∪ V_use) := by
    intro j side; rw [Set.disjoint_left]; intro y hy hAV
    rcases hAV with hA | hV
    · have hyB : y ∈ SmoothModelGrope4D.bodyCarrier G_in := by
        cases side
        · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hy⟩))
        · exact Or.inr (mem_iUnion.mpr ⟨j, hy⟩)
      have hb : y ∈ Set.range b_in.map := hGin_inter_annR ▸ ⟨hyB, hA⟩
      have hSt : y ∈ G_in.stage.toThickened.thickening := G_in.stage.toThickened.bdry_subset hb
      cases side
      · exact Set.disjoint_left.mp (torusMap_disjoint_bdy G_in.stage j)
          (G_in.stage.basisA_subset_bdry j ((G_in.childA_inter_stage j).subset ⟨hy, hSt⟩)).1 hb
      · exact Set.disjoint_left.mp (torusMap_disjoint_bdy G_in.stage j)
          (G_in.stage.basisB_subset_bdry j ((G_in.childB_inter_stage j).subset ⟨hy, hSt⟩)).1 hb
    · cases side
      · exact hV.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hy⟩)))
      · exact hV.2 (Or.inr (mem_iUnion.mpr ⟨j, hy⟩))
  have hbody_sub : S_out.toThickened.thickening ∪
      (⋃ l : Fin S_out.toThickened.genus, SmoothModelGrope4D.bodyCarrier (cA l)) ∪
      (⋃ l : Fin S_out.toThickened.genus, SmoothModelGrope4D.bodyCarrier (cB l)) ⊆
      SmoothModelGrope4D.bodyCarrier G_in ∪ AnnImgR ∪ V_seam := by
    refine union_subset (union_subset ?_ ?_) ?_
    · exact hSthick_sub.trans (union_subset (union_subset
        ((subset_union_left.trans subset_union_left).trans (subset_union_left.trans subset_union_left))
        (subset_union_right.trans subset_union_left)) (sdiff_subset.trans subset_union_right))
    · exact iUnion_subset fun l => (hcA_body l).symm ▸
        (((subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier (G_in.childA r)) (l.cast hG_eq)).trans
          (subset_union_right.trans subset_union_left)).trans (subset_union_left.trans subset_union_left))
    · exact iUnion_subset fun l => (hcB_body l).symm ▸
        (((subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier (G_in.childB r)) (l.cast hG_eq)).trans
          subset_union_right).trans (subset_union_left.trans subset_union_left))
  let G_out : SmoothModelGrope4D b (a + 1) :=
    { stage := S_out
      childA := cA
      childB := cB
      childA_inter_stage := fun j => by
        apply Subset.antisymm
        · rintro y ⟨hyA, hyS⟩
          change y ∈ SmoothModelGrope4D.bodyCarrier (cA j) at hyA
          rw [hcA_body j] at hyA
          rcases hSthick_sub hyS with (hSt | hAnn) | hV
          · have hm := (G_in.childA_inter_stage (j.cast hG_eq)).subset ⟨hyA, hSt⟩
            rwa [hEq_bA j] at hm
          · exact (Set.disjoint_left.mp (hch_disj_Ann_V (j.cast hG_eq) false) hyA (Or.inl hAnn)).elim
          · exact (Set.disjoint_left.mp (hch_disj_Ann_V (j.cast hG_eq) false) hyA (Or.inr hV)).elim
        · exact subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (cA j)) (S_out.toThickened.basisA_subset j)
      childB_inter_stage := fun j => by
        apply Subset.antisymm
        · rintro y ⟨hyB, hyS⟩
          change y ∈ SmoothModelGrope4D.bodyCarrier (cB j) at hyB
          rw [hcB_body j] at hyB
          rcases hSthick_sub hyS with (hSt | hAnn) | hV
          · have hm := (G_in.childB_inter_stage (j.cast hG_eq)).subset ⟨hyB, hSt⟩
            rwa [hEq_bB j] at hm
          · exact (Set.disjoint_left.mp (hch_disj_Ann_V (j.cast hG_eq) true) hyB (Or.inl hAnn)).elim
          · exact (Set.disjoint_left.mp (hch_disj_Ann_V (j.cast hG_eq) true) hyB (Or.inr hV)).elim
        · exact subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (cB j)) (S_out.toThickened.basisB_subset j)
      child_body_pw := by
        rintro (j₁ | j₁) (j₂ | j₂) hne
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (cA j₁)) (SmoothModelGrope4D.bodyCarrier (cA j₂))
          rw [hcA_body j₁, hcA_body j₂]
          exact G_in.child_body_pw (show (Sum.inl (j₁.cast hG_eq) : Fin g ⊕ Fin g) ≠ Sum.inl (j₂.cast hG_eq) from
            fun h => hne (congrArg Sum.inl (by ext; simpa using congrArg Fin.val (Sum.inl.inj h))))
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (cA j₁)) (SmoothModelGrope4D.bodyCarrier (cB j₂))
          rw [hcA_body j₁, hcB_body j₂]; exact G_in.child_body_pw Sum.inl_ne_inr
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (cB j₁)) (SmoothModelGrope4D.bodyCarrier (cA j₂))
          rw [hcB_body j₁, hcA_body j₂]; exact G_in.child_body_pw Sum.inr_ne_inl
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (cB j₁)) (SmoothModelGrope4D.bodyCarrier (cB j₂))
          rw [hcB_body j₁, hcB_body j₂]
          exact G_in.child_body_pw (show (Sum.inr (j₁.cast hG_eq) : Fin g ⊕ Fin g) ≠ Sum.inr (j₂.cast hG_eq) from
            fun h => hne (congrArg Sum.inr (by ext; simpa using congrArg Fin.val (Sum.inr.inj h))))
      child_openCaps_disj_body := by
        rintro (j | j)
        · refine Disjoint.mono_right hbody_sub ?_
          change Disjoint (SmoothModelGrope4D.openCapsCarrier (cA j)) _
          rw [hcA_open j]
          have hsubO : SmoothModelGrope4D.openCapsCarrier (G_in.childA (j.cast hG_eq)) ⊆
              SmoothModelGrope4D.openCapsCarrier G_in :=
            (subset_iUnion (fun l => SmoothModelGrope4D.openCapsCarrier (G_in.childA l)) (j.cast hG_eq)).trans subset_union_left
          exact Disjoint.union_right (Disjoint.union_right
            (G_in.child_openCaps_disj_body (Sum.inl (j.cast hG_eq)))
            (hGin_open_disj_annR.mono_left hsubO))
            (hVseam_openCaps.symm.mono_left hsubO)
        · refine Disjoint.mono_right hbody_sub ?_
          change Disjoint (SmoothModelGrope4D.openCapsCarrier (cB j)) _
          rw [hcB_open j]
          have hsubO : SmoothModelGrope4D.openCapsCarrier (G_in.childB (j.cast hG_eq)) ⊆
              SmoothModelGrope4D.openCapsCarrier G_in :=
            (subset_iUnion (fun l => SmoothModelGrope4D.openCapsCarrier (G_in.childB l)) (j.cast hG_eq)).trans subset_union_right
          exact Disjoint.union_right (Disjoint.union_right
            (G_in.child_openCaps_disj_body (Sum.inr (j.cast hG_eq)))
            (hGin_open_disj_annR.mono_left hsubO))
            (hVseam_openCaps.symm.mono_left hsubO) }
  refine ⟨G_out, R_col, hRcol_lt, hSout_col,
    hbody_sub.trans (union_subset_union_left _ (union_subset_union_right _ hCr_ann_sub)), ?_, ?_⟩
  · ext y
    constructor
    · rintro (hA | hB)
      · rcases mem_iUnion.mp hA with ⟨j, hj⟩
        change y ∈ SmoothModelGrope4D.capsCarrier (cA j) at hj
        rw [hcA_caps j] at hj; exact Or.inl (mem_iUnion.mpr ⟨j.cast hG_eq, hj⟩)
      · rcases mem_iUnion.mp hB with ⟨j, hj⟩
        change y ∈ SmoothModelGrope4D.capsCarrier (cB j) at hj
        rw [hcB_caps j] at hj; exact Or.inr (mem_iUnion.mpr ⟨j.cast hG_eq, hj⟩)
    · rintro (hA | hB)
      · rcases mem_iUnion.mp hA with ⟨j, hj⟩
        left; refine mem_iUnion.mpr ⟨j.cast hG_eq.symm, ?_⟩
        change y ∈ SmoothModelGrope4D.capsCarrier (cA (j.cast hG_eq.symm))
        rw [hcA_caps]; simpa using hj
      · rcases mem_iUnion.mp hB with ⟨j, hj⟩
        right; refine mem_iUnion.mpr ⟨j.cast hG_eq.symm, ?_⟩
        change y ∈ SmoothModelGrope4D.capsCarrier (cB (j.cast hG_eq.symm))
        rw [hcB_caps]; simpa using hj
  · ext y
    constructor
    · rintro (hA | hB)
      · rcases mem_iUnion.mp hA with ⟨j, hj⟩
        change y ∈ SmoothModelGrope4D.openCapsCarrier (cA j) at hj
        rw [hcA_open j] at hj; exact Or.inl (mem_iUnion.mpr ⟨j.cast hG_eq, hj⟩)
      · rcases mem_iUnion.mp hB with ⟨j, hj⟩
        change y ∈ SmoothModelGrope4D.openCapsCarrier (cB j) at hj
        rw [hcB_open j] at hj; exact Or.inr (mem_iUnion.mpr ⟨j.cast hG_eq, hj⟩)
    · rintro (hA | hB)
      · rcases mem_iUnion.mp hA with ⟨j, hj⟩
        left; refine mem_iUnion.mpr ⟨j.cast hG_eq.symm, ?_⟩
        change y ∈ SmoothModelGrope4D.openCapsCarrier (cA (j.cast hG_eq.symm))
        rw [hcA_open]; simpa using hj
      · rcases mem_iUnion.mp hB with ⟨j, hj⟩
        right; refine mem_iUnion.mpr ⟨j.cast hG_eq.symm, ?_⟩
        change y ∈ SmoothModelGrope4D.openCapsCarrier (cB (j.cast hG_eq.symm))
        rw [hcB_open]; simpa using hj

end OuterAnnulusRampCollar

/-! ## Section 2 — Planar-Patch (`CInfFramedDisc`) Multi-Crossing Matched 4D Tube Necks -/

section PlanarPatchMatchedNecks

private def m2_04a_cinfFramedDisc_to_smoothCap {K : Set M} {b : FramedDiskBoundary M K}
    (F : CInfFramedDisc b) (hInj : Function.Injective F.framing)
    (hBij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 p)) ∘ F.extMap) (handleToEuc4 p))) :
    SmoothCap4D b where
  disc := F
  bij_fderiv := hBij
  open_disj_bdy := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
    rw [← F.agrees_boundary q] at hq
    have hpq := hInj hq.symm
    have h1 : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
    have h2 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    rw [hpq] at h1; linarith

private lemma m2_04a_germ_scaleV
    {H : Euc4 → Euc4} {r_H ρ_th : ℝ} (hrH : 0 < r_H) (hρ0 : 0 < ρ_th) (hρ1 : ρ_th ≤ 1)
    (hH_cd : ContDiffOn ℝ ∞ H (Metric.ball (0 : Euc4) r_H)) (hH0 : H 0 = 0)
    (hH_bij : Function.Bijective (fderiv ℝ H 0))
    (hA_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ Euc2).prod (0 : Euc2 →L[ℝ] Euc2))))))
    (hH_axis : ∀ u : Euc2, 0 < ‖u‖ → ‖u‖ < r_H →
      (euc4ToEuc2Prod (H (euc2ProdToEuc4 (u, 0)))).1 ≠ 0) :
    let L_v : Euc4 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (ρ_th • euc4SndCLM))
    let H' : Euc4 → Euc4 := fun w => H (L_v w)
    (∀ w ∈ Metric.ball (0 : Euc4) r_H, L_v w ∈ Metric.ball (0 : Euc4) r_H) ∧
    ContDiffOn ℝ ∞ H' (Metric.ball (0 : Euc4) r_H) ∧
    H' 0 = 0 ∧
    Function.Bijective (fderiv ℝ H' 0) ∧
    Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H' 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ Euc2).prod (0 : Euc2 →L[ℝ] Euc2))))) ∧
    (∀ u : Euc2, 0 < ‖u‖ → ‖u‖ < r_H →
      (euc4ToEuc2Prod (H' (euc2ProdToEuc4 (u, 0)))).1 ≠ 0) := by
  intro L_v H'
  have hLv_eq : ∀ w : Euc4, L_v w = mkEuc4 (w 0) (w 1) (ρ_th * w 2) (ρ_th * w 3) := fun w => by
    ext i; fin_cases i <;>
      change (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, ρ_th • (euc4ToEuc2Prod w).2)) _ = _ <;>
      simp [euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2,
        mkEuc4_apply_3, mkEuc2_apply_0, mkEuc2_apply_1]
  have hLv_maps : ∀ w ∈ Metric.ball (0 : Euc4) r_H, L_v w ∈ Metric.ball (0 : Euc4) r_H := fun w hw => by
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    have hsq : ‖L_v w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [hLv_eq w, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3, Real.norm_eq_abs, sq_abs]
      have hρsq : ρ_th ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (w 2), sq_nonneg (w 3)]
    nlinarith [norm_nonneg (L_v w), norm_nonneg w]
  have hLv_bij : Function.Bijective L_v := by
    have hinj : Function.Injective L_v := fun x y h => by
      rw [hLv_eq x, hLv_eq y] at h
      ext i; fin_cases i
      · simpa [mkEuc4_apply_0] using congrArg (fun z : Euc4 => z 0) h
      · simpa [mkEuc4_apply_1] using congrArg (fun z : Euc4 => z 1) h
      · have h2 : ρ_th * x 2 = ρ_th * y 2 := by
          simpa [mkEuc4_apply_2] using congrArg (fun z : Euc4 => z 2) h
        exact mul_left_cancel₀ hρ0.ne' h2
      · have h3 : ρ_th * x 3 = ρ_th * y 3 := by
          simpa [mkEuc4_apply_3] using congrArg (fun z : Euc4 => z 3) h
        exact mul_left_cancel₀ hρ0.ne' h3
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hLv_u0 : ∀ u : Euc2, L_v (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := fun u => by
    rw [hLv_eq]; ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3]
  have hfd0 : fderiv ℝ H' 0 = (fderiv ℝ H 0).comp L_v := by
    have hH_d : DifferentiableAt ℝ H (L_v 0) := by
      rw [map_zero]; exact (hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrH))).differentiableAt (by simp)
    exact (fderiv_comp 0 hH_d L_v.differentiableAt).trans (by rw [map_zero, L_v.fderiv])
  refine ⟨hLv_maps, hH_cd.comp L_v.contDiff.contDiffOn hLv_maps, by simp [H', hH0],
    by rw [hfd0]; exact hH_bij.comp hLv_bij, ?_, fun u hu0 huH => by dsimp [H']; rw [hLv_u0]; exact hH_axis u hu0 huH⟩
  have hEqCLM : euc4FstCLM.comp ((fderiv ℝ H' 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ Euc2).prod (0 : Euc2 →L[ℝ] Euc2)))) =
      euc4FstCLM.comp ((fderiv ℝ H 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ Euc2).prod (0 : Euc2 →L[ℝ] Euc2)))) := by
    ext u i
    change (euc4FstCLM ((fderiv ℝ H' 0) (euc2ProdToEuc4 (u, 0)))) i =
      (euc4FstCLM ((fderiv ℝ H 0) (euc2ProdToEuc4 (u, 0)))) i
    rw [hfd0, ContinuousLinearMap.comp_apply, hLv_u0 u]
  rw [hEqCLM]; exact hA_bij

set_option maxHeartbeats 6000000 in
/-- **Planar-Patch Multi-Crossing Matched 4D Tube Necks (`p1bStep3_uniDrv_patch_build_matched_necks`)**:
Exact `CInfFramedDisc` planar-patch twin of `step1_handle_build_matched_necks` (`Step1_BaseTube4D`)!
Given an embedded `CInfFramedDisc b_F` `F_patch`, open `O_F ⊇ Set.range F_patch.core`, closed
`A_ext` disjoint from `Set.range F_patch.core`, a finite family of caps `C_fam : ∀ i : Fin N, SmoothCap4D (b_C i)`
with `m` transverse hits `(own k, x_s k, u_s k)` on `F_patch.core '' OpenD2`, and `m` pairwise-disjoint
embedded meridian discs `(D_e k, 0, u_e k)` hitting `Set.range F_patch.core` uniquely and transversely
at `(0, u_e k)`, constructs `m` pairwise-disjoint matched 4D tube necks `φ_tube k` inside
`(O_F ∩ (F_patch.framing '' {p | (p.1 : Euc2) ∈ OpenD2})) \ (Set.range F_patch.core ∪ A_ext ∪ Set.range b_F.map)`! -/
theorem p1bStep3_uniDrv_patch_build_matched_necks
    {K : Set M} {b_F : FramedDiskBoundary M K}
    (F_patch : CInfFramedDisc b_F)
    (hF_inj : Function.Injective F_patch.framing)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_patch.extMap (handleToEuc4 p)) ∘ F_patch.extMap) (handleToEuc4 p)))
    {O_F A_ext : Set M}
    (hO_open : IsOpen O_F) (hCore_sub_O : Set.range F_patch.core ⊆ O_F)
    (_hO_K : Disjoint O_F K)
    (hAext_cl : IsClosed A_ext) (hAext_disj_core : Disjoint A_ext (Set.range F_patch.core))
    {N m : ℕ} {b_C : Fin N → FramedDiskBoundary M K}
    (C_fam : ∀ i : Fin N, SmoothCap4D (b_C i))
    (own : Fin m → Fin N)
    (x_s : Fin m → ClosedD2) (u_s : Fin m → Euc2) (r_0 : Fin m → ℝ)
    (hr0_pos : ∀ k, 0 < r_0 k)
    (_hx_in : ∀ k, ‖(x_s k : Euc2)‖ + 6 * r_0 k < 1)
    (hx_disj : ∀ k₁ k₂, k₁ ≠ k₂ → own k₁ = own k₂ → 6 * r_0 k₁ + 6 * r_0 k₂ < ‖(x_s k₁ : Euc2) - (x_s k₂ : Euc2)‖)
    (hus_open : ∀ k, u_s k ∈ OpenD2)
    (hus_inj : Function.Injective u_s)
    (hHit_s : ∀ k, (C_fam (own k)).disc.core (x_s k) = F_patch.extMap (euc2ProdToEuc4 (u_s k, 0)))
    (hTr_s : ∀ k, IsManifoldTransverseAt 4 (discCoreMap4D (C_fam (own k)).disc)
      (fun u : Euc2 => F_patch.extMap (euc2ProdToEuc4 (u, 0))) (x_s k).1 (u_s k))
    {Z_base : Set Euc2} (hZbase_fin : Z_base.Finite)
    (hZbase_sub : Z_base ⊆ OpenD2)
    (hus_not_Z : ∀ k, u_s k ∉ Z_base)
    (hC_core_hits : ∀ (i : Fin N) (x : ClosedD2), (C_fam i).disc.core x ∈ Set.range F_patch.core →
      (∃ k : Fin m, own k = i ∧ x = x_s k) ∨
      (∃ u ∈ Z_base, (C_fam i).disc.core x = F_patch.extMap (euc2ProdToEuc4 (u, 0))))
    (hC_far_disj_F : ∀ i : Fin N,
      Disjoint ((C_fam i).disc.framing '' {p : StandardHandle |
        ∀ k : Fin m, own k = i → r_0 k ≤ ‖(p.1 : Euc2) - (x_s k : Euc2)‖})
        (Set.range F_patch.core))
    {b_e : Fin m → FramedDiskBoundary M K}
    (D_e : ∀ k : Fin m, SmoothCap4D (b_e k))
    (hDe_inj : ∀ k, Set.InjOn (D_e k).disc.framing Set.univ)
    (_hDe_pw : Pairwise fun k₁ k₂ => Disjoint (Set.range (D_e k₁).disc.framing) (Set.range (D_e k₂).disc.framing))
    (u_e : Fin m → Euc2)
    (hue_open : ∀ k, u_e k ∈ OpenD2)
    (hue_inj : Function.Injective u_e)
    (hue_not_Z : ∀ k, u_e k ∉ Z_base)
    (huse_ne : ∀ k₁ k₂, u_s k₁ ≠ u_e k₂)
    (hHit_e : ∀ k, (D_e k).disc.core ⟨0, mem_closedBall_self zero_le_one⟩ = F_patch.extMap (euc2ProdToEuc4 (u_e k, 0)))
    (hUniq_e : ∀ k (x : ClosedD2), (D_e k).disc.core x ∈ Set.range F_patch.core →
      x = ⟨0, mem_closedBall_self zero_le_one⟩)
    (hTr_e : ∀ k, IsManifoldTransverseAt 4 (discCoreMap4D (D_e k).disc)
      (fun u : Euc2 => F_patch.extMap (euc2ProdToEuc4 (u, 0))) 0 (u_e k)) :
    ∃ (b_q sgnV1 : Fin m → Bool)
      (r_k r_mid_s r_mid_e ρ_k ρ_e_thin wScale : Fin m → ℝ)
      (hρe0 : ∀ k, 0 < ρ_e_thin k) (hρe32 : ∀ k, ρ_e_thin k ≤ 1 / 32)
      (U_tube : Fin m → Set Euc4) (φ_tube : Fin m → Euc4 → M),
      let K_ann : Set Euc4 := {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
      let K_ann_out : Set Euc4 := {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
      let K_ann_in : Set Euc4 := {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
      let tubeImg : Fin m → Set M := fun k => φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' K_ann)
      let D_e_th : ∀ k : Fin m, SmoothCap4D ((b_e k).subDisc (by norm_num : |(0 : ℝ)| ≤ 1 / 16) (hρe0 k) (hρe32 k)) :=
        fun k => (D_e k).subCap (by norm_num : |(0 : ℝ)| ≤ 1 / 16) (hρe0 k) (hρe32 k)
      (∀ k, 0 < r_k k ∧ r_k k < r_mid_s k / 2 ∧ r_mid_s k ≤ r_0 k / 2 ∧
        r_k k < r_mid_e k / 2 ∧ r_mid_e k < 1 ∧ 0 < ρ_k k ∧ ρ_k k ≤ 1 ∧
        0 < wScale k ∧ wScale k ≤ tubeMaxWidth) ∧
      (∀ k, IsOpen (U_tube k)) ∧
      (∀ k, tubeNeck4D 1 1 (wScale k) '' K_ann ⊆ U_tube k) ∧
      (∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (φ_tube k) (U_tube k)) ∧
      (∀ k, ∀ w ∈ U_tube k, Function.Bijective (fderiv ℝ (chartAt Euc4 (φ_tube k w) ∘ φ_tube k) w)) ∧
      (∀ k, Set.InjOn (φ_tube k) (tubeNeck4D 1 1 (wScale k) '' K_ann)) ∧
      (∀ k (z : Euc4), ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        φ_tube k (tubeNeck4D 1 1 (wScale k) z) =
          (C_fam (own k)).disc.extMap (euc2ProdToEuc4
            ((x_s k : Euc2) + r_k k • (euc4ToEuc2Prod z).1, ρ_k k • (euc4ToEuc2Prod z).2))) ∧
      (∀ k (z : Euc4), ‖(euc4ToEuc2Prod z).1‖ = 1 / 2 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        φ_tube k (tubeNeck4D 1 1 (wScale k) z) =
          (D_e_th k).disc.extMap (euc2ProdToEuc4
            (r_k k • tgReflX2D (b_q k) ((2 : ℝ) • (euc4ToEuc2Prod z).1),
             ρ_k k • tgReflY2D (sgnV1 k) (tgReflX2D false (euc4ToEuc2Prod z).2)))) ∧
      (∀ k, tubeImg k ⊆ (O_F ∩ (F_patch.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})) \
        (Set.range F_patch.core ∪ A_ext ∪ Set.range b_F.map)) ∧
      (Pairwise fun k₁ k₂ => Disjoint (tubeImg k₁) (tubeImg k₂)) ∧
      (∀ (k : Fin m) (i : Fin N) (u v : Euc2), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        (∀ j : Fin m, own j = i → r_k j ≤ ‖u - (x_s j : Euc2)‖) →
        (∀ j : Fin m, own j = i → ‖u - (x_s j : Euc2)‖ ≤ r_0 j → ‖v‖ ≤ ρ_k j) →
        (own k ≠ i → (C_fam i).disc.extMap (euc2ProdToEuc4 (u, v)) ∉ tubeImg k) ∧
        (own k = i → (C_fam i).disc.extMap (euc2ProdToEuc4 (u, v)) ∉
          φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' K_ann_out))) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (tubeImg k₁) (Set.range (D_e_th k₂).disc.framing)) ∧
      (∀ k, Disjoint (φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' K_ann_in))
        ((D_e_th k).disc.framing '' {p : StandardHandle |
          (r_k k ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ ≤ r_mid_e k ∧ ‖(p.2 : Euc2)‖ ≤ ρ_k k) ∨
          r_mid_e k ≤ ‖(p.1 : Euc2)‖})) ∧
      (∀ k, Disjoint (tubeImg k)
        ((D_e_th k).disc.framing '' {p : StandardHandle |
          (r_k k < ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ ≤ r_mid_e k ∧ ‖(p.2 : Euc2)‖ ≤ ρ_k k) ∨
          r_mid_e k ≤ ‖(p.1 : Euc2)‖})) ∧
      (∀ k (u v : Euc2), r_k k ≤ ‖u - (x_s k : Euc2)‖ → ‖u - (x_s k : Euc2)‖ ≤ (129 / 128 : ℝ) * r_k k →
        ‖v‖ ≤ ρ_k k → (C_fam (own k)).disc.extMap (euc2ProdToEuc4 (u, v)) ∈
          O_F \ (Set.range F_patch.core ∪ A_ext)) ∧
      (∀ k (u v : Euc2), r_k k ≤ ‖u‖ → ‖u‖ ≤ (129 / 128 : ℝ) * r_k k → ‖v‖ ≤ ρ_k k →
        (D_e_th k).disc.extMap (euc2ProdToEuc4 (u, v)) ∈
          O_F \ (Set.range F_patch.core ∪ A_ext)) ∧
      (∀ k (p : StandardHandle), r_mid_e k ≤ ‖(p.1 : Euc2)‖ →
        (D_e_th k).disc.framing p ∉ Set.range F_patch.core) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let F_cap : SmoothCap4D b_F := m2_04a_cinfFramedDisc_to_smoothCap F_patch hF_inj hF_bij
  obtain ⟨U_F, hUF_open, hUF_sub, hUF_bij⟩ := F_cap.exists_open_bij_nhds
  have hF_inj_ext : Set.InjOn F_patch.extMap (Set.range handleToEuc4) := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hEq
    rw [F_patch.extMap_eq, F_patch.extMap_eq] at hEq
    exact congrArg handleToEuc4 (hF_inj hEq)
  -- Step 1: Route `m` pairwise-disjoint smooth 2D strips inside `OpenD2` (`ball 0 1`)!
  obtain ⟨Φ_st, ε_st, K_st, hεst0, hεst8, hΦst_cd, hΦst_inv, hΦst_a, hΦst_b,
      hKst_cpt, hKst_ball, hKst_Z, hKst_pw, hStrip_mem⟩ :=
    exists_disjoint_2d_strips_in_ball (R := 1) zero_lt_one m u_s u_e hZbase_fin
      (fun k => ⟨hus_open k, hue_open k⟩) (fun k => ⟨hus_not_Z k, hue_not_Z k⟩)
      huse_ne (fun i j hij => ⟨fun h => hij (hus_inj h), fun h => hij (hue_inj h)⟩)
  -- Step 2: Define the `m` smooth 4D guide charts `Ψ k (y, s) := F_patch.extMap (Φ_st k s, y)`!
  let L_st (k : Fin m) : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (Φ_st k (euc4ToEuc2Prod z).2, (euc4ToEuc2Prod z).1)
  let L_st_inv (k : Fin m) : Euc4 → Euc4 := fun w => euc2ProdToEuc4 ((euc4ToEuc2Prod w).2, (Φ_st k).symm (euc4ToEuc2Prod w).1)
  have hLst_cd (k : Fin m) : ContDiff ℝ ∞ (L_st k) :=
    euc2ProdToEuc4CLM.contDiff.comp (((hΦst_cd k).comp euc4SndCLM.contDiff).prodMk euc4FstCLM.contDiff)
  have hLst_inv_cd (k : Fin m) : ContDiff ℝ ∞ (L_st_inv k) :=
    euc2ProdToEuc4CLM.contDiff.comp (euc4SndCLM.contDiff.prodMk ((hΦst_inv k).comp euc4FstCLM.contDiff))
  have hLst_left (k : Fin m) (z : Euc4) : L_st_inv k (L_st k z) = z := by
    unfold L_st_inv L_st
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, Homeomorph.symm_apply_apply, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hLst_bij (k : Fin m) (z : Euc4) : Function.Bijective (fderiv ℝ (L_st k) z) := by
    have hcomp : L_st_inv k ∘ L_st k = id := funext (hLst_left k)
    have hfd : (fderiv ℝ (L_st_inv k) (L_st k z)).comp (fderiv ℝ (L_st k) z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z ((hLst_inv_cd k).differentiable (by simp) _) ((hLst_cd k).differentiable (by simp) _),
        hcomp, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ (L_st k) z) := fun x y h => by
      have hx := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T x) hfd
      have hy := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T y) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
      rw [← hx, h, hy]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let U_Ψ (k : Fin m) : Set Euc4 :=
    {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ Φ_st k (euc4ToEuc2Prod z).2 ∈ OpenD2}
  have hUΨ_open (k : Fin m) : IsOpen (U_Ψ k) :=
    ((isOpen_lt continuous_norm continuous_const).preimage euc4FstCLM.continuous).inter
      (Metric.isOpen_ball.preimage ((hΦst_cd k).continuous.comp euc4SndCLM.continuous))
  have hUΨ_sub_handle (k : Fin m) : L_st k '' U_Ψ k ⊆ Set.range handleToEuc4 := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨(⟨Φ_st k (euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hz.2).le⟩,
      ⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.1.le⟩), rfl⟩
  let Ψ (k : Fin m) : Euc4 → M := F_patch.extMap ∘ L_st k
  have hΨ_cd (k : Fin m) : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Ψ k) (U_Ψ k) :=
    (F_patch.contMDiff_extMap.comp (hLst_cd k).contMDiff).contMDiffOn
  have hΨ_bij (k : Fin m) (z : Euc4) (hz : z ∈ U_Ψ k) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ k z) ∘ Ψ k) z) := by
    let w := L_st k z
    have hw_dom : w ∈ U_F := hUF_sub (Set.image_univ.symm ▸ hUΨ_sub_handle k ⟨z, hz, rfl⟩)
    have h1 : DifferentiableAt ℝ (chartAt Euc4 (F_patch.extMap w) ∘ F_patch.extMap) w := by
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_patch.extMap w)) (F_patch.extMap w) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 (F_patch.extMap w)).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact ((hch.comp w F_patch.contMDiff_extMap.contMDiffAt).contDiffAt).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (L_st k) z := (hLst_cd k).differentiable (by simp) z
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F_patch.extMap w) ∘ F_patch.extMap) ∘ L_st k) z)
    rw [fderiv_comp z h1 h2]
    exact (hUF_bij w hw_dom).comp (hLst_bij k z)
  have hΨ_inj (k : Fin m) : Set.InjOn (Ψ k) (U_Ψ k) := fun z₁ hz₁ z₂ hz₂ hEq => by
    have hL := hF_inj_ext (hUΨ_sub_handle k ⟨z₁, hz₁, rfl⟩) (hUΨ_sub_handle k ⟨z₂, hz₂, rfl⟩) hEq
    have := congrArg (L_st_inv k) hL
    rwa [hLst_left, hLst_left] at this
  have hΨ_not_core (k : Fin m) (z : Euc4) (hz : z ∈ U_Ψ k) (hy : 0 < ‖(euc4ToEuc2Prod z).1‖) :
      Ψ k z ∉ Set.range F_patch.core := by
    rintro ⟨u, hEq⟩
    have hcore_eq : F_patch.core u = F_patch.extMap (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) :=
      (F_patch.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    rw [hcore_eq] at hEq
    have hL := hF_inj_ext (hUΨ_sub_handle k ⟨z, hz, rfl⟩) ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩ hEq.symm
    have hv := congrArg (fun w : Euc4 => (euc4ToEuc2Prod w).2) hL
    simp only [L_st, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hv
    rw [hv, norm_zero] at hy; exact lt_irrefl 0 hy
  -- Step 3: Pull back start and end transverse germs at `(0, 0)` and `(0, ![1, 0])`!
  have hΦst_bij (k : Fin m) (s : Euc2) : Function.Bijective (fderiv ℝ (Φ_st k) s) := by
    have hcomp : (Φ_st k).symm ∘ Φ_st k = id := funext (Φ_st k).symm_apply_apply
    have hfd : (fderiv ℝ (Φ_st k).symm (Φ_st k s)).comp (fderiv ℝ (Φ_st k) s) = ContinuousLinearMap.id ℝ Euc2 := by
      rw [← fderiv_comp s ((hΦst_inv k).differentiable (by simp) _) ((hΦst_cd k).differentiable (by simp) _),
        hcomp, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ (Φ_st k) s) := fun x y h => by
      have hx := congrArg (fun T : Euc2 →L[ℝ] Euc2 => T x) hfd
      have hy := congrArg (fun T : Euc2 →L[ℝ] Euc2 => T y) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
      rw [← hx, h, hy]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hTr_comp (k : Fin m) {F_map : Euc2 → M} {x₀ s₀ : Euc2}
      (hEq : F_map x₀ = F_patch.extMap (euc2ProdToEuc4 (Φ_st k s₀, 0)))
      (hTr : IsManifoldTransverseAt 4 F_map (fun u : Euc2 => F_patch.extMap (euc2ProdToEuc4 (u, 0))) x₀ (Φ_st k s₀)) :
      IsManifoldTransverseAt 4 F_map (fun s : Euc2 => Ψ k (euc2ProdToEuc4 (0, s))) x₀ s₀ := by
    intro _
    have htop := hTr hEq
    let p₀ : M := F_map x₀
    let ch := chartAt Euc4 p₀
    have hB_diff : DifferentiableAt ℝ (ch ∘ fun u : Euc2 => F_patch.extMap (euc2ProdToEuc4 (u, 0))) (Φ_st k s₀) := by
      have hcd_b : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞
          (fun u : Euc2 => F_patch.extMap (euc2ProdToEuc4 (u, 0))) (Φ_st k s₀) :=
        F_patch.contMDiff_extMap.contMDiffAt.comp (Φ_st k s₀)
          (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
      have hcd_ch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch (F_patch.extMap (euc2ProdToEuc4 (Φ_st k s₀, 0))) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (ch.open_source.mem_nhds (hEq.symm ▸ mem_chart_source Euc4 p₀))
      exact ((hcd_ch.comp (Φ_st k s₀) hcd_b).contDiffAt).differentiableAt (by simp)
    have hFun_eq : (ch ∘ fun s : Euc2 => Ψ k (euc2ProdToEuc4 (0, s))) =
        (ch ∘ fun u : Euc2 => F_patch.extMap (euc2ProdToEuc4 (u, 0))) ∘ Φ_st k := by
      funext s; simp [Ψ, L_st, Function.comp_def]
    have hfd : fderiv ℝ (ch ∘ fun s : Euc2 => Ψ k (euc2ProdToEuc4 (0, s))) s₀ =
        (fderiv ℝ (ch ∘ fun u : Euc2 => F_patch.extMap (euc2ProdToEuc4 (u, 0))) (Φ_st k s₀)).comp
          (fderiv ℝ (Φ_st k) s₀) := by
      rw [hFun_eq, fderiv_comp s₀ hB_diff ((hΦst_cd k).differentiable (by simp) s₀)]
    change LinearMap.range (fderiv ℝ (ch ∘ F_map) x₀).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (ch ∘ fun s : Euc2 => Ψ k (euc2ProdToEuc4 (0, s))) s₀).toLinearMap = ⊤
    rw [hfd]
    have hrng : LinearMap.range ((fderiv ℝ (ch ∘ fun u : Euc2 => F_patch.extMap (euc2ProdToEuc4 (u, 0))) (Φ_st k s₀)).comp
        (fderiv ℝ (Φ_st k) s₀)).toLinearMap =
        LinearMap.range (fderiv ℝ (ch ∘ fun u : Euc2 => F_patch.extMap (euc2ProdToEuc4 (u, 0))) (Φ_st k s₀)).toLinearMap := by
      change LinearMap.range ((fderiv ℝ _ (Φ_st k s₀)).toLinearMap.comp (fderiv ℝ (Φ_st k) s₀).toLinearMap) = _
      rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr (hΦst_bij k s₀).2, Submodule.map_top]
    rw [hrng]; exact htop
  choose U_bijC hUbijC_open hUbijC_sub hUbijC using fun i : Fin N => (C_fam i).exists_open_bij_nhds
  choose U_bijE hUbijE_open hUbijE_sub hUbijE using fun k : Fin m => (D_e k).exists_open_bij_nhds
  have hGerm_s : ∀ k : Fin m, ∃ (r_Hs : ℝ) (H_s : Euc4 → Euc4),
      0 < r_Hs ∧
      ContDiffOn ℝ ∞ H_s (Metric.ball (0 : Euc4) r_Hs) ∧
      H_s 0 = 0 ∧
      Function.Bijective (fderiv ℝ H_s 0) ∧
      Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H_s 0).comp (euc2ProdToEuc4CLM.comp
        ((ContinuousLinearMap.id ℝ Euc2).prod (0 : Euc2 →L[ℝ] Euc2))))) ∧
      (∀ u : Euc2, 0 < ‖u‖ → ‖u‖ < r_Hs →
        (euc4ToEuc2Prod (H_s (euc2ProdToEuc4 (u, 0)))).1 ≠ 0) ∧
      (∀ w ∈ Metric.ball (0 : Euc4) r_Hs,
        H_s w ∈ U_Ψ k ∧
        Ψ k (H_s w) = (C_fam (own k)).disc.extMap (w + euc2ProdToEuc4 ((x_s k).1, 0))) := fun k => by
    let sh : Euc4 → Euc4 := fun w => w + euc2ProdToEuc4 ((x_s k).1, 0)
    let F_s : Euc4 → M := (C_fam (own k)).disc.extMap ∘ sh
    have h0_mem : (0 : Euc4) ∈ sh ⁻¹' U_bijC (own k) := by
      change (0 : Euc4) + euc2ProdToEuc4 ((x_s k).1, 0) ∈ U_bijC (own k)
      rw [zero_add]
      exact hUbijC_sub (own k) ⟨(x_s k, ⟨0, mem_closedBall_self zero_le_one⟩), trivial, rfl⟩
    have hFs_bij0 : Function.Bijective (fderiv ℝ (chartAt Euc4 (F_s 0) ∘ F_s) 0) := by
      have h1 : DifferentiableAt ℝ (chartAt Euc4 ((C_fam (own k)).disc.extMap (sh 0)) ∘ (C_fam (own k)).disc.extMap) (sh 0) := by
        have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 ((C_fam (own k)).disc.extMap (sh 0))) _ :=
          (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
        exact ((hch.comp (sh 0) (C_fam (own k)).disc.contMDiff_extMap.contMDiffAt).contDiffAt).differentiableAt (by simp)
      have hsh_fd : HasFDerivAt sh (ContinuousLinearMap.id ℝ Euc4) 0 := by
        simpa [sh] using (hasFDerivAt_id (0 : Euc4)).add_const (euc2ProdToEuc4 ((x_s k).1, 0))
      change Function.Bijective (fderiv ℝ ((chartAt Euc4 ((C_fam (own k)).disc.extMap (sh 0)) ∘
        (C_fam (own k)).disc.extMap) ∘ sh) 0)
      rw [fderiv_comp 0 h1 hsh_fd.differentiableAt, hsh_fd.fderiv]
      simpa using hUbijC (own k) (sh 0) h0_mem
    have h0_eq : (WithLp.toLp 2 ![0, 0] : Euc2) = 0 := by ext i; fin_cases i <;> simp
    have h00_eq : euc2ProdToEuc4 (0, (0 : Euc2)) = 0 := by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    have hz0_UΨ : euc2ProdToEuc4 (0, (0 : Euc2)) ∈ U_Ψ k := by
      refine ⟨by simp, ?_⟩
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, ← h0_eq, hΦst_a k]; exact hus_open k
    have hEq0 : F_s 0 = Ψ k (euc2ProdToEuc4 (0, (0 : Euc2))) := by
      dsimp only [F_s, sh, Ψ, L_st, Function.comp_apply]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, zero_add, ← h0_eq, hΦst_a k]
      exact ((C_fam (own k)).disc.extMap_eq (x_s k, ⟨0, mem_closedBall_self zero_le_one⟩)).trans (hHit_s k)
    have hTr0 : IsManifoldTransverseAt 4 (fun u : Euc2 => F_s (euc2ProdToEuc4 (u, 0)))
        (fun s : Euc2 => Ψ k (euc2ProdToEuc4 (0, s))) 0 0 := by
      have hcore_sh : (fun u : Euc2 => F_s (euc2ProdToEuc4 (u, 0))) =
          (discCoreMap4D (C_fam (own k)).disc) ∘ (fun u : Euc2 => u + (x_s k).1) := by
        funext u; simp only [F_s, sh, Function.comp_apply, discCoreMap4D]
        congr 1; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      have hTr_base : IsManifoldTransverseAt 4 (fun u : Euc2 => F_s (euc2ProdToEuc4 (u, 0)))
          (fun u : Euc2 => F_patch.extMap (euc2ProdToEuc4 (u, 0))) 0 (Φ_st k 0) := by
        intro hEq'
        have hΦ0 : Φ_st k 0 = u_s k := by rw [← h0_eq, hΦst_a k]
        have hcore0 : F_s (euc2ProdToEuc4 (0, 0)) = discCoreMap4D (C_fam (own k)).disc (x_s k).1 := by
          have := congrFun hcore_sh 0; simpa using this
        have htr := hTr_s k (by rw [← hcore0, ← hΦ0]; exact hEq')
        let p₀ : M := F_s (euc2ProdToEuc4 (0, 0))
        have hp₀_eq : discCoreMap4D (C_fam (own k)).disc (x_s k).1 = p₀ := hcore0.symm
        have hdiff_c : DifferentiableAt ℝ (chartAt Euc4 p₀ ∘ discCoreMap4D (C_fam (own k)).disc) (x_s k).1 := by
          have hcd_c : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (C_fam (own k)).disc) (x_s k).1 :=
            (C_fam (own k)).disc.contMDiff_extMap.contMDiffAt.comp (x_s k).1
              (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
          have hcd_ch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 p₀) (discCoreMap4D (C_fam (own k)).disc (x_s k).1) :=
            (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              ((chartAt Euc4 p₀).open_source.mem_nhds (hp₀_eq.symm ▸ mem_chart_source Euc4 p₀))
          exact ((hcd_ch.comp (x_s k).1 hcd_c).contDiffAt).differentiableAt (by simp)
        have hsh2 : HasFDerivAt (fun u : Euc2 => u + (x_s k).1) (ContinuousLinearMap.id ℝ Euc2) 0 :=
          (hasFDerivAt_id (0 : Euc2)).add_const (x_s k).1
        have hfd : fderiv ℝ (chartAt Euc4 p₀ ∘ fun u : Euc2 => F_s (euc2ProdToEuc4 (u, 0))) 0 =
            fderiv ℝ (chartAt Euc4 p₀ ∘ discCoreMap4D (C_fam (own k)).disc) (x_s k).1 := by
          have hcomp_eq : (chartAt Euc4 p₀ ∘ fun u : Euc2 => F_s (euc2ProdToEuc4 (u, 0))) =
              (chartAt Euc4 p₀ ∘ discCoreMap4D (C_fam (own k)).disc) ∘ (fun u : Euc2 => u + (x_s k).1) := by
            rw [hcore_sh]; rfl
          rw [hcomp_eq, fderiv_comp 0 (by simpa using hdiff_c) hsh2.differentiableAt, zero_add, hsh2.fderiv]
          exact ContinuousLinearMap.comp_id _
        change LinearMap.range (fderiv ℝ (chartAt Euc4 p₀ ∘ fun u : Euc2 => F_s (euc2ProdToEuc4 (u, 0))) 0).toLinearMap ⊔
          LinearMap.range (fderiv ℝ (chartAt Euc4 p₀ ∘ fun u : Euc2 => F_patch.extMap (euc2ProdToEuc4 (u, 0))) (Φ_st k 0)).toLinearMap = ⊤
        rw [hfd, hΦ0]; simpa [hp₀_eq] using htr
      exact hTr_comp k (by rw [h00_eq]; simpa [Ψ, L_st] using hEq0) hTr_base
    obtain ⟨r_Hs, H_s, hrHs0, -, hHs_cd, hHs0, hHs_bij, hAs_bij, hHs_ax, hHs_eq⟩ :=
      exists_local_pullback_germ_transverse (hUΨ_open k) hz0_UΨ (hΨ_cd k) (hΨ_bij k _ hz0_UΨ)
        ((hUbijC_open (own k)).preimage (continuous_id.add continuous_const)) h0_mem
        ((C_fam (own k)).disc.contMDiff_extMap.comp (contDiff_id.add contDiff_const).contMDiff).contMDiffOn
        hFs_bij0 hEq0 hTr0
    exact ⟨r_Hs, H_s, hrHs0, hHs_cd, hHs0, hHs_bij, hAs_bij, hHs_ax, fun w hw => by
      have h := hHs_eq w hw
      have hz0 : euc2ProdToEuc4 (0, (0 : Euc2)) = 0 := by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rw [hz0, zero_add] at h; exact h⟩
  choose r_Hs H_s hrHs0 hHs_cd hHs0 hHs_bij hAs_bij hHs_ax hHs_eq using hGerm_s
  have hGerm_e : ∀ k : Fin m, ∃ (r_He : ℝ) (H_e : Euc4 → Euc4),
      0 < r_He ∧
      ContDiffOn ℝ ∞ H_e (Metric.ball (0 : Euc4) r_He) ∧
      H_e 0 = 0 ∧
      Function.Bijective (fderiv ℝ H_e 0) ∧
      Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H_e 0).comp (euc2ProdToEuc4CLM.comp
        ((ContinuousLinearMap.id ℝ Euc2).prod (0 : Euc2 →L[ℝ] Euc2))))) ∧
      (∀ u : Euc2, 0 < ‖u‖ → ‖u‖ < r_He →
        (euc4ToEuc2Prod (H_e (euc2ProdToEuc4 (u, 0)))).1 ≠ 0) ∧
      (∀ w ∈ Metric.ball (0 : Euc4) r_He,
        euc2ProdToEuc4 (0, WithLp.toLp 2 ![1, 0]) + H_e w ∈ U_Ψ k ∧
        Ψ k (euc2ProdToEuc4 (0, WithLp.toLp 2 ![1, 0]) + H_e w) = (D_e k).disc.extMap w) := fun k => by
    have h0_mem : (0 : Euc4) ∈ U_bijE k :=
      hUbijE_sub k ⟨(⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩), trivial, by
        ext i; fin_cases i <;> simp [handleToEuc4, euc2ProdToEuc4]⟩
    have hz1_UΨ : euc2ProdToEuc4 (0, WithLp.toLp 2 ![1, 0]) ∈ U_Ψ k := by
      refine ⟨by simp, ?_⟩
      change Φ_st k (WithLp.toLp 2 ![1, 0]) ∈ OpenD2
      rw [hΦst_b k]; exact hue_open k
    have hEq0 : (D_e k).disc.extMap 0 = Ψ k (euc2ProdToEuc4 (0, WithLp.toLp 2 ![1, 0])) := by
      have hz : (0 : Euc4) = handleToEuc4 (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩) := by
        ext i; fin_cases i <;> simp [handleToEuc4, euc2ProdToEuc4]
      rw [hz, (D_e k).disc.extMap_eq]
      change (D_e k).disc.core ⟨0, mem_closedBall_self zero_le_one⟩ = F_patch.extMap (euc2ProdToEuc4 (Φ_st k (WithLp.toLp 2 ![1, 0]), 0))
      rw [hΦst_b k]; exact hHit_e k
    have h00_eq : euc2ProdToEuc4 (0, (0 : Euc2)) = 0 := by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    have hTr0 : IsManifoldTransverseAt 4 (fun u : Euc2 => (D_e k).disc.extMap (euc2ProdToEuc4 (u, 0)))
        (fun s : Euc2 => Ψ k (euc2ProdToEuc4 (0, s))) 0 (WithLp.toLp 2 ![1, 0]) :=
      hTr_comp k (by rw [h00_eq]; simpa [Ψ, L_st] using hEq0) (by rw [hΦst_b k]; exact hTr_e k)
    obtain ⟨r_He, H_e, hrHe0, -, hHe_cd, hHe0, hHe_bij, hAe_bij, hHe_ax, hHe_eq⟩ :=
      exists_local_pullback_germ_transverse (hUΨ_open k) hz1_UΨ (hΨ_cd k) (hΨ_bij k _ hz1_UΨ)
        (hUbijE_open k) h0_mem (D_e k).disc.contMDiff_extMap.contMDiffOn (hUbijE k 0 h0_mem) hEq0 hTr0
    exact ⟨r_He, H_e, hrHe0, hHe_cd, hHe0, hHe_bij, hAe_bij, hHe_ax, hHe_eq⟩
  choose r_He H_e hrHe0 hHe_cd hHe0 hHe_bij hAe_bij hHe_ax hHe_eq using hGerm_e
  let r_H : Fin m → ℝ := fun k => min (r_Hs k) (r_He k)
  have hrH0 (k : Fin m) : 0 < r_H k := lt_min (hrHs0 k) (hrHe0 k)
  let r_mid_s : Fin m → ℝ := fun k => min (r_0 k / 2) (r_H k / 2)
  let r_mid_e : Fin m → ℝ := fun k => min (1 / 2) (r_H k / 2)
  have hrms0 (k : Fin m) : 0 < r_mid_s k := lt_min (half_pos (hr0_pos k)) (half_pos (hrH0 k))
  have hrme0 (k : Fin m) : 0 < r_mid_e k := lt_min (by norm_num) (half_pos (hrH0 k))
  -- Step 4: Compact guide cores `K_seg k`, normal thinning `ρ_e_thin k`, and local thinning `ρ_loc k`!
  let K_seg (k : Fin m) : Set M := F_patch.extMap '' ((fun u : Euc2 => euc2ProdToEuc4 (u, 0)) '' K_st k)
  have hKseg_cpt (k : Fin m) : IsCompact (K_seg k) := by
    have h1 : IsCompact ((fun u : Euc2 => euc2ProdToEuc4 (u, 0)) '' K_st k) :=
      (hKst_cpt k).image (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
    exact h1.image F_patch.contMDiff_extMap.continuous
  have hKseg_sub_core (k : Fin m) : K_seg k ⊆ Set.range F_patch.core := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    let uC : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp (hKst_ball k hu)).le⟩
    exact ⟨uC, (F_patch.extMap_eq (uC, ⟨0, mem_closedBall_self zero_le_one⟩)).symm⟩
  have hKseg_pw : Pairwise fun k₁ k₂ => Disjoint (K_seg k₁) (K_seg k₂) := fun k₁ k₂ hne => by
    dsimp only; rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨u₁, hu₁, rfl⟩, rfl⟩ ⟨_, ⟨u₂, hu₂, rfl⟩, hEq⟩
    have hb₁ := mem_ball_zero_iff.mp (hKst_ball k₁ hu₁)
    have hb₂ := mem_ball_zero_iff.mp (hKst_ball k₂ hu₂)
    have hEq4 := hF_inj_ext
      ⟨(⟨u₁, mem_closedBall_zero_iff.mpr hb₁.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
      ⟨(⟨u₂, mem_closedBall_zero_iff.mpr hb₂.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
      hEq.symm
    have huEq : u₁ = u₂ := by
      have := congrArg (fun w : Euc4 => (euc4ToEuc2Prod w).1) hEq4
      simpa [handleToEuc4] using this
    exact Set.disjoint_left.mp (hKst_pw hne) hu₁ (huEq ▸ hu₂)
  have hKseg_u_mem : ∀ {k : Fin m} {u : Euc2}, u ∈ OpenD2 →
      F_patch.extMap (euc2ProdToEuc4 (u, 0)) ∈ K_seg k → u ∈ K_st k := fun {k u} hub hmem => by
    rcases hmem with ⟨_, ⟨v, hv, rfl⟩, hEq⟩
    have hvb := mem_ball_zero_iff.mp (hKst_ball k hv)
    have hEq4 := hF_inj_ext
      ⟨(⟨v, mem_closedBall_zero_iff.mpr hvb.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
      ⟨(⟨u, mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hub).le⟩, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
      hEq
    have hvu : v = u := by
      have := congrArg (fun w : Euc4 => (euc4ToEuc2Prod w).1) hEq4
      simpa [handleToEuc4] using this
    exact hvu ▸ hv
  have hu_s_in_Kst (k : Fin m) : u_s k ∈ K_st k := by
    rw [← hΦst_a k]; exact hStrip_mem k (WithLp.toLp 2 ![0, 0])
      ⟨by simp; linarith [hεst0], by simp; linarith [hεst0]⟩ (by simp; linarith [hεst0])
  have hu_e_in_Kst (k : Fin m) : u_e k ∈ K_st k := by
    rw [← hΦst_b k]; exact hStrip_mem k (WithLp.toLp 2 ![1, 0])
      ⟨by simp; linarith [hεst0], by simp; linarith [hεst0]⟩ (by simp; linarith [hεst0])
  have hCore_cl : IsClosed (Set.range F_patch.core) := (isCompact_range F_patch.core.continuous).isClosed
  let P_e_far (j : Fin m) : Set StandardHandle := {p : StandardHandle | r_mid_e j ≤ ‖(p.1 : Euc2)‖}
  have hPefar_cpt (j : Fin m) : IsCompact (P_e_far j) :=
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have hρe_ex : ∀ j : Fin m, ∃ ρ_e : ℝ, 0 < ρ_e ∧ ρ_e ≤ 1 / 32 ∧
      (∀ p ∈ P_e_far j, ‖(p.2 : Euc2)‖ ≤ ρ_e → (D_e j).disc.framing p ∉ Set.range F_patch.core) ∧
      (∀ (k : Fin m), k ≠ j → ∀ p : StandardHandle, ‖(p.2 : Euc2)‖ ≤ ρ_e → (D_e j).disc.framing p ∉ K_seg k) := fun j => by
    obtain ⟨ρ₁, hρ₁0, hρ₁1, hρ₁⟩ := step1_exists_normal_thin_avoid_closed (hPefar_cpt j)
      (D_e j).disc.framing.continuous hCore_cl fun p hp hp0 hC => by
        have hcore : (D_e j).disc.framing p = (D_e j).disc.core p.1 := by
          change (D_e j).disc.framing p = (D_e j).disc.framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
          congr 1; exact Prod.ext rfl (Subtype.ext hp0)
        rw [hcore] at hC
        have hx0 := hUniq_e j p.1 hC
        have hge : r_mid_e j ≤ ‖(p.1 : Euc2)‖ := hp
        rw [hx0] at hge; simp at hge; linarith [hrme0 j]
    let A_oth : Set M := ⋃ (k : Fin m) (_ : k ≠ j), K_seg k
    have hAoth_cl : IsClosed A_oth :=
      isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ => (hKseg_cpt k).isClosed
    obtain ⟨ρ₂, hρ₂0, hρ₂1, hρ₂⟩ := step1_exists_normal_thin_avoid_closed isCompact_univ
      (D_e j).disc.framing.continuous hAoth_cl fun p _ hp0 hA => by
        have hcore : (D_e j).disc.framing p = (D_e j).disc.core p.1 := by
          change (D_e j).disc.framing p = (D_e j).disc.framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
          congr 1; exact Prod.ext rfl (Subtype.ext hp0)
        rw [hcore] at hA
        rcases mem_iUnion₂.mp hA with ⟨k, hkj, hkmem⟩
        have hx0 := hUniq_e j p.1 (hKseg_sub_core k hkmem)
        rw [hx0, hHit_e j] at hkmem
        exact Set.disjoint_left.mp (hKst_pw hkj) (hKseg_u_mem (hue_open j) hkmem) (hu_e_in_Kst j)
    refine ⟨min (1 / 32) (min ρ₁ ρ₂), lt_min (by norm_num) (lt_min hρ₁0 hρ₂0), min_le_left _ _,
      fun p hp hle => hρ₁ p hp (hle.trans ((min_le_right _ _).trans (min_le_left _ _))),
      fun k hkj p hle hmem => hρ₂ p trivial (hle.trans ((min_le_right _ _).trans (min_le_right _ _)))
        (mem_iUnion₂.mpr ⟨k, hkj, hmem⟩)⟩
  choose ρ_e_thin hρe0 hρe32 hρe_far hρe_oth using hρe_ex
  let D_e_th : ∀ k : Fin m, SmoothCap4D ((b_e k).subDisc (by norm_num : |(0 : ℝ)| ≤ 1 / 16) (hρe0 k) (hρe32 k)) :=
    fun k => (D_e k).subCap (by norm_num : |(0 : ℝ)| ≤ 1 / 16) (hρe0 k) (hρe32 k)
  let P_s_ann (j : Fin m) : Set StandardHandle :=
    {p : StandardHandle | r_mid_s j ≤ ‖(p.1 : Euc2) - (x_s j : Euc2)‖ ∧ ‖(p.1 : Euc2) - (x_s j : Euc2)‖ ≤ r_0 j}
  let P_s_ball (j : Fin m) : Set StandardHandle :=
    {p : StandardHandle | ‖(p.1 : Euc2) - (x_s j : Euc2)‖ ≤ r_0 j}
  have hPsann_cpt (j : Fin m) : IsCompact (P_s_ann j) :=
    ((isClosed_le continuous_const ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm).inter
      (isClosed_le ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm continuous_const)).isCompact
  have hPsball_cpt (j : Fin m) : IsCompact (P_s_ball j) :=
    (isClosed_le ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm continuous_const).isCompact
  have hρloc_ex : ∀ j : Fin m, ∃ ρ_l : ℝ, 0 < ρ_l ∧ ρ_l ≤ 1 ∧
      (∀ p ∈ P_s_ann j, ‖(p.2 : Euc2)‖ ≤ ρ_l → (C_fam (own j)).disc.framing p ∉ K_seg j) ∧
      (∀ k : Fin m, k ≠ j → ∀ p ∈ P_s_ball j, ‖(p.2 : Euc2)‖ ≤ ρ_l → (C_fam (own j)).disc.framing p ∉ K_seg k) := fun j => by
    obtain ⟨ρ₁, hρ₁0, hρ₁1, hρ₁⟩ := step1_exists_normal_thin_avoid_closed (hPsann_cpt j)
      (C_fam (own j)).disc.framing.continuous (hKseg_cpt j).isClosed fun p hp hp0 hK => by
        have hcore : (C_fam (own j)).disc.framing p = (C_fam (own j)).disc.core p.1 := by
          change (C_fam (own j)).disc.framing p = (C_fam (own j)).disc.framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
          congr 1; exact Prod.ext rfl (Subtype.ext hp0)
        rw [hcore] at hK
        rcases hC_core_hits (own j) p.1 (hKseg_sub_core j hK) with ⟨k', hk'_own, hp1⟩ | ⟨u, huZ, hEq⟩
        · by_cases hk' : k' = j
          · subst hk'; have hge : r_mid_s k' ≤ ‖(p.1 : Euc2) - (x_s k' : Euc2)‖ := hp.1
            rw [hp1, sub_self, norm_zero] at hge; linarith [hrms0 k']
          · have hsep := hx_disj k' j hk' hk'_own
            have hle : ‖(p.1 : Euc2) - (x_s j : Euc2)‖ ≤ r_0 j := hp.2
            rw [hp1] at hle; linarith [hr0_pos k', hr0_pos j]
        · rw [hEq] at hK
          exact Set.disjoint_left.mp (hKst_Z j) (hKseg_u_mem (hZbase_sub huZ) hK) huZ
    let A_oth : Set M := ⋃ (k : Fin m) (_ : k ≠ j), K_seg k
    have hAoth_cl : IsClosed A_oth :=
      isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ => (hKseg_cpt k).isClosed
    obtain ⟨ρ₂, hρ₂0, hρ₂1, hρ₂⟩ := step1_exists_normal_thin_avoid_closed (hPsball_cpt j)
      (C_fam (own j)).disc.framing.continuous hAoth_cl fun p hp hp0 hA => by
        have hcore : (C_fam (own j)).disc.framing p = (C_fam (own j)).disc.core p.1 := by
          change (C_fam (own j)).disc.framing p = (C_fam (own j)).disc.framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
          congr 1; exact Prod.ext rfl (Subtype.ext hp0)
        rw [hcore] at hA
        rcases mem_iUnion₂.mp hA with ⟨k, hkj, hkmem⟩
        rcases hC_core_hits (own j) p.1 (hKseg_sub_core k hkmem) with ⟨k', hk'_own, hp1⟩ | ⟨u, huZ, hEq⟩
        · have hk'j : k' = j := by
            by_contra hne
            have hsep := hx_disj k' j hne hk'_own
            have hle : ‖(p.1 : Euc2) - (x_s j : Euc2)‖ ≤ r_0 j := hp
            rw [hp1] at hle; linarith [hr0_pos k', hr0_pos j]
          subst hk'j
          rw [hp1, hHit_s k'] at hkmem
          exact Set.disjoint_left.mp (hKst_pw hkj) (hKseg_u_mem (hus_open k') hkmem) (hu_s_in_Kst k')
        · rw [hEq] at hkmem
          exact Set.disjoint_left.mp (hKst_Z k) (hKseg_u_mem (hZbase_sub huZ) hkmem) huZ
    refine ⟨min ρ₁ ρ₂, lt_min hρ₁0 hρ₂0, (min_le_left _ _).trans hρ₁1,
      fun p hp hle => hρ₁ p hp (hle.trans (min_le_left _ _)),
      fun k hkj p hp hle hmem => hρ₂ p hp (hle.trans (min_le_right _ _)) (mem_iUnion₂.mpr ⟨k, hkj, hmem⟩)⟩
  choose ρ_loc hρloc0 hρloc1 hρloc_ann hρloc_oth using hρloc_ex
  -- Step 5: Pairwise-disjoint open rooms `W_box k ⊇ K_seg k` avoiding all 5 closed obstacles!
  obtain ⟨V_sep, hVsep_open, hKseg_Vsep, -, hVsep_pw⟩ :=
    step1_disjoint_open_nhds_fintype (fun k : Fin m => K_seg k) Set.univ isOpen_univ hKseg_cpt
      (fun _ => subset_univ _) hKseg_pw
  have hDe_th_eq : ∀ (j : Fin m) (p : StandardHandle), ∃ q : StandardHandle,
      q.1 = p.1 ∧ ‖(q.2 : Euc2)‖ ≤ ρ_e_thin j ∧ (D_e_th j).disc.framing p = (D_e j).disc.framing q := fun j p => by
    have hq_norm : ‖ρ_e_thin j • p.2.1‖ ≤ ρ_e_thin j := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρe0 j)]
      nlinarith [hρe0 j, mem_closedBall_zero_iff.mp p.2.2]
    let q : StandardHandle := (p.1, ⟨ρ_e_thin j • p.2.1, mem_closedBall_zero_iff.mpr (by linarith [hρe32 j])⟩)
    refine ⟨q, rfl, hq_norm, ?_⟩
    rw [← (D_e_th j).disc.extMap_eq, ← (D_e j).disc.extMap_eq]
    change (D_e j).disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod (handleToEuc4 p)).1,
      WithLp.toLp 2 ![ρ_e_thin j * (euc4ToEuc2Prod (handleToEuc4 p)).2 0,
        Real.sin 0 + ρ_e_thin j * (euc4ToEuc2Prod (handleToEuc4 p)).2 1])) = _
    congr 1; rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, Real.sin_zero, zero_add]
    apply congrArg euc2ProdToEuc4; refine Prod.ext rfl ?_
    ext i; fin_cases i <;> simp [q]
  have hDe_th_far_disj : ∀ k : Fin m, Disjoint ((D_e_th k).disc.framing '' P_e_far k) (K_seg k) := fun k => by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hK
    obtain ⟨q, hq1, hq_norm, hEqD⟩ := hDe_th_eq k p
    rw [hEqD] at hK
    exact hρe_far k q (show r_mid_e k ≤ ‖(q.1 : Euc2)‖ by rw [hq1]; exact hp) hq_norm (hKseg_sub_core k hK)
  have hDe_th_oth_disj : ∀ k j : Fin m, j ≠ k → Disjoint (Set.range (D_e_th j).disc.framing) (K_seg k) := fun k j hjk => by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
    obtain ⟨q, -, hq_norm, hEqD⟩ := hDe_th_eq j p
    rw [hEqD] at hK
    exact hρe_oth j k hjk.symm q hq_norm hK
  let B_bad (k : Fin m) : Set M :=
    (⋃ (j : Fin m) (_ : j ≠ k), Set.range (D_e_th j).disc.framing) ∪
    ((D_e_th k).disc.framing '' P_e_far k) ∪
    (⋃ (i : Fin N), (C_fam i).disc.framing '' {p : StandardHandle |
      ∀ j : Fin m, own j = i → r_0 j ≤ ‖(p.1 : Euc2) - (x_s j : Euc2)‖}) ∪
    ((C_fam (own k)).disc.framing '' {p : StandardHandle | p ∈ P_s_ann k ∧ ‖(p.2 : Euc2)‖ ≤ ρ_loc k}) ∪
    (⋃ (j : Fin m) (_ : j ≠ k), (C_fam (own j)).disc.framing '' {p : StandardHandle |
      p ∈ P_s_ball j ∧ ‖(p.2 : Euc2)‖ ≤ ρ_loc j})
  have hBbad_cl (k : Fin m) : IsClosed (B_bad k) := by
    have h1 : IsClosed (⋃ (j : Fin m) (_ : j ≠ k), Set.range (D_e_th j).disc.framing) :=
      isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => (isCompact_range (D_e_th j).disc.framing.continuous).isClosed
    have h2 : IsClosed ((D_e_th k).disc.framing '' P_e_far k) :=
      ((hPefar_cpt k).image (D_e_th k).disc.framing.continuous).isClosed
    have h3 : IsClosed (⋃ (i : Fin N), (C_fam i).disc.framing '' {p : StandardHandle |
        ∀ j : Fin m, own j = i → r_0 j ≤ ‖(p.1 : Euc2) - (x_s j : Euc2)‖}) :=
      isClosed_iUnion_of_finite fun i => by
        have hc : IsClosed {p : StandardHandle | ∀ j : Fin m, own j = i → r_0 j ≤ ‖(p.1 : Euc2) - (x_s j : Euc2)‖} := by
          rw [show {p : StandardHandle | ∀ j : Fin m, own j = i → r_0 j ≤ ‖(p.1 : Euc2) - (x_s j : Euc2)‖} =
              ⋂ (j : Fin m) (_ : own j = i), {p : StandardHandle | r_0 j ≤ ‖(p.1 : Euc2) - (x_s j : Euc2)‖} by ext p; simp]
          exact isClosed_iInter fun j => isClosed_iInter fun _ =>
            isClosed_le continuous_const ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
        exact (hc.isCompact.image (C_fam i).disc.framing.continuous).isClosed
    have h4 : IsClosed ((C_fam (own k)).disc.framing '' {p : StandardHandle | p ∈ P_s_ann k ∧ ‖(p.2 : Euc2)‖ ≤ ρ_loc k}) :=
      (((hPsann_cpt k).inter_right (isClosed_le (continuous_subtype_val.comp continuous_snd).norm continuous_const)).image
        (C_fam (own k)).disc.framing.continuous).isClosed
    have h5 : IsClosed (⋃ (j : Fin m) (_ : j ≠ k), (C_fam (own j)).disc.framing '' {p : StandardHandle |
        p ∈ P_s_ball j ∧ ‖(p.2 : Euc2)‖ ≤ ρ_loc j}) :=
      isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ =>
        (((hPsball_cpt j).inter_right (isClosed_le (continuous_subtype_val.comp continuous_snd).norm continuous_const)).image
          (C_fam (own j)).disc.framing.continuous).isClosed
    exact (((h1.union h2).union h3).union h4).union h5
  have hBbad_disj (k : Fin m) : Disjoint (B_bad k) (K_seg k) := by
    refine Disjoint.union_left (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_) ?_) ?_
    · exact disjoint_iUnion_left.mpr fun j => disjoint_iUnion_left.mpr fun hjk => hDe_th_oth_disj k j hjk
    · exact hDe_th_far_disj k
    · exact disjoint_iUnion_left.mpr fun i => (hC_far_disj_F i).mono_right (hKseg_sub_core k)
    · rw [Set.disjoint_left]; rintro _ ⟨p, ⟨hp, hle⟩, rfl⟩ hK; exact hρloc_ann k p hp hle hK
    · refine disjoint_iUnion_left.mpr fun j => disjoint_iUnion_left.mpr fun hjk => ?_
      rw [Set.disjoint_left]; rintro _ ⟨p, ⟨hp, hle⟩, rfl⟩ hK; exact hρloc_oth j k hjk.symm p hp hle hK
  let W_box (k : Fin m) : Set M := ((V_sep k ∩ O_F) \ A_ext) \ B_bad k
  have hWbox_open (k : Fin m) : IsOpen (W_box k) :=
    (((hVsep_open k).inter hO_open).sdiff hAext_cl).sdiff (hBbad_cl k)
  have hKseg_Wbox (k : Fin m) : K_seg k ⊆ W_box k := fun y hy =>
    ⟨⟨⟨hKseg_Vsep k hy, hCore_sub_O (hKseg_sub_core k hy)⟩,
      Set.disjoint_left.mp hAext_disj_core.symm (hKseg_sub_core k hy)⟩,
      Set.disjoint_left.mp (hBbad_disj k).symm hy⟩
  have hBox_ex : ∀ k : Fin m, ∃ δ : ℝ, 0 < δ ∧ δ ≤ min (1 / 2) ε_st ∧
      ∀ p : Euc4, ‖(euc4ToEuc2Prod p).1‖ ≤ δ →
        (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-δ) (1 + δ) →
        |(euc4ToEuc2Prod p).2 1| ≤ δ →
        p ∈ U_Ψ k ∧ Ψ k p ∈ W_box k := fun k => by
    have hOpen : IsOpen (U_Ψ k ∩ Ψ k ⁻¹' W_box k) :=
      (hΨ_cd k).continuousOn.isOpen_inter_preimage (hUΨ_open k) (hWbox_open k)
    have hSeg : ∀ t ∈ Set.Icc (0 : ℝ) 1, euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0]) ∈ U_Ψ k ∩ Ψ k ⁻¹' W_box k := fun t ht => by
      have hst : Φ_st k (WithLp.toLp 2 ![t, 0]) ∈ K_st k :=
        hStrip_mem k (WithLp.toLp 2 ![t, 0]) ⟨by simp; linarith [ht.1], by simp; linarith [ht.2]⟩ (by simp; linarith)
      refine ⟨⟨by simp, by simpa using hKst_ball k hst⟩, hKseg_Wbox k ?_⟩
      change F_patch.extMap (euc2ProdToEuc4 (Φ_st k (WithLp.toLp 2 ![t, 0]), 0)) ∈ K_seg k
      exact ⟨_, ⟨_, hst, rfl⟩, rfl⟩
    obtain ⟨δ₀, hδ₀, hδ₀_sub⟩ := step1_exists_tubeBox_subset_open hOpen hSeg
    let δ : ℝ := min δ₀ (min (1 / 2) ε_st)
    exact ⟨δ, lt_min hδ₀ (lt_min (by norm_num) hεst0), min_le_right _ _, fun p hy hs0 hs1 =>
      hδ₀_sub p (hy.trans (min_le_left _ _))
        ⟨(by linarith [min_le_left δ₀ (min (1 / 2) ε_st), hs0.1]),
         (by linarith [min_le_left δ₀ (min (1 / 2) ε_st), hs0.2])⟩
        (hs1.trans (min_le_left _ _))⟩
  choose δ_box hδbox0 hδbox_le hδbox_sub using hBox_ex
  -- Step 6: Build thinned end germs `H_e_th k` and invoke `exists_matched_tubeNeck4D_disj`!
  let L_ve (k : Fin m) : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (ρ_e_thin k • euc4SndCLM))
  let H_e_th (k : Fin m) : Euc4 → Euc4 := fun w => H_e k (L_ve k w)
  have hTube_ex : ∀ k : Fin m, ∃ (b_q sgnV1 : Bool) (r ρ wScale : ℝ) (U_euc : Set Euc4) (φ_euc : Euc4 → Euc4),
      0 < r ∧ r ≤ r_mid_s k / 3 ∧ r ≤ r_mid_e k / 3 ∧ r < r_H k / 4 ∧
      0 < ρ ∧ ρ ≤ ρ_loc k ∧ ρ < r_H k / 4 ∧
      0 < wScale ∧ wScale ≤ tubeMaxWidth ∧
      IsOpen U_euc ∧ ContDiffOn ℝ ∞ φ_euc U_euc ∧
      (∀ w ∈ U_euc, Function.Bijective (fderiv ℝ φ_euc w)) ∧ Set.InjOn φ_euc U_euc ∧
      (∀ z : Euc4, 63 / 128 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 129 / 128 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 9 / 8 → tubeNeck4D 1 1 wScale z ∈ U_euc) ∧
      (∀ u v : Euc2, 63 / 64 ≤ ‖u‖ → ‖u‖ ≤ 129 / 128 → ‖v‖ ≤ 9 / 8 →
        φ_euc (tubeNeck4D 1 1 wScale (euc2ProdToEuc4 (u, v))) = H_s k (euc2ProdToEuc4 (r • u, ρ • v))) ∧
      (∀ u v : Euc2, 63 / 128 ≤ ‖u‖ → ‖u‖ ≤ 65 / 128 → ‖v‖ ≤ 9 / 8 →
        φ_euc (tubeNeck4D 1 1 wScale (euc2ProdToEuc4 (u, v))) =
          euc2ProdToEuc4 (0, WithLp.toLp 2 ![1, 0]) +
            H_e_th k (euc2ProdToEuc4 (r • tgReflX2D b_q (((3 / 2 - ‖u‖) * ‖u‖⁻¹) • u),
              ρ • tgReflY2D sgnV1 (tgReflX2D false v)))) ∧
      (∀ z : Euc4, 63 / 128 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 129 / 128 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 9 / 8 →
        let p := φ_euc (tubeNeck4D 1 1 wScale z)
        0 < ‖(euc4ToEuc2Prod p).1‖ ∧ ‖(euc4ToEuc2Prod p).1‖ ≤ δ_box k ∧
        (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-(δ_box k)) (1 + δ_box k) ∧ |(euc4ToEuc2Prod p).2 1| ≤ δ_box k) ∧
      (∀ u v u_s w_s : Euc2, 1 / 2 ≤ ‖u‖ → ‖u‖ < 1 → ‖v‖ ≤ 1 →
        r ≤ ‖u_s‖ → ‖u_s‖ ≤ r_H k / 2 → ‖w_s‖ ≤ ρ →
        φ_euc (tubeNeck4D 1 1 wScale (euc2ProdToEuc4 (u, v))) ≠ H_s k (euc2ProdToEuc4 (u_s, w_s))) ∧
      (∀ u v u_e w_e : Euc2, 1 / 2 < ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        r ≤ ‖u_e‖ → ‖u_e‖ ≤ r_H k / 2 → ‖w_e‖ ≤ ρ →
        φ_euc (tubeNeck4D 1 1 wScale (euc2ProdToEuc4 (u, v))) ≠
          euc2ProdToEuc4 (0, WithLp.toLp 2 ![1, 0]) + H_e_th k (euc2ProdToEuc4 (u_e, w_e))) := fun k => by
    have hHs_cd' : ContDiffOn ℝ ∞ (H_s k) (Metric.ball (0 : Euc4) (r_H k)) :=
      (hHs_cd k).mono (Metric.ball_subset_ball (min_le_left _ _))
    have hHe_cd' : ContDiffOn ℝ ∞ (H_e k) (Metric.ball (0 : Euc4) (r_H k)) :=
      (hHe_cd k).mono (Metric.ball_subset_ball (min_le_right _ _))
    obtain ⟨-, hHeth_cd, hHeth0, hHeth_bij, hAeth_bij, hHeth_ax⟩ :=
      m2_04a_germ_scaleV (hrH0 k) (hρe0 k) ((hρe32 k).trans (by norm_num)) hHe_cd' (hHe0 k) (hHe_bij k) (hAe_bij k)
        (fun u hu0 huH => hHe_ax k u hu0 (huH.trans_le (min_le_right _ _)))
    obtain ⟨b_q, sgnV1, r, ρ, wScale, U_euc, φ_euc,
      hr0, hrs, hre, hrH4, hρ0, hρl, hρH4, hw0, hwM, -, hUe_open, hφ_cd, hφ_bij, hφ_inj,
      hdom, hout, hin, hbox, hdisj_s, hdisj_e⟩ :=
      exists_matched_tubeNeck4D_disj zero_lt_one (hδbox0 k) (hδbox0 k) (hrH0 k)
        (div_pos (hrms0 k) (by norm_num : (0 : ℝ) < 3)) (div_pos (hrme0 k) (by norm_num : (0 : ℝ) < 3)) (hρloc0 k)
        hHs_cd' (hHs0 k) (hHs_bij k) (hAs_bij k)
        (fun u hu0 huH => hHs_ax k u hu0 (huH.trans_le (min_le_left _ _)))
        hHeth_cd hHeth0 hHeth_bij hAeth_bij hHeth_ax
    exact ⟨b_q, sgnV1, r, ρ, wScale, U_euc, φ_euc,
      hr0, hrs, hre, hrH4, hρ0, hρl, hρH4, hw0, hwM, hUe_open, hφ_cd, hφ_bij, hφ_inj,
      hdom, hout, hin, hbox, hdisj_s, hdisj_e⟩
  choose b_q sgnV1 r_k ρ_k wScale U_euc φ_euc
    hrk0 hrk_s hrk_e hrk_H hρk0 hρk_loc hρk_H hwk0 hwk_max
    hUe_open hφe_cd hφe_bij hφe_inj hφe_dom hφe_out hφe_in hφe_box hφe_disj_s hφe_disj_e using hTube_ex
  let U_tube (k : Fin m) : Set Euc4 := U_euc k ∩ φ_euc k ⁻¹' U_Ψ k
  let φ_tube (k : Fin m) : Euc4 → M := Ψ k ∘ φ_euc k
  have hLve_apply (k : Fin m) (w : Euc4) :
      L_ve k w = euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, ρ_e_thin k • (euc4ToEuc2Prod w).2) := rfl
  have hDe_th_ext (k : Fin m) (w : Euc4) : (D_e_th k).disc.extMap w = (D_e k).disc.extMap (L_ve k w) := by
    rw [hLve_apply]
    change (D_e k).disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1,
      WithLp.toLp 2 ![ρ_e_thin k * (euc4ToEuc2Prod w).2 0, Real.sin 0 + ρ_e_thin k * (euc4ToEuc2Prod w).2 1])) = _
    congr 1; rw [Real.sin_zero, zero_add]
    apply congrArg euc2ProdToEuc4; refine Prod.ext rfl ?_
    ext i; fin_cases i <;> simp
  have hNorm_ball (k : Fin m) {u v : Euc2} (hu : ‖u‖ ≤ r_H k / 2) (hv : ‖v‖ ≤ ρ_k k) :
      euc2ProdToEuc4 (u, v) ∈ Metric.ball (0 : Euc4) (r_H k) := by
    rw [Metric.mem_ball, dist_zero_right]
    have hle : ‖euc2ProdToEuc4 (u, v)‖ ≤ ‖u‖ + ‖v‖ := by
      have hsq : ‖euc2ProdToEuc4 (u, v)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, euc2_norm_sq_expand, euc2_norm_sq_expand, Fin.sum_univ_four]
        simp only [euc2ProdToEuc4, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3,
          Real.norm_eq_abs, sq_abs]
        ring
      nlinarith [norm_nonneg (euc2ProdToEuc4 (u, v)), norm_nonneg u, norm_nonneg v]
    linarith [hρk_H k, hrH0 k]
  refine ⟨b_q, sgnV1, r_k, r_mid_s, r_mid_e, ρ_k, ρ_e_thin, wScale, hρe0, hρe32, U_tube, φ_tube,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact ⟨hrk0 k, by linarith [hrk_s k, hrms0 k], min_le_left _ _,
      by linarith [hrk_e k, hrme0 k], (min_le_left _ _).trans_lt (by norm_num),
      hρk0 k, (hρk_loc k).trans (hρloc1 k), hwk0 k, hwk_max k⟩
  · intro k; exact (hφe_cd k).continuousOn.isOpen_inter_preimage (hUe_open k) (hUΨ_open k)
  · intro k; rintro _ ⟨z, ⟨hz1, hz2, hz3⟩, rfl⟩
    have hbd := hφe_box k z (by linarith) (by linarith) (by linarith)
    exact ⟨hφe_dom k z (by linarith) (by linarith) (by linarith), (hδbox_sub k _ hbd.2.1 hbd.2.2.1 hbd.2.2.2).1⟩
  · intro k; exact (hΨ_cd k).comp ((hφe_cd k).mono inter_subset_left).contMDiffOn fun _ hw => hw.2
  · intro k w hw
    have h1 : DifferentiableAt ℝ (chartAt Euc4 (Ψ k (φ_euc k w)) ∘ Ψ k) (φ_euc k w) := by
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (Ψ k (φ_euc k w))) (Ψ k (φ_euc k w)) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact ((hch.comp _ ((hΨ_cd k).contMDiffAt ((hUΨ_open k).mem_nhds hw.2))).contDiffAt).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (φ_euc k) w := ((hφe_cd k).contDiffAt ((hUe_open k).mem_nhds hw.1)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (Ψ k (φ_euc k w)) ∘ Ψ k) ∘ φ_euc k) w)
    rw [fderiv_comp w h1 h2]
    exact (hΨ_bij k (φ_euc k w) hw.2).comp (hφe_bij k w hw.1)
  · intro k; rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ hEq
    have hb₁ := hφe_box k z₁ (by linarith [hz₁.1]) (by linarith [hz₁.2.1]) (by linarith [hz₁.2.2])
    have hb₂ := hφe_box k z₂ (by linarith [hz₂.1]) (by linarith [hz₂.2.1]) (by linarith [hz₂.2.2])
    exact hφe_inj k (hφe_dom k z₁ (by linarith [hz₁.1]) (by linarith [hz₁.2.1]) (by linarith [hz₁.2.2]))
      (hφe_dom k z₂ (by linarith [hz₂.1]) (by linarith [hz₂.2.1]) (by linarith [hz₂.2.2]))
      (hΨ_inj k (hδbox_sub k _ hb₁.2.1 hb₁.2.2.1 hb₁.2.2.2).1 (hδbox_sub k _ hb₂.2.1 hb₂.2.2.1 hb₂.2.2.2).1 hEq)
  · intro k z hz1 hz2
    have hEq := hφe_out k (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2 (by linarith) (by linarith) (by linarith)
    rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hEq
    change Ψ k (φ_euc k (tubeNeck4D 1 1 (wScale k) z)) = _
    rw [hEq]
    have hball : euc2ProdToEuc4 (r_k k • (euc4ToEuc2Prod z).1, ρ_k k • (euc4ToEuc2Prod z).2) ∈
        Metric.ball (0 : Euc4) (r_Hs k) :=
      Metric.ball_subset_ball (min_le_left _ _) (hNorm_ball k
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hrk0 k), hz1, mul_one]; linarith [hrk_H k, hrH0 k])
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρk0 k)]; nlinarith [hρk0 k]))
    rw [(hHs_eq k _ hball).2]
    congr 1; ext i; fin_cases i <;> simp [euc2ProdToEuc4, add_comm]
  · intro k z hz1 hz2
    have hEq := hφe_in k (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2 (by linarith) (by linarith) (by linarith)
    rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hEq
    have h2eq : ((3 / 2 - ‖(euc4ToEuc2Prod z).1‖) * ‖(euc4ToEuc2Prod z).1‖⁻¹) = (2 : ℝ) := by rw [hz1]; norm_num
    rw [h2eq] at hEq
    change Ψ k (φ_euc k (tubeNeck4D 1 1 (wScale k) z)) = _
    rw [hEq, hDe_th_ext k]
    have hball : euc2ProdToEuc4 (r_k k • tgReflX2D (b_q k) ((2 : ℝ) • (euc4ToEuc2Prod z).1),
        ρ_k k • tgReflY2D (sgnV1 k) (tgReflX2D false (euc4ToEuc2Prod z).2)) ∈ Metric.ball (0 : Euc4) (r_H k) :=
      hNorm_ball k
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hrk0 k), tgReflX2D_norm, norm_smul, Real.norm_eq_abs,
              abs_of_pos (by norm_num : (0 : ℝ) < 2), hz1]; linarith [hrk_H k, hrH0 k])
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρk0 k), tgReflY2D_norm, tgReflX2D_norm]; nlinarith [hρk0 k])
    have hLv_ball : L_ve k _ ∈ Metric.ball (0 : Euc4) (r_He k) :=
      Metric.ball_subset_ball (min_le_right _ _) ((m2_04a_germ_scaleV (hrH0 k) (hρe0 k) ((hρe32 k).trans (by norm_num))
        ((hHe_cd k).mono (Metric.ball_subset_ball (min_le_right _ _))) (hHe0 k) (hHe_bij k) (hAe_bij k)
        (fun u hu0 huH => hHe_ax k u hu0 (huH.trans_le (min_le_right _ _)))).1 _ hball)
    exact (hHe_eq k _ hLv_ball).2
  · intro k; rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hbd := hφe_box k z (by linarith [hz.1]) (by linarith [hz.2.1]) (by linarith [hz.2.2])
    obtain ⟨hU, hW⟩ := hδbox_sub k _ hbd.2.1 hbd.2.2.1 hbd.2.2.2
    let p_in : StandardHandle :=
      (⟨Φ_st k (euc4ToEuc2Prod (φ_euc k (tubeNeck4D 1 1 (wScale k) z))).2,
        mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hU.2).le⟩,
       ⟨(euc4ToEuc2Prod (φ_euc k (tubeNeck4D 1 1 (wScale k) z))).1, mem_closedBall_zero_iff.mpr hU.1.le⟩)
    have hTh : Ψ k (φ_euc k (tubeNeck4D 1 1 (wScale k) z)) ∈
        F_patch.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
      ⟨p_in, hU.2, (F_patch.extMap_eq p_in).symm⟩
    have hNotB : Ψ k (φ_euc k (tubeNeck4D 1 1 (wScale k) z)) ∉ Set.range b_F.map :=
      Set.disjoint_left.mp F_cap.open_disj_bdy hTh
    exact ⟨⟨hW.1.1.2, hTh⟩, fun h => h.elim (fun h1 => h1.elim (hΨ_not_core k _ hU hbd.1) hW.1.2) hNotB⟩
  · intro k₁ k₂ hne; rw [Set.disjoint_left]
    rintro y ⟨_, ⟨z₁, hz₁, rfl⟩, rfl⟩ ⟨_, ⟨z₂, hz₂, rfl⟩, hEq⟩
    have hb₁ := hφe_box k₁ z₁ (by linarith [hz₁.1]) (by linarith [hz₁.2.1]) (by linarith [hz₁.2.2])
    have hb₂ := hφe_box k₂ z₂ (by linarith [hz₂.1]) (by linarith [hz₂.2.1]) (by linarith [hz₂.2.2])
    have hW₁ := (hδbox_sub k₁ _ hb₁.2.1 hb₁.2.2.1 hb₁.2.2.2).2.1.1.1
    have hW₂ := (hδbox_sub k₂ _ hb₂.2.1 hb₂.2.2.1 hb₂.2.2.2).2.1.1.1
    change Ψ k₂ (φ_euc k₂ (tubeNeck4D 1 1 (wScale k₂) z₂)) = Ψ k₁ (φ_euc k₁ (tubeNeck4D 1 1 (wScale k₁) z₁)) at hEq
    rw [hEq] at hW₂
    exact Set.disjoint_left.mp (hVsep_pw hne) hW₁ hW₂
  · intro k i u v hu hv hrk_ge hρ_le
    let pH : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu⟩, ⟨v, mem_closedBall_zero_iff.mpr hv⟩)
    have hEq_fr : (C_fam i).disc.extMap (euc2ProdToEuc4 (u, v)) = (C_fam i).disc.framing pH :=
      (C_fam i).disc.extMap_eq pH
    have hnot_W_if : ∀ (y : M), y ∈ B_bad k → ∀ z : Euc4, 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ →
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → φ_tube k (tubeNeck4D 1 1 (wScale k) z) ≠ y :=
      fun y hy z hz1 hz2 hz3 hEq => by
        have hbd := hφe_box k z (by linarith) (by linarith) (by linarith)
        have hnot := (hδbox_sub k _ hbd.2.1 hbd.2.2.1 hbd.2.2.2).2.2
        change Ψ k (φ_euc k (tubeNeck4D 1 1 (wScale k) z)) = y at hEq
        exact hnot (hEq.symm ▸ hy)
    by_cases hFar : ∀ j : Fin m, own j = i → r_0 j ≤ ‖u - (x_s j : Euc2)‖
    · have hInB : (C_fam i).disc.extMap (euc2ProdToEuc4 (u, v)) ∈ B_bad k := by
        rw [hEq_fr]; exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i, ⟨pH, hFar, rfl⟩⟩)))
      exact ⟨fun _ hmem => by rcases hmem with ⟨_, ⟨z, hz, rfl⟩, hEq⟩; exact hnot_W_if _ hInB z hz.1 hz.2.1 hz.2.2 hEq,
        fun _ hmem => by rcases hmem with ⟨_, ⟨z, hz, rfl⟩, hEq⟩; exact hnot_W_if _ hInB z hz.1 hz.2.1.le hz.2.2 hEq⟩
    · push Not at hFar; obtain ⟨j, hj_own, hj_lt⟩ := hFar
      have hj_v : ‖v‖ ≤ ρ_loc j := (hρ_le j hj_own hj_lt.le).trans (hρk_loc j)
      by_cases hjk : j = k
      · subst hjk
        refine ⟨fun hne => absurd hj_own hne, fun _ hmem => ?_⟩
        rcases hmem with ⟨_, ⟨z, hz, rfl⟩, hEq⟩
        by_cases hmid : r_mid_s j ≤ ‖u - (x_s j : Euc2)‖
        · have hInB : (C_fam i).disc.extMap (euc2ProdToEuc4 (u, v)) ∈ B_bad j := by
            rw [hEq_fr, ← hj_own]; exact Or.inl (Or.inr ⟨pH, ⟨⟨hmid, hj_lt.le⟩, hj_v⟩, rfl⟩)
          exact hnot_W_if _ hInB z hz.1 hz.2.1.le hz.2.2 hEq
        · push Not at hmid
          have hball : euc2ProdToEuc4 (u - (x_s j : Euc2), v) ∈ Metric.ball (0 : Euc4) (r_Hs j) :=
            Metric.ball_subset_ball (min_le_left _ _) (hNorm_ball j (hmid.le.trans (min_le_right _ _)) (hρ_le j hj_own hj_lt.le))
          have hHs_pt := hHs_eq j _ hball
          have hsh : euc2ProdToEuc4 (u - (x_s j : Euc2), v) + euc2ProdToEuc4 ((x_s j).1, 0) = euc2ProdToEuc4 (u, v) := by
            ext l; fin_cases l <;> simp [euc2ProdToEuc4]
          rw [hsh, hj_own] at hHs_pt
          have hbd := hφe_box j z (by linarith [hz.1]) (by linarith [hz.2.1]) (by linarith [hz.2.2])
          have hEqΨ : Ψ j (φ_euc j (tubeNeck4D 1 1 (wScale j) z)) = Ψ j (H_s j (euc2ProdToEuc4 (u - (x_s j : Euc2), v))) :=
            hEq.trans hHs_pt.2.symm
          have hEqEuc := hΨ_inj j (hδbox_sub j _ hbd.2.1 hbd.2.2.1 hbd.2.2.2).1 hHs_pt.1 hEqΨ
          rw [← euc2ProdToEuc4_euc4ToEuc2Prod z] at hEqEuc
          exact hφe_disj_s j (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2 (u - (x_s j : Euc2)) v
            hz.1 hz.2.1 hz.2.2 (hrk_ge j hj_own) (hmid.le.trans (min_le_right _ _)) (hρ_le j hj_own hj_lt.le) hEqEuc
      · have hInB : (C_fam i).disc.extMap (euc2ProdToEuc4 (u, v)) ∈ B_bad k := by
          rw [hEq_fr, ← hj_own]; exact Or.inr (mem_iUnion₂.mpr ⟨j, hjk, ⟨pH, ⟨hj_lt.le, hj_v⟩, rfl⟩⟩)
        exact ⟨fun _ hmem => by rcases hmem with ⟨_, ⟨z, hz, rfl⟩, hEq⟩; exact hnot_W_if _ hInB z hz.1 hz.2.1 hz.2.2 hEq,
          fun _ hmem => by rcases hmem with ⟨_, ⟨z, hz, rfl⟩, hEq⟩; exact hnot_W_if _ hInB z hz.1 hz.2.1.le hz.2.2 hEq⟩
  · intro k₁ k₂ hne; rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ hD
    have hbd := hφe_box k₁ z (by linarith [hz.1]) (by linarith [hz.2.1]) (by linarith [hz.2.2])
    exact (hδbox_sub k₁ _ hbd.2.1 hbd.2.2.1 hbd.2.2.2).2.2
      (Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion₂.mpr ⟨k₂, hne.symm, hD⟩)))))
  · intro k; rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨p, hp, hEq⟩
    have hbd := hφe_box k z (by linarith [hz.1]) (by linarith [hz.2.1]) (by linarith [hz.2.2])
    rcases hp with ⟨hp_lo, hp_hi, hp_v⟩ | hp_far
    · have hball : handleToEuc4 p ∈ Metric.ball (0 : Euc4) (r_H k) :=
        hNorm_ball k (hp_hi.trans (min_le_right _ _)) hp_v
      have hLv_ball : L_ve k (handleToEuc4 p) ∈ Metric.ball (0 : Euc4) (r_He k) :=
        Metric.ball_subset_ball (min_le_right _ _) ((m2_04a_germ_scaleV (hrH0 k) (hρe0 k) ((hρe32 k).trans (by norm_num))
          ((hHe_cd k).mono (Metric.ball_subset_ball (min_le_right _ _))) (hHe0 k) (hHe_bij k) (hAe_bij k)
          (fun u hu0 huH => hHe_ax k u hu0 (huH.trans_le (min_le_right _ _)))).1 _ hball)
      have hHe_pt := hHe_eq k _ hLv_ball
      have hEqΨ : Ψ k (φ_euc k (tubeNeck4D 1 1 (wScale k) z)) =
          Ψ k (euc2ProdToEuc4 (0, WithLp.toLp 2 ![1, 0]) + H_e_th k (handleToEuc4 p)) := by
        rw [hHe_pt.2, ← hDe_th_ext k, (D_e_th k).disc.extMap_eq]; exact hEq.symm
      have hEqEuc := hΨ_inj k (hδbox_sub k _ hbd.2.1 hbd.2.2.1 hbd.2.2.2).1 hHe_pt.1 hEqΨ
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z] at hEqEuc
      exact hφe_disj_e k (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2 p.1.1 p.2.1
        hz.1 hz.2.1 hz.2.2 hp_lo (hp_hi.trans (min_le_right _ _)) hp_v hEqEuc
    · exact (hδbox_sub k _ hbd.2.1 hbd.2.2.1 hbd.2.2.2).2.2
        (Or.inl (Or.inl (Or.inl (Or.inr ⟨p, hp_far, hEq⟩))))
  · intro k; rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨p, hp, hEq⟩
    have hbd := hφe_box k z (by linarith [hz.1]) (by linarith [hz.2.1]) (by linarith [hz.2.2])
    rcases hp with ⟨hp_lo, hp_hi, hp_v⟩ | hp_far
    · rcases lt_or_eq_of_le hz.1 with hgt | heq
      · have hball : handleToEuc4 p ∈ Metric.ball (0 : Euc4) (r_H k) :=
          hNorm_ball k (hp_hi.trans (min_le_right _ _)) hp_v
        have hLv_ball : L_ve k (handleToEuc4 p) ∈ Metric.ball (0 : Euc4) (r_He k) :=
          Metric.ball_subset_ball (min_le_right _ _) ((m2_04a_germ_scaleV (hrH0 k) (hρe0 k) ((hρe32 k).trans (by norm_num))
            ((hHe_cd k).mono (Metric.ball_subset_ball (min_le_right _ _))) (hHe0 k) (hHe_bij k) (hAe_bij k)
            (fun u hu0 huH => hHe_ax k u hu0 (huH.trans_le (min_le_right _ _)))).1 _ hball)
        have hHe_pt := hHe_eq k _ hLv_ball
        have hEqΨ : Ψ k (φ_euc k (tubeNeck4D 1 1 (wScale k) z)) =
            Ψ k (euc2ProdToEuc4 (0, WithLp.toLp 2 ![1, 0]) + H_e_th k (handleToEuc4 p)) := by
          rw [hHe_pt.2, ← hDe_th_ext k, (D_e_th k).disc.extMap_eq]; exact hEq.symm
        have hEqEuc := hΨ_inj k (hδbox_sub k _ hbd.2.1 hbd.2.2.1 hbd.2.2.2).1 hHe_pt.1 hEqΨ
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod z] at hEqEuc
        exact hφe_disj_e k (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2 p.1.1 p.2.1
          hgt hz.2.1 hz.2.2 hp_lo.le (hp_hi.trans (min_le_right _ _)) hp_v hEqEuc
      · have hEq_in := hφe_in k (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2 (by linarith [heq]) (by linarith [heq]) (by linarith [hz.2.2])
        rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hEq_in
        have h2eq : ((3 / 2 - ‖(euc4ToEuc2Prod z).1‖) * ‖(euc4ToEuc2Prod z).1‖⁻¹) = (2 : ℝ) := by rw [← heq]; norm_num
        rw [h2eq] at hEq_in
        let u_in : Euc2 := r_k k • tgReflX2D (b_q k) ((2 : ℝ) • (euc4ToEuc2Prod z).1)
        let v_in : Euc2 := ρ_k k • tgReflY2D (sgnV1 k) (tgReflX2D false (euc4ToEuc2Prod z).2)
        have hu_in_norm : ‖u_in‖ = r_k k := by
          dsimp [u_in]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hrk0 k), tgReflX2D_norm, norm_smul,
            Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← heq]; ring
        have hv_in_norm : ‖v_in‖ ≤ ρ_k k := by
          dsimp [v_in]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρk0 k), tgReflY2D_norm, tgReflX2D_norm]
          nlinarith [hρk0 k, hz.2.2]
        have hball : euc2ProdToEuc4 (u_in, v_in) ∈ Metric.ball (0 : Euc4) (r_H k) :=
          hNorm_ball k (by rw [hu_in_norm]; linarith [hrk_H k, hrH0 k]) hv_in_norm
        have hLv_ball : L_ve k (euc2ProdToEuc4 (u_in, v_in)) ∈ Metric.ball (0 : Euc4) (r_He k) :=
          Metric.ball_subset_ball (min_le_right _ _) ((m2_04a_germ_scaleV (hrH0 k) (hρe0 k) ((hρe32 k).trans (by norm_num))
            ((hHe_cd k).mono (Metric.ball_subset_ball (min_le_right _ _))) (hHe0 k) (hHe_bij k) (hAe_bij k)
            (fun u hu0 huH => hHe_ax k u hu0 (huH.trans_le (min_le_right _ _)))).1 _ hball)
        have hD_eq : (D_e_th k).disc.framing p = (D_e_th k).disc.extMap (euc2ProdToEuc4 (u_in, v_in)) := by
          rw [hEq, hDe_th_ext k]; change Ψ k (φ_euc k (tubeNeck4D 1 1 (wScale k) z)) = _
          rw [hEq_in]; exact (hHe_eq k _ hLv_ball).2
        let q_in : StandardHandle :=
          (⟨u_in, mem_closedBall_zero_iff.mpr (by rw [hu_in_norm]; linarith [hrk_e k, hrme0 k, min_le_left (1 / 2 : ℝ) (r_H k / 2)])⟩,
           ⟨v_in, mem_closedBall_zero_iff.mpr (hv_in_norm.trans ((hρk_loc k).trans (hρloc1 k)))⟩)
        have hDe_th_inj : Set.InjOn (D_e_th k).disc.framing Set.univ := fun a _ b _ hab => by
          rw [← (D_e_th k).disc.extMap_eq a, ← (D_e_th k).disc.extMap_eq b, hDe_th_ext k, hDe_th_ext k] at hab
          let mkQ : StandardHandle → StandardHandle := fun s =>
            (s.1, ⟨ρ_e_thin k • s.2.1, mem_closedBall_zero_iff.mpr (by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρe0 k)]; nlinarith [hρe0 k, hρe32 k, mem_closedBall_zero_iff.mp s.2.2])⟩)
          have hm (s : StandardHandle) : L_ve k (handleToEuc4 s) = handleToEuc4 (mkQ s) := by
            rw [hLve_apply, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
          rw [hm a, hm b, (D_e k).disc.extMap_eq, (D_e k).disc.extMap_eq] at hab
          have heqQ := hDe_inj k (mem_univ _) (mem_univ _) hab
          have h1 : a.1 = b.1 := by simpa [mkQ] using congrArg Prod.fst heqQ
          have h2 : ρ_e_thin k • a.2.1 = ρ_e_thin k • b.2.1 := by
            simpa [mkQ] using congrArg (fun x : StandardHandle => (x.2 : Euc2)) heqQ
          exact Prod.ext h1 (Subtype.ext (smul_right_injective Euc2 (hρe0 k).ne' h2))
        change (D_e_th k).disc.framing p = (D_e_th k).disc.extMap (handleToEuc4 q_in) at hD_eq
        rw [(D_e_th k).disc.extMap_eq q_in] at hD_eq
        have hpq := hDe_th_inj (mem_univ _) (mem_univ _) hD_eq
        have hn : ‖(p.1 : Euc2)‖ = r_k k := by
          rw [show (p.1 : Euc2) = u_in from congrArg (fun x : StandardHandle => (x.1 : Euc2)) hpq, hu_in_norm]
        linarith
    · exact (hδbox_sub k _ hbd.2.1 hbd.2.2.1 hbd.2.2.2).2.2
        (Or.inl (Or.inl (Or.inl (Or.inr ⟨p, hp_far, hEq⟩))))
  · intro k u v hlo hhi hv
    let u' : Euc2 := (r_k k)⁻¹ • (u - (x_s k : Euc2))
    let v' : Euc2 := (ρ_k k)⁻¹ • v
    have hu'_norm : ‖u'‖ = (r_k k)⁻¹ * ‖u - (x_s k : Euc2)‖ := by
      dsimp [u']; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hrk0 k)]
    have hu'_lo : 1 ≤ ‖u'‖ := by rw [hu'_norm, inv_mul_eq_div, one_le_div (hrk0 k)]; exact hlo
    have hu'_hi : ‖u'‖ ≤ 129 / 128 := by rw [hu'_norm, inv_mul_eq_div, div_le_iff₀ (hrk0 k)]; exact hhi
    have hv'_le : ‖v'‖ ≤ 1 := by
      dsimp [v']; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hρk0 k), inv_mul_eq_div, div_le_one (hρk0 k)]; exact hv
    have hEq := hφe_out k u' v' (by linarith) hu'_hi (by linarith)
    have hbd := hφe_box k (euc2ProdToEuc4 (u', v'))
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
    have hru : r_k k • u' = u - (x_s k : Euc2) := by
      dsimp [u']; rw [smul_smul, mul_inv_cancel₀ (hrk0 k).ne', one_smul]
    have hrv : ρ_k k • v' = v := by
      dsimp [v']; rw [smul_smul, mul_inv_cancel₀ (hρk0 k).ne', one_smul]
    have hball : euc2ProdToEuc4 (r_k k • u', ρ_k k • v') ∈ Metric.ball (0 : Euc4) (r_Hs k) :=
      Metric.ball_subset_ball (min_le_left _ _) (hNorm_ball k
        (by rw [hru]; linarith [hrk_H k, hrH0 k]) (by rw [hrv]; exact hv))
    obtain ⟨hU, hW⟩ := hδbox_sub k _ hbd.2.1 hbd.2.2.1 hbd.2.2.2
    have hpt : (C_fam (own k)).disc.extMap (euc2ProdToEuc4 (u, v)) =
        Ψ k (φ_euc k (tubeNeck4D 1 1 (wScale k) (euc2ProdToEuc4 (u', v')))) := by
      rw [hEq, (hHs_eq k _ hball).2, hru, hrv]
      congr 1; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    rw [hpt]; exact ⟨hW.1.1.2, fun h => h.elim (hΨ_not_core k _ hU hbd.1) hW.1.2⟩
  · intro k u v hlo hhi hv
    have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le (hrk0 k) hlo
    let t : ℝ := ‖u‖ / r_k k
    have ht_lo : 1 ≤ t := (one_le_div (hrk0 k)).mpr hlo
    have ht_hi : t ≤ 129 / 128 := (div_le_iff₀ (hrk0 k)).mpr hhi
    let u' : Euc2 := ((3 / 2 - t) / ‖u‖) • tgReflX2D (b_q k) u
    let v' : Euc2 := (ρ_k k)⁻¹ • tgReflX2D false (tgReflY2D (sgnV1 k) v)
    have hu'_norm : ‖u'‖ = 3 / 2 - t := by
      dsimp [u']; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hu_pos),
        tgReflX2D_norm, div_mul_cancel₀ _ hu_pos.ne']
    have hv'_le : ‖v'‖ ≤ 1 := by
      dsimp [v']; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hρk0 k),
        tgReflX2D_norm, tgReflY2D_norm, inv_mul_eq_div, div_le_one (hρk0 k)]; exact hv
    have hEq := hφe_in k u' v' (by rw [hu'_norm]; linarith) (by rw [hu'_norm]; linarith) (by linarith)
    have hbd := hφe_box k (euc2ProdToEuc4 (u', v'))
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hu'_norm]; linarith)
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hu'_norm]; linarith)
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
    have hru : r_k k • tgReflX2D (b_q k) (((3 / 2 - ‖u'‖) * ‖u'‖⁻¹) • u') = u := by
      have hsc : (3 / 2 - ‖u'‖) * ‖u'‖⁻¹ * ((3 / 2 - t) / ‖u‖) = (r_k k)⁻¹ := by
        have hne : 3 / 2 - t ≠ 0 := by linarith [ht_hi]
        rw [hu'_norm, show 3 / 2 - (3 / 2 - t) = t by ring, mul_assoc,
          inv_mul_eq_div, div_mul_div_comm, mul_div_cancel₀ _ hu_pos.ne',
          mul_comm (r_k k), ← div_div, div_self hne, one_div]
      dsimp only [u']; rw [smul_smul, hsc, map_smul, tgReflX2D_invol, smul_smul, mul_inv_cancel₀ (hrk0 k).ne', one_smul]
    have hrv : ρ_k k • tgReflY2D (sgnV1 k) (tgReflX2D false v') = v := by
      dsimp only [v']; rw [map_smul, map_smul, tgReflX2D_invol, tgReflY2D_invol, smul_smul,
        mul_inv_cancel₀ (hρk0 k).ne', one_smul]
    rw [hru, hrv] at hEq
    have hball : euc2ProdToEuc4 (u, v) ∈ Metric.ball (0 : Euc4) (r_H k) :=
      hNorm_ball k (by linarith [hrk_H k, hrH0 k]) hv
    have hLv_ball : L_ve k (euc2ProdToEuc4 (u, v)) ∈ Metric.ball (0 : Euc4) (r_He k) :=
      Metric.ball_subset_ball (min_le_right _ _) ((m2_04a_germ_scaleV (hrH0 k) (hρe0 k) ((hρe32 k).trans (by norm_num))
        ((hHe_cd k).mono (Metric.ball_subset_ball (min_le_right _ _))) (hHe0 k) (hHe_bij k) (hAe_bij k)
        (fun u hu0 huH => hHe_ax k u hu0 (huH.trans_le (min_le_right _ _)))).1 _ hball)
    obtain ⟨hU, hW⟩ := hδbox_sub k _ hbd.2.1 hbd.2.2.1 hbd.2.2.2
    have hpt : (D_e_th k).disc.extMap (euc2ProdToEuc4 (u, v)) =
        Ψ k (φ_euc k (tubeNeck4D 1 1 (wScale k) (euc2ProdToEuc4 (u', v')))) := by
      rw [hEq, hDe_th_ext k]; exact ((hHe_eq k _ hLv_ball).2).symm
    rw [hpt]; exact ⟨hW.1.1.2, fun h => h.elim (hΨ_not_core k _ hU hbd.1) hW.1.2⟩
  · intro k p hp
    rw [← (D_e_th k).disc.extMap_eq, hDe_th_ext k, hLve_apply, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    let q : StandardHandle :=
      (p.1, ⟨ρ_e_thin k • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρe0 k)]
        nlinarith [hρe0 k, hρe32 k, mem_closedBall_zero_iff.mp p.2.2])⟩)
    change (D_e k).disc.extMap (handleToEuc4 q) ∉ Set.range F_patch.core
    rw [(D_e k).disc.extMap_eq q]
    exact hρe_far k q hp (by
      change ‖ρ_e_thin k • p.2.1‖ ≤ ρ_e_thin k
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρe0 k)]
      nlinarith [hρe0 k, mem_closedBall_zero_iff.mp p.2.2])

end PlanarPatchMatchedNecks

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_cap_rampNormal
#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_grope_attach_outerAnnulus_rampNormal
#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_patch_build_matched_necks
