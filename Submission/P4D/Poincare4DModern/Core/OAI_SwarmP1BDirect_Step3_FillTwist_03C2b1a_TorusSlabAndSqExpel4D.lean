import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03C2a_RadialExpelAndOpenEmb4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03A_AmbientSardAndStage2Dual4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Fill & Twist 03C2b1a:
# Torus `A/B`-Slab Clearing & Square-Cone Radial Expulsion
(`OAI_SwarmP1BDirect_Step3_FillTwist_03C2b1a_TorusSlabAndSqExpel4D`)

Provides the two torus-interior diffeomorphism engines for clearing a generic 2-disc core `C` off
a `SmoothModelSurfaceStage4D` (Stage-2 and Stage-1 bodies of a height-2 capped grope):
1. **`p1bStep3_torus_clear_A_slab_diffeo`** & **`p1bStep3_torus_clear_B_slab_diffeo`**:
   wraps `BKKPR17_18PushOffCore4D.exists_torusV0Shift_diffeo` (`R = 1, s = ±1`) inside
   `modelPuncturedTorus4DInt` so that any cap `C` avoiding a collar around `basisA` / `basisB`
   is pushed off the entire 3D radial slab `{|β| ≤ w/2, |v₁| ≤ w/2, 0 ≤ v₀, ‖v‖ ≤ 1}` (resp.
   `{|α| ≤ w/2, |v₁| ≤ w/2, v₀ ≤ 0, ‖v‖ ≤ 1}`).
2. **`p1bStep3_torus_clear_AB_slabs`**:
   combines `p1bStep3_avoid_smooth1DCurves_by_ambientDiffeo` (`03A`, clearing the 1D axis
   `θ = φ = (-1,0), v₁ = 0`) with `p1bStep3_torus_clear_A_slab_diffeo` and
   `p1bStep3_torus_clear_B_slab_diffeo` to clear BOTH `A_slab` and `B_slab` simultaneously
   inside `S.torusMap j '' modelPuncturedTorus4DInt` (preserving `P1BStep2GenericCap`,
   `discSelfInterSignSum`, and `𝓝ˢ attachingCircle` collar germ).
3. **`p1bStep3_exists_torus_squareRadialExpel`**:
   exact square-cone counterpart of `p1bStep3_exists_torus_radialExpel` (`03C2a`), gating to `0`
   on `{|β| ≤ s_lo ∧ |σ_A| ≤ s_lo}` and `{|α| ≤ s_lo ∧ |σ_B| ≤ s_lo}` (`1/8 < s_lo < s_hi < 1/4`,
   strictly containing `range basisA.map ∪ range basisB.map`!) and expelling everything else on
   `{d(θ, φ) ≥ 1/16 + 2 * δ_seam, ‖v‖ ∈ [ε_r, 1]}` strictly out to `‖v‖ > 1`.

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop Poincare4DModern.Outer

open private ft03c2_comp_hasDerivAt_eq ft03c2_apply_symm ft03c2_symm_apply
  ft03c2_rc2D_eq_self_of_psi_eq ft03c2_rc2D_zero_s ft03c2_rc2D_norm ft03c2_rc2D_unit
  ft03c2_contDiff_rc2D ft03c2_rc2D_radInv_deriv_inj ft03c2_rc2D_radInv_bij
  ft03c2_contDiff_torusThickMap ft03c2_contDiffOn_torusThickInv
  ft03c2_norm_torusAntiE0 ft03c2_norm_torusBaseE0 ft03c2_abs_le_norm ft03c2_mkEuc2_cd
  from Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03C2a_RadialExpelAndOpenEmb4D

open private p1bStep3_ambientBump_avoid_curve_local
  from Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03A_AmbientSardAndStage2Dual4D

open private isOpen_modelPuncturedTorus4DInt_A3
  from Submission.P4D.Poincare4DModern.Core.BKKPR15_16_A3_Height2Model4D

section TorusSlabAndSqExpel

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 1 — Elementary Helpers & 1D Monotonicity -/

/-- Any continuous injective map `g : ℝ → ℝ` on `[a, b]` with `g a < g b` is strictly increasing on `[a, b]`. -/
private lemma ft03c2b_strictMonoOn_of_inj_endpoints {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg_cont : ContinuousOn g (Icc a b)) (hg_inj : InjOn g (Icc a b)) (hga_lt : g a < g b) :
    StrictMonoOn g (Icc a b) := by
  intro x hx y hy hxy
  by_contra hle; push Not at hle
  have hlt : g y < g x := lt_of_le_of_ne hle fun he => hxy.ne (hg_inj hx hy he.symm)
  by_cases h1 : g x < g b
  · -- `g y < g x < g b` and `y < b`: IVT on `[y, b]` hits `g x` at some `z ∈ (y, b]`, contradicting injectivity!
    have hmem : g x ∈ Icc (g y) (g b) := ⟨hlt.le, h1.le⟩
    obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc hy.2 (hg_cont.mono (Icc_subset_Icc hy.1 le_rfl)) hmem
    have hzx : z = x := hg_inj ⟨hy.1.trans hz.1, hz.2⟩ hx hgz
    linarith [hz.1, hzx]
  · push Not at h1
    -- `g a < g b ≤ g x` and `a ≤ x`: IVT on `[a, x]` hits `g b` at some `z ∈ [a, x]`, so `z = b`, hence `x = b` contradicting `x < y ≤ b`!
    have hmem : g b ∈ Icc (g a) (g x) := ⟨hga_lt.le, h1⟩
    obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc hx.1 (hg_cont.mono (Icc_subset_Icc le_rfl hx.2)) hmem
    have hzb : z = b := hg_inj ⟨hz.1, hz.2.trans hx.2⟩ ⟨hab.le, le_rfl⟩ hgz
    linarith [hz.2, hzb, hy.2]

private lemma ft03c2b_euc2_norm_sq (v : Euc2) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma ft03c2b_torusDist_ge_of_neg_half {u : Euc2} (hu0 : u 0 ≤ -(1 / 2 : ℝ)) :
    (3 / 2 : ℝ) ≤ ‖u - torusBaseE0‖ := by
  have h := ft03c2_abs_le_norm (u - torusBaseE0) 0
  have h0 : (u - torusBaseE0) 0 = u 0 - 1 := by simp [torusBaseE0]
  rw [h0] at h
  linarith [(abs_le.mp h).1]

private lemma ft03c2b_sqrt_one_sub_sq_bounds {t : ℝ} (ht : |t| ≤ 1 / 8) :
    31 / 32 ≤ √(1 - t ^ 2) ∧ √(1 - t ^ 2) ≤ 1 := by
  have ht2 : t ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 31 / 32)]
    exact Real.sqrt_le_sqrt (by linarith)
  · exact (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])).trans_eq Real.sqrt_one

private lemma ft03c2b_torusInt_of_uA {θ φ v : Euc2}
    (hθn : ‖θ‖ = 1) (hφn : ‖φ‖ = 1) (hφ0 : φ 0 < 1) (hβ : |torusUnitAngle φ| ≤ 1 / 8)
    (hv1 : |v 1| ≤ 1 / 8)
    (hu_lo : -(1 / 2 : ℝ) ≤ v 0 - (√(1 - (v 1) ^ 2) - 1))
    (hu_hi : v 0 - (√(1 - (v 1) ^ 2) - 1) < 1) :
    torusThickMap θ φ v ∈ modelPuncturedTorus4DInt ∧ ‖v‖ < 1 ∧ -(3 / 4 : ℝ) < v 0 := by
  have hrt := ft03c2b_sqrt_one_sub_sq_bounds hv1
  have hv0_hi : v 0 < √(1 - (v 1) ^ 2) := by linarith
  have hv0_lo : -(3 / 4 : ℝ) < v 0 := by linarith
  have hv12 : (v 1) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (v 1)]
  have hvn2 : ‖v‖ ^ 2 < 1 := by
    rw [ft03c2b_euc2_norm_sq]
    by_cases h0 : 0 ≤ v 0
    · have hsq : (v 0) ^ 2 < (√(1 - (v 1) ^ 2)) ^ 2 := by nlinarith
      rw [Real.sq_sqrt (by linarith)] at hsq; linarith
    · push Not at h0; nlinarith
  have hvn : ‖v‖ < 1 := by nlinarith [norm_nonneg v]
  have hφ_neg : φ 0 ≤ -(1 / 2 : ℝ) := ft03c2_theta0_le_neg_half hφn hφ0 (hβ.trans (by norm_num))
  have hdist : (1 / 16 : ℝ) < ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 := by
    have h1 := ft03c2b_torusDist_ge_of_neg_half hφ_neg
    nlinarith [sq_nonneg ‖θ - torusBaseE0‖]
  refine ⟨⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθn⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφn⟩),
      ⟨v, mem_closedBall_zero_iff.mpr hvn.le⟩), ⟨hdist, mem_ball_zero_iff.mpr hvn⟩, rfl⟩, hvn, hv0_lo⟩

private lemma ft03c2b_torusInt_of_uB {θ φ v : Euc2}
    (hθn : ‖θ‖ = 1) (hφn : ‖φ‖ = 1) (hθ0 : θ 0 < 1) (hα : |torusUnitAngle θ| ≤ 1 / 8)
    (hv1 : |v 1| ≤ 1 / 8)
    (hu_lo : -(1 : ℝ) < v 0 - (-1 : ℝ) * (√(1 - (v 1) ^ 2) - 1))
    (hu_hi : v 0 - (-1 : ℝ) * (√(1 - (v 1) ^ 2) - 1) ≤ 1 / 2) :
    torusThickMap θ φ v ∈ modelPuncturedTorus4DInt ∧ ‖v‖ < 1 ∧ v 0 < 3 / 4 := by
  have hrt := ft03c2b_sqrt_one_sub_sq_bounds hv1
  have hv0_lo : -√(1 - (v 1) ^ 2) < v 0 := by linarith
  have hv0_hi : v 0 < 3 / 4 := by linarith
  have hv12 : (v 1) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (v 1)]
  have hvn2 : ‖v‖ ^ 2 < 1 := by
    rw [ft03c2b_euc2_norm_sq]
    by_cases h0 : v 0 ≤ 0
    · have hsq : (v 0) ^ 2 < (√(1 - (v 1) ^ 2)) ^ 2 := by nlinarith
      rw [Real.sq_sqrt (by linarith)] at hsq; linarith
    · push Not at h0; nlinarith
  have hvn : ‖v‖ < 1 := by nlinarith [norm_nonneg v]
  have hθ_neg : θ 0 ≤ -(1 / 2 : ℝ) := ft03c2_theta0_le_neg_half hθn hθ0 (hα.trans (by norm_num))
  have hdist : (1 / 16 : ℝ) < ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 := by
    have h1 := ft03c2b_torusDist_ge_of_neg_half hθ_neg
    nlinarith [sq_nonneg ‖φ - torusBaseE0‖]
  refine ⟨⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθn⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφn⟩),
      ⟨v, mem_closedBall_zero_iff.mpr hvn.le⟩), ⟨hdist, mem_ball_zero_iff.mpr hvn⟩, rfl⟩, hvn, hv0_hi⟩

/-- Variant of `p1bStep3_avoid_smooth1DCurves_by_ambientDiffeo` (`03A`) that additionally preserves
disjointness from an already-cleared compact set `K_prev`! -/
theorem p1bStep3_avoid_smooth1DCurves_keeping_compact
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    (hGen : P1BStep2GenericCap orient C)
    {Ω_safe : Set M} (hΩ_open : IsOpen Ω_safe)
    (hΩ_obs : Disjoint Ω_safe K_obs)
    (hΩ_bdy : Disjoint Ω_safe (range b.map))
    {K_prev : Set M} (hKp_cpt : IsCompact K_prev)
    (hC_disj_Kp : Disjoint (range C.disc.core) K_prev)
    {m : ℕ} {γ : Fin m → ℝ → M} {U_γ : Fin m → Set ℝ}
    (hUγ_open : ∀ i, IsOpen (U_γ i)) (hIcc_sub : ∀ i, Icc (0 : ℝ) 1 ⊆ U_γ i)
    (hγ_sm : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ (γ i) (U_γ i))
    (hγ_Ω : ∀ i, γ i '' Icc (0 : ℝ) 1 ⊆ Ω_safe) :
    ∃ (K_supp : Set M) (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b),
      IsCompact K_supp ∧ K_supp ⊆ Ω_safe ∧
      (∀ x ∉ K_supp, Φ x = x) ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ K_supp ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      P1BStep2GenericCap orient C' ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Disjoint (range C'.disc.core) (K_prev ∪ ⋃ i : Fin m, γ i '' Icc (0 : ℝ) 1) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have hApply : ∀ (C₀ : SmoothCap4D b) (Φ : SmoothDiffeo4D M) (K_s : Set M),
      IsCompact K_s → K_s ⊆ Ω_safe → (∀ x ∉ K_s, Φ x = x) → P1BStep2GenericCap orient C₀ →
      ∃ C₁ : SmoothCap4D b,
        range C₁.disc.framing = Φ '' range C₀.disc.framing ∧
        range C₁.disc.framing ⊆ range C₀.disc.framing ∪ K_s ∧
        range C₁.disc.core = Φ '' range C₀.disc.core ∧
        (∀ u : Euc2, discCoreMap4D C₁.disc u = Φ (discCoreMap4D C₀.disc u)) ∧
        P1BStep2GenericCap orient C₁ ∧
        discSelfInterSignSum orient C₁.disc = discSelfInterSignSum orient C₀.disc ∧
        ((C₁.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C₀.disc.extMap ∘ complexTwoToEuc4CLE_A8)) := by
    intro C₀ Φ K_s hKs_cpt hKs_sub hΦ_out hGen₀
    have hKs_disj_b : Disjoint K_s (range b.map) := hΩ_bdy.mono_left hKs_sub
    have hK : Disjoint (Φ '' range C₀.disc.framing) K_obs := by
      rw [disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hKo
      by_cases hyK : y ∈ K_s
      · have hΦK : Φ y ∈ K_s := by
          by_contra hnot; exact hnot ((Φ.injective (hΦ_out _ hnot)).symm ▸ hyK)
        exact disjoint_left.mp hΩ_obs (hKs_sub hΦK) hKo
      · rw [hΦ_out y hyK] at hKo; exact disjoint_left.mp C₀.disc.disjoint_K hy hKo
    have hO_bdy : range b.map ⊆ K_sᶜ := disjoint_right.mp hKs_disj_b
    obtain ⟨hG₁, hsi₁, hgm₁⟩ := p1bStep3_mapDiffeoRel_preserves_generic_and_signSum orient C₀ Φ
      hKs_cpt.isClosed.isOpen_compl hO_bdy hΦ_out hK hGen₀
    let hfix : ∀ p : attachingRegion, Φ (b.map p) = b.map p := fun p => hΦ_out _ (hO_bdy (mem_range_self p))
    let C₁ := C₀.mapDiffeoRel Φ hK hfix
    refine ⟨C₁, by change range (Φ ∘ C₀.disc.framing) = _; exact Set.range_comp _ _,
      ?_, by change range (Φ ∘ C₀.disc.core) = _; exact Set.range_comp _ _, fun _ => rfl, hG₁, hsi₁, hgm₁⟩
    rintro _ ⟨p, rfl⟩
    by_cases hyK : C₀.disc.framing p ∈ K_s
    · right; by_contra hnot; exact hnot ((Φ.injective (hΦ_out _ hnot)).symm ▸ hyK)
    · left; change Φ (C₀.disc.framing p) ∈ _; rw [hΦ_out _ hyK]; exact mem_range_self p
  have hOneCurve : ∀ (i : Fin m) (C₀ : SmoothCap4D b) (K_p0 : Set M),
      P1BStep2GenericCap orient C₀ → IsCompact K_p0 → Disjoint (range C₀.disc.core) K_p0 →
      ∃ (K_s : Set M) (Φ : SmoothDiffeo4D M) (C₁ : SmoothCap4D b),
        IsCompact K_s ∧ K_s ⊆ Ω_safe ∧ (∀ x ∉ K_s, Φ x = x) ∧
        range C₁.disc.framing = Φ '' range C₀.disc.framing ∧
        range C₁.disc.framing ⊆ range C₀.disc.framing ∪ K_s ∧
        range C₁.disc.core = Φ '' range C₀.disc.core ∧
        (∀ u : Euc2, discCoreMap4D C₁.disc u = Φ (discCoreMap4D C₀.disc u)) ∧
        P1BStep2GenericCap orient C₁ ∧
        discSelfInterSignSum orient C₁.disc = discSelfInterSignSum orient C₀.disc ∧
        ((C₁.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C₀.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        Disjoint (range C₁.disc.core) (K_p0 ∪ γ i '' Icc (0 : ℝ) 1) := by
    intro i C₀ K_p0 hGen₀ hKp0_cpt hDisj₀
    let Γ : Set M := γ i '' Icc (0 : ℝ) 1
    have hΓ_cpt : IsCompact Γ :=
      isCompact_Icc.image_of_continuousOn ((hγ_sm i).continuousOn.mono (hIcc_sub i))
    have hLoc : ∀ p : Γ, ∃ (V_c : Set M), IsOpen V_c ∧ p.1 ∈ V_c ∧
        ∀ (C_cur : SmoothCap4D b) {K_p : Set M},
          IsCompact K_p → Disjoint (range C_cur.disc.core) K_p →
          ∃ (K_s : Set M) (Φ : SmoothDiffeo4D M),
            IsCompact K_s ∧ K_s ⊆ Ω_safe ∧ (∀ x ∉ K_s, Φ x = x) ∧
            Disjoint (Φ '' range C_cur.disc.core) (K_p ∪ (Γ ∩ V_c)) := fun p => by
      obtain ⟨_, V_c, _, hVc_o, hpV, hStep⟩ :=
        p1bStep3_ambientBump_avoid_curve_local C₀ (hUγ_open i) (hIcc_sub i) (hγ_sm i) hΩ_open p.1 (hγ_Ω i p.2)
      exact ⟨V_c, hVc_o, hpV, hStep⟩
    choose V_c hVc_o hpV hStep using hLoc
    have hShrink : ∀ p : Γ, ∃ r_p : ℝ, 0 < r_p ∧ closedBall p.1 r_p ⊆ V_c p := fun p => by
      obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.mp (hVc_o p) p.1 (hpV p)
      exact ⟨r₁ / 2, half_pos hr₁, (closedBall_subset_ball (half_lt_self hr₁)).trans hb₁⟩
    choose r_p hrp_pos hrp_sub using hShrink
    obtain ⟨F_cov, hFcov⟩ := hΓ_cpt.elim_finite_subcover
      (fun p : Γ => ball p.1 (r_p p)) (fun _ => isOpen_ball)
      (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hrp_pos ⟨x, hx⟩)⟩)
    let L : List Γ := F_cov.toList
    have hL_cov : Γ ⊆ ⋃ p ∈ L, closedBall p.1 (r_p p) := fun x hx => by
      obtain ⟨p, hpF, hxb⟩ := mem_iUnion₂.mp (hFcov hx)
      exact mem_iUnion₂.mpr ⟨_, (Finset.mem_toList.mpr hpF), (ball_subset_closedBall hxb)⟩
    suffices hInd : ∀ (l : List Γ) (C_c : SmoothCap4D b) (K_acc : Set M),
        P1BStep2GenericCap orient C_c → IsCompact K_acc → Disjoint (range C_c.disc.core) K_acc →
        ∃ (K_s : Set M) (Φ : SmoothDiffeo4D M) (C_out : SmoothCap4D b),
          IsCompact K_s ∧ K_s ⊆ Ω_safe ∧ (∀ x ∉ K_s, Φ x = x) ∧
          range C_out.disc.framing = Φ '' range C_c.disc.framing ∧
          range C_out.disc.framing ⊆ range C_c.disc.framing ∪ K_s ∧
          range C_out.disc.core = Φ '' range C_c.disc.core ∧
          (∀ u : Euc2, discCoreMap4D C_out.disc u = Φ (discCoreMap4D C_c.disc u)) ∧
          P1BStep2GenericCap orient C_out ∧
          discSelfInterSignSum orient C_out.disc = discSelfInterSignSum orient C_c.disc ∧
          ((C_out.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
            (C_c.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
          Disjoint (range C_out.disc.core) (K_acc ∪ ⋃ p ∈ l, Γ ∩ closedBall p.1 (r_p p)) by
      obtain ⟨K_s, Φ, C₁, hKs_cpt, hKs_sub, hΦ_out, hFr, hFr_s, hCo, hCo_pt, hG₁, hsi₁, hgm₁, hD₁⟩ :=
        hInd L C₀ K_p0 hGen₀ hKp0_cpt hDisj₀
      refine ⟨K_s, Φ, C₁, hKs_cpt, hKs_sub, hΦ_out, hFr, hFr_s, hCo, hCo_pt, hG₁, hsi₁, hgm₁,
        hD₁.mono_right (union_subset_union Subset.rfl fun x hx => ?_)⟩
      obtain ⟨p, hpL, hxb⟩ := mem_iUnion₂.mp (hL_cov hx)
      exact mem_iUnion₂.mpr ⟨_, hpL, ⟨hx, hxb⟩⟩
    intro l; induction l with
    | nil =>
      intro C_c K_acc hGc _ hDc
      refine ⟨∅, SmoothDiffeo4D.refl M, C_c, isCompact_empty, empty_subset _, fun _ _ => rfl,
        by simp [SmoothDiffeo4D.refl], subset_union_left, by simp [SmoothDiffeo4D.refl],
        fun _ => rfl, hGc, rfl, EventuallyEq.rfl, by simpa using hDc⟩
    | cons p rest ih =>
      intro C_c K_acc hGc hKa_cpt hDc
      obtain ⟨K₁, Φ₁, hK1_cpt, hK1_sub, hΦ1_out, hD1⟩ := hStep p C_c hKa_cpt hDc
      obtain ⟨C₁, hFr1, hFr1_s, hCo1, hCo1_pt, hG1, hsi1, hgm1⟩ :=
        hApply C_c Φ₁ K₁ hK1_cpt hK1_sub hΦ1_out hGc
      let K_acc' : Set M := K_acc ∪ (Γ ∩ closedBall p.1 (r_p p))
      have hKa'_cpt : IsCompact K_acc' :=
        hKa_cpt.union (hΓ_cpt.inter_right isClosed_closedBall)
      have hD1' : Disjoint (range C₁.disc.core) K_acc' :=
        (hCo1 ▸ hD1).mono_right (union_subset_union Subset.rfl (inter_subset_inter_right Γ (hrp_sub p)))
      obtain ⟨K₂, Φ₂, C₂, hK2_cpt, hK2_sub, hΦ2_out, hFr2, hFr2_s, hCo2, hCo2_pt, hG2, hsi2, hgm2, hD2⟩ :=
        ih C₁ K_acc' hG1 hKa'_cpt hD1'
      refine ⟨K₁ ∪ K₂, Φ₁.trans Φ₂, C₂, hK1_cpt.union hK2_cpt, union_subset hK1_sub hK2_sub,
        fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ1_out x (fun h => hx (Or.inl h)), hΦ2_out x (fun h => hx (Or.inr h))],
        by rw [hFr2, hFr1, ← image_comp]; rfl,
        hFr2_s.trans (union_subset (hFr1_s.trans (union_subset subset_union_left (subset_union_left.trans subset_union_right)))
          (subset_union_right.trans subset_union_right)),
        by rw [hCo2, hCo1, ← image_comp]; rfl,
        fun u => by change discCoreMap4D C₂.disc u = Φ₂ (Φ₁ (discCoreMap4D C_c.disc u)); rw [hCo2_pt u, hCo1_pt u],
        hG2, hsi2.trans hsi1, hgm2.trans hgm1, ?_⟩
      refine hD2.mono_right ?_
      rintro x (hxK | hxU)
      · exact Or.inl (Or.inl hxK)
      · rcases mem_iUnion₂.mp hxU with ⟨q, hq, hxq⟩
        rcases List.mem_cons.mp hq with rfl | hqr
        · exact Or.inl (Or.inr hxq)
        · exact Or.inr (mem_iUnion₂.mpr ⟨_, hqr, hxq⟩)
  suffices hFin : ∀ (l : List (Fin m)) (C₀ : SmoothCap4D b) (K_acc : Set M),
      P1BStep2GenericCap orient C₀ → IsCompact K_acc → Disjoint (range C₀.disc.core) K_acc →
      ∃ (K_s : Set M) (Φ : SmoothDiffeo4D M) (C₁ : SmoothCap4D b),
        IsCompact K_s ∧ K_s ⊆ Ω_safe ∧ (∀ x ∉ K_s, Φ x = x) ∧
        range C₁.disc.framing = Φ '' range C₀.disc.framing ∧
        range C₁.disc.framing ⊆ range C₀.disc.framing ∪ K_s ∧
        range C₁.disc.core = Φ '' range C₀.disc.core ∧
        (∀ u : Euc2, discCoreMap4D C₁.disc u = Φ (discCoreMap4D C₀.disc u)) ∧
        P1BStep2GenericCap orient C₁ ∧
        discSelfInterSignSum orient C₁.disc = discSelfInterSignSum orient C₀.disc ∧
        ((C₁.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C₀.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        Disjoint (range C₁.disc.core) (K_acc ∪ ⋃ i ∈ l, γ i '' Icc (0 : ℝ) 1) by
    obtain ⟨K_s, Φ, C', hKs_cpt, hKs_sub, hΦ_out, hFr, hFr_s, hCo, hCo_pt, hG', hsi', hgm', hD'⟩ :=
      hFin (List.finRange m) C K_prev hGen hKp_cpt hC_disj_Kp
    refine ⟨K_s, Φ, C', hKs_cpt, hKs_sub, hΦ_out, hFr, hFr_s, hCo, hCo_pt, hG', hsi', hgm',
      hD'.mono_right (union_subset_union Subset.rfl fun x hx => ?_)⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    exact mem_iUnion₂.mpr ⟨_, (List.mem_finRange i), hxi⟩
  intro l; induction l with
  | nil =>
    intro C₀ K_acc hGc _ hDc
    refine ⟨∅, SmoothDiffeo4D.refl M, C₀, isCompact_empty, empty_subset _, fun _ _ => rfl,
      by simp [SmoothDiffeo4D.refl], subset_union_left, by simp [SmoothDiffeo4D.refl],
      fun _ => rfl, hGc, rfl, EventuallyEq.rfl, by simpa using hDc⟩
  | cons i rest ih =>
    intro C₀ K_acc hGc hKa_cpt hDc
    obtain ⟨K₁, Φ₁, C₁, hK1_cpt, hK1_sub, hΦ1_out, hFr1, hFr1_s, hCo1, hCo1_pt, hG1, hsi1, hgm1, hD1⟩ :=
      hOneCurve i C₀ K_acc hGc hKa_cpt hDc
    have hΓi_cpt : IsCompact (γ i '' Icc (0 : ℝ) 1) :=
      isCompact_Icc.image_of_continuousOn ((hγ_sm i).continuousOn.mono (hIcc_sub i))
    obtain ⟨K₂, Φ₂, C₂, hK2_cpt, hK2_sub, hΦ2_out, hFr2, hFr2_s, hCo2, hCo2_pt, hG2, hsi2, hgm2, hD2⟩ :=
      ih C₁ (K_acc ∪ γ i '' Icc (0 : ℝ) 1) hG1 (hKa_cpt.union hΓi_cpt) hD1
    refine ⟨K₁ ∪ K₂, Φ₁.trans Φ₂, C₂, hK1_cpt.union hK2_cpt, union_subset hK1_sub hK2_sub,
      fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ1_out x (fun h => hx (Or.inl h)), hΦ2_out x (fun h => hx (Or.inr h))],
      by rw [hFr2, hFr1, ← image_comp]; rfl,
      hFr2_s.trans (union_subset (hFr1_s.trans (union_subset subset_union_left (subset_union_left.trans subset_union_right)))
        (subset_union_right.trans subset_union_right)),
      by rw [hCo2, hCo1, ← image_comp]; rfl,
      fun u => by change discCoreMap4D C₂.disc u = Φ₂ (Φ₁ (discCoreMap4D C₀.disc u)); rw [hCo2_pt u, hCo1_pt u],
      hG2, hsi2.trans hsi1, hgm2.trans hgm1, ?_⟩
    refine hD2.mono_right ?_
    rintro x (hxK | hxU)
    · exact Or.inl (Or.inl hxK)
    · rcases mem_iUnion₂.mp hxU with ⟨q, hq, hxq⟩
      rcases List.mem_cons.mp hq with rfl | hqr
      · exact Or.inl (Or.inr hxq)
      · exact Or.inr (mem_iUnion₂.mpr ⟨_, hqr, hxq⟩)

/-! ## Section 2 — Single-Side `A`/`B` Radial-Slab Clearing Diffeomorphisms -/

set_option maxHeartbeats 600000 in
/-- **A-Slab Clearing Diffeomorphism (`p1bStep3_torus_clear_A_slab_diffeo`)**:
Supported strictly inside `F '' (modelPuncturedTorus4DInt ∩ {|β| < w_A, |v₁| < w_A})`, preserves
`(θ, φ, v₁)` identically on `W`, and pushes every point of `{|β| ≤ w_A/2, |v₁| ≤ w_A/2, 0 ≤ v₀, ‖v‖ ≤ 1}`
so its preimage lies in the `basisA` boundary cap `{1 - 2 * δ_A ≤ v₀ - (√(1 - v₁²) - 1), ‖v‖ ≤ 1}`! -/
theorem p1bStep3_torus_clear_A_slab_diffeo
    {W : Set Euc4} {F : Euc4 → M} {inv : M → Euc4}
    (hW_o : IsOpen W) (hW_tor : W ⊆ torusThickOpenDom) (hFW_o : IsOpen (F '' W))
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W)
    (hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (F '' W))
    (hleft : ∀ z ∈ W, inv (F z) = z) (hright : ∀ y ∈ F '' W, F (inv y) = y)
    {w_A δ_A : ℝ} (hwA0 : 0 < w_A) (hwA8 : w_A ≤ 1 / 8) (hδA0 : 0 < δ_A) (hδA8 : δ_A < 1 / 8)
    (hModel_W : modelPuncturedTorus4D ⊆ W) :
    ∃ (K_supp : Set M) (Φ : SmoothDiffeo4D M),
      IsCompact K_supp ∧
      K_supp ⊆ F '' (modelPuncturedTorus4DInt ∩
        {w : Euc4 | w ∈ W ∧ (torusThickInvPhi w) 0 < 1 ∧
          |torusUnitAngle (torusThickInvPhi w)| ≤ w_A ∧
          |(torusThickInvV w) 1| ≤ w_A ∧ -(3 / 4 : ℝ) < (torusThickInvV w) 0}) ∧
      (∀ x ∉ K_supp, Φ x = x) ∧
      (∀ w ∈ W, ∃ w' ∈ W, Φ (F w) = F w' ∧
        torusThickInvTheta w' = torusThickInvTheta w ∧
        torusThickInvPhi w' = torusThickInvPhi w ∧
        (torusThickInvV w') 1 = (torusThickInvV w) 1) ∧
      (∀ y : M, ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → φ 0 < 1 →
        |torusUnitAngle φ| ≤ w_A / 2 → |v 1| ≤ w_A / 2 → 0 ≤ v 0 → ‖v‖ ≤ 1 →
        Φ y = F (torusThickMap θ φ v) →
        ∃ v' : Euc2, v' 1 = v 1 ∧ ‖v'‖ ≤ 1 ∧ 0 < v' 0 ∧
          1 - 2 * δ_A ≤ v' 0 - (√(1 - (v' 1) ^ 2) - 1) ∧
          y = F (torusThickMap θ φ v')) := by
  classical
  let a₀ : Fin 3 → ℝ := ![-w_A, -(1 / 2 : ℝ), -w_A]
  let a₁ : Fin 3 → ℝ := ![-(w_A / 2), -(1 / 4 : ℝ), -(w_A / 2)]
  let b₁ : Fin 3 → ℝ := ![w_A / 2, 1 - δ_A, w_A / 2]
  let b₀ : Fin 3 → ℝ := ![w_A, 1 - δ_A / 2, w_A]
  have hW_mem : ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → φ 0 < 1 →
      torusUnitAngle φ ∈ Icc (-w_A) w_A →
      v 0 - (1 : ℝ) * (√((1 : ℝ) ^ 2 - (v 1) ^ 2) - 1) ∈ Icc (-(1 / 2 : ℝ)) (1 - δ_A / 2) →
      v 1 ∈ Icc (-w_A) w_A →
      torusThickMap θ φ v ∈ W := fun θ φ v hθn hφn hφ0 hβ hu hv1 => by
    have hrt := ft03c2b_sqrt_one_sub_sq_bounds (show |v 1| ≤ 1 / 8 from abs_le.mpr ⟨by linarith [hv1.1], by linarith [hv1.2]⟩)
    have hv12 : (v 1) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      have : |v 1| ≤ 1 / 8 := abs_le.mpr ⟨by linarith [hv1.1], by linarith [hv1.2]⟩
      rw [← sq_abs]; nlinarith [abs_nonneg (v 1)]
    have hv0_hi : v 0 ≤ √(1 - (v 1) ^ 2) - δ_A / 2 := by
      have := hu.2; simp only [one_pow, one_mul] at this; linarith
    have hv0_lo : -(3 / 4 : ℝ) ≤ v 0 := by
      have := hu.1; simp only [one_pow, one_mul] at this; linarith
    have hvn : ‖v‖ ≤ 1 := by
      have hsq : ‖v‖ ^ 2 ≤ 1 := by
        rw [ft03c2b_euc2_norm_sq]
        by_cases h0 : 0 ≤ v 0
        · have h1 : (v 0) ^ 2 ≤ (√(1 - (v 1) ^ 2)) ^ 2 := by nlinarith
          rw [Real.sq_sqrt (by linarith)] at h1; linarith
        · push Not at h0; nlinarith
      nlinarith [norm_nonneg v]
    have hφ_neg : φ 0 ≤ -(1 / 2 : ℝ) :=
      ft03c2_theta0_le_neg_half hφn hφ0 ((abs_le.mpr hβ).trans (by linarith))
    have hdist : (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 := by
      have h1 := ft03c2b_torusDist_ge_of_neg_half hφ_neg
      nlinarith [sq_nonneg ‖θ - torusBaseE0‖]
    exact hModel_W ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθn⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφn⟩),
      ⟨v, mem_closedBall_zero_iff.mpr hvn⟩), ⟨hdist, trivial⟩, rfl⟩
  obtain ⟨Φ₀, hΦ₀_out, hΦ₀_pres, hΦ₀_shift⟩ := exists_torusV0Shift_diffeo
    hW_o hW_tor hFW_o hF_cd hinv_cd hleft hright true (Or.inl rfl) (by norm_num) (by norm_num)
    a₀ a₁ b₁ b₀
    (fun i => by fin_cases i <;> simp [a₀, a₁] <;> linarith)
    (fun i => by fin_cases i <;> simp [a₁, b₁] <;> linarith)
    (fun i => by fin_cases i <;> simp [b₁, b₀] <;> linarith)
    ⟨by simp [a₀]; linarith, by simp [b₀]; linarith⟩
    ⟨by simp [a₀]; norm_num, by simp [b₀]; linarith⟩
    ⟨by simp [a₀]; linarith, by simp [b₀]; linarith⟩
    (fun θ φ v hθn hφn hφ0 hβ hu hv1 => hW_mem θ φ v hθn hφn hφ0 hβ hu hv1)
    (lo := -(1 / 4 : ℝ)) (hi := -(1 / 4 : ℝ) + δ_A) (Δ := 5 / 4 - 2 * δ_A)
    (by simp [a₁]) (by simp [b₁]; linarith) (by simp [a₁]; linarith) (by simp [b₁]; linarith)
  -- Compact support `K_supp` containing `F '' S_box` strictly inside `F '' modelPuncturedTorus4DInt`:
  let S_box : Set Euc4 := {w : Euc4 | w ∈ W ∧ (torusThickInvPhi w) 0 < 1 ∧
    torusUnitAngle (torusThickInvPhi w) ∈ Ioo (a₀ 0) (b₀ 0) ∧
    (torusThickInvV w) 0 - (1 : ℝ) * (√((1 : ℝ) ^ 2 - ((torusThickInvV w) 1) ^ 2) - 1) ∈ Ioo (a₀ 1) (b₀ 1) ∧
    (torusThickInvV w) 1 ∈ Ioo (a₀ 2) (b₀ 2)}
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
  have : CompactSpace (Icc (-w_A) w_A) := isCompact_iff_compactSpace.mp isCompact_Icc
  have : CompactSpace (Icc (-(1 / 2 : ℝ)) (1 - δ_A / 2)) := isCompact_iff_compactSpace.mp isCompact_Icc
  let K_box : Set Euc4 := (fun p : (BoundaryS1 × Icc (-w_A) w_A) × (Icc (-w_A) w_A × Icc (-(1 / 2 : ℝ)) (1 - δ_A / 2)) =>
    torusThickMap p.1.1.1 (rotAngle2D p.1.2.1 torusAntiE0)
      (mkEuc2 (p.2.2.1 + (√(1 - p.2.1.1 ^ 2) - 1)) p.2.1.1)) '' Set.univ
  have hKbox_cpt : IsCompact K_box := by
    refine isCompact_univ.image (ft03c2_contDiff_torusThickMap.continuous.comp
      (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        (contDiff_rotAngle2D.continuous.comp
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk continuous_const))).prodMk
        (ft03c2_mkEuc2_cd.continuous.comp
          (((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).add
            (((continuous_const.sub ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).pow 2)).sqrt).sub
              continuous_const)).prodMk
            (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))))))
  have hKbox_sub : K_box ⊆ modelPuncturedTorus4DInt ∩
      {w : Euc4 | w ∈ W ∧ (torusThickInvPhi w) 0 < 1 ∧
        |torusUnitAngle (torusThickInvPhi w)| ≤ w_A ∧ |(torusThickInvV w) 1| ≤ w_A ∧
        -(3 / 4 : ℝ) < (torusThickInvV w) 0} := by
    rintro _ ⟨⟨⟨θ, ⟨β, hβ⟩⟩, ⟨⟨y, hy⟩, ⟨u, hu⟩⟩⟩, -, rfl⟩
    have hθn : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hφn : ‖rotAngle2D β torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
    have hβ_abs : |β| ≤ w_A := abs_le.mpr hβ
    have hβ_lt : |β| < Real.pi := by linarith [Real.pi_gt_three]
    have hφ_ang : torusUnitAngle (rotAngle2D β torusAntiE0) = β := torusUnitAngle_rotAngle2D hβ_lt
    have hφ0 : (rotAngle2D β torusAntiE0) 0 < 1 := by
      simp only [rotAngle2D, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hβ2 : β ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg β]
      linarith [Real.one_sub_sq_div_two_le_cos (x := β)]
    let v : Euc2 := mkEuc2 (u + (√(1 - y ^ 2) - 1)) y
    have hv0 : v 0 = u + (√(1 - y ^ 2) - 1) := by simp [v, mkEuc2]
    have hv1 : v 1 = y := by simp [v, mkEuc2]
    have ⟨hint, hvn, hv0lo⟩ := ft03c2b_torusInt_of_uA (v := v) hθn hφn hφ0
      (by rw [hφ_ang]; exact hβ_abs.trans hwA8)
      (by rw [hv1]; exact (abs_le.mpr hy).trans hwA8)
      (by rw [hv0, hv1]; linarith [hu.1]) (by rw [hv0, hv1]; linarith [hu.2])
    have hi := ft03c2_torusThickInv_leftInverse hθn hφn (show ‖v‖ < 2 by linarith)
    have hwW : torusThickMap θ.1 (rotAngle2D β torusAntiE0) v ∈ W :=
      hW_mem θ.1 (rotAngle2D β torusAntiE0) v hθn hφn hφ0 (by rwa [hφ_ang])
        (by rw [hv0, hv1]; simp only [one_pow, one_mul, add_sub_cancel_right]; exact hu)
        (by rw [hv1]; exact hy)
    exact ⟨hint, hwW, by rw [hi.2.1]; exact hφ0, by rw [hi.2.1, hφ_ang]; exact hβ_abs,
      by rw [hi.2.2, hv1]; exact abs_le.mpr hy, by rw [hi.2.2]; exact hv0lo⟩
  have hSbox_sub_K : S_box ⊆ K_box := fun w hw => by
    have ⟨hθn, hφn⟩ := ft03c2_torusThickInv_norm (hW_tor hw.1)
    have hβ := hw.2.2.1; simp only [mem_Ioo, a₀, b₀, Matrix.cons_val_zero] at hβ
    have hu := hw.2.2.2.1; simp only [mem_Ioo, one_pow, one_mul, a₀, b₀, Matrix.cons_val_one, Matrix.cons_val_zero] at hu
    have hv1 := hw.2.2.2.2; simp only [mem_Ioo, a₀, b₀, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero] at hv1
    refine ⟨((⟨torusThickInvTheta w, mem_sphere_zero_iff_norm.mpr hθn⟩,
      ⟨torusUnitAngle (torusThickInvPhi w), ⟨hβ.1.le, hβ.2.le⟩⟩),
      (⟨(torusThickInvV w) 1, ⟨hv1.1.le, hv1.2.le⟩⟩,
       ⟨(torusThickInvV w) 0 - (√(1 - ((torusThickInvV w) 1) ^ 2) - 1), ⟨hu.1.le, hu.2.le⟩⟩)),
      trivial, ?_⟩
    dsimp only
    rw [rotAngle2D_torusUnitAngle hφn hw.2.1]
    have hv_eq : mkEuc2 (((torusThickInvV w) 0 - (√(1 - ((torusThickInvV w) 1) ^ 2) - 1)) +
        (√(1 - ((torusThickInvV w) 1) ^ 2) - 1)) ((torusThickInvV w) 1) = torusThickInvV w := by
      ext i; fin_cases i <;> simp [mkEuc2]
    rw [hv_eq, torusThickMap_rightInverse (hW_tor hw.1)]
  have hKsupp_cpt : IsCompact (F '' K_box) :=
    hKbox_cpt.image_of_continuousOn (hF_cd.continuousOn.mono fun _ h => (hKbox_sub h).2.1)
  have hΦ₀i_out : ∀ x ∉ F '' K_box, Φ₀.symm x = x := fun x hx => by
    have hfix : Φ₀ x = x := hΦ₀_out x fun hs => hx (image_mono hSbox_sub_K hs)
    exact Φ₀.injective (by rw [ft03c2_apply_symm Φ₀, hfix])
  refine ⟨F '' K_box, Φ₀.symm, hKsupp_cpt, image_mono hKbox_sub, hΦ₀i_out, ?_, ?_⟩
  · intro w hw
    by_cases hbox : w ∈ S_box
    · -- `Φ₀.symm (F w)` must stay in `F '' W` (since `Φ₀` fixes `(F '' S_box)ᶜ`!):
      have hmemW : Φ₀.symm (F w) ∈ F '' W := by
        by_contra hout
        have hnotS : Φ₀.symm (F w) ∉ F '' S_box := fun ⟨z, hz, hEq⟩ => hout ⟨z, hz.1, hEq⟩
        have hfix := hΦ₀_out (Φ₀.symm (F w)) hnotS
        rw [ft03c2_apply_symm Φ₀] at hfix
        exact hout (hfix ▸ mem_image_of_mem F hw)
      obtain ⟨w', hw'W, hw'Eq⟩ := hmemW
      obtain ⟨w'', hw''W, hΦ₀w', hθe, hφe, hv1e, _, _, _⟩ := hΦ₀_pres w' hw'W
      have hFw'' : F w'' = F w := by
        rw [← hΦ₀w', hw'Eq, ft03c2_apply_symm Φ₀]
      have hw''_eq : w'' = w := by rw [← hleft w'' hw''W, hFw'', hleft w hw]
      subst hw''_eq
      exact ⟨w', hw'W, hw'Eq.symm, hθe.symm, hφe.symm, hv1e.symm⟩
    · have hfix : Φ₀ (F w) = F w := hΦ₀_out (F w) fun ⟨z, hz, hEq⟩ => by
        have := (hleft z hz.1).symm.trans ((congrArg inv hEq).trans (hleft w hw))
        exact hbox (this ▸ hz)
      exact ⟨w, hw, Φ₀.injective (by rw [ft03c2_apply_symm Φ₀, hfix]), rfl, rfl, rfl⟩
  · intro y θ φ v hθn hφn hφ0 hβ hv1 hv0 hvn hΦy
    have hrt := ft03c2b_sqrt_one_sub_sq_bounds (hv1.trans (by linarith))
    let sh : ℝ := √(1 - (v 1) ^ 2) - 1
    let u0 : ℝ := v 0 - sh
    have hu0_lo : 0 ≤ u0 := by dsimp [u0, sh]; linarith
    have hu0_hi : u0 ≤ 1 := by
      have hv0_le : v 0 ≤ √(1 - (v 1) ^ 2) := by
        have hsq : (v 0) ^ 2 ≤ 1 - (v 1) ^ 2 := by
          have := ft03c2b_euc2_norm_sq v; nlinarith [norm_nonneg v]
        rw [← Real.sqrt_sq hv0]; exact Real.sqrt_le_sqrt hsq
      dsimp [u0, sh]; linarith
    by_cases hhi : 1 - δ_A / 2 ≤ u0
    · have hy : y = F (torusThickMap θ φ v) := by
        have hnotS : F (torusThickMap θ φ v) ∉ F '' S_box := by
          rintro ⟨z, hz, hEq⟩
          have hz_eq : z = torusThickMap θ φ v := by
            have hinv := ft03c2_torusThickInv_leftInverse hθn hφn (show ‖v‖ < 2 by linarith)
            have hφn' : φ 0 ≤ -(1 / 2 : ℝ) := ft03c2_theta0_le_neg_half hφn hφ0 (hβ.trans (by linarith))
            have hdist : (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 := by
              have h1 := ft03c2b_torusDist_ge_of_neg_half hφn'
              nlinarith [sq_nonneg ‖θ - torusBaseE0‖]
            have hwW : torusThickMap θ φ v ∈ W := hModel_W
              ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθn⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφn⟩),
                ⟨v, mem_closedBall_zero_iff.mpr hvn⟩), ⟨hdist, trivial⟩, rfl⟩
            exact (hleft z hz.1).symm.trans ((congrArg inv hEq).trans (hleft _ hwW))
          subst hz_eq
          have hinv := ft03c2_torusThickInv_leftInverse hθn hφn (show ‖v‖ < 2 by linarith)
          have hlt := hz.2.2.2.1.2
          rw [hinv.2.2] at hlt
          simp only [one_pow, one_mul, b₀, Matrix.cons_val_one, Matrix.cons_val_zero] at hlt
          dsimp [u0, sh] at hhi; linarith
        have := congrArg Φ₀ hΦy; rw [ft03c2_apply_symm Φ₀, hΦ₀_out _ hnotS] at this; exact this
      exact ⟨v, rfl, hvn, by dsimp [u0, sh] at hhi; linarith, by linarith, hy⟩
    · push Not at hhi
      -- Strictly inside `Ioo (-1/2) (1 - δ_A/2)`: apply 1D IVT monotonicity along the `(θ, φ, v 1)` fiber!
      let mkV : ℝ → Euc2 := fun t => mkEuc2 (t + sh) (v 1)
      let mkZ : ℝ → Euc4 := fun t => torusThickMap θ φ (mkV t)
      have hmkV_1 (t : ℝ) : (mkV t) 1 = v 1 := by simp [mkV, mkEuc2]
      have hmkV_0 (t : ℝ) : (mkV t) 0 = t + sh := by simp [mkV, mkEuc2]
      have hmkZ_W (t : ℝ) (ht : t ∈ Icc (-(1 / 2 : ℝ)) (1 - δ_A / 2)) : mkZ t ∈ W :=
        hW_mem θ φ (mkV t) hθn hφn hφ0
          (abs_le.mp (hβ.trans (by linarith)))
          (by simp only [one_pow, one_mul, hmkV_0, hmkV_1, sh, add_sub_cancel_right]; exact ht)
          (by rw [hmkV_1]; exact abs_le.mp (hv1.trans (by linarith)))
      have hmkZ_lt2 (t : ℝ) (ht : t ∈ Icc (-(1 / 2 : ℝ)) (1 - δ_A / 2)) : ‖mkV t‖ < 2 := by
        have hv12 : (v 1) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
          have : |v 1| ≤ 1 / 8 := hv1.trans (by linarith)
          rw [← sq_abs]; nlinarith [abs_nonneg (v 1)]
        have hsq : ‖mkV t‖ ^ 2 < 4 := by
          rw [ft03c2b_euc2_norm_sq, hmkV_0, hmkV_1]
          nlinarith [ht.1, ht.2, hrt.1, hrt.2]
        nlinarith [norm_nonneg (mkV t)]
      let g : ℝ → ℝ := fun t => (torusThickInvV (inv (Φ₀ (F (mkZ t))))) 0 - sh
      have hmkZ_cont : Continuous mkZ := by
        have hmkV_c : Continuous mkV := by
          let mkL : ℝ × ℝ →L[ℝ] Euc2 :=
            (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (euc2BasisFun 0) +
              (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (euc2BasisFun 1)
          have heq : mkV = fun t => mkL (t + sh, v 1) := by
            funext t; ext i; fin_cases i <;> simp [mkV, mkEuc2, mkL, euc2BasisFun, EuclideanSpace.basisFun_apply]
          rw [heq]; exact mkL.continuous.comp ((continuous_id.add continuous_const).prodMk continuous_const)
        exact ft03c2_contDiff_torusThickMap.continuous.comp ((continuous_const.prodMk continuous_const).prodMk hmkV_c)
      have hΦ₀_maps : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 - δ_A / 2),
          ∃ w' ∈ W, Φ₀ (F (mkZ t)) = F w' ∧
            torusThickInvTheta w' = θ ∧ torusThickInvPhi w' = φ ∧
            (torusThickInvV w') 1 = v 1 ∧ g t = (torusThickInvV w') 0 - sh ∧
            (t ∈ Ioo (-(1 / 2 : ℝ)) (1 - δ_A / 2) → g t ∈ Ioo (-(1 / 2 : ℝ)) (1 - δ_A / 2)) := by
        intro t ht
        obtain ⟨w', hw'W, hEq, hθe, hφe, hv1e, _, _, hioo⟩ := hΦ₀_pres (mkZ t) (hmkZ_W t ht)
        have hi := ft03c2_torusThickInv_leftInverse hθn hφn (hmkZ_lt2 t ht)
        have hgt : g t = (torusThickInvV w') 0 - sh := by dsimp [g]; rw [hEq, hleft w' hw'W]
        refine ⟨w', hw'W, hEq, hθe.trans hi.1, hφe.trans hi.2.1,
          hv1e.trans (by rw [hi.2.2, hmkV_1]), hgt, fun ht_o => ?_⟩
        have h1 : (torusThickInvV (mkZ t)) 0 - (1 : ℝ) * (√((1 : ℝ) ^ 2 - ((torusThickInvV (mkZ t)) 1) ^ 2) - 1) ∈
            Ioo (a₀ 1) (b₀ 1) := by
          rw [hi.2.2, hmkV_0, hmkV_1]; simp only [one_pow, one_mul, sh, add_sub_cancel_right]; exact ht_o
        have h2 := hioo h1
        rw [hv1e, hi.2.2, hmkV_1] at h2
        simp only [one_pow, one_mul] at h2
        rw [hgt]; exact h2
      have hg_cont : ContinuousOn g (Icc (-(1 / 2 : ℝ)) (1 - δ_A / 2)) := by
        have h1 : ContinuousOn (fun t => inv (Φ₀ (F (mkZ t)))) (Icc (-(1 / 2 : ℝ)) (1 - δ_A / 2)) :=
          hinv_cd.continuousOn.comp
            (Φ₀.contMDiff_fwd.continuous.comp_continuousOn
              ((hF_cd.continuousOn.comp hmkZ_cont.continuousOn hmkZ_W)))
            fun t ht => by obtain ⟨w', hw'W, hEq, _⟩ := hΦ₀_maps t ht; exact ⟨w', hw'W, hEq.symm⟩
        have h2 : ContinuousOn (fun t => torusThickInvV (inv (Φ₀ (F (mkZ t))))) (Icc (-(1 / 2 : ℝ)) (1 - δ_A / 2)) :=
          ft03c2_contDiffOn_torusThickInv.2.2.continuousOn.comp h1 fun t ht => by
            obtain ⟨w', hw'W, hEq, _⟩ := hΦ₀_maps t ht; rw [hEq, hleft w' hw'W]; exact hW_tor hw'W
        exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn h2).sub continuousOn_const
      have hg_inj : InjOn g (Icc (-(1 / 2 : ℝ)) (1 - δ_A / 2)) := fun t₁ ht₁ t₂ ht₂ hEq => by
        obtain ⟨w₁, hw₁W, hE₁, hθ₁, hφ₁, hv₁, hg₁, _⟩ := hΦ₀_maps t₁ ht₁
        obtain ⟨w₂, hw₂W, hE₂, hθ₂, hφ₂, hv₂, hg₂, _⟩ := hΦ₀_maps t₂ ht₂
        have hv0_eq : (torusThickInvV w₁) 0 = (torusThickInvV w₂) 0 := by linarith
        have hv_eq : torusThickInvV w₁ = torusThickInvV w₂ := by
          ext i; fin_cases i; exact hv0_eq; exact hv₁.trans hv₂.symm
        have hw_eq : w₁ = w₂ := by
          rw [← torusThickMap_rightInverse (hW_tor hw₁W), ← torusThickMap_rightInverse (hW_tor hw₂W),
            hθ₁, hθ₂, hφ₁, hφ₂, hv_eq]
        have hmk_eq : mkZ t₁ = mkZ t₂ := by
          have := Φ₀.injective (hE₁.trans ((congrArg F hw_eq).trans hE₂.symm))
          exact (hleft _ (hmkZ_W t₁ ht₁)).symm.trans ((congrArg inv this).trans (hleft _ (hmkZ_W t₂ ht₂)))
        have hi₁ := ft03c2_torusThickInv_leftInverse hθn hφn (hmkZ_lt2 t₁ ht₁)
        have hi₂ := ft03c2_torusThickInv_leftInverse hθn hφn (hmkZ_lt2 t₂ ht₂)
        have h1 := congrArg (fun z => (torusThickInvV z) 0) hmk_eq
        rw [hi₁.2.2, hi₂.2.2, hmkV_0, hmkV_0] at h1; linarith
      have hg_end : ∀ t ∈ ({-(1 / 2 : ℝ), 1 - δ_A / 2} : Set ℝ), g t = t := fun t ht => by
        have htI : t ∈ Icc (-(1 / 2 : ℝ)) (1 - δ_A / 2) := by
          rcases ht with rfl | rfl <;> constructor <;> linarith
        have hnotS : F (mkZ t) ∉ F '' S_box := by
          rintro ⟨z, hz, hEq⟩
          have hz_eq : z = mkZ t := (hleft z hz.1).symm.trans ((congrArg inv hEq).trans (hleft _ (hmkZ_W t htI)))
          subst hz_eq
          have hi := ft03c2_torusThickInv_leftInverse hθn hφn (hmkZ_lt2 t htI)
          have hioo := hz.2.2.2.1; rw [hi.2.2, hmkV_0, hmkV_1] at hioo
          simp only [one_pow, one_mul, sh, add_sub_cancel_right, a₀, b₀, Matrix.cons_val_one, Matrix.cons_val_zero] at hioo
          rcases ht with rfl | rfl <;> linarith [hioo.1, hioo.2]
        have hi := ft03c2_torusThickInv_leftInverse hθn hφn (hmkZ_lt2 t htI)
        dsimp [g]; rw [hΦ₀_out _ hnotS, hleft _ (hmkZ_W t htI), hi.2.2, hmkV_0]; ring
      have hg_mono : StrictMonoOn g (Icc (-(1 / 2 : ℝ)) (1 - δ_A / 2)) :=
        ft03c2b_strictMonoOn_of_inj_endpoints (by linarith) hg_cont hg_inj
          (by rw [hg_end _ (Or.inl rfl), hg_end _ (Or.inr rfl)]; linarith)
      -- Evaluate `g (-1/4) = 1 - 2 * δ_A` via `hΦ₀_shift`:
      have hq_mem : (-(1 / 4 : ℝ)) ∈ Icc (-(1 / 2 : ℝ)) (1 - δ_A / 2) := ⟨by linarith, by linarith⟩
      have hg_qtr : g (-(1 / 4 : ℝ)) = 1 - 2 * δ_A := by
        have hi := ft03c2_torusThickInv_leftInverse hθn hφn (hmkZ_lt2 _ hq_mem)
        obtain ⟨w', hw'W, hEq, _, _, _, hv0'⟩ := hΦ₀_shift (mkZ (-(1 / 4 : ℝ))) (hmkZ_W _ hq_mem)
          (by rw [hi.2.1]; exact hφ0)
          (by rw [hi.2.1]; exact abs_le.mp hβ)
          (by rw [hi.2.2, hmkV_0, hmkV_1]; simp only [one_pow, one_mul, sh, add_sub_cancel_right]; exact ⟨le_rfl, by linarith⟩)
          (by rw [hi.2.2, hmkV_1]; exact abs_le.mp hv1)
        dsimp [g]; rw [hEq, hleft w' hw'W, hv0', hi.2.2, hmkV_0]; ring
      -- Now evaluate at `u0 ∈ (-(1/4), 1 - δ_A/2)`!
      have hu0_I : u0 ∈ Icc (-(1 / 2 : ℝ)) (1 - δ_A / 2) := ⟨by linarith, hhi.le⟩
      have hmk_v : mkV u0 = v := by ext i; fin_cases i; simp [mkV, mkEuc2, u0]; simp [mkV, mkEuc2]
      obtain ⟨w', hw'W, hEq, hθ', hφ', hv1', hgu0, hu_ioo⟩ := hΦ₀_maps u0 hu0_I
      have hgu0_gt : 1 - 2 * δ_A < g u0 := by rw [← hg_qtr]; exact hg_mono hq_mem hu0_I (by linarith)
      have hgu0_o := hu_ioo ⟨by linarith, hhi⟩
      have hvn' : ‖torusThickInvV w'‖ < 1 :=
        (ft03c2b_torusInt_of_uA hθn hφn hφ0 (hβ.trans (by linarith))
          (by rw [hv1']; exact hv1.trans (by linarith))
          (by rw [hv1']; linarith [hgu0_o.1]) (by rw [hv1']; linarith [hgu0_o.2])).2.1
      have hy : y = F (torusThickMap θ φ (torusThickInvV w')) := by
        have h1 := congrArg Φ₀ hΦy
        rw [ft03c2_apply_symm Φ₀] at h1
        have h2 : Φ₀ (F (mkZ u0)) = F w' := hEq
        change Φ₀ (F (torusThickMap θ φ (mkV u0))) = F w' at h2
        rw [hmk_v] at h2
        rw [h1, h2, ← hθ', ← hφ', torusThickMap_rightInverse (hW_tor hw'W)]
      refine ⟨torusThickInvV w', hv1', hvn'.le, ?_, ?_, hy⟩
      · linarith [hrt.1, hgu0, hgu0_gt]
      · rw [hv1']; linarith [hgu0, hgu0_gt]

set_option maxHeartbeats 600000 in
/-- **B-Slab Clearing Diffeomorphism (`p1bStep3_torus_clear_B_slab_diffeo`)**:
Exact mirror of `p1bStep3_torus_clear_A_slab_diffeo` for `basisB` (`θ ≈ (-1,0), v₀ ≤ 0`),
supported strictly inside `F '' (modelPuncturedTorus4DInt ∩ {|α| < w_B, |v₁| < w_B})`! -/
theorem p1bStep3_torus_clear_B_slab_diffeo
    {W : Set Euc4} {F : Euc4 → M} {inv : M → Euc4}
    (hW_o : IsOpen W) (hW_tor : W ⊆ torusThickOpenDom) (hFW_o : IsOpen (F '' W))
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W)
    (hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (F '' W))
    (hleft : ∀ z ∈ W, inv (F z) = z) (hright : ∀ y ∈ F '' W, F (inv y) = y)
    {w_B δ_B : ℝ} (hwB0 : 0 < w_B) (hwB8 : w_B ≤ 1 / 8) (hδB0 : 0 < δ_B) (hδB8 : δ_B < 1 / 8)
    (hModel_W : modelPuncturedTorus4D ⊆ W) :
    ∃ (K_supp : Set M) (Φ : SmoothDiffeo4D M),
      IsCompact K_supp ∧
      K_supp ⊆ F '' (modelPuncturedTorus4DInt ∩
        {w : Euc4 | w ∈ W ∧ (torusThickInvTheta w) 0 < 1 ∧
          |torusUnitAngle (torusThickInvTheta w)| ≤ w_B ∧
          |(torusThickInvV w) 1| ≤ w_B ∧ (torusThickInvV w) 0 < 3 / 4}) ∧
      (∀ x ∉ K_supp, Φ x = x) ∧
      (∀ w ∈ W, ∃ w' ∈ W, Φ (F w) = F w' ∧
        torusThickInvTheta w' = torusThickInvTheta w ∧
        torusThickInvPhi w' = torusThickInvPhi w ∧
        (torusThickInvV w') 1 = (torusThickInvV w) 1) ∧
      (∀ y : M, ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → θ 0 < 1 →
        |torusUnitAngle θ| ≤ w_B / 2 → |v 1| ≤ w_B / 2 → v 0 ≤ 0 → ‖v‖ ≤ 1 →
        Φ y = F (torusThickMap θ φ v) →
        ∃ v' : Euc2, v' 1 = v 1 ∧ ‖v'‖ ≤ 1 ∧ v' 0 < 0 ∧
          v' 0 - (-1 : ℝ) * (√(1 - (v' 1) ^ 2) - 1) ≤ -(1 - 2 * δ_B) ∧
          y = F (torusThickMap θ φ v')) := by
  classical
  let a₀ : Fin 3 → ℝ := ![-w_B, -1 + δ_B / 2, -w_B]
  let a₁ : Fin 3 → ℝ := ![-(w_B / 2), -1 + δ_B, -(w_B / 2)]
  let b₁ : Fin 3 → ℝ := ![w_B / 2, 1 / 4, w_B / 2]
  let b₀ : Fin 3 → ℝ := ![w_B, 1 / 2, w_B]
  have hW_mem : ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → θ 0 < 1 →
      torusUnitAngle θ ∈ Icc (-w_B) w_B →
      v 0 - (-1 : ℝ) * (√((1 : ℝ) ^ 2 - (v 1) ^ 2) - 1) ∈ Icc (-1 + δ_B / 2) (1 / 2) →
      v 1 ∈ Icc (-w_B) w_B →
      torusThickMap θ φ v ∈ W := fun θ φ v hθn hφn hθ0 hα hu hv1 => by
    have hrt := ft03c2b_sqrt_one_sub_sq_bounds (show |v 1| ≤ 1 / 8 from abs_le.mpr ⟨by linarith [hv1.1], by linarith [hv1.2]⟩)
    have hv12 : (v 1) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      have : |v 1| ≤ 1 / 8 := abs_le.mpr ⟨by linarith [hv1.1], by linarith [hv1.2]⟩
      rw [← sq_abs]; nlinarith [abs_nonneg (v 1)]
    have hv0_lo : -√(1 - (v 1) ^ 2) + δ_B / 2 ≤ v 0 := by
      have := hu.1; simp only [one_pow] at this; linarith
    have hv0_hi : v 0 ≤ 3 / 4 := by
      have := hu.2; simp only [one_pow] at this; linarith
    have hvn : ‖v‖ ≤ 1 := by
      have hsq : ‖v‖ ^ 2 ≤ 1 := by
        rw [ft03c2b_euc2_norm_sq]
        by_cases h0 : v 0 ≤ 0
        · have h1 : (v 0) ^ 2 ≤ (√(1 - (v 1) ^ 2)) ^ 2 := by nlinarith
          rw [Real.sq_sqrt (by linarith)] at h1; linarith
        · push Not at h0; nlinarith
      nlinarith [norm_nonneg v]
    have hθ_neg : θ 0 ≤ -(1 / 2 : ℝ) :=
      ft03c2_theta0_le_neg_half hθn hθ0 ((abs_le.mpr hα).trans (by linarith))
    have hdist : (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 := by
      have h1 := ft03c2b_torusDist_ge_of_neg_half hθ_neg
      nlinarith [sq_nonneg ‖φ - torusBaseE0‖]
    exact hModel_W ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθn⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφn⟩),
      ⟨v, mem_closedBall_zero_iff.mpr hvn⟩), ⟨hdist, trivial⟩, rfl⟩
  obtain ⟨Φ₀, hΦ₀_out, hΦ₀_pres, hΦ₀_shift⟩ := exists_torusV0Shift_diffeo
    hW_o hW_tor hFW_o hF_cd hinv_cd hleft hright false (Or.inr rfl) (by norm_num) (by norm_num)
    a₀ a₁ b₁ b₀
    (fun i => by fin_cases i <;> simp [a₀, a₁] <;> linarith)
    (fun i => by fin_cases i <;> simp [a₁, b₁] <;> linarith)
    (fun i => by fin_cases i <;> simp [b₁, b₀] <;> linarith)
    ⟨by simp [a₀]; linarith, by simp [b₀]; linarith⟩
    ⟨by simp [a₀]; linarith, by simp [b₀]; norm_num⟩
    ⟨by simp [a₀]; linarith, by simp [b₀]; linarith⟩
    (fun θ φ v hθn hφn hθ0 hα hu hv1 => hW_mem θ φ v hθn hφn hθ0 hα hu hv1)
    (lo := 1 / 4 - δ_B) (hi := 1 / 4) (Δ := -(5 / 4 - 2 * δ_B))
    (by simp [a₁]; linarith) (by simp [b₁]) (by simp [a₁]; linarith) (by simp [b₁]; linarith)
  let S_box : Set Euc4 := {w : Euc4 | w ∈ W ∧ (torusThickInvTheta w) 0 < 1 ∧
    torusUnitAngle (torusThickInvTheta w) ∈ Ioo (a₀ 0) (b₀ 0) ∧
    (torusThickInvV w) 0 - (-1 : ℝ) * (√((1 : ℝ) ^ 2 - ((torusThickInvV w) 1) ^ 2) - 1) ∈ Ioo (a₀ 1) (b₀ 1) ∧
    (torusThickInvV w) 1 ∈ Ioo (a₀ 2) (b₀ 2)}
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
  have : CompactSpace (Icc (-w_B) w_B) := isCompact_iff_compactSpace.mp isCompact_Icc
  have : CompactSpace (Icc (-1 + δ_B / 2) (1 / 2 : ℝ)) := isCompact_iff_compactSpace.mp isCompact_Icc
  let K_box : Set Euc4 := (fun p : (BoundaryS1 × Icc (-w_B) w_B) × (Icc (-w_B) w_B × Icc (-1 + δ_B / 2) (1 / 2 : ℝ)) =>
    torusThickMap (rotAngle2D p.1.2.1 torusAntiE0) p.1.1.1
      (mkEuc2 (p.2.2.1 + (-1 : ℝ) * (√(1 - p.2.1.1 ^ 2) - 1)) p.2.1.1)) '' Set.univ
  have hKbox_cpt : IsCompact K_box := by
    refine isCompact_univ.image (ft03c2_contDiff_torusThickMap.continuous.comp
      (((contDiff_rotAngle2D.continuous.comp
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk continuous_const)).prodMk
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
        (ft03c2_mkEuc2_cd.continuous.comp
          (((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).add
            (continuous_const.mul
              (((continuous_const.sub ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).pow 2)).sqrt).sub
                continuous_const))).prodMk
            (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))))))
  have hKbox_sub : K_box ⊆ modelPuncturedTorus4DInt ∩
      {w : Euc4 | w ∈ W ∧ (torusThickInvTheta w) 0 < 1 ∧
        |torusUnitAngle (torusThickInvTheta w)| ≤ w_B ∧ |(torusThickInvV w) 1| ≤ w_B ∧
        (torusThickInvV w) 0 < 3 / 4} := by
    rintro _ ⟨⟨⟨φ, ⟨α, hα⟩⟩, ⟨⟨y, hy⟩, ⟨u, hu⟩⟩⟩, -, rfl⟩
    have hφn : ‖φ.1‖ = 1 := mem_sphere_zero_iff_norm.mp φ.2
    have hθn : ‖rotAngle2D α torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
    have hα_abs : |α| ≤ w_B := abs_le.mpr hα
    have hα_lt : |α| < Real.pi := by linarith [Real.pi_gt_three]
    have hθ_ang : torusUnitAngle (rotAngle2D α torusAntiE0) = α := torusUnitAngle_rotAngle2D hα_lt
    have hθ0 : (rotAngle2D α torusAntiE0) 0 < 1 := by
      simp only [rotAngle2D, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hα2 : α ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg α]
      linarith [Real.one_sub_sq_div_two_le_cos (x := α)]
    let v : Euc2 := mkEuc2 (u + (-1 : ℝ) * (√(1 - y ^ 2) - 1)) y
    have hv0 : v 0 = u + (-1 : ℝ) * (√(1 - y ^ 2) - 1) := by simp [v, mkEuc2]
    have hv1 : v 1 = y := by simp [v, mkEuc2]
    have ⟨hint, hvn, hv0hi⟩ := ft03c2b_torusInt_of_uB (v := v) hθn hφn hθ0
      (by rw [hθ_ang]; exact hα_abs.trans hwB8)
      (by rw [hv1]; exact (abs_le.mpr hy).trans hwB8)
      (by rw [hv0, hv1]; linarith [hu.1]) (by rw [hv0, hv1]; linarith [hu.2])
    have hi := ft03c2_torusThickInv_leftInverse hθn hφn (show ‖v‖ < 2 by linarith)
    have hwW : torusThickMap (rotAngle2D α torusAntiE0) φ.1 v ∈ W :=
      hW_mem (rotAngle2D α torusAntiE0) φ.1 v hθn hφn hθ0 (by rwa [hθ_ang])
        (by rw [hv0, hv1]; simp only [one_pow, add_sub_cancel_right]; exact hu)
        (by rw [hv1]; exact hy)
    exact ⟨hint, hwW, by rw [hi.1]; exact hθ0, by rw [hi.1, hθ_ang]; exact hα_abs,
      by rw [hi.2.2, hv1]; exact abs_le.mpr hy, by rw [hi.2.2]; exact hv0hi⟩
  have hSbox_sub_K : S_box ⊆ K_box := fun w hw => by
    have ⟨hθn, hφn⟩ := ft03c2_torusThickInv_norm (hW_tor hw.1)
    have hα := hw.2.2.1; simp only [mem_Ioo, a₀, b₀, Matrix.cons_val_zero] at hα
    have hu := hw.2.2.2.1; simp only [mem_Ioo, one_pow, a₀, b₀, Matrix.cons_val_one, Matrix.cons_val_zero] at hu
    have hv1 := hw.2.2.2.2; simp only [mem_Ioo, a₀, b₀, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero] at hv1
    refine ⟨((⟨torusThickInvPhi w, mem_sphere_zero_iff_norm.mpr hφn⟩,
      ⟨torusUnitAngle (torusThickInvTheta w), ⟨hα.1.le, hα.2.le⟩⟩),
      (⟨(torusThickInvV w) 1, ⟨hv1.1.le, hv1.2.le⟩⟩,
       ⟨(torusThickInvV w) 0 - (-1 : ℝ) * (√(1 - ((torusThickInvV w) 1) ^ 2) - 1), ⟨hu.1.le, hu.2.le⟩⟩)),
      trivial, ?_⟩
    dsimp only
    rw [rotAngle2D_torusUnitAngle hθn hw.2.1]
    have hv_eq : mkEuc2 (((torusThickInvV w) 0 - (-1 : ℝ) * (√(1 - ((torusThickInvV w) 1) ^ 2) - 1)) +
        (-1 : ℝ) * (√(1 - ((torusThickInvV w) 1) ^ 2) - 1)) ((torusThickInvV w) 1) = torusThickInvV w := by
      ext i; fin_cases i <;> simp [mkEuc2]
    rw [hv_eq, torusThickMap_rightInverse (hW_tor hw.1)]
  have hKsupp_cpt : IsCompact (F '' K_box) :=
    hKbox_cpt.image_of_continuousOn (hF_cd.continuousOn.mono fun _ h => (hKbox_sub h).2.1)
  have hΦ₀i_out : ∀ x ∉ F '' K_box, Φ₀.symm x = x := fun x hx => by
    have hfix : Φ₀ x = x := hΦ₀_out x fun hs => hx (image_mono hSbox_sub_K hs)
    exact Φ₀.injective (by rw [ft03c2_apply_symm Φ₀, hfix])
  refine ⟨F '' K_box, Φ₀.symm, hKsupp_cpt, image_mono hKbox_sub, hΦ₀i_out, ?_, ?_⟩
  · intro w hw
    by_cases hbox : w ∈ S_box
    · have hmemW : Φ₀.symm (F w) ∈ F '' W := by
        by_contra hout
        have hnotS : Φ₀.symm (F w) ∉ F '' S_box := fun ⟨z, hz, hEq⟩ => hout ⟨z, hz.1, hEq⟩
        have hfix := hΦ₀_out (Φ₀.symm (F w)) hnotS
        rw [ft03c2_apply_symm Φ₀] at hfix
        exact hout (hfix ▸ mem_image_of_mem F hw)
      obtain ⟨w', hw'W, hw'Eq⟩ := hmemW
      obtain ⟨w'', hw''W, hΦ₀w', hθe, hφe, hv1e, _, _, _⟩ := hΦ₀_pres w' hw'W
      have hFw'' : F w'' = F w := by rw [← hΦ₀w', hw'Eq, ft03c2_apply_symm Φ₀]
      have hw''_eq : w'' = w := by rw [← hleft w'' hw''W, hFw'', hleft w hw]
      subst hw''_eq
      exact ⟨w', hw'W, hw'Eq.symm, hθe.symm, hφe.symm, hv1e.symm⟩
    · have hfix : Φ₀ (F w) = F w := hΦ₀_out (F w) fun ⟨z, hz, hEq⟩ => by
        have := (hleft z hz.1).symm.trans ((congrArg inv hEq).trans (hleft w hw))
        exact hbox (this ▸ hz)
      exact ⟨w, hw, Φ₀.injective (by rw [ft03c2_apply_symm Φ₀, hfix]), rfl, rfl, rfl⟩
  · intro y θ φ v hθn hφn hθ0 hα hv1 hv0 hvn hΦy
    have hrt := ft03c2b_sqrt_one_sub_sq_bounds (hv1.trans (by linarith))
    let sh : ℝ := (-1 : ℝ) * (√(1 - (v 1) ^ 2) - 1)
    let u0 : ℝ := v 0 - sh
    have hu0_hi : u0 ≤ 0 := by dsimp [u0, sh]; linarith
    have hu0_lo : -(1 : ℝ) ≤ u0 := by
      have hv0_ge : -√(1 - (v 1) ^ 2) ≤ v 0 := by
        have hsq : (-v 0) ^ 2 ≤ 1 - (v 1) ^ 2 := by
          have := ft03c2b_euc2_norm_sq v; nlinarith [norm_nonneg v]
        have := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq (by linarith : 0 ≤ -v 0)] at this; linarith
      dsimp [u0, sh]; linarith
    by_cases hlo : u0 ≤ -1 + δ_B / 2
    · have hy : y = F (torusThickMap θ φ v) := by
        have hnotS : F (torusThickMap θ φ v) ∉ F '' S_box := by
          rintro ⟨z, hz, hEq⟩
          have hz_eq : z = torusThickMap θ φ v := by
            have hθ_neg : θ 0 ≤ -(1 / 2 : ℝ) := ft03c2_theta0_le_neg_half hθn hθ0 (hα.trans (by linarith))
            have hdist : (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 := by
              have h1 := ft03c2b_torusDist_ge_of_neg_half hθ_neg
              nlinarith [sq_nonneg ‖φ - torusBaseE0‖]
            have hwW : torusThickMap θ φ v ∈ W := hModel_W
              ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθn⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφn⟩),
                ⟨v, mem_closedBall_zero_iff.mpr hvn⟩), ⟨hdist, trivial⟩, rfl⟩
            exact (hleft z hz.1).symm.trans ((congrArg inv hEq).trans (hleft _ hwW))
          subst hz_eq
          have hinv := ft03c2_torusThickInv_leftInverse hθn hφn (show ‖v‖ < 2 by linarith)
          have hgt := hz.2.2.2.1.1
          rw [hinv.2.2] at hgt
          simp only [one_pow, a₀, Matrix.cons_val_one, Matrix.cons_val_zero] at hgt
          dsimp [u0, sh] at hlo; linarith
        have := congrArg Φ₀ hΦy; rw [ft03c2_apply_symm Φ₀, hΦ₀_out _ hnotS] at this; exact this
      exact ⟨v, rfl, hvn, by dsimp [u0, sh] at hlo; linarith, by linarith, hy⟩
    · push Not at hlo
      let mkV : ℝ → Euc2 := fun t => mkEuc2 (t + sh) (v 1)
      let mkZ : ℝ → Euc4 := fun t => torusThickMap θ φ (mkV t)
      have hmkV_1 (t : ℝ) : (mkV t) 1 = v 1 := by simp [mkV, mkEuc2]
      have hmkV_0 (t : ℝ) : (mkV t) 0 = t + sh := by simp [mkV, mkEuc2]
      have hmkZ_W (t : ℝ) (ht : t ∈ Icc (-1 + δ_B / 2) (1 / 2)) : mkZ t ∈ W :=
        hW_mem θ φ (mkV t) hθn hφn hθ0
          (abs_le.mp (hα.trans (by linarith)))
          (by simp only [one_pow, hmkV_0, hmkV_1, sh, add_sub_cancel_right]; exact ht)
          (by rw [hmkV_1]; exact abs_le.mp (hv1.trans (by linarith)))
      have hmkZ_lt2 (t : ℝ) (ht : t ∈ Icc (-1 + δ_B / 2) (1 / 2)) : ‖mkV t‖ < 2 := by
        have hv12 : (v 1) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
          have : |v 1| ≤ 1 / 8 := hv1.trans (by linarith)
          rw [← sq_abs]; nlinarith [abs_nonneg (v 1)]
        have hsq : ‖mkV t‖ ^ 2 < 4 := by
          rw [ft03c2b_euc2_norm_sq, hmkV_0, hmkV_1]
          nlinarith [ht.1, ht.2, hrt.1, hrt.2]
        nlinarith [norm_nonneg (mkV t)]
      let g : ℝ → ℝ := fun t => (torusThickInvV (inv (Φ₀ (F (mkZ t))))) 0 - sh
      have hmkZ_cont : Continuous mkZ := by
        have hmkV_c : Continuous mkV := by
          let mkL : ℝ × ℝ →L[ℝ] Euc2 :=
            (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (euc2BasisFun 0) +
              (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (euc2BasisFun 1)
          have heq : mkV = fun t => mkL (t + sh, v 1) := by
            funext t; ext i; fin_cases i <;> simp [mkV, mkEuc2, mkL, euc2BasisFun, EuclideanSpace.basisFun_apply]
          rw [heq]; exact mkL.continuous.comp ((continuous_id.add continuous_const).prodMk continuous_const)
        exact ft03c2_contDiff_torusThickMap.continuous.comp ((continuous_const.prodMk continuous_const).prodMk hmkV_c)
      have hΦ₀_maps : ∀ t ∈ Icc (-1 + δ_B / 2) (1 / 2),
          ∃ w' ∈ W, Φ₀ (F (mkZ t)) = F w' ∧
            torusThickInvTheta w' = θ ∧ torusThickInvPhi w' = φ ∧
            (torusThickInvV w') 1 = v 1 ∧ g t = (torusThickInvV w') 0 - sh ∧
            (t ∈ Ioo (-1 + δ_B / 2) (1 / 2) → g t ∈ Ioo (-1 + δ_B / 2) (1 / 2)) := by
        intro t ht
        obtain ⟨w', hw'W, hEq, hθe, hφe, hv1e, _, _, hioo⟩ := hΦ₀_pres (mkZ t) (hmkZ_W t ht)
        have hi := ft03c2_torusThickInv_leftInverse hθn hφn (hmkZ_lt2 t ht)
        have hgt : g t = (torusThickInvV w') 0 - sh := by dsimp [g]; rw [hEq, hleft w' hw'W]
        refine ⟨w', hw'W, hEq, hθe.trans hi.1, hφe.trans hi.2.1,
          hv1e.trans (by rw [hi.2.2, hmkV_1]), hgt, fun ht_o => ?_⟩
        have h1 : (torusThickInvV (mkZ t)) 0 - (-1 : ℝ) * (√((1 : ℝ) ^ 2 - ((torusThickInvV (mkZ t)) 1) ^ 2) - 1) ∈
            Ioo (a₀ 1) (b₀ 1) := by
          rw [hi.2.2, hmkV_0, hmkV_1]; simp only [one_pow, sh, add_sub_cancel_right]; exact ht_o
        have h2 := hioo h1
        rw [hv1e, hi.2.2, hmkV_1] at h2; simp only [one_pow] at h2
        rw [hgt]; exact h2
      have hg_cont : ContinuousOn g (Icc (-1 + δ_B / 2) (1 / 2)) := by
        have h1 : ContinuousOn (fun t => inv (Φ₀ (F (mkZ t)))) (Icc (-1 + δ_B / 2) (1 / 2)) :=
          hinv_cd.continuousOn.comp
            (Φ₀.contMDiff_fwd.continuous.comp_continuousOn
              (hF_cd.continuousOn.comp hmkZ_cont.continuousOn hmkZ_W))
            fun t ht => by obtain ⟨w', hw'W, hEq, _⟩ := hΦ₀_maps t ht; exact ⟨w', hw'W, hEq.symm⟩
        have h2 : ContinuousOn (fun t => torusThickInvV (inv (Φ₀ (F (mkZ t))))) (Icc (-1 + δ_B / 2) (1 / 2)) :=
          ft03c2_contDiffOn_torusThickInv.2.2.continuousOn.comp h1 fun t ht => by
            obtain ⟨w', hw'W, hEq, _⟩ := hΦ₀_maps t ht; rw [hEq, hleft w' hw'W]; exact hW_tor hw'W
        exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn h2).sub continuousOn_const
      have hg_inj : InjOn g (Icc (-1 + δ_B / 2) (1 / 2)) := fun t₁ ht₁ t₂ ht₂ hEq => by
        obtain ⟨w₁, hw₁W, hE₁, hθ₁, hφ₁, hv₁, hg₁, _⟩ := hΦ₀_maps t₁ ht₁
        obtain ⟨w₂, hw₂W, hE₂, hθ₂, hφ₂, hv₂, hg₂, _⟩ := hΦ₀_maps t₂ ht₂
        have hv0_eq : (torusThickInvV w₁) 0 = (torusThickInvV w₂) 0 := by linarith
        have hv_eq : torusThickInvV w₁ = torusThickInvV w₂ := by
          ext i; fin_cases i; exact hv0_eq; exact hv₁.trans hv₂.symm
        have hw_eq : w₁ = w₂ := by
          rw [← torusThickMap_rightInverse (hW_tor hw₁W), ← torusThickMap_rightInverse (hW_tor hw₂W),
            hθ₁, hθ₂, hφ₁, hφ₂, hv_eq]
        have hmk_eq : mkZ t₁ = mkZ t₂ := by
          have := Φ₀.injective (hE₁.trans ((congrArg F hw_eq).trans hE₂.symm))
          exact (hleft _ (hmkZ_W t₁ ht₁)).symm.trans ((congrArg inv this).trans (hleft _ (hmkZ_W t₂ ht₂)))
        have hi₁ := ft03c2_torusThickInv_leftInverse hθn hφn (hmkZ_lt2 t₁ ht₁)
        have hi₂ := ft03c2_torusThickInv_leftInverse hθn hφn (hmkZ_lt2 t₂ ht₂)
        have h1 := congrArg (fun z => (torusThickInvV z) 0) hmk_eq
        rw [hi₁.2.2, hi₂.2.2, hmkV_0, hmkV_0] at h1; linarith
      have hg_end : ∀ t ∈ ({-1 + δ_B / 2, (1 / 2 : ℝ)} : Set ℝ), g t = t := fun t ht => by
        have htI : t ∈ Icc (-1 + δ_B / 2) (1 / 2) := by
          rcases ht with rfl | rfl <;> constructor <;> linarith
        have hnotS : F (mkZ t) ∉ F '' S_box := by
          rintro ⟨z, hz, hEq⟩
          have hz_eq : z = mkZ t := (hleft z hz.1).symm.trans ((congrArg inv hEq).trans (hleft _ (hmkZ_W t htI)))
          subst hz_eq
          have hi := ft03c2_torusThickInv_leftInverse hθn hφn (hmkZ_lt2 t htI)
          have hioo := hz.2.2.2.1; rw [hi.2.2, hmkV_0, hmkV_1] at hioo
          simp only [one_pow, sh, add_sub_cancel_right, a₀, b₀, Matrix.cons_val_one, Matrix.cons_val_zero] at hioo
          rcases ht with rfl | rfl <;> linarith [hioo.1, hioo.2]
        have hi := ft03c2_torusThickInv_leftInverse hθn hφn (hmkZ_lt2 t htI)
        dsimp [g]; rw [hΦ₀_out _ hnotS, hleft _ (hmkZ_W t htI), hi.2.2, hmkV_0]; ring
      have hg_mono : StrictMonoOn g (Icc (-1 + δ_B / 2) (1 / 2)) :=
        ft03c2b_strictMonoOn_of_inj_endpoints (by linarith) hg_cont hg_inj
          (by rw [hg_end _ (Or.inl rfl), hg_end _ (Or.inr rfl)]; linarith)
      have hq_mem : (1 / 4 : ℝ) ∈ Icc (-1 + δ_B / 2) (1 / 2) := ⟨by linarith, by linarith⟩
      have hg_qtr : g (1 / 4 : ℝ) = -(1 - 2 * δ_B) := by
        have hi := ft03c2_torusThickInv_leftInverse hθn hφn (hmkZ_lt2 _ hq_mem)
        obtain ⟨w', hw'W, hEq, _, _, _, hv0'⟩ := hΦ₀_shift (mkZ (1 / 4 : ℝ)) (hmkZ_W _ hq_mem)
          (by rw [hi.1]; exact hθ0)
          (by rw [hi.1]; exact abs_le.mp hα)
          (by rw [hi.2.2, hmkV_0, hmkV_1]; simp only [one_pow, sh, add_sub_cancel_right]; exact ⟨by linarith, le_rfl⟩)
          (by rw [hi.2.2, hmkV_1]; exact abs_le.mp hv1)
        dsimp [g]; rw [hEq, hleft w' hw'W, hv0', hi.2.2, hmkV_0]; ring
      have hu0_I : u0 ∈ Icc (-1 + δ_B / 2) (1 / 2) := ⟨hlo.le, by linarith⟩
      have hmk_v : mkV u0 = v := by ext i; fin_cases i; simp [mkV, mkEuc2, u0]; simp [mkV, mkEuc2]
      obtain ⟨w', hw'W, hEq, hθ', hφ', hv1', hgu0, hu_ioo⟩ := hΦ₀_maps u0 hu0_I
      have hgu0_lt : g u0 < -(1 - 2 * δ_B) := by rw [← hg_qtr]; exact hg_mono hu0_I hq_mem (by linarith)
      have hgu0_o := hu_ioo ⟨hlo, by linarith⟩
      have hvn' : ‖torusThickInvV w'‖ < 1 :=
        (ft03c2b_torusInt_of_uB hθn hφn hθ0 (hα.trans (by linarith))
          (by rw [hv1']; exact hv1.trans (by linarith))
          (by rw [hv1']; linarith [hgu0_o.1]) (by rw [hv1']; linarith [hgu0_o.2])).2.1
      have hy : y = F (torusThickMap θ φ (torusThickInvV w')) := by
        have h1 := congrArg Φ₀ hΦy
        rw [ft03c2_apply_symm Φ₀] at h1
        have h2 : Φ₀ (F (mkZ u0)) = F w' := hEq
        change Φ₀ (F (torusThickMap θ φ (mkV u0))) = F w' at h2
        rw [hmk_v] at h2
        rw [h1, h2, ← hθ', ← hφ', torusThickMap_rightInverse (hW_tor hw'W)]
      refine ⟨torusThickInvV w', hv1', hvn'.le, ?_, ?_, hy⟩
      · linarith [hrt.1, hgu0, hgu0_lt]
      · rw [hv1']; linarith [hgu0, hgu0_lt]

/-! ## Section 3 — Combined `A` & `B` Radial-Slab Clearing on a Torus Handle -/

private lemma ft03c2b_exists_capA_clearance
    {K_obs K_S : Set M} {b_S : FramedDiskBoundary M K_S} (S : SmoothModelSurfaceStage4D b_S)
    (j : Fin S.toThickened.genus) {W : Set Euc4}
    (hW_o : IsOpen W) (hW_S : W ⊆ S.torusOpenDom j) (hModel_W : modelPuncturedTorus4D ⊆ W)
    {b_C : FramedDiskBoundary M K_obs} (C : SmoothCap4D b_C)
    (hC_disj_A : Disjoint (range C.disc.core) (range (S.toThickened.basisA j).map)) :
    ∃ δ_A ∈ Ioo (0 : ℝ) (1 / 16), ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → φ 0 < 1 →
      |torusUnitAngle φ| ≤ 1 / 16 → |v 1| ≤ 1 / 16 → 0 < v 0 → ‖v‖ ≤ 1 →
      1 - 2 * δ_A ≤ v 0 - (√(1 - (v 1) ^ 2) - 1) →
      S.torusMap j (torusThickMap θ φ v) ∉ range C.disc.core := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
  have : CompactSpace (Icc (-(1 / 16 : ℝ)) (1 / 16)) := isCompact_iff_compactSpace.mp isCompact_Icc
  let F := S.torusMap j
  have hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W := (S.contMDiffOn_torusMap j).mono hW_S
  let U_C : Set M := (range C.disc.core)ᶜ
  have hUC_o : IsOpen U_C := (isCompact_range C.disc.core.continuous).isClosed.isOpen_compl
  have hpre_o : IsOpen (W ∩ F ⁻¹' U_C) := hF_cd.continuousOn.isOpen_inter_preimage hW_o hUC_o
  let K_A0 : Set Euc4 := (fun p : (BoundaryS1 × Icc (-(1 / 16 : ℝ)) (1 / 16)) × Icc (-(1 / 16 : ℝ)) (1 / 16) =>
    torusThickMap p.1.1.1 (rotAngle2D p.1.2.1 torusAntiE0)
      (mkEuc2 (√(1 - p.2.1 ^ 2)) p.2.1)) '' Set.univ
  have hKA0_cpt : IsCompact K_A0 := isCompact_univ.image (ft03c2_contDiff_torusThickMap.continuous.comp
    (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
      (contDiff_rotAngle2D.continuous.comp ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk continuous_const))).prodMk
      (ft03c2_mkEuc2_cd.continuous.comp
        (((continuous_const.sub ((continuous_subtype_val.comp continuous_snd).pow 2)).sqrt).prodMk
          (continuous_subtype_val.comp continuous_snd)))))
  have hKA0_sub : K_A0 ⊆ W ∩ F ⁻¹' U_C := by
    rintro _ ⟨⟨⟨θ, ⟨β, hβ⟩⟩, ⟨y, hy⟩⟩, -, rfl⟩
    let v : Euc2 := mkEuc2 (√(1 - y ^ 2)) y
    have hvn : ‖v‖ = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [ft03c2b_euc2_norm_sq]; simp only [v, mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [Real.sq_sqrt (by rw [← sq_abs]; nlinarith [abs_nonneg y, abs_le.mpr hy])]; ring
      nlinarith [norm_nonneg v]
    let σ : ℝ := Real.arcsin y
    have hσ_abs : |σ| ≤ 1 / 12 := by
      have hsin : Real.sin (1 / 12 : ℝ) ≥ 1 / 16 := by
        have := Real.sin_gt_sub_cube (x := (1 / 12 : ℝ)) (by norm_num); linarith
      have h1 : y ≤ Real.sin (1 / 12) := by linarith [hy.2]
      have h2 : Real.sin (-(1 / 12)) ≤ y := by rw [Real.sin_neg]; linarith [hy.1]
      rw [abs_le]; refine ⟨?_, ?_⟩
      · rw [← Real.arcsin_sin (by linarith [Real.pi_gt_three] : -(Real.pi / 2) ≤ -(1 / 12 : ℝ))
          (by linarith [Real.pi_gt_three])]; exact Real.arcsin_le_arcsin h2
      · rw [← Real.arcsin_sin (by linarith [Real.pi_gt_three] : -(Real.pi / 2) ≤ (1 / 12 : ℝ))
          (by linarith [Real.pi_gt_three])]; exact Real.arcsin_le_arcsin h1
    have hv_eq : rotAngle2D σ torusBaseE0 = v := by
      ext i; fin_cases i
      · simp [rotAngle2D, torusBaseE0, v, mkEuc2, σ, Real.cos_arcsin]
      · simp only [rotAngle2D, torusBaseE0, v, mkEuc2, σ, PiLp.toLp_apply, Matrix.cons_val_one,
          Matrix.cons_val_zero, mul_one, mul_zero, add_zero]
        exact Real.sin_arcsin (by linarith [hy.1]) (by linarith [hy.2])
    let p : attachingRegion := ⟨(boundaryS1ToD2 θ, ⟨mkEuc2 (8 * β) (8 * σ), mem_closedBall_zero_iff.mpr (by
      have hsq : ‖mkEuc2 (8 * β) (8 * σ)‖ ^ 2 ≤ 1 := by
        rw [ft03c2b_euc2_norm_sq]; simp only [mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hβ2 : β ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg β, abs_le.mpr hβ]
        have hσ2 : σ ^ 2 ≤ (1 / 12 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg σ]
        nlinarith
      nlinarith [norm_nonneg (mkEuc2 (8 * β) (8 * σ))])⟩), θ.2⟩
    have hbasis_eq : torusBasisAMap p = torusThickMap θ.1 (rotAngle2D β torusAntiE0) v := by
      unfold torusBasisAMap
      simp only [p, boundaryS1ToD2, mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show (1 / 8 : ℝ) * (8 * β) = β by ring, show (1 / 8 : ℝ) * (8 * σ) = σ by ring, hv_eq]
    have hmem_mod : torusThickMap θ.1 (rotAngle2D β torusAntiE0) v ∈ modelPuncturedTorus4D := by
      have hφn : ‖rotAngle2D β torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
      have hφ_neg : (rotAngle2D β torusAntiE0) 0 ≤ -(1 / 2 : ℝ) := by
        simp only [rotAngle2D, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hβ2 : β ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg β, abs_le.mpr hβ]
        linarith [Real.one_sub_sq_div_two_le_cos (x := β)]
      have hdist : (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖rotAngle2D β torusAntiE0 - torusBaseE0‖ ^ 2 := by
        have h1 := ft03c2b_torusDist_ge_of_neg_half hφ_neg
        nlinarith [sq_nonneg ‖θ.1 - torusBaseE0‖]
      exact ⟨((θ, ⟨_, mem_sphere_zero_iff_norm.mpr hφn⟩), ⟨v, mem_closedBall_zero_iff.mpr hvn.le⟩),
        ⟨hdist, trivial⟩, rfl⟩
    refine ⟨hModel_W hmem_mod, ?_⟩
    change S.torusMap j (torusThickMap θ.1 (rotAngle2D β torusAntiE0) v) ∉ range C.disc.core
    rw [← hbasis_eq, ← S.basisA_eq j p]
    exact disjoint_right.mp hC_disj_A (mem_range_self p)
  obtain ⟨η, hη0, hη_sub⟩ := hKA0_cpt.exists_thickening_subset_open hpre_o hKA0_sub
  let δ_A : ℝ := min (1 / 32) (η / 2)
  refine ⟨δ_A, ⟨lt_min (by norm_num) (half_pos hη0), (min_le_left _ _).trans_lt (by norm_num)⟩,
    fun θ φ v hθn hφn hφ0 hβ hv1 hv0 hvn hu => ?_⟩
  have hv0_le : v 0 ≤ √(1 - (v 1) ^ 2) := by
    have hsq : (v 0) ^ 2 ≤ 1 - (v 1) ^ 2 := by have := ft03c2b_euc2_norm_sq v; nlinarith [norm_nonneg v]
    rw [← Real.sqrt_sq hv0.le]; exact Real.sqrt_le_sqrt hsq
  let v_bdy : Euc2 := mkEuc2 (√(1 - (v 1) ^ 2)) (v 1)
  have hzb : torusThickMap θ φ v_bdy ∈ K_A0 := by
    refine ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθn⟩, ⟨torusUnitAngle φ, abs_le.mp hβ⟩),
      ⟨v 1, abs_le.mp hv1⟩), trivial, ?_⟩
    dsimp only; rw [rotAngle2D_torusUnitAngle hφn hφ0]
  have hdist_z : dist (torusThickMap θ φ v) (torusThickMap θ φ v_bdy) < η := by
    rw [dist_eq_norm]
    have hdiff : torusThickMap θ φ v - torusThickMap θ φ v_bdy =
        euc2ProdToEuc4 (((1 / 4 : ℝ) * (v 0 - √(1 - (v 1) ^ 2))) • θ, 0) := by
      ext i; fin_cases i <;> simp [torusThickMap, euc2ProdToEuc4, mkEuc4, v_bdy, mkEuc2] <;> ring
    rw [hdiff]
    have hnorm : ‖euc2ProdToEuc4 (((1 / 4 : ℝ) * (v 0 - √(1 - (v 1) ^ 2))) • θ, 0)‖ =
        (1 / 4 : ℝ) * (√(1 - (v 1) ^ 2) - v 0) := by
      have hsq : ‖euc2ProdToEuc4 (((1 / 4 : ℝ) * (v 0 - √(1 - (v 1) ^ 2))) • θ, 0)‖ ^ 2 =
          ((1 / 4 : ℝ) * (√(1 - (v 1) ^ 2) - v 0)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        have hθsq : (θ 0) ^ 2 + (θ 1) ^ 2 = 1 := by rw [← ft03c2b_euc2_norm_sq, hθn]; norm_num
        simp [euc2ProdToEuc4, mkEuc4]
        rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs]
        nlinarith [hθsq]
      nlinarith [norm_nonneg (euc2ProdToEuc4 (((1 / 4 : ℝ) * (v 0 - √(1 - (v 1) ^ 2))) • θ, 0)), hv0_le]
    rw [hnorm]; have : δ_A ≤ η / 2 := min_le_right _ _; linarith
  exact (hη_sub (Metric.mem_thickening_iff.mpr ⟨_, hzb, hdist_z⟩)).2

private lemma ft03c2b_exists_capB_clearance
    {K_obs K_S : Set M} {b_S : FramedDiskBoundary M K_S} (S : SmoothModelSurfaceStage4D b_S)
    (j : Fin S.toThickened.genus) {W : Set Euc4}
    (hW_o : IsOpen W) (hW_S : W ⊆ S.torusOpenDom j) (hModel_W : modelPuncturedTorus4D ⊆ W)
    {b_C : FramedDiskBoundary M K_obs} (C : SmoothCap4D b_C)
    (hC_disj_B : Disjoint (range C.disc.core) (range (S.toThickened.basisB j).map)) :
    ∃ δ_B ∈ Ioo (0 : ℝ) (1 / 16), ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → θ 0 < 1 →
      |torusUnitAngle θ| ≤ 1 / 16 → |v 1| ≤ 1 / 16 → v 0 < 0 → ‖v‖ ≤ 1 →
      v 0 - (-1 : ℝ) * (√(1 - (v 1) ^ 2) - 1) ≤ -(1 - 2 * δ_B) →
      S.torusMap j (torusThickMap θ φ v) ∉ range C.disc.core := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
  have : CompactSpace (Icc (-(1 / 16 : ℝ)) (1 / 16)) := isCompact_iff_compactSpace.mp isCompact_Icc
  let F := S.torusMap j
  have hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W := (S.contMDiffOn_torusMap j).mono hW_S
  let U_C : Set M := (range C.disc.core)ᶜ
  have hUC_o : IsOpen U_C := (isCompact_range C.disc.core.continuous).isClosed.isOpen_compl
  have hpre_o : IsOpen (W ∩ F ⁻¹' U_C) := hF_cd.continuousOn.isOpen_inter_preimage hW_o hUC_o
  let K_B0 : Set Euc4 := (fun p : (BoundaryS1 × Icc (-(1 / 16 : ℝ)) (1 / 16)) × Icc (-(1 / 16 : ℝ)) (1 / 16) =>
    torusThickMap (rotAngle2D p.1.2.1 torusAntiE0) p.1.1.1
      (mkEuc2 (-√(1 - p.2.1 ^ 2)) p.2.1)) '' Set.univ
  have hKB0_cpt : IsCompact K_B0 := isCompact_univ.image (ft03c2_contDiff_torusThickMap.continuous.comp
    (((contDiff_rotAngle2D.continuous.comp ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk continuous_const)).prodMk
      (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
      (ft03c2_mkEuc2_cd.continuous.comp
        ((((continuous_const.sub ((continuous_subtype_val.comp continuous_snd).pow 2)).sqrt).neg).prodMk
          (continuous_subtype_val.comp continuous_snd)))))
  have hKB0_sub : K_B0 ⊆ W ∩ F ⁻¹' U_C := by
    rintro _ ⟨⟨⟨φ, ⟨α, hα⟩⟩, ⟨y, hy⟩⟩, -, rfl⟩
    let v : Euc2 := mkEuc2 (-√(1 - y ^ 2)) y
    have hvn : ‖v‖ = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [ft03c2b_euc2_norm_sq]; simp only [v, mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]
        rw [Real.sq_sqrt (by rw [← sq_abs]; nlinarith [abs_nonneg y, abs_le.mpr hy])]; ring
      nlinarith [norm_nonneg v]
    let σ : ℝ := Real.arcsin (-y)
    have hσ_abs : |σ| ≤ 1 / 12 := by
      have hsin : Real.sin (1 / 12 : ℝ) ≥ 1 / 16 := by
        have := Real.sin_gt_sub_cube (x := (1 / 12 : ℝ)) (by norm_num); linarith
      have h1 : -y ≤ Real.sin (1 / 12) := by linarith [hy.1]
      have h2 : Real.sin (-(1 / 12)) ≤ -y := by rw [Real.sin_neg]; linarith [hy.2]
      rw [abs_le]; refine ⟨?_, ?_⟩
      · rw [← Real.arcsin_sin (by linarith [Real.pi_gt_three] : -(Real.pi / 2) ≤ -(1 / 12 : ℝ))
          (by linarith [Real.pi_gt_three])]; exact Real.arcsin_le_arcsin h2
      · rw [← Real.arcsin_sin (by linarith [Real.pi_gt_three] : -(Real.pi / 2) ≤ (1 / 12 : ℝ))
          (by linarith [Real.pi_gt_three])]; exact Real.arcsin_le_arcsin h1
    have hv_eq : rotAngle2D σ torusAntiE0 = v := by
      ext i; fin_cases i
      · simp [rotAngle2D, torusAntiE0, v, mkEuc2, σ, Real.cos_arcsin]
      · simp only [rotAngle2D, torusAntiE0, v, mkEuc2, σ, PiLp.toLp_apply, Matrix.cons_val_one,
          Matrix.cons_val_zero, mul_neg, mul_one, mul_zero, add_zero]
        rw [Real.sin_arcsin (by linarith [hy.2]) (by linarith [hy.1]), neg_neg]
        rfl
    let p : attachingRegion := ⟨(boundaryS1ToD2 φ, ⟨mkEuc2 (8 * α) (8 * σ), mem_closedBall_zero_iff.mpr (by
      have hsq : ‖mkEuc2 (8 * α) (8 * σ)‖ ^ 2 ≤ 1 := by
        rw [ft03c2b_euc2_norm_sq]; simp only [mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hα2 : α ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg α, abs_le.mpr hα]
        have hσ2 : σ ^ 2 ≤ (1 / 12 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg σ]
        nlinarith
      nlinarith [norm_nonneg (mkEuc2 (8 * α) (8 * σ))])⟩), φ.2⟩
    have hbasis_eq : torusBasisBMap p = torusThickMap (rotAngle2D α torusAntiE0) φ.1 v := by
      unfold torusBasisBMap
      simp only [p, boundaryS1ToD2, mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show (1 / 8 : ℝ) * (8 * α) = α by ring, show (1 / 8 : ℝ) * (8 * σ) = σ by ring, hv_eq]
    have hmem_mod : torusThickMap (rotAngle2D α torusAntiE0) φ.1 v ∈ modelPuncturedTorus4D := by
      have hθn : ‖rotAngle2D α torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
      have hθ_neg : (rotAngle2D α torusAntiE0) 0 ≤ -(1 / 2 : ℝ) := by
        simp only [rotAngle2D, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hα2 : α ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg α, abs_le.mpr hα]
        linarith [Real.one_sub_sq_div_two_le_cos (x := α)]
      have hdist : (1 / 16 : ℝ) ≤ ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
        have h1 := ft03c2b_torusDist_ge_of_neg_half hθ_neg
        nlinarith [sq_nonneg ‖φ.1 - torusBaseE0‖]
      exact ⟨((⟨_, mem_sphere_zero_iff_norm.mpr hθn⟩, φ), ⟨v, mem_closedBall_zero_iff.mpr hvn.le⟩),
        ⟨hdist, trivial⟩, rfl⟩
    refine ⟨hModel_W hmem_mod, ?_⟩
    change S.torusMap j (torusThickMap (rotAngle2D α torusAntiE0) φ.1 v) ∉ range C.disc.core
    rw [← hbasis_eq, ← S.basisB_eq j p]
    exact disjoint_right.mp hC_disj_B (mem_range_self p)
  obtain ⟨η, hη0, hη_sub⟩ := hKB0_cpt.exists_thickening_subset_open hpre_o hKB0_sub
  let δ_B : ℝ := min (1 / 32) (η / 2)
  refine ⟨δ_B, ⟨lt_min (by norm_num) (half_pos hη0), (min_le_left _ _).trans_lt (by norm_num)⟩,
    fun θ φ v hθn hφn hθ0 hα hv1 hv0 hvn hu => ?_⟩
  have hv0_ge : -√(1 - (v 1) ^ 2) ≤ v 0 := by
    have hsq : (-v 0) ^ 2 ≤ 1 - (v 1) ^ 2 := by have := ft03c2b_euc2_norm_sq v; nlinarith [norm_nonneg v]
    have := Real.sqrt_le_sqrt hsq; rw [Real.sqrt_sq (by linarith : 0 ≤ -v 0)] at this; linarith
  let v_bdy : Euc2 := mkEuc2 (-√(1 - (v 1) ^ 2)) (v 1)
  have hzb : torusThickMap θ φ v_bdy ∈ K_B0 := by
    refine ⟨((⟨φ, mem_sphere_zero_iff_norm.mpr hφn⟩, ⟨torusUnitAngle θ, abs_le.mp hα⟩),
      ⟨v 1, abs_le.mp hv1⟩), trivial, ?_⟩
    dsimp only; rw [rotAngle2D_torusUnitAngle hθn hθ0]
  have hdist_z : dist (torusThickMap θ φ v) (torusThickMap θ φ v_bdy) < η := by
    rw [dist_eq_norm]
    have hdiff : torusThickMap θ φ v - torusThickMap θ φ v_bdy =
        euc2ProdToEuc4 (((1 / 4 : ℝ) * (v 0 + √(1 - (v 1) ^ 2))) • θ, 0) := by
      ext i; fin_cases i <;> simp [torusThickMap, euc2ProdToEuc4, mkEuc4, v_bdy, mkEuc2] <;> ring
    rw [hdiff]
    have hnorm : ‖euc2ProdToEuc4 (((1 / 4 : ℝ) * (v 0 + √(1 - (v 1) ^ 2))) • θ, 0)‖ =
        (1 / 4 : ℝ) * (v 0 + √(1 - (v 1) ^ 2)) := by
      have hsq : ‖euc2ProdToEuc4 (((1 / 4 : ℝ) * (v 0 + √(1 - (v 1) ^ 2))) • θ, 0)‖ ^ 2 =
          ((1 / 4 : ℝ) * (v 0 + √(1 - (v 1) ^ 2))) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        have hθsq : (θ 0) ^ 2 + (θ 1) ^ 2 = 1 := by rw [← ft03c2b_euc2_norm_sq, hθn]; norm_num
        simp [euc2ProdToEuc4, mkEuc4]
        rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs]
        nlinarith [hθsq]
      nlinarith [norm_nonneg (euc2ProdToEuc4 (((1 / 4 : ℝ) * (v 0 + √(1 - (v 1) ^ 2))) • θ, 0)), hv0_ge]
    rw [hnorm]; have : δ_B ≤ η / 2 := min_le_right _ _; linarith
  exact (hη_sub (Metric.mem_thickening_iff.mpr ⟨_, hzb, hdist_z⟩)).2

private lemma ft03c2b_exists_boxAB_clearance
    {W : Set Euc4} {F : Euc4 → M} (hW_o : IsOpen W) (hModel_W : modelPuncturedTorus4D ⊆ W)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W)
    {K_obs : Set M} {b_C : FramedDiskBoundary M K_obs} (C_A : SmoothCap4D b_C)
    (hCA_disj_axis : ∀ x : ℝ, |x| ≤ 1 →
      F (torusThickMap torusAntiE0 torusAntiE0 (mkEuc2 x 0)) ∉ range C_A.disc.core) :
    ∃ w_B ∈ Ioo (0 : ℝ) (1 / 32), ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → θ 0 < 1 → φ 0 < 1 →
      |torusUnitAngle θ| ≤ w_B → |torusUnitAngle φ| ≤ w_B → |v 1| ≤ w_B → ‖v‖ ≤ 1 →
      F (torusThickMap θ φ v) ∉ range C_A.disc.core := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace (Icc (-1 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let K_ax : Set Euc4 := (fun x : Icc (-1 : ℝ) 1 =>
    torusThickMap torusAntiE0 torusAntiE0 (mkEuc2 x.1 0)) '' Set.univ
  have hKax_cpt : IsCompact K_ax := isCompact_univ.image
    (ft03c2_contDiff_torusThickMap.continuous.comp ((continuous_const.prodMk continuous_const).prodMk
      (ft03c2_mkEuc2_cd.continuous.comp (continuous_subtype_val.prodMk continuous_const))))
  let U_CA : Set M := (range C_A.disc.core)ᶜ
  have hUCA_o : IsOpen U_CA := (isCompact_range C_A.disc.core.continuous).isClosed.isOpen_compl
  have hpre_o : IsOpen (W ∩ F ⁻¹' U_CA) := hF_cd.continuousOn.isOpen_inter_preimage hW_o hUCA_o
  have hKax_sub : K_ax ⊆ W ∩ F ⁻¹' U_CA := by
    rintro _ ⟨⟨x, hx⟩, -, rfl⟩
    have hvn : ‖mkEuc2 x 0‖ ≤ 1 := by
      have hsq : ‖mkEuc2 x 0‖ ^ 2 ≤ 1 := by
        rw [ft03c2b_euc2_norm_sq]; simp only [mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_pow two_ne_zero, add_zero]; rw [← sq_abs x]; nlinarith [abs_nonneg x, abs_le.mpr hx]
      nlinarith [norm_nonneg (mkEuc2 x 0)]
    have hdist : (1 / 16 : ℝ) ≤ ‖torusAntiE0 - torusBaseE0‖ ^ 2 + ‖torusAntiE0 - torusBaseE0‖ ^ 2 := by
      have h1 := ft03c2b_torusDist_ge_of_neg_half (show torusAntiE0 0 ≤ -(1 / 2 : ℝ) by simp [torusAntiE0]; norm_num)
      nlinarith
    exact ⟨hModel_W ⟨((⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr ft03c2_norm_torusAntiE0⟩,
        ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr ft03c2_norm_torusAntiE0⟩),
      ⟨mkEuc2 x 0, mem_closedBall_zero_iff.mpr hvn⟩), ⟨hdist, trivial⟩, rfl⟩,
      hCA_disj_axis x (abs_le.mpr hx)⟩
  obtain ⟨η, hη0, hη_sub⟩ := hKax_cpt.exists_thickening_subset_open hpre_o hKax_sub
  let w_B : ℝ := min (1 / 64) (η / 4)
  refine ⟨w_B, ⟨lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num)⟩,
    fun θ φ v hθn hφn hθ0 hφ0 hα hβ hv1 hvn => ?_⟩
  have hv0_abs : |v 0| ≤ 1 := (ft03c2_abs_le_norm v 0).trans hvn
  have hzx : torusThickMap torusAntiE0 torusAntiE0 (mkEuc2 (v 0) 0) ∈ K_ax :=
    ⟨⟨v 0, abs_le.mp hv0_abs⟩, trivial, rfl⟩
  have hrot_norm : ∀ u : Euc2, ‖u‖ = 1 → u 0 < 1 → ‖u - torusAntiE0‖ ≤ |torusUnitAngle u| := fun u hun hu0 => by
    have hsq : ‖u - torusAntiE0‖ ^ 2 ≤ (torusUnitAngle u) ^ 2 := by
      have hu_eq : u = rotAngle2D (torusUnitAngle u) torusAntiE0 := (rotAngle2D_torusUnitAngle hun hu0).symm
      conv_lhs => rw [hu_eq]
      rw [ft03c2b_euc2_norm_sq]
      simp only [PiLp.sub_apply, rotAngle2D, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hcs := Real.sin_sq_add_cos_sq (torusUnitAngle u)
      have hcos := Real.one_sub_sq_div_two_le_cos (x := torusUnitAngle u)
      nlinarith
    rw [← sq_abs (torusUnitAngle u)] at hsq
    nlinarith [norm_nonneg (u - torusAntiE0), abs_nonneg (torusUnitAngle u)]
  have hdist_z : dist (torusThickMap θ φ v) (torusThickMap torusAntiE0 torusAntiE0 (mkEuc2 (v 0) 0)) < η := by
    rw [dist_eq_norm]
    let d1 : Euc2 := (1 + (1 / 4 : ℝ) * v 0) • (θ - torusAntiE0)
    let d2 : Euc2 := (φ - torusAntiE0) + ((1 / 4 : ℝ) * v 1) • φ
    have hdiff : torusThickMap θ φ v - torusThickMap torusAntiE0 torusAntiE0 (mkEuc2 (v 0) 0) =
        euc2ProdToEuc4 (d1, d2) := by
      ext i; fin_cases i <;> simp [d1, d2, torusThickMap, euc2ProdToEuc4, mkEuc4, mkEuc2] <;> ring
    have h1 : ‖euc2ProdToEuc4 (d1, d2)‖ ≤ ‖d1‖ + ‖d2‖ := by
      have hsq : ‖euc2ProdToEuc4 (d1, d2)‖ ^ 2 = ‖d1‖ ^ 2 + ‖d2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, ft03c2b_euc2_norm_sq, ft03c2b_euc2_norm_sq]
        simp [euc2ProdToEuc4, mkEuc4]; ring
      nlinarith [norm_nonneg (euc2ProdToEuc4 (d1, d2)), norm_nonneg d1, norm_nonneg d2]
    have h2 : ‖d1‖ ≤ (5 / 4 : ℝ) * w_B := by
      dsimp [d1]; rw [norm_smul, Real.norm_of_nonneg (by linarith [(abs_le.mp hv0_abs).1])]
      have := hrot_norm θ hθn hθ0
      nlinarith [(abs_le.mp hv0_abs).2, norm_nonneg (θ - torusAntiE0)]
    have h3 : ‖d2‖ ≤ w_B + (1 / 4 : ℝ) * w_B := by
      dsimp [d2]
      calc ‖(φ - torusAntiE0) + ((1 / 4 : ℝ) * v 1) • φ‖
          ≤ ‖φ - torusAntiE0‖ + ‖((1 / 4 : ℝ) * v 1) • φ‖ := norm_add_le _ _
        _ ≤ w_B + (1 / 4 : ℝ) * w_B := by
            have h4 := hrot_norm φ hφn hφ0
            rw [norm_smul, hφn, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
            linarith
    rw [hdiff]; have hwB_le : w_B ≤ η / 4 := min_le_right _ _; linarith
  exact (hη_sub (Metric.mem_thickening_iff.mpr ⟨_, hzx, hdist_z⟩)).2

set_option maxHeartbeats 600000 in
/-- **Combined `A` & `B` Radial-Slab Clearing (`p1bStep3_torus_clear_AB_slabs`)**:
Given a generic cap `C : SmoothCap4D b_C` avoiding `range (S.toThickened.basisA j).map ∪ range (S.toThickened.basisB j).map`,
constructs an ambient diffeomorphism `Φ` supported strictly inside `S.torusMap j '' modelPuncturedTorus4DInt`
so that `C' = C.mapDiffeoRel Φ` avoids BOTH 3D radial slabs:
- `A_slab(w₀)`: `{|torusUnitAngle φ| ≤ w₀, |v 1| ≤ w₀, 0 ≤ v 0, ‖v‖ ≤ 1}`,
- `B_slab(w₀)`: `{|torusUnitAngle θ| ≤ w₀, |v 1| ≤ w₀, v 0 ≤ 0, ‖v‖ ≤ 1}`,
while preserving `P1BStep2GenericCap`, exact `discSelfInterSignSum`, and exact collar germ! -/
theorem p1bStep3_torus_clear_AB_slabs
    (orient : SmoothOrientation4D M) {K_obs K_S : Set M}
    {b_S : FramedDiskBoundary M K_S} (S : SmoothModelSurfaceStage4D b_S)
    (j : Fin S.toThickened.genus)
    {W : Set Euc4} {inv : M → Euc4}
    (hW_o : IsOpen W) (hW_tor : W ⊆ torusThickOpenDom) (hW_S : W ⊆ S.torusOpenDom j)
    (hModel_W : modelPuncturedTorus4D ⊆ W)
    (hFW_o : IsOpen (S.torusMap j '' W))
    (hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (S.torusMap j '' W))
    (hleft : ∀ z ∈ W, inv (S.torusMap j z) = z)
    (hright : ∀ y ∈ S.torusMap j '' W, S.torusMap j (inv y) = y)
    {b_C : FramedDiskBoundary M K_obs} (C : SmoothCap4D b_C)
    (hGen : P1BStep2GenericCap orient C)
    (hTint_obs : Disjoint (S.torusMap j '' modelPuncturedTorus4DInt) K_obs)
    (hTint_bdy : Disjoint (S.torusMap j '' modelPuncturedTorus4DInt) (range b_C.map))
    (hC_disj_A : Disjoint (range C.disc.core) (range (S.toThickened.basisA j).map))
    (hC_disj_B : Disjoint (range C.disc.core) (range (S.toThickened.basisB j).map)) :
    ∃ (K_supp : Set M) (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b_C) (w₀ : ℝ),
      0 < w₀ ∧ w₀ < 1 / 16 ∧
      IsCompact K_supp ∧ K_supp ⊆ S.torusMap j '' modelPuncturedTorus4DInt ∧
      (∀ x ∉ K_supp, Φ x = x) ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      P1BStep2GenericCap orient C' ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Disjoint (range C'.disc.core) (S.torusMap j '' {z : Euc4 | ∃ θ φ v : Euc2,
        ‖θ‖ = 1 ∧ ‖φ‖ = 1 ∧ φ 0 < 1 ∧ |torusUnitAngle φ| ≤ w₀ ∧ |v 1| ≤ w₀ ∧
        0 ≤ v 0 ∧ ‖v‖ ≤ 1 ∧ z = torusThickMap θ φ v}) ∧
      Disjoint (range C'.disc.core) (S.torusMap j '' {z : Euc4 | ∃ θ φ v : Euc2,
        ‖θ‖ = 1 ∧ ‖φ‖ = 1 ∧ θ 0 < 1 ∧ |torusUnitAngle θ| ≤ w₀ ∧ |v 1| ≤ w₀ ∧
        v 0 ≤ 0 ∧ ‖v‖ ≤ 1 ∧ z = torusThickMap θ φ v}) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
  have hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (S.torusMap j) W :=
    (S.contMDiffOn_torusMap j).mono hW_S
  let F := S.torusMap j
  let Ω_int : Set M := F '' modelPuncturedTorus4DInt
  have hΩint_o : IsOpen Ω_int := by
    have hsub : modelPuncturedTorus4DInt ⊆ W := by
      rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨h1, _⟩, rfl⟩
      have h1' : (1 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := h1
      exact hModel_W ⟨((θ, φ), v), ⟨le_of_lt h1', trivial⟩, rfl⟩
    have heq : Ω_int = (F '' W) ∩ inv ⁻¹' modelPuncturedTorus4DInt := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hsub hz, rfl⟩, by rw [mem_preimage, hleft z (hsub hz)]; exact hz⟩
      · rintro ⟨hyW, hyI⟩; exact ⟨inv y, hyI, hright y hyW⟩
    rw [heq]
    exact hinv_cd.continuousOn.isOpen_inter_preimage hFW_o isOpen_modelPuncturedTorus4DInt_A3
  -- Step 1: Compactness gives `δ_A, δ_B ∈ (0, 1/16)` so `C` avoids `Cap_A` and `Cap_B`!
  obtain ⟨δ_A, ⟨hδA0, hδA16⟩, hCapA⟩ := ft03c2b_exists_capA_clearance S j hW_o hW_S hModel_W C hC_disj_A
  obtain ⟨δ_B, ⟨hδB0, hδB16⟩, hCapB⟩ := ft03c2b_exists_capB_clearance S j hW_o hW_S hModel_W C hC_disj_B
  let δ : ℝ := min δ_A δ_B
  have hδ0 : 0 < δ := lt_min hδA0 hδB0
  have hδ16 : δ < 1 / 16 := (min_le_left _ _).trans_lt hδA16
  have hδ_le_A : δ ≤ δ_A := min_le_left _ _
  have hδ_le_B : δ ≤ δ_B := min_le_right _ _
  have hModInt_W : modelPuncturedTorus4DInt ⊆ W := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨h1, _⟩, rfl⟩
    have h1' : (1 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := h1
    exact hModel_W ⟨((θ, φ), v), ⟨le_of_lt h1', trivial⟩, rfl⟩
  -- Helper to apply any `Φ` with compact support `K_s ⊆ Ω_int`:
  have hApplyCpt : ∀ (C₀ : SmoothCap4D b_C) (K_s : Set M) (Φ : SmoothDiffeo4D M),
      IsCompact K_s → K_s ⊆ Ω_int → (∀ x ∉ K_s, Φ x = x) → P1BStep2GenericCap orient C₀ →
      ∃ C₁ : SmoothCap4D b_C,
        range C₁.disc.framing = Φ '' range C₀.disc.framing ∧
        range C₁.disc.core = Φ '' range C₀.disc.core ∧
        (∀ u : Euc2, discCoreMap4D C₁.disc u = Φ (discCoreMap4D C₀.disc u)) ∧
        P1BStep2GenericCap orient C₁ ∧
        discSelfInterSignSum orient C₁.disc = discSelfInterSignSum orient C₀.disc ∧
        ((C₁.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C₀.disc.extMap ∘ complexTwoToEuc4CLE_A8)) := by
    intro C₀ K_s Φ hKs_cpt hKs_sub hΦ_out hG₀
    have hK : Disjoint (Φ '' range C₀.disc.framing) K_obs := by
      rw [disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hKo
      by_cases hyK : y ∈ K_s
      · have hΦK : Φ y ∈ K_s := by
          by_contra hnot; exact hnot ((Φ.injective (hΦ_out _ hnot)).symm ▸ hyK)
        exact disjoint_left.mp hTint_obs (hKs_sub hΦK) hKo
      · rw [hΦ_out y hyK] at hKo; exact disjoint_left.mp C₀.disc.disjoint_K hy hKo
    have hO_bdy : range b_C.map ⊆ K_sᶜ := disjoint_right.mp (hTint_bdy.mono_left hKs_sub)
    obtain ⟨hG₁, hsi₁, hgm₁⟩ := p1bStep3_mapDiffeoRel_preserves_generic_and_signSum orient C₀ Φ
      hKs_cpt.isClosed.isOpen_compl hO_bdy hΦ_out hK hG₀
    let hfix : ∀ p : attachingRegion, Φ (b_C.map p) = b_C.map p := fun p => hΦ_out _ (hO_bdy (mem_range_self p))
    let C₁ := C₀.mapDiffeoRel Φ hK hfix
    exact ⟨C₁, by change range (Φ ∘ C₀.disc.framing) = _; exact Set.range_comp _ _,
      by change range (Φ ∘ C₀.disc.core) = _; exact Set.range_comp _ _, fun _ => rfl, hG₁, hsi₁, hgm₁⟩
  -- Step 2: Compact boundary caps `K_capA, K_capB` disjoint from `C`, then clear 1D axis `Seg_AB` keeping `K_capA ∪ K_capB` disjoint!
  have : CompactSpace (Icc (-(1 / 16 : ℝ)) (1 / 16)) := isCompact_iff_compactSpace.mp isCompact_Icc
  have : CompactSpace (Icc (1 - 2 * δ) (1 : ℝ)) := isCompact_iff_compactSpace.mp isCompact_Icc
  have : CompactSpace (Icc (-1 : ℝ) (-1 + 2 * δ)) := isCompact_iff_compactSpace.mp isCompact_Icc
  let Z_capA : Set Euc4 := (fun p : (BoundaryS1 × Icc (-(1 / 16 : ℝ)) (1 / 16)) ×
      (Icc (-(1 / 16 : ℝ)) (1 / 16) × Icc (1 - 2 * δ) (1 : ℝ)) =>
    torusThickMap p.1.1.1 (rotAngle2D p.1.2.1 torusAntiE0)
      (mkEuc2 (p.2.2.1 + (√(1 - p.2.1.1 ^ 2) - 1)) p.2.1.1)) '' Set.univ
  let Z_capB : Set Euc4 := (fun p : (BoundaryS1 × Icc (-(1 / 16 : ℝ)) (1 / 16)) ×
      (Icc (-(1 / 16 : ℝ)) (1 / 16) × Icc (-1 : ℝ) (-1 + 2 * δ)) =>
    torusThickMap (rotAngle2D p.1.2.1 torusAntiE0) p.1.1.1
      (mkEuc2 (p.2.2.1 + (-1 : ℝ) * (√(1 - p.2.1.1 ^ 2) - 1)) p.2.1.1)) '' Set.univ
  have hZcapA_cpt : IsCompact Z_capA := isCompact_univ.image (ft03c2_contDiff_torusThickMap.continuous.comp
    (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
      (contDiff_rotAngle2D.continuous.comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk continuous_const))).prodMk
      (ft03c2_mkEuc2_cd.continuous.comp
        (((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).add
          (((continuous_const.sub ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).pow 2)).sqrt).sub
            continuous_const)).prodMk
          (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))))))
  have hZcapB_cpt : IsCompact Z_capB := isCompact_univ.image (ft03c2_contDiff_torusThickMap.continuous.comp
    (((contDiff_rotAngle2D.continuous.comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk continuous_const)).prodMk
      (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
      (ft03c2_mkEuc2_cd.continuous.comp
        (((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).add
          (continuous_const.mul
            (((continuous_const.sub ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).pow 2)).sqrt).sub
              continuous_const))).prodMk
          (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))))))
  have hZcapA_sub : Z_capA ⊆ W ∧ Disjoint (range C.disc.core) (F '' Z_capA) := by
    have h1 : ∀ z ∈ Z_capA, z ∈ W ∧ F z ∉ range C.disc.core := by
      rintro _ ⟨⟨⟨θ, ⟨β, hβ⟩⟩, ⟨⟨y, hy⟩, ⟨u, hu⟩⟩⟩, -, rfl⟩
      have hθn : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
      have hφn : ‖rotAngle2D β torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
      have hβ_abs : |β| ≤ 1 / 16 := abs_le.mpr hβ
      have hφ_ang : torusUnitAngle (rotAngle2D β torusAntiE0) = β :=
        torusUnitAngle_rotAngle2D (by linarith [Real.pi_gt_three])
      have hφ0 : (rotAngle2D β torusAntiE0) 0 < 1 := by
        simp only [rotAngle2D, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hβ2 : β ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg β]
        linarith [Real.one_sub_sq_div_two_le_cos (x := β)]
      have hrt := ft03c2b_sqrt_one_sub_sq_bounds ((abs_le.mpr hy).trans (by norm_num))
      let v : Euc2 := mkEuc2 (u + (√(1 - y ^ 2) - 1)) y
      have hv0 : v 0 = u + (√(1 - y ^ 2) - 1) := by simp [v, mkEuc2]
      have hv1 : v 1 = y := by simp [v, mkEuc2]
      have hv0_pos : 0 < v 0 := by rw [hv0]; linarith [hu.1, hrt.1]
      have hv0_le : v 0 ≤ √(1 - y ^ 2) := by rw [hv0]; linarith [hu.2]
      have hy2 : y ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg y, abs_le.mpr hy]
      have hvn : ‖v‖ ≤ 1 := by
        have hsq : ‖v‖ ^ 2 ≤ 1 := by
          rw [ft03c2b_euc2_norm_sq, hv1]
          have h2 : (v 0) ^ 2 ≤ (√(1 - y ^ 2)) ^ 2 := by nlinarith
          rw [Real.sq_sqrt (by linarith)] at h2; linarith
        nlinarith [norm_nonneg v]
      have hφ_neg : (rotAngle2D β torusAntiE0) 0 ≤ -(1 / 2 : ℝ) :=
        ft03c2_theta0_le_neg_half hφn hφ0 (by rw [hφ_ang]; exact hβ_abs.trans (by norm_num))
      have hdist : (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖rotAngle2D β torusAntiE0 - torusBaseE0‖ ^ 2 := by
        have h2 := ft03c2b_torusDist_ge_of_neg_half hφ_neg
        nlinarith [sq_nonneg ‖θ.1 - torusBaseE0‖]
      refine ⟨hModel_W ⟨((θ, ⟨_, mem_sphere_zero_iff_norm.mpr hφn⟩), ⟨v, mem_closedBall_zero_iff.mpr hvn⟩),
          ⟨hdist, trivial⟩, rfl⟩,
        hCapA θ.1 (rotAngle2D β torusAntiE0) v hθn hφn hφ0 (by rwa [hφ_ang])
          (by rw [hv1]; exact abs_le.mpr hy) hv0_pos hvn (by rw [hv0, hv1]; linarith [hu.1])⟩
    exact ⟨fun z hz => (h1 z hz).1, disjoint_right.mpr fun _ ⟨z, hz, hEq⟩ => hEq ▸ (h1 z hz).2⟩
  have hZcapB_sub : Z_capB ⊆ W ∧ Disjoint (range C.disc.core) (F '' Z_capB) := by
    have h1 : ∀ z ∈ Z_capB, z ∈ W ∧ F z ∉ range C.disc.core := by
      rintro _ ⟨⟨⟨φ, ⟨α, hα⟩⟩, ⟨⟨y, hy⟩, ⟨u, hu⟩⟩⟩, -, rfl⟩
      have hφn : ‖φ.1‖ = 1 := mem_sphere_zero_iff_norm.mp φ.2
      have hθn : ‖rotAngle2D α torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
      have hα_abs : |α| ≤ 1 / 16 := abs_le.mpr hα
      have hθ_ang : torusUnitAngle (rotAngle2D α torusAntiE0) = α :=
        torusUnitAngle_rotAngle2D (by linarith [Real.pi_gt_three])
      have hθ0 : (rotAngle2D α torusAntiE0) 0 < 1 := by
        simp only [rotAngle2D, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hα2 : α ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg α]
        linarith [Real.one_sub_sq_div_two_le_cos (x := α)]
      have hrt := ft03c2b_sqrt_one_sub_sq_bounds ((abs_le.mpr hy).trans (by norm_num))
      let v : Euc2 := mkEuc2 (u + (-1 : ℝ) * (√(1 - y ^ 2) - 1)) y
      have hv0 : v 0 = u + (-1 : ℝ) * (√(1 - y ^ 2) - 1) := by simp [v, mkEuc2]
      have hv1 : v 1 = y := by simp [v, mkEuc2]
      have hv0_neg : v 0 < 0 := by rw [hv0]; linarith [hu.2, hrt.1]
      have hv0_ge : -√(1 - y ^ 2) ≤ v 0 := by rw [hv0]; linarith [hu.1]
      have hy2 : y ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg y, abs_le.mpr hy]
      have hvn : ‖v‖ ≤ 1 := by
        have hsq : ‖v‖ ^ 2 ≤ 1 := by
          rw [ft03c2b_euc2_norm_sq, hv1]
          have h2 : (v 0) ^ 2 ≤ (√(1 - y ^ 2)) ^ 2 := by nlinarith
          rw [Real.sq_sqrt (by linarith)] at h2; linarith
        nlinarith [norm_nonneg v]
      have hθ_neg : (rotAngle2D α torusAntiE0) 0 ≤ -(1 / 2 : ℝ) :=
        ft03c2_theta0_le_neg_half hθn hθ0 (by rw [hθ_ang]; exact hα_abs.trans (by norm_num))
      have hdist : (1 / 16 : ℝ) ≤ ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
        have h2 := ft03c2b_torusDist_ge_of_neg_half hθ_neg
        nlinarith [sq_nonneg ‖φ.1 - torusBaseE0‖]
      refine ⟨hModel_W ⟨((⟨_, mem_sphere_zero_iff_norm.mpr hθn⟩, φ), ⟨v, mem_closedBall_zero_iff.mpr hvn⟩),
          ⟨hdist, trivial⟩, rfl⟩,
        hCapB (rotAngle2D α torusAntiE0) φ.1 v hθn hφn hθ0 (by rwa [hθ_ang])
          (by rw [hv1]; exact abs_le.mpr hy) hv0_neg hvn (by rw [hv0, hv1]; linarith [hu.2])⟩
    exact ⟨fun z hz => (h1 z hz).1, disjoint_right.mpr fun _ ⟨z, hz, hEq⟩ => hEq ▸ (h1 z hz).2⟩
  let K_capA : Set M := F '' Z_capA
  let K_capB : Set M := F '' Z_capB
  have hKcapA_cpt : IsCompact K_capA := hZcapA_cpt.image_of_continuousOn (hF_cd.continuousOn.mono hZcapA_sub.1)
  have hKcapB_cpt : IsCompact K_capB := hZcapB_cpt.image_of_continuousOn (hF_cd.continuousOn.mono hZcapB_sub.1)
  -- Membership helpers for `Z_capA` and `Z_capB`:
  have hmem_ZcapA : ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → φ 0 < 1 →
      |torusUnitAngle φ| ≤ 1 / 16 → |v 1| ≤ 1 / 16 → 0 < v 0 → ‖v‖ ≤ 1 →
      1 - 2 * δ ≤ v 0 - (√(1 - (v 1) ^ 2) - 1) → torusThickMap θ φ v ∈ Z_capA :=
    fun θ φ v hθn hφn hφ0 hβ hv1 hv0 hvn hu => by
      have hv0_le : v 0 ≤ √(1 - (v 1) ^ 2) := by
        have hsq : (v 0) ^ 2 ≤ 1 - (v 1) ^ 2 := by have := ft03c2b_euc2_norm_sq v; nlinarith [norm_nonneg v]
        rw [← Real.sqrt_sq hv0.le]; exact Real.sqrt_le_sqrt hsq
      refine ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθn⟩, ⟨torusUnitAngle φ, abs_le.mp hβ⟩),
        (⟨v 1, abs_le.mp hv1⟩, ⟨v 0 - (√(1 - (v 1) ^ 2) - 1), ⟨hu, by linarith⟩⟩)), trivial, ?_⟩
      dsimp only; rw [rotAngle2D_torusUnitAngle hφn hφ0]
      congr 1; ext i; fin_cases i <;> simp [mkEuc2]
  have hmem_ZcapB : ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → θ 0 < 1 →
      |torusUnitAngle θ| ≤ 1 / 16 → |v 1| ≤ 1 / 16 → v 0 < 0 → ‖v‖ ≤ 1 →
      v 0 - (-1 : ℝ) * (√(1 - (v 1) ^ 2) - 1) ≤ -(1 - 2 * δ) → torusThickMap θ φ v ∈ Z_capB :=
    fun θ φ v hθn hφn hθ0 hα hv1 hv0 hvn hu => by
      have hv0_ge : -√(1 - (v 1) ^ 2) ≤ v 0 := by
        have hsq : (-v 0) ^ 2 ≤ 1 - (v 1) ^ 2 := by have := ft03c2b_euc2_norm_sq v; nlinarith [norm_nonneg v]
        have := Real.sqrt_le_sqrt hsq; rw [Real.sqrt_sq (by linarith : 0 ≤ -v 0)] at this; linarith
      refine ⟨((⟨φ, mem_sphere_zero_iff_norm.mpr hφn⟩, ⟨torusUnitAngle θ, abs_le.mp hα⟩),
        (⟨v 1, abs_le.mp hv1⟩, ⟨v 0 - (-1 : ℝ) * (√(1 - (v 1) ^ 2) - 1), ⟨by linarith, by linarith⟩⟩)), trivial, ?_⟩
      dsimp only; rw [rotAngle2D_torusUnitAngle hθn hθ0]
      congr 1; ext i; fin_cases i <;> simp [mkEuc2]
  -- Smooth 1D axis curve `γ_seg` on `Ioo (-δ/4) (1 + δ/4)` covering `v₀ ∈ [-1 + δ, 1 - δ]`:
  let segX : ℝ → ℝ := fun t => (-1 + δ) + t * (2 - 2 * δ)
  let segZ : ℝ → Euc4 := fun t => torusThickMap torusAntiE0 torusAntiE0 (mkEuc2 (segX t) 0)
  let γ_seg : Fin 1 → ℝ → M := fun _ t => F (segZ t)
  let U_seg : Fin 1 → Set ℝ := fun _ => Ioo (-(δ / 4)) (1 + δ / 4)
  have hSeg_int : ∀ t ∈ Ioo (-(δ / 4)) (1 + δ / 4), segZ t ∈ modelPuncturedTorus4DInt := by
    intro t ht
    have hx_abs : |segX t| < 1 := by
      dsimp [segX]; rw [abs_lt]; constructor <;> nlinarith [ht.1, ht.2]
    have hvn : ‖mkEuc2 (segX t) 0‖ < 1 := by
      have hsq : ‖mkEuc2 (segX t) 0‖ ^ 2 < 1 := by
        rw [ft03c2b_euc2_norm_sq]; simp only [mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_pow two_ne_zero, add_zero]
        rw [← sq_abs (segX t)]; nlinarith [abs_nonneg (segX t)]
      nlinarith [norm_nonneg (mkEuc2 (segX t) 0)]
    have hdist : (1 / 16 : ℝ) < ‖torusAntiE0 - torusBaseE0‖ ^ 2 + ‖torusAntiE0 - torusBaseE0‖ ^ 2 := by
      have h1 := ft03c2b_torusDist_ge_of_neg_half (show torusAntiE0 0 ≤ -(1 / 2 : ℝ) by simp [torusAntiE0]; norm_num)
      nlinarith
    exact ⟨((⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr ft03c2_norm_torusAntiE0⟩,
        ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr ft03c2_norm_torusAntiE0⟩),
      ⟨mkEuc2 (segX t) 0, mem_closedBall_zero_iff.mpr hvn.le⟩), ⟨hdist, mem_ball_zero_iff.mpr hvn⟩, rfl⟩
  have hγ_sm : ∀ i : Fin 1, ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ (γ_seg i) (U_seg i) := fun _ => by
    have hsegZ_cd : ContDiff ℝ ∞ segZ :=
      ft03c2_contDiff_torusThickMap.comp ((contDiff_const.prodMk contDiff_const).prodMk
        (ft03c2_mkEuc2_cd.comp ((contDiff_const.add (contDiff_id.mul contDiff_const)).prodMk contDiff_const)))
    exact hF_cd.comp hsegZ_cd.contMDiff.contMDiffOn fun t ht => hModInt_W (hSeg_int t ht)
  obtain ⟨K_seg, Φ_seg, C_seg, hKseg_cpt, hKseg_sub, hΦseg_out, hFr_seg, _, hCo_seg, hCopt_seg, hG_seg, hsi_seg, hgm_seg, hD_seg⟩ :=
    p1bStep3_avoid_smooth1DCurves_keeping_compact orient C hGen hΩint_o hTint_obs hTint_bdy
      (hKcapA_cpt.union hKcapB_cpt) (disjoint_union_right.mpr ⟨hZcapA_sub.2, hZcapB_sub.2⟩)
      (fun _ => isOpen_Ioo) (fun _ _ ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      hγ_sm (fun _ _ ⟨t, ht, hEq⟩ => hEq ▸ ⟨segZ t, hSeg_int t ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩)
  have hCseg_disj_A : Disjoint (range C_seg.disc.core) K_capA :=
    hD_seg.mono_right (subset_union_left.trans subset_union_left)
  have hCseg_disj_B : Disjoint (range C_seg.disc.core) K_capB :=
    hD_seg.mono_right (subset_union_right.trans subset_union_left)
  have hCseg_disj_axis : ∀ x : ℝ, |x| ≤ 1 →
      F (torusThickMap torusAntiE0 torusAntiE0 (mkEuc2 x 0)) ∉ range C_seg.disc.core := fun x hx => by
    have h_ang0 : torusUnitAngle torusAntiE0 = 0 := by
      have := torusUnitAngle_rotAngle2D (by rw [abs_zero]; exact Real.pi_pos : |(0 : ℝ)| < Real.pi)
      simpa [rotAngle2D] using this
    have h_a0 : torusAntiE0 0 < 1 := by simp [torusAntiE0]
    have hvn : ‖mkEuc2 x 0‖ ≤ 1 := by
      have hsq : ‖mkEuc2 x 0‖ ^ 2 ≤ 1 := by
        rw [ft03c2b_euc2_norm_sq]; simp only [mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_pow two_ne_zero, add_zero]; rw [← sq_abs x]; nlinarith [abs_nonneg x]
      nlinarith [norm_nonneg (mkEuc2 x 0)]
    by_cases hhi : 1 - 2 * δ ≤ x
    · exact disjoint_right.mp hCseg_disj_A ⟨_, hmem_ZcapA torusAntiE0 torusAntiE0 (mkEuc2 x 0)
        ft03c2_norm_torusAntiE0 ft03c2_norm_torusAntiE0 h_a0 (by rw [h_ang0]; norm_num)
        (by simp [mkEuc2]) (by simp [mkEuc2]; linarith) hvn (by simp [mkEuc2]; linarith), rfl⟩
    · by_cases hlo : x ≤ -1 + 2 * δ
      · exact disjoint_right.mp hCseg_disj_B ⟨_, hmem_ZcapB torusAntiE0 torusAntiE0 (mkEuc2 x 0)
          ft03c2_norm_torusAntiE0 ft03c2_norm_torusAntiE0 h_a0 (by rw [h_ang0]; norm_num)
          (by simp [mkEuc2]) (by simp [mkEuc2]; linarith) hvn (by simp [mkEuc2]; linarith), rfl⟩
      · push Not at hhi hlo
        let t : ℝ := (x - (-1 + δ)) / (2 - 2 * δ)
        have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).mpr (by linarith)⟩
        have hxt : segX t = x := by
          dsimp [segX, t]; rw [div_mul_cancel₀ _ (show (2 - 2 * δ : ℝ) ≠ 0 by linarith)]; ring
        exact disjoint_right.mp hD_seg (Or.inr (mem_iUnion.mpr ⟨(0 : Fin 1), ⟨t, ht, by simp [γ_seg, segZ, hxt]⟩⟩))
  -- Step 3: Apply `Φ_A` (`w_A = 1/16, δ_A = δ`) to `C_seg` → `C_A` avoids `A_slab(1/32)`, `K_capB`, AND `Seg_AB`!
  obtain ⟨K_A, Φ_A, hKA_cpt, hKA_sub, hΦA_out, hΦA_pres, hΦA_clear⟩ :=
    p1bStep3_torus_clear_A_slab_diffeo hW_o hW_tor hFW_o hF_cd hinv_cd hleft hright
      (w_A := 1 / 16) (δ_A := δ) (by norm_num) (by norm_num) hδ0 (by linarith) hModel_W
  have hKA_int : K_A ⊆ Ω_int := hKA_sub.trans (image_mono inter_subset_left)
  obtain ⟨C_A, hFr_A, hCo_A, hCopt_A, hG_A, hsi_A, hgm_A⟩ :=
    hApplyCpt C_seg K_A Φ_A hKA_cpt hKA_int hΦA_out hG_seg
  have hCA_disj_Aslab : ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → φ 0 < 1 →
      |torusUnitAngle φ| ≤ 1 / 32 → |v 1| ≤ 1 / 32 → 0 ≤ v 0 → ‖v‖ ≤ 1 →
      F (torusThickMap θ φ v) ∉ range C_A.disc.core := by
    intro θ φ v hθn hφn hφ0 hβ hv1 hv0 hvn hmem
    rw [hCo_A] at hmem; obtain ⟨y, hy, hΦy⟩ := hmem
    obtain ⟨v', hv1', hvn', hv0', hu', hyEq⟩ :=
      hΦA_clear y θ φ v hθn hφn hφ0 (by linarith) (by linarith) hv0 hvn hΦy
    exact disjoint_right.mp hCseg_disj_A
      ⟨_, hmem_ZcapA θ φ v' hθn hφn hφ0 (by linarith) (by rw [hv1']; linarith) hv0' hvn' hu', hyEq.symm⟩ hy
  have hCA_disj_capB : Disjoint (range C_A.disc.core) K_capB := by
    rw [hCo_A, disjoint_left]; rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, hEq⟩
    -- Every point of `K_capB` has `v₀ < -3/4`, hence lies outside `K_A` and is fixed by `Φ_A`!
    have hnotKA : F z ∉ K_A := fun hK => by
      obtain ⟨w, ⟨_, hwW, _, _, _, hv0_gt⟩, hwEq⟩ := hKA_sub hK
      have hzw : z = w := (hleft z (hZcapB_sub.1 hz)).symm.trans ((congrArg inv hwEq.symm).trans (hleft w hwW))
      subst hzw
      rcases hz with ⟨⟨⟨φ, ⟨α, hα⟩⟩, ⟨⟨v1, hv1⟩, ⟨u, hu⟩⟩⟩, -, rfl⟩
      have hφn : ‖φ.1‖ = 1 := mem_sphere_zero_iff_norm.mp φ.2
      have hθn : ‖rotAngle2D α torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
      have hrt := ft03c2b_sqrt_one_sub_sq_bounds ((abs_le.mpr hv1).trans (by norm_num))
      let v : Euc2 := mkEuc2 (u + (-1 : ℝ) * (√(1 - v1 ^ 2) - 1)) v1
      have hv_lt2 : ‖v‖ < 2 := by
        have hv12 : v1 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg v1, abs_le.mpr hv1]
        have hsq : ‖v‖ ^ 2 < 4 := by
          rw [ft03c2b_euc2_norm_sq]; simp only [v, mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          nlinarith [hu.1, hu.2, hrt.1, hrt.2]
        nlinarith [norm_nonneg v]
      have hi := ft03c2_torusThickInv_leftInverse hθn hφn hv_lt2
      rw [hi.2.2] at hv0_gt
      simp only [v, mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero] at hv0_gt
      linarith [hu.2, hrt.1]
    have hyEq : y = F z := Φ_A.injective (hEq.symm.trans (hΦA_out (F z) hnotKA).symm)
    exact disjoint_right.mp hCseg_disj_B ⟨z, hz, rfl⟩ (hyEq ▸ hy)
  have hCA_disj_axis : ∀ x : ℝ, |x| ≤ 1 →
      F (torusThickMap torusAntiE0 torusAntiE0 (mkEuc2 x 0)) ∉ range C_A.disc.core := by
    intro x hx hmem
    rw [hCo_A] at hmem; obtain ⟨y, hy, hΦy⟩ := hmem
    let w := torusThickMap torusAntiE0 torusAntiE0 (mkEuc2 x 0)
    have hvn : ‖mkEuc2 x 0‖ ≤ 1 := by
      have hsq : ‖mkEuc2 x 0‖ ^ 2 ≤ 1 := by
        rw [ft03c2b_euc2_norm_sq]; simp only [mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_pow two_ne_zero, add_zero]; rw [← sq_abs x]; nlinarith [abs_nonneg x]
      nlinarith [norm_nonneg (mkEuc2 x 0)]
    have hdist : (1 / 16 : ℝ) ≤ ‖torusAntiE0 - torusBaseE0‖ ^ 2 + ‖torusAntiE0 - torusBaseE0‖ ^ 2 := by
      have h1 := ft03c2b_torusDist_ge_of_neg_half (show torusAntiE0 0 ≤ -(1 / 2 : ℝ) by simp [torusAntiE0]; norm_num)
      nlinarith
    have hwW : w ∈ W := hModel_W ⟨((⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr ft03c2_norm_torusAntiE0⟩,
        ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr ft03c2_norm_torusAntiE0⟩),
      ⟨mkEuc2 x 0, mem_closedBall_zero_iff.mpr hvn⟩), ⟨hdist, trivial⟩, rfl⟩
    by_cases hyK : y ∈ K_A
    · obtain ⟨w₀, ⟨hmod0, hw0W, _⟩, rfl⟩ := hKA_sub hyK
      obtain ⟨w', hw'W, hΦw', hθe, hφe, hv1e⟩ := hΦA_pres w₀ hw0W
      have hw'_eq : w' = w := (hleft w' hw'W).symm.trans ((congrArg inv (hΦw'.symm.trans hΦy)).trans (hleft w hwW))
      subst hw'_eq
      have hi := ft03c2_torusThickInv_leftInverse ft03c2_norm_torusAntiE0 ft03c2_norm_torusAntiE0
        (show ‖mkEuc2 x 0‖ < 2 by linarith)
      have hθ0 : torusThickInvTheta w₀ = torusAntiE0 := hθe.symm.trans hi.1
      have hφ0 : torusThickInvPhi w₀ = torusAntiE0 := hφe.symm.trans hi.2.1
      have hv10 : (torusThickInvV w₀) 1 = 0 := hv1e.symm.trans (by rw [hi.2.2]; simp [mkEuc2])
      rcases hmod0 with ⟨⟨⟨θm, φm⟩, vm⟩, ⟨_, hvm⟩, hwm⟩
      have hi0 := ft03c2_torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θm.2)
        (mem_sphere_zero_iff_norm.mp φm.2) (show ‖(vm : Euc2)‖ < 2 by linarith [mem_ball_zero_iff.mp hvm])
      have hv0_le : |(torusThickInvV w₀) 0| ≤ 1 := by
        have h1 : ‖torusThickInvV w₀‖ < 1 := by rw [← hwm, hi0.2.2]; exact mem_ball_zero_iff.mp hvm
        exact (ft03c2_abs_le_norm (torusThickInvV w₀) 0).trans h1.le
      have hw0_eq : w₀ = torusThickMap torusAntiE0 torusAntiE0 (mkEuc2 ((torusThickInvV w₀) 0) 0) := by
        conv_lhs => rw [← torusThickMap_rightInverse (hW_tor hw0W), hθ0, hφ0]
        congr 1; ext i; fin_cases i; simp [mkEuc2]; simpa [mkEuc2] using hv10
      exact hCseg_disj_axis ((torusThickInvV w₀) 0) hv0_le (hw0_eq ▸ hy)
    · rw [hΦA_out y hyK] at hΦy
      exact hCseg_disj_axis x hx (hΦy ▸ hy)
  -- Step 4: Compactness of `Seg_AB` disjoint from `C_A` gives `w_B ∈ (0, 1/32)` where `C_A` avoids `Box_AB(w_B)`!
  obtain ⟨w_B, ⟨hwB0, hwB32⟩, hBoxAB⟩ :=
    ft03c2b_exists_boxAB_clearance hW_o hModel_W hF_cd C_A hCA_disj_axis
  -- Step 5: Apply `Φ_B` (`w_B, δ_B = δ`) to `C_A` → `C_B` avoids BOTH `A_slab(w_B/2)` AND `B_slab(w_B/2)`!
  obtain ⟨K_B, Φ_B, hKB_cpt, hKB_sub, hΦB_out, hΦB_pres, hΦB_clear⟩ :=
    p1bStep3_torus_clear_B_slab_diffeo hW_o hW_tor hFW_o hF_cd hinv_cd hleft hright
      hwB0 (by linarith) hδ0 (by linarith) hModel_W
  have hKB_int : K_B ⊆ Ω_int := hKB_sub.trans (image_mono inter_subset_left)
  obtain ⟨C_B, hFr_B, hCo_B, hCopt_B, hG_B, hsi_B, hgm_B⟩ :=
    hApplyCpt C_A K_B Φ_B hKB_cpt hKB_int hΦB_out hG_A
  let Φ_all : SmoothDiffeo4D M := (Φ_seg.trans Φ_A).trans Φ_B
  let K_all : Set M := K_seg ∪ K_A ∪ K_B
  refine ⟨K_all, Φ_all, C_B, w_B / 2, half_pos hwB0, by linarith,
    (hKseg_cpt.union hKA_cpt).union hKB_cpt,
    union_subset (union_subset hKseg_sub hKA_int) hKB_int,
    fun x hx => by
      change Φ_B (Φ_A (Φ_seg x)) = x
      rw [hΦseg_out x (fun h => hx (Or.inl (Or.inl h))),
          hΦA_out x (fun h => hx (Or.inl (Or.inr h))),
          hΦB_out x (fun h => hx (Or.inr h))],
    by rw [hFr_B, hFr_A, hFr_seg, ← image_comp, ← image_comp]; rfl,
    by rw [hCo_B, hCo_A, hCo_seg, ← image_comp, ← image_comp]; rfl,
    fun u => by change discCoreMap4D C_B.disc u = Φ_B (Φ_A (Φ_seg (discCoreMap4D C.disc u))); rw [hCopt_B, hCopt_A, hCopt_seg],
    hG_B, hsi_B.trans (hsi_A.trans hsi_seg), hgm_B.trans (hgm_A.trans hgm_seg), ?_, ?_⟩
  · -- `C_B` avoids `A_slab(w_B / 2)`:
    rw [hCo_B, disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨_, ⟨θ, φ, v, hθn, hφn, hφ0, hβ, hv1, hv0, hvn, rfl⟩, hΦy⟩
    by_cases hyK : y ∈ K_B
    · obtain ⟨w₀, ⟨hmod0, hw0W, hθ00, hα0, hv10, _⟩, rfl⟩ := hKB_sub hyK
      obtain ⟨w', hw'W, hΦw', hθe, hφe, hv1e⟩ := hΦB_pres w₀ hw0W
      have hφ_neg : φ 0 ≤ -(1 / 2 : ℝ) := ft03c2_theta0_le_neg_half hφn hφ0 (by linarith)
      have hdist : (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 := by
        have h1 := ft03c2b_torusDist_ge_of_neg_half hφ_neg
        nlinarith [sq_nonneg ‖θ - torusBaseE0‖]
      have hwW : torusThickMap θ φ v ∈ W := hModel_W
        ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθn⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφn⟩),
          ⟨v, mem_closedBall_zero_iff.mpr hvn⟩), ⟨hdist, trivial⟩, rfl⟩
      have hw'_eq : w' = torusThickMap θ φ v :=
        (hleft w' hw'W).symm.trans ((congrArg inv (hΦw'.symm.trans hΦy.symm)).trans (hleft _ hwW))
      subst hw'_eq
      have hi := ft03c2_torusThickInv_leftInverse hθn hφn (show ‖v‖ < 2 by linarith)
      have hθ_eq : torusThickInvTheta w₀ = θ := hθe.symm.trans hi.1
      have hφ_eq : torusThickInvPhi w₀ = φ := hφe.symm.trans hi.2.1
      rcases hmod0 with ⟨⟨⟨θm, φm⟩, vm⟩, ⟨_, hvm⟩, hwm⟩
      have hi0 := ft03c2_torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θm.2)
        (mem_sphere_zero_iff_norm.mp φm.2) (show ‖(vm : Euc2)‖ < 2 by linarith [mem_ball_zero_iff.mp hvm])
      have hv0_le : ‖torusThickInvV w₀‖ ≤ 1 := by
        rw [← hwm, hi0.2.2]; exact (mem_ball_zero_iff.mp hvm).le
      have h_in := hBoxAB θ φ (torusThickInvV w₀) hθn hφn (hθ_eq ▸ hθ00) hφ0
        (hθ_eq ▸ hα0) (by linarith) hv10 hv0_le
      rw [← hθ_eq, ← hφ_eq, torusThickMap_rightInverse (hW_tor hw0W)] at h_in
      exact h_in hy
    · rw [hΦB_out y hyK] at hΦy
      exact hCA_disj_Aslab θ φ v hθn hφn hφ0 (by linarith) (by linarith) hv0 hvn
        (by change S.torusMap j (torusThickMap θ φ v) ∈ range C_A.disc.core; rw [hΦy]; exact hy)
  · -- `C_B` avoids `B_slab(w_B / 2)`:
    rw [hCo_B, disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨_, ⟨θ, φ, v, hθn, hφn, hθ0, hα, hv1, hv0, hvn, rfl⟩, hΦy⟩
    obtain ⟨v', hv1', hvn', hv0', hu', hyEq⟩ :=
      hΦB_clear y θ φ v hθn hφn hθ0 hα hv1 hv0 hvn hΦy.symm
    exact disjoint_right.mp hCA_disj_capB
      ⟨_, hmem_ZcapB θ φ v' hθn hφn hθ0 (by linarith) (by rw [hv1']; linarith) hv0' hvn' hu', hyEq.symm⟩ hy

/-! ## Section 4 — Square-Cone-Gated Torus Radial Expulsion (`p1bStep3_exists_torus_squareRadialExpel`) -/

/-- Smooth square-cone angular cutoff `ft03c2b_sqCutoff s_lo s_hi u om ∈ [0, 1]` on `S¹ × S¹`:
equals `0` on `{u 0 < 0 ∧ om 0 < 0 ∧ |torusUnitAngle u| ≤ s_lo ∧ |torusUnitAngle om| ≤ s_lo}`
and `1` outside `{u 0 < 0 ∧ om 0 < 0 ∧ |torusUnitAngle u| < s_hi ∧ |torusUnitAngle om| < s_hi}`
(`0 < s_lo < s_hi < 1/4`). -/
def ft03c2b_sqCutoff (s_lo s_hi : ℝ) (u om : Euc2) : ℝ :=
  if u 0 < -(1 / 8 : ℝ) ∧ om 0 < -(1 / 8 : ℝ) then
    1 - (1 - Real.smoothTransition (((torusUnitAngle u) ^ 2 - s_lo ^ 2) / (s_hi ^ 2 - s_lo ^ 2))) *
        (1 - Real.smoothTransition (((torusUnitAngle om) ^ 2 - s_lo ^ 2) / (s_hi ^ 2 - s_lo ^ 2)))
  else 1

private lemma ft03c2b_sqCutoff_bnd (s_lo s_hi : ℝ) (u om : Euc2) :
    ft03c2b_sqCutoff s_lo s_hi u om ∈ Icc (0 : ℝ) 1 := by
  dsimp [ft03c2b_sqCutoff]; split_ifs
  · have h1 := Real.smoothTransition.nonneg (((torusUnitAngle u) ^ 2 - s_lo ^ 2) / (s_hi ^ 2 - s_lo ^ 2))
    have h2 := Real.smoothTransition.le_one (((torusUnitAngle u) ^ 2 - s_lo ^ 2) / (s_hi ^ 2 - s_lo ^ 2))
    have h3 := Real.smoothTransition.nonneg (((torusUnitAngle om) ^ 2 - s_lo ^ 2) / (s_hi ^ 2 - s_lo ^ 2))
    have h4 := Real.smoothTransition.le_one (((torusUnitAngle om) ^ 2 - s_lo ^ 2) / (s_hi ^ 2 - s_lo ^ 2))
    constructor <;> nlinarith
  · exact ⟨zero_le_one, le_rfl⟩

private lemma ft03c2b_sqCutoff_zero {s_lo s_hi : ℝ} (hlo : 0 < s_lo) (hlh : s_lo < s_hi) (hhi : s_hi < 1 / 4)
    {u om : Euc2} (hun : ‖u‖ = 1) (homn : ‖om‖ = 1) (hu0 : u 0 < 0) (hom0 : om 0 < 0)
    (h1 : |torusUnitAngle u| ≤ s_lo) (h2 : |torusUnitAngle om| ≤ s_lo) :
    ft03c2b_sqCutoff s_lo s_hi u om = 0 := by
  have hu' := ft03c2_theta0_le_neg_half hun (by linarith) (h1.trans (by linarith))
  have hom' := ft03c2_theta0_le_neg_half homn (by linarith) (h2.trans (by linarith))
  have hs1 : (torusUnitAngle u) ^ 2 ≤ s_lo ^ 2 := by rw [← sq_abs (torusUnitAngle u)]; nlinarith [abs_nonneg (torusUnitAngle u)]
  have hs2 : (torusUnitAngle om) ^ 2 ≤ s_lo ^ 2 := by rw [← sq_abs (torusUnitAngle om)]; nlinarith [abs_nonneg (torusUnitAngle om)]
  dsimp [ft03c2b_sqCutoff]; rw [if_pos ⟨by linarith, by linarith⟩]
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith)),
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith))]
  ring

private lemma ft03c2b_sqCutoff_one {s_lo s_hi : ℝ} (hlo : 0 < s_lo) (hlh : s_lo < s_hi)
    {u om : Euc2}
    (h : ¬(u 0 < 0 ∧ om 0 < 0 ∧ |torusUnitAngle u| < s_hi ∧ |torusUnitAngle om| < s_hi)) :
    ft03c2b_sqCutoff s_lo s_hi u om = 1 := by
  dsimp [ft03c2b_sqCutoff]; split_ifs with hc
  · have hor : s_hi ≤ |torusUnitAngle u| ∨ s_hi ≤ |torusUnitAngle om| := by
      by_contra hno; push Not at hno
      exact h ⟨by linarith [hc.1], by linarith [hc.2], hno.1, hno.2⟩
    rcases hor with hu | hom
    · have hsq : s_hi ^ 2 ≤ (torusUnitAngle u) ^ 2 := by
        rw [← sq_abs (torusUnitAngle u)]; nlinarith [abs_nonneg (torusUnitAngle u)]
      have h1 : Real.smoothTransition (((torusUnitAngle u) ^ 2 - s_lo ^ 2) / (s_hi ^ 2 - s_lo ^ 2)) = 1 :=
        Real.smoothTransition.one_of_one_le ((one_le_div (by nlinarith)).mpr (by linarith))
      rw [h1]; ring
    · have hsq : s_hi ^ 2 ≤ (torusUnitAngle om) ^ 2 := by
        rw [← sq_abs (torusUnitAngle om)]; nlinarith [abs_nonneg (torusUnitAngle om)]
      have h1 : Real.smoothTransition (((torusUnitAngle om) ^ 2 - s_lo ^ 2) / (s_hi ^ 2 - s_lo ^ 2)) = 1 :=
        Real.smoothTransition.one_of_one_le ((one_le_div (by nlinarith)).mpr (by linarith))
      rw [h1]; ring
  · rfl

private lemma ft03c2b_contDiffAt_sqCutoff {s_lo s_hi : ℝ} (hlo : 0 < s_lo) (hlh : s_lo < s_hi)
    (hhi : s_hi < 1 / 4) {u om : Euc2} (hun : ‖u‖ = 1) (homn : ‖om‖ = 1) :
    ContDiffAt ℝ ∞ (fun p : Euc2 × Euc2 => ft03c2b_sqCutoff s_lo s_hi p.1 p.2) (u, om) := by
  by_cases hc : u 0 < -(1 / 8 : ℝ) ∧ om 0 < -(1 / 8 : ℝ)
  · have ho : IsOpen {p : Euc2 × Euc2 | p.1 0 < -(1 / 8 : ℝ) ∧ p.2 0 < -(1 / 8 : ℝ)} :=
      (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst) continuous_const).inter
        (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd) continuous_const)
    have h1a : ContDiffAt ℝ ∞ torusUnitAngle u :=
      contDiffOn_torusUnitAngle.contDiffAt ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
        continuous_const).mem_nhds (show u 0 < 1 by linarith [hc.1]))
    have h2a : ContDiffAt ℝ ∞ torusUnitAngle om :=
      contDiffOn_torusUnitAngle.contDiffAt ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
        continuous_const).mem_nhds (show om 0 < 1 by linarith [hc.2]))
    have h1 : ContDiffAt ℝ ∞ (fun p : Euc2 × Euc2 => torusUnitAngle p.1) (u, om) :=
      ContDiffAt.comp (g := torusUnitAngle) (u, om) h1a contDiffAt_fst
    have h2 : ContDiffAt ℝ ∞ (fun p : Euc2 × Euc2 => torusUnitAngle p.2) (u, om) :=
      ContDiffAt.comp (g := torusUnitAngle) (u, om) h2a contDiffAt_snd
    have hf1 : ContDiffAt ℝ ∞ (fun p : Euc2 × Euc2 =>
        Real.smoothTransition (((torusUnitAngle p.1) ^ 2 - s_lo ^ 2) / (s_hi ^ 2 - s_lo ^ 2))) (u, om) :=
      Real.smoothTransition.contDiff.contDiffAt.comp (u, om)
        (((h1.pow 2).sub (contDiffAt_const (c := s_lo ^ 2))).div_const (s_hi ^ 2 - s_lo ^ 2))
    have hf2 : ContDiffAt ℝ ∞ (fun p : Euc2 × Euc2 =>
        Real.smoothTransition (((torusUnitAngle p.2) ^ 2 - s_lo ^ 2) / (s_hi ^ 2 - s_lo ^ 2))) (u, om) :=
      Real.smoothTransition.contDiff.contDiffAt.comp (u, om)
        (((h2.pow 2).sub (contDiffAt_const (c := s_lo ^ 2))).div_const (s_hi ^ 2 - s_lo ^ 2))
    exact (contDiffAt_const.sub ((contDiffAt_const.sub hf1).mul (contDiffAt_const.sub hf2))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (ho.mem_nhds hc) fun p hp => by dsimp [ft03c2b_sqCutoff]; rw [if_pos ⟨hp.1, hp.2⟩])
  · have hbig : -(1 / 4 : ℝ) < u 0 ∨ -(1 / 4 : ℝ) < om 0 := by
      rcases not_and_or.mp hc with h | h <;> [left; right] <;> linarith
    have hgt_unit : ∀ {x : Euc2}, ‖x‖ = 1 → -(1 / 4 : ℝ) < x 0 → x 0 < 1 → s_hi < |torusUnitAngle x| := by
      intro x hxn hx0 hx1
      by_contra hle; push Not at hle
      linarith [ft03c2_theta0_le_neg_half hxn hx1 (hle.trans hhi.le)]
    have h1_ev : ∀ᶠ p : Euc2 × Euc2 in 𝓝 (u, om), ft03c2b_sqCutoff s_lo s_hi p.1 p.2 = 1 := by
      rcases hbig with hu | hom
      · by_cases hu_hi : -(1 / 8 : ℝ) < u 0
        · filter_upwards [(isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
            continuous_fst)).mem_nhds (show -(1 / 8 : ℝ) < u 0 from hu_hi)] with p hp
          dsimp [ft03c2b_sqCutoff]; have hp' : -(1 / 8 : ℝ) < p.1 0 := hp
          rw [if_neg fun h => by linarith [h.1, hp']]
        · have hgt : s_hi < |torusUnitAngle u| := hgt_unit hun hu (by linarith)
          have hta : ContinuousAt torusUnitAngle u :=
            contDiffOn_torusUnitAngle.continuousOn.continuousAt
              ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).mem_nhds
                (show u 0 < 1 by linarith))
          have hct : ContinuousAt (fun p : Euc2 × Euc2 => |torusUnitAngle p.1|) (u, om) :=
            (hta.abs.comp (continuousAt_fst (p := (u, om))) :
              ContinuousAt ((fun x : Euc2 => |torusUnitAngle x|) ∘ Prod.fst) (u, om))
          filter_upwards [hct.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgt)] with p hp
          dsimp [ft03c2b_sqCutoff]; split_ifs
          · have hp' : s_hi < |torusUnitAngle p.1| := hp
            have hsq : s_hi ^ 2 ≤ (torusUnitAngle p.1) ^ 2 := by
              rw [← sq_abs (torusUnitAngle p.1)]; exact pow_le_pow_left₀ (by linarith) hp'.le 2
            rw [Real.smoothTransition.one_of_one_le ((one_le_div (by nlinarith)).mpr (by linarith))]; ring
          · rfl
      · by_cases hom_hi : -(1 / 8 : ℝ) < om 0
        · filter_upwards [(isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
            continuous_snd)).mem_nhds (show -(1 / 8 : ℝ) < om 0 from hom_hi)] with p hp
          dsimp [ft03c2b_sqCutoff]; have hp' : -(1 / 8 : ℝ) < p.2 0 := hp
          rw [if_neg fun h => by linarith [h.2, hp']]
        · have hgt : s_hi < |torusUnitAngle om| := hgt_unit homn hom (by linarith)
          have hta : ContinuousAt torusUnitAngle om :=
            contDiffOn_torusUnitAngle.continuousOn.continuousAt
              ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).mem_nhds
                (show om 0 < 1 by linarith))
          have hct : ContinuousAt (fun p : Euc2 × Euc2 => |torusUnitAngle p.2|) (u, om) :=
            (hta.abs.comp (continuousAt_snd (p := (u, om))) :
              ContinuousAt ((fun x : Euc2 => |torusUnitAngle x|) ∘ Prod.snd) (u, om))
          filter_upwards [hct.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgt)] with p hp
          dsimp [ft03c2b_sqCutoff]; split_ifs
          · have hp' : s_hi < |torusUnitAngle p.2| := hp
            have hsq : s_hi ^ 2 ≤ (torusUnitAngle p.2) ^ 2 := by
              rw [← sq_abs (torusUnitAngle p.2)]; exact pow_le_pow_left₀ (by linarith) hp'.le 2
            have h1 : Real.smoothTransition (((torusUnitAngle p.2) ^ 2 - s_lo ^ 2) / (s_hi ^ 2 - s_lo ^ 2)) = 1 :=
              Real.smoothTransition.one_of_one_le ((one_le_div (by nlinarith)).mpr (by linarith))
            rw [h1]; ring
          · rfl
    exact contDiffAt_const.congr_of_eventuallyEq h1_ev

/-- **Compact support set `ft03c2b_torusSqT2Support`** for square-cone-gated radial `v`-expulsion. -/
def ft03c2b_torusSqT2Support (ε_r R_r δ_seam s_lo : ℝ) : Set Euc4 :=
  {z : Euc4 | z ∈ torusThickOpenDom ∧
    ε_r / 4 ≤ ‖torusThickInvV z‖ ∧ ‖torusThickInvV z‖ ≤ R_r ∧
    (1 / 16 : ℝ) + δ_seam ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 ∧
    ¬((torusThickInvPhi z) 0 < 0 ∧ 0 < (torusThickInvV z) 0 ∧
        |torusUnitAngle (torusThickInvPhi z)| < s_lo ∧
        |torusUnitAngle (-(‖torusThickInvV z‖⁻¹ • torusThickInvV z))| < s_lo) ∧
    ¬((torusThickInvTheta z) 0 < 0 ∧ (torusThickInvV z) 0 < 0 ∧
        |torusUnitAngle (torusThickInvTheta z)| < s_lo ∧
        |torusUnitAngle (‖torusThickInvV z‖⁻¹ • torusThickInvV z)| < s_lo)}

lemma ft03c2b_torusSqT2Support_isCompact {ε_r R_r δ_seam s_lo : ℝ}
    (hε0 : 0 < ε_r) (hR2 : R_r < 2) :
    IsCompact (ft03c2b_torusSqT2Support ε_r R_r δ_seam s_lo) := by
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let D_R : Set Euc2 := Metric.closedBall 0 R_r
  have hDR_cpt : IsCompact D_R := isCompact_closedBall 0 R_r
  let K_box : Set Euc4 :=
    (fun p : (BoundaryS1 × BoundaryS1) × Euc2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
      (Set.univ ×ˢ D_R)
  have hKbox_cpt : IsCompact K_box :=
    (isCompact_univ.prod hDR_cpt).image (ft03c2_contDiff_torusThickMap.continuous.comp
      (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd))
  have hsub : ft03c2b_torusSqT2Support ε_r R_r δ_seam s_lo ⊆ K_box := fun z hz => by
    have ⟨hθn, hφn⟩ := ft03c2_torusThickInv_norm hz.1
    exact ⟨((⟨_, mem_sphere_zero_iff_norm.mpr hθn⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hφn⟩),
      torusThickInvV z), ⟨trivial, mem_closedBall_zero_iff.mpr hz.2.2.1⟩, torusThickMap_rightInverse hz.1⟩
  have hKbox_dom : K_box ⊆ torusThickOpenDom := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨-, hv⟩, rfl⟩
    exact ft03c2_torusThickMap_mem_openDom (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) ((mem_closedBall_zero_iff.mp hv).trans_lt hR2)
  have ⟨hθc, hφc, hvc⟩ := ft03c2_contDiffOn_torusThickInv
  have hvn_c := hvc.continuousOn.norm
  let U_pos : Set Euc4 := torusThickOpenDom ∩ {z | 0 < ‖torusThickInvV z‖}
  have hUpos_o : IsOpen U_pos := hvn_c.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Ioi
  have hcl_in : IsClosed (K_box ∩ {z | ε_r / 4 ≤ ‖torusThickInvV z‖ ∧
      (1 / 16 : ℝ) + δ_seam ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}) := by
    refine IsSeqClosed.isClosed fun s z hs hsz => ?_
    have hzK : z ∈ K_box := hKbox_cpt.isClosed.mem_of_tendsto hsz (Eventually.of_forall fun n => (hs n).1)
    have hzd : z ∈ torusThickOpenDom := hKbox_dom hzK
    refine ⟨hzK,
      ge_of_tendsto ((hvn_c.continuousAt (isOpen_torusThickOpenDom.mem_nhds hzd)).tendsto.comp hsz)
        (Eventually.of_forall fun n => (hs n).2.1),
      ge_of_tendsto (((((hθc.continuousOn.sub continuousOn_const).norm.pow 2).add
        ((hφc.continuousOn.sub continuousOn_const).norm.pow 2)).continuousAt
          (isOpen_torusThickOpenDom.mem_nhds hzd)).tendsto.comp hsz)
        (Eventually.of_forall fun n => (hs n).2.2)⟩
  let OA : Set Euc4 := {z | z ∈ U_pos ∧ (torusThickInvPhi z) 0 < 0 ∧ 0 < (torusThickInvV z) 0 ∧
    |torusUnitAngle (torusThickInvPhi z)| < s_lo ∧
    |torusUnitAngle (-(‖torusThickInvV z‖⁻¹ • torusThickInvV z))| < s_lo}
  let OB : Set Euc4 := {z | z ∈ U_pos ∧ (torusThickInvTheta z) 0 < 0 ∧ (torusThickInvV z) 0 < 0 ∧
    |torusUnitAngle (torusThickInvTheta z)| < s_lo ∧
    |torusUnitAngle (‖torusThickInvV z‖⁻¹ • torusThickInvV z)| < s_lo}
  have hOA_o : IsOpen OA := by
    let U₁ := U_pos ∩ {z | (torusThickInvPhi z) 0 < 0} ∩ {z | 0 < (torusThickInvV z) 0}
    have hU₁ : IsOpen U₁ := by
      have ha := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        (hφc.continuousOn.mono inter_subset_left)).isOpen_inter_preimage hUpos_o (isOpen_Iio (a := (0 : ℝ)))
      have hb := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        (hvc.continuousOn.mono inter_subset_left)).isOpen_inter_preimage hUpos_o (isOpen_Ioi (a := (0 : ℝ)))
      have heqU : U₁ = (U_pos ∩ (fun z => (torusThickInvPhi z) 0) ⁻¹' Iio 0) ∩
          (U_pos ∩ (fun z => (torusThickInvV z) 0) ⁻¹' Ioi 0) := by
        ext z; simp [U₁, and_assoc, and_left_comm, and_comm]
      rw [heqU]; exact ha.inter hb
    have hcont1 : ContinuousOn (fun z => |torusUnitAngle (torusThickInvPhi z)|) U₁ :=
      (contDiffOn_torusUnitAngle.continuousOn.comp (hφc.continuousOn.mono (by exact fun _ h => h.1.1.1))
        fun z h => show (torusThickInvPhi z) 0 < 1 by have : (torusThickInvPhi z) 0 < 0 := h.1.2; linarith).abs
    have hcont2 : ContinuousOn (fun z => |torusUnitAngle (-(‖torusThickInvV z‖⁻¹ • torusThickInvV z))|) U₁ :=
      (contDiffOn_torusUnitAngle.continuousOn.comp
        (((hvn_c.mono (by
          exact fun _ h => h.1.1.1)).inv₀ (by
          exact fun z h =>
            (show 0 < ‖torusThickInvV z‖ from h.1.1.2).ne')).smul
          (hvc.continuousOn.mono (by exact fun _ h => h.1.1.1))).neg
        fun z h => by
          show (-(‖torusThickInvV z‖⁻¹ • torusThickInvV z)) 0 < 1
          simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
          linarith [mul_pos (inv_pos.mpr (show 0 < ‖torusThickInvV z‖ from h.1.1.2))
            (show 0 < (torusThickInvV z) 0 from h.2)]).abs
    have h1 := hcont1.isOpen_inter_preimage hU₁ (isOpen_Iio (a := s_lo))
    have h2 := hcont2.isOpen_inter_preimage hU₁ (isOpen_Iio (a := s_lo))
    convert h1.inter h2 using 1
    ext z; simp only [OA, U₁, mem_inter_iff, mem_preimage, mem_Iio, mem_setOf_eq]; tauto
  have hOB_o : IsOpen OB := by
    let U₁ := U_pos ∩ {z | (torusThickInvTheta z) 0 < 0} ∩ {z | (torusThickInvV z) 0 < 0}
    have hU₁ : IsOpen U₁ := by
      have ha := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        (hθc.continuousOn.mono inter_subset_left)).isOpen_inter_preimage hUpos_o (isOpen_Iio (a := (0 : ℝ)))
      have hb := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        (hvc.continuousOn.mono inter_subset_left)).isOpen_inter_preimage hUpos_o (isOpen_Iio (a := (0 : ℝ)))
      have heqU : U₁ = (U_pos ∩ (fun z => (torusThickInvTheta z) 0) ⁻¹' Iio 0) ∩
          (U_pos ∩ (fun z => (torusThickInvV z) 0) ⁻¹' Iio 0) := by
        ext z; simp [U₁, and_assoc, and_left_comm, and_comm]
      rw [heqU]; exact ha.inter hb
    have hcont1 : ContinuousOn (fun z => |torusUnitAngle (torusThickInvTheta z)|) U₁ :=
      (contDiffOn_torusUnitAngle.continuousOn.comp (hθc.continuousOn.mono (by exact fun _ h => h.1.1.1))
        fun z h => show (torusThickInvTheta z) 0 < 1 by have : (torusThickInvTheta z) 0 < 0 := h.1.2; linarith).abs
    have hcont2 : ContinuousOn (fun z => |torusUnitAngle (‖torusThickInvV z‖⁻¹ • torusThickInvV z)|) U₁ :=
      (contDiffOn_torusUnitAngle.continuousOn.comp
        (((hvn_c.mono (by
          exact fun _ h => h.1.1.1)).inv₀ (by
          exact fun z h =>
            (show 0 < ‖torusThickInvV z‖ from h.1.1.2).ne')).smul
          (hvc.continuousOn.mono (by exact fun _ h => h.1.1.1)))
        fun z h => by
          show (‖torusThickInvV z‖⁻¹ • torusThickInvV z) 0 < 1
          simp only [PiLp.smul_apply, smul_eq_mul]
          linarith [mul_neg_of_pos_of_neg (inv_pos.mpr (show 0 < ‖torusThickInvV z‖ from h.1.1.2))
            (show (torusThickInvV z) 0 < 0 from h.2)]).abs
    have h1 := hcont1.isOpen_inter_preimage hU₁ (isOpen_Iio (a := s_lo))
    have h2 := hcont2.isOpen_inter_preimage hU₁ (isOpen_Iio (a := s_lo))
    convert h1.inter h2 using 1
    ext z; simp only [OB, U₁, mem_inter_iff, mem_preimage, mem_Iio, mem_setOf_eq]; tauto
  have heq : ft03c2b_torusSqT2Support ε_r R_r δ_seam s_lo =
      (K_box ∩ {z | ε_r / 4 ≤ ‖torusThickInvV z‖ ∧
        (1 / 16 : ℝ) + δ_seam ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}) \
        (OA ∪ OB) := by
    ext z; constructor
    · intro hz
      refine ⟨⟨hsub hz, hz.2.1, hz.2.2.2.1⟩, ?_⟩
      rintro (h | h)
      · exact hz.2.2.2.2.1 h.2
      · exact hz.2.2.2.2.2 h.2
    · rintro ⟨⟨hzK, hrl, hds⟩, hno⟩
      rcases hzK with ⟨⟨⟨θ, φ⟩, v⟩, ⟨-, hv⟩, rfl⟩
      have hvn := mem_closedBall_zero_iff.mp hv
      have hdom := ft03c2_torusThickMap_mem_openDom (mem_sphere_zero_iff_norm.mp θ.2)
        (mem_sphere_zero_iff_norm.mp φ.2) (hvn.trans_lt hR2)
      have hi := ft03c2_torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
        (mem_sphere_zero_iff_norm.mp φ.2) (hvn.trans_lt hR2)
      have hpos : torusThickMap θ.1 φ.1 v ∈ U_pos :=
        ⟨hdom, show 0 < ‖torusThickInvV (torusThickMap θ.1 φ.1 v)‖ by linarith⟩
      exact ⟨hdom, hrl, by rwa [hi.2.2], hds,
        fun h => hno (Or.inl ⟨hpos, h⟩), fun h => hno (Or.inr ⟨hpos, h⟩)⟩
  rw [heq]
  exact hKbox_cpt.of_isClosed_subset (hcl_in.sdiff (hOA_o.union hOB_o)) (sdiff_subset.trans inter_subset_left)

set_option maxHeartbeats 600000 in
/-- **Square-Cone-Gated Torus Radial Expulsion (`p1bStep3_exists_torus_squareRadialExpel`)**:
Inside `(W, F, inv)` (`W ⊆ torusThickOpenDom`), expels `‖v‖ ∈ [ε_r, 1]` strictly past `1`
(into `(1, R_r)`) on `{1/16 + 2 * δ_seam ≤ d(θ, φ)}` outside the open `s_hi`-squares around
`basisA` and `basisB`, supported inside `F '' ft03c2b_torusSqT2Support ε_r R_r δ_seam s_lo`!
With `1/8 < s_lo < s_hi < 1/4`, the support is STRICTLY disjoint from `range basisA.map ∪ range basisB.map`
while leaving zero corner gap! -/
theorem p1bStep3_exists_torus_squareRadialExpel
    {W : Set Euc4} {F : Euc4 → M} {inv : M → Euc4}
    (hW_o : IsOpen W) (hW_tor : W ⊆ torusThickOpenDom)
    (hFW_o : IsOpen (F '' W))
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W)
    (hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (F '' W))
    (hleft : ∀ z ∈ W, inv (F z) = z)
    (hright : ∀ y ∈ F '' W, F (inv y) = y)
    {ε_r R_r δ_seam s_lo s_hi : ℝ}
    (hε0 : 0 < ε_r) (hε1 : ε_r < 1) (h1R : 1 < R_r) (hR2 : R_r < 3 / 2)
    (hδ0 : 0 < δ_seam) (hslo : 0 < s_lo) (hsh : s_lo < s_hi) (hshi : s_hi < 1 / 4)
    (hK_sub_W : ft03c2b_torusSqT2Support ε_r R_r δ_seam s_lo ⊆ W) :
    ∃ Φ : SmoothDiffeo4D M,
      (∀ x ∉ F '' ft03c2b_torusSqT2Support ε_r R_r δ_seam s_lo, Φ x = x) ∧
      (∀ y : M, ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → ‖v‖ ≤ 1 →
        torusThickMap θ φ v ∈ W →
        (1 / 16 : ℝ) + 2 * δ_seam ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 →
        ¬(φ 0 < 0 ∧ 0 < v 0 ∧ |torusUnitAngle φ| < s_hi ∧
            |torusUnitAngle (-(‖v‖⁻¹ • v))| < s_hi) →
        ¬(θ 0 < 0 ∧ v 0 < 0 ∧ |torusUnitAngle θ| < s_hi ∧
            |torusUnitAngle (‖v‖⁻¹ • v)| < s_hi) →
        Φ y = F (torusThickMap θ φ v) →
        ∃ v₀ : Euc2, ‖v₀‖ < ε_r ∧ y = F (torusThickMap θ φ v₀)) := by
  classical
  obtain ⟨ψ, η, c, hc0, _, hψ_cd, _, hψ_deriv, hη_ge, hψ_lo, hψ_hi, hψ_1, _, hψ_sm, hblend⟩ :=
    p1bStep3_exists_radialContract1D hε0 hε1 h1R
  have hψ0 : ψ 0 = 0 := hψ_lo 0 (by positivity)
  let K_T2 := ft03c2b_torusSqT2Support ε_r R_r δ_seam s_lo
  have hKT2_cpt : IsCompact K_T2 := ft03c2b_torusSqT2Support_isCompact hε0 (by linarith)
  let χs (θ φ : Euc2) : ℝ :=
    Real.smoothTransition ((‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 - (1 / 16 + δ_seam)) / δ_seam)
  let χang (θ φ v : Euc2) : ℝ :=
    if v = 0 then 0 else
      χs θ φ * ft03c2b_sqCutoff s_lo s_hi φ (-(‖v‖⁻¹ • v)) * ft03c2b_sqCutoff s_lo s_hi θ (‖v‖⁻¹ • v)
  have hχ_bnd (θ φ v : Euc2) : χang θ φ v ∈ Icc (0 : ℝ) 1 := by
    dsimp [χang]; split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · have h1 := Real.smoothTransition.nonneg ((‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 - (1 / 16 + δ_seam)) / δ_seam)
      have h2 := Real.smoothTransition.le_one ((‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 - (1 / 16 + δ_seam)) / δ_seam)
      have h3 := ft03c2b_sqCutoff_bnd s_lo s_hi φ (-(‖v‖⁻¹ • v))
      have h4 := ft03c2b_sqCutoff_bnd s_lo s_hi θ (‖v‖⁻¹ • v)
      constructor
      · exact mul_nonneg (mul_nonneg h1 h3.1) h4.1
      · calc χs θ φ * ft03c2b_sqCutoff s_lo s_hi φ (-(‖v‖⁻¹ • v)) * ft03c2b_sqCutoff s_lo s_hi θ (‖v‖⁻¹ • v)
            ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul h2 h3.2 h3.1 zero_le_one) h4.2 h4.1 (by norm_num)
          _ = 1 := by ring
  have hχ_rad (θ φ v : Euc2) (t : ℝ) (ht : 0 < t) : χang θ φ (t • v) = χang θ φ v := by
    by_cases hv : v = 0
    · simp [hv, χang]
    · have htv : t • v ≠ 0 := smul_ne_zero ht.ne' hv
      have hu : ‖t • v‖⁻¹ • (t • v) = ‖v‖⁻¹ • v := by
        rw [norm_smul, Real.norm_of_nonneg ht.le, mul_inv, smul_smul,
          show t⁻¹ * ‖v‖⁻¹ * t = ‖v‖⁻¹ by field_simp [ht.ne']]
      dsimp [χang]; rw [if_neg htv, if_neg hv, hu]
  let U_v : Set Euc4 := torusThickOpenDom ∩ {z | ε_r / 8 < ‖torusThickInvV z‖} ∩ {z | ‖torusThickInvV z‖ < 7 / 4}
  have hUv_o : IsOpen U_v := by
    have ⟨_, _, hvc⟩ := ft03c2_contDiffOn_torusThickInv
    have h1 := hvc.continuousOn.norm.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Ioi (a := ε_r / 8))
    have h2 := hvc.continuousOn.norm.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Iio (a := (7 / 4 : ℝ)))
    convert h1.inter h2 using 1; ext z; simp [U_v, and_left_comm, and_comm]
  let H : Euc4 → Euc4 := fun z =>
    if z ∈ torusThickOpenDom then
      torusThickMap (torusThickInvTheta z) (torusThickInvPhi z)
        (ft03c2_rc2D ψ (χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z)) (torusThickInvV z))
    else z
  have hH_id : ∀ z ∉ K_T2, H z = z := fun z hz => by
    dsimp only [H]; split_ifs with hdom
    · suffices hrc : ft03c2_rc2D ψ (χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z))
          (torusThickInvV z) = torusThickInvV z by
        rw [hrc]; exact torusThickMap_rightInverse hdom
      by_cases hlo : ‖torusThickInvV z‖ ≤ ε_r / 4
      · exact ft03c2_rc2D_eq_self_of_psi_eq (hψ_lo _ hlo)
      · push Not at hlo
        by_cases hhi : R_r ≤ ‖torusThickInvV z‖
        · exact ft03c2_rc2D_eq_self_of_psi_eq (hψ_hi _ hhi)
        · push Not at hhi
          have hvne : torusThickInvV z ≠ 0 := norm_pos_iff.mp (by linarith)
          have ⟨hθn, hφn⟩ := ft03c2_torusThickInv_norm hdom
          have homn : ‖‖torusThickInvV z‖⁻¹ • torusThickInvV z‖ = 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
          suffices hχ0 : χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z) = 0 by
            rw [hχ0]; exact ft03c2_rc2D_zero_s ψ _
          by_cases hds : ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 ≤ 1 / 16 + δ_seam
          · dsimp [χang, χs]; rw [if_neg hvne, Real.smoothTransition.zero_of_nonpos
              (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le), zero_mul, zero_mul]
          · push Not at hds
            have hnot_both : ((torusThickInvPhi z) 0 < 0 ∧ 0 < (torusThickInvV z) 0 ∧
                |torusUnitAngle (torusThickInvPhi z)| < s_lo ∧
                |torusUnitAngle (-(‖torusThickInvV z‖⁻¹ • torusThickInvV z))| < s_lo) ∨
              ((torusThickInvTheta z) 0 < 0 ∧ (torusThickInvV z) 0 < 0 ∧
                |torusUnitAngle (torusThickInvTheta z)| < s_lo ∧
                |torusUnitAngle (‖torusThickInvV z‖⁻¹ • torusThickInvV z)| < s_lo) := by
              by_contra hno; push Not at hno
              exact hz ⟨hdom, hlo.le, hhi.le, hds.le,
                fun h => by linarith [hno.1 h.1 h.2.1 h.2.2.1, h.2.2.2],
                fun h => by linarith [hno.2 h.1 h.2.1 h.2.2.1, h.2.2.2]⟩
            dsimp [χang]; rw [if_neg hvne]
            rcases hnot_both with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
            · rw [ft03c2b_sqCutoff_zero hslo hsh hshi hφn (by rwa [norm_neg]) h1
                (by simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
                    linarith [mul_pos (inv_pos.mpr (show 0 < ‖torusThickInvV z‖ by linarith)) h2])
                h3.le h4.le, mul_zero, zero_mul]
            · rw [ft03c2b_sqCutoff_zero hslo hsh hshi hθn homn h1
                (by simp only [PiLp.smul_apply, smul_eq_mul]
                    exact mul_neg_of_pos_of_neg (inv_pos.mpr (show 0 < ‖torusThickInvV z‖ by linarith)) h2)
                h3.le h4.le, mul_zero]
    · rfl
  have hχ_cd_on : ContDiffOn ℝ ∞
      (fun z => χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z)) U_v := fun z hz => by
    have ⟨hθc, hφc, hvc⟩ := ft03c2_contDiffOn_torusThickInv
    have hθa := hθc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz.1.1)
    have hφa := hφc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz.1.1)
    have hva := hvc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz.1.1)
    have hvne : torusThickInvV z ≠ 0 :=
      norm_pos_iff.mp (by have hz2 : ε_r / 8 < ‖torusThickInvV z‖ := hz.1.2; linarith)
    have hvna : ContDiffAt ℝ ∞ (fun y => ‖torusThickInvV y‖) z :=
      (contDiffAt_norm ℝ (n := ∞) hvne).comp z hva
    have homa : ContDiffAt ℝ ∞ (fun y => ‖torusThickInvV y‖⁻¹ • torusThickInvV y) z :=
      (hvna.inv (norm_ne_zero_iff.mpr hvne)).smul hva
    have ⟨hθn, hφn⟩ := ft03c2_torusThickInv_norm hz.1.1
    have homn : ‖‖torusThickInvV z‖⁻¹ • torusThickInvV z‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvne)]
    have hsq_a : ContDiffAt ℝ ∞ (fun y => ‖torusThickInvTheta y - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi y - torusBaseE0‖ ^ 2) z := by
      let fsq : Euc2 → ℝ := fun u => (u 0) ^ 2 + (u 1) ^ 2
      have hfsq : ContDiff ℝ ∞ fsq :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
      have heq : (fun y => ‖torusThickInvTheta y - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi y - torusBaseE0‖ ^ 2) =
          fun y => fsq (torusThickInvTheta y - torusBaseE0) + fsq (torusThickInvPhi y - torusBaseE0) := by
        funext y; simp [fsq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      rw [heq]
      exact (hfsq.contDiffAt.comp z (hθa.sub contDiffAt_const)).add
        (hfsq.contDiffAt.comp z (hφa.sub contDiffAt_const))
    have hcs : ContDiffAt ℝ ∞ (fun y => χs (torusThickInvTheta y) (torusThickInvPhi y)) z :=
      Real.smoothTransition.contDiff.contDiffAt.comp z ((hsq_a.sub contDiffAt_const).div_const δ_seam)
    have hcA := (ft03c2b_contDiffAt_sqCutoff hslo hsh hshi hφn (by rwa [norm_neg])).comp z (hφa.prodMk homa.neg)
    have hcB := (ft03c2b_contDiffAt_sqCutoff hslo hsh hshi hθn homn).comp z (hθa.prodMk homa)
    exact (((hcs.mul hcA).mul hcB).congr_of_eventuallyEq (by
      filter_upwards [hUv_o.mem_nhds hz] with y hy
      dsimp [χang]
      rw [if_neg (norm_pos_iff.mp (by have hy2 : ε_r / 8 < ‖torusThickInvV y‖ := hy.1.2; linarith))])).contDiffWithinAt
  have hH_cd : ContDiff ℝ ∞ H := contDiff_iff_contDiffAt.mpr fun z => by
    by_cases hzv : z ∈ U_v
    · have ⟨hθc, hφc, hvc⟩ := ft03c2_contDiffOn_torusThickInv
      have hθa := hθc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hzv.1.1)
      have hφa := hφc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hzv.1.1)
      have hva := hvc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hzv.1.1)
      have hrc := (ft03c2_contDiff_rc2D (by positivity) hψ_cd hψ_lo).contDiffAt.comp z
        ((hχ_cd_on.contDiffAt (hUv_o.mem_nhds hzv)).prodMk hva)
      exact (ft03c2_contDiff_torusThickMap.contDiffAt.comp z ((hθa.prodMk hφa).prodMk hrc)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hUv_o.mem_nhds hzv) fun y hy => by dsimp [H]; rw [if_pos hy.1.1])
    · exact contDiffAt_id.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hKT2_cpt.isClosed.isOpen_compl.mem_nhds fun hk =>
          hzv ⟨⟨hk.1, show ε_r / 8 < ‖torusThickInvV z‖ by linarith [hk.2.1]⟩,
               show ‖torusThickInvV z‖ < 7 / 4 by linarith [hk.2.2.1]⟩) hH_id)
  have hH_coords {z : Euc4} (hz : z ∈ torusThickOpenDom) (hv2 : ‖torusThickInvV z‖ < 2) :
      H z ∈ torusThickOpenDom ∧
      torusThickInvTheta (H z) = torusThickInvTheta z ∧
      torusThickInvPhi (H z) = torusThickInvPhi z ∧
      torusThickInvV (H z) =
        ft03c2_rc2D ψ (χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z))
          (torusThickInvV z) := by
    have ⟨hθn, hφn⟩ := ft03c2_torusThickInv_norm hz
    let v' := ft03c2_rc2D ψ (χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z))
      (torusThickInvV z)
    have hv'2 : ‖v'‖ < 2 := by
      rw [ft03c2_rc2D_norm hψ_sm hψ0 (hχ_bnd _ _ _)]
      have hψl : ψ ‖torusThickInvV z‖ < 2 := by
        calc ψ ‖torusThickInvV z‖ < ψ 2 := hψ_sm hv2
          _ = 2 := hψ_hi 2 (by linarith)
      have hb := hχ_bnd (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z)
      have hmax : (1 - χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z)) * ‖torusThickInvV z‖ +
          χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z) * ψ ‖torusThickInvV z‖ ≤
          max ‖torusThickInvV z‖ (ψ ‖torusThickInvV z‖) := by
        nlinarith [le_max_left ‖torusThickInvV z‖ (ψ ‖torusThickInvV z‖),
          le_max_right ‖torusThickInvV z‖ (ψ ‖torusThickInvV z‖), hb.1, hb.2]
      exact lt_of_le_of_lt hmax (max_lt hv2 hψl)
    have hHz : H z = torusThickMap (torusThickInvTheta z) (torusThickInvPhi z) v' := by
      dsimp [H]; rw [if_pos hz]
    have hi := ft03c2_torusThickInv_leftInverse hθn hφn hv'2
    exact ⟨hHz ▸ ft03c2_torusThickMap_mem_openDom hθn hφn hv'2,
      hHz ▸ hi.1, hHz ▸ hi.2.1, hHz ▸ hi.2.2⟩
  have hH_in_KT2 {z : Euc4} (hz : z ∈ K_T2) : H z ∈ K_T2 := by
    have hc := hH_coords hz.1 (by linarith [hz.2.2.1])
    have hvne : torusThickInvV z ≠ 0 := norm_pos_iff.mp (by linarith [hz.2.1])
    have hu := ft03c2_rc2D_unit hψ_sm hψ0 (hχ_bnd (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z)) hvne
    have hnorm : ‖torusThickInvV (H z)‖ =
        (1 - χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z)) * ‖torusThickInvV z‖ +
        χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z) * ψ ‖torusThickInvV z‖ := by
      rw [hc.2.2.2]; exact ft03c2_rc2D_norm hψ_sm hψ0 (hχ_bnd _ _ _) (torusThickInvV z)
    have hb := hχ_bnd (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z)
    have hlo : ε_r / 4 ≤ ‖torusThickInvV (H z)‖ := by
      rw [hnorm]
      have : ε_r / 4 ≤ ψ ‖torusThickInvV z‖ := by
        rw [← hψ_lo (ε_r / 4) le_rfl]; exact hψ_sm.monotone hz.2.1
      nlinarith [hb.1, hb.2, hz.2.1]
    have hhi : ‖torusThickInvV (H z)‖ ≤ R_r := by
      rw [hnorm]
      have : ψ ‖torusThickInvV z‖ ≤ R_r := by
        rw [← hψ_hi R_r le_rfl]; exact hψ_sm.monotone hz.2.2.1
      nlinarith [hb.1, hb.2, hz.2.2.1]
    have hvp' : 0 < ‖torusThickInvV (H z)‖ := by linarith
    have hv0_eq : (torusThickInvV (H z)) 0 =
        (‖torusThickInvV (H z)‖ * ‖torusThickInvV z‖⁻¹) * (torusThickInvV z) 0 := by
      have := congrArg (fun w : Euc2 => (‖torusThickInvV (H z)‖ • w) 0) (hc.2.2.2 ▸ hu)
      simp only [smul_smul, mul_inv_cancel₀ hvp'.ne', one_smul, PiLp.smul_apply, smul_eq_mul] at this
      exact this
    have hsc_pos : 0 < ‖torusThickInvV (H z)‖ * ‖torusThickInvV z‖⁻¹ :=
      mul_pos hvp' (inv_pos.mpr (by linarith [hz.2.1]))
    refine ⟨hc.1, hlo, hhi, by rw [hc.2.1, hc.2.2.1]; exact hz.2.2.2.1, ?_, ?_⟩
    · rintro ⟨h1, h2, h3, h4⟩; apply hz.2.2.2.2.1
      rw [hc.2.2.1] at h1 h3; rw [← hc.2.2.2] at hu; rw [hu] at h4
      exact ⟨h1, (mul_pos_iff_of_pos_left hsc_pos).mp (hv0_eq ▸ h2), h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩; apply hz.2.2.2.2.2
      rw [hc.2.1] at h1 h3; rw [← hc.2.2.2] at hu; rw [hu] at h4
      exact ⟨h1, by nlinarith [hv0_eq, h2, hsc_pos], h3, h4⟩
  have hH_bij : Bijective H := by
    constructor
    · intro z₁ z₂ hEq
      by_cases h1 : z₁ ∈ K_T2 <;> by_cases h2 : z₂ ∈ K_T2
      · have c1 := hH_coords h1.1 (by linarith [h1.2.2.1])
        have c2 := hH_coords h2.1 (by linarith [h2.2.2.1])
        have hθe : torusThickInvTheta z₁ = torusThickInvTheta z₂ := by rw [← c1.2.1, ← c2.2.1, hEq]
        have hφe : torusThickInvPhi z₁ = torusThickInvPhi z₂ := by rw [← c1.2.2.1, ← c2.2.2.1, hEq]
        have hve : torusThickInvV z₁ = torusThickInvV z₂ := by
          have := c1.2.2.2.symm.trans ((congrArg torusThickInvV hEq).trans c2.2.2.2)
          rw [hθe, hφe] at this
          exact (ft03c2_rc2D_radInv_bij hψ_sm hψ0 hblend (hχ_bnd _ _) (hχ_rad _ _)).1 this
        rw [← torusThickMap_rightInverse h1.1, ← torusThickMap_rightInverse h2.1, hθe, hφe, hve]
      · rw [hH_id z₂ h2] at hEq; exact absurd (hEq ▸ hH_in_KT2 h1) h2
      · rw [hH_id z₁ h1] at hEq; exact absurd (hEq.symm ▸ hH_in_KT2 h2) h1
      · rwa [hH_id z₁ h1, hH_id z₂ h2] at hEq
    · intro y
      by_cases hy : y ∈ K_T2
      · have ⟨hθn, hφn⟩ := ft03c2_torusThickInv_norm hy.1
        obtain ⟨v, hv⟩ := (ft03c2_rc2D_radInv_bij hψ_sm hψ0 hblend
          (hχ_bnd (torusThickInvTheta y) (torusThickInvPhi y))
          (hχ_rad (torusThickInvTheta y) (torusThickInvPhi y))).2 (torusThickInvV y)
        have hv' : ft03c2_rc2D ψ (χang (torusThickInvTheta y) (torusThickInvPhi y) v) v = torusThickInvV y := hv
        have hv_le : ‖v‖ ≤ R_r := by
          by_contra hgt; push Not at hgt
          rw [ft03c2_rc2D_eq_self_of_psi_eq (hψ_hi _ hgt.le)] at hv'
          linarith [show ‖v‖ = ‖torusThickInvV y‖ from congrArg norm hv', hy.2.2.1]
        let z := torusThickMap (torusThickInvTheta y) (torusThickInvPhi y) v
        have hdom := ft03c2_torusThickMap_mem_openDom hθn hφn (by linarith)
        have hi := ft03c2_torusThickInv_leftInverse hθn hφn (by linarith)
        refine ⟨z, ?_⟩
        dsimp [H]; rw [if_pos hdom, hi.1, hi.2.1, hi.2.2, hv']; exact torusThickMap_rightInverse hy.1
      · exact ⟨y, hH_id y hy⟩
  have hH_fd (z : Euc4) : Bijective (fderiv ℝ H z) := by
    by_cases hzk : z ∈ K_T2
    · have hzv : z ∈ U_v :=
        ⟨⟨hzk.1, show ε_r / 8 < ‖torusThickInvV z‖ by linarith [hzk.2.1]⟩,
         show ‖torusThickInvV z‖ < 7 / 4 by linarith [hzk.2.2.1]⟩
      have ⟨hθc, hφc, hvc⟩ := ft03c2_contDiffOn_torusThickInv
      have hinj : Injective (fderiv ℝ H z) := fun a b hab => by
        let dz : Euc4 := a - b
        have hdz0 : fderiv ℝ H z dz = 0 := by simp [dz, map_sub, hab]
        let γ : ℝ → Euc4 := fun t => z + t • dz
        have hγ0 : γ 0 = z := by simp [γ]
        have hγ_d : HasDerivAt γ dz 0 := by simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const dz).const_add z
        have hHγ0 : HasDerivAt (fun t => H (γ t)) 0 0 := by
          have hc := ft03c2_comp_hasDerivAt_eq (hH_cd.differentiable (by simp) z).hasFDerivAt hγ_d hγ0
          rwa [hdz0] at hc
        have hev : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U_v :=
          hγ_d.continuousAt.preimage_mem_nhds (hUv_o.mem_nhds (hγ0.symm ▸ hzv))
        have hHz_d : H z ∈ torusThickOpenDom := (hH_in_KT2 hzk).1
        have hθ_d0 : HasDerivAt (fun t => torusThickInvTheta (γ t)) 0 0 := by
          have hc := ft03c2_comp_hasDerivAt_eq
            ((hθc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hHz_d)).differentiableAt (by simp)).hasFDerivAt
            hHγ0 (congrArg H hγ0)
          rw [map_zero] at hc
          exact hc.congr_of_eventuallyEq (hev.mono fun t ht => (hH_coords ht.1.1 (by have : ‖torusThickInvV (γ t)‖ < 7 / 4 := ht.2; linarith)).2.1.symm)
        have hφ_d0 : HasDerivAt (fun t => torusThickInvPhi (γ t)) 0 0 := by
          have hc := ft03c2_comp_hasDerivAt_eq
            ((hφc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hHz_d)).differentiableAt (by simp)).hasFDerivAt
            hHγ0 (congrArg H hγ0)
          rw [map_zero] at hc
          exact hc.congr_of_eventuallyEq (hev.mono fun t ht => (hH_coords ht.1.1 (by have : ‖torusThickInvV (γ t)‖ < 7 / 4 := ht.2; linarith)).2.2.1.symm)
        have hrc_d0 : HasDerivAt (fun t => ft03c2_rc2D ψ
            (χang (torusThickInvTheta (γ t)) (torusThickInvPhi (γ t)) (torusThickInvV (γ t)))
            (torusThickInvV (γ t))) 0 0 := by
          have hc := ft03c2_comp_hasDerivAt_eq
            ((hvc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hHz_d)).differentiableAt (by simp)).hasFDerivAt
            hHγ0 (congrArg H hγ0)
          rw [map_zero] at hc
          exact hc.congr_of_eventuallyEq (hev.mono fun t ht => (hH_coords ht.1.1 (by have : ‖torusThickInvV (γ t)‖ < 7 / 4 := ht.2; linarith)).2.2.2.symm)
        let dv : Euc2 := fderiv ℝ torusThickInvV z dz
        have hdv_def : HasDerivAt (fun t => torusThickInvV (γ t)) dv 0 :=
          ft03c2_comp_hasDerivAt_eq
            ((hvc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hzk.1)).differentiableAt (by simp)).hasFDerivAt
            hγ_d hγ0
        let p0 : (Euc2 × Euc2) × Euc2 := ((torusThickInvTheta z, torusThickInvPhi z), torusThickInvV z)
        let G3 : (Euc2 × Euc2) × Euc2 → Euc2 := fun p => ft03c2_rc2D ψ (χang p.1.1 p.1.2 p.2) p.2
        have hG3_cd : ContDiffAt ℝ ∞ G3 p0 := by
          have ⟨hθn, hφn⟩ := ft03c2_torusThickInv_norm hzk.1
          have hvne : torusThickInvV z ≠ 0 := norm_pos_iff.mp (by linarith [hzk.2.1])
          have hvn : ContDiffAt ℝ ∞ (fun p : (Euc2 × Euc2) × Euc2 => ‖p.2‖) p0 :=
            (contDiffAt_norm ℝ (n := ∞) hvne).comp p0 contDiffAt_snd
          have hom : ContDiffAt ℝ ∞ (fun p : (Euc2 × Euc2) × Euc2 => ‖p.2‖⁻¹ • p.2) p0 :=
            (hvn.inv (norm_ne_zero_iff.mpr hvne)).smul contDiffAt_snd
          have homn : ‖‖torusThickInvV z‖⁻¹ • torusThickInvV z‖ = 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvne)]
          let fsq : Euc2 → ℝ := fun u => (u 0) ^ 2 + (u 1) ^ 2
          have hfsq : ContDiff ℝ ∞ fsq :=
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
              ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
          have hcs : ContDiffAt ℝ ∞ (fun p : (Euc2 × Euc2) × Euc2 => χs p.1.1 p.1.2) p0 := by
            have heq : (fun p : (Euc2 × Euc2) × Euc2 => χs p.1.1 p.1.2) = fun p =>
                Real.smoothTransition ((fsq (p.1.1 - torusBaseE0) + fsq (p.1.2 - torusBaseE0) - (1 / 16 + δ_seam)) / δ_seam) := by
              funext p; simp [χs, fsq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            rw [heq]
            exact Real.smoothTransition.contDiff.contDiffAt.comp p0
              ((((hfsq.contDiffAt.comp p0 ((contDiffAt_fst.comp p0 contDiffAt_fst).sub contDiffAt_const)).add
                (hfsq.contDiffAt.comp p0 ((contDiffAt_snd.comp p0 contDiffAt_fst).sub contDiffAt_const))).sub
                  contDiffAt_const).div_const δ_seam)
          have hcA := (ft03c2b_contDiffAt_sqCutoff hslo hsh hshi hφn (by rwa [norm_neg])).comp p0
            ((contDiffAt_snd.comp p0 contDiffAt_fst).prodMk hom.neg)
          have hcB := (ft03c2b_contDiffAt_sqCutoff hslo hsh hshi hθn homn).comp p0
            ((contDiffAt_fst.comp p0 contDiffAt_fst).prodMk hom)
          have hχa : ContDiffAt ℝ ∞ (fun p : (Euc2 × Euc2) × Euc2 => χang p.1.1 p.1.2 p.2) p0 :=
            ((hcs.mul hcA).mul hcB).congr_of_eventuallyEq
              (Filter.eventually_of_mem ((isOpen_ne.preimage continuous_snd).mem_nhds hvne) fun p hp => by
                dsimp [χang]; rw [if_neg hp])
          exact (ft03c2_contDiff_rc2D (by positivity) hψ_cd hψ_lo).contDiffAt.comp p0 (hχa.prodMk contDiffAt_snd)
        have hG3_d := (hG3_cd.differentiableAt (by simp)).hasFDerivAt
        have hc1 := ft03c2_comp_hasDerivAt_eq hG3_d ((hθ_d0.prodMk hφ_d0).prodMk hdv_def)
          (by simp [p0, hγ0])
        have hval : fderiv ℝ G3 p0 ((0, 0), dv) = 0 := hc1.unique hrc_d0
        have hlin : HasDerivAt (fun t : ℝ => ((torusThickInvTheta z, torusThickInvPhi z), torusThickInvV z + t • dv))
            ((0, 0), dv) 0 :=
          ((hasDerivAt_const (0 : ℝ) _).prodMk (hasDerivAt_const (0 : ℝ) _)).prodMk
            (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dv).const_add (torusThickInvV z))
        have hrc_d1 : HasDerivAt (fun t : ℝ => ft03c2_rc2D ψ
            (χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z + t • dv))
            (torusThickInvV z + t • dv)) 0 (0 : ℝ) := by
          have hc2 := ft03c2_comp_hasDerivAt_eq hG3_d hlin (by simp [p0])
          rw [hval] at hc2; exact hc2
        have hdv0 : dv = 0 :=
          ft03c2_rc2D_radInv_deriv_inj hc0 (by positivity) hψ_deriv hη_ge hψ_sm hψ0 hψ_lo
            (hχ_bnd _ _) (hχ_rad _ _) hrc_d1
        have hv_d0 : HasDerivAt (fun t => torusThickInvV (γ t)) 0 0 := hdv0 ▸ hdv_def
        have hγ_d0 : HasDerivAt γ 0 0 := by
          have hc := ft03c2_comp_hasDerivAt_eq
            (ft03c2_contDiff_torusThickMap.differentiable (by simp) _).hasFDerivAt
            ((hθ_d0.prodMk hφ_d0).prodMk hv_d0) rfl
          rw [show ((0, 0), 0) = (0 : (Euc2 × Euc2) × Euc2) from rfl, map_zero] at hc
          exact hc.congr_of_eventuallyEq (hev.mono fun t ht => (torusThickMap_rightInverse ht.1.1).symm)
        exact sub_eq_zero.mp (hγ_d.unique hγ_d0)
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    · have hev : H =ᶠ[𝓝 z] id :=
        Filter.eventually_of_mem (hKT2_cpt.isClosed.isOpen_compl.mem_nhds hzk) hH_id
      rw [hev.fderiv_eq, fderiv_id]; exact bijective_id
  obtain ⟨Φ_c, hΦc_eq, _, _, hΦci_out, _⟩ :=
    p1bStep3_lift_openEmb_diffeo hW_o hKT2_cpt hK_sub_W hFW_o hF_cd hinv_cd hleft hright
      hH_cd hH_bij (fun z _ => hH_fd z) hH_id
  refine ⟨Φ_c.symm, hΦci_out, ?_⟩
  intro y θ φ v hθn hφn hv1 hzW hds hnA hnB hΦy
  let z := torusThickMap θ φ v
  have hdom := ft03c2_torusThickMap_mem_openDom hθn hφn (show ‖v‖ < 2 by linarith)
  have hi := ft03c2_torusThickInv_leftInverse hθn hφn (show ‖v‖ < 2 by linarith)
  by_cases hv_sm : ‖v‖ < ε_r
  · by_cases hzk : z ∈ K_T2
    · have hy : y = F (H z) := by
        have := congrArg Φ_c hΦy; rw [ft03c2_apply_symm Φ_c, hΦc_eq z (hK_sub_W hzk)] at this; exact this
      have hc := hH_coords hdom (by rw [hi.2.2]; linarith)
      have hvne : v ≠ 0 := norm_pos_iff.mp (by
        have h1 : ε_r / 4 ≤ ‖torusThickInvV z‖ := hzk.2.1; rw [hi.2.2] at h1; linarith)
      have hχ1 : χang θ φ v = 1 := by
        dsimp [χang]; rw [if_neg hvne]
        have h1 : χs θ φ = 1 := Real.smoothTransition.one_of_one_le ((one_le_div hδ0).mpr (by linarith))
        have h2 : ft03c2b_sqCutoff s_lo s_hi φ (-(‖v‖⁻¹ • v)) = 1 :=
          ft03c2b_sqCutoff_one hslo hsh fun ⟨ha, hb, hc', hd'⟩ => hnA ⟨ha, by
            simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at hb
            have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hvne
            exact (mul_pos_iff_of_pos_left (inv_pos.mpr hvp)).mp (by linarith), hc', hd'⟩
        have h3 : ft03c2b_sqCutoff s_lo s_hi θ (‖v‖⁻¹ • v) = 1 :=
          ft03c2b_sqCutoff_one hslo hsh fun ⟨ha, hb, hc', hd'⟩ => hnB ⟨ha, by
            simp only [PiLp.smul_apply, smul_eq_mul] at hb
            have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hvne
            nlinarith [inv_pos.mpr hvp], hc', hd'⟩
        rw [h1, h2, h3]; ring
      refine ⟨torusThickInvV (H z), ?_, ?_⟩
      · rw [hc.2.2.2, hi.1, hi.2.1, hi.2.2, hχ1, ft03c2_rc2D_norm hψ_sm hψ0 ⟨zero_le_one, le_rfl⟩]
        linarith [hψ_sm.monotone hv1]
      · rw [hy]; congr 1; exact (torusThickMap_rightInverse hc.1).symm.trans (by rw [hc.2.1, hc.2.2.1, hi.1, hi.2.1])
    · have hy : y = F z := by
        have := congrArg Φ_c hΦy; rw [ft03c2_apply_symm Φ_c, hΦc_eq z hzW, hH_id z hzk] at this; exact this
      exact ⟨v, hv_sm, hy⟩
  · push Not at hv_sm
    have hzK : z ∈ K_T2 := by
      refine ⟨hdom, by rw [hi.2.2]; linarith, by rw [hi.2.2]; linarith,
        by rw [hi.1, hi.2.1]; linarith, ?_, ?_⟩
      · rw [hi.2.1, hi.2.2]; rintro ⟨h1, h2, h3, h4⟩; exact hnA ⟨h1, h2, h3.trans hsh, h4.trans hsh⟩
      · rw [hi.1, hi.2.2]; rintro ⟨h1, h2, h3, h4⟩; exact hnB ⟨h1, h2, h3.trans hsh, h4.trans hsh⟩
    have hy : y = F (H z) := by
      have := congrArg Φ_c hΦy; rw [ft03c2_apply_symm Φ_c, hΦc_eq z (hK_sub_W hzK)] at this; exact this
    have hc := hH_coords hdom (by rw [hi.2.2]; linarith)
    have hvne : v ≠ 0 := norm_pos_iff.mp (by linarith)
    have hχ1 : χang θ φ v = 1 := by
      dsimp [χang]; rw [if_neg hvne]
      have h1 : χs θ φ = 1 := Real.smoothTransition.one_of_one_le ((one_le_div hδ0).mpr (by linarith))
      have h2 : ft03c2b_sqCutoff s_lo s_hi φ (-(‖v‖⁻¹ • v)) = 1 :=
        ft03c2b_sqCutoff_one hslo hsh fun ⟨ha, hb, hc', hd'⟩ => hnA ⟨ha, by
          simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at hb
          exact (mul_pos_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr hvne))).mp (by linarith), hc', hd'⟩
      have h3 : ft03c2b_sqCutoff s_lo s_hi θ (‖v‖⁻¹ • v) = 1 :=
        ft03c2b_sqCutoff_one hslo hsh fun ⟨ha, hb, hc', hd'⟩ => hnB ⟨ha, by
          simp only [PiLp.smul_apply, smul_eq_mul] at hb
          nlinarith [inv_pos.mpr (norm_pos_iff.mpr hvne)], hc', hd'⟩
      rw [h1, h2, h3]; ring
    refine ⟨torusThickInvV (H z), ?_, ?_⟩
    · rw [hc.2.2.2, hi.1, hi.2.1, hi.2.2, hχ1, ft03c2_rc2D_norm hψ_sm hψ0 ⟨zero_le_one, le_rfl⟩]
      linarith [hψ_sm.monotone hv1]
    · rw [hy]; congr 1; exact (torusThickMap_rightInverse hc.1).symm.trans (by rw [hc.2.1, hc.2.2.1, hi.1, hi.2.1])

end TorusSlabAndSqExpel

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_avoid_smooth1DCurves_keeping_compact
#print axioms Poincare4DModern.Core.p1bStep3_torus_clear_A_slab_diffeo
#print axioms Poincare4DModern.Core.p1bStep3_torus_clear_B_slab_diffeo
#print axioms Poincare4DModern.Core.p1bStep3_torus_clear_AB_slabs
#print axioms Poincare4DModern.Core.p1bStep3_exists_torus_squareRadialExpel
