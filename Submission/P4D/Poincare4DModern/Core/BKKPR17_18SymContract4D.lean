import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18AsymContract4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Chapters 17–18 — Smooth Symmetric Contraction (`BKKPR17_18SymContract4D`)

Implements **genuine smooth 4D symmetric contraction** of any `SmoothModelSurfaceStage4D b`
along BOTH dual cap families `C_A j, C_B j` (Freedman–Quinn §2.3 / BKKPR §15.2.5):
1. **Part 1 — Normal-Bundle Thinning (`thinNormalMap4D`, `SmoothCap4D.thinNormal`)**:
   Arbitrarily thins the normal `D²` fiber of any `SmoothCap4D b` over `{‖u‖ ≤ r₀}` while fixing
   the outer collar `{‖u‖ ≥ (1 + r₀)/2}` and core `{v = 0}` identically.
2. **Part 2 — Flat-Top Inverted-U Arch Frenet Tube (`archAngle`, `archR0`, `archS0`, `archFrenet2D`)**:
   A `C^∞` 180° arch curve constant (`archAngle = π/2`) on `[3/8, 5/8]` so its roof is flat
   horizontal at `v₀ = -1/2`, with endpoints matching `basisB (-ε)` and `basisB (+ε)` at `t = 0, 1`.
3. **Part 3 — Blended Normal Fiber (`archV2D`) & Punctured Arch Cap (`torusRoofCapB4D`)**:
   Smoothly blends the polar `basisB` framing at `t = 0, 1` to flat Cartesian `(-r, c_s * v₁)` on
   the flat roof `[1/4, 3/4]`, proving global injectivity and bijective differential, and glues
   two parallel `C_B` caps via `glueCapsIntoPuncturedBase4D`.
4. **Part 4 — 3-Hole Symmetric Contraction (`contractPuncturedTorusSym`, `symmetricContractSurfaceStage`)**:
   Glues `C_A^-`, `C_A^+`, and the vertically tubed arch cap `D_roof_tubed` (carrying `C_B^-`, `C_B^+`)
   into `torusPantsBase4D` in a single `m = 3` call to `glueCapsIntoPuncturedBase4D`, and exports
   the exact open push-off escape channels at `{α = 0, v₀ = -3/4}` (for pushing `Y` off `C_A`) and
   `{φ = torusAntiE0, v₀ = -1/4}` (for pushing `Y'` off `C_B`)!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology

/-! ## Part 1 — Smooth Normal-Bundle Thinning (`thinNormalMap4D`, `SmoothCap4D.thinNormal`) -/

section SmoothNormalThinning

/-- Smooth radial normal-scaling factor equal to `ρ` on `(-∞, r₀]` and `1` on `[(1 + r₀) / 2, ∞)`. -/
def thinNormalScale (ρ r₀ r : ℝ) : ℝ :=
  ρ + (1 - ρ) * Real.smoothTransition ((r - r₀) / ((1 - r₀) / 2))

lemma contDiff_thinNormalScale (ρ r₀ : ℝ) : ContDiff ℝ ∞ (thinNormalScale ρ r₀) :=
  contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))

lemma thinNormalScale_eq_rho {ρ r₀ r : ℝ} (hr1 : r₀ < 1) (hr : r ≤ r₀) :
    thinNormalScale ρ r₀ r = ρ := by
  unfold thinNormalScale
  have hle : (r - r₀) / ((1 - r₀) / 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero, add_zero]

lemma thinNormalScale_eq_one {ρ r₀ r : ℝ} (hr1 : r₀ < 1) (hr : (1 + r₀) / 2 ≤ r) :
    thinNormalScale ρ r₀ r = 1 := by
  unfold thinNormalScale
  have hge : 1 ≤ (r - r₀) / ((1 - r₀) / 2) := (one_le_div (by linarith)).mpr (by linarith)
  rw [Real.smoothTransition.one_of_one_le hge, mul_one]; ring

lemma thinNormalScale_bounds {ρ r₀ : ℝ} (hρ1 : ρ ≤ 1) (r : ℝ) :
    ρ ≤ thinNormalScale ρ r₀ r ∧ thinNormalScale ρ r₀ r ≤ 1 := by
  unfold thinNormalScale
  have h0 := Real.smoothTransition.nonneg ((r - r₀) / ((1 - r₀) / 2))
  have h1 := Real.smoothTransition.le_one ((r - r₀) / ((1 - r₀) / 2))
  constructor <;> nlinarith

/-- Global `C^∞` 4D diffeomorphism `(u, v) ↦ (u, thinNormalScale ρ r₀ ‖u‖ • v)` thinning the
normal `v`-fiber to radius `ρ` on `{‖u‖ ≤ r₀}` while fixing `{‖u‖ ≥ (1 + r₀)/2}` and `{v = 0}`! -/
def thinNormalMap4D (ρ r₀ : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, thinNormalScale ρ r₀ ‖(euc4ToEuc2Prod z).1‖ • (euc4ToEuc2Prod z).2)

/-- Explicit smooth inverse of `thinNormalMap4D`. -/
def thinNormalInv4D (ρ r₀ : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (thinNormalScale ρ r₀ ‖(euc4ToEuc2Prod z).1‖)⁻¹ • (euc4ToEuc2Prod z).2)

lemma thinNormalMap4D_eq_scaleV4D_of_le {ρ r₀ : ℝ} (hr1 : r₀ < 1) {z : Euc4}
    (hz : ‖(euc4ToEuc2Prod z).1‖ ≤ r₀) :
    thinNormalMap4D ρ r₀ z = scaleV4D ρ z := by
  unfold thinNormalMap4D scaleV4D
  rw [thinNormalScale_eq_rho hr1 hz]

lemma thinNormalMap4D_eq_id_of_ge {ρ r₀ : ℝ} (hr1 : r₀ < 1) {z : Euc4}
    (hz : (1 + r₀) / 2 ≤ ‖(euc4ToEuc2Prod z).1‖) :
    thinNormalMap4D ρ r₀ z = z := by
  unfold thinNormalMap4D
  rw [thinNormalScale_eq_one hr1 hz, one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]

lemma thinNormalMap4D_core {ρ r₀ : ℝ} (u : Euc2) :
    thinNormalMap4D ρ r₀ (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
  simp [thinNormalMap4D, euc4ToEuc2Prod_euc2ProdToEuc4]

lemma thinNormalMap4D_leftInv {ρ r₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (z : Euc4) :
    thinNormalInv4D ρ r₀ (thinNormalMap4D ρ r₀ z) = z := by
  unfold thinNormalInv4D thinNormalMap4D
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hpos : 0 < thinNormalScale ρ r₀ ‖(euc4ToEuc2Prod z).1‖ :=
    lt_of_lt_of_le hρ0 (thinNormalScale_bounds hρ1 _).1
  rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]

lemma thinNormalMap4D_rightInv {ρ r₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (z : Euc4) :
    thinNormalMap4D ρ r₀ (thinNormalInv4D ρ r₀ z) = z := by
  unfold thinNormalInv4D thinNormalMap4D
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hpos : 0 < thinNormalScale ρ r₀ ‖(euc4ToEuc2Prod z).1‖ :=
    lt_of_lt_of_le hρ0 (thinNormalScale_bounds hρ1 _).1
  rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]

lemma contDiff_thinNormalMap4D {ρ r₀ : ℝ} (hr0 : 0 < r₀) (hr1 : r₀ < 1) :
    ContDiff ℝ ∞ (thinNormalMap4D ρ r₀) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < r₀
  · have hopen : IsOpen {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < r₀} :=
      isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const
    have hev : thinNormalMap4D ρ r₀ =ᶠ[𝓝 z] scaleV4D ρ :=
      Filter.eventually_of_mem (hopen.mem_nhds hlt) fun w hw => thinNormalMap4D_eq_scaleV4D_of_le hr1 hw.le
    exact (contDiff_scaleV4D ρ).contDiffAt.congr_of_eventuallyEq hev
  · have hne : (euc4ToEuc2Prod z).1 ≠ 0 := norm_ne_zero_iff.mp (by linarith [not_lt.mp hlt])
    have hnorm : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖(euc4ToEuc2Prod w).1‖) z :=
      (contDiffAt_norm ℝ hne).comp z euc4FstCLM.contDiff.contDiffAt
    have hsc : ContDiffAt ℝ ∞ (fun w : Euc4 => thinNormalScale ρ r₀ ‖(euc4ToEuc2Prod w).1‖) z :=
      (contDiff_thinNormalScale ρ r₀).contDiffAt.comp z hnorm
    exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z
      (euc4FstCLM.contDiff.contDiffAt.prodMk (hsc.smul euc4SndCLM.contDiff.contDiffAt))

lemma contDiff_thinNormalInv4D {ρ r₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hr0 : 0 < r₀) (hr1 : r₀ < 1) :
    ContDiff ℝ ∞ (thinNormalInv4D ρ r₀) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < r₀
  · have hopen : IsOpen {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < r₀} :=
      isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const
    have hev : thinNormalInv4D ρ r₀ =ᶠ[𝓝 z] scaleV4D ρ⁻¹ :=
      Filter.eventually_of_mem (hopen.mem_nhds hlt) fun w hw => by
        unfold thinNormalInv4D scaleV4D; rw [thinNormalScale_eq_rho hr1 hw.le]
    exact (contDiff_scaleV4D ρ⁻¹).contDiffAt.congr_of_eventuallyEq hev
  · have hne : (euc4ToEuc2Prod z).1 ≠ 0 := norm_ne_zero_iff.mp (by linarith [not_lt.mp hlt])
    have hnorm : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖(euc4ToEuc2Prod w).1‖) z :=
      (contDiffAt_norm ℝ hne).comp z euc4FstCLM.contDiff.contDiffAt
    have hsc : ContDiffAt ℝ ∞ (fun w : Euc4 => thinNormalScale ρ r₀ ‖(euc4ToEuc2Prod w).1‖) z :=
      (contDiff_thinNormalScale ρ r₀).contDiffAt.comp z hnorm
    have hpos : thinNormalScale ρ r₀ ‖(euc4ToEuc2Prod z).1‖ ≠ 0 :=
      (lt_of_lt_of_le hρ0 (thinNormalScale_bounds hρ1 _).1).ne'
    exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z
      (euc4FstCLM.contDiff.contDiffAt.prodMk ((hsc.inv hpos).smul euc4SndCLM.contDiff.contDiffAt))

lemma thinNormalMap4D_bijective_fderiv {ρ r₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hr0 : 0 < r₀) (hr1 : r₀ < 1) (z : Euc4) :
    Function.Bijective (fderiv ℝ (thinNormalMap4D ρ r₀) z) := by
  have hcomp : thinNormalInv4D ρ r₀ ∘ thinNormalMap4D ρ r₀ = id := funext (thinNormalMap4D_leftInv hρ0 hρ1)
  have hfd : (fderiv ℝ (thinNormalInv4D ρ r₀) (thinNormalMap4D ρ r₀ z)).comp
      (fderiv ℝ (thinNormalMap4D ρ r₀) z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z ((contDiff_thinNormalInv4D hρ0 hρ1 hr0 hr1).differentiable (by simp) _)
      ((contDiff_thinNormalMap4D hr0 hr1).differentiable (by simp) _), hcomp, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (thinNormalMap4D ρ r₀) z) := fun a b hab => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hfd
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hfd
    calc a = (fderiv ℝ (thinNormalInv4D ρ r₀) (thinNormalMap4D ρ r₀ z))
              ((fderiv ℝ (thinNormalMap4D ρ r₀) z) a) := by simpa using ha.symm
      _ = (fderiv ℝ (thinNormalInv4D ρ r₀) (thinNormalMap4D ρ r₀ z))
              ((fderiv ℝ (thinNormalMap4D ρ r₀) z) b) := by rw [hab]
      _ = b := by simpa using hb
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- **Smooth Normal-Bundle Thinning of `SmoothCap4D b`**:
Thins the normal `D²` fiber of `C` to radius `ρ ∈ (0, 1]` over `{‖u‖ ≤ r₀}` while fixing the
core `{v = 0}` and the outer collar `{(1 + r₀)/2 ≤ ‖u‖ ≤ 1}` (and hence `b`) identically! -/
def SmoothCap4D.thinNormal
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {ρ r₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hr0 : 0 < r₀) (hr1 : r₀ < 1) : SmoothCap4D b := by
  let T : Euc4 → Euc4 := thinNormalMap4D ρ r₀
  let hT_cd : ContDiff ℝ ∞ T := contDiff_thinNormalMap4D hr0 hr1
  let mapH : StandardHandle → StandardHandle := fun p =>
    let s : ℝ := thinNormalScale ρ r₀ ‖(p.1 : Euc2)‖
    (p.1, ⟨s • p.2.1, by
      have hs0 : 0 ≤ s := le_trans hρ0.le (thinNormalScale_bounds hρ1 _).1
      have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
  have hmapH_eq : ∀ p : StandardHandle, T (handleToEuc4 p) = handleToEuc4 (mapH p) := fun p => by
    simp [T, thinNormalMap4D, mapH, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hmapH_cont : Continuous mapH := by
    refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
    have hsc : Continuous (fun p : StandardHandle => thinNormalScale ρ r₀ ‖(p.1 : Euc2)‖) :=
      (contDiff_thinNormalScale ρ r₀).continuous.comp
        (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))
    exact hsc.smul (continuous_subtype_val.comp continuous_snd)
  have hmapH_inj : Function.Injective mapH := fun p₁ p₂ h => by
    have h1 := congrArg handleToEuc4 h
    rw [← hmapH_eq, ← hmapH_eq] at h1
    have h2 := congrArg (thinNormalInv4D ρ r₀) h1
    rw [thinNormalMap4D_leftInv hρ0 hρ1, thinNormalMap4D_leftInv hρ0 hρ1] at h2
    exact isEmbedding_handleToEuc4.injective h2
  let D : CInfFramedDisc b :=
    { framing := ⟨fun p => C.disc.framing (mapH p), C.disc.framing.continuous.comp hmapH_cont⟩
      agrees_boundary := fun p => by
        change C.disc.framing (mapH p.1) = b.map p
        have h1 : (1 + r₀) / 2 ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖ := by
          rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp p.2]; linarith
        have hmap_id : mapH p.1 = p.1 := isEmbedding_handleToEuc4.injective
          ((hmapH_eq p.1).symm.trans (thinNormalMap4D_eq_id_of_ge hr1 h1))
        rw [hmap_id]; exact C.disc.agrees_boundary p
      disjoint_K := C.disc.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨mapH p, rfl⟩)
      locally_injective := fun p => by
        obtain ⟨U, hU, hinj⟩ := C.disc.locally_injective (mapH p)
        exact ⟨mapH ⁻¹' U, hmapH_cont.continuousAt.preimage_mem_nhds hU,
          fun x hx y hy h => hmapH_inj (hinj hx hy h)⟩
      extMap := C.disc.extMap ∘ T
      contMDiff_extMap := C.disc.contMDiff_extMap.comp hT_cd.contMDiff
      extMap_eq := fun p => by
        change C.disc.extMap (T (handleToEuc4 p)) = C.disc.framing (mapH p)
        rw [hmapH_eq p, C.disc.extMap_eq] }
  refine
    { disc := D
      bij_fderiv := fun p => by
        let z := handleToEuc4 p
        have hT_diff : DifferentiableAt ℝ T z := hT_cd.differentiable (by simp) z
        have hC_diff : DifferentiableAt ℝ (chartAt Euc4 (C.disc.extMap (T z)) ∘ C.disc.extMap) (T z) := by
          let e := chartAt Euc4 (C.disc.extMap (T z))
          have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ C.disc.extMap) (T z) :=
            ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (T z) C.disc.contMDiff_extMap.contMDiffAt
          exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
        have hcomp : (chartAt Euc4 (C.disc.extMap (T z)) ∘ (C.disc.extMap ∘ T)) =
            (chartAt Euc4 (C.disc.extMap (T z)) ∘ C.disc.extMap) ∘ T := rfl
        change Function.Bijective (fderiv ℝ (chartAt Euc4 (C.disc.extMap (T z)) ∘ (C.disc.extMap ∘ T)) z)
        rw [hcomp, fderiv_comp z hC_diff hT_diff]
        have hbijC : Function.Bijective (fderiv ℝ (chartAt Euc4 (C.disc.extMap (T z)) ∘ C.disc.extMap) (T z)) := by
          rw [hmapH_eq p]; exact C.bij_fderiv (mapH p)
        exact hbijC.comp (thinNormalMap4D_bijective_fderiv hρ0 hρ1 hr0 hr1 z)
      open_disj_bdy := by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hb
        have hmem : C.disc.framing (mapH p) ∈ C.disc.framing '' {r : StandardHandle | (r.1 : Euc2) ∈ OpenD2} :=
          ⟨mapH p, hp, rfl⟩
        exact Set.disjoint_left.mp C.open_disj_bdy hmem hb }

lemma SmoothCap4D.thinNormal_range_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {ρ r₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hr0 : 0 < r₀) (hr1 : r₀ < 1) :
    Set.range (C.thinNormal hρ0 hρ1 hr0 hr1).disc.framing ⊆ Set.range C.disc.framing := by
  rintro _ ⟨p, rfl⟩
  let s : ℝ := thinNormalScale ρ r₀ ‖(p.1 : Euc2)‖
  have hs0 : 0 ≤ s := le_trans hρ0.le (thinNormalScale_bounds hρ1 _).1
  have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
  let q : StandardHandle := (p.1, ⟨s • p.2.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
    nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
  exact ⟨q, rfl⟩

lemma SmoothCap4D.thinNormal_open_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {ρ r₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hr0 : 0 < r₀) (hr1 : r₀ < 1) :
    (C.thinNormal hρ0 hρ1 hr0 hr1).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
  rintro _ ⟨p, hp, rfl⟩
  let s : ℝ := thinNormalScale ρ r₀ ‖(p.1 : Euc2)‖
  have hs0 : 0 ≤ s := le_trans hρ0.le (thinNormalScale_bounds hρ1 _).1
  have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
  let q : StandardHandle := (p.1, ⟨s • p.2.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
    nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
  exact ⟨q, hp, rfl⟩

lemma SmoothCap4D.thinNormal_framing_of_le
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {ρ r₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hr0 : 0 < r₀) (hr1 : r₀ < 1) (p : StandardHandle) (hp : ‖(p.1 : Euc2)‖ ≤ r₀) :
    (C.thinNormal hρ0 hρ1 hr0 hr1).disc.framing p =
      C.disc.extMap (scaleV4D ρ (handleToEuc4 p)) := by
  rw [← (C.thinNormal hρ0 hρ1 hr0 hr1).disc.extMap_eq p]
  change C.disc.extMap (thinNormalMap4D ρ r₀ (handleToEuc4 p)) = _
  rw [thinNormalMap4D_eq_scaleV4D_of_le hr1 (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp)]

lemma SmoothCap4D.thinNormal_core_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {ρ r₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hr0 : 0 < r₀) (hr1 : r₀ < 1) (u : ClosedD2) :
    (C.thinNormal hρ0 hρ1 hr0 hr1).disc.core u = C.disc.core u := by
  change (C.thinNormal hρ0 hρ1 hr0 hr1).disc.framing (u, ⟨0, _⟩) = C.disc.framing (u, ⟨0, _⟩)
  rw [← (C.thinNormal hρ0 hρ1 hr0 hr1).disc.extMap_eq, ← C.disc.extMap_eq]
  change C.disc.extMap (thinNormalMap4D ρ r₀ (handleToEuc4 (u, ⟨0, _⟩))) = _
  rw [show handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) = euc2ProdToEuc4 (u.1, 0) from rfl,
    thinNormalMap4D_core]

end SmoothNormalThinning

/-! ## Part 2 — Flat-Top Inverted-U Arch Frenet Curve (`archAngle`, `archR0`, `archS0`, `archFrenet2D`) -/

section FlatTopArchCurve

/-- Smooth flat-top 180° arch turning angle `ψ : ℝ → [0, π]`:
- `= 0` on `(-∞, 1/8]`,
- strictly increases `0 → π/2` on `[1/8, 3/8]`,
- **CONSTANT `π/2` on `[3/8, 5/8]`** (giving an exact flat horizontal roof!),
- strictly increases `π/2 → π` on `[5/8, 7/8]`,
- `= π` on `[7/8, ∞)`, and satisfies `archAngle (1 - t) = π - archAngle t`! -/
def archAngle (t : ℝ) : ℝ :=
  (Real.pi / 2) * (symSmoothTransition (4 * t - 1 / 2) + symSmoothTransition (4 * t - 5 / 2))

lemma contDiff_archAngle : ContDiff ℝ ∞ archAngle :=
  contDiff_const.mul
    ((contDiff_symSmoothTransition.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).add
     (contDiff_symSmoothTransition.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

lemma archAngle_eq_zero {t : ℝ} (ht : t ≤ 1 / 8) : archAngle t = 0 := by
  unfold archAngle
  rw [symSmoothTransition_zero_of_nonpos (by linarith),
    symSmoothTransition_zero_of_nonpos (by linarith), add_zero, mul_zero]

lemma archAngle_eq_pi_div_two {t : ℝ} (h1 : 3 / 8 ≤ t) (h2 : t ≤ 5 / 8) :
    archAngle t = Real.pi / 2 := by
  unfold archAngle
  rw [symSmoothTransition_one_of_one_le (by linarith),
    symSmoothTransition_zero_of_nonpos (by linarith), add_zero, mul_one]

lemma archAngle_eq_pi {t : ℝ} (ht : 7 / 8 ≤ t) : archAngle t = Real.pi := by
  unfold archAngle
  rw [symSmoothTransition_one_of_one_le (by linarith),
    symSmoothTransition_one_of_one_le (by linarith)]
  ring

lemma archAngle_symm (t : ℝ) : archAngle (1 - t) = Real.pi - archAngle t := by
  unfold archAngle
  have h1 : 4 * (1 - t) - 1 / 2 = 1 - (4 * t - 5 / 2) := by ring
  have h2 : 4 * (1 - t) - 5 / 2 = 1 - (4 * t - 1 / 2) := by ring
  rw [h1, h2, symSmoothTransition_symm, symSmoothTransition_symm]; ring

lemma archAngle_bounds (t : ℝ) : 0 ≤ archAngle t ∧ archAngle t ≤ Real.pi := by
  unfold archAngle
  have b1 := symSmoothTransition_bounds (4 * t - 1 / 2)
  have b2 := symSmoothTransition_bounds (4 * t - 5 / 2)
  constructor <;> nlinarith [Real.pi_pos]

lemma archAngle_mono : Monotone archAngle := fun a b hab => by
  unfold archAngle
  have m1 := symSmoothTransition_mono (show 4 * a - 1 / 2 ≤ 4 * b - 1 / 2 by linarith)
  have m2 := symSmoothTransition_mono (show 4 * a - 5 / 2 ≤ 4 * b - 5 / 2 by linarith)
  exact mul_le_mul_of_nonneg_left (add_le_add m1 m2) (by positivity)

lemma archAngle_mem_Ioo {t : ℝ} (h1 : 1 / 8 < t) (h2 : t < 7 / 8) :
    0 < archAngle t ∧ archAngle t < Real.pi := by
  unfold archAngle
  have p1 : 0 < symSmoothTransition (4 * t - 1 / 2) := symSmoothTransition_pos_of_pos (by linarith)
  have b2 := symSmoothTransition_bounds (4 * t - 5 / 2)
  have b1 := symSmoothTransition_bounds (4 * t - 1 / 2)
  have l2 : symSmoothTransition (4 * t - 5 / 2) < 1 := symSmoothTransition_lt_one_of_lt_one (by linarith)
  constructor <;> nlinarith [Real.pi_pos]

lemma sin_archAngle_nonneg (t : ℝ) : 0 ≤ Real.sin (archAngle t) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (archAngle_bounds t).1 (archAngle_bounds t).2

lemma sin_archAngle_pos {t : ℝ} (h1 : 1 / 8 < t) (h2 : t < 7 / 8) : 0 < Real.sin (archAngle t) :=
  Real.sin_pos_of_pos_of_lt_pi (archAngle_mem_Ioo h1 h2).1 (archAngle_mem_Ioo h1 h2).2

lemma deriv_archAngle_bound : ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, |deriv archAngle t| ≤ M := by
  have hcd : ContDiff ℝ 1 archAngle := contDiff_archAngle.of_le (WithTop.coe_le_coe.mpr le_top)
  have hcont : Continuous (fun t => |deriv archAngle t|) := (hcd.continuous_deriv le_rfl).abs
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t => ?_⟩
  by_cases h1 : t < 1 / 8
  · have hev : archAngle =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds h1) fun s hs => archAngle_eq_zero hs.le
    rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_trans zero_le_one (le_max_right _ _)
  · by_cases h2 : 7 / 8 < t
    · have hev : archAngle =ᶠ[𝓝 t] fun _ => Real.pi :=
        Filter.eventually_of_mem (Ioi_mem_nhds h2) fun s hs => archAngle_eq_pi hs.le
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_trans zero_le_one (le_max_right _ _)
    · push Not at h1 h2
      have hb := hB t ⟨by linarith, by linarith⟩
      rw [Real.norm_eq_abs, abs_abs] at hb
      exact hb.trans (le_max_left _ _)

/-- Unit-speed flat-top arch horizontal coordinate `archR0 t = -∫₀ᵗ cos(archAngle u) du`. -/
def archR0 (t : ℝ) : ℝ := -∫ u in (0 : ℝ)..t, Real.cos (archAngle u)

/-- Unit-speed flat-top arch vertical coordinate `archS0 t = ∫₀ᵗ sin(archAngle u) du`. -/
def archS0 (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, Real.sin (archAngle u)

lemma hasDerivAt_archR0 (t : ℝ) : HasDerivAt archR0 (-Real.cos (archAngle t)) t := by
  have hcont : Continuous (fun u => Real.cos (archAngle u)) :=
    Real.continuous_cos.comp contDiff_archAngle.continuous
  exact (intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 t) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).neg

lemma hasDerivAt_archS0 (t : ℝ) : HasDerivAt archS0 (Real.sin (archAngle t)) t := by
  have hcont : Continuous (fun u => Real.sin (archAngle u)) :=
    Real.continuous_sin.comp contDiff_archAngle.continuous
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 t) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

lemma contDiff_archR0 : ContDiff ℝ ∞ archR0 := by
  rw [contDiff_infty]; intro n
  cases n with
  | zero => rw [Nat.cast_zero, contDiff_zero]; exact continuous_iff_continuousAt.mpr fun t => (hasDerivAt_archR0 t).continuousAt
  | succ k =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hasDerivAt_archR0 t).differentiableAt, by simp, ?_⟩
    rw [show deriv archR0 = fun t => -Real.cos (archAngle t) from funext fun t => (hasDerivAt_archR0 t).deriv]
    exact ((Real.contDiff_cos.comp contDiff_archAngle).neg).of_le (WithTop.coe_le_coe.mpr le_top)

lemma contDiff_archS0 : ContDiff ℝ ∞ archS0 := by
  rw [contDiff_infty]; intro n
  cases n with
  | zero => rw [Nat.cast_zero, contDiff_zero]; exact continuous_iff_continuousAt.mpr fun t => (hasDerivAt_archS0 t).continuousAt
  | succ k =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hasDerivAt_archS0 t).differentiableAt, by simp, ?_⟩
    rw [show deriv archS0 = fun t => Real.sin (archAngle t) from funext fun t => (hasDerivAt_archS0 t).deriv]
    exact (Real.contDiff_sin.comp contDiff_archAngle).of_le (WithTop.coe_le_coe.mpr le_top)

lemma archR0_zero : archR0 0 = 0 := by unfold archR0; simp
lemma archS0_zero : archS0 0 = 0 := by unfold archS0; simp

lemma archR0_one : archR0 1 = 0 := by
  unfold archR0
  have h1 : ∫ u in (0 : ℝ)..1, Real.cos (archAngle (1 - u)) = ∫ u in (0 : ℝ)..1, Real.cos (archAngle u) := by
    simpa using intervalIntegral.integral_comp_sub_left (fun u => Real.cos (archAngle u)) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
  have h2 : ∫ u in (0 : ℝ)..1, Real.cos (archAngle (1 - u)) = -(∫ u in (0 : ℝ)..1, Real.cos (archAngle u)) := by
    rw [intervalIntegral.integral_congr fun u _ => by rw [archAngle_symm, Real.cos_pi_sub],
      intervalIntegral.integral_neg]
  linarith

/-- Total height `archHeight := archS0 1 ∈ [1/4, 1]` of the flat-top arch curve. -/
def archHeight : ℝ := archS0 1

/-- Total depth `archDepth := -archR0 (1/2) ∈ [1/8, 3/8]` of the flat-top arch curve. -/
def archDepth : ℝ := -archR0 (1 / 2)

lemma archR0_eq_neg_of_le_eighth {t : ℝ} (ht : t ≤ 1 / 8) : archR0 t = -t := by
  unfold archR0
  have hcongr : ∫ u in (0 : ℝ)..t, Real.cos (archAngle u) = ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
    intervalIntegral.integral_congr fun u hu => by
      have hu8 : u ≤ 1 / 8 := by rcases Set.mem_uIcc.mp hu with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith
      rw [archAngle_eq_zero hu8, Real.cos_zero]
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]

lemma archS0_eq_zero_of_le_eighth {t : ℝ} (ht : t ≤ 1 / 8) : archS0 t = 0 := by
  unfold archS0
  have hcongr : ∫ u in (0 : ℝ)..t, Real.sin (archAngle u) = ∫ _ in (0 : ℝ)..t, (0 : ℝ) :=
    intervalIntegral.integral_congr fun u hu => by
      have hu8 : u ≤ 1 / 8 := by rcases Set.mem_uIcc.mp hu with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith
      rw [archAngle_eq_zero hu8, Real.sin_zero]
  rw [hcongr, intervalIntegral.integral_zero]

lemma archR0_eq_sub_one_of_ge_seven_eighths {t : ℝ} (ht : 7 / 8 ≤ t) : archR0 t = t - 1 := by
  have hsplit : ∫ u in (0 : ℝ)..t, Real.cos (archAngle u) =
      (∫ u in (0 : ℝ)..1, Real.cos (archAngle u)) + ∫ u in (1 : ℝ)..t, Real.cos (archAngle u) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((Real.continuous_cos.comp contDiff_archAngle.continuous).intervalIntegrable 0 1)
      ((Real.continuous_cos.comp contDiff_archAngle.continuous).intervalIntegrable 1 t)).symm
  have h1 : ∫ u in (0 : ℝ)..1, Real.cos (archAngle u) = 0 := by
    have := archR0_one; unfold archR0 at this; linarith
  have hcongr : ∫ u in (1 : ℝ)..t, Real.cos (archAngle u) = ∫ _ in (1 : ℝ)..t, (-1 : ℝ) :=
    intervalIntegral.integral_congr fun u hu => by
      have hu78 : 7 / 8 ≤ u := by rcases Set.mem_uIcc.mp hu with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
      rw [archAngle_eq_pi hu78, Real.cos_pi]
  unfold archR0; rw [hsplit, h1, zero_add, hcongr, intervalIntegral.integral_const, smul_eq_mul]; ring

lemma archS0_eq_height_of_ge_seven_eighths {t : ℝ} (ht : 7 / 8 ≤ t) : archS0 t = archHeight := by
  have hsplit : ∫ u in (0 : ℝ)..t, Real.sin (archAngle u) =
      (∫ u in (0 : ℝ)..1, Real.sin (archAngle u)) + ∫ u in (1 : ℝ)..t, Real.sin (archAngle u) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((Real.continuous_sin.comp contDiff_archAngle.continuous).intervalIntegrable 0 1)
      ((Real.continuous_sin.comp contDiff_archAngle.continuous).intervalIntegrable 1 t)).symm
  have hcongr : ∫ u in (1 : ℝ)..t, Real.sin (archAngle u) = ∫ _ in (1 : ℝ)..t, (0 : ℝ) :=
    intervalIntegral.integral_congr fun u hu => by
      have hu78 : 7 / 8 ≤ u := by rcases Set.mem_uIcc.mp hu with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
      rw [archAngle_eq_pi hu78, Real.sin_pi]
  change ∫ u in (0 : ℝ)..t, Real.sin (archAngle u) = ∫ u in (0 : ℝ)..1, Real.sin (archAngle u)
  rw [hsplit, hcongr, intervalIntegral.integral_zero, add_zero]

lemma archR0_symm (t : ℝ) : archR0 (1 - t) = archR0 t := by
  have hconst := is_const_of_deriv_eq_zero (f := fun x => archR0 (1 - x) - archR0 x)
    (fun s => (((hasDerivAt_archR0 (1 - s)).comp s ((hasDerivAt_const s 1).sub (hasDerivAt_id s))).sub
      (hasDerivAt_archR0 s)).differentiableAt)
    (fun s => by
      have h1 : HasDerivAt (fun x => archR0 (1 - x)) ((-Real.cos (archAngle (1 - s))) * (0 - 1)) s :=
        (hasDerivAt_archR0 (1 - s)).comp s ((hasDerivAt_const s 1).sub (hasDerivAt_id s))
      have h2 : HasDerivAt (fun x => archR0 (1 - x) - archR0 x)
          ((-Real.cos (archAngle (1 - s))) * (0 - 1) - (-Real.cos (archAngle s))) s :=
        h1.sub (hasDerivAt_archR0 s)
      rw [h2.deriv, archAngle_symm, Real.cos_pi_sub]; ring)
  have h0 := hconst t 0
  simp only [sub_zero, archR0_one, archR0_zero] at h0; linarith

lemma archS0_symm (t : ℝ) : archS0 (1 - t) = archHeight - archS0 t := by
  have hconst := is_const_of_deriv_eq_zero (f := fun x => archS0 (1 - x) + archS0 x)
    (fun s => (((hasDerivAt_archS0 (1 - s)).comp s ((hasDerivAt_const s 1).sub (hasDerivAt_id s))).add
      (hasDerivAt_archS0 s)).differentiableAt)
    (fun s => by
      have h1 : HasDerivAt (fun x => archS0 (1 - x)) ((Real.sin (archAngle (1 - s))) * (0 - 1)) s :=
        (hasDerivAt_archS0 (1 - s)).comp s ((hasDerivAt_const s 1).sub (hasDerivAt_id s))
      have h2 : HasDerivAt (fun x => archS0 (1 - x) + archS0 x)
          ((Real.sin (archAngle (1 - s))) * (0 - 1) + Real.sin (archAngle s)) s :=
        h1.add (hasDerivAt_archS0 s)
      rw [h2.deriv, archAngle_symm, Real.sin_pi_sub]; ring)
  have h0 := hconst t 0
  simp only [sub_zero, archS0_zero, add_zero] at h0
  change archS0 (1 - t) + archS0 t = archHeight at h0; linarith

lemma archS0_half : archS0 (1 / 2) = archHeight / 2 := by
  have h := archS0_symm (1 / 2); norm_num at h; linarith

lemma archR0_const_on_roof {t : ℝ} (h1 : 3 / 8 ≤ t) (h2 : t ≤ 5 / 8) :
    archR0 t = -archDepth := by
  have hcont : Continuous (fun u => Real.cos (archAngle u)) :=
    Real.continuous_cos.comp contDiff_archAngle.continuous
  have hdiff : archR0 t - archR0 (1 / 2) = -(∫ u in (1 / 2 : ℝ)..t, Real.cos (archAngle u)) := by
    unfold archR0
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 (1 / 2))
      (hcont.intervalIntegrable (1 / 2) t)]; ring
  have hzero : ∫ u in (1 / 2 : ℝ)..t, Real.cos (archAngle u) = 0 := by
    have hEq : Set.EqOn (fun u => Real.cos (archAngle u)) (fun _ => (0 : ℝ)) (Set.uIcc (1 / 2) t) := fun u hu => by
      dsimp only
      rcases Set.mem_uIcc.mp hu with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        rw [archAngle_eq_pi_div_two (by linarith) (by linarith), Real.cos_pi_div_two]
    rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_zero]
  rw [hzero] at hdiff; unfold archDepth; linarith

lemma archS0_linear_on_roof {t : ℝ} (h1 : 3 / 8 ≤ t) (h2 : t ≤ 5 / 8) :
    archS0 t = archHeight / 2 + (t - 1 / 2) := by
  have hcont : Continuous (fun u => Real.sin (archAngle u)) :=
    Real.continuous_sin.comp contDiff_archAngle.continuous
  have hdiff : archS0 t - archS0 (1 / 2) = ∫ u in (1 / 2 : ℝ)..t, Real.sin (archAngle u) := by
    unfold archS0
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 (1 / 2))
      (hcont.intervalIntegrable (1 / 2) t)]; ring
  have hone : ∫ u in (1 / 2 : ℝ)..t, Real.sin (archAngle u) = t - 1 / 2 := by
    have hEq : Set.EqOn (fun u => Real.sin (archAngle u)) (fun _ => (1 : ℝ)) (Set.uIcc (1 / 2) t) := fun u hu => by
      dsimp only
      rcases Set.mem_uIcc.mp hu with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        rw [archAngle_eq_pi_div_two (by linarith) (by linarith), Real.sin_pi_div_two]
    rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [hone, archS0_half] at hdiff; linarith

lemma archHeight_bounds : 1 / 4 ≤ archHeight ∧ archHeight ≤ 1 := by
  have hcont : Continuous (fun u => Real.sin (archAngle u)) :=
    Real.continuous_sin.comp contDiff_archAngle.continuous
  have hlo : 1 / 4 ≤ archHeight := by
    have hmono : Monotone archS0 := monotone_of_deriv_nonneg
      (fun t => (hasDerivAt_archS0 t).differentiableAt)
      (fun t => by rw [(hasDerivAt_archS0 t).deriv]; exact sin_archAngle_nonneg t)
    have h38 : 0 ≤ archS0 (3 / 8) := archS0_zero ▸ hmono (by norm_num)
    have h58 : archS0 (5 / 8) ≤ archHeight := hmono (by norm_num)
    have hl1 := archS0_linear_on_roof (t := 3 / 8) le_rfl (by norm_num)
    have hl2 := archS0_linear_on_roof (t := 5 / 8) (by norm_num) le_rfl
    linarith
  have hhi : archHeight ≤ 1 := by
    unfold archHeight archS0
    have := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (hcont.intervalIntegrable 0 1) (intervalIntegrable_const (μ := MeasureTheory.volume))
      (fun u _ => Real.sin_le_one _)
    simpa using this
  exact ⟨hlo, hhi⟩

lemma archR0_antiOn_left : AntitoneOn archR0 (Set.Icc (0 : ℝ) (1 / 2)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) contDiff_archR0.continuous.continuousOn
    (fun t _ => (hasDerivAt_archR0 t).differentiableAt.differentiableWithinAt) fun t ht => ?_
  rw [interior_Icc] at ht; rw [(hasDerivAt_archR0 t).deriv]
  have hle : archAngle t ≤ Real.pi / 2 :=
    (archAngle_mono ht.2.le).trans (le_of_eq (archAngle_eq_pi_div_two (by norm_num) (by norm_num)))
  have hc := Real.cos_nonneg_of_mem_Icc ⟨by linarith [(archAngle_bounds t).1, Real.pi_pos], hle⟩
  linarith

lemma archDepth_bounds : 1 / 8 ≤ archDepth ∧ archDepth ≤ 3 / 8 := by
  have hlo : 1 / 8 ≤ archDepth := by
    have hle := archR0_antiOn_left ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (1 / 8 : ℝ) ≤ 1 / 2)
    rw [archR0_eq_neg_of_le_eighth le_rfl] at hle; unfold archDepth; linarith
  have hhi : archDepth ≤ 3 / 8 := by
    have hcont : Continuous (fun u => Real.cos (archAngle u)) :=
      Real.continuous_cos.comp contDiff_archAngle.continuous
    have h38 : archR0 (3 / 8) = -archDepth := archR0_const_on_roof le_rfl (by norm_num)
    have hle := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 3 / 8)
      (hcont.intervalIntegrable 0 (3 / 8)) (intervalIntegrable_const (μ := MeasureTheory.volume))
      (fun u _ => Real.cos_le_one _)
    unfold archR0 at h38; simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hle
    linarith
  exact ⟨hlo, hhi⟩

lemma archR0_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    -archDepth ≤ archR0 t ∧ archR0 t ≤ 0 := by
  by_cases h : t ≤ 1 / 2
  · exact ⟨by unfold archDepth; linarith [archR0_antiOn_left ⟨ht0, h⟩ ⟨by norm_num, le_rfl⟩ h],
      by linarith [archR0_zero, archR0_antiOn_left ⟨le_rfl, by norm_num⟩ ⟨ht0, h⟩ ht0]⟩
  · rw [← archR0_symm t]
    have h' : 1 - t ≤ 1 / 2 := by linarith
    have h0' : 0 ≤ 1 - t := by linarith
    exact ⟨by unfold archDepth; linarith [archR0_antiOn_left ⟨h0', h'⟩ ⟨by norm_num, le_rfl⟩ h'],
      by linarith [archR0_zero, archR0_antiOn_left ⟨le_rfl, by norm_num⟩ ⟨h0', h'⟩ h0']⟩

lemma archR0_le_neg_eighth_mid {t : ℝ} (h1 : 1 / 8 ≤ t) (h2 : t ≤ 7 / 8) :
    archR0 t ≤ -(1 / 8 : ℝ) := by
  by_cases h : t ≤ 1 / 2
  · have hle := archR0_antiOn_left ⟨by norm_num, by norm_num⟩ ⟨by linarith, h⟩ h1
    rw [archR0_eq_neg_of_le_eighth le_rfl] at hle; exact hle
  · rw [← archR0_symm t]
    have hle := archR0_antiOn_left ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith : (1 / 8 : ℝ) ≤ 1 - t)
    rw [archR0_eq_neg_of_le_eighth le_rfl] at hle; exact hle

lemma archS0_mono : Monotone archS0 :=
  monotone_of_deriv_nonneg (fun t => (hasDerivAt_archS0 t).differentiableAt)
    (fun t => by rw [(hasDerivAt_archS0 t).deriv]; exact sin_archAngle_nonneg t)

lemma archS0_strictMonoOn_mid : StrictMonoOn archS0 (Set.Icc (1 / 8 : ℝ) (7 / 8)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_archS0.continuous.continuousOn fun t ht => ?_
  rw [interior_Icc] at ht; rw [(hasDerivAt_archS0 t).deriv]
  exact sin_archAngle_pos ht.1 ht.2

lemma archCurve_injOn : Set.InjOn (fun t : ℝ => (archR0 t, archS0 t)) (Set.Icc (0 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ hEq
  have hR : archR0 t₁ = archR0 t₂ := congrArg Prod.fst hEq
  have hS : archS0 t₁ = archS0 t₂ := congrArg Prod.snd hEq
  have hgt0 : ∀ t, 1 / 8 < t → t ≤ 1 → 0 < archS0 t := fun t h1 _ => by
    have hlt := archS0_strictMonoOn_mid ⟨le_rfl, by norm_num⟩
      ⟨by linarith [lt_min h1 (by norm_num : (1 / 8 : ℝ) < 7 / 8)], min_le_right _ _⟩
      (lt_min h1 (by norm_num))
    rw [archS0_eq_zero_of_le_eighth le_rfl] at hlt
    exact lt_of_lt_of_le hlt (archS0_mono (min_le_left _ _))
  have hltH : ∀ t, 0 ≤ t → t < 7 / 8 → archS0 t < archHeight := fun t _ h2 => by
    have hlt := archS0_strictMonoOn_mid ⟨le_max_right _ _, max_le h2.le (by norm_num)⟩
      ⟨by norm_num, le_rfl⟩ (max_lt h2 (by norm_num))
    rw [archS0_eq_height_of_ge_seven_eighths le_rfl] at hlt
    exact lt_of_le_of_lt (archS0_mono (le_max_left _ _)) hlt
  by_cases ha1 : t₁ ≤ 1 / 8
  · have ha2 : t₂ ≤ 1 / 8 := by
      by_contra h; push Not at h
      linarith [hS, archS0_eq_zero_of_le_eighth ha1, hgt0 t₂ h ht₂.2]
    rw [archR0_eq_neg_of_le_eighth ha1, archR0_eq_neg_of_le_eighth ha2] at hR; linarith
  · push Not at ha1
    by_cases hb1 : 7 / 8 ≤ t₁
    · have hb2 : 7 / 8 ≤ t₂ := by
        by_contra h; push Not at h
        linarith [hS, archS0_eq_height_of_ge_seven_eighths hb1, hltH t₂ ht₂.1 h]
      rw [archR0_eq_sub_one_of_ge_seven_eighths hb1, archR0_eq_sub_one_of_ge_seven_eighths hb2] at hR; linarith
    · push Not at hb1
      have ha2 : 1 / 8 < t₂ := by
        by_contra h; push Not at h
        linarith [hS, archS0_eq_zero_of_le_eighth h, hgt0 t₁ ha1 ht₁.2]
      have hb2 : t₂ < 7 / 8 := by
        by_contra h; push Not at h
        linarith [hS, archS0_eq_height_of_ge_seven_eighths h, hltH t₁ ht₁.1 hb1]
      exact archS0_strictMonoOn_mid.injOn ⟨ha1.le, hb1.le⟩ ⟨ha2.le, hb2.le⟩ hS

/-- Unit-speed 2D Frenet tubular coordinates for the flat-top inverted-U arch curve. -/
def archFrenet2D (t w : ℝ) : ℝ × ℝ :=
  (archR0 t + w * Real.sin (archAngle t), archS0 t + w * Real.cos (archAngle t))

lemma contDiff_archFrenet2D : ContDiff ℝ ∞ (Function.uncurry archFrenet2D) :=
  ((contDiff_archR0.comp contDiff_fst).add
    (contDiff_snd.mul (Real.contDiff_sin.comp (contDiff_archAngle.comp contDiff_fst)))).prodMk
  ((contDiff_archS0.comp contDiff_fst).add
    (contDiff_snd.mul (Real.contDiff_cos.comp (contDiff_archAngle.comp contDiff_fst))))

/-- Universal tubular width `archMaxWidth ∈ (0, 1/16]` on which `archFrenet2D` is globally
injective on `[0, 1] × [-archMaxWidth, archMaxWidth]` and has `|w * deriv archAngle t| ≤ 1/2`. -/
theorem exists_archFrenet2D_width :
    ∃ w_max : ℝ, 0 < w_max ∧ w_max ≤ 1 / 16 ∧
      (∀ t w : ℝ, |w| ≤ w_max → |w * deriv archAngle t| ≤ 1 / 2) ∧
      Set.InjOn (Function.uncurry archFrenet2D)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-w_max) w_max) := by
  obtain ⟨M, hM0, hM⟩ := deriv_archAngle_bound
  let δ₀ : ℝ := Real.pi / (4 * M)
  have hδ₀_pos : 0 < δ₀ := by positivity
  let K_far : Set (ℝ × ℝ) :=
    (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∩ {p : ℝ × ℝ | δ₀ ≤ |p.1 - p.2|}
  have hKfar_cpt : IsCompact K_far :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_const (continuous_fst.sub continuous_snd).abs)
  let dFun : ℝ × ℝ → ℝ := fun p =>
    Real.sqrt ((archR0 p.1 - archR0 p.2) ^ 2 + (archS0 p.1 - archS0 p.2) ^ 2)
  have hdFun_cont : Continuous dFun :=
    ((((contDiff_archR0.continuous.comp continuous_fst).sub
        (contDiff_archR0.continuous.comp continuous_snd)).pow 2).add
      (((contDiff_archS0.continuous.comp continuous_fst).sub
        (contDiff_archS0.continuous.comp continuous_snd)).pow 2)).sqrt
  have hd_min_ex : ∃ d_min : ℝ, 0 < d_min ∧ ∀ p ∈ K_far, d_min ≤ dFun p := by
    by_cases hne : K_far.Nonempty
    · obtain ⟨p₀, hp₀, hp₀_min⟩ := hKfar_cpt.exists_isMinOn hne hdFun_cont.continuousOn
      have hne_pt : p₀.1 ≠ p₀.2 := fun h => by
        have hmem : δ₀ ≤ |p₀.1 - p₀.2| := hp₀.2
        rw [h, sub_self, abs_zero] at hmem; linarith
      have hcurve_ne : (archR0 p₀.1, archS0 p₀.1) ≠ (archR0 p₀.2, archS0 p₀.2) :=
        fun h => hne_pt (archCurve_injOn hp₀.1.1 hp₀.1.2 h)
      have hsq_pos : 0 < (archR0 p₀.1 - archR0 p₀.2) ^ 2 + (archS0 p₀.1 - archS0 p₀.2) ^ 2 := by
        by_contra hle; push Not at hle
        have h1 : archR0 p₀.1 - archR0 p₀.2 = 0 := by nlinarith [sq_nonneg (archS0 p₀.1 - archS0 p₀.2)]
        have h2 : archS0 p₀.1 - archS0 p₀.2 = 0 := by nlinarith [sq_nonneg (archR0 p₀.1 - archR0 p₀.2)]
        exact hcurve_ne (Prod.ext (by linarith) (by linarith))
      exact ⟨dFun p₀, Real.sqrt_pos.mpr hsq_pos, fun p hp => hp₀_min hp⟩
    · exact ⟨1, zero_lt_one, fun p hp => False.elim (hne ⟨p, hp⟩)⟩
  obtain ⟨d_min, hdmin_pos, hdmin_le⟩ := hd_min_ex
  let w_max : ℝ := min (min (1 / 16) (1 / (4 * M))) (d_min / 3)
  have hwmax_pos : 0 < w_max := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  have hwmax_16 : w_max ≤ 1 / 16 := (min_le_left _ _).trans (min_le_left _ _)
  have hwmax_M : w_max ≤ 1 / (4 * M) := (min_le_left _ _).trans (min_le_right _ _)
  have hwmax_d : w_max ≤ d_min / 3 := min_le_right _ _
  refine ⟨w_max, hwmax_pos, hwmax_16, fun t w hw => ?_, ?_⟩
  · rw [abs_mul]
    calc |w| * |deriv archAngle t| ≤ (1 / (4 * M)) * M :=
          mul_le_mul (hw.trans hwmax_M) (hM t) (abs_nonneg _) (by positivity)
      _ = 1 / 4 := by field_simp [hM0.ne']
      _ ≤ 1 / 2 := by norm_num
  · rintro ⟨t₁, w₁⟩ ⟨ht₁, hw₁⟩ ⟨t₂, w₂⟩ ⟨ht₂, hw₂⟩ hEq
    wlog hle : t₁ ≤ t₂ generalizing t₁ w₁ t₂ w₂
    · exact (this t₂ w₂ ht₂ hw₂ t₁ w₁ ht₁ hw₁ hEq.symm (le_of_not_ge hle)).symm
    have hR_eq : archR0 t₂ - archR0 t₁ = w₁ * Real.sin (archAngle t₁) - w₂ * Real.sin (archAngle t₂) := by
      have h := congrArg Prod.fst hEq; dsimp [archFrenet2D] at h; linarith
    have hS_eq : archS0 t₂ - archS0 t₁ = w₁ * Real.cos (archAngle t₁) - w₂ * Real.cos (archAngle t₂) := by
      have h := congrArg Prod.snd hEq; dsimp [archFrenet2D] at h; linarith
    have hw₁_abs : |w₁| ≤ w_max := abs_le.mpr hw₁
    have hw₂_abs : |w₂| ≤ w_max := abs_le.mpr hw₂
    by_cases hfar : δ₀ ≤ t₂ - t₁
    · have hp_far : (t₁, t₂) ∈ K_far := by
        refine ⟨⟨ht₁, ht₂⟩, ?_⟩
        change δ₀ ≤ |t₁ - t₂|
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; exact hfar
      have hd_ge : d_min ≤ dFun (t₁, t₂) := hdmin_le _ hp_far
      have hsq_le : (archR0 t₁ - archR0 t₂) ^ 2 + (archS0 t₁ - archS0 t₂) ^ 2 ≤ (2 * w_max) ^ 2 := by
        have hcs1 := Real.cos_sq_add_sin_sq (archAngle t₁)
        have hcs2 := Real.cos_sq_add_sin_sq (archAngle t₂)
        have hcs12 : -1 ≤ Real.sin (archAngle t₁) * Real.sin (archAngle t₂) +
            Real.cos (archAngle t₁) * Real.cos (archAngle t₂) := by
          rw [add_comm, ← Real.cos_sub]; exact Real.neg_one_le_cos _
        have hcs12' : Real.sin (archAngle t₁) * Real.sin (archAngle t₂) +
            Real.cos (archAngle t₁) * Real.cos (archAngle t₂) ≤ 1 := by
          rw [add_comm, ← Real.cos_sub]; exact Real.cos_le_one _
        have hexp : (archR0 t₁ - archR0 t₂) ^ 2 + (archS0 t₁ - archS0 t₂) ^ 2 =
            w₁ ^ 2 + w₂ ^ 2 - 2 * w₁ * w₂ * (Real.sin (archAngle t₁) * Real.sin (archAngle t₂) +
              Real.cos (archAngle t₁) * Real.cos (archAngle t₂)) := by
          rw [show archR0 t₁ - archR0 t₂ = -(archR0 t₂ - archR0 t₁) by ring,
            show archS0 t₁ - archS0 t₂ = -(archS0 t₂ - archS0 t₁) by ring, hR_eq, hS_eq]
          nlinarith [hcs1, hcs2]
        rw [hexp]
        have h1 : w₁ ^ 2 ≤ w_max ^ 2 := by nlinarith [hw₁.1, hw₁.2]
        have h2 : w₂ ^ 2 ≤ w_max ^ 2 := by nlinarith [hw₂.1, hw₂.2]
        have h3 : |w₁ * w₂| ≤ w_max ^ 2 := by
          rw [abs_mul, sq]; exact mul_le_mul hw₁_abs hw₂_abs (abs_nonneg _) hwmax_pos.le
        have h4 : |w₁ * w₂ * (Real.sin (archAngle t₁) * Real.sin (archAngle t₂) +
            Real.cos (archAngle t₁) * Real.cos (archAngle t₂))| ≤ w_max ^ 2 := by
          rw [abs_mul]
          exact (mul_le_mul h3 (abs_le.mpr ⟨hcs12, hcs12'⟩) (abs_nonneg _) (sq_nonneg _)).trans (by rw [mul_one])
        linarith [(abs_le.mp h4).1]
      have hd_le : dFun (t₁, t₂) ≤ 2 * w_max := by
        dsimp [dFun]; exact (Real.sqrt_le_sqrt hsq_le).trans (by rw [Real.sqrt_sq (by linarith)])
      linarith
    · push Not at hfar
      let α₁ := archAngle t₁
      let α₂ := archAngle t₂
      have hα_lip : α₂ - α₁ ≤ M * (t₂ - t₁) := by
        have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := archAngle) (s := Set.univ) (C := M)
          (fun x _ => contDiff_archAngle.differentiable (by simp) x)
          (fun x _ => Real.norm_eq_abs _ ▸ hM x) convex_univ (mem_univ t₁) (mem_univ t₂)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (archAngle_mono hle)),
          abs_of_nonneg (sub_nonneg.mpr hle)] at hmv
        exact hmv
      have hα_lt : α₂ - α₁ ≤ Real.pi / 4 := by
        have hmul : M * (t₂ - t₁) ≤ M * δ₀ := mul_le_mul_of_nonneg_left hfar.le hM0.le
        have hEqδ : M * δ₀ = Real.pi / 4 := by dsimp [δ₀]; field_simp [hM0.ne']
        linarith
      -- Project displacement onto tangent vector `v = (-cos α₁, sin α₁)` at `t₁`!
      have hproj_ge : (Real.sqrt 2 / 2) * (t₂ - t₁) ≤
          (-Real.cos α₁) * (archR0 t₂ - archR0 t₁) + Real.sin α₁ * (archS0 t₂ - archS0 t₁) := by
        have hcontC : Continuous (fun s => Real.cos (archAngle s)) := Real.continuous_cos.comp contDiff_archAngle.continuous
        have hcontS : Continuous (fun s => Real.sin (archAngle s)) := Real.continuous_sin.comp contDiff_archAngle.continuous
        have hX : archR0 t₂ - archR0 t₁ = -(∫ s in t₁..t₂, Real.cos (archAngle s)) := by
          unfold archR0
          rw [← intervalIntegral.integral_add_adjacent_intervals (hcontC.intervalIntegrable 0 t₁)
            (hcontC.intervalIntegrable t₁ t₂)]; ring
        have hY : archS0 t₂ - archS0 t₁ = ∫ s in t₁..t₂, Real.sin (archAngle s) := by
          unfold archS0
          rw [← intervalIntegral.integral_add_adjacent_intervals (hcontS.intervalIntegrable 0 t₁)
            (hcontS.intervalIntegrable t₁ t₂)]; ring
        rw [hX, hY, show (-Real.cos α₁) * -(∫ s in t₁..t₂, Real.cos (archAngle s)) =
            Real.cos α₁ * (∫ s in t₁..t₂, Real.cos (archAngle s)) by ring,
          ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add ((hcontC.intervalIntegrable t₁ t₂).const_mul _)
            ((hcontS.intervalIntegrable t₁ t₂).const_mul _)]
        have hconst : (Real.sqrt 2 / 2) * (t₂ - t₁) = ∫ _ in t₁..t₂, (Real.sqrt 2 / 2 : ℝ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [hconst]
        refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
          (((hcontC.intervalIntegrable t₁ t₂).const_mul _).add ((hcontS.intervalIntegrable t₁ t₂).const_mul _))
          fun s hs => ?_
        have htrig : Real.cos α₁ * Real.cos (archAngle s) + Real.sin α₁ * Real.sin (archAngle s) =
            Real.cos (archAngle s - α₁) := by rw [Real.cos_sub]; ring
        rw [htrig, ← Real.cos_pi_div_four]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨sub_nonneg.mpr (archAngle_mono hs.1),
            ((sub_le_sub_right (archAngle_mono hs.2) α₁).trans hα_lt).trans (by linarith [Real.pi_pos])⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩
          ((sub_le_sub_right (archAngle_mono hs.2) α₁).trans hα_lt)
      have hproj_eq : (-Real.cos α₁) * (archR0 t₂ - archR0 t₁) + Real.sin α₁ * (archS0 t₂ - archS0 t₁) =
          w₂ * Real.sin (α₂ - α₁) := by
        rw [hR_eq, hS_eq]; dsimp only [α₁, α₂]; rw [Real.sin_sub]; ring
      have hproj_le : w₂ * Real.sin (α₂ - α₁) ≤ (1 / 4 : ℝ) * (t₂ - t₁) := by
        have hsin : |Real.sin (α₂ - α₁)| ≤ M * (t₂ - t₁) :=
          Real.abs_sin_le_abs.trans (by rw [abs_of_nonneg (sub_nonneg.mpr (archAngle_mono hle))]; exact hα_lip)
        have hwM : w_max * M ≤ 1 / 4 := by
          have h := mul_le_mul_of_nonneg_right hwmax_M hM0.le
          have h1 : 1 / (4 * M) * M = 1 / 4 := by field_simp [hM0.ne']
          linarith
        calc w₂ * Real.sin (α₂ - α₁) ≤ |w₂ * Real.sin (α₂ - α₁)| := le_abs_self _
          _ = |w₂| * |Real.sin (α₂ - α₁)| := abs_mul _ _
          _ ≤ w_max * (M * (t₂ - t₁)) := mul_le_mul hw₂_abs hsin (abs_nonneg _) hwmax_pos.le
          _ = (w_max * M) * (t₂ - t₁) := by ring
          _ ≤ (1 / 4 : ℝ) * (t₂ - t₁) := mul_le_mul_of_nonneg_right hwM (sub_nonneg.mpr hle)
      have hsqrt2 : (1 / 2 : ℝ) < Real.sqrt 2 / 2 := by
        have h1 : (1 : ℝ) < Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
        linarith
      have ht_eq : t₁ = t₂ := by nlinarith [hproj_ge, hproj_eq, hproj_le, hsqrt2, sub_nonneg.mpr hle]
      subst ht_eq
      have h1 : (w₁ - w₂) * Real.sin (archAngle t₁) = 0 := by linarith
      have h2 : (w₁ - w₂) * Real.cos (archAngle t₁) = 0 := by linarith
      have hcs := Real.cos_sq_add_sin_sq (archAngle t₁)
      have hw_eq : w₁ = w₂ := by
        have : (w₁ - w₂) ^ 2 = 0 := by nlinarith only [h1, h2, hcs]
        nlinarith only [this]
      exact Prod.ext rfl hw_eq

/-- Chosen universal width `archMaxWidth ∈ (0, 1/16]` for `archFrenet2D`. -/
def archMaxWidth : ℝ := exists_archFrenet2D_width.choose

lemma archMaxWidth_pos : 0 < archMaxWidth := exists_archFrenet2D_width.choose_spec.1
lemma archMaxWidth_le : archMaxWidth ≤ 1 / 16 := exists_archFrenet2D_width.choose_spec.2.1
lemma archMaxWidth_curv {t w : ℝ} (hw : |w| ≤ archMaxWidth) :
    |w * deriv archAngle t| ≤ 1 / 2 := exists_archFrenet2D_width.choose_spec.2.2.1 t w hw
lemma archFrenet2D_injOn :
    Set.InjOn (Function.uncurry archFrenet2D)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-archMaxWidth) archMaxWidth) :=
  exists_archFrenet2D_width.choose_spec.2.2.2

/-- Bijective differential of `archFrenet2D` whenever `|w| ≤ archMaxWidth`. -/
theorem archFrenet2D_bijective_fderiv {t w : ℝ} (hw : |w| ≤ archMaxWidth) :
    Function.Bijective (fderiv ℝ (Function.uncurry archFrenet2D) (t, w)) := by
  have hαd := (contDiff_archAngle.differentiable (by simp) t).hasDerivAt
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => archR0 p.1 + p.2 * Real.sin (archAngle p.1))
      ((-Real.cos (archAngle t) + w * Real.cos (archAngle t) * deriv archAngle t) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Real.sin (archAngle t)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, w) := by
    have hR := (hasDerivAt_archR0 t).hasFDerivAt.comp (t, w) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hS := ((Real.hasDerivAt_sin (archAngle t)).comp t hαd).hasFDerivAt.comp (t, w)
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    refine (hR.add ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.mul hS)).congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; simp; ring
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => archS0 p.1 + p.2 * Real.cos (archAngle p.1))
      ((Real.sin (archAngle t) - w * Real.sin (archAngle t) * deriv archAngle t) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Real.cos (archAngle t)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, w) := by
    have hS := (hasDerivAt_archS0 t).hasFDerivAt.comp (t, w) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hC := ((Real.hasDerivAt_cos (archAngle t)).comp t hαd).hasFDerivAt.comp (t, w)
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    refine (hS.add ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.mul hC)).congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; simp; ring
  have hfd := (h1.prodMk h2).fderiv
  rw [show (fun p : ℝ × ℝ => (archR0 p.1 + p.2 * Real.sin (archAngle p.1),
      archS0 p.1 + p.2 * Real.cos (archAngle p.1))) = Function.uncurry archFrenet2D from rfl] at hfd
  suffices hinj : Function.Injective (fderiv ℝ (Function.uncurry archFrenet2D) (t, w)) from
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  rw [hfd, injective_iff_map_eq_zero]
  rintro ⟨a, b⟩ hab
  have ha : (-Real.cos (archAngle t) + w * Real.cos (archAngle t) * deriv archAngle t) * a +
      Real.sin (archAngle t) * b = 0 := by
    simpa using congrArg Prod.fst hab
  have hb : (Real.sin (archAngle t) - w * Real.sin (archAngle t) * deriv archAngle t) * a +
      Real.cos (archAngle t) * b = 0 := by
    simpa using congrArg Prod.snd hab
  have hcurv := archMaxWidth_curv (t := t) hw
  have hfac : 1 / 2 ≤ 1 - w * deriv archAngle t := by linarith [(abs_le.mp hcurv).2]
  have hcs := Real.cos_sq_add_sin_sq (archAngle t)
  have ha0 : (1 - w * deriv archAngle t) * a = 0 := by
    have h1' := congrArg (fun x => -Real.cos (archAngle t) * x) ha
    have h2' := congrArg (fun x => Real.sin (archAngle t) * x) hb
    nlinarith only [h1', h2', hcs]
  have ha_eq : a = 0 := by nlinarith only [ha0, hfac]
  subst ha_eq
  have hb0 : b = 0 := by
    have : b ^ 2 = 0 := by nlinarith only [ha, hb, hcs]
    nlinarith only [this]
  exact Prod.ext rfl hb0

end FlatTopArchCurve

/-! ## Part 3 — Blended Arch Normal Fiber (`archV2D`) & 2D Taylor-Linearization Collar Lemma -/

section ArchNormalFiberAndTaylorCollar

/-- Smooth indicator equal to `0` on `(-∞, 13/32] ∪ [19/32, ∞)` and `1` on `[7/16, 9/16]`
(supported strictly inside the flat-roof interval `(3/8, 5/8)` where `archAngle = π/2`!). -/
def archBlendSigma (t : ℝ) : ℝ :=
  symSmoothTransition (32 * t - 13) * (1 - symSmoothTransition (32 * t - 18))

lemma contDiff_archBlendSigma : ContDiff ℝ ∞ archBlendSigma :=
  (contDiff_symSmoothTransition.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (contDiff_const.sub (contDiff_symSmoothTransition.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

lemma archBlendSigma_bounds (t : ℝ) : 0 ≤ archBlendSigma t ∧ archBlendSigma t ≤ 1 := by
  unfold archBlendSigma
  have b1 := symSmoothTransition_bounds (32 * t - 13)
  have b2 := symSmoothTransition_bounds (32 * t - 18)
  constructor <;> nlinarith

lemma archBlendSigma_eq_zero_left {t : ℝ} (ht : t ≤ 13 / 32) : archBlendSigma t = 0 := by
  unfold archBlendSigma; rw [symSmoothTransition_zero_of_nonpos (by linarith), zero_mul]

lemma archBlendSigma_eq_zero_right {t : ℝ} (ht : 19 / 32 ≤ t) : archBlendSigma t = 0 := by
  unfold archBlendSigma; rw [symSmoothTransition_one_of_one_le (t := 32 * t - 18) (by linarith), sub_self, mul_zero]

lemma archBlendSigma_eq_one_mid {t : ℝ} (h1 : 7 / 16 ≤ t) (h2 : t ≤ 9 / 16) : archBlendSigma t = 1 := by
  unfold archBlendSigma
  rw [symSmoothTransition_one_of_one_le (by linarith), symSmoothTransition_zero_of_nonpos (by linarith)]
  ring

/-- Blended arch normal-fiber map `(t, r, w₁) ↦ v ∈ ClosedD2`:
- On `[0, 1/8] ∪ [7/8, 1]` (`σ = 0`): exact polar `r • rotAngle2D (w₁ / 8) torusAntiE0` matching `torusBasisBMap`!
- On `[1/4, 3/4]` (`σ = 1`): exact flat Cartesian `(-r, -c₁ * w₁)` matching `tubeNeck4D`! -/
def archV2D (c₁ t r w₁ : ℝ) : Euc2 :=
  let σ := archBlendSigma t
  WithLp.toLp 2 ![-r * ((1 - σ) * Real.cos (w₁ / 8) + σ),
    -((1 - σ) * r * Real.sin (w₁ / 8) + σ * c₁ * w₁)]

lemma contDiff_archV2D (c₁ : ℝ) :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => archV2D c₁ p.1.1 p.1.2 p.2) := by
  unfold archV2D
  have hσ : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => archBlendSigma p.1.1) :=
    contDiff_archBlendSigma.comp (contDiff_fst.comp contDiff_fst)
  have hr : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => p.1.2) := contDiff_snd.comp contDiff_fst
  have hw : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => p.2) := contDiff_snd
  have hf0 : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ =>
      -p.1.2 * ((1 - archBlendSigma p.1.1) * Real.cos (p.2 / 8) + archBlendSigma p.1.1)) :=
    hr.neg.mul (((contDiff_const.sub hσ).mul (Real.contDiff_cos.comp (hw.div_const 8))).add hσ)
  have hf1 : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ =>
      -((1 - archBlendSigma p.1.1) * p.1.2 * Real.sin (p.2 / 8) + archBlendSigma p.1.1 * c₁ * p.2)) :=
    ((((contDiff_const.sub hσ).mul hr).mul (Real.contDiff_sin.comp (hw.div_const 8))).add
      ((hσ.mul contDiff_const).mul hw)).neg
  have hpair : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (WithLp.toLp 2 ![q.1, q.2] : Euc2)) := by
    let L : (ℝ × ℝ) →ₗ[ℝ] Euc2 := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap.comp
      ({ toFun := fun q => ![q.1, q.2]
         map_add' := fun a b => by ext i; fin_cases i <;> rfl
         map_smul' := fun s a => by ext i; fin_cases i <;> rfl } : (ℝ × ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    exact L.toContinuousLinearMap.contDiff
  exact hpair.comp (hf0.prodMk hf1)

lemma archV2D_eq_polar_of_zero {c₁ t r w₁ : ℝ} (hσ : archBlendSigma t = 0) :
    archV2D c₁ t r w₁ = r • rotAngle2D ((1 / 8 : ℝ) * w₁) torusAntiE0 := by
  ext i; fin_cases i
  · change -r * ((1 - archBlendSigma t) * Real.cos (w₁ / 8) + archBlendSigma t) =
        r * (Real.cos ((1 / 8 : ℝ) * w₁) * (-1) - Real.sin ((1 / 8 : ℝ) * w₁) * 0)
    rw [hσ]; ring_nf
  · change -((1 - archBlendSigma t) * r * Real.sin (w₁ / 8) + archBlendSigma t * c₁ * w₁) =
        r * (Real.sin ((1 / 8 : ℝ) * w₁) * (-1) + Real.cos ((1 / 8 : ℝ) * w₁) * 0)
    rw [hσ]; ring_nf

lemma archV2D_eq_cart_of_one {c₁ t r w₁ : ℝ} (hσ : archBlendSigma t = 1) :
    archV2D c₁ t r w₁ = WithLp.toLp 2 ![-r, -c₁ * w₁] := by
  ext i; fin_cases i <;>
    simp [archV2D, hσ]

lemma archV2D_injOn_rw {c₁ t : ℝ} (hc₁ : 0 < c₁) :
    Set.InjOn (fun p : ℝ × ℝ => archV2D c₁ t p.1 p.2) (Set.Ioi (0 : ℝ) ×ˢ Set.Icc (-1 : ℝ) 1) := by
  rintro ⟨r₁, w₁⟩ ⟨hr₁, hw₁⟩ ⟨r₂, w₂⟩ ⟨hr₂, hw₂⟩ hEq
  let σ := archBlendSigma t
  have hσ := archBlendSigma_bounds t
  have h0 : r₁ * ((1 - σ) * Real.cos (w₁ / 8) + σ) = r₂ * ((1 - σ) * Real.cos (w₂ / 8) + σ) := by
    have := congrArg (fun v : Euc2 => v 0) hEq; simp only [archV2D, WithLp.ofLp_toLp, Fin.isValue, Matrix.cons_val_zero] at this; linarith
  have h1 : (1 - σ) * r₁ * Real.sin (w₁ / 8) + σ * c₁ * w₁ =
      (1 - σ) * r₂ * Real.sin (w₂ / 8) + σ * c₁ * w₂ := by
    have := congrArg (fun v : Euc2 => v 1) hEq; simp only [archV2D, WithLp.ofLp_toLp, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at this; linarith
  let a : ℝ → ℝ := fun w => (1 - σ) * Real.cos (w / 8) + σ
  have ha_pos : ∀ w ∈ Set.Icc (-1 : ℝ) 1, 1 / 2 ≤ a w := fun w hw => by
    have hcos : 1 / 2 ≤ Real.cos (w / 8) := by
      have hsq : (w / 8) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith [hw.1, hw.2]
      linarith [Real.one_sub_sq_div_two_le_cos (x := w / 8)]
    dsimp only [a]; nlinarith [hσ.1, hσ.2]
  let A : ℝ := r₁ * a w₁
  have hA_pos : 0 < A := mul_pos hr₁ (by linarith [ha_pos w₁ hw₁])
  have hr₁_eq : r₁ = A / a w₁ := by
    dsimp [A]; field_simp [(show (0 : ℝ) < a w₁ by linarith [ha_pos w₁ hw₁]).ne']
  have hr₂_eq : r₂ = A / a w₂ := by
    have hA2 : A = r₂ * a w₂ := h0
    rw [hA2]; field_simp [(show (0 : ℝ) < a w₂ by linarith [ha_pos w₂ hw₂]).ne']
  let g : ℝ → ℝ := fun w => A * ((1 - σ) * Real.sin (w / 8) / a w) + σ * c₁ * w
  have hg_eq : g w₁ = g w₂ := by
    dsimp only [g]
    have e1 : A * ((1 - σ) * Real.sin (w₁ / 8) / a w₁) = (1 - σ) * r₁ * Real.sin (w₁ / 8) := by
      rw [hr₁_eq]; ring
    have e2 : A * ((1 - σ) * Real.sin (w₂ / 8) / a w₂) = (1 - σ) * r₂ * Real.sin (w₂ / 8) := by
      rw [hr₂_eq]; ring
    rw [e1, e2]; exact h1
  have hg_strict : StrictMonoOn g (Set.Icc (-1 : ℝ) 1) := by
    have hg_deriv : ∀ w ∈ Set.Icc (-1 : ℝ) 1,
        HasDerivAt g (A * ((1 / 8 : ℝ) * (1 - σ) * ((1 - σ) + σ * Real.cos (w / 8)) / (a w) ^ 2) + σ * c₁) w := by
      intro w hw
      have haw : a w ≠ 0 := (show 0 < a w by linarith [ha_pos w hw]).ne'
      have hsin : HasDerivAt (fun x => (1 - σ) * Real.sin (x / 8)) ((1 - σ) * (Real.cos (w / 8) * (1 / 8))) w := by
        simpa [div_eq_mul_inv] using
          ((Real.hasDerivAt_sin (w / 8)).comp w ((hasDerivAt_id w).div_const 8)).const_mul (1 - σ)
      have hda : HasDerivAt a ((1 - σ) * (-Real.sin (w / 8) * (1 / 8))) w := by
        have h := ((Real.hasDerivAt_cos (w / 8)).comp w ((hasDerivAt_id w).div_const 8)).const_mul (1 - σ)
        simpa [a, div_eq_mul_inv] using h.add_const σ
      have hq := hsin.div hda haw
      have hterm1 := hq.const_mul A
      have hterm2 : HasDerivAt (fun x => σ * c₁ * x) (σ * c₁) w := by
        simpa using (hasDerivAt_id w).const_mul (σ * c₁)
      convert hterm1.add hterm2 using 1
      have hcs := Real.cos_sq_add_sin_sq (w / 8)
      have hnum_eq :
          (1 - σ) * (Real.cos (w / 8) * (1 / 8)) * a w -
            (1 - σ) * Real.sin (w / 8) * ((1 - σ) * (-Real.sin (w / 8) * (1 / 8))) =
          (1 / 8 : ℝ) * (1 - σ) * ((1 - σ) + σ * Real.cos (w / 8)) := by
        dsimp only [a]; linear_combination ((1 / 8 : ℝ) * (1 - σ) ^ 2) * hcs
      rw [hnum_eq]
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun w hw => (hg_deriv w hw).continuousAt.continuousWithinAt) fun w hw => ?_
    have hw' : w ∈ Set.Icc (-1 : ℝ) 1 := interior_subset hw
    rw [(hg_deriv w hw').deriv]
    have hcos : 1 / 2 ≤ Real.cos (w / 8) := by
      have hsq : (w / 8) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith [hw'.1, hw'.2]
      linarith [Real.one_sub_sq_div_two_le_cos (x := w / 8)]
    have ha_sq : 0 < (a w) ^ 2 := sq_pos_of_pos (by linarith [ha_pos w hw'])
    by_cases hσ1 : σ = 1
    · rw [hσ1]; simp [hc₁]
    · have h1m : 0 < 1 - σ := lt_of_le_of_ne (by linarith [hσ.2]) (fun h => hσ1 (by linarith))
      have hsc_nn : 0 ≤ σ * Real.cos (w / 8) := mul_nonneg hσ.1 (by linarith [hcos])
      have hnum : 0 < (1 / 8 : ℝ) * (1 - σ) * ((1 - σ) + σ * Real.cos (w / 8)) := by positivity
      have ht1 : 0 < A * ((1 / 8 : ℝ) * (1 - σ) * ((1 - σ) + σ * Real.cos (w / 8)) / (a w) ^ 2) :=
        mul_pos hA_pos (div_pos hnum ha_sq)
      have ht2 : 0 ≤ σ * c₁ := mul_nonneg hσ.1 hc₁.le
      linarith
  have hw_eq : w₁ = w₂ := hg_strict.injOn hw₁ hw₂ hg_eq
  subst hw_eq
  rw [hr₁_eq, hr₂_eq]

lemma archV2D_bijective_fderiv_rw {c₁ t r w₁ : ℝ} (hc₁ : 0 < c₁) (hr : 1 / 4 ≤ r) (hw : |w₁| ≤ 1) :
    Function.Bijective (fderiv ℝ (fun p : ℝ × ℝ => archV2D c₁ t p.1 p.2) (r, w₁)) := by
  let σ := archBlendSigma t
  have hσ := archBlendSigma_bounds t
  let f0 : ℝ × ℝ → ℝ := fun p => -p.1 * ((1 - σ) * Real.cos (p.2 / 8) + σ)
  let f1 : ℝ × ℝ → ℝ := fun p => -((1 - σ) * p.1 * Real.sin (p.2 / 8) + σ * c₁ * p.2)
  let a00 : ℝ := -((1 - σ) * Real.cos (w₁ / 8) + σ)
  let a01 : ℝ := r * (1 - σ) * Real.sin (w₁ / 8) / 8
  let a10 : ℝ := -((1 - σ) * Real.sin (w₁ / 8))
  let a11 : ℝ := -((1 - σ) * r * Real.cos (w₁ / 8) / 8 + σ * c₁)
  have hf0 : HasFDerivAt f0 (a00 • ContinuousLinearMap.fst ℝ ℝ ℝ + a01 • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, w₁) := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => -p.1) (-(ContinuousLinearMap.fst ℝ ℝ ℝ)) (r, w₁) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.neg
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => (1 - σ) * Real.cos (p.2 / 8) + σ)
        (((1 - σ) * (-Real.sin (w₁ / 8) * (1 / 8))) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, w₁) := by
      have hd : HasDerivAt (fun x => (1 - σ) * Real.cos (x / 8) + σ) ((1 - σ) * (-Real.sin (w₁ / 8) * (1 / 8))) w₁ := by
        simpa [div_eq_mul_inv] using
          (((Real.hasDerivAt_cos (w₁ / 8)).comp w₁ ((hasDerivAt_id w₁).div_const 8)).const_mul (1 - σ)).add_const σ
      refine (hd.hasFDerivAt.comp (r, w₁) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; simp; ring
    refine (h1.mul h2).congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; simp [a00, a01]; ring
  have hf1 : HasFDerivAt f1 (a10 • ContinuousLinearMap.fst ℝ ℝ ℝ + a11 • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, w₁) := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => (1 - σ) * p.1) ((1 - σ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (r, w₁) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul (1 - σ)
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => Real.sin (p.2 / 8))
        ((Real.cos (w₁ / 8) * (1 / 8)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, w₁) := by
      have hd : HasDerivAt (fun x => Real.sin (x / 8)) (Real.cos (w₁ / 8) * (1 / 8)) w₁ := by
        simpa [Function.comp_def, div_eq_mul_inv] using
          (Real.hasDerivAt_sin (w₁ / 8)).comp w₁ ((hasDerivAt_id w₁).div_const 8)
      refine (hd.hasFDerivAt.comp (r, w₁) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; simp; ring
    have h3 : HasFDerivAt (fun p : ℝ × ℝ => σ * c₁ * p.2) ((σ * c₁) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, w₁) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul (σ * c₁)
    refine (((h1.mul h2).add h3).neg).congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; simp [a10, a11]; ring
  let pairCLM : (ℝ × ℝ) →L[ℝ] Euc2 :=
    ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap.comp
      ({ toFun := fun q => ![q.1, q.2]
         map_add' := fun a b => by ext i; fin_cases i <;> rfl
         map_smul' := fun s a => by ext i; fin_cases i <;> rfl } : (ℝ × ℝ) →ₗ[ℝ] (Fin 2 → ℝ))).toContinuousLinearMap
  have hcomp : (fun p : ℝ × ℝ => archV2D c₁ t p.1 p.2) = pairCLM ∘ (fun p => (f0 p, f1 p)) := by
    funext p; ext i; fin_cases i <;> rfl
  rw [hcomp]
  have hfd := (pairCLM.hasFDerivAt.comp (r, w₁) (hf0.prodMk hf1)).fderiv
  suffices hinj : Function.Injective (fderiv ℝ (pairCLM ∘ fun p : ℝ × ℝ => (f0 p, f1 p)) (r, w₁)) from
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Euc2] : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ Euc2)).mp hinj⟩
  rw [hfd, injective_iff_map_eq_zero]
  rintro ⟨x, y⟩ hxy
  have h0 : a00 * x + a01 * y = 0 := by
    have := congrArg (fun v : Euc2 => v 0) hxy; simpa [pairCLM] using this
  have h1 : a10 * x + a11 * y = 0 := by
    have := congrArg (fun v : Euc2 => v 1) hxy; simpa [pairCLM] using this
  have hcos : 1 / 2 ≤ Real.cos (w₁ / 8) := by
    have hw8 : |w₁ / 8| ≤ 1 / 8 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
    have hsq : (w₁ / 8) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (w₁ / 8)]
    linarith [Real.one_sub_sq_div_two_le_cos (x := w₁ / 8)]
  have hcs := Real.cos_sq_add_sin_sq (w₁ / 8)
  have hdet : 0 < a00 * a11 - a01 * a10 := by
    have hexp : a00 * a11 - a01 * a10 =
        ((1 - σ) * Real.cos (w₁ / 8) + σ) * (σ * c₁) +
          (r / 8) * (1 - σ) * ((1 - σ) + σ * Real.cos (w₁ / 8)) := by
      dsimp only [a00, a01, a10, a11]
      linear_combination ((r / 8) * (1 - σ) ^ 2) * hcs
    rw [hexp]
    by_cases hσ1 : σ = 1
    · rw [hσ1]; simp [hc₁]
    · have h1m : 0 < 1 - σ := lt_of_le_of_ne (by linarith [hσ.2]) (fun h => hσ1 (by linarith))
      have ht1 : 0 ≤ ((1 - σ) * Real.cos (w₁ / 8) + σ) * (σ * c₁) :=
        mul_nonneg (by nlinarith [hσ.1, hcos]) (mul_nonneg hσ.1 hc₁.le)
      have ht2 : 0 < (r / 8) * (1 - σ) * ((1 - σ) + σ * Real.cos (w₁ / 8)) :=
        mul_pos (mul_pos (by linarith) h1m) (by nlinarith [hσ.1, hcos])
      linarith
  have hx : x = 0 := by
    have hcomb : (a00 * a11 - a01 * a10) * x = 0 := by linear_combination a11 * h0 - a01 * h1
    exact (mul_eq_zero.mp hcomb).resolve_left hdet.ne'
  have hy : y = 0 := by
    have hcomb : (a00 * a11 - a01 * a10) * y = 0 := by linear_combination -a10 * h0 + a00 * h1
    exact (mul_eq_zero.mp hcomb).resolve_left hdet.ne'
  exact Prod.ext hx hy

/-- **2D Taylor-Linearization Collar Lemma (`exists_2d_taylor_collar_diffeo`)**:
Given any `C^∞` map `f : Euc2 → Euc2` defined on an open neighborhood `U` of `0` with `f 0 = 0`
and invertible differential `L := fderiv ℝ f 0`, for sufficiently small `r > 0` the smooth blended map
`g u := (1 - χ(‖u‖)) • (r⁻¹ • f (r • u)) + χ(‖u‖) • L u` agrees with `r⁻¹ • f (r • u)` on
`‖u‖ ≤ 1`, agrees with `L u` on `‖u‖ ≥ 3/2`, is `C^∞` on `ball 0 2`, has bijective `fderiv` on
`ball 0 2`, and is globally injective on `closedBall 0 2`! -/
theorem exists_2d_taylor_collar_diffeo
    {U : Set Euc2} (hU : IsOpen U) (h0U : (0 : Euc2) ∈ U)
    {f : Euc2 → Euc2} (hf_cd : ContDiffOn ℝ ∞ f U) (hf0 : f 0 = 0)
    (hf_bij : Function.Bijective (fderiv ℝ f 0)) :
    ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (∀ u : Euc2, ‖u‖ ≤ 2 → r • u ∈ U) ∧
      let L := fderiv ℝ f 0
      let χ : Euc2 → ℝ := fun u => Real.smoothTransition (2 * (‖u‖ - 1))
      let g : Euc2 → Euc2 := fun u => (1 - χ u) • (r⁻¹ • f (r • u)) + χ u • L u
      let g_rev : Euc2 → Euc2 := fun u => χ u • (r⁻¹ • f (r • u)) + (1 - χ u) • L u
      (∀ u : Euc2, ‖u‖ ≤ 1 → g u = r⁻¹ • f (r • u)) ∧
      (∀ u : Euc2, 3 / 2 ≤ ‖u‖ → g u = L u) ∧
      ContDiffOn ℝ ∞ g (Metric.ball (0 : Euc2) 2) ∧
      (∀ u ∈ Metric.ball (0 : Euc2) 2, Function.Bijective (fderiv ℝ g u)) ∧
      Set.InjOn g (Metric.closedBall (0 : Euc2) 2) ∧
      (∀ u : Euc2, ‖u‖ ≤ 1 → g_rev u = L u) ∧
      (∀ u : Euc2, 3 / 2 ≤ ‖u‖ → g_rev u = r⁻¹ • f (r • u)) ∧
      ContDiffOn ℝ ∞ g_rev (Metric.ball (0 : Euc2) 2) ∧
      (∀ u ∈ Metric.ball (0 : Euc2) 2, Function.Bijective (fderiv ℝ g_rev u)) ∧
      Set.InjOn g_rev (Metric.closedBall (0 : Euc2) 2) := by
  classical
  let L : Euc2 →L[ℝ] Euc2 := fderiv ℝ f 0
  let eL : Euc2 ≃L[ℝ] Euc2 :=
    (LinearEquiv.ofBijective L.toLinearMap hf_bij).toContinuousLinearEquiv
  let eLinv : Euc2 →L[ℝ] Euc2 := (eL.symm : Euc2 →L[ℝ] Euc2)
  have hc_pos : 0 < (‖eLinv‖ + 1)⁻¹ := by positivity
  let c : ℝ := (‖eLinv‖ + 1)⁻¹
  have hL_lb : ∀ v : Euc2, c * ‖v‖ ≤ ‖L v‖ := fun v => by
    have h1 : ‖v‖ = ‖eLinv (L v)‖ := by
      change ‖v‖ = ‖eL.symm (eL v)‖; rw [eL.symm_apply_apply]
    have h2 : ‖eLinv (L v)‖ ≤ ‖eLinv‖ * ‖L v‖ := eLinv.le_opNorm (L v)
    have h3 : ‖v‖ ≤ (‖eLinv‖ + 1) * ‖L v‖ := by nlinarith [norm_nonneg (L v)]
    dsimp only [c]; rw [inv_mul_le_iff₀ (by positivity)]; linarith
  -- Bound on `|deriv smoothTransition|`
  have hMχ : ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M := by
    have hcont : Continuous (fun t => |deriv Real.smoothTransition t|) :=
      ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).continuous_deriv (by simp)).abs
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t => ?_⟩
    by_cases h1 : t < 0
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds h1) fun s hs => Real.smoothTransition.zero_of_nonpos hs.le
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_trans zero_le_one (le_max_right _ _)
    · by_cases h2 : 1 < t
      · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
          Filter.eventually_of_mem (Ioi_mem_nhds h2) fun s hs => Real.smoothTransition.one_of_one_le hs.le
        rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_trans zero_le_one (le_max_right _ _)
      · have hb := hB t ⟨not_lt.mp h1, not_lt.mp h2⟩; rw [Real.norm_eq_abs, abs_abs] at hb
        exact hb.trans (le_max_left _ _)
  obtain ⟨M, hM0, hM⟩ := hMχ
  let ε_df : ℝ := c / (16 * (M + 1))
  have hεdf_pos : 0 < ε_df := by positivity
  -- Continuity of `fderiv ℝ f` at `0`: find `ρ > 0` with `closedBall 0 ρ ⊆ U` and `‖fderiv f y - L‖ ≤ ε_df`.
  have hfd_cont : ContinuousAt (fderiv ℝ f) 0 :=
    (hf_cd.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds h0U)
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.isOpen_iff.mp hU 0 h0U
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_df⟩ := Metric.continuousAt_iff.mp hfd_cont ε_df hεdf_pos
  let r₀ : ℝ := min (ρ₁ / 4) (ρ₂ / 4)
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by positivity)
  refine ⟨r₀, hr₀_pos, fun r hr0 hrr₀ => ?_⟩
  have hr_sub : ∀ u : Euc2, ‖u‖ ≤ 2 → r • u ∈ U := fun u hu => by
    apply hρ₁_sub; rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
    have : r ≤ ρ₁ / 4 := hrr₀.trans (min_le_left _ _)
    nlinarith
  have hr_df : ∀ y : Euc2, ‖y‖ ≤ 2 * r → ‖fderiv ℝ f y - L‖ ≤ ε_df := fun y hy => by
    have hlt : dist y 0 < ρ₂ := by
      rw [dist_zero_right]; have : r ≤ ρ₂ / 4 := hrr₀.trans (min_le_right _ _); nlinarith
    simpa [dist_eq_norm, L] using (hρ₂_df hlt).le
  let χ : Euc2 → ℝ := fun u => Real.smoothTransition (2 * (‖u‖ - 1))
  let g : Euc2 → Euc2 := fun u => (1 - χ u) • (r⁻¹ • f (r • u)) + χ u • L u
  let g_rev : Euc2 → Euc2 := fun u => χ u • (r⁻¹ • f (r • u)) + (1 - χ u) • L u
  have hχ_eq0 : ∀ u : Euc2, ‖u‖ ≤ 1 → χ u = 0 := fun u hu =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hχ_eq1 : ∀ u : Euc2, 3 / 2 ≤ ‖u‖ → χ u = 1 := fun u hu =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hχ_cd : ContDiff ℝ ∞ χ := by
    rw [contDiff_iff_contDiffAt]; intro u
    by_cases hlt : ‖u‖ < 1
    · exact contDiffAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt)) fun v hv =>
          hχ_eq0 v (mem_ball_zero_iff.mp hv).le)
    · have hne : u ≠ 0 := norm_ne_zero_iff.mp (by linarith [not_lt.mp hlt])
      exact Real.smoothTransition.contDiff.contDiffAt.comp u
        (contDiffAt_const.mul ((contDiffAt_norm ℝ hne).sub contDiffAt_const))
  have hr_sub25 : ∀ u : Euc2, ‖u‖ < 5 / 2 → r • u ∈ U := fun u hu => by
    apply hρ₁_sub; rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
    have : r ≤ ρ₁ / 4 := hrr₀.trans (min_le_left _ _); nlinarith
  have hf_scaled_cd25 : ContDiffOn ℝ ∞ (fun u : Euc2 => r⁻¹ • f (r • u)) (Metric.ball (0 : Euc2) (5 / 2)) := by
    have hsc : ContDiff ℝ ∞ (fun u : Euc2 => r • u) := contDiff_id.const_smul r
    have hf_r : ContDiffOn ℝ ∞ (fun u : Euc2 => f (r • u)) (Metric.ball (0 : Euc2) (5 / 2)) :=
      hf_cd.comp hsc.contDiffOn fun u hu => hr_sub25 u (mem_ball_zero_iff.mp hu)
    exact hf_r.const_smul r⁻¹
  have hg_cd25 : ContDiffOn ℝ ∞ g (Metric.ball (0 : Euc2) (5 / 2)) :=
    ((contDiffOn_const.sub hχ_cd.contDiffOn).smul hf_scaled_cd25).add
      (hχ_cd.contDiffOn.smul L.contDiff.contDiffOn)
  have hgrev_cd25 : ContDiffOn ℝ ∞ g_rev (Metric.ball (0 : Euc2) (5 / 2)) :=
    (hχ_cd.contDiffOn.smul hf_scaled_cd25).add
      ((contDiffOn_const.sub hχ_cd.contDiffOn).smul L.contDiff.contDiffOn)
  have hg_cd : ContDiffOn ℝ ∞ g (Metric.ball (0 : Euc2) 2) :=
    hg_cd25.mono (Metric.ball_subset_ball (by norm_num))
  have hgrev_cd : ContDiffOn ℝ ∞ g_rev (Metric.ball (0 : Euc2) 2) :=
    hgrev_cd25.mono (Metric.ball_subset_ball (by norm_num))
  have hdiff_est_both : ∀ u ∈ Metric.closedBall (0 : Euc2) 2,
      ‖fderiv ℝ g u - L‖ ≤ c / 2 ∧ ‖fderiv ℝ g_rev u - L‖ ≤ c / 2 := by
    intro u hu
    have hu2 : ‖u‖ ≤ 2 := mem_closedBall_zero_iff.mp hu
    -- Taylor bound on `‖r⁻¹ • f (r • u) - L u‖ ≤ ε_df * ‖u‖`:
    have hrem : ‖r⁻¹ • f (r • u) - L u‖ ≤ ε_df * ‖u‖ := by
      have hconv : Convex ℝ (Metric.closedBall (0 : Euc2) (2 * r)) := convex_closedBall _ _
      have hdiff_h : ∀ y ∈ Metric.closedBall (0 : Euc2) (2 * r),
          DifferentiableAt ℝ (fun w => f w - L w) y := fun y hy => by
        have hyU : y ∈ U := hρ₁_sub (by
          rw [mem_ball_zero_iff]; have : r ≤ ρ₁ / 4 := hrr₀.trans (min_le_left _ _)
          linarith [mem_closedBall_zero_iff.mp hy])
        exact ((hf_cd.contDiffAt (hU.mem_nhds hyU)).differentiableAt (by simp)).sub L.differentiableAt
      have hnorm_h : ∀ y ∈ Metric.closedBall (0 : Euc2) (2 * r),
          ‖fderiv ℝ (fun w => f w - L w) y‖ ≤ ε_df := fun y hy => by
        have hyU : y ∈ U := hρ₁_sub (by
          rw [mem_ball_zero_iff]; have : r ≤ ρ₁ / 4 := hrr₀.trans (min_le_left _ _)
          linarith [mem_closedBall_zero_iff.mp hy])
        have hf_at := (hf_cd.contDiffAt (hU.mem_nhds hyU)).differentiableAt (by simp)
        have hfd : fderiv ℝ (fun w => f w - L w) y = fderiv ℝ f y - L :=
          (hf_at.hasFDerivAt.sub L.hasFDerivAt).fderiv
        rw [hfd]
        exact hr_df y (mem_closedBall_zero_iff.mp hy)
      have hru_mem : (r • u : Euc2) ∈ Metric.closedBall (0 : Euc2) (2 * r) :=
        mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]; nlinarith)
      have hmv := hconv.norm_image_sub_le_of_norm_fderiv_le hdiff_h hnorm_h
        (mem_closedBall_self (by positivity)) hru_mem
      simp only [hf0, map_zero, sub_zero] at hmv
      rw [show r⁻¹ • f (r • u) - L u = r⁻¹ • (f (r • u) - L (r • u)) by
        rw [map_smul, smul_sub, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul],
        norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0] at hmv
      calc r⁻¹ * ‖f (r • u) - L (r • u)‖ ≤ r⁻¹ * (ε_df * (r * ‖u‖)) := mul_le_mul_of_nonneg_left hmv (by positivity)
        _ = ε_df * ‖u‖ := by field_simp [hr0.ne']
    -- Bound on `‖fderiv ℝ χ u‖ ≤ 2 * M`:
    have hχ_norm : ‖fderiv ℝ χ u‖ ≤ 2 * M := by
      by_cases hlt : ‖u‖ < 1
      · have hev : χ =ᶠ[𝓝 u] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt))
            fun v hv => hχ_eq0 v (mem_ball_zero_iff.mp hv).le
        rw [hev.fderiv_eq, (hasFDerivAt_const (0 : ℝ) u).fderiv, norm_zero]; positivity
      · have hne : u ≠ 0 := norm_ne_zero_iff.mp (by linarith [not_lt.mp hlt])
        have h1 : HasFDerivAt (fun v : Euc2 => 2 * (‖v‖ - 1))
            ((2 : ℝ) • (‖u‖⁻¹ • innerSL ℝ u)) u := by
          have hsq : HasFDerivAt (fun v : Euc2 => ‖v‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u := by
            have h := (hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)
            refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => (real_inner_self_eq_norm_sq v).symm) |>.congr_fderiv ?_
            ext v; simp [innerSL_apply_apply, real_inner_comm]; ring
          have hnorm : HasFDerivAt (fun v : Euc2 => ‖v‖) (‖u‖⁻¹ • innerSL ℝ u) u := by
            have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hne
            have hsqrt := (Real.hasDerivAt_sqrt (sq_pos_of_pos hpos).ne').hasFDerivAt.comp u hsq
            refine (hsqrt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => (Real.sqrt_sq (norm_nonneg v)).symm)).congr_fderiv ?_
            ext v; simp [Real.sqrt_sq hpos.le, innerSL_apply_apply]; field_simp [hpos.ne']
          exact ((hnorm.sub_const 1).const_mul 2)
        have h2 := ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp)
          (2 * (‖u‖ - 1))).hasDerivAt.hasFDerivAt.comp u h1
        have hfdχ : fderiv ℝ χ u = (deriv Real.smoothTransition (2 * (‖u‖ - 1)) * 2) • (‖u‖⁻¹ • innerSL ℝ u) := by
          change fderiv ℝ (Real.smoothTransition ∘ fun v : Euc2 => 2 * (‖v‖ - 1)) u = _
          rw [h2.fderiv]; ext v; simp; ring
        rw [hfdχ, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_inv, abs_of_pos (norm_pos_iff.mpr hne)]
        have hin_le : ‖innerSL ℝ u‖ ≤ ‖u‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun v => by
          simpa [innerSL_apply_apply] using abs_real_inner_le_norm u v
        have hprod : ‖u‖⁻¹ * ‖innerSL ℝ u‖ ≤ 1 := by
          calc ‖u‖⁻¹ * ‖innerSL ℝ u‖ ≤ ‖u‖⁻¹ * ‖u‖ := mul_le_mul_of_nonneg_left hin_le (by positivity)
            _ = 1 := inv_mul_cancel₀ (norm_pos_iff.mpr hne).ne'
        calc |deriv Real.smoothTransition (2 * (‖u‖ - 1))| * 2 * (‖u‖⁻¹ * ‖innerSL ℝ u‖)
            ≤ M * 2 * 1 := mul_le_mul (mul_le_mul_of_nonneg_right (hM _) (by norm_num)) hprod (by positivity) (by positivity)
          _ = 2 * M := by ring
    -- Write `g u - L u = (1 - χ u) • (r⁻¹ • f (r • u) - L u)` and differentiate!
    have hsub_eq : (fun v => g v - L v) = fun v => (1 - χ v) • (r⁻¹ • f (r • v) - L v) := by
      funext v; dsimp only [g]; module
    have hdiff_r : HasFDerivAt (fun v => r⁻¹ • f (r • v) - L v) (fderiv ℝ f (r • u) - L) u := by
      have hf_at : HasFDerivAt f (fderiv ℝ f (r • u)) (r • u) :=
        ((hf_cd.contDiffAt (hU.mem_nhds (hr_sub u hu2))).differentiableAt (by simp)).hasFDerivAt
      have hsc : HasFDerivAt (fun v : Euc2 => r • v) (r • ContinuousLinearMap.id ℝ Euc2) u :=
        (hasFDerivAt_id u).const_smul r
      have hcomp := (hf_at.comp u hsc).const_smul r⁻¹
      refine (hcomp.sub L.hasFDerivAt).congr_fderiv ?_
      ext v; simp [smul_smul, inv_mul_cancel₀ hr0.ne']
    have hdiff_χ : HasFDerivAt χ (fderiv ℝ χ u) u := (hχ_cd.differentiable (by simp) u).hasFDerivAt
    have hdiff_1m : HasFDerivAt (fun v => 1 - χ v) (-fderiv ℝ χ u) u :=
      (hasFDerivAt_const (1 : ℝ) u).sub hdiff_χ |>.congr_fderiv (by simp)
    have hprod_fd := hdiff_1m.smul hdiff_r
    have hprod_rev_fd := hdiff_χ.smul hdiff_r
    have hg_at : DifferentiableAt ℝ g u :=
      (hg_cd25.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith)))).differentiableAt (by simp)
    have hgrev_at : DifferentiableAt ℝ g_rev u :=
      (hgrev_cd25.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith)))).differentiableAt (by simp)
    have hfd_sub : fderiv ℝ g u - L =
        (1 - χ u) • (fderiv ℝ f (r • u) - L) + (-fderiv ℝ χ u).smulRight (r⁻¹ • f (r • u) - L u) := by
      have h1 : fderiv ℝ (fun v => g v - L v) u = fderiv ℝ g u - L :=
        (hg_at.hasFDerivAt.sub L.hasFDerivAt).fderiv
      have h2 : fderiv ℝ (fun v => (1 - χ v) • (r⁻¹ • f (r • v) - L v)) u =
          (1 - χ u) • (fderiv ℝ f (r • u) - L) + (-fderiv ℝ χ u).smulRight (r⁻¹ • f (r • u) - L u) :=
        hprod_fd.fderiv
      rw [← h1, hsub_eq, h2]
    have hsub_rev_eq : (fun v => g_rev v - L v) = fun v => χ v • (r⁻¹ • f (r • v) - L v) := by
      funext v; dsimp only [g_rev]; module
    have hfd_rev_sub : fderiv ℝ g_rev u - L =
        χ u • (fderiv ℝ f (r • u) - L) + (fderiv ℝ χ u).smulRight (r⁻¹ • f (r • u) - L u) := by
      have h1 : fderiv ℝ (fun v => g_rev v - L v) u = fderiv ℝ g_rev u - L :=
        (hgrev_at.hasFDerivAt.sub L.hasFDerivAt).fderiv
      have h2 : fderiv ℝ (fun v => χ v • (r⁻¹ • f (r • v) - L v)) u =
          χ u • (fderiv ℝ f (r • u) - L) + (fderiv ℝ χ u).smulRight (r⁻¹ • f (r • u) - L u) :=
        hprod_rev_fd.fderiv
      rw [← h1, hsub_rev_eq, h2]
    have hχ_le : |χ u| ≤ 1 := by
      have h0 := Real.smoothTransition.nonneg (2 * (‖u‖ - 1))
      have h1 := Real.smoothTransition.le_one (2 * (‖u‖ - 1))
      exact abs_le.mpr ⟨by linarith, h1⟩
    have h1m_le : |1 - χ u| ≤ 1 := by
      have h0 := Real.smoothTransition.nonneg (2 * (‖u‖ - 1))
      have h1 := Real.smoothTransition.le_one (2 * (‖u‖ - 1))
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hdf_r : ‖fderiv ℝ f (r • u) - L‖ ≤ ε_df := hr_df (r • u) (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]; nlinarith)
    have hbound : (4 * M + 1) * ε_df ≤ c / 2 := by
      dsimp only [ε_df]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [hc_pos, hM0]
    constructor
    · rw [hfd_sub]
      calc ‖(1 - χ u) • (fderiv ℝ f (r • u) - L) + (-fderiv ℝ χ u).smulRight (r⁻¹ • f (r • u) - L u)‖
          ≤ ‖(1 - χ u) • (fderiv ℝ f (r • u) - L)‖ + ‖(-fderiv ℝ χ u).smulRight (r⁻¹ • f (r • u) - L u)‖ := norm_add_le _ _
        _ = |1 - χ u| * ‖fderiv ℝ f (r • u) - L‖ + ‖fderiv ℝ χ u‖ * ‖r⁻¹ • f (r • u) - L u‖ := by
            rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply, norm_neg]
        _ ≤ 1 * ε_df + (2 * M) * (ε_df * 2) :=
            add_le_add (mul_le_mul h1m_le hdf_r (norm_nonneg _) zero_le_one)
              (mul_le_mul hχ_norm (hrem.trans (mul_le_mul_of_nonneg_left hu2 hεdf_pos.le)) (norm_nonneg _) (by positivity))
        _ = (4 * M + 1) * ε_df := by ring
        _ ≤ c / 2 := hbound
    · rw [hfd_rev_sub]
      calc ‖χ u • (fderiv ℝ f (r • u) - L) + (fderiv ℝ χ u).smulRight (r⁻¹ • f (r • u) - L u)‖
          ≤ ‖χ u • (fderiv ℝ f (r • u) - L)‖ + ‖(fderiv ℝ χ u).smulRight (r⁻¹ • f (r • u) - L u)‖ := norm_add_le _ _
        _ = |χ u| * ‖fderiv ℝ f (r • u) - L‖ + ‖fderiv ℝ χ u‖ * ‖r⁻¹ • f (r • u) - L u‖ := by
            rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply]
        _ ≤ 1 * ε_df + (2 * M) * (ε_df * 2) :=
            add_le_add (mul_le_mul hχ_le hdf_r (norm_nonneg _) zero_le_one)
              (mul_le_mul hχ_norm (hrem.trans (mul_le_mul_of_nonneg_left hu2 hεdf_pos.le)) (norm_nonneg _) (by positivity))
        _ = (4 * M + 1) * ε_df := by ring
        _ ≤ c / 2 := hbound
  have hbij_of_est : ∀ (h : Euc2 → Euc2),
      (∀ u ∈ Metric.closedBall (0 : Euc2) 2, ‖fderiv ℝ h u - L‖ ≤ c / 2) →
      ∀ u ∈ Metric.ball (0 : Euc2) 2, Function.Bijective (fderiv ℝ h u) := fun h hest u hu => by
    suffices hinj : Function.Injective (fderiv ℝ h u) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    rw [injective_iff_map_eq_zero]; intro v hv
    have h1 := hL_lb v
    have h2 : ‖L v‖ = ‖(fderiv ℝ h u - L) v‖ := by
      simp only [ContinuousLinearMap.sub_apply, hv, zero_sub, norm_neg]
    have h3 : ‖(fderiv ℝ h u - L) v‖ ≤ (c / 2) * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right (hest u (Metric.ball_subset_closedBall hu)) (norm_nonneg v))
    have hv0 : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
    exact norm_eq_zero.mp hv0
  have hinj_of_est : ∀ (h : Euc2 → Euc2),
      ContDiffOn ℝ ∞ h (Metric.ball (0 : Euc2) (5 / 2)) →
      (∀ u ∈ Metric.closedBall (0 : Euc2) 2, ‖fderiv ℝ h u - L‖ ≤ c / 2) →
      Set.InjOn h (Metric.closedBall (0 : Euc2) 2) := fun h hcd hest u₁ hu₁ u₂ hu₂ hEq => by
    have hconv : Convex ℝ (Metric.closedBall (0 : Euc2) 2) := convex_closedBall _ _
    have hdiff_hl : ∀ u ∈ Metric.closedBall (0 : Euc2) 2, DifferentiableAt ℝ (fun v => h v - L v) u := fun u hu =>
      ((hcd.contDiffAt (Metric.isOpen_ball.mem_nhds
        (mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hu])))).differentiableAt (by simp)).sub
        L.differentiableAt
    have hnorm_hl : ∀ u ∈ Metric.closedBall (0 : Euc2) 2, ‖fderiv ℝ (fun v => h v - L v) u‖ ≤ c / 2 := fun u hu => by
      have hh_at : DifferentiableAt ℝ h u :=
        (hcd.contDiffAt (Metric.isOpen_ball.mem_nhds
          (mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hu])))).differentiableAt (by simp)
      have hfd : fderiv ℝ (fun v => h v - L v) u = fderiv ℝ h u - L :=
        (hh_at.hasFDerivAt.sub L.hasFDerivAt).fderiv
      rw [hfd]
      exact hest u hu
    have hmv := hconv.norm_image_sub_le_of_norm_fderiv_le hdiff_hl hnorm_hl hu₂ hu₁
    have hsub : (h u₁ - L u₁) - (h u₂ - L u₂) = -(L (u₁ - u₂)) := by rw [hEq, map_sub]; abel
    rw [hsub, norm_neg] at hmv
    have hlb := hL_lb (u₁ - u₂)
    have hzero : ‖u₁ - u₂‖ = 0 := by nlinarith [norm_nonneg (u₁ - u₂)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  exact ⟨hr_sub,
    fun u hu => by dsimp only; rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; simp,
    fun u hu => by dsimp only; rw [Real.smoothTransition.one_of_one_le (by linarith)]; simp,
    hg_cd,
    hbij_of_est g (fun u hu => (hdiff_est_both u hu).1),
    hinj_of_est g hg_cd25 (fun u hu => (hdiff_est_both u hu).1),
    fun u hu => by dsimp only; rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; simp,
    fun u hu => by dsimp only; rw [Real.smoothTransition.one_of_one_le (by linarith)]; simp,
    hgrev_cd,
    hbij_of_est g_rev (fun u hu => (hdiff_est_both u hu).2),
    hinj_of_est g_rev hgrev_cd25 (fun u hu => (hdiff_est_both u hu).2)⟩

end ArchNormalFiberAndTaylorCollar

/-! ## Part 4 — Local Torus Chart, Ellipse-to-Circle Collar & Flat-Top Arch Map (`archMap4D`) -/

section TorusLocalChartEllipAndArchMap

/-- Explicit local `C^∞` chart around `(torusAntiE0, torusBaseE0, 0)` inside `modelPuncturedTorus4D`:
`((x, y), v) ↦ torusThickMap (rotAngle2D x torusAntiE0) (rotAngle2D y torusBaseE0) v`. -/
def torusLocalChart4D (z : Euc4) : Euc4 :=
  torusThickMap
    (rotAngle2D ((euc4ToEuc2Prod z).1 0) torusAntiE0)
    (rotAngle2D ((euc4ToEuc2Prod z).1 1) torusBaseE0)
    (euc4ToEuc2Prod z).2

/-- Explicit local smooth inverse of `torusLocalChart4D` on `{|x| < π/2, |y| < π/2, ‖v‖ < 2}`. -/
def torusLocalChartInv4D (w : Euc4) : Euc4 :=
  euc2ProdToEuc4
    (WithLp.toLp 2 ![Real.arcsin (-(torusThickInvTheta w 1)), Real.arcsin (torusThickInvPhi w 1)],
     torusThickInvV w)

lemma contDiff_torusLocalChart4D : ContDiff ℝ ∞ torusLocalChart4D := by
  unfold torusLocalChart4D torusThickMap
  have hx : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4FstCLM.contDiff
  have hy : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4FstCLM.contDiff
  have hv0 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff
  have hv1 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff
  have hθ : ContDiff ℝ ∞ (fun z : Euc4 => rotAngle2D ((euc4ToEuc2Prod z).1 0) torusAntiE0) := by
    have hEq : (fun z : Euc4 => rotAngle2D ((euc4ToEuc2Prod z).1 0) torusAntiE0) =
        fun z => WithLp.toLp 2 ![-Real.cos ((euc4ToEuc2Prod z).1 0), -Real.sin ((euc4ToEuc2Prod z).1 0)] := by
      funext z; ext i; fin_cases i <;> simp [rotAngle2D, torusAntiE0]
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (Real.contDiff_cos.comp hx).neg
    · exact (Real.contDiff_sin.comp hx).neg
  have hφ : ContDiff ℝ ∞ (fun z : Euc4 => rotAngle2D ((euc4ToEuc2Prod z).1 1) torusBaseE0) := by
    have hEq : (fun z : Euc4 => rotAngle2D ((euc4ToEuc2Prod z).1 1) torusBaseE0) =
        fun z => WithLp.toLp 2 ![Real.cos ((euc4ToEuc2Prod z).1 1), Real.sin ((euc4ToEuc2Prod z).1 1)] := by
      funext z; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact Real.contDiff_cos.comp hy
    · exact Real.contDiff_sin.comp hy
  exact euc2ProdToEuc4CLM.contDiff.comp
    (((contDiff_const.add (contDiff_const.mul hv0)).smul hθ).prodMk
      ((contDiff_const.add (contDiff_const.mul hv1)).smul hφ))

lemma torusLocalChart4D_mem_torus {z : Euc4}
    (hx : |(euc4ToEuc2Prod z).1 0| ≤ 1) (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    torusLocalChart4D z ∈ modelPuncturedTorus4D := by
  have hθ1 : ‖rotAngle2D ((euc4ToEuc2Prod z).1 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
    nlinarith [norm_nonneg torusAntiE0]
  have hφ1 : ‖rotAngle2D ((euc4ToEuc2Prod z).1 1) torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusBaseE0]
  have hcos : 1 / 2 ≤ Real.cos ((euc4ToEuc2Prod z).1 0) := by
    have hsq : ((euc4ToEuc2Prod z).1 0) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ((euc4ToEuc2Prod z).1 0)]
    linarith [Real.one_sub_sq_div_two_le_cos (x := (euc4ToEuc2Prod z).1 0)]
  have hgt : (1 / 16 : ℝ) ≤ ‖rotAngle2D ((euc4ToEuc2Prod z).1 0) torusAntiE0 - torusBaseE0‖ ^ 2 +
      ‖rotAngle2D ((euc4ToEuc2Prod z).1 1) torusBaseE0 - torusBaseE0‖ ^ 2 := by
    have h1 : ‖rotAngle2D ((euc4ToEuc2Prod z).1 0) torusAntiE0 - torusBaseE0‖ ^ 2 =
        2 + 2 * Real.cos ((euc4ToEuc2Prod z).1 0) := by
      rw [euc2_norm_sq_expand]
      simp only [PiLp.sub_apply, rotAngle2D, torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero, add_zero]
      have hcs := Real.cos_sq_add_sin_sq ((euc4ToEuc2Prod z).1 0)
      nlinarith only [hcs]
    nlinarith [sq_nonneg ‖rotAngle2D ((euc4ToEuc2Prod z).1 1) torusBaseE0 - torusBaseE0‖]
  exact ⟨((⟨_, mem_sphere_zero_iff_norm.mpr hθ1⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hφ1⟩),
    ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hv⟩), ⟨hgt, mem_univ _⟩, rfl⟩

lemma torusLocalChart4D_leftInv {z : Euc4}
    (hx : |(euc4ToEuc2Prod z).1 0| ≤ 1) (hy : |(euc4ToEuc2Prod z).1 1| ≤ 1)
    (hv : ‖(euc4ToEuc2Prod z).2‖ < 2) :
    torusLocalChartInv4D (torusLocalChart4D z) = z := by
  have hθ1 : ‖rotAngle2D ((euc4ToEuc2Prod z).1 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
    nlinarith [norm_nonneg torusAntiE0]
  have hφ1 : ‖rotAngle2D ((euc4ToEuc2Prod z).1 1) torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusBaseE0]
  have hv0 : |(euc4ToEuc2Prod z).2 0| < 2 := by
    have h := PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (0 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans_lt hv
  have hv1 : |(euc4ToEuc2Prod z).2 1| < 2 := by
    have h := PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (1 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans_lt hv
  have hc0 : 0 < 1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod z).2 0 := by linarith [(abs_lt.mp hv0).1]
  have hc1 : 0 < 1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod z).2 1 := by linarith [(abs_lt.mp hv1).1]
  have hinv_θ : torusThickInvTheta (torusLocalChart4D z) = rotAngle2D ((euc4ToEuc2Prod z).1 0) torusAntiE0 := by
    unfold torusThickInvTheta torusLocalChart4D torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos hc0, hθ1, mul_one,
      smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]
  have hinv_φ : torusThickInvPhi (torusLocalChart4D z) = rotAngle2D ((euc4ToEuc2Prod z).1 1) torusBaseE0 := by
    unfold torusThickInvPhi torusLocalChart4D torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos hc1, hφ1, mul_one,
      smul_smul, inv_mul_cancel₀ hc1.ne', one_smul]
  have hinv_v : torusThickInvV (torusLocalChart4D z) = (euc4ToEuc2Prod z).2 := by
    unfold torusThickInvV torusLocalChart4D torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos hc0, hθ1, mul_one,
      norm_smul, Real.norm_eq_abs, abs_of_pos hc1, hφ1, mul_one]
    ext i; fin_cases i <;> simp
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hbx := abs_le.mp hx
  have hby := abs_le.mp hy
  unfold torusLocalChartInv4D
  rw [hinv_θ, hinv_φ, hinv_v]
  have hu : (WithLp.toLp 2 ![Real.arcsin (-(rotAngle2D ((euc4ToEuc2Prod z).1 0) torusAntiE0 1)),
      Real.arcsin (rotAngle2D ((euc4ToEuc2Prod z).1 1) torusBaseE0 1)] : Euc2) = (euc4ToEuc2Prod z).1 := by
    ext i; fin_cases i
    · simp only [rotAngle2D, torusAntiE0, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_neg, mul_one, mul_zero, add_zero, neg_neg]
      exact Real.arcsin_sin (by linarith) (by linarith)
    · simp only [rotAngle2D, torusBaseE0, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one, mul_zero, add_zero]
      exact Real.arcsin_sin (by linarith) (by linarith)
  rw [hu, euc2ProdToEuc4_euc4ToEuc2Prod]

lemma torusLocalChart4D_injOn :
    Set.InjOn torusLocalChart4D
      {z : Euc4 | |(euc4ToEuc2Prod z).1 0| ≤ 1 ∧ |(euc4ToEuc2Prod z).1 1| ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ < 2} :=
  fun z₁ hz₁ z₂ hz₂ hEq => by
    rw [← torusLocalChart4D_leftInv hz₁.1 hz₁.2.1 hz₁.2.2,
      ← torusLocalChart4D_leftInv hz₂.1 hz₂.2.1 hz₂.2.2, hEq]

lemma torusLocalChart4D_bijective_fderiv {z : Euc4}
    (hx : |(euc4ToEuc2Prod z).1 0| < 1) (hy : |(euc4ToEuc2Prod z).1 1| < 1)
    (hv : ‖(euc4ToEuc2Prod z).2‖ < 2) :
    Function.Bijective (fderiv ℝ torusLocalChart4D z) := by
  let w := torusLocalChart4D z
  have hθ1 : ‖rotAngle2D ((euc4ToEuc2Prod z).1 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
    nlinarith [norm_nonneg torusAntiE0]
  have hφ1 : ‖rotAngle2D ((euc4ToEuc2Prod z).1 1) torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusBaseE0]
  have hv0 : |(euc4ToEuc2Prod z).2 0| < 2 := by
    have h := PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (0 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans_lt hv
  have hv1 : |(euc4ToEuc2Prod z).2 1| < 2 := by
    have h := PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (1 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans_lt hv
  have hc0 : 0 < 1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod z).2 0 := by linarith [(abs_lt.mp hv0).1]
  have hc1 : 0 < 1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod z).2 1 := by linarith [(abs_lt.mp hv1).1]
  have hwfst : (euc4ToEuc2Prod w).1 ≠ 0 := by
    dsimp only [w, torusLocalChart4D, torusThickMap]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact smul_ne_zero hc0.ne' (norm_ne_zero_iff.mp (by rw [hθ1]; norm_num))
  have hwsnd : (euc4ToEuc2Prod w).2 ≠ 0 := by
    dsimp only [w, torusLocalChart4D, torusThickMap]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact smul_ne_zero hc1.ne' (norm_ne_zero_iff.mp (by rw [hφ1]; norm_num))
  have hinv_θ : torusThickInvTheta w = rotAngle2D ((euc4ToEuc2Prod z).1 0) torusAntiE0 := by
    unfold torusThickInvTheta; dsimp only [w, torusLocalChart4D, torusThickMap]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos hc0, hθ1, mul_one,
      smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]
  have hinv_φ : torusThickInvPhi w = rotAngle2D ((euc4ToEuc2Prod z).1 1) torusBaseE0 := by
    unfold torusThickInvPhi; dsimp only [w, torusLocalChart4D, torusThickMap]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos hc1, hφ1, mul_one,
      smul_smul, inv_mul_cancel₀ hc1.ne', one_smul]
  have hsin_lt : ∀ t : ℝ, |t| < 1 → |Real.sin t| < 1 := fun t ht => by
    have h1 : |Real.sin t| ≤ |t| := Real.abs_sin_le_abs
    linarith
  have hth_diff : DifferentiableAt ℝ torusThickInvTheta w := by
    have hn : ContDiffAt ℝ ∞ (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖) w :=
      (contDiffAt_norm ℝ hwfst).comp w euc4FstCLM.contDiff.contDiffAt
    exact ((hn.inv (norm_ne_zero_iff.mpr hwfst)).smul euc4FstCLM.contDiff.contDiffAt).differentiableAt (by simp)
  have hph_diff : DifferentiableAt ℝ torusThickInvPhi w := by
    have hn : ContDiffAt ℝ ∞ (fun q : Euc4 => ‖(euc4ToEuc2Prod q).2‖) w :=
      (contDiffAt_norm ℝ hwsnd).comp w euc4SndCLM.contDiff.contDiffAt
    exact ((hn.inv (norm_ne_zero_iff.mpr hwsnd)).smul euc4SndCLM.contDiff.contDiffAt).differentiableAt (by simp)
  have hv_diff : DifferentiableAt ℝ torusThickInvV w := by
    have hn1 : ContDiffAt ℝ ∞ (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖) w :=
      (contDiffAt_norm ℝ hwfst).comp w euc4FstCLM.contDiff.contDiffAt
    have hn2 : ContDiffAt ℝ ∞ (fun q : Euc4 => ‖(euc4ToEuc2Prod q).2‖) w :=
      (contDiffAt_norm ℝ hwsnd).comp w euc4SndCLM.contDiff.contDiffAt
    have hpi : ContDiffAt ℝ ∞ (fun q : Euc4 => fun i : Fin 2 =>
        ![4 * (‖(euc4ToEuc2Prod q).1‖ - 1), 4 * (‖(euc4ToEuc2Prod q).2‖ - 1)] i) w := by
      refine contDiffAt_pi.mpr fun i => ?_
      fin_cases i
      · exact contDiffAt_const.mul (hn1.sub contDiffAt_const)
      · exact contDiffAt_const.mul (hn2.sub contDiffAt_const)
    exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp w hpi).differentiableAt (by simp)
  have hinv_diff : DifferentiableAt ℝ torusLocalChartInv4D w := by
    have ha1 : -(torusThickInvTheta w 1) ≠ -1 ∧ -(torusThickInvTheta w 1) ≠ 1 := by
      rw [hinv_θ]; simp only [rotAngle2D, torusAntiE0, WithLp.ofLp_toLp, Matrix.cons_val_one,
        Matrix.cons_val_zero, mul_neg, mul_one, mul_zero, add_zero, neg_neg]
      have hlt := abs_lt.mp (hsin_lt _ hx); exact ⟨by linarith, by linarith⟩
    have ha2 : torusThickInvPhi w 1 ≠ -1 ∧ torusThickInvPhi w 1 ≠ 1 := by
      rw [hinv_φ]; simp only [rotAngle2D, torusBaseE0, WithLp.ofLp_toLp, Matrix.cons_val_one,
        Matrix.cons_val_zero, mul_one, mul_zero, add_zero]
      have hlt := abs_lt.mp (hsin_lt _ hy); exact ⟨by linarith, by linarith⟩
    have h1 : DifferentiableAt ℝ (fun q : Euc4 => Real.arcsin (-(torusThickInvTheta q 1))) w :=
      DifferentiableAt.comp (f := fun q : Euc4 => -(torusThickInvTheta q 1)) (g := Real.arcsin) w
        (Real.differentiableAt_arcsin.mpr ha1)
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt.comp w hth_diff).neg)
    have h2 : DifferentiableAt ℝ (fun q : Euc4 => Real.arcsin (torusThickInvPhi q 1)) w :=
      DifferentiableAt.comp (f := fun q : Euc4 => torusThickInvPhi q 1) (g := Real.arcsin) w
        (Real.differentiableAt_arcsin.mpr ha2)
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt.comp w hph_diff)
    have hpi : DifferentiableAt ℝ (fun q : Euc4 => fun i : Fin 2 =>
        ![Real.arcsin (-(torusThickInvTheta q 1)), Real.arcsin (torusThickInvPhi q 1)] i) w := by
      refine differentiableAt_pi.mpr fun i => ?_
      fin_cases i
      · exact h1
      · exact h2
    exact euc2ProdToEuc4CLM.differentiableAt.comp w
      (((EuclideanSpace.equiv (Fin 2) ℝ).symm.differentiableAt.comp w hpi).prodMk hv_diff)
  have hopen : IsOpen {q : Euc4 | |(euc4ToEuc2Prod q).1 0| < 1 ∧ |(euc4ToEuc2Prod q).1 1| < 1 ∧
      ‖(euc4ToEuc2Prod q).2‖ < 2} :=
    (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4FstCLM.continuous).abs continuous_const).inter
      ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4FstCLM.continuous).abs continuous_const).inter
        (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
  have hev : (torusLocalChartInv4D ∘ torusLocalChart4D) =ᶠ[𝓝 z] id :=
    Filter.eventually_of_mem (hopen.mem_nhds ⟨hx, hy, hv⟩) fun q hq =>
      torusLocalChart4D_leftInv hq.1.le hq.2.1.le hq.2.2
  have hfd : (fderiv ℝ torusLocalChartInv4D w).comp (fderiv ℝ torusLocalChart4D z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z hinv_diff (contDiff_torusLocalChart4D.differentiable (by simp) z),
      hev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ torusLocalChart4D z) := fun a b hab => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hfd
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hfd
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [← ha, hab, hb]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Explicit convex ellipse-to-circle radial collar map on `{1 ≤ ‖u‖ ≤ 2}` mapping the inner circle
`‖u‖ = 1` onto `(a₀ u₀, b₀ u₁)` and the outer circle `‖u‖ = 2` onto `(R_out / 2) • u` (radius `R_out`). -/
def ellipToCircle2D (a₀ b₀ R_out : ℝ) (u : Euc2) : Euc2 :=
  let r := ‖u‖
  WithLp.toLp 2 ![(a₀ + (R_out - a₀) * (r - 1)) * (u 0 / r),
    (b₀ + (R_out - b₀) * (r - 1)) * (u 1 / r)]

lemma ellipToCircle2D_inner (a₀ b₀ R_out : ℝ) {u : Euc2} (hu : ‖u‖ = 1) :
    ellipToCircle2D a₀ b₀ R_out u = WithLp.toLp 2 ![a₀ * u 0, b₀ * u 1] := by
  ext i; fin_cases i <;> simp [ellipToCircle2D, hu]

lemma ellipToCircle2D_outer (a₀ b₀ R_out : ℝ) {u : Euc2} (hu : ‖u‖ = 2) :
    ellipToCircle2D a₀ b₀ R_out u = (R_out / 2 : ℝ) • u := by
  ext i; fin_cases i <;> simp [ellipToCircle2D, hu] <;> ring

lemma contDiffOn_ellipToCircle2D (a₀ b₀ R_out : ℝ) :
    ContDiffOn ℝ ∞ (ellipToCircle2D a₀ b₀ R_out) {u : Euc2 | u ≠ 0} := by
  let U : Set Euc2 := {u : Euc2 | u ≠ 0}
  have hr : ContDiffOn ℝ ∞ (fun u : Euc2 => ‖u‖) U := fun u hu => (contDiffAt_norm ℝ hu).contDiffWithinAt
  have hrinv : ContDiffOn ℝ ∞ (fun u : Euc2 => ‖u‖⁻¹) U := hr.inv fun u hu => norm_ne_zero_iff.mpr hu
  have hu0 : ContDiffOn ℝ ∞ (fun u : Euc2 => u 0) U := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn
  have hu1 : ContDiffOn ℝ ∞ (fun u : Euc2 => u 1) U := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn
  have hpi : ContDiffOn ℝ ∞ (fun u : Euc2 => fun i : Fin 2 =>
      ![(a₀ + (R_out - a₀) * (‖u‖ - 1)) * (u 0 * ‖u‖⁻¹),
        (b₀ + (R_out - b₀) * (‖u‖ - 1)) * (u 1 * ‖u‖⁻¹)] i) U := by
    refine contDiffOn_pi.mpr fun i => ?_
    fin_cases i
    · exact (contDiffOn_const.add (contDiffOn_const.mul (hr.sub contDiffOn_const))).mul (hu0.mul hrinv)
    · exact (contDiffOn_const.add (contDiffOn_const.mul (hr.sub contDiffOn_const))).mul (hu1.mul hrinv)
  have hEq : Set.EqOn (ellipToCircle2D a₀ b₀ R_out)
      (fun u => (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![(a₀ + (R_out - a₀) * (‖u‖ - 1)) * (u 0 * ‖u‖⁻¹),
          (b₀ + (R_out - b₀) * (‖u‖ - 1)) * (u 1 * ‖u‖⁻¹)]) U := fun u _ => by
    ext i; fin_cases i <;> simp [ellipToCircle2D, div_eq_mul_inv]
  exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn hpi).congr hEq

lemma ellipToCircle2D_injOn {a₀ b₀ R_out : ℝ} (ha0 : 0 < a₀) (hb0 : 0 < b₀)
    (haR : a₀ < R_out) (hbR : b₀ < R_out) :
    Set.InjOn (ellipToCircle2D a₀ b₀ R_out) {u : Euc2 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 2} := by
  rintro u₁ hu₁ u₂ hu₂ hEq
  let α : ℝ → ℝ := fun r => a₀ + (R_out - a₀) * (r - 1)
  let β : ℝ → ℝ := fun r => b₀ + (R_out - b₀) * (r - 1)
  have hα_pos : ∀ r, 1 ≤ r → 0 < α r := fun r hr => by dsimp [α]; nlinarith
  have hβ_pos : ∀ r, 1 ≤ r → 0 < β r := fun r hr => by dsimp [β]; nlinarith
  have h0 : α ‖u₁‖ * (u₁ 0 / ‖u₁‖) = α ‖u₂‖ * (u₂ 0 / ‖u₂‖) := by
    have := congrArg (fun v : Euc2 => v 0) hEq; simpa [ellipToCircle2D, α] using this
  have h1 : β ‖u₁‖ * (u₁ 1 / ‖u₁‖) = β ‖u₂‖ * (u₂ 1 / ‖u₂‖) := by
    have := congrArg (fun v : Euc2 => v 1) hEq; simpa [ellipToCircle2D, β] using this
  have hunit : ∀ u : Euc2, 1 ≤ ‖u‖ → (u 0 / ‖u‖) ^ 2 + (u 1 / ‖u‖) ^ 2 = 1 := fun u hu => by
    have hsq := euc2_norm_sq_expand u
    have hne : ‖u‖ ≠ 0 := by linarith
    field_simp [hne]; linarith
  have hr_eq : ‖u₁‖ = ‖u₂‖ := by
    let x₁ := u₁ 0 / ‖u₁‖; let y₁ := u₁ 1 / ‖u₁‖
    let x₂ := u₂ 0 / ‖u₂‖; let y₂ := u₂ 1 / ‖u₂‖
    let a₁ := α ‖u₁‖; let a₂ := α ‖u₂‖
    let b₁ := β ‖u₁‖; let b₂ := β ‖u₂‖
    have ha1_pos : 0 < a₁ := hα_pos ‖u₁‖ hu₁.1
    have ha2_pos : 0 < a₂ := hα_pos ‖u₂‖ hu₂.1
    have hb1_pos : 0 < b₁ := hβ_pos ‖u₁‖ hu₁.1
    have hb2_pos : 0 < b₂ := hβ_pos ‖u₂‖ hu₂.1
    have h0' : a₁ ^ 2 * x₁ ^ 2 = a₂ ^ 2 * x₂ ^ 2 := by
      have h : a₁ * x₁ = a₂ * x₂ := h0
      linear_combination (a₁ * x₁ + a₂ * x₂) * h
    have h1' : b₁ ^ 2 * y₁ ^ 2 = b₂ ^ 2 * y₂ ^ 2 := by
      have h : b₁ * y₁ = b₂ * y₂ := h1
      linear_combination (b₁ * y₁ + b₂ * y₂) * h
    have hsq1 : x₁ ^ 2 + y₁ ^ 2 = 1 := hunit u₁ hu₁.1
    have hsq2 : x₂ ^ 2 + y₂ ^ 2 = 1 := hunit u₂ hu₂.1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ha_lt : a₁ < a₂ := by dsimp [a₁, a₂, α]; nlinarith only [haR, hlt]
      have hb_lt : b₁ < b₂ := by dsimp [b₁, b₂, β]; nlinarith only [hbR, hlt]
      have ha2 : a₁ ^ 2 < a₂ ^ 2 := by nlinarith only [ha1_pos, ha2_pos, ha_lt]
      have hb2 : b₁ ^ 2 < b₂ ^ 2 := by nlinarith only [hb1_pos, hb2_pos, hb_lt]
      have hc0 : x₂ ^ 2 ≤ x₁ ^ 2 := by nlinarith only [h0', ha2, ha1_pos, sq_nonneg x₂]
      have hc1 : y₂ ^ 2 ≤ y₁ ^ 2 := by nlinarith only [h1', hb2, hb1_pos, sq_nonneg y₂]
      by_cases hz : x₂ = 0
      · have hz1 : y₂ ^ 2 = 1 := by rw [hz] at hsq2; linarith only [hsq2]
        have hlt1 : y₂ ^ 2 < y₁ ^ 2 := by nlinarith only [h1', hb2, hb1_pos, hz1]
        linarith only [hsq1, hsq2, hc0, hlt1]
      · have hp : 0 < x₂ ^ 2 := sq_pos_of_ne_zero hz
        have hlt0 : x₂ ^ 2 < x₁ ^ 2 := by nlinarith only [h0', ha2, ha1_pos, hp]
        linarith only [hsq1, hsq2, hlt0, hc1]
    · have ha_lt : a₂ < a₁ := by dsimp [a₁, a₂, α]; nlinarith only [haR, hgt]
      have hb_lt : b₂ < b₁ := by dsimp [b₁, b₂, β]; nlinarith only [hbR, hgt]
      have ha2 : a₂ ^ 2 < a₁ ^ 2 := by nlinarith only [ha1_pos, ha2_pos, ha_lt]
      have hb2 : b₂ ^ 2 < b₁ ^ 2 := by nlinarith only [hb1_pos, hb2_pos, hb_lt]
      have hc0 : x₁ ^ 2 ≤ x₂ ^ 2 := by nlinarith only [h0', ha2, ha2_pos, sq_nonneg x₁]
      have hc1 : y₁ ^ 2 ≤ y₂ ^ 2 := by nlinarith only [h1', hb2, hb2_pos, sq_nonneg y₁]
      by_cases hz : x₁ = 0
      · have hz1 : y₁ ^ 2 = 1 := by rw [hz] at hsq1; linarith only [hsq1]
        have hlt1 : y₁ ^ 2 < y₂ ^ 2 := by nlinarith only [h1', hb2, hb2_pos, hz1]
        linarith only [hsq1, hsq2, hc0, hlt1]
      · have hp : 0 < x₁ ^ 2 := sq_pos_of_ne_zero hz
        have hlt0 : x₁ ^ 2 < x₂ ^ 2 := by nlinarith only [h0', ha2, ha2_pos, hp]
        linarith only [hsq1, hsq2, hlt0, hc1]
  rw [hr_eq] at h0 h1
  have hu0 : u₁ 0 = u₂ 0 := by
    have := mul_left_cancel₀ (hα_pos ‖u₂‖ hu₂.1).ne' h0
    exact (div_left_inj' (by linarith [hu₂.1] : ‖u₂‖ ≠ 0)).mp this
  have hu1 : u₁ 1 = u₂ 1 := by
    have := mul_left_cancel₀ (hβ_pos ‖u₂‖ hu₂.1).ne' h1
    exact (div_left_inj' (by linarith [hu₂.1] : ‖u₂‖ ≠ 0)).mp this
  ext i; fin_cases i <;> assumption

lemma ellipToCircle2D_bijective_fderiv {a₀ b₀ R_out : ℝ} (haR : a₀ < R_out) (hbR : b₀ < R_out)
    {u : Euc2} (hu : u ≠ 0)
    (hα_pos : 0 < a₀ + (R_out - a₀) * (‖u‖ - 1))
    (hβ_pos : 0 < b₀ + (R_out - b₀) * (‖u‖ - 1)) :
    Function.Bijective (fderiv ℝ (ellipToCircle2D a₀ b₀ R_out) u) := by
  let r := ‖u‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hu
  let θ : Euc2 := r⁻¹ • u
  have hθ_norm : ‖θ‖ = 1 := by
    dsimp only [θ]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos, inv_mul_cancel₀ hr_pos.ne']
  have hθ_sq : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by rw [← euc2_norm_sq_expand, hθ_norm]; norm_num
  let θp : Euc2 := WithLp.toLp 2 ![-(θ 1), θ 0]
  let α : ℝ := a₀ + (R_out - a₀) * (r - 1)
  let β : ℝ := b₀ + (R_out - b₀) * (r - 1)
  have hdiff : DifferentiableAt ℝ (ellipToCircle2D a₀ b₀ R_out) u :=
    ((contDiffOn_ellipToCircle2D a₀ b₀ R_out).contDiffAt (isOpen_ne.mem_nhds hu)).differentiableAt (by simp)
  have hdir : ∀ (γ : ℝ → Euc2) (ξ η : Euc2), γ 0 = u → HasDerivAt γ ξ 0 →
      HasDerivAt (ellipToCircle2D a₀ b₀ R_out ∘ γ) η 0 →
      fderiv ℝ (ellipToCircle2D a₀ b₀ R_out) u ξ = η := fun γ ξ η h0 hgd hcd => by
    have hf : HasFDerivAt (ellipToCircle2D a₀ b₀ R_out) (fderiv ℝ (ellipToCircle2D a₀ b₀ R_out) u) (γ 0) := by
      rw [h0]; exact hdiff.hasFDerivAt
    exact (hf.comp_hasDerivAt 0 hgd).unique hcd
  have hpairCLM : ∀ {f0 f1 : ℝ → ℝ} {d0 d1 : ℝ}, HasDerivAt f0 d0 0 → HasDerivAt f1 d1 0 →
      HasDerivAt (fun s => (WithLp.toLp 2 ![f0 s, f1 s] : Euc2)) (WithLp.toLp 2 ![d0, d1]) 0 := by
    intro f0 f1 d0 d1 hf0 hf1
    have hpi : HasDerivAt (fun s => fun i : Fin 2 => ![f0 s, f1 s] i) ![d0, d1] 0 := by
      rw [hasDerivAt_pi]; intro i; fin_cases i <;> assumption
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 hpi
  -- Direction 1: radial `γ₁(s) = (r + s) • θ`.
  have hξ1 : fderiv ℝ (ellipToCircle2D a₀ b₀ R_out) u θ =
      WithLp.toLp 2 ![(R_out - a₀) * θ 0, (R_out - b₀) * θ 1] := by
    let γ₁ : ℝ → Euc2 := fun s => (r + s) • θ
    have hγ0 : γ₁ 0 = u := by
      dsimp only [γ₁, θ]; rw [add_zero, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    have hγd : HasDerivAt γ₁ θ 0 :=
      (((hasDerivAt_const (0 : ℝ) r).add (hasDerivAt_id 0)).smul_const θ).congr_deriv (by simp)
    refine hdir γ₁ _ _ hγ0 hγd ?_
    have hev : (ellipToCircle2D a₀ b₀ R_out ∘ γ₁) =ᶠ[𝓝 (0 : ℝ)] fun s =>
        WithLp.toLp 2 ![(a₀ + (R_out - a₀) * (r + s - 1)) * θ 0, (b₀ + (R_out - b₀) * (r + s - 1)) * θ 1] := by
      filter_upwards [Ioi_mem_nhds (show -r < 0 by linarith)] with s hs
      have hrs : 0 < r + s := by linarith [show -r < s from hs]
      have hn : ‖(r + s) • θ‖ = r + s := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrs, hθ_norm, mul_one]
      change ellipToCircle2D a₀ b₀ R_out ((r + s) • θ) = _
      ext i; fin_cases i
      · change (a₀ + (R_out - a₀) * (‖(r + s) • θ‖ - 1)) * (((r + s) • θ) 0 / ‖(r + s) • θ‖) =
            (a₀ + (R_out - a₀) * (r + s - 1)) * θ 0
        rw [hn, PiLp.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hrs.ne']
      · change (b₀ + (R_out - b₀) * (‖(r + s) • θ‖ - 1)) * (((r + s) • θ) 1 / ‖(r + s) • θ‖) =
            (b₀ + (R_out - b₀) * (r + s - 1)) * θ 1
        rw [hn, PiLp.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hrs.ne']
    rw [hev.hasDerivAt_iff]
    refine hpairCLM ?_ ?_
    · exact (((hasDerivAt_const (0 : ℝ) a₀).add
        ((((hasDerivAt_const (0 : ℝ) r).add (hasDerivAt_id 0)).sub_const 1).const_mul (R_out - a₀))).mul_const (θ 0)).congr_deriv (by ring)
    · exact (((hasDerivAt_const (0 : ℝ) b₀).add
        ((((hasDerivAt_const (0 : ℝ) r).add (hasDerivAt_id 0)).sub_const 1).const_mul (R_out - b₀))).mul_const (θ 1)).congr_deriv (by ring)
  -- Direction 2: tangential `γ₂(s) = r • (cos s • θ + sin s • θp)`.
  have hξ2 : fderiv ℝ (ellipToCircle2D a₀ b₀ R_out) u (r • θp) =
      WithLp.toLp 2 ![-(α * θ 1), β * θ 0] := by
    let γ₂ : ℝ → Euc2 := fun s => r • (Real.cos s • θ + Real.sin s • θp)
    have hγ0 : γ₂ 0 = u := by
      dsimp only [γ₂, θ]; rw [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero,
        smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    have hrot : HasDerivAt (fun s : ℝ => Real.cos s • θ + Real.sin s • θp) θp 0 :=
      (((Real.hasDerivAt_cos 0).smul_const θ).add ((Real.hasDerivAt_sin 0).smul_const θp)).congr_deriv (by simp)
    refine hdir γ₂ _ _ hγ0 (hrot.const_smul r) ?_
    have hnorm : ∀ s : ℝ, ‖γ₂ s‖ = r := fun s => by
      have hsq : ‖Real.cos s • θ + Real.sin s • θp‖ ^ 2 = 1 := by
        rw [euc2_norm_sq_expand]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, θp, WithLp.ofLp_toLp,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        have hsc := Real.cos_sq_add_sin_sq s
        nlinarith only [hθ_sq, hsc]
      have h1 : ‖Real.cos s • θ + Real.sin s • θp‖ = 1 := by
        nlinarith only [hsq, norm_nonneg (Real.cos s • θ + Real.sin s • θp)]
      dsimp only [γ₂]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, h1, mul_one]
    have hcomp : (ellipToCircle2D a₀ b₀ R_out ∘ γ₂) = fun s =>
        WithLp.toLp 2 ![α * (Real.cos s * θ 0 - Real.sin s * θ 1),
          β * (Real.cos s * θ 1 + Real.sin s * θ 0)] := by
      funext s; change ellipToCircle2D a₀ b₀ R_out (γ₂ s) = _
      ext i; fin_cases i
      · change (a₀ + (R_out - a₀) * (‖γ₂ s‖ - 1)) * ((γ₂ s) 0 / ‖γ₂ s‖) =
            α * (Real.cos s * θ 0 - Real.sin s * θ 1)
        rw [hnorm s]
        change (a₀ + (R_out - a₀) * (r - 1)) * ((r * (Real.cos s * θ 0 + Real.sin s * (-(θ 1)))) / r) = _
        rw [mul_div_cancel_left₀ _ hr_pos.ne']; dsimp only [α, r]; ring
      · change (b₀ + (R_out - b₀) * (‖γ₂ s‖ - 1)) * ((γ₂ s) 1 / ‖γ₂ s‖) =
            β * (Real.cos s * θ 1 + Real.sin s * θ 0)
        rw [hnorm s]
        change (b₀ + (R_out - b₀) * (r - 1)) * ((r * (Real.cos s * θ 1 + Real.sin s * θ 0)) / r) = _
        rw [mul_div_cancel_left₀ _ hr_pos.ne']
    rw [hcomp]
    refine hpairCLM ?_ ?_
    · exact ((((Real.hasDerivAt_cos 0).mul_const (θ 0)).sub ((Real.hasDerivAt_sin 0).mul_const (θ 1))).const_mul α).congr_deriv (by simp)
    · exact ((((Real.hasDerivAt_cos 0).mul_const (θ 1)).add ((Real.hasDerivAt_sin 0).mul_const (θ 0))).const_mul β).congr_deriv (by simp)
  suffices hinj : Function.Injective (fderiv ℝ (ellipToCircle2D a₀ b₀ R_out) u) from
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  rw [injective_iff_map_eq_zero]; intro ξ hξ0
  let c₁ : ℝ := ξ 0 * θ 0 + ξ 1 * θ 1
  let c₂ : ℝ := (ξ 0 * θp 0 + ξ 1 * θp 1) / r
  have hξ_eq : ξ = c₁ • θ + c₂ • (r • θp) := by
    ext i; fin_cases i
    · change ξ 0 = c₁ * θ 0 + c₂ * (r * (-(θ 1)))
      dsimp only [c₁, c₂, θp]; simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hr_pos.ne']; linear_combination -ξ 0 * hθ_sq
    · change ξ 1 = c₁ * θ 1 + c₂ * (r * θ 0)
      dsimp only [c₁, c₂, θp]; simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hr_pos.ne']; linear_combination -ξ 1 * hθ_sq
  have happly : fderiv ℝ (ellipToCircle2D a₀ b₀ R_out) u (c₁ • θ + c₂ • (r • θp)) =
      c₁ • fderiv ℝ (ellipToCircle2D a₀ b₀ R_out) u θ + c₂ • fderiv ℝ (ellipToCircle2D a₀ b₀ R_out) u (r • θp) :=
    (map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))
  rw [hξ_eq, happly, hξ1, hξ2] at hξ0
  have heq0 : c₁ * ((R_out - a₀) * θ 0) + c₂ * (-(α * θ 1)) = 0 := by
    have := congrArg (fun v : Euc2 => v 0) hξ0; simpa using this
  have heq1 : c₁ * ((R_out - b₀) * θ 1) + c₂ * (β * θ 0) = 0 := by
    have := congrArg (fun v : Euc2 => v 1) hξ0; simpa using this
  have hdet : 0 < (R_out - a₀) * β * θ 0 ^ 2 + (R_out - b₀) * α * θ 1 ^ 2 := by
    have hda : 0 < (R_out - a₀) * β := mul_pos (by linarith) hβ_pos
    have hdb : 0 < (R_out - b₀) * α := mul_pos (by linarith) hα_pos
    by_cases h0 : θ 0 = 0
    · have h1 : θ 1 ^ 2 = 1 := by rw [h0] at hθ_sq; linarith only [hθ_sq]
      rw [h0, zero_pow two_ne_zero, mul_zero, zero_add, h1, mul_one]; exact hdb
    · have hp : 0 < θ 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith only [hda, hdb, hp, sq_nonneg (θ 1)]
  have hc1 : c₁ = 0 := by
    have hcomb : c₁ * ((R_out - a₀) * β * θ 0 ^ 2 + (R_out - b₀) * α * θ 1 ^ 2) = 0 := by
      linear_combination (β * θ 0) * heq0 + (α * θ 1) * heq1
    exact (mul_eq_zero.mp hcomb).resolve_right hdet.ne'
  have hc2 : c₂ = 0 := by
    have hcomb : c₂ * ((R_out - a₀) * β * θ 0 ^ 2 + (R_out - b₀) * α * θ 1 ^ 2) = 0 := by
      linear_combination -((R_out - b₀) * θ 1) * heq0 + ((R_out - a₀) * θ 0) * heq1
    exact (mul_eq_zero.mp hcomb).resolve_right hdet.ne'
  rw [hξ_eq, hc1, hc2]; simp

lemma ellipToCircle2D_norm_lt {a₀ b₀ R_out : ℝ} (ha0 : 0 < a₀) (hb0 : 0 < b₀)
    (haR : a₀ < R_out) (hbR : b₀ < R_out) {u : Euc2} (h1 : 1 ≤ ‖u‖) (h2 : ‖u‖ < 2) :
    ‖ellipToCircle2D a₀ b₀ R_out u‖ < R_out := by
  have hr_pos : 0 < ‖u‖ := by linarith
  have hα_pos : 0 < a₀ + (R_out - a₀) * (‖u‖ - 1) := by nlinarith
  have hβ_pos : 0 < b₀ + (R_out - b₀) * (‖u‖ - 1) := by nlinarith
  have hα_lt : a₀ + (R_out - a₀) * (‖u‖ - 1) < R_out := by nlinarith
  have hβ_lt : b₀ + (R_out - b₀) * (‖u‖ - 1) < R_out := by nlinarith
  have hunit : (u 0 / ‖u‖) ^ 2 + (u 1 / ‖u‖) ^ 2 = 1 := by
    have hsq := euc2_norm_sq_expand u; field_simp [hr_pos.ne']; linarith
  have hsq : ‖ellipToCircle2D a₀ b₀ R_out u‖ ^ 2 < R_out ^ 2 := by
    rw [euc2_norm_sq_expand]
    change ((a₀ + (R_out - a₀) * (‖u‖ - 1)) * (u 0 / ‖u‖)) ^ 2 +
        ((b₀ + (R_out - b₀) * (‖u‖ - 1)) * (u 1 / ‖u‖)) ^ 2 < R_out ^ 2
    rw [mul_pow, mul_pow]
    let α := a₀ + (R_out - a₀) * (‖u‖ - 1)
    let β := b₀ + (R_out - b₀) * (‖u‖ - 1)
    let x := u 0 / ‖u‖
    let y := u 1 / ‖u‖
    have ha2 : α ^ 2 < R_out ^ 2 := by nlinarith only [hα_pos, hα_lt]
    have hb2 : β ^ 2 < R_out ^ 2 := by nlinarith only [hβ_pos, hβ_lt]
    have hxy : x ^ 2 + y ^ 2 = 1 := hunit
    change α ^ 2 * x ^ 2 + β ^ 2 * y ^ 2 < R_out ^ 2
    by_cases hx0 : x = 0
    · have hy1 : y ^ 2 = 1 := by rw [hx0] at hxy; linarith only [hxy]
      rw [hx0, zero_pow two_ne_zero, mul_zero, zero_add, hy1, mul_one]; exact hb2
    · have hxp : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
      nlinarith only [ha2, hb2, hxy, hxp, sq_nonneg y]
  nlinarith [norm_nonneg (ellipToCircle2D a₀ b₀ R_out u)]

/-- **Flat-Top Inverted-U Arch Map `archMap4D c_s : Euc4 → Euc4`** inside `modelPuncturedTorus4D`:
Maps `{1/2 ≤ ‖y‖ ≤ 3/2, ‖v‖ ≤ 1}` (`t = ‖y‖ - 1/2 ∈ [0, 1]`, `φ = ‖y‖⁻¹ • y`) smoothly and injectively
into `modelPuncturedTorus4D`, connecting:
- `‖y‖ = 1/2` (`t = 0`) to `torusBasisBMap (φ, (-1/2 + ρ_B v₀, -(ρ_B v₁)))` (`C_B^-`),
- `‖y‖ = 3/2` (`t = 1`) to `torusBasisBMap (φ, (+1/2 - ρ_B v₀, -(ρ_B v₁)))` (`C_B^+`),
- flat roof `15/16 ≤ ‖y‖ ≤ 17/16` (`7/16 ≤ t ≤ 9/16`) to exact Cartesian product
  `torusThickMap (rotAngle2D ((‖y‖ - 1) / (8 * archHeight)) torusAntiE0) φ (-1/2 - c_s v₀, c_s v₁)`,
with `v₀ ≤ -1/5` EVERYWHERE (strictly disjoint from `torusPantsBase4D` and `torusBendNeck4D`)! -/
def archMap4D (c_s : ℝ) (z : Euc4) : Euc4 :=
  let y := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  let t := ‖y‖ - 1 / 2
  let wScale := 2 * archDepth * c_s
  let ρ_B := wScale / archHeight
  let c₁ := archHeight / (2 * archDepth)
  let pF := archFrenet2D t (wScale * v 0)
  let r_v := 1 + (1 / (2 * archDepth)) * pF.1
  let α_θ := -(1 / 16 : ℝ) + (1 / (8 * archHeight)) * pF.2
  let v_arch := archV2D c₁ t r_v (-(ρ_B * v 1))
  torusThickMap (rotAngle2D α_θ torusAntiE0) (‖y‖⁻¹ • y) v_arch

/-- Open domain containing `{1/2 ≤ ‖y‖ ≤ 3/2, ‖v‖ ≤ 1}` on which `archMap4D` is `C^∞`. -/
def archOpenDom : Set Euc4 :=
  {z : Euc4 | 3 / 8 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 13 / 8 ∧
    ‖(euc4ToEuc2Prod z).2‖ < 5 / 4}

lemma isOpen_archOpenDom : IsOpen archOpenDom :=
  (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
    ((isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
      (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const))

lemma contDiffOn_archMap4D (c_s : ℝ) : ContDiffOn ℝ ∞ (archMap4D c_s) archOpenDom := by
  let U := archOpenDom
  have hnz : ∀ z ∈ U, (euc4ToEuc2Prod z).1 ≠ 0 := fun z hz => norm_ne_zero_iff.mp (by linarith [hz.1])
  have hnorm : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) U := fun z hz =>
    ((contDiffAt_norm ℝ (hnz z hz)).comp z euc4FstCLM.contDiff.contDiffAt).contDiffWithinAt
  have hφ : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1) U :=
    (hnorm.inv fun z hz => by linarith [hz.1]).smul euc4FstCLM.contDiff.contDiffOn
  have ht : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖ - 1 / 2) U :=
    hnorm.sub contDiffOn_const
  have hv0 : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2 0) U :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffOn
  have hv1 : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2 1) U :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffOn
  have hpF : ContDiffOn ℝ ∞ (fun z : Euc4 =>
      archFrenet2D (‖(euc4ToEuc2Prod z).1‖ - 1 / 2) ((2 * archDepth * c_s) * (euc4ToEuc2Prod z).2 0)) U :=
    contDiff_archFrenet2D.comp_contDiffOn (ht.prodMk (contDiffOn_const.mul hv0))
  have hr_v : ContDiffOn ℝ ∞ (fun z : Euc4 =>
      1 + (1 / (2 * archDepth)) * (archFrenet2D (‖(euc4ToEuc2Prod z).1‖ - 1 / 2) ((2 * archDepth * c_s) * (euc4ToEuc2Prod z).2 0)).1) U :=
    contDiffOn_const.add (contDiffOn_const.mul (contDiff_fst.comp_contDiffOn hpF))
  have hα : ContDiffOn ℝ ∞ (fun z : Euc4 =>
      -(1 / 16 : ℝ) + (1 / (8 * archHeight)) * (archFrenet2D (‖(euc4ToEuc2Prod z).1‖ - 1 / 2) ((2 * archDepth * c_s) * (euc4ToEuc2Prod z).2 0)).2) U :=
    contDiffOn_const.add (contDiffOn_const.mul (contDiff_snd.comp_contDiffOn hpF))
  have hθ : ContDiffOn ℝ ∞ (fun z : Euc4 =>
      rotAngle2D (-(1 / 16 : ℝ) + (1 / (8 * archHeight)) *
        (archFrenet2D (‖(euc4ToEuc2Prod z).1‖ - 1 / 2) ((2 * archDepth * c_s) * (euc4ToEuc2Prod z).2 0)).2) torusAntiE0) U := by
    have hEq : (fun z : Euc4 => rotAngle2D (-(1 / 16 : ℝ) + (1 / (8 * archHeight)) *
        (archFrenet2D (‖(euc4ToEuc2Prod z).1‖ - 1 / 2) ((2 * archDepth * c_s) * (euc4ToEuc2Prod z).2 0)).2) torusAntiE0) =
        fun z => WithLp.toLp 2 ![-Real.cos (-(1 / 16 : ℝ) + (1 / (8 * archHeight)) *
          (archFrenet2D (‖(euc4ToEuc2Prod z).1‖ - 1 / 2) ((2 * archDepth * c_s) * (euc4ToEuc2Prod z).2 0)).2),
          -Real.sin (-(1 / 16 : ℝ) + (1 / (8 * archHeight)) *
          (archFrenet2D (‖(euc4ToEuc2Prod z).1‖ - 1 / 2) ((2 * archDepth * c_s) * (euc4ToEuc2Prod z).2 0)).2)] := by
      funext z; ext i; fin_cases i <;> simp [rotAngle2D, torusAntiE0]
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
    fin_cases i
    · exact (Real.contDiff_cos.comp_contDiffOn hα).neg
    · exact (Real.contDiff_sin.comp_contDiffOn hα).neg
  have hv_arch : ContDiffOn ℝ ∞ (fun z : Euc4 =>
      archV2D (archHeight / (2 * archDepth)) (‖(euc4ToEuc2Prod z).1‖ - 1 / 2)
        (1 + (1 / (2 * archDepth)) * (archFrenet2D (‖(euc4ToEuc2Prod z).1‖ - 1 / 2) ((2 * archDepth * c_s) * (euc4ToEuc2Prod z).2 0)).1)
        (-(2 * archDepth * c_s / archHeight * (euc4ToEuc2Prod z).2 1))) U :=
    (contDiff_archV2D (archHeight / (2 * archDepth))).comp_contDiffOn
      ((ht.prodMk hr_v).prodMk ((contDiffOn_const.mul hv1).neg))
  have hsc0 : ContDiffOn ℝ ∞ (fun z : Euc4 => 1 + (1 / 4 : ℝ) *
      (archV2D (archHeight / (2 * archDepth)) (‖(euc4ToEuc2Prod z).1‖ - 1 / 2)
        (1 + (1 / (2 * archDepth)) * (archFrenet2D (‖(euc4ToEuc2Prod z).1‖ - 1 / 2) ((2 * archDepth * c_s) * (euc4ToEuc2Prod z).2 0)).1)
        (-(2 * archDepth * c_s / archHeight * (euc4ToEuc2Prod z).2 1))) 0) U :=
    contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hv_arch))
  have hsc1 : ContDiffOn ℝ ∞ (fun z : Euc4 => 1 + (1 / 4 : ℝ) *
      (archV2D (archHeight / (2 * archDepth)) (‖(euc4ToEuc2Prod z).1‖ - 1 / 2)
        (1 + (1 / (2 * archDepth)) * (archFrenet2D (‖(euc4ToEuc2Prod z).1‖ - 1 / 2) ((2 * archDepth * c_s) * (euc4ToEuc2Prod z).2 0)).1)
        (-(2 * archDepth * c_s / archHeight * (euc4ToEuc2Prod z).2 1))) 1) U :=
    contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hv_arch))
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn ((hsc0.smul hθ).prodMk (hsc1.smul hφ))

lemma archMap4D_inner_seam (c_s : ℝ) {z : Euc4} (hr : ‖(euc4ToEuc2Prod z).1‖ = 1 / 2) :
    archMap4D c_s z = torusThickMap
      (rotAngle2D ((1 / 8 : ℝ) * (-(1 / 2 : ℝ) + (2 * archDepth * c_s / archHeight) * (euc4ToEuc2Prod z).2 0)) torusAntiE0)
      ((1 / 2 : ℝ)⁻¹ • (euc4ToEuc2Prod z).1)
      (rotAngle2D ((1 / 8 : ℝ) * (-((2 * archDepth * c_s / archHeight) * (euc4ToEuc2Prod z).2 1))) torusAntiE0) := by
  unfold archMap4D; dsimp only
  have ht0 : ‖(euc4ToEuc2Prod z).1‖ - 1 / 2 = 0 := by linarith
  rw [ht0, hr]
  simp only [archFrenet2D, archR0_zero, archS0_zero, archAngle_eq_zero (by norm_num : (0 : ℝ) ≤ 1 / 8),
    Real.sin_zero, Real.cos_zero, mul_zero, add_zero, zero_add, mul_one]
  rw [archV2D_eq_polar_of_zero (archBlendSigma_eq_zero_left (by norm_num)), one_smul]
  congr 1
  congr 1; ring

lemma archMap4D_outer_seam (c_s : ℝ) {z : Euc4} (hr : ‖(euc4ToEuc2Prod z).1‖ = 3 / 2) :
    archMap4D c_s z = torusThickMap
      (rotAngle2D ((1 / 8 : ℝ) * ((1 / 2 : ℝ) - (2 * archDepth * c_s / archHeight) * (euc4ToEuc2Prod z).2 0)) torusAntiE0)
      ((3 / 2 : ℝ)⁻¹ • (euc4ToEuc2Prod z).1)
      (rotAngle2D ((1 / 8 : ℝ) * (-((2 * archDepth * c_s / archHeight) * (euc4ToEuc2Prod z).2 1))) torusAntiE0) := by
  unfold archMap4D; dsimp only
  have ht1 : ‖(euc4ToEuc2Prod z).1‖ - 1 / 2 = 1 := by linarith
  rw [ht1, hr]
  have hH_ne : archHeight ≠ 0 := by linarith [archHeight_bounds.1]
  simp only [archFrenet2D, archR0_one, show archS0 1 = archHeight from rfl,
    archAngle_eq_pi (by norm_num : (7 / 8 : ℝ) ≤ 1), Real.sin_pi, Real.cos_pi, mul_zero, add_zero]
  rw [archV2D_eq_polar_of_zero (archBlendSigma_eq_zero_right (by norm_num)), one_smul]
  congr 1
  congr 1; field_simp [hH_ne]; ring

lemma archMap4D_flat_roof (c_s : ℝ) {z : Euc4}
    (h1 : 15 / 16 ≤ ‖(euc4ToEuc2Prod z).1‖) (h2 : ‖(euc4ToEuc2Prod z).1‖ ≤ 17 / 16) :
    archMap4D c_s z = torusThickMap
      (rotAngle2D ((‖(euc4ToEuc2Prod z).1‖ - 1) / (8 * archHeight)) torusAntiE0)
      (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1)
      (WithLp.toLp 2 ![-(1 / 2 : ℝ) - c_s * (euc4ToEuc2Prod z).2 0, c_s * (euc4ToEuc2Prod z).2 1]) := by
  unfold archMap4D; dsimp only
  have ht1 : 7 / 16 ≤ ‖(euc4ToEuc2Prod z).1‖ - 1 / 2 := by linarith
  have ht2 : ‖(euc4ToEuc2Prod z).1‖ - 1 / 2 ≤ 9 / 16 := by linarith
  have h38 : 3 / 8 ≤ ‖(euc4ToEuc2Prod z).1‖ - 1 / 2 := by linarith
  have h58 : ‖(euc4ToEuc2Prod z).1‖ - 1 / 2 ≤ 5 / 8 := by linarith
  have hD_ne : archDepth ≠ 0 := by linarith [archDepth_bounds.1]
  have hH_ne : archHeight ≠ 0 := by linarith [archHeight_bounds.1]
  simp only [archFrenet2D, archAngle_eq_pi_div_two h38 h58, Real.sin_pi_div_two,
    Real.cos_pi_div_two, mul_zero, mul_one, add_zero, archR0_const_on_roof h38 h58,
    archS0_linear_on_roof h38 h58]
  rw [archV2D_eq_cart_of_one (archBlendSigma_eq_one_mid ht1 ht2)]
  congr 1
  · congr 1; field_simp [hH_ne]; ring
  · ext i; fin_cases i
    · change -(1 + 1 / (2 * archDepth) * (-archDepth + 2 * archDepth * c_s * (euc4ToEuc2Prod z).2 0)) =
          -(1 / 2 : ℝ) - c_s * (euc4ToEuc2Prod z).2 0
      field_simp [hD_ne]; ring
    · change -(archHeight / (2 * archDepth)) * -(2 * archDepth * c_s / archHeight * (euc4ToEuc2Prod z).2 1) =
          c_s * (euc4ToEuc2Prod z).2 1
      field_simp [hD_ne, hH_ne]

/-- Key geometric bounds for `archMap4D c_s` on the entire arch annulus `{1/2 ≤ ‖y‖ ≤ 3/2, ‖v‖ ≤ 1}`:
every point lies in `modelPuncturedTorus4D`, with `v_arch 0 ≤ -1/5` and `|α_θ| ≤ 3/32`! -/
lemma archMap4D_geom_bounds {c_s : ℝ} (hc0 : 0 < c_s) (hc64 : c_s ≤ 1 / 64)
    {z : Euc4} (hr1 : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖) (hr2 : ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2)
    (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    let y := (euc4ToEuc2Prod z).1
    let v := (euc4ToEuc2Prod z).2
    let t := ‖y‖ - 1 / 2
    let wScale := 2 * archDepth * c_s
    let ρ_B := wScale / archHeight
    let c₁ := archHeight / (2 * archDepth)
    let pF := archFrenet2D t (wScale * v 0)
    let r_v := 1 + (1 / (2 * archDepth)) * pF.1
    let α_θ := -(1 / 16 : ℝ) + (1 / (8 * archHeight)) * pF.2
    let v_arch := archV2D c₁ t r_v (-(ρ_B * v 1))
    (11 / 24 : ℝ) ≤ r_v ∧ r_v ≤ 1 ∧ ‖v_arch‖ ≤ 1 ∧ |α_θ| ≤ 3 / 32 ∧
    v_arch 0 ≤ -(1 / 5 : ℝ) ∧
    archMap4D c_s z ∈ modelPuncturedTorus4D ∧
    (torusThickInvV (archMap4D c_s z)) 0 ≤ -(1 / 5 : ℝ) := by
  intro y v t wScale ρ_B c₁ pF r_v α_θ v_arch
  have hD := archDepth_bounds
  have hH := archHeight_bounds
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv
  have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv
  have hD_pos : 0 < archDepth := by linarith [hD.1]
  have hH_pos : 0 < archHeight := by linarith [hH.1]
  have hwScale_pos : 0 < wScale := by dsimp [wScale]; positivity
  have hlamR_w : (1 / (2 * archDepth)) * wScale = c_s := by dsimp [wScale]; field_simp [hD_pos.ne']
  have hrv_eq : r_v = 1 + (1 / (2 * archDepth)) * archR0 t + c_s * v 0 * Real.sin (archAngle t) := by
    dsimp [r_v, pF, archFrenet2D, wScale]; field_simp [hD_pos.ne']; ring
  have hterm_le : |c_s * v 0 * Real.sin (archAngle t)| ≤ c_s := by
    rw [abs_mul, abs_mul, abs_of_pos hc0]
    have h1 : c_s * |v 0| ≤ c_s := mul_le_of_le_one_right hc0.le hv0
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans h1
  have hR0_b := archR0_bounds ht0 ht1
  have hrv_lo : 11 / 24 ≤ r_v := by
    rw [hrv_eq]
    have h1 : -(1 / 2 : ℝ) ≤ (1 / (2 * archDepth)) * archR0 t := by
      have : -(1 / 2 : ℝ) = (1 / (2 * archDepth)) * (-archDepth) := by field_simp [hD_pos.ne']
      rw [this]; exact mul_le_mul_of_nonneg_left hR0_b.1 (by positivity)
    linarith [(abs_le.mp hterm_le).1]
  have hrv_hi : r_v ≤ 1 := by
    rw [hrv_eq]
    by_cases h1 : t ≤ 1 / 8
    · rw [archAngle_eq_zero h1, Real.sin_zero, mul_zero, add_zero]
      have : (1 / (2 * archDepth)) * archR0 t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hR0_b.2
      linarith
    · by_cases h2 : 7 / 8 ≤ t
      · rw [archAngle_eq_pi h2, Real.sin_pi, mul_zero, add_zero]
        have : (1 / (2 * archDepth)) * archR0 t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hR0_b.2
        linarith
      · have hmid := archR0_le_neg_eighth_mid (le_of_not_ge h1) (le_of_not_ge h2)
        have hlam_ge : (4 / 3 : ℝ) ≤ 1 / (2 * archDepth) := by
          rw [le_div_iff₀ (by positivity)]; linarith [hD.2]
        have hmul : (1 / (2 * archDepth)) * archR0 t ≤ -(1 / 6 : ℝ) := by nlinarith
        linarith [(abs_le.mp hterm_le).2]
  have hρB_pos : 0 < ρ_B := by dsimp [ρ_B]; positivity
  have hρB_le : ρ_B ≤ 3 / 64 := by
    dsimp [ρ_B, wScale]; rw [div_le_iff₀ hH_pos]; nlinarith [hD.2, hH.1]
  have hw1_le : |-(ρ_B * v 1)| ≤ 3 / 64 := by
    rw [abs_neg, abs_mul, abs_of_pos hρB_pos]
    exact (mul_le_of_le_one_right hρB_pos.le hv1).trans hρB_le
  have hc1_w1 : c₁ * (-(ρ_B * v 1)) = -(c_s * v 1) := by
    dsimp [c₁, ρ_B, wScale]; field_simp [hD_pos.ne', hH_pos.ne']
  have hv_norm : ‖v_arch‖ ≤ 1 := by
    by_cases hσ : archBlendSigma t = 0
    · dsimp only [v_arch]; rw [archV2D_eq_polar_of_zero hσ, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
        norm_rotAngle2D]
      have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
      have h1 : ‖torusAntiE0‖ = 1 := by nlinarith [norm_nonneg torusAntiE0]
      rw [h1, mul_one]; exact hrv_hi
    · have ht_mid1 : 13 / 32 < t := by by_contra h; exact hσ (archBlendSigma_eq_zero_left (not_lt.mp h))
      have ht_mid2 : t < 19 / 32 := by by_contra h; exact hσ (archBlendSigma_eq_zero_right (not_lt.mp h))
      have hmid := archR0_le_neg_eighth_mid (t := t) (by linarith) (by linarith)
      have hlam_ge : (4 / 3 : ℝ) ≤ 1 / (2 * archDepth) := by rw [le_div_iff₀ (by positivity)]; linarith [hD.2]
      have hrv_78 : r_v ≤ 7 / 8 := by
        rw [hrv_eq]
        have hmul : (1 / (2 * archDepth)) * archR0 t ≤ -(1 / 6 : ℝ) := by nlinarith only [hmid, hlam_ge]
        linarith only [hmul, (abs_le.mp hterm_le).2, hc64]
      set σ := archBlendSigma t
      set θw := -(ρ_B * v 1) / 8
      have hσb : 0 ≤ σ ∧ σ ≤ 1 := archBlendSigma_bounds t
      have hθw_abs : |θw| ≤ 1 / 16 := by
        dsimp only [θw]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hw1_le]
      have h0_abs : |v_arch 0| ≤ 7 / 8 := by
        change |-r_v * ((1 - σ) * Real.cos θw + σ)| ≤ 7 / 8
        rw [abs_mul, abs_neg, abs_of_pos (by linarith only [hrv_lo])]
        have hcos_le : Real.cos θw ≤ 1 := Real.cos_le_one θw
        have hcos_ge : 0 ≤ Real.cos θw := by
          have hsq : θw ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith only [hθw_abs, abs_nonneg θw]
          linarith only [hsq, Real.one_sub_sq_div_two_le_cos (x := θw)]
        have hcomb_nn : 0 ≤ (1 - σ) * Real.cos θw + σ := by nlinarith only [hσb.1, hσb.2, hcos_ge]
        have hcomb_le : (1 - σ) * Real.cos θw + σ ≤ 1 := by nlinarith only [hσb.1, hσb.2, hcos_le]
        rw [abs_of_nonneg hcomb_nn]
        nlinarith only [hrv_lo, hrv_78, hcomb_nn, hcomb_le]
      have h1_abs : |v_arch 1| ≤ 1 / 8 := by
        change |-((1 - σ) * r_v * Real.sin θw + σ * c₁ * -(ρ_B * v 1))| ≤ 1 / 8
        rw [abs_neg, show σ * c₁ * -(ρ_B * v 1) = σ * (c₁ * -(ρ_B * v 1)) by ring, hc1_w1]
        have hsin : |Real.sin θw| ≤ 1 / 16 := Real.abs_sin_le_abs.trans hθw_abs
        have ht1' : |(1 - σ) * r_v * Real.sin θw| ≤ 1 / 16 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hσb.2]), abs_of_pos (by linarith only [hrv_lo])]
          have h1 : (1 - σ) * r_v ≤ 1 := by nlinarith only [hσb.1, hσb.2, hrv_lo, hrv_hi]
          nlinarith only [h1, hsin, abs_nonneg (Real.sin θw), hσb.2, hrv_lo]
        have ht2' : |σ * -(c_s * v 1)| ≤ 1 / 64 := by
          rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hσb.1, abs_of_pos hc0]
          have h1 : c_s * |v 1| ≤ 1 / 64 := by nlinarith only [hc0, hc64, hv1, abs_nonneg (v 1)]
          nlinarith only [h1, hσb.1, hσb.2, hc0, abs_nonneg (v 1)]
        linarith only [ht1', ht2', abs_add_le ((1 - σ) * r_v * Real.sin θw) (σ * -(c_s * v 1))]
      have hsq : ‖v_arch‖ ^ 2 ≤ 1 := by
        rw [euc2_norm_sq_expand, ← sq_abs (v_arch 0), ← sq_abs (v_arch 1)]
        nlinarith only [h0_abs, h1_abs, abs_nonneg (v_arch 0), abs_nonneg (v_arch 1)]
      nlinarith only [hsq, norm_nonneg v_arch]
  have hv0_le : v_arch 0 ≤ -(1 / 5 : ℝ) := by
    set σ := archBlendSigma t
    set θw := -(ρ_B * v 1) / 8
    change -r_v * ((1 - σ) * Real.cos θw + σ) ≤ -(1 / 5 : ℝ)
    have hσb : 0 ≤ σ ∧ σ ≤ 1 := archBlendSigma_bounds t
    have hθw_abs : |θw| ≤ 1 / 16 := by
      dsimp only [θw]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hw1_le]
    have hcos : 1 / 2 ≤ Real.cos θw := by
      have hsq : θw ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith only [hθw_abs, abs_nonneg θw]
      linarith only [hsq, Real.one_sub_sq_div_two_le_cos (x := θw)]
    have hge : 1 / 2 ≤ (1 - σ) * Real.cos θw + σ := by nlinarith only [hσb.1, hσb.2, hcos]
    nlinarith only [hrv_lo, hge]
  have hα_le : |α_θ| ≤ 3 / 32 := by
    have hS0_0 : 0 ≤ archS0 t := archS0_zero ▸ archS0_mono ht0
    have hS0_H : archS0 t ≤ archHeight := archS0_mono ht1
    have hdiv_b : -(1 / 16 : ℝ) ≤ -(1 / 16 : ℝ) + (1 / (8 * archHeight)) * archS0 t ∧
        -(1 / 16 : ℝ) + (1 / (8 * archHeight)) * archS0 t ≤ 1 / 16 := by
      have h1 : 0 ≤ (1 / (8 * archHeight)) * archS0 t := mul_nonneg (by positivity) hS0_0
      have h2 : (1 / (8 * archHeight)) * archS0 t ≤ 1 / 8 := by
        calc (1 / (8 * archHeight)) * archS0 t ≤ (1 / (8 * archHeight)) * archHeight :=
              mul_le_mul_of_nonneg_left hS0_H (by positivity)
          _ = 1 / 8 := by field_simp [hH_pos.ne']
      constructor <;> linarith
    have hpert : |(1 / (8 * archHeight)) * (wScale * v 0 * Real.cos (archAngle t))| ≤ 1 / 32 := by
      have h1 : (1 / (8 * archHeight)) * wScale = ρ_B / 8 := by dsimp [ρ_B]; ring
      rw [show (1 / (8 * archHeight)) * (wScale * v 0 * Real.cos (archAngle t)) =
          (ρ_B / 8) * v 0 * Real.cos (archAngle t) by rw [← h1]; ring]
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < ρ_B / 8)]
      have hm1 : (ρ_B / 8) * |v 0| ≤ 1 / 32 := by nlinarith [hρB_pos, hρB_le, hv0]
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans hm1
    have hα_eq : α_θ = (-(1 / 16 : ℝ) + (1 / (8 * archHeight)) * archS0 t) +
        (1 / (8 * archHeight)) * (wScale * v 0 * Real.cos (archAngle t)) := by
      dsimp [α_θ, pF, archFrenet2D]; ring
    rw [hα_eq, abs_le]; constructor <;> linarith [(abs_le.mp hpert).1, (abs_le.mp hpert).2]
  have hθ1 : ‖rotAngle2D α_θ torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
    nlinarith only [hsq, norm_nonneg torusAntiE0]
  have hy_pos : 0 < ‖y‖ := by linarith only [hr1]
  have hφ1 : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hy_pos, inv_mul_cancel₀ hy_pos.ne']
  have htor : archMap4D c_s z ∈ modelPuncturedTorus4D := by
    refine ⟨((⟨_, mem_sphere_zero_iff_norm.mpr hθ1⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hφ1⟩),
      ⟨v_arch, mem_closedBall_zero_iff.mpr hv_norm⟩), ⟨?_, mem_univ _⟩, rfl⟩
    change (1 / 16 : ℝ) ≤ ‖rotAngle2D α_θ torusAntiE0 - torusBaseE0‖ ^ 2 + ‖‖y‖⁻¹ • y - torusBaseE0‖ ^ 2
    have h1 : ‖rotAngle2D α_θ torusAntiE0 - torusBaseE0‖ ^ 2 = 2 + 2 * Real.cos α_θ := by
      rw [euc2_norm_sq_expand]
      simp only [PiLp.sub_apply, rotAngle2D, torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero, add_zero]
      have hcs := Real.cos_sq_add_sin_sq α_θ; nlinarith only [hcs]
    have hcos : 1 / 2 ≤ Real.cos α_θ := by
      have hsq : α_θ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [hα_le, abs_nonneg α_θ]
      linarith only [hsq, Real.one_sub_sq_div_two_le_cos (x := α_θ)]
    nlinarith only [h1, hcos, sq_nonneg ‖‖y‖⁻¹ • y - torusBaseE0‖]
  have hinv_v : (torusThickInvV (archMap4D c_s z)) 0 ≤ -(1 / 5 : ℝ) := by
    have hi := torusThickInv_leftInverse hθ1 hφ1 hv_norm
    change (torusThickInvV (torusThickMap _ _ _)) 0 ≤ _
    rw [hi.2.2]; exact hv0_le
  exact ⟨hrv_lo, hrv_hi, hv_norm, hα_le, hv0_le, htor, hinv_v⟩

/-- **Global Injectivity of `archMap4D c_s`** on `{1/2 ≤ ‖y‖ ≤ 3/2, ‖v‖ ≤ 1}`! -/
theorem archMap4D_injOn {c_s : ℝ} (hc0 : 0 < c_s) (hc64 : c_s ≤ 1 / 64)
    (hcW : 2 * archDepth * c_s ≤ archMaxWidth) :
    Set.InjOn (archMap4D c_s)
      {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
  rintro z₁ ⟨h1l, h1u, hv1⟩ z₂ ⟨h2l, h2u, hv2⟩ hEq
  obtain ⟨hrv1_lo, _, hv1_norm, hα1_le, _, _, _⟩ := archMap4D_geom_bounds hc0 hc64 h1l h1u hv1
  obtain ⟨hrv2_lo, _, hv2_norm, hα2_le, _, _, _⟩ := archMap4D_geom_bounds hc0 hc64 h2l h2u hv2
  set y₁ := (euc4ToEuc2Prod z₁).1
  set v₁ := (euc4ToEuc2Prod z₁).2
  set y₂ := (euc4ToEuc2Prod z₂).1
  set v₂ := (euc4ToEuc2Prod z₂).2
  set t₁ := ‖y₁‖ - 1 / 2
  set t₂ := ‖y₂‖ - 1 / 2
  set wScale := 2 * archDepth * c_s
  set ρ_B := wScale / archHeight
  set c₁ := archHeight / (2 * archDepth)
  have hD := archDepth_bounds
  have hH := archHeight_bounds
  have hD_pos : 0 < archDepth := by linarith only [hD.1]
  have hH_pos : 0 < archHeight := by linarith only [hH.1]
  have hwScale_pos : 0 < wScale := by dsimp [wScale]; positivity
  have hρB_pos : 0 < ρ_B := by dsimp [ρ_B]; positivity
  have hc1_pos : 0 < c₁ := by dsimp [c₁]; positivity
  have hθ1_1 : ‖rotAngle2D (-(1 / 16) + 1 / (8 * archHeight) * (archFrenet2D t₁ (wScale * v₁ 0)).2) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
    nlinarith only [hsq, norm_nonneg torusAntiE0]
  have hθ1_2 : ‖rotAngle2D (-(1 / 16) + 1 / (8 * archHeight) * (archFrenet2D t₂ (wScale * v₂ 0)).2) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
    nlinarith only [hsq, norm_nonneg torusAntiE0]
  have hφ1_1 : ‖‖y₁‖⁻¹ • y₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith only [h1l]), inv_mul_cancel₀ (by linarith only [h1l])]
  have hφ1_2 : ‖‖y₂‖⁻¹ • y₂‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith only [h2l]), inv_mul_cancel₀ (by linarith only [h2l])]
  have hi1 := torusThickInv_leftInverse hθ1_1 hφ1_1 hv1_norm
  have hi2 := torusThickInv_leftInverse hθ1_2 hφ1_2 hv2_norm
  have hθ_eq : rotAngle2D (-(1 / 16) + 1 / (8 * archHeight) * (archFrenet2D t₁ (wScale * v₁ 0)).2) torusAntiE0 =
      rotAngle2D (-(1 / 16) + 1 / (8 * archHeight) * (archFrenet2D t₂ (wScale * v₂ 0)).2) torusAntiE0 := by
    have h := congrArg torusThickInvTheta hEq
    change torusThickInvTheta (torusThickMap _ _ _) = torusThickInvTheta (torusThickMap _ _ _) at h
    rwa [hi1.1, hi2.1] at h
  have hφ_eq : ‖y₁‖⁻¹ • y₁ = ‖y₂‖⁻¹ • y₂ := by
    have h := congrArg torusThickInvPhi hEq
    change torusThickInvPhi (torusThickMap _ _ _) = torusThickInvPhi (torusThickMap _ _ _) at h
    rwa [hi1.2.1, hi2.2.1] at h
  have hv_eq : archV2D c₁ t₁ (1 + 1 / (2 * archDepth) * (archFrenet2D t₁ (wScale * v₁ 0)).1) (-(ρ_B * v₁ 1)) =
      archV2D c₁ t₂ (1 + 1 / (2 * archDepth) * (archFrenet2D t₂ (wScale * v₂ 0)).1) (-(ρ_B * v₂ 1)) := by
    have h := congrArg torusThickInvV hEq
    change torusThickInvV (torusThickMap _ _ _) = torusThickInvV (torusThickMap _ _ _) at h
    rwa [hi1.2.2, hi2.2.2] at h
  have hα_eq : (-(1 / 16 : ℝ) + 1 / (8 * archHeight) * (archFrenet2D t₁ (wScale * v₁ 0)).2) =
      (-(1 / 16 : ℝ) + 1 / (8 * archHeight) * (archFrenet2D t₂ (wScale * v₂ 0)).2) := by
    have hs := congrArg (fun w : Euc2 => w 1) hθ_eq
    simp only [rotAngle2D, torusAntiE0, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero,
      mul_neg, mul_one, mul_zero, add_zero, neg_inj] at hs
    have hpi := Real.two_le_pi
    exact Real.injOn_sin
      ⟨by linarith only [hpi, (abs_le.mp hα1_le).1], by linarith only [hpi, (abs_le.mp hα1_le).2]⟩
      ⟨by linarith only [hpi, (abs_le.mp hα2_le).1], by linarith only [hpi, (abs_le.mp hα2_le).2]⟩ hs
  have hp2_eq : (archFrenet2D t₁ (wScale * v₁ 0)).2 = (archFrenet2D t₂ (wScale * v₂ 0)).2 :=
    mul_left_cancel₀ (show (1 / (8 * archHeight) : ℝ) ≠ 0 by positivity)
      (show (1 / (8 * archHeight)) * (archFrenet2D t₁ (wScale * v₁ 0)).2 =
          (1 / (8 * archHeight)) * (archFrenet2D t₂ (wScale * v₂ 0)).2 by linarith only [hα_eq])
  have hwScale_le : wScale ≤ 3 / 256 := by dsimp [wScale]; nlinarith only [hD.2, hc0, hc64]
  have hv1_0_abs : |v₁ 0| ≤ 1 := by have h := PiLp.norm_apply_le v₁ (0 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hv1
  have hv2_0_abs : |v₂ 0| ≤ 1 := by have h := PiLp.norm_apply_le v₂ (0 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hv2
  have hv1_1_abs : |v₁ 1| ≤ 1 := by have h := PiLp.norm_apply_le v₁ (1 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hv1
  have hv2_1_abs : |v₂ 1| ≤ 1 := by have h := PiLp.norm_apply_le v₂ (1 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hv2
  have hρB_le : ρ_B ≤ 3 / 64 := by dsimp [ρ_B, wScale]; rw [div_le_iff₀ hH_pos]; nlinarith only [hD.2, hH.1, hc0, hc64]
  have hsep : ∀ {t a : ℝ}, |a| ≤ 1 → (t < 3 / 8 → (archFrenet2D t (wScale * a)).2 < archHeight / 2 - 3 / 32) ∧
      (5 / 8 < t → archHeight / 2 + 3 / 32 < (archFrenet2D t (wScale * a)).2) := fun {t a} ha => by
    have hpert : |wScale * a * Real.cos (archAngle t)| ≤ 3 / 256 := by
      rw [abs_mul, abs_mul, abs_of_pos hwScale_pos]
      have h1 : wScale * |a| ≤ 3 / 256 := by nlinarith only [hwScale_pos, hwScale_le, ha, abs_nonneg a]
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans h1
    constructor
    · intro hlt
      have hm : archS0 t ≤ archS0 (3 / 8) := archS0_mono hlt.le
      rw [archS0_linear_on_roof le_rfl (by norm_num)] at hm
      dsimp [archFrenet2D]; linarith only [hm, (abs_le.mp hpert).2]
    · intro hgt
      have hm : archS0 (5 / 8) ≤ archS0 t := archS0_mono hgt.le
      rw [archS0_linear_on_roof (by norm_num) le_rfl] at hm
      dsimp [archFrenet2D]; linarith only [hm, (abs_le.mp hpert).1]
  have hroof_p2 : ∀ {t a : ℝ}, 3 / 8 ≤ t → t ≤ 5 / 8 → (archFrenet2D t (wScale * a)).2 = archHeight / 2 + (t - 1 / 2) :=
    fun {t a} h1 h2 => by
      dsimp [archFrenet2D]; rw [archAngle_eq_pi_div_two h1 h2, Real.cos_pi_div_two, mul_zero, add_zero,
        archS0_linear_on_roof h1 h2]
  -- Case split: either at least one `t` lies in `[13/32, 19/32]` (forcing BOTH into `[3/8, 5/8]`!) or NEITHER does (`σ = 0` for both!).
  have htv_eq : t₁ = t₂ ∧ v₁ = v₂ := by
    by_cases hmid : (13 / 32 ≤ t₁ ∧ t₁ ≤ 19 / 32) ∨ (13 / 32 ≤ t₂ ∧ t₂ ≤ 19 / 32)
    · have hboth : (3 / 8 ≤ t₁ ∧ t₁ ≤ 5 / 8) ∧ (3 / 8 ≤ t₂ ∧ t₂ ≤ 5 / 8) := by
        rcases hmid with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have hp1 := hroof_p2 (t := t₁) (a := v₁ 0) (by linarith only [ha]) (by linarith only [hb])
          refine ⟨⟨by linarith only [ha], by linarith only [hb]⟩, ?_, ?_⟩
          · by_contra h
            have hs := (hsep hv2_0_abs).1 (not_le.mp h)
            linarith only [ha, hp1, hp2_eq, hs]
          · by_contra h
            have hs := (hsep hv2_0_abs).2 (not_le.mp h)
            linarith only [hb, hp1, hp2_eq, hs]
        · have hp2 := hroof_p2 (t := t₂) (a := v₂ 0) (by linarith only [ha]) (by linarith only [hb])
          refine ⟨⟨?_, ?_⟩, by linarith only [ha], by linarith only [hb]⟩
          · by_contra h
            have hs := (hsep hv1_0_abs).1 (not_le.mp h)
            linarith only [ha, hp2, hp2_eq, hs]
          · by_contra h
            have hs := (hsep hv1_0_abs).2 (not_le.mp h)
            linarith only [hb, hp2, hp2_eq, hs]
      have hp1_r := hroof_p2 (t := t₁) (a := v₁ 0) hboth.1.1 hboth.1.2
      have hp2_r := hroof_p2 (t := t₂) (a := v₂ 0) hboth.2.1 hboth.2.2
      have ht_eq : t₁ = t₂ := by linarith only [hp1_r, hp2_r, hp2_eq]
      rw [ht_eq] at hv_eq
      have hrv1_pos : (0 : ℝ) < 1 + 1 / (2 * archDepth) * (archFrenet2D t₂ (wScale * v₁ 0)).1 := by
        have h : 11 / 24 ≤ 1 + 1 / (2 * archDepth) * (archFrenet2D t₁ (wScale * v₁ 0)).1 := hrv1_lo
        rw [ht_eq] at h; linarith only [h]
      have hrv2_pos : (0 : ℝ) < 1 + 1 / (2 * archDepth) * (archFrenet2D t₂ (wScale * v₂ 0)).1 := by
        have h : 11 / 24 ≤ 1 + 1 / (2 * archDepth) * (archFrenet2D t₂ (wScale * v₂ 0)).1 := hrv2_lo
        linarith only [h]
      have hw1_mem : -(ρ_B * v₁ 1) ∈ Set.Icc (-1 : ℝ) 1 :=
        abs_le.mp (by rw [abs_neg, abs_mul, abs_of_pos hρB_pos]; nlinarith only [hρB_pos, hρB_le, hv1_1_abs])
      have hw2_mem : -(ρ_B * v₂ 1) ∈ Set.Icc (-1 : ℝ) 1 :=
        abs_le.mp (by rw [abs_neg, abs_mul, abs_of_pos hρB_pos]; nlinarith only [hρB_pos, hρB_le, hv2_1_abs])
      have hrw : (1 + 1 / (2 * archDepth) * (archFrenet2D t₂ (wScale * v₁ 0)).1, -(ρ_B * v₁ 1)) =
          (1 + 1 / (2 * archDepth) * (archFrenet2D t₂ (wScale * v₂ 0)).1, -(ρ_B * v₂ 1)) :=
        archV2D_injOn_rw (c₁ := c₁) (t := t₂) hc1_pos
          (x₁ := (1 + 1 / (2 * archDepth) * (archFrenet2D t₂ (wScale * v₁ 0)).1, -(ρ_B * v₁ 1)))
          (x₂ := (1 + 1 / (2 * archDepth) * (archFrenet2D t₂ (wScale * v₂ 0)).1, -(ρ_B * v₂ 1)))
          ⟨hrv1_pos, hw1_mem⟩ ⟨hrv2_pos, hw2_mem⟩ hv_eq
      have hr_eq : (archFrenet2D t₂ (wScale * v₁ 0)).1 = (archFrenet2D t₂ (wScale * v₂ 0)).1 := by
        have h := congrArg Prod.fst hrw; dsimp at h
        exact mul_left_cancel₀ (show (1 / (2 * archDepth) : ℝ) ≠ 0 by positivity) (by linarith only [h])
      simp only [archFrenet2D, archAngle_eq_pi_div_two hboth.2.1 hboth.2.2, Real.sin_pi_div_two, mul_one] at hr_eq
      have hv0_eq : v₁ 0 = v₂ 0 := mul_left_cancel₀ hwScale_pos.ne' (by linarith only [hr_eq])
      have hv1_eq : v₁ 1 = v₂ 1 := mul_left_cancel₀ hρB_pos.ne' (by have h := congrArg Prod.snd hrw; dsimp at h; linarith only [h])
      exact ⟨ht_eq, by ext i; fin_cases i <;> assumption⟩
    · push Not at hmid
      have hσ1 : archBlendSigma t₁ = 0 := by
        by_cases h : t₁ ≤ 13 / 32
        · exact archBlendSigma_eq_zero_left h
        · exact archBlendSigma_eq_zero_right (le_of_lt (hmid.1 (le_of_not_ge h)))
      have hσ2 : archBlendSigma t₂ = 0 := by
        by_cases h : t₂ ≤ 13 / 32
        · exact archBlendSigma_eq_zero_left h
        · exact archBlendSigma_eq_zero_right (le_of_lt (hmid.2 (le_of_not_ge h)))
      rw [archV2D_eq_polar_of_zero hσ1, archV2D_eq_polar_of_zero hσ2] at hv_eq
      have hanti1 : ‖torusAntiE0‖ = 1 := by
        have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
        nlinarith only [hsq, norm_nonneg torusAntiE0]
      have hrv_eq : 1 + 1 / (2 * archDepth) * (archFrenet2D t₁ (wScale * v₁ 0)).1 =
          1 + 1 / (2 * archDepth) * (archFrenet2D t₂ (wScale * v₂ 0)).1 := by
        have hn := congrArg norm hv_eq
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith only [hrv1_lo]),
          abs_of_pos (by linarith only [hrv2_lo]), norm_rotAngle2D, norm_rotAngle2D, hanti1, mul_one, mul_one] at hn
        exact hn
      have hp1_eq : (archFrenet2D t₁ (wScale * v₁ 0)).1 = (archFrenet2D t₂ (wScale * v₂ 0)).1 :=
        mul_left_cancel₀ (show (1 / (2 * archDepth) : ℝ) ≠ 0 by positivity) (by linarith only [hrv_eq])
      have hF := archFrenet2D_injOn
        (⟨⟨by dsimp [t₁]; linarith only [h1l], by dsimp [t₁]; linarith only [h1u]⟩,
          abs_le.mp (by rw [abs_mul, abs_of_pos hwScale_pos]; nlinarith only [hwScale_pos, hcW, hv1_0_abs])⟩ :
          (t₁, wScale * v₁ 0) ∈ Set.Icc 0 1 ×ˢ Set.Icc (-archMaxWidth) archMaxWidth)
        (⟨⟨by dsimp [t₂]; linarith only [h2l], by dsimp [t₂]; linarith only [h2u]⟩,
          abs_le.mp (by rw [abs_mul, abs_of_pos hwScale_pos]; nlinarith only [hwScale_pos, hcW, hv2_0_abs])⟩ :
          (t₂, wScale * v₂ 0) ∈ Set.Icc 0 1 ×ˢ Set.Icc (-archMaxWidth) archMaxWidth)
        (Prod.ext hp1_eq hp2_eq)
      have ht_eq : t₁ = t₂ := congrArg Prod.fst hF
      have hv0_eq : v₁ 0 = v₂ 0 := mul_left_cancel₀ hwScale_pos.ne' (congrArg Prod.snd hF)
      rw [hrv_eq] at hv_eq
      have hrot_eq := smul_right_injective Euc2 (by linarith only [hrv2_lo] : (1 + 1 / (2 * archDepth) * _ : ℝ) ≠ 0) hv_eq
      have hs := congrArg (fun w : Euc2 => w 1) hrot_eq
      simp only [rotAngle2D, torusAntiE0, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero,
        mul_neg, mul_one, mul_zero, add_zero, neg_inj] at hs
      have hpi := Real.two_le_pi
      have ha1 : |(1 / 8 : ℝ) * -(ρ_B * v₁ 1)| ≤ 1 := by
        rw [abs_mul, abs_neg, abs_mul, abs_of_pos (by norm_num), abs_of_pos hρB_pos]
        nlinarith only [hρB_pos, hρB_le, hv1_1_abs]
      have ha2 : |(1 / 8 : ℝ) * -(ρ_B * v₂ 1)| ≤ 1 := by
        rw [abs_mul, abs_neg, abs_mul, abs_of_pos (by norm_num), abs_of_pos hρB_pos]
        nlinarith only [hρB_pos, hρB_le, hv2_1_abs]
      have hang := Real.injOn_sin
        ⟨by linarith only [hpi, (abs_le.mp ha1).1], by linarith only [hpi, (abs_le.mp ha1).2]⟩
        ⟨by linarith only [hpi, (abs_le.mp ha2).1], by linarith only [hpi, (abs_le.mp ha2).2]⟩ hs
      have hv1_eq : v₁ 1 = v₂ 1 := mul_left_cancel₀ hρB_pos.ne' (by linarith only [hang])
      exact ⟨ht_eq, by ext i; fin_cases i <;> assumption⟩
  have hnorm_y : ‖y₁‖ = ‖y₂‖ := by dsimp [t₁, t₂] at htv_eq; linarith only [htv_eq.1]
  have hy_eq : y₁ = y₂ := by
    have h := congrArg (‖y₁‖ • ·) hφ_eq
    rw [smul_smul, mul_inv_cancel₀ (by linarith only [h1l]), one_smul, hnorm_y, smul_smul,
      mul_inv_cancel₀ (by linarith only [h2l]), one_smul] at h; exact h
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
  exact congrArg euc2ProdToEuc4 (Prod.ext hy_eq htv_eq.2)

private def archHMap (c_s : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : Euc4 :=
  let wScale := 2 * archDepth * c_s
  let ρ_B := wScale / archHeight
  let c₁ := archHeight / (2 * archDepth)
  let pF := archFrenet2D p.1.1 (wScale * p.2.1)
  let r_v := 1 + (1 / (2 * archDepth)) * pF.1
  let α_θ := -(1 / 16 : ℝ) + (1 / (8 * archHeight)) * pF.2
  euc2ProdToEuc4 (WithLp.toLp 2 ![α_θ, p.1.2], archV2D c₁ p.1.1 r_v (-(ρ_B * p.2.2)))

private lemma archHMap_contDiff (c_s : ℝ) : ContDiff ℝ ∞ (archHMap c_s) := by
  unfold archHMap
  let wScale := 2 * archDepth * c_s
  let ρ_B := wScale / archHeight
  let c₁ := archHeight / (2 * archDepth)
  have ht : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.1) := contDiff_fst.comp contDiff_fst
  have hβ : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.2) := contDiff_snd.comp contDiff_fst
  have hv0' : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.1) := contDiff_fst.comp contDiff_snd
  have hv1' : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.2) := contDiff_snd.comp contDiff_snd
  have hpF := contDiff_archFrenet2D.comp (ht.prodMk ((contDiff_const (c := wScale)).mul hv0'))
  have hr_v := (contDiff_const (c := (1 : ℝ))).add ((contDiff_const (c := 1 / (2 * archDepth))).mul (contDiff_fst.comp hpF))
  have hα := (contDiff_const (c := -(1 / 16 : ℝ))).add ((contDiff_const (c := 1 / (8 * archHeight))).mul (contDiff_snd.comp hpF))
  have hpair : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (WithLp.toLp 2 ![q.1, q.2] : Euc2)) := by
    let L : (ℝ × ℝ) →ₗ[ℝ] Euc2 := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap.comp
      ({ toFun := fun q => ![q.1, q.2]
         map_add' := fun a b => by ext i; fin_cases i <;> rfl
         map_smul' := fun s a => by ext i; fin_cases i <;> rfl } : (ℝ × ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    exact L.toContinuousLinearMap.contDiff
  have h1 := hpair.comp (hα.prodMk hβ)
  have h2 := (contDiff_archV2D c₁).comp ((ht.prodMk hr_v).prodMk (((contDiff_const (c := ρ_B)).mul hv1').neg))
  exact euc2ProdToEuc4CLM.contDiff.comp (h1.prodMk h2)

private lemma archHMap_bijective_fderiv {c_s : ℝ} (hc0 : 0 < c_s) (hc64 : c_s ≤ 1 / 64)
    (hcW : 2 * archDepth * c_s ≤ archMaxWidth) {p₀ : (ℝ × ℝ) × (ℝ × ℝ)}
    (hv0_abs : |p₀.2.1| ≤ 1) (hv1_abs : |p₀.2.2| ≤ 1)
    (hrv_lo : 11 / 24 ≤ 1 + (1 / (2 * archDepth)) * (archFrenet2D p₀.1.1 ((2 * archDepth * c_s) * p₀.2.1)).1) :
    Function.Bijective (fderiv ℝ (archHMap c_s) p₀) := by
  let wScale := 2 * archDepth * c_s
  let ρ_B := wScale / archHeight
  let c₁ := archHeight / (2 * archDepth)
  have hD := archDepth_bounds
  have hH := archHeight_bounds
  have hD_pos : 0 < archDepth := by linarith only [hD.1]
  have hH_pos : 0 < archHeight := by linarith only [hH.1]
  have hwScale_pos : 0 < wScale := by dsimp [wScale]; positivity
  have hρB_pos : 0 < ρ_B := by dsimp [ρ_B]; positivity
  have hc1_pos : 0 < c₁ := by dsimp [c₁]; positivity
  have hρB_le : ρ_B ≤ 3 / 64 := by dsimp [ρ_B, wScale]; rw [div_le_iff₀ hH_pos]; nlinarith only [hD.2, hH.1, hc0, hc64]
  have hH_cd : ContDiff ℝ ∞ (archHMap c_s) := archHMap_contDiff c_s
  suffices hinj : Function.Injective (fderiv ℝ (archHMap c_s) p₀) from
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Euc4, Module.finrank_prod] : Module.finrank ℝ ((ℝ × ℝ) × (ℝ × ℝ)) = Module.finrank ℝ Euc4)).mp hinj⟩
  rw [injective_iff_map_eq_zero]
  rintro ⟨⟨dt, dβ⟩, ⟨dv0, dv1⟩⟩ hzero
  have hβ_proj : (fun p : (ℝ × ℝ) × (ℝ × ℝ) => ((euc4ToEuc2Prod (archHMap c_s p)).1) 1) = fun p => p.1.2 := by
    funext p; simp [archHMap, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hdβ : dβ = 0 := by
    let hL : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
    have hcomp := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4FstCLM).hasFDerivAt.comp p₀
      (hH_cd.differentiable (by simp) p₀).hasFDerivAt
    have hfd_eq : (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4FstCLM).comp (fderiv ℝ (archHMap c_s) p₀)) = hL := by
      have h1 := hcomp.fderiv
      change fderiv ℝ (fun p => ((euc4ToEuc2Prod (archHMap c_s p)).1) 1) p₀ = _ at h1
      have hL_fn : (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.2) = hL := rfl
      rw [hβ_proj, hL_fn] at h1
      exact h1.symm.trans hL.hasFDerivAt.fderiv
    have := congrArg (fun L => L ((dt, dβ), (dv0, dv1))) hfd_eq
    change (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4FstCLM) (fderiv ℝ (archHMap c_s) p₀ ((dt, dβ), (dv0, dv1)))) = dβ at this
    rw [hzero, map_zero] at this
    exact this.symm
  subst hdβ
  rcases p₀ with ⟨⟨t₀, β₀⟩, ⟨v₀0, v₀1⟩⟩
  dsimp only at hv0_abs hv1_abs hrv_lo
  by_cases hroof : 3 / 8 < t₀ ∧ t₀ < 5 / 8
  · have hopen : IsOpen {p : (ℝ × ℝ) × (ℝ × ℝ) | 3 / 8 < p.1.1 ∧ p.1.1 < 5 / 8} :=
      (isOpen_lt continuous_const (continuous_fst.comp continuous_fst)).inter
        (isOpen_lt (continuous_fst.comp continuous_fst) continuous_const)
    have hev_α : (fun p : (ℝ × ℝ) × (ℝ × ℝ) => ((euc4ToEuc2Prod (archHMap c_s p)).1) 0) =ᶠ[𝓝 ((t₀, β₀), (v₀0, v₀1))]
        fun p => (p.1.1 - 1 / 2) / (8 * archHeight) := by
      filter_upwards [hopen.mem_nhds hroof] with p hp
      simp only [archHMap, euc4ToEuc2Prod_euc2ProdToEuc4, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        archFrenet2D, archAngle_eq_pi_div_two hp.1.le hp.2.le, Real.cos_pi_div_two, mul_zero,
        add_zero, archS0_linear_on_roof hp.1.le hp.2.le]
      field_simp [hH_pos.ne']; ring
    have hdt : dt = 0 := by
      have hcomp := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4FstCLM).hasFDerivAt.comp ((t₀, β₀), (v₀0, v₀1))
        (hH_cd.differentiable (by simp) _).hasFDerivAt
      have hfd1 := hcomp.fderiv
      change fderiv ℝ (fun p => ((euc4ToEuc2Prod (archHMap c_s p)).1) 0) ((t₀, β₀), (v₀0, v₀1)) = _ at hfd1
      rw [hev_α.fderiv_eq] at hfd1
      have hL : HasFDerivAt (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1.1 - 1 / 2) / (8 * archHeight))
          ((1 / (8 * archHeight)) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)))) ((t₀, β₀), (v₀0, v₀1)) := by
        have h := (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))).hasFDerivAt (x := ((t₀, β₀), (v₀0, v₀1))) |>.sub_const
          (1 / 2 : ℝ)).mul_const (8 * archHeight)⁻¹
        refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => by simp [div_eq_mul_inv])).congr_fderiv ?_
        apply ContinuousLinearMap.ext; rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩; simp [div_eq_mul_inv, mul_comm]
      rw [hL.fderiv] at hfd1
      have hval := congrArg (fun L => L ((dt, 0), (dv0, dv1))) hfd1
      simp only [ContinuousLinearMap.comp_apply, hzero, map_zero, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.coe_fst', smul_eq_mul] at hval
      exact (mul_eq_zero.mp hval).resolve_left (by positivity)
    subst hdt
    let emb : ℝ × ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun q => ((t₀, β₀), q)
    have hemb : HasFDerivAt emb (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)) (v₀0, v₀1) :=
      (hasFDerivAt_const (t₀, β₀) _).prodMk (hasFDerivAt_id _)
    have hcomp_v : (euc4SndCLM ∘ archHMap c_s ∘ emb) = fun q : ℝ × ℝ =>
        archV2D c₁ t₀ (1 / 2 + c_s * q.1) (-(ρ_B * q.2)) := by
      funext q
      change (euc4ToEuc2Prod (archHMap c_s ((t₀, β₀), q))).2 = _
      unfold archHMap; dsimp only
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      simp only [archFrenet2D, archAngle_eq_pi_div_two hroof.1.le hroof.2.le,
        Real.sin_pi_div_two, mul_one, archR0_const_on_roof hroof.1.le hroof.2.le]
      have hr_eq : 1 + 1 / (2 * archDepth) * (-archDepth + 2 * archDepth * c_s * q.1) = 1 / 2 + c_s * q.1 := by
        field_simp [hD_pos.ne']; ring
      rw [hr_eq]
    let lin2 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      ((c_s • ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((-ρ_B) • ContinuousLinearMap.snd ℝ ℝ ℝ))
    have hlin2 : HasFDerivAt (fun q : ℝ × ℝ => (1 / 2 + c_s * q.1, -(ρ_B * q.2))) lin2 (v₀0, v₀1) := by
      have h1 := (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (v₀0, v₀1))).const_mul c_s).const_add (1 / 2 : ℝ)
      have h2 := (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (v₀0, v₀1))).const_mul ρ_B).neg
      refine (h1.prodMk h2).congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; simp [lin2]
    have hv_cd : DifferentiableAt ℝ (fun p : ℝ × ℝ => archV2D c₁ t₀ p.1 p.2) (1 / 2 + c_s * v₀0, -(ρ_B * v₀1)) :=
      ((contDiff_archV2D c₁).comp (contDiff_const.prodMk contDiff_fst |>.prodMk contDiff_snd)).differentiable (by simp) _
    have hfd_emb : fderiv ℝ (euc4SndCLM ∘ archHMap c_s ∘ emb) (v₀0, v₀1) (dv0, dv1) = 0 := by
      have h1 : fderiv ℝ (euc4SndCLM ∘ archHMap c_s ∘ emb) (v₀0, v₀1) =
          (euc4SndCLM.comp (fderiv ℝ (archHMap c_s) ((t₀, β₀), (v₀0, v₀1)))).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)) :=
        ((euc4SndCLM.hasFDerivAt.comp ((t₀, β₀), (v₀0, v₀1)) (hH_cd.differentiable (by simp) _).hasFDerivAt).comp (v₀0, v₀1) hemb).fderiv
      rw [h1]
      change euc4SndCLM (fderiv ℝ (archHMap c_s) ((t₀, β₀), (v₀0, v₀1)) ((0, 0), (dv0, dv1))) = 0
      rw [hzero, map_zero]
    have hfd_rw : fderiv ℝ (euc4SndCLM ∘ archHMap c_s ∘ emb) (v₀0, v₀1) =
        (fderiv ℝ (fun p : ℝ × ℝ => archV2D c₁ t₀ p.1 p.2) (1 / 2 + c_s * v₀0, -(ρ_B * v₀1))).comp lin2 := by
      rw [hcomp_v]; exact (hv_cd.hasFDerivAt.comp (v₀0, v₀1) hlin2).fderiv
    rw [hfd_rw, ContinuousLinearMap.comp_apply] at hfd_emb
    have hbij_v := archV2D_bijective_fderiv_rw (c₁ := c₁) (t := t₀) (r := 1 / 2 + c_s * v₀0) (w₁ := -(ρ_B * v₀1))
      hc1_pos (by nlinarith only [hc0, hc64, (abs_le.mp hv0_abs).1])
      (by rw [abs_neg, abs_mul, abs_of_pos hρB_pos]; nlinarith only [hρB_pos, hρB_le, hv1_abs])
    have hlin0 : lin2 (dv0, dv1) = 0 := hbij_v.1 (by rw [map_zero]; exact hfd_emb)
    have hdv0 : dv0 = 0 := mul_left_cancel₀ hc0.ne' (by simpa [lin2] using congrArg Prod.fst hlin0)
    have hdv1 : dv1 = 0 := mul_left_cancel₀ (neg_ne_zero.mpr hρB_pos.ne') (by simpa [lin2] using congrArg Prod.snd hlin0)
    exact Prod.ext rfl (Prod.ext hdv0 hdv1)
  · have hout : t₀ < 13 / 32 ∨ 19 / 32 < t₀ := by
      by_cases h : t₀ ≤ 3 / 8
      · exact Or.inl (by linarith only [h])
      · exact Or.inr (by linarith only [not_and.mp hroof (lt_of_not_ge h)])
    have hopen : IsOpen {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 < 13 / 32 ∨ 19 / 32 < p.1.1} :=
      (isOpen_lt (continuous_fst.comp continuous_fst) continuous_const).union
        (isOpen_lt continuous_const (continuous_fst.comp continuous_fst))
    have hev_H : archHMap c_s =ᶠ[𝓝 ((t₀, β₀), (v₀0, v₀1))] fun p =>
        let pF := archFrenet2D p.1.1 (wScale * p.2.1)
        let r_v := 1 + (1 / (2 * archDepth)) * pF.1
        let α_θ := -(1 / 16 : ℝ) + (1 / (8 * archHeight)) * pF.2
        euc2ProdToEuc4 (WithLp.toLp 2 ![α_θ, p.1.2],
          r_v • rotAngle2D ((1 / 8 : ℝ) * -(ρ_B * p.2.2)) torusAntiE0) := by
      filter_upwards [hopen.mem_nhds hout] with p hp
      have hσ : archBlendSigma p.1.1 = 0 := by
        rcases hp with h | h
        · exact archBlendSigma_eq_zero_left h.le
        · exact archBlendSigma_eq_zero_right h.le
      dsimp only [archHMap]; rw [archV2D_eq_polar_of_zero hσ]
    have hF_diff : DifferentiableAt ℝ (Function.uncurry archFrenet2D) (t₀, wScale * v₀0) :=
      contDiff_archFrenet2D.differentiable (by simp) _
    let emb3 : ℝ × ℝ × ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun q => ((q.1, β₀), (q.2.1, q.2.2))
    have hemb3 : HasFDerivAt emb3
        (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod 0).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
        (t₀, v₀0, v₀1) :=
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.prodMk (hasFDerivAt_const β₀ _)).prodMk
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt
    have hfd_e3 : fderiv ℝ (archHMap c_s ∘ emb3) (t₀, v₀0, v₀1) (dt, dv0, dv1) = 0 := by
      have h := (hH_cd.differentiable (by simp) _).hasFDerivAt.comp (t₀, v₀0, v₀1) hemb3
      rw [h.fderiv]; simpa using hzero
    let K : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ := fun q =>
      let pF := archFrenet2D q.1 (wScale * q.2.1)
      ((1 + (1 / (2 * archDepth)) * pF.1, -(1 / 16 : ℝ) + (1 / (8 * archHeight)) * pF.2), -(ρ_B * q.2.2))
    let M_pol : (ℝ × ℝ) × ℝ → Euc4 := fun u =>
      euc2ProdToEuc4 (WithLp.toLp 2 ![u.1.2, β₀], u.1.1 • rotAngle2D ((1 / 8 : ℝ) * u.2) torusAntiE0)
    have hev_comp : (archHMap c_s ∘ emb3) =ᶠ[𝓝 (t₀, v₀0, v₀1)] (M_pol ∘ K) :=
      hev_H.comp_tendsto hemb3.continuousAt
    have hK_diff : DifferentiableAt ℝ K (t₀, v₀0, v₀1) := by
      have h1 : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ => archFrenet2D q.1 (wScale * q.2.1)) (t₀, v₀0, v₀1) :=
        (contDiff_archFrenet2D.comp
          (contDiff_fst.prodMk ((contDiff_const (c := wScale)).mul (contDiff_fst.comp contDiff_snd)))).differentiable (by simp) _
      exact (((differentiableAt_fst.comp (t₀, v₀0, v₀1) h1).const_mul _).const_add _ |>.prodMk
        (((differentiableAt_snd.comp (t₀, v₀0, v₀1) h1).const_mul _).const_add _)).prodMk
        (((differentiableAt_snd.comp (t₀, v₀0, v₀1) differentiableAt_snd).const_mul ρ_B).neg)
    have hM_diff : DifferentiableAt ℝ M_pol (K (t₀, v₀0, v₀1)) := by
      let pairL : (ℝ × ℝ) →ₗ[ℝ] Euc2 :=
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap.comp
          ({ toFun := fun q => ![q.1, q.2]
             map_add' := fun a b => by ext i; fin_cases i <;> rfl
             map_smul' := fun s a => by ext i; fin_cases i <;> rfl } : (ℝ × ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
      have h1 : DifferentiableAt ℝ (fun u : (ℝ × ℝ) × ℝ => (WithLp.toLp 2 ![u.1.2, β₀] : Euc2)) (K (t₀, v₀0, v₀1)) := by
        change DifferentiableAt ℝ (fun u : (ℝ × ℝ) × ℝ => pairL (u.1.2, β₀)) (K (t₀, v₀0, v₀1))
        exact pairL.toContinuousLinearMap.differentiableAt.comp (K (t₀, v₀0, v₀1))
          ((differentiableAt_snd.comp (K (t₀, v₀0, v₀1)) differentiableAt_fst).prodMk (differentiableAt_const β₀))
      have hrot : DifferentiableAt ℝ (fun u : (ℝ × ℝ) × ℝ => rotAngle2D ((1 / 8 : ℝ) * u.2) torusAntiE0) (K (t₀, v₀0, v₀1)) := by
        have hEq : (fun u : (ℝ × ℝ) × ℝ => rotAngle2D ((1 / 8 : ℝ) * u.2) torusAntiE0) =
            fun u => pairL (-Real.cos ((1 / 8 : ℝ) * u.2), -Real.sin ((1 / 8 : ℝ) * u.2)) := by
          funext u; ext i; fin_cases i <;> simp [rotAngle2D, torusAntiE0, pairL]
        rw [hEq]
        exact pairL.toContinuousLinearMap.differentiableAt.comp (K (t₀, v₀0, v₀1))
          ((Real.differentiableAt_cos.comp (K (t₀, v₀0, v₀1)) (differentiableAt_snd.const_mul _)).neg.prodMk
            ((Real.differentiableAt_sin.comp (K (t₀, v₀0, v₀1)) (differentiableAt_snd.const_mul _)).neg))
      have hr_diff : DifferentiableAt ℝ (fun u : (ℝ × ℝ) × ℝ => u.1.1) (K (t₀, v₀0, v₀1)) :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).differentiableAt
      exact euc2ProdToEuc4CLM.differentiableAt.comp (K (t₀, v₀0, v₀1)) (h1.prodMk (hr_diff.smul hrot))
    have hfd_MK : fderiv ℝ M_pol (K (t₀, v₀0, v₀1)) (fderiv ℝ K (t₀, v₀0, v₀1) (dt, dv0, dv1)) = 0 := by
      have h := (hM_diff.hasFDerivAt.comp _ hK_diff.hasFDerivAt).fderiv
      rw [← hev_comp.fderiv_eq] at h
      have hv' := congrArg (fun L => L (dt, dv0, dv1)) h
      simpa [hfd_e3] using hv'.symm
    set uK := K (t₀, v₀0, v₀1)
    have hM_inj : Function.Injective (fderiv ℝ M_pol uK) := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨⟨dr, dα⟩, dw⟩ hM0
      have h1 : HasFDerivAt (fun u : (ℝ × ℝ) × ℝ => ((euc4ToEuc2Prod (M_pol u)).1) 0)
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) uK := by
        have hEq : (fun u : (ℝ × ℝ) × ℝ => ((euc4ToEuc2Prod (M_pol u)).1) 0) = fun u => u.1.2 := by
          funext u; simp [M_pol, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hEq]; exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt
      have hdα : dα = 0 := by
        have hc := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4FstCLM).hasFDerivAt.comp uK hM_diff.hasFDerivAt
        have := hc.unique h1
        have hv' := congrArg (fun L => L ((dr, dα), dw)) this
        simpa [hM0] using hv'.symm
      subst hdα
      have hsc0 : HasFDerivAt (fun u : (ℝ × ℝ) × ℝ => -u.1.1 * Real.cos ((1 / 8 : ℝ) * u.2))
          ((-Real.cos ((1 / 8 : ℝ) * uK.2)) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) +
            (uK.1.1 * Real.sin ((1 / 8 : ℝ) * uK.2) * (1 / 8)) • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) uK := by
        have ha := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt (x := uK) |>.neg
        have hb := (Real.hasDerivAt_cos ((1 / 8 : ℝ) * uK.2)).hasFDerivAt.comp uK
          (((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt (x := uK)).const_mul (1 / 8))
        refine (ha.mul hb).congr_fderiv ?_
        apply ContinuousLinearMap.ext; rintro ⟨⟨a, b⟩, c⟩; simp; ring
      have hsc1 : HasFDerivAt (fun u : (ℝ × ℝ) × ℝ => -u.1.1 * Real.sin ((1 / 8 : ℝ) * u.2))
          ((-Real.sin ((1 / 8 : ℝ) * uK.2)) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) +
            (-(uK.1.1 * Real.cos ((1 / 8 : ℝ) * uK.2) * (1 / 8))) • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) uK := by
        have ha := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt (x := uK) |>.neg
        have hb := (Real.hasDerivAt_sin ((1 / 8 : ℝ) * uK.2)).hasFDerivAt.comp uK
          (((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt (x := uK)).const_mul (1 / 8))
        refine (ha.mul hb).congr_fderiv ?_
        apply ContinuousLinearMap.ext; rintro ⟨⟨a, b⟩, c⟩; simp; ring
      have hproj0 : (-Real.cos ((1 / 8 : ℝ) * uK.2)) * dr + (uK.1.1 * Real.sin ((1 / 8 : ℝ) * uK.2) * (1 / 8)) * dw = 0 := by
        have hc := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM).hasFDerivAt.comp uK hM_diff.hasFDerivAt).fderiv
        have hEq' : (fun u => ((euc4ToEuc2Prod (M_pol u)).2) 0) = fun u => -u.1.1 * Real.cos ((1 / 8 : ℝ) * u.2) := by
          funext u; simp [M_pol, euc4ToEuc2Prod_euc2ProdToEuc4, rotAngle2D, torusAntiE0]
        change fderiv ℝ (fun u => ((euc4ToEuc2Prod (M_pol u)).2) 0) uK = _ at hc
        rw [hEq', hsc0.fderiv] at hc
        have hv' := congrArg (fun L => L ((dr, 0), dw)) hc
        simpa [hM0] using hv'
      have hproj1 : (-Real.sin ((1 / 8 : ℝ) * uK.2)) * dr + (-(uK.1.1 * Real.cos ((1 / 8 : ℝ) * uK.2) * (1 / 8))) * dw = 0 := by
        have hc := (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM).hasFDerivAt.comp uK hM_diff.hasFDerivAt).fderiv
        have hEq' : (fun u => ((euc4ToEuc2Prod (M_pol u)).2) 1) = fun u => -u.1.1 * Real.sin ((1 / 8 : ℝ) * u.2) := by
          funext u; simp [M_pol, euc4ToEuc2Prod_euc2ProdToEuc4, rotAngle2D, torusAntiE0]
        change fderiv ℝ (fun u => ((euc4ToEuc2Prod (M_pol u)).2) 1) uK = _ at hc
        rw [hEq', hsc1.fderiv] at hc
        have hv' := congrArg (fun L => L ((dr, 0), dw)) hc
        simpa [hM0] using hv'
      have hcs := Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * uK.2)
      have hr_pos : 0 < uK.1.1 := by dsimp only [uK, K]; linarith only [hrv_lo]
      have hdr : dr = 0 := by
        have : dr * (Real.cos ((1 / 8 : ℝ) * uK.2) ^ 2 + Real.sin ((1 / 8 : ℝ) * uK.2) ^ 2) = 0 := by
          linear_combination -Real.cos ((1 / 8 : ℝ) * uK.2) * hproj0 - Real.sin ((1 / 8 : ℝ) * uK.2) * hproj1
        rw [hcs, mul_one] at this; exact this
      subst hdr
      have hdw : dw = 0 := by
        have : (uK.1.1 * (1 / 8)) * dw * (Real.cos ((1 / 8 : ℝ) * uK.2) ^ 2 + Real.sin ((1 / 8 : ℝ) * uK.2) ^ 2) = 0 := by
          linear_combination Real.sin ((1 / 8 : ℝ) * uK.2) * hproj0 - Real.cos ((1 / 8 : ℝ) * uK.2) * hproj1
        rw [hcs, mul_one] at this; exact (mul_eq_zero.mp this).resolve_left (by positivity)
      exact Prod.ext (Prod.ext rfl rfl) hdw
    have hK0 : fderiv ℝ K (t₀, v₀0, v₀1) (dt, dv0, dv1) = 0 := hM_inj (by rw [map_zero]; exact hfd_MK)
    have hdv1 : dv1 = 0 := by
      have h : fderiv ℝ (fun q : ℝ × ℝ × ℝ => -(ρ_B * q.2.2)) (t₀, v₀0, v₀1) =
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp (fderiv ℝ K (t₀, v₀0, v₀1)) :=
        ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp (t₀, v₀0, v₀1) hK_diff.hasFDerivAt).fderiv
      have hL : HasFDerivAt (fun q : ℝ × ℝ × ℝ => -(ρ_B * q.2.2))
          ((-ρ_B) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) (t₀, v₀0, v₀1) := by
        refine (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.const_mul ρ_B).neg.congr_fderiv ?_
        apply ContinuousLinearMap.ext; rintro ⟨a, b, c⟩; simp
      rw [hL.fderiv] at h
      have hv' := congrArg (fun L => L (dt, dv0, dv1)) h
      simp only [ContinuousLinearMap.comp_apply, hK0, map_zero, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.coe_snd', smul_eq_mul] at hv'
      exact (mul_eq_zero.mp hv').resolve_left (neg_ne_zero.mpr hρB_pos.ne')
    subst hdv1
    let A_aff : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      ((1 / (2 * archDepth)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((1 / (8 * archHeight)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    let B_in : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (wScale • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
    have hK1_fd : HasFDerivAt (fun q : ℝ × ℝ × ℝ => (K q).1)
        (A_aff.comp ((fderiv ℝ (Function.uncurry archFrenet2D) (t₀, wScale * v₀0)).comp B_in)) (t₀, v₀0, v₀1) := by
      have h1 : HasFDerivAt (fun x : ℝ × ℝ => (1 + 1 / (2 * archDepth) * x.1, -(1 / 16 : ℝ) + 1 / (8 * archHeight) * x.2))
          A_aff (archFrenet2D t₀ (wScale * v₀0)) := by
        have ha := (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := archFrenet2D t₀ (wScale * v₀0))).const_mul (1 / (2 * archDepth))).const_add 1
        have hb := (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := archFrenet2D t₀ (wScale * v₀0))).const_mul (1 / (8 * archHeight))).const_add (-(1 / 16 : ℝ))
        exact ha.prodMk hb
      exact h1.comp (t₀, v₀0, v₀1) (hF_diff.hasFDerivAt.comp (t₀, v₀0, v₀1) B_in.hasFDerivAt)
    have hK1_0 : A_aff (fderiv ℝ (Function.uncurry archFrenet2D) (t₀, wScale * v₀0) (dt, wScale * dv0)) = 0 := by
      have h1 := ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp (t₀, v₀0, v₀1) hK_diff.hasFDerivAt).unique hK1_fd
      have hv' := congrArg (fun L => L (dt, dv0, 0)) h1
      simpa [hK0, B_in] using hv'.symm
    have hF_0 : fderiv ℝ (Function.uncurry archFrenet2D) (t₀, wScale * v₀0) (dt, wScale * dv0) = 0 := by
      apply Prod.ext
      · exact (mul_eq_zero.mp (by simpa [A_aff] using congrArg Prod.fst hK1_0)).resolve_left (by positivity)
      · exact (mul_eq_zero.mp (by simpa [A_aff] using congrArg Prod.snd hK1_0)).resolve_left (by positivity)
    have hF_bij := archFrenet2D_bijective_fderiv (t := t₀) (w := wScale * v₀0)
      (by rw [abs_mul, abs_of_pos hwScale_pos]; nlinarith only [hwScale_pos, hcW, hv0_abs])
    have hp0 : (dt, wScale * dv0) = (0, 0) :=
      hF_bij.1 (by rw [show ((0, 0) : ℝ × ℝ) = 0 from rfl, map_zero]; exact hF_0)
    have hdt : dt = 0 := congrArg Prod.fst hp0
    have hdv0 : dv0 = 0 := mul_left_cancel₀ hwScale_pos.ne' (by simpa using congrArg Prod.snd hp0)
    exact Prod.ext (Prod.ext hdt rfl) (Prod.ext hdv0 rfl)

/-- **Bijective Differential of `archMap4D c_s`** everywhere on `{1/2 ≤ ‖y‖ ≤ 3/2, ‖v‖ ≤ 1}`! -/
theorem archMap4D_bijective_fderiv {c_s : ℝ} (hc0 : 0 < c_s) (hc64 : c_s ≤ 1 / 64)
    (hcW : 2 * archDepth * c_s ≤ archMaxWidth)
    {z : Euc4} (hr1 : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖) (hr2 : ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2)
    (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    Function.Bijective (fderiv ℝ (archMap4D c_s) z) := by
  obtain ⟨hrv_lo, _, hv_norm, hα_le, _, _, _⟩ := archMap4D_geom_bounds hc0 hc64 hr1 hr2 hv
  set y₀ := (euc4ToEuc2Prod z).1
  set v₀ := (euc4ToEuc2Prod z).2
  set r₀ := ‖y₀‖
  have hr₀_pos : 0 < r₀ := by linarith only [hr1]
  let φ₀ : Euc2 := r₀⁻¹ • y₀
  have hφ₀_norm : ‖φ₀‖ = 1 := by
    dsimp [φ₀]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, inv_mul_cancel₀ hr₀_pos.ne']
  have hφ₀_sq : φ₀ 0 ^ 2 + φ₀ 1 ^ 2 = 1 := by rw [← euc2_norm_sq_expand, hφ₀_norm]; norm_num
  let R2 : Euc2 ≃L[ℝ] Euc2 :=
    (LinearEquiv.ofLinearMap
      ({ toFun := fun u => WithLp.toLp 2 ![φ₀ 0 * u 0 + φ₀ 1 * u 1, -(φ₀ 1) * u 0 + φ₀ 0 * u 1]
         map_add' := fun a b => by ext i; fin_cases i <;> simp <;> ring
         map_smul' := fun s a => by ext i; fin_cases i <;> simp <;> ring } : Euc2 →ₗ[ℝ] Euc2)
      ({ toFun := fun u => WithLp.toLp 2 ![φ₀ 0 * u 0 - φ₀ 1 * u 1, φ₀ 1 * u 0 + φ₀ 0 * u 1]
         map_add' := fun a b => by ext i; fin_cases i <;> simp <;> ring
         map_smul' := fun s a => by ext i; fin_cases i <;> simp <;> ring } : Euc2 →ₗ[ℝ] Euc2)
      (by
        ext u i; fin_cases i
        · change φ₀ 0 * (φ₀ 0 * u 0 - φ₀ 1 * u 1) + φ₀ 1 * (φ₀ 1 * u 0 + φ₀ 0 * u 1) = u 0
          linear_combination u 0 * hφ₀_sq
        · change -(φ₀ 1) * (φ₀ 0 * u 0 - φ₀ 1 * u 1) + φ₀ 0 * (φ₀ 1 * u 0 + φ₀ 0 * u 1) = u 1
          linear_combination u 1 * hφ₀_sq)
      (by
        ext u i; fin_cases i
        · change φ₀ 0 * (φ₀ 0 * u 0 + φ₀ 1 * u 1) - φ₀ 1 * (-(φ₀ 1) * u 0 + φ₀ 0 * u 1) = u 0
          linear_combination u 0 * hφ₀_sq
        · change φ₀ 1 * (φ₀ 0 * u 0 + φ₀ 1 * u 1) + φ₀ 0 * (-(φ₀ 1) * u 0 + φ₀ 0 * u 1) = u 1
          linear_combination u 1 * hφ₀_sq)).toContinuousLinearEquiv
  let R4 : Euc4 ≃L[ℝ] Euc4 :=
    { toLinearEquiv :=
        LinearEquiv.ofLinearMap
          (euc2ProdToEuc4CLM.toLinearMap.comp
            (euc4FstCLM.toLinearMap.prod (R2.toLinearMap.comp euc4SndCLM.toLinearMap)))
          (euc2ProdToEuc4CLM.toLinearMap.comp
            (euc4FstCLM.toLinearMap.prod (R2.symm.toLinearMap.comp euc4SndCLM.toLinearMap)))
          (LinearMap.ext fun w => by
              change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, R2.symm (euc4ToEuc2Prod w).2))).1,
                R2 (euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, R2.symm (euc4ToEuc2Prod w).2))).2) = w
              rw [euc4ToEuc2Prod_euc2ProdToEuc4, R2.apply_symm_apply, euc2ProdToEuc4_euc4ToEuc2Prod])
          (LinearMap.ext fun w => by
              change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, R2 (euc4ToEuc2Prod w).2))).1,
                R2.symm (euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, R2 (euc4ToEuc2Prod w).2))).2) = w
              rw [euc4ToEuc2Prod_euc2ProdToEuc4, R2.symm_apply_apply, euc2ProdToEuc4_euc4ToEuc2Prod])
      continuous_toFun := by
        change Continuous (fun w : Euc4 => euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, R2 (euc4ToEuc2Prod w).2))
        exact euc2ProdToEuc4CLM.continuous.comp (euc4FstCLM.continuous.prodMk (R2.continuous.comp euc4SndCLM.continuous))
      continuous_invFun := by
        change Continuous (fun w : Euc4 => euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, R2.symm (euc4ToEuc2Prod w).2))
        exact euc2ProdToEuc4CLM.continuous.comp (euc4FstCLM.continuous.prodMk (R2.symm.continuous.comp euc4SndCLM.continuous)) }
  have hR2_norm : ∀ u : Euc2, ‖R2 u‖ = ‖u‖ := fun u => by
    have hsq : ‖R2 u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [euc2_norm_sq_expand, euc2_norm_sq_expand]
      change (φ₀ 0 * u 0 + φ₀ 1 * u 1) ^ 2 + (-(φ₀ 1) * u 0 + φ₀ 0 * u 1) ^ 2 = u 0 ^ 2 + u 1 ^ 2
      nlinarith only [hφ₀_sq, sq_nonneg (u 0), sq_nonneg (u 1)]
    nlinarith only [hsq, norm_nonneg (R2 u), norm_nonneg u]
  have hR2_φ₀ : R2 φ₀ = torusBaseE0 := by
    ext i; fin_cases i
    · change φ₀ 0 * φ₀ 0 + φ₀ 1 * φ₀ 1 = 1; nlinarith only [hφ₀_sq]
    · change -(φ₀ 1) * φ₀ 0 + φ₀ 0 * φ₀ 1 = 0; ring
  have hR4_torus : ∀ θ φ v : Euc2, R4 (torusThickMap θ φ v) = torusThickMap θ (R2 φ) v := fun θ φ v => by
    change euc2ProdToEuc4 ((euc4ToEuc2Prod (torusThickMap θ φ v)).1, R2 (euc4ToEuc2Prod (torusThickMap θ φ v)).2) = _
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, map_smul]
  let polar4D : Euc4 → (ℝ × ℝ) × (ℝ × ℝ) := fun q =>
    ((‖(euc4ToEuc2Prod q).1‖ - 1 / 2, Real.arcsin ((R2 (‖(euc4ToEuc2Prod q).1‖⁻¹ • (euc4ToEuc2Prod q).1)) 1)),
     ((euc4ToEuc2Prod q).2 0, (euc4ToEuc2Prod q).2 1))
  let G : Euc4 → Euc4 := archHMap c_s ∘ polar4D
  have hG_β0 : (R2 (‖y₀‖⁻¹ • y₀)) 0 = 1 ∧ (R2 (‖y₀‖⁻¹ • y₀)) 1 = 0 := by
    change (R2 φ₀) 0 = 1 ∧ (R2 φ₀) 1 = 0; rw [hR2_φ₀]; simp [torusBaseE0]
  have hG_ev : (R4 ∘ archMap4D c_s) =ᶠ[𝓝 z] (torusLocalChart4D ∘ G) := by
    let V : Set Euc4 := archOpenDom ∩ {q : Euc4 | 0 < (R2 (‖(euc4ToEuc2Prod q).1‖⁻¹ • (euc4ToEuc2Prod q).1)) 0}
    have hcont_R2 : ContinuousOn (fun q : Euc4 => (R2 (‖(euc4ToEuc2Prod q).1‖⁻¹ • (euc4ToEuc2Prod q).1)) 0) archOpenDom := by
      have hn : ContinuousOn (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖) archOpenDom :=
        (continuous_norm.comp euc4FstCLM.continuous).continuousOn
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp R2.continuous).comp_continuousOn
        ((hn.inv₀ fun q hq => by linarith only [hq.1]).smul euc4FstCLM.continuous.continuousOn)
    have hV_open : IsOpen V := hcont_R2.isOpen_inter_preimage isOpen_archOpenDom isOpen_Ioi
    have hz_V : z ∈ V := ⟨⟨by linarith only [hr1], by linarith only [hr2], by linarith only [hv]⟩,
      by change 0 < (R2 (‖y₀‖⁻¹ • y₀)) 0; rw [hG_β0.1]; norm_num⟩
    filter_upwards [hV_open.mem_nhds hz_V] with q hq
    change R4 (archMap4D c_s q) = torusLocalChart4D (G q)
    unfold archMap4D; rw [hR4_torus]
    unfold torusLocalChart4D G archHMap polar4D
    dsimp only [Function.comp_apply]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    let uq : Euc2 := R2 (‖(euc4ToEuc2Prod q).1‖⁻¹ • (euc4ToEuc2Prod q).1)
    have huq1 : ‖uq‖ = 1 := by
      dsimp [uq]; rw [hR2_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith only [hq.1.1]),
        inv_mul_cancel₀ (by linarith only [hq.1.1])]
    have huq_sq : uq 0 ^ 2 + uq 1 ^ 2 = 1 := by rw [← euc2_norm_sq_expand, huq1]; norm_num
    have hcos_eq : Real.cos (Real.arcsin (uq 1)) = uq 0 := by
      rw [Real.cos_arcsin, show 1 - uq 1 ^ 2 = uq 0 ^ 2 by linarith only [huq_sq], Real.sqrt_sq hq.2.le]
    have hsin_eq : Real.sin (Real.arcsin (uq 1)) = uq 1 := by
      have h := PiLp.norm_apply_le uq (1 : Fin 2); rw [Real.norm_eq_abs] at h
      exact Real.sin_arcsin (abs_le.mp (h.trans huq1.le)).1 (abs_le.mp (h.trans huq1.le)).2
    ext i; fin_cases i
    · change uq 0 = Real.cos (Real.arcsin (uq 1)) * 1 - Real.sin (Real.arcsin (uq 1)) * 0
      rw [mul_one, mul_zero, sub_zero]; exact hcos_eq.symm
    · change uq 1 = Real.sin (Real.arcsin (uq 1)) * 1 + Real.cos (Real.arcsin (uq 1)) * 0
      rw [mul_one, mul_zero, add_zero]; exact hsin_eq.symm
  let polar4DInv : (ℝ × ℝ) × (ℝ × ℝ) → Euc4 := fun p =>
    euc2ProdToEuc4 ((p.1.1 + 1 / 2) • R2.symm (rotAngle2D p.1.2 torusBaseE0), WithLp.toLp 2 ![p.2.1, p.2.2])
  have hpol_diff : DifferentiableAt ℝ polar4D z := by
    have hnz : y₀ ≠ 0 := norm_ne_zero_iff.mp hr₀_pos.ne'
    have hn : DifferentiableAt ℝ (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖) z :=
      DifferentiableAt.norm ℝ euc4FstCLM.differentiableAt hnz
    have hunit : DifferentiableAt ℝ (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖⁻¹ • (euc4ToEuc2Prod q).1) z :=
      (hn.inv hr₀_pos.ne').smul euc4FstCLM.differentiableAt
    have hβ : DifferentiableAt ℝ (fun q : Euc4 => Real.arcsin ((R2 (‖(euc4ToEuc2Prod q).1‖⁻¹ • (euc4ToEuc2Prod q).1)) 1)) z := by
      have ha : (R2 (‖y₀‖⁻¹ • y₀)) 1 ≠ -1 ∧ (R2 (‖y₀‖⁻¹ • y₀)) 1 ≠ 1 := by rw [hG_β0.2]; norm_num
      exact DifferentiableAt.comp
        (f := fun q : Euc4 => (R2 (‖(euc4ToEuc2Prod q).1‖⁻¹ • (euc4ToEuc2Prod q).1)) 1)
        (g := Real.arcsin) z (Real.differentiableAt_arcsin.mpr ha)
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt.comp _ (R2.differentiableAt.comp z hunit))
    exact ((hn.sub_const _).prodMk hβ).prodMk
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.comp z euc4SndCLM.differentiableAt).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt.comp z euc4SndCLM.differentiableAt))
  have hpolInv_diff : DifferentiableAt ℝ polar4DInv (polar4D z) := by
    have h1 : DifferentiableAt ℝ (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.1 + 1 / 2) (polar4D z) :=
      ((differentiableAt_fst.comp _ differentiableAt_fst).add_const _)
    let pairL : (ℝ × ℝ) →ₗ[ℝ] Euc2 :=
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap.comp
        ({ toFun := fun q => ![q.1, q.2]
           map_add' := fun a b => by ext i; fin_cases i <;> rfl
           map_smul' := fun s a => by ext i; fin_cases i <;> rfl } : (ℝ × ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    have hrot : DifferentiableAt ℝ (fun p : (ℝ × ℝ) × (ℝ × ℝ) => rotAngle2D p.1.2 torusBaseE0) (polar4D z) := by
      have hEq : (fun p : (ℝ × ℝ) × (ℝ × ℝ) => rotAngle2D p.1.2 torusBaseE0) =
          fun p => pairL (Real.cos p.1.2, Real.sin p.1.2) := by
        funext p; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, pairL]
      rw [hEq]
      exact pairL.toContinuousLinearMap.differentiableAt.comp _
        ((Real.differentiableAt_cos.comp _ (differentiableAt_snd.comp _ differentiableAt_fst)).prodMk
          (Real.differentiableAt_sin.comp _ (differentiableAt_snd.comp _ differentiableAt_fst)))
    have hv' : DifferentiableAt ℝ (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (WithLp.toLp 2 ![p.2.1, p.2.2] : Euc2)) (polar4D z) :=
      pairL.toContinuousLinearMap.differentiableAt.comp _ differentiableAt_snd
    exact euc2ProdToEuc4CLM.differentiableAt.comp _ ((h1.smul (R2.symm.differentiableAt.comp _ hrot)).prodMk hv')
  have hpol_ev : (polar4DInv ∘ polar4D) =ᶠ[𝓝 z] id := by
    let V : Set Euc4 := archOpenDom ∩ {q : Euc4 | 0 < (R2 (‖(euc4ToEuc2Prod q).1‖⁻¹ • (euc4ToEuc2Prod q).1)) 0}
    have hcont_R2 : ContinuousOn (fun q : Euc4 => (R2 (‖(euc4ToEuc2Prod q).1‖⁻¹ • (euc4ToEuc2Prod q).1)) 0) archOpenDom := by
      have hn : ContinuousOn (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖) archOpenDom :=
        (continuous_norm.comp euc4FstCLM.continuous).continuousOn
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp R2.continuous).comp_continuousOn
        ((hn.inv₀ fun q hq => by linarith only [hq.1]).smul euc4FstCLM.continuous.continuousOn)
    have hV_open : IsOpen V := hcont_R2.isOpen_inter_preimage isOpen_archOpenDom isOpen_Ioi
    have hz_V : z ∈ V := ⟨⟨by linarith only [hr1], by linarith only [hr2], by linarith only [hv]⟩,
      by change 0 < (R2 (‖y₀‖⁻¹ • y₀)) 0; rw [hG_β0.1]; norm_num⟩
    filter_upwards [hV_open.mem_nhds hz_V] with q hq
    change polar4DInv (polar4D q) = q
    dsimp only [polar4DInv, polar4D]
    let uq : Euc2 := R2 (‖(euc4ToEuc2Prod q).1‖⁻¹ • (euc4ToEuc2Prod q).1)
    have huq1 : ‖uq‖ = 1 := by
      dsimp [uq]; rw [hR2_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith only [hq.1.1]),
        inv_mul_cancel₀ (by linarith only [hq.1.1])]
    have huq_sq : uq 0 ^ 2 + uq 1 ^ 2 = 1 := by rw [← euc2_norm_sq_expand, huq1]; norm_num
    have hrot_eq : rotAngle2D (Real.arcsin (uq 1)) torusBaseE0 = uq := by
      have hcos_eq : Real.cos (Real.arcsin (uq 1)) = uq 0 := by
        rw [Real.cos_arcsin, show 1 - uq 1 ^ 2 = uq 0 ^ 2 by linarith only [huq_sq], Real.sqrt_sq hq.2.le]
      have hsin_eq : Real.sin (Real.arcsin (uq 1)) = uq 1 := by
        have h := PiLp.norm_apply_le uq (1 : Fin 2); rw [Real.norm_eq_abs] at h
        exact Real.sin_arcsin (abs_le.mp (h.trans huq1.le)).1 (abs_le.mp (h.trans huq1.le)).2
      ext i; fin_cases i
      · change Real.cos (Real.arcsin (uq 1)) * 1 - Real.sin (Real.arcsin (uq 1)) * 0 = uq 0
        rw [mul_one, mul_zero, sub_zero]; exact hcos_eq
      · change Real.sin (Real.arcsin (uq 1)) * 1 + Real.cos (Real.arcsin (uq 1)) * 0 = uq 1
        rw [mul_one, mul_zero, add_zero]; exact hsin_eq
    rw [sub_add_cancel, hrot_eq, R2.symm_apply_apply, smul_smul, mul_inv_cancel₀ (by linarith only [hq.1.1]), one_smul]
    have hvq : (WithLp.toLp 2 ![(euc4ToEuc2Prod q).2 0, (euc4ToEuc2Prod q).2 1] : Euc2) = (euc4ToEuc2Prod q).2 := by
      ext i; fin_cases i <;> rfl
    rw [hvq, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hpol_bij : Function.Bijective (fderiv ℝ polar4D z) := by
    have hfd : (fderiv ℝ polar4DInv (polar4D z)).comp (fderiv ℝ polar4D z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z hpolInv_diff hpol_diff, hpol_ev.fderiv_eq, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ polar4D z) := fun a b hab => by
      have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hfd
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, hab, hb]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Euc4, Module.finrank_prod] : Module.finrank ℝ Euc4 = Module.finrank ℝ ((ℝ × ℝ) × (ℝ × ℝ)))).mp hinj⟩
  have hv0_abs : |(polar4D z).2.1| ≤ 1 := by
    have h := PiLp.norm_apply_le v₀ (0 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hv
  have hv1_abs : |(polar4D z).2.2| ≤ 1 := by
    have h := PiLp.norm_apply_le v₀ (1 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hv
  have hH_bij : Function.Bijective (fderiv ℝ (archHMap c_s) (polar4D z)) :=
    archHMap_bijective_fderiv hc0 hc64 hcW hv0_abs hv1_abs hrv_lo
  have hG_diff : DifferentiableAt ℝ G z := ((archHMap_contDiff c_s).differentiable (by simp) _).comp z hpol_diff
  have hG_bij : Function.Bijective (fderiv ℝ G z) := by
    change Function.Bijective (fderiv ℝ (archHMap c_s ∘ polar4D) z)
    rw [fderiv_comp z ((archHMap_contDiff c_s).differentiable (by simp) _) hpol_diff]
    exact hH_bij.comp hpol_bij
  have hGz_loc : |(euc4ToEuc2Prod (G z)).1 0| < 1 ∧ |(euc4ToEuc2Prod (G z)).1 1| < 1 ∧ ‖(euc4ToEuc2Prod (G z)).2‖ < 2 := by
    refine ⟨?_, ?_, ?_⟩
    · change |-(1 / 16 : ℝ) + 1 / (8 * archHeight) * _| < 1; linarith only [hα_le]
    · change |Real.arcsin ((R2 (‖y₀‖⁻¹ • y₀)) 1)| < 1; rw [hG_β0.2, Real.arcsin_zero, abs_zero]; norm_num
    · change ‖archV2D _ _ _ _‖ < 2; linarith only [hv_norm]
  have hL_bij := torusLocalChart4D_bijective_fderiv hGz_loc.1 hGz_loc.2.1 hGz_loc.2.2
  have harch_diff : DifferentiableAt ℝ (archMap4D c_s) z :=
    ((contDiffOn_archMap4D c_s).contDiffAt
      (isOpen_archOpenDom.mem_nhds ⟨by linarith only [hr1], by linarith only [hr2], by linarith only [hv]⟩)).differentiableAt (by simp)
  have hfd_eq : (R4 : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (archMap4D c_s) z) =
      (fderiv ℝ torusLocalChart4D (G z)).comp (fderiv ℝ G z) := by
    rw [← R4.fderiv (x := archMap4D c_s z), ← fderiv_comp z R4.differentiableAt harch_diff,
      hG_ev.fderiv_eq, fderiv_comp z (contDiff_torusLocalChart4D.differentiable (by simp) _) hG_diff]
  have hcomp_bij : Function.Bijective ((R4 : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (archMap4D c_s) z)) := by
    rw [hfd_eq]; exact hL_bij.comp hG_bij
  have hR4_inv : Function.Bijective (R4.symm : Euc4 →L[ℝ] Euc4) := R4.symm.bijective
  have hEq' : (fderiv ℝ (archMap4D c_s) z) = (R4.symm : Euc4 →L[ℝ] Euc4).comp ((R4 : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (archMap4D c_s) z)) := by
    ext v; simp
  rw [hEq']; exact hR4_inv.comp hcomp_bij

end TorusLocalChartEllipAndArchMap

end Poincare4DModern.Core
