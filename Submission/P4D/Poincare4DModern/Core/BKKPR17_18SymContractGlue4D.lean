import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SymContract4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Ch. 17: Smooth Symmetric Contraction Gluing (`BKKPR17_18SymContractGlue4D`)

Completes the full 4D smooth symmetric contraction of a punctured-torus handle and an arbitrary
positive-genus `SmoothModelSurfaceStage4D b` using BOTH dual caps `C_A j` and `C_B j`
(Freedman–Quinn §2.3, BKKPR Lemma 15.8 / Ch. 17):

1. **Part 1 (`symCs`, `radAff4D`, `attachSmoothAnnulus4D`, `SymTorusInvariant`)**:
   - Canonical symmetric thinning width `symCs ∈ (0, 1/64]` and `symRhoB ∈ (0, 3/64]`.
   - Universal radial-affine diffeomorphism `radAff4D a b` and universal annulus-gluing wrapper
     `attachSmoothAnnulus4D` (gluing ANY smooth 4D annulus onto ANY `SmoothCap4D b_in` via
     `glueSmooth4DAlongSeam`).
   - Open geometric disjointness invariant `SymTorusInvariant R_tube` inside `W_tor` recording all
     5 push-off windows simultaneously (`|v₁| < 1/32`, empty vertical shaft `‖(α, β)‖ ≤ R_tube / 3`,
     `{θ ≈ -1} ⇒ v₀ > -5/8`, `{φ ≈ -1} ⇒ v₀ < -1/6`, `{v₀ ≥ 3/4} ⇒ φ₀ < -1/8`).
2. **Part 2 (`torusBendCapThin4D`)**:
   - Thinned `basisA` bent cap using `torusBendNeck4D sgn ∘ scaleV4D symCs`, satisfying
     `SymTorusInvariant R_tube` and `v₀ ≥ -symCs`, `φ₀ < 7/8` everywhere in `W_tor`.
3. **Part 3 (`torusRoofCapB4D`)**:
   - Chains `archMap4D symCs` (2-punctured arch gluing `C_B^-` and `C_B^+`) + `ellipToCircle2D` +
     bottom Taylor collar (`g_bot`) + vertical tube `tubeNeck4D` (`vertTube4D`) + top Taylor collar
     (`g_rev`) into a single `SmoothCap4D` matching `F_base_thin (affDisc4D (1/8, 0) r_B ·)` and
     satisfying `SymTorusInvariant R_tube`.
4. **Part 4 (`contractPuncturedTorusSym`, `symmetricContractSurfaceStage`)**:
   - Single `m = 3` call to `glueCapsIntoPuncturedBase4D` gluing `D_A^-`, `D_A^+`, and
     `torusRoofCapB4D` into `F_base ∘ thinNormalMap4D symCs (1/2)`, then gluing all `g` handles
     of `S : SmoothModelSurfaceStage4D b` into a single `SmoothCap4D b` fixing an outer collar
     identically and preserving `SymTorusInvariant` in every handle's `W_tor j` for ambient push-off!
-/

noncomputable section

open scoped Topology Manifold ContDiff
open Set Filter Metric

namespace Poincare4DModern.Core

/-! ## Part 1 — Canonical Widths, Radial Affine Maps, `attachSmoothAnnulus4D` & `SymTorusInvariant` -/

section SymContractGlueCore

/-- Canonical normal-thinning width `symCs ∈ (0, 1/64]` valid simultaneously for `archMap4D` and
`tubeNeck4D`. -/
def symCs : ℝ :=
  min (1 / 64 : ℝ) (min (archMaxWidth / (2 * archDepth)) (tubeMaxWidth / (2 * tubeHeight)))

lemma symCs_pos : 0 < symCs := by
  unfold symCs
  have hD : 0 < 2 * archDepth := by linarith [archDepth_bounds.1]
  have hT : 0 < 2 * tubeHeight := by linarith [tubeHeight_pos]
  exact lt_min (by norm_num) (lt_min (div_pos archMaxWidth_pos hD) (div_pos tubeMaxWidth_pos hT))

lemma symCs_le : symCs ≤ 1 / 64 := min_le_left _ _

lemma symCs_arch_width : 2 * archDepth * symCs ≤ archMaxWidth := by
  have hD : 0 < 2 * archDepth := by linarith [archDepth_bounds.1]
  have h1 : symCs ≤ archMaxWidth / (2 * archDepth) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have h2 := (le_div_iff₀ hD).mp h1
  linarith only [h2]

lemma symCs_tube_width : 2 * tubeHeight * symCs ≤ tubeMaxWidth := by
  have hT : 0 < 2 * tubeHeight := by linarith [tubeHeight_pos]
  have h1 : symCs ≤ tubeMaxWidth / (2 * tubeHeight) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have h2 := (le_div_iff₀ hT).mp h1
  linarith only [h2]

/-- Canonical `basisB` parallel sub-cap radius `symRhoB = 2 * archDepth * symCs / archHeight`. -/
def symRhoB : ℝ := 2 * archDepth * symCs / archHeight

lemma symRhoB_pos : 0 < symRhoB := by
  unfold symRhoB
  have hD : 0 < archDepth := by linarith [archDepth_bounds.1]
  have hH : 0 < archHeight := by linarith [archHeight_bounds.1]
  exact div_pos (mul_pos (mul_pos (by norm_num) hD) symCs_pos) hH

lemma symRhoB_le : symRhoB ≤ 3 / 64 := by
  unfold symRhoB
  have hD := archDepth_bounds
  have hH := archHeight_bounds
  have hH_pos : 0 < archHeight := by linarith [hH.1]
  rw [div_le_iff₀ hH_pos]
  nlinarith only [hD.2, hH.1, symCs_pos, symCs_le]

/-- Radial-affine 4D map `radAff4D a b : (u, v) ↦ (((a * ‖u‖ + b) / ‖u‖) • u, v)`, sending
spheres of radius `r` to spheres of radius `a * r + b` while fixing `v` identically! -/
def radAff4D (a b : ℝ) (z : Euc4) : Euc4 :=
  let u := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  euc2ProdToEuc4 (((a * ‖u‖ + b) * ‖u‖⁻¹) • u, v)

lemma radAff4D_fst (a b : ℝ) (z : Euc4) :
    (euc4ToEuc2Prod (radAff4D a b z)).1 =
      ((a * ‖(euc4ToEuc2Prod z).1‖ + b) * ‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod z).1 := by
  unfold radAff4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]

lemma radAff4D_snd (a b : ℝ) (z : Euc4) :
    (euc4ToEuc2Prod (radAff4D a b z)).2 = (euc4ToEuc2Prod z).2 := by
  unfold radAff4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]

lemma radAff4D_norm {a b : ℝ} {z : Euc4} (hu : 0 < ‖(euc4ToEuc2Prod z).1‖)
    (hpos : 0 < a * ‖(euc4ToEuc2Prod z).1‖ + b) :
    ‖(euc4ToEuc2Prod (radAff4D a b z)).1‖ = a * ‖(euc4ToEuc2Prod z).1‖ + b := by
  rw [radAff4D_fst, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hpos, abs_inv, abs_of_pos hu,
    mul_assoc, inv_mul_cancel₀ hu.ne', mul_one]

lemma radAff4D_unit {a b : ℝ} {z : Euc4} (hu : 0 < ‖(euc4ToEuc2Prod z).1‖)
    (hpos : 0 < a * ‖(euc4ToEuc2Prod z).1‖ + b) :
    ‖(euc4ToEuc2Prod (radAff4D a b z)).1‖⁻¹ • (euc4ToEuc2Prod (radAff4D a b z)).1 =
      ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1 := by
  rw [radAff4D_norm hu hpos, radAff4D_fst, smul_smul, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

lemma radAff4D_leftInv {a b : ℝ} (ha : a ≠ 0) {z : Euc4}
    (hu : 0 < ‖(euc4ToEuc2Prod z).1‖) (hpos : 0 < a * ‖(euc4ToEuc2Prod z).1‖ + b) :
    radAff4D a⁻¹ (-b / a) (radAff4D a b z) = z := by
  have hn := radAff4D_norm hu hpos
  have h1 : a⁻¹ * (a * ‖(euc4ToEuc2Prod z).1‖ + b) + (-b / a) = ‖(euc4ToEuc2Prod z).1‖ := by
    field_simp [ha]; ring
  unfold radAff4D
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  dsimp only
  have hrad_eq : ((a⁻¹ * ‖(euc4ToEuc2Prod (radAff4D a b z)).1‖ + -b / a) *
      ‖(euc4ToEuc2Prod (radAff4D a b z)).1‖⁻¹) • (euc4ToEuc2Prod (radAff4D a b z)).1 =
      (euc4ToEuc2Prod z).1 := by
    rw [hn, h1, radAff4D_fst, smul_smul]
    have hc : ‖(euc4ToEuc2Prod z).1‖ * (a * ‖(euc4ToEuc2Prod z).1‖ + b)⁻¹ *
        ((a * ‖(euc4ToEuc2Prod z).1‖ + b) * ‖(euc4ToEuc2Prod z).1‖⁻¹) = 1 := by
      field_simp [hu.ne', hpos.ne']; exact div_self (by linarith only [hpos])
    rw [hc, one_smul]
  have hgoal : euc2ProdToEuc4
      (((a⁻¹ * ‖(euc4ToEuc2Prod (radAff4D a b z)).1‖ + -b / a) *
        ‖(euc4ToEuc2Prod (radAff4D a b z)).1‖⁻¹) • (euc4ToEuc2Prod (radAff4D a b z)).1,
        (euc4ToEuc2Prod (radAff4D a b z)).2) = z := by
    rw [hrad_eq, radAff4D_snd, euc2ProdToEuc4_euc4ToEuc2Prod]
  simpa [radAff4D, euc4ToEuc2Prod_euc2ProdToEuc4] using hgoal

lemma contDiffOn_radAff4D (a b : ℝ) :
    ContDiffOn ℝ ∞ (radAff4D a b) {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} := by
  let U : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0}
  have hu : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) U := euc4FstCLM.contDiff.contDiffOn
  have hn : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) U := hu.norm ℝ fun _ hz => hz
  have hinv : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖⁻¹) U :=
    hn.inv fun _ hz => norm_ne_zero_iff.mpr hz
  have hsc : ContDiffOn ℝ ∞ (fun z : Euc4 => (a * ‖(euc4ToEuc2Prod z).1‖ + b) * ‖(euc4ToEuc2Prod z).1‖⁻¹) U :=
    (((contDiffOn_const (c := a)).mul hn).add (contDiffOn_const (c := b))).mul hinv
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn ((hsc.smul hu).prodMk euc4SndCLM.contDiff.contDiffOn)

lemma radAff4D_bijective_fderiv {a b : ℝ} (ha : a ≠ 0) {z : Euc4}
    (hu : 0 < ‖(euc4ToEuc2Prod z).1‖) (hpos : 0 < a * ‖(euc4ToEuc2Prod z).1‖ + b) :
    Function.Bijective (fderiv ℝ (radAff4D a b) z) := by
  let U : Set Euc4 := {q : Euc4 | 0 < ‖(euc4ToEuc2Prod q).1‖ ∧ 0 < a * ‖(euc4ToEuc2Prod q).1‖ + b}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
      (isOpen_lt continuous_const ((continuous_const.mul (continuous_norm.comp euc4FstCLM.continuous)).add continuous_const))
  have hev : (radAff4D a⁻¹ (-b / a) ∘ radAff4D a b) =ᶠ[𝓝 z] id :=
    Filter.eventually_of_mem (hU_open.mem_nhds ⟨hu, hpos⟩) fun q hq => radAff4D_leftInv ha hq.1 hq.2
  have hd1 : DifferentiableAt ℝ (radAff4D a b) z :=
    ((contDiffOn_radAff4D a b).contDiffAt (isOpen_ne.preimage euc4FstCLM.continuous |>.mem_nhds
      (norm_ne_zero_iff.mp hu.ne'))).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (radAff4D a⁻¹ (-b / a)) (radAff4D a b z) :=
    ((contDiffOn_radAff4D a⁻¹ (-b / a)).contDiffAt (isOpen_ne.preimage euc4FstCLM.continuous |>.mem_nhds
      (norm_ne_zero_iff.mp (by
        show ‖(euc4ToEuc2Prod (radAff4D a b z)).1‖ ≠ 0
        rw [radAff4D_norm hu hpos]; exact hpos.ne')))).differentiableAt (by simp)
  have hfd : (fderiv ℝ (radAff4D a⁻¹ (-b / a)) (radAff4D a b z)).comp (fderiv ℝ (radAff4D a b) z) =
      ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z hd2 hd1, hev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (radAff4D a b) z) := fun x y hxy => by
    have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hfd
    have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hfd
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
    rw [← hx, hxy, hy]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- **Universal Smooth Annulus Attachment (`attachSmoothAnnulus4D`)**:
Glues ANY smooth 4D annulus `F_out : U_out → M` (defined on an open neighborhood `U_out` of
`{1 ≤ ‖u‖ ≤ 3/2, ‖v‖ ≤ 1}`, injective there, matching `b_in` on `‖u‖ = 1` and `b_out` on
`‖u‖ = 3/2`) smoothly onto ANY `D_in : SmoothCap4D b_in` via `glueSmooth4DAlongSeam`,
rescaling `{‖u‖ ≤ 3/2}` to `{‖u‖ ≤ 1}` to produce `D_out : SmoothCap4D b_out` with tight range and
open-interior containment inside `D_in ∪ F_out ∪ V_seam`! -/
theorem attachSmoothAnnulus4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b_in b_out : FramedDiskBoundary M K}
    (D_in : SmoothCap4D b_in)
    {U_out : Set Euc4} {F_out : Euc4 → M}
    (hUout_open : IsOpen U_out)
    (hOut_sub : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_out)
    (hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out U_out)
    (hFout_bij : ∀ z ∈ U_out, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z))
    (hFout_inj : Set.InjOn F_out {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
    (hAgree_in : ∀ p : attachingRegion, F_out (handleToEuc4 p.1) = b_in.map p)
    (hAgree_out : ∀ p : attachingRegion,
      F_out (euc2ProdToEuc4 ((3 / 2 : ℝ) • (p.1.1 : Euc2), (p.1.2 : Euc2))) = b_out.map p)
    (hDisj_in_out : Disjoint
      (D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
    (hOut_disj_K : Disjoint
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) K)
    (hIn_disj_bout : Disjoint
      (D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Set.range b_out.map))
    (hOut_open_disj_bout : Disjoint
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) (Set.range b_out.map))
    (V_seam : Set M) (hVseam_open : IsOpen V_seam)
    (hVseam_bin : Set.range b_in.map ⊆ V_seam)
    (hVseam_K : Disjoint V_seam K)
    (hVseam_bout : Disjoint V_seam (Set.range b_out.map)) :
    ∃ D_out : SmoothCap4D b_out,
      Set.range D_out.disc.framing ⊆
        Set.range D_in.disc.framing ∪
          (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
            ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ∪ V_seam ∧
      D_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
          (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 ∧
            ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ∪ V_seam := by
  classical
  obtain ⟨U_in, hUin_open, hUin_sub, hUin_bij⟩ := D_in.exists_open_bij_fderiv
  have hAgree : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      D_in.disc.extMap z = F_out z := fun z hz1 hz2 => by
    let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz1.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz2⟩), mem_sphere_zero_iff_norm.mpr hz1⟩
    have hpz : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    rw [← hpz, D_in.disc.extMap_eq, D_in.disc.agrees_boundary p, hAgree_in p]
  have hDisj : Disjoint
      (D_in.disc.extMap '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
    refine hDisj_in_out.mono_left ?_
    rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
    let p : StandardHandle := (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz1.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz2⟩)
    refine ⟨p, mem_ball_zero_iff.mpr hz1, ?_⟩
    rw [← D_in.disc.extMap_eq]; exact congrArg D_in.disc.extMap (euc2ProdToEuc4_euc4ToEuc2Prod z)
  have hSeam_in_V : F_out '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ V_seam := by
    rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
    let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz1.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz2⟩), mem_sphere_zero_iff_norm.mpr hz1⟩
    have hpz : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    rw [← hpz, hAgree_in p]; exact hVseam_bin ⟨p, rfl⟩
  obtain ⟨δ, W, F_glue, hδ0, hδ8, hW_open, hW_sub, hF_cd, hF_bij, hF_in, hF_out, hF_V, hF_outer_img, hF_inj⟩ :=
    glueSmooth4DAlongSeam (ε₀ := 1 / 2) (ρ := 1) (by norm_num) le_rfl zero_lt_one le_rfl
      hUout_open hUin_open hVseam_open
      (by convert hOut_sub using 1; ext z; norm_num) hUin_sub
      hFout_cd hFout_bij (by convert hFout_inj using 1; ext z; norm_num)
      D_in.disc.contMDiff_extMap.contMDiffOn hUin_bij hAgree
      (by convert hDisj using 1; ext z; norm_num) hSeam_in_V
  let scale32 : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((3 / 2 : ℝ) • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let scale23 : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((2 / 3 : ℝ) • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hsc32_cd : ContDiff ℝ ∞ scale32 :=
    euc2ProdToEuc4CLM.contDiff.comp ((euc4FstCLM.contDiff.const_smul (3 / 2 : ℝ)).prodMk euc4SndCLM.contDiff)
  have hsc23_cd : ContDiff ℝ ∞ scale23 :=
    euc2ProdToEuc4CLM.contDiff.comp ((euc4FstCLM.contDiff.const_smul (2 / 3 : ℝ)).prodMk euc4SndCLM.contDiff)
  have hsc_inv : ∀ z : Euc4, scale23 (scale32 z) = z := fun z => by
    unfold scale23 scale32
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, one_smul]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hsc32_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ scale32 z) := fun z => by
    have hfd : (fderiv ℝ scale23 (scale32 z)).comp (fderiv ℝ scale32 z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hsc23_cd.differentiable (by simp) _) (hsc32_cd.differentiable (by simp) _),
        show scale23 ∘ scale32 = id from funext hsc_inv, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ scale32 z) := fun a b hab => by
      have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hfd
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, hab, hb]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let F_cap : Euc4 → M := F_glue ∘ scale32
  let U_cap : Set Euc4 := scale32 ⁻¹' W
  have hUcap_open : IsOpen U_cap := hW_open.preimage hsc32_cd.continuous
  have hUcap_sub : {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_cap := fun z hz =>
    hW_sub ⟨by
      dsimp only [scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith [hz.1],
      by dsimp only [scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hz.2⟩
  have hFcap_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_cap U_cap :=
    hF_cd.comp hsc32_cd.contMDiff.contMDiffOn (fun _ hz => hz)
  have hFcap_bij : ∀ z ∈ U_cap, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_cap z) ∘ F_cap) z) := fun z hz => by
    have h1 : DifferentiableAt ℝ (chartAt Euc4 (F_glue (scale32 z)) ∘ F_glue) (scale32 z) := by
      have hcd := hF_cd.contMDiffAt (hW_open.mem_nhds hz)
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_glue (scale32 z))) (F_glue (scale32 z)) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (hch.comp _ hcd)).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ scale32 z := (hsc32_cd.differentiable (by simp)) z
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F_glue (scale32 z)) ∘ F_glue) ∘ scale32) z)
    rw [fderiv_comp z h1 h2]
    exact (hF_bij (scale32 z) hz).comp (hsc32_bij z)
  have hFcap_img : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      F_cap z ∈ Set.range D_in.disc.framing ∪
        (F_out '' {q : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ ≤ 3 / 2 ∧
          ‖(euc4ToEuc2Prod q).2‖ ≤ 1}) ∪ V_seam := fun z hu hv => by
    let w := scale32 z
    have hwn : ‖(euc4ToEuc2Prod w).1‖ = (3 / 2 : ℝ) * ‖(euc4ToEuc2Prod z).1‖ := by
      dsimp only [w, scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have hwv : ‖(euc4ToEuc2Prod w).2‖ ≤ 1 := by dsimp only [w, scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv
    have hw_W : w ∈ W := hUcap_sub ⟨hu, hv⟩
    by_cases h1 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 - δ
    · rw [show F_cap z = F_glue w from rfl, hF_in w hw_W h1]
      left; left
      let p : StandardHandle := (⟨(euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr (by linarith)⟩,
        ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hwv⟩)
      have hpw : handleToEuc4 p = w := euc2ProdToEuc4_euc4ToEuc2Prod w
      exact ⟨p, by rw [← D_in.disc.extMap_eq, hpw]⟩
    · push Not at h1
      by_cases h2 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1
      · exact Or.inr (hF_V w h1.le h2 hwv)
      · push Not at h2
        left; right
        rcases hF_outer_img w h2.le (by linarith) hwv with ⟨w', hw', hEq⟩
        exact ⟨w', ⟨hw'.1, by linarith [hw'.2.1], hw'.2.2⟩, hEq⟩
  have hFcap_open : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ < 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      F_cap z ∈ (D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
        (F_out '' {q : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < 3 / 2 ∧
          ‖(euc4ToEuc2Prod q).2‖ ≤ 1}) ∪ V_seam := fun z hu hv => by
    let w := scale32 z
    have hwn : ‖(euc4ToEuc2Prod w).1‖ = (3 / 2 : ℝ) * ‖(euc4ToEuc2Prod z).1‖ := by
      dsimp only [w, scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have hwv : ‖(euc4ToEuc2Prod w).2‖ ≤ 1 := by dsimp only [w, scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv
    have hw_W : w ∈ W := hUcap_sub ⟨hu.le, hv⟩
    by_cases h1 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 - δ
    · rw [show F_cap z = F_glue w from rfl, hF_in w hw_W h1]
      left; left
      let p : StandardHandle := (⟨(euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr (by linarith)⟩,
        ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hwv⟩)
      have hpw : handleToEuc4 p = w := euc2ProdToEuc4_euc4ToEuc2Prod w
      exact ⟨p, mem_ball_zero_iff.mpr (by linarith), by rw [← D_in.disc.extMap_eq, hpw]⟩
    · push Not at h1
      by_cases h2 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1
      · exact Or.inr (hF_V w h1.le h2 hwv)
      · push Not at h2
        left; right
        rcases hF_outer_img w h2.le (by linarith) hwv with ⟨w', hw', hEq⟩
        have hw'_lt : ‖(euc4ToEuc2Prod w').1‖ < 3 / 2 := by
          by_contra hge; push Not at hge
          have hw'32 : ‖(euc4ToEuc2Prod w').1‖ = 3 / 2 := le_antisymm (by linarith [hw'.2.1]) hge
          have hw'_W : w' ∈ W := hW_sub ⟨hw'.2.1, hw'.2.2⟩
          have hFw' : F_glue w' = F_out w' := hF_out w' hw'_W (by linarith)
          have hwEq : w' = w := hF_inj ⟨by linarith [hw'.1], hw'.2.1, hw'.2.2⟩
            ⟨by linarith, by linarith, hwv⟩ (hFw'.trans hEq)
          rw [hwEq] at hw'32; linarith
        exact ⟨w', ⟨hw'.1, hw'_lt, hw'.2.2⟩, hEq⟩
  have hFcap_bdy : ∀ p : attachingRegion, F_cap (handleToEuc4 p.1) = b_out.map p := fun p => by
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hp2 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
    have hw_W : scale32 (handleToEuc4 p.1) ∈ W := hUcap_sub
      ⟨by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp1.le,
       by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp2⟩
    have hw_norm : ‖(euc4ToEuc2Prod (scale32 (handleToEuc4 p.1))).1‖ = 3 / 2 := by
      simp only [scale32, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), hp1, mul_one]
    change F_glue (scale32 (handleToEuc4 p.1)) = b_out.map p
    rw [hF_out _ hw_W (by linarith [hw_norm])]
    simpa [scale32, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hAgree_out p
  have hUcap_handle : handleToEuc4 '' (Set.univ : Set StandardHandle) ⊆ U_cap := by
    rintro _ ⟨p, -, rfl⟩
    exact hUcap_sub ⟨by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2,
      by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2⟩
  obtain ⟨E_glob, hE_cd, hE_ev, hE_eq⟩ := extend_contMDiffOn_standardHandle_to_euc4 hUcap_open hUcap_handle hFcap_cd
  have hE_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) (handleToEuc4 p)) := fun p => by
    have hev : (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) =ᶠ[𝓝 (handleToEuc4 p)]
        (chartAt Euc4 (F_cap (handleToEuc4 p)) ∘ F_cap) := by
      rw [hE_eq p]
      exact (hE_ev (handleToEuc4 p) ⟨p, mem_univ p, rfl⟩).mono fun y hy => congrArg _ hy
    rw [hev.fderiv_eq]
    exact hFcap_bij (handleToEuc4 p) (hUcap_handle ⟨p, mem_univ p, rfl⟩)
  have hE_loc_inj : ∀ p : StandardHandle, ∃ U ∈ 𝓝 p, Set.InjOn (fun q : StandardHandle => E_glob (handleToEuc4 q)) U := by
    intro p
    let z₀ := handleToEuc4 p
    let e := chartAt Euc4 (E_glob z₀)
    have hcd : ContDiffAt ℝ ∞ (e ∘ E_glob) z₀ :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z₀ hE_cd.contMDiffAt)
    let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ E_glob) z₀)
      (LinearMap.ker_eq_bot.mpr (hE_bij p).1) (LinearMap.range_eq_top.mpr (hE_bij p).2)
    have hstrict : HasStrictFDerivAt (e ∘ E_glob) (L : Euc4 →L[ℝ] Euc4) z₀ :=
      hcd.hasStrictFDerivAt_fderiv (by simp)
    let ph := hstrict.toOpenPartialHomeomorph (e ∘ E_glob)
    refine ⟨handleToEuc4 ⁻¹' ph.source, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds
      (ph.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source), fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
    exact isEmbedding_handleToEuc4.injective (ph.injOn hq₁ hq₂ (congrArg e hEq))
  let discOut : CInfFramedDisc b_out :=
    { framing := ⟨fun p => E_glob (handleToEuc4 p), hE_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      locally_injective := hE_loc_inj
      extMap := E_glob
      contMDiff_extMap := hE_cd
      extMap_eq := fun _ => rfl
      agrees_boundary := fun p => (hE_eq p.1).trans (hFcap_bdy p)
      disjoint_K := by
        rw [Set.disjoint_left]
        rintro _ ⟨p, rfl⟩ hyK
        change E_glob (handleToEuc4 p) ∈ K at hyK
        rw [hE_eq p] at hyK
        rcases hFcap_img (handleToEuc4 p)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
          with (hIn | hOut) | hV
        · exact Set.disjoint_left.mp D_in.disc.disjoint_K hIn hyK
        · exact Set.disjoint_left.mp hOut_disj_K hOut hyK
        · exact Set.disjoint_left.mp hVseam_K hV hyK }
  have hopen_disj : Disjoint (discOut.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (Set.range b_out.map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hqb
    change E_glob (handleToEuc4 p) ∈ Set.range b_out.map at hqb
    rw [hE_eq p] at hqb
    rcases hFcap_open (handleToEuc4 p)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_ball_zero_iff.mp hp)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
      with (hIn | hOut) | hV
    · exact Set.disjoint_left.mp hIn_disj_bout hIn hqb
    · exact Set.disjoint_left.mp hOut_open_disj_bout hOut hqb
    · exact Set.disjoint_left.mp hVseam_bout hV hqb
  refine ⟨⟨discOut, hE_bij, hopen_disj⟩, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    change E_glob (handleToEuc4 p) ∈ _
    rw [hE_eq p]
    exact hFcap_img (handleToEuc4 p)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
  · rintro _ ⟨p, hp, rfl⟩
    change E_glob (handleToEuc4 p) ∈ _
    rw [hE_eq p]
    exact hFcap_open (handleToEuc4 p)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_ball_zero_iff.mp hp)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2)

/-- **Open Push-Off Disjointness Invariant (`SymTorusInvariant R_tube`)** inside `torusThickOpenDom`:
Encodes all 5 geometric push-off windows simultaneously as an OPEN set in `Euc4` so every gluing
seam neighborhood `V_seam` preserves it automatically! -/
def SymTorusInvariant (R_tube : ℝ) (w : Euc4) : Prop :=
  w ∈ torusThickOpenDom ∧
  ((‖torusThickInvV w‖ ≤ 3 / 2 ∧ ((torusThickInvTheta w) 0 ≤ -(1 / 2 : ℝ) ∨ (torusThickInvPhi w) 0 ≤ 0)) →
    |(torusThickInvV w) 1| < 1 / 32) ∧
  (w ∉ torusLocalChart4D '' {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ ≤ R_tube / 3 ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1}) ∧
  ((‖torusThickInvV w‖ ≤ 3 / 2 ∧ |(torusThickInvTheta w) 1| ≤ 1 / 128 ∧ (torusThickInvTheta w) 0 ≤ 0) →
    -(5 / 8 : ℝ) < (torusThickInvV w) 0) ∧
  ((‖torusThickInvV w‖ ≤ 3 / 2 ∧ (torusThickInvPhi w) 0 ≤ -(15 / 16 : ℝ) ∧ |(torusThickInvPhi w) 1| ≤ 1 / 64) →
    (torusThickInvV w) 0 < -(1 / 6 : ℝ)) ∧
  ((‖torusThickInvV w‖ ≤ 3 / 2 ∧ (torusThickInvTheta w) 0 ≤ -(1 / 2 : ℝ) ∧ (3 / 4 : ℝ) ≤ (torusThickInvV w) 0) →
    (torusThickInvPhi w) 0 < -(1 / 8 : ℝ))

lemma isOpen_symTorusInvariant (R_tube : ℝ) : IsOpen {w : Euc4 | SymTorusInvariant R_tube w} := by
  have hθ_cont : ContinuousOn torusThickInvTheta torusThickOpenDom :=
    (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn
  have hφ_cont : ContinuousOn torusThickInvPhi torusThickOpenDom :=
    ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
  have hv_cont : ContinuousOn torusThickInvV torusThickOpenDom :=
    ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
  have hθ0 : ContinuousOn (fun w => (torusThickInvTheta w) 0) torusThickOpenDom :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hθ_cont
  have hθ1 : ContinuousOn (fun w => (torusThickInvTheta w) 1) torusThickOpenDom :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hθ_cont
  have hφ0 : ContinuousOn (fun w => (torusThickInvPhi w) 0) torusThickOpenDom :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hφ_cont
  have hφ1 : ContinuousOn (fun w => (torusThickInvPhi w) 1) torusThickOpenDom :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hφ_cont
  have hv0 : ContinuousOn (fun w => (torusThickInvV w) 0) torusThickOpenDom :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hv_cont
  have hv1 : ContinuousOn (fun w => (torusThickInvV w) 1) torusThickOpenDom :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hv_cont
  have hvn : ContinuousOn (fun w => ‖torusThickInvV w‖) torusThickOpenDom :=
    continuous_norm.comp_continuousOn hv_cont
  have h_imp : ∀ (U₁ U₂ : Set Euc4), IsOpen U₁ → IsOpen U₂ →
      IsOpen (U₁ ∪ U₂) := fun _ _ h1 h2 => h1.union h2
  have hopen_gt : ∀ (f : Euc4 → ℝ) (c : ℝ), ContinuousOn f torusThickOpenDom →
      IsOpen (torusThickOpenDom ∩ {w | c < f w}) := fun f c hf =>
    hf.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Ioi
  have hopen_lt : ∀ (f : Euc4 → ℝ) (c : ℝ), ContinuousOn f torusThickOpenDom →
      IsOpen (torusThickOpenDom ∩ {w | f w < c}) := fun f c hf =>
    hf.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Iio
  have h2 : IsOpen (torusThickOpenDom ∩
      {w | (‖torusThickInvV w‖ ≤ 3 / 2 ∧ ((torusThickInvTheta w) 0 ≤ -(1 / 2 : ℝ) ∨ (torusThickInvPhi w) 0 ≤ 0)) →
        |(torusThickInvV w) 1| < 1 / 32}) := by
    have hEq : torusThickOpenDom ∩
        {w | (‖torusThickInvV w‖ ≤ 3 / 2 ∧ ((torusThickInvTheta w) 0 ≤ -(1 / 2 : ℝ) ∨ (torusThickInvPhi w) 0 ≤ 0)) →
          |(torusThickInvV w) 1| < 1 / 32} =
        (torusThickOpenDom ∩ {w | (3 / 2 : ℝ) < ‖torusThickInvV w‖}) ∪
        ((torusThickOpenDom ∩ {w | -(1 / 2 : ℝ) < (torusThickInvTheta w) 0}) ∩
          (torusThickOpenDom ∩ {w | 0 < (torusThickInvPhi w) 0})) ∪
        (torusThickOpenDom ∩ {w | |(torusThickInvV w) 1| < 1 / 32}) := by
      ext w; simp only [mem_inter_iff, mem_union, mem_setOf_eq]
      constructor
      · rintro ⟨hw, h⟩
        by_cases hv : (3 / 2 : ℝ) < ‖torusThickInvV w‖
        · exact Or.inl (Or.inl ⟨hw, hv⟩)
        · by_cases hθ : -(1 / 2 : ℝ) < (torusThickInvTheta w) 0
          · by_cases hφ : 0 < (torusThickInvPhi w) 0
            · exact Or.inl (Or.inr ⟨⟨hw, hθ⟩, ⟨hw, hφ⟩⟩)
            · exact Or.inr ⟨hw, h ⟨not_lt.mp hv, Or.inr (not_lt.mp hφ)⟩⟩
          · exact Or.inr ⟨hw, h ⟨not_lt.mp hv, Or.inl (not_lt.mp hθ)⟩⟩
      · rintro ((⟨hw, hv⟩ | ⟨⟨hw, hθ⟩, ⟨_, hφ⟩⟩) | ⟨hw, hv1⟩)
        · exact ⟨hw, fun h => absurd h.1 (not_le.mpr hv)⟩
        · exact ⟨hw, fun h => h.2.elim (fun h1 => absurd h1 (not_le.mpr hθ)) (fun h2 => absurd h2 (not_le.mpr hφ))⟩
        · exact ⟨hw, fun _ => hv1⟩
    rw [hEq]
    exact ((hopen_gt _ (3 / 2) hvn).union ((hopen_gt _ (-(1 / 2)) hθ0).inter (hopen_gt _ 0 hφ0))).union
      (hopen_lt _ (1 / 32) (continuous_abs.comp_continuousOn hv1))
  have h3 : IsOpen (torusLocalChart4D '' {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ ≤ R_tube / 3 ∧
      ‖(euc4ToEuc2Prod q).2‖ ≤ 1})ᶜ := by
    have hcpt : IsCompact {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ ≤ R_tube / 3 ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1} := by
      have hEq : {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ ≤ R_tube / 3 ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1} =
          euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc2) (R_tube / 3) ×ˢ Metric.closedBall (0 : Euc2) 1) := by
        ext q; simp only [mem_setOf_eq, mem_image, mem_prod, mem_closedBall_zero_iff]
        constructor
        · intro hq; exact ⟨euc4ToEuc2Prod q, hq, euc2ProdToEuc4_euc4ToEuc2Prod q⟩
        · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨hu, hv⟩
      rw [hEq]
      exact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image euc2ProdToEuc4CLM.continuous
    exact (hcpt.image contDiff_torusLocalChart4D.continuous).isClosed.isOpen_compl
  have h4 : IsOpen (torusThickOpenDom ∩
      {w | (‖torusThickInvV w‖ ≤ 3 / 2 ∧ |(torusThickInvTheta w) 1| ≤ 1 / 128 ∧ (torusThickInvTheta w) 0 ≤ 0) →
        -(5 / 8 : ℝ) < (torusThickInvV w) 0}) := by
    have hEq : torusThickOpenDom ∩
        {w | (‖torusThickInvV w‖ ≤ 3 / 2 ∧ |(torusThickInvTheta w) 1| ≤ 1 / 128 ∧ (torusThickInvTheta w) 0 ≤ 0) →
          -(5 / 8 : ℝ) < (torusThickInvV w) 0} =
        (torusThickOpenDom ∩ {w | (3 / 2 : ℝ) < ‖torusThickInvV w‖}) ∪
        (torusThickOpenDom ∩ {w | 1 / 128 < |(torusThickInvTheta w) 1|}) ∪
        (torusThickOpenDom ∩ {w | 0 < (torusThickInvTheta w) 0}) ∪
        (torusThickOpenDom ∩ {w | -(5 / 8 : ℝ) < (torusThickInvV w) 0}) := by
      ext w; simp only [mem_inter_iff, mem_union, mem_setOf_eq]
      constructor
      · rintro ⟨hw, h⟩
        by_cases h1 : (3 / 2 : ℝ) < ‖torusThickInvV w‖
        · exact Or.inl (Or.inl (Or.inl ⟨hw, h1⟩))
        · by_cases h2 : 1 / 128 < |(torusThickInvTheta w) 1|
          · exact Or.inl (Or.inl (Or.inr ⟨hw, h2⟩))
          · by_cases h3 : 0 < (torusThickInvTheta w) 0
            · exact Or.inl (Or.inr ⟨hw, h3⟩)
            · exact Or.inr ⟨hw, h ⟨not_lt.mp h1, not_lt.mp h2, not_lt.mp h3⟩⟩
      · rintro (((⟨hw, h1⟩ | ⟨hw, h2⟩) | ⟨hw, h3⟩) | ⟨hw, h4⟩)
        · exact ⟨hw, fun h => absurd h.1 (not_le.mpr h1)⟩
        · exact ⟨hw, fun h => absurd h.2.1 (not_le.mpr h2)⟩
        · exact ⟨hw, fun h => absurd h.2.2 (not_le.mpr h3)⟩
        · exact ⟨hw, fun _ => h4⟩
    rw [hEq]
    exact (((hopen_gt _ (3 / 2) hvn).union (hopen_gt _ (1 / 128) (continuous_abs.comp_continuousOn hθ1))).union
      (hopen_gt _ 0 hθ0)).union (hopen_gt _ (-(5 / 8)) hv0)
  have h5 : IsOpen (torusThickOpenDom ∩
      {w | (‖torusThickInvV w‖ ≤ 3 / 2 ∧ (torusThickInvPhi w) 0 ≤ -(15 / 16 : ℝ) ∧ |(torusThickInvPhi w) 1| ≤ 1 / 64) →
        (torusThickInvV w) 0 < -(1 / 6 : ℝ)}) := by
    have hEq : torusThickOpenDom ∩
        {w | (‖torusThickInvV w‖ ≤ 3 / 2 ∧ (torusThickInvPhi w) 0 ≤ -(15 / 16 : ℝ) ∧ |(torusThickInvPhi w) 1| ≤ 1 / 64) →
          (torusThickInvV w) 0 < -(1 / 6 : ℝ)} =
        (torusThickOpenDom ∩ {w | (3 / 2 : ℝ) < ‖torusThickInvV w‖}) ∪
        (torusThickOpenDom ∩ {w | -(15 / 16 : ℝ) < (torusThickInvPhi w) 0}) ∪
        (torusThickOpenDom ∩ {w | 1 / 64 < |(torusThickInvPhi w) 1|}) ∪
        (torusThickOpenDom ∩ {w | (torusThickInvV w) 0 < -(1 / 6 : ℝ)}) := by
      ext w; simp only [mem_inter_iff, mem_union, mem_setOf_eq]
      constructor
      · rintro ⟨hw, h⟩
        by_cases h1 : (3 / 2 : ℝ) < ‖torusThickInvV w‖
        · exact Or.inl (Or.inl (Or.inl ⟨hw, h1⟩))
        · by_cases h2 : -(15 / 16 : ℝ) < (torusThickInvPhi w) 0
          · exact Or.inl (Or.inl (Or.inr ⟨hw, h2⟩))
          · by_cases h3 : 1 / 64 < |(torusThickInvPhi w) 1|
            · exact Or.inl (Or.inr ⟨hw, h3⟩)
            · exact Or.inr ⟨hw, h ⟨not_lt.mp h1, not_lt.mp h2, not_lt.mp h3⟩⟩
      · rintro (((⟨hw, h1⟩ | ⟨hw, h2⟩) | ⟨hw, h3⟩) | ⟨hw, h4⟩)
        · exact ⟨hw, fun h => absurd h.1 (not_le.mpr h1)⟩
        · exact ⟨hw, fun h => absurd h.2.1 (not_le.mpr h2)⟩
        · exact ⟨hw, fun h => absurd h.2.2 (not_le.mpr h3)⟩
        · exact ⟨hw, fun _ => h4⟩
    rw [hEq]
    exact (((hopen_gt _ (3 / 2) hvn).union (hopen_gt _ (-(15 / 16)) hφ0)).union
      (hopen_gt _ (1 / 64) (continuous_abs.comp_continuousOn hφ1))).union (hopen_lt _ (-(1 / 6)) hv0)
  have h6 : IsOpen (torusThickOpenDom ∩
      {w | (‖torusThickInvV w‖ ≤ 3 / 2 ∧ (torusThickInvTheta w) 0 ≤ -(1 / 2 : ℝ) ∧ (3 / 4 : ℝ) ≤ (torusThickInvV w) 0) →
        (torusThickInvPhi w) 0 < -(1 / 8 : ℝ)}) := by
    have hEq : torusThickOpenDom ∩
        {w | (‖torusThickInvV w‖ ≤ 3 / 2 ∧ (torusThickInvTheta w) 0 ≤ -(1 / 2 : ℝ) ∧ (3 / 4 : ℝ) ≤ (torusThickInvV w) 0) →
          (torusThickInvPhi w) 0 < -(1 / 8 : ℝ)} =
        (torusThickOpenDom ∩ {w | (3 / 2 : ℝ) < ‖torusThickInvV w‖}) ∪
        (torusThickOpenDom ∩ {w | -(1 / 2 : ℝ) < (torusThickInvTheta w) 0}) ∪
        (torusThickOpenDom ∩ {w | (torusThickInvV w) 0 < 3 / 4}) ∪
        (torusThickOpenDom ∩ {w | (torusThickInvPhi w) 0 < -(1 / 8 : ℝ)}) := by
      ext w; simp only [mem_inter_iff, mem_union, mem_setOf_eq]
      constructor
      · rintro ⟨hw, h⟩
        by_cases h1 : (3 / 2 : ℝ) < ‖torusThickInvV w‖
        · exact Or.inl (Or.inl (Or.inl ⟨hw, h1⟩))
        · by_cases hθ : -(1 / 2 : ℝ) < (torusThickInvTheta w) 0
          · exact Or.inl (Or.inl (Or.inr ⟨hw, hθ⟩))
          · by_cases h2 : (torusThickInvV w) 0 < 3 / 4
            · exact Or.inl (Or.inr ⟨hw, h2⟩)
            · exact Or.inr ⟨hw, h ⟨not_lt.mp h1, not_lt.mp hθ, not_lt.mp h2⟩⟩
      · rintro (((⟨hw, h1⟩ | ⟨hw, hθ⟩) | ⟨hw, h2⟩) | ⟨hw, h3⟩)
        · exact ⟨hw, fun h => absurd h.1 (not_le.mpr h1)⟩
        · exact ⟨hw, fun h => absurd h.2.1 (not_le.mpr hθ)⟩
        · exact ⟨hw, fun h => absurd h.2.2 (not_le.mpr h2)⟩
        · exact ⟨hw, fun _ => h3⟩
    rw [hEq]
    exact (((hopen_gt _ (3 / 2) hvn).union (hopen_gt _ (-(1 / 2)) hθ0)).union (hopen_lt _ (3 / 4) hv0)).union
      (hopen_lt _ (-(1 / 8)) hφ0)
  have hEq : {w : Euc4 | SymTorusInvariant R_tube w} =
      (torusThickOpenDom ∩
        {w | (‖torusThickInvV w‖ ≤ 3 / 2 ∧ ((torusThickInvTheta w) 0 ≤ -(1 / 2 : ℝ) ∨ (torusThickInvPhi w) 0 ≤ 0)) →
          |(torusThickInvV w) 1| < 1 / 32}) ∩
      (torusLocalChart4D '' {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ ≤ R_tube / 3 ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1})ᶜ ∩
      (torusThickOpenDom ∩
        {w | (‖torusThickInvV w‖ ≤ 3 / 2 ∧ |(torusThickInvTheta w) 1| ≤ 1 / 128 ∧ (torusThickInvTheta w) 0 ≤ 0) →
          -(5 / 8 : ℝ) < (torusThickInvV w) 0}) ∩
      (torusThickOpenDom ∩
        {w | (‖torusThickInvV w‖ ≤ 3 / 2 ∧ (torusThickInvPhi w) 0 ≤ -(15 / 16 : ℝ) ∧ |(torusThickInvPhi w) 1| ≤ 1 / 64) →
          (torusThickInvV w) 0 < -(1 / 6 : ℝ)}) ∩
      (torusThickOpenDom ∩
        {w | (‖torusThickInvV w‖ ≤ 3 / 2 ∧ (torusThickInvTheta w) 0 ≤ -(1 / 2 : ℝ) ∧ (3 / 4 : ℝ) ≤ (torusThickInvV w) 0) →
          (torusThickInvPhi w) 0 < -(1 / 8 : ℝ)}) := by
    ext w; simp only [SymTorusInvariant, mem_inter_iff, mem_compl_iff, mem_setOf_eq]; tauto
  rw [hEq]
  exact (((h2.inter h3).inter h4).inter h5).inter h6

/-- Thin normal band inside a `SmoothCap4D` used by symmetric surface-stage contraction:
`‖v‖ ≤ 5/8 ∧ |v₁| ≤ 1/16` (strictly containing both `subCapW0 (±1/2) (bendRho * symCs)` and
`subCapW0 (±1/2) symRhoB`, and strictly separated from `{‖v‖ ≥ 3/4}` and `{|v₁| ≥ 1/8}`)! -/
def SmoothCap4D.symBand
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) : Set M :=
  C.disc.framing '' {p : StandardHandle | ‖(p.2 : Euc2)‖ ≤ 5 / 8 ∧ |(p.2 : Euc2) 1| ≤ 1 / 16}

/-- Open-interior thin normal band inside a `SmoothCap4D`:
`(p.1 : Euc2) ∈ OpenD2 ∧ ‖(p.2 : Euc2)‖ ≤ 5/8 ∧ |(p.2 : Euc2) 1| ≤ 1/16`. -/
def SmoothCap4D.symBandOpen
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) : Set M :=
  C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2 ∧ ‖(p.2 : Euc2)‖ ≤ 5 / 8 ∧ |(p.2 : Euc2) 1| ≤ 1 / 16}

lemma SmoothCap4D.symBandOpen_subset_symBand
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) :
    C.symBandOpen ⊆ C.symBand := by
  rintro _ ⟨p, ⟨_, h1, h2⟩, rfl⟩; exact ⟨p, ⟨h1, h2⟩, rfl⟩

lemma SmoothCap4D.symBandOpen_subset_openInt
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) :
    C.symBandOpen ⊆ C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
  rintro _ ⟨p, ⟨hu, _, _⟩, rfl⟩; exact ⟨p, hu, rfl⟩

lemma SmoothCap4D.openInt_subCapW0_subset_symBandOpen
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {α ρ : ℝ} (hρ0 : 0 < ρ) (hαρ : |α| + ρ ≤ 1)
    (hα_le : |α| ≤ 1 / 2) (hρ_le : ρ ≤ 1 / 16) :
    (C.subCapW0 hρ0 hαρ).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ C.symBandOpen := by
  rintro _ ⟨p, hp, rfl⟩
  let v : Euc2 := WithLp.toLp 2 ![α + ρ * p.2.1 0, ρ * p.2.1 1]
  have hv_le1 : ‖(p.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
  have hv_split : v = WithLp.toLp 2 ![α, 0] + ρ • (p.2 : Euc2) := by ext i; fin_cases i <;> simp [v]
  have hnα : ‖(WithLp.toLp 2 ![α, 0] : Euc2)‖ = |α| := by
    have hsq : ‖(WithLp.toLp 2 ![α, 0] : Euc2)‖ ^ 2 = |α| ^ 2 := by rw [euc2_norm_sq_expand]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![α, 0] : Euc2), abs_nonneg α]
  have hv_norm : ‖v‖ ≤ 5 / 8 := by
    rw [hv_split]
    calc ‖(WithLp.toLp 2 ![α, 0] : Euc2) + ρ • (p.2 : Euc2)‖
        ≤ ‖(WithLp.toLp 2 ![α, 0] : Euc2)‖ + ‖ρ • (p.2 : Euc2)‖ := norm_add_le _ _
      _ = |α| + ρ * ‖(p.2 : Euc2)‖ := by rw [hnα, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
      _ ≤ 5 / 8 := by nlinarith only [hα_le, hρ_le, hρ0, hv_le1]
  have hv1_le : |v 1| ≤ 1 / 16 := by
    have h1 := PiLp.norm_apply_le (p.2 : Euc2) (1 : Fin 2); rw [Real.norm_eq_abs] at h1
    change |ρ * p.2.1 1| ≤ 1 / 16; rw [abs_mul, abs_of_pos hρ0]; nlinarith only [h1, hv_le1, hρ0, hρ_le]
  exact ⟨(p.1, ⟨v, mem_closedBall_zero_iff.mpr (by linarith only [hv_norm])⟩), ⟨hp, hv_norm, hv1_le⟩, rfl⟩

/-- Corresponding thin normal band on the framed attaching circle `FramedDiskBoundary`. -/
def FramedDiskBoundary.symBand
    {M : Type} [MetricSpace M] {K : Set M} (b : FramedDiskBoundary M K) : Set M :=
  b.map '' {p : attachingRegion | ‖(p.1.2 : Euc2)‖ ≤ 5 / 8 ∧ |(p.1.2 : Euc2) 1| ≤ 1 / 16}

lemma SmoothCap4D.symBand_subset_range
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) :
    C.symBand ⊆ Set.range C.disc.framing := by
  rintro _ ⟨p, _, rfl⟩; exact ⟨p, rfl⟩

lemma FramedDiskBoundary.symBand_subset_range
    {M : Type} [MetricSpace M] {K : Set M} (b : FramedDiskBoundary M K) :
    b.symBand ⊆ Set.range b.map := by
  rintro _ ⟨p, _, rfl⟩; exact ⟨p, rfl⟩

lemma SmoothCap4D.range_subCapW0_subset_symBand
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {α ρ : ℝ} (hρ0 : 0 < ρ) (hαρ : |α| + ρ ≤ 1)
    (hα_le : |α| ≤ 1 / 2) (hρ_le : ρ ≤ 1 / 16) :
    Set.range (C.subCapW0 hρ0 hαρ).disc.framing ⊆ C.symBand := by
  rintro _ ⟨p, rfl⟩
  let v : Euc2 := WithLp.toLp 2 ![α + ρ * p.2.1 0, ρ * p.2.1 1]
  have hv_le1 : ‖(p.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
  have hv_split : v = WithLp.toLp 2 ![α, 0] + ρ • (p.2 : Euc2) := by
    ext i; fin_cases i <;> simp [v]
  have hnα : ‖(WithLp.toLp 2 ![α, 0] : Euc2)‖ = |α| := by
    have hsq : ‖(WithLp.toLp 2 ![α, 0] : Euc2)‖ ^ 2 = |α| ^ 2 := by
      rw [euc2_norm_sq_expand]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![α, 0] : Euc2), abs_nonneg α]
  have hv_norm : ‖v‖ ≤ 5 / 8 := by
    rw [hv_split]
    calc ‖(WithLp.toLp 2 ![α, 0] : Euc2) + ρ • (p.2 : Euc2)‖
        ≤ ‖(WithLp.toLp 2 ![α, 0] : Euc2)‖ + ‖ρ • (p.2 : Euc2)‖ := norm_add_le _ _
      _ = |α| + ρ * ‖(p.2 : Euc2)‖ := by rw [hnα, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
      _ ≤ 5 / 8 := by nlinarith only [hα_le, hρ_le, hρ0, hv_le1]
  have hv1_le : |v 1| ≤ 1 / 16 := by
    have h1 := PiLp.norm_apply_le (p.2 : Euc2) (1 : Fin 2)
    rw [Real.norm_eq_abs] at h1
    change |ρ * p.2.1 1| ≤ 1 / 16
    rw [abs_mul, abs_of_pos hρ0]
    nlinarith only [h1, hv_le1, hρ0, hρ_le]
  exact ⟨(p.1, ⟨v, mem_closedBall_zero_iff.mpr (by linarith only [hv_norm])⟩), ⟨hv_norm, hv1_le⟩, rfl⟩

lemma torusThickMap_torusThickInv {w : Euc4} (hw : w ∈ torusThickOpenDom) :
    torusThickMap (torusThickInvTheta w) (torusThickInvPhi w) (torusThickInvV w) = w := by
  have h1 : 0 < ‖(euc4ToEuc2Prod w).1‖ := by linarith only [hw.1]
  have h2 : 0 < ‖(euc4ToEuc2Prod w).2‖ := by linarith only [hw.2.2.1]
  unfold torusThickMap torusThickInvTheta torusThickInvPhi torusThickInvV
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_smul]
  have ha : (1 + (1 / 4 : ℝ) * (4 * (‖(euc4ToEuc2Prod w).1‖ - 1))) * ‖(euc4ToEuc2Prod w).1‖⁻¹ = 1 := by
    field_simp [h1.ne']; ring
  have hb : (1 + (1 / 4 : ℝ) * (4 * (‖(euc4ToEuc2Prod w).2‖ - 1))) * ‖(euc4ToEuc2Prod w).2‖⁻¹ = 1 := by
    field_simp [h2.ne']; ring
  rw [ha, hb, one_smul, one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]

lemma mem_modelPuncturedTorus4D_of_torusThickInv {w : Euc4} (hw : w ∈ torusThickOpenDom)
    (hv : ‖torusThickInvV w‖ ≤ 1)
    (hge : (1 / 16 : ℝ) ≤ ‖torusThickInvTheta w - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi w - torusBaseE0‖ ^ 2) :
    w ∈ modelPuncturedTorus4D := by
  have h1 : 0 < ‖(euc4ToEuc2Prod w).1‖ := by linarith only [hw.1]
  have h2 : 0 < ‖(euc4ToEuc2Prod w).2‖ := by linarith only [hw.2.2.1]
  have hθ : ‖torusThickInvTheta w‖ = 1 := by
    unfold torusThickInvTheta
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h1, inv_mul_cancel₀ h1.ne']
  have hφ : ‖torusThickInvPhi w‖ = 1 := by
    unfold torusThickInvPhi
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h2, inv_mul_cancel₀ h2.ne']
  refine ⟨((⟨torusThickInvTheta w, mem_sphere_zero_iff_norm.mpr hθ⟩,
    ⟨torusThickInvPhi w, mem_sphere_zero_iff_norm.mpr hφ⟩),
    ⟨torusThickInvV w, mem_closedBall_zero_iff.mpr hv⟩), ⟨hge, mem_univ _⟩,
    torusThickMap_torusThickInv hw⟩

end SymContractGlueCore

/-! ## Part 2 — Thinned Bent `basisA` Cap (`torusBendCapThin4D`) -/

section TorusBendCapThin

/-- Quantitative normal & angular bounds for `torusBendNeck4D sgn` on thinned normal fibers
`‖v‖ ≤ symCs`: `v₀ ≥ -symCs`, `|v₁| ≤ symCs`, `|φ 1| > 1/64`, and `v₀ ≥ 3/4 ⇒ φ 0 < -1/8`! -/
lemma torusBendNeck4D_thin_bounds {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    {z : Euc4} (hu1 : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖) (hu2 : ‖(euc4ToEuc2Prod z).1‖ ≤ 1)
    (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ symCs) :
    let w := torusBendNeck4D sgn z
    w ∈ modelPuncturedTorus4D ∧
    w ∈ torusThickOpenDom ∧
    -(symCs) ≤ (torusThickInvV w) 0 ∧
    |(torusThickInvV w) 1| ≤ symCs ∧
    (1 / 64 : ℝ) < |(torusThickInvPhi w) 1| ∧
    ((3 / 4 : ℝ) ≤ (torusThickInvV w) 0 → (torusThickInvPhi w) 0 < -(1 / 8 : ℝ)) := by
  have hv1 : ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := hv.trans (symCs_le.trans (by norm_num))
  have hmem : torusBendNeck4D sgn z ∈ modelPuncturedTorus4D :=
    torusBendNeck4D_mem_torus hsgn hu1 hu2 hv1
  have hopen : torusBendNeck4D sgn z ∈ torusThickOpenDom :=
    modelPuncturedTorus4D_subset_openDom hmem
  set u := (euc4ToEuc2Prod z).1
  set v := (euc4ToEuc2Prod z).2
  set t := bendParamT ‖u‖
  set c := bendCoords3D (t, v 0, v 1)
  have hu_pos : 0 < ‖u‖ := by linarith only [hu1]
  have ht_lo : bendT0 ≤ t := by
    dsimp only [t, bendParamT]; have := bendT0_lt; have := bendT1_bounds.1; nlinarith only [hu2, this, bendT0_lt]
  have ht_hi : t ≤ bendT1 := by
    dsimp only [t, bendParamT]; have := bendT0_lt; have := bendT1_bounds.1; nlinarith only [hu1, this, bendT0_lt]
  have hv0_abs : |v 0| ≤ symCs := by
    have h := PiLp.norm_apply_le v (0 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hv
  have hv1_abs : |v 1| ≤ symCs := by
    have h := PiLp.norm_apply_le v (1 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hv
  have hv1_sq : v 0 ^ 2 + v 1 ^ 2 ≤ 1 := by
    rw [← euc2_norm_sq_expand]; nlinarith only [hv1, norm_nonneg v]
  have hcb := bendCoords3D_bounds ht_lo ht_hi hv1_sq
  have hθ1 : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
  have hφ1 : ‖rotAngle2D (sgn * c.1) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have hvc_norm : ‖(WithLp.toLp 2 ![c.2.1, c.2.2] : Euc2)‖ ≤ 1 := by
    have hsq : ‖(WithLp.toLp 2 ![c.2.1, c.2.2] : Euc2)‖ ^ 2 ≤ 1 := by
      rw [euc2_norm_sq_expand]; simpa using hcb.2.2.2.1
    nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 ![c.2.1, c.2.2] : Euc2)]
  have hinv := torusThickInv_leftInverse hθ1 hφ1 hvc_norm
  have hinv_phi : torusThickInvPhi (torusBendNeck4D sgn z) = rotAngle2D (sgn * c.1) torusBaseE0 := hinv.2.1
  have hinv_v : torusThickInvV (torusBendNeck4D sgn z) = WithLp.toLp 2 ![c.2.1, c.2.2] := hinv.2.2
  set τ := bendTau t (v 1)
  have hlam := bendLam_bounds τ
  have hlam_t := bendLam_bounds t
  have hbr0 : 0 < bendRho := bendRho_pos
  have hbr8 : bendRho ≤ 1 / 8 := bendRho_le_eighth
  have hv0_ge : -(symCs) ≤ c.2.1 := by
    change -(symCs) ≤ (bendShrinkFrenet (τ, v 0)).2
    by_cases hτ : τ ≤ 1 / 4
    · rw [bendShrinkFrenet_of_le_quarter hτ]
      dsimp only
      have h1 : |bendLam τ * v 0| ≤ symCs := by
        rw [abs_mul, abs_of_pos (bendLam_pos τ)]
        nlinarith only [hlam.1, hlam.2, hv0_abs, symCs_pos, abs_nonneg (v 0)]
      exact (abs_le.mp h1).1
    · push Not at hτ
      have hτ0 : 0 ≤ τ := by linarith only [hτ]
      have hY0 : 0 ≤ qbY τ := by rw [← qbY_zero]; exact qbY_mono hτ0
      have hlam_eq : bendLam τ = bendRho / 8 := bendLam_eq_rho (by linarith only [hτ])
      dsimp only [bendShrinkFrenet, qbFrenet]
      rw [hlam_eq]
      have hpert : |bendRho / 8 * v 0 * Real.cos (qbAngle τ)| ≤ symCs := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < bendRho / 8)]
        have hm1 : bendRho / 8 * |v 0| ≤ symCs := by nlinarith only [hbr0, hbr8, hv0_abs, symCs_pos, abs_nonneg (v 0)]
        exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans hm1
      linarith only [hY0, (abs_le.mp hpert).1]
  have hv1_le : |c.2.2| ≤ symCs := by
    change |bendV1Out t (v 1)| ≤ symCs
    unfold bendV1Out
    have hχ0 : 0 ≤ bendChiV1 t := Real.smoothTransition.nonneg (4 * t)
    have hχ1 : bendChiV1 t ≤ 1 := Real.smoothTransition.le_one (4 * t)
    have ht1 : |(1 - bendChiV1 t) * (bendLam t * v 1)| ≤ (1 - bendChiV1 t) * symCs := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hχ1]), abs_of_pos (bendLam_pos t)]
      have h1 : bendLam t * |v 1| ≤ symCs := by nlinarith only [hlam_t.1, hlam_t.2, hv1_abs, symCs_pos, abs_nonneg (v 1)]
      exact mul_le_mul_of_nonneg_left h1 (by linarith only [hχ1])
    have ht2 : |bendChiV1 t * Real.sin (bendRho / 8 * v 1)| ≤ bendChiV1 t * symCs := by
      rw [abs_mul, abs_of_nonneg hχ0]
      have hsin : |Real.sin (bendRho / 8 * v 1)| ≤ symCs :=
        Real.abs_sin_le_abs.trans (by
          rw [abs_mul, abs_of_pos (by positivity : 0 < bendRho / 8)]
          nlinarith only [hbr0, hbr8, hv1_abs, symCs_pos, abs_nonneg (v 1)])
      exact mul_le_mul_of_nonneg_left hsin hχ0
    have htri := abs_add_le ((1 - bendChiV1 t) * (bendLam t * v 1)) (bendChiV1 t * Real.sin (bendRho / 8 * v 1))
    linarith only [htri, ht1, ht2]
  have hphi1_gt : (1 / 64 : ℝ) < |(rotAngle2D (sgn * c.1) torusBaseE0) 1| := by
    change (1 / 64 : ℝ) < |Real.sin (sgn * c.1) * 1 + Real.cos (sgn * c.1) * 0|
    rw [mul_one, mul_zero, add_zero]
    have hsin_abs : |Real.sin (sgn * c.1)| = |Real.sin c.1| := by
      rcases hsgn with rfl | rfl <;> simp
    rw [hsin_abs]
    have hc1_lo : 1 / 32 ≤ c.1 := by
      have hbp : (1 / 2 : ℝ) ≤ bendPhi0 := by
        unfold bendPhi0
        have h1 : (1 / 4 : ℝ) ≤ Real.arcsin (1 / 4) := by
          have hs : Real.sin (1 / 4 : ℝ) ≤ 1 / 4 := Real.sin_le (by norm_num)
          have hpi := Real.two_le_pi
          have has := Real.arcsin_sin (x := (1 / 4 : ℝ)) (by linarith) (by linarith)
          exact le_trans (le_of_eq has.symm) (Real.arcsin_le_arcsin hs)
        linarith only [h1]
      linarith only [hcb.1, hbp]
    have hc1_hi : c.1 ≤ Real.pi - 1 / 32 := by linarith only [hcb.2.1]
    have hsin_pos : (1 / 64 : ℝ) < Real.sin c.1 := by
      by_cases hhalf : c.1 ≤ Real.pi / 2
      · have hle : Real.sin (1 / 32 : ℝ) ≤ Real.sin c.1 :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hhalf hc1_lo
        have h32 : (1 / 64 : ℝ) < Real.sin (1 / 32 : ℝ) := by
          have h := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 32)
          nlinarith only [h]
        linarith only [hle, h32]
      · push Not at hhalf
        rw [← Real.sin_pi_sub]
        have hle : Real.sin (1 / 32 : ℝ) ≤ Real.sin (Real.pi - c.1) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith only [hhalf]) (by linarith only [hc1_hi])
        have h32 : (1 / 64 : ℝ) < Real.sin (1 / 32 : ℝ) := by
          have h := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 32)
          nlinarith only [h]
        linarith only [hle, h32]
    rw [abs_of_pos (by linarith only [hsin_pos])]; exact hsin_pos
  have hv0_phi : (3 / 4 : ℝ) ≤ c.2.1 → (rotAngle2D (sgn * c.1) torusBaseE0) 0 < -(1 / 8 : ℝ) := fun hv0_34 => by
    change Real.cos (sgn * c.1) * 1 - Real.sin (sgn * c.1) * 0 < -(1 / 8 : ℝ)
    rw [mul_one, mul_zero, sub_zero]
    have hcos_eq : Real.cos (sgn * c.1) = Real.cos c.1 := by rcases hsgn with rfl | rfl <;> simp
    rw [hcos_eq]
    have hτ_pos : 0 < τ := by
      by_contra hle; push Not at hle
      have h21 : c.2.1 = bendLam τ * v 0 := by
        change (bendShrinkFrenet (τ, v 0)).2 = _
        rw [bendShrinkFrenet_of_le_quarter (by linarith only [hle])]
      have habs : |c.2.1| ≤ symCs := by
        rw [h21, abs_mul, abs_of_pos (bendLam_pos τ)]
        nlinarith only [hlam.1, hlam.2, hv0_abs, symCs_pos, abs_nonneg (v 0)]
      linarith only [hv0_34, (abs_le.mp habs).2, symCs_le]
    have hX0 : 0 ≤ qbX τ := by rw [← qbX_zero]; exact qbX_mono hτ_pos.le
    have hc1_ge : 15 / 8 - 1 / 64 < c.1 := by
      have hlam_eq : bendLam τ = bendRho / 8 := bendLam_eq_rho (by linarith only [hτ_pos])
      have h1 : c.1 = bendPhiShift + (qbX τ - bendRho / 8 * v 0 * Real.sin (qbAngle τ)) := by
        dsimp only [c, bendCoords3D, bendPsiEnd, bendShrinkFrenet, qbFrenet]
        change bendPhiShift + (qbX τ - bendLam τ * v 0 * Real.sin (qbAngle τ)) = _
        rw [hlam_eq]
      have hpert : |bendRho / 8 * v 0 * Real.sin (qbAngle τ)| ≤ 1 / 64 := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < bendRho / 8)]
        have hm1 : bendRho / 8 * |v 0| ≤ 1 / 64 := by nlinarith only [hbr0, hbr8, hv0_abs, symCs_pos, symCs_le, abs_nonneg (v 0)]
        exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans hm1
      linarith only [h1, hX0, bendPhiShift_gt, (abs_le.mp hpert).2]
    have hcos_half : Real.cos c.1 = 1 - 2 * Real.sin (c.1 / 2) ^ 2 := by
      have h := Real.cos_two_mul (c.1 / 2)
      rw [show 2 * (c.1 / 2) = c.1 by ring] at h
      have hcs := Real.cos_sq_add_sin_sq (c.1 / 2)
      linarith only [h, hcs]
    rw [hcos_half]
    have hsin_ge : Real.sin (9 / 10 : ℝ) ≤ Real.sin (c.1 / 2) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith only [hcb.2.1]) (by linarith only [hc1_ge])
    have hsin910 : (77 / 100 : ℝ) < Real.sin (9 / 10 : ℝ) := by
      have h := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 9 / 10)
      nlinarith only [h]
    nlinarith only [hsin_ge, hsin910]
  refine ⟨hmem, hopen, ?_, ?_, ?_, ?_⟩
  · rw [hinv_v]; simpa using hv0_ge
  · rw [hinv_v]; simpa using hv1_le
  · rw [hinv_phi]; exact hphi1_gt
  · rw [hinv_v, hinv_phi]; simpa using hv0_phi

set_option maxHeartbeats 400000 in
/-- **Thinned Smoothly Bent `basisA` Cap (`torusBendCapThin4D`)**:
Glues `S.torusMap j ∘ torusBendNeck4D sgn ∘ scaleV4D symCs` onto the thinned parallel sub-cap
`C_A.subCapW0 (sgn * (-1/2)) (bendRho * symCs)` (with `flipV0` if `sgn = 1`), matching
`S.torusMap j (torusThickMap u (chordS1 (sgn * 1/2)) (symCs • v))` on the boundary and preserving
`SymTorusInvariant R_tube` AND `(torusThickInvPhi w) 0 < 7/8` AND `-(1/16) < (torusThickInvV w) 0`
everywhere on `D.openInt` inside `W_tor`! -/
theorem torusBendCapThin4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus)
    (W_tor : Set Euc4) (hWtor_open : IsOpen W_tor)
    (htor_sub_W : modelPuncturedTorus4D ⊆ W_tor)
    (hW_sub_dom : W_tor ⊆ S.torusOpenDom j)
    (htor_injW : Set.InjOn (S.torusMap j) W_tor)
    (C_A : SmoothCap4D (S.toThickened.basisA j))
    (hCA_disj : Disjoint (C_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    {R_tube : ℝ} (hR0 : 0 < R_tube) (hR_le : R_tube ≤ 1 / 512)
    (b_out : FramedDiskBoundary M K)
    (hb_out : ∀ p : attachingRegion,
      b_out.map p = S.torusMap j (torusThickMap p.1.1.1 (chordS1 (sgn * (1 / 2))) (symCs • p.1.2.1)))
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_basisA : Set.range (S.toThickened.basisA j).map ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K) :
    ∃ D : SmoothCap4D b_out,
      Set.range D.disc.framing ⊆
        (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w})) ∪
          C_A.symBand ∧
      Set.range D.disc.framing ⊆
        (S.torusMap j '' modelPuncturedTorus4D) ∪ C_A.symBand ∪ V_amb ∧
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧
          (torusThickInvPhi w) 0 < 7 / 8 ∧ -(1 / 16 : ℝ) < (torusThickInvV w) 0})) ∪
        C_A.symBandOpen := by
  classical
  have hρ_pos : 0 < bendRho * symCs := mul_pos bendRho_pos symCs_pos
  have hρ_le16 : bendRho * symCs ≤ 1 / 16 := by nlinarith only [bendRho_pos, bendRho_le_eighth, symCs_pos, symCs_le]
  have hρ_le : bendRho * symCs ≤ 1 / 8 := by linarith only [hρ_le16]
  have hαρ_pos : |-(1 / 2 : ℝ)| + bendRho * symCs ≤ 1 := by
    rw [abs_neg, abs_of_pos (by norm_num)]; linarith only [hρ_le]
  have hαρ_neg : |(1 / 2 : ℝ)| + bendRho * symCs ≤ 1 := by
    rw [abs_of_pos (by norm_num)]; linarith only [hρ_le]
  obtain ⟨b_in, D_in, hDin_range, hDin_open, hbin_sub_bA, hb_in_eq⟩ :
      ∃ (b_in : FramedDiskBoundary M K) (D_in : SmoothCap4D b_in),
        Set.range D_in.disc.framing ⊆ C_A.symBand ∧
        D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ C_A.symBandOpen ∧
        Set.range b_in.map ⊆ Set.range (S.toThickened.basisA j).map ∧
        (∀ p : attachingRegion,
          b_in.map p = (S.toThickened.basisA j).map
            (if sgn = 1 then subDiscW0AttachingCoord hρ_pos hαρ_pos (flipV0Attaching p)
             else subDiscW0AttachingCoord hρ_pos hαρ_neg p)) := by
    rcases hsgn with rfl | rfl
    · refine ⟨_, (C_A.subCapW0 hρ_pos hαρ_pos).flipV0,
        (SmoothCap4D.range_flipV0 _).trans_subset (C_A.range_subCapW0_subset_symBand _ _ (by norm_num) hρ_le16),
        (SmoothCap4D.openInt_flipV0 _).trans_subset (C_A.openInt_subCapW0_subset_symBandOpen _ _ (by norm_num) hρ_le16),
        ?_, fun p => by simp [FramedDiskBoundary.flipV0, FramedDiskBoundary.subDiscW0]⟩
      rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩
    · refine ⟨_, C_A.subCapW0 hρ_pos hαρ_neg,
        C_A.range_subCapW0_subset_symBand _ _ (by norm_num) hρ_le16,
        C_A.openInt_subCapW0_subset_symBandOpen _ _ (by norm_num) hρ_le16,
        ?_, fun p => by simp only [FramedDiskBoundary.subDiscW0, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]; rfl⟩
      rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩
  -- Every point of `torusBendNeck4D sgn (scaleV4D symCs z)` satisfies `SymTorusInvariant R_tube`!
  have hneck_inv : ∀ {z : Euc4}, 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ symCs → SymTorusInvariant R_tube (torusBendNeck4D sgn z) := by
    intro z hu1 hu2 hv
    obtain ⟨hmem, hopen, hv0_ge, hv1_le, hφ1_gt, hv0_φ⟩ := torusBendNeck4D_thin_bounds hsgn hu1 hu2 hv
    refine ⟨hopen, fun _ => lt_of_le_of_lt hv1_le (by linarith only [symCs_le]), ?_,
      fun _ => by linarith only [hv0_ge, symCs_le],
      fun h => absurd h.2.2 (not_le.mpr hφ1_gt),
      fun h => hv0_φ h.2.2⟩
    rintro ⟨q, ⟨hq1, hq2⟩, hEq⟩
    have hq_abs0 : |(euc4ToEuc2Prod q).1 0| ≤ 1 := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h
      linarith only [h, hq1, hR_le]
    have hq_abs1 : |(euc4ToEuc2Prod q).1 1| ≤ 1 := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h
      linarith only [h, hq1, hR_le]
    have hθ1 : ‖rotAngle2D ((euc4ToEuc2Prod q).1 0) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
      nlinarith only [hsq, norm_nonneg torusAntiE0]
    have hφ1 : ‖rotAngle2D ((euc4ToEuc2Prod q).1 1) torusBaseE0‖ = 1 := by
      rw [norm_rotAngle2D, norm_torusBaseE0]
    have hinv_q := torusThickInv_leftInverse hθ1 hφ1 hq2
    have hφ_eq : torusThickInvPhi (torusBendNeck4D sgn z) = rotAngle2D ((euc4ToEuc2Prod q).1 1) torusBaseE0 := by
      rw [← hEq]; exact hinv_q.2.1
    rw [hφ_eq] at hφ1_gt
    have hsin_le : |(rotAngle2D ((euc4ToEuc2Prod q).1 1) torusBaseE0) 1| ≤ R_tube / 3 := by
      change |Real.sin ((euc4ToEuc2Prod q).1 1) * 1 + Real.cos ((euc4ToEuc2Prod q).1 1) * 0| ≤ R_tube / 3
      rw [mul_one, mul_zero, add_zero]
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h
      exact Real.abs_sin_le_abs.trans (h.trans hq1)
    linarith only [hφ1_gt, hsin_le, hR_le]
  -- Define the open seam zone `W_seam` inside `W_tor` containing `b_in` and satisfying `SymTorusInvariant`!
  let W_seam : Set Euc4 :=
    W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧ (torusThickInvPhi w) 0 < 7 / 8 ∧
      -(1 / 16 : ℝ) < (torusThickInvV w) 0}
  have hWseam_open : IsOpen W_seam := by
    have hφ0 : ContinuousOn (fun w => (torusThickInvPhi w) 0) torusThickOpenDom :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
    have hv0 : ContinuousOn (fun w => (torusThickInvV w) 0) torusThickOpenDom :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
    have hEq : W_seam = W_tor ∩ {w | SymTorusInvariant R_tube w} ∩
        (torusThickOpenDom ∩ {w | (torusThickInvPhi w) 0 < 7 / 8}) ∩
        (torusThickOpenDom ∩ {w | -(1 / 16 : ℝ) < (torusThickInvV w) 0}) := by
      ext w; simp only [W_seam, mem_inter_iff, mem_setOf_eq]
      exact ⟨fun ⟨hW, hS, h1, h2⟩ => ⟨⟨⟨hW, hS⟩, hS.1, h1⟩, hS.1, h2⟩,
        fun ⟨⟨⟨hW, hS⟩, _, h1⟩, _, h2⟩ => ⟨hW, hS, h1, h2⟩⟩
    rw [hEq]
    exact ((hWtor_open.inter (isOpen_symTorusInvariant R_tube)).inter
      (hφ0.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Iio)).inter
      (hv0.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Ioi)
  let V_seam : Set M := V_amb ∩ (S.torusMap j '' W_seam)
  have hVseam_open : IsOpen V_seam :=
    hVamb_open.inter (isOpen_image_of_contMDiffOn_bijective_fderiv (S.isOpen_torusOpenDom j)
      (S.contMDiffOn_torusMap j) (S.bij_fderiv_torusMap j) hWseam_open (inter_subset_left.trans hW_sub_dom))
  -- Build the annulus map `F_out z = S.torusMap j (torusBendNeck4D sgn (scaleV4D symCs (radShiftHalf4D z)))`!
  let F_out : Euc4 → M := fun z => S.torusMap j (torusBendNeck4D sgn (scaleV4D symCs (radShiftHalf4D z)))
  let U_out : Set Euc4 :=
    {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖} ∩
      (fun z => scaleV4D symCs (radShiftHalf4D z)) ⁻¹'
        (torusBendImmDom ∩ torusBendNeck4D sgn ⁻¹' (S.torusOpenDom j))
  have hsc_cd : ContDiff ℝ ∞ (scaleV4D symCs) :=
    euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk (euc4SndCLM.contDiff.const_smul symCs))
  have hsr_cd : ContDiffOn ℝ ∞ (fun z => scaleV4D symCs (radShiftHalf4D z))
      {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖} :=
    hsc_cd.comp_contDiffOn contDiffOn_radShiftHalf4D
  have hUout_open : IsOpen U_out := by
    have h1 : IsOpen {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖} :=
      isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
    have h2 : IsOpen (torusBendImmDom ∩ torusBendNeck4D sgn ⁻¹' (S.torusOpenDom j)) :=
      ((contDiffOn_torusBendNeck4D sgn).continuousOn.mono inter_subset_left).isOpen_inter_preimage
        isOpen_torusBendImmDom (S.isOpen_torusOpenDom j)
    exact hsr_cd.continuousOn.isOpen_inter_preimage h1 h2
  have hAnn_map : ∀ {z : Euc4}, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      1 / 2 ≤ ‖(euc4ToEuc2Prod (scaleV4D symCs (radShiftHalf4D z))).1‖ ∧
      ‖(euc4ToEuc2Prod (scaleV4D symCs (radShiftHalf4D z))).1‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod (scaleV4D symCs (radShiftHalf4D z))).2‖ ≤ symCs := fun {z} h1 h2 hv => by
    have hgt : 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ := by linarith only [h1]
    have hfst : (euc4ToEuc2Prod (scaleV4D symCs (radShiftHalf4D z))).1 = (euc4ToEuc2Prod (radShiftHalf4D z)).1 := by
      unfold scaleV4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsnd : (euc4ToEuc2Prod (scaleV4D symCs (radShiftHalf4D z))).2 = symCs • (euc4ToEuc2Prod z).2 := by
      unfold scaleV4D radShiftHalf4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    refine ⟨by rw [hfst, radShiftHalf4D_norm hgt]; linarith only [h1],
      by rw [hfst, radShiftHalf4D_norm hgt]; linarith only [h2],
      by rw [hsnd, norm_smul, Real.norm_eq_abs, abs_of_pos symCs_pos]; nlinarith only [symCs_pos, hv]⟩
  have hOut_sub : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_out := fun z ⟨hz1, hz2, hzv⟩ => by
    have ha := hAnn_map hz1 hz2 hzv
    have hv1 : ‖(euc4ToEuc2Prod (scaleV4D symCs (radShiftHalf4D z))).2‖ ≤ 1 :=
      ha.2.2.trans (symCs_le.trans (by norm_num))
    exact ⟨show 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ by linarith only [hz1],
      torusBendAnnulus_subset_immDom ⟨ha.1, ha.2.1, hv1⟩,
      S.torus_subset_dom j (torusBendNeck4D_mem_torus hsgn ha.1 ha.2.1 hv1)⟩
  have hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out U_out := by
    have h1 : ContDiffOn ℝ ∞ (fun z => torusBendNeck4D sgn (scaleV4D symCs (radShiftHalf4D z))) U_out :=
      ((contDiffOn_torusBendNeck4D sgn).mono inter_subset_left).comp
        (hsr_cd.mono inter_subset_left) (fun _ hz => hz.2.1)
    exact (S.contMDiffOn_torusMap j).comp h1.contMDiffOn (fun _ hz => hz.2.2)
  have hFout_bij : ∀ z ∈ U_out, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z) := fun z hz => by
    have hd1 : DifferentiableAt ℝ radShiftHalf4D z :=
      (contDiffOn_radShiftHalf4D.contDiffAt ((isOpen_lt continuous_const
        (continuous_norm.comp euc4FstCLM.continuous)).mem_nhds hz.1)).differentiableAt (by simp)
    have hdsc : DifferentiableAt ℝ (scaleV4D symCs) (radShiftHalf4D z) :=
      (hsc_cd.differentiable (by simp)) _
    have hd2 : DifferentiableAt ℝ (torusBendNeck4D sgn) (scaleV4D symCs (radShiftHalf4D z)) :=
      (((contDiffOn_torusBendNeck4D sgn).mono inter_subset_left).contDiffAt
        (isOpen_torusBendImmDom.mem_nhds hz.2.1)).differentiableAt (by simp)
    have hd3 : DifferentiableAt ℝ (chartAt Euc4 (F_out z) ∘ S.torusMap j)
        (torusBendNeck4D sgn (scaleV4D symCs (radShiftHalf4D z))) := by
      have hcd := (S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds hz.2.2)
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_out z)) (F_out z) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp
        (hch.comp (torusBendNeck4D sgn (scaleV4D symCs (radShiftHalf4D z))) hcd)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((((chartAt Euc4 (F_out z) ∘ S.torusMap j) ∘ torusBendNeck4D sgn) ∘
      scaleV4D symCs) ∘ radShiftHalf4D) z)
    rw [fderiv_comp z ((hd3.comp _ hd2).comp _ hdsc) hd1,
      fderiv_comp (radShiftHalf4D z) (hd3.comp _ hd2) hdsc,
      fderiv_comp (scaleV4D symCs (radShiftHalf4D z)) hd3 hd2]
    exact (((S.bij_fderiv_torusMap j _ hz.2.2).comp
      (torusBendNeck4D_bijective_fderiv hsgn hz.2.1.1 hz.2.1.2.1 hz.2.1.2.2)).comp
      (scaleV4D_bijective_fderiv symCs_pos.ne' _)).comp
      (radShiftHalf4D_bijective_fderiv hz.1)
  have hFout_inj : Set.InjOn F_out {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := fun z₁ hz₁ z₂ hz₂ hEq => by
    have ha1 := hAnn_map hz₁.1 hz₁.2.1 hz₁.2.2
    have ha2 := hAnn_map hz₂.1 hz₂.2.1 hz₂.2.2
    have htor := htor_injW
      (htor_sub_W (torusBendNeck4D_mem_torus hsgn ha1.1 ha1.2.1 (ha1.2.2.trans (symCs_le.trans (by norm_num)))))
      (htor_sub_W (torusBendNeck4D_mem_torus hsgn ha2.1 ha2.2.1 (ha2.2.2.trans (symCs_le.trans (by norm_num))))) hEq
    have hsc := torusBendNeck4D_injOn hsgn
      ⟨ha1.1, ha1.2.1, ha1.2.2.trans (symCs_le.trans (by norm_num))⟩
      ⟨ha2.1, ha2.2.1, ha2.2.2.trans (symCs_le.trans (by norm_num))⟩ htor
    have hrad : radShiftHalf4D z₁ = radShiftHalf4D z₂ := by
      have h := congrArg (scaleV4D symCs⁻¹) hsc
      simpa [scaleV4D_leftInv symCs_pos.ne'] using h
    have h := congrArg radShiftHalfInv4D hrad
    rwa [radShiftHalf4D_leftInv (by linarith only [hz₁.1]),
      radShiftHalf4D_leftInv (by linarith only [hz₂.1])] at h
  have hAgree_in : ∀ p : attachingRegion, F_out (handleToEuc4 p.1) = b_in.map p := fun p => by
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hp2 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
    have hrad_eq : scaleV4D symCs (radShiftHalf4D (handleToEuc4 p.1)) =
        euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1.1, symCs • p.1.2.1) := by
      unfold scaleV4D radShiftHalf4D handleToEuc4
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hp1]
      congr 1; apply Prod.ext
      · rw [show 1 - (2 * (1 : ℝ))⁻¹ = 1 / 2 by norm_num]
      · rfl
    have hnorm : ‖(euc4ToEuc2Prod (scaleV4D symCs (radShiftHalf4D (handleToEuc4 p.1)))).1‖ = 1 / 2 := by
      rw [hrad_eq, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one]
    have hv_le : ‖(euc4ToEuc2Prod (scaleV4D symCs (radShiftHalf4D (handleToEuc4 p.1)))).2‖ ≤ 1 := by
      rw [hrad_eq, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos symCs_pos]
      nlinarith only [symCs_pos, symCs_le, hp2]
    dsimp only [F_out]
    rw [hb_in_eq p]
    rcases hsgn with rfl | rfl
    · simp only [↓reduceIte]; rw [S.basisA_eq j]
      congr 1
      rw [torusBendNeck4D_inner_seam_pos hnorm hv_le]
      congr 1; apply Subtype.ext; apply Prod.ext
      · apply Subtype.ext; change (2 : ℝ) • _ = p.1.1.1
        rw [hrad_eq, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]; norm_num
      · apply Subtype.ext; ext i; fin_cases i
        · change -(1 / 2 : ℝ) + bendRho * (-(euc4ToEuc2Prod (scaleV4D symCs (radShiftHalf4D (handleToEuc4 p.1)))).2 0) =
              -(1 / 2 : ℝ) + bendRho * symCs * (-(p.1.2.1 0))
          rw [hrad_eq, euc4ToEuc2Prod_euc2ProdToEuc4]; simp [PiLp.smul_apply]; ring
        · change bendRho * (euc4ToEuc2Prod (scaleV4D symCs (radShiftHalf4D (handleToEuc4 p.1)))).2 1 =
              bendRho * symCs * p.1.2.1 1
          rw [hrad_eq, euc4ToEuc2Prod_euc2ProdToEuc4]; simp [PiLp.smul_apply]; ring
    · rw [if_neg (by norm_num), S.basisA_eq j]
      congr 1
      rw [torusBendNeck4D_inner_seam_neg hnorm hv_le]
      congr 1; apply Subtype.ext; apply Prod.ext
      · apply Subtype.ext; change (2 : ℝ) • _ = p.1.1.1
        rw [hrad_eq, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]; norm_num
      · apply Subtype.ext; ext i; fin_cases i
        · change (1 / 2 : ℝ) + bendRho * (euc4ToEuc2Prod (scaleV4D symCs (radShiftHalf4D (handleToEuc4 p.1)))).2 0 =
              (1 / 2 : ℝ) + bendRho * symCs * p.1.2.1 0
          rw [hrad_eq, euc4ToEuc2Prod_euc2ProdToEuc4]; simp [PiLp.smul_apply]; ring
        · change bendRho * (euc4ToEuc2Prod (scaleV4D symCs (radShiftHalf4D (handleToEuc4 p.1)))).2 1 =
              bendRho * symCs * p.1.2.1 1
          rw [hrad_eq, euc4ToEuc2Prod_euc2ProdToEuc4]; simp [PiLp.smul_apply]; ring
  have hAgree_out : ∀ p : attachingRegion,
      F_out (euc2ProdToEuc4 ((3 / 2 : ℝ) • (p.1.1 : Euc2), (p.1.2 : Euc2))) = b_out.map p := fun p => by
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hrad1 : radShiftHalf4D (euc2ProdToEuc4 ((3 / 2 : ℝ) • (p.1.1 : Euc2), (p.1.2 : Euc2))) =
        handleToEuc4 p.1 := by
      unfold radShiftHalf4D handleToEuc4
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      dsimp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
        hp1, mul_one, smul_smul, show (1 - (2 * (3 / 2 : ℝ))⁻¹) * (3 / 2) = 1 by norm_num, one_smul]
    have hrad_eq : scaleV4D symCs (radShiftHalf4D (euc2ProdToEuc4 ((3 / 2 : ℝ) • (p.1.1 : Euc2), (p.1.2 : Euc2)))) =
        euc2ProdToEuc4 (p.1.1.1, symCs • p.1.2.1) := by
      rw [hrad1]; unfold scaleV4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    dsimp only [F_out]; rw [hrad_eq, hb_out p]
    congr 1
    simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using
      torusBendNeck4D_outer_seam hsgn (z := euc2ProdToEuc4 (p.1.1.1, symCs • p.1.2.1))
        (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hp1)
  have hVseam_bin : Set.range b_in.map ⊆ V_seam := by
    rintro _ ⟨p, rfl⟩
    refine ⟨hVamb_basisA (hbin_sub_bA ⟨p, rfl⟩), ?_⟩
    rw [← hAgree_in p]
    have hhp1 : ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖ = 1 := by
      unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_sphere_zero_iff_norm.mp p.2
    have hhp2 : ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).2‖ ≤ 1 := by
      unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2.2
    have ha := hAnn_map hhp1.ge (hhp1.le.trans (by norm_num)) hhp2
    have htb := torusBendNeck4D_thin_bounds hsgn ha.1 ha.2.1 ha.2.2
    have hφ_lt : (torusThickInvPhi (torusBendNeck4D sgn (scaleV4D symCs (radShiftHalf4D (handleToEuc4 p.1))))) 0 < 7 / 8 := by
      have hlt1 : ‖(euc4ToEuc2Prod (scaleV4D symCs (radShiftHalf4D (handleToEuc4 p.1)))).1‖ < 1 := by
        have hgt : 1 / 2 < ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖ := by linarith only [hhp1]
        unfold scaleV4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, radShiftHalf4D_norm hgt, hhp1]; norm_num
      obtain ⟨φ, hφ_gt, hφ_le, hφ_eq⟩ := torusBendNeck4D_phi_strict hsgn ha.1 hlt1
        (ha.2.2.trans (symCs_le.trans (by norm_num)))
      rw [hφ_eq]; simp only [rotAngle2D, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, sub_zero]
      have hcos_eq : Real.cos (sgn * φ) = Real.cos φ := by rcases hsgn with rfl | rfl <;> simp
      rw [hcos_eq, ← cos_bendPhi0]
      exact Real.strictAntiOn_cos ⟨bendPhi0_pos.le, by linarith [bendPhi0_lt_pi_div_three, Real.pi_pos]⟩
        ⟨by linarith [bendPhi0_pos], by linarith⟩ hφ_gt
    exact ⟨_, ⟨htor_sub_W htb.1, hneck_inv ha.1 ha.2.1 ha.2.2, hφ_lt, by linarith only [htb.2.2.1, symCs_le]⟩, rfl⟩
  have hq_out_tor : ∀ q : attachingRegion,
      torusThickMap q.1.1.1 (chordS1 (sgn * (1 / 2))) (symCs • q.1.2.1) ∈ modelPuncturedTorus4D ∧
      (torusThickInvPhi (torusThickMap q.1.1.1 (chordS1 (sgn * (1 / 2))) (symCs • q.1.2.1))) 0 = 7 / 8 := fun q => by
    have hq_abs : |sgn * (1 / 2 : ℝ)| ≤ 2 := by rcases hsgn with rfl | rfl <;> norm_num
    have hv_le : ‖symCs • q.1.2.1‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos symCs_pos]
      nlinarith only [symCs_pos, symCs_le, mem_closedBall_zero_iff.mp q.1.2.2]
    refine ⟨⟨((⟨q.1.1.1, q.2⟩, ⟨chordS1 (sgn * (1 / 2)), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hq_abs)⟩),
        ⟨symCs • q.1.2.1, mem_closedBall_zero_iff.mpr hv_le⟩), ⟨?_, mem_univ _⟩, rfl⟩, ?_⟩
    · change (1 / 16 : ℝ) ≤ ‖q.1.1.1 - torusBaseE0‖ ^ 2 + ‖chordS1 (sgn * (1 / 2)) - torusBaseE0‖ ^ 2
      rw [norm_sq_chordS1_sub_e0 hq_abs]
      have hsq : (sgn * (1 / 2 : ℝ)) ^ 2 = 1 / 4 := by rcases hsgn with rfl | rfl <;> norm_num
      linarith [sq_nonneg ‖q.1.1.1 - torusBaseE0‖]
    · rw [(torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp q.2) (norm_chordS1 hq_abs) hv_le).2.1]
      rcases hsgn with rfl | rfl <;> simp [chordS1] <;> norm_num
  have hOut_open_sub_Wseam :
      F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ S.torusMap j '' W_seam := by
    rintro _ ⟨z, ⟨h1, h2, hv⟩, rfl⟩
    have ha := hAnn_map h1 h2.le hv
    have hlt1 : ‖(euc4ToEuc2Prod (scaleV4D symCs (radShiftHalf4D z))).1‖ < 1 := by
      unfold scaleV4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, radShiftHalf4D_norm (by linarith only [h1])]
      linarith only [h2]
    have htb := torusBendNeck4D_thin_bounds hsgn ha.1 ha.2.1 ha.2.2
    obtain ⟨φ, hφ_gt, hφ_le, hφ_eq⟩ := torusBendNeck4D_phi_strict hsgn ha.1 hlt1
      (ha.2.2.trans (symCs_le.trans (by norm_num)))
    have hφ_lt : (torusThickInvPhi (torusBendNeck4D sgn (scaleV4D symCs (radShiftHalf4D z)))) 0 < 7 / 8 := by
      rw [hφ_eq]; simp only [rotAngle2D, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, sub_zero]
      have hcos_eq : Real.cos (sgn * φ) = Real.cos φ := by rcases hsgn with rfl | rfl <;> simp
      rw [hcos_eq, ← cos_bendPhi0]
      exact Real.strictAntiOn_cos ⟨bendPhi0_pos.le, by linarith [bendPhi0_lt_pi_div_three, Real.pi_pos]⟩
        ⟨by linarith [bendPhi0_pos], by linarith⟩ hφ_gt
    exact ⟨_, ⟨htor_sub_W htb.1, hneck_inv ha.1 ha.2.1 ha.2.2, hφ_lt, by linarith only [htb.2.2.1, symCs_le]⟩, rfl⟩
  have hWseam_disj_bout : Disjoint (S.torusMap j '' W_seam) (Set.range b_out.map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ ⟨q, hqb⟩
    rw [hb_out q] at hqb
    have hw_eq := htor_injW hw.1 (htor_sub_W (hq_out_tor q).1) hqb.symm
    linarith only [hw.2.2.1, hw_eq ▸ (hq_out_tor q).2]
  have hDisj_in_out : Disjoint (D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
    rw [Set.disjoint_left]
    rintro _ hy ⟨z, hz, rfl⟩
    have ha := hAnn_map hz.1 hz.2.1 hz.2.2
    exact Set.disjoint_left.mp hCA_disj (C_A.symBandOpen_subset_openInt (hDin_open hy)) (by
      rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _,
        torusBendNeck4D_mem_torus hsgn ha.1 ha.2.1 (ha.2.2.trans (symCs_le.trans (by norm_num))), rfl⟩))
  have hOut_disj_K : Disjoint (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) K := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hyK
    have ha := hAnn_map hz.1 hz.2.1 hz.2.2
    exact Set.disjoint_left.mp S.toThickened.disjoint_K (by
      rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _,
        torusBendNeck4D_mem_torus hsgn ha.1 ha.2.1 (ha.2.2.trans (symCs_le.trans (by norm_num))), rfl⟩)) hyK
  have hIn_disj_bout : Disjoint (D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (Set.range b_out.map) := by
    rw [Set.disjoint_left]
    rintro _ hy ⟨q, hqb⟩
    rw [hb_out q] at hqb
    exact Set.disjoint_left.mp hCA_disj (C_A.symBandOpen_subset_openInt (hDin_open hy)) (by
      rw [← hqb, S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, (hq_out_tor q).1, rfl⟩))
  obtain ⟨D, hD_range, hD_open⟩ := attachSmoothAnnulus4D D_in hUout_open hOut_sub hFout_cd hFout_bij
    hFout_inj hAgree_in hAgree_out hDisj_in_out hOut_disj_K hIn_disj_bout
    (hWseam_disj_bout.mono_left hOut_open_sub_Wseam) V_seam hVseam_open hVseam_bin
    (hVamb_K.mono_left inter_subset_left) (hWseam_disj_bout.mono_left inter_subset_right)
  refine ⟨D, ?_, ?_, ?_⟩
  · refine hD_range.trans ?_
    rintro y ((hyIn | ⟨z, hz, rfl⟩) | ⟨_, ⟨w, hw, rfl⟩⟩)
    · exact Or.inr (hDin_range hyIn)
    · have ha := hAnn_map hz.1 hz.2.1 hz.2.2
      exact Or.inl ⟨_, ⟨htor_sub_W (torusBendNeck4D_mem_torus hsgn ha.1 ha.2.1
        (ha.2.2.trans (symCs_le.trans (by norm_num)))), hneck_inv ha.1 ha.2.1 ha.2.2⟩, rfl⟩
    · exact Or.inl ⟨w, ⟨hw.1, hw.2.1⟩, rfl⟩
  · refine hD_range.trans ?_
    rintro y ((hyIn | ⟨z, hz, rfl⟩) | ⟨hV, _⟩)
    · exact Or.inl (Or.inr (hDin_range hyIn))
    · have ha := hAnn_map hz.1 hz.2.1 hz.2.2
      exact Or.inl (Or.inl ⟨_, torusBendNeck4D_mem_torus hsgn ha.1 ha.2.1
        (ha.2.2.trans (symCs_le.trans (by norm_num))), rfl⟩)
    · exact Or.inr hV
  · refine hD_open.trans ?_
    rintro y ((hyIn | hyOut) | ⟨_, hyW⟩)
    · exact Or.inr (hDin_open hyIn)
    · exact Or.inl (hOut_open_sub_Wseam hyOut)
    · exact Or.inl hyW

end TorusBendCapThin

/-! ## Part 3 — Arch + Ellipse Collar + Bottom Collar + Vertical Tube + Top Collar (`torusRoofCapB4D`) -/

section TorusRoofCapB

/-- `DiscAuto2D` wrapper for the horizontal reflection `flipV0_2D (u₀, u₁) = (-u₀, u₁)`. -/
def DiscAuto2D.flipV0 : DiscAuto2D where
  toFun := flipV0_2D
  invFun := flipV0_2D
  contDiffOn_toFun := contDiff_flipV0_2D.contDiffOn
  contDiffOn_invFun := contDiff_flipV0_2D.contDiffOn
  left_inv := fun u _ => flipV0_2D_invol u
  right_inv := fun z _ => flipV0_2D_invol z
  norm_le_one_iff := fun u _ => by rw [norm_flipV0_2D]
  norm_lt_one_iff := fun u _ => by rw [norm_flipV0_2D]
  inv_norm_le_one := fun z hz => by rwa [norm_flipV0_2D]
  preimage_ball := fun {c r} hr0 hcr => by
    refine ⟨flipV0_2D c, r, hr0, by rw [norm_flipV0_2D]; linarith, fun u _ => ?_⟩
    have hnorm : ‖flipV0_2D u - c‖ = ‖u - flipV0_2D c‖ := by
      have hEq : flipV0_2D (flipV0_2D u - c) = u - flipV0_2D c := by
        ext i; fin_cases i <;> simp [flipV0_2D] <;> ring
      rw [← hEq, norm_flipV0_2D]
    rw [hnorm]; exact ⟨Iff.rfl, Iff.rfl⟩

/-- Orthogonal linear map `orthEps2D ε (u₀, u₁) = (-ε u₁, -u₀)` matching `(1/16) • fderiv Ψ_top 0`. -/
def orthEps2D (ε : ℝ) (u : Euc2) : Euc2 :=
  WithLp.toLp 2 ![-(ε * u 1), -(u 0)]

/-- Inverse orthogonal linear map `orthEps2DInv ε (u₀, u₁) = (-u₁, -ε u₀)`. -/
def orthEps2DInv (ε : ℝ) (u : Euc2) : Euc2 :=
  WithLp.toLp 2 ![-(u 1), -(ε * u 0)]

lemma orthEps2D_leftInv {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (u : Euc2) :
    orthEps2DInv ε (orthEps2D ε u) = u := by
  ext i; fin_cases i
  · simp [orthEps2D, orthEps2DInv]
  · rcases hε with rfl | rfl <;> simp [orthEps2D, orthEps2DInv]

lemma orthEps2D_rightInv {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (u : Euc2) :
    orthEps2D ε (orthEps2DInv ε u) = u := by
  ext i; fin_cases i
  · rcases hε with rfl | rfl <;> simp [orthEps2D, orthEps2DInv]
  · simp [orthEps2D, orthEps2DInv]

lemma norm_orthEps2D {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (u : Euc2) :
    ‖orthEps2D ε u‖ = ‖u‖ := by
  have hsq : ‖orthEps2D ε u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [euc2_norm_sq_expand, euc2_norm_sq_expand]
    rcases hε with rfl | rfl <;> simp [orthEps2D] <;> ring
  nlinarith only [hsq, norm_nonneg (orthEps2D ε u), norm_nonneg u]

lemma norm_orthEps2DInv {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (u : Euc2) :
    ‖orthEps2DInv ε u‖ = ‖u‖ := by
  have hsq : ‖orthEps2DInv ε u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [euc2_norm_sq_expand, euc2_norm_sq_expand]
    rcases hε with rfl | rfl <;> simp [orthEps2DInv] <;> ring
  nlinarith only [hsq, norm_nonneg (orthEps2DInv ε u), norm_nonneg u]

def orthEps2DCLM (ε : ℝ) : Euc2 →L[ℝ] Euc2 :=
  ({ toFun := orthEps2D ε
     map_add' := fun a b => by ext i; fin_cases i <;> simp [orthEps2D] <;> ring
     map_smul' := fun s a => by ext i; fin_cases i <;> simp [orthEps2D] <;> ring } : Euc2 →ₗ[ℝ] Euc2).toContinuousLinearMap

def orthEps2DInvCLM (ε : ℝ) : Euc2 →L[ℝ] Euc2 :=
  ({ toFun := orthEps2DInv ε
     map_add' := fun a b => by ext i; fin_cases i <;> simp [orthEps2DInv] <;> ring
     map_smul' := fun s a => by ext i; fin_cases i <;> simp [orthEps2DInv] <;> ring } : Euc2 →ₗ[ℝ] Euc2).toContinuousLinearMap

lemma contDiff_orthEps2D (ε : ℝ) : ContDiff ℝ ∞ (orthEps2D ε) := (orthEps2DCLM ε).contDiff
lemma contDiff_orthEps2DInv (ε : ℝ) : ContDiff ℝ ∞ (orthEps2DInv ε) := (orthEps2DInvCLM ε).contDiff

/-- `DiscAuto2D` wrapper for the linear isometry `orthEps2D ε`. -/
def DiscAuto2D.orthEps {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : DiscAuto2D where
  toFun := orthEps2D ε
  invFun := orthEps2DInv ε
  contDiffOn_toFun := (contDiff_orthEps2D ε).contDiffOn
  contDiffOn_invFun := (contDiff_orthEps2DInv ε).contDiffOn
  left_inv := fun u _ => orthEps2D_leftInv hε u
  right_inv := fun z _ => orthEps2D_rightInv hε z
  norm_le_one_iff := fun u _ => by rw [norm_orthEps2D hε]
  norm_lt_one_iff := fun u _ => by rw [norm_orthEps2D hε]
  inv_norm_le_one := fun z hz => by rwa [norm_orthEps2DInv hε]
  preimage_ball := fun {c r} hr0 hcr => by
    refine ⟨orthEps2DInv ε c, r, hr0, by rw [norm_orthEps2DInv hε]; linarith, fun u _ => ?_⟩
    have hnorm : ‖orthEps2D ε u - c‖ = ‖u - orthEps2DInv ε c‖ := by
      have hEq : orthEps2DInv ε (orthEps2D ε u - c) = u - orthEps2DInv ε c := by
        change orthEps2DInvCLM ε (orthEps2D ε u - c) = _
        rw [map_sub]; exact congrArg (· - orthEps2DInv ε c) (orthEps2D_leftInv hε u)
      rw [← hEq, norm_orthEps2DInv hε]
    rw [hnorm]; exact ⟨Iff.rfl, Iff.rfl⟩

/-- Continuous arch-roof recovery map `archRoofY : Euc4 → Euc2`: recovers `y` identically on the
flat roof `{7/8 ≤ ‖y‖ ≤ 9/8}` of `archMap4D symCs` and stays strictly outside `closedBall (1, 0) (1/16)`
everywhere off the flat roof! -/
def archRoofY (w : Euc4) : Euc2 :=
  (1 + 8 * archHeight * Real.arcsin (-(torusThickInvTheta w 1))) • torusThickInvPhi w

lemma continuousOn_archRoofY :
    ContinuousOn archRoofY torusThickOpenDom := by
  have hθ1 : ContinuousOn (fun w => -(torusThickInvTheta w 1)) torusThickOpenDom :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn
      (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn).neg
  have hφ : ContinuousOn torusThickInvPhi torusThickOpenDom :=
    ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
  exact (continuousOn_const.add (continuousOn_const.mul (Real.continuous_arcsin.comp_continuousOn hθ1))).smul hφ

/-- Comprehensive push-off and roof-coordinate bounds for `archMap4D symCs` on `{1/2 ≤ ‖y‖ ≤ 3/2, ‖v‖ ≤ 1}`. -/
lemma archMap4D_sym_bounds {z : Euc4}
    (hr1 : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖) (hr2 : ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2)
    (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    let w := archMap4D symCs z
    w ∈ modelPuncturedTorus4D ∧
    w ∈ torusThickOpenDom ∧
    |(torusThickInvV w) 1| < 1 / 32 ∧
    (torusThickInvV w) 0 ≤ -(1 / 5 : ℝ) ∧
    ((|(torusThickInvTheta w) 1| ≤ 1 / 128 ∧ (torusThickInvTheta w) 0 ≤ 0) →
      -(5 / 8 : ℝ) < (torusThickInvV w) 0) ∧
    (7 / 8 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 9 / 8 →
      archRoofY w = (euc4ToEuc2Prod z).1) ∧
    ((‖(euc4ToEuc2Prod z).1‖ < 7 / 8 ∨ 9 / 8 < ‖(euc4ToEuc2Prod z).1‖) →
      1 / 16 < ‖archRoofY w - torusBaseE0‖) := by
  obtain ⟨hrv_lo, hrv_hi, hv_norm, hα_le, hv0_le, htor, hinv_v0⟩ :=
    archMap4D_geom_bounds symCs_pos symCs_le hr1 hr2 hv
  set y := (euc4ToEuc2Prod z).1
  set v := (euc4ToEuc2Prod z).2
  set t := ‖y‖ - 1 / 2
  set wScale := 2 * archDepth * symCs
  set ρ_B := wScale / archHeight
  set c₁ := archHeight / (2 * archDepth)
  set pF := archFrenet2D t (wScale * v 0)
  set r_v := 1 + (1 / (2 * archDepth)) * pF.1
  set α_θ := -(1 / 16 : ℝ) + (1 / (8 * archHeight)) * pF.2
  set v_arch := archV2D c₁ t r_v (-(ρ_B * v 1))
  have hD := archDepth_bounds
  have hH := archHeight_bounds
  have hD_pos : 0 < archDepth := by linarith only [hD.1]
  have hH_pos : 0 < archHeight := by linarith only [hH.1]
  have hwScale_pos : 0 < wScale := mul_pos (mul_pos (by norm_num) hD_pos) symCs_pos
  have hρB_pos : 0 < ρ_B := div_pos hwScale_pos hH_pos
  have hρB_le : ρ_B ≤ 3 / 64 := by
    dsimp [ρ_B, wScale]; rw [div_le_iff₀ hH_pos]; nlinarith only [hD.2, hH.1, symCs_pos, symCs_le]
  have hv0_abs : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv
  have hv1_abs : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv
  have hθ1 : ‖rotAngle2D α_θ torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
    nlinarith only [hsq, norm_nonneg torusAntiE0]
  have hy_pos : 0 < ‖y‖ := by linarith only [hr1]
  have hφ1 : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hy_pos, inv_mul_cancel₀ hy_pos.ne']
  have hinv := torusThickInv_leftInverse hθ1 hφ1 hv_norm
  have hinv_θ : torusThickInvTheta (archMap4D symCs z) = rotAngle2D α_θ torusAntiE0 := hinv.1
  have hinv_φ : torusThickInvPhi (archMap4D symCs z) = ‖y‖⁻¹ • y := hinv.2.1
  have hinv_v : torusThickInvV (archMap4D symCs z) = v_arch := hinv.2.2
  have hopen : archMap4D symCs z ∈ torusThickOpenDom := modelPuncturedTorus4D_subset_openDom htor
  -- 1. `|v_arch 1| < 1 / 32`
  have hv1_lt : |v_arch 1| < 1 / 32 := by
    set σ := archBlendSigma t
    have hσb := archBlendSigma_bounds t
    set θw := -(ρ_B * v 1) / 8
    have hθw_abs : |θw| ≤ 3 / 512 := by
      dsimp only [θw]; rw [abs_div, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hρB_pos]
      nlinarith only [hρB_pos, hρB_le, hv1_abs]
    have hsin : |Real.sin θw| ≤ 3 / 512 := Real.abs_sin_le_abs.trans hθw_abs
    have hc1_w : c₁ * -(ρ_B * v 1) = -(symCs * v 1) := by
      dsimp only [c₁, ρ_B, wScale]; field_simp [hD_pos.ne', hH_pos.ne']
    change |-((1 - σ) * r_v * Real.sin θw + σ * c₁ * -(ρ_B * v 1))| < 1 / 32
    rw [abs_neg, show σ * c₁ * -(ρ_B * v 1) = σ * (c₁ * -(ρ_B * v 1)) by ring, hc1_w]
    have ht1 : |(1 - σ) * r_v * Real.sin θw| ≤ 3 / 512 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hσb.2]), abs_of_pos (by linarith only [hrv_lo])]
      have h1 : (1 - σ) * r_v ≤ 1 := by nlinarith only [hσb.1, hσb.2, hrv_lo, hrv_hi]
      nlinarith only [h1, hsin, abs_nonneg (Real.sin θw), hσb.2, hrv_lo]
    have ht2 : |σ * -(symCs * v 1)| ≤ 1 / 64 := by
      rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hσb.1, abs_of_pos symCs_pos]
      have h1 : symCs * |v 1| ≤ 1 / 64 := by nlinarith only [symCs_pos, symCs_le, hv1_abs, abs_nonneg (v 1)]
      nlinarith only [h1, hσb.1, hσb.2, symCs_pos, abs_nonneg (v 1)]
    have htri := abs_add_le ((1 - σ) * r_v * Real.sin θw) (σ * -(symCs * v 1))
    linarith only [htri, ht1, ht2]
  -- 2. Auxiliary `pF.2` separation off the roof `[3/8, 5/8]`
  have hwScale_le : wScale ≤ 3 / 256 := by dsimp [wScale]; nlinarith only [hD.2, symCs_pos, symCs_le]
  have hp2_off : (t < 3 / 8 → pF.2 ≤ archHeight / 2 - 29 / 256) ∧
      (5 / 8 < t → archHeight / 2 + 29 / 256 ≤ pF.2) := by
    have hpert : |wScale * v 0 * Real.cos (archAngle t)| ≤ 3 / 256 := by
      rw [abs_mul, abs_mul, abs_of_pos hwScale_pos]
      have h1 : wScale * |v 0| ≤ 3 / 256 := by nlinarith only [hwScale_pos, hwScale_le, hv0_abs, abs_nonneg (v 0)]
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans h1
    constructor
    · intro hlt
      have hm : archS0 t ≤ archS0 (3 / 8) := archS0_mono hlt.le
      rw [archS0_linear_on_roof le_rfl (by norm_num)] at hm
      dsimp only [pF, archFrenet2D]; linarith only [hm, (abs_le.mp hpert).2]
    · intro hgt
      have hm : archS0 (5 / 8) ≤ archS0 t := archS0_mono hgt.le
      rw [archS0_linear_on_roof (by norm_num) le_rfl] at hm
      dsimp only [pF, archFrenet2D]; linarith only [hm, (abs_le.mp hpert).1]
  have hα_off : (t < 3 / 8 → α_θ ≤ -(29 / 2048 : ℝ)) ∧ (5 / 8 < t → 29 / 2048 ≤ α_θ) := by
    have h1 : -(1 / 16 : ℝ) + (1 / (8 * archHeight)) * (archHeight / 2) = 0 := by field_simp [hH_pos.ne']; ring
    have hdiv : (1 / 8 : ℝ) ≤ 1 / (8 * archHeight) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith only [hH.2]
    constructor
    · intro hlt
      have hle := hp2_off.1 hlt
      have hm : (1 / (8 * archHeight)) * (pF.2 - archHeight / 2) ≤ -(29 / 2048 : ℝ) := by
        nlinarith only [hle, hdiv]
      dsimp only [α_θ]
      have hrew : -(1 / 16 : ℝ) + 1 / (8 * archHeight) * pF.2 =
          (1 / (8 * archHeight)) * (pF.2 - archHeight / 2) := by field_simp [hH_pos.ne']; ring
      linarith only [hm, hrew]
    · intro hgt
      have hge := hp2_off.2 hgt
      have hm : (29 / 2048 : ℝ) ≤ (1 / (8 * archHeight)) * (pF.2 - archHeight / 2) := by
        nlinarith only [hge, hdiv]
      dsimp only [α_θ]
      have hrew : -(1 / 16 : ℝ) + 1 / (8 * archHeight) * pF.2 =
          (1 / (8 * archHeight)) * (pF.2 - archHeight / 2) := by field_simp [hH_pos.ne']; ring
      linarith only [hm, hrew]
  -- 3. Clause 4: `|θ 1| ≤ 1 / 128 → -(5/8) < v_arch 0`
  have hcl4 : |(rotAngle2D α_θ torusAntiE0) 1| ≤ 1 / 128 → -(5 / 8 : ℝ) < v_arch 0 := fun hθ1_le => by
    have hsin_le : |Real.sin α_θ| ≤ 1 / 128 := by
      simpa [rotAngle2D, torusAntiE0] using hθ1_le
    have hα_abs_lt : |α_θ| < 29 / 2048 := by
      by_contra hge; push Not at hge
      have hpi := Real.two_le_pi
      have hsin_abs : |Real.sin α_θ| = Real.sin |α_θ| := by
        rcases le_or_gt 0 α_θ with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith only [(abs_le.mp hα_le).2, hpi]))]
        · rw [abs_of_neg h, ← abs_neg (Real.sin α_θ), ← Real.sin_neg,
            abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [h]) (by linarith only [(abs_le.mp hα_le).1, hpi]))]
      have hle_sin : Real.sin (29 / 2048 : ℝ) ≤ Real.sin |α_θ| :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hpi]) (by linarith only [hα_le, hpi]) hge
      have hlb := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 29 / 2048)
      linarith only [hsin_le, hsin_abs, hle_sin, hlb]
    have ht_roof : 3 / 8 ≤ t ∧ t ≤ 5 / 8 := by
      constructor
      · by_contra hlt; push Not at hlt
        linarith only [hα_off.1 hlt, (abs_lt.mp hα_abs_lt).1]
      · by_contra hgt; push Not at hgt
        linarith only [hα_off.2 hgt, (abs_lt.mp hα_abs_lt).2]
    have hrv_eq : r_v = 1 / 2 + symCs * v 0 := by
      dsimp only [r_v, pF, archFrenet2D, wScale]
      rw [archR0_const_on_roof ht_roof.1 ht_roof.2, archAngle_eq_pi_div_two ht_roof.1 ht_roof.2,
        Real.sin_pi_div_two, mul_one]
      field_simp [hD_pos.ne']; ring
    have hrv_le : r_v ≤ 33 / 64 := by
      rw [hrv_eq]; nlinarith only [symCs_pos, symCs_le, (abs_le.mp hv0_abs).2]
    set σ := archBlendSigma t
    have hσb := archBlendSigma_bounds t
    set θw := -(ρ_B * v 1) / 8
    have hcos_le : Real.cos θw ≤ 1 := Real.cos_le_one θw
    have hcomb_le : (1 - σ) * Real.cos θw + σ ≤ 1 := by nlinarith only [hσb.1, hσb.2, hcos_le]
    change -(5 / 8 : ℝ) < -r_v * ((1 - σ) * Real.cos θw + σ)
    nlinarith only [hrv_lo, hrv_le, hcomb_le]
  -- 4. `archRoofY` formulas on and off `[7/8, 9/8]`
  have harcsin_eq : Real.arcsin (-(torusThickInvTheta (archMap4D symCs z) 1)) = α_θ := by
    rw [hinv_θ]
    simp only [rotAngle2D, torusAntiE0, Matrix.cons_val_one, Matrix.cons_val_zero, mul_neg, mul_one, mul_zero,
      add_zero, neg_neg]
    have hpi := Real.two_le_pi
    exact Real.arcsin_sin (by linarith only [(abs_le.mp hα_le).1, hpi]) (by linarith only [(abs_le.mp hα_le).2, hpi])
  have hroof_eq : 7 / 8 ≤ ‖y‖ → ‖y‖ ≤ 9 / 8 → archRoofY (archMap4D symCs z) = y := fun h1 h2 => by
    unfold archRoofY; rw [harcsin_eq, hinv_φ]
    have ht1 : 3 / 8 ≤ t := by dsimp [t]; linarith only [h1]
    have ht2 : t ≤ 5 / 8 := by dsimp [t]; linarith only [h2]
    have hα_eq : α_θ = (‖y‖ - 1) / (8 * archHeight) := by
      dsimp only [α_θ, pF, archFrenet2D, t]
      rw [archAngle_eq_pi_div_two ht1 ht2, Real.cos_pi_div_two, mul_zero, add_zero,
        archS0_linear_on_roof ht1 ht2]
      field_simp [hH_pos.ne']; ring
    rw [hα_eq, show 1 + 8 * archHeight * ((‖y‖ - 1) / (8 * archHeight)) = ‖y‖ by field_simp [hH_pos.ne']; ring,
      smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul]
  have hroof_off : (‖y‖ < 7 / 8 ∨ 9 / 8 < ‖y‖) → 1 / 16 < ‖archRoofY (archMap4D symCs z) - torusBaseE0‖ := fun hoff => by
    unfold archRoofY; rw [harcsin_eq, hinv_φ]
    have hcoeff_pos : 0 < 1 + 8 * archHeight * α_θ := by
      nlinarith only [(abs_le.mp hα_le).1, hH.1, hH.2]
    have hnorm_y : ‖(1 + 8 * archHeight * α_θ) • (‖y‖⁻¹ • y)‖ = 1 + 8 * archHeight * α_θ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcoeff_pos, hφ1, mul_one]
    have hprod_eq : 8 * archHeight * α_θ = pF.2 - archHeight / 2 := by
      dsimp only [α_θ]; field_simp [hH_pos.ne']; ring
    rcases hoff with hlt | hgt
    · have hp := hp2_off.1 (by dsimp [t]; linarith only [hlt])
      have htri := norm_sub_norm_le torusBaseE0 ((1 + 8 * archHeight * α_θ) • (‖y‖⁻¹ • y))
      rw [norm_torusBaseE0, hnorm_y, norm_sub_rev] at htri
      linarith only [htri, hprod_eq, hp]
    · have hp := hp2_off.2 (by dsimp [t]; linarith only [hgt])
      have htri := norm_sub_norm_le ((1 + 8 * archHeight * α_θ) • (‖y‖⁻¹ • y)) torusBaseE0
      rw [norm_torusBaseE0, hnorm_y] at htri
      linarith only [htri, hprod_eq, hp]
  exact ⟨htor, hopen, by rw [hinv_v]; exact hv1_lt, hinv_v0,
    fun h => by rw [hinv_v]; exact hcl4 (by rw [← hinv_θ]; exact h.1), hroof_eq, hroof_off⟩

/-- On the entire arch annulus `{1/2 ≤ ‖y‖ ≤ 3/2, ‖v‖ ≤ 1}`, `(torusThickInvTheta (archMap4D symCs z)) 0 < -1/2`. -/
lemma archMap4D_theta0_lt {z : Euc4}
    (hr1 : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖) (hr2 : ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2)
    (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    (torusThickInvTheta (archMap4D symCs z)) 0 < -(1 / 2 : ℝ) := by
  obtain ⟨_, _, hv_norm, hα_le, _, _, _⟩ := archMap4D_geom_bounds symCs_pos symCs_le hr1 hr2 hv
  set y := (euc4ToEuc2Prod z).1
  set v := (euc4ToEuc2Prod z).2
  set t := ‖y‖ - 1 / 2
  set wScale := 2 * archDepth * symCs
  set pF := archFrenet2D t (wScale * v 0)
  set α_θ := -(1 / 16 : ℝ) + (1 / (8 * archHeight)) * pF.2
  have hθ1 : ‖rotAngle2D α_θ torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
    nlinarith only [hsq, norm_nonneg torusAntiE0]
  have hy_pos : 0 < ‖y‖ := by linarith only [hr1]
  have hφ1 : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hy_pos, inv_mul_cancel₀ hy_pos.ne']
  have hinv := torusThickInv_leftInverse hθ1 hφ1 hv_norm
  have hinv_θ : torusThickInvTheta (archMap4D symCs z) = rotAngle2D α_θ torusAntiE0 := hinv.1
  rw [hinv_θ]
  simp only [rotAngle2D, torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero]
  have hcos := Real.one_sub_sq_div_two_le_cos (x := α_θ)
  have hα2 : α_θ ^ 2 ≤ (3 / 32 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith only [hα_le, abs_nonneg α_θ]
  linarith only [hcos, hα2]

/-- Convenience criterion: any `archMap4D symCs z` with `1/32 < ‖archRoofY (archMap4D symCs z) - torusBaseE0‖`
satisfies `SymTorusInvariant R_tube` for every `R_tube ≤ 1 / 1024`. -/
lemma archMap4D_symTorusInvariant_of_roof_gt {R_tube : ℝ} (hR_le : R_tube ≤ 1 / 1024)
    {z : Euc4} (hr1 : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖) (hr2 : ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2)
    (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1)
    (hgt : 1 / 32 < ‖archRoofY (archMap4D symCs z) - torusBaseE0‖) :
    SymTorusInvariant R_tube (archMap4D symCs z) := by
  obtain ⟨_, hopen, hv1, hv0, hcl4, _, _⟩ := archMap4D_sym_bounds hr1 hr2 hv
  refine ⟨hopen, fun _ => hv1, ?_, fun h => hcl4 ⟨h.2.1, h.2.2⟩,
    fun _ => by linarith only [hv0], fun h => by linarith only [hv0, h.2.2]⟩
  rintro ⟨q, ⟨hq1, hq2⟩, hEq⟩
  have hα_abs : |(euc4ToEuc2Prod q).1 0| ≤ R_tube / 3 := by
    have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hq1
  have hβ_abs : |(euc4ToEuc2Prod q).1 1| ≤ R_tube / 3 := by
    have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hq1
  have hθ1 : ‖rotAngle2D ((euc4ToEuc2Prod q).1 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
    nlinarith only [hsq, norm_nonneg torusAntiE0]
  have hφ1 : ‖rotAngle2D ((euc4ToEuc2Prod q).1 1) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have hinv := torusThickInv_leftInverse hθ1 hφ1 hq2
  have hroof_q : archRoofY (torusLocalChart4D q) =
      (1 + 8 * archHeight * (euc4ToEuc2Prod q).1 0) • rotAngle2D ((euc4ToEuc2Prod q).1 1) torusBaseE0 := by
    unfold archRoofY torusLocalChart4D
    rw [hinv.1, hinv.2.1]
    simp only [rotAngle2D, torusAntiE0, Matrix.cons_val_one, Matrix.cons_val_zero, mul_neg, mul_one, mul_zero,
      add_zero, neg_neg]
    have hpi := Real.two_le_pi
    rw [Real.arcsin_sin (by linarith only [(abs_le.mp hα_abs).1, hR_le, hpi])
      (by linarith only [(abs_le.mp hα_abs).2, hR_le, hpi])]
  have hdist_q : ‖archRoofY (torusLocalChart4D q) - torusBaseE0‖ ≤ 1 / 32 := by
    rw [hroof_q]
    set α := (euc4ToEuc2Prod q).1 0
    set β := (euc4ToEuc2Prod q).1 1
    have hsplit : (1 + 8 * archHeight * α) • rotAngle2D β torusBaseE0 - torusBaseE0 =
        (8 * archHeight * α) • rotAngle2D β torusBaseE0 + (rotAngle2D β torusBaseE0 - torusBaseE0) := by
      rw [add_smul, one_smul]; abel
    rw [hsplit]
    have ht1 : ‖(8 * archHeight * α) • rotAngle2D β torusBaseE0‖ ≤ 8 * (R_tube / 3) := by
      rw [norm_smul, hφ1, mul_one, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num),
        abs_of_pos (by linarith only [archHeight_bounds.1])]
      nlinarith only [archHeight_bounds.1, archHeight_bounds.2, hα_abs, abs_nonneg α]
    have ht2 : ‖rotAngle2D β torusBaseE0 - torusBaseE0‖ ≤ R_tube / 3 := by
      have hsq : ‖rotAngle2D β torusBaseE0 - torusBaseE0‖ ^ 2 ≤ (R_tube / 3) ^ 2 := by
        rw [euc2_norm_sq_expand]
        simp only [PiLp.sub_apply, rotAngle2D, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_one, mul_zero, sub_zero, add_zero]
        have hcs := Real.cos_sq_add_sin_sq β
        have hcos := Real.one_sub_sq_div_two_le_cos (x := β)
        have hβ2 : β ^ 2 ≤ (R_tube / 3) ^ 2 := by rw [← sq_abs]; nlinarith only [hβ_abs, abs_nonneg β]
        nlinarith only [hcs, hcos, hβ2]
      nlinarith only [hsq, norm_nonneg (rotAngle2D β torusBaseE0 - torusBaseE0), hR_le, abs_nonneg β, hβ_abs]
    have htri := norm_add_le ((8 * archHeight * α) • rotAngle2D β torusBaseE0) (rotAngle2D β torusBaseE0 - torusBaseE0)
    linarith only [htri, ht1, ht2, hR_le]
  rw [← hEq] at hgt
  linarith only [hgt, hdist_q]

set_option maxHeartbeats 600000 in
/-- **Step 3.1 (`archCapCore4D`)**: Glues the two thinned `basisB` parallel sub-caps `C_B^-` and `C_B^+`
into the 2-punctured flat-top arch `archMap4D symCs` via `glueCapsIntoPuncturedBase4D` (`m = 2`),
matching `S.torusMap j (archMap4D symCs (torusBaseE0 + (1/32) • u, v))` on its outer boundary! -/
theorem archCapCore4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus)
    (W_tor : Set Euc4) (hWtor_open : IsOpen W_tor)
    (htor_sub_W : modelPuncturedTorus4D ⊆ W_tor)
    (hW_sub_dom : W_tor ⊆ S.torusOpenDom j)
    (htor_injW : Set.InjOn (S.torusMap j) W_tor)
    (C_B : SmoothCap4D (S.toThickened.basisB j))
    (hCB_disj : Disjoint (C_B.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    {R_tube : ℝ} (hR0 : 0 < R_tube) (hR_le : R_tube ≤ 1 / 1024)
    (b_arch : FramedDiskBoundary M K)
    (hb_arch : ∀ p : attachingRegion,
      b_arch.map p = S.torusMap j (archMap4D symCs (euc2ProdToEuc4 (torusBaseE0 + (1 / 32 : ℝ) • p.1.1.1, p.1.2.1))))
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_basisB : Set.range (S.toThickened.basisB j).map ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K) :
    ∃ D : SmoothCap4D b_arch,
      Set.range D.disc.framing ⊆
        (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w})) ∪
          C_B.symBand ∧
      Set.range D.disc.framing ⊆
        (S.torusMap j '' modelPuncturedTorus4D) ∪ C_B.symBand ∪ V_amb ∧
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧
          (torusThickInvV w) 0 < -(1 / 6 : ℝ) ∧ (torusThickInvTheta w) 0 < -(1 / 2 : ℝ) ∧
          1 / 32 < ‖archRoofY w - torusBaseE0‖})) ∪
        C_B.symBandOpen := by
  classical
  -- Puncture centers and radii for `h_arch u = -(mobiusPants2D (8 • flipV0_2D u))`!
  let c : Fin 2 → Euc2 := ![-(1 / 8 : ℝ) • pantsHoleNeg, -(1 / 8 : ℝ) • pantsHolePos32]
  let r : Fin 2 → ℝ := ![1 / 48, 3 / 80]
  have hr0 : ∀ k : Fin 2, 0 < r k := fun k => by fin_cases k <;> norm_num [r]
  have hc_norm0 : ‖c 0‖ = 1 / 24 := by
    have hsq : ‖c 0‖ ^ 2 = (1 / 24 : ℝ) ^ 2 := by
      rw [euc2_norm_sq_expand]; simp [c, pantsHoleNeg]; norm_num
    nlinarith only [hsq, norm_nonneg (c 0)]
  have hc_norm1 : ‖c 1‖ = 1 / 40 := by
    have hsq : ‖c 1‖ ^ 2 = (1 / 40 : ℝ) ^ 2 := by
      rw [euc2_norm_sq_expand]; simp [c, pantsHolePos32]; norm_num
    nlinarith only [hsq, norm_nonneg (c 1)]
  have hc_in : ∀ k : Fin 2, ‖c k‖ + r k < 1 := fun k => by
    fin_cases k
    · dsimp [r]; linarith only [hc_norm0]
    · dsimp [r]; linarith only [hc_norm1]
  have hc_sep : ‖c 0 - c 1‖ = 1 / 15 := by
    have hsq : ‖c 0 - c 1‖ ^ 2 = (1 / 15 : ℝ) ^ 2 := by
      rw [euc2_norm_sq_expand]; simp [c, pantsHoleNeg, pantsHolePos32]; norm_num
    nlinarith only [hsq, norm_nonneg (c 0 - c 1)]
  have hc_disj : Pairwise fun k₁ k₂ : Fin 2 => r k₁ + r k₂ < ‖c k₁ - c k₂‖ := fun k₁ k₂ hne => by
    fin_cases k₁ <;> fin_cases k₂
    · exact absurd rfl hne
    · dsimp [r]; linarith only [hc_sep]
    · dsimp [r]; rw [norm_sub_rev]; linarith only [hc_sep]
    · exact absurd rfl hne
  let hArch2D : Euc2 → Euc2 := fun u => -(mobiusPants2D ((8 : ℝ) • flipV0_2D u))
  let hArch4D : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (hArch2D (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let F_base : Euc4 → M := fun z => S.torusMap j (archMap4D symCs (hArch4D z))
  -- Exact Möbius norm-transfer lemma for `w = 8 • flipV0_2D u`!
  have h8flip : ∀ u : Euc2,
      (8 : ℝ) • flipV0_2D u - pantsHoleNeg = (8 : ℝ) • flipV0_2D (u - c 0) ∧
      (8 : ℝ) • flipV0_2D u - pantsHolePos32 = (8 : ℝ) • flipV0_2D (u - c 1) := fun u => by
    constructor <;> (ext i; fin_cases i <;> simp [flipV0_2D, c, pantsHoleNeg, pantsHolePos32] <;> ring)
  have h8norm : ∀ u : Euc2,
      ‖(8 : ℝ) • flipV0_2D u - pantsHoleNeg‖ = 8 * ‖u - c 0‖ ∧
      ‖(8 : ℝ) • flipV0_2D u - pantsHolePos32‖ = 8 * ‖u - c 1‖ := fun u => by
    constructor
    · rw [(h8flip u).1, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_flipV0_2D]
    · rw [(h8flip u).2, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_flipV0_2D]
  have hhArch_props : ∀ {u : Euc2}, r 0 ≤ ‖u - c 0‖ → r 1 ≤ ‖u - c 1‖ → ‖u‖ ≤ 1 →
      u ≠ 0 ∧ 1 / 2 ≤ ‖hArch2D u‖ ∧ ‖hArch2D u‖ ≤ 3 / 2 ∧
      ‖hArch2D u - torusBaseE0‖ = 1 / (32 * ‖u‖) := fun {u} h0 h1 hu1 => by
    have h0' : 1 / 6 ≤ ‖(8 : ℝ) • flipV0_2D u - pantsHoleNeg‖ := by
      rw [(h8norm u).1]; dsimp [r] at h0; linarith only [h0]
    have h1' : 3 / 10 ≤ ‖(8 : ℝ) • flipV0_2D u - pantsHolePos32‖ := by
      rw [(h8norm u).2]; dsimp [r] at h1; linarith only [h1]
    have hw_ne : (8 : ℝ) • flipV0_2D u ≠ 0 :=
      mobiusPants2D_ne_zero_of_outside_pos32 (by linarith only [h1'])
    have hu_ne : u ≠ 0 := fun h => hw_ne (by rw [h]; simp [flipV0_2D])
    have hlo : 1 / 2 ≤ ‖hArch2D u‖ := by
      dsimp only [hArch2D]; rw [norm_neg]
      exact (mobiusPants2D_norm_ge_half_iff hw_ne).mpr h0'
    have hhi : ‖hArch2D u‖ ≤ 3 / 2 := by
      dsimp only [hArch2D]; rw [norm_neg]
      exact (mobiusPants2D_norm_le_three_halves_iff hw_ne).mpr h1'
    have hdist : ‖hArch2D u - torusBaseE0‖ = 1 / (32 * ‖u‖) := by
      have hsub : hArch2D u - torusBaseE0 = -(mobiusPants2D ((8 : ℝ) • flipV0_2D u) - torusAntiE0) := by
        dsimp only [hArch2D]; ext i; fin_cases i <;> simp [torusBaseE0, torusAntiE0] <;> ring
      rw [hsub, norm_neg, mobiusPants2D_dist_anti hw_ne, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num), norm_flipV0_2D]
      ring
    exact ⟨hu_ne, hlo, hhi, hdist⟩
  -- Open domain `U_base` of `F_base`!
  let U_base : Set Euc4 :=
    {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} ∩
      hArch4D ⁻¹' (archOpenDom ∩ {q : Euc4 | 1 / 2 - 1 / 32 < ‖(euc4ToEuc2Prod q).1‖ ∧
        ‖(euc4ToEuc2Prod q).1‖ < 3 / 2 + 1 / 32 ∧ ‖(euc4ToEuc2Prod q).2‖ < 1 + 1 / 8} ∩
        archMap4D symCs ⁻¹' (S.torusOpenDom j))
  -- Actually keep `U_base` clean so `archMap4D_bijective_fderiv` applies on an open neighborhood of `P_arch`!
  -- Wait: `archMap4D_bijective_fderiv` requires `1/2 ≤ ‖y‖ ≤ 3/2, ‖v‖ ≤ 1`! So we intersect with an open nhd
  -- where `fderiv` is bijective by `isOpen_bijective_fderiv`? YES! Look how easy that is:
  -- Let's use `ContinuousOn` of `fderiv` on `archOpenDom` (via `isOpen_setOf_bijective_fderiv` or `isOpen_of_contDiffOn`)!
  let K_arch : Set StandardHandle := {p : StandardHandle | ∀ k : Fin 2, r k ≤ ‖(p.1 : Euc2) - c k‖}
  have hflip0 : flipV0_2D (0 : Euc2) = 0 := by ext i; fin_cases i <;> simp [flipV0_2D]
  have hArch2D_cd : ContDiffOn ℝ ∞ hArch2D {u : Euc2 | u ≠ 0} :=
    (contDiffOn_mobiusPants2D.comp ((contDiff_flipV0_2D.const_smul (8 : ℝ)).contDiffOn) fun u hu => by
      change (8 : ℝ) • flipV0_2D u ≠ 0
      exact smul_ne_zero (by norm_num) fun h => hu (by rw [← flipV0_2D_invol u, h]; exact hflip0)).neg
  have hArch2D_bij : ∀ u : Euc2, u ≠ 0 → Function.Bijective (fderiv ℝ hArch2D u) := fun u hu => by
    let g1 : Euc2 → Euc2 := fun x => (8 : ℝ) • flipV0_2D x
    have hg1_ne : g1 u ≠ 0 := smul_ne_zero (by norm_num) fun h => hu (by rw [← flipV0_2D_invol u, h]; exact hflip0)
    have h1 : DifferentiableAt ℝ (fun y : Euc2 => -y) (mobiusPants2D (g1 u)) := differentiableAt_id.neg
    have h2 : DifferentiableAt ℝ mobiusPants2D (g1 u) :=
      (contDiffOn_mobiusPants2D.contDiffAt (isOpen_ne.mem_nhds hg1_ne)).differentiableAt (by simp)
    have h3 : DifferentiableAt ℝ g1 u := (contDiff_flipV0_2D.const_smul (8 : ℝ)).differentiable (by simp) u
    change Function.Bijective (fderiv ℝ (((fun y : Euc2 => -y) ∘ mobiusPants2D) ∘ g1) u)
    rw [fderiv_comp u (h1.comp _ h2) h3, fderiv_comp (g1 u) h1 h2]
    have hneg_bij : Function.Bijective (fderiv ℝ (fun y : Euc2 => -y) (mobiusPants2D (g1 u))) := by
      have hfd : fderiv ℝ (fun y : Euc2 => -y) (mobiusPants2D (g1 u)) = -ContinuousLinearMap.id ℝ Euc2 :=
        (hasFDerivAt_id _).neg.fderiv
      rw [hfd]
      exact ⟨fun a b hab => neg_injective hab, fun y => ⟨-y, neg_neg y⟩⟩
    have hg1_bij : Function.Bijective (fderiv ℝ g1 u) := by
      let L0 : Euc2 →ₗ[ℝ] Euc2 :=
        { toFun := flipV0_2D
          map_add' := fun a b => by ext i; fin_cases i <;> simp [flipV0_2D] <;> ring
          map_smul' := fun s a => by ext i; fin_cases i <;> simp [flipV0_2D] <;> ring }
      let L : Euc2 →L[ℝ] Euc2 := (8 : ℝ) • L0.toContinuousLinearMap
      have hEq : g1 = L := funext fun x => by ext i; fin_cases i <;> simp [g1, L, L0, flipV0_2D]
      rw [hEq, L.hasFDerivAt.fderiv]
      refine ⟨fun a b hab => ?_, fun y => ⟨(1 / 8 : ℝ) • flipV0_2D y, ?_⟩⟩
      · have h' := congrArg (fun x : Euc2 => (1 / 8 : ℝ) • flipV0_2D x) hab
        change (1 / 8 : ℝ) • flipV0_2D ((8 : ℝ) • flipV0_2D a) = (1 / 8 : ℝ) • flipV0_2D ((8 : ℝ) • flipV0_2D b) at h'
        have hfl : ∀ x : Euc2, (1 / 8 : ℝ) • flipV0_2D ((8 : ℝ) • flipV0_2D x) = x := fun x => by
          ext i; fin_cases i <;> simp [flipV0_2D] <;> ring
        rwa [hfl, hfl] at h'
      · ext i; fin_cases i <;> simp [L, L0, flipV0_2D] <;> ring
    exact (hneg_bij.comp (mobiusPants2D_bijective_fderiv hg1_ne)).comp hg1_bij
  have hArch4D_cd : ContDiffOn ℝ ∞ hArch4D {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} :=
    euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
      ((hArch2D_cd.comp euc4FstCLM.contDiff.contDiffOn fun _ hz => hz).prodMk euc4SndCLM.contDiff.contDiffOn)
  have hArch4D_bij : ∀ z : Euc4, (euc4ToEuc2Prod z).1 ≠ 0 → Function.Bijective (fderiv ℝ hArch4D z) := fun z hz => by
    have hcd2 := hArch2D_cd.contDiffAt (isOpen_ne.mem_nhds hz)
    have hfst : HasFDerivAt (fun x : Euc4 => hArch2D (euc4FstCLM x))
        ((fderiv ℝ hArch2D (euc4ToEuc2Prod z).1).comp euc4FstCLM) z :=
      HasFDerivAt.comp (g := hArch2D) (f := euc4FstCLM) z
        ((hcd2.differentiableAt (by simp)).hasFDerivAt) euc4FstCLM.hasFDerivAt
    have hfd : HasFDerivAt hArch4D
        (euc2ProdToEuc4CLM.comp (((fderiv ℝ hArch2D (euc4ToEuc2Prod z).1).comp euc4FstCLM).prod euc4SndCLM)) z :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp z (hfst.prodMk euc4SndCLM.hasFDerivAt)
    rw [hfd.fderiv]
    suffices hinj : Function.Injective (euc2ProdToEuc4CLM.comp
        (((fderiv ℝ hArch2D (euc4ToEuc2Prod z).1).comp euc4FstCLM).prod euc4SndCLM)) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    intro a b hab
    have h1 := congrArg euc4ToEuc2Prod hab
    change euc4ToEuc2Prod (euc2ProdToEuc4 ((fderiv ℝ hArch2D (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod a).1, (euc4ToEuc2Prod a).2)) =
      euc4ToEuc2Prod (euc2ProdToEuc4 ((fderiv ℝ hArch2D (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod b).1, (euc4ToEuc2Prod b).2)) at h1
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
    have hf := (hArch2D_bij _ hz).1 (Prod.mk.inj h1).1
    have hs := (Prod.mk.inj h1).2
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod a, ← euc2ProdToEuc4_euc4ToEuc2Prod b]
    exact congrArg euc2ProdToEuc4 (Prod.ext hf hs)
  -- Open neighborhood `U_arch_imm ⊆ archOpenDom` where `fderiv ℝ (archMap4D symCs)` is bijective!
  let U_arch_imm : Set Euc4 :=
    archOpenDom ∩ {q : Euc4 | Function.Bijective (fderiv ℝ (archMap4D symCs) q)} ∩
      archMap4D symCs ⁻¹' (S.torusOpenDom j)
  have hUarch_open : IsOpen U_arch_imm := by
    have hbij_open : IsOpen (archOpenDom ∩ {q : Euc4 | Function.Bijective (fderiv ℝ (archMap4D symCs) q)}) := by
      rw [isOpen_iff_mem_nhds]; rintro q ⟨hqU, hqbij⟩
      let L : Euc4 →L[ℝ] Euc4 := fderiv ℝ (archMap4D symCs) q
      let eL : Euc4 ≃L[ℝ] Euc4 := (LinearEquiv.ofBijective L.toLinearMap hqbij).toContinuousLinearEquiv
      let rL : ℝ := (‖(eL.symm : Euc4 →L[ℝ] Euc4)‖ + 1)⁻¹
      have hrL_pos : 0 < rL := by positivity
      have hcont : ContinuousAt (fderiv ℝ (archMap4D symCs)) q :=
        ((contDiffOn_archMap4D symCs).continuousOn_fderiv_of_isOpen isOpen_archOpenDom (by simp)).continuousAt
          (isOpen_archOpenDom.mem_nhds hqU)
      filter_upwards [isOpen_archOpenDom.mem_nhds hqU, hcont.preimage_mem_nhds (Metric.ball_mem_nhds L hrL_pos)] with x hxU hxB
      refine ⟨hxU, ?_⟩
      suffices hinj : Function.Injective (fderiv ℝ (archMap4D symCs) x) from
        ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      rw [injective_iff_map_eq_zero]; intro v hv
      have hdist : ‖fderiv ℝ (archMap4D symCs) x - L‖ < rL := by simpa [Metric.mem_ball, dist_eq_norm] using hxB
      have hlv : rL * ‖v‖ ≤ ‖L v‖ := by
        have h1 : ‖v‖ = ‖eL.symm (L v)‖ := by change ‖v‖ = ‖eL.symm (eL v)‖; rw [eL.symm_apply_apply]
        have h2 : ‖eL.symm (L v)‖ ≤ ‖(eL.symm : Euc4 →L[ℝ] Euc4)‖ * ‖L v‖ := (eL.symm : Euc4 →L[ℝ] Euc4).le_opNorm (L v)
        have h3 : ‖v‖ ≤ (‖(eL.symm : Euc4 →L[ℝ] Euc4)‖ + 1) * ‖L v‖ := by nlinarith only [h1, h2, norm_nonneg (L v)]
        dsimp only [rL]; rw [inv_mul_le_iff₀ (by positivity)]; linarith only [h3]
      have hsub : ‖L v‖ = ‖(fderiv ℝ (archMap4D symCs) x - L) v‖ := by
        simp only [ContinuousLinearMap.sub_apply, hv, zero_sub, norm_neg]
      have hup : ‖(fderiv ℝ (archMap4D symCs) x - L) v‖ ≤ ‖fderiv ℝ (archMap4D symCs) x - L‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ v
      have hv0 : ‖v‖ = 0 := by nlinarith only [hlv, hsub, hup, hdist, norm_nonneg v]
      exact norm_eq_zero.mp hv0
    have h2 := ((contDiffOn_archMap4D symCs).continuousOn).isOpen_inter_preimage isOpen_archOpenDom (S.isOpen_torusOpenDom j)
    have hEq : U_arch_imm = (archOpenDom ∩ {q : Euc4 | Function.Bijective (fderiv ℝ (archMap4D symCs) q)}) ∩
        (archOpenDom ∩ archMap4D symCs ⁻¹' (S.torusOpenDom j)) := by
      ext q; simp only [U_arch_imm, mem_inter_iff, mem_setOf_eq, mem_preimage]; tauto
    rw [hEq]; exact hbij_open.inter h2
  let U_M : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} ∩ hArch4D ⁻¹' U_arch_imm
  have hUM_open : IsOpen U_M :=
    hArch4D_cd.continuousOn.isOpen_inter_preimage (isOpen_ne.preimage euc4FstCLM.continuous) hUarch_open
  have hFM_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_base U_M := by
    have h1 : ContDiffOn ℝ ∞ (archMap4D symCs ∘ hArch4D) U_M :=
      (contDiffOn_archMap4D symCs).comp (hArch4D_cd.mono inter_subset_left) fun _ hz => hz.2.1.1
    exact (S.contMDiffOn_torusMap j).comp h1.contMDiffOn fun _ hz => hz.2.2
  have hFM_bij : ∀ z ∈ U_M, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_base z) ∘ F_base) z) := fun z hz => by
    have hd1 : DifferentiableAt ℝ hArch4D z :=
      (hArch4D_cd.contDiffAt ((isOpen_ne.preimage euc4FstCLM.continuous).mem_nhds hz.1)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (archMap4D symCs) (hArch4D z) :=
      ((contDiffOn_archMap4D symCs).contDiffAt (isOpen_archOpenDom.mem_nhds hz.2.1.1)).differentiableAt (by simp)
    have hd3 : DifferentiableAt ℝ (chartAt Euc4 (F_base z) ∘ S.torusMap j) (archMap4D symCs (hArch4D z)) := by
      have hcd := (S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds hz.2.2)
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_base z)) (F_base z) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (hch.comp (archMap4D symCs (hArch4D z)) hcd)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ (((chartAt Euc4 (F_base z) ∘ S.torusMap j) ∘ archMap4D symCs) ∘ hArch4D) z)
    rw [fderiv_comp z (hd3.comp _ hd2) hd1, fderiv_comp (hArch4D z) hd3 hd2]
    exact ((S.bij_fderiv_torusMap j _ hz.2.2).comp hz.2.1.2).comp (hArch4D_bij z hz.1)
  have hKarch_map : ∀ z ∈ handleToEuc4 '' K_arch,
      (euc4ToEuc2Prod z).1 ≠ 0 ∧
      1 / 2 ≤ ‖(euc4ToEuc2Prod (hArch4D z)).1‖ ∧
      ‖(euc4ToEuc2Prod (hArch4D z)).1‖ ≤ 3 / 2 ∧
      ‖(euc4ToEuc2Prod (hArch4D z)).2‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod (hArch4D z)).1 - torusBaseE0‖ = 1 / (32 * ‖(euc4ToEuc2Prod z).1‖) := by
    rintro _ ⟨p, hp, rfl⟩
    have hu1 : ‖(p.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    have hv1 : ‖(p.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
    have hpr := hhArch_props (hp 0) (hp 1) hu1
    have h1 : (euc4ToEuc2Prod (handleToEuc4 p)).1 = p.1.1 := by unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h2 : (euc4ToEuc2Prod (handleToEuc4 p)).2 = p.2.1 := by unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h3 : (euc4ToEuc2Prod (hArch4D (handleToEuc4 p))).1 = hArch2D p.1.1 := by
      dsimp only [hArch4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, h1]
    have h4 : (euc4ToEuc2Prod (hArch4D (handleToEuc4 p))).2 = p.2.1 := by
      dsimp only [hArch4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, h2]
    rw [h1, h3, h4]; exact ⟨hpr.1, hpr.2.1, hpr.2.2.1, hv1, hpr.2.2.2⟩
  have hFM_dom : handleToEuc4 '' K_arch ⊆ U_M := fun z hz => by
    have hm := hKarch_map z hz
    have htb := archMap4D_sym_bounds hm.2.1 hm.2.2.1 hm.2.2.2.1
    exact ⟨hm.1, ⟨⟨by linarith only [hm.2.1], by linarith only [hm.2.2.1], by linarith only [hm.2.2.2.1]⟩,
      archMap4D_bijective_fderiv symCs_pos symCs_le symCs_arch_width hm.2.1 hm.2.2.1 hm.2.2.2.1⟩,
      S.torus_subset_dom j htb.1⟩
  have hFM_inj : Set.InjOn F_base (handleToEuc4 '' K_arch) := fun z₁ hz₁ z₂ hz₂ hEq => by
    have m1 := hKarch_map z₁ hz₁; have m2 := hKarch_map z₂ hz₂
    have htor := htor_injW (htor_sub_W (archMap4D_sym_bounds m1.2.1 m1.2.2.1 m1.2.2.2.1).1)
      (htor_sub_W (archMap4D_sym_bounds m2.2.1 m2.2.2.1 m2.2.2.2.1).1) hEq
    have harch := archMap4D_injOn symCs_pos symCs_le symCs_arch_width
      ⟨m1.2.1, m1.2.2.1, m1.2.2.2.1⟩ ⟨m2.2.1, m2.2.2.1, m2.2.2.2.1⟩ htor
    have hfst : hArch2D (euc4ToEuc2Prod z₁).1 = hArch2D (euc4ToEuc2Prod z₂).1 := by
      have h := congrArg (fun q => (euc4ToEuc2Prod q).1) harch
      simpa only [hArch4D, euc4ToEuc2Prod_euc2ProdToEuc4] using h
    have hsnd : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 := by
      have h := congrArg (fun q => (euc4ToEuc2Prod q).2) harch
      simpa only [hArch4D, euc4ToEuc2Prod_euc2ProdToEuc4] using h
    have hw1 : (8 : ℝ) • flipV0_2D (euc4ToEuc2Prod z₁).1 ≠ 0 :=
      smul_ne_zero (by norm_num) fun h => m1.1 (by rw [← flipV0_2D_invol (euc4ToEuc2Prod z₁).1, h]; exact hflip0)
    have hw2 : (8 : ℝ) • flipV0_2D (euc4ToEuc2Prod z₂).1 ≠ 0 :=
      smul_ne_zero (by norm_num) fun h => m2.1 (by rw [← flipV0_2D_invol (euc4ToEuc2Prod z₂).1, h]; exact hflip0)
    have hmp : mobiusPants2D ((8 : ℝ) • flipV0_2D (euc4ToEuc2Prod z₁).1) =
        mobiusPants2D ((8 : ℝ) • flipV0_2D (euc4ToEuc2Prod z₂).1) := neg_injective hfst
    have h8eq : (8 : ℝ) • flipV0_2D (euc4ToEuc2Prod z₁).1 = (8 : ℝ) • flipV0_2D (euc4ToEuc2Prod z₂).1 := by
      rw [← mobiusPants2D_leftInv hw1, ← mobiusPants2D_leftInv hw2, hmp]
    have hu_eq : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 := by
      have hfl := smul_right_injective Euc2 (by norm_num : (8 : ℝ) ≠ 0) h8eq
      rw [← flipV0_2D_invol (euc4ToEuc2Prod z₁).1, ← flipV0_2D_invol (euc4ToEuc2Prod z₂).1, hfl]
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext hu_eq hsnd)
  have hFM_K : Disjoint (F_base '' (handleToEuc4 '' K_arch)) K := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hyK
    have hm := hKarch_map z hz
    exact Set.disjoint_left.mp S.toThickened.disjoint_K (by
      rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, (archMap4D_sym_bounds hm.2.1 hm.2.2.1 hm.2.2.2.1).1, rfl⟩)) hyK
  have hFM_b : ∀ p : attachingRegion, F_base (handleToEuc4 p.1) = b_arch.map p := fun p => by
    rw [hb_arch p]; dsimp only [F_base, hArch4D]; congr 2
    unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; congr 1; apply Prod.ext
    · have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
      have hsq : p.1.1.1 0 ^ 2 + p.1.1.1 1 ^ 2 = 1 := by rw [← euc2_norm_sq_expand, hp1]; norm_num
      dsimp only [hArch2D]
      ext i; fin_cases i
      · change -(-1 + (8 * -(p.1.1.1 0)) / (4 * ((8 * -(p.1.1.1 0)) ^ 2 + (8 * p.1.1.1 1) ^ 2))) =
            1 + (1 / 32 : ℝ) * p.1.1.1 0
        have hd : 4 * ((8 * -(p.1.1.1 0)) ^ 2 + (8 * p.1.1.1 1) ^ 2) = 256 := by linear_combination 256 * hsq
        rw [hd]; ring
      · change -(-(8 * p.1.1.1 1) / (4 * ((8 * -(p.1.1.1 0)) ^ 2 + (8 * p.1.1.1 1) ^ 2))) =
            0 + (1 / 32 : ℝ) * p.1.1.1 1
        have hd : 4 * ((8 * -(p.1.1.1 0)) ^ 2 + (8 * p.1.1.1 1) ^ 2) = 256 := by linear_combination 256 * hsq
        rw [hd]; ring
    · rfl
  -- Build the two thinned `basisB` sub-caps `D0` (for `‖y‖ = 1/2`) and `D1` (for `‖y‖ = 3/2`)!
  have hαρ_neg : |-(1 / 2 : ℝ)| + symRhoB ≤ 1 := by
    rw [abs_neg, abs_of_pos (by norm_num)]; linarith only [symRhoB_le]
  have hαρ_pos : |(1 / 2 : ℝ)| + symRhoB ≤ 1 := by
    rw [abs_of_pos (by norm_num)]; linarith only [symRhoB_le]
  let D0_raw := (C_B.subCapW0 symRhoB_pos hαρ_neg).flipV
  let D1_raw := ((C_B.subCapW0 symRhoB_pos hαρ_pos).flipV).flipV0
  let D0 := ((D0_raw.reparamDiscAuto DiscAuto2D.neg).reparamDiscAuto DiscAuto2D.mobiusNeg).reparamDiscAuto DiscAuto2D.flipV0
  let D1 := ((D1_raw.reparamDiscAuto DiscAuto2D.neg).reparamDiscAuto DiscAuto2D.mobiusPos).reparamDiscAuto DiscAuto2D.flipV0
  let b_k : Fin 2 → FramedDiskBoundary M K := fun k => Fin.cases
    ((((((S.toThickened.basisB j).subDiscW0 symRhoB_pos hαρ_neg).flipV).reparamDiscAuto DiscAuto2D.neg).reparamDiscAuto
      DiscAuto2D.mobiusNeg).reparamDiscAuto DiscAuto2D.flipV0)
    (fun _ => (((((((S.toThickened.basisB j).subDiscW0 symRhoB_pos hαρ_pos).flipV).flipV0).reparamDiscAuto
      DiscAuto2D.neg).reparamDiscAuto DiscAuto2D.mobiusPos).reparamDiscAuto DiscAuto2D.flipV0)) k
  let D_k : ∀ k : Fin 2, SmoothCap4D (b_k k) := fun k => Fin.cases D0 (fun _ => D1) k
  have hb_k_eq : ∀ (k : Fin 2) (p : attachingRegion),
      (b_k k).map p = F_base (affDisc4D (c k) (r k) (handleToEuc4 p.1)) := fun k p => by
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hfp1 : ‖flipV0_2D p.1.1.1‖ = 1 := by rw [norm_flipV0_2D, hp1]
    fin_cases k
    · change (b_k 0).map p = F_base (affDisc4D (c 0) (r 0) (handleToEuc4 p.1))
      have h8eq : (8 : ℝ) • flipV0_2D (c 0 + r 0 • p.1.1.1) = pantsHoleNeg + (1 / 6 : ℝ) • flipV0_2D p.1.1.1 := by
        ext i; fin_cases i <;> simp [c, r, pantsHoleNeg, flipV0_2D] <;> ring
      have harg : hArch4D (affDisc4D (c 0) (r 0) (handleToEuc4 p.1)) =
          euc2ProdToEuc4 ((1 / 2 : ℝ) • (-(mobiusNeg2D (flipV0_2D p.1.1.1))), p.1.2.1) := by
        dsimp only [hArch4D, hArch2D, affDisc4D, handleToEuc4]
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, h8eq, mobiusNeg2D_pants_match hfp1, smul_neg]
      have hnorm : ‖(euc4ToEuc2Prod (hArch4D (affDisc4D (c 0) (r 0) (handleToEuc4 p.1)))).1‖ = 1 / 2 := by
        rw [harg, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
          norm_neg, mobiusNeg2D_norm_eq_one_of hfp1, mul_one]
      dsimp only [F_base]; rw [archMap4D_inner_seam symCs hnorm, harg, euc4ToEuc2Prod_euc2ProdToEuc4,
        smul_smul, show (1 / 2 : ℝ)⁻¹ * (1 / 2) = 1 by norm_num, one_smul]
      change (S.toThickened.basisB j).map _ = _
      rw [S.basisB_eq j]; congr 1
      unfold torusBasisBMap; congr 1
      congr 1; simp [subDiscW0AttachingCoord,
        flipVAttachingCoord, flipV2, DiscAuto2D.attachingCoord, DiscAuto2D.neg, DiscAuto2D.mobiusNeg,
        DiscAuto2D.flipV0, symRhoB]
    · change (b_k 1).map p = F_base (affDisc4D (c 1) (r 1) (handleToEuc4 p.1))
      have h8eq : (8 : ℝ) • flipV0_2D (c 1 + r 1 • p.1.1.1) = pantsHolePos32 + (3 / 10 : ℝ) • flipV0_2D p.1.1.1 := by
        ext i; fin_cases i <;> simp [c, r, pantsHolePos32, flipV0_2D] <;> ring
      have harg : hArch4D (affDisc4D (c 1) (r 1) (handleToEuc4 p.1)) =
          euc2ProdToEuc4 ((3 / 2 : ℝ) • (-(mobiusPos2D (flipV0_2D p.1.1.1))), p.1.2.1) := by
        dsimp only [hArch4D, hArch2D, affDisc4D, handleToEuc4]
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, h8eq, mobiusPos2D_pants_match hfp1, smul_neg]
      have hnorm : ‖(euc4ToEuc2Prod (hArch4D (affDisc4D (c 1) (r 1) (handleToEuc4 p.1)))).1‖ = 3 / 2 := by
        rw [harg, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
          norm_neg, mobiusPos2D_norm_eq_one_of hfp1, mul_one]
      dsimp only [F_base]; rw [archMap4D_outer_seam symCs hnorm, harg, euc4ToEuc2Prod_euc2ProdToEuc4,
        smul_smul, show (3 / 2 : ℝ)⁻¹ * (3 / 2) = 1 by norm_num, one_smul]
      change (S.toThickened.basisB j).map _ = _
      rw [S.basisB_eq j]; congr 1
      unfold torusBasisBMap; congr 1
      · congr 1; simp [subDiscW0AttachingCoord, flipVAttachingCoord, flipV0Attaching, flipV2, flipV0_2D,
          DiscAuto2D.attachingCoord, DiscAuto2D.neg, DiscAuto2D.mobiusPos, DiscAuto2D.flipV0, symRhoB]; ring
      · congr 1; simp [subDiscW0AttachingCoord, flipVAttachingCoord, flipV0Attaching, flipV2, flipV0_2D,
          DiscAuto2D.attachingCoord, DiscAuto2D.neg, DiscAuto2D.mobiusPos, DiscAuto2D.flipV0, symRhoB]
  have hDk_open_sub : ∀ k : Fin 2,
      (D_k k).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ C_B.symBandOpen := fun k => by
    have hρ16 : symRhoB ≤ 1 / 16 := by linarith only [symRhoB_le]
    fin_cases k
    · change D0.disc.framing '' _ ⊆ _
      dsimp only [D0, D0_raw]
      rw [SmoothCap4D.reparamDiscAuto_open_eq, SmoothCap4D.reparamDiscAuto_open_eq,
        SmoothCap4D.reparamDiscAuto_open_eq, SmoothCap4D.flipV_open_eq]
      exact C_B.openInt_subCapW0_subset_symBandOpen _ _ (by norm_num) hρ16
    · change D1.disc.framing '' _ ⊆ _
      dsimp only [D1, D1_raw]
      rw [SmoothCap4D.reparamDiscAuto_open_eq, SmoothCap4D.reparamDiscAuto_open_eq,
        SmoothCap4D.reparamDiscAuto_open_eq, SmoothCap4D.openInt_flipV0, SmoothCap4D.flipV_open_eq]
      exact C_B.openInt_subCapW0_subset_symBandOpen _ _ (by norm_num) hρ16
  have hDk_rng_sub : ∀ k : Fin 2, Set.range (D_k k).disc.framing ⊆ C_B.symBand := fun k => by
    have hρ16 : symRhoB ≤ 1 / 16 := by linarith only [symRhoB_le]
    fin_cases k
    · change Set.range D0.disc.framing ⊆ _
      dsimp only [D0, D0_raw]
      rw [SmoothCap4D.reparamDiscAuto_range_eq, SmoothCap4D.reparamDiscAuto_range_eq,
        SmoothCap4D.reparamDiscAuto_range_eq, SmoothCap4D.flipV_range_eq]
      exact C_B.range_subCapW0_subset_symBand _ _ (by norm_num) hρ16
    · change Set.range D1.disc.framing ⊆ _
      dsimp only [D1, D1_raw]
      rw [SmoothCap4D.reparamDiscAuto_range_eq, SmoothCap4D.reparamDiscAuto_range_eq,
        SmoothCap4D.reparamDiscAuto_range_eq, SmoothCap4D.range_flipV0, SmoothCap4D.flipV_range_eq]
      exact C_B.range_subCapW0_subset_symBand _ _ (by norm_num) hρ16
  have hD_open_disj : ∀ k : Fin 2,
      Disjoint ((D_k k).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (F_base '' (handleToEuc4 '' K_arch)) := fun k => by
    rw [Set.disjoint_left]; rintro _ hyD ⟨z, hz, rfl⟩
    have hm := hKarch_map z hz
    exact Set.disjoint_left.mp hCB_disj (C_B.symBandOpen_subset_openInt (hDk_open_sub k hyD)) (by
      rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, (archMap4D_sym_bounds hm.2.1 hm.2.2.1 hm.2.2.2.1).1, rfl⟩))
  -- Open seam zone `W_seam` preserving `SymTorusInvariant R_tube ∧ v₀ < -1/6 ∧ θ₀ < -1/2 ∧ 1/32 < ‖archRoofY - e₀‖`!
  let W_seam : Set Euc4 :=
    W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧ (torusThickInvV w) 0 < -(1 / 6 : ℝ) ∧
      (torusThickInvTheta w) 0 < -(1 / 2 : ℝ) ∧ 1 / 32 < ‖archRoofY w - torusBaseE0‖}
  have hWseam_open : IsOpen W_seam := by
    have hv0 : ContinuousOn (fun w => (torusThickInvV w) 0) torusThickOpenDom :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
    have hθ0 : ContinuousOn (fun w => (torusThickInvTheta w) 0) torusThickOpenDom :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn
    have hrf : ContinuousOn (fun w => ‖archRoofY w - torusBaseE0‖) torusThickOpenDom :=
      (continuousOn_archRoofY.sub continuousOn_const).norm
    have hEq : W_seam = W_tor ∩ {w | SymTorusInvariant R_tube w} ∩
        (torusThickOpenDom ∩ {w | (torusThickInvV w) 0 < -(1 / 6 : ℝ)}) ∩
        (torusThickOpenDom ∩ {w | (torusThickInvTheta w) 0 < -(1 / 2 : ℝ)}) ∩
        (torusThickOpenDom ∩ {w | 1 / 32 < ‖archRoofY w - torusBaseE0‖}) := by
      ext w; simp only [W_seam, mem_inter_iff, mem_setOf_eq]
      exact ⟨fun ⟨hW, hS, h1, hθ, h2⟩ => ⟨⟨⟨⟨hW, hS⟩, hS.1, h1⟩, hS.1, hθ⟩, hS.1, h2⟩,
        fun ⟨⟨⟨⟨hW, hS⟩, _, h1⟩, _, hθ⟩, _, h2⟩ => ⟨hW, hS, h1, hθ, h2⟩⟩
    rw [hEq]
    exact (((hWtor_open.inter (isOpen_symTorusInvariant R_tube)).inter
      (hv0.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Iio)).inter
      (hθ0.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Iio)).inter
      (hrf.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Ioi)
  let V_seam : Set M := V_amb ∩ (S.torusMap j '' W_seam)
  have hVseam_open : IsOpen V_seam :=
    hVamb_open.inter (isOpen_image_of_contMDiffOn_bijective_fderiv (S.isOpen_torusOpenDom j)
      (S.contMDiffOn_torusMap j) (S.bij_fderiv_torusMap j) hWseam_open (inter_subset_left.trans hW_sub_dom))
  have hVseam_k : ∀ k : Fin 2, Set.range (b_k k).map ⊆ V_seam := fun k => by
    rintro _ ⟨p, rfl⟩
    have hsubB : (b_k k).map p ∈ Set.range (S.toThickened.basisB j).map := by
      fin_cases k <;> exact ⟨_, rfl⟩
    refine ⟨hVamb_basisB hsubB, ?_⟩
    rw [hb_k_eq k p]
    have hmemK : affDisc4D (c k) (r k) (handleToEuc4 p.1) ∈ handleToEuc4 '' K_arch := by
      have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
      have hu_le : ‖c k + r k • p.1.1.1‖ ≤ 1 := by
        calc ‖c k + r k • p.1.1.1‖ ≤ ‖c k‖ + ‖r k • p.1.1.1‖ := norm_add_le _ _
          _ = ‖c k‖ + r k := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k), hp1, mul_one]
          _ ≤ 1 := (hc_in k).le
      let q : StandardHandle := (⟨c k + r k • p.1.1.1, mem_closedBall_zero_iff.mpr hu_le⟩, p.1.2)
      refine ⟨q, fun l => ?_, by simp [q, affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]⟩
      by_cases hlk : l = k
      · subst hlk; dsimp [q]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 l), hp1, mul_one]
      · have htri : ‖c l - c k‖ ≤ ‖c k + r k • p.1.1.1 - c l‖ + ‖r k • p.1.1.1‖ := by
          rw [show c l - c k = r k • p.1.1.1 - (c k + r k • p.1.1.1 - c l) by abel]
          exact (norm_sub_le _ _).trans (by rw [add_comm])
        have hsep := hc_disj hlk
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k), hp1, mul_one] at htri
        dsimp [q]; linarith only [htri, hsep]
    have hm := hKarch_map _ hmemK
    have htb := archMap4D_sym_bounds hm.2.1 hm.2.2.1 hm.2.2.2.1
    have hnorm_u_lt : ‖(euc4ToEuc2Prod (affDisc4D (c k) (r k) (handleToEuc4 p.1))).1‖ < 1 := by
      simp only [affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      calc ‖c k + r k • p.1.1.1‖ ≤ ‖c k‖ + ‖r k • p.1.1.1‖ := norm_add_le _ _
        _ = ‖c k‖ + r k := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k), mem_sphere_zero_iff_norm.mp p.2, mul_one]
        _ < 1 := hc_in k
    have hroof_gt : 1 / 32 < ‖archRoofY (archMap4D symCs (hArch4D (affDisc4D (c k) (r k) (handleToEuc4 p.1)))) - torusBaseE0‖ := by
      by_cases hr : 7 / 8 ≤ ‖(euc4ToEuc2Prod (hArch4D (affDisc4D (c k) (r k) (handleToEuc4 p.1)))).1‖ ∧
          ‖(euc4ToEuc2Prod (hArch4D (affDisc4D (c k) (r k) (handleToEuc4 p.1)))).1‖ ≤ 9 / 8
      · rw [htb.2.2.2.2.2.1 hr.1 hr.2, hm.2.2.2.2]
        have hpos_u : 0 < ‖(euc4ToEuc2Prod (affDisc4D (c k) (r k) (handleToEuc4 p.1))).1‖ := norm_pos_iff.mpr hm.1
        rw [lt_div_iff₀ (by positivity)]
        linarith only [hnorm_u_lt]
      · have hoff : ‖(euc4ToEuc2Prod (hArch4D (affDisc4D (c k) (r k) (handleToEuc4 p.1)))).1‖ < 7 / 8 ∨
            9 / 8 < ‖(euc4ToEuc2Prod (hArch4D (affDisc4D (c k) (r k) (handleToEuc4 p.1)))).1‖ := by
          by_cases h1 : 7 / 8 ≤ ‖(euc4ToEuc2Prod (hArch4D (affDisc4D (c k) (r k) (handleToEuc4 p.1)))).1‖
          · exact Or.inr (lt_of_not_ge fun h2 => hr ⟨h1, h2⟩)
          · exact Or.inl (lt_of_not_ge h1)
        linarith only [htb.2.2.2.2.2.2 hoff]
    exact ⟨_, ⟨htor_sub_W htb.1, archMap4D_symTorusInvariant_of_roof_gt hR_le hm.2.1 hm.2.2.1 hm.2.2.2.1 hroof_gt,
      by linarith only [htb.2.2.2.1], archMap4D_theta0_lt hm.2.1 hm.2.2.1 hm.2.2.2.1, hroof_gt⟩, rfl⟩
  have hbar_roof : ∀ p : attachingRegion,
      archMap4D symCs (euc2ProdToEuc4 (torusBaseE0 + (1 / 32 : ℝ) • p.1.1.1, p.1.2.1)) ∈ modelPuncturedTorus4D ∧
      ‖archRoofY (archMap4D symCs (euc2ProdToEuc4 (torusBaseE0 + (1 / 32 : ℝ) • p.1.1.1, p.1.2.1))) - torusBaseE0‖ = 1 / 32 := fun p => by
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hp2 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
    have hny_lo : 31 / 32 ≤ ‖torusBaseE0 + (1 / 32 : ℝ) • p.1.1.1‖ := by
      have htri := norm_sub_norm_le torusBaseE0 (-(1 / 32 : ℝ) • p.1.1.1)
      have hsub : torusBaseE0 - (-(1 / 32 : ℝ) • p.1.1.1) = torusBaseE0 + (1 / 32 : ℝ) • p.1.1.1 := by
        rw [neg_smul, sub_neg_eq_add]
      rw [hsub, norm_torusBaseE0, neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one] at htri
      linarith only [htri]
    have hny_hi : ‖torusBaseE0 + (1 / 32 : ℝ) • p.1.1.1‖ ≤ 33 / 32 := by
      calc ‖torusBaseE0 + (1 / 32 : ℝ) • p.1.1.1‖ ≤ ‖torusBaseE0‖ + ‖(1 / 32 : ℝ) • p.1.1.1‖ := norm_add_le _ _
        _ = 1 + 1 / 32 := by rw [norm_torusBaseE0, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one]
        _ = 33 / 32 := by norm_num
    have htb := archMap4D_sym_bounds (z := euc2ProdToEuc4 (torusBaseE0 + (1 / 32 : ℝ) • p.1.1.1, p.1.2.1))
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hny_lo])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hny_hi])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp2)
    refine ⟨htb.1, ?_⟩
    rw [htb.2.2.2.2.2.1 (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hny_lo])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hny_hi]),
      euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one]
  have hVseam_b : Disjoint V_seam (Set.range b_arch.map) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨w, hw, rfl⟩⟩ ⟨p, hpb⟩
    rw [hb_arch p] at hpb
    have hwEq := htor_injW hw.1 (htor_sub_W (hbar_roof p).1) hpb.symm
    linarith only [hw.2.2.2.2, hwEq ▸ (hbar_roof p).2]
  obtain ⟨D, _, _, _, _, hD_rng⟩ := glueCapsIntoPuncturedBase4D c r hr0 hc_in hc_disj
    F_base U_M hUM_open hFM_cd hFM_bij hFM_dom hFM_inj hFM_K hFM_b b_k hb_k_eq D_k hD_open_disj
    V_seam hVseam_open hVseam_k (hVamb_K.mono_left inter_subset_left) hVseam_b
  -- Check `archMap4D symCs (hArch4D (handleToEuc4 p))` satisfies `SymTorusInvariant R_tube` for all `p ∈ K_arch`!
  have hKarch_inv : ∀ p ∈ K_arch,
      SymTorusInvariant R_tube (archMap4D symCs (hArch4D (handleToEuc4 p))) ∧
      (‖(p.1 : Euc2)‖ < 1 →
        (torusThickInvV (archMap4D symCs (hArch4D (handleToEuc4 p)))) 0 < -(1 / 6 : ℝ) ∧
        1 / 32 < ‖archRoofY (archMap4D symCs (hArch4D (handleToEuc4 p))) - torusBaseE0‖) := fun p hp => by
    have hm := hKarch_map (handleToEuc4 p) ⟨p, hp, rfl⟩
    have htb := archMap4D_sym_bounds hm.2.1 hm.2.2.1 hm.2.2.2.1
    have hpu : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ = ‖(p.1 : Euc2)‖ := by
      unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hroof_ge : 1 / 32 ≤ ‖archRoofY (archMap4D symCs (hArch4D (handleToEuc4 p))) - torusBaseE0‖ := by
      by_cases hr : 7 / 8 ≤ ‖(euc4ToEuc2Prod (hArch4D (handleToEuc4 p))).1‖ ∧
          ‖(euc4ToEuc2Prod (hArch4D (handleToEuc4 p))).1‖ ≤ 9 / 8
      · rw [htb.2.2.2.2.2.1 hr.1 hr.2, hm.2.2.2.2, hpu]
        rw [le_div_iff₀ (by have := norm_pos_iff.mpr hm.1; rw [hpu] at this; positivity)]
        linarith only [mem_closedBall_zero_iff.mp p.1.2]
      · have hoff : ‖(euc4ToEuc2Prod (hArch4D (handleToEuc4 p))).1‖ < 7 / 8 ∨
            9 / 8 < ‖(euc4ToEuc2Prod (hArch4D (handleToEuc4 p))).1‖ := by
          by_cases h1 : 7 / 8 ≤ ‖(euc4ToEuc2Prod (hArch4D (handleToEuc4 p))).1‖
          · exact Or.inr (lt_of_not_ge fun h2 => hr ⟨h1, h2⟩)
          · exact Or.inl (lt_of_not_ge h1)
        linarith only [htb.2.2.2.2.2.2 hoff]
    have hinv : SymTorusInvariant R_tube (archMap4D symCs (hArch4D (handleToEuc4 p))) := by
      by_cases hgt : 1 / 32 < ‖archRoofY (archMap4D symCs (hArch4D (handleToEuc4 p))) - torusBaseE0‖
      · exact archMap4D_symTorusInvariant_of_roof_gt hR_le hm.2.1 hm.2.2.1 hm.2.2.2.1 hgt
      · -- On `‖archRoofY - e₀‖ = 1/32`, `R_tube / 3 ≤ 1/3072 < 1/32` so still disjoint from shaft!
        have heq32 : ‖archRoofY (archMap4D symCs (hArch4D (handleToEuc4 p))) - torusBaseE0‖ = 1 / 32 :=
          le_antisymm (not_lt.mp hgt) hroof_ge
        refine ⟨htb.2.1, fun _ => htb.2.2.1, ?_, fun h => htb.2.2.2.2.1 ⟨h.2.1, h.2.2⟩,
          fun _ => by linarith only [htb.2.2.2.1], fun h => by linarith only [htb.2.2.2.1, h.2.2]⟩
        rintro ⟨q, ⟨hq1, hq2⟩, hEq⟩
        have hα_abs : |(euc4ToEuc2Prod q).1 0| ≤ R_tube / 3 := by
          have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hq1
        have hβ_abs : |(euc4ToEuc2Prod q).1 1| ≤ R_tube / 3 := by
          have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hq1
        have hθ1 : ‖rotAngle2D ((euc4ToEuc2Prod q).1 0) torusAntiE0‖ = 1 := by
          rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
          nlinarith only [hsq, norm_nonneg torusAntiE0]
        have hφ1 : ‖rotAngle2D ((euc4ToEuc2Prod q).1 1) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
        have hinv_q := torusThickInv_leftInverse hθ1 hφ1 hq2
        have hroof_q : archRoofY (torusLocalChart4D q) =
            (1 + 8 * archHeight * (euc4ToEuc2Prod q).1 0) • rotAngle2D ((euc4ToEuc2Prod q).1 1) torusBaseE0 := by
          unfold archRoofY torusLocalChart4D; rw [hinv_q.1, hinv_q.2.1]
          simp only [rotAngle2D, torusAntiE0, Matrix.cons_val_one, Matrix.cons_val_zero, mul_neg, mul_one, mul_zero,
            add_zero, neg_neg]
          have hpi := Real.two_le_pi
          rw [Real.arcsin_sin (by linarith only [(abs_le.mp hα_abs).1, hR_le, hpi])
            (by linarith only [(abs_le.mp hα_abs).2, hR_le, hpi])]
        rw [← hEq, hroof_q] at heq32
        set α := (euc4ToEuc2Prod q).1 0; set β := (euc4ToEuc2Prod q).1 1
        have hsplit : (1 + 8 * archHeight * α) • rotAngle2D β torusBaseE0 - torusBaseE0 =
            (8 * archHeight * α) • rotAngle2D β torusBaseE0 + (rotAngle2D β torusBaseE0 - torusBaseE0) := by
          rw [add_smul, one_smul]; abel
        rw [hsplit] at heq32
        have ht1 : ‖(8 * archHeight * α) • rotAngle2D β torusBaseE0‖ ≤ 8 * (R_tube / 3) := by
          rw [norm_smul, hφ1, mul_one, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num),
            abs_of_pos (by linarith only [archHeight_bounds.1])]
          nlinarith only [archHeight_bounds.1, archHeight_bounds.2, hα_abs, abs_nonneg α]
        have ht2 : ‖rotAngle2D β torusBaseE0 - torusBaseE0‖ ≤ R_tube / 3 := by
          have hsq : ‖rotAngle2D β torusBaseE0 - torusBaseE0‖ ^ 2 ≤ (R_tube / 3) ^ 2 := by
            rw [euc2_norm_sq_expand]
            simp only [PiLp.sub_apply, rotAngle2D, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
              mul_one, mul_zero, sub_zero, add_zero]
            have hcs := Real.cos_sq_add_sin_sq β
            have hcos := Real.one_sub_sq_div_two_le_cos (x := β)
            have hβ2 : β ^ 2 ≤ (R_tube / 3) ^ 2 := by rw [← sq_abs]; nlinarith only [hβ_abs, abs_nonneg β]
            nlinarith only [hcs, hcos, hβ2]
          nlinarith only [hsq, norm_nonneg (rotAngle2D β torusBaseE0 - torusBaseE0), hR_le, abs_nonneg β, hβ_abs]
        have htri := norm_add_le ((8 * archHeight * α) • rotAngle2D β torusBaseE0) (rotAngle2D β torusBaseE0 - torusBaseE0)
        linarith only [heq32, htri, ht1, ht2, hR_le]
    refine ⟨hinv, fun hlt => ⟨by linarith only [htb.2.2.2.1], ?_⟩⟩
    by_cases hr : 7 / 8 ≤ ‖(euc4ToEuc2Prod (hArch4D (handleToEuc4 p))).1‖ ∧
        ‖(euc4ToEuc2Prod (hArch4D (handleToEuc4 p))).1‖ ≤ 9 / 8
    · rw [htb.2.2.2.2.2.1 hr.1 hr.2, hm.2.2.2.2, hpu]
      rw [lt_div_iff₀ (by have := norm_pos_iff.mpr hm.1; rw [hpu] at this; positivity)]
      linarith only [hlt]
    · have hoff : ‖(euc4ToEuc2Prod (hArch4D (handleToEuc4 p))).1‖ < 7 / 8 ∨
          9 / 8 < ‖(euc4ToEuc2Prod (hArch4D (handleToEuc4 p))).1‖ := by
        by_cases h1 : 7 / 8 ≤ ‖(euc4ToEuc2Prod (hArch4D (handleToEuc4 p))).1‖
        · exact Or.inr (lt_of_not_ge fun h2 => hr ⟨h1, h2⟩)
        · exact Or.inl (lt_of_not_ge h1)
      linarith only [htb.2.2.2.2.2.2 hoff]
  refine ⟨D, ?_, ?_, ?_⟩
  · refine hD_rng.trans ?_
    rintro y ((⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hDk) | ⟨_, ⟨w, hw, rfl⟩⟩)
    · have hm := hKarch_map _ ⟨p, hp, rfl⟩
      exact Or.inl ⟨_, ⟨htor_sub_W (archMap4D_sym_bounds hm.2.1 hm.2.2.1 hm.2.2.2.1).1, (hKarch_inv p hp).1⟩, rfl⟩
    · rcases mem_iUnion.mp hDk with ⟨k, hk⟩
      exact Or.inr (hDk_rng_sub k hk)
    · exact Or.inl ⟨w, ⟨hw.1, hw.2.1⟩, rfl⟩
  · refine hD_rng.trans ?_
    rintro y ((⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hDk) | ⟨hV, _⟩)
    · have hm := hKarch_map _ ⟨p, hp, rfl⟩
      exact Or.inl (Or.inl ⟨_, (archMap4D_sym_bounds hm.2.1 hm.2.2.1 hm.2.2.2.1).1, rfl⟩)
    · rcases mem_iUnion.mp hDk with ⟨k, hk⟩
      exact Or.inl (Or.inr (hDk_rng_sub k hk))
    · exact Or.inr hV
  · rintro y hyOpen
    have hyRng : y ∈ Set.range D.disc.framing := by rcases hyOpen with ⟨p, _, rfl⟩; exact ⟨p, rfl⟩
    rcases hD_rng hyRng with (⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hDk) | ⟨_, hyW⟩
    · by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · have hm := hKarch_map _ ⟨p, hp, rfl⟩
        exact Or.inl ⟨_, ⟨htor_sub_W (archMap4D_sym_bounds hm.2.1 hm.2.2.1 hm.2.2.2.1).1,
          (hKarch_inv p hp).1, ((hKarch_inv p hp).2 hlt).1, archMap4D_theta0_lt hm.2.1 hm.2.2.1 hm.2.2.2.1,
          ((hKarch_inv p hp).2 hlt).2⟩, rfl⟩
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        exact False.elim (Set.disjoint_left.mp D.open_disj_bdy hyOpen ⟨q, (hFM_b q).symm⟩)
    · rcases mem_iUnion.mp hDk with ⟨k, ⟨q, hqEq⟩⟩
      by_cases hlt : ‖(q.1 : Euc2)‖ < 1
      · exact Or.inr (hDk_open_sub k ⟨q, mem_ball_zero_iff.mpr hlt, hqEq⟩)
      · have hq1 : ‖(q.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (not_lt.mp hlt)
        let qa : attachingRegion := ⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩
        have hbEq : y = (b_k k).map qa := hqEq.symm.trans ((D_k k).disc.agrees_boundary qa)
        exact Or.inl (hVseam_k k ⟨qa, hbEq.symm⟩).2
    · exact Or.inl hyW

end TorusRoofCapB

end Poincare4DModern.Core
