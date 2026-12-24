import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.DiffTop.SardTransversality
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_AnnularSlidesCore
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_CobordismSlide5D
import Submission.P4D.Poincare4DModern.Outer.Regular23HandleHomologyToSlides5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 2B Step 2 — Tube Shrinking, All-`v` Framing Bijectivity, and Initial Transversality Isotopy

Establishes three core geometric theorems for Pillar 2B Step 2 on ANY 5D regular 2/3-handle cobordism
`R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ` with smooth regular annular belt/attaching 2-spheres:

1. **Theorem 1 — All-`v` `fderiv` Bijectivity by Tube Shrinking
   (`AnnularCInfFramedSphere.exists_shrink_allV_bijective_fderiv`)**:
   Upgrades `g.IsRegular` (bijective framing Jacobian at `v = 0`) to a shrunken/shifted framing
   with bijective 4×4 Jacobian at EVERY `(θ, v) ∈ S² × D²` (`annularSphereLocalFramedMap4D`).

2. **Theorem 2 — Simultaneous Tube Shrinking Preserving `cS = cT = 1/2`, `LocallyFinite`, and `bot_eq`
   (`exists_shrunk_allV_bij_regular23_5d`)**:
   Shrinks BOTH lower 2-handles and upper 3-handles on `R` simultaneously via
   `shrinkLower2Handles_5d` + `shrinkUpper3Handles_5d`, keeping cores identically unchanged,
   preserving `R'.lo.collarLoHomeo.symm (x, 0) = R.lo.collarLoHomeo.symm (x, 0)`, achieving
   uniform `cS' = cT' = 1/2`, `LocallyFinite`, pairwise disjointness, injectivity, and all-`v`
   bijective `fderiv` on every belt and attaching sphere.

3. **Theorem 3 — Initial Transversality Isotopy `att' ⋔ belt` via 2D Sard Normal Pushoff
   (`exists_initial_transverse_upperHalf_isotopy_5d`)**:
   Uses 2D equal-dimension Sard (`SardTransversality.volume_image_critical_eq_zero`) on the
   normal-fiber projection inside pairwise disjoint open tubular neighborhoods to find small
   regular normal pushoffs `v_j`, realizes `att → att'` via `slideUpper3Handles_5d` supported
   strictly inside `‖w‖ < 4 / 5` (so `R_slid` preserves `Regular23SlabControl5D` with the EXACT
   same slab constant `K`!), and shrinks via `shrinkUpper3Handles_5d` to obtain `R'` with
   `R'.lo = R.lo`, `cT' = 1/2`, all-`v` bijective `fderiv`, `LocallyFinite`, finite intersections
   (`hfin`), and transverse intersections (`IsManifoldTransverseAt 4` and `manifoldTransverseSign4D ≠ 0`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

/-! ## Part 1 — Theorem 1: All-`v` `fderiv` Bijectivity by Tube Shrinking -/

section Part1AllVBijective

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Helper: `chartAt Euc4 (g.framing (θ, v)) ∘ annularLocalFramedMap4D g θ` is `C^∞` at
`euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1)` for every `(θ, v) ∈ S² × D²`. -/
lemma contDiffAt_chart_annularLocalFramedMap4D_at {K : Set M}
    (g : AnnularCInfFramedSphere M K) (θ : SphereS2) (v : ClosedD2) :
    ContDiffAt ℝ ∞
      (chartAt Euc4 (g.framing (θ, v)) ∘ annularLocalFramedMap4D g θ)
      (euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1)) := by
  have hpt : annularLocalFramedMap4D g θ (euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1)) =
      g.framing (θ, v) := by
    simp only [annularLocalFramedMap4D, euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_apply_coord]
    exact g.extMap_eq θ v
  have hmd := (contMDiff_annularLocalFramedMap4D g θ).contMDiffAt
    (x := euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1))
  rw [contMDiffAt_iff] at hmd
  have hcd := hmd.2
  rw [hpt, modelWithCornersSelf_coe, Set.range_id] at hcd
  simpa [writtenInExtChartAt, extChartAt_model_space_eq_id, Function.comp_def] using
    hcd.contDiffAt Filter.univ_mem

/-- **Uniform All-`v` Bijectivity Radius (`exists_allV_bijective_radius`)**:
Given any regular `g : AnnularCInfFramedSphere M K`, there exists `0 < ρ_max ≤ 1 / 2` such that
EVERY shifted/shrunk sphere `g.shiftFrameStep2 v₀ r₀` with `‖v₀‖ + r₀ ≤ ρ_max` has bijective
4×4 framing Jacobian at ALL `(θ, v) ∈ S² × D²`! -/
theorem AnnularCInfFramedSphere.exists_allV_bijective_radius {K : Set M}
    (g : AnnularCInfFramedSphere M K) (hg : g.IsRegular) :
    ∃ (ρ_max : ℝ) (_ : 0 < ρ_max) (hρ_half : ρ_max ≤ 1 / 2),
      ∀ (v₀ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀) (hsum : ‖v₀‖ + r₀ ≤ ρ_max),
        let g' := g.shiftFrameStep2 v₀ r₀ hr₀ (by linarith)
        ∀ (θ : SphereS2) (v : ClosedD2),
          Function.Bijective
            (fderiv ℝ (chartAt Euc4 (g'.framing (θ, v)) ∘ annularSphereLocalFramedMap4D g' θ)
              (euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1))) := by
  obtain ⟨ρ_reg, hρ_reg_pos, hreg⟩ := g.exists_small_shiftFrame_isRegularStep2 hg
  let ρ_max : ℝ := min (ρ_reg / 2) (1 / 2)
  have hρ_max_pos : 0 < ρ_max := lt_min (half_pos hρ_reg_pos) (by norm_num)
  have hρ_max_le_half : ρ_max ≤ 1 / 2 := min_le_right _ _
  have hρ_max_lt_reg : ρ_max < ρ_reg := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ_reg_pos)
  refine ⟨ρ_max, hρ_max_pos, hρ_max_le_half, fun v₀ r₀ hr₀ hsum θ v => ?_⟩
  have hball_g' : ‖v₀‖ + r₀ ≤ 1 := by linarith
  let g' := g.shiftFrameStep2 v₀ r₀ hr₀ hball_g'
  let w₀ : Euc 2 := v₀ + r₀ • v.1
  have hw₀_le : ‖w₀‖ ≤ ρ_max := by
    have hv1 : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    calc ‖v₀ + r₀ • v.1‖ ≤ ‖v₀‖ + ‖r₀ • v.1‖ := norm_add_le _ _
      _ = ‖v₀‖ + r₀ * ‖v.1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀]
      _ ≤ ‖v₀‖ + r₀ * 1 := by nlinarith
      _ = ‖v₀‖ + r₀ := by ring
      _ ≤ ρ_max := hsum
  have hr₀_le : r₀ ≤ ρ_max := by linarith [norm_nonneg v₀]
  have hw₀_lt : ‖w₀‖ < ρ_reg := lt_of_le_of_lt hw₀_le hρ_max_lt_reg
  have hball_w : ‖w₀‖ + r₀ ≤ 1 := by linarith
  let g_w := g.shiftFrameStep2 w₀ r₀ hr₀ hball_w
  have hg_w_reg : g_w.IsRegular := hreg w₀ r₀ hr₀ hball_w hw₀_lt
  -- Core of `g_w` at `θ` equals `g'.framing (θ, v)`.
  have hpt_eq : g_w.core θ = g'.framing (θ, v) := by
    change g.framing (θ, ⟨w₀ + r₀ • 0, _⟩) = g.framing (θ, ⟨v₀ + r₀ • v.1, _⟩)
    congr 2; apply Subtype.ext; simp [w₀]
  -- Translation `z ↦ z + euc2ProdToEuc4 (0, v.1)` identifies `annularLocalFramedMap4D g_w θ` with `g'`.
  let c : Euc4 := euc2ProdToEuc4 ((0 : Euc 2), v.1)
  let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2))
  have hz_shift : z₀ + c = euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1) := by
    ext i; fin_cases i <;> simp [z₀, c, euc2ProdToEuc4]
  have hcomp_eq :
      (chartAt Euc4 (g_w.core θ) ∘ annularLocalFramedMap4D g_w θ) =
      (chartAt Euc4 (g'.framing (θ, v)) ∘ annularSphereLocalFramedMap4D g' θ) ∘ (fun z : Euc4 => z + c) := by
    funext z
    rw [hpt_eq]
    have hprod : euc4ToEuc2Prod (z + c) = ((euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2 + v.1) := by
      apply Prod.ext <;> (ext i; fin_cases i <;> simp [c, euc4ToEuc2Prod, euc2ProdToEuc4])
    change chartAt Euc4 (g'.framing (θ, v))
        (g.extMap (sphereLocalParam4D θ (euc4ToEuc2Prod z).1, w₀ + r₀ • (euc4ToEuc2Prod z).2)) =
      chartAt Euc4 (g'.framing (θ, v))
        (g.extMap (sphereLocalParam4D θ (euc4ToEuc2Prod (z + c)).1,
          v₀ + r₀ • (euc4ToEuc2Prod (z + c)).2))
    rw [hprod]
    congr 2; apply Prod.ext
    · rfl
    · dsimp only; simp only [w₀, smul_add]; abel
  have hdiff_at : DifferentiableAt ℝ
      (chartAt Euc4 (g'.framing (θ, v)) ∘ annularSphereLocalFramedMap4D g' θ) (z₀ + c) := by
    rw [hz_shift]
    exact (contDiffAt_chart_annularLocalFramedMap4D_at g' θ v).differentiableAt (by simp)
  have hfd_shift : HasFDerivAt (fun z : Euc4 => z + c) (ContinuousLinearMap.id ℝ Euc4) z₀ :=
    (hasFDerivAt_id z₀).add_const c
  have hfd_comp : HasFDerivAt
      ((chartAt Euc4 (g'.framing (θ, v)) ∘ annularSphereLocalFramedMap4D g' θ) ∘ (fun z : Euc4 => z + c))
      (fderiv ℝ (chartAt Euc4 (g'.framing (θ, v)) ∘ annularSphereLocalFramedMap4D g' θ) (z₀ + c)) z₀ := by
    simpa only [ContinuousLinearMap.comp_id] using hdiff_at.hasFDerivAt.comp z₀ hfd_shift
  have hfd_eq : fderiv ℝ (chartAt Euc4 (g_w.core θ) ∘ annularLocalFramedMap4D g_w θ) z₀ =
      fderiv ℝ (chartAt Euc4 (g'.framing (θ, v)) ∘ annularSphereLocalFramedMap4D g' θ)
        (euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1)) := by
    rw [hcomp_eq, hfd_comp.fderiv, hz_shift]
  rw [← hfd_eq]
  exact hg_w_reg θ

/-- **Theorem 1 — All-`v` `fderiv` Bijectivity by Tube Shrinking**:
Every regular `g : AnnularCInfFramedSphere M K` admits a uniform tube radius `ρ ∈ (0, 1]` whose
shrunken framing `g' := g.shiftFrameStep2 0 ρ` has bijective 4×4 `fderiv` at EVERY `(θ, v) ∈ S² × D²`! -/
theorem AnnularCInfFramedSphere.exists_shrink_allV_bijective_fderiv {K : Set M}
    (g : AnnularCInfFramedSphere M K) (hg : g.IsRegular) :
    ∃ (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1),
      let g' := g.shiftFrameStep2 0 ρ hρ0 (by simpa using hρ1)
      ∀ (θ : SphereS2) (v : ClosedD2),
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 (g'.framing (θ, v)) ∘ annularSphereLocalFramedMap4D g' θ)
            (euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1))) := by
  obtain ⟨ρ_max, hρ_pos, hρ_half, hspec⟩ := g.exists_allV_bijective_radius hg
  refine ⟨ρ_max, hρ_pos, by linarith, fun θ v => ?_⟩
  exact hspec 0 ρ_max hρ_pos (by simp) θ v

/-- Extracting `IsRegular` (at `v = 0`) from all-`v` bijectivity. -/
lemma AnnularCInfFramedSphere.isRegular_of_allV_bijective {K : Set M}
    {g : AnnularCInfFramedSphere M K}
    (hb : ∀ (θ : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (g.framing (θ, v)) ∘ annularSphereLocalFramedMap4D g θ)
          (euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1)))) :
    g.IsRegular := fun θ => hb θ ⟨0, mem_closedBall_self zero_le_one⟩

end Part1AllVBijective

/-! ## Part 2 — Theorem 2: Simultaneous Tube Shrinking on `Regular23HandleCobordism5D` -/

section Part2CobordismShrinking

variable {W M₀ M_mid M₁ ι κ : Type*}
  [TopologicalSpace W] [T2Space W]
  [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
  [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]

/-- `shrinkUpperHalf_5d` fixes `collarHiHomeo.symm (m₁, s)` pointwise for ALL `s ≥ 1 / 2`! -/
lemma shrinkUpperHalf_5d_collarHi_high
    {W_hi : Type*} [TopologicalSpace W_hi] [T2Space W_hi]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_idx : Set κ) (ρ : κ → ℝ) (hρ0 : ∀ j, 0 < ρ j) (hρ1 : ∀ j, ρ j ≤ 1 / 2)
    (m₁ : M₁) (s : unitInterval) (hs : 1 / 2 ≤ s.1) :
    ((shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hi.collarHiHomeo.symm (m₁, s)).1 =
      (H.hi.collarHiHomeo.symm (m₁, s)).1 := by
  unfold shrinkUpperHalf_5d pullbackUpperHalf_5d
  dsimp only [Homeomorph.symm_trans_apply, Homeomorph.symm_symm]
  have hwOut : (H.hi.collarHiHomeo.symm (m₁, s)).1 ∈
      (⋃ j : S_idx, embL5UpperHalfOpen H j.1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num))ᶜ := by
    intro hmem
    rcases mem_iUnion.mp hmem with ⟨j, p, ⟨hp1, hp2⟩, hpEq⟩
    by_cases hp : ‖p.1.1‖ ≤ 1 ∧ ‖p.1.2‖ ≤ 1
    · rw [embL5UpperHalf_on_H3 H j.1 (by norm_num) (by norm_num) p hp] at hpEq
      obtain ⟨_, hs0, _⟩ := H.hi_inter_collar_H3 j.1 m₁ s _ hpEq.symm
      have : s.1 = 0 := congrArg Subtype.val hs0
      linarith
    · have hy1 : 1 ≤ ‖p.1.2‖ := by
        rcases p.2.2.2 with hx1 | hy1
        · by_contra hlt; push Not at hlt; exact hp ⟨hx1, hlt.le⟩
        · exact hy1
      rw [embL5UpperHalf_on_collar H j.1 (by norm_num) (by norm_num) p hy1] at hpEq
      have hcol := H.hi.collarHiHomeo.symm.injective (Subtype.ext hpEq)
      have hs_eq : (1 / 2 : ℝ) * (‖p.1.2‖ - 1) = s.1 := congrArg (fun z : M₁ × unitInterval => z.2.1) hcol
      linarith
  exact blockPasteHomeo_symm_apply_out hwOut

/-- `shrinkLower2Handles_5d` fixes the bottom boundary slice `collarLoHomeo.symm (x, 0)` pointwise
(preserving `bot_eq` 100% identically!). -/
lemma shrinkLower2Handles_5d_collarLo_zero
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (S_idx : Set ι) (ρ : ι → ℝ) (hρ0 : ∀ i, 0 < ρ i) (hρ1 : ∀ i, ρ i ≤ 1 / 2)
    (x : M₀) :
    ((shrinkLower2Handles_5d R S_idx ρ hρ0 hρ1).lo.collarLoHomeo.symm
      (x, ⟨0, le_rfl, by norm_num⟩)).1 =
      (R.lo.collarLoHomeo.symm (x, ⟨0, le_rfl, by norm_num⟩)).1 := by
  have h1 : flipIcc013 ⟨0, le_rfl, by norm_num⟩ = (1 : unitInterval) := by
    apply Subtype.ext; change (1 : ℝ) - 3 * 0 = 1; norm_num
  have h0 : flipIcc013.symm (1 : unitInterval) = ⟨0, le_rfl, by norm_num⟩ := by
    apply Subtype.ext; change (1 - (1 : ℝ)) / 3 = 0; norm_num
  change ((shrinkUpperHalf_5d R.toDualLowerHalf S_idx ρ hρ0 hρ1).hi.collarHiHomeo.symm
      (x, flipIcc013 ⟨0, le_rfl, by norm_num⟩)).1 = _
  rw [h1, shrinkUpperHalf_5d_collarHi_high R.toDualLowerHalf S_idx ρ hρ0 hρ1 x 1 (by norm_num)]
  change (R.lo.collarLoHomeo.symm (x, flipIcc013.symm 1)).1 = _
  rw [h0]

lemma shrinkLower2Handles_5d_loTube_mem
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (S_idx : Set ι) (ρ : ι → ℝ) (hρ0 : ∀ i, 0 < ρ i) (hρ1 : ∀ i, ρ i ≤ 1 / 2)
    {i : ι} (hi : i ∈ S_idx) (u : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3) :
    (shrinkLower2Handles_5d R S_idx ρ hρ0 hρ1).loTube i (u, θ) =
      R.loTube i (⟨ρ i • u.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hρ0 i)]
        have h2 : ‖u.1‖ ≤ 2 := mem_closedBall_zero_iff.mp u.2
        nlinarith [hρ1 i, hρ0 i, norm_nonneg u.1]⟩, θ) := by
  change (shrinkUpperHalf_5d R.toDualLowerHalf S_idx ρ hρ0 hρ1).hiTube i (θ, u) = _
  rw [shrinkUpperHalf_5d_hiTube_mem R.toDualLowerHalf S_idx ρ hρ0 hρ1 hi (θ, u)]
  rfl

lemma shrinkUpper3Handles_5d_hiTube_mem
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (S_idx : Set κ) (ρ : κ → ℝ) (hρ0 : ∀ j, 0 < ρ j) (hρ1 : ∀ j, ρ j ≤ 1 / 2)
    {j : κ} (hj : j ∈ S_idx) (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2) :
    (shrinkUpper3Handles_5d R S_idx ρ hρ0 hρ1).hiTube j (θ, w) =
      R.hiTube j (θ, ⟨ρ j • w.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hρ0 j)]
        have h2 : ‖w.1‖ ≤ 2 := mem_closedBall_zero_iff.mp w.2
        nlinarith [hρ1 j, hρ0 j, norm_nonneg w.1]⟩) :=
  shrinkUpperHalf_5d_hiTube_mem R.toUpperHalf S_idx ρ hρ0 hρ1 hj (θ, w)

/-- **Theorem 2 — Simultaneous Tube Shrinking on `Regular23HandleCobordism5D` (`exists_shrunk_allV_bij_regular23_5d`)**:
Given ANY `R : Regular23HandleCobordism5D` with smooth regular `(belt, att)` realizing `R.loTube`
and `R.hiTube` at arbitrary positive scales `cS i, cT j ≤ 1/2`, shrinks BOTH halves simultaneously
so that the new `(R', belt', att')` satisfies:
1. `R'.C = R.C` and `R'.lo.collarLoHomeo.symm (x, 0) = R.lo.collarLoHomeo.symm (x, 0)` (preserving `bot_eq`),
2. `(belt' i).core = (belt i).core` and `(att' j).core = (att j).core` (and identical `annularLocalCoreMap4D`),
3. Uniform `cS' = cT' = 1 / 2`: `R'.loTube i (u, θ) = (belt' i).framing (θ, (1/2) • u)` and
   `R'.hiTube j (θ, w) = (att' j).framing (θ, (1/2) • w)`,
4. `Function.Injective (belt' i).framing`, `Function.Injective (att' j).framing`,
   `LocallyFinite` and pairwise disjointness of `Set.range (belt' i).framing` / `Set.range (att' j).framing`,
5. All-`v` bijective `fderiv` (`annularSphereLocalFramedMap4D`) for EVERY `(θ, v) ∈ S² × D²`,
6. `Set.range (R'.loTube i) ⊆ Set.range (R.loTube i)` and `Set.range (R'.hiTube j) ⊆ Set.range (R.hiTube j)`. -/
theorem exists_shrunk_allV_bij_regular23_5d
    {W M₀ M_mid M₁ ι κ : Type}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (belt : ι → AnnularCInfFramedSphere M_mid ∅)
    (att : κ → AnnularCInfFramedSphere M_mid ∅)
    (hbelt_reg : ∀ i, (belt i).IsRegular)
    (hatt_reg : ∀ j, (att j).IsRegular)
    (cS : ι → ℝ) (hcS_pos : ∀ i, 0 < cS i) (hcS_le : ∀ i, cS i ≤ 1 / 2)
    (cT : κ → ℝ) (hcT_pos : ∀ j, 0 < cT j) (hcT_le : ∀ j, cT j ≤ 1 / 2)
    (hloTube_eq : ∀ (i : ι) (u : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3),
      R.loTube i (u, θ) = (belt i).framing (θ, ⟨cS i • u.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcS_pos i)]
        have hu : ‖u.1‖ ≤ 2 := mem_closedBall_zero_iff.mp u.2
        nlinarith only [hu, hcS_pos i, hcS_le i]⟩))
    (hhiTube_eq : ∀ (j : κ) (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2),
      R.hiTube j (θ, w) = (att j).framing (θ, ⟨cT j • w.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcT_pos j)]
        have hw : ‖w.1‖ ≤ 2 := mem_closedBall_zero_iff.mp w.2
        nlinarith only [hw, hcT_pos j, hcT_le j]⟩)) :
    ∃ (R' : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
      (belt' : ι → AnnularCInfFramedSphere M_mid ∅)
      (att' : κ → AnnularCInfFramedSphere M_mid ∅),
      R'.C = R.C ∧
      (∀ x : M₀,
        (R'.lo.collarLoHomeo.symm (x, ⟨0, le_rfl, by norm_num⟩)).1.1 =
          (R.lo.collarLoHomeo.symm (x, ⟨0, le_rfl, by norm_num⟩)).1.1) ∧
      (∀ i, (belt' i).core = (belt i).core) ∧
      (∀ j, (att' j).core = (att j).core) ∧
      (∀ i θ, annularLocalCoreMap4D (belt' i) θ = annularLocalCoreMap4D (belt i) θ) ∧
      (∀ j θ, annularLocalCoreMap4D (att' j) θ = annularLocalCoreMap4D (att j) θ) ∧
      (∀ (i : ι) (u : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3),
        R'.loTube i (u, θ) = (belt' i).framing (θ, ⟨(1 / 2 : ℝ) • u.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          have hu : ‖u.1‖ ≤ 2 := mem_closedBall_zero_iff.mp u.2; linarith⟩)) ∧
      (∀ (j : κ) (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2),
        R'.hiTube j (θ, w) = (att' j).framing (θ, ⟨(1 / 2 : ℝ) • w.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          have hw : ‖w.1‖ ≤ 2 := mem_closedBall_zero_iff.mp w.2; linarith⟩)) ∧
      (∀ i, Function.Injective (belt' i).framing) ∧
      (∀ j, Function.Injective (att' j).framing) ∧
      LocallyFinite (fun i => Set.range (belt' i).framing) ∧
      LocallyFinite (fun j => Set.range (att' j).framing) ∧
      Pairwise (Disjoint on fun i => Set.range (belt' i).framing) ∧
      Pairwise (Disjoint on fun j => Set.range (att' j).framing) ∧
      (∀ (i : ι) (θ : SphereS2) (v : ClosedD2),
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 ((belt' i).framing (θ, v)) ∘ annularSphereLocalFramedMap4D (belt' i) θ)
            (euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1)))) ∧
      (∀ (j : κ) (θ : SphereS2) (v : ClosedD2),
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 ((att' j).framing (θ, v)) ∘ annularSphereLocalFramedMap4D (att' j) θ)
            (euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1)))) ∧
      (∀ i, Set.range (R'.loTube i) ⊆ Set.range (R.loTube i)) ∧
      (∀ j, Set.range (R'.hiTube j) ⊆ Set.range (R.hiTube j)) := by
  classical
  -- Choose uniform all-`v` bijectivity radii `ρS i` and `ρT j` from Theorem 1.
  choose ρS hρS_pos hρS_half hρS_bij using fun i => (belt i).exists_allV_bijective_radius (hbelt_reg i)
  choose ρT hρT_pos hρT_half hρT_bij using fun j => (att j).exists_allV_bijective_radius (hatt_reg j)
  -- Pick shrinking ratios `sS i, sT j ∈ (0, 1/2]` so `rS i := 2 * cS i * sS i ≤ ρS i` and `rT j := 2 * cT j * sT j ≤ ρT j`.
  let sS : ι → ℝ := fun i => min (1 / 2) (ρS i / (2 * cS i))
  have hsS_pos : ∀ i, 0 < sS i := fun i =>
    lt_min (by norm_num) (div_pos (hρS_pos i) (by linarith [hcS_pos i]))
  have hsS_le : ∀ i, sS i ≤ 1 / 2 := fun i => min_le_left _ _
  let rS : ι → ℝ := fun i => 2 * cS i * sS i
  have hrS_pos : ∀ i, 0 < rS i := fun i => mul_pos (by linarith [hcS_pos i]) (hsS_pos i)
  have hrS_le : ∀ i, rS i ≤ ρS i := fun i => by
    have hle : sS i ≤ ρS i / (2 * cS i) := min_le_right _ _
    have h2c : 0 < 2 * cS i := by linarith [hcS_pos i]
    have hmul := (le_div_iff₀ h2c).mp hle
    dsimp only [rS]; linarith
  let sT : κ → ℝ := fun j => min (1 / 2) (ρT j / (2 * cT j))
  have hsT_pos : ∀ j, 0 < sT j := fun j =>
    lt_min (by norm_num) (div_pos (hρT_pos j) (by linarith [hcT_pos j]))
  have hsT_le : ∀ j, sT j ≤ 1 / 2 := fun j => min_le_left _ _
  let rT : κ → ℝ := fun j => 2 * cT j * sT j
  have hrT_pos : ∀ j, 0 < rT j := fun j => mul_pos (by linarith [hcT_pos j]) (hsT_pos j)
  have hrT_le : ∀ j, rT j ≤ ρT j := fun j => by
    have hle : sT j ≤ ρT j / (2 * cT j) := min_le_right _ _
    have h2c : 0 < 2 * cT j := by linarith [hcT_pos j]
    have hmul := (le_div_iff₀ h2c).mp hle
    dsimp only [rT]; linarith
  -- Construct shrunken cobordism `R₁` (lower shrunk) and `R'` (both halves shrunk) and spheres `(belt', att')`.
  let R₁ := shrinkLower2Handles_5d R Set.univ sS hsS_pos hsS_le
  let R' := shrinkUpper3Handles_5d R₁ Set.univ sT hsT_pos hsT_le
  let belt' : ι → AnnularCInfFramedSphere M_mid ∅ := fun i =>
    (belt i).shiftFrameStep2 0 (rS i) (hrS_pos i) (by rw [norm_zero, zero_add]; linarith [hrS_le i, hρS_half i])
  let att' : κ → AnnularCInfFramedSphere M_mid ∅ := fun j =>
    (att j).shiftFrameStep2 0 (rT j) (hrT_pos j) (by rw [norm_zero, zero_add]; linarith [hrT_le j, hρT_half j])
  have hloTube' : ∀ (i : ι) (u : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3),
      R'.loTube i (u, θ) = (belt' i).framing (θ, ⟨(1 / 2 : ℝ) • u.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hu : ‖u.1‖ ≤ 2 := mem_closedBall_zero_iff.mp u.2; linarith⟩) := fun i u θ => by
    change R₁.loTube i (u, θ) = _
    rw [shrinkLower2Handles_5d_loTube_mem R Set.univ sS hsS_pos hsS_le (mem_univ i) u θ, hloTube_eq i]
    change (belt i).framing (θ, ⟨cS i • (sS i • u.1), _⟩) =
      (belt i).framing (θ, ⟨0 + rS i • ((1 / 2 : ℝ) • u.1), _⟩)
    congr 2; apply Subtype.ext; dsimp only
    rw [zero_add, smul_smul, smul_smul]; congr 1; dsimp only [rS]; ring
  have hhiTube' : ∀ (j : κ) (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2),
      R'.hiTube j (θ, w) = (att' j).framing (θ, ⟨(1 / 2 : ℝ) • w.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hw : ‖w.1‖ ≤ 2 := mem_closedBall_zero_iff.mp w.2; linarith⟩) := fun j θ w => by
    rw [shrinkUpper3Handles_5d_hiTube_mem R₁ Set.univ sT hsT_pos hsT_le (mem_univ j) θ w]
    change R.hiTube j (θ, ⟨sT j • w.1, _⟩) = _
    rw [hhiTube_eq j]
    change (att j).framing (θ, ⟨cT j • (sT j • w.1), _⟩) =
      (att j).framing (θ, ⟨0 + rT j • ((1 / 2 : ℝ) • w.1), _⟩)
    congr 2; apply Subtype.ext; dsimp only
    rw [zero_add, smul_smul, smul_smul]; congr 1; dsimp only [rT]; ring
  have hrange_belt' : ∀ i, Set.range (belt' i).framing = Set.range (R'.loTube i) := fun i => by
    ext m; constructor
    · rintro ⟨⟨θ, v⟩, rfl⟩
      let u : Metric.closedBall (0 : Euc 2) 2 := ⟨(2 : ℝ) • v.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [mem_closedBall_zero_iff.mp v.2]⟩
      refine ⟨(u, θ), ?_⟩
      rw [hloTube' i u θ]
      congr 2; apply Subtype.ext; change (1 / 2 : ℝ) • ((2 : ℝ) • v.1) = v.1
      rw [smul_smul]; norm_num
    · rintro ⟨⟨u, θ⟩, rfl⟩
      rw [hloTube' i u θ]; exact ⟨_, rfl⟩
  have hrange_att' : ∀ j, Set.range (att' j).framing = Set.range (R'.hiTube j) := fun j => by
    ext m; constructor
    · rintro ⟨⟨θ, v⟩, rfl⟩
      let w : Metric.closedBall (0 : Euc 2) 2 := ⟨(2 : ℝ) • v.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [mem_closedBall_zero_iff.mp v.2]⟩
      refine ⟨(θ, w), ?_⟩
      rw [hhiTube' j θ w]
      congr 2; apply Subtype.ext; change (1 / 2 : ℝ) • ((2 : ℝ) • v.1) = v.1
      rw [smul_smul]; norm_num
    · rintro ⟨⟨θ, w⟩, rfl⟩
      rw [hhiTube' j θ w]; exact ⟨_, rfl⟩
  refine ⟨R', belt', att', rfl,
    fun x => congrArg Subtype.val (shrinkLower2Handles_5d_collarLo_zero R Set.univ sS hsS_pos hsS_le x),
    fun i => (belt i).shiftFrame_zero_coreStep2 (rS i) (hrS_pos i) _,
    fun j => (att j).shiftFrame_zero_coreStep2 (rT j) (hrT_pos j) _,
    fun i θ => (belt i).shiftFrame_zero_localCoreMapStep2 (rS i) (hrS_pos i) _ θ,
    fun j θ => (att j).shiftFrame_zero_localCoreMapStep2 (rT j) (hrT_pos j) _ θ,
    hloTube', hhiTube', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `Function.Injective (belt' i).framing` via `R'.injective_loTube i`
    intro i p₁ p₂ hEq
    let u₁ : Metric.closedBall (0 : Euc 2) 2 := ⟨(2 : ℝ) • p₁.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [mem_closedBall_zero_iff.mp p₁.2.2]⟩
    let u₂ : Metric.closedBall (0 : Euc 2) 2 := ⟨(2 : ℝ) • p₂.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [mem_closedBall_zero_iff.mp p₂.2.2]⟩
    have ht1 : R'.loTube i (u₁, p₁.1) = (belt' i).framing p₁ := by
      rw [hloTube' i u₁ p₁.1]; congr 1; apply Prod.ext
      · rfl
      · apply Subtype.ext; change (1 / 2 : ℝ) • ((2 : ℝ) • p₁.2.1) = p₁.2.1; rw [smul_smul]; norm_num
    have ht2 : R'.loTube i (u₂, p₂.1) = (belt' i).framing p₂ := by
      rw [hloTube' i u₂ p₂.1]; congr 1; apply Prod.ext
      · rfl
      · apply Subtype.ext; change (1 / 2 : ℝ) • ((2 : ℝ) • p₂.2.1) = p₂.2.1; rw [smul_smul]; norm_num
    have h := R'.injective_loTube i (ht1.trans (hEq.trans ht2.symm))
    exact Prod.ext (Prod.mk.inj h).2
      (Subtype.ext (smul_right_injective (Euc 2) (by norm_num : (2 : ℝ) ≠ 0)
        (congrArg Subtype.val (Prod.mk.inj h).1)))
  · -- `Function.Injective (att' j).framing` via `R'.injective_hiTube j`
    intro j p₁ p₂ hEq
    let w₁ : Metric.closedBall (0 : Euc 2) 2 := ⟨(2 : ℝ) • p₁.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [mem_closedBall_zero_iff.mp p₁.2.2]⟩
    let w₂ : Metric.closedBall (0 : Euc 2) 2 := ⟨(2 : ℝ) • p₂.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [mem_closedBall_zero_iff.mp p₂.2.2]⟩
    have ht1 : R'.hiTube j (p₁.1, w₁) = (att' j).framing p₁ := by
      rw [hhiTube' j p₁.1 w₁]; congr 1; apply Prod.ext
      · rfl
      · apply Subtype.ext; change (1 / 2 : ℝ) • ((2 : ℝ) • p₁.2.1) = p₁.2.1; rw [smul_smul]; norm_num
    have ht2 : R'.hiTube j (p₂.1, w₂) = (att' j).framing p₂ := by
      rw [hhiTube' j p₂.1 w₂]; congr 1; apply Prod.ext
      · rfl
      · apply Subtype.ext; change (1 / 2 : ℝ) • ((2 : ℝ) • p₂.2.1) = p₂.2.1; rw [smul_smul]; norm_num
    have h := R'.injective_hiTube j (ht1.trans (hEq.trans ht2.symm))
    exact Prod.ext (Prod.mk.inj h).1
      (Subtype.ext (smul_right_injective (Euc 2) (by norm_num : (2 : ℝ) ≠ 0)
        (congrArg Subtype.val (Prod.mk.inj h).2)))
  · exact R'.locallyFinite_loTube.subset fun i => (hrange_belt' i).le
  · exact R'.locallyFinite_hiTube.subset fun j => (hrange_att' j).le
  · intro i₁ i₂ hne; change Disjoint (Set.range (belt' i₁).framing) (Set.range (belt' i₂).framing)
    rw [hrange_belt' i₁, hrange_belt' i₂]; exact R'.disjoint_loTube hne
  · intro j₁ j₂ hne; change Disjoint (Set.range (att' j₁).framing) (Set.range (att' j₂).framing)
    rw [hrange_att' j₁, hrange_att' j₂]; exact R'.disjoint_hiTube hne
  · intro i θ v
    exact hρS_bij i 0 (rS i) (hrS_pos i) (by simpa using hrS_le i) θ v
  · intro j θ v
    exact hρT_bij j 0 (rT j) (hrT_pos j) (by simpa using hrT_le j) θ v
  · intro i; rintro _ ⟨⟨u, θ⟩, rfl⟩
    change R₁.loTube i (u, θ) ∈ _
    rw [shrinkLower2Handles_5d_loTube_mem R Set.univ sS hsS_pos hsS_le (mem_univ i) u θ]
    exact ⟨_, rfl⟩
  · intro j; rintro _ ⟨⟨θ, w⟩, rfl⟩
    rw [shrinkUpper3Handles_5d_hiTube_mem R₁ Set.univ sT hsT_pos hsT_le (mem_univ j) θ w]
    exact ⟨_, rfl⟩

end Part2CobordismShrinking

/-! ## Part 3 — 2D Radial Shift Isotopy (Support `‖w‖ < 4 / 5`), Peeled-Slice Lift & Exact Slab Control -/

section Part3RadialShiftIsotopy

/-- Piecewise-linear radial cutoff on `ℝ`: equals `1` on `r ≤ 1 / 4`, `0` on `r ≥ 4 / 5`,
with Lipschitz constant `20 / 11`. -/
def radialCutoff45 (r : ℝ) : ℝ :=
  max 0 (min 1 ((4 / 5 - r) / (11 / 20)))

lemma continuous_radialCutoff45 : Continuous radialCutoff45 :=
  continuous_const.max (continuous_const.min ((continuous_const.sub continuous_id).div_const _))

lemma radialCutoff45_bounds (r : ℝ) : 0 ≤ radialCutoff45 r ∧ radialCutoff45 r ≤ 1 := by
  unfold radialCutoff45
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma radialCutoff45_of_le (r : ℝ) (hr : r ≤ 1 / 4) : radialCutoff45 r = 1 := by
  unfold radialCutoff45
  have hge : 1 ≤ (4 / 5 - r) / (11 / 20) := by linarith
  rw [min_eq_left hge, max_eq_right zero_le_one]

lemma radialCutoff45_of_ge (r : ℝ) (hr : 4 / 5 ≤ r) : radialCutoff45 r = 0 := by
  unfold radialCutoff45
  have hle : (4 / 5 - r) / (11 / 20) ≤ 0 := by linarith
  have hmin : min 1 ((4 / 5 - r) / (11 / 20)) ≤ 0 := le_trans (min_le_right _ _) hle
  exact max_eq_left hmin

lemma radialCutoff45_lip (r₁ r₂ : ℝ) :
    |radialCutoff45 r₁ - radialCutoff45 r₂| ≤ (20 / 11 : ℝ) * |r₁ - r₂| := by
  have hclamp : ∀ a b : ℝ, |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := fun a b => by
    rw [abs_le]
    constructor <;> simp only [max_def, min_def] <;> split_ifs <;>
      linarith [neg_abs_le (a - b), le_abs_self (a - b)]
  have h1 := hclamp ((4 / 5 - r₁) / (11 / 20)) ((4 / 5 - r₂) / (11 / 20))
  have h2 : |(4 / 5 - r₁) / (11 / 20) - (4 / 5 - r₂) / (11 / 20)| = (20 / 11 : ℝ) * |r₁ - r₂| := by
    have heq : (4 / 5 - r₁) / (11 / 20) - (4 / 5 - r₂) / (11 / 20) = -(20 / 11 : ℝ) * (r₁ - r₂) := by ring
    rw [heq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 20 / 11)]
  exact h2 ▸ h1

/-- Explicit 2D radial translation formula `w ↦ w + t • radialCutoff45 ‖w‖ • w₀`. -/
def ballShift45Fun (w₀ : Euc 2) (t : unitInterval) (w : Euc 2) : Euc 2 :=
  w + (t.1 * radialCutoff45 ‖w‖) • w₀

lemma ballShift45Fun_pert_lip {w₀ : Euc 2} (hw₀ : ‖w₀‖ ≤ 1 / 4) (t : unitInterval) (w₁ w₂ : Euc 2) :
    ‖(t.1 * radialCutoff45 ‖w₁‖) • w₀ - (t.1 * radialCutoff45 ‖w₂‖) • w₀‖ ≤ (1 / 2 : ℝ) * ‖w₁ - w₂‖ := by
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  have hsub : t.1 * radialCutoff45 ‖w₁‖ - t.1 * radialCutoff45 ‖w₂‖ =
      t.1 * (radialCutoff45 ‖w₁‖ - radialCutoff45 ‖w₂‖) := by ring
  rw [hsub, abs_mul, abs_of_nonneg t.2.1]
  have h1 : |radialCutoff45 ‖w₁‖ - radialCutoff45 ‖w₂‖| ≤ (20 / 11 : ℝ) * ‖w₁ - w₂‖ :=
    le_trans (radialCutoff45_lip ‖w₁‖ ‖w₂‖)
      (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le w₁ w₂) (by norm_num))
  have h2 : t.1 * |radialCutoff45 ‖w₁‖ - radialCutoff45 ‖w₂‖| ≤ (20 / 11 : ℝ) * ‖w₁ - w₂‖ :=
    calc t.1 * |radialCutoff45 ‖w₁‖ - radialCutoff45 ‖w₂‖|
        ≤ 1 * |radialCutoff45 ‖w₁‖ - radialCutoff45 ‖w₂‖| :=
          mul_le_mul_of_nonneg_right t.2.2 (abs_nonneg _)
      _ = |radialCutoff45 ‖w₁‖ - radialCutoff45 ‖w₂‖| := one_mul _
      _ ≤ (20 / 11 : ℝ) * ‖w₁ - w₂‖ := h1
  nlinarith [norm_nonneg w₀, norm_nonneg (w₁ - w₂)]

lemma ballShift45Fun_norm_lt {w₀ : Euc 2} (hw₀ : ‖w₀‖ ≤ 1 / 4) (t : unitInterval) {w : Euc 2}
    (hw : ‖w‖ < 4 / 5) : ‖ballShift45Fun w₀ t w‖ < 4 / 5 := by
  have hcut := radialCutoff45_bounds ‖w‖
  have hnorm : ‖ballShift45Fun w₀ t w‖ ≤ ‖w‖ + t.1 * radialCutoff45 ‖w‖ * ‖w₀‖ := by
    calc ‖w + (t.1 * radialCutoff45 ‖w‖) • w₀‖
        ≤ ‖w‖ + ‖(t.1 * radialCutoff45 ‖w‖) • w₀‖ := norm_add_le _ _
      _ = ‖w‖ + t.1 * radialCutoff45 ‖w‖ * ‖w₀‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg t.2.1 hcut.1)]
  by_cases h14 : ‖w‖ ≤ 1 / 4
  · have hmul : t.1 * radialCutoff45 ‖w‖ * ‖w₀‖ ≤ 1 / 4 := by
      have : t.1 * radialCutoff45 ‖w‖ ≤ 1 := by nlinarith [t.2.1, t.2.2, hcut.1, hcut.2]
      nlinarith [norm_nonneg w₀, mul_nonneg t.2.1 hcut.1]
    linarith
  · push Not at h14
    have hcut_le : radialCutoff45 ‖w‖ ≤ (4 / 5 - ‖w‖) / (11 / 20) := by
      unfold radialCutoff45
      exact max_le (by linarith) (min_le_right _ _)
    have hmul : t.1 * radialCutoff45 ‖w‖ * ‖w₀‖ ≤ (5 / 11 : ℝ) * (4 / 5 - ‖w‖) := by
      have ht : t.1 * radialCutoff45 ‖w‖ ≤ (4 / 5 - ‖w‖) / (11 / 20) :=
        calc t.1 * radialCutoff45 ‖w‖ ≤ 1 * radialCutoff45 ‖w‖ := mul_le_mul_of_nonneg_right t.2.2 hcut.1
          _ = radialCutoff45 ‖w‖ := one_mul _
          _ ≤ (4 / 5 - ‖w‖) / (11 / 20) := hcut_le
      nlinarith [norm_nonneg w₀, mul_nonneg t.2.1 hcut.1]
    linarith

lemma ballShift45Fun_fixes_outer (w₀ : Euc 2) (t : unitInterval) {w : Euc 2} (hw : 4 / 5 ≤ ‖w‖) :
    ballShift45Fun w₀ t w = w := by
  simp [ballShift45Fun, radialCutoff45_of_ge ‖w‖ hw]

lemma ballShift45Fun_mem_closedBall {w₀ : Euc 2} (hw₀ : ‖w₀‖ ≤ 1 / 4) (t : unitInterval)
    {w : Euc 2} (hw : w ∈ Metric.closedBall (0 : Euc 2) 2) :
    ballShift45Fun w₀ t w ∈ Metric.closedBall (0 : Euc 2) 2 := by
  by_cases hlt : ‖w‖ < 4 / 5
  · rw [mem_closedBall_zero_iff]; linarith [ballShift45Fun_norm_lt hw₀ t hlt]
  · rw [ballShift45Fun_fixes_outer w₀ t (not_lt.mp hlt)]; exact hw

lemma ballShift45Fun_bijective {w₀ : Euc 2} (hw₀ : ‖w₀‖ ≤ 1 / 4) (t : unitInterval) :
    Function.Bijective (ballShift45Fun w₀ t) := by
  constructor
  · intro w₁ w₂ hEq
    have hsub : w₁ - w₂ =
        -((t.1 * radialCutoff45 ‖w₁‖) • w₀ - (t.1 * radialCutoff45 ‖w₂‖) • w₀) := by
      unfold ballShift45Fun at hEq
      ext i
      have hi := congrArg (fun z : Euc 2 => z i) hEq
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    have hle : ‖w₁ - w₂‖ ≤ (1 / 2 : ℝ) * ‖w₁ - w₂‖ := by
      calc ‖w₁ - w₂‖ = ‖(t.1 * radialCutoff45 ‖w₁‖) • w₀ - (t.1 * radialCutoff45 ‖w₂‖) • w₀‖ := by
            rw [hsub, norm_neg]
        _ ≤ (1 / 2 : ℝ) * ‖w₁ - w₂‖ := ballShift45Fun_pert_lip hw₀ t w₁ w₂
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (w₁ - w₂)]))
  · intro y
    let T : Euc 2 → Euc 2 := fun w => y - (t.1 * radialCutoff45 ‖w‖) • w₀
    have hT : ContractingWith (⟨1 / 2, by norm_num⟩ : NNReal) T := by
      refine ⟨NNReal.coe_lt_coe.mp (show (1 / 2 : ℝ) < 1 by norm_num),
        LipschitzWith.of_dist_le_mul fun w₁ w₂ => ?_⟩
      change dist (y - (t.1 * radialCutoff45 ‖w₁‖) • w₀) (y - (t.1 * radialCutoff45 ‖w₂‖) • w₀) ≤
        (1 / 2 : ℝ) * dist w₁ w₂
      rw [dist_eq_norm, dist_eq_norm]
      have hs : (y - (t.1 * radialCutoff45 ‖w₁‖) • w₀) - (y - (t.1 * radialCutoff45 ‖w₂‖) • w₀) =
          -((t.1 * radialCutoff45 ‖w₁‖) • w₀ - (t.1 * radialCutoff45 ‖w₂‖) • w₀) := by abel
      rw [hs, norm_neg]
      exact ballShift45Fun_pert_lip hw₀ t w₁ w₂
    refine ⟨hT.fixedPoint T, ?_⟩
    have hfp : T (hT.fixedPoint T) = hT.fixedPoint T := hT.fixedPoint_isFixedPt
    dsimp only [T] at hfp
    unfold ballShift45Fun
    ext i
    have hi := congrArg (fun z : Euc 2 => z i) hfp
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
    linarith

/-- **2D Ball Radial Translation Isotopy (`ballShiftIsotopy45`)**:
Jointly continuous isotopy of `closedBall (0 : Euc 2) 2` starting at `id`, supported strictly inside
`‖w‖ < 4 / 5` (fixing `‖w‖ ≥ 4 / 5` pointwise for all `t`), and satisfying
`(ballShiftIsotopy45 w₀ hw₀).homeo 1 w = w + w₀` on `‖w‖ ≤ 1 / 4`! -/
def ballShiftIsotopy45 (w₀ : Euc 2) (hw₀ : ‖w₀‖ ≤ 1 / 4) :
    GlobalIsotopy (Metric.closedBall (0 : Euc 2) 2) := by
  haveI : CompactSpace (Metric.closedBall (0 : Euc 2) 2) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 2)
  let fwd : unitInterval × Metric.closedBall (0 : Euc 2) 2 →
      unitInterval × Metric.closedBall (0 : Euc 2) 2 :=
    fun p => (p.1, ⟨ballShift45Fun w₀ p.1 p.2.1, ballShift45Fun_mem_closedBall hw₀ p.1 p.2.2⟩)
  have hfwd_cont : Continuous fwd :=
    continuous_fst.prodMk
      (((continuous_subtype_val.comp continuous_snd).add
        (((continuous_subtype_val.comp continuous_fst).mul
          (continuous_radialCutoff45.comp (continuous_subtype_val.comp continuous_snd).norm)).smul
          continuous_const)).subtype_mk _)
  have hfwd_bij : Function.Bijective fwd := by
    constructor
    · intro p₁ p₂ hEq
      have ht : p₁.1 = p₂.1 := (congrArg Prod.fst hEq : (fwd p₁).1 = (fwd p₂).1)
      have hw : ballShift45Fun w₀ p₁.1 p₁.2.1 = ballShift45Fun w₀ p₂.1 p₂.2.1 :=
        congrArg (fun q => q.2.1) hEq
      rw [ht] at hw
      exact Prod.ext ht (Subtype.ext ((ballShift45Fun_bijective hw₀ p₂.1).1 hw))
    · intro q
      obtain ⟨w, hw⟩ := (ballShift45Fun_bijective hw₀ q.1).2 q.2.1
      have hw_mem : w ∈ Metric.closedBall (0 : Euc 2) 2 := by
        by_cases hlt : ‖w‖ < 4 / 5
        · rw [mem_closedBall_zero_iff]; linarith
        · rw [ballShift45Fun_fixes_outer w₀ q.1 (not_lt.mp hlt)] at hw
          exact hw ▸ q.2.2
      exact ⟨(q.1, ⟨w, hw_mem⟩), Prod.ext rfl (Subtype.ext hw)⟩
  let E : (unitInterval × Metric.closedBall (0 : Euc 2) 2) ≃ₜ
      (unitInterval × Metric.closedBall (0 : Euc 2) 2) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fwd hfwd_bij) hfwd_cont
  have hE_fst : ∀ p, (E p).1 = p.1 := fun _ => rfl
  have hE_symm_fst : ∀ p, (E.symm p).1 = p.1 := fun p => by
    have h := hE_fst (E.symm p); rw [E.apply_symm_apply] at h; exact h.symm
  exact
    { homeo := fun t =>
        { toFun := fun w => (E (t, w)).2
          invFun := fun w => (E.symm (t, w)).2
          left_inv := fun w => by
            dsimp only
            have h1 : E (t, w) = (t, (E (t, w)).2) := Prod.ext (hE_fst (t, w)) rfl
            rw [← h1, E.symm_apply_apply]
          right_inv := fun w => by
            dsimp only
            have h1 : E.symm (t, w) = (t, (E.symm (t, w)).2) := Prod.ext (hE_symm_fst (t, w)) rfl
            rw [← h1, E.apply_symm_apply]
          continuous_toFun := continuous_snd.comp (E.continuous.comp (continuous_const.prodMk continuous_id))
          continuous_invFun := continuous_snd.comp (E.symm.continuous.comp (continuous_const.prodMk continuous_id)) }
      homeo_zero := Homeomorph.ext fun w => Subtype.ext (by
        change ballShift45Fun w₀ 0 w.1 = w.1
        simp [ballShift45Fun])
      continuous_fwd := continuous_snd.comp E.continuous
      continuous_bwd := continuous_snd.comp E.symm.continuous }

lemma ballShiftIsotopy45_apply (w₀ : Euc 2) (hw₀ : ‖w₀‖ ≤ 1 / 4) (t : unitInterval)
    (w : Metric.closedBall (0 : Euc 2) 2) :
    ((ballShiftIsotopy45 w₀ hw₀).homeo t w).1 = ballShift45Fun w₀ t w.1 := rfl

lemma ballShiftIsotopy45_apply_inner (w₀ : Euc 2) (hw₀ : ‖w₀‖ ≤ 1 / 4)
    (w : Metric.closedBall (0 : Euc 2) 2) (hw : ‖w.1‖ ≤ 1 / 4) :
    ((ballShiftIsotopy45 w₀ hw₀).homeo 1 w).1 = w.1 + w₀ := by
  rw [ballShiftIsotopy45_apply]
  unfold ballShift45Fun
  rw [radialCutoff45_of_le ‖w.1‖ hw]
  simp

lemma ballShiftIsotopy45_fixes_outer (w₀ : Euc 2) (hw₀ : ‖w₀‖ ≤ 1 / 4) (t : unitInterval)
    (w : Metric.closedBall (0 : Euc 2) 2) (hw : 4 / 5 ≤ ‖w.1‖) :
    (ballShiftIsotopy45 w₀ hw₀).homeo t w = w :=
  Subtype.ext (ballShift45Fun_fixes_outer w₀ t hw)

lemma ballShiftIsotopy45_symm_fixes_outer (w₀ : Euc 2) (hw₀ : ‖w₀‖ ≤ 1 / 4) (t : unitInterval)
    (w : Metric.closedBall (0 : Euc 2) 2) (hw : 4 / 5 ≤ ‖w.1‖) :
    ((ballShiftIsotopy45 w₀ hw₀).homeo t).symm w = w := by
  apply ((ballShiftIsotopy45 w₀ hw₀).homeo t).injective
  rw [((ballShiftIsotopy45 w₀ hw₀).homeo t).apply_symm_apply, ballShiftIsotopy45_fixes_outer w₀ hw₀ t w hw]

lemma ballShiftIsotopy45_norm_lt_iff (w₀ : Euc 2) (hw₀ : ‖w₀‖ ≤ 1 / 4) (t : unitInterval)
    (w : Metric.closedBall (0 : Euc 2) 2) :
    ‖((ballShiftIsotopy45 w₀ hw₀).homeo t w).1‖ < 4 / 5 ↔ ‖w.1‖ < 4 / 5 := by
  constructor
  · intro hlt; by_contra hge; push Not at hge
    rw [ballShiftIsotopy45_fixes_outer w₀ hw₀ t w hge] at hlt; linarith
  · intro hlt; exact ballShift45Fun_norm_lt hw₀ t hlt

lemma ballShiftIsotopy45_symm_norm_lt_iff (w₀ : Euc 2) (hw₀ : ‖w₀‖ ≤ 1 / 4) (t : unitInterval)
    (w : Metric.closedBall (0 : Euc 2) 2) :
    ‖(((ballShiftIsotopy45 w₀ hw₀).homeo t).symm w).1‖ < 4 / 5 ↔ ‖w.1‖ < 4 / 5 := by
  have h := ballShiftIsotopy45_norm_lt_iff w₀ hw₀ t (((ballShiftIsotopy45 w₀ hw₀).homeo t).symm w)
  rw [((ballShiftIsotopy45 w₀ hw₀).homeo t).apply_symm_apply] at h
  exact h.symm

/-- Canonical homeomorphism `M_mid ≃ₜ UpperHalfPeeledSlice H Set.univ` via `H.hi.botEmb`! -/
def peeledSliceHomeoUniv
    {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ) :
    M_mid ≃ₜ UpperHalfPeeledSlice H Set.univ := by
  have hDom :
      ((⋃ b : {b : κ // b ∉ (Set.univ : Set κ)},
        (fun q : ModelAttach3 => (H.hi.attach3 b.1 q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_mid) =
      Set.univ := by
    ext m; simp only [mem_compl_iff, mem_iUnion, mem_univ, iff_true, not_exists]
    intro b; exact False.elim (b.2 (mem_univ b.1))
  have hCod :
      ((Subtype.val ⁻¹' ((fun m₁ : M₁ => (H.hi.collarHiHomeo.symm (m₁, 0)).1) ''
        (⋃ b : {b : κ // b ∉ (Set.univ : Set κ)}, H.hiBelt3 b.1 '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})))ᶜ :
        Set (UpperHalfPeeledSlice H Set.univ)) = Set.univ := by
    ext z; simp only [mem_compl_iff, mem_preimage, mem_image, mem_iUnion, mem_univ, iff_true, not_exists]
    rintro m₁ ⟨⟨b, _⟩, _⟩; exact False.elim (b.2 (mem_univ b.1))
  exact (((Homeomorph.Set.univ M_mid).symm.trans (Homeomorph.setCongr hDom.symm)).trans
    (botEmbPeeledDomHomeo H Set.univ)).trans ((Homeomorph.setCongr hCod).trans (Homeomorph.Set.univ _))

lemma peeledSliceHomeoUniv_val
    {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (m : M_mid) :
    (peeledSliceHomeoUniv H m).1 = H.hi.botEmb m := rfl

/-- Auxiliary pasted homeomorphism on `unitInterval × M_mid` for ANY family of boundary-fixing
2-disk isotopies `ψ : κ → GlobalIsotopy (Metric.closedBall (0 : Euc 2) 2)`. Keeping `ψ` abstract
prevents kernel `whnf` from unfolding concrete radial-cutoff contraction formulas. -/
private theorem exists_tubePaste_E_IM
    {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (ψ : κ → GlobalIsotopy (Metric.closedBall (0 : Euc 2) 2))
    (hψ_lt : ∀ j t w, ‖(((ψ j).homeo t).symm w).1‖ < 2 ↔ ‖w.1‖ < 2)
    (hψ_bdry : ∀ j t w, ‖w.1‖ = 2 → ((ψ j).homeo t).symm w = w) :
    ∃ E_IM : (unitInterval × M_mid) ≃ₜ (unitInterval × M_mid),
      (∀ (t : unitInterval) (j : κ) (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2),
        E_IM (t, H.hiTube j (θ, w)) =
          (t, H.hiTube j (θ, ((ψ j).homeo t).symm w))) ∧
      (∀ (t : unitInterval) (m : M_mid),
        (∀ j, m ∉ Set.range (H.hiTube j)) → E_IM (t, m) = (t, m)) := by
  have : CompactSpace (unitSphere 3) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace (Metric.closedBall (0 : Euc 2) 2) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 2)
  let K_IM : κ → Set (unitInterval × M_mid) := fun j => Set.univ ×ˢ Set.range (H.hiTube j)
  let U_IM : κ → Set (unitInterval × M_mid) := fun j => Set.univ ×ˢ (H.hiTube j '' {q | ‖q.2.1‖ < 2})
  have hK_cl : ∀ j, IsClosed (K_IM j) := fun j =>
    isClosed_univ.prod (isCompact_range (H.continuous_hiTube j)).isClosed
  have hU_op : ∀ j, IsOpen (U_IM j) := fun j =>
    isOpen_univ.prod (isOpen_hiTube_interior_4d (H.hiTube j) (H.continuous_hiTube j) (H.injective_hiTube j))
  have hUK : ∀ j, U_IM j ⊆ K_IM j := fun j _ ⟨ht, _, _, hq⟩ => ⟨ht, _, hq⟩
  have hK_lf : LocallyFinite K_IM :=
    (H.locallyFinite_hiTube.preimage_continuous continuous_snd).subset fun j p hp => hp.2
  have hK_disj : Pairwise (Disjoint on K_IM) := fun j₁ j₂ hne => by
    change Disjoint (K_IM j₁) (K_IM j₂)
    rw [Set.disjoint_left]; rintro p ⟨_, h1⟩ ⟨_, h2⟩
    exact Set.disjoint_left.mp (H.disjoint_hiTube hne) h1 h2
  -- Model block homeomorphism on `unitInterval × (S² × closedBall 0 2)`: `(t, θ, w) ↦ (t, θ, (ψ j)_t⁻¹ w)`.
  let eModel : ∀ j : κ,
      (unitInterval × (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2)) ≃ₜ
      (unitInterval × (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2)) := fun j =>
    { toFun := fun p => (p.1, p.2.1, ((ψ j).homeo p.1).symm p.2.2)
      invFun := fun p => (p.1, p.2.1, (ψ j).homeo p.1 p.2.2)
      left_inv := fun p => Prod.ext rfl (Prod.ext rfl (((ψ j).homeo p.1).apply_symm_apply _))
      right_inv := fun p => Prod.ext rfl (Prod.ext rfl (((ψ j).homeo p.1).symm_apply_apply _))
      continuous_toFun := continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        ((ψ j).continuous_bwd.comp
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
      continuous_invFun := continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        ((ψ j).continuous_fwd.comp
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))) }
  let eDom : ∀ j : κ, (unitInterval × (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2)) ≃ₜ K_IM j :=
    fun j => Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun p => ⟨(p.1, H.hiTube j p.2), trivial, ⟨p.2, rfl⟩⟩)
        ⟨fun _ _ h =>
          Prod.ext (congrArg (fun z => z.1.1) h) (H.injective_hiTube j (congrArg (fun z => z.1.2) h)),
         fun ⟨⟨t, m⟩, _, ⟨q, hq⟩⟩ => ⟨(t, q), Subtype.ext (Prod.ext rfl hq)⟩⟩)
      ((continuous_fst.prodMk ((H.continuous_hiTube j).comp continuous_snd)).subtype_mk _)
  let eBlock : ∀ j : κ, K_IM j ≃ₜ K_IM j := fun j =>
    ((eDom j).symm.trans (eModel j)).trans (eDom j)
  have hBlock_apply : ∀ j t θ w (hmem : (t, H.hiTube j (θ, w)) ∈ K_IM j),
      (eBlock j ⟨(t, H.hiTube j (θ, w)), hmem⟩).1 =
        (t, H.hiTube j (θ, ((ψ j).homeo t).symm w)) := fun j t θ w hmem => by
    have hsym : (eDom j).symm ⟨(t, H.hiTube j (θ, w)), hmem⟩ = (t, (θ, w)) := by
      apply (eDom j).injective; rw [(eDom j).apply_symm_apply]; rfl
    change (eDom j (eModel j ((eDom j).symm ⟨(t, H.hiTube j (θ, w)), hmem⟩))).1 = _
    rw [hsym]; rfl
  have hmaps : ∀ j (x : K_IM j), x.1 ∈ U_IM j ↔ (eBlock j x).1 ∈ U_IM j := fun j x => by
    rcases x with ⟨⟨t, m⟩, hx⟩
    rcases hx.2 with ⟨⟨θ, w⟩, hEq⟩
    dsimp only at hEq; subst hEq
    rw [hBlock_apply j t θ w hx]
    simp only [U_IM, mem_prod, mem_univ, true_and, (H.injective_hiTube j).mem_set_image, mem_ofPred_eq]
    exact (hψ_lt j t w).symm
  have hagree : ∀ j (x : unitInterval × M_mid) (hxK : x ∈ K_IM j) (hxOut : x ∈ (⋃ k, U_IM k)ᶜ),
      (eBlock j ⟨x, hxK⟩).1 = (Homeomorph.refl ((⋃ k, U_IM k)ᶜ : Set (unitInterval × M_mid)) ⟨x, hxOut⟩).1 := by
    rintro j ⟨t, m⟩ hxK hxOut
    rcases hxK.2 with ⟨⟨θ, w⟩, hEq⟩
    dsimp only at hEq; subst hEq
    rw [hBlock_apply j t θ w hxK]
    have hw2 : ‖w.1‖ = 2 := le_antisymm (mem_closedBall_zero_iff.mp w.2)
      (le_of_not_gt fun hlt => hxOut (mem_iUnion.mpr ⟨j, trivial, (θ, w), hlt, rfl⟩))
    rw [hψ_bdry j t w hw2]; rfl
  let E_IM : (unitInterval × M_mid) ≃ₜ (unitInterval × M_mid) :=
    blockPasteHomeo K_IM U_IM K_IM U_IM hK_cl hK_cl hU_op hU_op hUK hUK hK_lf hK_lf hK_disj hK_disj
      (Homeomorph.refl _) eBlock hmaps hagree
  exact ⟨E_IM,
    fun t j θ w => by
      have hxK : (t, H.hiTube j (θ, w)) ∈ K_IM j := ⟨trivial, ⟨(θ, w), rfl⟩⟩
      exact (blockPasteHomeo_apply_K (hK_closed := hK_cl) (hL_closed := hK_cl)
        (hU_open := hU_op) (hV_open := hU_op) (hUK := hUK) (hVL := hUK)
        (hK_lf := hK_lf) (hL_lf := hK_lf) (hK_disj := hK_disj) (hL_disj := hK_disj)
        (eOut := Homeomorph.refl _) (eBlock := eBlock) (hmaps_UV := hmaps) (hagree := hagree)
        hxK).trans (hBlock_apply j t θ w hxK),
    fun t m hm => by
      have hout : (t, m) ∈ (⋃ j, U_IM j)ᶜ := fun hmem => by
        rcases mem_iUnion.mp hmem with ⟨j, hj⟩
        exact hm j (hUK j hj).2
      exact blockPasteHomeo_apply_out (hK_closed := hK_cl) (hL_closed := hK_cl)
        (hU_open := hU_op) (hV_open := hU_op) (hUK := hUK) (hVL := hUK)
        (hK_lf := hK_lf) (hL_lf := hK_lf) (hK_disj := hK_disj) (hL_disj := hK_disj)
        (eOut := Homeomorph.refl _) (eBlock := eBlock) (hmaps_UV := hmaps) (hagree := hagree)
        hout⟩

/-- **Simultaneous Upper-Tube Shift Isotopy (`exists_shiftUpperHalf45Isotopy`)**:
Pastes `(ballShiftIsotopy45 (w₀ j) (hw₀ j)).symm` across ALL disjoint tubes `H.hiTube j` on
`unitInterval × M_mid` via `blockPasteHomeo` and conjugates to `UpperHalfPeeledSlice H Set.univ`! -/
private theorem exists_shiftUpperHalf45Isotopy
    {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (w₀ : κ → Euc 2) (hw₀ : ∀ j, ‖w₀ j‖ ≤ 1 / 4) :
    ∃ Φ : GlobalIsotopy (UpperHalfPeeledSlice H Set.univ),
      (∀ (t : unitInterval) (j : κ) (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2),
        (Φ.homeo t (peeledSliceHomeoUniv H (H.hiTube j (θ, w)))).1 =
          H.hi.botEmb (H.hiTube j (θ, ((ballShiftIsotopy45 (w₀ j) (hw₀ j)).homeo t).symm w))) ∧
      (∀ (t : unitInterval) (m : M_mid),
        m ∈ (⋃ j, H.hiTube j '' {q | ‖q.2.1‖ < 4 / 5})ᶜ →
        Φ.homeo t (peeledSliceHomeoUniv H m) = peeledSliceHomeoUniv H m) := by
  obtain ⟨E_IM, hE_tube, hE_out⟩ := exists_tubePaste_E_IM H
    (fun j => ballShiftIsotopy45 (w₀ j) (hw₀ j))
    (fun j t w => by
      by_cases h45 : ‖w.1‖ < 4 / 5
      · exact ⟨fun _ => by linarith,
          fun _ => lt_trans ((ballShiftIsotopy45_symm_norm_lt_iff (w₀ j) (hw₀ j) t w).mpr h45) (by norm_num)⟩
      · rw [ballShiftIsotopy45_symm_fixes_outer (w₀ j) (hw₀ j) t w (not_lt.mp h45)])
    (fun j t w hw2 => ballShiftIsotopy45_symm_fixes_outer (w₀ j) (hw₀ j) t w (by linarith))
  have hE_fst : ∀ p, (E_IM p).1 = p.1 := fun p => by
    rcases p with ⟨t, m⟩
    by_cases hex : ∃ j, m ∈ Set.range (H.hiTube j)
    · rcases hex with ⟨j, ⟨θ, w⟩, rfl⟩
      rw [hE_tube]
    · push Not at hex
      rw [hE_out t m hex]
  have hE_symm_fst : ∀ p, (E_IM.symm p).1 = p.1 := fun p => by
    have h := hE_fst (E_IM.symm p); rw [E_IM.apply_symm_apply] at h; exact h.symm
  let Φ_M : GlobalIsotopy M_mid :=
    { homeo := fun t =>
        { toFun := fun m => (E_IM (t, m)).2
          invFun := fun m => (E_IM.symm (t, m)).2
          left_inv := fun m => by
            dsimp only
            have h1 : E_IM (t, m) = (t, (E_IM (t, m)).2) := Prod.ext (hE_fst (t, m)) rfl
            rw [← h1, E_IM.symm_apply_apply]
          right_inv := fun m => by
            dsimp only
            have h1 : E_IM.symm (t, m) = (t, (E_IM.symm (t, m)).2) := Prod.ext (hE_symm_fst (t, m)) rfl
            rw [← h1, E_IM.apply_symm_apply]
          continuous_toFun := continuous_snd.comp (E_IM.continuous.comp (continuous_const.prodMk continuous_id))
          continuous_invFun := continuous_snd.comp (E_IM.symm.continuous.comp (continuous_const.prodMk continuous_id)) }
      homeo_zero := Homeomorph.ext fun m => by
        change (E_IM (0, m)).2 = m
        by_cases hex : ∃ j, m ∈ Set.range (H.hiTube j)
        · rcases hex with ⟨j, ⟨θ, w⟩, rfl⟩
          rw [hE_tube]
          simp [(ballShiftIsotopy45 (w₀ j) (hw₀ j)).homeo_zero]
        · push Not at hex
          rw [hE_out 0 m hex]
      continuous_fwd := continuous_snd.comp E_IM.continuous
      continuous_bwd := continuous_snd.comp E_IM.symm.continuous }
  let eU := peeledSliceHomeoUniv H
  let Φ : GlobalIsotopy (UpperHalfPeeledSlice H Set.univ) :=
    { homeo := fun t => (eU.symm.trans (Φ_M.homeo t)).trans eU
      homeo_zero := Homeomorph.ext fun z => Subtype.ext (by
        change (eU (Φ_M.homeo 0 (eU.symm z))).1 = z.1
        rw [Φ_M.homeo_zero]; exact congrArg Subtype.val (eU.apply_symm_apply z))
      continuous_fwd := eU.continuous.comp (Φ_M.continuous_fwd.comp
        (continuous_fst.prodMk (eU.symm.continuous.comp continuous_snd)))
      continuous_bwd := eU.continuous.comp (Φ_M.continuous_bwd.comp
        (continuous_fst.prodMk (eU.symm.continuous.comp continuous_snd))) }
  refine ⟨Φ, ?_, ?_⟩
  · intro t j θ w
    change (eU (Φ_M.homeo t (eU.symm (eU (H.hiTube j (θ, w)))))).1 = _
    rw [eU.symm_apply_apply, peeledSliceHomeoUniv_val]
    apply congrArg H.hi.botEmb
    change (E_IM (t, H.hiTube j (θ, w))).2 = _
    rw [hE_tube]
  · intro t m hmOut
    apply Subtype.ext
    change (eU (Φ_M.homeo t (eU.symm (eU m)))).1 = (eU m).1
    rw [eU.symm_apply_apply, peeledSliceHomeoUniv_val, peeledSliceHomeoUniv_val]
    apply congrArg H.hi.botEmb
    change (E_IM (t, m)).2 = m
    by_cases hex : ∃ j, m ∈ Set.range (H.hiTube j)
    · rcases hex with ⟨j, ⟨θ, w⟩, rfl⟩
      have hw45 : 4 / 5 ≤ ‖w.1‖ := le_of_not_gt fun hlt =>
        hmOut (mem_iUnion.mpr ⟨j, (θ, w), hlt, rfl⟩)
      rw [hE_tube, ballShiftIsotopy45_symm_fixes_outer (w₀ j) (hw₀ j) t w hw45]
    · push Not at hex
      rw [hE_out t m hex]

/-- **Exact Upper-Half Slide via `shiftUpperHalf45Isotopy` Preserving `collarHiHomeo.symm` Pointwise and
`H3 j ⊆ R.hi.H3 j`!**
This realizes the shifted tubes `T_new j (θ, w) = R.hiTube j (θ, (ballShiftIsotopy45 (w₀ j) (hw₀ j)).homeo 1 w)`
via `slideUpper3Handles_5d` while fixing `R.lo`, `R.C`, `R.hi.collarHiHomeo.symm` POINTWISE, and keeping
every new 3-handle `H3' j` INSIDE the original `R.hi.H3 j`! -/
theorem exists_shiftUpper3Handles45_5d
    {W M₀ M_mid M₁ ι κ : Type*}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (w₀ : κ → Euc 2) (hw₀ : ∀ j, ‖w₀ j‖ ≤ 1 / 4) :
    ∃ (R_slid : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
      (hC : R_slid.C = R.C),
      R_slid.lo = hC ▸ R.lo ∧
      R_slid.loTube = R.loTube ∧
      (∀ j θ w, R_slid.hiTube j (θ, w) =
        R.hiTube j (θ, (ballShiftIsotopy45 (w₀ j) (hw₀ j)).homeo 1 w)) ∧
      (∀ (m₁ : M₁) (s : unitInterval),
        (R_slid.hi.collarHiHomeo.symm (m₁, s)).1.1 = (R.hi.collarHiHomeo.symm (m₁, s)).1.1) ∧
      (∀ (j : κ) (q : ModelH3),
        ∃ q₀ : ModelH3, ((R_slid.hi.h3Chart j).symm q).1.1 = ((R.hi.h3Chart j).symm q₀).1.1) := by
  let H := R.toUpperHalf
  let T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid := fun j q =>
    H.hiTube j (q.1, (ballShiftIsotopy45 (w₀ j) (hw₀ j)).homeo 1 q.2)
  have hT_cont : ∀ j, Continuous (T_new j) := fun j =>
    (H.continuous_hiTube j).comp
      (continuous_fst.prodMk (((ballShiftIsotopy45 (w₀ j) (hw₀ j)).homeo 1).continuous.comp continuous_snd))
  have hT_inj : ∀ j, Function.Injective (T_new j) := fun j q₁ q₂ hEq => by
    have h := H.injective_hiTube j hEq
    exact Prod.ext (Prod.mk.inj h).1 (((ballShiftIsotopy45 (w₀ j) (hw₀ j)).homeo 1).injective (Prod.mk.inj h).2)
  have hT_range : ∀ j, Set.range (T_new j) = Set.range (H.hiTube j) := fun j => by
    ext m; constructor
    · rintro ⟨q, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨⟨θ, w⟩, rfl⟩
      refine ⟨(θ, ((ballShiftIsotopy45 (w₀ j) (hw₀ j)).homeo 1).symm w), ?_⟩
      change H.hiTube j (θ, ((ballShiftIsotopy45 (w₀ j) (hw₀ j)).homeo 1)
        (((ballShiftIsotopy45 (w₀ j) (hw₀ j)).homeo 1).symm w)) = _
      rw [((ballShiftIsotopy45 (w₀ j) (hw₀ j)).homeo 1).apply_symm_apply]
  have hT_disj : Pairwise (Disjoint on fun j => Set.range (T_new j)) := fun j₁ j₂ hne => by
    change Disjoint (Set.range (T_new j₁)) (Set.range (T_new j₂))
    rw [hT_range j₁, hT_range j₂]; exact H.disjoint_hiTube hne
  have hT_lf : LocallyFinite (fun j => Set.range (T_new j)) :=
    H.locallyFinite_hiTube.subset fun j => (hT_range j).le
  have hT_inact : ∀ b, b ∉ (Set.univ : Set κ) → T_new b = H.hiTube b := fun b hb =>
    False.elim (hb (mem_univ b))
  obtain ⟨Φ, hΦ_tube, hΦ_fix⟩ := exists_shiftUpperHalf45Isotopy H w₀ hw₀
  have hΦ_tubes : ∀ (j : κ) (_hj : j ∈ (Set.univ : Set κ))
      (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      ∃ hmem : H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H Set.univ,
        (Φ.homeo 1 ⟨H.hi.botEmb (T_new j q), hmem⟩).1 = H.hi.botEmb (H.hiTube j q) := by
    intro j _ q
    refine ⟨(peeledSliceHomeoUniv H (T_new j q)).2, ?_⟩
    have hsub : (⟨H.hi.botEmb (T_new j q), (peeledSliceHomeoUniv H (T_new j q)).2⟩ :
        UpperHalfPeeledSlice H Set.univ) = peeledSliceHomeoUniv H (T_new j q) := Subtype.ext rfl
    rw [hsub]
    have h := hΦ_tube 1 j q.1 ((ballShiftIsotopy45 (w₀ j) (hw₀ j)).homeo 1 q.2)
    rw [((ballShiftIsotopy45 (w₀ j) (hw₀ j)).homeo 1).symm_apply_apply] at h
    exact h
  have hs0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hs1 : (1 / 2 : ℝ) < 1 := by norm_num
  let H_slid := slideUpperHalf_5d H Set.univ hs0 hs1 T_new hT_cont hT_inj hT_disj hT_lf hT_inact Φ hΦ_tubes
  let R_slid := slideUpper3Handles_5d R Set.univ hs0 hs1 T_new hT_cont hT_inj hT_disj hT_lf hT_inact Φ hΦ_tubes
  -- Helper: `Φ.homeo t` fixes EVERY point of `collarZero '' (⋃ j ∈ Set.univ, U_top H j)ᶜ`!
  have hΦ_fix_collarZero : ∀ (t : unitInterval) (m₁ : M₁)
      (hm₁ : m₁ ∈ (⋃ j ∈ (Set.univ : Set κ), U_top H j)ᶜ),
      Φ.homeo t ⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H Set.univ hm₁⟩ =
        ⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H Set.univ hm₁⟩ := by
    intro t m₁ hm₁
    set m := (peeledSliceHomeoUniv H).symm
      ⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H Set.univ hm₁⟩
    have hm_eq : peeledSliceHomeoUniv H m =
        ⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H Set.univ hm₁⟩ :=
      (peeledSliceHomeoUniv H).apply_symm_apply _
    have hm_out : m ∈ (⋃ j, H.hiTube j '' {q | ‖q.2.1‖ < 4 / 5})ᶜ := by
      intro hmem
      rcases mem_iUnion.mp hmem with ⟨j, q, hq45, hEq⟩
      have hbot_eq : H.hi.botEmb (H.hiTube j q) = (H.hi.collarHiHomeo.symm (m₁, 0)).1 := by
        rw [hEq]; exact congrArg Subtype.val hm_eq
      obtain ⟨hge1, _⟩ := (botEmb_hiTube_eq_collarZero_iff H j q m₁).mp hbot_eq
      change ‖q.2.1‖ < 4 / 5 at hq45
      linarith
    rw [← hm_eq]
    exact hΦ_fix t m hm_out
  -- Helper: if `p : L5` has `p.1 ∈ L5Collar` and `1 ≤ ‖p.1.2‖`, then `embL5Slide` equals `embL5UpperHalf`!
  have hemb_ge1 : ∀ (j : κ) (p : L5) (hp : p.1 ∈ L5Collar) (hy1 : 1 ≤ ‖p.1.2‖),
      embL5Slide H Set.univ hs0 hs1 T_new (fun k hk q => (hΦ_tubes k hk q).1) Φ j (mem_univ j) p =
        embL5UpperHalf H j hs0 hs1.le p := by
    intro j p hp hy1
    rw [embL5Slide_on_L5Collar H Set.univ hs0 hs1 T_new (fun k hk q => (hΦ_tubes k hk q).1) Φ j (mem_univ j) p hp]
    set qt := peelCollarL5Homeo.symm ⟨p.1, hp⟩
    have hpeel : (peelCollarL5Homeo qt).1 = p.1 := congrArg Subtype.val (peelCollarL5Homeo.apply_symm_apply ⟨p.1, hp⟩)
    -- Show `4 / 5 ≤ ‖qt.1.2.1‖`!
    have hqt45 : 4 / 5 ≤ ‖qt.1.2.1‖ := by
      by_contra hlt; push Not at hlt
      have hle1 : ‖qt.1.2.1‖ ≤ 1 := by linarith
      have hp2 : p.1.2 = (1 + qt.2.1) • qt.1.2.1 := by
        rw [← hpeel]; change (peelCollarL5Fun qt).2 = _; unfold peelCollarL5Fun; dsimp only; simp only [hle1, ↓reduceIte]
      have hnp2 : ‖p.1.2‖ = (1 + qt.2.1) * ‖qt.1.2.1‖ := by
        rw [hp2, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [qt.2.2.1])]
      have ht14 : qt.2.1 ≤ 1 / 4 := qt.2.2.2
      nlinarith [norm_nonneg qt.1.2.1]
    have hT_fix : T_new j qt.1 = H.hiTube j qt.1 := by
      dsimp only [T_new]; rw [ballShiftIsotopy45_fixes_outer (w₀ j) (hw₀ j) 1 qt.1.2 hqt45]
    have hΦ_fix_qt : Φ.homeo ⟨4 * qt.2.1, mul_nonneg (by norm_num) qt.2.2.1, by linarith [qt.2.2.2]⟩
        ⟨H.hi.botEmb (T_new j qt.1), (hΦ_tubes j (mem_univ j) qt.1).1⟩ =
        ⟨H.hi.botEmb (H.hiTube j qt.1), botEmb_hiTube_mem_peeledSlice H Set.univ (mem_univ j) qt.1⟩ := by
      apply Subtype.ext
      have hsub : (⟨H.hi.botEmb (T_new j qt.1), (hΦ_tubes j (mem_univ j) qt.1).1⟩ :
          UpperHalfPeeledSlice H Set.univ) = peeledSliceHomeoUniv H (H.hiTube j qt.1) := by
        apply Subtype.ext; exact congrArg H.hi.botEmb hT_fix
      rw [hsub, hΦ_tube, ballShiftIsotopy45_symm_fixes_outer (w₀ j) (hw₀ j) _ qt.1.2 hqt45]
    change (peelCollarHomeo_upperHalf H Set.univ hs0 hs1
      (Φ.homeo ⟨4 * qt.2.1, mul_nonneg (by norm_num) qt.2.2.1, by linarith [qt.2.2.2]⟩
        ⟨H.hi.botEmb (T_new j qt.1), (hΦ_tubes j (mem_univ j) qt.1).1⟩, qt.2)).1 = _
    rw [hΦ_fix_qt, peelCollarHomeo_upperHalf_apply_tube H Set.univ hs0 hs1 (mem_univ j) qt.1 qt.2]
    congr 1; exact Subtype.ext hpeel
  refine ⟨R_slid, rfl, rfl, rfl, fun j θ w => rfl, ?_, ?_⟩
  · -- Prove `(R_slid.hi.collarHiHomeo.symm (m₁, s)).1.1 = (R.hi.collarHiHomeo.symm (m₁, s)).1.1` for ALL `(m₁, s)`!
    intro m₁ s
    apply congrArg Subtype.val
    change (slideCollarHomeo H Set.univ hs0 hs1 T_new hT_cont hT_inj hT_disj
      (fun j hj q => (hΦ_tubes j hj q).1) Φ (fun j hj q => (hΦ_tubes j hj q).2) (m₁, s)).1 =
      (H.hi.collarHiHomeo.symm (m₁, s)).1
    by_cases hhigh : (1 / 2 : ℝ) ≤ s.1
    · exact slideCollarHomeo_apply_high H Set.univ hs0 hs1 T_new hT_cont hT_inj hT_disj
        (fun j hj q => (hΦ_tubes j hj q).1) Φ (fun j hj q => (hΦ_tubes j hj q).2) m₁ s hhigh
    · push Not at hhigh
      by_cases hex : ∃ j : κ, m₁ ∈ U_top H j
      · rcases hex with ⟨j, ⟨p, _, hpEq⟩⟩
        rw [← hpEq]
        rw [slideCollarHomeo_apply_active H Set.univ hs0 hs1 T_new hT_cont hT_inj hT_disj
          (fun j hj q => (hΦ_tubes j hj q).1) Φ (fun j hj q => (hΦ_tubes j hj q).2) (mem_univ j) p s hhigh.le]
        let r : ℝ := 1 + s.1 / (1 / 2)
        have hr1 : 1 ≤ r := by dsimp only [r]; linarith [s.2.1]
        have hr2 : r ≤ 2 := by dsimp only [r]; linarith
        have hnorm : ‖r • p.2.1‖ = r := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), mem_sphere_zero_iff_norm.mp p.2.2, mul_one]
        let pL5 : L5 := ⟨(p.1.1, r • p.2.1),
          ⟨mem_closedBall_zero_iff.mp p.1.2, by rw [hnorm]; exact hr2, Or.inr (by rw [hnorm]; exact hr1)⟩⟩
        have hemb_eq : embL5Slide H Set.univ hs0 hs1 T_new (fun k hk q => (hΦ_tubes k hk q).1) Φ j (mem_univ j) pL5 =
            embL5UpperHalf H j hs0 hs1.le pL5 := by
          by_cases hpC : pL5.1 ∈ L5Collar
          · exact hemb_ge1 j pL5 hpC (by change 1 ≤ ‖r • p.2.1‖; rw [hnorm]; exact hr1)
          · unfold embL5Slide; simp only [hpC, ↓reduceDIte]
        rw [hemb_eq, embL5UpperHalf_on_collar H j hs0 hs1.le pL5 (by change 1 ≤ ‖r • p.2.1‖; rw [hnorm]; exact hr1)]
        apply congrArg (fun z => (H.hi.collarHiHomeo.symm z).1)
        refine Prod.ext ?_ ?_
        · dsimp only
          congr 1; refine Prod.ext (Subtype.ext rfl) ?_
          apply Subtype.ext; change ‖r • p.2.1‖⁻¹ • (r • p.2.1) = p.2.1
          rw [hnorm, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
        · apply Subtype.ext; change (1 / 2 : ℝ) * (‖r • p.2.1‖ - 1) = s.1
          rw [hnorm]; dsimp only [r]; ring
      · have hm₁_out : m₁ ∈ (⋃ j ∈ (Set.univ : Set κ), U_top H j)ᶜ := by
          intro hmem; rcases mem_iUnion₂.mp hmem with ⟨j, _, hj⟩; exact hex ⟨j, hj⟩
        by_cases hlo : s.1 ≤ (1 / 2 : ℝ) / 4
        · rw [slideCollarHomeo_apply_out_lo H Set.univ hs0 hs1 T_new hT_cont hT_inj hT_disj
            (fun j hj q => (hΦ_tubes j hj q).1) Φ (fun j hj q => (hΦ_tubes j hj q).2) hm₁_out s hlo]
          have hsymm_fix : (Φ.homeo 1).symm ⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1,
              collarZero_mem_peeledSlice H Set.univ hm₁_out⟩ =
              ⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H Set.univ hm₁_out⟩ := by
            apply (Φ.homeo 1).injective
            rw [(Φ.homeo 1).apply_symm_apply, hΦ_fix_collarZero 1 m₁ hm₁_out]
          rw [hsymm_fix]
          change (peelCollarHomeo_upperHalf H Set.univ hs0 hs1
            (Φ.homeo _ ⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H Set.univ hm₁_out⟩, _)).1 = _
          rw [hΦ_fix_collarZero _ m₁ hm₁_out,
            peelCollarHomeo_upperHalf_apply_collar H Set.univ hs0 hs1 hm₁_out]
          congr 2; apply Prod.ext
          · rfl
          · apply Subtype.ext; change (1 / 2 : ℝ) * (s.1 / (1 / 2)) = s.1; ring
        · have hout : (m₁, s) ∈ slideCollarOutDom H Set.univ hs0 hs1 := fun hmem => by
            rcases mem_iUnion₂.mp hmem with ⟨j, _, hU, _⟩; exact hex ⟨j, hU⟩
          rw [slideCollarHomeo_apply_out H Set.univ hs0 hs1 T_new hT_cont hT_inj hT_disj
            (fun j hj q => (hΦ_tubes j hj q).1) Φ (fun j hj q => (hΦ_tubes j hj q).2) hout,
            slideCollarOutHomeo_apply_gt H Set.univ hs0 hs1 Φ ⟨(m₁, s), hout⟩ hlo]
  · -- Prove `∃ q₀, ((R_slid.hi.h3Chart j).symm q).1.1 = ((R.hi.h3Chart j).symm q₀).1.1` for ALL `j` and `q : ModelH3`!
    intro j q
    suffices hmem : ((R_slid.hi.h3Chart j).symm q).1 ∈ R.hi.H3 j by
      refine ⟨R.hi.h3Chart j ⟨((R_slid.hi.h3Chart j).symm q).1, hmem⟩, ?_⟩
      exact congrArg (fun z : R.C.upper => z.1)
        (congrArg Subtype.val ((R.hi.h3Chart j).symm_apply_apply ⟨((R_slid.hi.h3Chart j).symm q).1, hmem⟩).symm)
    rw [show ((R_slid.hi.h3Chart j).symm q).1 = ((H_slid.hi.h3Chart j).symm q).1 from rfl,
      slideUpperHalf_5d_h3Chart_active H Set.univ hs0 hs1 T_new hT_cont hT_inj hT_disj hT_lf hT_inact
        Φ hΦ_tubes (mem_univ j) q]
    set d := modelH3ToDiskCap (H.hi_r₀_pos j) q
    have hd1 : ‖d.1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp d.1.2
    have hd2 : ‖d.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp d.2.2
    let p : L5 := ⟨(d.1.1, d.2.1), ⟨by linarith, by linarith, Or.inl hd1⟩⟩
    by_cases hpC : p.1 ∈ L5Collar
    · rw [embL5Slide_on_L5Collar H Set.univ hs0 hs1 T_new (fun k hk r => (hΦ_tubes k hk r).1) Φ j (mem_univ j) p hpC]
      set qt := peelCollarL5Homeo.symm ⟨p.1, hpC⟩
      have hpeel : (peelCollarL5Homeo qt).1 = p.1 := congrArg Subtype.val (peelCollarL5Homeo.apply_symm_apply ⟨p.1, hpC⟩)
      by_cases hqt45 : ‖qt.1.2.1‖ < 4 / 5
      · -- Inside `‖w‖ < 4 / 5`: shifted & twisted point stays in `‖w''‖ < 4 / 5`, so `peelCollarL5Homeo` lands in `L5H3`!
        let w1 := (ballShiftIsotopy45 (w₀ j) (hw₀ j)).homeo 1 qt.1.2
        let t4 : unitInterval := ⟨4 * qt.2.1, mul_nonneg (by norm_num) qt.2.2.1, by linarith [qt.2.2.2]⟩
        let w2 := ((ballShiftIsotopy45 (w₀ j) (hw₀ j)).homeo t4).symm w1
        have hw1_lt : ‖w1.1‖ < 4 / 5 := (ballShiftIsotopy45_norm_lt_iff (w₀ j) (hw₀ j) 1 qt.1.2).mpr hqt45
        have hw2_lt : ‖w2.1‖ < 4 / 5 := (ballShiftIsotopy45_symm_norm_lt_iff (w₀ j) (hw₀ j) t4 w1).mpr hw1_lt
        have hΦ_eq : Φ.homeo t4 ⟨H.hi.botEmb (T_new j qt.1), (hΦ_tubes j (mem_univ j) qt.1).1⟩ =
            ⟨H.hi.botEmb (H.hiTube j (qt.1.1, w2)),
              botEmb_hiTube_mem_peeledSlice H Set.univ (mem_univ j) (qt.1.1, w2)⟩ := by
          apply Subtype.ext
          have hsub : (⟨H.hi.botEmb (T_new j qt.1), (hΦ_tubes j (mem_univ j) qt.1).1⟩ :
              UpperHalfPeeledSlice H Set.univ) = peeledSliceHomeoUniv H (H.hiTube j (qt.1.1, w1)) :=
            Subtype.ext rfl
          rw [hsub]
          exact hΦ_tube t4 j qt.1.1 w1
        change (peelCollarHomeo_upperHalf H Set.univ hs0 hs1
          (Φ.homeo t4 ⟨H.hi.botEmb (T_new j qt.1), (hΦ_tubes j (mem_univ j) qt.1).1⟩, qt.2)).1 ∈ H.hi.H3 j
        rw [hΦ_eq, peelCollarHomeo_upperHalf_apply_tube H Set.univ hs0 hs1 (mem_univ j) (qt.1.1, w2) qt.2]
        let p' : L5 := ⟨(peelCollarL5Homeo ((qt.1.1, w2), qt.2)).1,
          (peelCollarL5Homeo ((qt.1.1, w2), qt.2)).2.1⟩
        have hw2_le1 : ‖w2.1‖ ≤ 1 := by linarith
        have hp'1 : ‖p'.1.1‖ ≤ 1 := by
          change ‖(peelCollarL5Fun ((qt.1.1, w2), qt.2)).1‖ ≤ 1
          unfold peelCollarL5Fun; dsimp only; simp only [hw2_le1, ↓reduceIte]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [qt.2.2.2]),
            mem_sphere_zero_iff_norm.mp qt.1.1.2, mul_one]; linarith [qt.2.2.1]
        have hp'2 : ‖p'.1.2‖ ≤ 1 := by
          change ‖(peelCollarL5Fun ((qt.1.1, w2), qt.2)).2‖ ≤ 1
          unfold peelCollarL5Fun; dsimp only; simp only [hw2_le1, ↓reduceIte]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [qt.2.2.1])]
          nlinarith [qt.2.2.2, norm_nonneg w2.1]
        rw [embL5UpperHalf_on_H3 H j hs0 hs1.le p' ⟨hp'1, hp'2⟩]
        exact ((H.hi.h3Chart j).symm _).2
      · -- Outside `‖w‖ < 4 / 5`: fixed pointwise, so `embL5Slide p = embL5UpperHalf p ∈ H.hi.H3 j`!
        push Not at hqt45
        have hT_fix : T_new j qt.1 = H.hiTube j qt.1 := by
          dsimp only [T_new]; rw [ballShiftIsotopy45_fixes_outer (w₀ j) (hw₀ j) 1 qt.1.2 hqt45]
        have hΦ_eq : Φ.homeo ⟨4 * qt.2.1, mul_nonneg (by norm_num) qt.2.2.1, by linarith [qt.2.2.2]⟩
            ⟨H.hi.botEmb (T_new j qt.1), (hΦ_tubes j (mem_univ j) qt.1).1⟩ =
            ⟨H.hi.botEmb (H.hiTube j qt.1), botEmb_hiTube_mem_peeledSlice H Set.univ (mem_univ j) qt.1⟩ := by
          apply Subtype.ext
          have hsub : (⟨H.hi.botEmb (T_new j qt.1), (hΦ_tubes j (mem_univ j) qt.1).1⟩ :
              UpperHalfPeeledSlice H Set.univ) = peeledSliceHomeoUniv H (H.hiTube j qt.1) := by
            apply Subtype.ext; exact congrArg H.hi.botEmb hT_fix
          rw [hsub, hΦ_tube, ballShiftIsotopy45_symm_fixes_outer (w₀ j) (hw₀ j) _ qt.1.2 hqt45]
        change (peelCollarHomeo_upperHalf H Set.univ hs0 hs1
          (Φ.homeo ⟨4 * qt.2.1, mul_nonneg (by norm_num) qt.2.2.1, by linarith [qt.2.2.2]⟩
            ⟨H.hi.botEmb (T_new j qt.1), (hΦ_tubes j (mem_univ j) qt.1).1⟩, qt.2)).1 ∈ H.hi.H3 j
        rw [hΦ_eq, peelCollarHomeo_upperHalf_apply_tube H Set.univ hs0 hs1 (mem_univ j) qt.1 qt.2]
        have hp_eq : (⟨(peelCollarL5Homeo qt).1, (peelCollarL5Homeo qt).2.1⟩ : L5) = p := Subtype.ext hpeel
        rw [hp_eq, embL5UpperHalf_on_H3 H j hs0 hs1.le p ⟨hd1, hd2⟩]
        exact ((H.hi.h3Chart j).symm _).2
    · have hpC' : (d.1.1, d.2.1) ∉ L5Collar := hpC
      unfold embL5Slide; simp only [hpC', ↓reduceDIte]
      rw [embL5UpperHalf_on_H3 H j hs0 hs1.le p ⟨hd1, hd2⟩]
      exact ((H.hi.h3Chart j).symm _).2

/-- **Zero-Loss `Regular23SlabControl5D` Transfer**:
Any upper-half modification `R_slid` with `R_slid.C = R.C`, `R_slid.lo = R.lo`, pointwise unchanged
`collarHiHomeo.symm`, and `((R_slid.hi.h3Chart j).symm q).1 ∈ R.hi.H3 j` inherits
`Regular23SlabControl5D Wctrl R_slid` with the **EXACT SAME slab constant `K := ctrl.K`**! -/
def regular23SlabControl_transfer_of_hiCollar_eq_and_H3_sub
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} {Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ}
    {M_mid M₁ : Type}
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    {c₂ c₃ : ℕ → ℕ}
    {R R_slid : Regular23HandleCobordism5D (CappedCylinder U) P M_mid M₁
      (Σ n : ℕ, Fin (c₂ n)) (Σ m : ℕ, Fin (c₃ m))}
    (ctrl : Regular23SlabControl5D Wctrl R)
    (hC : R_slid.C = R.C)
    (hlo : R_slid.lo = hC ▸ R.lo)
    (hcol : ∀ (m₁ : M₁) (s : unitInterval),
      (R_slid.hi.collarHiHomeo.symm (m₁, s)).1.1 = (R.hi.collarHiHomeo.symm (m₁, s)).1.1)
    (hH3 : ∀ (j : Σ m : ℕ, Fin (c₃ m)) (q : ModelH3),
      ∃ q₀ : ModelH3, ((R_slid.hi.h3Chart j).symm q).1.1 = ((R.hi.h3Chart j).symm q₀).1.1) :
    Regular23SlabControl5D Wctrl R_slid where
  K := ctrl.K
  bot_eq := fun x => by
    have h : ∀ {C₁ C₂ : CobordismMiddleCollar (CappedCylinder U) M_mid}
        {lo₁ : Lower2HandleCobordism5D C₁.lower P M_mid (Σ n : ℕ, Fin (c₂ n))}
        {lo₂ : Lower2HandleCobordism5D C₂.lower P M_mid (Σ n : ℕ, Fin (c₂ n))}
        (eC : C₁ = C₂), lo₁ = eC ▸ lo₂ →
        (lo₂.collarLoHomeo.symm (x, ⟨0, le_rfl, by norm_num⟩)).1.1 = cappedBottom U x →
        (lo₁.collarLoHomeo.symm (x, ⟨0, le_rfl, by norm_num⟩)).1.1 = cappedBottom U x := by
      rintro C₁ C₂ lo₁ lo₂ rfl rfl h; exact h
    exact h hC hlo (ctrl.bot_eq x)
  collarLo_ctrl := fun x t => by
    have h : ∀ {C₁ C₂ : CobordismMiddleCollar (CappedCylinder U) M_mid}
        {lo₁ : Lower2HandleCobordism5D C₁.lower P M_mid (Σ n : ℕ, Fin (c₂ n))}
        {lo₂ : Lower2HandleCobordism5D C₂.lower P M_mid (Σ n : ℕ, Fin (c₂ n))}
        (eC : C₁ = C₂), lo₁ = eC ▸ lo₂ →
        |(Wctrl.r (lo₂.collarLoHomeo.symm (x, t)).1.1).1 - (Wctrl.r (cappedBottom U x)).1| ≤ (ctrl.K : ℝ) →
        |(Wctrl.r (lo₁.collarLoHomeo.symm (x, t)).1.1).1 - (Wctrl.r (cappedBottom U x)).1| ≤ (ctrl.K : ℝ) := by
      rintro C₁ C₂ lo₁ lo₂ rfl rfl h; exact h
    exact h hC hlo (ctrl.collarLo_ctrl x t)
  h2_ctrl := fun i q => by
    have h : ∀ {C₁ C₂ : CobordismMiddleCollar (CappedCylinder U) M_mid}
        {lo₁ : Lower2HandleCobordism5D C₁.lower P M_mid (Σ n : ℕ, Fin (c₂ n))}
        {lo₂ : Lower2HandleCobordism5D C₂.lower P M_mid (Σ n : ℕ, Fin (c₂ n))}
        (eC : C₁ = C₂), lo₁ = eC ▸ lo₂ →
        |(Wctrl.r ((lo₂.h2Chart i).symm q).1.1).1 - (i.1 : ℝ)| ≤ (ctrl.K : ℝ) →
        |(Wctrl.r ((lo₁.h2Chart i).symm q).1.1).1 - (i.1 : ℝ)| ≤ (ctrl.K : ℝ) := by
      rintro C₁ C₂ lo₁ lo₂ rfl rfl h; exact h
    exact h hC hlo (ctrl.h2_ctrl i q)
  collarMid_ctrl := fun m t => by
    have h : ∀ {C₁ C₂ : CobordismMiddleCollar (CappedCylinder U) M_mid}
        {lo₁ : Lower2HandleCobordism5D C₁.lower P M_mid (Σ n : ℕ, Fin (c₂ n))}
        {lo₂ : Lower2HandleCobordism5D C₂.lower P M_mid (Σ n : ℕ, Fin (c₂ n))}
        (eC : C₁ = C₂), lo₁ = eC ▸ lo₂ →
        |(Wctrl.r (C₂.collarHomeo.symm (m, t)).1).1 - (Wctrl.r (lo₂.topEmb m).1).1| ≤ (ctrl.K : ℝ) →
        |(Wctrl.r (C₁.collarHomeo.symm (m, t)).1).1 - (Wctrl.r (lo₁.topEmb m).1).1| ≤ (ctrl.K : ℝ) := by
      rintro C₁ C₂ lo₁ lo₂ rfl rfl h; exact h
    exact h hC hlo (ctrl.collarMid_ctrl m t)
  h3_ctrl := fun j q => by
    obtain ⟨q₀, hq₀⟩ := hH3 j q
    rw [hq₀]; exact ctrl.h3_ctrl j q₀
  collarHi_ctrl := fun m₁ s => by
    rw [hcol m₁ s, hcol m₁ 0]; exact ctrl.collarHi_ctrl m₁ s

end Part3RadialShiftIsotopy

/-! ## Part 4 — Theorem 3: 2D Sard Normal Pushoff & Initial Transversality Isotopy `att' ⋔ belt` -/

section Part4SardInitialTransversality

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Smoothness of the two stereographic hemisphere core maps of an `AnnularCInfFramedSphere`. -/
private lemma contMDiff_hemispherePlus_core {K : Set M} (b : AnnularCInfFramedSphere M K) :
    ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun u : Euc 2 => b.extMap (sphereS2HemispherePlus u, (0 : Euc 2))) :=
  b.contMDiffOn_extMap.comp_contMDiff
    (contDiff_sphereS2HemispherePlus.prodMk contDiff_const).contMDiff
    (fun u => mem_annularSphereDomain_of_sphere
      ⟨sphereS2HemispherePlus u, sphereS2HemispherePlus_mem_sphere u⟩ 0)

private lemma contMDiff_hemisphereMinus_core {K : Set M} (b : AnnularCInfFramedSphere M K) :
    ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞
      (fun u : Euc 2 => b.extMap (sphereS2HemisphereMinusOriented u, (0 : Euc 2))) := by
  have hpi : ContDiff ℝ ∞ (fun u : Euc 2 => fun i : Fin 2 => ![u 0, -u 1] i) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg
  have hflip : ContDiff ℝ ∞ (fun u : Euc 2 => WithLp.toLp 2 ![u 0, -u 1]) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi
  have hmo : ContDiff ℝ ∞ sphereS2HemisphereMinusOriented :=
    contDiff_sphereS2HemisphereMinus.comp hflip
  exact b.contMDiffOn_extMap.comp_contMDiff
    (hmo.prodMk contDiff_const).contMDiff
    (fun u => mem_annularSphereDomain_of_sphere
      ⟨sphereS2HemisphereMinusOriented u, sphereS2HemisphereMinus_mem_sphere _⟩ 0)

/-- `sphereLocalCoord4D x` always lies in `Metric.closedBall (0 : Euc 2) 1`! -/
private lemma sphereLocalCoord4D_mem_closedBall_one (x : SphereS2) :
    sphereLocalCoord4D x ∈ Metric.closedBall (0 : Euc 2) 1 := by
  have hsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
    have h1 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    have h2 : ‖x.1‖ ^ 2 = 1 := by rw [h1]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h2
    simpa [Real.norm_eq_abs, sq_abs] using h2
  rw [mem_closedBall_zero_iff]
  have hnsq : ‖sphereLocalCoord4D x‖ ^ 2 ≤ 1 := by
    unfold sphereLocalCoord4D
    split_ifs with hx
    · have hden : 0 < 1 + x.1 2 := by linarith
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have hnum : (x.1 0 / (1 + x.1 2)) ^ 2 + (x.1 1 / (1 + x.1 2)) ^ 2 =
          (1 - x.1 2) / (1 + x.1 2) := by
        field_simp [hden.ne']; nlinarith
      rw [hnum, div_le_one hden]; linarith
    · push Not at hx
      have hden : 0 < 1 - x.1 2 := by linarith
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have hnum : (x.1 0 / (1 - x.1 2)) ^ 2 + (-(x.1 1 / (1 - x.1 2))) ^ 2 =
          (1 + x.1 2) / (1 - x.1 2) := by
        field_simp [hden.ne']; nlinarith
      rw [hnum, div_le_one hden]; linarith
  nlinarith [norm_nonneg (sphereLocalCoord4D x)]

/-- **Core 2D Sard Normal Pushoff Lemma (`exists_sard_normal_pushoff_transverse_4d`)**:
Given an injective `AnnularCInfFramedSphere` `g` with all-`v` bijective `fderiv`, ANY finite family
`belt : F → AnnularCInfFramedSphere M ∅`, and `0 < ε ≤ 1 / 2`, there exists a small regular normal
pushoff `v₀ ∈ Metric.ball 0 ε` such that EVERY shifted sphere `g' := g.shiftFrameStep2 v₀ r₀`
meets EVERY `belt i` finitely and transversely (`IsManifoldTransverseAt 4` and `manifoldTransverseSign4D ≠ 0`)! -/
theorem exists_sard_normal_pushoff_transverse_4d
    {F : Type*} [Fintype F]
    (g : AnnularCInfFramedSphere M ∅)
    (hg_inj : Function.Injective g.framing)
    (hg_bij : ∀ (θ : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (g.framing (θ, v)) ∘ annularSphereLocalFramedMap4D g θ)
          (euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1))))
    (belt : F → AnnularCInfFramedSphere M ∅)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ v₀ : Euc 2, ‖v₀‖ < ε ∧
      ∀ (r₀ : ℝ) (hr₀ : 0 < r₀) (hball : ‖v₀‖ + r₀ ≤ 1),
        let g' := g.shiftFrameStep2 v₀ r₀ hr₀ hball
        (∀ i : F, {q : SphereS2 × SphereS2 | (belt i).core q.1 = g'.core q.2}.Finite) ∧
        (∀ (i : F) (q : SphereS2 × SphereS2), (belt i).core q.1 = g'.core q.2 →
          IsManifoldTransverseAt 4
            (annularSphereLocalCoreMap4D (belt i) q.1)
            (annularSphereLocalCoreMap4D g' q.2)
            (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2)) ∧
        (∀ (orient : SmoothOrientation4D M) (i : F) (q : SphereS2 × SphereS2),
          (belt i).core q.1 = g'.core q.2 →
          manifoldTransverseSign4D orient
            (annularSphereLocalCoreMap4D (belt i) q.1)
            (annularSphereLocalCoreMap4D g' q.2)
            (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) := by
  classical
  -- Open tubular neighborhood `U_g` and homeomorphism `e_g : S² × D² ≃ₜ range g.framing`.
  let U_g : Set M := g.framing '' (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ < 1})
  have hU_g_open : IsOpen U_g :=
    isOpen_openSphereTube_of_continuous_injective_4d g.framing g.framing.continuous hg_inj
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let e_g : (SphereS2 × ClosedD2) ≃ₜ Set.range g.framing :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun p => ⟨g.framing p, ⟨p, rfl⟩⟩)
        ⟨fun _ _ h => hg_inj (congrArg Subtype.val h), fun ⟨_, p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩)
      (g.framing.continuous.subtype_mk _)
  -- Normal-fiber projection `π_v : M → Euc 2` satisfying `π_v (g.framing (θ, v)) = v.1`.
  let π_v : M → Euc 2 := fun m =>
    if hm : m ∈ Set.range g.framing then (e_g.symm ⟨m, hm⟩).2.1 else 0
  have hπ_framing : ∀ (θ : SphereS2) (v : ClosedD2), π_v (g.framing (θ, v)) = v.1 := fun θ v => by
    dsimp only [π_v]
    have hm : g.framing (θ, v) ∈ Set.range g.framing := ⟨(θ, v), rfl⟩
    simp only [hm, ↓reduceDIte]
    have hsym : e_g.symm ⟨g.framing (θ, v), hm⟩ = (θ, v) := by
      apply e_g.injective; rw [e_g.apply_symm_apply]; rfl
    rw [hsym]
  -- Key local smoothness & derivative formula for `π_v ∘ h` at any `u₀` with `h u₀ = g.framing (θ₀, v₀) ∈ U_g`!
  have hπ_comp_smooth_and_fderiv :
      ∀ (h : Euc 2 → M) (_hh : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ h)
        (u₀ : Euc 2) (θ₀ : SphereS2) (v₀ : ClosedD2) (hv₀ : ‖v₀.1‖ < 1)
        (hEq : h u₀ = g.framing (θ₀, v₀)),
        ContDiffAt ℝ ∞ (π_v ∘ h) u₀ ∧
        (let e₀ := chartAt Euc4 (h u₀)
         let F₀ := annularLocalFramedMap4D g θ₀
         let z₀ := euc2ProdToEuc4 (sphereLocalCoord4D θ₀, v₀.1)
         let A := continuousLinearEquivOfDetNeZero (fderiv ℝ (e₀ ∘ F₀) z₀)
           ((det_ne_zero_iff_bijective _).mpr (by dsimp only [e₀, F₀, z₀]; rw [hEq]; exact hg_bij θ₀ v₀))
         fderiv ℝ (π_v ∘ h) u₀ =
           (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp
             (euc4ProdCLEStep2.toContinuousLinearMap.comp
               (A.symm.toContinuousLinearMap.comp (fderiv ℝ (e₀ ∘ h) u₀)))) := by
    intro h hh u₀ θ₀ v₀ hv₀ hEq
    let m₀ : M := h u₀
    let e₀ := chartAt Euc4 m₀
    let F₀ : Euc4 → M := annularLocalFramedMap4D g θ₀
    let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D θ₀, v₀.1)
    have hF₀_z₀ : F₀ z₀ = m₀ := by
      dsimp only [m₀]; rw [hEq]
      simp only [F₀, z₀, annularLocalFramedMap4D, euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_apply_coord]
      exact g.extMap_eq θ₀ v₀
    have hcd_F : ContDiffAt ℝ ∞ (e₀ ∘ F₀) z₀ := by
      have h1 := contDiffAt_chart_annularLocalFramedMap4D_at g θ₀ v₀
      simpa only [e₀, m₀, hEq, F₀, z₀] using h1
    have hcd_h : ContDiffAt ℝ ∞ (e₀ ∘ h) u₀ := by
      have hmd := hh.contMDiffAt (x := u₀)
      rw [contMDiffAt_iff] at hmd
      have hcd := hmd.2
      rw [modelWithCornersSelf_coe, Set.range_id] at hcd
      simpa [e₀, m₀, writtenInExtChartAt, extChartAt_model_space_eq_id, Function.comp_def] using
        hcd.contDiffAt Filter.univ_mem
    have hF_bij : Function.Bijective (fderiv ℝ (e₀ ∘ F₀) z₀) := by
      simpa only [e₀, m₀, hEq, F₀, z₀] using hg_bij θ₀ v₀
    let A : Euc4 ≃L[ℝ] Euc4 :=
      continuousLinearEquivOfDetNeZero (fderiv ℝ (e₀ ∘ F₀) z₀) ((det_ne_zero_iff_bijective _).mpr hF_bij)
    have hfd_F : HasFDerivAt (e₀ ∘ F₀) (A : Euc4 →L[ℝ] Euc4) z₀ :=
      (hcd_F.differentiableAt (by simp)).hasFDerivAt
    let Φ : OpenPartialHomeomorph Euc4 Euc4 := hcd_F.toOpenPartialHomeomorph (e₀ ∘ F₀) hfd_F (by simp)
    have hz₀_Φ : z₀ ∈ Φ.source := hcd_F.mem_toOpenPartialHomeomorph_source hfd_F (by simp)
    have hΦ_z₀ : Φ z₀ = e₀ m₀ := by
      change e₀ (F₀ z₀) = e₀ m₀; rw [hF₀_z₀]
    have hcd_symm : ContDiffAt ℝ ∞ Φ.symm (e₀ m₀) := by
      rw [← hΦ_z₀]; exact hcd_F.to_localInverse hfd_F (by simp)
    -- Show `(π_v ∘ h) =ᶠ[𝓝 u₀] (fun u => (euc4ToEuc2Prod (Φ.symm (e₀ (h u)))).2)`!
    let ψ : Euc 2 → Euc4 := fun u => Φ.symm (e₀ (h u))
    have hψ_at : ψ u₀ = z₀ := by
      dsimp only [ψ]; rw [← hΦ_z₀]; exact Φ.left_inv hz₀_Φ
    have hψ_cd : ContDiffAt ℝ ∞ ψ u₀ := hcd_symm.comp u₀ hcd_h
    have hev_h_src : ∀ᶠ u in 𝓝 u₀, h u ∈ e₀.source :=
      hh.continuous.continuousAt.eventually (e₀.open_source.mem_nhds (mem_chart_source Euc4 m₀))
    have hev_eh_tgt : ∀ᶠ u in 𝓝 u₀, e₀ (h u) ∈ Φ.target :=
      hcd_h.continuousAt.eventually (Φ.open_target.mem_nhds (by
        change e₀ m₀ ∈ Φ.target; rw [← hΦ_z₀]; exact Φ.map_source hz₀_Φ))
    have hev_Fψ_src : ∀ᶠ u in 𝓝 u₀, F₀ (ψ u) ∈ e₀.source := by
      have hcontF : ContinuousAt F₀ (ψ u₀) :=
        (contMDiff_annularLocalFramedMap4D g θ₀).continuous.continuousAt
      have hnhds : ∀ᶠ y in 𝓝 (F₀ (ψ u₀)), y ∈ e₀.source := by
        rw [hψ_at, hF₀_z₀]
        exact e₀.open_source.mem_nhds (mem_chart_source Euc4 m₀)
      exact (hcontF.comp hψ_cd.continuousAt).eventually hnhds
    have hev_norm_lt : ∀ᶠ u in 𝓝 u₀, ‖(euc4ToEuc2Prod (ψ u)).2‖ < 1 := by
      have hcont : ContinuousAt (fun u => ‖(euc4ToEuc2Prod (ψ u)).2‖) u₀ :=
        ((continuous_snd.comp euc4ProdCLEStep2.continuous).norm.continuousAt.comp hψ_cd.continuousAt)
      exact hcont.eventually (isOpen_Iio.mem_nhds (by
        change ‖(euc4ToEuc2Prod (ψ u₀)).2‖ < 1
        rw [hψ_at]; simp only [z₀, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv₀))
    have hev_eq : (π_v ∘ h) =ᶠ[𝓝 u₀] (fun u => (euc4ToEuc2Prod (ψ u)).2) := by
      filter_upwards [hev_h_src, hev_eh_tgt, hev_Fψ_src, hev_norm_lt] with u hu_src hu_tgt hF_src hnorm
      have hψ_src : ψ u ∈ Φ.source := Φ.map_target hu_tgt
      have heF : e₀ (F₀ (ψ u)) = e₀ (h u) := by
        change Φ (ψ u) = e₀ (h u)
        exact Φ.right_inv hu_tgt
      have hhu : h u = F₀ (ψ u) := (e₀.injOn hF_src hu_src heF).symm
      let θ_u : SphereS2 := ⟨sphereLocalParam4D θ₀ (euc4ToEuc2Prod (ψ u)).1, sphereLocalParam4D_mem_sphere θ₀ _⟩
      let v_u : ClosedD2 := ⟨(euc4ToEuc2Prod (ψ u)).2, mem_closedBall_zero_iff.mpr hnorm.le⟩
      have hhu_fr : h u = g.framing (θ_u, v_u) := by
        rw [hhu]; exact g.extMap_eq θ_u v_u
      change π_v (h u) = (euc4ToEuc2Prod (ψ u)).2
      rw [hhu_fr, hπ_framing]
    refine ⟨((euc4ProdCLEStep2.contDiff.snd.contDiffAt.comp u₀ hψ_cd).congr_of_eventuallyEq hev_eq), ?_⟩
    -- Compute `fderiv ℝ Φ.symm (e₀ m₀) = A.symm` via `Φ.symm ∘ (e₀ ∘ F₀) =ᶠ[𝓝 z₀] id`!
    have hev_left : (Φ.symm ∘ (e₀ ∘ F₀)) =ᶠ[𝓝 z₀] id := by
      filter_upwards [Φ.open_source.mem_nhds hz₀_Φ] with z hz
      exact Φ.left_inv hz
    have hcomp_id : (fderiv ℝ Φ.symm (e₀ m₀)).comp (A : Euc4 →L[ℝ] Euc4) = ContinuousLinearMap.id ℝ Euc4 := by
      have hfc := fderiv_comp z₀ (by change DifferentiableAt ℝ Φ.symm (e₀ (F₀ z₀)); rw [hF₀_z₀]; exact hcd_symm.differentiableAt (by simp))
        (hcd_F.differentiableAt (by simp))
      rw [hev_left.fderiv_eq, (hasFDerivAt_id z₀).fderiv] at hfc
      have hA_eq : fderiv ℝ (e₀ ∘ F₀) z₀ = (A : Euc4 →L[ℝ] Euc4) := hfd_F.fderiv
      dsimp only [Function.comp_apply] at hfc
      rw [hF₀_z₀, hA_eq] at hfc
      exact hfc.symm
    have hfd_symm : fderiv ℝ Φ.symm (e₀ m₀) = (A.symm : Euc4 →L[ℝ] Euc4) :=
      ContinuousLinearMap.ext fun v => by
        have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L (A.symm v)) hcomp_id
        simpa using h1
    have hfd_ψ : fderiv ℝ ψ u₀ = (A.symm : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (e₀ ∘ h) u₀) := by
      have h1 := fderiv_comp u₀ (hcd_symm.differentiableAt (by simp)) (hcd_h.differentiableAt (by simp))
      change fderiv ℝ (Φ.symm ∘ (e₀ ∘ h)) u₀ = _
      rw [h1]
      change (fderiv ℝ Φ.symm (e₀ m₀)).comp (fderiv ℝ (e₀ ∘ h) u₀) = _
      rw [hfd_symm]
    rw [hev_eq.fderiv_eq]
    have h2 := fderiv_comp u₀
      (((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp euc4ProdCLEStep2.toContinuousLinearMap).differentiableAt (x := ψ u₀))
      (hψ_cd.differentiableAt (by simp))
    have hlin : fderiv ℝ (⇑((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp euc4ProdCLEStep2.toContinuousLinearMap)) (ψ u₀) =
        (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp euc4ProdCLEStep2.toContinuousLinearMap :=
      ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp euc4ProdCLEStep2.toContinuousLinearMap).hasFDerivAt.fderiv
    change fderiv ℝ (⇑((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp euc4ProdCLEStep2.toContinuousLinearMap) ∘ ψ) u₀ = _
    rw [h2, hlin, hfd_ψ, ContinuousLinearMap.comp_assoc]
  -- Define the two smooth hemisphere projections `P_plus i` and `P_minus i` for each `i : F`.
  let hPlus : F → Euc 2 → M := fun i u => (belt i).extMap (sphereS2HemispherePlus u, (0 : Euc 2))
  let hMinus : F → Euc 2 → M := fun i u => (belt i).extMap (sphereS2HemisphereMinusOriented u, (0 : Euc 2))
  let U_plus : F → Set (Euc 2) := fun i => hPlus i ⁻¹' U_g
  let U_minus : F → Set (Euc 2) := fun i => hMinus i ⁻¹' U_g
  let P_plus : F → Euc 2 → Euc 2 := fun i => π_v ∘ hPlus i
  let P_minus : F → Euc 2 → Euc 2 := fun i => π_v ∘ hMinus i
  have hU_plus_open : ∀ i, IsOpen (U_plus i) := fun i =>
    hU_g_open.preimage (contMDiff_hemispherePlus_core (belt i)).continuous
  have hU_minus_open : ∀ i, IsOpen (U_minus i) := fun i =>
    hU_g_open.preimage (contMDiff_hemisphereMinus_core (belt i)).continuous
  have hP_plus_cd : ∀ i, ContDiffOn ℝ 1 (P_plus i) (U_plus i) := fun i u hu => by
    rcases hu with ⟨⟨θ₀, v₀⟩, ⟨_, hv₀⟩, hEq⟩
    exact ((hπ_comp_smooth_and_fderiv (hPlus i) (contMDiff_hemispherePlus_core (belt i))
      u θ₀ v₀ hv₀ hEq.symm).1.of_le (by simp)).contDiffWithinAt
  have hP_minus_cd : ∀ i, ContDiffOn ℝ 1 (P_minus i) (U_minus i) := fun i u hu => by
    rcases hu with ⟨⟨θ₀, v₀⟩, ⟨_, hv₀⟩, hEq⟩
    exact ((hπ_comp_smooth_and_fderiv (hMinus i) (contMDiff_hemisphereMinus_core (belt i))
      u θ₀ v₀ hv₀ hEq.symm).1.of_le (by simp)).contDiffWithinAt
  -- By 2D Sard (`volume_image_critical_eq_zero`), the finite union of all critical values has measure zero!
  let critPlus : F → Set (Euc 2) := fun i =>
    P_plus i '' {u ∈ U_plus i | LinearMap.det (fderiv ℝ (P_plus i) u).toLinearMap = 0}
  let critMinus : F → Set (Euc 2) := fun i =>
    P_minus i '' {u ∈ U_minus i | LinearMap.det (fderiv ℝ (P_minus i) u).toLinearMap = 0}
  let critAll : Set (Euc 2) := (⋃ i : F, critPlus i) ∪ (⋃ i : F, critMinus i)
  have hcrit_zero : MeasureTheory.volume critAll = 0 := by
    have h1 : MeasureTheory.volume (⋃ i : F, critPlus i) = 0 := by
      rw [MeasureTheory.measure_iUnion_null_iff]
      intro i
      exact volume_image_critical_eq_zero (hU_plus_open i)
        ((hP_plus_cd i).differentiableOn one_ne_zero)
    have h2 : MeasureTheory.volume (⋃ i : F, critMinus i) = 0 := by
      rw [MeasureTheory.measure_iUnion_null_iff]
      intro i
      exact volume_image_critical_eq_zero (hU_minus_open i)
        ((hP_minus_cd i).differentiableOn one_ne_zero)
    exact MeasureTheory.measure_union_null h1 h2
  have hball_ne : MeasureTheory.volume (Metric.ball (0 : Euc 2) ε) ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero MeasureTheory.volume (Metric.nonempty_ball.2 hε0)
  have hnot_sub : ¬ Metric.ball (0 : Euc 2) ε ⊆ critAll := fun hsub =>
    hball_ne (MeasureTheory.measure_mono_null hsub hcrit_zero)
  obtain ⟨v₀, hv₀_ball, hv₀_not⟩ := Set.not_subset.1 hnot_sub
  have hv₀_norm : ‖v₀‖ < ε := by simpa [Metric.mem_ball, dist_zero_right] using hv₀_ball
  have hv₀_lt1 : ‖v₀‖ < 1 := by linarith
  have hv₀_reg_plus : ∀ i : F, IsRegularValueOn (P_plus i) (U_plus i) v₀ := fun i u hu hPu hdet =>
    hv₀_not (Or.inl (mem_iUnion.mpr ⟨i, u, ⟨hu, hdet⟩, hPu⟩))
  have hv₀_reg_minus : ∀ i : F, IsRegularValueOn (P_minus i) (U_minus i) v₀ := fun i u hu hPu hdet =>
    hv₀_not (Or.inr (mem_iUnion.mpr ⟨i, u, ⟨hu, hdet⟩, hPu⟩))
  refine ⟨v₀, hv₀_norm, fun r₀ hr₀ hball => ?_⟩
  let g' := g.shiftFrameStep2 v₀ r₀ hr₀ hball
  let v₀D : ClosedD2 := ⟨v₀, mem_closedBall_zero_iff.mpr hv₀_lt1.le⟩
  have hg'_core : ∀ y : SphereS2, g'.core y = g.framing (y, v₀D) := fun y => by
    change g.framing (y, ⟨v₀ + r₀ • 0, _⟩) = g.framing (y, v₀D)
    congr 2; apply Subtype.ext; simp [v₀D]
  have hdet_ne : ∀ (i : F) (q : SphereS2 × SphereS2), (belt i).core q.1 = g'.core q.2 →
      let e₀ := chartAt Euc4 (annularSphereLocalCoreMap4D (belt i) q.1 (sphereLocalCoord4D q.1))
      LinearMap.det
        (transverseDiffMap (show 2 + 2 = 4 by norm_num)
          (e₀ ∘ annularSphereLocalCoreMap4D (belt i) q.1)
          (e₀ ∘ annularSphereLocalCoreMap4D g' q.2)
          (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2)).toLinearMap ≠ 0 := by
    intro i q hq
    let u₀ : Euc 2 := sphereLocalCoord4D q.1
    let w₀ : Euc 2 := sphereLocalCoord4D q.2
    let h_i : Euc 2 → M := annularSphereLocalCoreMap4D (belt i) q.1
    have hh_u₀ : h_i u₀ = g.framing (q.2, v₀D) := by
      change annularLocalCoreMap4D (belt i) q.1 (sphereLocalCoord4D q.1) = _
      rw [annularLocalCoreMap4D_apply_coord, hq, hg'_core]
    have hh_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ h_i := contMDiff_annularLocalCoreMap4D (belt i) q.1
    have hP_reg : Function.Bijective (fderiv ℝ (π_v ∘ h_i) u₀) := by
      rw [← det_ne_zero_iff_bijective]
      by_cases hq2 : 0 ≤ q.1.1 2
      · have hhi_eq : h_i = hPlus i := by
          funext u; change (belt i).extMap (sphereLocalParam4D q.1 u, 0) = _
          unfold sphereLocalParam4D; simp only [hq2, ↓reduceIte]; rfl
        rw [hhi_eq]
        exact hv₀_reg_plus i u₀ ⟨(q.2, v₀D), ⟨mem_univ _, hv₀_lt1⟩, by rw [← hhi_eq]; exact hh_u₀.symm⟩
          (by change π_v (hPlus i u₀) = v₀; rw [← hhi_eq, hh_u₀, hπ_framing])
      · have hhi_eq : h_i = hMinus i := by
          funext u; change (belt i).extMap (sphereLocalParam4D q.1 u, 0) = _
          unfold sphereLocalParam4D; simp only [hq2, ↓reduceIte]; rfl
        rw [hhi_eq]
        exact hv₀_reg_minus i u₀ ⟨(q.2, v₀D), ⟨mem_univ _, hv₀_lt1⟩, by rw [← hhi_eq]; exact hh_u₀.symm⟩
          (by change π_v (hMinus i u₀) = v₀; rw [← hhi_eq, hh_u₀, hπ_framing])
    let e₀ := chartAt Euc4 (h_i u₀)
    let F₀ : Euc4 → M := annularLocalFramedMap4D g q.2
    let z₀ : Euc4 := euc2ProdToEuc4 (w₀, v₀)
    let A : Euc4 ≃L[ℝ] Euc4 :=
      continuousLinearEquivOfDetNeZero (fderiv ℝ (e₀ ∘ F₀) z₀)
        ((det_ne_zero_iff_bijective _).mpr (by dsimp only [e₀, F₀, z₀, w₀]; rw [hh_u₀]; exact hg_bij q.2 v₀D))
    have hfd_P := (hπ_comp_smooth_and_fderiv h_i hh_sm u₀ q.2 v₀D hv₀_lt1 hh_u₀).2
    -- Relate `fderiv ℝ (e₀ ∘ annularSphereLocalCoreMap4D g' q.2) w₀` to `A ∘ inl4`!
    let inl4 : Euc 2 →L[ℝ] Euc4 :=
      euc4ProdCLEStep2.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))
    have hcore_comp : e₀ ∘ annularSphereLocalCoreMap4D g' q.2 =
        (e₀ ∘ F₀) ∘ (fun u : Euc 2 => inl4 u + euc2ProdToEuc4 (0, v₀)) := by
      funext u
      have harg : euc4ToEuc2Prod (inl4 u + euc2ProdToEuc4 (0, v₀)) = (u, v₀) := by
        apply Prod.ext <;> (ext k; fin_cases k <;> simp [inl4, euc4ProdCLEStep2, euc4ToEuc2Prod, euc2ProdToEuc4])
      change e₀ (g.extMap (sphereLocalParam4D q.2 u, v₀ + r₀ • 0)) =
        e₀ (g.extMap (sphereLocalParam4D q.2 (euc4ToEuc2Prod _).1, (euc4ToEuc2Prod _).2))
      rw [harg, smul_zero, add_zero]
    have harg_w₀ : inl4 w₀ + euc2ProdToEuc4 (0, v₀) = z₀ := by
      ext k; fin_cases k <;> simp [inl4, z₀, euc4ProdCLEStep2, euc2ProdToEuc4]
    have hcd_F : ContDiffAt ℝ ∞ (e₀ ∘ F₀) z₀ := by
      simpa only [e₀, hh_u₀, F₀, z₀, w₀] using contDiffAt_chart_annularLocalFramedMap4D_at g q.2 v₀D
    have hfd_T : fderiv ℝ (e₀ ∘ annularSphereLocalCoreMap4D g' q.2) w₀ =
        (A : Euc4 →L[ℝ] Euc4).comp inl4 := by
      have h1 : HasFDerivAt (fun u : Euc 2 => inl4 u + euc2ProdToEuc4 (0, v₀)) inl4 w₀ :=
        inl4.hasFDerivAt.add_const _
      have h2 : HasFDerivAt (e₀ ∘ F₀) (A : Euc4 →L[ℝ] Euc4) (inl4 w₀ + euc2ProdToEuc4 (0, v₀)) := by
        rw [harg_w₀]; exact (hcd_F.differentiableAt (by simp)).hasFDerivAt
      rw [hcore_comp, (h2.comp w₀ h1).fderiv]
    -- Show `transverseDiffMap` is injective (hence `det ≠ 0`) in 5 lines of pure linear algebra!
    rw [det_ne_zero_iff_injective, injective_iff_map_eq_zero]
    intro z hz
    let a : Euc 2 := projLeft (show 2 + 2 = 4 by norm_num) z
    let b : Euc 2 := projRight (show 2 + 2 = 4 by norm_num) z
    have hsum0 : fderiv ℝ (e₀ ∘ h_i) u₀ a + A (inl4 b) = 0 := by
      have hz' : fderiv ℝ (e₀ ∘ h_i) u₀ a +
          fderiv ℝ (e₀ ∘ annularSphereLocalCoreMap4D g' q.2) w₀ b = 0 := by
        simpa [transverseDiffMap, a, b, e₀, h_i, u₀, w₀] using hz
      rw [hfd_T] at hz'
      rw [ContinuousLinearMap.comp_apply] at hz'
      exact hz'
    have hAinv : A.symm (fderiv ℝ (e₀ ∘ h_i) u₀ a) + inl4 b = 0 := by
      have := congrArg A.symm hsum0
      simpa [map_add, map_zero] using this
    have hsnd : (fderiv ℝ (π_v ∘ h_i) u₀) a = 0 := by
      have h := congrArg (fun v : Euc4 => (euc4ToEuc2Prod v).2) hAinv
      have hinl2 : (euc4ToEuc2Prod (inl4 b)).2 = 0 := by
        ext k; fin_cases k <;> simp [inl4, euc4ProdCLEStep2, euc4ToEuc2Prod, euc2ProdToEuc4]
      have hadd2 : (euc4ToEuc2Prod (A.symm (fderiv ℝ (e₀ ∘ h_i) u₀ a) + inl4 b)).2 =
          (euc4ToEuc2Prod (A.symm (fderiv ℝ (e₀ ∘ h_i) u₀ a))).2 + (euc4ToEuc2Prod (inl4 b)).2 := by
        ext k; fin_cases k <;> simp [euc4ToEuc2Prod]
      rw [hadd2, hinl2, add_zero] at h
      have hzero2 : (euc4ToEuc2Prod (0 : Euc4)).2 = 0 := by
        ext k; fin_cases k <;> simp [euc4ToEuc2Prod]
      rw [hzero2] at h
      rw [hfd_P]
      exact h
    have ha0 : a = 0 := hP_reg.1 (hsnd.trans (map_zero _).symm)
    have hb0 : b = 0 := by
      rw [ha0, map_zero, map_zero, zero_add] at hAinv
      have := congrArg (fun v : Euc4 => (euc4ToEuc2Prod v).1) hAinv
      ext k
      have hk := congrArg (fun v : Euc 2 => v k) this
      fin_cases k <;> simpa [inl4, euc4ProdCLEStep2, euc4ToEuc2Prod, euc2ProdToEuc4] using hk
    rw [← prodEucEquiv_projLeft_projRight (show 2 + 2 = 4 by norm_num) z]
    change prodEucEquiv (show 2 + 2 = 4 by norm_num) (a, b) = 0
    rw [ha0, hb0]; exact map_zero _
  refine ⟨?_, ?_, ?_⟩
  · -- Finiteness via 2D `regular_preimage_finite_of_isCompact` on the two hemispheres!
    intro i
    have hRange_cl : IsClosed (Set.range g'.core) := (isCompact_range g'.core.continuous).isClosed
    have hRange_sub : Set.range g'.core ⊆ U_g := by
      rintro _ ⟨y, rfl⟩; rw [hg'_core y]; exact ⟨(y, v₀D), ⟨mem_univ _, hv₀_lt1⟩, rfl⟩
    let K_plus : Set (Euc 2) := Metric.closedBall (0 : Euc 2) 1 ∩ hPlus i ⁻¹' Set.range g'.core
    let K_minus : Set (Euc 2) := Metric.closedBall (0 : Euc 2) 1 ∩ hMinus i ⁻¹' Set.range g'.core
    have hK_plus_cpt : IsCompact K_plus :=
      (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
        (isClosed_closedBall.inter (hRange_cl.preimage (contMDiff_hemispherePlus_core (belt i)).continuous))
        Set.inter_subset_left
    have hK_minus_cpt : IsCompact K_minus :=
      (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
        (isClosed_closedBall.inter (hRange_cl.preimage (contMDiff_hemisphereMinus_core (belt i)).continuous))
        Set.inter_subset_left
    have hfin_plus : (P_plus i ⁻¹' {v₀} ∩ K_plus).Finite :=
      regular_preimage_finite_of_isCompact (hU_plus_open i) (hP_plus_cd i) (hv₀_reg_plus i)
        hK_plus_cpt (fun u hu => hRange_sub hu.2)
    have hfin_minus : (P_minus i ⁻¹' {v₀} ∩ K_minus).Finite :=
      regular_preimage_finite_of_isCompact (hU_minus_open i) (hP_minus_cd i) (hv₀_reg_minus i)
        hK_minus_cpt (fun u hu => hRange_sub hu.2)
    let toSPlus : Euc 2 → SphereS2 := fun u => ⟨sphereS2HemispherePlus u, sphereS2HemispherePlus_mem_sphere u⟩
    let toSMinus : Euc 2 → SphereS2 := fun u => ⟨sphereS2HemisphereMinusOriented u, sphereS2HemisphereMinus_mem_sphere _⟩
    have hX_fin : {x : SphereS2 | (belt i).core x ∈ Set.range g'.core}.Finite := by
      refine ((hfin_plus.image toSPlus).union (hfin_minus.image toSMinus)).subset ?_
      intro x hx
      rcases hx with ⟨y, hy⟩
      have hu_ball : sphereLocalCoord4D x ∈ Metric.closedBall (0 : Euc 2) 1 :=
        sphereLocalCoord4D_mem_closedBall_one x
      by_cases hx2 : 0 ≤ x.1 2
      · left
        refine ⟨sphereLocalCoord4D x, ⟨?_, hu_ball, ?_⟩, ?_⟩
        · change π_v (hPlus i (sphereLocalCoord4D x)) = v₀
          have h1 : hPlus i (sphereLocalCoord4D x) = (belt i).core x := by
            have := annularLocalCoreMap4D_apply_coord (belt i) x
            unfold annularLocalCoreMap4D sphereLocalParam4D at this
            simpa [hx2, hPlus] using this
          rw [h1, ← hy, hg'_core y, hπ_framing]
        · change hPlus i (sphereLocalCoord4D x) ∈ Set.range g'.core
          have h1 : hPlus i (sphereLocalCoord4D x) = (belt i).core x := by
            have := annularLocalCoreMap4D_apply_coord (belt i) x
            unfold annularLocalCoreMap4D sphereLocalParam4D at this
            simpa [hx2, hPlus] using this
          rw [h1]; exact ⟨y, hy⟩
        · apply Subtype.ext
          have := sphereLocalParam4D_apply_coord x
          unfold sphereLocalParam4D at this
          simpa [toSPlus, hx2] using this
      · right
        refine ⟨sphereLocalCoord4D x, ⟨?_, hu_ball, ?_⟩, ?_⟩
        · change π_v (hMinus i (sphereLocalCoord4D x)) = v₀
          have h1 : hMinus i (sphereLocalCoord4D x) = (belt i).core x := by
            have := annularLocalCoreMap4D_apply_coord (belt i) x
            unfold annularLocalCoreMap4D sphereLocalParam4D at this
            simpa [hx2, hMinus] using this
          rw [h1, ← hy, hg'_core y, hπ_framing]
        · change hMinus i (sphereLocalCoord4D x) ∈ Set.range g'.core
          have h1 : hMinus i (sphereLocalCoord4D x) = (belt i).core x := by
            have := annularLocalCoreMap4D_apply_coord (belt i) x
            unfold annularLocalCoreMap4D sphereLocalParam4D at this
            simpa [hx2, hMinus] using this
          rw [h1]; exact ⟨y, hy⟩
        · apply Subtype.ext
          have := sphereLocalParam4D_apply_coord x
          unfold sphereLocalParam4D at this
          simpa [toSMinus, hx2] using this
    have hg'_core_inj : Function.Injective g'.core := fun y₁ y₂ hEq => by
      rw [hg'_core y₁, hg'_core y₂] at hEq
      exact (Prod.mk.inj (hg_inj hEq)).1
    have hfst_inj : Set.InjOn Prod.fst {q : SphereS2 × SphereS2 | (belt i).core q.1 = g'.core q.2} :=
      fun q₁ hq₁ q₂ hq₂ hfst =>
        Prod.ext hfst (hg'_core_inj (hq₁.symm.trans ((congrArg (belt i).core hfst).trans hq₂)))
    exact Set.Finite.of_finite_image (hX_fin.subset (by rintro _ ⟨q, hq, rfl⟩; exact ⟨q.2, hq.symm⟩)) hfst_inj
  · -- `IsManifoldTransverseAt 4`
    intro i q hq _
    exact (transverseDiffMap_det_ne_zero_iff (show 2 + 2 = 4 by norm_num) _ _ _ _).1 (hdet_ne i q hq)
  · -- `manifoldTransverseSign4D orient ≠ 0`
    intro orient i q hq
    unfold manifoldTransverseSign4D
    have hcs : orient.chartSign (chartAt Euc4 (annularSphereLocalCoreMap4D (belt i) q.1 (sphereLocalCoord4D q.1)))
        (annularSphereLocalCoreMap4D (belt i) q.1 (sphereLocalCoord4D q.1)) ≠ 0 := by
      rcases orient.chartSign_eq_pm_one
          (chartAt Euc4 (annularSphereLocalCoreMap4D (belt i) q.1 (sphereLocalCoord4D q.1)))
          (IsManifold.chart_mem_maximalAtlas _)
          (annularSphereLocalCoreMap4D (belt i) q.1 (sphereLocalCoord4D q.1))
          (mem_chart_source Euc4 _) with h | h <;> simp [h]
    have hts : transverseSign (show 2 + 2 = 4 by norm_num)
        (chartAt Euc4 (annularSphereLocalCoreMap4D (belt i) q.1 (sphereLocalCoord4D q.1)) ∘
          annularSphereLocalCoreMap4D (belt i) q.1)
        (chartAt Euc4 (annularSphereLocalCoreMap4D (belt i) q.1 (sphereLocalCoord4D q.1)) ∘
          annularSphereLocalCoreMap4D g' q.2)
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0 := by
      have hne := hdet_ne i q hq
      unfold transverseSign
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hnot : ¬ (0 < LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) _ _ _ _).toLinearMap) :=
          not_lt.2 hlt.le
        simp [hnot, hlt]
      · simp [hgt]
    exact mul_ne_zero hcs hts

/-- **Theorem 3 — Initial Transversality Isotopy `att' ⋔ belt` on `Regular23HandleCobordism5D`
(`exists_initial_transverse_upperHalf_isotopy_5d`)**:
Given ANY `R : Regular23HandleCobordism5D` with smooth regular `(belt, att)` realizing `R.loTube`
and `R.hiTube`, constructs via simultaneous 2D Sard normal pushoffs inside pairwise disjoint tubes:
- `att' : κ → AnnularCInfFramedSphere M_mid ∅` (injective, `LocallyFinite`, pairwise disjoint, all-`v`
  bijective `fderiv`, and finitely & transversely meeting EVERY `belt i`),
- `R_slid : Regular23HandleCobordism5D` (realized via `slideUpper3Handles_5d` with `‖w‖ < 4 / 5`
  support, preserving `R_slid.C = R.C`, `R_slid.lo = R.lo`, pointwise `collarHiHomeo.symm`,
  `((R_slid.hi.h3Chart j).symm q).1 ∈ R.hi.H3 j` — hence preserving ANY `Regular23SlabControl5D`
  with the **EXACT SAME `K`** — and `R_slid.hiTube j (θ, 0) = (att' j).core θ`!),
- `R' : Regular23HandleCobordism5D` (`= shrinkUpper3Handles_5d R_slid Set.univ s`) with
  `R'.C = R.C`, `R'.lo = R.lo`, `R'.loTube = R.loTube`, `Set.range (R'.hiTube j) ⊆ Set.range (R.hiTube j)`,
  and uniform `cT' = 1 / 2`: `R'.hiTube j (θ, w) = (att' j).framing (θ, (1 / 2) • w)`! -/
theorem exists_initial_transverse_upperHalf_isotopy_5d
    {W M₀ M_mid M₁ ι κ : Type}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (belt : ι → AnnularCInfFramedSphere M_mid ∅)
    (att : κ → AnnularCInfFramedSphere M_mid ∅)
    (hatt_reg : ∀ j, (att j).IsRegular)
    (cS : ι → ℝ) (hcS_pos : ∀ i, 0 < cS i) (hcS_le : ∀ i, cS i ≤ 1 / 2)
    (cT : κ → ℝ) (hcT_pos : ∀ j, 0 < cT j) (hcT_le : ∀ j, cT j ≤ 1 / 2)
    (hloTube_eq : ∀ (i : ι) (u : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3),
      R.loTube i (u, θ) = (belt i).framing (θ, ⟨cS i • u.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcS_pos i)]
        have hu : ‖u.1‖ ≤ 2 := mem_closedBall_zero_iff.mp u.2
        nlinarith only [hu, hcS_pos i, hcS_le i]⟩))
    (hhiTube_eq : ∀ (j : κ) (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2),
      R.hiTube j (θ, w) = (att j).framing (θ, ⟨cT j • w.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcT_pos j)]
        have hw : ‖w.1‖ ≤ 2 := mem_closedBall_zero_iff.mp w.2
        nlinarith only [hw, hcT_pos j, hcT_le j]⟩)) :
    ∃ (R_slid R' : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
      (att' : κ → AnnularCInfFramedSphere M_mid ∅)
      (hR_slid_C : R_slid.C = R.C)
      (hR'_C : R'.C = R.C),
      -- `R_slid` properties (exact `Regular23SlabControl5D` preservation with ZERO loss in `K`!)
      R_slid.lo = hR_slid_C ▸ R.lo ∧
      R_slid.loTube = R.loTube ∧
      (∀ (m₁ : M₁) (s : unitInterval),
        (R_slid.hi.collarHiHomeo.symm (m₁, s)).1.1 = (R.hi.collarHiHomeo.symm (m₁, s)).1.1) ∧
      (∀ (j : κ) (q : ModelH3),
        ∃ q₀ : ModelH3, ((R_slid.hi.h3Chart j).symm q).1.1 = ((R.hi.h3Chart j).symm q₀).1.1) ∧
      (∀ (j : κ) (θ : unitSphere 3),
        R_slid.hiTube j (θ, ⟨0, mem_closedBall_self (by norm_num)⟩) = (att' j).core θ) ∧
      -- `R'` properties (uniform `cT' = 1 / 2` and `Set.range (R'.hiTube j) ⊆ Set.range (R.hiTube j)`)
      R'.lo = hR'_C ▸ R.lo ∧
      R'.loTube = R.loTube ∧
      (∀ j, Set.range (R'.hiTube j) ⊆ Set.range (R.hiTube j)) ∧
      (∀ (j : κ) (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2),
        R'.hiTube j (θ, w) = (att' j).framing (θ, ⟨(1 / 2 : ℝ) • w.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          have hw : ‖w.1‖ ≤ 2 := mem_closedBall_zero_iff.mp w.2; linarith⟩)) ∧
      -- `att'` regularity, injectivity, local finiteness, disjointness, and transversality to ALL `belt i`!
      (∀ j, Function.Injective (att' j).framing) ∧
      LocallyFinite (fun j => Set.range (att' j).framing) ∧
      Pairwise (Disjoint on fun j => Set.range (att' j).framing) ∧
      (∀ (j : κ) (θ : SphereS2) (v : ClosedD2),
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 ((att' j).framing (θ, v)) ∘ annularSphereLocalFramedMap4D (att' j) θ)
            (euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1)))) ∧
      (∀ i j, {q : SphereS2 × SphereS2 | (belt i).core q.1 = (att' j).core q.2}.Finite) ∧
      (∀ i j (q : SphereS2 × SphereS2), (belt i).core q.1 = (att' j).core q.2 →
        IsManifoldTransverseAt 4
          (annularSphereLocalCoreMap4D (belt i) q.1)
          (annularSphereLocalCoreMap4D (att' j) q.2)
          (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2)) ∧
      (∀ (orient : SmoothOrientation4D M_mid) i j (q : SphereS2 × SphereS2),
        (belt i).core q.1 = (att' j).core q.2 →
        manifoldTransverseSign4D orient
          (annularSphereLocalCoreMap4D (belt i) q.1)
          (annularSphereLocalCoreMap4D (att' j) q.2)
          (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) := by
  classical
  have : CompactSpace (unitSphere 3) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace (Metric.closedBall (0 : Euc 2) 2) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 2)
  -- Step 1: For each `j`, pick all-`v` bijectivity radius `ρ_max j ≤ 1 / 2`, set `ρ_j := min (ρ_max j) (cT j / 2)`,
  -- and apply 2D Sard pushoff inside the finite set `F_j` of lower tubes meeting `Set.range (R.hiTube j)`!
  choose ρ_max hρ_pos hρ_half hρ_bij using fun j => (att j).exists_allV_bijective_radius (hatt_reg j)
  let ρ : κ → ℝ := fun j => min (ρ_max j) (cT j / 2)
  have hρ_j_pos : ∀ j, 0 < ρ j := fun j => lt_min (hρ_pos j) (half_pos (hcT_pos j))
  have hρ_j_le_max : ∀ j, ρ j ≤ ρ_max j := fun j => min_le_left _ _
  have hρ_j_le_half_cT : ∀ j, ρ j ≤ cT j / 2 := fun j => min_le_right _ _
  -- Shrunk intermediate sphere `g_base j := (att j).shiftFrameStep2 0 (ρ j)`: injective AND all-`v` bijective!
  let g_base : κ → AnnularCInfFramedSphere M_mid ∅ := fun j =>
    (att j).shiftFrameStep2 0 (ρ j) (hρ_j_pos j)
      (by rw [norm_zero, zero_add]; linarith [hρ_j_le_max j, hρ_half j])
  have hg_base_inj : ∀ j, Function.Injective (g_base j).framing := fun j p₁ p₂ hEq => by
    let w₁ : Metric.closedBall (0 : Euc 2) 2 := ⟨((cT j)⁻¹ * ρ j) • p₁.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos (inv_pos.mpr (hcT_pos j)) (hρ_j_pos j))]
      have h1 : (cT j)⁻¹ * ρ j ≤ 1 / 2 := by
        rw [inv_mul_le_iff₀ (hcT_pos j)]; linarith [hρ_j_le_half_cT j]
      nlinarith [mem_closedBall_zero_iff.mp p₁.2.2, norm_nonneg p₁.2.1]⟩
    let w₂ : Metric.closedBall (0 : Euc 2) 2 := ⟨((cT j)⁻¹ * ρ j) • p₂.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos (inv_pos.mpr (hcT_pos j)) (hρ_j_pos j))]
      have h1 : (cT j)⁻¹ * ρ j ≤ 1 / 2 := by
        rw [inv_mul_le_iff₀ (hcT_pos j)]; linarith [hρ_j_le_half_cT j]
      nlinarith [mem_closedBall_zero_iff.mp p₂.2.2, norm_nonneg p₂.2.1]⟩
    have ht1 : R.hiTube j (p₁.1, w₁) = (g_base j).framing p₁ := by
      refine (hhiTube_eq j p₁.1 w₁).trans ?_
      change (att j).framing (p₁.1, ⟨cT j • (((cT j)⁻¹ * ρ j) • p₁.2.1), _⟩) =
        (att j).framing (p₁.1, ⟨0 + ρ j • p₁.2.1, _⟩)
      congr 2; apply Subtype.ext; dsimp only
      rw [zero_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ (hcT_pos j).ne', one_mul]
    have ht2 : R.hiTube j (p₂.1, w₂) = (g_base j).framing p₂ := by
      refine (hhiTube_eq j p₂.1 w₂).trans ?_
      change (att j).framing (p₂.1, ⟨cT j • (((cT j)⁻¹ * ρ j) • p₂.2.1), _⟩) =
        (att j).framing (p₂.1, ⟨0 + ρ j • p₂.2.1, _⟩)
      congr 2; apply Subtype.ext; dsimp only
      rw [zero_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ (hcT_pos j).ne', one_mul]
    have h := R.injective_hiTube j (ht1.trans (hEq.trans ht2.symm))
    exact Prod.ext (Prod.mk.inj h).1
      (Subtype.ext (smul_right_injective (Euc 2)
        (mul_ne_zero (inv_ne_zero (hcT_pos j).ne') (hρ_j_pos j).ne')
        (congrArg Subtype.val (Prod.mk.inj h).2)))
  have hg_base_bij : ∀ j (θ : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((g_base j).framing (θ, v)) ∘ annularSphereLocalFramedMap4D (g_base j) θ)
          (euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1))) := fun j θ v =>
    hρ_bij j 0 (ρ j) (hρ_j_pos j) (by simpa using hρ_j_le_max j) θ v
  -- For each `j`, only finitely many `i : ι` have `Set.range (R.loTube i)` meeting `Set.range (R.hiTube j)`!
  have hF_fin : ∀ j : κ, {i : ι | (Set.range (R.loTube i) ∩ Set.range (R.hiTube j)).Nonempty}.Finite := fun j =>
    R.locallyFinite_loTube.finite_nonempty_inter_compact (isCompact_range (R.continuous_hiTube j))
  -- Choose `u₀ j : Euc 2` with `‖u₀ j‖ < 1 / 4` (in `g_base j` normal coordinates) by 2D Sard!
  have hchoose_u : ∀ j : κ,
      ∃ u₀ : Euc 2, ‖u₀‖ < 1 / 4 ∧
        ∀ (r_sub : ℝ) (hr_sub : 0 < r_sub) (hball : ‖u₀‖ + r_sub ≤ 1),
          let g' := (g_base j).shiftFrameStep2 u₀ r_sub hr_sub hball
          (∀ i : ι, {q : SphereS2 × SphereS2 | (belt i).core q.1 = g'.core q.2}.Finite) ∧
          (∀ (i : ι) (q : SphereS2 × SphereS2), (belt i).core q.1 = g'.core q.2 →
            IsManifoldTransverseAt 4
              (annularSphereLocalCoreMap4D (belt i) q.1)
              (annularSphereLocalCoreMap4D g' q.2)
              (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2)) ∧
          (∀ (orient : SmoothOrientation4D M_mid) (i : ι) (q : SphereS2 × SphereS2),
            (belt i).core q.1 = g'.core q.2 →
            manifoldTransverseSign4D orient
              (annularSphereLocalCoreMap4D (belt i) q.1)
              (annularSphereLocalCoreMap4D g' q.2)
              (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) := by
    intro j
    let : Fintype ↥{i : ι | (Set.range (R.loTube i) ∩ Set.range (R.hiTube j)).Nonempty} :=
      (hF_fin j).fintype
    obtain ⟨u₀, hu₀_norm, hspec⟩ := exists_sard_normal_pushoff_transverse_4d
      (g_base j) (hg_base_inj j) (hg_base_bij j)
      (fun i : ↥{i : ι | (Set.range (R.loTube i) ∩ Set.range (R.hiTube j)).Nonempty} => belt i.1)
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
    refine ⟨u₀, hu₀_norm, fun r_sub hr_sub hball => ?_⟩
    let g' := (g_base j).shiftFrameStep2 u₀ r_sub hr_sub hball
    have hcore_in_hi : ∀ y : SphereS2, g'.core y ∈ Set.range (R.hiTube j) := fun y => by
      have hu₀_le : ‖u₀‖ ≤ 1 := by linarith
      let w_y : Metric.closedBall (0 : Euc 2) 2 := ⟨((cT j)⁻¹ * ρ j) • u₀, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (mul_pos (inv_pos.mpr (hcT_pos j)) (hρ_j_pos j))]
        have h1 : (cT j)⁻¹ * ρ j ≤ 1 / 2 := by
          rw [inv_mul_le_iff₀ (hcT_pos j)]; linarith [hρ_j_le_half_cT j]
        nlinarith [norm_nonneg u₀]⟩
      refine ⟨(y, w_y), ?_⟩
      refine (hhiTube_eq j y w_y).trans ?_
      change (att j).framing (y, ⟨cT j • (((cT j)⁻¹ * ρ j) • u₀), _⟩) =
        (att j).framing (y, ⟨0 + ρ j • (u₀ + r_sub • 0), _⟩)
      congr 2; apply Subtype.ext; dsimp only
      rw [smul_zero, add_zero, zero_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ (hcT_pos j).ne', one_mul]
    have hbelt_in_lo : ∀ (i : ι) (x : SphereS2), (belt i).core x ∈ Set.range (R.loTube i) := fun i x => by
      refine ⟨(⟨0, mem_closedBall_self (by norm_num)⟩, x), ?_⟩
      refine (hloTube_eq i ⟨0, mem_closedBall_self (by norm_num)⟩ x).trans ?_
      change (belt i).framing (x, ⟨cS i • 0, _⟩) = (belt i).framing (x, ⟨0, _⟩)
      congr 2; apply Subtype.ext; dsimp only; simp
    have hmemF : ∀ (i : ι) (q : SphereS2 × SphereS2), (belt i).core q.1 = g'.core q.2 →
        i ∈ {k : ι | (Set.range (R.loTube k) ∩ Set.range (R.hiTube j)).Nonempty} := fun i q hq =>
      ⟨(belt i).core q.1, hbelt_in_lo i q.1, hq ▸ hcore_in_hi q.2⟩
    obtain ⟨hfinF, htrF, hsgnF⟩ := hspec r_sub hr_sub hball
    refine ⟨fun i => ?_, fun i q hq => htrF ⟨i, hmemF i q hq⟩ q hq,
      fun orient i q hq => hsgnF orient ⟨i, hmemF i q hq⟩ q hq⟩
    by_cases hi : i ∈ {k : ι | (Set.range (R.loTube k) ∩ Set.range (R.hiTube j)).Nonempty}
    · exact hfinF ⟨i, hi⟩
    · have hemp : {q : SphereS2 × SphereS2 | (belt i).core q.1 = g'.core q.2} = ∅ := by
        ext q; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hq; exact hi (hmemF i q hq)
      rw [hemp]; exact Set.finite_empty
  choose u₀ hu₀_lt hSard using hchoose_u
  -- Step 2: Translate into `R.hiTube j` coordinates: `w₀ j := ((cT j)⁻¹ * ρ j) • u₀ j` has `‖w₀ j‖ < 1 / 8 ≤ 1 / 4`!
  let w₀ : κ → Euc 2 := fun j => ((cT j)⁻¹ * ρ j) • u₀ j
  have hw₀_le : ∀ j, ‖w₀ j‖ ≤ 1 / 4 := fun j => by
    dsimp only [w₀]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (inv_pos.mpr (hcT_pos j)) (hρ_j_pos j))]
    have h1 : (cT j)⁻¹ * ρ j ≤ 1 / 2 := by
      rw [inv_mul_le_iff₀ (hcT_pos j)]; linarith [hρ_j_le_half_cT j]
    nlinarith [hu₀_lt j, norm_nonneg (u₀ j)]
  -- Step 3: Realize `w₀` on `R` via `exists_shiftUpper3Handles45_5d` (preserving `Regular23SlabControl5D` with exact `K`!)
  obtain ⟨R_slid, hR_slid_C, hR_slid_lo, hR_slid_loTube, hR_slid_hiTube, hR_slid_col, hR_slid_H3⟩ :=
    exists_shiftUpper3Handles45_5d R w₀ hw₀_le
  -- Step 4: Shrink `R_slid` by `s j := min (1 / 8) (ρ j / (4 * cT j))` so `R'.hiTube j (θ, w) = (att' j).framing (θ, (1/2) • w)`!
  let s : κ → ℝ := fun j => min (1 / 8) (ρ j / (4 * cT j))
  have hs_pos : ∀ j, 0 < s j := fun j => lt_min (by norm_num) (div_pos (hρ_j_pos j) (by linarith [hcT_pos j]))
  have hs_le_eighth : ∀ j, s j ≤ 1 / 8 := fun j => min_le_left _ _
  have hs_le_half : ∀ j, s j ≤ 1 / 2 := fun j => le_trans (hs_le_eighth j) (by norm_num)
  let r_sub : κ → ℝ := fun j => 2 * cT j * s j / ρ j
  have hr_sub_pos : ∀ j, 0 < r_sub j := fun j =>
    div_pos (mul_pos (by linarith [hcT_pos j]) (hs_pos j)) (hρ_j_pos j)
  have hr_sub_le_half : ∀ j, r_sub j ≤ 1 / 2 := fun j => by
    have hle : s j ≤ ρ j / (4 * cT j) := min_le_right _ _
    have h4c : 0 < 4 * cT j := by linarith [hcT_pos j]
    have hmul : s j * (4 * cT j) ≤ ρ j := (le_div_iff₀ h4c).mp hle
    dsimp only [r_sub]
    rw [div_le_iff₀ (hρ_j_pos j)]
    linarith
  have hball_sub : ∀ j, ‖u₀ j‖ + r_sub j ≤ 1 := fun j => by linarith [hu₀_lt j, hr_sub_le_half j]
  let att' : κ → AnnularCInfFramedSphere M_mid ∅ := fun j =>
    (g_base j).shiftFrameStep2 (u₀ j) (r_sub j) (hr_sub_pos j) (hball_sub j)
  let R' := shrinkUpper3Handles_5d R_slid Set.univ s hs_pos hs_le_half
  -- Check `R_slid.hiTube j (θ, 0) = (att' j).core θ`!
  have hR_slid_core : ∀ (j : κ) (θ : unitSphere 3),
      R_slid.hiTube j (θ, ⟨0, mem_closedBall_self (by norm_num)⟩) = (att' j).core θ := fun j θ => by
    rw [hR_slid_hiTube j θ ⟨0, mem_closedBall_self (by norm_num)⟩]
    have h0 : ((ballShiftIsotopy45 (w₀ j) (hw₀_le j)).homeo 1 ⟨0, mem_closedBall_self (by norm_num)⟩).1 = w₀ j := by
      rw [ballShiftIsotopy45_apply_inner (w₀ j) (hw₀_le j) _ (by simp)]; simp
    refine (hhiTube_eq j θ _).trans ?_
    change (att j).framing (θ, ⟨cT j • ((ballShiftIsotopy45 (w₀ j) (hw₀_le j)).homeo 1 _).1, _⟩) =
      (att j).framing (θ, ⟨0 + ρ j • (u₀ j + r_sub j • 0), _⟩)
    congr 2; apply Subtype.ext; dsimp only
    rw [h0, smul_zero, add_zero, zero_add]
    dsimp only [w₀]; rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ (hcT_pos j).ne', one_mul]
  -- Check `R'.hiTube j (θ, w) = (att' j).framing (θ, (1/2) • w)`!
  have hR'_hiTube : ∀ (j : κ) (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2),
      R'.hiTube j (θ, w) = (att' j).framing (θ, ⟨(1 / 2 : ℝ) • w.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hw : ‖w.1‖ ≤ 2 := mem_closedBall_zero_iff.mp w.2; linarith⟩) := fun j θ w => by
    rw [shrinkUpper3Handles_5d_hiTube_mem R_slid Set.univ s hs_pos hs_le_half (mem_univ j) θ w,
      hR_slid_hiTube j θ _]
    let sw : Metric.closedBall (0 : Euc 2) 2 := ⟨s j • w.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hs_pos j)]
      nlinarith [hs_le_eighth j, mem_closedBall_zero_iff.mp w.2, norm_nonneg w.1]⟩
    have hsw_le : ‖sw.1‖ ≤ 1 / 4 := by
      change ‖s j • w.1‖ ≤ 1 / 4
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs_pos j)]
      nlinarith [hs_le_eighth j, mem_closedBall_zero_iff.mp w.2, norm_nonneg w.1]
    have hshift : ((ballShiftIsotopy45 (w₀ j) (hw₀_le j)).homeo 1 sw).1 = s j • w.1 + w₀ j :=
      ballShiftIsotopy45_apply_inner (w₀ j) (hw₀_le j) sw hsw_le
    refine (hhiTube_eq j θ _).trans ?_
    change (att j).framing (θ, ⟨cT j • ((ballShiftIsotopy45 (w₀ j) (hw₀_le j)).homeo 1 sw).1, _⟩) =
      (att j).framing (θ, ⟨0 + ρ j • (u₀ j + r_sub j • ((1 / 2 : ℝ) • w.1)), _⟩)
    congr 2; apply Subtype.ext; dsimp only
    rw [hshift, zero_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    dsimp only [w₀, r_sub]
    rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ (hcT_pos j).ne', one_mul, add_comm]
    congr 1; congr 1
    field_simp [(hρ_j_pos j).ne']
  -- Check `Set.range (att' j).framing = Set.range (R'.hiTube j)`!
  have hrange_att' : ∀ j, Set.range (att' j).framing = Set.range (R'.hiTube j) := fun j => by
    ext m; constructor
    · rintro ⟨⟨θ, v⟩, rfl⟩
      let w : Metric.closedBall (0 : Euc 2) 2 := ⟨(2 : ℝ) • v.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [mem_closedBall_zero_iff.mp v.2]⟩
      refine ⟨(θ, w), ?_⟩
      rw [hR'_hiTube j θ w]
      congr 2; apply Subtype.ext; change (1 / 2 : ℝ) • ((2 : ℝ) • v.1) = v.1
      rw [smul_smul]; norm_num
    · rintro ⟨⟨θ, w⟩, rfl⟩
      rw [hR'_hiTube j θ w]; exact ⟨_, rfl⟩
  -- Check all-`v` bijectivity of `att' j` (from `hρ_bij j` since `att' j` is `att j` shifted by `ρ j • u₀ j` and scaled by `ρ j * r_sub j`)!
  have hatt'_bij : ∀ (j : κ) (θ : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((att' j).framing (θ, v)) ∘ annularSphereLocalFramedMap4D (att' j) θ)
          (euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1))) := fun j θ v => by
    let v_tot : Euc 2 := ρ j • u₀ j
    let r_tot : ℝ := ρ j * r_sub j
    have hr_tot_pos : 0 < r_tot := mul_pos (hρ_j_pos j) (hr_sub_pos j)
    have hsum_le : ‖v_tot‖ + r_tot ≤ ρ_max j := by
      have h1 : ‖v_tot‖ = ρ j * ‖u₀ j‖ := by
        dsimp only [v_tot]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρ_j_pos j)]
      rw [h1]
      have h2 : ρ j * ‖u₀ j‖ + ρ j * r_sub j = ρ j * (‖u₀ j‖ + r_sub j) := by ring
      rw [show r_tot = ρ j * r_sub j from rfl, h2]
      have h3 : ρ j * (‖u₀ j‖ + r_sub j) ≤ ρ j * 1 :=
        mul_le_mul_of_nonneg_left (hball_sub j) (hρ_j_pos j).le
      linarith [hρ_j_le_max j]
    let g_tot := (att j).shiftFrameStep2 v_tot r_tot hr_tot_pos (by linarith [hρ_half j])
    have hfr_eq : (att' j).framing (θ, v) = g_tot.framing (θ, v) := by
      change (att j).framing (θ, ⟨0 + ρ j • (u₀ j + r_sub j • v.1), _⟩) =
        (att j).framing (θ, ⟨v_tot + r_tot • v.1, _⟩)
      congr 2; apply Subtype.ext; dsimp only
      rw [zero_add, smul_add, smul_smul]
    have hmap_eq : annularSphereLocalFramedMap4D (att' j) θ = annularSphereLocalFramedMap4D g_tot θ := by
      funext z
      change (att j).extMap (_, 0 + ρ j • (u₀ j + r_sub j • (euc4ToEuc2Prod z).2)) =
        (att j).extMap (_, v_tot + r_tot • (euc4ToEuc2Prod z).2)
      congr 1; apply Prod.ext
      · rfl
      · dsimp only; rw [zero_add, smul_add, smul_smul]
    rw [hfr_eq, hmap_eq]
    exact hρ_bij j v_tot r_tot hr_tot_pos hsum_le θ v
  refine ⟨R_slid, R', att', hR_slid_C, hR_slid_C,
    hR_slid_lo, hR_slid_loTube, hR_slid_col, hR_slid_H3,
    hR_slid_core, hR_slid_lo, hR_slid_loTube, ?_, hR'_hiTube,
    fun j => (g_base j).shiftFrame_framing_injStep2 (hg_base_inj j) (u₀ j) (r_sub j) (hr_sub_pos j) (hball_sub j),
    R'.locallyFinite_hiTube.subset fun j => (hrange_att' j).le,
    fun j₁ j₂ hne => by
      change Disjoint (Set.range (att' j₁).framing) (Set.range (att' j₂).framing)
      rw [hrange_att' j₁, hrange_att' j₂]; exact R'.disjoint_hiTube hne,
    hatt'_bij,
    fun i j => (hSard j (r_sub j) (hr_sub_pos j) (hball_sub j)).1 i,
    fun i j q hq => (hSard j (r_sub j) (hr_sub_pos j) (hball_sub j)).2.1 i q hq,
    fun orient i j q hq => (hSard j (r_sub j) (hr_sub_pos j) (hball_sub j)).2.2 orient i q hq⟩
  · intro j; rintro _ ⟨⟨θ, w⟩, rfl⟩
    rw [shrinkUpper3Handles_5d_hiTube_mem R_slid Set.univ s hs_pos hs_le_half (mem_univ j) θ w,
      hR_slid_hiTube j θ _]
    exact ⟨_, rfl⟩

end Part4SardInitialTransversality

#print axioms AnnularCInfFramedSphere.exists_allV_bijective_radius
#print axioms AnnularCInfFramedSphere.exists_shrink_allV_bijective_fderiv
#print axioms exists_shrunk_allV_bij_regular23_5d
#print axioms exists_shiftUpper3Handles45_5d
#print axioms regular23SlabControl_transfer_of_hiCollar_eq_and_H3_sub
#print axioms exists_sard_normal_pushoff_transverse_4d
#print axioms exists_initial_transverse_upperHalf_isotopy_5d

end Poincare4DModern.Outer
