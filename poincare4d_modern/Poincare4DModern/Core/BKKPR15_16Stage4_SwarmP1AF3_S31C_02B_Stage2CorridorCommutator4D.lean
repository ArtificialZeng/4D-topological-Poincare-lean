import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_05_Stage1AndStage2TubedPushDown4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05A_CorridorCommutatorAndShear4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_02B_CapBdyClearSecondSpheres4D

/-!
# Frontier #3 `Sub3.2` Step C — Module S31C_02B: Wide-Radius Vertical-Corridor Commutator Cap & Stage-2 Seam Exit
(`BKKPR15_16Stage4_SwarmP1AF3_S31C_02B_Stage2CorridorCommutator4D`)

Provides the exact Stage-2 vertical-corridor commutator and seam-exit engines bridging `V0_02A`/`V0_02B`,
`S32C_02`/`S32C_03`, and `R2B_05A` onto live Stage-2 branch bodies `(S2_r1.GA/GB l j).bodyCarrier`:

1. **`s31c_corridor_cylinder_commutator_cap_wide_sq`**:
   Wide-radius upgrade of `R2B_05A.r2b_corridor_cylinder_commutator_cap_sq` on `r2bUnitSq = [-1, 1]²`:
   accepts ANY nonvanishing continuous loop `p_in : r2bUnitSqBdry → [-π, π]² \ {0}` (e.g. radius `≈ 1/8`,
   NO global `≤ δ_x/2` requirement!) whose bottom window `[-δ_bot, δ_bot] × {-1}` satisfies
   `|(p_in !₂[x, -1]) 0| * π ≤ δ_x * c_y` and `c_y ≤ |(p_in !₂[x, -1]) 1|`.
   Combines `S32C_02.s32c_cylinder_commutator_cap` (purely outward radial expansion — NEVER enters
   the interior of the Stage-2 pillar!) with `R2B_05A.r2b_corridor_annulus_cap_sq` to produce a
   continuous `G : Euc 2 → M` on `r2bUnitSq` satisfying the exact internal vertical corridor
   `∀ u ∈ r2bUnitSq, G u ∈ K_MB → ∀ v' ∈ Icc (-1) (u 1), G !₂[u 0, v'] ∉ K_bB`!
2. **`s31c_exists_parTorus_radial_corridor_cliffRhoSq_gt`**:
   Uniform radial-interval `[r_lo, r_hi]` (`1 < r_lo ≤ r_hi ≤ 9/8`) & BOTH-sign (`isB : Bool`,
   covering BOTH `GA` at `+r • r2bUnitCircle x` AND `GB` at `-r • r2bUnitCircle x`!) upgrade of
   `V0_02A.v0_exists_parTorus_corridor_cliffRhoSq_gt`, certifying `cliffRhoSq > cliffR0 ^ 2`
   and `∈ ball 0 2` on `|x| ≤ δ_x ∨ x = Real.pi` for all `r ∈ [r_lo, r_hi]`, hence global
   disjointness from ALL `b_A k ∪ b_B k` via `V0_02A.v0_scaledEmbed_disj_all_capBdy_of_cliffRhoSq_ne`!
3. **`s31c_c2_radial_taylor_1d`** & **`s31c_stage2_seam_taylor_exit_4d`**:
   Rigorous `s = t³`, `ε = t²` `C²` Taylor exit on `G.stage.baseMap` near `u = s31cNegOrthoS1` for
   BOTH `GA l j` (`isB = false`) and `GB l j` (`isB = true`):
   - Proves `∂_s ‖r2bTorusUnpackV‖² > 0` strictly on `{s = 0, ‖w‖ ≤ 1}` via 4D immersion rank,
   - Proves `‖v(t³, (1 + t²) • z)‖ > 1` and `‖π_xy(t³, (1 + t²) • z)‖ > 1/8 + t²/16` strictly
     outside `G.stage.toThickened.thickening ∩ {1 < ‖v‖ ≤ r_hi}`,
   - Uses Intermediate Value Theorem on `BoundaryS1` to pinpoint an EXACT zero `θ₀` with
     `x(t³, (1 + t²) • r2bUnitCircle θ₀) = 0` and `|y(...)| ≥ 1/16` (decoupling `t` from `δ_x`!).
4. **`s31c_stage2_base_seam_corridor_cap_sq`**:
   Glues the seam transition homotopy `H_seam` + `s31c_corridor_cylinder_commutator_cap_wide_sq` +
   `r2b_corridor_annulus_cap_sq` into ONE continuous map `C_anc : Euc 2 → M` on `r2bUnitSq` capping
   the Stage-2 meridian circle at `(1 - s₀) • s31cNegOrthoS1` with radius `1 + ε_G`, avoiding
   `K_avoid ∪ G.bodyCarrier ∪ (S1.T l).stage.toThickened.thickening`, inside `U_shell`, and
   satisfying the literal `R2B_05A` / `03D2B2` internal vertical corridor!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff InnerProductSpace unitInterval Classical

/-! ## Section 1: Wide-Radius Vertical-Corridor Commutator Cap on `r2bUnitSq` -/

section WideCorridorCommutator

variable {M : Type} [MetricSpace M]

/-- Helper: `r2bProjS1` on `r2bUnitSqBdry` maps `!₂[x, -1]` (`|x| ≤ 1`) to a unit vector with
exact inverse back to `r2bUnitSqBdry` (`r2bSqOfS1 z := (max |z 0| |z 1|)⁻¹ • z.1`). -/
def s31cSqOfS1 (z : BoundaryS1) : Euc 2 :=
  (max |(z.1 : Euc 2) 0| |(z.1 : Euc 2) 1|)⁻¹ • z.1

lemma s31cSqOfS1_max_pos (z : BoundaryS1) :
    0 < max |(z.1 : Euc 2) 0| |(z.1 : Euc 2) 1| := by
  by_contra hle; push Not at hle
  have h0 : (z.1 : Euc 2) 0 = 0 := abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hle) (abs_nonneg _))
  have h1 : (z.1 : Euc 2) 1 = 0 := abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hle) (abs_nonneg _))
  have hz0 : z.1 = 0 := by ext i; fin_cases i <;> assumption
  have hnorm : ‖(z.1 : Euc 2)‖ = 1 := norm_eq_one_of_boundaryS1 z
  rw [hz0, norm_zero] at hnorm; norm_num at hnorm

lemma s31cSqOfS1_mem_bdry (z : BoundaryS1) : s31cSqOfS1 z ∈ r2bUnitSqBdry := by
  have hm := s31cSqOfS1_max_pos z
  change max |(max |(z.1 : Euc 2) 0| |(z.1 : Euc 2) 1|)⁻¹ * (z.1 : Euc 2) 0|
    |(max |(z.1 : Euc 2) 0| |(z.1 : Euc 2) 1|)⁻¹ * (z.1 : Euc 2) 1| = 1
  rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hm), ← mul_max_of_nonneg _ _ (inv_pos.mpr hm).le]
  exact inv_mul_cancel₀ hm.ne'

lemma s31cSqOfS1_continuous : Continuous s31cSqOfS1 := by
  have hmax : Continuous (fun z : BoundaryS1 => max |(z.1 : Euc 2) 0| |(z.1 : Euc 2) 1|) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val).abs).max
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val).abs)
  exact (hmax.inv₀ fun z => (s31cSqOfS1_max_pos z).ne').smul continuous_subtype_val

lemma s31cSqOfS1_r2bProjS1 {u : Euc 2} (hu : u ∈ r2bUnitSqBdry) :
    s31cSqOfS1 (r2bProjS1 u) = u := by
  have hu_ne : u ≠ 0 := by
    intro h0; rw [h0] at hu
    change max |(0 : ℝ)| |(0 : ℝ)| = 1 at hu; norm_num at hu
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hproj : (r2bProjS1 u : Euc 2) = ‖u‖⁻¹ • u := by
    simp [r2bProjS1, hu_ne]
  have hmax_eq : max |((r2bProjS1 u : Euc 2)) 0| |((r2bProjS1 u : Euc 2)) 1| = ‖u‖⁻¹ := by
    rw [hproj]
    change max |‖u‖⁻¹ * u 0| |‖u‖⁻¹ * u 1| = ‖u‖⁻¹
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hnu), ← mul_max_of_nonneg _ _ (inv_pos.mpr hnu).le]
    have hm : max |u 0| |u 1| = 1 := hu
    rw [hm, mul_one]
  dsimp only [s31cSqOfS1]
  rw [hmax_eq, hproj, inv_inv, smul_smul, mul_inv_cancel₀ hnu.ne', one_smul]

/-- **Wide-Radius Vertical-Corridor Commutator Cap on `r2bUnitSq` (`s31c_corridor_cylinder_commutator_cap_wide_sq`)**:
Given `F_cyl : C(BoundaryS1 × ℝ, M)` with `F_cyl (z, ±π) = D_μ (boundaryS1ToD2 z)` (disjoint from `K_MB`,
avoiding `K_bB` on `|x| ≤ δ_x ∨ x = π`), `D_μ : C(ClosedD2, M)` (disjoint from `K_bB`), and ANY
nonvanishing continuous loop `p_in` on `r2bUnitSqBdry` inside `[-π, π]² \ {0}` whose bottom window
`[-δ_bot, δ_bot] × {-1}` satisfies `|(p_in !₂[x, -1]) 0| * π ≤ δ_x * c_y` and `c_y ≤ |(p_in !₂[x, -1]) 1|`,
constructs a continuous `G : Euc 2 → M` on `r2bUnitSq` matching `F_cyl (r2bUnitCircle ((p_in u) 0), (p_in u) 1)`
on `r2bUnitSqBdry`, staying strictly inside the outward radial expansion + `{r2bUnitCircle π} × [-π, π]` +
`Set.range D_μ` (NEVER re-entering the interior of `p_in`!), and satisfying the exact internal
vertical corridor condition `∀ u ∈ r2bUnitSq, G u ∈ K_MB → ∀ v' ∈ Icc (-1) (u 1), G !₂[u 0, v'] ∉ K_bB`! -/
theorem s31c_corridor_cylinder_commutator_cap_wide_sq
    (F_cyl : C(BoundaryS1 × ℝ, M)) (D_μ : C(ClosedD2, M))
    (hTop : ∀ z : BoundaryS1, F_cyl (z, Real.pi) = D_μ (boundaryS1ToD2 z))
    (hBot : ∀ z : BoundaryS1, F_cyl (z, -Real.pi) = D_μ (boundaryS1ToD2 z))
    {K_bB K_MB : Set M}
    (hCyl_noMB : Disjoint (Set.range F_cyl) K_MB)
    (hDμ_nobB : Disjoint (Set.range D_μ) K_bB)
    {δ_x : ℝ} (hδx0 : 0 < δ_x)
    (hCor : ∀ x y : ℝ, (|x| ≤ δ_x ∨ x = Real.pi) → F_cyl (r2bUnitCircle x, y) ∉ K_bB)
    (p_in : Euc 2 → Euc 2)
    (hpin_cont : ContinuousOn p_in r2bUnitSqBdry)
    (hpin_ne : ∀ u ∈ r2bUnitSqBdry, p_in u ≠ 0)
    (hpin_box : ∀ u ∈ r2bUnitSqBdry, |(p_in u) 0| ≤ Real.pi ∧ |(p_in u) 1| ≤ Real.pi)
    {δ_bot c_y : ℝ} (hδb0 : 0 < δ_bot) (hδb_le : δ_bot ≤ 1 / 2) (hcy0 : 0 < c_y)
    (hBot_cor : ∀ x ∈ Set.Icc (-δ_bot) δ_bot,
      |(p_in (WithLp.toLp 2 ![x, -1])) 0| * Real.pi ≤ δ_x * c_y ∧
      c_y ≤ |(p_in (WithLp.toLp 2 ![x, -1])) 1|) :
    ∃ G : Euc 2 → M,
      ContinuousOn G r2bUnitSq ∧
      (∀ u ∈ r2bUnitSqBdry, G u = F_cyl (r2bUnitCircle ((p_in u) 0), (p_in u) 1)) ∧
      G '' r2bUnitSq ⊆
        (F_cyl '' ({q : BoundaryS1 × ℝ | ∃ u ∈ r2bUnitSqBdry, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
            let v := ((1 - t) + t * (Real.pi / max |(p_in u) 0| |(p_in u) 1|)) • p_in u
            q = (r2bUnitCircle (v 0), v 1)} ∪
          (({r2bUnitCircle Real.pi} : Set BoundaryS1) ×ˢ Set.Icc (-Real.pi) Real.pi))) ∪
        Set.range D_μ ∧
      (∀ u ∈ r2bUnitSq, G u ∈ K_MB →
        ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G (WithLp.toLp 2 ![u 0, v']) ∉ K_bB) := by
  let pS1 : C(BoundaryS1, Euc 2) :=
    ⟨fun z => p_in (s31cSqOfS1 z),
     hpin_cont.comp_continuous s31cSqOfS1_continuous s31cSqOfS1_mem_bdry⟩
  have hpS1_ne : ∀ z : BoundaryS1, pS1 z ≠ 0 := fun z => hpin_ne _ (s31cSqOfS1_mem_bdry z)
  have hmax_pos : ∀ z : BoundaryS1, 0 < max |(pS1 z) 0| |(pS1 z) 1| := fun z => by
    by_contra hle; push Not at hle
    have h0 : (pS1 z) 0 = 0 := abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hle) (abs_nonneg _))
    have h1 : (pS1 z) 1 = 0 := abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hle) (abs_nonneg _))
    exact hpS1_ne z (by ext i; fin_cases i <;> assumption)
  let lam : BoundaryS1 → ℝ := fun z => Real.pi / max |(pS1 z) 0| |(pS1 z) 1|
  have hlam_c : Continuous lam :=
    continuous_const.div
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp pS1.continuous).abs).max
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp pS1.continuous).abs))
      (fun z => (hmax_pos z).ne')
  let Psq : C(BoundaryS1, Euc 2) := ⟨fun z => lam z • pS1 z, hlam_c.smul pS1.continuous⟩
  have hPsq_max : ∀ z : BoundaryS1, max |(Psq z) 0| |(Psq z) 1| = Real.pi := fun z => by
    have hlp : 0 < lam z := div_pos Real.pi_pos (hmax_pos z)
    have h0 : |(Psq z) 0| = lam z * |(pS1 z) 0| := by
      simp only [Psq, ContinuousMap.coe_mk, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hlp]
    have h1 : |(Psq z) 1| = lam z * |(pS1 z) 1| := by
      simp only [Psq, ContinuousMap.coe_mk, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hlp]
    rw [h0, h1, ← mul_max_of_nonneg _ _ hlp.le]
    exact div_mul_cancel₀ Real.pi (hmax_pos z).ne'
  have hPsq_ne : ∀ z : BoundaryS1, Psq z ≠ 0 := fun z h0 => by
    have hm := hPsq_max z
    rw [h0] at hm
    change max |(0 : ℝ)| |(0 : ℝ)| = Real.pi at hm
    simp at hm; linarith [Real.pi_pos]
  -- Cap `Psq` on `∂([-π, π]²)` via `s32c_cylinder_commutator_cap`: since `max |(Psq z) 0| |(Psq z) 1| = π`,
  -- its radial expansion is CONSTANT (stays on `∂([-π, π]²)`), so `D_sq` lands strictly in
  -- `F_cyl ({r2bUnitCircle π} × [-π, π]) ∪ Set.range D_μ` — 100% disjoint from `K_bB`!
  obtain ⟨D_sq, hDsq_bdry, hDsq_sub⟩ := s32c_cylinder_commutator_cap F_cyl D_μ hTop hBot Psq hPsq_ne
  have hDsq_sub' : Set.range D_sq ⊆
      F_cyl '' (({r2bUnitCircle Real.pi} : Set BoundaryS1) ×ˢ Set.Icc (-Real.pi) Real.pi) ∪
      Set.range D_μ := by
    refine hDsq_sub.trans ?_
    rintro y ((⟨q, ⟨z, t, _, _, rfl⟩, rfl⟩ | hback) | hD)
    · have hcoef : (1 - t) + t * (Real.pi / max |(Psq z) 0| |(Psq z) 1|) = 1 := by
        rw [hPsq_max z, div_self Real.pi_pos.ne']; ring
      rw [hcoef, one_smul]
      rcases max_choice |(Psq z) 0| |(Psq z) 1| with hm | hm
      · have hxpi : |(Psq z) 0| = Real.pi := hm.symm.trans (hPsq_max z)
        have hyle : |(Psq z) 1| ≤ Real.pi := (le_max_right _ _).trans (hPsq_max z).le
        have huc : r2bUnitCircle ((Psq z) 0) = r2bUnitCircle Real.pi := by
          rcases (abs_eq Real.pi_pos.le).mp hxpi with h1 | h2
          · rw [h1]
          · apply Subtype.ext; rw [h2, r2bUnitCircle_neg_pi, r2bUnitCircle_pi]
        left; exact ⟨(r2bUnitCircle ((Psq z) 0), (Psq z) 1), ⟨huc, abs_le.mp hyle⟩, rfl⟩
      · have hypi : |(Psq z) 1| = Real.pi := hm.symm.trans (hPsq_max z)
        right
        rcases (abs_eq Real.pi_pos.le).mp hypi with h1 | h2
        · rw [h1, hTop]; exact ⟨_, rfl⟩
        · rw [h2, hBot]; exact ⟨_, rfl⟩
    · exact Or.inl hback
    · exact Or.inr hD
  have hDsq_nobB : Disjoint (Set.range D_sq) K_bB := by
    rw [Set.disjoint_left]; intro y hy hK
    rcases hDsq_sub' hy with ⟨⟨w, yy⟩, ⟨h1, _⟩, rfl⟩ | hD
    · have hw : w = r2bUnitCircle Real.pi := h1
      subst hw
      exact hCor Real.pi yy (Or.inr rfl) hK
    · exact Set.disjoint_left.mp hDμ_nobB hD hK
  -- Outward radial expansion homotopy `H_exp` from `pS1 z` (`s = 0`) to `Psq z` (`s = 1`):
  let vExp : unitInterval × BoundaryS1 → Euc 2 :=
    fun p => ((1 - (p.1 : ℝ)) + (p.1 : ℝ) * lam p.2) • pS1 p.2
  have hvExp_c : Continuous vExp :=
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).mul (hlam_c.comp continuous_snd))).smul
      (pS1.continuous.comp continuous_snd))
  let H_exp : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => F_cyl (r2bUnitCircle ((vExp p) 0), (vExp p) 1),
     F_cyl.continuous.comp
       ((r2bUnitCircle_continuous.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hvExp_c)).prodMk
         ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hvExp_c))⟩
  have hHexp_end : ∀ w : BoundaryS1, H_exp (1, w) = D_sq (boundaryS1ToD2 w) := fun w => by
    rw [hDsq_bdry w]
    change F_cyl (r2bUnitCircle ((vExp (1, w)) 0), (vExp (1, w)) 1) = _
    have hv1 : vExp (1, w) = Psq w := by
      simp [vExp, Psq]
    rw [hv1]
  have hHexp_noMB : Disjoint (Set.range H_exp) K_MB :=
    hCyl_noMB.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩)
  have hw_cont : ContinuousOn r2bProjS1 r2bUnitSqBdry :=
    r2bProjS1_continuousOn_ne_zero.mono fun u hu h0 => by
      rw [h0] at hu; change max |(0 : ℝ)| |(0 : ℝ)| = 1 at hu; norm_num at hu
  have hBot_clear : ∀ x ∈ Set.Icc (-δ_bot) δ_bot, ∀ s : unitInterval,
      H_exp (s, r2bProjS1 (WithLp.toLp 2 ![x, -1])) ∉ K_bB := fun x hx s => by
    have hbot_mem : (WithLp.toLp 2 ![x, (-1 : ℝ)] : Euc 2) ∈ r2bUnitSqBdry := by
      change max |x| |(-1 : ℝ)| = 1
      have habs : |x| ≤ 1 := (abs_le.mpr hx).trans (by linarith)
      rw [abs_neg, abs_one, max_eq_right habs]
    have hpS1_eq : pS1 (r2bProjS1 (WithLp.toLp 2 ![x, -1])) = p_in (WithLp.toLp 2 ![x, -1]) := by
      change p_in (s31cSqOfS1 (r2bProjS1 (WithLp.toLp 2 ![x, -1]))) = _
      rw [s31cSqOfS1_r2bProjS1 hbot_mem]
    obtain ⟨hx_cor, hy_cor⟩ := hBot_cor x hx
    have hbox := hpin_box _ hbot_mem
    have hcy_le_pi : c_y ≤ Real.pi := hy_cor.trans hbox.2
    have hlam_le : lam (r2bProjS1 (WithLp.toLp 2 ![x, -1])) ≤ Real.pi / c_y := by
      dsimp only [lam]; rw [hpS1_eq]
      exact div_le_div_of_nonneg_left Real.pi_pos.le hcy0 (hy_cor.trans (le_max_right _ _))
    have h1_le_pi_cy : (1 : ℝ) ≤ Real.pi / c_y := (one_le_div hcy0).mpr hcy_le_pi
    have hcoef_nn : 0 ≤ (1 - (s : ℝ)) + (s : ℝ) * lam (r2bProjS1 (WithLp.toLp 2 ![x, -1])) := by
      have hlp : 0 ≤ lam (r2bProjS1 (WithLp.toLp 2 ![x, -1])) :=
        div_nonneg Real.pi_pos.le (hmax_pos _).le
      nlinarith [s.2.1, s.2.2]
    have hcoef_le : (1 - (s : ℝ)) + (s : ℝ) * lam (r2bProjS1 (WithLp.toLp 2 ![x, -1])) ≤ Real.pi / c_y := by
      nlinarith [s.2.1, s.2.2, hlam_le, h1_le_pi_cy]
    have hv0_le : |(vExp (s, r2bProjS1 (WithLp.toLp 2 ![x, -1]))) 0| ≤ δ_x := by
      change |((1 - (s : ℝ)) + (s : ℝ) * lam _) * (pS1 _) 0| ≤ δ_x
      rw [abs_mul, abs_of_nonneg hcoef_nn, hpS1_eq]
      calc ((1 - (s : ℝ)) + (s : ℝ) * lam _) * |(p_in (WithLp.toLp 2 ![x, -1])) 0|
          ≤ (Real.pi / c_y) * |(p_in (WithLp.toLp 2 ![x, -1])) 0| :=
            mul_le_mul_of_nonneg_right hcoef_le (abs_nonneg _)
        _ = (|(p_in (WithLp.toLp 2 ![x, -1])) 0| * Real.pi) / c_y := by ring
        _ ≤ (δ_x * c_y) / c_y := div_le_div_of_nonneg_right hx_cor hcy0.le
        _ = δ_x := mul_div_cancel_right₀ δ_x hcy0.ne'
    exact hCor _ _ (Or.inl hv0_le)
  -- Plug into `R2B_05A.r2b_corridor_annulus_cap_sq`!
  obtain ⟨G, hG_cont, hG_bdry, hG_sub, hG_vert⟩ :=
    r2b_corridor_annulus_cap_sq H_exp D_sq hHexp_end hHexp_noMB hDsq_nobB
      r2bProjS1 hw_cont hδb0 hδb_le hBot_clear
  refine ⟨G, hG_cont, ?_, ?_, hG_vert⟩
  · intro u hu
    rw [hG_bdry u hu]
    change F_cyl (r2bUnitCircle ((vExp (0, r2bProjS1 u)) 0), (vExp (0, r2bProjS1 u)) 1) = _
    have hv0 : vExp (0, r2bProjS1 u) = p_in u := by
      change ((1 - (0 : ℝ)) + (0 : ℝ) * _) • p_in (s31cSqOfS1 (r2bProjS1 u)) = p_in u
      rw [s31cSqOfS1_r2bProjS1 hu]; simp
    rw [hv0]
  · refine hG_sub.trans ?_
    rintro y (⟨⟨s, z⟩, rfl⟩ | hD)
    · left
      refine ⟨_, Or.inl ⟨s31cSqOfS1 z, s31cSqOfS1_mem_bdry z, (s : ℝ), s.2.1, s.2.2, rfl⟩, rfl⟩
    · rcases hDsq_sub' hD with ⟨q, hq, rfl⟩ | hDm
      · exact Or.inl ⟨q, Or.inr hq, rfl⟩
      · exact Or.inr hDm

end WideCorridorCommutator

/-! ## Section 2: Uniform Radial-Interval & Both-Sign `cliffRhoSq` Corridor Clearance -/

section UniformRadialCliffCorridor

/-- **Uniform Radial-Interval & Both-Sign `cliffRhoSq` Corridor (`s31c_exists_parTorus_radial_corridor_cliffRhoSq_gt`)**:
For EVERY `sgnV1 : Bool`, `|α| ≤ 1/16`, `0 < ρ ≤ 1/32`, and radial interval `1 < r_lo ≤ r_hi ≤ 9/8`,
there exists `δ_x ∈ (0, π / 2)` such that for ALL `θ φ : BoundaryS1`, ALL `r ∈ [r_lo, r_hi]`,
ALL `x` with `|x| ≤ δ_x ∨ x = Real.pi`, and BOTH signs (`isB = false` for `GA` at `+r • r2bUnitCircle x`,
`isB = true` for `GB` at `-r • r2bUnitCircle x`):
`cliffR0 ^ 2 < cliffRhoSq (swarmParTorusMap sgnV1 α ρ (torusThickMap θ.1 φ.1 (r • (if isB then -r2bUnitCircle x else r2bUnitCircle x))))`
AND the point lies in `Metric.ball (0 : Euc4) 2`! -/
theorem s31c_exists_parTorus_radial_corridor_cliffRhoSq_gt (sgnV1 : Bool) {α ρ r_lo r_hi : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (hrlo : 1 < r_lo) (hrle : r_lo ≤ r_hi) (hrhi : r_hi ≤ 9 / 8) :
    ∃ δ_x : ℝ, 0 < δ_x ∧ δ_x < Real.pi / 2 ∧
      ∀ (isB : Bool) (θ φ : BoundaryS1) (r x : ℝ),
        r ∈ Set.Icc r_lo r_hi → (|x| ≤ δ_x ∨ x = Real.pi) →
        let v : Euc 2 := r • (if isB then -(r2bUnitCircle x : Euc 2) else (r2bUnitCircle x : Euc 2))
        cliffR0 ^ 2 < cliffRhoSq (swarmParTorusMap sgnV1 α ρ (torusThickMap θ.1 φ.1 v)) ∧
        swarmParTorusMap sgnV1 α ρ (torusThickMap θ.1 φ.1 v) ∈ Metric.ball (0 : Euc4) 2 := by
  let f (isB : Bool) : ℝ × ℝ → ℝ := fun p =>
    ‖normalStripMap α ρ (swarmParFlipV1 sgnV1
      (p.1 • (if isB then -(r2bUnitCircle p.2 : Euc 2) else (r2bUnitCircle p.2 : Euc 2))))‖ ^ 2
  have hf_cont : ∀ isB, Continuous (f isB) := fun isB => by
    have hflip_cont : Continuous (swarmParFlipV1 sgnV1) := by
      have hEq : swarmParFlipV1 sgnV1 = if sgnV1 then
          (fun a : Euc 2 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a 0, -a 1]) else id := by
        funext a; cases sgnV1 <;> ext i <;> fin_cases i <;> simp [swarmParFlipV1]
      rw [hEq]; cases sgnV1
      · simp [continuous_id]
      · simp only [↓reduceIte]
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
          fin_cases i
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.neg)
    have hdir_cont : Continuous (fun x : ℝ =>
        if isB then -(r2bUnitCircle x : Euc 2) else (r2bUnitCircle x : Euc 2)) := by
      cases isB
      · exact continuous_subtype_val.comp r2bUnitCircle_continuous
      · exact (continuous_subtype_val.comp r2bUnitCircle_continuous).neg
    exact ((contDiff_normalStripMap α ρ).continuous.comp
      (hflip_cont.comp (continuous_fst.smul (hdir_cont.comp continuous_snd)))).norm.pow 2
  have hsd0 : stripDeriv 0 = 1 := by
    unfold stripDeriv; simp [Real.smoothTransition.zero_of_nonpos]
  have hcos_pos : (1 / 2 : ℝ) < Real.cos α := by
    have hc := Real.one_sub_sq_div_two_le_cos (x := α)
    have hα2 : α ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [hα, abs_nonneg α]
    linarith
  have hf_gt1 : ∀ (isB : Bool) (r x : ℝ), r ∈ Set.Icc r_lo r_hi → (x = 0 ∨ x = Real.pi) →
      (1 : ℝ) < f isB (r, x) := fun isB r x hr hx => by
    have hsin0 : Real.sin x = 0 := by rcases hx with rfl | rfl <;> simp
    have hcos_sq : Real.cos x ^ 2 = 1 := by rcases hx with rfl | rfl <;> simp
    have hv1_zero : (swarmParFlipV1 sgnV1
        (r • (if isB then -(r2bUnitCircle x : Euc 2) else (r2bUnitCircle x : Euc 2)))) 1 = 0 := by
      rw [swarmParFlipV1_apply1]; cases isB <;> simp [r2bUnitCircle, rotAngle2D, torusBaseE0, hsin0]
    have hv0_sq : ((swarmParFlipV1 sgnV1
        (r • (if isB then -(r2bUnitCircle x : Euc 2) else (r2bUnitCircle x : Euc 2)))) 0) ^ 2 = r ^ 2 := by
      rw [swarmParFlipV1_apply0]
      cases isB <;> simp only [Bool.false_eq_true, ↓reduceIte, PiLp.smul_apply, PiLp.neg_apply,
        smul_eq_mul, r2bUnitCircle, rotAngle2D, torusBaseE0, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_zero, sub_zero]
      · rw [mul_pow, hcos_sq, mul_one]
      · rw [mul_neg, neg_sq, mul_pow, hcos_sq, mul_one]
    have hf_val : f isB (r, x) = r ^ 2 * Real.cos α ^ 2 + Real.sin α ^ 2 := by
      dsimp only [f]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      unfold normalStripMap
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs, hv1_zero, stripAngle_zero, hsd0, mul_zero, add_zero, mul_one]
      rw [mul_pow, hv0_sq]
    rw [hf_val]
    have hcs := Real.cos_sq_add_sin_sq α
    have hcos2 : (1 / 4 : ℝ) < Real.cos α ^ 2 := by nlinarith
    have hr1 : 1 < r := lt_of_lt_of_le hrlo hr.1
    have hdiff : r ^ 2 * Real.cos α ^ 2 + Real.sin α ^ 2 - 1 = (r ^ 2 - 1) * Real.cos α ^ 2 := by
      nlinarith [hcs]
    have hr2 : 1 < r ^ 2 := by nlinarith
    nlinarith [hdiff, hcos2, hr2]
  -- Compactness of `[r_lo, r_hi] × {0}` gives uniform `δ_x > 0` for BOTH `isB = false` and `isB = true`:
  let U : Set (ℝ × ℝ) := {p | (1 : ℝ) < f false p ∧ (1 : ℝ) < f true p}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (hf_cont false)).inter (isOpen_lt continuous_const (hf_cont true))
  have hK_sub : Set.Icc r_lo r_hi ×ˢ ({(0 : ℝ)} : Set ℝ) ⊆ U := by
    rintro ⟨r, x⟩ ⟨hr, rfl⟩; exact ⟨hf_gt1 false r 0 hr (Or.inl rfl), hf_gt1 true r 0 hr (Or.inl rfl)⟩
  obtain ⟨δ_u, hδu0, hδu_sub⟩ :=
    (isCompact_Icc.prod isCompact_singleton).exists_thickening_subset_open hU_open hK_sub
  let δ_x : ℝ := min (δ_u / 2) (Real.pi / 4)
  have hδx0 : 0 < δ_x := lt_min (half_pos hδu0) (by linarith [Real.pi_pos])
  have hδx_lt : δ_x < Real.pi / 2 := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  refine ⟨δ_x, hδx0, hδx_lt, fun isB θ φ r x hr hx => ?_⟩
  have hfx_gt : (1 : ℝ) < f isB (r, x) := by
    rcases hx with hle | rfl
    · have hmem_th : (r, x) ∈ Metric.thickening δ_u (Set.Icc r_lo r_hi ×ˢ ({(0 : ℝ)} : Set ℝ)) := by
        refine Metric.mem_thickening_iff.mpr ⟨(r, 0), ⟨hr, rfl⟩, ?_⟩
        rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_eq_right (abs_nonneg x)]
        exact hle.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδu0))
      have hUmem := hδu_sub hmem_th
      cases isB
      · exact hUmem.1
      · exact hUmem.2
    · exact hf_gt1 isB r Real.pi hr (Or.inr rfl)
  set v : Euc 2 := r • (if isB then -(r2bUnitCircle x : Euc 2) else (r2bUnitCircle x : Euc 2))
  have hr_pos : 0 < r := lt_trans zero_lt_one (lt_of_lt_of_le hrlo hr.1)
  have hr_le98 : r ≤ 9 / 8 := hr.2.trans hrhi
  have hv0 : |v 0| < 5 / 4 := by
    have h0 : |v 0| = r * |Real.cos x| := by
      dsimp only [v]; cases isB <;> simp [r2bUnitCircle, rotAngle2D, torusBaseE0, abs_mul, abs_of_pos hr_pos]
    rw [h0]; nlinarith [Real.abs_cos_le_one x]
  have hv1 : |v 1| < 5 / 4 := by
    have h1 : |v 1| = r * |Real.sin x| := by
      dsimp only [v]; cases isB <;> simp [r2bUnitCircle, rotAngle2D, torusBaseE0, abs_mul, abs_of_pos hr_pos]
    rw [h1]; nlinarith [Real.abs_sin_le_one x]
  obtain ⟨hrho_eq, hball2⟩ := v0_cliffRhoSq_swarmParTorusMap sgnV1 hα hρ0 hρ
    (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) hv0 hv1
  refine ⟨?_, hball2⟩
  rw [hrho_eq]
  have hr0_pos : (0 : ℝ) < cliffR0 ^ 2 := by
    unfold cliffR0; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hfx_eq : ‖normalStripMap α ρ (swarmParFlipV1 sgnV1 v)‖ ^ 2 = f isB (r, x) := rfl
  rw [hfx_eq]
  nlinarith

end UniformRadialCliffCorridor

/-! ## Section 3: 1D `C²` Taylor Helper & Stage-2 Seam Exit Theorem (`s = t³`, `ε = t²`) -/

section Stage2SeamTaylorExit

/-- Elementary 1D `C²` remainder bound via two applications of Mean Value Theorem:
if `g : ℝ → ℝ` is `C²` on `Icc 0 a` with `g'(0) = 0` and `|g''(u)| ≤ M₂`, then
`|g(ε) - g(0)| ≤ M₂ * ε ^ 2` for all `ε ∈ [0, a]`. -/
lemma s31c_c2_zero_deriv_remainder {g : ℝ → ℝ} {a M₂ : ℝ} (ha : 0 < a) (hM₂ : 0 ≤ M₂)
    (hg1 : ∀ u ∈ Set.Icc (0 : ℝ) a, DifferentiableAt ℝ g u)
    (hg2 : ∀ u ∈ Set.Icc (0 : ℝ) a, DifferentiableAt ℝ (deriv g) u)
    (hg'0 : deriv g 0 = 0)
    (hg'' : ∀ u ∈ Set.Icc (0 : ℝ) a, |deriv (deriv g) u| ≤ M₂)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεa : ε ≤ a) :
    |g ε - g 0| ≤ M₂ * ε ^ 2 := by
  rcases eq_or_lt_of_le hε0 with rfl | hε_pos
  · simp
  have hder_bound : ∀ u ∈ Set.Icc (0 : ℝ) ε, |deriv g u| ≤ M₂ * ε := fun u hu => by
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · rw [hg'0, abs_zero]; positivity
    have hcont : ContinuousOn (deriv g) (Set.Icc 0 u) := fun x hx =>
      (hg2 x ⟨hx.1, hx.2.trans (hu.2.trans hεa)⟩).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo (0 : ℝ) u, HasDerivAt (deriv g) (deriv (deriv g) x) x := fun x hx =>
      (hg2 x ⟨hx.1.le, hx.2.le.trans (hu.2.trans hεa)⟩).hasDerivAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (deriv g) (deriv (deriv g)) hu_pos hcont hdiff
    rw [hg'0, sub_zero, sub_zero] at hslope
    have hdu : deriv g u = deriv (deriv g) c * u := ((eq_div_iff hu_pos.ne').mp hslope).symm
    rw [hdu, abs_mul, abs_of_pos hu_pos]
    calc |deriv (deriv g) c| * u ≤ M₂ * u :=
          mul_le_mul_of_nonneg_right (hg'' c ⟨hc.1.le, hc.2.le.trans (hu.2.trans hεa)⟩) hu_pos.le
      _ ≤ M₂ * ε := mul_le_mul_of_nonneg_left hu.2 hM₂
  have hcont_g : ContinuousOn g (Set.Icc 0 ε) := fun x hx =>
    (hg1 x ⟨hx.1, hx.2.trans hεa⟩).continuousAt.continuousWithinAt
  have hdiff_g : ∀ x ∈ Set.Ioo (0 : ℝ) ε, HasDerivAt g (deriv g x) x := fun x hx =>
    (hg1 x ⟨hx.1.le, hx.2.le.trans hεa⟩).hasDerivAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) hε_pos hcont_g hdiff_g
  rw [sub_zero] at hslope
  have hge : g ε - g 0 = deriv g c * ε := ((eq_div_iff hε_pos.ne').mp hslope).symm
  rw [hge, abs_mul, abs_of_pos hε_pos]
  calc |deriv g c| * ε ≤ (M₂ * ε) * ε :=
        mul_le_mul_of_nonneg_right (hder_bound c ⟨hc.1.le, hc.2.le⟩) hε_pos.le
    _ = M₂ * ε ^ 2 := by ring

/-- Vector-valued 1D `C²` Taylor remainder bound (`Euc 2`):
if `g : ℝ → Euc 2` is `C²` on `[0, a]` with `deriv g 0 = v₀` and `‖deriv (deriv g) u‖ ≤ M₂`,
then `‖g ε - (g 0 + ε • v₀)‖ ≤ 2 * M₂ * ε ^ 2` for all `ε ∈ [0, a]`. -/
lemma s31c_c2_linear_remainder_euc2 {g : ℝ → Euc 2} {v₀ : Euc 2} {a M₂ : ℝ}
    (ha : 0 < a) (hM₂ : 0 ≤ M₂)
    (hg_cd : ∀ u ∈ Set.Icc (0 : ℝ) a, ContDiffAt ℝ ∞ g u)
    (hg'0 : deriv g 0 = v₀)
    (hg'' : ∀ u ∈ Set.Icc (0 : ℝ) a, ‖deriv (deriv g) u‖ ≤ M₂)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεa : ε ≤ a) :
    ‖g ε - (g 0 + ε • v₀)‖ ≤ 2 * M₂ * ε ^ 2 := by
  have hcomp : ∀ i : Fin 2, |(g ε - (g 0 + ε • v₀)) i| ≤ M₂ * ε ^ 2 := fun i => by
    let pr : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
    let h : ℝ → ℝ := fun u => pr (g u) - u * pr v₀
    have hh_cd : ∀ u ∈ Set.Icc (0 : ℝ) a, ContDiffAt ℝ ∞ h u := fun u hu =>
      (pr.contDiff.contDiffAt.comp u (hg_cd u hu)).sub (contDiffAt_id.mul contDiffAt_const)
    have hderiv1 : ∀ u ∈ Set.Icc (0 : ℝ) a, deriv h u = pr (deriv g u) - pr v₀ := fun u hu => by
      have hd1 : HasDerivAt (fun x => pr (g x)) (pr (deriv g u)) u :=
        pr.hasFDerivAt.comp_hasDerivAt u ((hg_cd u hu).differentiableAt (by simp)).hasDerivAt
      have hd2 : HasDerivAt (fun x => x * pr v₀) (1 * pr v₀) u := (hasDerivAt_id u).mul_const _
      have hd : HasDerivAt h (pr (deriv g u) - 1 * pr v₀) u := hd1.sub hd2
      simpa using hd.deriv
    have hderiv2 : ∀ u ∈ Set.Icc (0 : ℝ) a, deriv (deriv h) u = pr (deriv (deriv g) u) := fun u hu => by
      have hg_ev : ∀ᶠ x in 𝓝 u, ContDiffAt ℝ (1 : WithTop ℕ∞) g x :=
        ((hg_cd u hu).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
      have hdg_cd : ContDiffAt ℝ ∞ (deriv g) u := by
        have h1 : ContDiffAt ℝ ∞ (fun x => fderiv ℝ g x 1) u :=
          ((hg_cd u hu).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
        exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
          by_cases hd : DifferentiableAt ℝ g x
          · exact (hd.hasFDerivAt.hasDerivAt).deriv.symm
          · simp [fderiv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd])
      have hev : deriv h =ᶠ[𝓝 u] fun x => pr (deriv g x) - pr v₀ := by
        filter_upwards [hg_ev] with x hx
        have hd1 : HasDerivAt (fun y => pr (g y)) (pr (deriv g x)) x :=
          pr.hasFDerivAt.comp_hasDerivAt x (hx.differentiableAt (by simp)).hasDerivAt
        have hd2 : HasDerivAt (fun y => y * pr v₀) (1 * pr v₀) x := (hasDerivAt_id x).mul_const _
        have hd : HasDerivAt h (pr (deriv g x) - 1 * pr v₀) x := hd1.sub hd2
        simpa using hd.deriv
      have hd_rhs : HasDerivAt (fun x => pr (deriv g x) - pr v₀) (pr (deriv (deriv g) u)) u := by
        have h1 : HasDerivAt (fun x => pr (deriv g x)) (pr (deriv (deriv g) u)) u :=
          pr.hasFDerivAt.comp_hasDerivAt u (hdg_cd.differentiableAt (by simp)).hasDerivAt
        simpa using h1.sub_const (pr v₀)
      exact (hd_rhs.congr_of_eventuallyEq hev).deriv
    have hdh_cd : ∀ u ∈ Set.Icc (0 : ℝ) a, ContDiffAt ℝ ∞ (deriv h) u := fun u hu => by
      have h1 : ContDiffAt ℝ ∞ (fun x => fderiv ℝ h x 1) u :=
        ((hh_cd u hu).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
        by_cases hd : DifferentiableAt ℝ h x
        · exact (hd.hasFDerivAt.hasDerivAt).deriv.symm
        · simp [fderiv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd])
    have h1 := s31c_c2_zero_deriv_remainder ha hM₂
      (fun u hu => (hh_cd u hu).differentiableAt (by simp))
      (fun u hu => (hdh_cd u hu).differentiableAt (by simp))
      (by rw [hderiv1 0 ⟨le_rfl, ha.le⟩, hg'0, sub_self])
      (fun u hu => by
        rw [hderiv2 u hu]
        calc |pr (deriv (deriv g) u)| = ‖pr (deriv (deriv g) u)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖deriv (deriv g) u‖ := PiLp.norm_apply_le _ i
          _ ≤ M₂ := hg'' u hu)
      hε0 hεa
    have hval : h ε - h 0 = (g ε - (g 0 + ε • v₀)) i := by
      simp [h, pr]; ring
    rwa [hval] at h1
  have hsq : ‖g ε - (g 0 + ε • v₀)‖ ^ 2 ≤ (2 * M₂ * ε ^ 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 := hcomp 0; have h1 := hcomp 1
    simp only [Real.norm_eq_abs, sq_abs]
    have h0sq : ((g ε - (g 0 + ε • v₀)) 0) ^ 2 ≤ (M₂ * ε ^ 2) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ((g ε - (g 0 + ε • v₀)) 0), h0]
    have h1sq : ((g ε - (g 0 + ε • v₀)) 1) ^ 2 ≤ (M₂ * ε ^ 2) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ((g ε - (g 0 + ε • v₀)) 1), h1]
    nlinarith [sq_nonneg (M₂ * ε ^ 2)]
  nlinarith [norm_nonneg (g ε - (g 0 + ε • v₀)), show (0 : ℝ) ≤ 2 * M₂ * ε ^ 2 by positivity]

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Helper: signed angle via `Real.arcsin` reconstructing any unit vector with `u 0 > 0`:
for `‖u‖ = 1` and `u 0 > 0`, `r2bUnitCircle (Real.arcsin (u 1)) = ⟨u, ...⟩`. -/
lemma s31c_r2bUnitCircle_arcsin_eq {u : Euc 2} (hu : ‖u‖ = 1) (hu0 : 0 < u 0) :
    (r2bUnitCircle (Real.arcsin (u 1)) : Euc 2) = u := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := congrArg (fun x : ℝ => x ^ 2) hu
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
    simpa [Real.norm_eq_abs, sq_abs] using this
  have hu1_le : |u 1| ≤ 1 := by nlinarith [sq_nonneg (u 0), sq_abs (u 1), abs_nonneg (u 1)]
  ext i; fin_cases i
  · change Real.cos (Real.arcsin (u 1)) * 1 - Real.sin (Real.arcsin (u 1)) * 0 = u 0
    rw [mul_one, mul_zero, sub_zero, Real.cos_arcsin]
    have h1m : 1 - u 1 ^ 2 = u 0 ^ 2 := by linarith
    rw [h1m, Real.sqrt_sq hu0.le]
  · change Real.sin (Real.arcsin (u 1)) * 1 + Real.cos (Real.arcsin (u 1)) * 0 = u 1
    rw [mul_one, mul_zero, add_zero]
    exact Real.sin_arcsin (abs_le.mp hu1_le).1 (abs_le.mp hu1_le).2

/-- Lower-quadrant orthogonal unit vector `(0, -1) = -s32cOrthoS1` on `S¹`.
Unlike `(0, +1)` (whose `swarmPuncDiskDiffeo2D` image falls into the `b_B`-pinch zone),
`(0, -1)` and the entire lower quadrant `t ∈ [-π/2, 0]` stay strictly outside the `b_B`
pinch zone for ALL normal coordinates `v`, making Stage-1 ortho meridian caps unconditionally
`b_B`-clear! -/
def s31cNegOrthoS1 : BoundaryS1 :=
  ⟨WithLp.toLp 2 ![(0 : ℝ), -1], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), -1] : Euc 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), -1] : Euc 2)]⟩

lemma s31c_negOrtho_mem_torusPunctured2D_left (w : BoundaryS1) :
    (s31cNegOrthoS1, w) ∈ torusPunctured2D := by
  change (1 / 16 : ℝ) ≤ ‖(s31cNegOrthoS1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(w : Euc 2) - torusBaseE0‖ ^ 2
  have h2 : ‖(s31cNegOrthoS1 : Euc 2) - torusBaseE0‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [s31cNegOrthoS1, torusBaseE0]; norm_num
  rw [h2]; nlinarith [sq_nonneg ‖(w : Euc 2) - torusBaseE0‖]

lemma s31c_negOrtho_mem_torusPunctured2D_right (w : BoundaryS1) :
    (w, s31cNegOrthoS1) ∈ torusPunctured2D := by
  change (1 / 16 : ℝ) ≤ ‖(w : Euc 2) - torusBaseE0‖ ^ 2 + ‖(s31cNegOrthoS1 : Euc 2) - torusBaseE0‖ ^ 2
  have h2 : ‖(s31cNegOrthoS1 : Euc 2) - torusBaseE0‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [s31cNegOrthoS1, torusBaseE0]; norm_num
  rw [h2]; nlinarith [sq_nonneg ‖(w : Euc 2) - torusBaseE0‖]

/-- Helper: `rotAngle2D (Real.arcsin (u 0)) s31cNegOrthoS1 = u` for `‖u‖ = 1` with `u 1 < 0`. -/
lemma s31c_r2bUnitCircle_arcsin_ortho_eq {u : Euc 2} (hu : ‖u‖ = 1) (hu1 : u 1 < 0) :
    rotAngle2D (Real.arcsin (u 0)) s31cNegOrthoS1.1 = u := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := congrArg (fun x : ℝ => x ^ 2) hu
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
    simpa [Real.norm_eq_abs, sq_abs] using this
  have hu0_le : |u 0| ≤ 1 := by
    nlinarith [sq_nonneg (u 1), sq_abs (u 0), abs_nonneg (u 0)]
  ext i; fin_cases i
  · change Real.cos (Real.arcsin (u 0)) * 0 - Real.sin (Real.arcsin (u 0)) * (-1) = u 0
    rw [mul_zero, zero_sub, mul_neg_one, neg_neg, Real.sin_arcsin (abs_le.mp hu0_le).1 (abs_le.mp hu0_le).2]
  · change Real.sin (Real.arcsin (u 0)) * 0 + Real.cos (Real.arcsin (u 0)) * (-1) = u 1
    rw [mul_zero, zero_add, mul_neg_one, Real.cos_arcsin]
    have h1m : 1 - u 0 ^ 2 = (-u 1) ^ 2 := by linarith
    rw [h1m, Real.sqrt_sq (by linarith)]; ring

/-- Helper: `rotAngle2D t torusBaseE0 = r2bUnitCircle t` and `rotAngle2D t torusAntiE0 = -r2bUnitCircle t`. -/
lemma s31c_rotAngle2D_base_eq (t : ℝ) :
    rotAngle2D t torusBaseE0 = (r2bUnitCircle t : Euc 2) := by
  ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, r2bUnitCircle]

lemma s31c_rotAngle2D_anti_eq (t : ℝ) :
    rotAngle2D t torusAntiE0 = -(r2bUnitCircle t : Euc 2) := by
  ext i; fin_cases i <;> simp [rotAngle2D, torusAntiE0, torusBaseE0, r2bUnitCircle]

set_option maxHeartbeats 12000000 in
/-- **Stage-2 Seam `s = t³`, `ε = t²` Taylor Exit Theorem (`s31c_stage2_seam_taylor_exit_4d`)**:
Given ANY Stage-2 smooth surface stage `G : SmoothModelSurfaceStage4D b` attached to `basisA j`
(`isB = false`) or `basisB j` (`isB = true`) of `(S1.T l).stage` (with `G.toThickened.thickening ∩
(S1.T l).stage.toThickened.thickening = Set.range b.map`), and any open neighborhood `U_seam` of the
seam anchor circle `(S1.t l).torusMap j '' {torusBasis{A/B}Map (s31cNegOrthoS1, w) | ‖w‖ ≤ 1}` in `M`
plus upper radial tolerance `0 < ε_max ≤ 1/8`:
constructs `0 < s₀ < 1/4`, `0 < ε_G < 1/4`, `1 < r_lo ≤ r_hi ≤ 1 + ε_max`, `0 < r_hole` (`1/8 < r_hole`),
continuous unpack coordinates `(α_θ, y_ang, x_ang, r_rad)` on `BoundaryS1`, and an EXACT zero angle
`θ₀ ∈ [-π/2, π/2]` such that:
1. For ALL `z : BoundaryS1`:
   - `euc2ProdToEuc4 ((1 - s₀) • s31cNegOrthoS1.1, (1 + ε_G) • z.1) ∈ G.baseOpenDom`,
   - `r_rad z ∈ Icc r_lo r_hi`, `|x_ang z| ≤ 1/2`, `|y_ang z| ≤ 1/2`, `r_hole ^ 2 ≤ x_ang z ^ 2 + y_ang z ^ 2`,
   - `G.baseMap (euc2ProdToEuc4 ((1 - s₀) • s31cNegOrthoS1.1, (1 + ε_G) • z.1))` equals
     `(S1.t l).torusMap j (torusThickMap θ_z φ_z (r_rad z • (if isB then -r2bUnitCircle (x_ang z) else r2bUnitCircle (x_ang z))))`!
2. Along the linear `(α_θ, r_rad)`-homotopy `H_seam : unitInterval × BoundaryS1 → M` from
   `G.baseMap ((1 - s₀) • s31cNegOrthoS1, (1 + ε_G) • z)` (`τ = 0`) to
   `F_cyl (r2bUnitCircle (x_ang z), y_ang z)` at radius `r_hi` (`τ = 1`):
   - Every point stays inside `U_seam`, inside `(S1.t l).torusMap j '' ((S1.t l).torusOpenDom j ∩ {1 < ‖r2bTorusUnpackV‖ ≤ r_hi})`,
   - Every point is **100% DISJOINT** from BOTH `(S1.T l).stage.toThickened.thickening` AND `G.toThickened.thickening`!
3. Every point of the outward radial expansion `((1 - τ) + τ * (π / max |x| |y|)) • (x_ang z, y_ang z)`
   (plus `{r2bUnitCircle π} × [-π, π]`) at radius `r_hi` avoids BOTH `(S1.T l).stage.toThickened.thickening`
   AND `G.toThickened.thickening`!
4. **EXACT IVT ZERO**: `x_ang (r2bUnitCircle θ₀) = 0` AND `1 / 16 ≤ |y_ang (r2bUnitCircle θ₀)|`! -/
theorem s31c_stage2_seam_taylor_exit_4d
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) (isB : Bool)
    (G : SmoothModelSurfaceStage4D
      (if isB then (S1.T l).stage.toThickened.basisB j else (S1.T l).stage.toThickened.basisA j))
    (hSeam : G.toThickened.thickening ∩ (S1.T l).stage.toThickened.thickening =
      Set.range (if isB then (S1.T l).stage.toThickened.basisB j else (S1.T l).stage.toThickened.basisA j).map)
    {ε_max : ℝ} (hεmax0 : 0 < ε_max) (hεmax_le : ε_max ≤ 1 / 8)
    {K_ext : Set M} (hKext_cl : IsClosed K_ext)
    (hKext_disj_cyl : Disjoint
      ((S1.t l).torusMap j ''
        ((fun p : BoundaryS1 × ClosedD2 =>
          if isB then torusThickMap p.1.1 s31cNegOrthoS1.1 p.2.1
          else torusThickMap s31cNegOrthoS1.1 p.1.1 p.2.1) '' Set.univ)) K_ext) :
    let jC : Fin (S1.C l).g := j
    ∃ (s₀ ε_G r_lo r_hi : ℝ)
      (α_θ y_ang x_ang r_rad : C(BoundaryS1, ℝ))
      (θ₀ : ℝ),
      0 < s₀ ∧ s₀ < 1 / 4 ∧ 0 < ε_G ∧ ε_G < 1 / 4 ∧
      1 < r_lo ∧ r_lo ≤ r_hi ∧ r_hi ≤ 1 + ε_max ∧
      (∀ z : BoundaryS1, r_rad z ∈ Set.Icc r_lo r_hi ∧
        |x_ang z| ≤ 1 / 2 ∧ |y_ang z| ≤ 1 / 2 ∧ x_ang z ^ 2 + y_ang z ^ 2 ≠ 0) ∧
      x_ang (r2bUnitCircle θ₀) = 0 ∧ 1 / 16 ≤ |y_ang (r2bUnitCircle θ₀)| ∧
      (∀ z : BoundaryS1,
        euc2ProdToEuc4 ((1 - s₀) • s31cNegOrthoS1.1, (1 + ε_G) • z.1) ∈ G.baseOpenDom ∧
        G.baseMap (euc2ProdToEuc4 ((1 - s₀) • s31cNegOrthoS1.1, (1 + ε_G) • z.1)) =
          (S1.t l).torusMap jC (if isB then
            torusThickMap (-(r2bUnitCircle (y_ang z) : Euc 2)) (rotAngle2D (α_θ z) s31cNegOrthoS1.1)
              (r_rad z • (-(r2bUnitCircle (x_ang z) : Euc 2)))
          else
            torusThickMap (rotAngle2D (α_θ z) s31cNegOrthoS1.1) (-(r2bUnitCircle (y_ang z) : Euc 2))
              (r_rad z • (r2bUnitCircle (x_ang z) : Euc 2)))) ∧
      -- Entire seam homotopy `H_seam` stays in `torusOpenDom`, avoids `K_ext ∪ G.thickening ∪ S1.T l`!
      (∀ (τ : unitInterval) (z : BoundaryS1),
        let rτ : ℝ := (1 - (τ : ℝ)) * r_rad z + (τ : ℝ) * r_hi
        let ατ : ℝ := (1 - (τ : ℝ)) * α_θ z
        let zT : Euc4 := if isB then
            torusThickMap (-(r2bUnitCircle (y_ang z) : Euc 2)) (rotAngle2D ατ s31cNegOrthoS1.1)
              (rτ • (-(r2bUnitCircle (x_ang z) : Euc 2)))
          else
            torusThickMap (rotAngle2D ατ s31cNegOrthoS1.1) (-(r2bUnitCircle (y_ang z) : Euc 2))
              (rτ • (r2bUnitCircle (x_ang z) : Euc 2))
        zT ∈ (S1.t l).torusOpenDom jC ∧
        (S1.t l).torusMap jC zT ∉ K_ext ∧
        (S1.t l).torusMap jC zT ∉ G.toThickened.thickening ∧
        (S1.t l).torusMap jC zT ∉ (S1.T l).stage.toThickened.thickening) ∧
      -- Entire cylinder `F_cyl` at radius `r_hi` stays in `torusOpenDom`, avoids `K_ext ∪ S1.T l`,
      -- AND outward radial expansion + `{r2bUnitCircle π} × [-π, π]` avoids `G.toThickened.thickening`!
      (∀ (w : BoundaryS1) (y : ℝ),
        let zC : Euc4 := if isB then
            torusThickMap (-(r2bUnitCircle y : Euc 2)) s31cNegOrthoS1.1 (r_hi • (-(w.1 : Euc 2)))
          else
            torusThickMap s31cNegOrthoS1.1 (-(r2bUnitCircle y : Euc 2)) (r_hi • w.1)
        zC ∈ (S1.t l).torusOpenDom jC ∧
        (S1.t l).torusMap jC zC ∉ K_ext ∧
        (S1.t l).torusMap jC zC ∉ (S1.T l).stage.toThickened.thickening) ∧
      (∀ (z : BoundaryS1) (τ : ℝ), 0 ≤ τ → τ ≤ 1 →
        let v := ((1 - τ) + τ * (Real.pi / max |x_ang z| |y_ang z|)) • WithLp.toLp 2 ![x_ang z, y_ang z]
        let zC : Euc4 := if isB then
            torusThickMap (-(r2bUnitCircle (v 1) : Euc 2)) s31cNegOrthoS1.1 (r_hi • (-(r2bUnitCircle (v 0) : Euc 2)))
          else
            torusThickMap s31cNegOrthoS1.1 (-(r2bUnitCircle (v 1) : Euc 2)) (r_hi • (r2bUnitCircle (v 0) : Euc 2))
        (S1.t l).torusMap jC zC ∉ G.toThickened.thickening) ∧
      (∀ y ∈ Set.Icc (-Real.pi) Real.pi,
        let zC : Euc4 := if isB then
            torusThickMap (-(r2bUnitCircle y : Euc 2)) s31cNegOrthoS1.1 (r_hi • (-(r2bUnitCircle Real.pi : Euc 2)))
          else
            torusThickMap s31cNegOrthoS1.1 (-(r2bUnitCircle y : Euc 2)) (r_hi • (r2bUnitCircle Real.pi : Euc 2))
        (S1.t l).torusMap jC zC ∉ G.toThickened.thickening) ∧
      |(r2bUnitCircle θ₀ : Euc 2) 1| ≤ 1 / 8 ∧
      (∀ (r' : ℝ), 0 < r' → r' ≤ ε_G → ∀ (z : BoundaryS1),
        let zB : Euc4 := euc2ProdToEuc4 ((1 - s₀) • s31cNegOrthoS1.1, (1 + r') • z.1)
        zB ∈ G.baseOpenDom ∧
        G.baseMap zB ∉ K_ext ∧
        G.baseMap zB ∉ G.toThickened.thickening ∧
        G.baseMap zB ∉ (S1.T l).stage.toThickened.thickening ∧
        (|z.1 1| ≤ 1 / 4 →
          ∃ (r_t α_t x_t y_t : ℝ),
            1 < r_t ∧ r_t ≤ 1 + ε_max ∧ |x_t| ≤ 1 / 4 ∧ |y_t| ≤ 1 / 2 ∧
            let zT : Euc4 := if isB then
                torusThickMap (-(r2bUnitCircle y_t : Euc 2)) (rotAngle2D α_t s31cNegOrthoS1.1)
                  (r_t • (-(r2bUnitCircle x_t : Euc 2)))
              else
                torusThickMap (rotAngle2D α_t s31cNegOrthoS1.1) (-(r2bUnitCircle y_t : Euc 2))
                  (r_t • (r2bUnitCircle x_t : Euc 2))
            zT ∈ (S1.t l).torusOpenDom jC ∧
            G.baseMap zB = (S1.t l).torusMap jC zT)) := by
  let jC : Fin (S1.C l).g := j
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  -- Step 1: Identify `(S1.t l).torusMap jC` with `(S1.T l).stage.torusMap j` and extend injectively
  -- around compact `modelPuncturedTorus4D`.
  have hTor_eq : (S1.T l).stage.torusMap j = (S1.t l).torusMap jC := rfl
  have hBasis_eq : ∀ p : attachingRegion,
      (if isB then (S1.T l).stage.toThickened.basisB j else (S1.T l).stage.toThickened.basisA j).map p =
        (S1.t l).torusMap jC (if isB then torusBasisBMap p else torusBasisAMap p) := fun p => by
    cases isB
    · simpa [hTor_eq] using (S1.T l).stage.basisA_eq j p
    · simpa [hTor_eq] using (S1.T l).stage.basisB_eq j p
  have hMPT_cpt : IsCompact modelPuncturedTorus4D := by
    have htp_cl : IsClosed torusPunctured2D :=
      isClosed_le continuous_const
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    exact (htp_cl.isCompact.prod isCompact_univ).image
      (s32c_torusThickMap_continuous.comp
        (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
          (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨r_tor, hrtor0, htor_sub, htor_inj⟩ :=
    r2b_injOn_open_nhds_of_compact ((S1.t l).htor_open jC) hMPT_cpt ((S1.t l).htor_dom jC)
      ((S1.t l).htor_cd jC) ((S1.t l).htor_bij jC) ((S1.t l).htor_inj jC)
  -- Step 2: Compact cylinder slice `K_cyl := {(s31cNegOrthoS1, φ, v) | ‖v‖ ≤ 1}` (resp. `(θ, s31cNegOrthoS1, v)`)
  -- sits strictly inside `modelPuncturedTorus4D`, disjoint from `K_ext` AND from the rest of `S1.T l`!
  let K_cyl_dom : Set Euc4 :=
    (fun p : BoundaryS1 × ClosedD2 =>
      if isB then torusThickMap p.1.1 s31cNegOrthoS1.1 p.2.1
      else torusThickMap s31cNegOrthoS1.1 p.1.1 p.2.1) '' Set.univ
  have hKcyl_sub_MPT : K_cyl_dom ⊆ modelPuncturedTorus4D := by
    rintro _ ⟨⟨w, v⟩, _, rfl⟩
    cases isB
    · exact ⟨((s31cNegOrthoS1, w), v), ⟨s31c_negOrtho_mem_torusPunctured2D_left w, trivial⟩, rfl⟩
    · exact ⟨((w, s31cNegOrthoS1), v), ⟨s31c_negOrtho_mem_torusPunctured2D_right w, trivial⟩, rfl⟩
  have hKcyl_cpt : IsCompact K_cyl_dom := by
    refine isCompact_univ.image ?_
    cases isB
    · exact s32c_torusThickMap_continuous.comp
        ((continuous_const.prodMk (continuous_subtype_val.comp continuous_fst)).prodMk
          (continuous_subtype_val.comp continuous_snd))
    · exact s32c_torusThickMap_continuous.comp
        (((continuous_subtype_val.comp continuous_fst).prodMk continuous_const).prodMk
          (continuous_subtype_val.comp continuous_snd))
  -- Also `K_cyl_dom` is disjoint from the seam `torusPuncturedBdry` (since `Q ≥ 2 > 1/16`),
  -- hence `(S1.t l).torusMap jC '' K_cyl_dom` is disjoint from `S1.B.swarmRetainedBase S1.ρ l` and
  -- all other `(S1.t l).torusMap j' '' modelPuncturedTorus4D` (`j' ≠ jC`)!
  let Z_otherS1 : Set M :=
    S1.B.swarmRetainedBase S1.ρ l ∪
    ⋃ j' : {j' : Fin (S1.C l).g // j' ≠ jC}, (S1.t l).torusMap j'.1 '' modelPuncturedTorus4D
  have hZotherS1_cl : IsClosed Z_otherS1 := by
    have hret_cl : IsClosed (S1.B.swarmRetainedBase S1.ρ l) := by
      have hOK := (S1.B.base l).chartOK (S1.ρ l)
      have hcl : IsClosed {p : StandardHandle | ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖} := by
        rw [show {p : StandardHandle | ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖} =
            ⋂ m : Fin (S1.C l).g, {p : StandardHandle | (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖} by ext; simp]
        exact isClosed_iInter fun m => isClosed_le continuous_const
          (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)
      have hcpt : IsCompact (handleToEuc4 '' {p : StandardHandle |
          ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖}) :=
        hcl.isCompact.image (euc2ProdToEuc4CLM.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))
      exact (hcpt.image_of_continuousOn (hOK.2.1.continuousOn.mono hOK.2.2.2.1)).isClosed
    refine hret_cl.union (isClosed_iUnion_of_finite fun j' => ?_)
    exact (hMPT_cpt.image_of_continuousOn (((S1.t l).htor_cd j'.1).continuousOn.mono ((S1.t l).htor_dom j'.1))).isClosed
  have hKcyl_disj_otherS1 : Disjoint ((S1.t l).torusMap jC '' K_cyl_dom) Z_otherS1 := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ (hRet | hTor)
    · have hmem_inter : (S1.t l).torusMap jC z ∈
          ((S1.B.base l).F (S1.ρ l) ''
            (handleToEuc4 '' {p : StandardHandle |
              ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖})) ∩
          ((S1.t l).torusMap jC '' modelPuncturedTorus4D) :=
        ⟨hRet, ⟨z, hKcyl_sub_MPT hz, rfl⟩⟩
      rw [(S1.t l).hbase_inter_torus jC] at hmem_inter
      rcases hmem_inter with ⟨_, ⟨p_s, hp_s, rfl⟩, hEq⟩
      have hδpos := (S1.C l).size_pos (S1.δ l) jC
      let dir : BoundaryS1 := ⟨((S1.δ l).1 jC)⁻¹ • ((p_s.1 : Euc 2) - (S1.C l).u jC), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hδpos).le,
          hp_s, inv_mul_cancel₀ hδpos.ne']⟩
      let p_att : attachingRegion := ⟨(boundaryS1ToD2 dir, p_s.2), dir.2⟩
      have hps_eq : (⟨(S1.C l).u jC + (S1.δ l).1 jC • (p_att.1.1 : Euc 2), by
          rw [mem_closedBall_zero_iff]
          calc ‖(S1.C l).u jC + (S1.δ l).1 jC • (p_att.1.1 : Euc 2)‖
              ≤ ‖(S1.C l).u jC‖ + ‖(S1.δ l).1 jC • (p_att.1.1 : Euc 2)‖ := norm_add_le _ _
            _ = ‖(S1.C l).u jC‖ + (S1.δ l).1 jC := by
              rw [norm_smul, Real.norm_of_nonneg hδpos.le, mem_sphere_zero_iff_norm.mp p_att.2, mul_one]
            _ ≤ 1 := ((S1.C l).size_in (S1.δ l) jC).le⟩, p_att.1.2) = p_s := by
        apply Prod.ext
        · apply Subtype.ext
          change (S1.C l).u jC + (S1.δ l).1 jC • (((S1.δ l).1 jC)⁻¹ • ((p_s.1 : Euc 2) - (S1.C l).u jC)) = p_s.1.1
          rw [smul_smul, mul_inv_cancel₀ hδpos.ne', one_smul, add_sub_cancel]
        · rfl
      have hglue := (S1.t l).hseam_glue jC p_att
      rw [hps_eq] at hglue
      have hseam_z : torusThickMap ((S1.t l).seamParam jC ⟨p_att.1.1.1, p_att.2⟩).1.1.1
          ((S1.t l).seamParam jC ⟨p_att.1.1.1, p_att.2⟩).1.2.1 p_att.1.2.1 ∈ modelPuncturedTorus4D :=
        ⟨(((S1.t l).seamParam jC ⟨p_att.1.1.1, p_att.2⟩).1, p_att.1.2),
          ⟨by
            have hb := ((S1.t l).seamParam jC ⟨p_att.1.1.1, p_att.2⟩).2
            exact hb.ge, trivial⟩, rfl⟩
      have hz_eq := (S1.t l).htor_inj jC (hKcyl_sub_MPT hz) hseam_z (hEq.symm.trans hglue)
      rcases hz with ⟨⟨w, v⟩, _, rfl⟩
      have hv1_lt : ∀ a : ClosedD2, -4 < (a.1 : Euc 2) 0 ∧ -4 < (a.1 : Euc 2) 1 := fun a => by
        have ha : ‖(a.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp a.2
        exact ⟨by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le a.1 0).trans ha); linarith,
               by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le a.1 1).trans ha); linarith⟩
      have hθφ_bdry := ((S1.t l).seamParam jC ⟨p_att.1.1.1, p_att.2⟩).2
      have hu2 := r2bTorusUnpack_torusThickMap
        (θ := ((S1.t l).seamParam jC ⟨p_att.1.1.1, p_att.2⟩).1.1)
        (φ := ((S1.t l).seamParam jC ⟨p_att.1.1.1, p_att.2⟩).1.2)
        (hv1_lt p_att.1.2).1 (hv1_lt p_att.1.2).2
      have hdist2 : ‖(s31cNegOrthoS1 : Euc 2) - torusBaseE0‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [s31cNegOrthoS1, torusBaseE0]; norm_num
      cases isB
      · have hu1 := r2bTorusUnpack_torusThickMap (θ := s31cNegOrthoS1) (φ := w) (hv1_lt v).1 (hv1_lt v).2
        have hz_eq' : torusThickMap s31cNegOrthoS1.1 w.1 v.1 =
            torusThickMap ((S1.t l).seamParam jC ⟨p_att.1.1.1, p_att.2⟩).1.1.1
              ((S1.t l).seamParam jC ⟨p_att.1.1.1, p_att.2⟩).1.2.1 p_att.1.2.1 := hz_eq
        have hθeq : s31cNegOrthoS1.1 = ((S1.t l).seamParam jC ⟨p_att.1.1.1, p_att.2⟩).1.1.1 := by
          rw [← hu1.2.2.1, hz_eq', hu2.2.2.1]
        change ‖_ - torusBaseE0‖ ^ 2 + ‖_ - torusBaseE0‖ ^ 2 = 1 / 16 at hθφ_bdry
        rw [← hθeq, hdist2] at hθφ_bdry
        nlinarith [sq_nonneg ‖((S1.t l).seamParam jC ⟨p_att.1.1.1, p_att.2⟩).1.2.1 - torusBaseE0‖]
      · have hu1 := r2bTorusUnpack_torusThickMap (θ := w) (φ := s31cNegOrthoS1) (hv1_lt v).1 (hv1_lt v).2
        have hz_eq' : torusThickMap w.1 s31cNegOrthoS1.1 v.1 =
            torusThickMap ((S1.t l).seamParam jC ⟨p_att.1.1.1, p_att.2⟩).1.1.1
              ((S1.t l).seamParam jC ⟨p_att.1.1.1, p_att.2⟩).1.2.1 p_att.1.2.1 := hz_eq
        have hφeq : s31cNegOrthoS1.1 = ((S1.t l).seamParam jC ⟨p_att.1.1.1, p_att.2⟩).1.2.1 := by
          rw [← hu1.2.2.2, hz_eq', hu2.2.2.2]
        change ‖_ - torusBaseE0‖ ^ 2 + ‖_ - torusBaseE0‖ ^ 2 = 1 / 16 at hθφ_bdry
        rw [← hφeq, hdist2] at hθφ_bdry
        nlinarith [sq_nonneg ‖((S1.t l).seamParam jC ⟨p_att.1.1.1, p_att.2⟩).1.1.1 - torusBaseE0‖]
    · rcases Set.mem_iUnion.mp hTor with ⟨j', hj'⟩
      exact Set.disjoint_left.mp ((S1.t l).htor_pw j'.2.symm) ⟨z, hKcyl_sub_MPT hz, rfl⟩ hj'
  -- Find `δ_cyl > 0` such that `thickening δ_cyl K_cyl_dom` stays inside `thickening r_tor MPT`,
  -- inside `r2bTorusUnpackDom`, and maps strictly outside `K_ext ∪ Z_otherS1`:
  let U_cyl_good : Set Euc4 :=
    Metric.thickening r_tor modelPuncturedTorus4D ∩ r2bTorusUnpackDom ∩
      (S1.t l).torusMap jC ⁻¹' (K_ext ∪ Z_otherS1)ᶜ
  have hUcyl_open : IsOpen U_cyl_good := by
    have h1 : IsOpen (Metric.thickening r_tor modelPuncturedTorus4D ∩ r2bTorusUnpackDom) :=
      Metric.isOpen_thickening.inter r2bTorusUnpackDom_isOpen
    have h2 : ContinuousOn ((S1.t l).torusMap jC) (Metric.thickening r_tor modelPuncturedTorus4D ∩ r2bTorusUnpackDom) :=
      ((S1.t l).htor_cd jC).continuousOn.mono (Set.inter_subset_left.trans htor_sub)
    have h3 := h2.isOpen_inter_preimage h1 (hKext_cl.union hZotherS1_cl).isOpen_compl
    simpa [U_cyl_good, Set.inter_assoc] using h3
  have hKcyl_sub_U : K_cyl_dom ⊆ U_cyl_good := fun z hz => by
    have h1 : z ∈ Metric.thickening r_tor modelPuncturedTorus4D :=
      Metric.self_subset_thickening hrtor0 _ (hKcyl_sub_MPT hz)
    have h2 : z ∈ r2bTorusUnpackDom := by
      rcases hz with ⟨⟨w, v⟩, _, rfl⟩
      have hv1 : ‖(v.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
      have h0 : -4 < (v.1 : Euc 2) 0 := by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le v.1 0).trans hv1); linarith
      have h1' : -4 < (v.1 : Euc 2) 1 := by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le v.1 1).trans hv1); linarith
      cases isB
      · exact (r2bTorusUnpack_torusThickMap (θ := s31cNegOrthoS1) (φ := w) h0 h1').1
      · exact (r2bTorusUnpack_torusThickMap (θ := w) (φ := s31cNegOrthoS1) h0 h1').1
    have h3 : (S1.t l).torusMap jC z ∉ K_ext ∪ Z_otherS1 := by
      rintro (hK | hZ)
      · exact Set.disjoint_left.mp hKext_disj_cyl ⟨z, hz, rfl⟩ hK
      · exact Set.disjoint_left.mp hKcyl_disj_otherS1 ⟨z, hz, rfl⟩ hZ
    exact ⟨⟨h1, h2⟩, h3⟩
  obtain ⟨δ_cyl, hδcyl0, hδcyl_sub⟩ := hKcyl_cpt.exists_thickening_subset_open hUcyl_open hKcyl_sub_U
  -- Helper: any point `torusThickMap θ φ v` close to `K_cyl_dom` (`‖v‖ > 1`) avoids `K_ext ∪ S1.T l`!
  have hTor_pt_clear : ∀ z : Euc4, z ∈ Metric.thickening δ_cyl K_cyl_dom →
      1 < ‖r2bTorusUnpackV z‖ →
      z ∈ (S1.t l).torusOpenDom jC ∧
      (S1.t l).torusMap jC z ∉ K_ext ∧
      (S1.t l).torusMap jC z ∉ (S1.T l).stage.toThickened.thickening := fun z hz hv1 => by
    have hU := hδcyl_sub hz
    refine ⟨htor_sub hU.1.1, fun hK => hU.2 (Or.inl hK), fun hS1 => ?_⟩
    rw [S1.stage1_thickening_eq l] at hS1
    rcases hS1 with hRet | hTor
    · exact hU.2 (Or.inr (Or.inl hRet))
    · rcases Set.mem_iUnion.mp hTor with ⟨j', hj'⟩
      by_cases hjj : j' = jC
      · subst hjj
        rcases hj' with ⟨z', hz', hEq⟩
        have hzz : z = z' := htor_inj hU.1.1 (Metric.self_subset_thickening hrtor0 _ hz') hEq.symm
        subst hzz
        rcases hz' with ⟨⟨⟨θ', φ'⟩, v'⟩, _, rfl⟩
        have hv'1 : ‖(v'.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v'.2
        have h0 : -4 < (v'.1 : Euc 2) 0 := by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le v'.1 0).trans hv'1); linarith
        have h1' : -4 < (v'.1 : Euc 2) 1 := by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le v'.1 1).trans hv'1); linarith
        rw [(r2bTorusUnpack_torusThickMap h0 h1').2.1] at hv1
        linarith
      · exact hU.2 (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨⟨j', hjj⟩, hj'⟩)))
  -- Step 3: Local smooth inverse `T_inv` of `(S1.t l).torusMap jC` on the open image of
  -- `Metric.thickening r_tor modelPuncturedTorus4D`, giving smooth `Ψ(z) := T_inv (G.baseMap z)` near `K_0`!
  let V_tor : Set M := (S1.t l).torusMap jC '' Metric.thickening r_tor modelPuncturedTorus4D
  have hVtor_open : IsOpen V_tor :=
    r2b_open_image_of_local_diffeo ((S1.t l).htor_open jC) Metric.isOpen_thickening htor_sub
      ((S1.t l).htor_cd jC) ((S1.t l).htor_bij jC)
  let T_inv : M → Euc4 := Function.invFunOn ((S1.t l).torusMap jC) (Metric.thickening r_tor modelPuncturedTorus4D)
  have hTinv_left : ∀ z ∈ Metric.thickening r_tor modelPuncturedTorus4D, T_inv ((S1.t l).torusMap jC z) = z :=
    fun z hz => htor_inj.leftInvOn_invFunOn hz
  have hTinv_right : ∀ y ∈ V_tor, T_inv y ∈ Metric.thickening r_tor modelPuncturedTorus4D ∧
      (S1.t l).torusMap jC (T_inv y) = y := by
    rintro y ⟨z, hz, rfl⟩
    rw [hTinv_left z hz]; exact ⟨hz, rfl⟩
  have hTinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ T_inv V_tor := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := hy
    let e := chartAt Euc4 ((S1.t l).torusMap jC z)
    have hsm := (contMDiffAt_iff.mp (((S1.t l).htor_cd jC).contMDiffAt
      (((S1.t l).htor_open jC).mem_nhds (htor_sub hz)))).2
    have hcd : ContDiffAt ℝ ∞ (e ∘ (S1.t l).torusMap jC) z := by
      simpa [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_coe, contDiffWithinAt_univ] using hsm
    let L : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (e ∘ (S1.t l).torusMap jC) z).toLinearMap
        ((S1.t l).htor_bij jC z (htor_sub hz))).toContinuousLinearEquiv
    have hfd : HasFDerivAt (e ∘ (S1.t l).torusMap jC) (L : Euc4 →L[ℝ] Euc4) z := by
      have hEq : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ (S1.t l).torusMap jC) z :=
        ContinuousLinearMap.ext fun _ => rfl
      rw [hEq]; exact (hcd.differentiableAt (by simp)).hasFDerivAt
    let ph := hcd.toOpenPartialHomeomorph (e ∘ (S1.t l).torusMap jC) hfd (by simp)
    have hph_cd : ContDiffAt ℝ ∞ ph.symm (e ((S1.t l).torusMap jC z)) :=
      hcd.to_localInverse hfd (by simp)
    have hU_open : IsOpen (ph.source ∩ Metric.thickening r_tor modelPuncturedTorus4D ∩
        (S1.t l).torusMap jC ⁻¹' e.source) := by
      have h1 : IsOpen (ph.source ∩ Metric.thickening r_tor modelPuncturedTorus4D) :=
        ph.open_source.inter Metric.isOpen_thickening
      have h2 := (((S1.t l).htor_cd jC).continuousOn.mono
        (Set.inter_subset_right.trans htor_sub)).isOpen_inter_preimage h1 e.open_source
      simpa [Set.inter_assoc] using h2
    have hzU : z ∈ ph.source ∩ Metric.thickening r_tor modelPuncturedTorus4D ∩
        (S1.t l).torusMap jC ⁻¹' e.source :=
      ⟨⟨hcd.mem_toOpenPartialHomeomorph_source hfd (by simp), hz⟩, mem_chart_source Euc4 _⟩
    have hV_open : IsOpen ((S1.t l).torusMap jC ''
        (ph.source ∩ Metric.thickening r_tor modelPuncturedTorus4D ∩ (S1.t l).torusMap jC ⁻¹' e.source)) :=
      r2b_open_image_of_local_diffeo ((S1.t l).htor_open jC) hU_open (fun _ hx => htor_sub hx.1.2)
        ((S1.t l).htor_cd jC) ((S1.t l).htor_bij jC)
    have hev : T_inv =ᶠ[𝓝 ((S1.t l).torusMap jC z)] (ph.symm ∘ e) := by
      filter_upwards [hV_open.mem_nhds ⟨z, hzU, rfl⟩] with y hy
      rcases hy with ⟨z', ⟨⟨hz'_ph, hz'_th⟩, hz'_src⟩, rfl⟩
      rw [hTinv_left z' hz'_th]
      change z' = ph.symm (e ((S1.t l).torusMap jC z'))
      have hcoe := hcd.toOpenPartialHomeomorph_coe hfd (by simp)
      have := ph.left_inv hz'_ph
      rw [hcoe] at this; exact this.symm
    have hcomp : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (ph.symm ∘ e) ((S1.t l).torusMap jC z) := by
      have he_md : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e ((S1.t l).torusMap jC z) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))
      exact hph_cd.contMDiffAt.comp _ he_md
    exact (hcomp.congr_of_eventuallyEq hev).contMDiffWithinAt
  -- Step 4: Smooth pullback `Ψ_raw(z) := T_inv (G.baseMap z)` near compact `K_0 := {s31cNegOrthoS1} × ClosedD2`!
  let K_0 : Set Euc4 := (fun w : ClosedD2 => euc2ProdToEuc4 (s31cNegOrthoS1.1, w.1)) '' Set.univ
  have hK0_cpt : IsCompact K_0 :=
    isCompact_univ.image (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk continuous_subtype_val))
  have hK0_sub_punc : K_0 ⊆ handleToEuc4 '' puncturedDiscBase G.toThickened.genus G.genus_pos := by
    rintro _ ⟨w, _, rfl⟩
    let u0 : ClosedD2 := ⟨s31cNegOrthoS1.1, sphere_subset_closedBall s31cNegOrthoS1.2⟩
    refine ⟨(u0, w), fun m => ?_, rfl⟩
    have hcent : ‖punctureCenter G.toThickened.genus m‖ + punctureRadius G.toThickened.genus < 1 / 4 :=
      punctureCenter_norm_add_radius_lt_quarter G.genus_pos m
    have htri : ‖(u0.1 : Euc 2)‖ - ‖punctureCenter G.toThickened.genus m‖ ≤
        ‖(u0.1 : Euc 2) - punctureCenter G.toThickened.genus m‖ := norm_sub_norm_le _ _
    have hu0_norm : ‖(u0.1 : Euc 2)‖ = 1 := norm_eq_one_of_boundaryS1 s31cNegOrthoS1
    linarith
  have hK0_sub_baseDom : K_0 ⊆ G.baseOpenDom := hK0_sub_punc.trans G.base_subset_dom
  have hK0_map : ∀ w : ClosedD2,
      G.baseMap (euc2ProdToEuc4 (s31cNegOrthoS1.1, w.1)) =
        (S1.t l).torusMap jC (if isB then
          torusThickMap (-(r2bUnitCircle ((1 / 8 : ℝ) * w.1 0) : Euc 2)) s31cNegOrthoS1.1
            (-(r2bUnitCircle ((1 / 8 : ℝ) * w.1 1) : Euc 2))
        else
          torusThickMap s31cNegOrthoS1.1 (-(r2bUnitCircle ((1 / 8 : ℝ) * w.1 0) : Euc 2))
            (r2bUnitCircle ((1 / 8 : ℝ) * w.1 1) : Euc 2)) := fun w => by
    let p_att : attachingRegion := ⟨(⟨s31cNegOrthoS1.1, sphere_subset_closedBall s31cNegOrthoS1.2⟩, w), s31cNegOrthoS1.2⟩
    have h1 := G.agrees_b p_att
    rw [hBasis_eq p_att] at h1
    rw [show euc2ProdToEuc4 (s31cNegOrthoS1.1, w.1) = handleToEuc4 p_att.1 from rfl, h1]
    congr 1; cases isB <;> simp [torusBasisAMap, torusBasisBMap, p_att,
      s31c_rotAngle2D_base_eq, s31c_rotAngle2D_anti_eq]
  -- Open domain `U_pull` around `K_0` where `G.baseMap` lands in `V_tor` and `T_inv (G.baseMap z)`
  -- lies in `Metric.thickening (δ_cyl / 2) K_cyl_dom` and `r2bTorusUnpackDom` with good unpack signs!
  let GoodUnpack (q : Euc4) : Prop :=
    q ∈ Metric.thickening (δ_cyl / 2) K_cyl_dom ∧ q ∈ r2bTorusUnpackDom ∧
    (0 < (r2bTorusUnpackV q) 0 ∧ isB = false ∨ (r2bTorusUnpackV q) 0 < 0 ∧ isB = true) ∧
    (if isB then (r2bTorusUnpackPhi q) 1 < 0 ∧ (r2bTorusUnpackTheta q) 0 < 0
     else (r2bTorusUnpackTheta q) 1 < 0 ∧ (r2bTorusUnpackPhi q) 0 < 0) ∧
    ‖r2bTorusUnpackV q‖ > 1 / 2 ∧
    |(r2bTorusUnpackV q) 1| < (1 / 2) * ‖r2bTorusUnpackV q‖ ∧
    (if isB then |(r2bTorusUnpackTheta q) 1| < 1 / 2 ∧ |(r2bTorusUnpackPhi q) 0| < 1 / 2
     else |(r2bTorusUnpackPhi q) 1| < 1 / 2 ∧ |(r2bTorusUnpackTheta q) 0| < 1 / 2)
  have hGood_open : IsOpen {q : Euc4 | GoodUnpack q} := by
    have hV_c := contDiffOn_r2bTorusUnpackV.continuousOn
    have hT_c := continuousOn_r2bTorusUnpackTheta
    have hP_c := continuousOn_r2bTorusUnpackPhi
    have hBase_open : IsOpen (Metric.thickening (δ_cyl / 2) K_cyl_dom ∩ r2bTorusUnpackDom) :=
      Metric.isOpen_thickening.inter r2bTorusUnpackDom_isOpen
    have hSgn_open : IsOpen ((Metric.thickening (δ_cyl / 2) K_cyl_dom ∩ r2bTorusUnpackDom) ∩
        {q | (0 < (r2bTorusUnpackV q) 0 ∧ isB = false ∨ (r2bTorusUnpackV q) 0 < 0 ∧ isB = true)}) := by
      cases isB
      · have := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
            (hV_c.mono Set.inter_subset_right)).isOpen_inter_preimage hBase_open (isOpen_Ioi (a := (0 : ℝ)))
        simpa [Set.preimage, Set.mem_Ioi] using this
      · have := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
            (hV_c.mono Set.inter_subset_right)).isOpen_inter_preimage hBase_open (isOpen_Iio (a := (0 : ℝ)))
        simpa [Set.preimage, Set.mem_Iio] using this
    have hNorm_open : IsOpen ((Metric.thickening (δ_cyl / 2) K_cyl_dom ∩ r2bTorusUnpackDom) ∩
        {q | ‖r2bTorusUnpackV q‖ > 1 / 2}) := by
      have := (continuous_norm.comp_continuousOn (hV_c.mono Set.inter_subset_right)).isOpen_inter_preimage
        hBase_open (isOpen_Ioi (a := (1 / 2 : ℝ)))
      simpa [Set.preimage, Set.mem_Ioi] using this
    have hV1_open : IsOpen ((Metric.thickening (δ_cyl / 2) K_cyl_dom ∩ r2bTorusUnpackDom) ∩
        {q | |(r2bTorusUnpackV q) 1| < (1 / 2) * ‖r2bTorusUnpackV q‖}) := by
      have hdiff : ContinuousOn (fun q => (1 / 2 : ℝ) * ‖r2bTorusUnpackV q‖ - |(r2bTorusUnpackV q) 1|)
          (Metric.thickening (δ_cyl / 2) K_cyl_dom ∩ r2bTorusUnpackDom) :=
        (continuousOn_const.mul (continuous_norm.comp_continuousOn (hV_c.mono Set.inter_subset_right))).sub
          (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs).comp_continuousOn
            (hV_c.mono Set.inter_subset_right))
      have := hdiff.isOpen_inter_preimage hBase_open (isOpen_Ioi (a := (0 : ℝ)))
      convert this using 1; ext q; simp [sub_pos]
    have hAng_open : IsOpen ((Metric.thickening (δ_cyl / 2) K_cyl_dom ∩ r2bTorusUnpackDom) ∩
        {q | (if isB then (r2bTorusUnpackPhi q) 1 < 0 ∧ (r2bTorusUnpackTheta q) 0 < 0
              else (r2bTorusUnpackTheta q) 1 < 0 ∧ (r2bTorusUnpackPhi q) 0 < 0) ∧
             (if isB then |(r2bTorusUnpackTheta q) 1| < 1 / 2 ∧ |(r2bTorusUnpackPhi q) 0| < 1 / 2
              else |(r2bTorusUnpackPhi q) 1| < 1 / 2 ∧ |(r2bTorusUnpackTheta q) 0| < 1 / 2)}) := by
      cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have ha := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn
          (hT_c.mono Set.inter_subset_right)).isOpen_inter_preimage hBase_open (isOpen_Iio (a := (0 : ℝ)))
        have hb := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
          (hP_c.mono Set.inter_subset_right)).isOpen_inter_preimage hBase_open (isOpen_Iio (a := (0 : ℝ)))
        have hc := (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs).comp_continuousOn
          (hP_c.mono Set.inter_subset_right)).isOpen_inter_preimage hBase_open (isOpen_Iio (a := (1 / 2 : ℝ)))
        have hd := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs).comp_continuousOn
          (hT_c.mono Set.inter_subset_right)).isOpen_inter_preimage hBase_open (isOpen_Iio (a := (1 / 2 : ℝ)))
        convert ((ha.inter hb).inter (hc.inter hd)) using 1; ext q; simp; tauto
      · simp only [↓reduceIte]
        have ha := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn
          (hP_c.mono Set.inter_subset_right)).isOpen_inter_preimage hBase_open (isOpen_Iio (a := (0 : ℝ)))
        have hb := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
          (hT_c.mono Set.inter_subset_right)).isOpen_inter_preimage hBase_open (isOpen_Iio (a := (0 : ℝ)))
        have hc := (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs).comp_continuousOn
          (hT_c.mono Set.inter_subset_right)).isOpen_inter_preimage hBase_open (isOpen_Iio (a := (1 / 2 : ℝ)))
        have hd := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs).comp_continuousOn
          (hP_c.mono Set.inter_subset_right)).isOpen_inter_preimage hBase_open (isOpen_Iio (a := (1 / 2 : ℝ)))
        convert ((ha.inter hb).inter (hc.inter hd)) using 1; ext q; simp; tauto
    convert ((hSgn_open.inter hNorm_open).inter (hV1_open.inter hAng_open)) using 1
    ext q; simp only [GoodUnpack, mem_setOf_eq, mem_inter_iff]; tauto
  have hK0_good : ∀ w : ClosedD2,
      G.baseMap (euc2ProdToEuc4 (s31cNegOrthoS1.1, w.1)) ∈ V_tor ∧
      GoodUnpack (T_inv (G.baseMap (euc2ProdToEuc4 (s31cNegOrthoS1.1, w.1)))) := fun w => by
    have hw1 : ‖(w.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2
    have hw0_abs : |(1 / 8 : ℝ) * w.1 0| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      have := Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le w.1 0).trans hw1; linarith
    have hw1_abs : |(1 / 8 : ℝ) * w.1 1| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      have := Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le w.1 1).trans hw1; linarith
    have hcos_pos : ∀ a : ℝ, |a| ≤ 1 / 8 → (1 / 2 : ℝ) < Real.cos a := fun a ha => by
      have hc := Real.one_sub_sq_div_two_le_cos (x := a)
      have ha2 : a ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
      linarith
    have hsin_lt : ∀ a : ℝ, |a| ≤ 1 / 8 → |Real.sin a| < 1 / 2 := fun a ha => by
      have hs := Real.abs_sin_le_abs (x := a); linarith
    let z0 : Euc4 := if isB then
      torusThickMap (-(r2bUnitCircle ((1 / 8 : ℝ) * w.1 0) : Euc 2)) s31cNegOrthoS1.1
        (-(r2bUnitCircle ((1 / 8 : ℝ) * w.1 1) : Euc 2))
      else
        torusThickMap s31cNegOrthoS1.1 (-(r2bUnitCircle ((1 / 8 : ℝ) * w.1 0) : Euc 2))
          (r2bUnitCircle ((1 / 8 : ℝ) * w.1 1) : Euc 2)
    have hz0_cyl : z0 ∈ K_cyl_dom := by
      cases isB
      · let φw : BoundaryS1 := ⟨-(r2bUnitCircle ((1 / 8 : ℝ) * w.1 0) : Euc 2), by
          rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
        let vw : ClosedD2 := ⟨(r2bUnitCircle ((1 / 8 : ℝ) * w.1 1) : Euc 2),
          mem_closedBall_zero_iff.mpr (norm_eq_one_of_boundaryS1 _).le⟩
        exact ⟨(φw, vw), trivial, rfl⟩
      · let θw : BoundaryS1 := ⟨-(r2bUnitCircle ((1 / 8 : ℝ) * w.1 0) : Euc 2), by
          rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
        let vw : ClosedD2 := ⟨-(r2bUnitCircle ((1 / 8 : ℝ) * w.1 1) : Euc 2),
          mem_closedBall_zero_iff.mpr (by rw [norm_neg, norm_eq_one_of_boundaryS1])⟩
        exact ⟨(θw, vw), trivial, rfl⟩
    have hz0_th : z0 ∈ Metric.thickening r_tor modelPuncturedTorus4D :=
      Metric.self_subset_thickening hrtor0 _ (hKcyl_sub_MPT hz0_cyl)
    have hmap : G.baseMap (euc2ProdToEuc4 (s31cNegOrthoS1.1, w.1)) = (S1.t l).torusMap jC z0 := hK0_map w
    refine ⟨hmap ▸ ⟨z0, hz0_th, rfl⟩, ?_⟩
    rw [hmap, hTinv_left z0 hz0_th]
    have hrc0 : ∀ a : ℝ, (r2bUnitCircle a : Euc 2) 0 = Real.cos a := fun a => by
      simp [r2bUnitCircle, rotAngle2D, torusBaseE0]
    have hrc1 : ∀ a : ℝ, (r2bUnitCircle a : Euc 2) 1 = Real.sin a := fun a => by
      simp [r2bUnitCircle, rotAngle2D, torusBaseE0]
    have huc_b : ∀ a : ℝ, -4 < (r2bUnitCircle a : Euc 2) 0 ∧ -4 < (r2bUnitCircle a : Euc 2) 1 ∧
        -4 < (-(r2bUnitCircle a : Euc 2)) 0 ∧ -4 < (-(r2bUnitCircle a : Euc 2)) 1 := fun a => by
      have hc := Real.abs_cos_le_one a; have hs := Real.abs_sin_le_one a
      have hc1 := abs_le.mp hc; have hs1 := abs_le.mp hs
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [r2bUnitCircle, rotAngle2D, torusBaseE0] <;> linarith
    cases isB
    · let φw : BoundaryS1 := ⟨-(r2bUnitCircle ((1 / 8 : ℝ) * w.1 0) : Euc 2), by
        rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
      have hu := r2bTorusUnpack_torusThickMap (θ := s31cNegOrthoS1) (φ := φw)
        (huc_b ((1 / 8 : ℝ) * w.1 1)).1 (huc_b ((1 / 8 : ℝ) * w.1 1)).2.1
      have hz0_eq : z0 = torusThickMap s31cNegOrthoS1.1 φw.1 (r2bUnitCircle ((1 / 8 : ℝ) * w.1 1) : Euc 2) := rfl
      rw [hz0_eq]
      refine ⟨Metric.self_subset_thickening (half_pos hδcyl0) _ hz0_cyl, hu.1,
        Or.inl ⟨by rw [hu.2.1, hrc0]; linarith [hcos_pos _ hw1_abs], rfl⟩,
        by simp only [Bool.false_eq_true, ↓reduceIte, hu.2.2.1, hu.2.2.2]
           exact ⟨by change (-1 : ℝ) < 0; norm_num,
             by change (-(r2bUnitCircle _ : Euc 2)) 0 < 0; rw [PiLp.neg_apply, hrc0]; linarith [hcos_pos _ hw0_abs]⟩,
        by rw [hu.2.1, norm_eq_one_of_boundaryS1]; norm_num,
        by rw [hu.2.1, norm_eq_one_of_boundaryS1, mul_one, hrc1]; exact hsin_lt _ hw1_abs,
        by simp only [Bool.false_eq_true, ↓reduceIte, hu.2.2.1, hu.2.2.2]
           exact ⟨by change |(-(r2bUnitCircle _ : Euc 2)) 1| < 1 / 2; rw [PiLp.neg_apply, hrc1, abs_neg]; exact hsin_lt _ hw0_abs,
             by change |(0 : ℝ)| < 1 / 2; norm_num⟩⟩
    · let θw : BoundaryS1 := ⟨-(r2bUnitCircle ((1 / 8 : ℝ) * w.1 0) : Euc 2), by
        rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
      have hu := r2bTorusUnpack_torusThickMap (θ := θw) (φ := s31cNegOrthoS1)
        (huc_b ((1 / 8 : ℝ) * w.1 1)).2.2.1 (huc_b ((1 / 8 : ℝ) * w.1 1)).2.2.2
      have hz0_eq : z0 = torusThickMap θw.1 s31cNegOrthoS1.1 (-(r2bUnitCircle ((1 / 8 : ℝ) * w.1 1) : Euc 2)) := rfl
      rw [hz0_eq]
      refine ⟨Metric.self_subset_thickening (half_pos hδcyl0) _ hz0_cyl, hu.1,
        Or.inr ⟨by rw [hu.2.1, PiLp.neg_apply, hrc0]; linarith [hcos_pos _ hw1_abs], rfl⟩,
        by simp only [↓reduceIte, hu.2.2.1, hu.2.2.2]
           exact ⟨by change (-1 : ℝ) < 0; norm_num,
             by change (-(r2bUnitCircle _ : Euc 2)) 0 < 0; rw [PiLp.neg_apply, hrc0]; linarith [hcos_pos _ hw0_abs]⟩,
        by rw [hu.2.1, norm_neg, norm_eq_one_of_boundaryS1]; norm_num,
        by rw [hu.2.1, norm_neg, norm_eq_one_of_boundaryS1, mul_one, PiLp.neg_apply, hrc1, abs_neg]
           exact hsin_lt _ hw1_abs,
        by simp only [↓reduceIte, hu.2.2.1, hu.2.2.2]
           exact ⟨by change |(-(r2bUnitCircle _ : Euc 2)) 1| < 1 / 2; rw [PiLp.neg_apply, hrc1, abs_neg]; exact hsin_lt _ hw0_abs,
             by change |(0 : ℝ)| < 1 / 2; norm_num⟩⟩
  -- Open neighborhood `U_pull ⊆ G.baseOpenDom` around `K_0` where `Ψ_raw(z) = T_inv (G.baseMap z)`
  -- is `C^∞`, has bijective `fderiv`, and satisfies `GoodUnpack`:
  let Ψ_raw : Euc4 → Euc4 := fun z => T_inv (G.baseMap z)
  let U_pull : Set Euc4 := G.baseOpenDom ∩ G.baseMap ⁻¹' (V_tor ∩ T_inv ⁻¹' {q | GoodUnpack q})
  have hUpull_open : IsOpen U_pull := by
    have hV_good : IsOpen (V_tor ∩ T_inv ⁻¹' {q | GoodUnpack q}) :=
      hTinv_cd.continuousOn.isOpen_inter_preimage hVtor_open hGood_open
    exact G.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage G.isOpen_baseOpenDom hV_good
  have hK0_sub_Upull : K_0 ⊆ U_pull := by
    rintro _ ⟨w, _, rfl⟩
    exact ⟨hK0_sub_baseDom ⟨w, trivial, rfl⟩, (hK0_good w).1, (hK0_good w).2⟩
  have hΨraw_cd : ContDiffOn ℝ ∞ Ψ_raw U_pull := by
    intro z hz
    have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_raw z :=
      (hTinv_cd.contMDiffAt (hVtor_open.mem_nhds hz.2.1)).comp z
        (G.contMDiffOn_baseMap.contMDiffAt (G.isOpen_baseOpenDom.mem_nhds hz.1))
    exact (contMDiffAt_iff_contDiffAt.mp hmd).contDiffWithinAt
  have hΨraw_bij : ∀ z ∈ U_pull, Function.Bijective (fderiv ℝ Ψ_raw z) := fun z hz => by
    let y := G.baseMap z
    let q := Ψ_raw z
    have hq_th : q ∈ Metric.thickening r_tor modelPuncturedTorus4D := (hTinv_right y hz.2.1).1
    have hq_eq : (S1.t l).torusMap jC q = y := (hTinv_right y hz.2.1).2
    let e := chartAt Euc4 y
    have h1 : ContDiffAt ℝ ∞ (e ∘ G.baseMap) z := by
      have hmd := ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e.open_source.mem_nhds (mem_chart_source Euc4 y))).comp z
          (G.contMDiffOn_baseMap.contMDiffAt (G.isOpen_baseOpenDom.mem_nhds hz.1))
      exact contMDiffAt_iff_contDiffAt.mp hmd
    have h2 : ContDiffAt ℝ ∞ (e ∘ (S1.t l).torusMap jC) q := by
      have hmd := ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e.open_source.mem_nhds (by rw [hq_eq]; exact mem_chart_source Euc4 y))).comp q
          (((S1.t l).htor_cd jC).contMDiffAt (((S1.t l).htor_open jC).mem_nhds (htor_sub hq_th)))
      exact contMDiffAt_iff_contDiffAt.mp hmd
    have hev : (e ∘ (S1.t l).torusMap jC) ∘ Ψ_raw =ᶠ[𝓝 z] e ∘ G.baseMap := by
      filter_upwards [hUpull_open.mem_nhds hz] with z' hz'
      change e ((S1.t l).torusMap jC (T_inv (G.baseMap z'))) = e (G.baseMap z')
      rw [(hTinv_right (G.baseMap z') hz'.2.1).2]
    have hcomp := ((h2.differentiableAt (by simp)).hasFDerivAt.comp z
      ((hΨraw_cd.contDiffAt (hUpull_open.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hev.fderiv_eq] at hcomp
    have hbijL : Function.Bijective (fderiv ℝ (e ∘ (S1.t l).torusMap jC) q) := by
      have h3 := (S1.t l).htor_bij jC q (htor_sub hq_th)
      rwa [hq_eq] at h3
    have hbijR : Function.Bijective (fderiv ℝ (e ∘ G.baseMap) z) := G.bij_fderiv_baseMap z hz.1
    rw [hcomp] at hbijR
    have hinj : Function.Injective (fderiv ℝ Ψ_raw z) := fun a b hab =>
      hbijR.1 (by simp only [ContinuousLinearMap.comp_apply, hab])
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Pick `r_box ∈ (0, 1/8)` so `Icc (-r_box) r_box ×ˢ closedBall 0 (1 + r_box)` maps into `U_pull`!
  let ιMap : ℝ × Euc 2 → Euc4 := fun p => euc2ProdToEuc4 ((1 - p.1) • s31cNegOrthoS1.1, p.2)
  have hι_cd : ContDiff ℝ ∞ ιMap :=
    euc2ProdToEuc4CLM.contDiff.comp
      (((contDiff_const.sub contDiff_fst).smul contDiff_const).prodMk contDiff_snd)
  have hpre_open : IsOpen (ιMap ⁻¹' U_pull) := hUpull_open.preimage hι_cd.continuous
  have hpre_sub : ({(0 : ℝ)} : Set ℝ) ×ˢ Metric.closedBall (0 : Euc 2) 1 ⊆ ιMap ⁻¹' U_pull := by
    rintro ⟨s, w⟩ ⟨rfl, hw⟩
    change euc2ProdToEuc4 ((1 - (0 : ℝ)) • s31cNegOrthoS1.1, w) ∈ U_pull
    rw [sub_zero, one_smul]
    exact hK0_sub_Upull ⟨⟨w, hw⟩, trivial, rfl⟩
  obtain ⟨r_pre, hrpre0, hrpre_sub⟩ :=
    (isCompact_singleton.prod (isCompact_closedBall (0 : Euc 2) 1)).exists_thickening_subset_open
      hpre_open hpre_sub
  let r_box : ℝ := min (r_pre / 2) (1 / 16)
  have hrbox0 : 0 < r_box := lt_min (half_pos hrpre0) (by norm_num)
  have hrbox_le : r_box ≤ 1 / 16 := min_le_right _ _
  have hbox_in_Upull : ∀ s ∈ Set.Icc (-r_box) r_box, ∀ w ∈ Metric.closedBall (0 : Euc 2) (1 + r_box),
      ιMap (s, w) ∈ U_pull := fun s hs w hw => by
    apply hrpre_sub
    by_cases hw1 : ‖w‖ ≤ 1
    · refine Metric.mem_thickening_iff.mpr ⟨(0, w), ⟨rfl, mem_closedBall_zero_iff.mpr hw1⟩, ?_⟩
      rw [Prod.dist_eq, Real.dist_eq, sub_zero, dist_self, max_eq_left (abs_nonneg s)]
      exact (abs_le.mpr hs).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hrpre0))
    · push Not at hw1
      have hw_pos : 0 < ‖w‖ := lt_trans zero_lt_one hw1
      let w0 : Euc 2 := ‖w‖⁻¹ • w
      have hw0_n : ‖w0‖ = 1 := by
        dsimp only [w0]; rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hw_pos).le, inv_mul_cancel₀ hw_pos.ne']
      refine Metric.mem_thickening_iff.mpr ⟨(0, w0), ⟨rfl, mem_closedBall_zero_iff.mpr hw0_n.le⟩, ?_⟩
      rw [Prod.dist_eq, Real.dist_eq, sub_zero]
      have hd_w : dist w w0 ≤ r_box := by
        rw [dist_eq_norm]
        have hsub : w - w0 = (1 - ‖w‖⁻¹) • w := by dsimp only [w0]; rw [sub_smul, one_smul]
        rw [hsub, norm_smul, Real.norm_of_nonneg (by have : ‖w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw1.le; linarith),
          sub_mul, one_mul, inv_mul_cancel₀ hw_pos.ne']
        linarith [mem_closedBall_zero_iff.mp hw]
      exact max_lt ((abs_le.mpr hs).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hrpre0)))
        (hd_w.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hrpre0)))
  -- Step 5: Smooth radial norm-squared `R(s, w) := ‖r2bTorusUnpackV (Ψ_raw (ιMap (s, w)))‖ ^ 2`:
  -- Prove `R(0, w) = 1`, `fderiv_w R(0, w) = 0`, AND `∂_s R(0, w) > 0` on `closedBall 0 1`!
  let R4 : Euc4 → ℝ := fun z => ‖r2bTorusUnpackV (Ψ_raw z)‖ ^ 2
  have hR4_cd : ContDiffOn ℝ ∞ R4 U_pull := by
    have hV : ContDiffOn ℝ ∞ (fun z => r2bTorusUnpackV (Ψ_raw z)) U_pull :=
      contDiffOn_r2bTorusUnpackV.comp hΨraw_cd (fun _ hz => hz.2.2.2.1)
    have hEq : R4 = fun z => inner ℝ (r2bTorusUnpackV (Ψ_raw z)) (r2bTorusUnpackV (Ψ_raw z)) := by
      funext z; exact (real_inner_self_eq_norm_sq _).symm
    rw [hEq]; exact hV.inner ℝ hV
  let R : ℝ × Euc 2 → ℝ := fun p => R4 (ιMap p)
  have hR_cd_at : ∀ p, ιMap p ∈ U_pull → ContDiffAt ℝ ∞ R p := fun p hp =>
    (hR4_cd.contDiffAt (hUpull_open.mem_nhds hp)).comp p hι_cd.contDiffAt
  have hR0_eq1 : ∀ w : Euc 2, ‖w‖ ≤ 1 → R (0, w) = 1 := fun w hw => by
    let wD : ClosedD2 := ⟨w, mem_closedBall_zero_iff.mpr hw⟩
    have h1 := hK0_map wD
    have hz_eq : ιMap (0, w) = euc2ProdToEuc4 (s31cNegOrthoS1.1, w) := by simp [ιMap]
    dsimp only [R, R4, Ψ_raw]; rw [hz_eq, h1]
    have huc_b : ∀ a : ℝ, -4 < (r2bUnitCircle a : Euc 2) 0 ∧ -4 < (r2bUnitCircle a : Euc 2) 1 ∧
        -4 < (-(r2bUnitCircle a : Euc 2)) 0 ∧ -4 < (-(r2bUnitCircle a : Euc 2)) 1 := fun a => by
      have hc := abs_le.mp (Real.abs_cos_le_one a); have hs := abs_le.mp (Real.abs_sin_le_one a)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [r2bUnitCircle, rotAngle2D, torusBaseE0] <;> linarith
    cases isB
    · let φw : BoundaryS1 := ⟨-(r2bUnitCircle ((1 / 8 : ℝ) * w 0) : Euc 2), by
        rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
      have hT := hTinv_left (torusThickMap s31cNegOrthoS1.1 φw.1 (r2bUnitCircle ((1 / 8 : ℝ) * w 1) : Euc 2))
        (Metric.self_subset_thickening hrtor0 _ (hKcyl_sub_MPT
          ⟨(φw, ⟨(r2bUnitCircle ((1 / 8 : ℝ) * w 1) : Euc 2),
            mem_closedBall_zero_iff.mpr (norm_eq_one_of_boundaryS1 _).le⟩), trivial, rfl⟩))
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hT, (r2bTorusUnpack_torusThickMap (θ := s31cNegOrthoS1) (φ := φw) (huc_b _).1 (huc_b _).2.1).2.1,
        norm_eq_one_of_boundaryS1]; norm_num
    · let θw : BoundaryS1 := ⟨-(r2bUnitCircle ((1 / 8 : ℝ) * w 0) : Euc 2), by
        rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
      have hT := hTinv_left (torusThickMap θw.1 s31cNegOrthoS1.1 (-(r2bUnitCircle ((1 / 8 : ℝ) * w 1) : Euc 2)))
        (Metric.self_subset_thickening hrtor0 _ (hKcyl_sub_MPT
          ⟨(θw, ⟨-(r2bUnitCircle ((1 / 8 : ℝ) * w 1) : Euc 2),
            mem_closedBall_zero_iff.mpr (by rw [norm_neg, norm_eq_one_of_boundaryS1])⟩), trivial, rfl⟩))
      simp only [↓reduceIte]
      rw [hT, (r2bTorusUnpack_torusThickMap (θ := θw) (φ := s31cNegOrthoS1) (huc_b _).2.2.1 (huc_b _).2.2.2).2.1,
        norm_neg, norm_eq_one_of_boundaryS1]; norm_num
  -- Prove `R(s, w) > 1` for all `0 < s ≤ r_box` and `‖w‖ ≤ 1` (using `hSeam`!):
  have hR_gt1_pos : ∀ s ∈ Set.Ioc (0 : ℝ) r_box, ∀ w : Euc 2, ‖w‖ ≤ 1 → 1 < R (s, w) := fun s hs w hw => by
    have hz_in : ιMap (s, w) ∈ U_pull := hbox_in_Upull s ⟨by linarith [hs.1], hs.2⟩ w
      (mem_closedBall_zero_iff.mpr (by linarith [hrbox0]))
    have hu_norm : ‖(1 - s) • s31cNegOrthoS1.1‖ = 1 - s := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hs.2, hrbox_le]), norm_eq_one_of_boundaryS1, mul_one]
    let uS : ClosedD2 := ⟨(1 - s) • s31cNegOrthoS1.1, mem_closedBall_zero_iff.mpr (by rw [hu_norm]; linarith [hs.1])⟩
    let wD : ClosedD2 := ⟨w, mem_closedBall_zero_iff.mpr hw⟩
    have hp_punc : (uS, wD) ∈ puncturedDiscBase G.toThickened.genus G.genus_pos := fun m => by
      have hcent : ‖punctureCenter G.toThickened.genus m‖ + punctureRadius G.toThickened.genus < 1 / 4 :=
        punctureCenter_norm_add_radius_lt_quarter G.genus_pos m
      have htri : ‖(uS.1 : Euc 2)‖ - ‖punctureCenter G.toThickened.genus m‖ ≤
          ‖(uS.1 : Euc 2) - punctureCenter G.toThickened.genus m‖ := norm_sub_norm_le _ _
      change punctureRadius G.toThickened.genus ≤ ‖(uS.1 : Euc 2) - punctureCenter G.toThickened.genus m‖
      have huS_ge : (3 / 4 : ℝ) ≤ ‖(uS.1 : Euc 2)‖ := by change (3 / 4 : ℝ) ≤ ‖(1 - s) • s31cNegOrthoS1.1‖; rw [hu_norm]; linarith [hs.2, hrbox_le]
      linarith
    have hmem_G : G.baseMap (ιMap (s, w)) ∈ G.toThickened.thickening := by
      rw [G.thickening_eq]; exact Or.inl ⟨_, ⟨(uS, wD), hp_punc, rfl⟩, rfl⟩
    have hnot_bdy : G.baseMap (ιMap (s, w)) ∉
        Set.range (if isB then (S1.T l).stage.toThickened.basisB j else (S1.T l).stage.toThickened.basisA j).map := by
      rintro ⟨p_att, hp_eq⟩
      rw [← G.agrees_b p_att] at hp_eq
      have hp_att_punc : p_att.1 ∈ puncturedDiscBase G.toThickened.genus G.genus_pos := fun m => by
        have hcent : ‖punctureCenter G.toThickened.genus m‖ + punctureRadius G.toThickened.genus < 1 / 4 :=
          punctureCenter_norm_add_radius_lt_quarter G.genus_pos m
        have htri : ‖(p_att.1.1 : Euc 2)‖ - ‖punctureCenter G.toThickened.genus m‖ ≤
            ‖(p_att.1.1 : Euc 2) - punctureCenter G.toThickened.genus m‖ := norm_sub_norm_le _ _
        rw [mem_sphere_zero_iff_norm.mp p_att.2] at htri; linarith
      have heq_z := G.injOn_base ⟨p_att.1, hp_att_punc, rfl⟩ ⟨(uS, wD), hp_punc, rfl⟩ hp_eq
      have hfst := congrArg (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) heq_z
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp p_att.2] at hfst
      change (1 : ℝ) = ‖(1 - s) • s31cNegOrthoS1.1‖ at hfst
      rw [hu_norm] at hfst; linarith [hs.1]
    have hnot_S1 : G.baseMap (ιMap (s, w)) ∉ (S1.T l).stage.toThickened.thickening := fun hS1 =>
      hnot_bdy (hSeam ▸ ⟨hmem_G, hS1⟩)
    by_contra hle; push Not at hle
    have hq := hz_in.2.2
    have hv_le1 : ‖r2bTorusUnpackV (Ψ_raw (ιMap (s, w)))‖ ≤ 1 := by
      change ‖r2bTorusUnpackV (Ψ_raw (ιMap (s, w)))‖ ^ 2 ≤ 1 at hle
      nlinarith [norm_nonneg (r2bTorusUnpackV (Ψ_raw (ιMap (s, w))))]
    have hθ_n : ‖r2bTorusUnpackTheta (Ψ_raw (ιMap (s, w)))‖ = 1 := by
      dsimp only [r2bTorusUnpackTheta]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq.2.1.1)]
    have hφ_n : ‖r2bTorusUnpackPhi (Ψ_raw (ιMap (s, w)))‖ = 1 := by
      dsimp only [r2bTorusUnpackPhi]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq.2.1.2)]
    let θq : BoundaryS1 := ⟨r2bTorusUnpackTheta (Ψ_raw (ιMap (s, w))), mem_sphere_zero_iff_norm.mpr hθ_n⟩
    let φq : BoundaryS1 := ⟨r2bTorusUnpackPhi (Ψ_raw (ιMap (s, w))), mem_sphere_zero_iff_norm.mpr hφ_n⟩
    let vq : ClosedD2 := ⟨r2bTorusUnpackV (Ψ_raw (ιMap (s, w))), mem_closedBall_zero_iff.mpr hv_le1⟩
    have htp : (θq, φq) ∈ torusPunctured2D := by
      change (1 / 16 : ℝ) ≤ ‖(θq.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φq.1 : Euc 2) - torusBaseE0‖ ^ 2
      have hcoord : (if isB then (φq.1 : Euc 2) 1 < 0 ∧ |(φq.1 : Euc 2) 0| < 1 / 2
          else (θq.1 : Euc 2) 1 < 0 ∧ |(θq.1 : Euc 2) 0| < 1 / 2) := by
        cases isB
        · exact ⟨hq.2.2.2.1.1, hq.2.2.2.2.2.2.2⟩
        · exact ⟨hq.2.2.2.1.1, hq.2.2.2.2.2.2.2⟩
      cases isB
      · have hsq1 : (1 / 4 : ℝ) ≤ ‖(θq.1 : Euc 2) - torusBaseE0‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [torusBaseE0, PiLp.sub_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
            Real.norm_eq_abs, sq_abs, sub_zero]
          have h0 := abs_lt.mp hcoord.2
          nlinarith [sq_nonneg ((θq.1 : Euc 2) 1)]
        nlinarith [sq_nonneg ‖(φq.1 : Euc 2) - torusBaseE0‖]
      · have hsq1 : (1 / 4 : ℝ) ≤ ‖(φq.1 : Euc 2) - torusBaseE0‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [torusBaseE0, PiLp.sub_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
            Real.norm_eq_abs, sq_abs, sub_zero]
          have h0 := abs_lt.mp hcoord.2
          nlinarith [sq_nonneg ((φq.1 : Euc 2) 1)]
        nlinarith [sq_nonneg ‖(θq.1 : Euc 2) - torusBaseE0‖]
    have hq_in_MPT : Ψ_raw (ιMap (s, w)) ∈ modelPuncturedTorus4D := by
      have hrec : torusThickMap θq.1 φq.1 vq.1 = Ψ_raw (ιMap (s, w)) :=
        r2bTorusUnpack_reconstruct hq.2.1
      rw [← hrec]
      exact ⟨((θq, φq), vq), ⟨htp, trivial⟩, rfl⟩
    have hmem_S1 : G.baseMap (ιMap (s, w)) ∈ (S1.T l).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq l]; right
      refine Set.mem_iUnion.mpr ⟨jC, Ψ_raw (ιMap (s, w)), hq_in_MPT, (hTinv_right _ hz_in.2.1).2⟩
    exact hnot_S1 hmem_S1
  -- Helper: `fderiv ℝ R4 (s31cNegOrthoS1, w) (0, v) = 0` for all `‖w‖ ≤ 1` and `v : Euc 2`
  -- (since `R4(s31cNegOrthoS1, w') = 1` on `closedBall 0 1`, continuous `fderiv` vanishes on dense `ball 0 1`).
  have hR4_w_zero : ∀ w : Euc 2, ‖w‖ ≤ 1 → ∀ v : Euc 2,
      fderiv ℝ R4 (euc2ProdToEuc4 (s31cNegOrthoS1.1, w)) (euc2ProdToEuc4 (0, v)) = 0 := by
    have hvan_ball : ∀ w' : Euc 2, ‖w'‖ < 1 → ∀ v : Euc 2,
        fderiv ℝ R4 (euc2ProdToEuc4 (s31cNegOrthoS1.1, w')) (euc2ProdToEuc4 (0, v)) = 0 := fun w' hw' v => by
      have hw'_in : euc2ProdToEuc4 (s31cNegOrthoS1.1, w') ∈ U_pull :=
        hK0_sub_Upull ⟨⟨w', mem_closedBall_zero_iff.mpr hw'.le⟩, trivial, rfl⟩
      have hev : (fun x : Euc 2 => R4 (euc2ProdToEuc4 (s31cNegOrthoS1.1, x))) =ᶠ[𝓝 w'] fun _ => (1 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hw')] with x hx
        have hx1 : ‖x‖ ≤ 1 := (mem_ball_zero_iff.mp hx).le
        simpa [R, ιMap] using hR0_eq1 x hx1
      have hcomp := ((hR4_cd.contDiffAt (hUpull_open.mem_nhds hw'_in)).differentiableAt (by simp)).hasFDerivAt.comp
        w' (euc2ProdToEuc4CLM.hasFDerivAt.comp w' ((hasFDerivAt_const _ w').prodMk (hasFDerivAt_id w')))
      have h0 := hcomp.fderiv
      change fderiv ℝ (fun x : Euc 2 => R4 (euc2ProdToEuc4 (s31cNegOrthoS1.1, x))) w' = _ at h0
      rw [hev.fderiv_eq, fderiv_const_apply] at h0
      have := congrArg (fun A : Euc 2 →L[ℝ] ℝ => A v) h0.symm
      simpa [euc2ProdToEuc4CLM] using this
    intro w hw v
    have hcont_fd : ContinuousOn (fun w' : Euc 2 =>
        fderiv ℝ R4 (euc2ProdToEuc4 (s31cNegOrthoS1.1, w')) (euc2ProdToEuc4 (0, v)))
        (Metric.closedBall (0 : Euc 2) 1) := by
      have hfd_c : ContinuousOn (fderiv ℝ R4) U_pull := hR4_cd.continuousOn_fderiv_of_isOpen hUpull_open (by simp)
      have heval : Continuous (fun A : Euc4 →L[ℝ] ℝ => A (euc2ProdToEuc4 (0, v))) :=
        ContinuousLinearMap.apply ℝ ℝ (euc2ProdToEuc4 (0, v)) |>.continuous
      exact heval.comp_continuousOn (hfd_c.comp
        (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        (fun w' hw' => hK0_sub_Upull ⟨⟨w', hw'⟩, trivial, rfl⟩))
    have hseq : Filter.Tendsto (fun n : ℕ => ((1 : ℝ) - 1 / (n + 2 : ℝ)) • w) Filter.atTop (𝓝 w) := by
      have hdiv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) := by
        have heq : (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) =
            (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) ∘ (fun n : ℕ => n + 1) := by
          funext n; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
        rw [heq]
        exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n + 2 : ℝ)) Filter.atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hdiv
      simpa using h1.smul_const w
    have hval_tend : Filter.Tendsto (fun n : ℕ =>
        fderiv ℝ R4 (euc2ProdToEuc4 (s31cNegOrthoS1.1, ((1 : ℝ) - 1 / (n + 2 : ℝ)) • w))
          (euc2ProdToEuc4 (0, v))) Filter.atTop
        (𝓝 (fderiv ℝ R4 (euc2ProdToEuc4 (s31cNegOrthoS1.1, w)) (euc2ProdToEuc4 (0, v)))) :=
      (hcont_fd.continuousWithinAt (mem_closedBall_zero_iff.mpr hw)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
          (Filter.Eventually.of_forall fun n => by
            have hinv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
            have hinv_le1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith)]
            nlinarith [norm_nonneg w]))
    have hval_zero : ∀ n : ℕ,
        fderiv ℝ R4 (euc2ProdToEuc4 (s31cNegOrthoS1.1, ((1 : ℝ) - 1 / (n + 2 : ℝ)) • w))
          (euc2ProdToEuc4 (0, v)) = 0 := fun n => hvan_ball _ (by
      have hinv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hinv_le1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [norm_nonneg w]) v
    exact tendsto_nhds_unique (hval_tend.congr hval_zero) tendsto_const_nhds
  -- Prove `∂_s R(0, w) > 0` for every `w ∈ closedBall 0 1` via 4D immersion rank!
  have hRs_pos : ∀ w : Euc 2, ‖w‖ ≤ 1 → 0 < deriv (fun s => R (s, w)) 0 := fun w hw => by
    have hz0_in : ιMap (0, w) ∈ U_pull := hbox_in_Upull 0 ⟨by linarith [hrbox0], hrbox0.le⟩ w
      (mem_closedBall_zero_iff.mpr (by linarith [hrbox0]))
    have hR0_ge : 0 ≤ deriv (fun s => R (s, w)) 0 := by
      have hdiff : HasDerivAt (fun s => R (s, w)) (deriv (fun s => R (s, w)) 0) 0 :=
        ((hR_cd_at (0, w) hz0_in).comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp) |>.hasDerivAt
      by_contra hlt; push Not at hlt
      have hslope := hdiff.tendsto_slope_zero_right
      have hev := (tendsto_order.mp hslope).2 0 hlt
      rw [eventually_nhdsWithin_iff] at hev
      obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp hev
      let s1 : ℝ := min (δ / 2) r_box
      have hs1_pos : 0 < s1 := lt_min (half_pos hδ0) hrbox0
      have hneg : s1⁻¹ * (R (s1, w) - R (0, w)) < 0 := by
        have h1 := hδ (y := s1) (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hs1_pos]
          exact (min_le_left _ _).trans_lt (half_lt_self hδ0)) hs1_pos
        simpa [smul_eq_mul] using h1
      have hpos : 0 < R (s1, w) - R (0, w) := by
        rw [hR0_eq1 w hw]; linarith [hR_gt1_pos s1 ⟨hs1_pos, min_le_right _ _⟩ w hw]
      have : 0 < s1⁻¹ * (R (s1, w) - R (0, w)) := mul_pos (inv_pos.mpr hs1_pos) hpos
      linarith
    refine lt_of_le_of_ne hR0_ge (Ne.symm fun hzero => ?_)
    let z0 : Euc4 := ιMap (0, w)
    let L : Euc4 →L[ℝ] ℝ := fderiv ℝ R4 z0
    have hR4_diff : DifferentiableAt ℝ R4 z0 :=
      (hR4_cd.contDiffAt (hUpull_open.mem_nhds hz0_in)).differentiableAt (by simp)
    have hL_rad : L (euc2ProdToEuc4 (-s31cNegOrthoS1.1, 0)) = 0 := by
      have hι0 : HasDerivAt (fun s : ℝ => ιMap (s, w)) (euc2ProdToEuc4 (-s31cNegOrthoS1.1, 0)) 0 := by
        have h1 : HasDerivAt (fun s : ℝ => (1 - s) • s31cNegOrthoS1.1) (-s31cNegOrthoS1.1) 0 := by
          have := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).smul_const s31cNegOrthoS1.1
          simpa using this
        exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h1.prodMk (hasDerivAt_const (0 : ℝ) w))
      have hcomp := (hR4_diff.hasFDerivAt.comp_hasDerivAt 0 hι0).deriv
      change deriv (fun s => R (s, w)) 0 = L (euc2ProdToEuc4 (-s31cNegOrthoS1.1, 0)) at hcomp
      linarith
    have hL_w : ∀ v : Euc 2, L (euc2ProdToEuc4 (0, v)) = 0 := fun v => by
      have hz0_eq : z0 = euc2ProdToEuc4 (s31cNegOrthoS1.1, w) := by simp [z0, ιMap]
      dsimp only [L]; rw [hz0_eq]; exact hR4_w_zero w hw v
    have hL_tan : L (euc2ProdToEuc4 (WithLp.toLp 2 ![(1 : ℝ), 0], 0)) = 0 := by
      let γ : ℝ → Euc4 := fun θ => euc2ProdToEuc4 (rotAngle2D θ s31cNegOrthoS1.1, w)
      have hγ_cd : ContDiff ℝ ∞ γ := by
        have hrot : ContDiff ℝ ∞ (fun θ : ℝ => rotAngle2D θ s31cNegOrthoS1.1) := by
          refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
          fin_cases k
          · exact (Real.contDiff_cos.mul contDiff_const).sub (Real.contDiff_sin.mul contDiff_const)
          · exact (Real.contDiff_sin.mul contDiff_const).add (Real.contDiff_cos.mul contDiff_const)
        exact euc2ProdToEuc4CLM.contDiff.comp (hrot.prodMk contDiff_const)
      have hγ0 : γ 0 = z0 := by simp [γ, z0, ιMap, rotAngle2D_zero]
      have hγ_d0 : HasDerivAt γ (euc2ProdToEuc4 (WithLp.toLp 2 ![(1 : ℝ), 0], 0)) 0 := by
        have h1 : HasDerivAt (fun θ : ℝ => rotAngle2D θ s31cNegOrthoS1.1) (WithLp.toLp 2 ![(1 : ℝ), 0]) 0 := by
          have hpi : HasDerivAt (fun θ : ℝ => fun k : Fin 2 => (rotAngle2D θ s31cNegOrthoS1.1) k)
              (fun k : Fin 2 => (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) k) 0 := by
            refine hasDerivAt_pi.mpr fun k => ?_
            fin_cases k
            · have h : HasDerivAt (fun θ : ℝ => Real.sin θ) 1 0 := by
                convert Real.hasDerivAt_sin (0 : ℝ) using 1
                norm_num
              simpa [rotAngle2D, s31cNegOrthoS1] using h
            · have h : HasDerivAt (fun θ : ℝ => -Real.cos θ) 0 0 := by
                convert (Real.hasDerivAt_cos (0 : ℝ)).neg using 1
                norm_num
              simpa [rotAngle2D, s31cNegOrthoS1] using h
          exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpi
        exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h1.prodMk (hasDerivAt_const (0 : ℝ) w))
      have hR_γ_ev : (fun θ => R4 (γ θ)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : ℝ) := by
        filter_upwards [(hUpull_open.preimage hγ_cd.continuous).mem_nhds
          (by change γ 0 ∈ U_pull; rw [hγ0]; exact hz0_in)] with θ _hθ
        let uθ : BoundaryS1 := ⟨rotAngle2D θ s31cNegOrthoS1.1, by
          rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
        let p_att : attachingRegion := ⟨(⟨uθ.1, sphere_subset_closedBall uθ.2⟩, ⟨w, mem_closedBall_zero_iff.mpr hw⟩), uθ.2⟩
        have hgb := G.agrees_b p_att
        rw [hBasis_eq p_att] at hgb
        have hγ_eq : γ θ = handleToEuc4 p_att.1 := rfl
        dsimp only [R4, Ψ_raw]; rw [hγ_eq, hgb]
        have ha0 : |(1 / 8 : ℝ) * w 0| ≤ 1 / 8 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
          have := Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le w 0).trans hw; linarith
        have hcos_gt : (1 / 2 : ℝ) < Real.cos ((1 / 8 : ℝ) * w 0) := by
          have hc := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * w 0)
          have ha2 : ((1 / 8 : ℝ) * w 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
            rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * w 0)]
          linarith
        let uAnti : BoundaryS1 := ⟨-(r2bUnitCircle ((1 / 8 : ℝ) * w 0) : Euc 2), by
          rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
        have hAnti_dist : (1 / 16 : ℝ) ≤ ‖(uAnti.1 : Euc 2) - torusBaseE0‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [uAnti, r2bUnitCircle, rotAngle2D, torusBaseE0, PiLp.sub_apply, PiLp.neg_apply, WithLp.ofLp_toLp,
            Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, mul_one, mul_zero, sub_zero, add_zero]
          nlinarith [sq_nonneg (-Real.sin ((1 / 8 : ℝ) * w 0))]
        have huc_b : ∀ a : ℝ, -4 < (r2bUnitCircle a : Euc 2) 0 ∧ -4 < (r2bUnitCircle a : Euc 2) 1 ∧
            -4 < (-(r2bUnitCircle a : Euc 2)) 0 ∧ -4 < (-(r2bUnitCircle a : Euc 2)) 1 := fun a => by
          have hc := abs_le.mp (Real.abs_cos_le_one a); have hs := abs_le.mp (Real.abs_sin_le_one a)
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [r2bUnitCircle, rotAngle2D, torusBaseE0] <;> linarith
        cases isB
        · have htb_eq : torusBasisAMap p_att =
              torusThickMap uθ.1 uAnti.1 (r2bUnitCircle ((1 / 8 : ℝ) * w 1) : Euc 2) := by
            simp [torusBasisAMap, p_att, uAnti, s31c_rotAngle2D_base_eq, s31c_rotAngle2D_anti_eq]
          have htb_mpt : torusBasisAMap p_att ∈ modelPuncturedTorus4D := by
            rw [htb_eq]
            refine ⟨((uθ, uAnti), ⟨(r2bUnitCircle ((1 / 8 : ℝ) * w 1) : Euc 2),
              mem_closedBall_zero_iff.mpr (norm_eq_one_of_boundaryS1 _).le⟩), ⟨?_, trivial⟩, rfl⟩
            change (1 / 16 : ℝ) ≤ ‖uθ.1 - torusBaseE0‖ ^ 2 + ‖uAnti.1 - torusBaseE0‖ ^ 2
            nlinarith [sq_nonneg ‖uθ.1 - torusBaseE0‖]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hTinv_left _ (Metric.self_subset_thickening hrtor0 _ htb_mpt), htb_eq,
            (r2bTorusUnpack_torusThickMap (θ := uθ) (φ := uAnti) (huc_b _).1 (huc_b _).2.1).2.1,
            norm_eq_one_of_boundaryS1]; norm_num
        · have htb_eq : torusBasisBMap p_att =
              torusThickMap uAnti.1 uθ.1 (-(r2bUnitCircle ((1 / 8 : ℝ) * w 1) : Euc 2)) := by
            simp [torusBasisBMap, p_att, uAnti, s31c_rotAngle2D_base_eq, s31c_rotAngle2D_anti_eq]
          have htb_mpt : torusBasisBMap p_att ∈ modelPuncturedTorus4D := by
            rw [htb_eq]
            refine ⟨((uAnti, uθ), ⟨-(r2bUnitCircle ((1 / 8 : ℝ) * w 1) : Euc 2),
              mem_closedBall_zero_iff.mpr (by rw [norm_neg, norm_eq_one_of_boundaryS1])⟩), ⟨?_, trivial⟩, rfl⟩
            change (1 / 16 : ℝ) ≤ ‖uAnti.1 - torusBaseE0‖ ^ 2 + ‖uθ.1 - torusBaseE0‖ ^ 2
            nlinarith [sq_nonneg ‖uθ.1 - torusBaseE0‖]
          simp only [↓reduceIte]
          rw [hTinv_left _ (Metric.self_subset_thickening hrtor0 _ htb_mpt), htb_eq,
            (r2bTorusUnpack_torusThickMap (θ := uAnti) (φ := uθ) (huc_b _).2.2.1 (huc_b _).2.2.2).2.1,
            norm_neg, norm_eq_one_of_boundaryS1]; norm_num
      have hR4_d' : HasFDerivAt R4 (fderiv ℝ R4 z0) (γ 0) := hγ0.symm ▸ hR4_diff.hasFDerivAt
      have hcomp := (hR4_d'.comp_hasDerivAt (0 : ℝ) hγ_d0).deriv
      change deriv (fun θ => R4 (γ θ)) 0 = _ at hcomp
      rw [hR_γ_ev.deriv_eq, deriv_const] at hcomp
      exact hcomp.symm
    have hL_zero : L = 0 := by
      ext x
      have hdecomp : x = (x 0) • euc2ProdToEuc4 (WithLp.toLp 2 ![(1 : ℝ), 0], 0) +
          (x 1) • euc2ProdToEuc4 (-s31cNegOrthoS1.1, 0) +
          euc2ProdToEuc4 (0, (euc4ToEuc2Prod x).2) := by
        ext k; fin_cases k <;> simp [euc2ProdToEuc4, euc4ToEuc2Prod, s31cNegOrthoS1]
      rw [hdecomp, map_add, map_add, map_smul, map_smul, hL_tan, hL_rad, hL_w]
      simp
    let q0 : Euc4 := Ψ_raw z0
    have hq0_good := hz0_in.2.2
    let θ0 : Euc 2 := r2bTorusUnpackTheta q0
    let φ0 : Euc 2 := r2bTorusUnpackPhi q0
    let v0 : Euc 2 := r2bTorusUnpackV q0
    have hv0_norm : ‖v0‖ = 1 := by
      have : ‖v0‖ ^ 2 = 1 := by simpa [R, R4, z0, q0, v0] using hR0_eq1 w hw
      nlinarith [norm_nonneg v0]
    have hθ0_norm : ‖θ0‖ = 1 := by
      dsimp only [θ0, r2bTorusUnpackTheta]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq0_good.2.1.1)]
    have hφ0_norm : ‖φ0‖ = 1 := by
      dsimp only [φ0, r2bTorusUnpackPhi]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq0_good.2.1.2)]
    let curve_q : ℝ → Euc4 := fun t => torusThickMap θ0 φ0 ((1 + t) • v0)
    have hcq0 : curve_q 0 = q0 := by
      dsimp only [curve_q]; rw [add_zero, one_smul]; exact r2bTorusUnpack_reconstruct hq0_good.2.1
    have hcq_cd : ContDiff ℝ ∞ curve_q :=
      (contDiff_torusThickMap_v θ0 φ0).comp ((contDiff_const.add contDiff_id).smul contDiff_const)
    let Φ_nsq : Euc4 → ℝ := fun q => ‖r2bTorusUnpackV q‖ ^ 2
    have hΦ_cd : ContDiffAt ℝ ∞ Φ_nsq q0 := by
      have hV := contDiffOn_r2bTorusUnpackV.contDiffAt (r2bTorusUnpackDom_isOpen.mem_nhds hq0_good.2.1)
      have hEq : Φ_nsq = fun q => inner ℝ (r2bTorusUnpackV q) (r2bTorusUnpackV q) := by
        funext q; exact (real_inner_self_eq_norm_sq _).symm
      rw [hEq]; exact hV.inner ℝ hV
    have hΦ_curve_ev : (fun t => Φ_nsq (curve_q t)) =ᶠ[𝓝 (0 : ℝ)] fun t => (1 + t) ^ 2 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
      have ht_abs : |t| < 1 / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have h1t_pos : 0 < 1 + t := by linarith [(abs_lt.mp ht_abs).1]
      have hv_lt : ∀ i : Fin 2, -4 < ((1 + t) • v0) i := fun i => by
        have hi : |v0 i| ≤ 1 := by simpa [Real.norm_eq_abs, hv0_norm] using PiLp.norm_apply_le v0 i
        have := abs_le.mp hi
        change -4 < (1 + t) * v0 i; nlinarith [(abs_lt.mp ht_abs).1, (abs_lt.mp ht_abs).2]
      have hu := r2bTorusUnpack_torusThickMap (θ := ⟨θ0, mem_sphere_zero_iff_norm.mpr hθ0_norm⟩)
        (φ := ⟨φ0, mem_sphere_zero_iff_norm.mpr hφ0_norm⟩) (hv_lt 0) (hv_lt 1)
      dsimp only [Φ_nsq, curve_q]
      rw [hu.2.1, norm_smul, Real.norm_of_nonneg h1t_pos.le, hv0_norm, mul_one]
    have hderiv_2 : deriv (fun t => Φ_nsq (curve_q t)) 0 = 2 := by
      rw [hΦ_curve_ev.deriv_eq]
      have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ => (1 + t) ^ 2) (2 * (1 + (0 : ℝ)) ^ (2 - 1) * 1) 0 := h1.pow 2
      rw [h2.deriv]; norm_num
    have hchain1 : deriv (fun t => Φ_nsq (curve_q t)) 0 =
        fderiv ℝ Φ_nsq q0 (deriv curve_q 0) := by
      have hΦ_d' : HasFDerivAt Φ_nsq (fderiv ℝ Φ_nsq q0) (curve_q 0) :=
        hcq0.symm ▸ (hΦ_cd.differentiableAt (by simp)).hasFDerivAt
      exact (hΦ_d'.comp_hasDerivAt (0 : ℝ) (hcq_cd.differentiable (by simp) (0 : ℝ)).hasDerivAt).deriv
    obtain ⟨v_pre, hv_pre⟩ := (hΨraw_bij z0 hz0_in).2 (deriv curve_q 0)
    have hchain2 : L v_pre = fderiv ℝ Φ_nsq q0 (fderiv ℝ Ψ_raw z0 v_pre) := by
      have h := ((hΦ_cd.differentiableAt (by simp)).hasFDerivAt.comp z0
        ((hΨraw_cd.contDiffAt (hUpull_open.mem_nhds hz0_in)).differentiableAt (by simp)).hasFDerivAt).fderiv
      change fderiv ℝ (Φ_nsq ∘ Ψ_raw) z0 v_pre = _
      rw [h]; rfl
    rw [hL_zero, ContinuousLinearMap.zero_apply, hv_pre, ← hchain1, hderiv_2] at hchain2
    norm_num at hchain2
  -- Step 6: Smooth angle unpack coordinates `(α_q, x_q, y_q)` on `{q | GoodUnpack q}` + uniform `C²` Taylor bounds!
  have hTor_dist : ∀ (θ₁ φ₁ θ₂ φ₂ : BoundaryS1) (v₁ v₂ : Euc 2),
      dist (torusThickMap θ₁.1 φ₁.1 v₁) (torusThickMap θ₂.1 φ₂.1 v₂) ≤
        (1 / 4 : ℝ) * (|v₁ 0 - v₂ 0| + |v₁ 1 - v₂ 1|) +
        (1 + (1 / 4 : ℝ) * |v₂ 0|) * ‖θ₁.1 - θ₂.1‖ +
        (1 + (1 / 4 : ℝ) * |v₂ 1|) * ‖φ₁.1 - φ₂.1‖ := fun θ₁ φ₁ θ₂ φ₂ v₁ v₂ => by
    let d1 : Euc 2 := (1 + (1 / 4 : ℝ) * v₁ 0) • θ₁.1 - (1 + (1 / 4 : ℝ) * v₂ 0) • θ₂.1
    let d2 : Euc 2 := (1 + (1 / 4 : ℝ) * v₁ 1) • φ₁.1 - (1 + (1 / 4 : ℝ) * v₂ 1) • φ₂.1
    have hsub : torusThickMap θ₁.1 φ₁.1 v₁ - torusThickMap θ₂.1 φ₂.1 v₂ = euc2ProdToEuc4 (d1, d2) := by
      ext k; fin_cases k <;> simp [torusThickMap, euc2ProdToEuc4, d1, d2]
    have hnorm_le : ‖euc2ProdToEuc4 (d1, d2)‖ ≤ ‖d1‖ + ‖d2‖ := by
      have hsq : ‖euc2ProdToEuc4 (d1, d2)‖ ^ 2 = ‖d1‖ ^ 2 + ‖d2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
      nlinarith [norm_nonneg (euc2ProdToEuc4 (d1, d2)), norm_nonneg d1, norm_nonneg d2]
    have hd1 : ‖d1‖ ≤ (1 / 4 : ℝ) * |v₁ 0 - v₂ 0| + (1 + (1 / 4 : ℝ) * |v₂ 0|) * ‖θ₁.1 - θ₂.1‖ := by
      have hde : d1 = ((1 / 4 : ℝ) * (v₁ 0 - v₂ 0)) • θ₁.1 + (1 + (1 / 4 : ℝ) * v₂ 0) • (θ₁.1 - θ₂.1) := by
        ext i; simp [d1]; ring
      rw [hde]
      calc ‖((1 / 4 : ℝ) * (v₁ 0 - v₂ 0)) • θ₁.1 + (1 + (1 / 4 : ℝ) * v₂ 0) • (θ₁.1 - θ₂.1)‖
          ≤ ‖((1 / 4 : ℝ) * (v₁ 0 - v₂ 0)) • θ₁.1‖ + ‖(1 + (1 / 4 : ℝ) * v₂ 0) • (θ₁.1 - θ₂.1)‖ := norm_add_le _ _
        _ = (1 / 4 : ℝ) * |v₁ 0 - v₂ 0| + |1 + (1 / 4 : ℝ) * v₂ 0| * ‖θ₁.1 - θ₂.1‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), norm_eq_one_of_boundaryS1, mul_one]
        _ ≤ (1 / 4 : ℝ) * |v₁ 0 - v₂ 0| + (1 + (1 / 4 : ℝ) * |v₂ 0|) * ‖θ₁.1 - θ₂.1‖ := by
          have habs : |1 + (1 / 4 : ℝ) * v₂ 0| ≤ 1 + (1 / 4 : ℝ) * |v₂ 0| :=
            (abs_add_le _ _).trans (by rw [abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)])
          nlinarith [norm_nonneg (θ₁.1 - θ₂.1)]
    have hd2 : ‖d2‖ ≤ (1 / 4 : ℝ) * |v₁ 1 - v₂ 1| + (1 + (1 / 4 : ℝ) * |v₂ 1|) * ‖φ₁.1 - φ₂.1‖ := by
      have hde : d2 = ((1 / 4 : ℝ) * (v₁ 1 - v₂ 1)) • φ₁.1 + (1 + (1 / 4 : ℝ) * v₂ 1) • (φ₁.1 - φ₂.1) := by
        ext i; simp [d2]; ring
      rw [hde]
      calc ‖((1 / 4 : ℝ) * (v₁ 1 - v₂ 1)) • φ₁.1 + (1 + (1 / 4 : ℝ) * v₂ 1) • (φ₁.1 - φ₂.1)‖
          ≤ ‖((1 / 4 : ℝ) * (v₁ 1 - v₂ 1)) • φ₁.1‖ + ‖(1 + (1 / 4 : ℝ) * v₂ 1) • (φ₁.1 - φ₂.1)‖ := norm_add_le _ _
        _ = (1 / 4 : ℝ) * |v₁ 1 - v₂ 1| + |1 + (1 / 4 : ℝ) * v₂ 1| * ‖φ₁.1 - φ₂.1‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), norm_eq_one_of_boundaryS1, mul_one]
        _ ≤ (1 / 4 : ℝ) * |v₁ 1 - v₂ 1| + (1 + (1 / 4 : ℝ) * |v₂ 1|) * ‖φ₁.1 - φ₂.1‖ := by
          have habs : |1 + (1 / 4 : ℝ) * v₂ 1| ≤ 1 + (1 / 4 : ℝ) * |v₂ 1| :=
            (abs_add_le _ _).trans (by rw [abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)])
          nlinarith [norm_nonneg (φ₁.1 - φ₂.1)]
    rw [dist_eq_norm, hsub]; linarith
  have hRot_dist : ∀ α : ℝ, ‖rotAngle2D α s31cNegOrthoS1.1 - s31cNegOrthoS1.1‖ ≤ |α| := fun α => by
    have hsq : ‖rotAngle2D α s31cNegOrthoS1.1 - s31cNegOrthoS1.1‖ ^ 2 ≤ α ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [rotAngle2D, s31cNegOrthoS1, PiLp.sub_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, mul_zero, zero_sub, zero_add, mul_one, sub_zero]
      have hcs := Real.cos_sq_add_sin_sq α
      have hcos := Real.one_sub_sq_div_two_le_cos (x := α)
      nlinarith
    rw [← sq_abs α] at hsq
    nlinarith [norm_nonneg (rotAngle2D α s31cNegOrthoS1.1 - s31cNegOrthoS1.1), abs_nonneg α]
  have hTor_cyl_mem : ∀ (δ : ℝ) (α y r : ℝ) (w : BoundaryS1),
      1 ≤ r → (1 / 2 : ℝ) * (r - 1) + (5 / 4 : ℝ) * |α| < δ →
      (if isB then
        torusThickMap (-(r2bUnitCircle y : Euc 2)) (rotAngle2D α s31cNegOrthoS1.1) (r • (-(w.1 : Euc 2)))
      else
        torusThickMap (rotAngle2D α s31cNegOrthoS1.1) (-(r2bUnitCircle y : Euc 2)) (r • w.1)) ∈
        Metric.thickening δ K_cyl_dom := fun δ α y r w hr hlt => by
    let uY : BoundaryS1 := ⟨-(r2bUnitCircle y : Euc 2), by
      rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
    let uA : BoundaryS1 := ⟨rotAngle2D α s31cNegOrthoS1.1, by
      rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
    have hw_abs : |(w.1 : Euc 2) 0| ≤ 1 ∧ |(w.1 : Euc 2) 1| ≤ 1 :=
      ⟨by simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1] using PiLp.norm_apply_le w.1 0,
       by simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1] using PiLp.norm_apply_le w.1 1⟩
    cases isB
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine Metric.mem_thickening_iff.mpr
        ⟨torusThickMap s31cNegOrthoS1.1 uY.1 w.1,
         ⟨(uY, ⟨w.1, sphere_subset_closedBall w.2⟩), trivial, rfl⟩, ?_⟩
      have hd := hTor_dist uA uY s31cNegOrthoS1 uY (r • w.1) w.1
      rw [sub_self, norm_zero, mul_zero, add_zero] at hd
      have hv0 : |(r • w.1) 0 - w.1 0| = (r - 1) * |w.1 0| := by
        change |r * w.1 0 - w.1 0| = _; rw [show r * w.1 0 - w.1 0 = (r - 1) * w.1 0 by ring,
          abs_mul, abs_of_nonneg (by linarith)]
      have hv1 : |(r • w.1) 1 - w.1 1| = (r - 1) * |w.1 1| := by
        change |r * w.1 1 - w.1 1| = _; rw [show r * w.1 1 - w.1 1 = (r - 1) * w.1 1 by ring,
          abs_mul, abs_of_nonneg (by linarith)]
      rw [hv0, hv1] at hd
      have hrot := hRot_dist α
      have h1 : (1 + (1 / 4 : ℝ) * |w.1 0|) * ‖uA.1 - s31cNegOrthoS1.1‖ ≤ (5 / 4 : ℝ) * |α| := by
        have : 1 + (1 / 4 : ℝ) * |w.1 0| ≤ 5 / 4 := by linarith [hw_abs.1]
        nlinarith [norm_nonneg (uA.1 - s31cNegOrthoS1.1), abs_nonneg α]
      nlinarith [hw_abs.1, hw_abs.2]
    · simp only [↓reduceIte]
      refine Metric.mem_thickening_iff.mpr
        ⟨torusThickMap uY.1 s31cNegOrthoS1.1 (-w.1),
         ⟨(uY, ⟨-w.1, mem_closedBall_zero_iff.mpr (by rw [norm_neg, norm_eq_one_of_boundaryS1])⟩), trivial, rfl⟩, ?_⟩
      have hd := hTor_dist uY uA uY s31cNegOrthoS1 (r • (-w.1)) (-w.1)
      rw [sub_self, norm_zero, mul_zero, add_zero] at hd
      have hv0 : |(r • (-w.1)) 0 - (-w.1) 0| = (r - 1) * |w.1 0| := by
        change |r * (-w.1 0) - (-w.1 0)| = _
        rw [show r * (-w.1 0) - (-w.1 0) = -((r - 1) * w.1 0) by ring, abs_neg,
          abs_mul, abs_of_nonneg (by linarith)]
      have hv1 : |(r • (-w.1)) 1 - (-w.1) 1| = (r - 1) * |w.1 1| := by
        change |r * (-w.1 1) - (-w.1 1)| = _
        rw [show r * (-w.1 1) - (-w.1 1) = -((r - 1) * w.1 1) by ring, abs_neg,
          abs_mul, abs_of_nonneg (by linarith)]
      rw [hv0, hv1] at hd
      have hrot := hRot_dist α
      have hnw1 : |(-w.1) 1| = |w.1 1| := by simp [abs_neg]
      rw [hnw1] at hd
      have h1 : (1 + (1 / 4 : ℝ) * |w.1 1|) * ‖uA.1 - s31cNegOrthoS1.1‖ ≤ (5 / 4 : ℝ) * |α| := by
        have : 1 + (1 / 4 : ℝ) * |w.1 1| ≤ 5 / 4 := by linarith [hw_abs.2]
        nlinarith [norm_nonneg (uA.1 - s31cNegOrthoS1.1), abs_nonneg α]
      nlinarith [hw_abs.1, hw_abs.2]
  -- Smooth unpack coordinate maps `α_q, x_q, y_q, π_xy_q` on `{q | GoodUnpack q}`:
  let α_q : Euc4 → ℝ := fun q =>
    if isB then Real.arcsin ((r2bTorusUnpackPhi q) 0) else Real.arcsin ((r2bTorusUnpackTheta q) 0)
  let x_q : Euc4 → ℝ := fun q =>
    if isB then Real.arcsin (-((r2bTorusUnpackV q) 1) / ‖r2bTorusUnpackV q‖)
    else Real.arcsin ((r2bTorusUnpackV q) 1 / ‖r2bTorusUnpackV q‖)
  let y_q : Euc4 → ℝ := fun q =>
    if isB then Real.arcsin (-((r2bTorusUnpackTheta q) 1)) else Real.arcsin (-((r2bTorusUnpackPhi q) 1))
  let π_xy_q : Euc4 → Euc 2 := fun q => WithLp.toLp 2 ![x_q q, y_q q]
  have hΘ_cd : ContDiffOn ℝ ∞ r2bTorusUnpackTheta r2bTorusUnpackDom := fun q hq =>
    (((euc4FstCLM.contDiff.contDiffAt.norm ℝ hq.1).inv (norm_ne_zero_iff.mpr hq.1)).smul
      euc4FstCLM.contDiff.contDiffAt).contDiffWithinAt
  have hΦ_cd : ContDiffOn ℝ ∞ r2bTorusUnpackPhi r2bTorusUnpackDom := fun q hq =>
    (((euc4SndCLM.contDiff.contDiffAt.norm ℝ hq.2).inv (norm_ne_zero_iff.mpr hq.2)).smul
      euc4SndCLM.contDiff.contDiffAt).contDiffWithinAt
  have hαq_cd : ContDiffOn ℝ ∞ α_q {q | GoodUnpack q} := fun q hq => by
    cases isB
    · simp only [α_q, Bool.false_eq_true, ↓reduceIte]
      have harg : ContDiffAt ℝ ∞ (fun z => (r2bTorusUnpackTheta z) 0) q :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp q
          (hΘ_cd.contDiffAt (r2bTorusUnpackDom_isOpen.mem_nhds hq.2.1))
      have hb := abs_lt.mp hq.2.2.2.2.2.2.2
      exact ((Real.contDiffAt_arcsin (n := ∞) (by linarith) (by linarith)).comp q harg).contDiffWithinAt
    · simp only [α_q, ↓reduceIte]
      have harg : ContDiffAt ℝ ∞ (fun z => (r2bTorusUnpackPhi z) 0) q :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp q
          (hΦ_cd.contDiffAt (r2bTorusUnpackDom_isOpen.mem_nhds hq.2.1))
      have hb := abs_lt.mp hq.2.2.2.2.2.2.2
      exact ((Real.contDiffAt_arcsin (n := ∞) (by linarith) (by linarith)).comp q harg).contDiffWithinAt
  have hxq_cd : ContDiffOn ℝ ∞ x_q {q | GoodUnpack q} := fun q hq => by
    have hv_pos : 0 < ‖r2bTorusUnpackV q‖ := by linarith [hq.2.2.2.2.1]
    have hv_ne : r2bTorusUnpackV q ≠ 0 := norm_pos_iff.mp hv_pos
    have hv_cd : ContDiffAt ℝ ∞ r2bTorusUnpackV q :=
      contDiffOn_r2bTorusUnpackV.contDiffAt (r2bTorusUnpackDom_isOpen.mem_nhds hq.2.1)
    have hrat_lt : |(r2bTorusUnpackV q) 1 / ‖r2bTorusUnpackV q‖| < 1 / 2 := by
      rw [abs_div, abs_norm, div_lt_iff₀ hv_pos]
      exact hq.2.2.2.2.2.1
    have hb := abs_lt.mp hrat_lt
    cases isB
    · simp only [x_q, Bool.false_eq_true, ↓reduceIte]
      have harg : ContDiffAt ℝ ∞ (fun z => (r2bTorusUnpackV z) 1 / ‖r2bTorusUnpackV z‖) q :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp q hv_cd).div
          (hv_cd.norm ℝ hv_ne) (norm_ne_zero_iff.mpr hv_ne)
      exact ((Real.contDiffAt_arcsin (n := ∞) (by linarith) (by linarith)).comp q harg).contDiffWithinAt
    · simp only [x_q, ↓reduceIte]
      have harg : ContDiffAt ℝ ∞ (fun z => -((r2bTorusUnpackV z) 1) / ‖r2bTorusUnpackV z‖) q :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp q hv_cd).neg).div
          (hv_cd.norm ℝ hv_ne) (norm_ne_zero_iff.mpr hv_ne)
      have hb' : |-(r2bTorusUnpackV q) 1 / ‖r2bTorusUnpackV q‖| < 1 / 2 := by rwa [neg_div, abs_neg]
      have hb2 := abs_lt.mp hb'
      exact ((Real.contDiffAt_arcsin (n := ∞) (by linarith) (by linarith)).comp q harg).contDiffWithinAt
  have hyq_cd : ContDiffOn ℝ ∞ y_q {q | GoodUnpack q} := fun q hq => by
    cases isB
    · simp only [y_q, Bool.false_eq_true, ↓reduceIte]
      have harg : ContDiffAt ℝ ∞ (fun z => -((r2bTorusUnpackPhi z) 1)) q :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp q
          (hΦ_cd.contDiffAt (r2bTorusUnpackDom_isOpen.mem_nhds hq.2.1))).neg
      have hb := abs_lt.mp hq.2.2.2.2.2.2.1
      exact ((Real.contDiffAt_arcsin (n := ∞) (by linarith) (by linarith)).comp q harg).contDiffWithinAt
    · simp only [y_q, ↓reduceIte]
      have harg : ContDiffAt ℝ ∞ (fun z => -((r2bTorusUnpackTheta z) 1)) q :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp q
          (hΘ_cd.contDiffAt (r2bTorusUnpackDom_isOpen.mem_nhds hq.2.1))).neg
      have hb := abs_lt.mp hq.2.2.2.2.2.2.1
      exact ((Real.contDiffAt_arcsin (n := ∞) (by linarith) (by linarith)).comp q harg).contDiffWithinAt
  have hπxy_q_cd : ContDiffOn ℝ ∞ π_xy_q {q | GoodUnpack q} :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => by
      fin_cases i <;> [exact hxq_cd; exact hyq_cd])
  -- Exact reconstruction on `GoodUnpack`:
  have hGood_reconstruct : ∀ q : Euc4, GoodUnpack q →
      q = if isB then
        torusThickMap (-(r2bUnitCircle (y_q q) : Euc 2)) (rotAngle2D (α_q q) s31cNegOrthoS1.1)
          (‖r2bTorusUnpackV q‖ • (-(r2bUnitCircle (x_q q) : Euc 2)))
      else
        torusThickMap (rotAngle2D (α_q q) s31cNegOrthoS1.1) (-(r2bUnitCircle (y_q q) : Euc 2))
          (‖r2bTorusUnpackV q‖ • (r2bUnitCircle (x_q q) : Euc 2)) := fun q hq => by
    have hθ_n : ‖r2bTorusUnpackTheta q‖ = 1 := by
      dsimp only [r2bTorusUnpackTheta]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq.2.1.1)]
    have hφ_n : ‖r2bTorusUnpackPhi q‖ = 1 := by
      dsimp only [r2bTorusUnpackPhi]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq.2.1.2)]
    have hv_pos : 0 < ‖r2bTorusUnpackV q‖ := by linarith [hq.2.2.2.2.1]
    let uV : Euc 2 := ‖r2bTorusUnpackV q‖⁻¹ • r2bTorusUnpackV q
    have huV_n : ‖uV‖ = 1 := by
      dsimp only [uV]; rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hv_pos).le, inv_mul_cancel₀ hv_pos.ne']
    conv_lhs => rw [← r2bTorusUnpack_reconstruct hq.2.1]
    cases isB
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hV0_pos : 0 < (r2bTorusUnpackV q) 0 := by rcases hq.2.2.1 with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact h; cases h]
      have hΘ_eq : rotAngle2D (α_q q) s31cNegOrthoS1.1 = r2bTorusUnpackTheta q := by
        simpa [α_q] using s31c_r2bUnitCircle_arcsin_ortho_eq hθ_n hq.2.2.2.1.1
      have hΦ_eq : -(r2bUnitCircle (y_q q) : Euc 2) = r2bTorusUnpackPhi q := by
        have h := s31c_r2bUnitCircle_arcsin_eq (u := -r2bTorusUnpackPhi q) (by rwa [norm_neg])
          (by change 0 < -(r2bTorusUnpackPhi q) 0; linarith [hq.2.2.2.1.2])
        have h' : (r2bUnitCircle (y_q q) : Euc 2) = -r2bTorusUnpackPhi q := by simpa [y_q] using h
        rw [h', neg_neg]
      have hV_eq : ‖r2bTorusUnpackV q‖ • (r2bUnitCircle (x_q q) : Euc 2) = r2bTorusUnpackV q := by
        have h := s31c_r2bUnitCircle_arcsin_eq (u := uV) huV_n
          (by change 0 < ‖r2bTorusUnpackV q‖⁻¹ * (r2bTorusUnpackV q) 0; exact mul_pos (inv_pos.mpr hv_pos) hV0_pos)
        have h1 : (r2bUnitCircle (x_q q) : Euc 2) = uV := by
          simpa [x_q, uV, div_eq_inv_mul] using h
        rw [h1]; dsimp only [uV]; rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
      rw [hΘ_eq, hΦ_eq, hV_eq]
    · simp only [↓reduceIte]
      have hV0_neg : (r2bTorusUnpackV q) 0 < 0 := by rcases hq.2.2.1 with ⟨_, h⟩ | ⟨h, _⟩ <;> [cases h; exact h]
      have hΦ_eq : rotAngle2D (α_q q) s31cNegOrthoS1.1 = r2bTorusUnpackPhi q := by
        simpa [α_q] using s31c_r2bUnitCircle_arcsin_ortho_eq hφ_n hq.2.2.2.1.1
      have hΘ_eq : -(r2bUnitCircle (y_q q) : Euc 2) = r2bTorusUnpackTheta q := by
        have h := s31c_r2bUnitCircle_arcsin_eq (u := -r2bTorusUnpackTheta q) (by rwa [norm_neg])
          (by change 0 < -(r2bTorusUnpackTheta q) 0; linarith [hq.2.2.2.1.2])
        have h' : (r2bUnitCircle (y_q q) : Euc 2) = -r2bTorusUnpackTheta q := by simpa [y_q] using h
        rw [h', neg_neg]
      have hV_eq : ‖r2bTorusUnpackV q‖ • (-(r2bUnitCircle (x_q q) : Euc 2)) = r2bTorusUnpackV q := by
        have h := s31c_r2bUnitCircle_arcsin_eq (u := -uV) (by rwa [norm_neg])
          (by change 0 < -(‖r2bTorusUnpackV q‖⁻¹ * (r2bTorusUnpackV q) 0)
              have : ‖r2bTorusUnpackV q‖⁻¹ * (r2bTorusUnpackV q) 0 < 0 := mul_neg_of_pos_of_neg (inv_pos.mpr hv_pos) hV0_neg
              linarith)
        have h1 : (r2bUnitCircle (x_q q) : Euc 2) = -uV := by
          have : (-uV) 1 = -((r2bTorusUnpackV q) 1) / ‖r2bTorusUnpackV q‖ := by
            change -(‖r2bTorusUnpackV q‖⁻¹ * (r2bTorusUnpackV q) 1) = _; ring
          simpa [x_q, this] using h
        rw [h1, neg_neg]; dsimp only [uV]; rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
      rw [hΘ_eq, hΦ_eq, hV_eq]
  -- Exact values of `(R4, π_xy_q, α_q)` on the seam `(rotAngle2D α s31cNegOrthoS1, w)` (`‖w‖ ≤ 1`):
  have hSeam_vals : ∀ (α : ℝ) (w : Euc 2), ‖w‖ ≤ 1 →
      R4 (euc2ProdToEuc4 (rotAngle2D α s31cNegOrthoS1.1, w)) = 1 ∧
      π_xy_q (Ψ_raw (euc2ProdToEuc4 (rotAngle2D α s31cNegOrthoS1.1, w))) =
        WithLp.toLp 2 ![(1 / 8 : ℝ) * w 1, (1 / 8 : ℝ) * w 0] ∧
      α_q (Ψ_raw (euc2ProdToEuc4 (s31cNegOrthoS1.1, w))) = 0 := fun α w hw => by
    let uθ : BoundaryS1 := ⟨rotAngle2D α s31cNegOrthoS1.1, by
      rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
    let p_att : attachingRegion := ⟨(⟨uθ.1, sphere_subset_closedBall uθ.2⟩, ⟨w, mem_closedBall_zero_iff.mpr hw⟩), uθ.2⟩
    have hgb := G.agrees_b p_att; rw [hBasis_eq p_att] at hgb
    have ha0 : |(1 / 8 : ℝ) * w 0| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      have := Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le w 0).trans hw; linarith
    have ha1 : |(1 / 8 : ℝ) * w 1| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      have := Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le w 1).trans hw; linarith
    have hcos_gt : (1 / 2 : ℝ) < Real.cos ((1 / 8 : ℝ) * w 0) := by
      have hc := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * w 0)
      have ha2 : ((1 / 8 : ℝ) * w 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * w 0)]
      linarith
    let uAnti : BoundaryS1 := ⟨-(r2bUnitCircle ((1 / 8 : ℝ) * w 0) : Euc 2), by
      rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
    have hAnti_dist : (1 / 16 : ℝ) ≤ ‖(uAnti.1 : Euc 2) - torusBaseE0‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [uAnti, r2bUnitCircle, rotAngle2D, torusBaseE0, PiLp.sub_apply, PiLp.neg_apply, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, mul_one, mul_zero, sub_zero, add_zero]
      nlinarith [sq_nonneg (-Real.sin ((1 / 8 : ℝ) * w 0))]
    have huc_b : ∀ a : ℝ, -4 < (r2bUnitCircle a : Euc 2) 0 ∧ -4 < (r2bUnitCircle a : Euc 2) 1 ∧
        -4 < (-(r2bUnitCircle a : Euc 2)) 0 ∧ -4 < (-(r2bUnitCircle a : Euc 2)) 1 := fun a => by
      have hc := abs_le.mp (Real.abs_cos_le_one a); have hs := abs_le.mp (Real.abs_sin_le_one a)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [r2bUnitCircle, rotAngle2D, torusBaseE0] <;> linarith
    have hpi2 : (1 / 8 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
    have hsin0 : Real.arcsin (Real.sin ((1 / 8 : ℝ) * w 0)) = (1 / 8 : ℝ) * w 0 :=
      Real.arcsin_sin (by linarith [(abs_le.mp ha0).1]) (by linarith [(abs_le.mp ha0).2])
    have hsin1 : Real.arcsin (Real.sin ((1 / 8 : ℝ) * w 1)) = (1 / 8 : ℝ) * w 1 :=
      Real.arcsin_sin (by linarith [(abs_le.mp ha1).1]) (by linarith [(abs_le.mp ha1).2])
    have hΨ_eq : ∀ α' : ℝ,
        Ψ_raw (euc2ProdToEuc4 (rotAngle2D α' s31cNegOrthoS1.1, w)) =
        if isB then torusThickMap uAnti.1 (rotAngle2D α' s31cNegOrthoS1.1) (-(r2bUnitCircle ((1 / 8 : ℝ) * w 1) : Euc 2))
        else torusThickMap (rotAngle2D α' s31cNegOrthoS1.1) uAnti.1 (r2bUnitCircle ((1 / 8 : ℝ) * w 1) : Euc 2) := fun α' => by
      let uα' : BoundaryS1 := ⟨rotAngle2D α' s31cNegOrthoS1.1, by
        rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
      let p' : attachingRegion := ⟨(⟨uα'.1, sphere_subset_closedBall uα'.2⟩, ⟨w, mem_closedBall_zero_iff.mpr hw⟩), uα'.2⟩
      have hgb' := G.agrees_b p'; rw [hBasis_eq p'] at hgb'
      change T_inv (G.baseMap (handleToEuc4 p'.1)) = _
      rw [hgb']
      cases isB
      · have htb_eq : torusBasisAMap p' =
            torusThickMap uα'.1 uAnti.1 (r2bUnitCircle ((1 / 8 : ℝ) * w 1) : Euc 2) := by
          simp [torusBasisAMap, p', uAnti, s31c_rotAngle2D_base_eq, s31c_rotAngle2D_anti_eq]
        have htb_mpt : torusBasisAMap p' ∈ modelPuncturedTorus4D := by
          rw [htb_eq]
          refine ⟨((uα', uAnti), ⟨(r2bUnitCircle ((1 / 8 : ℝ) * w 1) : Euc 2),
            mem_closedBall_zero_iff.mpr (norm_eq_one_of_boundaryS1 _).le⟩), ⟨?_, trivial⟩, rfl⟩
          change (1 / 16 : ℝ) ≤ ‖uα'.1 - torusBaseE0‖ ^ 2 + ‖uAnti.1 - torusBaseE0‖ ^ 2
          nlinarith [sq_nonneg ‖uα'.1 - torusBaseE0‖]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hTinv_left _ (Metric.self_subset_thickening hrtor0 _ htb_mpt), htb_eq]
      · have htb_eq : torusBasisBMap p' =
            torusThickMap uAnti.1 uα'.1 (-(r2bUnitCircle ((1 / 8 : ℝ) * w 1) : Euc 2)) := by
          simp [torusBasisBMap, p', uAnti, s31c_rotAngle2D_base_eq, s31c_rotAngle2D_anti_eq]
        have htb_mpt : torusBasisBMap p' ∈ modelPuncturedTorus4D := by
          rw [htb_eq]
          refine ⟨((uAnti, uα'), ⟨-(r2bUnitCircle ((1 / 8 : ℝ) * w 1) : Euc 2),
            mem_closedBall_zero_iff.mpr (by rw [norm_neg, norm_eq_one_of_boundaryS1])⟩), ⟨?_, trivial⟩, rfl⟩
          change (1 / 16 : ℝ) ≤ ‖uAnti.1 - torusBaseE0‖ ^ 2 + ‖uα'.1 - torusBaseE0‖ ^ 2
          nlinarith [sq_nonneg ‖uα'.1 - torusBaseE0‖]
        simp only [↓reduceIte]
        rw [hTinv_left _ (Metric.self_subset_thickening hrtor0 _ htb_mpt), htb_eq]
    have hΨ0 := hΨ_eq 0; rw [rotAngle2D_zero] at hΨ0
    have hrc1 : ∀ a : ℝ, (r2bUnitCircle a : Euc 2) 1 = Real.sin a := fun a => by
      simp [r2bUnitCircle, rotAngle2D, torusBaseE0]
    cases isB
    · have hu := r2bTorusUnpack_torusThickMap (θ := uθ) (φ := uAnti)
        (huc_b ((1 / 8 : ℝ) * w 1)).1 (huc_b ((1 / 8 : ℝ) * w 1)).2.1
      have hu0 := r2bTorusUnpack_torusThickMap (θ := s31cNegOrthoS1) (φ := uAnti)
        (huc_b ((1 / 8 : ℝ) * w 1)).1 (huc_b ((1 / 8 : ℝ) * w 1)).2.1
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [R4]; rw [hΨ_eq α]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hu.2.1, norm_eq_one_of_boundaryS1]; norm_num
      · dsimp only [π_xy_q, x_q, y_q]; rw [hΨ_eq α]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hu.2.1, hu.2.2.2, norm_eq_one_of_boundaryS1, div_one]
        ext k; fin_cases k
        · change Real.arcsin ((r2bUnitCircle ((1 / 8 : ℝ) * w 1) : Euc 2) 1) = _
          rw [hrc1]; exact hsin1
        · change Real.arcsin (-((uAnti : Euc 2) 1)) = _
          dsimp only [uAnti]; rw [PiLp.neg_apply, hrc1, neg_neg]; exact hsin0
      · dsimp only [α_q]; rw [hΨ0]; simp only [Bool.false_eq_true, ↓reduceIte, hu0.2.2.1]
        change Real.arcsin (0 : ℝ) = 0; simp
    · have hu := r2bTorusUnpack_torusThickMap (θ := uAnti) (φ := uθ)
        (huc_b ((1 / 8 : ℝ) * w 1)).2.2.1 (huc_b ((1 / 8 : ℝ) * w 1)).2.2.2
      have hu0 := r2bTorusUnpack_torusThickMap (θ := uAnti) (φ := s31cNegOrthoS1)
        (huc_b ((1 / 8 : ℝ) * w 1)).2.2.1 (huc_b ((1 / 8 : ℝ) * w 1)).2.2.2
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [R4]; rw [hΨ_eq α]; simp only [↓reduceIte]
        rw [hu.2.1, norm_neg, norm_eq_one_of_boundaryS1]; norm_num
      · dsimp only [π_xy_q, x_q, y_q]; rw [hΨ_eq α]; simp only [↓reduceIte]
        rw [hu.2.1, hu.2.2.1, norm_neg, norm_eq_one_of_boundaryS1, div_one]
        ext k; fin_cases k
        · change Real.arcsin (-((-(r2bUnitCircle ((1 / 8 : ℝ) * w 1) : Euc 2)) 1)) = _
          rw [PiLp.neg_apply, hrc1, neg_neg]; exact hsin1
        · change Real.arcsin (-((uAnti : Euc 2) 1)) = _
          dsimp only [uAnti]; rw [PiLp.neg_apply, hrc1, neg_neg]; exact hsin0
      · dsimp only [α_q]; rw [hΨ0]; simp only [↓reduceIte, hu0.2.2.2]
        change Real.arcsin (0 : ℝ) = 0; simp
  -- Polar pullback `ιPol ((s, α), w) = euc2ProdToEuc4 ((1 - s) • rotAngle2D α s31cNegOrthoS1, w)`:
  let ιPol : (ℝ × ℝ) × Euc 2 → Euc4 := fun p =>
    euc2ProdToEuc4 ((1 - p.1.1) • rotAngle2D p.1.2 s31cNegOrthoS1.1, p.2)
  have hιPol_cd : ContDiff ℝ ∞ ιPol := by
    have hrot : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × Euc 2 => rotAngle2D p.1.2 s31cNegOrthoS1.1) := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
      have hα : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × Euc 2 => p.1.2) := contDiff_snd.comp contDiff_fst
      fin_cases k
      · exact ((Real.contDiff_cos.comp hα).mul contDiff_const).sub ((Real.contDiff_sin.comp hα).mul contDiff_const)
      · exact ((Real.contDiff_sin.comp hα).mul contDiff_const).add ((Real.contDiff_cos.comp hα).mul contDiff_const)
    exact euc2ProdToEuc4CLM.contDiff.comp
      (((contDiff_const.sub (contDiff_fst.comp contDiff_fst)).smul hrot).prodMk contDiff_snd)
  let U_pol : Set ((ℝ × ℝ) × Euc 2) := ιPol ⁻¹' U_pull
  have hUpol_open : IsOpen U_pol := hUpull_open.preimage hιPol_cd.continuous
  let K_pol0 : Set ((ℝ × ℝ) × Euc 2) := ({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)) ×ˢ Metric.closedBall (0 : Euc 2) 1
  have hKpol0_cpt : IsCompact K_pol0 := isCompact_singleton.prod (isCompact_closedBall (0 : Euc 2) 1)
  have hKpol0_sub : K_pol0 ⊆ U_pol := by
    rintro ⟨⟨s, α⟩, w⟩ ⟨hsa, hw⟩
    rw [Set.mem_singleton_iff] at hsa; cases hsa
    change euc2ProdToEuc4 ((1 - (0 : ℝ)) • rotAngle2D 0 s31cNegOrthoS1.1, w) ∈ U_pull
    rw [sub_zero, one_smul, rotAngle2D_zero]
    exact hK0_sub_Upull ⟨⟨w, hw⟩, trivial, rfl⟩
  let R_pol : (ℝ × ℝ) × Euc 2 → ℝ := fun p => R4 (ιPol p)
  let π_pol : (ℝ × ℝ) × Euc 2 → Euc 2 := fun p => π_xy_q (Ψ_raw (ιPol p))
  let α_pol : (ℝ × ℝ) × Euc 2 → ℝ := fun p => α_q (Ψ_raw (ιPol p))
  have hRpol_cd : ContDiffOn ℝ ∞ R_pol U_pol := hR4_cd.comp hιPol_cd.contDiffOn (fun _ hp => hp)
  have hπpol_cd : ContDiffOn ℝ ∞ π_pol U_pol :=
    (hπxy_q_cd.comp hΨraw_cd (fun _ hz => hz.2.2)).comp hιPol_cd.contDiffOn (fun _ hp => hp)
  have hαpol_cd : ContDiffOn ℝ ∞ α_pol U_pol :=
    (hαq_cd.comp hΨraw_cd (fun _ hz => hz.2.2)).comp hιPol_cd.contDiffOn (fun _ hp => hp)
  -- Uniform positive lower bound `c₀ > 0` for `∂_s R_pol` on `K_pol0`, extended to `c₀ / 2` on a neighborhood:
  let e_s : (ℝ × ℝ) × Euc 2 := ((1, 0), 0)
  have hRpol_ds_cont : ContinuousOn (fun p => fderiv ℝ R_pol p e_s) U_pol :=
    (ContinuousLinearMap.apply ℝ ℝ e_s).continuous.comp_continuousOn
      (hRpol_cd.continuousOn_fderiv_of_isOpen hUpol_open (by simp))
  have hRpol_ds_pos0 : ∀ p ∈ K_pol0, 0 < fderiv ℝ R_pol p e_s := by
    rintro ⟨⟨s, α⟩, w⟩ ⟨hsa, hw⟩
    rw [Set.mem_singleton_iff] at hsa; cases hsa
    have hp_in : ((0, 0), w) ∈ U_pol := hKpol0_sub ⟨rfl, hw⟩
    have hslice : HasDerivAt (fun t : ℝ => ((t, (0 : ℝ)), w)) e_s 0 :=
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))).prodMk (hasDerivAt_const (0 : ℝ) w)
    have hcomp := (((hRpol_cd.contDiffAt (hUpol_open.mem_nhds hp_in)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      0 hslice).deriv
    have hfun_eq : (fun t : ℝ => R_pol ((t, (0 : ℝ)), w)) = fun t => R (t, w) := by
      funext t; simp [R_pol, R, ιPol, ιMap, rotAngle2D_zero]
    change deriv (fun t : ℝ => R_pol ((t, (0 : ℝ)), w)) 0 = _ at hcomp
    rw [hfun_eq] at hcomp; rw [← hcomp]
    exact hRs_pos w (mem_closedBall_zero_iff.mp hw)
  have hKpol0_ne : K_pol0.Nonempty := ⟨((0, 0), 0), rfl, mem_closedBall_self zero_le_one⟩
  obtain ⟨p_min, hp_min_mem, hp_min⟩ := hKpol0_cpt.exists_isMinOn hKpol0_ne (hRpol_ds_cont.mono hKpol0_sub)
  let c₀ : ℝ := fderiv ℝ R_pol p_min e_s
  have hc₀_pos : 0 < c₀ := hRpol_ds_pos0 p_min hp_min_mem
  let U_pol_pos : Set ((ℝ × ℝ) × Euc 2) := U_pol ∩ {p | c₀ / 2 < fderiv ℝ R_pol p e_s}
  have hUpol_pos_open : IsOpen U_pol_pos := hRpol_ds_cont.isOpen_inter_preimage hUpol_open isOpen_Ioi
  have hKpol0_sub_pos : K_pol0 ⊆ U_pol_pos := fun p hp =>
    ⟨hKpol0_sub hp, by
      show c₀ / 2 < fderiv ℝ R_pol p e_s
      have hge : c₀ ≤ fderiv ℝ R_pol p e_s := hp_min hp
      linarith⟩
  obtain ⟨r_pos_th, hrpos_th0, hrpos_sub⟩ := hKpol0_cpt.exists_thickening_subset_open hUpol_pos_open hKpol0_sub_pos
  let r₁ : ℝ := min (r_pos_th / 2) r_box
  have hr₁_pos : 0 < r₁ := lt_min (half_pos hrpos_th0) hrbox0
  have hr₁_le : r₁ ≤ 1 / 16 := (min_le_right _ _).trans hrbox_le
  let K₁ : Set ((ℝ × ℝ) × Euc 2) :=
    (Set.Icc (0 : ℝ) r₁ ×ˢ Set.Icc (-r₁) r₁) ×ˢ Metric.closedBall (0 : Euc 2) (1 + r₁)
  have hK₁_cpt : IsCompact K₁ := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)
  have hK₁_ne : K₁.Nonempty := ⟨((0, 0), 0), ⟨⟨le_rfl, hr₁_pos.le⟩, ⟨by linarith, hr₁_pos.le⟩⟩,
    mem_closedBall_zero_iff.mpr (by rw [norm_zero]; linarith)⟩
  have hK₁_sub_pos : K₁ ⊆ U_pol_pos := by
    rintro ⟨⟨s, α⟩, w⟩ ⟨⟨hs, hα⟩, hw⟩
    apply hrpos_sub
    have hsa_lt : dist (s, α) ((0 : ℝ), (0 : ℝ)) < r_pos_th := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      exact max_lt ((abs_of_nonneg hs.1 ▸ hs.2).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hrpos_th0)))
        ((abs_le.mpr hα).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hrpos_th0)))
    by_cases hw1 : ‖w‖ ≤ 1
    · refine Metric.mem_thickening_iff.mpr ⟨((0, 0), w), ⟨rfl, mem_closedBall_zero_iff.mpr hw1⟩, ?_⟩
      rw [Prod.dist_eq, dist_self]; exact max_lt hsa_lt hrpos_th0
    · push Not at hw1
      have hw_pos : 0 < ‖w‖ := lt_trans zero_lt_one hw1
      let w0 : Euc 2 := ‖w‖⁻¹ • w
      have hw0_n : ‖w0‖ = 1 := by
        dsimp only [w0]; rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hw_pos).le, inv_mul_cancel₀ hw_pos.ne']
      refine Metric.mem_thickening_iff.mpr ⟨((0, 0), w0), ⟨rfl, mem_closedBall_zero_iff.mpr hw0_n.le⟩, ?_⟩
      rw [Prod.dist_eq]
      have hd_w : dist w w0 ≤ r₁ := by
        rw [dist_eq_norm, show w - w0 = (1 - ‖w‖⁻¹) • w by dsimp only [w0]; rw [sub_smul, one_smul],
          norm_smul, Real.norm_of_nonneg (by have : ‖w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw1.le; linarith),
          sub_mul, one_mul, inv_mul_cancel₀ hw_pos.ne']
        linarith [mem_closedBall_zero_iff.mp hw]
      exact max_lt hsa_lt (hd_w.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hrpos_th0)))
  have hK₁_sub : K₁ ⊆ U_pol := hK₁_sub_pos.trans Set.inter_subset_left
  -- Uniform derivative bounds `M_s, M_R2, L_xy, M_xy2, L_α` on compact `K₁`:
  obtain ⟨M_s, hMs_bd⟩ := hK₁_cpt.exists_bound_of_continuousOn (hRpol_ds_cont.mono hK₁_sub)
  have hRpol_d1 : ContDiffOn ℝ ∞ (fderiv ℝ R_pol) U_pol := hRpol_cd.fderiv_of_isOpen hUpol_open (by simp)
  have hRpol_d2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ R_pol)) U_pol :=
    hRpol_d1.continuousOn_fderiv_of_isOpen hUpol_open (by simp)
  obtain ⟨M_R2, hMR2_bd⟩ := hK₁_cpt.exists_bound_of_continuousOn (hRpol_d2_cont.mono hK₁_sub)
  have hπpol_ds_cont : ContinuousOn (fun p => fderiv ℝ π_pol p e_s) U_pol :=
    (ContinuousLinearMap.apply ℝ (Euc 2) e_s).continuous.comp_continuousOn
      (hπpol_cd.continuousOn_fderiv_of_isOpen hUpol_open (by simp))
  obtain ⟨L_xy, hLxy_bd⟩ := hK₁_cpt.exists_bound_of_continuousOn (hπpol_ds_cont.mono hK₁_sub)
  have hπpol_d1 : ContDiffOn ℝ ∞ (fderiv ℝ π_pol) U_pol := hπpol_cd.fderiv_of_isOpen hUpol_open (by simp)
  have hπpol_d2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ π_pol)) U_pol :=
    hπpol_d1.continuousOn_fderiv_of_isOpen hUpol_open (by simp)
  obtain ⟨M_xy2, hMxy2_bd⟩ := hK₁_cpt.exists_bound_of_continuousOn (hπpol_d2_cont.mono hK₁_sub)
  have hαpol_d1_cont : ContinuousOn (fderiv ℝ α_pol) U_pol :=
    hαpol_cd.continuousOn_fderiv_of_isOpen hUpol_open (by simp)
  obtain ⟨L_α, hLα_bd⟩ := hK₁_cpt.exists_bound_of_continuousOn (hαpol_d1_cont.mono hK₁_sub)
  let M_s' : ℝ := max 1 M_s
  let M_R2' : ℝ := max 1 M_R2
  let L_xy' : ℝ := max 1 L_xy
  let M_xy2' : ℝ := max 1 M_xy2
  let L_α' : ℝ := max 1 L_α
  have hMs'_pos : 0 < M_s' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMR2'_pos : 0 < M_R2' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hLxy'_pos : 0 < L_xy' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMxy2'_pos : 0 < M_xy2' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hLα'_pos : 0 < L_α' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  -- 1D MVT inequalities in `s` on `K₁`:
  have hR_s_bounds : ∀ (s α : ℝ) (w : Euc 2), s ∈ Set.Icc (0 : ℝ) r₁ → α ∈ Set.Icc (-r₁) r₁ →
      ‖w‖ ≤ 1 + r₁ →
      (c₀ / 2) * s ≤ R_pol ((s, α), w) - R_pol ((0, α), w) ∧
      R_pol ((s, α), w) - R_pol ((0, α), w) ≤ M_s' * s := fun s α w hs hα hw => by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp
    let g : ℝ → ℝ := fun t => R_pol ((t, α), w)
    have hdg : ∀ t ∈ Set.Icc (0 : ℝ) s, HasDerivAt g (fderiv ℝ R_pol ((t, α), w) e_s) t := fun t ht => by
      have hp : ((t, α), w) ∈ K₁ := ⟨⟨⟨ht.1, ht.2.trans hs.2⟩, hα⟩, mem_closedBall_zero_iff.mpr hw⟩
      have hslice : HasDerivAt (fun x : ℝ => ((x, α), w)) e_s t :=
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t α)).prodMk (hasDerivAt_const t w)
      exact ((hRpol_cd.contDiffAt (hUpol_open.mem_nhds (hK₁_sub hp))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        t hslice
    have hcont : ContinuousOn g (Set.Icc 0 s) := fun t ht => (hdg t ht).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t => fderiv ℝ R_pol ((t, α), w) e_s)
      hs_pos hcont (fun t ht => hdg t ⟨ht.1.le, ht.2.le⟩)
    rw [sub_zero] at hslope
    have hdiff_eq : R_pol ((s, α), w) - R_pol ((0, α), w) = fderiv ℝ R_pol ((c, α), w) e_s * s :=
      ((eq_div_iff hs_pos.ne').mp hslope).symm
    have hc_mem : ((c, α), w) ∈ K₁ := ⟨⟨⟨hc.1.le, hc.2.le.trans hs.2⟩, hα⟩, mem_closedBall_zero_iff.mpr hw⟩
    have hlo : c₀ / 2 ≤ fderiv ℝ R_pol ((c, α), w) e_s := (hK₁_sub_pos hc_mem).2.le
    have hhi : fderiv ℝ R_pol ((c, α), w) e_s ≤ M_s' :=
      (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hMs_bd _ hc_mem).trans (le_max_right _ _))
    rw [hdiff_eq]; exact ⟨mul_le_mul_of_nonneg_right hlo hs_pos.le, mul_le_mul_of_nonneg_right hhi hs_pos.le⟩
  have hπ_s_lip : ∀ (s α : ℝ) (w : Euc 2), s ∈ Set.Icc (0 : ℝ) r₁ → α ∈ Set.Icc (-r₁) r₁ →
      ‖w‖ ≤ 1 + r₁ →
      ‖π_pol ((s, α), w) - π_pol ((0, α), w)‖ ≤ 2 * L_xy' * s := fun s α w hs hα hw => by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp
    have hcomp : ∀ k : Fin 2, |(π_pol ((s, α), w) - π_pol ((0, α), w)) k| ≤ L_xy' * s := fun k => by
      let pr : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) k
      let g : ℝ → ℝ := fun t => pr (π_pol ((t, α), w))
      have hdg : ∀ t ∈ Set.Icc (0 : ℝ) s, HasDerivAt g (pr (fderiv ℝ π_pol ((t, α), w) e_s)) t := fun t ht => by
        have hp : ((t, α), w) ∈ K₁ := ⟨⟨⟨ht.1, ht.2.trans hs.2⟩, hα⟩, mem_closedBall_zero_iff.mpr hw⟩
        have hslice : HasDerivAt (fun x : ℝ => ((x, α), w)) e_s t :=
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t α)).prodMk (hasDerivAt_const t w)
        exact pr.hasFDerivAt.comp_hasDerivAt t
          (((hπpol_cd.contDiffAt (hUpol_open.mem_nhds (hK₁_sub hp))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
            t hslice)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t => pr (fderiv ℝ π_pol ((t, α), w) e_s))
        hs_pos (fun t ht => (hdg t ht).continuousAt.continuousWithinAt) (fun t ht => hdg t ⟨ht.1.le, ht.2.le⟩)
      rw [sub_zero] at hslope
      have hc_mem : ((c, α), w) ∈ K₁ := ⟨⟨⟨hc.1.le, hc.2.le.trans hs.2⟩, hα⟩, mem_closedBall_zero_iff.mpr hw⟩
      have hval : (π_pol ((s, α), w) - π_pol ((0, α), w)) k = pr (fderiv ℝ π_pol ((c, α), w) e_s) * s :=
        ((eq_div_iff hs_pos.ne').mp hslope).symm
      rw [hval, abs_mul, abs_of_pos hs_pos]
      have hb : |pr (fderiv ℝ π_pol ((c, α), w) e_s)| ≤ L_xy' := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le _ k).trans ((hLxy_bd _ hc_mem).trans (le_max_right _ _))
      exact mul_le_mul_of_nonneg_right hb hs_pos.le
    have hsq : ‖π_pol ((s, α), w) - π_pol ((0, α), w)‖ ^ 2 ≤ (2 * L_xy' * s) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      have h0 := hcomp 0; have h1 := hcomp 1
      have h0sq : ((π_pol ((s, α), w) - π_pol ((0, α), w)) 0) ^ 2 ≤ (L_xy' * s) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((π_pol ((s, α), w) - π_pol ((0, α), w)) 0)]
      have h1sq : ((π_pol ((s, α), w) - π_pol ((0, α), w)) 1) ^ 2 ≤ (L_xy' * s) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((π_pol ((s, α), w) - π_pol ((0, α), w)) 1)]
      nlinarith [sq_nonneg (L_xy' * s)]
    nlinarith [norm_nonneg (π_pol ((s, α), w) - π_pol ((0, α), w)), show (0 : ℝ) ≤ 2 * L_xy' * s by positivity]
  -- 1D `C²` Taylor bounds along `u ↦ ((0, 0), (1 + u) • z)` for `z : BoundaryS1`:
  have hR_eps_taylor : ∀ (z : BoundaryS1) (ε : ℝ), 0 ≤ ε → ε ≤ r₁ →
      |R_pol ((0, 0), (1 + ε) • z.1) - 1| ≤ M_R2' * ε ^ 2 := fun z ε hε0 hεr => by
    let γ_z : ℝ → (ℝ × ℝ) × Euc 2 := fun u => ((0, 0), (1 + u) • z.1)
    let v_z : (ℝ × ℝ) × Euc 2 := ((0, 0), z.1)
    have hvz_norm : ‖v_z‖ = 1 := by
      rw [Prod.norm_def, Prod.norm_def, norm_zero, max_self, norm_eq_one_of_boundaryS1, max_eq_right zero_le_one]
    have hγ_d : ∀ u : ℝ, HasDerivAt γ_z v_z u := fun u => by
      have h1 : HasDerivAt (fun x : ℝ => (1 + x) • z.1) z.1 u := by
        simpa using ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).smul_const z.1
      exact (hasDerivAt_const u ((0 : ℝ), (0 : ℝ))).prodMk h1
    have hγ_mem : ∀ u ∈ Set.Icc (0 : ℝ) r₁, γ_z u ∈ K₁ := fun u hu =>
      ⟨⟨⟨le_rfl, hr₁_pos.le⟩, ⟨by linarith, hr₁_pos.le⟩⟩, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [hu.1]), norm_eq_one_of_boundaryS1, mul_one]; linarith [hu.2])⟩
    let g : ℝ → ℝ := fun u => R_pol (γ_z u)
    have hg_cd : ∀ u ∈ Set.Icc (0 : ℝ) r₁, ContDiffAt ℝ ∞ g u := fun u hu =>
      (hRpol_cd.contDiffAt (hUpol_open.mem_nhds (hK₁_sub (hγ_mem u hu)))).comp u
        (contDiffAt_const.prodMk ((contDiffAt_const.add contDiffAt_id).smul contDiffAt_const))
    have hg_d1 : ∀ u ∈ Set.Icc (0 : ℝ) r₁, deriv g u = fderiv ℝ R_pol (γ_z u) v_z := fun u hu =>
      (((hRpol_cd.contDiffAt (hUpol_open.mem_nhds (hK₁_sub (hγ_mem u hu)))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        u (hγ_d u)).deriv
    have hg_d0 : deriv g 0 = 0 := by
      have hιz : HasDerivAt (fun u : ℝ => ιPol (γ_z u)) (euc2ProdToEuc4 (0, z.1)) 0 := by
        have h1 : HasDerivAt (fun u : ℝ => (1 + u) • z.1) z.1 0 := by
          simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))).smul_const z.1
        have h2 : (fun u : ℝ => ιPol (γ_z u)) = fun u => euc2ProdToEuc4 (s31cNegOrthoS1.1, (1 + u) • z.1) := by
          funext u; simp [ιPol, γ_z, rotAngle2D_zero]
        rw [h2]
        exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          ((hasDerivAt_const (0 : ℝ) s31cNegOrthoS1.1).prodMk h1)
      have hz0_in : euc2ProdToEuc4 (s31cNegOrthoS1.1, z.1) ∈ U_pull :=
        hK0_sub_Upull ⟨⟨z.1, sphere_subset_closedBall z.2⟩, trivial, rfl⟩
      have hιz0 : ιPol (γ_z 0) = euc2ProdToEuc4 (s31cNegOrthoS1.1, z.1) := by
        simp [ιPol, γ_z, rotAngle2D_zero]
      have hR4_d0 : HasFDerivAt R4 (fderiv ℝ R4 (euc2ProdToEuc4 (s31cNegOrthoS1.1, z.1))) (ιPol (γ_z 0)) :=
        hιz0.symm ▸ ((hR4_cd.contDiffAt (hUpull_open.mem_nhds hz0_in)).differentiableAt (by simp)).hasFDerivAt
      have hcomp := (hR4_d0.comp_hasDerivAt (0 : ℝ) hιz).deriv
      change deriv g 0 = fderiv ℝ R4 (euc2ProdToEuc4 (s31cNegOrthoS1.1, z.1)) (euc2ProdToEuc4 (0, z.1)) at hcomp
      rw [hcomp]; exact hR4_w_zero z.1 (norm_eq_one_of_boundaryS1 z).le z.1
    have hg_d2 : ∀ u ∈ Set.Icc (0 : ℝ) r₁, |deriv (deriv g) u| ≤ M_R2' := fun u hu => by
      have hev : deriv g =ᶠ[𝓝 u] fun x => fderiv ℝ R_pol (γ_z x) v_z := by
        filter_upwards [(hUpol_open.preimage (continuous_const.prodMk
          ((continuous_const.add continuous_id).smul continuous_const))).mem_nhds (hK₁_sub (hγ_mem u hu))] with x hx
        exact (((hRpol_cd.contDiffAt (hUpol_open.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
          x (hγ_d x)).deriv
      have hfd_cd : ContDiffAt ℝ ∞ (fderiv ℝ R_pol) (γ_z u) :=
        hRpol_d1.contDiffAt (hUpol_open.mem_nhds (hK₁_sub (hγ_mem u hu)))
      have hd2 := ((ContinuousLinearMap.apply ℝ ℝ v_z).hasFDerivAt.comp_hasDerivAt u
        ((hfd_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u (hγ_d u))).congr_of_eventuallyEq hev
      rw [hd2.deriv]
      change |(fderiv ℝ (fderiv ℝ R_pol) (γ_z u) v_z) v_z| ≤ M_R2'
      rw [← Real.norm_eq_abs]
      calc ‖(fderiv ℝ (fderiv ℝ R_pol) (γ_z u) v_z) v_z‖
          ≤ ‖fderiv ℝ (fderiv ℝ R_pol) (γ_z u) v_z‖ * ‖v_z‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ R_pol) (γ_z u)‖ * ‖v_z‖) * ‖v_z‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖fderiv ℝ (fderiv ℝ R_pol) (γ_z u)‖ := by rw [hvz_norm, mul_one, mul_one]
        _ ≤ M_R2' := (hMR2_bd _ (hγ_mem u hu)).trans (le_max_right _ _)
    have hdg_cd : ∀ u ∈ Set.Icc (0 : ℝ) r₁, ContDiffAt ℝ ∞ (deriv g) u := fun u hu => by
      have h1 : ContDiffAt ℝ ∞ (fun x => fderiv ℝ g x 1) u :=
        ((hg_cd u hu).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
        by_cases hd : DifferentiableAt ℝ g x
        · exact (hd.hasFDerivAt.hasDerivAt).deriv.symm
        · simp [fderiv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd])
    have h1 := s31c_c2_zero_deriv_remainder hr₁_pos hMR2'_pos.le
      (fun u hu => (hg_cd u hu).differentiableAt (by simp))
      (fun u hu => (hdg_cd u hu).differentiableAt (by simp))
      hg_d0 hg_d2 hε0 hεr
    have hg0 : g 0 = 1 := by
      change R4 (euc2ProdToEuc4 ((1 - 0) • rotAngle2D 0 s31cNegOrthoS1.1, (1 + 0) • z.1)) = 1
      rw [sub_zero, add_zero, one_smul, one_smul]
      exact (hSeam_vals 0 z.1 (norm_eq_one_of_boundaryS1 z).le).1
    rwa [hg0] at h1
  -- Same 1D `C²` Taylor bound for `π_pol ((0, 0), (1 + ε) • z)`!
  have hπ_eps_taylor : ∀ (z : BoundaryS1) (ε : ℝ), 0 ≤ ε → ε ≤ r₁ →
      ‖π_pol ((0, 0), (1 + ε) • z.1) - ((1 + ε) / 8 : ℝ) • WithLp.toLp 2 ![z.1 1, z.1 0]‖ ≤
        2 * M_xy2' * ε ^ 2 := fun z ε hε0 hεr => by
    let γ_z : ℝ → (ℝ × ℝ) × Euc 2 := fun u => ((0, 0), (1 + u) • z.1)
    let v_z : (ℝ × ℝ) × Euc 2 := ((0, 0), z.1)
    have hvz_norm : ‖v_z‖ = 1 := by
      rw [Prod.norm_def, Prod.norm_def, norm_zero, max_self, norm_eq_one_of_boundaryS1, max_eq_right zero_le_one]
    have hγ_d : ∀ u : ℝ, HasDerivAt γ_z v_z u := fun u =>
      (hasDerivAt_const u ((0 : ℝ), (0 : ℝ))).prodMk (by
        simpa using ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).smul_const z.1)
    have hγ_mem : ∀ u ∈ Set.Icc (0 : ℝ) r₁, γ_z u ∈ K₁ := fun u hu =>
      ⟨⟨⟨le_rfl, hr₁_pos.le⟩, ⟨by linarith, hr₁_pos.le⟩⟩, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [hu.1]), norm_eq_one_of_boundaryS1, mul_one]; linarith [hu.2])⟩
    let g : ℝ → Euc 2 := fun u => π_pol (γ_z u)
    have hg_cd : ∀ u ∈ Set.Icc (0 : ℝ) r₁, ContDiffAt ℝ ∞ g u := fun u hu =>
      (hπpol_cd.contDiffAt (hUpol_open.mem_nhds (hK₁_sub (hγ_mem u hu)))).comp u
        (contDiffAt_const.prodMk ((contDiffAt_const.add contDiffAt_id).smul contDiffAt_const))
    -- Compute `deriv g 0 = (1/8) • !₂[z 1, z 0]` by approaching `z` from `ball 0 1`!
    let linXY : Euc 2 →L[ℝ] Euc 2 :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun k : Fin 2 =>
          match k with
          | ⟨0, _⟩ => (1 / 8 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
          | ⟨1, _⟩ => (1 / 8 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
    have hlinXY_app : ∀ w : Euc 2, linXY w = WithLp.toLp 2 ![(1 / 8 : ℝ) * w 1, (1 / 8 : ℝ) * w 0] := fun w => by
      ext k; fin_cases k <;> simp [linXY]
    have hπ_w_fd : fderiv ℝ π_pol ((0, 0), z.1) v_z = linXY z.1 := by
      have hvan : ∀ w' : Euc 2, ‖w'‖ < 1 → fderiv ℝ π_pol ((0, 0), w') v_z = linXY z.1 := fun w' hw' => by
        have hw'_in : ((0, 0), w') ∈ U_pol := hKpol0_sub ⟨rfl, mem_closedBall_zero_iff.mpr hw'.le⟩
        have hev : (fun x : Euc 2 => π_pol ((0, 0), x)) =ᶠ[𝓝 w'] fun x => linXY x := by
          filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hw')] with x hx
          have hx1 : ‖x‖ ≤ 1 := (mem_ball_zero_iff.mp hx).le
          have h1 := (hSeam_vals 0 x hx1).2.1
          rw [rotAngle2D_zero] at h1
          simpa [π_pol, ιPol, rotAngle2D_zero, hlinXY_app] using h1
        have hcomp := (((hπpol_cd.contDiffAt (hUpol_open.mem_nhds hw'_in)).differentiableAt (by simp)).hasFDerivAt.comp
          w' ((hasFDerivAt_const ((0 : ℝ), (0 : ℝ)) w').prodMk (hasFDerivAt_id w'))).fderiv
        change fderiv ℝ (fun x : Euc 2 => π_pol ((0, 0), x)) w' = _ at hcomp
        rw [hev.fderiv_eq, linXY.fderiv] at hcomp
        have := congrArg (fun A : Euc 2 →L[ℝ] Euc 2 => A z.1) hcomp.symm
        simpa [v_z, Prod.zero_eq_mk] using this
      have hcont_fd : ContinuousOn (fun w' : Euc 2 => fderiv ℝ π_pol ((0, 0), w') v_z)
          (Metric.closedBall (0 : Euc 2) 1) :=
        ((ContinuousLinearMap.apply ℝ (Euc 2) v_z).continuous.comp_continuousOn
          (hπpol_cd.continuousOn_fderiv_of_isOpen hUpol_open (by simp))).comp
          (continuous_const.prodMk continuous_id).continuousOn
          (fun w' hw' => hKpol0_sub ⟨rfl, hw'⟩)
      have hseq : Filter.Tendsto (fun n : ℕ => ((1 : ℝ) - 1 / (n + 2 : ℝ)) • z.1) Filter.atTop (𝓝 z.1) := by
        have hdiv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) := by
          have heq : (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) =
              (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) ∘ (fun n : ℕ => n + 1) := by
            funext n; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
          rw [heq]
          exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
        have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n + 2 : ℝ)) Filter.atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub hdiv
        simpa using h1.smul_const z.1
      have htend := (hcont_fd.continuousWithinAt (sphere_subset_closedBall z.2)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
          (Filter.Eventually.of_forall fun n => by
            have hinv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
            have hinv_le1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith),
              norm_eq_one_of_boundaryS1, mul_one]
            linarith))
      have hval : ∀ n : ℕ, fderiv ℝ π_pol ((0, 0), ((1 : ℝ) - 1 / (n + 2 : ℝ)) • z.1) v_z = linXY z.1 := fun n =>
        hvan _ (by
          have hinv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          have hinv_le1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          rw [norm_smul, Real.norm_of_nonneg (by linarith),
            norm_eq_one_of_boundaryS1, mul_one]
          linarith)
      exact tendsto_nhds_unique (htend.congr hval) tendsto_const_nhds
    have hg_d0 : deriv g 0 = linXY z.1 := by
      have h := (((hπpol_cd.contDiffAt (hUpol_open.mem_nhds (hK₁_sub (hγ_mem 0 ⟨le_rfl, hr₁_pos.le⟩)))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hγ_d 0)).deriv
      change deriv g 0 = fderiv ℝ π_pol (γ_z 0) v_z at h
      rw [h]; simpa [γ_z] using hπ_w_fd
    have hg_d2 : ∀ u ∈ Set.Icc (0 : ℝ) r₁, ‖deriv (deriv g) u‖ ≤ M_xy2' := fun u hu => by
      have hev : deriv g =ᶠ[𝓝 u] fun x => fderiv ℝ π_pol (γ_z x) v_z := by
        filter_upwards [(hUpol_open.preimage (continuous_const.prodMk
          ((continuous_const.add continuous_id).smul continuous_const))).mem_nhds (hK₁_sub (hγ_mem u hu))] with x hx
        exact (((hπpol_cd.contDiffAt (hUpol_open.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
          x (hγ_d x)).deriv
      have hfd_cd : ContDiffAt ℝ ∞ (fderiv ℝ π_pol) (γ_z u) :=
        hπpol_d1.contDiffAt (hUpol_open.mem_nhds (hK₁_sub (hγ_mem u hu)))
      have hd2 := ((ContinuousLinearMap.apply ℝ (Euc 2) v_z).hasFDerivAt.comp_hasDerivAt u
        ((hfd_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u (hγ_d u))).congr_of_eventuallyEq hev
      rw [hd2.deriv]
      change ‖(fderiv ℝ (fderiv ℝ π_pol) (γ_z u) v_z) v_z‖ ≤ M_xy2'
      calc ‖(fderiv ℝ (fderiv ℝ π_pol) (γ_z u) v_z) v_z‖
          ≤ ‖fderiv ℝ (fderiv ℝ π_pol) (γ_z u) v_z‖ * ‖v_z‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ π_pol) (γ_z u)‖ * ‖v_z‖) * ‖v_z‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖fderiv ℝ (fderiv ℝ π_pol) (γ_z u)‖ := by rw [hvz_norm, mul_one, mul_one]
        _ ≤ M_xy2' := (hMxy2_bd _ (hγ_mem u hu)).trans (le_max_right _ _)
    have h1 := s31c_c2_linear_remainder_euc2 hr₁_pos hMxy2'_pos.le hg_cd hg_d0 hg_d2 hε0 hεr
    have hg0 : g 0 = linXY z.1 := by
      have h := (hSeam_vals 0 z.1 (norm_eq_one_of_boundaryS1 z).le).2.1
      rw [rotAngle2D_zero] at h
      simpa [g, γ_z, π_pol, ιPol, rotAngle2D_zero, hlinXY_app] using h
    have hrhs : g 0 + ε • linXY z.1 = ((1 + ε) / 8 : ℝ) • WithLp.toLp 2 ![z.1 1, z.1 0] := by
      rw [hg0, hlinXY_app]; ext k; fin_cases k <;> simp <;> ring
    rwa [hrhs] at h1
  -- Lipschitz bound on `α_pol ((s, 0), (1 + ε) • z)` using convexity of `K₁`:
  have hα_lip : ∀ (z : BoundaryS1) (s ε : ℝ), 0 ≤ s → s ≤ r₁ → 0 ≤ ε → ε ≤ r₁ →
      |α_pol ((s, 0), (1 + ε) • z.1)| ≤ L_α' * (s + ε) := fun z s ε hs0 hsr hε0 hεr => by
    let p0 : (ℝ × ℝ) × Euc 2 := ((0, 0), z.1)
    let p1 : (ℝ × ℝ) × Euc 2 := ((s, 0), (1 + ε) • z.1)
    let γ : ℝ → (ℝ × ℝ) × Euc 2 := fun t => ((t * s, 0), (1 + t * ε) • z.1)
    let v : (ℝ × ℝ) × Euc 2 := ((s, 0), ε • z.1)
    have hv_norm : ‖v‖ ≤ s + ε := by
      rw [Prod.norm_def, Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_of_nonneg hs0,
        max_eq_left hs0, norm_smul, Real.norm_of_nonneg hε0, norm_eq_one_of_boundaryS1, mul_one]
      exact max_le (by linarith) (by linarith)
    have hγ_d : ∀ t : ℝ, HasDerivAt γ v t := fun t => by
      have h1 : HasDerivAt (fun x : ℝ => (x * s, (0 : ℝ))) (s, (0 : ℝ)) t :=
        ((hasDerivAt_id t).mul_const s |>.congr_deriv (by ring)).prodMk (hasDerivAt_const t (0 : ℝ))
      have h2 : HasDerivAt (fun x : ℝ => (1 + x * ε) • z.1) (ε • z.1) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).mul_const ε)).smul_const z.1
      exact h1.prodMk h2
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ K₁ := fun t ht =>
      ⟨⟨⟨mul_nonneg ht.1 hs0, by nlinarith [ht.2, hsr]⟩, ⟨by linarith, hr₁_pos.le⟩⟩,
        mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (by nlinarith [ht.1, hε0]), norm_eq_one_of_boundaryS1, mul_one]
          nlinarith [ht.2, hεr])⟩
    have hdg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun x => α_pol (γ x)) (fderiv ℝ α_pol (γ t) v) t := fun t ht =>
      ((hαpol_cd.contDiffAt (hUpol_open.mem_nhds (hK₁_sub (hγ_mem t ht)))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        t (hγ_d t)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x => α_pol (γ x)) (fun t => fderiv ℝ α_pol (γ t) v)
      zero_lt_one (fun t ht => (hdg t ht).continuousAt.continuousWithinAt) (fun t ht => hdg t ⟨ht.1.le, ht.2.le⟩)
    rw [sub_zero, div_one] at hslope
    have hγ0 : α_pol (γ 0) = 0 := by
      have h := (hSeam_vals 0 z.1 (norm_eq_one_of_boundaryS1 z).le).2.2
      simpa [α_pol, γ, ιPol, rotAngle2D_zero] using h
    have hγ1 : α_pol (γ 1) = α_pol ((s, 0), (1 + ε) • z.1) := by simp [γ]
    rw [hγ0, hγ1, sub_zero] at hslope
    rw [← hslope, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ α_pol (γ c) v‖
        ≤ ‖fderiv ℝ α_pol (γ c)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ L_α' * (s + ε) := mul_le_mul ((hLα_bd _ (hγ_mem c ⟨hc.1.le, hc.2.le⟩)).trans (le_max_right _ _))
          hv_norm (norm_nonneg v) hLα'_pos.le
  -- Step 7: Compactness clearance of `G.toThickened.thickening` outside `W_0` near `K_cyl_dom`!
  -- Choose `r_w0 ∈ (0, r₁ / 4]` so every `u' ∈ ClosedD2 ∩ ball s31cNegOrthoS1 r_w0` writes as `(1 - s') • rotAngle2D α' s31cNegOrthoS1`
  -- with `s' ∈ [0, r₁]` and `|α'| ≤ r₁`!
  have hα_cont_s1 : ContinuousAt (fun u' : Euc 2 => Real.arcsin (‖u'‖⁻¹ * u' 0)) s31cNegOrthoS1.1 := by
    have h1 : ContinuousAt (fun u' : Euc 2 => ‖u'‖⁻¹ * u' 0) s31cNegOrthoS1.1 :=
      (continuous_norm.continuousAt.inv₀ (by rw [norm_eq_one_of_boundaryS1]; norm_num)).mul
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt
    exact Real.continuous_arcsin.continuousAt.comp h1
  obtain ⟨r_ang, hrang0, hrang⟩ := Metric.continuousAt_iff.mp hα_cont_s1 r₁ hr₁_pos
  let r_w0 : ℝ := min (r_ang / 2) (r₁ / 4)
  have hrw0_pos : 0 < r_w0 := lt_min (half_pos hrang0) (by linarith)
  have hrw0_le : r_w0 ≤ r₁ / 4 := min_le_right _ _
  let W_0 : Set Euc4 :=
    {z : Euc4 | dist (euc4ToEuc2Prod z).1 s31cNegOrthoS1.1 < r_w0 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1 + r_w0}
  have hW0_open : IsOpen W_0 :=
    (isOpen_lt (continuous_dist.comp (euc4FstCLM.continuous.prodMk continuous_const))
      continuous_const).inter
    (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const)
  have hK0_sub_W0 : K_0 ⊆ W_0 := by
    rintro _ ⟨w, _, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hrw0_pos
    · simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using lt_of_le_of_lt (mem_closedBall_zero_iff.mp w.2) (by linarith)
  let D_punc : Set Euc4 := handleToEuc4 '' puncturedDiscBase G.toThickened.genus G.genus_pos
  have hDpunc_cpt : IsCompact D_punc := by
    have hcl : IsClosed (puncturedDiscBase G.toThickened.genus G.genus_pos) := by
      have hEq : puncturedDiscBase G.toThickened.genus G.genus_pos =
          ⋂ m : Fin G.toThickened.genus, {p : StandardHandle |
            punctureRadius G.toThickened.genus ≤ ‖(p.1 : Euc 2) - punctureCenter G.toThickened.genus m‖} := by
        ext p; simp [puncturedDiscBase]
      rw [hEq]
      exact isClosed_iInter fun m => isClosed_le continuous_const
        (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)
    exact hcl.isCompact.image (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))
  let Z_G_rest : Set M :=
    (G.baseMap '' (D_punc \ W_0)) ∪
    ⋃ r : Fin G.toThickened.genus, G.torusMap r '' modelPuncturedTorus4D
  have hZGrest_cl : IsClosed Z_G_rest := by
    have h1 : IsCompact (G.baseMap '' (D_punc \ W_0)) :=
      (hDpunc_cpt.diff hW0_open).image_of_continuousOn
        (G.contMDiffOn_baseMap.continuousOn.mono (Set.diff_subset.trans G.base_subset_dom))
    refine h1.isClosed.union (isClosed_iUnion_of_finite fun r => ?_)
    exact (hMPT_cpt.image_of_continuousOn
      ((G.contMDiffOn_torusMap r).continuousOn.mono (G.torus_subset_dom r))).isClosed
  have hKcyl_disj_ZGrest : Disjoint ((S1.t l).torusMap jC '' K_cyl_dom) Z_G_rest := by
    rw [Set.disjoint_left]
    rintro _ ⟨q, hq_cyl, rfl⟩ hmem_rest
    have hmem_S1 : (S1.t l).torusMap jC q ∈ (S1.T l).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq l]; right
      exact Set.mem_iUnion.mpr ⟨jC, q, hKcyl_sub_MPT hq_cyl, rfl⟩
    have hmem_G : (S1.t l).torusMap jC q ∈ G.toThickened.thickening := by
      rw [G.thickening_eq]
      rcases hmem_rest with ⟨z, ⟨hzD, _⟩, hEq⟩ | hTor
      · exact Or.inl ⟨z, hzD, hEq⟩
      · exact Or.inr hTor
    have hmem_bdy : (S1.t l).torusMap jC q ∈
        Set.range (if isB then (S1.T l).stage.toThickened.basisB j else (S1.T l).stage.toThickened.basisA j).map :=
      hSeam ▸ ⟨hmem_G, hmem_S1⟩
    rcases hmem_bdy with ⟨p_att, hp_eq⟩
    have hp_att_in_D : handleToEuc4 p_att.1 ∈ D_punc := by
      refine ⟨p_att.1, fun m => ?_, rfl⟩
      have hcent : ‖punctureCenter G.toThickened.genus m‖ + punctureRadius G.toThickened.genus < 1 / 4 :=
        punctureCenter_norm_add_radius_lt_quarter G.genus_pos m
      have htri := norm_sub_norm_le (p_att.1.1 : Euc 2) (punctureCenter G.toThickened.genus m)
      rw [mem_sphere_zero_iff_norm.mp p_att.2] at htri; linarith
    rcases hmem_rest with ⟨z, ⟨hzD, hz_nW⟩, hEq⟩ | hTor
    · -- `G.baseMap z = G.baseMap (handleToEuc4 p_att.1)` ⇒ `z = handleToEuc4 p_att.1`;
      -- also `(S1.t l).torusMap jC q = (S1.t l).torusMap jC (torusBasis{A/B}Map p_att)` forces `p_att.1.1 = s31cNegOrthoS1`!
      rw [← G.agrees_b p_att] at hp_eq
      have hz_eq : z = handleToEuc4 p_att.1 := G.injOn_base hzD hp_att_in_D (hEq.trans hp_eq.symm)
      have hqb_eq : (S1.t l).torusMap jC q =
          (S1.t l).torusMap jC (if isB then torusBasisBMap p_att else torusBasisAMap p_att) := by
        rw [← hBasis_eq p_att, ← G.agrees_b p_att]; exact hp_eq.symm
      have ha0 : |(1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 0| ≤ 1 / 8 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p_att.1.2.1 0).trans (mem_closedBall_zero_iff.mp p_att.1.2.2)
        linarith
      have hcos_gt : (1 / 2 : ℝ) < Real.cos ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 0) := by
        have hc := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 0)
        have ha2 : ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 0)]
        linarith
      let uP : BoundaryS1 := ⟨p_att.1.1.1, p_att.2⟩
      let uAnti : BoundaryS1 := ⟨-(r2bUnitCircle ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 0) : Euc 2), by
        rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
      have hAnti_dist : (1 / 16 : ℝ) ≤ ‖(uAnti.1 : Euc 2) - torusBaseE0‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [uAnti, r2bUnitCircle, rotAngle2D, torusBaseE0, PiLp.sub_apply, PiLp.neg_apply, WithLp.ofLp_toLp,
          Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, mul_one, mul_zero, sub_zero, add_zero]
        nlinarith [sq_nonneg (-Real.sin ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 0))]
      have huc_b : ∀ a : ℝ, -4 < (r2bUnitCircle a : Euc 2) 0 ∧ -4 < (r2bUnitCircle a : Euc 2) 1 ∧
          -4 < (-(r2bUnitCircle a : Euc 2)) 0 ∧ -4 < (-(r2bUnitCircle a : Euc 2)) 1 := fun a => by
        have hc := abs_le.mp (Real.abs_cos_le_one a); have hs := abs_le.mp (Real.abs_sin_le_one a)
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [r2bUnitCircle, rotAngle2D, torusBaseE0] <;> linarith
      have hv1_lt : ∀ a : ClosedD2, -4 < (a.1 : Euc 2) 0 ∧ -4 < (a.1 : Euc 2) 1 := fun a => by
        have ha : ‖(a.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp a.2
        exact ⟨by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le a.1 0).trans ha); linarith,
               by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le a.1 1).trans ha); linarith⟩
      rcases hq_cyl with ⟨⟨wC, vC⟩, _, rfl⟩
      have huP_eq : (p_att.1.1 : Euc 2) = s31cNegOrthoS1.1 := by
        cases isB
        · have htb_eq : torusBasisAMap p_att =
              torusThickMap uP.1 uAnti.1 (r2bUnitCircle ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 1) : Euc 2) := by
            simp [torusBasisAMap, uP, uAnti, s31c_rotAngle2D_base_eq, s31c_rotAngle2D_anti_eq]
          have htb_mpt : torusBasisAMap p_att ∈ modelPuncturedTorus4D := by
            rw [htb_eq]
            refine ⟨((uP, uAnti), ⟨(r2bUnitCircle ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 1) : Euc 2),
              mem_closedBall_zero_iff.mpr (norm_eq_one_of_boundaryS1 _).le⟩), ⟨?_, trivial⟩, rfl⟩
            change (1 / 16 : ℝ) ≤ ‖uP.1 - torusBaseE0‖ ^ 2 + ‖uAnti.1 - torusBaseE0‖ ^ 2
            nlinarith [sq_nonneg ‖uP.1 - torusBaseE0‖]
          simp only [Bool.false_eq_true, ↓reduceIte] at hqb_eq
          have hq_eq := (S1.t l).htor_inj jC (hKcyl_sub_MPT ⟨(wC, vC), trivial, rfl⟩) htb_mpt hqb_eq
          rw [htb_eq] at hq_eq
          have h1 := (r2bTorusUnpack_torusThickMap (θ := s31cNegOrthoS1) (φ := wC) (hv1_lt vC).1 (hv1_lt vC).2).2.2.1
          have h2 := (r2bTorusUnpack_torusThickMap (θ := uP) (φ := uAnti)
            (huc_b ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 1)).1
            (huc_b ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 1)).2.1).2.2.1
          exact (h2.symm.trans (congrArg r2bTorusUnpackTheta hq_eq.symm)).trans h1
        · have htb_eq : torusBasisBMap p_att =
              torusThickMap uAnti.1 uP.1 (-(r2bUnitCircle ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 1) : Euc 2)) := by
            simp [torusBasisBMap, uP, uAnti, s31c_rotAngle2D_base_eq, s31c_rotAngle2D_anti_eq]
          have htb_mpt : torusBasisBMap p_att ∈ modelPuncturedTorus4D := by
            rw [htb_eq]
            refine ⟨((uAnti, uP), ⟨-(r2bUnitCircle ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 1) : Euc 2),
              mem_closedBall_zero_iff.mpr (by rw [norm_neg, norm_eq_one_of_boundaryS1])⟩), ⟨?_, trivial⟩, rfl⟩
            change (1 / 16 : ℝ) ≤ ‖uAnti.1 - torusBaseE0‖ ^ 2 + ‖uP.1 - torusBaseE0‖ ^ 2
            nlinarith [sq_nonneg ‖uP.1 - torusBaseE0‖]
          simp only [↓reduceIte] at hqb_eq
          have hq_eq := (S1.t l).htor_inj jC (hKcyl_sub_MPT ⟨(wC, vC), trivial, rfl⟩) htb_mpt hqb_eq
          rw [htb_eq] at hq_eq
          have h1 := (r2bTorusUnpack_torusThickMap (θ := wC) (φ := s31cNegOrthoS1) (hv1_lt vC).1 (hv1_lt vC).2).2.2.2
          have h2 := (r2bTorusUnpack_torusThickMap (θ := uAnti) (φ := uP)
            (huc_b ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 1)).2.2.1
            (huc_b ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 1)).2.2.2).2.2.2
          exact (h2.symm.trans (congrArg r2bTorusUnpackPhi hq_eq.symm)).trans h1
      have hz_in_K0 : z ∈ K_0 := by
        rw [hz_eq]; exact ⟨p_att.1.2, trivial, by simp [handleToEuc4, huP_eq]⟩
      exact hz_nW (hK0_sub_W0 hz_in_K0)
    · -- `G.torusMap r '' modelPuncturedTorus4D` cannot meet `Set.range b.map` (`‖p_att.1.1‖ = 1` vs `< 1/4`)!
      rcases Set.mem_iUnion.mp hTor with ⟨rG, hrG⟩
      rw [← G.agrees_b p_att] at hp_eq
      have hinter : (S1.t l).torusMap jC q ∈
          (G.baseMap '' D_punc) ∩ (G.torusMap rG '' modelPuncturedTorus4D) :=
        ⟨⟨handleToEuc4 p_att.1, hp_att_in_D, hp_eq⟩, hrG⟩
      rw [G.base_inter_torus rG] at hinter
      rcases hinter with ⟨_, ⟨p_s, hp_s_bdry, rfl⟩, hEq_s⟩
      have hp_s_in_D : handleToEuc4 p_s ∈ D_punc := by
        refine ⟨p_s, fun m => ?_, rfl⟩
        by_cases hmr : m = rG
        · subst hmr; exact hp_s_bdry.ge
        · have hsep := punctureCenter_sep G.genus_pos hmr
          have htri2 := norm_sub_norm_le (punctureCenter G.toThickened.genus m - punctureCenter G.toThickened.genus rG)
            ((p_s.1 : Euc 2) - punctureCenter G.toThickened.genus rG)
          rw [sub_sub_sub_cancel_right, norm_sub_rev (punctureCenter G.toThickened.genus m) (p_s.1 : Euc 2)] at htri2
          have hrad_eq : ‖(p_s.1 : Euc 2) - punctureCenter G.toThickened.genus rG‖ = punctureRadius G.toThickened.genus := hp_s_bdry
          have hrad_pos : 0 < punctureRadius G.toThickened.genus := punctureRadius_pos G.genus_pos
          show punctureRadius G.toThickened.genus ≤ ‖(p_s.1 : Euc 2) - punctureCenter G.toThickened.genus m‖
          linarith only [hsep, htri2, hrad_eq, hrad_pos]
      have heq_p := G.injOn_base hp_s_in_D hp_att_in_D (hEq_s.trans hp_eq.symm)
      have hfst := congrArg (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) heq_p
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp p_att.2] at hfst
      have hcent : ‖punctureCenter G.toThickened.genus rG‖ + punctureRadius G.toThickened.genus < 1 / 4 :=
        punctureCenter_norm_add_radius_lt_quarter G.genus_pos rG
      have hle_p : ‖(p_s.1 : Euc 2)‖ ≤ ‖(p_s.1 : Euc 2) - punctureCenter G.toThickened.genus rG‖ +
          ‖punctureCenter G.toThickened.genus rG‖ := by
        have := norm_add_le ((p_s.1 : Euc 2) - punctureCenter G.toThickened.genus rG)
          (punctureCenter G.toThickened.genus rG)
        simpa [sub_add_cancel] using this
      rw [hp_s_bdry] at hle_p; linarith
  let U_far : Set Euc4 := Metric.thickening δ_cyl K_cyl_dom ∩ (S1.t l).torusMap jC ⁻¹' Z_G_restᶜ
  have hUfar_open : IsOpen U_far :=
    (((S1.t l).htor_cd jC).continuousOn.mono
      (fun _ hz => htor_sub (hδcyl_sub hz).1.1)).isOpen_inter_preimage
      Metric.isOpen_thickening hZGrest_cl.isOpen_compl
  have hKcyl_sub_Ufar : K_cyl_dom ⊆ U_far := fun q hq =>
    ⟨Metric.self_subset_thickening hδcyl0 _ hq, fun hZ => Set.disjoint_left.mp hKcyl_disj_ZGrest ⟨q, hq, rfl⟩ hZ⟩
  obtain ⟨δ_far_raw, hδfar_raw0, hδfar_sub_raw⟩ := hKcyl_cpt.exists_thickening_subset_open hUfar_open hKcyl_sub_Ufar
  let δ_far : ℝ := min δ_far_raw δ_cyl
  have hδfar0 : 0 < δ_far := lt_min hδfar_raw0 hδcyl0
  -- Universal criterion: any `q ∈ thickening δ_far K_cyl_dom` mapping into `G.toThickened.thickening`
  -- satisfies `GoodUnpack q` AND `‖π_xy_q q‖ ≤ 1/8 + (4 * L_xy' / c₀) * (‖r2bTorusUnpackV q‖ ^ 2 - 1)`!
  have hG_avoid_crit : ∀ q : Euc4, q ∈ Metric.thickening δ_far K_cyl_dom →
      (S1.t l).torusMap jC q ∈ G.toThickened.thickening →
      GoodUnpack q ∧ ‖π_xy_q q‖ ≤ 1 / 8 + (4 * L_xy' / c₀) * (‖r2bTorusUnpackV q‖ ^ 2 - 1) := fun q hq_far hG_mem => by
    have hq_ufar : q ∈ U_far := hδfar_sub_raw (Metric.thickening_mono (min_le_left _ _) _ hq_far)
    have hq_nrest : (S1.t l).torusMap jC q ∉ Z_G_rest := hq_ufar.2
    rw [G.thickening_eq] at hG_mem
    rcases hG_mem with ⟨z, hzD, hEq⟩ | hTor
    · have hzW0 : z ∈ W_0 := by
        by_contra hnot; exact hq_nrest (Or.inl ⟨z, ⟨hzD, hnot⟩, hEq⟩)
      rcases hzD with ⟨⟨u', w'⟩, _, rfl⟩
      have hu'_dist : dist u'.1 s31cNegOrthoS1.1 < r_w0 := by
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hzW0.1
      have hu'_le1 : ‖(u'.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp u'.2
      have hw'_le1 : ‖(w'.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp w'.2
      have hu'_gt : 1 - r_w0 < ‖(u'.1 : Euc 2)‖ := by
        have htri := norm_sub_norm_le s31cNegOrthoS1.1 u'.1
        rw [norm_eq_one_of_boundaryS1, norm_sub_rev] at htri
        rw [dist_eq_norm] at hu'_dist; linarith
      have hu'_pos : 0 < ‖(u'.1 : Euc 2)‖ := by linarith [hrw0_le, hr₁_le]
      let s' : ℝ := 1 - ‖(u'.1 : Euc 2)‖
      have hs'_mem : s' ∈ Set.Icc (0 : ℝ) r₁ := ⟨by linarith, by linarith [hrw0_le]⟩
      let uHat : Euc 2 := ‖(u'.1 : Euc 2)‖⁻¹ • u'.1
      have huHat_n : ‖uHat‖ = 1 := by
        dsimp only [uHat]; rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hu'_pos).le, inv_mul_cancel₀ hu'_pos.ne']
      have huHat1_neg : uHat 1 < 0 := by
        have hu'1 : u'.1 1 < -1 + r_w0 := by
          have hsub : |(u'.1 - s31cNegOrthoS1.1) 1| < r_w0 :=
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u'.1 - s31cNegOrthoS1.1) 1).trans_lt
              (dist_eq_norm u'.1 s31cNegOrthoS1.1 ▸ hu'_dist)
          have hval : (u'.1 - s31cNegOrthoS1.1) 1 = u'.1 1 + 1 := by
            change u'.1 1 - (-1 : ℝ) = u'.1 1 + 1; ring
          rw [hval] at hsub
          linarith [(abs_lt.mp hsub).2]
        change ‖(u'.1 : Euc 2)‖⁻¹ * u'.1 1 < 0
        exact mul_neg_of_pos_of_neg (inv_pos.mpr hu'_pos) (by linarith [hrw0_le, hr₁_le])
      let α' : ℝ := Real.arcsin (uHat 0)
      have hα'_mem : α' ∈ Set.Icc (-r₁) r₁ := by
        have h1 := hrang (hu'_dist.trans_le ((min_le_left _ _).trans (half_lt_self hrang0).le))
        have h0 : Real.arcsin (‖s31cNegOrthoS1.1‖⁻¹ * s31cNegOrthoS1.1 0) = 0 := by simp [s31cNegOrthoS1]
        rw [h0, Real.dist_eq, sub_zero] at h1
        exact abs_le.mp h1.le
      have hu'_pol : (u'.1 : Euc 2) = (1 - s') • rotAngle2D α' s31cNegOrthoS1.1 := by
        rw [s31c_r2bUnitCircle_arcsin_ortho_eq huHat_n huHat1_neg]
        dsimp only [s', uHat]; rw [sub_sub_cancel, smul_smul, mul_inv_cancel₀ hu'_pos.ne', one_smul]
      have hz_pol : handleToEuc4 (u', w') = ιPol ((s', α'), w'.1) := by
        simp [handleToEuc4, ιPol, hu'_pol]
      have hp'_K1 : ((s', α'), w'.1) ∈ K₁ := ⟨⟨hs'_mem, hα'_mem⟩, mem_closedBall_zero_iff.mpr (by linarith [hr₁_pos])⟩
      have hq_eq_Ψ : q = Ψ_raw (ιPol ((s', α'), w'.1)) := by
        have hq_th : q ∈ Metric.thickening r_tor modelPuncturedTorus4D := (hδcyl_sub hq_ufar.1).1.1
        rw [← hTinv_left q hq_th, ← hEq, hz_pol]
      have hq_good : GoodUnpack q := by rw [hq_eq_Ψ]; exact (hK₁_sub hp'_K1).2.2
      refine ⟨hq_good, ?_⟩
      have hR_lb := (hR_s_bounds s' α' w'.1 hs'_mem hα'_mem (by linarith [hr₁_pos])).1
      have hR0_1 : R_pol ((0, α'), w'.1) = 1 := by
        simpa [R_pol, ιPol] using (hSeam_vals α' w'.1 hw'_le1).1
      rw [hR0_1] at hR_lb
      have hπ0_le : ‖π_pol ((0, α'), w'.1)‖ ≤ 1 / 8 := by
        have h := (hSeam_vals α' w'.1 hw'_le1).2.1
        have hEq_π : π_pol ((0, α'), w'.1) = WithLp.toLp 2 ![(1 / 8 : ℝ) * w'.1 1, (1 / 8 : ℝ) * w'.1 0] := by
          simpa [π_pol, ιPol] using h
        rw [hEq_π]
        have hsq : ‖(WithLp.toLp 2 ![(1 / 8 : ℝ) * w'.1 1, (1 / 8 : ℝ) * w'.1 0] : Euc 2)‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
          have hw_sq : w'.1 0 ^ 2 + w'.1 1 ^ 2 ≤ 1 := by
            have h2 : ‖(w'.1 : Euc 2)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w'.1]
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
            simpa [Real.norm_eq_abs, sq_abs] using h2
          nlinarith
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 / 8 : ℝ) * w'.1 1, (1 / 8 : ℝ) * w'.1 0] : Euc 2)]
      have hπ_s := hπ_s_lip s' α' w'.1 hs'_mem hα'_mem (by linarith [hr₁_pos])
      have hπ_ub : ‖π_xy_q q‖ ≤ 1 / 8 + 2 * L_xy' * s' := by
        have h1 : ‖π_pol ((s', α'), w'.1)‖ ≤ ‖π_pol ((0, α'), w'.1)‖ + ‖π_pol ((s', α'), w'.1) - π_pol ((0, α'), w'.1)‖ := by
          simpa [add_sub_cancel] using norm_add_le (π_pol ((0, α'), w'.1)) (π_pol ((s', α'), w'.1) - π_pol ((0, α'), w'.1))
        change ‖π_xy_q q‖ ≤ _
        rw [hq_eq_Ψ]; change ‖π_pol ((s', α'), w'.1)‖ ≤ _; linarith
      have hs'_le : s' ≤ (2 / c₀) * (‖r2bTorusUnpackV q‖ ^ 2 - 1) := by
        have hR_eq : R_pol ((s', α'), w'.1) = ‖r2bTorusUnpackV q‖ ^ 2 := by rw [hq_eq_Ψ]
        rw [hR_eq] at hR_lb
        rw [div_mul_eq_mul_div, le_div_iff₀ hc₀_pos]; linarith
      calc ‖π_xy_q q‖ ≤ 1 / 8 + 2 * L_xy' * s' := hπ_ub
        _ ≤ 1 / 8 + 2 * L_xy' * ((2 / c₀) * (‖r2bTorusUnpackV q‖ ^ 2 - 1)) := by
            nlinarith [hLxy'_pos]
        _ = 1 / 8 + (4 * L_xy' / c₀) * (‖r2bTorusUnpackV q‖ ^ 2 - 1) := by ring
    · exact False.elim (hq_nrest (Or.inr hTor))
  -- Step 7b: Base injectivity & outer-annulus torus clearance for radial ramp `r' ∈ (0, ε_G]`!
  let K_Gbase : Set Euc4 := handleToEuc4 '' puncturedDiscBase G.toThickened.genus G.genus_pos
  have hKGbase_cpt : IsCompact K_Gbase :=
    (isClosed_puncturedDiscBase G.toThickened.genus G.genus_pos).isCompact.image
      (euc2ProdToEuc4CLM.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨r_Ginj, hrGinj0, hrGinj_sub, hrGinj_inj⟩ :=
    r2b_injOn_open_nhds_of_compact G.isOpen_baseOpenDom hKGbase_cpt G.base_subset_dom
      G.contMDiffOn_baseMap G.bij_fderiv_baseMap G.injOn_base
  let K_Gtor : Set M := ⋃ j₂ : Fin G.toThickened.genus, G.torusMap j₂ '' modelPuncturedTorus4D
  have hKGtor_cl : IsClosed K_Gtor := isClosed_iUnion_of_finite fun j₂ =>
    (hMPT_cpt.image_of_continuousOn
      ((G.contMDiffOn_torusMap j₂).continuousOn.mono (G.torus_subset_dom j₂))).isClosed
  let K_Gann : Set Euc4 :=
    euc2ProdToEuc4 '' ({u : Euc 2 | (3 / 4 : ℝ) ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKGann_cpt : IsCompact K_Gann := by
    have hA_cl : IsClosed {u : Euc 2 | (3 / 4 : ℝ) ≤ ‖u‖ ∧ ‖u‖ ≤ 1} :=
      (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    have hA_cpt : IsCompact {u : Euc 2 | (3 / 4 : ℝ) ≤ ‖u‖ ∧ ‖u‖ ≤ 1} :=
      (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hA_cl fun _ hu => mem_closedBall_zero_iff.mpr hu.2
    exact (hA_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hKGann_sub_base : K_Gann ⊆ K_Gbase := by
    rintro _ ⟨⟨u, v⟩, ⟨⟨hu34, hu1⟩, hv⟩, rfl⟩
    refine ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), fun j₂ => ?_, rfl⟩
    by_contra hlt; push Not at hlt
    have := punctureBall_norm_lt_quarter G.genus_pos j₂ hlt.le
    linarith
  have hKGann_sub_open : K_Gann ⊆ G.baseOpenDom ∩ G.baseMap ⁻¹' K_Gtorᶜ := by
    rintro z hz
    refine ⟨G.base_subset_dom (hKGann_sub_base hz), fun hmem => ?_⟩
    rcases Set.mem_iUnion.mp hmem with ⟨j₂, hTj⟩
    have hIn : G.baseMap z ∈
        (G.baseMap '' K_Gbase) ∩ (G.torusMap j₂ '' modelPuncturedTorus4D) :=
      ⟨⟨z, hKGann_sub_base hz, rfl⟩, hTj⟩
    rw [G.base_inter_torus j₂] at hIn
    rcases hIn with ⟨w, ⟨p, hp, rfl⟩, hEq⟩
    have hp_in : handleToEuc4 p ∈ K_Gbase := ⟨p, fun j₃ => by
      by_cases hj : j₃ = j₂
      · subst hj; exact le_of_eq hp.symm
      · by_contra hlt; push Not at hlt
        have hg_pos : (0 : ℝ) < (G.toThickened.genus : ℝ) := Nat.cast_pos.mpr (by have := G.genus_pos; omega)
        have h0 : (punctureCenter G.toThickened.genus j₃) 0 - (punctureCenter G.toThickened.genus j₂) 0 =
            (2 * ((j₃.1 : ℝ) - (j₂.1 : ℝ))) / (8 * (G.toThickened.genus : ℝ)) := by
          simp only [punctureCenter, WithLp.ofLp_toLp, Matrix.cons_val_zero]; ring
        have hne' : (j₃.1 : ℤ) ≠ (j₂.1 : ℤ) := fun h => hj (Fin.ext (Int.ofNat.inj h))
        have habs_ge1 : (1 : ℝ) ≤ |(j₃.1 : ℝ) - (j₂.1 : ℝ)| := by
          have : (1 : ℤ) ≤ |(j₃.1 : ℤ) - (j₂.1 : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hne')
          exact_mod_cast this
        have hsep0 : 1 / (4 * (G.toThickened.genus : ℝ)) ≤
            |(punctureCenter G.toThickened.genus j₃) 0 - (punctureCenter G.toThickened.genus j₂) 0| := by
          rw [h0, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 8 * (G.toThickened.genus : ℝ)), abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hmul : 2 / (8 * (G.toThickened.genus : ℝ)) = 1 / (4 * (G.toThickened.genus : ℝ)) := by
            field_simp [hg_pos.ne']; ring
          rw [← hmul]; exact div_le_div_of_nonneg_right (by linarith only [habs_ge1]) (by positivity)
        have hsep : 1 / (4 * (G.toThickened.genus : ℝ)) ≤
            ‖punctureCenter G.toThickened.genus j₃ - punctureCenter G.toThickened.genus j₂‖ := by
          have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (punctureCenter G.toThickened.genus j₃ - punctureCenter G.toThickened.genus j₂) 0)
          exact hsep0.trans (by simpa using h1)
        have htri : ‖punctureCenter G.toThickened.genus j₃ - punctureCenter G.toThickened.genus j₂‖ ≤
            ‖(p.1 : Euc 2) - punctureCenter G.toThickened.genus j₃‖ + ‖(p.1 : Euc 2) - punctureCenter G.toThickened.genus j₂‖ := by
          have := norm_sub_le ((p.1 : Euc 2) - punctureCenter G.toThickened.genus j₂) ((p.1 : Euc 2) - punctureCenter G.toThickened.genus j₃)
          simpa [sub_sub_sub_cancel_left, add_comm] using this
        have h2r : 2 * punctureRadius G.toThickened.genus = 1 / (8 * (G.toThickened.genus : ℝ)) := by
          unfold punctureRadius; field_simp [hg_pos.ne']; ring
        have hlt_8 : (1 : ℝ) / (8 * (G.toThickened.genus : ℝ)) < 1 / (4 * (G.toThickened.genus : ℝ)) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith only [hg_pos])
        have hp_eq : ‖(p.1 : Euc 2) - punctureCenter G.toThickened.genus j₂‖ =
            punctureRadius G.toThickened.genus := hp
        linarith only [hsep, htri, hlt, hp_eq, h2r, hlt_8], rfl⟩
    have hzw : handleToEuc4 p = z := G.injOn_base hp_in (hKGann_sub_base hz) hEq
    rcases hz with ⟨⟨u, v⟩, ⟨⟨hu34, _⟩, _⟩, rfl⟩
    have hpu : (p.1 : Euc 2) = u := by
      have := congrArg euc4FstCLM hzw
      simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
    have hlt := punctureBall_norm_lt_quarter G.genus_pos j₂ (le_of_eq hp)
    rw [hpu] at hlt; linarith
  obtain ⟨r_Gtor, hrGtor0, hrGtor_sub⟩ := hKGann_cpt.exists_thickening_subset_open
    (G.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage G.isOpen_baseOpenDom hKGtor_cl.isOpen_compl)
    hKGann_sub_open
  -- Step 8: Pick explicit small `t₀ > 0`, set `s₀ := t₀ ^ 3`, `ε_G := t₀ ^ 2`, extract `r_lo, r_hi`, IVT `θ₀`!
  let B_all : ℝ := max 1 (max M_s' (max M_R2' (max L_xy' (max M_xy2' L_α'))))
  have hBall_pos : 0 < B_all := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMs'_le : M_s' ≤ B_all := (le_max_left _ _).trans (le_max_right _ _)
  have hMR2'_le : M_R2' ≤ B_all := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hLxy'_le : L_xy' ≤ B_all := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hMxy2'_le : M_xy2' ≤ B_all := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hLα'_le : L_α' ≤ B_all := ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  let t₀ : ℝ :=
    min (min (min r₁ (1 / 8)) (min (r_Ginj / 2) (r_Gtor / 2)))
      (min (min (c₀ / (4 * B_all)) (min ε_max (δ_far / 4) / (2 * B_all)))
        (min (δ_far / (16 * B_all)) (min (1 / (128 * B_all)) (c₀ / (256 * B_all ^ 2)))))
  have ht₀_pos : 0 < t₀ := by
    refine lt_min (lt_min (lt_min hr₁_pos (by norm_num)) (lt_min (half_pos hrGinj0) (half_pos hrGtor0)))
      (lt_min (lt_min (div_pos hc₀_pos (by positivity))
          (div_pos (lt_min hεmax0 (by positivity)) (by positivity)))
        (lt_min (div_pos hδfar0 (by positivity))
          (lt_min (div_pos one_pos (by positivity)) (div_pos hc₀_pos (by positivity)))))
  have ht₀_r1 : t₀ ≤ r₁ := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have ht₀_18 : t₀ ≤ 1 / 8 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have ht₀_Ginj : t₀ ≤ r_Ginj / 2 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have ht₀_Gtor : t₀ ≤ r_Gtor / 2 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have ht₀_c0 : t₀ ≤ c₀ / (4 * B_all) := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have ht₀_eps : t₀ ≤ min ε_max (δ_far / 4) / (2 * B_all) :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have ht₀_alf : t₀ ≤ δ_far / (16 * B_all) := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have ht₀_xy : t₀ ≤ 1 / (128 * B_all) :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have ht₀_G : t₀ ≤ c₀ / (256 * B_all ^ 2) :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  let s₀ : ℝ := t₀ ^ 3
  let ε_G : ℝ := t₀ ^ 2
  have hs₀_pos : 0 < s₀ := pow_pos ht₀_pos 3
  have hεG_pos : 0 < ε_G := pow_pos ht₀_pos 2
  have ht₀_le1 : t₀ ≤ 1 := ht₀_18.trans (by norm_num)
  have hεG_le_t : ε_G ≤ t₀ := by dsimp only [ε_G]; nlinarith
  have hs₀_le_εG : s₀ ≤ ε_G := by dsimp only [s₀, ε_G]; nlinarith
  have hs₀_r1 : s₀ ≤ r₁ := hs₀_le_εG.trans (hεG_le_t.trans ht₀_r1)
  have hεG_r1 : ε_G ≤ r₁ := hεG_le_t.trans ht₀_r1
  -- Define continuous maps `α_θ, y_ang, x_ang, r_rad : C(BoundaryS1, ℝ)`:
  have hpt_K1 : ∀ z : BoundaryS1, ((s₀, (0 : ℝ)), (1 + ε_G) • z.1) ∈ K₁ := fun z =>
    ⟨⟨⟨hs₀_pos.le, hs₀_r1⟩, ⟨by linarith, hr₁_pos.le⟩⟩, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)⟩
  have hpt_Upull : ∀ z : BoundaryS1, euc2ProdToEuc4 ((1 - s₀) • s31cNegOrthoS1.1, (1 + ε_G) • z.1) ∈ U_pull := fun z => by
    have h := hK₁_sub (hpt_K1 z); simpa [U_pol, ιPol, rotAngle2D_zero] using h
  have hγz_cont : Continuous (fun z : BoundaryS1 => ((s₀, (0 : ℝ)), (1 + ε_G) • z.1)) :=
    continuous_const.prodMk (continuous_subtype_val.const_smul (1 + ε_G))
  let α_θ : C(BoundaryS1, ℝ) :=
    ⟨fun z => α_pol ((s₀, 0), (1 + ε_G) • z.1),
     hαpol_cd.continuousOn.comp_continuous hγz_cont fun z => hK₁_sub (hpt_K1 z)⟩
  let x_ang : C(BoundaryS1, ℝ) :=
    ⟨fun z => (π_pol ((s₀, 0), (1 + ε_G) • z.1)) 0,
     ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hπpol_cd.continuousOn).comp_continuous
       hγz_cont fun z => hK₁_sub (hpt_K1 z)⟩
  let y_ang : C(BoundaryS1, ℝ) :=
    ⟨fun z => (π_pol ((s₀, 0), (1 + ε_G) • z.1)) 1,
     ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hπpol_cd.continuousOn).comp_continuous
       hγz_cont fun z => hK₁_sub (hpt_K1 z)⟩
  let r_rad : C(BoundaryS1, ℝ) :=
    ⟨fun z => ‖r2bTorusUnpackV (Ψ_raw (ιPol ((s₀, 0), (1 + ε_G) • z.1)))‖,
     (continuous_norm.comp_continuousOn
       ((contDiffOn_r2bTorusUnpackV.continuousOn.comp hΨraw_cd.continuousOn (fun _ hz => hz.2.2.2.1)).comp
         hιPol_cd.continuous.continuousOn (fun _ hp => hp))).comp_continuous
       hγz_cont fun z => hK₁_sub (hpt_K1 z)⟩
  -- Pointwise bounds on `r_rad z`, `x_ang z`, `y_ang z`, `α_θ z`:
  have hR_z_bounds : ∀ z : BoundaryS1,
      1 < r_rad z ∧ r_rad z ^ 2 - 1 ≤ (M_s' + M_R2') * s₀ ∧ r_rad z ≤ 1 + min ε_max (δ_far / 4) := fun z => by
    have h1 := hR_s_bounds s₀ 0 ((1 + ε_G) • z.1) ⟨hs₀_pos.le, hs₀_r1⟩ ⟨by linarith, hr₁_pos.le⟩
      (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)
    have h2 := hR_eps_taylor z ε_G hεG_pos.le hεG_r1
    have h2b := abs_le.mp h2
    have hR_eq : R_pol ((s₀, 0), (1 + ε_G) • z.1) = r_rad z ^ 2 := rfl
    have hMR2_t : M_R2' * t₀ ≤ c₀ / 4 := by
      have h3 : B_all * t₀ ≤ c₀ / 4 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * B_all)).mp ht₀_c0; linarith
      nlinarith [ht₀_pos]
    have hlb : 1 + (c₀ / 4) * s₀ ≤ r_rad z ^ 2 := by
      rw [← hR_eq]
      have hε2 : M_R2' * ε_G ^ 2 ≤ (c₀ / 4) * s₀ := by
        change M_R2' * (t₀ ^ 2) ^ 2 ≤ (c₀ / 4) * t₀ ^ 3
        have : (t₀ ^ 2) ^ 2 = t₀ * t₀ ^ 3 := by ring
        rw [this]; nlinarith [pow_pos ht₀_pos 3]
      linarith [h1.1, h2b.1]
    have hub_sq : r_rad z ^ 2 - 1 ≤ (M_s' + M_R2') * s₀ := by
      rw [← hR_eq]
      have hε2_le : ε_G ^ 2 ≤ s₀ := by
        change (t₀ ^ 2) ^ 2 ≤ t₀ ^ 3; nlinarith [pow_pos ht₀_pos 3, ht₀_le1]
      nlinarith [h1.2, h2b.2, hMR2'_pos]
    have hgt1 : 1 < r_rad z := by
      have hnn : 0 ≤ r_rad z := by change 0 ≤ ‖r2bTorusUnpackV _‖; exact norm_nonneg _
      have hpos_prod : 0 < (c₀ / 4) * s₀ := mul_pos (by positivity) hs₀_pos
      nlinarith only [hlb, hnn, hpos_prod]
    have hle_eps : r_rad z ≤ 1 + min ε_max (δ_far / 4) := by
      have h3 : (M_s' + M_R2') * s₀ ≤ min ε_max (δ_far / 4) := by
        have h4 : (2 * B_all) * t₀ ≤ min ε_max (δ_far / 4) := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * B_all)).mp ht₀_eps; linarith only [this]
        have hs_le_t : s₀ ≤ t₀ := hs₀_le_εG.trans hεG_le_t
        nlinarith only [hMs'_le, hMR2'_le, hBall_pos, hs₀_pos, h4, hs_le_t]
      have hdif : r_rad z - 1 ≤ r_rad z ^ 2 - 1 := by nlinarith only [hgt1]
      linarith only [hdif, hub_sq, h3]
    exact ⟨hgt1, hub_sq, hle_eps⟩
  have hπ_z_err : ∀ z : BoundaryS1,
      ‖WithLp.toLp 2 ![x_ang z, y_ang z] - ((1 + ε_G) / 8 : ℝ) • WithLp.toLp 2 ![z.1 1, z.1 0]‖ ≤
        ε_G / 32 := fun z => by
    have h1 := hπ_s_lip s₀ 0 ((1 + ε_G) • z.1) ⟨hs₀_pos.le, hs₀_r1⟩ ⟨by linarith, hr₁_pos.le⟩
      (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)
    have h2 := hπ_eps_taylor z ε_G hεG_pos.le hεG_r1
    have hEq_v : (WithLp.toLp 2 ![x_ang z, y_ang z] : Euc 2) = π_pol ((s₀, 0), (1 + ε_G) • z.1) := by
      ext k; fin_cases k <;> rfl
    rw [hEq_v]
    have htri : ‖π_pol ((s₀, 0), (1 + ε_G) • z.1) - ((1 + ε_G) / 8 : ℝ) • WithLp.toLp 2 ![z.1 1, z.1 0]‖ ≤
        ‖π_pol ((s₀, 0), (1 + ε_G) • z.1) - π_pol ((0, 0), (1 + ε_G) • z.1)‖ +
        ‖π_pol ((0, 0), (1 + ε_G) • z.1) - ((1 + ε_G) / 8 : ℝ) • WithLp.toLp 2 ![z.1 1, z.1 0]‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le
        (π_pol ((s₀, 0), (1 + ε_G) • z.1) - π_pol ((0, 0), (1 + ε_G) • z.1))
        (π_pol ((0, 0), (1 + ε_G) • z.1) - ((1 + ε_G) / 8 : ℝ) • WithLp.toLp 2 ![z.1 1, z.1 0])
    have hsum : 2 * L_xy' * s₀ + 2 * M_xy2' * ε_G ^ 2 ≤ ε_G / 32 := by
      have hBt : 128 * B_all * t₀ ≤ 1 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 128 * B_all)).mp ht₀_xy; linarith
      have hs_eq : s₀ = t₀ * ε_G := by dsimp only [s₀, ε_G]; ring
      have hε2_le : ε_G ^ 2 ≤ t₀ * ε_G := by dsimp only [ε_G]; nlinarith [ht₀_pos, ht₀_le1]
      rw [hs_eq]; nlinarith [hLxy'_le, hMxy2'_le, hεG_pos, hBall_pos]
    linarith
  have hπ_z_norm_gt : ∀ z : BoundaryS1,
      1 / 8 + ε_G / 16 < ‖(WithLp.toLp 2 ![x_ang z, y_ang z] : Euc 2)‖ := fun z => by
    have hsw : ‖(WithLp.toLp 2 ![z.1 1, z.1 0] : Euc 2)‖ = 1 := by
      have hsq : ‖(WithLp.toLp 2 ![z.1 1, z.1 0] : Euc 2)‖ ^ 2 = ‖(z.1 : Euc 2)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]; ring
      rw [norm_eq_one_of_boundaryS1] at hsq
      nlinarith [norm_nonneg (WithLp.toLp 2 ![z.1 1, z.1 0] : Euc 2)]
    have hsc : ‖((1 + ε_G) / 8 : ℝ) • (WithLp.toLp 2 ![z.1 1, z.1 0] : Euc 2)‖ = (1 + ε_G) / 8 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hsw, mul_one]
    have htri := norm_sub_norm_le (((1 + ε_G) / 8 : ℝ) • WithLp.toLp 2 ![z.1 1, z.1 0])
      (WithLp.toLp 2 ![x_ang z, y_ang z])
    rw [norm_sub_rev, hsc] at htri
    linarith [hπ_z_err z]
  have hα_z_lt : ∀ z : BoundaryS1, |α_θ z| ≤ δ_far / 8 := fun z => by
    have h1 := hα_lip z s₀ ε_G hs₀_pos.le hs₀_r1 hεG_pos.le hεG_r1
    have h2 : 16 * B_all * t₀ ≤ δ_far := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * B_all)).mp ht₀_alf; linarith
    have hse : s₀ + ε_G ≤ 2 * t₀ := by linarith [hs₀_le_εG, hεG_le_t]
    have : L_α' * (s₀ + ε_G) ≤ B_all * (2 * t₀) := by nlinarith [hLα'_le, hs₀_pos, hεG_pos]
    change |α_pol ((s₀, 0), (1 + ε_G) • z.1)| ≤ _; linarith
  -- Min/max radii `r_lo, r_hi` on compact `BoundaryS1`:
  obtain ⟨z_lo, _, hz_lo⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty r_rad.continuous.continuousOn
  obtain ⟨z_hi, _, hz_hi⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty r_rad.continuous.continuousOn
  let r_lo : ℝ := r_rad z_lo
  let r_hi : ℝ := r_rad z_hi
  have hrlo_gt : 1 < r_lo := (hR_z_bounds z_lo).1
  have hrlo_le_hi : r_lo ≤ r_hi := hz_lo (Set.mem_univ z_hi)
  have hrhi_le_eps : r_hi ≤ 1 + ε_max := (hR_z_bounds z_hi).2.2.trans (by linarith [min_le_left ε_max (δ_far / 4)])
  have hrhi_le_far : r_hi ≤ 1 + δ_far / 4 := (hR_z_bounds z_hi).2.2.trans (by linarith [min_le_right ε_max (δ_far / 4)])
  have hG_upper_lt : 1 / 8 + (4 * L_xy' / c₀) * (r_hi ^ 2 - 1) ≤ 1 / 8 + ε_G / 16 := by
    have h1 := (hR_z_bounds z_hi).2.1
    have h2 : 256 * B_all ^ 2 * t₀ ≤ c₀ := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 256 * B_all ^ 2)).mp ht₀_G; linarith
    have hprod : 4 * L_xy' * ((M_s' + M_R2') * s₀) ≤ (c₀ / 16) * ε_G := by
      have hs_eq : s₀ = t₀ * ε_G := by dsimp only [s₀, ε_G]; ring
      rw [hs_eq]
      have h3 : 4 * L_xy' * (M_s' + M_R2') ≤ 8 * B_all ^ 2 := by nlinarith [hLxy'_le, hMs'_le, hMR2'_le, hBall_pos]
      have h4 : 8 * B_all ^ 2 * t₀ ≤ c₀ / 16 := by linarith
      nlinarith [hεG_pos, ht₀_pos]
    have hdiv : (4 * L_xy' / c₀) * (r_hi ^ 2 - 1) ≤ ε_G / 16 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hc₀_pos]
      have : 4 * L_xy' * (r_hi ^ 2 - 1) ≤ 4 * L_xy' * ((M_s' + M_R2') * s₀) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    linarith
  -- Exact IVT zero `θ₀ ∈ [-π / 2, π / 2]` with `x_ang (r2bUnitCircle θ₀) = 0` and `1/16 ≤ |y_ang|`:
  have hIVT_neg : x_ang (r2bUnitCircle (-Real.pi / 2)) ≤ 0 := by
    have herr0 := (PiLp.norm_apply_le (WithLp.toLp 2 ![x_ang (r2bUnitCircle (-Real.pi / 2)),
      y_ang (r2bUnitCircle (-Real.pi / 2))] - ((1 + ε_G) / 8 : ℝ) •
      WithLp.toLp 2 ![(r2bUnitCircle (-Real.pi / 2) : Euc 2) 1, (r2bUnitCircle (-Real.pi / 2) : Euc 2) 0])
      (0 : Fin 2)).trans (hπ_z_err (r2bUnitCircle (-Real.pi / 2)))
    rw [Real.norm_eq_abs] at herr0
    have hsin : (r2bUnitCircle (-Real.pi / 2) : Euc 2) 1 = -1 := by
      simp [r2bUnitCircle, rotAngle2D, torusBaseE0]; rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]
    have hb := (abs_le.mp herr0).2
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, Matrix.cons_val_zero, hsin] at hb
    linarith only [hb, hεG_pos]
  have hIVT_pos : 0 ≤ x_ang (r2bUnitCircle (Real.pi / 2)) := by
    have herr0 := (PiLp.norm_apply_le (WithLp.toLp 2 ![x_ang (r2bUnitCircle (Real.pi / 2)),
      y_ang (r2bUnitCircle (Real.pi / 2))] - ((1 + ε_G) / 8 : ℝ) •
      WithLp.toLp 2 ![(r2bUnitCircle (Real.pi / 2) : Euc 2) 1, (r2bUnitCircle (Real.pi / 2) : Euc 2) 0])
      (0 : Fin 2)).trans (hπ_z_err (r2bUnitCircle (Real.pi / 2)))
    rw [Real.norm_eq_abs] at herr0
    have hsin : (r2bUnitCircle (Real.pi / 2) : Euc 2) 1 = 1 := by
      simp [r2bUnitCircle, rotAngle2D, torusBaseE0]
    have hb := (abs_le.mp herr0).1
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, Matrix.cons_val_zero, hsin] at hb
    linarith only [hb, hεG_pos]
  have hcont_ivt : ContinuousOn (fun θ : ℝ => x_ang (r2bUnitCircle θ)) (Set.Icc (-Real.pi / 2) (Real.pi / 2)) :=
    (x_ang.continuous.comp r2bUnitCircle_continuous).continuousOn
  obtain ⟨θ₀, _hθ₀_mem, hθ₀_zero⟩ := intermediate_value_Icc (by linarith [Real.pi_pos]) hcont_ivt
    ⟨hIVT_neg, hIVT_pos⟩
  have hy_θ₀_ge : 1 / 16 ≤ |y_ang (r2bUnitCircle θ₀)| := by
    have hgt := hπ_z_norm_gt (r2bUnitCircle θ₀)
    have hnorm_y : ‖(WithLp.toLp 2 ![x_ang (r2bUnitCircle θ₀), y_ang (r2bUnitCircle θ₀)] : Euc 2)‖ =
        |y_ang (r2bUnitCircle θ₀)| := by
      have hsq : ‖(WithLp.toLp 2 ![x_ang (r2bUnitCircle θ₀), y_ang (r2bUnitCircle θ₀)] : Euc 2)‖ ^ 2 =
          |y_ang (r2bUnitCircle θ₀)| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [hθ₀_zero, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![x_ang (r2bUnitCircle θ₀), y_ang (r2bUnitCircle θ₀)] : Euc 2),
        abs_nonneg (y_ang (r2bUnitCircle θ₀))]
    rw [hnorm_y] at hgt; linarith
  -- Assemble all conclusions!
  refine ⟨s₀, ε_G, r_lo, r_hi, α_θ, y_ang, x_ang, r_rad, θ₀,
    hs₀_pos, by linarith [hs₀_r1, hr₁_le], hεG_pos, by linarith [hεG_r1, hr₁_le],
    hrlo_gt, hrlo_le_hi, hrhi_le_eps, ?_, hθ₀_zero, hy_θ₀_ge, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Bounds on `r_rad z, x_ang z, y_ang z`:
    intro z
    have herr := hπ_z_err z
    have hle_xy : ‖(WithLp.toLp 2 ![x_ang z, y_ang z] : Euc 2)‖ ≤ 1 / 2 := by
      have hsw : ‖(WithLp.toLp 2 ![z.1 1, z.1 0] : Euc 2)‖ = 1 := by
        have hsq : ‖(WithLp.toLp 2 ![z.1 1, z.1 0] : Euc 2)‖ ^ 2 = ‖(z.1 : Euc 2)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
          simp [Real.norm_eq_abs, sq_abs]; ring
        rw [norm_eq_one_of_boundaryS1] at hsq
        nlinarith [norm_nonneg (WithLp.toLp 2 ![z.1 1, z.1 0] : Euc 2)]
      have hsc : ‖((1 + ε_G) / 8 : ℝ) • (WithLp.toLp 2 ![z.1 1, z.1 0] : Euc 2)‖ = (1 + ε_G) / 8 := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith only [hεG_pos]), hsw, mul_one]
      have htri := norm_add_le (WithLp.toLp 2 ![x_ang z, y_ang z] - ((1 + ε_G) / 8 : ℝ) • WithLp.toLp 2 ![z.1 1, z.1 0])
        (((1 + ε_G) / 8 : ℝ) • WithLp.toLp 2 ![z.1 1, z.1 0])
      rw [sub_add_cancel, hsc] at htri; linarith only [htri, herr, hεG_r1, hr₁_le]
    have hx_le : |x_ang z| ≤ 1 / 2 := by
      have h0 := (PiLp.norm_apply_le (WithLp.toLp 2 ![x_ang z, y_ang z] : Euc 2) (0 : Fin 2)).trans hle_xy
      simpa [Real.norm_eq_abs] using h0
    have hy_le : |y_ang z| ≤ 1 / 2 := by
      have h1 := (PiLp.norm_apply_le (WithLp.toLp 2 ![x_ang z, y_ang z] : Euc 2) (1 : Fin 2)).trans hle_xy
      simpa [Real.norm_eq_abs] using h1
    have hne : x_ang z ^ 2 + y_ang z ^ 2 ≠ 0 := by
      have hgt := hπ_z_norm_gt z
      have hsq : ‖(WithLp.toLp 2 ![x_ang z, y_ang z] : Euc 2)‖ ^ 2 = x_ang z ^ 2 + y_ang z ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![x_ang z, y_ang z] : Euc 2)]
    exact ⟨⟨hz_lo (Set.mem_univ z), hz_hi (Set.mem_univ z)⟩, hx_le, hy_le, hne⟩
  · -- Exact boundary match `G.baseMap ((1 - s₀) • s31cNegOrthoS1, (1 + ε_G) • z) = torusMap jC (...)`:
    intro z
    have hz_in := hpt_Upull z
    refine ⟨hz_in.1, ?_⟩
    have hT := (hTinv_right _ hz_in.2.1).2
    have hq_rec := hGood_reconstruct (Ψ_raw (euc2ProdToEuc4 ((1 - s₀) • s31cNegOrthoS1.1, (1 + ε_G) • z.1))) hz_in.2.2
    have hpol_eq : ιPol ((s₀, 0), (1 + ε_G) • z.1) = euc2ProdToEuc4 ((1 - s₀) • s31cNegOrthoS1.1, (1 + ε_G) • z.1) := by
      simp [ιPol, rotAngle2D_zero]
    rw [← hT]; congr 1
    simpa [Ψ_raw, α_θ, x_ang, y_ang, r_rad, α_pol, π_pol, π_xy_q, hpol_eq] using hq_rec
  · -- Seam homotopy `H_seam` stays in `torusOpenDom`, avoids `K_ext`, `G.thickening`, `S1.T l`!
    intro τ z
    let rτ : ℝ := (1 - (τ : ℝ)) * r_rad z + (τ : ℝ) * r_hi
    let ατ : ℝ := (1 - (τ : ℝ)) * α_θ z
    have hrτ_ge : r_lo ≤ rτ := by
      have hz_ge : r_lo ≤ r_rad z := hz_lo (Set.mem_univ z)
      dsimp only [rτ]; nlinarith [τ.2.1, τ.2.2, hrlo_le_hi]
    have hrτ_le : rτ ≤ r_hi := by
      have hz_le : r_rad z ≤ r_hi := hz_hi (Set.mem_univ z)
      dsimp only [rτ]; nlinarith [τ.2.1, τ.2.2]
    have hατ_le : |ατ| ≤ δ_far / 8 := by
      dsimp only [ατ]; rw [abs_mul, abs_of_nonneg (by linarith [τ.2.2])]
      nlinarith [hα_z_lt z, τ.2.1, abs_nonneg (α_θ z)]
    have hfar_in : (if isB then
        torusThickMap (-(r2bUnitCircle (y_ang z) : Euc 2)) (rotAngle2D ατ s31cNegOrthoS1.1)
          (rτ • (-(r2bUnitCircle (x_ang z) : Euc 2)))
      else
        torusThickMap (rotAngle2D ατ s31cNegOrthoS1.1) (-(r2bUnitCircle (y_ang z) : Euc 2))
          (rτ • (r2bUnitCircle (x_ang z) : Euc 2))) ∈ Metric.thickening δ_far K_cyl_dom :=
      hTor_cyl_mem δ_far ατ (y_ang z) rτ (r2bUnitCircle (x_ang z)) (by linarith) (by linarith)
    have huc_b : ∀ a : ℝ, -4 < (r2bUnitCircle a : Euc 2) 0 ∧ -4 < (r2bUnitCircle a : Euc 2) 1 ∧
        -4 < (-(r2bUnitCircle a : Euc 2)) 0 ∧ -4 < (-(r2bUnitCircle a : Euc 2)) 1 := fun a => by
      have hc := abs_le.mp (Real.abs_cos_le_one a); have hs := abs_le.mp (Real.abs_sin_le_one a)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [r2bUnitCircle, rotAngle2D, torusBaseE0] <;> linarith only [hc.1, hc.2, hs.1, hs.2]
    have hrτ_b : ∀ (a : ℝ), -4 < (rτ • (r2bUnitCircle a : Euc 2)) 0 ∧ -4 < (rτ • (r2bUnitCircle a : Euc 2)) 1 ∧
        -4 < (rτ • (-(r2bUnitCircle a : Euc 2))) 0 ∧ -4 < (rτ • (-(r2bUnitCircle a : Euc 2))) 1 := fun a => by
      have hc := abs_le.mp (Real.abs_cos_le_one a); have hs := abs_le.mp (Real.abs_sin_le_one a)
      have hr2 : rτ ≤ 2 := by linarith only [hrτ_le, hrhi_le_eps, hεmax_le]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [r2bUnitCircle, rotAngle2D, torusBaseE0] <;> nlinarith only [hc.1, hc.2, hs.1, hs.2, hrlo_gt, hrτ_ge, hr2]
    let uY : BoundaryS1 := ⟨-(r2bUnitCircle (y_ang z) : Euc 2), by
      rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
    let uA : BoundaryS1 := ⟨rotAngle2D ατ s31cNegOrthoS1.1, by
      rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
    have hv_norm : ‖r2bTorusUnpackV (if isB then
        torusThickMap uY.1 uA.1 (rτ • (-(r2bUnitCircle (x_ang z) : Euc 2)))
      else
        torusThickMap uA.1 uY.1 (rτ • (r2bUnitCircle (x_ang z) : Euc 2)))‖ = rτ := by
      cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [(r2bTorusUnpack_torusThickMap (θ := uA) (φ := uY) (hrτ_b _).1 (hrτ_b _).2.1).2.1,
          norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]
      · simp only [↓reduceIte]
        rw [(r2bTorusUnpack_torusThickMap (θ := uY) (φ := uA) (hrτ_b _).2.2.1 (hrτ_b _).2.2.2).2.1,
          norm_smul, Real.norm_of_nonneg (by linarith), norm_neg, norm_eq_one_of_boundaryS1, mul_one]
    have hclr := hTor_pt_clear _ (Metric.thickening_mono (min_le_right _ _) _ hfar_in) (by rw [hv_norm]; linarith)
    refine ⟨hclr.1, hclr.2.1, ?_, hclr.2.2⟩
    intro hG
    obtain ⟨_, hπ_le⟩ := hG_avoid_crit _ hfar_in hG
    rw [hv_norm] at hπ_le
    -- Since `|x_ang z|, |y_ang z| ≤ 1/2 < π/2`, `π_xy_q zT = !₂[x_ang z, y_ang z]`!
    have hxy_le : |x_ang z| ≤ 1 / 2 ∧ |y_ang z| ≤ 1 / 2 := by
      have herr := hπ_z_err z
      have hsw : ‖(WithLp.toLp 2 ![z.1 1, z.1 0] : Euc 2)‖ = 1 := by
        have hsq : ‖(WithLp.toLp 2 ![z.1 1, z.1 0] : Euc 2)‖ ^ 2 = ‖(z.1 : Euc 2)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
          simp [Real.norm_eq_abs, sq_abs]; ring
        rw [norm_eq_one_of_boundaryS1] at hsq
        nlinarith [norm_nonneg (WithLp.toLp 2 ![z.1 1, z.1 0] : Euc 2)]
      have hsc : ‖((1 + ε_G) / 8 : ℝ) • (WithLp.toLp 2 ![z.1 1, z.1 0] : Euc 2)‖ = (1 + ε_G) / 8 := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith only [hεG_pos]), hsw, mul_one]
      have htri := norm_add_le (WithLp.toLp 2 ![x_ang z, y_ang z] - ((1 + ε_G) / 8 : ℝ) • WithLp.toLp 2 ![z.1 1, z.1 0])
        (((1 + ε_G) / 8 : ℝ) • WithLp.toLp 2 ![z.1 1, z.1 0])
      rw [sub_add_cancel, hsc] at htri
      have hle : ‖(WithLp.toLp 2 ![x_ang z, y_ang z] : Euc 2)‖ ≤ 1 / 2 := by linarith only [htri, herr, hεG_r1, hr₁_le]
      refine ⟨?_, ?_⟩
      · have h0 := (PiLp.norm_apply_le (WithLp.toLp 2 ![x_ang z, y_ang z] : Euc 2) (0 : Fin 2)).trans hle
        simpa [Real.norm_eq_abs] using h0
      · have h1 := (PiLp.norm_apply_le (WithLp.toLp 2 ![x_ang z, y_ang z] : Euc 2) (1 : Fin 2)).trans hle
        simpa [Real.norm_eq_abs] using h1
    have hπ_eq : π_xy_q (if isB then
        torusThickMap uY.1 uA.1 (rτ • (-(r2bUnitCircle (x_ang z) : Euc 2)))
      else
        torusThickMap uA.1 uY.1 (rτ • (r2bUnitCircle (x_ang z) : Euc 2))) =
        WithLp.toLp 2 ![x_ang z, y_ang z] := by
      have hpi2 : (1 / 2 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
      have hsinx : Real.arcsin (Real.sin (x_ang z)) = x_ang z :=
        Real.arcsin_sin (by linarith [(abs_le.mp hxy_le.1).1]) (by linarith [(abs_le.mp hxy_le.1).2])
      have hsiny : Real.arcsin (Real.sin (y_ang z)) = y_ang z :=
        Real.arcsin_sin (by linarith [(abs_le.mp hxy_le.2).1]) (by linarith [(abs_le.mp hxy_le.2).2])
      have hrc1 : ∀ a : ℝ, (r2bUnitCircle a : Euc 2) 1 = Real.sin a := fun a => by
        simp [r2bUnitCircle, rotAngle2D, torusBaseE0]
      cases isB
      · have hu := r2bTorusUnpack_torusThickMap (θ := uA) (φ := uY)
          (hrτ_b (x_ang z)).1 (hrτ_b (x_ang z)).2.1
        dsimp only [π_xy_q, x_q, y_q]; simp only [Bool.false_eq_true, ↓reduceIte, hu.2.1, hu.2.2.2]
        rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]
        ext k; fin_cases k
        · change Real.arcsin ((rτ * (r2bUnitCircle (x_ang z) : Euc 2) 1) / rτ) = _
          rw [hrc1, mul_div_cancel_left₀ _ (by linarith)]; exact hsinx
        · change Real.arcsin (-((uY : Euc 2) 1)) = _
          dsimp only [uY]; rw [PiLp.neg_apply, hrc1, neg_neg]; exact hsiny
      · have hu := r2bTorusUnpack_torusThickMap (θ := uY) (φ := uA)
          (hrτ_b (x_ang z)).2.2.1 (hrτ_b (x_ang z)).2.2.2
        dsimp only [π_xy_q, x_q, y_q]; simp only [↓reduceIte, hu.2.1, hu.2.2.1]
        rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_neg, norm_eq_one_of_boundaryS1, mul_one]
        ext k; fin_cases k
        · change Real.arcsin (-(rτ * (-(r2bUnitCircle (x_ang z) : Euc 2)) 1) / rτ) = _
          rw [PiLp.neg_apply, hrc1, mul_neg, neg_neg, mul_div_cancel_left₀ _ (by linarith)]; exact hsinx
        · change Real.arcsin (-((uY : Euc 2) 1)) = _
          dsimp only [uY]; rw [PiLp.neg_apply, hrc1, neg_neg]; exact hsiny
    rw [hπ_eq] at hπ_le
    have hgt := hπ_z_norm_gt z
    have hsq_le : rτ ^ 2 ≤ r_hi ^ 2 := by nlinarith
    have h1 : (4 * L_xy' / c₀) * (rτ ^ 2 - 1) ≤ (4 * L_xy' / c₀) * (r_hi ^ 2 - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  · -- Cylinder `F_cyl` at radius `r_hi`: stays in `torusOpenDom`, avoids `K_ext ∪ S1.T l`!
    intro w y
    have hfar_in := hTor_cyl_mem δ_far 0 y r_hi w (by linarith) (by simp; linarith)
    rw [rotAngle2D_zero] at hfar_in
    let uY : BoundaryS1 := ⟨-(r2bUnitCircle y : Euc 2), by
      rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
    have hrhi_b : -4 < (r_hi • w.1) 0 ∧ -4 < (r_hi • w.1) 1 ∧
        -4 < (r_hi • (-w.1)) 0 ∧ -4 < (r_hi • (-w.1)) 1 := by
      have hw0 := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le w.1 0).trans (norm_eq_one_of_boundaryS1 w).le)
      have hw1 := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le w.1 1).trans (norm_eq_one_of_boundaryS1 w).le)
      have hr2 : r_hi ≤ 2 := by linarith [hrhi_le_eps, hεmax_le]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> nlinarith
    have hv_norm : ‖r2bTorusUnpackV (if isB then torusThickMap uY.1 s31cNegOrthoS1.1 (r_hi • (-w.1))
        else torusThickMap s31cNegOrthoS1.1 uY.1 (r_hi • w.1))‖ = r_hi := by
      cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [(r2bTorusUnpack_torusThickMap (θ := s31cNegOrthoS1) (φ := uY) hrhi_b.1 hrhi_b.2.1).2.1,
          norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]
      · simp only [↓reduceIte]
        rw [(r2bTorusUnpack_torusThickMap (θ := uY) (φ := s31cNegOrthoS1) hrhi_b.2.2.1 hrhi_b.2.2.2).2.1,
          norm_smul, Real.norm_of_nonneg (by linarith), norm_neg, norm_eq_one_of_boundaryS1, mul_one]
    exact hTor_pt_clear _ (Metric.thickening_mono (min_le_right _ _) _ hfar_in) (by rw [hv_norm]; linarith)
  · -- Outward radial expansion at radius `r_hi` avoids `G.toThickened.thickening`!
    intro z τ hτ0 hτ1
    dsimp only
    intro hG
    let v : Euc 2 := ((1 - τ) + τ * (Real.pi / max |x_ang z| |y_ang z|)) • WithLp.toLp 2 ![x_ang z, y_ang z]
    have hfar_in := hTor_cyl_mem δ_far 0 (v 1) r_hi (r2bUnitCircle (v 0)) (by linarith) (by simp; linarith)
    rw [rotAngle2D_zero] at hfar_in
    obtain ⟨hGood_v, hπ_le⟩ := hG_avoid_crit _ hfar_in hG
    let uY : BoundaryS1 := ⟨-(r2bUnitCircle (v 1) : Euc 2), by
      rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
    have hrhi_b : ∀ a : ℝ, -4 < (r_hi • (r2bUnitCircle a : Euc 2)) 0 ∧ -4 < (r_hi • (r2bUnitCircle a : Euc 2)) 1 ∧
        -4 < (r_hi • (-(r2bUnitCircle a : Euc 2))) 0 ∧ -4 < (r_hi • (-(r2bUnitCircle a : Euc 2))) 1 := fun a => by
      have hc := abs_le.mp (Real.abs_cos_le_one a); have hs := abs_le.mp (Real.abs_sin_le_one a)
      have hr2 : r_hi ≤ 2 := by linarith only [hrhi_le_eps, hεmax_le]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [r2bUnitCircle, rotAngle2D, torusBaseE0] <;> nlinarith only [hc.1, hc.2, hs.1, hs.2, hrlo_gt, hrlo_le_hi, hr2]
    -- Check `|v 0| ≤ π`, `|v 1| ≤ π`, and scaling factor `lam_τ ≥ 1`!
    have hmax_pos : 0 < max |x_ang z| |y_ang z| := by
      have hgt := hπ_z_norm_gt z
      by_contra hle; push Not at hle
      have h0 : x_ang z = 0 := abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hle) (abs_nonneg _))
      have h1 : y_ang z = 0 := abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hle) (abs_nonneg _))
      have hz0 : (WithLp.toLp 2 ![x_ang z, y_ang z] : Euc 2) = 0 := by ext i; fin_cases i <;> assumption
      rw [hz0, norm_zero] at hgt; linarith
    have hmax_le_pi : max |x_ang z| |y_ang z| ≤ Real.pi := by
      have herr := hπ_z_err z
      have hsw : ‖(WithLp.toLp 2 ![z.1 1, z.1 0] : Euc 2)‖ = 1 := by
        have hsq : ‖(WithLp.toLp 2 ![z.1 1, z.1 0] : Euc 2)‖ ^ 2 = ‖(z.1 : Euc 2)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
          simp [Real.norm_eq_abs, sq_abs]; ring
        rw [norm_eq_one_of_boundaryS1] at hsq
        nlinarith [norm_nonneg (WithLp.toLp 2 ![z.1 1, z.1 0] : Euc 2)]
      have hsc : ‖((1 + ε_G) / 8 : ℝ) • (WithLp.toLp 2 ![z.1 1, z.1 0] : Euc 2)‖ = (1 + ε_G) / 8 := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith only [hεG_pos]), hsw, mul_one]
      have htri := norm_add_le (WithLp.toLp 2 ![x_ang z, y_ang z] - ((1 + ε_G) / 8 : ℝ) • WithLp.toLp 2 ![z.1 1, z.1 0])
        (((1 + ε_G) / 8 : ℝ) • WithLp.toLp 2 ![z.1 1, z.1 0])
      rw [sub_add_cancel, hsc] at htri
      have hle : ‖(WithLp.toLp 2 ![x_ang z, y_ang z] : Euc 2)‖ ≤ 1 / 2 := by linarith only [htri, herr, hεG_r1, hr₁_le]
      have hx_le : |x_ang z| ≤ 1 / 2 := by
        have h0 := (PiLp.norm_apply_le (WithLp.toLp 2 ![x_ang z, y_ang z] : Euc 2) (0 : Fin 2)).trans hle
        simpa [Real.norm_eq_abs] using h0
      have hy_le : |y_ang z| ≤ 1 / 2 := by
        have h1 := (PiLp.norm_apply_le (WithLp.toLp 2 ![x_ang z, y_ang z] : Euc 2) (1 : Fin 2)).trans hle
        simpa [Real.norm_eq_abs] using h1
      exact max_le (hx_le.trans (by linarith only [Real.two_le_pi])) (hy_le.trans (by linarith only [Real.two_le_pi]))
    have hlam_ge1 : 1 ≤ (1 - τ) + τ * (Real.pi / max |x_ang z| |y_ang z|) := by
      have : 1 ≤ Real.pi / max |x_ang z| |y_ang z| := (one_le_div hmax_pos).mpr hmax_le_pi
      nlinarith
    have hlam_le : (1 - τ) + τ * (Real.pi / max |x_ang z| |y_ang z|) ≤ Real.pi / max |x_ang z| |y_ang z| := by
      have : 1 ≤ Real.pi / max |x_ang z| |y_ang z| := (one_le_div hmax_pos).mpr hmax_le_pi
      nlinarith
    have hv0_le_pi : |v 0| ≤ Real.pi := by
      change |((1 - τ) + τ * (Real.pi / max |x_ang z| |y_ang z|)) * x_ang z| ≤ Real.pi
      rw [abs_mul, abs_of_nonneg (by linarith)]
      calc _ ≤ (Real.pi / max |x_ang z| |y_ang z|) * |x_ang z| :=
            mul_le_mul_of_nonneg_right hlam_le (abs_nonneg _)
        _ ≤ (Real.pi / max |x_ang z| |y_ang z|) * max |x_ang z| |y_ang z| :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (div_nonneg Real.pi_pos.le hmax_pos.le)
        _ = Real.pi := div_mul_cancel₀ _ hmax_pos.ne'
    have hv1_le_pi : |v 1| ≤ Real.pi := by
      change |((1 - τ) + τ * (Real.pi / max |x_ang z| |y_ang z|)) * y_ang z| ≤ Real.pi
      rw [abs_mul, abs_of_nonneg (by linarith)]
      calc _ ≤ (Real.pi / max |x_ang z| |y_ang z|) * |y_ang z| :=
            mul_le_mul_of_nonneg_right hlam_le (abs_nonneg _)
        _ ≤ (Real.pi / max |x_ang z| |y_ang z|) * max |x_ang z| |y_ang z| :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg Real.pi_pos.le hmax_pos.le)
        _ = Real.pi := div_mul_cancel₀ _ hmax_pos.ne'
    -- `GoodUnpack` forces `Real.cos (v 0) > 0` and `Real.cos (v 1) > 0`, hence `|v 0|, |v 1| < π / 2`,
    -- so `π_xy_q` recovers `v` literally!
    have hcos_lt_pi2 : ∀ a : ℝ, |a| ≤ Real.pi → 0 < Real.cos a → |a| ≤ Real.pi / 2 := fun a ha hca => by
      by_contra hlt; push Not at hlt
      rcases le_or_gt 0 a with ha0 | ha0
      · rw [abs_of_nonneg ha0] at ha hlt
        have hnc : Real.cos a ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hlt.le (by linarith)
        linarith
      · rw [abs_of_neg ha0] at ha hlt
        have hnc : Real.cos (-a) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hlt.le (by linarith)
        rw [Real.cos_neg] at hnc; linarith
    have hrc0 : ∀ a : ℝ, (r2bUnitCircle a : Euc 2) 0 = Real.cos a := fun a => by
      simp [r2bUnitCircle, rotAngle2D, torusBaseE0]
    have hrc1 : ∀ a : ℝ, (r2bUnitCircle a : Euc 2) 1 = Real.sin a := fun a => by
      simp [r2bUnitCircle, rotAngle2D, torusBaseE0]
    have hrhi_pos : 0 < r_hi := by linarith only [hrlo_gt, hrlo_le_hi]
    have hπ_v_eq : π_xy_q (if isB then torusThickMap uY.1 s31cNegOrthoS1.1 (r_hi • (-(r2bUnitCircle (v 0) : Euc 2)))
        else torusThickMap s31cNegOrthoS1.1 uY.1 (r_hi • (r2bUnitCircle (v 0) : Euc 2))) = v ∧
        ‖r2bTorusUnpackV (if isB then torusThickMap uY.1 s31cNegOrthoS1.1 (r_hi • (-(r2bUnitCircle (v 0) : Euc 2)))
        else torusThickMap s31cNegOrthoS1.1 uY.1 (r_hi • (r2bUnitCircle (v 0) : Euc 2)))‖ = r_hi := by
      cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hu := r2bTorusUnpack_torusThickMap (θ := s31cNegOrthoS1) (φ := uY) (hrhi_b (v 0)).1 (hrhi_b (v 0)).2.1
        have hcv0 : 0 < Real.cos (v 0) := by
          rcases hGood_v.2.2.1 with ⟨h, _⟩ | ⟨_, h⟩
          · simp only [Bool.false_eq_true, ↓reduceIte] at h
            rw [hu.2.1, PiLp.smul_apply, smul_eq_mul, hrc0] at h
            exact (mul_pos_iff_of_pos_left hrhi_pos).mp h
          · cases h
        have hcv1 : 0 < Real.cos (v 1) := by
          have h := hGood_v.2.2.2.1.2; simp only [Bool.false_eq_true, ↓reduceIte] at h
          rw [hu.2.2.2] at h
          change -(r2bUnitCircle (v 1) : Euc 2) 0 < 0 at h
          rw [hrc0] at h; linarith only [h]
        have hv0_p2 := abs_le.mp (hcos_lt_pi2 (v 0) hv0_le_pi hcv0)
        have hv1_p2 := abs_le.mp (hcos_lt_pi2 (v 1) hv1_le_pi hcv1)
        refine ⟨?_, ?_⟩
        · dsimp only [π_xy_q, x_q, y_q]; simp only [Bool.false_eq_true, ↓reduceIte, hu.2.1, hu.2.2.2]
          rw [norm_smul, Real.norm_of_nonneg hrhi_pos.le, norm_eq_one_of_boundaryS1, mul_one]
          ext k; fin_cases k
          · change Real.arcsin ((r_hi • (r2bUnitCircle (v 0) : Euc 2)) 1 / r_hi) = v 0
            rw [PiLp.smul_apply, smul_eq_mul, hrc1, mul_div_cancel_left₀ _ hrhi_pos.ne']
            exact Real.arcsin_sin hv0_p2.1 hv0_p2.2
          · change Real.arcsin (-(uY.1 1)) = v 1
            have huY1 : uY.1 1 = -Real.sin (v 1) := by change -(r2bUnitCircle (v 1) : Euc 2) 1 = _; rw [hrc1]
            rw [huY1, neg_neg]; exact Real.arcsin_sin hv1_p2.1 hv1_p2.2
        · rw [hu.2.1, norm_smul, Real.norm_of_nonneg hrhi_pos.le, norm_eq_one_of_boundaryS1, mul_one]
      · simp only [↓reduceIte]
        have hu := r2bTorusUnpack_torusThickMap (θ := uY) (φ := s31cNegOrthoS1) (hrhi_b (v 0)).2.2.1 (hrhi_b (v 0)).2.2.2
        have hcv0 : 0 < Real.cos (v 0) := by
          rcases hGood_v.2.2.1 with ⟨_, h⟩ | ⟨h, _⟩
          · cases h
          · simp only [↓reduceIte] at h
            rw [hu.2.1, PiLp.smul_apply, smul_eq_mul, PiLp.neg_apply, hrc0] at h
            have h' : 0 < r_hi * Real.cos (v 0) := by linarith only [h]
            exact (mul_pos_iff_of_pos_left hrhi_pos).mp h'
        have hcv1 : 0 < Real.cos (v 1) := by
          have h := hGood_v.2.2.2.1.2; simp only [↓reduceIte] at h
          rw [hu.2.2.1] at h
          change -(r2bUnitCircle (v 1) : Euc 2) 0 < 0 at h
          rw [hrc0] at h; linarith only [h]
        have hv0_p2 := abs_le.mp (hcos_lt_pi2 (v 0) hv0_le_pi hcv0)
        have hv1_p2 := abs_le.mp (hcos_lt_pi2 (v 1) hv1_le_pi hcv1)
        refine ⟨?_, ?_⟩
        · dsimp only [π_xy_q, x_q, y_q]; simp only [↓reduceIte, hu.2.1, hu.2.2.1]
          rw [norm_smul, Real.norm_of_nonneg hrhi_pos.le, norm_neg, norm_eq_one_of_boundaryS1, mul_one]
          ext k; fin_cases k
          · change Real.arcsin (-((r_hi • (-(r2bUnitCircle (v 0) : Euc 2))) 1) / r_hi) = v 0
            rw [PiLp.smul_apply, smul_eq_mul, PiLp.neg_apply, hrc1, mul_neg, neg_neg,
              mul_div_cancel_left₀ _ hrhi_pos.ne']
            exact Real.arcsin_sin hv0_p2.1 hv0_p2.2
          · change Real.arcsin (-(uY.1 1)) = v 1
            have huY1 : uY.1 1 = -Real.sin (v 1) := by change -(r2bUnitCircle (v 1) : Euc 2) 1 = _; rw [hrc1]
            rw [huY1, neg_neg]; exact Real.arcsin_sin hv1_p2.1 hv1_p2.2
        · rw [hu.2.1, norm_smul, Real.norm_of_nonneg hrhi_pos.le, norm_neg, norm_eq_one_of_boundaryS1, mul_one]
    rw [hπ_v_eq.1, hπ_v_eq.2] at hπ_le
    have hv_norm_ge : ‖(WithLp.toLp 2 ![x_ang z, y_ang z] : Euc 2)‖ ≤ ‖v‖ := by
      dsimp only [v]; rw [norm_smul, Real.norm_of_nonneg (by linarith only [hlam_ge1])]
      nlinarith only [hlam_ge1, norm_nonneg (WithLp.toLp 2 ![x_ang z, y_ang z] : Euc 2)]
    linarith only [hπ_le, hv_norm_ge, hπ_z_norm_gt z, hG_upper_lt]
  · -- Backline `{r2bUnitCircle π} × [-π, π]` at radius `r_hi` avoids `G.toThickened.thickening`!
    intro y _
    dsimp only
    intro hG
    have hrc0_pi : (r2bUnitCircle Real.pi : Euc 2) 0 = -1 := by
      simp [r2bUnitCircle, rotAngle2D, torusBaseE0]
    have hrhi_pos : 0 < r_hi := by linarith only [hrlo_gt, hrlo_le_hi]
    have hfar_in := hTor_cyl_mem δ_far 0 y r_hi (r2bUnitCircle Real.pi) (by linarith) (by simp; linarith)
    rw [rotAngle2D_zero] at hfar_in
    obtain ⟨hGood_pi, _⟩ := hG_avoid_crit _ hfar_in hG
    let uY : BoundaryS1 := ⟨-(r2bUnitCircle y : Euc 2), by
      rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
    have hrhi_b : -4 < (r_hi • (r2bUnitCircle Real.pi : Euc 2)) 0 ∧ -4 < (r_hi • (r2bUnitCircle Real.pi : Euc 2)) 1 ∧
        -4 < (r_hi • (-(r2bUnitCircle Real.pi : Euc 2))) 0 ∧ -4 < (r_hi • (-(r2bUnitCircle Real.pi : Euc 2))) 1 := by
      have hr2 : r_hi ≤ 2 := by linarith only [hrhi_le_eps, hεmax_le]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [r2bUnitCircle, rotAngle2D, torusBaseE0] <;> linarith only [hrlo_gt, hrlo_le_hi, hr2]
    cases isB
    · have hu := r2bTorusUnpack_torusThickMap (θ := s31cNegOrthoS1) (φ := uY) hrhi_b.1 hrhi_b.2.1
      rcases hGood_pi.2.2.1 with ⟨h, _⟩ | ⟨_, h⟩
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        rw [hu.2.1, PiLp.smul_apply, smul_eq_mul, hrc0_pi] at h; linarith only [h, hrhi_pos]
      · cases h
    · have hu := r2bTorusUnpack_torusThickMap (θ := uY) (φ := s31cNegOrthoS1) hrhi_b.2.2.1 hrhi_b.2.2.2
      rcases hGood_pi.2.2.1 with ⟨_, h⟩ | ⟨h, _⟩
      · cases h
      · simp only [↓reduceIte] at h
        rw [hu.2.1, PiLp.smul_apply, smul_eq_mul, PiLp.neg_apply, hrc0_pi] at h; linarith only [h, hrhi_pos]
  · -- `|(r2bUnitCircle θ₀ : Euc 2) 1| ≤ 1 / 8`:
    have herr0 := (PiLp.norm_apply_le (WithLp.toLp 2 ![x_ang (r2bUnitCircle θ₀),
      y_ang (r2bUnitCircle θ₀)] - ((1 + ε_G) / 8 : ℝ) •
      WithLp.toLp 2 ![(r2bUnitCircle θ₀ : Euc 2) 1, (r2bUnitCircle θ₀ : Euc 2) 0])
      (0 : Fin 2)).trans (hπ_z_err (r2bUnitCircle θ₀))
    rw [Real.norm_eq_abs] at herr0
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      hθ₀_zero, zero_sub, abs_neg, abs_mul, abs_of_pos (by linarith only [hεG_pos] : (0 : ℝ) < (1 + ε_G) / 8)] at herr0
    have hε_le : ε_G ≤ 1 / 64 := by dsimp only [ε_G]; nlinarith only [ht₀_pos, ht₀_18]
    nlinarith only [herr0, hεG_pos, hε_le, abs_nonneg ((r2bUnitCircle θ₀ : Euc 2) 1)]
  · -- Radial ramp `r' ∈ (0, ε_G]` at `(1 - s₀) • s31cNegOrthoS1`:
    intro r' hr'0 hr'le z
    dsimp only
    let zB : Euc4 := euc2ProdToEuc4 ((1 - s₀) • s31cNegOrthoS1.1, (1 + r') • z.1)
    have hr'_r1 : r' ≤ r₁ := hr'le.trans hεG_r1
    have hpt' : ((s₀, (0 : ℝ)), (1 + r') • z.1) ∈ K₁ :=
      ⟨⟨⟨hs₀_pos.le, hs₀_r1⟩, ⟨by linarith, hr₁_pos.le⟩⟩, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)⟩
    have hzB_Upull : zB ∈ U_pull := by
      have h := hK₁_sub hpt'; simpa [U_pol, ιPol, rotAngle2D_zero, zB] using h
    have hpol_eq : ιPol ((s₀, 0), (1 + r') • z.1) = zB := by simp [ιPol, rotAngle2D_zero, zB]
    let r_t : ℝ := ‖r2bTorusUnpackV (Ψ_raw zB)‖
    let α_t : ℝ := α_pol ((s₀, 0), (1 + r') • z.1)
    let x_t : ℝ := (π_pol ((s₀, 0), (1 + r') • z.1)) 0
    let y_t : ℝ := (π_pol ((s₀, 0), (1 + r') • z.1)) 1
    have hR1 := hR_s_bounds s₀ 0 ((1 + r') • z.1) ⟨hs₀_pos.le, hs₀_r1⟩ ⟨by linarith, hr₁_pos.le⟩
      (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)
    have hR2 := abs_le.mp (hR_eps_taylor z r' hr'0.le hr'_r1)
    have hReq : R_pol ((s₀, 0), (1 + r') • z.1) = r_t ^ 2 := by dsimp only [r_t, R_pol]; rw [hpol_eq]
    have hMR2_t : M_R2' * t₀ ≤ c₀ / 4 := by
      have h3 : B_all * t₀ ≤ c₀ / 4 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * B_all)).mp ht₀_c0; linarith only [this]
      nlinarith only [h3, hMR2'_le, ht₀_pos]
    have hrt_sq_lb : 1 + (c₀ / 4) * s₀ ≤ r_t ^ 2 := by
      have hr'2 : M_R2' * r' ^ 2 ≤ (c₀ / 4) * s₀ := by
        have hsq : r' ^ 2 ≤ ε_G ^ 2 := by nlinarith only [hr'0, hr'le]
        have hεsq : ε_G ^ 2 = t₀ * s₀ := by change (t₀ ^ 2) ^ 2 = t₀ * t₀ ^ 3; ring
        have h1 : M_R2' * ε_G ^ 2 ≤ (c₀ / 4) * s₀ := by
          rw [hεsq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hMR2_t hs₀_pos.le
        exact (mul_le_mul_of_nonneg_left hsq hMR2'_pos.le).trans h1
      rw [← hReq]
      linarith only [hR1.1, hR2.1, hr'2]
    have hrt_sq_ub : r_t ^ 2 - 1 ≤ (M_s' + M_R2') * s₀ := by
      have hr'2_le : r' ^ 2 ≤ s₀ := by
        have hsq : r' ^ 2 ≤ ε_G ^ 2 := by nlinarith only [hr'0, hr'le]
        have hεsq : ε_G ^ 2 = t₀ * s₀ := by change (t₀ ^ 2) ^ 2 = t₀ * t₀ ^ 3; ring
        have hε2 : ε_G ^ 2 ≤ s₀ := by rw [hεsq]; nlinarith only [hs₀_pos, ht₀_le1]
        exact hsq.trans hε2
      have hmul : M_R2' * r' ^ 2 ≤ M_R2' * s₀ := mul_le_mul_of_nonneg_left hr'2_le hMR2'_pos.le
      rw [← hReq]
      linarith only [hR1.2, hR2.2, hmul]
    have hrt_gt1 : 1 < r_t := by
      have hnn : 0 ≤ r_t := norm_nonneg _
      have hpos_prod : 0 < (c₀ / 4) * s₀ := mul_pos (by positivity) hs₀_pos
      nlinarith only [hrt_sq_lb, hnn, hpos_prod]
    have hrt_le_min : r_t ≤ 1 + min ε_max (δ_far / 4) := by
      have h3 : (M_s' + M_R2') * s₀ ≤ min ε_max (δ_far / 4) := by
        have h4 : (2 * B_all) * t₀ ≤ min ε_max (δ_far / 4) := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * B_all)).mp ht₀_eps; linarith only [this]
        have hs_le_t : s₀ ≤ t₀ := hs₀_le_εG.trans hεG_le_t
        nlinarith only [hMs'_le, hMR2'_le, hBall_pos, hs₀_pos, h4, hs_le_t]
      have hdif : r_t - 1 ≤ r_t ^ 2 - 1 := by nlinarith only [hrt_gt1]
      linarith only [hdif, hrt_sq_ub, h3]
    have hαt_le : |α_t| ≤ δ_far / 8 := by
      have h1 := hα_lip z s₀ r' hs₀_pos.le hs₀_r1 hr'0.le hr'_r1
      have h2 : 16 * B_all * t₀ ≤ δ_far := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * B_all)).mp ht₀_alf; linarith only [this]
      have hse : s₀ + r' ≤ 2 * t₀ := by linarith only [hs₀_le_εG, hεG_le_t, hr'le]
      have h3 : L_α' * (s₀ + r') ≤ B_all * (2 * t₀) := by nlinarith only [hLα'_le, hBall_pos, hs₀_pos, hr'0, hse]
      exact h1.trans (by linarith only [h2, h3])
    have hGeq : G.baseMap zB = (S1.t l).torusMap jC (if isB then
        torusThickMap (-(r2bUnitCircle y_t : Euc 2)) (rotAngle2D α_t s31cNegOrthoS1.1)
          (r_t • (-(r2bUnitCircle x_t : Euc 2)))
      else
        torusThickMap (rotAngle2D α_t s31cNegOrthoS1.1) (-(r2bUnitCircle y_t : Euc 2))
          (r_t • (r2bUnitCircle x_t : Euc 2))) := by
      have hT := (hTinv_right _ hzB_Upull.2.1).2
      have hq_rec := hGood_reconstruct (Ψ_raw zB) hzB_Upull.2.2
      rw [← hT]; congr 1
      simpa [Ψ_raw, r_t, α_t, x_t, y_t, α_pol, π_pol, π_xy_q, hpol_eq] using hq_rec
    have hfar_in := hTor_cyl_mem δ_far α_t y_t r_t (r2bUnitCircle x_t) hrt_gt1.le (by
      have h1 : r_t ≤ 1 + δ_far / 4 := hrt_le_min.trans (by linarith only [min_le_right ε_max (δ_far / 4)])
      linarith only [h1, hαt_le, hδfar0])
    have hpt_clr := hTor_pt_clear _ (Metric.thickening_mono (min_le_right _ _) _ hfar_in) (by
      have hr2 : r_t ≤ 2 := by linarith only [hrt_le_min, min_le_left ε_max (δ_far / 4), hεmax_le]
      have hc := abs_le.mp (Real.abs_cos_le_one x_t); have hs := abs_le.mp (Real.abs_sin_le_one x_t)
      have hb : -4 < (r_t • (r2bUnitCircle x_t : Euc 2)) 0 ∧ -4 < (r_t • (r2bUnitCircle x_t : Euc 2)) 1 ∧
          -4 < (r_t • (-(r2bUnitCircle x_t : Euc 2))) 0 ∧ -4 < (r_t • (-(r2bUnitCircle x_t : Euc 2))) 1 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [r2bUnitCircle, rotAngle2D, torusBaseE0] <;>
          nlinarith only [hrt_gt1, hr2, hc.1, hc.2, hs.1, hs.2]
      let uY : BoundaryS1 := ⟨-(r2bUnitCircle y_t : Euc 2), by
        rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
      let uA : BoundaryS1 := ⟨rotAngle2D α_t s31cNegOrthoS1.1, by
        rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
      cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [(r2bTorusUnpack_torusThickMap (θ := uA) (φ := uY) hb.1 hb.2.1).2.1,
          norm_smul, Real.norm_of_nonneg (by linarith only [hrt_gt1]), norm_eq_one_of_boundaryS1, mul_one]; exact hrt_gt1
      · simp only [↓reduceIte]
        rw [(r2bTorusUnpack_torusThickMap (θ := uY) (φ := uA) hb.2.2.1 hb.2.2.2).2.1,
          norm_smul, Real.norm_of_nonneg (by linarith only [hrt_gt1]), norm_neg, norm_eq_one_of_boundaryS1, mul_one]; exact hrt_gt1)
    have hzB_nG : G.baseMap zB ∉ G.toThickened.thickening := by
      let zB0 : Euc4 := euc2ProdToEuc4 ((1 - s₀) • s31cNegOrthoS1.1, z.1)
      have hzB0_ann : zB0 ∈ K_Gann := by
        refine ⟨((1 - s₀) • s31cNegOrthoS1.1, z.1), ⟨⟨?_, ?_⟩, mem_closedBall_zero_iff.mpr (norm_eq_one_of_boundaryS1 z).le⟩, rfl⟩
        · rw [norm_smul, Real.norm_of_nonneg (by linarith only [hs₀_le_εG, hεG_le_t, ht₀_18]),
            norm_eq_one_of_boundaryS1, mul_one]
          linarith only [hs₀_le_εG, hεG_le_t, ht₀_18]
        · rw [norm_smul, Real.norm_of_nonneg (by linarith only [hs₀_le_εG, hεG_le_t, ht₀_18]),
            norm_eq_one_of_boundaryS1, mul_one]
          linarith only [hs₀_pos]
      have hdist_zB : dist zB zB0 = r' := by
        rw [dist_eq_norm]
        have hsub : zB - zB0 = euc2ProdToEuc4 (0, r' • z.1) := by
          ext k; fin_cases k <;> (simp [zB, zB0, euc2ProdToEuc4]; try ring)
        have hsq : ‖euc2ProdToEuc4 (0, r' • z.1)‖ ^ 2 = r' ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          have hzn : ‖(z.1 : Euc 2)‖ ^ 2 = 1 := by rw [norm_eq_one_of_boundaryS1]; norm_num
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hzn
          simp only [euc2ProdToEuc4, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, PiLp.smul_apply, smul_eq_mul,
            Real.norm_eq_abs, sq_abs] at hzn ⊢
          calc (0 : ℝ) ^ 2 + 0 ^ 2 + (r' * z.1 0) ^ 2 + (r' * z.1 1) ^ 2
              = r' ^ 2 * ((z.1 0) ^ 2 + (z.1 1) ^ 2) := by ring
            _ = r' ^ 2 := by rw [hzn, mul_one]
        rw [hsub]; nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (0, r' • z.1)), hr'0]
      have hzB_inj : zB ∈ Metric.thickening r_Ginj K_Gbase :=
        Metric.mem_thickening_iff.mpr ⟨zB0, hKGann_sub_base hzB0_ann, by
          rw [hdist_zB]; linarith only [hr'le, hεG_le_t, ht₀_Ginj, hrGinj0]⟩
      have hzB_tor : zB ∈ Metric.thickening r_Gtor K_Gann :=
        Metric.mem_thickening_iff.mpr ⟨zB0, hzB0_ann, by
          rw [hdist_zB]; linarith only [hr'le, hεG_le_t, ht₀_Gtor, hrGtor0]⟩
      rw [G.thickening_eq]
      rintro (⟨w, hw, hEq⟩ | hT)
      · have hzw : zB = w := hrGinj_inj hzB_inj (Metric.self_subset_thickening hrGinj0 _ hw) hEq.symm
        rcases hw with ⟨p, _, rfl⟩
        have h1 : euc4SndCLM zB = p.2.1 := by
          have := congrArg euc4SndCLM hzw
          simpa [handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
        have h2 : ‖euc4SndCLM zB‖ = 1 + r' := by
          have : euc4SndCLM zB = (1 + r') • z.1 := by simp [zB, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
          rw [this, norm_smul, Real.norm_of_nonneg (by linarith only [hr'0]), norm_eq_one_of_boundaryS1, mul_one]
        linarith only [h2, hr'0, h1 ▸ mem_closedBall_zero_iff.mp p.2.2]
      · exact (hrGtor_sub hzB_tor).2 hT
    refine ⟨hzB_Upull.1, by rw [hGeq]; exact hpt_clr.2.1, hzB_nG, by rw [hGeq]; exact hpt_clr.2.2, fun hz1 => ?_⟩
    have hπ_err' : ‖WithLp.toLp 2 ![x_t, y_t] - ((1 + r') / 8 : ℝ) • WithLp.toLp 2 ![z.1 1, z.1 0]‖ ≤ ε_G / 32 := by
      have h1 := hπ_s_lip s₀ 0 ((1 + r') • z.1) ⟨hs₀_pos.le, hs₀_r1⟩ ⟨by linarith only [hr₁_pos], hr₁_pos.le⟩
        (by rw [norm_smul, Real.norm_of_nonneg (by linarith only [hr'0]), norm_eq_one_of_boundaryS1, mul_one]; linarith only [hr'_r1])
      have h2 := hπ_eps_taylor z r' hr'0.le hr'_r1
      have hEq_v : (WithLp.toLp 2 ![x_t, y_t] : Euc 2) = π_pol ((s₀, 0), (1 + r') • z.1) := by
        ext k; fin_cases k <;> rfl
      rw [hEq_v]
      have htri : ‖π_pol ((s₀, 0), (1 + r') • z.1) - ((1 + r') / 8 : ℝ) • WithLp.toLp 2 ![z.1 1, z.1 0]‖ ≤
          ‖π_pol ((s₀, 0), (1 + r') • z.1) - π_pol ((0, 0), (1 + r') • z.1)‖ +
          ‖π_pol ((0, 0), (1 + r') • z.1) - ((1 + r') / 8 : ℝ) • WithLp.toLp 2 ![z.1 1, z.1 0]‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le
          (π_pol ((s₀, 0), (1 + r') • z.1) - π_pol ((0, 0), (1 + r') • z.1))
          (π_pol ((0, 0), (1 + r') • z.1) - ((1 + r') / 8 : ℝ) • WithLp.toLp 2 ![z.1 1, z.1 0])
      have hsum : 2 * L_xy' * s₀ + 2 * M_xy2' * r' ^ 2 ≤ ε_G / 32 := by
        have hBt : 128 * B_all * t₀ ≤ 1 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 128 * B_all)).mp ht₀_xy; linarith only [this]
        have hs_eq : s₀ = t₀ * ε_G := by dsimp only [s₀, ε_G]; ring
        have hr'2_le : r' ^ 2 ≤ t₀ * ε_G := by
          have hsq : r' ^ 2 ≤ ε_G ^ 2 := by nlinarith only [hr'0, hr'le]
          have hεsq : ε_G ^ 2 = t₀ ^ 2 * ε_G := by change (t₀ ^ 2) ^ 2 = t₀ ^ 2 * t₀ ^ 2; ring
          have h2' : ε_G ^ 2 ≤ t₀ * ε_G := by rw [hεsq]; nlinarith only [ht₀_pos, ht₀_le1, hεG_pos]
          exact hsq.trans h2'
        have hte_pos : 0 < t₀ * ε_G := mul_pos ht₀_pos hεG_pos
        have hm1 : 2 * L_xy' * s₀ ≤ 2 * B_all * (t₀ * ε_G) := by
          rw [hs_eq]; nlinarith only [hLxy'_le, hte_pos]
        have hm2 : 2 * M_xy2' * r' ^ 2 ≤ 2 * B_all * (t₀ * ε_G) := by
          have ha : M_xy2' * r' ^ 2 ≤ M_xy2' * (t₀ * ε_G) := mul_le_mul_of_nonneg_left hr'2_le hMxy2'_pos.le
          have hb : M_xy2' * (t₀ * ε_G) ≤ B_all * (t₀ * ε_G) := mul_le_mul_of_nonneg_right hMxy2'_le hte_pos.le
          linarith only [ha, hb]
        nlinarith only [hm1, hm2, hBt, hεG_pos]
      linarith only [htri, h1, h2, hsum]
    have hε_le : ε_G ≤ 1 / 64 := by dsimp only [ε_G]; nlinarith only [ht₀_pos, ht₀_18]
    have hx_t_le : |x_t| ≤ 1 / 4 := by
      have h0 := (PiLp.norm_apply_le _ (0 : Fin 2)).trans hπ_err'
      rw [Real.norm_eq_abs] at h0
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h0
      have hb := abs_sub_abs_le_abs_sub x_t (((1 + r') / 8 : ℝ) * z.1 1)
      rw [abs_mul, abs_of_pos (by linarith only [hr'0] : (0 : ℝ) < (1 + r') / 8)] at hb
      have hterm : ((1 + r') / 8 : ℝ) * |z.1 1| ≤ ((1 + 1 / 64) / 8 : ℝ) * (1 / 4) := by
        nlinarith only [hr'0, hr'le, hε_le, hz1, abs_nonneg (z.1 1)]
      linarith only [h0, hb, hterm, hε_le]
    have hy_t_le : |y_t| ≤ 1 / 2 := by
      have h1 : |y_t - ((1 + r') / 8 : ℝ) * z.1 0| ≤ ε_G / 32 := by
        have h1' := (PiLp.norm_apply_le _ (1 : Fin 2)).trans hπ_err'
        rw [Real.norm_eq_abs] at h1'
        simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using h1'
      have hb := abs_sub_abs_le_abs_sub y_t (((1 + r') / 8 : ℝ) * z.1 0)
      rw [abs_mul, abs_of_pos (by linarith only [hr'0] : (0 : ℝ) < (1 + r') / 8)] at hb
      have hz0 : |z.1 0| ≤ 1 := by simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 z] using PiLp.norm_apply_le z.1 0
      have hterm : ((1 + r') / 8 : ℝ) * |z.1 0| ≤ ((1 + 1 / 64) / 8 : ℝ) * 1 := by
        nlinarith only [hr'0, hr'le, hε_le, hz0, abs_nonneg (z.1 0)]
      linarith only [h1, hb, hterm, hε_le]
    exact ⟨r_t, α_t, x_t, y_t, hrt_gt1, hrt_le_min.trans (by linarith [min_le_left ε_max (δ_far / 4)]),
      hx_t_le, hy_t_le, hpt_clr.1, hGeq⟩

end Stage2SeamTaylorExit

/-! ## Section 4: Stage-2 Anchor Seam Vertical-Corridor Commutator Cap on `r2bUnitSq` -/

section Stage2BaseSeamCorridorCap

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 1200000 in
/-- **Stage-2 Base-Seam Vertical-Corridor Commutator Cap (`s31c_stage2_base_seam_corridor_cap_sq`)**:
Given ANY Stage-2 smooth surface stage `G` attached to `basisA j` (`isB = false`) or `basisB j`
(`isB = true`) of `(S1.T l).stage`, closed obstacles `K_avoid, K_MB` disjoint from the `K_cyl_dom`
cylinder slice, a Stage-1 meridian cap provider `hDμ_exists`, and a `K_bB`-corridor provider `hCor_exists`:
constructs `s₀ ∈ (0, 1/4)`, `ε_G ∈ (0, 1/4)`, rotation angle `θ_rot`, and a continuous map
`C_anc : Euc 2 → M` on `r2bUnitSq = [-1, 1]²` such that:
1. On `u ∈ r2bUnitSqBdry`, `C_anc u = G.baseMap ((1 - s₀) • s31cNegOrthoS1, (1 + ε_G) • rotAngle2D θ_rot (r2bProjS1 u))`.
2. `C_anc '' r2bUnitSq` is **100% DISJOINT** from `K_avoid ∪ G.toThickened.thickening ∪ (S1.T l).stage.toThickened.thickening`.
3. **Internal Vertical Corridor (`R2B_05A` / `03D2C`)**:
   `∀ u ∈ r2bUnitSq, C_anc u ∈ K_MB → ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), C_anc !₂[u 0, v'] ∉ K_bB`! -/
theorem s31c_stage2_base_seam_corridor_cap_sq
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) (isB : Bool)
    (G : SmoothModelSurfaceStage4D
      (if isB then (S1.T l).stage.toThickened.basisB j else (S1.T l).stage.toThickened.basisA j))
    (hSeam : G.toThickened.thickening ∩ (S1.T l).stage.toThickened.thickening =
      Set.range (if isB then (S1.T l).stage.toThickened.basisB j else (S1.T l).stage.toThickened.basisA j).map)
    {ε_max : ℝ} (hεmax0 : 0 < ε_max) (hεmax_le : ε_max ≤ 1 / 8)
    {K_avoid K_bB K_MB : Set M}
    (hKavoid_cl : IsClosed K_avoid) (hKMB_cl : IsClosed K_MB)
    (hKcyl_disj : Disjoint
      ((S1.t l).torusMap j ''
        ((fun p : BoundaryS1 × ClosedD2 =>
          if isB then torusThickMap p.1.1 s31cNegOrthoS1.1 p.2.1
          else torusThickMap s31cNegOrthoS1.1 p.1.1 p.2.1) '' Set.univ))
      (K_avoid ∪ K_MB))
    (hCor_exists : ∀ r : ℝ, 1 < r → r ≤ 1 + ε_max →
      ∀ (α x y : ℝ), (|y| ≤ 1 / 2 ∨ α = 0) →
        let zT : Euc4 := if isB then
            torusThickMap (-(r2bUnitCircle y : Euc 2)) (rotAngle2D α s31cNegOrthoS1.1)
              (r • (-(r2bUnitCircle x : Euc 2)))
          else
            torusThickMap (rotAngle2D α s31cNegOrthoS1.1) (-(r2bUnitCircle y : Euc 2))
              (r • (r2bUnitCircle x : Euc 2))
        zT ∈ (S1.t l).torusOpenDom j →
        (|x| ≤ 1 / 4 ∨ (α = 0 ∧ x = Real.pi)) →
        (S1.t l).torusMap j zT ∉ K_bB)
    (hDμ_exists : ∀ r_hi : ℝ, 1 < r_hi → r_hi ≤ 1 + ε_max →
      ∃ D_μ : C(ClosedD2, M),
        (∀ z : BoundaryS1, D_μ (boundaryS1ToD2 z) =
          (S1.t l).torusMap j (if isB then
            torusThickMap torusBaseE0 s31cNegOrthoS1.1 (r_hi • (-(z.1 : Euc 2)))
          else
            torusThickMap s31cNegOrthoS1.1 torusBaseE0 (r_hi • z.1))) ∧
        Disjoint (Set.range D_μ)
          (K_avoid ∪ K_bB ∪ G.toThickened.thickening ∪ (S1.T l).stage.toThickened.thickening)) :
    ∃ (s₀ ε_G θ_rot : ℝ),
      0 < s₀ ∧ s₀ < 1 / 4 ∧ 0 < ε_G ∧ ε_G < 1 / 4 ∧
      ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ ε_G →
        ∃ C_anc : Euc 2 → M,
          ContinuousOn C_anc r2bUnitSq ∧
          (∀ u ∈ r2bUnitSqBdry,
            euc2ProdToEuc4 ((1 - s₀) • s31cNegOrthoS1.1, (1 + r₀) • rotAngle2D θ_rot (r2bProjS1 u).1) ∈ G.baseOpenDom ∧
            C_anc u = G.baseMap (euc2ProdToEuc4 ((1 - s₀) • s31cNegOrthoS1.1, (1 + r₀) • rotAngle2D θ_rot (r2bProjS1 u).1))) ∧
          Disjoint (C_anc '' r2bUnitSq)
            (K_avoid ∪ G.toThickened.thickening ∪ (S1.T l).stage.toThickened.thickening) ∧
          (∀ u ∈ r2bUnitSq, C_anc u ∈ K_MB →
            ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), C_anc (WithLp.toLp 2 ![u 0, v']) ∉ K_bB) := by
  let jC : Fin (S1.C l).g := j
  obtain ⟨s₀, ε_G, r_lo, r_hi, α_θ, y_ang, x_ang, r_rad, θ₀,
      hs₀0, hs₀_lt, hεG0, hεG_lt, hrlo_gt, hrlo_le, hrhi_le,
      hBds, hθ₀_zero, hy_θ₀_ge, hBdy_eq, hHseam_ok, hCyl_ok, hExp_noG, hPi_noG, hθ₀_y1, hRamp⟩ :=
    s31c_stage2_seam_taylor_exit_4d Qv hLift S1 l j isB G hSeam hεmax0 hεmax_le
      (hKavoid_cl.union hKMB_cl) hKcyl_disj
  obtain ⟨D_μ, hDμ_bdry, hDμ_disj⟩ := hDμ_exists r_hi (lt_of_lt_of_le hrlo_gt hrlo_le) hrhi_le
  -- Rotate `BoundaryS1` by `θ_rot := θ₀ + π / 2` so `r2bProjS1 !₂[0, -1] = (0, -1)` maps to `r2bUnitCircle θ₀`!
  let θ_rot : ℝ := θ₀ + Real.pi / 2
  refine ⟨s₀, ε_G, θ_rot, hs₀0, hs₀_lt, hεG0, hεG_lt, fun r₀ hr₀0 hr₀_le => ?_⟩
  let w_rot : BoundaryS1 → BoundaryS1 := fun z =>
    ⟨rotAngle2D θ_rot z.1, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
  have hwrot_cont : Continuous w_rot := by
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun k => ?_)
    have hc0 : Continuous (fun z : BoundaryS1 => (z.1 : Euc 2) 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val
    have hc1 : Continuous (fun z : BoundaryS1 => (z.1 : Euc 2) 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val
    fin_cases k
    · exact (continuous_const.mul hc0).sub (continuous_const.mul hc1)
    · exact (continuous_const.mul hc0).add (continuous_const.mul hc1)
  have hwrot_bot0 : w_rot (r2bProjS1 (WithLp.toLp 2 ![(0 : ℝ), -1])) = r2bUnitCircle θ₀ := by
    have hproj : (r2bProjS1 (WithLp.toLp 2 ![(0 : ℝ), -1]) : Euc 2) = WithLp.toLp 2 ![(0 : ℝ), -1] := by
      have hne : (WithLp.toLp 2 ![(0 : ℝ), -1] : Euc 2) ≠ 0 := by
        intro h0; have := congrArg (fun u : Euc 2 => u 1) h0; norm_num at this
      have hn : ‖(WithLp.toLp 2 ![(0 : ℝ), -1] : Euc 2)‖ = 1 := by
        have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), -1] : Euc 2)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), -1] : Euc 2)]
      simp [r2bProjS1, hne, hn]
    apply Subtype.ext
    change rotAngle2D (θ₀ + Real.pi / 2) (r2bProjS1 (WithLp.toLp 2 ![(0 : ℝ), -1]) : Euc 2) = (r2bUnitCircle θ₀ : Euc 2)
    rw [hproj]
    ext k; fin_cases k
    · change Real.cos (θ₀ + Real.pi / 2) * 0 - Real.sin (θ₀ + Real.pi / 2) * (-1) =
        Real.cos θ₀ * 1 - Real.sin θ₀ * 0
      rw [mul_zero, zero_sub, mul_neg_one, neg_neg, mul_one, mul_zero, sub_zero, Real.sin_add_pi_div_two]
    · change Real.sin (θ₀ + Real.pi / 2) * 0 + Real.cos (θ₀ + Real.pi / 2) * (-1) =
        Real.sin θ₀ * 1 + Real.cos θ₀ * 0
      rw [mul_zero, zero_add, mul_neg_one, mul_one, mul_zero, add_zero, Real.cos_add_pi_div_two, neg_neg]
  -- Define `F_cyl : C(BoundaryS1 × ℝ, M)` at radius `r_hi` and `Psq : C(BoundaryS1, Euc 2)` on `∂([-π, π]²)`:
  let F_cyl : C(BoundaryS1 × ℝ, M) :=
    ⟨fun q => (S1.t l).torusMap jC (if isB then
        torusThickMap (-(r2bUnitCircle q.2 : Euc 2)) s31cNegOrthoS1.1 (r_hi • (-(q.1.1 : Euc 2)))
      else
        torusThickMap s31cNegOrthoS1.1 (-(r2bUnitCircle q.2 : Euc 2)) (r_hi • q.1.1)),
     ((S1.t l).htor_cd jC).continuousOn.comp_continuous (by
       cases isB
       · exact s32c_torusThickMap_continuous.comp
           ((continuous_const.prodMk ((continuous_subtype_val.comp (r2bUnitCircle_continuous.comp continuous_snd)).neg)).prodMk
             ((continuous_subtype_val.comp continuous_fst).const_smul r_hi))
       · exact s32c_torusThickMap_continuous.comp
           ((((continuous_subtype_val.comp (r2bUnitCircle_continuous.comp continuous_snd)).neg).prodMk continuous_const).prodMk
             (((continuous_subtype_val.comp continuous_fst).neg).const_smul r_hi)))
       (fun q => (hCyl_ok q.1 q.2).1)⟩
  have hneg_anti : -(torusAntiE0 : Euc 2) = torusBaseE0 := by
    ext k; fin_cases k <;> simp [torusAntiE0, torusBaseE0]
  have hTop : ∀ z : BoundaryS1, F_cyl (z, Real.pi) = D_μ (boundaryS1ToD2 z) := fun z => by
    rw [hDμ_bdry z]; dsimp only [F_cyl, jC]
    cases isB <;> simp [r2bUnitCircle_pi, hneg_anti]
  have hBot : ∀ z : BoundaryS1, F_cyl (z, -Real.pi) = D_μ (boundaryS1ToD2 z) := fun z => by
    rw [hDμ_bdry z]; dsimp only [F_cyl, jC]
    cases isB <;> simp [r2bUnitCircle_neg_pi, hneg_anti]
  let pS1 : C(BoundaryS1, Euc 2) :=
    ⟨fun z => WithLp.toLp 2 ![x_ang (w_rot z), y_ang (w_rot z)],
     (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun k => by
       fin_cases k
       · exact x_ang.continuous.comp hwrot_cont
       · exact y_ang.continuous.comp hwrot_cont)⟩
  have hmax_pos : ∀ z : BoundaryS1, 0 < max |(pS1 z) 0| |(pS1 z) 1| := fun z => by
    by_contra hle; push Not at hle
    have h0 : x_ang (w_rot z) = 0 := abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hle) (abs_nonneg _))
    have h1 : y_ang (w_rot z) = 0 := abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hle) (abs_nonneg _))
    have hne := (hBds (w_rot z)).2.2.2
    rw [h0, h1] at hne; norm_num at hne
  let lam : BoundaryS1 → ℝ := fun z => Real.pi / max |(pS1 z) 0| |(pS1 z) 1|
  have hlam_c : Continuous lam :=
    continuous_const.div
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp pS1.continuous).abs).max
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp pS1.continuous).abs))
      (fun z => (hmax_pos z).ne')
  let Psq : C(BoundaryS1, Euc 2) := ⟨fun z => lam z • pS1 z, hlam_c.smul pS1.continuous⟩
  have hPsq_max : ∀ z : BoundaryS1, max |(Psq z) 0| |(Psq z) 1| = Real.pi := fun z => by
    have hlp : 0 < lam z := div_pos Real.pi_pos (hmax_pos z)
    have h0 : |(Psq z) 0| = lam z * |(pS1 z) 0| := by
      simp only [Psq, ContinuousMap.coe_mk, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hlp]
    have h1 : |(Psq z) 1| = lam z * |(pS1 z) 1| := by
      simp only [Psq, ContinuousMap.coe_mk, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hlp]
    rw [h0, h1, ← mul_max_of_nonneg _ _ hlp.le]
    exact div_mul_cancel₀ Real.pi (hmax_pos z).ne'
  have hPsq_ne : ∀ z : BoundaryS1, Psq z ≠ 0 := fun z h0 => by
    have hm := hPsq_max z; rw [h0] at hm
    change max |(0 : ℝ)| |(0 : ℝ)| = Real.pi at hm; simp at hm; linarith [Real.pi_pos]
  obtain ⟨D_sq, hDsq_bdry, hDsq_sub⟩ := s32c_cylinder_commutator_cap F_cyl D_μ hTop hBot Psq hPsq_ne
  have hDsq_sub' : Set.range D_sq ⊆
      F_cyl '' (({r2bUnitCircle Real.pi} : Set BoundaryS1) ×ˢ Set.Icc (-Real.pi) Real.pi) ∪
      Set.range D_μ := by
    refine hDsq_sub.trans ?_
    rintro y ((⟨q, ⟨z, t, _, _, rfl⟩, rfl⟩ | hback) | hD)
    · have hcoef : (1 - t) + t * (Real.pi / max |(Psq z) 0| |(Psq z) 1|) = 1 := by
        rw [hPsq_max z, div_self Real.pi_pos.ne']; ring
      rw [hcoef, one_smul]
      rcases max_choice |(Psq z) 0| |(Psq z) 1| with hm | hm
      · have hxpi : |(Psq z) 0| = Real.pi := hm.symm.trans (hPsq_max z)
        have hyle : |(Psq z) 1| ≤ Real.pi := (le_max_right _ _).trans (hPsq_max z).le
        have huc : r2bUnitCircle ((Psq z) 0) = r2bUnitCircle Real.pi := by
          rcases (abs_eq Real.pi_pos.le).mp hxpi with h1 | h2
          · rw [h1]
          · apply Subtype.ext; rw [h2, r2bUnitCircle_neg_pi, r2bUnitCircle_pi]
        left; exact ⟨(r2bUnitCircle ((Psq z) 0), (Psq z) 1), ⟨huc, abs_le.mp hyle⟩, rfl⟩
      · have hypi : |(Psq z) 1| = Real.pi := hm.symm.trans (hPsq_max z)
        right
        rcases (abs_eq Real.pi_pos.le).mp hypi with h1 | h2
        · rw [h1, hTop]; exact ⟨_, rfl⟩
        · rw [h2, hBot]; exact ⟨_, rfl⟩
    · exact Or.inl hback
    · exact Or.inr hD
  have hDsq_nobB : Disjoint (Set.range D_sq) K_bB := by
    rw [Set.disjoint_left]; intro y hy hK
    rcases hDsq_sub' hy with ⟨⟨w, yy⟩, ⟨hw, _⟩, rfl⟩ | hD
    · have hw' : w = r2bUnitCircle Real.pi := hw
      subst hw'
      have hdom := (hCyl_ok (r2bUnitCircle Real.pi) yy).1
      have hcor := hCor_exists r_hi (lt_of_lt_of_le hrlo_gt hrlo_le) hrhi_le 0 Real.pi yy (Or.inr rfl)
        (by simpa [rotAngle2D_zero] using hdom) (Or.inr ⟨rfl, rfl⟩)
      exact hcor (by simpa [F_cyl, rotAngle2D_zero] using hK)
    · exact Set.disjoint_left.mp hDμ_disj hD (Or.inl (Or.inl (Or.inr hK)))
  have hDsq_avoid : Disjoint (Set.range D_sq)
      (K_avoid ∪ G.toThickened.thickening ∪ (S1.T l).stage.toThickened.thickening) := by
    rw [Set.disjoint_left]; intro y hy hObs
    rcases hDsq_sub' hy with ⟨⟨w, yy⟩, ⟨hw, hyy⟩, rfl⟩ | hD
    · have hw' : w = r2bUnitCircle Real.pi := hw
      subst hw'
      have hc := hCyl_ok (r2bUnitCircle Real.pi) yy
      rcases hObs with (hA | hG) | hS1
      · exact hc.2.1 (Or.inl hA)
      · exact hPi_noG yy hyy hG
      · exact hc.2.2 hS1
    · rcases hObs with (hA | hG) | hS1
      · exact Set.disjoint_left.mp hDμ_disj hD (Or.inl (Or.inl (Or.inl hA)))
      · exact Set.disjoint_left.mp hDμ_disj hD (Or.inl (Or.inr hG))
      · exact Set.disjoint_left.mp hDμ_disj hD (Or.inr hS1)
  -- Concatenated homotopy `H_full : C(unitInterval × BoundaryS1, M)`:
  -- `[0, 1/2]` = `H_seam` (from `G.baseMap` to `F_cyl (pS1 z)`), `[1/2, 1]` = `H_exp` (from `pS1 z` to `Psq z`)!
  let H_seam : unitInterval × BoundaryS1 → M := fun p =>
    let τ : ℝ := (p.1 : ℝ)
    let z : BoundaryS1 := w_rot p.2
    let rτ : ℝ := (1 - τ) * r_rad z + τ * r_hi
    let ατ : ℝ := (1 - τ) * α_θ z
    (S1.t l).torusMap jC (if isB then
      torusThickMap (-(r2bUnitCircle (y_ang z) : Euc 2)) (rotAngle2D ατ s31cNegOrthoS1.1)
        (rτ • (-(r2bUnitCircle (x_ang z) : Euc 2)))
    else
      torusThickMap (rotAngle2D ατ s31cNegOrthoS1.1) (-(r2bUnitCircle (y_ang z) : Euc 2))
        (rτ • (r2bUnitCircle (x_ang z) : Euc 2)))
  have hHseam_cont : Continuous H_seam := by
    have hτ : Continuous (fun p : unitInterval × BoundaryS1 => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    have hz : Continuous (fun p : unitInterval × BoundaryS1 => w_rot p.2) := hwrot_cont.comp continuous_snd
    have hrτ : Continuous (fun p : unitInterval × BoundaryS1 => (1 - (p.1 : ℝ)) * r_rad (w_rot p.2) + (p.1 : ℝ) * r_hi) :=
      ((continuous_const.sub hτ).mul (r_rad.continuous.comp hz)).add (hτ.mul continuous_const)
    have hατ : Continuous (fun p : unitInterval × BoundaryS1 => (1 - (p.1 : ℝ)) * α_θ (w_rot p.2)) :=
      (continuous_const.sub hτ).mul (α_θ.continuous.comp hz)
    have hrot_c : Continuous (fun p : unitInterval × BoundaryS1 => rotAngle2D ((1 - (p.1 : ℝ)) * α_θ (w_rot p.2)) s31cNegOrthoS1.1) := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun k => ?_)
      fin_cases k
      · exact ((Real.continuous_cos.comp hατ).mul continuous_const).sub ((Real.continuous_sin.comp hατ).mul continuous_const)
      · exact ((Real.continuous_sin.comp hατ).mul continuous_const).add ((Real.continuous_cos.comp hατ).mul continuous_const)
    have hy_c : Continuous (fun p : unitInterval × BoundaryS1 => -(r2bUnitCircle (y_ang (w_rot p.2)) : Euc 2)) :=
      (continuous_subtype_val.comp (r2bUnitCircle_continuous.comp (y_ang.continuous.comp hz))).neg
    have hx_c : Continuous (fun p : unitInterval × BoundaryS1 => (r2bUnitCircle (x_ang (w_rot p.2)) : Euc 2)) :=
      continuous_subtype_val.comp (r2bUnitCircle_continuous.comp (x_ang.continuous.comp hz))
    refine ((S1.t l).htor_cd jC).continuousOn.comp_continuous ?_ (fun p => (hHseam_ok p.1 (w_rot p.2)).1)
    cases isB
    · exact s32c_torusThickMap_continuous.comp ((hrot_c.prodMk hy_c).prodMk (hrτ.smul hx_c))
    · exact s32c_torusThickMap_continuous.comp ((hy_c.prodMk hrot_c).prodMk (hrτ.smul hx_c.neg))
  let vExp : unitInterval × BoundaryS1 → Euc 2 :=
    fun p => ((1 - (p.1 : ℝ)) + (p.1 : ℝ) * lam p.2) • pS1 p.2
  have hvExp_c : Continuous vExp :=
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).mul (hlam_c.comp continuous_snd))).smul
      (pS1.continuous.comp continuous_snd))
  let H_exp : unitInterval × BoundaryS1 → M :=
    fun p => F_cyl (r2bUnitCircle ((vExp p) 0), (vExp p) 1)
  have hHexp_cont : Continuous H_exp :=
    F_cyl.continuous.comp
      ((r2bUnitCircle_continuous.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hvExp_c)).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hvExp_c))
  have hMid_eq : ∀ z : BoundaryS1, H_seam (1, z) = H_exp (0, z) := fun z => by
    dsimp only [H_seam, H_exp, F_cyl, vExp]
    have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
    have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
    rw [h1, h0]
    simp only [sub_self, zero_mul, zero_add, one_mul, rotAngle2D_zero, sub_zero, add_zero, one_smul]
    rfl
  let clamp01 : ℝ → unitInterval := fun t => ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclamp_c : Continuous clamp01 :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  let H_full_fn : unitInterval × BoundaryS1 → M := fun p =>
    if (p.1 : ℝ) ≤ 1 / 2 then H_seam (clamp01 (2 * (p.1 : ℝ)), p.2)
    else H_exp (clamp01 (2 * (p.1 : ℝ) - 1), p.2)
  have hHfull_cont : Continuous H_full_fn := by
    have hcl1 : IsClosed {p : unitInterval × BoundaryS1 | (p.1 : ℝ) ≤ 1 / 2} :=
      isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const
    have hcl2 : IsClosed {p : unitInterval × BoundaryS1 | (1 / 2 : ℝ) ≤ (p.1 : ℝ)} :=
      isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)
    have hc1_c : Continuous (fun p : unitInterval × BoundaryS1 => H_seam (clamp01 (2 * (p.1 : ℝ)), p.2)) :=
      hHseam_cont.comp ((hclamp_c.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).prodMk
        continuous_snd)
    have hc1 : ContinuousOn H_full_fn {p : unitInterval × BoundaryS1 | (p.1 : ℝ) ≤ 1 / 2} :=
      hc1_c.continuousOn.congr fun p hp => by dsimp only [H_full_fn]; exact if_pos hp
    have hc2_c : Continuous (fun p : unitInterval × BoundaryS1 => H_exp (clamp01 (2 * (p.1 : ℝ) - 1), p.2)) :=
      hHexp_cont.comp ((hclamp_c.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
        continuous_const)).prodMk continuous_snd)
    have hc2 : ContinuousOn H_full_fn {p : unitInterval × BoundaryS1 | (1 / 2 : ℝ) ≤ (p.1 : ℝ)} := by
      refine hc2_c.continuousOn.congr fun p hp => ?_
      dsimp only [H_full_fn]
      split_ifs with hle
      · have hhalf : (p.1 : ℝ) = 1 / 2 := le_antisymm hle hp
        have hc1' : clamp01 (2 * (p.1 : ℝ)) = 1 := Subtype.ext (by simp [clamp01, hhalf])
        have hc2' : clamp01 (2 * (p.1 : ℝ) - 1) = 0 := Subtype.ext (by simp [clamp01, hhalf])
        rw [hc1', hc2', hMid_eq]
      · rfl
    have hunion : ({p : unitInterval × BoundaryS1 | (p.1 : ℝ) ≤ 1 / 2} ∪
        {p : unitInterval × BoundaryS1 | (1 / 2 : ℝ) ≤ (p.1 : ℝ)}) = Set.univ := by
      ext p; simp; exact le_total _ _
    exact continuousOn_univ.mp (hunion ▸ hc1.union_of_isClosed hc2 hcl1 hcl2)
  let H_full : C(unitInterval × BoundaryS1, M) := ⟨H_full_fn, hHfull_cont⟩
  have hHfull_end : ∀ w : BoundaryS1, H_full (1, w) = D_sq (boundaryS1ToD2 w) := fun w => by
    rw [hDsq_bdry w]
    have hnot : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
    change (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then _ else _) = _
    have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
    rw [h1]
    simp only [hnot, ↓reduceIte]
    have hc1 : clamp01 (2 * (1 : ℝ) - 1) = 1 := Subtype.ext (by simp [clamp01]; norm_num)
    rw [hc1]; dsimp only [H_exp, vExp]; simp [Psq]
  have hHfull_noMB : Disjoint (Set.range H_full) K_MB := by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hMB
    change H_full_fn p ∈ K_MB at hMB; dsimp only [H_full_fn] at hMB
    split_ifs at hMB
    · exact (hHseam_ok _ (w_rot p.2)).2.1 (Or.inr hMB)
    · exact (hCyl_ok _ _).2.1 (Or.inr hMB)
  have hHfull_avoid : Disjoint (Set.range H_full)
      (K_avoid ∪ G.toThickened.thickening ∪ (S1.T l).stage.toThickened.thickening) := by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hObs
    change H_full_fn p ∈ _ at hObs
    by_cases hle : (p.1 : ℝ) ≤ 1 / 2
    · simp only [H_full_fn, hle, ↓reduceIte] at hObs
      have hs := hHseam_ok (clamp01 (2 * (p.1 : ℝ))) (w_rot p.2)
      rcases hObs with (hA | hG) | hS1
      · exact hs.2.1 (Or.inl hA)
      · exact hs.2.2.1 hG
      · exact hs.2.2.2 hS1
    · simp only [H_full_fn, hle, ↓reduceIte] at hObs
      have hc := hCyl_ok (r2bUnitCircle ((vExp (clamp01 (2 * (p.1 : ℝ) - 1), p.2)) 0))
        ((vExp (clamp01 (2 * (p.1 : ℝ) - 1), p.2)) 1)
      rcases hObs with (hA | hG) | hS1
      · exact hc.2.1 (Or.inl hA)
      · exact hExp_noG (w_rot p.2) (clamp01 (2 * (p.1 : ℝ) - 1) : ℝ)
          (clamp01 _).2.1 (clamp01 _).2.2 hG
      · exact hc.2.2 hS1
  -- Bottom window `[-δ_bot, δ_bot] × {-1}` where `H_full` and `H_ramp` avoid `K_bB`!
  let botDir : ℝ → BoundaryS1 := fun x => w_rot (r2bProjS1 (WithLp.toLp 2 ![x, -1]))
  have hbotDir_cont : Continuous botDir := by
    refine hwrot_cont.comp (r2bProjS1_continuousOn_ne_zero.comp_continuous
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun k => by
        fin_cases k <;> [exact continuous_id; exact continuous_const])) fun x h0 => ?_)
    have := congrArg (fun u : Euc 2 => u 1) h0; norm_num at this
  have hbot_x0 : x_ang (botDir 0) = 0 := by dsimp only [botDir]; rw [hwrot_bot0]; exact hθ₀_zero
  have hbot_y0 : 1 / 32 < |y_ang (botDir 0)| := by
    dsimp only [botDir]; rw [hwrot_bot0]; linarith [hy_θ₀_ge]
  let ε_x_win : ℝ := min (1 / 4 : ℝ) ((1 / 4 : ℝ) * (1 / 32) / Real.pi)
  have hεx_pos : 0 < ε_x_win := lt_min (by norm_num) (div_pos (by positivity) Real.pi_pos)
  obtain ⟨δ₁, hδ₁0, hδ₁⟩ := Metric.continuousAt_iff.mp (x_ang.continuous.comp hbotDir_cont).continuousAt
    ε_x_win hεx_pos
  obtain ⟨δ₂, hδ₂0, hδ₂⟩ := Metric.continuousAt_iff.mp ((y_ang.continuous.comp hbotDir_cont).abs).continuousAt
    (1 / 64) (by norm_num)
  obtain ⟨δ₃, hδ₃0, hδ₃⟩ := Metric.continuousAt_iff.mp
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (continuous_subtype_val.comp hbotDir_cont)).abs).continuousAt
    (1 / 8) (by norm_num)
  let δ_bot : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) (min (δ₃ / 2) (1 / 2))
  have hδb0 : 0 < δ_bot := lt_min (lt_min (half_pos hδ₁0) (half_pos hδ₂0)) (lt_min (half_pos hδ₃0) (by norm_num))
  have hδb_le : δ_bot ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hBot_clear : ∀ x ∈ Set.Icc (-δ_bot) δ_bot, ∀ s : unitInterval,
      H_full (s, r2bProjS1 (WithLp.toLp 2 ![x, -1])) ∉ K_bB := fun x hx s => by
    have hx_abs : |x| ≤ δ_bot := abs_le.mpr hx
    have hx1 : dist x 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero]
      exact hx_abs.trans_lt (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₁0))
    have hx2 : dist x 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero]
      exact hx_abs.trans_lt (((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₂0))
    have hx_ang_lt : |x_ang (botDir x)| < ε_x_win := by
      have h := hδ₁ hx1
      dsimp only [Function.comp_apply] at h
      rwa [hbot_x0, Real.dist_eq, sub_zero] at h
    have hy_ang_ge : 1 / 32 ≤ |y_ang (botDir x)| := by
      have h := hδ₂ hx2
      dsimp only [Function.comp_apply] at h
      rw [Real.dist_eq] at h
      have hb := (abs_lt.mp h).1
      have hge0 : |y_ang (botDir 0)| ≥ 1 / 16 := by dsimp only [botDir]; rw [hwrot_bot0]; exact hy_θ₀_ge
      linarith
    change H_full_fn (s, r2bProjS1 (WithLp.toLp 2 ![x, -1])) ∉ K_bB
    dsimp only [H_full_fn]
    split_ifs with hle
    · -- In `H_seam`: `rτ ∈ [r_lo, r_hi]` and `|x_ang (botDir x)| ≤ 1 / 4`, `|y_ang (botDir x)| ≤ 1 / 2`!
      set τ := clamp01 (2 * (s : ℝ))
      set z := botDir x
      set rτ : ℝ := (1 - (τ : ℝ)) * r_rad z + (τ : ℝ) * r_hi
      set ατ : ℝ := (1 - (τ : ℝ)) * α_θ z
      have hrτ_in : rτ ∈ Set.Icc r_lo r_hi := by
        have hz_b := (hBds z).1
        exact ⟨by dsimp only [rτ]; nlinarith [τ.2.1, τ.2.2, hrlo_le, hz_b.1],
               by dsimp only [rτ]; nlinarith [τ.2.1, τ.2.2, hz_b.2]⟩
      have hdom := (hHseam_ok τ z).1
      exact hCor_exists rτ (lt_of_lt_of_le hrlo_gt hrτ_in.1) (hrτ_in.2.trans hrhi_le)
        ατ (x_ang z) (y_ang z) (Or.inl (hBds z).2.2.1) hdom (Or.inl (hx_ang_lt.le.trans (min_le_left _ _)))
    · -- In `H_exp`: `r = r_hi`, `α = 0`, and `|(vExp ...) 0| ≤ 1 / 4`!
      set τ := clamp01 (2 * (s : ℝ) - 1)
      set w := r2bProjS1 (WithLp.toLp 2 ![x, -1])
      have hlam_le : lam w ≤ Real.pi / (1 / 32) := by
        dsimp only [lam]
        exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (hy_ang_ge.trans (le_max_right _ _))
      have h1_le : (1 : ℝ) ≤ Real.pi / (1 / 32) := by
        rw [one_le_div (by norm_num : (0 : ℝ) < 1 / 32)]; linarith [Real.two_le_pi]
      have hcoef_nn : 0 ≤ (1 - (τ : ℝ)) + (τ : ℝ) * lam w := by
        have : 0 ≤ lam w := div_nonneg Real.pi_pos.le (hmax_pos w).le
        nlinarith [τ.2.1, τ.2.2]
      have hcoef_le : (1 - (τ : ℝ)) + (τ : ℝ) * lam w ≤ Real.pi / (1 / 32) := by
        nlinarith [τ.2.1, τ.2.2, hlam_le, h1_le]
      have hv0_le : |(vExp (τ, w)) 0| ≤ 1 / 4 := by
        change |((1 - (τ : ℝ)) + (τ : ℝ) * lam w) * x_ang (botDir x)| ≤ 1 / 4
        rw [abs_mul, abs_of_nonneg hcoef_nn]
        have hx_le2 : |x_ang (botDir x)| ≤ (1 / 4 : ℝ) * (1 / 32) / Real.pi := hx_ang_lt.le.trans (min_le_right _ _)
        calc ((1 - (τ : ℝ)) + (τ : ℝ) * lam w) * |x_ang (botDir x)|
            ≤ (Real.pi / (1 / 32)) * ((1 / 4 : ℝ) * (1 / 32) / Real.pi) :=
              mul_le_mul hcoef_le hx_le2 (abs_nonneg _) (div_nonneg Real.pi_pos.le (by norm_num))
          _ = 1 / 4 := by field_simp [Real.pi_pos.ne']
      have hdom := (hCyl_ok (r2bUnitCircle ((vExp (τ, w)) 0)) ((vExp (τ, w)) 1)).1
      have hcor := hCor_exists r_hi (lt_of_lt_of_le hrlo_gt hrlo_le) hrhi_le 0
        ((vExp (τ, w)) 0) ((vExp (τ, w)) 1) (Or.inr rfl)
        (by simpa [rotAngle2D_zero] using hdom) (Or.inl hv0_le)
      simpa [H_exp, F_cyl, rotAngle2D_zero] using hcor
  -- Prepend the linear radial ramp `H_ramp` from `1 + r₀` to `1 + ε_G` onto `H_full`:
  let rRamp : unitInterval → ℝ := fun τ => (1 - (τ : ℝ)) * r₀ + (τ : ℝ) * ε_G
  have hrRamp_bds : ∀ τ : unitInterval, 0 < rRamp τ ∧ rRamp τ ≤ ε_G := fun τ => by
    dsimp only [rRamp]
    refine ⟨?_, ?_⟩
    · nlinarith [τ.2.1, τ.2.2, hr₀0, hr₀_le]
    · nlinarith [τ.2.1, τ.2.2, hr₀_le]
  let H_ramp_fn : unitInterval × BoundaryS1 → M := fun p =>
    G.baseMap (euc2ProdToEuc4 ((1 - s₀) • s31cNegOrthoS1.1, (1 + rRamp p.1) • (w_rot p.2).1))
  have hHramp_cont : Continuous H_ramp_fn := by
    have hτ : Continuous (fun p : unitInterval × BoundaryS1 => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    have hrC : Continuous (fun p : unitInterval × BoundaryS1 => 1 + rRamp p.1) :=
      continuous_const.add (((continuous_const.sub hτ).mul continuous_const).add (hτ.mul continuous_const))
    refine G.contMDiffOn_baseMap.continuousOn.comp_continuous
      (euc2ProdToEuc4CLM.continuous.comp
        (continuous_const.prodMk (hrC.smul (continuous_subtype_val.comp (hwrot_cont.comp continuous_snd)))))
      fun p => (hRamp (rRamp p.1) (hrRamp_bds p.1).1 (hrRamp_bds p.1).2 (w_rot p.2)).1
  have hRamp_end : ∀ z : BoundaryS1, H_ramp_fn (1, z) = H_full (0, z) := fun z => by
    have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
    have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
    have h0le : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
    change G.baseMap (euc2ProdToEuc4 ((1 - s₀) • s31cNegOrthoS1.1, (1 + ((1 - (1 : ℝ)) * r₀ + 1 * ε_G)) • (w_rot z).1)) =
      H_full_fn (0, z)
    simp only [sub_self, zero_mul, zero_add, one_mul, H_full_fn, h0le, ↓reduceIte]
    have hc0 : clamp01 (2 * ((0 : unitInterval) : ℝ)) = 0 := Subtype.ext (by simp [clamp01])
    rw [hc0]; dsimp only [H_seam]
    rw [h0]; simp only [sub_zero, one_mul, zero_mul, add_zero]
    exact (hBdy_eq (w_rot z)).2
  let H_tot_fn : unitInterval × BoundaryS1 → M := fun p =>
    if (p.1 : ℝ) ≤ 1 / 2 then H_ramp_fn (clamp01 (2 * (p.1 : ℝ)), p.2)
    else H_full (clamp01 (2 * (p.1 : ℝ) - 1), p.2)
  have hHtot_cont : Continuous H_tot_fn := by
    have hcl1 : IsClosed {p : unitInterval × BoundaryS1 | (p.1 : ℝ) ≤ 1 / 2} :=
      isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const
    have hcl2 : IsClosed {p : unitInterval × BoundaryS1 | (1 / 2 : ℝ) ≤ (p.1 : ℝ)} :=
      isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)
    have hc1_c : Continuous (fun p : unitInterval × BoundaryS1 => H_ramp_fn (clamp01 (2 * (p.1 : ℝ)), p.2)) :=
      hHramp_cont.comp ((hclamp_c.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).prodMk
        continuous_snd)
    have hc1 : ContinuousOn H_tot_fn {p : unitInterval × BoundaryS1 | (p.1 : ℝ) ≤ 1 / 2} :=
      hc1_c.continuousOn.congr fun p hp => by dsimp only [H_tot_fn]; exact if_pos hp
    have hc2_c : Continuous (fun p : unitInterval × BoundaryS1 => H_full (clamp01 (2 * (p.1 : ℝ) - 1), p.2)) :=
      H_full.continuous.comp ((hclamp_c.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
        continuous_const)).prodMk continuous_snd)
    have hc2 : ContinuousOn H_tot_fn {p : unitInterval × BoundaryS1 | (1 / 2 : ℝ) ≤ (p.1 : ℝ)} := by
      refine hc2_c.continuousOn.congr fun p hp => ?_
      dsimp only [H_tot_fn]
      split_ifs with hle
      · have hhalf : (p.1 : ℝ) = 1 / 2 := le_antisymm hle hp
        have hc1' : clamp01 (2 * (p.1 : ℝ)) = 1 := Subtype.ext (by simp [clamp01, hhalf])
        have hc2' : clamp01 (2 * (p.1 : ℝ) - 1) = 0 := Subtype.ext (by simp [clamp01, hhalf])
        rw [hc1', hc2', hRamp_end]
      · rfl
    have hunion : ({p : unitInterval × BoundaryS1 | (p.1 : ℝ) ≤ 1 / 2} ∪
        {p : unitInterval × BoundaryS1 | (1 / 2 : ℝ) ≤ (p.1 : ℝ)}) = Set.univ := by
      ext p; simp; exact le_total _ _
    exact continuousOn_univ.mp (hunion ▸ hc1.union_of_isClosed hc2 hcl1 hcl2)
  let H_tot : C(unitInterval × BoundaryS1, M) := ⟨H_tot_fn, hHtot_cont⟩
  have hHtot_end : ∀ w : BoundaryS1, H_tot (1, w) = D_sq (boundaryS1ToD2 w) := fun w => by
    change H_tot_fn (1, w) = _; dsimp only [H_tot_fn]
    have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
    rw [h1, if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2))]
    have hc1 : clamp01 (2 * (1 : ℝ) - 1) = 1 := Subtype.ext (by simp [clamp01]; norm_num)
    rw [hc1, hHfull_end]
  have hHtot_noMB : Disjoint (Set.range H_tot) K_MB := by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hMB
    change H_tot_fn p ∈ K_MB at hMB; dsimp only [H_tot_fn] at hMB
    split_ifs at hMB
    · exact (hRamp _ (hrRamp_bds _).1 (hrRamp_bds _).2 (w_rot p.2)).2.1 (Or.inr hMB)
    · exact Set.disjoint_left.mp hHfull_noMB ⟨_, rfl⟩ hMB
  have hHtot_avoid : Disjoint (Set.range H_tot)
      (K_avoid ∪ G.toThickened.thickening ∪ (S1.T l).stage.toThickened.thickening) := by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hObs
    change H_tot_fn p ∈ _ at hObs; dsimp only [H_tot_fn] at hObs
    by_cases hle : (p.1 : ℝ) ≤ 1 / 2
    · simp only [hle, ↓reduceIte] at hObs
      have hr := hRamp (rRamp (clamp01 (2 * (p.1 : ℝ)))) (hrRamp_bds _).1 (hrRamp_bds _).2 (w_rot p.2)
      rcases hObs with (hA | hG) | hS1
      · exact hr.2.1 (Or.inl hA)
      · exact hr.2.2.1 hG
      · exact hr.2.2.2.1 hS1
    · simp only [hle, ↓reduceIte] at hObs
      exact Set.disjoint_left.mp hHfull_avoid ⟨_, rfl⟩ hObs
  have hTot_clear : ∀ x ∈ Set.Icc (-δ_bot) δ_bot, ∀ s : unitInterval,
      H_tot (s, r2bProjS1 (WithLp.toLp 2 ![x, -1])) ∉ K_bB := fun x hx s => by
    change H_tot_fn (s, r2bProjS1 (WithLp.toLp 2 ![x, -1])) ∉ K_bB
    dsimp only [H_tot_fn]
    split_ifs with hle
    · have hx3 : dist x 0 < δ₃ := by
        rw [Real.dist_eq, sub_zero]
        exact (abs_le.mpr hx).trans_lt (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₃0))
      have h3 : |(botDir x).1 1| - |(botDir 0).1 1| < 1 / 8 := by
        have h3' := hδ₃ hx3
        change dist |(botDir x).1 1| |(botDir 0).1 1| < 1 / 8 at h3'
        rw [Real.dist_eq] at h3'
        exact (abs_lt.mp h3').2
      have h0y1 : |(botDir 0).1 1| ≤ 1 / 8 := by dsimp only [botDir]; rw [hwrot_bot0]; exact hθ₀_y1
      have hxy1 : |(botDir x).1 1| ≤ 1 / 4 := by linarith only [h3, h0y1]
      obtain ⟨r_t, α_t, x_t, y_t, hrt1, hrt_le, hxt, hyt, hdom, hEq⟩ :=
        (hRamp _ (hrRamp_bds _).1 (hrRamp_bds _).2 (botDir x)).2.2.2.2 hxy1
      change G.baseMap _ ∉ K_bB
      rw [hEq]
      exact hCor_exists r_t hrt1 hrt_le α_t x_t y_t (Or.inl hyt) hdom (Or.inl hxt)
    · exact hBot_clear x hx _
  -- Glue `H_tot` + `D_sq` on `r2bUnitSq` via `R2B_05A.r2b_corridor_annulus_cap_sq`!
  have hw_cont : ContinuousOn r2bProjS1 r2bUnitSqBdry :=
    r2bProjS1_continuousOn_ne_zero.mono fun u hu h0 => by
      rw [h0] at hu; change max |(0 : ℝ)| |(0 : ℝ)| = 1 at hu; norm_num at hu
  obtain ⟨C_anc, hC_cont, hC_bdry, hC_sub, hC_vert⟩ :=
    r2b_corridor_annulus_cap_sq H_tot D_sq hHtot_end hHtot_noMB hDsq_nobB
      r2bProjS1 hw_cont hδb0 hδb_le hTot_clear
  refine ⟨C_anc, hC_cont, ?_, ?_, hC_vert⟩
  · intro u hu
    refine ⟨(hRamp r₀ hr₀0 hr₀_le (w_rot (r2bProjS1 u))).1, ?_⟩
    rw [hC_bdry u hu]
    change H_tot_fn (0, r2bProjS1 u) = _
    have h0le : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
    simp only [H_tot_fn, h0le, ↓reduceIte]
    have hc0 : clamp01 (2 * ((0 : unitInterval) : ℝ)) = 0 := Subtype.ext (by simp [clamp01])
    rw [hc0]; dsimp only [H_ramp_fn, rRamp]
    have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
    rw [h0]; simp only [sub_zero, one_mul, zero_mul, add_zero]; rfl
  · exact (hHtot_avoid.union_left hDsq_avoid).mono_left hC_sub

end Stage2BaseSeamCorridorCap

#print axioms s31c_corridor_cylinder_commutator_cap_wide_sq
#print axioms s31c_exists_parTorus_radial_corridor_cliffRhoSq_gt
#print axioms s31c_stage2_seam_taylor_exit_4d
#print axioms s31c_stage2_base_seam_corridor_cap_sq

end Poincare4DModern.Core
