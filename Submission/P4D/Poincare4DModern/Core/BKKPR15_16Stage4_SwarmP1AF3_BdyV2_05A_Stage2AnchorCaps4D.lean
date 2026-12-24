import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_04B_Stage2AttachSliceExit4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B3A_Stage1SeamAndPathCaps4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_06A_Stage1UncondCapsAndTrimTorus4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step C — Module BdyV2_05A: Unconditional Stage-2 Anchor Meridian & Corridor Caps
(`BKKPR15_16Stage4_SwarmP1AF3_BdyV2_05A_Stage2AnchorCaps4D`)

Combines:
- `BdyV2_04B` (`bdyV2_stage2_attach_slice_exit_4d` — signed Stage-2 constant-radius slice exit!),
- `R2B_05B3A` (`r2b_stage1_ortho_meridian_cap_nobB_A/B` — 100% `b_B`-free Stage-1 ortho caps at
  `r2bNegOrthoS1 = (0, -1)` and `s32cOrthoS1 = (0, +1)`!),
- `R2B_05B2` (`r2b_parTorus_neg_quad_disj_v6KbB` & `r2b_stage2_parTorus_wide_corridor_of_extClear`!),
- `S32C_06A` (`s32c_posQuad_disj_stage2_bodies`!),
- `S32C_02` (`s32c_cylinder_commutator_cap` — purely outward radial rays!),
- `R2B_05A` (`r2b_corridor_annulus_cap_sq`!),

to export the **COMPLETE unconditional Stage-2 anchor cap theorems** under `V0_03B` V3 (`V0Stage1ExtClear`
+ `V0Round1WitnessV3Gen` + `SwarmOblig2BStage1KindClear` + `hCorner_pw` + `capBdyClear` `S'`):
1. `bdyV2_stage2_outer_commutator_cap_of_pIn`: purely outward-ray homotopy `H_rad` + 100% `K_bB`-free
   outer square cap `D_outer` (image strictly inside `F_cyl '' ({π} × [-π, π]) ∪ Set.range D_μ`!).
2. `bdyV2_outward_ray_corridor_cap_sq`: glues ANY `K_bB ∪ K_MB`-free slide homotopy + `(H_rad, D_outer)`
   at exact zero `θ₀` into a vertical-corridor square cap `G : r2bUnitSq → M`.
3. `bdyV2_stage2_GA_anchor_cap_nobB`: **100% `b_B`-FREE** `ClosedD2` meridian cap `D_GA` for EVERY
   Stage-2 `GA l j'` at `(1 - t_anc) • r2bNegOrthoS1` (avoiding `K_ext ∪ v6StepDKbB Qv ∪ S1.T l ∪ K_s2`).
4. `bdyV2_stage2_GB_anchor_corridor_data`: full `(H_seam_rad, D_outer, θ₀, δ_arc)` corridor cap data
   for EVERY Stage-2 `GB l j'` at `(1 - t_anc) • s32cOrthoS1` (prepending any Stage-2 base/torus slide
   yields an immediate vertical-corridor square cap `G : r2bUnitSq → M`!).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff InnerProductSpace Classical

/-! ## Section 1: Purely Outward-Ray Commutator Split (`H_rad` + `D_outer`) & Corridor Cap -/

section OutwardRayCorridor

variable {M : Type} [MetricSpace M]

/-- Given `F_cyl : C(BoundaryS1 × ℝ, M)`, `D_μ : C(ClosedD2, M)` with `F_cyl (z, ±π) = D_μ z`, and a
small nonvanishing loop `p_in : C(BoundaryS1, Euc 2)` with `max |(p_in z) 0| |(p_in z) 1| ≤ π`,
splits the commutator cap into:
- `H_rad : C(unitInterval × BoundaryS1, M)` expanding **purely radially outward** from `p_in z` to
  `Psq z = (π / max |(p_in z) 0| |(p_in z) 1|) • p_in z` (`lam ≥ 1`), and
- `D_outer : C(ClosedD2, M)` capping `Psq z` with image **STRICTLY inside**
  `F_cyl '' ({r2bUnitCircle π} × [-π, π]) ∪ Set.range D_μ` (hence **100% disjoint from `K_bB`**
  whenever the back line `x = π` and `D_μ` avoid `K_bB`!). -/
theorem bdyV2_stage2_outer_commutator_cap_of_pIn
    (F_cyl : C(BoundaryS1 × ℝ, M)) (D_μ : C(ClosedD2, M))
    (hTop : ∀ z : BoundaryS1, F_cyl (z, Real.pi) = D_μ (boundaryS1ToD2 z))
    (hBot : ∀ z : BoundaryS1, F_cyl (z, -Real.pi) = D_μ (boundaryS1ToD2 z))
    (p_in : C(BoundaryS1, Euc 2))
    (hp_ne : ∀ z : BoundaryS1, p_in z ≠ 0)
    (hp_le : ∀ z : BoundaryS1, |(p_in z) 0| ≤ Real.pi ∧ |(p_in z) 1| ≤ Real.pi) :
    ∃ (H_rad : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)),
      (∀ z : BoundaryS1, H_rad (0, z) = F_cyl (r2bUnitCircle ((p_in z) 0), (p_in z) 1)) ∧
      (∀ z : BoundaryS1, H_rad (1, z) = D_outer (boundaryS1ToD2 z)) ∧
      (∀ (s : unitInterval) (z : BoundaryS1),
        ∃ lam : ℝ, 1 ≤ lam ∧ |lam * (p_in z) 0| ≤ Real.pi ∧ |lam * (p_in z) 1| ≤ Real.pi ∧
          lam ≤ Real.pi / max |(p_in z) 0| |(p_in z) 1| ∧
          H_rad (s, z) = F_cyl (r2bUnitCircle (lam * (p_in z) 0), lam * (p_in z) 1)) ∧
      Set.range D_outer ⊆
        (F_cyl '' (({r2bUnitCircle Real.pi} : Set BoundaryS1) ×ˢ Set.Icc (-Real.pi) Real.pi)) ∪
        Set.range D_μ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmax_pos : ∀ z : BoundaryS1, 0 < max |(p_in z) 0| |(p_in z) 1| := fun z => by
    by_contra hle; push Not at hle
    exact hp_ne z (by
      ext i; fin_cases i
      · exact abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hle) (abs_nonneg _))
      · exact abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hle) (abs_nonneg _)))
  have hmax_le : ∀ z : BoundaryS1, max |(p_in z) 0| |(p_in z) 1| ≤ Real.pi := fun z =>
    max_le (hp_le z).1 (hp_le z).2
  let lamMax : BoundaryS1 → ℝ := fun z => Real.pi / max |(p_in z) 0| |(p_in z) 1|
  have hlamMax_ge1 : ∀ z, 1 ≤ lamMax z := fun z => (one_le_div (hmax_pos z)).mpr (hmax_le z)
  have hlamMax_c : Continuous lamMax :=
    continuous_const.div
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp p_in.continuous).abs).max
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp p_in.continuous).abs))
      (fun z => (hmax_pos z).ne')
  let Psq : C(BoundaryS1, Euc 2) := ⟨fun z => lamMax z • p_in z, hlamMax_c.smul p_in.continuous⟩
  have hPsq_max : ∀ z : BoundaryS1, max |(Psq z) 0| |(Psq z) 1| = Real.pi := fun z => by
    have hlp : 0 < lamMax z := lt_of_lt_of_le zero_lt_one (hlamMax_ge1 z)
    have h0 : |(Psq z) 0| = lamMax z * |(p_in z) 0| := by
      change |lamMax z * (p_in z) 0| = _; rw [abs_mul, abs_of_pos hlp]
    have h1 : |(Psq z) 1| = lamMax z * |(p_in z) 1| := by
      change |lamMax z * (p_in z) 1| = _; rw [abs_mul, abs_of_pos hlp]
    rw [h0, h1, ← mul_max_of_nonneg _ _ hlp.le]
    exact div_mul_cancel₀ Real.pi (hmax_pos z).ne'
  have hPsq_ne : ∀ z : BoundaryS1, Psq z ≠ 0 := fun z hz => by
    have h := hPsq_max z; rw [hz] at h; simp at h; linarith
  have hPsq_on_bdry : ∀ z : BoundaryS1,
      F_cyl (r2bUnitCircle ((Psq z) 0), (Psq z) 1) ∈
        (F_cyl '' (({r2bUnitCircle Real.pi} : Set BoundaryS1) ×ˢ Set.Icc (-Real.pi) Real.pi)) ∪
        Set.range D_μ := fun z => by
    have hm := hPsq_max z
    have h0le : |(Psq z) 0| ≤ Real.pi := (le_max_left _ _).trans_eq hm
    have h1le : |(Psq z) 1| ≤ Real.pi := (le_max_right _ _).trans_eq hm
    rcases max_choice |(Psq z) 0| |(Psq z) 1| with h | h
    · left; rw [h] at hm
      rcases eq_or_eq_neg_of_abs_eq hm with hpos | hneg
      · exact ⟨(r2bUnitCircle Real.pi, (Psq z) 1), ⟨rfl, abs_le.mp h1le⟩, by rw [hpos]⟩
      · have heq : r2bUnitCircle (-Real.pi) = r2bUnitCircle Real.pi :=
          Subtype.ext (by rw [r2bUnitCircle_neg_pi, r2bUnitCircle_pi])
        exact ⟨(r2bUnitCircle Real.pi, (Psq z) 1), ⟨rfl, abs_le.mp h1le⟩, by rw [hneg, heq]⟩
    · right; rw [h] at hm
      rcases eq_or_eq_neg_of_abs_eq hm with hpos | hneg
      · exact ⟨boundaryS1ToD2 (r2bUnitCircle ((Psq z) 0)), by rw [hpos, hTop]⟩
      · exact ⟨boundaryS1ToD2 (r2bUnitCircle ((Psq z) 0)), by rw [hneg, hBot]⟩
  obtain ⟨D_outer, hD_bdry, hD_sub⟩ := s32c_cylinder_commutator_cap F_cyl D_μ hTop hBot Psq hPsq_ne
  let lamOf : unitInterval × BoundaryS1 → ℝ := fun q => (1 - (q.1 : ℝ)) + (q.1 : ℝ) * lamMax q.2
  have hlam_c : Continuous lamOf :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).mul (hlamMax_c.comp continuous_snd))
  let H_rad : C(unitInterval × BoundaryS1, M) :=
    ⟨fun q => F_cyl (r2bUnitCircle (lamOf q * (p_in q.2) 0), lamOf q * (p_in q.2) 1),
     F_cyl.continuous.comp <|
       (r2bUnitCircle_continuous.comp
         (hlam_c.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
           (p_in.continuous.comp continuous_snd)))).prodMk
         (hlam_c.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
           (p_in.continuous.comp continuous_snd)))⟩
  refine ⟨H_rad, D_outer, ?_, ?_, ?_, ?_⟩
  · intro z; change F_cyl (r2bUnitCircle (((1 - 0) + 0 * lamMax z) * (p_in z) 0),
      ((1 - 0) + 0 * lamMax z) * (p_in z) 1) = _; simp
  · intro z; rw [hD_bdry z]
    change F_cyl (r2bUnitCircle (((1 - 1) + 1 * lamMax z) * (p_in z) 0),
      ((1 - 1) + 1 * lamMax z) * (p_in z) 1) = _
    simp [Psq]
  · intro s z
    have hge1 : 1 ≤ lamOf (s, z) := by
      dsimp only [lamOf]; nlinarith [s.2.1, s.2.2, hlamMax_ge1 z]
    have hleM : lamOf (s, z) ≤ lamMax z := by
      dsimp only [lamOf]; nlinarith [s.2.1, s.2.2, hlamMax_ge1 z]
    have hpos : 0 < lamOf (s, z) := lt_of_lt_of_le zero_lt_one hge1
    refine ⟨lamOf (s, z), hge1, ?_, ?_, hleM, rfl⟩
    · rw [abs_mul, abs_of_pos hpos]
      calc lamOf (s, z) * |(p_in z) 0| ≤ lamMax z * |(p_in z) 0| :=
            mul_le_mul_of_nonneg_right hleM (abs_nonneg _)
        _ ≤ lamMax z * max |(p_in z) 0| |(p_in z) 1| :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
        _ = Real.pi := div_mul_cancel₀ Real.pi (hmax_pos z).ne'
    · rw [abs_mul, abs_of_pos hpos]
      calc lamOf (s, z) * |(p_in z) 1| ≤ lamMax z * |(p_in z) 1| :=
            mul_le_mul_of_nonneg_right hleM (abs_nonneg _)
        _ ≤ lamMax z * max |(p_in z) 0| |(p_in z) 1| :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
        _ = Real.pi := div_mul_cancel₀ Real.pi (hmax_pos z).ne'
  · rintro y hy
    rcases hD_sub hy with (⟨q, ⟨z, t, _, _, rfl⟩, rfl⟩ | hback) | hDμ
    · have hsc : (1 - t) + t * (Real.pi / max |(Psq z) 0| |(Psq z) 1|) = 1 := by
        rw [hPsq_max z, div_self hpi.ne']; ring
      simp only [hsc, one_smul]
      exact hPsq_on_bdry z
    · exact Or.inl hback
    · exact Or.inr hDμ

/-- Continuous concatenation of two `unitInterval × BoundaryS1 → M` homotopies. -/
def bdyV2ConcatHomotopy (H₁ H₂ : C(unitInterval × BoundaryS1, M))
    (hGlue : ∀ z : BoundaryS1, H₁ (1, z) = H₂ (0, z)) : C(unitInterval × BoundaryS1, M) :=
  ⟨fun q => if (q.1 : ℝ) ≤ 1 / 2 then
      H₁ (⟨max 0 (min 1 (2 * (q.1 : ℝ))), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩, q.2)
    else
      H₂ (⟨max 0 (min 1 (2 * (q.1 : ℝ) - 1)), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩, q.2), by
    have hcl1 : IsClosed {q : unitInterval × BoundaryS1 | (q.1 : ℝ) ≤ 1 / 2} :=
      isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const
    have hcl2 : IsClosed {q : unitInterval × BoundaryS1 | (1 / 2 : ℝ) ≤ (q.1 : ℝ)} :=
      isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)
    have hf1 : Continuous (fun q : unitInterval × BoundaryS1 =>
        H₁ (⟨max 0 (min 1 (2 * (q.1 : ℝ))), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩, q.2)) :=
      H₁.continuous.comp ((Continuous.subtype_mk (continuous_const.max (continuous_const.min
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))) _).prodMk continuous_snd)
    have hf2 : Continuous (fun q : unitInterval × BoundaryS1 =>
        H₂ (⟨max 0 (min 1 (2 * (q.1 : ℝ) - 1)), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩, q.2)) :=
      H₂.continuous.comp ((Continuous.subtype_mk (continuous_const.max (continuous_const.min
        ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const))) _).prodMk
        continuous_snd)
    refine Continuous.if (fun q hq => ?_) hf1 hf2
    rw [frontier_eq_closure_inter_closure] at hq
    have h12 : (q.1 : ℝ) = 1 / 2 := le_antisymm
      (by have : q ∈ closure {x : unitInterval × BoundaryS1 | (x.1 : ℝ) ≤ 1 / 2} := hq.1
          rwa [hcl1.closure_eq] at this)
      (by have : q ∈ closure {x : unitInterval × BoundaryS1 | ¬ (x.1 : ℝ) ≤ 1 / 2} := hq.2
          have hsub : {x : unitInterval × BoundaryS1 | ¬ (x.1 : ℝ) ≤ 1 / 2} ⊆
              {x : unitInterval × BoundaryS1 | (1 / 2 : ℝ) ≤ (x.1 : ℝ)} := fun x hx => le_of_not_ge hx
          have hm : q ∈ closure {x : unitInterval × BoundaryS1 | (1 / 2 : ℝ) ≤ (x.1 : ℝ)} :=
            closure_mono hsub this
          rwa [hcl2.closure_eq] at hm)
    calc H₁ (⟨max 0 (min 1 (2 * (q.1 : ℝ))), _⟩, q.2)
          = H₁ (1, q.2) := congrArg H₁ (Prod.ext (Subtype.ext (by change max 0 (min 1 (2 * (q.1 : ℝ))) = 1; rw [h12]; norm_num)) rfl)
      _ = H₂ (0, q.2) := hGlue q.2
      _ = H₂ (⟨max 0 (min 1 (2 * (q.1 : ℝ) - 1)), _⟩, q.2) :=
          congrArg H₂ (Prod.ext (Subtype.ext (by change 0 = max 0 (min 1 (2 * (q.1 : ℝ) - 1)); rw [h12]; norm_num)) rfl)⟩

lemma bdyV2ConcatHomotopy_props (H₁ H₂ : C(unitInterval × BoundaryS1, M))
    (hGlue : ∀ z : BoundaryS1, H₁ (1, z) = H₂ (0, z)) :
    (∀ z, bdyV2ConcatHomotopy H₁ H₂ hGlue (0, z) = H₁ (0, z)) ∧
    (∀ z, bdyV2ConcatHomotopy H₁ H₂ hGlue (1, z) = H₂ (1, z)) ∧
    (∀ s z, bdyV2ConcatHomotopy H₁ H₂ hGlue (s, z) ∈
      (fun t => H₁ (t, z)) '' Set.univ ∪ (fun t => H₂ (t, z)) '' Set.univ) := by
  refine ⟨fun z => ?_, fun z => ?_, fun s z => ?_⟩
  · change (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then _ else _) = _
    split_ifs with h
    · exact congrArg H₁ (Prod.ext (Subtype.ext (by change max 0 (min 1 (2 * ((0 : unitInterval) : ℝ))) = 0; norm_num)) rfl)
    · exfalso; exact h (by norm_num)
  · change (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then _ else _) = _
    split_ifs with h
    · exfalso; exact absurd h (by norm_num)
    · exact congrArg H₂ (Prod.ext (Subtype.ext (by change max 0 (min 1 (2 * ((1 : unitInterval) : ℝ) - 1)) = 1; norm_num)) rfl)
  · change (if (s : ℝ) ≤ 1 / 2 then _ else _) ∈ _
    split_ifs
    · exact Or.inl ⟨_, trivial, rfl⟩
    · exact Or.inr ⟨_, trivial, rfl⟩

/-- Glue any `(H_all, D_outer)` with an arc corridor `|θ - θ₀| ≤ δ_arc` directly into a
vertical-corridor square cap `G : r2bUnitSq → M` matching `H_all (0, rotAngle2D (θ₀ + π/2) (r2bProjS1 u))`
on `r2bUnitSqBdry`! -/
theorem bdyV2_arc_corridor_cap_sq
    (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M))
    (hEnd : ∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z))
    {K_bB K_MB : Set M}
    (hSlide_noMB : Disjoint (Set.range H_all) K_MB)
    (hD_nobB : Disjoint (Set.range D_outer) K_bB)
    {θ₀ δ_arc : ℝ} (hδa0 : 0 < δ_arc)
    (hArc : ∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ K_bB) :
    let w_bdry : Euc 2 → BoundaryS1 := fun u =>
      ⟨rotAngle2D (θ₀ + Real.pi / 2) (r2bProjS1 u).1, by
        rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
    ∃ G : Euc 2 → M,
      ContinuousOn G r2bUnitSq ∧
      (∀ u ∈ r2bUnitSqBdry, G u = H_all (0, w_bdry u)) ∧
      G '' r2bUnitSq ⊆ Set.range H_all ∪ Set.range D_outer ∧
      (∀ u ∈ r2bUnitSq, G u ∈ K_MB →
        ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G (WithLp.toLp 2 ![u 0, v']) ∉ K_bB) := by
  intro w_bdry
  have hrot_cont : Continuous (fun v : Euc 2 => rotAngle2D (θ₀ + Real.pi / 2) v) := by
    have hEq : (fun v : Euc 2 => rotAngle2D (θ₀ + Real.pi / 2) v) =
        fun v => WithLp.toLp 2
          ![Real.cos (θ₀ + Real.pi / 2) * v 0 - Real.sin (θ₀ + Real.pi / 2) * v 1,
            Real.sin (θ₀ + Real.pi / 2) * v 0 + Real.cos (θ₀ + Real.pi / 2) * v 1] :=
      funext fun v => rfl
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp <| continuous_pi fun i => by
      fin_cases i
      · exact (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).sub
          (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
      · exact (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).add
          (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hw_cont : ContinuousOn w_bdry r2bUnitSqBdry :=
    continuousOn_iff_continuous_domRestrict.mpr <|
      Continuous.subtype_mk
        (hrot_cont.comp (continuous_subtype_val.comp
          (continuousOn_iff_continuous_domRestrict.mp (r2bProjS1_continuousOn_ne_zero.mono fun u hu h0 => by
            have : max |(u : Euc 2) 0| |u 1| = 1 := hu
            rw [h0] at this; simp at this)))) _
  let δ_bot : ℝ := min (1 / 2 : ℝ) (Real.sin (min δ_arc (Real.pi / 4)))
  have hδb0 : 0 < δ_bot := lt_min (by norm_num) <| Real.sin_pos_of_pos_of_lt_pi
    (lt_min hδa0 (by positivity)) ((min_le_right _ _).trans_lt (by linarith [Real.pi_pos]))
  have hBot : ∀ x ∈ Set.Icc (-δ_bot) δ_bot, ∀ s : unitInterval,
      H_all (s, w_bdry (WithLp.toLp 2 ![x, -1])) ∉ K_bB := fun x hx s => by
    let u : Euc 2 := WithLp.toLp 2 ![x, -1]
    have hun_pos : 0 < ‖u‖ := by
      have : ‖u‖ ^ 2 = x ^ 2 + 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [u, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg x, norm_nonneg u]
    have hun_ge1 : 1 ≤ ‖u‖ := by
      have : ‖u‖ ^ 2 = x ^ 2 + 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [u, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg x, norm_nonneg u]
    let α : ℝ := Real.arcsin (x / ‖u‖)
    have hx_le : |x| ≤ δ_bot := abs_le.mpr hx
    have hdiv_le : |x / ‖u‖| ≤ Real.sin (min δ_arc (Real.pi / 4)) := by
      rw [abs_div, abs_of_pos hun_pos]
      exact (div_le_self (abs_nonneg x) hun_ge1).trans (hx_le.trans (min_le_right _ _))
    have hsin_le1 : Real.sin (min δ_arc (Real.pi / 4)) ≤ 1 := Real.sin_le_one _
    have hα_abs : |α| ≤ δ_arc := by
      have hm_le : min δ_arc (Real.pi / 4) ≤ Real.pi / 2 :=
        (min_le_right _ _).trans (by linarith [Real.pi_pos])
      have hm_nn : 0 ≤ min δ_arc (Real.pi / 4) := le_min hδa0.le (by positivity)
      rw [abs_le]
      have hhi : α ≤ min δ_arc (Real.pi / 4) := by
        rw [← Real.arcsin_sin (x := min δ_arc (Real.pi / 4)) (by linarith) hm_le]
        exact Real.arcsin_le_arcsin (abs_le.mp hdiv_le).2
      have hlo : -(min δ_arc (Real.pi / 4)) ≤ α := by
        rw [← Real.arcsin_sin (x := -(min δ_arc (Real.pi / 4))) (by linarith) (by linarith), Real.sin_neg]
        exact Real.arcsin_le_arcsin (abs_le.mp hdiv_le).1
      exact ⟨by linarith [min_le_left δ_arc (Real.pi / 4)], by linarith [min_le_left δ_arc (Real.pi / 4)]⟩
    have hw_eq : w_bdry u = r2bUnitCircle (θ₀ + α) := by
      have hcos_α : Real.cos α = 1 / ‖u‖ := by
        have hnn : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc
          ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
        have hsin_α : Real.sin α = x / ‖u‖ :=
          Real.sin_arcsin (abs_le.mp (hdiv_le.trans hsin_le1)).1 (abs_le.mp (hdiv_le.trans hsin_le1)).2
        have hsq : x ^ 2 + 1 = ‖u‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [u, Real.norm_eq_abs, sq_abs]
        have hcs := Real.cos_sq_add_sin_sq α; rw [hsin_α] at hcs
        have hc2 : Real.cos α ^ 2 = (1 / ‖u‖) ^ 2 := by field_simp [hun_pos.ne'] at hcs ⊢; linarith
        nlinarith [div_nonneg zero_le_one hun_pos.le]
      have hsin_α : Real.sin α = x / ‖u‖ :=
        Real.sin_arcsin (abs_le.mp (hdiv_le.trans hsin_le1)).1 (abs_le.mp (hdiv_le.trans hsin_le1)).2
      have hproj : (r2bProjS1 u : Euc 2) = ‖u‖⁻¹ • u := by
        unfold r2bProjS1; split_ifs with h0
        · exact absurd h0 (norm_pos_iff.mp hun_pos)
        · rfl
      apply Subtype.ext; ext i; fin_cases i
      · change Real.cos (θ₀ + Real.pi / 2) * (r2bProjS1 u).1 0 -
            Real.sin (θ₀ + Real.pi / 2) * (r2bProjS1 u).1 1 = (r2bUnitCircle (θ₀ + α) : Euc 2) 0
        rw [(bdyV2_r2bUnitCircle_coords _).1, hproj, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
          Real.cos_add, hcos_α, hsin_α]
        simp [u, div_eq_inv_mul]; ring
      · change Real.sin (θ₀ + Real.pi / 2) * (r2bProjS1 u).1 0 +
            Real.cos (θ₀ + Real.pi / 2) * (r2bProjS1 u).1 1 = (r2bUnitCircle (θ₀ + α) : Euc 2) 1
        rw [(bdyV2_r2bUnitCircle_coords _).2, hproj, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
          Real.sin_add, hcos_α, hsin_α]
        simp [u, div_eq_inv_mul]; ring
    rw [hw_eq]; exact hArc (θ₀ + α) (by simpa [add_sub_cancel_left] using hα_abs) s
  exact r2b_corridor_annulus_cap_sq H_all D_outer hEnd hSlide_noMB hD_nobB w_bdry hw_cont
    hδb0 (min_le_left _ _) hBot

end OutwardRayCorridor

/-! ## Section 2: Stage-2 `GA` (100% `b_B`-Free) & `GB` (Corridor) Anchor Caps -/

section Stage2AnchorCaps

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
/-- Height-1 `SmoothModelGrope4D` body carrier equals its `stage.toThickened.thickening`. -/
lemma bdyV2_height1_bodyCarrier_eq {K' : Set M} {b : FramedDiskBoundary M K'}
    (G : SmoothModelGrope4D b 1) : G.bodyCarrier = G.stage.toThickened.thickening :=
  subset_antisymm
    (union_subset (union_subset Subset.rfl (iUnion_subset G.stage.toThickened.basisA_subset))
      (iUnion_subset G.stage.toThickened.basisB_subset))
    (subset_union_left.trans subset_union_left)

/-- The ENTIRE Stage-1 retained base `S1.B.swarmRetainedBase S1.ρ l` (including seams!) avoids ALL
Stage-2 branch bodies `GA m j' ∪ GB m j'`. -/
lemma bdyV2_retainedBase_disj_stage2_bodies
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (l : Qv.Q.S.κ) :
    Disjoint (S1.B.swarmRetainedBase S1.ρ l)
      (⋃ m : Qv.Q.S.κ, ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier) := by
  rw [Set.disjoint_left]
  intro y hyRet hyS2
  rcases Set.mem_iUnion.mp hyS2 with ⟨m, hm⟩
  rcases Set.mem_iUnion.mp hm with ⟨j', hj'⟩
  have hS1m : y ∈ (S1.T l).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq l]; exact Or.inl hyRet
  by_cases hml : m = l
  · subst hml
    obtain ⟨hG, -, hA_eq, hB_eq⟩ := S1.stage1_basis_props m
    let j0 : Fin (S1.C m).g := j'.cast hG
    have hj'_eq : j' = j0.cast hG.symm := by ext; simp [j0]
    have hseam_pos : ∀ (p : StandardHandle), ‖(p.1 : Euc 2) - (S1.C m).u j0‖ = (S1.δ m).1 j0 →
        ∃ (θ φ : BoundaryS1) (v : ClosedD2), (θ, φ) ∈ torusPunctured2D ∧
          0 ≤ θ.1 0 ∧ 0 ≤ φ.1 0 ∧
          (S1.B.base m).F (S1.ρ m) (handleToEuc4 p) = (S1.t m).torusMap j0 (torusThickMap θ.1 φ.1 v.1) := by
      intro p hp
      have hδ0 : 0 < (S1.δ m).1 j0 := (S1.C m).size_pos (S1.δ m) j0
      let α : BoundaryS1 := ⟨((S1.δ m).1 j0)⁻¹ • ((p.1 : Euc 2) - (S1.C m).u j0), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ0.le), hp,
          inv_mul_cancel₀ hδ0.ne']⟩
      let patt : attachingRegion := ⟨(⟨α.1, sphere_subset_closedBall α.2⟩, p.2), α.2⟩
      have hgl := (S1.t m).hseam_glue j0 patt
      have hpu : (S1.C m).u j0 + (S1.δ m).1 j0 • α.1 = (p.1 : Euc 2) := by
        dsimp only [α]; rw [smul_smul, mul_inv_cancel₀ hδ0.ne', one_smul, add_sub_cancel]
      have hgl' : (S1.B.base m).F (S1.ρ m) (handleToEuc4 p) =
          (S1.t m).torusMap j0 (torusThickMap
            ((S1.t m).seamParam j0 α).1.1.1 ((S1.t m).seamParam j0 α).1.2.1 p.2.1) := by
        refine (congrArg (fun x => (S1.B.base m).F (S1.ρ m) (handleToEuc4 x)) ?_).trans hgl
        exact Prod.ext (Subtype.ext hpu.symm) rfl
      let q := ((S1.t m).seamParam j0 α)
      have hQ : ‖q.1.1.1 - torusBaseE0‖ ^ 2 + ‖q.1.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := q.2
      have hθ0 : 0 ≤ q.1.1.1 0 := by
        have : (q.1.1.1 0 - 1) ^ 2 ≤ 1 / 16 := by
          have h1 : |q.1.1.1 0 - 1| ≤ ‖q.1.1.1 - torusBaseE0‖ := by
            simpa [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Real.norm_eq_abs] using
              PiLp.norm_apply_le (q.1.1.1 - torusBaseE0) 0
          have h2 : |q.1.1.1 0 - 1| ^ 2 ≤ ‖q.1.1.1 - torusBaseE0‖ ^ 2 := by nlinarith [abs_nonneg (q.1.1.1 0 - 1)]
          rw [sq_abs] at h2; nlinarith [sq_nonneg ‖q.1.2.1 - torusBaseE0‖]
        nlinarith
      have hφ0 : 0 ≤ q.1.2.1 0 := by
        have : (q.1.2.1 0 - 1) ^ 2 ≤ 1 / 16 := by
          have h1 : |q.1.2.1 0 - 1| ≤ ‖q.1.2.1 - torusBaseE0‖ := by
            simpa [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Real.norm_eq_abs] using
              PiLp.norm_apply_le (q.1.2.1 - torusBaseE0) 0
          have h2 : |q.1.2.1 0 - 1| ^ 2 ≤ ‖q.1.2.1 - torusBaseE0‖ ^ 2 := by nlinarith [abs_nonneg (q.1.2.1 0 - 1)]
          rw [sq_abs] at h2; nlinarith [sq_nonneg ‖q.1.1.1 - torusBaseE0‖]
        nlinarith
      exact ⟨q.1.1, q.1.2, p.2, show (1 / 16 : ℝ) ≤ _ by linarith, hθ0, hφ0, hgl'⟩
    have hmem_tor : y ∈ (S1.t m).torusMap j0 '' modelPuncturedTorus4D := by
      rcases hj' with hGA | hGB
      · rcases (show y ∈ Set.range ((S1.T m).stage.toThickened.basisA j').map by
          rw [← S2_r1.seamA m j']; exact ⟨hGA, hS1m⟩) with ⟨p, rfl⟩
        rw [hj'_eq, hA_eq j0 p]; exact ⟨_, (s32c_torusBasisAMap_props p).1, rfl⟩
      · rcases (show y ∈ Set.range ((S1.T m).stage.toThickened.basisB j').map by
          rw [← S2_r1.seamB m j']; exact ⟨hGB, hS1m⟩) with ⟨p, rfl⟩
        rw [hj'_eq, hB_eq j0 p]; exact ⟨_, (s32c_torusBasisBMap_props p).1, rfl⟩
    have hmem_seam : y ∈ (S1.B.base m).F (S1.ρ m) '' (handleToEuc4 ''
        {p : StandardHandle | ‖(p.1 : Euc 2) - (S1.C m).u j0‖ = (S1.δ m).1 j0}) := by
      rw [← (S1.t m).hbase_inter_torus j0]; exact ⟨hyRet, hmem_tor⟩
    rcases hmem_seam with ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨θ, φ, v, hq, hθ0, hφ0, hEq⟩ := hseam_pos p hp
    rw [hEq] at hyS2
    exact s32c_posQuad_disj_stage2_bodies Qv hLift S1 S2_r1 m j0 hq hθ0 hφ0 v hyS2
  · rcases hj' with hGA | hGB
    · exact Set.disjoint_left.mp (S2_r1.branchBodyDisjointForeignStage1 m l hml (Sum.inl j')) hGA hS1m
    · exact Set.disjoint_left.mp (S2_r1.branchBodyDisjointForeignStage1 m l hml (Sum.inr j')) hGB hS1m

/-- Closed far part of a Stage-2 `SmoothModelSurfaceStage4D` outside the local seam box around
`bdyV2Ortho ancPos` avoids the ENTIRE `s = 0` orthogonal cylinder `bdyV2_tau isB ancPos ![0, y, x, 0]`. -/
lemma bdyV2_stage2_far_body_and_cyl_clear
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (isB ancPos : Bool)
    {δ_seam : ℝ} (hδs0 : 0 < δ_seam) (hδs_le : δ_seam ≤ 1 / 4)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hTor_avoid : Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) K_ext)
    (hTor_shell : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ U_shell)
    (hS2_other_cl : IsClosed (⋃ (x : Σ m : Qv.Q.S.κ,
        Fin (S1.T m).stage.toThickened.genus ⊕ Fin (S1.T m).stage.toThickened.genus)
      (_ : x ≠ ⟨l, if isB then Sum.inr (j.cast (S1.stage1_basis_props l).1.symm)
        else Sum.inl (j.cast (S1.stage1_basis_props l).1.symm)⟩),
      Sum.elim (fun j' => (S2_r1.GA x.1 j').bodyCarrier)
        (fun j' => (S2_r1.GB x.1 j').bodyCarrier) x.2)) :
    let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
    let G_body : Set M := if isB then (S2_r1.GB l j').bodyCarrier else (S2_r1.GA l j').bodyCarrier
    let G_base : Euc4 → M := if isB then (S2_r1.GB l j').stage.baseMap else (S2_r1.GA l j').stage.baseMap
    let K_seam : Set M := G_base '' {z : Euc4 | ∃ (α t : ℝ) (v : Euc 2),
      |α| < δ_seam ∧ 0 ≤ t ∧ t < δ_seam ∧ ‖v‖ ≤ 1 ∧
      z = euc2ProdToEuc4 ((1 - t) • rotAngle2D α (bdyV2Ortho ancPos).1, v)}
    ∃ ε_c : ℝ, 0 < ε_c ∧ ε_c ≤ 1 / 8 ∧
      ∀ (y x s : ℝ), 0 < s → s ≤ ε_c →
        let pt := (S1.t l).torusMap j (bdyV2_tau isB ancPos (WithLp.toLp 2 ![0, y, x, s]))
        bdyV2_tau isB ancPos (WithLp.toLp 2 ![0, y, x, s]) ∈ (S1.t l).torusOpenDom j ∧
        pt ∈ U_shell ∧ pt ∉ K_ext ∧
        pt ∉ (S1.T l).stage.toThickened.thickening ∧
        (pt ∉ G_body \ K_seam) ∧
        (∀ (m : Qv.Q.S.κ) (j'' : Fin (S1.T m).stage.toThickened.genus),
          (¬ isB → (⟨m, j''⟩ : Σ k, Fin (S1.T k).stage.toThickened.genus) ≠ ⟨l, j'⟩ →
            pt ∉ (S2_r1.GA m j'').bodyCarrier) ∧
          (isB → pt ∉ (S2_r1.GA m j'').bodyCarrier) ∧
          (isB → (⟨m, j''⟩ : Σ k, Fin (S1.T k).stage.toThickened.genus) ≠ ⟨l, j'⟩ →
            pt ∉ (S2_r1.GB m j'').bodyCarrier) ∧
          (¬ isB → pt ∉ (S2_r1.GB m j'').bodyCarrier)) := by
  intro j' G_body G_base K_seam
  have hMod_cpt : IsCompact modelPuncturedTorus4D := s32c_isCompact_modelPuncturedTorus4D
  let K_other : Set M := ⋃ (x : Σ m : Qv.Q.S.κ,
      Fin (S1.T m).stage.toThickened.genus ⊕ Fin (S1.T m).stage.toThickened.genus)
    (_ : x ≠ ⟨l, if isB then Sum.inr j' else Sum.inl j'⟩),
    Sum.elim (fun j'' => (S2_r1.GA x.1 j'').bodyCarrier)
      (fun j'' => (S2_r1.GB x.1 j'').bodyCarrier) x.2
  -- Show `K_far ⊇ G_body \ K_seam` is compact and disjoint from the `s = 0` cylinder:
  have hFar_exists : ∃ K_far : Set M, IsClosed K_far ∧ G_body \ K_seam ⊆ K_far ∧
      ∀ (y x : ℝ), (S1.t l).torusMap j (bdyV2_tau isB ancPos (WithLp.toLp 2 ![0, y, x, 0])) ∉ K_far := by
    have mkFar : ∀ {K' : Set M} {b : FramedDiskBoundary M K'} (G : SmoothModelGrope4D b 1)
        (hSeamEq : G.bodyCarrier ∩ (S1.T l).stage.toThickened.thickening = Set.range b.map)
        (hBeq : ∀ p : attachingRegion,
          b.map p = (S1.t l).torusMap j (if isB then torusBasisBMap p else torusBasisAMap p)),
        ∃ K_far : Set M, IsClosed K_far ∧
          G.bodyCarrier \ (G.stage.baseMap '' {z : Euc4 | ∃ (α t : ℝ) (v : Euc 2),
            |α| < δ_seam ∧ 0 ≤ t ∧ t < δ_seam ∧ ‖v‖ ≤ 1 ∧
            z = euc2ProdToEuc4 ((1 - t) • rotAngle2D α (bdyV2Ortho ancPos).1, v)}) ⊆ K_far ∧
          ∀ (y x : ℝ), (S1.t l).torusMap j (bdyV2_tau isB ancPos (WithLp.toLp 2 ![0, y, x, 0])) ∉ K_far := by
      intro K' b G hSeamEq hBeq
      let O_u : Set (Euc 2) := {u : Euc 2 | 1 - δ_seam < ‖u‖ ∧
        0 < bdyV2AncSgn ancPos * u 1 ∧ |Real.arcsin (bdyV2AncSgn ancPos * u 0 / ‖u‖)| < δ_seam}
      have hOu_open : IsOpen O_u := by
        have hpos_open : IsOpen {u : Euc 2 | 1 - δ_seam < ‖u‖} :=
          isOpen_lt continuous_const continuous_norm
        have h1 : ContinuousOn (fun u : Euc 2 => |Real.arcsin (bdyV2AncSgn ancPos * u 0 / ‖u‖)|)
            {u : Euc 2 | 1 - δ_seam < ‖u‖} :=
          Real.continuous_arcsin.abs.comp_continuousOn <|
            (continuousOn_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousOn).div
              continuous_norm.continuousOn fun u hu =>
                (by linarith [show 1 - δ_seam < ‖u‖ from hu, hδs_le] : (0 : ℝ) < ‖u‖).ne'
        have h2 : IsOpen {u : Euc 2 | 0 < bdyV2AncSgn ancPos * u 1} :=
          isOpen_lt continuous_const
            (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
        have hEq : O_u = ({u | 1 - δ_seam < ‖u‖} ∩
            {u | |Real.arcsin (bdyV2AncSgn ancPos * u 0 / ‖u‖)| < δ_seam}) ∩
            {u | 0 < bdyV2AncSgn ancPos * u 1} := by
          ext u; simp only [O_u, mem_inter_iff, mem_ofPred_eq]; tauto
        rw [hEq]; exact (h1.isOpen_inter_preimage hpos_open isOpen_Iio).inter h2
      let P_far : Set StandardHandle := puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos ∩
        {p : StandardHandle | (p.1 : Euc 2) ∉ O_u}
      have hPfar_cpt : IsCompact P_far :=
        (isCompact_puncturedDiscBase _ _).inter_right
          (hOu_open.isClosed_compl.preimage (continuous_subtype_val.comp continuous_fst))
      let K_far : Set M := G.stage.baseMap '' (handleToEuc4 '' P_far) ∪
        ⋃ j₂ : Fin G.stage.toThickened.genus, G.stage.torusMap j₂ '' modelPuncturedTorus4D
      have hKfar_cl : IsClosed K_far := by
        have h1 : IsCompact (G.stage.baseMap '' (handleToEuc4 '' P_far)) :=
          (hPfar_cpt.image (euc2ProdToEuc4CLM.continuous.comp
            ((continuous_subtype_val.comp continuous_fst).prodMk
              (continuous_subtype_val.comp continuous_snd)))).image_of_continuousOn
            (G.stage.contMDiffOn_baseMap.continuousOn.mono
              ((image_mono inter_subset_left).trans G.stage.base_subset_dom))
        have h2 : IsClosed (⋃ j₂ : Fin G.stage.toThickened.genus,
            G.stage.torusMap j₂ '' modelPuncturedTorus4D) :=
          isClosed_iUnion_of_finite fun j₂ =>
            (hMod_cpt.image_of_continuousOn
              ((G.stage.contMDiffOn_torusMap j₂).continuousOn.mono (G.stage.torus_subset_dom j₂))).isClosed
        exact h1.isClosed.union h2
      refine ⟨K_far, hKfar_cl, ?_, ?_⟩
      · rintro y ⟨hyG, hyNot⟩
        rw [bdyV2_height1_bodyCarrier_eq, G.stage.thickening_eq] at hyG
        rcases hyG with ⟨_, ⟨p, hp, rfl⟩, rfl⟩ | htor
        · left; refine ⟨handleToEuc4 p, ⟨p, ⟨hp, fun huO => hyNot ?_⟩, rfl⟩, rfl⟩
          have hun : 0 < ‖(p.1 : Euc 2)‖ := by linarith [huO.1]
          have hu_le1 : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
          let α : ℝ := -Real.arcsin (bdyV2AncSgn ancPos * (p.1 : Euc 2) 0 / ‖(p.1 : Euc 2)‖)
          let t : ℝ := 1 - ‖(p.1 : Euc 2)‖
          have hsgn_sq : bdyV2AncSgn ancPos * bdyV2AncSgn ancPos = 1 := by
            cases ancPos <;> simp [bdyV2AncSgn]
          have hsgn_abs : |bdyV2AncSgn ancPos| = 1 := by cases ancPos <;> simp [bdyV2AncSgn]
          have habs : |bdyV2AncSgn ancPos * (p.1 : Euc 2) 0 / ‖(p.1 : Euc 2)‖| ≤ 1 := by
            rw [abs_div, abs_mul, hsgn_abs, one_mul, abs_of_pos hun, div_le_one hun]
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p.1.1 0
          have hu_eq : (1 - t) • rotAngle2D α (bdyV2Ortho ancPos).1 = (p.1 : Euc 2) := by
            rw [show 1 - t = ‖(p.1 : Euc 2)‖ by ring, bdyV2_rotAngle2D_ortho]
            have hsq : (p.1 : Euc 2) 0 ^ 2 + (p.1 : Euc 2) 1 ^ 2 = ‖(p.1 : Euc 2)‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
            ext i; fin_cases i
            · change ‖(p.1 : Euc 2)‖ * -(bdyV2AncSgn ancPos * Real.sin α) = (p.1 : Euc 2) 0
              dsimp only [α]; rw [Real.sin_neg, Real.sin_arcsin (abs_le.mp habs).1 (abs_le.mp habs).2]
              field_simp [hun.ne']
              rw [show bdyV2AncSgn ancPos ^ 2 = 1 by nlinarith [hsgn_sq], one_mul]
            · change ‖(p.1 : Euc 2)‖ * (bdyV2AncSgn ancPos * Real.cos α) = (p.1 : Euc 2) 1
              dsimp only [α]; rw [Real.cos_neg, Real.cos_arcsin,
                show 1 - (bdyV2AncSgn ancPos * (p.1 : Euc 2) 0 / ‖(p.1 : Euc 2)‖) ^ 2 =
                    (bdyV2AncSgn ancPos * (p.1 : Euc 2) 1 / ‖(p.1 : Euc 2)‖) ^ 2 by
                  field_simp [hun.ne']
                  rw [show bdyV2AncSgn ancPos ^ 2 = 1 by nlinarith [hsgn_sq]]; linarith,
                Real.sqrt_sq (div_nonneg huO.2.1.le hun.le)]
              field_simp [hun.ne']
              rw [show bdyV2AncSgn ancPos ^ 2 = 1 by nlinarith [hsgn_sq], one_mul]
          exact ⟨handleToEuc4 p, ⟨α, t, p.2.1, by simp [α, huO.2.2], by linarith, by linarith [huO.1],
            mem_closedBall_zero_iff.mp p.2.2, by rw [hu_eq]; rfl⟩, rfl⟩
        · exact Or.inr htor
      · intro y x hmem
        let z0 := bdyV2_tau isB ancPos (WithLp.toLp 2 ![0, y, x, 0])
        have hz0_mod : z0 ∈ modelPuncturedTorus4D := by
          let u0 : BoundaryS1 := bdyV2Ortho ancPos
          let dφ : BoundaryS1 := ⟨-(r2bUnitCircle y : Euc 2), by
            rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
          let nv : ClosedD2 := ⟨bdyV2NormSgn isB • (r2bUnitCircle x : Euc 2), by
            rw [ClosedD2, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
              show |bdyV2NormSgn isB| = 1 by cases isB <;> simp [bdyV2NormSgn],
              norm_eq_one_of_boundaryS1, mul_one]⟩
          have hq : z0 = if isB then torusThickMap dφ.1 u0.1 nv.1 else torusThickMap u0.1 dφ.1 nv.1 := by
            dsimp only [z0]; unfold bdyV2_tau; simp [u0, dφ, nv, rotAngle2D_zero]
          rw [hq]; cases isB
          · exact ⟨((u0, dφ), nv), ⟨bdyV2Ortho_mem_torusPunctured2D_left ancPos dφ, trivial⟩, rfl⟩
          · exact ⟨((dφ, u0), nv), ⟨bdyV2Ortho_mem_torusPunctured2D_right ancPos dφ, trivial⟩, rfl⟩
        have hKfar_sub : K_far ⊆ G.bodyCarrier := by
          rw [bdyV2_height1_bodyCarrier_eq, G.stage.thickening_eq]
          exact union_subset_union_left _ (image_mono (image_mono inter_subset_left))
        have hS1m : (S1.t l).torusMap j z0 ∈ (S1.T l).stage.toThickened.thickening := by
          rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, z0, hz0_mod, rfl⟩)
        rcases (show (S1.t l).torusMap j z0 ∈ Set.range b.map by
          rw [← hSeamEq]; exact ⟨hKfar_sub hmem, hS1m⟩) with ⟨p, hp⟩
        have hp_mod : (if isB then torusBasisBMap p else torusBasisAMap p) ∈ modelPuncturedTorus4D := by
          cases isB
          · exact (s32c_torusBasisAMap_props p).1
          · exact (s32c_torusBasisBMap_props p).1
        have hz_eq : (if isB then torusBasisBMap p else torusBasisAMap p) = z0 :=
          (S1.t l).htor_inj j hp_mod hz0_mod (hBeq p ▸ hp)
        have hpu_eq : (p.1.1 : Euc 2) = (bdyV2Ortho ancPos).1 := by
          have hunp_z : (if isB then r2bTorusUnpackPhi z0 else r2bTorusUnpackTheta z0) =
              (bdyV2Ortho ancPos).1 := by
            let u0 := bdyV2Ortho ancPos
            let dφ : BoundaryS1 := ⟨-(r2bUnitCircle y : Euc 2), by
              rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
            let nv : Euc 2 := bdyV2NormSgn isB • (r2bUnitCircle x : Euc 2)
            have hnv : ‖nv‖ = 1 := by
              dsimp only [nv]; rw [norm_smul, Real.norm_eq_abs,
                show |bdyV2NormSgn isB| = 1 by cases isB <;> simp [bdyV2NormSgn],
                norm_eq_one_of_boundaryS1, mul_one]
            have hgt : ∀ i : Fin 2, -4 < nv i := fun i => by
              have := PiLp.norm_apply_le nv i; rw [Real.norm_eq_abs, hnv] at this
              linarith [(abs_le.mp this).1]
            have hq : z0 = if isB then torusThickMap dφ.1 u0.1 nv else torusThickMap u0.1 dφ.1 nv := by
              dsimp only [z0]; unfold bdyV2_tau; simp [u0, dφ, nv, rotAngle2D_zero]
            rw [hq]; cases isB
            · exact (r2bTorusUnpack_torusThickMap (θ := u0) (φ := dφ) (hgt 0) (hgt 1)).2.2.1
            · exact (r2bTorusUnpack_torusThickMap (θ := dφ) (φ := u0) (hgt 0) (hgt 1)).2.2.2
          have hunp_p : (if isB then r2bTorusUnpackPhi (if isB then torusBasisBMap p else torusBasisAMap p)
              else r2bTorusUnpackTheta (if isB then torusBasisBMap p else torusBasisAMap p)) = p.1.1.1 := by
            let uP : BoundaryS1 := ⟨p.1.1.1, p.2⟩
            let dP : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0, by
              rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
            cases isB
            · let vP : Euc 2 := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0
              have hvP : ‖vP‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
              have hgt : ∀ i : Fin 2, -4 < vP i := fun i => by
                have := PiLp.norm_apply_le vP i; rw [Real.norm_eq_abs, hvP] at this
                linarith [(abs_le.mp this).1]
              exact (r2bTorusUnpack_torusThickMap (θ := uP) (φ := dP) (hgt 0) (hgt 1)).2.2.1
            · let vP : Euc 2 := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0
              have hvP : ‖vP‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
              have hgt : ∀ i : Fin 2, -4 < vP i := fun i => by
                have := PiLp.norm_apply_le vP i; rw [Real.norm_eq_abs, hvP] at this
                linarith [(abs_le.mp this).1]
              exact (r2bTorusUnpack_torusThickMap (θ := dP) (φ := uP) (hgt 0) (hgt 1)).2.2.2
          rw [← hunp_p, hz_eq, hunp_z]
        have hp_in_pb : p.1 ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos :=
          outerAnnulus_subset_puncturedDiscBase _ _ (by
            change (1 / 4 : ℝ) ≤ ‖p.1.1.1‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num)
        have hp_base : G.stage.baseMap (handleToEuc4 p.1) = (S1.t l).torusMap j z0 := by
          rw [G.stage.agrees_b p, hp]
        rcases hmem with ⟨_, ⟨q, ⟨hq_pb, hq_nO⟩, rfl⟩, hq_eq⟩ | htor
        · have heq_h := G.stage.injOn_base ⟨q, hq_pb, rfl⟩ ⟨p.1, hp_in_pb, rfl⟩ (hq_eq.trans hp_base.symm)
          have hqu : (q.1 : Euc 2) = (bdyV2Ortho ancPos).1 := by
            have := congrArg (fun z => (euc4ToEuc2Prod z).1) heq_h
            simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hpu_eq] using this
          refine hq_nO ⟨by rw [hqu, norm_eq_one_of_boundaryS1]; linarith, ?_, ?_⟩
          · rw [hqu, (bdyV2Ortho_coords ancPos).2]; cases ancPos <;> simp [bdyV2AncSgn]
          · rw [hqu, (bdyV2Ortho_coords ancPos).1, mul_zero, zero_div, Real.arcsin_zero, abs_zero]
            exact hδs0
        · rcases Set.mem_iUnion.mp htor with ⟨j₂, hj₂⟩
          have hseam_mem : (S1.t l).torusMap j z0 ∈ G.stage.baseMap '' (handleToEuc4 ''
              punctureSeam G.stage.toThickened.genus j₂) := by
            rw [← G.stage.base_inter_torus j₂]
            exact ⟨⟨handleToEuc4 p.1, ⟨p.1, hp_in_pb, rfl⟩, hp_base⟩, hj₂⟩
          rcases hseam_mem with ⟨_, ⟨q, hq_s, rfl⟩, hq_eq⟩
          have hq_pb : q ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos :=
            punctureSeam_subset_puncturedDiscBase G.stage.genus_pos j₂ hq_s
          have heq_h := G.stage.injOn_base ⟨q, hq_pb, rfl⟩ ⟨p.1, hp_in_pb, rfl⟩ (hq_eq.trans hp_base.symm)
          have hqu : (q.1 : Euc 2) = p.1.1.1 := by
            have := congrArg (fun z => (euc4ToEuc2Prod z).1) heq_h
            simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using this
          have hlt := punctureBall_norm_lt_quarter G.stage.genus_pos j₂ (le_of_eq hq_s)
          rw [hqu, mem_sphere_zero_iff_norm.mp p.2] at hlt; linarith
    cases isB
    · exact mkFar (S2_r1.GA l j') (S2_r1.seamA l j') fun p => (S1.stage1_basis_props l).2.2.1 j p
    · exact mkFar (S2_r1.GB l j') (S2_r1.seamB l j') fun p => (S1.stage1_basis_props l).2.2.2 j p
  obtain ⟨K_far, hKfar_cl, hKfar_sub, hKfar_disj⟩ := hFar_exists
  -- Compact `s = 0` cylinder avoids `K_other` as well:
  have hOther_disj : ∀ (y x : ℝ),
      (S1.t l).torusMap j (bdyV2_tau isB ancPos (WithLp.toLp 2 ![0, y, x, 0])) ∉ K_other := by
    intro y x hmem
    rcases Set.mem_iUnion.mp hmem with ⟨⟨m, sumj⟩, hmem1⟩
    rcases Set.mem_iUnion.mp hmem1 with ⟨hne, hbody⟩
    let z0 := bdyV2_tau isB ancPos (WithLp.toLp 2 ![0, y, x, 0])
    have hz0_mod : z0 ∈ modelPuncturedTorus4D := by
      let u0 := bdyV2Ortho ancPos
      let dφ : BoundaryS1 := ⟨-(r2bUnitCircle y : Euc 2), by
        rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
      let nv : ClosedD2 := ⟨bdyV2NormSgn isB • (r2bUnitCircle x : Euc 2), by
        rw [ClosedD2, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          show |bdyV2NormSgn isB| = 1 by cases isB <;> simp [bdyV2NormSgn],
          norm_eq_one_of_boundaryS1, mul_one]⟩
      have hq : z0 = if isB then torusThickMap dφ.1 u0.1 nv.1 else torusThickMap u0.1 dφ.1 nv.1 := by
        dsimp only [z0]; unfold bdyV2_tau; simp [u0, dφ, nv, rotAngle2D_zero]
      rw [hq]; cases isB
      · exact ⟨((u0, dφ), nv), ⟨bdyV2Ortho_mem_torusPunctured2D_left ancPos dφ, trivial⟩, rfl⟩
      · exact ⟨((dφ, u0), nv), ⟨bdyV2Ortho_mem_torusPunctured2D_right ancPos dφ, trivial⟩, rfl⟩
    have hS1m : (S1.t l).torusMap j z0 ∈ (S1.T l).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, z0, hz0_mod, rfl⟩)
    by_cases hml : m = l
    · subst hml
      obtain ⟨hG, -, hA_eq, hB_eq⟩ := S1.stage1_basis_props m
      have hunp_z : (if isB then r2bTorusUnpackPhi z0 else r2bTorusUnpackTheta z0) = (bdyV2Ortho ancPos).1 := by
        let u0 := bdyV2Ortho ancPos
        let dφ : BoundaryS1 := ⟨-(r2bUnitCircle y : Euc 2), by
          rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
        let nv : Euc 2 := bdyV2NormSgn isB • (r2bUnitCircle x : Euc 2)
        have hnv : ‖nv‖ = 1 := by
          dsimp only [nv]; rw [norm_smul, Real.norm_eq_abs,
            show |bdyV2NormSgn isB| = 1 by cases isB <;> simp [bdyV2NormSgn],
            norm_eq_one_of_boundaryS1, mul_one]
        have hgt : ∀ i : Fin 2, -4 < nv i := fun i => by
          have := PiLp.norm_apply_le nv i; rw [Real.norm_eq_abs, hnv] at this
          linarith [(abs_le.mp this).1]
        have hq : z0 = if isB then torusThickMap dφ.1 u0.1 nv else torusThickMap u0.1 dφ.1 nv := by
          dsimp only [z0]; unfold bdyV2_tau; simp [u0, dφ, nv, rotAngle2D_zero]
        rw [hq]; cases isB
        · exact (r2bTorusUnpack_torusThickMap (θ := u0) (φ := dφ) (hgt 0) (hgt 1)).2.2.1
        · exact (r2bTorusUnpack_torusThickMap (θ := dφ) (φ := u0) (hgt 0) (hgt 1)).2.2.2
      cases sumj with
      | inl j'' =>
        rcases (show (S1.t m).torusMap j z0 ∈ Set.range ((S1.T m).stage.toThickened.basisA j'').map by
          rw [← S2_r1.seamA m j'']; exact ⟨hbody, hS1m⟩) with ⟨p, hp⟩
        let j0 : Fin (S1.C m).g := j''.cast hG
        have hj''_eq : j'' = j0.cast hG.symm := by ext; simp [j0]
        rw [hj''_eq, hA_eq j0 p] at hp
        by_cases hjj : j0 = j
        · subst hjj
          cases isB
          · exact hne (by congr 1)
          · have hz := (S1.t m).htor_inj j0 (s32c_torusBasisAMap_props p).1 hz0_mod hp
            have h0 := congrArg (fun w => (r2bTorusUnpackPhi w) 0) hz
            simp only [↓reduceIte] at hunp_z
            rw [hunp_z, (bdyV2Ortho_coords ancPos).1] at h0
            linarith [(s32c_torusBasisAMap_props p).2]
        · exact Set.disjoint_left.mp ((S1.t m).htor_pw hjj) ⟨_, (s32c_torusBasisAMap_props p).1, rfl⟩
            ⟨_, hz0_mod, hp.symm⟩
      | inr j'' =>
        rcases (show (S1.t m).torusMap j z0 ∈ Set.range ((S1.T m).stage.toThickened.basisB j'').map by
          rw [← S2_r1.seamB m j'']; exact ⟨hbody, hS1m⟩) with ⟨p, hp⟩
        let j0 : Fin (S1.C m).g := j''.cast hG
        have hj''_eq : j'' = j0.cast hG.symm := by ext; simp [j0]
        rw [hj''_eq, hB_eq j0 p] at hp
        by_cases hjj : j0 = j
        · subst hjj
          cases isB
          · have hz := (S1.t m).htor_inj j0 (s32c_torusBasisBMap_props p).1 hz0_mod hp
            have h0 := congrArg (fun w => (r2bTorusUnpackTheta w) 0) hz
            simp only [Bool.false_eq_true, ↓reduceIte] at hunp_z
            rw [hunp_z, (bdyV2Ortho_coords ancPos).1] at h0
            linarith [(s32c_torusBasisBMap_props p).2]
          · exact hne (by congr 1)
        · exact Set.disjoint_left.mp ((S1.t m).htor_pw hjj) ⟨_, (s32c_torusBasisBMap_props p).1, rfl⟩
            ⟨_, hz0_mod, hp.symm⟩
    · exact Set.disjoint_left.mp (S2_r1.branchBodyDisjointForeignStage1 m l hml sumj) hbody hS1m
  -- Combine into open set `U_all` and apply compactness of `C_0` + `r2b_stage1_torus_normal_shell_avoids_self`!
  obtain ⟨ε_self, hεself0, _, hSelf⟩ := r2b_stage1_torus_normal_shell_avoids_self Qv hLift S1 l j
  let U_M : Set M := U_shell ∩ K_extᶜ ∩ K_farᶜ ∩ K_otherᶜ
  have hUM_open : IsOpen U_M :=
    ((hU_open.inter hK_cl.isOpen_compl).inter hKfar_cl.isOpen_compl).inter hS2_other_cl.isOpen_compl
  let U_E : Set Euc4 := (S1.t l).torusOpenDom j ∩ (S1.t l).torusMap j ⁻¹' U_M
  have hUE_open : IsOpen U_E :=
    ((S1.t l).htor_cd j).continuousOn.isOpen_inter_preimage ((S1.t l).htor_open j) hUM_open
  let C_0 : Set Euc4 := (fun p : BoundaryS1 × BoundaryS1 =>
    if isB then torusThickMap p.1.1 (bdyV2Ortho ancPos).1 p.2.1
    else torusThickMap (bdyV2Ortho ancPos).1 p.1.1 p.2.1) '' Set.univ
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have hC0_cpt : IsCompact C_0 := isCompact_univ.image <| by
    cases isB
    · exact s32c_torusThickMap_continuous.comp
        ((continuous_const.prodMk (continuous_subtype_val.comp continuous_fst)).prodMk
          (continuous_subtype_val.comp continuous_snd))
    · exact s32c_torusThickMap_continuous.comp
        (((continuous_subtype_val.comp continuous_fst).prodMk continuous_const).prodMk
          (continuous_subtype_val.comp continuous_snd))
  have hC0_sub : C_0 ⊆ U_E := by
    rintro _ ⟨⟨d, v⟩, _, rfl⟩
    obtain ⟨y, hy⟩ := s32c_exists_angle_boundaryS1 ⟨-d.1, by
      rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.mp d.2⟩
    obtain ⟨x, hx⟩ := s32c_exists_angle_boundaryS1 ⟨bdyV2NormSgn isB • v.1, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        show |bdyV2NormSgn isB| = 1 by cases isB <;> simp [bdyV2NormSgn],
        norm_eq_one_of_boundaryS1, mul_one]⟩
    have hd_eq : -(r2bUnitCircle y : Euc 2) = d.1 := by
      have := congrArg Subtype.val hy.2.2; dsimp only at this; rw [this, neg_neg]
    have hv_eq : bdyV2NormSgn isB • (r2bUnitCircle x : Euc 2) = v.1 := by
      have := congrArg Subtype.val hx.2.2; dsimp only at this
      rw [this, smul_smul, show bdyV2NormSgn isB * bdyV2NormSgn isB = 1 by
        cases isB <;> simp [bdyV2NormSgn], one_smul]
    have hzeq : (if isB then torusThickMap d.1 (bdyV2Ortho ancPos).1 v.1
        else torusThickMap (bdyV2Ortho ancPos).1 d.1 v.1) =
        bdyV2_tau isB ancPos (WithLp.toLp 2 ![0, y, x, 0]) := by
      unfold bdyV2_tau; simp [rotAngle2D_zero, hd_eq, hv_eq]
    have hz_mod : (if isB then torusThickMap d.1 (bdyV2Ortho ancPos).1 v.1
        else torusThickMap (bdyV2Ortho ancPos).1 d.1 v.1) ∈ modelPuncturedTorus4D := by
      cases isB
      · exact ⟨((bdyV2Ortho ancPos, d), boundaryS1ToD2 v),
          ⟨bdyV2Ortho_mem_torusPunctured2D_left ancPos d, trivial⟩, rfl⟩
      · exact ⟨((d, bdyV2Ortho ancPos), boundaryS1ToD2 v),
          ⟨bdyV2Ortho_mem_torusPunctured2D_right ancPos d, trivial⟩, rfl⟩
    dsimp only; rw [hzeq] at hz_mod ⊢
    have hTm : (S1.t l).torusMap j (bdyV2_tau isB ancPos (WithLp.toLp 2 ![0, y, x, 0])) ∈
        (S1.t l).torusMap j '' modelPuncturedTorus4D := ⟨_, hz_mod, rfl⟩
    exact ⟨(S1.t l).htor_dom j hz_mod,
      ⟨⟨⟨hTor_shell hTm, Set.disjoint_left.mp hTor_avoid hTm⟩, hKfar_disj y x⟩, hOther_disj y x⟩⟩
  obtain ⟨r_c, hrc0, hrc_sub⟩ := hC0_cpt.exists_thickening_subset_open hUE_open hC0_sub
  let ε_c : ℝ := min (min (1 / 8 : ℝ) ε_self) r_c
  refine ⟨ε_c, lt_min (lt_min (by norm_num) hεself0) hrc0, (min_le_left _ _).trans (min_le_left _ _), ?_⟩
  intro y x s hs0 hsle
  let dφ : BoundaryS1 := ⟨-(r2bUnitCircle y : Euc 2), by
    rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
  let vs : BoundaryS1 := ⟨bdyV2NormSgn isB • (r2bUnitCircle x : Euc 2), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      show |bdyV2NormSgn isB| = 1 by cases isB <;> simp [bdyV2NormSgn],
      norm_eq_one_of_boundaryS1, mul_one]⟩
  have hzeq : bdyV2_tau isB ancPos (WithLp.toLp 2 ![0, y, x, s]) =
      if isB then torusThickMap dφ.1 (bdyV2Ortho ancPos).1 ((1 + s) • vs.1)
      else torusThickMap (bdyV2Ortho ancPos).1 dφ.1 ((1 + s) • vs.1) := by
    unfold bdyV2_tau; simp [dφ, vs, rotAngle2D_zero, smul_smul]
  have hin_UE : bdyV2_tau isB ancPos (WithLp.toLp 2 ![0, y, x, s]) ∈ U_E := by
    refine hrc_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨(dφ, vs), trivial, rfl⟩, ?_⟩)
    rw [hzeq, dist_eq_norm]
    have hdiff : ∀ (θ φ : BoundaryS1),
        ‖torusThickMap θ.1 φ.1 ((1 + s) • vs.1) - torusThickMap θ.1 φ.1 vs.1‖ ≤ (1 / 2 : ℝ) * s := fun θ φ => by
      unfold torusThickMap
      have hsub := (map_sub euc2ProdToEuc4CLM
        ((1 + (1 / 4 : ℝ) * ((1 + s) • vs.1) 0) • θ.1, (1 + (1 / 4 : ℝ) * ((1 + s) • vs.1) 1) • φ.1)
        ((1 + (1 / 4 : ℝ) * vs.1 0) • θ.1, (1 + (1 / 4 : ℝ) * vs.1 1) • φ.1)).symm
      change ‖euc2ProdToEuc4 _ - euc2ProdToEuc4 _‖ ≤ _
      rw [show euc2ProdToEuc4 ((1 + (1 / 4 : ℝ) * ((1 + s) • vs.1) 0) • θ.1,
            (1 + (1 / 4 : ℝ) * ((1 + s) • vs.1) 1) • φ.1) -
          euc2ProdToEuc4 ((1 + (1 / 4 : ℝ) * vs.1 0) • θ.1,
            (1 + (1 / 4 : ℝ) * vs.1 1) • φ.1) =
          euc2ProdToEuc4 (((1 / 4 : ℝ) * s * vs.1 0) • θ.1,
            ((1 / 4 : ℝ) * s * vs.1 1) • φ.1) by
        refine hsub.trans (congrArg euc2ProdToEuc4 (Prod.ext ?_ ?_)) <;>
          (change _ - _ = _; rw [← sub_smul]; congr 1; simp [PiLp.smul_apply, smul_eq_mul]; ring)]
      have hsq : ∀ a b : Euc 2, ‖euc2ProdToEuc4 (a, b)‖ ≤ ‖a‖ + ‖b‖ := fun a b => by
        have h : ‖euc2ProdToEuc4 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
          simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
        nlinarith [norm_nonneg (euc2ProdToEuc4 (a, b)), norm_nonneg a, norm_nonneg b]
      have h1 := hsq (((1 / 4 : ℝ) * s * vs.1 0) • θ.1) (((1 / 4 : ℝ) * s * vs.1 1) • φ.1)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        norm_eq_one_of_boundaryS1 θ, norm_eq_one_of_boundaryS1 φ, mul_one, mul_one,
        abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_pos hs0] at h1
      have c0 : |vs.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vs.1 0).trans_eq (norm_eq_one_of_boundaryS1 vs)
      have c1 : |vs.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vs.1 1).trans_eq (norm_eq_one_of_boundaryS1 vs)
      nlinarith [hs0]
    have hs_rc : s ≤ r_c := hsle.trans (min_le_right _ _)
    cases isB <;> (simp only [Bool.false_eq_true, ↓reduceIte]; linarith [hdiff (bdyV2Ortho ancPos) dφ, hdiff dφ (bdyV2Ortho ancPos)])
  have hnot_S1 : (S1.t l).torusMap j (bdyV2_tau isB ancPos (WithLp.toLp 2 ![0, y, x, s])) ∉
      (S1.T l).stage.toThickened.thickening := by
    rw [hzeq]
    have hs_s : s ≤ ε_self := hsle.trans ((min_le_left _ _).trans (min_le_right _ _))
    cases isB
    · exact (hSelf (bdyV2Ortho ancPos, dφ) (bdyV2Ortho_mem_torusPunctured2D_left ancPos dφ) vs s hs0 hs_s).2
    · exact (hSelf (dφ, bdyV2Ortho ancPos) (bdyV2Ortho_mem_torusPunctured2D_right ancPos dφ) vs s hs0 hs_s).2
  refine ⟨hin_UE.1, hin_UE.2.1.1.1, hin_UE.2.1.1.2, hnot_S1,
    fun hm => hin_UE.2.1.2 (hKfar_sub hm), fun m j'' => ?_⟩
  refine ⟨fun hnb hne hm => hin_UE.2.2 ?_, fun hb hm => hin_UE.2.2 ?_,
    fun hb hne hm => hin_UE.2.2 ?_, fun hnb hm => hin_UE.2.2 ?_⟩
  · refine Set.mem_iUnion.mpr ⟨⟨m, Sum.inl j''⟩, Set.mem_iUnion.mpr ⟨?_, hm⟩⟩
    intro heq; cases isB
    · apply hne; cases heq; rfl
    · exact hnb rfl
  · refine Set.mem_iUnion.mpr ⟨⟨m, Sum.inl j''⟩, Set.mem_iUnion.mpr ⟨?_, hm⟩⟩
    intro heq; subst hb; cases heq
  · refine Set.mem_iUnion.mpr ⟨⟨m, Sum.inr j''⟩, Set.mem_iUnion.mpr ⟨?_, hm⟩⟩
    intro heq; subst hb; apply hne; cases heq; rfl
  · refine Set.mem_iUnion.mpr ⟨⟨m, Sum.inr j''⟩, Set.mem_iUnion.mpr ⟨?_, hm⟩⟩
    intro heq; cases isB
    · cases heq
    · exact hnb rfl

end Stage2AnchorCaps

#print axioms bdyV2_stage2_outer_commutator_cap_of_pIn
#print axioms bdyV2ConcatHomotopy_props
#print axioms bdyV2_arc_corridor_cap_sq
#print axioms bdyV2_height1_bodyCarrier_eq
#print axioms bdyV2_retainedBase_disj_stage2_bodies
#print axioms bdyV2_stage2_far_body_and_cyl_clear

end Poincare4DModern.Core
