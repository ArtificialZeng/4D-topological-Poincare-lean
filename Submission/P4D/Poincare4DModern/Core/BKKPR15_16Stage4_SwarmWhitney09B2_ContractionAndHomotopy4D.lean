import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09A_CapPairingAndClearance4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmContractionModel4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3Helpers4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3AmbientWhitneyPostcomp4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 09B2 — Engine 2: `W ∩ G'` Dual-Disc Sliding, `contraction_unique_hit`, and Explicit Parallel-Sheet / Contraction-Neck Segment Homotopies

Delivers both halves of Engine 2 for Frontier #2 v4 (`P1AWhitneyCompletionHyp_v4_canon`):

1. **Section 1 — Elementary 4D Tangential Slice-Slide Diffeomorphisms (`slideBump4D`) & Manifold Lifting**:
   - `slideBump4D`: elementary global `C^∞` diffeomorphism `(u, v) ↦ (u + b_u(u) b_v(v) • w, v)` on
     `Euc4` preserving every `v`-slice identically, acting as `bumpShift2D` on all small slices
     `‖v‖ ≤ ρ / 2`, and equal to `id` outside `closedBall x₀ (3/4 * r) × closedBall 0 (3/4 * ρ)`.
   - `exists_slideBump4D_diffeo`, `exists_euc4_sliceSlide_move_segment`,
     `exists_euc4_sliceSlide_move_one_point`, `exists_euc4_sliceSlide_moving_finite_points`:
     multi-point 4D slice-preserving compactly supported diffeomorphisms avoiding any finite
     forbidden set `F` (e.g. self-double points of `G'`, other dual spheres, and `Obs ∩ G'`).
   - `swarmW09B_lift_euc4_diffeo_to_manifold` & `swarmW09B_compose_lf_diffeos`:
     lifts any compactly supported `Euc4` diffeomorphism along a smooth 4D embedding to a global
     `SmoothDiffeo4D M`, and composes any locally finite pairwise-disjoint-support family into a
     single global `SmoothDiffeo4D M`.

2. **Section 2 — Part 2A: `W ∩ G'` Dual-Disc Sliding & Literal `contraction_unique_hit`**:
   - `swarmW09B_slide_whitney_into_dual_disc`: slides every intersection point `W_l ∩ G` along a dual
     sphere `G` into the open removed disc `D_rem = {u | dist u u₀ < δ_rem}` around `u₀`, fixing
     any closed obstacle `Obs` pointwise, preserving `G.core` and every small parallel pushoff
     `G.parallelPushoff v` (`‖v‖ ≤ ρ_push`) **setwise** (preserving all algebraic intersection
     numbers!), and making every slid `(Φ ∘ W_l).core` 100% disjoint from
     `(G.parallelPushoff v) '' (SphereS2 \ D_rem)`.
   - `swarmW09B_slide_whitney_into_all_dual_discs`: simultaneous locally-finite multi-sphere sliding
     into all removed dual discs `D_rem i` by ONE single global `SmoothDiffeo4D M` `Φ`.
   - `swarmW09B_postcompose_disc`: global `SmoothDiffeo4D M` pushforward of `CInfFramedDisc`
     preserving `bij_fderiv`, `CrossGeneric_v4` (transversality, finite double points, zero triple
     points), and `BadCentral`.
   - `swarmW09B_contraction_unique_hit_of_slid_meridian`: directly discharges literal
     `contraction_unique_hit` (exact `SwarmW09TubedCapsPackage` signature) for any
     `SwarmLiftedContraction` built from a slid `meridianB_tubed`!

3. **Section 3 — Part 2B: Endpoint-Preserving Segment Homotopy Algebra & Explicit Parallel-Sheet /
   Contraction-Neck Filling Homotopies**:
   - `SwarmW09BSegHomotopy M γ₀ γ₁`: composable homotopy algebra (`refl`, `symm`, `trans`, `map`,
     `hConcat`, `replaceMiddle`, `ofClosedD2`, `ofStandardHandle`, `ofPuncturedSphere`, `ofDiscCap`).
   - Explicit geometric builders for:
     (i) disc normal thickenings (`swarmW09B_parallelSheet_segHomotopy_disc`),
     (ii) punctured sphere thickenings (`swarmW09B_parallelSheet_segHomotopy_puncturedSphere`),
     (iii) 3-step contraction-neck + capping-disc homotopies (`swarmW09B_contractionNeck_segHomotopy`),
     (iv) convex chart balls (`swarmW09B_chart_segHomotopy`).
   - Direct plug-ins (`swarmW09B_distinctPairFill_of_disjoint_split_data`,
     `swarmW09B_selfPairFill_of_disjoint_split_data`) feeding directly into `SwarmWhitney09A`'s
     `swarmW09_distinctPairFill_of_disjoint_split` and `swarmW09_selfPairFill_of_disjoint_split`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff BigOperators

/-! ## Section 1: Elementary 4D Tangential Slice-Slide Diffeomorphisms & Manifold Lifting -/

section SliceSlideDiffeo4D

private lemma swarmW09B_euc4Fst_prod (u v : Euc 2) :
    euc4FstCLM (euc2ProdToEuc4 (u, v)) = u := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).1 = u
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma swarmW09B_euc4Snd_prod (u v : Euc 2) :
    euc4SndCLM (euc2ProdToEuc4 (u, v)) = v := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).2 = v
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma swarmW09B_euc2Prod_fst_snd (z : Euc4) :
    euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) = z :=
  euc2ProdToEuc4_euc4ToEuc2Prod z

/-- Elementary 4D tangential slice-slide map
`(u, v) ↦ (u + (radialBump2D x₀ r u * radialBump2D 0 ρ v) • w, v)` on `Euc4`.
Preserves EVERY normal slice `v` identically, acts as `bumpShift2D x₀ w r` on all slices
`‖v‖ ≤ ρ / 2`, and equals `id` whenever `3/4 * r ≤ ‖u - x₀‖` or `3/4 * ρ ≤ ‖v‖`. -/
def slideBump4D (x₀ w : Euc 2) (r ρ : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4
    (euc4FstCLM z + (radialBump2D x₀ r (euc4FstCLM z) * radialBump2D (0 : Euc 2) ρ (euc4SndCLM z)) • w,
     euc4SndCLM z)

lemma slideBump4D_contDiff (x₀ w : Euc 2) (r ρ : ℝ) :
    ContDiff ℝ ∞ (slideBump4D x₀ w r ρ) := by
  unfold slideBump4D
  have hbu : ContDiff ℝ ∞ (fun z : Euc4 => radialBump2D x₀ r (euc4FstCLM z)) :=
    (radialBump2D_contDiff x₀ r).comp euc4FstCLM.contDiff
  have hbv : ContDiff ℝ ∞ (fun z : Euc4 => radialBump2D (0 : Euc 2) ρ (euc4SndCLM z)) :=
    (radialBump2D_contDiff (0 : Euc 2) ρ).comp euc4SndCLM.contDiff
  exact euc2ProdToEuc4CLM.contDiff.comp
    ((euc4FstCLM.contDiff.add ((hbu.mul hbv).smul contDiff_const)).prodMk euc4SndCLM.contDiff)

lemma slideBump4D_apply (x₀ w : Euc 2) (r ρ : ℝ) (u v : Euc 2) :
    slideBump4D x₀ w r ρ (euc2ProdToEuc4 (u, v)) =
      euc2ProdToEuc4 (u + (radialBump2D x₀ r u * radialBump2D (0 : Euc 2) ρ v) • w, v) := by
  unfold slideBump4D
  rw [swarmW09B_euc4Fst_prod, swarmW09B_euc4Snd_prod]

lemma slideBump4D_snd (x₀ w : Euc 2) (r ρ : ℝ) (z : Euc4) :
    euc4SndCLM (slideBump4D x₀ w r ρ z) = euc4SndCLM z := by
  unfold slideBump4D
  exact swarmW09B_euc4Snd_prod _ _

lemma slideBump4D_eq_bumpShift2D_of_small_v (x₀ w : Euc 2) (r : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (u : Euc 2) {v : Euc 2} (hv : ‖v‖ ≤ ρ / 2) :
    slideBump4D x₀ w r ρ (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (bumpShift2D x₀ w r u, v) := by
  rw [slideBump4D_apply, radialBump2D_one_of_le hρ (by simpa using hv), mul_one]
  rfl

lemma slideBump4D_at_center_of_small_v (x₀ w : Euc 2) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    {v : Euc 2} (hv : ‖v‖ ≤ ρ / 2) :
    slideBump4D x₀ w r ρ (euc2ProdToEuc4 (x₀, v)) = euc2ProdToEuc4 (x₀ + w, v) := by
  rw [slideBump4D_eq_bumpShift2D_of_small_v x₀ w r hρ x₀ hv, bumpShift2D_at_center x₀ w hr]

lemma slideBump4D_eq_self_outside_u (x₀ w : Euc 2) {r : ℝ} (hr : 0 < r) (ρ : ℝ)
    {u : Euc 2} (hu : 3 / 4 * r ≤ ‖u - x₀‖) (v : Euc 2) :
    slideBump4D x₀ w r ρ (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v) := by
  rw [slideBump4D_apply, radialBump2D_zero_of_ge hr hu, zero_mul, zero_smul, add_zero]

lemma slideBump4D_eq_self_outside_v (x₀ w : Euc 2) (r : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (u : Euc 2) {v : Euc 2} (hv : 3 / 4 * ρ ≤ ‖v‖) :
    slideBump4D x₀ w r ρ (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v) := by
  rw [slideBump4D_apply, radialBump2D_zero_of_ge hρ (by simpa using hv), mul_zero, zero_smul, add_zero]

/-- Elementary 1-step compactly supported 4D tangential slice-slide `C^∞` diffeomorphism of `Euc4`!
Preserves EVERY `v`-slice identically, slides `(x₀, v) ↦ (x₀ + w, v)` uniformly on `‖v‖ ≤ ρ / 2`,
and equals `id` whenever `3/4 * r ≤ ‖u - x₀‖` or `3/4 * ρ ≤ ‖v‖`.
Crucially, the step bound `η > 0` depends ONLY on `r` (independent of `ρ` and translation-invariant
in `x₀`)! -/
theorem exists_slideBump4D_diffeo (x₀ : Euc 2) {r : ℝ} (hr : 0 < r) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {ρ : ℝ}, 0 < ρ → ∀ w : Euc 2, ‖w‖ ≤ η →
        ∃ Φ : Euc4 ≃ₜ Euc4,
          (∀ z, Φ z = slideBump4D x₀ w r ρ z) ∧
          ContDiff ℝ ∞ Φ ∧
          ContDiff ℝ ∞ Φ.symm ∧
          (∀ z, euc4SndCLM (Φ z) = euc4SndCLM z ∧ euc4SndCLM (Φ.symm z) = euc4SndCLM z) ∧
          (∀ u v, ‖v‖ ≤ ρ / 2 → Φ (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (bumpShift2D x₀ w r u, v)) ∧
          (∀ u v, (3 / 4 * r ≤ ‖u - x₀‖ ∨ 3 / 4 * ρ ≤ ‖v‖) →
            Φ (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v) ∧
            Φ.symm (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v)) := by
  obtain ⟨B, hB_pos, hB⟩ := radialBump2D_fderiv_bounded x₀ hr
  refine ⟨1 / (2 * B), by positivity, fun {ρ} hρ w hw => ?_⟩
  have hLip_b : LipschitzWith (⟨B, hB_pos.le⟩ : NNReal) (radialBump2D x₀ r) :=
    lipschitzWith_of_nnnorm_fderiv_le ((radialBump2D_contDiff x₀ r).differentiable (by simp))
      (fun u => by change ‖fderiv ℝ (radialBump2D x₀ r) u‖ ≤ B; exact hB u)
  have hbw_le : B * ‖w‖ ≤ 1 / 2 := by
    calc B * ‖w‖ ≤ B * (1 / (2 * B)) := mul_le_mul_of_nonneg_left hw hB_pos.le
      _ = 1 / 2 := by field_simp [hB_pos.ne']
  have hpert_lip : ∀ v u₁ u₂ : Euc 2,
      ‖(radialBump2D x₀ r u₁ * radialBump2D (0 : Euc 2) ρ v) • w -
        (radialBump2D x₀ r u₂ * radialBump2D (0 : Euc 2) ρ v) • w‖ ≤ (1 / 2 : ℝ) * ‖u₁ - u₂‖ := by
    intro v u₁ u₂
    have hbv := radialBump2D_mem_Icc (0 : Euc 2) ρ v
    have hfac : (radialBump2D x₀ r u₁ * radialBump2D (0 : Euc 2) ρ v) • w -
        (radialBump2D x₀ r u₂ * radialBump2D (0 : Euc 2) ρ v) • w =
        ((radialBump2D x₀ r u₁ - radialBump2D x₀ r u₂) * radialBump2D (0 : Euc 2) ρ v) • w := by
      rw [← sub_smul, ← sub_mul]
    rw [hfac, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hbv.1]
    have h1 : |radialBump2D x₀ r u₁ - radialBump2D x₀ r u₂| ≤ B * ‖u₁ - u₂‖ := by
      have h := hLip_b.dist_le_mul u₁ u₂
      rw [Real.dist_eq, dist_eq_norm] at h
      exact h
    calc |radialBump2D x₀ r u₁ - radialBump2D x₀ r u₂| * radialBump2D (0 : Euc 2) ρ v * ‖w‖
        ≤ (B * ‖u₁ - u₂‖) * 1 * ‖w‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul h1 hbv.2 hbv.1 (mul_nonneg hB_pos.le (norm_nonneg _))) (norm_nonneg w)
      _ = (B * ‖w‖) * ‖u₁ - u₂‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖u₁ - u₂‖ := mul_le_mul_of_nonneg_right hbw_le (norm_nonneg _)
  have hinj : Function.Injective (slideBump4D x₀ w r ρ) := by
    intro z₁ z₂ hEq
    have hv : euc4SndCLM z₁ = euc4SndCLM z₂ := by
      have := congrArg euc4SndCLM hEq
      rwa [slideBump4D_snd, slideBump4D_snd] at this
    have hu_eq : euc4FstCLM z₁ + (radialBump2D x₀ r (euc4FstCLM z₁) * radialBump2D 0 ρ (euc4SndCLM z₁)) • w =
        euc4FstCLM z₂ + (radialBump2D x₀ r (euc4FstCLM z₂) * radialBump2D 0 ρ (euc4SndCLM z₁)) • w := by
      have := congrArg euc4FstCLM hEq
      unfold slideBump4D at this
      rw [swarmW09B_euc4Fst_prod, swarmW09B_euc4Fst_prod, hv] at this
      simpa [hv] using this
    have hsub : euc4FstCLM z₁ - euc4FstCLM z₂ =
        -((radialBump2D x₀ r (euc4FstCLM z₁) * radialBump2D 0 ρ (euc4SndCLM z₁)) • w -
          (radialBump2D x₀ r (euc4FstCLM z₂) * radialBump2D 0 ρ (euc4SndCLM z₁)) • w) := by
      ext i
      have hi := congrArg (fun a : Euc 2 => a i) hu_eq
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    have hnorm : ‖euc4FstCLM z₁ - euc4FstCLM z₂‖ ≤ (1 / 2 : ℝ) * ‖euc4FstCLM z₁ - euc4FstCLM z₂‖ := by
      calc ‖euc4FstCLM z₁ - euc4FstCLM z₂‖
          = ‖-((radialBump2D x₀ r (euc4FstCLM z₁) * radialBump2D 0 ρ (euc4SndCLM z₁)) • w -
              (radialBump2D x₀ r (euc4FstCLM z₂) * radialBump2D 0 ρ (euc4SndCLM z₁)) • w)‖ := by rw [hsub]
        _ = ‖(radialBump2D x₀ r (euc4FstCLM z₁) * radialBump2D 0 ρ (euc4SndCLM z₁)) • w -
              (radialBump2D x₀ r (euc4FstCLM z₂) * radialBump2D 0 ρ (euc4SndCLM z₁)) • w‖ := norm_neg _
        _ ≤ (1 / 2 : ℝ) * ‖euc4FstCLM z₁ - euc4FstCLM z₂‖ := hpert_lip _ _ _
    have hu : euc4FstCLM z₁ = euc4FstCLM z₂ :=
      sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (euc4FstCLM z₁ - euc4FstCLM z₂)]))
    calc z₁ = euc2ProdToEuc4 (euc4FstCLM z₁, euc4SndCLM z₁) := (euc2ProdToEuc4_euc4ToEuc2Prod z₁).symm
      _ = euc2ProdToEuc4 (euc4FstCLM z₂, euc4SndCLM z₂) := by rw [hu, hv]
      _ = z₂ := euc2ProdToEuc4_euc4ToEuc2Prod z₂
  have hsurj : Function.Surjective (slideBump4D x₀ w r ρ) := by
    intro y
    let y₁ := euc4FstCLM y
    let v := euc4SndCLM y
    let T : Euc 2 → Euc 2 := fun u => y₁ - (radialBump2D x₀ r u * radialBump2D 0 ρ v) • w
    have hT_contr : ContractingWith (⟨1 / 2, by norm_num⟩ : NNReal) T := by
      refine ⟨NNReal.coe_lt_coe.mp (show (1 / 2 : ℝ) < 1 by norm_num), LipschitzWith.of_dist_le_mul fun u₁ u₂ => ?_⟩
      change dist (y₁ - (radialBump2D x₀ r u₁ * radialBump2D 0 ρ v) • w)
        (y₁ - (radialBump2D x₀ r u₂ * radialBump2D 0 ρ v) • w) ≤ (1 / 2 : ℝ) * dist u₁ u₂
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : (y₁ - (radialBump2D x₀ r u₁ * radialBump2D 0 ρ v) • w) -
          (y₁ - (radialBump2D x₀ r u₂ * radialBump2D 0 ρ v) • w) =
          -((radialBump2D x₀ r u₁ * radialBump2D 0 ρ v) • w -
            (radialBump2D x₀ r u₂ * radialBump2D 0 ρ v) • w) := by abel
      rw [hsub, norm_neg]
      exact hpert_lip v u₁ u₂
    let u := hT_contr.fixedPoint T
    have hfp : T u = u := hT_contr.fixedPoint_isFixedPt
    refine ⟨euc2ProdToEuc4 (u, v), ?_⟩
    rw [slideBump4D_apply]
    have hu_sum : u + (radialBump2D x₀ r u * radialBump2D 0 ρ v) • w = y₁ := by
      dsimp only [T] at hfp
      ext i
      have hi := congrArg (fun a : Euc 2 => a i) hfp
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    rw [hu_sum]
    exact euc2ProdToEuc4_euc4ToEuc2Prod y
  -- Block-triangular bijectivity of `fderiv ℝ (slideBump4D x₀ w r ρ) z`:
  have hbij_fd : ∀ z : Euc4, Function.Bijective (fderiv ℝ (slideBump4D x₀ w r ρ) z) := by
    intro z
    have hd := (slideBump4D_contDiff x₀ w r ρ).differentiable (by simp) z
    have hfd_inj : Function.Injective (fderiv ℝ (slideBump4D x₀ w r ρ) z) := by
      rw [injective_iff_map_eq_zero]
      intro h hh
      -- Step 1: `euc4SndCLM h = 0` from `euc4SndCLM ∘ slideBump4D = euc4SndCLM`!
      have hsnd_comp : euc4SndCLM.comp (fderiv ℝ (slideBump4D x₀ w r ρ) z) = euc4SndCLM := by
        have hcomp := (euc4SndCLM.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
        have hfn : (euc4SndCLM ∘ slideBump4D x₀ w r ρ) = euc4SndCLM := funext (slideBump4D_snd x₀ w r ρ)
        rw [hfn, euc4SndCLM.fderiv] at hcomp
        exact hcomp.symm
      have hh2 : euc4SndCLM h = 0 := by
        have := congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L h) hsnd_comp
        simpa [hh] using this.symm
      -- Step 2: Restrict to the `u`-slice `ι(u) = (u, v)` at `v = euc4SndCLM z`!
      let u₀ := euc4FstCLM z
      let v₀ := euc4SndCLM z
      let h₁ := euc4FstCLM h
      let sliceEmb : Euc 2 → Euc4 := fun u => euc2ProdToEuc4 (u, v₀)
      let sliceCLM : Euc 2 →L[ℝ] Euc4 :=
        euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))
      have hslice_fd : HasFDerivAt sliceEmb sliceCLM u₀ := by
        have h1 : HasFDerivAt (fun u : Euc 2 => (u, v₀)) (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)) u₀ :=
          (hasFDerivAt_id u₀).prodMk (hasFDerivAt_const v₀ u₀)
        exact euc2ProdToEuc4CLM.hasFDerivAt.comp u₀ h1
      have hslice_pt : sliceEmb u₀ = z := euc2ProdToEuc4_euc4ToEuc2Prod z
      have hslice_h : sliceCLM h₁ = h := by
        have : sliceCLM h₁ = euc2ProdToEuc4 (h₁, 0) := rfl
        rw [this, ← hh2]
        exact euc2ProdToEuc4_euc4ToEuc2Prod h
      have hd_s : HasFDerivAt (slideBump4D x₀ w r ρ) (fderiv ℝ (slideBump4D x₀ w r ρ) z) (sliceEmb u₀) := by
        rw [hslice_pt]; exact hd.hasFDerivAt
      have hcomp_slice : HasFDerivAt (euc4FstCLM ∘ slideBump4D x₀ w r ρ ∘ sliceEmb)
          (euc4FstCLM.comp ((fderiv ℝ (slideBump4D x₀ w r ρ) z).comp sliceCLM)) u₀ :=
        euc4FstCLM.hasFDerivAt.comp u₀ (hd_s.comp u₀ hslice_fd)
      -- Explicit formula for `euc4FstCLM ∘ slideBump4D ∘ sliceEmb`:
      have hcomp_fn : (euc4FstCLM ∘ slideBump4D x₀ w r ρ ∘ sliceEmb) =
          fun u => u + radialBump2D x₀ r u • (radialBump2D 0 ρ v₀ • w) := by
        funext u
        simp only [Function.comp_apply, sliceEmb, slideBump4D_apply, swarmW09B_euc4Fst_prod, smul_smul]
      have hfd_explicit : HasFDerivAt (fun u : Euc 2 => u + radialBump2D x₀ r u • (radialBump2D 0 ρ v₀ • w))
          (ContinuousLinearMap.id ℝ (Euc 2) +
            (fderiv ℝ (radialBump2D x₀ r) u₀).smulRight (radialBump2D 0 ρ v₀ • w)) u₀ :=
        (hasFDerivAt_id u₀).add
          (((radialBump2D_contDiff x₀ r).differentiable (by simp) u₀).hasFDerivAt.smul_const _)
      rw [hcomp_fn] at hcomp_slice
      have hL_eq := hcomp_slice.unique hfd_explicit
      have hh1_zero : h₁ + fderiv ℝ (radialBump2D x₀ r) u₀ h₁ • (radialBump2D 0 ρ v₀ • w) = 0 := by
        have := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L h₁) hL_eq
        simp only [ContinuousLinearMap.comp_apply, add_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply] at this
        rw [hslice_h, hh, map_zero] at this
        exact this.symm
      have hbv := radialBump2D_mem_Icc (0 : Euc 2) ρ v₀
      have hveq : h₁ = -(fderiv ℝ (radialBump2D x₀ r) u₀ h₁ • (radialBump2D 0 ρ v₀ • w)) :=
        eq_neg_of_add_eq_zero_left hh1_zero
      have hle : ‖h₁‖ ≤ (1 / 2 : ℝ) * ‖h₁‖ := by
        calc ‖h₁‖ = ‖-(fderiv ℝ (radialBump2D x₀ r) u₀ h₁ • (radialBump2D 0 ρ v₀ • w))‖ := congrArg norm hveq
          _ = ‖fderiv ℝ (radialBump2D x₀ r) u₀ h₁ • (radialBump2D 0 ρ v₀ • w)‖ := norm_neg _
          _ = ‖fderiv ℝ (radialBump2D x₀ r) u₀ h₁‖ * (radialBump2D 0 ρ v₀ * ‖w‖) := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hbv.1]
          _ ≤ (‖fderiv ℝ (radialBump2D x₀ r) u₀‖ * ‖h₁‖) * (1 * ‖w‖) :=
              mul_le_mul ((fderiv ℝ (radialBump2D x₀ r) u₀).le_opNorm h₁)
                (mul_le_mul_of_nonneg_right hbv.2 (norm_nonneg w))
                (mul_nonneg hbv.1 (norm_nonneg w))
                (mul_nonneg (norm_nonneg _) (norm_nonneg h₁))
          _ ≤ (B * ‖h₁‖) * (1 * ‖w‖) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hB u₀) (norm_nonneg h₁))
                (mul_nonneg zero_le_one (norm_nonneg w))
          _ = (B * ‖w‖) * ‖h₁‖ := by ring
          _ ≤ (1 / 2 : ℝ) * ‖h₁‖ := mul_le_mul_of_nonneg_right hbw_le (norm_nonneg h₁)
      have hh1 : h₁ = 0 := norm_eq_zero.mp (by linarith [norm_nonneg h₁])
      rw [← hslice_h, hh1, map_zero]
    exact ⟨hfd_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hfd_inj⟩
  -- Smooth inverse by IFT (`ContDiffAt.toOpenPartialHomeomorph`):
  let e : Euc4 ≃ Euc4 := Equiv.ofBijective (slideBump4D x₀ w r ρ) ⟨hinj, hsurj⟩
  have he_symm_cd : ContDiff ℝ ∞ e.symm := by
    rw [contDiff_iff_contDiffAt]
    intro y
    let z := e.symm y
    have hz_eq : slideBump4D x₀ w r ρ z = y := e.apply_symm_apply y
    have hcd_z : ContDiffAt ℝ ∞ (slideBump4D x₀ w r ρ) z := (slideBump4D_contDiff x₀ w r ρ).contDiffAt
    let L : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (slideBump4D x₀ w r ρ) z).toLinearMap (hbij_fd z)).toContinuousLinearEquiv
    have hfd : HasFDerivAt (slideBump4D x₀ w r ρ) (L : Euc4 →L[ℝ] Euc4) z := by
      have hLeq : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (slideBump4D x₀ w r ρ) z :=
        ContinuousLinearMap.ext fun _ => rfl
      rw [hLeq]; exact (hcd_z.differentiableAt (by simp)).hasFDerivAt
    let ph := hcd_z.toOpenPartialHomeomorph (slideBump4D x₀ w r ρ) hfd (by simp)
    have hy_tgt : y ∈ ph.target := by
      rw [← hz_eq]; exact ph.map_source (hcd_z.mem_toOpenPartialHomeomorph_source hfd (by simp))
    have hcd_symm : ContDiffAt ℝ ∞ ph.symm y := by
      have hz_eq' : ph.symm y = z := by
        have hmem := hcd_z.mem_toOpenPartialHomeomorph_source hfd (by simp)
        have h1 : ph z = y := hz_eq
        rw [← h1, ph.left_inv hmem]
      exact ph.contDiffAt_symm hy_tgt (by rw [hz_eq']; exact hfd) (by rw [hz_eq']; exact hcd_z)
    have hev : e.symm =ᶠ[𝓝 y] ph.symm := by
      filter_upwards [ph.open_target.mem_nhds hy_tgt] with u hu
      have h1 : slideBump4D x₀ w r ρ (ph.symm u) = u := ph.right_inv hu
      exact e.injective ((e.apply_symm_apply u).trans h1.symm)
    exact hcd_symm.congr_of_eventuallyEq hev
  let Φ : Euc4 ≃ₜ Euc4 :=
    { toEquiv := e
      continuous_toFun := (slideBump4D_contDiff x₀ w r ρ).continuous
      continuous_invFun := he_symm_cd.continuous }
  refine ⟨Φ, fun _ => rfl, slideBump4D_contDiff x₀ w r ρ, he_symm_cd,
    fun z => ⟨slideBump4D_snd x₀ w r ρ z, by
      have h1 := slideBump4D_snd x₀ w r ρ (Φ.symm z)
      have h2 : slideBump4D x₀ w r ρ (Φ.symm z) = z := Φ.apply_symm_apply z
      rw [h2] at h1; exact h1.symm⟩,
    fun u v hv => slideBump4D_eq_bumpShift2D_of_small_v x₀ w r hρ u hv,
    fun u v huv => ?_⟩
  have h1 : Φ (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v) := by
    rcases huv with hu | hv
    · exact slideBump4D_eq_self_outside_u x₀ w hr ρ hu v
    · exact slideBump4D_eq_self_outside_v x₀ w r hρ u hv
  exact ⟨h1, by calc Φ.symm (euc2ProdToEuc4 (u, v)) = Φ.symm (Φ (euc2ProdToEuc4 (u, v))) := by rw [h1]
    _ = euc2ProdToEuc4 (u, v) := Φ.symm_apply_apply _⟩

/-- **Segment 4D Slice-Slide Diffeomorphism**:
Moves `(a, v) ↦ (b, v)` simultaneously for ALL `‖v‖ ≤ ρ / 2` along a straight segment `[a, b] ⊆ U`
(open `U ⊆ Euc 2`), preserving every `v`-slice identically, with compact support inside
`K_u ×ˢ closedBall 0 (3/4 * ρ)` for a compact subset `K_u ⊆ U`! -/
lemma exists_euc4_sliceSlide_move_segment {U : Set (Euc 2)} (hU : IsOpen U)
    {a b : Euc 2} (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, a + t • (b - a) ∈ U) :
    ∃ K_u : Set (Euc 2), IsCompact K_u ∧ K_u ⊆ U ∧
      ∀ {ρ : ℝ}, 0 < ρ →
        ∃ Φ : Euc4 ≃ₜ Euc4,
          ContDiff ℝ ∞ Φ ∧
          ContDiff ℝ ∞ Φ.symm ∧
          (∀ z, euc4SndCLM (Φ z) = euc4SndCLM z ∧ euc4SndCLM (Φ.symm z) = euc4SndCLM z) ∧
          (∀ v : Euc 2, ‖v‖ ≤ ρ / 2 → Φ (euc2ProdToEuc4 (a, v)) = euc2ProdToEuc4 (b, v)) ∧
          (∀ u v : Euc 2, (u ∉ K_u ∨ 3 / 4 * ρ ≤ ‖v‖) →
            Φ (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v) ∧
            Φ.symm (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v)) := by
  let seg : Set (Euc 2) := (fun t : ℝ => a + t • (b - a)) '' Set.Icc (0 : ℝ) 1
  have hseg_cpt : IsCompact seg :=
    isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))
  have hseg_sub : seg ⊆ U := by rintro _ ⟨t, ht, rfl⟩; exact hseg t ht
  have hrad_ex : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ seg, Metric.closedBall x r ⊆ U := by
    have hpt : ∀ x : Euc 2, ∃ r₀ : ℝ, 0 < r₀ ∧ (x ∈ seg → Metric.ball x (2 * r₀) ⊆ U) := by
      intro x
      by_cases hx : x ∈ seg
      · obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hU x (hseg_sub hx)
        exact ⟨r₀ / 2, half_pos hr₀, fun _ => by simpa [mul_div_cancel₀] using hr₀_sub⟩
      · exact ⟨1, zero_lt_one, fun h => False.elim (hx h)⟩
    choose r₀ hr₀_pos hr₀_sub using hpt
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hseg_cpt.elim_finite_subcover_image
      (fun _ _ => Metric.isOpen_ball) (fun x hx => mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (hr₀_pos x)⟩)
    have ha_seg : a ∈ seg := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    have hs_ne : s.Nonempty := by
      rcases mem_iUnion₂.mp (hs_cov ha_seg) with ⟨c, hc, _⟩; exact ⟨c, hc⟩
    let sFin := hs_fin.toFinset
    have hsFin_ne : sFin.Nonempty := by rcases hs_ne with ⟨c, hc⟩; exact ⟨c, hs_fin.mem_toFinset.mpr hc⟩
    let r := sFin.inf' hsFin_ne r₀ / 2
    have hr_pos : 0 < r := half_pos ((Finset.lt_inf'_iff hsFin_ne).mpr fun c _ => hr₀_pos c)
    refine ⟨r, hr_pos, fun x hx y hy => ?_⟩
    rcases mem_iUnion₂.mp (hs_cov hx) with ⟨c, hcs, hxc⟩
    have hrc : r ≤ r₀ c / 2 := div_le_div_of_nonneg_right
      (Finset.inf'_le r₀ (hs_fin.mem_toFinset.mpr hcs)) (by norm_num)
    refine hr₀_sub c (hs_sub hcs) ?_
    rw [Metric.mem_ball] at hxc ⊢
    have hyx : dist y x ≤ r := Metric.mem_closedBall.mp hy
    linarith [dist_triangle y x c]
  obtain ⟨r, hr_pos, hr_sub⟩ := hrad_ex
  let K_u : Set (Euc 2) := (fun p : Euc 2 × Euc 2 => p.1 + p.2) '' (seg ×ˢ Metric.closedBall (0 : Euc 2) r)
  have hKu_cpt : IsCompact K_u :=
    (hseg_cpt.prod (isCompact_closedBall (0 : Euc 2) r)).image (continuous_fst.add continuous_snd)
  have hKu_sub : K_u ⊆ U := by
    rintro _ ⟨⟨x, d⟩, ⟨hx, hd⟩, rfl⟩
    refine hr_sub x hx ?_
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact mem_closedBall_zero_iff.mp hd
  obtain ⟨η, hη_pos, hstep0⟩ := exists_slideBump4D_diffeo (0 : Euc 2) hr_pos
  obtain ⟨N0, hN0⟩ := exists_nat_gt (‖b - a‖ / η)
  let N : ℕ := max N0 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := le_max_right _ _; exact_mod_cast (by omega : 0 < N)
  let stepW : Euc 2 := ((N : ℝ)⁻¹) • (b - a)
  have hstepW_le : ‖stepW‖ ≤ η := by
    dsimp only [stepW]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hN_pos, inv_mul_eq_div, div_le_iff₀ hN_pos]
    have hle : (N0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left N0 1
    have h1 := (div_lt_iff₀ hη_pos).mp (lt_of_lt_of_le hN0 hle)
    linarith
  refine ⟨K_u, hKu_cpt, hKu_sub, fun {ρ} hρ => ?_⟩
  have hstep_at : ∀ k : ℕ, k < N →
      ∃ Ψ : Euc4 ≃ₜ Euc4,
        ContDiff ℝ ∞ Ψ ∧ ContDiff ℝ ∞ Ψ.symm ∧
        (∀ z, euc4SndCLM (Ψ z) = euc4SndCLM z ∧ euc4SndCLM (Ψ.symm z) = euc4SndCLM z) ∧
        (∀ v : Euc 2, ‖v‖ ≤ ρ / 2 →
          Ψ (euc2ProdToEuc4 (a + ((k : ℝ) / (N : ℝ)) • (b - a), v)) =
            euc2ProdToEuc4 (a + (((k + 1 : ℕ) : ℝ) / (N : ℝ)) • (b - a), v)) ∧
        (∀ u v : Euc 2, (u ∉ K_u ∨ 3 / 4 * ρ ≤ ‖v‖) →
          Ψ (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v) ∧
          Ψ.symm (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v)) := by
    intro k hk
    let xk : Euc 2 := a + ((k : ℝ) / (N : ℝ)) • (b - a)
    have hxk_seg : xk ∈ seg := ⟨(k : ℝ) / (N : ℝ),
      ⟨div_nonneg (Nat.cast_nonneg k) hN_pos.le, (div_le_one hN_pos).mpr (by exact_mod_cast hk.le)⟩, rfl⟩
    obtain ⟨Φ₀, _, hΦ₀_cd, hΦ₀_scd, hΦ₀_snd, hΦ₀_sm, hΦ₀_out⟩ := hstep0 hρ stepW hstepW_le
    let shift4 : Euc4 := euc2ProdToEuc4 (xk, 0)
    let T : Euc4 ≃ₜ Euc4 := Homeomorph.addRight shift4
    let Ψ : Euc4 ≃ₜ Euc4 := (T.symm.trans Φ₀).trans T
    have hT_cd : ContDiff ℝ ∞ T := contDiff_id.add contDiff_const
    have hTs_cd : ContDiff ℝ ∞ T.symm := contDiff_id.sub contDiff_const
    have hT_prod : ∀ u v : Euc 2, T (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u + xk, v) := fun u v => by
      change euc2ProdToEuc4 (u, v) + euc2ProdToEuc4 (xk, 0) = euc2ProdToEuc4 (u + xk, v)
      ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    have hTs_prod : ∀ u v : Euc 2, T.symm (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u - xk, v) := fun u v => by
      change euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (xk, 0) = euc2ProdToEuc4 (u - xk, v)
      ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    have hsnd_shift : euc4SndCLM shift4 = 0 := swarmW09B_euc4Snd_prod xk 0
    refine ⟨Ψ, hT_cd.comp (hΦ₀_cd.comp hTs_cd), hT_cd.comp (hΦ₀_scd.comp hTs_cd), fun z => ?_, fun v hv => ?_, fun u v huv => ?_⟩
    · constructor
      · change euc4SndCLM (Φ₀ (z - shift4) + shift4) = euc4SndCLM z
        rw [map_add, hsnd_shift, add_zero, (hΦ₀_snd _).1, map_sub, hsnd_shift, sub_zero]
      · change euc4SndCLM (Φ₀.symm (z - shift4) + shift4) = euc4SndCLM z
        rw [map_add, hsnd_shift, add_zero, (hΦ₀_snd _).2, map_sub, hsnd_shift, sub_zero]
    · change T (Φ₀ (T.symm (euc2ProdToEuc4 (xk, v)))) = _
      rw [hTs_prod, sub_self, hΦ₀_sm 0 v hv, bumpShift2D_at_center 0 stepW hr_pos, zero_add, hT_prod]
      congr 1; refine Prod.ext ?_ rfl
      dsimp only [xk, stepW]
      rw [Nat.cast_succ, add_div, add_smul, one_div]; abel
    · have hout : 3 / 4 * r ≤ ‖(u - xk) - 0‖ ∨ 3 / 4 * ρ ≤ ‖v‖ := by
        rcases huv with hu | hv
        · left
          rw [sub_zero]
          by_contra hlt; push Not at hlt
          apply hu
          refine ⟨(xk, u - xk), ⟨hxk_seg, mem_closedBall_zero_iff.mpr (by linarith)⟩, add_sub_cancel xk u⟩
        · exact Or.inr hv
      obtain ⟨h1, h2⟩ := hΦ₀_out (u - xk) v hout
      constructor
      · change T (Φ₀ (T.symm (euc2ProdToEuc4 (u, v)))) = _
        rw [hTs_prod, h1, hT_prod, sub_add_cancel]
      · change T (Φ₀.symm (T.symm (euc2ProdToEuc4 (u, v)))) = _
        rw [hTs_prod, h2, hT_prod, sub_add_cancel]
  have hind : ∀ m : ℕ, m ≤ N →
      ∃ Φ : Euc4 ≃ₜ Euc4,
        ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
        (∀ z, euc4SndCLM (Φ z) = euc4SndCLM z ∧ euc4SndCLM (Φ.symm z) = euc4SndCLM z) ∧
        (∀ v : Euc 2, ‖v‖ ≤ ρ / 2 →
          Φ (euc2ProdToEuc4 (a, v)) = euc2ProdToEuc4 (a + ((m : ℝ) / (N : ℝ)) • (b - a), v)) ∧
        (∀ u v : Euc 2, (u ∉ K_u ∨ 3 / 4 * ρ ≤ ‖v‖) →
          Φ (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v) ∧
          Φ.symm (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v)) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨Homeomorph.refl _, contDiff_id, contDiff_id, fun _ => ⟨rfl, rfl⟩,
        fun v _ => by simp, fun _ _ _ => ⟨rfl, rfl⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨Φ₁, h1cd, h1scd, h1snd, h1pt, h1out⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨Ψ, h2cd, h2scd, h2snd, h2pt, h2out⟩ := hstep_at k hk
      refine ⟨Φ₁.trans Ψ, h2cd.comp h1cd, h1scd.comp h2scd,
        fun z => ⟨by change euc4SndCLM (Ψ (Φ₁ z)) = _; rw [(h2snd _).1, (h1snd _).1],
                  by change euc4SndCLM (Φ₁.symm (Ψ.symm z)) = _; rw [(h1snd _).2, (h2snd _).2]⟩,
        fun v hv => by change Ψ (Φ₁ _) = _; rw [h1pt v hv, h2pt v hv],
        fun u v huv => ⟨by change Ψ (Φ₁ _) = _; rw [(h1out u v huv).1, (h2out u v huv).1],
                        by change Φ₁.symm (Ψ.symm _) = _; rw [(h2out u v huv).2, (h1out u v huv).2]⟩⟩
  obtain ⟨Φ, hcd, hscd, hsnd, hpt, hout⟩ := hind N le_rfl
  refine ⟨Φ, hcd, hscd, hsnd, fun v hv => ?_, hout⟩
  rw [hpt v hv, div_self hN_pos.ne', one_smul, add_sub_cancel]

/-- **One-Point 4D Slice-Slide Diffeomorphism**:
Moves `(a, v) ↦ (b, v)` simultaneously for ALL `‖v‖ ≤ ρ / 2` inside `Metric.ball 0 R \ F`
(finite forbidden `F`), preserving every `v`-slice identically, with compact support inside
`K_u ×ˢ closedBall 0 (3/4 * ρ)` for a compact `K_u ⊆ Metric.ball 0 R \ F`! -/
lemma exists_euc4_sliceSlide_move_one_point {R : ℝ} (hR : 0 < R)
    {F : Set (Euc 2)} (hF : F.Finite)
    {a b : Euc 2} (ha : a ∈ Metric.ball (0 : Euc 2) R) (hb : b ∈ Metric.ball (0 : Euc 2) R)
    (haF : a ∉ F) (hbF : b ∉ F) :
    ∃ K_u : Set (Euc 2), IsCompact K_u ∧ K_u ⊆ Metric.ball (0 : Euc 2) R \ F ∧
      ∀ {ρ : ℝ}, 0 < ρ →
        ∃ Φ : Euc4 ≃ₜ Euc4,
          ContDiff ℝ ∞ Φ ∧
          ContDiff ℝ ∞ Φ.symm ∧
          (∀ z, euc4SndCLM (Φ z) = euc4SndCLM z ∧ euc4SndCLM (Φ.symm z) = euc4SndCLM z) ∧
          (∀ v : Euc 2, ‖v‖ ≤ ρ / 2 → Φ (euc2ProdToEuc4 (a, v)) = euc2ProdToEuc4 (b, v)) ∧
          (∀ u v : Euc 2, (u ∉ K_u ∨ 3 / 4 * ρ ≤ ‖v‖) →
            Φ (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v) ∧
            Φ.symm (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v)) := by
  -- Find a waypoint `m ∈ Metric.ball 0 R` avoiding the finitely many lines through `{a, b}` and `F`:
  let BadLines : Set (Euc 2) :=
    ⋃ x ∈ ({a, b} : Set (Euc 2)), ⋃ q ∈ F, {u : Euc 2 | ∃ t : ℝ, u = x + t • (q - x)}
  have hex_mid : ∃ m : Euc 2, m ∈ Metric.ball (0 : Euc 2) R ∧ m ∉ BadLines := by
    let r0 : ℝ := min (R / 4) (1 / 4)
    have hr0 : 0 < r0 := lt_min (by positivity) (by norm_num)
    let para : ℝ → Euc 2 := fun s => WithLp.toLp 2 ![s, s ^ 2]
    have hpara_in : ∀ s ∈ Set.Ioo (0 : ℝ) r0, para s ∈ Metric.ball (0 : Euc 2) R := fun s hs => by
      rw [mem_ball_zero_iff]
      have hs0 : 0 < s := hs.1
      have hs1 : s < R / 4 := lt_of_lt_of_le hs.2 (min_le_left _ _)
      have hs2 : s < 1 / 4 := lt_of_lt_of_le hs.2 (min_le_right _ _)
      have hsq : ‖para s‖ ^ 2 < R ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [para, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.norm_eq_abs, sq_abs]
        have hs_sq1 : s ^ 2 ≤ 1 := by nlinarith
        have h4 : (s ^ 2) ^ 2 ≤ s ^ 2 := by rw [sq]; exact mul_le_of_le_one_right (sq_nonneg s) hs_sq1
        have hs_R : s ^ 2 < R ^ 2 / 16 := by nlinarith
        nlinarith
      nlinarith [norm_nonneg (para s)]
    have hline_fin : ∀ x q : Euc 2, x ≠ q →
        {s : ℝ | ∃ t : ℝ, para s = x + t • (q - x)}.Finite := by
      intro x q hxq
      let A : ℝ := q 0 - x 0
      let B : ℝ := q 1 - x 1
      have hAB : A ≠ 0 ∨ B ≠ 0 := by
        by_contra h; push Not at h
        exact hxq (by ext i; fin_cases i <;> [exact (sub_eq_zero.mp h.1).symm; exact (sub_eq_zero.mp h.2).symm])
      let P : Polynomial ℝ :=
        Polynomial.C (B * x 0 - A * x 1) + Polynomial.C (-B) * Polynomial.X + Polynomial.C A * Polynomial.X ^ 2
      have hP_ne : P ≠ 0 := by
        intro hP0
        rcases hAB with hA | hB
        · have hc := congrArg (fun p : Polynomial ℝ => p.coeff 2) hP0
          simp [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc; exact hA hc
        · have hc := congrArg (fun p : Polynomial ℝ => p.coeff 1) hP0
          simp [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc; exact hB hc
      refine (P.roots.toFinset.finite_toSet).subset fun s ⟨t, ht⟩ => ?_
      have h0 : s = x 0 + t * A := by
        have := congrArg (fun v : Euc 2 => v 0) ht; simpa [para, A] using this
      have h1 : s ^ 2 = x 1 + t * B := by
        have := congrArg (fun v : Euc 2 => v 1) ht; simpa [para, B] using this
      have heval : P.eval s = 0 := by
        simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_pow]
        rw [h1, h0]; ring
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr heval)
    have hbad_fin : (para ⁻¹' BadLines).Finite := by
      have hEq : para ⁻¹' BadLines =
          ⋃ x ∈ ({a, b} : Set (Euc 2)), ⋃ q ∈ F, {s : ℝ | ∃ t : ℝ, para s = x + t • (q - x)} := by
        ext s; simp [BadLines]
      rw [hEq]
      refine ((Set.finite_singleton b).insert a).biUnion fun x hx => hF.biUnion fun q hq => hline_fin x q ?_
      rintro rfl
      rcases hx with rfl | rfl <;> [exact haF hq; exact hbF hq]
    obtain ⟨s, hsIoo, hsNot⟩ := ((Set.Ioo_infinite hr0).sdiff hbad_fin).nonempty
    exact ⟨para s, hpara_in s hsIoo, hsNot⟩
  obtain ⟨m, hm_ball, hm_notBad⟩ := hex_mid
  have hseg_avoid : ∀ x : Euc 2, x ∈ ({a, b} : Set (Euc 2)) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (m - x) ∉ F := by
    intro x hx t ht hmemF
    by_cases ht0 : t = 0
    · rw [ht0, zero_smul, add_zero] at hmemF
      rcases hx with rfl | rfl <;> [exact haF hmemF; exact hbF hmemF]
    · apply hm_notBad
      refine mem_iUnion₂.mpr ⟨x, hx, mem_iUnion₂.mpr ⟨x + t • (m - x), hmemF, t⁻¹, ?_⟩⟩
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht0, one_smul, add_sub_cancel]
  let U : Set (Euc 2) := Metric.ball (0 : Euc 2) R \ F
  have hU_open : IsOpen U := Metric.isOpen_ball.sdiff hF.isClosed
  have hseg1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, a + t • (m - a) ∈ U := fun t ht =>
    ⟨by
      have hconv := convex_ball (0 : Euc 2) R ha hm_ball (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have heq : (1 - t) • a + t • m = a + t • (m - a) := by rw [sub_smul, one_smul, smul_sub]; abel
      rwa [heq] at hconv,
     hseg_avoid a (Or.inl rfl) t ht⟩
  have hseg2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, m + t • (b - m) ∈ U := fun t ht =>
    ⟨by
      have hconv := convex_ball (0 : Euc 2) R hm_ball hb (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have heq : (1 - t) • m + t • b = m + t • (b - m) := by rw [sub_smul, one_smul, smul_sub]; abel
      rwa [heq] at hconv,
     by
      have heq : m + t • (b - m) = b + (1 - t) • (m - b) := by
        rw [sub_smul, one_smul, smul_sub, smul_sub]; abel
      rw [heq]
      exact hseg_avoid b (Or.inr rfl) (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  obtain ⟨K₁, hK₁_cpt, hK₁_sub, h1⟩ := exists_euc4_sliceSlide_move_segment hU_open hseg1
  obtain ⟨K₂, hK₂_cpt, hK₂_sub, h2⟩ := exists_euc4_sliceSlide_move_segment hU_open hseg2
  refine ⟨K₁ ∪ K₂, hK₁_cpt.union hK₂_cpt, Set.union_subset hK₁_sub hK₂_sub, fun {ρ} hρ => ?_⟩
  obtain ⟨Φ₁, h1cd, h1scd, h1snd, h1pt, h1out⟩ := h1 hρ
  obtain ⟨Φ₂, h2cd, h2scd, h2snd, h2pt, h2out⟩ := h2 hρ
  refine ⟨Φ₁.trans Φ₂, h2cd.comp h1cd, h1scd.comp h2scd,
    fun z => ⟨by change euc4SndCLM (Φ₂ (Φ₁ z)) = _; rw [(h2snd _).1, (h1snd _).1],
              by change euc4SndCLM (Φ₁.symm (Φ₂.symm z)) = _; rw [(h1snd _).2, (h2snd _).2]⟩,
    fun v hv => by change Φ₂ (Φ₁ _) = _; rw [h1pt v hv, h2pt v hv],
    fun u v huv => ?_⟩
  have h1' : u ∉ K₁ ∨ 3 / 4 * ρ ≤ ‖v‖ := huv.imp (fun h hu => h (Or.inl hu)) id
  have h2' : u ∉ K₂ ∨ 3 / 4 * ρ ≤ ‖v‖ := huv.imp (fun h hu => h (Or.inr hu)) id
  exact ⟨by change Φ₂ (Φ₁ _) = _; rw [(h1out u v h1').1, (h2out u v h2').1],
         by change Φ₁.symm (Φ₂.symm _) = _; rw [(h2out u v h2').2, (h1out u v h1').2]⟩

/-- **Multi-Point 4D Slice-Slide Diffeomorphism**:
Given `R > 0`, finite forbidden set `F ⊆ Euc 2`, and two injective tuples `p q : Fin N → Euc 2`
inside `Metric.ball 0 R \ F`, constructs a SINGLE compact set `K_u ⊆ Metric.ball 0 R \ F` such that
for EVERY `ρ > 0`, there is a global `C^∞` diffeomorphism `Φ : Euc4 ≃ₜ Euc4` that:
- preserves EVERY `v`-slice identically (`euc4SndCLM (Φ z) = euc4SndCLM z`),
- moves `(p k, v) ↦ (q k, v)` simultaneously for ALL `k : Fin N` and ALL `‖v‖ ≤ ρ / 2`,
- equals `id` pointwise whenever `u ∉ K_u` OR `3 / 4 * ρ ≤ ‖v‖`!
(Note that `K_u` is independent of `ρ`, which lets us choose `ρ > 0` AFTER `K_u` to guarantee
disjointness from `Obs`, other dual spheres, and embeddedness of the framing tube!) -/
theorem exists_euc4_sliceSlide_moving_finite_points {R : ℝ} (hR : 0 < R)
    {F : Set (Euc 2)} (hF : F.Finite)
    {N : ℕ} (p q : Fin N → Euc 2)
    (hp_inj : Function.Injective p) (hq_inj : Function.Injective q)
    (hp_ball : ∀ k, p k ∈ Metric.ball (0 : Euc 2) R)
    (hq_ball : ∀ k, q k ∈ Metric.ball (0 : Euc 2) R)
    (hp_F : ∀ k, p k ∉ F) (hq_F : ∀ k, q k ∉ F) :
    ∃ K_u : Set (Euc 2), IsCompact K_u ∧ K_u ⊆ Metric.ball (0 : Euc 2) R \ F ∧
      ∀ {ρ : ℝ}, 0 < ρ →
        ∃ Φ : Euc4 ≃ₜ Euc4,
          ContDiff ℝ ∞ Φ ∧
          ContDiff ℝ ∞ Φ.symm ∧
          (∀ z, euc4SndCLM (Φ z) = euc4SndCLM z ∧ euc4SndCLM (Φ.symm z) = euc4SndCLM z) ∧
          (∀ k (v : Euc 2), ‖v‖ ≤ ρ / 2 → Φ (euc2ProdToEuc4 (p k, v)) = euc2ProdToEuc4 (q k, v)) ∧
          (∀ u v : Euc 2, (u ∉ K_u ∨ 3 / 4 * ρ ≤ ‖v‖) →
            Φ (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v) ∧
            Φ.symm (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v)) := by
  have hmove_disj : ∀ (a b : Fin N → Euc 2),
      Function.Injective a → Function.Injective b →
      (∀ k, a k ∈ Metric.ball (0 : Euc 2) R) → (∀ k, b k ∈ Metric.ball (0 : Euc 2) R) →
      (∀ k, a k ∉ F) → (∀ k, b k ∉ F) →
      Disjoint (Set.range a) (Set.range b) →
      ∃ K_u : Set (Euc 2), IsCompact K_u ∧ K_u ⊆ Metric.ball (0 : Euc 2) R \ F ∧
        ∀ {ρ : ℝ}, 0 < ρ →
          ∃ Φ : Euc4 ≃ₜ Euc4,
            ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
            (∀ z, euc4SndCLM (Φ z) = euc4SndCLM z ∧ euc4SndCLM (Φ.symm z) = euc4SndCLM z) ∧
            (∀ k (v : Euc 2), ‖v‖ ≤ ρ / 2 → Φ (euc2ProdToEuc4 (a k, v)) = euc2ProdToEuc4 (b k, v)) ∧
            (∀ u v : Euc 2, (u ∉ K_u ∨ 3 / 4 * ρ ≤ ‖v‖) →
              Φ (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v) ∧
              Φ.symm (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v)) := by
    intro a b ha_inj hb_inj ha_B hb_B ha_F hb_F hab_disj
    have hind : ∀ m : ℕ, m ≤ N →
        ∃ K_u : Set (Euc 2), IsCompact K_u ∧ K_u ⊆ Metric.ball (0 : Euc 2) R \ F ∧
          ∀ {ρ : ℝ}, 0 < ρ →
            ∃ Φ : Euc4 ≃ₜ Euc4,
              ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
              (∀ z, euc4SndCLM (Φ z) = euc4SndCLM z ∧ euc4SndCLM (Φ.symm z) = euc4SndCLM z) ∧
              (∀ k : Fin N, k.1 < m → ∀ v : Euc 2, ‖v‖ ≤ ρ / 2 →
                Φ (euc2ProdToEuc4 (a k, v)) = euc2ProdToEuc4 (b k, v)) ∧
              (∀ k : Fin N, m ≤ k.1 → ∀ v : Euc 2, ‖v‖ ≤ ρ / 2 →
                Φ (euc2ProdToEuc4 (a k, v)) = euc2ProdToEuc4 (a k, v)) ∧
              (∀ u v : Euc 2, (u ∉ K_u ∨ 3 / 4 * ρ ≤ ‖v‖) →
                Φ (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v) ∧
                Φ.symm (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v)) := by
      intro m
      induction m with
      | zero =>
        intro _
        exact ⟨∅, isCompact_empty, Set.empty_subset _, fun _ =>
          ⟨Homeomorph.refl _, contDiff_id, contDiff_id, fun _ => ⟨rfl, rfl⟩,
            fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩⟩
      | succ m ih =>
        intro hm
        obtain ⟨K₁, hK₁_cpt, hK₁_sub, h1⟩ := ih (Nat.le_of_succ_le hm)
        let k₀ : Fin N := ⟨m, hm⟩
        let F_step : Set (Euc 2) :=
          F ∪ (fun k : {k : Fin N // k.1 < m} => b k.1) '' Set.univ ∪
            (fun k : {k : Fin N // m < k.1} => a k.1) '' Set.univ
        have hFstep_fin : F_step.Finite :=
          (hF.union (Set.finite_univ.image _)).union (Set.finite_univ.image _)
        have hak₀_not : a k₀ ∉ F_step := by
          rintro ((h | ⟨⟨k, hk⟩, _, heq⟩) | ⟨⟨k, hk⟩, _, heq⟩)
          · exact ha_F k₀ h
          · exact Set.disjoint_left.mp hab_disj ⟨k₀, rfl⟩ ⟨k, heq⟩
          · have : k = k₀ := ha_inj heq; subst this; exact lt_irrefl m hk
        have hbk₀_not : b k₀ ∉ F_step := by
          rintro ((h | ⟨⟨k, hk⟩, _, heq⟩) | ⟨⟨k, hk⟩, _, heq⟩)
          · exact hb_F k₀ h
          · have : k = k₀ := hb_inj heq; subst this; exact lt_irrefl m hk
          · exact Set.disjoint_left.mp hab_disj ⟨k, heq⟩ ⟨k₀, rfl⟩
        obtain ⟨K₂, hK₂_cpt, hK₂_sub, h2⟩ :=
          exists_euc4_sliceSlide_move_one_point hR hFstep_fin (ha_B k₀) (hb_B k₀) hak₀_not hbk₀_not
        have hK₂_subF : K₂ ⊆ Metric.ball (0 : Euc 2) R \ F :=
          hK₂_sub.trans (Set.sdiff_subset_sdiff_right (Set.subset_union_left.trans Set.subset_union_left))
        refine ⟨K₁ ∪ K₂, hK₁_cpt.union hK₂_cpt, Set.union_subset hK₁_sub hK₂_subF, fun {ρ} hρ => ?_⟩
        obtain ⟨Φ₁, h1cd, h1scd, h1snd, h1lt, h1ge, h1out⟩ := h1 hρ
        obtain ⟨Ψ, h2cd, h2scd, h2snd, h2pt, h2out⟩ := h2 hρ
        refine ⟨Φ₁.trans Ψ, h2cd.comp h1cd, h1scd.comp h2scd,
          fun z => ⟨by change euc4SndCLM (Ψ (Φ₁ z)) = _; rw [(h2snd _).1, (h1snd _).1],
                    by change euc4SndCLM (Φ₁.symm (Ψ.symm z)) = _; rw [(h1snd _).2, (h2snd _).2]⟩,
          fun k hk v hv => ?_, fun k hk v hv => ?_, fun u v huv => ?_⟩
        · change Ψ (Φ₁ _) = _
          by_cases hkm : k.1 < m
          · rw [h1lt k hkm v hv]
            exact (h2out (b k) v (Or.inl fun hbK =>
              (hK₂_sub hbK).2 (Or.inl (Or.inr ⟨⟨k, hkm⟩, trivial, rfl⟩)))).1
          · have hkeq : k = k₀ := Fin.ext (by dsimp only [k₀]; omega)
            rw [hkeq, h1ge k₀ le_rfl v hv, h2pt v hv]
        · change Ψ (Φ₁ _) = _
          have hkm : m < k.1 := by omega
          rw [h1ge k (Nat.le_of_succ_le hk) v hv]
          exact (h2out (a k) v (Or.inl fun haK =>
            (hK₂_sub haK).2 (Or.inr ⟨⟨k, hkm⟩, trivial, rfl⟩))).1
        · have h1' : u ∉ K₁ ∨ 3 / 4 * ρ ≤ ‖v‖ := huv.imp (fun h hu => h (Or.inl hu)) id
          have h2' : u ∉ K₂ ∨ 3 / 4 * ρ ≤ ‖v‖ := huv.imp (fun h hu => h (Or.inr hu)) id
          exact ⟨by change Ψ (Φ₁ _) = _; rw [(h1out u v h1').1, (h2out u v h2').1],
                 by change Φ₁.symm (Ψ.symm _) = _; rw [(h2out u v h2').2, (h1out u v h1').2]⟩
    obtain ⟨K_u, hKcpt, hKsub, hres⟩ := hind N le_rfl
    refine ⟨K_u, hKcpt, hKsub, fun {ρ} hρ => ?_⟩
    obtain ⟨Φ, hcd, hscd, hsnd, hlt, _, hout⟩ := hres hρ
    exact ⟨Φ, hcd, hscd, hsnd, fun k => hlt k k.2, hout⟩
  -- Choose an intermediate injective tuple `t : Fin N → Euc 2` inside `Metric.ball 0 R` disjoint from
  -- `F ∪ range p ∪ range q`!
  let Avoid : Set (Euc 2) := F ∪ Set.range p ∪ Set.range q
  have hAvoid_fin : Avoid.Finite := (hF.union (Set.finite_range p)).union (Set.finite_range q)
  have hts_ex : ∃ t : Fin N → Euc 2, Function.Injective t ∧
      (∀ k, t k ∈ Metric.ball (0 : Euc 2) R) ∧ (∀ k, t k ∉ Avoid) := by
    let line : ℝ → Euc 2 := fun s => WithLp.toLp 2 ![s, 0]
    have hline_inj : Function.Injective line := fun s₁ s₂ h => by
      have := congrArg (fun v : Euc 2 => v 0) h; simpa [line] using this
    have hline_in : ∀ s ∈ Set.Ioo (0 : ℝ) R, line s ∈ Metric.ball (0 : Euc 2) R := fun s hs => by
      rw [mem_ball_zero_iff]
      have hsq : ‖line s‖ ^ 2 = s ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [line]
      nlinarith [norm_nonneg (line s), hs.1, hs.2]
    have hinf : ((Set.Ioo (0 : ℝ) R) \ (line ⁻¹' Avoid)).Infinite :=
      (Set.Ioo_infinite hR).sdiff (hAvoid_fin.preimage hline_inj.injOn)
    obtain ⟨sFin, hsFin_sub, hsFin_card⟩ := hinf.exists_subset_card_eq N
    let eFin : Fin N ≃ sFin := (Fintype.equivFinOfCardEq (by simpa using hsFin_card)).symm
    refine ⟨fun k => line (eFin k).1, hline_inj.comp (Subtype.val_injective.comp eFin.injective),
      fun k => hline_in _ (hsFin_sub (eFin k).2).1, fun k => (hsFin_sub (eFin k).2).2⟩
  obtain ⟨t, ht_inj, ht_ball, ht_avoid⟩ := hts_ex
  have ht_F : ∀ k, t k ∉ F := fun k h => ht_avoid k (Or.inl (Or.inl h))
  have hpt_disj : Disjoint (Set.range p) (Set.range t) := by
    rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    exact ht_avoid j (Or.inl (Or.inr ⟨i, hj.symm⟩))
  have htq_disj : Disjoint (Set.range t) (Set.range q) := by
    rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    exact ht_avoid i (Or.inr ⟨j, hj⟩)
  obtain ⟨K₁, hK₁_cpt, hK₁_sub, h1⟩ := hmove_disj p t hp_inj ht_inj hp_ball ht_ball hp_F ht_F hpt_disj
  obtain ⟨K₂, hK₂_cpt, hK₂_sub, h2⟩ := hmove_disj t q ht_inj hq_inj ht_ball hq_ball ht_F hq_F htq_disj
  refine ⟨K₁ ∪ K₂, hK₁_cpt.union hK₂_cpt, Set.union_subset hK₁_sub hK₂_sub, fun {ρ} hρ => ?_⟩
  obtain ⟨Φ₁, h1cd, h1scd, h1snd, h1pt, h1out⟩ := h1 hρ
  obtain ⟨Φ₂, h2cd, h2scd, h2snd, h2pt, h2out⟩ := h2 hρ
  refine ⟨Φ₁.trans Φ₂, h2cd.comp h1cd, h1scd.comp h2scd,
    fun z => ⟨by change euc4SndCLM (Φ₂ (Φ₁ z)) = _; rw [(h2snd _).1, (h1snd _).1],
              by change euc4SndCLM (Φ₁.symm (Φ₂.symm z)) = _; rw [(h1snd _).2, (h2snd _).2]⟩,
    fun k v hv => by change Φ₂ (Φ₁ _) = _; rw [h1pt k v hv, h2pt k v hv],
    fun u v huv => ?_⟩
  have h1' : u ∉ K₁ ∨ 3 / 4 * ρ ≤ ‖v‖ := huv.imp (fun h hu => h (Or.inl hu)) id
  have h2' : u ∉ K₂ ∨ 3 / 4 * ρ ≤ ‖v‖ := huv.imp (fun h hu => h (Or.inr hu)) id
  exact ⟨by change Φ₂ (Φ₁ _) = _; rw [(h1out u v h1').1, (h2out u v h2').1],
         by change Φ₁.symm (Φ₂.symm _) = _; rw [(h2out u v h2').2, (h1out u v h1').2]⟩

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Manifold Tube Lift of a Compactly Supported `Euc4` Diffeomorphism**:
Given ANY open `Ω ⊆ Euc4`, ANY smooth regular injective map `Ψ : Euc4 → M` on `Ω`, and ANY global
`C^∞` diffeomorphism `g : Euc4 ≃ₜ Euc4` supported inside a compact subset `K₀ ⊆ Ω`, constructs a
global `SmoothDiffeo4D M` `Φ` agreeing with `Ψ ∘ g ∘ Ψ⁻¹` on `Ψ '' Ω` and equal to `id` outside
the compact set `Ψ '' K₀`! -/
theorem swarmW09B_lift_euc4_diffeo_to_manifold
    {Ω K₀ : Set Euc4} (hΩ_open : IsOpen Ω) (hK₀_cpt : IsCompact K₀) (hK₀_sub : K₀ ⊆ Ω)
    {Ψ : Euc4 → M}
    (hΨ_md : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ Ω)
    (hΨ_bij : ∀ z ∈ Ω, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ z) ∘ Ψ) z))
    (hΨ_inj : Set.InjOn Ψ Ω)
    (g : Euc4 ≃ₜ Euc4) (hg_cd : ContDiff ℝ ∞ g) (hg_scd : ContDiff ℝ ∞ g.symm)
    (hg_supp : ∀ z : Euc4, z ∉ K₀ → g z = z ∧ g.symm z = z) :
    ∃ Φ : SmoothDiffeo4D M,
      (∀ z ∈ Ω, Φ (Ψ z) = Ψ (g z) ∧ Φ.toHomeomorph.symm (Ψ z) = Ψ (g.symm z)) ∧
      (∀ x : M, x ∉ Ψ '' K₀ → Φ x = x ∧ Φ.toHomeomorph.symm x = x) := by
  classical
  -- `g` and `g.symm` map `Ω` into `Ω`!
  have hg_maps_Ω : ∀ z ∈ Ω, g z ∈ Ω := fun z hz => by
    by_cases h : z ∈ K₀
    · by_contra hnot
      have h1 : g.symm (g z) = g z := (hg_supp (g z) (fun hk => hnot (hK₀_sub hk))).2
      rw [g.symm_apply_apply] at h1
      exact hnot (h1 ▸ hz)
    · rw [(hg_supp z h).1]; exact hz
  have hgs_maps_Ω : ∀ z ∈ Ω, g.symm z ∈ Ω := fun z hz => by
    by_cases h : z ∈ K₀
    · by_contra hnot
      have h1 : g (g.symm z) = g.symm z := (hg_supp (g.symm z) (fun hk => hnot (hK₀_sub hk))).1
      rw [g.apply_symm_apply] at h1
      exact hnot (h1 ▸ hz)
    · rw [(hg_supp z h).2]; exact hz
  -- Local `C^∞` inverse of `Ψ` around EVERY `z ∈ Ω` via IFT:
  have hloc_inv : ∀ z ∈ Ω, ∃ U : Set M, IsOpen U ∧ Ψ z ∈ U ∧ U ⊆ Ψ '' Ω ∧
      ∃ inv : M → Euc4, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv U ∧
        (∀ x ∈ U, inv x ∈ Ω ∧ Ψ (inv x) = x) := by
    intro z hz
    let e := chartAt Euc4 (Ψ z)
    have hsrc : Ψ z ∈ e.source := mem_chart_source Euc4 (Ψ z)
    have hcd_z : ContDiffAt ℝ ∞ (e ∘ Ψ) z := by
      have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ Ψ) z :=
        (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (Ψ z)) hsrc).comp z
          (hΨ_md.contMDiffAt (hΩ_open.mem_nhds hz))
      exact contMDiffAt_iff_contDiffAt.mp hmd
    let L : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (e ∘ Ψ) z).toLinearMap (hΨ_bij z hz)).toContinuousLinearEquiv
    have hfd : HasFDerivAt (e ∘ Ψ) (L : Euc4 →L[ℝ] Euc4) z := by
      have hLeq : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ Ψ) z := ContinuousLinearMap.ext fun _ => rfl
      rw [hLeq]; exact (hcd_z.differentiableAt (by simp)).hasFDerivAt
    let ph := hcd_z.toOpenPartialHomeomorph (e ∘ Ψ) hfd (by simp)
    have hz_ph : z ∈ ph.source := hcd_z.mem_toOpenPartialHomeomorph_source hfd (by simp)
    -- Open domain `W ⊆ ph.source ∩ Ω ∩ Ψ⁻¹(e.source)` around `z`:
    have hopen_pre : IsOpen (ph.source ∩ Ω ∩ Ψ ⁻¹' e.source) := by
      have hcont := (hΨ_md.continuousOn)
      have h1 : IsOpen ((Ω ∩ Ψ ⁻¹' e.source)) := by
        have := hcont.isOpen_inter_preimage hΩ_open e.open_source
        exact this
      have hEq : ph.source ∩ Ω ∩ Ψ ⁻¹' e.source = ph.source ∩ (Ω ∩ Ψ ⁻¹' e.source) := by
        ext w; simp [and_assoc]
      rw [hEq]; exact ph.open_source.inter h1
    let W : Set Euc4 := ph.source ∩ Ω ∩ Ψ ⁻¹' e.source
    have hzW : z ∈ W := ⟨⟨hz_ph, hz⟩, hsrc⟩
    let V_euc : Set Euc4 := ph.target ∩ ph.symm ⁻¹' W ∩ e.target
    have hV_open : IsOpen V_euc :=
      (ph.continuousOn_symm.isOpen_inter_preimage ph.open_target hopen_pre).inter e.open_target
    have hV_mem : e (Ψ z) ∈ V_euc := by
      refine ⟨⟨ph.map_source hz_ph, ?_⟩, e.map_source hsrc⟩
      show ph.symm (ph z) ∈ W
      rw [ph.left_inv hz_ph]; exact hzW
    let U : Set M := e.source ∩ e ⁻¹' V_euc
    have hU_open : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source hV_open
    have hzU : Ψ z ∈ U := ⟨hsrc, hV_mem⟩
    have hinv_spec : ∀ x ∈ U, ph.symm (e x) ∈ Ω ∧ Ψ (ph.symm (e x)) = x := fun x ⟨hx_src, ⟨hx_tgt, hx_W⟩, hx_etgt⟩ => by
      have hphW : ph.symm (e x) ∈ W := hx_W
      refine ⟨hphW.1.2, ?_⟩
      have he_eq : e (Ψ (ph.symm (e x))) = e x := ph.right_inv hx_tgt
      exact e.injOn hphW.2 hx_src he_eq
    have hU_sub : U ⊆ Ψ '' Ω := fun x hx => ⟨ph.symm (e x), (hinv_spec x hx).1, (hinv_spec x hx).2⟩
    have hinv_md : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (ph.symm ∘ e) U := by
      intro x hx
      have hx_src : x ∈ e.source := hx.1
      have hx_tgt : e x ∈ ph.target := hx.2.1.1
      have hx_W : ph.symm (e x) ∈ W := hx.2.1.2
      have hcd_symm : ContDiffAt ℝ ∞ ph.symm (e x) := by
        have hcd_at : ContDiffAt ℝ ∞ (e ∘ Ψ) (ph.symm (e x)) := by
          have hmd := (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (Ψ z)) hx_W.2).comp _
            (hΨ_md.contMDiffAt (hΩ_open.mem_nhds hx_W.1.2))
          exact contMDiffAt_iff_contDiffAt.mp hmd
        let Lx : Euc4 ≃L[ℝ] Euc4 :=
          (LinearEquiv.ofBijective (fderiv ℝ (e ∘ Ψ) (ph.symm (e x))).toLinearMap
            (by
              -- `fderiv (e ∘ Ψ)` is bijective at `w := ph.symm (e x)` since `chartAt (Ψ w) ∘ Ψ` is bijective!
              let w := ph.symm (e x)
              let e₀ := chartAt Euc4 (Ψ w)
              have hw_src : Ψ w ∈ e₀.source := mem_chart_source Euc4 (Ψ w)
              have he_w : Ψ w ∈ e.source := hx_W.2
              have ha1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₀.symm (e₀ (Ψ w)) :=
                (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (Ψ w))).contMDiffAt
                  (e₀.open_target.mem_nhds (e₀.map_source hw_src))
              have hb1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (e₀.symm (e₀ (Ψ w))) := by
                rw [e₀.left_inv hw_src]
                exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (Ψ z)) he_w
              have htr_fwd : ContDiffAt ℝ ∞ (e ∘ e₀.symm) (e₀ (Ψ w)) :=
                contMDiffAt_iff_contDiffAt.mp (hb1.comp (e₀ (Ψ w)) ha1)
              have ha2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e.symm (e (Ψ w)) :=
                (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (Ψ z))).contMDiffAt
                  (e.open_target.mem_nhds (e.map_source he_w))
              have hb2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₀ (e.symm (e (Ψ w))) := by
                rw [e.left_inv he_w]
                exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (Ψ w)) hw_src
              have htr_bwd : ContDiffAt ℝ ∞ (e₀ ∘ e.symm) (e (Ψ w)) :=
                contMDiffAt_iff_contDiffAt.mp (hb2.comp (e (Ψ w)) ha2)
              have hopen_tr : IsOpen (e₀.target ∩ e₀.symm ⁻¹' e.source) :=
                e₀.continuousOn_symm.isOpen_inter_preimage e₀.open_target e.open_source
              have hev_tr : (e₀ ∘ e.symm) ∘ (e ∘ e₀.symm) =ᶠ[𝓝 (e₀ (Ψ w))] id := by
                filter_upwards [hopen_tr.mem_nhds ⟨e₀.map_source hw_src, by simpa [e₀.left_inv hw_src] using he_w⟩]
                  with q ⟨hq1, hq2⟩
                simp only [Function.comp_apply, id_eq]; rw [e.left_inv hq2, e₀.right_inv hq1]
              have hval_tr : (e ∘ e₀.symm) (e₀ (Ψ w)) = e (Ψ w) := by simp [e₀.left_inv hw_src]
              have hcomp_tr := ((hval_tr ▸ htr_bwd.differentiableAt (by simp)).hasFDerivAt.comp _
                (htr_fwd.differentiableAt (by simp)).hasFDerivAt).fderiv
              rw [hev_tr.fderiv_eq, fderiv_id] at hcomp_tr
              have hτ_inj : Function.Injective (fderiv ℝ (e ∘ e₀.symm) (e₀ (Ψ w))) := fun v₁ v₂ hv => by
                have h1 := congrArg (fun M' : Euc4 →L[ℝ] Euc4 => M' v₁) hcomp_tr
                have h2 := congrArg (fun M' : Euc4 →L[ℝ] Euc4 => M' v₂) hcomp_tr
                simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
                rw [h1, h2, hv]
              have hτ_bij : Function.Bijective (fderiv ℝ (e ∘ e₀.symm) (e₀ (Ψ w))) :=
                ⟨hτ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hτ_inj⟩
              have hev_m : e ∘ Ψ =ᶠ[𝓝 w] (e ∘ e₀.symm) ∘ (e₀ ∘ Ψ) := by
                have hΨ_cont := (hΨ_md.contMDiffAt (hΩ_open.mem_nhds hx_W.1.2)).continuousAt
                filter_upwards [hΨ_cont.preimage_mem_nhds (e₀.open_source.mem_nhds hw_src)] with q hq
                simp only [Function.comp_apply]; rw [e₀.left_inv hq]
              have hd_e₀ : DifferentiableAt ℝ (e₀ ∘ Ψ) w :=
                (contMDiffAt_iff_contDiffAt.mp
                  ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (Ψ w)) hw_src).comp w
                    (hΨ_md.contMDiffAt (hΩ_open.mem_nhds hx_W.1.2)))).differentiableAt (by simp)
              rw [hev_m.fderiv_eq,
                ((htr_fwd.differentiableAt (by simp)).hasFDerivAt.comp w hd_e₀.hasFDerivAt).fderiv]
              exact hτ_bij.comp (hΨ_bij w hx_W.1.2))).toContinuousLinearEquiv
        have hfdx : HasFDerivAt (e ∘ Ψ) (Lx : Euc4 →L[ℝ] Euc4) (ph.symm (e x)) := by
          have hLeq : (Lx : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ Ψ) (ph.symm (e x)) :=
            ContinuousLinearMap.ext fun _ => rfl
          rw [hLeq]; exact (hcd_at.differentiableAt (by simp)).hasFDerivAt
        exact ph.contDiffAt_symm hx_tgt hfdx hcd_at
      exact (hcd_symm.contMDiffAt.comp x
        (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (Ψ z)) hx_src)).contMDiffWithinAt
    exact ⟨U, hU_open, hzU, hU_sub, ph.symm ∘ e, hinv_md, hinv_spec⟩
  have hK_img_cpt : IsCompact (Ψ '' K₀) := hK₀_cpt.image_of_continuousOn (hΨ_md.continuousOn.mono hK₀_sub)
  have hK_img_cl : IsClosed (Ψ '' K₀) := hK_img_cpt.isClosed
  let fwd : M → M := fun x =>
    if h : ∃ z ∈ Ω, Ψ z = x then Ψ (g (Classical.choose h)) else x
  let bwd : M → M := fun x =>
    if h : ∃ z ∈ Ω, Ψ z = x then Ψ (g.symm (Classical.choose h)) else x
  have hfwd_on : ∀ z ∈ Ω, fwd (Ψ z) = Ψ (g z) := fun z hz => by
    dsimp only [fwd]
    have hex : ∃ w ∈ Ω, Ψ w = Ψ z := ⟨z, hz, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hch := Classical.choose_spec hex
    rw [hΨ_inj hch.1 hz hch.2]
  have hbwd_on : ∀ z ∈ Ω, bwd (Ψ z) = Ψ (g.symm z) := fun z hz => by
    dsimp only [bwd]
    have hex : ∃ w ∈ Ω, Ψ w = Ψ z := ⟨z, hz, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hch := Classical.choose_spec hex
    rw [hΨ_inj hch.1 hz hch.2]
  have hfwd_out : ∀ x : M, x ∉ Ψ '' K₀ → fwd x = x := fun x hx => by
    dsimp only [fwd]
    by_cases h : ∃ z ∈ Ω, Ψ z = x
    · simp only [h, ↓reduceDIte]
      obtain ⟨hzΩ, hzx⟩ := Classical.choose_spec h
      have hzK : Classical.choose h ∉ K₀ := fun hk => hx ⟨Classical.choose h, hk, hzx⟩
      rw [(hg_supp _ hzK).1, hzx]
    · simp only [h, ↓reduceDIte]
  have hbwd_out : ∀ x : M, x ∉ Ψ '' K₀ → bwd x = x := fun x hx => by
    dsimp only [bwd]
    by_cases h : ∃ z ∈ Ω, Ψ z = x
    · simp only [h, ↓reduceDIte]
      obtain ⟨hzΩ, hzx⟩ := Classical.choose_spec h
      have hzK : Classical.choose h ∉ K₀ := fun hk => hx ⟨Classical.choose h, hk, hzx⟩
      rw [(hg_supp _ hzK).2, hzx]
    · simp only [h, ↓reduceDIte]
  have hleft : Function.LeftInverse bwd fwd := fun x => by
    by_cases h : ∃ z ∈ Ω, Ψ z = x
    · obtain ⟨z, hz, rfl⟩ := h
      rw [hfwd_on z hz, hbwd_on (g z) (hg_maps_Ω z hz), g.symm_apply_apply]
    · have hxK : x ∉ Ψ '' K₀ := fun ⟨z, hz, hzx⟩ => h ⟨z, hK₀_sub hz, hzx⟩
      rw [hfwd_out x hxK, hbwd_out x hxK]
  have hright : Function.RightInverse bwd fwd := fun x => by
    by_cases h : ∃ z ∈ Ω, Ψ z = x
    · obtain ⟨z, hz, rfl⟩ := h
      rw [hbwd_on z hz, hfwd_on (g.symm z) (hgs_maps_Ω z hz), g.apply_symm_apply]
    · have hxK : x ∉ Ψ '' K₀ := fun ⟨z, hz, hzx⟩ => h ⟨z, hK₀_sub hz, hzx⟩
      rw [hbwd_out x hxK, hfwd_out x hxK]
  have hfwd_md : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ fwd := by
    intro x
    by_cases h : x ∈ Ψ '' K₀
    · obtain ⟨z, hzK, rfl⟩ := h
      obtain ⟨U, hU_open, hzU, _, inv, hinv_md, hinv_spec⟩ := hloc_inv z (hK₀_sub hzK)
      have hev : fwd =ᶠ[𝓝 (Ψ z)] fun y => Ψ (g (inv y)) := by
        filter_upwards [hU_open.mem_nhds hzU] with y hy
        obtain ⟨hΩy, hΨy⟩ := hinv_spec y hy
        conv_lhs => rw [← hΨy]
        exact hfwd_on (inv y) hΩy
      have hinv_z : inv (Ψ z) = z := hΨ_inj (hinv_spec (Ψ z) hzU).1 (hK₀_sub hzK) (hinv_spec (Ψ z) hzU).2
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (Ψ z) :=
        hinv_md.contMDiffAt (hU_open.mem_nhds hzU)
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ g (inv (Ψ z)) := hg_cd.contMDiff.contMDiffAt
      have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ (g (inv (Ψ z))) :=
        hΨ_md.contMDiffAt (hΩ_open.mem_nhds (hg_maps_Ω _ (hinv_spec (Ψ z) hzU).1))
      exact (h3.comp (Ψ z) (h2.comp (Ψ z) h1)).congr_of_eventuallyEq hev
    · have hev : fwd =ᶠ[𝓝 x] id := Filter.eventually_of_mem (hK_img_cl.isOpen_compl.mem_nhds h) hfwd_out
      exact contMDiffAt_id.congr_of_eventuallyEq hev
  have hbwd_md : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ bwd := by
    intro x
    by_cases h : x ∈ Ψ '' K₀
    · obtain ⟨z, hzK, rfl⟩ := h
      obtain ⟨U, hU_open, hzU, _, inv, hinv_md, hinv_spec⟩ := hloc_inv z (hK₀_sub hzK)
      have hev : bwd =ᶠ[𝓝 (Ψ z)] fun y => Ψ (g.symm (inv y)) := by
        filter_upwards [hU_open.mem_nhds hzU] with y hy
        obtain ⟨hΩy, hΨy⟩ := hinv_spec y hy
        conv_lhs => rw [← hΨy]
        exact hbwd_on (inv y) hΩy
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (Ψ z) :=
        hinv_md.contMDiffAt (hU_open.mem_nhds hzU)
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ g.symm (inv (Ψ z)) := hg_scd.contMDiff.contMDiffAt
      have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ (g.symm (inv (Ψ z))) :=
        hΨ_md.contMDiffAt (hΩ_open.mem_nhds (hgs_maps_Ω _ (hinv_spec (Ψ z) hzU).1))
      exact (h3.comp (Ψ z) (h2.comp (Ψ z) h1)).congr_of_eventuallyEq hev
    · have hev : bwd =ᶠ[𝓝 x] id := Filter.eventually_of_mem (hK_img_cl.isOpen_compl.mem_nhds h) hbwd_out
      exact contMDiffAt_id.congr_of_eventuallyEq hev
  let Φ : SmoothDiffeo4D M :=
    { toHomeomorph :=
        { toFun := fwd
          invFun := bwd
          left_inv := hleft
          right_inv := hright
          continuous_toFun := hfwd_md.continuous
          continuous_invFun := hbwd_md.continuous }
      contMDiff_fwd := hfwd_md
      contMDiff_bwd := hbwd_md }
  exact ⟨Φ, fun z hz => ⟨hfwd_on z hz, hbwd_on z hz⟩, fun x hx => ⟨hfwd_out x hx, hbwd_out x hx⟩⟩

/-- **Locally Finite Pairwise-Disjoint-Support Composition of `SmoothDiffeo4D M`**:
Composes ANY locally finite family `Φ : ι → SmoothDiffeo4D M` supported in pairwise disjoint closed
sets `Supp : ι → Set M` into ONE single global `SmoothDiffeo4D M` agreeing with `Φ i` on `Supp i`
and equal to `id` outside `⋃ i, Supp i`! -/
theorem swarmW09B_compose_lf_diffeos {ι : Type*}
    (Φ : ι → SmoothDiffeo4D M) (Supp : ι → Set M)
    (hSupp_cl : ∀ i, IsClosed (Supp i))
    (hSupp_lf : LocallyFinite Supp)
    (hSupp_pw : Pairwise (fun i j => Disjoint (Supp i) (Supp j)))
    (hSupp_fix : ∀ i (x : M), x ∉ Supp i → Φ i x = x ∧ (Φ i).toHomeomorph.symm x = x) :
    ∃ Ψ : SmoothDiffeo4D M,
      (∀ i (x : M), x ∈ Supp i → Ψ x = Φ i x ∧ Ψ.toHomeomorph.symm x = (Φ i).toHomeomorph.symm x) ∧
      (∀ x : M, (∀ i, x ∉ Supp i) → Ψ x = x ∧ Ψ.toHomeomorph.symm x = x) := by
  classical
  have hmaps_fwd : ∀ i x, x ∈ Supp i → Φ i x ∈ Supp i := fun i x hx =>
    (Φ i).image_subset_of_supported (fun y hy => (hSupp_fix i y hy).1) Subset.rfl ⟨x, hx, rfl⟩
  have hmaps_bwd : ∀ i x, x ∈ Supp i → (Φ i).toHomeomorph.symm x ∈ Supp i := fun i x hx =>
    (Φ i).symm.image_subset_of_supported (fun y hy => (hSupp_fix i y hy).2) Subset.rfl ⟨x, hx, rfl⟩
  let fwd : M → M := fun x => if h : ∃ i, x ∈ Supp i then Φ (Classical.choose h) x else x
  let bwd : M → M := fun x =>
    if h : ∃ i, x ∈ Supp i then (Φ (Classical.choose h)).toHomeomorph.symm x else x
  have hfwd_on : ∀ i x, x ∈ Supp i → fwd x = Φ i x := fun i x hx => by
    dsimp only [fwd]
    have hex : ∃ j, x ∈ Supp j := ⟨i, hx⟩
    simp only [hex, ↓reduceDIte]
    have hj : Classical.choose hex = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hSupp_pw hne) (Classical.choose_spec hex) hx
    rw [hj]
  have hbwd_on : ∀ i x, x ∈ Supp i → bwd x = (Φ i).toHomeomorph.symm x := fun i x hx => by
    dsimp only [bwd]
    have hex : ∃ j, x ∈ Supp j := ⟨i, hx⟩
    simp only [hex, ↓reduceDIte]
    have hj : Classical.choose hex = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hSupp_pw hne) (Classical.choose_spec hex) hx
    rw [hj]
  have hfwd_out : ∀ x, (∀ i, x ∉ Supp i) → fwd x = x := fun x hx => by
    dsimp only [fwd]
    have hnot : ¬∃ i, x ∈ Supp i := fun ⟨i, hi⟩ => hx i hi
    simp only [hnot, ↓reduceDIte]
  have hbwd_out : ∀ x, (∀ i, x ∉ Supp i) → bwd x = x := fun x hx => by
    dsimp only [bwd]
    have hnot : ¬∃ i, x ∈ Supp i := fun ⟨i, hi⟩ => hx i hi
    simp only [hnot, ↓reduceDIte]
  have hleft : Function.LeftInverse bwd fwd := fun x => by
    by_cases h : ∃ i, x ∈ Supp i
    · obtain ⟨i, hi⟩ := h
      rw [hfwd_on i x hi, hbwd_on i (Φ i x) (hmaps_fwd i x hi)]
      exact (Φ i).toHomeomorph.symm_apply_apply x
    · push Not at h
      rw [hfwd_out x h, hbwd_out x h]
  have hright : Function.RightInverse bwd fwd := fun x => by
    by_cases h : ∃ i, x ∈ Supp i
    · obtain ⟨i, hi⟩ := h
      rw [hbwd_on i x hi, hfwd_on i ((Φ i).toHomeomorph.symm x) (hmaps_bwd i x hi)]
      exact (Φ i).toHomeomorph.apply_symm_apply x
    · push Not at h
      rw [hbwd_out x h, hfwd_out x h]
  have hfwd_md : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ fwd := by
    intro x
    by_cases h : ∃ i, x ∈ Supp i
    · obtain ⟨i, hi⟩ := h
      let Rest : Set M := ⋃ j : {j : ι // j ≠ i}, Supp j.1
      have hRest_cl : IsClosed Rest :=
        (hSupp_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun j => hSupp_cl j.1
      have hxNot : x ∉ Rest := by
        intro hmem
        obtain ⟨⟨j, hji⟩, hj⟩ := Set.mem_iUnion.mp hmem
        exact Set.disjoint_left.mp (hSupp_pw hji) hj hi
      have hev : fwd =ᶠ[𝓝 x] Φ i := by
        filter_upwards [hRest_cl.isOpen_compl.mem_nhds hxNot] with y hy
        by_cases hyi : y ∈ Supp i
        · exact hfwd_on i y hyi
        · rw [hfwd_out y fun j => by
            by_cases hji : j = i
            · exact hji ▸ hyi
            · exact fun hj => hy (Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩),
            (hSupp_fix i y hyi).1]
      exact (Φ i).contMDiff_fwd.contMDiffAt.congr_of_eventuallyEq hev
    · push Not at h
      have hU_cl : IsClosed (⋃ i, Supp i) := hSupp_lf.isClosed_iUnion hSupp_cl
      have hxNot : x ∉ ⋃ i, Supp i := by intro hm; obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hm; exact h i hi
      have hev : fwd =ᶠ[𝓝 x] id := by
        filter_upwards [hU_cl.isOpen_compl.mem_nhds hxNot] with y hy
        exact hfwd_out y fun i hi => hy (Set.mem_iUnion.mpr ⟨i, hi⟩)
      exact contMDiffAt_id.congr_of_eventuallyEq hev
  have hbwd_md : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ bwd := by
    intro x
    by_cases h : ∃ i, x ∈ Supp i
    · obtain ⟨i, hi⟩ := h
      let Rest : Set M := ⋃ j : {j : ι // j ≠ i}, Supp j.1
      have hRest_cl : IsClosed Rest :=
        (hSupp_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun j => hSupp_cl j.1
      have hxNot : x ∉ Rest := by
        intro hmem
        obtain ⟨⟨j, hji⟩, hj⟩ := Set.mem_iUnion.mp hmem
        exact Set.disjoint_left.mp (hSupp_pw hji) hj hi
      have hev : bwd =ᶠ[𝓝 x] (Φ i).toHomeomorph.symm := by
        filter_upwards [hRest_cl.isOpen_compl.mem_nhds hxNot] with y hy
        by_cases hyi : y ∈ Supp i
        · exact hbwd_on i y hyi
        · rw [hbwd_out y fun j => by
            by_cases hji : j = i
            · exact hji ▸ hyi
            · exact fun hj => hy (Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩),
            (hSupp_fix i y hyi).2]
      exact (Φ i).contMDiff_bwd.contMDiffAt.congr_of_eventuallyEq hev
    · push Not at h
      have hU_cl : IsClosed (⋃ i, Supp i) := hSupp_lf.isClosed_iUnion hSupp_cl
      have hxNot : x ∉ ⋃ i, Supp i := by intro hm; obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hm; exact h i hi
      have hev : bwd =ᶠ[𝓝 x] id := by
        filter_upwards [hU_cl.isOpen_compl.mem_nhds hxNot] with y hy
        exact hbwd_out y fun i hi => hy (Set.mem_iUnion.mpr ⟨i, hi⟩)
      exact contMDiffAt_id.congr_of_eventuallyEq hev
  let Ψ : SmoothDiffeo4D M :=
    { toHomeomorph :=
        { toFun := fwd
          invFun := bwd
          left_inv := hleft
          right_inv := hright
          continuous_toFun := hfwd_md.continuous
          continuous_invFun := hbwd_md.continuous }
      contMDiff_fwd := hfwd_md
      contMDiff_bwd := hbwd_md }
  exact ⟨Ψ, fun i x hx => ⟨hfwd_on i x hx, hbwd_on i x hx⟩, fun x hx => ⟨hfwd_out x hx, hbwd_out x hx⟩⟩

end SliceSlideDiffeo4D


/-! ## Section 2: Part 2A — `W ∩ G'` Dual-Disc Sliding & Literal `contraction_unique_hit` -/

section DualDiscSlidingAndContractionUniqueHit

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- `sphereReflectTo x₀` is a `C^∞` (in fact linear orthogonal) involution on `Euc 3`. -/
lemma swarmW09B_contDiff_sphereReflectTo (x₀ : SphereS2) :
    ContDiff ℝ ∞ (sphereReflectTo x₀) := by
  unfold sphereReflectTo
  split_ifs
  · exact contDiff_id
  · set w : Euc 3 := x₀.1 - northPoleS2.1
    have hin : ContDiff ℝ ∞ (fun v : Euc 3 => inner ℝ v w) :=
      contDiff_id.inner ℝ contDiff_const
    exact contDiff_id.sub (((contDiff_const.mul hin).div_const (‖w‖ ^ 2)).smul contDiff_const)

lemma swarmW09B_sphereReflectTo_involutive (x₀ : SphereS2) (v : Euc 3) :
    sphereReflectTo x₀ (sphereReflectTo x₀ v) = v := by
  unfold sphereReflectTo
  by_cases h : x₀.1 = northPoleS2.1
  · simp [h]
  · simp only [h, ↓reduceIte]
    set w : Euc 3 := x₀.1 - northPoleS2.1
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr h
    have hw2_ne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne)
    rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [starRingEnd_apply, star_trivial]
    have hcoeff : 2 * (inner ℝ v w - 2 * inner ℝ v w / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
        -(2 * inner ℝ v w / ‖w‖ ^ 2) := by
      field_simp [hw2_ne]; ring
    rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]

lemma swarmW09B_sphereReflectTo_neg (x₀ : SphereS2) (v : Euc 3) :
    sphereReflectTo x₀ (-v) = -sphereReflectTo x₀ v := by
  unfold sphereReflectTo
  by_cases h : x₀.1 = northPoleS2.1
  · simp [h]
  · simp only [h, ↓reduceIte, inner_neg_left, mul_neg, neg_div, neg_smul, sub_neg_eq_add]
    abel

lemma swarmW09B_sphereReflectTo_self (x₀ : SphereS2) :
    sphereReflectTo x₀ x₀.1 = northPoleS2.1 := by
  have h := congrArg (sphereReflectTo x₀) (sphereReflectTo_northPole x₀)
  rw [swarmW09B_sphereReflectTo_involutive] at h
  exact h.symm

/-- Antipodal point `-x : SphereS2` of any `x : SphereS2`. -/
def swarmW09B_sphereAntipode (x : SphereS2) : SphereS2 :=
  ⟨-x.1, by
    change -x.1 ∈ Metric.sphere (0 : Euc 3) 1
    rw [mem_sphere_zero_iff_norm, norm_neg]
    exact mem_sphere_zero_iff_norm.mp x.2⟩

/-- Global stereographic parametrization `Euc 2 → SphereS2 \ {u_∞}` (sending `0 ↦ -u_∞` and
missing ONLY the puncture pole `u_∞`!). -/
def swarmW09B_sphereChart (u_inf : SphereS2) (w : Euc 2) : SphereS2 :=
  ⟨sphereReflectTo (swarmW09B_sphereAntipode u_inf) (sphereS2HemispherePlus w),
    sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere w)⟩

lemma swarmW09B_sphereChart_ne_pole (u_inf : SphereS2) (w : Euc 2) :
    swarmW09B_sphereChart u_inf w ≠ u_inf := by
  intro hEq
  have h1 : sphereReflectTo (swarmW09B_sphereAntipode u_inf) (sphereS2HemispherePlus w) = u_inf.1 :=
    congrArg Subtype.val hEq
  have h2 := congrArg (sphereReflectTo (swarmW09B_sphereAntipode u_inf)) h1
  rw [swarmW09B_sphereReflectTo_involutive] at h2
  have h3 : sphereReflectTo (swarmW09B_sphereAntipode u_inf) u_inf.1 = -northPoleS2.1 := by
    have ha : u_inf.1 = -(swarmW09B_sphereAntipode u_inf).1 := by simp [swarmW09B_sphereAntipode]
    rw [ha, swarmW09B_sphereReflectTo_neg, swarmW09B_sphereReflectTo_self]
  rw [h3] at h2
  have hz := congrArg (fun v : Euc 3 => v 2) h2
  have hpos : -1 < (sphereS2HemispherePlus w) 2 := by
    change -1 < (1 - w 0 ^ 2 - w 1 ^ 2) / stereoDenom w
    rw [lt_div_iff₀ (stereoDenom_pos w)]
    unfold stereoDenom; linarith
  simp [northPoleS2] at hz; linarith

/-- Inverse stereographic coordinate `SphereS2 \ {u_∞} → Euc 2` of `swarmW09B_sphereChart u_inf`. -/
def swarmW09B_sphereChartInv (u_inf : SphereS2) (u : SphereS2) : Euc 2 :=
  sphereUPlus ⟨sphereReflectTo (swarmW09B_sphereAntipode u_inf) u.1,
    sphereReflectTo_mem_sphere _ u.2⟩

lemma swarmW09B_sphereChart_inv_right (u_inf : SphereS2) {u : SphereS2} (hu : u ≠ u_inf) :
    swarmW09B_sphereChart u_inf (swarmW09B_sphereChartInv u_inf u) = u := by
  let y : SphereS2 := ⟨sphereReflectTo (swarmW09B_sphereAntipode u_inf) u.1,
    sphereReflectTo_mem_sphere _ u.2⟩
  have hy_gt : -1 < y.1 2 := by
    have hnorm : y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 = 1 := sphereS2_norm_sq_coords y
    have hle : -1 ≤ y.1 2 := by nlinarith [sq_nonneg (y.1 0), sq_nonneg (y.1 1)]
    refine lt_of_le_of_ne hle fun heq => hu ?_
    have hy0 : y.1 0 = 0 := by nlinarith [sq_nonneg (y.1 1)]
    have hy1 : y.1 1 = 0 := by nlinarith [sq_nonneg (y.1 0)]
    have hy_eq : y.1 = -northPoleS2.1 := by
      ext i; fin_cases i <;> simp [northPoleS2, hy0, hy1, ← heq]
    have h1 := congrArg (sphereReflectTo (swarmW09B_sphereAntipode u_inf)) hy_eq
    dsimp only [y] at h1
    rw [swarmW09B_sphereReflectTo_involutive, swarmW09B_sphereReflectTo_neg,
      sphereReflectTo_northPole] at h1
    exact Subtype.ext (by simpa [swarmW09B_sphereAntipode] using h1)
  apply Subtype.ext
  change sphereReflectTo (swarmW09B_sphereAntipode u_inf) (sphereS2HemispherePlus (sphereUPlus y)) = u.1
  rw [sphereS2HemispherePlus_uPlus hy_gt]
  exact swarmW09B_sphereReflectTo_involutive _ _

lemma swarmW09B_sphereChart_inv_left (u_inf : SphereS2) (w : Euc 2) :
    swarmW09B_sphereChartInv u_inf (swarmW09B_sphereChart u_inf w) = w := by
  unfold swarmW09B_sphereChartInv swarmW09B_sphereChart
  have h1 : sphereReflectTo (swarmW09B_sphereAntipode u_inf)
      (sphereReflectTo (swarmW09B_sphereAntipode u_inf) (sphereS2HemispherePlus w)) =
      sphereS2HemispherePlus w := swarmW09B_sphereReflectTo_involutive _ _
  have hden := stereoDenom_pos w
  have hplus : 1 + (sphereS2HemispherePlus w) 2 = 2 / stereoDenom w := by
    change 1 + (1 - w 0 ^ 2 - w 1 ^ 2) / stereoDenom w = _
    unfold stereoDenom; field_simp [hden.ne']; ring
  ext i; fin_cases i
  · change (sphereReflectTo _ (sphereReflectTo _ (sphereS2HemispherePlus w))) 0 /
      (1 + (sphereReflectTo _ (sphereReflectTo _ (sphereS2HemispherePlus w))) 2) = w 0
    rw [h1, hplus]; change (2 * w 0 / stereoDenom w) / (2 / stereoDenom w) = w 0
    field_simp [hden.ne']
  · change (sphereReflectTo _ (sphereReflectTo _ (sphereS2HemispherePlus w))) 1 /
      (1 + (sphereReflectTo _ (sphereReflectTo _ (sphereS2HemispherePlus w))) 2) = w 1
    rw [h1, hplus]; change (2 * w 1 / stereoDenom w) / (2 / stereoDenom w) = w 1
    field_simp [hden.ne']

lemma swarmW09B_sphereChart_injective (u_inf : SphereS2) :
    Function.Injective (swarmW09B_sphereChart u_inf) :=
  Function.LeftInverse.injective (swarmW09B_sphereChart_inv_left u_inf)

lemma swarmW09B_sphereChart_contDiff (u_inf : SphereS2) :
    ContDiff ℝ ∞ (fun w : Euc 2 => (swarmW09B_sphereChart u_inf w).1) :=
  (swarmW09B_contDiff_sphereReflectTo _).comp contDiff_sphereS2HemispherePlus

lemma swarmW09B_sphereChart_continuous (u_inf : SphereS2) :
    Continuous (swarmW09B_sphereChart u_inf) :=
  (swarmW09B_sphereChart_contDiff u_inf).continuous.subtype_mk _

lemma swarmW09B_sphere_infinite : (Set.univ : Set SphereS2).Infinite := by
  let γ : ℝ → SphereS2 := fun t => ⟨WithLp.toLp 2 ![Real.cos t, Real.sin t, 0], by
    rw [SphereS2, mem_sphere_zero_iff_norm]
    have hcs := Real.cos_sq_add_sin_sq t
    have hsq : ‖(WithLp.toLp 2 ![Real.cos t, Real.sin t, 0] : Euc 3)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos t, Real.sin t, 0] : Euc 3)]⟩
  have hinj : Set.InjOn γ (Set.Ioo (0 : ℝ) 1) := fun t₁ ht₁ t₂ ht₂ hEq => by
    have hcos : Real.cos t₁ = Real.cos t₂ := by
      have := congrArg (fun p : SphereS2 => p.1 0) hEq; simpa [γ] using this
    exact Real.injOn_cos ⟨ht₁.1.le, ht₁.2.le.trans (by linarith [Real.pi_gt_three])⟩
      ⟨ht₂.1.le, ht₂.2.le.trans (by linarith [Real.pi_gt_three])⟩ hcos
  exact ((Set.Ioo_infinite zero_lt_one).image hinj).mono (Set.subset_univ _)

/-- Regularity transfer: if a framed sphere `G` has bijective `fderiv` in `sphereLocalFramedMap4D`
coordinates, then the stereographic 4D tube parametrization
`z ↦ G.extMap ((swarmW09B_sphereChart u_inf (euc4FstCLM z)).1, euc4SndCLM z)` ALSO has bijective
`fderiv` everywhere on `Euc 2 × ClosedD2`! -/
lemma swarmW09B_sphereChart_framed_regular {K_S : Set M} (G : CInfFramedSphere M K_S)
    (hG_reg : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (x, v)) ∘ sphereLocalFramedMap4D G x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (u_inf : SphereS2) (w : Euc 2) (v : ClosedD2) :
    let Ψ : Euc4 → M := fun z => G.extMap ((swarmW09B_sphereChart u_inf (euc4FstCLM z)).1, euc4SndCLM z)
    Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ (euc2ProdToEuc4 (w, v.1))) ∘ Ψ)
      (euc2ProdToEuc4 (w, v.1))) := by
  intro Ψ
  let y : SphereS2 := swarmW09B_sphereChart u_inf w
  let z₀ : Euc4 := euc2ProdToEuc4 (w, v.1)
  have hΨ_pt : Ψ z₀ = G.framing (y, v) := by
    dsimp only [Ψ, z₀]
    rw [swarmW09B_euc4Fst_prod, swarmW09B_euc4Snd_prod, G.extMap_eq]
  have hΨ_md : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ :=
    G.contMDiff_extMap.comp
      (((swarmW09B_sphereChart_contDiff u_inf).comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff).contMDiff
  -- Smooth transition `τ : Euc 2 → Euc 2` near `w` and its smooth inverse `σ : Euc 2 → Euc 2` near `sphereLocalCoord4D y`:
  let φ_c : Euc 2 → Euc 3 := fun u => (swarmW09B_sphereChart u_inf u).1
  have hφ_cd : ContDiff ℝ ∞ φ_c := swarmW09B_sphereChart_contDiff u_inf
  let τ : Euc 2 → Euc 2 := fun u =>
    if 0 ≤ y.1 2 then
      WithLp.toLp 2 ![(φ_c u) 0 / (1 + (φ_c u) 2), (φ_c u) 1 / (1 + (φ_c u) 2)]
    else
      WithLp.toLp 2 ![(φ_c u) 0 / (1 - (φ_c u) 2), -((φ_c u) 1 / (1 - (φ_c u) 2))]
  let σ : Euc 2 → Euc 2 := fun u' =>
    let q := sphereReflectTo (swarmW09B_sphereAntipode u_inf) (sphereLocalParam4D y u')
    WithLp.toLp 2 ![q 0 / (1 + q 2), q 1 / (1 + q 2)]
  have hτ_w : τ w = sphereLocalCoord4D y := rfl
  have hτ_cd : ContDiffAt ℝ ∞ τ w := by
    dsimp only [τ]
    split_ifs with hy
    · have hpos : (0 : ℝ) < 1 + (φ_c w) 2 := by change 0 < 1 + y.1 2; linarith
      have hd0 : ContDiffAt ℝ ∞ (fun u => (φ_c u) 0) w :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hφ_cd).contDiffAt
      have hd1 : ContDiffAt ℝ ∞ (fun u => (φ_c u) 1) w :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hφ_cd).contDiffAt
      have hd2 : ContDiffAt ℝ ∞ (fun u => 1 + (φ_c u) 2) w :=
        contDiffAt_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hφ_cd).contDiffAt
      exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt).comp w
        (contDiffAt_pi.mpr fun i => by fin_cases i; exact hd0.div hd2 hpos.ne'; exact hd1.div hd2 hpos.ne')
    · push Not at hy
      have hpos : (0 : ℝ) < 1 - (φ_c w) 2 := by change 0 < 1 - y.1 2; linarith
      have hd0 : ContDiffAt ℝ ∞ (fun u => (φ_c u) 0) w :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hφ_cd).contDiffAt
      have hd1 : ContDiffAt ℝ ∞ (fun u => (φ_c u) 1) w :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hφ_cd).contDiffAt
      have hd2 : ContDiffAt ℝ ∞ (fun u => 1 - (φ_c u) 2) w :=
        contDiffAt_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hφ_cd).contDiffAt
      exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt).comp w
        (contDiffAt_pi.mpr fun i => by fin_cases i; exact hd0.div hd2 hpos.ne'; exact (hd1.div hd2 hpos.ne').neg)
  have hparam_cd : ContDiff ℝ ∞ (sphereLocalParam4D y) := by
    unfold sphereLocalParam4D; split_ifs
    · exact contDiff_sphereS2HemispherePlus
    · exact contDiff_sphereS2HemisphereMinusOriented
  have hparam_coord : sphereLocalParam4D y (sphereLocalCoord4D y) = y.1 := by
    unfold sphereLocalParam4D sphereLocalCoord4D
    split_ifs with hy
    · exact sphereS2HemispherePlus_uPlus (by linarith)
    · exact sphereS2HemisphereMinusOriented_uMinus (by linarith)
  have hσ_cd : ContDiffAt ℝ ∞ σ (sphereLocalCoord4D y) := by
    let Q : Euc 2 → Euc 3 := fun u' =>
      sphereReflectTo (swarmW09B_sphereAntipode u_inf) (sphereLocalParam4D y u')
    have hQ_cd : ContDiff ℝ ∞ Q := (swarmW09B_contDiff_sphereReflectTo _).comp hparam_cd
    have hQ_val : Q (sphereLocalCoord4D y) = sphereS2HemispherePlus w := by
      dsimp only [Q]; rw [hparam_coord]
      exact swarmW09B_sphereReflectTo_involutive _ _
    have hpos : (0 : ℝ) < 1 + (Q (sphereLocalCoord4D y)) 2 := by
      rw [hQ_val]
      have hden := stereoDenom_pos w
      change 0 < 1 + (1 - w 0 ^ 2 - w 1 ^ 2) / stereoDenom w
      have h1 : 1 + (1 - w 0 ^ 2 - w 1 ^ 2) / stereoDenom w = 2 / stereoDenom w := by
        unfold stereoDenom; field_simp [hden.ne']; ring
      rw [h1]; positivity
    have hd0 : ContDiffAt ℝ ∞ (fun u' => (Q u') 0) (sphereLocalCoord4D y) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hQ_cd).contDiffAt
    have hd1 : ContDiffAt ℝ ∞ (fun u' => (Q u') 1) (sphereLocalCoord4D y) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hQ_cd).contDiffAt
    have hd2 : ContDiffAt ℝ ∞ (fun u' => 1 + (Q u') 2) (sphereLocalCoord4D y) :=
      contDiffAt_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hQ_cd).contDiffAt
    exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt).comp _
      (contDiffAt_pi.mpr fun i => by fin_cases i; exact hd0.div hd2 hpos.ne'; exact hd1.div hd2 hpos.ne')
  have hparam_τ_ev : (fun u => sphereLocalParam4D y (τ u)) =ᶠ[𝓝 w] φ_c := by
    by_cases hy : 0 ≤ y.1 2
    · have hgt : -1 < (φ_c w) 2 := by change -1 < y.1 2; linarith
      filter_upwards [(isOpen_lt continuous_const
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hφ_cd.continuous)).mem_nhds hgt] with u hu
      simp only [sphereLocalParam4D, τ, hy, ↓reduceIte]
      exact sphereS2HemispherePlus_uPlus (y := swarmW09B_sphereChart u_inf u) hu
    · push Not at hy
      have hlt : (φ_c w) 2 < 1 := by change y.1 2 < 1; linarith
      filter_upwards [(isOpen_lt
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hφ_cd.continuous) continuous_const).mem_nhds hlt] with u hu
      simp only [sphereLocalParam4D, τ, not_le.mpr hy, ↓reduceIte]
      exact sphereS2HemisphereMinusOriented_uMinus (y := swarmW09B_sphereChart u_inf u) hu
  have hστ_ev : σ ∘ τ =ᶠ[𝓝 w] id := by
    filter_upwards [hparam_τ_ev] with u hu
    simp only [Function.comp_apply, id_eq, σ, hu]
    exact swarmW09B_sphereChart_inv_left u_inf u
  -- Lift `τ`, `σ` to 4D transitions `T(u, v') = (τ u, v')`, `S(u', v') = (σ u', v')`!
  let T : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (τ (euc4FstCLM z), euc4SndCLM z)
  let S : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (σ (euc4FstCLM z), euc4SndCLM z)
  have hT_z₀ : T z₀ = euc2ProdToEuc4 (sphereLocalCoord4D y, v.1) := by
    dsimp only [T, z₀]; rw [swarmW09B_euc4Fst_prod, swarmW09B_euc4Snd_prod, hτ_w]
  have hT_cd : ContDiffAt ℝ ∞ T z₀ := by
    have hfst_cd : ContDiffAt ℝ ∞ euc4FstCLM z₀ := euc4FstCLM.contDiff.contDiffAt
    have hsnd_cd : ContDiffAt ℝ ∞ euc4SndCLM z₀ := euc4SndCLM.contDiff.contDiffAt
    have hτ_at : ContDiffAt ℝ ∞ τ (euc4FstCLM z₀) := by
      simpa [z₀, swarmW09B_euc4Fst_prod] using hτ_cd
    exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z₀ ((hτ_at.comp z₀ hfst_cd).prodMk hsnd_cd)
  have hS_cd : ContDiffAt ℝ ∞ S (T z₀) := by
    rw [hT_z₀]
    have hfst_cd : ContDiffAt ℝ ∞ euc4FstCLM (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)) :=
      euc4FstCLM.contDiff.contDiffAt
    have hsnd_cd : ContDiffAt ℝ ∞ euc4SndCLM (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)) :=
      euc4SndCLM.contDiff.contDiffAt
    have hσ_at : ContDiffAt ℝ ∞ σ (euc4FstCLM (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))) := by
      simpa [swarmW09B_euc4Fst_prod] using hσ_cd
    exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp _ ((hσ_at.comp _ hfst_cd).prodMk hsnd_cd)
  have hST_ev : S ∘ T =ᶠ[𝓝 z₀] id := by
    have hστ_z : {u | σ (τ u) = u} ∈ 𝓝 (euc4FstCLM z₀) := by
      rw [show euc4FstCLM z₀ = w from swarmW09B_euc4Fst_prod w v.1]
      exact hστ_ev
    filter_upwards [euc4FstCLM.continuous.continuousAt.preimage_mem_nhds hστ_z] with z hz
    simp only [Function.comp_apply, id_eq, S, T, swarmW09B_euc4Fst_prod, swarmW09B_euc4Snd_prod]
    have h1 : σ (τ (euc4FstCLM z)) = euc4FstCLM z := hz
    rw [h1]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hT_bij : Function.Bijective (fderiv ℝ T z₀) := by
    have hcomp := ((hS_cd.differentiableAt (by simp)).hasFDerivAt.comp z₀
      (hT_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hST_ev.fderiv_eq, fderiv_id] at hcomp
    have hinj : Function.Injective (fderiv ℝ T z₀) := fun v₁ v₂ hv => by
      have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hcomp
      have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [h1, h2, hv]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hΨ_ev : Ψ =ᶠ[𝓝 z₀] sphereLocalFramedMap4D G y ∘ T := by
    have hp_z : {u | sphereLocalParam4D y (τ u) = φ_c u} ∈ 𝓝 (euc4FstCLM z₀) := by
      rw [show euc4FstCLM z₀ = w from swarmW09B_euc4Fst_prod w v.1]
      exact hparam_τ_ev
    filter_upwards [euc4FstCLM.continuous.continuousAt.preimage_mem_nhds hp_z] with z hz
    simp only [Function.comp_apply, Ψ, sphereLocalFramedMap4D, T, euc4ToEuc2Prod_euc2ProdToEuc4]
    have h1 : sphereLocalParam4D y (τ (euc4FstCLM z)) = (swarmW09B_sphereChart u_inf (euc4FstCLM z)).1 := hz
    rw [h1]
  let e := chartAt Euc4 (Ψ z₀)
  have he_eq : e = chartAt Euc4 (G.framing (y, v)) := congrArg (chartAt Euc4) hΨ_pt
  have hd_loc : DifferentiableAt ℝ (e ∘ sphereLocalFramedMap4D G y) (T z₀) := by
    have hloc_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalFramedMap4D G y) :=
      G.contMDiff_extMap.comp ((hparam_cd.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff).contMDiff
    have hpt_loc : sphereLocalFramedMap4D G y (T z₀) = Ψ z₀ := hΨ_ev.self_of_nhds.symm
    have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ sphereLocalFramedMap4D G y) (T z₀) :=
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (Ψ z₀))
        (by rw [hpt_loc]; exact mem_chart_source Euc4 (Ψ z₀))).comp _ hloc_sm.contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
  rw [(hΨ_ev.fun_comp e).fderiv_eq]
  change Function.Bijective (fderiv ℝ ((e ∘ sphereLocalFramedMap4D G y) ∘ T) z₀)
  rw [(hd_loc.hasFDerivAt.comp z₀ (hT_cd.differentiableAt (by simp)).hasFDerivAt).fderiv, hT_z₀, he_eq]
  exact (hG_reg y v).comp hT_bij

/-- **Embeddedness of a Framed Sphere Tube on a Clean Compact Subset**:
If `G : CInfFramedSphere M K_S` is locally injective and `K_u ⊆ Euc 2` is compact with
`∀ w ∈ K_u, ∀ y : SphereS2, G.core (chart w) = G.core y → y = chart w` (i.e. `K_u` avoids BOTH
branches of every self-double point of `G`), then for sufficiently small `ρ_tube ∈ (0, 1]` and an
open neighborhood `U_u ⊇ K_u`:
1. The 4D tube map `Ψ(w, v) = G.extMap (chart w, v)` is **INJECTIVE** on `U_u ×ˢ ball 0 ρ_tube`,
2. `Ψ '' (K_u ×ˢ closedBall 0 (3/4 * ρ_tube))` is **DISJOINT** from
   `G.framing '' ((SphereS2 \ chart '' U_u) ×ˢ closedBall 0 (ρ_tube / 2))`! -/
private lemma swarmW09B_sphere_tube_injOn_of_compact_clean {K_S : Set M} (G : CInfFramedSphere M K_S)
    (u_inf : SphereS2) {K_u : Set (Euc 2)} (hKu_cpt : IsCompact K_u)
    (hclean : ∀ w ∈ K_u, ∀ y : SphereS2, G.core (swarmW09B_sphereChart u_inf w) = G.core y →
      y = swarmW09B_sphereChart u_inf w) :
    ∃ (U_u : Set (Euc 2)) (ρ_tube : ℝ), IsOpen U_u ∧ K_u ⊆ U_u ∧ 0 < ρ_tube ∧ ρ_tube ≤ 1 ∧
      Set.InjOn (fun z : Euc4 => G.extMap ((swarmW09B_sphereChart u_inf (euc4FstCLM z)).1, euc4SndCLM z))
        {z : Euc4 | euc4FstCLM z ∈ U_u ∧ ‖euc4SndCLM z‖ < ρ_tube} ∧
      Disjoint
        ((fun z : Euc4 => G.extMap ((swarmW09B_sphereChart u_inf (euc4FstCLM z)).1, euc4SndCLM z)) ''
          {z : Euc4 | euc4FstCLM z ∈ K_u ∧ ‖euc4SndCLM z‖ ≤ 3 / 4 * ρ_tube})
        (G.framing '' {p : SphereS2 × ClosedD2 |
          p.1 ∉ swarmW09B_sphereChart u_inf '' U_u ∧ ‖(p.2 : Euc 2)‖ ≤ ρ_tube / 2}) := by
  classical
  let chart := swarmW09B_sphereChart u_inf
  have hchart_cont : Continuous chart := swarmW09B_sphereChart_continuous u_inf
  let Ψ : Euc4 → M := fun z => G.extMap ((chart (euc4FstCLM z)).1, euc4SndCLM z)
  have hΨ_cont : Continuous Ψ :=
    G.contMDiff_extMap.continuous.comp
      (((swarmW09B_sphereChart_contDiff u_inf).continuous.comp euc4FstCLM.continuous).prodMk
        euc4SndCLM.continuous)
  -- Step 1: Uniform local injectivity radius `δ_loc > 0` around `K_u × {0}`!
  have hloc_ex : ∃ δ_loc : ℝ, 0 < δ_loc ∧ δ_loc ≤ 1 ∧
      ∀ w ∈ K_u, ∀ w₁ w₂ v₁ v₂ : Euc 2,
        w₁ ∈ Metric.ball w δ_loc → w₂ ∈ Metric.ball w δ_loc →
        ‖v₁‖ < δ_loc → ‖v₂‖ < δ_loc →
        Ψ (euc2ProdToEuc4 (w₁, v₁)) = Ψ (euc2ProdToEuc4 (w₂, v₂)) →
        w₁ = w₂ ∧ v₁ = v₂ := by
    have hpt : ∀ w : Euc 2, ∃ r_w : ℝ, 0 < r_w ∧ r_w ≤ 1 ∧
        ∀ w₁ w₂ v₁ v₂ : Euc 2,
          w₁ ∈ Metric.ball w (2 * r_w) → w₂ ∈ Metric.ball w (2 * r_w) →
          ‖v₁‖ < r_w → ‖v₂‖ < r_w →
          Ψ (euc2ProdToEuc4 (w₁, v₁)) = Ψ (euc2ProdToEuc4 (w₂, v₂)) →
          w₁ = w₂ ∧ v₁ = v₂ := by
      intro w
      obtain ⟨U_nhd, hU_mem, hU_inj⟩ := G.locally_injective (chart w, ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [nhds_prod_eq] at hU_mem
      obtain ⟨Us, hUs, Vv, hVv, hsub⟩ := Filter.mem_prod_iff.mp hU_mem
      obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp (hchart_cont.continuousAt.preimage_mem_nhds hUs)
      obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hVv
      let r_w : ℝ := min (r₁ / 2) (min r₂ 1)
      have hrw_pos : 0 < r_w := lt_min (half_pos hr₁) (lt_min hr₂ zero_lt_one)
      refine ⟨r_w, hrw_pos, (min_le_right _ _).trans (min_le_right _ _), fun w₁ w₂ v₁ v₂ hw₁ hw₂ hv₁ hv₂ hEq => ?_⟩
      have hv₁_le : ‖v₁‖ ≤ 1 := hv₁.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hv₂_le : ‖v₂‖ ≤ 1 := hv₂.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      let p₁ : SphereS2 × ClosedD2 := (chart w₁, ⟨v₁, mem_closedBall_zero_iff.mpr hv₁_le⟩)
      let p₂ : SphereS2 × ClosedD2 := (chart w₂, ⟨v₂, mem_closedBall_zero_iff.mpr hv₂_le⟩)
      have hp₁_mem : p₁ ∈ U_nhd := hsub ⟨hr₁_sub (by
        rw [Metric.mem_ball] at hw₁ ⊢; linarith [min_le_left (r₁ / 2) (min r₂ 1)]),
        hr₂_sub (by
          change dist (⟨v₁, _⟩ : ClosedD2) ⟨0, _⟩ < r₂
          rw [Subtype.dist_eq, dist_zero_right]
          exact lt_of_lt_of_le hv₁ ((min_le_right _ _).trans (min_le_left _ _)))⟩
      have hp₂_mem : p₂ ∈ U_nhd := hsub ⟨hr₁_sub (by
        rw [Metric.mem_ball] at hw₂ ⊢; linarith [min_le_left (r₁ / 2) (min r₂ 1)]),
        hr₂_sub (by
          change dist (⟨v₂, _⟩ : ClosedD2) ⟨0, _⟩ < r₂
          rw [Subtype.dist_eq, dist_zero_right]
          exact lt_of_lt_of_le hv₂ ((min_le_right _ _).trans (min_le_left _ _)))⟩
      have hGeq : G.framing p₁ = G.framing p₂ := by
        rw [← G.extMap_eq, ← G.extMap_eq]
        simpa [Ψ, swarmW09B_euc4Fst_prod, swarmW09B_euc4Snd_prod, p₁, p₂] using hEq
      have hpeq := hU_inj hp₁_mem hp₂_mem hGeq
      exact ⟨swarmW09B_sphereChart_injective u_inf (congrArg Prod.fst hpeq),
             congrArg (fun p : SphereS2 × ClosedD2 => (p.2 : Euc 2)) hpeq⟩
    choose r_w hrw_pos hrw_le hrw_spec using hpt
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hKu_cpt.elim_finite_subcover_image
      (fun _ _ => Metric.isOpen_ball) (fun w hw => mem_iUnion₂.mpr ⟨w, hw, Metric.mem_ball_self (hrw_pos w)⟩)
    by_cases hne : s.Nonempty
    · let sFin := hs_fin.toFinset
      have hsFin_ne : sFin.Nonempty := by rcases hne with ⟨c, hc⟩; exact ⟨c, hs_fin.mem_toFinset.mpr hc⟩
      let δ_loc := sFin.inf' hsFin_ne r_w
      have hδ_pos : 0 < δ_loc := (Finset.lt_inf'_iff hsFin_ne).mpr fun c _ => hrw_pos c
      have hδ_le : δ_loc ≤ 1 := by
        rcases hsFin_ne with ⟨c, hc⟩
        exact (Finset.inf'_le r_w hc).trans (hrw_le c)
      refine ⟨δ_loc, hδ_pos, hδ_le, fun w hw w₁ w₂ v₁ v₂ hw₁ hw₂ hv₁ hv₂ hEq => ?_⟩
      rcases mem_iUnion₂.mp (hs_cov hw) with ⟨c, hcs, hwc⟩
      have hδc : δ_loc ≤ r_w c := Finset.inf'_le r_w (hs_fin.mem_toFinset.mpr hcs)
      refine hrw_spec c w₁ w₂ v₁ v₂ ?_ ?_ (lt_of_lt_of_le hv₁ hδc) (lt_of_lt_of_le hv₂ hδc) hEq
      · rw [Metric.mem_ball] at hw₁ hwc ⊢; linarith [dist_triangle w₁ w c]
      · rw [Metric.mem_ball] at hw₂ hwc ⊢; linarith [dist_triangle w₂ w c]
    · refine ⟨1, zero_lt_one, le_rfl, fun w hw => ?_⟩
      rcases mem_iUnion₂.mp (hs_cov hw) with ⟨c, hcs, _⟩
      exact False.elim (hne ⟨c, hcs⟩)
  obtain ⟨δ_loc, hδ_pos, hδ_le, hδ_spec⟩ := hloc_ex
  -- Step 2: Compactness separation for pairs `(w₁, w₂) ∈ (K_u + ball(δ))²` with `dist w₁ w₂ ≥ δ_loc / 2`
  -- AND for `(w, y) ∈ K_u × SphereS2` with `y ∉ chart '' U_u`!
  let K_pad : Set (Euc 2) := (fun p : Euc 2 × Euc 2 => p.1 + p.2) '' (K_u ×ˢ Metric.closedBall (0 : Euc 2) (δ_loc / 4))
  have hKpad_cpt : IsCompact K_pad :=
    (hKu_cpt.prod (isCompact_closedBall (0 : Euc 2) (δ_loc / 4))).image (continuous_fst.add continuous_snd)
  -- Check `G.core (chart w₁) ≠ G.core (chart w₂)` on `C_sep := {(w₁, w₂) ∈ K_pad × K_pad | δ_loc / 2 ≤ dist w₁ w₂}`
  -- Wait: shrink `ε_pad ≤ δ_loc / 4` so `C_sep` stays clean too! Even simpler: on `K_u × K_u` with `δ_loc / 2 ≤ dist`,
  -- `G.core (chart w₁) ≠ G.core (chart w₂)`, so by compactness there is `η_pad ∈ (0, δ_loc / 4]` such that
  -- on `thickening η_pad K_u`, any two points with `dist ≥ δ_loc / 2` and `‖v₁‖, ‖v₂‖ < η_pad` have distinct `Ψ`!
  have hG0 : ∀ u : SphereS2, G.extMap (u.1, 0) = G.core u :=
    fun u => G.extMap_eq u ⟨0, mem_closedBall_self zero_le_one⟩
  have hΨ2_cont : Continuous (fun q : Euc 2 × Euc 2 => Ψ (euc2ProdToEuc4 q)) :=
    hΨ_cont.comp euc2ProdToEuc4CLM.continuous
  have hsep_ex : ∃ η : ℝ, 0 < η ∧ η ≤ δ_loc / 4 ∧
      (∀ w₁ w₂ : Euc 2, (∃ c₁ ∈ K_u, dist w₁ c₁ < η) → (∃ c₂ ∈ K_u, dist w₂ c₂ < η) →
        δ_loc / 2 ≤ dist w₁ w₂ → ∀ v₁ v₂ : Euc 2, ‖v₁‖ < η → ‖v₂‖ < η →
        Ψ (euc2ProdToEuc4 (w₁, v₁)) ≠ Ψ (euc2ProdToEuc4 (w₂, v₂))) := by
    let C : Set (Euc 2 × Euc 2) := (K_u ×ˢ K_u) ∩ {p | δ_loc / 4 ≤ dist p.1 p.2}
    have hC_cpt : IsCompact C :=
      (hKu_cpt.prod hKu_cpt).inter_right (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
    -- Cover `C` by open product balls on which `Ψ(w₁, v₁) ≠ Ψ(w₂, v₂)`!
    have hpt : ∀ p : C, ∃ r_p : ℝ, 0 < r_p ∧
        ∀ w₁ w₂ v₁ v₂ : Euc 2,
          dist w₁ p.1.1 < r_p → dist w₂ p.1.2 < r_p → ‖v₁‖ < r_p → ‖v₂‖ < r_p →
          Ψ (euc2ProdToEuc4 (w₁, v₁)) ≠ Ψ (euc2ProdToEuc4 (w₂, v₂)) := by
      intro p
      have hne0 : Ψ (euc2ProdToEuc4 (p.1.1, 0)) ≠ Ψ (euc2ProdToEuc4 (p.1.2, 0)) := by
        intro hEq
        have hcore : G.core (chart p.1.1) = G.core (chart p.1.2) := by
          simpa [Ψ, swarmW09B_euc4Fst_prod, swarmW09B_euc4Snd_prod, hG0] using hEq
        have hch := hclean p.1.1 p.2.1.1 (chart p.1.2) hcore
        have hp_eq : p.1.1 = p.1.2 := swarmW09B_sphereChart_injective u_inf hch.symm
        have hdist : δ_loc / 4 ≤ dist p.1.1 p.1.2 := p.2.2
        rw [hp_eq, dist_self] at hdist; linarith
      let d : ℝ := dist (Ψ (euc2ProdToEuc4 (p.1.1, 0))) (Ψ (euc2ProdToEuc4 (p.1.2, 0))) / 2
      have hd_pos : 0 < d := half_pos (dist_pos.mpr hne0)
      obtain ⟨r₁, hr₁, hball₁⟩ :=
        Metric.continuousAt_iff.mp (hΨ2_cont.continuousAt (x := (p.1.1, (0 : Euc 2)))) d hd_pos
      obtain ⟨r₂, hr₂, hball₂⟩ :=
        Metric.continuousAt_iff.mp (hΨ2_cont.continuousAt (x := (p.1.2, (0 : Euc 2)))) d hd_pos
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun w₁ w₂ v₁ v₂ hw₁ hw₂ hv₁ hv₂ hEq => ?_⟩
      have hd₁ : dist (Ψ (euc2ProdToEuc4 (w₁, v₁))) (Ψ (euc2ProdToEuc4 (p.1.1, 0))) < d :=
        hball₁ (max_lt (lt_of_lt_of_le hw₁ (min_le_left _ _))
          (by rw [dist_zero_right]; exact lt_of_lt_of_le hv₁ (min_le_left _ _)))
      have hd₂ : dist (Ψ (euc2ProdToEuc4 (w₂, v₂))) (Ψ (euc2ProdToEuc4 (p.1.2, 0))) < d :=
        hball₂ (max_lt (lt_of_lt_of_le hw₂ (min_le_right _ _))
          (by rw [dist_zero_right]; exact lt_of_lt_of_le hv₂ (min_le_right _ _)))
      have hd_def : 2 * d = dist (Ψ (euc2ProdToEuc4 (p.1.1, 0))) (Ψ (euc2ProdToEuc4 (p.1.2, 0))) := by
        dsimp only [d]; ring
      have htri : dist (Ψ (euc2ProdToEuc4 (p.1.1, 0))) (Ψ (euc2ProdToEuc4 (p.1.2, 0))) ≤
          dist (Ψ (euc2ProdToEuc4 (w₁, v₁))) (Ψ (euc2ProdToEuc4 (p.1.1, 0))) +
          dist (Ψ (euc2ProdToEuc4 (w₂, v₂))) (Ψ (euc2ProdToEuc4 (p.1.2, 0))) := by
        calc dist (Ψ (euc2ProdToEuc4 (p.1.1, 0))) (Ψ (euc2ProdToEuc4 (p.1.2, 0)))
            ≤ dist (Ψ (euc2ProdToEuc4 (p.1.1, 0))) (Ψ (euc2ProdToEuc4 (w₁, v₁))) +
              dist (Ψ (euc2ProdToEuc4 (w₁, v₁))) (Ψ (euc2ProdToEuc4 (p.1.2, 0))) := dist_triangle _ _ _
          _ = dist (Ψ (euc2ProdToEuc4 (w₁, v₁))) (Ψ (euc2ProdToEuc4 (p.1.1, 0))) +
              dist (Ψ (euc2ProdToEuc4 (w₂, v₂))) (Ψ (euc2ProdToEuc4 (p.1.2, 0))) := by
                rw [dist_comm (Ψ (euc2ProdToEuc4 (p.1.1, 0))), hEq]
      linarith
    choose r_p hrp_pos hrp_spec using hpt
    obtain ⟨t, ht_cov⟩ := hC_cpt.elim_finite_subcover
      (fun p : C => Metric.ball p.1.1 (r_p p / 2) ×ˢ Metric.ball p.1.2 (r_p p / 2))
      (fun p => Metric.isOpen_ball.prod Metric.isOpen_ball)
      (fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, ⟨Metric.mem_ball_self (half_pos (hrp_pos ⟨p, hp⟩)),
        Metric.mem_ball_self (half_pos (hrp_pos ⟨p, hp⟩))⟩⟩)
    by_cases hne : t.Nonempty
    · let r_min := t.inf' hne r_p
      have hrmin_pos : 0 < r_min := (Finset.lt_inf'_iff hne).mpr fun p _ => hrp_pos p
      let η : ℝ := min (r_min / 2) (δ_loc / 8)
      refine ⟨η, lt_min (half_pos hrmin_pos) (by positivity), (min_le_right _ _).trans (by linarith),
        fun w₁ w₂ ⟨c₁, hc₁, hw₁c₁⟩ ⟨c₂, hc₂, hw₂c₂⟩ hdist v₁ v₂ hv₁ hv₂ => ?_⟩
      have hc_dist : δ_loc / 4 ≤ dist c₁ c₂ := by
        have h1 : dist w₁ w₂ ≤ dist w₁ c₁ + dist c₁ c₂ + dist c₂ w₂ := by
          have := dist_triangle w₁ c₁ w₂; have := dist_triangle c₁ c₂ w₂; linarith
        have hη8 : η ≤ δ_loc / 8 := min_le_right _ _
        rw [dist_comm c₂ w₂] at h1; linarith
      have hc_mem : (c₁, c₂) ∈ C := ⟨⟨hc₁, hc₂⟩, hc_dist⟩
      rcases mem_iUnion₂.mp (ht_cov hc_mem) with ⟨b, hbt, hcb⟩
      have hrb : r_min ≤ r_p b := Finset.inf'_le r_p hbt
      have hηr : η ≤ r_p b / 2 := (min_le_left _ _).trans (div_le_div_of_nonneg_right hrb (by norm_num))
      refine hrp_spec b w₁ w₂ v₁ v₂ ?_ ?_ (by linarith) (by linarith)
      · have := Metric.mem_ball.mp hcb.1; linarith [dist_triangle w₁ c₁ b.1.1]
      · have := Metric.mem_ball.mp hcb.2; linarith [dist_triangle w₂ c₂ b.1.2]
    · refine ⟨δ_loc / 8, by positivity, by linarith, fun w₁ w₂ ⟨c₁, hc₁, hw₁c₁⟩ ⟨c₂, hc₂, hw₂c₂⟩ hdist => ?_⟩
      have hc_dist : δ_loc / 4 ≤ dist c₁ c₂ := by
        have h1 : dist w₁ w₂ ≤ dist w₁ c₁ + dist c₁ c₂ + dist c₂ w₂ := by
          have := dist_triangle w₁ c₁ w₂; have := dist_triangle c₁ c₂ w₂; linarith
        rw [dist_comm c₂ w₂] at h1; linarith
      have hc_mem : (c₁, c₂) ∈ C := ⟨⟨hc₁, hc₂⟩, hc_dist⟩
      rcases mem_iUnion₂.mp (ht_cov hc_mem) with ⟨b, hbt, _⟩
      exact False.elim (hne ⟨b, hbt⟩)
  obtain ⟨η, hη_pos, hη_le, hη_spec⟩ := hsep_ex
  let U_u : Set (Euc 2) := Metric.thickening η K_u
  have hUu_open : IsOpen U_u := Metric.isOpen_thickening
  have hKu_sub : K_u ⊆ U_u := Metric.self_subset_thickening hη_pos K_u
  -- Step 3: Disjointness of `Ψ(K_u × closedBall 0 (3/4 * ρ))` from `G.framing((S² \ chart '' U_u) × closedBall 0 (ρ/2))`!
  -- Notice `chart '' U_u` is open in `SphereS2` because `chart : Euc 2 → SphereS2 \ {u_∞}` is an open embedding!
  have hchart_open : IsOpen (chart '' U_u) := by
    have hEq : chart '' U_u = {y : SphereS2 | y ≠ u_inf} ∩ (swarmW09B_sphereChartInv u_inf) ⁻¹' U_u := by
      ext y; constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨swarmW09B_sphereChart_ne_pole u_inf w, by rw [Set.mem_preimage, swarmW09B_sphereChart_inv_left]; exact hw⟩
      · rintro ⟨hne, hy⟩
        exact ⟨swarmW09B_sphereChartInv u_inf y, hy, swarmW09B_sphereChart_inv_right u_inf hne⟩
    rw [hEq]
    have hinv_cont : ContinuousOn (swarmW09B_sphereChartInv u_inf) {y : SphereS2 | y ≠ u_inf} := by
      intro y hy
      have hne_z : 1 + (sphereReflectTo (swarmW09B_sphereAntipode u_inf) y.1) 2 ≠ 0 := by
        let q : SphereS2 := ⟨sphereReflectTo (swarmW09B_sphereAntipode u_inf) y.1, sphereReflectTo_mem_sphere _ y.2⟩
        intro h0
        have hq2 : q.1 2 = -1 := by linarith
        have hsq := sphereS2_norm_sq_coords q
        have hq0 : q.1 0 = 0 := by nlinarith [sq_nonneg (q.1 1)]
        have hq1 : q.1 1 = 0 := by nlinarith [sq_nonneg (q.1 0)]
        have hq_eq : q.1 = -northPoleS2.1 := by ext i; fin_cases i <;> simp [northPoleS2, hq0, hq1, hq2]
        have h1 := congrArg (sphereReflectTo (swarmW09B_sphereAntipode u_inf)) hq_eq
        dsimp only [q] at h1
        rw [swarmW09B_sphereReflectTo_involutive, swarmW09B_sphereReflectTo_neg,
          sphereReflectTo_northPole] at h1
        exact hy (Subtype.ext (by simpa [swarmW09B_sphereAntipode] using h1))
      have hrefl : Continuous (fun z : SphereS2 => sphereReflectTo (swarmW09B_sphereAntipode u_inf) z.1) :=
        (continuous_sphereReflectTo _).comp continuous_subtype_val
      have hcont_at : ContinuousAt (swarmW09B_sphereChartInv u_inf) y := by
        refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.continuousAt).comp (continuousAt_pi.mpr fun i => ?_)
        fin_cases i
        · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hrefl).continuousAt.div
            (continuousAt_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hrefl).continuousAt) hne_z
        · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp hrefl).continuousAt.div
            (continuousAt_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hrefl).continuousAt) hne_z
      exact hcont_at.continuousWithinAt
    exact hinv_cont.isOpen_inter_preimage isOpen_ne hUu_open
  have hS2_cpt : IsCompact (Set.univ : Set SphereS2) := by
    have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
    exact isCompact_univ
  let OutS2 : Set SphereS2 := (chart '' U_u)ᶜ
  have hOut_cpt : IsCompact OutS2 := hS2_cpt.of_isClosed_subset hchart_open.isClosed_compl (Set.subset_univ _)
  have hout_ex : ∃ ρ_out : ℝ, 0 < ρ_out ∧ ρ_out ≤ 1 ∧
      ∀ w ∈ K_u, ∀ y ∈ OutS2, ∀ v₁ v₂ : Euc 2, ‖v₁‖ < ρ_out → ‖v₂‖ < ρ_out →
        Ψ (euc2ProdToEuc4 (w, v₁)) ≠ G.extMap (y.1, v₂) := by
    have hpt : ∀ p : K_u ×ˢ OutS2, ∃ U₁ : Set (Euc 2), IsOpen U₁ ∧ p.1.1 ∈ U₁ ∧
        ∃ U₂ : Set SphereS2, IsOpen U₂ ∧ p.1.2 ∈ U₂ ∧ ∃ r_p : ℝ, 0 < r_p ∧
          ∀ w ∈ U₁, ∀ y ∈ U₂, ∀ v₁ v₂ : Euc 2, ‖v₁‖ < r_p → ‖v₂‖ < r_p →
            Ψ (euc2ProdToEuc4 (w, v₁)) ≠ G.extMap (y.1, v₂) := by
      intro p
      have hne0 : Ψ (euc2ProdToEuc4 (p.1.1, 0)) ≠ G.extMap (p.1.2.1, 0) := by
        intro hEq
        have hcore : G.core (chart p.1.1) = G.core p.1.2 := by
          simpa [Ψ, swarmW09B_euc4Fst_prod, swarmW09B_euc4Snd_prod, hG0] using hEq
        have hy := hclean p.1.1 p.2.1 p.1.2 hcore
        exact p.2.2 ⟨p.1.1, hKu_sub p.2.1, hy.symm⟩
      let d : ℝ := dist (Ψ (euc2ProdToEuc4 (p.1.1, 0))) (G.extMap (p.1.2.1, 0)) / 2
      have hd_pos : 0 < d := half_pos (dist_pos.mpr hne0)
      have hG2_cont : Continuous (fun q : SphereS2 × Euc 2 => G.extMap (q.1.1, q.2)) :=
        G.contMDiff_extMap.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      obtain ⟨r₁, hr₁, hball₁⟩ :=
        Metric.continuousAt_iff.mp (hΨ2_cont.continuousAt (x := (p.1.1, (0 : Euc 2)))) d hd_pos
      obtain ⟨r₂, hr₂, hball₂⟩ :=
        Metric.continuousAt_iff.mp (hG2_cont.continuousAt (x := (p.1.2, (0 : Euc 2)))) d hd_pos
      refine ⟨Metric.ball p.1.1 r₁, Metric.isOpen_ball, Metric.mem_ball_self hr₁,
        Metric.ball p.1.2 r₂, Metric.isOpen_ball, Metric.mem_ball_self hr₂,
        min r₁ r₂, lt_min hr₁ hr₂, fun w hw y hy v₁ v₂ hv₁ hv₂ hEq => ?_⟩
      have hd₁ : dist (Ψ (euc2ProdToEuc4 (w, v₁))) (Ψ (euc2ProdToEuc4 (p.1.1, 0))) < d := by
        have hdw : dist (w, v₁) (p.1.1, (0 : Euc 2)) < r₁ := by
          rw [Prod.dist_eq, dist_zero_right]
          exact max_lt (Metric.mem_ball.mp hw) (lt_of_lt_of_le hv₁ (min_le_left _ _))
        exact hball₁ hdw
      have hd₂ : dist (G.extMap (y.1, v₂)) (G.extMap (p.1.2.1, 0)) < d := by
        have hdy : dist (y, v₂) (p.1.2, (0 : Euc 2)) < r₂ := by
          rw [Prod.dist_eq, dist_zero_right]
          exact max_lt (Metric.mem_ball.mp hy) (lt_of_lt_of_le hv₂ (min_le_right _ _))
        exact hball₂ hdy
      have hd_def : 2 * d = dist (Ψ (euc2ProdToEuc4 (p.1.1, 0))) (G.extMap (p.1.2.1, 0)) := by
        dsimp only [d]; ring
      have htri : dist (Ψ (euc2ProdToEuc4 (p.1.1, 0))) (G.extMap (p.1.2.1, 0)) ≤
          dist (Ψ (euc2ProdToEuc4 (w, v₁))) (Ψ (euc2ProdToEuc4 (p.1.1, 0))) +
          dist (G.extMap (y.1, v₂)) (G.extMap (p.1.2.1, 0)) := by
        calc dist (Ψ (euc2ProdToEuc4 (p.1.1, 0))) (G.extMap (p.1.2.1, 0))
            ≤ dist (Ψ (euc2ProdToEuc4 (p.1.1, 0))) (Ψ (euc2ProdToEuc4 (w, v₁))) +
              dist (Ψ (euc2ProdToEuc4 (w, v₁))) (G.extMap (p.1.2.1, 0)) := dist_triangle _ _ _
          _ = dist (Ψ (euc2ProdToEuc4 (w, v₁))) (Ψ (euc2ProdToEuc4 (p.1.1, 0))) +
              dist (G.extMap (y.1, v₂)) (G.extMap (p.1.2.1, 0)) := by
                rw [dist_comm (Ψ (euc2ProdToEuc4 (p.1.1, 0))), hEq]
      linarith
    choose U₁ hU₁_open hp₁ U₂ hU₂_open hp₂ r_p hrp_pos hrp_spec using hpt
    obtain ⟨t, ht_cov⟩ := (hKu_cpt.prod hOut_cpt).elim_finite_subcover
      (fun p : K_u ×ˢ OutS2 => U₁ p ×ˢ U₂ p) (fun p => (hU₁_open p).prod (hU₂_open p))
      (fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, ⟨hp₁ ⟨p, hp⟩, hp₂ ⟨p, hp⟩⟩⟩)
    by_cases hne : t.Nonempty
    · let ρ_out := min (t.inf' hne r_p) 1
      refine ⟨ρ_out, lt_min ((Finset.lt_inf'_iff hne).mpr fun p _ => hrp_pos p) zero_lt_one, min_le_right _ _,
        fun w hw y hy v₁ v₂ hv₁ hv₂ => ?_⟩
      have hwy : (w, y) ∈ K_u ×ˢ OutS2 := ⟨hw, hy⟩
      rcases mem_iUnion₂.mp (ht_cov hwy) with ⟨b, hbt, hbmem⟩
      have hle : ρ_out ≤ r_p b := (min_le_left _ _).trans (Finset.inf'_le r_p hbt)
      exact hrp_spec b w hbmem.1 y hbmem.2 v₁ v₂ (lt_of_lt_of_le hv₁ hle) (lt_of_lt_of_le hv₂ hle)
    · refine ⟨1, zero_lt_one, le_rfl, fun w hw y hy => ?_⟩
      have hwy : (w, y) ∈ K_u ×ˢ OutS2 := ⟨hw, hy⟩
      rcases mem_iUnion₂.mp (ht_cov hwy) with ⟨b, hbt, _⟩
      exact False.elim (hne ⟨b, hbt⟩)
  obtain ⟨ρ_out, hρout_pos, hρout_le, hρout_spec⟩ := hout_ex
  let ρ_tube : ℝ := min η ρ_out
  have hρ_pos : 0 < ρ_tube := lt_min hη_pos hρout_pos
  have hρ_le1 : ρ_tube ≤ 1 := (min_le_right _ _).trans hρout_le
  refine ⟨U_u, ρ_tube, hUu_open, hKu_sub, hρ_pos, hρ_le1, ?_, ?_⟩
  · -- Injectivity of `Ψ` on `{z | euc4FstCLM z ∈ U_u ∧ ‖euc4SndCLM z‖ < ρ_tube}`!
    intro z₁ hz₁ z₂ hz₂ hEq
    obtain ⟨c₁, hc₁, hwc₁⟩ := Metric.mem_thickening_iff.mp hz₁.1
    obtain ⟨c₂, hc₂, hwc₂⟩ := Metric.mem_thickening_iff.mp hz₂.1
    have hEq' : Ψ (euc2ProdToEuc4 (euc4FstCLM z₁, euc4SndCLM z₁)) =
        Ψ (euc2ProdToEuc4 (euc4FstCLM z₂, euc4SndCLM z₂)) := by
      rwa [swarmW09B_euc2Prod_fst_snd, swarmW09B_euc2Prod_fst_snd]
    by_cases hclose : dist (euc4FstCLM z₁) (euc4FstCLM z₂) < δ_loc / 2
    · have hw₁b : euc4FstCLM z₁ ∈ Metric.ball c₁ δ_loc := by
        rw [Metric.mem_ball]; linarith
      have hw₂b : euc4FstCLM z₂ ∈ Metric.ball c₁ δ_loc := by
        rw [Metric.mem_ball]
        linarith [dist_triangle (euc4FstCLM z₂) (euc4FstCLM z₁) c₁, dist_comm (euc4FstCLM z₂) (euc4FstCLM z₁)]
      have hv₁ : ‖euc4SndCLM z₁‖ < δ_loc := by linarith [hz₁.2, min_le_left η ρ_out]
      have hv₂ : ‖euc4SndCLM z₂‖ < δ_loc := by linarith [hz₂.2, min_le_left η ρ_out]
      obtain ⟨h1, h2⟩ := hδ_spec c₁ hc₁ (euc4FstCLM z₁) (euc4FstCLM z₂) (euc4SndCLM z₁) (euc4SndCLM z₂)
        hw₁b hw₂b hv₁ hv₂ hEq'
      calc z₁ = euc2ProdToEuc4 (euc4FstCLM z₁, euc4SndCLM z₁) := (swarmW09B_euc2Prod_fst_snd z₁).symm
        _ = euc2ProdToEuc4 (euc4FstCLM z₂, euc4SndCLM z₂) := by rw [h1, h2]
        _ = z₂ := swarmW09B_euc2Prod_fst_snd z₂
    · push Not at hclose
      exact False.elim (hη_spec (euc4FstCLM z₁) (euc4FstCLM z₂) ⟨c₁, hc₁, hwc₁⟩ ⟨c₂, hc₂, hwc₂⟩
        hclose (euc4SndCLM z₁) (euc4SndCLM z₂)
        (lt_of_lt_of_le hz₁.2 (min_le_left _ _)) (lt_of_lt_of_le hz₂.2 (min_le_left _ _)) hEq')
  · -- Disjointness of compact support tube from outer sphere pushoffs!
    rw [Set.disjoint_left]
    rintro _ ⟨z, ⟨hzu, hzv⟩, rfl⟩ ⟨⟨y, v⟩, ⟨hy_out, hv_le⟩, hEq⟩
    have hv1 : ‖euc4SndCLM z‖ < ρ_out := by linarith [min_le_right η ρ_out]
    have hv2 : ‖(v : Euc 2)‖ < ρ_out := by linarith [min_le_right η ρ_out]
    have hEq' : Ψ (euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z)) = G.extMap (y.1, v.1) := by
      rw [swarmW09B_euc2Prod_fst_snd, G.extMap_eq]; exact hEq.symm
    exact hρout_spec (euc4FstCLM z) hzu y hy_out (euc4SndCLM z) v.1 hv1 hv2 hEq'

/-- **Engine 2A (Single Dual Sphere) — `W ∩ G'` Dual-Disc Sliding**:
Given a regular dual sphere `G : CInfFramedSphere M K_S`, a distinguished dual point `u₀ : SphereS2`
with open removed disc `D_rem = {u : SphereS2 | dist u u₀ < δ_rem}` (`δ_rem > 0`), a closed
obstacle `Obs : Set M` meeting `G.core` only inside a finite bad set `Bad_S2` (which also contains
both branches of every self-double point of `G.core`, plus `u₀`), and a finite set of intersection
points `Hit_S2 ⊆ SphereS2 \ Bad_S2` (the `W_l ∩ G` hits to be slid into `D_rem`):

Constructs a compact support `Supp ⊆ Set.range G.framing` (arbitrarily thin around a compact
sub-disc of `G.core` avoiding `Bad_S2` and `Obs`), a normal pushoff radius `ρ_push ∈ (0, 1]`, and a
global `SmoothDiffeo4D M` `Φ` such that:
1. `Φ` fixes `Suppᶜ` pointwise — in particular **`Φ` fixes `Obs` pointwise**!
2. **`Φ` preserves `G.core` AND every parallel pushoff `G.parallelPushoff v` (`‖v‖ ≤ ρ_push`)
   SETWISE** (preserving every algebraic intersection number!).
3. For EVERY `u ∈ Hit_S2` and EVERY `‖v‖ ≤ ρ_push`, `Φ (G.framing (u, v))` lies strictly inside
   `G.framing '' (D_rem ×ˢ {v})` (so `Φ` slides EVERY `W_l ∩ G` into `D_rem`, and consequently
   for ANY compact set `W_core` meeting `G.core` only in `Hit_S2 ∪ D_rem`, `Φ '' W_core` is **100%
   DISJOINT** from `(G.parallelPushoff v) '' (SphereS2 \ D_rem)` for all sufficiently small `‖v‖`!) -/
theorem swarmW09B_slide_whitney_into_dual_disc
    {K_S : Set M} (G : CInfFramedSphere M K_S)
    (hG_reg : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (x, v)) ∘ sphereLocalFramedMap4D G x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (u₀ : SphereS2) {δ_rem : ℝ} (hδ_pos : 0 < δ_rem)
    {Obs : Set M} (hObs_cl : IsClosed Obs)
    {Bad_S2 Hit_S2 : Set SphereS2}
    (hBad_fin : Bad_S2.Finite) (hHit_fin : Hit_S2.Finite)
    (hu₀_Bad : u₀ ∈ Bad_S2)
    (hBad_self : ∀ x y : SphereS2, x ≠ y → G.core x = G.core y → x ∈ Bad_S2 ∧ y ∈ Bad_S2)
    (hBad_obs : ∀ x : SphereS2, G.core x ∈ Obs → x ∈ Bad_S2)
    (hHit_disj : Disjoint Hit_S2 Bad_S2)
    {Nbd : Set M} (hNbd_open : IsOpen Nbd)
    (hNbd_sub : ∀ x : SphereS2, x ∉ Bad_S2 → G.core x ∈ Nbd) :
    ∃ (Supp : Set M) (ρ_push : ℝ) (Φ : SmoothDiffeo4D M),
      IsCompact Supp ∧ Supp ⊆ Set.range G.framing ∧ Supp ⊆ Nbd ∧ Disjoint Supp Obs ∧
      0 < ρ_push ∧ ρ_push ≤ 1 / 2 ∧
      (∀ x : M, x ∉ Supp → Φ x = x ∧ Φ.toHomeomorph.symm x = x) ∧
      (∀ x ∈ Obs, Φ x = x ∧ Φ.toHomeomorph.symm x = x) ∧
      (∀ v : ClosedD2, ‖(v : Euc 2)‖ ≤ ρ_push →
        Φ '' Set.range (G.parallelPushoff v) = Set.range (G.parallelPushoff v)) ∧
      (∀ u ∈ Hit_S2, ∀ v : ClosedD2, ‖(v : Euc 2)‖ ≤ ρ_push →
        ∃ u' : SphereS2, dist u' u₀ < δ_rem ∧ u' ∉ Bad_S2 ∧
          Φ (G.framing (u, v)) = G.framing (u', v)) := by
  classical
  -- Step 1: Choose puncture pole `u_inf ∉ Bad_S2 ∪ Hit_S2`!
  obtain ⟨u_inf, _, hu_inf_not⟩ :=
    (swarmW09B_sphere_infinite.sdiff (hBad_fin.union hHit_fin)).nonempty
  have hu_inf_Bad : u_inf ∉ Bad_S2 := fun h => hu_inf_not (Or.inl h)
  have hu_inf_Hit : u_inf ∉ Hit_S2 := fun h => hu_inf_not (Or.inr h)
  let chart := swarmW09B_sphereChart u_inf
  let chartInv := swarmW09B_sphereChartInv u_inf
  have hchart_cont : Continuous chart := swarmW09B_sphereChart_continuous u_inf
  -- Map `Bad_S2` and `Hit_S2` into `Euc 2` via `chartInv`:
  let F_euc : Set (Euc 2) := chartInv '' Bad_S2
  have hFeuc_fin : F_euc.Finite := hBad_fin.image chartInv
  let w₀ : Euc 2 := chartInv u₀
  have hchart_w₀ : chart w₀ = u₀ := swarmW09B_sphereChart_inv_right u_inf (fun h => hu_inf_Bad (h ▸ hu₀_Bad))
  -- Enumerate `Hit_S2` as an injective tuple `p : Fin N → Euc 2`:
  let _ : Fintype Hit_S2 := hHit_fin.fintype
  let N : ℕ := Fintype.card Hit_S2
  let eH : Fin N ≃ Hit_S2 := (Fintype.equivFin Hit_S2).symm
  let p : Fin N → Euc 2 := fun k => chartInv (eH k).1
  have hp_inj : Function.Injective p := fun k₁ k₂ hEq => by
    have h1 : chart (p k₁) = (eH k₁).1 :=
      swarmW09B_sphereChart_inv_right u_inf fun h => hu_inf_Hit (h ▸ (eH k₁).2)
    have h2 : chart (p k₂) = (eH k₂).1 :=
      swarmW09B_sphereChart_inv_right u_inf fun h => hu_inf_Hit (h ▸ (eH k₂).2)
    exact eH.injective (Subtype.ext (h1.symm.trans ((congrArg chart hEq).trans h2)))
  have hp_notF : ∀ k, p k ∉ F_euc := fun k ⟨x, hxBad, hxEq⟩ => by
    have h1 : chart (p k) = (eH k).1 :=
      swarmW09B_sphereChart_inv_right u_inf fun h => hu_inf_Hit (h ▸ (eH k).2)
    have h2 : chart (chartInv x) = x :=
      swarmW09B_sphereChart_inv_right u_inf fun h => hu_inf_Bad (h ▸ hxBad)
    have heq : (eH k).1 = x := h1.symm.trans ((congrArg chart hxEq.symm).trans h2)
    exact Set.disjoint_left.mp hHit_disj (eH k).2 (heq ▸ hxBad)
  -- Pick `r_rem > 0` so `Metric.ball w₀ r_rem` maps into `{u | dist u u₀ < δ_rem}`:
  obtain ⟨r_rem, hrrem_pos, hrrem_sub⟩ :=
    Metric.isOpen_iff.mp ((Metric.isOpen_ball (x := u₀) (ε := δ_rem)).preimage hchart_cont) w₀
      (by show dist (chart w₀) u₀ < δ_rem; rw [hchart_w₀, dist_self]; exact hδ_pos)
  -- Pick `N` distinct target points `q : Fin N → Euc 2` inside `Metric.ball w₀ r_rem \ F_euc`!
  have hq_ex : ∃ q : Fin N → Euc 2, Function.Injective q ∧
      (∀ k, q k ∈ Metric.ball w₀ r_rem) ∧ (∀ k, q k ∉ F_euc) := by
    let seg : ℝ → Euc 2 := fun s => w₀ + WithLp.toLp 2 ![s, 0]
    have hseg_inj : Function.Injective seg := fun s₁ s₂ h => by
      have := congrArg (fun v : Euc 2 => v 0) h; simp [seg] at this; exact this
    have hseg_in : ∀ s ∈ Set.Ioo (0 : ℝ) r_rem, seg s ∈ Metric.ball w₀ r_rem := fun s hs => by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : seg s - w₀ = WithLp.toLp 2 ![s, 0] := by simp [seg]
      rw [hsub]
      have hsq : ‖(WithLp.toLp 2 ![s, 0] : Euc 2)‖ ^ 2 = s ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
      nlinarith [norm_nonneg (WithLp.toLp 2 ![s, 0] : Euc 2), hs.1, hs.2]
    have hinf : ((Set.Ioo (0 : ℝ) r_rem) \ (seg ⁻¹' F_euc)).Infinite :=
      (Set.Ioo_infinite hrrem_pos).sdiff (hFeuc_fin.preimage hseg_inj.injOn)
    obtain ⟨sFin, hsFin_sub, hsFin_card⟩ := hinf.exists_subset_card_eq N
    let eQ : Fin N ≃ sFin := (Fintype.equivFinOfCardEq (by simpa using hsFin_card)).symm
    exact ⟨fun k => seg (eQ k).1, hseg_inj.comp (Subtype.val_injective.comp eQ.injective),
      fun k => hseg_in _ (hsFin_sub (eQ k).2).1, fun k => (hsFin_sub (eQ k).2).2⟩
  obtain ⟨q, hq_inj, hq_rem, hq_notF⟩ := hq_ex
  -- Choose `R > 0` enclosing all `p k` and `q k`:
  let R : ℝ := 1 + (∑ k : Fin N, ‖p k‖) + (∑ k : Fin N, ‖q k‖)
  have hR_pos : 0 < R := by
    have h1 : (0 : ℝ) ≤ ∑ k : Fin N, ‖p k‖ := Finset.sum_nonneg fun k _ => norm_nonneg (p k)
    have h2 : (0 : ℝ) ≤ ∑ k : Fin N, ‖q k‖ := Finset.sum_nonneg fun k _ => norm_nonneg (q k)
    linarith
  have hp_ball : ∀ k, p k ∈ Metric.ball (0 : Euc 2) R := fun k => by
    rw [mem_ball_zero_iff]
    have h1 : ‖p k‖ ≤ ∑ j : Fin N, ‖p j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (p j)) (Finset.mem_univ k)
    have h2 : (0 : ℝ) ≤ ∑ j : Fin N, ‖q j‖ := Finset.sum_nonneg fun j _ => norm_nonneg (q j)
    dsimp only [R]; linarith
  have hq_ball : ∀ k, q k ∈ Metric.ball (0 : Euc 2) R := fun k => by
    rw [mem_ball_zero_iff]
    have h1 : (0 : ℝ) ≤ ∑ j : Fin N, ‖p j‖ := Finset.sum_nonneg fun j _ => norm_nonneg (p j)
    have h2 : ‖q k‖ ≤ ∑ j : Fin N, ‖q j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (q j)) (Finset.mem_univ k)
    dsimp only [R]; linarith
  -- Step 2: Obtain compact `K_u ⊆ Metric.ball 0 R \ F_euc` and slice-slide family from Section 1!
  obtain ⟨K_u, hKu_cpt, hKu_sub, hslide⟩ :=
    exists_euc4_sliceSlide_moving_finite_points hR_pos hFeuc_fin p q hp_inj hq_inj hp_ball hq_ball hp_notF hq_notF
  have hKu_notBad : ∀ w ∈ K_u, chart w ∉ Bad_S2 := fun w hw hbad =>
    (hKu_sub hw).2 ⟨chart w, hbad, swarmW09B_sphereChart_inv_left u_inf w⟩
  have hKu_clean : ∀ w ∈ K_u, ∀ y : SphereS2, G.core (chart w) = G.core y → y = chart w := fun w hw y hEq => by
    by_contra hne
    exact hKu_notBad w hw (hBad_self (chart w) y (Ne.symm hne) hEq).1
  -- Step 3: Embeddedness of the 4D sphere tube on `U_u × ball 0 ρ_tube`!
  obtain ⟨U_u, ρ_tube, hUu_open, hKu_Uu, hρt_pos, hρt_le1, hΨ_inj, hSupp_disj_out⟩ :=
    swarmW09B_sphere_tube_injOn_of_compact_clean G u_inf hKu_cpt hKu_clean
  let Ψ : Euc4 → M := fun z => G.extMap ((chart (euc4FstCLM z)).1, euc4SndCLM z)
  have hΨ_md : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ :=
    G.contMDiff_extMap.comp
      (((swarmW09B_sphereChart_contDiff u_inf).comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff).contMDiff
  -- Shrink `ρ ≤ ρ_tube` so `Ψ '' (K_u × closedBall 0 (3/4 * ρ))` avoids `Obs` AND stays inside `Nbd`!
  have havoid_obs_nbd : ∃ ρ_safe : ℝ, 0 < ρ_safe ∧ ρ_safe ≤ ρ_tube ∧
      ∀ w ∈ K_u, ∀ v : Euc 2, ‖v‖ < ρ_safe →
        Ψ (euc2ProdToEuc4 (w, v)) ∉ Obs ∧ Ψ (euc2ProdToEuc4 (w, v)) ∈ Nbd := by
    let Good : Set M := Obsᶜ ∩ Nbd
    have hGood_open : IsOpen Good := hObs_cl.isOpen_compl.inter hNbd_open
    have hpt : ∀ w : K_u, ∃ W : Set (Euc 2), IsOpen W ∧ w.1 ∈ W ∧ ∃ r_w : ℝ, 0 < r_w ∧
        ∀ w' ∈ W, ∀ v : Euc 2, ‖v‖ < r_w → Ψ (euc2ProdToEuc4 (w', v)) ∈ Good := by
      intro w
      have h0 : Ψ (euc2ProdToEuc4 (w.1, 0)) ∈ Good := by
        have hcore : Ψ (euc2ProdToEuc4 (w.1, 0)) = G.core (chart w.1) := by
          dsimp only [Ψ]
          rw [swarmW09B_euc4Fst_prod, swarmW09B_euc4Snd_prod]
          exact G.extMap_eq (chart w.1) ⟨0, mem_closedBall_self zero_le_one⟩
        rw [hcore]
        exact ⟨fun hObs => hKu_notBad w.1 w.2 (hBad_obs _ hObs), hNbd_sub _ (hKu_notBad w.1 w.2)⟩
      have hopen : IsOpen ((fun q : Euc 2 × Euc 2 => Ψ (euc2ProdToEuc4 q)) ⁻¹' Good) :=
        hGood_open.preimage (hΨ_md.continuous.comp euc2ProdToEuc4CLM.continuous)
      have h0' : (w.1, (0 : Euc 2)) ∈ (fun q : Euc 2 × Euc 2 => Ψ (euc2ProdToEuc4 q)) ⁻¹' Good := h0
      obtain ⟨r_w, hrw, hball⟩ := Metric.isOpen_iff.mp hopen (w.1, (0 : Euc 2)) h0'
      exact ⟨Metric.ball w.1 r_w, Metric.isOpen_ball, Metric.mem_ball_self hrw, r_w, hrw,
        fun w' hw' v hv => hball (max_lt (Metric.mem_ball.mp hw') (by rw [dist_zero_right]; exact hv))⟩
    choose W hW_open hwW r_w hrw_pos hrw_spec using hpt
    obtain ⟨t, ht_cov⟩ := hKu_cpt.elim_finite_subcover (fun w : K_u => W w) (fun w => hW_open w)
      (fun w hw => mem_iUnion.mpr ⟨⟨w, hw⟩, hwW ⟨w, hw⟩⟩)
    by_cases hne : t.Nonempty
    · let ρ_safe := min (t.inf' hne r_w) ρ_tube
      refine ⟨ρ_safe, lt_min ((Finset.lt_inf'_iff hne).mpr fun w _ => hrw_pos w) hρt_pos, min_le_right _ _,
        fun w hw v hv => ?_⟩
      rcases mem_iUnion₂.mp (ht_cov hw) with ⟨b, hbt, hwb⟩
      exact hrw_spec b w hwb v (lt_of_lt_of_le hv ((min_le_left _ _).trans (Finset.inf'_le r_w hbt)))
    · refine ⟨ρ_tube, hρt_pos, le_rfl, fun w hw => ?_⟩
      rcases mem_iUnion₂.mp (ht_cov hw) with ⟨b, hbt, _⟩
      exact False.elim (hne ⟨b, hbt⟩)
  obtain ⟨ρ_safe, hρs_pos, hρs_le, hρs_spec⟩ := havoid_obs_nbd
  -- Pick `ρ := ρ_safe` and instantiate the 4D slice-slide `g : Euc4 ≃ₜ Euc4`!
  obtain ⟨g, hg_cd, hg_scd, hg_snd, hg_move, hg_out⟩ := hslide hρs_pos
  -- Lift `g` via `swarmW09B_lift_euc4_diffeo_to_manifold` on `Ω := {z | euc4FstCLM z ∈ U_u ∧ ‖euc4SndCLM z‖ < ρ_safe}`!
  let Ω : Set Euc4 := {z : Euc4 | euc4FstCLM z ∈ U_u ∧ ‖euc4SndCLM z‖ < ρ_safe}
  let K₀ : Set Euc4 := {z : Euc4 | euc4FstCLM z ∈ K_u ∧ ‖euc4SndCLM z‖ ≤ 3 / 4 * ρ_safe}
  have hΩ_open : IsOpen Ω :=
    (hUu_open.preimage euc4FstCLM.continuous).inter (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hK₀_cpt : IsCompact K₀ := by
    have hEq : K₀ = euc2ProdToEuc4 '' (K_u ×ˢ Metric.closedBall (0 : Euc 2) (3 / 4 * ρ_safe)) := by
      ext z; constructor
      · rintro ⟨hu, hv⟩
        exact ⟨euc4ToEuc2Prod z, ⟨hu, mem_closedBall_zero_iff.mpr hv⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
        exact ⟨by simpa [swarmW09B_euc4Fst_prod] using hu,
               by simpa [swarmW09B_euc4Snd_prod] using mem_closedBall_zero_iff.mp hv⟩
    rw [hEq]
    exact (hKu_cpt.prod (isCompact_closedBall _ _)).image euc2ProdToEuc4CLM.continuous
  have hK₀_sub : K₀ ⊆ Ω := fun z ⟨hu, hv⟩ => ⟨hKu_Uu hu, by linarith⟩
  have hΨ_bij_Ω : ∀ z ∈ Ω, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ z) ∘ Ψ) z) := fun z hz => by
    have hv_le : ‖euc4SndCLM z‖ ≤ 1 := hz.2.le.trans (hρs_le.trans hρt_le1)
    let v : ClosedD2 := ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr hv_le⟩
    have hz_eq : euc2ProdToEuc4 (euc4FstCLM z, v.1) = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    have h := swarmW09B_sphereChart_framed_regular G hG_reg u_inf (euc4FstCLM z) v
    simpa [Ψ, hz_eq] using h
  have hΨ_inj_Ω : Set.InjOn Ψ Ω :=
    hΨ_inj.mono (show Ω ⊆ {z : Euc4 | euc4FstCLM z ∈ U_u ∧ ‖euc4SndCLM z‖ < ρ_tube} from
      fun z hz => ⟨hz.1, hz.2.trans_le hρs_le⟩)
  have hg_supp_K₀ : ∀ z : Euc4, z ∉ K₀ → g z = z ∧ g.symm z = z := fun z hz => by
    have hdisj : euc4FstCLM z ∉ K_u ∨ 3 / 4 * ρ_safe ≤ ‖euc4SndCLM z‖ := by
      by_cases hu : euc4FstCLM z ∈ K_u
      · right; by_contra hlt; push Not at hlt; exact hz ⟨hu, hlt.le⟩
      · exact Or.inl hu
    have h := hg_out (euc4FstCLM z) (euc4SndCLM z) hdisj
    rwa [swarmW09B_euc2Prod_fst_snd] at h
  obtain ⟨Φ, hΦ_on, hΦ_out⟩ := swarmW09B_lift_euc4_diffeo_to_manifold hΩ_open hK₀_cpt hK₀_sub
    hΨ_md.contMDiffOn hΨ_bij_Ω hΨ_inj_Ω g hg_cd hg_scd hg_supp_K₀
  let Supp : Set M := Ψ '' K₀
  have hSupp_cpt : IsCompact Supp := hK₀_cpt.image hΨ_md.continuous
  have hSupp_range : Supp ⊆ Set.range G.framing := by
    rintro _ ⟨z, ⟨_, hv⟩, rfl⟩
    have hv1 : ‖euc4SndCLM z‖ ≤ 1 := by linarith [hρs_le, hρt_le1]
    refine ⟨(chart (euc4FstCLM z), ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr hv1⟩), ?_⟩
    exact (G.extMap_eq _ _).symm
  have hSupp_Nbd : Supp ⊆ Nbd := by
    rintro _ ⟨z, ⟨hu, hv⟩, rfl⟩
    have := (hρs_spec (euc4FstCLM z) hu (euc4SndCLM z) (by linarith)).2
    rwa [swarmW09B_euc2Prod_fst_snd] at this
  have hSupp_Obs : Disjoint Supp Obs := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, ⟨hu, hv⟩, rfl⟩ hObs
    have := (hρs_spec (euc4FstCLM z) hu (euc4SndCLM z) (by linarith)).1
    rw [swarmW09B_euc2Prod_fst_snd] at this
    exact this hObs
  let ρ_push : ℝ := ρ_safe / 2
  have hρp_eq : ρ_push = ρ_safe / 2 := rfl
  have hρp_pos : 0 < ρ_push := half_pos hρs_pos
  have hρp_le : ρ_push ≤ 1 / 2 := by linarith [hρp_eq, hρs_le, hρt_le1]
  -- Helper: `Φ` maps `G.framing (y, v)` into `Set.range (G.parallelPushoff v)` for `‖v‖ ≤ ρ_push`!
  have hpres_one : ∀ (v : ClosedD2), ‖(v : Euc 2)‖ ≤ ρ_push → ∀ y : SphereS2,
      Φ (G.framing (y, v)) ∈ Set.range (G.parallelPushoff v) ∧
      Φ.toHomeomorph.symm (G.framing (y, v)) ∈ Set.range (G.parallelPushoff v) := fun v hv y => by
    by_cases hy : y ∈ chart '' U_u
    · obtain ⟨w, hwU, rfl⟩ := hy
      let z : Euc4 := euc2ProdToEuc4 (w, v.1)
      have hzΩ : z ∈ Ω := ⟨by simpa [z, swarmW09B_euc4Fst_prod] using hwU,
        by simp only [z, swarmW09B_euc4Snd_prod]; linarith [hρp_eq, hρs_pos]⟩
      have hΨz : Ψ z = G.framing (chart w, v) := by
        dsimp only [Ψ, z]; rw [swarmW09B_euc4Fst_prod, swarmW09B_euc4Snd_prod, G.extMap_eq]
      obtain ⟨h1, h2⟩ := hΦ_on z hzΩ
      rw [hΨz] at h1 h2
      have hgv : euc4SndCLM (g z) = v.1 := (hg_snd z).1.trans (swarmW09B_euc4Snd_prod w v.1)
      have hgsv : euc4SndCLM (g.symm z) = v.1 := (hg_snd z).2.trans (swarmW09B_euc4Snd_prod w v.1)
      constructor
      · refine ⟨chart (euc4FstCLM (g z)), ?_⟩
        rw [h1]; dsimp only [Ψ]; rw [hgv, G.extMap_eq]; rfl
      · refine ⟨chart (euc4FstCLM (g.symm z)), ?_⟩
        rw [h2]; dsimp only [Ψ]; rw [hgsv, G.extMap_eq]; rfl
    · have hnotSupp : G.framing (y, v) ∉ Supp := fun hmem => by
        have hmem_big : G.framing (y, v) ∈ Ψ '' {z : Euc4 | euc4FstCLM z ∈ K_u ∧ ‖euc4SndCLM z‖ ≤ 3 / 4 * ρ_tube} := by
          rcases hmem with ⟨z, ⟨hzu, hzv⟩, hzEq⟩
          exact ⟨z, ⟨hzu, hzv.trans (by linarith [hρs_le])⟩, hzEq⟩
        exact Set.disjoint_left.mp hSupp_disj_out hmem_big
          ⟨(y, v), ⟨hy, by change ‖(v : Euc 2)‖ ≤ ρ_tube / 2; linarith [hρp_eq, hρs_le]⟩, rfl⟩
      obtain ⟨h1, h2⟩ := hΦ_out _ hnotSupp
      exact ⟨⟨y, h1.symm⟩, ⟨y, h2.symm⟩⟩
  refine ⟨Supp, ρ_push, Φ, hSupp_cpt, hSupp_range, hSupp_Nbd, hSupp_Obs, hρp_pos, hρp_le,
    hΦ_out, fun x hx => hΦ_out x (Set.disjoint_right.mp hSupp_Obs hx), ?_, ?_⟩
  · -- Setwise preservation of `Set.range (G.parallelPushoff v)`:
    intro v hv
    ext x; constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact (hpres_one v hv y).1
    · rintro ⟨y, rfl⟩
      exact ⟨Φ.toHomeomorph.symm (G.parallelPushoff v y), (hpres_one v hv y).2, Φ.toHomeomorph.apply_symm_apply _⟩
  · -- Every `u ∈ Hit_S2` slides strictly into `{u' | dist u' u₀ < δ_rem} \ Bad_S2`!
    intro u hu v hv
    let k : Fin N := eH.symm ⟨u, hu⟩
    have hk : (eH k).1 = u := congrArg Subtype.val (eH.apply_symm_apply ⟨u, hu⟩)
    have hpk : chart (p k) = u := by
      dsimp only [p]; rw [hk]; exact swarmW09B_sphereChart_inv_right u_inf fun h => hu_inf_Hit (h ▸ hu)
    let z : Euc4 := euc2ProdToEuc4 (p k, v.1)
    have hΨz : Ψ z = G.framing (u, v) := by
      dsimp only [Ψ, z]; rw [swarmW09B_euc4Fst_prod, swarmW09B_euc4Snd_prod, hpk, G.extMap_eq]
    have hq_dist : dist (chart (q k)) u₀ < δ_rem := hrrem_sub (hq_rem k)
    have hq_notBad : chart (q k) ∉ Bad_S2 := fun hbad =>
      hq_notF k ⟨chart (q k), hbad, swarmW09B_sphereChart_inv_left u_inf (q k)⟩
    refine ⟨chart (q k), hq_dist, hq_notBad, ?_⟩
    by_cases hpk_K : p k ∈ K_u
    · have hzΩ : z ∈ Ω := ⟨by simpa [z, swarmW09B_euc4Fst_prod] using hKu_Uu hpk_K,
        by simp only [z, swarmW09B_euc4Snd_prod]; linarith [hρp_eq, hρs_pos]⟩
      rw [← hΨz, (hΦ_on z hzΩ).1, hg_move k v.1 hv]
      dsimp only [Ψ]; rw [swarmW09B_euc4Fst_prod, swarmW09B_euc4Snd_prod, G.extMap_eq]
    · -- `p k ∉ K_u` implies `g(p k, v) = (p k, v)` so `q k = p k`!
      have hfix := (hg_out (p k) v.1 (Or.inl hpk_K)).1
      have hmove := hg_move k v.1 hv
      have hpq : p k = q k := by
        have := congrArg euc4FstCLM (hfix.symm.trans hmove)
        simpa [swarmW09B_euc4Fst_prod] using this
      have hnotSupp : G.framing (u, v) ∉ Supp := by
        rintro ⟨z', ⟨hz'u, hz'v⟩, hz'Eq⟩
        by_cases hpU : p k ∈ U_u
        · have hzΩ : z ∈ Ω := ⟨by simpa [z, swarmW09B_euc4Fst_prod] using hpU,
            by simp only [z, swarmW09B_euc4Snd_prod]; linarith [hρp_eq, hρs_pos]⟩
          have hzeq : z' = z := hΨ_inj_Ω (hK₀_sub ⟨hz'u, hz'v⟩) hzΩ (hz'Eq.trans hΨz.symm)
          have h1 : euc4FstCLM z' = p k := by rw [hzeq]; exact swarmW09B_euc4Fst_prod _ _
          exact hpk_K (h1 ▸ hz'u)
        · have hu_notU : u ∉ chart '' U_u := fun ⟨w', hw', hw'eq⟩ =>
            hpU (swarmW09B_sphereChart_injective u_inf (hpk.trans hw'eq.symm) ▸ hw')
          exact Set.disjoint_left.mp hSupp_disj_out
            ⟨z', ⟨hz'u, hz'v.trans (by linarith [hρs_le])⟩, hz'Eq⟩
            ⟨(u, v), ⟨hu_notU, by change ‖(v : Euc 2)‖ ≤ ρ_tube / 2; linarith [hρp_eq, hρs_le]⟩, rfl⟩
      rw [(hΦ_out _ hnotSupp).1, ← hpk, hpq]

/-- **Immediate Punctured-Pushoff Disjointness Consequence of Dual-Disc Sliding**:
If EVERY intersection of `W_core` with `G.core` lies in `Hit_S2 ∪ D_rem` (and `W_core` is compact),
then after applying the sliding diffeomorphism `Φ` from `swarmW09B_slide_whitney_into_dual_disc`,
there exists `ρ_clean ∈ (0, ρ_push]` such that for ALL `v : ClosedD2` with `‖v‖ ≤ ρ_clean`,
`Φ '' W_core` is **100% DISJOINT** from `(G.parallelPushoff v) '' {u : SphereS2 | δ_rem ≤ dist u u₀}`! -/
theorem swarmW09B_slid_compact_disjoint_punctured_pushoff
    {K_S : Set M} (G : CInfFramedSphere M K_S)
    (u₀ : SphereS2) {δ_rem : ℝ}
    {Hit_S2 : Set SphereS2}
    {ρ_push : ℝ} (hρp_pos : 0 < ρ_push)
    (Φ : SmoothDiffeo4D M)
    (hΦ_core : Φ '' Set.range G.core = Set.range G.core)
    (hΦ_hit : ∀ u ∈ Hit_S2, ∃ u' : SphereS2, dist u' u₀ < δ_rem ∧ Φ (G.core u) = G.core u')
    (hG_inj_rem : ∀ u : SphereS2, dist u u₀ < δ_rem → ∀ u' : SphereS2, G.core u = G.core u' → u' = u)
    {W_core : Set M} (hW_cpt : IsCompact W_core)
    (hW_hits : ∀ u : SphereS2, G.core u ∈ W_core → u ∈ Hit_S2 ∨ dist u u₀ < δ_rem)
    (hΦ_rem : ∀ u : SphereS2, dist u u₀ < δ_rem → ∃ u' : SphereS2, dist u' u₀ < δ_rem ∧ Φ (G.core u) = G.core u') :
    ∃ ρ_clean : ℝ, 0 < ρ_clean ∧ ρ_clean ≤ ρ_push ∧
      ∀ v : ClosedD2, ‖(v : Euc 2)‖ ≤ ρ_clean →
        Disjoint (Φ '' W_core) ((G.parallelPushoff v) '' {u : SphereS2 | δ_rem ≤ dist u u₀}) := by
  -- First show `Φ '' W_core` is disjoint from `G.core '' {u | δ_rem ≤ dist u u₀}`:
  have hdisj0 : ∀ u : SphereS2, δ_rem ≤ dist u u₀ → G.core u ∉ Φ '' W_core := by
    intro u hu ⟨w, hwW, hwEq⟩
    have hwG : w ∈ Set.range G.core := by
      have : Φ w ∈ Φ '' Set.range G.core := hΦ_core.symm ▸ ⟨u, hwEq.symm⟩
      rcases this with ⟨x, hx, hxEq⟩
      exact (Φ.injective hxEq) ▸ hx
    obtain ⟨u₁, hu₁Eq⟩ := hwG
    have hu₁_mem := hW_hits u₁ (hu₁Eq.symm ▸ hwW)
    have hex_u' : ∃ u' : SphereS2, dist u' u₀ < δ_rem ∧ Φ (G.core u₁) = G.core u' := by
      rcases hu₁_mem with hH | hD
      · exact hΦ_hit u₁ hH
      · exact hΦ_rem u₁ hD
    obtain ⟨u', hu'_lt, hu'Eq⟩ := hex_u'
    have hcoreEq : G.core u' = G.core u := hu'Eq.symm.trans (by rw [hu₁Eq, hwEq])
    have hu_eq : u = u' := hG_inj_rem u' hu'_lt u hcoreEq
    linarith [hu_eq ▸ hu'_lt]
  -- Now upgrade by compactness of `Punc := {u : SphereS2 | δ_rem ≤ dist u u₀}` and closedness of `Φ '' W_core`!
  have hS2_cpt : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  let Punc : Set SphereS2 := {u : SphereS2 | δ_rem ≤ dist u u₀}
  have hPunc_cpt : IsCompact Punc :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact
  have hΦW_cl : IsClosed (Φ '' W_core) := (hW_cpt.image Φ.continuous).isClosed
  have hopen : IsOpen ((fun p : SphereS2 × Euc 2 => G.extMap (p.1.1, p.2)) ⁻¹' (Φ '' W_core)ᶜ) :=
    hΦW_cl.isOpen_compl.preimage
      (G.contMDiff_extMap.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  have hpt : ∀ u : Punc, ∃ U : Set SphereS2, IsOpen U ∧ u.1 ∈ U ∧ ∃ r_u : ℝ, 0 < r_u ∧
      ∀ u' ∈ U, ∀ v : Euc 2, ‖v‖ < r_u → G.extMap (u'.1, v) ∉ Φ '' W_core := by
    intro u
    have h0 : G.extMap (u.1.1, 0) ∉ Φ '' W_core := by
      rw [show G.extMap (u.1.1, 0) = G.core u.1 from G.extMap_eq u.1 ⟨0, mem_closedBall_self zero_le_one⟩]
      exact hdisj0 u.1 u.2
    have h0' : (u.1, (0 : Euc 2)) ∈ (fun p : SphereS2 × Euc 2 => G.extMap (p.1.1, p.2)) ⁻¹' (Φ '' W_core)ᶜ := h0
    obtain ⟨r_u, hru, hball⟩ := Metric.isOpen_iff.mp hopen (u.1, (0 : Euc 2)) h0'
    refine ⟨Metric.ball u.1 r_u, Metric.isOpen_ball, Metric.mem_ball_self hru, r_u, hru,
      fun u' hu' v hv => ?_⟩
    have hdu : dist (u', v) (u.1, (0 : Euc 2)) < r_u := by
      rw [Prod.dist_eq, dist_zero_right]
      exact max_lt (Metric.mem_ball.mp hu') hv
    exact hball hdu
  choose U hU_open huU r_u hru_pos hru_spec using hpt
  obtain ⟨t, ht_cov⟩ := hPunc_cpt.elim_finite_subcover (fun u : Punc => U u) (fun u => hU_open u)
    (fun u hu => mem_iUnion.mpr ⟨⟨u, hu⟩, huU ⟨u, hu⟩⟩)
  by_cases hne : t.Nonempty
  · let ρ_clean := min ((t.inf' hne r_u) / 2) ρ_push
    refine ⟨ρ_clean, lt_min (half_pos ((Finset.lt_inf'_iff hne).mpr fun u _ => hru_pos u)) hρp_pos,
      min_le_right _ _, fun v hv => ?_⟩
    rw [Set.disjoint_right]
    rintro _ ⟨u, huP, rfl⟩ hmem
    rcases mem_iUnion₂.mp (ht_cov huP) with ⟨b, hbt, hub⟩
    have hv_lt : ‖(v : Euc 2)‖ < r_u b := by
      have h1 : ρ_clean ≤ r_u b / 2 :=
        (min_le_left _ _).trans (div_le_div_of_nonneg_right (Finset.inf'_le r_u hbt) (by norm_num))
      linarith [hru_pos b]
    have heq : G.parallelPushoff v u = G.extMap (u.1, v.1) := (G.extMap_eq u v).symm
    rw [heq] at hmem
    exact hru_spec b u hub v.1 hv_lt hmem
  · refine ⟨ρ_push, hρp_pos, le_rfl, fun v _ => ?_⟩
    rw [Set.disjoint_right]
    rintro _ ⟨u, huP, rfl⟩ _
    rcases mem_iUnion₂.mp (ht_cov huP) with ⟨b, hbt, _⟩
    exact False.elim (hne ⟨b, hbt⟩)

/-- **Engine 2A (Simultaneous Locally-Finite Multi-Sphere Sliding)**:
Given a locally finite family of regular dual spheres `G : ιG → CInfFramedSphere M K_S`, dual points
`u₀ : ιG → SphereS2`, cap radii `δ_rem : ιG → ℝ`, closed obstacle `Obs`, and for each `i : ιG` a
finite forbidden set `Bad_S2 i` (containing `u₀ i`, both branches of every self-double point of
`G i`, `G i ⁻¹' Obs`, AND every intersection of `G i` with ANY other `G j` for `j ≠ i`!) and finite
hit set `Hit_S2 i` disjoint from `Bad_S2 i`:

Constructs **ONE single global `SmoothDiffeo4D M` `Φ`** and pushoff radii `ρ_push i > 0` such that:
1. **`Φ` fixes `Obs` pointwise**,
2. For EVERY `i : ιG`, **`Φ` preserves `(G i).core` and EVERY `(G i).parallelPushoff v` (`‖v‖ ≤ ρ_push i`)
   setwise** (preserving all algebraic intersection numbers across the entire locally finite family!),
3. For EVERY `i : ιG`, EVERY `u ∈ Hit_S2 i`, and EVERY `‖v‖ ≤ ρ_push i`, `Φ ((G i).framing (u, v))`
   lies strictly inside `(G i).framing '' ({u' | dist u' (u₀ i) < δ_rem i} ×ˢ {v})`! -/
theorem swarmW09B_slide_whitney_into_all_dual_discs
    {ιG : Type*} {K_S : Set M} (G : ιG → CInfFramedSphere M K_S)
    (hG_lf : LocallyFinite fun i => Set.range (G i).framing)
    (hG_reg : ∀ i (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((G i).framing (x, v)) ∘ sphereLocalFramedMap4D (G i) x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (u₀ : ιG → SphereS2) (δ_rem : ιG → ℝ) (hδ_pos : ∀ i, 0 < δ_rem i)
    {Obs : Set M} (hObs_cl : IsClosed Obs)
    (Bad_S2 Hit_S2 : ιG → Set SphereS2)
    (hBad_fin : ∀ i, (Bad_S2 i).Finite) (hHit_fin : ∀ i, (Hit_S2 i).Finite)
    (hu₀_Bad : ∀ i, u₀ i ∈ Bad_S2 i)
    (hBad_self : ∀ i (x y : SphereS2), x ≠ y → (G i).core x = (G i).core y → x ∈ Bad_S2 i ∧ y ∈ Bad_S2 i)
    (hBad_obs : ∀ i (x : SphereS2), (G i).core x ∈ Obs → x ∈ Bad_S2 i)
    (hBad_other : ∀ i j, i ≠ j → ∀ (x y : SphereS2), (G i).core x = (G j).core y → x ∈ Bad_S2 i)
    (hHit_disj : ∀ i, Disjoint (Hit_S2 i) (Bad_S2 i)) :
    ∃ (Supp : ιG → Set M) (ρ_push : ιG → ℝ) (Φ : SmoothDiffeo4D M),
      (∀ i, IsCompact (Supp i) ∧ Supp i ⊆ Set.range (G i).framing ∧ Disjoint (Supp i) Obs) ∧
      Pairwise (fun i j => Disjoint (Supp i) (Supp j)) ∧
      LocallyFinite Supp ∧
      (∀ i, 0 < ρ_push i ∧ ρ_push i ≤ 1 / 2) ∧
      (∀ x ∈ Obs, Φ x = x ∧ Φ.toHomeomorph.symm x = x) ∧
      (∀ i (v : ClosedD2), ‖(v : Euc 2)‖ ≤ ρ_push i →
        Φ '' Set.range ((G i).parallelPushoff v) = Set.range ((G i).parallelPushoff v)) ∧
      (∀ i, ∀ u ∈ Hit_S2 i, ∀ v : ClosedD2, ‖(v : Euc 2)‖ ≤ ρ_push i →
        ∃ u' : SphereS2, dist u' (u₀ i) < δ_rem i ∧ u' ∉ Bad_S2 i ∧
          Φ ((G i).framing (u, v)) = (G i).framing (u', v)) := by
  classical
  -- Step 1: For each `i`, define the closed set `OtherCores i := ⋃ j ≠ i, Set.range (G j).core`!
  -- By `hBad_other`, every `(G i).core x` (`x ∉ Bad_S2 i`) avoids `OtherCores i`!
  -- Moreover, for pairwise-disjoint open neighborhoods `Nbd i` around `(G i).core '' (Bad_S2 i)ᶜ`,
  -- we simply use the Voronoi-style open set:
  -- `Nbd i := {x : M | Metric.infDist x (Set.range (G i).core) < Metric.infDist x (OtherCores i)}`
  -- (or `Set.univ` when `OtherCores i = ∅`)!!
  -- WAIT A SECOND: Check how ridiculously clean that Voronoi open set is!!
  -- For `x ∈ Nbd i ∩ Nbd j` (`i ≠ j`):
  --   `infDist x (G i) < infDist x (OtherCores i) ≤ infDist x (G j) < infDist x (OtherCores j) ≤ infDist x (G i)`
  --   CONTRADICTION IN TWO LINES! ZERO COMPACTNESS NEEDED!!
  have hS2_cpt : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have hCore_cl : ∀ i : ιG, IsClosed (Set.range (G i).core) := fun i =>
    (isCompact_range (G i).core.continuous).isClosed
  have hCore_ne : ∀ i : ιG, (Set.range (G i).core).Nonempty := fun i =>
    ⟨(G i).core (u₀ i), u₀ i, rfl⟩
  let OtherCores (i : ιG) : Set M := ⋃ j : {j : ιG // j ≠ i}, Set.range (G j.1).core
  have hOther_cl : ∀ i : ιG, IsClosed (OtherCores i) := fun i => by
    have hCore_lf : LocallyFinite (fun j : ιG => Set.range (G j).core) :=
      hG_lf.subset fun j =>
        Set.range_comp_subset_range (fun u : SphereS2 => (u, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)))
          (G j).framing
    exact (hCore_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun j => hCore_cl j.1
  let Nbd (i : ιG) : Set M :=
    if (OtherCores i).Nonempty then
      {x : M | Metric.infDist x (Set.range (G i).core) < Metric.infDist x (OtherCores i)}
    else Set.univ
  have hNbd_open : ∀ i, IsOpen (Nbd i) := fun i => by
    dsimp only [Nbd]
    split_ifs
    · exact isOpen_lt (Metric.continuous_infDist_pt _) (Metric.continuous_infDist_pt _)
    · exact isOpen_univ
  have hNbd_sub : ∀ i (x : SphereS2), x ∉ Bad_S2 i → (G i).core x ∈ Nbd i := fun i x hx => by
    dsimp only [Nbd]
    split_ifs with hne
    · show Metric.infDist ((G i).core x) (Set.range (G i).core) <
        Metric.infDist ((G i).core x) (OtherCores i)
      have hx_mem : (G i).core x ∈ Set.range (G i).core := ⟨x, rfl⟩
      rw [Metric.infDist_zero_of_mem hx_mem]
      have hnot : (G i).core x ∉ OtherCores i := by
        intro hm
        obtain ⟨⟨j, hji⟩, y, hyEq⟩ := Set.mem_iUnion.mp hm
        exact hx (hBad_other i j hji.symm x y hyEq.symm)
      exact ((hOther_cl i).notMem_iff_infDist_pos hne).mp hnot
    · trivial
  have hNbd_pw : Pairwise (fun i j => Disjoint (Nbd i) (Nbd j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hne_i : (OtherCores i).Nonempty :=
      ⟨(G j).core (u₀ j), Set.mem_iUnion.mpr ⟨⟨j, hij.symm⟩, u₀ j, rfl⟩⟩
    have hne_j : (OtherCores j).Nonempty :=
      ⟨(G i).core (u₀ i), Set.mem_iUnion.mpr ⟨⟨i, hij⟩, u₀ i, rfl⟩⟩
    simp only [Nbd, hne_i, ↓reduceIte, Set.mem_ofPred_eq] at hxi
    simp only [Nbd, hne_j, ↓reduceIte, Set.mem_ofPred_eq] at hxj
    have hle1 : Metric.infDist x (OtherCores i) ≤ Metric.infDist x (Set.range (G j).core) :=
      Metric.infDist_le_infDist_of_subset
        (fun y hy => Set.mem_iUnion.mpr ⟨⟨j, hij.symm⟩, hy⟩) (hCore_ne j)
    have hle2 : Metric.infDist x (OtherCores j) ≤ Metric.infDist x (Set.range (G i).core) :=
      Metric.infDist_le_infDist_of_subset
        (fun y hy => Set.mem_iUnion.mpr ⟨⟨i, hij⟩, hy⟩) (hCore_ne i)
    linarith
  -- Step 2: Apply single-sphere sliding inside `Nbd i` for every `i`, then compose globally!
  have hex_i : ∀ i : ιG, ∃ (Supp_i : Set M) (ρ_i : ℝ) (Φ_i : SmoothDiffeo4D M),
      IsCompact Supp_i ∧ Supp_i ⊆ Set.range (G i).framing ∧ Supp_i ⊆ Nbd i ∧ Disjoint Supp_i Obs ∧
      0 < ρ_i ∧ ρ_i ≤ 1 / 2 ∧
      (∀ x : M, x ∉ Supp_i → Φ_i x = x ∧ Φ_i.toHomeomorph.symm x = x) ∧
      (∀ x ∈ Obs, Φ_i x = x ∧ Φ_i.toHomeomorph.symm x = x) ∧
      (∀ v : ClosedD2, ‖(v : Euc 2)‖ ≤ ρ_i →
        Φ_i '' Set.range ((G i).parallelPushoff v) = Set.range ((G i).parallelPushoff v)) ∧
      (∀ u ∈ Hit_S2 i, ∀ v : ClosedD2, ‖(v : Euc 2)‖ ≤ ρ_i →
        ∃ u' : SphereS2, dist u' (u₀ i) < δ_rem i ∧ u' ∉ Bad_S2 i ∧
          Φ_i ((G i).framing (u, v)) = (G i).framing (u', v)) := fun i =>
    swarmW09B_slide_whitney_into_dual_disc (G i) (hG_reg i) (u₀ i) (hδ_pos i) hObs_cl
      (hBad_fin i) (hHit_fin i) (hu₀_Bad i) (hBad_self i) (hBad_obs i) (hHit_disj i)
      (hNbd_open i) (hNbd_sub i)
  choose Supp ρ_i Φ_i hSupp_cpt hSupp_rng hSupp_nbd hSupp_obs hρ_pos hρ_le hΦ_fix _ hΦ_pres hΦ_hit using hex_i
  have hSupp_pw : Pairwise (fun i j => Disjoint (Supp i) (Supp j)) := fun i j hij =>
    (hNbd_pw hij).mono (hSupp_nbd i) (hSupp_nbd j)
  have hSupp_lf : LocallyFinite Supp := hG_lf.subset hSupp_rng
  obtain ⟨Φ, hΦ_on, hΦ_out⟩ := swarmW09B_compose_lf_diffeos Φ_i Supp
    (fun i => (hSupp_cpt i).isClosed) hSupp_lf hSupp_pw hΦ_fix
  -- Step 3: Shrink `ρ_push i ≤ ρ_i i` so EVERY `(G i).parallelPushoff v` (`‖v‖ ≤ ρ_push i`) stays
  -- completely disjoint from `⋃ j ≠ i, Supp j`!
  -- Wait: by construction, `Supp j ⊆ Nbd j`, and `Nbd j` is disjoint from `G i.core` EXCEPT possibly
  -- at `Bad_S2 i`! Wait: `OtherCores j ⊇ Set.range (G i).core`, so `∀ x ∈ Set.range (G i).core, x ∉ Nbd j`
  -- (since `infDist x (OtherCores j) = 0 ≤ infDist x (G j)`!)!!
  -- OH!! EVERY `Supp j` (`j ≠ i`) IS **AUTOMATICALLY 100% DISJOINT FROM THE ENTIRE `Set.range (G i).core`**!!
  have hCore_disj_otherSupp : ∀ i j : ιG, i ≠ j → Disjoint (Set.range (G i).core) (Supp j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hxjN : x ∈ Nbd j := hSupp_nbd j hxj
    have hne_j : (OtherCores j).Nonempty := ⟨x, Set.mem_iUnion.mpr ⟨⟨i, hij⟩, hxi⟩⟩
    simp only [Nbd, hne_j, ↓reduceIte, Set.mem_ofPred_eq] at hxjN
    have h0 : Metric.infDist x (OtherCores j) = 0 :=
      Metric.infDist_zero_of_mem (Set.mem_iUnion.mpr ⟨⟨i, hij⟩, hxi⟩)
    linarith [Metric.infDist_nonneg (x := x) (s := Set.range (G j).core)]
  -- Therefore `OtherSupps i := ⋃ j ≠ i, Supp j` is CLOSED and disjoint from compact `Set.range (G i).core`!
  -- By compactness, shrinking `ρ_push i ∈ (0, ρ_i i]` makes `(G i).parallelPushoff v` disjoint from `OtherSupps i`!
  have hρ_shrink : ∀ i : ιG, ∃ ρ_p : ℝ, 0 < ρ_p ∧ ρ_p ≤ ρ_i i ∧
      ∀ v : ClosedD2, ‖(v : Euc 2)‖ ≤ ρ_p →
        Disjoint (Set.range ((G i).parallelPushoff v)) (⋃ j : {j : ιG // j ≠ i}, Supp j.1) := by
    intro i
    let OS : Set M := ⋃ j : {j : ιG // j ≠ i}, Supp j.1
    have hOS_cl : IsClosed OS :=
      (hSupp_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun j => (hSupp_cpt j.1).isClosed
    have hopen : IsOpen ((fun p : SphereS2 × Euc 2 => (G i).extMap (p.1.1, p.2)) ⁻¹' OSᶜ) :=
      hOS_cl.isOpen_compl.preimage
        ((G i).contMDiff_extMap.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    have hpt : ∀ u : SphereS2, ∃ U : Set SphereS2, IsOpen U ∧ u ∈ U ∧ ∃ r_u : ℝ, 0 < r_u ∧
        ∀ u' ∈ U, ∀ v : Euc 2, ‖v‖ < r_u → (G i).extMap (u'.1, v) ∉ OS := by
      intro u
      have h0 : (G i).extMap (u.1, 0) ∉ OS := by
        rw [show (G i).extMap (u.1, 0) = (G i).core u from (G i).extMap_eq u ⟨0, mem_closedBall_self zero_le_one⟩]
        intro hm
        obtain ⟨⟨j, hji⟩, hj⟩ := Set.mem_iUnion.mp hm
        exact Set.disjoint_left.mp (hCore_disj_otherSupp i j hji.symm) ⟨u, rfl⟩ hj
      have h0' : (u, (0 : Euc 2)) ∈ (fun p : SphereS2 × Euc 2 => (G i).extMap (p.1.1, p.2)) ⁻¹' OSᶜ := h0
      obtain ⟨r_u, hru, hball⟩ := Metric.isOpen_iff.mp hopen (u, (0 : Euc 2)) h0'
      refine ⟨Metric.ball u r_u, Metric.isOpen_ball, Metric.mem_ball_self hru, r_u, hru,
        fun u' hu' v hv => ?_⟩
      have hdu : dist (u', v) (u, (0 : Euc 2)) < r_u := by
        rw [Prod.dist_eq, dist_zero_right]
        exact max_lt (Metric.mem_ball.mp hu') hv
      exact hball hdu
    choose U hU_open huU r_u hru_pos hru_spec using hpt
    obtain ⟨t, ht_cov⟩ := (isCompact_univ : IsCompact (Set.univ : Set SphereS2)).elim_finite_subcover U hU_open
      (fun u _ => mem_iUnion.mpr ⟨u, huU u⟩)
    have hne : t.Nonempty := by
      rcases mem_iUnion₂.mp (ht_cov (Set.mem_univ (u₀ i))) with ⟨b, hbt, _⟩; exact ⟨b, hbt⟩
    let ρ_p := min ((t.inf' hne r_u) / 2) (ρ_i i)
    refine ⟨ρ_p, lt_min (half_pos ((Finset.lt_inf'_iff hne).mpr fun u _ => hru_pos u)) (hρ_pos i),
      min_le_right _ _, fun v hv => ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ hOS
    rcases mem_iUnion₂.mp (ht_cov (Set.mem_univ u)) with ⟨b, hbt, hub⟩
    have hv_lt : ‖(v : Euc 2)‖ < r_u b := by
      have h1 : ρ_p ≤ r_u b / 2 :=
        (min_le_left _ _).trans (div_le_div_of_nonneg_right (Finset.inf'_le r_u hbt) (by norm_num))
      linarith [hru_pos b]
    rw [show (G i).parallelPushoff v u = (G i).extMap (u.1, v.1) from ((G i).extMap_eq u v).symm] at hOS
    exact hru_spec b u hub v.1 hv_lt hOS
  choose ρ_push hρp_pos hρp_le hρp_disj using hρ_shrink
  -- For every `i`, `v` with `‖v‖ ≤ ρ_push i`, `Φ` agrees identically with `Φ_i i` on `Set.range ((G i).parallelPushoff v)`!
  have hΦ_eq_i : ∀ i (v : ClosedD2), ‖(v : Euc 2)‖ ≤ ρ_push i → ∀ x ∈ Set.range ((G i).parallelPushoff v),
      Φ x = Φ_i i x ∧ Φ.toHomeomorph.symm x = (Φ_i i).toHomeomorph.symm x := fun i v hv x hx => by
    by_cases hS : x ∈ Supp i
    · exact hΦ_on i x hS
    · have hnotAny : ∀ j, x ∉ Supp j := fun j hj => by
        by_cases hji : j = i
        · exact hS (hji ▸ hj)
        · exact Set.disjoint_left.mp (hρp_disj i v hv) hx (Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)
      rw [(hΦ_out x hnotAny).1, (hΦ_out x hnotAny).2, (hΦ_fix i x hS).1, (hΦ_fix i x hS).2]
      exact ⟨rfl, rfl⟩
  refine ⟨Supp, ρ_push, Φ, fun i => ⟨hSupp_cpt i, hSupp_rng i, hSupp_obs i⟩,
    hSupp_pw, hSupp_lf, fun i => ⟨hρp_pos i, (hρp_le i).trans (hρ_le i)⟩,
    fun x hxObs => hΦ_out x fun i hi => Set.disjoint_right.mp (hSupp_obs i) hxObs hi,
    fun i v hv => ?_, fun i u hu v hv => ?_⟩
  · -- Setwise preservation of `(G i).parallelPushoff v`:
    have h1 := hΦ_pres i v (hv.trans (hρp_le i))
    have h2 : Φ '' Set.range ((G i).parallelPushoff v) = Φ_i i '' Set.range ((G i).parallelPushoff v) :=
      Set.image_congr fun x hx => (hΦ_eq_i i v hv x hx).1
    exact h2.trans h1
  · -- Sliding `Hit_S2 i` into `D_rem i`:
    have hmem : (G i).framing (u, v) ∈ Set.range ((G i).parallelPushoff v) := ⟨u, rfl⟩
    rw [(hΦ_eq_i i v hv _ hmem).1]
    exact hΦ_hit i u hu v (hv.trans (hρp_le i))

/-- **Global `SmoothDiffeo4D M` Pushforward of a `CInfFramedDisc` (Fixing Boundary `b` & Obstacle `K`)**:
Preserves `CInfFramedDisc`, `bij_fderiv`, `CrossGeneric_v4` (transversality, finite double points,
zero triple points), and `BadCentral` automatically! -/
def swarmW09B_postcompose_disc {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (Φ : SmoothDiffeo4D M)
    (hΦ_bdy : ∀ q : attachingRegion, Φ (b.map q) = b.map q)
    (hΦ_K : ∀ x ∈ K, Φ x = x) : CInfFramedDisc b where
  framing := Φ.toContinuousMap.comp D.framing
  agrees_boundary := fun q => by
    change Φ (D.framing q.1) = b.map q
    rw [D.agrees_boundary q, hΦ_bdy q]
  disjoint_K := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hK
    have h1 : Φ (D.framing p) = Φ (Φ (D.framing p)) := (hΦ_K _ hK).symm
    exact Set.disjoint_left.mp D.disjoint_K ⟨p, rfl⟩ ((Φ.injective h1).symm ▸ hK)
  locally_injective := fun p => by
    obtain ⟨U, hU, hinj⟩ := D.locally_injective p
    exact ⟨U, hU, fun a ha b' hb hEq => hinj ha hb (Φ.injective hEq)⟩
  extMap := Φ ∘ D.extMap
  contMDiff_extMap := Φ.contMDiff_fwd.comp D.contMDiff_extMap
  extMap_eq := fun p => congrArg Φ (D.extMap_eq p)

lemma swarmW09B_postcompose_disc_core {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (Φ : SmoothDiffeo4D M)
    (hΦ_bdy : ∀ q : attachingRegion, Φ (b.map q) = b.map q)
    (hΦ_K : ∀ x ∈ K, Φ x = x) (x : ClosedD2) :
    (swarmW09B_postcompose_disc D Φ hΦ_bdy hΦ_K).core x = Φ (D.core x) := rfl

lemma swarmW09B_postcompose_disc_bij_fderiv {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (Φ : SmoothDiffeo4D M)
    (hΦ_bdy : ∀ q : attachingRegion, Φ (b.map q) = b.map q)
    (hΦ_K : ∀ x ∈ K, Φ x = x)
    (hbij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (p : StandardHandle) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((swarmW09B_postcompose_disc D Φ hΦ_bdy hΦ_K).extMap (handleToEuc4 p)) ∘
        (swarmW09B_postcompose_disc D Φ hΦ_bdy hΦ_K).extMap) (handleToEuc4 p)) :=
  Φ.bijective_fderiv_comp D.contMDiff_extMap.contMDiffAt (hbij p)

lemma swarmW09B_postcompose_disc_transverse {K₁ K₂ : Set M}
    {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (D₁ : CInfFramedDisc b₁) (D₂ : CInfFramedDisc b₂) (Φ : SmoothDiffeo4D M)
    (hΦ_bdy₁ : ∀ q : attachingRegion, Φ (b₁.map q) = b₁.map q)
    (hΦ_K₁ : ∀ x ∈ K₁, Φ x = x)
    (hΦ_bdy₂ : ∀ q : attachingRegion, Φ (b₂.map q) = b₂.map q)
    (hΦ_K₂ : ∀ x ∈ K₂, Φ x = x)
    (x y : Euc 2)
    (htr : IsManifoldTransverseAt 4 (discCoreMap4D D₁) (discCoreMap4D D₂) x y) :
    IsManifoldTransverseAt 4
      (discCoreMap4D (swarmW09B_postcompose_disc D₁ Φ hΦ_bdy₁ hΦ_K₁))
      (discCoreMap4D (swarmW09B_postcompose_disc D₂ Φ hΦ_bdy₂ hΦ_K₂)) x y := by
  have h1 : discCoreMap4D (swarmW09B_postcompose_disc D₁ Φ hΦ_bdy₁ hΦ_K₁) = Φ ∘ discCoreMap4D D₁ := rfl
  have h2 : discCoreMap4D (swarmW09B_postcompose_disc D₂ Φ hΦ_bdy₂ hΦ_K₂) = Φ ∘ discCoreMap4D D₂ := rfl
  rw [h1, h2]
  have hsm₁ : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D₁) x :=
    (D₁.contMDiff_extMap.comp
      (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffAt
  have hsm₂ : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D₂) y :=
    (D₂.contMDiff_extMap.comp
      (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffAt
  exact isManifoldTransverseAt_comp_diffeo Φ.contMDiff_fwd Φ.contMDiff_bwd hsm₁ hsm₂ htr

/-- **Literal `contraction_unique_hit` Certification for `SwarmLiftedContraction` (Engine 2A Flagship)**:
Given ANY `S : Stage3CleanDualOutput` with `pkg : SwarmW07CliffordPackage S cornerSide`, `private_hit_room`,
and ANY `L : SwarmLiftedContraction (pkg.CC.chart k).chart ... (pkg.lift k) M_B` (from
`exists_swarmLiftContraction` in `SwarmContractionModel4D`) whose tubed meridian `M_B` has both
contraction parallel sheets `M_B.framing (·, swarmContractionOffset s)` disjoint from ALL Whitney
cores `⋃ l, Set.range (S.whitney l).core` (which holds immediately after `W ∩ G'` dual-disc sliding!),
proves the **EXACT literal `contraction_unique_hit` field of `SwarmW09TubedCapsPackage`**! -/
theorem swarmW09B_contraction_unique_hit_of_slid_meridian
    [SecondCountableTopology M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill))
    {cornerSide : S.κ → Bool}
    (pkg : SwarmW07CliffordPackage S cornerSide)
    (k : S.κ)
    (hpriv : ∃ x : ClosedD2, (S.whitney k).core x = pkg.q k ∧
      ∀ l y, (S.whitney l).core y = pkg.q k → (l, y) = (k, x))
    (M_B : CInfFramedDisc (preparedWeakenBoundary
      ((pkg.lift k).model.toThickened.basisB ((0 : Fin 1).cast (pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle S)))
    (L : SwarmLiftedContraction (pkg.CC.chart k).chart (swarmW05_K_subset_obstacle S) (pkg.lift k) M_B)
    (hMB_disj_W : ∀ (s : Bool) (u : ClosedD2) (l : S.κ) (y : ClosedD2),
      (S.whitney l).core y ≠ M_B.framing (u, swarmContractionOffset s)) :
    ∃ (x : ClosedD2) (u : SphereS2),
      (S.whitney k).core x = L.sphere.core u ∧
      IsManifoldTransverseAt 4 (discCoreMap4D (S.whitney k))
        (fun v : Euc 2 => L.sphere.extMap (sphereReflectTo u (sphereS2HemispherePlus v), 0))
        x.1 0 ∧
      ∀ l y v, (S.whitney l).core y = L.sphere.core v → l = k ∧ y = x ∧ v = u := by
  obtain ⟨x_tr, hx_tr_eq, hq_eq, htr_cliff⟩ := pkg.body_transverse k
  obtain ⟨x_p, hx_p_eq, hx_p_uniq⟩ := hpriv
  have hx_eq : x_tr = x_p := by
    have h := hx_p_uniq k x_tr hx_tr_eq
    exact congrArg Prod.snd h
  subst hx_eq
  refine ⟨x_tr, swarmContractionHitPole, ?_, ?_, ?_⟩
  · -- Hit equality `(S.whitney k).core x_tr = L.sphere.core swarmContractionHitPole`:
    rw [hx_tr_eq, hq_eq, L.hit_eq]
  · -- Transversality at `(x_tr, swarmContractionHitPole)`:
    have hW_md : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (S.whitney k)) x_tr.1 :=
      ((S.whitney k).contMDiff_extMap.comp
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffAt
    exact L.hit_transverse_of_clifford hW_md htr_cliff
  · -- Uniqueness across ALL `l : S.κ`, `y : ClosedD2`, `v : SphereS2`!
    intro l y v hEq
    have hv_cov : v ∈ swarmContractionNeck ∪ Set.range (swarmContractionCapParam true) ∪
        Set.range (swarmContractionCapParam false) :=
      swarmContraction_param_cover.symm ▸ Set.mem_univ v
    rcases hv_cov with (hv_neck | ⟨u, rfl⟩) | ⟨u, rfl⟩
    · -- `v ∈ swarmContractionNeck`: must hit inside `body_k ∪ puncture_k`, forcing `l = k`,
      -- `v = swarmContractionHitPole`, and `y = x_tr`!
      have hmem_bp : (S.whitney l).core y ∈
          (pkg.lift k).model.toThickened.thickening ∪ Set.range (pkg.lift k).punctureCap.disc.framing :=
        L.neck_in_body ⟨v, hv_neck, hEq.symm⟩
      have hlk : l = k := by
        by_contra hne
        rcases hmem_bp with hbody | hpunc
        · exact Set.disjoint_left.mp (pkg.body_foreign_whitney_clear k l (Ne.symm hne)) hbody ⟨y, rfl⟩
        · exact Set.disjoint_left.mp (pkg.puncture_avoids_whitney k) hpunc
            (Set.mem_iUnion.mpr ⟨l, y, rfl⟩)
      rcases hlk.symm with rfl
      have hmem_qtr : L.sphere.core v ∈
          (pkg.CC.chart k).chart.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4) := by
        rw [← hEq]
        exact pkg.body_own_whitney_model k ⟨⟨y, rfl⟩, hmem_bp⟩
      have hv_pole : v = swarmContractionHitPole := (L.neck_inter_whitney v hv_neck).mp hmem_qtr
      have hy_q : (S.whitney k).core y = pkg.q k := by
        rw [hEq, hv_pole, L.hit_eq, hq_eq]
      have hy_eq : y = x_tr := congrArg Prod.snd (hx_p_uniq k y hy_q)
      exact ⟨rfl, hy_eq, hv_pole⟩
    · -- `v = swarmContractionCapParam true u`: impossible since `M_B` avoids all `W_l.core`!
      rw [L.cap_agrees true u] at hEq
      exact False.elim (hMB_disj_W true u l y hEq)
    · -- `v = swarmContractionCapParam false u`: impossible since `M_B` avoids all `W_l.core`!
      rw [L.cap_agrees false u] at hEq
      exact False.elim (hMB_disj_W false u l y hEq)

end DualDiscSlidingAndContractionUniqueHit


/-! ## Section 3: Part 2B — Segment Homotopy Algebra, Parallel-Sheet / Contraction-Neck Homotopies & Direct `SwarmWhitney09A` Plug-Ins -/

section ParallelSheetAndContractionHomotopy

/-- Endpoint `0 ∈ [0, 1]`. -/
abbrev swarmUnitI0 : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩

/-- Endpoint `1 ∈ [0, 1]`. -/
abbrev swarmUnitI1 : Set.Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩

/-- Smooth/continuous clamp of any real number into `[0, 1]`. -/
def swarmClampIcc (t : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨max 0 (min 1 t), le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩

lemma continuous_swarmClampIcc : Continuous swarmClampIcc :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

lemma swarmClampIcc_eq_of_mem {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (swarmClampIcc t).1 = t := by
  dsimp only [swarmClampIcc]
  rw [min_eq_right ht1, max_eq_right ht0]

/-- Continuous path `t ↦ closedD2Seg x₁ x₂ t` on `[0, 1]`. -/
def closedD2SegPath (x₁ x₂ : ClosedD2) : C(Set.Icc (0 : ℝ) 1, ClosedD2) where
  toFun t := closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)

lemma closedD2SegPath_zero (x₁ x₂ : ClosedD2) :
    closedD2SegPath x₁ x₂ swarmUnitI0 = x₁ := Subtype.ext (by simp [closedD2SegPath, closedD2Seg])

lemma closedD2SegPath_one (x₁ x₂ : ClosedD2) :
    closedD2SegPath x₁ x₂ swarmUnitI1 = x₂ := Subtype.ext (by simp [closedD2SegPath, closedD2Seg])

/-- Standard path concatenation `α ++ β` on `Set.Icc (0 : ℝ) 1` when `α 1 = β 0`. -/
def swarmPathConcat {X : Type*} [TopologicalSpace X]
    (α β : C(Set.Icc (0 : ℝ) 1, X)) (h : α swarmUnitI1 = β swarmUnitI0) :
    C(Set.Icc (0 : ℝ) 1, X) where
  toFun t := if t.1 ≤ (1 / 2 : ℝ) then α (swarmClampIcc (2 * t.1)) else β (swarmClampIcc (2 * t.1 - 1))
  continuous_toFun := by
    refine Continuous.if_le
      (α.continuous.comp (continuous_swarmClampIcc.comp (continuous_const.mul continuous_subtype_val)))
      (β.continuous.comp (continuous_swarmClampIcc.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)))
      continuous_subtype_val continuous_const ?_
    intro t ht
    have h1 : swarmClampIcc (2 * t.1) = swarmUnitI1 := Subtype.ext (by rw [ht]; norm_num [swarmClampIcc])
    have h2 : swarmClampIcc (2 * t.1 - 1) = swarmUnitI0 := Subtype.ext (by rw [ht]; norm_num [swarmClampIcc])
    rw [h1, h2, h]

lemma swarmPathConcat_zero {X : Type*} [TopologicalSpace X]
    (α β : C(Set.Icc (0 : ℝ) 1, X)) (h : α swarmUnitI1 = β swarmUnitI0) :
    swarmPathConcat α β h swarmUnitI0 = α swarmUnitI0 := by
  change (if (0 : ℝ) ≤ 1 / 2 then α (swarmClampIcc (2 * 0)) else _) = _
  have hle : (0 : ℝ) ≤ 1 / 2 := by norm_num
  simp only [hle, ↓reduceIte]
  congr 1; exact Subtype.ext (by norm_num [swarmClampIcc])

lemma swarmPathConcat_one {X : Type*} [TopologicalSpace X]
    (α β : C(Set.Icc (0 : ℝ) 1, X)) (h : α swarmUnitI1 = β swarmUnitI0) :
    swarmPathConcat α β h swarmUnitI1 = β swarmUnitI1 := by
  change (if (1 : ℝ) ≤ 1 / 2 then _ else β (swarmClampIcc (2 * 1 - 1))) = _
  have hlt : ¬((1 : ℝ) ≤ 1 / 2) := by norm_num
  simp only [hlt, ↓reduceIte]
  congr 1; exact Subtype.ext (by norm_num [swarmClampIcc])

lemma swarmPathConcat_range_subset {X : Type*} [TopologicalSpace X]
    (α β : C(Set.Icc (0 : ℝ) 1, X)) (h : α swarmUnitI1 = β swarmUnitI0) :
    Set.range (swarmPathConcat α β h) ⊆ Set.range α ∪ Set.range β := by
  rintro _ ⟨t, rfl⟩
  dsimp only [swarmPathConcat, ContinuousMap.coe_mk]
  split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

lemma swarmPathConcat_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : C(X, Y)) (α β : C(Set.Icc (0 : ℝ) 1, X)) (h : α swarmUnitI1 = β swarmUnitI0) :
    F.comp (swarmPathConcat α β h) =
      swarmPathConcat (F.comp α) (F.comp β) (congrArg F h) := by
  ext t; dsimp only [ContinuousMap.comp_apply, swarmPathConcat, ContinuousMap.coe_mk]
  split_ifs <;> rfl

/-- **Endpoint-Preserving Segment Homotopy** `H : [0, 1] × [0, 1] → X` from path `γ₀` (`s = 0`)
to path `γ₁` (`s = 1`), fixing both endpoints `t = 0` and `t = 1`.
Matches the exact boundary signature required by `SwarmWhitney09A`'s
`swarmW09_distinctPairFill_of_disjoint_split` and `swarmW09_selfPairFill_of_disjoint_split`! -/
structure SwarmW09BSegHomotopy (X : Type*) [TopologicalSpace X]
    (γ₀ γ₁ : C(Set.Icc (0 : ℝ) 1, X)) where
  toContinuousMap : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, X)
  top_eq : ∀ t : Set.Icc (0 : ℝ) 1, toContinuousMap (swarmUnitI0, t) = γ₀ t
  bot_eq : ∀ t : Set.Icc (0 : ℝ) 1, toContinuousMap (swarmUnitI1, t) = γ₁ t
  left_eq : ∀ s : Set.Icc (0 : ℝ) 1, toContinuousMap (s, swarmUnitI0) = γ₀ swarmUnitI0
  right_eq : ∀ s : Set.Icc (0 : ℝ) 1, toContinuousMap (s, swarmUnitI1) = γ₀ swarmUnitI1

namespace SwarmW09BSegHomotopy

lemma end_eq_zero {X : Type*} [TopologicalSpace X] {γ₀ γ₁ : C(Set.Icc (0 : ℝ) 1, X)}
    (H : SwarmW09BSegHomotopy X γ₀ γ₁) : γ₁ swarmUnitI0 = γ₀ swarmUnitI0 := by
  rw [← H.bot_eq swarmUnitI0, H.left_eq swarmUnitI1]

lemma end_eq_one {X : Type*} [TopologicalSpace X] {γ₀ γ₁ : C(Set.Icc (0 : ℝ) 1, X)}
    (H : SwarmW09BSegHomotopy X γ₀ γ₁) : γ₁ swarmUnitI1 = γ₀ swarmUnitI1 := by
  rw [← H.bot_eq swarmUnitI1, H.right_eq swarmUnitI1]

/-- Reflexive (constant-in-`s`) homotopy `γ ≃ γ`. -/
def refl {X : Type*} [TopologicalSpace X] (γ : C(Set.Icc (0 : ℝ) 1, X)) :
    SwarmW09BSegHomotopy X γ γ where
  toContinuousMap := ⟨fun p => γ p.2, γ.continuous.comp continuous_snd⟩
  top_eq _ := rfl
  bot_eq _ := rfl
  left_eq _ := rfl
  right_eq _ := rfl

lemma refl_range {X : Type*} [TopologicalSpace X] (γ : C(Set.Icc (0 : ℝ) 1, X)) :
    Set.range (refl γ).toContinuousMap ⊆ Set.range γ := by
  rintro _ ⟨p, rfl⟩; exact ⟨p.2, rfl⟩

/-- Time-reversal `γ₁ ≃ γ₀` of a homotopy `γ₀ ≃ γ₁`. -/
def symm {X : Type*} [TopologicalSpace X] {γ₀ γ₁ : C(Set.Icc (0 : ℝ) 1, X)}
    (H : SwarmW09BSegHomotopy X γ₀ γ₁) : SwarmW09BSegHomotopy X γ₁ γ₀ where
  toContinuousMap :=
    ⟨fun p => H.toContinuousMap (⟨1 - p.1.1, sub_nonneg.mpr p.1.2.2, by linarith [p.1.2.1]⟩, p.2),
      H.toContinuousMap.continuous.comp
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk continuous_snd)⟩
  top_eq t := by
    have h1 : (⟨1 - (0 : ℝ), sub_nonneg.mpr zero_le_one, by norm_num⟩ : Set.Icc (0 : ℝ) 1) = swarmUnitI1 :=
      Subtype.ext (by norm_num)
    change H.toContinuousMap (_, t) = _; rw [h1, H.bot_eq]
  bot_eq t := by
    have h0 : (⟨1 - (1 : ℝ), sub_nonneg.mpr le_rfl, by norm_num⟩ : Set.Icc (0 : ℝ) 1) = swarmUnitI0 :=
      Subtype.ext (by norm_num)
    change H.toContinuousMap (_, t) = _; rw [h0, H.top_eq]
  left_eq s := by
    change H.toContinuousMap (_, swarmUnitI0) = _; rw [H.left_eq, H.end_eq_zero]
  right_eq s := by
    change H.toContinuousMap (_, swarmUnitI1) = _; rw [H.right_eq, H.end_eq_one]

lemma symm_range {X : Type*} [TopologicalSpace X] {γ₀ γ₁ : C(Set.Icc (0 : ℝ) 1, X)}
    (H : SwarmW09BSegHomotopy X γ₀ γ₁) :
    Set.range H.symm.toContinuousMap ⊆ Set.range H.toContinuousMap := by
  rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩

/-- Vertical concatenation `γ₀ ≃ γ₁ ≃ γ₂`. -/
def trans {X : Type*} [TopologicalSpace X] {γ₀ γ₁ γ₂ : C(Set.Icc (0 : ℝ) 1, X)}
    (H₁ : SwarmW09BSegHomotopy X γ₀ γ₁) (H₂ : SwarmW09BSegHomotopy X γ₁ γ₂) :
    SwarmW09BSegHomotopy X γ₀ γ₂ where
  toContinuousMap :=
    ⟨fun p => if p.1.1 ≤ (1 / 2 : ℝ) then
        H₁.toContinuousMap (swarmClampIcc (2 * p.1.1), p.2)
      else
        H₂.toContinuousMap (swarmClampIcc (2 * p.1.1 - 1), p.2),
      Continuous.if_le
        (H₁.toContinuousMap.continuous.comp
          ((continuous_swarmClampIcc.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).prodMk
            continuous_snd))
        (H₂.toContinuousMap.continuous.comp
          ((continuous_swarmClampIcc.comp
            ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).prodMk
            continuous_snd))
        (continuous_subtype_val.comp continuous_fst) continuous_const fun p hp => by
          have h1 : swarmClampIcc (2 * p.1.1) = swarmUnitI1 := Subtype.ext (by rw [hp]; norm_num [swarmClampIcc])
          have h2 : swarmClampIcc (2 * p.1.1 - 1) = swarmUnitI0 := Subtype.ext (by rw [hp]; norm_num [swarmClampIcc])
          rw [h1, h2, H₁.bot_eq, H₂.top_eq]⟩
  top_eq t := by
    change (if (0 : ℝ) ≤ 1 / 2 then H₁.toContinuousMap (swarmClampIcc (2 * 0), t) else _) = _
    have hle : (0 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [hle, ↓reduceIte]
    have h0 : swarmClampIcc (2 * (0 : ℝ)) = swarmUnitI0 := Subtype.ext (by norm_num [swarmClampIcc])
    rw [h0, H₁.top_eq]
  bot_eq t := by
    change (if (1 : ℝ) ≤ 1 / 2 then _ else H₂.toContinuousMap (swarmClampIcc (2 * 1 - 1), t)) = _
    have hlt : ¬((1 : ℝ) ≤ 1 / 2) := by norm_num
    simp only [hlt, ↓reduceIte]
    have h1 : swarmClampIcc (2 * (1 : ℝ) - 1) = swarmUnitI1 := Subtype.ext (by norm_num [swarmClampIcc])
    rw [h1, H₂.bot_eq]
  left_eq s := by
    dsimp only [ContinuousMap.coe_mk]
    split_ifs
    · exact H₁.left_eq _
    · rw [H₂.left_eq, H₁.end_eq_zero]
  right_eq s := by
    dsimp only [ContinuousMap.coe_mk]
    split_ifs
    · exact H₁.right_eq _
    · rw [H₂.right_eq, H₁.end_eq_one]

lemma trans_range {X : Type*} [TopologicalSpace X] {γ₀ γ₁ γ₂ : C(Set.Icc (0 : ℝ) 1, X)}
    (H₁ : SwarmW09BSegHomotopy X γ₀ γ₁) (H₂ : SwarmW09BSegHomotopy X γ₁ γ₂) :
    Set.range (H₁.trans H₂).toContinuousMap ⊆
      Set.range H₁.toContinuousMap ∪ Set.range H₂.toContinuousMap := by
  rintro _ ⟨p, rfl⟩
  dsimp only [trans, ContinuousMap.coe_mk]
  split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

/-- Functorial postcomposition `F ∘ H` along any continuous map `F : C(X, Y)`. -/
def map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {γ₀ γ₁ : C(Set.Icc (0 : ℝ) 1, X)} (F : C(X, Y))
    (H : SwarmW09BSegHomotopy X γ₀ γ₁) :
    SwarmW09BSegHomotopy Y (F.comp γ₀) (F.comp γ₁) where
  toContinuousMap := F.comp H.toContinuousMap
  top_eq t := congrArg F (H.top_eq t)
  bot_eq t := congrArg F (H.bot_eq t)
  left_eq s := congrArg F (H.left_eq s)
  right_eq s := congrArg F (H.right_eq s)

lemma map_range {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {γ₀ γ₁ : C(Set.Icc (0 : ℝ) 1, X)} (F : C(X, Y))
    (H : SwarmW09BSegHomotopy X γ₀ γ₁) :
    Set.range (H.map F).toContinuousMap = F '' Set.range H.toContinuousMap := by
  ext y; simp [map]

/-- Horizontal concatenation `(α₀ ++ β₀) ≃ (α₁ ++ β₁)` from `H₁ : α₀ ≃ α₁` and `H₂ : β₀ ≃ β₁`. -/
def hConcat {X : Type*} [TopologicalSpace X]
    {α₀ α₁ β₀ β₁ : C(Set.Icc (0 : ℝ) 1, X)}
    (H₁ : SwarmW09BSegHomotopy X α₀ α₁) (H₂ : SwarmW09BSegHomotopy X β₀ β₁)
    (h₀ : α₀ swarmUnitI1 = β₀ swarmUnitI0) :
    SwarmW09BSegHomotopy X (swarmPathConcat α₀ β₀ h₀)
      (swarmPathConcat α₁ β₁ (by rw [H₁.end_eq_one, H₂.end_eq_zero, h₀])) where
  toContinuousMap :=
    ⟨fun p => if p.2.1 ≤ (1 / 2 : ℝ) then
        H₁.toContinuousMap (p.1, swarmClampIcc (2 * p.2.1))
      else
        H₂.toContinuousMap (p.1, swarmClampIcc (2 * p.2.1 - 1)),
      Continuous.if_le
        (H₁.toContinuousMap.continuous.comp
          (continuous_fst.prodMk
            (continuous_swarmClampIcc.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))))
        (H₂.toContinuousMap.continuous.comp
          (continuous_fst.prodMk
            (continuous_swarmClampIcc.comp
              ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const))))
        (continuous_subtype_val.comp continuous_snd) continuous_const fun p hp => by
          have h1 : swarmClampIcc (2 * p.2.1) = swarmUnitI1 := Subtype.ext (by rw [hp]; norm_num [swarmClampIcc])
          have h2 : swarmClampIcc (2 * p.2.1 - 1) = swarmUnitI0 := Subtype.ext (by rw [hp]; norm_num [swarmClampIcc])
          rw [h1, h2, H₁.right_eq, H₂.left_eq, h₀]⟩
  top_eq t := by
    dsimp only [swarmPathConcat, ContinuousMap.coe_mk]
    split_ifs <;> [exact H₁.top_eq _; exact H₂.top_eq _]
  bot_eq t := by
    dsimp only [swarmPathConcat, ContinuousMap.coe_mk]
    split_ifs <;> [exact H₁.bot_eq _; exact H₂.bot_eq _]
  left_eq s := by
    change (if (0 : ℝ) ≤ 1 / 2 then H₁.toContinuousMap (s, swarmClampIcc (2 * 0)) else _) = _
    have hle : (0 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [hle, ↓reduceIte]
    have h0 : swarmClampIcc (2 * (0 : ℝ)) = swarmUnitI0 := Subtype.ext (by norm_num [swarmClampIcc])
    rw [h0, H₁.left_eq, swarmPathConcat_zero]
  right_eq s := by
    change (if (1 : ℝ) ≤ 1 / 2 then _ else H₂.toContinuousMap (s, swarmClampIcc (2 * 1 - 1))) = _
    have hlt : ¬((1 : ℝ) ≤ 1 / 2) := by norm_num
    simp only [hlt, ↓reduceIte]
    have h1 : swarmClampIcc (2 * (1 : ℝ) - 1) = swarmUnitI1 := Subtype.ext (by norm_num [swarmClampIcc])
    rw [h1, H₂.right_eq, swarmPathConcat_one]

lemma hConcat_range {X : Type*} [TopologicalSpace X]
    {α₀ α₁ β₀ β₁ : C(Set.Icc (0 : ℝ) 1, X)}
    (H₁ : SwarmW09BSegHomotopy X α₀ α₁) (H₂ : SwarmW09BSegHomotopy X β₀ β₁)
    (h₀ : α₀ swarmUnitI1 = β₀ swarmUnitI0) :
    Set.range (hConcat H₁ H₂ h₀).toContinuousMap ⊆
      Set.range H₁.toContinuousMap ∪ Set.range H₂.toContinuousMap := by
  rintro _ ⟨p, rfl⟩
  dsimp only [hConcat, ContinuousMap.coe_mk]
  split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

/-- Replace the middle leg of a 3-part concatenation `α ++ (β₀ ++ γ)` by `α ++ (β₁ ++ γ)` using a
homotopy `H_mid : β₀ ≃ β₁`! -/
def replaceMiddle {X : Type*} [TopologicalSpace X]
    (α : C(Set.Icc (0 : ℝ) 1, X))
    {β₀ β₁ : C(Set.Icc (0 : ℝ) 1, X)} (H_mid : SwarmW09BSegHomotopy X β₀ β₁)
    (γ : C(Set.Icc (0 : ℝ) 1, X))
    (h₁ : α swarmUnitI1 = β₀ swarmUnitI0) (h₂ : β₀ swarmUnitI1 = γ swarmUnitI0) :
    SwarmW09BSegHomotopy X
      (swarmPathConcat α (swarmPathConcat β₀ γ h₂) (by rw [swarmPathConcat_zero]; exact h₁))
      (swarmPathConcat α (swarmPathConcat β₁ γ (by rw [H_mid.end_eq_one]; exact h₂))
        (by rw [swarmPathConcat_zero, H_mid.end_eq_zero]; exact h₁)) :=
  hConcat (refl α) (hConcat H_mid (refl γ) h₂) (by rw [swarmPathConcat_zero]; exact h₁)

lemma replaceMiddle_range {X : Type*} [TopologicalSpace X]
    (α : C(Set.Icc (0 : ℝ) 1, X))
    {β₀ β₁ : C(Set.Icc (0 : ℝ) 1, X)} (H_mid : SwarmW09BSegHomotopy X β₀ β₁)
    (γ : C(Set.Icc (0 : ℝ) 1, X))
    (h₁ : α swarmUnitI1 = β₀ swarmUnitI0) (h₂ : β₀ swarmUnitI1 = γ swarmUnitI0) :
    Set.range (replaceMiddle α H_mid γ h₁ h₂).toContinuousMap ⊆
      Set.range α ∪ Set.range H_mid.toContinuousMap ∪ Set.range γ := by
  refine (hConcat_range _ _ _).trans ?_
  rintro x (hx | hx)
  · exact Or.inl (Or.inl (refl_range α hx))
  · rcases hConcat_range H_mid (refl γ) h₂ hx with hm | hr
    · exact Or.inl (Or.inr hm)
    · exact Or.inr (refl_range γ hr)

/-- Straight-line convex homotopy inside `ClosedD2` between ANY two paths with identical endpoints! -/
def ofClosedD2 (γ₀ γ₁ : C(Set.Icc (0 : ℝ) 1, ClosedD2))
    (h0 : γ₀ swarmUnitI0 = γ₁ swarmUnitI0) (h1 : γ₀ swarmUnitI1 = γ₁ swarmUnitI1) :
    SwarmW09BSegHomotopy ClosedD2 γ₀ γ₁ where
  toContinuousMap :=
    ⟨fun p => closedD2Seg (γ₀ p.2) (γ₁ p.2) p.1.1 p.1.2.1 p.1.2.2, by
      refine Continuous.subtype_mk ?_ _
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp (γ₀.continuous.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp (γ₁.continuous.comp continuous_snd)))⟩
  top_eq t := Subtype.ext (by simp [closedD2Seg])
  bot_eq t := Subtype.ext (by simp [closedD2Seg])
  left_eq s := Subtype.ext (by
    change (1 - s.1) • (γ₀ swarmUnitI0 : Euc 2) + s.1 • (γ₁ swarmUnitI0 : Euc 2) = (γ₀ swarmUnitI0 : Euc 2)
    rw [← h0, ← add_smul, sub_add_cancel, one_smul])
  right_eq s := Subtype.ext (by
    change (1 - s.1) • (γ₀ swarmUnitI1 : Euc 2) + s.1 • (γ₁ swarmUnitI1 : Euc 2) = (γ₀ swarmUnitI1 : Euc 2)
    rw [← h1, ← add_smul, sub_add_cancel, one_smul])

/-- Straight-line convex homotopy inside `StandardHandle = ClosedD2 × ClosedD2`! -/
def ofStandardHandle (γ₀ γ₁ : C(Set.Icc (0 : ℝ) 1, StandardHandle))
    (h0 : γ₀ swarmUnitI0 = γ₁ swarmUnitI0) (h1 : γ₀ swarmUnitI1 = γ₁ swarmUnitI1) :
    SwarmW09BSegHomotopy StandardHandle γ₀ γ₁ where
  toContinuousMap :=
    ⟨fun p => (closedD2Seg (γ₀ p.2).1 (γ₁ p.2).1 p.1.1 p.1.2.1 p.1.2.2,
               closedD2Seg (γ₀ p.2).2 (γ₁ p.2).2 p.1.1 p.1.2.1 p.1.2.2), by
      refine (Continuous.subtype_mk ?_ _).prodMk (Continuous.subtype_mk ?_ _)
      · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp (continuous_fst.comp (γ₀.continuous.comp continuous_snd)))).add
          ((continuous_subtype_val.comp continuous_fst).smul
            (continuous_subtype_val.comp (continuous_fst.comp (γ₁.continuous.comp continuous_snd))))
      · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp (continuous_snd.comp (γ₀.continuous.comp continuous_snd)))).add
          ((continuous_subtype_val.comp continuous_fst).smul
            (continuous_subtype_val.comp (continuous_snd.comp (γ₁.continuous.comp continuous_snd))))⟩
  top_eq t := Prod.ext (Subtype.ext (by simp [closedD2Seg])) (Subtype.ext (by simp [closedD2Seg]))
  bot_eq t := Prod.ext (Subtype.ext (by simp [closedD2Seg])) (Subtype.ext (by simp [closedD2Seg]))
  left_eq s := Prod.ext
    (Subtype.ext (by
      have h0' : (γ₁ swarmUnitI0).1 = (γ₀ swarmUnitI0).1 := congrArg Prod.fst h0.symm
      change (1 - s.1) • ((γ₀ swarmUnitI0).1 : Euc 2) + s.1 • ((γ₁ swarmUnitI0).1 : Euc 2) = _
      rw [h0', ← add_smul, sub_add_cancel, one_smul]))
    (Subtype.ext (by
      have h0' : (γ₁ swarmUnitI0).2 = (γ₀ swarmUnitI0).2 := congrArg Prod.snd h0.symm
      change (1 - s.1) • ((γ₀ swarmUnitI0).2 : Euc 2) + s.1 • ((γ₁ swarmUnitI0).2 : Euc 2) = _
      rw [h0', ← add_smul, sub_add_cancel, one_smul]))
  right_eq s := Prod.ext
    (Subtype.ext (by
      have h1' : (γ₁ swarmUnitI1).1 = (γ₀ swarmUnitI1).1 := congrArg Prod.fst h1.symm
      change (1 - s.1) • ((γ₀ swarmUnitI1).1 : Euc 2) + s.1 • ((γ₁ swarmUnitI1).1 : Euc 2) = _
      rw [h1', ← add_smul, sub_add_cancel, one_smul]))
    (Subtype.ext (by
      have h1' : (γ₁ swarmUnitI1).2 = (γ₀ swarmUnitI1).2 := congrArg Prod.snd h1.symm
      change (1 - s.1) • ((γ₀ swarmUnitI1).2 : Euc 2) + s.1 • ((γ₁ swarmUnitI1).2 : Euc 2) = _
      rw [h1', ← add_smul, sub_add_cancel, one_smul]))

/-- Straight-line stereographic homotopy inside the punctured 2-sphere `SphereS2 \ {p₀}`!
Any two paths `γ₀, γ₁ : [0, 1] → SphereS2` avoiding a single pole `p₀` with matching endpoints are
explicitly homotopic inside `SphereS2 \ {p₀}` via `swarmW09B_sphereChart p₀`! -/
def ofPuncturedSphere (p₀ : SphereS2) (γ₀ γ₁ : C(Set.Icc (0 : ℝ) 1, SphereS2))
    (hγ₀_ne : ∀ t, γ₀ t ≠ p₀) (hγ₁_ne : ∀ t, γ₁ t ≠ p₀)
    (h0 : γ₀ swarmUnitI0 = γ₁ swarmUnitI0) (h1 : γ₀ swarmUnitI1 = γ₁ swarmUnitI1) :
    SwarmW09BSegHomotopy SphereS2 γ₀ γ₁ := by
  have hinv_cont : ∀ (γ : C(Set.Icc (0 : ℝ) 1, SphereS2)), (∀ t, γ t ≠ p₀) →
      Continuous (fun t => swarmW09B_sphereChartInv p₀ (γ t)) := fun γ hne => by
    rw [continuous_iff_continuousAt]
    intro t
    have hden_ne : 1 + (sphereReflectTo (swarmW09B_sphereAntipode p₀) (γ t).1) 2 ≠ 0 := by
      let q : SphereS2 := ⟨sphereReflectTo (swarmW09B_sphereAntipode p₀) (γ t).1,
        sphereReflectTo_mem_sphere _ (γ t).2⟩
      intro h0_den
      have hq2 : q.1 2 = -1 := by linarith
      have hsq := sphereS2_norm_sq_coords q
      have hq0 : q.1 0 = 0 := by nlinarith [sq_nonneg (q.1 1)]
      have hq1 : q.1 1 = 0 := by nlinarith [sq_nonneg (q.1 0)]
      have hq_eq : q.1 = -northPoleS2.1 := by ext i; fin_cases i <;> simp [northPoleS2, hq0, hq1, hq2]
      have h1 := congrArg (sphereReflectTo (swarmW09B_sphereAntipode p₀)) hq_eq
      dsimp only [q] at h1
      rw [swarmW09B_sphereReflectTo_involutive, swarmW09B_sphereReflectTo_neg,
        sphereReflectTo_northPole] at h1
      exact hne t (Subtype.ext (by simpa [swarmW09B_sphereAntipode] using h1))
    have hrefl : Continuous (fun s : Set.Icc (0 : ℝ) 1 =>
        sphereReflectTo (swarmW09B_sphereAntipode p₀) (γ s).1) :=
      (continuous_sphereReflectTo _).comp (continuous_subtype_val.comp γ.continuous)
    refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.continuousAt).comp (continuousAt_pi.mpr fun i => ?_)
    fin_cases i
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hrefl).continuousAt.div
        (continuousAt_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hrefl).continuousAt) hden_ne
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp hrefl).continuousAt.div
        (continuousAt_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hrefl).continuousAt) hden_ne
  refine {
    toContinuousMap :=
      ⟨fun p => swarmW09B_sphereChart p₀
          ((1 - p.1.1) • swarmW09B_sphereChartInv p₀ (γ₀ p.2) +
            p.1.1 • swarmW09B_sphereChartInv p₀ (γ₁ p.2)),
        (swarmW09B_sphereChart_continuous p₀).comp
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            ((hinv_cont γ₀ hγ₀_ne).comp continuous_snd)).add
            ((continuous_subtype_val.comp continuous_fst).smul
              ((hinv_cont γ₁ hγ₁_ne).comp continuous_snd)))⟩
    top_eq := fun t => by
      change swarmW09B_sphereChart p₀ ((1 - (0 : ℝ)) • _ + (0 : ℝ) • _) = _
      simp only [sub_zero, one_smul, zero_smul, add_zero]
      exact swarmW09B_sphereChart_inv_right p₀ (hγ₀_ne t)
    bot_eq := fun t => by
      change swarmW09B_sphereChart p₀ ((1 - (1 : ℝ)) • _ + (1 : ℝ) • _) = _
      simp only [sub_self, zero_smul, one_smul, zero_add]
      exact swarmW09B_sphereChart_inv_right p₀ (hγ₁_ne t)
    left_eq := fun s => by
      dsimp only [ContinuousMap.coe_mk]
      rw [← h0, ← add_smul, sub_add_cancel, one_smul]
      exact swarmW09B_sphereChart_inv_right p₀ (hγ₀_ne swarmUnitI0)
    right_eq := fun s => by
      dsimp only [ContinuousMap.coe_mk]
      rw [← h1, ← add_smul, sub_add_cancel, one_smul]
      exact swarmW09B_sphereChart_inv_right p₀ (hγ₀_ne swarmUnitI1) }

lemma ofPuncturedSphere_avoids (p₀ : SphereS2) (γ₀ γ₁ : C(Set.Icc (0 : ℝ) 1, SphereS2))
    (hγ₀_ne : ∀ t, γ₀ t ≠ p₀) (hγ₁_ne : ∀ t, γ₁ t ≠ p₀)
    (h0 : γ₀ swarmUnitI0 = γ₁ swarmUnitI0) (h1 : γ₀ swarmUnitI1 = γ₁ swarmUnitI1) :
    ∀ p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
      (ofPuncturedSphere p₀ γ₀ γ₁ hγ₀_ne hγ₁_ne h0 h1).toContinuousMap p ≠ p₀ := fun _ =>
  swarmW09B_sphereChart_ne_pole p₀ _

/-- Product homotopy inside `SphereS2 × ClosedD2` avoiding `{p₀} × ClosedD2`! -/
def ofPuncturedSphereProd (p₀ : SphereS2)
    (u₀ u₁ : C(Set.Icc (0 : ℝ) 1, SphereS2)) (v₀ v₁ : C(Set.Icc (0 : ℝ) 1, ClosedD2))
    (hu₀_ne : ∀ t, u₀ t ≠ p₀) (hu₁_ne : ∀ t, u₁ t ≠ p₀)
    (hu0 : u₀ swarmUnitI0 = u₁ swarmUnitI0) (hu1 : u₀ swarmUnitI1 = u₁ swarmUnitI1)
    (hv0 : v₀ swarmUnitI0 = v₁ swarmUnitI0) (hv1 : v₀ swarmUnitI1 = v₁ swarmUnitI1) :
    SwarmW09BSegHomotopy (SphereS2 × ClosedD2)
      (u₀.prodMk v₀) (u₁.prodMk v₁) :=
  let Hu := ofPuncturedSphere p₀ u₀ u₁ hu₀_ne hu₁_ne hu0 hu1
  let Hv := ofClosedD2 v₀ v₁ hv0 hv1
  { toContinuousMap := Hu.toContinuousMap.prodMk Hv.toContinuousMap
    top_eq := fun t => Prod.ext (Hu.top_eq t) (Hv.top_eq t)
    bot_eq := fun t => Prod.ext (Hu.bot_eq t) (Hv.bot_eq t)
    left_eq := fun s => Prod.ext (Hu.left_eq s) (Hv.left_eq s)
    right_eq := fun s => Prod.ext (Hu.right_eq s) (Hv.right_eq s) }

lemma ofPuncturedSphereProd_avoids (p₀ : SphereS2)
    (u₀ u₁ : C(Set.Icc (0 : ℝ) 1, SphereS2)) (v₀ v₁ : C(Set.Icc (0 : ℝ) 1, ClosedD2))
    (hu₀_ne : ∀ t, u₀ t ≠ p₀) (hu₁_ne : ∀ t, u₁ t ≠ p₀)
    (hu0 : u₀ swarmUnitI0 = u₁ swarmUnitI0) (hu1 : u₀ swarmUnitI1 = u₁ swarmUnitI1)
    (hv0 : v₀ swarmUnitI0 = v₁ swarmUnitI0) (hv1 : v₀ swarmUnitI1 = v₁ swarmUnitI1) :
    Set.range (ofPuncturedSphereProd p₀ u₀ u₁ v₀ v₁ hu₀_ne hu₁_ne hu0 hu1 hv0 hv1).toContinuousMap ⊆
      {q : SphereS2 × ClosedD2 | q.1 ≠ p₀} := by
  rintro _ ⟨p, rfl⟩
  exact ofPuncturedSphere_avoids p₀ u₀ u₁ hu₀_ne hu₁_ne hu0 hu1 p

/-- Straight-line convex homotopy inside a closed ball `Metric.closedBall (0 : Euc4) R`! -/
def ofClosedBall4 (R : ℝ) (γ₀ γ₁ : C(Set.Icc (0 : ℝ) 1, Euc4))
    (_hγ₀ : ∀ t, ‖γ₀ t‖ ≤ R) (_hγ₁ : ∀ t, ‖γ₁ t‖ ≤ R)
    (h0 : γ₀ swarmUnitI0 = γ₁ swarmUnitI0) (h1 : γ₀ swarmUnitI1 = γ₁ swarmUnitI1) :
    SwarmW09BSegHomotopy Euc4 γ₀ γ₁ where
  toContinuousMap :=
    ⟨fun p => (1 - p.1.1) • γ₀ p.2 + p.1.1 • γ₁ p.2,
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (γ₀.continuous.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul
          (γ₁.continuous.comp continuous_snd))⟩
  top_eq t := by simp
  bot_eq t := by simp
  left_eq s := by
    change (1 - s.1) • γ₀ swarmUnitI0 + s.1 • γ₁ swarmUnitI0 = γ₀ swarmUnitI0
    rw [← h0, ← add_smul, sub_add_cancel, one_smul]
  right_eq s := by
    change (1 - s.1) • γ₀ swarmUnitI1 + s.1 • γ₁ swarmUnitI1 = γ₀ swarmUnitI1
    rw [← h1, ← add_smul, sub_add_cancel, one_smul]

lemma ofClosedBall4_range (R : ℝ) (γ₀ γ₁ : C(Set.Icc (0 : ℝ) 1, Euc4))
    (hγ₀ : ∀ t, ‖γ₀ t‖ ≤ R) (hγ₁ : ∀ t, ‖γ₁ t‖ ≤ R)
    (h0 : γ₀ swarmUnitI0 = γ₁ swarmUnitI0) (h1 : γ₀ swarmUnitI1 = γ₁ swarmUnitI1) :
    Set.range (ofClosedBall4 R γ₀ γ₁ hγ₀ hγ₁ h0 h1).toContinuousMap ⊆ Metric.closedBall (0 : Euc4) R := by
  rintro _ ⟨p, rfl⟩
  rw [mem_closedBall_zero_iff]
  calc ‖(1 - p.1.1) • γ₀ p.2 + p.1.1 • γ₁ p.2‖
      ≤ ‖(1 - p.1.1) • γ₀ p.2‖ + ‖p.1.1 • γ₁ p.2‖ := norm_add_le _ _
    _ = (1 - p.1.1) * ‖γ₀ p.2‖ + p.1.1 * ‖γ₁ p.2‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr p.1.2.2),
          Real.norm_of_nonneg p.1.2.1]
    _ ≤ (1 - p.1.1) * R + p.1.1 * R := by nlinarith [hγ₀ p.2, hγ₁ p.2, p.1.2.1, p.1.2.2]
    _ = R := by ring

/-- Homotopy across any continuous capping disc `C_cap : C(ClosedD2, M)`! -/
def ofDiscCap {M : Type*} [TopologicalSpace M]
    (C_cap : C(ClosedD2, M))
    {γ₀ γ₁ : C(Set.Icc (0 : ℝ) 1, M)}
    (β₀ β₁ : C(Set.Icc (0 : ℝ) 1, ClosedD2))
    (hβ₀ : C_cap.comp β₀ = γ₀) (hβ₁ : C_cap.comp β₁ = γ₁)
    (h0 : β₀ swarmUnitI0 = β₁ swarmUnitI0) (h1 : β₀ swarmUnitI1 = β₁ swarmUnitI1) :
    SwarmW09BSegHomotopy M γ₀ γ₁ where
  toContinuousMap := C_cap.comp (ofClosedD2 β₀ β₁ h0 h1).toContinuousMap
  top_eq t := by
    change C_cap ((ofClosedD2 β₀ β₁ h0 h1).toContinuousMap (swarmUnitI0, t)) = γ₀ t
    rw [(ofClosedD2 β₀ β₁ h0 h1).top_eq t]
    exact congrArg (fun p : C(Set.Icc (0 : ℝ) 1, M) => p t) hβ₀
  bot_eq t := by
    change C_cap ((ofClosedD2 β₀ β₁ h0 h1).toContinuousMap (swarmUnitI1, t)) = γ₁ t
    rw [(ofClosedD2 β₀ β₁ h0 h1).bot_eq t]
    exact congrArg (fun p : C(Set.Icc (0 : ℝ) 1, M) => p t) hβ₁
  left_eq s := by
    change C_cap ((ofClosedD2 β₀ β₁ h0 h1).toContinuousMap (s, swarmUnitI0)) = γ₀ swarmUnitI0
    rw [(ofClosedD2 β₀ β₁ h0 h1).left_eq s]
    exact congrArg (fun p : C(Set.Icc (0 : ℝ) 1, M) => p swarmUnitI0) hβ₀
  right_eq s := by
    change C_cap ((ofClosedD2 β₀ β₁ h0 h1).toContinuousMap (s, swarmUnitI1)) = γ₀ swarmUnitI1
    rw [(ofClosedD2 β₀ β₁ h0 h1).right_eq s]
    exact congrArg (fun p : C(Set.Icc (0 : ℝ) 1, M) => p swarmUnitI1) hβ₀

lemma ofDiscCap_range {M : Type*} [TopologicalSpace M]
    (C_cap : C(ClosedD2, M))
    {γ₀ γ₁ : C(Set.Icc (0 : ℝ) 1, M)}
    (β₀ β₁ : C(Set.Icc (0 : ℝ) 1, ClosedD2))
    (hβ₀ : C_cap.comp β₀ = γ₀) (hβ₁ : C_cap.comp β₁ = γ₁)
    (h0 : β₀ swarmUnitI0 = β₁ swarmUnitI0) (h1 : β₀ swarmUnitI1 = β₁ swarmUnitI1) :
    Set.range (ofDiscCap C_cap β₀ β₁ hβ₀ hβ₁ h0 h1).toContinuousMap ⊆ Set.range C_cap := by
  rintro _ ⟨p, rfl⟩
  exact ⟨_, rfl⟩

end SwarmW09BSegHomotopy

variable {M : Type} [MetricSpace M]

/-- **Builder 1 — Parallel-Sheet Segment Homotopy in a Disc Normal Thickening**:
When both cap segments `f ∘ closedD2SegPath x₁ x₂` and `g ∘ closedD2SegPath y₁ y₂` lift into a
continuous disc framing `D_map : C(StandardHandle, M)` avoiding `Obs` with control diameter `< η`,
produces the exact `H : C(Icc 0 1 × Icc 0 1, M)` expected by `SwarmWhitney09A`! -/
theorem swarmW09B_parallelSheet_segHomotopy_disc
    {r : M → HalfLine} {η : ControlRadius} {Obs : Set M}
    (f g : C(ClosedD2, M)) (x₁ x₂ y₁ y₂ : ClosedD2)
    (D_map : C(StandardHandle, M))
    (α β : C(Set.Icc (0 : ℝ) 1, StandardHandle))
    (hα : ∀ t, D_map (α t) = f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2))
    (hβ : ∀ t, D_map (β t) = g (closedD2Seg y₁ y₂ t.1 t.2.1 t.2.2))
    (h0 : α swarmUnitI0 = β swarmUnitI0) (h1 : α swarmUnitI1 = β swarmUnitI1)
    (hAvoid : Disjoint (Set.range D_map) Obs)
    (hSmall : HasControlDiameter r η (Set.range D_map)) :
    ∃ H : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, M),
      (∀ t : Set.Icc (0 : ℝ) 1, H (swarmUnitI0, t) = f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2)) ∧
      (∀ t : Set.Icc (0 : ℝ) 1, H (swarmUnitI1, t) = g (closedD2Seg y₁ y₂ t.1 t.2.1 t.2.2)) ∧
      (∀ s : Set.Icc (0 : ℝ) 1, H (s, swarmUnitI0) = f x₁) ∧
      (∀ s : Set.Icc (0 : ℝ) 1, H (s, swarmUnitI1) = f x₂) ∧
      Disjoint (Set.range H) Obs ∧
      HasControlDiameter r η (Set.range H) := by
  let H := (SwarmW09BSegHomotopy.ofStandardHandle α β h0 h1).map D_map
  have hsub : Set.range H.toContinuousMap ⊆ Set.range D_map := by
    rw [SwarmW09BSegHomotopy.map_range]; exact Set.image_subset_range _ _
  refine ⟨H.toContinuousMap, fun t => (H.top_eq t).trans (hα t), fun t => (H.bot_eq t).trans (hβ t),
    fun s => (H.left_eq s).trans ((hα swarmUnitI0).trans (congrArg f (closedD2SegPath_zero x₁ x₂))),
    fun s => (H.right_eq s).trans ((hα swarmUnitI1).trans (congrArg f (closedD2SegPath_one x₁ x₂))),
    hAvoid.mono_left hsub, hSmall.mono hsub⟩

/-- **Builder 2 — Parallel-Sheet Segment Homotopy in a Punctured Sphere Normal Thickening**:
When both cap segments lift into a framed sphere `G_map : C(SphereS2 × ClosedD2, M)` strictly
avoiding a puncture pole `p₀` (e.g., a dual sphere `G'_i` punctured at `F'_i ∩ G'_i`, or a pushed-off
contraction sphere punctured at `hitPole`), produces the exact `H : C(Icc 0 1 × Icc 0 1, M)`! -/
theorem swarmW09B_parallelSheet_segHomotopy_puncturedSphere
    {r : M → HalfLine} {η : ControlRadius} {Obs : Set M}
    (f g : C(ClosedD2, M)) (x₁ x₂ y₁ y₂ : ClosedD2)
    (G_map : C(SphereS2 × ClosedD2, M)) (p₀ : SphereS2)
    (u₀ u₁ : C(Set.Icc (0 : ℝ) 1, SphereS2)) (v₀ v₁ : C(Set.Icc (0 : ℝ) 1, ClosedD2))
    (hu₀_ne : ∀ t, u₀ t ≠ p₀) (hu₁_ne : ∀ t, u₁ t ≠ p₀)
    (hα : ∀ t, G_map (u₀ t, v₀ t) = f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2))
    (hβ : ∀ t, G_map (u₁ t, v₁ t) = g (closedD2Seg y₁ y₂ t.1 t.2.1 t.2.2))
    (hu0 : u₀ swarmUnitI0 = u₁ swarmUnitI0) (hu1 : u₀ swarmUnitI1 = u₁ swarmUnitI1)
    (hv0 : v₀ swarmUnitI0 = v₁ swarmUnitI0) (hv1 : v₀ swarmUnitI1 = v₁ swarmUnitI1)
    (hAvoid : Disjoint (G_map '' {q : SphereS2 × ClosedD2 | q.1 ≠ p₀}) Obs)
    (hSmall : HasControlDiameter r η (G_map '' {q : SphereS2 × ClosedD2 | q.1 ≠ p₀})) :
    ∃ H : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, M),
      (∀ t : Set.Icc (0 : ℝ) 1, H (swarmUnitI0, t) = f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2)) ∧
      (∀ t : Set.Icc (0 : ℝ) 1, H (swarmUnitI1, t) = g (closedD2Seg y₁ y₂ t.1 t.2.1 t.2.2)) ∧
      (∀ s : Set.Icc (0 : ℝ) 1, H (s, swarmUnitI0) = f x₁) ∧
      (∀ s : Set.Icc (0 : ℝ) 1, H (s, swarmUnitI1) = f x₂) ∧
      Disjoint (Set.range H) Obs ∧
      HasControlDiameter r η (Set.range H) := by
  let H := (SwarmW09BSegHomotopy.ofPuncturedSphereProd p₀ u₀ u₁ v₀ v₁ hu₀_ne hu₁_ne hu0 hu1 hv0 hv1).map G_map
  have hsub : Set.range H.toContinuousMap ⊆ G_map '' {q : SphereS2 × ClosedD2 | q.1 ≠ p₀} := by
    rw [SwarmW09BSegHomotopy.map_range]
    exact Set.image_mono (SwarmW09BSegHomotopy.ofPuncturedSphereProd_avoids p₀ u₀ u₁ v₀ v₁ hu₀_ne hu₁_ne hu0 hu1 hv0 hv1)
  refine ⟨H.toContinuousMap, fun t => (H.top_eq t).trans (hα t), fun t => (H.bot_eq t).trans (hβ t),
    fun s => (H.left_eq s).trans ((hα swarmUnitI0).trans (congrArg f (closedD2SegPath_zero x₁ x₂))),
    fun s => (H.right_eq s).trans ((hα swarmUnitI1).trans (congrArg f (closedD2SegPath_one x₁ x₂))),
    hAvoid.mono_left hsub, hSmall.mono hsub⟩

/-- **Builder 3 — 3-Step Contraction-Neck + Capping-Disc + Normal-Fiber Segment Homotopy (Engine 2B Flagship)**:
Explicitly constructs `H = H₁.trans (H₂.trans (H₃.trans H_fib))` for an opposite-sign intersection
pair created when a transverse cap `g` pierces BOTH parallel sheets `MB_map (·, w_+)` and
`MB_map (·, w_-)` of a pushed-off contracted sphere `S_push : C(SphereS2, M)`:
1. **`H₁` (`ofPuncturedSphere`)**: Homotopes `f ∘ seg(x₁, x₂)` inside `S_push '' (SphereS2 \ {hitPole})`
   to `[North leg] ++ ([long contraction neck] ++ [South leg])`.
2. **`H₂` (`replaceMiddle` + `ofDiscCap`)**: Fills `[long neck] ∪ [short normal fiber arc]` across a
   capping disc `C_cap : C(ClosedD2, M)` (e.g., pushed-off `meridianA_tubed` in `M \ bodyObstacle_v4`),
   replacing the long contraction neck with the short fiber arc `t ↦ MB_map (a_bdy, closedD2Seg w_+ w_- t)`!
3. **`H₃` (`ofStandardHandle`)**: Contracts `[North leg] ++ ([short arc] ++ [South leg])` inside
   convex `MB_map : C(StandardHandle, M)` directly onto `t ↦ MB_map (a_*, closedD2Seg w_+ w_- t)`!
4. **`H_fib`**: Local fiber homotopy from `t ↦ MB_map (a_*, closedD2Seg w_+ w_- t)` to `g ∘ seg(y₁, y₂)`!

The entire homotopy avoids `Obs` and satisfies `HasControlDiameter r η`! -/
theorem swarmW09B_contractionNeck_segHomotopy
    {r : M → HalfLine} {η : ControlRadius} {Obs : Set M}
    (f g : C(ClosedD2, M)) (x₁ x₂ y₁ y₂ : ClosedD2)
    -- Pushed-off contracted sphere punctured at `hitPole`:
    (S_push : C(SphereS2, M)) (hitPole : SphereS2)
    -- Meridian-B thickening map & parallel offsets `w_+, w_-`:
    (MB_map : C(StandardHandle, M)) (a_star a_bdy w_pos w_neg : ClosedD2)
    -- Lift of `f ∘ seg(x₁, x₂)` into punctured `S_push`:
    (u_f : C(Set.Icc (0 : ℝ) 1, SphereS2)) (hu_f_ne : ∀ t, u_f t ≠ hitPole)
    (hu_f_eq : ∀ t, S_push (u_f t) = f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2))
    -- 3-piece path on punctured `S_push` (`legN ++ (neckLong ++ legS)`):
    (legN neckLong legS : C(Set.Icc (0 : ℝ) 1, SphereS2))
    (hlegN_ne : ∀ t, legN t ≠ hitPole) (hneck_ne : ∀ t, neckLong t ≠ hitPole) (hlegS_ne : ∀ t, legS t ≠ hitPole)
    (hlegN_0 : legN swarmUnitI0 = u_f swarmUnitI0)
    (hlegN_1 : legN swarmUnitI1 = neckLong swarmUnitI0)
    (hlegS_0 : neckLong swarmUnitI1 = legS swarmUnitI0)
    (hlegS_1 : legS swarmUnitI1 = u_f swarmUnitI1)
    -- North and South legs agree with `MB_map` at offsets `w_pos` and `w_neg`:
    (α_N α_S : C(Set.Icc (0 : ℝ) 1, ClosedD2))
    (hαN_0 : α_N swarmUnitI0 = a_star) (hαN_1 : α_N swarmUnitI1 = a_bdy)
    (hαS_0 : α_S swarmUnitI0 = a_bdy) (hαS_1 : α_S swarmUnitI1 = a_star)
    (hlegN_MB : ∀ t, S_push (legN t) = MB_map (α_N t, w_pos))
    (hlegS_MB : ∀ t, S_push (legS t) = MB_map (α_S t, w_neg))
    -- Capping disc `C_cap` homotoping `S_push ∘ neckLong` to `t ↦ MB_map (a_bdy, closedD2Seg w_pos w_neg t)`:
    (C_cap : C(ClosedD2, M))
    (β_long β_short : C(Set.Icc (0 : ℝ) 1, ClosedD2))
    (hβ_0 : β_long swarmUnitI0 = β_short swarmUnitI0)
    (hβ_1 : β_long swarmUnitI1 = β_short swarmUnitI1)
    (hβ_long : ∀ t, C_cap (β_long t) = S_push (neckLong t))
    (hβ_short : ∀ t, C_cap (β_short t) = MB_map (a_bdy, closedD2Seg w_pos w_neg t.1 t.2.1 t.2.2))
    -- Local normal-fiber homotopy to `g ∘ closedD2SegPath y₁ y₂`:
    (H_fib : SwarmW09BSegHomotopy M
      (MB_map.comp ((ContinuousMap.const _ a_star).prodMk (closedD2SegPath w_pos w_neg)))
      (g.comp (closedD2SegPath y₁ y₂)))
    -- Obstacle avoidance & control diameter of the 4 geometric pieces:
    (hAvoid_S : Disjoint (S_push '' {u : SphereS2 | u ≠ hitPole}) Obs)
    (hAvoid_cap : Disjoint (Set.range C_cap) Obs)
    (hAvoid_MB : Disjoint (Set.range MB_map) Obs)
    (hAvoid_fib : Disjoint (Set.range H_fib.toContinuousMap) Obs)
    (hSmall_all : HasControlDiameter r η
      ((S_push '' {u : SphereS2 | u ≠ hitPole}) ∪ Set.range C_cap ∪
        Set.range MB_map ∪ Set.range H_fib.toContinuousMap)) :
    ∃ H : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, M),
      (∀ t : Set.Icc (0 : ℝ) 1, H (swarmUnitI0, t) = f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2)) ∧
      (∀ t : Set.Icc (0 : ℝ) 1, H (swarmUnitI1, t) = g (closedD2Seg y₁ y₂ t.1 t.2.1 t.2.2)) ∧
      (∀ s : Set.Icc (0 : ℝ) 1, H (s, swarmUnitI0) = f x₁) ∧
      (∀ s : Set.Icc (0 : ℝ) 1, H (s, swarmUnitI1) = f x₂) ∧
      Disjoint (Set.range H) Obs ∧
      HasControlDiameter r η (Set.range H) := by
  let γ_f : C(Set.Icc (0 : ℝ) 1, M) := f.comp (closedD2SegPath x₁ x₂)
  let γ_g : C(Set.Icc (0 : ℝ) 1, M) := g.comp (closedD2SegPath y₁ y₂)
  let γ_fib : C(Set.Icc (0 : ℝ) 1, M) :=
    MB_map.comp ((ContinuousMap.const _ a_star).prodMk (closedD2SegPath w_pos w_neg))
  -- Step 1: `H₁` inside punctured `S_push` from `γ_f` to `S_push ∘ (legN ++ (neckLong ++ legS))`:
  let u_3 : C(Set.Icc (0 : ℝ) 1, SphereS2) :=
    swarmPathConcat legN (swarmPathConcat neckLong legS hlegS_0) (by rw [swarmPathConcat_zero]; exact hlegN_1)
  have hu_3_ne : ∀ t, u_3 t ≠ hitPole := fun t => by
    have hmem : u_3 t ∈ Set.range legN ∪ (Set.range neckLong ∪ Set.range legS) := by
      rcases swarmPathConcat_range_subset legN (swarmPathConcat neckLong legS hlegS_0) _ ⟨t, rfl⟩ with h1 | h2
      · exact Or.inl h1
      · rcases h2 with ⟨s, hs⟩
        rw [← hs]
        exact Or.inr (swarmPathConcat_range_subset neckLong legS hlegS_0 ⟨s, rfl⟩)
    rcases hmem with ⟨s, hs⟩ | (⟨s, hs⟩ | ⟨s, hs⟩)
    · rw [← hs]; exact hlegN_ne s
    · rw [← hs]; exact hneck_ne s
    · rw [← hs]; exact hlegS_ne s
  let h1_S : SwarmW09BSegHomotopy SphereS2 u_f u_3 :=
    SwarmW09BSegHomotopy.ofPuncturedSphere hitPole u_f u_3 hu_f_ne hu_3_ne
      (by rw [swarmPathConcat_zero, hlegN_0])
      (by rw [swarmPathConcat_one, swarmPathConcat_one, hlegS_1])
  have hSf_eq : S_push.comp u_f = γ_f := ContinuousMap.ext hu_f_eq
  let H₁_raw := h1_S.map S_push
  -- Step 2: `H₂` replaces `S_push ∘ neckLong` with `t ↦ MB_map (a_bdy, closedD2Seg w_pos w_neg t)` via `C_cap`:
  let legN_M : C(Set.Icc (0 : ℝ) 1, M) := S_push.comp legN
  let neckLong_M : C(Set.Icc (0 : ℝ) 1, M) := S_push.comp neckLong
  let legS_M : C(Set.Icc (0 : ℝ) 1, M) := S_push.comp legS
  let neckShort_H : C(Set.Icc (0 : ℝ) 1, StandardHandle) :=
    (ContinuousMap.const _ a_bdy).prodMk (closedD2SegPath w_pos w_neg)
  let neckShort_M : C(Set.Icc (0 : ℝ) 1, M) := MB_map.comp neckShort_H
  have hβ_long_eq : C_cap.comp β_long = neckLong_M := ContinuousMap.ext hβ_long
  have hβ_short_eq : C_cap.comp β_short = neckShort_M := ContinuousMap.ext hβ_short
  let H_cap : SwarmW09BSegHomotopy M neckLong_M neckShort_M :=
    SwarmW09BSegHomotopy.ofDiscCap C_cap β_long β_short hβ_long_eq hβ_short_eq hβ_0 hβ_1
  let H₂ : SwarmW09BSegHomotopy M
      (swarmPathConcat legN_M (swarmPathConcat neckLong_M legS_M (congrArg S_push hlegS_0))
        (by rw [swarmPathConcat_zero]; exact congrArg S_push hlegN_1))
      (swarmPathConcat legN_M (swarmPathConcat neckShort_M legS_M
          (by rw [H_cap.end_eq_one]; exact congrArg S_push hlegS_0))
        (by rw [swarmPathConcat_zero, H_cap.end_eq_zero]; exact congrArg S_push hlegN_1)) :=
    SwarmW09BSegHomotopy.replaceMiddle legN_M H_cap legS_M (congrArg S_push hlegN_1) (congrArg S_push hlegS_0)
  have hS3_eq : S_push.comp u_3 =
      swarmPathConcat legN_M (swarmPathConcat neckLong_M legS_M (congrArg S_push hlegS_0))
        (by rw [swarmPathConcat_zero]; exact congrArg S_push hlegN_1) := by
    ext t
    change S_push (u_3 t) = _
    dsimp only [u_3, legN_M, neckLong_M, legS_M, swarmPathConcat, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    split_ifs <;> rfl
  -- Step 3: `H₃` contracts `legN_H ++ (neckShort_H ++ legS_H)` to `fib_H` inside `StandardHandle`, mapped by `MB_map`!
  let legN_H : C(Set.Icc (0 : ℝ) 1, StandardHandle) := α_N.prodMk (ContinuousMap.const _ w_pos)
  let legS_H : C(Set.Icc (0 : ℝ) 1, StandardHandle) := α_S.prodMk (ContinuousMap.const _ w_neg)
  have hHN_1 : legN_H swarmUnitI1 = neckShort_H swarmUnitI0 :=
    Prod.ext hαN_1 (closedD2SegPath_zero w_pos w_neg).symm
  have hHS_0 : neckShort_H swarmUnitI1 = legS_H swarmUnitI0 :=
    Prod.ext hαS_0.symm (closedD2SegPath_one w_pos w_neg)
  let path3_H : C(Set.Icc (0 : ℝ) 1, StandardHandle) :=
    swarmPathConcat legN_H (swarmPathConcat neckShort_H legS_H hHS_0) (by rw [swarmPathConcat_zero]; exact hHN_1)
  let fib_H : C(Set.Icc (0 : ℝ) 1, StandardHandle) :=
    (ContinuousMap.const _ a_star).prodMk (closedD2SegPath w_pos w_neg)
  let H₃ : SwarmW09BSegHomotopy M (MB_map.comp path3_H) γ_fib :=
    (SwarmW09BSegHomotopy.ofStandardHandle path3_H fib_H
      (by rw [swarmPathConcat_zero]; exact Prod.ext hαN_0 (closedD2SegPath_zero w_pos w_neg).symm)
      (by rw [swarmPathConcat_one, swarmPathConcat_one]; exact Prod.ext hαS_1 (closedD2SegPath_one w_pos w_neg).symm)).map MB_map
  have hMB3_eq : MB_map.comp path3_H =
      swarmPathConcat legN_M (swarmPathConcat neckShort_M legS_M
          (by rw [H_cap.end_eq_one]; exact congrArg S_push hlegS_0))
        (by rw [swarmPathConcat_zero, H_cap.end_eq_zero]; exact congrArg S_push hlegN_1) := by
    ext t
    change MB_map (path3_H t) = _
    dsimp only [path3_H, legN_H, legS_H, legN_M, neckShort_M, legS_M, swarmPathConcat,
      ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.prodMk, ContinuousMap.const_apply]
    split_ifs
    · exact (hlegN_MB _).symm
    · rfl
    · exact (hlegS_MB _).symm
  -- Compose `H := H₁.trans (H₂.trans (H₃.trans H_fib))`!
  let H₁ : SwarmW09BSegHomotopy M γ_f
      (swarmPathConcat legN_M (swarmPathConcat neckLong_M legS_M (congrArg S_push hlegS_0))
        (by rw [swarmPathConcat_zero]; exact congrArg S_push hlegN_1)) :=
    { toContinuousMap := H₁_raw.toContinuousMap
      top_eq := fun t => (H₁_raw.top_eq t).trans (congrArg (fun p : C(Set.Icc (0 : ℝ) 1, M) => p t) hSf_eq)
      bot_eq := fun t => (H₁_raw.bot_eq t).trans (congrArg (fun p : C(Set.Icc (0 : ℝ) 1, M) => p t) hS3_eq)
      left_eq := fun s => (H₁_raw.left_eq s).trans (congrArg (fun p : C(Set.Icc (0 : ℝ) 1, M) => p swarmUnitI0) hSf_eq)
      right_eq := fun s => (H₁_raw.right_eq s).trans (congrArg (fun p : C(Set.Icc (0 : ℝ) 1, M) => p swarmUnitI1) hSf_eq) }
  let H₃' : SwarmW09BSegHomotopy M
      (swarmPathConcat legN_M (swarmPathConcat neckShort_M legS_M
          (by rw [H_cap.end_eq_one]; exact congrArg S_push hlegS_0))
        (by rw [swarmPathConcat_zero, H_cap.end_eq_zero]; exact congrArg S_push hlegN_1)) γ_fib :=
    { toContinuousMap := H₃.toContinuousMap
      top_eq := fun t => (H₃.top_eq t).trans (congrArg (fun p : C(Set.Icc (0 : ℝ) 1, M) => p t) hMB3_eq)
      bot_eq := H₃.bot_eq
      left_eq := fun s => (H₃.left_eq s).trans (congrArg (fun p : C(Set.Icc (0 : ℝ) 1, M) => p swarmUnitI0) hMB3_eq)
      right_eq := fun s => (H₃.right_eq s).trans (congrArg (fun p : C(Set.Icc (0 : ℝ) 1, M) => p swarmUnitI1) hMB3_eq) }
  let H := H₁.trans (H₂.trans (H₃'.trans H_fib))
  -- Prove range containment in the 4 geometric pieces!
  let BigU : Set M :=
    (S_push '' {u : SphereS2 | u ≠ hitPole}) ∪ Set.range C_cap ∪
      Set.range MB_map ∪ Set.range H_fib.toContinuousMap
  have hR1 : Set.range H₁.toContinuousMap ⊆ S_push '' {u : SphereS2 | u ≠ hitPole} := by
    change Set.range H₁_raw.toContinuousMap ⊆ _
    rw [SwarmW09BSegHomotopy.map_range]
    rintro _ ⟨u, ⟨p, rfl⟩, rfl⟩
    exact ⟨_, SwarmW09BSegHomotopy.ofPuncturedSphere_avoids hitPole u_f u_3 hu_f_ne hu_3_ne _ _ p, rfl⟩
  have hR2 : Set.range H₂.toContinuousMap ⊆ (S_push '' {u : SphereS2 | u ≠ hitPole}) ∪ Set.range C_cap := by
    refine (SwarmW09BSegHomotopy.replaceMiddle_range _ _ _ _ _).trans ?_
    rintro x ((hx | hx) | hx)
    · rcases hx with ⟨t, rfl⟩; exact Or.inl ⟨legN t, hlegN_ne t, rfl⟩
    · exact Or.inr (SwarmW09BSegHomotopy.ofDiscCap_range C_cap β_long β_short hβ_long_eq hβ_short_eq hβ_0 hβ_1 hx)
    · rcases hx with ⟨t, rfl⟩; exact Or.inl ⟨legS t, hlegS_ne t, rfl⟩
  have hR3 : Set.range H₃'.toContinuousMap ⊆ Set.range MB_map := by
    change Set.range H₃.toContinuousMap ⊆ _
    rw [SwarmW09BSegHomotopy.map_range]; exact Set.image_subset_range _ _
  have hRange : Set.range H.toContinuousMap ⊆ BigU := by
    refine (SwarmW09BSegHomotopy.trans_range H₁ _).trans ?_
    rintro x (hx | hx)
    · exact Or.inl (Or.inl (Or.inl (hR1 hx)))
    · rcases SwarmW09BSegHomotopy.trans_range H₂ _ hx with hx2 | hx34
      · rcases hR2 hx2 with hS | hC
        · exact Or.inl (Or.inl (Or.inl hS))
        · exact Or.inl (Or.inl (Or.inr hC))
      · rcases SwarmW09BSegHomotopy.trans_range H₃' H_fib hx34 with hx3 | hx4
        · exact Or.inl (Or.inr (hR3 hx3))
        · exact Or.inr hx4
  have hAvoid_big : Disjoint BigU Obs :=
    ((hAvoid_S.union_left hAvoid_cap).union_left hAvoid_MB).union_left hAvoid_fib
  refine ⟨H.toContinuousMap, H.top_eq, H.bot_eq,
    fun s => (H.left_eq s).trans (congrArg f (closedD2SegPath_zero x₁ x₂)),
    fun s => (H.right_eq s).trans (congrArg f (closedD2SegPath_one x₁ x₂)),
    hAvoid_big.mono_left hRange, hSmall_all.mono hRange⟩

/-- **Builder 4 — Convex Chart-Ball Segment Homotopy**:
When both cap segments lift into a convex closed ball `Metric.closedBall (0 : Euc4) R` of a
continuous chart embedding `chartMap : C(Euc4, M)` avoiding `Obs` with control diameter `< η`,
produces the exact `H : C(Icc 0 1 × Icc 0 1, M)`! -/
theorem swarmW09B_chart_segHomotopy
    {r : M → HalfLine} {η : ControlRadius} {Obs : Set M}
    (f g : C(ClosedD2, M)) (x₁ x₂ y₁ y₂ : ClosedD2)
    (chartMap : C(Euc4, M)) (R : ℝ)
    (α β : C(Set.Icc (0 : ℝ) 1, Euc4))
    (hα_bd : ∀ t, ‖α t‖ ≤ R) (hβ_bd : ∀ t, ‖β t‖ ≤ R)
    (hα : ∀ t, chartMap (α t) = f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2))
    (hβ : ∀ t, chartMap (β t) = g (closedD2Seg y₁ y₂ t.1 t.2.1 t.2.2))
    (h0 : α swarmUnitI0 = β swarmUnitI0) (h1 : α swarmUnitI1 = β swarmUnitI1)
    (hAvoid : Disjoint (chartMap '' Metric.closedBall (0 : Euc4) R) Obs)
    (hSmall : HasControlDiameter r η (chartMap '' Metric.closedBall (0 : Euc4) R)) :
    ∃ H : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, M),
      (∀ t : Set.Icc (0 : ℝ) 1, H (swarmUnitI0, t) = f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2)) ∧
      (∀ t : Set.Icc (0 : ℝ) 1, H (swarmUnitI1, t) = g (closedD2Seg y₁ y₂ t.1 t.2.1 t.2.2)) ∧
      (∀ s : Set.Icc (0 : ℝ) 1, H (s, swarmUnitI0) = f x₁) ∧
      (∀ s : Set.Icc (0 : ℝ) 1, H (s, swarmUnitI1) = f x₂) ∧
      Disjoint (Set.range H) Obs ∧
      HasControlDiameter r η (Set.range H) := by
  let H := (SwarmW09BSegHomotopy.ofClosedBall4 R α β hα_bd hβ_bd h0 h1).map chartMap
  have hsub : Set.range H.toContinuousMap ⊆ chartMap '' Metric.closedBall (0 : Euc4) R := by
    rw [SwarmW09BSegHomotopy.map_range]
    exact Set.image_mono (SwarmW09BSegHomotopy.ofClosedBall4_range R α β hα_bd hβ_bd h0 h1)
  refine ⟨H.toContinuousMap, fun t => (H.top_eq t).trans (hα t), fun t => (H.bot_eq t).trans (hβ t),
    fun s => (H.left_eq s).trans ((hα swarmUnitI0).trans (congrArg f (closedD2SegPath_zero x₁ x₂))),
    fun s => (H.right_eq s).trans ((hα swarmUnitI1).trans (congrArg f (closedD2SegPath_one x₁ x₂))),
    hAvoid.mono_left hsub, hSmall.mono hsub⟩

/-- **Unified Parallel-Sheet / Contraction-Neck Homotopy Witness**:
Packages all 4 explicit geometric homotopy constructions (disc normal thickening, punctured sphere
thickening, 3-step contraction neck + capping disc, convex chart ball, or direct homotopy) under one
clean inductive witness that snaps directly into `SwarmWhitney09A`! -/
inductive SwarmW09BParallelHomotopyData
    (r : M → HalfLine) (η : ControlRadius) (Obs : Set M)
    (f g : C(ClosedD2, M)) (x₁ x₂ y₁ y₂ : ClosedD2) : Type
  | discThickening
      (D_map : C(StandardHandle, M))
      (α β : C(Set.Icc (0 : ℝ) 1, StandardHandle))
      (hα : ∀ t, D_map (α t) = f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2))
      (hβ : ∀ t, D_map (β t) = g (closedD2Seg y₁ y₂ t.1 t.2.1 t.2.2))
      (h0 : α swarmUnitI0 = β swarmUnitI0) (h1 : α swarmUnitI1 = β swarmUnitI1)
      (hAvoid : Disjoint (Set.range D_map) Obs)
      (hSmall : HasControlDiameter r η (Set.range D_map))
  | puncturedSphere
      (G_map : C(SphereS2 × ClosedD2, M)) (p₀ : SphereS2)
      (u₀ u₁ : C(Set.Icc (0 : ℝ) 1, SphereS2)) (v₀ v₁ : C(Set.Icc (0 : ℝ) 1, ClosedD2))
      (hu₀_ne : ∀ t, u₀ t ≠ p₀) (hu₁_ne : ∀ t, u₁ t ≠ p₀)
      (hα : ∀ t, G_map (u₀ t, v₀ t) = f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2))
      (hβ : ∀ t, G_map (u₁ t, v₁ t) = g (closedD2Seg y₁ y₂ t.1 t.2.1 t.2.2))
      (hu0 : u₀ swarmUnitI0 = u₁ swarmUnitI0) (hu1 : u₀ swarmUnitI1 = u₁ swarmUnitI1)
      (hv0 : v₀ swarmUnitI0 = v₁ swarmUnitI0) (hv1 : v₀ swarmUnitI1 = v₁ swarmUnitI1)
      (hAvoid : Disjoint (G_map '' {q : SphereS2 × ClosedD2 | q.1 ≠ p₀}) Obs)
      (hSmall : HasControlDiameter r η (G_map '' {q : SphereS2 × ClosedD2 | q.1 ≠ p₀}))
  | contractionNeck
      (S_push : C(SphereS2, M)) (hitPole : SphereS2)
      (MB_map : C(StandardHandle, M)) (a_star a_bdy w_pos w_neg : ClosedD2)
      (u_f : C(Set.Icc (0 : ℝ) 1, SphereS2)) (hu_f_ne : ∀ t, u_f t ≠ hitPole)
      (hu_f_eq : ∀ t, S_push (u_f t) = f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2))
      (legN neckLong legS : C(Set.Icc (0 : ℝ) 1, SphereS2))
      (hlegN_ne : ∀ t, legN t ≠ hitPole) (hneck_ne : ∀ t, neckLong t ≠ hitPole) (hlegS_ne : ∀ t, legS t ≠ hitPole)
      (hlegN_0 : legN swarmUnitI0 = u_f swarmUnitI0)
      (hlegN_1 : legN swarmUnitI1 = neckLong swarmUnitI0)
      (hlegS_0 : neckLong swarmUnitI1 = legS swarmUnitI0)
      (hlegS_1 : legS swarmUnitI1 = u_f swarmUnitI1)
      (α_N α_S : C(Set.Icc (0 : ℝ) 1, ClosedD2))
      (hαN_0 : α_N swarmUnitI0 = a_star) (hαN_1 : α_N swarmUnitI1 = a_bdy)
      (hαS_0 : α_S swarmUnitI0 = a_bdy) (hαS_1 : α_S swarmUnitI1 = a_star)
      (hlegN_MB : ∀ t, S_push (legN t) = MB_map (α_N t, w_pos))
      (hlegS_MB : ∀ t, S_push (legS t) = MB_map (α_S t, w_neg))
      (C_cap : C(ClosedD2, M))
      (β_long β_short : C(Set.Icc (0 : ℝ) 1, ClosedD2))
      (hβ_0 : β_long swarmUnitI0 = β_short swarmUnitI0)
      (hβ_1 : β_long swarmUnitI1 = β_short swarmUnitI1)
      (hβ_long : ∀ t, C_cap (β_long t) = S_push (neckLong t))
      (hβ_short : ∀ t, C_cap (β_short t) = MB_map (a_bdy, closedD2Seg w_pos w_neg t.1 t.2.1 t.2.2))
      (H_fib : SwarmW09BSegHomotopy M
        (MB_map.comp ((ContinuousMap.const _ a_star).prodMk (closedD2SegPath w_pos w_neg)))
        (g.comp (closedD2SegPath y₁ y₂)))
      (hAvoid_S : Disjoint (S_push '' {u : SphereS2 | u ≠ hitPole}) Obs)
      (hAvoid_cap : Disjoint (Set.range C_cap) Obs)
      (hAvoid_MB : Disjoint (Set.range MB_map) Obs)
      (hAvoid_fib : Disjoint (Set.range H_fib.toContinuousMap) Obs)
      (hSmall_all : HasControlDiameter r η
        ((S_push '' {u : SphereS2 | u ≠ hitPole}) ∪ Set.range C_cap ∪
          Set.range MB_map ∪ Set.range H_fib.toContinuousMap))
  | chartBall
      (chartMap : C(Euc4, M)) (R : ℝ)
      (α β : C(Set.Icc (0 : ℝ) 1, Euc4))
      (hα_bd : ∀ t, ‖α t‖ ≤ R) (hβ_bd : ∀ t, ‖β t‖ ≤ R)
      (hα : ∀ t, chartMap (α t) = f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2))
      (hβ : ∀ t, chartMap (β t) = g (closedD2Seg y₁ y₂ t.1 t.2.1 t.2.2))
      (h0 : α swarmUnitI0 = β swarmUnitI0) (h1 : α swarmUnitI1 = β swarmUnitI1)
      (hAvoid : Disjoint (chartMap '' Metric.closedBall (0 : Euc4) R) Obs)
      (hSmall : HasControlDiameter r η (chartMap '' Metric.closedBall (0 : Euc4) R))
  | direct
      (H : SwarmW09BSegHomotopy M (f.comp (closedD2SegPath x₁ x₂)) (g.comp (closedD2SegPath y₁ y₂)))
      (hAvoid : Disjoint (Set.range H.toContinuousMap) Obs)
      (hSmall : HasControlDiameter r η (Set.range H.toContinuousMap))

theorem SwarmW09BParallelHomotopyData.toSegHomotopy
    {r : M → HalfLine} {η : ControlRadius} {Obs : Set M}
    {f g : C(ClosedD2, M)} {x₁ x₂ y₁ y₂ : ClosedD2}
    (W : SwarmW09BParallelHomotopyData r η Obs f g x₁ x₂ y₁ y₂) :
    ∃ H : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, M),
      (∀ t : Set.Icc (0 : ℝ) 1, H (swarmUnitI0, t) = f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2)) ∧
      (∀ t : Set.Icc (0 : ℝ) 1, H (swarmUnitI1, t) = g (closedD2Seg y₁ y₂ t.1 t.2.1 t.2.2)) ∧
      (∀ s : Set.Icc (0 : ℝ) 1, H (s, swarmUnitI0) = f x₁) ∧
      (∀ s : Set.Icc (0 : ℝ) 1, H (s, swarmUnitI1) = f x₂) ∧
      Disjoint (Set.range H) Obs ∧
      HasControlDiameter r η (Set.range H) := by
  cases W with
  | discThickening D_map α β hα hβ h0 h1 hAvoid hSmall =>
    exact swarmW09B_parallelSheet_segHomotopy_disc f g x₁ x₂ y₁ y₂ D_map α β hα hβ h0 h1 hAvoid hSmall
  | puncturedSphere G_map p₀ u₀ u₁ v₀ v₁ hu₀ hu₁ hα hβ hu0 hu1 hv0 hv1 hAvoid hSmall =>
    exact swarmW09B_parallelSheet_segHomotopy_puncturedSphere f g x₁ x₂ y₁ y₂ G_map p₀ u₀ u₁ v₀ v₁
      hu₀ hu₁ hα hβ hu0 hu1 hv0 hv1 hAvoid hSmall
  | contractionNeck S_push hitPole MB_map a_star a_bdy w_pos w_neg u_f hu_f_ne hu_f_eq
      legN neckLong legS hlegN_ne hneck_ne hlegS_ne hlegN_0 hlegN_1 hlegS_0 hlegS_1
      α_N α_S hαN_0 hαN_1 hαS_0 hαS_1 hlegN_MB hlegS_MB
      C_cap β_long β_short hβ_0 hβ_1 hβ_long hβ_short H_fib
      hAvoid_S hAvoid_cap hAvoid_MB hAvoid_fib hSmall_all =>
    exact swarmW09B_contractionNeck_segHomotopy f g x₁ x₂ y₁ y₂ S_push hitPole MB_map a_star a_bdy
      w_pos w_neg u_f hu_f_ne hu_f_eq legN neckLong legS hlegN_ne hneck_ne hlegS_ne
      hlegN_0 hlegN_1 hlegS_0 hlegS_1 α_N α_S hαN_0 hαN_1 hαS_0 hαS_1 hlegN_MB hlegS_MB
      C_cap β_long β_short hβ_0 hβ_1 hβ_long hβ_short H_fib
      hAvoid_S hAvoid_cap hAvoid_MB hAvoid_fib hSmall_all
  | chartBall chartMap R α β hα_bd hβ_bd hα hβ h0 h1 hAvoid hSmall =>
    exact swarmW09B_chart_segHomotopy f g x₁ x₂ y₁ y₂ chartMap R α β hα_bd hβ_bd hα hβ h0 h1 hAvoid hSmall
  | direct H hAvoid hSmall =>
    exact ⟨H.toContinuousMap, H.top_eq, H.bot_eq,
      fun s => (H.left_eq s).trans (congrArg f (closedD2SegPath_zero x₁ x₂)),
      fun s => (H.right_eq s).trans (congrArg f (closedD2SegPath_one x₁ x₂)),
      hAvoid, hSmall⟩

/-- **Direct Plug-In to `SwarmWhitney09A.swarmW09_distinctPairFill_of_disjoint_split`**:
Converts a disjoint `G'–G'` / parallel-sheet split equipped with `SwarmW09BParallelHomotopyData`
directly into the exact distinct-cap Clause-6 pairing & `bodyObstacle_v4`-avoiding filling discs! -/
theorem swarmW09B_distinctPairFill_of_disjoint_split_data
    [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (Q : P1APreparedStage3Output_piece η_fill P)
    (capSmooth : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      SmoothCap4D (preparedCapBoundary (Q.transverseSurface k) j))
    (k l : Q.S.κ)
    (j : PreparedCapIndex (Q.transverseSurface k))
    (j' : PreparedCapIndex (Q.transverseSurface l))
    (A B : Set {p : ClosedD2 × ClosedD2 |
      preparedCapCore (Q.transverseSurface k) j p.1 =
      preparedCapCore (Q.transverseSurface l) j' p.2})
    (hDisj : Disjoint A B) (hCov : A ∪ B = Set.univ)
    (invA : A → A) (hinvA : Function.Involutive invA) (hnofixA : ∀ a : A, invA a ≠ a)
    (hoppA : ∀ a : A,
      decide (0 < manifoldTransverseSign4D P.orient
        (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth l j').disc) (invA a).1.1.1.1 (invA a).1.1.2.1) =
      !(decide (0 < manifoldTransverseSign4D P.orient
        (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth l j').disc) a.1.1.1.1 a.1.1.2.1)))
    (hFillA : ∀ a : A, ∃ D : C(ClosedD2, M),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
        whitneySegLoop (preparedCapCore (Q.transverseSurface k) j)
          (preparedCapCore (Q.transverseSurface l) j')
          a.1.1.1 (invA a).1.1.1 a.1.1.2 (invA a).1.1.2 a.1.2 (invA a).1.2 z) ∧
      Disjoint (Set.range D) Q.bodyObstacle_v4 ∧
      HasControlDiameter r η_fill (Set.range D))
    (invB : B → B) (hinvB : Function.Involutive invB) (hnofixB : ∀ b : B, invB b ≠ b)
    (hoppB : ∀ b : B,
      decide (0 < manifoldTransverseSign4D P.orient
        (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth l j').disc) (invB b).1.1.1.1 (invB b).1.1.2.1) =
      !(decide (0 < manifoldTransverseSign4D P.orient
        (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth l j').disc) b.1.1.1.1 b.1.1.2.1)))
    (hDataB : ∀ b : B, Nonempty (SwarmW09BParallelHomotopyData r η_fill Q.bodyObstacle_v4
      (preparedCapCore (Q.transverseSurface k) j)
      (preparedCapCore (Q.transverseSurface l) j')
      b.1.1.1 (invB b).1.1.1 b.1.1.2 (invB b).1.1.2)) :
    ∃ inv : {p : ClosedD2 × ClosedD2 |
        preparedCapCore (Q.transverseSurface k) j p.1 =
        preparedCapCore (Q.transverseSurface l) j' p.2} →
      {p : ClosedD2 × ClosedD2 |
        preparedCapCore (Q.transverseSurface k) j p.1 =
        preparedCapCore (Q.transverseSurface l) j' p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p,
        decide (0 < manifoldTransverseSign4D P.orient
          (discCoreMap4D (capSmooth k j).disc)
          (discCoreMap4D (capSmooth l j').disc) (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient
          (discCoreMap4D (capSmooth k j).disc)
          (discCoreMap4D (capSmooth l j').disc) p.1.1.1 p.1.2.1))) ∧
      (∀ p : {p : ClosedD2 × ClosedD2 |
          preparedCapCore (Q.transverseSurface k) j p.1 =
          preparedCapCore (Q.transverseSurface l) j' p.2},
        ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop (preparedCapCore (Q.transverseSurface k) j)
            (preparedCapCore (Q.transverseSurface l) j')
            p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2 (inv p).2 z) ∧
        Disjoint (Set.range D) Q.bodyObstacle_v4 ∧
        HasControlDiameter r η_fill (Set.range D)) :=
  swarmW09_distinctPairFill_of_disjoint_split Q capSmooth k l j j' A B hDisj hCov
    invA hinvA hnofixA hoppA hFillA invB hinvB hnofixB hoppB
    fun b => (hDataB b).some.toSegHomotopy

/-- **Direct Plug-In to `SwarmWhitney09A.swarmW09_selfPairFill_of_disjoint_split`**:
Converts a disjoint `G'–G'` / parallel-sheet split equipped with `SwarmW09BParallelHomotopyData`
directly into the exact same-cap Clause-6 pairing & `bodyObstacle_v4`-avoiding filling discs! -/
theorem swarmW09B_selfPairFill_of_disjoint_split_data
    [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (Q : P1APreparedStage3Output_piece η_fill P)
    (capSmooth : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      SmoothCap4D (preparedCapBoundary (Q.transverseSurface k) j))
    (k : Q.S.κ) (j : PreparedCapIndex (Q.transverseSurface k))
    (A B : Set {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      preparedCapCore (Q.transverseSurface k) j p.1 =
      preparedCapCore (Q.transverseSurface k) j p.2})
    (hDisj : Disjoint A B) (hCov : A ∪ B = Set.univ)
    (invA : A → A) (hinvA : Function.Involutive invA) (hnofixA : ∀ a : A, invA a ≠ a)
    (hoppA : ∀ a : A,
      decide (0 < manifoldTransverseSign4D P.orient
        (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth k j).disc) (invA a).1.1.1.1 (invA a).1.1.2.1) =
      !(decide (0 < manifoldTransverseSign4D P.orient
        (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth k j).disc) a.1.1.1.1 a.1.1.2.1)))
    (hFillA : ∀ a : A, ∃ D : C(ClosedD2, M),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
        whitneySegLoop (preparedCapCore (Q.transverseSurface k) j)
          (preparedCapCore (Q.transverseSurface k) j)
          a.1.1.1 (invA a).1.1.1 a.1.1.2 (invA a).1.1.2 a.1.2.2 (invA a).1.2.2 z) ∧
      Disjoint (Set.range D) Q.bodyObstacle_v4 ∧
      HasControlDiameter r η_fill (Set.range D))
    (invB : B → B) (hinvB : Function.Involutive invB) (hnofixB : ∀ b : B, invB b ≠ b)
    (hoppB : ∀ b : B,
      decide (0 < manifoldTransverseSign4D P.orient
        (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth k j).disc) (invB b).1.1.1.1 (invB b).1.1.2.1) =
      !(decide (0 < manifoldTransverseSign4D P.orient
        (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth k j).disc) b.1.1.1.1 b.1.1.2.1)))
    (hDataB : ∀ b : B, Nonempty (SwarmW09BParallelHomotopyData r η_fill Q.bodyObstacle_v4
      (preparedCapCore (Q.transverseSurface k) j)
      (preparedCapCore (Q.transverseSurface k) j)
      b.1.1.1 (invB b).1.1.1 b.1.1.2 (invB b).1.1.2)) :
    ∃ inv : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
        preparedCapCore (Q.transverseSurface k) j p.1 =
        preparedCapCore (Q.transverseSurface k) j p.2} →
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
        preparedCapCore (Q.transverseSurface k) j p.1 =
        preparedCapCore (Q.transverseSurface k) j p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p,
        decide (0 < manifoldTransverseSign4D P.orient
          (discCoreMap4D (capSmooth k j).disc)
          (discCoreMap4D (capSmooth k j).disc) (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient
          (discCoreMap4D (capSmooth k j).disc)
          (discCoreMap4D (capSmooth k j).disc) p.1.1.1 p.1.2.1))) ∧
      (∀ p, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop (preparedCapCore (Q.transverseSurface k) j)
            (preparedCapCore (Q.transverseSurface k) j)
            p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2.2 (inv p).2.2 z) ∧
        Disjoint (Set.range D) Q.bodyObstacle_v4 ∧
        HasControlDiameter r η_fill (Set.range D)) :=
  swarmW09_selfPairFill_of_disjoint_split Q capSmooth k j A B hDisj hCov
    invA hinvA hnofixA hoppA hFillA invB hinvB hnofixB hoppB
    fun b => (hDataB b).some.toSegHomotopy

end ParallelSheetAndContractionHomotopy

#print axioms exists_slideBump4D_diffeo
#print axioms exists_euc4_sliceSlide_moving_finite_points
#print axioms swarmW09B_lift_euc4_diffeo_to_manifold
#print axioms swarmW09B_compose_lf_diffeos
#print axioms swarmW09B_slide_whitney_into_dual_disc
#print axioms swarmW09B_slid_compact_disjoint_punctured_pushoff
#print axioms swarmW09B_slide_whitney_into_all_dual_discs
#print axioms swarmW09B_postcompose_disc
#print axioms swarmW09B_contraction_unique_hit_of_slid_meridian
#print axioms swarmW09B_parallelSheet_segHomotopy_disc
#print axioms swarmW09B_parallelSheet_segHomotopy_puncturedSphere
#print axioms swarmW09B_contractionNeck_segHomotopy
#print axioms swarmW09B_chart_segHomotopy
#print axioms swarmW09B_distinctPairFill_of_disjoint_split_data
#print axioms swarmW09B_selfPairFill_of_disjoint_split_data

end Poincare4DModern.Core
