import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18PushOff4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_ExteriorCollar4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# V2 Assembly — Local Ball Normal Thinning, Sub-Cap Self-Transversality & Graph-Straightening Diffeomorphism (`OAI_SwarmSep_V2Assembly_LocalPert4D`)

Provides two clean, self-contained local 4D surgery primitives used by
`OAI_SwarmSep_V2Assembly_SymPushOff4D` and `OAI_SwarmSep_V2Assembly_LocalBatch4D`
(complementing `exists_local_fiber_straighten_diffeo` from `BKKPR17_18AmbientTransv4D`):

1. **Part 1 — Local Normal Thinning on Disjoint Interior Balls (`SmoothCap4D.thinOnDisjointBalls`)**:
   Scales the normal `D²` fiber of a `SmoothCap4D b` to radius `ρ ∈ (0, 1]` inside the inner halves
   `closedBall (c i) (r i / 2)` of pairwise-disjoint interior balls `ball (c i) (r i) ⊂ OpenD2`,
   fixing the core `{v = 0}` and EVERY point outside `⋃ i, ball (c i) (r i)` identically!
2. **Part 2 — Sub-Cap Restriction, Half-Thin Gluing & Local Self-Transversality (`SmoothCap4D.restrictToBall`,
   `SmoothCap4D.glueBallCapHalfThin`, `v2Asm_localBalls_selfTransverse`)**:
   Given a `SmoothCap4D b` already self-transverse outside `⋃ i, ball (c i) (r i / 2)` with clean
   boundary annuli `{r i / 2 ≤ ‖u - c i‖ ≤ 3 * r i / 4}`, perturbs `D` strictly inside `⋃ i, ball (c i) (r i)`
   (keeping every point outside `⋃ i, ball (c i) (r i)` identically fixed and mapping every modified
   point into a prescribed open room `V_mod`) to make `D'` **self-transverse everywhere on `ClosedD2`**!
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Topology Manifold ContDiff BigOperators

/-! ## Part 1 — Smooth Radial Ball Bump & Local Normal Thinning on Disjoint Balls -/

section LocalBallThinning

/-- Smooth radial ball bump in `Euc2`: `1` on `closedBall c (r / 2)`, `0` outside `ball c r`,
taking values in `[0, 1]`. -/
def v2AsmBallBump2D (c : Euc2) (r : ℝ) (u : Euc2) : ℝ :=
  1 - Real.smoothTransition ((‖u - c‖ ^ 2 - (r / 2) ^ 2) / ((3 / 4 : ℝ) * r ^ 2))

lemma contDiff_v2AsmBallBump2D (c : Euc2) (r : ℝ) :
    ContDiff ℝ ∞ (v2AsmBallBump2D c r) := by
  unfold v2AsmBallBump2D
  have hsq : ContDiff ℝ ∞ (fun u : Euc2 => ‖u - c‖ ^ 2) := by
    have heq : (fun u : Euc2 => ‖u - c‖ ^ 2) = fun u => (u 0 - c 0) ^ 2 + (u 1 - c 1) ^ 2 := by
      funext u; rw [euc2_norm_sq_expand]; simp
    rw [heq]
    exact ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const).pow 2).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const).pow 2))
  exact contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((hsq.sub contDiff_const).div_const _))

lemma v2AsmBallBump2D_bounds (c : Euc2) (r : ℝ) (u : Euc2) :
    0 ≤ v2AsmBallBump2D c r u ∧ v2AsmBallBump2D c r u ≤ 1 := by
  unfold v2AsmBallBump2D
  exact ⟨by linarith [Real.smoothTransition.le_one ((‖u - c‖ ^ 2 - (r / 2) ^ 2) / ((3 / 4 : ℝ) * r ^ 2))],
    by linarith [Real.smoothTransition.nonneg ((‖u - c‖ ^ 2 - (r / 2) ^ 2) / ((3 / 4 : ℝ) * r ^ 2))]⟩

lemma v2AsmBallBump2D_eq_one {c : Euc2} {r : ℝ} (hr0 : 0 < r) {u : Euc2}
    (hu : ‖u - c‖ ≤ r / 2) : v2AsmBallBump2D c r u = 1 := by
  unfold v2AsmBallBump2D
  have hle : (‖u - c‖ ^ 2 - (r / 2) ^ 2) / ((3 / 4 : ℝ) * r ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (u - c)]) (by positivity)
  rw [Real.smoothTransition.zero_of_nonpos hle, sub_zero]

lemma v2AsmBallBump2D_eq_zero {c : Euc2} {r : ℝ} (hr0 : 0 < r) {u : Euc2}
    (hu : r ≤ ‖u - c‖) : v2AsmBallBump2D c r u = 0 := by
  unfold v2AsmBallBump2D
  have hge : 1 ≤ (‖u - c‖ ^ 2 - (r / 2) ^ 2) / ((3 / 4 : ℝ) * r ^ 2) := by
    rw [one_le_div (by positivity)]
    nlinarith [norm_nonneg (u - c)]
  rw [Real.smoothTransition.one_of_one_le hge, sub_self]

/-- Smooth scalar scale factor `s(u) ∈ [ρ, 1]` equal to `ρ` on `⋃ i, closedBall (c i) (r i / 2)`
and equal to `1` outside `⋃ i, ball (c i) (r i)` for pairwise-disjoint balls. -/
def v2AsmMultiBallScale {m : ℕ} (c : Fin m → Euc2) (r : Fin m → ℝ) (ρ : ℝ) (u : Euc2) : ℝ :=
  1 - (1 - ρ) * ∑ i : Fin m, v2AsmBallBump2D (c i) (r i) u

lemma contDiff_v2AsmMultiBallScale {m : ℕ} (c : Fin m → Euc2) (r : Fin m → ℝ) (ρ : ℝ) :
    ContDiff ℝ ∞ (v2AsmMultiBallScale c r ρ) := by
  unfold v2AsmMultiBallScale
  refine contDiff_const.sub (contDiff_const.mul ?_)
  exact ContDiff.sum fun i _ => contDiff_v2AsmBallBump2D (c i) (r i)

lemma v2AsmMultiBallScale_sum_le_one {m : ℕ} {c : Fin m → Euc2} {r : Fin m → ℝ}
    (hr0 : ∀ i, 0 < r i) (hc_disj : Pairwise fun i j => r i + r j < ‖c i - c j‖) (u : Euc2) :
    0 ≤ ∑ i : Fin m, v2AsmBallBump2D (c i) (r i) u ∧
    ∑ i : Fin m, v2AsmBallBump2D (c i) (r i) u ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun i _ => (v2AsmBallBump2D_bounds (c i) (r i) u).1
  · by_cases hex : ∃ i : Fin m, ‖u - c i‖ < r i
    · rcases hex with ⟨i₀, hi₀⟩
      have hzero : ∀ j : Fin m, j ≠ i₀ → v2AsmBallBump2D (c j) (r j) u = 0 := fun j hj => by
        apply v2AsmBallBump2D_eq_zero (hr0 j)
        have hsep := hc_disj hj
        have htri : ‖c j - c i₀‖ ≤ ‖u - c j‖ + ‖u - c i₀‖ := by
          have h1 : c j - c i₀ = -(u - c j) + (u - c i₀) := by abel
          rw [h1]; exact (norm_add_le _ _).trans (by rw [norm_neg])
        linarith
      rw [Finset.sum_eq_single i₀ (fun j _ hj => hzero j hj) (fun h => absurd (Finset.mem_univ i₀) h)]
      exact (v2AsmBallBump2D_bounds (c i₀) (r i₀) u).2
    · push Not at hex
      have h0 : ∑ i : Fin m, v2AsmBallBump2D (c i) (r i) u = 0 :=
        Finset.sum_eq_zero fun i _ => v2AsmBallBump2D_eq_zero (hr0 i) (hex i)
      linarith

lemma v2AsmMultiBallScale_bounds {m : ℕ} {c : Fin m → Euc2} {r : Fin m → ℝ} {ρ : ℝ}
    (hr0 : ∀ i, 0 < r i) (hc_disj : Pairwise fun i j => r i + r j < ‖c i - c j‖)
    (hρ1 : ρ ≤ 1) (u : Euc2) :
    ρ ≤ v2AsmMultiBallScale c r ρ u ∧ v2AsmMultiBallScale c r ρ u ≤ 1 := by
  obtain ⟨h0, h1⟩ := v2AsmMultiBallScale_sum_le_one hr0 hc_disj u
  unfold v2AsmMultiBallScale
  constructor <;> nlinarith

lemma v2AsmMultiBallScale_eq_one {m : ℕ} {c : Fin m → Euc2} {r : Fin m → ℝ} {ρ : ℝ}
    (hr0 : ∀ i, 0 < r i) {u : Euc2} (hu : ∀ i, r i ≤ ‖u - c i‖) :
    v2AsmMultiBallScale c r ρ u = 1 := by
  unfold v2AsmMultiBallScale
  rw [Finset.sum_eq_zero fun i _ => v2AsmBallBump2D_eq_zero (hr0 i) (hu i), mul_zero, sub_zero]

lemma v2AsmMultiBallScale_eq_rho {m : ℕ} {c : Fin m → Euc2} {r : Fin m → ℝ} {ρ : ℝ}
    (hr0 : ∀ i, 0 < r i) (hc_disj : Pairwise fun i j => r i + r j < ‖c i - c j‖)
    {i₀ : Fin m} {u : Euc2} (hu : ‖u - c i₀‖ ≤ r i₀ / 2) :
    v2AsmMultiBallScale c r ρ u = ρ := by
  unfold v2AsmMultiBallScale
  have hzero : ∀ j : Fin m, j ≠ i₀ → v2AsmBallBump2D (c j) (r j) u = 0 := fun j hj => by
    apply v2AsmBallBump2D_eq_zero (hr0 j)
    have hsep := hc_disj hj
    have htri : ‖c j - c i₀‖ ≤ ‖u - c j‖ + ‖u - c i₀‖ := by
      have h1 : c j - c i₀ = -(u - c j) + (u - c i₀) := by abel
      rw [h1]; exact (norm_add_le _ _).trans (by rw [norm_neg])
    linarith [hr0 i₀]
  rw [Finset.sum_eq_single i₀ (fun j _ hj => hzero j hj) (fun h => absurd (Finset.mem_univ i₀) h),
    v2AsmBallBump2D_eq_one (hr0 i₀) hu]
  ring

/-- Local normal thinning map `(u, v) ↦ (u, s(u) • v)` on `Euc4`. -/
def v2AsmBallThinMap4D {m : ℕ} (c : Fin m → Euc2) (r : Fin m → ℝ) (ρ : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, v2AsmMultiBallScale c r ρ (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).2)

/-- Exact global `C^∞` inverse `(u, v) ↦ (u, s(u)⁻¹ • v)` of `v2AsmBallThinMap4D`. -/
def v2AsmBallThinMapInv4D {m : ℕ} (c : Fin m → Euc2) (r : Fin m → ℝ) (ρ : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (v2AsmMultiBallScale c r ρ (euc4ToEuc2Prod z).1)⁻¹ • (euc4ToEuc2Prod z).2)

lemma contDiff_v2AsmBallThinMap4D {m : ℕ} (c : Fin m → Euc2) (r : Fin m → ℝ) (ρ : ℝ) :
    ContDiff ℝ ∞ (v2AsmBallThinMap4D c r ρ) :=
  euc2ProdToEuc4CLM.contDiff.comp
    (euc4FstCLM.contDiff.prodMk
      (((contDiff_v2AsmMultiBallScale c r ρ).comp euc4FstCLM.contDiff).smul euc4SndCLM.contDiff))

lemma v2AsmBallThinMap4D_leftInv {m : ℕ} {c : Fin m → Euc2} {r : Fin m → ℝ} {ρ : ℝ}
    (hr0 : ∀ i, 0 < r i) (hc_disj : Pairwise fun i j => r i + r j < ‖c i - c j‖)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (z : Euc4) :
    v2AsmBallThinMapInv4D c r ρ (v2AsmBallThinMap4D c r ρ z) = z := by
  have hs_pos : 0 < v2AsmMultiBallScale c r ρ (euc4ToEuc2Prod z).1 :=
    lt_of_lt_of_le hρ0 (v2AsmMultiBallScale_bounds hr0 hc_disj hρ1 _).1
  unfold v2AsmBallThinMapInv4D v2AsmBallThinMap4D
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul,
    euc2ProdToEuc4_euc4ToEuc2Prod]

lemma v2AsmBallThinMap4D_bijective_fderiv {m : ℕ} {c : Fin m → Euc2} {r : Fin m → ℝ} {ρ : ℝ}
    (hr0 : ∀ i, 0 < r i) (hc_disj : Pairwise fun i j => r i + r j < ‖c i - c j‖)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (z : Euc4) :
    Function.Bijective (fderiv ℝ (v2AsmBallThinMap4D c r ρ) z) := by
  have hcd_inv : ContDiff ℝ ∞ (v2AsmBallThinMapInv4D c r ρ) := by
    unfold v2AsmBallThinMapInv4D
    have hinv_sc : ContDiff ℝ ∞ (fun q : Euc4 => (v2AsmMultiBallScale c r ρ (euc4ToEuc2Prod q).1)⁻¹) :=
      ((contDiff_v2AsmMultiBallScale c r ρ).comp euc4FstCLM.contDiff).inv fun q =>
        (lt_of_lt_of_le hρ0 (v2AsmMultiBallScale_bounds hr0 hc_disj hρ1 _).1).ne'
    exact euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk (hinv_sc.smul euc4SndCLM.contDiff))
  have hcomp : fderiv ℝ (v2AsmBallThinMapInv4D c r ρ) (v2AsmBallThinMap4D c r ρ z) ∘L
      fderiv ℝ (v2AsmBallThinMap4D c r ρ) z = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z (hcd_inv.differentiable (by simp) _)
      ((contDiff_v2AsmBallThinMap4D c r ρ).differentiable (by simp) z)]
    have heq : (v2AsmBallThinMapInv4D c r ρ ∘ v2AsmBallThinMap4D c r ρ) = id :=
      funext (v2AsmBallThinMap4D_leftInv hr0 hc_disj hρ0 hρ1)
    rw [heq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (v2AsmBallThinMap4D c r ρ) z) := fun a b hab => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [← ha, hab, hb]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- **Local Normal Thinning on Disjoint Interior Balls (`SmoothCap4D.thinOnDisjointBalls`)**:
Thins the normal fiber of `D : SmoothCap4D b` to radius `ρ ∈ (0, 1]` on `closedBall (c i) (r i / 2)`
while fixing the ENTIRE core `{v = 0}`, the attaching boundary `b`, and EVERY handle point outside
`⋃ i, ball (c i) (r i)` identically! -/
def SmoothCap4D.thinOnDisjointBalls
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    {m : ℕ} (c : Fin m → Euc2) (r : Fin m → ℝ)
    (hr0 : ∀ i, 0 < r i) (hc_in : ∀ i, ‖c i‖ + r i < 1)
    (hc_disj : Pairwise fun i j => r i + r j < ‖c i - c j‖)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) : SmoothCap4D b := by
  let T : Euc4 → Euc4 := v2AsmBallThinMap4D c r ρ
  let hT_cd : ContDiff ℝ ∞ T := contDiff_v2AsmBallThinMap4D c r ρ
  let mapH : StandardHandle → StandardHandle := fun p =>
    let s : ℝ := v2AsmMultiBallScale c r ρ p.1.1
    (p.1, ⟨s • p.2.1, by
      have hs0 : 0 ≤ s := le_trans hρ0.le (v2AsmMultiBallScale_bounds hr0 hc_disj hρ1 _).1
      have hs1 : s ≤ 1 := (v2AsmMultiBallScale_bounds hr0 hc_disj hρ1 _).2
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
  have hmapH_eq : ∀ p : StandardHandle, T (handleToEuc4 p) = handleToEuc4 (mapH p) := fun p => by
    simp [T, v2AsmBallThinMap4D, mapH, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hmapH_cont : Continuous mapH :=
    continuous_fst.prodMk (Continuous.subtype_mk
      (((contDiff_v2AsmMultiBallScale c r ρ).continuous.comp
        (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd)) _)
  have hmapH_inj : Function.Injective mapH := fun p₁ p₂ h => by
    have h1 := congrArg handleToEuc4 h
    rw [← hmapH_eq, ← hmapH_eq] at h1
    have h2 := congrArg (v2AsmBallThinMapInv4D c r ρ) h1
    rw [v2AsmBallThinMap4D_leftInv hr0 hc_disj hρ0 hρ1,
      v2AsmBallThinMap4D_leftInv hr0 hc_disj hρ0 hρ1] at h2
    exact isEmbedding_handleToEuc4.injective h2
  refine
    { disc :=
        { framing := ⟨fun p => D.disc.framing (mapH p), D.disc.framing.continuous.comp hmapH_cont⟩
          agrees_boundary := fun p => by
            change D.disc.framing (mapH p.1) = b.map p
            have hout : ∀ i : Fin m, r i ≤ ‖(p.1.1 : Euc2) - c i‖ := fun i => by
              have h1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
              have htr := norm_sub_norm_le (p.1.1 : Euc2) (c i)
              linarith [hc_in i]
            have hsc1 : v2AsmMultiBallScale c r ρ p.1.1.1 = 1 := v2AsmMultiBallScale_eq_one hr0 hout
            have hmp : mapH p.1 = p.1 := by
              refine Prod.ext rfl (Subtype.ext ?_)
              change v2AsmMultiBallScale c r ρ p.1.1.1 • p.1.2.1 = p.1.2.1
              rw [hsc1, one_smul]
            rw [hmp]; exact D.disc.agrees_boundary p
          disjoint_K := D.disc.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨mapH p, rfl⟩)
          locally_injective := fun p => by
            obtain ⟨U, hU, hinj⟩ := D.disc.locally_injective (mapH p)
            exact ⟨mapH ⁻¹' U, hmapH_cont.continuousAt.preimage_mem_nhds hU,
              fun x hx y hy h => hmapH_inj (hinj hx hy h)⟩
          extMap := D.disc.extMap ∘ T
          contMDiff_extMap := D.disc.contMDiff_extMap.comp hT_cd.contMDiff
          extMap_eq := fun p => by
            change D.disc.extMap (T (handleToEuc4 p)) = D.disc.framing (mapH p)
            rw [hmapH_eq p, D.disc.extMap_eq] }
      bij_fderiv := fun p => by
        let z := handleToEuc4 p
        have hT_diff : DifferentiableAt ℝ T z := hT_cd.differentiable (by simp) z
        have hD_diff : DifferentiableAt ℝ (chartAt Euc4 (D.disc.extMap (T z)) ∘ D.disc.extMap) (T z) := by
          let e := chartAt Euc4 (D.disc.extMap (T z))
          have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ D.disc.extMap) (T z) :=
            ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (T z) D.disc.contMDiff_extMap.contMDiffAt
          exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
        change Function.Bijective (fderiv ℝ ((chartAt Euc4 (D.disc.extMap (T z)) ∘ D.disc.extMap) ∘ T) z)
        rw [fderiv_comp z hD_diff hT_diff]
        have hbijD : Function.Bijective (fderiv ℝ (chartAt Euc4 (D.disc.extMap (T z)) ∘ D.disc.extMap) (T z)) := by
          rw [hmapH_eq p]; exact D.bij_fderiv (mapH p)
        exact hbijD.comp (v2AsmBallThinMap4D_bijective_fderiv hr0 hc_disj hρ0 hρ1 z)
      open_disj_bdy := by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hb
        exact Set.disjoint_left.mp D.open_disj_bdy ⟨mapH p, hp, rfl⟩ hb }

lemma SmoothCap4D.thinOnDisjointBalls_coreMap
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    {m : ℕ} (c : Fin m → Euc2) (r : Fin m → ℝ)
    (hr0 : ∀ i, 0 < r i) (hc_in : ∀ i, ‖c i‖ + r i < 1)
    (hc_disj : Pairwise fun i j => r i + r j < ‖c i - c j‖)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    discCoreMap4D (D.thinOnDisjointBalls c r hr0 hc_in hc_disj hρ0 hρ1).disc = discCoreMap4D D.disc := by
  funext u
  change D.disc.extMap (v2AsmBallThinMap4D c r ρ (euc2ProdToEuc4 (u, 0))) = D.disc.extMap (euc2ProdToEuc4 (u, 0))
  simp [v2AsmBallThinMap4D, euc4ToEuc2Prod_euc2ProdToEuc4]

lemma SmoothCap4D.thinOnDisjointBalls_core
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    {m : ℕ} (c : Fin m → Euc2) (r : Fin m → ℝ)
    (hr0 : ∀ i, 0 < r i) (hc_in : ∀ i, ‖c i‖ + r i < 1)
    (hc_disj : Pairwise fun i j => r i + r j < ‖c i - c j‖)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (u : ClosedD2) :
    (D.thinOnDisjointBalls c r hr0 hc_in hc_disj hρ0 hρ1).disc.core u = D.disc.core u := by
  change D.disc.framing (u, ⟨v2AsmMultiBallScale c r ρ u.1 • (0 : Euc2), _⟩) =
    D.disc.framing (u, ⟨0, _⟩)
  simp

lemma SmoothCap4D.thinOnDisjointBalls_eq_outside
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    {m : ℕ} (c : Fin m → Euc2) (r : Fin m → ℝ)
    (hr0 : ∀ i, 0 < r i) (hc_in : ∀ i, ‖c i‖ + r i < 1)
    (hc_disj : Pairwise fun i j => r i + r j < ‖c i - c j‖)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (p : StandardHandle)
    (hout : ∀ i : Fin m, r i ≤ ‖(p.1 : Euc2) - c i‖) :
    (D.thinOnDisjointBalls c r hr0 hc_in hc_disj hρ0 hρ1).disc.framing p = D.disc.framing p := by
  have h1 : v2AsmMultiBallScale c r ρ p.1.1 = 1 := v2AsmMultiBallScale_eq_one hr0 hout
  change D.disc.framing (p.1, ⟨v2AsmMultiBallScale c r ρ p.1.1 • p.2.1, _⟩) = D.disc.framing p
  congr 1; refine Prod.ext rfl (Subtype.ext ?_); change v2AsmMultiBallScale c r ρ p.1.1 • p.2.1 = p.2.1
  rw [h1, one_smul]

lemma SmoothCap4D.thinOnDisjointBalls_ext_inside
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    {m : ℕ} (c : Fin m → Euc2) (r : Fin m → ℝ)
    (hr0 : ∀ i, 0 < r i) (hc_in : ∀ i, ‖c i‖ + r i < 1)
    (hc_disj : Pairwise fun i j => r i + r j < ‖c i - c j‖)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {i₀ : Fin m} (z : Euc4)
    (hin : ‖(euc4ToEuc2Prod z).1 - c i₀‖ ≤ r i₀ / 2) :
    (D.thinOnDisjointBalls c r hr0 hc_in hc_disj hρ0 hρ1).disc.extMap z =
      D.disc.extMap (scaleV4D ρ z) := by
  change D.disc.extMap (v2AsmBallThinMap4D c r ρ z) = D.disc.extMap (scaleV4D ρ z)
  unfold v2AsmBallThinMap4D scaleV4D
  rw [v2AsmMultiBallScale_eq_rho hr0 hc_disj hin]

lemma SmoothCap4D.thinOnDisjointBalls_range_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    {m : ℕ} (c : Fin m → Euc2) (r : Fin m → ℝ)
    (hr0 : ∀ i, 0 < r i) (hc_in : ∀ i, ‖c i‖ + r i < 1)
    (hc_disj : Pairwise fun i j => r i + r j < ‖c i - c j‖)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    Set.range (D.thinOnDisjointBalls c r hr0 hc_in hc_disj hρ0 hρ1).disc.framing ⊆
      Set.range D.disc.framing := by
  rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩

lemma SmoothCap4D.thinOnDisjointBalls_open_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    {m : ℕ} (c : Fin m → Euc2) (r : Fin m → ℝ)
    (hr0 : ∀ i, 0 < r i) (hc_in : ∀ i, ‖c i‖ + r i < 1)
    (hc_disj : Pairwise fun i j => r i + r j < ‖c i - c j‖)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    (D.thinOnDisjointBalls c r hr0 hc_in hc_disj hρ0 hρ1).disc.framing ''
        {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨(p.1, ⟨v2AsmMultiBallScale c r ρ p.1.1 • p.2.1, mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_trans hρ0.le
      (v2AsmMultiBallScale_bounds hr0 hc_disj hρ1 p.1.1).1)]
    nlinarith [(v2AsmMultiBallScale_bounds hr0 hc_disj hρ1 p.1.1).2, mem_closedBall_zero_iff.mp p.2.2,
      norm_nonneg (p.2 : Euc2)])⟩),
    hp, rfl⟩

end LocalBallThinning

/-! ## Part 2 — Local Sub-Cap Self-Transversality Perturbation on Disjoint Interior Balls -/

section LocalBallSelfTransverse

/-- Helper: restrict a `SmoothCap4D b` to an interior ball `closedBall c r ⊂ OpenD2` via `affDisc4D c r`. -/
def SmoothCap4D.restrictToBall
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    {c : Euc2} {r : ℝ} (hr0 : 0 < r) (hcr : ‖c‖ + r < 1)
    (hBdy_inj : Set.InjOn D.disc.extMap
      (affDisc4D c r '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1})))
    (hOpen_disj : Disjoint
      (D.disc.extMap '' (affDisc4D c r '' (handleToEuc4 '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})))
      (D.disc.extMap '' (affDisc4D c r '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1})))) :
    Σ b_r : FramedDiskBoundary M K,
      { D_r : SmoothCap4D b_r //
        (∀ p : attachingRegion, b_r.map p = D.disc.extMap (affDisc4D c r (handleToEuc4 p.1))) ∧
        (∀ z : Euc4, D_r.disc.extMap z = D.disc.extMap (affDisc4D c r z)) } := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hcomp_att : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  have haff_handle : ∀ p : StandardHandle,
      ∃ q : StandardHandle, affDisc4D c r (handleToEuc4 p) = handleToEuc4 q ∧
        (q.1 : Euc2) = c + r • (p.1 : Euc2) ∧ q.2 = p.2 := fun p => by
    have hnorm : ‖c + r • (p.1 : Euc2)‖ < 1 := by
      calc ‖c + r • (p.1 : Euc2)‖ ≤ ‖c‖ + ‖r • (p.1 : Euc2)‖ := norm_add_le _ _
        _ = ‖c‖ + r * ‖(p.1 : Euc2)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
        _ ≤ ‖c‖ + r := by nlinarith [mem_closedBall_zero_iff.mp p.1.2]
        _ < 1 := hcr
    refine ⟨(⟨c + r • (p.1 : Euc2), mem_closedBall_zero_iff.mpr hnorm.le⟩, p.2), ?_, rfl, rfl⟩
    simp [affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  let b_r : FramedDiskBoundary M K :=
    { map := fun p => D.disc.extMap (affDisc4D c r (handleToEuc4 p.1))
      isEmbedding := by
        have hcont : Continuous (fun p : attachingRegion => D.disc.extMap (affDisc4D c r (handleToEuc4 p.1))) :=
          D.disc.contMDiff_extMap.continuous.comp
            ((contDiff_affDisc4D c r).continuous.comp (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val))
        have hinj : Function.Injective (fun p : attachingRegion => D.disc.extMap (affDisc4D c r (handleToEuc4 p.1))) :=
          fun p₁ p₂ hEq => by
            have h1 := hBdy_inj
              ⟨handleToEuc4 p₁.1, ⟨p₁.1, mem_sphere_zero_iff_norm.mp p₁.2, rfl⟩, rfl⟩
              ⟨handleToEuc4 p₂.1, ⟨p₂.1, mem_sphere_zero_iff_norm.mp p₂.2, rfl⟩, rfl⟩ hEq
            have h2 : handleToEuc4 p₁.1 = handleToEuc4 p₂.1 := by
              have hinv := congrArg (affDisc4D (-r⁻¹ • c) r⁻¹) h1
              have hleft : ∀ z : Euc4, affDisc4D (-r⁻¹ • c) r⁻¹ (affDisc4D c r z) = z := fun z => by
                unfold affDisc4D
                simp only [euc4ToEuc2Prod_euc2ProdToEuc4, smul_add, smul_smul,
                  inv_mul_cancel₀ hr0.ne', one_smul, neg_smul, neg_add_cancel_left]
                exact euc2ProdToEuc4_euc4ToEuc2Prod z
              rwa [hleft, hleft] at hinv
            exact Subtype.ext (isEmbedding_handleToEuc4.injective h2)
        exact (hcont.isClosedEmbedding hinj).isEmbedding
      disjoint_obstacle := D.disc.disjoint_K.mono_left (by
        rintro _ ⟨p, rfl⟩; obtain ⟨q, hq, _, _⟩ := haff_handle p.1
        dsimp only; rw [hq, D.disc.extMap_eq]; exact ⟨q, rfl⟩) }
  have haff_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ (affDisc4D c r) z) := fun z => by
    have hinv : affDisc4D (-r⁻¹ • c) r⁻¹ ∘ affDisc4D c r = id := funext fun w => by
      change affDisc4D (-r⁻¹ • c) r⁻¹ (affDisc4D c r w) = w
      unfold affDisc4D
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4, smul_add, smul_smul,
        inv_mul_cancel₀ hr0.ne', one_smul, neg_smul, neg_add_cancel_left]
      exact euc2ProdToEuc4_euc4ToEuc2Prod w
    have hcomp : fderiv ℝ (affDisc4D (-r⁻¹ • c) r⁻¹) (affDisc4D c r z) ∘L fderiv ℝ (affDisc4D c r) z =
        ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z ((contDiff_affDisc4D _ _).differentiable (by simp) _)
        ((contDiff_affDisc4D _ _).differentiable (by simp) z), hinv, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ (affDisc4D c r) z) := fun a b hab => by
      have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, hab, hb]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let D_r : SmoothCap4D b_r :=
    { disc :=
        { framing := ⟨fun p => D.disc.extMap (affDisc4D c r (handleToEuc4 p)),
            D.disc.contMDiff_extMap.continuous.comp
              ((contDiff_affDisc4D c r).continuous.comp isEmbedding_handleToEuc4.continuous)⟩
          agrees_boundary := fun _ => rfl
          disjoint_K := D.disc.disjoint_K.mono_left (by
            rintro _ ⟨p, rfl⟩; obtain ⟨q, hq, _, _⟩ := haff_handle p
            change D.disc.extMap (affDisc4D c r (handleToEuc4 p)) ∈ _
            rw [hq, D.disc.extMap_eq]; exact ⟨q, rfl⟩)
          locally_injective := fun p => by
            obtain ⟨q, hq, _, _⟩ := haff_handle p
            obtain ⟨U, hU, hinj⟩ := D.disc.locally_injective q
            let g : StandardHandle → StandardHandle := fun x => (haff_handle x).choose
            have hg_eq : ∀ x, affDisc4D c r (handleToEuc4 x) = handleToEuc4 (g x) := fun x => (haff_handle x).choose_spec.1
            have hg_cont : Continuous g := by
              refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_
              · change Continuous (fun x : StandardHandle => (g x).1.1)
                have h1 : (fun x : StandardHandle => (g x).1.1) = fun x => c + r • x.1.1 :=
                  funext fun x => (haff_handle x).choose_spec.2.1
                rw [h1]; exact continuous_const.add ((continuous_const_smul r).comp
                  (continuous_subtype_val.comp continuous_fst))
              · change Continuous (fun x : StandardHandle => (g x).2)
                have h2 : (fun x : StandardHandle => (g x).2) = fun x => x.2 :=
                  funext fun x => (haff_handle x).choose_spec.2.2
                rw [h2]; exact continuous_snd
            have hg_inj : Function.Injective g := fun x₁ x₂ h => by
              have h1 := congrArg handleToEuc4 h; rw [← hg_eq, ← hg_eq] at h1
              have hleft : ∀ z : Euc4, affDisc4D (-r⁻¹ • c) r⁻¹ (affDisc4D c r z) = z := fun z => by
                unfold affDisc4D
                simp only [euc4ToEuc2Prod_euc2ProdToEuc4, smul_add, smul_smul,
                  inv_mul_cancel₀ hr0.ne', one_smul, neg_smul, neg_add_cancel_left]
                exact euc2ProdToEuc4_euc4ToEuc2Prod z
              have h2 := congrArg (affDisc4D (-r⁻¹ • c) r⁻¹) h1
              rw [hleft, hleft] at h2; exact isEmbedding_handleToEuc4.injective h2
            have hgp : g p = q := isEmbedding_handleToEuc4.injective ((hg_eq p).symm.trans hq)
            refine ⟨g ⁻¹' U, hg_cont.continuousAt.preimage_mem_nhds (hgp.symm ▸ hU), fun x hx y hy hEq => ?_⟩
            change D.disc.extMap (affDisc4D c r (handleToEuc4 x)) = D.disc.extMap (affDisc4D c r (handleToEuc4 y)) at hEq
            rw [hg_eq x, hg_eq y, D.disc.extMap_eq, D.disc.extMap_eq] at hEq
            exact hg_inj (hinj hx hy hEq)
          extMap := D.disc.extMap ∘ affDisc4D c r
          contMDiff_extMap := D.disc.contMDiff_extMap.comp (contDiff_affDisc4D c r).contMDiff
          extMap_eq := fun _ => rfl }
      bij_fderiv := fun p => by
        let z := handleToEuc4 p
        have hD_diff : DifferentiableAt ℝ (chartAt Euc4 (D.disc.extMap (affDisc4D c r z)) ∘ D.disc.extMap) (affDisc4D c r z) := by
          let e := chartAt Euc4 (D.disc.extMap (affDisc4D c r z))
          have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ D.disc.extMap) (affDisc4D c r z) :=
            ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _ D.disc.contMDiff_extMap.contMDiffAt
          exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
        change Function.Bijective (fderiv ℝ ((chartAt Euc4 (D.disc.extMap (affDisc4D c r z)) ∘ D.disc.extMap) ∘ affDisc4D c r) z)
        rw [fderiv_comp z hD_diff ((contDiff_affDisc4D c r).differentiable (by simp) z)]
        obtain ⟨q, hq, _, _⟩ := haff_handle p
        have hbijD : Function.Bijective (fderiv ℝ (chartAt Euc4 (D.disc.extMap (affDisc4D c r z)) ∘ D.disc.extMap) (affDisc4D c r z)) := by
          rw [hq]; exact D.bij_fderiv q
        exact hbijD.comp (haff_bij z)
      open_disj_bdy := by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
        exact Set.disjoint_left.mp hOpen_disj
          ⟨affDisc4D c r (handleToEuc4 p), ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
          ⟨affDisc4D c r (handleToEuc4 q.1), ⟨handleToEuc4 q.1, ⟨q.1, mem_sphere_zero_iff_norm.mp q.2, rfl⟩, rfl⟩, hq⟩ }
  exact ⟨b_r, ⟨D_r, fun _ => rfl, fun _ => rfl⟩⟩

/-- **Single-Ball Sub-Cap Glue (`SmoothCap4D.glueBallCapHalfThin`)**:
Glues a perturbed sub-cap `D_new : SmoothCap4D b_r` on `closedBall c (r_out / 2)` agreeing with
`D ∘ affDisc4D c (r_out / 2)` on `{r_col ≤ ‖u‖ ≤ 1}` into `D` via 4D open-overlap half-thinning,
fixing EVERY handle point outside `ball c r_out` identically! -/
theorem SmoothCap4D.glueBallCapHalfThin
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    {c : Euc2} {r_out r_col : ℝ} (hro0 : 0 < r_out) (hcr : ‖c‖ + r_out < 1) (hrcol : r_col < 1)
    {b_r : FramedDiskBoundary M K} (D_new : SmoothCap4D b_r)
    (hcol_eq : ∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ →
      D_new.disc.framing p = D.disc.extMap (affDisc4D c (r_out / 2) (handleToEuc4 p)))
    (hnew_bdy : Disjoint (D_new.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (Set.range b.map)) :
    ∃ D' : SmoothCap4D b,
      (∀ p : StandardHandle, r_out ≤ ‖(p.1 : Euc2) - c‖ → D'.disc.framing p = D.disc.framing p) ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc2) - c‖ < r_out / 2 →
        D'.disc.framing p ∈ D_new.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2}) ∧
      (∀ p : StandardHandle, r_out / 2 ≤ ‖(p.1 : Euc2) - c‖ → ‖(p.1 : Euc2) - c‖ < r_out →
        D'.disc.framing p ∈ D.disc.framing '' {q : StandardHandle | ‖(q.1 : Euc2) - c‖ < r_out}) ∧
      (∀ x : ClosedD2, ‖(x : Euc2) - c‖ < r_out / 2 →
        D'.disc.core x = D_new.disc.extMap (euc2ProdToEuc4 ((r_out / 2)⁻¹ • ((x : Euc2) - c), 0))) ∧
      (∀ x : ClosedD2, r_out / 2 ≤ ‖(x : Euc2) - c‖ → D'.disc.core x = D.disc.core x) ∧
      (∀ u : Euc2, ‖u - c‖ < r_out / 2 →
        discCoreMap4D D'.disc =ᶠ[𝓝 u] fun w => discCoreMap4D D_new.disc ((r_out / 2)⁻¹ • (w - c))) ∧
      (∀ u : Euc2, ‖u‖ ≤ 1 → (r_out / 2) * max 0 r_col < ‖u - c‖ →
        discCoreMap4D D'.disc =ᶠ[𝓝 u] discCoreMap4D D.disc) := by
  classical
  let r : ℝ := r_out / 2
  have hr0 : 0 < r := half_pos hro0
  let r_m : ℝ := (1 + max 0 r_col) / 2
  have hrm_gt : max 0 r_col < r_m := by
    have : max 0 r_col < 1 := max_lt zero_lt_one hrcol
    dsimp only [r_m]; linarith
  have hrm_lt1 : r_m < 1 := by
    have : max 0 r_col < 1 := max_lt zero_lt_one hrcol
    dsimp only [r_m]; linarith
  let D1 : SmoothCap4D b := D.thinOnDisjointBalls (fun _ : Fin 1 => c) (fun _ => r_out)
    (fun _ => hro0) (fun _ => hcr) (fun i j h => absurd (Subsingleton.elim i j) h)
    (ρ := 1 / 2) (by norm_num) (by norm_num)
  let affInv : Euc4 → Euc4 := affDisc4D (-r⁻¹ • c) r⁻¹
  have haff_inv : ∀ z : Euc4, affDisc4D c r (affInv z) = z := fun z => by
    unfold affInv; unfold affDisc4D
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, smul_add, smul_smul,
      mul_neg, mul_inv_cancel₀ hr0.ne', one_smul, neg_one_smul, add_neg_cancel_left]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have haffInv_fst : ∀ z : Euc4, (euc4ToEuc2Prod (affInv z)).1 = r⁻¹ • ((euc4ToEuc2Prod z).1 - c) := fun z => by
    unfold affInv affDisc4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_sub, sub_eq_add_neg, add_comm, neg_smul]
  have haffInv_snd : ∀ z : Euc4, (euc4ToEuc2Prod (affInv z)).2 = (euc4ToEuc2Prod z).2 := fun z => by
    unfold affInv affDisc4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have haffInv_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (affInv z)).1‖ = r⁻¹ * ‖(euc4ToEuc2Prod z).1 - c‖ := fun z => by
    rw [haffInv_fst, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0]
  let gIn : Euc4 → Euc4 := fun z => scaleV4D (1 / 2) (affInv z)
  have hgIn_cd : ContDiff ℝ ∞ gIn := (contDiff_scaleV4D (1 / 2)).comp (contDiff_affDisc4D _ _)
  have hgIn_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ gIn z) := fun z => by
    have hinv : (fun w => affDisc4D c r (scaleV4D 2 w)) ∘ gIn = id := funext fun w => by
      change affDisc4D c r (scaleV4D 2 (scaleV4D (1 / 2) (affInv w))) = w
      have hsc : scaleV4D 2 (scaleV4D (1 / 2) (affInv w)) = affInv w := by
        unfold scaleV4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]; norm_num
      rw [hsc, haff_inv]
    have hcd_inv : ContDiff ℝ ∞ (fun w => affDisc4D c r (scaleV4D 2 w)) :=
      (contDiff_affDisc4D c r).comp (contDiff_scaleV4D 2)
    have hcomp : fderiv ℝ (fun w => affDisc4D c r (scaleV4D 2 w)) (gIn z) ∘L fderiv ℝ gIn z =
        ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hcd_inv.differentiable (by simp) _) (hgIn_cd.differentiable (by simp) z),
        hinv, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ gIn z) := fun a b hab => by
      have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, hab, hb]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hoverlap : ∀ z : Euc4, r * max 0 r_col ≤ ‖(euc4ToEuc2Prod z).1 - c‖ →
      ‖(euc4ToEuc2Prod z).1 - c‖ ≤ r → ‖(euc4ToEuc2Prod z).2‖ < 3 / 2 →
      D_new.disc.extMap (gIn z) = D1.disc.extMap z := fun z hlo hhi hv => by
    have hu1 : ‖(euc4ToEuc2Prod (gIn z)).1‖ ≤ 1 := by
      change ‖(euc4ToEuc2Prod (scaleV4D (1 / 2) (affInv z))).1‖ ≤ 1
      rw [scaleV4D, euc4ToEuc2Prod_euc2ProdToEuc4, haffInv_norm, inv_mul_le_iff₀ hr0, mul_one]; exact hhi
    have hu_col : r_col ≤ ‖(euc4ToEuc2Prod (gIn z)).1‖ := by
      change r_col ≤ ‖(euc4ToEuc2Prod (scaleV4D (1 / 2) (affInv z))).1‖
      rw [scaleV4D, euc4ToEuc2Prod_euc2ProdToEuc4, haffInv_norm, le_inv_mul_iff₀ hr0]
      exact (mul_le_mul_of_nonneg_left (le_max_right 0 r_col) hr0.le).trans hlo
    have hv1 : ‖(euc4ToEuc2Prod (gIn z)).2‖ ≤ 1 := by
      change ‖(euc4ToEuc2Prod (scaleV4D (1 / 2) (affInv z))).2‖ ≤ 1
      rw [scaleV4D, euc4ToEuc2Prod_euc2ProdToEuc4, haffInv_snd, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    let q : StandardHandle := (⟨(euc4ToEuc2Prod (gIn z)).1, mem_closedBall_zero_iff.mpr hu1⟩,
      ⟨(euc4ToEuc2Prod (gIn z)).2, mem_closedBall_zero_iff.mpr hv1⟩)
    have hq_eq : handleToEuc4 q = gIn z := euc2ProdToEuc4_euc4ToEuc2Prod (gIn z)
    rw [← hq_eq, D_new.disc.extMap_eq q, hcol_eq q hu_col, hq_eq]
    have harg : affDisc4D c r (gIn z) = scaleV4D (1 / 2) z := by
      have hcomm : affDisc4D c r (scaleV4D (1 / 2) (affInv z)) = scaleV4D (1 / 2) (affDisc4D c r (affInv z)) := by
        unfold affDisc4D scaleV4D; simp [euc4ToEuc2Prod_euc2ProdToEuc4]
      change affDisc4D c r (scaleV4D (1 / 2) (affInv z)) = _
      rw [hcomm, haff_inv]
    rw [harg]
    exact (D.thinOnDisjointBalls_ext_inside (fun _ : Fin 1 => c) (fun _ => r_out) _ _ _ _ _ (i₀ := 0) z hhi).symm
  let U_ext : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < 3 / 2}
  have hUext_open : IsOpen U_ext := isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const
  have hUext_sub : handleToEuc4 '' Set.univ ⊆ U_ext := by
    rintro _ ⟨p, -, rfl⟩
    change ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ < 3 / 2
    rw [euc4ToEuc2Prod_handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p.2.2]
  let F_loc : Euc4 → M := fun z =>
    if ‖(euc4ToEuc2Prod z).1 - c‖ < r * r_m then D_new.disc.extMap (gIn z) else D1.disc.extMap z
  have hFloc_in : ∀ z ∈ U_ext, ‖(euc4ToEuc2Prod z).1 - c‖ < r → F_loc z = D_new.disc.extMap (gIn z) := fun z hz hlt => by
    dsimp only [F_loc]; split_ifs with h
    · rfl
    · push Not at h
      exact (hoverlap z ((mul_le_mul_of_nonneg_left hrm_gt.le hr0.le).trans h) hlt.le hz).symm
  have hFloc_out : ∀ z ∈ U_ext, r * max 0 r_col < ‖(euc4ToEuc2Prod z).1 - c‖ → F_loc z = D1.disc.extMap z := fun z hz hgt => by
    dsimp only [F_loc]; split_ifs with h
    · exact hoverlap z hgt.le (h.le.trans (by nlinarith)) hz
    · rfl
  have hFloc_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_loc U_ext := by
    intro z hz
    by_cases hlt : ‖(euc4ToEuc2Prod z).1 - c‖ < r
    · have hO : IsOpen (U_ext ∩ {w : Euc4 | ‖(euc4ToEuc2Prod w).1 - c‖ < r}) :=
        hUext_open.inter (isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const)
      have hev : F_loc =ᶠ[𝓝 z] (D_new.disc.extMap ∘ gIn) :=
        Filter.eventually_of_mem (hO.mem_nhds ⟨hz, hlt⟩) fun w hw => hFloc_in w hw.1 hw.2
      exact ((D_new.disc.contMDiff_extMap.comp hgIn_cd.contMDiff).contMDiffAt.congr_of_eventuallyEq hev).contMDiffWithinAt
    · push Not at hlt
      have hgt : r * max 0 r_col < ‖(euc4ToEuc2Prod z).1 - c‖ := by
        have : max 0 r_col < 1 := max_lt zero_lt_one hrcol; nlinarith
      have hO : IsOpen (U_ext ∩ {w : Euc4 | r * max 0 r_col < ‖(euc4ToEuc2Prod w).1 - c‖}) :=
        hUext_open.inter (isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm)
      have hev : F_loc =ᶠ[𝓝 z] D1.disc.extMap :=
        Filter.eventually_of_mem (hO.mem_nhds ⟨hz, hgt⟩) fun w hw => hFloc_out w hw.1 hw.2
      exact (D1.disc.contMDiff_extMap.contMDiffAt.congr_of_eventuallyEq hev).contMDiffWithinAt
  obtain ⟨F_ext, hFext_cd, hFext_ev, hFext_eq⟩ :=
    extend_contMDiffOn_standardHandle_to_euc4 hUext_open hUext_sub hFloc_cd
  have hFext_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_ext (handleToEuc4 p)) ∘ F_ext) (handleToEuc4 p)) := fun p => by
    let z := handleToEuc4 p
    have hzU : z ∈ U_ext := hUext_sub ⟨p, trivial, rfl⟩
    have hev0 : F_ext =ᶠ[𝓝 z] F_loc := hFext_ev z ⟨p, trivial, rfl⟩
    by_cases hlt : ‖(euc4ToEuc2Prod z).1 - c‖ < r
    · have hO : IsOpen (U_ext ∩ {w : Euc4 | ‖(euc4ToEuc2Prod w).1 - c‖ < r}) :=
        hUext_open.inter (isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const)
      have hFz : F_ext z = D_new.disc.extMap (gIn z) := (hFext_eq p).trans (hFloc_in z hzU hlt)
      have hev : (chartAt Euc4 (F_ext z) ∘ F_ext) =ᶠ[𝓝 z]
          ((chartAt Euc4 (D_new.disc.extMap (gIn z)) ∘ D_new.disc.extMap) ∘ gIn) := by
        rw [hFz]
        filter_upwards [hev0, hO.mem_nhds ⟨hzU, hlt⟩] with w hw1 hw2
        simp only [Function.comp_def, hw1, hFloc_in w hw2.1 hw2.2]
      have hq_u : ‖(euc4ToEuc2Prod (gIn z)).1‖ ≤ 1 := by
        change ‖(euc4ToEuc2Prod (scaleV4D (1 / 2) (affInv z))).1‖ ≤ 1
        rw [scaleV4D, euc4ToEuc2Prod_euc2ProdToEuc4, haffInv_norm, inv_mul_le_iff₀ hr0, mul_one]; exact hlt.le
      have hq_v : ‖(euc4ToEuc2Prod (gIn z)).2‖ ≤ 1 := by
        change ‖(euc4ToEuc2Prod (scaleV4D (1 / 2) (affInv z))).2‖ ≤ 1
        rw [scaleV4D, euc4ToEuc2Prod_euc2ProdToEuc4, haffInv_snd, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hz2 : ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := by
          dsimp only [z]; rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2
        linarith
      let q : StandardHandle := (⟨(euc4ToEuc2Prod (gIn z)).1, mem_closedBall_zero_iff.mpr hq_u⟩,
        ⟨(euc4ToEuc2Prod (gIn z)).2, mem_closedBall_zero_iff.mpr hq_v⟩)
      have hq_eq : handleToEuc4 q = gIn z := euc2ProdToEuc4_euc4ToEuc2Prod (gIn z)
      have hDn_diff : DifferentiableAt ℝ (chartAt Euc4 (D_new.disc.extMap (gIn z)) ∘ D_new.disc.extMap) (gIn z) := by
        let e := chartAt Euc4 (D_new.disc.extMap (gIn z))
        have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ D_new.disc.extMap) (gIn z) :=
          ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _ D_new.disc.contMDiff_extMap.contMDiffAt
        exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
      rw [hev.fderiv_eq, fderiv_comp z hDn_diff (hgIn_cd.differentiable (by simp) z)]
      have hbijDn : Function.Bijective (fderiv ℝ (chartAt Euc4 (D_new.disc.extMap (gIn z)) ∘ D_new.disc.extMap) (gIn z)) := by
        rw [← hq_eq]; exact D_new.bij_fderiv q
      exact hbijDn.comp (hgIn_bij z)
    · push Not at hlt
      have hgt : r * max 0 r_col < ‖(euc4ToEuc2Prod z).1 - c‖ := by
        have : max 0 r_col < 1 := max_lt zero_lt_one hrcol; nlinarith
      have hO : IsOpen (U_ext ∩ {w : Euc4 | r * max 0 r_col < ‖(euc4ToEuc2Prod w).1 - c‖}) :=
        hUext_open.inter (isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm)
      have hFz : F_ext z = D1.disc.extMap z := (hFext_eq p).trans (hFloc_out z hzU hgt)
      have hev : (chartAt Euc4 (F_ext z) ∘ F_ext) =ᶠ[𝓝 z]
          (chartAt Euc4 (D1.disc.extMap z) ∘ D1.disc.extMap) := by
        rw [hFz]
        filter_upwards [hev0, hO.mem_nhds ⟨hzU, hgt⟩] with w hw1 hw2
        simp only [Function.comp_def, hw1, hFloc_out w hw2.1 hw2.2]
      rw [hev.fderiv_eq]; exact D1.bij_fderiv p
  have hFext_mem_in : ∀ p : StandardHandle, ‖(p.1 : Euc2) - c‖ < r →
      F_ext (handleToEuc4 p) ∈ D_new.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} := fun p hlt => by
    rw [hFext_eq p, hFloc_in _ (hUext_sub ⟨p, trivial, rfl⟩) (by simpa [euc4ToEuc2Prod_handleToEuc4] using hlt)]
    have hu_lt : ‖(euc4ToEuc2Prod (gIn (handleToEuc4 p))).1‖ < 1 := by
      change ‖(euc4ToEuc2Prod (scaleV4D (1 / 2) (affInv (handleToEuc4 p)))).1‖ < 1
      rw [scaleV4D, euc4ToEuc2Prod_euc2ProdToEuc4, haffInv_norm, euc4ToEuc2Prod_handleToEuc4,
        inv_mul_lt_iff₀ hr0, mul_one]; exact hlt
    have hv_le : ‖(euc4ToEuc2Prod (gIn (handleToEuc4 p))).2‖ ≤ 1 := by
      change ‖(euc4ToEuc2Prod (scaleV4D (1 / 2) (affInv (handleToEuc4 p)))).2‖ ≤ 1
      rw [scaleV4D, euc4ToEuc2Prod_euc2ProdToEuc4, haffInv_snd, euc4ToEuc2Prod_handleToEuc4,
        norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [mem_closedBall_zero_iff.mp p.2.2]
    let q : StandardHandle := (⟨(euc4ToEuc2Prod (gIn (handleToEuc4 p))).1, mem_closedBall_zero_iff.mpr hu_lt.le⟩,
      ⟨(euc4ToEuc2Prod (gIn (handleToEuc4 p))).2, mem_closedBall_zero_iff.mpr hv_le⟩)
    refine ⟨q, mem_ball_zero_iff.mpr hu_lt, ?_⟩
    rw [← D_new.disc.extMap_eq q]; exact congrArg D_new.disc.extMap (euc2ProdToEuc4_euc4ToEuc2Prod _)
  have hFext_eq_D1_ge : ∀ p : StandardHandle, r ≤ ‖(p.1 : Euc2) - c‖ →
      F_ext (handleToEuc4 p) = D1.disc.framing p := fun p hge => by
    have hgt : r * max 0 r_col < ‖(p.1 : Euc2) - c‖ := by
      have : max 0 r_col < 1 := max_lt zero_lt_one hrcol; nlinarith
    rw [hFext_eq p, hFloc_out _ (hUext_sub ⟨p, trivial, rfl⟩) (by simpa [euc4ToEuc2Prod_handleToEuc4] using hgt),
      D1.disc.extMap_eq p]
  let D' : SmoothCap4D b :=
    { disc :=
        { framing := ⟨fun p => F_ext (handleToEuc4 p), hFext_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
          agrees_boundary := fun p => by
            have hge : r ≤ ‖(p.1.1 : Euc2) - c‖ := by
              have h1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
              have htr := norm_sub_norm_le (p.1.1 : Euc2) c; dsimp only [r]; linarith
            change F_ext (handleToEuc4 p.1) = b.map p
            rw [hFext_eq_D1_ge p.1 hge]; exact D1.disc.agrees_boundary p
          disjoint_K := by
            rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
            change F_ext (handleToEuc4 p) ∈ K at hK
            by_cases hlt : ‖(p.1 : Euc2) - c‖ < r
            · exact Set.disjoint_left.mp D_new.disc.disjoint_K
                (image_subset_range _ _ (hFext_mem_in p hlt)) hK
            · rw [show F_ext (handleToEuc4 p) = D1.disc.framing p from hFext_eq_D1_ge p (not_lt.mp hlt)] at hK
              exact Set.disjoint_left.mp D1.disc.disjoint_K ⟨p, rfl⟩ hK
          locally_injective := fun p => by
            let e := chartAt Euc4 (F_ext (handleToEuc4 p))
            have hcd : ContDiffAt ℝ ∞ (e ∘ F_ext) (handleToEuc4 p) :=
              contMDiffAt_iff_contDiffAt.mp <|
                ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
                  (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _ hFext_cd.contMDiffAt
            have hsf := hcd.hasStrictFDerivAt_fderiv (by simp)
            let cle := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ F_ext) (handleToEuc4 p))
              (LinearMap.ker_eq_bot.mpr (hFext_bij p).1) (LinearMap.range_eq_top.mpr (hFext_bij p).2)
            have hsf' : HasStrictFDerivAt (e ∘ F_ext) (cle.toContinuousLinearMap : Euc4 →L[ℝ] Euc4) (handleToEuc4 p) := hsf
            let ph := hsf'.toOpenPartialHomeomorph (e ∘ F_ext)
            have hU_open : IsOpen (handleToEuc4 ⁻¹' ph.source) := ph.open_source.preimage isEmbedding_handleToEuc4.continuous
            refine ⟨handleToEuc4 ⁻¹' ph.source, hU_open.mem_nhds hsf'.mem_toOpenPartialHomeomorph_source,
              fun x hx y hy hEq => ?_⟩
            exact isEmbedding_handleToEuc4.injective (ph.injOn hx hy (congrArg e hEq))
          extMap := F_ext
          contMDiff_extMap := hFext_cd
          extMap_eq := fun _ => rfl }
      bij_fderiv := hFext_bij
      open_disj_bdy := by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hb
        change F_ext (handleToEuc4 p) ∈ Set.range b.map at hb
        by_cases hlt : ‖(p.1 : Euc2) - c‖ < r
        · exact Set.disjoint_left.mp hnew_bdy (hFext_mem_in p hlt) hb
        · rw [show F_ext (handleToEuc4 p) = D1.disc.framing p from hFext_eq_D1_ge p (not_lt.mp hlt)] at hb
          exact Set.disjoint_left.mp D1.open_disj_bdy ⟨p, hp, rfl⟩ hb }
  refine ⟨D', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hge
    change F_ext (handleToEuc4 p) = D.disc.framing p
    rw [hFext_eq_D1_ge p (by dsimp only [r]; linarith)]
    exact D.thinOnDisjointBalls_eq_outside (fun _ : Fin 1 => c) (fun _ => r_out) _ _ _ _ _ p (fun _ => hge)
  · intro p hlt
    exact hFext_mem_in p hlt
  · intro p hge hlt
    change F_ext (handleToEuc4 p) ∈ _
    rw [hFext_eq_D1_ge p hge]
    let s : ℝ := v2AsmMultiBallScale (fun _ : Fin 1 => c) (fun _ => r_out) (1 / 2) p.1.1
    have hs0 : 0 ≤ s := le_trans (by norm_num) (v2AsmMultiBallScale_bounds (fun _ => hro0)
      (fun i j h => absurd (Subsingleton.elim i j) h) (by norm_num) _).1
    have hs1 : s ≤ 1 := (v2AsmMultiBallScale_bounds (fun _ => hro0)
      (fun i j h => absurd (Subsingleton.elim i j) h) (by norm_num) _).2
    exact ⟨(p.1, ⟨s • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]; nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩), hlt, rfl⟩
  · intro x hlt
    let p : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    change F_ext (handleToEuc4 p) = _
    rw [hFext_eq p, hFloc_in _ (hUext_sub ⟨p, trivial, rfl⟩) (by simpa [p, euc4ToEuc2Prod_handleToEuc4] using hlt)]
    congr 1; unfold gIn scaleV4D affInv affDisc4D; dsimp only [r]
    simp [p, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, sub_eq_add_neg, add_comm, neg_smul]
  · intro x hge
    let p : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    change F_ext (handleToEuc4 p) = D.disc.core x
    rw [hFext_eq_D1_ge p hge]
    exact D.thinOnDisjointBalls_core (fun _ : Fin 1 => c) (fun _ => r_out)
      (fun _ => hro0) (fun _ => hcr) (fun i j h => absurd (Subsingleton.elim i j) h)
      (by norm_num) (by norm_num) x
  · intro u hlt
    have hu_in : ‖u‖ < 1 := by
      have htr := norm_add_le (u - c) c; rw [sub_add_cancel] at htr; linarith
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_in.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hO : IsOpen {w : Euc2 | ‖w - c‖ < r} := isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
    have h1 : ∀ᶠ w in 𝓝 u, F_ext (euc2ProdToEuc4 (w, 0)) = F_loc (euc2ProdToEuc4 (w, 0)) :=
      (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.eventually
        (hFext_ev (handleToEuc4 p) ⟨p, trivial, rfl⟩)
    filter_upwards [h1, hO.mem_nhds hlt] with w hw1 hw2
    change F_ext (euc2ProdToEuc4 (w, 0)) = D_new.disc.extMap (euc2ProdToEuc4 (r⁻¹ • (w - c), 0))
    rw [hw1, hFloc_in _ (by simp [U_ext, euc4ToEuc2Prod_euc2ProdToEuc4]) (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hw2)]
    congr 1; unfold gIn scaleV4D affInv affDisc4D
    simp [euc4ToEuc2Prod_euc2ProdToEuc4, sub_eq_add_neg, add_comm, neg_smul]
  · intro u hu1 hgt
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hO : IsOpen {w : Euc2 | r * max 0 r_col < ‖w - c‖} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    have h1 : ∀ᶠ w in 𝓝 u, F_ext (euc2ProdToEuc4 (w, 0)) = F_loc (euc2ProdToEuc4 (w, 0)) :=
      (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.eventually
        (hFext_ev (handleToEuc4 p) ⟨p, trivial, rfl⟩)
    filter_upwards [h1, hO.mem_nhds hgt] with w hw1 hw2
    change F_ext (euc2ProdToEuc4 (w, 0)) = D.disc.extMap (euc2ProdToEuc4 (w, 0))
    rw [hw1, hFloc_out _ (by simp [U_ext, euc4ToEuc2Prod_euc2ProdToEuc4]) (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hw2)]
    exact congrFun (D.thinOnDisjointBalls_coreMap _ _ _ _ _ _ _) w

/-- Helper: `IsManifoldTransverseAt 4` is preserved under local `EventuallyEq` of both maps. -/
lemma isManifoldTransverseAt_congr_eventuallyEq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {α α' β β' : Euc2 → M} {x y : Euc2}
    (hα : α =ᶠ[𝓝 x] α') (hβ : β =ᶠ[𝓝 y] β')
    (htr : IsManifoldTransverseAt 4 α β x y) :
    IsManifoldTransverseAt 4 α' β' x y := by
  intro hEq'
  have hx : α x = α' x := hα.self_of_nhds
  have hy : β y = β' y := hβ.self_of_nhds
  have hEq : α x = β y := hx.trans (hEq'.trans hy.symm)
  have h := htr hEq
  have hfa : fderiv ℝ (chartAt Euc4 (α x) ∘ α) x = fderiv ℝ (chartAt Euc4 (α' x) ∘ α') x := by
    rw [← hx]; exact (hα.fun_comp (chartAt Euc4 (α x))).fderiv_eq
  have hfb : fderiv ℝ (chartAt Euc4 (α x) ∘ β) y = fderiv ℝ (chartAt Euc4 (α' x) ∘ β') y := by
    rw [← hx]; exact (hβ.fun_comp (chartAt Euc4 (α x))).fderiv_eq
  change LinearMap.range (fderiv ℝ (chartAt Euc4 (α' x) ∘ α') x).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (chartAt Euc4 (α' x) ∘ β') y).toLinearMap = ⊤
  rwa [← hfa, ← hfb]

/-- Helper: precomposing `α` with an invertible affine scaling `w ↦ r⁻¹ • (w - c)` preserves
`IsManifoldTransverseAt 4` (with `r > 0`). -/
lemma isManifoldTransverseAt_comp_affInv_left
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {α β : Euc2 → M} {c x y : Euc2} {r : ℝ} (hr0 : 0 < r)
    (hα_cd : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ α)
    (htr : IsManifoldTransverseAt 4 α β (r⁻¹ • (x - c)) y) :
    IsManifoldTransverseAt 4 (fun w => α (r⁻¹ • (w - c))) β x y := by
  intro hEq
  have h := htr hEq
  let e := chartAt Euc4 (α (r⁻¹ • (x - c)))
  have hcd : ContDiffAt ℝ ∞ (e ∘ α) (r⁻¹ • (x - c)) :=
    contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _ hα_cd.contMDiffAt
  have haff : (fun w : Euc2 => r⁻¹ • (w - c)) = fun w => (r⁻¹ • ContinuousLinearMap.id ℝ Euc2) w + (-(r⁻¹ • c)) := by
    funext w; simp [sub_eq_add_neg]
  have hfd_aff : fderiv ℝ (fun w : Euc2 => r⁻¹ • (w - c)) x = r⁻¹ • ContinuousLinearMap.id ℝ Euc2 := by
    rw [haff, fderiv_add_const, ContinuousLinearMap.fderiv]
  have hfd : fderiv ℝ (e ∘ fun w => α (r⁻¹ • (w - c))) x =
      (fderiv ℝ (e ∘ α) (r⁻¹ • (x - c))).comp (r⁻¹ • ContinuousLinearMap.id ℝ Euc2) := by
    have hdiff : DifferentiableAt ℝ (fun w : Euc2 => r⁻¹ • (w - c)) x := by
      rw [haff]; exact ((r⁻¹ • ContinuousLinearMap.id ℝ Euc2).differentiableAt).add_const _
    rw [← hfd_aff]
    exact fderiv_comp x (hcd.differentiableAt (by simp)) hdiff
  have hrng : LinearMap.range (fderiv ℝ (e ∘ fun w => α (r⁻¹ • (w - c))) x).toLinearMap =
      LinearMap.range (fderiv ℝ (e ∘ α) (r⁻¹ • (x - c))).toLinearMap := by
    rw [hfd]; ext v; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply]
    constructor
    · rintro ⟨w, rfl⟩; exact ⟨r⁻¹ • w, rfl⟩
    · rintro ⟨w, rfl⟩; exact ⟨r • w, by rw [smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]⟩
  change LinearMap.range (fderiv ℝ (e ∘ fun w => α (r⁻¹ • (w - c))) x).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (e ∘ β) y).toLinearMap = ⊤
  rwa [hrng]

/-- Helper: symmetry of `IsManifoldTransverseAt 4`. -/
lemma isManifoldTransverseAt_symm_local
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {α β : Euc2 → M} {x y : Euc2}
    (htr : IsManifoldTransverseAt 4 α β x y) :
    IsManifoldTransverseAt 4 β α y x := by
  intro hEq
  have h := htr hEq.symm
  change LinearMap.range (fderiv ℝ (chartAt Euc4 (β y) ∘ β) y).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (chartAt Euc4 (β y) ∘ α) x).toLinearMap = ⊤
  rw [sup_comm, hEq]; exact h

/-- **Local Sub-Cap Self-Transversality Perturbation (`v2Asm_localBalls_selfTransverse`)**:
Given `D : SmoothCap4D b`, pairwise disjoint interior balls `ball (c i) (r i) ⊂ OpenD2` (`i : Fin m`),
and open room `V_mod` (disjoint from `K ∪ range b.map`) such that:
- `D` maps every `ball (c i) (r i) × D²` into `V_mod`,
- `D` is ALREADY self-transverse on `{x | ∀ i, r i / 2 ≤ ‖x - c i‖}`,
- On each boundary sphere `sphere (c i) (r i / 2) × D²`, `D` is injective and disjoint from
  `D.disc.core '' (ClosedD2 \ sphere (c i) (r i / 2))`,
- Each closed buffer annulus `{r i / 2 ≤ ‖p.1 - c i‖ ≤ 3 * r i / 4} × D²` is mapped disjointly from
  every inner ball `{‖q.1 - c j‖ < r j / 2} × D²`,
perturbs `D` strictly inside `⋃ i, ball (c i) (r i)` (fixing EVERY point outside `⋃ i, ball (c i) (r i)`
identically and keeping every modified point inside `V_mod`!) into a `D' : SmoothCap4D b` that is
**self-transverse everywhere on `ClosedD2`**! -/
theorem v2Asm_localBalls_selfTransverse
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    {m : ℕ} (c : Fin m → Euc2) (r : Fin m → ℝ)
    (hr0 : ∀ i, 0 < r i) (hc_in : ∀ i, ‖c i‖ + r i < 1)
    (hc_disj : Pairwise fun i j => r i + r j < ‖c i - c j‖)
    (V_mod : Set M) (hVmod_open : IsOpen V_mod)
    (hVmod_K : Disjoint V_mod K) (hVmod_bdy : Disjoint V_mod (Set.range b.map))
    (hD_balls_V : ∀ i (p : StandardHandle), ‖(p.1 : Euc2) - c i‖ < r i → D.disc.framing p ∈ V_mod)
    (hD_out_tr : ∀ x y : ClosedD2, x ≠ y →
      (∀ i, r i / 2 ≤ ‖(x : Euc2) - c i‖) → (∀ i, r i / 2 ≤ ‖(y : Euc2) - c i‖) →
      IsManifoldTransverseAt 4 (discCoreMap4D D.disc) (discCoreMap4D D.disc) x.1 y.1)
    (hSph_inj : ∀ i, Set.InjOn D.disc.extMap
      (affDisc4D (c i) (r i / 2) '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1})))
    (hSph_disj_core : ∀ i (p : StandardHandle), ‖(p.1 : Euc2) - c i‖ = r i / 2 →
      ∀ x : ClosedD2, ‖(x : Euc2) - c i‖ ≠ r i / 2 → D.disc.framing p ≠ D.disc.core x)
    (hAnn_disj_balls : ∀ i j (p : StandardHandle),
      r i / 2 ≤ ‖(p.1 : Euc2) - c i‖ → ‖(p.1 : Euc2) - c i‖ ≤ 3 * r i / 4 →
      ∀ q : StandardHandle, ‖(q.1 : Euc2) - c j‖ < r j / 2 → D.disc.framing p ≠ D.disc.framing q) :
    ∃ D' : SmoothCap4D b,
      (∀ p : StandardHandle, (∀ i, r i ≤ ‖(p.1 : Euc2) - c i‖) → D'.disc.framing p = D.disc.framing p) ∧
      (∀ p : StandardHandle, (∃ i, ‖(p.1 : Euc2) - c i‖ < r i) → D'.disc.framing p ∈ V_mod) ∧
      (∀ x y : ClosedD2, x ≠ y →
        IsManifoldTransverseAt 4 (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) x.1 y.1) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace StandardHandle := inferInstance
  -- Closed union of all buffer annuli `Ann i := D '' ({r i / 2 ≤ ‖p.1 - c i‖ ≤ 3 * r i / 4} × ClosedD2)`.
  let Ann (i : Fin m) : Set M :=
    D.disc.framing '' {p : StandardHandle | r i / 2 ≤ ‖(p.1 : Euc2) - c i‖ ∧ ‖(p.1 : Euc2) - c i‖ ≤ 3 * r i / 4}
  have hAnn_cl : ∀ i, IsClosed (Ann i) := fun i =>
    (((isClosed_le continuous_const ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm).inter
      (isClosed_le ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm continuous_const)).isCompact.image
      D.disc.framing.continuous).isClosed
  let A_all : Set M := ⋃ i : Fin m, Ann i
  have hAall_cl : IsClosed A_all := isClosed_iUnion_of_finite hAnn_cl
  let V_use : Set M := V_mod ∩ A_allᶜ
  have hVuse_open : IsOpen V_use := hVmod_open.inter hAall_cl.isOpen_compl
  have hVuse_sub : V_use ⊆ V_mod := inter_subset_left
  -- Helper: separation between distinct balls
  have hball_sep : ∀ {i j : Fin m}, i ≠ j → ∀ {u : Euc2}, ‖u - c i‖ < r i → r j ≤ ‖u - c j‖ := fun {i j} hne u hu => by
    have hsep := hc_disj hne
    have htri : ‖c i - c j‖ ≤ ‖u - c i‖ + ‖u - c j‖ := by
      have h1 : c i - c j = -(u - c i) + (u - c j) := by abel
      rw [h1]; exact (norm_add_le _ _).trans (by rw [norm_neg])
    linarith
  -- Induct on `k ≤ m`: balls `0..k-1` have been perturbed to be self-transverse and transverse to the rest!
  have hind : ∀ k : ℕ, k ≤ m →
      ∃ Dk : SmoothCap4D b,
        (∀ p : StandardHandle, (∀ i : Fin m, i.1 < k → r i ≤ ‖(p.1 : Euc2) - c i‖) →
          Dk.disc.framing p = D.disc.framing p) ∧
        (∀ x : ClosedD2, (∀ i : Fin m, i.1 < k → r i / 2 ≤ ‖(x : Euc2) - c i‖) →
          Dk.disc.core x = D.disc.core x) ∧
        (∀ i (p : StandardHandle), ‖(p.1 : Euc2) - c i‖ < r i → Dk.disc.framing p ∈ V_mod) ∧
        (∀ i (p : StandardHandle), ‖(p.1 : Euc2) - c i‖ < r i / 2 → Dk.disc.framing p ∈ V_use) ∧
        (∀ x y : ClosedD2, x ≠ y →
          ((∃ i : Fin m, i.1 < k ∧ ‖(x : Euc2) - c i‖ < r i / 2) ∨
           (∀ i : Fin m, r i / 2 ≤ ‖(x : Euc2) - c i‖)) →
          ((∃ i : Fin m, i.1 < k ∧ ‖(y : Euc2) - c i‖ < r i / 2) ∨
           (∀ i : Fin m, r i / 2 ≤ ‖(y : Euc2) - c i‖)) →
          IsManifoldTransverseAt 4 (discCoreMap4D Dk.disc) (discCoreMap4D Dk.disc) x.1 y.1) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨D, fun _ _ => rfl, fun _ _ => rfl, hD_balls_V,
        fun i p hp => ⟨hD_balls_V i p (by linarith [hr0 i]), ?_⟩, ?_⟩
      · intro hA; rcases mem_iUnion.mp hA with ⟨j, q, ⟨hq1, hq2⟩, hEq⟩
        exact hAnn_disj_balls j i q hq1 hq2 p hp hEq
      · intro x y hxy hx hy
        rcases hx with ⟨i, hi, _⟩ | hx; · exact absurd hi (Nat.not_lt_zero _)
        rcases hy with ⟨i, hi, _⟩ | hy; · exact absurd hi (Nat.not_lt_zero _)
        exact hD_out_tr x y hxy hx hy
    | succ k ih =>
      intro hkm
      obtain ⟨Dk, hDk_out, hDk_core_out, hDk_V, hDk_Vuse, hDk_tr⟩ := ih (Nat.le_of_succ_le hkm)
      let i₀ : Fin m := ⟨k, hkm⟩
      have hDk_eq_i0 : ∀ p : StandardHandle, ‖(p.1 : Euc2) - c i₀‖ < r i₀ →
          Dk.disc.framing p = D.disc.framing p := fun p hp =>
        hDk_out p fun j hj => hball_sep (fun h => ne_of_lt hj (congrArg Fin.val h).symm) hp
      have haff_in_ball : ∀ p : StandardHandle,
          ∃ q : StandardHandle, affDisc4D (c i₀) (r i₀ / 2) (handleToEuc4 p) = handleToEuc4 q ∧
            ‖(q.1 : Euc2) - c i₀‖ = (r i₀ / 2) * ‖(p.1 : Euc2)‖ := fun p => by
        have hnorm : ‖c i₀ + (r i₀ / 2) • (p.1 : Euc2)‖ < 1 := by
          calc ‖c i₀ + (r i₀ / 2) • (p.1 : Euc2)‖ ≤ ‖c i₀‖ + ‖(r i₀ / 2) • (p.1 : Euc2)‖ := norm_add_le _ _
            _ = ‖c i₀‖ + (r i₀ / 2) * ‖(p.1 : Euc2)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos (hr0 i₀))]
            _ ≤ ‖c i₀‖ + r i₀ / 2 := by nlinarith [mem_closedBall_zero_iff.mp p.1.2, hr0 i₀]
            _ < 1 := by linarith [hc_in i₀, hr0 i₀]
        refine ⟨(⟨c i₀ + (r i₀ / 2) • (p.1 : Euc2), mem_closedBall_zero_iff.mpr hnorm.le⟩, p.2),
          by simp [affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4], ?_⟩
        change ‖c i₀ + (r i₀ / 2) • (p.1 : Euc2) - c i₀‖ = _
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos (hr0 i₀))]
      have hBdy_inj_k : Set.InjOn Dk.disc.extMap
          (affDisc4D (c i₀) (r i₀ / 2) '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1})) := by
        rintro _ ⟨_, ⟨p₁, hp₁, rfl⟩, rfl⟩ _ ⟨_, ⟨p₂, hp₂, rfl⟩, rfl⟩ hEq
        obtain ⟨q₁, hq₁, hqn₁⟩ := haff_in_ball p₁
        obtain ⟨q₂, hq₂, hqn₂⟩ := haff_in_ball p₂
        have he1 : Dk.disc.extMap (affDisc4D (c i₀) (r i₀ / 2) (handleToEuc4 p₁)) =
            D.disc.extMap (affDisc4D (c i₀) (r i₀ / 2) (handleToEuc4 p₁)) := by
          rw [hq₁, Dk.disc.extMap_eq, D.disc.extMap_eq]
          exact hDk_eq_i0 q₁ (by rw [hqn₁, hp₁, mul_one]; linarith [hr0 i₀])
        have he2 : Dk.disc.extMap (affDisc4D (c i₀) (r i₀ / 2) (handleToEuc4 p₂)) =
            D.disc.extMap (affDisc4D (c i₀) (r i₀ / 2) (handleToEuc4 p₂)) := by
          rw [hq₂, Dk.disc.extMap_eq, D.disc.extMap_eq]
          exact hDk_eq_i0 q₂ (by rw [hqn₂, hp₂, mul_one]; linarith [hr0 i₀])
        rw [he1, he2] at hEq
        exact hSph_inj i₀ ⟨_, ⟨p₁, hp₁, rfl⟩, rfl⟩ ⟨_, ⟨p₂, hp₂, rfl⟩, rfl⟩ hEq
      have hOpen_disj_k : Disjoint
          (Dk.disc.extMap '' (affDisc4D (c i₀) (r i₀ / 2) '' (handleToEuc4 '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})))
          (Dk.disc.extMap '' (affDisc4D (c i₀) (r i₀ / 2) '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1}))) := by
        rw [Set.disjoint_left]
        rintro _ ⟨_, ⟨_, ⟨p₁, hp₁, rfl⟩, rfl⟩, rfl⟩ ⟨_, ⟨_, ⟨p₂, hp₂, rfl⟩, rfl⟩, hEq⟩
        obtain ⟨q₁, hq₁, hqn₁⟩ := haff_in_ball p₁
        obtain ⟨q₂, hq₂, hqn₂⟩ := haff_in_ball p₂
        have hq1_lt : ‖(q₁.1 : Euc2) - c i₀‖ < r i₀ / 2 := by
          rw [hqn₁]; nlinarith [mem_ball_zero_iff.mp hp₁, hr0 i₀]
        have hq2_eq : ‖(q₂.1 : Euc2) - c i₀‖ = r i₀ / 2 := by rw [hqn₂, hp₂, mul_one]
        rw [hq₁, Dk.disc.extMap_eq, hq₂, Dk.disc.extMap_eq, hDk_eq_i0 q₁ (by linarith [hr0 i₀]),
          hDk_eq_i0 q₂ (by linarith [hr0 i₀])] at hEq
        exact hAnn_disj_balls i₀ i₀ q₂ hq2_eq.ge (by linarith [hr0 i₀]) q₁ hq1_lt hEq
      let ⟨b_r, ⟨D_r, hb_r_eq, hDr_ext⟩⟩ := Dk.restrictToBall (half_pos (hr0 i₀))
        (by linarith [hc_in i₀, hr0 i₀]) hBdy_inj_k hOpen_disj_k
      -- External sheet `E 0 := discCoreMap4D Dk.disc` on compact `KE0 := ClosedD2 \ ball (c i₀) (3 * r i₀ / 4)`!
      let KE0 : Set Euc2 := ClosedD2 \ Metric.ball (c i₀) (3 * r i₀ / 4)
      have hKE0_cpt : IsCompact KE0 := (isCompact_closedBall _ _).diff Metric.isOpen_ball
      have hbr_sph : ∀ y ∈ Set.range b_r.map,
          ∃ q : StandardHandle, ‖(q.1 : Euc2) - c i₀‖ = r i₀ / 2 ∧ D.disc.framing q = y := by
        rintro _ ⟨p, rfl⟩; rw [hb_r_eq p]
        obtain ⟨q, hq, hqn⟩ := haff_in_ball p.1
        have hqe : ‖(q.1 : Euc2) - c i₀‖ = r i₀ / 2 := by rw [hqn, mem_sphere_zero_iff_norm.mp p.2, mul_one]
        rw [hq, Dk.disc.extMap_eq, hDk_eq_i0 q (by linarith [hr0 i₀])]
        exact ⟨q, hqe, rfl⟩
      have hbr_sub_Ann : Set.range b_r.map ⊆ Ann i₀ := fun y hy => by
        obtain ⟨q, hq, hEq⟩ := hbr_sph y hy
        exact ⟨q, ⟨hq.ge, by linarith [hr0 i₀]⟩, hEq⟩
      have hE_disj_br : Disjoint ((discCoreMap4D Dk.disc) '' KE0) (Set.range b_r.map) := by
        rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hbr
        obtain ⟨q, hq, hEq⟩ := hbr_sph _ hbr
        have hu_ge34 : 3 * r i₀ / 4 ≤ ‖u - c i₀‖ := by
          have := hu.2; rw [Metric.mem_ball, dist_eq_norm] at this; exact le_of_not_gt this
        let ux : ClosedD2 := ⟨u, hu.1⟩
        have hcore_u : discCoreMap4D Dk.disc u = Dk.disc.core ux :=
          Dk.disc.extMap_eq (ux, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [hcore_u] at hEq
        by_cases hlt : ∃ j : Fin m, ‖u - c j‖ < r j / 2
        · rcases hlt with ⟨j, hj⟩
          have hmem : Dk.disc.core ux ∈ V_use := hDk_Vuse j (ux, ⟨0, mem_closedBall_self zero_le_one⟩) hj
          exact hmem.2 (mem_iUnion.mpr ⟨i₀, q, ⟨hq.ge, by linarith [hr0 i₀]⟩, hEq⟩)
        · push Not at hlt
          rw [hDk_core_out ux (fun j _ => hlt j)] at hEq
          exact hSph_disj_core i₀ q hq ux (by linarith [hr0 i₀]) hEq
      have hDr_Vuse : D_r.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_use := by
        rintro _ ⟨p, hp, rfl⟩
        rw [← D_r.disc.extMap_eq p, hDr_ext]
        obtain ⟨q, hq, hqn⟩ := haff_in_ball p
        rw [hq, Dk.disc.extMap_eq]
        exact hDk_Vuse i₀ q (by rw [hqn]; nlinarith [mem_ball_zero_iff.mp hp, hr0 i₀])
      have hVuse_K : Disjoint V_use K := hVmod_K.mono_left hVuse_sub
      have hVuse_br : Disjoint V_use (Set.range b_r.map) := by
        rw [Set.disjoint_left]; intro y hy hbr
        exact hy.2 (mem_iUnion.mpr ⟨i₀, hbr_sub_Ann hbr⟩)
      have hDk_core_cd : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D Dk.disc) Set.univ :=
        (Dk.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp
          (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn
      obtain ⟨D_new, r_col, hrcol, hDnew_col, hDnew_Vuse, hDnew_self, _, hDnew_trE, _⟩ :=
        exists_transverse_cap_perturbation D_r
          (L := 1) (E := fun _ => discCoreMap4D Dk.disc) (KE := fun _ => KE0) (UE := fun _ => Set.univ)
          (fun _ => hKE0_cpt) (fun _ => isOpen_univ) (fun _ => subset_univ _)
          (fun _ => hDk_core_cd) (fun _ => hE_disj_br)
          V_use hVuse_open hDr_Vuse hVuse_K hVuse_br
      have hcol_eq : ∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ →
          D_new.disc.framing p = Dk.disc.extMap (affDisc4D (c i₀) (r i₀ / 2) (handleToEuc4 p)) := fun p hp => by
        rw [hDnew_col p hp, ← D_r.disc.extMap_eq p, hDr_ext]
      have hnew_bdy : Disjoint (D_new.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          (Set.range b.map) :=
        hVmod_bdy.mono_left (hDnew_Vuse.trans hVuse_sub)
      obtain ⟨D', hD'_out, hD'_in_half, hD'_in_ann, hD'_core_in, hD'_core_out, hD'_ev_in, hD'_ev_out⟩ :=
        Dk.glueBallCapHalfThin (hr0 i₀) (hc_in i₀) hrcol D_new hcol_eq hnew_bdy
      have hDnew_core_cd : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D_new.disc) :=
        D_new.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp
          (contDiff_id.prodMk contDiff_const)).contMDiff
      have hD'_Vuse_all : ∀ i (p : StandardHandle), ‖(p.1 : Euc2) - c i‖ < r i / 2 → D'.disc.framing p ∈ V_use := by
        intro i p hp
        by_cases hi : i = i₀
        · subst hi; exact hDnew_Vuse (hD'_in_half p hp)
        · rw [hD'_out p (hball_sep hi (by linarith [hr0 i]))]; exact hDk_Vuse i p hp
      -- Helper for Case (x ∈ B_{i₀}, y ∉ B_{i₀}):
      have htr_in_out : ∀ x y : ClosedD2, ‖(x : Euc2) - c i₀‖ < r i₀ / 2 →
          r i₀ / 2 ≤ ‖(y : Euc2) - c i₀‖ →
          IsManifoldTransverseAt 4 (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) x.1 y.1 := by
        intro x y hx hy
        by_cases hy34 : ‖(y : Euc2) - c i₀‖ < 3 * r i₀ / 4
        · -- `y` lies in the buffer annulus `Ann i₀`, while `D'.core x ∈ V_use ⊆ (Ann i₀)ᶜ`!
          intro hEq
          have hxV : D'.disc.core x ∈ V_use := hD'_Vuse_all i₀ (x, ⟨0, mem_closedBall_self zero_le_one⟩) hx
          have hy_all : ∀ j : Fin m, r j / 2 ≤ ‖(y : Euc2) - c j‖ := fun j => by
            by_cases hj : j = i₀
            · subst hj; exact hy
            · have := hball_sep (Ne.symm hj) (by linarith [hr0 i₀] : ‖(y : Euc2) - c i₀‖ < r i₀)
              linarith [hr0 j]
          have hyD : D'.disc.core y = D.disc.core y :=
            (hD'_core_out y hy).trans (hDk_core_out y fun j _ => hy_all j)
          have hcoreEq : D'.disc.core x = D.disc.core y := by
            rw [← hyD]
            exact (D'.disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm.trans
              (hEq.trans (D'.disc.extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)))
          exact absurd (show D'.disc.core x ∈ A_all from
            mem_iUnion.mpr ⟨i₀, (y, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hy, hy34.le⟩, hcoreEq.symm⟩) hxV.2
        · push Not at hy34
          have hyKE : y.1 ∈ KE0 := ⟨y.2, by rw [Metric.mem_ball, dist_eq_norm]; exact not_lt.mpr hy34⟩
          have hx_sc : (r i₀ / 2)⁻¹ • (x.1 - c i₀) ∈ ClosedD2 := by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv,
              abs_of_pos (half_pos (hr0 i₀)), inv_mul_le_iff₀ (half_pos (hr0 i₀)), mul_one]
            exact hx.le
          have htr0 := hDnew_trE 0 _ hx_sc y.1 hyKE
          have htr1 := isManifoldTransverseAt_comp_affInv_left (half_pos (hr0 i₀)) hDnew_core_cd htr0
          have hev_x := hD'_ev_in x.1 hx
          have hev_y := hD'_ev_out y.1 (mem_closedBall_zero_iff.mp y.2) (by
            have hm : max 0 r_col < 1 := max_lt zero_lt_one hrcol; nlinarith [hr0 i₀])
          exact isManifoldTransverseAt_congr_eventuallyEq hev_x.symm hev_y.symm htr1
      refine ⟨D', ?_, ?_, ?_, hD'_Vuse_all, ?_⟩
      · intro p hp
        have hi0 : r i₀ ≤ ‖(p.1 : Euc2) - c i₀‖ := hp i₀ (Nat.lt_succ_self k)
        rw [hD'_out p hi0]
        exact hDk_out p fun i hi => hp i (Nat.lt_succ_of_lt hi)
      · intro x hx
        have hi0 : r i₀ / 2 ≤ ‖(x : Euc2) - c i₀‖ := hx i₀ (Nat.lt_succ_self k)
        rw [hD'_core_out x hi0]
        exact hDk_core_out x fun i hi => hx i (Nat.lt_succ_of_lt hi)
      · intro i p hp
        by_cases hi : i = i₀
        · subst hi
          by_cases h2 : ‖(p.1 : Euc2) - c i₀‖ < r i₀ / 2
          · exact hVuse_sub (hDnew_Vuse (hD'_in_half p h2))
          · rcases hD'_in_ann p (not_lt.mp h2) hp with ⟨q, hq, hEq⟩
            rw [← hEq]; exact hDk_V i₀ q hq
        · rw [hD'_out p (hball_sep hi hp)]; exact hDk_V i p hp
      · intro x y hxy hx hy
        by_cases hx0 : ‖(x : Euc2) - c i₀‖ < r i₀ / 2
        · by_cases hy0 : ‖(y : Euc2) - c i₀‖ < r i₀ / 2
          · -- Both `x, y ∈ B_{i₀}`!
            have hx_sc : (r i₀ / 2)⁻¹ • (x.1 - c i₀) ∈ ClosedD2 := by
              rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv,
                abs_of_pos (half_pos (hr0 i₀)), inv_mul_le_iff₀ (half_pos (hr0 i₀)), mul_one]
              exact hx0.le
            have hy_sc : (r i₀ / 2)⁻¹ • (y.1 - c i₀) ∈ ClosedD2 := by
              rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv,
                abs_of_pos (half_pos (hr0 i₀)), inv_mul_le_iff₀ (half_pos (hr0 i₀)), mul_one]
              exact hy0.le
            have hne_sc : (r i₀ / 2)⁻¹ • (x.1 - c i₀) ≠ (r i₀ / 2)⁻¹ • (y.1 - c i₀) := fun h => by
              have h1 := smul_right_injective Euc2 (inv_ne_zero (half_pos (hr0 i₀)).ne') h
              exact hxy (Subtype.ext (sub_left_inj.mp h1))
            have htr0 := hDnew_self _ hx_sc _ hy_sc hne_sc
            have htr1 := isManifoldTransverseAt_comp_affInv_left (half_pos (hr0 i₀)) hDnew_core_cd htr0
            have htr2 := isManifoldTransverseAt_symm_local
              (isManifoldTransverseAt_comp_affInv_left (half_pos (hr0 i₀)) hDnew_core_cd
                (isManifoldTransverseAt_symm_local htr1))
            exact isManifoldTransverseAt_congr_eventuallyEq (hD'_ev_in x.1 hx0).symm (hD'_ev_in y.1 hy0).symm htr2
          · exact htr_in_out x y hx0 (not_lt.mp hy0)
        · by_cases hy0 : ‖(y : Euc2) - c i₀‖ < r i₀ / 2
          · exact isManifoldTransverseAt_symm_local (htr_in_out y x hy0 (not_lt.mp hx0))
          · -- Neither `x` nor `y` is in `B_{i₀}`!
            have hx_ge : r i₀ / 2 ≤ ‖(x : Euc2) - c i₀‖ := not_lt.mp hx0
            have hy_ge : r i₀ / 2 ≤ ‖(y : Euc2) - c i₀‖ := not_lt.mp hy0
            have hx_prev : (∃ i : Fin m, i.1 < k ∧ ‖(x : Euc2) - c i‖ < r i / 2) ∨
                (∀ i : Fin m, r i / 2 ≤ ‖(x : Euc2) - c i‖) := by
              rcases hx with ⟨i, hi, hxi⟩ | hx
              · left; refine ⟨i, lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) ?_, hxi⟩
                intro heq; have hEqI : i = i₀ := Fin.ext heq; subst hEqI; exact hx0 hxi
              · exact Or.inr hx
            have hy_prev : (∃ i : Fin m, i.1 < k ∧ ‖(y : Euc2) - c i‖ < r i / 2) ∨
                (∀ i : Fin m, r i / 2 ≤ ‖(y : Euc2) - c i‖) := by
              rcases hy with ⟨i, hi, hyi⟩ | hy
              · left; refine ⟨i, lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) ?_, hyi⟩
                intro heq; have hEqI : i = i₀ := Fin.ext heq; subst hEqI; exact hy0 hyi
              · exact Or.inr hy
            have htr0 := hDk_tr x y hxy hx_prev hy_prev
            have hm : max 0 r_col < 1 := max_lt zero_lt_one hrcol
            have hev_x := hD'_ev_out x.1 (mem_closedBall_zero_iff.mp x.2) (by nlinarith [hr0 i₀])
            have hev_y := hD'_ev_out y.1 (mem_closedBall_zero_iff.mp y.2) (by nlinarith [hr0 i₀])
            exact isManifoldTransverseAt_congr_eventuallyEq hev_x.symm hev_y.symm htr0
  obtain ⟨Dm, hDm_out, _, hDm_V, _, hDm_tr⟩ := hind m le_rfl
  refine ⟨Dm, fun p hp => hDm_out p fun i _ => hp i, fun p ⟨i, hi⟩ => hDm_V i p hi, fun x y hxy => ?_⟩
  have hcov : ∀ z : ClosedD2, (∃ i : Fin m, i.1 < m ∧ ‖(z : Euc2) - c i‖ < r i / 2) ∨
      (∀ i : Fin m, r i / 2 ≤ ‖(z : Euc2) - c i‖) := fun z => by
    by_cases h : ∃ i : Fin m, ‖(z : Euc2) - c i‖ < r i / 2
    · rcases h with ⟨i, hi⟩; exact Or.inl ⟨i, i.2, hi⟩
    · push Not at h; exact Or.inr h
  exact hDm_tr x y hxy (hcov x) (hcov y)

end LocalBallSelfTransverse

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.SmoothCap4D.thinOnDisjointBalls
#print axioms Poincare4DModern.Core.SmoothCap4D.restrictToBall
#print axioms Poincare4DModern.Core.SmoothCap4D.glueBallCapHalfThin
#print axioms Poincare4DModern.Core.v2Asm_localBalls_selfTransverse
