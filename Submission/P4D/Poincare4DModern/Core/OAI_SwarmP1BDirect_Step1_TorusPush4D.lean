import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_PushDownCore4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SingleCrossingPushDown4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (Part 4b): Simultaneous Push Off All Torus Cores & Flat-Base Transversality
(`OAI_SwarmP1BDirect_Step1_TorusPush4D`)

Given a surface stage `S_B : SmoothModelSurfaceStage4D b_B` and a finite family of caps `C : Fin N → SmoothCap4D`:
1. `step1_push_off_all_torusCores`: constructs a single global `SmoothDiffeo4D M` `Φ` supported in
   `V \ Z_fix` pushing ALL `C i` completely off `⋃ l, S_B.torusMap l '' modelPuncturedTorusCore`
   (including all `punctureSeam l`!), preserving embeddedness and pairwise disjointness of `C i`.
2. `step1_make_base_transverse`: constructs a single global `SmoothDiffeo4D M` `Ψ` supported inside
   a flat neighborhood of `(⋃ i, range (C i).disc.core) ∩ S_B.baseMap '' (strictRootPuncturedBase × {0})`
   inside `V \ Z_fix` (via bumped constant translation + `exists_small_translation_transverse_fin`)
   such that every `Ψ ∘ (C i).disc.core` meets `S_B.toThickened.coreSurface` **EXCLUSIVELY** in
   `S_B.baseMap '' (strictRootPuncturedBase × {0})`, transversely at finitely many points, avoiding
   any finite set of double points `P_dp` and any finite set of forbidden base points `P_avoid`!
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 1 — Torus Covering Chart & Exit Arc -/

section TorusExitArc

lemma step1_contDiff_rotAngleBaseE0 : ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t torusBaseE0) := by
  have hEq : (fun t : ℝ => rotAngle2D t torusBaseE0) =
      fun t : ℝ => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos t, Real.sin t] := by
    funext t; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · simpa using Real.contDiff_cos
  · simpa using Real.contDiff_sin

private lemma step1_contDiff_rotAngle_const (a : ℝ) : ContDiff ℝ ∞ (rotAngle2D a) := by
  have hEq : rotAngle2D a = fun u : Euc2 =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![Real.cos a * u 0 - Real.sin a * u 1, Real.sin a * u 0 + Real.cos a * u 1] := by
    funext u; ext i; fin_cases i <;> rfl
  rw [hEq]
  have hp0 : ContDiff ℝ ∞ (fun u : Euc2 => u 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ ∞ (fun u : Euc2 => u 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (contDiff_const.mul hp0).sub (contDiff_const.mul hp1)
  · exact (contDiff_const.mul hp0).add (contDiff_const.mul hp1)

def step1_torusCover4D (z : Euc4) : Euc4 :=
  torusThickMap
    (rotAngle2D ((euc4ToEuc2Prod z).1 0) torusBaseE0)
    (rotAngle2D ((euc4ToEuc2Prod z).1 1) torusBaseE0)
    (euc4ToEuc2Prod z).2

lemma step1_contDiff_torusCover4D : ContDiff ℝ ∞ step1_torusCover4D := by
  have hf0 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4FstCLM).contDiff
  have hf1 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4FstCLM).contDiff
  have hg0 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM).contDiff
  have hg1 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM).contDiff
  have h0 : ContDiff ℝ ∞ (fun z : Euc4 => rotAngle2D ((euc4ToEuc2Prod z).1 0) torusBaseE0) :=
    step1_contDiff_rotAngleBaseE0.comp hf0
  have h1 : ContDiff ℝ ∞ (fun z : Euc4 => rotAngle2D ((euc4ToEuc2Prod z).1 1) torusBaseE0) :=
    step1_contDiff_rotAngleBaseE0.comp hf1
  have hs0 : ContDiff ℝ ∞ (fun z : Euc4 => 1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod z).2 0) :=
    contDiff_const.add (contDiff_const.mul hg0)
  have hs1 : ContDiff ℝ ∞ (fun z : Euc4 => 1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod z).2 1) :=
    contDiff_const.add (contDiff_const.mul hg1)
  exact contDiff_euc2ProdToEuc4.comp ((hs0.smul h0).prodMk (hs1.smul h1))

lemma step1_torusCover4D_bijective_fderiv {z : Euc4} (hv : ‖(euc4ToEuc2Prod z).2‖ < 2) :
    Function.Bijective (fderiv ℝ step1_torusCover4D z) := by
  let a : ℝ := (euc4ToEuc2Prod z).1 0
  let c : ℝ := (euc4ToEuc2Prod z).1 1
  let sh : Euc4 → Euc4 := fun w => euc2ProdToEuc4 ((euc4ToEuc2Prod w).1 - WithLp.toLp 2 ![a, c], (euc4ToEuc2Prod w).2)
  let R : Euc4 → Euc4 := fun w => euc2ProdToEuc4 (rotAngle2D (a - Real.pi) (euc4ToEuc2Prod w).1, rotAngle2D c (euc4ToEuc2Prod w).2)
  have hR_lin : ∃ L : Euc4 ≃L[ℝ] Euc4, ∀ w, R w = L w := by
    let rot1 : Euc2 ≃L[ℝ] Euc2 :=
      { toFun := rotAngle2D (a - Real.pi)
        invFun := rotAngle2D (-(a - Real.pi))
        map_add' := fun u v => by ext i; fin_cases i <;> simp [rotAngle2D] <;> ring
        map_smul' := fun t u => by ext i; fin_cases i <;> simp [rotAngle2D] <;> ring
        left_inv := fun u => by rw [← rotAngle2D_add, neg_add_cancel, rotAngle2D_zero]
        right_inv := fun u => by rw [← rotAngle2D_add, add_neg_cancel, rotAngle2D_zero]
        continuous_toFun := (step1_contDiff_rotAngle_const (a - Real.pi)).continuous
        continuous_invFun := (step1_contDiff_rotAngle_const (-(a - Real.pi))).continuous }
    let rot2 : Euc2 ≃L[ℝ] Euc2 :=
      { toFun := rotAngle2D c
        invFun := rotAngle2D (-c)
        map_add' := fun u v => by ext i; fin_cases i <;> simp [rotAngle2D] <;> ring
        map_smul' := fun t u => by ext i; fin_cases i <;> simp [rotAngle2D] <;> ring
        left_inv := fun u => by rw [← rotAngle2D_add, neg_add_cancel, rotAngle2D_zero]
        right_inv := fun u => by rw [← rotAngle2D_add, add_neg_cancel, rotAngle2D_zero]
        continuous_toFun := (step1_contDiff_rotAngle_const c).continuous
        continuous_invFun := (step1_contDiff_rotAngle_const (-c)).continuous }
    exact ⟨euc4ProdCLE.trans ((rot1.prodCongr rot2).trans euc4ProdCLE.symm), fun _ => rfl⟩
  obtain ⟨L_R, hLR⟩ := hR_lin
  have hrot_smul (t s : ℝ) (u : Euc2) : rotAngle2D t (s • u) = s • rotAngle2D t u := by
    ext i; fin_cases i <;> simp [rotAngle2D] <;> ring
  have hpi : rotAngle2D Real.pi torusBaseE0 = torusAntiE0 := by
    ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, torusAntiE0, Real.cos_pi, Real.sin_pi]
  have hEq : step1_torusCover4D = fun w => L_R (torusLocalChart4D (sh w)) := by
    funext w; rw [← hLR]
    unfold step1_torusCover4D R torusLocalChart4D torusThickMap sh
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hrot_smul, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    apply congrArg euc2ProdToEuc4
    refine Prod.ext ?_ ?_
    · refine congrArg (_ • ·) ?_
      rw [← hpi, ← rotAngle2D_add, ← rotAngle2D_add]
      exact congrArg (rotAngle2D · torusBaseE0) (by ring)
    · refine congrArg (_ • ·) ?_
      rw [← rotAngle2D_add]
      exact congrArg (rotAngle2D · torusBaseE0) (by ring)
  have hsh_eq : sh = fun w => w - euc2ProdToEuc4 (WithLp.toLp 2 ![a, c], 0) := by
    funext w; unfold sh
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod w]
    ext i; fin_cases i <;> simp [euc2ProdToEuc4, euc4ToEuc2Prod]
  have hsh_hasFDeriv : HasFDerivAt sh (ContinuousLinearMap.id ℝ Euc4) z := by
    rw [hsh_eq]; simpa using (hasFDerivAt_id z).sub_const (euc2ProdToEuc4 (WithLp.toLp 2 ![a, c], 0))
  have hsh_z : sh z = euc2ProdToEuc4 (0, (euc4ToEuc2Prod z).2) := by
    unfold sh; congr 1; refine Prod.ext ?_ rfl
    ext i; fin_cases i <;> simp [a, c]
  have hloc_bij : Function.Bijective (fderiv ℝ torusLocalChart4D (sh z)) := by
    rw [hsh_z]
    exact torusLocalChart4D_bijective_fderiv (by simp) (by simp) (by simpa using hv)
  have hcomp : HasFDerivAt step1_torusCover4D
      ((L_R : Euc4 →L[ℝ] Euc4).comp ((fderiv ℝ torusLocalChart4D (sh z)).comp (ContinuousLinearMap.id ℝ Euc4))) z := by
    rw [hEq]
    exact L_R.hasFDerivAt.comp z
      (((contDiff_torusLocalChart4D.differentiable (by simp) (sh z)).hasFDerivAt).comp z hsh_hasFDeriv)
  rw [hcomp.fderiv]
  exact L_R.bijective.comp (hloc_bij.comp Function.bijective_id)

lemma step1_rotAngle2D_inj_Ioo {x y : ℝ}
    (hx : x ∈ Set.Icc (-Real.pi) Real.pi) (hy : y ∈ Set.Ioo (-Real.pi) Real.pi)
    (hEq : rotAngle2D x torusBaseE0 = rotAngle2D y torusBaseE0) : x = y := by
  have hcos : Real.cos x = Real.cos y := by
    have h0 := congrArg (fun v : Euc2 => v 0) hEq; simpa [rotAngle2D, torusBaseE0] using h0
  have hsin : Real.sin x = Real.sin y := by
    have h1 := congrArg (fun v : Euc2 => v 1) hEq; simpa [rotAngle2D, torusBaseE0] using h1
  have hcos_sub : Real.cos (x - y) = 1 := by
    rw [Real.cos_sub, hcos, hsin, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  have hlt : |x - y| < 2 * Real.pi := abs_lt.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have hne_pos : x - y ≠ 0 → False := fun hne => by
    have hsq : Real.sin ((x - y) / 2) ^ 2 = 0 := by
      have hc := Real.cos_two_mul ((x - y) / 2)
      rw [show 2 * ((x - y) / 2) = x - y by ring, hcos_sub] at hc
      have hs := Real.sin_sq_add_cos_sq ((x - y) / 2)
      nlinarith
    have hs0 : Real.sin ((x - y) / 2) = 0 := sq_eq_zero_iff.mp hsq
    have hbd : |(x - y) / 2| < Real.pi := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hsn : Real.sin (-((x - y) / 2)) > 0 :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [(abs_lt.mp hbd).1])
      rw [Real.sin_neg, hs0, neg_zero] at hsn; exact lt_irrefl 0 hsn
    · have hsp : Real.sin ((x - y) / 2) > 0 :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [(abs_lt.mp hbd).2])
      rw [hs0] at hsp; exact lt_irrefl 0 hsp
  by_contra hne; exact hne_pos (sub_ne_zero.mpr hne)

lemma step1_torus_principal_angle (θ : BoundaryS1) :
    ∃ t ∈ Set.Icc (-Real.pi) Real.pi, rotAngle2D t torusBaseE0 = (θ : Euc2) := by
  let z : ℂ := ⟨(θ : Euc2) 0, (θ : Euc2) 1⟩
  have hzn : ‖z‖ = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq (θ : Euc2)
    rw [Fin.sum_univ_two, mem_sphere_zero_iff_norm.mp θ.2] at h1
    simp only [Real.norm_eq_abs, sq_abs] at h1
    have h2 : ‖z‖ ^ 2 = ((θ : Euc2) 0) ^ 2 + ((θ : Euc2) 1) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [z, sq]
    nlinarith [norm_nonneg z]
  refine ⟨z.arg, ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩, ?_⟩
  ext i; fin_cases i
  · simpa [rotAngle2D, torusBaseE0, z, hzn] using
      Complex.cos_arg (show z ≠ 0 by intro h; rw [h, norm_zero] at hzn; norm_num at hzn)
  · simpa [rotAngle2D, torusBaseE0, z, hzn] using Complex.sin_arg z

lemma step1_rotAngle2D_ne_antiE0_of_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-Real.pi) Real.pi) :
    rotAngle2D x torusBaseE0 ≠ torusAntiE0 := by
  intro hEq
  have hcos : Real.cos x = -1 := by
    have := congrArg (fun u : Euc2 => u 0) hEq; simpa [rotAngle2D, torusBaseE0, torusAntiE0] using this
  have hc2 := Real.cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring, hcos] at hc2
  have hpos : 0 < Real.cos (x / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩
  nlinarith [sq_pos_of_pos hpos]

/-- Union of all radial basis-core transport annuli `basisCoreTransport S_B l side` on `S_B`.
Contains every `thinCollarModel4D ρ side` zero-sheet core (`ρ ∈ (0, 1)`), and is completely
disjoint from `step1_torusCover4D '' ((-π, π)² × B(0, 1))` and `S_B.baseMap '' (strictRootPuncturedBase × OpenD2)`. -/
def step1_surfaceBasisCoreSet {K : Set M} {b_B : FramedDiskBoundary M K}
    (S_B : SmoothModelSurfaceStage4D b_B) : Set M :=
  ⋃ l : Fin S_B.toThickened.genus, ⋃ side : Bool, Set.range (basisCoreTransport S_B l side)

lemma step1_isCompact_surfaceBasisCoreSet {K : Set M} {b_B : FramedDiskBoundary M K}
    (S_B : SmoothModelSurfaceStage4D b_B) : IsCompact (step1_surfaceBasisCoreSet S_B) := by
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have : CompactSpace BasisCoreTime := isCompact_iff_compactSpace.mp isCompact_Icc
  refine isCompact_iUnion fun l => isCompact_iUnion fun side => ?_
  have hcont : Continuous (basisCoreTransport S_B l side) :=
    (S_B.contMDiffOn_torusMap l).continuousOn.comp_continuous (basisCoreModelPoint_continuous side)
      fun p => S_B.torus_subset_dom l (basisCoreModelPoint_mem side p)
  exact isCompact_range hcont

lemma step1_thinCollarCore_subset_surfaceBasisCoreSet {K : Set M} {b_B : FramedDiskBoundary M K}
    (S_B : SmoothModelSurfaceStage4D b_B) (l : Fin S_B.toThickened.genus) (side : Bool)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    S_B.torusMap l '' (thinCollarModel4D ρ side ''
      {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ (euc4ToEuc2Prod z).2 = 0}) ⊆
      step1_surfaceBasisCoreSet S_B := by
  rintro _ ⟨_, ⟨z, ⟨hlo, hhi, hw0⟩, rfl⟩, rfl⟩
  refine mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨side, ?_⟩⟩
  have hpos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
  let dir : BoundaryS1 := ⟨‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne'])⟩
  let r : ℝ := 1 - 4 * (1 - ρ) * (‖(euc4ToEuc2Prod z).1‖ - 1)
  have hr_mem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [r]; nlinarith, by dsimp [r]; nlinarith⟩
  refine ⟨(dir, ⟨r, hr_mem⟩), ?_⟩
  change S_B.torusMap l (basisCoreModelPoint side (dir, ⟨r, hr_mem⟩)) = S_B.torusMap l (thinCollarModel4D ρ side z)
  congr 1
  have hw00 : (euc4ToEuc2Prod z).2 0 = 0 := by rw [hw0]; rfl
  have hw01 : (euc4ToEuc2Prod z).2 1 = 0 := by rw [hw0]; rfl
  cases side <;>
    simp [basisCoreModelPoint, basisCoreAngles, basisCoreAntipode, basisCoreNormal,
      thinCollarModel4D, hw00, hw01, rotAngle2D_zero, dir, r]

private lemma step1_exists_torus_exit_arc
    {θ₀ φ₀ : BoundaryS1} (h0 : (θ₀, φ₀) ∈ torusPuncturedInt2D)
    {B : Set (BoundaryS1 × BoundaryS1)} (hB : B.Finite) (h0B : (θ₀, φ₀) ∉ B) :
    ∃ (γ : ℝ → Euc2) (t_bdy : ℝ),
      ContDiff ℝ ∞ γ ∧
      0 < t_bdy ∧ t_bdy < 1 ∧
      Function.Injective γ ∧
      (∀ t, deriv γ t ≠ 0) ∧
      rotAngle2D (γ 0 0) torusBaseE0 = θ₀.1 ∧
      rotAngle2D (γ 0 1) torusBaseE0 = φ₀.1 ∧
      (∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
        rotAngle2D (γ t₁ 0) torusBaseE0 = rotAngle2D (γ t₂ 0) torusBaseE0 →
        rotAngle2D (γ t₁ 1) torusBaseE0 = rotAngle2D (γ t₂ 1) torusBaseE0 → t₁ = t₂) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) t_bdy,
        (1 / 16 : ℝ) ≤ ‖rotAngle2D (γ t 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
          ‖rotAngle2D (γ t 1) torusBaseE0 - torusBaseE0‖ ^ 2) ∧
      (∀ δ > 0, ∃ t_ex ∈ Set.Ioo t_bdy (min 1 (t_bdy + δ)),
        ‖rotAngle2D (γ t_ex 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
          ‖rotAngle2D (γ t_ex 1) torusBaseE0 - torusBaseE0‖ ^ 2 < 1 / 16) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1,
        (⟨rotAngle2D (γ t 0) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩,
         ⟨rotAngle2D (γ t 1) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩) ∉ B) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, γ t 0 ∈ Set.Ioo (-Real.pi) Real.pi ∧ γ t 1 ∈ Set.Ioo (-Real.pi) Real.pi) := by
  classical
  obtain ⟨x₀, hx₀, hθ₀⟩ := step1_torus_principal_angle θ₀
  obtain ⟨y₀, hy₀, hφ₀⟩ := step1_torus_principal_angle φ₀
  let p₀ : Euc2 := WithLp.toLp 2 ![x₀, y₀]
  have hp₀_ne : p₀ ≠ 0 := by
    intro h0p
    have hx : x₀ = 0 := by have := congrArg (fun u : Euc2 => u 0) h0p; simpa [p₀] using this
    have hy : y₀ = 0 := by have := congrArg (fun u : Euc2 => u 1) h0p; simpa [p₀] using this
    rw [hx, rotAngle2D_zero] at hθ₀; rw [hy, rotAngle2D_zero] at hφ₀
    have hgt : (1 / 16 : ℝ) < ‖(θ₀ : Euc2) - torusBaseE0‖ ^ 2 + ‖(φ₀ : Euc2) - torusBaseE0‖ ^ 2 := h0
    rw [← hθ₀, ← hφ₀, sub_self, norm_zero] at hgt; norm_num at hgt
  have hp₀_norm_pos : 0 < ‖p₀‖ := norm_pos_iff.mpr hp₀_ne
  let v : Euc2 := rot90Euc2 p₀
  have hv_norm : ‖v‖ = ‖p₀‖ := norm_rot90Euc2 p₀
  have hpv_dot : p₀ 0 * v 0 + p₀ 1 * v 1 = 0 := by simp [v, rot90Euc2]; ring
  let c_max : ℝ := 1 / (‖p₀‖ + 1)
  have hcmax_pos : 0 < c_max := by positivity
  let γc (c t : ℝ) : Euc2 := (1 - t) • p₀ + (c * t * (1 - t)) • v
  have hγc_in_Ioo : ∀ c : ℝ, |c| ≤ c_max → ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      γc c t 0 ∈ Set.Ioo (-Real.pi) Real.pi ∧ γc c t 1 ∈ Set.Ioo (-Real.pi) Real.pi := fun c hc t ht => by
    have hcv : ∀ i : Fin 2, |c * v i| < 1 := fun i => by
      rw [abs_mul]
      have hvi : |v i| ≤ ‖p₀‖ := by rw [← hv_norm, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le v i
      have h1 : |c| * |v i| ≤ c_max * ‖p₀‖ := mul_le_mul hc hvi (abs_nonneg _) hcmax_pos.le
      have h2 : c_max * ‖p₀‖ < 1 := by
        dsimp only [c_max]; rw [one_div_mul_eq_div, div_lt_one (by positivity)]; linarith
      linarith
    have hcoord (i : Fin 2) (hpi : |p₀ i| ≤ Real.pi) : |γc c t i| < Real.pi := by
      have h1 : |γc c t i| ≤ (1 - t) * |p₀ i| + t * (1 - t) * |c * v i| := by
        calc |γc c t i| = |(1 - t) * p₀ i + (t * (1 - t)) * (c * v i)| := by
              simp only [γc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; congr 1; ring
          _ ≤ |(1 - t) * p₀ i| + |(t * (1 - t)) * (c * v i)| := abs_add_le _ _
          _ = (1 - t) * |p₀ i| + t * (1 - t) * |c * v i| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg (mul_nonneg ht.1.le (by linarith [ht.2]))]
      have h2 : t * (1 - t) * |c * v i| ≤ t * (1 - t) * 1 :=
        mul_le_mul_of_nonneg_left (hcv i).le (mul_nonneg ht.1.le (by linarith [ht.2]))
      have h3 : (1 - t) * |p₀ i| ≤ (1 - t) * Real.pi := mul_le_mul_of_nonneg_left hpi (by linarith [ht.2])
      nlinarith [ht.1, ht.2, Real.two_le_pi]
    exact ⟨abs_lt.mp (hcoord 0 (abs_le.mpr hx₀)), abs_lt.mp (hcoord 1 (abs_le.mpr hy₀))⟩
  let pi0 (u : Euc2) : BoundaryS1 × BoundaryS1 :=
    (⟨rotAngle2D (u 0) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩,
     ⟨rotAngle2D (u 1) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩)
  have hBadC_fin : {c : ℝ | c ∈ Set.Ioo (-c_max) c_max ∧ ∃ t ∈ Set.Ioo (0 : ℝ) 1, pi0 (γc c t) ∈ B}.Finite := by
    let hitSet (q : BoundaryS1 × BoundaryS1) : Set ℝ :=
      {c : ℝ | c ∈ Set.Ioo (-c_max) c_max ∧ ∃ t ∈ Set.Ioo (0 : ℝ) 1, pi0 (γc c t) = q}
    have hSub : ∀ q : BoundaryS1 × BoundaryS1, (hitSet q).Subsingleton := fun q c₁ hc₁ c₂ hc₂ => by
      rcases hc₁ with ⟨hc₁m, t₁, ht₁, hq₁⟩
      rcases hc₂ with ⟨hc₂m, t₂, ht₂, hq₂⟩
      have hpi_eq : pi0 (γc c₁ t₁) = pi0 (γc c₂ t₂) := hq₁.trans hq₂.symm
      have hb1 := hγc_in_Ioo c₁ (abs_le.mpr ⟨hc₁m.1.le, hc₁m.2.le⟩) t₁ ⟨ht₁.1, ht₁.2.le⟩
      have hb2 := hγc_in_Ioo c₂ (abs_le.mpr ⟨hc₂m.1.le, hc₂m.2.le⟩) t₂ ⟨ht₂.1, ht₂.2.le⟩
      have he0 : γc c₁ t₁ 0 = γc c₂ t₂ 0 :=
        step1_rotAngle2D_inj_Ioo ⟨hb1.1.1.le, hb1.1.2.le⟩ hb2.1 (congrArg (fun r => (r.1 : Euc2)) hpi_eq)
      have he1 : γc c₁ t₁ 1 = γc c₂ t₂ 1 :=
        step1_rotAngle2D_inj_Ioo ⟨hb1.2.1.le, hb1.2.2.le⟩ hb2.2 (congrArg (fun r => (r.2 : Euc2)) hpi_eq)
      have hdot_p : p₀ 0 * γc c₁ t₁ 0 + p₀ 1 * γc c₁ t₁ 1 = p₀ 0 * γc c₂ t₂ 0 + p₀ 1 * γc c₂ t₂ 1 := by rw [he0, he1]
      have hdp (c t : ℝ) : p₀ 0 * γc c t 0 + p₀ 1 * γc c t 1 = (1 - t) * (p₀ 0 ^ 2 + p₀ 1 ^ 2) := by
        simp only [γc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc p₀ 0 * ((1 - t) * p₀ 0 + c * t * (1 - t) * v 0) +
              p₀ 1 * ((1 - t) * p₀ 1 + c * t * (1 - t) * v 1)
            = (1 - t) * (p₀ 0 ^ 2 + p₀ 1 ^ 2) + c * t * (1 - t) * (p₀ 0 * v 0 + p₀ 1 * v 1) := by ring
          _ = (1 - t) * (p₀ 0 ^ 2 + p₀ 1 ^ 2) := by rw [hpv_dot]; ring
      rw [hdp, hdp] at hdot_p
      have hp_sq_pos : 0 < p₀ 0 ^ 2 + p₀ 1 ^ 2 := by rw [← euc2_norm_sq_expand p₀]; positivity
      have ht_eq : t₁ = t₂ := by nlinarith [mul_right_cancel₀ hp_sq_pos.ne' hdot_p]
      subst ht_eq
      have hdot_v : v 0 * γc c₁ t₁ 0 + v 1 * γc c₁ t₁ 1 = v 0 * γc c₂ t₁ 0 + v 1 * γc c₂ t₁ 1 := by rw [he0, he1]
      have hdv (c t : ℝ) : v 0 * γc c t 0 + v 1 * γc c t 1 = c * t * (1 - t) * (v 0 ^ 2 + v 1 ^ 2) := by
        simp only [γc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc v 0 * ((1 - t) * p₀ 0 + c * t * (1 - t) * v 0) +
              v 1 * ((1 - t) * p₀ 1 + c * t * (1 - t) * v 1)
            = c * t * (1 - t) * (v 0 ^ 2 + v 1 ^ 2) + (1 - t) * (p₀ 0 * v 0 + p₀ 1 * v 1) := by ring
          _ = c * t * (1 - t) * (v 0 ^ 2 + v 1 ^ 2) := by rw [hpv_dot]; ring
      rw [hdv, hdv] at hdot_v
      have hv_sq_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := by rw [← euc2_norm_sq_expand v, hv_norm]; positivity
      have h1mt : 0 < 1 - t₁ := by linarith [ht₁.2]
      have hmul_pos : 0 < t₁ * (1 - t₁) * (v 0 ^ 2 + v 1 ^ 2) := mul_pos (mul_pos ht₁.1 h1mt) hv_sq_pos
      have h_eq : c₁ * (t₁ * (1 - t₁) * (v 0 ^ 2 + v 1 ^ 2)) = c₂ * (t₁ * (1 - t₁) * (v 0 ^ 2 + v 1 ^ 2)) := by linarith
      exact mul_right_cancel₀ hmul_pos.ne' h_eq
    have hEq : {c : ℝ | c ∈ Set.Ioo (-c_max) c_max ∧ ∃ t ∈ Set.Ioo (0 : ℝ) 1, pi0 (γc c t) ∈ B} =
        ⋃ q ∈ B, hitSet q := by
      ext c; simp only [mem_ofPred_eq, mem_iUnion, hitSet]
      exact ⟨fun ⟨hc, t, ht, hB'⟩ => ⟨pi0 (γc c t), hB', hc, t, ht, rfl⟩,
        fun ⟨q, hq, hc, t, ht, hEq'⟩ => ⟨hc, t, ht, hEq'.symm ▸ hq⟩⟩
    rw [hEq]
    exact hB.biUnion fun q _ => (hSub q).finite
  have hInf : (Set.Ioo (-c_max) c_max).Infinite := Set.Ioo_infinite (by linarith)
  obtain ⟨c, hc_mem, hc_good⟩ := (hInf.sdiff hBadC_fin).nonempty
  have hc_abs : |c| ≤ c_max := abs_le.mpr ⟨hc_mem.1.le, hc_mem.2.le⟩
  let γ : ℝ → Euc2 := γc c
  have hγ_cd : ContDiff ℝ ∞ γ :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (((contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)).smul contDiff_const)
  have hγ_inj : Function.Injective γ := fun t₁ t₂ hEq => by
    have he0 := congrArg (fun u : Euc2 => u 0) hEq
    have he1 := congrArg (fun u : Euc2 => u 1) hEq
    have hdp (t : ℝ) : p₀ 0 * γ t 0 + p₀ 1 * γ t 1 = (1 - t) * (p₀ 0 ^ 2 + p₀ 1 ^ 2) := by
      simp only [γ, γc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc p₀ 0 * ((1 - t) * p₀ 0 + c * t * (1 - t) * v 0) +
            p₀ 1 * ((1 - t) * p₀ 1 + c * t * (1 - t) * v 1)
          = (1 - t) * (p₀ 0 ^ 2 + p₀ 1 ^ 2) + c * t * (1 - t) * (p₀ 0 * v 0 + p₀ 1 * v 1) := by ring
        _ = (1 - t) * (p₀ 0 ^ 2 + p₀ 1 ^ 2) := by rw [hpv_dot]; ring
    have hdot : (1 - t₁) * (p₀ 0 ^ 2 + p₀ 1 ^ 2) = (1 - t₂) * (p₀ 0 ^ 2 + p₀ 1 ^ 2) := by
      rw [← hdp t₁, ← hdp t₂, he0, he1]
    have hp_sq_pos : 0 < p₀ 0 ^ 2 + p₀ 1 ^ 2 := by rw [← euc2_norm_sq_expand p₀]; positivity
    linarith [mul_right_cancel₀ hp_sq_pos.ne' hdot]
  have hγ_imm : ∀ t, deriv γ t ≠ 0 := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => (1 - s) • p₀) ((-1 : ℝ) • p₀) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const p₀
    have h2 : HasDerivAt (fun s : ℝ => (c * s * (1 - s)) • v) ((c * (1 - 2 * t)) • v) t := by
      have ha0 : HasDerivAt (fun s : ℝ => c * s * (1 - s)) (c * 1 * (1 - t) + c * t * (0 - 1)) t :=
        ((hasDerivAt_id t).const_mul c).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
      exact (ha0.congr_deriv (by ring)).smul_const v
    have hd : deriv γ t = (-1 : ℝ) • p₀ + (c * (1 - 2 * t)) • v := (h1.add h2).deriv
    intro hz
    have hdot : p₀ 0 * (deriv γ t) 0 + p₀ 1 * (deriv γ t) 1 = -(p₀ 0 ^ 2 + p₀ 1 ^ 2) := by
      rw [hd]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc p₀ 0 * (-1 * p₀ 0 + c * (1 - 2 * t) * v 0) + p₀ 1 * (-1 * p₀ 1 + c * (1 - 2 * t) * v 1)
          = -(p₀ 0 ^ 2 + p₀ 1 ^ 2) + c * (1 - 2 * t) * (p₀ 0 * v 0 + p₀ 1 * v 1) := by ring
        _ = -(p₀ 0 ^ 2 + p₀ 1 ^ 2) := by rw [hpv_dot]; ring
    rw [hz, PiLp.zero_apply, PiLp.zero_apply, mul_zero, mul_zero, add_zero] at hdot
    have hp_sq_pos : 0 < p₀ 0 ^ 2 + p₀ 1 ^ 2 := by rw [← euc2_norm_sq_expand p₀]; positivity
    linarith
  let f (t : ℝ) : ℝ :=
    ‖rotAngle2D (γ t 0) torusBaseE0 - torusBaseE0‖ ^ 2 + ‖rotAngle2D (γ t 1) torusBaseE0 - torusBaseE0‖ ^ 2
  have hf_cont : Continuous f := by
    have hr := step1_contDiff_rotAngleBaseE0.continuous
    have h0' := (hr.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hγ_cd.continuous)).sub
      (continuous_const : Continuous (fun _ : ℝ => torusBaseE0))
    have h1' := (hr.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hγ_cd.continuous)).sub
      (continuous_const : Continuous (fun _ : ℝ => torusBaseE0))
    exact (h0'.norm.pow 2).add (h1'.norm.pow 2)
  have hγ00 : γ 0 0 = x₀ := by simp [γ, γc, p₀]
  have hγ01 : γ 0 1 = y₀ := by simp [γ, γc, p₀]
  have hf0 : 1 / 16 < f 0 := by
    change 1 / 16 < ‖rotAngle2D (γ 0 0) torusBaseE0 - torusBaseE0‖ ^ 2 + ‖rotAngle2D (γ 0 1) torusBaseE0 - torusBaseE0‖ ^ 2
    rw [hγ00, hγ01, hθ₀, hφ₀]; exact h0
  have hf1 : f 1 = 0 := by
    have hg10 : γ 1 0 = 0 := by simp [γ, γc]
    have hg11 : γ 1 1 = 0 := by simp [γ, γc]
    simp [f, hg10, hg11, rotAngle2D_zero]
  let S_lt : Set ℝ := {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ f t < 1 / 16}
  have hS_ne : S_lt.Nonempty := ⟨1, ⟨by norm_num, le_rfl⟩, by rw [hf1]; norm_num⟩
  have hS_bdd : BddBelow S_lt := ⟨0, fun t ht => ht.1.1⟩
  let t_bdy : ℝ := sInf S_lt
  have htbdy_pos : 0 < t_bdy := by
    have hO : IsOpen (f ⁻¹' Set.Ioi (1 / 16 : ℝ)) := isOpen_Ioi.preimage hf_cont
    obtain ⟨r, hr0, hr_sub⟩ := Metric.isOpen_iff.mp hO 0 hf0
    have hle : min r 1 ≤ t_bdy := le_csInf hS_ne fun t ht => by
      by_contra hlt; push Not at hlt
      have hdist : dist t 0 < r := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1.1]
        exact hlt.trans_le (min_le_left _ _)
      have : 1 / 16 < f t := hr_sub hdist
      linarith [ht.2]
    exact lt_of_lt_of_le (lt_min hr0 zero_lt_one) hle
  have htbdy_lt1 : t_bdy < 1 := by
    have hO : IsOpen (f ⁻¹' Set.Iio (1 / 16 : ℝ)) := isOpen_Iio.preimage hf_cont
    obtain ⟨r, hr0, hr_sub⟩ := Metric.isOpen_iff.mp hO 1 (show f 1 < 1 / 16 by rw [hf1]; norm_num)
    let t_in := 1 - min (r / 2) (1 / 2)
    have htin_mem : t_in ∈ S_lt := ⟨⟨by linarith [min_le_right (r / 2) (1 / 2 : ℝ)], by linarith [lt_min (half_pos hr0) (by norm_num : (0 : ℝ) < 1 / 2)]⟩,
      hr_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [lt_min (half_pos hr0) (by norm_num : (0 : ℝ) < 1 / 2)])]; linarith [min_le_left (r / 2) (1 / 2 : ℝ)])⟩
    exact (csInf_le hS_bdd htin_mem).trans_lt (by linarith [lt_min (half_pos hr0) (by norm_num : (0 : ℝ) < 1 / 2)])
  have hge_bdy : ∀ t ∈ Set.Icc (0 : ℝ) t_bdy, (1 / 16 : ℝ) ≤ f t := fun t ht => by
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · by_contra hlt_f; push Not at hlt_f
      have : t_bdy ≤ t := csInf_le hS_bdd ⟨⟨ht.1, hlt.le.trans htbdy_lt1.le⟩, hlt_f⟩
      linarith
    · by_contra hlt_f; push Not at hlt_f
      have hO : IsOpen (f ⁻¹' Set.Iio (1 / 16 : ℝ)) := isOpen_Iio.preimage hf_cont
      obtain ⟨r, hr0, hr_sub⟩ := Metric.isOpen_iff.mp hO t_bdy hlt_f
      let t' := t_bdy - min (r / 2) (t_bdy / 2)
      have ht'_mem : t' ∈ S_lt := ⟨⟨by linarith [min_le_right (r / 2) (t_bdy / 2)], by linarith [htbdy_lt1, lt_min (half_pos hr0) (half_pos htbdy_pos)]⟩,
        hr_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [lt_min (half_pos hr0) (half_pos htbdy_pos)])]; linarith [min_le_left (r / 2) (t_bdy / 2)])⟩
      have := csInf_le hS_bdd ht'_mem
      linarith [lt_min (half_pos hr0) (half_pos htbdy_pos)]
  refine ⟨γ, t_bdy, hγ_cd, htbdy_pos, htbdy_lt1, hγ_inj, hγ_imm,
    by rw [hγ00]; exact hθ₀, by rw [hγ01]; exact hφ₀, ?_, hge_bdy, ?_, ?_, hγc_in_Ioo c hc_abs⟩
  · intro t₁ ht₁ t₂ ht₂ h0eq h1eq
    by_cases h1z : t₁ = 0
    · by_cases h2z : t₂ = 0
      · rw [h1z, h2z]
      · have ht₂' : t₂ ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht₂.1 (Ne.symm h2z), ht₂.2⟩
        have hb2 := hγc_in_Ioo c hc_abs t₂ ht₂'
        have hx1 : γ t₁ 0 ∈ Set.Icc (-Real.pi) Real.pi := by rw [h1z, hγ00]; exact hx₀
        have hy1 : γ t₁ 1 ∈ Set.Icc (-Real.pi) Real.pi := by rw [h1z, hγ01]; exact hy₀
        have he0 := step1_rotAngle2D_inj_Ioo hx1 hb2.1 h0eq
        have he1 := step1_rotAngle2D_inj_Ioo hy1 hb2.2 h1eq
        exact hγ_inj (by ext i; fin_cases i <;> assumption)
    · have ht₁' : t₁ ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht₁.1 (Ne.symm h1z), ht₁.2⟩
      have hb1 := hγc_in_Ioo c hc_abs t₁ ht₁'
      by_cases h2z : t₂ = 0
      · have hx2 : γ t₂ 0 ∈ Set.Icc (-Real.pi) Real.pi := by rw [h2z, hγ00]; exact hx₀
        have hy2 : γ t₂ 1 ∈ Set.Icc (-Real.pi) Real.pi := by rw [h2z, hγ01]; exact hy₀
        have he0 := step1_rotAngle2D_inj_Ioo hx2 hb1.1 h0eq.symm
        have he1 := step1_rotAngle2D_inj_Ioo hy2 hb1.2 h1eq.symm
        exact hγ_inj (by ext i; fin_cases i; exact he0.symm; exact he1.symm)
      · have ht₂' : t₂ ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht₂.1 (Ne.symm h2z), ht₂.2⟩
        have hb2 := hγc_in_Ioo c hc_abs t₂ ht₂'
        have he0 := step1_rotAngle2D_inj_Ioo ⟨hb1.1.1.le, hb1.1.2.le⟩ hb2.1 h0eq
        have he1 := step1_rotAngle2D_inj_Ioo ⟨hb1.2.1.le, hb1.2.2.le⟩ hb2.2 h1eq
        exact hγ_inj (by ext i; fin_cases i <;> assumption)
  · intro δ hδ
    have hlt : t_bdy < min 1 (t_bdy + δ) := lt_min htbdy_lt1 (by linarith)
    obtain ⟨t_ex, htex_mem, htex_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hlt
    have htex_gt : t_bdy < t_ex := by
      rcases lt_or_eq_of_le (csInf_le hS_bdd htex_mem) with h | h
      · exact h
      · exfalso
        have hge_tb : (1 / 16 : ℝ) ≤ f (sInf S_lt) := hge_bdy t_bdy ⟨htbdy_pos.le, le_rfl⟩
        rw [h] at hge_tb; linarith [htex_mem.2]
    exact ⟨t_ex, ⟨htex_gt, htex_lt⟩, htex_mem.2⟩
  · intro t ht hBmem
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · have hEq : pi0 (γ 0) = (θ₀, φ₀) :=
        Prod.ext (Subtype.ext (by change rotAngle2D (γ 0 0) torusBaseE0 = θ₀.1; rw [hγ00]; exact hθ₀))
          (Subtype.ext (by change rotAngle2D (γ 0 1) torusBaseE0 = φ₀.1; rw [hγ01]; exact hφ₀))
      exact h0B (hEq ▸ hBmem)
    · exact hc_good ⟨hc_mem, t, ⟨hpos, ht.2⟩, hBmem⟩

end TorusExitArc

/-! ## Section 2 — Single & Full Torus-Core Push-Off -/

section PushOffTorusCores

private lemma step1_push_single_torus_crossing
    {K : Set M} {b_B : FramedDiskBoundary M K}
    (S_B : SmoothModelSurfaceStage4D b_B) (l : Fin S_B.toThickened.genus)
    (A V Z_prot : Set M) (hA_closed : IsClosed A) (hV_open : IsOpen V) (hZ_closed : IsClosed Z_prot)
    (hT_sub_V : S_B.torusMap l '' modelPuncturedTorusCore ⊆ V)
    (hT_disj_Z : Disjoint (S_B.torusMap l '' modelPuncturedTorusCore) Z_prot)
    (hA_disj_basis : Disjoint A (step1_surfaceBasisCoreSet S_B))
    (hFin : (A ∩ (S_B.torusMap l '' modelPuncturedTorusCore)).Finite)
    {p : M} (hp : p ∈ A ∩ (S_B.torusMap l '' modelPuncturedTorusCore))
    (hp_noseam : p ∉ S_B.baseMap '' (handleToEuc4 '' (punctureSeam S_B.toThickened.genus l ∩
      {q : StandardHandle | (q.2 : Euc2) = 0}))) :
    ∃ Φ : SmoothDiffeo4D M,
      (∀ x ∉ V, Φ x = x) ∧
      (∀ x ∈ Z_prot, Φ x = x) ∧
      (∀ x ∈ step1_surfaceBasisCoreSet S_B, Φ x = x) ∧
      MapsTo Φ V V ∧
      (Φ '' A) ∩ (S_B.torusMap l '' modelPuncturedTorusCore) =
        (A ∩ (S_B.torusMap l '' modelPuncturedTorusCore)) \ {p} := by
  classical
  let T_l : Set M := S_B.torusMap l '' modelPuncturedTorusCore
  rcases hp.2 with ⟨_, ⟨⟨θ₀, φ₀⟩, hθφ₀_mem, rfl⟩, hp_eq⟩
  have hθφ₀_int : (θ₀, φ₀) ∈ torusPuncturedInt2D := by
    change (1 / 16 : ℝ) < ‖(θ₀ : Euc2) - torusBaseE0‖ ^ 2 + ‖(φ₀ : Euc2) - torusBaseE0‖ ^ 2
    refine lt_of_le_of_ne hθφ₀_mem ?_
    intro hEq_bdy
    have hbdry : (θ₀, φ₀) ∈ torusPuncturedBdry := hEq_bdy.symm
    let α_s : BoundaryS1 := (S_B.seamParam l).symm ⟨(θ₀, φ₀), hbdry⟩
    let pa : attachingRegion := ⟨(boundaryS1ToD2 α_s, ⟨0, mem_closedBall_self zero_le_one⟩), α_s.2⟩
    have hgl := S_B.seam_glue l pa
    have hsp : S_B.seamParam l ⟨pa.1.1.1, pa.2⟩ = ⟨(θ₀, φ₀), hbdry⟩ := by
      have : (⟨pa.1.1.1, pa.2⟩ : BoundaryS1) = α_s := Subtype.ext rfl
      rw [this]; exact (S_B.seamParam l).apply_symm_apply _
    rw [hsp] at hgl
    apply hp_noseam
    refine ⟨handleToEuc4 (punctureSeamMap S_B.toThickened.genus S_B.genus_pos l pa),
      ⟨punctureSeamMap S_B.toThickened.genus S_B.genus_pos l pa, ⟨?_, rfl⟩, rfl⟩, hgl.trans hp_eq⟩
    change ‖punctureCenter S_B.toThickened.genus l + punctureRadius S_B.toThickened.genus • (α_s : Euc2) -
      punctureCenter S_B.toThickened.genus l‖ = punctureRadius S_B.toThickened.genus
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos S_B.genus_pos),
      mem_sphere_zero_iff_norm.mp α_s.2, mul_one]
  let B : Set (BoundaryS1 × BoundaryS1) :=
    {q | q ≠ (θ₀, φ₀) ∧ q ∈ torusPunctured2D ∧ S_B.torusMap l (torusThickMap q.1.1 q.2.1 0) ∈ A}
  have hB_fin : B.Finite := by
    have hinj : Set.InjOn (fun q : BoundaryS1 × BoundaryS1 => S_B.torusMap l (torusThickMap q.1.1 q.2.1 0)) B := by
      intro q₁ hq₁ q₂ hq₂ hEq
      have h1 : torusThickMap q₁.1.1 q₁.2.1 0 ∈ modelPuncturedTorus4D :=
        ⟨(q₁, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq₁.2.1, trivial⟩, rfl⟩
      have h2 : torusThickMap q₂.1.1 q₂.2.1 0 ∈ modelPuncturedTorus4D :=
        ⟨(q₂, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq₂.2.1, trivial⟩, rfl⟩
      have htw := S_B.injOn_torus l h1 h2 hEq
      exact congrArg Prod.fst (torusThickMap_injOn (a₁ := (q₁, ⟨0, mem_closedBall_self zero_le_one⟩))
        (a₂ := (q₂, ⟨0, mem_closedBall_self zero_le_one⟩)) htw)
    refine Finite.of_finite_image (hFin.subset ?_) hinj
    rintro _ ⟨q, hq, rfl⟩; exact ⟨hq.2.2, ⟨_, ⟨q, hq.2.1, rfl⟩, rfl⟩⟩
  have h0B : (θ₀, φ₀) ∉ B := fun h => h.1 rfl
  obtain ⟨γ, t_bdy, hγ_cd, htbdy_pos, htbdy_lt1, hγ_inj, hγ_imm, hγ0_th, hγ0_ph, hγ_pi_inj, hge_bdy, hexit, hγ_noB, hγ_Ioo⟩ :=
    step1_exists_torus_exit_arc hθφ₀_int hB_fin h0B
  have hθ₀_ne_anti : (θ₀ : Euc2) ≠ torusAntiE0 := fun hEq => by
    apply Set.disjoint_left.mp hA_disj_basis hp.1
    refine mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨true, (φ₀, ⟨0, ⟨le_rfl, zero_le_one⟩⟩), ?_⟩⟩
    rw [← hp_eq]; unfold basisCoreTransport; congr 1
    simp [basisCoreModelPoint, basisCoreAngles, basisCoreAntipode, hEq]
  have hφ₀_ne_anti : (φ₀ : Euc2) ≠ torusAntiE0 := fun hEq => by
    apply Set.disjoint_left.mp hA_disj_basis hp.1
    refine mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨false, (θ₀, ⟨0, ⟨le_rfl, zero_le_one⟩⟩), ?_⟩⟩
    rw [← hp_eq]; unfold basisCoreTransport; congr 1
    simp [basisCoreModelPoint, basisCoreAngles, basisCoreAntipode, hEq]
  have hTor4D_cpt : IsCompact modelPuncturedTorus4D := by
    have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hcl : IsClosed (torusPunctured2D ×ˢ (Set.univ : Set ClosedD2)) :=
      (isClosed_le continuous_const
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))).prod isClosed_univ
    have hcd : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => torusThickMap p.1.1.1 p.1.2.1 p.2.1) := by
      unfold torusThickMap
      refine contDiff_euc2ProdToEuc4.continuous.comp (Continuous.prodMk ?_ ?_)
      · exact (continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))).smul (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
      · exact (continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))).smul (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
    exact hcl.isCompact.image hcd
  obtain ⟨W_tor0, _, hWtor0_open, htor_Wtor0, hWtor0_dom, hWtor0_inj, _, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn (S_B.isOpen_torusOpenDom l) hTor4D_cpt
      (S_B.torus_subset_dom l) (S_B.contMDiffOn_torusMap l) (S_B.bij_fderiv_torusMap l) (S_B.injOn_torus l)
  let F : Euc4 → M := S_B.torusMap l ∘ step1_torusCover4D
  let U_cov : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < 1} ∩ step1_torusCover4D ⁻¹' W_tor0
  have hUcov_open : IsOpen U_cov :=
    (isOpen_lt euc4SndCLM.continuous.norm continuous_const).inter (hWtor0_open.preimage step1_contDiff_torusCover4D.continuous)
  have hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U_cov :=
    (S_B.contMDiffOn_torusMap l).comp step1_contDiff_torusCover4D.contMDiff.contMDiffOn fun _ hz => hWtor0_dom hz.2
  have hF_bij : ∀ z ∈ U_cov, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z) := fun z hz => by
    have hT_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F z) ∘ S_B.torusMap l) (step1_torusCover4D z) :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := F z)).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp (step1_torusCover4D z)
        ((S_B.contMDiffOn_torusMap l).contMDiffAt ((S_B.isOpen_torusOpenDom l).mem_nhds (hWtor0_dom hz.2)))
    have hT_diff : DifferentiableAt ℝ (chartAt Euc4 (F z) ∘ S_B.torusMap l) (step1_torusCover4D z) :=
      (contMDiffAt_iff_contDiffAt.mp hT_cd).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F z) ∘ S_B.torusMap l) ∘ step1_torusCover4D) z)
    rw [fderiv_comp z hT_diff (step1_contDiff_torusCover4D.differentiable (by simp) z)]
    have hzv : ‖(euc4ToEuc2Prod z).2‖ < 1 := hz.1
    exact (S_B.bij_fderiv_torusMap l _ (hWtor0_dom hz.2)).comp (step1_torusCover4D_bijective_fderiv (by linarith))
  let Q₀ : Set Euc4 := (fun t : ℝ => euc2ProdToEuc4 (γ t, 0)) '' Set.Icc 0 t_bdy
  have hQ0_cpt : IsCompact Q₀ := isCompact_Icc.image (euc2ProdToEuc4CLM.continuous.comp (hγ_cd.continuous.prodMk continuous_const))
  have hQ0_sub : Q₀ ⊆ U_cov := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨by simp, htor_Wtor0 ?_⟩
    let θt : BoundaryS1 := ⟨rotAngle2D (γ t 0) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    let φt : BoundaryS1 := ⟨rotAngle2D (γ t 1) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    exact ⟨((θt, φt), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hge_bdy t ht, trivial⟩, by simp [step1_torusCover4D, θt, φt]⟩
  have hQ0_inj : Set.InjOn F Q₀ := by
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ hEq
    have h1 := hWtor0_inj (hQ0_sub ⟨t₁, ht₁, rfl⟩).2 (hQ0_sub ⟨t₂, ht₂, rfl⟩).2 hEq
    have h0eq : rotAngle2D (γ t₁ 0) torusBaseE0 = rotAngle2D (γ t₂ 0) torusBaseE0 := by
      have := congrArg (fun w : Euc4 => (euc4ToEuc2Prod w).1) h1
      simpa [step1_torusCover4D, torusThickMap] using this
    have h1eq : rotAngle2D (γ t₁ 1) torusBaseE0 = rotAngle2D (γ t₂ 1) torusBaseE0 := by
      have := congrArg (fun w : Euc4 => (euc4ToEuc2Prod w).2) h1
      simpa [step1_torusCover4D, torusThickMap] using this
    rw [hγ_pi_inj t₁ ⟨ht₁.1, ht₁.2.trans htbdy_lt1.le⟩ t₂ ⟨ht₂.1, ht₂.2.trans htbdy_lt1.le⟩ h0eq h1eq]
  obtain ⟨W₀, inv, hW0_open, hQ0_W0, hW0_Ucov, hW0_inj, hFW0_open, hinv_cd, hleft, hright⟩ :=
    exists_open_diffeo_of_compact_injOn hUcov_open hQ0_cpt hQ0_sub hF_cd hF_bij hQ0_inj
  let Z_eff : Set M := Z_prot ∪ step1_surfaceBasisCoreSet S_B
  have hZeff_closed : IsClosed Z_eff := hZ_closed.union (step1_isCompact_surfaceBasisCoreSet S_B).isClosed
  let W : Set Euc4 := W₀ ∩ F ⁻¹' (V \ Z_eff)
  have hFc_W0 : ContinuousOn F W₀ := (hF_cd.mono hW0_Ucov).continuousOn
  have hW_open : IsOpen W := hFc_W0.isOpen_inter_preimage hW0_open (hV_open.sdiff hZeff_closed)
  have hFW_eq : F '' W = (F '' W₀) ∩ (V \ Z_eff) := by
    ext y; constructor
    · rintro ⟨z, ⟨hz0, hzVZ⟩, rfl⟩; exact ⟨⟨z, hz0, rfl⟩, hzVZ⟩
    · rintro ⟨⟨z, hz0, rfl⟩, hzVZ⟩; exact ⟨z, ⟨hz0, hzVZ⟩, rfl⟩
  have hFW_open : IsOpen (F '' W) := by rw [hFW_eq]; exact hFW0_open.inter (hV_open.sdiff hZeff_closed)
  have hQ0_W : Q₀ ⊆ W := by
    rintro _ ⟨t, ht, rfl⟩
    let θt : BoundaryS1 := ⟨rotAngle2D (γ t 0) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    let φt : BoundaryS1 := ⟨rotAngle2D (γ t 1) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    have hmem_Tl : F (euc2ProdToEuc4 (γ t, 0)) ∈ T_l :=
      ⟨_, ⟨(θt, φt), hge_bdy t ht, rfl⟩, by simp [F, step1_torusCover4D, θt, φt]⟩
    have hnot_basis : F (euc2ProdToEuc4 (γ t, 0)) ∉ step1_surfaceBasisCoreSet S_B := by
      intro hmem
      rcases mem_iUnion.mp hmem with ⟨l', hl'⟩
      rcases mem_iUnion.mp hl' with ⟨side, ⟨q, hEq⟩⟩
      have htor_self : torusThickMap θt.1 φt.1 0 ∈ modelPuncturedTorus4D :=
        ⟨((θt, φt), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hge_bdy t ht, trivial⟩, rfl⟩
      have htor_q : basisCoreModelPoint side q ∈ modelPuncturedTorus4D := basisCoreModelPoint_mem side q
      have hll : l' = l := by
        by_contra hne
        exact Set.disjoint_left.mp (S_B.torus_pw_disjoint hne) ⟨_, htor_q, hEq⟩
          ⟨_, htor_self, by simp [F, step1_torusCover4D, θt, φt]⟩
      subst l'
      have htm : basisCoreModelPoint side q = torusThickMap θt.1 φt.1 0 :=
        S_B.injOn_torus l htor_q htor_self (hEq.trans (by simp [F, step1_torusCover4D, θt, φt]))
      have hinv1 := basisCoreModelPoint_inv side q
      have hinv2 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θt.2) (mem_sphere_zero_iff_norm.mp φt.2)
        (by rw [norm_zero]; exact zero_le_one)
      have hθ_ne : (θt : Euc2) ≠ torusAntiE0 := by
        rcases eq_or_lt_of_le ht.1 with rfl | hpos
        · change rotAngle2D (γ 0 0) torusBaseE0 ≠ torusAntiE0; rw [hγ0_th]; exact hθ₀_ne_anti
        · exact step1_rotAngle2D_ne_antiE0_of_Ioo (hγ_Ioo t ⟨hpos, ht.2.trans htbdy_lt1.le⟩).1
      have hφ_ne : (φt : Euc2) ≠ torusAntiE0 := by
        rcases eq_or_lt_of_le ht.1 with rfl | hpos
        · change rotAngle2D (γ 0 1) torusBaseE0 ≠ torusAntiE0; rw [hγ0_ph]; exact hφ₀_ne_anti
        · exact step1_rotAngle2D_ne_antiE0_of_Ioo (hγ_Ioo t ⟨hpos, ht.2.trans htbdy_lt1.le⟩).2
      cases side
      · have hEqφ : (φt : Euc2) = torusAntiE0 := by
          have := congrArg torusThickInvPhi htm; rw [hinv1.2.1, hinv2.2.1] at this; exact this.symm
        exact hφ_ne hEqφ
      · have hEqθ : (θt : Euc2) = torusAntiE0 := by
          have := congrArg torusThickInvTheta htm; rw [hinv1.1, hinv2.1] at this; exact this.symm
        exact hθ_ne hEqθ
    refine ⟨hQ0_W0 ⟨t, ht, rfl⟩, hT_sub_V hmem_Tl, ?_⟩
    rintro (hZ | hB)
    · exact Set.disjoint_left.mp hT_disj_Z hmem_Tl hZ
    · exact hnot_basis hB
  have hW_core_eq0 : ∀ z ∈ W, F z ∈ T_l → (euc4ToEuc2Prod z).2 = 0 := fun z hz hTl => by
    rcases hTl with ⟨_, ⟨⟨θ, φ⟩, hθφ, rfl⟩, hEq⟩
    have h1 := hWtor0_inj (hW0_Ucov hz.1).2 (htor_Wtor0 ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hθφ, trivial⟩, rfl⟩) hEq.symm
    have hnv : ‖(euc4ToEuc2Prod z).2‖ < 1 := (hW0_Ucov hz.1).1
    have hv0_lt : |(euc4ToEuc2Prod z).2 0| < 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 0).trans_lt hnv
    have hv1_lt : |(euc4ToEuc2Prod z).2 1| < 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 1).trans_lt hnv
    have hfst := congrArg (fun w : Euc4 => ‖(euc4ToEuc2Prod w).1‖) h1
    have hsnd := congrArg (fun w : Euc4 => ‖(euc4ToEuc2Prod w).2‖) h1
    simp only [step1_torusCover4D, torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.zero_apply, mul_zero, add_zero, one_smul,
      norm_smul, Real.norm_eq_abs, norm_rotAngle2D, norm_torusBaseE0, mem_sphere_zero_iff_norm.mp θ.2,
      mem_sphere_zero_iff_norm.mp φ.2, mul_one] at hfst hsnd
    rw [abs_of_pos (by linarith [(abs_lt.mp hv0_lt).1])] at hfst
    rw [abs_of_pos (by linarith [(abs_lt.mp hv1_lt).1])] at hsnd
    ext i; fin_cases i
    · change (euc4ToEuc2Prod z).2 0 = 0; linarith
    · change (euc4ToEuc2Prod z).2 1 = 0; linarith
  -- Build open `U_arc ⊆ W_u` containing `γ '' Icc 0 t_bdy` on which `F0 u ∈ A → u = γ 0`!
  let F0 : Euc2 → M := fun u => F (euc2ProdToEuc4 (u, 0))
  let W_u : Set Euc2 := (fun u : Euc2 => euc2ProdToEuc4 (u, 0)) ⁻¹' W
  have hWu_open : IsOpen W_u := hW_open.preimage (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
  have hF0_cont : ContinuousOn F0 W_u :=
    (hFc_W0.mono inter_subset_left).comp (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn (fun _ hu => hu)
  have hF0_0 : F0 (γ 0) = p := by
    change S_B.torusMap l (torusThickMap (rotAngle2D (γ 0 0) torusBaseE0) (rotAngle2D (γ 0 1) torusBaseE0) 0) = p
    rw [hγ0_th, hγ0_ph]; exact hp_eq
  let g_dist (u : Euc2) : ℝ :=
    ‖rotAngle2D (u 0) torusBaseE0 - torusBaseE0‖ ^ 2 + ‖rotAngle2D (u 1) torusBaseE0 - torusBaseE0‖ ^ 2
  have hg_cont : Continuous g_dist := by
    have hr := step1_contDiff_rotAngleBaseE0.continuous
    exact ((hr.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).sub continuous_const).norm.pow 2 |>.add
      (((hr.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).sub continuous_const).norm.pow 2)
  have hB0_pre : IsOpen (W_u ∩ g_dist ⁻¹' Set.Ioi (1 / 16 : ℝ)) := hWu_open.inter (isOpen_Ioi.preimage hg_cont)
  have h0_B0pre : γ 0 ∈ W_u ∩ g_dist ⁻¹' Set.Ioi (1 / 16 : ℝ) := by
    refine ⟨hQ0_W ⟨0, ⟨le_rfl, htbdy_pos.le⟩, rfl⟩, ?_⟩
    change (1 / 16 : ℝ) < ‖rotAngle2D (γ 0 0) torusBaseE0 - torusBaseE0‖ ^ 2 + ‖rotAngle2D (γ 0 1) torusBaseE0 - torusBaseE0‖ ^ 2
    rw [hγ0_th, hγ0_ph]; exact hθφ₀_int
  let S_other : Set Euc2 := {u ∈ W_u ∩ g_dist ⁻¹' Set.Ioi (1 / 16 : ℝ) | F0 u ∈ A ∧ u ≠ γ 0}
  have hSother_fin : S_other.Finite := by
    have hinj : Set.InjOn F0 S_other := fun u₁ hu₁ u₂ hu₂ hEq => by
      have h1 := hW0_inj hu₁.1.1.1 hu₂.1.1.1 hEq
      simpa using congrArg (fun w : Euc4 => (euc4ToEuc2Prod w).1) h1
    refine Finite.of_finite_image (hFin.subset ?_) hinj
    rintro _ ⟨u, hu, rfl⟩; refine ⟨hu.2.1, ?_⟩
    let θu : BoundaryS1 := ⟨rotAngle2D (u 0) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    let φu : BoundaryS1 := ⟨rotAngle2D (u 1) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    have hgt : (1 / 16 : ℝ) < g_dist u := hu.1.2
    exact ⟨_, ⟨(θu, φu), hgt.le, rfl⟩, by simp [F0, F, step1_torusCover4D, θu, φu]⟩
  let B₀ : Set Euc2 := (W_u ∩ g_dist ⁻¹' Set.Ioi (1 / 16 : ℝ)) \ S_other
  have hB0_open : IsOpen B₀ := hB0_pre.sdiff hSother_fin.isClosed
  let U_arc : Set Euc2 := B₀ ∪ (W_u ∩ F0 ⁻¹' Aᶜ)
  have hUarc_open : IsOpen U_arc := hB0_open.union (hF0_cont.isOpen_inter_preimage hWu_open hA_closed.isOpen_compl)
  have hUarc_one : ∀ u ∈ U_arc, F0 u ∈ A → u = γ 0 := fun u hu hFA => by
    rcases hu with ⟨hu1, hu2⟩ | ⟨_, hnotA⟩
    · by_contra hne; exact hu2 ⟨hu1, hFA, hne⟩
    · exact absurd hFA hnotA
  have hγ_Uarc : ∀ t ∈ Set.Icc (0 : ℝ) t_bdy, γ t ∈ U_arc := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · exact Or.inl ⟨h0_B0pre, fun h => h.2.2 rfl⟩
    · refine Or.inr ⟨hQ0_W ⟨t, ht, rfl⟩, fun hFA => ?_⟩
      let θt : BoundaryS1 := ⟨rotAngle2D (γ t 0) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
      let φt : BoundaryS1 := ⟨rotAngle2D (γ t 1) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
      have hne : (θt, φt) ≠ (θ₀, φ₀) := fun hEq => by
        have h0eq : rotAngle2D (γ t 0) torusBaseE0 = rotAngle2D (γ 0 0) torusBaseE0 := by
          rw [hγ0_th]; exact congrArg (fun r => (r.1 : Euc2)) hEq
        have h1eq : rotAngle2D (γ t 1) torusBaseE0 = rotAngle2D (γ 0 1) torusBaseE0 := by
          rw [hγ0_ph]; exact congrArg (fun r => (r.2 : Euc2)) hEq
        have ht0 := hγ_pi_inj t ⟨ht.1, ht.2.trans htbdy_lt1.le⟩ 0 ⟨le_rfl, zero_le_one⟩ h0eq h1eq
        linarith
      exact hγ_noB t ⟨ht.1, ht.2.trans_lt htbdy_lt1⟩ ⟨hne, hge_bdy t ht, by simpa [F0, F, step1_torusCover4D, θt, φt] using hFA⟩
  -- Extend just past `t_bdy` inside `W_u ∩ U_arc` to a point `t_ex` strictly outside `torusPunctured2D`!
  have hJ_open : IsOpen (γ ⁻¹' (W_u ∩ U_arc)) := (hWu_open.inter hUarc_open).preimage hγ_cd.continuous
  have htbdy_J : t_bdy ∈ γ ⁻¹' (W_u ∩ U_arc) := ⟨hQ0_W ⟨t_bdy, ⟨htbdy_pos.le, le_rfl⟩, rfl⟩, hγ_Uarc t_bdy ⟨htbdy_pos.le, le_rfl⟩⟩
  obtain ⟨δ, hδ0, hδ_sub⟩ := Metric.isOpen_iff.mp hJ_open t_bdy htbdy_J
  obtain ⟨t_ex, htex_Ioo, htex_lt16⟩ := hexit δ hδ0
  have htex_pos : 0 < t_ex := htbdy_pos.trans htex_Ioo.1
  have hJ_all : ∀ t ∈ Set.Icc (0 : ℝ) t_ex, γ t ∈ W_u ∩ U_arc := fun t ht => by
    by_cases hle : t ≤ t_bdy
    · exact ⟨hQ0_W ⟨t, ⟨ht.1, hle⟩, rfl⟩, hγ_Uarc t ⟨ht.1, hle⟩⟩
    · push Not at hle
      refine hδ_sub (Metric.mem_ball.mpr ?_)
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      have : t_ex < t_bdy + δ := htex_Ioo.2.trans_le (min_le_right _ _)
      linarith [ht.2]
  -- Rescale `γ'(t) := γ (t_ex * t)` on `[0, 1]` and invoke `exists_singleCrossing_pushDown_of_flatArc`!
  let γ' : ℝ → Euc2 := fun t => γ (t_ex * t)
  have hγ'_cd : ContDiff ℝ ∞ γ' := hγ_cd.comp (contDiff_const.mul contDiff_id)
  have hγ'_inj : Function.Injective γ' := fun s₁ s₂ h => mul_left_cancel₀ htex_pos.ne' (hγ_inj h)
  have hγ'_imm : ∀ t, deriv γ' t ≠ 0 := fun t => by
    have hlin : HasDerivAt (fun s : ℝ => t_ex * s) t_ex t := by simpa using (hasDerivAt_id t).const_mul t_ex
    have hd : deriv γ' t = t_ex • deriv γ (t_ex * t) := by
      simpa [γ', Function.comp_def] using ((hγ_cd.differentiable (by simp) (t_ex * t)).hasDerivAt.scomp t hlin).deriv
    rw [hd]; exact smul_ne_zero htex_pos.ne' (hγ_imm _)
  let Q_ex : Set Euc4 := (fun t : ℝ => euc2ProdToEuc4 (γ' t, 0)) '' Set.Icc 0 1
  have hQex_cpt : IsCompact Q_ex := isCompact_Icc.image (euc2ProdToEuc4CLM.continuous.comp (hγ'_cd.continuous.prodMk continuous_const))
  have hQex_W : Q_ex ⊆ W := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hJ_all (t_ex * t) ⟨mul_nonneg htex_pos.le ht.1, by nlinarith [ht.2]⟩).1
  obtain ⟨s_rad, hsrad0, hsrad_W⟩ := hQex_cpt.exists_thickening_subset_open hW_open hQex_W
  let r_out : ℝ := s_rad / 2
  let r_in : ℝ := s_rad / 4
  have hrin : 0 < r_in := by positivity
  have hrio : r_in < r_out := by dsimp [r_in, r_out]; linarith
  have hγ'W : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w : Euc2, ‖w‖ ≤ r_out → euc2ProdToEuc4 (γ' t, w) ∈ W := fun t ht w hw => by
    refine hsrad_W (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (γ' t, 0), ⟨t, ht, rfl⟩, ?_⟩)
    rw [dist_eq_norm]
    have h := norm_euc2ProdToEuc4_sub_le (γ' t) w (γ' t) 0
    simp only [sub_self, norm_zero, sub_zero, zero_add] at h
    dsimp [r_out] at hw; linarith
  have hγ'U : γ' '' Set.Icc (0 : ℝ) 1 ⊆ U_arc := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hJ_all (t_ex * t) ⟨mul_nonneg htex_pos.le ht.1, by nlinarith [ht.2]⟩).2
  have hq_not_Tl : F (euc2ProdToEuc4 (γ' 1, 0)) ∉ T_l := by
    rintro ⟨_, ⟨⟨θ, φ⟩, hθφ, rfl⟩, hEq⟩
    have h1mem : euc2ProdToEuc4 (γ' 1, 0) ∈ W := hγ'W 1 ⟨zero_le_one, le_rfl⟩ 0 (by simp; positivity)
    have h1 := hWtor0_inj (hW0_Ucov h1mem.1).2 (htor_Wtor0 ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hθφ, trivial⟩, rfl⟩) hEq.symm
    have h0eq : rotAngle2D (γ t_ex 0) torusBaseE0 = (θ : Euc2) := by
      have := congrArg (fun w : Euc4 => (euc4ToEuc2Prod w).1) h1
      simpa [γ', step1_torusCover4D, torusThickMap] using this
    have h1eq : rotAngle2D (γ t_ex 1) torusBaseE0 = (φ : Euc2) := by
      have := congrArg (fun w : Euc4 => (euc4ToEuc2Prod w).2) h1
      simpa [γ', step1_torusCover4D, torusThickMap] using this
    have hge : (1 / 16 : ℝ) ≤ ‖(θ : Euc2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc2) - torusBaseE0‖ ^ 2 := hθφ
    rw [← h0eq, ← h1eq] at hge; linarith
  have hp_eq' : F (euc2ProdToEuc4 (γ' 0, 0)) = p := by simp [γ', F0] at hF0_0 ⊢; exact hF0_0
  obtain ⟨Φ, hΦout, hΦZ, hΦV, _, _, hΦEq⟩ := exists_singleCrossing_pushDown_of_flatArc
    hW_open hFW_open (hF_cd.mono (inter_subset_left.trans hW0_Ucov))
    (hinv_cd.mono (image_mono inter_subset_left)) (fun z hz => hleft z hz.1)
    (fun y hy => hright y (image_mono inter_subset_left hy))
    hγ'_cd hγ'_inj hγ'_imm hrin hrio hγ'W hUarc_open hγ'U A T_l Z_eff V
    (hp_eq'.symm ▸ hp)
    (by
      rintro y ⟨hyT, ⟨z, ⟨hzW, _, _⟩, rfl⟩⟩
      exact ⟨z, ⟨hzW, hW_core_eq0 z hzW hyT⟩, rfl⟩)
    (by
      rintro y ⟨⟨hyA, ⟨z, ⟨hzW, hzU, _⟩, rfl⟩⟩, ⟨w, ⟨hwW, hw0⟩, hEq⟩⟩
      have hwz : w = z := by
        calc w = inv (F w) := (hleft w hwW.1).symm
          _ = inv (F z) := congrArg inv hEq
          _ = z := hleft z hzW.1
      have hz0 : (euc4ToEuc2Prod z).2 = 0 := hwz ▸ hw0
      have hz_eq : euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0) = z := by rw [← hz0, euc2ProdToEuc4_euc4ToEuc2Prod]
      have hu_eq : (euc4ToEuc2Prod z).1 = γ 0 := hUarc_one _ hzU (by change F (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)) ∈ A; rw [hz_eq]; exact hyA)
      rw [mem_singleton_iff, ← hz_eq, hu_eq]; simp [γ'])
    hq_not_Tl
    (by rw [Set.disjoint_left]; rintro _ ⟨z, ⟨hzW, _, _⟩, rfl⟩ hZ; exact hzW.2.2 hZ)
    (by rintro _ ⟨z, ⟨hzW, _, _⟩, rfl⟩; exact hzW.2.1)
  rw [hp_eq'] at hΦEq
  exact ⟨Φ, fun x hxV => hΦout x fun hxL => hxV (by rcases hxL with ⟨z, ⟨hzW, _, _⟩, rfl⟩; exact hzW.2.1),
    fun x hx => hΦZ x (Or.inl hx), fun x hx => hΦZ x (Or.inr hx), hΦV, hΦEq⟩

/-- Pushes a closed set `A` off ALL punctured-torus cores `⋃ l, S_B.torusMap l '' modelPuncturedTorusCore`
via a single global `SmoothDiffeo4D M` supported in `V \ (Z_prot ∪ step1_surfaceBasisCoreSet S_B)`,
assuming `A` already avoids `step1_surfaceBasisCoreSet S_B` and every `punctureSeam` and meets
each `T_l` in finitely many points! -/
theorem step1_push_closed_off_all_torusCores
    {K : Set M} {b_B : FramedDiskBoundary M K}
    (S_B : SmoothModelSurfaceStage4D b_B)
    (A V Z_prot : Set M) (hA_closed : IsClosed A) (hV_open : IsOpen V) (hZ_closed : IsClosed Z_prot)
    (hT_sub_V : ∀ l, S_B.torusMap l '' modelPuncturedTorusCore ⊆ V)
    (hT_disj_Z : ∀ l, Disjoint (S_B.torusMap l '' modelPuncturedTorusCore) Z_prot)
    (hA_disj_basis : Disjoint A (step1_surfaceBasisCoreSet S_B))
    (hFin : ∀ l, (A ∩ (S_B.torusMap l '' modelPuncturedTorusCore)).Finite)
    (hNoSeam : ∀ l, Disjoint A (S_B.baseMap '' (handleToEuc4 '' (punctureSeam S_B.toThickened.genus l ∩
      {q : StandardHandle | (q.2 : Euc2) = 0})))) :
    ∃ Φ : SmoothDiffeo4D M,
      (∀ x ∉ V, Φ x = x) ∧
      (∀ x ∈ Z_prot, Φ x = x) ∧
      (∀ x ∈ step1_surfaceBasisCoreSet S_B, Φ x = x) ∧
      MapsTo Φ V V ∧
      ∀ l : Fin S_B.toThickened.genus,
        Disjoint (Φ '' A) (S_B.torusMap l '' modelPuncturedTorusCore) := by
  classical
  let g := S_B.toThickened.genus
  let T (l : Fin g) : Set M := S_B.torusMap l '' modelPuncturedTorusCore
  let Seam (l : Fin g) : Set M := S_B.baseMap '' (handleToEuc4 '' (punctureSeam g l ∩ {q : StandardHandle | (q.2 : Euc2) = 0}))
  have hT_cpt (l : Fin g) : IsCompact (T l) := by
    have hCore_cpt : IsCompact modelPuncturedTorusCore := by
      have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
      have hcl : IsClosed torusPunctured2D :=
        isClosed_le continuous_const
          ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
            (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
      have hcd : Continuous (fun p : BoundaryS1 × BoundaryS1 => torusThickMap p.1.1 p.2.1 0) := by
        have hEq : (fun p : BoundaryS1 × BoundaryS1 => torusThickMap p.1.1 p.2.1 0) =
            fun p => euc2ProdToEuc4 (p.1.1, p.2.1) := by
          funext p; unfold torusThickMap; simp only [PiLp.zero_apply, mul_zero, add_zero, one_smul]
        rw [hEq]
        exact contDiff_euc2ProdToEuc4.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
      exact hcl.isCompact.image hcd
    exact hCore_cpt.image_of_continuousOn
      ((S_B.contMDiffOn_torusMap l).continuousOn.mono (fun x hx => S_B.torus_subset_dom l (by
        rcases hx with ⟨p, hp, rfl⟩; exact ⟨(p, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hp, trivial⟩, rfl⟩)))
  -- First prove single-`l` clearing (protecting `Z_ext := Z_prot ∪ ⋃ l' ≠ l, T l'`).
  have hSingle_l : ∀ (l : Fin g) (A₀ : Set M) (Z₀ : Set M),
      IsClosed A₀ → IsClosed Z₀ → Disjoint (T l) Z₀ →
      Disjoint A₀ (step1_surfaceBasisCoreSet S_B) →
      (A₀ ∩ T l).Finite → Disjoint A₀ (Seam l) →
      ∃ Φ : SmoothDiffeo4D M,
        (∀ x ∉ V, Φ x = x) ∧ (∀ x ∈ Z₀, Φ x = x) ∧
        (∀ x ∈ step1_surfaceBasisCoreSet S_B, Φ x = x) ∧ MapsTo Φ V V ∧
        Disjoint (Φ '' A₀) (T l) := by
    intro l A₀ Z₀ hA₀c hZ₀c hTlZ hA₀b hF0 hNS0
    have hind : ∀ n : ℕ, ∀ A₁ : Set M, IsClosed A₁ → Disjoint A₁ (step1_surfaceBasisCoreSet S_B) →
        (A₁ ∩ T l).Finite → Disjoint A₁ (Seam l) → (A₁ ∩ T l).ncard = n →
        ∃ Φ : SmoothDiffeo4D M, (∀ x ∉ V, Φ x = x) ∧ (∀ x ∈ Z₀, Φ x = x) ∧
          (∀ x ∈ step1_surfaceBasisCoreSet S_B, Φ x = x) ∧ MapsTo Φ V V ∧
          Disjoint (Φ '' A₁) (T l) := by
      intro n; induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro A₁ hA₁c hA₁b hF₁ hNS₁ hn
        by_cases hE : A₁ ∩ T l = ∅
        · exact ⟨SmoothDiffeo4D.refl M, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ h => h,
            by simpa [SmoothDiffeo4D.refl] using Set.disjoint_iff_inter_eq_empty.mpr hE⟩
        · obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr hE
          have hp_ns : p ∉ Seam l := Set.disjoint_left.mp hNS₁ hp.1
          obtain ⟨Φ₁, hΦ₁out, hΦ₁Z, hΦ₁B, hΦ₁V, hΦ₁Eq⟩ :=
            step1_push_single_torus_crossing S_B l A₁ V Z₀ hA₁c hV_open hZ₀c (hT_sub_V l) hTlZ hA₁b hF₁ hp hp_ns
          have hA₂_cl : IsClosed (Φ₁ '' A₁) := by
            have : Φ₁ '' A₁ = Φ₁.toHomeomorph '' A₁ := rfl
            rw [this]; exact Φ₁.toHomeomorph.isClosedMap A₁ hA₁c
          have hA₂_b : Disjoint (Φ₁ '' A₁) (step1_surfaceBasisCoreSet S_B) := by
            rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hb
            have hfix : Φ₁ (Φ₁ x) = Φ₁ x := hΦ₁B (Φ₁ x) hb
            exact Set.disjoint_left.mp hA₁b hx (Φ₁.injective hfix ▸ hb)
          have hF₂ : ((Φ₁ '' A₁) ∩ T l).Finite := by rw [hΦ₁Eq]; exact hF₁.subset sdiff_subset
          have hNS₂ : Disjoint (Φ₁ '' A₁) (Seam l) := by
            rw [Set.disjoint_left]; intro y hyA hyS
            have hyT : y ∈ T l := by
              rcases hyS with ⟨_, ⟨q, ⟨hq_s, hq0⟩, rfl⟩, rfl⟩
              -- `punctureSeam` maps into `T l` via `seam_glue`!
              have hq' : ‖(q.1 : Euc2) - punctureCenter g l‖ = punctureRadius g := hq_s
              let u : Euc2 := (punctureRadius g)⁻¹ • ((q.1 : Euc2) - punctureCenter g l)
              have hu1 : ‖u‖ = 1 := by
                dsimp [u]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos S_B.genus_pos), hq',
                  inv_mul_cancel₀ (punctureRadius_pos S_B.genus_pos).ne']
              let pa : attachingRegion := ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, q.2), mem_sphere_zero_iff_norm.mpr hu1⟩
              have hp_eq : punctureSeamMap g S_B.genus_pos l pa = q := by
                refine Prod.ext (Subtype.ext ?_) rfl
                change punctureCenter g l + punctureRadius g • u = q.1.1
                dsimp [u]; rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos S_B.genus_pos).ne', one_smul, add_comm, sub_add_cancel]
              have hgl := S_B.seam_glue l pa; rw [hp_eq] at hgl
              rw [hgl, hq0]
              exact ⟨_, ⟨(S_B.seamParam l ⟨pa.1.1.1, pa.2⟩).1, le_of_eq (S_B.seamParam l ⟨pa.1.1.1, pa.2⟩).2.symm, rfl⟩, rfl⟩
            have hy_old : y ∈ (A₁ ∩ T l) \ {p} := hΦ₁Eq ▸ ⟨hyA, hyT⟩
            exact Set.disjoint_left.mp hNS₁ hy_old.1.1 hyS
          have hlt : ((Φ₁ '' A₁) ∩ T l).ncard < n := by rw [hΦ₁Eq, ← hn]; exact ncard_sdiff_singleton_lt_of_mem hp hF₁
          obtain ⟨Φ₂, hΦ₂out, hΦ₂Z, hΦ₂B, hΦ₂V, hΦ₂disj⟩ := ih _ hlt (Φ₁ '' A₁) hA₂_cl hA₂_b hF₂ hNS₂ rfl
          refine ⟨Φ₁.trans Φ₂, fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁out x hx, hΦ₂out x hx],
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁Z x hx, hΦ₂Z x hx],
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁B x hx, hΦ₂B x hx],
            fun x hx => hΦ₂V (hΦ₁V hx), ?_⟩
          change Disjoint ((Φ₂ ∘ Φ₁) '' A₁) (T l); rw [image_comp]; exact hΦ₂disj
    exact hind (A₀ ∩ T l).ncard A₀ hA₀c hA₀b hF0 hNS0 rfl
  -- Now induct over `s : Finset (Fin g)`, keeping ALL `T l'` (`l' ≠ l`) fixed pointwise!
  have hIter : ∀ s : Finset (Fin g), ∃ Φ : SmoothDiffeo4D M,
      (∀ x ∉ V, Φ x = x) ∧ (∀ x ∈ Z_prot, Φ x = x) ∧
      (∀ x ∈ step1_surfaceBasisCoreSet S_B, Φ x = x) ∧ MapsTo Φ V V ∧
      (∀ l ∈ s, Disjoint (Φ '' A) (T l)) ∧
      (∀ l ∉ s, (Φ '' A) ∩ T l = A ∩ T l) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      exact ⟨SmoothDiffeo4D.refl M, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ h => h,
        by simp, fun _ _ => by simp [SmoothDiffeo4D.refl]⟩
    | @insert l s hls ih =>
      obtain ⟨Φ, hΦout, hΦZ, hΦB, hΦV, hDone, hRem⟩ := ih
      let Z_ext : Set M := Z_prot ∪ ⋃ l' : {l' : Fin g // l' ≠ l}, T l'.1
      have hZext_cl : IsClosed Z_ext := hZ_closed.union (isClosed_iUnion_of_finite fun l' => (hT_cpt l'.1).isClosed)
      have hTl_Zext : Disjoint (T l) Z_ext := by
        refine (hT_disj_Z l).union_right (disjoint_iUnion_right.mpr fun l' => ?_)
        refine (S_B.torus_pw_disjoint l'.2.symm).mono ?_ ?_
        · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨_, ⟨(p, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hp, trivial⟩, rfl⟩, rfl⟩
        · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨_, ⟨(p, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hp, trivial⟩, rfl⟩, rfl⟩
      have hΦA_cl : IsClosed (Φ '' A) := Φ.toHomeomorph.isClosedMap A hA_closed
      have hΦA_b : Disjoint (Φ '' A) (step1_surfaceBasisCoreSet S_B) := by
        rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hb
        have hfix : Φ (Φ x) = Φ x := hΦB (Φ x) hb
        exact Set.disjoint_left.mp hA_disj_basis hx (Φ.injective hfix ▸ hb)
      have hEq_l : (Φ '' A) ∩ T l = A ∩ T l := hRem l hls
      have hNS_l : Disjoint (Φ '' A) (Seam l) := by
        rw [Set.disjoint_left]; intro y hyA hyS
        have hyT : y ∈ T l := by
          rcases hyS with ⟨_, ⟨q, ⟨hq_s, hq0⟩, rfl⟩, rfl⟩
          have hq' : ‖(q.1 : Euc2) - punctureCenter g l‖ = punctureRadius g := hq_s
          let u : Euc2 := (punctureRadius g)⁻¹ • ((q.1 : Euc2) - punctureCenter g l)
          have hu1 : ‖u‖ = 1 := by
            dsimp [u]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos S_B.genus_pos), hq',
              inv_mul_cancel₀ (punctureRadius_pos S_B.genus_pos).ne']
          let pa : attachingRegion := ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, q.2), mem_sphere_zero_iff_norm.mpr hu1⟩
          have hp_eq : punctureSeamMap g S_B.genus_pos l pa = q := by
            refine Prod.ext (Subtype.ext ?_) rfl
            change punctureCenter g l + punctureRadius g • u = q.1.1
            dsimp [u]; rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos S_B.genus_pos).ne', one_smul, add_comm, sub_add_cancel]
          have hgl := S_B.seam_glue l pa; rw [hp_eq] at hgl
          rw [hgl, hq0]
          exact ⟨_, ⟨(S_B.seamParam l ⟨pa.1.1.1, pa.2⟩).1, le_of_eq (S_B.seamParam l ⟨pa.1.1.1, pa.2⟩).2.symm, rfl⟩, rfl⟩
        have hy_old : y ∈ A ∩ T l := hEq_l ▸ ⟨hyA, hyT⟩
        exact Set.disjoint_left.mp (hNoSeam l) hy_old.1 hyS
      obtain ⟨Ψ, hΨout, hΨZext, hΨB, hΨV, hΨdisj⟩ :=
        hSingle_l l (Φ '' A) Z_ext hΦA_cl hZext_cl hTl_Zext hΦA_b (hEq_l.symm ▸ hFin l) hNS_l
      have hOther_inter : ∀ l' : Fin g, l' ≠ l → ((Ψ ∘ Φ) '' A) ∩ T l' = (Φ '' A) ∩ T l' := fun l' hne => by
        rw [image_comp]; ext y; constructor
        · rintro ⟨⟨x, hx, rfl⟩, hyT⟩
          have hfix : Ψ (Ψ x) = Ψ x := hΨZext (Ψ x) (Or.inr (mem_iUnion.mpr ⟨⟨l', hne⟩, hyT⟩))
          have hx_eq : x = Ψ x := Ψ.injective hfix.symm
          exact ⟨hx_eq ▸ hx, hyT⟩
        · rintro ⟨hyA, hyT⟩
          exact ⟨⟨y, hyA, hΨZext y (Or.inr (mem_iUnion.mpr ⟨⟨l', hne⟩, hyT⟩))⟩, hyT⟩
      refine ⟨Φ.trans Ψ,
        fun x hx => by change Ψ (Φ x) = x; rw [hΦout x hx, hΨout x hx],
        fun x hx => by change Ψ (Φ x) = x; rw [hΦZ x hx, hΨZext x (Or.inl hx)],
        fun x hx => by change Ψ (Φ x) = x; rw [hΦB x hx, hΨB x hx],
        fun x hx => hΨV (hΦV hx), ?_, ?_⟩
      · intro l' hl'
        rcases Finset.mem_insert.mp hl' with rfl | hl's
        · change Disjoint ((Ψ ∘ Φ) '' A) (T l'); rw [image_comp]; exact hΨdisj
        · have hne : l' ≠ l := fun h => hls (h ▸ hl's)
          rw [Set.disjoint_iff_inter_eq_empty]
          change ((Ψ ∘ Φ) '' A) ∩ T l' = ∅
          rw [hOther_inter l' hne]
          exact Set.disjoint_iff_inter_eq_empty.mp (hDone l' hl's)
      · intro l' hl'
        have hne : l' ≠ l := fun h => hl' (Finset.mem_insert.mpr (Or.inl h))
        change ((Ψ ∘ Φ) '' A) ∩ T l' = A ∩ T l'
        rw [hOther_inter l' hne]
        exact hRem l' (fun h => hl' (Finset.mem_insert.mpr (Or.inr h)))
  obtain ⟨Φ, hΦout, hΦZ, hΦB, hΦV, hDone, _⟩ := hIter Finset.univ
  exact ⟨Φ, hΦout, hΦZ, hΦB, hΦV, fun l => hDone l (Finset.mem_univ l)⟩

end PushOffTorusCores

end Poincare4DModern.Core
