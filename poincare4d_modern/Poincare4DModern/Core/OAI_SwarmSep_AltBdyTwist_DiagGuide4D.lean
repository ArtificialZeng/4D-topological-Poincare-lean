import Poincare4DModern.Core.OAI_SwarmSep_ExteriorSphere4D

/-!
# Local Diagonal Guiding Disc & Bump-Shift Reparametrization (`OAI_SwarmSep_AltBdyTwist_DiagGuide4D`)

Provides the exact local 4D transverse-intersection geometry required to shift
`discSelfInterSignSum` by any prescribed `±1` using `OAI_SwarmSep_ExteriorSphere4D.disc_tube_along_guiding_arc_into_cap_4d`
while keeping the attaching boundary `b_self` identically fixed and staying strictly inside an
arbitrary open neighborhood `V_hit` of the unique transverse hit `p_hit = D_self(u_hit) = D_merid(0)`:

1. **Part 1 — 2D Compactly Supported Bump-Shift Diffeomorphism (`bumpShift2D`, `SmoothCap4D.reparamBumpShift`)**:
   Constructs an orientation-preserving `C^∞` diffeomorphism `φ : Euc2 → Euc2` fixing `{‖u‖ ≥ 1/2}`
   pointwise and translating `{‖u‖ ≤ 1/12}` rigidly by `+c • e₀`, lifting `D_merid : SmoothCap4D b_merid`
   to `D_merid' : SmoothCap4D b_merid` with identical boundary, range, open interior, and `{2/3 ≤ ‖u‖}`
   collar, while moving the unique intersection with `D_self` from `0` to `w_hit = -c • e₀` and freeing `0`.
2. **Part 2 — Local Straightened Transverse Chart & Smooth Radial Ball Clamp (`clampBall4D`, `exists_transverse_straight_chart_4d`)**:
   Using `G(x, y) := e(D_self(u_hit + x)) + e(D_merid(y)) - e(p_hit)` in `e := chartAt Euc4 p_hit`,
   builds a maximal-atlas chart `e_Φ` around `p_hit` in which `D_self` is identically the horizontal
   slice `(x, 0)` and `D_merid` is identically the vertical slice `(0, y)`.
3. **Part 3 — Local Affine Diagonal Guiding Disc (`exists_local_diag_guiding_disc_4d`)**:
   Inside `e_Φ`, constructs a globally smooth embedded framed disc `F_aux : CInfFramedDisc b_F`
   avoiding `p_hit` and any closed `A_avoid ∌ p_hit`, hitting `D_self` uniquely and transversely at
   `(y_D, x_start)` and `D_merid'` uniquely and transversely at `(0, x_end)`, with **exact prescribed
   sign product** `sign(F_aux, D_self) * sign(F_aux, D_merid') = if target_flip then -1 else 1`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Topology Manifold ContDiff BigOperators

/-! ## Part 1 — 2D Compactly Supported Bump-Shift Diffeomorphism & Cap Reparametrization -/

section BumpShift2D

/-- Smooth 2D box bump supported in `Metric.ball (0 : Euc2) (1 / 2)` (via `(-1/4, 1/4)^2`),
equal to `1` on `[-1/12, 1/12]^2`. -/
def altBdyBoxBump2D (u : Euc2) : ℝ :=
  smoothBoxBump1D (-(1 / 4 : ℝ)) (1 / 4) (u 0) *
  smoothBoxBump1D (-(1 / 4 : ℝ)) (1 / 4) (u 1)

lemma contDiff_altBdyBoxBump2D : ContDiff ℝ ∞ altBdyBoxBump2D := by
  unfold altBdyBoxBump2D
  exact ((contDiff_smoothBoxBump1D _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
    ((contDiff_smoothBoxBump1D _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)

lemma altBdyBoxBump2D_eq_zero_of_ge_half {u : Euc2} (hu : (1 / 2 : ℝ) ≤ ‖u‖) :
    altBdyBoxBump2D u = 0 := by
  unfold altBdyBoxBump2D
  have hnot : ¬ (u 0 ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4) ∧ u 1 ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)) := by
    rintro ⟨h0, h1⟩
    have ha0 : |u 0| < 1 / 4 := abs_lt.mpr ⟨h0.1, h0.2⟩
    have ha1 : |u 1| < 1 / 4 := abs_lt.mpr ⟨h1.1, h1.2⟩
    have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := euc2_norm_sq_expand u
    have hs0 : u 0 ^ 2 < (1 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; exact (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mpr ha0
    have hs1 : u 1 ^ 2 < (1 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; exact (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mpr ha1
    nlinarith only [hu, hsq, hs0, hs1]
  rw [not_and_or] at hnot
  rcases hnot with h0 | h1
  · rw [smoothBoxBump1D_eq_zero_of_not_mem (by norm_num) h0, zero_mul]
  · rw [smoothBoxBump1D_eq_zero_of_not_mem (by norm_num) h1, mul_zero]

lemma altBdyBoxBump2D_eq_one_of_norm_le {u : Euc2} (hu : ‖u‖ ≤ 1 / 12) :
    altBdyBoxBump2D u = 1 := by
  unfold altBdyBoxBump2D
  have h0 : |u 0| ≤ 1 / 12 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u (0 : Fin 2)).trans hu
  have h1 : |u 1| ≤ 1 / 12 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u (1 : Fin 2)).trans hu
  have hb0 : smoothBoxBump1D (-(1 / 4 : ℝ)) (1 / 4) (u 0) = 1 :=
    smoothBoxBump1D_eq_one_of_mem (by norm_num) (by linarith only [(abs_le.mp h0).1])
      (by linarith only [(abs_le.mp h0).2])
  have hb1 : smoothBoxBump1D (-(1 / 4 : ℝ)) (1 / 4) (u 1) = 1 :=
    smoothBoxBump1D_eq_one_of_mem (by norm_num) (by linarith only [(abs_le.mp h1).1])
      (by linarith only [(abs_le.mp h1).2])
  rw [hb0, hb1, mul_one]

/-- Compactly supported 2D bump translation `u ↦ u + altBdyBoxBump2D u • v`. -/
def altBdyBumpShift2D (v : Euc2) (u : Euc2) : Euc2 :=
  u + altBdyBoxBump2D u • v

lemma contDiff_altBdyBumpShift2D (v : Euc2) : ContDiff ℝ ∞ (altBdyBumpShift2D v) :=
  contDiff_id.add (contDiff_altBdyBoxBump2D.smul contDiff_const)

lemma altBdyBumpShift2D_eq_id_of_ge_half (v : Euc2) {u : Euc2} (hu : (1 / 2 : ℝ) ≤ ‖u‖) :
    altBdyBumpShift2D v u = u := by
  unfold altBdyBumpShift2D
  rw [altBdyBoxBump2D_eq_zero_of_ge_half hu, zero_smul, add_zero]

lemma altBdyBumpShift2D_eq_add_of_norm_le (v : Euc2) {u : Euc2} (hu : ‖u‖ ≤ 1 / 12) :
    altBdyBumpShift2D v u = u + v := by
  unfold altBdyBumpShift2D
  rw [altBdyBoxBump2D_eq_one_of_norm_le hu, one_smul]

lemma altBdyBumpShift2D_eventuallyEq_add (v : Euc2) {u : Euc2} (hu : ‖u‖ < 1 / 12) :
    altBdyBumpShift2D v =ᶠ[𝓝 u] fun x => x + v := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hu] with x hx
  exact altBdyBumpShift2D_eq_add_of_norm_le v hx.le

/-- Global `C^∞` diffeomorphism threshold for `altBdyBumpShift2D`: for small `‖v‖ < δ_v`,
`altBdyBumpShift2D v` is a global bijection of `Euc2` with bijective `fderiv` everywhere,
preserving `‖u‖ < 1`, `‖u‖ ≤ 1`, and `‖u‖ < 1/2`, and fixing `{1/2 ≤ ‖u‖}` pointwise! -/
theorem exists_altBdyBumpShift2D_thresh :
    ∃ δ_v : ℝ, 0 < δ_v ∧ δ_v ≤ 1 / 24 ∧ ∀ v : Euc2, ‖v‖ < δ_v →
      Function.Bijective (altBdyBumpShift2D v) ∧
      (∀ u : Euc2, Function.Bijective (fderiv ℝ (altBdyBumpShift2D v) u)) ∧
      (∀ u : Euc2, ‖u‖ < 1 / 2 ↔ ‖altBdyBumpShift2D v u‖ < 1 / 2) ∧
      (∀ u : Euc2, ‖u‖ < 1 ↔ ‖altBdyBumpShift2D v u‖ < 1) ∧
      (∀ u : Euc2, ‖u‖ ≤ 1 ↔ ‖altBdyBumpShift2D v u‖ ≤ 1) := by
  have hcd := contDiff_altBdyBoxBump2D
  have hfd_cont : Continuous (fderiv ℝ altBdyBoxBump2D) := hcd.continuous_fderiv (by simp)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Euc2) (1 / 2)).exists_bound_of_continuousOn hfd_cont.continuousOn
  let M : ℝ := max 1 B
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hnorm_le : ∀ u : Euc2, ‖fderiv ℝ altBdyBoxBump2D u‖ ≤ M := fun u => by
    by_cases hu : u ∈ Metric.closedBall (0 : Euc2) (1 / 2)
    · exact (hB u hu).trans (le_max_right _ _)
    · have hopen : IsOpen (Metric.closedBall (0 : Euc2) (1 / 2))ᶜ := Metric.isClosed_closedBall.isOpen_compl
      have hev : altBdyBoxBump2D =ᶠ[𝓝 u] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hu) fun w hw => by
          apply altBdyBoxBump2D_eq_zero_of_ge_half
          by_contra hlt; push Not at hlt
          exact hw (mem_closedBall_zero_iff.mpr hlt.le)
      rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ)]; simp [hM_pos.le]
  refine ⟨min (1 / 24) (1 / (2 * M)), lt_min (by norm_num) (by positivity), min_le_left _ _, fun v hv => ?_⟩
  have hv_M : ‖v‖ < 1 / (2 * M) := lt_of_lt_of_le hv (min_le_right _ _)
  have hlip : ∀ u₁ u₂ : Euc2, ‖(altBdyBoxBump2D u₁ • v) - (altBdyBoxBump2D u₂ • v)‖ ≤ (1 / 2 : ℝ) * ‖u₁ - u₂‖ := by
    intro u₁ u₂
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := altBdyBoxBump2D) (s := Set.univ) (C := M)
      (fun x _ => hcd.differentiable (by simp) x)
      (fun x _ => hnorm_le x) convex_univ (mem_univ u₂) (mem_univ u₁)
    rw [Real.norm_eq_abs] at hmv
    have h1 : |altBdyBoxBump2D u₁ - altBdyBoxBump2D u₂| * ‖v‖ ≤ (M * ‖u₁ - u₂‖) * (1 / (2 * M)) :=
      mul_le_mul hmv hv_M.le (norm_nonneg v) (by positivity)
    have h2 : (M * ‖u₁ - u₂‖) * (1 / (2 * M)) = (1 / 2 : ℝ) * ‖u₁ - u₂‖ := by
      field_simp [hM_pos.ne']
    linarith only [h1, h2]
  have hinj : Function.Injective (altBdyBumpShift2D v) := by
    intro u₁ u₂ hEq
    have hsub : u₁ - u₂ = (altBdyBoxBump2D u₂ • v) - (altBdyBoxBump2D u₁ • v) := by
      unfold altBdyBumpShift2D at hEq
      exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using hEq)
    have hn : ‖u₁ - u₂‖ ≤ (1 / 2 : ℝ) * ‖u₁ - u₂‖ := by
      calc ‖u₁ - u₂‖ = ‖(altBdyBoxBump2D u₂ • v) - (altBdyBoxBump2D u₁ • v)‖ := by rw [hsub]
        _ ≤ (1 / 2 : ℝ) * ‖u₂ - u₁‖ := hlip u₂ u₁
        _ = (1 / 2 : ℝ) * ‖u₁ - u₂‖ := by rw [norm_sub_rev]
    have h0 : ‖u₁ - u₂‖ = 0 := by linarith only [hn, norm_nonneg (u₁ - u₂)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hsurj : Function.Surjective (altBdyBumpShift2D v) := by
    intro y
    let g : Euc2 → Euc2 := fun u => y - altBdyBoxBump2D u • v
    have hg_lip : ContractingWith (⟨1 / 2, by norm_num⟩ : NNReal) g := by
      refine ⟨NNReal.coe_lt_coe.mp (show (1 / 2 : ℝ) < 1 by norm_num),
        LipschitzWith.of_dist_le_mul fun u₁ u₂ => ?_⟩
      change dist (y - altBdyBoxBump2D u₁ • v) (y - altBdyBoxBump2D u₂ • v) ≤ (1 / 2 : ℝ) * dist u₁ u₂
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left]
      calc ‖altBdyBoxBump2D u₂ • v - altBdyBoxBump2D u₁ • v‖
          ≤ (1 / 2 : ℝ) * ‖u₂ - u₁‖ := hlip u₂ u₁
        _ = (1 / 2 : ℝ) * ‖u₁ - u₂‖ := by rw [norm_sub_rev]
    let u : Euc2 := hg_lip.fixedPoint g
    have hu : g u = u := hg_lip.fixedPoint_isFixedPt
    refine ⟨u, ?_⟩
    have hEq : y - altBdyBoxBump2D u • v = u := hu
    exact (sub_eq_iff_eq_add.mp hEq).symm
  have hbij_fd : ∀ u : Euc2, Function.Bijective (fderiv ℝ (altBdyBumpShift2D v) u) := fun u => by
    have hfd : fderiv ℝ (altBdyBumpShift2D v) u =
        ContinuousLinearMap.id ℝ Euc2 + (fderiv ℝ altBdyBoxBump2D u).smulRight v := by
      have h1 : HasFDerivAt (fun x : Euc2 => x) (ContinuousLinearMap.id ℝ Euc2) u := hasFDerivAt_id u
      have h2 : HasFDerivAt (fun x : Euc2 => altBdyBoxBump2D x • v)
          ((fderiv ℝ altBdyBoxBump2D u).smulRight v) u :=
        (hcd.differentiable (by simp) u).hasFDerivAt.smul_const v
      exact (h1.add h2).fderiv
    have hfd_inj : Function.Injective (fderiv ℝ (altBdyBumpShift2D v) u) := by
      rw [hfd]
      intro w₁ w₂ hEq
      have hsub : w₁ - w₂ = -(((fderiv ℝ altBdyBoxBump2D u) (w₁ - w₂)) • v) := by
        have h0 : (ContinuousLinearMap.id ℝ Euc2 + (fderiv ℝ altBdyBoxBump2D u).smulRight v) (w₁ - w₂) = 0 := by
          rw [map_sub, hEq, sub_self]
        simp only [add_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.smulRight_apply] at h0
        exact eq_neg_of_add_eq_zero_left h0
      have hn : ‖w₁ - w₂‖ ≤ (1 / 2 : ℝ) * ‖w₁ - w₂‖ := by
        calc ‖w₁ - w₂‖ = ‖-(((fderiv ℝ altBdyBoxBump2D u) (w₁ - w₂)) • v)‖ := congrArg norm hsub
          _ = |(fderiv ℝ altBdyBoxBump2D u) (w₁ - w₂)| * ‖v‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
          _ ≤ (‖fderiv ℝ altBdyBoxBump2D u‖ * ‖w₁ - w₂‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right
                (by rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
          _ ≤ (M * ‖w₁ - w₂‖) * (1 / (2 * M)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hnorm_le u) (norm_nonneg _)) hv_M.le
                (norm_nonneg v) (by positivity)
          _ = (1 / 2 : ℝ) * ‖w₁ - w₂‖ := by field_simp [hM_pos.ne']
      exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith only [hn, norm_nonneg (w₁ - w₂)]))
    exact ⟨hfd_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hfd_inj⟩
  have hhalf : ∀ u : Euc2, ‖u‖ < 1 / 2 ↔ ‖altBdyBumpShift2D v u‖ < 1 / 2 := fun u => by
    constructor
    · intro hlt
      by_contra hge; push Not at hge
      have hfix : altBdyBumpShift2D v (altBdyBumpShift2D v u) = altBdyBumpShift2D v u :=
        altBdyBumpShift2D_eq_id_of_ge_half v hge
      have heq := hinj hfix
      rw [heq] at hge; linarith only [hlt, hge]
    · intro hlt
      by_contra hge; push Not at hge
      rw [altBdyBumpShift2D_eq_id_of_ge_half v hge] at hlt; linarith only [hlt, hge]
  have hone_lt : ∀ u : Euc2, ‖u‖ < 1 ↔ ‖altBdyBumpShift2D v u‖ < 1 := fun u => by
    by_cases hu : ‖u‖ < 1 / 2
    · exact ⟨fun _ => lt_trans ((hhalf u).mp hu) (by norm_num), fun _ => lt_trans hu (by norm_num)⟩
    · rw [altBdyBumpShift2D_eq_id_of_ge_half v (not_lt.mp hu)]
  have hone_le : ∀ u : Euc2, ‖u‖ ≤ 1 ↔ ‖altBdyBumpShift2D v u‖ ≤ 1 := fun u => by
    by_cases hu : ‖u‖ < 1 / 2
    · exact ⟨fun _ => le_of_lt (lt_trans ((hhalf u).mp hu) (by norm_num)),
        fun _ => le_of_lt (lt_trans hu (by norm_num))⟩
    · rw [altBdyBumpShift2D_eq_id_of_ge_half v (not_lt.mp hu)]
  exact ⟨⟨hinj, hsurj⟩, hbij_fd, hhalf, hone_lt, hone_le⟩

/-- Reparametrize a `SmoothCap4D b` on the base disk by `altBdyBumpShift2D v` (`‖v‖ < δ_v`),
preserving `b`, `range`, open interior, `{2/3 ≤ ‖u‖}` collar, and injectivity! -/
def SmoothCap4D.reparamAltBdyBumpShift
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (v : Euc2)
    (hbij : Function.Bijective (altBdyBumpShift2D v))
    (hbij_fd : ∀ u : Euc2, Function.Bijective (fderiv ℝ (altBdyBumpShift2D v) u))
    (hone_lt : ∀ u : Euc2, ‖u‖ < 1 ↔ ‖altBdyBumpShift2D v u‖ < 1)
    (hone_le : ∀ u : Euc2, ‖u‖ ≤ 1 ↔ ‖altBdyBumpShift2D v u‖ ≤ 1) :
    SmoothCap4D b := by
  let Φ4 : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (altBdyBumpShift2D v (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hΦ4_cd : ContDiff ℝ ∞ Φ4 :=
    euc2ProdToEuc4CLM.contDiff.comp
      (((contDiff_altBdyBumpShift2D v).comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
  have hΦ4_bij_fd : ∀ z : Euc4, Function.Bijective (fderiv ℝ Φ4 z) := fun z => by
    have hfd : HasFDerivAt Φ4
        ((euc4ProdCLE.symm : (Euc2 × Euc2) →L[ℝ] Euc4).comp
          (((fderiv ℝ (altBdyBumpShift2D v) (euc4ToEuc2Prod z).1).prodMap
            (ContinuousLinearMap.id ℝ Euc2)).comp (euc4ProdCLE : Euc4 →L[ℝ] (Euc2 × Euc2)))) z := by
      have hd1 := ((contDiff_altBdyBumpShift2D v).differentiable (by simp) _).hasFDerivAt.comp
        (euc4ToEuc2Prod z) hasFDerivAt_fst
      have hd2 : HasFDerivAt (fun p : Euc2 × Euc2 => p.2)
          ((ContinuousLinearMap.id ℝ Euc2).comp (ContinuousLinearMap.snd ℝ Euc2 Euc2))
          (euc4ToEuc2Prod z) := by simpa using hasFDerivAt_snd
      exact euc4ProdCLE.symm.hasFDerivAt.comp z ((hd1.prodMk hd2).comp z euc4ProdCLE.hasFDerivAt)
    rw [hfd.fderiv]
    exact euc4ProdCLE.symm.bijective.comp
      (((hbij_fd _).prodMap Function.bijective_id).comp euc4ProdCLE.bijective)
  let mapH : StandardHandle → StandardHandle := fun p =>
    (⟨altBdyBumpShift2D v p.1.1, mem_closedBall_zero_iff.mpr ((hone_le p.1.1).mp (mem_closedBall_zero_iff.mp p.1.2))⟩,
      p.2)
  have hmapH_eq : ∀ p : StandardHandle, Φ4 (handleToEuc4 p) = handleToEuc4 (mapH p) := fun p => by
    dsimp only [Φ4, mapH, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hmapH_cont : Continuous mapH :=
    (((contDiff_altBdyBumpShift2D v).continuous.comp
      (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk continuous_snd
  have hmapH_inj : Function.Injective mapH := fun p₁ p₂ h => by
    apply Prod.ext
    · exact Subtype.ext (hbij.1 (congrArg (fun q : StandardHandle => q.1.1) h))
    · exact (Prod.mk.inj h).2
  have hmapH_surj : Function.Surjective mapH := fun q => by
    obtain ⟨u, hu⟩ := hbij.2 q.1.1
    refine ⟨(⟨u, mem_closedBall_zero_iff.mpr ((hone_le u).mpr (hu.symm ▸ mem_closedBall_zero_iff.mp q.1.2))⟩, q.2), ?_⟩
    exact Prod.ext (Subtype.ext hu) rfl
  let extM : Euc4 → M := C.disc.extMap ∘ Φ4
  have hext_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extM :=
    C.disc.contMDiff_extMap.comp hΦ4_cd.contMDiff
  have hext_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (extM (handleToEuc4 p)) ∘ extM) (handleToEuc4 p)) := fun p => by
    let c := chartAt Euc4 (extM (handleToEuc4 p))
    have hc_cd : ContDiffAt ℝ ∞ (c ∘ C.disc.extMap) (Φ4 (handleToEuc4 p)) :=
      contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source _ _))).comp (Φ4 (handleToEuc4 p))
            C.disc.contMDiff_extMap.contMDiffAt
    have heq : c ∘ extM = (c ∘ C.disc.extMap) ∘ Φ4 := rfl
    rw [heq, fderiv_comp (handleToEuc4 p) (hc_cd.differentiableAt (by simp)) (hΦ4_cd.differentiable (by simp) _)]
    have hCb : Function.Bijective
        (fderiv ℝ (chartAt Euc4 (C.disc.extMap (handleToEuc4 (mapH p))) ∘ C.disc.extMap)
          (handleToEuc4 (mapH p))) := C.bij_fderiv (mapH p)
    have hCb' : Function.Bijective (fderiv ℝ (c ∘ C.disc.extMap) (Φ4 (handleToEuc4 p))) := by
      simpa only [hmapH_eq p, c, extM, Function.comp_apply] using hCb
    exact hCb'.comp (hΦ4_bij_fd (handleToEuc4 p))
  exact
    { disc :=
        { framing := ⟨fun p => C.disc.framing (mapH p), C.disc.framing.continuous.comp hmapH_cont⟩
          agrees_boundary := fun p => by
            have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
            have hmp : mapH p.1 = p.1 := by
              apply Prod.ext
              · apply Subtype.ext
                exact altBdyBumpShift2D_eq_id_of_ge_half v (by linarith only [hp1])
              · rfl
            change C.disc.framing (mapH p.1) = b.map p
            rw [hmp]; exact C.disc.agrees_boundary p
          disjoint_K := C.disc.disjoint_K.mono_left (by
            rintro _ ⟨p, rfl⟩; exact ⟨mapH p, rfl⟩)
          locally_injective := fun p => by
            obtain ⟨U, hU_nhds, hU_inj⟩ := C.disc.locally_injective (mapH p)
            exact ⟨mapH ⁻¹' U, hmapH_cont.continuousAt.preimage_mem_nhds hU_nhds,
              fun q₁ hq₁ q₂ hq₂ hEq => hmapH_inj (hU_inj hq₁ hq₂ hEq)⟩
          extMap := extM
          contMDiff_extMap := hext_sm
          extMap_eq := fun p => by
            change C.disc.extMap (Φ4 (handleToEuc4 p)) = C.disc.framing (mapH p)
            rw [hmapH_eq p, C.disc.extMap_eq] }
      bij_fderiv := hext_bij
      open_disj_bdy := C.open_disj_bdy.mono_left (by
        rintro _ ⟨p, hp, rfl⟩
        exact ⟨mapH p, mem_ball_zero_iff.mpr ((hone_lt p.1.1).mp (mem_ball_zero_iff.mp hp)), rfl⟩) }

lemma SmoothCap4D.reparamAltBdyBumpShift_core_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (v : Euc2) (hbij hbij_fd hone_lt hone_le) (u : Euc2) :
    discCoreMap4D (C.reparamAltBdyBumpShift v hbij hbij_fd hone_lt hone_le).disc u =
      discCoreMap4D C.disc (altBdyBumpShift2D v u) := by
  change C.disc.extMap (euc2ProdToEuc4 (altBdyBumpShift2D v (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).1,
      (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).2)) =
    C.disc.extMap (euc2ProdToEuc4 (altBdyBumpShift2D v u, 0))
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

lemma SmoothCap4D.reparamAltBdyBumpShift_framing_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (v : Euc2) (hbij hbij_fd hone_lt hone_le) (p : StandardHandle) :
    (C.reparamAltBdyBumpShift v hbij hbij_fd hone_lt hone_le).disc.framing p =
      C.disc.framing (⟨altBdyBumpShift2D v p.1.1,
        mem_closedBall_zero_iff.mpr ((hone_le p.1.1).mp (mem_closedBall_zero_iff.mp p.1.2))⟩, p.2) := rfl

lemma SmoothCap4D.reparamAltBdyBumpShift_range_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (v : Euc2) (hbij hbij_fd hone_lt hone_le) :
    Set.range (C.reparamAltBdyBumpShift v hbij hbij_fd hone_lt hone_le).disc.framing =
      Set.range C.disc.framing := by
  ext y; constructor
  · rintro ⟨p, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨u, hu⟩ := hbij.2 q.1.1
    refine ⟨(⟨u, mem_closedBall_zero_iff.mpr ((hone_le u).mpr (hu.symm ▸ mem_closedBall_zero_iff.mp q.1.2))⟩, q.2), ?_⟩
    rw [C.reparamAltBdyBumpShift_framing_eq]
    congr 1; exact Prod.ext (Subtype.ext hu) rfl

lemma SmoothCap4D.reparamAltBdyBumpShift_open_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (v : Euc2) (hbij hbij_fd hone_lt hone_le) :
    (C.reparamAltBdyBumpShift v hbij hbij_fd hone_lt hone_le).disc.framing ''
        {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
  ext y; constructor
  · rintro ⟨p, hp, hy⟩
    rw [C.reparamAltBdyBumpShift_framing_eq] at hy
    exact ⟨⟨⟨altBdyBumpShift2D v p.1.1,
        mem_closedBall_zero_iff.mpr ((hone_le p.1.1).mp (mem_closedBall_zero_iff.mp p.1.2))⟩, p.2⟩,
      mem_ball_zero_iff.mpr ((hone_lt p.1.1).mp (mem_ball_zero_iff.mp hp)), hy⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨u, hu⟩ := hbij.2 q.1.1
    have hu_lt : ‖u‖ < 1 := (hone_lt u).mpr (hu.symm ▸ mem_ball_zero_iff.mp hq)
    refine ⟨(⟨u, mem_closedBall_zero_iff.mpr hu_lt.le⟩, q.2), mem_ball_zero_iff.mpr hu_lt, ?_⟩
    rw [C.reparamAltBdyBumpShift_framing_eq]
    congr 1; exact Prod.ext (Subtype.ext hu) rfl

lemma SmoothCap4D.reparamAltBdyBumpShift_collar_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (v : Euc2) (hbij hbij_fd hone_lt hone_le)
    {p : StandardHandle} (hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc2)‖) :
    (C.reparamAltBdyBumpShift v hbij hbij_fd hone_lt hone_le).disc.framing p = C.disc.framing p := by
  rw [C.reparamAltBdyBumpShift_framing_eq]
  congr 1; exact Prod.ext (Subtype.ext (altBdyBumpShift2D_eq_id_of_ge_half v hp)) rfl

lemma SmoothCap4D.reparamAltBdyBumpShift_injective
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (v : Euc2) (hbij hbij_fd hone_lt hone_le) (hC_inj : Function.Injective C.disc.framing) :
    Function.Injective (C.reparamAltBdyBumpShift v hbij hbij_fd hone_lt hone_le).disc.framing := by
  intro p₁ p₂ hEq
  have h1 := hC_inj hEq
  apply Prod.ext
  · exact Subtype.ext (hbij.1 (congrArg (fun q : StandardHandle => q.1.1) h1))
  · exact (Prod.mk.inj h1).2

end BumpShift2D

/-! ## Part 2 — Smooth Radial Ball Clamp & Local Straightened Transverse Chart -/

section TransverseStraightChart

/-- Smooth radial clamp `Euc4 → Metric.ball 0 R` that equals `id` identically on `{‖z‖ ≤ R / 2}`
and maps ALL of `Euc4` strictly inside `Metric.ball (0 : Euc4) R`! -/
def altBdyClampBall4D (R : ℝ) (z : Euc4) : Euc4 :=
  (1 - Real.smoothTransition ((‖z‖ ^ 2 - (R / 2) ^ 2) / (R / 2) ^ 2)) • z

lemma contDiff_altBdyClampBall4D (R : ℝ) : ContDiff ℝ ∞ (altBdyClampBall4D R) := by
  unfold altBdyClampBall4D
  have hsq : ContDiff ℝ ∞ (fun z : Euc4 => ‖z‖ ^ 2) := by
    have heq : (fun z : Euc4 => ‖z‖ ^ 2) = fun z => z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
      funext z
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact (((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.pow 2)).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.pow 2)).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.pow 2))
  exact (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((hsq.sub contDiff_const).div_const _))).smul contDiff_id

lemma altBdyClampBall4D_eq_self {R : ℝ} (hR : 0 < R) {z : Euc4} (hz : ‖z‖ ≤ R / 2) :
    altBdyClampBall4D R z = z := by
  unfold altBdyClampBall4D
  have hle : (‖z‖ ^ 2 - (R / 2) ^ 2) / (R / 2) ^ 2 ≤ 0 := by
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    nlinarith only [hz, norm_nonneg z, hR]
  rw [Real.smoothTransition.zero_of_nonpos hle, sub_zero, one_smul]

lemma altBdyClampBall4D_mem_ball {R : ℝ} (hR : 0 < R) (z : Euc4) :
    altBdyClampBall4D R z ∈ Metric.ball (0 : Euc4) R := by
  rw [mem_ball_zero_iff]
  unfold altBdyClampBall4D
  by_cases hz : ‖z‖ < R
  · have h0 : 0 ≤ 1 - Real.smoothTransition ((‖z‖ ^ 2 - (R / 2) ^ 2) / (R / 2) ^ 2) := by
      linarith [Real.smoothTransition.le_one (x := (‖z‖ ^ 2 - (R / 2) ^ 2) / (R / 2) ^ 2)]
    have h1 : 1 - Real.smoothTransition ((‖z‖ ^ 2 - (R / 2) ^ 2) / (R / 2) ^ 2) ≤ 1 := by
      linarith [Real.smoothTransition.nonneg (x := (‖z‖ ^ 2 - (R / 2) ^ 2) / (R / 2) ^ 2)]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    nlinarith only [hz, h1, norm_nonneg z]
  · push Not at hz
    have hge1 : 1 ≤ (‖z‖ ^ 2 - (R / 2) ^ 2) / (R / 2) ^ 2 := by
      rw [one_le_div (by positivity)]
      nlinarith only [hz, hR]
    rw [Real.smoothTransition.one_of_one_le hge1, sub_self, zero_smul, norm_zero]
    exact hR

/-- **Local Straightened Transverse Intersection Chart (`exists_transverse_straight_chart_4d`)**:
Given `D_self` and `D_merid` intersecting transversely at `(u_hit, 0)` with `u_hit ∈ OpenD2`,
constructs `r₀ > 0` and a maximal-atlas chart `e_Φ : OpenPartialHomeomorph M Euc4` with
`e_Φ.target = Metric.ball 0 r₀`, `e_Φ.source ⊆ V_open`, such that:
- `e_Φ.symm (euc2ProdToEuc4 (x, 0)) = discCoreMap4D D_self.disc (u_hit.1 + x)` for all `‖x‖ < r₀`,
- `e_Φ.symm (euc2ProdToEuc4 (0, y)) = discCoreMap4D D_merid.disc y` for all `‖y‖ < r₀`! -/
theorem exists_transverse_straight_chart_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b_self b_merid : FramedDiskBoundary M K}
    (D_self : SmoothCap4D b_self) (D_merid : SmoothCap4D b_merid)
    {u_hit : ClosedD2} (hu_open : (u_hit : Euc2) ∈ OpenD2)
    (hHit_eq : D_self.disc.core u_hit = D_merid.disc.core ⟨0, mem_closedBall_self zero_le_one⟩)
    (hHit_tr : IsManifoldTransverseAt 4 (discCoreMap4D D_self.disc) (discCoreMap4D D_merid.disc) u_hit.1 0)
    (V_open : Set M) (hV_open : IsOpen V_open) (hHit_V : D_self.disc.core u_hit ∈ V_open) :
    ∃ (r₀ : ℝ) (e_Φ : OpenPartialHomeomorph M Euc4),
      0 < r₀ ∧ r₀ ≤ 1 / 4 ∧
      ‖(u_hit : Euc2)‖ + r₀ < 1 ∧
      e_Φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M ∧
      e_Φ.target = Metric.ball (0 : Euc4) r₀ ∧
      e_Φ.source ⊆ V_open ∧
      (∀ x : Euc2, ‖x‖ < r₀ →
        e_Φ.symm (euc2ProdToEuc4 (x, 0)) = discCoreMap4D D_self.disc (u_hit.1 + x)) ∧
      (∀ y : Euc2, ‖y‖ < r₀ →
        e_Φ.symm (euc2ProdToEuc4 (0, y)) = discCoreMap4D D_merid.disc y) := by
  classical
  let p_hit : M := D_self.disc.core u_hit
  have hHit_core : discCoreMap4D D_self.disc u_hit.1 = p_hit :=
    D_self.disc.extMap_eq (u_hit, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hMerid_core : discCoreMap4D D_merid.disc 0 = p_hit :=
    (D_merid.disc.extMap_eq (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩)).trans
      hHit_eq.symm
  let c := chartAt Euc4 p_hit
  have hc_max : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hp_src : p_hit ∈ c.source := mem_chart_source Euc4 p_hit
  have hp_tgt : c p_hit ∈ c.target := c.map_source hp_src
  have hD_sm : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D_self.disc) :=
    D_self.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hM_sm : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D_merid.disc) :=
    D_merid.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  let α_loc : Euc2 → Euc4 := fun x => c (discCoreMap4D D_self.disc (u_hit.1 + x))
  let β_loc : Euc2 → Euc4 := fun y => c (discCoreMap4D D_merid.disc y)
  have hα_cd : ContDiffAt ℝ ∞ α_loc 0 := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (fun x : Euc2 => discCoreMap4D D_self.disc (u_hit.1 + x)) 0 :=
      hD_sm.contMDiffAt.comp 0 (contDiff_const.add contDiff_id).contMDiff.contMDiffAt
    have h0 : discCoreMap4D D_self.disc (u_hit.1 + 0) = p_hit := by rw [add_zero]; exact hHit_core
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c (discCoreMap4D D_self.disc (u_hit.1 + 0)) := by
      rw [h0]; exact (contMDiffOn_of_mem_maximalAtlas hc_max).contMDiffAt (c.open_source.mem_nhds hp_src)
    exact contMDiffAt_iff_contDiffAt.mp (h2.comp 0 h1)
  have hβ_cd : ContDiffAt ℝ ∞ β_loc 0 := by
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c (discCoreMap4D D_merid.disc 0) := by
      rw [hMerid_core]; exact (contMDiffOn_of_mem_maximalAtlas hc_max).contMDiffAt (c.open_source.mem_nhds hp_src)
    exact contMDiffAt_iff_contDiffAt.mp (h2.comp 0 hM_sm.contMDiffAt)
  let G : Euc4 → Euc4 := fun z => α_loc (euc4ToEuc2Prod z).1 + β_loc (euc4ToEuc2Prod z).2 - c p_hit
  have hG_0 : G 0 = c p_hit := by
    have h01 : (euc4ToEuc2Prod (0 : Euc4)).1 = 0 := by ext i; fin_cases i <;> rfl
    have h02 : (euc4ToEuc2Prod (0 : Euc4)).2 = 0 := by ext i; fin_cases i <;> rfl
    dsimp only [G, α_loc, β_loc]
    rw [h01, h02, add_zero, hHit_core, hMerid_core]; abel
  have hG_cd : ContDiffAt ℝ ∞ G 0 := by
    have hα_c : ContDiffAt ℝ ∞ α_loc (euc4FstCLM 0) := by rw [map_zero]; exact hα_cd
    have hβ_c : ContDiffAt ℝ ∞ β_loc (euc4SndCLM 0) := by rw [map_zero]; exact hβ_cd
    exact ((hα_c.comp 0 euc4FstCLM.contDiff.contDiffAt).add
      (hβ_c.comp 0 euc4SndCLM.contDiff.contDiffAt)).sub contDiffAt_const
  -- Compute `fderiv ℝ G 0` and prove bijectivity from `hHit_tr`!
  have hG_fd_bij : Function.Bijective (fderiv ℝ G 0) := by
    have hdα0 : HasFDerivAt α_loc (fderiv ℝ α_loc 0) (euc4FstCLM 0) := by
      rw [map_zero]; exact (hα_cd.differentiableAt (by simp)).hasFDerivAt
    have hdβ0 : HasFDerivAt β_loc (fderiv ℝ β_loc 0) (euc4SndCLM 0) := by
      rw [map_zero]; exact (hβ_cd.differentiableAt (by simp)).hasFDerivAt
    have hdα : HasFDerivAt (fun z : Euc4 => α_loc (euc4ToEuc2Prod z).1)
        ((fderiv ℝ α_loc 0).comp euc4FstCLM) 0 :=
      hdα0.comp 0 euc4FstCLM.hasFDerivAt
    have hdβ : HasFDerivAt (fun z : Euc4 => β_loc (euc4ToEuc2Prod z).2)
        ((fderiv ℝ β_loc 0).comp euc4SndCLM) 0 :=
      hdβ0.comp 0 euc4SndCLM.hasFDerivAt
    have hfd_G : fderiv ℝ G 0 = (fderiv ℝ α_loc 0).comp euc4FstCLM + (fderiv ℝ β_loc 0).comp euc4SndCLM := by
      have h := (hdα.add hdβ).sub_const (c p_hit)
      exact h.fderiv
    have hα_fd_eq : fderiv ℝ α_loc 0 = fderiv ℝ (c ∘ discCoreMap4D D_self.disc) u_hit.1 := by
      have hDc : DifferentiableAt ℝ (c ∘ discCoreMap4D D_self.disc) u_hit.1 := by
        have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c (discCoreMap4D D_self.disc u_hit.1) := by
          rw [hHit_core]; exact (contMDiffOn_of_mem_maximalAtlas hc_max).contMDiffAt (c.open_source.mem_nhds hp_src)
        exact (contMDiffAt_iff_contDiffAt.mp (h2.comp u_hit.1 hD_sm.contMDiffAt)).differentiableAt (by simp)
      have htr : HasFDerivAt (fun x : Euc2 => u_hit.1 + x) (ContinuousLinearMap.id ℝ Euc2) 0 :=
        (hasFDerivAt_id (0 : Euc2)).const_add u_hit.1
      have hDc0 : HasFDerivAt (c ∘ discCoreMap4D D_self.disc)
          (fderiv ℝ (c ∘ discCoreMap4D D_self.disc) u_hit.1) (u_hit.1 + 0) := by
        rw [add_zero]; exact hDc.hasFDerivAt
      have hcomp_fd := hDc0.comp (0 : Euc2) htr
      rw [ContinuousLinearMap.comp_id] at hcomp_fd
      exact hcomp_fd.fderiv
    have hsurj : Function.Surjective (fderiv ℝ G 0) := by
      have htop : LinearMap.range (fderiv ℝ (c ∘ discCoreMap4D D_self.disc) u_hit.1).toLinearMap ⊔
          LinearMap.range (fderiv ℝ (c ∘ discCoreMap4D D_merid.disc) 0).toLinearMap = ⊤ := by
        simpa only [c, p_hit, hHit_core] using hHit_tr (hHit_core.trans hMerid_core.symm)
      intro w
      have hw : w ∈ (⊤ : Submodule ℝ Euc4) := Submodule.mem_top
      rw [← htop, Submodule.mem_sup] at hw
      rcases hw with ⟨w₁, ⟨x, hx⟩, w₂, ⟨y, hy⟩, hsum⟩
      refine ⟨euc2ProdToEuc4 (x, y), ?_⟩
      rw [hfd_G, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        hα_fd_eq]
      change (fderiv ℝ (c ∘ discCoreMap4D D_self.disc) u_hit.1) (euc4ToEuc2Prod (euc2ProdToEuc4 (x, y))).1 +
        (fderiv ℝ (c ∘ discCoreMap4D D_merid.disc) 0) (euc4ToEuc2Prod (euc2ProdToEuc4 (x, y))).2 = w
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact (congrArg₂ (· + ·) hx hy).trans hsum
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩
  -- Build open neighborhood `U_G` around `0` where `G` is `C^∞`, bijective `fderiv`, maps into `c.target`,
  -- and `c.symm ∘ G` maps into `V_open`!
  let Φ : Euc4 → M := c.symm ∘ G
  have hΦ_0 : Φ 0 = p_hit := by dsimp only [Φ, Function.comp_apply]; rw [hG_0, c.left_inv hp_src]
  have hΦ_sm_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ 0 := by
    have hcs : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c.symm (G 0) := by
      rw [hG_0]; exact (contMDiffOn_symm_of_mem_maximalAtlas hc_max).contMDiffAt (c.open_target.mem_nhds hp_tgt)
    exact hcs.comp 0 hG_cd.contMDiffAt
  -- Local open diffeomorphism of `G` via `ContDiffAt.toOpenPartialHomeomorph` (Inverse Function Theorem):
  let L_G : Euc4 ≃L[ℝ] Euc4 :=
    ContinuousLinearEquiv.ofBijective (fderiv ℝ G 0) (LinearMap.ker_eq_bot.mpr hG_fd_bij.1)
      (LinearMap.range_eq_top.mpr hG_fd_bij.2)
  have hG_strict : HasStrictFDerivAt G (L_G : Euc4 →L[ℝ] Euc4) 0 :=
    hG_cd.hasStrictFDerivAt (by simp)
  let eG := hG_strict.toOpenPartialHomeomorph G
  have h0_eG : (0 : Euc4) ∈ eG.source := hG_strict.mem_toOpenPartialHomeomorph_source
  -- Shrink open neighborhood around `0` so `G` is `C^∞`, regular, injective, and maps into `c.target ∩ c.symm ⁻¹' V_open`!
  have hG_tgt_evt : ∀ᶠ z in 𝓝 (0 : Euc4), G z ∈ c.target :=
    (hG_cd.continuousAt).preimage_mem_nhds (c.open_target.mem_nhds (hG_0 ▸ hp_tgt))
  have hΦ_V_evt : ∀ᶠ z in 𝓝 (0 : Euc4), Φ z ∈ V_open :=
    hΦ_sm_at.continuousAt.preimage_mem_nhds (hV_open.mem_nhds (hΦ_0 ▸ hHit_V))
  have hD_src_evt : ∀ᶠ x in 𝓝 (0 : Euc2), discCoreMap4D D_self.disc (u_hit.1 + x) ∈ c.source := by
    have h1 : ContinuousAt (fun x : Euc2 => discCoreMap4D D_self.disc (u_hit.1 + x)) 0 :=
      (hD_sm.continuous.comp (continuous_const.add continuous_id)).continuousAt
    exact h1.preimage_mem_nhds (c.open_source.mem_nhds (by rw [add_zero, hHit_core]; exact hp_src))
  have hM_src_evt : ∀ᶠ y in 𝓝 (0 : Euc2), discCoreMap4D D_merid.disc y ∈ c.source :=
    hM_sm.continuous.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds (hMerid_core ▸ hp_src))
  -- Also bijectivity of `fderiv ℝ G z` on a neighborhood of `0` via continuity of `det (fderiv ℝ G z)`:
  have hG_bij_evt : ∀ᶠ z in 𝓝 (0 : Euc4), Function.Bijective (fderiv ℝ G z) := by
    have hfd_cont : ContinuousAt (fun z => LinearMap.det (fderiv ℝ G z).toLinearMap) 0 := by
      have h1 : ContinuousAt (fderiv ℝ G) 0 := hG_cd.continuousAt_fderiv (by simp)
      have h2 : Continuous (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) := by
        have heq : (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) =
            fun L => Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
              (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis L.toLinearMap) := by
          funext L; rw [LinearMap.det_toMatrix]
        rw [heq]
        refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
        have hcomp : (fun L : Euc4 →L[ℝ] Euc4 =>
            LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
              (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis L.toLinearMap i j) =
            fun L => (L ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j)) i := by
          funext L; rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]; rfl
        rw [hcomp]
        exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          (ContinuousLinearMap.apply ℝ Euc4 ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j)).continuous
      exact h2.continuousAt.comp h1
    have hdet0 : LinearMap.det (fderiv ℝ G 0).toLinearMap ≠ 0 := by
      have hcomp : (L_G.symm : Euc4 →ₗ[ℝ] Euc4).comp (fderiv ℝ G 0).toLinearMap = LinearMap.id := by
        apply LinearMap.ext; intro v; exact L_G.symm_apply_apply v
      have hdet := congrArg LinearMap.det hcomp
      rw [LinearMap.det_comp, LinearMap.det_id] at hdet
      exact right_ne_zero_of_mul_eq_one hdet
    filter_upwards [hfd_cont.preimage_mem_nhds (isOpen_ne.mem_nhds hdet0)] with z hz
    have hu : IsUnit ((fderiv ℝ G z).toLinearMap : Module.End ℝ Euc4) :=
      (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz)
    let invL : Euc4 →ₗ[ℝ] Euc4 := (hu.unit⁻¹ : (Module.End ℝ Euc4)ˣ).val
    have hmul : invL.comp (fderiv ℝ G z).toLinearMap = LinearMap.id := hu.unit.inv_mul
    have hinj : Function.Injective (fderiv ℝ G z) := fun a b hab => by
      have ha : invL (fderiv ℝ G z a) = a := LinearMap.congr_fun hmul a
      have hb : invL (fderiv ℝ G z b) = b := LinearMap.congr_fun hmul b
      exact ha.symm.trans ((congrArg invL hab).trans hb)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have h1_src : ∀ᶠ z in 𝓝 (0 : Euc4), discCoreMap4D D_self.disc (u_hit.1 + (euc4ToEuc2Prod z).1) ∈ c.source :=
    (euc4FstCLM.continuous.continuousAt (x := (0 : Euc4))).eventually
      (by simpa only [show euc4FstCLM (0 : Euc4) = 0 from map_zero _] using hD_src_evt)
  have h2_src : ∀ᶠ z in 𝓝 (0 : Euc4), discCoreMap4D D_merid.disc (euc4ToEuc2Prod z).2 ∈ c.source :=
    (euc4SndCLM.continuous.continuousAt (x := (0 : Euc4))).eventually
      (by simpa only [show euc4SndCLM (0 : Euc4) = 0 from map_zero _] using hM_src_evt)
  have hG_cont_evt : ∀ᶠ z in 𝓝 (0 : Euc4), ContDiffAt ℝ ∞ G z := by
    filter_upwards [h1_src, h2_src] with z hz1 hz2
    have hm1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (fun w : Euc4 => discCoreMap4D D_self.disc (u_hit.1 + (euc4ToEuc2Prod w).1)) z :=
      hD_sm.contMDiffAt.comp z ((contDiff_const.add euc4FstCLM.contDiff).contMDiff.contMDiffAt)
    have hm2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (fun w : Euc4 => discCoreMap4D D_merid.disc (euc4ToEuc2Prod w).2) z :=
      hM_sm.contMDiffAt.comp z euc4SndCLM.contDiff.contMDiff.contMDiffAt
    have hc1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c (discCoreMap4D D_self.disc (u_hit.1 + (euc4ToEuc2Prod z).1)) :=
      (contMDiffOn_of_mem_maximalAtlas hc_max).contMDiffAt (c.open_source.mem_nhds hz1)
    have hc2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c (discCoreMap4D D_merid.disc (euc4ToEuc2Prod z).2) :=
      (contMDiffOn_of_mem_maximalAtlas hc_max).contMDiffAt (c.open_source.mem_nhds hz2)
    exact ((contMDiffAt_iff_contDiffAt.mp (hc1.comp z hm1)).add
      (contMDiffAt_iff_contDiffAt.mp (hc2.comp z hm2))).sub contDiffAt_const
  have hAll_evt : ∀ᶠ z in 𝓝 (0 : Euc4),
      z ∈ eG.source ∧ ContDiffAt ℝ ∞ G z ∧ G z ∈ c.target ∧ Φ z ∈ V_open ∧
      Function.Bijective (fderiv ℝ G z) ∧
      discCoreMap4D D_self.disc (u_hit.1 + (euc4ToEuc2Prod z).1) ∈ c.source ∧
      discCoreMap4D D_merid.disc (euc4ToEuc2Prod z).2 ∈ c.source :=
    Filter.Eventually.and (eG.open_source.mem_nhds h0_eG) (hG_cont_evt.and (hG_tgt_evt.and
      (hΦ_V_evt.and (hG_bij_evt.and (h1_src.and h2_src)))))
  obtain ⟨r_raw, hr_raw_pos, hr_raw_sub⟩ := Metric.eventually_nhds_iff.mp hAll_evt
  have hu_lt1 : ‖(u_hit : Euc2)‖ < 1 := mem_ball_zero_iff.mp hu_open
  let r₀ : ℝ := min (min r_raw (1 / 4)) ((1 - ‖(u_hit : Euc2)‖) / 2)
  have hr₀_pos : 0 < r₀ := lt_min (lt_min hr_raw_pos (by norm_num)) (by linarith only [hu_lt1])
  have hr₀_le_raw : r₀ ≤ r_raw := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀_le4 : r₀ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hr₀_room : ‖(u_hit : Euc2)‖ + r₀ < 1 := by
    have : r₀ ≤ (1 - ‖(u_hit : Euc2)‖) / 2 := min_le_right _ _
    linarith only [this, hu_lt1]
  have hball_prop : ∀ z ∈ Metric.ball (0 : Euc4) r₀,
      z ∈ eG.source ∧ ContDiffAt ℝ ∞ G z ∧ G z ∈ c.target ∧ Φ z ∈ V_open ∧
      Function.Bijective (fderiv ℝ G z) ∧
      discCoreMap4D D_self.disc (u_hit.1 + (euc4ToEuc2Prod z).1) ∈ c.source ∧
      discCoreMap4D D_merid.disc (euc4ToEuc2Prod z).2 ∈ c.source := fun z hz =>
    hr_raw_sub (lt_of_lt_of_le (Metric.mem_ball.mp hz) hr₀_le_raw)
  have hΦ_sm_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ (Metric.ball (0 : Euc4) r₀) := by
    intro z hz
    have hp := hball_prop z hz
    have hcs : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c.symm (G z) :=
      (contMDiffOn_symm_of_mem_maximalAtlas hc_max).contMDiffAt (c.open_target.mem_nhds hp.2.2.1)
    exact (hcs.comp z hp.2.1.contMDiffAt).contMDiffWithinAt
  have hΦ_inj : Set.InjOn Φ (Metric.ball (0 : Euc4) r₀) := fun z₁ hz₁ z₂ hz₂ hEq => by
    have h1 := hball_prop z₁ hz₁
    have h2 := hball_prop z₂ hz₂
    have hGeq : G z₁ = G z₂ := by
      have := congrArg c hEq
      dsimp only [Φ, Function.comp_apply] at this
      rwa [c.right_inv h1.2.2.1, c.right_inv h2.2.2.1] at this
    exact eG.injOn h1.1 h2.1 hGeq
  have hΦ_bij : ∀ z ∈ Metric.ball (0 : Euc4) r₀,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z) := fun z hz => by
    have hp := hball_prop z hz
    let c' := chartAt Euc4 (Φ z)
    have htr_cd : ContDiffAt ℝ ∞ (c' ∘ c.symm) (G z) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c' (Φ z) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c'.open_source.mem_nhds (mem_chart_source _ _))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c.symm (G z) :=
        (contMDiffOn_symm_of_mem_maximalAtlas hc_max).contMDiffAt (c.open_target.mem_nhds hp.2.2.1)
      exact contMDiffAt_iff_contDiffAt.mp (h1.comp (G z) h2)
    have htr_inv_cd : ContDiffAt ℝ ∞ (c ∘ c'.symm) (c' (Φ z)) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c (c'.symm (c' (Φ z))) := by
        rw [c'.left_inv (mem_chart_source _ _)]
        exact (contMDiffOn_of_mem_maximalAtlas hc_max).contMDiffAt
          (c.open_source.mem_nhds (c.map_target hp.2.2.1))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c'.symm (c' (Φ z)) :=
        (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c'.open_target.mem_nhds (c'.map_source (mem_chart_source _ _)))
      exact contMDiffAt_iff_contDiffAt.mp (h1.comp (c' (Φ z)) h2)
    have htr_bij : Function.Bijective (fderiv ℝ (c' ∘ c.symm) (G z)) := by
      have hev : ((c ∘ c'.symm) ∘ (c' ∘ c.symm)) =ᶠ[𝓝 (G z)] id := by
        filter_upwards [(c.continuousOn_symm.isOpen_inter_preimage c.open_target c'.open_source).mem_nhds
          ⟨hp.2.2.1, mem_chart_source _ _⟩] with y hy
        change c (c'.symm (c' (c.symm y))) = y
        rw [c'.left_inv hy.2, c.right_inv hy.1]
      have hchain : (fderiv ℝ (c ∘ c'.symm) (c' (Φ z))).comp (fderiv ℝ (c' ∘ c.symm) (G z)) =
          ContinuousLinearMap.id ℝ Euc4 := by
        have hfd := fderiv_comp (G z) (htr_inv_cd.differentiableAt (by simp)) (htr_cd.differentiableAt (by simp))
        exact hfd.symm.trans (hev.fderiv_eq.trans fderiv_id)
      have hinj : Function.Injective (fderiv ℝ (c' ∘ c.symm) (G z)) := fun v₁ v₂ h => by
        have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hchain
        have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hchain
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
        rw [← h1, h, h2]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hcomp : c' ∘ Φ = (c' ∘ c.symm) ∘ G := rfl
    rw [hcomp, fderiv_comp z (htr_cd.differentiableAt (by simp)) (hp.2.1.differentiableAt (by simp))]
    exact htr_bij.comp hp.2.2.2.2.1
  obtain ⟨e_Φ, heΦ_max, heΦ_src, heΦ_tgt, heΦ_symm, _⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv Metric.isOpen_ball hΦ_sm_on hΦ_inj hΦ_bij
  refine ⟨r₀, e_Φ, hr₀_pos, hr₀_le4, hr₀_room, heΦ_max, heΦ_tgt, ?_, ?_, ?_⟩
  · rw [heΦ_src]; rintro _ ⟨z, hz, rfl⟩; exact (hball_prop z hz).2.2.2.1
  · intro x hx
    have hnorm : ‖euc2ProdToEuc4 (x, 0)‖ = ‖x‖ := by
      have hsq : ‖euc2ProdToEuc4 (x, 0)‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, euc2_norm_sq_expand]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
      nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (x, 0)), norm_nonneg x]
    have hz_mem : euc2ProdToEuc4 (x, 0) ∈ Metric.ball (0 : Euc4) r₀ := by
      rw [mem_ball_zero_iff, hnorm]; exact hx
    rw [heΦ_symm _ hz_mem]
    have hp := hball_prop _ hz_mem
    have hsrc_x : discCoreMap4D D_self.disc (u_hit.1 + x) ∈ c.source := by
      simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using hp.2.2.2.2.2.1
    dsimp only [Φ, G, α_loc, β_loc, Function.comp_apply]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hMerid_core, add_sub_cancel_right, c.left_inv hsrc_x]
  · intro y hy
    have hnorm : ‖euc2ProdToEuc4 (0, y)‖ = ‖y‖ := by
      have hsq : ‖euc2ProdToEuc4 (0, y)‖ ^ 2 = ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, euc2_norm_sq_expand]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
      nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (0, y)), norm_nonneg y]
    have hz_mem : euc2ProdToEuc4 (0, y) ∈ Metric.ball (0 : Euc4) r₀ := by
      rw [mem_ball_zero_iff, hnorm]; exact hy
    rw [heΦ_symm _ hz_mem]
    have hp := hball_prop _ hz_mem
    have hsrc_y : discCoreMap4D D_merid.disc y ∈ c.source := by
      simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using hp.2.2.2.2.2.2
    dsimp only [Φ, G, α_loc, β_loc, Function.comp_apply]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, add_zero, hHit_core, add_sub_cancel_left, c.left_inv hsrc_y]

end TransverseStraightChart

/-! ## Part 3 — Local Affine Diagonal Guiding Disc with Prescribed Orientation Sign -/

section LocalDiagGuidingDisc

/-- Affine diagonal embedding `L_s : Euc4 → Euc4` inside the straightened transverse chart:
for `(u, w) ∈ Euc2 × Euc2` and `s ∈ {1, -1}`:
- `u = (-1/2, 0), w = 0` maps to `((c, 0), (0, 0))` (unique hit with `D_self`!),
- `u = (+1/2, 0), w = 0` maps to `((0, 0), (c, 0))` (unique hit with `D_merid`!),
- Never hits `(0, 0, 0, 0)` (avoids `p_hit`!). -/
def altBdyDiagAffine4D (c s : ℝ) (z : Euc4) : Euc4 :=
  let u := (euc4ToEuc2Prod z).1
  let w := (euc4ToEuc2Prod z).2
  euc2ProdToEuc4
    (c • WithLp.toLp 2 ![1 / 2 - u 0 + w 0, u 1 + w 1],
     c • WithLp.toLp 2 ![1 / 2 + u 0 + w 0, s * u 1 - s * w 1])

/-- Linear part of `altBdyDiagAffine4D c s` as a `ContinuousLinearMap`. -/
def altBdyDiagLin4D (c s : ℝ) : Euc4 →L[ℝ] Euc4 :=
  let u0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4FstCLM
  let u1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4FstCLM
  let w0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM
  let w1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM
  let p1 : Euc4 →L[ℝ] Euc2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        match i with
        | ⟨0, _⟩ => c • (w0 - u0)
        | ⟨1, _⟩ => c • (u1 + w1))
  let p2 : Euc4 →L[ℝ] Euc2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        match i with
        | ⟨0, _⟩ => c • (u0 + w0)
        | ⟨1, _⟩ => c • (s • u1 - s • w1))
  euc2ProdToEuc4CLM.comp (p1.prod p2)

private lemma altBdyDiagAffine4D_eq_add_lin (c s : ℝ) (z : Euc4) :
    altBdyDiagAffine4D c s z =
      euc2ProdToEuc4 (c • WithLp.toLp 2 ![(1 / 2 : ℝ), 0], c • WithLp.toLp 2 ![(1 / 2 : ℝ), 0]) +
        altBdyDiagLin4D c s z := by
  ext i
  fin_cases i <;>
    simp [altBdyDiagAffine4D, altBdyDiagLin4D, euc2ProdToEuc4, euc2ProdToEuc4CLM, euc4ToEuc2Prod,
      euc4FstCLM, euc4SndCLM] <;> ring

private lemma contDiff_altBdyDiagAffine4D (c s : ℝ) : ContDiff ℝ ∞ (altBdyDiagAffine4D c s) := by
  rw [show altBdyDiagAffine4D c s = fun z =>
      euc2ProdToEuc4 (c • WithLp.toLp 2 ![(1 / 2 : ℝ), 0], c • WithLp.toLp 2 ![(1 / 2 : ℝ), 0]) +
        altBdyDiagLin4D c s z from funext (altBdyDiagAffine4D_eq_add_lin c s)]
  exact contDiff_const.add (altBdyDiagLin4D c s).contDiff

private lemma altBdyDiagLin4D_bijective {c s : ℝ} (hc : 0 < c) (hs : s = 1 ∨ s = -1) :
    Function.Bijective (altBdyDiagLin4D c s) := by
  have hinj : Function.Injective (altBdyDiagLin4D c s) := by
    intro z₁ z₂ hEq
    have h0 := congrArg (fun v : Euc4 => v 0) hEq
    have h1 := congrArg (fun v : Euc4 => v 1) hEq
    have h2 := congrArg (fun v : Euc4 => v 2) hEq
    have h3 := congrArg (fun v : Euc4 => v 3) hEq
    simp [altBdyDiagLin4D, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM, euc2ProdToEuc4,
      euc4ToEuc2Prod, mkEuc4] at h0 h1 h2 h3
    have hc_ne : c ≠ 0 := hc.ne'
    have h0' : z₁ 2 - z₁ 0 = z₂ 2 - z₂ 0 := h0.resolve_right hc_ne
    have h1' : z₁ 1 + z₁ 3 = z₂ 1 + z₂ 3 := mul_left_cancel₀ hc_ne (by linarith only [h1])
    have h2' : z₁ 0 + z₁ 2 = z₂ 0 + z₂ 2 := mul_left_cancel₀ hc_ne (by linarith only [h2])
    have h3' : s * z₁ 1 - s * z₁ 3 = s * z₂ 1 - s * z₂ 3 := h3.resolve_right hc_ne
    have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have h3'' : z₁ 1 - z₁ 3 = z₂ 1 - z₂ 3 := mul_left_cancel₀ hs_ne (by linarith only [h3'])
    ext i; fin_cases i
    · change z₁ 0 = z₂ 0; linarith only [h0', h2']
    · change z₁ 1 = z₂ 1; linarith only [h1', h3'']
    · change z₁ 2 = z₂ 2; linarith only [h0', h2']
    · change z₁ 3 = z₂ 3; linarith only [h1', h3'']
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private lemma altBdyDiagAffine4D_inj {c s : ℝ} (hc : 0 < c) (hs : s = 1 ∨ s = -1) :
    Function.Injective (altBdyDiagAffine4D c s) := by
  intro z₁ z₂ hEq
  rw [altBdyDiagAffine4D_eq_add_lin, altBdyDiagAffine4D_eq_add_lin] at hEq
  exact (altBdyDiagLin4D_bijective hc hs).1 (add_left_cancel hEq)

private lemma altBdyDiagAffine4D_norm_le {c s : ℝ} (hc : 0 < c) (hs : s = 1 ∨ s = -1)
    {z : Euc4} (hu : ‖(euc4ToEuc2Prod z).1‖ ≤ 1) (hw : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    ‖altBdyDiagAffine4D c s z‖ ≤ 4 * c := by
  have hu0 : |(euc4ToEuc2Prod z).1 0| ≤ 1 := by
    rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (euc4ToEuc2Prod z).1 (0 : Fin 2)).trans hu
  have hu1 : |(euc4ToEuc2Prod z).1 1| ≤ 1 := by
    rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (euc4ToEuc2Prod z).1 (1 : Fin 2)).trans hu
  have hw0 : |(euc4ToEuc2Prod z).2 0| ≤ 1 := by
    rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (0 : Fin 2)).trans hw
  have hw1 : |(euc4ToEuc2Prod z).2 1| ≤ 1 := by
    rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (1 : Fin 2)).trans hw
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsq : ‖altBdyDiagAffine4D c s z‖ ^ 2 ≤ (4 * c) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [altBdyDiagAffine4D, euc2ProdToEuc4, mkEuc4, Real.norm_eq_abs]
    simp only [mul_pow, sq_abs, ← one_div]
    have hu0_sq : (euc4ToEuc2Prod z).1 0 ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [hu0, abs_nonneg ((euc4ToEuc2Prod z).1 0)]
    have hu1_sq : (euc4ToEuc2Prod z).1 1 ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [hu1, abs_nonneg ((euc4ToEuc2Prod z).1 1)]
    have hw1_sq : (euc4ToEuc2Prod z).2 1 ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [hw1, abs_nonneg ((euc4ToEuc2Prod z).2 1)]
    have hw0_sq : (1 / 2 + (euc4ToEuc2Prod z).2 0) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
      have ha : |1 / 2 + (euc4ToEuc2Prod z).2 0| ≤ 3 / 2 :=
        abs_le.mpr ⟨by linarith [(abs_le.mp hw0).1], by linarith [(abs_le.mp hw0).2]⟩
      rw [← sq_abs]; nlinarith [abs_nonneg (1 / 2 + (euc4ToEuc2Prod z).2 0)]
    have hsum_id :
        (1 / 2 - (euc4ToEuc2Prod z).1 0 + (euc4ToEuc2Prod z).2 0) ^ 2 +
        ((euc4ToEuc2Prod z).1 1 + (euc4ToEuc2Prod z).2 1) ^ 2 +
        (1 / 2 + (euc4ToEuc2Prod z).1 0 + (euc4ToEuc2Prod z).2 0) ^ 2 +
        (s * (euc4ToEuc2Prod z).1 1 - s * (euc4ToEuc2Prod z).2 1) ^ 2 =
        2 * (1 / 2 + (euc4ToEuc2Prod z).2 0) ^ 2 + 2 * (euc4ToEuc2Prod z).1 0 ^ 2 +
          (1 + s ^ 2) * ((euc4ToEuc2Prod z).1 1 ^ 2 + (euc4ToEuc2Prod z).2 1 ^ 2) +
          2 * (1 - s ^ 2) * ((euc4ToEuc2Prod z).1 1 * (euc4ToEuc2Prod z).2 1) := by ring
    rw [hs2] at hsum_id
    have hsum_le :
        (1 / 2 - (euc4ToEuc2Prod z).1 0 + (euc4ToEuc2Prod z).2 0) ^ 2 +
        ((euc4ToEuc2Prod z).1 1 + (euc4ToEuc2Prod z).2 1) ^ 2 +
        (1 / 2 + (euc4ToEuc2Prod z).1 0 + (euc4ToEuc2Prod z).2 0) ^ 2 +
        (s * (euc4ToEuc2Prod z).1 1 - s * (euc4ToEuc2Prod z).2 1) ^ 2 ≤ 16 := by
      linarith only [hsum_id, hu0_sq, hu1_sq, hw1_sq, hw0_sq]
    have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
    nlinarith only [hsum_le, hc2]
  nlinarith only [hsq, norm_nonneg (altBdyDiagAffine4D c s z), hc]

/-- Exact 4×4 transverse determinant helper: for `(u ↦ ((-c, 0, c, 0), (0, c, 0, s*c)))` against
horizontal `(1, 0, 0, 0), (0, 1, 0, 0)`, determinant is `s * c ^ 2`! -/
private lemma det_diag_vs_horiz (c s : ℝ) :
    Matrix.det (![![-c, 0, 1, 0], ![0, c, 0, 1], ![c, 0, 0, 0], ![0, s * c, 0, 0]] :
      Matrix (Fin 4) (Fin 4) ℝ) = s * c ^ 2 := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := ![![-c, 0, 1, 0], ![0, c, 0, 1], ![c, 0, 0, 0], ![0, s * c, 0, 0]]
  change A.det = s * c ^ 2
  rw [Matrix.det_succ_column_zero A, Fin.sum_univ_four]
  have h10 : A 1 0 = 0 := rfl
  have h30 : A 3 0 = 0 := rfl
  have h00 : A 0 0 = -c := rfl
  have h20 : A 2 0 = c := rfl
  simp only [Fin.isValue, Fin.val_zero, Fin.val_two, pow_zero, pow_two, one_mul, h00, h10, h20, h30]
  have hsub0 : (A.submatrix (Fin.succAbove 0) Fin.succ).det = 0 := by
    let B : Matrix (Fin 3) (Fin 3) ℝ := ![![c, 0, 1], ![0, 0, 0], ![s * c, 0, 0]]
    have hM : A.submatrix (Fin.succAbove 0) Fin.succ = B := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hM, Matrix.det_fin_three B]; simp [B]
  have hsub2 : (A.submatrix (Fin.succAbove 2) Fin.succ).det = s * c := by
    let B : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 1, 0], ![c, 0, 1], ![s * c, 0, 0]]
    have hM : A.submatrix (Fin.succAbove 2) Fin.succ = B := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hM, Matrix.det_fin_three B]; simp [B]
  rw [hsub0, hsub2]; ring

/-- Exact 4×4 transverse determinant helper: for `(u ↦ ((-c, 0, c, 0), (0, c, 0, s*c)))` against
vertical `(0, 0, 1, 0), (0, 0, 0, 1)`, determinant is `-c ^ 2`! -/
private lemma det_diag_vs_vert (c s : ℝ) :
    Matrix.det (![![-c, 0, 0, 0], ![0, c, 0, 0], ![c, 0, 1, 0], ![0, s * c, 0, 1]] :
      Matrix (Fin 4) (Fin 4) ℝ) = -(c ^ 2) := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := ![![-c, 0, 0, 0], ![0, c, 0, 0], ![c, 0, 1, 0], ![0, s * c, 0, 1]]
  change A.det = -(c ^ 2)
  rw [Matrix.det_succ_column_zero A, Fin.sum_univ_four]
  have h10 : A 1 0 = 0 := rfl
  have h30 : A 3 0 = 0 := rfl
  have h00 : A 0 0 = -c := rfl
  have h20 : A 2 0 = c := rfl
  simp only [Fin.isValue, Fin.val_zero, Fin.val_two, pow_zero, pow_two, one_mul, h00, h10, h20, h30]
  have hsub0 : (A.submatrix (Fin.succAbove 0) Fin.succ).det = c := by
    let B : Matrix (Fin 3) (Fin 3) ℝ := ![![c, 0, 0], ![0, 1, 0], ![s * c, 0, 1]]
    have hM : A.submatrix (Fin.succAbove 0) Fin.succ = B := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hM, Matrix.det_fin_three B]; simp [B]
  have hsub2 : (A.submatrix (Fin.succAbove 2) Fin.succ).det = 0 := by
    let B : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 0, 0], ![c, 0, 0], ![s * c, 0, 1]]
    have hM : A.submatrix (Fin.succAbove 2) Fin.succ = B := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hM, Matrix.det_fin_three B]; simp [B]
  rw [hsub0, hsub2]; ring

set_option maxHeartbeats 1600000 in
/-- **Master Local Diagonal Guiding Disc Constructor (`exists_local_diag_guiding_disc_4d`)**:
Given `D_self` and embedded `D_merid` intersecting uniquely and transversely at `(u_hit, 0)`
(`u_hit ∈ OpenD2`, no self-intersection of `D_self` at `u_hit`), ANY open neighborhood `V_hit` of
`p_hit = D_self.core u_hit` disjoint from `K`, ANY closed obstacle `A_avoid` avoiding `p_hit`, and
ANY target sign `target_flip : Bool`:
constructs `c > 0`, bump-reparametrized `D_merid' : SmoothCap4D b_merid`, `y_D = u_hit + c • e₀ ∈ OpenD2`,
and an embedded local guiding disc `F_aux : CInfFramedDisc b_F` inside `V_hit \ A_avoid` such that:
1. `D_merid'` has the exact same `b_merid`, range, open interior, and `{2/3 ≤ ‖u‖}` collar as `D_merid`,
   is injective, and meets `D_self.core` uniquely at `(u_hit, w_hit)` with `w_hit = -c • e₀` (`‖w_hit‖ = c`)
   and identical transverse sign at `(u_hit, w_hit)` as `D_merid` had at `(u_hit, 0)`;
2. `F_aux` avoids `p_hit` and `A_avoid`, meets `D_self.core` uniquely at `(x_start, y_D)` and `D_merid'.core`
   uniquely at `(x_end, 0)` (with `x_start = (-1/2, 0)`, `x_end = (+1/2, 0)`), and satisfies EVERY premise
   of `disc_tube_along_guiding_arc_into_cap_4d` with `Z = ∅`;
3. **Exact prescribed sign product**:
   `manifoldTransverseSign4D orient (discCoreMap4D F_aux) (discCoreMap4D D_self.disc) x_start y_D *`
   `manifoldTransverseSign4D orient (discCoreMap4D F_aux) (discCoreMap4D D_merid'.disc) x_end 0 =`
   `if target_flip then -1 else 1`! -/
theorem exists_local_diag_guiding_disc_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {K : Set M} {b_self b_merid : FramedDiskBoundary M K}
    (D_self : SmoothCap4D b_self) (D_merid : SmoothCap4D b_merid)
    (hM_inj : Function.Injective D_merid.disc.framing)
    {u_hit : ClosedD2} (hu_open : (u_hit : Euc2) ∈ OpenD2)
    (hHit_only : ∀ u q : ClosedD2, D_self.disc.core u = D_merid.disc.core q ↔
      u = u_hit ∧ q = ⟨0, mem_closedBall_self zero_le_one⟩)
    (hHit_tr : IsManifoldTransverseAt 4 (discCoreMap4D D_self.disc) (discCoreMap4D D_merid.disc) u_hit.1 0)
    (hHit_nodp : ∀ u : ClosedD2, D_self.disc.core u = D_self.disc.core u_hit → u = u_hit)
    (V_hit : Set M) (hVhit_open : IsOpen V_hit) (hVhit_mem : D_self.disc.core u_hit ∈ V_hit)
    (hVhit_K : Disjoint V_hit K)
    (A_avoid : Set M) (hA_closed : IsClosed A_avoid) (hA_notmem : D_self.disc.core u_hit ∉ A_avoid)
    (target_flip : Bool) :
    ∃ (c : ℝ) (D_merid' : SmoothCap4D b_merid) (b_F : FramedDiskBoundary M K) (F_aux : CInfFramedDisc b_F)
      (y_D x_start x_end : Euc2) (w_hit : ClosedD2),
      0 < c ∧ c ≤ 1 / 64 ∧
      y_D = u_hit.1 + c • WithLp.toLp 2 ![(1 : ℝ), 0] ∧
      y_D ∈ OpenD2 ∧
      x_start = WithLp.toLp 2 ![-(1 / 2 : ℝ), 0] ∧
      x_end = WithLp.toLp 2 ![(1 / 2 : ℝ), 0] ∧
      w_hit.1 = (-c) • WithLp.toLp 2 ![(1 : ℝ), 0] ∧
      ‖(w_hit : Euc2)‖ = c ∧
      Set.range D_merid'.disc.framing = Set.range D_merid.disc.framing ∧
      D_merid'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
        D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      (∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc2)‖ → D_merid'.disc.framing p = D_merid.disc.framing p) ∧
      Function.Injective D_merid'.disc.framing ∧
      (∀ u q : ClosedD2, D_self.disc.core u = D_merid'.disc.core q ↔ u = u_hit ∧ q = w_hit) ∧
      manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D_merid'.disc) u_hit.1 w_hit.1 =
        manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D_merid.disc) u_hit.1 0 ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (F_aux.extMap (handleToEuc4 p)) ∘ F_aux.extMap) (handleToEuc4 p))) ∧
      Function.Injective F_aux.framing ∧
      Set.range F_aux.framing ⊆ V_hit ∧
      Disjoint (Set.range F_aux.framing) A_avoid ∧
      D_self.disc.core u_hit ∉ Set.range F_aux.core ∧
      discCoreMap4D D_self.disc y_D = discCoreMap4D F_aux x_start ∧
      manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D F_aux) y_D x_start ≠ 0 ∧
      discCoreMap4D D_merid'.disc 0 = discCoreMap4D F_aux x_end ∧
      manifoldTransverseSign4D orient (discCoreMap4D F_aux) (discCoreMap4D D_merid'.disc) x_end 0 ≠ 0 ∧
      (manifoldTransverseSign4D orient (discCoreMap4D F_aux) (discCoreMap4D D_self.disc) x_start y_D *
        manifoldTransverseSign4D orient (discCoreMap4D F_aux) (discCoreMap4D D_merid'.disc) x_end 0 =
        if target_flip then (-1 : ℤ) else 1) ∧
      (∀ x : ClosedD2, D_self.disc.core x ∈ Set.range F_aux.core → x.1 = y_D) ∧
      (∀ w : ClosedD2, D_merid'.disc.core w ∈ Set.range F_aux.core → w.1 = 0) ∧
      Disjoint (D_merid'.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖}) (Set.range F_aux.core) ∧
      Disjoint (Set.range b_merid.map) (Set.range F_aux.core) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace StandardHandle := inferInstance
  let _ : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  let p_hit : M := D_self.disc.core u_hit
  have hHit_eq : D_self.disc.core u_hit = D_merid.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ :=
    (hHit_only u_hit ⟨0, mem_closedBall_self zero_le_one⟩).mpr ⟨rfl, rfl⟩
  -- Closed set of meridian collar + boundary avoiding `p_hit`:
  let K_Mcol : Set M := D_merid.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖}
  have hKMcol_cl : IsClosed K_Mcol :=
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
      D_merid.disc.framing.continuous).isClosed
  have hp_not_Mcol : p_hit ∉ K_Mcol := by
    rintro ⟨p, hp, hEq⟩
    have h0 : D_merid.disc.framing (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩) =
        D_merid.disc.framing p := hHit_eq.symm.trans hEq.symm
    have hp0 := hM_inj h0
    have hnorm0 : ‖(p.1 : Euc2)‖ = 0 := by
      rw [← congrArg (fun q : StandardHandle => (q.1 : Euc2)) hp0]; simp
    change (2 / 3 : ℝ) ≤ ‖(p.1 : Euc2)‖ at hp
    linarith only [hp, hnorm0]
  have hp_not_bM : p_hit ∉ Set.range b_merid.map := by
    rintro ⟨q, hq⟩
    apply hp_not_Mcol
    refine ⟨q.1, ?_, (D_merid.disc.agrees_boundary q).trans hq⟩
    have h1 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    change (2 / 3 : ℝ) ≤ ‖(q.1.1 : Euc2)‖
    linarith only [h1]
  have hbM_cl : IsClosed (Set.range b_merid.map) := (isCompact_range b_merid.isEmbedding.continuous).isClosed
  let V_use : Set M := V_hit ∩ A_avoidᶜ ∩ K_Mcolᶜ ∩ (Set.range b_merid.map)ᶜ
  have hVuse_open : IsOpen V_use :=
    ((hVhit_open.inter hA_closed.isOpen_compl).inter hKMcol_cl.isOpen_compl).inter hbM_cl.isOpen_compl
  have hp_Vuse : p_hit ∈ V_use := ⟨⟨⟨hVhit_mem, hA_notmem⟩, hp_not_Mcol⟩, hp_not_bM⟩
  -- Step 1: Straightened transverse chart `(r₀, e_Φ)` inside `V_use`!
  obtain ⟨r₀, e_Φ, hr₀_pos, hr₀_4, hr₀_room, heΦ_max, heΦ_tgt, heΦ_src_V, heΦ_D, heΦ_M⟩ :=
    exists_transverse_straight_chart_4d D_self D_merid hu_open hHit_eq hHit_tr V_use hVuse_open hp_Vuse
  -- Step 2: Shrink radius `r₁ ≤ r₀` so `e_Φ.symm '' ball 0 r₁` avoids ALL far points of `D_self.core` and `D_merid.core`!
  let K_Dfar : Set M := D_self.disc.core '' {x : ClosedD2 | r₀ / 2 ≤ ‖(x : Euc2) - u_hit.1‖}
  let K_Mfar : Set M := D_merid.disc.core '' {y : ClosedD2 | r₀ / 2 ≤ ‖(y : Euc2)‖}
  have hKDfar_cl : IsClosed K_Dfar :=
    ((isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)).isCompact.image
      D_self.disc.core.continuous).isClosed
  have hKMfar_cl : IsClosed K_Mfar :=
    ((isClosed_le continuous_const (continuous_subtype_val.norm)).isCompact.image
      D_merid.disc.core.continuous).isClosed
  have hp_not_Dfar : p_hit ∉ K_Dfar := by
    rintro ⟨x, hx, hEq⟩
    have hxu := hHit_nodp x hEq
    change r₀ / 2 ≤ ‖(x : Euc2) - u_hit.1‖ at hx
    rw [hxu, sub_self, norm_zero] at hx; linarith only [hx, hr₀_pos]
  have hp_not_Mfar : p_hit ∉ K_Mfar := by
    rintro ⟨y, hy, hEq⟩
    have h0 : D_merid.disc.core y = D_merid.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ := hEq.trans hHit_eq
    have hy0 : y = ⟨0, mem_closedBall_self zero_le_one⟩ := congrArg Prod.fst (hM_inj h0)
    rw [hy0] at hy; simp at hy; linarith only [hy, hr₀_pos]
  have heΦ_0 : e_Φ.symm 0 = p_hit := by
    have h0 : (0 : Euc4) = euc2ProdToEuc4 (0, 0) := by ext i; fin_cases i <;> rfl
    rw [h0, heΦ_D 0 (by simpa using hr₀_pos), add_zero]
    exact D_self.disc.extMap_eq (u_hit, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hPre_open : IsOpen (e_Φ.target ∩ e_Φ.symm ⁻¹' (K_Dfarᶜ ∩ K_Mfarᶜ)) :=
    e_Φ.continuousOn_symm.isOpen_inter_preimage e_Φ.open_target (hKDfar_cl.isOpen_compl.inter hKMfar_cl.isOpen_compl)
  have h0_pre : (0 : Euc4) ∈ e_Φ.target ∩ e_Φ.symm ⁻¹' (K_Dfarᶜ ∩ K_Mfarᶜ) :=
    ⟨by rw [heΦ_tgt]; exact Metric.mem_ball_self hr₀_pos, by rw [Set.mem_preimage, heΦ_0]; exact ⟨hp_not_Dfar, hp_not_Mfar⟩⟩
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hPre_open 0 h0_pre
  obtain ⟨δ_v, hδv_pos, hδv_24, hδv_prop⟩ := exists_altBdyBumpShift2D_thresh
  -- Choose `c > 0` small enough for ALL bounds!
  let c : ℝ := min (min (min (r₁ / 16) (r₀ / 16)) (δ_v / 2)) (1 / 64)
  have hc_pos : 0 < c := lt_min (lt_min (lt_min (by positivity) (by positivity)) (by positivity)) (by norm_num)
  have hc_64 : c ≤ 1 / 64 := min_le_right _ _
  have hc_δv : c < δ_v := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith only [hδv_pos])
  have hc_r1 : 16 * c ≤ r₁ := by
    have h : c ≤ r₁ / 16 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    linarith only [h]
  have hc_r0 : 16 * c ≤ r₀ := by
    have h : c ≤ r₀ / 16 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    linarith only [h]
  let e0 : Euc2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  have he0_norm : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [e0]
    nlinarith only [hsq, norm_nonneg e0]
  let v_sh : Euc2 := c • e0
  have hvsh_norm : ‖v_sh‖ = c := by
    dsimp only [v_sh]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, he0_norm, mul_one]
  obtain ⟨hsh_bij, hsh_bij_fd, _, hsh_lt, hsh_le⟩ := hδv_prop v_sh (by rw [hvsh_norm]; exact hc_δv)
  -- Step 3: Build reparametrized `D_merid'`!
  let D_merid' : SmoothCap4D b_merid := D_merid.reparamAltBdyBumpShift v_sh hsh_bij hsh_bij_fd hsh_lt hsh_le
  let w_hit : ClosedD2 := ⟨(-c) • e0, mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hc_pos, he0_norm, mul_one]; linarith only [hc_64])⟩
  have hwhit_norm : ‖(w_hit : Euc2)‖ = c := by
    change ‖(-c) • e0‖ = c
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hc_pos, he0_norm, mul_one]
  have hsh_whit : altBdyBumpShift2D v_sh w_hit.1 = 0 := by
    rw [altBdyBumpShift2D_eq_add_of_norm_le v_sh (by rw [hwhit_norm]; linarith only [hc_64])]
    change (-c) • e0 + c • e0 = 0; rw [neg_smul, neg_add_cancel]
  have hsh_0 : altBdyBumpShift2D v_sh 0 = v_sh := by
    rw [altBdyBumpShift2D_eq_add_of_norm_le v_sh (by simp), zero_add]
  have hM'_only : ∀ u q : ClosedD2, D_self.disc.core u = D_merid'.disc.core q ↔ u = u_hit ∧ q = w_hit := by
    intro u q
    have hq_eq : D_merid'.disc.core q = D_merid.disc.core
        ⟨altBdyBumpShift2D v_sh q.1, mem_closedBall_zero_iff.mpr ((hsh_le q.1).mp (mem_closedBall_zero_iff.mp q.2))⟩ := rfl
    rw [hq_eq, hHit_only]
    constructor
    · rintro ⟨rfl, hq0⟩
      refine ⟨rfl, Subtype.ext (hsh_bij.1 ?_)⟩
      exact (congrArg Subtype.val hq0).trans hsh_whit.symm
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, Subtype.ext hsh_whit⟩
  have hM'_sign_eq :
      manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D_merid'.disc) u_hit.1 w_hit.1 =
        manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D_merid.disc) u_hit.1 0 := by
    have hcore_eq : discCoreMap4D D_merid'.disc = discCoreMap4D D_merid.disc ∘ altBdyBumpShift2D v_sh :=
      funext (D_merid.reparamAltBdyBumpShift_core_eq v_sh hsh_bij hsh_bij_fd hsh_lt hsh_le)
    have hhev : altBdyBumpShift2D v_sh =ᶠ[𝓝 w_hit.1] fun x => x + v_sh :=
      altBdyBumpShift2D_eventuallyEq_add v_sh (by rw [hwhit_norm]; linarith only [hc_64])
    have hfd_w : fderiv ℝ (altBdyBumpShift2D v_sh) w_hit.1 = ContinuousLinearMap.id ℝ Euc2 := by
      rw [hhev.fderiv_eq]; exact ((hasFDerivAt_id w_hit.1).add_const v_sh).fderiv
    have hdet_w : LinearMap.det (fderiv ℝ (altBdyBumpShift2D v_sh) w_hit.1).toLinearMap = 1 := by
      rw [hfd_w]; exact LinearMap.det_id
    have hM_diff : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D D_merid.disc (altBdyBumpShift2D v_sh w_hit.1)) ∘
        discCoreMap4D D_merid.disc) (altBdyBumpShift2D v_sh w_hit.1) := by
      let ch := chartAt Euc4 (discCoreMap4D D_merid.disc (altBdyBumpShift2D v_sh w_hit.1))
      have h1 : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D_merid.disc) :=
        D_merid.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch (discCoreMap4D D_merid.disc (altBdyBumpShift2D v_sh w_hit.1)) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (ch.open_source.mem_nhds (mem_chart_source _ _))
      exact (contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1.contMDiffAt)).differentiableAt (by simp)
    have hHit_w : discCoreMap4D D_self.disc u_hit.1 = discCoreMap4D D_merid'.disc w_hit.1 := by
      change D_self.disc.extMap (handleToEuc4 (u_hit, ⟨0, mem_closedBall_self zero_le_one⟩)) =
        D_merid'.disc.extMap (handleToEuc4 (w_hit, ⟨0, mem_closedBall_self zero_le_one⟩))
      rw [D_self.disc.extMap_eq, D_merid'.disc.extMap_eq]
      exact (hM'_only u_hit w_hit).mpr ⟨rfl, rfl⟩
    rw [manifoldTransverseSign4D_swap orient hHit_w.symm, hcore_eq,
      manifoldTransverseSign4D_comp_diffeo_left orient hM_diff
        ((contDiff_altBdyBumpShift2D v_sh).differentiable (by simp) w_hit.1) (by rw [hdet_w]; norm_num),
      hdet_w, ite_eq_left zero_lt_one, one_mul, hsh_whit]
    exact manifoldTransverseSign4D_swap orient (by
      change D_self.disc.extMap (handleToEuc4 (u_hit, ⟨0, mem_closedBall_self zero_le_one⟩)) =
        D_merid.disc.extMap (handleToEuc4 (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩))
      rw [D_self.disc.extMap_eq, D_merid.disc.extMap_eq]
      exact hHit_eq)
  -- Step 4: Build the diagonal guiding disc `F_aux` with `s = if target_flip then 1 else -1`!
  let s : ℝ := if target_flip then 1 else -1
  have hs_pm : s = 1 ∨ s = -1 := by cases target_flip <;> simp [s]
  let R_cl : ℝ := min r₁ r₀
  have hRcl_pos : 0 < R_cl := lt_min hr₁_pos hr₀_pos
  have hRcl_le_r1 : R_cl ≤ r₁ := min_le_left _ _
  have hRcl_le_r0 : R_cl ≤ r₀ := min_le_right _ _
  have h8c_le : 8 * c ≤ R_cl := by
    refine le_min (by linarith only [hc_r1, hc_pos]) (by linarith only [hc_r0, hc_pos])
  let F_ext : Euc4 → M := fun z => e_Φ.symm (altBdyClampBall4D R_cl (altBdyDiagAffine4D c s z))
  have hF_ext_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_ext := by
    intro z
    have hmem : altBdyClampBall4D R_cl (altBdyDiagAffine4D c s z) ∈ e_Φ.target := by
      rw [heΦ_tgt]; exact Metric.ball_subset_ball hRcl_le_r0 (altBdyClampBall4D_mem_ball hRcl_pos _)
    have hcs : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e_Φ.symm
        (altBdyClampBall4D R_cl (altBdyDiagAffine4D c s z)) :=
      (contMDiffOn_symm_of_mem_maximalAtlas heΦ_max).contMDiffAt (e_Φ.open_target.mem_nhds hmem)
    exact hcs.comp z ((contDiff_altBdyClampBall4D R_cl).comp (contDiff_altBdyDiagAffine4D c s)).contMDiff.contMDiffAt
  have hF_handle_lt : ∀ p : StandardHandle, ‖altBdyDiagAffine4D c s (handleToEuc4 p)‖ ≤ R_cl / 2 := fun p => by
    have hle := altBdyDiagAffine4D_norm_le hc_pos hs_pm
      (by rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2)
      (by rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2)
    linarith only [hle, h8c_le]
  have hF_handle_eq : ∀ p : StandardHandle, F_ext (handleToEuc4 p) = e_Φ.symm (altBdyDiagAffine4D c s (handleToEuc4 p)) := fun p => by
    dsimp only [F_ext]; rw [altBdyClampBall4D_eq_self hRcl_pos (hF_handle_lt p)]
  have hF_handle_mem_r1 : ∀ p : StandardHandle, altBdyDiagAffine4D c s (handleToEuc4 p) ∈ Metric.ball (0 : Euc4) r₁ := fun p => by
    rw [mem_ball_zero_iff]; linarith only [hF_handle_lt p, hRcl_le_r1, hRcl_pos]
  have hF_handle_mem_tgt : ∀ p : StandardHandle, altBdyDiagAffine4D c s (handleToEuc4 p) ∈ e_Φ.target := fun p => by
    rw [heΦ_tgt, mem_ball_zero_iff]; linarith only [hF_handle_lt p, hRcl_le_r0, hRcl_pos]
  have hF_handle_Vuse : ∀ p : StandardHandle, F_ext (handleToEuc4 p) ∈ V_use := fun p => by
    rw [hF_handle_eq p]; exact heΦ_src_V (e_Φ.map_target (hF_handle_mem_tgt p))
  have hF_handle_inj : Function.Injective (fun p : StandardHandle => F_ext (handleToEuc4 p)) := fun p₁ p₂ hEq => by
    dsimp only at hEq
    rw [hF_handle_eq p₁, hF_handle_eq p₂] at hEq
    exact isEmbedding_handleToEuc4.injective (altBdyDiagAffine4D_inj hc_pos hs_pm
      (e_Φ.symm.injOn (hF_handle_mem_tgt p₁) (hF_handle_mem_tgt p₂) hEq))
  have hF_handle_evt : ∀ p : StandardHandle, F_ext =ᶠ[𝓝 (handleToEuc4 p)] fun z => e_Φ.symm (altBdyDiagAffine4D c s z) := fun p => by
    -- Actually on `‖altBdyDiagAffine4D c s z‖ < R_cl / 2`? Wait: `4 * c ≤ R_cl / 2` might be equal!
    -- Wait: `16 * c ≤ R_cl`, so `4 * c ≤ R_cl / 4 < R_cl / 2`!
    have hlt : ‖altBdyDiagAffine4D c s (handleToEuc4 p)‖ < R_cl / 2 := by
      have hle := altBdyDiagAffine4D_norm_le hc_pos hs_pm
        (by rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2)
        (by rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2)
      have h16 : 16 * c ≤ R_cl := le_min hc_r1 hc_r0
      linarith only [hle, h16, hc_pos]
    filter_upwards [((isOpen_lt continuous_norm continuous_const).preimage
      (contDiff_altBdyDiagAffine4D c s).continuous).mem_nhds hlt] with z hz
    dsimp only [F_ext]; rw [altBdyClampBall4D_eq_self hRcl_pos (le_of_lt hz)]
  have hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_ext (handleToEuc4 p)) ∘ F_ext) (handleToEuc4 p)) := fun p => by
    let ch := chartAt Euc4 (F_ext (handleToEuc4 p))
    have hev : (ch ∘ F_ext) =ᶠ[𝓝 (handleToEuc4 p)] ((ch ∘ e_Φ.symm) ∘ altBdyDiagAffine4D c s) :=
      (hF_handle_evt p).mono fun z hz => by simp only [Function.comp_apply, hz]
    rw [hev.fderiv_eq]
    have hmem_t : altBdyDiagAffine4D c s (handleToEuc4 p) ∈ e_Φ.target := hF_handle_mem_tgt p
    have htr_cd : ContDiffAt ℝ ∞ (ch ∘ e_Φ.symm) (altBdyDiagAffine4D c s (handleToEuc4 p)) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch
          (e_Φ.symm (altBdyDiagAffine4D c s (handleToEuc4 p))) := by
        rw [← hF_handle_eq p]
        exact (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (ch.open_source.mem_nhds (mem_chart_source _ _))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e_Φ.symm (altBdyDiagAffine4D c s (handleToEuc4 p)) :=
        (contMDiffOn_symm_of_mem_maximalAtlas heΦ_max).contMDiffAt (e_Φ.open_target.mem_nhds hmem_t)
      exact contMDiffAt_iff_contDiffAt.mp (h1.comp (altBdyDiagAffine4D c s (handleToEuc4 p)) h2)
    have htr_inv_cd : ContDiffAt ℝ ∞ (e_Φ ∘ ch.symm) (ch (F_ext (handleToEuc4 p))) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e_Φ (ch.symm (ch (F_ext (handleToEuc4 p)))) := by
        rw [ch.left_inv (mem_chart_source _ _)]
        exact (contMDiffOn_of_mem_maximalAtlas heΦ_max).contMDiffAt
          (e_Φ.open_source.mem_nhds (by rw [hF_handle_eq p]; exact e_Φ.map_target hmem_t))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch.symm (ch (F_ext (handleToEuc4 p))) :=
        (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (ch.open_target.mem_nhds (ch.map_source (mem_chart_source _ _)))
      exact contMDiffAt_iff_contDiffAt.mp (h1.comp (ch (F_ext (handleToEuc4 p))) h2)
    have htr_bij : Function.Bijective (fderiv ℝ (ch ∘ e_Φ.symm) (altBdyDiagAffine4D c s (handleToEuc4 p))) := by
      have hev2 : ((e_Φ ∘ ch.symm) ∘ (ch ∘ e_Φ.symm)) =ᶠ[𝓝 (altBdyDiagAffine4D c s (handleToEuc4 p))] id := by
        filter_upwards [(e_Φ.continuousOn_symm.isOpen_inter_preimage e_Φ.open_target ch.open_source).mem_nhds
          ⟨hmem_t, by rw [Set.mem_preimage, ← hF_handle_eq p]; exact mem_chart_source _ _⟩] with y hy
        change e_Φ (ch.symm (ch (e_Φ.symm y))) = y
        rw [ch.left_inv hy.2, e_Φ.right_inv hy.1]
      have hchain : (fderiv ℝ (e_Φ ∘ ch.symm) (ch (F_ext (handleToEuc4 p)))).comp
          (fderiv ℝ (ch ∘ e_Φ.symm) (altBdyDiagAffine4D c s (handleToEuc4 p))) =
          ContinuousLinearMap.id ℝ Euc4 := by
        have hfd := fderiv_comp (altBdyDiagAffine4D c s (handleToEuc4 p))
          (by rw [hF_handle_eq p] at htr_inv_cd; exact htr_inv_cd.differentiableAt (by simp))
          (htr_cd.differentiableAt (by simp))
        have hfd' : (fderiv ℝ (e_Φ ∘ ch.symm) (ch (F_ext (handleToEuc4 p)))).comp
            (fderiv ℝ (ch ∘ e_Φ.symm) (altBdyDiagAffine4D c s (handleToEuc4 p))) =
            fderiv ℝ ((e_Φ ∘ ch.symm) ∘ (ch ∘ e_Φ.symm)) (altBdyDiagAffine4D c s (handleToEuc4 p)) := by
          rw [hF_handle_eq p]; exact hfd.symm
        exact hfd'.trans (hev2.fderiv_eq.trans fderiv_id)
      have hinj : Function.Injective (fderiv ℝ (ch ∘ e_Φ.symm) (altBdyDiagAffine4D c s (handleToEuc4 p))) := fun v₁ v₂ h => by
        have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hchain
        have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hchain
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
        rw [← h1, h, h2]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hL_fd : fderiv ℝ (altBdyDiagAffine4D c s) (handleToEuc4 p) = altBdyDiagLin4D c s := by
      rw [show altBdyDiagAffine4D c s = fun z =>
          euc2ProdToEuc4 (c • WithLp.toLp 2 ![(1 / 2 : ℝ), 0], c • WithLp.toLp 2 ![(1 / 2 : ℝ), 0]) +
            altBdyDiagLin4D c s z from funext (altBdyDiagAffine4D_eq_add_lin c s)]
      exact ((hasFDerivAt_const _ _).add (altBdyDiagLin4D c s).hasFDerivAt).fderiv.trans (by simp)
    rw [fderiv_comp (handleToEuc4 p) (htr_cd.differentiableAt (by simp))
      ((contDiff_altBdyDiagAffine4D c s).differentiable (by simp) _), hL_fd]
    exact htr_bij.comp (altBdyDiagLin4D_bijective hc_pos hs_pm)
  -- Package `b_F` and `F_aux`:
  let b_F : FramedDiskBoundary M K :=
    { map := fun q => F_ext (handleToEuc4 q.1)
      isEmbedding := ((hF_ext_sm.continuous.comp (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)).isClosedEmbedding
        (fun q₁ q₂ h => Subtype.ext (hF_handle_inj h))).isEmbedding
      disjoint_obstacle := hVhit_K.mono_left (by
        rintro _ ⟨q, rfl⟩; exact (hF_handle_Vuse q.1).1.1.1) }
  let F_aux : CInfFramedDisc b_F :=
    { framing := ⟨fun p => F_ext (handleToEuc4 p), hF_ext_sm.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := fun _ => rfl
      disjoint_K := hVhit_K.mono_left (by
        rintro _ ⟨p, rfl⟩; exact (hF_handle_Vuse p).1.1.1)
      locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun p₁ _ p₂ _ h => hF_handle_inj h⟩
      extMap := F_ext
      contMDiff_extMap := hF_ext_sm
      extMap_eq := fun _ => rfl }
  let y_D : Euc2 := u_hit.1 + v_sh
  let x_start : Euc2 := WithLp.toLp 2 ![-(1 / 2 : ℝ), 0]
  let x_end : Euc2 := WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
  have hyD_open : y_D ∈ OpenD2 := by
    rw [OpenD2, mem_ball_zero_iff]
    have htri := norm_add_le u_hit.1 v_sh
    rw [hvsh_norm] at htri
    linarith only [htri, hc_r0, hr₀_room, hc_pos]
  have hxs_norm : ‖x_start‖ = 1 / 2 := by
    have hsq : ‖x_start‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [x_start]
    nlinarith only [hsq, norm_nonneg x_start]
  have hxe_norm : ‖x_end‖ = 1 / 2 := by
    have hsq : ‖x_end‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [x_end]
    nlinarith only [hsq, norm_nonneg x_end]
  have hF_core_eq : ∀ u : ClosedD2, F_aux.core u = e_Φ.symm (altBdyDiagAffine4D c s (euc2ProdToEuc4 (u.1, 0))) := fun u =>
    hF_handle_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hF_xs_val : altBdyDiagAffine4D c s (euc2ProdToEuc4 (x_start, 0)) = euc2ProdToEuc4 (v_sh, 0) := by
    unfold altBdyDiagAffine4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    ext i; fin_cases i <;> simp [x_start, v_sh, e0, euc2ProdToEuc4, mkEuc4]
    ring
  have hF_xe_val : altBdyDiagAffine4D c s (euc2ProdToEuc4 (x_end, 0)) = euc2ProdToEuc4 (0, v_sh) := by
    unfold altBdyDiagAffine4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    ext i; fin_cases i <;> simp [x_end, v_sh, e0, euc2ProdToEuc4, mkEuc4]
    ring
  have hDF_eq : discCoreMap4D D_self.disc y_D = discCoreMap4D F_aux x_start := by
    have hxs_cl : x_start ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by linarith only [hxs_norm])
    have h1 : discCoreMap4D F_aux x_start = F_aux.core ⟨x_start, hxs_cl⟩ :=
      F_aux.extMap_eq (⟨x_start, hxs_cl⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [h1, hF_core_eq, hF_xs_val, heΦ_D v_sh (by rw [hvsh_norm]; linarith only [hc_r0, hc_pos])]
  have hMF_eq : discCoreMap4D D_merid'.disc 0 = discCoreMap4D F_aux x_end := by
    have hxe_cl : x_end ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by linarith only [hxe_norm])
    have h1 : discCoreMap4D F_aux x_end = F_aux.core ⟨x_end, hxe_cl⟩ :=
      F_aux.extMap_eq (⟨x_end, hxe_cl⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [h1, hF_core_eq, hF_xe_val, heΦ_M v_sh (by rw [hvsh_norm]; linarith only [hc_r0, hc_pos]),
      D_merid.reparamAltBdyBumpShift_core_eq, hsh_0]
  -- Step 5: Compute exact transverse signs of `(F_aux, D_self)` and `(F_aux, D_merid')` in the single chart `e_Φ`!
  have hF_core_sm : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D F_aux) :=
    F_aux.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hD_core_sm : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D_self.disc) :=
    D_self.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hM'_core_sm : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D_merid'.disc) :=
    D_merid'.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hF_xs_src : discCoreMap4D F_aux x_start ∈ e_Φ.source := by
    rw [← hDF_eq, ← heΦ_D v_sh (by rw [hvsh_norm]; linarith only [hc_r0, hc_pos])]
    exact e_Φ.map_target (by rw [heΦ_tgt, mem_ball_zero_iff, show ‖euc2ProdToEuc4 (v_sh, 0)‖ = c by
      have hsq : ‖euc2ProdToEuc4 (v_sh, 0)‖ ^ 2 = c ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [euc2ProdToEuc4, v_sh, e0]
      nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (v_sh, 0)), hc_pos]]; linarith only [hc_r0, hc_pos])
  have hF_xe_src : discCoreMap4D F_aux x_end ∈ e_Φ.source := by
    rw [← hMF_eq, D_merid.reparamAltBdyBumpShift_core_eq, hsh_0,
      ← heΦ_M v_sh (by rw [hvsh_norm]; linarith only [hc_r0, hc_pos])]
    exact e_Φ.map_target (by rw [heΦ_tgt, mem_ball_zero_iff, show ‖euc2ProdToEuc4 (0, v_sh)‖ = c by
      have hsq : ‖euc2ProdToEuc4 (0, v_sh)‖ ^ 2 = c ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [euc2ProdToEuc4, v_sh, e0]
      nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (0, v_sh)), hc_pos]]; linarith only [hc_r0, hc_pos])
  have hchartSign_eq : orient.chartSign e_Φ (discCoreMap4D F_aux x_start) =
      orient.chartSign e_Φ (discCoreMap4D F_aux x_end) := by
    have hconn : IsPreconnected e_Φ.source := by
      have hsrc_eq : e_Φ.source = e_Φ.symm '' Metric.ball (0 : Euc4) r₀ := by
        rw [← heΦ_tgt]; exact e_Φ.symm_image_target_eq_source.symm
      rw [hsrc_eq]
      exact (convex_ball (0 : Euc4) r₀).isPreconnected.image _
        (heΦ_tgt ▸ e_Φ.continuousOn_symm)
    exact extSphere_chartSign_const_of_isPreconnected orient heΦ_max hconn Subset.rfl hF_xs_src hF_xe_src
  have heΦ_F_evt : ∀ u : Euc2, ‖u‖ ≤ 1 →
      (e_Φ ∘ discCoreMap4D F_aux) =ᶠ[𝓝 u] fun x => altBdyDiagAffine4D c s (euc2ProdToEuc4 (x, 0)) := fun u hu => by
    let u_cl : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu⟩
    have hev1 := hF_handle_evt (u_cl, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hcont_emb : Continuous (fun x : Euc2 => euc2ProdToEuc4 (x, 0)) :=
      euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)
    have hmem_t : altBdyDiagAffine4D c s (euc2ProdToEuc4 (u, 0)) ∈ e_Φ.target :=
      hF_handle_mem_tgt (u_cl, ⟨0, mem_closedBall_self zero_le_one⟩)
    filter_upwards [hcont_emb.continuousAt.preimage_mem_nhds hev1,
      ((contDiff_altBdyDiagAffine4D c s).continuous.comp hcont_emb).continuousAt.preimage_mem_nhds
        (e_Φ.open_target.mem_nhds hmem_t)] with x hx1 hx2
    change e_Φ (F_ext (euc2ProdToEuc4 (x, 0))) = altBdyDiagAffine4D c s (euc2ProdToEuc4 (x, 0))
    have hx1' : F_ext (euc2ProdToEuc4 (x, 0)) = e_Φ.symm (altBdyDiagAffine4D c s (euc2ProdToEuc4 (x, 0))) := hx1
    have hx2' : altBdyDiagAffine4D c s (euc2ProdToEuc4 (x, 0)) ∈ e_Φ.target := hx2
    rw [hx1', e_Φ.right_inv hx2']
  have heΦ_D_evt : (e_Φ ∘ discCoreMap4D D_self.disc) =ᶠ[𝓝 y_D] fun x => euc2ProdToEuc4 (x - u_hit.1, 0) := by
    have hlt : ‖y_D - u_hit.1‖ < r₀ := by
      dsimp only [y_D]; rw [add_sub_cancel_left, hvsh_norm]; linarith only [hc_r0, hc_pos]
    filter_upwards [((isOpen_lt continuous_norm continuous_const).preimage
      (continuous_id.sub continuous_const)).mem_nhds hlt] with x hx
    have hx_eq : u_hit.1 + (x - u_hit.1) = x := add_sub_cancel u_hit.1 x
    have hnorm : ‖euc2ProdToEuc4 (x - u_hit.1, 0)‖ = ‖x - u_hit.1‖ := by
      have hsq : ‖euc2ProdToEuc4 (x - u_hit.1, 0)‖ ^ 2 = ‖x - u_hit.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, euc2_norm_sq_expand]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
      nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (x - u_hit.1, 0)), norm_nonneg (x - u_hit.1)]
    change e_Φ (discCoreMap4D D_self.disc x) = euc2ProdToEuc4 (x - u_hit.1, 0)
    conv_lhs => rw [← hx_eq]
    rw [← heΦ_D (x - u_hit.1) hx, e_Φ.right_inv (by rw [heΦ_tgt, mem_ball_zero_iff, hnorm]; exact hx)]
  have heΦ_M'_evt : (e_Φ ∘ discCoreMap4D D_merid'.disc) =ᶠ[𝓝 (0 : Euc2)] fun y => euc2ProdToEuc4 (0, y + v_sh) := by
    have hlt1 : ‖(0 : Euc2)‖ < 1 / 12 := by simp
    have hlt2 : ‖(0 : Euc2) + v_sh‖ < r₀ := by rw [zero_add, hvsh_norm]; linarith only [hc_r0, hc_pos]
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt1,
      ((isOpen_lt continuous_norm continuous_const).preimage (continuous_id.add continuous_const)).mem_nhds hlt2] with y hy1 hy2
    change e_Φ (discCoreMap4D D_merid'.disc y) = euc2ProdToEuc4 (0, y + v_sh)
    rw [D_merid.reparamAltBdyBumpShift_core_eq, altBdyBumpShift2D_eq_add_of_norm_le v_sh hy1.le,
      ← heΦ_M (y + v_sh) hy2]
    have hnorm : ‖euc2ProdToEuc4 (0, y + v_sh)‖ = ‖y + v_sh‖ := by
      have hsq : ‖euc2ProdToEuc4 (0, y + v_sh)‖ ^ 2 = ‖y + v_sh‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, euc2_norm_sq_expand]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
      nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (0, y + v_sh)), norm_nonneg (y + v_sh)]
    exact e_Φ.right_inv (by rw [heΦ_tgt, mem_ball_zero_iff, hnorm]; exact hy2)
  have hF_core_fd : ∀ u : Euc2, ‖u‖ ≤ 1 →
      fderiv ℝ (e_Φ ∘ discCoreMap4D F_aux) u =
        (altBdyDiagLin4D c s).comp (euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ Euc2 Euc2)) := fun u hu => by
    rw [(heΦ_F_evt u hu).fderiv_eq]
    have hcomp : (fun x : Euc2 => altBdyDiagAffine4D c s (euc2ProdToEuc4 (x, 0))) =
        fun x => ((altBdyDiagLin4D c s).comp (euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ Euc2 Euc2))) x +
          euc2ProdToEuc4 (c • WithLp.toLp 2 ![(1 / 2 : ℝ), 0], c • WithLp.toLp 2 ![(1 / 2 : ℝ), 0]) := by
      funext x; rw [add_comm]; exact altBdyDiagAffine4D_eq_add_lin c s (euc2ProdToEuc4 (x, 0))
    rw [hcomp]
    exact (((altBdyDiagLin4D c s).comp (euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ Euc2 Euc2))).hasFDerivAt.add_const _).fderiv
  have hD_core_fd : fderiv ℝ (e_Φ ∘ discCoreMap4D D_self.disc) y_D =
      euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ Euc2 Euc2) := by
    rw [heΦ_D_evt.fderiv_eq]
    have hcomp : (fun x : Euc2 => euc2ProdToEuc4 (x - u_hit.1, 0)) =
        fun x => euc2ProdToEuc4CLM (ContinuousLinearMap.inl ℝ Euc2 Euc2 x) +
          euc2ProdToEuc4 (-u_hit.1, 0) := by
      funext x; ext i; fin_cases i <;> simp [euc2ProdToEuc4, euc2ProdToEuc4CLM] <;> ring
    rw [hcomp]
    exact ((euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ Euc2 Euc2)).hasFDerivAt.add_const _).fderiv
  have hM'_core_fd : fderiv ℝ (e_Φ ∘ discCoreMap4D D_merid'.disc) 0 =
      euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inr ℝ Euc2 Euc2) := by
    rw [heΦ_M'_evt.fderiv_eq]
    have hcomp : (fun y : Euc2 => euc2ProdToEuc4 (0, y + v_sh)) =
        fun y => euc2ProdToEuc4CLM (ContinuousLinearMap.inr ℝ Euc2 Euc2 y) +
          euc2ProdToEuc4 (0, v_sh) := by
      funext y; ext i; fin_cases i <;> simp [euc2ProdToEuc4, euc2ProdToEuc4CLM]
    rw [hcomp]
    exact ((euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inr ℝ Euc2 Euc2)).hasFDerivAt.add_const _).fderiv
  have hSign_FD : manifoldTransverseSign4D orient (discCoreMap4D F_aux) (discCoreMap4D D_self.disc) x_start y_D =
      orient.chartSign e_Φ (discCoreMap4D F_aux x_start) * (if target_flip then (1 : ℤ) else -1) := by
    rw [manifoldTransverseSign4D_eq_of_chart orient hF_core_sm.contMDiffAt hD_core_sm.contMDiffAt
      hDF_eq.symm heΦ_max hF_xs_src]
    congr 1; unfold transverseSign
    set h22 : 2 + 2 = 4 := by norm_num
    have hmat : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (transverseDiffMap h22 (e_Φ ∘ discCoreMap4D F_aux) (e_Φ ∘ discCoreMap4D D_self.disc) x_start y_D).toLinearMap =
        ![![-c, 0, 1, 0], ![0, c, 0, 1], ![c, 0, 0, 0], ![0, s * c, 0, 0]] := by
      ext i j
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
      change (transverseDiffMap h22 (e_Φ ∘ discCoreMap4D F_aux) (e_Φ ∘ discCoreMap4D D_self.disc) x_start y_D
        ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j)) i = _
      rw [transverseDiffMap, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, hF_core_fd x_start (by linarith only [hxs_norm]), hD_core_fd]
      fin_cases j <;> fin_cases i <;>
        simp [projLeft, projRight, prodEucEquiv, EuclideanSpace.basisFun_apply, EuclideanSpace.single,
          altBdyDiagLin4D, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM, euc2ProdToEuc4, euc4ToEuc2Prod]
      ring
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, hmat, det_diag_vs_horiz]
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc_pos
    cases target_flip
    · simp only [Bool.false_eq_true, ↓reduceIte, s]
      rw [ite_eq_right (by nlinarith only [hc2]), ite_eq_left (by nlinarith only [hc2])]
    · simp only [↓reduceIte, s, one_mul, ite_eq_left hc2]
  have hSign_FM : manifoldTransverseSign4D orient (discCoreMap4D F_aux) (discCoreMap4D D_merid'.disc) x_end 0 =
      -(orient.chartSign e_Φ (discCoreMap4D F_aux x_end)) := by
    rw [manifoldTransverseSign4D_eq_of_chart orient hF_core_sm.contMDiffAt hM'_core_sm.contMDiffAt
      hMF_eq.symm heΦ_max hF_xe_src]
    have hts : transverseSign (show 2 + 2 = 4 by norm_num) (e_Φ ∘ discCoreMap4D F_aux)
        (e_Φ ∘ discCoreMap4D D_merid'.disc) x_end 0 = -1 := by
      unfold transverseSign
      set h22 : 2 + 2 = 4 := by norm_num
      have hmat : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (transverseDiffMap h22 (e_Φ ∘ discCoreMap4D F_aux) (e_Φ ∘ discCoreMap4D D_merid'.disc) x_end 0).toLinearMap =
          ![![-c, 0, 0, 0], ![0, c, 0, 0], ![c, 0, 1, 0], ![0, s * c, 0, 1]] := by
        ext i j
        rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
        change (transverseDiffMap h22 (e_Φ ∘ discCoreMap4D F_aux) (e_Φ ∘ discCoreMap4D D_merid'.disc) x_end 0
          ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j)) i = _
        rw [transverseDiffMap, add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, hF_core_fd x_end (by linarith only [hxe_norm]), hM'_core_fd]
        fin_cases j <;> fin_cases i <;>
          simp [projLeft, projRight, prodEucEquiv, EuclideanSpace.basisFun_apply, EuclideanSpace.single,
            altBdyDiagLin4D, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM, euc2ProdToEuc4, euc4ToEuc2Prod]
        ring
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, hmat, det_diag_vs_vert]
      have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc_pos
      rw [ite_eq_right (by linarith only [hc2]), ite_eq_left (by linarith only [hc2])]
    rw [hts]; ring
  have hcs_pm : orient.chartSign e_Φ (discCoreMap4D F_aux x_start) = 1 ∨
      orient.chartSign e_Φ (discCoreMap4D F_aux x_start) = -1 :=
    orient.chartSign_eq_pm_one e_Φ heΦ_max (discCoreMap4D F_aux x_start) hF_xs_src
  have hProd_eq :
      manifoldTransverseSign4D orient (discCoreMap4D F_aux) (discCoreMap4D D_self.disc) x_start y_D *
        manifoldTransverseSign4D orient (discCoreMap4D F_aux) (discCoreMap4D D_merid'.disc) x_end 0 =
        if target_flip then (-1 : ℤ) else 1 := by
    rw [hSign_FD, hSign_FM, ← hchartSign_eq]
    rcases hcs_pm with h1 | h1 <;> rw [h1] <;> cases target_flip <;> norm_num
  -- Step 6: Global uniqueness of intersections with `D_self`, `D_merid'`, and avoidance of `p_hit`!
  have hNot_phit : p_hit ∉ Set.range F_aux.core := by
    rintro ⟨u, hu⟩
    rw [hF_core_eq u, ← heΦ_0] at hu
    have hEq := e_Φ.symm.injOn (hF_handle_mem_tgt (u, ⟨0, mem_closedBall_self zero_le_one⟩))
      (show (0 : Euc4) ∈ e_Φ.target by rw [heΦ_tgt]; exact Metric.mem_ball_self hr₀_pos) hu
    unfold altBdyDiagAffine4D at hEq
    rw [euc4ToEuc2Prod_handleToEuc4] at hEq
    have h0 := congrArg (fun z : Euc4 => z 0) hEq
    have h2 := congrArg (fun z : Euc4 => z 2) hEq
    simp [euc2ProdToEuc4, mkEuc4] at h0 h2
    have h0' : (2 : ℝ)⁻¹ - u.1 0 = 0 := h0.resolve_left hc_pos.ne'
    have h2' : (2 : ℝ)⁻¹ + u.1 0 = 0 := h2.resolve_left hc_pos.ne'
    linarith only [h0', h2']
  have hD_unique : ∀ x : ClosedD2, D_self.disc.core x ∈ Set.range F_aux.core → x.1 = y_D := by
    rintro x ⟨u, hu⟩
    rw [hF_core_eq u] at hu
    have hnot_far : D_self.disc.core x ∉ K_Dfar := by
      rw [← hu]
      exact (hr₁_sub (hF_handle_mem_r1 (u, ⟨0, mem_closedBall_self zero_le_one⟩))).2.1
    have hx_near : ‖(x : Euc2) - u_hit.1‖ < r₀ / 2 := by
      by_contra hge; push Not at hge; exact hnot_far ⟨x, hge, rfl⟩
    have hx_eq : D_self.disc.core x = e_Φ.symm (euc2ProdToEuc4 (x.1 - u_hit.1, 0)) := by
      rw [heΦ_D (x.1 - u_hit.1) (by linarith only [hx_near, hr₀_pos]), add_sub_cancel]
      exact (D_self.disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    have hx_tgt : euc2ProdToEuc4 (x.1 - u_hit.1, 0) ∈ e_Φ.target := by
      rw [heΦ_tgt, mem_ball_zero_iff]
      have hnorm : ‖euc2ProdToEuc4 (x.1 - u_hit.1, 0)‖ = ‖x.1 - u_hit.1‖ := by
        have hsq : ‖euc2ProdToEuc4 (x.1 - u_hit.1, 0)‖ ^ 2 = ‖x.1 - u_hit.1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, euc2_norm_sq_expand]
          simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
        nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (x.1 - u_hit.1, 0)), norm_nonneg (x.1 - u_hit.1)]
      rw [hnorm]; linarith only [hx_near, hr₀_pos]
    have hEq := e_Φ.symm.injOn (hF_handle_mem_tgt (u, ⟨0, mem_closedBall_self zero_le_one⟩)) hx_tgt
      (hu.trans hx_eq)
    unfold altBdyDiagAffine4D at hEq
    rw [euc4ToEuc2Prod_handleToEuc4] at hEq
    have h2 := congrArg (fun z : Euc4 => z 2) hEq
    have h3 := congrArg (fun z : Euc4 => z 3) hEq
    have h0 := congrArg (fun z : Euc4 => z 0) hEq
    have h1 := congrArg (fun z : Euc4 => z 1) hEq
    simp [euc2ProdToEuc4, mkEuc4] at h0 h1 h2 h3
    have hu0 : u.1 0 = -(1 / 2 : ℝ) := by linarith only [h2.resolve_left hc_pos.ne']
    have hu1 : u.1 1 = 0 := by
      have h3' := h3.resolve_left hc_pos.ne'
      rcases hs_pm with hs1 | hs1
      · rw [hs1] at h3'; exact h3'.resolve_left (by norm_num)
      · rw [hs1] at h3'; exact h3'.resolve_left (by norm_num)
    rw [hu0] at h0
    rw [hu1] at h1
    ext i; fin_cases i
    · change x.1 0 = u_hit.1 0 + c * 1; linarith only [h0]
    · change x.1 1 = u_hit.1 1 + c * 0; linarith only [h1]
  have hM'_unique : ∀ w : ClosedD2, D_merid'.disc.core w ∈ Set.range F_aux.core → w.1 = 0 := by
    rintro w ⟨u, hu⟩
    rw [hF_core_eq u] at hu
    let w_sh : ClosedD2 := ⟨altBdyBumpShift2D v_sh w.1,
      mem_closedBall_zero_iff.mpr ((hsh_le w.1).mp (mem_closedBall_zero_iff.mp w.2))⟩
    have hw_eq : D_merid'.disc.core w = D_merid.disc.core w_sh := rfl
    rw [hw_eq] at hu
    have hnot_far : D_merid.disc.core w_sh ∉ K_Mfar := by
      rw [← hu]
      exact (hr₁_sub (hF_handle_mem_r1 (u, ⟨0, mem_closedBall_self zero_le_one⟩))).2.2
    have hw_near : ‖(w_sh : Euc2)‖ < r₀ / 2 := by
      by_contra hge; push Not at hge; exact hnot_far ⟨w_sh, hge, rfl⟩
    have hw_eq' : D_merid.disc.core w_sh = e_Φ.symm (euc2ProdToEuc4 (0, w_sh.1)) := by
      rw [heΦ_M w_sh.1 (by linarith only [hw_near, hr₀_pos])]
      exact (D_merid.disc.extMap_eq (w_sh, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    have hw_tgt : euc2ProdToEuc4 (0, w_sh.1) ∈ e_Φ.target := by
      rw [heΦ_tgt, mem_ball_zero_iff]
      have hnorm : ‖euc2ProdToEuc4 (0, w_sh.1)‖ = ‖w_sh.1‖ := by
        have hsq : ‖euc2ProdToEuc4 (0, w_sh.1)‖ ^ 2 = ‖w_sh.1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, euc2_norm_sq_expand]
          simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
        nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (0, w_sh.1)), norm_nonneg w_sh.1]
      rw [hnorm]; linarith only [hw_near, hr₀_pos]
    have hEq := e_Φ.symm.injOn (hF_handle_mem_tgt (u, ⟨0, mem_closedBall_self zero_le_one⟩)) hw_tgt
      (hu.trans hw_eq')
    unfold altBdyDiagAffine4D at hEq
    rw [euc4ToEuc2Prod_handleToEuc4] at hEq
    have h0 := congrArg (fun z : Euc4 => z 0) hEq
    have h1 := congrArg (fun z : Euc4 => z 1) hEq
    have h2 := congrArg (fun z : Euc4 => z 2) hEq
    have h3 := congrArg (fun z : Euc4 => z 3) hEq
    simp [euc2ProdToEuc4, mkEuc4] at h0 h1 h2 h3
    have hu0 : u.1 0 = 1 / 2 := by linarith only [h0.resolve_left hc_pos.ne']
    have hu1 : u.1 1 = 0 := h1.resolve_left hc_pos.ne'
    rw [hu0] at h2
    rw [hu1] at h3
    have hwsh_val : w_sh.1 = v_sh := by
      ext i; fin_cases i
      · change w_sh.1 0 = c * 1; linarith only [h2]
      · change w_sh.1 1 = c * 0; linarith only [h3]
    exact hsh_bij.1 (hwsh_val.trans hsh_0.symm)
  -- Package all 28 conclusions cleanly!
  refine ⟨c, D_merid', b_F, F_aux, y_D, x_start, x_end, w_hit,
    hc_pos, hc_64, rfl, hyD_open, rfl, rfl, rfl, hwhit_norm,
    D_merid.reparamAltBdyBumpShift_range_eq v_sh hsh_bij hsh_bij_fd hsh_lt hsh_le,
    D_merid.reparamAltBdyBumpShift_open_eq v_sh hsh_bij hsh_bij_fd hsh_lt hsh_le,
    fun p hp => D_merid.reparamAltBdyBumpShift_collar_eq v_sh hsh_bij hsh_bij_fd hsh_lt hsh_le hp,
    D_merid.reparamAltBdyBumpShift_injective v_sh hsh_bij hsh_bij_fd hsh_lt hsh_le hM_inj,
    hM'_only, hM'_sign_eq, hF_bij, hF_handle_inj,
    by rintro _ ⟨p, rfl⟩; exact (hF_handle_Vuse p).1.1.1,
    Set.disjoint_left.mpr (by rintro _ ⟨p, rfl⟩ hA; exact (hF_handle_Vuse p).1.1.2 hA),
    hNot_phit, hDF_eq, ?_, hMF_eq, ?_, hProd_eq, hD_unique, hM'_unique, ?_, ?_⟩
  · rw [manifoldTransverseSign4D_swap orient hDF_eq.symm, hSign_FD]
    rcases hcs_pm with h1 | h1 <;> rw [h1] <;> cases target_flip <;> norm_num
  · rw [hSign_FM, ← hchartSign_eq]
    rcases hcs_pm with h1 | h1 <;> rw [h1] <;> norm_num
  · rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨u, hu⟩
    change (2 / 3 : ℝ) ≤ ‖(p.1 : Euc2)‖ at hp
    have h1 : D_merid'.disc.framing p = D_merid.disc.framing p :=
      D_merid.reparamAltBdyBumpShift_collar_eq v_sh hsh_bij hsh_bij_fd hsh_lt hsh_le (by linarith only [hp])
    have hu' : F_ext (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) = D_merid.disc.framing p :=
      hu.trans h1
    exact (hF_handle_Vuse (u, ⟨0, mem_closedBall_self zero_le_one⟩)).1.2 (hu'.symm ▸ ⟨p, hp, rfl⟩)
  · rw [Set.disjoint_left]
    rintro _ ⟨q, rfl⟩ ⟨u, hu⟩
    have hu' : F_ext (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) = b_merid.map q := hu
    exact (hF_handle_Vuse (u, ⟨0, mem_closedBall_self zero_le_one⟩)).2 (hu'.symm ▸ ⟨q, rfl⟩)

end LocalDiagGuidingDisc

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.exists_altBdyBumpShift2D_thresh
#print axioms Poincare4DModern.Core.exists_transverse_straight_chart_4d
#print axioms Poincare4DModern.Core.exists_local_diag_guiding_disc_4d
