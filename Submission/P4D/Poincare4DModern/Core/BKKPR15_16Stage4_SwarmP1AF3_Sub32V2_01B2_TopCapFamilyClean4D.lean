import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_01B1_TopCapPrepAndSingleStep4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_01_ShellBudgetAndObstruction124D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` V2 — Module 01B2: Stage-0 Global Top-Cap Cleanup (`Sub32Stage0CleanCaps`)
(`BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_01B2_TopCapFamilyClean4D`)

Executes the countable Stage-0 cleanup of `extra05_topCap S2_r1 → topCap0` (keeping `M_B0 := W.M_B`
completely untouched!) against any `W : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2_r1`:

1. **`sub32_radial_scale_cap_4d`**: smooth radial reparameterization of a `SmoothCap4D b` acting as
   exact positive linear scaling `s₀ • x` (`0 < s₀ < 1`) on `closedBall 0 (1/2)` and identity on
   `{3/4 ≤ ‖x‖}`, preserving `Set.range framing`, `Set.range core`, `doublePoints.Finite`,
   `manifoldTransverseSign4D`, and `SwarmFilledPairing` identically!
2. **`sub32_openCap_subset_of_framing_subset`**: 4-line proof that any `SmoothCap4D b` whose 4D
   framing range lies inside `D`'s framing range automatically has `swarmTwoRoundOpenCap D' ⊆
   swarmTwoRoundOpenCap D`.
3. **`sub32_stage0_clean_topCap_family`**:
   - Thins each `extra05_topCap S2_r1 t` via `sub32_thin_cap_avoid_closed` so its 4D framing avoids
     every foreign top-cap attaching boundary `L_bdy t`.
   - Enumerates `Extra05TopCapIdx S2_r1 ↪ ℕ` via `swarmW09B_countable_of_locallyFinite_nonempty`.
   - Recursively runs `sub32_single_topCap_clean_step` at step `n = e t` (modifying each cap at
     most once, so `caps_lim t := state (e t + 1) t` with zero convergence issues!).
   - Radially rescales each `caps_lim t` by `s₀ = 2 * r_hit t ∈ (0, 1)` via
     `sub32_radial_scale_cap_4d`, ensuring FULL `ball 0 (1/2)` avoidance of `v0Stage4Obs Qv`
     (including `b_A ∪ b_B`) and ALL Obstruction-11A triple-point / DP-hit clearances!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff InnerProductSpace

section RadialScaleAndCoreHelpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Any `SmoothCap4D b` whose 4D framing range lies inside `D`'s framing range has its open framed
cap inside `D`'s open framed cap (by `D'.open_disj_bdy`). -/
lemma sub32_openCap_subset_of_framing_subset
    {K : Set M} {b : FramedDiskBoundary M K} {D' D : SmoothCap4D b}
    (hsub : Set.range D'.disc.framing ⊆ Set.range D.disc.framing) :
    swarmTwoRoundOpenCap D' ⊆ swarmTwoRoundOpenCap D := by
  rintro y ⟨p, hp, rfl⟩
  obtain ⟨q, hq⟩ := hsub ⟨p, rfl⟩
  refine ⟨q, ?_, hq⟩
  by_contra hq_not
  have hq1 : ‖(q.1 : Euc 2)‖ = 1 :=
    le_antisymm (mem_closedBall_zero_iff.mp q.1.2)
      (le_of_not_gt fun h => hq_not (mem_ball_zero_iff.mpr h))
  let qa : attachingRegion := ⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩
  exact Set.disjoint_left.mp D'.open_disj_bdy ⟨p, hp, rfl⟩
    ⟨qa, (D.disc.agrees_boundary qa).symm.trans hq⟩

/-- If two `CInfFramedDisc`s have identical `.core`, then their `discCoreMap4D`s agree in a
neighborhood of every interior point `u ∈ OpenD2`, preserving `manifoldTransverseSign4D` and
`IsManifoldTransverseAt 4` identically. -/
lemma sub32_discCoreMap4D_sign_eq_of_core_eq
    (orient : SmoothOrientation4D M)
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    {D₁ D₁' : CInfFramedDisc b₁} {D₂ : CInfFramedDisc b₂}
    (hcore : D₁'.core = D₁.core) {u v : ClosedD2} (hu : ‖(u : Euc 2)‖ < 1) :
    manifoldTransverseSign4D orient (discCoreMap4D D₁') (discCoreMap4D D₂) u.1 v.1 =
      manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₂) u.1 v.1 := by
  have hev : discCoreMap4D D₁' =ᶠ[𝓝 u.1] discCoreMap4D D₁ := by
    refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu)) fun w hw => ?_
    have hw_cl : w ∈ ClosedD2 := closedBall_subset_closedBall le_rfl (ball_subset_closedBall hw)
    rw [discCoreMap4D_eq_core D₁' ⟨w, hw_cl⟩, discCoreMap4D_eq_core D₁ ⟨w, hw_cl⟩, hcore]
  have hEq_u : discCoreMap4D D₁' u.1 = discCoreMap4D D₁ u.1 := hev.self_of_nhds
  unfold manifoldTransverseSign4D transverseSign
  rw [hEq_u]
  have hev_c : (chartAt Euc4 (discCoreMap4D D₁ u.1) ∘ discCoreMap4D D₁') =ᶠ[𝓝 u.1]
      (chartAt Euc4 (discCoreMap4D D₁ u.1) ∘ discCoreMap4D D₁) :=
    hev.mono fun w hw => congrArg (chartAt Euc4 (discCoreMap4D D₁ u.1)) hw
  have hfd : fderiv ℝ (chartAt Euc4 (discCoreMap4D D₁ u.1) ∘ discCoreMap4D D₁') u.1 =
      fderiv ℝ (chartAt Euc4 (discCoreMap4D D₁ u.1) ∘ discCoreMap4D D₁) u.1 :=
    hev_c.fderiv_eq
  have hT : transverseDiffMap (show 2 + 2 = 4 by norm_num)
      (chartAt Euc4 (discCoreMap4D D₁ u.1) ∘ discCoreMap4D D₁')
      (chartAt Euc4 (discCoreMap4D D₁ u.1) ∘ discCoreMap4D D₂) u.1 v.1 =
      transverseDiffMap (show 2 + 2 = 4 by norm_num)
      (chartAt Euc4 (discCoreMap4D D₁ u.1) ∘ discCoreMap4D D₁)
      (chartAt Euc4 (discCoreMap4D D₁ u.1) ∘ discCoreMap4D D₂) u.1 v.1 := by
    unfold transverseDiffMap; rw [hfd]
  dsimp only
  rw [hT]

/-- Positive scalar precomposition on the left preserves `manifoldTransverseSign4D` identically. -/
private lemma sub32_01b2_sign_scale_left
    (orient : SmoothOrientation4D M)
    {f₁ f₂ : Euc 2 → M} {g : Euc 2 → Euc 2} {y x₂ : Euc 2} {c_sc : ℝ} (hc_sc : 0 < c_sc)
    (hg_ev : g =ᶠ[𝓝 y] fun z => c_sc • z)
    (hf₁_diff : DifferentiableAt ℝ (chartAt Euc4 (f₁ (g y)) ∘ f₁) (g y)) :
    manifoldTransverseSign4D orient (f₁ ∘ g) f₂ y x₂ =
      manifoldTransverseSign4D orient f₁ f₂ (g y) x₂ := by
  unfold manifoldTransverseSign4D transverseSign
  dsimp only [Function.comp_apply]
  set e := chartAt Euc4 (f₁ (g y))
  have hcomp_ev : (e ∘ f₁ ∘ g) =ᶠ[𝓝 y] (fun z => (e ∘ f₁) (c_sc • z)) :=
    hg_ev.mono fun z hz => by simp [Function.comp_apply, hz]
  have hgy : g y = c_sc • y := hg_ev.self_of_nhds
  have hd_sc : HasFDerivAt (fun z : Euc 2 => c_sc • z) (c_sc • ContinuousLinearMap.id ℝ (Euc 2)) y :=
    (hasFDerivAt_id (𝕜 := ℝ) y).const_smul c_sc
  have hd_comp : HasFDerivAt (fun z : Euc 2 => (e ∘ f₁) (c_sc • z))
      ((fderiv ℝ (e ∘ f₁) (g y)).comp (c_sc • ContinuousLinearMap.id ℝ (Euc 2))) y := by
    have h1 : HasFDerivAt (e ∘ f₁) (fderiv ℝ (e ∘ f₁) (g y)) (c_sc • y) := by
      rw [← hgy]; exact hf₁_diff.hasFDerivAt
    exact h1.comp y hd_sc
  have hfd_eq : fderiv ℝ (e ∘ f₁ ∘ g) y = c_sc • fderiv ℝ (e ∘ f₁) (g y) := by
    rw [hcomp_ev.fderiv_eq, hd_comp.fderiv]
    ext v; simp
  let D_sc : Euc4 →ₗ[ℝ] Euc4 :=
    { toFun := fun z => WithLp.toLp 2 ![c_sc * z 0, c_sc * z 1, z 2, z 3]
      map_add' := fun a b => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c a => by ext i; fin_cases i <;> simp [mul_left_comm] }
  have hT_eq : (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ f₁ ∘ g) (e ∘ f₂) y x₂).toLinearMap =
      (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ f₁) (e ∘ f₂) (g y) x₂).toLinearMap.comp D_sc := by
    ext z
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, transverseDiffMap,
      ContinuousLinearMap.comp_apply, add_apply, hfd_eq, FunLike.coe_smul]
    have h1 : projLeft (show 2 + 2 = 4 by norm_num) (D_sc z) =
        c_sc • projLeft (show 2 + 2 = 4 by norm_num) z := by
      ext i; fin_cases i <;> simp [projLeft, prodEucEquiv, D_sc]
    have h2 : projRight (show 2 + 2 = 4 by norm_num) (D_sc z) =
        projRight (show 2 + 2 = 4 by norm_num) z := by
      ext i; fin_cases i <;> simp [projRight, prodEucEquiv, D_sc]
    rw [h1, h2, map_smul]; rfl
  have hdet_D : LinearMap.det D_sc = c_sc ^ 2 := by
    let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    rw [← LinearMap.det_toMatrix B]
    have hM : LinearMap.toMatrix B B D_sc = Matrix.diagonal (![c_sc, c_sc, (1 : ℝ), 1] : Fin 4 → ℝ) := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      have hBj : B j = EuclideanSpace.single j (1 : ℝ) := by
        ext k; simp [B, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
      rw [hBj]
      fin_cases i <;> fin_cases j <;> simp [B, D_sc, Matrix.diagonal, EuclideanSpace.single]
    rw [hM, Matrix.det_diagonal, Fin.prod_univ_four]; simp; ring
  have hdet_eq : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ f₁ ∘ g) (e ∘ f₂) y x₂).toLinearMap =
      LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ f₁) (e ∘ f₂) (g y) x₂).toLinearMap * c_sc ^ 2 := by
    rw [hT_eq, LinearMap.det_comp, hdet_D]
  have hc2 : 0 < c_sc ^ 2 := sq_pos_of_pos hc_sc
  rw [hdet_eq]
  set d := LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ f₁) (e ∘ f₂) (g y) x₂).toLinearMap
  have hpos_iff : 0 < d * c_sc ^ 2 ↔ 0 < d := mul_pos_iff_of_pos_right hc2
  have hneg_iff : d * c_sc ^ 2 < 0 ↔ d < 0 :=
    ⟨fun h => (mul_neg_iff.mp h).elim (fun h' => False.elim (by linarith [h'.2, hc2])) (fun h' => h'.1),
     fun h => mul_neg_of_neg_of_pos h hc2⟩
  by_cases h1 : 0 < d
  · simp only [h1, hpos_iff.mpr h1, ↓reduceIte]
  · by_cases h2 : d < 0
    · simp only [h1, mt hpos_iff.mp h1, h2, hneg_iff.mpr h2, ↓reduceIte]
    · simp only [h1, mt hpos_iff.mp h1, h2, mt hneg_iff.mp h2, ↓reduceIte]

/-- **Smooth Radial Rescaling of a `SmoothCap4D b`**:
Given `s₀ ∈ (0, 1)`, constructs a smooth radial diffeomorphism `φ` of `ClosedD2` acting as exact
linear scaling `x ↦ s₀ • x` on `closedBall 0 (1/2)` and identity on `{3/4 ≤ ‖x‖}`, and returns
`D' := D ∘ (φ × id) : SmoothCap4D b` preserving `Set.range framing`, `Set.range core`,
`doublePoints.Finite`, and `manifoldTransverseSign4D` on `ball 0 (1/2)`! -/
theorem sub32_radial_scale_cap_4d
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    {s₀ : ℝ} (hs₀_pos : 0 < s₀) (hs₀_lt1 : s₀ < 1) :
    ∃ (D' : SmoothCap4D b) (mapD : ClosedD2 ≃ₜ ClosedD2),
      (∀ u : ClosedD2, D'.disc.core u = D.disc.core (mapD u)) ∧
      (∀ u : ClosedD2, ‖(u : Euc 2)‖ ≤ 1 / 2 → (mapD u : Euc 2) = s₀ • (u : Euc 2)) ∧
      (∀ u : ClosedD2, ‖(mapD u : Euc 2)‖ < s₀ / 2 → ‖(u : Euc 2)‖ < 1 / 2) ∧
      (∀ p : StandardHandle, 3 / 4 ≤ ‖(p.1 : Euc 2)‖ → D'.disc.framing p = D.disc.framing p) ∧
      Set.range D'.disc.framing = Set.range D.disc.framing ∧
      Set.range D'.disc.core = Set.range D.disc.core ∧
      (D.disc.doublePoints.Finite → D'.disc.doublePoints.Finite) ∧
      (∀ (orient : SmoothOrientation4D M) (f₂ : Euc 2 → M) (u : ClosedD2) (v : Euc 2),
        ‖(u : Euc 2)‖ < 1 / 2 →
        manifoldTransverseSign4D orient (discCoreMap4D D'.disc) f₂ u.1 v =
          manifoldTransverseSign4D orient (discCoreMap4D D.disc) f₂ (mapD u).1 v) := by
  let c_s : ℝ := 1 - s₀
  have hcs0 : 0 < c_s := by dsimp [c_s]; linarith
  have h1mcs : 0 < 1 - c_s := by dsimp [c_s]; linarith
  have hdiff_pos : (0 : ℝ) < (3 / 4 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2 := by norm_num
  let bfun : ℝ → ℝ := fun s =>
    1 - Real.smoothTransition ((s - (1 / 2 : ℝ) ^ 2) / ((3 / 4 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2))
  have hb_cd : ContDiff ℝ ∞ bfun :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _))
  have hb_anti : Antitone bfun := fun s₁ s₂ h12 => by
    dsimp only [bfun]
    have hmon := Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (sub_le_sub_right h12 ((1 / 2 : ℝ) ^ 2)) hdiff_pos.le)
    linarith
  have hb_nonneg : ∀ s, 0 ≤ bfun s := fun s => by
    dsimp only [bfun]; linarith [Real.smoothTransition.le_one (x := (s - (1 / 2 : ℝ) ^ 2) / ((3 / 4 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2))]
  have hb_le1 : ∀ s, bfun s ≤ 1 := fun s => by
    dsimp only [bfun]; linarith [Real.smoothTransition.nonneg (x := (s - (1 / 2 : ℝ) ^ 2) / ((3 / 4 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2))]
  have hb_one : ∀ s, s ≤ (1 / 2 : ℝ) ^ 2 → bfun s = 1 := fun s hs => by
    dsimp only [bfun]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hdiff_pos.le), sub_zero]
  have hb_zero : ∀ s, (3 / 4 : ℝ) ^ 2 ≤ s → bfun s = 0 := fun s hs => by
    dsimp only [bfun]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hdiff_pos).mpr (by linarith)), sub_self]
  let α : ℝ → ℝ := fun s => 1 - c_s * bfun s
  have hα_cd : ContDiff ℝ ∞ α := contDiff_const.sub (contDiff_const.mul hb_cd)
  have hα_ge : ∀ s, s₀ ≤ α s := fun s => by dsimp [α, c_s]; nlinarith [hb_le1 s, hcs0]
  have hα_pos : ∀ s, 0 < α s := fun s => lt_of_lt_of_le hs₀_pos (hα_ge s)
  have hα_le1 : ∀ s, α s ≤ 1 := fun s => by dsimp [α]; nlinarith [hb_nonneg s, hcs0]
  have hα_mono : Monotone α := fun s₁ s₂ h12 => by
    dsimp only [α]; nlinarith [hb_anti h12, hcs0]
  have hα_deriv_nn : ∀ s, 0 ≤ deriv α s := fun s => hα_mono.deriv_nonneg
  let φ : Euc 2 → Euc 2 := fun x => α (‖x‖ ^ 2) • x
  have hnormSq_cd : ContDiff ℝ ∞ (fun x : Euc 2 => ‖x‖ ^ 2) := by
    have hEq : (fun x : Euc 2 => ‖x‖ ^ 2) = fun x : Euc 2 => inner ℝ x x := by
      funext x; exact (real_inner_self_eq_norm_sq x).symm
    rw [hEq]; exact contDiff_id.inner ℝ contDiff_id
  have hφ_cd : ContDiff ℝ ∞ φ := (hα_cd.comp hnormSq_cd).smul contDiff_id
  have hφ_norm : ∀ x, ‖φ x‖ = α (‖x‖ ^ 2) * ‖x‖ := fun x => by
    dsimp only [φ]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hα_pos _)]
  have hφ_in : ∀ x, ‖x‖ ≤ 1 / 2 → φ x = s₀ • x := fun x hx => by
    dsimp only [φ, α, c_s]
    rw [hb_one (‖x‖ ^ 2) (by nlinarith [norm_nonneg x])]; ring_nf
  have hφ_out : ∀ x, 3 / 4 ≤ ‖x‖ → φ x = x := fun x hx => by
    dsimp only [φ, α]
    rw [hb_zero (‖x‖ ^ 2) (by nlinarith [norm_nonneg x]), mul_zero, sub_zero, one_smul]
  let g : ℝ → ℝ := fun r => α (r ^ 2) * r
  have hg_cont : Continuous g := (hα_cd.continuous.comp (continuous_pow 2)).mul continuous_id
  have hg_strict : StrictMonoOn g (Set.Ici (0 : ℝ)) := fun r₁ hr₁ r₂ hr₂ h12 => by
    have hα12 : α (r₁ ^ 2) ≤ α (r₂ ^ 2) := hα_mono (by nlinarith [hr₁.out, hr₂.out])
    have h1 : α (r₁ ^ 2) * r₁ < α (r₁ ^ 2) * r₂ := mul_lt_mul_of_pos_left h12 (hα_pos _)
    have h2 : α (r₁ ^ 2) * r₂ ≤ α (r₂ ^ 2) * r₂ := mul_le_mul_of_nonneg_right hα12 hr₂.out
    linarith
  have hg_zero : g 0 = 0 := by simp [g]
  have hg_ge : ∀ r, 3 / 4 ≤ r → g r = r := fun r hr => by
    dsimp only [g, α]; rw [hb_zero (r ^ 2) (by nlinarith), mul_zero, sub_zero, one_mul]
  have hφ_bij_fun : Function.Bijective φ := by
    constructor
    · intro x₁ x₂ hEq
      have hn : g ‖x₁‖ = g ‖x₂‖ := by simpa only [g, ← hφ_norm] using congrArg norm hEq
      have hneq : ‖x₁‖ = ‖x₂‖ :=
        hg_strict.injOn (Set.mem_Ici.mpr (norm_nonneg x₁)) (Set.mem_Ici.mpr (norm_nonneg x₂)) hn
      dsimp only [φ] at hEq; rw [hneq] at hEq
      exact smul_right_injective (Euc 2) (hα_pos (‖x₂‖ ^ 2)).ne' hEq
    · intro y
      by_cases hy0 : y = 0
      · subst hy0; exact ⟨0, by simp [φ]⟩
      · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        let R_hi : ℝ := max (3 / 4 : ℝ) ‖y‖
        have hRhi_ge : (3 / 4 : ℝ) ≤ R_hi := le_max_left _ _
        have hRhi_y : ‖y‖ ≤ g R_hi := by rw [hg_ge R_hi hRhi_ge]; exact le_max_right _ _
        have hmem : ‖y‖ ∈ Set.Icc (g 0) (g R_hi) := ⟨by rw [hg_zero]; exact hy_pos.le, hRhi_y⟩
        obtain ⟨r₀, hr₀_mem, hgr₀⟩ := intermediate_value_Icc (by linarith) hg_cont.continuousOn hmem
        have hr₀_pos : 0 < r₀ := by
          by_contra hle; push Not at hle
          have hr₀0 : r₀ = 0 := le_antisymm hle hr₀_mem.1
          rw [hr₀0, hg_zero] at hgr₀; linarith
        let x : Euc 2 := (r₀ / ‖y‖) • y
        have hx_norm : ‖x‖ = r₀ := by
          dsimp only [x]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr₀_pos hy_pos), div_mul_cancel₀ _ hy_pos.ne']
        refine ⟨x, ?_⟩
        dsimp only [φ, x]
        rw [hx_norm, smul_smul]
        have hcoeff : α (r₀ ^ 2) * (r₀ / ‖y‖) = 1 := by
          have : α (r₀ ^ 2) * r₀ = ‖y‖ := hgr₀
          field_simp [hy_pos.ne']; linarith
        rw [hcoeff, one_smul]
  have hφ_fderiv_bij : ∀ x : Euc 2, Function.Bijective (fderiv ℝ φ x) := fun x => by
    have hd_nsq : HasFDerivAt (fun z : Euc 2 => ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
      have h1 := (hasFDerivAt_id (𝕜 := ℝ) x).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) x)
      have hL : (fderivInnerCLM ℝ (x, x)).comp
          ((ContinuousLinearMap.id ℝ (Euc 2)).prod (ContinuousLinearMap.id ℝ (Euc 2))) =
          (2 : ℝ) • innerSL ℝ x := by
        ext v
        simp [fderivInnerCLM_apply, real_inner_comm, two_mul]
      have hEq : (fun z : Euc 2 => ‖z‖ ^ 2) = fun z : Euc 2 => inner ℝ z z := by
        funext z; exact (real_inner_self_eq_norm_sq z).symm
      rw [hEq, ← hL]; exact h1
    have hd_α : HasFDerivAt (fun z : Euc 2 => α (‖z‖ ^ 2)) ((deriv α (‖x‖ ^ 2) * 2) • innerSL ℝ x) x := by
      have h1 := (hα_cd.contDiffAt.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.comp x hd_nsq
      have hL : (ContinuousLinearMap.toSpanSingleton ℝ (deriv α (‖x‖ ^ 2))).comp ((2 : ℝ) • innerSL ℝ x) =
          (deriv α (‖x‖ ^ 2) * 2) • innerSL ℝ x := by
        ext v; simp [mul_comm, mul_left_comm]
      rw [← hL]; exact h1
    have hd_φ : HasFDerivAt φ
        (α (‖x‖ ^ 2) • ContinuousLinearMap.id ℝ (Euc 2) +
          (((deriv α (‖x‖ ^ 2) * 2) • innerSL ℝ x).smulRight x)) x :=
      hd_α.smul (hasFDerivAt_id (𝕜 := ℝ) x)
    have hfd_apply : ∀ v : Euc 2, fderiv ℝ φ x v =
        (2 * deriv α (‖x‖ ^ 2) * inner ℝ x v) • x + α (‖x‖ ^ 2) • v := fun v => by
      rw [hd_φ.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      rw [add_comm]
      congr 1; congr 1; ring
    have hinj : Function.Injective (fderiv ℝ φ x) := by
      rw [injective_iff_map_eq_zero]; intro v hv
      have h0 : inner ℝ (fderiv ℝ φ x v) v = 0 := by rw [hv, inner_zero_left]
      rw [hfd_apply v, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq] at h0
      have hterm1 : 0 ≤ 2 * deriv α (‖x‖ ^ 2) * (inner ℝ x v) ^ 2 := by
        have hda := hα_deriv_nn (‖x‖ ^ 2); positivity
      have hterm2 : 0 ≤ α (‖x‖ ^ 2) * ‖v‖ ^ 2 := by
        have ha := hα_pos (‖x‖ ^ 2); positivity
      have hcomm : inner ℝ x v * inner ℝ x v = (inner ℝ x v) ^ 2 := (sq _).symm
      have hvn : ‖v‖ ^ 2 = 0 := by have ha := hα_pos (‖x‖ ^ 2); nlinarith [hterm1, hterm2, hcomm]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hvn)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let eφ : Euc 2 ≃ Euc 2 := Equiv.ofBijective φ hφ_bij_fun
  let ψ : Euc 2 → Euc 2 := eφ.symm
  have hψφ : ∀ x, ψ (φ x) = x := eφ.symm_apply_apply
  have hφψ : ∀ y, φ (ψ y) = y := eφ.apply_symm_apply
  have hψ_cd : ContDiff ℝ ∞ ψ := by
    rw [contDiff_iff_contDiffAt]; intro y
    let x := ψ y
    let L : Euc 2 ≃L[ℝ] Euc 2 :=
      (LinearEquiv.ofBijective (fderiv ℝ φ x).toLinearMap (hφ_fderiv_bij x)).toContinuousLinearEquiv
    have hfd : HasFDerivAt φ (L : Euc 2 →L[ℝ] Euc 2) x := by
      have hEq : (L : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ φ x := ContinuousLinearMap.ext fun _ => rfl
      rw [hEq]; exact (hφ_cd.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    let ph := hφ_cd.contDiffAt.toOpenPartialHomeomorph φ hfd (by simp)
    have hph_cd : ContDiffAt ℝ ∞ ph.symm (φ x) :=
      ContDiffAt.to_localInverse (hφ_cd.contDiffAt) hfd (by simp)
    have hph_eq : ph.symm =ᶠ[𝓝 y] ψ := by
      have hy_tgt : y ∈ ph.target := by
        rw [← hφψ y]; exact ph.map_source (hφ_cd.contDiffAt.mem_toOpenPartialHomeomorph_source hfd (by simp))
      refine Filter.eventually_of_mem (ph.open_target.mem_nhds hy_tgt) fun z hz => ?_
      have h1 : φ (ph.symm z) = z := by
        have := ph.right_inv hz
        rwa [hφ_cd.contDiffAt.toOpenPartialHomeomorph_coe hfd (by simp)] at this
      exact hφ_bij_fun.1 (h1.trans (hφψ z).symm)
    have hph_eq' : ψ =ᶠ[𝓝 (φ x)] ph.symm := by
      rw [hφψ y]; exact hph_eq.symm
    have hcd_ψ : ContDiffAt ℝ ∞ ψ (φ x) := hph_cd.congr_of_eventuallyEq hph_eq'
    rwa [hφψ y] at hcd_ψ
  have hφ_le1 : ∀ x, ‖φ x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := fun x => by
    have hg1 : g 1 = 1 := hg_ge 1 (by norm_num)
    rw [hφ_norm x]; change g ‖x‖ ≤ 1 ↔ ‖x‖ ≤ 1
    conv_lhs => rw [← hg1]
    exact hg_strict.le_iff_le (Set.mem_Ici.mpr (norm_nonneg x)) (Set.mem_Ici.mpr zero_le_one)
  have hφ_lt1 : ∀ x, ‖φ x‖ < 1 ↔ ‖x‖ < 1 := fun x => by
    have hg1 : g 1 = 1 := hg_ge 1 (by norm_num)
    rw [hφ_norm x]; change g ‖x‖ < 1 ↔ ‖x‖ < 1
    conv_lhs => rw [← hg1]
    exact hg_strict.lt_iff_lt (Set.mem_Ici.mpr (norm_nonneg x)) (Set.mem_Ici.mpr zero_le_one)
  have hψ_le1 : ∀ y, ‖ψ y‖ ≤ 1 ↔ ‖y‖ ≤ 1 := fun y => by
    have := hφ_le1 (ψ y); rw [hφψ y] at this; exact this.symm
  have hψ_lt1 : ∀ y, ‖ψ y‖ < 1 ↔ ‖y‖ < 1 := fun y => by
    have := hφ_lt1 (ψ y); rw [hφψ y] at this; exact this.symm
  let mapD : ClosedD2 ≃ₜ ClosedD2 :=
    { toFun := fun u => ⟨φ u.1, mem_closedBall_zero_iff.mpr ((hφ_le1 u.1).mpr (mem_closedBall_zero_iff.mp u.2))⟩
      invFun := fun u => ⟨ψ u.1, mem_closedBall_zero_iff.mpr ((hψ_le1 u.1).mpr (mem_closedBall_zero_iff.mp u.2))⟩
      left_inv := fun u => Subtype.ext (hψφ u.1)
      right_inv := fun u => Subtype.ext (hφψ u.1)
      continuous_toFun := Continuous.subtype_mk (hφ_cd.continuous.comp continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk (hψ_cd.continuous.comp continuous_subtype_val) _ }
  let mapH : StandardHandle ≃ₜ StandardHandle := mapD.prodCongr (Homeomorph.refl ClosedD2)
  let T : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (φ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let T_inv : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (ψ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have heuc4_fst_cd : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) := by
    have hpi : ContDiff ℝ ∞ (fun z : Euc4 => fun i : Fin 2 => ((euc4ToEuc2Prod z).1 : Euc 2) i) := by
      rw [contDiff_pi]; intro i; fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi
  have heuc4_snd_cd : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2) := by
    have hpi : ContDiff ℝ ∞ (fun z : Euc4 => fun i : Fin 2 => ((euc4ToEuc2Prod z).2 : Euc 2) i) := by
      rw [contDiff_pi]; intro i; fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi
  have hT_cd : ContDiff ℝ ∞ T :=
    euc2ProdToEuc4CLM.contDiff.comp ((hφ_cd.comp heuc4_fst_cd).prodMk heuc4_snd_cd)
  have hTinv_cd : ContDiff ℝ ∞ T_inv :=
    euc2ProdToEuc4CLM.contDiff.comp ((hψ_cd.comp heuc4_fst_cd).prodMk heuc4_snd_cd)
  have hTinvT : ∀ z, T_inv (T z) = z := fun z => by
    dsimp only [T, T_inv]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hψφ, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hTTinv : ∀ z, T (T_inv z) = z := fun z => by
    dsimp only [T, T_inv]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hφψ, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hT_fderiv_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ T z) := fun z => by
    have hd1 := hT_cd.differentiable (by simp) z
    have hd2 := hTinv_cd.differentiable (by simp) (T z)
    have hcomp1 : (fderiv ℝ T_inv (T z)).comp (fderiv ℝ T z) = ContinuousLinearMap.id ℝ Euc4 := by
      have h1 := (hd2.hasFDerivAt.comp z hd1.hasFDerivAt).fderiv
      have h2 : T_inv ∘ T = id := funext hTinvT
      rw [h2, fderiv_id] at h1; exact h1.symm
    have hcomp2 : (fderiv ℝ T z).comp (fderiv ℝ T_inv (T z)) = ContinuousLinearMap.id ℝ Euc4 := by
      have hd1' : DifferentiableAt ℝ T (T_inv (T z)) := by rw [hTinvT]; exact hd1
      have h1 := (hd1'.hasFDerivAt.comp (T z) hd2.hasFDerivAt).fderiv
      have h2 : T ∘ T_inv = id := funext hTTinv
      rw [h2, fderiv_id, hTinvT] at h1; exact h1.symm
    refine ⟨fun a b hab => ?_, fun w => ⟨fderiv ℝ T_inv (T z) w, ?_⟩⟩
    · have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp1
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, ← hb, hab]
    · have hw := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w) hcomp2
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using hw
  have hmapH_euc4 : ∀ p : StandardHandle, handleToEuc4 (mapH p) = T (handleToEuc4 p) := fun p => by
    change euc2ProdToEuc4 (φ p.1.1, p.2.1) = T (euc2ProdToEuc4 (p.1.1, p.2.1))
    dsimp only [T]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hmapH_out : ∀ p : StandardHandle, 3 / 4 ≤ ‖(p.1 : Euc 2)‖ → mapH p = p := fun p hp => by
    apply Prod.ext
    · apply Subtype.ext; exact hφ_out p.1.1 hp
    · rfl
  let framing' : C(StandardHandle, M) := D.disc.framing.comp ⟨mapH, mapH.continuous⟩
  let extMap' : Euc4 → M := D.disc.extMap ∘ T
  have hrange_fr : Set.range framing' = Set.range D.disc.framing := by
    ext y; constructor
    · rintro ⟨p, rfl⟩; exact ⟨mapH p, rfl⟩
    · rintro ⟨p, rfl⟩; exact ⟨mapH.symm p, by change D.disc.framing (mapH (mapH.symm p)) = _; simp⟩
  let disc' : CInfFramedDisc b :=
    { framing := framing'
      agrees_boundary := fun p => by
        change D.disc.framing (mapH p.1) = b.map p
        rw [hmapH_out p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num)]
        exact D.disc.agrees_boundary p
      disjoint_K := by rw [hrange_fr]; exact D.disc.disjoint_K
      locally_injective := fun p => by
        obtain ⟨U, hU_nhds, hU_inj⟩ := D.disc.locally_injective (mapH p)
        refine ⟨mapH ⁻¹' U, mapH.continuous.continuousAt.preimage_mem_nhds hU_nhds, ?_⟩
        intro a ha b hb hEq; exact mapH.injective (hU_inj ha hb hEq)
      extMap := extMap'
      contMDiff_extMap := D.disc.contMDiff_extMap.comp hT_cd.contMDiff
      extMap_eq := fun p => by
        change D.disc.extMap (T (handleToEuc4 p)) = D.disc.framing (mapH p)
        rw [← hmapH_euc4 p, D.disc.extMap_eq] }
  have hbij' : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (disc'.extMap (handleToEuc4 p)) ∘ disc'.extMap) (handleToEuc4 p)) := fun p => by
    have hEq_pt : disc'.extMap (handleToEuc4 p) = D.disc.extMap (handleToEuc4 (mapH p)) := by
      change D.disc.extMap (T (handleToEuc4 p)) = _; rw [hmapH_euc4 p]
    have hd1 : DifferentiableAt ℝ (chartAt Euc4 (D.disc.extMap (handleToEuc4 (mapH p))) ∘ D.disc.extMap)
        (T (handleToEuc4 p)) := by
      rw [← hmapH_euc4 p]
      have hcm := (contMDiffAt_iff.mp (D.disc.contMDiff_extMap.contMDiffAt (x := handleToEuc4 (mapH p)))).2
      have hcd : ContDiffAt ℝ ∞ (chartAt Euc4 (D.disc.extMap (handleToEuc4 (mapH p))) ∘ D.disc.extMap)
          (handleToEuc4 (mapH p)) := by
        simpa [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_coe, contDiffWithinAt_univ] using hcm
      exact hcd.differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ T (handleToEuc4 p) := hT_cd.differentiable (by simp) _
    have hchain : fderiv ℝ (chartAt Euc4 (disc'.extMap (handleToEuc4 p)) ∘ disc'.extMap) (handleToEuc4 p) =
        (fderiv ℝ (chartAt Euc4 (D.disc.extMap (handleToEuc4 (mapH p))) ∘ D.disc.extMap)
          (handleToEuc4 (mapH p))).comp (fderiv ℝ T (handleToEuc4 p)) := by
      have h1 := (hd1.hasFDerivAt.comp (handleToEuc4 p) hd2.hasFDerivAt).fderiv
      rw [← hmapH_euc4 p] at h1
      change fderiv ℝ ((chartAt Euc4 (disc'.extMap (handleToEuc4 p)) ∘ D.disc.extMap) ∘ T) (handleToEuc4 p) = _
      rw [hEq_pt]; exact h1
    rw [hchain]
    exact (D.bij_fderiv (mapH p)).comp (hT_fderiv_bij (handleToEuc4 p))
  have hopen_eq : disc'.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} =
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := by
    ext y; constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨mapH p, ?_, rfl⟩
      rw [Set.mem_ofPred_eq, OpenD2, mem_ball_zero_iff]
      exact (hφ_lt1 p.1.1).mpr (mem_ball_zero_iff.mp hp)
    · rintro ⟨p, hp, rfl⟩
      refine ⟨mapH.symm p, ?_, by change D.disc.framing (mapH (mapH.symm p)) = _; simp⟩
      rw [Set.mem_ofPred_eq, OpenD2, mem_ball_zero_iff]
      exact (hψ_lt1 p.1.1).mpr (mem_ball_zero_iff.mp hp)
  let D' : SmoothCap4D b := ⟨disc', hbij', by rw [hopen_eq]; exact D.open_disj_bdy⟩
  have hcore_map : discCoreMap4D D'.disc = discCoreMap4D D.disc ∘ φ := by
    funext y
    change D.disc.extMap (T (euc2ProdToEuc4 (y, (0 : Euc 2)))) =
      D.disc.extMap (euc2ProdToEuc4 (φ y, (0 : Euc 2)))
    dsimp only [T]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hrange_core : Set.range D'.disc.core = Set.range D.disc.core := by
    ext y; constructor
    · rintro ⟨u, rfl⟩; exact ⟨mapD u, rfl⟩
    · rintro ⟨u, rfl⟩; exact ⟨mapD.symm u, by change D.disc.core (mapD (mapD.symm u)) = _; simp⟩
  have hdp_fin : D.disc.doublePoints.Finite → D'.disc.doublePoints.Finite := fun hfin => by
    refine (hfin.image (Prod.map mapD.symm mapD.symm)).subset ?_
    rintro ⟨u, v⟩ ⟨hne, hEq⟩
    refine ⟨(mapD u, mapD v), ⟨fun h => hne (mapD.injective h), hEq⟩, ?_⟩
    simp
  have hlt_half : ∀ u : ClosedD2, ‖(mapD u : Euc 2)‖ < s₀ / 2 → ‖(u : Euc 2)‖ < 1 / 2 := fun u hu => by
    have hg_half : g (1 / 2) = s₀ / 2 := by
      dsimp only [g, α, c_s]; rw [hb_one _ le_rfl]; ring
    change ‖φ u.1‖ < s₀ / 2 at hu
    have hu' : g ‖u.1‖ < g (1 / 2) := by
      rw [hg_half]; simpa [g, ← hφ_norm u.1] using hu
    exact (hg_strict.lt_iff_lt (Set.mem_Ici.mpr (norm_nonneg u.1)) (Set.mem_Ici.mpr (by norm_num))).mp hu'
  have hsign : ∀ (orient : SmoothOrientation4D M) (f₂ : Euc 2 → M) (u : ClosedD2) (v : Euc 2),
      ‖(u : Euc 2)‖ < 1 / 2 →
      manifoldTransverseSign4D orient (discCoreMap4D D'.disc) f₂ u.1 v =
        manifoldTransverseSign4D orient (discCoreMap4D D.disc) f₂ (mapD u).1 v := fun orient f₂ u v hu => by
    rw [hcore_map]
    have hev : φ =ᶠ[𝓝 u.1] fun z => s₀ • z :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu))
        fun z hz => hφ_in z (mem_ball_zero_iff.mp hz).le
    have hcd_core : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D.disc) :=
      D.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
    have hdiff : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D D.disc (φ u.1)) ∘ discCoreMap4D D.disc) (φ u.1) := by
      have hcm := (contMDiffAt_iff.mp (hcd_core.contMDiffAt (x := φ u.1))).2
      have hcd : ContDiffAt ℝ ∞ (chartAt Euc4 (discCoreMap4D D.disc (φ u.1)) ∘ discCoreMap4D D.disc) (φ u.1) := by
        simpa [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_coe, contDiffWithinAt_univ] using hcm
      exact hcd.differentiableAt (by simp)
    exact sub32_01b2_sign_scale_left orient hs₀_pos hev hdiff
  exact ⟨D', mapD, fun _ => rfl, fun u hu => hφ_in u.1 hu, hlt_half,
    fun p hp => by change D.disc.framing (mapH p) = D.disc.framing p; rw [hmapH_out p hp],
    hrange_fr, hrange_core, hdp_fin, hsign⟩

end RadialScaleAndCoreHelpers

section Stage0GlobalClean

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Compact set meets only finitely many sets of a locally finite family. -/
private lemma sub32_01b2_lf_finite_inter_compact
    {α : Type*} {f : α → Set M} (hlf : LocallyFinite f) {C : Set M} (hC : IsCompact C) :
    {a : α | (C ∩ f a).Nonempty}.Finite := by
  choose U hU_nhds hU_fin using fun x : M => hlf x
  choose V hV_sub hV_open hxV using fun x : M => _root_.mem_nhds_iff.mp (hU_nhds x)
  obtain ⟨s, hs_cov⟩ := hC.elim_finite_subcover V hV_open (fun x _ => mem_iUnion.mpr ⟨x, hxV x⟩)
  refine (s.finite_toSet.biUnion fun x _ => hU_fin x).subset ?_
  rintro a ⟨y, hyC, hya⟩
  rcases mem_iUnion₂.mp (hs_cov hyC) with ⟨x, hxs, hyV⟩
  exact mem_biUnion hxs ⟨y, hya, hV_sub x hyV⟩

/-- Output bundle of Stage-0 global top-cap cleanup (`M_B0 := W.M_B` unchanged!). -/
structure Sub32Stage0CleanCaps
    {η η_branch : ControlRadius} (η_r1 η_body : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2_r1) : Type where
  topCap0 : ∀ t : Extra05TopCapIdx S2_r1, SmoothCap4D (extra05_topCapBdry S2_r1 t)
  hSub_framing : ∀ t, Set.range (topCap0 t).disc.framing ⊆ Set.range (extra05_topCap S2_r1 t).disc.framing
  hTop0_finDP : ∀ t, (topCap0 t).disc.doublePoints.Finite
  hTop0_finCross : ∀ t₁ t₂, t₁ ≠ t₂ →
    {p : ClosedD2 × ClosedD2 | (topCap0 t₁).disc.core p.1 = (topCap0 t₂).disc.core p.2}.Finite
  hTop0_small : ∀ t, HasControlDiameter r η_r1 (Set.range (topCap0 t).disc.framing)
  hTop0_lf : LocallyFinite fun t : Extra05TopCapIdx S2_r1 => Set.range (topCap0 t).disc.framing
  hTop0_ownBranch : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) (b1 b2 : Bool)
    (i : Fin (if b1 then (S2_r1.GB k j).stage.toThickened.genus else (S2_r1.GA k j).stage.toThickened.genus)),
    Disjoint (swarmTwoRoundOpenCap (topCap0 ⟨k, j, b1, b2, i⟩))
      ((S1.T k).stage.toThickened.thickening ∪
        if b1 then (S2_r1.GB k j).bodyCarrier else (S2_r1.GA k j).bodyCarrier)
  hTop0_otherOwn : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) (b1 b2 : Bool)
    (i : Fin (if b1 then (S2_r1.GB k j).stage.toThickened.genus else (S2_r1.GA k j).stage.toThickened.genus)),
    Disjoint (Set.range (topCap0 ⟨k, j, b1, b2, i⟩).disc.core)
      (if b1 then
        (⋃ j', (S2_r1.GA k j').bodyCarrier) ∪ (⋃ j' : {j' // j' ≠ j}, (S2_r1.GB k j'.1).bodyCarrier)
      else
        (⋃ j' : {j' // j' ≠ j}, (S2_r1.GA k j'.1).bodyCarrier) ∪ (⋃ j', (S2_r1.GB k j').bodyCarrier))
  hTop0_foreignBody : ∀ (t : Extra05TopCapIdx S2_r1) (m : Qv.Q.S.κ), m ≠ t.1 →
    Disjoint (Set.range (topCap0 t).disc.core)
      ((S1.T m).stage.toThickened.thickening ∪
        (⋃ j', (S2_r1.GA m j').bodyCarrier) ∪ (⋃ j', (S2_r1.GB m j').bodyCarrier))
  hTop0_ownCollar : ∀ t : Extra05TopCapIdx S2_r1,
    Disjoint (Set.range (topCap0 t).disc.core)
      ((Qv.Q.S.outerCollar t.1).collarMap '' outerCollarClosedHalf)
  hTop0_foreignCollar : ∀ (t : Extra05TopCapIdx S2_r1) (m : Qv.Q.S.κ), m ≠ t.1 →
    Disjoint (Set.range (topCap0 t).disc.core) (Set.range (Qv.Q.S.outerCollar m).collarMap)
  hTop0_clear_neckSlab : ∀ k (t : Extra05TopCapIdx S2_r1),
    Disjoint (Set.range (topCap0 t).disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)
  hTop0_half_clear_v0Obs : ∀ t (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 →
    (topCap0 t).disc.core u ∉ v0Stage4Obs Qv
  hTop0_hit_inner : ∀ k t (u v : ClosedD2),
    (topCap0 t).disc.core u = (W.M_B k).disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2
  hTop0_hit_transv : ∀ k t (u v : ClosedD2),
    (topCap0 t).disc.core u = (W.M_B k).disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D (topCap0 t).disc) (discCoreMap4D (W.M_B k).disc) u.1 v.1
  hTop0_pair : ∀ k t,
    SwarmV5.SwarmFilledPairing r η_r1 (v0Stage4Obs Qv)
      (topCap0 t).disc.core (W.M_B k).disc.core
      {p : ClosedD2 × ClosedD2 | (topCap0 t).disc.core p.1 = (W.M_B k).disc.core p.2}
      (fun p => manifoldTransverseSign4D P.orient
        (discCoreMap4D (topCap0 t).disc) (discCoreMap4D (W.M_B k).disc) p.1.1 p.2.1)
  hNo_DP_top_on_MB : ∀ k t (u v : ClosedD2),
    (topCap0 t).disc.core u = (W.M_B k).disc.core v →
      ∀ u' : ClosedD2, (topCap0 t).disc.core u' = (topCap0 t).disc.core u → u' = u
  hNo_DP_MB_on_top : ∀ k t (u v : ClosedD2),
    (topCap0 t).disc.core u = (W.M_B k).disc.core v →
      ∀ v' : ClosedD2, (W.M_B k).disc.core v' = (W.M_B k).disc.core v → v' = v
  hNo_triple_top_MB_MB : ∀ k₁ k₂ t, k₁ ≠ k₂ → ∀ u v₁ v₂ : ClosedD2,
    (topCap0 t).disc.core u = (W.M_B k₁).disc.core v₁ →
      (topCap0 t).disc.core u ≠ (W.M_B k₂).disc.core v₂
  hNo_triple_top_top_MB : ∀ k t₁ t₂, t₁ ≠ t₂ → ∀ u₁ u₂ v : ClosedD2,
    (topCap0 t₁).disc.core u₁ = (W.M_B k).disc.core v →
      (topCap0 t₂).disc.core u₂ ≠ (W.M_B k).disc.core v
  hTop0_finWhitney_half : ∀ (t : Extra05TopCapIdx S2_r1) (l : Qv.Q.S.κ),
    {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2 ∧
      (topCap0 t).disc.core u ∈ Set.range (Qv.Q.S.whitney l).core}.Finite

/-- Helper: trivial empty `SwarmFilledPairing` whenever two caps have disjoint cores. -/
private def sub32_01b2_emptyPairing
    {η_pair : ControlRadius} {Z_obs : Set M}
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (C₁ : SmoothCap4D b₁) (C₂ : SmoothCap4D b₂)
    (hdisj : Disjoint (Set.range C₁.disc.core) (Set.range C₂.disc.core))
    (sgn : ClosedD2 × ClosedD2 → ℤ) :
    SwarmV5.SwarmFilledPairing r η_pair Z_obs C₁.disc.core C₂.disc.core
      {p : ClosedD2 × ClosedD2 | C₁.disc.core p.1 = C₂.disc.core p.2} sgn where
  finite := by
    have hE : {p : ClosedD2 × ClosedD2 | C₁.disc.core p.1 = C₂.disc.core p.2} = ∅ := by
      ext ⟨u, v⟩; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hEq; exact Set.disjoint_left.mp hdisj ⟨u, rfl⟩ ⟨v, hEq.symm⟩
    rw [hE]; exact Set.finite_empty
  inv := fun p => False.elim (Set.disjoint_left.mp hdisj ⟨p.1.1, rfl⟩ ⟨p.1.2, p.2.symm⟩)
  involutive := fun p => False.elim (Set.disjoint_left.mp hdisj ⟨p.1.1, rfl⟩ ⟨p.1.2, p.2.symm⟩)
  no_fixed := fun p => False.elim (Set.disjoint_left.mp hdisj ⟨p.1.1, rfl⟩ ⟨p.1.2, p.2.symm⟩)
  sign_abs := fun p => False.elim (Set.disjoint_left.mp hdisj ⟨p.1.1, rfl⟩ ⟨p.1.2, p.2.symm⟩)
  opposite := fun p => False.elim (Set.disjoint_left.mp hdisj ⟨p.1.1, rfl⟩ ⟨p.1.2, p.2.symm⟩)
  hit := fun p => p.2
  fill := fun p => False.elim (Set.disjoint_left.mp hdisj ⟨p.1.1, rfl⟩ ⟨p.1.2, p.2.symm⟩)

/-- Helper: every `extra05_topCap S2_r1 t` has its framing inside its branch's `bodyCarrier ∪ openCapsCarrier`. -/
private lemma sub32_01b2_origTopCap_framing_sub_branch
    {η η_branch : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (t : Extra05TopCapIdx S2_r1) :
    Set.range (extra05_topCap S2_r1 t).disc.framing ⊆
      Sum.elim (fun j => (S2_r1.GA t.1 j).bodyCarrier ∪ (S2_r1.GA t.1 j).openCapsCarrier)
        (fun j => (S2_r1.GB t.1 j).bodyCarrier ∪ (S2_r1.GB t.1 j).openCapsCarrier)
        (if t.2.2.1 then Sum.inr t.2.1 else Sum.inl t.2.1) := by
  rcases t with ⟨l, j, b1, b2, i⟩
  cases b1 <;> cases b2 <;> dsimp [extra05_topCap]
  · exact (extra05_height1_childFraming_sub (S2_r1.GA l j)).1 i
  · exact (extra05_height1_childFraming_sub (S2_r1.GA l j)).2 i
  · exact (extra05_height1_childFraming_sub (S2_r1.GB l j)).1 i
  · exact (extra05_height1_childFraming_sub (S2_r1.GB l j)).2 i

/-- Helper: `extra05_topCapBdry S2_r1 t` lies inside the branch's `bodyCarrier`. -/
private lemma sub32_01b2_topCapBdry_sub_bodyCarrier
    {η η_branch : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (t : Extra05TopCapIdx S2_r1) :
    Set.range (extra05_topCapBdry S2_r1 t).map ⊆
      Sum.elim (fun j => (S2_r1.GA t.1 j).bodyCarrier)
        (fun j => (S2_r1.GB t.1 j).bodyCarrier)
        (if t.2.2.1 then Sum.inr t.2.1 else Sum.inl t.2.1) := by
  rcases t with ⟨l, j, b1, b2, i⟩
  cases b1 <;> cases b2 <;> dsimp [extra05_topCapBdry]
  · intro _ hy; exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, hy⟩))
  · intro _ hy; exact Or.inr (Set.mem_iUnion.mpr ⟨i, hy⟩)
  · intro _ hy; exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, hy⟩))
  · intro _ hy; exact Or.inr (Set.mem_iUnion.mpr ⟨i, hy⟩)

/-- Helper: `hTop0_otherOwn` from `Set.range C.framing ⊆ Set.range (extra05_topCap S2_r1 t).framing`. -/
private lemma sub32_01b2_otherOwn_of_framing_sub
    {η η_branch : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) (b1 b2 : Bool)
    (i : Fin (if b1 then (S2_r1.GB k j).stage.toThickened.genus else (S2_r1.GA k j).stage.toThickened.genus))
    (C : SmoothCap4D (extra05_topCapBdry S2_r1 ⟨k, j, b1, b2, i⟩))
    (hSub : Set.range C.disc.framing ⊆ Set.range (extra05_topCap S2_r1 ⟨k, j, b1, b2, i⟩).disc.framing) :
    Disjoint (Set.range C.disc.core)
      (if b1 then
        (⋃ j', (S2_r1.GA k j').bodyCarrier) ∪ (⋃ j' : {j' // j' ≠ j}, (S2_r1.GB k j'.1).bodyCarrier)
      else
        (⋃ j' : {j' // j' ≠ j}, (S2_r1.GA k j'.1).bodyCarrier) ∪ (⋃ j', (S2_r1.GB k j').bodyCarrier)) := by
  let IdxB := Σ m : Qv.Q.S.κ, Fin (S1.T m).stage.toThickened.genus ⊕ Fin (S1.T m).stage.toThickened.genus
  have hsub := (C.disc.range_core_subset.trans hSub).trans
    (sub32_01b2_origTopCap_framing_sub_branch S2_r1 ⟨k, j, b1, b2, i⟩)
  have hOpen := S2_r1.openCapsAvoidAllBodies k k (if b1 then Sum.inr j else Sum.inl j)
  have hDisjB := S2_r1.branchBodiesDisjoint_global
  cases b1
  · dsimp only [Bool.false_eq_true, ↓reduceIte, Sum.elim_inl] at hsub hOpen ⊢
    refine Disjoint.mono_left hsub (Disjoint.union_left ?_ ?_)
    · refine Disjoint.union_right (Set.disjoint_iUnion_right.mpr fun j' => ?_)
        (Set.disjoint_iUnion_right.mpr fun j' => ?_)
      · exact hDisjB (show (⟨k, Sum.inl j⟩ : IdxB) ≠ ⟨k, Sum.inl j'.1⟩ from
          fun h => j'.2 (Sum.inl.inj (eq_of_heq (Sigma.mk.inj h).2)).symm)
      · exact hDisjB (show (⟨k, Sum.inl j⟩ : IdxB) ≠ ⟨k, Sum.inr j'⟩ from
          fun h => Sum.inl_ne_inr (eq_of_heq (Sigma.mk.inj h).2))
    · exact hOpen.mono_right fun x hx => by
        rcases hx with h1 | h2
        · rcases Set.mem_iUnion.mp h1 with ⟨j', hj'⟩
          exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j'.1, hj'⟩))
        · exact Or.inr h2
  · dsimp only [↓reduceIte, Sum.elim_inr] at hsub hOpen ⊢
    refine Disjoint.mono_left hsub (Disjoint.union_left ?_ ?_)
    · refine Disjoint.union_right (Set.disjoint_iUnion_right.mpr fun j' => ?_)
        (Set.disjoint_iUnion_right.mpr fun j' => ?_)
      · exact hDisjB (show (⟨k, Sum.inr j⟩ : IdxB) ≠ ⟨k, Sum.inl j'⟩ from
          fun h => Sum.inr_ne_inl (eq_of_heq (Sigma.mk.inj h).2))
      · exact hDisjB (show (⟨k, Sum.inr j⟩ : IdxB) ≠ ⟨k, Sum.inr j'.1⟩ from
          fun h => j'.2 (Sum.inr.inj (eq_of_heq (Sigma.mk.inj h).2)).symm)
    · exact hOpen.mono_right fun x hx => by
        rcases hx with h1 | h2
        · exact Or.inl (Or.inr h1)
        · rcases Set.mem_iUnion.mp h2 with ⟨j', hj'⟩
          exact Or.inr (Set.mem_iUnion.mpr ⟨j'.1, hj'⟩)

/-- Helper: `hTop0_foreignBody` from `Set.range C.framing ⊆ Set.range (extra05_topCap S2_r1 t).framing`. -/
private lemma sub32_01b2_foreignBody_of_framing_sub
    {η η_branch : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (t : Extra05TopCapIdx S2_r1) (m : Qv.Q.S.κ) (hm : m ≠ t.1)
    (C : SmoothCap4D (extra05_topCapBdry S2_r1 t))
    (hSub : Set.range C.disc.framing ⊆ Set.range (extra05_topCap S2_r1 t).disc.framing) :
    Disjoint (Set.range C.disc.core)
      ((S1.T m).stage.toThickened.thickening ∪
        (⋃ j', (S2_r1.GA m j').bodyCarrier) ∪ (⋃ j', (S2_r1.GB m j').bodyCarrier)) := by
  let IdxB := Σ a : Qv.Q.S.κ, Fin (S1.T a).stage.toThickened.genus ⊕ Fin (S1.T a).stage.toThickened.genus
  have hsub := (C.disc.range_core_subset.trans hSub).trans
    (sub32_01b2_origTopCap_framing_sub_branch S2_r1 t)
  have hOpen := S2_r1.openCapsAvoidAllBodies t.1 m (if t.2.2.1 then Sum.inr t.2.1 else Sum.inl t.2.1)
  have hBF := S2_r1.branchBodyDisjointForeignStage1 t.1 m hm.symm (if t.2.2.1 then Sum.inr t.2.1 else Sum.inl t.2.1)
  have hDisjB := S2_r1.branchBodiesDisjoint_global
  rcases t with ⟨l, j, b1, b2, i⟩
  cases b1
  · dsimp only [Bool.false_eq_true, ↓reduceIte, Sum.elim_inl] at hsub hOpen hBF hm ⊢
    refine Disjoint.mono_left hsub (Disjoint.union_left ?_ hOpen)
    refine (hBF.union_right (Set.disjoint_iUnion_right.mpr fun j' =>
      hDisjB (show (⟨l, Sum.inl j⟩ : IdxB) ≠ ⟨m, Sum.inl j'⟩ from
        fun h => hm (congrArg Sigma.fst h).symm))).union_right
      (Set.disjoint_iUnion_right.mpr fun j' =>
        hDisjB (show (⟨l, Sum.inl j⟩ : IdxB) ≠ ⟨m, Sum.inr j'⟩ from
          fun h => hm (congrArg Sigma.fst h).symm))
  · dsimp only [↓reduceIte, Sum.elim_inr] at hsub hOpen hBF hm ⊢
    refine Disjoint.mono_left hsub (Disjoint.union_left ?_ hOpen)
    refine (hBF.union_right (Set.disjoint_iUnion_right.mpr fun j' =>
      hDisjB (show (⟨l, Sum.inr j⟩ : IdxB) ≠ ⟨m, Sum.inl j'⟩ from
        fun h => hm (congrArg Sigma.fst h).symm))).union_right
      (Set.disjoint_iUnion_right.mpr fun j' =>
        hDisjB (show (⟨l, Sum.inr j⟩ : IdxB) ≠ ⟨m, Sum.inr j'⟩ from
          fun h => hm (congrArg Sigma.fst h).symm))

set_option maxHeartbeats 1600000 in
/-- **Stage-0 Global Top-Cap Cleanup (`sub32_stage0_clean_topCap_family`)**:
Given any `W : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2_r1`, produces a globally cleaned
family `Sub32Stage0CleanCaps` (`M_B0 := W.M_B` untouched!) satisfying every Obstruction-11A
finiteness, disjointness, obstacle clearance, and zero-radius-loss `SwarmFilledPairing` invariant! -/
theorem sub32_stage0_clean_topCap_family
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2_r1) :
    Nonempty (Sub32Stage0CleanCaps η_r1 η_body Qv hLift S1 S2_r1 W) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hAtt_cpt : CompactSpace attachingRegion := by
    have hcl : IsClosed {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1} :=
      isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  -- 1. Extract local finiteness packages & countable enumeration of `Extra05TopCapIdx S2_r1`.
  obtain ⟨hMB_lf, hBody_lf, hTop_orig_lf⟩ :=
    sub32_lf_families Qv hLift S1 S2_r1 W.M_B W.validMB.hSmall (extra05_topCap S2_r1) W.hTop_small
  have hTop_cnt : Countable (Extra05TopCapIdx S2_r1) :=
    swarmW09B_countable_of_locallyFinite_nonempty hTop_orig_lf fun t =>
      ⟨(extra05_topCap S2_r1 t).disc.core ⟨0, mem_closedBall_self zero_le_one⟩,
        (extra05_topCap S2_r1 t).disc.range_core_subset ⟨_, rfl⟩⟩
  let e : Extra05TopCapIdx S2_r1 ↪ ℕ :=
    ⟨(Countable.exists_injective_nat _).choose, (Countable.exists_injective_nat _).choose_spec⟩
  have he_inj : Function.Injective e := e.injective
  -- 2. Closed boundary-avoidance set `BdyAvoid := ⋃ m, b_A m ∪ b_B m` and `v0Stage4Obs Qv`.
  let BdyAvoid : Set M :=
    ⋃ m : Qv.Q.S.κ,
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map
  have hBdyAvoid_cl : IsClosed BdyAvoid := by
    refine (Qv.Q.transverse_lf.subset fun m => Set.union_subset
      (((Qv.Q.transverseSurface m).body.basisA_subset _).trans (Set.subset_union_left.trans Set.subset_union_left))
      (((Qv.Q.transverseSurface m).body.basisB_subset _).trans (Set.subset_union_left.trans Set.subset_union_left))).isClosed_iUnion
        fun m => ?_
    exact (isCompact_range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).isEmbedding.continuous).isClosed.union
      (isCompact_range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).isEmbedding.continuous).isClosed
  have hv0Obs_cl : IsClosed (v0Stage4Obs Qv) := v0Stage4Obs_isClosed Qv hLift
  -- 3. Pre-thin each top cap `t` so its 4D framing avoids `L_bdy t := ⋃ t' ≠ t, b_{t'}`.
  let L_bdy (t : Extra05TopCapIdx S2_r1) : Set M :=
    ⋃ t' : {t' : Extra05TopCapIdx S2_r1 // t' ≠ t}, Set.range (extra05_topCapBdry S2_r1 t'.1).map
  have hLbdy_cl : ∀ t, IsClosed (L_bdy t) := fun t => by
    have hlf_bdy : LocallyFinite fun t' : {t' : Extra05TopCapIdx S2_r1 // t' ≠ t} =>
        Set.range (extra05_topCapBdry S2_r1 t'.1).map :=
      (hTop_orig_lf.comp_injective Subtype.val_injective).subset fun t' _ hy => by
        rcases hy with ⟨p, rfl⟩
        exact ⟨p.1, (extra05_topCap S2_r1 t'.1).disc.agrees_boundary p⟩
    exact hlf_bdy.isClosed_iUnion fun t' =>
      (isCompact_range (extra05_topCapBdry S2_r1 t'.1).isEmbedding.continuous).isClosed
  have hThin_ex : ∀ t : Extra05TopCapIdx S2_r1,
      ∃ D_t : SmoothCap4D (extra05_topCapBdry S2_r1 t),
        D_t.disc.core = (extra05_topCap S2_r1 t).disc.core ∧
        Set.range D_t.disc.framing ⊆ Set.range (extra05_topCap S2_r1 t).disc.framing ∧
        Disjoint (Set.range D_t.disc.framing) (L_bdy t) := fun t => by
    refine sub32_thin_cap_avoid_closed (extra05_topCap S2_r1 t) (hLbdy_cl t) ?_ ?_
    · rw [Set.disjoint_iUnion_right]; intro t'
      exact sub32_topCap_orig_disj_other_bdry S2_r1 t'.2.symm
    · rw [Set.disjoint_iUnion_right]; intro t'
      exact sub32_topCapBdry_pairwise_disjoint S2_r1 t'.2.symm
  choose D_thin hDthin_core hDthin_sub hDthin_disjL using hThin_ex
  have hDthin_lf : LocallyFinite fun t => Set.range (D_thin t).disc.framing :=
    hTop_orig_lf.subset hDthin_sub
  -- 4. Compute per-cap `r_hit t ∈ (0, 1/2)` strictly bounding all `(D_thin t) ∩ (W.M_B k)` hits.
  have hr_hit_ex : ∀ t : Extra05TopCapIdx S2_r1,
      ∃ r_h : ℝ, 0 < r_h ∧ r_h < 1 / 2 ∧
        ∀ k (u v : ClosedD2), (D_thin t).disc.core u = (W.M_B k).disc.core v → ‖(u : Euc 2)‖ < r_h := fun t => by
    let S_k : Set Qv.Q.S.κ :=
      {k : Qv.Q.S.κ | (Set.range (D_thin t).disc.framing ∩ Set.range (W.M_B k).disc.framing).Nonempty}
    have hSk_fin : S_k.Finite :=
      sub32_01b2_lf_finite_inter_compact hMB_lf (isCompact_range (D_thin t).disc.framing.continuous)
    let U_hits : Set ClosedD2 :=
      ⋃ k ∈ S_k, Prod.fst '' {p : ClosedD2 × ClosedD2 | (extra05_topCap S2_r1 t).disc.core p.1 = (W.M_B k).disc.core p.2}
    have hUhits_fin : U_hits.Finite := hSk_fin.biUnion fun k _ => by
      obtain ⟨pair, _⟩ := W.hTop_pair k t
      exact pair.finite.image Prod.fst
    by_cases hne : hUhits_fin.toFinset.Nonempty
    · let m_max : ℝ := hUhits_fin.toFinset.sup' hne (fun u : ClosedD2 => ‖(u : Euc 2)‖)
      have hm_lt : m_max < 1 / 2 := by
        rw [Finset.sup'_lt_iff]
        intro u hu
        rcases mem_iUnion₂.mp (hUhits_fin.mem_toFinset.mp hu) with ⟨k, _, ⟨⟨u', v⟩, hEq, rfl⟩⟩
        exact (W.hTop_hit_inner k t u' v hEq).1
      let r_h : ℝ := max (1 / 4 : ℝ) ((m_max + 1 / 2) / 2)
      refine ⟨r_h, lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith), ?_⟩
      intro k u v hEq
      have hEq_orig : (extra05_topCap S2_r1 t).disc.core u = (W.M_B k).disc.core v := by
        rwa [← hDthin_core t]
      have hkS : k ∈ S_k :=
        ⟨(D_thin t).disc.core u, (D_thin t).disc.range_core_subset ⟨u, rfl⟩,
          (W.M_B k).disc.range_core_subset ⟨v, hEq.symm⟩⟩
      have hu_fs : u ∈ hUhits_fin.toFinset :=
        hUhits_fin.mem_toFinset.mpr (mem_biUnion hkS ⟨(u, v), hEq_orig, rfl⟩)
      have hle : ‖(u : Euc 2)‖ ≤ m_max := Finset.le_sup' (fun a : ClosedD2 => ‖(a : Euc 2)‖) hu_fs
      have hlt : m_max < r_h := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      exact lt_of_le_of_lt hle hlt
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1 / 4, by norm_num, by norm_num, fun k u v hEq => ?_⟩
      have hEq_orig : (extra05_topCap S2_r1 t).disc.core u = (W.M_B k).disc.core v := by
        rwa [← hDthin_core t]
      have hkS : k ∈ S_k :=
        ⟨(D_thin t).disc.core u, (D_thin t).disc.range_core_subset ⟨u, rfl⟩,
          (W.M_B k).disc.range_core_subset ⟨v, hEq.symm⟩⟩
      have hu_fs : u ∈ hUhits_fin.toFinset :=
        hUhits_fin.mem_toFinset.mpr (mem_biUnion hkS ⟨(u, v), hEq_orig, rfl⟩)
      rw [hne] at hu_fs; exact False.elim (Finset.notMem_empty u hu_fs)
  choose r_hit hrhit_pos hrhit_lt hrhit_bound using hr_hit_ex
  -- Transfer `W.hTop_pair` and `W.hTop_hit_transv` to `D_thin t`.
  have hDthin_pair : ∀ k t,
      SwarmV5.SwarmFilledPairing r η_r1 (v0Stage4Obs Qv)
        (D_thin t).disc.core (W.M_B k).disc.core
        {p : ClosedD2 × ClosedD2 | (D_thin t).disc.core p.1 = (W.M_B k).disc.core p.2}
        (fun p => manifoldTransverseSign4D P.orient
          (discCoreMap4D (D_thin t).disc) (discCoreMap4D (W.M_B k).disc) p.1.1 p.2.1) := fun k t => by
    let pair := (W.hTop_pair k t).choose
    have hS_eq : {p : ClosedD2 × ClosedD2 | (D_thin t).disc.core p.1 = (W.M_B k).disc.core p.2} =
        {p : ClosedD2 × ClosedD2 | (extra05_topCap S2_r1 t).disc.core p.1 = (W.M_B k).disc.core p.2} := by
      simp only [hDthin_core t]
    let toOrig : {p : ClosedD2 × ClosedD2 | (D_thin t).disc.core p.1 = (W.M_B k).disc.core p.2} ≃
        {p : ClosedD2 × ClosedD2 | (extra05_topCap S2_r1 t).disc.core p.1 = (W.M_B k).disc.core p.2} :=
      { toFun := fun p => ⟨p.1, by rw [← hS_eq]; exact p.2⟩
        invFun := fun p => ⟨p.1, by rw [hS_eq]; exact p.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsgn_eq : ∀ p : {p : ClosedD2 × ClosedD2 | (D_thin t).disc.core p.1 = (W.M_B k).disc.core p.2},
        manifoldTransverseSign4D P.orient (discCoreMap4D (D_thin t).disc) (discCoreMap4D (W.M_B k).disc) p.1.1.1 p.1.2.1 =
          manifoldTransverseSign4D P.orient (discCoreMap4D (extra05_topCap S2_r1 t).disc)
            (discCoreMap4D (W.M_B k).disc) p.1.1.1 p.1.2.1 := fun p =>
      sub32_discCoreMap4D_sign_eq_of_core_eq P.orient (hDthin_core t)
        (((hrhit_bound t k p.1.1 p.1.2 p.2).trans (hrhit_lt t)).trans (by norm_num))
    refine
      { finite := by rw [hS_eq]; exact pair.finite
        inv := fun p => toOrig.symm (pair.inv (toOrig p))
        involutive := fun p => by dsimp only; rw [toOrig.apply_symm_apply, pair.involutive, toOrig.symm_apply_apply]
        no_fixed := fun p h => pair.no_fixed (toOrig p) (toOrig.symm.injective (by simpa using h))
        sign_abs := fun p => by rw [hsgn_eq p]; exact pair.sign_abs (toOrig p)
        opposite := fun p => by
          have h1 := hsgn_eq (toOrig.symm (pair.inv (toOrig p)))
          have h2 := hsgn_eq p
          change manifoldTransverseSign4D P.orient (discCoreMap4D (D_thin t).disc) (discCoreMap4D (W.M_B k).disc)
              (toOrig.symm (pair.inv (toOrig p))).1.1.1 (toOrig.symm (pair.inv (toOrig p))).1.2.1 = _
          rw [h1, h2]; exact pair.opposite (toOrig p)
        hit := fun p => p.2
        fill := fun p => by
          obtain ⟨D_f, hDf_bdy, hDf_disj, hDf_sm⟩ := pair.fill (toOrig p)
          refine ⟨D_f, fun z => ?_, hDf_disj, hDf_sm⟩
          rw [hDf_bdy z]
          simp only [whitneySegLoop, ContinuousMap.coe_mk, hDthin_core t]; rfl }
  -- 5. Recursive state invariant `Stage0State n` cleaning caps `t` with `e t < n`.
  let Stage0Inv (n : ℕ) (caps : ∀ t : Extra05TopCapIdx S2_r1, SmoothCap4D (extra05_topCapBdry S2_r1 t)) : Prop :=
    (∀ t, e t ≥ n → caps t = D_thin t) ∧
    (∀ t, Set.range (caps t).disc.framing ⊆ Set.range (D_thin t).disc.framing) ∧
    (∀ t, e t < n → (caps t).disc.doublePoints.Finite) ∧
    (∀ t, e t < n → ∀ u : ClosedD2, ‖(u : Euc 2)‖ < 1 → (caps t).disc.core u ∉ sub32TopCapObs Qv hLift S1 S2_r1 t) ∧
    (∀ t, e t < n → ∀ u : ClosedD2, ‖(u : Euc 2)‖ ≤ r_hit t → (caps t).disc.core u ∉ BdyAvoid) ∧
    (∀ t, e t < n → ∀ k (u v : ClosedD2), (caps t).disc.core u = (W.M_B k).disc.core v →
      ‖(u : Euc 2)‖ < r_hit t ∧ ‖(v : Euc 2)‖ < 1 / 2 ∧
      IsManifoldTransverseAt 4 (discCoreMap4D (caps t).disc) (discCoreMap4D (W.M_B k).disc) u.1 v.1) ∧
    (∀ t, e t < n → ∀ k, Nonempty (SwarmV5.SwarmFilledPairing r η_r1 (v0Stage4Obs Qv)
      (caps t).disc.core (W.M_B k).disc.core
      {p : ClosedD2 × ClosedD2 | (caps t).disc.core p.1 = (W.M_B k).disc.core p.2}
      (fun p => manifoldTransverseSign4D P.orient
        (discCoreMap4D (caps t).disc) (discCoreMap4D (W.M_B k).disc) p.1.1 p.2.1))) ∧
    (∀ t, e t < n → ∀ k (u v : ClosedD2), (caps t).disc.core u = (W.M_B k).disc.core v →
      ∀ u' : ClosedD2, (caps t).disc.core u' = (caps t).disc.core u → u' = u) ∧
    (∀ t, e t < n → ∀ k (u v : ClosedD2), (caps t).disc.core u = (W.M_B k).disc.core v →
      ∀ v' : ClosedD2, (W.M_B k).disc.core v' = (W.M_B k).disc.core v → v' = v) ∧
    (∀ t, e t < n → ∀ k₁ k₂, k₁ ≠ k₂ → ∀ u v₁ v₂ : ClosedD2,
      (caps t).disc.core u = (W.M_B k₁).disc.core v₁ → (caps t).disc.core u ≠ (W.M_B k₂).disc.core v₂) ∧
    (∀ t₁ t₂, e t₁ < n → e t₂ < n → t₁ ≠ t₂ →
      {p : ClosedD2 × ClosedD2 | (caps t₁).disc.core p.1 = (caps t₂).disc.core p.2}.Finite) ∧
    (∀ t₁ t₂, e t₁ < n → e t₂ < n → t₁ ≠ t₂ → ∀ k (u₁ u₂ v : ClosedD2),
      (caps t₁).disc.core u₁ = (W.M_B k).disc.core v → (caps t₂).disc.core u₂ ≠ (W.M_B k).disc.core v) ∧
    (∀ t, e t < n → ∀ l : Qv.Q.S.κ,
      {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ r_hit t ∧
        (caps t).disc.core u ∈ (Qv.Q.S.whitney l).core '' {v : ClosedD2 | ‖v.1‖ ≤ 1 / 2}}.Finite)
  have hStep : ∀ (n : ℕ) (caps : ∀ t, SmoothCap4D (extra05_topCapBdry S2_r1 t)),
      Stage0Inv n caps →
      ∃ caps' : ∀ t, SmoothCap4D (extra05_topCapBdry S2_r1 t),
        Stage0Inv (n + 1) caps' ∧ ∀ t, e t < n → caps' t = caps t := by
    intro n caps hInv
    rcases hInv with ⟨hUnt, hSub, hDP, hObs, hBdy, hMBin, hMBpair, hNoDPt, hNoDPm, hNoTmm, hFinCr, hNoTttm, hFinW⟩
    by_cases hex : ∃ t : Extra05TopCapIdx S2_r1, e t = n
    · obtain ⟨t₀, ht₀⟩ := hex
      have hcap_t₀ : caps t₀ = D_thin t₀ := hUnt t₀ (by omega)
      -- Finite sets of intersecting previous caps `S_prev` and intersecting `W.M_B` caps `S_MB`.
      let S_prev : Set (Extra05TopCapIdx S2_r1) :=
        {t : Extra05TopCapIdx S2_r1 | e t < n ∧
          (Set.range (D_thin t₀).disc.framing ∩ Set.range (D_thin t).disc.framing).Nonempty}
      have hSprev_fin : S_prev.Finite :=
        (sub32_01b2_lf_finite_inter_compact hDthin_lf
          (isCompact_range (D_thin t₀).disc.framing.continuous)).subset fun t ht => ht.2
      let mP := Nat.card S_prev
      let eP : Fin mP ≃ S_prev := hSprev_fin.equivFin.symm
      let tOf : Fin mP → Extra05TopCapIdx S2_r1 := fun j => (eP j).1
      have htOf_lt : ∀ j : Fin mP, e (tOf j) < n := fun j => (eP j).2.1
      have htOf_ne : ∀ j : Fin mP, tOf j ≠ t₀ := fun j h => by
        have := htOf_lt j; rw [h, ht₀] at this; omega
      let S_MB : Set Qv.Q.S.κ :=
        {k : Qv.Q.S.κ | (Set.range (D_thin t₀).disc.framing ∩ Set.range (W.M_B k).disc.framing).Nonempty}
      have hSMB_fin : S_MB.Finite :=
        sub32_01b2_lf_finite_inter_compact hMB_lf (isCompact_range (D_thin t₀).disc.framing.continuous)
      let mB := Nat.card S_MB
      let eB : Fin mB ≃ S_MB := hSMB_fin.equivFin.symm
      let kOf : Fin mB → Qv.Q.S.κ := fun j => (eB j).1
      let S_whit : Set Qv.Q.S.κ :=
        {l : Qv.Q.S.κ | (Set.range (D_thin t₀).disc.framing ∩ Set.range (Qv.Q.S.whitney l).core).Nonempty}
      have hSwhit_fin : S_whit.Finite :=
        sub32_01b2_lf_finite_inter_compact (Qv.Q.S.whitney_lf.subset fun l => (Qv.Q.S.whitney l).range_core_subset)
          (isCompact_range (D_thin t₀).disc.framing.continuous)
      let mW := Nat.card S_whit
      let eW : Fin mW ≃ S_whit := hSwhit_fin.equivFin.symm
      let lOf : Fin mW → Qv.Q.S.κ := fun l => (eW l).1
      -- Build finite `Z_avoid` covering all DPs and crossings of `E_MB` and `E_prev`.
      let Z_MB_dp : Set M := ⋃ j : Fin mB,
        (W.M_B (kOf j)).disc.core '' (Prod.fst '' (W.M_B (kOf j)).disc.doublePoints)
      let Z_MB_cr : Set M := ⋃ j₁ : Fin mB, ⋃ j₂ : {j₂ : Fin mB // j₂ ≠ j₁},
        (W.M_B (kOf j₁)).disc.core ''
          (Prod.fst '' {p : ClosedD2 × ClosedD2 | (W.M_B (kOf j₁)).disc.core p.1 = (W.M_B (kOf j₂.1)).disc.core p.2})
      let Z_pr_dp : Set M := ⋃ j : Fin mP,
        (caps (tOf j)).disc.core '' (Prod.fst '' (caps (tOf j)).disc.doublePoints)
      let Z_pr_cr : Set M := ⋃ j₁ : Fin mP, ⋃ j₂ : {j₂ : Fin mP // j₂ ≠ j₁},
        (caps (tOf j₁)).disc.core ''
          (Prod.fst '' {p : ClosedD2 × ClosedD2 | (caps (tOf j₁)).disc.core p.1 = (caps (tOf j₂.1)).disc.core p.2})
      let Z_pr_MB : Set M := ⋃ jP : Fin mP, ⋃ jB : Fin mB,
        (caps (tOf jP)).disc.core ''
          (Prod.fst '' {p : ClosedD2 × ClosedD2 | (caps (tOf jP)).disc.core p.1 = (W.M_B (kOf jB)).disc.core p.2})
      let Z_avoid : Set M := Z_MB_dp ∪ Z_MB_cr ∪ Z_pr_dp ∪ Z_pr_cr ∪ Z_pr_MB
      have hZav_fin : Z_avoid.Finite := by
        refine ((((Set.finite_iUnion fun j : Fin mB =>
            ((W.hMB_finDP (kOf j)).image Prod.fst).image _).union
          (Set.finite_iUnion fun j₁ : Fin mB => Set.finite_iUnion fun j₂ : {j₂ : Fin mB // j₂ ≠ j₁} =>
            ((W.hMB_finCross (kOf j₁) (kOf j₂.1) (fun h => j₂.2 (eB.injective (Subtype.ext h.symm)))).image Prod.fst).image _)).union
          (Set.finite_iUnion fun j : Fin mP =>
            ((hDP (tOf j) (htOf_lt j)).image Prod.fst).image _)).union
          (Set.finite_iUnion fun j₁ : Fin mP => Set.finite_iUnion fun j₂ : {j₂ : Fin mP // j₂ ≠ j₁} =>
            ((hFinCr (tOf j₁) (tOf j₂.1) (htOf_lt j₁) (htOf_lt j₂.1)
              (fun h => j₂.2 (eP.injective (Subtype.ext h.symm)))).image Prod.fst).image _)).union
          (Set.finite_iUnion fun jP : Fin mP => Set.finite_iUnion fun jB : Fin mB =>
            ((Classical.choice (hMBpair (tOf jP) (htOf_lt jP) (kOf jB))).finite.image Prod.fst).image _)
      -- Verify `Z_avoid` and `⋃ j, range (caps (tOf j)).core` are disjoint from `range (b_{t₀}).map`,
      -- so we can pick a dynamic `R_step ∈ (3/4, 1)` bounding self-DPs, prev-hits, AND `Z_avoid`!
      have hb0_disj_MB : ∀ k, Disjoint (Set.range (extra05_topCapBdry S2_r1 t₀).map) (Set.range (W.M_B k).disc.core) := fun k => by
        have hsubB := sub32_01b2_topCapBdry_sub_bodyCarrier S2_r1 t₀
        have hcl := W.hS2Body_clear_exact k t₀.1 t₀.2.1
        cases hb1 : t₀.2.2.1 <;> simp only [hb1, Bool.false_eq_true, ↓reduceIte, Sum.elim_inl, Sum.elim_inr] at hsubB
        · exact hcl.1.mono hsubB (fun _ hy => Or.inr hy)
        · exact hcl.2.mono hsubB (fun _ hy => Or.inr hy)
      have hb0_disj_prev : ∀ j : Fin mP,
          Disjoint (Set.range (extra05_topCapBdry S2_r1 t₀).map) (Set.range (caps (tOf j)).disc.core) := fun j => by
        have h1 : Set.range (caps (tOf j)).disc.core ⊆ Set.range (D_thin (tOf j)).disc.framing :=
          (caps (tOf j)).disc.range_core_subset.trans (hSub (tOf j))
        have h2 : Set.range (extra05_topCapBdry S2_r1 t₀).map ⊆ L_bdy (tOf j) :=
          Set.subset_iUnion_of_subset ⟨t₀, (htOf_ne j).symm⟩ Subset.rfl
        exact (hDthin_disjL (tOf j)).symm.mono h2 h1
      have hZav_disj_b0 : Disjoint (Set.range (extra05_topCapBdry S2_r1 t₀).map) Z_avoid := by
        refine ((((Set.disjoint_iUnion_right.mpr fun j =>
            (hb0_disj_MB (kOf j)).mono_right (Set.image_subset_range _ _)).union_right
          (Set.disjoint_iUnion_right.mpr fun j₁ => Set.disjoint_iUnion_right.mpr fun _ =>
            (hb0_disj_MB (kOf j₁)).mono_right (Set.image_subset_range _ _))).union_right
          (Set.disjoint_iUnion_right.mpr fun j =>
            (hb0_disj_prev j).mono_right (Set.image_subset_range _ _))).union_right
          (Set.disjoint_iUnion_right.mpr fun j₁ => Set.disjoint_iUnion_right.mpr fun _ =>
            (hb0_disj_prev j₁).mono_right (Set.image_subset_range _ _))).union_right
          (Set.disjoint_iUnion_right.mpr fun jP => Set.disjoint_iUnion_right.mpr fun _ =>
            (hb0_disj_prev jP).mono_right (Set.image_subset_range _ _))
      obtain ⟨r_self, hrself_gt, hrself_lt, hrself_bd⟩ := sub32_cap_self_dp_outer_radius (D_thin t₀)
      let K_hit : Set M := Z_avoid ∪ ⋃ j : Fin mP, Set.range (caps (tOf j)).disc.core
      have hKhit_cl : IsClosed K_hit :=
        hZav_fin.isClosed.union (isClosed_iUnion_of_finite fun j =>
          (isCompact_range (caps (tOf j)).disc.core.continuous).isClosed)
      let PreK : Set ClosedD2 := (D_thin t₀).disc.core ⁻¹' K_hit
      have hPreK_cpt : IsCompact PreK := (hKhit_cl.preimage (D_thin t₀).disc.core.continuous).isCompact
      have hPreK_lt1 : ∀ u ∈ PreK, ‖(u : Euc 2)‖ < 1 := fun u hu => by
        by_contra hge; push Not at hge
        have hu1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) hge
        let pu : attachingRegion := ⟨(u, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
        have hmem_b0 : (D_thin t₀).disc.core u ∈ Set.range (extra05_topCapBdry S2_r1 t₀).map :=
          ⟨pu, ((D_thin t₀).disc.agrees_boundary pu).symm⟩
        rcases hu with hZ | hP
        · exact Set.disjoint_left.mp hZav_disj_b0 hmem_b0 hZ
        · rcases Set.mem_iUnion.mp hP with ⟨j, hj⟩
          exact Set.disjoint_left.mp (hb0_disj_prev j) hmem_b0 hj
      obtain ⟨R_step, hRstep_gt, hRstep_lt1, hRstep_self, hRstep_preK⟩ :
          ∃ R_step : ℝ, 3 / 4 < R_step ∧ R_step < 1 ∧ r_self ≤ R_step ∧
            ∀ u ∈ PreK, ‖(u : Euc 2)‖ < R_step := by
        by_cases hneK : PreK.Nonempty
        · let fN : ClosedD2 → ℝ := fun u => ‖(u : Euc 2)‖
          obtain ⟨umax, humax_mem, humax⟩ := hPreK_cpt.exists_isMaxOn hneK continuous_subtype_val.norm.continuousOn
          have hm1 : ‖(umax : Euc 2)‖ < 1 := hPreK_lt1 umax humax_mem
          let R_step : ℝ := max r_self ((‖(umax : Euc 2)‖ + 1) / 2)
          refine ⟨R_step, lt_of_lt_of_le hrself_gt (le_max_left _ _),
            max_lt hrself_lt (by linarith), le_max_left _ _, fun u hu => ?_⟩
          have h1 : fN u ≤ fN umax := humax hu
          dsimp only [fN] at h1
          exact lt_of_le_of_lt h1 (lt_of_lt_of_le (by linarith) (le_max_right _ _))
        · refine ⟨r_self, hrself_gt, hrself_lt, le_rfl, fun u hu => False.elim (hneK ⟨u, hu⟩)⟩
      -- Call `sub32_single_topCap_clean_step` on `D_thin t₀`!
      have hD_bdy_prev : ∀ j : Fin mP,
          Disjoint (Set.range (D_thin t₀).disc.framing) (Set.range (extra05_topCapBdry S2_r1 (tOf j)).map) := fun j =>
        (hDthin_disjL t₀).mono_right (Set.subset_iUnion_of_subset ⟨tOf j, htOf_ne j⟩ Subset.rfl)
      have hD_prev_cent : ∀ (j : Fin mP) (x y : ClosedD2),
          (D_thin t₀).disc.core x = (caps (tOf j)).disc.core y → ‖(x : Euc 2)‖ < R_step ∧ ‖(y : Euc 2)‖ < 1 := by
        intro j x y hEq
        refine ⟨hRstep_preK x (Or.inr (Set.mem_iUnion.mpr ⟨j, y, hEq.symm⟩)), ?_⟩
        by_contra hge; push Not at hge
        have hy1 : ‖(y : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp y.2) hge
        let py : attachingRegion := ⟨(y, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), mem_sphere_zero_iff_norm.mpr hy1⟩
        exact Set.disjoint_left.mp (hD_bdy_prev j)
          ((D_thin t₀).disc.range_core_subset ⟨x, rfl⟩)
          ⟨py, ((caps (tOf j)).disc.agrees_boundary py).symm.trans hEq.symm⟩
      have hD_hit_in : ∀ (j : Fin mB) (u v : ClosedD2),
          (D_thin t₀).disc.core u = (W.M_B (kOf j)).disc.core v → ‖(u : Euc 2)‖ < r_hit t₀ ∧ ‖(v : Euc 2)‖ < 1 / 2 :=
        fun j u v hEq =>
          ⟨hrhit_bound t₀ (kOf j) u v hEq, (W.hTop_hit_inner (kOf j) t₀ u v (by rwa [← hDthin_core t₀])).2⟩
      have hD_hit_tr : ∀ (j : Fin mB) (u v : ClosedD2),
          (D_thin t₀).disc.core u = (W.M_B (kOf j)).disc.core v →
          IsManifoldTransverseAt 4 (discCoreMap4D (D_thin t₀).disc) (discCoreMap4D (W.M_B (kOf j)).disc) u.1 v.1 := by
        intro j u v hEq
        have hEq_orig : (extra05_topCap S2_r1 t₀).disc.core u = (W.M_B (kOf j)).disc.core v := by
          rwa [← hDthin_core t₀]
        have hu1 : ‖(u : Euc 2)‖ < 1 := (hrhit_bound t₀ (kOf j) u v hEq).trans ((hrhit_lt t₀).trans (by norm_num))
        have hsgn := sub32_discCoreMap4D_sign_eq_of_core_eq P.orient (hDthin_core t₀) (D₂ := (W.M_B (kOf j)).disc) (v := v) hu1
        have hne0 : manifoldTransverseSign4D P.orient (discCoreMap4D (D_thin t₀).disc)
            (discCoreMap4D (W.M_B (kOf j)).disc) u.1 v.1 ≠ 0 := by
          rw [hsgn]
          have hE : discCoreMap4D (extra05_topCap S2_r1 t₀).disc u.1 = discCoreMap4D (W.M_B (kOf j)).disc v.1 := by
            rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq_orig
          exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hE).mpr
            (W.hTop_hit_transv (kOf j) t₀ u v hEq_orig)
        have hE' : discCoreMap4D (D_thin t₀).disc u.1 = discCoreMap4D (W.M_B (kOf j)).disc v.1 := by
          rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq
        exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hE').mp hne0
      have hCl_av : ∀ x : ClosedD2, ‖(x : Euc 2)‖ < R_step →
          (D_thin t₀).disc.core x ∉ sub32TopCapObs Qv hLift S1 S2_r1 t₀ := fun x hx => by
        rw [hDthin_core t₀]
        exact sub32TopCapObs_orig_avoid W t₀ x (hx.trans hRstep_lt1)
      have hBdy_av : ∀ x : ClosedD2, ‖(x : Euc 2)‖ ≤ r_hit t₀ → (D_thin t₀).disc.core x ∉ BdyAvoid := fun x hx hmem => by
        rw [hDthin_core t₀] at hmem
        rcases Set.mem_iUnion.mp hmem with ⟨m, hm⟩
        exact Set.disjoint_left.mp (W.hTop_inner_clear_capBdy t₀ m)
          ⟨x, lt_of_le_of_lt hx (hrhit_lt t₀), rfl⟩ hm
      obtain ⟨D', hD'_sub, hD'_col, hD'_finDP, _, _, hD'_prevF, hD'_cl, hD'_bdy, hD'_disjZ,
          hD'_in, hD'_tr, hD'_pair, hD'_noDPt, hD'_finW⟩ :=
        sub32_single_topCap_clean_step P.continuous_r P.orient η_r1 hv0Obs_cl (D_thin t₀)
          hRstep_gt hRstep_lt1.le (hrhit_pos t₀) (hrhit_lt t₀)
          (fun x y hne hEq => ⟨(hrself_bd x y hne hEq).1.trans_le hRstep_self,
            (hrself_bd x y hne hEq).2.trans_le hRstep_self⟩)
          (fun j => caps (tOf j)) hD_prev_cent hD_bdy_prev
          (fun j => W.M_B (kOf j)) hD_hit_in hD_hit_tr (fun j => hDthin_pair (kOf j) t₀)
          (sub32TopCapObs_isClosed Qv hLift S1 S2_r1 hBody_lf t₀) hCl_av
          hBdyAvoid_cl hBdy_av hZav_fin (fun x hx => hRstep_preK x (Or.inl hx))
          (fun j₁ j₂ hne v₁ v₂ hEq =>
            Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j₁, Set.mem_iUnion.mpr ⟨⟨j₂, hne.symm⟩,
              ⟨v₁, ⟨(v₁, v₂), hEq, rfl⟩, rfl⟩⟩⟩)))))
          (fun j v₁ v₂ hne hEq =>
            Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨j, ⟨v₁, ⟨(v₁, v₂), ⟨hne, hEq⟩, rfl⟩, rfl⟩⟩)))))
          (fun l => Qv.Q.S.whitney (lOf l))
          (fun l j => (W.validMB.hWhitneyCore (kOf j) (lOf l)).symm)
      -- Update `caps` ONLY at `t₀`!
      let caps' : ∀ t, SmoothCap4D (extra05_topCapBdry S2_r1 t) :=
        fun t => if h : t = t₀ then h ▸ D' else caps t
      have hcaps'_t0 : caps' t₀ = D' := by simp only [caps', ↓reduceDIte]
      have hcaps'_ne : ∀ t, t ≠ t₀ → caps' t = caps t := fun t h => by simp only [caps', h, ↓reduceDIte]
      have hD'_obs_all : ∀ u : ClosedD2, ‖(u : Euc 2)‖ < 1 → D'.disc.core u ∉ sub32TopCapObs Qv hLift S1 S2_r1 t₀ := by
        intro u hu
        by_cases huR : ‖(u : Euc 2)‖ < R_step
        · exact hD'_cl u huR
        · have hEq : D'.disc.core u = (D_thin t₀).disc.core u :=
            hD'_col (u, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩) (not_lt.mp huR)
          rw [hEq, hDthin_core t₀]; exact sub32TopCapObs_orig_avoid W t₀ u hu
      have hD'_disj_outMB : ∀ k, k ∉ S_MB → Disjoint (Set.range D'.disc.core) (Set.range (W.M_B k).disc.core) := by
        intro k hk
        rw [Set.disjoint_left]; rintro y ⟨u, rfl⟩ ⟨v, hEq⟩
        exact hk ⟨D'.disc.core u, hD'_sub (D'.disc.range_core_subset ⟨u, rfl⟩),
          (W.M_B k).disc.range_core_subset ⟨v, hEq⟩⟩
      have hD'_disj_outPrev : ∀ t, e t < n → t ∉ S_prev →
          Disjoint (Set.range D'.disc.core) (Set.range (caps t).disc.core) := by
        intro t ht hnot
        rw [Set.disjoint_left]; rintro y ⟨u, rfl⟩ ⟨v, hEq⟩
        exact hnot ⟨ht, D'.disc.core u, hD'_sub (D'.disc.range_core_subset ⟨u, rfl⟩),
          hSub t ((caps t).disc.range_core_subset ⟨v, hEq⟩)⟩
      refine ⟨caps', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun t ht => hcaps'_ne t (fun h => by rw [h, ht₀] at ht; omega)⟩
      · intro t ht
        have hne : t ≠ t₀ := fun h => by rw [h, ht₀] at ht; omega
        rw [hcaps'_ne t hne]; exact hUnt t (by omega)
      · intro t
        by_cases h : t = t₀
        · subst h; rw [hcaps'_t0]; exact hD'_sub
        · rw [hcaps'_ne t h]; exact hSub t
      · intro t ht
        by_cases h : t = t₀
        · subst h; rw [hcaps'_t0]; exact hD'_finDP
        · rw [hcaps'_ne t h]; exact hDP t (by have : e t ≠ n := fun h' => h (he_inj (h'.trans ht₀.symm)); omega)
      · intro t ht u hu
        by_cases h : t = t₀
        · subst h; rw [hcaps'_t0]; exact hD'_obs_all u hu
        · rw [hcaps'_ne t h]; exact hObs t (by have : e t ≠ n := fun h' => h (he_inj (h'.trans ht₀.symm)); omega) u hu
      · intro t ht u hu
        by_cases h : t = t₀
        · subst h; rw [hcaps'_t0]; exact hD'_bdy u hu
        · rw [hcaps'_ne t h]; exact hBdy t (by have : e t ≠ n := fun h' => h (he_inj (h'.trans ht₀.symm)); omega) u hu
      · intro t ht k u v hEq
        by_cases h : t = t₀
        · subst h; rw [hcaps'_t0] at hEq ⊢
          by_cases hk : k ∈ S_MB
          · let j := eB.symm ⟨k, hk⟩
            have hkj : kOf j = k := congrArg Subtype.val (eB.apply_symm_apply ⟨k, hk⟩)
            rw [← hkj] at hEq ⊢
            exact ⟨(hD'_in j u v hEq).1, (hD'_in j u v hEq).2, hD'_tr j u v hEq⟩
          · exact False.elim (Set.disjoint_left.mp (hD'_disj_outMB k hk) ⟨u, rfl⟩ ⟨v, hEq.symm⟩)
        · rw [hcaps'_ne t h] at hEq ⊢
          exact hMBin t (by have : e t ≠ n := fun h' => h (he_inj (h'.trans ht₀.symm)); omega) k u v hEq
      · intro t ht k
        by_cases h : t = t₀
        · subst h; rw [hcaps'_t0]
          by_cases hk : k ∈ S_MB
          · let j := eB.symm ⟨k, hk⟩
            have hkj : kOf j = k := congrArg Subtype.val (eB.apply_symm_apply ⟨k, hk⟩)
            rw [← hkj]; exact hD'_pair j
          · exact ⟨sub32_01b2_emptyPairing D' (W.M_B k) (hD'_disj_outMB k hk) _⟩
        · rw [hcaps'_ne t h]
          exact hMBpair t (by have : e t ≠ n := fun h' => h (he_inj (h'.trans ht₀.symm)); omega) k
      · intro t ht k u v hEq u' hu'
        by_cases h : t = t₀
        · subst h; rw [hcaps'_t0] at hEq hu'
          by_cases hk : k ∈ S_MB
          · let j := eB.symm ⟨k, hk⟩
            have hkj : kOf j = k := congrArg Subtype.val (eB.apply_symm_apply ⟨k, hk⟩)
            rw [← hkj] at hEq
            exact hD'_noDPt j u v hEq u' hu'
          · exact False.elim (Set.disjoint_left.mp (hD'_disj_outMB k hk) ⟨u, rfl⟩ ⟨v, hEq.symm⟩)
        · rw [hcaps'_ne t h] at hEq hu'
          exact hNoDPt t (by have : e t ≠ n := fun h' => h (he_inj (h'.trans ht₀.symm)); omega) k u v hEq u' hu'
      · intro t ht k u v hEq v' hv'
        by_cases h : t = t₀
        · subst h; rw [hcaps'_t0] at hEq
          by_cases hk : k ∈ S_MB
          · by_contra hne'
            let j := eB.symm ⟨k, hk⟩
            have hkj : kOf j = k := congrArg Subtype.val (eB.apply_symm_apply ⟨k, hk⟩)
            have hmemZ : D'.disc.core u ∈ Z_avoid := by
              rw [hEq, ← hkj]
              exact Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨j, ⟨v, ⟨(v, v'), ⟨Ne.symm hne', by rw [hkj]; exact hv'.symm⟩, rfl⟩, rfl⟩⟩))))
            exact Set.disjoint_left.mp hD'_disjZ ⟨u, rfl⟩ hmemZ
          · exact False.elim (Set.disjoint_left.mp (hD'_disj_outMB k hk) ⟨u, rfl⟩ ⟨v, hEq.symm⟩)
        · rw [hcaps'_ne t h] at hEq
          exact hNoDPm t (by have : e t ≠ n := fun h' => h (he_inj (h'.trans ht₀.symm)); omega) k u v hEq v' hv'
      · intro t ht k₁ k₂ hne12 u v₁ v₂ hEq1 hEq2
        by_cases h : t = t₀
        · subst h; rw [hcaps'_t0] at hEq1 hEq2
          by_cases hk1 : k₁ ∈ S_MB
          · by_cases hk2 : k₂ ∈ S_MB
            · let j₁ := eB.symm ⟨k₁, hk1⟩
              let j₂ := eB.symm ⟨k₂, hk2⟩
              have hk1j : kOf j₁ = k₁ := congrArg Subtype.val (eB.apply_symm_apply ⟨k₁, hk1⟩)
              have hk2j : kOf j₂ = k₂ := congrArg Subtype.val (eB.apply_symm_apply ⟨k₂, hk2⟩)
              have hjne : j₂ ≠ j₁ := fun hEqj => hne12 (by rw [← hk1j, ← hk2j, hEqj])
              have hmemZ : D'.disc.core u ∈ Z_avoid := by
                rw [hEq1, ← hk1j]
                exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j₁, Set.mem_iUnion.mpr ⟨⟨j₂, hjne⟩,
                  ⟨v₁, ⟨(v₁, v₂), by rw [hk1j, hk2j]; exact hEq1.symm.trans hEq2, rfl⟩, rfl⟩⟩⟩))))
              exact Set.disjoint_left.mp hD'_disjZ ⟨u, rfl⟩ hmemZ
            · exact Set.disjoint_left.mp (hD'_disj_outMB k₂ hk2) ⟨u, rfl⟩ ⟨v₂, hEq2.symm⟩
          · exact Set.disjoint_left.mp (hD'_disj_outMB k₁ hk1) ⟨u, rfl⟩ ⟨v₁, hEq1.symm⟩
        · rw [hcaps'_ne t h] at hEq1 hEq2
          exact hNoTmm t (by have : e t ≠ n := fun h' => h (he_inj (h'.trans ht₀.symm)); omega) k₁ k₂ hne12 u v₁ v₂ hEq1 hEq2
      · intro t₁ t₂ ht₁ ht₂ hne12
        by_cases h1 : t₁ = t₀
        · subst h1; rw [hcaps'_t0, hcaps'_ne t₂ hne12.symm]
          have ht₂_lt : e t₂ < n := by have : e t₂ ≠ n := fun h' => hne12.symm (he_inj (h'.trans ht₀.symm)); omega
          by_cases hp : t₂ ∈ S_prev
          · let j := eP.symm ⟨t₂, hp⟩
            have htj : tOf j = t₂ := congrArg Subtype.val (eP.apply_symm_apply ⟨t₂, hp⟩)
            rw [← htj]; exact hD'_prevF j
          · have hE : {p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = (caps t₂).disc.core p.2} = ∅ := by
              ext ⟨u, v⟩; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              intro hEq; exact Set.disjoint_left.mp (hD'_disj_outPrev t₂ ht₂_lt hp) ⟨u, rfl⟩ ⟨v, hEq.symm⟩
            rw [hE]; exact Set.finite_empty
        · by_cases h2 : t₂ = t₀
          · subst h2; rw [hcaps'_ne t₁ h1, hcaps'_t0]
            have ht₁_lt : e t₁ < n := by have : e t₁ ≠ n := fun h' => h1 (he_inj (h'.trans ht₀.symm)); omega
            have hfin_sw : {p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = (caps t₁).disc.core p.2}.Finite := by
              by_cases hp : t₁ ∈ S_prev
              · let j := eP.symm ⟨t₁, hp⟩
                have htj : tOf j = t₁ := congrArg Subtype.val (eP.apply_symm_apply ⟨t₁, hp⟩)
                rw [← htj]; exact hD'_prevF j
              · have hE : {p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = (caps t₁).disc.core p.2} = ∅ := by
                  ext ⟨u, v⟩; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
                  intro hEq; exact Set.disjoint_left.mp (hD'_disj_outPrev t₁ ht₁_lt hp) ⟨u, rfl⟩ ⟨v, hEq.symm⟩
                rw [hE]; exact Set.finite_empty
            refine (hfin_sw.image Prod.swap).subset ?_
            rintro ⟨u, v⟩ hEq; exact ⟨(v, u), hEq.symm, rfl⟩
          · rw [hcaps'_ne t₁ h1, hcaps'_ne t₂ h2]
            exact hFinCr t₁ t₂
              (by have : e t₁ ≠ n := fun h' => h1 (he_inj (h'.trans ht₀.symm)); omega)
              (by have : e t₂ ≠ n := fun h' => h2 (he_inj (h'.trans ht₀.symm)); omega) hne12
      · intro t₁ t₂ ht₁ ht₂ hne12 k u₁ u₂ v hEq1 hEq2
        by_cases h1 : t₁ = t₀
        · subst h1; rw [hcaps'_t0] at hEq1; rw [hcaps'_ne t₂ hne12.symm] at hEq2
          have ht₂_lt : e t₂ < n := by have : e t₂ ≠ n := fun h' => hne12.symm (he_inj (h'.trans ht₀.symm)); omega
          by_cases hp : t₂ ∈ S_prev
          · by_cases hk : k ∈ S_MB
            · let jP := eP.symm ⟨t₂, hp⟩
              let jB := eB.symm ⟨k, hk⟩
              have htP : tOf jP = t₂ := congrArg Subtype.val (eP.apply_symm_apply ⟨t₂, hp⟩)
              have hkB : kOf jB = k := congrArg Subtype.val (eB.apply_symm_apply ⟨k, hk⟩)
              have hmemZ : D'.disc.core u₁ ∈ Z_avoid := by
                rw [hEq1, ← hEq2, ← htP]
                exact Or.inr (Set.mem_iUnion.mpr ⟨jP, Set.mem_iUnion.mpr ⟨jB,
                  ⟨u₂, ⟨(u₂, v), by rw [htP, hkB]; exact hEq2, rfl⟩, rfl⟩⟩⟩)
              exact Set.disjoint_left.mp hD'_disjZ ⟨u₁, rfl⟩ hmemZ
            · exact Set.disjoint_left.mp (hD'_disj_outMB k hk) ⟨u₁, rfl⟩ ⟨v, hEq1.symm⟩
          · exact Set.disjoint_left.mp (hD'_disj_outPrev t₂ ht₂_lt hp) ⟨u₁, rfl⟩ ⟨u₂, hEq2.trans hEq1.symm⟩
        · by_cases h2 : t₂ = t₀
          · subst h2; rw [hcaps'_ne t₁ h1] at hEq1; rw [hcaps'_t0] at hEq2
            have ht₁_lt : e t₁ < n := by have : e t₁ ≠ n := fun h' => h1 (he_inj (h'.trans ht₀.symm)); omega
            by_cases hp : t₁ ∈ S_prev
            · by_cases hk : k ∈ S_MB
              · let jP := eP.symm ⟨t₁, hp⟩
                let jB := eB.symm ⟨k, hk⟩
                have htP : tOf jP = t₁ := congrArg Subtype.val (eP.apply_symm_apply ⟨t₁, hp⟩)
                have hkB : kOf jB = k := congrArg Subtype.val (eB.apply_symm_apply ⟨k, hk⟩)
                have hmemZ : D'.disc.core u₂ ∈ Z_avoid := by
                  rw [hEq2, ← hEq1, ← htP]
                  exact Or.inr (Set.mem_iUnion.mpr ⟨jP, Set.mem_iUnion.mpr ⟨jB,
                    ⟨u₁, ⟨(u₁, v), by rw [htP, hkB]; exact hEq1, rfl⟩, rfl⟩⟩⟩)
                exact Set.disjoint_left.mp hD'_disjZ ⟨u₂, rfl⟩ hmemZ
              · exact Set.disjoint_left.mp (hD'_disj_outMB k hk) ⟨u₂, rfl⟩ ⟨v, hEq2.symm⟩
            · exact Set.disjoint_left.mp (hD'_disj_outPrev t₁ ht₁_lt hp) ⟨u₂, rfl⟩ ⟨u₁, hEq1.trans hEq2.symm⟩
          · rw [hcaps'_ne t₁ h1] at hEq1; rw [hcaps'_ne t₂ h2] at hEq2
            exact hNoTttm t₁ t₂
              (by have : e t₁ ≠ n := fun h' => h1 (he_inj (h'.trans ht₀.symm)); omega)
              (by have : e t₂ ≠ n := fun h' => h2 (he_inj (h'.trans ht₀.symm)); omega) hne12 k u₁ u₂ v hEq1 hEq2
      · intro t ht l
        by_cases h : t = t₀
        · subst h; rw [hcaps'_t0]
          by_cases hl : l ∈ S_whit
          · let jW := eW.symm ⟨l, hl⟩
            have hlW : lOf jW = l := congrArg Subtype.val (eW.apply_symm_apply ⟨l, hl⟩)
            rw [← hlW]; exact hD'_finW jW
          · refine Set.finite_empty.subset ?_
            rintro u ⟨_, v, _, hEq⟩
            exact False.elim (hl ⟨D'.disc.core u, hD'_sub (D'.disc.range_core_subset ⟨u, rfl⟩), ⟨v, hEq⟩⟩)
        · rw [hcaps'_ne t h]
          exact hFinW t (by have : e t ≠ n := fun h' => h (he_inj (h'.trans ht₀.symm)); omega) l
    · -- No `t` has `e t = n`: state unchanged!
      have hne_n : ∀ t, e t ≠ n := fun t ht => hex ⟨t, ht⟩
      refine ⟨caps, ⟨?_, hSub, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ _ => rfl⟩
      · intro t ht; exact hUnt t (by omega)
      · intro t ht; exact hDP t (by have := hne_n t; omega)
      · intro t ht; exact hObs t (by have := hne_n t; omega)
      · intro t ht; exact hBdy t (by have := hne_n t; omega)
      · intro t ht; exact hMBin t (by have := hne_n t; omega)
      · intro t ht; exact hMBpair t (by have := hne_n t; omega)
      · intro t ht; exact hNoDPt t (by have := hne_n t; omega)
      · intro t ht; exact hNoDPm t (by have := hne_n t; omega)
      · intro t ht; exact hNoTmm t (by have := hne_n t; omega)
      · intro t₁ t₂ ht₁ ht₂; exact hFinCr t₁ t₂ (by have := hne_n t₁; omega) (by have := hne_n t₂; omega)
      · intro t₁ t₂ ht₁ ht₂; exact hNoTttm t₁ t₂ (by have := hne_n t₁; omega) (by have := hne_n t₂; omega)
      · intro t ht; exact hFinW t (by have := hne_n t; omega)
  -- 6. Build the recursive sequence `seq : ℕ → ...` and stabilize `caps_lim t := (seq (e t + 1)).1 t`!
  let StepState (n : ℕ) := {caps : ∀ t, SmoothCap4D (extra05_topCapBdry S2_r1 t) // Stage0Inv n caps}
  have hBase : Stage0Inv 0 D_thin :=
    ⟨fun _ _ => rfl, fun _ => Subset.rfl,
     fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
     fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
     fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
     fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
     fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _),
     fun _ h => absurd h (Nat.not_lt_zero _)⟩
  let nextState : ∀ n, StepState n → StepState (n + 1) := fun n s =>
    let h := hStep n s.1 s.2
    ⟨h.choose, h.choose_spec.1⟩
  have hnext_stable : ∀ n (s : StepState n) (t : Extra05TopCapIdx S2_r1),
      e t < n → (nextState n s).1 t = s.1 t := fun n s t ht => (hStep n s.1 s.2).choose_spec.2 t ht
  let seq : ∀ n, StepState n := fun n => Nat.rec ⟨D_thin, hBase⟩ nextState n
  have hseq_stable : ∀ (n m : ℕ) (t : Extra05TopCapIdx S2_r1),
      e t < n → n ≤ m → (seq m).1 t = (seq n).1 t := by
    intro n m t htn hnm
    induction hnm with
    | refl => rfl
    | @step k hnk ih =>
      exact (hnext_stable k (seq k) t (lt_of_lt_of_le htn hnk)).trans ih
  let caps_lim : ∀ t, SmoothCap4D (extra05_topCapBdry S2_r1 t) := fun t => (seq (e t + 1)).1 t
  have hlim_eq : ∀ (n : ℕ) (t : Extra05TopCapIdx S2_r1), e t < n → (seq n).1 t = caps_lim t :=
    fun n t ht => hseq_stable (e t + 1) n t (Nat.lt_succ_self _) ht
  -- 7. Apply `sub32_radial_scale_cap_4d` with `s₀ t := 2 * r_hit t ∈ (0, 1)` to every `caps_lim t`!
  have hScale_ex : ∀ t : Extra05TopCapIdx S2_r1,
      ∃ (C : SmoothCap4D (extra05_topCapBdry S2_r1 t)) (mapD : ClosedD2 ≃ₜ ClosedD2),
        (∀ u : ClosedD2, C.disc.core u = (caps_lim t).disc.core (mapD u)) ∧
        (∀ u : ClosedD2, ‖(u : Euc 2)‖ ≤ 1 / 2 → (mapD u : Euc 2) = (2 * r_hit t) • (u : Euc 2)) ∧
        (∀ u : ClosedD2, ‖(mapD u : Euc 2)‖ < r_hit t → ‖(u : Euc 2)‖ < 1 / 2) ∧
        (∀ p : StandardHandle, 3 / 4 ≤ ‖(p.1 : Euc 2)‖ → C.disc.framing p = (caps_lim t).disc.framing p) ∧
        Set.range C.disc.framing = Set.range (caps_lim t).disc.framing ∧
        Set.range C.disc.core = Set.range (caps_lim t).disc.core ∧
        ((caps_lim t).disc.doublePoints.Finite → C.disc.doublePoints.Finite) ∧
        (∀ (orient : SmoothOrientation4D M) (f₂ : Euc 2 → M) (u : ClosedD2) (v : Euc 2),
          ‖(u : Euc 2)‖ < 1 / 2 →
          manifoldTransverseSign4D orient (discCoreMap4D C.disc) f₂ u.1 v =
            manifoldTransverseSign4D orient (discCoreMap4D (caps_lim t).disc) f₂ (mapD u).1 v) := fun t => by
    have hs0 : 0 < 2 * r_hit t := by linarith [hrhit_pos t]
    have hs1 : 2 * r_hit t < 1 := by linarith [hrhit_lt t]
    simpa [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
      sub32_radial_scale_cap_4d (caps_lim t) hs0 hs1
  choose topCap0 mapD hT_core hT_lin hT_ltHalf hT_out hT_frEq hT_coreEq hT_dpFin hT_sign using hScale_ex
  -- 8. Verify every field of `Sub32Stage0CleanCaps`!
  have hSub_orig : ∀ t, Set.range (topCap0 t).disc.framing ⊆ Set.range (extra05_topCap S2_r1 t).disc.framing := fun t => by
    rw [hT_frEq t]
    exact ((seq (e t + 1)).2.2.1 t).trans (hDthin_sub t)
  have hCore_sub_branch : ∀ t, Set.range (topCap0 t).disc.core ⊆
      Sum.elim (fun j => (S2_r1.GA t.1 j).bodyCarrier ∪ (S2_r1.GA t.1 j).openCapsCarrier)
        (fun j => (S2_r1.GB t.1 j).bodyCarrier ∪ (S2_r1.GB t.1 j).openCapsCarrier)
        (if t.2.2.1 then Sum.inr t.2.1 else Sum.inl t.2.1) := fun t =>
    ((topCap0 t).disc.range_core_subset.trans (hSub_orig t)).trans (sub32_01b2_origTopCap_framing_sub_branch S2_r1 t)
  have hObs_lim : ∀ t (u : ClosedD2), ‖(u : Euc 2)‖ < 1 →
      (caps_lim t).disc.core u ∉ sub32TopCapObs Qv hLift S1 S2_r1 t :=
    fun t u hu => (seq (e t + 1)).2.2.2.2.1 t (Nat.lt_succ_self _) u hu
  have hObs_top : ∀ t (u : ClosedD2), ‖(u : Euc 2)‖ < 1 →
      (topCap0 t).disc.core u ∉ sub32TopCapObs Qv hLift S1 S2_r1 t := fun t u hu => by
    rw [hT_core t u]
    have hlt1 : ‖(mapD t u : Euc 2)‖ < 1 := by
      by_contra hge; push Not at hge
      have h1 : ‖(mapD t u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp (mapD t u).2) hge
      let p1 : StandardHandle := (u, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩)
      let p2 : attachingRegion := ⟨(mapD t u, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), mem_sphere_zero_iff_norm.mpr h1⟩
      exact Set.disjoint_left.mp (topCap0 t).open_disj_bdy ⟨p1, mem_ball_zero_iff.mpr hu, rfl⟩
        ⟨p2, ((caps_lim t).disc.agrees_boundary p2).symm.trans (hT_core t u).symm⟩
    exact hObs_lim t (mapD t u) hlt1
  have hHit_in : ∀ k t (u v : ClosedD2), (topCap0 t).disc.core u = (W.M_B k).disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2 := fun k t u v hEq => by
    rw [hT_core t u] at hEq
    have h := (seq (e t + 1)).2.2.2.2.2.2.1 t (Nat.lt_succ_self _) k (mapD t u) v hEq
    exact ⟨hT_ltHalf t u h.1, h.2.1⟩
  have hHit_tr : ∀ k t (u v : ClosedD2), (topCap0 t).disc.core u = (W.M_B k).disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D (topCap0 t).disc) (discCoreMap4D (W.M_B k).disc) u.1 v.1 := by
    intro k t u v hEq
    have hu_half : ‖(u : Euc 2)‖ < 1 / 2 := (hHit_in k t u v hEq).1
    have hEq_lim : (caps_lim t).disc.core (mapD t u) = (W.M_B k).disc.core v := by rwa [← hT_core t u]
    have htr_lim := ((seq (e t + 1)).2.2.2.2.2.2.1 t (Nat.lt_succ_self _) k (mapD t u) v hEq_lim).2.2
    have hne0 : manifoldTransverseSign4D P.orient (discCoreMap4D (topCap0 t).disc)
        (discCoreMap4D (W.M_B k).disc) u.1 v.1 ≠ 0 := by
      rw [hT_sign t P.orient (discCoreMap4D (W.M_B k).disc) u v.1 hu_half]
      have hE : discCoreMap4D (caps_lim t).disc (mapD t u).1 = discCoreMap4D (W.M_B k).disc v.1 := by
        rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq_lim
      exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hE).mpr htr_lim
    have hE' : discCoreMap4D (topCap0 t).disc u.1 = discCoreMap4D (W.M_B k).disc v.1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hE').mp hne0
  have hPair_all : ∀ k t,
      SwarmV5.SwarmFilledPairing r η_r1 (v0Stage4Obs Qv)
        (topCap0 t).disc.core (W.M_B k).disc.core
        {p : ClosedD2 × ClosedD2 | (topCap0 t).disc.core p.1 = (W.M_B k).disc.core p.2}
        (fun p => manifoldTransverseSign4D P.orient
          (discCoreMap4D (topCap0 t).disc) (discCoreMap4D (W.M_B k).disc) p.1.1 p.2.1) := fun k t => by
    let pair := Classical.choice ((seq (e t + 1)).2.2.2.2.2.2.2.1 t (Nat.lt_succ_self _) k)
    let toLim : {p : ClosedD2 × ClosedD2 | (topCap0 t).disc.core p.1 = (W.M_B k).disc.core p.2} ≃
        {p : ClosedD2 × ClosedD2 | (caps_lim t).disc.core p.1 = (W.M_B k).disc.core p.2} :=
      { toFun := fun p => ⟨(mapD t p.1.1, p.1.2), by
          change (caps_lim t).disc.core (mapD t p.1.1) = (W.M_B k).disc.core p.1.2
          rw [← hT_core t p.1.1]; exact p.2⟩
        invFun := fun p => ⟨((mapD t).symm p.1.1, p.1.2), by
          change (topCap0 t).disc.core ((mapD t).symm p.1.1) = (W.M_B k).disc.core p.1.2
          rw [hT_core t ((mapD t).symm p.1.1), (mapD t).apply_symm_apply]; exact p.2⟩
        left_inv := fun p => by apply Subtype.ext; apply Prod.ext; exact (mapD t).symm_apply_apply _; rfl
        right_inv := fun p => by apply Subtype.ext; apply Prod.ext; exact (mapD t).apply_symm_apply _; rfl }
    have hFin : {p : ClosedD2 × ClosedD2 | (topCap0 t).disc.core p.1 = (W.M_B k).disc.core p.2}.Finite := by
      have : Finite {p : ClosedD2 × ClosedD2 | (caps_lim t).disc.core p.1 = (W.M_B k).disc.core p.2} := pair.finite.to_subtype
      have : Finite {p : ClosedD2 × ClosedD2 | (topCap0 t).disc.core p.1 = (W.M_B k).disc.core p.2} := Finite.of_equiv _ toLim.symm
      exact Set.toFinite _
    have hsgn_eq : ∀ p : {p : ClosedD2 × ClosedD2 | (topCap0 t).disc.core p.1 = (W.M_B k).disc.core p.2},
        manifoldTransverseSign4D P.orient (discCoreMap4D (topCap0 t).disc) (discCoreMap4D (W.M_B k).disc) p.1.1.1 p.1.2.1 =
          manifoldTransverseSign4D P.orient (discCoreMap4D (caps_lim t).disc) (discCoreMap4D (W.M_B k).disc)
            (toLim p).1.1.1 (toLim p).1.2.1 := fun p =>
      hT_sign t P.orient (discCoreMap4D (W.M_B k).disc) p.1.1 p.1.2.1 (hHit_in k t p.1.1 p.1.2 p.2).1
    refine
      { finite := hFin
        inv := fun p => toLim.symm (pair.inv (toLim p))
        involutive := fun p => by dsimp only; rw [toLim.apply_symm_apply, pair.involutive, toLim.symm_apply_apply]
        no_fixed := fun p h => pair.no_fixed (toLim p) (toLim.symm.injective (by simpa using h))
        sign_abs := fun p => by rw [hsgn_eq p]; exact pair.sign_abs (toLim p)
        opposite := fun p => by
          have h1 := hsgn_eq (toLim.symm (pair.inv (toLim p)))
          have h2 := hsgn_eq p
          change manifoldTransverseSign4D P.orient (discCoreMap4D (topCap0 t).disc) (discCoreMap4D (W.M_B k).disc)
              (toLim.symm (pair.inv (toLim p))).1.1.1 (toLim.symm (pair.inv (toLim p))).1.2.1 = _
          rw [h1, h2, toLim.apply_symm_apply]; exact pair.opposite (toLim p)
        hit := fun p => p.2
        fill := fun p => by
          obtain ⟨D_f, hDf_bdy, hDf_disj, hDf_sm⟩ := pair.fill (toLim p)
          let q := toLim.symm (pair.inv (toLim p))
          have hp_half : ‖(p.1.1 : Euc 2)‖ < 1 / 2 := (hHit_in k t p.1.1 p.1.2 p.2).1
          have hq_half : ‖(q.1.1 : Euc 2)‖ < 1 / 2 := (hHit_in k t q.1.1 q.1.2 q.2).1
          refine ⟨D_f, fun z => ?_, hDf_disj, hDf_sm⟩
          rw [hDf_bdy z]
          dsimp only [whitneySegLoop, ContinuousMap.coe_mk]
          split_ifs
          · rw [hT_core t]
            congr 1; apply Subtype.ext
            set τ := (1 - (z : Euc 2) 0) / 2
            have h0_abs : |(z : Euc 2) 0| ≤ 1 := by
              simpa [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp z.2] using
                PiLp.norm_apply_le (z : Euc 2) (0 : Fin 2)
            have h0 := abs_le.mp h0_abs
            have hτ0 : 0 ≤ τ := by dsimp only [τ]; linarith [h0.1, h0.2]
            have hτ1 : τ ≤ 1 := by dsimp only [τ]; linarith [h0.1, h0.2]
            have hseg_half : ‖(closedD2Seg p.1.1 q.1.1 τ hτ0 hτ1 : Euc 2)‖ ≤ 1 / 2 := by
              change ‖(1 - τ) • p.1.1.1 + τ • q.1.1.1‖ ≤ 1 / 2
              calc ‖(1 - τ) • p.1.1.1 + τ • q.1.1.1‖
                  ≤ ‖(1 - τ) • p.1.1.1‖ + ‖τ • q.1.1.1‖ := norm_add_le _ _
                _ = (1 - τ) * ‖p.1.1.1‖ + τ * ‖q.1.1.1‖ := by
                    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hτ0]
                _ ≤ (1 - τ) * (1 / 2) + τ * (1 / 2) := by nlinarith [hp_half, hq_half]
                _ = 1 / 2 := by ring
            have hq_map : (mapD t q.1.1 : Euc 2) = (pair.inv (toLim p)).1.1.1 := by
              change (mapD t ((mapD t).symm (pair.inv (toLim p)).1.1) : Euc 2) = _
              rw [(mapD t).apply_symm_apply]
            have hlin_seg := hT_lin t (closedD2Seg p.1.1 q.1.1 τ hτ0 hτ1) hseg_half
            have hlin_p := hT_lin t p.1.1 hp_half.le
            have hlin_q := hT_lin t q.1.1 hq_half.le
            change (1 - τ) • (mapD t p.1.1 : Euc 2) + τ • (pair.inv (toLim p)).1.1.1 =
              (mapD t (closedD2Seg p.1.1 q.1.1 τ hτ0 hτ1) : Euc 2)
            rw [hlin_seg, ← hq_map, hlin_p, hlin_q]
            change (1 - τ) • ((2 * r_hit t) • p.1.1.1) + τ • ((2 * r_hit t) • q.1.1.1) =
              (2 * r_hit t) • ((1 - τ) • p.1.1.1 + τ • q.1.1.1)
            rw [smul_add, smul_comm (2 * r_hit t) (1 - τ), smul_comm (2 * r_hit t) τ]
          · rfl }
  -- Assemble `Sub32Stage0CleanCaps`!
  refine ⟨{
    topCap0 := topCap0
    hSub_framing := hSub_orig
    hTop0_finDP := fun t => hT_dpFin t ((seq (e t + 1)).2.2.2.1 t (Nat.lt_succ_self _))
    hTop0_finCross := fun t₁ t₂ hne => by
      let N := max (e t₁) (e t₂) + 1
      have h1 : e t₁ < N := Nat.lt_succ_of_le (le_max_left _ _)
      have h2 : e t₂ < N := Nat.lt_succ_of_le (le_max_right _ _)
      have hfin_lim := (seq N).2.2.2.2.2.2.2.2.2.2.2.1 t₁ t₂ h1 h2 hne
      rw [hlim_eq N t₁ h1, hlim_eq N t₂ h2] at hfin_lim
      refine (hfin_lim.image (Prod.map (mapD t₁).symm (mapD t₂).symm)).subset ?_
      rintro ⟨u₁, u₂⟩ hEq
      refine ⟨(mapD t₁ u₁, mapD t₂ u₂), ?_, by simp⟩
      change (caps_lim t₁).disc.core (mapD t₁ u₁) = (caps_lim t₂).disc.core (mapD t₂ u₂)
      rwa [← hT_core t₁ u₁, ← hT_core t₂ u₂]
    hTop0_small := fun t x hx y hy => W.hTop_small t x (hSub_orig t hx) y (hSub_orig t hy)
    hTop0_lf := hTop_orig_lf.subset hSub_orig
    hTop0_ownBranch := fun k j b1 b2 i => by
      have hsubO : swarmTwoRoundOpenCap (topCap0 ⟨k, j, b1, b2, i⟩) ⊆
          swarmTwoRoundOpenCap (extra05_topCap S2_r1 ⟨k, j, b1, b2, i⟩) :=
        sub32_openCap_subset_of_framing_subset (hSub_orig ⟨k, j, b1, b2, i⟩)
      have hopen_sub : swarmTwoRoundOpenCap (extra05_topCap S2_r1 ⟨k, j, b1, b2, i⟩) ⊆
          Sum.elim (fun j => (S2_r1.GA k j).openCapsCarrier) (fun j => (S2_r1.GB k j).openCapsCarrier)
            (if b1 then Sum.inr j else Sum.inl j) := by
        cases b1 <;> cases b2 <;> dsimp [extra05_topCap]
        · exact fun _ hy => Or.inl (Set.mem_iUnion.mpr ⟨i, hy⟩)
        · exact fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨i, hy⟩)
        · exact fun _ hy => Or.inl (Set.mem_iUnion.mpr ⟨i, hy⟩)
        · exact fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨i, hy⟩)
      have hbody_sub : ((S1.T k).stage.toThickened.thickening ∪
          if b1 then (S2_r1.GB k j).bodyCarrier else (S2_r1.GA k j).bodyCarrier) ⊆
          ((S1.T k).stage.toThickened.thickening ∪ (⋃ j', (S2_r1.GA k j').bodyCarrier) ∪
            (⋃ j', (S2_r1.GB k j').bodyCarrier)) := by
        cases b1
        · exact union_subset (subset_union_left.trans subset_union_left)
            ((Set.subset_iUnion (fun j' => (S2_r1.GA k j').bodyCarrier) j).trans
              (subset_union_right.trans subset_union_left))
        · exact union_subset (subset_union_left.trans subset_union_left)
            ((Set.subset_iUnion (fun j' => (S2_r1.GB k j').bodyCarrier) j).trans subset_union_right)
      exact (S2_r1.openCapsAvoidAllBodies k k (if b1 then Sum.inr j else Sum.inl j)).mono
        (hsubO.trans hopen_sub) hbody_sub
    hTop0_otherOwn := fun k j b1 b2 i =>
      sub32_01b2_otherOwn_of_framing_sub S2_r1 k j b1 b2 i (topCap0 ⟨k, j, b1, b2, i⟩) (hSub_orig _)
    hTop0_foreignBody := fun t m hm =>
      sub32_01b2_foreignBody_of_framing_sub S2_r1 t m hm (topCap0 t) (hSub_orig t)
    hTop0_ownCollar := fun t =>
      (S2_r1.branchOwnCollar t.1 (if t.2.2.1 then Sum.inr t.2.1 else Sum.inl t.2.1)).mono_left (hCore_sub_branch t)
    hTop0_foreignCollar := fun t m hm =>
      (S2_r1.branchForeignCollar t.1 m hm.symm (if t.2.2.1 then Sum.inr t.2.1 else Sum.inl t.2.1)).mono_left
        (hCore_sub_branch t)
    hTop0_clear_neckSlab := fun k t => by
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hNS
      by_cases hu : ‖(u : Euc 2)‖ < 1
      · exact hObs_top t u hu (Or.inr (Set.mem_iUnion.mpr ⟨k, hNS⟩))
      · have hu1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
        let pu : attachingRegion := ⟨(u, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
        have hEq : (topCap0 t).disc.core u = (extra05_topCap S2_r1 t).disc.core u :=
          ((topCap0 t).disc.agrees_boundary pu).trans ((extra05_topCap S2_r1 t).disc.agrees_boundary pu).symm
        rw [hEq] at hNS
        exact Set.disjoint_left.mp (W.hTop_clear_neckSlab k t) ⟨u, rfl⟩ hNS
    hTop0_half_clear_v0Obs := fun t u hu hmem => by
      rcases hmem with ((hW | hCol) | hBdy) | hNS
      · exact Set.disjoint_left.mp (topCap0 t).disc.disjoint_K ((topCap0 t).disc.range_core_subset ⟨u, rfl⟩) hW
      · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
        by_cases hmt : m = t.1
        · subst hmt
          exact hObs_top t u (hu.trans (by norm_num)) (Or.inl (Or.inl (Or.inr hm)))
        · exact hObs_top t u (hu.trans (by norm_num))
            (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hmt⟩, Set.image_subset_range _ _ hm⟩)))
      · rw [hT_core t u] at hBdy
        have hnorm : ‖(mapD t u : Euc 2)‖ ≤ r_hit t := by
          rw [hT_lin t u hu.le, norm_smul, Real.norm_of_nonneg (by linarith [hrhit_pos t])]
          nlinarith [hrhit_pos t]
        exact (seq (e t + 1)).2.2.2.2.2.1 t (Nat.lt_succ_self _) (mapD t u) hnorm hBdy
      · exact hObs_top t u (hu.trans (by norm_num)) (Or.inr hNS)
    hTop0_hit_inner := hHit_in
    hTop0_hit_transv := hHit_tr
    hTop0_pair := hPair_all
    hNo_DP_top_on_MB := fun k t u v hEq u' hu' => by
      rw [hT_core t u] at hEq
      rw [hT_core t u', hT_core t u] at hu'
      exact (mapD t).injective
        ((seq (e t + 1)).2.2.2.2.2.2.2.2.1 t (Nat.lt_succ_self _) k (mapD t u) v hEq (mapD t u') hu')
    hNo_DP_MB_on_top := fun k t u v hEq v' hv' => by
      rw [hT_core t u] at hEq
      exact (seq (e t + 1)).2.2.2.2.2.2.2.2.2.1 t (Nat.lt_succ_self _) k (mapD t u) v hEq v' hv'
    hNo_triple_top_MB_MB := fun k₁ k₂ t hne u v₁ v₂ hEq => by
      rw [hT_core t u] at hEq ⊢
      exact (seq (e t + 1)).2.2.2.2.2.2.2.2.2.2.1 t (Nat.lt_succ_self _) k₁ k₂ hne (mapD t u) v₁ v₂ hEq
    hNo_triple_top_top_MB := fun k t₁ t₂ hne u₁ u₂ v hEq1 => by
      let N := max (e t₁) (e t₂) + 1
      have h1 : e t₁ < N := Nat.lt_succ_of_le (le_max_left _ _)
      have h2 : e t₂ < N := Nat.lt_succ_of_le (le_max_right _ _)
      have hNo := (seq N).2.2.2.2.2.2.2.2.2.2.2.2.1 t₁ t₂ h1 h2 hne k (mapD t₁ u₁) (mapD t₂ u₂) v
      rw [hlim_eq N t₁ h1, hlim_eq N t₂ h2] at hNo
      rw [hT_core t₁ u₁] at hEq1; rw [hT_core t₂ u₂]
      exact hNo hEq1
    hTop0_finWhitney_half := fun t l => by
      have hfin_lim := (seq (e t + 1)).2.2.2.2.2.2.2.2.2.2.2.2.2 t (Nat.lt_succ_self _) l
      refine (hfin_lim.image (mapD t).symm).subset ?_
      rintro u ⟨hu_lt, v, hvEq⟩
      have hu_norm : ‖(mapD t u : Euc 2)‖ ≤ r_hit t := by
        rw [hT_lin t u hu_lt.le, norm_smul, Real.norm_of_nonneg (by linarith [hrhit_pos t])]
        nlinarith [hrhit_pos t]
      have hv_half : ‖(v : Euc 2)‖ ≤ 1 / 2 := by
        by_contra hgt; push Not at hgt
        have hret : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖(v : Euc 2) - (S1.C l).u j‖ := fun j => by
          have hhalf := (S1.C l).size_half (S1.δ l) j
          have htri : ‖(v : Euc 2)‖ - ‖(S1.C l).u j‖ ≤ ‖(v : Euc 2) - (S1.C l).u j‖ := norm_sub_norm_le _ _
          linarith
        have hmem_T : (Qv.Q.S.whitney l).core v ∈ (S1.T l).stage.toThickened.thickening := by
          rw [S1.stage1_thickening_eq l]; left
          rw [← s32c_baseF_zero_eq_whitney_core Qv hLift S1 l v]
          exact ⟨handleToEuc4 (v, ⟨0, mem_closedBall_self zero_le_one⟩),
            ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), hret, rfl⟩, rfl⟩
        rw [hvEq] at hmem_T
        by_cases hlt : l = t.1
        · subst hlt
          have hsubO : swarmTwoRoundOpenCap (topCap0 t) ⊆
              swarmTwoRoundOpenCap (extra05_topCap S2_r1 t) :=
            sub32_openCap_subset_of_framing_subset (hSub_orig t)
          have hopen_sub : swarmTwoRoundOpenCap (extra05_topCap S2_r1 t) ⊆
              Sum.elim (fun j => (S2_r1.GA t.1 j).openCapsCarrier) (fun j => (S2_r1.GB t.1 j).openCapsCarrier)
                (if t.2.2.1 then Sum.inr t.2.1 else Sum.inl t.2.1) := by
            rcases t with ⟨k, j, b1, b2, i⟩
            cases b1 <;> cases b2 <;> dsimp [extra05_topCap]
            · exact fun _ hy => Or.inl (Set.mem_iUnion.mpr ⟨i, hy⟩)
            · exact fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨i, hy⟩)
            · exact fun _ hy => Or.inl (Set.mem_iUnion.mpr ⟨i, hy⟩)
            · exact fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨i, hy⟩)
          have hmem_open : (topCap0 t).disc.core u ∈ swarmTwoRoundOpenCap (topCap0 t) :=
            ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
              mem_ball_zero_iff.mpr (hu_lt.trans (by norm_num)), rfl⟩
          exact Set.disjoint_left.mp
            (S2_r1.openCapsAvoidAllBodies t.1 t.1 (if t.2.2.1 then Sum.inr t.2.1 else Sum.inl t.2.1))
            (hopen_sub (hsubO hmem_open)) (Or.inl (Or.inl hmem_T))
        · exact Set.disjoint_left.mp
            (sub32_01b2_foreignBody_of_framing_sub S2_r1 t l hlt (topCap0 t) (hSub_orig t))
            ⟨u, rfl⟩ (Or.inl (Or.inl hmem_T))
      refine ⟨mapD t u, ⟨hu_norm, v, hv_half, ?_⟩, (mapD t).symm_apply_apply u⟩
      rw [← hT_core t u]; exact hvEq
  }⟩

end Stage0GlobalClean

#print axioms sub32_openCap_subset_of_framing_subset
#print axioms sub32_discCoreMap4D_sign_eq_of_core_eq
#print axioms sub32_radial_scale_cap_4d
#print axioms sub32_stage0_clean_topCap_family

end Poincare4DModern.Core
