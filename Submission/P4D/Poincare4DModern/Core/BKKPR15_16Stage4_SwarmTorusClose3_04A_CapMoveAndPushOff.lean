import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusClose3_03A_WhitneyFromFill
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusClose3_03B_WhitneyTubeSpheres
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusRound2Prod_04_PureStage1Closer
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3LowerPushOffAvoidUpper4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3TwoScaleMoveFullGuides4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3OrientedStripCollars4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusTube4D_ArcRouting

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #31 — Module 04A: Smooth Cap Patch Move, Filled-Collar Builder & Lower Fig. 15.9 Cap Push-Off
(`BKKPR15_16Stage4_SwarmTorusClose3_04A_CapMoveAndPushOff`)

Provides the four core geometric primitives for our controlled two-round Casson cap-separation
engine (`Close3_04B`):

1. **`close3LensFillParam` & `close3_lens_to_bdry_fill`**:
   Exact continuous parametrization `ClosedD2 → parabLens2D` matching `close3ParabLensBdryParam`
   identically on `BoundaryS1`, turning any continuous map on `parabLens2D` (such as a tubed
   Whitney disc core from `Close3_03B_WhitneyTubeSpheres`) into a literal `D_bdry : C(ClosedD2, M)`
   ready for `exists_close3_framed_whitney_disc_of_bdry_fill` (`Close3_03A`).
2. **`close3_replaceCapByMovedPatch4D`**:
   Direct `SmoothCap4D b` analogue of `replaceSphereByMovedPatch4D`: glues the output
   `(t_0, s_0, η, U_P, U_col, f_moved)` of `whitney_move_twoScale_core_full_guides_with_homotopy_4d`
   into `C.thinHalfCollar` inside `φ_2d '' P_G ⊆ ball 0 a` (`a < 1/2`), preserving the outer
   half-collar `{1/2 ≤ ‖u‖ ≤ 1}` **verbatim**, preserving `SmoothCap4D b` regularity everywhere,
   and certifying exact core formulas and local germs inside and outside `φ_2d '' P_G`.
3. **`close3_pair_collar_and_filled_whitney`**:
   Given two smooth caps `B₀, A₀` with an opposite-sign transverse intersection pair `(x_±, y_±)`
   in `ball 0 (1/2)`, finite bad point sets `Z_B, Z_A ⊂ OpenD2`, and an explicit continuous filling
   disc `D_seg` of `whitneySegLoop B₀.disc.core A₀.disc.core x_+ x_- y_+ y_-` avoiding closed
   `K_fill`, routes smooth embedded 2D strips via `exists_disjoint_2d_strips_in_ball`, normalizes
   transverse orientation signs, constructs the collar chart `Φ_col` via
   `exists_whitney_circle_collar_chart_4d`, glues the convex `ball 0 (1/2)` boundary homotopy onto
   `D_seg` via `swarm_glue_disc_and_boundary_homotopy`, and emits a generic framed Whitney disc
   `W : FramedWhitneyDiscOnCollar4D` via `exists_close3_framed_whitney_disc_of_bdry_fill`.
4. **`close3_push_cap_family_off_whitney_lower`**:
   Iteratively applies hot `fig15_9_push_disc_off_whitney_avoiding_upper_4d` across all finitely
   many transverse interior hits of a finite cap family `B_list : Fin m → SmoothCap4D (b_B i)`
   with `W.wCore`, leaving `{1/2 ≤ ‖u‖ ≤ 1}` verbatim, keeping all push supports disjoint from
   `K_avoid` (e.g., all `𝒜`-cap cores away from `parabSheetG`), and yielding updated caps
   `B_list'` with **ZERO** intersections with `W.wCore` on `parabLensInt2D`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

/-! ## Section 1: Continuous `ClosedD2 → parabLens2D` Reparametrization -/

section LensFillParam

/-- Explicit continuous map `ClosedD2 → Euc 2` landing in `parabLens2D` and agreeing verbatim
with `close3ParabLensBdryParam` on `BoundaryS1`. -/
def close3LensFillParam (w : ClosedD2) : Euc 2 :=
  WithLp.toLp 2 ![(w.1 : Euc 2) 0, (w.1 : Euc 2) 1 * Real.sqrt (1 - (w.1 : Euc 2) 0 ^ 2)]

lemma close3LensFillParam_continuous : Continuous close3LensFillParam := by
  have h0 : Continuous (fun w : ClosedD2 => (w.1 : Euc 2) 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val
  have h1 : Continuous (fun w : ClosedD2 => (w.1 : Euc 2) 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun i => by
      fin_cases i
      · exact h0
      · exact h1.mul (((continuous_const : Continuous fun _ : ClosedD2 => (1 : ℝ)).sub (h0.pow 2)).sqrt))

lemma close3LensFillParam_mem (w : ClosedD2) : close3LensFillParam w ∈ parabLens2D := by
  have hsq : (w.1 : Euc 2) 0 ^ 2 + (w.1 : Euc 2) 1 ^ 2 ≤ 1 := by
    have hn : ‖(w.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2
    have h2 : ‖(w.1 : Euc 2)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (w.1 : Euc 2)]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
    simpa [Real.norm_eq_abs, sq_abs] using h2
  have h0_le : |(w.1 : Euc 2) 0| ≤ 1 := by
    have : (w.1 : Euc 2) 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((w.1 : Euc 2) 1)]
    rw [← sq_abs] at this; nlinarith [abs_nonneg ((w.1 : Euc 2) 0)]
  have h1_le : |(w.1 : Euc 2) 1| ≤ Real.sqrt (1 - (w.1 : Euc 2) 0 ^ 2) := by
    rw [← Real.sqrt_sq (abs_nonneg ((w.1 : Euc 2) 1))]
    exact Real.sqrt_le_sqrt (by rw [sq_abs]; linarith)
  have hprod : |(w.1 : Euc 2) 1 * Real.sqrt (1 - (w.1 : Euc 2) 0 ^ 2)| ≤ 1 - (w.1 : Euc 2) 0 ^ 2 := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc |(w.1 : Euc 2) 1| * Real.sqrt (1 - (w.1 : Euc 2) 0 ^ 2)
        ≤ Real.sqrt (1 - (w.1 : Euc 2) 0 ^ 2) * Real.sqrt (1 - (w.1 : Euc 2) 0 ^ 2) :=
          mul_le_mul_of_nonneg_right h1_le (Real.sqrt_nonneg _)
      _ = 1 - (w.1 : Euc 2) 0 ^ 2 :=
          Real.mul_self_sqrt (by nlinarith [sq_nonneg ((w.1 : Euc 2) 1)])
  have hab := abs_le.mp hprod
  refine ⟨by simpa [close3LensFillParam] using h0_le, ?_, ?_⟩
  · change (w.1 : Euc 2) 0 ^ 2 - 1 ≤ (w.1 : Euc 2) 1 * Real.sqrt (1 - (w.1 : Euc 2) 0 ^ 2)
    linarith [hab.1]
  · change (w.1 : Euc 2) 1 * Real.sqrt (1 - (w.1 : Euc 2) 0 ^ 2) ≤ 1 - (w.1 : Euc 2) 0 ^ 2
    linarith [hab.2]

lemma close3LensFillParam_boundary (z : BoundaryS1) :
    close3LensFillParam (boundaryS1ToD2 z) = close3ParabLensBdryParam z := by
  have hsq : (z.1 : Euc 2) 0 ^ 2 + (z.1 : Euc 2) 1 ^ 2 = 1 := by
    have hn := norm_eq_one_of_boundaryS1 z
    have h2 : ‖(z.1 : Euc 2)‖ ^ 2 = 1 := by rw [hn]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
    simpa [Real.norm_eq_abs, sq_abs] using h2
  have h1sq : 1 - (z.1 : Euc 2) 0 ^ 2 = (z.1 : Euc 2) 1 ^ 2 := by linarith
  ext i; fin_cases i
  · rfl
  · change (z.1 : Euc 2) 1 * Real.sqrt (1 - (z.1 : Euc 2) 0 ^ 2) =
      if 0 ≤ (z.1 : Euc 2) 1 then 1 - (z.1 : Euc 2) 0 ^ 2 else (z.1 : Euc 2) 0 ^ 2 - 1
    rw [h1sq, Real.sqrt_sq_eq_abs]
    split_ifs with h1
    · rw [abs_of_nonneg h1]; ring
    · push Not at h1; rw [abs_of_neg h1]; linarith

/-- Convert any continuous map `f : Euc 2 → M` on `parabLens2D` matching `Φ_col ∘ swarmW04LensLift`
on `parabLensBdry2D` into a boundary filling `D_bdry : C(ClosedD2, M)` for `Close3_03A`. -/
theorem close3_lens_to_bdry_fill
    {M : Type} [MetricSpace M] {Φ_col : Euc4 → M} {f : Euc 2 → M}
    (hf_cont : ContinuousOn f parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) :
    ∃ D_bdry : C(ClosedD2, M),
      (∀ z : BoundaryS1, D_bdry (boundaryS1ToD2 z) =
        Φ_col (WithLp.toLp 2 ![(0 : ℝ), (close3ParabLensBdryParam z) 0, (close3ParabLensBdryParam z) 1, 0])) ∧
      Set.range D_bdry ⊆ f '' parabLens2D := by
  refine ⟨⟨fun w => f (close3LensFillParam w),
      hf_cont.comp_continuous close3LensFillParam_continuous close3LensFillParam_mem⟩,
    fun z => ?_, ?_⟩
  · change f (close3LensFillParam (boundaryS1ToD2 z)) = _
    rw [close3LensFillParam_boundary z]
    exact hf_bdry _ (close3ParabLensBdryParam_mem z)
  · rintro _ ⟨w, rfl⟩
    exact ⟨close3LensFillParam w, close3LensFillParam_mem w, rfl⟩

end LensFillParam

/-! ## Section 2: `SmoothCap4D` Interior Patch Replacement Preserving `{1/2 ≤ ‖u‖ ≤ 1}` -/

section CapPatchReplace

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma close3_preparedThinMap_eq_rho {ρ a : ℝ}
    (ha1 : a < 1 / 2) {x v : Euc 2} (hx : ‖x‖ ≤ a) :
    preparedThinMap ρ a (euc2ProdToEuc4 (x, v)) = euc2ProdToEuc4 (x, ρ • v) := by
  rw [preparedThinMap_product_eq_v3,
    thinNormalScale_eq_rho (by linarith : 2 * a < 1) (by linarith)]

private lemma close3_sqR_clamp_norm_lt {v : Euc 2} :
    ‖swarmW04DSqR (11 / 10) (1 / 5) v‖ < 3 / 2 := by
  have hsq := swarmW04D_sqR_normSq_le (by norm_num : (0 : ℝ) < 11 / 10) (by norm_num : (0 : ℝ) < 1 / 5) v
  nlinarith [norm_nonneg (swarmW04DSqR (11 / 10) (1 / 5) v)]

set_option maxHeartbeats 1200000 in
/-- **Smooth `SmoothCap4D` Interior Patch Replacement (`close3_replaceCapByMovedPatch4D`)**:
Glues the moved patch `f_moved` produced by `whitney_move_twoScale_core_full_guides_with_homotopy_4d`
into `C.thinHalfCollar` inside `φ_2d '' P_G ⊆ ball 0 a` (`0 < a < 1/2`), returning a literal
`C' : SmoothCap4D b` that:
1. Agrees **verbatim** with `C.disc.framing` on `{1/2 ≤ ‖u‖ ≤ 1}` (preserving `hMB_collar`!),
2. Equals `f_moved (p, v)` for `p ∈ P_G`, `v ∈ ClosedD2` (at `u = φ_2d p`),
3. Equals `C.disc.core u` for `u ∉ φ_2d '' P_G`,
4. Has `Set.range C'.disc.framing ⊆ Set.range C.disc.framing ∪ S_img`,
5. Has exact local core germs outside `φ_2d '' P_G` and inside `φ_2d '' int(P_G)`. -/
theorem close3_replaceCapByMovedPatch4D
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (φ_2d : Euc 2 ≃ₜ Euc 2)
    (hφ_cd : ContDiff ℝ ∞ φ_2d) (hφ_inv_cd : ContDiff ℝ ∞ φ_2d.symm)
    {a t_0 s_0 η : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2)
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    {U_P U_col : Set (Euc 2)} (hUP_open : IsOpen U_P)
    (hPG_sub_UP : {p : Euc 2 | |p 0| ≤ t_0 ∧ |p 1| ≤ s_0} ⊆ U_P)
    (hUcol_open : IsOpen U_col)
    (hbdy_sub_Ucol : {p : Euc 2 | (|p 0| = t_0 ∧ |p 1| ≤ s_0) ∨ (|p 0| ≤ t_0 ∧ |p 1| = s_0)} ⊆ U_col)
    (hPG_sub_ball : φ_2d '' {p : Euc 2 | |p 0| ≤ t_0 ∧ |p 1| ≤ s_0} ⊆ Metric.ball (0 : Euc 2) a)
    {f_moved : Euc4 → M} {S_img : Set M}
    (hSimg_disjK : Disjoint S_img K)
    (hSimg_disjBdy : Disjoint S_img (Set.range b.map))
    (hfmv_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f_moved
      {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U_P})
    (hfmv_col : ∀ z : Euc4, (euc4ToEuc2Prod z).1 ∈ U_P ∩ U_col →
      f_moved z = C.disc.extMap (euc2ProdToEuc4
        (φ_2d (euc4ToEuc2Prod z).1, η • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2)))
    (hfmv_bij : ∀ z : Euc4, |(euc4ToEuc2Prod z).1 0| ≤ t_0 → |(euc4ToEuc2Prod z).1 1| ≤ s_0 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (f_moved z) ∘ f_moved) z))
    (hfmv_img : ∀ z : Euc4, |(euc4ToEuc2Prod z).1 0| ≤ t_0 → |(euc4ToEuc2Prod z).1 1| ≤ s_0 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → f_moved z ∈ S_img) :
    let P_G : Set (Euc 2) := {p : Euc 2 | |p 0| ≤ t_0 ∧ |p 1| ≤ s_0}
    ∃ C' : SmoothCap4D b,
      (∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ → C'.disc.framing p = C.disc.framing p) ∧
      (∀ p : Euc 2, ∀ hp : p ∈ P_G, ∀ v : ClosedD2,
        C'.disc.framing (⟨φ_2d p, Metric.ball_subset_closedBall
            (Metric.ball_subset_ball (by linarith : a ≤ 1) (hPG_sub_ball ⟨p, hp, rfl⟩))⟩, v) =
          f_moved (euc2ProdToEuc4 (p, v.1))) ∧
      (∀ x : ClosedD2, (x : Euc 2) ∉ φ_2d '' P_G → C'.disc.core x = C.disc.core x) ∧
      Set.range C'.disc.framing ⊆ Set.range C.disc.framing ∪ S_img ∧
      (∀ x : ClosedD2, (x : Euc 2) ∉ φ_2d '' P_G →
        discCoreMap4D C'.disc =ᶠ[𝓝 (x : Euc 2)] discCoreMap4D C.disc) ∧
      (∀ p : Euc 2, |p 0| < t_0 → |p 1| < s_0 →
        discCoreMap4D C'.disc =ᶠ[𝓝 (φ_2d p)]
          fun u => f_moved (euc2ProdToEuc4 (φ_2d.symm u, 0))) := by
  classical
  let P_G : Set (Euc 2) := {p : Euc 2 | |p 0| ≤ t_0 ∧ |p 1| ≤ s_0}
  let P_int : Set (Euc 2) := {p : Euc 2 | |p 0| < t_0 ∧ |p 1| < s_0}
  let A_img : Set (Euc 2) := φ_2d '' P_G
  let C_thin : SmoothCap4D b := C.thinHalfCollar hη0 hη1 ha0 ha1
  let vCl : Euc 2 → Euc 2 := swarmW04DSqR (11 / 10) (1 / 5)
  have hvCl_cd : ContDiff ℝ ∞ vCl := swarmW04D_contDiff_sqR (by norm_num)
  have hvCl_eq : ∀ v : Euc 2, ‖v‖ ≤ 11 / 10 → vCl v = v := fun v hv =>
    swarmW04D_sqR_eq (by norm_num) (by norm_num) hv
  have hvCl_clamp : ∀ v : Euc 2, smoothClamp2DR (3 / 2) (vCl v) = vCl v := fun v =>
    smoothClamp2DR_eq_self (by norm_num) close3_sqR_clamp_norm_lt.le
  have hPG_cl : IsClosed P_G :=
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
  have hAimg_cl : IsClosed A_img := by
    have hEq : A_img = φ_2d.symm ⁻¹' P_G := by
      ext u; simp only [A_img, mem_image, mem_preimage]
      constructor
      · rintro ⟨p, hp, rfl⟩; simpa using hp
      · intro hu; exact ⟨φ_2d.symm u, hu, φ_2d.apply_symm_apply u⟩
    rw [hEq]; exact hPG_cl.preimage φ_2d.symm.continuous
  have hPint_open : IsOpen P_int :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
  let extIn : Euc4 → M := fun z =>
    f_moved (euc2ProdToEuc4 (φ_2d.symm (euc4ToEuc2Prod z).1, vCl (euc4ToEuc2Prod z).2))
  let extOut : Euc4 → M := fun z =>
    C_thin.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, vCl (euc4ToEuc2Prod z).2))
  let extNew : Euc4 → M := fun z =>
    if (euc4ToEuc2Prod z).1 ∈ A_img then extIn z else extOut z
  have hIn_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extIn
      {z : Euc4 | φ_2d.symm (euc4ToEuc2Prod z).1 ∈ U_P} := by
    have harg_cd : ContDiff ℝ ∞ (fun z : Euc4 =>
        euc2ProdToEuc4 (φ_2d.symm (euc4ToEuc2Prod z).1, vCl (euc4ToEuc2Prod z).2)) :=
      euc2ProdToEuc4CLM.contDiff.comp
        ((hφ_inv_cd.comp swarmW04C_contDiff_fst).prodMk (hvCl_cd.comp swarmW04C_contDiff_snd))
    exact hfmv_sm.comp harg_cd.contMDiff.contMDiffOn fun z hz => by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 ∈ U_P
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hz
  have hOut_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extOut :=
    C_thin.disc.contMDiff_extMap.comp
      (euc2ProdToEuc4CLM.contDiff.comp
        (swarmW04C_contDiff_fst.prodMk (hvCl_cd.comp swarmW04C_contDiff_snd))).contMDiff
  have hSeam_eq : ∀ z : Euc4,
      φ_2d.symm (euc4ToEuc2Prod z).1 ∈ U_P ∩ U_col →
      ‖(euc4ToEuc2Prod z).1‖ < a → extIn z = extOut z := by
    intro z hcol ha_lt
    dsimp only [extIn, extOut]
    have h1 := hfmv_col (euc2ProdToEuc4 (φ_2d.symm (euc4ToEuc2Prod z).1, vCl (euc4ToEuc2Prod z).2))
      (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hcol)
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, φ_2d.apply_symm_apply, hvCl_clamp] at h1
    rw [h1]
    change C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, η • vCl (euc4ToEuc2Prod z).2)) =
      C.disc.extMap (preparedThinMap η a (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, vCl (euc4ToEuc2Prod z).2)))
    rw [close3_preparedThinMap_eq_rho ha1 ha_lt.le]
  have hextNew_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extNew := by
    intro z
    by_cases hA : (euc4ToEuc2Prod z).1 ∈ A_img
    · rcases hA with ⟨p, hp, hp_eq⟩
      have hp_symm : φ_2d.symm (euc4ToEuc2Prod z).1 = p := by rw [← hp_eq, φ_2d.symm_apply_apply]
      by_cases hInt : p ∈ P_int
      · let W : Set Euc4 := {w : Euc4 | φ_2d.symm (euc4ToEuc2Prod w).1 ∈ P_int}
        have hWo : IsOpen W := hPint_open.preimage (φ_2d.symm.continuous.comp euc4FstCLM.continuous)
        have hzW : z ∈ W := by change φ_2d.symm (euc4ToEuc2Prod z).1 ∈ P_int; rwa [hp_symm]
        have hev : extNew =ᶠ[𝓝 z] extIn := by
          filter_upwards [hWo.mem_nhds hzW] with w hw
          have hwA : (euc4ToEuc2Prod w).1 ∈ A_img :=
            ⟨φ_2d.symm (euc4ToEuc2Prod w).1, ⟨hw.1.le, hw.2.le⟩, φ_2d.apply_symm_apply _⟩
          dsimp only [extNew]; rw [ite_eq_left hwA]
        have hW_sub : W ⊆ {w : Euc4 | φ_2d.symm (euc4ToEuc2Prod w).1 ∈ U_P} :=
          fun w hw => hPG_sub_UP ⟨hw.1.le, hw.2.le⟩
        exact (hIn_cd.contMDiffAt (Filter.mem_of_superset (hWo.mem_nhds hzW) hW_sub)).congr_of_eventuallyEq hev
      · have hp_bdy : (|p 0| = t_0 ∧ |p 1| ≤ s_0) ∨ (|p 0| ≤ t_0 ∧ |p 1| = s_0) := by
          by_contra hnot
          have h1 : |p 0| ≠ t_0 := fun h => hnot (Or.inl ⟨h, hp.2⟩)
          have h2 : |p 1| ≠ s_0 := fun h => hnot (Or.inr ⟨hp.1, h⟩)
          exact hInt ⟨lt_of_le_of_ne hp.1 h1, lt_of_le_of_ne hp.2 h2⟩
        let W : Set Euc4 :=
          {w : Euc4 | φ_2d.symm (euc4ToEuc2Prod w).1 ∈ U_P ∩ U_col ∧ ‖(euc4ToEuc2Prod w).1‖ < a}
        have hWo : IsOpen W :=
          ((hUP_open.inter hUcol_open).preimage (φ_2d.symm.continuous.comp euc4FstCLM.continuous)).inter
            (isOpen_lt euc4FstCLM.continuous.norm continuous_const)
        have hzW : z ∈ W := ⟨by rw [hp_symm]; exact ⟨hPG_sub_UP hp, hbdy_sub_Ucol hp_bdy⟩,
          mem_ball_zero_iff.mp (hPG_sub_ball ⟨p, hp, hp_eq⟩)⟩
        have hev : extNew =ᶠ[𝓝 z] extOut := by
          filter_upwards [hWo.mem_nhds hzW] with w hw
          dsimp only [extNew]
          split_ifs with hwA
          · exact hSeam_eq w hw.1 hw.2
          · rfl
        exact hOut_cd.contMDiffAt.congr_of_eventuallyEq hev
    · let W : Set Euc4 := {w : Euc4 | (euc4ToEuc2Prod w).1 ∉ A_img}
      have hWo : IsOpen W := hAimg_cl.isOpen_compl.preimage euc4FstCLM.continuous
      have hev : extNew =ᶠ[𝓝 z] extOut := by
        filter_upwards [hWo.mem_nhds hA] with w hw
        dsimp only [extNew]; rw [ite_eq_right hw]
      exact hOut_cd.contMDiffAt.congr_of_eventuallyEq hev
  have hExt_eq_half : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      extNew (handleToEuc4 p) = C.disc.framing p := fun p hp => by
    have hnotA : (p.1 : Euc 2) ∉ A_img := fun h => by
      have hlt : ‖(p.1 : Euc 2)‖ < a := mem_ball_zero_iff.mp (hPG_sub_ball h)
      linarith
    have hv1 : vCl (p.2 : Euc 2) = (p.2 : Euc 2) :=
      hvCl_eq _ ((mem_closedBall_zero_iff.mp p.2.2).trans (by norm_num))
    dsimp only [extNew]
    rw [euc4ToEuc2Prod_handleToEuc4, ite_eq_right hnotA]
    dsimp only [extOut]
    rw [euc4ToEuc2Prod_handleToEuc4, hv1]
    have h1 := C_thin.disc.extMap_eq p
    change C_thin.disc.extMap (handleToEuc4 p) = C.disc.framing p
    rw [h1]
    exact C.thinHalfCollar_eq_of_half hη0 hη1 ha0 ha1 p hp
  have hExt_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (extNew (handleToEuc4 p)) ∘ extNew) (handleToEuc4 p)) := by
    intro p
    let z₀ : Euc4 := handleToEuc4 p
    have hv0 : ‖(euc4ToEuc2Prod z₀).2‖ < 11 / 10 := by
      rw [euc4ToEuc2Prod_handleToEuc4]
      exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp p.2.2) (by norm_num)
    let Wv : Set Euc4 := {w : Euc4 | ‖(euc4ToEuc2Prod w).2‖ < 11 / 10}
    have hWvo : IsOpen Wv := isOpen_lt euc4SndCLM.continuous.norm continuous_const
    by_cases hA : (p.1 : Euc 2) ∈ A_img
    · rcases hA with ⟨q, hq, hq_eq⟩
      have hq_symm : φ_2d.symm (euc4ToEuc2Prod z₀).1 = q := by
        rw [euc4ToEuc2Prod_handleToEuc4, ← hq_eq, φ_2d.symm_apply_apply]
      by_cases hInt : q ∈ P_int
      · let W : Set Euc4 := {w : Euc4 | φ_2d.symm (euc4ToEuc2Prod w).1 ∈ P_int} ∩ Wv
        have hWo : IsOpen W :=
          (hPint_open.preimage (φ_2d.symm.continuous.comp euc4FstCLM.continuous)).inter hWvo
        have hzW : z₀ ∈ W := ⟨by change φ_2d.symm (euc4ToEuc2Prod z₀).1 ∈ P_int; rwa [hq_symm], hv0⟩
        let Φ4 : Euc4 → Euc4 := fun w => euc2ProdToEuc4 (φ_2d.symm (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2)
        let Φ4_inv : Euc4 → Euc4 := fun w => euc2ProdToEuc4 (φ_2d (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2)
        have hΦ4_cd : ContDiff ℝ ∞ Φ4 :=
          euc2ProdToEuc4CLM.contDiff.comp ((hφ_inv_cd.comp swarmW04C_contDiff_fst).prodMk swarmW04C_contDiff_snd)
        have hΦ4inv_cd : ContDiff ℝ ∞ Φ4_inv :=
          euc2ProdToEuc4CLM.contDiff.comp ((hφ_cd.comp swarmW04C_contDiff_fst).prodMk swarmW04C_contDiff_snd)
        have hΦ4_comp : Φ4_inv ∘ Φ4 = id := by
          funext w; dsimp only [Function.comp_def, Φ4, Φ4_inv, id_eq]
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, φ_2d.apply_symm_apply, euc2ProdToEuc4_euc4ToEuc2Prod]
        have hΦ4_bij : Function.Bijective (fderiv ℝ Φ4 z₀) := by
          have hc := fderiv_comp z₀ (hΦ4inv_cd.differentiable (by simp) (Φ4 z₀))
            (hΦ4_cd.differentiable (by simp) z₀)
          rw [hΦ4_comp, fderiv_id] at hc
          have hinj : Function.Injective (fderiv ℝ Φ4 z₀) := fun v₁ v₂ h => by
            have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hc
            have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hc
            simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
            rw [h1, h2, h]
          exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
        have hev : (chartAt Euc4 (extNew z₀) ∘ extNew) =ᶠ[𝓝 z₀]
            (chartAt Euc4 (f_moved (Φ4 z₀)) ∘ (f_moved ∘ Φ4)) := by
          have hval : extNew z₀ = f_moved (Φ4 z₀) := by
            dsimp only [extNew]
            rw [euc4ToEuc2Prod_handleToEuc4, ite_eq_left ⟨q, hq, hq_eq⟩]
            dsimp only [extIn, Φ4]
            rw [hvCl_eq _ hv0.le]
          rw [hval]
          filter_upwards [hWo.mem_nhds hzW] with w hw
          have hwA : (euc4ToEuc2Prod w).1 ∈ A_img :=
            ⟨φ_2d.symm (euc4ToEuc2Prod w).1, ⟨hw.1.1.le, hw.1.2.le⟩, φ_2d.apply_symm_apply _⟩
          change chartAt Euc4 (f_moved (Φ4 z₀)) (extNew w) = chartAt Euc4 (f_moved (Φ4 z₀)) (f_moved (Φ4 w))
          dsimp only [extNew]; rw [ite_eq_left hwA]; dsimp only [extIn, Φ4]; rw [hvCl_eq _ hw.2.le]
        rw [hev.fderiv_eq]
        have hfmv_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f_moved (Φ4 z₀) :=
          hfmv_sm.contMDiffAt ((hUP_open.preimage euc4FstCLM.continuous).mem_nhds (by
            change (euc4ToEuc2Prod (Φ4 z₀)).1 ∈ U_P
            rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq_symm]; exact hPG_sub_UP hq))
        have hbij_fmv : Function.Bijective (fderiv ℝ (chartAt Euc4 (f_moved (Φ4 z₀)) ∘ f_moved) (Φ4 z₀)) :=
          hfmv_bij (Φ4 z₀) (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq_symm]; exact hq.1)
            (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq_symm]; exact hq.2)
            (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2)
        exact swarmW04D_bij_comp hfmv_at hbij_fmv (hΦ4_cd.differentiable (by simp) z₀) hΦ4_bij
      · have hq_bdy : (|q 0| = t_0 ∧ |q 1| ≤ s_0) ∨ (|q 0| ≤ t_0 ∧ |q 1| = s_0) := by
          by_contra hnot
          have h1 : |q 0| ≠ t_0 := fun h => hnot (Or.inl ⟨h, hq.2⟩)
          have h2 : |q 1| ≠ s_0 := fun h => hnot (Or.inr ⟨hq.1, h⟩)
          exact hInt ⟨lt_of_le_of_ne hq.1 h1, lt_of_le_of_ne hq.2 h2⟩
        let W : Set Euc4 :=
          {w : Euc4 | φ_2d.symm (euc4ToEuc2Prod w).1 ∈ U_P ∩ U_col ∧ ‖(euc4ToEuc2Prod w).1‖ < a} ∩ Wv
        have hWo : IsOpen W :=
          (((hUP_open.inter hUcol_open).preimage (φ_2d.symm.continuous.comp euc4FstCLM.continuous)).inter
            (isOpen_lt euc4FstCLM.continuous.norm continuous_const)).inter hWvo
        have hzW : z₀ ∈ W := ⟨⟨by rw [hq_symm]; exact ⟨hPG_sub_UP hq, hbdy_sub_Ucol hq_bdy⟩,
          by rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_ball_zero_iff.mp (hPG_sub_ball ⟨q, hq, hq_eq⟩)⟩, hv0⟩
        have hev : extNew =ᶠ[𝓝 z₀] C_thin.disc.extMap := by
          filter_upwards [hWo.mem_nhds hzW] with w hw
          dsimp only [extNew]
          have hOut_w : extOut w = C_thin.disc.extMap w := by
            dsimp only [extOut]; rw [hvCl_eq _ hw.2.le, euc2ProdToEuc4_euc4ToEuc2Prod]
          split_ifs with hwA
          · exact (hSeam_eq w hw.1.1 hw.1.2).trans hOut_w
          · exact hOut_w
        have hpt : extNew z₀ = C_thin.disc.extMap z₀ := hev.eq_of_nhds
        rw [hpt, (hev.fun_comp (chartAt Euc4 _)).fderiv_eq]
        exact C_thin.bij_fderiv p
    · let W : Set Euc4 := {w : Euc4 | (euc4ToEuc2Prod w).1 ∉ A_img} ∩ Wv
      have hWo : IsOpen W := (hAimg_cl.isOpen_compl.preimage euc4FstCLM.continuous).inter hWvo
      have hzW : z₀ ∈ W := ⟨by change (euc4ToEuc2Prod (handleToEuc4 p)).1 ∉ A_img; rw [euc4ToEuc2Prod_handleToEuc4]; exact hA, hv0⟩
      have hev : extNew =ᶠ[𝓝 z₀] C_thin.disc.extMap := by
        filter_upwards [hWo.mem_nhds hzW] with w hw
        dsimp only [extNew]; rw [ite_eq_right hw.1]; dsimp only [extOut]
        rw [hvCl_eq _ hw.2.le, euc2ProdToEuc4_euc4ToEuc2Prod]
      have hpt : extNew z₀ = C_thin.disc.extMap z₀ := hev.eq_of_nhds
      rw [hpt, (hev.fun_comp (chartAt Euc4 _)).fderiv_eq]
      exact C_thin.bij_fderiv p
  have hRange_sub : Set.range (fun p : StandardHandle => extNew (handleToEuc4 p)) ⊆
      Set.range C.disc.framing ∪ S_img := by
    rintro _ ⟨p, rfl⟩
    have hv1 : vCl (p.2 : Euc 2) = (p.2 : Euc 2) :=
      hvCl_eq _ ((mem_closedBall_zero_iff.mp p.2.2).trans (by norm_num))
    dsimp only [extNew]; rw [euc4ToEuc2Prod_handleToEuc4]
    split_ifs with hA
    · right
      rcases hA with ⟨q, hq, hq_eq⟩
      dsimp only [extIn]
      rw [euc4ToEuc2Prod_handleToEuc4, ← hq_eq, φ_2d.symm_apply_apply, hv1]
      exact hfmv_img (euc2ProdToEuc4 (q, p.2.1))
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq.1)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq.2)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2)
    · left
      dsimp only [extOut]
      rw [euc4ToEuc2Prod_handleToEuc4, hv1]
      change C_thin.disc.extMap (handleToEuc4 p) ∈ _
      rw [C_thin.disc.extMap_eq p]
      exact C.thinHalfCollar_range_subset hη0 hη1 ha0 ha1 ⟨p, rfl⟩
  have hOpen_disj_bdy : Disjoint
      ((fun p : StandardHandle => extNew (handleToEuc4 p)) '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Set.range b.map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp_open, rfl⟩ hb
    have hv1 : vCl (p.2 : Euc 2) = (p.2 : Euc 2) :=
      hvCl_eq _ ((mem_closedBall_zero_iff.mp p.2.2).trans (by norm_num))
    dsimp only [extNew] at hb
    rw [euc4ToEuc2Prod_handleToEuc4] at hb
    split_ifs at hb with hA
    · rcases hA with ⟨q, hq, hq_eq⟩
      dsimp only [extIn] at hb
      rw [euc4ToEuc2Prod_handleToEuc4, ← hq_eq, φ_2d.symm_apply_apply, hv1] at hb
      exact Set.disjoint_left.mp hSimg_disjBdy
        (hfmv_img (euc2ProdToEuc4 (q, p.2.1))
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq.1)
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq.2)
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2))
        hb
    · dsimp only [extOut] at hb
      rw [euc4ToEuc2Prod_handleToEuc4, hv1] at hb
      change C_thin.disc.extMap (handleToEuc4 p) ∈ _ at hb
      rw [C_thin.disc.extMap_eq p] at hb
      exact Set.disjoint_left.mp C_thin.open_disj_bdy ⟨p, hp_open, rfl⟩ hb
  let D_new : CInfFramedDisc b := {
    framing := ⟨fun p => extNew (handleToEuc4 p),
      hextNew_sm.continuous.comp isEmbedding_handleToEuc4.continuous⟩
    agrees_boundary := fun p => by
      change extNew (handleToEuc4 p.1) = b.map p
      rw [hExt_eq_half p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num)]
      exact C.disc.agrees_boundary p
    disjoint_K := (Disjoint.union_left C.disc.disjoint_K hSimg_disjK).mono_left hRange_sub
    locally_injective := locally_injective_of_bij_fderiv_disc hextNew_sm hExt_bij
    extMap := extNew
    contMDiff_extMap := hextNew_sm
    extMap_eq := fun _ => rfl
  }
  let C' : SmoothCap4D b := {
    disc := D_new
    bij_fderiv := hExt_bij
    open_disj_bdy := hOpen_disj_bdy
  }
  refine ⟨C', hExt_eq_half, ?_, ?_, hRange_sub, ?_, ?_⟩
  · intro p hp v
    let x : ClosedD2 := ⟨φ_2d p, Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith : a ≤ 1) (hPG_sub_ball ⟨p, hp, rfl⟩))⟩
    change extNew (handleToEuc4 (x, v)) = f_moved (euc2ProdToEuc4 (p, v.1))
    dsimp only [extNew]
    rw [euc4ToEuc2Prod_handleToEuc4, ite_eq_left ⟨p, hp, rfl⟩]
    dsimp only [extIn]
    rw [euc4ToEuc2Prod_handleToEuc4, hvCl_eq _ ((mem_closedBall_zero_iff.mp v.2).trans (by norm_num))]
    change f_moved (euc2ProdToEuc4 (φ_2d.symm (φ_2d p), v.1)) = _
    rw [φ_2d.symm_apply_apply]
  · intro x hx
    change extNew (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) = C.disc.core x
    dsimp only [extNew]
    rw [euc4ToEuc2Prod_handleToEuc4, ite_eq_right hx]
    dsimp only [extOut]
    rw [euc4ToEuc2Prod_handleToEuc4, hvCl_eq (0 : Euc 2) (by norm_num)]
    change C_thin.disc.extMap (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) = _
    rw [C_thin.disc.extMap_eq]
    exact C.thinHalfCollar_core_eq hη0 hη1 ha0 ha1 x
  · intro x hx
    filter_upwards [hAimg_cl.isOpen_compl.mem_nhds hx] with u hu
    change extNew (euc2ProdToEuc4 (u, 0)) = C.disc.extMap (euc2ProdToEuc4 (u, 0))
    dsimp only [extNew]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, ite_eq_right hu]
    dsimp only [extOut]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hvCl_eq (0 : Euc 2) (by norm_num)]
    change C.disc.extMap (preparedThinMap η a (euc2ProdToEuc4 (u, 0))) = _
    rw [preparedThinMap_product_eq_v3, smul_zero]
  · intro p hp0 hp1
    have hO : IsOpen (φ_2d.symm ⁻¹' P_int) := hPint_open.preimage φ_2d.symm.continuous
    have hp_mem : φ_2d p ∈ φ_2d.symm ⁻¹' P_int := by
      change φ_2d.symm (φ_2d p) ∈ P_int; rw [φ_2d.symm_apply_apply]; exact ⟨hp0, hp1⟩
    filter_upwards [hO.mem_nhds hp_mem] with u hu
    have huA : u ∈ A_img := ⟨φ_2d.symm u, ⟨hu.1.le, hu.2.le⟩, φ_2d.apply_symm_apply u⟩
    change extNew (euc2ProdToEuc4 (u, 0)) = f_moved (euc2ProdToEuc4 (φ_2d.symm u, 0))
    dsimp only [extNew]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, ite_eq_left huA]
    dsimp only [extIn]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hvCl_eq (0 : Euc 2) (by norm_num)]

end CapPatchReplace

/-! ## Section 3: Guided Whitney Collar & Filled Framed Whitney Disc from Opposite-Sign Cap Pair -/

section PairCollarAndWhitney

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma close3_hasControlDiameter_union_two {r : M → HalfLine}
    {ε : ControlRadius} {A B : Set M}
    (hA : HasControlDiameter r (chainControlRadius ε 2 (by omega)) A)
    (hB : HasControlDiameter r (chainControlRadius ε 2 (by omega)) B)
    (hmeet : (A ∩ B).Nonempty) :
    HasControlDiameter r ε (A ∪ B) := by
  obtain ⟨p, hpA, hpB⟩ := hmeet
  refine hasControlDiameter_of_chain (N := 2) (by omega) fun x hx y hy => ?_
  have hhop : ∀ z ∈ A ∪ B, dist (r z) (r p) < chainControlRadius ε 2 (by omega) (r z) ∧
      dist (r p) (r z) < chainControlRadius ε 2 (by omega) (r p) := fun z hz => by
    rcases hz with hzA | hzB
    · exact ⟨hA z hzA p hpA, hA p hpA z hzA⟩
    · exact ⟨hB z hzB p hpB, hB p hpB z hzB⟩
  refine ⟨![x, p, y], rfl, rfl, fun k => ?_⟩
  fin_cases k
  · exact (hhop x hx).1
  · exact (hhop y hy).2

private def close3StripAff (swap : Bool) (flip : Bool) (p : Euc 2) : Euc 2 :=
  if swap then
    WithLp.toLp 2 ![(p 1 + 1) / 2, if flip then -p 0 else p 0]
  else
    WithLp.toLp 2 ![(p 0 + 1) / 2, if flip then -p 1 else p 1]

private def close3StripAffInv (swap : Bool) (flip : Bool) (q : Euc 2) : Euc 2 :=
  if swap then
    WithLp.toLp 2 ![if flip then -q 1 else q 1, 2 * q 0 - 1]
  else
    WithLp.toLp 2 ![2 * q 0 - 1, if flip then -q 1 else q 1]

private lemma close3StripAff_contDiff (swap flip : Bool) : ContDiff ℝ ∞ (close3StripAff swap flip) := by
  unfold close3StripAff
  cases swap <;> cases flip <;>
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_) <;>
    fin_cases i
  all_goals
    first
    | exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.add contDiff_const).div_const 2
    | exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.add contDiff_const).div_const 2
    | exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    | exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    | exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.neg
    | exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg

private lemma close3StripAffInv_contDiff (swap flip : Bool) : ContDiff ℝ ∞ (close3StripAffInv swap flip) := by
  unfold close3StripAffInv
  cases swap <;> cases flip <;>
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_) <;>
    fin_cases i
  all_goals
    first
    | exact (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).sub contDiff_const
    | exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    | exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg

private def close3StripAffHomeo (swap flip : Bool) : Euc 2 ≃ₜ Euc 2 where
  toFun := close3StripAff swap flip
  invFun := close3StripAffInv swap flip
  left_inv := fun p => by
    cases swap <;> cases flip <;> ext i <;> fin_cases i <;> simp [close3StripAff, close3StripAffInv] <;> ring
  right_inv := fun q => by
    cases swap <;> cases flip <;> ext i <;> fin_cases i <;> simp [close3StripAff, close3StripAffInv]
  continuous_toFun := (close3StripAff_contDiff swap flip).continuous
  continuous_invFun := (close3StripAffInv_contDiff swap flip).continuous

private lemma close3_chart_diff_2d {f : Euc 2 → M}
    (hf : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f) (x : Euc 2) :
    DifferentiableAt ℝ (chartAt Euc4 (f x) ∘ f) x :=
  (contMDiffAt_iff_contDiffAt.mp <|
    ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp x
        hf.contMDiffAt).differentiableAt (by simp)

private lemma close3_homeo_bij_fderiv (φ : Euc 2 ≃ₜ Euc 2)
    (hφ : ContDiff ℝ ∞ φ) (hφinv : ContDiff ℝ ∞ φ.symm) (p : Euc 2) :
    Function.Bijective (fderiv ℝ (φ : Euc 2 → Euc 2) p) := by
  have hc := fderiv_comp p (hφinv.differentiable (by simp) (φ p)) (hφ.differentiable (by simp) p)
  have hcomp : (φ.symm : Euc 2 → Euc 2) ∘ (φ : Euc 2 → Euc 2) = id := funext φ.symm_apply_apply
  rw [hcomp, fderiv_id] at hc
  have hinj : Function.Injective (fderiv ℝ (φ : Euc 2 → Euc 2) p) := fun v₁ v₂ h => by
    have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v₁) hc
    have h2 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v₂) hc
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [h1, h2, h]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

set_option maxHeartbeats 2000000 in
/-- **Guided Strip Collar & Filled Framed Whitney Disc (`close3_pair_collar_and_filled_whitney`)**:
Given an opposite-sign transverse pair `(x_pos, y_pos)` (`+1`) and `(x_neg, y_neg)` (`-1`) inside
`ball 0 (1/2)` between `B₀ : SmoothCap4D b_B` and `A₀ : SmoothCap4D b_A`, finite forbidden sets
`Z_B, Z_A`, an open control-small neighborhood `U_amb` of `B₀.core '' ball 0 (1/2) ∪ A₀.core '' ball 0 (1/2)`
disjoint from closed `K_fill`, and an explicit continuous filling disc `D_seg` of
`whitneySegLoop B₀.disc.core A₀.disc.core x_pos x_neg y_pos y_neg` in `M \ K_fill`, constructs:
1. Smooth orientation-normalized strip diffeomorphisms `φ_B, φ_A : Euc 2 ≃ₜ Euc 2` inside `ball 0 (1/2)`
   avoiding `Z_B, Z_A`,
2. Smooth collar chart `Φ_col` on `thickening ρ_c parabLensBdry4D` matching `B₀` on `parabSheetF`
   and `A₀` on `parabSheetG`,
3. A generic framed immersed Whitney disc `W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col`
   transverse to all probes `surf`, avoiding all points `P_pts`, and avoiding all 1D curves `curve`! -/
theorem close3_pair_collar_and_filled_whitney
    (orient : SmoothOrientation4D M)
    {r : M → HalfLine} (hr : Continuous r)
    {δ_loop δ_seg δ_bdry δ_fill δ_1 δ_W : ControlRadius}
    (hδ_loop_bdry2 : ∀ t, δ_loop t ≤ chainControlRadius δ_bdry 2 (by omega) t)
    (hδ_seg_bdry2 : ∀ t, δ_seg t ≤ chainControlRadius δ_bdry 2 (by omega) t)
    (hδ_bdry_fill : ∀ t, δ_bdry t ≤ chainControlRadius δ_fill 2 (by omega) t)
    (hδ_chain1 : ∀ t, δ_fill t ≤ chainControlRadius δ_1 2 (by omega) t)
    (hδ_chain2 : ∀ t, δ_1 t ≤ chainControlRadius δ_W 2 (by omega) t)
    {K_obs K_fill : Set M} (hK_fill : IsClosed K_fill)
    {b_B b_A : FramedDiskBoundary M K_obs}
    (B₀ : SmoothCap4D b_B) (A₀ : SmoothCap4D b_A)
    {x_pos x_neg y_pos y_neg : ClosedD2}
    (hx_pos_half : ‖(x_pos : Euc 2)‖ < 1 / 2) (hx_neg_half : ‖(x_neg : Euc 2)‖ < 1 / 2)
    (hy_pos_half : ‖(y_pos : Euc 2)‖ < 1 / 2) (hy_neg_half : ‖(y_neg : Euc 2)‖ < 1 / 2)
    (hx_ne : x_pos ≠ x_neg) (hy_ne : y_pos ≠ y_neg)
    (hmeet_pos : B₀.disc.core x_pos = A₀.disc.core y_pos)
    (hmeet_neg : B₀.disc.core x_neg = A₀.disc.core y_neg)
    (hsign_pos : manifoldTransverseSign4D orient
      (discCoreMap4D B₀.disc) (discCoreMap4D A₀.disc) x_pos.1 y_pos.1 = 1)
    (hsign_neg : manifoldTransverseSign4D orient
      (discCoreMap4D B₀.disc) (discCoreMap4D A₀.disc) x_neg.1 y_neg.1 = -1)
    {Z_B Z_A : Set (Euc 2)} (hZB_fin : Z_B.Finite) (hZA_fin : Z_A.Finite)
    (hxp_ZB : (x_pos : Euc 2) ∉ Z_B) (hxn_ZB : (x_neg : Euc 2) ∉ Z_B)
    (hyp_ZA : (y_pos : Euc 2) ∉ Z_A) (hyn_ZA : (y_neg : Euc 2) ∉ Z_A)
    (hB_inj : Set.InjOn (discCoreMap4D B₀.disc) (Metric.ball (0 : Euc 2) (1 / 2) \ Z_B))
    (hA_inj : Set.InjOn (discCoreMap4D A₀.disc) (Metric.ball (0 : Euc 2) (1 / 2) \ Z_A))
    (hBA_only : ∀ u ∈ Metric.ball (0 : Euc 2) (1 / 2) \ Z_B,
      ∀ v ∈ Metric.ball (0 : Euc 2) (1 / 2) \ Z_A,
      discCoreMap4D B₀.disc u = discCoreMap4D A₀.disc v →
      (u = x_pos.1 ∧ v = y_pos.1) ∨ (u = x_neg.1 ∧ v = y_neg.1))
    {U_amb : Set M} (hU_amb : IsOpen U_amb)
    (hU_small : HasControlDiameter r δ_loop U_amb)
    (hU_disjK : Disjoint U_amb K_fill)
    (hB_half_U : ∀ u : ClosedD2, ‖(u : Euc 2)‖ < 1 / 2 → B₀.disc.core u ∈ U_amb)
    (hA_half_U : ∀ u : ClosedD2, ‖(u : Euc 2)‖ < 1 / 2 → A₀.disc.core u ∈ U_amb)
    (D_seg : C(ClosedD2, M))
    (hDseg_bdy : ∀ z : BoundaryS1, D_seg (boundaryS1ToD2 z) =
      whitneySegLoop B₀.disc.core A₀.disc.core x_pos x_neg y_pos y_neg hmeet_pos hmeet_neg z)
    (hDseg_disj : Disjoint (Set.range D_seg) K_fill)
    (hDseg_small : HasControlDiameter r δ_seg (Set.range D_seg))
    {B_pr : ℕ} {surf : Fin B_pr → Euc 2 → M}
    (hsurf_sm : ∀ j, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf j))
    {P_pts : Set M} (hP_fin : P_pts.Finite)
    {C_pr : ℕ} {K_c : Fin C_pr → Set (Euc 1)} {curve : Fin C_pr → Euc 1 → M}
    (hKc_cpt : ∀ c, IsCompact (K_c c))
    (hcurve_sm : ∀ c, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curve c)) :
    ∃ (φ_B φ_A : Euc 2 ≃ₜ Euc 2) (δ₀ ρ_c : ℝ) (Φ_col : Euc4 → M)
      (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col),
      0 < δ₀ ∧ δ₀ < 1 / 4 ∧ 0 < ρ_c ∧ ρ_c < δ₀ / 2 ∧
      ContDiff ℝ ∞ φ_B ∧ ContDiff ℝ ∞ φ_B.symm ∧
      ContDiff ℝ ∞ φ_A ∧ ContDiff ℝ ∞ φ_A.symm ∧
      φ_B (WithLp.toLp 2 ![(-1 : ℝ), 0]) = x_neg.1 ∧
      φ_B (WithLp.toLp 2 ![(1 : ℝ), 0]) = x_pos.1 ∧
      φ_A (WithLp.toLp 2 ![(0 : ℝ), -1]) = y_neg.1 ∧
      φ_A (WithLp.toLp 2 ![(0 : ℝ), 1]) = y_pos.1 ∧
      (∀ s t : ℝ, |s| ≤ 1 + δ₀ → |t| ≤ δ₀ →
        φ_B (WithLp.toLp 2 ![s, t]) ∈ Metric.ball (0 : Euc 2) (1 / 2) \ Z_B) ∧
      (∀ t s : ℝ, |s| ≤ 1 + δ₀ → |t| ≤ δ₀ →
        φ_A (WithLp.toLp 2 ![t, s]) ∈ Metric.ball (0 : Euc 2) (1 / 2) \ Z_A) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D) ∧
      Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D) ∧
      (∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z)) ∧
      Φ_col '' Metric.thickening ρ_c parabLensBdry4D ⊆ U_amb ∧
      (∀ s t : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
        Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) =
          discCoreMap4D B₀.disc (φ_B (WithLp.toLp 2 ![s, t]))) ∧
      (∀ t s : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
        Φ_col (parabSheetG (WithLp.toLp 2 ![t, s])) =
          discCoreMap4D A₀.disc (φ_A (WithLp.toLp 2 ![t, s]))) ∧
      (∀ j : Fin B_pr, ∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) (1 - W.ε ^ 2 / 4),
        ∀ u ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 W.wCore (surf j) p u) ∧
      (∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) (1 - W.ε ^ 2 / 4), W.wCore p ∉ P_pts) ∧
      (∀ c : Fin C_pr, ∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) (1 - W.ε ^ 2 / 4),
        ∀ s ∈ K_c c, W.wCore p ≠ curve c s) := by
  classical
  -- Step 1: Route embedded strips in `ball 0 (1/2)` avoiding `Z_B` and `Z_A`.
  obtain ⟨ΦB_raw, εB, KB, hεB0, hεBle, hΦB_cd, hΦB_inv, hΦB_0, hΦB_1, _, hKB_sub, hKB_Z, _, hKB_strip⟩ :=
    exists_disjoint_2d_strips_in_ball (by norm_num : (0 : ℝ) < 1 / 2) 1
      (fun _ => x_neg.1) (fun _ => x_pos.1) hZB_fin
      (fun _ => ⟨mem_ball_zero_iff.mpr hx_neg_half, mem_ball_zero_iff.mpr hx_pos_half⟩)
      (fun _ => ⟨hxn_ZB, hxp_ZB⟩)
      (fun _ _ h => hx_ne (Subtype.ext h.symm))
      (fun i j hij => (hij (Subsingleton.elim i j)).elim)
  obtain ⟨ΦA_raw, εA, KA, hεA0, hεAle, hΦA_cd, hΦA_inv, hΦA_0, hΦA_1, _, hKA_sub, hKA_Z, _, hKA_strip⟩ :=
    exists_disjoint_2d_strips_in_ball (by norm_num : (0 : ℝ) < 1 / 2) 1
      (fun _ => y_neg.1) (fun _ => y_pos.1) hZA_fin
      (fun _ => ⟨mem_ball_zero_iff.mpr hy_neg_half, mem_ball_zero_iff.mpr hy_pos_half⟩)
      (fun _ => ⟨hyn_ZA, hyp_ZA⟩)
      (fun _ _ h => hy_ne (Subtype.ext h.symm))
      (fun i j hij => (hij (Subsingleton.elim i j)).elim)
  -- Normalize orientation sign by flipping the transverse coordinate of `φ_B` if needed.
  let φB_pre : Euc 2 ≃ₜ Euc 2 := (close3StripAffHomeo false false).trans (ΦB_raw 0)
  let φ_A : Euc 2 ≃ₜ Euc 2 := (close3StripAffHomeo true false).trans (ΦA_raw 0)
  have hφBpre_cd : ContDiff ℝ ∞ φB_pre := (hΦB_cd 0).comp (close3StripAff_contDiff false false)
  have hφBpre_inv : ContDiff ℝ ∞ φB_pre.symm := (close3StripAffInv_contDiff false false).comp (hΦB_inv 0)
  have hφA_cd : ContDiff ℝ ∞ φ_A := (hΦA_cd 0).comp (close3StripAff_contDiff true false)
  have hφA_inv : ContDiff ℝ ∞ φ_A.symm := (close3StripAffInv_contDiff true false).comp (hΦA_inv 0)
  obtain ⟨ε_B0, hεB0_pm, hdetB0⟩ := stage3_const_sign_of_regular_plane_map φB_pre hφBpre_cd
    (close3_homeo_bij_fderiv φB_pre hφBpre_cd hφBpre_inv)
  obtain ⟨ε_A0, hεA0_pm, hdetA0⟩ := stage3_const_sign_of_regular_plane_map φ_A hφA_cd
    (close3_homeo_bij_fderiv φ_A hφA_cd hφA_inv)
  let needFlip : Bool := decide (ε_B0 * ε_A0 = -1)
  let φ_B : Euc 2 ≃ₜ Euc 2 := (close3StripAffHomeo false needFlip).trans (ΦB_raw 0)
  have hφB_cd : ContDiff ℝ ∞ φ_B := (hΦB_cd 0).comp (close3StripAff_contDiff false needFlip)
  have hφB_inv : ContDiff ℝ ∞ φ_B.symm := (close3StripAffInv_contDiff false needFlip).comp (hΦB_inv 0)
  have hφB_neg : φ_B (WithLp.toLp 2 ![(-1 : ℝ), 0]) = x_neg.1 := by
    change ΦB_raw 0 (close3StripAff false needFlip (WithLp.toLp 2 ![(-1 : ℝ), 0])) = x_neg.1
    have h0 : close3StripAff false needFlip (WithLp.toLp 2 ![(-1 : ℝ), 0]) = WithLp.toLp 2 ![(0 : ℝ), 0] := by
      cases needFlip <;> ext i <;> fin_cases i <;> norm_num [close3StripAff]
    rw [h0]; exact hΦB_0 0
  have hφB_pos : φ_B (WithLp.toLp 2 ![(1 : ℝ), 0]) = x_pos.1 := by
    change ΦB_raw 0 (close3StripAff false needFlip (WithLp.toLp 2 ![(1 : ℝ), 0])) = x_pos.1
    have h0 : close3StripAff false needFlip (WithLp.toLp 2 ![(1 : ℝ), 0]) = WithLp.toLp 2 ![(1 : ℝ), 0] := by
      cases needFlip <;> ext i <;> fin_cases i <;> norm_num [close3StripAff]
    rw [h0]; exact hΦB_1 0
  have hφA_neg : φ_A (WithLp.toLp 2 ![(0 : ℝ), -1]) = y_neg.1 := by
    change ΦA_raw 0 (close3StripAff true false (WithLp.toLp 2 ![(0 : ℝ), -1])) = y_neg.1
    have h0 : close3StripAff true false (WithLp.toLp 2 ![(0 : ℝ), -1]) = WithLp.toLp 2 ![(0 : ℝ), 0] := by
      ext i; fin_cases i <;> norm_num [close3StripAff]
    rw [h0]; exact hΦA_0 0
  have hφA_pos : φ_A (WithLp.toLp 2 ![(0 : ℝ), 1]) = y_pos.1 := by
    change ΦA_raw 0 (close3StripAff true false (WithLp.toLp 2 ![(0 : ℝ), 1])) = y_pos.1
    have h0 : close3StripAff true false (WithLp.toLp 2 ![(0 : ℝ), 1]) = WithLp.toLp 2 ![(1 : ℝ), 0] := by
      ext i; fin_cases i <;> norm_num [close3StripAff]
    rw [h0]; exact hΦA_1 0
  -- Choose `δ₀ < min (min εB εA) (1/8)` so both strips stay inside `KB 0` and `KA 0` (`⊆ ball 0 (1/2) \ Z`).
  let δ₀ : ℝ := min (min εB εA) (1 / 8)
  have hδ₀0 : 0 < δ₀ := lt_min (lt_min hεB0 hεA0) (by norm_num)
  have hδ₀_lt : δ₀ < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ₀_B : δ₀ ≤ εB := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₀_A : δ₀ ≤ εA := (min_le_left _ _).trans (min_le_right _ _)
  have hStripB_mem : ∀ s t : ℝ, |s| ≤ 1 + δ₀ → |t| ≤ δ₀ →
      φ_B (WithLp.toLp 2 ![s, t]) ∈ Metric.ball (0 : Euc 2) (1 / 2) \ Z_B := by
    intro s t hs ht
    have hst : close3StripAff false needFlip (WithLp.toLp 2 ![s, t]) ∈
        {w : Euc 2 | w 0 ∈ Set.Icc (-εB) (1 + εB) ∧ |w 1| ≤ εB} := by
      have hs' := abs_le.mp hs
      cases needFlip
      · refine ⟨⟨by change -εB ≤ (s + 1) / 2; linarith, by change (s + 1) / 2 ≤ 1 + εB; linarith⟩,
          by simpa [close3StripAff] using ht.trans hδ₀_B⟩
      · refine ⟨⟨by change -εB ≤ (s + 1) / 2; linarith, by change (s + 1) / 2 ≤ 1 + εB; linarith⟩,
          by simpa [close3StripAff, abs_neg] using ht.trans hδ₀_B⟩
    have hK := hKB_strip 0 _ hst.1 hst.2
    exact ⟨hKB_sub 0 hK, Set.disjoint_left.mp (hKB_Z 0) hK⟩
  have hStripA_mem : ∀ t s : ℝ, |s| ≤ 1 + δ₀ → |t| ≤ δ₀ →
      φ_A (WithLp.toLp 2 ![t, s]) ∈ Metric.ball (0 : Euc 2) (1 / 2) \ Z_A := by
    intro t s hs ht
    have hs' := abs_le.mp hs
    have hK := hKA_strip 0 (close3StripAff true false (WithLp.toLp 2 ![t, s]))
      ⟨by change -εA ≤ (s + 1) / 2; linarith, by change (s + 1) / 2 ≤ 1 + εA; linarith⟩
      (by simpa [close3StripAff] using ht.trans hδ₀_A)
    exact ⟨hKA_sub 0 hK, Set.disjoint_left.mp (hKA_Z 0) hK⟩
  -- Step 2: Build 4D strips `f_A` (from `B₀` along `φ_B`) and `f_B` (from `A₀` along `φ_A`).
  let f_A : Euc4 → M := fun z => B₀.disc.extMap (euc2ProdToEuc4 (φ_B (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
  let f_B : Euc4 → M := fun z => A₀.disc.extMap (euc2ProdToEuc4 (φ_A (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
  have hfA_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f_A :=
    B₀.disc.contMDiff_extMap.comp
      (euc2ProdToEuc4CLM.contDiff.comp ((hφB_cd.comp swarmW04C_contDiff_fst).prodMk swarmW04C_contDiff_snd)).contMDiff
  have hfB_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f_B :=
    A₀.disc.contMDiff_extMap.comp
      (euc2ProdToEuc4CLM.contDiff.comp ((hφA_cd.comp swarmW04C_contDiff_fst).prodMk swarmW04C_contDiff_snd)).contMDiff
  have hlift_bij : ∀ (ψ : Euc 2 ≃ₜ Euc 2) (hψ : ContDiff ℝ ∞ ψ) (hψi : ContDiff ℝ ∞ ψ.symm)
      (z : Euc4), Function.Bijective (fderiv ℝ (fun w : Euc4 =>
        euc2ProdToEuc4 (ψ (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2)) z) := by
    intro ψ hψ hψi z
    let F : Euc4 → Euc4 := fun w => euc2ProdToEuc4 (ψ (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2)
    let G : Euc4 → Euc4 := fun w => euc2ProdToEuc4 (ψ.symm (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2)
    have hF : ContDiff ℝ ∞ F := euc2ProdToEuc4CLM.contDiff.comp ((hψ.comp swarmW04C_contDiff_fst).prodMk swarmW04C_contDiff_snd)
    have hG : ContDiff ℝ ∞ G := euc2ProdToEuc4CLM.contDiff.comp ((hψi.comp swarmW04C_contDiff_fst).prodMk swarmW04C_contDiff_snd)
    have hc := fderiv_comp z (hG.differentiable (by simp) (F z)) (hF.differentiable (by simp) z)
    have hFG : G ∘ F = id := funext fun w => by
      dsimp only [Function.comp_def, G, F, id_eq]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, ψ.symm_apply_apply, euc2ProdToEuc4_euc4ToEuc2Prod]
    rw [hFG, fderiv_id] at hc
    have hinj : Function.Injective (fderiv ℝ F z) := fun v₁ v₂ h => by
      have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hc
      have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hc
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [h1, h2, h]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hnorm_v_le1 : ∀ z : Euc4, |z 2| < δ₀ → |z 3| < δ₀ → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := fun z h2 h3 => by
    have hsq : ‖(euc4ToEuc2Prod z).2‖ ^ 2 = |z 2| ^ 2 + |z 3| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; rfl
    nlinarith [abs_nonneg (z 2), abs_nonneg (z 3), norm_nonneg (euc4ToEuc2Prod z).2, h2.trans hδ₀_lt, h3.trans hδ₀_lt]
  have hfA_bij : ∀ z, |z 0| < 1 + δ₀ → |z 1| < δ₀ → |z 2| < δ₀ → |z 3| < δ₀ →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (f_A z) ∘ f_A) z) := by
    intro z h0 h1 h2 h3
    have hmem := (hStripB_mem (z 0) (z 1) h0.le h1.le).1
    have hu1 : ‖φ_B (euc4ToEuc2Prod z).1‖ ≤ 1 := by
      have hEq : (euc4ToEuc2Prod z).1 = WithLp.toLp 2 ![z 0, z 1] := by ext i; fin_cases i <;> rfl
      rw [hEq]; linarith [mem_ball_zero_iff.mp hmem]
    let p : StandardHandle := (⟨φ_B (euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hu1⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr (hnorm_v_le1 z h2 h3)⟩)
    exact swarmW04D_bij_comp B₀.disc.contMDiff_extMap.contMDiffAt (B₀.bij_fderiv p)
      ((euc2ProdToEuc4CLM.contDiff.comp ((hφB_cd.comp swarmW04C_contDiff_fst).prodMk swarmW04C_contDiff_snd)).differentiable (by simp) z)
      (hlift_bij φ_B hφB_cd hφB_inv z)
  have hfB_bij : ∀ z, |z 0| < δ₀ → |z 1| < 1 + δ₀ → |z 2| < δ₀ → |z 3| < δ₀ →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (f_B z) ∘ f_B) z) := by
    intro z h0 h1 h2 h3
    have hmem := (hStripA_mem (z 0) (z 1) h1.le h0.le).1
    have hu1 : ‖φ_A (euc4ToEuc2Prod z).1‖ ≤ 1 := by
      have hEq : (euc4ToEuc2Prod z).1 = WithLp.toLp 2 ![z 0, z 1] := by ext i; fin_cases i <;> rfl
      rw [hEq]; linarith [mem_ball_zero_iff.mp hmem]
    let p : StandardHandle := (⟨φ_A (euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hu1⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr (hnorm_v_le1 z h2 h3)⟩)
    exact swarmW04D_bij_comp A₀.disc.contMDiff_extMap.contMDiffAt (A₀.bij_fderiv p)
      ((euc2ProdToEuc4CLM.contDiff.comp ((hφA_cd.comp swarmW04C_contDiff_fst).prodMk swarmW04C_contDiff_snd)).differentiable (by simp) z)
      (hlift_bij φ_A hφA_cd hφA_inv z)
  have hfA_core_eq : (fun p : Euc 2 => f_A (WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0])) =
      discCoreMap4D B₀.disc ∘ φ_B := by
    funext p; dsimp only [f_A, Function.comp_def, discCoreMap4D]
    congr 1
  have hfB_core_eq : (fun q : Euc 2 => f_B (WithLp.toLp 2 ![q 0, q 1, (0 : ℝ), 0])) =
      discCoreMap4D A₀.disc ∘ φ_A := by
    funext q; dsimp only [f_B, Function.comp_def, discCoreMap4D]
    congr 1
  -- Step 3: Verify normalized transverse intersection signs `+1` at `(1, 0)/(0, 1)` and `-1` at `(-1, 0)/(0, -1)`.
  have hdetB_eq : ∀ p : Euc 2,
      (if 0 < LinearMap.det (fderiv ℝ (φ_B : Euc 2 → Euc 2) p).toLinearMap then (1 : ℤ) else -1) =
        ε_A0 := by
    have hflip_rel : (φ_B : Euc 2 → Euc 2) = (φB_pre : Euc 2 → Euc 2) ∘ (flipEuc2CLE needFlip : Euc 2 → Euc 2) := by
      funext p
      change ΦB_raw 0 (close3StripAff false needFlip p) = ΦB_raw 0 (close3StripAff false false (flipEuc2 needFlip p))
      congr 1; cases needFlip <;> ext i <;> fin_cases i <;> simp [close3StripAff, flipEuc2]
    intro p
    rw [hflip_rel]
    have hchain := fderiv_comp p (hφBpre_cd.differentiable (by simp) (flipEuc2CLE needFlip p))
      (flipEuc2CLE needFlip).differentiableAt
    have hdet_mul : LinearMap.det (fderiv ℝ ((φB_pre : Euc 2 → Euc 2) ∘ (flipEuc2CLE needFlip : Euc 2 → Euc 2)) p).toLinearMap =
        LinearMap.det (fderiv ℝ (φB_pre : Euc 2 → Euc 2) (flipEuc2 needFlip p)).toLinearMap *
          LinearMap.det (fderiv ℝ (flipEuc2CLE needFlip : Euc 2 → Euc 2) p).toLinearMap := by
      rw [hchain]; exact LinearMap.det_comp _ _
    have hdet_fl : LinearMap.det (fderiv ℝ (flipEuc2CLE needFlip : Euc 2 → Euc 2) p).toLinearMap = if needFlip then -1 else 1 := by
      rw [(flipEuc2CLE needFlip).hasFDerivAt.fderiv]
      let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
      cases needFlip <;> simp [B, flipEuc2CLE, flipEuc2, LinearMap.toMatrix_apply]
    set dB : ℝ := LinearMap.det (fderiv ℝ (φB_pre : Euc 2 → Euc 2) (flipEuc2 needFlip p)).toLinearMap
    have hdB_ne : dB ≠ 0 := det_ne_zero_of_bijective_euc2
      (close3_homeo_bij_fderiv φB_pre hφBpre_cd hφBpre_inv (flipEuc2 needFlip p))
    have hdB_sgn : (if 0 < dB then (1 : ℤ) else -1) = ε_B0 := hdetB0 (flipEuc2 needFlip p)
    rw [hdet_mul, hdet_fl]
    rcases hεB0_pm with hB1 | hB1 <;> rcases hεA0_pm with hA1 | hA1
    · have hnf : needFlip = false := by simp [needFlip, hB1, hA1]
      have hpos : 0 < dB := by
        by_contra hle; push Not at hle
        rw [ite_eq_right (not_lt.mpr hle)] at hdB_sgn; omega
      rw [hnf, hA1, ite_eq_right (by decide : ¬ false = true), mul_one, ite_eq_left hpos]
    · have hnf : needFlip = true := by simp [needFlip, hB1, hA1]
      have hpos : 0 < dB := by
        by_contra hle; push Not at hle
        rw [ite_eq_right (not_lt.mpr hle)] at hdB_sgn; omega
      rw [hnf, hA1, ite_eq_left rfl, ite_eq_right (show ¬ (0 : ℝ) < dB * -1 by linarith)]
    · have hnf : needFlip = true := by simp [needFlip, hB1, hA1]
      have hneg : dB < 0 := by
        rcases lt_or_gt_of_ne hdB_ne with hlt | hgt
        · exact hlt
        · rw [ite_eq_left hgt] at hdB_sgn; omega
      rw [hnf, hA1, ite_eq_left rfl, ite_eq_left (show (0 : ℝ) < dB * -1 by linarith)]
    · have hnf : needFlip = false := by simp [needFlip, hB1, hA1]
      have hneg : dB < 0 := by
        rcases lt_or_gt_of_ne hdB_ne with hlt | hgt
        · exact hlt
        · rw [ite_eq_left hgt] at hdB_sgn; omega
      rw [hnf, hA1, ite_eq_right (by decide : ¬ false = true), mul_one, ite_eq_right (not_lt.mpr hneg.le)]
  have hBcore_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D B₀.disc) :=
    B₀.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hAcore_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D A₀.disc) :=
    A₀.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hsign_trans : ∀ (p q : Euc 2),
      discCoreMap4D B₀.disc (φ_B p) = discCoreMap4D A₀.disc (φ_A q) →
      manifoldTransverseSign4D orient (discCoreMap4D B₀.disc ∘ φ_B) (discCoreMap4D A₀.disc ∘ φ_A) p q =
        manifoldTransverseSign4D orient (discCoreMap4D B₀.disc) (discCoreMap4D A₀.disc) (φ_B p) (φ_A q) := by
    intro p q heq
    rw [manifoldTransverseSign4D_comp_diffeo_left orient (close3_chart_diff_2d hBcore_sm (φ_B p))
        (hφB_cd.differentiable (by simp) p)
        (det_ne_zero_of_bijective_euc2 (close3_homeo_bij_fderiv φ_B hφB_cd hφB_inv p)),
      hdetB_eq p]
    have hsw1 : manifoldTransverseSign4D orient (discCoreMap4D B₀.disc) (discCoreMap4D A₀.disc ∘ φ_A) (φ_B p) q =
        manifoldTransverseSign4D orient (discCoreMap4D A₀.disc ∘ φ_A) (discCoreMap4D B₀.disc) q (φ_B p) :=
      (manifoldTransverseSign4D_swap orient (show discCoreMap4D B₀.disc (φ_B p) = (discCoreMap4D A₀.disc ∘ φ_A) q from heq)).symm
    rw [hsw1, manifoldTransverseSign4D_comp_diffeo_left orient (close3_chart_diff_2d hAcore_sm (φ_A q))
        (hφA_cd.differentiable (by simp) q)
        (det_ne_zero_of_bijective_euc2 (close3_homeo_bij_fderiv φ_A hφA_cd hφA_inv q)),
      hdetA0 q, manifoldTransverseSign4D_swap orient heq]
    rcases hεA0_pm with hA | hA <;> simp [hA]
  -- Step 4: Build smooth collar chart `Φ_col` via `exists_whitney_circle_collar_chart_4d`.
  have hmeet_neg4 : f_A (WithLp.toLp 2 ![(-1 : ℝ), 0, 0, 0]) = f_B (WithLp.toLp 2 ![(0 : ℝ), -1, 0, 0]) := by
    have h1 : f_A (WithLp.toLp 2 ![(-1 : ℝ), 0, 0, 0]) = discCoreMap4D B₀.disc (φ_B (WithLp.toLp 2 ![(-1 : ℝ), 0])) :=
      congrFun hfA_core_eq (WithLp.toLp 2 ![(-1 : ℝ), 0])
    have h2 : f_B (WithLp.toLp 2 ![(0 : ℝ), -1, 0, 0]) = discCoreMap4D A₀.disc (φ_A (WithLp.toLp 2 ![(0 : ℝ), -1])) :=
      congrFun hfB_core_eq (WithLp.toLp 2 ![(0 : ℝ), -1])
    rw [h1, h2, hφB_neg, hφA_neg, discCoreMap4D_eq_core, discCoreMap4D_eq_core]
    exact hmeet_neg
  have hmeet_pos4 : f_A (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]) = f_B (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) := by
    have h1 : f_A (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]) = discCoreMap4D B₀.disc (φ_B (WithLp.toLp 2 ![(1 : ℝ), 0])) :=
      congrFun hfA_core_eq (WithLp.toLp 2 ![(1 : ℝ), 0])
    have h2 : f_B (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) = discCoreMap4D A₀.disc (φ_A (WithLp.toLp 2 ![(0 : ℝ), 1])) :=
      congrFun hfB_core_eq (WithLp.toLp 2 ![(0 : ℝ), 1])
    rw [h1, h2, hφB_pos, hφA_pos, discCoreMap4D_eq_core, discCoreMap4D_eq_core]
    exact hmeet_pos
  obtain ⟨ρ_c, Φ_col, hρc0, hρc_lt, hΦ_sm, hΦ_inj, hΦ_bij, hΦ_U, hΦ_F, hΦ_G⟩ :=
    exists_whitney_circle_collar_chart_4d orient hU_amb hδ₀0 hδ₀_lt
      hfA_sm.contMDiffOn hfB_sm.contMDiffOn hfA_bij hfB_bij hmeet_neg4 hmeet_pos4
      (fun s₁ hs₁ s₂ hs₂ hEq => by
        dsimp only at hEq
        have h1 : f_A (WithLp.toLp 2 ![s₁, (0 : ℝ), 0, 0]) = discCoreMap4D B₀.disc (φ_B (WithLp.toLp 2 ![s₁, 0])) :=
          congrFun hfA_core_eq (WithLp.toLp 2 ![s₁, 0])
        have h2 : f_A (WithLp.toLp 2 ![s₂, (0 : ℝ), 0, 0]) = discCoreMap4D B₀.disc (φ_B (WithLp.toLp 2 ![s₂, 0])) :=
          congrFun hfA_core_eq (WithLp.toLp 2 ![s₂, 0])
        rw [h1, h2] at hEq
        have hφeq := hB_inj
          (hStripB_mem s₁ 0 (by rw [abs_le]; constructor <;> linarith [hs₁.1, hs₁.2, hδ₀0]) (by simp [hδ₀0.le]))
          (hStripB_mem s₂ 0 (by rw [abs_le]; constructor <;> linarith [hs₂.1, hs₂.2, hδ₀0]) (by simp [hδ₀0.le]))
          hEq
        simpa using congrArg (fun p : Euc 2 => p 0) (φ_B.injective hφeq))
      (fun s₁ hs₁ s₂ hs₂ hEq => by
        dsimp only at hEq
        have h1 : f_B (WithLp.toLp 2 ![(0 : ℝ), s₁, 0, 0]) = discCoreMap4D A₀.disc (φ_A (WithLp.toLp 2 ![0, s₁])) :=
          congrFun hfB_core_eq (WithLp.toLp 2 ![0, s₁])
        have h2 : f_B (WithLp.toLp 2 ![(0 : ℝ), s₂, 0, 0]) = discCoreMap4D A₀.disc (φ_A (WithLp.toLp 2 ![0, s₂])) :=
          congrFun hfB_core_eq (WithLp.toLp 2 ![0, s₂])
        rw [h1, h2] at hEq
        have hφeq := hA_inj
          (hStripA_mem 0 s₁ (by rw [abs_le]; constructor <;> linarith [hs₁.1, hs₁.2, hδ₀0]) (by simp [hδ₀0.le]))
          (hStripA_mem 0 s₂ (by rw [abs_le]; constructor <;> linarith [hs₂.1, hs₂.2, hδ₀0]) (by simp [hδ₀0.le]))
          hEq
        simpa using congrArg (fun p : Euc 2 => p 1) (φ_A.injective hφeq))
      (fun s₁ hs₁ s₂ hs₂ hEq => by
        have h1 : f_A (WithLp.toLp 2 ![s₁, (0 : ℝ), 0, 0]) = discCoreMap4D B₀.disc (φ_B (WithLp.toLp 2 ![s₁, 0])) :=
          congrFun hfA_core_eq (WithLp.toLp 2 ![s₁, 0])
        have h2 : f_B (WithLp.toLp 2 ![(0 : ℝ), s₂, 0, 0]) = discCoreMap4D A₀.disc (φ_A (WithLp.toLp 2 ![0, s₂])) :=
          congrFun hfB_core_eq (WithLp.toLp 2 ![0, s₂])
        rw [h1, h2] at hEq
        rcases hBA_only _
            (hStripB_mem s₁ 0 (by rw [abs_le]; constructor <;> linarith [hs₁.1, hs₁.2, hδ₀0]) (by simp [hδ₀0.le]))
            _
            (hStripA_mem 0 s₂ (by rw [abs_le]; constructor <;> linarith [hs₂.1, hs₂.2, hδ₀0]) (by simp [hδ₀0.le]))
            hEq with ⟨hB, hA⟩ | ⟨hB, hA⟩
        · right
          rw [← hφB_pos] at hB; rw [← hφA_pos] at hA
          exact ⟨by simpa using congrArg (fun p : Euc 2 => p 0) (φ_B.injective hB),
            by simpa using congrArg (fun p : Euc 2 => p 1) (φ_A.injective hA)⟩
        · left
          rw [← hφB_neg] at hB; rw [← hφA_neg] at hA
          exact ⟨by simpa using congrArg (fun p : Euc 2 => p 0) (φ_B.injective hB),
            by simpa using congrArg (fun p : Euc 2 => p 1) (φ_A.injective hA)⟩)
      (fun s hs => by
        have h1 : f_A (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0]) = discCoreMap4D B₀.disc (φ_B (WithLp.toLp 2 ![s, 0])) :=
          congrFun hfA_core_eq (WithLp.toLp 2 ![s, 0])
        rw [h1]
        have hm := mem_ball_zero_iff.mp (hStripB_mem s 0 (by rw [abs_le]; constructor <;> linarith [hs.1, hs.2, hδ₀0]) (by simp [hδ₀0.le])).1
        let u : ClosedD2 := ⟨φ_B (WithLp.toLp 2 ![s, 0]), mem_closedBall_zero_iff.mpr (by linarith)⟩
        rw [discCoreMap4D_eq_core B₀.disc u]; exact hB_half_U u hm)
      (fun s hs => by
        have h1 : f_B (WithLp.toLp 2 ![(0 : ℝ), s, 0, 0]) = discCoreMap4D A₀.disc (φ_A (WithLp.toLp 2 ![0, s])) :=
          congrFun hfB_core_eq (WithLp.toLp 2 ![0, s])
        rw [h1]
        have hm := mem_ball_zero_iff.mp (hStripA_mem 0 s (by rw [abs_le]; constructor <;> linarith [hs.1, hs.2, hδ₀0]) (by simp [hδ₀0.le])).1
        let v : ClosedD2 := ⟨φ_A (WithLp.toLp 2 ![0, s]), mem_closedBall_zero_iff.mpr (by linarith)⟩
        rw [discCoreMap4D_eq_core A₀.disc v]; exact hA_half_U v hm)
      (by
        rw [hfA_core_eq, hfB_core_eq, hsign_trans _ _ (by rw [hφB_pos, hφA_pos, discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hmeet_pos),
          hφB_pos, hφA_pos]; exact hsign_pos)
      (by
        rw [hfA_core_eq, hfB_core_eq, hsign_trans _ _ (by rw [hφB_neg, hφA_neg, discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hmeet_neg),
          hφB_neg, hφA_neg]; exact hsign_neg)
  -- Step 5: Build convex-in-`ball 0 (1/2)` boundary homotopy from `Φ_col ∘ close3ParabLensBdryParam`
  -- to `whitneySegLoop B₀.disc.core A₀.disc.core x_pos x_neg y_pos y_neg`, glue onto `D_seg`, and invoke `Close3_03A`!
  -- Note: `close3ParabLensBdryParam z` has `y ≥ 0` on the UPPER arc (`parabSheetG`, i.e., `A₀`) and
  -- `y < 0` on the LOWER arc (`parabSheetF`, i.e., `B₀`), whereas `whitneySegLoop B₀ A₀` has `z 1 ≥ 0` on `B₀`
  -- and `z 1 < 0` on `A₀`! So compose `D_seg` with the reflection `z ↦ (z 0, -z 1)` first!
  let refl2 : ClosedD2 → ClosedD2 := fun w =>
    ⟨WithLp.toLp 2 ![(w.1 : Euc 2) 0, -(w.1 : Euc 2) 1], by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖(WithLp.toLp 2 ![(w.1 : Euc 2) 0, -(w.1 : Euc 2) 1] : Euc 2)‖ ^ 2 = ‖(w.1 : Euc 2)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [Real.norm_eq_abs]
      have hn : ‖(w.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(w.1 : Euc 2) 0, -(w.1 : Euc 2) 1] : Euc 2), norm_nonneg (w.1 : Euc 2)]⟩
  have hrefl2_cont : Continuous refl2 := by
    refine Continuous.subtype_mk ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i => by
        fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val
        · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val).neg)) _
  let D_seg_r : C(ClosedD2, M) := ⟨fun w => D_seg (refl2 w), D_seg.continuous.comp hrefl2_cont⟩
  have hDsegr_sub : Set.range D_seg_r ⊆ Set.range D_seg := by
    rintro _ ⟨w, rfl⟩; exact ⟨refl2 w, rfl⟩
  let γ_col : C(BoundaryS1, M) :=
    ⟨fun z => Φ_col (WithLp.toLp 2 ![(0 : ℝ), (close3ParabLensBdryParam z) 0, (close3ParabLensBdryParam z) 1, 0]),
      hΦ_sm.continuousOn.comp_continuous
        ((EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => by
          fin_cases i
          · exact continuous_const
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val
          · change Continuous (fun z => (close3ParabLensBdryParam z) 1)
            exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp close3ParabLensBdryParam_continuous
          · exact continuous_const))
        (fun z => Metric.self_subset_thickening hρc0 _
          ⟨rfl, rfl, (close3ParabLensBdryParam_mem z).1, (close3ParabLensBdryParam_mem z).2⟩)⟩
  let H_hom_fun : unitInterval × BoundaryS1 → M := fun p =>
    let s : ℝ := p.1
    let z : BoundaryS1 := p.2
    let x0 : ℝ := (z.1 : Euc 2) 0
    let tseg : ℝ := (1 - x0) / 2
    if 0 ≤ (z.1 : Euc 2) 1 then
      discCoreMap4D A₀.disc ((1 - s) • φ_A (WithLp.toLp 2 ![0, x0]) +
        s • ((1 - tseg) • y_pos.1 + tseg • y_neg.1))
    else
      discCoreMap4D B₀.disc ((1 - s) • φ_B (WithLp.toLp 2 ![x0, 0]) +
        s • ((1 - tseg) • x_pos.1 + tseg • x_neg.1))
  have hHhom_cont : Continuous H_hom_fun := by
    let S₁ : Set (unitInterval × BoundaryS1) := {p | 0 ≤ (p.2.1 : Euc 2) 1}
    let S₂ : Set (unitInterval × BoundaryS1) := {p | (p.2.1 : Euc 2) 1 ≤ 0}
    have hz0_c : Continuous (fun p : unitInterval × BoundaryS1 => (p.2.1 : Euc 2) 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_snd)
    have hz1_c : Continuous (fun p : unitInterval × BoundaryS1 => (p.2.1 : Euc 2) 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_snd)
    have hs_c : Continuous (fun p : unitInterval × BoundaryS1 => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hS₁ : IsClosed S₁ := isClosed_le continuous_const hz1_c
    have hS₂ : IsClosed S₂ := isClosed_le hz1_c continuous_const
    have htop_c : Continuous (fun p : unitInterval × BoundaryS1 =>
        discCoreMap4D A₀.disc ((1 - (p.1 : ℝ)) • φ_A (WithLp.toLp 2 ![0, (p.2.1 : Euc 2) 0]) +
          (p.1 : ℝ) • ((1 - (1 - (p.2.1 : Euc 2) 0) / 2) • y_pos.1 + ((1 - (p.2.1 : Euc 2) 0) / 2) • y_neg.1))) :=
      hAcore_sm.continuous.comp
        (((continuous_const.sub hs_c).smul
            (φ_A.continuous.comp ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
              (continuous_pi fun i => by fin_cases i <;> [exact continuous_const; exact hz0_c])))).add
          (hs_c.smul
            (((continuous_const.sub ((continuous_const.sub hz0_c).div_const 2)).smul continuous_const).add
              (((continuous_const.sub hz0_c).div_const 2).smul continuous_const))))
    have hbot_c : Continuous (fun p : unitInterval × BoundaryS1 =>
        discCoreMap4D B₀.disc ((1 - (p.1 : ℝ)) • φ_B (WithLp.toLp 2 ![(p.2.1 : Euc 2) 0, 0]) +
          (p.1 : ℝ) • ((1 - (1 - (p.2.1 : Euc 2) 0) / 2) • x_pos.1 + ((1 - (p.2.1 : Euc 2) 0) / 2) • x_neg.1))) :=
      hBcore_sm.continuous.comp
        (((continuous_const.sub hs_c).smul
            (φ_B.continuous.comp ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
              (continuous_pi fun i => by fin_cases i <;> [exact hz0_c; exact continuous_const])))).add
          (hs_c.smul
            (((continuous_const.sub ((continuous_const.sub hz0_c).div_const 2)).smul continuous_const).add
              (((continuous_const.sub hz0_c).div_const 2).smul continuous_const))))
    have hcov : S₁ ∪ S₂ = Set.univ := by
      ext p; simp only [S₁, S₂, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hS₁ hS₂
    · exact htop_c.continuousOn.congr fun p hp => by
        dsimp only [H_hom_fun]
        have hp' : 0 ≤ (p.2.1 : Euc 2) 1 := hp
        rw [ite_eq_left hp']
    · exact hbot_c.continuousOn.congr fun p hp => by
        dsimp only [H_hom_fun]
        by_cases h1 : 0 ≤ (p.2.1 : Euc 2) 1
        · rw [ite_eq_left h1]
          have hz1_0 : (p.2.1 : Euc 2) 1 = 0 := le_antisymm hp h1
          have hsq : (p.2.1 : Euc 2) 0 ^ 2 + (p.2.1 : Euc 2) 1 ^ 2 = 1 := by
            have hn := norm_eq_one_of_boundaryS1 p.2
            have h2 : ‖(p.2.1 : Euc 2)‖ ^ 2 = 1 := by rw [hn]; norm_num
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
            simpa [Real.norm_eq_abs, sq_abs] using h2
          rw [hz1_0] at hsq
          have h0sq : (p.2.1 : Euc 2) 0 ^ 2 = 1 := by linarith
          rcases sq_eq_one_iff.mp h0sq with hx1 | hx1
          · simp only [hx1, sub_self, zero_div, sub_zero, one_smul, zero_smul, add_zero, hφA_pos, hφB_pos]
            have h1s : (1 - (p.1 : ℝ)) • y_pos.1 + (p.1 : ℝ) • y_pos.1 = y_pos.1 := by
              rw [← add_smul, sub_add_cancel, one_smul]
            have h2s : (1 - (p.1 : ℝ)) • x_pos.1 + (p.1 : ℝ) • x_pos.1 = x_pos.1 := by
              rw [← add_smul, sub_add_cancel, one_smul]
            rw [h1s, h2s, discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hmeet_pos.symm
          · simp only [hx1, sub_neg_eq_add, show (1 + 1 : ℝ) / 2 = 1 by norm_num, sub_self,
              zero_smul, one_smul, zero_add, hφA_neg, hφB_neg]
            have h1s : (1 - (p.1 : ℝ)) • y_neg.1 + (p.1 : ℝ) • y_neg.1 = y_neg.1 := by
              rw [← add_smul, sub_add_cancel, one_smul]
            have h2s : (1 - (p.1 : ℝ)) • x_neg.1 + (p.1 : ℝ) • x_neg.1 = x_neg.1 := by
              rw [← add_smul, sub_add_cancel, one_smul]
            rw [h1s, h2s, discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hmeet_neg.symm
        · rw [ite_eq_right h1]
  let H_hom : C(unitInterval × BoundaryS1, M) := ⟨H_hom_fun, hHhom_cont⟩
  have hH0 : ∀ z : BoundaryS1, H_hom (0, z) = γ_col z := by
    intro z
    have hx0_abs : |(z.1 : Euc 2) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 z] using PiLp.norm_apply_le (z.1 : Euc 2) (0 : Fin 2)
    change H_hom_fun (0, z) = Φ_col (WithLp.toLp 2 ![(0 : ℝ), (close3ParabLensBdryParam z) 0, (close3ParabLensBdryParam z) 1, 0])
    dsimp only [H_hom_fun]
    split_ifs with hz1
    · simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      have hG := hΦ_G 0 ((z.1 : Euc 2) 0) (by linarith) (by simp; positivity)
      have hpb : parabSheetG (WithLp.toLp 2 ![(0 : ℝ), (z.1 : Euc 2) 0]) =
          WithLp.toLp 2 ![(0 : ℝ), (close3ParabLensBdryParam z) 0, (close3ParabLensBdryParam z) 1, 0] := by
        ext i; fin_cases i <;> simp [parabSheetG, close3ParabLensBdryParam, hz1]
      rw [← hpb, hG]
      exact (congrFun hfB_core_eq (WithLp.toLp 2 ![0, (z.1 : Euc 2) 0])).symm
    · simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      have hF := hΦ_F ((z.1 : Euc 2) 0) 0 (by linarith) (by simp; positivity)
      have hpb : parabSheetF (WithLp.toLp 2 ![(z.1 : Euc 2) 0, (0 : ℝ)]) =
          WithLp.toLp 2 ![(0 : ℝ), (close3ParabLensBdryParam z) 0, (close3ParabLensBdryParam z) 1, 0] := by
        ext i; fin_cases i <;> simp [parabSheetF, close3ParabLensBdryParam, hz1]
      rw [← hpb, hF]
      exact (congrFun hfA_core_eq (WithLp.toLp 2 ![(z.1 : Euc 2) 0, 0])).symm
  have hH1 : ∀ z : BoundaryS1, H_hom (1, z) = D_seg_r (boundaryS1ToD2 z) := by
    intro z
    let zr : BoundaryS1 := ⟨(refl2 (boundaryS1ToD2 z)).1, by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖(WithLp.toLp 2 ![(z.1 : Euc 2) 0, -(z.1 : Euc 2) 1] : Euc 2)‖ ^ 2 = ‖(z.1 : Euc 2)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [Real.norm_eq_abs]
      rw [norm_eq_one_of_boundaryS1 z] at hsq
      change ‖(WithLp.toLp 2 ![(z.1 : Euc 2) 0, -(z.1 : Euc 2) 1] : Euc 2)‖ = 1
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(z.1 : Euc 2) 0, -(z.1 : Euc 2) 1] : Euc 2)]⟩
    have hD_eq : D_seg_r (boundaryS1ToD2 z) =
        whitneySegLoop B₀.disc.core A₀.disc.core x_pos x_neg y_pos y_neg hmeet_pos hmeet_neg zr := by
      change D_seg (boundaryS1ToD2 zr) = _
      exact hDseg_bdy zr
    rw [hD_eq]
    have hx0_abs : |(z.1 : Euc 2) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 z] using PiLp.norm_apply_le (z.1 : Euc 2) (0 : Fin 2)
    have ht0 : 0 ≤ (1 - (z.1 : Euc 2) 0) / 2 := by linarith [(abs_le.mp hx0_abs).2]
    have ht1 : (1 - (z.1 : Euc 2) 0) / 2 ≤ 1 := by linarith [(abs_le.mp hx0_abs).1]
    have hzr0 : (zr.1 : Euc 2) 0 = (z.1 : Euc 2) 0 := rfl
    have hzr1 : (zr.1 : Euc 2) 1 = -(z.1 : Euc 2) 1 := rfl
    change H_hom_fun (1, z) = _
    dsimp only [H_hom_fun, whitneySegLoop, ContinuousMap.coe_mk]
    simp only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add, hzr0, hzr1]
    by_cases hz1 : 0 ≤ (z.1 : Euc 2) 1
    · rw [ite_eq_left hz1]
      by_cases hz1_0 : (z.1 : Euc 2) 1 = 0
      · have hsq : (z.1 : Euc 2) 0 ^ 2 + (z.1 : Euc 2) 1 ^ 2 = 1 := by
          have hn := norm_eq_one_of_boundaryS1 z
          have h2 : ‖(z.1 : Euc 2)‖ ^ 2 = 1 := by rw [hn]; norm_num
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
          simpa [Real.norm_eq_abs, sq_abs] using h2
        rw [hz1_0] at hsq
        have h0sq : (z.1 : Euc 2) 0 ^ 2 = 1 := by linarith
        rw [ite_eq_left (by linarith : (0 : ℝ) ≤ -(z.1 : Euc 2) 1)]
        rcases sq_eq_one_iff.mp h0sq with hx1 | hx1
        · simp only [hx1, closedD2Seg, sub_self, zero_div, sub_zero, one_smul, zero_smul, add_zero]
          rw [discCoreMap4D_eq_core]; exact hmeet_pos.symm
        · simp only [hx1, closedD2Seg, sub_neg_eq_add, show (1 + 1 : ℝ) / 2 = 1 by norm_num,
            sub_self, zero_smul, one_smul, zero_add]
          rw [discCoreMap4D_eq_core]; exact hmeet_neg.symm
      · have hneg : ¬ (0 : ℝ) ≤ -(z.1 : Euc 2) 1 := by linarith [lt_of_le_of_ne hz1 (Ne.symm hz1_0)]
        rw [ite_eq_right hneg]
        exact discCoreMap4D_eq_core A₀.disc (closedD2Seg y_pos y_neg ((1 - (z.1 : Euc 2) 0) / 2) ht0 ht1)
    · rw [ite_eq_right hz1, ite_eq_left (by linarith)]
      exact discCoreMap4D_eq_core B₀.disc (closedD2Seg x_pos x_neg ((1 - (z.1 : Euc 2) 0) / 2) ht0 ht1)
  have hHhom_sub_U : Set.range H_hom ⊆ U_amb := by
    rintro _ ⟨⟨s, z⟩, rfl⟩
    have hx0_abs : |(z.1 : Euc 2) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 z] using PiLp.norm_apply_le (z.1 : Euc 2) (0 : Fin 2)
    have ht0 : 0 ≤ (1 - (z.1 : Euc 2) 0) / 2 := by linarith [(abs_le.mp hx0_abs).2]
    have ht1 : (1 - (z.1 : Euc 2) 0) / 2 ≤ 1 := by linarith [(abs_le.mp hx0_abs).1]
    have hs0 : 0 ≤ (s : ℝ) := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have hconv : ∀ (t a b c : ℝ), 0 ≤ t → t ≤ 1 → a < c → b < c →
        (1 - t) * a + t * b < (1 - t) * c + t * c := fun t a b c ht0' ht1' ha hb => by
      by_cases ht : t = 0
      · rw [ht]; linarith
      · nlinarith [lt_of_le_of_ne ht0' (Ne.symm ht)]
    change H_hom_fun (s, z) ∈ U_amb
    dsimp only [H_hom_fun]
    split_ifs with hz1
    · have h1 : ‖φ_A (WithLp.toLp 2 ![0, (z.1 : Euc 2) 0])‖ < 1 / 2 :=
        mem_ball_zero_iff.mp (hStripA_mem 0 ((z.1 : Euc 2) 0) (by linarith) (by simp [hδ₀0.le])).1
      have h2 : ‖(1 - (1 - (z.1 : Euc 2) 0) / 2) • y_pos.1 + ((1 - (z.1 : Euc 2) 0) / 2) • y_neg.1‖ < 1 / 2 := by
        calc _ ≤ ‖(1 - (1 - (z.1 : Euc 2) 0) / 2) • y_pos.1‖ + ‖((1 - (z.1 : Euc 2) 0) / 2) • y_neg.1‖ := norm_add_le _ _
          _ = (1 - (1 - (z.1 : Euc 2) 0) / 2) * ‖y_pos.1‖ + ((1 - (z.1 : Euc 2) 0) / 2) * ‖y_neg.1‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
          _ < (1 - (1 - (z.1 : Euc 2) 0) / 2) * (1 / 2) + ((1 - (z.1 : Euc 2) 0) / 2) * (1 / 2) :=
              hconv _ _ _ _ ht0 ht1 hy_pos_half hy_neg_half
          _ = 1 / 2 := by ring
      have h3 : ‖(1 - (s : ℝ)) • φ_A (WithLp.toLp 2 ![0, (z.1 : Euc 2) 0]) +
          (s : ℝ) • ((1 - (1 - (z.1 : Euc 2) 0) / 2) • y_pos.1 + ((1 - (z.1 : Euc 2) 0) / 2) • y_neg.1)‖ < 1 / 2 := by
        calc _ ≤ ‖(1 - (s : ℝ)) • φ_A (WithLp.toLp 2 ![0, (z.1 : Euc 2) 0])‖ +
              ‖(s : ℝ) • ((1 - (1 - (z.1 : Euc 2) 0) / 2) • y_pos.1 + ((1 - (z.1 : Euc 2) 0) / 2) • y_neg.1)‖ := norm_add_le _ _
          _ = (1 - (s : ℝ)) * ‖φ_A (WithLp.toLp 2 ![0, (z.1 : Euc 2) 0])‖ +
              (s : ℝ) * ‖(1 - (1 - (z.1 : Euc 2) 0) / 2) • y_pos.1 + ((1 - (z.1 : Euc 2) 0) / 2) • y_neg.1‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0]
          _ < (1 - (s : ℝ)) * (1 / 2) + (s : ℝ) * (1 / 2) := hconv _ _ _ _ hs0 hs1 h1 h2
          _ = 1 / 2 := by ring
      let v : ClosedD2 := ⟨_, mem_closedBall_zero_iff.mpr (by linarith)⟩
      rw [discCoreMap4D_eq_core A₀.disc v]; exact hA_half_U v h3
    · have h1 : ‖φ_B (WithLp.toLp 2 ![(z.1 : Euc 2) 0, 0])‖ < 1 / 2 :=
        mem_ball_zero_iff.mp (hStripB_mem ((z.1 : Euc 2) 0) 0 (by linarith) (by simp [hδ₀0.le])).1
      have h2 : ‖(1 - (1 - (z.1 : Euc 2) 0) / 2) • x_pos.1 + ((1 - (z.1 : Euc 2) 0) / 2) • x_neg.1‖ < 1 / 2 := by
        calc _ ≤ ‖(1 - (1 - (z.1 : Euc 2) 0) / 2) • x_pos.1‖ + ‖((1 - (z.1 : Euc 2) 0) / 2) • x_neg.1‖ := norm_add_le _ _
          _ = (1 - (1 - (z.1 : Euc 2) 0) / 2) * ‖x_pos.1‖ + ((1 - (z.1 : Euc 2) 0) / 2) * ‖x_neg.1‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
          _ < (1 - (1 - (z.1 : Euc 2) 0) / 2) * (1 / 2) + ((1 - (z.1 : Euc 2) 0) / 2) * (1 / 2) :=
              hconv _ _ _ _ ht0 ht1 hx_pos_half hx_neg_half
          _ = 1 / 2 := by ring
      have h3 : ‖(1 - (s : ℝ)) • φ_B (WithLp.toLp 2 ![(z.1 : Euc 2) 0, 0]) +
          (s : ℝ) • ((1 - (1 - (z.1 : Euc 2) 0) / 2) • x_pos.1 + ((1 - (z.1 : Euc 2) 0) / 2) • x_neg.1)‖ < 1 / 2 := by
        calc _ ≤ ‖(1 - (s : ℝ)) • φ_B (WithLp.toLp 2 ![(z.1 : Euc 2) 0, 0])‖ +
              ‖(s : ℝ) • ((1 - (1 - (z.1 : Euc 2) 0) / 2) • x_pos.1 + ((1 - (z.1 : Euc 2) 0) / 2) • x_neg.1)‖ := norm_add_le _ _
          _ = (1 - (s : ℝ)) * ‖φ_B (WithLp.toLp 2 ![(z.1 : Euc 2) 0, 0])‖ +
              (s : ℝ) * ‖(1 - (1 - (z.1 : Euc 2) 0) / 2) • x_pos.1 + ((1 - (z.1 : Euc 2) 0) / 2) • x_neg.1‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0]
          _ < (1 - (s : ℝ)) * (1 / 2) + (s : ℝ) * (1 / 2) := hconv _ _ _ _ hs0 hs1 h1 h2
          _ = 1 / 2 := by ring
      let u : ClosedD2 := ⟨_, mem_closedBall_zero_iff.mpr (by linarith)⟩
      rw [discCoreMap4D_eq_core B₀.disc u]; exact hB_half_U u h3
  obtain ⟨D_bdry, hDbdry_bdy, hDbdry_sub⟩ := swarm_glue_disc_and_boundary_homotopy D_seg_r γ_col H_hom hH0 hH1
  have hDbdry_rng : Set.range D_bdry ⊆ Set.range D_seg ∪ U_amb := by
    rintro _ ⟨w, rfl⟩
    rcases hDbdry_sub w with h1 | h2
    · exact Or.inl (hDsegr_sub h1)
    · exact Or.inr (hHhom_sub_U h2)
  have hDbdry_disj : Disjoint (Set.range D_bdry) K_fill :=
    (Disjoint.union_left hDseg_disj hU_disjK).mono_left hDbdry_rng
  have hDbdry_small : HasControlDiameter r δ_bdry (Set.range D_bdry) := by
    let z0 : BoundaryS1 := ⟨EuclideanSpace.single 0 (1 : ℝ), by rw [mem_sphere_zero_iff_norm]; simp⟩
    have hmeet : (Set.range D_seg ∩ U_amb).Nonempty :=
      ⟨D_seg_r (boundaryS1ToD2 z0), hDsegr_sub ⟨boundaryS1ToD2 z0, rfl⟩,
        hHhom_sub_U ⟨(1, z0), hH1 z0⟩⟩
    exact (close3_hasControlDiameter_union_two
      (hasControlDiameter_mono_radius hδ_seg_bdry2 hDseg_small)
      (hasControlDiameter_mono_radius hδ_loop_bdry2 hU_small) hmeet).mono hDbdry_rng
  have hδ_loop_bdry : ∀ t, δ_loop t ≤ δ_bdry t := fun t =>
    (hδ_loop_bdry2 t).trans (chainControlRadius_le_self δ_bdry (by omega) t)
  have hδ_loop_fill : ∀ t, δ_loop t ≤ δ_fill t := fun t =>
    (hδ_loop_bdry t).trans ((hδ_bdry_fill t).trans (chainControlRadius_le_self δ_fill (by omega) t))
  obtain ⟨W, hW_surf, hW_pts, hW_cur⟩ :=
    exists_close3_framed_whitney_disc_of_bdry_fill hr hδ_loop_bdry hδ_bdry_fill hδ_loop_fill hδ_chain1 hδ_chain2
      hK_fill hρc0 (by linarith) hΦ_sm hΦ_inj hΦ_bij (hU_small.mono hΦ_U) (hU_disjK.mono_left hΦ_U)
      hsurf_sm hP_fin hKc_cpt hcurve_sm D_bdry hDbdry_bdy hDbdry_disj hDbdry_small
  exact ⟨φ_B, φ_A, δ₀, ρ_c, Φ_col, W, hδ₀0, hδ₀_lt, hρc0, hρc_lt,
    hφB_cd, hφB_inv, hφA_cd, hφA_inv, hφB_neg, hφB_pos, hφA_neg, hφA_pos,
    hStripB_mem, hStripA_mem, hΦ_sm, hΦ_inj, hΦ_bij, hΦ_U,
    fun s t hs ht => (hΦ_F s t hs ht).trans (congrFun hfA_core_eq (WithLp.toLp 2 ![s, t])),
    fun t s hs ht => (hΦ_G t s hs ht).trans (congrFun hfB_core_eq (WithLp.toLp 2 ![t, s])),
    hW_surf, hW_pts, hW_cur⟩

end PairCollarAndWhitney

/-! ## Section 4: Lower Fig. 15.9 Multi-Hit Push-Off of a Cap Family Off a Framed Whitney Disc -/

section PushCapFamilyOffWhitney

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 1200000 in
/-- **Single-Cap Multi-Hit Fig. 15.9 Push-Off (`close3_push_one_cap_off_whitney_lower`)**:
Iteratively applies hot `fig15_9_push_disc_off_whitney_avoiding_upper_4d` across all finitely many
transverse interior hits of a single cap `D : SmoothCap4D b_D` with `W.wCore`, leaving
`{1/2 ≤ ‖u‖ ≤ 1}` AND any closed protected parameter set `P_keep ⊆ ClosedD2` (such as the
`parabSheetF` collar strip when `D` is the bottom sheet!) **100% untouched**, keeping all edits
inside `U_nbhd ∩ W.Ψ_W '' thickening W.r_W parabLens4D`, avoiding `K_avoid` (e.g., all `𝒜`-caps
away from `parabSheetG`), and removing **100%** of intersections between `D'` and `W.wCore` on
`parabLensInt2D`! -/
theorem close3_push_one_cap_off_whitney_lower
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill K_D : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (orient : SmoothOrientation4D M)
    {b_D : FramedDiskBoundary M K_D} (D : SmoothCap4D b_D)
    (hKD_cl : IsClosed K_D)
    {Z_W : Set (Euc 2)} (hZ_fin : Z_W.Finite)
    (hKD_disj_W : ∀ p ∈ parabLens2D, W.wCore p ∈ K_D → p ∈ Z_W)
    {K_avoid : Set M} (hK_cl : IsClosed K_avoid)
    (hBdy_sub_K : Set.range b_D.map ⊆ K_avoid)
    (hK_disj_W : ∀ p ∈ parabLens2D, p 1 < 1 - p 0 ^ 2 → W.wCore p ∈ K_avoid → p ∈ Z_W)
    (hF_disj_W : ∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
      W.wCore p = Φ_col (parabSheetF q) → p ∈ Z_W)
    {U_nbhd : Set M} (hU_open : IsOpen U_nbhd)
    (hU_cov_W : ∀ p ∈ parabLens2D, p 1 < 1 - p 0 ^ 2 → p ∉ Z_W → W.wCore p ∈ U_nbhd)
    {P_keep : Set (Euc 2)} (hPkeep_cl : IsClosed P_keep)
    (hPkeep_disj_hits : ∀ u : ClosedD2, u.1 ∈ P_keep → ∀ p ∈ parabLensInt2D, D.disc.core u ≠ W.wCore p)
    (hHits_fin : {u : ClosedD2 | ∃ p ∈ parabLensInt2D, D.disc.core u = W.wCore p}.Finite)
    (hHits_good : ∀ u : ClosedD2, ∀ p ∈ parabLensInt2D, D.disc.core u = W.wCore p →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ p ∉ Z_W ∧
      (∀ p' ∈ parabLens2D, p' ≠ p → W.wCore p' ≠ W.wCore p) ∧
      (∀ u' : ClosedD2, D.disc.core u' = W.wCore p → u' = u) ∧
      IsManifoldTransverseAt 4 W.wCore (discCoreMap4D D.disc) p u.1) :
    ∃ D' : SmoothCap4D b_D,
      (∀ u : ClosedD2, 1 / 2 ≤ ‖(u : Euc 2)‖ → D'.disc.core u = D.disc.core u) ∧
      (∀ u : ClosedD2, u.1 ∈ P_keep → D'.disc.core u = D.disc.core u) ∧
      (∀ u : ClosedD2, D'.disc.core u = D.disc.core u ∨
        (D.disc.core u ∈ U_nbhd ∧ D'.disc.core u ∈ U_nbhd ∧
         D'.disc.core u ∉ K_avoid ∧ D'.disc.core u ∈ W.Ψ_W '' Metric.thickening W.r_W parabLens4D)) ∧
      Set.range D'.disc.framing ⊆ Set.range D.disc.framing ∪
        ((U_nbhd \ K_avoid) ∩ (W.Ψ_W '' Metric.thickening W.r_W parabLens4D)) ∧
      (∀ p ∈ parabLensInt2D, ∀ u : ClosedD2, D'.disc.core u ≠ W.wCore p) := by
  classical
  let E_box : Set M := (U_nbhd \ K_avoid) ∩ (W.Ψ_W '' Metric.thickening W.r_W parabLens4D)
  suffices hInd : ∀ n : ℕ, ∀ (D : SmoothCap4D b_D),
      (∀ u : ClosedD2, u.1 ∈ P_keep → ∀ p ∈ parabLensInt2D, D.disc.core u ≠ W.wCore p) →
      ∀ (hfin : {u : ClosedD2 | ∃ p ∈ parabLensInt2D, D.disc.core u = W.wCore p}.Finite),
      hfin.toFinset.card ≤ n →
      (∀ u : ClosedD2, ∀ p ∈ parabLensInt2D, D.disc.core u = W.wCore p →
        ‖(u : Euc 2)‖ < 1 / 2 ∧ p ∉ Z_W ∧
        (∀ p' ∈ parabLens2D, p' ≠ p → W.wCore p' ≠ W.wCore p) ∧
        (∀ u' : ClosedD2, D.disc.core u' = W.wCore p → u' = u) ∧
        IsManifoldTransverseAt 4 W.wCore (discCoreMap4D D.disc) p u.1) →
      ∃ D' : SmoothCap4D b_D,
        (∀ u : ClosedD2, 1 / 2 ≤ ‖(u : Euc 2)‖ → D'.disc.core u = D.disc.core u) ∧
        (∀ u : ClosedD2, u.1 ∈ P_keep → D'.disc.core u = D.disc.core u) ∧
        (∀ u : ClosedD2, D'.disc.core u = D.disc.core u ∨
          (D.disc.core u ∈ U_nbhd ∧ D'.disc.core u ∈ E_box)) ∧
        Set.range D'.disc.framing ⊆ Set.range D.disc.framing ∪ E_box ∧
        (∀ p ∈ parabLensInt2D, ∀ u : ClosedD2, D'.disc.core u ≠ W.wCore p) by
    obtain ⟨D', h1, h2, h3, h4, h5⟩ :=
      hInd hHits_fin.toFinset.card D hPkeep_disj_hits hHits_fin le_rfl hHits_good
    exact ⟨D', h1, h2, fun u => (h3 u).imp id fun ⟨hU, ⟨hU', hK'⟩, hW'⟩ => ⟨hU, hU', hK', hW'⟩, h4, h5⟩
  intro n
  induction n with
  | zero =>
    intro D _ hfin hcard _
    have hempty : ∀ p ∈ parabLensInt2D, ∀ u : ClosedD2, D.disc.core u ≠ W.wCore p := by
      intro p hp u hEq
      have hpos : 0 < hfin.toFinset.card := Finset.card_pos.mpr ⟨u, hfin.mem_toFinset.mpr ⟨p, hp, hEq⟩⟩
      omega
    exact ⟨D, fun _ _ => rfl, fun _ _ => rfl, fun _ => Or.inl rfl, Set.subset_union_left, hempty⟩
  | succ n ih =>
    intro D hPkeep hfin hcard hgood
    by_cases hne : hfin.toFinset.Nonempty
    · obtain ⟨u₀, hu₀_mem⟩ := hne
      obtain ⟨p₀, hp₀_int, hEq₀⟩ := hfin.mem_toFinset.mp hu₀_mem
      obtain ⟨hu₀_half, hp₀_Z, hp₀_nodp, hu₀_uniq, htr₀⟩ := hgood u₀ p₀ hp₀_int hEq₀
      let OtherHits : Set (Euc 2) :=
        (fun u : ClosedD2 => (u : Euc 2)) '' ({u : ClosedD2 | ∃ p ∈ parabLensInt2D, D.disc.core u = W.wCore p} \ {u₀})
      have hOther_cl : IsClosed OtherHits := ((hfin.subset Set.sdiff_subset).image _).isClosed
      let BadU : Set (Euc 2) := P_keep ∪ OtherHits ∪ {x : Euc 2 | 1 / 2 ≤ ‖x‖}
      have hBadU_cl : IsClosed BadU :=
        (hPkeep_cl.union hOther_cl).union (isClosed_le continuous_const continuous_norm)
      have hu₀_not_Bad : u₀.1 ∉ BadU := by
        rintro ((hP | ⟨u', ⟨_, hne'⟩, hu'⟩) | hhalf)
        · exact hPkeep u₀ hP p₀ hp₀_int hEq₀
        · exact hne' (Subtype.ext hu')
        · change (1 / 2 : ℝ) ≤ ‖(u₀ : Euc 2)‖ at hhalf; linarith
      obtain ⟨r_b, hrb0, hrb_sub⟩ := Metric.isOpen_iff.mp hBadU_cl.isOpen_compl u₀.1 hu₀_not_Bad
      let a_th : ℝ := (‖(u₀ : Euc 2)‖ + 1 / 2) / 2
      have hath0 : 0 < a_th := by dsimp [a_th]; linarith [norm_nonneg (u₀ : Euc 2)]
      have hath1 : a_th < 1 / 2 := by dsimp [a_th]; linarith
      let r_u0 : ℝ := min (r_b / 4) ((a_th - ‖(u₀ : Euc 2)‖) / 4)
      have hru0_pos : 0 < r_u0 := lt_min (by positivity) (by dsimp [a_th]; linarith)
      have hBall0_notBad : ∀ x ∈ Metric.closedBall u₀.1 (2 * r_u0), x ∉ BadU := fun x hx =>
        hrb_sub (Metric.closedBall_subset_ball (by have : r_u0 ≤ r_b / 4 := min_le_left _ _; linarith) hx)
      have hBall0_a : ∀ x ∈ Metric.closedBall u₀.1 (2 * r_u0), ‖x‖ < a_th := fun x hx => by
        have hd : ‖x - u₀.1‖ ≤ 2 * r_u0 := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hx
        have htri := norm_add_le (x - u₀.1) u₀.1
        rw [sub_add_cancel] at htri
        have hle : r_u0 ≤ (a_th - ‖(u₀ : Euc 2)‖) / 4 := min_le_right _ _
        dsimp [a_th] at hle ⊢
        linarith
      have hBall0_open : Metric.closedBall u₀.1 (2 * r_u0) ⊆ OpenD2 := fun x hx =>
        mem_ball_zero_iff.mpr (lt_trans (hBall0_a x hx) (by linarith))
      have hDcore_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D.disc) :=
        D.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
      obtain ⟨r_u, Ψ_q, K_supp, _, _, _, _, hru_pos, hru_le, hΨ_sm, hΨ_symm_sm,
          hKsupp_cpt, hKsupp_U, hKsupp_disj_all, hKsupp_W, hΨ_out, hKsupp_half, hdisj_W, _⟩ :=
        exists_fig15_9_lower_diffeo_avoiding_upper_4d W hρc0 hρc1 hΦ_inj orient hp₀_int hp₀_nodp
          hDcore_sm ((discCoreMap4D_eq_core D.disc u₀).trans hEq₀).symm htr₀
          hZ_fin hp₀_Z (hK_cl.union hKD_cl)
          (fun p hp hbelow hmem => hmem.elim (hK_disj_W p hp hbelow) (hKD_disj_W p hp))
          hF_disj_W hU_open hU_cov_W hru0_pos
      have hKsupp_disjK : Disjoint K_supp K_avoid := Disjoint.mono_right Set.subset_union_left hKsupp_disj_all
      have hKsupp_disjKD : Disjoint K_supp K_D := Disjoint.mono_right Set.subset_union_right hKsupp_disj_all
      have hBall_sub : Metric.closedBall u₀.1 (2 * r_u) ⊆ OpenD2 :=
        (Metric.closedBall_subset_closedBall (by linarith)).trans hBall0_open
      have hAnn_avoid : ∀ u : Euc 2, r_u / 2 ≤ ‖u - u₀.1‖ → ‖u - u₀.1‖ ≤ r_u →
          D.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ K_supp := by
        intro u h1 h2 hmem
        have hlt := Metric.mem_ball.mp (hKsupp_half u (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])) hmem)
        rw [dist_eq_norm] at hlt; linarith
      obtain ⟨D1_raw, hD1_core, hD1_outF, hD1_rng, hD1_int, hD1_bij⟩ :=
        replaceDiscByGlobalDiffeoOnBall D.disc D.bij_fderiv hru_pos hBall_sub Ψ_q hΨ_sm hΨ_symm_sm
          hKsupp_cpt.isClosed (fun y hy => (hΨ_out y hy).1) hKsupp_disjKD hAnn_avoid
      -- Thin `D1_raw` inside `{‖u‖ ≤ a_th}` via `preparedThinMap (1/2) a_th` so `open_disj_bdy` holds cleanly!
      let T_th : Euc4 → Euc4 := preparedThinMap (1 / 2) a_th
      have hTth_cd : ContDiff ℝ ∞ T_th :=
        (contDiff_affDisc4DInv 0 2).comp
          ((contDiff_thinNormalMap4D (by linarith : 0 < 2 * a_th) (by linarith : 2 * a_th < 1)).comp
            (contDiff_affDisc4D 0 2))
      have hTth_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ T_th z) := fun z => by
        have hA := (contDiff_affDisc4D 0 2).differentiable (by simp)
        have hB := (contDiff_thinNormalMap4D (ρ := 1 / 2) (by linarith : 0 < 2 * a_th) (by linarith : 2 * a_th < 1)).differentiable (by simp)
        have hC := (contDiff_affDisc4DInv 0 2).differentiable (by simp)
        change Function.Bijective (fderiv ℝ (affDisc4DInv 0 2 ∘ (thinNormalMap4D (1 / 2) (2 * a_th) ∘ affDisc4D 0 2)) z)
        rw [fderiv_comp z (hC _) ((hB.comp hA) z), fderiv_comp z (hB _) (hA z)]
        exact (affDisc4DInv_bijective_fderiv 0 (by norm_num : (2 : ℝ) ≠ 0) _).comp
          ((thinNormalMap4D_bijective_fderiv (by norm_num) (by norm_num) (by linarith) (by linarith) _).comp
            (affDisc4D_bijective_fderiv 0 (by norm_num : (2 : ℝ) ≠ 0) _))
      let mapH : StandardHandle → StandardHandle := fun p =>
        let s : ℝ := thinNormalScale (1 / 2) (2 * a_th) (2 * ‖(p.1 : Euc 2)‖)
        (p.1, ⟨s • p.2.1, by
          have hs0 : 0 ≤ s := le_trans (by norm_num) (thinNormalScale_bounds (by norm_num) _).1
          have hs1 : s ≤ 1 := (thinNormalScale_bounds (by norm_num) _).2
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
          nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
      have hmapH_eq : ∀ p : StandardHandle, T_th (handleToEuc4 p) = handleToEuc4 (mapH p) := fun p => by
        change preparedThinMap (1 / 2) a_th (euc2ProdToEuc4 (p.1.1, p.2.1)) = _
        rw [preparedThinMap_product_eq_v3]; rfl
      have hD1th_ext_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (D1_raw.extMap ∘ T_th) :=
        D1_raw.contMDiff_extMap.comp hTth_cd.contMDiff
      have hD1th_bij : ∀ p : StandardHandle, Function.Bijective
          (fderiv ℝ (chartAt Euc4 ((D1_raw.extMap ∘ T_th) (handleToEuc4 p)) ∘ (D1_raw.extMap ∘ T_th)) (handleToEuc4 p)) := fun p => by
        have hcomp : chartAt Euc4 ((D1_raw.extMap ∘ T_th) (handleToEuc4 p)) ∘ (D1_raw.extMap ∘ T_th) =
            (chartAt Euc4 (D1_raw.extMap (T_th (handleToEuc4 p))) ∘ D1_raw.extMap) ∘ T_th := rfl
        have hbijC : Function.Bijective
            (fderiv ℝ (chartAt Euc4 (D1_raw.extMap (T_th (handleToEuc4 p))) ∘ D1_raw.extMap) (T_th (handleToEuc4 p))) := by
          rw [hmapH_eq p]; exact hD1_bij (mapH p)
        exact swarmW04D_bij_comp D1_raw.contMDiff_extMap.contMDiffAt hbijC (hTth_cd.differentiable (by simp) _) (hTth_bij _)
      let D1_disc : CInfFramedDisc b_D := {
        framing := ⟨fun p => (D1_raw.extMap ∘ T_th) (handleToEuc4 p),
          hD1th_ext_sm.continuous.comp isEmbedding_handleToEuc4.continuous⟩
        agrees_boundary := fun p => by
          change D1_raw.extMap (T_th (handleToEuc4 p.1)) = b_D.map p
          rw [hmapH_eq p.1, D1_raw.extMap_eq]
          have hmp : mapH p.1 = p.1 := Prod.ext rfl (Subtype.ext (by
            change thinNormalScale (1 / 2) (2 * a_th) (2 * ‖(p.1.1 : Euc 2)‖) • p.1.2.1 = p.1.2.1
            rw [mem_sphere_zero_iff_norm.mp p.2, thinNormalScale_eq_one (by linarith) (by linarith), one_smul]))
          rw [hmp]; exact D1_raw.agrees_boundary p
        disjoint_K := D1_raw.disjoint_K.mono_left (by
          rintro _ ⟨p, rfl⟩; change D1_raw.extMap (T_th (handleToEuc4 p)) ∈ _
          rw [hmapH_eq p, D1_raw.extMap_eq]; exact ⟨mapH p, rfl⟩)
        locally_injective := locally_injective_of_bij_fderiv_disc hD1th_ext_sm hD1th_bij
        extMap := D1_raw.extMap ∘ T_th
        contMDiff_extMap := hD1th_ext_sm
        extMap_eq := fun _ => rfl
      }
      have hD1_open_bdy : Disjoint
          (D1_disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) (Set.range b_D.map) := by
        rw [Set.disjoint_left]
        rintro _ ⟨p, hp_open, rfl⟩ hb
        change D1_raw.extMap (T_th (handleToEuc4 p)) ∈ _ at hb
        rw [hmapH_eq p, D1_raw.extMap_eq] at hb
        by_cases hdist : 2 * r_u ≤ ‖(p.1 : Euc 2) - u₀.1‖
        · rw [hD1_outF (mapH p) hdist] at hb
          exact Set.disjoint_left.mp D.open_disj_bdy ⟨mapH p, hp_open, rfl⟩ hb
        · push Not at hdist
          have hp_a : ‖(p.1 : Euc 2)‖ < a_th := hBall0_a p.1.1
            (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith))
          have hmp_int : mapH p ∈ handleInterior := by
            refine ⟨hp_open, mem_ball_zero_iff.mpr ?_⟩
            change ‖thinNormalScale (1 / 2) (2 * a_th) (2 * ‖(p.1 : Euc 2)‖) • (p.2 : Euc 2)‖ < 1
            rw [thinNormalScale_eq_rho (by linarith) (by linarith), norm_smul,
              Real.norm_of_nonneg (by norm_num)]
            nlinarith [mem_closedBall_zero_iff.mp p.2.2]
          rcases hD1_int ⟨mapH p, hmp_int, rfl⟩ with ⟨q, hq_int, hq_eq⟩ | hK
          · exact Set.disjoint_left.mp D.open_disj_bdy ⟨q, hq_int.1, hq_eq⟩ hb
          · exact Set.disjoint_left.mp hKsupp_disjK hK (hBdy_sub_K hb)
      let D1 : SmoothCap4D b_D := ⟨D1_disc, hD1th_bij, hD1_open_bdy⟩
      have hD1_core_eq : ∀ x : ClosedD2, D1.disc.core x = D1_raw.core x := fun x => by
        change D1_raw.extMap (T_th (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩))) =
          D1_raw.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [hmapH_eq, D1_raw.extMap_eq]
        have hmp0 : mapH (x, ⟨0, mem_closedBall_self zero_le_one⟩) = (x, ⟨0, mem_closedBall_self zero_le_one⟩) :=
          Prod.ext rfl (Subtype.ext (by change _ • (0 : Euc 2) = 0; exact smul_zero _))
        rw [hmp0]
      have hD1_core_out : ∀ x : ClosedD2, r_u ≤ ‖(x : Euc 2) - u₀.1‖ → D1.disc.core x = D.disc.core x := fun x hx => by
        rw [hD1_core_eq x, hD1_core x, ite_eq_right (not_lt.mpr hx)]
      have hD1_core_in : ∀ x : ClosedD2, ‖(x : Euc 2) - u₀.1‖ ≤ r_u → D1.disc.core x = Ψ_q (D.disc.core x) := fun x hx => by
        rw [hD1_core_eq x, hD1_core x]
        rcases lt_or_eq_of_le hx with hlt | heq
        · rw [ite_eq_left hlt]
        · rw [ite_eq_right (not_lt.mpr heq.ge)]
          have hnotK : D.disc.core x ∉ K_supp := by
            rw [← discCoreMap4D_eq_core]
            exact hAnn_avoid x.1 (by linarith) heq.le
          exact ((hΨ_out _ hnotK).1).symm
      have hKsupp_Ebox : K_supp ⊆ E_box := fun y hy =>
        ⟨⟨hKsupp_U hy, Set.disjoint_left.mp hKsupp_disjK hy⟩, hKsupp_W hy⟩
      have hD1_noW_ball : ∀ x : ClosedD2, ‖(x : Euc 2) - u₀.1‖ ≤ r_u →
          ∀ p ∈ parabLens2D, D1.disc.core x ≠ W.wCore p := fun x hx p hp => by
        rw [hD1_core_in x hx, ← discCoreMap4D_eq_core]
        exact hdisj_W x.1 (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hx)) p hp
      have hD1_hits_sub : {u : ClosedD2 | ∃ p ∈ parabLensInt2D, D1.disc.core u = W.wCore p} ⊆
          {u : ClosedD2 | ∃ p ∈ parabLensInt2D, D.disc.core u = W.wCore p} \ {u₀} := by
        rintro u ⟨p, hp, hEq⟩
        have hge : r_u ≤ ‖(u : Euc 2) - u₀.1‖ := by
          by_contra hlt; push Not at hlt
          exact hD1_noW_ball u hlt.le p (parabLensInt2D_subset_parabLens2D hp) hEq
        refine ⟨⟨p, hp, (hD1_core_out u hge).symm.trans hEq⟩, fun hu0 => ?_⟩
        rw [hu0, sub_self, norm_zero] at hge; linarith
      have hfin1 : {u : ClosedD2 | ∃ p ∈ parabLensInt2D, D1.disc.core u = W.wCore p}.Finite :=
        (hfin.subset Set.sdiff_subset).subset hD1_hits_sub
      have hcard1 : hfin1.toFinset.card ≤ n := by
        have hsub_fs : hfin1.toFinset ⊆ hfin.toFinset.erase u₀ := by
          intro u hu
          have h1 := hD1_hits_sub (hfin1.mem_toFinset.mp hu)
          exact Finset.mem_erase.mpr ⟨h1.2, hfin.mem_toFinset.mpr h1.1⟩
        have hlt := (Finset.card_le_card hsub_fs).trans_lt (Finset.card_erase_lt_of_mem hu₀_mem)
        omega
      have hPkeep1 : ∀ u : ClosedD2, u.1 ∈ P_keep → ∀ p ∈ parabLensInt2D, D1.disc.core u ≠ W.wCore p := fun u hu p hp hEq =>
        hPkeep u hu p hp ((hD1_hits_sub ⟨p, hp, hEq⟩).1 |> fun ⟨p', hp', hEq'⟩ => by
          -- Wait: use `hD1_core_out` directly since `u.1 ∈ P_keep` is outside `closedBall u₀ (2 * r_u0)`!
          have hge : r_u ≤ ‖(u : Euc 2) - u₀.1‖ := by
            by_contra hlt; push Not at hlt
            exact hBall0_notBad u.1 (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith)) (Or.inl (Or.inl hu))
          rw [hD1_core_out u hge] at hEq; exact hEq)
      have hgood1 : ∀ u : ClosedD2, ∀ p ∈ parabLensInt2D, D1.disc.core u = W.wCore p →
          ‖(u : Euc 2)‖ < 1 / 2 ∧ p ∉ Z_W ∧
          (∀ p' ∈ parabLens2D, p' ≠ p → W.wCore p' ≠ W.wCore p) ∧
          (∀ u' : ClosedD2, D1.disc.core u' = W.wCore p → u' = u) ∧
          IsManifoldTransverseAt 4 W.wCore (discCoreMap4D D1.disc) p u.1 := by
        intro u p hp hEq
        have hgt : r_u < ‖(u : Euc 2) - u₀.1‖ := by
          by_contra hle; push Not at hle
          exact hD1_noW_ball u hle p (parabLensInt2D_subset_parabLens2D hp) hEq
        have hEq0 : D.disc.core u = W.wCore p := (hD1_core_out u hgt.le).symm.trans hEq
        obtain ⟨h1, h2, h3, h4, h5⟩ := hgood u p hp hEq0
        refine ⟨h1, h2, h3, ?_, ?_⟩
        · intro u' hu'
          have hge' : r_u ≤ ‖(u' : Euc 2) - u₀.1‖ := by
            by_contra hlt; push Not at hlt
            exact hD1_noW_ball u' hlt.le p (parabLensInt2D_subset_parabLens2D hp) hu'
          exact h4 u' ((hD1_core_out u' hge').symm.trans hu')
        · -- On the open ball `ball u.1 (min (1 - ‖u‖) (‖u - u₀‖ - r_u))`, `discCoreMap4D D1.disc = discCoreMap4D D.disc`!
          have hev : discCoreMap4D D1.disc =ᶠ[𝓝 u.1] discCoreMap4D D.disc := by
            let O : Set (Euc 2) := OpenD2 ∩ {x : Euc 2 | r_u < ‖x - u₀.1‖}
            have hOo : IsOpen O := isOpen_ball.inter (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
            filter_upwards [hOo.mem_nhds ⟨mem_ball_zero_iff.mpr (by linarith), hgt⟩] with x hx
            let x' : ClosedD2 := ⟨x, Metric.ball_subset_closedBall hx.1⟩
            rw [discCoreMap4D_eq_core D1.disc x', discCoreMap4D_eq_core D.disc x']
            exact hD1_core_out x' hx.2.le
          -- Transport `IsManifoldTransverseAt` along `hev`!
          have hpt : discCoreMap4D D1.disc u.1 = discCoreMap4D D.disc u.1 := hev.eq_of_nhds
          unfold IsManifoldTransverseAt at h5 ⊢
          intro hEq_pt
          rw [hpt] at hEq_pt
          have hfd := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (hev.fun_comp (chartAt Euc4 (W.wCore p)))
          dsimp only
          rw [hfd]
          exact h5 hEq_pt
      obtain ⟨D', hD'_half, hD'_P, hD'_or, hD'_rng, hD'_noW⟩ := ih D1 hPkeep1 hfin1 hcard1 hgood1
      have hD1_half_eq : ∀ u : ClosedD2, 1 / 2 ≤ ‖(u : Euc 2)‖ → D1.disc.core u = D.disc.core u := fun u hu =>
        hD1_core_out u (by
          by_contra hlt; push Not at hlt
          exact hBall0_notBad u.1 (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith)) (Or.inr hu))
      have hD1_P_eq : ∀ u : ClosedD2, u.1 ∈ P_keep → D1.disc.core u = D.disc.core u := fun u hu =>
        hD1_core_out u (by
          by_contra hlt; push Not at hlt
          exact hBall0_notBad u.1 (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith)) (Or.inl (Or.inl hu)))
      have hD1_or_E : ∀ u : ClosedD2, D1.disc.core u = D.disc.core u ∨
          (D.disc.core u ∈ K_supp ∧ D1.disc.core u ∈ K_supp) := fun u => by
        by_cases hlt : ‖(u : Euc 2) - u₀.1‖ < r_u
        · have h1 := hD1_core_in u hlt.le
          by_cases hK : D.disc.core u ∈ K_supp
          · right
            refine ⟨hK, ?_⟩
            rw [h1]
            by_contra hnot
            have hinv := (hΨ_out (Ψ_q (D.disc.core u)) hnot).2
            rw [Ψ_q.symm_apply_apply] at hinv
            exact hnot (hinv ▸ hK)
          · left; rw [h1, (hΨ_out _ hK).1]
        · left; exact hD1_core_out u (le_of_not_gt hlt)
      refine ⟨D',
        fun u hu => (hD'_half u hu).trans (hD1_half_eq u hu),
        fun u hu => (hD'_P u hu).trans (hD1_P_eq u hu),
        fun u => ?_, ?_, hD'_noW⟩
      · rcases hD'_or u with h1 | ⟨hU1, hE1⟩
        · rcases hD1_or_E u with h2 | ⟨hK1, hK2⟩
          · exact Or.inl (h1.trans h2)
          · exact Or.inr ⟨hKsupp_U hK1, h1 ▸ hKsupp_Ebox hK2⟩
        · rcases hD1_or_E u with h2 | ⟨hK1, _⟩
          · exact Or.inr ⟨h2 ▸ hU1, hE1⟩
          · exact Or.inr ⟨hKsupp_U hK1, hE1⟩
      · refine hD'_rng.trans (Set.union_subset ?_ Set.subset_union_right)
        refine (show Set.range D1.disc.framing ⊆ Set.range D1_raw.framing from by
          rintro _ ⟨p, rfl⟩; change D1_raw.extMap (T_th (handleToEuc4 p)) ∈ _
          rw [hmapH_eq p, D1_raw.extMap_eq]; exact ⟨mapH p, rfl⟩).trans ?_
        exact hD1_rng.trans (Set.union_subset Set.subset_union_left (hKsupp_Ebox.trans Set.subset_union_right))
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hempty : ∀ p ∈ parabLensInt2D, ∀ u : ClosedD2, D.disc.core u ≠ W.wCore p := by
        intro p hp u hEq
        have hmem : u ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨p, hp, hEq⟩
        rw [hne] at hmem; exact (Finset.notMem_empty u hmem).elim
      exact ⟨D, fun _ _ => rfl, fun _ _ => rfl, fun _ => Or.inl rfl, Set.subset_union_left, hempty⟩

/-- **Finite Cap-Family Lower Fig. 15.9 Push-Off (`close3_push_cap_family_off_whitney_lower`)**:
Applies `close3_push_one_cap_off_whitney_lower` to every cap `B_list i` (`i : Fin m`) in a finite
family simultaneously, producing updated caps `B_list' i : SmoothCap4D (b_B i)` whose 2D cores are
**100% disjoint** from `W.wCore` on `parabLensInt2D`, preserving `{1/2 ≤ ‖u‖ ≤ 1}` and `P_keep i`
on every cap, keeping all modifications inside `U_nbhd ∩ W.Ψ_W '' thickening W.r_W parabLens4D`
and disjoint from `K_avoid`. -/
theorem close3_push_cap_family_off_whitney_lower
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill K_obs : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (orient : SmoothOrientation4D M)
    {m : ℕ} {b_B : Fin m → FramedDiskBoundary M K_obs}
    (B_list : ∀ i : Fin m, SmoothCap4D (b_B i))
    (hKobs_cl : IsClosed K_obs)
    {Z_W : Set (Euc 2)} (hZ_fin : Z_W.Finite)
    (hKobs_disj_W : ∀ p ∈ parabLens2D, W.wCore p ∈ K_obs → p ∈ Z_W)
    {K_avoid : Set M} (hK_cl : IsClosed K_avoid)
    (hBdy_sub_K : ∀ i : Fin m, Set.range (b_B i).map ⊆ K_avoid)
    (hK_disj_W : ∀ p ∈ parabLens2D, p 1 < 1 - p 0 ^ 2 → W.wCore p ∈ K_avoid → p ∈ Z_W)
    (hF_disj_W : ∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
      W.wCore p = Φ_col (parabSheetF q) → p ∈ Z_W)
    {U_nbhd : Set M} (hU_open : IsOpen U_nbhd)
    (hU_cov_W : ∀ p ∈ parabLens2D, p 1 < 1 - p 0 ^ 2 → p ∉ Z_W → W.wCore p ∈ U_nbhd)
    {P_keep : Fin m → Set (Euc 2)} (hPkeep_cl : ∀ i, IsClosed (P_keep i))
    (hPkeep_disj_hits : ∀ i (u : ClosedD2), u.1 ∈ P_keep i → ∀ p ∈ parabLensInt2D, (B_list i).disc.core u ≠ W.wCore p)
    (hHits_fin : ∀ i, {u : ClosedD2 | ∃ p ∈ parabLensInt2D, (B_list i).disc.core u = W.wCore p}.Finite)
    (hHits_good : ∀ i (u : ClosedD2), ∀ p ∈ parabLensInt2D, (B_list i).disc.core u = W.wCore p →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ p ∉ Z_W ∧
      (∀ p' ∈ parabLens2D, p' ≠ p → W.wCore p' ≠ W.wCore p) ∧
      (∀ u' : ClosedD2, (B_list i).disc.core u' = W.wCore p → u' = u) ∧
      IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (B_list i).disc) p u.1) :
    ∃ B_list' : ∀ i : Fin m, SmoothCap4D (b_B i),
      (∀ i (u : ClosedD2), 1 / 2 ≤ ‖(u : Euc 2)‖ → (B_list' i).disc.core u = (B_list i).disc.core u) ∧
      (∀ i (u : ClosedD2), u.1 ∈ P_keep i → (B_list' i).disc.core u = (B_list i).disc.core u) ∧
      (∀ i (u : ClosedD2), (B_list' i).disc.core u = (B_list i).disc.core u ∨
        ((B_list i).disc.core u ∈ U_nbhd ∧ (B_list' i).disc.core u ∈ U_nbhd ∧
         (B_list' i).disc.core u ∉ K_avoid ∧
         (B_list' i).disc.core u ∈ W.Ψ_W '' Metric.thickening W.r_W parabLens4D)) ∧
      (∀ i, Set.range (B_list' i).disc.framing ⊆ Set.range (B_list i).disc.framing ∪
        ((U_nbhd \ K_avoid) ∩ (W.Ψ_W '' Metric.thickening W.r_W parabLens4D))) ∧
      (∀ i, ∀ p ∈ parabLensInt2D, ∀ u : ClosedD2, (B_list' i).disc.core u ≠ W.wCore p) := by
  classical
  have hEach : ∀ i : Fin m, ∃ D' : SmoothCap4D (b_B i),
      (∀ u : ClosedD2, 1 / 2 ≤ ‖(u : Euc 2)‖ → D'.disc.core u = (B_list i).disc.core u) ∧
      (∀ u : ClosedD2, u.1 ∈ P_keep i → D'.disc.core u = (B_list i).disc.core u) ∧
      (∀ u : ClosedD2, D'.disc.core u = (B_list i).disc.core u ∨
        ((B_list i).disc.core u ∈ U_nbhd ∧ D'.disc.core u ∈ U_nbhd ∧
         D'.disc.core u ∉ K_avoid ∧ D'.disc.core u ∈ W.Ψ_W '' Metric.thickening W.r_W parabLens4D)) ∧
      Set.range D'.disc.framing ⊆ Set.range (B_list i).disc.framing ∪
        ((U_nbhd \ K_avoid) ∩ (W.Ψ_W '' Metric.thickening W.r_W parabLens4D)) ∧
      (∀ p ∈ parabLensInt2D, ∀ u : ClosedD2, D'.disc.core u ≠ W.wCore p) := fun i =>
    close3_push_one_cap_off_whitney_lower W hρc0 hρc1 hΦ_inj orient (B_list i)
      hKobs_cl hZ_fin hKobs_disj_W hK_cl (hBdy_sub_K i) hK_disj_W hF_disj_W
      hU_open hU_cov_W (hPkeep_cl i) (hPkeep_disj_hits i) (hHits_fin i) (hHits_good i)
  choose B_list' h1 h2 h3 h4 h5 using hEach
  exact ⟨B_list', h1, h2, h3, h4, h5⟩

end PushCapFamilyOffWhitney

#print axioms close3_lens_to_bdry_fill
#print axioms close3_replaceCapByMovedPatch4D
#print axioms close3_pair_collar_and_filled_whitney
#print axioms close3_push_one_cap_off_whitney_lower
#print axioms close3_push_cap_family_off_whitney_lower

end Poincare4DModern.Core
