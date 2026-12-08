/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwBBPush_04_MultiPatchRealWallReframe4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_06_RealWallChartRegularityAndInjOn4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_06_OffsetWallTipAdapter4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_03_TwoDonorBankTopCapsAndBodies4D

/-!
# Path Alpha `V3B` Half-Offset Affine Real-Wall Regularity & `GPT-V3B-40` Collar Dock (`SwV3BSub32_03A`)
Lifts `Sub24Seal_06` + `SwRootWire_06` to `SwBBPush_04.swBBPush04AffineRealWall` and provides a
`GPT-V3B-40` sign-matched (`e = σ * e_mag`) collar-to-half-offset-wall path in `oc.toF3S2.clean.capB l`.
All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`. -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Auto-Regularity, `InjOn` & `GPT-V3B-39` Boundary Clearance of `swBBPush04AffineRealWall` -/

section AffineRealWall

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Open preimage box of `sub24Seal06WallBox` under the affine `(s_r, s_w)` reparametrization centered at `c`. -/
def swV3BSub32AffineWallBox (c : Euc 2) (s_r s_w : ℝ) : Set Euc4 :=
  {z : Euc4 | 0 < 1 + s_r * (z 0 - c 0) ∧ 1 + s_r * (z 0 - c 0) < 3 / 2 ∧
    |s_w * (z 1 - c 1)| < 2 ∧ |z 2| < 3 / 2 ∧ |z 3| < 3 / 2}

lemma swV3BSub32AffineWallBox_isOpen (c : Euc 2) (s_r s_w : ℝ) :
    IsOpen (swV3BSub32AffineWallBox c s_r s_w) := by
  have hp (i : Fin 4) : Continuous (fun z : Euc4 => z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have h0 : Continuous (fun z : Euc4 => 1 + s_r * (z 0 - c 0)) :=
    continuous_const.add (continuous_const.mul ((hp 0).sub continuous_const))
  have h1 : Continuous (fun z : Euc4 => |s_w * (z 1 - c 1)|) :=
    (continuous_const.mul ((hp 1).sub continuous_const)).abs
  exact (isOpen_lt continuous_const h0).inter
    ((isOpen_lt h0 continuous_const).inter
      ((isOpen_lt h1 continuous_const).inter
        ((isOpen_lt (hp 2).abs continuous_const).inter
          (isOpen_lt (hp 3).abs continuous_const))))

/-- **Auto-Regularity & `InjOn` of `SwBBPush_04.swBBPush04AffineRealWall`**:
Lifts compiled `Sub24Seal_06.sub24Seal06_realWallChart_regular_embedding` through the affine map
`z ↦ ![1 + s_r (z₀ - c₀), s_w (z₁ - c₁), z₂, z₃]`. -/
theorem swV3BSub32_03_affineWall_regular_embedding
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (l : Qv.Q.S.κ) {θ θ₀ e s_r s_w : ℝ} (c : Euc 2)
    (hθ : |θ| ≤ 3 / 4) (he0 : e ≠ 0) (he : |e| ≤ 1 / 4)
    (hsr : s_r ≠ 0) (hsw : s_w ≠ 0) :
    let F := swBBPush04AffineRealWall Qv l θ θ₀ e s_r s_w c
    let U := swV3BSub32AffineWallBox c s_r s_w
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U ∧
    (∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)) ∧
    Set.InjOn F U ∧
    (∀ z ∈ U, F z ∈ (Qv.Q.cornerChart l).chart.imgBall) ∧
    (∀ (u : Euc 2) (n : ClosedD2),
      0 < 1 + s_r * (u 0 - c 0) → 1 + s_r * (u 0 - c 0) ≤ 3 / 2 → |s_w * (u 1 - c 1)| ≤ 2 →
      (F (euc2ProdToEuc4 (u, n.1)) ∈ v6StepDKbB Qv ↔
        1 + s_r * (u 0 - c 0) = 1 ∧ (s_w * (u 1 - c 1)) ^ 2 + Real.sin θ ^ 2 ≤ 1)) := by
  intro F U
  let Alin : Euc4 →L[ℝ] Euc4 :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 4 =>
        match i with
        | 0 => s_r • EuclideanSpace.proj (𝕜 := ℝ) 0
        | 1 => s_w • EuclideanSpace.proj (𝕜 := ℝ) 1
        | 2 => EuclideanSpace.proj (𝕜 := ℝ) 2
        | 3 => EuclideanSpace.proj (𝕜 := ℝ) 3)
  let Ainv : Euc4 →L[ℝ] Euc4 :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 4 =>
        match i with
        | 0 => s_r⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) 0
        | 1 => s_w⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) 1
        | 2 => EuclideanSpace.proj (𝕜 := ℝ) 2
        | 3 => EuclideanSpace.proj (𝕜 := ℝ) 3)
  let Aoff : Euc4 := WithLp.toLp 2 ![1 - s_r * c 0, -(s_w * c 1), 0, 0]
  let A : Euc4 → Euc4 := fun z => Alin z + Aoff
  have hA_app (z : Euc4) :
      A z = WithLp.toLp 2 ![1 + s_r * (z 0 - c 0), s_w * (z 1 - c 1), z 2, z 3] := by
    ext i; fin_cases i
    · change s_r * z 0 + (1 - s_r * c 0) = 1 + s_r * (z 0 - c 0); ring
    · change s_w * z 1 + -(s_w * c 1) = s_w * (z 1 - c 1); ring
    · change z 2 + 0 = z 2; ring
    · change z 3 + 0 = z 3; ring
  have hAlin_bij : Function.Bijective Alin := by
    refine ⟨fun x y h => ?_, fun y => ⟨Ainv y, ?_⟩⟩
    · ext i; have hi := congrArg (fun v : Euc4 => v i) h
      fin_cases i
      · exact mul_left_cancel₀ hsr hi
      · exact mul_left_cancel₀ hsw hi
      · exact hi
      · exact hi
    · ext i; fin_cases i
      · change s_r * (s_r⁻¹ * y 0) = y 0; rw [← mul_assoc, mul_inv_cancel₀ hsr, one_mul]
      · change s_w * (s_w⁻¹ * y 1) = y 1; rw [← mul_assoc, mul_inv_cancel₀ hsw, one_mul]
      · rfl
      · rfl
  have hA_inj : Function.Injective A := fun x y h => hAlin_bij.1 (add_right_cancel h)
  have hA_box : ∀ z ∈ U, A z ∈ sub24Seal06WallBox := fun z hz => by rw [hA_app]; exact hz
  have hA_cd : ContDiff ℝ ∞ A := Alin.contDiff.add contDiff_const
  let R := swCaseAAltRealWallChart Qv l θ θ₀ e
  have hF_eq : F = R ∘ A := funext fun z => by
    dsimp only [F, R, Function.comp_apply, swBBPush04AffineRealWall]; rw [hA_app]
  obtain ⟨hR_cd, hR_bij, hR_inj, hR_img, hR_mem⟩ :=
    sub24Seal06_realWallChart_regular_embedding Qv hLift hCorner_pw l hθ he0 he
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hF_eq]; exact hR_cd.comp hA_cd.contMDiff.contMDiffOn hA_box
  · intro z hz
    have hRA_diff : DifferentiableAt ℝ (chartAt Euc4 (R (A z)) ∘ R) (A z) := by
      have hch_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (R (A z))) (R (A z)) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (R (A z)))).contMDiffAt
          ((chartAt Euc4 (R (A z))).open_source.mem_nhds (mem_chart_source Euc4 (R (A z))))
      have hR_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ R (A z) :=
        hR_cd.contMDiffAt (sub24Seal06WallBox_isOpen.mem_nhds (hA_box z hz))
      exact (contMDiffAt_iff_contDiffAt.mp (hch_at.comp (A z) hR_at)).differentiableAt (by simp)
    have hA_fd : HasFDerivAt A Alin z := Alin.hasFDerivAt.add_const Aoff
    have hcomp : chartAt Euc4 (F z) ∘ F = (chartAt Euc4 (R (A z)) ∘ R) ∘ A := by
      funext w; simp [hF_eq]
    rw [hcomp, fderiv_comp z hRA_diff hA_fd.differentiableAt, hA_fd.fderiv]
    exact (hR_bij (A z) (hA_box z hz)).comp hAlin_bij
  · intro x hx y hy hxy
    rw [hF_eq] at hxy; exact hA_inj (hR_inj (hA_box x hx) (hA_box y hy) hxy)
  · intro z hz
    rw [hF_eq]; exact hR_img (A z) (hA_box z hz)
  · intro u n hr0 hr32 hw2
    have harg : F (euc2ProdToEuc4 (u, n.1)) =
        R (WithLp.toLp 2 ![1 + s_r * (u 0 - c 0), s_w * (u 1 - c 1), n.1 0, n.1 1]) := by
      dsimp only [F, R, swBBPush04AffineRealWall]; congr 1
    rw [harg]
    exact hR_mem (1 + s_r * (u 0 - c 0)) (s_w * (u 1 - c 1)) n hr0 hr32 hw2

/-- **`GPT-V3B-39` Half-Offset (`α' = α / 2`) Regular Embedding + Own-B-Boundary Clearance**. -/
theorem swV3BSub32_03_halfOffset_affineWall_regular_and_bdyClear
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g}
    (k : Qv.Q.S.κ) (j_t : Fin (S1.T k).stage.toThickened.genus)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ} {hα : |α| ≤ 1 / 16} {hρ : 0 < ρ} {hρ' : ρ ≤ 1 / 32}
    {hA hB} (hk : S1.kind k (j_t.cast (hG_eq k)) = .parallelTorus l sgn α ρ hα hρ hρ' hA hB)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M} (hClear : P1AStage4Stage1Clear ε Z S1)
    {θ₀ e s_r s_w : ℝ} (c : Euc 2)
    (he0 : e ≠ 0) (he : |e| ≤ α) (hsr : s_r ≠ 0) (hsw : s_w ≠ 0)
    (hpar : S1.isParTorus k (j_t.cast (hG_eq k))) :
    let θ := Real.arcsin (-(8 * (α / 2)))
    let F := swBBPush04AffineRealWall Qv l θ θ₀ e s_r s_w c
    let U := swV3BSub32AffineWallBox c s_r s_w
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U ∧
    (∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)) ∧
    Set.InjOn F U ∧
    (∀ z ∈ U, F z ∈ (Qv.Q.cornerChart l).chart.imgBall) ∧
    (∀ (u : Euc 2) (n : ClosedD2),
      0 < 1 + s_r * (u 0 - c 0) → 1 + s_r * (u 0 - c 0) ≤ 3 / 2 → |s_w * (u 1 - c 1)| ≤ 2 →
      (F (euc2ProdToEuc4 (u, n.1)) ∈ v6StepDKbB Qv ↔
        1 + s_r * (u 0 - c 0) = 1 ∧ (s_w * (u 1 - c 1)) ^ 2 + Real.sin θ ^ 2 ≤ 1) ∧
      F (euc2ProdToEuc4 (u, n.1)) ∉
        Set.range (extra05E_sub25_parBdry (S1 := S1) (hG_eq := hG_eq) ⟨k, ⟨.inr j_t, hpar⟩⟩).map) := by
  intro θ F U
  obtain ⟨_, _, _, hθ, he4, _⟩ :=
    swRootWire_halfOffset_theta_e_bounds Qv hLift S1 k (j_t.cast (hG_eq k)) l sgn hk hClear he
  obtain ⟨hCD, hBij, hInj, hImg, hMem⟩ :=
    swV3BSub32_03_affineWall_regular_embedding Qv hLift hCorner_pw l (θ₀ := θ₀) c hθ he0 he4 hsr hsw
  refine ⟨hCD, hBij, hInj, hImg, fun u n hr0 hr32 hw2 => ⟨hMem u n hr0 hr32 hw2, ?_⟩⟩
  have harg : F (euc2ProdToEuc4 (u, n.1)) =
      swCaseAAltRealWallChart Qv l θ θ₀ e
        (WithLp.toLp 2 ![1 + s_r * (u 0 - c 0), s_w * (u 1 - c 1), n.1 0, n.1 1]) := by
    dsimp only [F, swBBPush04AffineRealWall]; congr 1
  rw [harg]
  exact (swRootWire_halfOffset_fullFiber_avoids_parBdry_B Qv hLift hCorner_pw S1 k j_t l sgn
    hk hClear he hr0 hr32 hw2 n hpar).2.2

end AffineRealWall

/-! ## Section 2: `GPT-V3B-40`-Safe Sign-Matched Half-Offset Collar-to-Wall Path -/

section SignMatchedCollarDock

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

private def swV3BSub32WallMark (θ θ₀ e : ℝ) : C(ClosedD2, attachingRegion) := by
  let b (v : ClosedD2) := rotAngle2D (θ₀ + e * v.1 0) torusBaseE0
  let w (v : ClosedD2) : Euc 2 := WithLp.toLp 2 ![0, Real.sin (θ + e * v.1 1)]
  have hb (v : ClosedD2) : ‖b v‖ = 1 := by
    dsimp only [b]; rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
  have hw (v : ClosedD2) : ‖w v‖ ≤ 1 := by
    have hsq := EuclideanSpace.norm_sq_eq (w v)
    rw [Fin.sum_univ_two] at hsq
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs] at hsq
    nlinarith [Real.sin_sq_add_cos_sq (θ + e * v.1 1), sq_nonneg (Real.cos (θ + e * v.1 1)), norm_nonneg (w v)]
  let B : C(ClosedD2, ClosedD2) := ⟨fun v => ⟨b v, mem_closedBall_zero_iff.mpr (hb v).le⟩,
    Continuous.subtype_mk (contDiff_rotAngle2D.continuous.comp
      ((continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val))).prodMk
        continuous_const)) _⟩
  let W : C(ClosedD2, ClosedD2) := ⟨fun v => ⟨w v, mem_closedBall_zero_iff.mpr (hw v)⟩,
    Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i
      · exact continuous_const
      · exact Real.continuous_sin.comp (continuous_const.add (continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val))))) _⟩
  exact ⟨fun v => ⟨(B v, W v), mem_sphere_zero_iff_norm.mpr (hb v)⟩,
    (B.continuous.prodMk W.continuous).subtype_mk _⟩

/-- **`GPT-V3B-40`-Safe Sign-Matched Half-Offset Collar-to-Wall Path**:
Matching `e = (if sgn then -e_mag else e_mag)` (`0 < e_mag ≤ α`) to `sgn` rules out
`audit_opposite_label_collision` on `[-1, 1]` for all `t ∈ [0, 1]` and gives a full-`ClosedD2`
collar-to-half-offset-wall path in `oc.toF3S2.clean.capB l` avoiding `extra05E_sub25_parBdry y` at all `t`. -/
theorem swV3BSub32_03_sgnMatched_collarDock_noCollision
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (k : Qv.Q.S.κ) (j_t : Fin (S1.T k).stage.toThickened.genus)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ} {hα : |α| ≤ 1 / 16} {hρ : 0 < ρ} {hρ' : ρ ≤ 1 / 32}
    {hA hB} (hk : S1.kind k (j_t.cast (sep.hG_eq k)) = .parallelTorus l sgn α ρ hα hρ hρ' hA hB)
    (hpar : S1.isParTorus k (j_t.cast (sep.hG_eq k)))
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M} (hClear : P1AStage4Stage1Clear ε Z S1)
    (u : ClosedD2) (hu_lo : G.r_col ⟨k, ⟨.inr j_t, hpar⟩⟩ ≤ ‖u.1‖) (hu_lt : ‖u.1‖ < 1)
    (θ₀ e_mag : ℝ) (he_pos : 0 < e_mag) (he_le : e_mag ≤ α) :
    let y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨k, ⟨.inr j_t, hpar⟩⟩
    let θ := Real.arcsin (-(8 * (α / 2)))
    let σ : ℝ := if sgn then -1 else 1
    let e : ℝ := σ * e_mag
    e ≠ 0 ∧ |e| ≤ α ∧
    (∀ q : ℝ, 0 < q → q ≤ 1 → 0 < σ * (Real.cos θ * Real.sin (e * q))) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, Set.InjOn
      (fun q : ℝ => (1 - t) * (-(8 * α) + σ * ρ * q) + t * Real.sin (θ + e * q))
      (Set.Icc (-1 : ℝ) 1)) ∧
    ∃ F : C(unitInterval × ClosedD2, M),
      (∀ v, F (0, v) = (G.C y).disc.framing (u, v)) ∧
      (∀ v, F (1, v) = swCaseAAltRealWallChart Qv l θ θ₀ e (WithLp.toLp 2 ![1, 0, v.1 0, v.1 1])) ∧
      (∀ t : unitInterval, ∀ v : ClosedD2, F (t, v) ∈ v6StepDKbB Qv ↔ t = 1) ∧
      (∀ t : unitInterval, ∀ v : ClosedD2, F (t, v) ∉ Set.range (extra05E_sub25_parBdry y).map) ∧
      Set.range F ⊆ Set.range (oc.toF3S2.clean.capB l).disc.framing := by
  intro y θ σ e
  have hσ_abs : |σ| = 1 := by dsimp only [σ]; cases sgn <;> norm_num
  have hσ_sq : σ * σ = 1 := by dsimp only [σ]; cases sgn <;> norm_num
  have he_ne : e ≠ 0 := mul_ne_zero (by dsimp only [σ]; cases sgn <;> norm_num) he_pos.ne'
  have he_abs : |e| ≤ α := by
    dsimp only [e]; rw [abs_mul, hσ_abs, one_mul, abs_of_pos he_pos]; exact he_le
  obtain ⟨_, hαsmall, _, hθ, he4, _⟩ :=
    swRootWire_halfOffset_theta_e_bounds Qv hLift S1 k (j_t.cast (sep.hG_eq k)) l sgn hk hClear he_abs
  have hpi := Real.pi_gt_three
  have hcosθ : 0 < Real.cos θ := by
    have hsq : θ ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg θ]
    linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have hno_col : ∀ q : ℝ, 0 < q → q ≤ 1 → 0 < σ * (Real.cos θ * Real.sin (e * q)) := by
    intro q hq0 hq1
    have hsin_eq : Real.sin (e * q) = σ * Real.sin (e_mag * q) := by
      dsimp only [e, σ]; cases sgn <;> simp [Real.sin_neg]
    have hsin_pos : 0 < Real.sin (e_mag * q) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos he_pos hq0) (by nlinarith [hαsmall, hpi])
    rw [hsin_eq, show σ * (Real.cos θ * (σ * Real.sin (e_mag * q))) =
      (σ * σ) * (Real.cos θ * Real.sin (e_mag * q)) by ring, hσ_sq, one_mul]
    exact mul_pos hcosθ hsin_pos
  have hinj_y2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, Set.InjOn
      (fun q : ℝ => (1 - t) * (-(8 * α) + σ * ρ * q) + t * Real.sin (θ + e * q))
      (Set.Icc (-1 : ℝ) 1) := by
    intro t ht
    let g : ℝ → ℝ := fun q => σ * ((1 - t) * (-(8 * α) + σ * ρ * q) + t * Real.sin (θ + e * q))
    have hg_mono : StrictMonoOn g (Set.Icc (-1 : ℝ) 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) fun q hq => ?_
      rw [interior_Icc] at hq
      have hdg : HasDerivAt g ((1 - t) * ρ + t * (e_mag * Real.cos (θ + e * q))) q := by
        have h1 : HasDerivAt (fun x : ℝ => (1 - t) * (-(8 * α) + σ * ρ * x)) ((1 - t) * (σ * ρ)) q := by
          simpa using ((hasDerivAt_id q).const_mul (σ * ρ)).const_add (-(8 * α)) |>.const_mul (1 - t)
        have h2 : HasDerivAt (fun x : ℝ => t * Real.sin (θ + e * x)) (t * (Real.cos (θ + e * q) * e)) q := by
          have ha : HasDerivAt (fun x : ℝ => θ + e * x) e q := by
            simpa using ((hasDerivAt_id q).const_mul e).const_add θ
          exact ((Real.hasDerivAt_sin (θ + e * q)).comp q ha).const_mul t
        have h3 := (h1.add h2).const_mul σ
        convert h3 using 1
        dsimp only [e]
        calc (1 - t) * ρ + t * (e_mag * Real.cos (θ + σ * e_mag * q))
            = (σ * σ) * ((1 - t) * ρ + t * (e_mag * Real.cos (θ + σ * e_mag * q))) := by rw [hσ_sq, one_mul]
          _ = σ * ((1 - t) * (σ * ρ) + t * (Real.cos (θ + σ * e_mag * q) * (σ * e_mag))) := by ring
      rw [hdg.deriv]
      have harg_lt : |θ + e * q| < Real.pi / 2 := by
        have heq : |e * q| ≤ 1 / 4 := by
          rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨hq.1.le, hq.2.le⟩)).trans he4
        calc |θ + e * q| ≤ |θ| + |e * q| := abs_add_le _ _
          _ ≤ 3 / 4 + 1 / 4 := add_le_add hθ heq
          _ < Real.pi / 2 := by linarith
      have hcos_pos : 0 < Real.cos (θ + e * q) := Real.cos_pos_of_mem_Ioo (abs_lt.mp harg_lt)
      by_cases ht1 : t = 1
      · subst ht1; simp [mul_pos he_pos hcos_pos]
      · have h1t : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
        nlinarith [mul_pos h1t hρ, mul_nonneg ht.1 (mul_pos he_pos hcos_pos).le]
    intro q₁ hq₁ q₂ hq₂ hEq
    exact hg_mono.injOn hq₁ hq₂ (congrArg (fun r => σ * r) hEq)
  let j' := j_t.cast (sep.hG_eq k)
  have hpeq := S1.parTorus_eq_of_kind k j' hk hpar
  let C := oc.toF3S2.clean.capB l
  let C_par := oc.toF3S2.clean.capB (S1.parTorusLabel k j' hpar)
  have hb_par := S1.parTorus_bounds k j' hpar
  have hCeq : ∀ {l₁ l₂ : Qv.Q.S.κ} (_ : l₁ = l₂) (p : StandardHandle),
      (oc.toF3S2.clean.capB l₁).disc.framing p = (oc.toF3S2.clean.capB l₂).disc.framing p := by
    rintro l₁ _ rfl _; rfl
  let xu : ClosedD2 := ⟨swarmPuncDiskDiffeo2D.toEquiv u.1, by
    rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]; exact norm_le_one_of_closedD2 u⟩
  have hxu : ‖xu.1‖ = ‖u.1‖ := norm_swarmPuncDiskDiffeo2D _
  have hstart (v : ClosedD2) :
      ∃ w : ClosedD2, w.1 = WithLp.toLp 2 ![ρ * v.1 0, -(8 * α) + (if sgn then -ρ else ρ) * v.1 1] ∧
        (G.C y).disc.framing (u, v) = C.disc.framing (xu, w) := by
    have hhalf : 1 / 2 ≤ ‖u.1‖ := (G.hr_col y).1.trans hu_lo
    obtain ⟨u', w, he, hw, _, _, hfr⟩ := sub25BInj_parSubCap_framing_mem C_par
      (S1.parTorusSgn k j' hpar) (extra05E_abs_neg_eight_le_half hb_par.1) hb_par.2.1 hb_par.2.2 (u, v)
    have hu' : u' = xu := Subtype.ext he
    subst hu'
    have hfr' := (G.collar y (u, v) hu_lo).trans ((sep.hCpar_collar k j_t hpar (u, v) hhalf).2.trans hfr)
    exact ⟨w, by simpa only [hpeq.2.1, hpeq.2.2.1, hpeq.2.2.2] using hw, hfr'.trans (hCeq hpeq.1 (xu, w))⟩
  let vn (v : ClosedD2) : ClosedD2 :=
    ⟨WithLp.toLp 2 ![ρ * v.1 0, -(8 * α) + (if sgn then -ρ else ρ) * v.1 1],
      (hstart v).choose_spec.1 ▸ (hstart v).choose.2⟩
  have hvn_cont : Continuous vn := Continuous.subtype_mk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> fun_prop)) _
  let D := swV3BSub32WallMark θ θ₀ e
  let seg (a b : C(ClosedD2, ClosedD2)) : C(unitInterval × ClosedD2, ClosedD2) :=
    ⟨fun p => closedD2Seg (a p.2) (b p.2) p.1.1 p.1.2.1 p.1.2.2,
      Continuous.subtype_mk (show Continuous (fun p : unitInterval × ClosedD2 =>
        (1 - p.1.1) • (a p.2).1 + p.1.1 • (b p.2).1) by fun_prop) _⟩
  let f : C(unitInterval × ClosedD2, StandardHandle) :=
    (seg (ContinuousMap.const _ xu) ⟨fun v => (D v).1.1, by fun_prop⟩).prodMk
      (seg ⟨vn, hvn_cont⟩ ⟨fun v => (D v).1.2, by fun_prop⟩)
  let F : C(unitInterval × ClosedD2, M) := C.disc.framing.comp f
  have hF0 (v : ClosedD2) : F (0, v) = (G.C y).disc.framing (u, v) := by
    obtain ⟨w, hw, hfr⟩ := hstart v
    have hf0 : f (0, v) = (xu, w) := by
      apply Prod.ext <;> apply Subtype.ext
      · simp [f, seg, closedD2Seg]
      · simp [f, seg, closedD2Seg, vn, hw]
    exact (congrArg C.disc.framing hf0).trans hfr.symm
  have hF1_bdy (v : ClosedD2) : F (1, v) =
      (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capBIdx Qv l)).map (D v) := by
    have hf1 : f (1, v) = (D v).1 := by
      apply Prod.ext <;> apply Subtype.ext <;> simp [f, seg, closedD2Seg]
    exact (congrArg C.disc.framing hf1).trans (C.disc.agrees_boundary (D v))
  have hF1 (v : ClosedD2) : F (1, v) =
      swCaseAAltRealWallChart Qv l θ θ₀ e (WithLp.toLp 2 ![1, 0, v.1 0, v.1 1]) := by
    rw [hF1_bdy v, hLift.basisB_map_eq l (D v), ← swarmModelMeridianB.agrees_boundary (D v)]
    apply congrArg (Qv.Q.cornerChart l).chart.scaledEmbed
    change swarmMeridianBExt (euc2ProdToEuc4 (_, _)) = _
    simp [swCaseAAltRealWallModel, D, swV3BSub32WallMark]; rfl
  have hF_wall (t : unitInterval) (v : ClosedD2) : F (t, v) ∈ v6StepDKbB Qv ↔ t = 1 := by
    constructor
    · intro hm
      by_contra hne
      have ht : t.1 < 1 := lt_of_le_of_ne t.2.2 fun he => hne (Subtype.ext he)
      have hnorm : ‖(f (t, v)).1.1‖ < 1 := by
        change ‖(1 - t.1) • xu.1 + t.1 • (D v).1.1.1‖ < 1
        have hle := norm_add_le ((1 - t.1) • xu.1) (t.1 • (D v).1.1.1)
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2),
          Real.norm_of_nonneg t.2.1, hxu] at hle
        have hB := mul_le_mul_of_nonneg_left (norm_le_one_of_closedD2 (D v).1.1) t.2.1
        nlinarith [mul_pos (sub_pos.mpr ht) (sub_pos.mpr hu_lt)]
      rcases Set.mem_iUnion.mp hm with ⟨m, p, hpm⟩
      have hbody : F (t, v) ∈ (Qv.Q.transverseSurface m).body.thickening :=
        hpm ▸ (Qv.Q.transverseSurface m).body.basisB_subset _ ⟨p, rfl⟩
      by_cases he : l = m
      · subst he
        exact Set.disjoint_left.mp (oc.toF3S2.clean.capB_open_disj_own_body l)
          ⟨f (t, v), mem_ball_zero_iff.mpr hnorm, rfl⟩ hbody
      · exact Set.disjoint_left.mp (oc.toF3S2.clean.capB_disj_foreign_body l m he)
          ⟨f (t, v), rfl⟩ hbody
    · rintro rfl; exact Set.mem_iUnion.mpr ⟨l, D v, (hF1_bdy v).symm⟩
  have hBdy_sub_wall : Set.range (extra05E_sub25_parBdry y).map ⊆ v6StepDKbB Qv := by
    rintro _ ⟨p, rfl⟩
    let j' := j_t.cast (sep.hG_eq k)
    have hcast : j'.cast (S1.stage1_basis_props k).1.symm = j_t := Fin.ext rfl
    have hAtt : (extra05E_sub25_parBdry y).map p =
        (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capBIdx Qv l)).map
          (swarmParAttachingCoord sgn (extra05E_abs_neg_eight_le_half hα) hρ hρ' p) := by
      change ((S1.T k).stage.toThickened.basisB j_t).map p = _
      rw [← hcast, (S1.stage1_basis_props k).2.2.2 j' p, hB p]
      exact ((Qv.capSmooth l (extra05_capBIdx Qv l)).swarmParSubCap sgn
        (extra05E_abs_neg_eight_le_half hα) hρ hρ').disc.agrees_boundary p
    exact Set.mem_iUnion.mpr ⟨l, _, hAtt.symm⟩
  have hF_bdy (t : unitInterval) (v : ClosedD2) :
      F (t, v) ∉ Set.range (extra05E_sub25_parBdry y).map := by
    by_cases ht1 : t = 1
    · subst ht1; rw [hF1 v]
      exact (swRootWire_halfOffset_fullFiber_avoids_parBdry_B Qv hLift hCorner_pw S1 k j_t l sgn
        hk hClear he_abs (by norm_num) (by norm_num) (by norm_num) v hpar).2.2
    · intro hb; exact ht1 ((hF_wall t v).mp (hBdy_sub_wall hb))
  exact ⟨he_ne, he_abs, hno_col, hinj_y2, F, hF0, hF1, hF_wall, hF_bdy,
    fun _ ⟨p, hp⟩ => ⟨f p, hp⟩⟩

end SignMatchedCollarDock

#print axioms swV3BSub32_03_affineWall_regular_embedding
#print axioms swV3BSub32_03_halfOffset_affineWall_regular_and_bdyClear
#print axioms swV3BSub32_03_sgnMatched_collarDock_noCollision

end Poincare4DModern.Core
