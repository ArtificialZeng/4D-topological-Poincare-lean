import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_OutCor_05A4_CollarParity4D
import Poincare4DModern.Core.OAI_SwarmSep_ExteriorCollar4D

/-!
# Frontier #3 Stage-4 `Sub2.5` — `OutCor_05A5`: Degree-1 Normal-Bundle Torus Twist Diffeomorphisms
(`BKKPR15_16Stage4_SwarmP1AF3_OutCor_05A5_TorusTwistDiffeo4D`)

Constructs the global `C^∞` fiber-preserving degree-1 normal-bundle self-diffeomorphisms
`outCorTwistTorus side inv` (`side = false`: `Ψ_A`, `side = true`: `Ψ_B`) on
`outCorTorusBallDom := {z ∈ torusThickOpenDom | ‖torusThickInvV z‖ < 3/2}`:
1. Smooth (`ContDiffOn ℝ ∞`), bijective with exact inverse `outCorTwistTorus side (!inv)`.
2. Preserves `modelPuncturedTorus4D` and `modelPuncturedTorus4DInt` setwise.
3. Fixes the puncture seam `torusPuncturedBdry` pointwise.
4. Fixes the opposite attaching basis pointwise (`Ψ_B` fixes `torusBasisAMap`; `Ψ_A` fixes
   `torusBasisBMap`).
5. Defines the orthogonal torus frame `outCorTorusFrame ∈ SO(4)` and the continuous degree-1
   lift angle `outCorTwistLiftAngle` consumed by `OutCor_05A6_TorusTwistNoGo4D`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical BigOperators

/-- Cartesian degree-1 bump angle on `S¹` (`= 0` for `u 1 ≤ 0` or `u 0 ≥ 1/2`, `= 2π` for `u 1 > 0, u 0 ≤ -1/2`). -/
def outCorTwistAngle (u : Euc 2) : ℝ :=
  if 0 < u 1 then 2 * Real.pi * Real.smoothTransition (1 / 2 - u 0) else 0

/-- Smooth normal-fiber rotation `v ↦ rotAngle2D (±outCorTwistAngle u) v` on `{‖u‖ > 1/2} × ℝ²`. -/
def outCorTwistRot (inv : Bool) (u v : Euc 2) : Euc 2 :=
  rotAngle2D (if inv then -outCorTwistAngle u else outCorTwistAngle u) v

lemma rotAngle2D_two_pi (v : Euc 2) : rotAngle2D (2 * Real.pi) v = v := by
  ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_two_pi, Real.sin_two_pi]

lemma rotAngle2D_neg_two_pi (v : Euc 2) : rotAngle2D (-(2 * Real.pi)) v = v := by
  ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_neg, Real.sin_neg, Real.cos_two_pi, Real.sin_two_pi]

lemma outCorTwistRot_inv_left (inv : Bool) (u v : Euc 2) :
    outCorTwistRot (!inv) u (outCorTwistRot inv u v) = v := by
  unfold outCorTwistRot
  rw [← rotAngle2D_add]
  cases inv <;> simp [rotAngle2D_zero]

lemma norm_outCorTwistRot (inv : Bool) (u v : Euc 2) : ‖outCorTwistRot inv u v‖ = ‖v‖ :=
  norm_rotAngle2D _ _

lemma outCorTwistRot_eq_id_of_abs_gt_half (inv : Bool) {u : Euc 2} (hu : 1 / 2 < |u 0|) (v : Euc 2) :
    outCorTwistRot inv u v = v := by
  unfold outCorTwistRot outCorTwistAngle
  by_cases h1 : 0 < u 1
  · simp only [h1, ↓reduceIte]
    rcases lt_abs.mp hu with hpos | hneg
    · have h0 : Real.smoothTransition (1 / 2 - u 0) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [h0, mul_zero]; cases inv <;> simp [rotAngle2D_zero]
    · have h1' : Real.smoothTransition (1 / 2 - u 0) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      rw [h1', mul_one]; cases inv <;> simp [rotAngle2D_two_pi, rotAngle2D_neg_two_pi]
  · simp only [h1, ↓reduceIte]; cases inv <;> simp [rotAngle2D_zero]

lemma contDiffOn_outCorTwistRot (inv : Bool) :
    ContDiffOn ℝ ∞ (fun p : Euc 2 × Euc 2 => outCorTwistRot inv p.1 p.2)
      ({u : Euc 2 | 1 / 2 < ‖u‖} ×ˢ Set.univ) := by
  intro p hp
  have h12 : (1 / 2 : ℝ) < ‖p.1‖ := hp.1
  have hAt : ContDiffAt ℝ ∞ (fun q : Euc 2 × Euc 2 => outCorTwistRot inv q.1 q.2) p := by
    by_cases hy : 0 < p.1 1
    · have hOp : IsOpen {q : Euc 2 × Euc 2 | 0 < q.1 1} :=
        isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_fst)
      have hev : (fun q : Euc 2 × Euc 2 => outCorTwistRot inv q.1 q.2) =ᶠ[𝓝 p]
          fun q => rotAngle2D (if inv then -(2 * Real.pi * Real.smoothTransition (1 / 2 - q.1 0))
            else 2 * Real.pi * Real.smoothTransition (1 / 2 - q.1 0)) q.2 := by
        filter_upwards [hOp.mem_nhds hy] with q hq
        simp [outCorTwistRot, outCorTwistAngle, hq]
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      have hθ : ContDiff ℝ ∞ (fun q : Euc 2 × Euc 2 =>
          if inv then -(2 * Real.pi * Real.smoothTransition (1 / 2 - q.1 0))
          else 2 * Real.pi * Real.smoothTransition (1 / 2 - q.1 0)) := by
        have hst : ContDiff ℝ ∞ (fun q : Euc 2 × Euc 2 =>
            2 * Real.pi * Real.smoothTransition (1 / 2 - q.1 0)) :=
          contDiff_const.mul (Real.smoothTransition.contDiff.comp
            (contDiff_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst)))
        cases inv <;> [exact hst; exact hst.neg]
      have hv0 : ContDiff ℝ ∞ (fun q : Euc 2 × Euc 2 => q.2 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
      have hv1 : ContDiff ℝ ∞ (fun q : Euc 2 × Euc 2 => q.2 1) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
      have hpi : ContDiff ℝ ∞ (fun q : Euc 2 × Euc 2 => fun i : Fin 2 =>
          (rotAngle2D (if inv then -(2 * Real.pi * Real.smoothTransition (1 / 2 - q.1 0))
            else 2 * Real.pi * Real.smoothTransition (1 / 2 - q.1 0)) q.2) i) := by
        refine contDiff_pi.mpr fun i => ?_
        fin_cases i
        · exact ((Real.contDiff_cos.comp hθ).mul hv0).sub ((Real.contDiff_sin.comp hθ).mul hv1)
        · exact ((Real.contDiff_sin.comp hθ).mul hv0).add ((Real.contDiff_cos.comp hθ).mul hv1)
      exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi).contDiffAt
    · by_cases hy' : p.1 1 < 0
      · have hOp : IsOpen {q : Euc 2 × Euc 2 | q.1 1 < 0} :=
          isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_fst) continuous_const
        have hev : (fun q : Euc 2 × Euc 2 => outCorTwistRot inv q.1 q.2) =ᶠ[𝓝 p] Prod.snd := by
          filter_upwards [hOp.mem_nhds hy'] with q hq
          have hnot : ¬ (0 < q.1 1) := not_lt.mpr hq.le
          simp only [outCorTwistRot, outCorTwistAngle, hnot, ↓reduceIte]
          cases inv <;> simp [rotAngle2D_zero]
        exact contDiff_snd.contDiffAt.congr_of_eventuallyEq hev
      · have hy0 : p.1 1 = 0 := le_antisymm (not_lt.mp hy) (not_lt.mp hy')
        have habs : (1 / 2 : ℝ) < |p.1 0| := by
          have hsq : ‖p.1‖ ^ 2 = |p.1 0| ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hy0]; simp [Real.norm_eq_abs]
          nlinarith [norm_nonneg p.1, abs_nonneg (p.1 0)]
        have hOp : IsOpen {q : Euc 2 × Euc 2 | 1 / 2 < |q.1 0|} :=
          isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst).abs
        have hev : (fun q : Euc 2 × Euc 2 => outCorTwistRot inv q.1 q.2) =ᶠ[𝓝 p] Prod.snd := by
          filter_upwards [hOp.mem_nhds habs] with q hq
          exact outCorTwistRot_eq_id_of_abs_gt_half inv hq q.2
        exact contDiff_snd.contDiffAt.congr_of_eventuallyEq hev
  exact hAt.contDiffWithinAt

/-- Open normal-ball neighborhood of `modelPuncturedTorus4D` preserved bijectively by `outCorTwistTorus`. -/
def outCorTorusBallDom : Set Euc4 :=
  {z : Euc4 | z ∈ torusThickOpenDom ∧ ‖torusThickInvV z‖ < 3 / 2}

lemma isOpen_outCorTorusBallDom : IsOpen outCorTorusBallDom := by
  have hv : ContinuousOn torusThickInvV torusThickOpenDom :=
    ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
  exact hv.norm.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Iio

lemma modelPuncturedTorus4D_subset_ballDom : modelPuncturedTorus4D ⊆ outCorTorusBallDom := by
  rintro _ ⟨⟨⟨θ, φ⟩, v⟩, _, rfl⟩
  have hv := mem_closedBall_zero_iff.mp v.2
  refine ⟨torusThickMap_mem_openDom (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) hv, ?_⟩
  rw [(torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) hv).2.2]
  linarith

/-- Global `C^∞` degree-1 normal-bundle twist on `outCorTorusBallDom` (`side = false`: `Ψ_A`, `side = true`: `Ψ_B`). -/
def outCorTwistTorus (side inv : Bool) (z : Euc4) : Euc4 :=
  torusThickMap (torusThickInvTheta z) (torusThickInvPhi z)
    (outCorTwistRot inv (if side then torusThickInvPhi z else torusThickInvTheta z) (torusThickInvV z))

lemma outCor_torusThickInv_leftInverse_open {θ φ v : Euc 2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv0 : |v 0| < 2) (hv1 : |v 1| < 2) :
    torusThickInvTheta (torusThickMap θ φ v) = θ ∧
    torusThickInvPhi (torusThickMap θ φ v) = φ ∧
    torusThickInvV (torusThickMap θ φ v) = v ∧
    torusThickMap θ φ v ∈ torusThickOpenDom := by
  have hc0 : 0 < 1 + (1 / 4 : ℝ) * v 0 := by linarith [(abs_lt.mp hv0).1]
  have hc1 : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith [(abs_lt.mp hv1).1]
  have hn1 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ = 1 + (1 / 4 : ℝ) * v 0 := by
    unfold torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, hθ, mul_one, abs_of_pos hc0]
  have hn2 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ = 1 + (1 / 4 : ℝ) * v 1 := by
    unfold torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, hφ, mul_one, abs_of_pos hc1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold torusThickInvTheta; rw [hn1]; unfold torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]
  · unfold torusThickInvPhi; rw [hn2]; unfold torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hc1.ne', one_smul]
  · ext i; unfold torusThickInvV; rw [hn1, hn2]; fin_cases i <;> simp
  · exact ⟨by linarith [(abs_lt.mp hv0).1], by linarith [(abs_lt.mp hv0).2],
      by linarith [(abs_lt.mp hv1).1], by linarith [(abs_lt.mp hv1).2]⟩

lemma outCorTwistTorus_on_thick (side inv : Bool) {θ φ v : Euc 2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ < 3 / 2) :
    outCorTwistTorus side inv (torusThickMap θ φ v) =
      torusThickMap θ φ (outCorTwistRot inv (if side then φ else θ) v) := by
  have hv0 : |v 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt (by linarith)
  have hv1 : |v 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt (by linarith)
  obtain ⟨h1, h2, h3, _⟩ := outCor_torusThickInv_leftInverse_open hθ hφ hv0 hv1
  unfold outCorTwistTorus
  rw [h1, h2, h3]

lemma outCorTwistTorus_mapsTo_ballDom (side inv : Bool) :
    Set.MapsTo (outCorTwistTorus side inv) outCorTorusBallDom outCorTorusBallDom := by
  intro z hz
  have h1 : ‖torusThickInvTheta z‖ = 1 := by
    unfold torusThickInvTheta; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hz.1.1])),
      inv_mul_cancel₀ (by linarith [hz.1.1])]
  have h2 : ‖torusThickInvPhi z‖ = 1 := by
    unfold torusThickInvPhi; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hz.1.2.2.1])),
      inv_mul_cancel₀ (by linarith [hz.1.2.2.1])]
  set v' := outCorTwistRot inv (if side then torusThickInvPhi z else torusThickInvTheta z) (torusThickInvV z)
  have hv' : ‖v'‖ < 3 / 2 := by rw [norm_outCorTwistRot]; exact hz.2
  have hv0 : |v' 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' 0).trans_lt (by linarith)
  have hv1 : |v' 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' 1).trans_lt (by linarith)
  obtain ⟨_, _, hinvV, hdom⟩ := outCor_torusThickInv_leftInverse_open h1 h2 hv0 hv1
  exact ⟨hdom, by rw [outCorTwistTorus, hinvV]; exact hv'⟩

lemma outCorTwistTorus_leftInv (side inv : Bool) {z : Euc4} (hz : z ∈ outCorTorusBallDom) :
    outCorTwistTorus side (!inv) (outCorTwistTorus side inv z) = z := by
  have h1 : ‖torusThickInvTheta z‖ = 1 := by
    unfold torusThickInvTheta; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hz.1.1])),
      inv_mul_cancel₀ (by linarith [hz.1.1])]
  have h2 : ‖torusThickInvPhi z‖ = 1 := by
    unfold torusThickInvPhi; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hz.1.2.2.1])),
      inv_mul_cancel₀ (by linarith [hz.1.2.2.1])]
  have hv' : ‖outCorTwistRot inv (if side then torusThickInvPhi z else torusThickInvTheta z) (torusThickInvV z)‖ < 3 / 2 := by
    rw [norm_outCorTwistRot]; exact hz.2
  change outCorTwistTorus side (!inv)
    (torusThickMap (torusThickInvTheta z) (torusThickInvPhi z)
      (outCorTwistRot inv (if side then torusThickInvPhi z else torusThickInvTheta z) (torusThickInvV z))) = z
  rw [outCorTwistTorus_on_thick side (!inv) h1 h2 hv',
    outCorTwistRot_inv_left, torusThickMap_rightInverse hz.1]

lemma outCorTwistTorus_contDiffOn (side inv : Bool) :
    ContDiffOn ℝ ∞ (outCorTwistTorus side inv) outCorTorusBallDom := by
  intro z hz
  have hInvAt : ContDiffAt ℝ ∞ (fun w => (torusThickInvTheta w, torusThickInvPhi w, torusThickInvV w)) z :=
    contDiffOn_torusThickInv.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz.1)
  have hθ : ContDiffAt ℝ ∞ torusThickInvTheta z := contDiff_fst.contDiffAt.comp z hInvAt
  have hφ : ContDiffAt ℝ ∞ torusThickInvPhi z := (contDiff_fst.comp contDiff_snd).contDiffAt.comp z hInvAt
  have hV : ContDiffAt ℝ ∞ torusThickInvV z := (contDiff_snd.comp contDiff_snd).contDiffAt.comp z hInvAt
  have hRot : ContDiffAt ℝ ∞ (fun w => outCorTwistRot inv
      (if side then torusThickInvPhi w else torusThickInvTheta w) (torusThickInvV w)) z := by
    have hArg : ContDiffAt ℝ ∞ (fun w => (if side then torusThickInvPhi w else torusThickInvTheta w, torusThickInvV w)) z := by
      cases side
      · simpa using hθ.prodMk hV
      · simpa using hφ.prodMk hV
    have hmem : (if side then torusThickInvPhi z else torusThickInvTheta z, torusThickInvV z) ∈
        {u : Euc 2 | 1 / 2 < ‖u‖} ×ˢ Set.univ := by
      refine ⟨?_, trivial⟩
      have hn : ‖if side then torusThickInvPhi z else torusThickInvTheta z‖ = 1 := by
        cases side
        · simp only [Bool.false_eq_true, ↓reduceIte, torusThickInvTheta]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hz.1.1])), inv_mul_cancel₀ (by linarith [hz.1.1])]
        · simp only [↓reduceIte, torusThickInvPhi]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hz.1.2.2.1])), inv_mul_cancel₀ (by linarith [hz.1.2.2.1])]
      change (1 / 2 : ℝ) < ‖if side then torusThickInvPhi z else torusThickInvTheta z‖
      rw [hn]; norm_num
    have hOp : IsOpen ({u : Euc 2 | 1 / 2 < ‖u‖} ×ˢ (Set.univ : Set (Euc 2))) :=
      (isOpen_lt continuous_const continuous_norm).prod isOpen_univ
    have hRot' := ((contDiffOn_outCorTwistRot inv).contDiffAt (hOp.mem_nhds hmem)).comp z hArg
    exact hRot'
  have h0 : ContDiffAt ℝ ∞ (fun w => (outCorTwistRot inv
      (if side then torusThickInvPhi w else torusThickInvTheta w) (torusThickInvV w)) 0) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp z hRot
  have h1 : ContDiffAt ℝ ∞ (fun w => (outCorTwistRot inv
      (if side then torusThickInvPhi w else torusThickInvTheta w) (torusThickInvV w)) 1) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp z hRot
  have hA := ((contDiffAt_const (c := (1 : ℝ))).add ((contDiffAt_const (c := (1 / 4 : ℝ))).mul h0)).smul hθ
  have hB := ((contDiffAt_const (c := (1 : ℝ))).add ((contDiffAt_const (c := (1 / 4 : ℝ))).mul h1)).smul hφ
  have hFinal := contDiff_euc2ProdToEuc4.contDiffAt.comp z (hA.prodMk hB)
  exact hFinal.contDiffWithinAt

lemma outCorTwistTorus_bijective_fderiv (side inv : Bool) {z : Euc4} (hz : z ∈ outCorTorusBallDom) :
    Function.Bijective (fderiv ℝ (outCorTwistTorus side inv) z) := by
  have h1 := ((outCorTwistTorus_contDiffOn side inv).contDiffAt (isOpen_outCorTorusBallDom.mem_nhds hz)).differentiableAt (by simp)
  have h2 := ((outCorTwistTorus_contDiffOn side (!inv)).contDiffAt
    (isOpen_outCorTorusBallDom.mem_nhds (outCorTwistTorus_mapsTo_ballDom side inv hz))).differentiableAt (by simp)
  have hcomp : (fderiv ℝ (outCorTwistTorus side (!inv)) (outCorTwistTorus side inv z)).comp
      (fderiv ℝ (outCorTwistTorus side inv) z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z h2 h1]
    have hev : (outCorTwistTorus side (!inv) ∘ outCorTwistTorus side inv) =ᶠ[𝓝 z] id := by
      filter_upwards [isOpen_outCorTorusBallDom.mem_nhds hz] with y hy
      exact outCorTwistTorus_leftInv side inv hy
    rw [hev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (outCorTwistTorus side inv) z) := fun u v huv => by
    have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L u) hcomp
    have h' := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this h'
    rw [← this, huv, h']
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma outCorTwistTorus_injOn (side inv : Bool) : Set.InjOn (outCorTwistTorus side inv) outCorTorusBallDom := by
  intro x hx y hy h
  rw [← outCorTwistTorus_leftInv side inv hx, ← outCorTwistTorus_leftInv side inv hy, h]

lemma outCorTwistTorus_image_modelPuncturedTorus4D (side inv : Bool) :
    outCorTwistTorus side inv '' modelPuncturedTorus4D = modelPuncturedTorus4D := by
  have hsub (b : Bool) : outCorTwistTorus side b '' modelPuncturedTorus4D ⊆ modelPuncturedTorus4D := by
    rintro _ ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, hq, rfl⟩, rfl⟩
    have hv := mem_closedBall_zero_iff.mp v.2
    rw [outCorTwistTorus_on_thick side b (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (by linarith)]
    exact ⟨⟨⟨θ, φ⟩, ⟨outCorTwistRot b (if side then φ.1 else θ.1) v.1,
      mem_closedBall_zero_iff.mpr (by rw [norm_outCorTwistRot]; exact hv)⟩⟩, ⟨hq.1, trivial⟩, rfl⟩
  refine Subset.antisymm (hsub inv) fun z hz => ?_
  have hz' : outCorTwistTorus side (!inv) z ∈ modelPuncturedTorus4D := hsub (!inv) ⟨z, hz, rfl⟩
  refine ⟨outCorTwistTorus side (!inv) z, hz', ?_⟩
  have hinv := outCorTwistTorus_leftInv side (!inv) (modelPuncturedTorus4D_subset_ballDom hz)
  simpa using hinv

lemma outCorTwistTorus_image_modelPuncturedTorus4DInt (side inv : Bool) :
    outCorTwistTorus side inv '' modelPuncturedTorus4DInt = modelPuncturedTorus4DInt := by
  have hsub (b : Bool) : outCorTwistTorus side b '' modelPuncturedTorus4DInt ⊆ modelPuncturedTorus4DInt := by
    rintro _ ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hvopen⟩, rfl⟩, rfl⟩
    have hv : ‖(v : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hvopen
    rw [outCorTwistTorus_on_thick side b (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (by linarith)]
    refine ⟨⟨⟨θ, φ⟩, ⟨outCorTwistRot b (if side then φ.1 else θ.1) v.1,
      mem_closedBall_zero_iff.mpr (by rw [norm_outCorTwistRot]; exact hv.le)⟩⟩,
      ⟨hq, mem_ball_zero_iff.mpr (by rw [norm_outCorTwistRot]; exact hv)⟩, rfl⟩
  refine Subset.antisymm (hsub inv) fun z hz => ?_
  have hmem : z ∈ modelPuncturedTorus4D := by
    rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, _⟩, rfl⟩
    exact ⟨⟨⟨θ, φ⟩, v⟩, ⟨le_of_lt (show (1 / 16 : ℝ) < _ from hq), trivial⟩, rfl⟩
  refine ⟨outCorTwistTorus side (!inv) z, hsub (!inv) ⟨z, hz, rfl⟩, ?_⟩
  have hinv := outCorTwistTorus_leftInv side (!inv) (modelPuncturedTorus4D_subset_ballDom hmem)
  simpa using hinv

lemma outCorTwistTorus_eq_id_seam (side inv : Bool) (q : torusPuncturedBdry) (v : ClosedD2) :
    outCorTwistTorus side inv (torusThickMap q.1.1.1 q.1.2.1 v.1) = torusThickMap q.1.1.1 q.1.2.1 v.1 := by
  have hθ := mem_sphere_zero_iff_norm.mp q.1.1.2
  have hφ := mem_sphere_zero_iff_norm.mp q.1.2.2
  have hv := mem_closedBall_zero_iff.mp v.2
  rw [outCorTwistTorus_on_thick side inv hθ hφ (by linarith)]
  have hcoord (u : BoundaryS1) (hu : ‖(u : Euc 2) - torusBaseE0‖ ^ 2 ≤ 1 / 16) : 1 / 2 < |(u : Euc 2) 0| := by
    have h1 : ‖(u : Euc 2)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp u.2]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1 hu
    simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs] at h1 hu
    have hgt : (1 / 2 : ℝ) < (u : Euc 2) 0 := by nlinarith
    exact hgt.trans_le (le_abs_self _)
  have hq := q.2
  change ‖(q.1.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(q.1.2 : Euc 2) - torusBaseE0‖ ^ 2 = 1 / 16 at hq
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [outCorTwistRot_eq_id_of_abs_gt_half inv (hcoord q.1.1 (by nlinarith [sq_nonneg ‖(q.1.2 : Euc 2) - torusBaseE0‖]))]
  · simp only [↓reduceIte]
    rw [outCorTwistRot_eq_id_of_abs_gt_half inv (hcoord q.1.2 (by nlinarith [sq_nonneg ‖(q.1.1 : Euc 2) - torusBaseE0‖]))]

lemma outCor_cos_small_gt_half {x : ℝ} (hx : |x| ≤ 1 / 8) : 1 / 2 < Real.cos x := by
  have hle : (1 : ℝ) - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
  have hsq : x ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith [(abs_le.mp hx).1, (abs_le.mp hx).2]
  linarith

lemma outCorTwistTorus_true_basisA (inv : Bool) (p : attachingRegion) :
    outCorTwistTorus true inv (torusBasisAMap p) = torusBasisAMap p := by
  unfold torusBasisAMap
  have hθ : ‖p.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hφ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0‖ < 3 / 2 := by
    rw [norm_rotAngle2D, norm_torusBaseE0]; norm_num
  rw [outCorTwistTorus_on_thick true inv hθ hφ hv]
  simp only [↓reduceIte]
  have ha : |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 0| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num)]
    have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    linarith
  have habs : 1 / 2 < |(rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0) 0| := by
    simp only [rotAngle2D, torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, mul_one,
      mul_zero, sub_zero, abs_neg]
    exact (outCor_cos_small_gt_half ha).trans_le (le_abs_self _)
  rw [outCorTwistRot_eq_id_of_abs_gt_half inv habs]

lemma outCorTwistTorus_false_basisB (inv : Bool) (p : attachingRegion) :
    outCorTwistTorus false inv (torusBasisBMap p) = torusBasisBMap p := by
  unfold torusBasisBMap
  have hθ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hφ : ‖p.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0‖ < 3 / 2 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]; norm_num
  rw [outCorTwistTorus_on_thick false inv hθ hφ hv]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have ha : |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 0| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num)]
    have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    linarith
  have habs : 1 / 2 < |(rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0) 0| := by
    simp only [rotAngle2D, torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, mul_one,
      mul_zero, sub_zero, abs_neg]
    exact (outCor_cos_small_gt_half ha).trans_le (le_abs_self _)
  rw [outCorTwistRot_eq_id_of_abs_gt_half inv habs]

/-- Orthogonal torus frame `[e_θ⊥, -e_φ⊥, e_θ, e_φ] ∈ SO(4)` at `(θ, φ) ∈ S¹ × S¹`. -/
def outCorTorusFrame (θ φ : Euc 2) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![-θ 1, 0,    θ 0, 0],
    ![ θ 0, 0,    θ 1, 0],
    ![0,    φ 1,  0,   φ 0],
    ![0,   -φ 0,  0,   φ 1]]

lemma outCorTorusFrame_isSO4 {θ φ : Euc 2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) :
    OutCorIsSO4 (outCorTorusFrame θ φ) := by
  have h1 : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq θ; rw [Fin.sum_univ_two, hθ] at this; simpa [Real.norm_eq_abs] using this.symm
  have h2 : φ 0 ^ 2 + φ 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq φ; rw [Fin.sum_univ_two, hφ] at this; simpa [Real.norm_eq_abs] using this.symm
  constructor
  · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]; simp only [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> (simp [outCorTorusFrame]; try (first | linear_combination h1 | linear_combination h2 | ring))
  · rw [outCor_det_fin4]; simp [outCorTorusFrame]
    linear_combination (θ 0 ^ 2 + θ 1 ^ 2) * h2 + h1

/-- Continuous degree-1 angle lift `s : [0, 1] → ℝ` (`s 0 = 0`, `s 1 = 2π`) matching `outCorTwistAngle (outCorCirclePt t)` mod `2π`. -/
def outCorTwistLiftAngle (t : unitInterval) : ℝ :=
  if (t : ℝ) ≤ 1 / 2 then 2 * Real.pi * Real.smoothTransition (1 / 2 - Real.cos (2 * Real.pi * t))
  else 2 * Real.pi

lemma outCorTwistLiftAngle_props :
    Continuous outCorTwistLiftAngle ∧ outCorTwistLiftAngle 0 = 0 ∧ outCorTwistLiftAngle 1 = 2 * Real.pi ∧
    ∀ t : unitInterval,
      Real.cos (outCorTwistAngle (outCorCirclePt t)) = Real.cos (outCorTwistLiftAngle t) ∧
      Real.sin (outCorTwistAngle (outCorCirclePt t)) = Real.sin (outCorTwistLiftAngle t) := by
  have hc : Continuous outCorTwistLiftAngle := by
    refine Continuous.if_le ?_ continuous_const continuous_subtype_val continuous_const ?_
    · exact continuous_const.mul (Real.smoothTransition.continuous.comp
        (continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val))))
    · intro t ht
      have hcos : Real.cos (2 * Real.pi * (t : ℝ)) = -1 := by
        rw [ht, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
      rw [hcos, Real.smoothTransition.one_of_one_le (by norm_num), mul_one]
  refine ⟨hc, ?_, ?_, fun t => ?_⟩
  · unfold outCorTwistLiftAngle
    have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
    have hle0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [h0, hle0, ↓reduceIte, mul_zero, Real.cos_zero]
    rw [Real.smoothTransition.zero_of_nonpos (by norm_num), mul_zero]
  · unfold outCorTwistLiftAngle
    have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
    have hgt1 : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
    simp only [h1, hgt1, ↓reduceIte]
  · have h0c : outCorCirclePt t 0 = Real.cos (2 * Real.pi * (t : ℝ)) := rfl
    have h1c : outCorCirclePt t 1 = Real.sin (2 * Real.pi * (t : ℝ)) := rfl
    unfold outCorTwistAngle outCorTwistLiftAngle
    rw [h0c, h1c]
    by_cases ht0 : (t : ℝ) = 0
    · have hle0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
      simp only [ht0, mul_zero, Real.sin_zero, Real.cos_zero, lt_irrefl, hle0, ↓reduceIte]
      rw [Real.smoothTransition.zero_of_nonpos (by norm_num), mul_zero]
      exact ⟨Real.cos_zero.symm, Real.sin_zero.symm⟩
    · by_cases ht : (t : ℝ) < 1 / 2
      · have hpos : 0 < Real.sin (2 * Real.pi * (t : ℝ)) :=
          Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.two_pi_pos (lt_of_le_of_ne t.2.1 (Ne.symm ht0)))
            (by nlinarith [Real.pi_pos])
        simp only [hpos, ht.le, ↓reduceIte, and_self]
      · have hle : ¬ (0 < Real.sin (2 * Real.pi * (t : ℝ))) := by
          have hge : Real.pi ≤ 2 * Real.pi * (t : ℝ) := by nlinarith [not_lt.mp ht, Real.pi_pos]
          have hle2 : 2 * Real.pi * (t : ℝ) ≤ 2 * Real.pi := by nlinarith [t.2.2, Real.pi_pos]
          have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * Real.pi * (t : ℝ) - Real.pi)
            (by linarith) (by linarith)
          rw [Real.sin_sub_pi] at hsin
          exact not_lt.mpr (by linarith)
        by_cases heq : (t : ℝ) = 1 / 2
        · simp only [hle, le_of_eq heq, ↓reduceIte]
          rw [heq, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi,
            Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 1 / 2 - -1),
            mul_one, Real.cos_zero, Real.cos_two_pi, Real.sin_zero, Real.sin_two_pi]
          exact ⟨rfl, rfl⟩
        · have hgt : ¬ ((t : ℝ) ≤ 1 / 2) := not_le.mpr (lt_of_le_of_ne (not_lt.mp ht) (Ne.symm heq))
          simp only [hle, hgt, ↓reduceIte, Real.cos_zero, Real.cos_two_pi, Real.sin_zero, Real.sin_two_pi, and_self]

/-- Elementary derivative at `0` of `f s * g s` when `f` is continuous at `0`, `g 0 = 0`, and `HasDerivAt g g' 0`. -/
lemma outCor_hasDerivAt_mul_zero {f g : ℝ → ℝ} {g' : ℝ}
    (hf : ContinuousAt f 0) (hg : HasDerivAt g g' 0) (hg0 : g 0 = 0) :
    HasDerivAt (fun s => f s * g s) (f 0 * g') 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have heq : slope (fun t => f t * g t) 0 = fun s => f s * slope g 0 s := by
    funext s; simp [slope_def_field, hg0]; ring
  rw [heq]
  exact (hf.tendsto.mono_left nhdsWithin_le_nhds).mul (hasDerivAt_iff_tendsto_slope.mp hg)

/-- Normal-plane rotation matrix `diag(I₂, R(θ)) ∈ SO(4)`. -/
def outCorDiagNormalRot (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1, 0, 0, 0],
    ![0, 1, 0, 0],
    ![0, 0, Real.cos θ, -Real.sin θ],
    ![0, 0, Real.sin θ,  Real.cos θ]]

lemma outCorDiagNormalRot_isSO4 (θ : ℝ) : OutCorIsSO4 (outCorDiagNormalRot θ) := by
  have hcs := Real.cos_sq_add_sin_sq θ
  constructor
  · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]; simp only [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> (simp [outCorDiagNormalRot]; try (first | linear_combination hcs | ring))
  · rw [outCor_det_fin4]; simp [outCorDiagNormalRot]; linear_combination hcs

/-- Any degree-1 normal-plane rotation `t ↦ diag(I₂, R(s(t)))` (`s(0) = 0, s(1) = 2π`) is **spin-odd**! -/
theorem outCor_spin4_diagNormalRot_not_even {s : unitInterval → ℝ}
    (hs : Continuous s) (hs0 : s 0 = 0) (hs1 : s 1 = 2 * Real.pi) :
    ¬ OutCorGL4LoopEven (fun t => outCorDiagNormalRot (s t)) := by
  have hEq : OutCorGL4LoopEven (fun t => outCorDiagNormalRot (s t)) =
      OutCorSpinLoopEven (fun t => outCorDiagNormalRot (s t)) := by
    unfold OutCorGL4LoopEven outCorAlignDet
    have hd0 : 0 < (outCorDiagNormalRot (s 0)).det := by rw [(outCorDiagNormalRot_isSO4 _).2]; exact one_pos
    simp only [hd0, ↓reduceIte]
    congr 1; funext t; exact outCorGramSchmidt4_eq_self (outCorDiagNormalRot_isSO4 _)
  rw [hEq]
  let q (t : unitInterval) : OutCorUnitQuat :=
    ⟨WithLp.toLp 2 ![Real.cos (s t / 2), Real.sin (s t / 2), 0, 0], by
      have hsq : ‖(WithLp.toLp 2 ![Real.cos (s t / 2), Real.sin (s t / 2), 0, 0] : Euc4)‖ ^ 2 = 1 := by
        rw [outCorEuc4_norm_sq]; simp [Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (s t / 2), Real.sin (s t / 2), 0, 0] : Euc4)]⟩
  let α (t : unitInterval) : OutCorSpin4 := (q t, q t)
  have hqc : Continuous q := by
    refine Continuous.subtype_mk ((EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact Real.continuous_cos.comp (hs.div_const 2)
    · exact Real.continuous_sin.comp (hs.div_const 2)
    · exact continuous_const
    · exact continuous_const
  have hαc : Continuous α := hqc.prodMk hqc
  have hαp (t : unitInterval) : outCorSpin4Mat (α t) = outCorDiagNormalRot (s t) := by
    have hcos : Real.cos (s t / 2) ^ 2 - Real.sin (s t / 2) ^ 2 = Real.cos (s t) := by
      have := (Real.cos_two_mul' (s t / 2)).symm; rwa [show 2 * (s t / 2) = s t by ring] at this
    have hsin : 2 * Real.sin (s t / 2) * Real.cos (s t / 2) = Real.sin (s t) := by
      have := (Real.sin_two_mul (s t / 2)).symm; rwa [show 2 * (s t / 2) = s t by ring] at this
    have hcs := Real.cos_sq_add_sin_sq (s t / 2)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [outCorSpin4Mat, α, q, outCorQuatMul, outCorQuatConj, outCorE4, outCorDiagNormalRot] <;>
      (first | linear_combination hcs | linear_combination hcos |
        linear_combination hsin | linear_combination -hsin | ring)
  rw [outCorSpinLoopEven_iff_any_lift hαc hαp]
  intro heq
  have h0 := congrArg (fun p : OutCorSpin4 => p.1.1 0) heq
  change Real.cos (s 1 / 2) = Real.cos (s 0 / 2) at h0
  rw [hs1, hs0, show 2 * Real.pi / 2 = Real.pi by ring, zero_div, Real.cos_pi, Real.cos_zero] at h0
  norm_num at h0

#print axioms outCorTwistTorus_contDiffOn
#print axioms outCorTwistTorus_image_modelPuncturedTorus4D
#print axioms outCorTwistTorus_eq_id_seam
#print axioms outCorTwistTorus_true_basisA
#print axioms outCorTwistTorus_false_basisB
#print axioms outCor_spin4_diagNormalRot_not_even

end Poincare4DModern.Core
