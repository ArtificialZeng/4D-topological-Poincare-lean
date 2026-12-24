/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwBBPush_01_Model2HitFingerAndFiberInv4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildALead_10_ExteriorShellTorGlueToNeck4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04C_ExitRimToSeamChord4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_06_OffsetWallTipAdapter4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_06_RealWallChartRegularityAndInjOn4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Path Alpha `P₁` Flank-Rim Unifier (`SwP1Wire_01`): Unified A/B-Partner Quarter-Bend to `#235` Exit Rim & Half-Offset Contact
(`BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_01_AandBPartnerFlankRimUnifier4D`)

Compact (`≤ 20 KB`) zero-overlap bridge built strictly on compiled `.olean`s
(`SwBBPush_01`, `ChildALead_10`, `Sub24Prot_04C`, `SwRootWire_06`, `Sub24Seal_06`):
1. **`swP1WireTorusExitChart` & `swP1Wire_torusExitChart_regular`**:
   Unified A-partner (`isB = false`) and B-partner (`isB = true`) `C^∞` torus-exterior coordinate
   chart `p = (s₁, s₂, v) ↦ torusThickMap ...` with an explicit `arcsin` smooth left-inverse,
   proving `InjOn`, `Bijective fderiv`, `torusThickOpenDom`, and `‖torusThickInvV‖ = ‖v‖`.
2. **`swP1Wire_quarterBend_to_torusExitRim4D` & `swP1Wire_twoFlank_quarterBends_and_stage1_lift`**:
   Maps `SwBBPush_01.swBBPush_quarterBend_regularAnnulus` (both excised finger flanks) uniformly
   for BOTH `isB = false` and `isB = true` onto the literal `#235` torus-exterior exit rims
   expected by `ChildALead_10` and `Sub24Prot_04C/04D/04F`, certifies mutual two-flank disjointness
   and `modelPuncturedTorus4D` clearance, and lifts both flanks simultaneously onto any Stage-1
   torus `(st.torusMap j)` via `ChildALead_10.childALead10_lift_torusShell_to_stage1`.
3. **`swP1Wire_halfOffsetA_avoids_v6StepDKbB_and_parBdry_A` & `swP1Wire_unified_AB_halfOffset_contact`**:
   Proves the A-partner (`isB = false`) `GPT-V3B-39` half-offset (`α' = α / 2`, `θ = arcsin (4 α)`)
   mirror: strictly avoids full-width `v6StepDKbB Qv` (zero wall patch!) AND strictly avoids the
   entire own A-branch attaching boundary (`open_disj_bdy`-safe on A self-hits `x = y`), and
   packages BOTH A-partner and B-partner (`SwRootWire_06` + `Sub24Seal_06`) in one unified
   parallel-branch theorem.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Unified A/B Torus-Exterior Coordinate Chart (`swP1WireTorusExitChart`) -/

section UnifiedTorusExitChart

/-- Open box in `(s₁, s₂, v)` coordinates on which `swP1WireTorusExitChart isB θ_p` is a `C^∞`
diffeomorphism onto an open subset of `torusThickOpenDom \ modelPuncturedTorus4D`. -/
def swP1WireTorusExitBox : Set Euc4 :=
  {p : Euc4 | |p 0| < 1 / 2 ∧ |p 1| < 1 ∧ 1 < ‖euc4SndCLM p‖ ∧ ‖euc4SndCLM p‖ < 5 / 4}

/-- Unified torus-exterior coordinate chart for A-partner (`isB = false`) and B-partner
(`isB = true`) matching `SwBBPush_01`'s `(s₁, s₂, v)` and `ChildALead_10`/`Sub24Prot_04C`'s
`#235` torus exit-rim parameterization verbatim. -/
def swP1WireTorusExitChart (isB : Bool) (θ_p : BoundaryS1) (p : Euc4) : Euc4 :=
  if isB then
    torusThickMap (rotAngle2D (p 1) torusAntiE0) (rotAngle2D (p 0) θ_p.1) (euc4SndCLM p)
  else
    torusThickMap (rotAngle2D (p 0) θ_p.1) (rotAngle2D (p 1) torusAntiE0) (euc4SndCLM p)

/-- Explicit smooth left-inverse of `swP1WireTorusExitChart isB θ_p` on `torusThickOpenDom`. -/
def swP1WireTorusExitInv (isB : Bool) (θ_p : BoundaryS1) (z : Euc4) : Euc4 :=
  let u_p := if isB then torusThickInvPhi z else torusThickInvTheta z
  let u_a := if isB then torusThickInvTheta z else torusThickInvPhi z
  let v := torusThickInvV z
  euc2ProdToEuc4
    (WithLp.toLp 2 ![Real.arcsin (θ_p.1 0 * u_p 1 - θ_p.1 1 * u_p 0), Real.arcsin (-u_a 1)], v)

private lemma swP1Wire_euc4Fst_mk (u v : Euc 2) : euc4FstCLM (euc2ProdToEuc4 (u, v)) = u :=
  congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 (u, v))

private lemma swP1Wire_euc4Snd_mk (u v : Euc 2) : euc4SndCLM (euc2ProdToEuc4 (u, v)) = v :=
  congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 (u, v))

private lemma swP1Wire_euc2ProdToEuc4_norm_sq (u v : Euc 2) :
    ‖euc2ProdToEuc4 (u, v)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [euc2ProdToEuc4, mkEuc4]
  ring

private lemma swP1Wire_sin_cross_rot (θ_p : BoundaryS1) (t : ℝ) :
    θ_p.1 0 * (rotAngle2D t θ_p.1) 1 - θ_p.1 1 * (rotAngle2D t θ_p.1) 0 = Real.sin t := by
  have h1 : ‖θ_p.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ_p.2
  have hsq : θ_p.1 0 ^ 2 + θ_p.1 1 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq θ_p.1
    rw [Fin.sum_univ_two, h1, one_pow] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    exact h.symm
  simp only [rotAngle2D, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc θ_p.1 0 * (Real.sin t * θ_p.1 0 + Real.cos t * θ_p.1 1) -
        θ_p.1 1 * (Real.cos t * θ_p.1 0 - Real.sin t * θ_p.1 1)
      = Real.sin t * (θ_p.1 0 ^ 2 + θ_p.1 1 ^ 2) := by ring
    _ = Real.sin t := by rw [hsq, mul_one]

private lemma swP1Wire_contDiff_rotAngle2D (v₀ : Euc 2) {f : Euc4 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : Euc4 => rotAngle2D (f p) v₀) := by
  have hEq : (fun p : Euc4 => rotAngle2D (f p) v₀) =
      fun p => (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![Real.cos (f p) * v₀ 0 - Real.sin (f p) * v₀ 1,
          Real.sin (f p) * v₀ 0 + Real.cos (f p) * v₀ 1] := by
    funext p; ext i; fin_cases i <;> simp [rotAngle2D]
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
    (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact ((Real.contDiff_cos.comp hf).mul contDiff_const).sub
      ((Real.contDiff_sin.comp hf).mul contDiff_const)
  · exact ((Real.contDiff_sin.comp hf).mul contDiff_const).add
      ((Real.contDiff_cos.comp hf).mul contDiff_const)

private lemma swP1Wire_abs_sin_lt_one {t : ℝ} (ht : |t| < 1) : |Real.sin t| < 1 := by
  have hpi := Real.pi_gt_three
  have ht' := abs_lt.mp ht
  have hmem : t ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hlo : -1 < Real.sin t := by
    rw [show (-1 : ℝ) = Real.sin (-(Real.pi / 2)) by rw [Real.sin_neg, Real.sin_pi_div_two]]
    exact Real.strictMonoOn_sin ⟨le_rfl, by linarith⟩ hmem (by linarith)
  have hhi : Real.sin t < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin hmem ⟨by linarith, le_rfl⟩ (by linarith)
  exact abs_lt.mpr ⟨hlo, hhi⟩

/-- Complete regularity package for `swP1WireTorusExitChart isB θ_p` on `swP1WireTorusExitBox`:
open domain, global `C^∞`, `torusThickOpenDom` membership with exact `‖torusThickInvV‖ = ‖snd‖`,
exact left-inverse `swP1WireTorusExitInv`, global `InjOn`, and pointwise `Bijective fderiv`. -/
theorem swP1Wire_torusExitChart_regular (isB : Bool) (θ_p : BoundaryS1) :
    IsOpen swP1WireTorusExitBox ∧
    ContDiff ℝ ∞ (swP1WireTorusExitChart isB θ_p) ∧
    (∀ p ∈ swP1WireTorusExitBox,
      swP1WireTorusExitChart isB θ_p p ∈ torusThickOpenDom ∧
      ‖torusThickInvV (swP1WireTorusExitChart isB θ_p p)‖ = ‖euc4SndCLM p‖ ∧
      (if isB then torusThickInvTheta (swP1WireTorusExitChart isB θ_p p)
        else torusThickInvPhi (swP1WireTorusExitChart isB θ_p p)) =
        rotAngle2D (p 1) torusAntiE0 ∧
      swP1WireTorusExitInv isB θ_p (swP1WireTorusExitChart isB θ_p p) = p) ∧
    Set.InjOn (swP1WireTorusExitChart isB θ_p) swP1WireTorusExitBox ∧
    (∀ p ∈ swP1WireTorusExitBox, Function.Bijective (fderiv ℝ (swP1WireTorusExitChart isB θ_p) p)) := by
  have hOpen : IsOpen swP1WireTorusExitBox := by
    have h0 : Continuous (fun p : Euc4 => |p 0|) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs
    have h1 : Continuous (fun p : Euc4 => |p 1|) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs
    exact (isOpen_lt h0 continuous_const).inter ((isOpen_lt h1 continuous_const).inter
      ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const)))
  have hCd : ContDiff ℝ ∞ (swP1WireTorusExitChart isB θ_p) := by
    have h0 : ContDiff ℝ ∞ (fun p : Euc4 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
    have h1 : ContDiff ℝ ∞ (fun p : Euc4 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
    have hr0 := swP1Wire_contDiff_rotAngle2D θ_p.1 h0
    have hr1 := swP1Wire_contDiff_rotAngle2D torusAntiE0 h1
    have htm : ∀ {f₁ f₂ f₃ : Euc4 → Euc 2},
        ContDiff ℝ ∞ f₁ → ContDiff ℝ ∞ f₂ → ContDiff ℝ ∞ f₃ →
        ContDiff ℝ ∞ (fun p => torusThickMap (f₁ p) (f₂ p) (f₃ p)) := fun {f₁ f₂ f₃} hf₁ hf₂ hf₃ => by
      have hv0 : ContDiff ℝ ∞ (fun p => (f₃ p) 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hf₃
      have hv1 : ContDiff ℝ ∞ (fun p => (f₃ p) 1) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hf₃
      exact euc2ProdToEuc4CLM.contDiff.comp
        (((contDiff_const.add (contDiff_const.mul hv0)).smul hf₁).prodMk
          ((contDiff_const.add (contDiff_const.mul hv1)).smul hf₂))
    unfold swP1WireTorusExitChart
    cases isB
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact htm hr0 hr1 euc4SndCLM.contDiff
    · simp only [↓reduceIte]; exact htm hr1 hr0 euc4SndCLM.contDiff
  have hProps : ∀ p ∈ swP1WireTorusExitBox,
      swP1WireTorusExitChart isB θ_p p ∈ torusThickOpenDom ∧
      ‖torusThickInvV (swP1WireTorusExitChart isB θ_p p)‖ = ‖euc4SndCLM p‖ ∧
      (if isB then torusThickInvTheta (swP1WireTorusExitChart isB θ_p p)
        else torusThickInvPhi (swP1WireTorusExitChart isB θ_p p)) =
        rotAngle2D (p 1) torusAntiE0 ∧
      swP1WireTorusExitInv isB θ_p (swP1WireTorusExitChart isB θ_p p) = p := by
    intro p hp
    have hθp : ‖rotAngle2D (p 0) θ_p.1‖ = 1 := by
      rw [norm_rotAngle2D, mem_sphere_zero_iff_norm.mp θ_p.2]
    have hθa : ‖rotAngle2D (p 1) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D, norm_torusAntiE0]
    have hvi (i : Fin 2) : |(euc4SndCLM p) i| < 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM p) i).trans_lt (hp.2.2.2.trans (by norm_num))
    have hInvParts : swP1WireTorusExitChart isB θ_p p ∈ torusThickOpenDom ∧
        (if isB then torusThickInvPhi (swP1WireTorusExitChart isB θ_p p)
          else torusThickInvTheta (swP1WireTorusExitChart isB θ_p p)) = rotAngle2D (p 0) θ_p.1 ∧
        (if isB then torusThickInvTheta (swP1WireTorusExitChart isB θ_p p)
          else torusThickInvPhi (swP1WireTorusExitChart isB θ_p p)) = rotAngle2D (p 1) torusAntiE0 ∧
        torusThickInvV (swP1WireTorusExitChart isB θ_p p) = euc4SndCLM p := by
      cases isB
      · obtain ⟨h1, h2, h3, hdom⟩ := torusThickInv_leftInverse_open hθp hθa (hvi 0) (hvi 1)
        exact ⟨hdom, h1, h2, h3⟩
      · obtain ⟨h1, h2, h3, hdom⟩ := torusThickInv_leftInverse_open hθa hθp (hvi 0) (hvi 1)
        exact ⟨hdom, h2, h1, h3⟩
    have hpi := Real.pi_gt_three
    have h0_lt := abs_lt.mp hp.1
    have h1_lt := abs_lt.mp hp.2.1
    have hLeft : swP1WireTorusExitInv isB θ_p (swP1WireTorusExitChart isB θ_p p) = p := by
      unfold swP1WireTorusExitInv; dsimp only
      rw [hInvParts.2.1, hInvParts.2.2.1, hInvParts.2.2.2, swP1Wire_sin_cross_rot θ_p (p 0)]
      have ha1 : -(rotAngle2D (p 1) torusAntiE0) 1 = Real.sin (p 1) := by
        simp [rotAngle2D_torusAntiE0]
      rw [ha1, Real.arcsin_sin (by linarith) (by linarith), Real.arcsin_sin (by linarith) (by linarith)]
      have hfst : (WithLp.toLp 2 ![p 0, p 1] : Euc 2) = euc4FstCLM p := by
        ext i; fin_cases i <;> rfl
      rw [hfst]
      exact euc2ProdToEuc4_euc4ToEuc2Prod p
    exact ⟨hInvParts.1, by rw [hInvParts.2.2.2], hInvParts.2.2.1, hLeft⟩
  have hInj : Set.InjOn (swP1WireTorusExitChart isB θ_p) swP1WireTorusExitBox := fun p₁ hp₁ p₂ hp₂ hEq => by
    rw [← (hProps p₁ hp₁).2.2.2, ← (hProps p₂ hp₂).2.2.2, hEq]
  have hBij : ∀ p ∈ swP1WireTorusExitBox, Function.Bijective (fderiv ℝ (swP1WireTorusExitChart isB θ_p) p) := by
    intro p hp
    suffices hinj : Function.Injective (fderiv ℝ (swP1WireTorusExitChart isB θ_p) p) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    let y := swP1WireTorusExitChart isB θ_p p
    have hdom : y ∈ torusThickOpenDom := (hProps p hp).1
    have hth_d : DifferentiableAt ℝ torusThickInvTheta y :=
      ((contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).contDiffAt
        (isOpen_torusThickOpenDom.mem_nhds hdom)).differentiableAt (by simp)
    have hph_d : DifferentiableAt ℝ torusThickInvPhi y :=
      (((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).contDiffAt
        (isOpen_torusThickOpenDom.mem_nhds hdom)).differentiableAt (by simp)
    have hv_d : DifferentiableAt ℝ torusThickInvV y :=
      (((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).contDiffAt
        (isOpen_torusThickOpenDom.mem_nhds hdom)).differentiableAt (by simp)
    have hup_d : DifferentiableAt ℝ (fun z => if isB then torusThickInvPhi z else torusThickInvTheta z) y := by
      cases isB <;> simpa using ‹_›
    have hua_d : DifferentiableAt ℝ (fun z => if isB then torusThickInvTheta z else torusThickInvPhi z) y := by
      cases isB <;> simpa using ‹_›
    have harg0_val :
        θ_p.1 0 * (if isB then torusThickInvPhi y else torusThickInvTheta y) 1 -
          θ_p.1 1 * (if isB then torusThickInvPhi y else torusThickInvTheta y) 0 = Real.sin (p 0) := by
      have hθp : ‖rotAngle2D (p 0) θ_p.1‖ = 1 := by rw [norm_rotAngle2D, mem_sphere_zero_iff_norm.mp θ_p.2]
      have hθa : ‖rotAngle2D (p 1) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
      have hvi (i : Fin 2) : |(euc4SndCLM p) i| < 2 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM p) i).trans_lt (hp.2.2.2.trans (by norm_num))
      have hup_eq : (if isB then torusThickInvPhi y else torusThickInvTheta y) = rotAngle2D (p 0) θ_p.1 := by
        cases isB
        · exact (torusThickInv_leftInverse_open hθp hθa (hvi 0) (hvi 1)).1
        · exact (torusThickInv_leftInverse_open hθa hθp (hvi 0) (hvi 1)).2.1
      rw [hup_eq, swP1Wire_sin_cross_rot]
    have harg1_val : -(if isB then torusThickInvTheta y else torusThickInvPhi y) 1 = Real.sin (p 1) := by
      rw [(hProps p hp).2.2.1]; simp [rotAngle2D_torusAntiE0]
    have hsin0_lt := abs_lt.mp (swP1Wire_abs_sin_lt_one (hp.1.trans (by norm_num)))
    have hsin1_lt := abs_lt.mp (swP1Wire_abs_sin_lt_one hp.2.1)
    have hs0_d : DifferentiableAt ℝ (fun z =>
        Real.arcsin (θ_p.1 0 * (if isB then torusThickInvPhi z else torusThickInvTheta z) 1 -
          θ_p.1 1 * (if isB then torusThickInvPhi z else torusThickInvTheta z) 0)) y := by
      have ha_d : DifferentiableAt ℝ (fun z =>
          θ_p.1 0 * (if isB then torusThickInvPhi z else torusThickInvTheta z) 1 -
            θ_p.1 1 * (if isB then torusThickInvPhi z else torusThickInvTheta z) 0) y :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt.comp y hup_d).const_mul _).sub
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.comp y hup_d).const_mul _)
      exact (Real.hasDerivAt_arcsin (by linarith [harg0_val]) (by linarith [harg0_val])).differentiableAt.comp y ha_d
    have hs1_d : DifferentiableAt ℝ (fun z =>
        Real.arcsin (-(if isB then torusThickInvTheta z else torusThickInvPhi z) 1)) y := by
      have ha_d : DifferentiableAt ℝ (fun z =>
          -(if isB then torusThickInvTheta z else torusThickInvPhi z) 1) y :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt.comp y hua_d).neg
      exact (Real.hasDerivAt_arcsin (by linarith [harg1_val]) (by linarith [harg1_val])).differentiableAt.comp y ha_d
    have hInv_d : DifferentiableAt ℝ (swP1WireTorusExitInv isB θ_p) y := by
      have hpair : DifferentiableAt ℝ (fun z =>
          (EuclideanSpace.equiv (Fin 2) ℝ).symm
            ![Real.arcsin (θ_p.1 0 * (if isB then torusThickInvPhi z else torusThickInvTheta z) 1 -
                θ_p.1 1 * (if isB then torusThickInvPhi z else torusThickInvTheta z) 0),
              Real.arcsin (-(if isB then torusThickInvTheta z else torusThickInvPhi z) 1)]) y :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.differentiableAt.comp _
          (differentiableAt_pi.mpr fun i => by fin_cases i; exact hs0_d; exact hs1_d)
      exact euc2ProdToEuc4CLM.differentiableAt.comp _ (hpair.prodMk hv_d)
    have hComp_eq : swP1WireTorusExitInv isB θ_p ∘ swP1WireTorusExitChart isB θ_p =ᶠ[𝓝 p] id :=
      Filter.eventually_of_mem (hOpen.mem_nhds hp) fun x hx => (hProps x hx).2.2.2
    have hfd_comp : (fderiv ℝ (swP1WireTorusExitInv isB θ_p) y).comp
        (fderiv ℝ (swP1WireTorusExitChart isB θ_p) p) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp p hInv_d (hCd.differentiable (by simp) p), hComp_eq.fderiv_eq, fderiv_id]
    intro v₁ v₂ hv
    have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hfd_comp
    have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hfd_comp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, hv, h2]
  exact ⟨hOpen, hCd, hProps, hInj, hBij⟩

end UnifiedTorusExitChart

/-! ## Section 2: Unified `SwBBPush_01` Quarter-Bend → `#235` Exit Rim & Two-Flank Stage-1 Lift -/

section QuarterBendToExitRim

/-- **Unified A/B-Partner Quarter-Bend → `#235` Torus-Exterior Exit Rim (`swP1Wire_quarterBend_to_torusExitRim4D`)**:
Maps `SwBBPush_01.swBBPush_quarterBend_regularAnnulus` uniformly for BOTH A-partner (`isB = false`)
and B-partner (`isB = true`) onto the EXACT `#235` exit rim consumed by `ChildALead_10` and
`Sub24Prot_04C/04D/04F`, staying strictly in `torusThickOpenDom \ modelPuncturedTorus4D` inside the
radial band `[R_v - a/4, R_v + a]` and angular band `|s₂ - s₂₀| ≤ (5/4) * a`! -/
theorem swP1Wire_quarterBend_to_torusExitRim4D
    (isB : Bool) (θ_p : BoundaryS1) {R_v a q₁ δ_r s₂₀ : ℝ} (sgn : Bool)
    (hRv_lo : 1 < R_v) (ha0 : 0 < a) (ha_le : a ≤ 1 / 4)
    (hBand_lo : 1 < R_v - a / 4) (hBand_hi : R_v + a < 9 / 8)
    (hq₁0 : 0 < q₁) (hq₁_le : q₁ ≤ 1 / 16)
    (hδr0 : 0 < δ_r) (hδr_le : δ_r ≤ a / 4)
    (hs_box : |s₂₀| + (5 / 4 : ℝ) * a < 1) :
    let s_dir : ℝ := if sgn then 1 else -1
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion,
        A.F (handleToEuc4 q.1) = swP1WireTorusExitChart isB θ_p (euc2ProdToEuc4
          (WithLp.toLp 2 ![q₁ * q.1.2.1 0, s₂₀ + s_dir * δ_r * q.1.2.1 1],
           (R_v + a) • q.1.1.1))) ∧
      (∀ q : attachingRegion,
        A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          if isB then
            torusThickMap (rotAngle2D (s₂₀ + s_dir * a) torusAntiE0)
              (rotAngle2D (q₁ * q.1.2.1 0) θ_p.1) ((R_v + δ_r * q.1.2.1 1) • q.1.1.1)
          else
            torusThickMap (rotAngle2D (q₁ * q.1.2.1 0) θ_p.1)
              (rotAngle2D (s₂₀ + s_dir * a) torusAntiE0) ((R_v + δ_r * q.1.2.1 1) • q.1.1.1)) ∧
      Disjoint (A.F '' cdx25B_annulus) modelPuncturedTorus4D ∧
      (∀ z ∈ cdx25B_annulus,
        A.F z ∈ torusThickOpenDom ∧
        R_v - a / 4 ≤ ‖torusThickInvV (A.F z)‖ ∧
        ‖torusThickInvV (A.F z)‖ ≤ R_v + a ∧
        |Real.arcsin (-(if isB then torusThickInvTheta (A.F z) else torusThickInvPhi (A.F z)) 1) - s₂₀| ≤
          (5 / 4 : ℝ) * a) := by
  intro s_dir
  obtain ⟨A_flat, _, hIn, hOut, hBd⟩ :=
    swBBPush_quarterBend_regularAnnulus s₂₀ sgn hRv_lo ha0 ha_le hq₁0 hδr0 hδr_le
  obtain ⟨hBox_open, hCh_cd, hCh_props, hCh_inj, hCh_bij⟩ :=
    swP1Wire_torusExitChart_regular isB θ_p
  have hFlat_sub : A_flat.F '' cdx25B_annulus ⊆ swP1WireTorusExitBox := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h0, h1, h2, h3⟩ := hBd z hz
    have hs1 : |A_flat.F z 1| < 1 := by
      have htri := abs_add_le (A_flat.F z 1 - s₂₀) s₂₀
      rw [sub_add_cancel] at htri
      linarith only [htri, h1, hs_box]
    exact ⟨by linarith only [h0, hq₁_le], hs1, hBand_lo.trans_le h2,
      h3.trans_lt (hBand_hi.trans (by norm_num))⟩
  have hFlat_cd : ContDiffOn ℝ ∞ A_flat.F A_flat.U := contMDiffOn_iff_contDiffOn.mp A_flat.hcd
  have hFlat_bij : ∀ z ∈ A_flat.U, Function.Bijective (fderiv ℝ A_flat.F z) := fun z hz => by
    simpa [chartAt_self_eq] using A_flat.hbij z hz
  obtain ⟨hU_open, hComp_cd, hComp_bij⟩ :=
    cdx25B2_precomp_regular A_flat.hU hBox_open hCh_cd.contDiffOn.contMDiffOn
      (fun p hp => by simpa [chartAt_self_eq] using hCh_bij p hp) hFlat_cd hFlat_bij
  let A : Cdx25B2RegularAnnulus Euc4 := {
    U := A_flat.U ∩ A_flat.F ⁻¹' swP1WireTorusExitBox
    F := swP1WireTorusExitChart isB θ_p ∘ A_flat.F
    hU := hU_open
    hSub := fun z hz => ⟨A_flat.hSub hz, hFlat_sub ⟨z, hz, rfl⟩⟩
    hcd := hComp_cd
    hbij := hComp_bij
    hinj := fun z₁ hz₁ z₂ hz₂ hEq =>
      A_flat.hinj hz₁ hz₂ (hCh_inj (hFlat_sub ⟨z₁, hz₁, rfl⟩) (hFlat_sub ⟨z₂, hz₂, rfl⟩) hEq) }
  refine ⟨A, fun q => by change swP1WireTorusExitChart isB θ_p (A_flat.F _) = _; rw [hIn q],
    fun q => ?_, ?_, ?_⟩
  · change swP1WireTorusExitChart isB θ_p (A_flat.F _) = _
    rw [hOut q]
    unfold swP1WireTorusExitChart
    have hf0 : (euc2ProdToEuc4 (WithLp.toLp 2 ![q₁ * q.1.2.1 0, s₂₀ + s_dir * a],
        (R_v + δ_r * q.1.2.1 1) • q.1.1.1)) 0 = q₁ * q.1.2.1 0 := rfl
    have hf1 : (euc2ProdToEuc4 (WithLp.toLp 2 ![q₁ * q.1.2.1 0, s₂₀ + s_dir * a],
        (R_v + δ_r * q.1.2.1 1) • q.1.1.1)) 1 = s₂₀ + s_dir * a := rfl
    have hfs : euc4SndCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![q₁ * q.1.2.1 0, s₂₀ + s_dir * a],
        (R_v + δ_r * q.1.2.1 1) • q.1.1.1)) = (R_v + δ_r * q.1.2.1 1) • q.1.1.1 :=
      swP1Wire_euc4Snd_mk _ _
    rw [hf0, hf1, hfs]
  · rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨⟨⟨θ, φ⟩, v⟩, _, hEq⟩
    have hv0 : |v.1 0| < 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans_lt
        ((mem_closedBall_zero_iff.mp v.2).trans_lt (by norm_num))
    have hv1 : |v.1 1| < 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans_lt
        ((mem_closedBall_zero_iff.mp v.2).trans_lt (by norm_num))
    have hinv := (torusThickInv_leftInverse_open
      (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) hv0 hv1).2.2.1
    have hgt1 : 1 < ‖torusThickInvV (A.F z)‖ := by
      change 1 < ‖torusThickInvV (swP1WireTorusExitChart isB θ_p (A_flat.F z))‖
      rw [(hCh_props _ (hFlat_sub ⟨z, hz, rfl⟩)).2.1]
      exact hBand_lo.trans_le (hBd z hz).2.2.1
    rw [← hEq, hinv] at hgt1
    linarith [mem_closedBall_zero_iff.mp v.2]
  · intro z hz
    have hmem := hFlat_sub ⟨z, hz, rfl⟩
    have hp := hCh_props _ hmem
    have hbd := hBd z hz
    refine ⟨hp.1,
      by change R_v - a / 4 ≤ ‖torusThickInvV (swP1WireTorusExitChart isB θ_p (A_flat.F z))‖
         rw [hp.2.1]; exact hbd.2.2.1,
      by change ‖torusThickInvV (swP1WireTorusExitChart isB θ_p (A_flat.F z))‖ ≤ R_v + a
         rw [hp.2.1]; exact hbd.2.2.2, ?_⟩
    change |Real.arcsin (-(if isB then torusThickInvTheta (swP1WireTorusExitChart isB θ_p (A_flat.F z))
        else torusThickInvPhi (swP1WireTorusExitChart isB θ_p (A_flat.F z))) 1) - s₂₀| ≤ _
    rw [hp.2.2.1]
    have ha1 : -(rotAngle2D (A_flat.F z 1) torusAntiE0) 1 = Real.sin (A_flat.F z 1) := by
      simp [rotAngle2D_torusAntiE0]
    have hpi := Real.pi_gt_three
    have hlt := abs_lt.mp hmem.2.1
    rw [ha1, Real.arcsin_sin (by linarith) (by linarith)]
    exact hbd.2.1

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Two-Flank Simultaneous Quarter-Bend & Stage-1 Torus Lift (`swP1Wire_twoFlank_quarterBends_and_stage1_lift`)**:
Produces BOTH excised-finger quarter-bend exit annuli (`A_plus` at `s₂_plus`, `A_minus` at `s₂_minus`),
proves mutual disjointness in `Euc4` and `M`, and lifts both simultaneously onto ANY Stage-1 torus
`(st.torusMap j)` with literal `#235` outer rims ready for `ChildALead_10` + `Sub24Prot_04C/04D/04F`! -/
theorem swP1Wire_twoFlank_quarterBends_and_stage1_lift
    {L : Set M} {b : FramedDiskBoundary M L} (st : SmoothModelSurfaceStage4D b)
    (j : Fin st.toThickened.genus)
    (isB : Bool) (θ_p : BoundaryS1) {R_v a q₁ δ_r s₂_plus s₂_minus : ℝ}
    (sgn_plus sgn_minus : Bool)
    (hRv_lo : 1 < R_v) (ha0 : 0 < a) (ha_le : a ≤ 1 / 4)
    (hBand_lo : 1 < R_v - a / 4) (hBand_hi : R_v + a < 9 / 8)
    (hq₁0 : 0 < q₁) (hq₁_le : q₁ ≤ 1 / 16)
    (hδr0 : 0 < δ_r) (hδr_le : δ_r ≤ a / 4)
    (hs_plus : |s₂_plus| + (5 / 4 : ℝ) * a < 1)
    (hs_minus : |s₂_minus| + (5 / 4 : ℝ) * a < 1)
    (hSep : (5 / 2 : ℝ) * a < |s₂_plus - s₂_minus|)
    (hOpen_dom : ∀ z : Euc4, z ∈ torusThickOpenDom →
      R_v - a / 4 ≤ ‖torusThickInvV z‖ → ‖torusThickInvV z‖ ≤ R_v + a → z ∈ st.torusOpenDom j)
    (hInj_ext : Set.InjOn (st.torusMap j)
      (modelPuncturedTorus4D ∪ {z : Euc4 | z ∈ torusThickOpenDom ∧
        R_v - a / 4 ≤ ‖torusThickInvV z‖ ∧ ‖torusThickInvV z‖ ≤ R_v + a})) :
    let sp : ℝ := if sgn_plus then 1 else -1
    let sm : ℝ := if sgn_minus then 1 else -1
    ∃ A_plus A_minus : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion,
        A_plus.F (handleToEuc4 q.1) = st.torusMap j (swP1WireTorusExitChart isB θ_p (euc2ProdToEuc4
          (WithLp.toLp 2 ![q₁ * q.1.2.1 0, s₂_plus + sp * δ_r * q.1.2.1 1], (R_v + a) • q.1.1.1)))) ∧
      (∀ q : attachingRegion,
        A_minus.F (handleToEuc4 q.1) = st.torusMap j (swP1WireTorusExitChart isB θ_p (euc2ProdToEuc4
          (WithLp.toLp 2 ![q₁ * q.1.2.1 0, s₂_minus + sm * δ_r * q.1.2.1 1], (R_v + a) • q.1.1.1)))) ∧
      (∀ q : attachingRegion,
        A_plus.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          st.torusMap j (if isB then
            torusThickMap (rotAngle2D (s₂_plus + sp * a) torusAntiE0)
              (rotAngle2D (q₁ * q.1.2.1 0) θ_p.1) ((R_v + δ_r * q.1.2.1 1) • q.1.1.1)
          else
            torusThickMap (rotAngle2D (q₁ * q.1.2.1 0) θ_p.1)
              (rotAngle2D (s₂_plus + sp * a) torusAntiE0) ((R_v + δ_r * q.1.2.1 1) • q.1.1.1))) ∧
      (∀ q : attachingRegion,
        A_minus.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          st.torusMap j (if isB then
            torusThickMap (rotAngle2D (s₂_minus + sm * a) torusAntiE0)
              (rotAngle2D (q₁ * q.1.2.1 0) θ_p.1) ((R_v + δ_r * q.1.2.1 1) • q.1.1.1)
          else
            torusThickMap (rotAngle2D (q₁ * q.1.2.1 0) θ_p.1)
              (rotAngle2D (s₂_minus + sm * a) torusAntiE0) ((R_v + δ_r * q.1.2.1 1) • q.1.1.1))) ∧
      Disjoint (A_plus.F '' cdx25B_annulus) (A_minus.F '' cdx25B_annulus) ∧
      Disjoint (A_plus.F '' cdx25B_annulus) (st.torusMap j '' modelPuncturedTorus4D) ∧
      Disjoint (A_minus.F '' cdx25B_annulus) (st.torusMap j '' modelPuncturedTorus4D) := by
  intro sp sm
  obtain ⟨Ep, hEp_in, hEp_out, _, hEp_bd⟩ := swP1Wire_quarterBend_to_torusExitRim4D isB θ_p sgn_plus
    hRv_lo ha0 ha_le hBand_lo hBand_hi hq₁0 hq₁_le hδr0 hδr_le hs_plus
  obtain ⟨Em, hEm_in, hEm_out, _, hEm_bd⟩ := swP1Wire_quarterBend_to_torusExitRim4D isB θ_p sgn_minus
    hRv_lo ha0 ha_le hBand_lo hBand_hi hq₁0 hq₁_le hδr0 hδr_le hs_minus
  let Band : Set Euc4 := {z : Euc4 | z ∈ torusThickOpenDom ∧
    R_v - a / 4 ≤ ‖torusThickInvV z‖ ∧ ‖torusThickInvV z‖ ≤ R_v + a}
  have hEp_band : Ep.F '' cdx25B_annulus ⊆ Band := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨(hEp_bd z hz).1, (hEp_bd z hz).2.1, (hEp_bd z hz).2.2.1⟩
  have hEm_band : Em.F '' cdx25B_annulus ⊆ Band := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨(hEm_bd z hz).1, (hEm_bd z hz).2.1, (hEm_bd z hz).2.2.1⟩
  obtain ⟨Ap, hAp_eq, hAp_img, hAp_tor⟩ := childALead10_lift_torusShell_to_stage1 st j Ep
    (fun z hz => let h := hEp_band hz; hOpen_dom z h.1 h.2.1 h.2.2)
    (hInj_ext.mono (union_subset_union_right _ hEp_band))
    (fun z hz => ⟨(hEp_bd z hz).1, hBand_lo.trans_le (hEp_bd z hz).2.1⟩)
  obtain ⟨Am, hAm_eq, hAm_img, hAm_tor⟩ := childALead10_lift_torusShell_to_stage1 st j Em
    (fun z hz => let h := hEm_band hz; hOpen_dom z h.1 h.2.1 h.2.2)
    (hInj_ext.mono (union_subset_union_right _ hEm_band))
    (fun z hz => ⟨(hEm_bd z hz).1, hBand_lo.trans_le (hEm_bd z hz).2.1⟩)
  have hAnn_in (q : attachingRegion) : handleToEuc4 q.1 ∈ cdx25B_annulus := by
    have h1 := mem_sphere_zero_iff_norm.mp q.2
    have h2 := mem_closedBall_zero_iff.mp q.1.2.2
    exact ⟨by simp [handleToEuc4, h1], by simp [handleToEuc4, h1]; norm_num, by simp [handleToEuc4, h2]⟩
  have hAnn_out (q : attachingRegion) : euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1) ∈ cdx25B_annulus := by
    have h1 : ‖(3 / 2 : ℝ) • q.1.1.1‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    exact ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, h1]; norm_num,
      by rw [euc4ToEuc2Prod_euc2ProdToEuc4, h1],
      by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp q.1.2.2⟩
  have hDisj : Disjoint (Ap.F '' cdx25B_annulus) (Am.F '' cdx25B_annulus) := by
    rw [hAp_img, hAm_img, Set.disjoint_left]
    rintro _ ⟨_, ⟨zp, hzp, rfl⟩, rfl⟩ ⟨_, ⟨zm, hzm, rfl⟩, hEq⟩
    have hzEq : Ep.F zp = Em.F zm :=
      hInj_ext (Or.inr (hEp_band ⟨zp, hzp, rfl⟩)) (Or.inr (hEm_band ⟨zm, hzm, rfl⟩)) hEq.symm
    have h1 := (hEp_bd zp hzp).2.2.2
    have h2 := (hEm_bd zm hzm).2.2.2
    rw [hzEq] at h1
    let c := Real.arcsin (-(if isB then torusThickInvTheta (Em.F zm) else torusThickInvPhi (Em.F zm)) 1)
    have htri := abs_sub_le s₂_plus c s₂_minus
    rw [abs_sub_comm s₂_plus c] at htri
    linarith only [htri, h1, h2, hSep]
  exact ⟨Ap, Am,
    fun q => by rw [hAp_eq _ (hAnn_in q), hEp_in q],
    fun q => by rw [hAm_eq _ (hAnn_in q), hEm_in q],
    fun q => by rw [hAp_eq _ (hAnn_out q), hEp_out q],
    fun q => by rw [hAm_eq _ (hAnn_out q), hEm_out q],
    hDisj, hAp_tor, hAm_tor⟩

end QuarterBendToExitRim

/-! ## Section 3: A-Partner Half-Offset (`α' = α / 2`, Zero Wall Patch) & Unified A/B Contact Contract -/

section UnifiedHalfOffsetContact

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- A-partner mirror of `SwCaseAAlt_05.swCaseAAltRealWallModel` on `swarmMeridianAExt`. -/
def swP1WireHalfOffsetAModel (θ θ₀ e : ℝ) (z : Euc4) : Euc4 :=
  let u_vec : Euc 2 := z 0 • rotAngle2D (θ₀ + e * z 2) torusBaseE0
  let w_vec : Euc 2 :=
    WithLp.toLp 2 ![z 1 * (Real.cos (θ + e * z 3) / Real.cos θ), Real.sin (θ + e * z 3)]
  swarmMeridianAExt (euc2ProdToEuc4 (u_vec, w_vec))

/-- A-partner half-offset contact chart in `M` (`α' = α / 2`, `θ = Real.arcsin (4 * α)`). -/
def swP1WireHalfOffsetAChart
    (Qv : P1APreparedStage3Output_v5 η P) (l_y : Qv.Q.S.κ) (θ θ₀ e : ℝ) (z : Euc4) : M :=
  (Qv.Q.cornerChart l_y).chart.scaledEmbed (swP1WireHalfOffsetAModel θ θ₀ e z)

private lemma swP1Wire_cos_sub_sin_gt_half {t : ℝ} (ht : |t| ≤ 1 / 8) :
    (1 / 2 : ℝ) < Real.cos t - Real.sin t := by
  have hsin := (abs_le.mp (Real.abs_sin_le_abs.trans ht)).2
  have hcos := Real.one_sub_sq_div_two_le_cos (x := t)
  have ht2 : t ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [ht, abs_nonneg t]
  linarith

private lemma swP1Wire_cos_sub_sin_strictAnti :
    StrictAntiOn (fun t : ℝ => Real.cos t - Real.sin t) (Set.Icc (-(1 / 8 : ℝ)) (1 / 8)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (Real.continuous_cos.sub Real.continuous_sin).continuousOn fun t ht => ?_
  have hd : HasDerivAt (fun x : ℝ => Real.cos x - Real.sin x) (-Real.sin t - Real.cos t) t :=
    (Real.hasDerivAt_cos t).sub (Real.hasDerivAt_sin t)
  rw [hd.deriv]
  have ht' : |t| ≤ 1 / 8 := abs_le.mpr ⟨(interior_subset ht).1, (interior_subset ht).2⟩
  have hsin := (abs_le.mp (Real.abs_sin_le_abs.trans ht')).1
  have hcos := Real.one_sub_sq_div_two_le_cos (x := t)
  have ht2 : t ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [ht', abs_nonneg t]
  linarith

private lemma swP1Wire_halfOffsetAModel_mem_ball4 (θ θ₀ e : ℝ) (z : Euc4) (hz0 : |z 0| ≤ 3 / 2) :
    swP1WireHalfOffsetAModel θ θ₀ e z ∈ Metric.ball (0 : Euc4) 4 := by
  rw [Metric.mem_ball, dist_zero_right]
  unfold swP1WireHalfOffsetAModel swarmMeridianAExt; dsimp only
  rw [swP1Wire_euc4Fst_mk, swP1Wire_euc4Snd_mk]
  set u_vec : Euc 2 := z 0 • rotAngle2D (θ₀ + e * z 2) torusBaseE0
  set w_vec : Euc 2 := WithLp.toLp 2 ![z 1 * (Real.cos (θ + e * z 3) / Real.cos θ), Real.sin (θ + e * z 3)]
  have h1 : ‖(1 + (Real.cos (w_vec 1 / 8) + Real.sin (w_vec 1 / 8)) / 64) • swarmDiskShift2D (-u_vec)‖ ≤ 2 := by
    rw [norm_smul, norm_swarmDiskShift2D, norm_neg]
    have hc := abs_le.mp (Real.abs_cos_le_one (w_vec 1 / 8))
    have hs := abs_le.mp (Real.abs_sin_le_one (w_vec 1 / 8))
    have hu : ‖u_vec‖ = |z 0| := by
      dsimp only [u_vec]; rw [norm_smul, Real.norm_eq_abs, norm_rotAngle2D, norm_torusBaseE0, mul_one]
    rw [Real.norm_of_nonneg (by linarith), hu]; nlinarith [abs_nonneg (z 0)]
  have h2 : ‖(1 + (Real.cos (w_vec 1 / 8) - Real.sin (w_vec 1 / 8)) / 64) •
      rotAngle2D (swarmShiftAngle (w_vec 0 / 8)) torusBaseE0‖ ≤ 2 := by
    rw [norm_smul, norm_rotAngle2D, norm_torusBaseE0, mul_one]
    have hc := abs_le.mp (Real.abs_cos_le_one (w_vec 1 / 8))
    have hs := abs_le.mp (Real.abs_sin_le_one (w_vec 1 / 8))
    rw [Real.norm_of_nonneg (by linarith)]; linarith
  have hsq : ‖euc2ProdToEuc4
      ((1 + (Real.cos (w_vec 1 / 8) + Real.sin (w_vec 1 / 8)) / 64) • swarmDiskShift2D (-u_vec),
       (1 + (Real.cos (w_vec 1 / 8) - Real.sin (w_vec 1 / 8)) / 64) •
         rotAngle2D (swarmShiftAngle (w_vec 0 / 8)) torusBaseE0)‖ ^ 2 ≤ 8 := by
    rw [swP1Wire_euc2ProdToEuc4_norm_sq]
    nlinarith [norm_nonneg ((1 + (Real.cos (w_vec 1 / 8) + Real.sin (w_vec 1 / 8)) / 64) • swarmDiskShift2D (-u_vec)),
      norm_nonneg ((1 + (Real.cos (w_vec 1 / 8) - Real.sin (w_vec 1 / 8)) / 64) •
        rotAngle2D (swarmShiftAngle (w_vec 0 / 8)) torusBaseE0)]
  nlinarith [norm_nonneg (euc2ProdToEuc4
    ((1 + (Real.cos (w_vec 1 / 8) + Real.sin (w_vec 1 / 8)) / 64) • swarmDiskShift2D (-u_vec),
     (1 + (Real.cos (w_vec 1 / 8) - Real.sin (w_vec 1 / 8)) / 64) •
       rotAngle2D (swarmShiftAngle (w_vec 0 / 8)) torusBaseE0))]

/-- **A-Partner Half-Offset Contact (`α' = α / 2`, `θ = arcsin (4 α)`, Zero Wall Patch)**:
Every point `z = swP1WireHalfOffsetAChart Qv l θ θ₀ e ![ru, w, n₀, n₁]` (`0 < ru ≤ 3/2`,
`n : ClosedD2`, `|e| ≤ α`) simultaneously:
1. STRICTLY AVOIDS full-width `v6StepDKbB Qv` (zero wall patch — `‖snd‖ > 1 > ‖snd (v6StepDKbB)‖`!),
2. STRICTLY AVOIDS the entire own A-branch attaching boundary `extra05E_sub25_parBdry ⟨k, .inl j_t, hpar⟩`
   (`open_disj_bdy`-safe even on actual A self-hits `x = y`!). -/
theorem swP1Wire_halfOffsetA_avoids_v6StepDKbB_and_parBdry_A
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner : Pairwise fun i j : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart i).chart.imgBall (Qv.Q.cornerChart j).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g}
    (k : Qv.Q.S.κ) (j_t : Fin (S1.T k).stage.toThickened.genus)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ} {hα : |α| ≤ 1 / 16} {hρ : 0 < ρ} {hρ' : ρ ≤ 1 / 32}
    {hA hB} (hk : S1.kind k (j_t.cast (hG_eq k)) = .parallelTorus l sgn α ρ hα hρ hρ' hA hB)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M} (hClear : P1AStage4Stage1Clear ε Z S1)
    {θ₀ e ru w : ℝ} (he : |e| ≤ α) (hr : 0 < ru) (hr' : ru ≤ 3 / 2)
    (n : ClosedD2) (hpar : S1.isParTorus k (j_t.cast (hG_eq k))) :
    let θ := Real.arcsin (8 * (α / 2))
    let z := swP1WireHalfOffsetAChart Qv l θ θ₀ e (WithLp.toLp 2 ![ru, w, n.1 0, n.1 1])
    z ∉ v6StepDKbB Qv ∧
    z ∉ range (extra05E_sub25_parBdry (S1 := S1) (hG_eq := hG_eq) ⟨k, .inl j_t, hpar⟩).map := by
  intro θ z
  obtain ⟨hαpos, hαsmall, hρsmall, _, _, _⟩ :=
    swRootWire_halfOffset_theta_e_bounds Qv hLift S1 k (j_t.cast (hG_eq k)) l sgn hk hClear he
  let z0 : Euc4 := WithLp.toLp 2 ![ru, w, n.1 0, n.1 1]
  have hz0_ball : swP1WireHalfOffsetAModel θ θ₀ e z0 ∈ Metric.ball (0 : Euc4) 4 :=
    swP1Wire_halfOffsetAModel_mem_ball4 θ θ₀ e z0 (by change |ru| ≤ 3 / 2; rwa [abs_of_pos hr])
  have hz_img : z ∈ (Qv.Q.cornerChart l).chart.imgBall :=
    (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
      ⟨_, Metric.ball_subset_closedBall hz0_ball, rfl⟩
  let β := θ + e * n.1 1
  have hβ1 : |Real.sin β / 8| ≤ 1 / 8 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith [Real.abs_sin_le_one β]
  have hSnd_gt1 : 1 < ‖euc4SndCLM (swP1WireHalfOffsetAModel θ θ₀ e z0)‖ := by
    unfold swP1WireHalfOffsetAModel swarmMeridianAExt; dsimp only
    rw [swP1Wire_euc4Snd_mk, swP1Wire_euc4Snd_mk, norm_smul, norm_rotAngle2D, norm_torusBaseE0, mul_one]
    have hgt := swP1Wire_cos_sub_sin_gt_half hβ1
    change 1 < |1 + (Real.cos (Real.sin β / 8) - Real.sin (Real.sin β / 8)) / 64|
    rw [abs_of_pos (by linarith)]; linarith
  constructor
  · -- 1. `z ∉ v6StepDKbB Qv` (strict norm separation `‖snd‖ > 1 > ‖snd (v6StepDKbB)‖`!):
    intro hmem
    obtain ⟨m, q, hq⟩ := mem_iUnion.mp hmem
    have hq_eq : (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map q =
        (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.framing q.1) := by
      rw [hLift.basisB_map_eq m q, ← swarmModelMeridianB.agrees_boundary q]
    have hq_ball : swarmModelMeridianB.framing q.1 ∈ Metric.ball (0 : Euc4) 4 :=
      Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (swarmModelMeridianB_framing_subset_ball2 ⟨q.1, rfl⟩)
    have hm_eq : m = l := by
      by_contra hne
      have hq_img : z ∈ (Qv.Q.cornerChart m).chart.imgBall := by
        rw [← hq, hq_eq]
        exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
          ⟨_, Metric.ball_subset_closedBall hq_ball, rfl⟩
      exact Set.disjoint_left.mp (hCorner hne) hq_img hz_img
    subst hm_eq
    rw [hq_eq] at hq
    have hmod := (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
      (Metric.ball_subset_closedBall hq_ball) (Metric.ball_subset_closedBall hz0_ball) hq
    have hSnd_lt1 : ‖euc4SndCLM (swarmModelMeridianB.framing q.1)‖ < 1 := by
      change ‖euc4SndCLM (swarmMeridianBExt (handleToEuc4 q.1))‖ < 1
      unfold swarmMeridianBExt; dsimp only
      rw [swP1Wire_euc4Snd_mk, norm_smul, norm_swarmDiskShift2D, norm_neg]
      have hq1 : ‖euc4FstCLM (handleToEuc4 q.1)‖ = 1 := by
        change ‖euc4FstCLM (euc2ProdToEuc4 (q.1.1.1, q.1.2.1))‖ = 1
        rw [swP1Wire_euc4Fst_mk]; exact mem_sphere_zero_iff_norm.mp q.2
      have hq2 : |euc4SndCLM (handleToEuc4 q.1) 1 / 8| ≤ 1 / 8 := by
        change |(q.1.2 : Euc 2) 1 / 8| ≤ 1 / 8
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
        linarith
      have hgt := swP1Wire_cos_sub_sin_gt_half hq2
      have hc := (abs_le.mp (Real.abs_cos_le_one (euc4SndCLM (handleToEuc4 q.1) 1 / 8))).2
      have hs := (abs_le.mp (Real.abs_sin_le_one (euc4SndCLM (handleToEuc4 q.1) 1 / 8))).1
      rw [hq1, mul_one, Real.norm_of_nonneg (by linarith)]; linarith
    rw [hmod] at hSnd_lt1; linarith
  · -- 2. `z ∉ range (extra05E_sub25_parBdry ⟨k, .inl j_t, hpar⟩).map`:
    intro ⟨p, hp⟩
    let j := j_t.cast (hG_eq k)
    let q := swarmParAttachingCoord sgn (extra05E_abs_eight_le_half hα) hρ hρ' p
    have hcast : j.cast (S1.stage1_basis_props k).1.symm = j_t := Fin.ext rfl
    have hAtt : (extra05E_sub25_parBdry (S1 := S1) (hG_eq := hG_eq) ⟨k, .inl j_t, hpar⟩).map p =
        (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capAIdx Qv l)).map q := by
      change ((S1.T k).stage.toThickened.basisA j_t).map p = _
      rw [← hcast, (S1.stage1_basis_props k).2.2.1 j p, hA p,
        ((Qv.capSmooth l (extra05_capAIdx Qv l)).swarmParSubCap sgn
          (extra05E_abs_eight_le_half hα) hρ hρ').disc.agrees_boundary p]
      rfl
    rw [hAtt, hLift.basisA_map_eq l q, ← swarmModelMeridianA.agrees_boundary q] at hp
    have hq_ball : swarmModelMeridianA.framing q.1 ∈ Metric.ball (0 : Euc4) 4 :=
      Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (swarmModelMeridianA_framing_subset_ball2 ⟨q.1, rfl⟩)
    have hmod := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
      (Metric.ball_subset_closedBall hz0_ball) (Metric.ball_subset_closedBall hq_ball) hp.symm
    have hSnd_eq := congrArg (fun x => ‖euc4SndCLM x‖) hmod
    have hq1_8 : |(q.1.2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
      linarith
    have hLhs : ‖euc4SndCLM (swP1WireHalfOffsetAModel θ θ₀ e z0)‖ =
        1 + (Real.cos (Real.sin β / 8) - Real.sin (Real.sin β / 8)) / 64 := by
      unfold swP1WireHalfOffsetAModel swarmMeridianAExt; dsimp only
      rw [swP1Wire_euc4Snd_mk, swP1Wire_euc4Snd_mk, norm_smul, norm_rotAngle2D, norm_torusBaseE0, mul_one]
      have hgt := swP1Wire_cos_sub_sin_gt_half hβ1
      change |1 + (Real.cos (Real.sin β / 8) - Real.sin (Real.sin β / 8)) / 64| = _
      exact abs_of_pos (by linarith)
    have hRhs : ‖euc4SndCLM (swarmModelMeridianA.framing q.1)‖ =
        1 + (Real.cos ((q.1.2 : Euc 2) 1 / 8) - Real.sin ((q.1.2 : Euc 2) 1 / 8)) / 64 := by
      change ‖euc4SndCLM (swarmMeridianAExt (handleToEuc4 q.1))‖ = _
      unfold swarmMeridianAExt; dsimp only
      rw [swP1Wire_euc4Snd_mk, norm_smul, norm_rotAngle2D, norm_torusBaseE0, mul_one]
      have hgt := swP1Wire_cos_sub_sin_gt_half hq1_8
      change |1 + (Real.cos ((q.1.2 : Euc 2) 1 / 8) - Real.sin ((q.1.2 : Euc 2) 1 / 8)) / 64| = _
      exact abs_of_pos (by linarith)
    rw [hLhs, hRhs] at hSnd_eq
    have hcs_eq : Real.cos (Real.sin β / 8) - Real.sin (Real.sin β / 8) =
        Real.cos ((q.1.2 : Euc 2) 1 / 8) - Real.sin ((q.1.2 : Euc 2) 1 / 8) := by linarith
    have hw1_eq : Real.sin β = (q.1.2 : Euc 2) 1 := by
      have hdiv := swP1Wire_cos_sub_sin_strictAnti.injOn (abs_le.mp hβ1) (abs_le.mp hq1_8) hcs_eq
      linarith
    have hsinθ : Real.sin θ = 4 * α := by
      have := Real.sin_arcsin (x := 8 * (α / 2)) (by linarith) (by linarith); linarith
    have he' : |e * n.1 1| ≤ α := by
      rw [abs_mul]
      have hn1 : |n.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le n.1 1).trans (mem_closedBall_zero_iff.mp n.2)
      exact (mul_le_of_le_one_right (abs_nonneg _) hn1).trans he
    have hβ_hi : Real.sin β ≤ 5 * α := by
      have hdiff := (abs_le.mp ((Real.abs_sin_sub_sin_le β θ).trans (by simpa [β] using he'))).2
      linarith
    have hq_lo : 8 * α - ρ ≤ (q.1.2 : Euc 2) 1 := by
      have hqcoord : (q.1.2 : Euc 2) 1 = 8 * α + (if sgn then -ρ else ρ) * (p.1.2 : Euc 2) 1 := rfl
      have hpert : |(if sgn then -ρ else ρ) * (p.1.2 : Euc 2) 1| ≤ ρ := by
        rw [abs_mul]
        have hs : |if sgn then -ρ else ρ| = ρ := by cases sgn <;> simp [abs_of_pos hρ]
        rw [hs]
        exact mul_le_of_le_one_right hρ.le
          ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 1).trans (mem_closedBall_zero_iff.mp p.1.2.2))
      rw [hqcoord]; linarith [(abs_le.mp hpert).1]
    linarith

/-- **Unified A/B-Partner Half-Offset Contact Theorem (`swP1Wire_unified_AB_halfOffset_contact`)**:
For ANY Stage-1 parallel branch `y : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq`, packages BOTH
A-partner (`y.2.1 = .inl j_t`, zero wall patch, `θ = arcsin (4 α)`) and B-partner
(`y.2.1 = .inr j_t`, `SwRootWire_06` + `Sub24Seal_06`, `θ = arcsin (-4 α)`) with strict
own-attaching-boundary avoidance (`open_disj_bdy`-safe even on self-hits `x = y`) and exact
`v6StepDKbB Qv` membership status! -/
theorem swP1Wire_unified_AB_halfOffset_contact
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner : Pairwise fun i j : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart i).chart.imgBall (Qv.Q.cornerChart j).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M} (hClear : P1AStage4Stage1Clear ε Z S1)
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ} {hα : |α| ≤ 1 / 16} {hρ : 0 < ρ} {hρ' : ρ ≤ 1 / 32}
    {hA hB}
    (hk : S1.kind y.1 ((s2bParBranchTorusIdx y).2.1) = .parallelTorus l sgn α ρ hα hρ hρ' hA hB)
    {θ₀ e ru w : ℝ} (he : |e| ≤ α) (hr : 0 < ru) (hr' : ru ≤ 3 / 2)
    (hw : |w| ≤ 2) (n : ClosedD2) :
    let z : M :=
      if y.2.1.isRight then
        swCaseAAltRealWallChart Qv l (Real.arcsin (-(8 * (α / 2)))) θ₀ e (WithLp.toLp 2 ![ru, w, n.1 0, n.1 1])
      else
        swP1WireHalfOffsetAChart Qv l (Real.arcsin (8 * (α / 2))) θ₀ e (WithLp.toLp 2 ![ru, w, n.1 0, n.1 1])
    z ∉ range (extra05E_sub25_parBdry (S1 := S1) (hG_eq := hG_eq) y).map ∧
    (y.2.1.isRight = false → z ∉ v6StepDKbB Qv) ∧
    (y.2.1.isRight = true →
      (z ∈ v6StepDKbB Qv ↔ ru = 1 ∧ w ^ 2 + Real.sin (Real.arcsin (-(8 * (α / 2)))) ^ 2 ≤ 1) ∧
      (∀ n' : ClosedD2,
        z ∈ v6StepDKbB Qv ↔
          swCaseAAltRealWallChart Qv l (Real.arcsin (-(8 * (α / 2)))) θ₀ e
            (WithLp.toLp 2 ![ru, w, n'.1 0, n'.1 1]) ∈ v6StepDKbB Qv)) := by
  rcases y with ⟨k, ⟨j_t | j_t, hpar⟩⟩
  · have hAres := swP1Wire_halfOffsetA_avoids_v6StepDKbB_and_parBdry_A Qv hLift hCorner S1 k j_t
      l sgn hk hClear (θ₀ := θ₀) he hr hr' (w := w) n hpar
    refine ⟨hAres.2, fun _ => hAres.1, fun h => absurd h (by simp [Sum.isRight])⟩
  · have hBres := swRootWire_halfOffset_fullFiber_avoids_parBdry_B Qv hLift hCorner S1 k j_t
      l sgn hk hClear (θ₀ := θ₀) he hr hr' hw n hpar
    refine ⟨hBres.2.2, fun h => absurd h (by simp [Sum.isRight]), fun _ => ⟨hBres.1, hBres.2.1⟩⟩

end UnifiedHalfOffsetContact

#print axioms Poincare4DModern.Core.swP1Wire_torusExitChart_regular
#print axioms Poincare4DModern.Core.swP1Wire_quarterBend_to_torusExitRim4D
#print axioms Poincare4DModern.Core.swP1Wire_twoFlank_quarterBends_and_stage1_lift
#print axioms Poincare4DModern.Core.swP1Wire_halfOffsetA_avoids_v6StepDKbB_and_parBdry_A
#print axioms Poincare4DModern.Core.swP1Wire_unified_AB_halfOffset_contact

end Poincare4DModern.Core
