import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04A4_PullbackAndHit4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` — Module S2B_04A5: Transverse Collar Hit Theorem
(`BKKPR15_16Stage4_SwarmP1AF3_S2B_04A5_CollarHitAndTransv4D`)

Exports the master transverse collar-hit theorem **`s2b_exists_collar_hit`**:
for any `S2BCollarTransition G V_inj C isB` and `τ_p` (`|τ_p| < 1/32`), constructs uniform
`(r_H_hit, r_col)` such that for every `ε_max > 0`, there is a collar hit `r_hit ∈ (r_col, 1)`
and shell parameters `(τ_star, φ_star, s_star, ε_s, δ_t)` delivering:
- exact `torusChordMap 0` hit,
- `δ_ball`-bounded image in `tr.V_col` on `Metric.ball 0 r_H_hit`,
- exact 4D transversality (`hAe_bij`) and core-axis avoidance (`hHe_axis`) for
  `SwarmV5.exists_glued_neck_torus_chart_4d`,
- radial-ray far-set avoidance on `[r_col, r_hit]` (giving `hBox_disj_farT`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

section CollarHitTheoremS2B

private def s2bShellMidAlg (isB sgn : Bool) (q : (Euc4 × Euc 2) × (Euc 2 × Euc 2 × Euc 2)) : Euc4 :=
  let w := tgReflY2D (!sgn) q.2.2.2
  let t := q.1.1 0 + q.1.2 1 * w 1
  let r := 1 + q.1.1 3 + q.1.2 0 * w 0
  if isB then
    torusThickMap (rotAngle2D (q.1.1 1) (-q.2.1)) (rotAngle2D t torusAntiE0)
      ((-r) • rotAngle2D (q.1.1 2) q.2.2.1)
  else
    torusThickMap (rotAngle2D t torusAntiE0) (rotAngle2D (q.1.1 1) (-q.2.1))
      (r • rotAngle2D (q.1.1 2) q.2.2.1)

private lemma s2b_shellMid_alg_continuous (isB sgn : Bool) :
    Continuous (s2bShellMidAlg isB sgn) := by
  let D := (Euc4 × Euc 2) × (Euc 2 × Euc 2 × Euc 2)
  have hτ : Continuous (fun q : D => q.1.1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp (continuous_fst.comp continuous_fst)
  have hφs : Continuous (fun q : D => q.1.1 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.comp (continuous_fst.comp continuous_fst)
  have hs : Continuous (fun q : D => q.1.1 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.comp (continuous_fst.comp continuous_fst)
  have hεs : Continuous (fun q : D => q.1.1 3) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.comp (continuous_fst.comp continuous_fst)
  have hε0 : Continuous (fun q : D => q.1.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (continuous_snd.comp continuous_fst)
  have hε1 : Continuous (fun q : D => q.1.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (continuous_snd.comp continuous_fst)
  have hθ0 : Continuous (fun q : D => q.2.1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (continuous_fst.comp continuous_snd)
  have hθ1 : Continuous (fun q : D => q.2.1 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (continuous_fst.comp continuous_snd)
  have hφ0 : Continuous (fun q : D => q.2.2.1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hφ1 : Continuous (fun q : D => q.2.2.1 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hw0 : Continuous (fun q : D => (tgReflY2D (!sgn) q.2.2.2) 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (tgReflY2D (!sgn))).continuous.comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hw1 : Continuous (fun q : D => (tgReflY2D (!sgn) q.2.2.2) 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (tgReflY2D (!sgn))).continuous.comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have ht : Continuous (fun q : D => q.1.1 0 + q.1.2 1 * (tgReflY2D (!sgn) q.2.2.2) 1) := hτ.add (hε1.mul hw1)
  have hr : Continuous (fun q : D => 1 + q.1.1 3 + q.1.2 0 * (tgReflY2D (!sgn) q.2.2.2) 0) := (continuous_const.add hεs).add (hε0.mul hw0)
  have ha0 : Continuous (fun q : D => -Real.cos (q.1.1 0 + q.1.2 1 * (tgReflY2D (!sgn) q.2.2.2) 1)) := (Real.continuous_cos.comp ht).neg
  have ha1 : Continuous (fun q : D => -Real.sin (q.1.1 0 + q.1.2 1 * (tgReflY2D (!sgn) q.2.2.2) 1)) := (Real.continuous_sin.comp ht).neg
  have hb0 : Continuous (fun q : D => Real.cos (q.1.1 1) * (-q.2.1 0) - Real.sin (q.1.1 1) * (-q.2.1 1)) :=
    ((Real.continuous_cos.comp hφs).mul hθ0.neg).sub ((Real.continuous_sin.comp hφs).mul hθ1.neg)
  have hb1 : Continuous (fun q : D => Real.sin (q.1.1 1) * (-q.2.1 0) + Real.cos (q.1.1 1) * (-q.2.1 1)) :=
    ((Real.continuous_sin.comp hφs).mul hθ0.neg).add ((Real.continuous_cos.comp hφs).mul hθ1.neg)
  have hc0 : Continuous (fun q : D => (1 + q.1.1 3 + q.1.2 0 * (tgReflY2D (!sgn) q.2.2.2) 0) * (Real.cos (q.1.1 2) * q.2.2.1 0 - Real.sin (q.1.1 2) * q.2.2.1 1)) :=
    hr.mul (((Real.continuous_cos.comp hs).mul hφ0).sub ((Real.continuous_sin.comp hs).mul hφ1))
  have hc1 : Continuous (fun q : D => (1 + q.1.1 3 + q.1.2 0 * (tgReflY2D (!sgn) q.2.2.2) 0) * (Real.sin (q.1.1 2) * q.2.2.1 0 + Real.cos (q.1.1 2) * q.2.2.1 1)) :=
    hr.mul (((Real.continuous_sin.comp hs).mul hφ0).add ((Real.continuous_cos.comp hs).mul hφ1))
  cases isB
  · have hEq : s2bShellMidAlg false sgn =
        fun q : D => (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i : Fin 4 =>
          match i with
          | ⟨0, _⟩ => (1 + (1 / 4 : ℝ) * ((1 + q.1.1 3 + q.1.2 0 * (tgReflY2D (!sgn) q.2.2.2) 0) * (Real.cos (q.1.1 2) * q.2.2.1 0 - Real.sin (q.1.1 2) * q.2.2.1 1))) * (-Real.cos (q.1.1 0 + q.1.2 1 * (tgReflY2D (!sgn) q.2.2.2) 1))
          | ⟨1, _⟩ => (1 + (1 / 4 : ℝ) * ((1 + q.1.1 3 + q.1.2 0 * (tgReflY2D (!sgn) q.2.2.2) 0) * (Real.cos (q.1.1 2) * q.2.2.1 0 - Real.sin (q.1.1 2) * q.2.2.1 1))) * (-Real.sin (q.1.1 0 + q.1.2 1 * (tgReflY2D (!sgn) q.2.2.2) 1))
          | ⟨2, _⟩ => (1 + (1 / 4 : ℝ) * ((1 + q.1.1 3 + q.1.2 0 * (tgReflY2D (!sgn) q.2.2.2) 0) * (Real.sin (q.1.1 2) * q.2.2.1 0 + Real.cos (q.1.1 2) * q.2.2.1 1))) * (Real.cos (q.1.1 1) * (-q.2.1 0) - Real.sin (q.1.1 1) * (-q.2.1 1))
          | ⟨3, _⟩ => (1 + (1 / 4 : ℝ) * ((1 + q.1.1 3 + q.1.2 0 * (tgReflY2D (!sgn) q.2.2.2) 0) * (Real.sin (q.1.1 2) * q.2.2.1 0 + Real.cos (q.1.1 2) * q.2.2.1 1))) * (Real.sin (q.1.1 1) * (-q.2.1 0) + Real.cos (q.1.1 1) * (-q.2.1 1))) := by
      funext q; ext i; fin_cases i <;> simp [s2bShellMidAlg, torusThickMap, euc2ProdToEuc4, rotAngle2D, torusAntiE0]
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (continuous_const.add (continuous_const.mul hc0)).mul ha0
    · exact (continuous_const.add (continuous_const.mul hc0)).mul ha1
    · exact (continuous_const.add (continuous_const.mul hc1)).mul hb0
    · exact (continuous_const.add (continuous_const.mul hc1)).mul hb1
  · have hEq : s2bShellMidAlg true sgn =
        fun q : D => (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i : Fin 4 =>
          match i with
          | ⟨0, _⟩ => (1 + (1 / 4 : ℝ) * (-((1 + q.1.1 3 + q.1.2 0 * (tgReflY2D (!sgn) q.2.2.2) 0) * (Real.cos (q.1.1 2) * q.2.2.1 0 - Real.sin (q.1.1 2) * q.2.2.1 1)))) * (Real.cos (q.1.1 1) * (-q.2.1 0) - Real.sin (q.1.1 1) * (-q.2.1 1))
          | ⟨1, _⟩ => (1 + (1 / 4 : ℝ) * (-((1 + q.1.1 3 + q.1.2 0 * (tgReflY2D (!sgn) q.2.2.2) 0) * (Real.cos (q.1.1 2) * q.2.2.1 0 - Real.sin (q.1.1 2) * q.2.2.1 1)))) * (Real.sin (q.1.1 1) * (-q.2.1 0) + Real.cos (q.1.1 1) * (-q.2.1 1))
          | ⟨2, _⟩ => (1 + (1 / 4 : ℝ) * (-((1 + q.1.1 3 + q.1.2 0 * (tgReflY2D (!sgn) q.2.2.2) 0) * (Real.sin (q.1.1 2) * q.2.2.1 0 + Real.cos (q.1.1 2) * q.2.2.1 1)))) * (-Real.cos (q.1.1 0 + q.1.2 1 * (tgReflY2D (!sgn) q.2.2.2) 1))
          | ⟨3, _⟩ => (1 + (1 / 4 : ℝ) * (-((1 + q.1.1 3 + q.1.2 0 * (tgReflY2D (!sgn) q.2.2.2) 0) * (Real.sin (q.1.1 2) * q.2.2.1 0 + Real.cos (q.1.1 2) * q.2.2.1 1)))) * (-Real.sin (q.1.1 0 + q.1.2 1 * (tgReflY2D (!sgn) q.2.2.2) 1))) := by
      funext q; ext i; fin_cases i <;>
        (simp [s2bShellMidAlg, torusThickMap, euc2ProdToEuc4, rotAngle2D, torusAntiE0,
          -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring)
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (continuous_const.add (continuous_const.mul hc0.neg)).mul hb0
    · exact (continuous_const.add (continuous_const.mul hc0.neg)).mul hb1
    · exact (continuous_const.add (continuous_const.mul hc1.neg)).mul ha0
    · exact (continuous_const.add (continuous_const.mul hc1.neg)).mul ha1

private lemma s2bShellMid_eq_alg (isB sgn : Bool) (pe : Euc4 × Euc 2) (z : Euc4) :
    s2bShellMid isB (pe.1 0) (pe.1 1) (pe.1 2) (pe.1 3) (pe.2 0) (pe.2 1) sgn z =
      s2bShellMidAlg isB sgn (pe, (torusThickInvTheta z, torusThickInvPhi z, torusThickInvV z)) := by
  cases isB <;> simp only [s2bShellMid, s2bShellMidAlg, ↓reduceIte, Bool.false_eq_true, neg_smul]

private lemma s2b_torusThickInv_comps_continuousOn :
    ContinuousOn torusThickInvTheta torusThickOpenDom ∧
    ContinuousOn torusThickInvPhi torusThickOpenDom ∧
    ContinuousOn torusThickInvV torusThickOpenDom := by
  have hf : Continuous euc4FstCLM := euc4FstCLM.continuous
  have hs : Continuous euc4SndCLM := euc4SndCLM.continuous
  have hf_nz : ∀ z ∈ torusThickOpenDom, ‖euc4FstCLM z‖ ≠ 0 := fun z hz => by
    change ‖(euc4ToEuc2Prod z).1‖ ≠ 0; linarith only [hz.1]
  have hs_nz : ∀ z ∈ torusThickOpenDom, ‖euc4SndCLM z‖ ≠ 0 := fun z hz => by
    change ‖(euc4ToEuc2Prod z).2‖ ≠ 0; linarith only [hz.2.2.1]
  refine ⟨?_, ?_, ?_⟩
  · have hEq : torusThickInvTheta = fun z => (EuclideanSpace.equiv (Fin 2) ℝ).symm
        (fun i : Fin 2 => ‖euc4FstCLM z‖⁻¹ * (euc4FstCLM z) i) := by
      funext z; ext i; rfl
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun i => ?_)
    exact (hf.norm.continuousOn.inv₀ hf_nz).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hf).continuousOn
  · have hEq : torusThickInvPhi = fun z => (EuclideanSpace.equiv (Fin 2) ℝ).symm
        (fun i : Fin 2 => ‖euc4SndCLM z‖⁻¹ * (euc4SndCLM z) i) := by
      funext z; ext i; rfl
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun i => ?_)
    exact (hs.norm.continuousOn.inv₀ hs_nz).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hs).continuousOn
  · have hEq : torusThickInvV = fun z => (EuclideanSpace.equiv (Fin 2) ℝ).symm
        (fun i : Fin 2 => match i with
          | ⟨0, _⟩ => (4 : ℝ) * (‖euc4FstCLM z‖ - 1)
          | ⟨1, _⟩ => (4 : ℝ) * (‖euc4SndCLM z‖ - 1)) := by
      funext z; ext i; fin_cases i <;> rfl
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun i => ?_)
    fin_cases i
    · exact (continuous_const.mul (hf.norm.sub continuous_const)).continuousOn
    · exact (continuous_const.mul (hs.norm.sub continuous_const)).continuousOn

private lemma s2b_shellMid_joint_continuousAt (isB : Bool)
    (pe0 : Euc4 × Euc 2) (z0 : Euc4) (sgn : Bool) (hz0 : z0 ∈ torusThickOpenDom) :
    ContinuousAt (fun q : (Euc4 × Euc 2) × Euc4 =>
      s2bShellMid isB (q.1.1 0) (q.1.1 1) (q.1.1 2) (q.1.1 3) (q.1.2 0) (q.1.2 1) sgn q.2)
      (pe0, z0) := by
  let D := (Euc4 × Euc 2) × Euc4
  obtain ⟨hθ_on, hφ_on, hv_on⟩ := s2b_torusThickInv_comps_continuousOn
  have hθ_c : ContinuousAt (fun q : D => torusThickInvTheta q.2) (pe0, z0) :=
    ContinuousAt.comp (g := torusThickInvTheta) (f := Prod.snd)
      (hθ_on.continuousAt (isOpen_torusThickOpenDom.mem_nhds hz0)) continuous_snd.continuousAt
  have hφ_c : ContinuousAt (fun q : D => torusThickInvPhi q.2) (pe0, z0) :=
    ContinuousAt.comp (g := torusThickInvPhi) (f := Prod.snd)
      (hφ_on.continuousAt (isOpen_torusThickOpenDom.mem_nhds hz0)) continuous_snd.continuousAt
  have hv_c : ContinuousAt (fun q : D => torusThickInvV q.2) (pe0, z0) :=
    ContinuousAt.comp (g := torusThickInvV) (f := Prod.snd)
      (hv_on.continuousAt (isOpen_torusThickOpenDom.mem_nhds hz0)) continuous_snd.continuousAt
  have harg : ContinuousAt (fun q : D =>
      (q.1, (torusThickInvTheta q.2, torusThickInvPhi q.2, torusThickInvV q.2))) (pe0, z0) :=
    continuous_fst.continuousAt.prodMk (hθ_c.prodMk (hφ_c.prodMk hv_c))
  have hEq : (fun q : D =>
      s2bShellMid isB (q.1.1 0) (q.1.1 1) (q.1.1 2) (q.1.1 3) (q.1.2 0) (q.1.2 1) sgn q.2) =
      s2bShellMidAlg isB sgn ∘
      (fun q : D => (q.1, (torusThickInvTheta q.2, torusThickInvPhi q.2, torusThickInvV q.2))) := by
    funext q; exact s2bShellMid_eq_alg isB sgn q.1 q.2
  rw [hEq]
  exact (s2b_shellMid_alg_continuous isB sgn).continuousAt.comp harg

private lemma s2b_torusChordMap_zero_mem :
    torusChordMap (0 : Euc4) ∈ swarmParTorusOpenDom := by
  have hc : torusChordMap 0 = torusThickMap torusBaseE0 torusBaseE0 0 := by
    unfold torusChordMap
    have h0 : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by
      apply Prod.ext <;> (ext i; fin_cases i <;> simp [euc4ToEuc2Prod, mkEuc2])
    rw [h0]; simp only [PiLp.zero_apply]
    have hc0 : chordS1 0 = torusBaseE0 := by ext i; fin_cases i <;> simp [chordS1, torusBaseE0]
    rw [hc0]
  rw [hc]
  exact s2b_fullThick_sub_openDom ⟨torusBaseE0, torusBaseE0, 0, norm_torusBaseE0, norm_torusBaseE0, by simp, rfl⟩

private lemma s2b_pinch_chord_continuousAt :
    ContinuousAt (fun w : Euc4 => s2bPinchTorus (torusChordMap w)) (0 : Euc4) :=
  ContinuousAt.comp (g := s2bPinchTorus) (f := torusChordMap)
    (contDiffOn_s2bPinchTorus.continuousOn.continuousAt
      (isOpen_swarmParTorusOpenDom.mem_nhds s2b_torusChordMap_zero_mem))
    s2b_contDiffAt_torusChordMap_zero.continuousAt

private lemma s2b_shellPinched_joint_continuousAt (isB : Bool)
    (p0 : Euc4) (sgn : Bool) :
    ContinuousAt (fun q : (Euc4 × Euc 2) × Euc4 =>
      s2bShellPinched isB (q.1.1 0) (q.1.1 1) (q.1.1 2) (q.1.1 3) (q.1.2 0) (q.1.2 1) sgn
        (torusChordMap q.2)) ((p0, (0 : Euc 2)), (0 : Euc4)) := by
  let D := (Euc4 × Euc 2) × Euc4
  let q0 : D := ((p0, 0), 0)
  let h_in : D → D := fun q => (q.1, s2bPinchTorus (torusChordMap q.2))
  let h_out : D → Euc4 := fun q =>
    s2bShellMid isB (q.1.1 0) (q.1.1 1) (q.1.1 2) (q.1.1 3) (q.1.2 0) (q.1.2 1) sgn q.2
  have hpinch : ContinuousAt (fun q : D => s2bPinchTorus (torusChordMap q.2)) q0 :=
    ContinuousAt.comp (g := fun w : Euc4 => s2bPinchTorus (torusChordMap w)) (f := Prod.snd)
      s2b_pinch_chord_continuousAt continuous_snd.continuousAt
  have hinner : ContinuousAt h_in q0 :=
    continuous_fst.continuousAt.prodMk hpinch
  have houter : ContinuousAt h_out (h_in q0) :=
    s2b_shellMid_joint_continuousAt isB (p0, 0) (s2bPinchTorus (torusChordMap 0)) sgn
      (s2bPinchTorus_mapsTo_openDom s2b_torusChordMap_zero_mem).1
  have hcomp : ContinuousAt (h_out ∘ h_in) q0 := houter.comp hinner
  exact hcomp.congr (Filter.Eventually.of_forall fun q => by
    dsimp only [Function.comp_apply, h_out, h_in, s2bShellPinched])

set_option maxHeartbeats 800000 in
omit [SecondCountableTopology M] in
/-- **Master Collar Hit & 4D Transversality Theorem (`s2b_exists_collar_hit`)**:
Produces uniform `(r_H_hit, r_col)` for a given `τ_p` (`|τ_p| < 1/32`) such that for EVERY
`ε_max > 0`, there is a collar hit `r_hit ∈ (r_col, 1)` and shell parameters `(τ_star, φ_star,
s_star, ε_s, δ_t)` delivering exact `torusChordMap 0` hit, `δ_ball`-bounded image in `tr.V_col`,
4D transversality (`hAe_bij`), core-axis avoidance (`hHe_axis`), and radial-ray far-set avoidance
(`hBox_disj_farT`). -/
theorem s2b_exists_collar_hit
    {G : Euc4 → M} {V_inj : Set Euc4}
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C isB)
    {τ_p δ_ball δ_par r_lo : ℝ}
    (hτp : |τ_p| < 1 / 32) (hδball : 0 < δ_ball) (hδpar : 0 < δ_par)
    (_hrlo0 : 1 / 2 ≤ r_lo) (hrlo1 : r_lo < 1) :
    ∃ (r_H_hit r_col : ℝ),
      0 < r_H_hit ∧ r_H_hit ≤ 1 / 4 ∧ r_lo < r_col ∧ r_col < 1 ∧
      (∀ r ∈ Set.Icc r_col 1, euc2ProdToEuc4 (r • rotAngle2D τ_p torusAntiE0, 0) ∈ tr.W_col) ∧
      ∀ (ε_max : ℝ), 0 < ε_max →
        ∃ (r_hit τ_star φ_star s_star ε_s δ_t : ℝ),
          r_col < r_hit ∧ r_hit < 1 ∧
          0 < ε_s ∧ ε_s < ε_max ∧ ε_s ≤ 1 / 64 ∧
          |τ_star - τ_p| < δ_par ∧ |τ_star| ≤ 1 / 32 ∧
          |φ_star| < min δ_par ε_max ∧ |φ_star| ≤ 1 / 64 ∧
          |s_star| < min δ_par ε_max ∧ |s_star| ≤ 1 / 64 ∧
          0 < δ_t ∧ δ_t ≤ ε_s / 16 ∧
          ∀ {ε_t0 ε_t1 : ℝ}, 0 < ε_t0 → ε_t0 ≤ ε_t1 → ε_t1 < δ_t → ∀ sgn : Bool,
            let S := s2bShellPinched isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn
            S2BShellParams τ_star φ_star s_star ε_s ε_t0 ε_t1 ∧
            S (torusChordMap 0) = tr.H (euc2ProdToEuc4 (r_hit • rotAngle2D τ_p torusAntiE0, 0)) ∧
            (∀ w ∈ Metric.ball (0 : Euc4) r_H_hit,
              S (torusChordMap w) ∈ tr.V_col ∧
              ‖tr.H_inv (S (torusChordMap w)) - euc2ProdToEuc4 (r_hit • rotAngle2D τ_p torusAntiE0, 0)‖ < δ_ball) ∧
            Function.Bijective (euc4SndCLM.comp ((fderiv ℝ (tr.H_inv ∘ S ∘ torusChordMap) 0).comp
              (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))) ∧
            (∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H_hit →
              euc4SndCLM (tr.H_inv (S (torusChordMap (euc2ProdToEuc4 (u, 0))))) ≠ 0) ∧
            (∀ r ∈ Set.Icc r_col r_hit,
              tr.H (euc2ProdToEuc4 (r • rotAngle2D τ_p torusAntiE0, 0)) ∉
                S '' (swarmFullThickTorus4D ∩
                  {z : Euc4 | (r_H_hit / 2) ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
                    ‖torusThickInvPhi z - torusBaseE0‖ ^ 2})) := by
  let θ_p : Euc 2 := rotAngle2D τ_p torusAntiE0
  have hθp_n : ‖θ_p‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  let z_att : Euc4 := euc2ProdToEuc4 (θ_p, 0)
  have hz_att : z_att ∈ s2bAttachingCompact := by
    refine ⟨?_, ?_⟩
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hθp_n]
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; norm_num
  let p_att0 : attachingRegion := ⟨(⟨θ_p, mem_closedBall_zero_iff.mpr hθp_n.le⟩,
    ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hθp_n⟩
  let z0 : Euc4 := tr.H z_att
  have hz0_V : z0 ∈ tr.V_col := tr.hH_mapsTo (tr.hAtt_sub hz_att)
  have hz0_eq : z0 = if isB then torusBasisBMap p_att0 else torusBasisAMap p_att0 := tr.hH_att p_att0
  let p0 : Euc4 := WithLp.toLp 2 ![τ_p, 0, 0, 0]
  -- Step 1: Core-slice `F_core(p, x) = euc4SndCLM (tr.H_inv (s2bShellCoreSlice isB p x))` near `(p0, 0)`.
  let U_slice : Set (Euc4 × Euc 2) :=
    (Set.univ ×ˢ Metric.ball (0 : Euc 2) 1) ∩
      (fun q : Euc4 × Euc 2 => s2bShellCoreSlice isB q.1 q.2) ⁻¹' tr.V_col
  have hUslice_open : IsOpen U_slice :=
    (s2b_contDiffOn_shellCoreSlice isB).continuousOn.isOpen_inter_preimage
      (isOpen_univ.prod Metric.isOpen_ball) tr.hV_open
  have hslice_p0_0 : s2bShellCoreSlice isB p0 0 = z0 := by
    have hc0 : chordS1 0 = torusBaseE0 := by ext i; fin_cases i <;> simp [chordS1, torusBaseE0]
    have hneg : -torusBaseE0 = torusAntiE0 := by ext i; fin_cases i <;> simp [torusBaseE0, torusAntiE0]
    have hp00 : p0 0 = τ_p := rfl
    have hp01 : p0 1 = 0 := rfl
    have hp02 : p0 2 = 0 := rfl
    have hp03 : p0 3 = 0 := rfl
    rw [hz0_eq]; cases isB
    · simp only [Bool.false_eq_true, ↓reduceIte, s2bShellCoreSlice, torusBasisAMap, p_att0, θ_p,
        hp00, hp01, hp02, hp03, PiLp.zero_apply, hc0, s2bPinch2D_baseE0, hneg, rotAngle2D_zero,
        mul_zero, add_zero, one_smul]
    · simp only [↓reduceIte, s2bShellCoreSlice, torusBasisBMap, p_att0, θ_p,
        hp00, hp01, hp02, hp03, PiLp.zero_apply, hc0, s2bPinch2D_baseE0, hneg, rotAngle2D_zero,
        mul_zero, add_zero, one_smul]
  have hp0_Uslice : (p0, (0 : Euc 2)) ∈ U_slice :=
    ⟨⟨trivial, mem_ball_self zero_lt_one⟩, by change s2bShellCoreSlice isB p0 0 ∈ tr.V_col; rw [hslice_p0_0]; exact hz0_V⟩
  let F_core : Euc4 × Euc 2 → Euc 2 :=
    fun q => euc4SndCLM (tr.H_inv (s2bShellCoreSlice isB q.1 q.2))
  have hFcore_cd : ContDiffOn ℝ ∞ F_core U_slice :=
    euc4SndCLM.contDiff.comp_contDiffOn
      (tr.hHinv_cd.comp ((s2b_contDiffOn_shellCoreSlice isB).mono inter_subset_left) fun _ hq => hq.2)
  have hFcore_p0 : (fun x : Euc 2 => F_core (p0, x)) =ᶠ[𝓝 (0 : Euc 2)] s2bHitWMap := by
    have hx0_mem : ((0 : Euc 2) 0) ∈ Set.Ioo (-2 : ℝ) 2 := by simp
    have hx1_mem : ((0 : Euc 2) 1) ∈ Set.Ioo (-2 : ℝ) 2 := by simp
    have hc_c0 : ContinuousAt (fun x : Euc 2 => (chordS1 (x 0)) 0) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt.comp
        (ContinuousAt.comp (g := chordS1) (f := fun x : Euc 2 => x 0)
          (contDiffOn_chordS1.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hx0_mem))
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt)
    have hc1 : ContinuousAt (fun x : Euc 2 => chordS1 (x 1)) 0 :=
      ContinuousAt.comp (g := chordS1) (f := fun x : Euc 2 => x 1)
        (contDiffOn_chordS1.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hx1_mem))
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousAt
    have hne : chordS1 ((0 : Euc 2) 1) ≠ 0 := by
      have : chordS1 0 = torusBaseE0 := by ext i; fin_cases i <;> simp [chordS1, torusBaseE0]
      simp only [PiLp.zero_apply, this]; exact norm_pos_iff.mp (by rw [norm_torusBaseE0]; norm_num)
    have hc_p0 : ContinuousAt (fun x : Euc 2 => (s2bPinch2D (chordS1 (x 1))) 0) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt.comp
        (ContinuousAt.comp (g := s2bPinch2D) (f := fun x : Euc 2 => chordS1 (x 1))
          (contDiffOn_s2bPinch2D.continuousOn.continuousAt (isOpen_ne.mem_nhds hne)) hc1)
    have hw_cont : ContinuousAt s2bHitWMap 0 := s2b_hasFDerivAt_hitWMap.continuousAt
    have hw0 : s2bHitWMap 0 = 0 := by
      have hc : chordS1 0 = torusBaseE0 := by ext i; fin_cases i <;> simp [chordS1, torusBaseE0]
      ext i; fin_cases i
      · simp [s2bHitWMap, hc, torusBaseE0]
      · simp only [s2bHitWMap, PiLp.zero_apply, hc, s2bPinch2D_baseE0]
        simp [torusBaseE0]
    have h0_pos : 0 < (chordS1 ((0 : Euc 2) 0)) 0 := by simp [chordS1]
    have h1_pos : 0 < (s2bPinch2D (chordS1 ((0 : Euc 2) 1))) 0 := by
      have hc : chordS1 0 = torusBaseE0 := by ext i; fin_cases i <;> simp [chordS1, torusBaseE0]
      simp only [PiLp.zero_apply, hc, s2bPinch2D_baseE0]; simp [torusBaseE0]
    have hwn0 : (fun x => ‖s2bHitWMap x‖) 0 < 1 := by
      change ‖s2bHitWMap 0‖ < 1; rw [hw0, norm_zero]; exact zero_lt_one
    filter_upwards [Metric.ball_mem_nhds (0 : Euc 2) (by norm_num : (0 : ℝ) < 1),
      hc_c0.eventually (Ioi_mem_nhds h0_pos),
      hc_p0.eventually (Ioi_mem_nhds h1_pos),
      hw_cont.norm.eventually (Iio_mem_nhds hwn0)] with x hx h0p h1p hwn
    have hx0 : |x 0| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x (0 : Fin 2)).trans_lt (mem_ball_zero_iff.mp hx)).le.trans (by norm_num)
    have hx1 : |x 1| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x (1 : Fin 2)).trans_lt (mem_ball_zero_iff.mp hx)).le.trans (by norm_num)
    have hu0 := s2b_unit_eq_rot_arcsin (norm_chordS1 hx0) h0p
    have hu1 := s2b_unit_eq_rot_arcsin (by rw [norm_s2bPinch2D, norm_chordS1 hx1]) h1p
    let px : attachingRegion := ⟨(⟨θ_p, mem_closedBall_zero_iff.mpr hθp_n.le⟩,
      ⟨s2bHitWMap x, mem_closedBall_zero_iff.mpr hwn.le⟩), mem_sphere_zero_iff_norm.mpr hθp_n⟩
    have hslice_eq : s2bShellCoreSlice isB p0 x = if isB then torusBasisBMap px else torusBasisAMap px := by
      have h80 : (1 / 8 : ℝ) * (s2bHitWMap x) 0 = Real.arcsin ((chordS1 (x 0)) 1) := by
        simp only [s2bHitWMap, Matrix.cons_val_zero]; ring
      have h81 : (1 / 8 : ℝ) * (s2bHitWMap x) 1 = Real.arcsin ((s2bPinch2D (chordS1 (x 1))) 1) := by
        simp only [s2bHitWMap, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
      have hp00 : p0 0 = τ_p := rfl
      have hp01 : p0 1 = 0 := rfl
      have hp02 : p0 2 = 0 := rfl
      have hp03 : p0 3 = 0 := rfl
      cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte, s2bShellCoreSlice, torusBasisAMap, px, θ_p,
          hp00, hp01, hp02, hp03, rotAngle2D_zero, add_zero, one_smul, h80, h81]
        rw [← hu0.2, ← hu1.1]
      · simp only [↓reduceIte, s2bShellCoreSlice, torusBasisBMap, px, θ_p,
          hp00, hp01, hp02, hp03, rotAngle2D_zero, add_zero, one_smul, h80, h81]
        rw [← hu0.2, ← hu1.2]
    have hzx_att : handleToEuc4 px.1 ∈ s2bAttachingCompact := by
      refine ⟨?_, ?_⟩
      · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hθp_n]
      · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hwn.le
    dsimp only [F_core]
    rw [hslice_eq, ← tr.hH_att px, tr.hH_left _ (tr.hAtt_sub hzx_att)]
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  -- Quantitative IFT ball `B(p0, δ_F) × B(0, r_HF)` for `D₂ F_core`.
  let eL0 := ContinuousLinearEquiv.ofBijective s2bDiag8_12CLM
    (LinearMap.ker_eq_bot.mpr s2bDiag8_12CLM_bijective.1)
    (LinearMap.range_eq_top.mpr s2bDiag8_12CLM_bijective.2)
  let inr2 : Euc 2 →L[ℝ] (Euc4 × Euc 2) :=
    ContinuousLinearMap.inr ℝ Euc4 (Euc 2)
  have hD2_eq : ∀ q ∈ U_slice, fderiv ℝ (fun y : Euc 2 => F_core (q.1, y)) q.2 =
      (fderiv ℝ F_core q).comp inr2 := fun q hq => by
    have hF_diff : DifferentiableAt ℝ F_core q :=
      (hFcore_cd.contDiffAt (hUslice_open.mem_nhds hq)).differentiableAt (by simp)
    have hι : HasFDerivAt (fun y : Euc 2 => (q.1, y)) inr2 q.2 :=
      (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
    exact (hF_diff.hasFDerivAt.comp q.2 hι).fderiv
  have hD2_p0 : (fderiv ℝ F_core (p0, 0)).comp inr2 = s2bDiag8_12CLM := by
    rw [← hD2_eq (p0, 0) hp0_Uslice, hFcore_p0.fderiv_eq, s2b_hasFDerivAt_hitWMap.fderiv]
  let errOp : Euc4 × Euc 2 → ℝ := fun q =>
    ‖eL0.symm.toContinuousLinearMap.comp ((fderiv ℝ F_core q).comp inr2) - ContinuousLinearMap.id ℝ (Euc 2)‖
  have herr_cont : ContinuousAt errOp (p0, 0) := by
    have hfd : ContinuousAt (fderiv ℝ F_core) (p0, 0) :=
      (hFcore_cd.continuousOn_fderiv_of_isOpen hUslice_open (by simp)).continuousAt
        (hUslice_open.mem_nhds hp0_Uslice)
    have hcomp1 : ContinuousAt (fun q => (fderiv ℝ F_core q).comp inr2) (p0, 0) :=
      ((ContinuousLinearMap.compL ℝ (Euc 2) (Euc4 × Euc 2) (Euc 2)).flip inr2).continuous.continuousAt.comp hfd
    have hcomp2 : ContinuousAt (fun q => eL0.symm.toContinuousLinearMap.comp ((fderiv ℝ F_core q).comp inr2)) (p0, 0) :=
      (ContinuousLinearMap.compL ℝ (Euc 2) (Euc 2) (Euc 2) eL0.symm.toContinuousLinearMap).continuous.continuousAt.comp hcomp1
    exact (hcomp2.sub continuousAt_const).norm
  have herr0 : errOp (p0, 0) < 1 / 2 := by
    have h0 : eL0.symm.toContinuousLinearMap.comp ((fderiv ℝ F_core (p0, 0)).comp inr2) -
        ContinuousLinearMap.id ℝ (Euc 2) = 0 := by
      rw [hD2_p0]; ext v; simp [eL0]
    dsimp only [errOp]; rw [h0, norm_zero]; norm_num
  have hnear_nhds : ∀ᶠ q in 𝓝 (p0, (0 : Euc 2)), q ∈ U_slice ∧ errOp q < 1 / 2 :=
    Filter.inter_mem (hUslice_open.mem_nhds hp0_Uslice) (herr_cont.eventually (Iio_mem_nhds herr0))
  rw [nhds_prod_eq] at hnear_nhds
  obtain ⟨U_p1, hUp1, U_x1, hUx1, hnear_sub⟩ := Filter.mem_prod_iff.mp hnear_nhds
  obtain ⟨δ_F, hδF0, hδF_sub⟩ := Metric.mem_nhds_iff.mp hUp1
  obtain ⟨r_HF, hrHF0, hrHF_sub⟩ := Metric.mem_nhds_iff.mp hUx1
  -- Step 2: Joint continuity of `s2bShellPinched ... (torusChordMap w)` around `((p0, 0), 0)`.
  let fullMap (sgn : Bool) : (Euc4 × Euc 2) × Euc4 → Euc4 := fun q =>
    s2bShellPinched isB (q.1.1 0) (q.1.1 1) (q.1.1 2) (q.1.1 3) (q.1.2 0) (q.1.2 1) sgn (torusChordMap q.2)
  have hfull_cont : ∀ sgn : Bool, ContinuousAt (fullMap sgn) ((p0, (0 : Euc 2)), (0 : Euc4)) :=
    fun sgn => s2b_shellPinched_joint_continuousAt isB p0 sgn
  have hfull_val : ∀ sgn : Bool, fullMap sgn ((p0, (0 : Euc 2)), 0) = z0 := fun sgn => by
    have h00 : (0 : Euc4) = euc2ProdToEuc4 (0, 0) := by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    dsimp only [fullMap]; rw [h00]
    simpa only [PiLp.zero_apply] using (s2bShellPinched_on_chord_core isB p0 0 0 sgn (by simp) (by simp)).trans hslice_p0_0
  have hball_nhds : ∀ sgn : Bool, ∀ᶠ q in 𝓝 ((p0, (0 : Euc 2)), (0 : Euc4)),
      fullMap sgn q ∈ tr.V_col ∧ ‖tr.H_inv (fullMap sgn q) - z_att‖ < δ_ball / 2 := fun sgn => by
    have hV_ev : ∀ᶠ q in 𝓝 ((p0, (0 : Euc 2)), (0 : Euc4)), fullMap sgn q ∈ tr.V_col :=
      (hfull_cont sgn).eventually (tr.hV_open.mem_nhds (hfull_val sgn ▸ hz0_V))
    have hH_c : ContinuousAt (fun q => ‖tr.H_inv (fullMap sgn q) - z_att‖) ((p0, (0 : Euc 2)), 0) :=
      (((tr.hHinv_cd.continuousOn.continuousAt (tr.hV_open.mem_nhds (hfull_val sgn ▸ hz0_V))).comp
        (hfull_cont sgn)).sub continuousAt_const).norm
    have hH0 : ‖tr.H_inv (fullMap sgn ((p0, (0 : Euc 2)), 0)) - z_att‖ < δ_ball / 2 := by
      rw [hfull_val sgn, show z0 = tr.H z_att from rfl, tr.hH_left _ (tr.hAtt_sub hz_att), sub_self, norm_zero]
      linarith
    exact hV_ev.and (hH_c.eventually (Iio_mem_nhds hH0))
  have hball_both := (hball_nhds false).and (hball_nhds true)
  rw [nhds_prod_eq] at hball_both
  obtain ⟨U_pt, hUpt, U_w, hUw, hball_sub⟩ := Filter.mem_prod_iff.mp hball_both
  obtain ⟨δ_B, hδB0, hδB_sub⟩ := Metric.mem_nhds_iff.mp hUpt
  obtain ⟨r_HB, hrHB0, hrHB_sub⟩ := Metric.mem_nhds_iff.mp hUw
  let r_H_hit : ℝ := min (min r_HF r_HB) (1 / 4)
  have hrH0 : 0 < r_H_hit := lt_min (lt_min hrHF0 hrHB0) (by norm_num)
  have hrH_le : r_H_hit ≤ 1 / 4 := min_le_right _ _
  -- Step 3: Uniform far-set lower bound `d_far > 0` and collar threshold `r_col ∈ (r_lo, 1)`.
  obtain ⟨c_pinch, hc_pinch0, hc_pinch⟩ := s2b_pinch_away_min (show 0 < r_H_hit / 4 by linarith)
  let d_far : ℝ := min (r_H_hit / 8) (c_pinch / 4)
  have hdfar0 : 0 < d_far := lt_min (by linarith) (by linarith)
  let rayPt : ℝ → Euc4 := fun r => euc2ProdToEuc4 (r • θ_p, 0)
  have hray_cont : Continuous rayPt :=
    euc2ProdToEuc4CLM.continuous.comp ((continuous_id.smul continuous_const).prodMk continuous_const)
  have hray1 : rayPt 1 = z_att := by simp [rayPt, z_att]
  have hray_W : ∀ᶠ r in 𝓝 (1 : ℝ), rayPt r ∈ tr.W_col :=
    hray_cont.continuousAt.eventually (tr.hW_open.mem_nhds (hray1 ▸ tr.hAtt_sub hz_att))
  have hHray_c : ContinuousAt (fun r => tr.H (rayPt r)) 1 :=
    (tr.hH_cd.continuousOn.continuousAt (tr.hW_open.mem_nhds (hray1 ▸ tr.hAtt_sub hz_att))).comp hray_cont.continuousAt
  have hHray1 : tr.H (rayPt 1) = z0 := by rw [hray1]
  have hinv_Hray_c : ContinuousAt (fun r =>
      (torusThickInvTheta (tr.H (rayPt r)),
       torusThickInvPhi (tr.H (rayPt r)),
       torusThickInvV (tr.H (rayPt r)))) 1 :=
    ContinuousAt.comp (g := fun z => (torusThickInvTheta z, torusThickInvPhi z, torusThickInvV z))
      (f := fun r => tr.H (rayPt r))
      (contDiffOn_torusThickInv.continuousOn.continuousAt
        (isOpen_torusThickOpenDom.mem_nhds (tr.hV_sub_dom (hHray1 ▸ hz0_V))))
      hHray_c
  have hz0_inv :
      (if isB then torusThickInvTheta z0 else torusThickInvPhi z0) = torusAntiE0 ∧
      (if isB then torusThickInvPhi z0 else torusThickInvTheta z0) = θ_p ∧
      torusThickInvV z0 = (if isB then torusAntiE0 else torusBaseE0) := by
    rw [hz0_eq]; cases isB
    · simp only [Bool.false_eq_true, ↓reduceIte, torusBasisAMap, p_att0, PiLp.zero_apply, mul_zero, rotAngle2D_zero]
      obtain ⟨k1, k2, k3, _⟩ := torusThickInv_leftInverse_open (v := torusBaseE0) hθp_n norm_torusAntiE0
        (by simp [torusBaseE0]) (by simp [torusBaseE0])
      exact ⟨k2, k1, k3⟩
    · simp only [↓reduceIte, torusBasisBMap, p_att0, PiLp.zero_apply, mul_zero, rotAngle2D_zero]
      obtain ⟨k1, k2, k3, _⟩ := torusThickInv_leftInverse_open (v := torusAntiE0) norm_torusAntiE0 hθp_n
        (by simp [torusAntiE0]) (by simp [torusAntiE0])
      exact ⟨k1, k2, k3⟩
  have hfar_ev1 : ∀ᶠ r in 𝓝 (1 : ℝ),
      ‖(if isB then torusThickInvTheta (tr.H (rayPt r)) else torusThickInvPhi (tr.H (rayPt r))) - torusAntiE0‖ < d_far := by
    have hc : ContinuousAt (fun r => ‖(if isB then torusThickInvTheta (tr.H (rayPt r)) else torusThickInvPhi (tr.H (rayPt r))) - torusAntiE0‖) 1 := by
      cases isB
      · exact (((continuous_fst.comp continuous_snd).continuousAt.comp hinv_Hray_c).sub continuousAt_const).norm
      · exact ((continuous_fst.continuousAt.comp hinv_Hray_c).sub continuousAt_const).norm
    exact hc.eventually (Iio_mem_nhds (by dsimp only; rw [hHray1, hz0_inv.1, sub_self, norm_zero]; exact hdfar0))
  have hfar_ev2 : ∀ᶠ r in 𝓝 (1 : ℝ),
      ‖torusThickInvV (tr.H (rayPt r)) - (if isB then torusAntiE0 else torusBaseE0)‖ < d_far := by
    have hc : ContinuousAt (fun r => ‖torusThickInvV (tr.H (rayPt r)) - (if isB then torusAntiE0 else torusBaseE0)‖) 1 :=
      (((continuous_snd.comp continuous_snd).continuousAt.comp hinv_Hray_c).sub continuousAt_const).norm
    exact hc.eventually (Iio_mem_nhds (by dsimp only; rw [hHray1, hz0_inv.2.2, sub_self, norm_zero]; exact hdfar0))
  have hrad_out_ev : ∀ᶠ r in 𝓝[<] (1 : ℝ), 1 < ‖torusThickInvV (tr.H (rayPt r))‖ := by
    let φ_rad : Euc4 → ℝ := fun x => ‖torusThickInvV (tr.H x)‖ ^ 2 - 1
    have hφ_cd : ContDiffOn ℝ ∞ φ_rad tr.W_col :=
      (s2b_contDiff_norm_sq_euc2'.comp_contDiffOn
        (((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).comp
          tr.hH_cd fun _ hx => tr.hV_sub_dom (tr.hH_mapsTo hx))).sub contDiffOn_const
    have hray_d : HasDerivAt rayPt (euc2ProdToEuc4 (euc4FstCLM z_att, 0)) 1 := by
      have hf : euc4FstCLM z_att = θ_p := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hf]
      have h1 := ((hasDerivAt_id (1 : ℝ)).smul_const θ_p).prodMk (hasDerivAt_const (1 : ℝ) (0 : Euc 2))
      have h2 := euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 1 h1
      have heq : euc2ProdToEuc4CLM ((1 : ℝ) • θ_p, (0 : Euc 2)) = euc2ProdToEuc4 (θ_p, 0) := by
        rw [one_smul]; rfl
      rw [heq] at h2; exact h2
    have hφ_at : HasFDerivAt φ_rad (fderiv ℝ φ_rad z_att) (rayPt 1) := by
      rw [hray1]
      exact ((hφ_cd.contDiffAt (tr.hW_open.mem_nhds (tr.hAtt_sub hz_att))).differentiableAt (by simp)).hasFDerivAt
    have hcomp_d : HasDerivAt (φ_rad ∘ rayPt) (fderiv ℝ φ_rad z_att (euc2ProdToEuc4 (euc4FstCLM z_att, 0))) 1 :=
      hφ_at.comp_hasDerivAt 1 hray_d
    have hval1 : (φ_rad ∘ rayPt) 1 = 0 := by
      change ‖torusThickInvV (tr.H (rayPt 1))‖ ^ 2 - 1 = 0
      rw [hHray1, hz0_inv.2.2]
      cases isB <;> simp [norm_torusBaseE0, norm_torusAntiE0]
    have hslope := hcomp_d.tendsto_slope_zero_left.eventually (Iio_mem_nhds (tr.hRad_neg z_att hz_att))
    have hneg_t : ∀ᶠ t : ℝ in 𝓝[<] (0 : ℝ), 0 < φ_rad (rayPt (1 + t)) := by
      filter_upwards [hslope, self_mem_nhdsWithin] with t ht ht_neg
      rw [hval1, sub_zero] at ht
      simp only [Function.comp_apply, smul_eq_mul] at ht
      have ht0 : t < 0 := ht_neg
      nlinarith [inv_lt_zero.mpr ht0, mul_inv_cancel₀ ht0.ne]
    have hshift : Tendsto (fun r : ℝ => r - 1) (𝓝[<] (1 : ℝ)) (𝓝[<] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      have hcont : ContinuousAt (fun r : ℝ => r - 1) 1 := (continuous_id.sub continuous_const).continuousAt
      exact ⟨by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with r (hr : r < 1); show r - 1 < 0; linarith only [hr]⟩
    filter_upwards [hshift.eventually hneg_t] with r hr
    have h1 : 0 < ‖torusThickInvV (tr.H (rayPt r))‖ ^ 2 - 1 := by
      simpa [φ_rad, add_sub_cancel] using hr
    nlinarith [norm_nonneg (torusThickInvV (tr.H (rayPt r)))]
  obtain ⟨δ_col, hδcol0, hδcol_sub⟩ := Metric.mem_nhds_iff.mp (hray_W.and (hfar_ev1.and hfar_ev2))
  let r_col : ℝ := max ((r_lo + 1) / 2) (1 - δ_col / 2)
  have hrlo_rcol : r_lo < r_col := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hrcol_lt1 : r_col < 1 := max_lt (by linarith) (by linarith)
  have hrcol_prop : ∀ r ∈ Set.Icc r_col 1,
      rayPt r ∈ tr.W_col ∧
      ‖(if isB then torusThickInvTheta (tr.H (rayPt r)) else torusThickInvPhi (tr.H (rayPt r))) - torusAntiE0‖ < d_far ∧
      ‖torusThickInvV (tr.H (rayPt r)) - (if isB then torusAntiE0 else torusBaseE0)‖ < d_far := fun r hr => by
    apply hδcol_sub
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [hr.2])]
    have : 1 - δ_col / 2 ≤ r := (le_max_right _ _).trans hr.1
    linarith
  refine ⟨r_H_hit, r_col, hrH0, hrH_le, hrlo_rcol, hrcol_lt1, fun r hr => (hrcol_prop r hr).1,
    fun ε_max hεmax => ?_⟩
  -- Step 4: Pick `r_hit ∈ (r_col, 1)` close to `1` and read off exact `(τ_star, φ_star, s_star, ε_s)`.
  let δ_lim : ℝ := min (min (min δ_par (min (δ_F / 2) (δ_B / 2))) (min (1 / 64) (min (1 / 32 - |τ_p|) (d_far / 4))))
    (min (δ_ball / 2) (min ε_max (1 / 4)))
  have hδlim0 : 0 < δ_lim :=
    lt_min (lt_min (lt_min hδpar (lt_min (half_pos hδF0) (half_pos hδB0)))
      (lt_min (by norm_num) (lt_min (by linarith) (by linarith))))
      (lt_min (by linarith) (lt_min hεmax (by norm_num)))
  let u_other (r : ℝ) : Euc 2 :=
    if isB then torusThickInvTheta (tr.H (rayPt r)) else torusThickInvPhi (tr.H (rayPt r))
  let u_main (r : ℝ) : Euc 2 :=
    if isB then torusThickInvPhi (tr.H (rayPt r)) else torusThickInvTheta (tr.H (rayPt r))
  let u_v (r : ℝ) : Euc 2 :=
    ‖torusThickInvV (tr.H (rayPt r))‖⁻¹ • torusThickInvV (tr.H (rayPt r))
  have hu_other_c : ContinuousAt u_other 1 := by
    cases isB
    · exact (continuous_fst.comp continuous_snd).continuousAt.comp hinv_Hray_c
    · exact continuous_fst.continuousAt.comp hinv_Hray_c
  have hu_main_c : ContinuousAt u_main 1 := by
    cases isB
    · exact continuous_fst.continuousAt.comp hinv_Hray_c
    · exact (continuous_fst.comp continuous_snd).continuousAt.comp hinv_Hray_c
  have huv_c : ContinuousAt u_v 1 := by
    have hv_c : ContinuousAt (fun r => torusThickInvV (tr.H (rayPt r))) 1 :=
      (continuous_snd.comp continuous_snd).continuousAt.comp hinv_Hray_c
    have hne : ‖torusThickInvV (tr.H (rayPt 1))‖ ≠ 0 := by
      rw [hHray1, hz0_inv.2.2]; cases isB <;> simp [norm_torusBaseE0, norm_torusAntiE0]
    exact (hv_c.norm.inv₀ hne).smul hv_c
  let τ_fn (r : ℝ) : ℝ := Real.arcsin (-(u_main r 1))
  let φ_fn (r : ℝ) : ℝ := Real.arcsin (-(u_other r 1))
  let s_fn (r : ℝ) : ℝ := Real.arcsin (if isB then -(u_v r 1) else u_v r 1)
  let ε_fn (r : ℝ) : ℝ := ‖torusThickInvV (tr.H (rayPt r))‖ - 1
  have hτ_1 : τ_fn 1 = τ_p := by
    dsimp only [τ_fn, u_main]; rw [hHray1, hz0_inv.2.1]
    simp only [θ_p, rotAngle2D_torusAntiE0, Matrix.cons_val_one, Matrix.cons_val_zero, neg_neg]
    exact Real.arcsin_sin (by linarith only [(abs_lt.mp hτp).1, Real.two_le_pi])
      (by linarith only [(abs_lt.mp hτp).2, Real.two_le_pi])
  have hφ_1 : φ_fn 1 = 0 := by
    dsimp only [φ_fn, u_other]; rw [hHray1, hz0_inv.1]; simp [torusAntiE0]
  have hs_1 : s_fn 1 = 0 := by
    dsimp only [s_fn, u_v]; rw [hHray1, hz0_inv.2.2]
    cases isB
    · simp [torusBaseE0]
    · simp [torusAntiE0]
  have hε_1 : ε_fn 1 = 0 := by
    dsimp only [ε_fn]; rw [hHray1, hz0_inv.2.2]
    cases isB <;> simp [norm_torusBaseE0, norm_torusAntiE0]
  have hτ_c : ContinuousAt τ_fn 1 :=
    Real.continuous_arcsin.continuousAt.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousAt.comp hu_main_c).neg
  have hφ_c : ContinuousAt φ_fn 1 :=
    Real.continuous_arcsin.continuousAt.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousAt.comp hu_other_c).neg
  have hs_c : ContinuousAt s_fn 1 := by
    cases isB
    · exact Real.continuous_arcsin.continuousAt.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousAt.comp huv_c)
    · exact Real.continuous_arcsin.continuousAt.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousAt.comp huv_c).neg
  have hε_c : ContinuousAt ε_fn 1 :=
    (((continuous_snd.comp continuous_snd).continuousAt.comp hinv_Hray_c).norm).sub continuousAt_const
  have hm0_pos : 0 < -(u_main 1 0) := by
    dsimp only [u_main]; rw [hHray1, hz0_inv.2.1]
    simp only [θ_p, rotAngle2D_torusAntiE0, Matrix.cons_val_zero, neg_neg]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hτp).1, Real.two_le_pi],
      by linarith [(abs_lt.mp hτp).2, Real.two_le_pi]⟩
  have ho0_pos : 0 < -(u_other 1 0) := by
    dsimp only [u_other]; rw [hHray1, hz0_inv.1]; simp [torusAntiE0]
  have hv0_pos : 0 < (if isB then -(u_v 1 0) else u_v 1 0) := by
    dsimp only [u_v]; rw [hHray1, hz0_inv.2.2]
    cases isB
    · simp [torusBaseE0]
    · simp [torusAntiE0]
  have hev_left : ∀ᶠ r in 𝓝[<] (1 : ℝ),
      r_col < r ∧ 1 - r < δ_ball / 2 ∧
      1 < ‖torusThickInvV (tr.H (rayPt r))‖ ∧
      rayPt r ∈ tr.W_col ∧
      0 < -(u_main r 0) ∧ 0 < -(u_other r 0) ∧ 0 < (if isB then -(u_v r 0) else u_v r 0) ∧
      |τ_fn r - τ_p| < δ_lim ∧ |φ_fn r| < δ_lim ∧ |s_fn r| < δ_lim ∧ |ε_fn r| < δ_lim := by
    have h1 : ∀ᶠ r in 𝓝[<] (1 : ℝ), r_col < r :=
      (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hrcol_lt1)
    have h2 : ∀ᶠ r in 𝓝[<] (1 : ℝ), 1 - r < δ_ball / 2 :=
      ((continuousAt_const.sub continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds (by linarith only [hδball] : (1 : ℝ) - 1 < δ_ball / 2))
    have hW : ∀ᶠ r in 𝓝[<] (1 : ℝ), rayPt r ∈ tr.W_col := hray_W.filter_mono nhdsWithin_le_nhds
    have hm0 : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < -(u_main r 0) :=
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt.comp hu_main_c).neg).tendsto.mono_left
        nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hm0_pos)
    have ho0 : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < -(u_other r 0) :=
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt.comp hu_other_c).neg).tendsto.mono_left
        nhdsWithin_le_nhds).eventually (Ioi_mem_nhds ho0_pos)
    have hv0 : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < (if isB then -(u_v r 0) else u_v r 0) := by
      cases isB
      · exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt.comp huv_c).tendsto.mono_left
          nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hv0_pos)
      · exact ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt.comp huv_c).neg).tendsto.mono_left
          nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hv0_pos)
    have hτe : ∀ᶠ r in 𝓝[<] (1 : ℝ), |τ_fn r - τ_p| < δ_lim :=
      (((hτ_c.sub continuousAt_const).abs).tendsto.mono_left nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds (by change |τ_fn 1 - τ_p| < δ_lim; rw [hτ_1, sub_self, abs_zero]; exact hδlim0))
    have hφe : ∀ᶠ r in 𝓝[<] (1 : ℝ), |φ_fn r| < δ_lim :=
      (hφ_c.abs.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds (by rw [hφ_1, abs_zero]; exact hδlim0))
    have hse : ∀ᶠ r in 𝓝[<] (1 : ℝ), |s_fn r| < δ_lim :=
      (hs_c.abs.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds (by rw [hs_1, abs_zero]; exact hδlim0))
    have hεe : ∀ᶠ r in 𝓝[<] (1 : ℝ), |ε_fn r| < δ_lim :=
      (hε_c.abs.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds (by rw [hε_1, abs_zero]; exact hδlim0))
    filter_upwards [h1, h2, hrad_out_ev, hW, hm0, ho0, hv0, hτe, hφe, hse, hεe] with r
      a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
  have hlt1_ev : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), r < 1 := self_mem_nhdsWithin
  obtain ⟨r_hit, hr_lt1, hrcol_lt, hr_dball, hrad_gt1, hrhit_W, hm0p, ho0p, hv0p,
    hτ_lt, hφ_lt, hs_lt, hε_lt⟩ := (hlt1_ev.and hev_left).exists
  let τ_star := τ_fn r_hit
  let φ_star := φ_fn r_hit
  let s_star := s_fn r_hit
  let ε_s := ε_fn r_hit
  have hεs0 : 0 < ε_s := by dsimp only [ε_s, ε_fn]; linarith only [hrad_gt1]
  have hεs_lt_lim : ε_s < δ_lim := by rwa [abs_of_pos hεs0] at hε_lt
  let δ_t : ℝ := min (ε_s / 16) (δ_B / 2)
  have hδt0 : 0 < δ_t := lt_min (by linarith only [hεs0]) (half_pos hδB0)
  have hτ_le32 : |τ_star| ≤ 1 / 32 := by
    have h1 : δ_lim ≤ 1 / 32 - |τ_p| := ((min_le_left _ _).trans (min_le_right _ _)).trans
      ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : |τ_star| - |τ_p| ≤ |τ_star - τ_p| := abs_sub_abs_le_abs_sub τ_star τ_p
    linarith only [h1, h2, hτ_lt]
  have hφ_le64 : |φ_star| ≤ 1 / 64 := hφ_lt.le.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hs_le64 : |s_star| ≤ 1 / 64 := hs_lt.le.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hεs_le64 : ε_s ≤ 1 / 64 := hεs_lt_lim.le.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hδlim_par : δ_lim ≤ δ_par := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδlim_F : δ_lim ≤ δ_F / 2 := (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδlim_B : δ_lim ≤ δ_B / 2 := (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hδlim_far : δ_lim ≤ d_far / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδlim_εmax : δ_lim ≤ ε_max := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hH_rhit_dom : tr.H (rayPt r_hit) ∈ torusThickOpenDom := tr.hV_sub_dom (tr.hH_mapsTo hrhit_W)
  obtain ⟨hθr1, hφr1⟩ := s2b_torusThickInv_unit hH_rhit_dom
  have huv_n : ‖u_v r_hit‖ = 1 := by
    dsimp only [u_v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith only [hrad_gt1])),
      inv_mul_cancel₀ (by linarith only [hrad_gt1])]
  have hmain_eq : u_main r_hit = rotAngle2D τ_star torusAntiE0 := by
    have hu1 : ‖-u_main r_hit‖ = 1 := by
      rw [norm_neg]; dsimp only [u_main]; cases isB <;> [exact hθr1; exact hφr1]
    have hrec := (s2b_unit_eq_rot_arcsin hu1 hm0p).2
    simpa [τ_star, τ_fn] using hrec
  have hother_eq : u_other r_hit = rotAngle2D φ_star torusAntiE0 := by
    have hu1 : ‖-u_other r_hit‖ = 1 := by
      rw [norm_neg]; dsimp only [u_other]; cases isB <;> [exact hφr1; exact hθr1]
    have hrec := (s2b_unit_eq_rot_arcsin hu1 ho0p).2
    simpa [φ_star, φ_fn] using hrec
  have hv_eq : torusThickInvV (tr.H (rayPt r_hit)) =
      (1 + ε_s) • rotAngle2D s_star (if isB then torusAntiE0 else torusBaseE0) := by
    have hsm : torusThickInvV (tr.H (rayPt r_hit)) = (1 + ε_s) • u_v r_hit := by
      dsimp only [u_v, ε_s, ε_fn]
      rw [smul_smul, show 1 + (‖torusThickInvV (tr.H (rayPt r_hit))‖ - 1) = ‖torusThickInvV (tr.H (rayPt r_hit))‖ by ring,
        mul_inv_cancel₀ (by linarith only [hrad_gt1]), one_smul]
    rw [hsm]; congr 1
    cases isB
    · simp only [Bool.false_eq_true, ↓reduceIte] at hv0p ⊢
      exact (s2b_unit_eq_rot_arcsin huv_n hv0p).1
    · simp only [↓reduceIte] at hv0p ⊢
      have hrec := (s2b_unit_eq_rot_arcsin (by rw [norm_neg]; exact huv_n) hv0p).2
      simpa [s_star, s_fn] using hrec
  refine ⟨r_hit, τ_star, φ_star, s_star, ε_s, δ_t,
    hrcol_lt, hr_lt1, hεs0, hεs_lt_lim.trans_le hδlim_εmax, hεs_le64,
    hτ_lt.trans_le hδlim_par, hτ_le32,
    lt_min (hφ_lt.trans_le hδlim_par) (hφ_lt.trans_le hδlim_εmax), hφ_le64,
    lt_min (hs_lt.trans_le hδlim_par) (hs_lt.trans_le hδlim_εmax), hs_le64,
    hδt0, min_le_left _ _, fun {ε_t0 ε_t1} hε0_pos hε0_le hε1_lt sgn => ?_⟩
  dsimp only
  set S := s2bShellPinched isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn
  have hparams : S2BShellParams τ_star φ_star s_star ε_s ε_t0 ε_t1 :=
    ⟨hτ_le32.trans (by norm_num), hφ_le64.trans (by norm_num), hs_le64.trans (by norm_num),
     hεs0, hεs_le64, hε0_pos, hε0_le, hε1_lt.le.trans (min_le_left _ _)⟩
  have hhit_eq : S (torusChordMap 0) = tr.H (rayPt r_hit) := by
    rw [← torusThickMap_torusThickInv hH_rhit_dom]
    dsimp only [S]
    rw [s2bShellPinched_at_chord0]
    cases isB
    · change s2bShellMidA _ _ _ _ _ _ sgn (torusChordMap 0) = _
      rw [s2bShellMidA_at_chord0]
      dsimp only [u_main, u_other] at hmain_eq hother_eq
      simp only [Bool.false_eq_true, ↓reduceIte] at hmain_eq hother_eq hv_eq
      rw [hmain_eq, hother_eq, hv_eq]
    · change s2bShellMidB _ _ _ _ _ _ sgn (torusChordMap 0) = _
      rw [s2bShellMidB_at_chord0]
      dsimp only [u_main, u_other] at hmain_eq hother_eq
      simp only [↓reduceIte] at hmain_eq hother_eq hv_eq
      rw [hmain_eq, hother_eq, hv_eq]
  let p_hit : Euc4 := WithLp.toLp 2 ![τ_star, φ_star, s_star, ε_s]
  have hp_dist_lim : dist p_hit p0 < 2 * δ_lim := by
    rw [dist_eq_norm]
    have hsq : ‖p_hit - p0‖ ^ 2 < (2 * δ_lim) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [PiLp.sub_apply, p_hit, p0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        sub_zero, Real.norm_eq_abs, sq_abs]
      have h1 : (τ_star - τ_p) ^ 2 < δ_lim ^ 2 := by rw [← sq_abs]; nlinarith only [hτ_lt, abs_nonneg (τ_star - τ_p)]
      have h2 : φ_star ^ 2 < δ_lim ^ 2 := by rw [← sq_abs]; nlinarith only [hφ_lt, abs_nonneg φ_star]
      have h3 : s_star ^ 2 < δ_lim ^ 2 := by rw [← sq_abs]; nlinarith only [hs_lt, abs_nonneg s_star]
      have h4 : ε_s ^ 2 < δ_lim ^ 2 := by rw [← sq_abs]; nlinarith only [hε_lt, abs_nonneg ε_s]
      linarith only [h1, h2, h3, h4]
    nlinarith only [hsq, norm_nonneg (p_hit - p0), hδlim0]
  have hball_prop : ∀ w ∈ Metric.ball (0 : Euc4) r_H_hit,
      S (torusChordMap w) ∈ tr.V_col ∧ ‖tr.H_inv (S (torusChordMap w)) - rayPt r_hit‖ < δ_ball := fun w hw => by
    let e_vec : Euc 2 := WithLp.toLp 2 ![ε_t0, ε_t1]
    have he_lt : dist e_vec 0 < δ_B := by
      rw [dist_zero_right]
      have hsq : ‖e_vec‖ ^ 2 < δ_B ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [e_vec, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        have h0_lt : ε_t0 < δ_B / 2 := (hε0_le.trans_lt hε1_lt).trans_le (min_le_right _ _)
        have h1_lt : ε_t1 < δ_B / 2 := hε1_lt.trans_le (min_le_right _ _)
        nlinarith only [h0_lt, h1_lt, hε0_pos, lt_of_lt_of_le hε0_pos hε0_le, hδB0]
      nlinarith only [hsq, norm_nonneg e_vec, hδB0]
    have hpt_mem : (p_hit, e_vec) ∈ Metric.ball (p0, (0 : Euc 2)) δ_B := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (by linarith only [hp_dist_lim, hδlim_B]) he_lt
    have hw_mem : w ∈ Metric.ball (0 : Euc4) r_HB :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hw
    have hres := hball_sub (Set.mk_mem_prod (hδB_sub hpt_mem) (hrHB_sub hw_mem))
    have hres_s : fullMap sgn ((p_hit, e_vec), w) ∈ tr.V_col ∧
        ‖tr.H_inv (fullMap sgn ((p_hit, e_vec), w)) - z_att‖ < δ_ball / 2 := by
      cases sgn
      · exact hres.1
      · exact hres.2
    have hfull_eq : fullMap sgn ((p_hit, e_vec), w) = S (torusChordMap w) := rfl
    rw [hfull_eq] at hres_s
    refine ⟨hres_s.1, ?_⟩
    have hray_dist : ‖z_att - rayPt r_hit‖ < δ_ball / 2 := by
      have hsub : z_att - rayPt r_hit = euc2ProdToEuc4 ((1 - r_hit) • θ_p, 0) := by
        ext i; fin_cases i <;> simp [z_att, rayPt, euc2ProdToEuc4] <;> ring
      rw [hsub]
      have hsq : ‖euc2ProdToEuc4 ((1 - r_hit) • θ_p, 0)‖ ^ 2 = (1 - r_hit) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [euc2ProdToEuc4, mkEuc4, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
        have h1 : θ_p 0 ^ 2 + θ_p 1 ^ 2 = 1 := by
          have := EuclideanSpace.norm_sq_eq θ_p; rw [Fin.sum_univ_two, hθp_n] at this
          simpa [Real.norm_eq_abs] using this.symm
        nlinarith only [h1]
      have hne : ‖euc2ProdToEuc4 ((1 - r_hit) • θ_p, 0)‖ = 1 - r_hit := by
        nlinarith only [hsq, hr_lt1, norm_nonneg (euc2ProdToEuc4 ((1 - r_hit) • θ_p, 0))]
      rw [hne]; exact hr_dball
    calc ‖tr.H_inv (S (torusChordMap w)) - rayPt r_hit‖
        = ‖(tr.H_inv (S (torusChordMap w)) - z_att) + (z_att - rayPt r_hit)‖ := by abel_nf
      _ ≤ ‖tr.H_inv (S (torusChordMap w)) - z_att‖ + ‖z_att - rayPt r_hit‖ := norm_add_le _ _
      _ < δ_ball / 2 + δ_ball / 2 := add_lt_add hres_s.2 hray_dist
      _ = δ_ball := add_halves δ_ball
  have hp_mem_F : p_hit ∈ Metric.ball p0 δ_F := Metric.mem_ball.mpr (by linarith only [hp_dist_lim, hδlim_F])
  have herr_ball : ∀ x ∈ Metric.ball (0 : Euc 2) r_H_hit,
      (p_hit, x) ∈ U_slice ∧
      ‖eL0.symm.toContinuousLinearMap.comp (fderiv ℝ (fun y => F_core (p_hit, y)) x) -
        ContinuousLinearMap.id ℝ (Euc 2)‖ < 1 / 2 := fun x hx => by
    have hx_F : x ∈ Metric.ball (0 : Euc 2) r_HF :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hx
    obtain ⟨hU, herr⟩ := hnear_sub (Set.mk_mem_prod (hδF_sub hp_mem_F) (hrHF_sub hx_F))
    refine ⟨hU, ?_⟩
    rw [hD2_eq (p_hit, x) hU]; exact herr
  let ι₁ : Euc 2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
  have hcore_eq_nhds : ∀ x ∈ Metric.ball (0 : Euc 2) r_H_hit,
      F_core (p_hit, x) = euc4SndCLM (tr.H_inv (S (torusChordMap (ι₁ x)))) := fun x hx => by
    have hx0 : |x 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x (0 : Fin 2)).trans_lt
      (mem_ball_zero_iff.mp hx)).trans (hrH_le.trans_lt (by norm_num))
    have hx1 : |x 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x (1 : Fin 2)).trans_lt
      (mem_ball_zero_iff.mp hx)).trans (hrH_le.trans_lt (by norm_num))
    have hιx : ι₁ x = euc2ProdToEuc4 (x, 0) := rfl
    have hS_eq : S (torusChordMap (euc2ProdToEuc4 (x, 0))) = s2bShellCoreSlice isB p_hit x :=
      s2bShellPinched_on_chord_core isB p_hit ε_t0 ε_t1 sgn hx0 hx1
    rw [hιx, hS_eq]
  have hAe_bij : Function.Bijective (euc4SndCLM.comp ((fderiv ℝ (tr.H_inv ∘ S ∘ torusChordMap) 0).comp ι₁)) := by
    have hfd_bij : Function.Bijective (fderiv ℝ (fun y => F_core (p_hit, y)) 0) :=
      s2b_bijective_of_near_bij s2bDiag8_12CLM_bijective
        ((herr_ball 0 (mem_ball_self hrH0)).2.trans (by norm_num))
    have hev : (fun y => F_core (p_hit, y)) =ᶠ[𝓝 (0 : Euc 2)] (euc4SndCLM ∘ (tr.H_inv ∘ S ∘ torusChordMap) ∘ ι₁) := by
      filter_upwards [Metric.ball_mem_nhds (0 : Euc 2) hrH0] with x hx
      exact hcore_eq_nhds x hx
    have hch_d : DifferentiableAt ℝ torusChordMap 0 := s2b_contDiffAt_torusChordMap_zero.differentiableAt (by simp)
    have hch0_dom : torusChordMap 0 ∈ swarmParTorusOpenDom := by
      have hc : torusChordMap 0 = torusThickMap torusBaseE0 torusBaseE0 0 := by
        unfold torusChordMap
        have h0 : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by
          apply Prod.ext <;> (ext i; fin_cases i <;> simp [euc4ToEuc2Prod, mkEuc2])
        rw [h0]; simp only [PiLp.zero_apply]
        have hc0 : chordS1 0 = torusBaseE0 := by ext i; fin_cases i <;> simp [chordS1, torusBaseE0]
        rw [hc0]
      rw [hc]; exact s2b_fullThick_sub_openDom ⟨torusBaseE0, torusBaseE0, 0, norm_torusBaseE0, norm_torusBaseE0, by simp, rfl⟩
    have hS_d : DifferentiableAt ℝ S (torusChordMap 0) :=
      ((contDiffOn_s2bShellPinched isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn).contDiffAt
        (isOpen_swarmParTorusOpenDom.mem_nhds hch0_dom)).differentiableAt (by simp)
    have hHinv_d : DifferentiableAt ℝ tr.H_inv (S (torusChordMap 0)) :=
      (tr.hHinv_cd.contDiffAt (tr.hV_open.mem_nhds (hball_prop 0 (mem_ball_self hrH0)).1)).differentiableAt (by simp)
    have hcomp_d : DifferentiableAt ℝ (tr.H_inv ∘ S ∘ torusChordMap) 0 :=
      hHinv_d.comp 0 (hS_d.comp 0 hch_d)
    have hfd_eq : fderiv ℝ (fun y => F_core (p_hit, y)) 0 =
        euc4SndCLM.comp ((fderiv ℝ (tr.H_inv ∘ S ∘ torusChordMap) 0).comp ι₁) := by
      have h1 : HasFDerivAt (euc4SndCLM ∘ (tr.H_inv ∘ S ∘ torusChordMap) ∘ ι₁)
          (euc4SndCLM.comp ((fderiv ℝ (tr.H_inv ∘ S ∘ torusChordMap) 0).comp ι₁)) 0 := by
        have h0 : ι₁ 0 = 0 := map_zero ι₁
        have hAt : HasFDerivAt (tr.H_inv ∘ S ∘ torusChordMap)
            (fderiv ℝ (tr.H_inv ∘ S ∘ torusChordMap) 0) (ι₁ 0) := by
          rw [h0]; exact hcomp_d.hasFDerivAt
        exact euc4SndCLM.hasFDerivAt.comp 0 (hAt.comp 0 ι₁.hasFDerivAt)
      rw [hev.fderiv_eq, h1.fderiv]
    change Function.Bijective (euc4SndCLM.comp ((fderiv ℝ (tr.H_inv ∘ S ∘ torusChordMap) 0).comp ι₁))
    rw [← hfd_eq]; exact hfd_bij
  have hHe_axis : ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H_hit →
      euc4SndCLM (tr.H_inv (S (torusChordMap (euc2ProdToEuc4 (u, 0))))) ≠ 0 := fun u hu0 hult hzero => by
    let g : Euc 2 → Euc 2 := fun y => eL0.symm (F_core (p_hit, y)) - y
    have hdiff_g : ∀ y ∈ Metric.ball (0 : Euc 2) r_H_hit,
        DifferentiableAt ℝ g y ∧ ‖fderiv ℝ g y‖ ≤ 1 / 2 := fun y hy => by
      obtain ⟨hU, herr⟩ := herr_ball y hy
      have hFy_d : DifferentiableAt ℝ (fun x => F_core (p_hit, x)) y :=
        ((hFcore_cd.contDiffAt (hUslice_open.mem_nhds hU)).differentiableAt (by simp)).comp y
          ((differentiableAt_const p_hit).prodMk differentiableAt_id)
      have hgd : HasFDerivAt g (eL0.symm.toContinuousLinearMap.comp
          (fderiv ℝ (fun x => F_core (p_hit, x)) y) - ContinuousLinearMap.id ℝ (Euc 2)) y :=
        (eL0.symm.toContinuousLinearMap.hasFDerivAt.comp y hFy_d.hasFDerivAt).sub (hasFDerivAt_id y)
      exact ⟨hgd.differentiableAt, by rw [hgd.fderiv]; exact herr.le⟩
    have hmvt := (convex_ball (0 : Euc 2) r_H_hit).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => (hdiff_g y hy).1) (fun y hy => (hdiff_g y hy).2)
      (mem_ball_self hrH0) (mem_ball_zero_iff.mpr hult)
    have hF0 : F_core (p_hit, 0) = 0 := by
      rw [hcore_eq_nhds 0 (mem_ball_self hrH0), map_zero ι₁, hhit_eq, tr.hH_left _ hrhit_W]
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hFu : F_core (p_hit, u) = 0 := by
      rw [hcore_eq_nhds u (mem_ball_zero_iff.mpr hult)]; exact hzero
    have hg0 : g 0 = 0 := by simp [g, hF0]
    have hgu : g u = -u := by simp [g, hFu]
    rw [hgu, hg0, sub_zero, sub_zero, norm_neg] at hmvt
    linarith only [hmvt, hu0]
  have hfar_disj : ∀ r ∈ Set.Icc r_col r_hit,
      tr.H (rayPt r) ∉ S '' (swarmFullThickTorus4D ∩
        {z : Euc4 | (r_H_hit / 2) ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}) := fun r hr =>
    s2b_shellPinched_far_sep isB hparams sgn hc_pinch (min_le_left _ _) (min_le_right _ _)
      (hφ_lt.trans_le hδlim_far) (hs_lt.trans_le hδlim_far) (hεs_lt_lim.trans_le hδlim_far)
      (hrcol_prop r ⟨hr.1, hr.2.trans hr_lt1.le⟩).2.1
      (hrcol_prop r ⟨hr.1, hr.2.trans hr_lt1.le⟩).2.2
  exact ⟨hparams, hhit_eq, hball_prop, hAe_bij, hHe_axis, hfar_disj⟩

end CollarHitTheoremS2B

#print axioms Poincare4DModern.Core.s2b_exists_collar_hit

end Poincare4DModern.Core
