import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusOblig2B_01_ObstructionAudit
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusStage2Integration4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Obligation 2B — Module 02: Model-Collar Obstruction 5, Positive B-Cap Clearance & Sharpened First Spheres
(`BKKPR15_16Stage4_SwarmTorusOblig2B_02_Stage1ExactClearance`)

Complements Module `01`'s audit of Obstructions 1–4 by formally proving **Obstruction 5** (an exact
4D geometric obstruction in the shifted Clifford model `swarmModelMeridianA`), proving its positive
counterpart for `swarmModelMeridianB`, and sharpening the BKKPR Prop. 16.2 Fig. 16.9 first sphere
factory:

1. **Obstruction 5A (`swarm_oblig2B_modelMeridianA_hits_thickening`, `swarm_oblig2B_capA_modelCollar_hits_ownBody`)**:
   - At the explicit interior point `x = (-(64/65 : ℝ)) • torusBaseE0` (`‖x‖ = 64/65 ∈ (1/2, 1)`),
     `swarmModelMeridianA.core x ∈ swarmModelStage.toThickened.thickening`!
   - Consequently, for ANY `Qv`, `hLift`, `k` whose `Qv.capSmooth k A` matches the lifted
     `swarmModelMeridianA` on `{1/2 ≤ ‖p.1‖}` (as constructed in `SwarmWhitney07`), the open-framing
     own-body clearance hypothesis `hCapOpenBody` of `swarm_torus_v4_canon_of_embedded_caps_uncond`
     is **provably false**!
2. **Obstruction 5B (`swarm_oblig2B_modelMeridianA_parSubCap_hits_parTorus`,
   `swarm_oblig2B_capA_modelCollar_parSubCap_hits_ownParTorus`)**:
   - For EVERY `sgn : Bool`, `0 < α ≤ 1/200`, `0 < ρ ≤ α/8`, there is an explicit interior point
     `u ∈ OpenD2` (`1/2 < ‖u‖ < 1`) where the parallel subcap `(swarmModelMeridianA_smoothCap.swarmParSubCap
     sgn (offset := 8 * α) ρ).disc.core u` lies **literally inside** its own parallel torus
     `swarmParTorusMap sgn α ρ '' modelPuncturedTorus4D`!
   - Hence raw `swarmParSubCap` of a `swarmModelMeridianA`-collared A-cap CANNOT satisfy the
     height-1 open-cap disjointness condition of `SmoothModelGrope4D` (`hParOpenDisjStage1`)
     without an orientation-reversing outward collar re-bend on `basisA`!
3. **Positive B-Cap Collar Theorem (`swarm_oblig2B_modelMeridianB_open_disj_thickening`,
   `swarm_oblig2B_capB_outerHalf_disj_ownBody`)**:
   - Every point `z ∈ swarmModelStage.toThickened.thickening` satisfies
     `(‖euc4FstCLM z‖ - 1) ^ 2 + (‖euc4SndCLM z‖ - 1) ^ 2 ≤ 2 / 64 ^ 2`, while every open point
     `p` (`‖p.1‖ < 1`) of `swarmModelMeridianB` satisfies strict `> 2 / 64 ^ 2`.
   - Hence the outer half-collar `{1/2 ≤ ‖p.1‖ < 1}` of `Qv.capSmooth k B` **unconditionally**
     avoids `(Qv.Q.transverseSurface k).body.thickening` (via `Qv.capB_matches_model_collar`)!
4. **Unconditional Canonical First Spheres & Sharpened First Sphere Factory**:
   - `swarm_oblig2B_canonical_contraction_spheres`: builds canonical first contraction spheres
     `D_canon k` (BKKPR Fig. 16.9) directly from `Qv.capSmooth k B` with ZERO extra assumptions.
   - `swarm_oblig2B_exists_stage1_exactClear_and_firstSpheres`: wires settled
     `exists_swarmTorusStage1_firstSphereFactory` + `swarm_oblig2B_capB_outerHalf_disj_ownBody` to
     reduce the B-cap core clearance requirement strictly to the inner half-disk `{‖u‖ < 1/2}`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section ModelCollarAudit

/-! ### Section 1: Exact Norm Characterization of `swarmModelStage.toThickened.thickening` -/

private lemma oblig2B_torusAntiE0_mem_punctured2D :
    (⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩,
     ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩) ∈ torusPunctured2D := by
  change (1 / 16 : ℝ) ≤ ‖torusAntiE0 - torusBaseE0‖ ^ 2 + ‖torusAntiE0 - torusBaseE0‖ ^ 2
  have hsq : ‖torusAntiE0 - torusBaseE0‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [torusAntiE0, torusBaseE0, Real.norm_eq_abs, sq_abs]
    norm_num
  linarith

private lemma oblig2B_swarmPsiShift_a4CliffordTwist_mem_thickening
    {v : Euc 2} (hv : ‖v‖ ≤ 1) :
    swarmPsiShift (a4CliffordTwist (torusThickMap torusAntiE0 torusAntiE0 v)) ∈
      swarmModelStage.toThickened.thickening := by
  rw [swarmModelStage.thickening_eq]
  right
  refine mem_iUnion.mpr ⟨swarmModelIdx0, torusThickMap torusAntiE0 torusAntiE0 v, ?_, rfl⟩
  let antiS : BoundaryS1 := ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩
  let vD : ClosedD2 := ⟨v, mem_closedBall_zero_iff.mpr hv⟩
  exact ⟨((antiS, antiS), vD), ⟨oblig2B_torusAntiE0_mem_punctured2D, trivial⟩, rfl⟩

/-- Every point `z ∈ swarmModelStage.toThickened.thickening` lies in the 2D radial disk
`(‖euc4FstCLM z‖ - 1)^2 + (‖euc4SndCLM z‖ - 1)^2 ≤ 2 / 64^2` around `(1, 1)`. -/
theorem swarm_oblig2B_modelStage_thickening_norm_sq_le
    {z : Euc4} (hz : z ∈ swarmModelStage.toThickened.thickening) :
    (‖euc4FstCLM z‖ - 1) ^ 2 + (‖euc4SndCLM z‖ - 1) ^ 2 ≤ 2 / 64 ^ 2 := by
  rw [swarmModelStage.thickening_eq] at hz
  have hOfTwist : ∀ {θ φ v : Euc 2}, ‖θ‖ = 1 → ‖φ‖ = 1 → ‖v‖ ≤ 1 →
      let w := swarmPsiShift (a4CliffordTwist (torusThickMap θ φ v))
      (‖euc4FstCLM w‖ - 1) ^ 2 + (‖euc4SndCLM w‖ - 1) ^ 2 ≤ 2 / 64 ^ 2 := by
    intro θ φ v hθ hφ hv w
    have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv)
    have hv1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv)
    have hpn := swarmPsiShift_norms (a4CliffordTwist (torusThickMap θ φ v))
    have htw := a4CliffordTwist_torusThickMap hθ hφ
      (abs_lt.mpr ⟨by linarith [hv0.1], by linarith [hv0.2]⟩)
      (abs_lt.mpr ⟨by linarith [hv1.1], by linarith [hv1.2]⟩)
    have hp1 : 0 < 1 + (v 0 + v 1) / 64 := by linarith [hv0.1, hv1.1]
    have hp2 : 0 < 1 + (v 0 - v 1) / 64 := by linarith [hv0.1, hv1.2]
    have hn1 : ‖euc4FstCLM w‖ = 1 + (v 0 + v 1) / 64 := by
      dsimp only [w]
      rw [hpn.1, htw]
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_neg, Real.norm_of_nonneg hp1.le, hθ, mul_one]
    have hn2 : ‖euc4SndCLM w‖ = 1 + (v 0 - v 1) / 64 := by
      dsimp only [w]
      rw [hpn.2, htw]
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_neg, Real.norm_of_nonneg hp2.le, hφ, mul_one]
    have hvsq : v 0 ^ 2 + v 1 ^ 2 ≤ 1 := by
      have h := EuclideanSpace.norm_sq_eq v
      rw [Fin.sum_univ_two] at h
      simp only [Real.norm_eq_abs, sq_abs] at h
      nlinarith [norm_nonneg v]
    rw [hn1, hn2]
    nlinarith
  rcases hz with ⟨_, ⟨q, hq, rfl⟩, rfl⟩ | hU
  · have hq1_ge : (1 / 16 : ℝ) ≤ ‖(q.1 : Euc 2)‖ := by
      have h0 := hq (0 : Fin 1)
      have hc : punctureCenter 1 (0 : Fin 1) = 0 := by ext i; fin_cases i <;> simp [punctureCenter]
      have hr : punctureRadius 1 = 1 / 16 := by unfold punctureRadius; norm_num
      simpa [hc, hr] using h0
    let invq := EuclideanGeometry.inversion (0 : Euc2) (1 / 8) (q.1 : Euc 2)
    have hinv_norm : ‖invq‖ = (1 / 64 : ℝ) / ‖(q.1 : Euc 2)‖ := by
      dsimp only [invq]
      have h := EuclideanGeometry.dist_inversion_center (0 : Euc2) (q.1 : Euc 2) (1 / 8 : ℝ)
      rw [dist_zero_right, dist_zero_right, show (1 / 8 : ℝ) ^ 2 = 1 / 64 by norm_num] at h
      exact h
    have hinv_le : ‖invq‖ ≤ 1 / 4 := by rw [hinv_norm, div_le_iff₀ (by linarith)]; linarith
    have hi0 : |invq 0| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le invq 0).trans (by linarith)
    have hi1 : |invq 1| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le invq 1).trans (by linarith)
    have hEq : swarmModelStage.baseMap (handleToEuc4 q) =
        swarmPsiShift (a4CliffordTwist (torusThickMap (chordS1 (invq 0)) (chordS1 (invq 1)) q.2.1)) := by
      have hfst : euc4FstCLM (handleToEuc4 q) = (q.1 : Euc 2) := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1, q.2.1))).1 = q.1.1; simp
      have hsnd : euc4SndCLM (handleToEuc4 q) = (q.2 : Euc 2) := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1, q.2.1))).2 = q.2.1; simp
      have h1 : swarmModelStage.baseMap (handleToEuc4 q) =
          swarmPsiShift (a4ModelStage.baseMap (handleToEuc4 q)) := rfl
      have h2 : a4ModelStage.baseMap (handleToEuc4 q) =
          a4CliffordTwist (a4RawBaseMap (handleToEuc4 q)) := rfl
      have h3 : a4RawBaseMap (handleToEuc4 q) = torusChordMap (euc2ProdToEuc4
          (EuclideanGeometry.inversion (0 : Euc2) (1 / 8) (euc4FstCLM (handleToEuc4 q)),
           euc4SndCLM (handleToEuc4 q))) := rfl
      rw [h1, h2, h3, hfst, hsnd]
      change swarmPsiShift (a4CliffordTwist (torusThickMap
        (chordS1 (euc4FstCLM (euc2ProdToEuc4 (invq, q.2.1)) 0))
        (chordS1 (euc4FstCLM (euc2ProdToEuc4 (invq, q.2.1)) 1))
        (euc4SndCLM (euc2ProdToEuc4 (invq, q.2.1))))) = _
      simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hEq]
    exact hOfTwist (norm_chordS1 hi0) (norm_chordS1 hi1) (mem_closedBall_zero_iff.mp q.2.2)
  · rcases mem_iUnion.mp hU with ⟨_, _, ⟨⟨⟨θ, φ⟩, v⟩, ⟨_, _⟩, rfl⟩, rfl⟩
    exact hOfTwist (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
      (mem_closedBall_zero_iff.mp v.2)

/-! ### Section 2: Obstruction 5A — `swarmModelMeridianA` Enters `swarmModelStage.toThickened.thickening` -/

/-- **Obstruction 5A (Model Level — `swarm_oblig2B_modelMeridianA_hits_thickening`)**:
The interior core point `x = (-(64/65 : ℝ)) • torusBaseE0` (`‖x‖ = 64/65 ∈ (1/2, 1)`, strictly in
`OpenD2` AND inside the outer half-collar `{1/2 ≤ ‖u‖}`!) of `swarmModelMeridianA` lies **literally
inside** `swarmModelStage.toThickened.thickening`! -/
theorem swarm_oblig2B_modelMeridianA_hits_thickening :
    ∃ x : ClosedD2, (1 / 2 : ℝ) < ‖(x : Euc 2)‖ ∧ ‖(x : Euc 2)‖ < 1 ∧
      swarmModelMeridianA.core x ∈ swarmModelStage.toThickened.thickening := by
  let x : ClosedD2 := ⟨(-(64 / 65 : ℝ)) • torusBaseE0, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_torusBaseE0, mul_one, Real.norm_eq_abs]
    norm_num⟩
  have hx_norm : ‖(x : Euc 2)‖ = 64 / 65 := by
    change ‖(-(64 / 65 : ℝ)) • torusBaseE0‖ = 64 / 65
    rw [norm_smul, norm_torusBaseE0, mul_one, Real.norm_eq_abs]; norm_num
  refine ⟨x, by linarith, by linarith, ?_⟩
  let v : Euc 2 := WithLp.toLp 2 ![1 / 2, -(1 / 2 : ℝ)]
  have hv : ‖v‖ ≤ 1 := by
    have hsq : ‖v‖ ^ 2 = 1 / 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [v]; norm_num
    nlinarith [norm_nonneg v]
  have hmem := oblig2B_swarmPsiShift_a4CliffordTwist_mem_thickening hv
  have hEq : swarmModelMeridianA.core x =
      swarmPsiShift (a4CliffordTwist (torusThickMap torusAntiE0 torusAntiE0 v)) := by
    rw [swarmModelMeridianA_core_apply]
    have hneg_x : -(x : Euc 2) = (64 / 65 : ℝ) • torusBaseE0 := by
      change -((-(64 / 65 : ℝ)) • torusBaseE0) = _
      rw [neg_smul, neg_neg]
    have hds : swarmDiskShift2D (-(x : Euc 2)) = (64 / 65 : ℝ) • swarmAngleShift2D torusBaseE0 := by
      rw [hneg_x, swarmDiskShift2D_eq_angleShift, swarmAngleShift2D_smul_pos (by norm_num)]
      rw [norm_smul, norm_torusBaseE0, mul_one, Real.norm_eq_abs]; norm_num
    have htw := a4CliffordTwist_torusThickMap (v := v) norm_torusAntiE0 norm_torusAntiE0
      (by simp [v]; norm_num) (by simp [v]; norm_num)
    have hanti_neg : -torusAntiE0 = torusBaseE0 := by
      ext i; fin_cases i <;> simp [torusAntiE0, torusBaseE0]
    have hshift0 : swarmAngleShift2D torusBaseE0 = rotAngle2D (1 / 16) torusBaseE0 := by
      have h := swarmAngleShift2D_rotBase 0
      rw [rotAngle2D_zero] at h
      simpa [swarmShiftAngle_zero] using h
    rw [hds, htw, hanti_neg]
    unfold swarmPsiShift swarmMeridianRadiusA swarmMeridianNormalA
    simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, v, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : (1 + ((1 / 2 : ℝ) + -(1 / 2)) / 64) = 1 := by norm_num
    have h2 : (1 + ((1 / 2 : ℝ) - -(1 / 2)) / 64) = 65 / 64 := by norm_num
    rw [h1, h2, one_smul, smul_smul, show (1 + 1 / 64 : ℝ) * (64 / 65) = 1 by norm_num, one_smul,
      show (1 + 1 / 64 : ℝ) = 65 / 64 by norm_num,
      swarmAngleShift2D_smul_pos (by norm_num : (0 : ℝ) < 65 / 64), hshift0]
  rwa [hEq]

/-- **Obstruction 5A Corollary (Manifold Level — `swarm_oblig2B_capA_modelCollar_hits_ownBody`)**:
Whenever `Qv.capSmooth k A` agrees with the lifted `swarmModelMeridianA` on `{1/2 ≤ ‖p.1‖}`
(as in `SwarmWhitney07.meridianA_tubed`), its open interior (`OpenD2`) **cannot** be disjoint from
`(Qv.Q.transverseSurface k).body.thickening` — directly falsifying the `hCapOpenBody` hypothesis
of `swarm_torus_v4_canon_of_embedded_caps_uncond`! -/
theorem swarm_oblig2B_capA_modelCollar_hits_ownBody
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v4 η P) (hLift : SwarmCliffordModelLiftEq Qv)
    (k : Qv.Q.S.κ)
    (hColA : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (Qv.capSmooth k (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing p =
        (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianA.framing p)) :
    ¬ Disjoint
        ((Qv.capSmooth k (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing ''
          {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        (Qv.Q.transverseSurface k).body.thickening := by
  intro hDisj
  obtain ⟨x, hx_hi, hx_lt, hx_mem⟩ := swarm_oblig2B_modelMeridianA_hits_thickening
  let p : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hp_open : (p.1 : Euc 2) ∈ OpenD2 := mem_ball_zero_iff.mpr hx_lt
  have h1 : (Qv.capSmooth k (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing p ∈
      (Qv.capSmooth k (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing ''
        {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2} := ⟨p, hp_open, rfl⟩
  have h2 : (Qv.capSmooth k (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing p ∈
      (Qv.Q.transverseSurface k).body.thickening := by
    rw [hColA p hx_hi.le, hLift.body_thickening_eq k]
    exact ⟨swarmModelMeridianA.core x, hx_mem, rfl⟩
  exact Set.disjoint_left.mp hDisj h1 h2

/-! ### Section 3: Obstruction 5B — `swarmModelMeridianA.swarmParSubCap` Hits Its Own Parallel Torus -/

/-- **Obstruction 5B (Model Level — `swarm_oblig2B_modelMeridianA_parSubCap_hits_parTorus`)**:
For EVERY `sgn : Bool`, `0 < α ≤ 1/200`, `0 < ρ ≤ α/8`, there exists an explicit interior point
`u ∈ OpenD2` (`1/2 < ‖u‖ < 1`) where the parallel subcap of `swarmModelMeridianA` at offset `8 * α`
and width `ρ` hits its OWN parallel punctured torus `swarmParTorusMap sgn α ρ '' modelPuncturedTorus4D`! -/
theorem swarm_oblig2B_modelMeridianA_parSubCap_hits_parTorus
    (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8) :
    ∃ (u : ClosedD2) (z : Euc4),
      (1 / 2 : ℝ) < ‖(u : Euc 2)‖ ∧ ‖(u : Euc 2)‖ < 1 ∧
      z ∈ modelPuncturedTorus4D ∧
      swarmModelMeridianA.framing
        (⟨swarmPuncDiskDiffeo2D.toEquiv u.1, by
            rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]
            exact mem_closedBall_zero_iff.mp u.2⟩,
         ⟨WithLp.toLp 2 ![(0 : ℝ), 8 * α], by
            rw [mem_closedBall_zero_iff]
            have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), 8 * α] : Euc 2)‖ ^ 2 = (8 * α) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero,
                ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Real.norm_eq_abs, sq_abs]
            nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), 8 * α] : Euc 2)]⟩) =
      swarmParTorusMap sgn α ρ z := by
  have hpi := Real.two_le_pi
  have hsq2_lt : Real.sqrt 2 < 3 / 2 := by
    have : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  -- Evaluate `normalStripMap α ρ` at fixed `y = -1/2` (where `stripDeriv (-1/2) = 1 / √(3/4)`!).
  let y : ℝ := -(1 / 2 : ℝ)
  have hy_abs : |y| ≤ 1 / 2 := by simp [y]
  have hsa_neg : stripAngle y < 0 := by
    rw [← stripAngle_zero]; exact stripAngle_strictMono (by norm_num [y])
  have hsa_abs : |stripAngle y| ≤ Real.sqrt 2 * (1 / 2) := by
    have := abs_stripAngle_le y; simpa [y] using this
  let β : ℝ := α + ρ * stripAngle y
  have hβ_lt_α : β < α := by dsimp only [β]; nlinarith
  have hβ_pos : 0 < β := by
    have h1 := (abs_le.mp hsa_abs).1
    dsimp only [β]; nlinarith
  have hcos_gt : Real.cos α < Real.cos β :=
    Real.strictAntiOn_cos ⟨hβ_pos.le, by linarith⟩ ⟨hα0.le, by linarith⟩ hβ_lt_α
  have hsin_lt : Real.sin β < Real.sin α :=
    Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hβ_lt_α
  have hsin_β_pos : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ_pos (by linarith)
  have hcos_α_gt : (1 / 2 : ℝ) < Real.cos α := by
    have h := Real.one_sub_sq_div_two_le_cos (x := α); nlinarith
  have hsin_α_lt : Real.sin α < 1 / 100 := by
    have h := Real.sin_le hα0.le; linarith
  have hcos_β_pos : 0 < Real.cos β := by linarith
  let t : ℝ := (Real.cos α - Real.sin α + Real.sin β) / Real.cos β
  have ht_pos : 0 < t := div_pos (by linarith) hcos_β_pos
  have ht_lt1 : t < 1 := (div_lt_one hcos_β_pos).mpr (by linarith)
  have h34_pos : (0 : ℝ) < 1 - y ^ 2 := by norm_num [y]
  have hsq34_pos : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr h34_pos
  let v₀ : ℝ := t * Real.sqrt (1 - y ^ 2)
  let vf : Euc 2 := WithLp.toLp 2 ![v₀, y]
  have hvf_norm_lt1 : ‖vf‖ < 1 := by
    have hsq : ‖vf‖ ^ 2 = v₀ ^ 2 + y ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [vf, Real.norm_eq_abs, sq_abs]
    have hv0_sq : v₀ ^ 2 = t ^ 2 * (1 - y ^ 2) := by
      dsimp only [v₀]; rw [mul_pow, Real.sq_sqrt h34_pos.le]
    have ht_sq : t ^ 2 < 1 := by nlinarith
    have hlt : ‖vf‖ ^ 2 < 1 := by
      rw [hsq, hv0_sq]; nlinarith [ht_sq, h34_pos]
    nlinarith [norm_nonneg vf]
  let v_in : Euc 2 := swarmParFlipV1 sgn vf
  have hvin_le1 : ‖v_in‖ ≤ 1 := by rw [norm_swarmParFlipV1]; exact hvf_norm_lt1.le
  have hflip_inv : swarmParFlipV1 sgn v_in = vf := by
    dsimp only [v_in]; cases sgn <;> ext i <;> fin_cases i <;> simp [swarmParFlipV1]
  let vn : Euc 2 := normalStripMap α ρ vf
  have hvn0 : vn 0 = Real.cos α - Real.sin α + Real.sin β := by
    simp only [vn, normalStripMap, vf, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [stripDeriv_eq_arcsin_deriv hy_abs]
    change v₀ * Real.cos β * (Real.sqrt (1 - y ^ 2))⁻¹ = _
    dsimp only [v₀, t]
    field_simp [hsq34_pos.ne', hcos_β_pos.ne']
  have hvn1 : vn 1 = Real.sin β := by
    simp only [vn, normalStripMap, vf, WithLp.ofLp_toLp, Matrix.cons_val_one]; rfl
  have hdiff_eq : vn 0 - vn 1 = Real.cos α - Real.sin α := by rw [hvn0, hvn1]; ring
  have hsum_lt : vn 0 + vn 1 < Real.cos α + Real.sin α := by rw [hvn0, hvn1]; linarith
  have hsum_gt : (0 : ℝ) < vn 0 + vn 1 := by rw [hvn0, hvn1]; linarith
  have hden_pos : 0 < 1 + (Real.cos α + Real.sin α) / 64 := by linarith
  let r_u : ℝ := (1 + (vn 0 + vn 1) / 64) / (1 + (Real.cos α + Real.sin α) / 64)
  have hru_lt1 : r_u < 1 := (div_lt_one hden_pos).mpr (by linarith)
  have hru_gt : (4 / 5 : ℝ) < r_u := by
    rw [lt_div_iff₀ hden_pos]
    have hcos_le : Real.cos α ≤ 1 := Real.cos_le_one α
    linarith
  let u_euc : Euc 2 := swarmPuncDiskDiffeo2D.toEquiv.symm (r_u • torusAntiE0)
  have hu_norm : ‖u_euc‖ = r_u := by
    have h1 := norm_swarmPuncDiskDiffeo2D u_euc
    rw [Equiv.apply_symm_apply, norm_smul, norm_torusAntiE0, mul_one,
      Real.norm_of_nonneg (by linarith)] at h1
    exact h1.symm
  let u : ClosedD2 := ⟨u_euc, mem_closedBall_zero_iff.mpr (hu_norm ▸ hru_lt1.le)⟩
  let antiS : BoundaryS1 := ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩
  let z : Euc4 := torusThickMap torusAntiE0 torusAntiE0 v_in
  have hz_mem : z ∈ modelPuncturedTorus4D :=
    ⟨((antiS, antiS), ⟨v_in, mem_closedBall_zero_iff.mpr hvin_le1⟩),
      ⟨oblig2B_torusAntiE0_mem_punctured2D, trivial⟩, rfl⟩
  refine ⟨u, z, by change (1 / 2 : ℝ) < ‖u_euc‖; linarith,
    by change ‖u_euc‖ < 1; linarith, hz_mem, ?_⟩
  have hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
  have hρ32 : ρ ≤ 1 / 32 := by linarith
  -- Evaluate RHS (`swarmParTorusMap sgn α ρ z`):
  have hRHS : swarmParTorusMap sgn α ρ z =
      euc2ProdToEuc4
        ((1 + (vn 0 + vn 1) / 64) • rotAngle2D (1 / 16) torusBaseE0,
         (1 + (vn 0 - vn 1) / 64) • rotAngle2D (1 / 16) torusBaseE0) := by
    dsimp only [z]
    unfold swarmParTorusMap
    rw [swarmParStrip4D_on_thick sgn α ρ norm_torusAntiE0 norm_torusAntiE0 hvin_le1, hflip_inv]
    have hpunc_anti : swarmPuncDiskDiffeo2D.toEquiv torusAntiE0 = torusAntiE0 := by
      have h := swarmPuncDiskDiffeo2D_eq_id_near_anti (t := 0) (by norm_num)
      rwa [rotAngle2D_zero] at h
    have hpinch_anti : ∀ lam : ℝ, swarmNarrowPinchMap lam torusAntiE0 = torusAntiE0 := fun lam => by
      have h := swarmNarrowPinchMap_rotAntiE0 lam (t := 0) (by norm_num)
      simpa [rotAngle2D_zero] using h
    rw [hpunc_anti, hpinch_anti, hpinch_anti]
    have hvn_le : ‖vn‖ ≤ 1 := normalStripMap_maps_closedD2 hα16 hρ0 hρ32 hvf_norm_lt1.le
    have hvn0_le := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vn 0).trans hvn_le)
    have hvn1_le := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vn 1).trans hvn_le)
    rw [a4CliffordTwist_torusThickMap norm_torusAntiE0 norm_torusAntiE0
      (abs_lt.mpr ⟨by linarith [hvn0_le.1], by linarith [hvn0_le.2]⟩)
      (abs_lt.mpr ⟨by linarith [hvn1_le.1], by linarith [hvn1_le.2]⟩)]
    have hanti_neg : -torusAntiE0 = torusBaseE0 := by
      ext i; fin_cases i <;> simp [torusAntiE0, torusBaseE0]
    have hshift0 : swarmAngleShift2D torusBaseE0 = rotAngle2D (1 / 16) torusBaseE0 := by
      have h := swarmAngleShift2D_rotBase 0; rw [rotAngle2D_zero] at h
      simpa [swarmShiftAngle_zero] using h
    rw [hanti_neg]
    unfold swarmPsiShift
    simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [swarmAngleShift2D_smul_pos (by linarith), swarmAngleShift2D_smul_pos (by linarith), hshift0]
  -- Evaluate LHS (`swarmModelMeridianA.framing`):
  rw [hRHS]
  change swarmMeridianAExt (handleToEuc4 _) = _
  unfold swarmMeridianAExt
  simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, u, u_euc, Equiv.apply_symm_apply,
    WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, zero_div, swarmShiftAngle_zero]
  have h8 : 8 * α / 8 = α := by ring
  have hanti_neg : -(r_u • torusAntiE0) = r_u • torusBaseE0 := by
    rw [← smul_neg]; congr 1; ext i; fin_cases i <;> simp [torusAntiE0, torusBaseE0]
  have hds : swarmDiskShift2D (r_u • torusBaseE0) = r_u • rotAngle2D (1 / 16) torusBaseE0 := by
    have hshift0 : swarmAngleShift2D torusBaseE0 = rotAngle2D (1 / 16) torusBaseE0 := by
      have h := swarmAngleShift2D_rotBase 0; rw [rotAngle2D_zero] at h
      simpa [swarmShiftAngle_zero] using h
    rw [swarmDiskShift2D_eq_angleShift, swarmAngleShift2D_smul_pos (by linarith), hshift0]
    rw [norm_smul, norm_torusBaseE0, mul_one, Real.norm_of_nonneg (by linarith)]; nlinarith
  rw [h8, hanti_neg, hds, smul_smul, hdiff_eq]
  have hmul : (1 + (Real.cos α + Real.sin α) / 64) * r_u = 1 + (vn 0 + vn 1) / 64 :=
    mul_div_cancel₀ _ hden_pos.ne'
  rw [hmul]

/-- **Obstruction 5B Corollary (Manifold Level — `swarm_oblig2B_capA_modelCollar_parSubCap_hits_ownParTorus`)**:
For ANY `Qv`, `hLift`, `l`, `sgn`, `0 < α ≤ 1/200`, `0 < ρ ≤ α/8`, whenever `Qv.capSmooth l A`
matches lifted `swarmModelMeridianA` on `{1/2 ≤ ‖p.1‖}`, its parallel subcap `(Qv.capSmooth l A).swarmParSubCap`
**cannot** have its open disc disjoint from its own lifted parallel torus
`(swarmLiftParTorus Qv hLift l sgn _ _ _).torusMap '' modelPuncturedTorus4D`! -/
theorem swarm_oblig2B_capA_modelCollar_parSubCap_hits_ownParTorus
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v4 η P) (hLift : SwarmCliffordModelLiftEq Qv)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8)
    (hColA : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (Qv.capSmooth l (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).disc.framing p =
        (Qv.Q.cornerChart l).chart.scaledEmbed (swarmModelMeridianA.framing p)) :
    let hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
    let hρ32 : ρ ≤ 1 / 32 := by linarith
    let hA8 : |8 * α| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hα0]; linarith
    let CA := (Qv.capSmooth l (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
      sgn hA8 hρ0 hρ32
    ¬ Disjoint
        (CA.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        ((swarmLiftParTorus Qv hLift l sgn hα16 hρ0 hρ32).torusMap '' modelPuncturedTorus4D) := by
  intro hα16 hρ32 hA8 CA hDisj
  obtain ⟨u, z, hu_hi, hu_lt, hz_mem, hEq⟩ :=
    swarm_oblig2B_modelMeridianA_parSubCap_hits_parTorus sgn hα0 hα hρ0 hρ
  let p : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hp_open : (p.1 : Euc 2) ∈ OpenD2 := mem_ball_zero_iff.mpr hu_lt
  have h1 : CA.disc.framing p ∈ CA.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2} :=
    ⟨p, hp_open, rfl⟩
  let q_m : StandardHandle :=
    (⟨swarmPuncDiskDiffeo2D.toEquiv u.1, by
        rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]
        exact mem_closedBall_zero_iff.mp u.2⟩,
     ⟨WithLp.toLp 2 ![(0 : ℝ), 8 * α], by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), 8 * α] : Euc 2)‖ ^ 2 = (8 * α) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero,
            ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), 8 * α] : Euc 2)]⟩)
  have hqm_half : (1 / 2 : ℝ) ≤ ‖(q_m.1 : Euc 2)‖ := by
    change (1 / 2 : ℝ) ≤ ‖swarmPuncDiskDiffeo2D.toEquiv u.1‖
    rw [norm_swarmPuncDiskDiffeo2D]; exact hu_hi.le
  have hCA_eq : CA.disc.framing p = (Qv.Q.cornerChart l).chart.scaledEmbed (swarmModelMeridianA.framing q_m) := by
    have hsub : CA.disc.framing p =
        (Qv.capSmooth l (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).disc.framing q_m := by
      change (Qv.capSmooth l (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).disc.framing _ =
        (Qv.capSmooth l (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).disc.framing q_m
      congr 1; dsimp only; refine Prod.ext (Subtype.ext rfl) (Subtype.ext ?_); ext i; fin_cases i <;> simp [p, q_m]
    rw [hsub, hColA q_m hqm_half]
  have h2 : CA.disc.framing p ∈
      (swarmLiftParTorus Qv hLift l sgn hα16 hρ0 hρ32).torusMap '' modelPuncturedTorus4D := by
    rw [hCA_eq, hEq]
    exact ⟨z, hz_mem, rfl⟩
  exact Set.disjoint_left.mp hDisj h1 h2

/-! ### Section 4: Positive B-Cap Collar Theorem (`swarmModelMeridianB` Unconditionally Clears `thickening`) -/

/-- **Positive B-Cap Collar Theorem (`swarm_oblig2B_modelMeridianB_open_disj_thickening`)**:
In sharp contrast to `swarmModelMeridianA`, the ENTIRE open framing (`‖p.1‖ < 1`) of
`swarmModelMeridianB` is **100% unconditionally disjoint** from `swarmModelStage.toThickened.thickening`! -/
theorem swarm_oblig2B_modelMeridianB_open_disj_thickening :
    Disjoint
      (swarmModelMeridianB.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      swarmModelStage.toThickened.thickening := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ hz
  have hle := swarm_oblig2B_modelStage_thickening_norm_sq_le hz
  have hu_lt1 : ‖(p.1 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hp
  have hw1 : |(p.2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans
      (mem_closedBall_zero_iff.mp p.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  set β : ℝ := (p.2 : Euc 2) 1 / 8
  have hcos_gt : (3 / 4 : ℝ) < Real.cos β := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := β)
    have h2 : β ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg β]
    linarith
  have hsin_abs : |Real.sin β| ≤ 1 / 8 := Real.abs_sin_le_abs.trans hw1
  have hcs_add : (1 / 2 : ℝ) < Real.cos β + Real.sin β := by linarith [(abs_le.mp hsin_abs).1]
  have hcs_sub : (1 / 2 : ℝ) < Real.cos β - Real.sin β := by linarith [(abs_le.mp hsin_abs).2]
  have hrad1_pos : 0 < 1 - (Real.cos β + Real.sin β) / 64 := by
    have hc := (abs_le.mp (Real.abs_cos_le_one β)).2
    have hs := (abs_le.mp (Real.abs_sin_le_one β)).2
    linarith
  have hrad2_pos : 0 < 1 - (Real.cos β - Real.sin β) / 64 := by
    have hc := (abs_le.mp (Real.abs_cos_le_one β)).2
    have hs := (abs_le.mp (Real.abs_sin_le_one β)).1
    linarith
  have hfst : ‖euc4FstCLM (swarmModelMeridianB.framing p)‖ = 1 - (Real.cos β + Real.sin β) / 64 := by
    change ‖euc4FstCLM (swarmMeridianBExt (handleToEuc4 p))‖ = _
    unfold swarmMeridianBExt
    simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [norm_smul, norm_rotAngle2D, norm_torusBaseE0, mul_one, Real.norm_of_nonneg hrad1_pos.le]
  have hsnd : ‖euc4SndCLM (swarmModelMeridianB.framing p)‖ =
      (1 - (Real.cos β - Real.sin β) / 64) * ‖(p.1 : Euc 2)‖ := by
    change ‖euc4SndCLM (swarmMeridianBExt (handleToEuc4 p))‖ = _
    unfold swarmMeridianBExt
    simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [norm_smul, norm_swarmDiskShift2D, norm_neg, Real.norm_of_nonneg hrad2_pos.le]
  have hsnd_lt : ‖euc4SndCLM (swarmModelMeridianB.framing p)‖ < 1 - (Real.cos β - Real.sin β) / 64 := by
    rw [hsnd]; nlinarith
  have hcs2 : (Real.cos β + Real.sin β) ^ 2 + (Real.cos β - Real.sin β) ^ 2 = 2 := by
    have := Real.cos_sq_add_sin_sq β; nlinarith
  have hgt : 2 / 64 ^ 2 < (‖euc4FstCLM (swarmModelMeridianB.framing p)‖ - 1) ^ 2 +
      (‖euc4SndCLM (swarmModelMeridianB.framing p)‖ - 1) ^ 2 := by
    rw [hfst]
    have h1 : (1 - (Real.cos β + Real.sin β) / 64 - 1) ^ 2 = (Real.cos β + Real.sin β) ^ 2 / 64 ^ 2 := by ring
    have h2 : ((Real.cos β - Real.sin β) / 64) ^ 2 <
        (‖euc4SndCLM (swarmModelMeridianB.framing p)‖ - 1) ^ 2 := by nlinarith
    rw [h1]
    nlinarith
  linarith

/-- **Unconditional Outer-Half B-Cap Clearance (`swarm_oblig2B_capB_outerHalf_disj_ownBody`)**:
For EVERY `Qv`, `hLift`, `k` (with ZERO extra assumptions!), the entire outer half-collar
`{1/2 ≤ ‖p.1‖ < 1}` of `Qv.capSmooth k B` avoids `(Qv.Q.transverseSurface k).body.thickening`! -/
theorem swarm_oblig2B_capB_outerHalf_disj_ownBody
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v4 η P) (hLift : SwarmCliffordModelLiftEq Qv)
    (k : Qv.Q.S.κ) :
    Disjoint
      ((Qv.capSmooth k (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing ''
        {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.1 : Euc 2) ∈ OpenD2})
      (Qv.Q.transverseSurface k).body.thickening := by
  let jB : PreparedCapIndex (Qv.Q.transverseSurface k) :=
    Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)
  have hInj4 := (Qv.Q.cornerChart k).chart.scaledEmbed_injOn (Qv.Q.cornerChart k).scale_four.le
  rw [Set.disjoint_left]
  rintro _ ⟨p, ⟨hp_half, hp_open⟩, rfl⟩ hy
  rw [Qv.capSmooth_eq k jB, Qv.capB_matches_model_collar k p hp_half,
    hLift.body_thickening_eq k] at hy
  rcases hy with ⟨z, hz, hEq⟩
  have hm1 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (swarmModelStage_thickening_subset_ball2 hz))
  have hm2 : swarmModelMeridianB.framing p ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩))
  have hzeq := hInj4 hm1 hm2 hEq
  exact Set.disjoint_left.mp swarm_oblig2B_modelMeridianB_open_disj_thickening
    ⟨p, hp_open, rfl⟩ (hzeq ▸ hz)

/-- Own-body open-core clearance of `Qv.capSmooth k B` reduces strictly to the inner half-disk
`{‖x‖ < 1/2}`! -/
theorem swarm_oblig2B_capB_openCore_disj_ownBody_of_innerHalf
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v4 η P) (hLift : SwarmCliffordModelLiftEq Qv)
    (k : Qv.Q.S.κ)
    (hInner : Disjoint
      ((Qv.capSmooth k (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.core ''
        {x : ClosedD2 | ‖(x : Euc 2)‖ < 1 / 2})
      (Qv.Q.transverseSurface k).body.thickening) :
    Disjoint
      ((Qv.capSmooth k (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.core ''
        {x : ClosedD2 | ‖(x : Euc 2)‖ < 1})
      (Qv.Q.transverseSurface k).body.thickening := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ hy
  by_cases hhalf : (1 / 2 : ℝ) ≤ ‖(x : Euc 2)‖
  · exact Set.disjoint_left.mp (swarm_oblig2B_capB_outerHalf_disj_ownBody Qv hLift k)
      ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hhalf, mem_ball_zero_iff.mpr hx⟩, rfl⟩ hy
  · push Not at hhalf
    exact Set.disjoint_left.mp hInner ⟨x, hhalf, rfl⟩ hy

/-! ### Section 5: Unconditional Canonical First Spheres & Sharpened First Sphere Factory -/

/-- **Unconditional Canonical First Contraction Spheres (`swarm_oblig2B_canonical_contraction_spheres`)**:
For EVERY `Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P` and `hLift` (with ZERO
embeddedness, Stage-1, or `hCapOpenBody` assumptions!), builds exact contraction spheres `D_canon k`
(BKKPR Prop. 16.2 Fig. 16.9) directly from `Qv.capSmooth k B` with exact 2D core
`swarmRound2ExactSphereCore Qv k (Qv.capSmooth k B)`. -/
theorem swarm_oblig2B_canonical_contraction_spheres
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq Qv) :
    ∃ D_canon : ∀ k : Qv.Q.S.κ, SwarmGuideContractionSphere Qv k (swarmGuideDualCoreRadius η_fill),
      (∀ k, Set.range (D_canon k).sphere.core =
        swarmRound2ExactSphereCore Qv k
          (Qv.capSmooth k (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)))) ∧
      IsClosed (⋃ k : Qv.Q.S.κ, Set.range (D_canon k).sphere.core) ∧
      (∀ (l : Qv.Q.S.κ) (x : ClosedD2),
        (Qv.Q.S.whitney l).core x ≠ Qv.Q.q l →
        (Qv.Q.S.whitney l).core x ∉ ⋃ k : Qv.Q.S.κ, Set.range (D_canon k).sphere.core) := by
  classical
  let jB (k : Qv.Q.S.κ) : PreparedCapIndex (Qv.Q.transverseSurface k) :=
    Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)
  let M_B (k : Qv.Q.S.κ) := Qv.capSmooth k (jB k)
  have hRad : ∀ t, stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      chainControlRadius (swarmGuideDualCoreRadius η_fill) 3 (by omega) t := fun t =>
    (stage4PieceRadius_le_fill (stage4TwoRoundEta_v4 η_fill) t).trans
      ((swarmTorusTwoRoundChainBudget η_fill t).trans (by
        unfold swarmGuideDualCoreRadius swarmGuidePieceRadius; exact le_rfl))
  have hEx (k : Qv.Q.S.κ) :
      ∃ D : SwarmGuideContractionSphere Qv k (swarmGuideDualCoreRadius η_fill),
        Set.range D.sphere.core = swarmRound2ExactSphereCore Qv k (M_B k) := by
    have hVal := swarm_round2Prod_canonical_capB_valid Qv k
    have hsub_car : Set.range (M_B k).disc.framing ⊆ (Qv.Q.transverseSurface k).carrier := by
      rintro _ ⟨p, rfl⟩
      dsimp only [M_B]; rw [Qv.capSmooth_eq k (jB k)]
      right; exact Set.mem_iUnion.mpr ⟨(0 : Fin 1).cast (Qv.Q.genus_one k).symm, ⟨p, rfl⟩⟩
    have hShSub (s : Bool) :
        (Set.range fun u : ClosedD2 => (M_B k).disc.framing (u, swarmContractionOffset s)) ⊆
          Set.range (M_B k).disc.framing := by
      rintro _ ⟨u, rfl⟩; exact ⟨(u, swarmContractionOffset s), rfl⟩
    have hShCol : ∀ (s : Bool) (l : Qv.Q.S.κ),
        Disjoint (Set.range fun u : ClosedD2 => (M_B k).disc.framing (u, swarmContractionOffset s))
          (Set.range (Qv.Q.S.outerCollar l).collarMap) := fun s l =>
      (Qv.Q.transverse_full_collar_clear k l).mono_left ((hShSub s).trans hsub_car)
    have hShWhit : ∀ (s : Bool) (l : Qv.Q.S.κ),
        Disjoint (Set.range fun u : ClosedD2 => (M_B k).disc.framing (u, swarmContractionOffset s))
          (Set.range (Qv.Q.S.whitney l).core) := fun s l => by
      have hmem : (Set.range fun u : ClosedD2 => (M_B k).disc.framing (u, swarmContractionOffset s)) ⊆
          Set.range (preparedCapFraming (Qv.Q.transverseSurface k) (jB k)) := by
        refine (hShSub s).trans ?_
        dsimp only [M_B]; rw [Qv.capSmooth_eq k (jB k)]
      exact (Qv.Q.final_cap_whitney_clear k (jB k)).mono hmem
        (fun _ hy => Set.mem_iUnion.mpr ⟨l, hy⟩)
    obtain ⟨D, -, -, hD_eq⟩ := exists_swarmRound2_exact_contraction_of_capB Qv hLift k (M_B k)
      hVal.1 hShCol hShWhit hVal.2.1 hRad
    exact ⟨D, hD_eq⟩
  choose D_canon hD_eq using hEx
  have hSub_dual (k : Qv.Q.S.κ) :
      Set.range (D_canon k).sphere.core ⊆
        Qv.swarmClosedTorusCarrier k ∪ Set.range (M_B k).disc.framing := by
    rw [hD_eq k]
    refine union_subset (union_subset ?_ ?_) ?_
    · rintro _ ⟨u, hu, rfl⟩
      rcases swarmBlendNeckShifted_core_mem_body_or_puncture (1 / 16) hu with hB | ⟨p, hp⟩
      · left; left; rw [hLift.body_thickening_eq k]; exact ⟨_, hB, rfl⟩
      · left; right; exact ⟨p, by rw [hLift.puncture_framing_eq k p, hp]⟩
    · rintro _ ⟨u, rfl⟩; exact Or.inr ⟨(u, swarmContractionOffset true), rfl⟩
    · rintro _ ⟨u, rfl⟩; exact Or.inr ⟨(u, swarmContractionOffset false), rfl⟩
  have hLF : LocallyFinite (fun k : Qv.Q.S.κ => Set.range (D_canon k).sphere.core) :=
    (swarm_twoRound_dualUnion_lf_and_closed Qv hLift M_B
      (fun k => (swarm_round2Prod_canonical_capB_valid Qv k).2.1)).1.subset hSub_dual
  have hClosed : IsClosed (⋃ k : Qv.Q.S.κ, Set.range (D_canon k).sphere.core) := by
    have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
    exact hLF.isClosed_iUnion fun k => (isCompact_range (D_canon k).sphere.core.continuous).isClosed
  refine ⟨D_canon, hD_eq, hClosed, fun l x hne hmem => ?_⟩
  rcases mem_iUnion.mp hmem with ⟨k, u, hu⟩
  obtain ⟨hlk, hxq, _⟩ := (D_canon k).unique_whitney_hit l x u hu.symm
  subst hlk
  exact hne hxq

/-- **Sharpened BKKPR Prop. 16.2 Fig. 16.9 First Sphere Factory (`swarm_oblig2B_exists_stage1_exactClear_and_firstSpheres`)**:
Strictly sharpens `exists_swarmTorusStage1_firstSphereFactory` by discharging `{1/2 ≤ ‖x‖ < 1}`
automatically via `swarm_oblig2B_capB_openCore_disj_ownBody_of_innerHalf`, requiring ONLY inner-half
(`‖x‖ < 1/2`) B-cap core clearance from `(Qv.Q.transverseSurface k).body.thickening`! -/
theorem swarm_oblig2B_exists_stage1_exactClear_and_firstSpheres
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq Qv)
    (ε : SwarmV4CapLabel Qv → ℝ) (hε : ∀ i, 0 < ε i)
    (hCapB_innerCore : ∀ k : Qv.Q.S.κ,
      Disjoint
        ((Qv.capSmooth k (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.core ''
          {x : ClosedD2 | ‖(x : Euc 2)‖ < 1 / 2})
        (Qv.Q.transverseSurface k).body.thickening) :
    ∃ (S1 : SwarmTorusStage1NeckHandoff Qv hLift)
      (S : ∀ k : Qv.Q.S.κ, SwarmGuideContractionSphere Qv k (swarmGuideDualCoreRadius η_fill)),
      (∀ x : SwarmStage1ParPunctureIdx S1,
        let l := S1.parTorusLabel x.1 x.2.1 x.2.2
        let α := S1.parTorusAlpha x.1 x.2.1 x.2.2
        let ρ := S1.parTorusRho x.1 x.2.1 x.2.2
        0 < α ∧ α ≤ 1 / 200 ∧ ρ ≤ α / 8 ∧
        |8 * α| < ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩ ∧
        |-(8 * α)| < ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) ∧
      (∀ k l j, Disjoint (Set.range (S k).sphere.core) ((S1.t l).torusMap j '' modelPuncturedTorus4D)) ∧
      (∀ k l, l ≠ k → Disjoint (Set.range (S k).sphere.core) (S1.T l).stage.toThickened.thickening) :=
  exists_swarmTorusStage1_firstSphereFactory Qv hLift ε hε fun k =>
    swarm_oblig2B_capB_openCore_disj_ownBody_of_innerHalf Qv hLift k (hCapB_innerCore k)

end ModelCollarAudit

#print axioms swarm_oblig2B_modelStage_thickening_norm_sq_le
#print axioms swarm_oblig2B_modelMeridianA_hits_thickening
#print axioms swarm_oblig2B_capA_modelCollar_hits_ownBody
#print axioms swarm_oblig2B_modelMeridianA_parSubCap_hits_parTorus
#print axioms swarm_oblig2B_capA_modelCollar_parSubCap_hits_ownParTorus
#print axioms swarm_oblig2B_modelMeridianB_open_disj_thickening
#print axioms swarm_oblig2B_capB_outerHalf_disj_ownBody
#print axioms swarm_oblig2B_capB_openCore_disj_ownBody_of_innerHalf
#print axioms swarm_oblig2B_canonical_contraction_spheres
#print axioms swarm_oblig2B_exists_stage1_exactClear_and_firstSpheres

end Poincare4DModern.Core
