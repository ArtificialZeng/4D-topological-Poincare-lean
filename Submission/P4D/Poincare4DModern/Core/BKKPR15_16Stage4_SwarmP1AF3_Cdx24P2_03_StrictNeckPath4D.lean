import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_02_GuardedParallelSweep4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- A straight radial contraction in the actual chord coordinates stays within
the strict 5/16 neck, all the way to the attaching seam. -/
theorem cdx24P2_strictNeck_path (q : Euc 2)
    (hlo : 1 / 4 ≤ ‖q‖) (hhi : ‖q‖ < 5 / 16) :
    ∃ γ : C(unitInterval, BoundaryS1 × BoundaryS1),
      (γ 0).1.1 = chordS1 (q 0) ∧ (γ 0).2.1 = chordS1 (q 1) ∧
      γ 1 ∈ torusPuncturedBdry ∧
      (∀ s, γ s ∈ torusPunctured2D) ∧
      ∀ (s : unitInterval) (v : ClosedD2),
        torusThickMap (γ s).1.1 (γ s).2.1 v.1 ∈ cdx24Neck516Domain := by
  let u : unitInterval → Euc 2 := fun t =>
    ((1 - (t : ℝ)) + (t : ℝ) * ((1 / 4 : ℝ) / ‖q‖)) • q
  have hq0 : 0 < ‖q‖ := by linarith
  have hu_c : Continuous u :=
    ((continuous_const.sub continuous_subtype_val).add
      (continuous_subtype_val.mul continuous_const)).smul continuous_const
  have hu_n (t : unitInterval) : ‖u t‖ = (1 - (t : ℝ)) * ‖q‖ + (t : ℝ) / 4 := by
    have hnon : 0 ≤ (1 - (t : ℝ)) + (t : ℝ) * ((1 / 4 : ℝ) / ‖q‖) := by
      exact add_nonneg (sub_nonneg.mpr t.2.2) (mul_nonneg t.2.1 (by positivity))
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg hnon]
    field_simp
  have hu_lo (t : unitInterval) : 1 / 4 ≤ ‖u t‖ := by
    rw [hu_n]
    nlinarith [mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr hlo)]
  have hu_hi (t : unitInterval) : ‖u t‖ < 5 / 16 := by
    rw [hu_n]
    have hmul : (1 - (t : ℝ)) * (‖q‖ - 1 / 4) ≤ ‖q‖ - 1 / 4 :=
      mul_le_of_le_one_left (sub_nonneg.mpr hlo) (by linarith [t.2.1])
    linarith
  have hu_abs (t : unitInterval) (i : Fin 2) : |u t i| < 2 :=
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u t) i).trans_lt (hu_hi t)).trans (by norm_num)
  let θ (t : unitInterval) : BoundaryS1 :=
    ⟨chordS1 (u t 0), mem_sphere_zero_iff_norm.mpr (norm_chordS1 (hu_abs t 0).le)⟩
  let φ (t : unitInterval) : BoundaryS1 :=
    ⟨chordS1 (u t 1), mem_sphere_zero_iff_norm.mpr (norm_chordS1 (hu_abs t 1).le)⟩
  have hθ_c : Continuous θ := by
    apply Continuous.subtype_mk
    exact contDiffOn_chordS1.continuousOn.comp_continuous
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hu_c)
      (fun t => abs_lt.mp (hu_abs t 0))
  have hφ_c : Continuous φ := by
    apply Continuous.subtype_mk
    exact contDiffOn_chordS1.continuousOn.comp_continuous
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hu_c)
      (fun t => abs_lt.mp (hu_abs t 1))
  let γ : C(unitInterval, BoundaryS1 × BoundaryS1) := ⟨fun t => (θ t, φ t), hθ_c.prodMk hφ_c⟩
  have hQ (t : unitInterval) :
      ‖(γ t).1.1 - torusBaseE0‖ ^ 2 + ‖(γ t).2.1 - torusBaseE0‖ ^ 2 = ‖u t‖ ^ 2 := by
    change ‖chordS1 (u t 0) - torusBaseE0‖ ^ 2 +
      ‖chordS1 (u t 1) - torusBaseE0‖ ^ 2 = _
    rw [norm_sq_chordS1_sub_e0 (hu_abs t 0).le, norm_sq_chordS1_sub_e0 (hu_abs t 1).le,
      euc2_norm_sq_expand]
  have hu_zero : u 0 = q := by simp [u]
  have hγ_p (t : unitInterval) : γ t ∈ torusPunctured2D := by
    change (1 / 16 : ℝ) ≤ _
    rw [hQ]
    nlinarith [hu_lo t]
  refine ⟨γ, ?_, ?_, ?_, hγ_p, ?_⟩
  · change chordS1 (u 0 0) = _
    rw [hu_zero]
  · change chordS1 (u 0 1) = _
    rw [hu_zero]
  · change ‖(γ 1).1.1 - torusBaseE0‖ ^ 2 + ‖(γ 1).2.1 - torusBaseE0‖ ^ 2 = 1 / 16
    rw [hQ, hu_n]
    norm_num
  · intro t v
    let w := euc2ProdToEuc4 (u t, v.1)
    have hw : euc4ToEuc2Prod w = (u t, v.1) := euc4ToEuc2Prod_euc2ProdToEuc4 _
    have hmap : torusChordMap w = torusThickMap (γ t).1.1 (γ t).2.1 v.1 := by
      unfold torusChordMap
      rw [hw]
      rfl
    have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    have hinv := torusChordInv_torusChordMap (w := w)
      (by rw [hw]; linarith [hu_hi t]) (by rw [hw]; linarith)
    rw [← hmap]
    refine ⟨torusChordMap_mem_modelPuncturedTorus4D (by rw [hw]; exact hu_lo t)
      (by rw [hw]; linarith [hu_hi t]) (by rw [hw]; exact hv), hinv.1, ?_⟩
    rw [hinv.2, hw]
    exact hu_hi t

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- The strict-neck part, unlike the whole current torus, is already protected
from any predeclared extra obstacle. -/
theorem cdx24P2_strictNeck_disj_extra
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {Z_extra : Set M} (hSplit : V0Stage1NeckSplit516 Z_extra S1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (hp : S1.isParTorus l j) :
    Disjoint ((S1.t l).torusMap j '' cdx24Neck516Domain) Z_extra := by
  have h := hSplit l j
  cases hk : S1.kind l j with
  | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hp
  | parallelTorus m sgn α ρ hα hρ0 hρ hA hB =>
    rw [hk] at h
    obtain ⟨Kn, _, hdisj, hc⟩ := h
    refine hdisj.mono ?_ (Set.subset_union_left.trans Set.subset_union_left)
    rintro y ⟨z, hz, he⟩
    rw [← he]
    exact (hc z hz.1).1 hz.2

end
#print axioms cdx24P2_strictNeck_path
#print axioms cdx24P2_strictNeck_disj_extra
end Poincare4DModern.Core
