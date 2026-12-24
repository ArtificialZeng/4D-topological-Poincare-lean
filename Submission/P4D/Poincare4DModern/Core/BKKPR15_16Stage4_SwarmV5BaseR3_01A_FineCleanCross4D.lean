import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney14_FastAccept_00B2_FineStage3Bundle4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #66 — Frontier #2 Consolidated Base Upgrade (Module 01A): Double-Fine Clean Cross Family

Unconditionally constructs a `SwarmW04H2CleanCrossFamily A` whose lens images satisfy the
double-3-hop control radius
`chainControlRadius (chainControlRadius (stage4PieceRadius_A3 η_fill) 3) 3`
WITHOUT rebuilding `A` at a finer input radius:
1. Splices the `p1aFineStage3Radius`-small CrossGeneric Whitney discs of `SwarmW14FineStage3Bundle`
   back into the original `p1aPreparedDiscWhitneyRadius`-small `SwarmW04GWholeFamily` lens maps
   via `swarmW04H2_splice_disc_into_lens`.
2. Proves the exact 2D surjectivity `parabLensInt2D \ swarmW04GCoreParam r_e '' OpenD2 ⊆
   (close2Psi2 r_e ∘ close2RadU) '' {u | 1/2 ≤ ‖u‖ < 1}`, identifying every outer lens point
   with a point of `outerCollarClosedHalf`, so all four cases of `hNo_outer_coinc` reduce to
   1-line contradictions with `central_core_clear`, `isEmbedding.injective`, `foreign_core_clear`,
   and `outerCollar_pw`.

All results depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section FineRadiusHelpers

/-- `p1aFineStage3Radius δ` sits below `chainControlRadius (doubleFine δ) 2`, leaving enough room
for a 2-set overlapping union (`F.W k ∪ Wd k`) to stay inside `doubleFine δ`. -/
lemma swarmV5BaseR3_fineStage3_le_chain2_doubleFine (δ : ControlRadius) (t : HalfLine) :
    p1aFineStage3Radius δ t ≤
      chainControlRadius
        (chainControlRadius (chainControlRadius δ 3 (by omega)) 3 (by omega)) 2 (by omega) t := by
  have hrebased : ∀ s, p1aRebasedOuterRadius δ s ≤
      chainControlRadius (chainControlRadius δ 3 (by omega)) 3 (by omega) s := fun s =>
    (chainControlRadius_le_self _ (by omega) s).trans
      (chainControlRadius_antitone (chainControlRadius δ 3 (by omega)) (by omega) (by omega) s)
  have hinner : ∀ s,
      chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius δ)) 3 (by omega) s ≤
        chainControlRadius (chainControlRadius δ 3 (by omega)) 3 (by omega) s := fun s =>
    (chainControlRadius_le_self _ (by omega) s).trans
      ((gropeHeightRaisingRadius_le_self _ s).trans (hrebased s))
  exact (chainControlRadius_mono_radius hinner (by omega) t).trans
    (chainControlRadius_antitone _ (by omega) (by omega) t)

/-- `p1aFineStage3Radius δ ≤ chainControlRadius (chainControlRadius δ 3) 3`. -/
lemma swarmV5BaseR3_fineStage3_le_doubleFine (δ : ControlRadius) (t : HalfLine) :
    p1aFineStage3Radius δ t ≤
      chainControlRadius (chainControlRadius δ 3 (by omega)) 3 (by omega) t :=
  (swarmV5BaseR3_fineStage3_le_chain2_doubleFine δ t).trans
    (chainControlRadius_le_self _ (by omega) t)

/-- `p1aFineStage3Radius δ ≤ chainControlRadius δ 3`. -/
lemma swarmV5BaseR3_fineStage3_le_chain3 (δ : ControlRadius) (t : HalfLine) :
    p1aFineStage3Radius δ t ≤ chainControlRadius δ 3 (by omega) t :=
  (swarmV5BaseR3_fineStage3_le_doubleFine δ t).trans
    (chainControlRadius_le_self _ (by omega) t)

/-- Two overlapping `chainControlRadius ε 2`-small sets have `ε`-small union. -/
lemma swarmV5BaseR3_hasControlDiameter_union_two {M : Type*} [MetricSpace M] {r : M → HalfLine}
    {ε : ControlRadius} {A B : Set M}
    (hA : HasControlDiameter r (chainControlRadius ε 2 (by omega)) A)
    (hB : HasControlDiameter r (chainControlRadius ε 2 (by omega)) B)
    (hmeet : (A ∩ B).Nonempty) :
    HasControlDiameter r ε (A ∪ B) := by
  obtain ⟨m, hmA, hmB⟩ := hmeet
  refine hasControlDiameter_of_chain (by omega : 1 ≤ 2) fun x hx y hy => ?_
  refine ⟨![x, m, y], rfl, rfl, fun i => ?_⟩
  fin_cases i
  · rcases hx with hxA | hxB
    · exact hA x hxA m hmA
    · exact hB x hxB m hmB
  · rcases hy with hyA | hyB
    · exact hA m hmA y hyA
    · exact hB m hmB y hyB

end FineRadiusHelpers

section OuterLensCover

/-- The unit sphere `‖u‖ = 1` maps strictly outside `parabLensInt2D` under
`u ↦ close2Psi2 r_e (close2RadU u)`. -/
private lemma swarmV5BaseR3_psi2RadU_sphere_not_intLens {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    {u : Euc 2} (hu : ‖u‖ = 1) :
    close2Psi2 r_e (close2RadU u) ∉ parabLensInt2D := by
  intro hp
  obtain ⟨hα, hα_le, hα₂, _, hδ0, hδ1, hε0, hε1, _⟩ := close2Params_pos hr hr4
  have hw_eq : close2RadU u = (10 : ℝ) • u := close2RadU_eq_ten hu.ge
  set w : Euc 2 := close2RadU u
  have hw_norm : ‖w‖ = 10 := by
    rw [show w = (10 : ℝ) • u from hw_eq, norm_smul, Real.norm_of_nonneg (by norm_num), hu, mul_one]
  have hw_sq : w 0 ^ 2 + w 1 ^ 2 = 100 := by
    have h := EuclideanSpace.norm_sq_eq w
    rw [hw_norm, Fin.sum_univ_two] at h
    have h' : w 0 ^ 2 + w 1 ^ 2 = (10 : ℝ) ^ 2 := by simpa [Real.norm_eq_abs, sq_abs] using h.symm
    linarith
  set z_pre : Euc 2 := close2Psi2Pre (close2Alpha r_e) w
  set z_out : Euc 2 := close2OuterCompress (close2Alpha2 r_e) z_pre
  have hz_out_int : z_out ∈ parabLensInt2D := by
    rcases lt_or_ge (close2TStar (close2Delta0 r_e) z_out) 1 with hlt | hge
    · exact close2TStar_lt_one_imp_intLens hδ0 hδ1 hlt
    · have heq : close2Psi2 r_e w = z_out :=
        close2InnerPush_eq_self_of_ge_one hδ0 hδ1 (by unfold close2T1; norm_num)
          (by unfold close2T1 close2T2; norm_num) (by unfold close2T2; norm_num) hε0 hε1 hge
      rwa [← heq]
  have hzpre0_abs : |z_pre 0| < 1 := hz_out_int.1
  have hphi_lt : |close2Phi1 (close2Alpha r_e) (w 0)| < 1 := hzpre0_abs
  have hw0_abs : |w 0| < Real.sqrt (1 / 2) := by
    by_contra hge; push Not at hge
    have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hrt : Real.sqrt 2 * Real.sqrt (1 / 2) = 1 := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hsq_half : 2 * Real.sqrt (1 / 2) ^ 2 ≤ 1 + close2Alpha r_e := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith
    have hphi_pos : close2Phi1 (close2Alpha r_e) (Real.sqrt (1 / 2)) = 1 := by
      rw [close2Phi1_eq_linear hsq_half, hrt]
    have hphi_neg : close2Phi1 (close2Alpha r_e) (-Real.sqrt (1 / 2)) = -1 := by
      have hsq_neg : 2 * (-Real.sqrt (1 / 2)) ^ 2 ≤ 1 + close2Alpha r_e := by
        simpa [neg_sq] using hsq_half
      rw [close2Phi1_eq_linear hsq_neg]; linarith
    rcases le_or_gt 0 (w 0) with hnn | hneg
    · rw [abs_of_nonneg hnn] at hge
      have h1 : 1 ≤ close2Phi1 (close2Alpha r_e) (w 0) :=
        hphi_pos ▸ (strictMono_close2Phi1 hα).monotone hge
      linarith [(abs_lt.mp hphi_lt).2]
    · rw [abs_of_neg hneg] at hge
      have h1 : close2Phi1 (close2Alpha r_e) (w 0) ≤ -1 :=
        hphi_neg ▸ (strictMono_close2Phi1 hα).monotone (by linarith)
      linarith [(abs_lt.mp hphi_lt).1]
  have hw0_sq : w 0 ^ 2 < 1 / 2 := by
    have h1 : |w 0| ^ 2 < Real.sqrt (1 / 2) ^ 2 := by nlinarith [abs_nonneg (w 0), Real.sqrt_nonneg (1 / 2)]
    rw [sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1; exact h1
  have hzpre1_lo : z_pre 0 ^ 2 - 1 < z_pre 1 := by
    have hmono := strictMono_of_deriv_pos (deriv_close2OuterCompress1_pos hα₂ (z_pre 0))
    have hfix : close2OuterCompress1 (close2Alpha2 r_e) (z_pre 0) (z_pre 0 ^ 2 - 1) = z_pre 0 ^ 2 - 1 :=
      close2OuterCompress1_eq_self (by linarith [show (z_pre 0 ^ 2 - 1) ^ 2 = (1 - z_pre 0 ^ 2) ^ 2 by ring])
    by_contra hle; push Not at hle
    have := hmono.monotone hle
    rw [hfix] at this
    exact not_le.mpr hz_out_int.2.1 this
  have hzpre1_hi : z_pre 1 < 1 - z_pre 0 ^ 2 := by
    have hmono := strictMono_of_deriv_pos (deriv_close2OuterCompress1_pos hα₂ (z_pre 0))
    have hfix : close2OuterCompress1 (close2Alpha2 r_e) (z_pre 0) (1 - z_pre 0 ^ 2) = 1 - z_pre 0 ^ 2 :=
      close2OuterCompress1_eq_self (by linarith)
    by_contra hge; push Not at hge
    have := hmono.monotone hge
    rw [hfix] at this
    exact not_le.mpr hz_out_int.2.2 this
  have hS_pos : 0 < close2SlopeS (close2Alpha r_e) (w 0) := close2SlopeS_pos hα (w 0)
  have hw1_hi : w 1 < close2G0 (w 0) := by
    have h1 : (1 - close2Phi1 (close2Alpha r_e) (w 0) ^ 2) +
        close2SlopeS (close2Alpha r_e) (w 0) * (w 1 - close2G0 (w 0)) <
        1 - close2Phi1 (close2Alpha r_e) (w 0) ^ 2 := hzpre1_hi
    nlinarith
  have hw1_lo : -1 / 2 < w 1 := by
    have hF : close2Psi2Pre (close2Alpha r_e) (WithLp.toLp 2 ![w 0, -1 / 2]) 1 =
        close2Phi1 (close2Alpha r_e) (w 0) ^ 2 - 1 :=
      (close2Psi2Pre_mem_sheetF_iff hα (WithLp.toLp 2 ![w 0, -1 / 2])).mpr rfl
    have h1 : close2Phi1 (close2Alpha r_e) (w 0) ^ 2 - 1 < z_pre 1 := hzpre1_lo
    rw [← hF] at h1
    change (1 - close2Phi1 (close2Alpha r_e) (w 0) ^ 2) +
        close2SlopeS (close2Alpha r_e) (w 0) * (-1 / 2 - close2G0 (w 0)) <
        (1 - close2Phi1 (close2Alpha r_e) (w 0) ^ 2) +
        close2SlopeS (close2Alpha r_e) (w 0) * (w 1 - close2G0 (w 0)) at h1
    nlinarith
  have hG0_le : close2G0 (w 0) ≤ 1 / 2 := by
    unfold close2G0
    have hle1 : Real.smoothTransition (1 - w 0 ^ 2) ≤ 1 := Real.smoothTransition.le_one _
    linarith
  nlinarith

/-- Every point `p ∈ parabLensInt2D` lies in `(close2Psi2 r_e ∘ close2RadU) '' OpenD2`. -/
private lemma swarmV5BaseR3_parabLensInt2D_subset_psi2RadU_openD2 {r_e : ℝ}
    (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4) :
    parabLensInt2D ⊆ (fun u => close2Psi2 r_e (close2RadU u)) '' OpenD2 := by
  let g : Euc 2 → Euc 2 := fun u => close2Psi2 r_e (close2RadU u)
  have hg_cd : ContDiff ℝ ∞ g := (contDiff_close2Psi2 hr hr4).comp contDiff_close2RadU
  have hg_bij : ∀ u : Euc 2, Function.Bijective (fderiv ℝ g u) := fun u => by
    have h1 := ((contDiff_close2Psi2 hr hr4).differentiable (by simp) (close2RadU u)).hasFDerivAt
    have h2 := (contDiff_close2RadU.differentiable (by simp) u).hasFDerivAt
    have hg_eq : g = close2Psi2 r_e ∘ close2RadU := rfl
    rw [hg_eq, (h1.comp u h2).fderiv]
    exact (bijective_fderiv_close2Psi2 hr hr4 (close2RadU u)).comp (bijective_fderiv_close2RadU u)
  have hU_open : IsOpen (g '' OpenD2) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨u, hu, rfl⟩
    let L : Euc 2 ≃L[ℝ] Euc 2 :=
      ContinuousLinearEquiv.ofBijective (fderiv ℝ g u)
        (LinearMap.ker_eq_bot.mpr (hg_bij u).1) (LinearMap.range_eq_top.mpr (hg_bij u).2)
    have hstrict : HasStrictFDerivAt g (L : Euc 2 →L[ℝ] Euc 2) u :=
      (hg_cd.contDiffAt (x := u)).hasStrictFDerivAt_fderiv (by simp)
    let ph := hstrict.toOpenPartialHomeomorph g
    exact Filter.mem_of_superset
      (((ph.isOpen_image_iff_of_subset_source Set.inter_subset_left).mpr
        (ph.open_source.inter Metric.isOpen_ball)).mem_nhds
          ⟨u, ⟨hstrict.mem_toOpenPartialHomeomorph_source, hu⟩, rfl⟩)
      (by rintro _ ⟨v, ⟨_, hv⟩, rfl⟩; exact ⟨v, hv, rfl⟩)
  have h0_mem : (0 : Euc 2) ∈ g '' OpenD2 := by
    refine ⟨0, by simp [OpenD2], ?_⟩
    have h0 := swarmW04H2_coreParam_zero hr hr4
    simpa [g, swarmW04GCoreParam, smul_zero] using h0
  have hcl_sub : closure (g '' OpenD2) ⊆ g '' ClosedD2 :=
    closure_minimal (Set.image_mono Metric.ball_subset_closedBall)
      ((isCompact_closedBall (0 : Euc 2) 1).image hg_cd.continuous).isClosed
  have hfr_disj : Disjoint (frontier (g '' OpenD2)) parabLensInt2D := by
    rw [Set.disjoint_left]
    intro q hq hint
    obtain ⟨u, hu_cl, rfl⟩ := hcl_sub hq.1
    have hu_not_open : u ∉ OpenD2 := fun huo => hq.2 (hU_open.interior_eq.symm ▸ ⟨u, huo, rfl⟩)
    have hu_norm : ‖u‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp hu_cl)
        (le_of_not_gt (by simpa [OpenD2, mem_ball_zero_iff] using hu_not_open))
    exact swarmV5BaseR3_psi2RadU_sphere_not_intLens hr hr4 hu_norm hint
  intro p hp
  have h0_int : (0 : Euc 2) ∈ parabLensInt2D :=
    swarmW04H2_ball_half_subset_parabLensInt2D (mem_ball_self (by norm_num))
  let γ : ℝ → Euc 2 := fun t => t • p
  have hγ_cont : Continuous γ := continuous_id.smul continuous_const
  let A : Set ℝ := γ ⁻¹' (g '' OpenD2)
  let B : Set ℝ := γ ⁻¹' (closure (g '' OpenD2))ᶜ
  have hA_open : IsOpen A := hU_open.preimage hγ_cont
  have hB_open : IsOpen B := isClosed_closure.isOpen_compl.preimage hγ_cont
  have hI_sub : Set.Icc (0 : ℝ) 1 ⊆ A ∪ B := by
    intro t ht
    by_cases hmem : γ t ∈ g '' OpenD2
    · exact Or.inl hmem
    · right; intro hcl
      have hfr : γ t ∈ frontier (g '' OpenD2) := ⟨hcl, by rwa [hU_open.interior_eq]⟩
      have hγ_int : γ t ∈ parabLensInt2D := by
        have hEq : γ t = (1 - t) • (0 : Euc 2) + t • p := by simp [γ]
        rw [hEq]
        exact swarmW04H2_parabLensInt2D_convex h0_int hp (by linarith [ht.2]) ht.1 (by ring)
      exact Set.disjoint_left.mp hfr_disj hfr hγ_int
  have hAB_disj : Set.Icc (0 : ℝ) 1 ∩ (A ∩ B) = ∅ := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hA hB; exact hB (subset_closure hA)
  have h0_in : (Set.Icc (0 : ℝ) 1 ∩ A).Nonempty :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [A, γ] using h0_mem⟩
  have hB_empty : ¬ (Set.Icc (0 : ℝ) 1 ∩ B).Nonempty := fun hBne =>
    ((isPreconnected_Icc (a := (0 : ℝ)) (b := 1)) A B hA_open hB_open hI_sub h0_in hBne).ne_empty hAB_disj
  rcases hI_sub ⟨zero_le_one, le_rfl⟩ with h1A | h1B
  · simpa [A, γ] using h1A
  · exact absurd ⟨1, ⟨zero_le_one, le_rfl⟩, h1B⟩ hB_empty

/-- Every point `p ∈ parabLensInt2D \ swarmW04GCoreParam r_e '' OpenD2` is realized by an
`outerCollarClosedHalf` point `q_col` with `‖q_col.1.1‖ < 1` and `q_col.1.2 = 0` via
`close2CollarEmbed r_e (handleToEuc4 q_col.1) = swarmW04LensLift p`! -/
private lemma swarmV5BaseR3_outerLens_mem_collarHalf {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    {p : Euc 2} (hp : p ∈ parabLensInt2D) (hp_not : p ∉ swarmW04GCoreParam r_e '' OpenD2) :
    ∃ q : outerCollarAnnulus, q ∈ outerCollarClosedHalf ∧ ‖(q.1.1 : Euc 2)‖ < 1 ∧
      (q.1.2 : Euc 2) = 0 ∧
      close2CollarEmbed r_e (handleToEuc4 q.1) = swarmW04LensLift p := by
  obtain ⟨u, hu_open, hu_eq⟩ := swarmV5BaseR3_parabLensInt2D_subset_psi2RadU_openD2 hr hr4 hp
  have hu_lt1 : ‖u‖ < 1 := mem_ball_zero_iff.mp hu_open
  have hu_ge : (1 / 2 : ℝ) ≤ ‖u‖ := by
    by_contra hlt; push Not at hlt
    refine hp_not ⟨(2 : ℝ) • u, ?_, ?_⟩
    · rw [OpenD2, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
    · unfold swarmW04GCoreParam
      rw [smul_smul]; norm_num; exact hu_eq
  let q : outerCollarAnnulus :=
    ⟨(⟨u, mem_closedBall_zero_iff.mpr hu_lt1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
      by change (1 / 4 : ℝ) ≤ ‖u‖; linarith⟩
  refine ⟨q, hu_ge, hu_lt1, rfl, ?_⟩
  have h1 : close2CollarEmbed r_e (handleToEuc4 q.1) =
      swarmW04LensLift (close2Psi2 r_e (close2RadU u)) := by
    have hv0 : close2RadV close2EtaH (0 : Euc 2) = 0 := by simp [close2RadV]
    have hfix : close2ToStraightW (handleToEuc4 q.1) =
        mkEuc4 0 (close2RadU u 0) (close2RadU u 1) 0 := by
      unfold close2ToStraightW
      rw [euc4ToEuc2Prod_handleToEuc4]
      change close2Straighten close2EtaH (mkEuc4 (close2RadV close2EtaH 0 0) (close2RadU u 0)
        (close2RadU u 1) (close2RadV close2EtaH 0 1)) = _
      rw [hv0]
      simpa using close2Straighten_eq_self_of_x0_zero (η := close2EtaH) close2EtaH_pos
        (by linarith [close2EtaH_le_const]) (y := mkEuc4 0 (close2RadU u 0) (close2RadU u 1) 0) rfl
    unfold close2CollarEmbed
    dsimp only
    rw [hfix]
    have hw2 : (WithLp.toLp 2 ![(mkEuc4 0 (close2RadU u 0) (close2RadU u 1) 0 : Euc4) 1,
        (mkEuc4 0 (close2RadU u 0) (close2RadU u 1) 0 : Euc4) 2] : Euc 2) = close2RadU u := by
      ext i; fin_cases i <;> rfl
    rw [hw2]
    ext i; fin_cases i <;> simp [mkEuc4, swarmW04LensLift]
  have hu_eq' : close2Psi2 r_e (close2RadU u) = p := hu_eq
  rw [h1, hu_eq']

end OuterLensCover

section FineCleanCrossFamily

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 1200000 in
/-- **Unconditional Double-Fine Clean Cross Family (`swarmV5BaseR3_exists_fineCleanCrossFamily`)**:
Produces `C : SwarmW04H2CleanCrossFamily A` whose lens images satisfy the double-3-hop scale
budget `chainControlRadius (chainControlRadius (stage4PieceRadius_A3 η_fill) 3) 3` WITHOUT
rebuilding `A` at a finer input radius! -/
theorem swarmV5BaseR3_exists_fineCleanCrossFamily
    (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    ∃ C : SwarmW04H2CleanCrossFamily A,
      ∀ k : C.F.D.κ, HasControlDiameter r
        (chainControlRadius (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega)) 3 (by omega))
        (C.Ψ k '' Metric.thickening (C.r_W k) parabLens4D) := by
  classical
  obtain ⟨B14⟩ := swarmW14_exists_fineStage3Bundle η_fill P A
  let B0 := B14.B0
  let F : SwarmW04GWholeFamily A := B0.B11.F
  let toCol : F.D.κ → B0.col.D.κ := fun k => B0.hcol_D ▸ k
  let toS : F.D.κ → B14.S3.S.κ := fun k => B14.hκ_eq.symm ▸ toCol k
  have hcast_lr : ∀ {α β : Type} (h : α = β) (x : α), (h.symm ▸ (h ▸ x : β) : α) = x :=
    fun h x => by cases h; rfl
  have hcast_rl : ∀ {α β : Type} (h : α = β) (x : β), (h ▸ (h.symm ▸ x : α) : β) = x :=
    fun h x => by cases h; rfl
  have hcast_D_bwd : ∀ {D₁ D₂ : Stage3DiscWhitneyArcs_A4 A} (h : D₁ = D₂) (x : D₂.κ),
      (h ▸ (h ▸ x : D₁.κ) : D₂.κ) = x := fun h x => by cases h; rfl
  have htoS_col : ∀ k : F.D.κ, (B14.hκ_eq ▸ toS k : B0.col.D.κ) = toCol k := fun k =>
    hcast_rl B14.hκ_eq (toCol k)
  have htoS_inj : Function.Injective toS := fun a b h => by
    have h1 : toCol a = toCol b := by
      have h' := congrArg (fun x : B14.S3.S.κ => (B14.hκ_eq ▸ x : B0.col.D.κ)) h
      rwa [htoS_col a, htoS_col b] at h'
    have h2 := congrArg (fun x : B0.col.D.κ => (B0.hcol_D ▸ x : F.D.κ)) h1
    dsimp only [toCol] at h2
    rwa [hcast_D_bwd B0.hcol_D a, hcast_D_bwd B0.hcol_D b] at h2
  have htoS_back : ∀ k : F.D.κ, (B0.hcol_D ▸ (B14.hκ_eq ▸ toS k) : F.D.κ) = k := fun k => by
    rw [htoS_col k]
    exact hcast_D_bwd B0.hcol_D k
  let r_e : F.D.κ → ℝ := fun k => B0.col.r_e (toCol k)
  let Wd : ∀ k : F.D.κ, CInfFramedDisc (B14.S3.S.b_W (toS k)) := fun k => B14.S3.S.whitney (toS k)
  have hr_e_pos : ∀ k, 0 < r_e k := fun k => B0.col.hr_e_pos (toCol k)
  have hr_e_le4 : ∀ k, r_e k ≤ 1 / 4 := fun k => B0.col.hr_e_le (toCol k)
  have hr_e_top : ∀ k, r_e k ≤ (F.W k).r_top := fun k => B0.hcol_r_e_le_top k
  -- Verify `Wd k` matches `(F.W k).Ψ_W ∘ swarmW04GHandleMap (r_e k)` on `{7/16 ≤ ‖p.1‖}`!
  have hWd_agree : ∀ k (p : StandardHandle), (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (Wd k).framing p = (F.W k).Ψ_W (swarmW04GHandleMap (r_e k) (handleToEuc4 p)) := by
    intro k p hp
    have h1 : (Wd k).framing p = (B0.D₀ k).framing p := by
      have hb := B14.hW_band_eq (toS k) p hp
      rwa [htoS_back k] at hb
    rw [h1, B0.D₀_band_eq_collarExt k p hp]
    have hdom : euc2ProdToEuc4 ((1 / 2 : ℝ) • (p.1 : Euc 2), (p.2 : Euc 2)) ∈ close2CollarDomain := by
      refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [norm_le_one_of_closedD2 p.1]
      · linarith [norm_le_one_of_closedD2 p.2]
    rw [B0.hcol_collarExt_eq_W k _ hdom]
    congr 1
    rw [swarmW04G_handleMap_eq_lin (swarmW04G_handleToEuc4_mem_omega p)]
    unfold swarmW04GHandleMapLin; rw [euc4ToEuc2Prod_handleToEuc4]
  -- Splice each `Wd k` into `(F.W k).Ψ_W` via `swarmW04H2_splice_disc_into_lens` (`R_mod = 7 / 16`)!
  have hSplice : ∀ k : F.D.κ, ∃ (r_W' r_top' : ℝ) (Ψ' : Euc4 → M),
      0 < r_W' ∧ r_W' ≤ (F.W k).r_W ∧
      0 < r_top' ∧ r_top' ≤ min r_W' (r_e k) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ' (Metric.thickening r_W' parabLens4D) ∧
      (∀ z ∈ Metric.thickening r_W' parabLens4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ' z) ∘ Ψ') z)) ∧
      (∀ z ∈ Metric.thickening r_top' parabLensBdry4D, Ψ' z = (F.W k).Ψ_W z) ∧
      (∀ u : Euc 2, ∀ hu : u ∈ OpenD2,
        Ψ' (swarmW04LensLift (swarmW04GCoreParam (r_e k) u)) =
          (Wd k).core ⟨u, Metric.ball_subset_closedBall hu⟩) ∧
      (∀ p ∈ parabLensInt2D, p ∉ swarmW04GCoreParam (r_e k) '' OpenD2 →
        Ψ' (swarmW04LensLift p) = (F.W k).Ψ_W (swarmW04LensLift p)) ∧
      Ψ' '' Metric.thickening r_W' parabLens4D ⊆
        (F.W k).Ψ_W '' Metric.thickening (F.W k).r_W parabLens4D ∪ Set.range (Wd k).framing := fun k =>
    swarmW04H2_splice_disc_into_lens (F.W k).hrW_pos (hr_e_pos k) (hr_e_le4 k)
      (R_mod := 7 / 16) (by norm_num) (by norm_num)
      (F.W k).Ψ_W (F.W k).contMDiffOn_Ψ (F.W k).bij_fderiv_Ψ
      (Wd k) (B14.S3.S.whitney_bij_fderiv (toS k)) (hWd_agree k)
  choose r_W' r_top' Ψ' hrW'_pos hrW'_le hrtop'_pos hrtop'_le
      hΨ'_sm hΨ'_bij hΨ'_eq hΨ'_in hΨ'_out hΨ'_rng using hSplice
  -- Double-fine scale bound on `Ψ' k '' Metric.thickening (r_W' k) parabLens4D`!
  let δ := stage4PieceRadius_A3 η_fill
  let ε_df := chainControlRadius (chainControlRadius δ 3 (by omega)) 3 (by omega)
  have hΨ'_doubleFine : ∀ k : F.D.κ, HasControlDiameter r ε_df
      (Ψ' k '' Metric.thickening (r_W' k) parabLens4D) := fun k => by
    have hX : HasControlDiameter r (chainControlRadius ε_df 2 (by omega))
        ((F.W k).Ψ_W '' Metric.thickening (F.W k).r_W parabLens4D) :=
      hasControlDiameter_mono_radius
        (fun t => (swarmW14_discW_le_fine δ t).trans (swarmV5BaseR3_fineStage3_le_chain2_doubleFine δ t))
        (F.W k).small
    have hY : HasControlDiameter r (chainControlRadius ε_df 2 (by omega))
        (Set.range (Wd k).framing) :=
      hasControlDiameter_mono_radius
        (swarmV5BaseR3_fineStage3_le_chain2_doubleFine δ)
        (B14.hW_fine_small (toS k))
    have hmeet : (((F.W k).Ψ_W '' Metric.thickening (F.W k).r_W parabLens4D) ∩
        Set.range (Wd k).framing).Nonempty := by
      let x1 : ClosedD2 := ⟨WithLp.toLp 2 ![(1 : ℝ), 0], by
        rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp⟩
      let p1 : StandardHandle := (x1, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hx1n : ‖(p1.1 : Euc 2)‖ = 1 := by
        change ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ = 1
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
      refine ⟨(Wd k).framing p1, ?_, ⟨p1, rfl⟩⟩
      rw [hWd_agree k p1 (by linarith)]
      exact ⟨_, Metric.thickening_mono ((hr_e_top k).trans (F.W k).hrtop_le) _
        (swarmW04G_handleMap_mem_thickening (hr_e_pos k) (hr_e_le4 k) (handleToEuc4 p1)), rfl⟩
    exact (swarmV5BaseR3_hasControlDiameter_union_two hX hY hmeet).mono (hΨ'_rng k)
  have hΨ'_small : ∀ k : F.D.κ, HasControlDiameter r δ
      (Ψ' k '' Metric.thickening (r_W' k) parabLens4D) := fun k =>
    hasControlDiameter_mono_radius
      (fun t => (chainControlRadius_le_self _ (by omega) t).trans (chainControlRadius_le_self _ (by omega) t))
      (hΨ'_doubleFine k)
  -- Local finiteness via `F.W_lf` + `B14.S3.S.whitney_lf`!
  have hΨ'_lf : LocallyFinite (fun k : F.D.κ => Ψ' k '' Metric.thickening (r_W' k) parabLens4D) := by
    have hWlf : LocallyFinite (fun k : F.D.κ => Set.range (Wd k).framing) :=
      B14.S3.S.whitney_lf.comp_injective htoS_inj
    intro x
    obtain ⟨U₁, hU₁, hF₁⟩ := F.W_lf x
    obtain ⟨U₂, hU₂, hF₂⟩ := hWlf x
    refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, (hF₁.union hF₂).subset ?_⟩
    rintro k ⟨y, hyΨ, hy1, hy2⟩
    rcases hΨ'_rng k hyΨ with hFW | hWd
    · exact Or.inl ⟨y, hFW, hy1⟩
    · exact Or.inr ⟨y, hWd, hy2⟩
  -- Key outer-collar identification for `p ∈ parabLensInt2D \ coreParam '' OpenD2`:
  have hOuter_collar : ∀ (k : F.D.κ) {p : Euc 2}, p ∈ parabLensInt2D →
      p ∉ swarmW04GCoreParam (r_e k) '' OpenD2 →
      ∃ q : outerCollarAnnulus, q ∈ outerCollarClosedHalf ∧ ‖(q.1.1 : Euc 2)‖ < 1 ∧
        (q.1.2 : Euc 2) = 0 ∧
        Ψ' k (swarmW04LensLift p) = (B14.S3.S.outerCollar (toS k)).collarMap q ∧
        close2CollarEmbed (r_e k) (handleToEuc4 q.1) = swarmW04LensLift p := by
    intro k p hp hp_not
    obtain ⟨q, hq_half, hq_lt1, hq_v0, hq_emb⟩ :=
      swarmV5BaseR3_outerLens_mem_collarHalf (hr_e_pos k) (hr_e_le4 k) hp hp_not
    refine ⟨q, hq_half, hq_lt1, hq_v0, ?_, hq_emb⟩
    rw [hΨ'_out k p hp hp_not, ← hq_emb,
      ← B0.hcol_collarExt_eq_W k (handleToEuc4 q.1) (outerCollarAnnulus_mem_close2CollarDomain q),
      B0.col.collarExt_eq (toCol k) q]
    have hcol := B14.hcol_eq (toS k)
    rw [htoS_col k] at hcol
    exact (congrArg (fun f => f q) hcol).symm
  -- Crucial dichotomy: EVERY coincidence of `(Ψ' k, Ψ' l)` on `parabLensInt2D` MUST lie in `coreParam '' OpenD2`!
  have hNo_outer_coinc : ∀ k l, ∀ p ∈ parabLensInt2D, ∀ q ∈ parabLensInt2D,
      (k, p) ≠ (l, q) → Ψ' k (swarmW04LensLift p) = Ψ' l (swarmW04LensLift q) →
      p ∈ swarmW04GCoreParam (r_e k) '' OpenD2 := by
    intro k l p hp q hq hne hEq
    by_contra hp_not
    obtain ⟨qc, hqc_half, _, _, hqc_eq, hqc_emb⟩ := hOuter_collar k hp hp_not
    have hm_half : Ψ' k (swarmW04LensLift p) ∈
        (B14.S3.S.outerCollar (toS k)).collarMap '' outerCollarClosedHalf :=
      ⟨qc, hqc_half, hqc_eq.symm⟩
    by_cases hkl : k = l
    · subst hkl
      by_cases hq_in : q ∈ swarmW04GCoreParam (r_e k) '' OpenD2
      · obtain ⟨v, hv, rfl⟩ := hq_in
        rw [hΨ'_in k v hv] at hEq
        exact B14.S3.central_core_clear (toS k) ⟨v, Metric.ball_subset_closedBall hv⟩
          (mem_ball_zero_iff.mp hv) (hEq ▸ hm_half)
      · obtain ⟨qc', _, _, _, hqc'_eq, hqc'_emb⟩ := hOuter_collar k hq hq_in
        have hqeq : qc = qc' :=
          (B14.S3.S.outerCollar (toS k)).isEmbedding.injective (hqc_eq.symm.trans (hEq.trans hqc'_eq))
        have hlift : swarmW04LensLift p = swarmW04LensLift q := by
          rw [← hqc_emb, ← hqc'_emb, hqeq]
        have hpq : p = q := by
          ext i; fin_cases i
          · simpa [swarmW04LensLift] using congrArg (fun z : Euc4 => z 1) hlift
          · simpa [swarmW04LensLift] using congrArg (fun z : Euc4 => z 2) hlift
        exact hne (by rw [hpq])
    · by_cases hq_in : q ∈ swarmW04GCoreParam (r_e l) '' OpenD2
      · obtain ⟨v, hv, rfl⟩ := hq_in
        rw [hΨ'_in l v hv] at hEq
        exact Set.disjoint_left.mp (B14.S3.foreign_core_clear (toS l) (toS k) (fun h => hkl (htoS_inj h).symm))
          ⟨⟨v, Metric.ball_subset_closedBall hv⟩, rfl⟩ ⟨qc, hqc_eq.symm.trans hEq⟩
      · obtain ⟨qc', _, _, _, hqc'_eq, _⟩ := hOuter_collar l hq hq_in
        exact Set.disjoint_left.mp (B14.S3.S.outerCollar_pw (fun h => hkl (htoS_inj h)))
          ⟨qc, hqc_eq.symm⟩ ⟨qc', hqc'_eq.symm.trans hEq.symm⟩
  -- Assemble `SwarmW04H2CleanCrossFamily A`!
  refine ⟨{
    F := F
    r_W := r_W'
    r_top := r_top'
    Ψ := Ψ'
    hrW_pos := hrW'_pos
    hrtop_pos := hrtop'_pos
    hrtop_le := fun k => (hrtop'_le k).trans (min_le_left _ _)
    hrW_le := hrW'_le
    hrtop_le_orig := fun k => ((hrtop'_le k).trans (min_le_right _ _)).trans (hr_e_top k)
    contMDiffOn_Ψ := hΨ'_sm
    bij_fderiv_Ψ := hΨ'_bij
    eq_orig_near_bdry := hΨ'_eq
    disj_K := fun k => by
      refine Set.disjoint_of_subset_left (hΨ'_rng k) (Set.disjoint_union_left.mpr ⟨?_, ?_⟩)
      · exact (F.W k).disj_K.mono_right Set.subset_union_left
      · exact (Wd k).disjoint_K.mono_right (by
          rw [B14.hObs_eq]; exact Set.subset_union_left.trans Set.subset_union_left)
    clean_int := fun k p hp => by
      by_cases hin : p ∈ swarmW04GCoreParam (r_e k) '' OpenD2
      · obtain ⟨u, hu, rfl⟩ := hin
        rw [hΨ'_in k u hu]
        intro hobs
        rw [← B14.hObs_eq] at hobs
        exact Set.disjoint_left.mp (Wd k).disjoint_K ((Wd k).range_core_subset ⟨_, rfl⟩) hobs
      · obtain ⟨qc, _, _, _, hqc_eq, hqc_emb⟩ := hOuter_collar k hp hin
        intro hobs
        have hcol := B14.hcol_eq (toS k)
        rw [htoS_col k] at hcol
        rw [hqc_eq, hcol, ← B0.col.collarExt_eq (toCol k) qc,
          B0.col.collarExt_obstacle_iff (toCol k) _ (outerCollarAnnulus_mem_close2CollarDomain qc),
          hqc_emb] at hobs
        rcases hobs with ⟨w, hw⟩ | ⟨w, hw⟩
        · have h1 : w 0 = p 0 := by simpa [parabSheetF, swarmW04LensLift] using congrArg (fun z : Euc4 => z 1) hw
          have h2 : w 0 ^ 2 - 1 = p 1 := by simpa [parabSheetF, swarmW04LensLift] using congrArg (fun z : Euc4 => z 2) hw
          rw [h1] at h2; linarith [hp.2.1]
        · have h1 : w 1 = p 0 := by simpa [parabSheetG, swarmW04LensLift] using congrArg (fun z : Euc4 => z 1) hw
          have h2 : 1 - w 1 ^ 2 = p 1 := by simpa [parabSheetG, swarmW04LensLift] using congrArg (fun z : Euc4 => z 2) hw
          rw [h1] at h2; linarith [hp.2.2]
    small := hΨ'_small
    lf := hΨ'_lf
    cross_transverse := fun k l p hp q hq hne hEq => by
      obtain ⟨u, hu, rfl⟩ := hNo_outer_coinc k l p hp q hq hne hEq
      obtain ⟨v, hv, rfl⟩ := hNo_outer_coinc l k q hq _ hp hne.symm hEq.symm
      let ucl : ClosedD2 := ⟨u, Metric.ball_subset_closedBall hu⟩
      let vcl : ClosedD2 := ⟨v, Metric.ball_subset_closedBall hv⟩
      have huv_ne : (toS k, ucl) ≠ (toS l, vcl) := fun h => hne (by
        obtain ⟨hkl, huv⟩ := Prod.mk.inj h
        have hk : k = l := htoS_inj hkl
        subst hk
        have : u = v := congrArg Subtype.val huv
        rw [this])
      have hEq' : Ψ' k (swarmW04LensLift (swarmW04GCoreParam (r_e k) u)) =
          Ψ' l (swarmW04LensLift (swarmW04GCoreParam (r_e l) v)) := hEq
      have hWd_eq : (Wd k).core ucl = (Wd l).core vcl := by
        rwa [hΨ'_in k u hu, hΨ'_in l v hv] at hEq'
      have htr_Wd : IsManifoldTransverseAt 4 (discCoreMap4D (Wd k)) (discCoreMap4D (Wd l)) u v :=
        B14.S3.whitney_transverse (toS k) (toS l) ucl vcl huv_ne
      have hWd_disc_eq : discCoreMap4D (Wd k) u = discCoreMap4D (Wd l) v := by
        rw [discCoreMap4D_eq_core (Wd k) ucl, discCoreMap4D_eq_core (Wd l) vcl]; exact hWd_eq
      have hsign_Wd : manifoldTransverseSign4D P.orient (discCoreMap4D (Wd k)) (discCoreMap4D (Wd l)) u v ≠ 0 :=
        (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hWd_disc_eq).mpr htr_Wd
      have hgerm_k : discCoreMap4D (Wd k) =ᶠ[𝓝 u]
          (fun w => Ψ' k (swarmW04LensLift (swarmW04GCoreParam (r_e k) w))) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hu] with w hw
        rw [discCoreMap4D_eq_core (Wd k) ⟨w, Metric.ball_subset_closedBall hw⟩, hΨ'_in k w hw]
      have hgerm_l : discCoreMap4D (Wd l) =ᶠ[𝓝 v]
          (fun w => Ψ' l (swarmW04LensLift (swarmW04GCoreParam (r_e l) w))) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hv] with w hw
        rw [discCoreMap4D_eq_core (Wd l) ⟨w, Metric.ball_subset_closedBall hw⟩, hΨ'_in l w hw]
      have hsign_1 : manifoldTransverseSign4D P.orient
          (fun w => Ψ' k (swarmW04LensLift (swarmW04GCoreParam (r_e k) w)))
          (fun w => Ψ' l (swarmW04LensLift (swarmW04GCoreParam (r_e l) w))) u v ≠ 0 := by
        rw [← swarmW04E_sign_congr_nhds P.orient hgerm_k]
        have hEq_kl : discCoreMap4D (Wd k) u = Ψ' l (swarmW04LensLift (swarmW04GCoreParam (r_e l) v)) := by
          rw [hΨ'_in l v hv, discCoreMap4D_eq_core (Wd k) ucl]; exact hWd_eq
        rw [← manifoldTransverseSign4D_swap P.orient hEq_kl,
          ← swarmW04E_sign_congr_nhds P.orient hgerm_l,
          manifoldTransverseSign4D_swap P.orient hWd_disc_eq]
        exact hsign_Wd
      have hdiff_k : DifferentiableAt ℝ (chartAt Euc4 (Ψ' k (swarmW04LensLift (swarmW04GCoreParam (r_e k) u))) ∘
          (fun w => Ψ' k (swarmW04LensLift w))) (swarmW04GCoreParam (r_e k) u) := by
        have hlens : swarmW04LensLift (swarmW04GCoreParam (r_e k) u) ∈ Metric.thickening (r_W' k) parabLens4D :=
          Metric.self_subset_thickening (hrW'_pos k) _ ⟨rfl, rfl, hp.1.le, hp.2.1.le, hp.2.2.le⟩
        have hsm_k : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun w => Ψ' k (swarmW04LensLift w))
            (swarmW04GCoreParam (r_e k) u) :=
          ((hΨ'_sm k).contMDiffAt (Metric.isOpen_thickening.mem_nhds hlens)).comp _
            swarmW04_contDiff_lensLift.contMDiff.contMDiffAt
        have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
            (chartAt Euc4 (Ψ' k (swarmW04LensLift (swarmW04GCoreParam (r_e k) u))))
            (Ψ' k (swarmW04LensLift (swarmW04GCoreParam (r_e k) u))) :=
          (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := _)).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
        exact (contMDiffAt_iff_contDiffAt.mp (hch.comp (swarmW04GCoreParam (r_e k) u) hsm_k)).differentiableAt (by simp)
      have hdiff_l : DifferentiableAt ℝ (chartAt Euc4 (Ψ' l (swarmW04LensLift (swarmW04GCoreParam (r_e l) v))) ∘
          (fun w => Ψ' l (swarmW04LensLift w))) (swarmW04GCoreParam (r_e l) v) := by
        have hlens : swarmW04LensLift (swarmW04GCoreParam (r_e l) v) ∈ Metric.thickening (r_W' l) parabLens4D :=
          Metric.self_subset_thickening (hrW'_pos l) _ ⟨rfl, rfl, hq.1.le, hq.2.1.le, hq.2.2.le⟩
        have hsm_l : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun w => Ψ' l (swarmW04LensLift w))
            (swarmW04GCoreParam (r_e l) v) :=
          ((hΨ'_sm l).contMDiffAt (Metric.isOpen_thickening.mem_nhds hlens)).comp _
            swarmW04_contDiff_lensLift.contMDiff.contMDiffAt
        have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
            (chartAt Euc4 (Ψ' l (swarmW04LensLift (swarmW04GCoreParam (r_e l) v))))
            (Ψ' l (swarmW04LensLift (swarmW04GCoreParam (r_e l) v))) :=
          (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := _)).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
        exact (contMDiffAt_iff_contDiffAt.mp (hch.comp (swarmW04GCoreParam (r_e l) v) hsm_l)).differentiableAt (by simp)
      obtain ⟨hdk, hbk⟩ := swarmW04G_bijective_fderiv_coreParam (hr_e_pos k) (hr_e_le4 k) u
      obtain ⟨hdl, hbl⟩ := swarmW04G_bijective_fderiv_coreParam (hr_e_pos l) (hr_e_le4 l) v
      have hsign_2 : manifoldTransverseSign4D P.orient
          (fun w => Ψ' k (swarmW04LensLift w))
          (fun w => Ψ' l (swarmW04LensLift (swarmW04GCoreParam (r_e l) w)))
          (swarmW04GCoreParam (r_e k) u) v ≠ 0 := by
        have hcomp := manifoldTransverseSign4D_comp_diffeo_left P.orient
          (α := fun w => Ψ' k (swarmW04LensLift w))
          (β := fun w => Ψ' l (swarmW04LensLift (swarmW04GCoreParam (r_e l) w)))
          (h := swarmW04GCoreParam (r_e k)) (x := u) (y := v)
          hdiff_k hdk (det_ne_zero_of_bijective_euc2 hbk)
        intro h0
        change manifoldTransverseSign4D P.orient ((fun w => Ψ' k (swarmW04LensLift w)) ∘ swarmW04GCoreParam (r_e k)) _ u v ≠ 0 at hsign_1
        rw [hcomp, h0, mul_zero] at hsign_1; exact hsign_1 rfl
      have hsign_3 : manifoldTransverseSign4D P.orient
          (fun w => Ψ' k (swarmW04LensLift w)) (fun w => Ψ' l (swarmW04LensLift w))
          (swarmW04GCoreParam (r_e k) u) (swarmW04GCoreParam (r_e l) v) ≠ 0 := by
        have hcomp := manifoldTransverseSign4D_comp_diffeo_left P.orient
          (α := fun w => Ψ' l (swarmW04LensLift w))
          (β := fun w => Ψ' k (swarmW04LensLift w))
          (h := swarmW04GCoreParam (r_e l)) (x := v) (y := swarmW04GCoreParam (r_e k) u)
          hdiff_l hdl (det_ne_zero_of_bijective_euc2 hbl)
        intro h0
        rw [← manifoldTransverseSign4D_swap P.orient
          (α := fun w => Ψ' k (swarmW04LensLift w))
          (β := fun w => Ψ' l (swarmW04LensLift w)) hEq'] at h0
        rw [← manifoldTransverseSign4D_swap P.orient
          (α := fun w => Ψ' k (swarmW04LensLift w))
          (β := fun w => Ψ' l (swarmW04LensLift (swarmW04GCoreParam (r_e l) w))) hEq'] at hsign_2
        change manifoldTransverseSign4D P.orient
          ((fun w => Ψ' l (swarmW04LensLift w)) ∘ swarmW04GCoreParam (r_e l)) _ v _ ≠ 0 at hsign_2
        rw [hcomp, h0, mul_zero] at hsign_2; exact hsign_2 rfl
      exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
        (α := fun w => Ψ' k (swarmW04LensLift w))
        (β := fun w => Ψ' l (swarmW04LensLift w)) hEq').mp hsign_3 hEq'
    cross_finite_dp := fun k l => by
      have hfin_Wd : {pq : ClosedD2 × ClosedD2 | (k, pq.1) ≠ (l, pq.2) ∧ (Wd k).core pq.1 = (Wd l).core pq.2}.Finite := by
        by_cases hkl : k = l
        · subst hkl
          exact (B14.S3.S.whitney_finite_dp (toS k)).subset fun pq ⟨hne, hEq⟩ =>
            ⟨fun h => hne (by rw [h]), hEq⟩
        · have htr : ∀ x y : ClosedD2, IsManifoldTransverseAt 4 (discCoreMap4D (Wd k)) (discCoreMap4D (Wd l)) x.1 y.1 :=
            fun x y => B14.S3.whitney_transverse (toS k) (toS l) x y (fun h => hkl (htoS_inj (Prod.mk.inj h).1))
          have hdisj : Disjoint ((Wd k).core '' {x : ClosedD2 | (x : Euc 2) ∈ BoundaryS1}) (Set.range (Wd l).core) ∧
              Disjoint (Set.range (Wd k).core) ((Wd l).core '' {y : ClosedD2 | (y : Euc 2) ∈ BoundaryS1}) := by
            constructor
            · rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy⟩
              have hx1 : ‖(x : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp hx
              let p0 : attachingRegion := ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hx⟩
              have hbdy : (Wd k).core x ∈ Set.range (B14.S3.S.outerCollar (toS k)).collarMap := by
                have hseam := (B14.S3.S.outerCollar (toS k)).seam_eq p0
                exact ⟨_, hseam.trans ((Wd k).agrees_boundary p0).symm⟩
              exact Set.disjoint_left.mp (B14.S3.foreign_core_clear (toS l) (toS k) (fun h => hkl (htoS_inj h).symm))
                ⟨y, rfl⟩ (hy ▸ hbdy)
            · rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ ⟨y, hy, hEq⟩
              let p0 : attachingRegion := ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), hy⟩
              have hbdy : (Wd l).core y ∈ Set.range (B14.S3.S.outerCollar (toS l)).collarMap := by
                have hseam := (B14.S3.S.outerCollar (toS l)).seam_eq p0
                exact ⟨_, hseam.trans ((Wd l).agrees_boundary p0).symm⟩
              exact Set.disjoint_left.mp (B14.S3.foreign_core_clear (toS k) (toS l) (fun h => hkl (htoS_inj h)))
                ⟨x, rfl⟩ (hEq ▸ hbdy)
          have hint : ∀ x y : ClosedD2, (Wd k).core x = (Wd l).core y →
              ‖(x : Euc 2)‖ < 1 ∧ ‖(y : Euc 2)‖ < 1 := fun x y hEq => by
            constructor
            · by_contra hge; push Not at hge
              have hx1 : (x : Euc 2) ∈ BoundaryS1 :=
                mem_sphere_zero_iff_norm.mpr (le_antisymm (norm_le_one_of_closedD2 x) hge)
              exact Set.disjoint_left.mp hdisj.1 ⟨x, hx1, rfl⟩ ⟨y, hEq.symm⟩
            · by_contra hge; push Not at hge
              have hy1 : (y : Euc 2) ∈ BoundaryS1 :=
                mem_sphere_zero_iff_norm.mpr (le_antisymm (norm_le_one_of_closedD2 y) hge)
              exact Set.disjoint_left.mp hdisj.2 ⟨x, rfl⟩ ⟨y, hy1, hEq.symm⟩
          have hfin_hits : {pq : ClosedD2 × ClosedD2 | (Wd k).core pq.1 = (Wd l).core pq.2}.Finite := by
            let b₁e : FramedDiskBoundary M (∅ : Set M) := {
              map := (B14.S3.S.b_W (toS k)).map
              isEmbedding := (B14.S3.S.b_W (toS k)).isEmbedding
              disjoint_obstacle := disjoint_empty _ }
            let b₂e : FramedDiskBoundary M (∅ : Set M) := {
              map := (B14.S3.S.b_W (toS l)).map
              isEmbedding := (B14.S3.S.b_W (toS l)).isEmbedding
              disjoint_obstacle := disjoint_empty _ }
            let De : CInfFramedDisc b₁e := {
              framing := (Wd k).framing
              agrees_boundary := (Wd k).agrees_boundary
              disjoint_K := disjoint_empty _
              locally_injective := (Wd k).locally_injective
              extMap := (Wd k).extMap
              contMDiff_extMap := (Wd k).contMDiff_extMap
              extMap_eq := (Wd k).extMap_eq }
            let Ee : CInfFramedDisc b₂e := {
              framing := (Wd l).framing
              agrees_boundary := (Wd l).agrees_boundary
              disjoint_K := disjoint_empty _
              locally_injective := (Wd l).locally_injective
              extMap := (Wd l).extMap
              contMDiff_extMap := (Wd l).contMDiff_extMap
              extMap_eq := (Wd l).extMap_eq }
            exact (disc_pert_transverse_stability_disc P.orient P.orient.chartSign_locallyConstant
              De (B14.S3.S.whitney_bij_fderiv (toS k)) Ee hint (fun x y hEq =>
                (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
                  (by simpa only [discCoreMap4D_eq_core] using hEq)).mpr (htr x y))).1
          exact hfin_hits.subset fun pq hpq => hpq.2
      refine (hfin_Wd.image fun pq : ClosedD2 × ClosedD2 =>
        (swarmW04GCoreParam (r_e k) pq.1.1, swarmW04GCoreParam (r_e l) pq.2.1)).subset ?_
      rintro ⟨p, q⟩ ⟨hp, hq, hne, hEq⟩
      obtain ⟨u, hu, rfl⟩ := hNo_outer_coinc k l p hp q hq hne hEq
      obtain ⟨v, hv, rfl⟩ := hNo_outer_coinc l k q hq _ hp hne.symm hEq.symm
      let ucl : ClosedD2 := ⟨u, Metric.ball_subset_closedBall hu⟩
      let vcl : ClosedD2 := ⟨v, Metric.ball_subset_closedBall hv⟩
      refine ⟨(ucl, vcl), ⟨fun h => hne (by
        obtain ⟨rfl, huv⟩ := Prod.mk.inj h
        have : u = v := congrArg Subtype.val huv
        rw [this]), ?_⟩, rfl⟩
      rwa [hΨ'_in k u hu, hΨ'_in l v hv] at hEq
    cross_no_triple := fun k l m p hp q hq s hs hkl hkm hlm hEq hEq2 => by
      obtain ⟨u, hu, rfl⟩ := hNo_outer_coinc k l p hp q hq hkl hEq
      obtain ⟨v, hv, rfl⟩ := hNo_outer_coinc l k q hq _ hp hkl.symm hEq.symm
      obtain ⟨w, hw, rfl⟩ := hNo_outer_coinc m k s hs _ hp hkm.symm hEq2.symm
      let ucl : ClosedD2 := ⟨u, Metric.ball_subset_closedBall hu⟩
      let vcl : ClosedD2 := ⟨v, Metric.ball_subset_closedBall hv⟩
      let wcl : ClosedD2 := ⟨w, Metric.ball_subset_closedBall hw⟩
      rw [hΨ'_in k u hu, hΨ'_in l v hv] at hEq
      rw [hΨ'_in k u hu, hΨ'_in m w hw] at hEq2
      exact B14.S3.whitney_no_triple (toS k) (toS l) (toS m) ucl vcl wcl
        (fun h => hkl (by
          obtain ⟨h1, h2⟩ := Prod.mk.inj h
          have hk : k = l := htoS_inj h1; subst hk
          have : u = v := congrArg Subtype.val h2; rw [this]))
        (fun h => hkm (by
          obtain ⟨h1, h2⟩ := Prod.mk.inj h
          have hk : k = m := htoS_inj h1; subst hk
          have : u = w := congrArg Subtype.val h2; rw [this]))
        (fun h => hlm (by
          obtain ⟨h1, h2⟩ := Prod.mk.inj h
          have hl : l = m := htoS_inj h1; subst hl
          have : v = w := congrArg Subtype.val h2; rw [this]))
        hEq hEq2
  }, hΨ'_doubleFine⟩

end FineCleanCrossFamily

end Poincare4DModern.Core
