/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C6A_NativeCollarObs4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Group A0C6B: Native Outer-Collar Pairwise Disjointness (`swFinalA0C6_nativeCollar_pw`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C6B_NativeCollarPw4D`)

Zero `SwFinal_99B*` dependency module proving pairwise disjointness of native outer collars
`(G.C x.1).disc.framing '' {p_h | G.r_col x.1 ≤ ‖p_h.1.1‖}` across all `x : SwFinalGroupFPosIdx Sel`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section GroupA0C6B

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
  {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
  {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

private abbrev A0C6BCap {Sel : Extra05EPunctureSelection G}
    (R : Bool → CdxAstraV3BDonorFamily Sel) (isB : Bool) (i : Bool × S2BPuncIdx Sel) :=
  SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) isB)

private lemma a0c6b_capA_inj_of_eq {l₁ l₂ : Qv.Q.S.κ} (hll : l₁ = l₂)
    {p₁ p₂ : StandardHandle} (h1 : (1 / 2 : ℝ) ≤ ‖(p₁.1 : Euc 2)‖) (h2 : (1 / 2 : ℝ) ≤ ‖(p₂.1 : Euc 2)‖)
    (hw1 : ‖(p₁.2 : Euc 2)‖ ≤ oc.toF3S2.deltaInjA l₁) (hw2 : ‖(p₂.2 : Euc 2)‖ ≤ oc.toF3S2.deltaInjA l₂)
    (hEq : (oc.toF3S2.clean.capA l₁).disc.framing p₁ = (oc.toF3S2.clean.capA l₂).disc.framing p₂) :
    p₁ = p₂ := by
  subst hll
  exact oc.toF3S2.capA_outer_injOn l₁ ⟨h1, hw1⟩ ⟨h2, hw2⟩ hEq

private lemma a0c6b_capA_disj_capB_of_eq {l₁ l₂ : Qv.Q.S.κ} (hll : l₁ = l₂)
    {p₁ p₂ : StandardHandle} (h1 : (1 / 2 : ℝ) ≤ ‖(p₁.1 : Euc 2)‖)
    (hEq : (oc.toF3S2.clean.capA l₁).disc.framing p₁ = (oc.toF3S2.clean.capB l₂).disc.framing p₂) :
    False := by
  subst hll
  exact Set.disjoint_left.mp (oc.toF3S2.capA_outer_disj_ownCapB l₁) ⟨p₁, h1, rfl⟩ ⟨p₂, hEq.symm⟩

private lemma a0c6b_capB_inj_of_eq {l₁ l₂ : Qv.Q.S.κ} (hll : l₁ = l₂)
    {p₁ p₂ : StandardHandle} (h1 : (1 / 2 : ℝ) ≤ ‖(p₁.1 : Euc 2)‖) (h2 : (1 / 2 : ℝ) ≤ ‖(p₂.1 : Euc 2)‖)
    (hEq : (oc.toF3S2.clean.capB l₁).disc.framing p₁ = (oc.toF3S2.clean.capB l₂).disc.framing p₂) :
    p₁ = p₂ := by
  subst hll
  rw [oc.toF3S2.clean.capB_outer_eq l₁ p₁ h1, oc.toF3S2.clean.capB_outer_eq l₁ p₂ h2] at hEq
  exact swarmMeridianB_handle_injective
    ((Qv.Q.cornerChart l₁).chart.scaledEmbed_injOn (Qv.Q.cornerChart l₁).scale_four.le
      (ball_subset_closedBall (ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelMeridianB_framing_subset_ball2 ⟨p₁, rfl⟩)))
      (ball_subset_closedBall (ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelMeridianB_framing_subset_ball2 ⟨p₂, rfl⟩))) hEq)

private lemma a0c6b_sameSide_collar_contra
    (k₁ k₂ : Qv.Q.S.κ) (j₁ : Fin (S1.C k₁).g) (j₂ : Fin (S1.C k₂).g)
    (hne : (⟨k₁, j₁⟩ : Σ k, Fin (S1.C k).g) ≠ ⟨k₂, j₂⟩)
    (hp₁ : S1.isParTorus k₁ j₁) (hp₂ : S1.isParTorus k₂ j₂)
    (hl : S1.parTorusLabel k₁ j₁ hp₁ = S1.parTorusLabel k₂ j₂ hp₂)
    (isB : Bool) (v₁₁ v₂₁ : ℝ) (hv₁ : |v₁₁| ≤ 1) (hv₂ : |v₂₁| ≤ 1)
    (hw1_eq : (if isB then -(8 * S1.parTorusAlpha k₁ j₁ hp₁) else 8 * S1.parTorusAlpha k₁ j₁ hp₁) +
        (if S1.parTorusSgn k₁ j₁ hp₁ then -S1.parTorusRho k₁ j₁ hp₁ else S1.parTorusRho k₁ j₁ hp₁) * v₁₁ =
      (if isB then -(8 * S1.parTorusAlpha k₂ j₂ hp₂) else 8 * S1.parTorusAlpha k₂ j₂ hp₂) +
        (if S1.parTorusSgn k₂ j₂ hp₂ then -S1.parTorusRho k₂ j₂ hp₂ else S1.parTorusRho k₂ j₂ hp₂) * v₂₁) :
    False := by
  have mkV (t : ℝ) (ht : |t| ≤ 1) : ‖(WithLp.toLp 2 ![(0 : ℝ), t] : Euc 2)‖ ≤ 1 := by
    have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), t] : Euc 2)‖ ^ 2 = t ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have h1 : t ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), t] : Euc 2)]
  let v₁ : ClosedD2 := ⟨WithLp.toLp 2 ![(0 : ℝ), v₁₁], mem_closedBall_zero_iff.mpr (mkV v₁₁ hv₁)⟩
  let v₂ : ClosedD2 := ⟨WithLp.toLp 2 ![(0 : ℝ), v₂₁], mem_closedBall_zero_iff.mpr (mkV v₂₁ hv₂)⟩
  let q₁ : attachingRegion := ⟨(⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩, v₁), basePointS1.2⟩
  let q₂ : attachingRegion := ⟨(⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩, v₂), basePointS1.2⟩
  have hanti : (1 / 16 : ℝ) ≤ ‖torusAntiE0 - torusBaseE0‖ ^ 2 := by
    have h0 : (torusAntiE0 - torusBaseE0) 0 = -2 := by simp [torusAntiE0, torusBaseE0]; norm_num
    have hsq := EuclideanSpace.norm_sq_eq (torusAntiE0 - torusBaseE0)
    rw [Fin.sum_univ_two, h0] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
    nlinarith [sq_nonneg ((torusAntiE0 - torusBaseE0) 1)]
  have hAmem (q : attachingRegion) (hq0 : (q.1.2 : Euc 2) 0 = 0) : torusBasisAMap q ∈ modelPuncturedTorus4D :=
    ⟨((⟨q.1.1.1, q.2⟩, ⟨torusAntiE0, by rw [mem_sphere_zero_iff_norm, norm_torusAntiE0]⟩),
      ⟨rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusBaseE0,
        by rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩),
      ⟨by change (1 / 16 : ℝ) ≤ _; nlinarith [sq_nonneg ‖q.1.1.1 - torusBaseE0‖], Set.mem_univ _⟩,
      by simp [torusBasisAMap, hq0, rotAngle2D_zero]⟩
  have hBmem (q : attachingRegion) (hq0 : (q.1.2 : Euc 2) 0 = 0) : torusBasisBMap q ∈ modelPuncturedTorus4D :=
    ⟨((⟨torusAntiE0, by rw [mem_sphere_zero_iff_norm, norm_torusAntiE0]⟩, ⟨q.1.1.1, q.2⟩),
      ⟨rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusAntiE0,
        by rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusAntiE0]⟩),
      ⟨by change (1 / 16 : ℝ) ≤ _; nlinarith [sq_nonneg ‖q.1.1.1 - torusBaseE0‖], Set.mem_univ _⟩,
      by simp [torusBasisBMap, hq0, rotAngle2D_zero]⟩
  cases hk₁ : S1.kind k₁ j₁ with
  | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk₁] at hp₁
  | parallelTorus l₁ sgn₁ α₁ ρ₁ hα₁ hρ₁0 hρ₁ hbasisA₁ hbasisB₁ =>
    cases hk₂ : S1.kind k₂ j₂ with
    | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk₂] at hp₂
    | parallelTorus l₂ sgn₂ α₂ ρ₂ hα₂ hρ₂0 hρ₂ hbasisA₂ hbasisB₂ =>
      obtain ⟨hl₁, hsgn₁, hαe₁, hρe₁⟩ := S1.parTorus_eq_of_kind k₁ j₁ hk₁ hp₁
      obtain ⟨hl₂, hsgn₂, hαe₂, hρe₂⟩ := S1.parTorus_eq_of_kind k₂ j₂ hk₂ hp₂
      have hl' : l₁ = l₂ := hl₁.symm.trans (hl.trans hl₂)
      subst hl'
      rw [hαe₁, hsgn₁, hρe₁, hαe₂, hsgn₂, hρe₂] at hw1_eq
      have hKill (z₁ z₂ : Euc4) (hz₁ : z₁ ∈ modelPuncturedTorus4D) (hz₂ : z₂ ∈ modelPuncturedTorus4D)
          (hpt : (S1.t k₁).torusMap j₁ z₁ = (S1.t k₂).torusMap j₂ z₂) : False := by
        by_cases hk : k₁ = k₂
        · subst hk
          have hj : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
          exact Set.disjoint_left.mp ((S1.t k₁).htor_pw hj) ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hpt.symm⟩
        · exact Set.disjoint_left.mp (S1.torus_pw_cross hk)
            (mem_iUnion.mpr ⟨j₁, z₁, hz₁, rfl⟩) (mem_iUnion.mpr ⟨j₂, z₂, hz₂, hpt.symm⟩)
      cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte] at hw1_eq
        let C := Qv.capSmooth l₁ (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l₁).symm))
        obtain ⟨u₁', w₁', hu₁, hw₁, _, _, hF₁⟩ := sub25BInj_parSubCap_framing_mem C sgn₁
          (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith : |8 * α₁| ≤ 1 / 2) hρ₁0 hρ₁ q₁.1
        obtain ⟨u₂', w₂', hu₂, hw₂, _, _, hF₂⟩ := sub25BInj_parSubCap_framing_mem C sgn₂
          (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith : |8 * α₂| ≤ 1 / 2) hρ₂0 hρ₂ q₂.1
        have hu_eq : u₁' = u₂' := Subtype.ext (hu₁.trans hu₂.symm)
        have hw_eq : w₁' = w₂' := Subtype.ext (by
          rw [hw₁, hw₂]; ext i; fin_cases i
          · simp [q₁, q₂, v₁, v₂]
          · simpa [q₁, q₂, v₁, v₂] using hw1_eq)
        exact hKill _ _ (hAmem q₁ (by simp [q₁, v₁])) (hAmem q₂ (by simp [q₂, v₂]))
          (by rw [hbasisA₁ q₁, hbasisA₂ q₂, hF₁, hF₂, hu_eq, hw_eq])
      · simp only [↓reduceIte] at hw1_eq
        let C := Qv.capSmooth l₁ (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l₁).symm))
        obtain ⟨u₁', w₁', hu₁, hw₁, _, _, hF₁⟩ := sub25BInj_parSubCap_framing_mem C sgn₁
          (by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith : |-(8 * α₁)| ≤ 1 / 2) hρ₁0 hρ₁ q₁.1
        obtain ⟨u₂', w₂', hu₂, hw₂, _, _, hF₂⟩ := sub25BInj_parSubCap_framing_mem C sgn₂
          (by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith : |-(8 * α₂)| ≤ 1 / 2) hρ₂0 hρ₂ q₂.1
        have hu_eq : u₁' = u₂' := Subtype.ext (hu₁.trans hu₂.symm)
        have hw_eq : w₁' = w₂' := Subtype.ext (by
          rw [hw₁, hw₂]; ext i; fin_cases i
          · simp [q₁, q₂, v₁, v₂]
          · simpa [q₁, q₂, v₁, v₂] using hw1_eq)
        exact hKill _ _ (hBmem q₁ (by simp [q₁, v₁])) (hBmem q₂ (by simp [q₂, v₂]))
          (by rw [hbasisB₁ q₁, hbasisB₂ q₂, hF₁, hF₂, hu_eq, hw_eq])

/-- **Theorem 2 (`swFinalA0C6_nativeCollar_pw`)**:
Native outer collars `(G.C x.1).disc.framing '' {p_h | G.r_col x.1 ≤ ‖p_h.1.1‖}` are pairwise
disjoint across all positive branches `x : SwFinalGroupFPosIdx Sel`. -/
theorem swFinalA0C6_nativeCollar_pw
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i, A0C6BCap R false i} {CB_ext : ∀ i, A0C6BCap R true i}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext) :
    Pairwise fun x₁ x₂ : SwFinalGroupFPosIdx Sel =>
      Disjoint ((G.C x₁.1).disc.framing '' {p_h : StandardHandle | G.r_col x₁.1 ≤ ‖p_h.1.1‖})
        ((G.C x₂.1).disc.framing '' {p_h : StandardHandle | G.r_col x₂.1 ≤ ‖p_h.1.1‖}) := by
  intro x₁ x₂ hne
  rw [Set.disjoint_left]; rintro _ ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, hEq⟩
  have h1 : (1 / 2 : ℝ) ≤ ‖(p₁.1 : Euc 2)‖ := (G.hr_col x₁.1).1.trans hp₁
  have h2 : (1 / 2 : ℝ) ≤ ‖(p₂.1 : Euc 2)‖ := (G.hr_col x₂.1).1.trans hp₂
  have hInitEq : (s2bInitCap sep x₁.1).disc.framing p₁ = (s2bInitCap sep x₂.1).disc.framing p₂ := by
    rw [← G.collar x₁.1 p₁ hp₁, ← G.collar x₂.1 p₂ hp₂]; exact hEq.symm
  have hParDelta (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hp : S1.isParTorus k j) :
      |8 * S1.parTorusAlpha k j hp| + S1.parTorusRho k j hp ≤
        oc.toF3S2.deltaInjA (S1.parTorusLabel k j hp) := by
    obtain ⟨hα0, _, hρα, h8ε, _⟩ := h04A.hClear.1.1.1 ⟨k, ⟨j, hp⟩⟩
    have hεA := h04A.hεA (S1.parTorusLabel k j hp)
    have hpos := oc.toF3S2.deltaInjA_pos (S1.parTorusLabel k j hp)
    rw [abs_of_pos (by linarith : (0 : ℝ) < 8 * S1.parTorusAlpha k j hp)] at h8ε ⊢
    linarith
  have hv1 (p : StandardHandle) : |(p.2 : Euc 2) 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.2.2)
  rcases x₁ with ⟨⟨k₁, ⟨j₁ | j₁, hpar₁⟩⟩, _⟩ <;> rcases x₂ with ⟨⟨k₂, ⟨j₂ | j₂, hpar₂⟩⟩, _⟩
  · let j₁' := j₁.cast (sep.hG_eq k₁); let j₂' := j₂.cast (sep.hG_eq k₂)
    let l₁ := S1.parTorusLabel k₁ j₁' hpar₁; let l₂ := S1.parTorusLabel k₂ j₂' hpar₂
    have hb₁ := S1.parTorus_bounds k₁ j₁' hpar₁; have hb₂ := S1.parTorus_bounds k₂ j₂' hpar₂
    obtain ⟨u₁', w₁', _, hw₁, hn₁, hwn₁, hF₁⟩ := sub25BInj_parSubCap_framing_mem (oc.toF3S2.clean.capA l₁)
      (S1.parTorusSgn k₁ j₁' hpar₁) (extra05E_abs_eight_le_half hb₁.1) hb₁.2.1 hb₁.2.2 p₁
    obtain ⟨u₂', w₂', _, hw₂, hn₂, hwn₂, hF₂⟩ := sub25BInj_parSubCap_framing_mem (oc.toF3S2.clean.capA l₂)
      (S1.parTorusSgn k₂ j₂' hpar₂) (extra05E_abs_eight_le_half hb₂.1) hb₂.2.1 hb₂.2.2 p₂
    change (sep.C_parA k₁ j₁ hpar₁).disc.framing p₁ = (sep.C_parA k₂ j₂ hpar₂).disc.framing p₂ at hInitEq
    rw [(sep.hCpar_collar k₁ j₁ hpar₁ p₁ h1).1, (sep.hCpar_collar k₂ j₂ hpar₂ p₂ h2).1, hF₁, hF₂] at hInitEq
    by_cases hll : l₁ = l₂
    · have hne' : (⟨k₁, j₁'⟩ : Σ k, Fin (S1.C k).g) ≠ ⟨k₂, j₂'⟩ := by
        intro h; apply hne
        have hk : k₁ = k₂ := congrArg Sigma.fst h; subst hk
        have hj : j₁ = j₂ := Fin.ext (by simpa [j₁', j₂'] using congrArg (fun z : Σ k, Fin (S1.C k).g => z.2.val) h)
        subst hj; rfl
      have hInjEq : (u₁', w₁') = (u₂', w₂') :=
        a0c6b_capA_inj_of_eq hll (by rw [hn₁]; exact h1) (by rw [hn₂]; exact h2)
          (by linarith [hwn₁, hParDelta k₁ j₁' hpar₁]) (by linarith [hwn₂, hParDelta k₂ j₂' hpar₂]) hInitEq
      have hw1_eq := congrArg (fun p : StandardHandle => (p.2 : Euc 2) 1) hInjEq
      dsimp only at hw1_eq; rw [hw₁, hw₂] at hw1_eq
      exact a0c6b_sameSide_collar_contra k₁ k₂ j₁' j₂' hne' hpar₁ hpar₂ hll false
        ((p₁.2 : Euc 2) 1) ((p₂.2 : Euc 2) 1) (hv1 p₁) (hv1 p₂) (by simpa using hw1_eq)
    · exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint hll)
        (oc.toF3S2.capA_outer_mem_imgBall l₁ (u₁', w₁') (by rw [hn₁]; exact h1))
        (hInitEq ▸ oc.toF3S2.capA_outer_mem_imgBall l₂ (u₂', w₂') (by rw [hn₂]; exact h2))
  · let j₁' := j₁.cast (sep.hG_eq k₁); let j₂' := j₂.cast (sep.hG_eq k₂)
    let l₁ := S1.parTorusLabel k₁ j₁' hpar₁; let l₂ := S1.parTorusLabel k₂ j₂' hpar₂
    have hb₁ := S1.parTorus_bounds k₁ j₁' hpar₁; have hb₂ := S1.parTorus_bounds k₂ j₂' hpar₂
    obtain ⟨u₁', w₁', _, _, hn₁, _, hF₁⟩ := sub25BInj_parSubCap_framing_mem (oc.toF3S2.clean.capA l₁)
      (S1.parTorusSgn k₁ j₁' hpar₁) (extra05E_abs_eight_le_half hb₁.1) hb₁.2.1 hb₁.2.2 p₁
    obtain ⟨u₂', w₂', _, _, hn₂, _, hF₂⟩ := sub25BInj_parSubCap_framing_mem (oc.toF3S2.clean.capB l₂)
      (S1.parTorusSgn k₂ j₂' hpar₂) (extra05E_abs_neg_eight_le_half hb₂.1) hb₂.2.1 hb₂.2.2 p₂
    change (sep.C_parA k₁ j₁ hpar₁).disc.framing p₁ = (sep.C_parB k₂ j₂ hpar₂).disc.framing p₂ at hInitEq
    rw [(sep.hCpar_collar k₁ j₁ hpar₁ p₁ h1).1, (sep.hCpar_collar k₂ j₂ hpar₂ p₂ h2).2, hF₁, hF₂] at hInitEq
    by_cases hll : l₁ = l₂
    · exact a0c6b_capA_disj_capB_of_eq hll (by change (1 / 2 : ℝ) ≤ ‖(u₁' : Euc 2)‖; rw [hn₁]; exact h1) hInitEq
    · exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint hll)
        (oc.toF3S2.capA_outer_mem_imgBall l₁ (u₁', w₁') (by rw [hn₁]; exact h1))
        (hInitEq ▸ swFinalA0C6_capB_outer_mem_imgBall oc l₂ (u₂', w₂') (by rw [hn₂]; exact h2))
  · let j₁' := j₁.cast (sep.hG_eq k₁); let j₂' := j₂.cast (sep.hG_eq k₂)
    let l₁ := S1.parTorusLabel k₁ j₁' hpar₁; let l₂ := S1.parTorusLabel k₂ j₂' hpar₂
    have hb₁ := S1.parTorus_bounds k₁ j₁' hpar₁; have hb₂ := S1.parTorus_bounds k₂ j₂' hpar₂
    obtain ⟨u₁', w₁', _, _, hn₁, _, hF₁⟩ := sub25BInj_parSubCap_framing_mem (oc.toF3S2.clean.capB l₁)
      (S1.parTorusSgn k₁ j₁' hpar₁) (extra05E_abs_neg_eight_le_half hb₁.1) hb₁.2.1 hb₁.2.2 p₁
    obtain ⟨u₂', w₂', _, _, hn₂, _, hF₂⟩ := sub25BInj_parSubCap_framing_mem (oc.toF3S2.clean.capA l₂)
      (S1.parTorusSgn k₂ j₂' hpar₂) (extra05E_abs_eight_le_half hb₂.1) hb₂.2.1 hb₂.2.2 p₂
    change (sep.C_parB k₁ j₁ hpar₁).disc.framing p₁ = (sep.C_parA k₂ j₂ hpar₂).disc.framing p₂ at hInitEq
    rw [(sep.hCpar_collar k₁ j₁ hpar₁ p₁ h1).2, (sep.hCpar_collar k₂ j₂ hpar₂ p₂ h2).1, hF₁, hF₂] at hInitEq
    by_cases hll : l₁ = l₂
    · exact a0c6b_capA_disj_capB_of_eq hll.symm (by change (1 / 2 : ℝ) ≤ ‖(u₂' : Euc 2)‖; rw [hn₂]; exact h2) hInitEq.symm
    · exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint hll)
        (swFinalA0C6_capB_outer_mem_imgBall oc l₁ (u₁', w₁') (by rw [hn₁]; exact h1))
        (hInitEq ▸ oc.toF3S2.capA_outer_mem_imgBall l₂ (u₂', w₂') (by rw [hn₂]; exact h2))
  · let j₁' := j₁.cast (sep.hG_eq k₁); let j₂' := j₂.cast (sep.hG_eq k₂)
    let l₁ := S1.parTorusLabel k₁ j₁' hpar₁; let l₂ := S1.parTorusLabel k₂ j₂' hpar₂
    have hb₁ := S1.parTorus_bounds k₁ j₁' hpar₁; have hb₂ := S1.parTorus_bounds k₂ j₂' hpar₂
    obtain ⟨u₁', w₁', _, hw₁, hn₁, _, hF₁⟩ := sub25BInj_parSubCap_framing_mem (oc.toF3S2.clean.capB l₁)
      (S1.parTorusSgn k₁ j₁' hpar₁) (extra05E_abs_neg_eight_le_half hb₁.1) hb₁.2.1 hb₁.2.2 p₁
    obtain ⟨u₂', w₂', _, hw₂, hn₂, _, hF₂⟩ := sub25BInj_parSubCap_framing_mem (oc.toF3S2.clean.capB l₂)
      (S1.parTorusSgn k₂ j₂' hpar₂) (extra05E_abs_neg_eight_le_half hb₂.1) hb₂.2.1 hb₂.2.2 p₂
    change (sep.C_parB k₁ j₁ hpar₁).disc.framing p₁ = (sep.C_parB k₂ j₂ hpar₂).disc.framing p₂ at hInitEq
    rw [(sep.hCpar_collar k₁ j₁ hpar₁ p₁ h1).2, (sep.hCpar_collar k₂ j₂ hpar₂ p₂ h2).2, hF₁, hF₂] at hInitEq
    by_cases hll : l₁ = l₂
    · have hne' : (⟨k₁, j₁'⟩ : Σ k, Fin (S1.C k).g) ≠ ⟨k₂, j₂'⟩ := by
        intro h; apply hne
        have hk : k₁ = k₂ := congrArg Sigma.fst h; subst hk
        have hj : j₁ = j₂ := Fin.ext (by simpa [j₁', j₂'] using congrArg (fun z : Σ k, Fin (S1.C k).g => z.2.val) h)
        subst hj; rfl
      have hInjEq : (u₁', w₁') = (u₂', w₂') :=
        a0c6b_capB_inj_of_eq hll (by rw [hn₁]; exact h1) (by rw [hn₂]; exact h2) hInitEq
      have hw1_eq := congrArg (fun p : StandardHandle => (p.2 : Euc 2) 1) hInjEq
      dsimp only at hw1_eq; rw [hw₁, hw₂] at hw1_eq
      exact a0c6b_sameSide_collar_contra k₁ k₂ j₁' j₂' hne' hpar₁ hpar₂ hll true
        ((p₁.2 : Euc 2) 1) ((p₂.2 : Euc 2) 1) (hv1 p₁) (hv1 p₂) (by simpa using hw1_eq)
    · exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint hll)
        (swFinalA0C6_capB_outer_mem_imgBall oc l₁ (u₁', w₁') (by rw [hn₁]; exact h1))
        (hInitEq ▸ swFinalA0C6_capB_outer_mem_imgBall oc l₂ (u₂', w₂') (by rw [hn₂]; exact h2))

end GroupA0C6B

#print axioms Poincare4DModern.Core.swFinalA0C6_nativeCollar_pw

end Poincare4DModern.Core
