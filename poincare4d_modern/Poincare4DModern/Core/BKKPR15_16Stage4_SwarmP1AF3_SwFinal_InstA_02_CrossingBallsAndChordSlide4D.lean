/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstA_01_A4A5ToInstAPack4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_10_SimultaneousAllCrossingsSpiralDockRouting4D

/-!
# Group A Slice `InstA_02`: Crossing Balls & `S_partner`-Preserving Chord Slide
All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section CrossingBallsAndChordSlide

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

/-- Unconditional crossing-ball radii `a` and collar radii `R_src` with core injectivity. -/
theorem swFinalInstA_crossingBalls_and_coreInj
    (Sel : Extra05EPunctureSelection G)
    (a_cap : S2BPuncIdx Sel → ℝ) (ha_cap : ∀ p, 0 < a_cap p) :
    ∃ (R_src : SwFinalGroupFPosIdx Sel → ℝ) (a : S2BPuncIdx Sel → ℝ),
      (∀ x, 0 < R_src x ∧ R_src x < G.r_col x.1 ∧ R_src x < 1) ∧
      (∀ p, 0 < a p ∧ a p ≤ a_cap p) ∧
      (∀ (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)),
        ‖(swFinalGroupF_puncEquiv Sel x i).1.1‖ + 2 * a ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩ < R_src x) ∧
      (∀ x : SwFinalGroupFPosIdx Sel, Pairwise fun i j : Fin (swFinalGroupF_n Sel x) =>
        Disjoint
          (Metric.ball (swFinalGroupF_puncEquiv Sel x i).1.1 (2 * a ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩))
          (Metric.ball (swFinalGroupF_puncEquiv Sel x j).1.1 (2 * a ⟨x.1, swFinalGroupF_puncEquiv Sel x j⟩))) ∧
      (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1 = p.1 →
        2 * a p < ‖p.2.1.1 - (Sel.partner p.1 p.2).2.1‖) ∧
      (∀ (p : S2BPuncIdx Sel) (u : ClosedD2),
        a p / 2 ≤ ‖u.1 - p.2.1.1‖ → ‖u.1 - p.2.1.1‖ ≤ a p →
        (G.C p.1).disc.core u ≠ (G.C (Sel.partner p.1 p.2).1).disc.core (Sel.partner p.1 p.2).2) ∧
      (∀ x : SwFinalGroupFPosIdx Sel, Set.InjOn (G.C x.1).disc.core
        {u : ClosedD2 | ∀ i : Fin (swFinalGroupF_n Sel x),
          a ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩ / 2 ≤ ‖u.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖}) ∧
      (∀ (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)), Set.InjOn (G.C x.1).disc.core
        {u : ClosedD2 | ‖u.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ ≤
          a ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩}) ∧
      Pairwise (Disjoint on fun x : SwFinalGroupFPosIdx Sel =>
        (G.C x.1).disc.core '' {u : ClosedD2 | ∀ i : Fin (swFinalGroupF_n Sel x),
          a ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩ / 2 ≤ ‖u.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖}) ∧
      (∀ x : SwFinalGroupFPosIdx Sel, Disjoint
        ((G.C x.1).disc.core '' {u : ClosedD2 | ∀ i : Fin (swFinalGroupF_n Sel x),
          a ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩ / 2 ≤ ‖u.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖})
        (swFinalZeroCores G Sel)) := by
  classical
  let a_eff (p : S2BPuncIdx Sel) : ℝ :=
    min (a_cap p) (if (Sel.partner p.1 p.2).1 = p.1 then ‖p.2.1.1 - (Sel.partner p.1 p.2).2.1‖ / 4 else 1)
  have ha_eff_pos (p : S2BPuncIdx Sel) : 0 < a_eff p := by
    refine lt_min (ha_cap p) ?_
    split_ifs with h
    · have hne : p.2.1 ≠ (Sel.partner p.1 p.2).2 := fun heq =>
        Sel.partner_ne p.1 p.2 (Prod.ext h.symm heq)
      have hsub : p.2.1.1 - (Sel.partner p.1 p.2).2.1 ≠ 0 :=
        sub_ne_zero.mpr (fun heq => hne (Subtype.ext heq))
      exact div_pos (norm_pos_iff.mpr hsub) (by norm_num)
    · exact zero_lt_one
  obtain ⟨R_src, a_x, hR, ha_x, hsep_x, _⟩ :=
    swFinalInstA01_crossingBalls_and_germCollar Sel
      (fun x i => a_eff ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩)
      (fun x i => ha_eff_pos _)
  let posOf (p : S2BPuncIdx Sel) : SwFinalGroupFPosIdx Sel :=
    ⟨p.1, Finset.Nonempty.ne_empty ⟨p.2.1, p.2.2⟩⟩
  let a (p : S2BPuncIdx Sel) : ℝ :=
    a_x (posOf p) ((swFinalGroupF_puncEquiv Sel (posOf p)).symm p.2)
  have ha_eq (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) :
      a ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩ = a_x x i := by
    rcases x with ⟨xk, hne⟩; dsimp only [a, posOf]; simp
  have ha_pos (p : S2BPuncIdx Sel) : 0 < a p :=
    (ha_x (posOf p) ((swFinalGroupF_puncEquiv Sel (posOf p)).symm p.2)).1
  have ha_le_eff (p : S2BPuncIdx Sel) : a p ≤ a_eff p := by
    have h := (ha_x (posOf p) ((swFinalGroupF_puncEquiv Sel (posOf p)).symm p.2)).2.1
    simpa [a, posOf] using h
  have hSelf (p : S2BPuncIdx Sel) (hself : (Sel.partner p.1 p.2).1 = p.1) :
      2 * a p < ‖p.2.1.1 - (Sel.partner p.1 p.2).2.1‖ := by
    have h1 : a p ≤ ‖p.2.1.1 - (Sel.partner p.1 p.2).2.1‖ / 4 := by
      have := (ha_le_eff p).trans (min_le_right _ _)
      simpa [hself] using this
    linarith [ha_pos p]
  have hNotP (x : SwFinalGroupFPosIdx Sel) (u : ClosedD2)
      (hu : ∀ i : Fin (swFinalGroupF_n Sel x),
        a ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩ / 2 ≤ ‖u.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖) :
      u ∉ Sel.P x.1 := by
    intro hmem
    let i := (swFinalGroupF_puncEquiv Sel x).symm ⟨u, hmem⟩
    have hi := hu i
    have hval : (swFinalGroupF_puncEquiv Sel x i).1 = u := by simp [i]
    rw [hval, sub_self, norm_zero] at hi
    linarith [ha_pos ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩]
  refine ⟨R_src, a, hR, fun p => ⟨ha_pos p, (ha_le_eff p).trans (min_le_left _ _)⟩,
    fun x i => by rw [ha_eq]; exact (ha_x x i).2.2.1,
    fun x i j hij => by dsimp only; rw [ha_eq, ha_eq]; exact hsep_x x hij,
    hSelf, ?_, ?_, ?_, ?_, ?_⟩
  · intro p u hlo hhi hEq
    rcases Sel.partner_unique p.1 p.2 p.1 u hEq.symm with h1 | h2
    · have hu_eq : u = p.2.1 := (Prod.mk.inj h1).2
      rw [hu_eq, sub_self, norm_zero] at hlo; linarith [ha_pos p]
    · have hself : (Sel.partner p.1 p.2).1 = p.1 := (Prod.mk.inj h2).1.symm
      have hu_eq : u = (Sel.partner p.1 p.2).2 := (Prod.mk.inj h2).2
      have hlt := hSelf p hself
      rw [hu_eq, norm_sub_rev] at hhi; linarith [ha_pos p]
  · intro x u₁ hu₁ u₂ hu₂ hEq; by_contra hne
    exact Sel.self_inj_off_P x.1 u₁ u₂ (hNotP x u₁ hu₁) (hNotP x u₂ hu₂) hne hEq
  · intro x i u₁ hu₁ u₂ hu₂ hEq; by_contra hne
    let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
    have hOne (u v : ClosedD2) (hu_in : ‖u.1 - p.2.1.1‖ ≤ a p) (hv_in : ‖v.1 - p.2.1.1‖ ≤ a p)
        (huP : u ∈ Sel.P x.1) (huv : u ≠ v) (hcore : (G.C x.1).disc.core u = (G.C x.1).disc.core v) : False := by
      let j := (swFinalGroupF_puncEquiv Sel x).symm ⟨u, huP⟩
      have hju : (swFinalGroupF_puncEquiv Sel x j).1 = u := by simp [j]
      have hji : j = i := by
        by_contra hne_ji
        have hdisj := hsep_x x hne_ji; dsimp only at hdisj
        rw [← ha_eq x j, ← ha_eq x i] at hdisj
        exact Set.disjoint_left.mp hdisj
          (Metric.mem_ball.mpr (by rw [hju, dist_self]; linarith [ha_pos ⟨x.1, swFinalGroupF_puncEquiv Sel x j⟩]))
          (Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith [ha_pos p]))
      have hu_eq : u = p.2.1 := by rw [← hju, hji]
      have hhit : (G.C (Sel.partner p.1 p.2).1).disc.core (Sel.partner p.1 p.2).2 = (G.C x.1).disc.core v := by
        rw [← Sel.partner_hit p.1 p.2, ← hu_eq]; exact hcore
      rcases Sel.partner_unique p.1 p.2 x.1 v hhit with h1 | h2
      · exact huv (hu_eq.trans (Prod.mk.inj h1).2.symm)
      · have hself : (Sel.partner p.1 p.2).1 = p.1 := (Prod.mk.inj h2).1.symm
        have hv_eq : v = (Sel.partner p.1 p.2).2 := (Prod.mk.inj h2).2
        have hlt := hSelf p hself
        rw [hv_eq, norm_sub_rev] at hv_in; linarith [ha_pos p]
    by_cases h1 : u₁ ∈ Sel.P x.1
    · exact hOne u₁ u₂ hu₁ hu₂ h1 hne hEq
    · by_cases h2 : u₂ ∈ Sel.P x.1
      · exact hOne u₂ u₁ hu₂ hu₁ h2 (Ne.symm hne) hEq.symm
      · exact Sel.self_inj_off_P x.1 u₁ u₂ h1 h2 hne hEq
  · intro x y hxy; dsimp only [Function.onFun]; rw [Set.disjoint_left]
    rintro _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, hEq⟩
    exact Sel.pair_disj_off_P x.1 y.1 (fun h => hxy (Subtype.ext h)) u₁ u₂
      (hNotP x u₁ hu₁) (hNotP y u₂ hu₂) hEq.symm
  · intro x; rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hZ
    obtain ⟨y, v, hv⟩ := Set.mem_iUnion.mp hZ
    have hxy : x.1 ≠ y.1 := fun h => x.2 (h ▸ y.2)
    have hvP : v ∉ Sel.P y.1 := by rw [y.2]; exact Finset.notMem_empty v
    exact Sel.pair_disj_off_P x.1 y.1 hxy u v (hNotP x u hu) hvP hv.symm

lemma swFinalInstA_spiralMap_cont (r₀ r₁ α₀ θ₁ : ℝ) :
    Continuous (sub24Seal10SpiralMap r₀ r₁ α₀ θ₁) := by
  have hcoord (i : Fin 4) : Continuous (fun z : Euc4 => z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hrot : Continuous (fun z : Euc4 => rotAngle2D (α₀ + z 0 * (θ₁ - α₀) + z 1) torusBaseE0) := by
    have hEq : (fun z : Euc4 => rotAngle2D (α₀ + z 0 * (θ₁ - α₀) + z 1) torusBaseE0) = fun z =>
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos (α₀ + z 0 * (θ₁ - α₀) + z 1),
          Real.sin (α₀ + z 0 * (θ₁ - α₀) + z 1)] := by
      funext z; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
    rw [hEq]
    have hα : Continuous (fun z : Euc4 => α₀ + z 0 * (θ₁ - α₀) + z 1) :=
      (continuous_const.add ((hcoord 0).mul continuous_const)).add (hcoord 1)
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i => by
        fin_cases i
        · exact Real.continuous_cos.comp hα
        · exact Real.continuous_sin.comp hα)
  unfold sub24Seal10SpiralMap
  exact euc2ProdToEuc4CLM.continuous.comp
    (((continuous_const.add ((hcoord 0).mul continuous_const)).smul hrot).prodMk euc4SndCLM.continuous)

lemma swFinalInstA_isCompact_box (a b r_s r_out : ℝ) :
    IsCompact {z : Euc4 | z 0 ∈ Set.Icc a b ∧ z 1 ∈ Set.Icc (-r_s) r_s ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ r_out} := by
  let S_p : Set (Euc 2 × Euc 2) :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm '' Set.pi Set.univ (fun i : Fin 2 =>
      match i with | ⟨0, _⟩ => Set.Icc a b | ⟨1, _⟩ => Set.Icc (-r_s) r_s)) ×ˢ
    Metric.closedBall (0 : Euc 2) r_out
  have hEq : {z : Euc4 | z 0 ∈ Set.Icc a b ∧ z 1 ∈ Set.Icc (-r_s) r_s ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ r_out} =
      euc2ProdToEuc4 '' S_p := by
    ext z; constructor
    · rintro ⟨h0, h1, hw⟩
      refine ⟨euc4ToEuc2Prod z, ⟨⟨fun i => (euc4ToEuc2Prod z).1 i, fun i _ => ?_, by ext i; rfl⟩,
        mem_closedBall_zero_iff.mpr hw⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      fin_cases i
      · exact h0
      · exact h1
    · rintro ⟨⟨u, w⟩, ⟨⟨v, hv, rfl⟩, hw⟩, rfl⟩
      exact ⟨hv 0 (mem_univ _), hv 1 (mem_univ _),
        by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp hw⟩
  rw [hEq]
  exact (((isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc).image
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous).prod (isCompact_closedBall _ _)).image
      euc2ProdToEuc4CLM.continuous

lemma swFinalInstA_rotBase_ne_of_lt {θ₁ θ₂ : ℝ} (h0 : 0 < θ₂ - θ₁) (h2pi : θ₂ - θ₁ < 2 * Real.pi) :
    rotAngle2D θ₁ torusBaseE0 ≠ rotAngle2D θ₂ torusBaseE0 := by
  intro hEq
  have hdiff : rotAngle2D (θ₂ - θ₁) torusBaseE0 = torusBaseE0 := by
    have h1 : rotAngle2D (-θ₁) (rotAngle2D θ₂ torusBaseE0) = rotAngle2D (-θ₁) (rotAngle2D θ₁ torusBaseE0) :=
      congrArg (rotAngle2D (-θ₁)) hEq.symm
    have hadd (a b : ℝ) : rotAngle2D a (rotAngle2D b torusBaseE0) = rotAngle2D (a + b) torusBaseE0 := by
      ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, Real.cos_add, Real.sin_add]
    rw [hadd, hadd, neg_add_cancel] at h1
    have h0' : rotAngle2D 0 torusBaseE0 = torusBaseE0 := by ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
    rw [h0', show -θ₁ + θ₂ = θ₂ - θ₁ by ring] at h1; exact h1
  have hcos : Real.cos (θ₂ - θ₁) = 1 := by
    simpa [rotAngle2D, torusBaseE0] using congrArg (fun u : Euc 2 => u 0) hdiff
  rcases le_or_gt (θ₂ - θ₁) Real.pi with hle | hgt
  · have hEq0 := Real.strictAntiOn_cos.injOn ⟨h0.le, hle⟩ ⟨le_rfl, Real.pi_pos.le⟩ (hcos.trans Real.cos_zero.symm)
    linarith
  · have hEq0 := Real.strictAntiOn_cos.injOn (x₁ := 2 * Real.pi - (θ₂ - θ₁)) (x₂ := 0)
        ⟨by linarith, by linarith⟩ ⟨le_rfl, Real.pi_pos.le⟩
        (by rw [Real.cos_two_pi_sub, hcos, Real.cos_zero])
    linarith

lemma swFinalInstA_box_sub_thickening {L ε r_box : ℝ} (hL : 0 < L) (hr0 : 0 < r_box) (hle : 4 * r_box ≤ ε / 2) :
    {z : Euc4 | z 0 ∈ Set.Icc (0 - r_box - r_box) (L + r_box + r_box) ∧
      z 1 ∈ Set.Icc (-r_box) r_box ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ r_box} ⊆
      Metric.thickening ε {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) L ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0} := by
  intro z hz
  let s_cl : ℝ := max 0 (min L (z 0))
  have hscl : s_cl ∈ Set.Icc (0 : ℝ) L := ⟨le_max_left _ _, max_le hL.le (min_le_left _ _)⟩
  have hdz0 : |z 0 - s_cl| ≤ 2 * r_box := by
    by_cases h0 : z 0 ≤ 0
    · have hs0 : s_cl = 0 := le_antisymm (max_le le_rfl ((min_le_right _ _).trans h0)) (le_max_left _ _)
      rw [hs0]; exact abs_le.mpr ⟨by linarith [hz.1.1], by linarith⟩
    · by_cases h1 : z 0 ≤ L
      · have hsz : s_cl = z 0 := le_antisymm (max_le (by linarith) (min_le_right _ _))
          (le_max_of_le_right (le_min h1 le_rfl))
        rw [hsz, sub_self, abs_zero]; linarith
      · have hsr : s_cl = L := le_antisymm (max_le hL.le (min_le_left _ _))
          (le_max_of_le_right (le_min le_rfl (le_of_not_ge h1)))
        rw [hsr]; exact abs_le.mpr ⟨by linarith, by linarith [hz.1.2]⟩
  refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![s_cl, 0, 0, 0], ⟨hscl, rfl, rfl, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖z - WithLp.toLp 2 ![s_cl, 0, 0, 0]‖ ^ 2 =
      (z 0 - s_cl) ^ 2 + (z 1) ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      sub_zero, Real.norm_eq_abs, sq_abs, euc4ToEuc2Prod, mkEuc2]; ring
  have h0sq : (z 0 - s_cl) ^ 2 ≤ (2 * r_box) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0 - s_cl)]
  have h1sq : (z 1) ^ 2 ≤ r_box ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), abs_le.mpr hz.2.1]
  have h2sq : ‖(euc4ToEuc2Prod z).2‖ ^ 2 ≤ r_box ^ 2 := by nlinarith [norm_nonneg (euc4ToEuc2Prod z).2, hz.2.2]
  nlinarith [norm_nonneg (z - WithLp.toLp 2 ![s_cl, 0, 0, 0])]

/-- Per-crossing `S_partner`-preserving chord slide via `SwFinal_GroupA3`. -/
theorem swFinalInstA_chordSlide_preserves_Spartner
    (Sel : Extra05EPunctureSelection G)
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (v₀ : ClosedD2) (d : Euc 2) (hd : ‖d‖ = 1) {t_max s_ring : ℝ}
    (ht0 : 0 < t_max) (hs0 : 0 < s_ring)
    (a_y : Sel.P y → ℝ) (hay0 : ∀ q, 0 < a_y q)
    (hch_lt1 : ∀ s ∈ Set.Icc (0 : ℝ) s_ring, ‖v₀.1 + (s * t_max) • d‖ < 1)
    (hChClearP : ∀ (q : Sel.P y) (s : ℝ), s ∈ Set.Icc (0 : ℝ) s_ring →
      a_y q < ‖q.1.1 - (v₀.1 + (s * t_max) • d)‖)
    (hInjK : Set.InjOn ((G.C y).disc.extMap ∘ (swAlphaBody05_affineStrip4D v₀.1 d hd ht0).toEquiv)
      {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) s_ring ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0})
    (V_room : Set M) (hV_open : IsOpen V_room)
    (hK_in_V : ((G.C y).disc.extMap ∘ (swAlphaBody05_affineStrip4D v₀.1 d hd ht0).toEquiv) ''
      {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) s_ring ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0} ⊆ V_room) :
    let S_partner : Set M := (G.C y).disc.core '' {v : ClosedD2 | ∀ q : Sel.P y, a_y q / 2 ≤ ‖v.1 - q.1.1‖}
    ∃ (B_ch : Set M) (Φ_ch : SmoothDiffeo4D M) (δ_ch : ℝ),
      IsCompact B_ch ∧ B_ch ⊆ V_room ∧ B_ch ⊆ Set.range (G.C y).disc.framing ∧
      (∀ x : M, x ∉ B_ch → Φ_ch x = x) ∧ MapsTo Φ_ch B_ch B_ch ∧
      (∀ x : M, Φ_ch x ∈ S_partner ↔ x ∈ S_partner) ∧
      0 < δ_ch ∧
      (∀ w : Euc 2, ‖w‖ ≤ δ_ch →
        Φ_ch ((G.C y).disc.extMap (euc2ProdToEuc4 (v₀.1, w))) =
          (G.C y).disc.extMap (euc2ProdToEuc4 (v₀.1 + (s_ring * t_max) • d, w))) := by
  classical
  intro S_partner
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let Ψ_ch : SmoothEucDiffeo 4 := swAlphaBody05_affineStrip4D v₀.1 d hd ht0
  let Φ_ch_chart : Euc4 → M := (G.C y).disc.extMap ∘ Ψ_ch.toEquiv
  have hΦch_cont : Continuous Φ_ch_chart :=
    (G.C y).disc.contMDiff_extMap.continuous.comp Ψ_ch.contDiff_toFun.continuous
  let K_dom : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) s_ring ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}
  have hK_eq : K_dom = (fun s : ℝ => WithLp.toLp 2 ![s, 0, 0, 0]) '' Set.Icc 0 s_ring := by
    ext z; constructor
    · rintro ⟨h0, h1, h2, h3⟩; refine ⟨z 0, h0, ?_⟩; ext i; fin_cases i <;> simp [h1, h2, h3]
    · rintro ⟨s, hs, rfl⟩; exact ⟨hs, rfl, rfl, rfl⟩
  have haxis_cont : Continuous (fun s : ℝ => (WithLp.toLp 2 ![s, 0, 0, 0] : Euc4)) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
      (continuous_pi fun i => by
        fin_cases i
        · exact continuous_id
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const)
  have hK_cpt : IsCompact K_dom := by rw [hK_eq]; exact isCompact_Icc.image haxis_cont
  let chPt (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) s_ring) : ClosedD2 :=
    ⟨v₀.1 + (s * t_max) • d, mem_closedBall_zero_iff.mpr (hch_lt1 s hs).le⟩
  have hΦ_axis (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) s_ring) :
      Φ_ch_chart (WithLp.toLp 2 ![s, 0, 0, 0]) = (G.C y).disc.core (chPt s hs) := by
    dsimp only [Φ_ch_chart, Function.comp_def]
    rw [swAlphaBody05_affineStrip4D_axis v₀.1 d hd ht0 s]
    exact (G.C y).disc.extMap_eq (chPt s hs, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hch_notP (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) s_ring) : chPt s hs ∉ Sel.P y := fun hmem => by
    have hlt := hChClearP ⟨chPt s hs, hmem⟩ s hs
    change a_y ⟨chPt s hs, hmem⟩ < ‖(v₀.1 + (s * t_max) • d) - (v₀.1 + (s * t_max) • d)‖ at hlt
    rw [sub_self, norm_zero] at hlt; linarith [hay0 ⟨chPt s hs, hmem⟩]
  obtain ⟨U_bij, hUbij_open, hUbij_sub, hUbij⟩ := (G.C y).exists_open_bij_nhds
  let U_disc4 : Set Euc4 := {w : Euc4 | ‖euc4FstCLM w‖ < 1 ∧ ‖euc4SndCLM w‖ < 1}
  have hUdisc4_open : IsOpen U_disc4 :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hUdisc4_sub_fr : ∀ w ∈ U_disc4, (G.C y).disc.extMap w ∈ Set.range (G.C y).disc.framing := fun w hw => by
    let q : StandardHandle :=
      (⟨euc4FstCLM w, mem_closedBall_zero_iff.mpr hw.1.le⟩, ⟨euc4SndCLM w, mem_closedBall_zero_iff.mpr hw.2.le⟩)
    refine ⟨q, ?_⟩; rw [← (G.C y).disc.extMap_eq]; exact congrArg _ (euc2ProdToEuc4_euc4ToEuc2Prod w)
  let U_clearP : Set Euc4 := ⋂ q : Sel.P y, {w : Euc4 | a_y q / 2 < ‖euc4FstCLM w - q.1.1‖}
  have hUclearP_open : IsOpen U_clearP := isOpen_iInter_of_finite fun q =>
    isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm
  let U_pre : Set Euc4 := (Ψ_ch.toEquiv ⁻¹' (U_bij ∩ U_disc4 ∩ U_clearP)) ∩ (Φ_ch_chart ⁻¹' V_room)
  have hU_open : IsOpen U_pre :=
    (((hUbij_open.inter hUdisc4_open).inter hUclearP_open).preimage Ψ_ch.contDiff_toFun.continuous).inter
      (hV_open.preimage hΦch_cont)
  have hK_sub_U : K_dom ⊆ U_pre := fun z hz => by
    rw [hK_eq] at hz; rcases hz with ⟨s, hs, rfl⟩
    have hψ := swAlphaBody05_affineStrip4D_axis v₀.1 d hd ht0 s
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, hK_in_V ⟨_, ⟨hs, rfl, rfl, rfl⟩, rfl⟩⟩
    · change Ψ_ch.toEquiv _ ∈ U_bij; rw [hψ]
      exact hUbij_sub ⟨(chPt s hs, ⟨0, mem_closedBall_self zero_le_one⟩), trivial, rfl⟩
    · change Ψ_ch.toEquiv _ ∈ U_disc4; rw [hψ]; refine ⟨?_, ?_⟩
      · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (v₀.1 + (s * t_max) • d, 0))).1‖ < 1
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hch_lt1 s hs
      · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (v₀.1 + (s * t_max) • d, 0))).2‖ < 1
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; exact zero_lt_one
    · change Ψ_ch.toEquiv _ ∈ U_clearP; rw [hψ]; refine Set.mem_iInter.mpr fun q => ?_
      change a_y q / 2 < ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (v₀.1 + (s * t_max) • d, 0))).1 - q.1.1‖
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_sub_rev]; linarith [hChClearP q s hs, hay0 q]
  have hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_ch_chart U_pre :=
    ((G.C y).disc.contMDiff_extMap.contMDiffOn (s := Set.univ)).comp
      Ψ_ch.contDiff_toFun.contMDiff.contMDiffOn (fun _ _ => Set.mem_univ _)
  have hΦ_bij : ∀ z ∈ U_pre, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_ch_chart z) ∘ Φ_ch_chart) z) := fun z hz => by
    let c := chartAt Euc4 (Φ_ch_chart z)
    have hD1 : DifferentiableAt ℝ (c ∘ (G.C y).disc.extMap) (Ψ_ch.toEquiv z) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (Ψ_ch.toEquiv z)
          ((G.C y).disc.contMDiff_extMap.contMDiffAt))).differentiableAt (by simp)
    have hD2 : DifferentiableAt ℝ Ψ_ch.toEquiv z := (Ψ_ch.contDiff_toFun.differentiable (by simp)) z
    change Function.Bijective (fderiv ℝ ((c ∘ (G.C y).disc.extMap) ∘ Ψ_ch.toEquiv) z)
    rw [fderiv_comp z hD1 hD2]; exact (hUbij (Ψ_ch.toEquiv z) hz.1.1.1).comp (Ψ_ch.bijective_fderiv z)
  obtain ⟨ε_ch, hεch0, hεch_sub, hεch_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hU_open hK_cpt hK_sub_U hΦ_cd hΦ_bij hInjK
  let f_ch2 : Euc 2 → Euc4 := fun u => Ψ_ch.toEquiv.symm (euc2ProdToEuc4 (u, 0))
  have hfch2_cont : Continuous f_ch2 :=
    Ψ_ch.contDiff_invFun.continuous.comp (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
  have hΨ_snd : ∀ z : Euc4, euc4SndCLM (Ψ_ch.toEquiv z) = euc4SndCLM z := fun z => by ext k; fin_cases k <;> rfl
  let far_ch : Set ClosedD2 :=
    {v : ClosedD2 | (∀ q : Sel.P y, a_y q / 2 ≤ ‖v.1 - q.1.1‖) ∧ f_ch2 v.1 ∉ Metric.thickening ε_ch K_dom}
  have hfar_cl : IsClosed ((G.C y).disc.core '' far_ch) := by
    have h1 : IsClosed {v : ClosedD2 | ∀ q : Sel.P y, a_y q / 2 ≤ ‖v.1 - q.1.1‖} := by
      rw [show {v : ClosedD2 | ∀ q : Sel.P y, a_y q / 2 ≤ ‖v.1 - q.1.1‖} =
        ⋂ q : Sel.P y, {v : ClosedD2 | a_y q / 2 ≤ ‖v.1 - q.1.1‖} by ext v; simp]
      exact isClosed_iInter fun q => isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)
    exact ((h1.inter (Metric.isOpen_thickening.preimage (hfch2_cont.comp continuous_subtype_val)).isClosed_compl).isCompact.image
      (G.C y).disc.core.continuous).isClosed
  have hK_disj_far : K_dom ⊆ Metric.thickening ε_ch K_dom ∩ (Φ_ch_chart ⁻¹' ((G.C y).disc.core '' far_ch)ᶜ) := by
    intro z hz; refine ⟨Metric.self_subset_thickening hεch0 _ hz, ?_⟩
    rw [hK_eq] at hz; rcases hz with ⟨s, hs, rfl⟩; rintro ⟨v, ⟨hvP, hvNot⟩, hvEq⟩
    rw [hΦ_axis s hs] at hvEq
    have hv_notP : v ∉ Sel.P y := fun hmem => by
      have h := hvP ⟨v, hmem⟩; rw [sub_self, norm_zero] at h; linarith [hay0 ⟨v, hmem⟩]
    have hveq : v = chPt s hs := by
      by_contra hne; exact Sel.self_inj_off_P y v (chPt s hs) hv_notP (hch_notP s hs) hne hvEq
    apply hvNot; rw [hveq]
    have hfeq : f_ch2 (chPt s hs).1 = WithLp.toLp 2 ![s, 0, 0, 0] := by
      dsimp only [f_ch2]; rw [← swAlphaBody05_affineStrip4D_axis v₀.1 d hd ht0 s]; exact Ψ_ch.toEquiv.symm_apply_apply _
    rw [hfeq]; exact Metric.self_subset_thickening hεch0 _ ⟨hs, rfl, rfl, rfl⟩
  obtain ⟨ε_ch2, hεch2_pos, hεch2_sub⟩ := hK_cpt.exists_thickening_subset_open
    (Metric.isOpen_thickening.inter (hfar_cl.isOpen_compl.preimage hΦch_cont)) hK_disj_far
  let r_box : ℝ := min (min (ε_ch2 / 8) (ε_ch / 8)) (s_ring / 4)
  have hr0 : 0 < r_box := lt_min (lt_min (by positivity) (by positivity)) (by linarith)
  have hr_le : r_box ≤ ε_ch2 / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hBox_sub2 := swFinalInstA_box_sub_thickening (ε := ε_ch2) hs0 hr0 (by linarith)
  have hBox_sub : {z : Euc4 | z 0 ∈ Set.Icc (0 - r_box - r_box) (s_ring + r_box + r_box) ∧
      z 1 ∈ Set.Icc (-r_box) r_box ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ r_box} ⊆ Metric.thickening ε_ch K_dom :=
    fun z hz => (hεch2_sub (hBox_sub2 hz)).1
  obtain ⟨Φ_ch, hΦ_out, hΦ_maps, hΦ_act, _, hΦ_Score⟩ :=
    swFinalGroupA3_guidedTube_slide_preserves_w0 Metric.isOpen_thickening
      (hΦ_cd.mono hεch_sub) (fun z hz => hΦ_bij z (hεch_sub hz)) hεch_inj
      hs0 hr0 hr0 hr0 (half_pos hr0) (half_lt_self hr0) hBox_sub
  let K_box : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Icc (0 - r_box - r_box) (s_ring + r_box + r_box) ∧
    z 1 ∈ Set.Icc (-r_box) r_box ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ r_box}
  let boxOpen : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Ioo (0 - r_box - r_box) (s_ring + r_box + r_box) ∧
    z 1 ∈ Set.Ioo (-r_box) r_box ∧ ‖(euc4ToEuc2Prod z).2‖ < r_box}
  have hbo_sub : boxOpen ⊆ K_box := fun _ hz => ⟨Set.Ioo_subset_Icc_self hz.1, Set.Ioo_subset_Icc_self hz.2.1, hz.2.2.le⟩
  refine ⟨Φ_ch_chart '' K_box, Φ_ch, r_box / 2,
    (swFinalInstA_isCompact_box _ _ _ _).image hΦch_cont,
    by rintro _ ⟨z, hz, rfl⟩; exact (hεch_sub (hBox_sub hz)).2,
    by rintro _ ⟨z, hz, rfl⟩; exact hUdisc4_sub_fr _ (hεch_sub (hBox_sub hz)).1.1.2,
    fun x hx => hΦ_out x fun hm => hx (Set.image_mono hbo_sub hm),
    fun x hx => by by_cases hbo : x ∈ Φ_ch_chart '' boxOpen; exact Set.image_mono hbo_sub (hΦ_maps hbo); rw [hΦ_out x hbo]; exact hx,
    ?_, half_pos hr0, ?_⟩
  · refine hΦ_Score S_partner fun z hzK => ?_
    have hzU := hεch_sub (hBox_sub hzK)
    constructor
    · rintro ⟨v, hvP, hvEq⟩
      have hnotFar : Φ_ch_chart z ∉ (G.C y).disc.core '' far_ch := (hεch2_sub (hBox_sub2 hzK)).2
      have hvIn : f_ch2 v.1 ∈ Metric.thickening ε_ch K_dom := by
        by_contra hnot; exact hnotFar ⟨v, ⟨hvP, hnot⟩, hvEq⟩
      have hfvEq : Φ_ch_chart (f_ch2 v.1) = Φ_ch_chart z := by
        dsimp only [Φ_ch_chart, f_ch2, Function.comp_def]; rw [Ψ_ch.toEquiv.apply_symm_apply]
        change (G.C y).disc.extMap (handleToEuc4 (v, ⟨0, mem_closedBall_self zero_le_one⟩)) = _
        rw [(G.C y).disc.extMap_eq]; exact hvEq
      have hzeq : f_ch2 v.1 = z := hεch_inj hvIn (hBox_sub hzK) hfvEq
      have hsnd0 : euc4SndCLM z = 0 := by
        rw [← hzeq, ← hΨ_snd (f_ch2 v.1)]; dsimp only [f_ch2]; rw [Ψ_ch.toEquiv.apply_symm_apply]
        ext k; fin_cases k <;> rfl
      exact ⟨congrArg (fun u : Euc 2 => u 0) hsnd0, congrArg (fun u : Euc 2 => u 1) hsnd0⟩
    · rintro ⟨h2, h3⟩
      have hsnd0 : euc4SndCLM (Ψ_ch.toEquiv z) = 0 := by
        rw [hΨ_snd z]; ext k
        fin_cases k
        · exact h2
        · exact h3
      let u_z : ClosedD2 := ⟨euc4FstCLM (Ψ_ch.toEquiv z), mem_closedBall_zero_iff.mpr hzU.1.1.2.1.le⟩
      refine ⟨u_z, fun q => (Set.mem_iInter.mp hzU.1.2 q).le, ?_⟩
      change (G.C y).disc.framing (u_z, ⟨0, mem_closedBall_self zero_le_one⟩) = _
      rw [← (G.C y).disc.extMap_eq]; dsimp only [Φ_ch_chart, Function.comp_def]
      congr 1; ext k; fin_cases k
      · rfl
      · rfl
      · change (0 : ℝ) = (Ψ_ch.toEquiv z) 2; exact (congrArg (fun u : Euc 2 => u 0) hsnd0).symm
      · change (0 : ℝ) = (Ψ_ch.toEquiv z) 3; exact (congrArg (fun u : Euc 2 => u 1) hsnd0).symm
  · intro w hw
    have hch_ev (s : ℝ) : Φ_ch_chart (WithLp.toLp 2 ![s, 0, w 0, w 1]) =
        (G.C y).disc.extMap (euc2ProdToEuc4 (v₀.1 + (s * t_max) • d, w)) := by
      change (G.C y).disc.extMap (euc2ProdToEuc4 (v₀.1 + (s * t_max) • d +
        (0 : ℝ) • swAlphaBody05Ortho d, WithLp.toLp 2 ![w 0, w 1])) = _
      congr 1; congr 1; apply Prod.ext
      · simp
      · ext i; fin_cases i <;> rfl
    have h1 := hΦ_act 0 0 w (by rw [abs_zero]; linarith) (by rw [abs_zero]; linarith) hw
    rw [add_zero, add_zero, hch_ev 0, hch_ev s_ring, zero_mul, zero_smul, add_zero] at h1
    exact h1

end CrossingBallsAndChordSlide

#print axioms Poincare4DModern.Core.swFinalInstA_crossingBalls_and_coreInj
#print axioms Poincare4DModern.Core.swFinalInstA_chordSlide_preserves_Spartner

end Poincare4DModern.Core
