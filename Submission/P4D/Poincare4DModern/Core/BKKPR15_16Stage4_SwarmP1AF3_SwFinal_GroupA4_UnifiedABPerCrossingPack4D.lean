/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_08F2_PuncClearTopCapsAndCanonical04A4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_10_SimultaneousAllCrossingsSpiralDockRouting4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_06A_BPartnerDockWithSeamAndFormula4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_05B_UnifiedTorusDockPushAndBends4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupF_BranchRoomsAndSlot4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupE1_DonorDisjBaseAndRoom4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRSplice_02_ArbitraryReflAndPoleToHandleClosure4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Group A4: Unified A/B (`isB : Bool`) Per-Crossing Torus-Dock, Spiral-Routing & `#235` Exit-Rim Supply Pack
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA4_UnifiedABPerCrossingPack4D`)

Unifies `SwAlphaBody_10` (A-partner `isB = false`) and `SwMultiGlue_06A` (B-partner `isB = true`)
together with `Sub24Seal_10`, `SwV3BGlue_07`, `SwMultiGlue_05B`, `SwFinal_GroupF`, and `SwFinal_GroupE1`
across **ALL `p : S2BPuncIdx Sel`** simultaneously on any `SwV3BSub32Canonical04AGood` instance,
strictly aligned with `#474` #3 and `#475`/`#476` #3 (centered `c₁ = 0` for A / `57/200` for B,
ZERO pre-`Φ_tor` `z₁`-shift seam!):

1. **`swFinalGroupA4_s2bParBdry_eq_torusBasis`**: exact identification of `(s2bParBdry y).map q`
   with `(S1.t y.1).torusMap (s2bParBranchTorusIdx y).2 (torusBasis{A,B}Map q)`.
2. **`swFinalGroupA4_isFinite_parB_perTorus`** & **`swFinalGroupA4_isFinite_all_perTorus`**:
   every Stage-1 torus `(k, j)` receives only finitely many crossings `p : S2BPuncIdx Sel` (A & B).
3. **`swFinalGroupA4_wedge_compact_pw_lf`**: across ALL `p : S2BPuncIdx Sel` (A-A, B-B, AND A-B via
   `SwV3BGlue_07.swV3BGlue07_torusWedgeB_disjoint_wedgeA`), the unified dock wedges are compact,
   contained in their Stage-1 tori, globally pairwise disjoint, and locally finite.
4. **`swFinalGroupA4_unified_AB_docks`**: wraps `SwAlphaBody_10` (on `J_A`) and `SwMultiGlue_06A`
   (on `J_B`) inside `SwRSplice_02`-separated open rooms `W_req p ∩ U_sep p` into ONE unified family
   `(c_tot, Φ_sub, U_entry)` across ALL `p : S2BPuncIdx Sel` with full regularity, global pairwise
   disjointness, `LocallyFinite`, exact `T_y` iff, unified `v6StepDKbB Qv` clearance, exact `3/4 ≤ r_v`
   A/B formulas, and open `U_entry p ⊆ Φ_sub p '' U_sub` containing `(s2bParBdry (y p)).map (rot (t_p p) e₀, 0)`
   (no pre-`Φ_tor` `z₁`-shift seam!).
5. **`swFinalGroupA4_perCrossing_dockPack`**: 1-call master pack combining `Sub24Seal_10` spiral routing,
   `swFinalGroupA4_unified_AB_docks` inside `N_br (owner p) \ (TopAll ∪ ThinDonorUnion ∪ stage3WhitneyObstacle ∪ Z_user)`,
   and `SwMultiGlue_05B` unsheared 2-hit pushes (`17/16 ≤ ‖snd‖` kept core) + globally pairwise-disjoint,
   locally-finite, wall-clear, `T_y`-clear literal `#235` exterior quarter-bend exit rims `(A_plus, A_minus)`.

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

section UnifiedABPerCrossingPack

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

/-- Unified partner-side bit (`false` = A-partner `Sum.inl`, `true` = B-partner `Sum.inr`). -/
def swFinalGroupA4IsB (Sel : Extra05EPunctureSelection G) (p : S2BPuncIdx Sel) : Bool :=
  ((Sel.partner p.1 p.2).1).2.1.isRight

/-- Stage-1 torus index `(k, j)` of the partner branch `y p = (Sel.partner p.1 p.2).1`. -/
def swFinalGroupA4Tor (Sel : Extra05EPunctureSelection G) (p : S2BPuncIdx Sel) :
    Σ k : Qv.Q.S.κ, Fin (S1.C k).g :=
  let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
  ⟨t.1, t.2.1⟩

/-- `#475`/`#476` centered `z₁` coordinate of the partner boundary circle in `Φ_sub` (`0` for A, `57/200` for B). -/
def swFinalGroupA4CenterZ1 (Sel : Extra05EPunctureSelection G) (p : S2BPuncIdx Sel) : ℝ :=
  if swFinalGroupA4IsB Sel p then 57 / 200 else 0

/-- Shared open domain `U_sub` of `SwAlphaBody_10`, `SwMultiGlue_06A`, and `SwMultiGlue_05B`. -/
def swFinalGroupA4Usub : Set Euc4 :=
  {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2}

/-- Unified compact Stage-1 torus docking wedge for crossing `p : S2BPuncIdx Sel` (A or B). -/
def swFinalGroupA4Wedge (Sel : Extra05EPunctureSelection G) (p : S2BPuncIdx Sel) (t lam : ℝ) : Set M :=
  if swFinalGroupA4IsB Sel p then
    swV3BGlue07TorusWedgeB Qv hLift S1 (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 t lam
  else
    swAlphaBody08TorusWedgeA Qv hLift S1 (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 t lam

private lemma swFinalGroupA4_euc4_norm_sq_split (z : Euc4) :
    ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring

private lemma swFinalGroupA4_rotAngle2D_torusBaseE0_injOn :
    Set.InjOn (fun t : ℝ => rotAngle2D t torusBaseE0) (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
  intro a ha b hb hEq
  have h1 := congrArg (fun u : Euc 2 => u 1) hEq
  simp only [rotAngle2D, torusBaseE0, Matrix.cons_val_one, Matrix.cons_val_zero,
    mul_one, mul_zero, add_zero] at h1
  exact Real.strictMonoOn_sin.injOn ha hb h1

private lemma swFinalGroupA4_rotAngle2D_continuous (u : Euc 2) :
    Continuous (fun t : ℝ => rotAngle2D t u) := by
  have hEq : (fun t : ℝ => rotAngle2D t u) =
      fun t : ℝ => Real.cos t • u + Real.sin t • (WithLp.toLp 2 ![-(u 1), u 0] : Euc 2) := by
    funext t; ext i; fin_cases i <;> simp [rotAngle2D] <;> ring
  rw [hEq]
  exact (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)

private lemma swFinalGroupA4_parBranch_eq_of_tor_and_side
    {yp yq : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (htor : (⟨(s2bParBranchTorusIdx yp).1, (s2bParBranchTorusIdx yp).2.1⟩ : Σ k : Qv.Q.S.κ, Fin (S1.C k).g) =
      ⟨(s2bParBranchTorusIdx yq).1, (s2bParBranchTorusIdx yq).2.1⟩)
    (hside : yp.2.1.isRight = yq.2.1.isRight) : yp = yq := by
  rcases yp with ⟨kp, ⟨jp | jp, hpp⟩⟩ <;> rcases yq with ⟨kq, ⟨jq | jq, hpq⟩⟩
  · simp only [s2bParBranchTorusIdx, Sum.elim_inl] at htor
    have hk : kp = kq := congrArg Sigma.fst htor
    subst hk
    have h2 : jp.cast (sep.hG_eq kp) = jq.cast (sep.hG_eq kp) :=
      eq_of_heq (Sigma.mk.inj htor).2
    have hj : jp = jq := by ext; simpa using congrArg Fin.val h2
    subst hj; rfl
  · simp at hside
  · simp at hside
  · simp only [s2bParBranchTorusIdx, Sum.elim_inr] at htor
    have hk : kp = kq := congrArg Sigma.fst htor
    subst hk
    have h2 : jp.cast (sep.hG_eq kp) = jq.cast (sep.hG_eq kp) :=
      eq_of_heq (Sigma.mk.inj htor).2
    have hj : jp = jq := by ext; simpa using congrArg Fin.val h2
    subst hj; rfl

private lemma swFinalGroupA4_partner_eq_of_tor_and_side (Sel : Extra05EPunctureSelection G)
    {p q : S2BPuncIdx Sel} (htor : swFinalGroupA4Tor Sel p = swFinalGroupA4Tor Sel q)
    (hside : swFinalGroupA4IsB Sel p = swFinalGroupA4IsB Sel q) :
    (Sel.partner p.1 p.2).1 = (Sel.partner q.1 q.2).1 :=
  swFinalGroupA4_parBranch_eq_of_tor_and_side (oc := oc) (sep := sep) htor hside

/-- Exact identification of `(s2bParBdry y).map q` with `(S1.t y.1).torusMap _ (torusBasis{A,B}Map q)`. -/
theorem swFinalGroupA4_s2bParBdry_eq_torusBasis
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (q : attachingRegion) :
    (y.2.1.isRight = false →
      (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) y).map q =
        (S1.t y.1).torusMap (s2bParBranchTorusIdx y).2.1 (torusBasisAMap q)) ∧
    (y.2.1.isRight = true →
      (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) y).map q =
        (S1.t y.1).torusMap (s2bParBranchTorusIdx y).2.1 (torusBasisBMap q)) := by
  obtain ⟨hG, _, hBA, hBB⟩ := S1.stage1_basis_props y.1
  have hGeq : hG = sep.hG_eq y.1 := Subsingleton.elim hG (sep.hG_eq y.1)
  subst hGeq
  rcases y with ⟨k, ⟨j | j, hp⟩⟩
  · constructor
    · intro _
      have h1 := hBA (j.cast (sep.hG_eq k)) q
      simpa [s2bParBdry, s2bParBranchTorusIdx] using h1
    · intro h; simp at h
  · constructor
    · intro h; simp at h
    · intro _
      have h1 := hBB (j.cast (sep.hG_eq k)) q
      simpa [s2bParBdry, s2bParBranchTorusIdx] using h1

/-- Every Stage-1 torus `(k, j)` receives only finitely many B-partner crossings. -/
theorem swFinalGroupA4_isFinite_parB_perTorus
    (Sel : Extra05EPunctureSelection G) (t : Σ k : Qv.Q.S.κ, Fin (S1.C k).g) :
    {p : {p : S2BPuncIdx Sel // swFinalGroupA4IsB Sel p = true} | swFinalGroupA4Tor Sel p.1 = t}.Finite := by
  classical
  let _ : CompactSpace ClosedD2 :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  by_cases hpar : S1.isParTorus t.1 t.2
  · let j_t : Fin (S1.T t.1).stage.toThickened.genus := t.2.cast (sep.hG_eq t.1).symm
    have hp_t : S1.isParTorus t.1 (j_t.cast (sep.hG_eq t.1)) := by simpa [j_t] using hpar
    let y₀ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨t.1, ⟨Sum.inr j_t, hp_t⟩⟩
    have hMeet_fin :
        {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq |
          (Set.range (G.C x).disc.framing ∩ Set.range (G.C y₀).disc.framing).Nonempty}.Finite := by
      have hK_cpt : IsCompact (Set.range (G.C y₀).disc.framing) :=
        isCompact_range (G.C y₀).disc.framing.continuous
      choose U hUx hUfin using G.lf
      obtain ⟨s_cov, _, hs_sub⟩ := hK_cpt.elim_nhds_subcover U (fun m _ => hUx m)
      refine (s_cov.finite_toSet.biUnion fun m _ => hUfin m).subset fun x hx => ?_
      obtain ⟨z, hz1, hz2⟩ := hx
      obtain ⟨m, hm, hzm⟩ := Set.mem_iUnion₂.mp (hs_sub hz2)
      exact Set.mem_iUnion₂.mpr ⟨m, hm, ⟨z, hz1, hzm⟩⟩
    let T_fin : Set (S2BPuncIdx Sel) :=
      ⋃ x ∈ {x | (Set.range (G.C x).disc.framing ∩ Set.range (G.C y₀).disc.framing).Nonempty},
        (fun u : Sel.P x => (⟨x, u⟩ : S2BPuncIdx Sel)) '' Set.univ
    have hT_fin : T_fin.Finite :=
      hMeet_fin.biUnion fun x _ => (Set.finite_univ (α := Sel.P x)).image _
    refine (hT_fin.preimage (Subtype.val_injective.injOn)).subset fun p hp => ?_
    change p.1 ∈ T_fin
    have hyp : (Sel.partner p.1.1 p.1.2).1 = y₀ := by
      have hy₀_tor : (⟨(s2bParBranchTorusIdx y₀).1, (s2bParBranchTorusIdx y₀).2.1⟩ :
          Σ k : Qv.Q.S.κ, Fin (S1.C k).g) = t := by
        rcases t with ⟨kt, jt⟩; simp [s2bParBranchTorusIdx, y₀, j_t]
      exact swFinalGroupA4_parBranch_eq_of_tor_and_side (oc := oc) (sep := sep) (hp.trans hy₀_tor.symm)
        (by simpa [y₀, swFinalGroupA4IsB] using p.2)
    refine Set.mem_iUnion₂.mpr ⟨p.1.1, ?_, p.1.2, Set.mem_univ _, rfl⟩
    refine ⟨(G.C p.1.1).disc.core p.1.2.1, (G.C p.1.1).disc.range_core_subset ⟨_, rfl⟩, ?_⟩
    rw [Sel.partner_hit p.1.1 p.1.2, hyp]
    exact (G.C y₀).disc.range_core_subset ⟨_, rfl⟩
  · refine Set.finite_empty.subset fun p hp => ?_
    have h1 : S1.isParTorus (swFinalGroupA4Tor Sel p.1).1 (swFinalGroupA4Tor Sel p.1).2 :=
      (s2bParBranchTorusIdx (Sel.partner p.1.1 p.1.2).1).2.2
    rw [hp] at h1; exact (hpar h1).elim

/-- Every Stage-1 torus `(k, j)` receives only finitely many crossings `p : S2BPuncIdx Sel` (A & B combined). -/
theorem swFinalGroupA4_isFinite_all_perTorus
    (Sel : Extra05EPunctureSelection G) (t : Σ k : Qv.Q.S.κ, Fin (S1.C k).g) :
    {p : S2BPuncIdx Sel | swFinalGroupA4Tor Sel p = t}.Finite := by
  have hA : {p : swAlphaBody09ParAIdx Sel | swAlphaBody09ParATorus Sel p = t}.Finite :=
    swAlphaBody09_isFinite_parA_perTorus G Sel t
  have hB : {p : {p : S2BPuncIdx Sel // swFinalGroupA4IsB Sel p = true} | swFinalGroupA4Tor Sel p.1 = t}.Finite :=
    swFinalGroupA4_isFinite_parB_perTorus Sel t
  refine ((hA.image Subtype.val).union (hB.image Subtype.val)).subset fun p hp => ?_
  cases h : ((Sel.partner p.1 p.2).1).2.1 with
  | inl j =>
    exact Or.inl ⟨⟨p, by simp [h]⟩, by simpa [swAlphaBody09ParATorus, swFinalGroupA4Tor, s2bParBranchTorusIdx, h] using hp, rfl⟩
  | inr j =>
    exact Or.inr ⟨⟨p, by simp [swFinalGroupA4IsB, h]⟩, hp, rfl⟩

private lemma swFinalGroupA4_wedgeA_compact_and_sub
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) {t lam : ℝ} (hlam4 : lam ≤ 1 / 4) :
    IsCompact (swAlphaBody08TorusWedgeA Qv hLift S1 k j t lam) ∧
    swAlphaBody08TorusWedgeA Qv hLift S1 k j t lam ⊆
      (S1.t k).torusMap j '' modelPuncturedTorus4D := by
  let K0 : Set Euc4 := {z : Euc4 | |z 0| ≤ lam / 4 ∧ |z 1| ≤ 3 / 4 ∧ ‖euc4SndCLM z‖ ≤ 1}
  have hK0_cl : IsClosed K0 :=
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const))
  have hK0_cpt : IsCompact K0 := by
    refine (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hK0_cl fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    have hsq := swFinalGroupA4_euc4_norm_sq_split z
    have h0 : (z 0) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0), hz.1, hlam4]
    have h1 : (z 1) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), hz.2.1]
    have h2 : ‖euc4SndCLM z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (euc4SndCLM z), hz.2.2]
    nlinarith [norm_nonneg z]
  have hMod_sub : swAlphaBody07TorusDockAModel t '' K0 ⊆ modelPuncturedTorus4D := by
    rintro _ ⟨z, hz, rfl⟩
    let θ : BoundaryS1 := ⟨rotAngle2D (t + z 0) torusBaseE0, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩
    let φ : BoundaryS1 := ⟨rotAngle2D (z 1) torusAntiE0, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
    refine ⟨((θ, φ), ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr hz.2.2⟩), ⟨?_, Set.mem_univ _⟩, rfl⟩
    have hcos : (1 / 2 : ℝ) < Real.cos (z 1) := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := z 1)
      have h2 : (z 1) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), hz.2.1]
      linarith
    have h0 : ((φ : Euc 2) - torusBaseE0) 0 = -Real.cos (z 1) - 1 := by simp [φ, rotAngle2D, torusAntiE0, torusBaseE0]
    have hsq := EuclideanSpace.norm_sq_eq ((φ : Euc 2) - torusBaseE0)
    rw [Fin.sum_univ_two, h0] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
    change (1 / 16 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2
    nlinarith [sq_nonneg (((φ : Euc 2) - torusBaseE0) 1), sq_nonneg ‖(θ : Euc 2) - torusBaseE0‖]
  have hContA : Continuous (swAlphaBody07TorusDockAModel t) := by
    unfold swAlphaBody07TorusDockAModel
    exact s32c_torusThickMap_continuous.comp <|
      (((swFinalGroupA4_rotAngle2D_continuous torusBaseE0).comp
          (continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous)).prodMk
        ((swFinalGroupA4_rotAngle2D_continuous torusAntiE0).comp
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous)).prodMk
        euc4SndCLM.continuous
  have hC1 : IsCompact (swAlphaBody07TorusDockAModel t '' K0) := hK0_cpt.image hContA
  refine ⟨hC1.image_of_continuousOn (((S1.t k).htor_cd j).continuousOn.mono
    (hMod_sub.trans ((S1.t k).htor_dom j))), Set.image_mono hMod_sub⟩

private lemma swFinalGroupA4_wedgeB_compact_and_sub
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) {t lam : ℝ}
    (ht_lo : -(5 / 4 : ℝ) ≤ t) (ht_hi : t ≤ -(3 / 4 : ℝ)) (hlam4 : lam ≤ 1 / 4) :
    IsCompact (swV3BGlue07TorusWedgeB Qv hLift S1 k j t lam) ∧
    swV3BGlue07TorusWedgeB Qv hLift S1 k j t lam ⊆
      (S1.t k).torusMap j '' modelPuncturedTorus4D := by
  let K0 : Set Euc4 := {z : Euc4 | |z 0| ≤ lam / 4 ∧ |z 1| ≤ 3 / 4 ∧ ‖euc4SndCLM z‖ ≤ 1}
  have hK0_cl : IsClosed K0 :=
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const))
  have hK0_cpt : IsCompact K0 := by
    refine (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hK0_cl fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    have hsq := swFinalGroupA4_euc4_norm_sq_split z
    have h0 : (z 0) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0), hz.1, hlam4]
    have h1 : (z 1) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), hz.2.1]
    have h2 : ‖euc4SndCLM z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (euc4SndCLM z), hz.2.2]
    nlinarith [norm_nonneg z]
  have hMod_sub : swV3BGlue06TorusDockBModel t '' K0 ⊆ modelPuncturedTorus4D := by
    rintro _ ⟨z, hz, rfl⟩
    let θ : BoundaryS1 := ⟨rotAngle2D (swV3BGlue06ThetaAng (z 1)) torusAntiE0, by
      rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
    let φ : BoundaryS1 := ⟨rotAngle2D (t + z 0) torusBaseE0, by
      rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩
    let v : ClosedD2 := ⟨WithLp.toLp 2 ![-(z 2), z 3], by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖(WithLp.toLp 2 ![-(z 2), z 3] : Euc 2)‖ ^ 2 = ‖euc4SndCLM z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![-(z 2), z 3] : Euc 2), norm_nonneg (euc4SndCLM z), hz.2.2]⟩
    refine ⟨((θ, φ), v), ⟨?_, Set.mem_univ _⟩, rfl⟩
    have htz_lo : -(11 / 8 : ℝ) ≤ t + z 0 := by linarith [(abs_le.mp hz.1).1, hlam4]
    have htz_hi : t + z 0 ≤ -(5 / 8 : ℝ) := by linarith [(abs_le.mp hz.1).2, hlam4]
    have hsin_le : Real.sin (t + z 0) ≤ -(1 / 2 : ℝ) := by
      have h1 : (5 / 8 : ℝ) - (5 / 8) ^ 3 / 6 < Real.sin (5 / 8) :=
        Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 5 / 8)
      have h2 : Real.sin (-(t + z 0)) ≥ Real.sin (5 / 8 : ℝ) := by
        apply Real.strictMonoOn_sin.monotoneOn
        · exact ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
        · exact ⟨by linarith [Real.pi_gt_three, htz_hi], by linarith [Real.pi_gt_three, htz_lo]⟩
        · linarith
      rw [Real.sin_neg] at h2; linarith
    have h1 : ((φ : Euc 2) - torusBaseE0) 1 = Real.sin (t + z 0) := by simp [φ, rotAngle2D, torusBaseE0]
    have hsq := EuclideanSpace.norm_sq_eq ((φ : Euc 2) - torusBaseE0)
    rw [Fin.sum_univ_two, h1] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
    change (1 / 16 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2
    nlinarith [sq_nonneg (((φ : Euc 2) - torusBaseE0) 0), sq_nonneg ‖(θ : Euc 2) - torusBaseE0‖]
  have hContB : Continuous (swV3BGlue06TorusDockBModel t) := by
    unfold swV3BGlue06TorusDockBModel swV3BGlue06ThetaAng
    have hvCont : Continuous (fun z : Euc4 => (WithLp.toLp 2 ![-(z 2), z 3] : Euc 2)) := by
      have hEq : (fun z : Euc4 => (WithLp.toLp 2 ![-(z 2), z 3] : Euc 2)) =
          fun z : Euc4 => -(z 2) • (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) +
            (z 3) • (WithLp.toLp 2 ![(0 : ℝ), 1] : Euc 2) := by
        funext z; ext i; fin_cases i <;> simp
      rw [hEq]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.neg.smul continuous_const).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.smul continuous_const)
    exact s32c_torusThickMap_continuous.comp <|
      (((swFinalGroupA4_rotAngle2D_continuous torusAntiE0).comp
          (continuous_const.add (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous))).prodMk
        ((swFinalGroupA4_rotAngle2D_continuous torusBaseE0).comp
          (continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous))).prodMk
        hvCont
  have hC1 : IsCompact (swV3BGlue06TorusDockBModel t '' K0) := hK0_cpt.image hContB
  refine ⟨hC1.image_of_continuousOn (((S1.t k).htor_cd j).continuousOn.mono
    (hMod_sub.trans ((S1.t k).htor_dom j))), Set.image_mono hMod_sub⟩

/-- **Unified A/B Wedge Geometry (`swFinalGroupA4_wedge_compact_pw_lf`)**:
Across ALL `p : S2BPuncIdx Sel` (A and B simultaneously), the monotone-angle wedges from
`Sub24Seal_10` are compact, contained in their Stage-1 tori, globally pairwise disjoint, and locally finite! -/
theorem swFinalGroupA4_wedge_compact_pw_lf
    (Sel : Extra05EPunctureSelection G)
    (t_p lam : S2BPuncIdx Sel → ℝ)
    (hlam : ∀ p, 0 < lam p ∧ lam p ≤ 1 / 4)
    (htp : ∀ p, if ((Sel.partner p.1 p.2).1).2.1.isLeft then
        -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 4)
      else
        -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4))
    (hsep : ∀ p q : S2BPuncIdx Sel, p ≠ q →
      (Sel.partner p.1 p.2).1 = (Sel.partner q.1 q.2).1 →
      lam p / 4 + lam q / 4 < |t_p p - t_p q|) :
    (∀ p, IsCompact (swFinalGroupA4Wedge Sel p (t_p p) (lam p))) ∧
    (∀ p, swFinalGroupA4Wedge Sel p (t_p p) (lam p) ⊆
      (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 '' modelPuncturedTorus4D) ∧
    Pairwise (Disjoint on fun p : S2BPuncIdx Sel => swFinalGroupA4Wedge Sel p (t_p p) (lam p)) ∧
    LocallyFinite (fun p : S2BPuncIdx Sel => swFinalGroupA4Wedge Sel p (t_p p) (lam p)) := by
  have hB_bds (p : S2BPuncIdx Sel) (hB : swFinalGroupA4IsB Sel p = true) :
      -(5 / 4 : ℝ) ≤ t_p p ∧ t_p p ≤ -(3 / 4 : ℝ) := by
    have hL : ((Sel.partner p.1 p.2).1).2.1.isLeft = false := by
      cases h : ((Sel.partner p.1 p.2).1).2.1 <;> simp [swFinalGroupA4IsB, h] at hB ⊢
    have h1 := htp p; rw [hL] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
    exact ⟨by linarith [(hlam p).1], by linarith [(hlam p).1]⟩
  have hA_bds (p : S2BPuncIdx Sel) (hA : swFinalGroupA4IsB Sel p = false) :
      -(3 / 4 : ℝ) ≤ t_p p ∧ t_p p ≤ -(1 / 4 : ℝ) := by
    have hL : ((Sel.partner p.1 p.2).1).2.1.isLeft = true := by
      cases h : ((Sel.partner p.1 p.2).1).2.1 <;> simp [swFinalGroupA4IsB, h] at hA ⊢
    have h1 := htp p; rw [hL] at h1; simp only [↓reduceIte] at h1
    exact ⟨by linarith [(hlam p).1], by linarith [(hlam p).1]⟩
  have hCptSub (p : S2BPuncIdx Sel) :
      IsCompact (swFinalGroupA4Wedge Sel p (t_p p) (lam p)) ∧
      swFinalGroupA4Wedge Sel p (t_p p) (lam p) ⊆
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 '' modelPuncturedTorus4D := by
    unfold swFinalGroupA4Wedge
    split_ifs with hB
    · obtain ⟨hlo, hhi⟩ := hB_bds p hB
      exact swFinalGroupA4_wedgeB_compact_and_sub _ _ hlo hhi (hlam p).2
    · exact swFinalGroupA4_wedgeA_compact_and_sub _ _ (hlam p).2
  have hPW : Pairwise (Disjoint on fun p : S2BPuncIdx Sel => swFinalGroupA4Wedge Sel p (t_p p) (lam p)) := by
    intro p q hpq
    by_cases htor : swFinalGroupA4Tor Sel p = swFinalGroupA4Tor Sel q
    · cases hBp : swFinalGroupA4IsB Sel p <;> cases hBq : swFinalGroupA4IsB Sel q
      · -- A vs A on same torus
        have hypq := swFinalGroupA4_partner_eq_of_tor_and_side Sel htor (by rw [hBp, hBq])
        change Disjoint (swFinalGroupA4Wedge Sel p (t_p p) (lam p)) (swFinalGroupA4Wedge Sel q (t_p q) (lam q))
        simp only [swFinalGroupA4Wedge, hBp, hBq, Bool.false_eq_true, ↓reduceIte]
        rw [Set.disjoint_left]
        rintro _ ⟨_, ⟨z₁, hz₁, rfl⟩, rfl⟩ ⟨_, ⟨z₂, hz₂, rfl⟩, hEq⟩
        have hEq' : (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2
            (swAlphaBody07TorusDockAModel (t_p p) z₁) =
            (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2
            (swAlphaBody07TorusDockAModel (t_p q) z₂) := by
          have hfn : ∀ {t₁ t₂ : Σ k : Qv.Q.S.κ, Fin (S1.C k).g} (_ : t₁ = t₂) {u₁ u₂ : Euc4},
              (S1.t t₁.1).torusMap t₁.2 u₁ = (S1.t t₂.1).torusMap t₂.2 u₂ →
              (S1.t t₁.1).torusMap t₁.2 u₁ = (S1.t t₁.1).torusMap t₁.2 u₂ := by
            rintro t _ rfl _ _ h; exact h
          exact hfn htor hEq.symm
        have hsub1 : swAlphaBody07TorusDockAModel (t_p p) z₁ ∈ modelPuncturedTorus4D := by
          let θ : BoundaryS1 := ⟨rotAngle2D (t_p p + z₁ 0) torusBaseE0, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩
          let φ : BoundaryS1 := ⟨rotAngle2D (z₁ 1) torusAntiE0, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
          refine ⟨((θ, φ), ⟨euc4SndCLM z₁, mem_closedBall_zero_iff.mpr hz₁.2.2⟩), ⟨?_, Set.mem_univ _⟩, rfl⟩
          have hcos : (1 / 2 : ℝ) < Real.cos (z₁ 1) := by
            have hc := Real.one_sub_sq_div_two_le_cos (x := z₁ 1)
            have h2 : (z₁ 1) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z₁ 1), hz₁.2.1]
            linarith
          have h0 : ((φ : Euc 2) - torusBaseE0) 0 = -Real.cos (z₁ 1) - 1 := by simp [φ, rotAngle2D, torusAntiE0, torusBaseE0]
          have hsq := EuclideanSpace.norm_sq_eq ((φ : Euc 2) - torusBaseE0)
          rw [Fin.sum_univ_two, h0] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
          change (1 / 16 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2
          nlinarith [sq_nonneg (((φ : Euc 2) - torusBaseE0) 1), sq_nonneg ‖(θ : Euc 2) - torusBaseE0‖]
        have hsub2 : swAlphaBody07TorusDockAModel (t_p q) z₂ ∈ modelPuncturedTorus4D := by
          let θ : BoundaryS1 := ⟨rotAngle2D (t_p q + z₂ 0) torusBaseE0, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩
          let φ : BoundaryS1 := ⟨rotAngle2D (z₂ 1) torusAntiE0, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
          refine ⟨((θ, φ), ⟨euc4SndCLM z₂, mem_closedBall_zero_iff.mpr hz₂.2.2⟩), ⟨?_, Set.mem_univ _⟩, rfl⟩
          have hcos : (1 / 2 : ℝ) < Real.cos (z₂ 1) := by
            have hc := Real.one_sub_sq_div_two_le_cos (x := z₂ 1)
            have h2 : (z₂ 1) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z₂ 1), hz₂.2.1]
            linarith
          have h0 : ((φ : Euc 2) - torusBaseE0) 0 = -Real.cos (z₂ 1) - 1 := by simp [φ, rotAngle2D, torusAntiE0, torusBaseE0]
          have hsq := EuclideanSpace.norm_sq_eq ((φ : Euc 2) - torusBaseE0)
          rw [Fin.sum_univ_two, h0] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
          change (1 / 16 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2
          nlinarith [sq_nonneg (((φ : Euc 2) - torusBaseE0) 1), sq_nonneg ‖(θ : Euc 2) - torusBaseE0‖]
        have hmod := (S1.t (swFinalGroupA4Tor Sel p).1).htor_inj (swFinalGroupA4Tor Sel p).2 hsub1 hsub2 hEq'
        have hv10 : |(euc4SndCLM z₁) 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z₁) 0).trans hz₁.2.2).trans_lt (by norm_num)
        have hv11 : |(euc4SndCLM z₁) 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z₁) 1).trans hz₁.2.2).trans_lt (by norm_num)
        have hv20 : |(euc4SndCLM z₂) 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z₂) 0).trans hz₂.2.2).trans_lt (by norm_num)
        have hv21 : |(euc4SndCLM z₂) 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z₂) 1).trans hz₂.2.2).trans_lt (by norm_num)
        have hθ1n : ‖rotAngle2D (t_p p + z₁ 0) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
        have hφ1n : ‖rotAngle2D (z₁ 1) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
        have hθ2n : ‖rotAngle2D (t_p q + z₂ 0) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
        have hφ2n : ‖rotAngle2D (z₂ 1) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
        obtain ⟨hθ1, _, _, _⟩ := torusThickInv_leftInverse_open hθ1n hφ1n hv10 hv11
        obtain ⟨hθ2, _, _, _⟩ := torusThickInv_leftInverse_open hθ2n hφ2n hv20 hv21
        have hrot : rotAngle2D (t_p p + z₁ 0) torusBaseE0 = rotAngle2D (t_p q + z₂ 0) torusBaseE0 := by
          have := congrArg torusThickInvTheta hmod
          dsimp only [swAlphaBody07TorusDockAModel] at this; rwa [hθ1, hθ2] at this
        obtain ⟨hp_lo, hp_hi⟩ := hA_bds p hBp
        obtain ⟨hq_lo, hq_hi⟩ := hA_bds q hBq
        have hAng := swFinalGroupA4_rotAngle2D_torusBaseE0_injOn
          ⟨by linarith [hp_lo, (abs_le.mp hz₁.1).1, (hlam p).2, Real.pi_gt_three],
           by linarith [hp_hi, (abs_le.mp hz₁.1).2, (hlam p).2, Real.pi_gt_three]⟩
          ⟨by linarith [hq_lo, (abs_le.mp hz₂.1).1, (hlam q).2, Real.pi_gt_three],
           by linarith [hq_hi, (abs_le.mp hz₂.1).2, (hlam q).2, Real.pi_gt_three]⟩ hrot
        have hdiff : |t_p p - t_p q| ≤ lam p / 4 + lam q / 4 := by
          have h1 : t_p p - t_p q = z₂ 0 - z₁ 0 := by linarith
          rw [h1]; exact (abs_sub (z₂ 0) (z₁ 0)).trans (by linarith [hz₁.1, hz₂.1])
        linarith [hsep p q hpq hypq]
      · -- A vs B on same torus
        change Disjoint (swFinalGroupA4Wedge Sel p (t_p p) (lam p)) (swFinalGroupA4Wedge Sel q (t_p q) (lam q))
        simp only [swFinalGroupA4Wedge, hBp, hBq, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hq_lo, hq_hi⟩ := hB_bds q hBq
        rw [htor]
        exact (swV3BGlue07_torusWedgeB_disjoint_wedgeA Qv hLift S1 (swFinalGroupA4Tor Sel q).1
          (swFinalGroupA4Tor Sel q).2 hq_lo hq_hi ((hlam q).2.trans (by norm_num)) (t_p p) (lam p)).symm
      · -- B vs A on same torus
        change Disjoint (swFinalGroupA4Wedge Sel p (t_p p) (lam p)) (swFinalGroupA4Wedge Sel q (t_p q) (lam q))
        simp only [swFinalGroupA4Wedge, hBp, hBq, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hp_lo, hp_hi⟩ := hB_bds p hBp
        rw [htor]
        exact swV3BGlue07_torusWedgeB_disjoint_wedgeA Qv hLift S1 (swFinalGroupA4Tor Sel q).1
          (swFinalGroupA4Tor Sel q).2 hp_lo hp_hi ((hlam p).2.trans (by norm_num)) (t_p q) (lam q)
      · -- B vs B on same torus
        have hypq := swFinalGroupA4_partner_eq_of_tor_and_side Sel htor (by rw [hBp, hBq])
        change Disjoint (swFinalGroupA4Wedge Sel p (t_p p) (lam p)) (swFinalGroupA4Wedge Sel q (t_p q) (lam q))
        simp only [swFinalGroupA4Wedge, hBp, hBq, ↓reduceIte]
        rw [Set.disjoint_left]
        rintro _ ⟨_, ⟨z₁, hz₁, rfl⟩, rfl⟩ ⟨_, ⟨z₂, hz₂, rfl⟩, hEq⟩
        have hEq' : (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2
            (swV3BGlue06TorusDockBModel (t_p p) z₁) =
            (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2
            (swV3BGlue06TorusDockBModel (t_p q) z₂) := by
          have hfn : ∀ {t₁ t₂ : Σ k : Qv.Q.S.κ, Fin (S1.C k).g} (_ : t₁ = t₂) {u₁ u₂ : Euc4},
              (S1.t t₁.1).torusMap t₁.2 u₁ = (S1.t t₂.1).torusMap t₂.2 u₂ →
              (S1.t t₁.1).torusMap t₁.2 u₁ = (S1.t t₁.1).torusMap t₁.2 u₂ := by
            rintro t _ rfl _ _ h; exact h
          exact hfn htor hEq.symm
        obtain ⟨hp_lo, hp_hi⟩ := hB_bds p hBp
        obtain ⟨hq_lo, hq_hi⟩ := hB_bds q hBq
        have hsub1 : swV3BGlue06TorusDockBModel (t_p p) z₁ ∈ modelPuncturedTorus4D := by
          let θ : BoundaryS1 := ⟨rotAngle2D (swV3BGlue06ThetaAng (z₁ 1)) torusAntiE0, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
          let φ : BoundaryS1 := ⟨rotAngle2D (t_p p + z₁ 0) torusBaseE0, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩
          let v : ClosedD2 := ⟨WithLp.toLp 2 ![-(z₁ 2), z₁ 3], by
            rw [mem_closedBall_zero_iff]
            have hsq : ‖(WithLp.toLp 2 ![-(z₁ 2), z₁ 3] : Euc 2)‖ ^ 2 = ‖euc4SndCLM z₁‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
              simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
            nlinarith [norm_nonneg (WithLp.toLp 2 ![-(z₁ 2), z₁ 3] : Euc 2), norm_nonneg (euc4SndCLM z₁), hz₁.2.2]⟩
          refine ⟨((θ, φ), v), ⟨?_, Set.mem_univ _⟩, rfl⟩
          have h1 : (5 / 8 : ℝ) - (5 / 8) ^ 3 / 6 < Real.sin (5 / 8) :=
            Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 5 / 8)
          have h2 : Real.sin (-(t_p p + z₁ 0)) ≥ Real.sin (5 / 8 : ℝ) := by
            apply Real.strictMonoOn_sin.monotoneOn
            · exact ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
            · exact ⟨by linarith [Real.pi_gt_three, hp_hi, (abs_le.mp hz₁.1).2, (hlam p).2],
                     by linarith [Real.pi_gt_three, hp_lo, (abs_le.mp hz₁.1).1, (hlam p).2]⟩
            · linarith [hp_hi, (abs_le.mp hz₁.1).2, (hlam p).2]
          rw [Real.sin_neg] at h2
          have hf1 : ((φ : Euc 2) - torusBaseE0) 1 = Real.sin (t_p p + z₁ 0) := by simp [φ, rotAngle2D, torusBaseE0]
          have hsq := EuclideanSpace.norm_sq_eq ((φ : Euc 2) - torusBaseE0)
          rw [Fin.sum_univ_two, hf1] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
          change (1 / 16 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2
          nlinarith [sq_nonneg (((φ : Euc 2) - torusBaseE0) 0), sq_nonneg ‖(θ : Euc 2) - torusBaseE0‖]
        have hsub2 : swV3BGlue06TorusDockBModel (t_p q) z₂ ∈ modelPuncturedTorus4D := by
          let θ : BoundaryS1 := ⟨rotAngle2D (swV3BGlue06ThetaAng (z₂ 1)) torusAntiE0, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
          let φ : BoundaryS1 := ⟨rotAngle2D (t_p q + z₂ 0) torusBaseE0, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩
          let v : ClosedD2 := ⟨WithLp.toLp 2 ![-(z₂ 2), z₂ 3], by
            rw [mem_closedBall_zero_iff]
            have hsq : ‖(WithLp.toLp 2 ![-(z₂ 2), z₂ 3] : Euc 2)‖ ^ 2 = ‖euc4SndCLM z₂‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
              simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
            nlinarith [norm_nonneg (WithLp.toLp 2 ![-(z₂ 2), z₂ 3] : Euc 2), norm_nonneg (euc4SndCLM z₂), hz₂.2.2]⟩
          refine ⟨((θ, φ), v), ⟨?_, Set.mem_univ _⟩, rfl⟩
          have h1 : (5 / 8 : ℝ) - (5 / 8) ^ 3 / 6 < Real.sin (5 / 8) :=
            Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 5 / 8)
          have h2 : Real.sin (-(t_p q + z₂ 0)) ≥ Real.sin (5 / 8 : ℝ) := by
            apply Real.strictMonoOn_sin.monotoneOn
            · exact ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
            · exact ⟨by linarith [Real.pi_gt_three, hq_hi, (abs_le.mp hz₂.1).2, (hlam q).2],
                     by linarith [Real.pi_gt_three, hq_lo, (abs_le.mp hz₂.1).1, (hlam q).2]⟩
            · linarith [hq_hi, (abs_le.mp hz₂.1).2, (hlam q).2]
          rw [Real.sin_neg] at h2
          have hf1 : ((φ : Euc 2) - torusBaseE0) 1 = Real.sin (t_p q + z₂ 0) := by simp [φ, rotAngle2D, torusBaseE0]
          have hsq := EuclideanSpace.norm_sq_eq ((φ : Euc 2) - torusBaseE0)
          rw [Fin.sum_univ_two, hf1] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
          change (1 / 16 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2
          nlinarith [sq_nonneg (((φ : Euc 2) - torusBaseE0) 0), sq_nonneg ‖(θ : Euc 2) - torusBaseE0‖]
        have hmod := (S1.t (swFinalGroupA4Tor Sel p).1).htor_inj (swFinalGroupA4Tor Sel p).2 hsub1 hsub2 hEq'
        let v₁ : Euc 2 := WithLp.toLp 2 ![-(z₁ 2), z₁ 3]
        let v₂ : Euc 2 := WithLp.toLp 2 ![-(z₂ 2), z₂ 3]
        have hv10 : |v₁ 0| < 2 := by
          change |-(z₁ 2)| < 2; rw [abs_neg]
          exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z₁) 0).trans hz₁.2.2).trans_lt (by norm_num)
        have hv11 : |v₁ 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z₁) 1).trans hz₁.2.2).trans_lt (by norm_num)
        have hv20 : |v₂ 0| < 2 := by
          change |-(z₂ 2)| < 2; rw [abs_neg]
          exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z₂) 0).trans hz₂.2.2).trans_lt (by norm_num)
        have hv21 : |v₂ 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z₂) 1).trans hz₂.2.2).trans_lt (by norm_num)
        have hθ1n : ‖rotAngle2D (swV3BGlue06ThetaAng (z₁ 1)) torusAntiE0‖ = 1 := by
          rw [norm_rotAngle2D, norm_torusAntiE0]
        have hφ1n : ‖rotAngle2D (t_p p + z₁ 0) torusBaseE0‖ = 1 := by
          rw [norm_rotAngle2D, norm_torusBaseE0]
        have hθ2n : ‖rotAngle2D (swV3BGlue06ThetaAng (z₂ 1)) torusAntiE0‖ = 1 := by
          rw [norm_rotAngle2D, norm_torusAntiE0]
        have hφ2n : ‖rotAngle2D (t_p q + z₂ 0) torusBaseE0‖ = 1 := by
          rw [norm_rotAngle2D, norm_torusBaseE0]
        obtain ⟨_, hφ1, _, _⟩ := torusThickInv_leftInverse_open hθ1n hφ1n hv10 hv11
        obtain ⟨_, hφ2, _, _⟩ := torusThickInv_leftInverse_open hθ2n hφ2n hv20 hv21
        have hrot : rotAngle2D (t_p p + z₁ 0) torusBaseE0 = rotAngle2D (t_p q + z₂ 0) torusBaseE0 := by
          have := congrArg torusThickInvPhi hmod
          dsimp only [swV3BGlue06TorusDockBModel] at this; rwa [hφ1, hφ2] at this
        have hAng := swFinalGroupA4_rotAngle2D_torusBaseE0_injOn
          ⟨by linarith [hp_lo, (abs_le.mp hz₁.1).1, (hlam p).2, Real.pi_gt_three],
           by linarith [hp_hi, (abs_le.mp hz₁.1).2, (hlam p).2, Real.pi_gt_three]⟩
          ⟨by linarith [hq_lo, (abs_le.mp hz₂.1).1, (hlam q).2, Real.pi_gt_three],
           by linarith [hq_hi, (abs_le.mp hz₂.1).2, (hlam q).2, Real.pi_gt_three]⟩ hrot
        have hdiff : |t_p p - t_p q| ≤ lam p / 4 + lam q / 4 := by
          have h1 : t_p p - t_p q = z₂ 0 - z₁ 0 := by linarith
          rw [h1]; exact (abs_sub (z₂ 0) (z₁ 0)).trans (by linarith [hz₁.1, hz₂.1])
        linarith [hsep p q hpq hypq]
    · -- Different Stage-1 tori
      have hp_sub := (hCptSub p).2
      have hq_sub := (hCptSub q).2
      rcases htp' : swFinalGroupA4Tor Sel p with ⟨kp, jp⟩
      rcases htq' : swFinalGroupA4Tor Sel q with ⟨kq, jq⟩
      rw [htp'] at hp_sub; rw [htq'] at hq_sub
      by_cases hk : kp = kq
      · subst hk
        have hj : jp ≠ jq := fun h => htor (by rw [htp', htq', h])
        exact ((S1.t kp).htor_pw hj).mono hp_sub hq_sub
      · exact (S1.torus_pw_cross hk).mono
          (hp_sub.trans (Set.subset_iUnion (fun j => (S1.t kp).torusMap j '' modelPuncturedTorus4D) jp))
          (hq_sub.trans (Set.subset_iUnion (fun j => (S1.t kq).torusMap j '' modelPuncturedTorus4D) jq))
  have hLF : LocallyFinite (fun p : S2BPuncIdx Sel => swFinalGroupA4Wedge Sel p (t_p p) (lam p)) := by
    intro m
    obtain ⟨V, hV, hFinK⟩ := s2b_stage1_thickening_lf S1 m
    refine ⟨V, hV, ?_⟩
    have hSub : {p : S2BPuncIdx Sel | (swFinalGroupA4Wedge Sel p (t_p p) (lam p) ∩ V).Nonempty} ⊆
        ⋃ k ∈ {k : Qv.Q.S.κ | ((S1.T k).stage.toThickened.thickening ∩ V).Nonempty},
          ⋃ j : Fin (S1.C k).g, {p : S2BPuncIdx Sel | swFinalGroupA4Tor Sel p = ⟨k, j⟩} := by
      intro p ⟨z, hzW, hzV⟩
      refine Set.mem_iUnion₂.mpr ⟨(swFinalGroupA4Tor Sel p).1, ?_,
        Set.mem_iUnion.mpr ⟨(swFinalGroupA4Tor Sel p).2, rfl⟩⟩
      refine ⟨z, ?_, hzV⟩
      rw [S1.stage1_thickening_eq]
      exact Or.inr (Set.mem_iUnion.mpr ⟨(swFinalGroupA4Tor Sel p).2, (hCptSub p).2 hzW⟩)
    exact (hFinK.biUnion fun k _ => Set.finite_iUnion fun j =>
      swFinalGroupA4_isFinite_all_perTorus Sel ⟨k, j⟩).subset hSub
  exact ⟨fun p => (hCptSub p).1, fun p => (hCptSub p).2, hPW, hLF⟩

/-- **Unified A/B Simultaneous Regular Docks (`swFinalGroupA4_unified_AB_docks`)**:
Combines `SwAlphaBody_10` (`J_A`) and `SwMultiGlue_06A` (`J_B`) inside globally separated open rooms
`W_req p ∩ U_sep p` into ONE family `(c_tot, Φ_sub, U_entry)` across ALL `p : S2BPuncIdx Sel`
with centered boundary anchor `(s2bParBdry (y p)).map (rot (t_p p) e₀, 0) ∈ U_entry p` (ZERO pre-`Φ_tor` `z₁`-shift!). -/
theorem swFinalGroupA4_unified_AB_docks
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (t_p lam : S2BPuncIdx Sel → ℝ)
    (hlam : ∀ p, 0 < lam p ∧ lam p ≤ 1 / 4)
    (htp : ∀ p, if ((Sel.partner p.1 p.2).1).2.1.isLeft then
        -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 4)
      else
        -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4))
    (hsep : ∀ p q : S2BPuncIdx Sel, p ≠ q →
      (Sel.partner p.1 p.2).1 = (Sel.partner q.1 q.2).1 →
      lam p / 4 + lam q / 4 < |t_p p - t_p q|)
    (W_req : S2BPuncIdx Sel → Set M) (hW_open : ∀ p, IsOpen (W_req p))
    (hW_sub : ∀ p, swFinalGroupA4Wedge Sel p (t_p p) (lam p) ⊆ W_req p) :
    ∃ (c_tot : S2BPuncIdx Sel → ℝ) (Φ_sub : S2BPuncIdx Sel → Euc4 → M) (U_entry : S2BPuncIdx Sel → Set M),
      (∀ p, 0 < c_tot p ∧ c_tot p ≤ 1 / 16) ∧
      (∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_sub p) swFinalGroupA4Usub) ∧
      (∀ p, ∀ z ∈ swFinalGroupA4Usub,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub p z) ∘ Φ_sub p) z)) ∧
      (∀ p, Set.InjOn (Φ_sub p) swFinalGroupA4Usub) ∧
      (∀ p, Φ_sub p '' swFinalGroupA4Usub ⊆ W_req p) ∧
      Pairwise (Disjoint on fun p : S2BPuncIdx Sel => Φ_sub p '' swFinalGroupA4Usub) ∧
      LocallyFinite (fun p : S2BPuncIdx Sel => Φ_sub p '' swFinalGroupA4Usub) ∧
      (∀ p, ∀ z ∈ swFinalGroupA4Usub,
        Φ_sub p z ∈ (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 '' modelPuncturedTorus4D ↔
          ‖euc4SndCLM z‖ ≤ 1) ∧
      (∀ p, ∀ z ∈ swFinalGroupA4Usub,
        ((3 / 8 ≤ |z 1| ∧ |z 1| ≤ 5 / 8) ∨ (1 < ‖euc4SndCLM z‖ ∧ |z 3| ≤ 1 / 2)) →
        Φ_sub p z ∉ v6StepDKbB Qv) ∧
      (∀ p, swFinalGroupA4IsB Sel p = false → Disjoint (Φ_sub p '' swFinalGroupA4Usub) (v6StepDKbB Qv)) ∧
      (∀ p (s₁ s₂ r_v : ℝ) (u : Euc 2), 3 / 4 ≤ r_v → ‖u‖ = 1 →
        (swFinalGroupA4IsB Sel p = false →
          Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
            (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
              (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) (rotAngle2D s₂ torusAntiE0)
              ((1 + c_tot p * (r_v - 1)) • u))) ∧
        (swFinalGroupA4IsB Sel p = true →
          Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
            (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
              (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
              (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
              ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u)))) ∧
      (∀ p, IsOpen (U_entry p) ∧ U_entry p ⊆ Φ_sub p '' swFinalGroupA4Usub) ∧
      (∀ p, (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) (Sel.partner p.1 p.2).1).map
        ⟨(⟨rotAngle2D (t_p p) torusBaseE0, by
            rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩,
          ⟨0, mem_closedBall_self zero_le_one⟩),
          by change rotAngle2D (t_p p) torusBaseE0 ∈ Metric.sphere (0 : Euc 2) 1
             rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩ ∈ U_entry p) := by
  classical
  obtain ⟨hW_cpt, _, hW_pw, hW_lf⟩ := swFinalGroupA4_wedge_compact_pw_lf Sel t_p lam hlam htp hsep
  obtain ⟨U_sep, hUsep_open, hUsep_sub, hUsep_pw⟩ :=
    swRSplice_pairwise_disjoint_open_nhds (fun p => (hW_cpt p).isClosed) hW_pw hW_lf
  let W_int (p : S2BPuncIdx Sel) : Set M := W_req p ∩ U_sep p
  have hWint_open (p : S2BPuncIdx Sel) : IsOpen (W_int p) := (hW_open p).inter (hUsep_open p)
  have hWint_sub (p : S2BPuncIdx Sel) : swFinalGroupA4Wedge Sel p (t_p p) (lam p) ⊆ W_int p :=
    Set.subset_inter (hW_sub p) (hUsep_sub p)
  -- Split into `J_A` (`isB = false`) and `J_B` (`isB = true`).
  let J_A := {p : S2BPuncIdx Sel // swFinalGroupA4IsB Sel p = false}
  let J_B := {p : S2BPuncIdx Sel // swFinalGroupA4IsB Sel p = true}
  have hFinA (t : Σ k : Qv.Q.S.κ, Fin (S1.C k).g) : {p : J_A | swFinalGroupA4Tor Sel p.1 = t}.Finite :=
    ((swFinalGroupA4_isFinite_all_perTorus Sel t).preimage Subtype.val_injective.injOn)
  have hFinB (t : Σ k : Qv.Q.S.κ, Fin (S1.C k).g) : {p : J_B | swFinalGroupA4Tor Sel p.1 = t}.Finite :=
    swFinalGroupA4_isFinite_parB_perTorus Sel t
  obtain ⟨cA, ΦA, UA, hcA, hcdA, hbijA, hinjA, hsubA, _, hlfA, hwallA, hmodA, hformA, hUA, hmemA, _⟩ :=
    swAlphaBody10_simultaneous_parA_regularDocks_entryNhds_and_seams Qv hLift
      hFull.cornerChart_imgBall_pairwise_disjoint S1 h04A.hClear.1.1 h04A.hClear.1.2.1
      (fun p : J_A => swFinalGroupA4Tor Sel p.1)
      (fun p => (s2bParBranchTorusIdx (Sel.partner p.1.1 p.1.2).1).2.2) hFinA
      (fun p => t_p p.1) (fun p => lam p.1)
      (fun p => by
        have hL : ((Sel.partner p.1.1 p.1.2).1).2.1.isLeft = true := by
          have hp2 := p.2
          cases h : ((Sel.partner p.1.1 p.1.2).1).2.1 <;> simp [swFinalGroupA4IsB, h] at hp2 ⊢
        have h1 := htp p.1; rw [hL] at h1; simp only [↓reduceIte] at h1
        linarith [Real.pi_gt_three, (hlam p.1).1])
      (fun p => by
        have hL : ((Sel.partner p.1.1 p.1.2).1).2.1.isLeft = true := by
          have hp2 := p.2
          cases h : ((Sel.partner p.1.1 p.1.2).1).2.1 <;> simp [swFinalGroupA4IsB, h] at hp2 ⊢
        have h1 := htp p.1; rw [hL] at h1; simp only [↓reduceIte] at h1
        linarith [(hlam p.1).1])
      (fun p => (hlam p.1).1) (fun p => (hlam p.1).2)
      (fun p q hpq htor => by
        have hpq' : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
        have hypq := swFinalGroupA4_partner_eq_of_tor_and_side Sel htor (by rw [p.2, q.2])
        have hlt := hsep p.1 q.1 hpq' hypq
        rw [Set.disjoint_left]; intro x hx1 hx2
        rcases lt_or_ge (t_p p.1) (t_p q.1) with hlt' | hge'
        · rw [abs_of_neg (by linarith)] at hlt; linarith [hx1.2, hx2.1]
        · rw [abs_of_nonneg (by linarith)] at hlt; linarith [hx1.1, hx2.2])
      (fun p => W_int p.1) (fun p => hWint_open p.1)
      (fun p => by simpa [swFinalGroupA4Wedge, p.2] using hWint_sub p.1)
  obtain ⟨cB, ΦB, UB, hcB, hcdB, hbijB, hinjB, hsubB, _, hlfB, hmodB, hwallB, hformB, hUB, hmemB, _⟩ :=
    swMultiGlue06A_simultaneous_parB_regularDocks_entryNhds_and_seams Qv hLift
      hFull.cornerChart_imgBall_pairwise_disjoint S1 h04A.hClear.1.1.2.2.1 h04A.hClear.1.2.1
      (fun p : J_B => swFinalGroupA4Tor Sel p.1)
      (fun p => (s2bParBranchTorusIdx (Sel.partner p.1.1 p.1.2).1).2.2) hFinB
      (fun p => t_p p.1) (fun p => lam p.1)
      (fun p => by
        have hL : ((Sel.partner p.1.1 p.1.2).1).2.1.isLeft = false := by
          have hp2 := p.2
          cases h : ((Sel.partner p.1.1 p.1.2).1).2.1 <;> simp [swFinalGroupA4IsB, h] at hp2 ⊢
        have h1 := htp p.1; rw [hL] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
        linarith [(hlam p.1).1])
      (fun p => by
        have hL : ((Sel.partner p.1.1 p.1.2).1).2.1.isLeft = false := by
          have hp2 := p.2
          cases h : ((Sel.partner p.1.1 p.1.2).1).2.1 <;> simp [swFinalGroupA4IsB, h] at hp2 ⊢
        have h1 := htp p.1; rw [hL] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
        linarith [(hlam p.1).1])
      (fun p => (hlam p.1).1) (fun p => (hlam p.1).2)
      (fun p q hpq htor => by
        have hpq' : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
        exact hsep p.1 q.1 hpq' (swFinalGroupA4_partner_eq_of_tor_and_side Sel htor (by rw [p.2, q.2])))
      (fun p => W_int p.1) (fun p => hWint_open p.1)
      (fun p => by simpa [swFinalGroupA4Wedge, p.2] using hWint_sub p.1)
  let c_tot (p : S2BPuncIdx Sel) : ℝ :=
    if h : swFinalGroupA4IsB Sel p = true then cB ⟨p, h⟩
    else cA ⟨p, Bool.eq_false_iff.mpr h⟩
  let Φ_sub (p : S2BPuncIdx Sel) : Euc4 → M :=
    if h : swFinalGroupA4IsB Sel p = true then ΦB ⟨p, h⟩
    else ΦA ⟨p, Bool.eq_false_iff.mpr h⟩
  let U_entry (p : S2BPuncIdx Sel) : Set M :=
    if h : swFinalGroupA4IsB Sel p = true then UB ⟨p, h⟩
    else UA ⟨p, Bool.eq_false_iff.mpr h⟩
  have hSubInt (p : S2BPuncIdx Sel) : Φ_sub p '' swFinalGroupA4Usub ⊆ W_int p := by
    dsimp only [Φ_sub]; split_ifs with h
    · exact hsubB ⟨p, h⟩
    · exact hsubA ⟨p, Bool.eq_false_iff.mpr h⟩
  refine ⟨c_tot, Φ_sub, U_entry,
    fun p => by dsimp only [c_tot]; split_ifs with h; exact hcB ⟨p, h⟩; exact hcA _,
    fun p => by dsimp only [Φ_sub]; split_ifs with h; exact hcdB ⟨p, h⟩; exact hcdA _,
    fun p z hz => by dsimp only [Φ_sub]; split_ifs with h; exact hbijB ⟨p, h⟩ z hz; exact hbijA _ z hz,
    fun p => by dsimp only [Φ_sub]; split_ifs with h; exact hinjB ⟨p, h⟩; exact hinjA _,
    fun p => (hSubInt p).trans Set.inter_subset_left,
    fun p q hpq => (hUsep_pw hpq).mono ((hSubInt p).trans Set.inter_subset_right)
      ((hSubInt q).trans Set.inter_subset_right),
    ?_,
    fun p z hz => by dsimp only [Φ_sub]; split_ifs with h; exact hmodB ⟨p, h⟩ z hz; exact hmodA ⟨p, Bool.eq_false_iff.mpr h⟩ z hz,
    fun p z hz hcond => by
      dsimp only [Φ_sub]; split_ifs with h
      · exact hwallB ⟨p, h⟩ z hz hcond
      · exact Set.disjoint_left.mp (hwallA ⟨p, Bool.eq_false_iff.mpr h⟩) ⟨z, hz, rfl⟩,
    fun p hA => by simp only [Φ_sub, hA, Bool.false_eq_true, ↓reduceDIte]; exact hwallA ⟨p, hA⟩,
    fun p s₁ s₂ r_v u hr hu => ⟨fun hA => by
      simp only [Φ_sub, c_tot, hA, Bool.false_eq_true, ↓reduceDIte]
      exact hformA ⟨p, hA⟩ s₁ s₂ r_v u hr hu,
      fun hB => by
      simp only [Φ_sub, c_tot, hB, ↓reduceDIte]
      exact hformB ⟨p, hB⟩ s₁ s₂ r_v u hr hu⟩,
    fun p => by dsimp only [Φ_sub, U_entry]; split_ifs with h; exact hUB ⟨p, h⟩; exact hUA _,
    fun p => ?_⟩
  · -- Global `LocallyFinite` from `hlfA` + `hlfB`
    intro m
    obtain ⟨VA, hVA, hFA⟩ := hlfA m
    obtain ⟨VB, hVB, hFB⟩ := hlfB m
    refine ⟨VA ∩ VB, Filter.inter_mem hVA hVB, ?_⟩
    refine ((hFA.image Subtype.val).union (hFB.image Subtype.val)).subset fun p ⟨z, hzΦ, hzA, hzB⟩ => ?_
    by_cases h : swFinalGroupA4IsB Sel p = true
    · exact Or.inr ⟨⟨p, h⟩, ⟨z, by simpa [Φ_sub, swFinalGroupA4Usub, h] using hzΦ, hzB⟩, rfl⟩
    · have hA : swFinalGroupA4IsB Sel p = false := Bool.eq_false_iff.mpr h
      exact Or.inl ⟨⟨p, hA⟩, ⟨z, by simpa [Φ_sub, swFinalGroupA4Usub, h] using hzΦ, hzA⟩, rfl⟩
  · -- Boundary anchor `(s2bParBdry (y p)).map (rot (t_p p) e₀, 0) ∈ U_entry p`
    let q_att : attachingRegion :=
      ⟨(⟨rotAngle2D (t_p p) torusBaseE0, by rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩),
        by change rotAngle2D (t_p p) torusBaseE0 ∈ Metric.sphere (0 : Euc 2) 1
           rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩
    have hEqB := swFinalGroupA4_s2bParBdry_eq_torusBasis (oc := oc) (sep := sep) (Sel.partner p.1 p.2).1 q_att
    dsimp only [U_entry]; split_ifs with hB
    · rw [hEqB.2 hB]; exact hmemB ⟨p, hB⟩
    · have hA : swFinalGroupA4IsB Sel p = false := Bool.eq_false_iff.mpr hB
      rw [hEqB.1 hA]; exact hmemA ⟨p, hA⟩

/-- **Master Unified A/B Per-Crossing Dock, Spiral-Routing & `#235` Quarter-Bend Pack (`swFinalGroupA4_perCrossing_dockPack`)**:
Directly from `SwV3BSub32Canonical04AGood` + `hFull`, produces across ALL `p : S2BPuncIdx Sel` (A & B):
1. Separated angles `(t_p, lam)` and pairwise-disjoint locally-finite spiral routing `(r_dock, S_route, Φ_route, δ_loc)`
   avoiding `s2bZopen Qv S1`, `s2bZcore sep (y p)`, `TopAll`, `swFinalE1FullDonorUnion R`, and `Z_user`,
   landing `(G.C (y p)).disc.extMap (r_dock (y p) • rot (t_p p) e₀, w) ∈ U_entry p`;
2. Unified regular injective docks `(c_tot, Φ_sub, U_entry)` inside `N_br (owner p)` clearing
   `TopAll ∪ swFinalE1ThinDonorUnion R ∪ stage3WhitneyObstacle ∪ Z_user`, with centered anchor
   `swFinalGroupA4CenterZ1 Sel p` (`0` for A, `57/200` for B — ZERO pre-`Φ_tor` `z₁`-shift per `#475`/`#476` #3!);
3. Lifted unsheared 2-hit finger pushes `Φ_tor p` (`17/16 ≤ ‖snd‖` kept core) AND globally pairwise-disjoint,
   locally-finite, `v6StepDKbB Qv`-clear, `T_y`-clear, `N_br (owner p)`-contained literal `#235` exterior
   quarter-bend exit rims `(A_plus p, A_minus p)` (`1 < ‖snd‖ < 17/16` on `1 < ‖fst‖`). -/
theorem swFinalGroupA4_perCrossing_dockPack
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (r_src r_ch : S2BPuncIdx Sel → ℝ) (hr_src : ∀ p, 0 < r_src p) (hr_ch : ∀ p, 0 < r_ch p)
    (σ_n : S2BPuncIdx Sel → Bool) (scale dv_fac : S2BPuncIdx Sel → ℝ)
    (hscale0 : ∀ p, 0 < scale p) (hscale_le : ∀ p, scale p ≤ 1 / 8192)
    (hdvf0 : ∀ p, 0 < dv_fac p) (hdvf_le : ∀ p, dv_fac p ≤ 1)
    {Z_user : Set M} (hZ_cl : IsClosed Z_user)
    (hZ_cores : ∀ i, Disjoint (Set.range (G.C i).disc.core) Z_user)
    (hZ_stage1 : ∀ k : Qv.Q.S.κ, Disjoint (S1.T k).stage.toThickened.thickening Z_user) :
    let TopAll : Set M :=
      ⋃ i : Bool × S2BPuncIdx Sel, Set.range (CA_ext i).disc.framing ∪ Set.range (CB_ext i).disc.framing
    let Z_dock_obs : Set M :=
      TopAll ∪ swFinalE1ThinDonorUnion R ∪ stage3WhitneyObstacle P Qv.Q.S.F' ∪ Z_user
    let Z_route_obs : Set M := TopAll ∪ swFinalE1FullDonorUnion R ∪ Z_user
    let y := fun p : S2BPuncIdx Sel => (Sel.partner p.1 p.2).1
    let v₀ := fun p : S2BPuncIdx Sel => (Sel.partner p.1 p.2).2
    let ρ_s : ℝ := 1 / 4096
    let cP : Euc 2 := WithLp.toLp 2 ![(9 / 2) * ρ_s, 0]
    let cM : Euc 2 := WithLp.toLp 2 ![-(9 / 2) * ρ_s, 0]
    ∃ (t_p lam : S2BPuncIdx Sel → ℝ)
      (r_dock : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ)
      (S_route : S2BPuncIdx Sel → Set M) (Φ_route : S2BPuncIdx Sel → SmoothDiffeo4D M)
      (δ_loc : S2BPuncIdx Sel → ℝ)
      (c_tot : S2BPuncIdx Sel → ℝ) (Φ_sub : S2BPuncIdx Sel → Euc4 → M) (U_entry : S2BPuncIdx Sel → Set M)
      (Φ_tor : S2BPuncIdx Sel → SmoothDiffeo4D M)
      (A_plus A_minus : S2BPuncIdx Sel → Cdx25B2RegularAnnulus M),
      -- 1. Separated A/B angles & spiral routing
      (∀ p, 0 < lam p ∧ lam p ≤ 1 / 4) ∧
      (∀ p, if (y p).2.1.isLeft then
          -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 4)
        else
          -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4)) ∧
      (∀ i, G.r_col i < r_dock i ∧ r_dock i < 1) ∧
      (∀ p, IsCompact (S_route p)) ∧
      Pairwise (Disjoint on S_route) ∧
      LocallyFinite S_route ∧
      (∀ p, Disjoint (S_route p) (s2bZopen Qv S1 ∪ s2bZcore sep (y p) ∪ Z_route_obs)) ∧
      (∀ p (x : M), x ∉ S_route p → Φ_route p x = x) ∧
      (∀ p, MapsTo (Φ_route p) (S_route p) (S_route p)) ∧
      (∀ p, 0 < δ_loc p) ∧
      (∀ p (w : Euc 2), ‖w‖ ≤ δ_loc p →
        Φ_route p ((G.C (y p)).disc.extMap (euc2ProdToEuc4 ((v₀ p).1, w))) =
          (G.C (y p)).disc.extMap (euc2ProdToEuc4 (r_dock (y p) • rotAngle2D (t_p p) torusBaseE0, w)) ∧
        Φ_route p ((G.C (y p)).disc.extMap (euc2ProdToEuc4 ((v₀ p).1, w))) ∈ U_entry p) ∧
      -- 2. Unified regular injective docks inside `N_br (owner p) \ Z_dock_obs`
      (∀ p, 0 < c_tot p ∧ c_tot p ≤ 1 / 16) ∧
      (∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_sub p) swFinalGroupA4Usub) ∧
      (∀ p, ∀ z ∈ swFinalGroupA4Usub,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub p z) ∘ Φ_sub p) z)) ∧
      (∀ p, Set.InjOn (Φ_sub p) swFinalGroupA4Usub) ∧
      (∀ p, Φ_sub p '' swFinalGroupA4Usub ⊆ swFinalGroupF_N_br Sel R (swFinalGroupF_owner Sel (true, p))) ∧
      (∀ p, Disjoint (Φ_sub p '' swFinalGroupA4Usub) Z_dock_obs) ∧
      Pairwise (Disjoint on fun p : S2BPuncIdx Sel => Φ_sub p '' swFinalGroupA4Usub) ∧
      LocallyFinite (fun p : S2BPuncIdx Sel => Φ_sub p '' swFinalGroupA4Usub) ∧
      (∀ p, ∀ z ∈ swFinalGroupA4Usub,
        Φ_sub p z ∈ (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 '' modelPuncturedTorus4D ↔
          ‖euc4SndCLM z‖ ≤ 1) ∧
      (∀ p, ∀ z ∈ swFinalGroupA4Usub,
        ((3 / 8 ≤ |z 1| ∧ |z 1| ≤ 5 / 8) ∨ (1 < ‖euc4SndCLM z‖ ∧ |z 3| ≤ 1 / 2)) →
        Φ_sub p z ∉ v6StepDKbB Qv) ∧
      (∀ p, IsOpen (U_entry p) ∧ U_entry p ⊆ Φ_sub p '' swFinalGroupA4Usub) ∧
      -- 3. Lifted unsheared 2-hit finger pushes (`17/16 ≤ ‖snd‖` kept core) & globally disjoint `#235` bends
      (∀ p (u : Euc 2), ‖u‖ ≤ 1 / 64 →
        (17 / 16) * ρ_s ≤ ‖u - cP‖ → (17 / 16) * ρ_s ≤ ‖u - cM‖ →
        ∃ w ∈ swFinalGroupA4Usub, Φ_tor p (Φ_sub p (WithLp.toLp 2 ![(0 : ℝ), u 0, 9 / 8, u 1])) = Φ_sub p w ∧
          ((17 / 16) * ρ_s < ‖u - cP‖ → (17 / 16) * ρ_s < ‖u - cM‖ → (17 / 16 : ℝ) < ‖euc4SndCLM w‖) ∧
          (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖) ∧
      Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel =>
        (if i.1 then A_plus i.2 else A_minus i.2).F '' cdx25B_annulus) ∧
      LocallyFinite (fun i : Bool × S2BPuncIdx Sel =>
        (if i.1 then A_plus i.2 else A_minus i.2).F '' cdx25B_annulus) ∧
      (∀ i : Bool × S2BPuncIdx Sel,
        (if i.1 then A_plus i.2 else A_minus i.2).F '' cdx25B_annulus ⊆ Φ_sub i.2 '' swFinalGroupA4Usub) ∧
      (∀ i : Bool × S2BPuncIdx Sel,
        Disjoint ((if i.1 then A_plus i.2 else A_minus i.2).F '' cdx25B_annulus)
          (v6StepDKbB Qv ∪ Z_dock_obs ∪
            (S1.t (swFinalGroupA4Tor Sel i.2).1).torusMap (swFinalGroupA4Tor Sel i.2).2 '' modelPuncturedTorus4D)) ∧
      (∀ (p : S2BPuncIdx Sel) (q : attachingRegion),
        let s_sig : ℝ := if σ_n p then 1 else -1
        let δ_r : ℝ := dv_fac p * (scale p / 9)
        (A_plus p).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = Φ_sub p (euc2ProdToEuc4
          (WithLp.toLp 2 ![scale p * q.1.2.1 0, 1 / 2 + 1 / 64],
           (67 / 64 + s_sig * δ_r * q.1.2.1 1) • q.1.1.1)) ∧
        (A_minus p).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = Φ_sub p (euc2ProdToEuc4
          (WithLp.toLp 2 ![scale p * q.1.2.1 0, -(1 / 2) - 1 / 64],
           (67 / 64 + s_sig * δ_r * q.1.2.1 1) • tgReflX2D false q.1.1.1))) ∧
      (∀ p,
        (∀ z ∈ cdx25B_annulus, ∃ w ∈ swFinalGroupA4Usub, (A_plus p).F z = Φ_sub p w ∧
          3 / 8 < w 1 ∧ w 1 < 5 / 8 ∧ 1 < ‖euc4SndCLM w‖ ∧ (1 < ‖euc4FstCLM z‖ → ‖euc4SndCLM w‖ < 17 / 16)) ∧
        (∀ z ∈ cdx25B_annulus, ∃ w ∈ swFinalGroupA4Usub, (A_minus p).F z = Φ_sub p w ∧
          -(5 / 8) < w 1 ∧ w 1 < -(3 / 8) ∧ 1 < ‖euc4SndCLM w‖ ∧ (1 < ‖euc4FstCLM z‖ → ‖euc4SndCLM w‖ < 17 / 16))) := by
  classical
  intro TopAll Z_dock_obs Z_route_obs y v₀ ρ_s cP cM
  obtain ⟨hTop_cl, hTop_disj⟩ := swV3BSub32_04B_topAll_isClosed_and_clear h04A
  have hTop_stat := hTop_disj.mono_right Set.subset_union_left
  have hTop_cores := hTop_disj.mono_right Set.subset_union_right
  obtain ⟨hFullD_cl, hThinD_cl, _, _, _, _, hFullD_cores, hThinD_clear, _⟩ :=
    swFinalE1_donorUnions_closed_and_clear h04A
  have hZdock_cl : IsClosed Z_dock_obs :=
    ((hTop_cl.union hThinD_cl).union Qv.Q.S.isClosed_obstacleW).union hZ_cl
  have hZroute_cl : IsClosed Z_route_obs := (hTop_cl.union hFullD_cl).union hZ_cl
  -- Step 1: Separated monotone A/B angles via `Sub24Seal_10`.
  obtain ⟨d, t_max, ε_t, _, Ψ_aff, s_ring, α_ring, t_p, lam,
      hd, ht0, hε0, _, haxis, hinj, hpw, hlf, hZc, hthird, hs_ring, hα_ring, hlam, htp, hsep_full⟩ :=
    sub24Seal10_simultaneous_monotone_dockAngles hFull G Sel r_src r_ch hr_src hr_ch
  have hsep : ∀ p q : S2BPuncIdx Sel, p ≠ q → y p = y q → lam p / 4 + lam q / 4 < |t_p p - t_p q| :=
    fun p q hpq hy => (hsep_full p q hpq hy).2.2
  have hmono : ∀ p q : S2BPuncIdx Sel, p ≠ q → y p = y q →
      α_ring p ≠ α_ring q ∧ (α_ring p < α_ring q ↔ t_p p < t_p q) ∧ |t_p p - t_p q| < 2 * Real.pi := by
    intro p q hpq hy
    obtain ⟨h1, h2, _⟩ := hsep_full p q hpq hy
    refine ⟨h1, h2, ?_⟩
    have hpi := Real.pi_gt_three
    have hb (a : S2BPuncIdx Sel) : -(5 / 4 : ℝ) ≤ t_p a ∧ t_p a ≤ -(1 / 4 : ℝ) := by
      have ha := htp a; split_ifs at ha <;> exact ⟨by linarith [(hlam a).1], by linarith [(hlam a).1]⟩
    rw [abs_lt]; constructor <;> linarith [(hb p).1, (hb p).2, (hb q).1, (hb q).2]
  -- Step 2: Open dock envelopes `W_req p := N_br (owner p) \ Z_dock_obs` containing `swFinalGroupA4Wedge`.
  obtain ⟨_, hW_sub_tor, _, _⟩ := swFinalGroupA4_wedge_compact_pw_lf Sel t_p lam hlam htp hsep
  let W_req (p : S2BPuncIdx Sel) : Set M :=
    swFinalGroupF_N_br Sel R (swFinalGroupF_owner Sel (true, p)) \ Z_dock_obs
  have hWreq_open (p : S2BPuncIdx Sel) : IsOpen (W_req p) :=
    (swFinalGroupF_hN_open Sel R _).sdiff hZdock_cl
  have hWreq_sub (p : S2BPuncIdx Sel) : swFinalGroupA4Wedge Sel p (t_p p) (lam p) ⊆ W_req p := by
    intro z hz
    have hz_tor := hW_sub_tor p hz
    have hz_S1 : z ∈ (S1.T (y p).1).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq]
      exact Or.inr (Set.mem_iUnion.mpr ⟨(swFinalGroupA4Tor Sel p).2, hz_tor⟩)
    refine ⟨swFinalGroupF_partnerStage1_sub_N_br Sel R (swFinalGroupF_owner Sel (true, p)) p.2 hz_S1, ?_⟩
    rintro (((hT | hD) | hK) | hU)
    · exact Set.disjoint_left.mp ((swV3BSub32_04B_staticObs_unpack S1 hTop_stat).1 (y p).1) hT hz_S1
    · exact Set.disjoint_left.mp
        ((swV3BSub32_04B_staticObs_unpack S1 (hThinD_clear.mono_right (Set.subset_union_left.trans Set.subset_union_left))).1 (y p).1)
        hD hz_S1
    · exact Set.disjoint_left.mp ((S1.T (y p).1).stage.toThickened.disjoint_K) hz_S1 hK
    · exact Set.disjoint_left.mp (hZ_stage1 (y p).1) hz_S1 hU
  -- Step 3: Unified A/B regular docks + open `U_entry` via `swFinalGroupA4_unified_AB_docks`.
  obtain ⟨c_tot, Φ_sub, U_entry, hc_tot, hΦ_cd, hΦ_bij, hΦ_inj, hΦ_W, hΦ_pw, hΦ_lf,
      hΦ_mod, hΦ_wall, _, _, hUent, hUent_mem⟩ :=
    swFinalGroupA4_unified_AB_docks hFull h04A t_p lam hlam htp hsep W_req hWreq_open hWreq_sub
  -- Step 4: Simultaneous spiral dock routing into `U_entry` via `Sub24Seal_10`.
  have hZroute_cores (i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      Disjoint (Set.range (G.C i).disc.core) Z_route_obs :=
    ((hTop_cores.symm.mono_left (Set.subset_iUnion (fun x => Set.range (G.C x).disc.core) i)).union_right
      (hFullD_cores.symm.mono_left (Set.subset_iUnion (fun x => Set.range (G.C x).disc.core) i))).union_right
      (hZ_cores i)
  obtain ⟨r_dock, S_route, Φ_route, δ_loc, hrd, hS_cpt, hS_pw, hS_lf, _, hS_Zo, hS_Zc, hS_Zr,
      _, hΦr_fix, hΦr_map, hδ0, hΦr_eq⟩ :=
    sub24Seal10_simultaneous_spiralDock_slides hFull G Sel r_src r_ch hr_src hr_ch
      hd ht0 hε0 haxis hinj hpw hlf hZc hthird hs_ring hα_ring hmono
      hZroute_cl hZroute_cores U_entry (fun p => (hUent p).1) hUent_mem
  -- Step 5: Lifted unsheared 2-hit finger pushes & `#235` quarter-bends via `SwMultiGlue_05B`.
  have hPushEx (p : S2BPuncIdx Sel) :=
    swMultiGlue05_unified_torusDock_unshearedPush (Φ_sub p) (hΦ_cd p) (hΦ_bij p) (hΦ_inj p)
  choose Φ_tor _ _ _ _ _ hTor_core _ using hPushEx
  have hBendEx (p : S2BPuncIdx Sel) :=
    swMultiGlue05_lifted_quarterBends_of_unshearedPush (Φ_sub p) (hΦ_cd p) (hΦ_bij p) (hΦ_inj p)
      (σ_n p) (hscale0 p) (hscale_le p) (hdvf0 p) (hdvf_le p)
  choose A_plus A_minus hB_disj _ _ hB_outP hB_outM hB_P hB_M using hBendEx
  have hBend_sub (i : Bool × S2BPuncIdx Sel) :
      (if i.1 then A_plus i.2 else A_minus i.2).F '' cdx25B_annulus ⊆ Φ_sub i.2 '' swFinalGroupA4Usub := by
    rintro _ ⟨z, hz, rfl⟩
    cases hb : i.1
    · obtain ⟨w, hw, hEq, _⟩ := hB_M i.2 z hz; exact ⟨w, hw, hEq.symm⟩
    · obtain ⟨w, hw, hEq, _⟩ := hB_P i.2 z hz; exact ⟨w, hw, hEq.symm⟩
  refine ⟨t_p, lam, r_dock, S_route, Φ_route, δ_loc, c_tot, Φ_sub, U_entry, Φ_tor, A_plus, A_minus,
    hlam, htp, hrd, hS_cpt, hS_pw, hS_lf,
    fun p => ((hS_Zo p).union_right (hS_Zc p)).union_right (hS_Zr p),
    hΦr_fix, hΦr_map, hδ0, hΦr_eq,
    hc_tot, hΦ_cd, hΦ_bij, hΦ_inj,
    fun p => (hΦ_W p).trans Set.sdiff_subset,
    fun p => Set.disjoint_left.mpr fun _ hz hZ => ((hΦ_W p) hz).2 hZ,
    hΦ_pw, hΦ_lf, hΦ_mod, hΦ_wall, hUent,
    fun p u hu hP hM => by
      obtain ⟨w, hw, hEq, hgt, hge, _, _⟩ := hTor_core p u hu hP hM
      exact ⟨w, hw, hEq, hgt, hge⟩,
    ?_, ?_, hBend_sub, ?_, fun p q => ⟨hB_outP p q, hB_outM p q⟩, fun p => ⟨hB_P p, hB_M p⟩⟩
  · -- Pairwise disjointness of `(A_plus, A_minus)` across ALL `Bool × S2BPuncIdx Sel`
    rintro ⟨b₁, p₁⟩ ⟨b₂, p₂⟩ hne
    by_cases hp : p₁ = p₂
    · subst hp
      cases b₁ <;> cases b₂
      · exact (hne rfl).elim
      · exact (hB_disj p₁).symm
      · exact hB_disj p₁
      · exact (hne rfl).elim
    · exact (hΦ_pw hp).mono (hBend_sub (b₁, p₁)) (hBend_sub (b₂, p₂))
  · -- `LocallyFinite` of `(A_plus, A_minus)` across ALL `Bool × S2BPuncIdx Sel`
    intro m
    obtain ⟨V, hV, hFinP⟩ := hΦ_lf m
    refine ⟨V, hV, ?_⟩
    refine ((Set.finite_univ (α := Bool)).prod hFinP).subset fun i ⟨z, hzB, hzV⟩ =>
      ⟨Set.mem_univ _, ⟨z, hBend_sub i hzB, hzV⟩⟩
  · -- Full wall + `Z_dock_obs` + `T_y` clearance of EVERY `(A_plus, A_minus)`
    rintro ⟨b, p⟩
    refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
    · rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hW
      cases b
      · obtain ⟨w, hw, hEq, hlo, hhi, _⟩ := hB_M p z hz
        simp only [Bool.false_eq_true, ↓reduceIte] at hW; rw [hEq] at hW
        have hab : 3 / 8 ≤ |w 1| ∧ |w 1| ≤ 5 / 8 := by
          rw [abs_of_neg (by linarith)]; exact ⟨by linarith, by linarith⟩
        exact hΦ_wall p w hw (Or.inl hab) hW
      · obtain ⟨w, hw, hEq, hlo, hhi, _⟩ := hB_P p z hz
        simp only [↓reduceIte] at hW; rw [hEq] at hW
        have hab : 3 / 8 ≤ |w 1| ∧ |w 1| ≤ 5 / 8 := by
          rw [abs_of_pos (by linarith)]; exact ⟨by linarith, by linarith⟩
        exact hΦ_wall p w hw (Or.inl hab) hW
    · exact (Set.disjoint_left.mpr fun _ hz hZ => ((hΦ_W p) hz).2 hZ).mono_left (hBend_sub (b, p))
    · rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hT
      cases b
      · obtain ⟨w, hw, hEq, _, _, hsnd, _⟩ := hB_M p z hz
        simp only [Bool.false_eq_true, ↓reduceIte] at hT; rw [hEq, hΦ_mod p w hw] at hT; linarith
      · obtain ⟨w, hw, hEq, _, _, hsnd, _⟩ := hB_P p z hz
        simp only [↓reduceIte] at hT; rw [hEq, hΦ_mod p w hw] at hT; linarith

#print axioms swFinalGroupA4_s2bParBdry_eq_torusBasis
#print axioms swFinalGroupA4_isFinite_parB_perTorus
#print axioms swFinalGroupA4_isFinite_all_perTorus
#print axioms swFinalGroupA4_wedge_compact_pw_lf
#print axioms swFinalGroupA4_unified_AB_docks
#print axioms swFinalGroupA4_perCrossing_dockPack

end UnifiedABPerCrossingPack

end Poincare4DModern.Core
