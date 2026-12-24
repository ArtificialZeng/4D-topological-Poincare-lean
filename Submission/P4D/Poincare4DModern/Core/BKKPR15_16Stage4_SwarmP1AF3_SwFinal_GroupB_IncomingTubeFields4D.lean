/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_08F3_Canonical04ASplitPoleJoinToHP1Av34D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03_ShellToExtTubeDirectSplice4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Supply Ledger Group B: Incoming Tube `A_in` Fields `#17–#25` (+ `#40`)
Discharges verbatim `Sub24_08F3` Group B ledger fields **`#17–#25`** + **`#40`**, pole-rim
preservation, room containment `⊆ W_in i`, and open-annulus containment (`#36`).
All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: 4D Reflection Precomposition for `±` Flank Sign Alignment -/

section ReflectionPrecomp

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

lemma swFinalGroupB_tgRefl4D_euc4ToEuc2Prod (b_u b_n : Bool) (z : Euc4) :
    euc4ToEuc2Prod (tgRefl4D b_u b_n z) =
      (tgReflX2D b_u (euc4ToEuc2Prod z).1, tgReflY2D b_n (euc4ToEuc2Prod z).2) := by
  have hz : z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) := by
    rw [Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
  conv_lhs => rw [hz]
  rw [tgRefl4D_apply, euc4ToEuc2Prod_euc2ProdToEuc4]

lemma swFinalGroupB_tgRefl4D_mem_annulus_iff (b_u b_n : Bool) (z : Euc4) :
    tgRefl4D b_u b_n z ∈ cdx25B_annulus ↔ z ∈ cdx25B_annulus := by
  simp only [cdx25B_annulus, mem_ofPred_eq, swFinalGroupB_tgRefl4D_euc4ToEuc2Prod,
    tgReflX2D_norm, tgReflY2D_norm]

lemma swFinalGroupB_tgRefl4D_mem_openAnnulus_iff (b_u b_n : Bool) (z : Euc4) :
    tgRefl4D b_u b_n z ∈ cdx25B_openAnnulus ↔ z ∈ cdx25B_openAnnulus := by
  simp only [cdx25B_openAnnulus, mem_ofPred_eq, swFinalGroupB_tgRefl4D_euc4ToEuc2Prod,
    tgReflX2D_norm, tgReflY2D_norm]

/-- Precompose a `Cdx25B2RegularAnnulus M` with the 4D reflection `tgRefl4D b_u b_n`. -/
def swFinalGroupB_precompRefl4D (A : Cdx25B2RegularAnnulus M) (b_u b_n : Bool) :
    Cdx25B2RegularAnnulus M :=
  let J : Euc4 →L[ℝ] Euc4 := tgRefl4D b_u b_n
  let hReg := cdx25B2_precomp_regular (M := M) (U := Set.univ) (V := A.U) (F := A.F) (J := J)
    isOpen_univ A.hU A.hcd A.hbij J.contDiff.contDiffOn (fun z _ => by
      rw [ContinuousLinearMap.fderiv]
      exact Function.Involutive.bijective (tgRefl4D_invol b_u b_n))
  { U := Set.univ ∩ J ⁻¹' A.U
    F := A.F ∘ J
    hU := hReg.1
    hSub := fun z hz => ⟨Set.mem_univ z, A.hSub ((swFinalGroupB_tgRefl4D_mem_annulus_iff b_u b_n z).mpr hz)⟩
    hcd := hReg.2.1
    hbij := hReg.2.2
    hinj := fun z₁ hz₁ z₂ hz₂ hEq =>
      (Function.Involutive.bijective (tgRefl4D_invol b_u b_n)).1
        (A.hinj ((swFinalGroupB_tgRefl4D_mem_annulus_iff b_u b_n z₁).mpr hz₁)
          ((swFinalGroupB_tgRefl4D_mem_annulus_iff b_u b_n z₂).mpr hz₂) hEq) }

lemma swFinalGroupB_precompRefl4D_apply_inner (A : Cdx25B2RegularAnnulus M)
    (b_u b_n : Bool) (q : attachingRegion) :
    (swFinalGroupB_precompRefl4D A b_u b_n).F (handleToEuc4 q.1) =
      A.F (euc2ProdToEuc4 (tgReflX2D b_u q.1.1.1, tgReflY2D b_n q.1.2.1)) := by
  change A.F (tgRefl4D b_u b_n (euc2ProdToEuc4 (q.1.1.1, q.1.2.1))) = _
  rw [tgRefl4D_apply]

lemma swFinalGroupB_precompRefl4D_apply_outer (A : Cdx25B2RegularAnnulus M)
    (b_u b_n : Bool) (q : attachingRegion) :
    (swFinalGroupB_precompRefl4D A b_u b_n).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
      A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • tgReflX2D b_u q.1.1.1, tgReflY2D b_n q.1.2.1)) := by
  change A.F (tgRefl4D b_u b_n (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) = _
  rw [tgRefl4D_apply, map_smul]

lemma swFinalGroupB_precompRefl4D_image_annulus (A : Cdx25B2RegularAnnulus M) (b_u b_n : Bool) :
    (swFinalGroupB_precompRefl4D A b_u b_n).F '' cdx25B_annulus = A.F '' cdx25B_annulus := by
  ext y; constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨tgRefl4D b_u b_n z, (swFinalGroupB_tgRefl4D_mem_annulus_iff b_u b_n z).mpr hz, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨tgRefl4D b_u b_n w, (swFinalGroupB_tgRefl4D_mem_annulus_iff b_u b_n w).mpr hw, ?_⟩
    change A.F (tgRefl4D b_u b_n (tgRefl4D b_u b_n w)) = A.F w
    rw [tgRefl4D_invol]

lemma swFinalGroupB_precompRefl4D_image_openAnnulus (A : Cdx25B2RegularAnnulus M) (b_u b_n : Bool) :
    (swFinalGroupB_precompRefl4D A b_u b_n).F '' cdx25B_openAnnulus = A.F '' cdx25B_openAnnulus := by
  ext y; constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨tgRefl4D b_u b_n z, (swFinalGroupB_tgRefl4D_mem_openAnnulus_iff b_u b_n z).mpr hz, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨tgRefl4D b_u b_n w, (swFinalGroupB_tgRefl4D_mem_openAnnulus_iff b_u b_n w).mpr hw, ?_⟩
    change A.F (tgRefl4D b_u b_n (tgRefl4D b_u b_n w)) = A.F w
    rw [tgRefl4D_invol]

lemma swFinalGroupB_precompRefl4D_image_strictInner (A : Cdx25B2RegularAnnulus M) (b_u b_n : Bool) :
    (swFinalGroupB_precompRefl4D A b_u b_n).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} =
      A.F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} := by
  ext y; constructor
  · rintro ⟨z, ⟨hzA, hz1⟩, rfl⟩
    refine ⟨tgRefl4D b_u b_n z, ⟨(swFinalGroupB_tgRefl4D_mem_annulus_iff b_u b_n z).mpr hzA, ?_⟩, rfl⟩
    simpa [swFinalGroupB_tgRefl4D_euc4ToEuc2Prod, tgReflX2D_norm] using hz1
  · rintro ⟨w, ⟨hwA, hw1⟩, rfl⟩
    refine ⟨tgRefl4D b_u b_n w, ⟨(swFinalGroupB_tgRefl4D_mem_annulus_iff b_u b_n w).mpr hwA, ?_⟩, ?_⟩
    · simpa [swFinalGroupB_tgRefl4D_euc4ToEuc2Prod, tgReflX2D_norm] using hw1
    · change A.F (tgRefl4D b_u b_n (tgRefl4D b_u b_n w)) = A.F w
      rw [tgRefl4D_invol]

/-- Direct `SwMultiGlue_05` flank sign-matching lemma: precomposing `A_ext` with `tgRefl4D b_u b_n`
converts an unreflected `#235` shell inner rim into the exact `±` flank exit rim (`b_u = true` for
`+` flank, `b_u = false` for `-` flank, `b_n = σ_out i` for the normal-radial sign). -/
theorem swFinalGroupB_flankRim_match_of_precompRefl4D
    (A_ext : Cdx25B2RegularAnnulus M) (Φ_sub : Euc4 → M)
    (b_u b_n : Bool) (c₀ y₀ R_v δ_eff : ℝ)
    (hRim : ∀ q : attachingRegion,
      A_ext.F (handleToEuc4 q.1) = Φ_sub (euc2ProdToEuc4
        (WithLp.toLp 2 ![c₀ * q.1.2.1 0, y₀], (R_v + δ_eff * q.1.2.1 1) • q.1.1.1)))
    (q : attachingRegion) :
    (swFinalGroupB_precompRefl4D A_ext b_u b_n).F (handleToEuc4 q.1) =
      Φ_sub (euc2ProdToEuc4
        (WithLp.toLp 2 ![c₀ * q.1.2.1 0, y₀],
         (R_v + (if b_n then (1 : ℝ) else -1) * δ_eff * q.1.2.1 1) • tgReflX2D b_u q.1.1.1)) := by
  let u' : ClosedD2 := ⟨tgReflX2D b_u q.1.1.1, mem_closedBall_zero_iff.mpr (by
    rw [tgReflX2D_norm, mem_sphere_zero_iff_norm.mp q.2])⟩
  let v' : ClosedD2 := ⟨tgReflY2D b_n q.1.2.1, mem_closedBall_zero_iff.mpr (by
    rw [tgReflY2D_norm]; exact mem_closedBall_zero_iff.mp q.1.2.2)⟩
  let q' : attachingRegion := ⟨(u', v'), mem_sphere_zero_iff_norm.mpr (by
    change ‖tgReflX2D b_u q.1.1.1‖ = 1
    rw [tgReflX2D_norm, mem_sphere_zero_iff_norm.mp q.2])⟩
  rw [swFinalGroupB_precompRefl4D_apply_inner]
  change A_ext.F (handleToEuc4 q'.1) = _
  rw [hRim q']
  refine congrArg (fun p => Φ_sub (euc2ProdToEuc4 p)) (Prod.ext ?_ ?_)
  · ext i; fin_cases i
    · change c₀ * (tgReflY2D b_n q.1.2.1) 0 = c₀ * q.1.2.1 0
      simp [tgReflY2D]
    · rfl
  · refine congrArg (fun s => s • tgReflX2D b_u q.1.1.1) ?_
    change R_v + δ_eff * (tgReflY2D b_n q.1.2.1) 1 = _
    cases b_n <;> simp [tgReflY2D]

end ReflectionPrecomp

/-! ## Section 2: Generic Two-Annulus Family Joiner & Room Bridge -/

section GenericAnnulusJoin

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Room-engine bridge: deduces all 5 cross-tube PW/LF hypotheses from `W_in`. -/
lemma swFinalGroupB_rooms_to_pw_lf {J : Type*} {W_in : J → Set M}
    {A_bend A_ext : J → Cdx25B2RegularAnnulus M}
    (hWin_pw : Pairwise (Disjoint on W_in)) (hWin_lf : LocallyFinite W_in)
    (hBend_W : ∀ i, (A_bend i).F '' cdx25B_annulus ⊆ W_in i)
    (hExt_W : ∀ i, (A_ext i).F '' cdx25B_annulus ⊆ W_in i) :
    Pairwise (Disjoint on fun i => (A_bend i).F '' cdx25B_annulus) ∧
    LocallyFinite (fun i => (A_bend i).F '' cdx25B_annulus) ∧
    Pairwise (Disjoint on fun i => (A_ext i).F '' cdx25B_annulus) ∧
    LocallyFinite (fun i => (A_ext i).F '' cdx25B_annulus) ∧
    (∀ i j, j ≠ i → Disjoint ((A_bend i).F '' cdx25B_annulus) ((A_ext j).F '' cdx25B_annulus)) :=
  ⟨fun _ _ hij => (hWin_pw hij).mono (hBend_W _) (hBend_W _), hWin_lf.subset hBend_W,
   fun _ _ hij => (hWin_pw hij).mono (hExt_W _) (hExt_W _), hWin_lf.subset hExt_W,
   fun _ _ hji => (hWin_pw hji.symm).mono (hBend_W _) (hExt_W _)⟩

/-- Generic simultaneous two-annulus family splice inside automatic PW+LF open junction rooms. -/
theorem swFinalGroupB_join_annulus_family [SecondCountableTopology M]
    {J Ipos : Type*} {g : Ipos → ℕ}
    {r : M → HalfLine} (hr_cont : Continuous r) (hr_prop : Tendsto r (cocompact M) (cocompact HalfLine))
    (slot : ∀ x : Ipos, Fin (g x) → J)
    (hSlot_inj : Function.Injective (fun p : (x : Ipos) × Fin (g x) => slot p.1 p.2))
    {Z_glob : Set M} (hZglob_cl : IsClosed Z_glob)
    (Obs_x : Ipos → Set M) (hObsx_cl : ∀ x, IsClosed (Obs_x x))
    (N_br : Ipos → Set M) (hN_open : ∀ x, IsOpen (N_br x))
    (W_in W_seam : J → Set M) (hWin_open : ∀ i, IsOpen (W_in i)) (hWseam_open : ∀ i, IsOpen (W_seam i))
    (A_bend A_ext : J → Cdx25B2RegularAnnulus M)
    (hSeam_be : ∀ i (q : attachingRegion),
      (A_bend i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = (A_ext i).F (handleToEuc4 q.1))
    (hBend_pw : Pairwise (Disjoint on fun i => (A_bend i).F '' cdx25B_annulus))
    (hBend_lf : LocallyFinite (fun i => (A_bend i).F '' cdx25B_annulus))
    (hExt_pw : Pairwise (Disjoint on fun i => (A_ext i).F '' cdx25B_annulus))
    (hExt_lf : LocallyFinite (fun i => (A_ext i).F '' cdx25B_annulus))
    (hBend_open_ownExt : ∀ i, Disjoint ((A_bend i).F '' cdx25B_openAnnulus) ((A_ext i).F '' cdx25B_annulus))
    (hBend_otherExt : ∀ i j, j ≠ i → Disjoint ((A_bend i).F '' cdx25B_annulus) ((A_ext j).F '' cdx25B_annulus))
    (hExt_disj_Z : ∀ i, Disjoint ((A_ext i).F '' cdx25B_annulus) Z_glob)
    (hExt_obs : ∀ x j, Disjoint ((A_ext (slot x j)).F '' cdx25B_annulus) (Obs_x x))
    (hExt_N : ∀ x j, (A_ext (slot x j)).F '' cdx25B_annulus ⊆ N_br x)
    (hExt_W : ∀ i, (A_ext i).F '' cdx25B_annulus ⊆ W_in i)
    (hSeam_in_Wseam : ∀ i (q : attachingRegion), (A_ext i).F (handleToEuc4 q.1) ∈ W_seam i) :
    ∃ (A_in : J → Cdx25B2RegularAnnulus M) (V_join : J → Set M),
      (∀ i (q : attachingRegion), (A_in i).F (handleToEuc4 q.1) = (A_bend i).F (handleToEuc4 q.1)) ∧
      (∀ i (q : attachingRegion),
        (A_in i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          (A_ext i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) ∧
      Pairwise (Disjoint on fun i => (A_in i).F '' cdx25B_annulus) ∧
      LocallyFinite (fun i => (A_in i).F '' cdx25B_annulus) ∧
      (∀ i, (A_in i).F '' cdx25B_annulus ⊆
        (A_bend i).F '' cdx25B_annulus ∪ V_join i ∪ (A_ext i).F '' cdx25B_annulus) ∧
      (∀ i, (A_in i).F '' cdx25B_openAnnulus ⊆
        (A_bend i).F '' cdx25B_annulus ∪ V_join i ∪ (A_ext i).F '' cdx25B_openAnnulus) ∧
      (∀ i, (A_in i).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ⊆
        (A_bend i).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ∪
          V_join i ∪ (A_ext i).F '' cdx25B_annulus) ∧
      (∀ i, Disjoint (V_join i) Z_glob) ∧
      (∀ i, V_join i ⊆ W_in i ∩ W_seam i) ∧
      (∀ x j, V_join (slot x j) ⊆ N_br x) ∧
      (∀ x j, Disjoint (V_join (slot x j)) (Obs_x x)) := by
  classical
  let P_idx := (x : Ipos) × Fin (g x)
  let JointCore (i : J) : Set M := (A_bend i).F '' cdx25B_annulus ∪ (A_ext i).F '' cdx25B_annulus
  have hJoint_cl (i : J) : IsClosed (JointCore i) :=
    (cdx25B_regular_annulus_compact (A_bend i)).isClosed.union
      (cdx25B_regular_annulus_compact (A_ext i)).isClosed
  have hJoint_pw : Pairwise (Disjoint on JointCore) := fun i j hij =>
    ((hBend_pw hij).union_right (hBend_otherExt i j hij.symm)).union_left
      ((hBend_otherExt j i hij).symm.union_right (hExt_pw hij))
  have hJoint_lf : LocallyFinite JointCore := fun y => by
    obtain ⟨U1, hU1, hF1⟩ := hBend_lf y
    obtain ⟨U2, hU2, hF2⟩ := hExt_lf y
    refine ⟨U1 ∩ U2, Filter.inter_mem hU1 hU2, (hF1.union hF2).subset ?_⟩
    rintro i ⟨z, h1 | h2, hz1, hz2⟩
    exacts [Or.inl ⟨z, h1, hz1⟩, Or.inr ⟨z, h2, hz2⟩]
  obtain ⟨U_j, hUj_open, hJoint_sub_U, hUj_pw⟩ :=
    swRSplice_pairwise_disjoint_open_nhds hJoint_cl hJoint_pw hJoint_lf
  let W_lf (i : J) : Set M := ⋃ y ∈ JointCore i, r ⁻¹' Metric.ball (r y) 1
  have hWlf_open (i : J) : IsOpen (W_lf i) :=
    isOpen_biUnion fun _ _ => Metric.isOpen_ball.preimage hr_cont
  have hJoint_sub_Wlf (i : J) : JointCore i ⊆ W_lf i := fun y hy =>
    Set.mem_biUnion hy (Metric.mem_ball_self zero_lt_one)
  have hWlf_lf : LocallyFinite W_lf := by
    let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    refine locallyFinite_of_proper_r_proximity hr_cont hr_prop hJoint_lf fun R_b =>
      ⟨R_b + 1, fun i y hy hR => ?_⟩
    rcases Set.mem_iUnion₂.mp hy with ⟨z, hz, hball⟩
    have hd : |(r y).1 - (r z).1| < 1 := by
      simpa [Subtype.dist_eq, Real.dist_eq] using Metric.mem_ball.mp hball
    exact ⟨z, hz, by linarith [(abs_lt.mp hd).1]⟩
  let V_join (i : J) : Set M :=
    if h : ∃ p : P_idx, slot p.1 p.2 = i then
      U_j i ∩ W_lf i ∩ Z_globᶜ ∩ (W_in i ∩ W_seam i) ∩ N_br h.choose.1 ∩ (Obs_x h.choose.1)ᶜ
    else
      U_j i ∩ W_lf i ∩ Z_globᶜ ∩ (W_in i ∩ W_seam i)
  have hV_open (i : J) : IsOpen (V_join i) := by
    dsimp only [V_join]; split_ifs with h
    · exact (((((hUj_open i).inter (hWlf_open i)).inter hZglob_cl.isOpen_compl).inter
        ((hWin_open i).inter (hWseam_open i))).inter (hN_open h.choose.1)).inter
        (hObsx_cl h.choose.1).isOpen_compl
    · exact (((hUj_open i).inter (hWlf_open i)).inter hZglob_cl.isOpen_compl).inter
        ((hWin_open i).inter (hWseam_open i))
  have hV_base (i : J) : V_join i ⊆ U_j i ∩ W_lf i ∩ Z_globᶜ ∩ (W_in i ∩ W_seam i) := by
    dsimp only [V_join]; split_ifs
    · exact fun _ h => h.1.1
    · exact Subset.rfl
  have hV_slot (x : Ipos) (j : Fin (g x)) :
      V_join (slot x j) =
        U_j (slot x j) ∩ W_lf (slot x j) ∩ Z_globᶜ ∩ (W_in (slot x j) ∩ W_seam (slot x j)) ∩
          N_br x ∩ (Obs_x x)ᶜ := by
    dsimp only [V_join]
    have hex : ∃ p : P_idx, slot p.1 p.2 = slot x j := ⟨⟨x, j⟩, rfl⟩
    rw [dite_eq_left hex]
    have hp : hex.choose = ⟨x, j⟩ := hSlot_inj hex.choose_spec
    rw [hp]
  have hRim_in_V (i : J) (q : attachingRegion) : (A_ext i).F (handleToEuc4 q.1) ∈ V_join i := by
    have hq1 : handleToEuc4 q.1 ∈ cdx25B_annulus := by
      simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q
    have hm : (A_ext i).F (handleToEuc4 q.1) ∈ (A_ext i).F '' cdx25B_annulus := ⟨_, hq1, rfl⟩
    have hBase : (A_ext i).F (handleToEuc4 q.1) ∈ U_j i ∩ W_lf i ∩ Z_globᶜ ∩ (W_in i ∩ W_seam i) :=
      ⟨⟨⟨hJoint_sub_U i (Or.inr hm), hJoint_sub_Wlf i (Or.inr hm)⟩,
        Set.disjoint_left.mp (hExt_disj_Z i) hm⟩, ⟨hExt_W i hm, hSeam_in_Wseam i q⟩⟩
    dsimp only [V_join]; split_ifs with h
    · have hs : slot h.choose.1 h.choose.2 = i := h.choose_spec
      have hN := hExt_N h.choose.1 h.choose.2
      have hO := hExt_obs h.choose.1 h.choose.2
      rw [hs] at hN hO
      exact ⟨⟨hBase, hN hm⟩, Set.disjoint_left.mp hO hm⟩
    · exact hBase
  choose A_in hIn_eq hOut_eq hSub hOpen hStrict using fun i : J =>
    sub24_08D_join_two_regular_annuli (A_bend i) (A_ext i) (hV_open i) (hSeam_be i)
      (hBend_open_ownExt i) (hRim_in_V i)
  have hA_U (i : J) : (A_in i).F '' cdx25B_annulus ⊆ U_j i :=
    (hSub i).trans (Set.union_subset
      (Set.union_subset (Set.subset_union_left.trans (hJoint_sub_U i))
        ((hV_base i).trans (fun _ h => h.1.1.1)))
      (Set.subset_union_right.trans (hJoint_sub_U i)))
  have hA_Wlf (i : J) : (A_in i).F '' cdx25B_annulus ⊆ W_lf i :=
    (hSub i).trans (Set.union_subset
      (Set.union_subset (Set.subset_union_left.trans (hJoint_sub_Wlf i))
        ((hV_base i).trans (fun _ h => h.1.1.2)))
      (Set.subset_union_right.trans (hJoint_sub_Wlf i)))
  exact ⟨A_in, V_join, hIn_eq, hOut_eq,
    fun _ _ hij => (hUj_pw hij).mono (hA_U _) (hA_U _),
    hWlf_lf.subset hA_Wlf, hSub, hOpen, hStrict,
    fun i => Set.disjoint_left.mpr fun _ hV => (hV_base i hV).1.2,
    fun i => (hV_base i).trans (fun _ h => h.2),
    fun x j _ hV => by rw [hV_slot x j] at hV; exact hV.1.2,
    fun x j => Set.disjoint_left.mpr fun _ hV => by rw [hV_slot x j] at hV; exact hV.2⟩

end GenericAnnulusJoin

/-! ## Section 3: `#23` Obstacle Containment & Master Group B Supply (`#17–#25` + `#40`) -/

section GroupBSupply

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Verbatim `#23` branch obstacle union lies inside `SwP1Wire_03`'s 7-term clearance union. -/
theorem swFinalGroupB_obs_subset_swP1Wire03_clear
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    {Z_glob : Set M}
    (hNeckSlab : (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) ⊆ Z_glob)
    (hCrescent : extra05E_crescentUnion Qv ⊆ Z_glob) :
    swBBPush06ParBranchP1Obs sep x ∪ (S1.T x.1).stage.toThickened.thickening ∪
      stage3WhitneyObstacle P Qv.Q.S.F' ∪ v6StepDKbB Qv ⊆
      (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
        stage3WhitneyObstacle P Qv.Q.S.F' ∪
        (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪ Set.range (sep.M_B1 m).disc.core) ∪
        v6StepDKbB Qv ∪
        s2bLocalFillGropeUnion S1 ∪
        (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap) ∪
        Z_glob := by
  rintro y (((hP1 | hOwnT) | hWhit) | hKb)
  · rcases hP1 with (((((hForT | hGrope) | hOwnCol) | hForCol) | hExact) | hCres)
    · rcases mem_iUnion.mp hForT with ⟨l, hl⟩
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨l.1, hl⟩))))))
    · exact Or.inl (Or.inl (Or.inr hGrope))
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨x.1, Set.image_subset_range _ _ hOwnCol⟩))
    · rcases mem_iUnion.mp hForCol with ⟨l, hl⟩
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨l.1, hl⟩))
    · rcases mem_iUnion.mp hExact with ⟨m, hm⟩
      rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)] at hm
      rcases hm with hNS | ⟨u, _, rfl⟩
      · exact Or.inr (hNeckSlab (mem_iUnion.mpr ⟨m, hNS⟩))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, Or.inr ⟨u, rfl⟩⟩)))))
    · exact Or.inr (hCrescent hCres)
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨x.1, hOwnT⟩))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hWhit)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr hKb)))

/-- Master Group B theorem splicing `A_bend` + `A_ext` into `A_in`, closing verbatim `Sub24_08F3`
ledger fields `#17–#25` + `#40` + pole rim + `W_in` room + `#36` open-annulus containment. -/
theorem swFinalGroupB_incomingTubes_fields_17_to_25
    {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
    {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (C : ∀ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
      SmoothCap4D (extra05E_sub25_parBdry x.1))
    (g : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℕ)
    (u : ∀ x, Fin (g x) → Euc 2) (δ : ∀ x, Fin (g x) → ℝ)
    (hBase_lf : LocallyFinite (fun x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} =>
      (C x).disc.framing '' {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}))
    (slot : ∀ x, Fin (g x) → Bool × S2BPuncIdx Sel)
    (hSlot_inj : Function.Injective (fun p : (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}) × Fin (g x) =>
      slot p.1 p.2))
    (N_br : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → Set M)
    (hN_open : ∀ x, IsOpen (N_br x))
    (W_in W_seam : Bool × S2BPuncIdx Sel → Set M)
    (hWin_open : ∀ i, IsOpen (W_in i))
    (hWseam_open : ∀ i, IsOpen (W_seam i))
    (A_bend A_ext : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M)
    (hSeam_be : ∀ (i : Bool × S2BPuncIdx Sel) (q : attachingRegion),
      (A_bend i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = (A_ext i).F (handleToEuc4 q.1))
    (hRim_bend : ∀ x (j : Fin (g x)) (q : attachingRegion),
      (A_bend (slot x j)).F (handleToEuc4 q.1) =
        (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)))
    (hBend_pw : Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel => (A_bend i).F '' cdx25B_annulus))
    (hBend_lf : LocallyFinite (fun i : Bool × S2BPuncIdx Sel => (A_bend i).F '' cdx25B_annulus))
    (hExt_pw : Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel => (A_ext i).F '' cdx25B_annulus))
    (hExt_lf : LocallyFinite (fun i : Bool × S2BPuncIdx Sel => (A_ext i).F '' cdx25B_annulus))
    (hBend_open_ownExt : ∀ i : Bool × S2BPuncIdx Sel,
      Disjoint ((A_bend i).F '' cdx25B_openAnnulus) ((A_ext i).F '' cdx25B_annulus))
    (hBend_otherExt : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
      Disjoint ((A_bend i).F '' cdx25B_annulus) ((A_ext j).F '' cdx25B_annulus))
    (hBend_disj_allD : ∀ i j : Bool × S2BPuncIdx Sel,
      Disjoint ((A_bend i).F '' cdx25B_annulus)
        ((((R j.1).torus j.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    (hExt_disj_allD : ∀ i j : Bool × S2BPuncIdx Sel,
      Disjoint ((A_ext i).F '' cdx25B_annulus)
        ((((R j.1).torus j.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    (hBend_disj_ownBase : ∀ x (j : Fin (g x)),
      Disjoint ((A_bend (slot x j)).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖})
        ((C x).disc.framing '' {p : StandardHandle | ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖}))
    (hBend_disj_otherBase : ∀ x y (j : Fin (g x)), x ≠ y →
      Disjoint ((A_bend (slot x j)).F '' cdx25B_annulus)
        ((C y).disc.framing '' {p : StandardHandle | ∀ l : Fin (g y), δ y l ≤ ‖(p.1 : Euc 2) - u y l‖}))
    (hExt_disj_allBase : ∀ (i : Bool × S2BPuncIdx Sel)
      (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}),
      Disjoint ((A_ext i).F '' cdx25B_annulus)
        ((C x).disc.framing '' {p : StandardHandle | ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖}))
    (hBend_obs : ∀ x (j : Fin (g x)),
      Disjoint ((A_bend (slot x j)).F '' cdx25B_annulus)
        (swBBPush06ParBranchP1Obs sep x.1 ∪ (S1.T x.1.1).stage.toThickened.thickening ∪
          stage3WhitneyObstacle P Qv.Q.S.F' ∪ v6StepDKbB Qv))
    (hExt_obs : ∀ x (j : Fin (g x)),
      Disjoint ((A_ext (slot x j)).F '' cdx25B_annulus)
        (swBBPush06ParBranchP1Obs sep x.1 ∪ (S1.T x.1.1).stage.toThickened.thickening ∪
          stage3WhitneyObstacle P Qv.Q.S.F' ∪ v6StepDKbB Qv))
    (hBend_zero : ∀ (i : Bool × S2BPuncIdx Sel)
      (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P y = ∅}),
      Disjoint ((A_bend i).F '' cdx25B_annulus) (Set.range (G.C y.1).disc.core))
    (hExt_zero : ∀ (i : Bool × S2BPuncIdx Sel)
      (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P y = ∅}),
      Disjoint ((A_ext i).F '' cdx25B_annulus) (Set.range (G.C y.1).disc.core))
    (hTop_core_bend : ∀ i j : Bool × S2BPuncIdx Sel,
      Disjoint ((CA_ext i).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2} ∪
        (CB_ext i).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
        ((A_bend j).F '' cdx25B_annulus))
    (hTop_core_ext : ∀ i j : Bool × S2BPuncIdx Sel,
      Disjoint ((CA_ext i).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2} ∪
        (CB_ext i).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
        ((A_ext j).F '' cdx25B_annulus))
    (hBend_N : ∀ x (j : Fin (g x)), (A_bend (slot x j)).F '' cdx25B_annulus ⊆ N_br x)
    (hExt_N : ∀ x (j : Fin (g x)), (A_ext (slot x j)).F '' cdx25B_annulus ⊆ N_br x)
    (hBend_W : ∀ i : Bool × S2BPuncIdx Sel, (A_bend i).F '' cdx25B_annulus ⊆ W_in i)
    (hExt_W : ∀ i : Bool × S2BPuncIdx Sel, (A_ext i).F '' cdx25B_annulus ⊆ W_in i)
    (hSeam_in_Wseam : ∀ (i : Bool × S2BPuncIdx Sel) (q : attachingRegion),
      (A_ext i).F (handleToEuc4 q.1) ∈ W_seam i) :
    ∃ A_in : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M,
      (∀ x (j : Fin (g x)) (q : attachingRegion),
        (A_in (slot x j)).F (handleToEuc4 q.1) =
          (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1))) ∧
      (∀ (i : Bool × S2BPuncIdx Sel) (q : attachingRegion),
        (A_in i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          (A_ext i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) ∧
      Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel => (A_in i).F '' cdx25B_annulus) ∧
      LocallyFinite (fun i : Bool × S2BPuncIdx Sel => (A_in i).F '' cdx25B_annulus) ∧
      (∀ i j : Bool × S2BPuncIdx Sel,
        Disjoint ((A_in i).F '' cdx25B_annulus)
          ((((R j.1).torus j.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)) ∧
      (∀ x (j : Fin (g x)),
        Disjoint ((A_in (slot x j)).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖})
          ((C x).disc.framing '' {p : StandardHandle | ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖})) ∧
      (∀ x y (j : Fin (g x)), x ≠ y →
        Disjoint ((A_in (slot x j)).F '' cdx25B_annulus)
          ((C y).disc.framing '' {p : StandardHandle | ∀ l : Fin (g y), δ y l ≤ ‖(p.1 : Euc 2) - u y l‖})) ∧
      (∀ x (j : Fin (g x)),
        Disjoint ((A_in (slot x j)).F '' cdx25B_annulus)
          (swBBPush06ParBranchP1Obs sep x.1 ∪ (S1.T x.1.1).stage.toThickened.thickening ∪
            stage3WhitneyObstacle P Qv.Q.S.F' ∪ v6StepDKbB Qv)) ∧
      (∀ (i : Bool × S2BPuncIdx Sel)
        (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P y = ∅}),
        Disjoint ((A_in i).F '' cdx25B_annulus) (Set.range (G.C y.1).disc.core)) ∧
      (∀ x (j : Fin (g x)), (A_in (slot x j)).F '' cdx25B_annulus ⊆ N_br x) ∧
      (∀ i j : Bool × S2BPuncIdx Sel,
        Disjoint ((CA_ext i).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2} ∪
          (CB_ext i).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
          ((A_in j).F '' cdx25B_annulus)) ∧
      (∀ i : Bool × S2BPuncIdx Sel, (A_in i).F '' cdx25B_annulus ⊆ W_in i) ∧
      (∀ i : Bool × S2BPuncIdx Sel,
        (A_in i).F '' cdx25B_openAnnulus ⊆
          (A_bend i).F '' cdx25B_annulus ∪ (W_in i ∩ W_seam i) ∪ (A_ext i).F '' cdx25B_openAnnulus) := by
  classical
  let I := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  let Ipos := {x : I // Sel.P x ≠ ∅}
  let J := Bool × S2BPuncIdx Sel
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let BasePunc (x : Ipos) : Set M :=
    (C x).disc.framing '' {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}
  let D_thin (i : J) : Set M :=
    (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D
  have hD_sub_full (i : J) : D_thin i ⊆ ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, modelPuncturedTorus4D_subset_swarmFullThickTorus4D
      (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz), rfl⟩
  have hBase_cl (x : Ipos) : IsClosed (BasePunc x) := by
    have hS : IsClosed {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} := by
      rw [show {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} =
          ⋂ j : Fin (g x), {p : StandardHandle | δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} by ext p; simp]
      exact isClosed_iInter fun j => isClosed_le continuous_const
        (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)
    exact (hS.isCompact.image (C x).disc.framing.continuous).isClosed
  let BaseAll : Set M := ⋃ x : Ipos, BasePunc x
  let D_all : Set M := ⋃ k : J, D_thin k
  let Z_zero : Set M := ⋃ y : {y : I // Sel.P y = ∅}, Set.range (G.C y.1).disc.core
  let TopCores : Set M := ⋃ k : J, Set.range (CA_ext k).disc.core ∪ Set.range (CB_ext k).disc.core
  let Z_glob : Set M := BaseAll ∪ D_all ∪ Z_zero ∪ TopCores
  have hZglob_cl : IsClosed Z_glob := by
    refine (((hBase_lf.isClosed_iUnion hBase_cl).union ?_).union ?_).union ?_
    · exact (h04A.hR_lf.subset hD_sub_full).isClosed_iUnion fun k =>
        (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
          (((R k.1).torus k.2).htor_cd.continuousOn.comp
            ((contDiffOn_torusNormalScale (1 / 2)).continuousOn.mono modelPuncturedTorus4D_subset_openDom)
            fun _ hz => ((R k.1).torus k.2).htor_dom_full
              (modelPuncturedTorus4D_subset_swarmFullThickTorus4D
                (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz)))).isClosed
    · exact ((G.lf.comp_injective Subtype.val_injective).subset fun y =>
        (G.C y.1).disc.range_core_subset).isClosed_iUnion fun y =>
          (isCompact_range (G.C y.1).disc.core.continuous).isClosed
    · exact (h04A.hTop_lf.subset fun k => Set.union_subset_union (CA_ext k).disc.range_core_subset
        (CB_ext k).disc.range_core_subset).isClosed_iUnion fun k =>
        (isCompact_range (CA_ext k).disc.core.continuous).isClosed.union
          (isCompact_range (CB_ext k).disc.core.continuous).isClosed
  let Obs_x (x : Ipos) : Set M :=
    swBBPush06ParBranchP1Obs sep x.1 ∪ (S1.T x.1.1).stage.toThickened.thickening ∪
      stage3WhitneyObstacle P Qv.Q.S.F' ∪ v6StepDKbB Qv
  have hObsx_cl (x : Ipos) : IsClosed (Obs_x x) :=
    (((swBBPush06_actualParBranch_P1Obs_isClosed hFull sep x.1).union
      (S1.T x.1.1).stage.toThickened.isCompact_thickening.isClosed).union
      Qv.Q.S.isClosed_obstacleW).union (bdyV2_v6StepDKbB_isClosed Qv)
  have hExt_disj_Z (i : J) : Disjoint ((A_ext i).F '' cdx25B_annulus) Z_glob := by
    refine Set.disjoint_left.mpr ?_
    rintro y hy (((hB | hD) | hZ) | hT)
    · rcases Set.mem_iUnion.mp hB with ⟨x, hx⟩
      exact Set.disjoint_left.mp (hExt_disj_allBase i x) hy hx
    · rcases Set.mem_iUnion.mp hD with ⟨k, hk⟩
      exact Set.disjoint_left.mp (hExt_disj_allD i k) hy hk
    · rcases Set.mem_iUnion.mp hZ with ⟨z, hz⟩
      exact Set.disjoint_left.mp (hExt_zero i z) hy hz
    · rcases Set.mem_iUnion.mp hT with ⟨k, hA | hB⟩
      · exact Set.disjoint_left.mp
          (cdxSolUltra_capCore_disj_of_openCore_and_attaching (CA_ext k)
            ((hTop_core_ext k i).mono_left Set.subset_union_left)
            ((hExt_disj_allD i k).symm.mono_left (by
              rintro _ ⟨q', rfl⟩
              exact ⟨torusBasisAMap q', (torusBasis_mem_and_not_bdry.1 q').1, rfl⟩)))
          hA hy
      · exact Set.disjoint_left.mp
          (cdxSolUltra_capCore_disj_of_openCore_and_attaching (CB_ext k)
            ((hTop_core_ext k i).mono_left Set.subset_union_right)
            ((hExt_disj_allD i k).symm.mono_left (by
              rintro _ ⟨q', rfl⟩
              exact ⟨torusBasisBMap q', (torusBasis_mem_and_not_bdry.2 q').1, rfl⟩)))
          hB hy
  obtain ⟨A_in, V_join, hIn_eq, hOut_eq, hIn_pw, hIn_lf, hSub, hOpen, hStrict,
      hV_Z, hV_W, hV_N, hV_obs⟩ :=
    swFinalGroupB_join_annulus_family P.continuous_r P.proper_r slot hSlot_inj
      hZglob_cl Obs_x hObsx_cl N_br hN_open W_in W_seam hWin_open hWseam_open
      A_bend A_ext hSeam_be hBend_pw hBend_lf hExt_pw hExt_lf hBend_open_ownExt hBend_otherExt
      hExt_disj_Z hExt_obs hExt_N hExt_W hSeam_in_Wseam
  refine ⟨A_in, fun x j q => (hIn_eq (slot x j) q).trans (hRim_bend x j q), hOut_eq,
    hIn_pw, hIn_lf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact Disjoint.mono_left (hSub i) (Disjoint.union_left (Disjoint.union_left (hBend_disj_allD i j)
      ((hV_Z i).mono_right ((Set.subset_iUnion D_thin j).trans
        (Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_left)))))
      (hExt_disj_allD i j))
  · intro x j
    exact Disjoint.mono_left (hStrict (slot x j))
      (Disjoint.union_left (Disjoint.union_left (hBend_disj_ownBase x j)
        ((hV_Z (slot x j)).mono_right ((Set.subset_iUnion BasePunc x).trans
          (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)))))
        (hExt_disj_allBase (slot x j) x))
  · intro x y j hxy
    exact Disjoint.mono_left (hSub (slot x j))
      (Disjoint.union_left (Disjoint.union_left (hBend_disj_otherBase x y j hxy)
        ((hV_Z (slot x j)).mono_right ((Set.subset_iUnion BasePunc y).trans
          (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)))))
        (hExt_disj_allBase (slot x j) y))
  · intro x j
    exact Disjoint.mono_left (hSub (slot x j))
      (Disjoint.union_left (Disjoint.union_left (hBend_obs x j) (hV_obs x j)) (hExt_obs x j))
  · intro i y
    exact Disjoint.mono_left (hSub i)
      (Disjoint.union_left (Disjoint.union_left (hBend_zero i y)
        ((hV_Z i).mono_right ((Set.subset_iUnion (fun z : {z : I // Sel.P z = ∅} =>
          Set.range (G.C z.1).disc.core) y).trans
          (Set.subset_union_right.trans Set.subset_union_left))))
        (hExt_zero i y))
  · intro x j
    exact (hSub (slot x j)).trans (Set.union_subset
      (Set.union_subset (hBend_N x j) (hV_N x j)) (hExt_N x j))
  · intro k i
    exact Disjoint.mono_right (hSub i)
      (Disjoint.union_right (Disjoint.union_right (hTop_core_bend k i)
        ((hV_Z i).symm.mono_left ((Set.union_subset_union (Set.image_subset_range _ _)
          (Set.image_subset_range _ _)).trans
          ((Set.subset_iUnion (fun m : J => Set.range (CA_ext m).disc.core ∪
            Set.range (CB_ext m).disc.core) k).trans Set.subset_union_right))))
        (hTop_core_ext k i))
  · intro i
    exact (hSub i).trans (Set.union_subset
      (Set.union_subset (hBend_W i) ((hV_W i).trans Set.inter_subset_left)) (hExt_W i))
  · intro i
    exact (hOpen i).trans (Set.union_subset_union_left _ (Set.union_subset_union_right _ (hV_W i)))

end GroupBSupply

end Poincare4DModern.Core
