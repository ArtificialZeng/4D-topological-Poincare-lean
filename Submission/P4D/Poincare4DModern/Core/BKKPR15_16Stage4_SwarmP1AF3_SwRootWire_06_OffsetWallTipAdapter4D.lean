/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_05_FiberImageRealWallAdapter4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Root Integration Module 06 (`SwRootWire_06`): Half-Offset Wall-Tip & Own-Boundary Exclusion Adapter (`GPT-V3B-39`)

Operationalizes `GPT-V3B-39` (`BoundaryTipAudit.lean`) directly on top of compiled
`SwCaseAAlt_05` + `SwRootWire_05`:

1. **`swRootWire_cap_interior_cannot_land_on_own_boundary`** & **`swRootWire_selected_self_tip_exclusion`**:
   formal `SmoothCap4D.open_disj_bdy` guard explaining why a self-hit (`x = y`) patched cap cannot
   place any interior normal-disk point onto the original partner's attaching core circle `s = 1`.
2. **`swRootWire_halfOffset_theta_e_bounds`**: for any Stage-1 `.parallelTorus l sgn α ρ` branch
   under `P1AStage4Stage1Clear ε Z S1`, taking the half-offset contact chart
   `α' = α / 2`, `θ = Real.arcsin (-(8 * (α / 2)))`, `|e| ≤ α` keeps the physical branch `(α, ρ)`
   untouched and certifies `0 < α ≤ 1 / 200`, `ρ ≤ α / 8`, `|θ| ≤ 3 / 4`, `|e| ≤ 1 / 4`, and
   `Real.sin θ = -(4 * α)`.
3. **`swRootWire_halfOffset_fullFiber_avoids_own_B_attachment`** & **`swRootWire_halfOffset_fullFiber_avoids_parBdry_B`**:
   proves that EVERY point `z = swCaseAAltRealWallChart Qv l θ θ₀ e ![ru, w, n₀, n₁]`
   (`0 < ru ≤ 3/2`, `|w| ≤ 2`, `n : ClosedD2`) simultaneously satisfies:
   - exact literal full-width `v6StepDKbB Qv` membership (`z ∈ v6StepDKbB Qv ↔ ru = 1 ∧ w^2 + sin² θ ≤ 1`),
   - exact full-`ClosedD2` `hFiber_iff`,
   - strict avoidance of the entire own B-branch attaching region (`basisB` / `extra05E_sub25_parBdry`),
   ready for direct consumption by `SwAlphaBody_06` / `SwV3BGlue_04` / `SwFPatch_01` / `SwBBPush_03` /
   `SwRootWire_05`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SelfTipGuard

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- An interior point of any `SmoothCap4D b` cannot land on the attaching core circle of another cap
sharing the same `FramedDiskBoundary M K` (`SmoothCap4D.open_disj_bdy`). -/
theorem swRootWire_cap_interior_cannot_land_on_own_boundary
    {K : Set M} {b : FramedDiskBoundary M K}
    (D C : SmoothCap4D b) (p : StandardHandle) (hp : (p.1 : Euc 2) ∈ OpenD2) (u : BoundaryS1) :
    D.disc.framing p ≠ C.disc.core (boundaryS1ToD2 u) := by
  intro he
  apply disjoint_left.mp D.open_disj_bdy ⟨p, hp, rfl⟩
  rw [he]
  exact ⟨_, (C.disc.core_agrees_boundary u).symm⟩

/-- At an actual selected self-hit `(Sel.partner p.1 p.2).1 = p.1`, no point of the new closed
normal fiber over `p.2.1` can land on the old partner's attaching core circle. -/
theorem swRootWire_selected_self_tip_exclusion
    {I : Type} {K : Set M} {b : I → FramedDiskBoundary M K}
    {C₀ : ∀ i, SmoothCap4D (b i)} {o : SmoothOrientation4D M}
    {Z : Set M} {R : I → Set M} {G : Extra05EGenericCapFamily b C₀ o Z R}
    (Sel : Extra05EPunctureSelection G)
    (p : S2BPuncIdx Sel) (hs : (Sel.partner p.1 p.2).1 = p.1)
    (D : SmoothCap4D (b p.1)) (v : ClosedD2) (u : BoundaryS1) :
    D.disc.framing (p.2.1, v) ≠ (G.C (Sel.partner p.1 p.2).1).disc.core (boundaryS1ToD2 u) := by
  rw [congrArg (fun i : I => (G.C i).disc.core (boundaryS1ToD2 u)) hs]
  exact swRootWire_cap_interior_cannot_land_on_own_boundary D (G.C p.1) (p.2.1, v)
    (mem_ball_zero_iff.mpr ((Sel.P_lt_rcol p.1 p.2.1 p.2.2).trans (G.hr_col p.1).2)) u

end SelfTipGuard

section HalfOffsetWallTip

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Half-offset (`α' = α / 2`) parameter bounds derived directly from `P1AStage4Stage1Clear`. -/
theorem swRootWire_halfOffset_theta_e_bounds
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ} {hα : |α| ≤ 1 / 16} {hρ : 0 < ρ} {hρ' : ρ ≤ 1 / 32}
    {hA hB} (hk : S1.kind k j = .parallelTorus l sgn α ρ hα hρ hρ' hA hB)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M} (hClear : P1AStage4Stage1Clear ε Z S1)
    {e : ℝ} (he : |e| ≤ α) :
    let θ := Real.arcsin (-(8 * (α / 2)))
    0 < α ∧ α ≤ 1 / 200 ∧ ρ ≤ α / 8 ∧ |θ| ≤ 3 / 4 ∧ |e| ≤ 1 / 4 ∧
      Real.sin θ = -(4 * α) := by
  intro θ
  have hpar : S1.isParTorus k j := by
    simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
  have hb := hClear.1 ⟨k, j, hpar⟩
  obtain ⟨_, _, hαeq, hρeq⟩ := S1.parTorus_eq_of_kind k j hk hpar
  have hαpos : 0 < α := hαeq ▸ hb.1
  have hαsmall : α ≤ 1 / 200 := hαeq ▸ hb.2.1
  have hρsmall : ρ ≤ α / 8 := by rw [← hαeq, ← hρeq]; exact hb.2.2.1
  have hsinθ : Real.sin θ = -(8 * (α / 2)) :=
    Real.sin_arcsin (by linarith) (by linarith)
  have hθmem : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
  have hpi := Real.pi_gt_three
  have hθ : |θ| ≤ 3 / 4 := by
    have hsin := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 3 / 4)
    apply abs_le.mpr
    constructor
    · by_contra! h
      have ht := Real.strictMonoOn_sin hθmem
        (show -(3 / 4 : ℝ) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) by constructor <;> linarith) h
      rw [Real.sin_neg, hsinθ] at ht
      linarith
    · by_contra! h
      have ht := Real.strictMonoOn_sin
        (show (3 / 4 : ℝ) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) by constructor <;> linarith) hθmem h
      rw [hsinθ] at ht
      linarith
  exact ⟨hαpos, hαsmall, hρsmall, hθ, he.trans (by linarith), by linarith⟩

/-- **Half-Offset Contact Chart (`α' = α / 2`, `θ = arcsin(-4 α)`, `|e| ≤ α`)**:
Preserves the exact literal full-width `v6StepDKbB Qv` test and full-`ClosedD2` `hFiber_iff`,
while strictly avoiding the entire own B-branch attaching boundary (`open_disj_bdy`-safe even on
actual B self-hits `x = y`)! -/
theorem swRootWire_halfOffset_fullFiber_avoids_own_B_attachment
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner : Pairwise fun i j : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart i).chart.imgBall (Qv.Q.cornerChart j).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ} {hα : |α| ≤ 1 / 16} {hρ : 0 < ρ} {hρ' : ρ ≤ 1 / 32}
    {hA hB} (hk : S1.kind k j = .parallelTorus l sgn α ρ hα hρ hρ' hA hB)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M} (hClear : P1AStage4Stage1Clear ε Z S1)
    {θ₀ e ru w : ℝ} (he : |e| ≤ α) (hr : 0 < ru) (hr' : ru ≤ 3 / 2)
    (hw : |w| ≤ 2) (n : ClosedD2) :
    let θ := Real.arcsin (-(8 * (α / 2)))
    let z := swCaseAAltRealWallChart Qv l θ θ₀ e (WithLp.toLp 2 ![ru, w, n.1 0, n.1 1])
    (z ∈ v6StepDKbB Qv ↔ ru = 1 ∧ w ^ 2 + Real.sin θ ^ 2 ≤ 1) ∧
    (∀ n' : ClosedD2,
      z ∈ v6StepDKbB Qv ↔
        swCaseAAltRealWallChart Qv l θ θ₀ e (WithLp.toLp 2 ![ru, w, n'.1 0, n'.1 1]) ∈ v6StepDKbB Qv) ∧
    z ∉ range ((S1.T k).stage.toThickened.basisB (j.cast (S1.stage1_basis_props k).1.symm)).map := by
  intro θ z
  obtain ⟨hαpos, hαsmall, hρsmall, hθ, he4, hsinθ⟩ :=
    swRootWire_halfOffset_theta_e_bounds Qv hLift S1 k j l sgn hk hClear he
  have hIff : ∀ m : ClosedD2,
      swCaseAAltRealWallChart Qv l θ θ₀ e (WithLp.toLp 2 ![ru, w, m.1 0, m.1 1]) ∈ v6StepDKbB Qv ↔
        ru = 1 ∧ w ^ 2 + Real.sin θ ^ 2 ≤ 1 := fun m =>
    swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff Qv hLift hCorner l hθ he4 hr hr' hw m
  refine ⟨hIff n, fun n' => (hIff n).trans (hIff n').symm, ?_⟩
  intro ⟨p, hp⟩
  let q := swarmParAttachingCoord sgn (extra05E_abs_neg_eight_le_half hα) hρ hρ' p
  have hAtt : ((S1.T k).stage.toThickened.basisB (j.cast (S1.stage1_basis_props k).1.symm)).map p =
      (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capBIdx Qv l)).map q := by
    rw [(S1.stage1_basis_props k).2.2.2 j p, hB p,
      ((Qv.capSmooth l (extra05_capBIdx Qv l)).swarmParSubCap sgn
        (extra05E_abs_neg_eight_le_half hα) hρ hρ').disc.agrees_boundary p]
    rfl
  have hcoord (v : ClosedD2) : |v.1 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans (mem_closedBall_zero_iff.mp v.2)
  have hqcoord : (q.1.2 : Euc 2) 1 = -(8 * α) + (if sgn then -ρ else ρ) * (p.1.2 : Euc 2) 1 := rfl
  have hpert : |(if sgn then -ρ else ρ) * (p.1.2 : Euc 2) 1| ≤ ρ := by
    rw [abs_mul]
    have hs : |if sgn then -ρ else ρ| = ρ := by cases sgn <;> simp [abs_of_pos hρ]
    rw [hs]
    exact mul_le_of_le_one_right hρ.le (hcoord p.1.2)
  have hq : (q.1.2 : Euc 2) 1 ≤ -(8 * α) + ρ := by
    rw [hqcoord]; linarith [(abs_le.mp hpert).2]
  let β := θ + e * n.1 1
  have he' : |e * n.1 1| ≤ α := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hcoord n)).trans he
  have hβdiff : |Real.sin β - Real.sin θ| ≤ α :=
    (Real.abs_sin_sub_sin_le β θ).trans (by simpa [β] using he')
  have hsin : -(8 * α) + ρ < Real.sin β := by linarith [(abs_le.mp hβdiff).1]
  let uVec := ru • rotAngle2D (θ₀ + e * n.1 0) torusBaseE0
  let wVec : Euc 2 := WithLp.toLp 2 ![w * (Real.cos β / Real.cos θ), Real.sin β]
  let z0 : Euc4 := WithLp.toLp 2 ![ru, w, n.1 0, n.1 1]
  have hmod : swCaseAAltRealWallModel θ θ₀ e z0 = swarmMeridianBExt (euc2ProdToEuc4 (uVec, wVec)) := by
    simp [swCaseAAltRealWallModel, z0, uVec, wVec, β]
  rw [hAtt, hLift.basisB_map_eq l q, ← swarmModelMeridianB.agrees_boundary q] at hp
  have hz := swCaseAAltRealWallModel_mem_ball4 θ θ₀ e z0 (show |z0 0| ≤ 3 / 2 by
    change |ru| ≤ 3 / 2; rwa [abs_of_pos hr])
  have hpBall := Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
    (swarmModelMeridianB_framing_subset_ball2 ⟨q.1, rfl⟩)
  have hmodel := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
    (Metric.ball_subset_closedBall hz) (Metric.ball_subset_closedBall hpBall) hp.symm
  rw [hmod] at hmodel
  have hcos : 1 / 2 < Real.cos θ := by
    have ht : θ ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg θ]
    linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have hratio : |Real.cos β / Real.cos θ| ≤ 2 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < Real.cos θ), div_le_iff₀ (by linarith)]
    linarith [Real.abs_cos_le_one β]
  have h0 : |wVec 0| ≤ 4 := by
    change |w * (Real.cos β / Real.cos θ)| ≤ 4
    rw [abs_mul]
    exact (mul_le_mul hw hratio (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h1 : |wVec 1| ≤ 1 := Real.abs_sin_le_one _
  have habs := (swCaseAAlt_swarmMeridianBExt_eq_handle_iff uVec wVec h0 h1 q.1).mp hmodel
  have hv : Real.sin β = (q.1.2 : Euc 2) 1 := congrArg (fun v : Euc 2 => v 1) habs.2
  linarith

/-- Direct `extra05E_sub25_parBdry` cast-free corollary for any B-side parallel branch index
`x = ⟨k, .inr j_t, hpar⟩`. -/
theorem swRootWire_halfOffset_fullFiber_avoids_parBdry_B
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
    (hw : |w| ≤ 2) (n : ClosedD2)
    (hpar : S1.isParTorus k (j_t.cast (hG_eq k))) :
    let θ := Real.arcsin (-(8 * (α / 2)))
    let z := swCaseAAltRealWallChart Qv l θ θ₀ e (WithLp.toLp 2 ![ru, w, n.1 0, n.1 1])
    (z ∈ v6StepDKbB Qv ↔ ru = 1 ∧ w ^ 2 + Real.sin θ ^ 2 ≤ 1) ∧
    (∀ n' : ClosedD2,
      z ∈ v6StepDKbB Qv ↔
        swCaseAAltRealWallChart Qv l θ θ₀ e (WithLp.toLp 2 ![ru, w, n'.1 0, n'.1 1]) ∈ v6StepDKbB Qv) ∧
    z ∉ range (extra05E_sub25_parBdry (S1 := S1) (hG_eq := hG_eq) ⟨k, .inr j_t, hpar⟩).map := by
  have h := swRootWire_halfOffset_fullFiber_avoids_own_B_attachment Qv hLift hCorner S1
    k (j_t.cast (hG_eq k)) l sgn hk hClear (θ₀ := θ₀) he hr hr' hw n
  have hcast : (j_t.cast (hG_eq k)).cast (S1.stage1_basis_props k).1.symm = j_t := Fin.ext rfl
  simpa only [extra05E_sub25_parBdry, hcast] using h

end HalfOffsetWallTip

#print axioms swRootWire_cap_interior_cannot_land_on_own_boundary
#print axioms swRootWire_selected_self_tip_exclusion
#print axioms swRootWire_halfOffset_theta_e_bounds
#print axioms swRootWire_halfOffset_fullFiber_avoids_own_B_attachment
#print axioms swRootWire_halfOffset_fullFiber_avoids_parBdry_B

end Poincare4DModern.Core
