import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_05_RealChartSignedWallFiberIff4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildALead_08_SelfHitV3BFinger4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02P_MultiSheetSourcePush4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Actual selected crossings: an ambient-support obstruction and a source-patch bridge

The original selected crossing has two equal image points. A common ambient
push cannot separate these. In particular, an ambient support meeting only
one parameter ball of a cap cannot contain the common image of a selected
self-hit and its retained partner outside that ball.

The source-local patch theorem below is a different construction: given
regular local pushes with compatible source annuli, exact real-wall formulas,
and full-fibre clearance in the transition regions, it assembles a regular
cap with the requested wall equality, full normal-disc membership
constancy, and fixed outer collar. Existence of those local pushes and
the donor and exit-path data is not asserted here.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1500000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SelectedCrossingObstruction

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {Idx : Type} {K_obs : Set M}
  {b : Idx → FramedDiskBoundary M K_obs}
  {C₀ : ∀ x, SmoothCap4D (b x)}
  {orient : SmoothOrientation4D M}
  {Z_open : Set M} {Z_core : Idx → Set M}
  {G : Extra05EGenericCapFamily b C₀ orient Z_open Z_core}

/-- An actual puncture's selected and retained sheets still meet if transported
by one common ambient diffeomorphism. This covers every side of the branch and
both distinct hits and self-hits. -/
theorem cdxSolUltra_common_ambient_push_preserves_selected_hit
    (Sel : Extra05EPunctureSelection G) (p : S2BPuncIdx Sel)
    (Ψ : SmoothDiffeo4D M) :
    Ψ ((G.C p.1).disc.core p.2.1) =
      Ψ ((G.C (Sel.partner p.1 p.2).1).disc.core (Sel.partner p.1 p.2).2) :=
  congrArg (fun q => Ψ q) (Sel.partner_hit p.1 p.2)

/-- Under the ambient-support localization condition of ChildALead_08, the
actual common self-hit image cannot lie in the support when the retained
preimage lies outside the selected ball. -/
theorem cdxSolUltra_self_hit_outside_one_sheet_ambient_support
    (Sel : Extra05EPunctureSelection G) (p : S2BPuncIdx Sel)
    (hself : (Sel.partner p.1 p.2).1 = p.1)
    {rad : ℝ}
    (hsep : rad ≤ dist (p.2.1 : Euc 2) ((Sel.partner p.1 p.2).2 : Euc 2))
    (S : Set M)
    (hS_local : ∀ q : StandardHandle,
      (G.C p.1).disc.framing q ∈ S →
      (q.1 : Euc 2) ∈ ball (p.2.1 : Euc 2) rad) :
    (G.C p.1).disc.core p.2.1 ∉ S := by
  intro hp
  let v : ClosedD2 := (Sel.partner p.1 p.2).2
  have hHit : (G.C p.1).disc.core p.2.1 = (G.C p.1).disc.core v := by
    exact (Sel.partner_hit p.1 p.2).trans
      (congrArg (fun x : Idx => (G.C x).disc.core v) hself)
  let q : StandardHandle := (v, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hq : (G.C p.1).disc.framing q ∈ S := by
    change (G.C p.1).disc.core v ∈ S
    rw [← hHit]
    exact hp
  have hv := mem_ball.mp (hS_local q hq)
  change dist (v : Euc 2) (p.2.1 : Euc 2) < rad at hv
  rw [dist_comm] at hv
  exact (not_lt_of_ge hsep) hv

/-- The positive-radius self-hit case of ChildALead_08 cannot satisfy its
explicit crossing-clearing premise at the selected center when the support
localization and retained-sheet separation are imposed.

This is an obstruction to this particular ambient-push method, not to
sheet-local source surgery or to the controlled-supply proposition itself. -/
theorem cdxSolUltra_no_actual_self_hit_clear_by_one_sheet_ambient_push
    (Sel : Extra05EPunctureSelection G) (p : S2BPuncIdx Sel)
    (hself : (Sel.partner p.1 p.2).1 = p.1)
    {rad : ℝ} (hrad : 0 < rad)
    (hsep : rad ≤ dist (p.2.1 : Euc 2) ((Sel.partner p.1 p.2).2 : Euc 2))
    (Ψ : SmoothDiffeo4D M) (S : Set M)
    (hFix : ∀ q, q ∉ S → Ψ q = q)
    (hS_local : ∀ q : StandardHandle, (G.C p.1).disc.framing q ∈ S →
      (q.1 : Euc 2) ∈ ball (p.2.1 : Euc 2) rad) :
    ¬ (∀ w : ClosedD2, (w : Euc 2) ∈ ball (p.2.1 : Euc 2) rad →
      Ψ ((G.C p.1).disc.core w) ≠
        (G.C p.1).disc.core (Sel.partner p.1 p.2).2) := by
  intro hClear
  have hp := cdxSolUltra_self_hit_outside_one_sheet_ambient_support Sel p hself hsep S hS_local
  apply hClear p.2.1 (mem_ball_self hrad)
  rw [hFix _ hp]
  exact (Sel.partner_hit p.1 p.2).trans
    (congrArg (fun x : Idx => (G.C x).disc.core (Sel.partner p.1 p.2).2) hself)

end SelectedCrossingObstruction

section SourceLocalPatchBridge

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Assemble real corner-chart signed-wall patches on the *source* of
an immersed cap; unlike a common ambient transport, the patch composition
works even when a retained sheet has the same original image as a selected
sheet.

The hypotheses explicitly request compatible local diffeomorphisms, their
pointwise real-chart equalities on the smaller closed balls, and clearance
in the transition annuli. The conclusion preserves regularity and supplies
the exact full normal-disc formulas and clearance on the modified cap.
It does not supply the actual local diffeomorphisms or the torus seams. -/
theorem cdxSolUltra_source_real_wall_patches_of_compatible_diffeos
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    {m : ℕ} (c : Fin m → Euc 2) (a d : Fin m → ℝ)
    (ha : ∀ i, 0 < a i) (had : ∀ i, a i < d i)
    (hInt : ∀ i, closedBall (c i) (d i) ⊆ OpenD2)
    (hSep : Pairwise fun i j => Disjoint (ball (c i) (d i)) (ball (c j) (d j)))
    (hHalf : ∀ i, ball (c i) (d i) ⊆ ball (0 : Euc 2) (1 / 2))
    (Φ : Fin m → SmoothDiffeo4D M)
    (hAnn : ∀ i (z : Euc4), a i < ‖(euc4ToEuc2Prod z).1 - c i‖ →
      ‖(euc4ToEuc2Prod z).1 - c i‖ < d i → Φ i (C.disc.extMap z) = C.disc.extMap z)
    (hAvoid : ∀ i, Disjoint ((Φ i) '' (C.disc.framing '' {p : StandardHandle |
      (p.1 : Euc 2) ∈ ball (c i) (d i)})) (K_obs ∪ range b.map))
    (l_of : Fin m → Qv.Q.S.κ) (θ_of θ₀_of e_of : Fin m → ℝ)
    (hθ_of : ∀ i, |θ_of i| ≤ 3 / 4) (he_of : ∀ i, |e_of i| ≤ 1 / 4)
    (ru_of w_of : Fin m → Euc 2 → ℝ)
    (hru_pos : ∀ i u, u ∈ closedBall (c i) (a i) → 0 < ru_of i u)
    (hru_le : ∀ i u, u ∈ closedBall (c i) (a i) → ru_of i u ≤ 3 / 2)
    (hw_le : ∀ i u, u ∈ closedBall (c i) (a i) → |w_of i u| ≤ 2)
    (hExact : ∀ i u, u ∈ closedBall (c i) (a i) → ∀ v : ClosedD2,
      Φ i (C.disc.extMap (euc2ProdToEuc4 (u, v.1))) =
        swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i)
          (WithLp.toLp 2 ![ru_of i u, w_of i u, v.1 0, v.1 1]))
    (hTransition : ∀ i u, u ∈ ball (c i) (d i) →
      u ∉ closedBall (c i) (a i) → ∀ v : ClosedD2,
      Φ i (C.disc.extMap (euc2ProdToEuc4 (u, v.1))) ∉ v6StepDKbB Qv)
    (hOutside : ∀ u, ‖u‖ < 1 → (∀ i, u ∉ ball (c i) (d i)) →
      ∀ v : ClosedD2, C.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv) :
    ∃ C' : SmoothCap4D b,
      (∀ i u, u ∈ closedBall (c i) (a i) → ∀ v : ClosedD2,
        C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) =
          swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i)
            (WithLp.toLp 2 ![ru_of i u, w_of i u, v.1 0, v.1 1])) ∧
      (∀ u, ‖u‖ < 1 → (∀ i, u ∉ closedBall (c i) (a i)) →
        ∀ v : ClosedD2, C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv) ∧
      (∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        C'.disc.framing p = C.disc.framing p) ∧
      (∀ u, ‖u‖ < 1 → ∀ v : ClosedD2,
        C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∈ v6StepDKbB Qv ↔
        C'.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ v6StepDKbB Qv) ∧
      (∀ u, (3 / 4 : ℝ) ≤ ‖u‖ → ‖u‖ < 1 → ∀ v : ClosedD2,
        C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv) := by
  obtain ⟨D, hIn, hOut⟩ := cdxAstraV3B_simultaneous_source_patches C c a d ha had hInt hSep Φ hAnn hAvoid
  have hSmall (i : Fin m) : closedBall (c i) (a i) ⊆ ball (c i) (d i) :=
    closedBall_subset_ball (had i)
  have hPatch : ∀ i u, u ∈ closedBall (c i) (a i) → ∀ v : ClosedD2,
      D.disc.extMap (euc2ProdToEuc4 (u, v.1)) =
        swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i)
          (WithLp.toLp 2 ![ru_of i u, w_of i u, v.1 0, v.1 1]) := by
    intro i u hu v
    rw [hIn i _ (by simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using hSmall i hu)]
    exact hExact i u hu v
  have hClear : ∀ u, ‖u‖ < 1 → (∀ i, u ∉ closedBall (c i) (a i)) →
      ∀ v : ClosedD2, D.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv := by
    intro u hu huu v
    by_cases hin : ∃ i, u ∈ ball (c i) (d i)
    · obtain ⟨i, hi⟩ := hin
      rw [hIn i _ (by simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using hi)]
      exact hTransition i u hi (huu i) v
    · have hout : ∀ i, u ∉ ball (c i) (d i) := fun i hi => hin ⟨i, hi⟩
      rw [hOut _ (by simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using hout)]
      exact hOutside u hu hout v
  have hfixHalf : ∀ u, (1 / 2 : ℝ) ≤ ‖u‖ → ∀ i, u ∉ ball (c i) (d i) := by
    intro u hu i hi
    exact (not_lt_of_ge hu) (mem_ball_zero_iff.mp (hHalf i hi))
  refine ⟨D, hPatch, hClear, ?_, ?_, ?_⟩
  · intro p hp
    rw [← D.disc.extMap_eq, ← C.disc.extMap_eq]
    apply hOut
    simpa only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hfixHalf (p.1 : Euc 2) hp
  · intro u hu v
    let v₀ : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
    by_cases hin : ∃ i, u ∈ closedBall (c i) (a i)
    · obtain ⟨i, hi⟩ := hin
      rw [hPatch i u hi v, show (0 : Euc 2) = v₀.1 from rfl, hPatch i u hi v₀]
      exact swCaseAAlt_realChart_signedWall_hFiber_iff Qv hLift hCorner_pw (l_of i)
        (hθ_of i) (he_of i) (hru_pos i u hi) (hru_le i u hi) (hw_le i u hi) v
    · have hout : ∀ i, u ∉ closedBall (c i) (a i) := fun i hi => hin ⟨i, hi⟩
      exact ⟨fun h => (hClear u hu hout v h).elim,
        fun h => (hClear u hu hout v₀ h).elim⟩
  · intro u h34 hu v
    exact hClear u hu (fun i hi => hfixHalf u (by linarith) i (hSmall i hi)) v

end SourceLocalPatchBridge

#print axioms cdxSolUltra_common_ambient_push_preserves_selected_hit
#print axioms cdxSolUltra_self_hit_outside_one_sheet_ambient_support
#print axioms cdxSolUltra_no_actual_self_hit_clear_by_one_sheet_ambient_push
#print axioms cdxSolUltra_source_real_wall_patches_of_compatible_diffeos

end Poincare4DModern.Core
