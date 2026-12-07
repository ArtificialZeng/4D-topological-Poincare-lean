import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35_GlobalSweepBarrier4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_GlobalShapeFreeProjection4D

/-!
Exact scope of the generalized two-angle obstruction for the frozen
V3 witness, including an explicit retained-domain criterion. This
criterion does not assert that all possible bodies carry these sweeps.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_branch η_r1 η_body : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Frozen V3 shape-independent exclusion of an arbitrary handoff whose
open body contains the retained part of a two-angle winding sweep.
No graph condition on the angles or agreeing-extension chart bound is
imposed. The deleted patches must not contain a barrier point at the
simultaneous first-angle level. -/
theorem cdxUltra25_global35_no_v3_of_generalSweep
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1) (hExt : V0Stage1ExtClear S1)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g} {m : Qv.Q.S.κ} {sgnV1 : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32} {hA hB}
    (hk : S1.kind k j = .parallelTorus m sgnV1 α ρ hα hρ0 hρ hA hB)
    (F : Euc 2 → Euc4) (hF : Continuous F)
    (a b : Euc 2 → ℝ) (ha : Continuous a) (hb : Continuous b)
    (E R : ℝ) (hE : 0 ≤ E)
    (ha_err : ∀ x, |a x-x 0| ≤ E) (hb_err : ∀ x, |b x-x 1| ≤ E)
    (hfirst_pos : ∀ x, 0 < ‖euc4FstCLM (F x)‖)
    (hsecond : ∀ x, (63/128 : ℝ) < ‖euc4SndCLM (F x)‖)
    (ha_eq : ∀ x, euc4FstCLM (F x) =
      ‖euc4FstCLM (F x)‖ • rotAngle2D (a x) torusBaseE0)
    (hb_eq : ∀ x, outCorRadialProfile (F x)-outCorT1Center α =
      ‖outCorRadialProfile (F x)-outCorT1Center α‖ • outCorUnitVec (b x))
    (hR : ∀ x, ‖outCorRadialProfile (F x)-outCorT1Center α‖ ≤ R)
    (D : Set (Euc 2))
    (hRemoved : ∀ x ∉ D, F x ∉ outCorHalfHyperplaneB ∨
      ∀ s ∈ Icc (0 : ℝ) (5/2), outCorRadialProfile (F x) ≠ outCorBarrierCurve α s)
    (S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (l : Qv.Q.S.κ) (i : Fin (S1.T l).stage.toThickened.genus)
    (isB : Bool)
    (hSub : (fun x => (Qv.Q.cornerChart m).chart.scaledEmbed (F x)) '' D ⊆
      if isB then
        (S2.GB l i).bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisB i).map
      else
        (S2.GA l i).bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisA i).map) :
    IsEmpty (V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2) := by
  have hKd := hKind k j
  rw [hk] at hKd
  obtain ⟨hα0,hα200,_,_,_⟩ := hKd
  obtain ⟨x,s,hs,hH,hp⟩ := cdxUltra25_global35_general_caseB_profile_hit
    hα0 (by linarith) F hF a b ha hb E R hE ha_err hb_err hfirst_pos ha_eq hb_eq hR
  have hs25 : s ≤ 5/2 := by
    by_contra! hh
    have h1 : (outCorBarrierCurve α s) 1 = (3-s)*(63/64) := by
      unfold outCorBarrierCurve
      rw [ite_eq_right (by linarith : ¬ s ≤ 1),
        ite_eq_right (by linarith : ¬ s ≤ 2), ite_eq_left hs.2]
      rfl
    have heq := congrArg (fun u : Euc 2 => u 1) hp
    change ‖euc4SndCLM (F x)‖ = (outCorBarrierCurve α s) 1 at heq
    rw [h1] at heq
    linarith [hsecond x]
  have hxD : x ∈ D := by
    by_contra hn
    rcases hRemoved x hn with h | h
    · exact h hH
    · exact h s ⟨hs.1,hs25⟩ hp
  let p := (Qv.Q.cornerChart m).chart.scaledEmbed (F x)
  have hpObs : p ∈ cdxUltra25_fixedV3BodyObstacle S1 := by
    by_cases h1 : s ≤ 1
    · have hmem := outCor_Hplus_T1_mem Qv hLift S1 hExt hk hH ⟨hs.1,h1⟩ hp
      apply Or.inl; apply Or.inl; apply Or.inl
      apply mem_iUnion.mpr
      refine ⟨k,?_⟩
      rw [S1.stage1_thickening_eq k]
      exact Or.inr (mem_iUnion.mpr ⟨j,hmem⟩)
    · by_cases h2 : s ≤ 2
      · have hmem := outCor_Hplus_fullBB_mem Qv hLift m hα0 (by linarith) hH ⟨le_of_not_ge h1,h2⟩ hp
        exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨m,hmem⟩)))
      · have hmem := outCor_Hplus_outerSlab_mem Qv m α hH ⟨le_of_not_ge h2,hs25⟩ hp
        exact Or.inr (mem_iUnion.mpr ⟨m,hmem⟩)
  have hpBody := hSub ⟨x,hxD,rfl⟩
  refine ⟨fun W => ?_⟩
  have hd := cdxUltra25_v3_openBodies_clear_fixedBundle W l i
  cases isB
  · exact Set.disjoint_left.mp hd.1 (by simpa using hpBody) hpObs
  · exact Set.disjoint_left.mp hd.2 (by simpa using hpBody) hpObs

#print axioms cdxUltra25_global35_no_v3_of_generalSweep

end Poincare4DModern.Core
