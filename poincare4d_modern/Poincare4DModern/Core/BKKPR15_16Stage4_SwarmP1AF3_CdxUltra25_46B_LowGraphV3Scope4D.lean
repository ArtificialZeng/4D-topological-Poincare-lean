import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46B_LowGraphCore4D

/-! Literal Stage-2 body collision with the actual pushed B core when
the inner core admits a graph in the corner chart. No lower bound on
the second radius is needed. The explicit winding and graph assumptions
are not inferred for arbitrary Stage-2 bodies or arbitrary cap pushes. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Actual collision, replacing the raw model B-core of OutCor_03 by
a genuine graph subcarrier of a pushed cap. -/
theorem cdxUltra25_caseB_actual_low_graph_hit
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
    (ha_eq : ∀ x, euc4FstCLM (F x) =
      ‖euc4FstCLM (F x)‖ • rotAngle2D (a x) torusBaseE0)
    (hb_eq : ∀ x, outCorRadialProfile (F x)-outCorT1Center α =
      ‖outCorRadialProfile (F x)-outCorT1Center α‖ • outCorUnitVec (b x))
    (hR : ∀ x, ‖outCorRadialProfile (F x)-outCorT1Center α‖ ≤ R)
    (g d : Euc 2 → ℝ) (hg : Continuous g) (hd : Continuous d)
    (gmin B : ℝ) (hgmin : 0 < gmin) (hg_ge : ∀ w, gmin ≤ g w)
    (hd_bound : ∀ w, |d w| ≤ B)
    (hOuter : ∀ w, (63/128 : ℝ) ≤ ‖w‖ → g w = 63/64 ∧ d w = 0)
    (C_B : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)))
    (hGraph : ∀ w : Euc 2, ‖w‖ ≤ 63/128 →
      (Qv.Q.cornerChart m).chart.scaledEmbed
        (euc2ProdToEuc4 (g w • rotAngle2D (1/16+d w) torusBaseE0,w)) ∈
      Set.range C_B.disc.core)
    (D : Set (Euc 2))
    (hRemoved : ∀ x ∉ D,
      ¬ (∃ s ∈ Icc (0 : ℝ) (5/2), F x ∈ outCorHalfHyperplaneB ∧
        outCorRadialProfile (F x) = outCorBarrierCurve α s) ∧
      ¬ (‖euc4SndCLM (F x)‖ ≤ 63/128 ∧ euc4FstCLM (F x) =
        g (euc4SndCLM (F x)) • rotAngle2D (1/16+d (euc4SndCLM (F x))) torusBaseE0)) :
    ∃ x ∈ D, (Qv.Q.cornerChart m).chart.scaledEmbed (F x) ∈
      ((S1.t k).torusMap j '' modelPuncturedTorus4D) ∪
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ∪
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ∪ Set.range C_B.disc.core := by
  have hKd := hKind k j
  rw [hk] at hKd
  obtain ⟨hα0,hα200,_,_,_⟩ := hKd
  obtain ⟨x,hx⟩ := cdxUltra25_caseB_hits_low_graph hα0 (by linarith) F hF a b ha hb
    E R hE ha_err hb_err hfirst_pos ha_eq hb_eq hR g d hg hd gmin B hgmin hg_ge hd_bound hOuter
  have hxD : x ∈ D := by
    by_contra hn
    rcases hx with h | h
    · exact (hRemoved x hn).1 h
    · exact (hRemoved x hn).2 h
  refine ⟨x,hxD,?_⟩
  rcases hx with ⟨s,hs,hH,hp⟩ | ⟨hn,heq⟩
  · by_cases h1 : s ≤ 1
    · exact Or.inl (Or.inl (Or.inl (outCor_Hplus_T1_mem Qv hLift S1 hExt hk hH ⟨hs.1,h1⟩ hp)))
    · by_cases h2 : s ≤ 2
      · exact Or.inl (Or.inl (Or.inr (outCor_Hplus_fullBB_mem Qv hLift m hα0
          (by linarith) hH ⟨le_of_not_ge h1,h2⟩ hp)))
      · exact Or.inl (Or.inr (outCor_Hplus_outerSlab_mem Qv m α hH
          ⟨le_of_not_ge h2,hs.2⟩ hp))
  · apply Or.inr
    have h := hGraph (euc4SndCLM (F x)) hn
    rw [← heq] at h
    exact (by simpa only [show euc2ProdToEuc4 (euc4FstCLM (F x),euc4SndCLM (F x)) = F x
      from euc2ProdToEuc4_euc4ToEuc2Prod (F x)] using h)

/-- Frozen V3 contradiction when a retained portion of a two-angle sweep
lies in an open Stage-2 body and the actual B core admits the specified
low-radius graph; the ambient map need not preserve the first-angle slice. -/
theorem cdxUltra25_no_v3_of_low_graph_sweep
    {η_branch η_r1 η_body : ControlRadius}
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
    (ha_eq : ∀ x, euc4FstCLM (F x) =
      ‖euc4FstCLM (F x)‖ • rotAngle2D (a x) torusBaseE0)
    (hb_eq : ∀ x, outCorRadialProfile (F x)-outCorT1Center α =
      ‖outCorRadialProfile (F x)-outCorT1Center α‖ • outCorUnitVec (b x))
    (hR : ∀ x, ‖outCorRadialProfile (F x)-outCorT1Center α‖ ≤ R)
    (g d : Euc 2 → ℝ) (hg : Continuous g) (hd : Continuous d)
    (gmin B : ℝ) (hgmin : 0 < gmin) (hg_ge : ∀ w, gmin ≤ g w)
    (hd_bound : ∀ w, |d w| ≤ B)
    (hOuter : ∀ w, (63/128 : ℝ) ≤ ‖w‖ → g w = 63/64 ∧ d w = 0)
    (D : Set (Euc 2))
    (hRemoved : ∀ x ∉ D,
      ¬ (∃ s ∈ Icc (0 : ℝ) (5/2), F x ∈ outCorHalfHyperplaneB ∧
        outCorRadialProfile (F x) = outCorBarrierCurve α s) ∧
      ¬ (‖euc4SndCLM (F x)‖ ≤ 63/128 ∧ euc4FstCLM (F x) =
        g (euc4SndCLM (F x)) • rotAngle2D (1/16+d (euc4SndCLM (F x))) torusBaseE0))
    (S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (l : Qv.Q.S.κ) (i : Fin (S1.T l).stage.toThickened.genus) (isB : Bool)
    (hSub : (fun x => (Qv.Q.cornerChart m).chart.scaledEmbed (F x)) '' D ⊆
      if isB then (S2.GB l i).bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisB i).map
      else (S2.GA l i).bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisA i).map) :
    IsEmpty {W : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2 //
      ∀ w : Euc 2, ‖w‖ ≤ 63/128 →
        (Qv.Q.cornerChart m).chart.scaledEmbed
          (euc2ProdToEuc4 (g w • rotAngle2D (1/16+d w) torusBaseE0,w)) ∈
        Set.range (W.toV2.M_B m).disc.core} := by
  refine ⟨fun ⟨W,hGraph⟩ => ?_⟩
  obtain ⟨x,hx,hObs⟩ := cdxUltra25_caseB_actual_low_graph_hit Qv hLift S1 hKind hExt hk F hF a b ha hb
    E R hE ha_err hb_err hfirst_pos ha_eq hb_eq hR g d hg hd gmin B hgmin hg_ge hd_bound hOuter
    (W.toV2.M_B m) hGraph D hRemoved
  let p := (Qv.Q.cornerChart m).chart.scaledEmbed (F x)
  have hBody := hSub ⟨x,hx,rfl⟩
  have hdFix := cdxUltra25_v3_openBodies_clear_fixedBundle W l i
  have hdMB := W.toV2.hS2Body_clear_exact m l i
  have hCore : Set.range (W.toV2.M_B m).disc.core ⊆
      SwarmV5.swarmRound2ExactDualCore Qv m (W.toV2.M_B m) := subset_union_right
  rcases hObs with hObs | hObs
  · have hpFix : p ∈ cdxUltra25_fixedV3BodyObstacle S1 := by
      rcases hObs with (hT | hB) | hS
      · apply Or.inl; apply Or.inl; apply Or.inl
        apply mem_iUnion.mpr
        refine ⟨k,?_⟩
        rw [S1.stage1_thickening_eq k]
        exact Or.inr (mem_iUnion.mpr ⟨j,hT⟩)
      · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨m,hB⟩)))
      · exact Or.inr (mem_iUnion.mpr ⟨m,hS⟩)
    cases isB
    · exact Set.disjoint_left.mp hdFix.1 (by simpa using hBody) hpFix
    · exact Set.disjoint_left.mp hdFix.2 (by simpa using hBody) hpFix
  · have hpExact := hCore hObs
    cases isB
    · have hBody' : p ∈ (S2.GA l i).bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisA i).map :=
        by simpa using hBody
      exact Set.disjoint_left.mp hdMB.1 hBody'.1 hpExact
    · have hBody' : p ∈ (S2.GB l i).bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisB i).map :=
        by simpa using hBody
      exact Set.disjoint_left.mp hdMB.2 hBody'.1 hpExact

/-- Same collision rules out a literal punctured body branch before
child-cap assembly. This uses actual sep.M_B1, and does not presume that
arbitrary body data contains a sweep of this winding type. -/
theorem cdxUltra25_no_punctured_body_of_low_graph_sweep
    {η_cap η_pre2 η_sep : ControlRadius}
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
    (ha_eq : ∀ x, euc4FstCLM (F x) =
      ‖euc4FstCLM (F x)‖ • rotAngle2D (a x) torusBaseE0)
    (hb_eq : ∀ x, outCorRadialProfile (F x)-outCorT1Center α =
      ‖outCorRadialProfile (F x)-outCorT1Center α‖ • outCorUnitVec (b x))
    (hR : ∀ x, ‖outCorRadialProfile (F x)-outCorT1Center α‖ ≤ R)
    (g d : Euc 2 → ℝ) (hg : Continuous g) (hd : Continuous d)
    (gmin B : ℝ) (hgmin : 0 < gmin) (hg_ge : ∀ w, gmin ≤ g w)
    (hd_bound : ∀ w, |d w| ≤ B)
    (hOuter : ∀ w, (63/128 : ℝ) ≤ ‖w‖ → g w = 63/64 ∧ d w = 0)
    (D : Set (Euc 2))
    (hRemoved : ∀ x ∉ D,
      ¬ (∃ s ∈ Icc (0 : ℝ) (5/2), F x ∈ outCorHalfHyperplaneB ∧
        outCorRadialProfile (F x) = outCorBarrierCurve α s) ∧
      ¬ (‖euc4SndCLM (F x)‖ ≤ 63/128 ∧ euc4FstCLM (F x) =
        g (euc4SndCLM (F x)) • rotAngle2D (1/16+d (euc4SndCLM (F x))) torusBaseE0))
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (Q : Extra05ESub25PuncturedBody G x)
    (i : Fin Q.g)
    (hSub : (fun x => (Qv.Q.cornerChart m).chart.scaledEmbed (F x)) '' D ⊆
      Q.torusMap i '' modelPuncturedTorus4D)
    (hGraph : ∀ w : Euc 2, ‖w‖ ≤ 63/128 →
      (Qv.Q.cornerChart m).chart.scaledEmbed
        (euc2ProdToEuc4 (g w • rotAngle2D (1/16+d w) torusBaseE0,w)) ∈
      Set.range (sep.M_B1 m).disc.core) : False := by
  obtain ⟨z,hz,hObs⟩ := cdxUltra25_caseB_actual_low_graph_hit Qv hLift S1 hKind hExt hk F hF a b ha hb
    E R hE ha_err hb_err hfirst_pos ha_eq hb_eq hR g d hg hd gmin B hgmin hg_ge hd_bound hOuter
    (sep.M_B1 m) hGraph D hRemoved
  let p := (Qv.Q.cornerChart m).chart.scaledEmbed (F z)
  have hTor : p ∈ Q.torusMap i '' modelPuncturedTorus4D := hSub ⟨z,hz,rfl⟩
  have hTorAll : p ∈ ⋃ i, Q.torusMap i '' modelPuncturedTorus4D := mem_iUnion.mpr ⟨i,hTor⟩
  rcases hObs with ((hT | hB) | hS) | hMB
  · have hStage : p ∈ (S1.T k).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq k]
      exact Or.inr (mem_iUnion.mpr ⟨j,hT⟩)
    by_cases h : k = x.1
    · rw [h] at hStage
      exact Set.disjoint_left.mp (Q.htor_lower i) hTor hStage
    · have hExt' : p ∈ SwarmV5Close.v5cStage1ExtObstacle S1 x.1 := by
        unfold SwarmV5Close.v5cStage1ExtObstacle
        exact Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨k,h⟩,hStage⟩))
      exact Set.disjoint_left.mp Q.hBody_clear_ext (Or.inr hTorAll) hExt'
  · exact Set.disjoint_left.mp (Q.hOpenBody_clear_bB m) (Or.inr hTorAll) hB
  · exact Set.disjoint_left.mp (Q.hBody_clear_exact m) (Or.inr hTorAll)
      ((extra05_neckSlab_sub_exactDualCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)) hS)
  · exact Set.disjoint_left.mp (Q.hBody_clear_exact m) (Or.inr hTorAll) (Or.inr hMB)

#print axioms cdxUltra25_no_punctured_body_of_low_graph_sweep
#print axioms cdxUltra25_caseB_actual_low_graph_hit
#print axioms cdxUltra25_no_v3_of_low_graph_sweep

end Poincare4DModern.Core
