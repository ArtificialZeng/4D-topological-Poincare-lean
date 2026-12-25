import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2C2_GlobalBodyFamily4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! All actual finger arcs avoid the external obstacle of the punctured
source branch, even when the unpunctured partner has a different label.
The outer collar decomposes into its closed half and retained base. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private s2b_arc_pt_props from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2C1_GluedNecksAndOuterShells4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep η_tor : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  (Plan : S2BGlobalShellPlan η_tor Qv hLift S1 sep G Sel V ρ_B)

set_option maxHeartbeats 500000 in
theorem cdxUltra25_fingerArc_source_ext_clear (p : S2BPuncIdx Sel) : Disjoint (s2bFingerArc Plan p)
      (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1) := by
  rw [Set.disjoint_left]
  rintro _ ⟨t,ht,rfl⟩ hExt
  set y := (Sel.partner p.1 p.2).1
  obtain ⟨huOpen,u,huEq,_,hcore⟩ := s2b_arc_pt_props Plan p ht
  have hNotOpen : (G.C y).disc.core u ∉ s2bZopen Qv S1 :=
    G.open_disj y u (by rw [huEq]; exact huOpen)
  change (G.C y).disc.extMap _ ∈ SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1 at hExt
  rw [hcore] at hExt
  rcases hExt with (hS | hLocal) | hCol
  · rcases mem_iUnion.mp hS with ⟨l,hl⟩
    exact hNotOpen (Or.inl (Or.inl (mem_iUnion.mpr ⟨l.1,hl⟩)))
  · exact Set.disjoint_left.mp (G.core_disj y) ⟨u,rfl⟩ (Or.inl (Or.inl (Or.inr hLocal)))
  · have hHalf (l : Qv.Q.S.κ)
        (hl : (G.C y).disc.core u ∈ (Qv.Q.S.outerCollar l).collarMap '' outerCollarClosedHalf) : False :=
      hNotOpen (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l,hl⟩))))))
    rcases hCol with hOwn | hForeign
    · exact hHalf p.1.1 hOwn
    · rcases mem_iUnion.mp hForeign with ⟨l,hl⟩
      rcases s2b_outerCollar_subset_closedHalf_union_retBase Qv S1 l.1 hl with h | h
      · exact hHalf l.1 h
      · exact hNotOpen (Or.inl (Or.inl (mem_iUnion.mpr ⟨l.1,
          S1.stage1_thickening_eq l.1 ▸ Or.inl h⟩)))

#print axioms cdxUltra25_fingerArc_source_ext_clear

end Poincare4DModern.Core
