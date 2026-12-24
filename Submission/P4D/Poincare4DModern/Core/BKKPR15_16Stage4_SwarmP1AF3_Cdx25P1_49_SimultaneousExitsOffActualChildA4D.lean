import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_48_ActualChildAFullSeamClear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Simultaneous regular meridian departures disjoint from the
entire actual ChildA family, including its full attaching frames.
No body, longitude cap, or puncture index is replaced. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv} {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Cdx25p1CorridorGenericFamily sep} {Sel : Extra05EPunctureSelection G}

theorem cdx25p1_simultaneous_regular_exits_off_actualChildA
    (D : CdxUltra25SelectedWideBodyData Sel)
    (CA : Extra05ESub25ChildAData D.Body) :
    let Z := cdx25p1_actualChildAFullUnion D CA
    ∃ (d : Cdx25p1SelectedBodyPuncIdx D → ℝ)
      (A : Cdx25p1SelectedBodyPuncIdx D → Cdx25B2RegularAnnulus M),
      (∀ i, 0 < d i ∧ d i ≤ 1/16 ∧
        (∀ q : attachingRegion, (A i).F (handleToEuc4 q.1) =
          cdxUltra25_widePlanTEnd D.W.old (cdx25p1_selectedPunc D i.1 i.2)
            (D.GN.glued (cdx25p1_selectedPunc D i.1 i.2)).sgnV1
              (cdxUltra25_wideExitRawFramed (d i) (1,q))) ∧
        (∀ q : attachingRegion, (A i).F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
          ((D.Body.branch i.1).bB i.2).map q) ∧
        Disjoint ((A i).F '' cdx25B_openAnnulus) (cdxUltra25_directChildCarrierObs D.B i.1) ∧
        Disjoint ((A i).F '' cdx25B_annulus)
          (stage3WhitneyObstacle P Qv.Q.S.F' ∪
            ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
        HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) ((A i).F '' cdx25B_annulus) ∧
        Disjoint ((A i).F '' cdx25B_annulus) Z) ∧
      LocallyFinite (fun i => (A i).F '' cdx25B_annulus) ∧
      Pairwise (fun i k => Disjoint ((A i).F '' cdx25B_annulus) ((A k).F '' cdx25B_annulus)) := by
  intro Z
  obtain ⟨hZ,hZavoid⟩ := cdx25p1_actualChildAFull_closed_clear_meridianSeams D CA
  obtain ⟨U,hU,hSeam,hLF,hPW⟩ := cdx25p1_exists_simultaneous_meridian_rooms D
  let f := cdx25p1_selectedPuncEquiv D
  have hRoom (i : Cdx25p1SelectedBodyPuncIdx D) :
      cdx25p1_meridianSeam D (cdx25p1_selectedPunc D i.1 i.2) ⊆ U (f i) ∩ Zᶜ := by
    intro z hz
    exact ⟨hSeam (f i) hz,Set.disjoint_left.mp (hZavoid i) hz⟩
  choose d A hd hd' hIn hOut hSub hClear hExact hSize using
    fun i : Cdx25p1SelectedBodyPuncIdx D =>
      cdx25p1_regular_meridian_exit_in_room D i.1 i.2 (U (f i) ∩ Zᶜ)
        ((hU (f i)).inter hZ.isOpen_compl) (hRoom i)
  exact ⟨d,A,fun i => ⟨hd i,hd' i,hIn i,hOut i,hClear i,hExact i,hSize i,
      Set.disjoint_left.mpr fun _ hz => (hSub i hz).2⟩,
    (hLF.comp_injective f.injective).subset (fun i => (hSub i).trans inter_subset_left),
    fun i k hik => (hPW (fun hf => hik (f.injective hf))).mono
      ((hSub i).trans inter_subset_left) ((hSub k).trans inter_subset_left)⟩

#print axioms cdx25p1_simultaneous_regular_exits_off_actualChildA
end Poincare4DModern.Core
