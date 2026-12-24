import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_25_CorridorGenericPrethin4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_26_LiteralBodyReservedCorridor4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Simultaneous literal selected-body corridor reservation. Preserve
the entire original generic core maps, the exact puncture selection,
and any additional shell smallness margin selected after pre-thinning.
The resulting OutCor-certified Body avoids the full closed corridor. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

abbrev Cdx25p1CorridorGenericFamily (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) :=
  Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)

variable {G : Cdx25p1CorridorGenericFamily sep} {Sel : Extra05EPunctureSelection G}

/-- A closed corridor missing all original generic cores and attaching
regions and all Stage-1 thickenings can be kept entirely free of the
actual selected literal Case-A body, without changing any generic core
map or puncture partner. This includes the full normal thickness of all
chosen kept bases, glued necks and shells. The collar thresholds may
increase under pre-thinning; the theorem does not infer that a particular
entry endpoint already connects to the reserved corridor. -/
theorem cdx25p1_exists_selectedWide_off_closed_corridor
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hExt : V0Stage1ExtClear S1)
    (hGuard : cdxUltra25_selectedLimitClear Sel)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (Z : Set M) (hZ : IsClosed Z)
    (hStage : ∀ k, Disjoint Z (S1.T k).stage.toThickened.thickening)
    (hCore : Disjoint Z (cdxUltra25_genericCoreSeamUnion G))
    (b : Cdx25p1CorridorGenericFamily sep → SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ)
    (hb : ∀ G' t, 0 < b G' t) :
    ∃ (G' : Cdx25p1CorridorGenericFamily sep)
      (hr : ∀ x, G.r_col x ≤ G'.r_col x)
      (hc : ∀ x, (G'.C x).disc.core = (G.C x).disc.core)
      (hm : ∀ x, discCoreMap4D (G'.C x).disc = discCoreMap4D (G.C x).disc),
      let Sel' := cdx25p1_transport_selection_coreEq Sel hr hc hm
      (∀ x, Set.range (G'.C x).disc.framing ⊆ Set.range (G.C x).disc.framing) ∧
      ∃ D : CdxUltra25SelectedWideBodyData Sel',
        Nonempty (Sub25SealOutCorBodyCert D.Body) ∧
        (∀ p, D.W.old.ε_s p < b G' (s2bParBranchTorusIdx (Sel'.partner p.1 p.2).1)) ∧
        Disjoint Z (⋃ x, (D.Body.branch x).bodyEnv) := by
  obtain ⟨G',hr,hc,hm,hSub,hFrames⟩ :=
    cdx25p1_prethin_generic_reserve_corridor (G := G) Z hZ hCore
  let Sel' := cdx25p1_transport_selection_coreEq Sel hr hc hm
  have hCaseA' : ∀ p : S2BPuncIdx Sel', (Sel'.partner p.1 p.2).1.2.1.isRight = false :=
    hCaseA
  have hGuard' : cdxUltra25_selectedLimitClear Sel' := hGuard
  obtain ⟨D,hCert,hSmall,hBody⟩ := cdx25p1_exists_selectedWide_reserve_corridor
    hFull hCr hClear hExt hGuard' hCaseA' Z hZ hStage hFrames (b G') (hb G')
  exact ⟨G',hr,hc,hm,hSub,D,hCert,hSmall,hBody⟩

#print axioms cdx25p1_exists_selectedWide_off_closed_corridor
end Poincare4DModern.Core
