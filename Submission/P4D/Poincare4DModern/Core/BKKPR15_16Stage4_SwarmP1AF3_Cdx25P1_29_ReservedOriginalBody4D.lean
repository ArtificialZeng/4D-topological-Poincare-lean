import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_28_ForgetGenericPrethin4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The reserved-corridor body exists over the ORIGINAL generic family.
The pre-thinning is only a construction device. In particular its
larger collar threshold need not replace the original G.r_col in the
subsequent longitude analysis. -/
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
  {G : Cdx25p1CorridorGenericFamily sep} {Sel : Extra05EPunctureSelection G}

/-- Exact original-generic-family body with reserved closed-corridor
clearance, original attaching maps, targets, and the actual selected
wide plan. Both selected metadata and the full V11 OutCor certificate
live with the same physical Body. -/
theorem cdx25p1_exists_original_body_reserve_childA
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
      (hm : ∀ x, discCoreMap4D (G'.C x).disc = discCoreMap4D (G.C x).disc)
      (hsub : ∀ x, Set.range (G'.C x).disc.framing ⊆ Set.range (G.C x).disc.framing),
      let Sel' := cdx25p1_transport_selection_coreEq Sel hr hc hm
      ∃ D : CdxUltra25SelectedWideBodyData Sel',
        let Body := cdx25p1_forget_generic_prethin hsub D.Body
        Nonempty (Sub25SealOutCorBodyCert Body) ∧
        (∀ p, D.W.old.ε_s p < b G' (s2bParBranchTorusIdx (Sel'.partner p.1 p.2).1)) ∧
        Disjoint Z (⋃ x, (Body.branch x).bodyEnv) := by
  obtain ⟨G',hr,hc,hm,hsub,D,⟨Cert⟩,hSmall,hBody⟩ :=
    cdx25p1_exists_selectedWide_off_closed_corridor hFull hCr hClear hExt hGuard hCaseA Z hZ hStage hCore b hb
  refine ⟨G',hr,hc,hm,hsub,D,⟨cdx25p1_forget_generic_prethin_cert hsub D.Body Cert⟩,hSmall,?_⟩
  simpa only [cdx25p1_forget_generic_prethin_env] using hBody

#print axioms cdx25p1_exists_original_body_reserve_childA
end Poincare4DModern.Core
