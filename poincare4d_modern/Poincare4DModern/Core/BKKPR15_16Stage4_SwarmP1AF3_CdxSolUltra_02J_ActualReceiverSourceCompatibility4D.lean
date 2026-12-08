import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_02I_KeptSourcesClearClosedReceivers4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_02H_CappedDonorsAndKeptFramedExterior4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CappedReceiverFamily4D

/-! The actual capped receiver bank and fixed full-framed exterior tubes
form a closed Stage-1-clear physical obstacle, without any auxiliary
regularity or global finite-index hypotheses. The original unmodified
source body away from intended splice regions can be fitted into the
complement precisely when its retained core lies in that complement. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

private abbrev I := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq


private abbrev J := Bool × S2BPuncIdx Sel

/-- All receiving bodies, complete exterior tubes, and all full top
cap framings are protected together. -/
def cdxSolUltra_actualReceiverTubeTopEnvelope
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (T : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s))
    (A : J (Sel := Sel) → Cdx25B2RegularAnnulus M)
    (L : J (Sel := Sel) → Euc4 → M) : Set M :=
  ((⋃ i, L i '' modelPuncturedTorus4D) ∪ (⋃ i, (A i).F '' cdx25B_annulus)) ∪
    cdxSolUltra_fullTopEnvelope R T

/-- The simultaneous physical obstacle inherits closure and Stage-1
clearance from the actual capped receiver and full-framed exterior data. -/
theorem cdxSolUltra_actualReceiverTubeTopEnvelope_closed_clear
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (T : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s))
    (hCaps : ∀ b, CdxAstra25DonorCaps (R b) (T b))
    (hTopLF : LocallyFinite (fun i : J (Sel := Sel) =>
      range (T i.1 i.2 false).disc.framing ∪ range (T i.1 i.2 true).disc.framing))
    (hDonorLF : LocallyFinite (fun i : J (Sel := Sel) =>
      ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D))
    {flip : J (Sel := Sel) → Bool} {ρ : J (Sel := Sel) → ℝ}
    (A : J (Sel := Sel) → Cdx25B2RegularAnnulus M)
    (hA : CdxAstra25LocallyFiniteFramedExterior R T flip ρ A)
    (c d : J (Sel := Sel) → ℝ) (bq : J (Sel := Sel) → Bool)
    (L : J (Sel := Sel) → Euc4 → M)
    (hL : ∀ i, CdxAstra25SplicedDonor R T i (c i) (d i) (bq i) (L i))
    (hLinto : ∀ i, L i '' modelPuncturedTorus4D ⊆
      ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) :
    let Z := cdxSolUltra_actualReceiverTubeTopEnvelope R T A L
    IsClosed Z ∧ ∀ k, Disjoint (S1.T k).stage.toThickened.thickening Z := by
  intro Z
  have hLcompact (i : J (Sel := Sel)) : IsCompact (L i '' modelPuncturedTorus4D) := by
    obtain ⟨_,_,hDom,hCD,_⟩ := hL i
    exact s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn (hCD.continuousOn.mono hDom)
  have hLLF := hDonorLF.subset hLinto
  have hALF := hA.lf
  have hRClosed := hLLF.isClosed_iUnion (fun i => (hLcompact i).isClosed)
  have hAClosed := hALF.isClosed_iUnion (fun i => (cdx25B_regular_annulus_compact (A i)).isClosed)
  have hTopClosed := cdxSolUltra_fullTopEnvelope_closed R T hTopLF
  refine ⟨(hRClosed.union hAClosed).union hTopClosed,fun k => ?_⟩
  apply Disjoint.union_right
  · apply Disjoint.union_right
    · apply disjoint_iUnion_right.mpr
      intro i
      obtain ⟨_,_,_,_,_,_,_,_,hClear,_⟩ := hL i
      exact hClear.symm.mono_left
        ((subset_iUnion (fun m => (S1.T m).stage.toThickened.thickening) k).trans subset_union_left)
    · apply disjoint_iUnion_right.mpr
      intro i
      obtain ⟨δ,hδ,hClear⟩ := hA.clearance i
      exact (hClear.mono_left (self_subset_cthickening _)).symm.mono_left
        ((subset_iUnion (fun m => (S1.T m).stage.toThickened.thickening) k).trans
          (subset_union_left.trans (subset_union_left.trans subset_union_left)))
  · exact cdxSolUltra_fullTopEnvelope_stage1Clear R T hCaps k

/-- Compatibility of the full retained source family with the actual
receiver/tube/top-cap envelope reduces exactly to pointwise original-core
avoidance. This result keeps all existing kept-source clearance fields. -/
theorem cdxSolUltra_actualReceiver_keptSource_iff_coreAvoid
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε
      (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hExt : V0Stage1ExtClear S1)
    (Kdom Kinner : I (sep := sep) → Set ClosedD2)
    (hClosed : ∀ x, IsClosed (Kdom x))
    (hOff : ∀ x u, u ∈ Kdom x → u ∉ Sel.P x)
    (hInnerClosed : ∀ x, IsClosed (Kinner x))
    (hInnerSub : ∀ x u, u ∈ Kinner x → u ∈ Kdom x ∧ (u : Euc 2) ∈ OpenD2)
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (T : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s))
    (hCaps : ∀ b, CdxAstra25DonorCaps (R b) (T b))
    (hTopLF : LocallyFinite (fun i : J (Sel := Sel) =>
      range (T i.1 i.2 false).disc.framing ∪ range (T i.1 i.2 true).disc.framing))
    (hDonorLF : LocallyFinite (fun i : J (Sel := Sel) =>
      ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D))
    {flip : J (Sel := Sel) → Bool} {ρ : J (Sel := Sel) → ℝ}
    (A : J (Sel := Sel) → Cdx25B2RegularAnnulus M)
    (hA : CdxAstra25LocallyFiniteFramedExterior R T flip ρ A)
    (c d : J (Sel := Sel) → ℝ) (bq : J (Sel := Sel) → Bool)
    (L : J (Sel := Sel) → Euc4 → M)
    (hL : ∀ i, CdxAstra25SplicedDonor R T i (c i) (d i) (bq i) (L i))
    (hLinto : ∀ i, L i '' modelPuncturedTorus4D ⊆
      ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) :
    let Z := cdxSolUltra_actualReceiverTubeTopEnvelope R T A L
    (∀ x, Disjoint ((G.C x).disc.core '' Kdom x) Z) ↔
    ∃ C : ∀ x : I (sep := sep), SmoothCap4D (s2bParBdry x),
      let B (x : I (sep := sep)) := (C x).disc.framing '' {p : StandardHandle | p.1 ∈ Kdom x}
      let O (x : I (sep := sep)) := (C x).disc.framing '' {p : StandardHandle |
        (p.1 : Euc2) ∈ OpenD2 ∧ p.1 ∈ Kdom x}
      let B_inner (x : I (sep := sep)) := (C x).disc.framing '' {p : StandardHandle | p.1 ∈ Kinner x}
      (∀ x u, (C x).disc.core u = (G.C x).disc.core u) ∧
      (∀ x, range (C x).disc.framing ⊆ range (G.C x).disc.framing) ∧
      (∀ x, InjOn (C x).disc.extMap (handleToEuc4 '' {p : StandardHandle | p.1 ∈ Kdom x})) ∧
      Pairwise (Disjoint on B) ∧ LocallyFinite B ∧ IsClosed (⋃ x, B x) ∧
      (∀ x, Disjoint (O x) (v6StepDKbB Qv)) ∧
      (∀ k, Disjoint (range (sep.M_A1 k).disc.core) (⋃ x, B x) ∧
        Disjoint (range (sep.M_B1 k).disc.core) (⋃ x, B x)) ∧
      (∀ k (j : Fin (S1.C k).g),
        Disjoint ((S1.t k).torusMap j '' cdx24Neck516Domain) (⋃ x, B x)) ∧
      (∀ x, B_inner x ⊆ B x) ∧ LocallyFinite B_inner ∧ IsClosed (⋃ x, B_inner x) ∧
      (∀ k, Disjoint (S1.T k).stage.toThickened.thickening (⋃ x, B_inner x)) ∧
      Disjoint (⋃ x, B x) Z := by
  intro Z
  obtain ⟨hZ,hZstage⟩ := cdxSolUltra_actualReceiverTubeTopEnvelope_closed_clear
    R T hCaps hTopLF hDonorLF A hA c d bq L hL hLinto
  exact cdxSolUltra_keptSource_fullBody_clear_closed hFull probe hClear hExt
    Kdom Kinner hClosed hOff hInnerClosed hInnerSub hZ hZstage

#print axioms cdxSolUltra_actualReceiverTubeTopEnvelope_closed_clear
#print axioms cdxSolUltra_actualReceiver_keptSource_iff_coreAvoid
end Poincare4DModern.Core
