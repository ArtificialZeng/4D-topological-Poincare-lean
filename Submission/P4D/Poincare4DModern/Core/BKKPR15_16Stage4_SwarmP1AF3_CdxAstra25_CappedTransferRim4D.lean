import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_FramedSelfRim4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ExactBasePath4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02_TwoHitFingerPushAndExteriorDonor_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Transfer a marked self-crossing to the chosen pole of its assigned donor.
A closed set specified before the transfer is excluded from the entire
retained source rim, including both faces and every smaller normal width. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCaps Qv hLift} {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

/-- A controlled localized self-transfer on an assigned donor with a source
annulus separated from an additional closed set in the ambient manifold. -/
def CdxAstra25CappedSelfTransfer (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel)
    (extra : Set M) : Prop :=
  let x := p.1
  let u := p.2.1
  ∀ cut > (0 : ℝ), ∃ (W : CInfFramedDisc (s2bParBdry x)) (a : ℝ) (N : Set M),
    0 < a ∧ a ≤ cut ∧ u.1 ∈ OpenD2 ∧ ball u.1 a ⊆ OpenD2 ∧
    IsOpen N ∧ HasControlDiameter r (extra05E_r1BodyRadius η_fill) N ∧
    (S1.T x.1).stage.toThickened.thickening ⊆ N ∧ Set.range W.framing ⊆ N ∧
    W.core u = (D.torus p).torusMap (torusChordMap 0) ∧
    W.core u ∈ (S1.T x.1).stage.toThickened.thickening ∧
    W.core u ∈ s2bZopen Qv S1 ∧ W.core u ∈ S1.B.swarmRetainedBase S1.ρ x.1 ∧
    (∀ t : StandardHandle, Bijective
      (fderiv ℝ (chartAt Euc4 (W.extMap (handleToEuc4 t)) ∘ W.extMap) (handleToEuc4 t))) ∧
    (∀ t : attachingRegion, W.framing t.1 = (G.C x).disc.framing t.1) ∧
    (∀ v : ClosedD2, a ≤ ‖v.1-u.1‖ → W.core v = (G.C x).disc.core v) ∧
    W.core '' {v : ClosedD2 | ‖v.1-u.1‖ ≤ a} ∩ W.core '' {v : ClosedD2 | a ≤ ‖v.1-u.1‖} =
      (((G.C x).disc.core '' {v : ClosedD2 | ‖v.1-u.1‖ ≤ a}) ∩
        ((G.C x).disc.core '' {v : ClosedD2 | a ≤ ‖v.1-u.1‖})) \ {(G.C x).disc.core u} ∧
    (∀ y, y ≠ x → Set.range W.core ∩ Set.range (G.C y).disc.core =
      Set.range (G.C x).disc.core ∩ Set.range (G.C y).disc.core) ∧
    (∀ m, Disjoint (Set.range W.core)
      (Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
    (∀ k, k ≠ x.1 → Disjoint (W.core '' {v : ClosedD2 | v.1 ∈ OpenD2})
      (S1.T k).stage.toThickened.thickening) ∧
    (∀ k, Disjoint (W.core '' {v : ClosedD2 | v.1 ∈ OpenD2 ∧ a ≤ ‖v.1-u.1‖})
      (S1.T k).stage.toThickened.thickening) ∧
    ∃ d qmax : ℝ, a ≤ d ∧ d ≤ cut ∧ ‖u.1‖ + 2*d < 1 ∧ 0 < qmax ∧ qmax ≤ 1/2 ∧
      ∀ q : ℝ, 0 < q → q ≤ qmax →
        InjOn W.framing (cdxAstra25_selfSourceBand u.1 d q) ∧
        Disjoint (W.framing '' cdxAstra25_selfSourceBand u.1 d q)
          (cdxAstra25_selfSourceObstacles (G := G) x ∪ extra) ∧
        ∃ A : Cdx25B2RegularAnnulus M, A.F = W.extMap ∘ affDisc4D u.1 d ∘ scaleV4D q ∧
          A.F '' cdx25B_annulus ⊆ W.framing '' cdxAstra25_selfSourceBand u.1 d q ∧
          Disjoint (A.F '' cdx25B_annulus) (cdxAstra25_selfSourceObstacles (G := G) x ∪ extra)

/-- The donor pole is outside the private point because its full torus
misses the selected exact dual. The source radius is chosen after the
additional closed set and before the controlled transfer. -/
theorem cdxAstra25_capped_self_transfer
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel) (hs : p.1 = (Sel.partner p.1 p.2).1)
    (extra : Set M) (hClosed : IsClosed extra) (hMark : (G.C p.1).disc.core p.2.1 ∉ extra) :
    CdxAstra25CappedSelfTransfer D p extra := by
  let l := cdxAstra25_partnerBase Sel p
  let pole := (D.torus p).torusMap (torusChordMap 0)
  obtain ⟨z,_,hz,hr,hret,_⟩ := D.properties.2.2.2.2.2 p
  have hmem : torusChordMap 0 ∈ swarmFullThickTorus4D := by
    rw [← (show euc2ProdToEuc4 ((0:Euc2),0) = 0 from euc2ProdToEuc4CLM.map_zero)]
    exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (by simp) (by simp)
  have hoff : (Qv.Q.S.whitney l).core z ≠ Qv.Q.q l := by
    intro he
    apply disjoint_left.mp (D.properties.2.2.2.1 p l) ⟨_,hmem,rfl⟩
    rw [← hz,he]
    exact extra05_neckSlab_sub_exactDualCore Qv l (sep.M_B1 l) (sep.validMB1.hCollar l)
      (cdxAstra25_private_point_mem_exact Qv l)
  let atBase (k : Qv.Q.S.κ) : Prop :=
    (Qv.Q.S.whitney k).core z = pole ∧
      (∀ j, (S1.δ k).1 j ≤ ‖z.1 - (S1.C k).u j‖) ∧
      pole ∈ S1.B.swarmRetainedBase S1.ρ k ∧ (Qv.Q.S.whitney k).core z ≠ Qv.Q.q k
  have h0 : atBase l := ⟨hz,fun j => (hr j).le,hret,hoff⟩
  have heq : l = p.1.1 := congrArg Sigma.fst hs.symm
  obtain ⟨hPole,hRad,hRet,hOff⟩ := (congrArg atBase heq).mp h0
  intro cut hcut
  obtain ⟨d,hd,hdCut,hdU,hRim⟩ := cdxAstra25_self_transfer_source_room hFull p hs extra
    hClosed hMark cut hcut
  obtain ⟨W,a,N,hNo,hdiam,hS,hF,hforeign,ha,hcut',hball,hm,hreg,hbd,hext,hdel,hothers,hmain,htail⟩ :=
    cdxUltra25B_controlled_localized_self_hit_to_retained_point Sel p.1 p.2 hs d hd z hRad hOff
  have he := hm.trans hPole
  have hstage : W.core p.2.1 ∈ (S1.T p.1.1).stage.toThickened.thickening := by
    rw [he,S1.stage1_thickening_eq]
    exact Or.inl hRet
  obtain ⟨qmax,hq,hq2,hinj,hclear⟩ := hRim W (fun w hw => hext w (hcut'.trans hw))
  refine ⟨W,a,N,ha,hcut'.trans hdCut,hball (mem_ball_self ha),hball,hNo,hdiam,hS,hF,he,hstage,
    Or.inl (Or.inl (mem_iUnion.mpr ⟨_,hstage⟩)),he.symm ▸ hRet,
    hreg,hbd,hext,hdel,hothers,hmain,hforeign,htail,d,qmax,hcut',hdCut,hdU,hq,hq2,?_⟩
  intro q hpos hle
  have hsub : cdxAstra25_selfSourceBand p.2.1.1 d q ⊆ cdxAstra25_selfSourceBand p.2.1.1 d qmax :=
    fun _ h => ⟨h.1,h.2.1,h.2.2.trans hle⟩
  have hi := hinj.mono hsub
  have hc := hclear.mono_left (image_mono hsub)
  obtain ⟨A,hA,hASub⟩ := cdxAstra25_regular_self_source_annulus W p.2.1.1 hd hdU hpos (hle.trans hq2) hreg hi
  exact ⟨hi,hc,A,hA,hASub,hc.mono_left hASub⟩

#print axioms CdxAstra25CappedSelfTransfer
#print axioms cdxAstra25_capped_self_transfer
end Poincare4DModern.Core
