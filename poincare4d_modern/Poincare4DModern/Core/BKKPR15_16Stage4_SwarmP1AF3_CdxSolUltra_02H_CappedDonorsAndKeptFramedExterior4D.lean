import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_03C1_InnerKeptFramedExteriorTubes4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_02F_GloballyCappedCrossingDonors4D

/-! A simultaneous capped donor and retained-source selection on the
original crossing family, including complete framed exterior tubes
that avoid all chosen top-cap framings. No global finiteness assumption
and no independently supplied closed top-cap obstacle. The exterior
tube ends are still the Stage-1 shell and pole, not the source rims. -/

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


/-- The actual full top-cap envelope includes all four caps per
selected crossing and both complete boundary frames. -/
def cdxSolUltra_fullTopEnvelope
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (T : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s)) : Set M :=
  ⋃ i : Bool × S2BPuncIdx Sel, (range (T i.1 i.2 false).disc.framing ∪
    range (T i.1 i.2 true).disc.framing)

/-- Local finiteness, rather than a finite global puncture index,
makes the entire envelope a legitimate closed obstacle. -/
theorem cdxSolUltra_fullTopEnvelope_closed
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (T : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s))
    (hLF : LocallyFinite (fun i : Bool × S2BPuncIdx Sel =>
      range (T i.1 i.2 false).disc.framing ∪ range (T i.1 i.2 true).disc.framing)) :
    IsClosed (cdxSolUltra_fullTopEnvelope R T) := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  exact hLF.isClosed_iUnion fun i =>
    ((isCompact_range (T i.1 i.2 false).disc.framing.continuous).union
      (isCompact_range (T i.1 i.2 true).disc.framing.continuous)).isClosed

/-- Full framings, not merely the open cap cores, clear every Stage-1
body. Therefore they can be included in the exterior-tube obstacle. -/
theorem cdxSolUltra_fullTopEnvelope_stage1Clear
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (T : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s))
    (hCaps : ∀ b, CdxAstra25DonorCaps (R b) (T b)) :
    ∀ k, Disjoint (S1.T k).stage.toThickened.thickening (cdxSolUltra_fullTopEnvelope R T) := by
  intro k
  apply disjoint_iUnion_right.mpr
  intro i
  have hsub : (S1.T k).stage.toThickened.thickening ⊆
      cdxAstra25_stageUnion S1 ∪ cdxAstra25_crossingValues Sel :=
    (subset_iUnion (fun m => (S1.T m).stage.toThickened.thickening) k).trans subset_union_left
  exact (((hCaps i.1 i.2 false).2.2.2.symm.mono_left hsub).union_right
    ((hCaps i.1 i.2 true).2.2.2.symm.mono_left hsub))

/-- Every open top cap avoids the entire half-width donor family,
including its own donor. The complete foreign-donor framing condition
proves the off-diagonal cases. -/
theorem cdxSolUltra_openTop_clear_allThinDonors
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (T : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s))
    (hCaps : ∀ b, CdxAstra25DonorCaps (R b) (T b))
    (hForeign : CdxAstra25ForeignDonorClear R T) :
    ∀ (i j : Bool × S2BPuncIdx Sel) s,
      Disjoint ((T i.1 i.2 s).disc.framing '' {q : StandardHandle | q.1.1 ∈ OpenD2})
        ((((R j.1).torus j.2).torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D) := by
  intro i j s
  by_cases h : j = i
  · subst j
    exact (hCaps i.1 i.2 s).2.2.1
  · apply (hForeign i j s h).mono (image_subset_range _ _) 
    rintro x ⟨z,hz,rfl⟩
    exact ⟨_,modelPuncturedTorus4D_subset_swarmFullThickTorus4D
      (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz),rfl⟩

theorem cdxSolUltra_cappedDonors_keptSource_framedExterior
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
        cdxUltra25B_angularReserveUnion Qv) S1)
    (Kdom Kinner : I (sep := sep) → Set ClosedD2)
    (hClosed : ∀ x, IsClosed (Kdom x))
    (hOff : ∀ x u, u ∈ Kdom x → u ∉ Sel.P x)
    (hInnerClosed : ∀ x, IsClosed (Kinner x))
    (hInnerSub : ∀ x u, u ∈ Kinner x → u ∈ Kdom x ∧ (u : Euc 2) ∈ OpenD2)
    (hExtra : SwM1DonorSepExtra sep)
    (H : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (flipW : Bool × S2BPuncIdx Sel → Bool)
    (ρ_cap : Bool × S2BPuncIdx Sel → ℝ) (hρcap : ∀ i, 0 < ρ_cap i) :
    ∃ (R : Bool → CdxAstraV3BDonorFamily Sel)
      (T : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s))
      (C : ∀ x : I (sep := sep), SmoothCap4D (s2bParBdry x))
      (A : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M),
      let B (x : I (sep := sep)) := (C x).disc.framing '' {p : StandardHandle | p.1 ∈ Kdom x}
      let O (x : I (sep := sep)) := (C x).disc.framing '' {p : StandardHandle |
        (p.1 : Euc2) ∈ OpenD2 ∧ p.1 ∈ Kdom x}
      let B_inner (x : I (sep := sep)) := (C x).disc.framing '' {p : StandardHandle | p.1 ∈ Kinner x}
      let Z := cdxSolUltra_fullTopEnvelope R T
      let Z_full := Z ∪ ⋃ x, B_inner x
      (∀ p q, Disjoint (((R false).torus p).torusMap '' swarmFullThickTorus4D)
        (((R true).torus q).torusMap '' swarmFullThickTorus4D)) ∧
      (∀ b p, Disjoint (((R b).torus p).torusMap '' swarmFullThickTorus4D) (cdxAstra25_crossingValues Sel)) ∧
      (∀ b, CdxAstra25DonorCaps (R b) (T b)) ∧ CdxAstra25ForeignDonorClear R T ∧
      LocallyFinite (fun i : Bool × S2BPuncIdx Sel => ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) ∧
      LocallyFinite (fun i : Bool × S2BPuncIdx Sel => range (T i.1 i.2 false).disc.framing ∪
        range (T i.1 i.2 true).disc.framing) ∧
      (∀ (i j : Bool × S2BPuncIdx Sel) s,
        Disjoint ((T i.1 i.2 s).disc.framing '' {q : StandardHandle | q.1.1 ∈ OpenD2})
          ((((R j.1).torus j.2).torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D)) ∧
      (∀ (i j : Bool × S2BPuncIdx Sel) s,
        Disjoint (range (T i.1 i.2 s).disc.framing) ((A j).F '' cdx25B_annulus)) ∧
      (∀ x u, (C x).disc.core u = (G.C x).disc.core u) ∧
      (∀ x, range (C x).disc.framing ⊆ range (G.C x).disc.framing) ∧
      (∀ x, InjOn (C x).disc.extMap (handleToEuc4 '' {p : StandardHandle | p.1 ∈ Kdom x})) ∧
      Pairwise (Disjoint on B) ∧ LocallyFinite B ∧ IsClosed (⋃ x, B x) ∧
      (∀ x, Disjoint (O x) (v6StepDKbB Qv)) ∧
      (∀ k, Disjoint (range (sep.M_A1 k).disc.core) (⋃ x, B x) ∧
        Disjoint (range (sep.M_B1 k).disc.core) (⋃ x, B x)) ∧
      (∀ k (j : Fin (S1.C k).g),
        Disjoint ((S1.t k).torusMap j '' cdx24Neck516Domain) (⋃ x, B x)) ∧
      (∀ x, B_inner x ⊆ B x) ∧ IsClosed Z_full ∧
      Pairwise (Disjoint on fun i => (A i).F '' cdx25B_annulus) ∧
      LocallyFinite (fun i => (A i).F '' cdx25B_annulus) ∧
      (∀ i b p, Disjoint ((A i).F '' cdx25B_annulus)
        ((((R b).torus p).torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D)) ∧
      ∀ i : Bool × S2BPuncIdx Sel,
        let idx := s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
        let k := idx.1
        let Φ_B := (S1.B.base k).F (S1.ρ k)
        ∃ (z : ClosedD2) (b_q : Bool) (a_exit : Euc 2) (δ_out ρ_pole R_lo R_hi : ℝ),
          Φ_B (euc2ProdToEuc4 (z.1, 0)) = ((R i.1).torus i.2).torusMap (torusChordMap 0) ∧
          0 < δ_out ∧ 0 < ρ_pole ∧ ρ_pole ≤ ρ_cap i ∧ 1 < R_lo ∧ R_lo < R_hi ∧ R_hi < 9 / 8 ∧
          (∀ u ∈ Metric.closedBall a_exit δ_out,
            (1 - 1 / 128 : ℝ) * (S1.δ k).1 idx.2.1 < ‖u - (S1.C k).u idx.2.1‖ ∧
            ‖u - (S1.C k).u idx.2.1‖ < (S1.δ k).1 idx.2.1 ∧
            1 / 4 < ‖sub24Prot_collarQInv b_q ((S1.C k).u idx.2.1) ((S1.δ k).1 idx.2.1) u‖ ∧
            ‖sub24Prot_collarQInv b_q ((S1.C k).u idx.2.1) ((S1.δ k).1 idx.2.1) u‖ < 1 / 4 + 1 / 1024) ∧
          (∀ q : attachingRegion,
            let u_q := a_exit + δ_out • tgReflY2D (flipW i) q.1.2.1
            (A i).F (handleToEuc4 q.1) = Φ_B (euc2ProdToEuc4 (u_q, R_lo • q.1.1.1)) ∧
            (A i).F (handleToEuc4 q.1) = (S1.t k).torusMap idx.2.1 (torusChordMap (euc2ProdToEuc4
              (sub24Prot_collarQInv b_q ((S1.C k).u idx.2.1) ((S1.δ k).1 idx.2.1) u_q,
                R_lo • q.1.1.1)))) ∧
          (∀ q : attachingRegion,
            (A i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              Φ_B (euc2ProdToEuc4 (z.1 + ρ_pole • tgReflY2D (flipW i) q.1.2.1,
                R_hi • q.1.1.1))) ∧
          (A i).F '' cdx25B_annulus ⊆ interior (S1.B.N k) ∧
          HasControlDiameter r (stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill))
            ((A i).F '' cdx25B_annulus) ∧
          Disjoint ((A i).F '' cdx25B_annulus)
            ((⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
              cdxAstraV3B_donorTubeObstacle sep ∪ Z_full) ∧
          Disjoint ((A i).F '' cdx25B_annulus) (v6StepDKbB Qv) := by
  obtain ⟨R,T,hDE,hMarks,hCaps,hForeign,hLF,hTopLF⟩ :=
    cdxSolUltra_cap_selected_donors_off_all_crossings Sel hFull hExtra hClear
  let Z := cdxSolUltra_fullTopEnvelope R T
  have hZ : IsClosed Z := cdxSolUltra_fullTopEnvelope_closed R T hTopLF
  have hZ_clear := cdxSolUltra_fullTopEnvelope_stage1Clear R T hCaps
  obtain ⟨C,A,hCore,hSub,hInj,hPw,hBLF,hBcl,hWall,hM1,hNeck,hIsub,hZcl,hApw,hALF,hAD,hAT⟩ :=
    cdxSolUltra_keptSource_innerObstacle_framedExterior hFull probe hClear Kdom Kinner hClosed hOff
      hInnerClosed hInnerSub hZ hZ_clear R H flipW ρ_cap hρcap
  refine ⟨R,T,C,A,hDE,hMarks,hCaps,hForeign,hLF,hTopLF,
    cdxSolUltra_openTop_clear_allThinDonors R T hCaps hForeign,?_,
    hCore,hSub,hInj,hPw,hBLF,hBcl,hWall,hM1,hNeck,hIsub,hZcl,hApw,hALF,hAD,hAT⟩
  intro i j s
  obtain ⟨z,b_q,a_exit,δ_out,ρ_pole,R_lo,R_hi,hz,hδ,hρ,hρcap',hRlo,hRmid,hRhi,hRoom,hIn,hOut,hN,hSmall,hObs,hBwall⟩ :=
    hAT j
  have hTsub : range (T i.1 i.2 s).disc.framing ⊆ Z := by
    intro m hm
    cases s
    · exact mem_iUnion.mpr ⟨i,Or.inl hm⟩
    · exact mem_iUnion.mpr ⟨i,Or.inr hm⟩
  exact hObs.symm.mono_left (hTsub.trans (subset_union_left.trans subset_union_right))

#print axioms cdxSolUltra_fullTopEnvelope_closed
#print axioms cdxSolUltra_fullTopEnvelope_stage1Clear
#print axioms cdxSolUltra_openTop_clear_allThinDonors
#print axioms cdxSolUltra_cappedDonors_keptSource_framedExterior
end Poincare4DModern.Core
