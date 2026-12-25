import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_41_CarrierOnlyV3Assembly4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Direct child certificates for the actual internal wide bodies.
Only clearances needed by the final Stage-2 handoff and witness are
recorded: the unused volume of local-fill balls is not an obstacle. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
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
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}

theorem cdxUltra25_topCapGood_congr
    {b₁ b₂ : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (C₁ : SmoothCap4D b₁) (C₂ : SmoothCap4D b₂)
    (hF : C₂.disc.framing = C₁.disc.framing) (hE : C₂.disc.extMap = C₁.disc.extMap)
    (hGood : CdxUltra25TopCapGood (sep := sep) C₁) :
    CdxUltra25TopCapGood (sep := sep) C₂ := by
  have hCore : C₂.disc.core = C₁.disc.core := by
    ext u
    change C₂.disc.framing (u,_) = C₁.disc.framing (u,_)
    exact congrFun (congrArg DFunLike.coe hF) _
  have hCoreMap : discCoreMap4D C₂.disc = discCoreMap4D C₁.disc := by
    funext z; unfold discCoreMap4D; rw [hE]
  exact ⟨by rw [hF]; exact hGood.1,
    fun m => by rw [hCore]; exact hGood.2.1 m,
    fun m => by rw [hCore]; exact hGood.2.2.1 m,
    fun m u v h => by rw [hCore] at h; exact hGood.2.2.2.1 m u v h,
    fun m u v h => by rw [hCore] at h; rw [hCoreMap]; exact hGood.2.2.2.2.1 m u v h,
    fun m => ⟨extra05E_filledPairing_of_eq_framing_extMap P.orient
      (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
      C₁ C₂ (sep.M_B1 m) hF hE (Classical.choice (hGood.2.2.2.2.2 m))⟩⟩

theorem cdxUltra25_wideBody_open_clear_fullB
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (B : CdxUltra25WideBranchBodyData GN x) :
    Disjoint (B.bodyEnv \ Set.range (s2bParBdry x).map) (v6StepDKbB Qv) := by
  refine B.hOpenBody_clear_bB.mono_left ?_
  rw [B.hBody_eq]
  rintro y ⟨h,hn⟩
  rcases h with ⟨q,hq,rfl⟩ | h
  · refine Or.inl ⟨q,⟨?_,hq⟩,rfl⟩
    by_contra hh
    have h1 : ‖(q.1 : Euc 2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (le_of_not_gt fun h => hh (mem_ball_zero_iff.mpr h))
    exact hn ⟨⟨q,mem_sphere_zero_iff_norm.mpr h1⟩,(B.C'.disc.agrees_boundary _).symm⟩
  · exact Or.inr h

theorem cdxUltra25_wideBody_range_of_zero
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (B : CdxUltra25WideBranchBodyData GN x) (hg : B.g = 0) :
    B.bodyEnv = Set.range B.C'.disc.framing := by
  have hempty : IsEmpty (Fin B.g) := ⟨fun j => Nat.not_lt_zero j.1 (hg ▸ j.2)⟩
  rw [B.hBody_eq]
  ext y
  constructor
  · rintro (⟨q,_,rfl⟩ | hy)
    · exact ⟨q,rfl⟩
    · obtain ⟨j,_⟩ := mem_iUnion.mp hy
      exact (hempty.false j).elim
  · rintro ⟨q,rfl⟩
    exact Or.inl ⟨q,fun j => (hempty.false j).elim,rfl⟩

theorem cdxUltra25_wideBody_basis_sub
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (B : CdxUltra25WideBranchBodyData GN x) (j : Fin B.g) :
    Set.range (B.bA j).map ⊆ B.bodyEnv ∧ Set.range (B.bB j).map ⊆ B.bodyEnv := by
  rw [B.hBody_eq]
  constructor
  · rintro _ ⟨q,rfl⟩
    exact Or.inr (mem_iUnion.mpr ⟨j,_,s2bCollarOutPt_mem_model false q,(B.hbA_eq j q).symm⟩)
  · rintro _ ⟨q,rfl⟩
    exact Or.inr (mem_iUnion.mpr ⟨j,_,s2bCollarOutPt_mem_model true q,(B.hbB_eq j q).symm⟩)

/-- Genus-zero branches require no new cap choices. The actual embedded
branch upgrade inherits all top-cap witness fields from the wide body. -/
theorem cdxUltra25_wideBody_embedded_topGood
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (B : CdxUltra25WideBranchBodyData GN x) (hg : B.g = 0)
    (G_br : SmoothModelGrope4D (s2bParBdry x) 1)
    (hCar : G_br.carrier ⊆ Set.range B.C'.disc.framing)
    (hOpen : G_br.openCapsCarrier ⊆ B.C'.disc.framing '' handleInterior) :
    (∀ i, CdxUltra25TopCapGood (sep := sep) (G_br.childA i)) ∧
      (∀ i, CdxUltra25TopCapGood (sep := sep) (G_br.childB i)) := by
  have hempty : IsEmpty (Fin B.g) := ⟨fun j => Nat.not_lt_zero j.1 (hg ▸ j.2)⟩
  have hRange := cdxUltra25_wideBody_range_of_zero B hg
  have hG_small := cdx25B_generic_small G x
  have hSmall : HasControlDiameter r (extra05_r1WhitRadius η_fill) (Set.range B.C'.disc.framing) :=
    hG_small.mono B.hSub_G
  have hTop {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
      (C : SmoothCap4D b)
      (hFram : Set.range C.disc.framing ⊆ Set.range B.C'.disc.framing)
      (hInner : C.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1/2} ⊆
        G_br.openCapsCarrier) : CdxUltra25TopCapGood (sep := sep) C := by
    have hCore : Set.range C.disc.core ⊆ B.bodyEnv :=
      C.disc.range_core_subset.trans (hFram.trans (hRange ▸ subset_rfl))
    have hCapBdy (m : Qv.Q.S.κ) :
        Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
        Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ⊆
        v0AllCapBdy Qv := by
      rw [v0AllCapBdy]
      exact fun _ h => mem_iUnion.mpr ⟨m,h⟩
    have hInnerSub : C.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1/2} ⊆
        B.C'.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2 ∧
          ∀ j : Fin B.g, (GN.glued ⟨x,B.puncEquiv j⟩).r ≤
            ‖(q.1 : Euc 2)-((B.puncEquiv j).1 : Euc 2)‖} :=
      hInner.trans (hOpen.trans (Set.image_mono (by exact fun q hq => ⟨hq.1,fun j => (hempty.false j).elim⟩)))
    have hClearBdy (m : Qv.Q.S.κ) := B.hC_open_capBdy.mono hInnerSub (hCapBdy m)
    have hExt (m : Qv.Q.S.κ) :=
      (B.hBody_clear_MA1_exact m).mono_left hCore
    have hNS (m : Qv.Q.S.κ) := (hExt m).mono_right
      ((extra05_neckSlab_sub_exactDualCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)).trans subset_union_right)
    have hMB (m : Qv.Q.S.κ) : Disjoint (Set.range C.disc.core) (Set.range (sep.M_B1 m).disc.core) :=
      (hExt m).mono_right (subset_union_right.trans subset_union_right)
    have hNe (m : Qv.Q.S.κ) (u v : ClosedD2) (h : C.disc.core u = (sep.M_B1 m).disc.core v) : False :=
      Set.disjoint_left.mp (hMB m) ⟨u,rfl⟩ ⟨v,h.symm⟩
    exact ⟨extra05E_sub25_childA_small η_fill hSmall hFram,
      hClearBdy, hNS,
      fun m u v h => (hNe m u v h).elim,
      fun m u v h => (hNe m u v h).elim,
      fun m => ⟨(extra05E_capPairInZ_of_disjoint P.orient (extra05_r1CapRadius η_fill)
        (v0Stage4Obs Qv) ∅ C (sep.M_B1 m) (hMB m)).choose⟩⟩
  constructor <;> intro i
  · apply hTop (G_br.childA i)
    · exact ((extra05_height1_childFraming_sub G_br).1 i).trans
        ((union_subset subset_union_left (SwarmV5.swarmGuide_height1_openCaps_subset_carrier G_br)).trans hCar)
    · rintro _ ⟨u,hu,rfl⟩
      exact Or.inl (mem_iUnion.mpr ⟨i,(u,⟨0,mem_closedBall_self zero_le_one⟩),
        mem_ball_zero_iff.mpr (hu.trans (by norm_num)),rfl⟩)
  · apply hTop (G_br.childB i)
    · exact ((extra05_height1_childFraming_sub G_br).2 i).trans
        ((union_subset subset_union_left (SwarmV5.swarmGuide_height1_openCaps_subset_carrier G_br)).trans hCar)
    · rintro _ ⟨u,hu,rfl⟩
      exact Or.inr (mem_iUnion.mpr ⟨i,(u,⟨0,mem_closedBall_self zero_le_one⟩),
        mem_ball_zero_iff.mpr (hu.trans (by norm_num)),rfl⟩)

/- Actual caps on the internal wide body; these are the remaining geometric
data, not universal factories over unrelated literal bodies. -/
section GeneralDirectCaps
variable {η η_cap η_pre2 η_sep η_tor η_branch η_arm η_body : ControlRadius}
  {P' : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv' : P1APreparedStage3Output_v5 η P'}
  {hLift' : SwarmCliffordModelLiftEq_v5 Qv'}
  {S1' : SwarmV5.SwarmTorusStage1NeckHandoff Qv' hLift'}
  {outCaps' : Sub24OutwardCapsGen η_cap η_pre2 Qv' hLift'}
  {sep' : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv' hLift' outCaps' S1'}
  {G' : Extra05EGenericCapFamily (s2bParBdry (S1 := S1') (hG_eq := sep'.hG_eq))
    (s2bInitCap sep') P'.orient (s2bZopen Qv' S1') (s2bZcore sep')}
  {Sel' : Extra05EPunctureSelection G'}
  {V' : S2BParTorusVoronoiData η_tor Qv' hLift' S1'}
  {ρ_B' : Qv'.Q.S.κ → ℝ}
  {W' : CdxUltra25WideGlobalPlanGen η_branch Sel' V' ρ_B'}
  {GN' : CdxUltra25WideGluedNeckAndOuterDataGen η_arm W'}

structure CdxUltra25WideDirectCapsGen
    (Good : ∀ {b : FramedDiskBoundary M (stage3WhitneyObstacle P' Qv'.Q.S.F')}, SmoothCap4D b → Prop)
    (B : CdxUltra25WideBodyDataGen η_body GN') where
  CA : ∀ x (j : Fin (B.branch x).g), SmoothCap4D ((B.branch x).bA j)
  CB : ∀ x (j : Fin (B.branch x).g), SmoothCap4D ((B.branch x).bB j)
  hFinA : ∀ x j, (CA x j).disc.doublePoints.Finite
  hFinB : ∀ x j, (CB x j).disc.doublePoints.Finite
  hGoodA : ∀ x j, Good (CA x j)
  hGoodB : ∀ x j, Good (CB x j)
  hOpenA_body : ∀ x j y, Disjoint ((CA x j).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) (B.branch y).bodyEnv
  hOpenB_body : ∀ x j y, Disjoint ((CB x j).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) (B.branch y).bodyEnv
  hOpenA_stage1 : ∀ x j l, Disjoint ((CA x j).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) (S1'.T l).stage.toThickened.thickening
  hOpenB_stage1 : ∀ x j l, Disjoint ((CB x j).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) (S1'.T l).stage.toThickened.thickening
  hOpenA_loc : ∀ x j, Disjoint ((CA x j).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) (s2bLocalFillGropeUnion S1')
  hOpenB_loc : ∀ x j, Disjoint ((CB x j).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) (s2bLocalFillGropeUnion S1')
  hOpenA_ownCol : ∀ x j, Disjoint ((CA x j).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) ((Qv'.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf)
  hOpenB_ownCol : ∀ x j, Disjoint ((CB x j).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) ((Qv'.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf)
  hOpenA_forCol : ∀ x j l, l ≠ x.1 → Disjoint ((CA x j).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) (Set.range (Qv'.Q.S.outerCollar l).collarMap)
  hOpenB_forCol : ∀ x j l, l ≠ x.1 → Disjoint ((CB x j).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) (Set.range (Qv'.Q.S.outerCollar l).collarMap)

end GeneralDirectCaps

abbrev CdxUltra25WideDirectCaps (B : CdxUltra25WideBodyData GN) :=
  CdxUltra25WideDirectCapsGen (fun {b} C => CdxUltra25TopCapGood (sep := sep) (b := b) C) B

#print axioms cdxUltra25_topCapGood_congr
#print axioms cdxUltra25_wideBody_open_clear_fullB
#print axioms cdxUltra25_wideBody_range_of_zero
#print axioms cdxUltra25_wideBody_basis_sub
#print axioms cdxUltra25_wideBody_embedded_topGood
end Poincare4DModern.Core
