import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_52D_SelectedWideRegularExit4D

/-! Direct sphere-to-child-cap transfer on the actual selected wide
carrier. The annular corridor has exact framed ends and clear
positive-time image; no literal Extra05ESub25BodyData, closed local-fill
ball avoidance, or universal ChildB factory is required. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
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

/-- An actual punctured dual sphere avoids the full carrier obstacle
for the direct Stage-2 body, including local-fill carriers. -/
theorem cdxUltra25_sphere_clear_directCarrier
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (k : Qv.Q.S.κ)
    (Sph : S31CSub25PuncturedDualSphere Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) k) :
    Disjoint (Set.range Sph.D_sph.disc.framing) (cdxUltra25_directChildCarrierObs B x) := by
  unfold cdxUltra25_directChildCarrierObs
  refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
    Sph.hFraming_disj_body (disjoint_iUnion_right.mpr Sph.hFraming_disj_stage1)) ?_)
      ((Sph.hFraming_disj_collar x.1).mono_right (Set.image_subset_range _ _)))
    (disjoint_iUnion_right.mpr fun l => Sph.hFraming_disj_collar l.1)
  rw [Set.disjoint_left]
  intro z hz hloc
  obtain ⟨⟨l,j⟩,hj⟩ := mem_iUnion.mp hloc
  cases hk : S1.kind l j with
  | parallelTorus => simp [hk] at hj
  | localFill _ fill _ _ _ _ _ _ =>
    simp only [hk] at hj
    exact Set.disjoint_left.mp (Sph.hFraming_disj_localFill l j (by
      simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus,hk])) hz
        (by
          obtain ⟨_,⟨p,hp,rfl⟩,rfl⟩ := (union_subset fill.hGA_sub fill.hGB_sub) hj
          exact ⟨_,⟨p,hp.1.le,rfl⟩,rfl⟩)

/-- The literal direct Wide bB attaching boundary belongs to the
chosen branch's closed body. -/
theorem cdxUltra25_wide_bB_sub_directCarrier
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g) :
    Set.range ((B.branch x).bB j).map ⊆ cdxUltra25_directChildCarrierObs B x := by
  rintro _ ⟨q,rfl⟩
  unfold cdxUltra25_directChildCarrierObs
  left; left; left; left
  refine mem_iUnion.mpr ⟨x,?_⟩
  rw [(B.branch x).hBody_eq,(B.branch x).hbB_eq j q]
  exact Or.inr (mem_iUnion.mpr ⟨j,_,s2bCollarOutPt_mem_model true q,rfl⟩)

/-- On the actual selected wide body, a V2 dual sphere and an
annular corridor to the actual bB seam produce the required finite
smooth direct child, with all original signs and filled pairings.
No abstract Body conversion or envelope over arbitrary bodies. -/
theorem cdxUltra25_direct_childB_of_sphere_annulus
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g)
    (k : Qv.Q.S.κ)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) k)
    (A : Cdx25BAnnulusGeometry Sph.D_sph ((B.branch x).bB j)
      (cdxUltra25_directChildCarrierObs B x)
      (⋃ m, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ∪ Set.range (sep.M_B1 m).disc.core)
      r (stage4TwoRoundEta_v4 η_fill)) :
    ∃ D : SmoothCap4D ((B.branch x).bB j), D.disc.doublePoints.Finite ∧
      CdxUltra25TopCapGood (sep := sep) D ∧
      Disjoint (D.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        (cdxUltra25_directChildCarrierObs B x) := by
  let Z := cdxUltra25_directChildCarrierObs B x
  have hBdy := cdxUltra25_wide_bB_sub_directCarrier B x j
  have hSphere := cdxUltra25_sphere_clear_directCarrier B x k Sph.toS31CSub25PuncturedDualSphere
  have hAnn_exact (m : Qv.Q.S.κ) :
      Disjoint (A.F '' cdx25B_annulus ∪ A.V)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ∪ Set.range (sep.M_B1 m).disc.core) :=
    A.hAnn_exact.mono_right (Set.subset_iUnion (fun m => SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ∪ Set.range (sep.M_B1 m).disc.core) m)
  obtain ⟨D,hFin,hRange,hOpen,hHalf,hGerm,hOuter⟩ :=
    s31c_attachSmoothAnnulus4D_finDP Sph.D_sph Sph.hFin Sph.hCollar_inj Sph.hCore_half_disj
      A.hU_open A.hAnn_sub A.hF_cd A.hF_bij A.hF_inj A.hIn A.hOut
      A.hDisj_sphere (A.hAnn_K.mono_left subset_union_left)
      (hSphere.mono (Set.image_subset_range _ _) hBdy)
      (A.hOpen_clear.mono subset_union_left hBdy)
      A.V A.hV_open A.hV_seam (A.hAnn_K.mono_left subset_union_right)
      (A.hOpen_clear.mono subset_union_right hBdy)
  have hHitHalf (m : Qv.Q.S.κ) (u v : ClosedD2)
      (he : D.disc.core u = (sep.M_B1 m).disc.core v) : ‖(u : Euc 2)‖ < 1/2 := by
    by_contra h
    rcases hOuter u (le_of_not_gt h) with (⟨w, hw, hwe⟩ | hAnn) | hV
    · exact False.elim (not_lt_of_ge hw (Sph.hHit_inner m w v (hwe.trans he)).1)
    · exact Set.disjoint_left.mp (hAnn_exact m) (Or.inl hAnn) (Or.inr ⟨v, he.symm⟩)
    · exact Set.disjoint_left.mp (hAnn_exact m) (Or.inr hV) (Or.inr ⟨v, he.symm⟩)
  have hPairAll (m : Qv.Q.S.κ) := s31c_transport_filledPairing_scale32 P.orient
    Sph.D_sph D (sep.M_B1 m) hHalf hGerm (Sph.hHit_inner m) (hHitHalf m) (Sph.hHit_transv m)
    (Classical.choice (Sph.hPair m))
  have hClearNeck (m : Qv.Q.S.κ) :
      Disjoint (Set.range D.disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u,rfl⟩ hz
    by_cases hu : ‖(u : Euc 2)‖ ≤ 1/2
    · rw [hHalf u hu] at hz
      exact Set.disjoint_left.mp (Sph.hCore_clear_neckSlab m) ⟨_,rfl⟩ hz
    · rcases hOuter u (le_of_not_ge hu) with (⟨w,_,he⟩ | hAnn) | hV
      · exact Set.disjoint_left.mp (Sph.hCore_clear_neckSlab m) ⟨w,he⟩ hz
      · exact Set.disjoint_left.mp (hAnn_exact m) (Or.inl hAnn) (Or.inl hz)
      · exact Set.disjoint_left.mp (hAnn_exact m) (Or.inr hV) (Or.inl hz)
  have hMerS : (A.merTube ∩ Set.range Sph.D_sph.disc.framing).Nonempty := by
    let q : attachingRegion := extra05E_baseAttPt
    refine ⟨Sph.b_punc.map q, A.hAnn_mer (Or.inr (A.hV_seam ⟨q,rfl⟩)),?_⟩
    exact ⟨q.1,Sph.D_sph.disc.agrees_boundary q⟩
  have hSub : Set.range D.disc.framing ⊆ A.merTube ∪ Set.range Sph.D_sph.disc.framing := by
    intro z hz
    rcases hRange hz with (hS | hA) | hV
    · exact Or.inr hS
    · exact Or.inl (A.hAnn_mer (Or.inl hA))
    · exact Or.inl (A.hAnn_mer (Or.inr hV))
  have hSmall := extra05E_sub25_childB_small η_fill A.hMer_small
    (s31c_sub25_cball_props Qv sep k).1 (sep.validMB1.hSmall k)
    (s31c_sub25_cball_props Qv sep k).2 Sph.hFraming_sub hMerS hSub
  refine ⟨D,hFin,⟨hSmall,?_,hClearNeck,fun m => (hPairAll m).1,
    fun m => (hPairAll m).2.1,fun m => (hPairAll m).2.2⟩,?_⟩
  · intro m
    rw [Set.disjoint_left]
    rintro _ ⟨u,hu,rfl⟩ hz
    rw [hHalf u hu.le] at hz
    exact Set.disjoint_left.mp (Sph.hCore_clear_capBdy m) ⟨_,rfl⟩ hz
  · rw [Set.disjoint_left]
    intro z hz hb
    rcases hOpen hz with (hS|hA)|hV
    · exact Set.disjoint_left.mp hSphere ((Set.image_subset_range _ _) hS) hb
    · exact Set.disjoint_left.mp A.hOpen_clear (Or.inl hA) hb
    · exact Set.disjoint_left.mp A.hOpen_clear (Or.inr hV) hb

/-- The chosen sphere-and-annulus geometry is sufficient for the
pointwise direct childB leaf used by the unchanged Round-1 assembler. -/
theorem cdxUltra25_direct_childB_coreEntry_of_sphere_annulus
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g)
    (k : Qv.Q.S.κ)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) k)
    (A : Cdx25BAnnulusGeometry Sph.D_sph ((B.branch x).bB j)
      (cdxUltra25_directChildCarrierObs B x)
      (⋃ m, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ∪ Set.range (sep.M_B1 m).disc.core)
      r (stage4TwoRoundEta_v4 η_fill)) :
    CdxUltra25WideCoreEntryCap B x ((B.branch x).bB j) := by
  obtain ⟨D,hFin,hGood,hClear⟩ := cdxUltra25_direct_childB_of_sphere_annulus B x j k Sph A
  refine ⟨D,hFin,hGood,hClear.mono_left ?_,1/2,by norm_num,by norm_num,
    hClear.mono_left (Set.image_mono fun _ h => h.2)⟩
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨(u,⟨0,mem_closedBall_self zero_le_one⟩),hu,rfl⟩

/-- Assemble the unchanged frozen witness on the same selected wide
body from independently constructed ChildA core/entry caps and
pointwise ChildB sphere-and-annulus geometry. -/
theorem cdxUltra25_round1_of_wide_sphereAnnuli
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (B : CdxUltra25WideBodyData GN)
    (hA : ∀ x (j : Fin (B.branch x).g), CdxUltra25WideCoreEntryCap B x ((B.branch x).bA j))
    (hB : ∀ x (j : Fin (B.branch x).g), ∃ k : Qv.Q.S.κ,
      ∃ Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) k,
        Nonempty (Cdx25BAnnulusGeometry Sph.D_sph ((B.branch x).bB j)
          (cdxUltra25_directChildCarrierObs B x)
          (⋃ m, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ∪ Set.range (sep.M_B1 m).disc.core)
          r (stage4TwoRoundEta_v4 η_fill))) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) := by
  refine cdxUltra25_round1_of_wide_coreEntry probe hClear B hA ?_
  intro x j
  obtain ⟨k,Sph,⟨A⟩⟩ := hB x j
  exact cdxUltra25_direct_childB_coreEntry_of_sphere_annulus B x j k Sph A

#print axioms cdxUltra25_sphere_clear_directCarrier
#print axioms cdxUltra25_wide_bB_sub_directCarrier
#print axioms cdxUltra25_direct_childB_of_sphere_annulus
#print axioms cdxUltra25_direct_childB_coreEntry_of_sphere_annulus
#print axioms cdxUltra25_round1_of_wide_sphereAnnuli
end Poincare4DModern.Core
