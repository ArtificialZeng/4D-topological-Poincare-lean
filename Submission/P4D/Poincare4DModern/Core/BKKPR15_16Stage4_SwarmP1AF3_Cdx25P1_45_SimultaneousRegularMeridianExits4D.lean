import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_44_SimultaneousMeridianRooms4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_02_AnnulusSeam4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Regular meridian departures with positive lengths, pairwise disjoint
closed annular images, local finiteness, and the exact literal boundary
maps. None of these choices changes the already chosen longitude body. -/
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

/-- Retain the exact selected-index bijection, including the
finite genus index on the literal Body. -/
def cdx25p1_selectedPuncEquiv (D : CdxUltra25SelectedWideBodyData Sel) :
    Cdx25p1SelectedBodyPuncIdx D ≃ S2BPuncIdx Sel :=
  Equiv.sigmaCongrRight (fun x => (D.f x).trans (D.B.branch x).puncEquiv)

theorem cdx25p1_selectedPuncEquiv_apply (D : CdxUltra25SelectedWideBodyData Sel)
    (i : Cdx25p1SelectedBodyPuncIdx D) :
    cdx25p1_selectedPuncEquiv D i = cdx25p1_selectedPunc D i.1 i.2 := rfl

/-- The regular annulus can be made to stay in ANY given open room
containing the full literal seam, while retaining all native control
and clearance conditions of the original departure. -/
theorem cdx25p1_regular_meridian_exit_in_room
    (D : CdxUltra25SelectedWideBodyData Sel)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (i : Fin (D.Body.branch x).genus)
    (U : Set M) (hU : IsOpen U)
    (hSeam : cdx25p1_meridianSeam D (cdx25p1_selectedPunc D x i) ⊆ U) :
    let p := cdx25p1_selectedPunc D x i
    let F := cdxUltra25_widePlanTEnd D.W.old p (D.GN.glued p).sgnV1
    ∃ (d : ℝ) (A : Cdx25B2RegularAnnulus M),
      0 < d ∧ d ≤ 1/16 ∧
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) =
        F (cdxUltra25_wideExitRawFramed d (1,q))) ∧
      (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        ((D.Body.branch x).bB i).map q) ∧
      A.F '' cdx25B_annulus ⊆ U ∧
      Disjoint (A.F '' cdx25B_openAnnulus) (cdxUltra25_directChildCarrierObs D.B x) ∧
      Disjoint (A.F '' cdx25B_annulus)
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪
          ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (A.F '' cdx25B_annulus) := by
  intro p F
  let j := D.f x i
  obtain ⟨d₀,hd₀,hd₀',H,_hInj,hH,_hH0,hBody,_hBdy,hStage,hLocal,hOwn,hFor,hExact,_hCr,_hSmall,_hSmall'⟩ :=
    cdxUltra25_direct_wide_meridian_collar D.B x j
  obtain ⟨d₁,hd₁,_hd₁',hRoom⟩ := cdxUltra25_wide_framed_exit_shrink_closed F
    (D.W.regular p (D.GN.glued p).sgnV1).1.continuousOn Uᶜ hU.isClosed_compl
    (Set.disjoint_left.mpr fun _ hz => by exact fun hn => hn (hSeam hz))
  let d := min d₀ d₁
  have hd : 0 < d := lt_min hd₀ hd₁
  have hd' : d ≤ 1/16 := (min_le_left _ _).trans hd₀'
  obtain ⟨hV,hSub,hCD,hBij,hLInj,hOut,hIn,_hShell,hFixed,hSize,_hSize'⟩ :=
    cdxUltra25_actual_wide_meridianExitAnnulus D.GN D.B x j hd hd'
  let A : Cdx25B2RegularAnnulus M := {
    U := cdxUltra25_meridianExitAnnulusDom
    F := F ∘ cdxUltra25_meridianExitAnnulusModel d
    hU := hV
    hSub := hSub
    hcd := hCD
    hbij := hBij
    hinj := hLInj.mono hSub }
  have hRange : A.F '' cdx25B_annulus ⊆ Set.range H := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨q,_,hEq⟩ := cdx25B_exit_annulus_param hd hd' z hz
    obtain ⟨q',_,hEq'⟩ := cdx25p1_wideExit_restrict hd₀ hd (min_le_left _ _) q
    exact ⟨q',by change H q' = F (cdxUltra25_meridianExitAnnulusModel d z); rw [hH,hEq,hEq']; rfl⟩
  have hOpen : Disjoint (A.F '' cdx25B_openAnnulus) (⋃ y, (D.B.branch y).bodyEnv) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ hbad
    obtain ⟨q,hq,hEq⟩ := cdx25B_exit_annulus_param hd hd' z ⟨hz.1,hz.2.1.le,hz.2.2⟩
    obtain ⟨q',hpos,hEq'⟩ := cdx25p1_wideExit_restrict hd₀ hd (min_le_left _ _) q
    have hqpos : 0 < (q.1 : ℝ) := by rw [hq]; linarith [hz.2.1]
    apply hBody q' (hpos hqpos)
    change F (cdxUltra25_meridianExitAnnulusModel d z) ∈ _ at hbad
    rwa [hH,← hEq',← hEq]
  have hOpenSub : A.F '' cdx25B_openAnnulus ⊆ Set.range H :=
    (image_mono (show cdx25B_openAnnulus ⊆ cdx25B_annulus from fun _ hz => ⟨hz.1,hz.2.1.le,hz.2.2⟩)).trans hRange
  refine ⟨d,A,hd,hd',hIn,?_,?_,?_,?_,hSize⟩
  · intro q
    rw [(D.hSelected x i).2.1]
    exact hOut q
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨q,_,hq⟩ := cdx25B_exit_annulus_param hd hd' z hz
    obtain ⟨q',_,hq'⟩ := cdx25p1_wideExit_restrict hd₁ hd (min_le_right _ _) q
    change F (cdxUltra25_meridianExitAnnulusModel d z) ∈ U
    rw [hq,hq']
    exact not_not.mp (hRoom q')
  · unfold cdxUltra25_directChildCarrierObs
    exact (((hOpen.union_right (disjoint_iUnion_right.mpr hStage |>.mono_left hOpenSub)).union_right
      (hLocal.mono_left hOpenSub)).union_right (hOwn.mono_left hOpenSub)).union_right
      ((disjoint_iUnion_right.mpr fun (l : {l : Qv.Q.S.κ // l ≠ x.1}) => hFor l.1 l.2).mono_left hOpenSub)
  · refine Disjoint.union_right (hFixed.mono_right ?_)
      ((disjoint_iUnion_right.mpr fun m => (hExact m).mono_right subset_union_right).mono_left hRange)
    intro y hy
    exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hy)))))))))

/-- The meridian seam on the original puncture is a subset of the
literal body, via its exact selected-index metadata. -/
theorem cdx25p1_meridianSeam_subset_body
    (D : CdxUltra25SelectedWideBodyData Sel)
    (i : Cdx25p1SelectedBodyPuncIdx D) :
    cdx25p1_meridianSeam D (cdx25p1_selectedPunc D i.1 i.2) ⊆
      (D.Body.branch i.1).bodyEnv := by
  let x := i.1
  let j := D.f x i.2
  let p := cdx25p1_selectedPunc D x i.2
  rintro _ ⟨q,rfl⟩
  rw [D.hEnv x,(D.B.branch x).hBody_eq]
  apply Or.inr
  refine mem_iUnion.mpr ⟨j,torusBasisBMap q,(cdxUltra25_basisB_model_far q).1,?_⟩
  exact (D.GN.glued p).hbasisB_eq (D.B.branch x).hρx0
    (((D.B.branch x).hρx_le j).trans (D.GN.hρcap_le_max p)) q

/-- All full framed annular exits can be chosen simultaneously for one
given D, with pairwise disjoint entire images and local finiteness.
Any existing ChildA PathSpec and cap on D are retained unchanged. -/
theorem cdx25p1_simultaneous_regular_meridian_exits
    (D : CdxUltra25SelectedWideBodyData Sel)
    (Z : Set M) (hZ : IsClosed Z)
    (hZbody : Disjoint Z (⋃ x, (D.Body.branch x).bodyEnv)) :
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
  obtain ⟨U,hU,hSeam,hLF,hPW⟩ := cdx25p1_exists_simultaneous_meridian_rooms D
  let f := cdx25p1_selectedPuncEquiv D
  have hRoom (i : Cdx25p1SelectedBodyPuncIdx D) :
      cdx25p1_meridianSeam D (cdx25p1_selectedPunc D i.1 i.2) ⊆ U (f i) ∩ Zᶜ := by
    intro z hz
    exact ⟨hSeam (f i) hz,fun hbad => Set.disjoint_left.mp hZbody hbad
      (mem_iUnion.mpr ⟨i.1,cdx25p1_meridianSeam_subset_body D i hz⟩)⟩
  choose d A hd hd' hIn hOut hSub hClear hExact hSize using
    fun i : Cdx25p1SelectedBodyPuncIdx D =>
      cdx25p1_regular_meridian_exit_in_room D i.1 i.2 (U (f i) ∩ Zᶜ)
        ((hU (f i)).inter hZ.isOpen_compl) (hRoom i)
  exact ⟨d,A,fun i => ⟨hd i,hd' i,hIn i,hOut i,hClear i,hExact i,hSize i,
      Set.disjoint_left.mpr fun _ hz => (hSub i hz).2⟩,
    (hLF.comp_injective f.injective).subset (fun i => (hSub i).trans inter_subset_left),
    fun i k hik => (hPW (fun hf => hik (f.injective hf))).mono
      ((hSub i).trans inter_subset_left) ((hSub k).trans inter_subset_left)⟩

#print axioms cdx25p1_selectedPuncEquiv
#print axioms cdx25p1_selectedPuncEquiv_apply
#print axioms cdx25p1_regular_meridian_exit_in_room
#print axioms cdx25p1_meridianSeam_subset_body
#print axioms cdx25p1_simultaneous_regular_meridian_exits
end Poincare4DModern.Core
