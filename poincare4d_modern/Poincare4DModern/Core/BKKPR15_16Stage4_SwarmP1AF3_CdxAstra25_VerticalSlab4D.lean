import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_33_VerticalSlabObstruction4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_12_StageAwareJointChoice4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_WireChildA4D

/-! Exact scope of the R2B V2 direct-child route on selected wide bodies. -/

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
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
  {Sel : Extra05EPunctureSelection G}


/-- The selected punctures account for exactly the genus of each wide branch.
Consequently the universal vertical-slab exclusion is equivalent here to empty
puncture selection. The reverse direction uses the Voronoi charts and the
opposite transitions even when the branch index is inhabited. -/
theorem cdxAstra25_selectedV2_iff_no_punctures
    (D : CdxUltra25SelectedWideBodyData Sel) :
    Nonempty (R2BSub25ChildAShellSpecV2 D.Body) ↔ ∀ x, Sel.P x = ∅ := by
  classical
  constructor
  · rintro ⟨Spec⟩ x
    refine Finset.eq_empty_iff_forall_notMem.mpr fun u hu => ?_
    let k := (D.B.branch x).puncEquiv.symm ⟨u,hu⟩
    exact cdx25p1_childA_specV2_no_positive_genus D.Body Spec x ((D.f x).symm k)
  · intro h
    have hempty (x) (j : Fin (D.Body.branch x).genus) : False := by
      obtain ⟨u,hu⟩ := (D.B.branch x).puncEquiv (D.f x j)
      simp only [h x,Finset.notMem_empty] at hu
    have S : R2BSub25ChildAShellSpec D.Body := by
      refine {
        hBody_union_cl := cdxUltra25_selectedWideBody_union_closed D
        V_inj := D.V.V_inj
        hVinj_open := D.V.hVinj_open
        hMod_Vinj := D.V.hMod_Vinj
        hVinj_dom := D.V.hVinj_dom
        hVinj_inj := D.V.hVinj_inj
        tr_opp := cdxAstra25_oppositeTransition (G := G) D.V
        τ_star := ?_, φ_star := ?_, s_star := ?_, ε_s := ?_, ε_t0 := ?_, ε_t1 := ?_, sgn := ?_
        hp_params := ?_, hτ_pos := ?_, hτ_tight := ?_, hφ_tight := ?_, hs_tight := ?_
        hbA_shell := ?_, r_near := ?_, c_bound := ?_, c₀ := ?_, δ_t_max := ?_
        hr_near_bounds := ?_, hc_bounds := ?_, hNear_clear_inner := ?_, hEntry_and_corridor_clear_body := ?_
      } <;> intro x j <;> exact (hempty x j).elim
    refine ⟨{
      toV1 := S, r_cor_hi := ?_, hr_cor_hi := ?_, δ_τ := ?_, hδτ_gt := ?_, entryBundle := ?_,
      hParRoom := ?_, hCorridor_uniform := ?_, hVerticalSlab_clear_body := ?_
    }⟩ <;> intro x j <;> exact (hempty x j).elim

/-- The empty-puncture criterion is equivalent to collective injectivity for
the selected generic family, including mixed A–B hits. -/
theorem cdxAstra25_no_punctures_iff_generic_injective
    (Sel : Extra05EPunctureSelection G) :
    (∀ x, Sel.P x = ∅) ↔ Function.Injective (fun p :
      SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq × ClosedD2 =>
        (G.C p.1).disc.core p.2) := by
  constructor
  · intro h
    have hout x (u : ClosedD2) : u ∉ Sel.P x := h x ▸ Finset.notMem_empty u
    rintro ⟨x,u⟩ ⟨y,v⟩ he
    by_cases hxy : x = y
    · subst y
      have huv : u = v := by
        by_contra hne
        exact Sel.self_inj_off_P x u v (hout _ _) (hout _ _) hne he
      exact Prod.ext rfl huv
    · exact (Sel.pair_disj_off_P x y hxy u v (hout _ _) (hout _ _) he).elim
  · intro h x
    refine Finset.eq_empty_iff_forall_notMem.mpr fun u hu => ?_
    let p : Sel.P x := ⟨u,hu⟩
    exact Sel.partner_ne x p (h (a₁ := (x,u)) (a₂ := Sel.partner x p) (Sel.partner_hit x p))

/-- For each legal input the entire V2-and-meridian existential has exactly
the scope of the selected no-puncture route. -/
theorem cdxAstra25_r2b_meridians_iff_selected_no_punctures
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z) (hClear : V0Stage1ClearV3 ε Z S1) :
    (∃ (G : Cdx25p1CorridorGenericFamily sep) (Sel : Extra05EPunctureSelection G)
      (D : CdxUltra25SelectedWideBodyData Sel),
      Nonempty (R2BSub25ChildAShellSpecV2 D.Body) ∧
      ∀ x (j : Fin (D.B.branch x).g), CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j)) ↔
      CdxUltra25BSelectedNoPunctures sep := by
  constructor
  · rintro ⟨G,Sel,D,hV2,_⟩
    exact ⟨G,Sel,(cdxAstra25_selectedV2_iff_no_punctures D).mp hV2⟩
  · rintro ⟨G,Sel,hEmpty⟩
    have hn (p : S2BPuncIdx Sel) : False := by
      have h := p.2.2
      simp only [hEmpty p.1,Finset.notMem_empty] at h
    obtain ⟨D⟩ := cdxUltra25_exists_selectedWideBodyData_limitClear hFull hCr hClear.1 hClear.2.1
      Sel (fun p => (hn p).elim) (fun p => (hn p).elim)
    refine ⟨G,Sel,D,(cdxAstra25_selectedV2_iff_no_punctures D).mpr hEmpty,fun x j => ?_⟩
    exact (hn ⟨x,(D.B.branch x).puncEquiv j⟩).elim

/-- A generic family with no punctures on each selected Case-A input. -/
def CdxAstra25CaseAToNoPunctures : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
      (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearV3 ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        ∀ sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1,
        CdxUltra25BSelectedCaseA sep →
          CdxUltra25BSelectedNoPunctures sep

theorem cdxAstra25_r2b_provider_iff_no_punctures :
    CdxAstra25SelectedR2BMeridians ↔ CdxAstra25CaseAToNoPunctures := by
  constructor
  · intro h η M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear sep hCase
    by_cases hinj : Function.Injective (fun p : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq × ClosedD2 =>
        (s2bInitCap sep p.1).disc.core p.2)
    · exact cdxUltra25B_selectedNoPunctures_of_joint_inj hinj
    · exact (cdxAstra25_r2b_meridians_iff_selected_no_punctures hFull subset_union_right hClear).mp
        (h η Qv hLift hFull oc probe hε hεA S1 hClear sep hCase hinj)
  · intro h η M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear sep hCase _
    exact (cdxAstra25_r2b_meridians_iff_selected_no_punctures hFull subset_union_right hClear).mpr
      (h η Qv hLift hFull oc probe hε hεA S1 hClear sep hCase)

/-- Actual taper data for each longitude on the chosen body suffices for the
R2B assembler. Its clearance field concerns the taper image itself. -/
def CdxAstra25SelectedTaperMeridians : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
      (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearV3 ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        ∀ sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1,
        CdxUltra25BSelectedCaseA sep →
          ¬ Function.Injective (fun p : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq × ClosedD2 =>
            (s2bInitCap sep p.1).disc.core p.2) →
          ∃ (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
              (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
            (Sel : Extra05EPunctureSelection G) (D : CdxUltra25SelectedWideBodyData Sel)
            (S : R2BSub25ChildAShellSpec D.Body),
            (∀ x j t w, 0 < t → t < S.δ_t_max x j → 0 < w → w ≤ 1 / 8 →
              Nonempty (R2BChildAModelTaperData S x j t w)) ∧
            ∀ x (j : Fin (D.B.branch x).g), CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j)

theorem cdxAstra25_sub2V3_of_inner_candidate_taper_meridians
    (h24 : V0Sub2_4_Round1CapSeparation_V3)
    (hInner : CdxUltra25BInnerCandidateFactory)
    (hChildren : CdxAstra25SelectedTaperMeridians) :
    V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 := by
  apply cdxUltra25B_sub2V3_of_post_separation_choice h24
    (cdxUltra25B_postSeparation_caseA_of_inner_candidate hInner)
  intro η M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClear sep hCase
  by_cases hinj : Function.Injective (fun p : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq × ClosedD2 =>
      (s2bInitCap sep p.1).disc.core p.2)
  · exact cdxUltra25_round1_of_initial_joint_inj hFull probe hClear hinj
  · obtain ⟨G,Sel,D,S,hTaper,hB⟩ := hChildren η Qv hLift hFull outCaps probe hε hεA S1 hClear sep hCase hinj
    obtain ⟨A⟩ := r2b_08c_childA_piece2_uncond (fun _ => le_rfl) Qv hLift hFull outCaps probe
      hε hεA S1 hClear.1 sep G D.Body S hTaper
    exact cdxUltra25_round1_of_wide_coreEntry probe hClear.1 D.B (cdxAstra25_wideChildA_of_literal D A) hB

#print axioms CdxAstra25SelectedTaperMeridians
#print axioms cdxAstra25_sub2V3_of_inner_candidate_taper_meridians
#print axioms cdxAstra25_selectedV2_iff_no_punctures
#print axioms cdxAstra25_no_punctures_iff_generic_injective
#print axioms cdxAstra25_r2b_meridians_iff_selected_no_punctures
#print axioms CdxAstra25CaseAToNoPunctures
#print axioms cdxAstra25_r2b_provider_iff_no_punctures
end Poincare4DModern.Core
