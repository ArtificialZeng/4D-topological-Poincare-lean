import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_02B_ArbitraryWidthAssignedDonorCollars4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRSplice_01B_TubedDonorHandleSplice4D

/-! Absorb the receiving collar at an assigned donor into its punctured torus.
The exposed face retains the full incoming normal disk at the requested width. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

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

/-- At each assigned pole, replace the half-normal donor by a regular punctured
torus starting on the inner face of its receiving collar. The two basis maps
agree with the original half-normal donor on their full attaching regions.
The smoothing near the outer rim may be confined to any open neighborhood of it. -/
theorem cdxAstraV3B_absorbed_assigned_receiving_collar
    (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel) :
    let T := D.torus p
    let F := T.torusMap ∘ torusNormalScale (1/2)
    let H := F ∘ torusChordMap
    let full := T.torusMap '' swarmFullThickTorus4D
    ∃ c : ℝ, 0 < c ∧ c < 1/4 ∧
      ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ bq : Bool,
      ∀ V : Set M, IsOpen V →
      (∀ q : attachingRegion, H (euc2ProdToEuc4 ((1/4:ℝ) • q.1.1.1,q.1.2.1)) ∈ V) →
      ∃ (L : Euc4 → M) (U : Set Euc4), IsOpen U ∧ modelPuncturedTorus4D ⊆ U ∧
        ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ L U ∧
        (∀ z ∈ U, Bijective (fderiv ℝ (chartAt Euc4 (L z) ∘ L) z)) ∧
        InjOn L modelPuncturedTorus4D ∧
        (∀ q : attachingRegion, L (torusThickMap
          (SwarmV5.swarmNeckSeamParam bq ⟨q.1.1.1,q.2⟩).1.1.1
          (SwarmV5.swarmNeckSeamParam bq ⟨q.1.1.1,q.2⟩).1.2.1 q.1.2.1) =
          H (euc2ProdToEuc4 (c • tgReflX2D bq q.1.1.1, d • q.1.2.1))) ∧
        (∀ q : attachingRegion, L (torusBasisAMap q) = F (torusBasisAMap q)) ∧
        (∀ q : attachingRegion, L (torusBasisBMap q) = F (torusBasisBMap q)) ∧
        L '' modelPuncturedTorus4D ⊆ full ∪ V ∧
        (∀ k, Disjoint (L '' modelPuncturedTorus4D) (S1.T k).stage.toThickened.thickening) ∧
        Disjoint (L '' modelPuncturedTorus4D) (v0AllCapBdy Qv) ∧
        Disjoint (L '' modelPuncturedTorus4D) (v6StepDKbB Qv) ∧
        HasControlDiameter r (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill))
          (L '' modelPuncturedTorus4D) := by
  classical
  intro T F H full
  obtain ⟨c,hc,hc',hCollar⟩ := cdxSolUltra_assignedDonor_variableWidth_receivingCollar D p
  refine ⟨c,hc,hc',?_⟩
  intro d hd hd' bq V hV hVrim
  obtain ⟨A,hi,ho,hDisj,hStage,hBdy,_,_,hFull⟩ := hCollar d hd hd' bq true
  have hid (v : Euc 2) : tgReflX2D true v = v := by ext i; fin_cases i <;> simp [tgReflX2D]
  simp only [hid] at hi ho
  let B := F '' modelPuncturedTorus4D
  let J := B ∪ A.F '' cdx25B_annulus
  let O := (⋃ k, (S1.T k).stage.toThickened.thickening) ∪ v0AllCapBdy Qv
  have hO : IsClosed O := ((s2b_stage1_thickening_lf S1).isClosed_iUnion
    (fun k => (S1.T k).stage.toThickened.isCompact_thickening.isClosed)).union (v0AllCapBdy_isClosed Qv)
  have hGood : Disjoint J O := (disjoint_iUnion_right.mpr hStage).union_right hBdy
  have hCompact : IsCompact full := SwarmGeom2BTransversePunctureRoute.isCompact_swarmFullThickTorus4D.image_of_continuousOn
    (T.htor_cd.continuousOn.mono T.htor_dom_full)
  obtain ⟨N,hN,hFullN,hSmall⟩ := s2b_exists_open_nhd_controlDiam P.continuous_r hCompact T.small
  let W := (V ∩ N) \ O
  have hW : IsOpen W := (hV.inter hN).sdiff hO
  have hRim (q : attachingRegion) :
      H (euc2ProdToEuc4 ((1/4:ℝ) • q.1.1.1,q.1.2.1)) ∈ W := by
    have hnorm : ‖(1/4:ℝ) • q.1.1.1‖ = 1/4 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hm : torusChordMap (euc2ProdToEuc4 ((1/4:ℝ) • q.1.1.1,q.1.2.1)) ∈ modelPuncturedTorus4D := by
      apply torusChordMap_mem_modelPuncturedTorus4D
      · simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using hnorm.ge
      · simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using hnorm.le.trans (by norm_num : (1/4:ℝ) ≤ 1)
      · simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp q.1.2.2
    have hj : H (euc2ProdToEuc4 ((1/4:ℝ) • q.1.1.1,q.1.2.1)) ∈ J := Or.inl ⟨_,hm,rfl⟩
    exact ⟨⟨hVrim q,hFullN (hFull hj)⟩,disjoint_left.mp hGood hj⟩
  obtain ⟨L,U,hU,hDom,hcd,hbij,hinj,hseam,_,hA,hB,hcarrier,_⟩ :=
    swRSplice_glue_annulus_onto_thinDonor_torusMap T (by norm_num : (0:ℝ) < 1/2)
      (by norm_num) bq A ho hDisj hW hRim
  have hJW : L '' modelPuncturedTorus4D ⊆ J ∪ W := by
    intro z hz
    rcases hcarrier hz with (h | h) | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
  have hAvoid : Disjoint (L '' modelPuncturedTorus4D) O := disjoint_left.mpr fun _ hz =>
    (hJW hz).elim (fun hj => disjoint_left.mp hGood hj) (fun hw => hw.2)
  refine ⟨L,U,hU,hDom,hcd,hbij,hinj,fun q => (hseam q).symm.trans (hi q),hA,hB,
    (fun _ hz => (hJW hz).elim (fun hj => Or.inl (hFull hj)) (fun hw => Or.inr hw.1.1)),
    fun k => hAvoid.mono_right (fun _ h => Or.inl (mem_iUnion.mpr ⟨k,h⟩)),
    hAvoid.mono_right subset_union_right,
    hAvoid.mono_right (swCaseAAlt_v6StepDKbB_subset_v0AllCapBdy.trans subset_union_right),
    hSmall.mono (fun _ hz => (hJW hz).elim (fun hj => hFullN (hFull hj)) (fun hw => hw.1.2))⟩

#print axioms cdxAstraV3B_absorbed_assigned_receiving_collar
end Poincare4DModern.Core
