import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_85_AdaptiveActualTransferFamily4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Two disjoint donor bands per actual selected puncture. The second band lies
below every first band at the same receiving label, including bands belonging
to other punctures. Each donor has its actual retained pole and receiving rim. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private partnerBase_finite from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D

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

structure CdxAstraV3BOffsets (I : Type) where
  offset : I → ℝ
  width : I → ℝ
  offset_pos : ∀ p, 0 < offset p
  offset_le : ∀ p, offset p ≤ 1/200
  width_pos : ∀ p, 0 < width p
  width_le : ∀ p, width p ≤ offset p/8
  offset_bd : ∀ p, |offset p| ≤ 1/16
  width_bd : ∀ p, width p ≤ 1/32

structure CdxAstraV3BAllocation {I : Type} (T : CdxAstraV3BOffsets I → Type)
    (good : (n : CdxAstraV3BOffsets I) → T n → Prop) where
  num : CdxAstraV3BOffsets I
  torus : T num
  properties : good num torus

abbrev CdxAstraV3BDonorFamily (Sel : Extra05EPunctureSelection G) :=
  CdxAstraV3BAllocation
    (fun n : CdxAstraV3BOffsets (S2BPuncIdx Sel) => ∀ p : S2BPuncIdx Sel,
      SwarmV5.SwarmLiftedParallelTorus Qv (cdxAstra25_partnerBase Sel p) false
        (n.offset p) (n.width p) (n.offset_bd p) (n.width_pos p) (n.width_bd p))
    (fun _ T =>
      Pairwise (Disjoint on fun p => (T p).torusMap '' swarmFullThickTorus4D) ∧
      LocallyFinite (fun p => (T p).torusMap '' swarmFullThickTorus4D) ∧
      (∀ p k, Disjoint ((T p).torusMap '' modelPuncturedTorus4D)
        (S1.T k).stage.toThickened.thickening) ∧
      (∀ p k, Disjoint ((T p).torusMap '' swarmFullThickTorus4D)
        (SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k))) ∧
      (∀ p, Disjoint (((T p).torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D)
        (v0AllCapBdy Qv)) ∧
      ∀ p, let l := cdxAstra25_partnerBase Sel p
        ∃ z : ClosedD2, ‖z.1‖ < Qv.Q.bandStart l ∧
          (Qv.Q.S.whitney l).core z = (T p).torusMap (torusChordMap 0) ∧
          (∀ j, (S1.δ l).1 j < ‖z.1 - (S1.C l).u j‖) ∧
          (T p).torusMap (torusChordMap 0) ∈ S1.B.swarmRetainedBase S1.ρ l ∧
          IsManifoldTransverseAt 4
            (fun q : Euc2 => (T p).torusMap (torusChordMap (euc2ProdToEuc4 (q,0))))
            (discCoreMap4D (Qv.Q.S.whitney l)) 0 z.1)

private theorem donorFamily_below (Sel : Extra05EPunctureSelection G)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Qv) S1)
    (cut : Qv.Q.S.κ → ℝ) (hcut : ∀ k, 0 < cut k) :
    ∃ D : CdxAstraV3BDonorFamily Sel, ∀ p, D.num.offset p ≤ cut (cdxAstra25_partnerBase Sel p) := by
  obtain ⟨a,w,ha,hw,hw',T,hn,hpair,hlf,hs,hd,hr,hz,_⟩ :=
    cdxUltra25B_adaptive_donor_copies_actual Sel hFull hClear cut hcut
  exact ⟨⟨⟨a,w,fun p => (hn p).1,fun p => (hn p).2.2.1,hw,fun p => (hn p).2.2.2,
    ha,hw'⟩,T,hpair,hlf,hs,hd,fun p => (hr p).1,hz⟩,fun p => (hn p).2.1⟩

/-- Two mutually disjoint full donor families on one cap and puncture selection,
both subject to the same arbitrary positive per-label cutoff. -/
theorem cdxAstraV3B_two_donor_families (Sel : Extra05EPunctureSelection G)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Qv) S1)
    (cut : Qv.Q.S.κ → ℝ) (hcut : ∀ k, 0 < cut k) :
    ∃ D E : CdxAstraV3BDonorFamily Sel,
      (∀ p, D.num.offset p ≤ cut (cdxAstra25_partnerBase Sel p)) ∧
      (∀ q, E.num.offset q ≤ cut (cdxAstra25_partnerBase Sel q)) ∧
      ∀ p q, Disjoint ((D.torus p).torusMap '' swarmFullThickTorus4D)
        ((E.torus q).torusMap '' swarmFullThickTorus4D) := by
  classical
  obtain ⟨D,hD⟩ := donorFamily_below Sel hFull hClear cut hcut
  let lab := cdxAstra25_partnerBase Sel
  let fiber (l : Qv.Q.S.κ) := (partnerBase_finite Sel l).toFinset
  let lower (l : Qv.Q.S.κ) := if h : (fiber l).Nonempty then
    min (cut l) ((fiber l).inf' h D.num.offset / 4) else cut l
  have hl (l) : 0 < lower l := by
    dsimp only [lower]
    split_ifs with h
    · exact lt_min (hcut _) (div_pos ((Finset.lt_inf'_iff h).mpr (fun p _ => D.num.offset_pos p)) (by norm_num))
    · exact hcut _
  have hle (l) : lower l ≤ cut l := by
    dsimp only [lower]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  obtain ⟨E,hE⟩ := donorFamily_below Sel hFull hClear lower hl
  refine ⟨D,E,hD,fun q => (hE q).trans (hle _),?_⟩
  intro p q
  have hcanon (R : CdxAstraV3BDonorFamily Sel) (u : S2BPuncIdx Sel) :
      (R.torus u).torusMap = (SwarmV5.swarmLiftParTorus Qv hLift (lab u) false
      (R.num.offset_bd u) (R.num.width_pos u) (R.num.width_bd u)).torusMap := funext (R.torus u).torusMap_eq
  rw [hcanon D p, hcanon E q]
  by_cases he : lab p = lab q
  · have hp : p ∈ fiber (lab p) := (partnerBase_finite Sel _).mem_toFinset.mpr rfl
    have hne : (fiber (lab p)).Nonempty := ⟨p,hp⟩
    have hf : lower (lab p) ≤ D.num.offset p/4 := by
      dsimp only [lower]
      rw [dite_eq_left hne]
      exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (Finset.inf'_le D.num.offset hp) (by norm_num))
    have he' : E.num.offset q ≤ lower (lab p) := by rw [he]; exact hE q
    rw [he]
    exact (SwarmV5.swarmLiftParTorus_disjoint_same_label Qv hLift (lab q) false false
      (E.num.offset_pos q) (E.num.offset_le q) (E.num.width_pos q) (E.num.width_le q)
      (D.num.offset_pos p) (D.num.offset_le p) (D.num.width_pos p) (D.num.width_le p)
      (by linarith [E.num.width_le q, D.num.width_le p, D.num.offset_pos p])).symm
  · exact SwarmV5.swarmLiftParTorus_disjoint_diff_label Qv hLift he false false
      (D.num.offset_bd p) (D.num.width_pos p) (D.num.width_bd p)
      (E.num.offset_bd q) (E.num.width_pos q) (E.num.width_bd q)

/-- The same assigned donor gives a regular receiving collar whose wall and
Stage-1 clearance hold on the whole closed annulus, including both rims. -/
theorem cdxAstraV3B_donor_receiving_annulus {Sel : Extra05EPunctureSelection G}
    (R : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel) :
    let T := R.torus p
    let F := T.torusMap ∘ torusNormalScale (1/2)
    let D := F '' modelPuncturedTorus4D
    let H := F ∘ torusChordMap
    D ⊆ cdxUltra25B_angularReserveUnion Qv ∧
      ∃ (c : ℝ) (A : Cdx25B2RegularAnnulus M),
      0 < c ∧ c < 1/4 ∧
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) =
        H (euc2ProdToEuc4 (c • q.1.1.1,q.1.2.1))) ∧
      (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        H (euc2ProdToEuc4 ((1/4:ℝ) • q.1.1.1,q.1.2.1))) ∧
      A.F '' cdx25B_annulus ∩ D = H '' cdxUltra25_literalDonorRimDom ∧
      Disjoint (A.F '' cdx25B_openAnnulus) D ∧
      (∀ k, Disjoint (D ∪ A.F '' cdx25B_annulus) (S1.T k).stage.toThickened.thickening) ∧
      Disjoint (D ∪ A.F '' cdx25B_annulus) (v0AllCapBdy Qv) ∧
      HasControlDiameter r (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill))
        (D ∪ A.F '' cdx25B_annulus) ∧
      D ∪ A.F '' cdx25B_annulus ⊆ T.torusMap '' swarmFullThickTorus4D := by
  intro T F D H
  have hs : D ⊆ T.torusMap '' modelPuncturedTorus4D := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,torusNormalScale_mem_torus (by norm_num : (0:ℝ) < 1/2) (by norm_num) hz,rfl⟩
  constructor
  · apply hs.trans
    rintro _ ⟨z,hz,rfl⟩
    rw [T.torusMap_eq]
    exact mem_iUnion.mpr ⟨_,_,cdxUltra25B_parTorus_punctured_sub_angularReserveShell false
      (R.num.offset_pos p) (R.num.offset_le p) (R.num.width_pos p) (R.num.width_le p) ⟨_,hz,rfl⟩,rfl⟩
  · exact cdxUltra25_actual_donor_regular_annulus T
      (fun k => (R.properties.2.2.1 p k).mono_left hs) (R.properties.2.2.2.2.1 p)

#print axioms cdxAstraV3B_donor_receiving_annulus
#print axioms cdxAstraV3B_two_donor_families

end Poincare4DModern.Core
