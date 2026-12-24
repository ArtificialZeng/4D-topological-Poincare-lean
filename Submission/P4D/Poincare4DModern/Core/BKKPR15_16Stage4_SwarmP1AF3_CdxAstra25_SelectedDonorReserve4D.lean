import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02_TwoHitFingerPushAndExteriorDonor_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Real punctured donors indexed by the actual selected cap crossings
of one separated Stage-1 handoff. Each donor uses a normal strip below
the parallel tori already present on its receiving label. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function SwarmV5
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

abbrev CdxAstra25DonorTori (Sel : Extra05EPunctureSelection G)
    (n : CdxAstraV3BOffsets (S2BPuncIdx Sel)) :=
  ∀ p : S2BPuncIdx Sel, SwarmV5.SwarmLiftedParallelTorus Qv
    (cdxAstra25_partnerBase Sel p) false (n.offset p) (n.width p)
    (n.offset_bd p) (n.width_pos p) (n.width_bd p)

def CdxAstra25DonorGeometry {Sel : Extra05EPunctureSelection G}
    (n : CdxAstraV3BOffsets (S2BPuncIdx Sel)) (torus : CdxAstra25DonorTori Sel n) : Prop :=
  let map := fun p => (torus p).torusMap ∘ torusNormalScale (1/2)
  let body := fun p => map p '' modelPuncturedTorus4D
  (∀ p, (body p).Nonempty) ∧
  (Pairwise (Disjoint on body)) ∧
  (LocallyFinite body) ∧
  (∀ p, body p ⊆ cdxUltra25B_angularReserveUnion Qv) ∧
  (∀ p k, Disjoint (body p) (S1.T k).stage.toThickened.thickening) ∧
  (∀ p k, Disjoint ((torus p).torusMap '' modelPuncturedTorus4D)
    (S1.T k).stage.toThickened.thickening) ∧
  (∀ p m, Disjoint ((torus p).torusMap '' swarmFullThickTorus4D)
    (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
  (∀ p m, Disjoint (body p) (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
  (∀ p k (j : PreparedCapIndex (Qv.Q.transverseSurface k)),
    Disjoint (body p) (preparedCapFraming (Qv.Q.transverseSurface k) j ''
      {q : StandardHandle | ‖(q.1:Euc2)‖ ≤ 1/2})) ∧
  (∀ p, Disjoint (body p) (v0AllCapBdy Qv)) ∧
  (∀ p, HasControlDiameter r (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill)) (body p)) ∧
  (∀ p, ∃ U : Set Euc4, IsOpen U ∧ modelPuncturedTorus4D ⊆ U ∧
    ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (map p) U ∧
    (∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (map p z) ∘ map p) z)) ∧
    InjOn (map p) modelPuncturedTorus4D) ∧
  (∀ p, (torus p).torusMap (torusChordMap 0) ≠ Qv.Q.q (cdxAstra25_partnerBase Sel p)) ∧
  (∀ p, let l := cdxAstra25_partnerBase Sel p
    ∃ u : ClosedD2, ‖u.1‖ < Qv.Q.bandStart l ∧
      (Qv.Q.S.whitney l).core u = (torus p).torusMap (torusChordMap 0) ∧
      (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u.1 - (S1.C l).u j‖) ∧
      (torus p).torusMap (torusChordMap 0) ∈ S1.B.swarmRetainedBase S1.ρ l ∧
      IsManifoldTransverseAt 4
        (fun q : Euc2 => (torus p).torusMap (torusChordMap (euc2ProdToEuc4 (q,0))))
        (discCoreMap4D (Qv.Q.S.whitney l)) 0 u.1)

abbrev CdxAstra25DonorPayload (Sel : Extra05EPunctureSelection G) :=
  CdxAstraV3BAllocation (CdxAstra25DonorTori Sel) (CdxAstra25DonorGeometry (Sel := Sel))

def CdxAstra25SelectedDonors (Sel : Extra05EPunctureSelection G) := CdxAstra25DonorPayload Sel

namespace CdxAstra25SelectedDonors
variable {Sel : Extra05EPunctureSelection G} (R : CdxAstra25SelectedDonors Sel)

abbrev data : CdxAstra25DonorPayload Sel := R
abbrev offset := R.data.num.offset
abbrev width := R.data.num.width
abbrev offset_bd := R.data.num.offset_bd
abbrev width_pos := R.data.num.width_pos
abbrev width_bd := R.data.num.width_bd
abbrev offset_pos := R.data.num.offset_pos
abbrev offset_le := R.data.num.offset_le
abbrev width_le := R.data.num.width_le
abbrev torus (p : S2BPuncIdx Sel) := R.data.torus p
abbrev map (p : S2BPuncIdx Sel) := (R.torus p).torusMap ∘ torusNormalScale (1/2)
abbrev body (p : S2BPuncIdx Sel) := R.map p '' modelPuncturedTorus4D

theorem map_eq (p : S2BPuncIdx Sel) : R.map p = (R.torus p).torusMap ∘ torusNormalScale (1/2) := rfl
theorem body_eq (p : S2BPuncIdx Sel) : R.body p = R.map p '' modelPuncturedTorus4D := rfl

theorem occupied : ∀ p, (R.body p).Nonempty :=
  R.data.properties.1

theorem pair_disj : Pairwise (Disjoint on R.body) :=
  R.data.properties.2.1

theorem locally_finite : LocallyFinite R.body :=
  R.data.properties.2.2.1

theorem reserve : ∀ p, R.body p ⊆ cdxUltra25B_angularReserveUnion Qv :=
  R.data.properties.2.2.2.1

theorem stage_clear : ∀ p k, Disjoint (R.body p) (S1.T k).stage.toThickened.thickening :=
  R.data.properties.2.2.2.2.1

theorem punctured_stage_clear : ∀ p k, Disjoint ((R.torus p).torusMap '' modelPuncturedTorus4D)
    (S1.T k).stage.toThickened.thickening :=
  R.data.properties.2.2.2.2.2.1

theorem full_dual_clear : ∀ p m, Disjoint ((R.torus p).torusMap '' swarmFullThickTorus4D)
    (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) :=
  R.data.properties.2.2.2.2.2.2.1

theorem dual_clear : ∀ p m, Disjoint (R.body p) (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) :=
  R.data.properties.2.2.2.2.2.2.2.1

theorem old_cap_clear : ∀ p k (j : PreparedCapIndex (Qv.Q.transverseSurface k)),
    Disjoint (R.body p) (preparedCapFraming (Qv.Q.transverseSurface k) j ''
      {q : StandardHandle | ‖(q.1:Euc2)‖ ≤ 1/2}) :=
  R.data.properties.2.2.2.2.2.2.2.2.1

theorem wall_clear : ∀ p, Disjoint (R.body p) (v0AllCapBdy Qv) :=
  R.data.properties.2.2.2.2.2.2.2.2.2.1

theorem small : ∀ p, HasControlDiameter r (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill)) (R.body p) :=
  R.data.properties.2.2.2.2.2.2.2.2.2.2.1

theorem regular : ∀ p, ∃ U : Set Euc4, IsOpen U ∧ modelPuncturedTorus4D ⊆ U ∧
    ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (R.map p) U ∧
    (∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (R.map p z) ∘ R.map p) z)) ∧
    InjOn (R.map p) modelPuncturedTorus4D :=
  R.data.properties.2.2.2.2.2.2.2.2.2.2.2.1

theorem pole_ne_private : ∀ p, (R.torus p).torusMap (torusChordMap 0) ≠ Qv.Q.q (cdxAstra25_partnerBase Sel p) :=
  R.data.properties.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem retained_pole : ∀ p, let l := cdxAstra25_partnerBase Sel p
    ∃ u : ClosedD2, ‖u.1‖ < Qv.Q.bandStart l ∧
      (Qv.Q.S.whitney l).core u = (R.torus p).torusMap (torusChordMap 0) ∧
      (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u.1 - (S1.C l).u j‖) ∧
      (R.torus p).torusMap (torusChordMap 0) ∈ S1.B.swarmRetainedBase S1.ρ l ∧
      IsManifoldTransverseAt 4
        (fun q : Euc2 => (R.torus p).torusMap (torusChordMap (euc2ProdToEuc4 (q,0))))
        (discCoreMap4D (Qv.Q.S.whitney l)) 0 u.1 :=
  R.data.properties.2.2.2.2.2.2.2.2.2.2.2.2.2

end CdxAstra25SelectedDonors

/-- Choose disjoint punctured, regular and controlled donors with retained poles
for every selected hit on the supplied angular-clear handoff and separator. -/
theorem cdxAstra25_selected_donor_reserve_below (Sel : Extra05EPunctureSelection G)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hc : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Qv) S1)
    (b : Qv.Q.S.κ → ℝ) (hb : ∀ l, 0 < b l) :
    ∃ R : CdxAstra25SelectedDonors Sel, ∀ p, R.offset p < b (cdxAstra25_partnerBase Sel p) := by
  classical
  choose x₀ cut zOf hcut _ _ _ _ hUnique _ hHit using
    SwarmV5.swarmS1_whitney_hits_parTorus_transverse Qv hLift
  obtain ⟨a,w,ha,hw,hw',T,hnum,hpw,hlf,hStage,hDual,hReg,hpole,_⟩ :=
    cdxUltra25B_adaptive_donor_copies_actual Sel hFull hc (fun l => min (b l/2) (cut l))
      (fun l => lt_min (half_pos (hb l)) (hcut l))
  have hoff (p : S2BPuncIdx Sel) : (T p).torusMap (torusChordMap 0) ≠
      Qv.Q.q (cdxAstra25_partnerBase Sel p) := by
    let l := cdxAstra25_partnerBase Sel p
    have ht := hHit l (a p) ⟨(hnum p).1,(hnum p).2.1.trans (min_le_right _ _)⟩
    have hpt := (ht.2.2.2 (w p) (hw p) (hw' p) (ha p)).1
    have heq : (T p).torusMap = (SwarmV5.swarmLiftParTorus Qv hLift l false (ha p) (hw p) (hw' p)).torusMap :=
      funext (T p).torusMap_eq
    intro he
    rw [heq] at he
    exact ht.2.1 (congrArg Prod.snd (hUnique l l _ (hpt.trans he)))
  let F (p : S2BPuncIdx Sel) := (T p).torusMap ∘ torusNormalScale (1/2)
  let D (p : S2BPuncIdx Sel) := F p '' modelPuncturedTorus4D
  have hsub (p : S2BPuncIdx Sel) : D p ⊆ (T p).torusMap '' swarmFullThickTorus4D := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,modelPuncturedTorus4D_subset_swarmFullThickTorus4D
      (torusNormalScale_mem_torus (by norm_num : (0:ℝ)<1/2) (by norm_num) hz),rfl⟩
  have hthin (p : S2BPuncIdx Sel) : D p ⊆ (T p).torusMap '' modelPuncturedTorus4D := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,torusNormalScale_mem_torus (by norm_num : (0:ℝ)<1/2) (by norm_num) hz,rfl⟩
  have hres (p : S2BPuncIdx Sel) : (T p).torusMap '' modelPuncturedTorus4D ⊆
      cdxUltra25B_angularReserveUnion Qv := by
    rintro _ ⟨z,hz,rfl⟩
    have hi := cdxUltra25B_parTorus_punctured_sub_angularReserveShell false
      (hnum p).1 (hnum p).2.2.1 (hw p) (hnum p).2.2.2 ⟨_,hz,rfl⟩
    rw [(T p).torusMap_eq]
    exact mem_iUnion.mpr ⟨_,_,hi,rfl⟩
  let n : CdxAstraV3BOffsets (S2BPuncIdx Sel) := ⟨a,w,fun p => (hnum p).1,
    fun p => (hnum p).2.2.1,hw,fun p => (hnum p).2.2.2,ha,hw'⟩
  have hdata : CdxAstra25DonorGeometry (Sel := Sel) n T := by
    refine ⟨fun p => ⟨_,_,extra05E_torusBasisAMap_baseAtt_mem,rfl⟩,
      fun p q hn => (hpw hn).mono (hsub p) (hsub q),hlf.subset hsub,
      fun p => (hthin p).trans (hres p),fun p k => (hStage p k).mono_left (hthin p),
      hStage,hDual,fun p m => (hDual p m).mono_left (hsub p),?_,
      fun p => (hReg p).1,fun p => (hReg p).2.1,fun p => (hReg p).2.2,hoff,hpole⟩
    intro p k j
    let l := cdxAstra25_partnerBase Sel p
    have hbody : Disjoint (preparedCapFraming (Qv.Q.transverseSurface k) j ''
        {q : StandardHandle | ‖(q.1:Euc2)‖ ≤ 1/2}) (Qv.Q.transverseSurface l).body.thickening := by
      by_cases he : k = l
      · subst k
        exact hFull.cap_inner_disj_own_body _ _
      · exact (Qv.cap_foreign_body_clear k _ he j).mono_left (image_subset_range _ _)
    exact ((hbody.union_right ((Qv.cap_puncture_clear k l j).mono_left
      (image_subset_range _ _))).symm).mono_left ((hsub p).trans (T p).subset_body_union_puncture)
  exact ⟨⟨n,T,hdata⟩,fun p =>
    ((hnum p).2.1.trans (min_le_left _ _)).trans_lt (half_lt_self (hb _))⟩

theorem cdxAstra25_selected_donor_reserve (Sel : Extra05EPunctureSelection G)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hc : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Qv) S1) :
    Nonempty (CdxAstra25SelectedDonors Sel) := by
  obtain ⟨R,_⟩ := cdxAstra25_selected_donor_reserve_below Sel hFull hc (fun _ => 1) (fun _ => zero_lt_one)
  exact ⟨R⟩

/-- Distinct selected A and B hits have distinct occupied physical donor images. -/
theorem cdxAstra25_donor_images_ne {Sel : Extra05EPunctureSelection G}
    (D : CdxAstra25SelectedDonors Sel) {p q : S2BPuncIdx Sel} (h : p ≠ q) :
    D.body p ≠ D.body q := by
  intro he
  obtain ⟨z,hz⟩ := D.occupied p
  exact disjoint_left.mp (D.pair_disj h) hz (he ▸ hz)

#print axioms cdxAstra25_selected_donor_reserve_below
#print axioms cdxAstra25_selected_donor_reserve
#print axioms cdxAstra25_donor_images_ne
end Poincare4DModern.Core
