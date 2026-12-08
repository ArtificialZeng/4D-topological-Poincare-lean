import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_SelectedSelfPuncture4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ActualInput4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ProtectedExitDescent4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_21_InitialNoHitClosure4D

/-! On a jointly embedded initial family select one A branch for kink insertion.
The selected wide body has genus zero on every other branch. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η)) K ι}
  {Q : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η) P}
  {L : SwarmCliffordModelLiftEq_v5 Q} {oc : Sub24OutwardCaps Q L}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Q L}
  {sep : Extra05Round1SeparatedCapsV2 η Q L oc S1}

local notation "I" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq

/-- Two incoming and two outgoing framed annuli at one selected meridian.
Both pairs retain their full attaching maps and the outgoing pair has a
common control bound. -/
def CdxAstra25SelectedMeridianEnds
    {G : Cdx25p1CorridorGenericFamily sep} {Sel : Extra05EPunctureSelection G}
    (D : CdxUltra25SelectedWideBodyData Sel) (CA : Extra05ESub25ChildAData D.Body)
    (i : Cdx25p1SelectedBodyPuncIdx D) (τ_m : ℝ) : Prop :=
    let p := cdx25p1_selectedPunc D i.1 i.2
    let t := cdx25p1_selectedPartnerTorus D i
    let z := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
    let a := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z.1
    ∃ (Sph : S31CSub25PuncturedDualSphereV2 Q L S1 sep (⋃ y, (D.B.branch y).bodyEnv) t.1)
      (A J T E : Cdx25B2RegularAnnulus M) (r₁ ν d σ c : ℝ),
      let Z := cdx25p1_actualChildAFullUnion D CA ∪ A.F '' cdx25B_annulus ∪ J.F '' cdx25B_annulus
      let X := stage3WhitneyObstacle P Q.Q.S.F' ∪ ⋃ m, SwarmV5.swarmRound2ExactDualCore Q m (sep.M_B1 m)
      let O := cdxUltra25_directChildCarrierObs D.B i.1
      1 < r₁ ∧ 0 < ν ∧ 0 < d ∧ d ≤ 1/16 ∧ 0 < σ ∧ σ ≤ 1 ∧ 0 < c ∧ c < 1 ∧
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = Sph.b_punc.map q) ∧
      (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        J.F (handleToEuc4 q.1)) ∧
      (∀ q : attachingRegion, J.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        (S1.B.base t.1).F (S1.ρ t.1) (euc2ProdToEuc4 (a+ν • q.1.2.1,r₁ • q.1.1.1))) ∧
      (∀ q : attachingRegion, T.F (handleToEuc4 q.1) =
        E.F (euc2ProdToEuc4 (c • q.1.1.1,q.1.2.1))) ∧
      (∀ q : attachingRegion, T.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        E.F (handleToEuc4 q.1)) ∧
      (∀ q : attachingRegion, E.F (handleToEuc4 q.1) =
        cdxUltra25_widePlanTEnd D.W.old p (D.GN.glued p).sgnV1
          (torusThickMap (rotAngle2D ((1/8:ℝ)*(σ • (q.1.2 : Euc 2)) 0) torusAntiE0)
            q.1.1.1 ((1+d) • rotAngle2D ((1/8:ℝ)*(σ • (q.1.2 : Euc 2)) 1) torusAntiE0))) ∧
      (∀ q : attachingRegion, E.F (handleToEuc4 q.1) ∈ cdxUltra25_selectedDescentReserve D.W p τ_m) ∧
      (∀ q : attachingRegion, E.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        ((D.Body.branch i.1).bB i.2).map q) ∧
      Disjoint (T.F '' cdx25B_openAnnulus) (E.F '' cdx25B_annulus) ∧
      Disjoint (T.F '' cdx25B_annulus) (O ∪ X ∪ range Sph.D_sph.disc.framing ∪ Z) ∧
      Disjoint (E.F '' cdx25B_annulus) (X ∪ range Sph.D_sph.disc.framing ∪ Z) ∧
      Disjoint (E.F '' cdx25B_openAnnulus) O ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η)
        (T.F '' cdx25B_annulus ∪ E.F '' cdx25B_annulus)

/-- Joint data on one wide body with one active A branch, including the full
ChildA specification and the two framed ends for every meridian. -/
structure CdxAstra25SingleActiveHandle (sep : Extra05Round1SeparatedCapsV2 η Q L oc S1)
    {k : Q.Q.S.κ} {j : Fin (S1.C k).g} (hp : S1.isParTorus k j) where
  G : Cdx25p1CorridorGenericFamily sep
  S : Extra05EPunctureSelection G
  p : S2BPuncIdx S
  D : CdxUltra25SelectedWideBodyData S
  CA : Extra05ESub25ChildAData D.Body
  n : Fin (D.Body.branch p.1).genus
  realizes : cdx25p1_selectedPunc D p.1 n = p
  obstacle : (s2bZcore sep p.1).Nonempty
  specified : ∀ q : S2BPuncIdx S, q.1 = cdxAstra25_parallel_A_branch sep hp ∧ (S.partner q.1 q.2).1 = q.1
  caseA : ∀ q : S2BPuncIdx S, (S.partner q.1 q.2).1.2.1.isRight = false
  positive : ∀ x, 0 < (D.B.branch x).g ↔ x = p.1
  targets : ∀ x (i : Fin (D.Body.branch x).genus), (D.Body.branch x).target i = p.1
  otherCaps : ∀ x, x ≠ p.1 → G.C x = s2bInitCap sep x
  childASpec : R2BSub25ChildAShellSpecV3 D.Body
  childA : ∀ x (i : Fin (D.B.branch x).g), CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bA i)
  childAClosed : IsClosed (cdx25p1_actualChildAFullUnion D CA)
  meridianClear : ∀ i : Cdx25p1SelectedBodyPuncIdx D,
    Disjoint (cdx25p1_meridianSeam D (cdx25p1_selectedPunc D i.1 i.2)) (cdx25p1_actualChildAFullUnion D CA)
  ends : ∀ (i : Cdx25p1SelectedBodyPuncIdx D) (τ : ℝ), 0 < τ → CdxAstra25SelectedMeridianEnds D CA i τ

/-- From a jointly embedded initial family, the literal A kink gives the
only active branch of the same-Body selected positive instance. -/
theorem cdxAstra25_single_active_handle_of_embedded
    (hF : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η) P Q L)
    (hJoint : Injective (fun p : I × ClosedD2 => (s2bInitCap sep p.1).disc.core p.2))
    {k : Q.Q.S.κ} {j : Fin (S1.C k).g} (hp : S1.isParTorus k j)
    (probe : Sub24ForeignBaseProbe Q L) {ε : SwarmV5.SwarmV4CapLabel Q → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1/4)
    (hεA : ∀ l, ε ⟨l,extra05_capAIdx Q l⟩ ≤ oc.toF3S2.deltaInjA l / 2)
    (clear : V0Stage1ClearV3_ClosedLoc ε
      (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Q) S1) :
    Nonempty (CdxAstra25SingleActiveHandle sep hp) := by
  let a := cdxAstra25_parallel_A_branch sep hp
  obtain ⟨G,old⟩ := cdxUltra25_initial_generic_of_joint_inj (sep := sep) hJoint
  have clean : Injective (fun p : I × ClosedD2 => (G.C p.1).disc.core p.2) := by rw [old]; exact hJoint
  have hZ : IsClosed (s2bZopen Q S1) :=
    (((s2b_stage1_thickening_lf S1).isClosed_iUnion fun l =>
      (S1.T l).stage.toThickened.isCompact_thickening.isClosed).union
      (v0Stage4Obs_isClosed Q L)).union (extra05E_crescentUnion_isClosed Q L hF)
  have hW : IsClosed (s2bZcore sep a) :=
    (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 a.1).union (s2b_isClosed_iUnion_MA1_exactDualCore sep)
  obtain ⟨H,S,⟨u,hu⟩,active,off⟩ := cdxAstra25_insert_positive_generic G a hZ hW clean
  let p : S2BPuncIdx S := ⟨a,u,hu⟩
  have hA (q : S2BPuncIdx S) : (S.partner q.1 q.2).1.2.1.isRight = false := by
    rw [(active q.1 q.2).2]; rfl
  obtain ⟨D,⟨spec⟩,⟨CA⟩⟩ := childALead_03_exists_selectedWide_caseA_body_and_childA
    Q L hF oc probe hε hεA S1 clear sep H S hA
  obtain ⟨n,hn⟩ := cdx25p1_selectedWide_realizes_puncture D p
  obtain ⟨closedCA,avoids⟩ := cdx25p1_actualChildAFull_closed_clear_meridianSeams D CA
  refine ⟨⟨H,S,p,D,CA,n,hn,gpt32_actual_core_obstacle_nonempty sep p.1,?_,hA,?_,?_,?_,spec,
    cdx25p1_selected_childA_coreEntry D CA,closedCA,avoids,
    fun i τ hτ => cdxAstra25_same_body_descent_predecessor D CA hF probe clear.1 i hτ⟩⟩
  · intro q
    exact ⟨(active q.1 q.2).1,(active q.1 q.2).2.trans (active q.1 q.2).1.symm⟩
  · intro x
    constructor
    · intro hg
      exact (active x ((D.B.branch x).puncEquiv ⟨0,hg⟩)).1
    · rintro rfl
      exact Nat.zero_lt_of_lt (D.f p.1 n).2
  · intro x i
    exact (D.hSelected x i).2.2.1.trans (active x ((D.B.branch x).puncEquiv (D.f x i))).2
  · intro x hx
    exact (off x hx).trans (congrFun old x)

#print axioms cdxAstra25_single_active_handle_of_embedded
end Poincare4DModern.Core
