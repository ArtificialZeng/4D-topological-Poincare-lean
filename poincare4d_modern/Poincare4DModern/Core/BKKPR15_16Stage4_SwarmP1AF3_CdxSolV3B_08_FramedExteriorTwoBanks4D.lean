import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_07_FullFramedHalfwayExterior4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02G_CountableExteriorTubeFamily4D

/-!
# Simultaneous full-framed exterior tubes on both actual donor banks

The countable ordered selection preserves the full rim coordinate
formulas, not just the circles. The annuli are disjoint from all Stage-1
bodies, all chosen thinned donors and all the fixed donor obstacles.
The donor-pole meridian is still an exterior base-chart rim, not the
receiving collar of the donor itself.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private partnerBase_finite from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D
open private donorTubeObstacle_closed from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02C_AssignedExteriorDonorTubes4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- The two exact full-width rim formulas of the exterior shell tube.
The center ray and donor pole are part of the identity. -/
def CdxSolV3BFullExteriorRims
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (θ : BoundaryS1) (z : Euc2) (A : Cdx25B2RegularAnnulus M) : Prop :=
  let F := (S1.B.base k).F (S1.ρ k)
  ∃ (b : Bool) (Ψ : SmoothEucDiffeo 2) (y d R e t : ℝ),
    1/4-1/1024 < t ∧ t < 1/4 ∧
    sub24Prot_collarQInv b ((S1.C k).u j) ((S1.δ k).1 j)
      (Ψ.toEquiv (WithLp.toLp 2 ![-(1/4 : ℝ),y])) = t • θ.1 ∧
    0 < d ∧ 0 < e ∧ 1 < R-e ∧ R+e < 9/8 ∧
    Ψ.toEquiv (WithLp.toLp 2 ![(1/4 : ℝ),y]) = z ∧
    (∀ q : attachingRegion,
      let u := Ψ.toEquiv (WithLp.toLp 2 ![-(1/4 : ℝ), y+d*q.1.2.1 0])
      let v := (R+e*q.1.2.1 1) • q.1.1.1
      let q' := sub24Prot_collarQInv b ((S1.C k).u j) ((S1.δ k).1 j) u
      1/4-1/1024 < ‖q'‖ ∧ ‖q'‖ < 1/4+1/1024 ∧
      A.F (handleToEuc4 q.1) = F (euc2ProdToEuc4 (u,v)) ∧
      A.F (handleToEuc4 q.1) =
        (S1.t k).torusMap j (torusChordMap (euc2ProdToEuc4 (q',v)))) ∧
    (∀ q : attachingRegion,
      A.F (euc2ProdToEuc4 ((3/2 : ℝ) • q.1.1.1,q.1.2.1)) =
        F (euc2ProdToEuc4
          (Ψ.toEquiv (WithLp.toLp 2 ![(1/4 : ℝ),y+d*q.1.2.1 0]),
            (R+e*q.1.2.1 1) • q.1.1.1)))

/-- Choose all exterior tubes together, maintaining the full framed
endpoint identities throughout the countable recursion. -/
theorem cdxSolV3B_disjoint_fullFramed_exterior_tubes
    (H : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    {J : Type} [Countable J] (k : J → Qv.Q.S.κ) (j : ∀ i, Fin (S1.C (k i)).g)
    (hp : ∀ i, S1.isParTorus (k i) (j i)) (θ : J → BoundaryS1) (z : J → Euc2)
    (hz : ∀ i, ‖z i‖ < 1/2)
    (hzc : ∀ i j, (S1.δ (k i)).1 j < ‖z i - (S1.C (k i)).u j‖)
    (Z : J → Set M) (hZ : ∀ i, IsClosed (Z i))
    (hClear : ∀ i, Disjoint (S1.B.swarmRetainedBase S1.ρ (k i)) (Z i)) :
    ∃ A : J → Cdx25B2RegularAnnulus M,
      Pairwise (Disjoint on fun i => (A i).F '' cdx25B_annulus) ∧
      ((∀ l, {i : J | k i = l}.Finite) → LocallyFinite (fun i => (A i).F '' cdx25B_annulus)) ∧
      ∀ i, CdxSolV3BFullExteriorRims S1 (k i) (j i) (θ i) (z i) (A i) ∧
        Disjoint ((A i).F '' cdx25B_annulus) (Z i ∪ ⋃ l, (S1.T l).stage.toThickened.thickening) ∧
        (A i).F '' cdx25B_annulus ⊆ interior (S1.B.N (k i)) ∧
        HasControlDiameter r (stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill))
          ((A i).F '' cdx25B_annulus) := by
  classical
  let B := ⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening
  let carrier (A : Cdx25B2RegularAnnulus M) := A.F '' cdx25B_annulus
  let Good (i : J) (A : Cdx25B2RegularAnnulus M) : Prop :=
    CdxSolV3BFullExteriorRims S1 (k i) (j i) (θ i) (z i) A ∧
    Disjoint (carrier A) (Z i ∪ B) ∧ carrier A ⊆ interior (S1.B.N (k i)) ∧
    HasControlDiameter r (stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill)) (carrier A)
  let T i := {A : Cdx25B2RegularAnnulus M // Good i A}
  have inside (i : J) : S1.B.swarmRetainedBase S1.ρ (k i) ⊆ B := by
    intro p h
    apply mem_iUnion.mpr
    refine ⟨k i,?_⟩
    rw [S1.stage1_thickening_eq]
    exact Or.inl h
  have fresh (i : J) (F : Set M) (hF : IsClosed F) (hFB : Disjoint B F) :
      ∃ a : T i, Disjoint (carrier a.1) F := by
    have hN : Disjoint (S1.B.swarmRetainedBase S1.ρ (k i)) (interior (S1.B.N (k i)))ᶜ :=
      disjoint_left.mpr fun _ hm hn => hn (S1.B.base_sub (k i) (S1.ρ (k i)) hm)
    obtain ⟨b,Ψ,y,d,R,e,t,A,ht,ht',hCtr,hd,he,hlo,hhi,hEnd,hI,hO,hD⟩ :=
      cdxSolV3B_halfway_neck_full_rims H (k i) (j i) (hp i) (θ i) (z i) (hz i) (hzc i)
        (((hZ i).union hF).union isOpen_interior.isClosed_compl)
        (((hClear i).union_right (hFB.mono_left (inside i))).union_right hN)
    have hOld : Disjoint (carrier A) ((Z i ∪ F) ∪ B) :=
      hD.mono_right (union_subset_union_left _ subset_union_left)
    have hSub : carrier A ⊆ interior (S1.B.N (k i)) := by
      intro x hx
      by_contra hn
      exact disjoint_left.mp hD hx (Or.inl (Or.inr hn))
    exact ⟨⟨A,⟨b,Ψ,y,d,R,e,t,ht,ht',hCtr,hd,he,hlo,hhi,hEnd,hI,hO⟩,
      hOld.mono_right (union_subset_union_left _ subset_union_left),hSub,
      (S1.B.N_small (k i)).mono (hSub.trans interior_subset)⟩,
      hOld.mono_right (subset_union_right.trans subset_union_left)⟩
  have free (i : J) (u : T i) : Disjoint B (carrier u.1) :=
    (u.2.2.1.mono_right subset_union_right).symm
  obtain ⟨enc,hinj⟩ := Countable.exists_injective_nat J
  have step (i : J) (past : ∀ l : J, enc l < enc i → T l) :
      ∃ a : T i, ∀ l (h : enc l < enc i), Disjoint (carrier a.1) (carrier (past l h).1) := by
    let L := {l : J // enc l < enc i}
    let _ : Finite L := Finite.of_injective (fun l : L => (⟨enc l.1,l.2⟩ : Fin (enc i)))
      (fun _ _ h => Subtype.ext (hinj (congrArg Fin.val h)))
    let F (l : L) := carrier (past l.1 l.2).1
    have hF (l : L) : IsClosed (F l) := (cdx25B_annulus_compact.image_of_continuousOn
      ((past l.1 l.2).1.hcd.continuousOn.mono (past l.1 l.2).1.hSub)).isClosed
    obtain ⟨a,h⟩ := fresh i (⋃ l, F l) (isClosed_iUnion_of_finite hF)
      (disjoint_iUnion_right.mpr (fun l => free l.1 (past l.1 l.2)))
    exact ⟨a,fun l hl => h.mono_right (subset_iUnion F ⟨l,hl⟩)⟩
  obtain ⟨f,hf,_⟩ := stage3_exists_ordered_compatible_family (A := T) enc
    (fun _ _ a b => Disjoint (carrier a.1) (carrier b.1)) (fun _ _ _ _ _ _ => True)
    (fun i => (fresh i ∅ isClosed_empty (Set.disjoint_empty B)).nonempty)
    (fun i prev _ => by obtain ⟨a,h⟩ := step i prev; exact ⟨a,h,fun _ _ _ _ _ => trivial⟩)
  refine ⟨fun i => (f i).1,?_,?_,fun i => (f i).2⟩
  · intro i l hil
    rcases lt_or_gt_of_ne (hinj.ne hil) with h | h
    · exact (hf l i h).symm
    · exact hf i l h
  · intro hFin x
    obtain ⟨U,hU,hfinit⟩ := S1.B.N_lf x
    refine ⟨U,hU,(hfinit.biUnion fun l _ => hFin l).subset ?_⟩
    rintro i ⟨w,hw,hwu⟩
    have hsub := (f i).2.2.2.1
    exact mem_biUnion (x := k i) ⟨w,interior_subset (hsub hw),hwu⟩ rfl

section Assigned
variable {oc : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

/-- On either bank of actual donors, with independently prescribed incoming
rays, the *full-frame* tubes can be selected on all slots and avoid all
thinned donor bodies, the entire prepared B wall and every Stage-1 body.
The outer rim is expressed in the retained base at the assigned pole;
no identification with the donor receiving annulus is assumed. -/
theorem cdxSolV3B_actual_twoBank_fullFramed_tubes
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (H : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (hw : ∀ k, Disjoint (S1.B.swarmRetainedBase S1.ρ k) (v0AllCapBdy Qv))
    (θ : Bool × S2BPuncIdx Sel → BoundaryS1)
    {Z : Set M} (hZ : IsClosed Z)
    (hClear : ∀ k, Disjoint (S1.B.swarmRetainedBase S1.ρ k) Z) :
    ∃ A : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M,
      Pairwise (Disjoint on fun i => (A i).F '' cdx25B_annulus) ∧
      LocallyFinite (fun i => (A i).F '' cdx25B_annulus) ∧
      (∀ i b p, Disjoint ((A i).F '' cdx25B_annulus)
        ((((R b).torus p).torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D)) ∧
      ∀ i : Bool × S2BPuncIdx Sel,
        let idx := s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
        let k := idx.1
        ∃ z : ClosedD2,
          (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (z.1,0)) =
            ((R i.1).torus i.2).torusMap (torusChordMap 0) ∧
          CdxSolV3BFullExteriorRims S1 k idx.2.1 (θ i) z.1 (A i) ∧
          Disjoint ((A i).F '' cdx25B_annulus) (v6StepDKbB Qv) ∧
          Disjoint ((A i).F '' cdx25B_annulus)
            ((cdxAstraV3B_donorTubeObstacle sep ∪ Z) ∪ ⋃ l, (S1.T l).stage.toThickened.thickening) ∧
          (A i).F '' cdx25B_annulus ⊆ interior (S1.B.N k) ∧
          HasControlDiameter r (stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill))
            ((A i).F '' cdx25B_annulus) := by
  classical
  let J := Bool × S2BPuncIdx Sel
  let idx (i : J) := s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
  let k (i : J) := (idx i).1
  let _ : Countable (S2BPuncIdx Sel) :=
    countable_of_locallyFinite_nonempty (R false).properties.2.1 fun p =>
      (cdxSolUltra_fullDonor_controlledEnvelope (R false) p).2.2.mono inter_subset_right
  have poles (i : J) : ∃ z : ClosedD2, ‖z.1‖ < 1/2 ∧
      (S1.B.base (k i)).F (S1.ρ (k i)) (euc2ProdToEuc4 (z.1,0)) =
        ((R i.1).torus i.2).torusMap (torusChordMap 0) ∧
      ∀ j, (S1.δ (k i)).1 j < ‖z.1 - (S1.C (k i)).u j‖ := by
    obtain ⟨z,hz,hpole,hzc,_,_⟩ := (R i.1).properties.2.2.2.2.2 i.2
    exact ⟨z,hz.trans (Qv.Q.bandStart_lt_half _),(S1.B.swarmF_core_eq S1.ρ _ z).trans hpole,hzc⟩
  choose z hz hpole hzc using poles
  let body (b : Bool) (p : S2BPuncIdx Sel) :=
    (((R b).torus p).torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D
  let allBodies := ⋃ b, ⋃ p, body b p
  have bodyClosed (b p) : IsClosed (body b p) :=
    (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((R b).torus p).htor_cd.continuousOn.comp
        ((contDiffOn_torusNormalScale (1/2)).continuousOn.mono modelPuncturedTorus4D_subset_openDom)
        (fun _ hz' => ((R b).torus p).htor_dom_full
          (modelPuncturedTorus4D_subset_swarmFullThickTorus4D
            (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz'))))).isClosed
  have bodyLF (b) : LocallyFinite (body b) := (R b).properties.2.1.subset fun p => by
    rintro _ ⟨w,hw',rfl⟩
    exact ⟨_,modelPuncturedTorus4D_subset_swarmFullThickTorus4D
      (torusNormalScale_mem_torus (by norm_num) (by norm_num) hw'),rfl⟩
  have closedBodies : IsClosed allBodies :=
    isClosed_iUnion_of_finite fun b => (bodyLF b).isClosed_iUnion (bodyClosed b)
  have clearBodies (l) : Disjoint (S1.B.swarmRetainedBase S1.ρ l) allBodies := by
    apply disjoint_iUnion_right.mpr
    intro b
    apply disjoint_iUnion_right.mpr
    intro p
    obtain ⟨_,_,_,_,_,_,_,_,_,hStage,_,_,_⟩ := cdxSolUltra_receivingAnnulus_fullWallClear (R b) p
    apply ((hStage l).mono_left subset_union_left).symm.mono_left
    rw [S1.stage1_thickening_eq]
    exact subset_union_left
  have hObs (l : Qv.Q.S.κ) : Disjoint (S1.B.swarmRetainedBase S1.ρ l)
      (cdxAstraV3B_donorTubeObstacle sep ∪ Z) :=
    ((((S1.B.base l).chartOK (S1.ρ l)).2.2.2.2.2.1.union_right (hw l)).union_right
      (disjoint_iUnion_right.mpr fun m => sep.hM1_clear_retBase m l)).union_right (hClear l)
  obtain ⟨A,hDisj,hLF,hA⟩ := cdxSolV3B_disjoint_fullFramed_exterior_tubes H k
    (fun i => (idx i).2.1) (fun i => (idx i).2.2) θ (fun i => (z i).1) hz hzc
    (fun _ => (cdxAstraV3B_donorTubeObstacle sep ∪ Z) ∪ allBodies)
    (fun _ => (donorTubeObstacle_closed.union hZ).union closedBodies)
    (fun i => (hObs (k i)).union_right (clearBodies (k i)))
  have fibers (l : Qv.Q.S.κ) : {i : J | k i = l}.Finite :=
    ((Set.finite_univ : (Set.univ : Set Bool).Finite).prod (partnerBase_finite Sel l)).subset
      (fun _ h => ⟨Set.mem_univ _, h⟩)
  refine ⟨A,hDisj,hLF fibers,?_,fun i => ?_⟩
  · intro i b p
    exact (hA i).2.1.mono_right (fun _ h => Or.inl (Or.inr
      (mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨p,h⟩⟩)))
  · obtain ⟨hRim,hD,hN,hSmall⟩ := hA i
    have hD' := hD.mono_right (union_subset_union_left _ subset_union_left)
    have hWall : v6StepDKbB Qv ⊆ cdxAstraV3B_donorTubeObstacle sep :=
      swCaseAAlt_v6StepDKbB_subset_v0AllCapBdy.trans
        (subset_union_right.trans subset_union_left)
    exact ⟨z i,hpole i,hRim,hD'.mono_right
      (hWall.trans (subset_union_left.trans subset_union_left)),hD',hN,hSmall⟩

end Assigned

#print axioms cdxSolV3B_disjoint_fullFramed_exterior_tubes
#print axioms cdxSolV3B_actual_twoBank_fullFramed_tubes
end Poincare4DModern.Core
