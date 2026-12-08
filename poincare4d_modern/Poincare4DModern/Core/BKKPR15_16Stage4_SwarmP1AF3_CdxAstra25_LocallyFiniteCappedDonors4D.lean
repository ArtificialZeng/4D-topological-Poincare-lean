import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_02F_GloballyCappedCrossingDonors4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EuclideanCappedRooms4D

/-! Locally finite families of protected exterior tubes and transverse source rooms.
The available clearance can vary from tube to tube. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private donorTubeObstacle_closed from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02C_AssignedExteriorDonorTubes4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η)) K ι}
  {Q : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η) P}
  {hL : SwarmCliffordModelLiftEq_v5 Q}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Q hL} {oc : Sub24OutwardCaps Q hL}
  {sep : Extra05Round1SeparatedCapsV2 η Q hL oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Q S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}


open private selectedHit_lf from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02E_DisjointSelectedCrossingRooms4D

private theorem closed_top_union
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s))
    (lf : LocallyFinite (fun i : Bool × S2BPuncIdx Sel =>
      range (C i.1 i.2 false).disc.framing ∪ range (C i.1 i.2 true).disc.framing)) :
    IsClosed (⋃ b, ⋃ p, ⋃ s, range (C b p s).disc.framing) := by
  have e : (⋃ b, ⋃ p, ⋃ s, range (C b p s).disc.framing) =
      ⋃ i : Bool × S2BPuncIdx Sel,
        range (C i.1 i.2 false).disc.framing ∪ range (C i.1 i.2 true).disc.framing := by
    ext x
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨b,p,s,h⟩
      exact ⟨(b,p),by cases s <;> simp_all⟩
    · rintro ⟨⟨b,p⟩,h|h⟩
      · exact ⟨b,p,false,h⟩
      · exact ⟨b,p,true,h⟩
  rw [e]
  exact lf.isClosed_iUnion fun i =>
    (isCompact_range (C i.1 i.2 false).disc.framing.continuous).isClosed.union
      (isCompact_range (C i.1 i.2 true).disc.framing.continuous).isClosed

/-- Each closed source room isolates the two prescribed preimage patches and avoids
the whole capped donor and exterior tube family. -/
theorem cdxAstra25_locally_finite_capped_rooms
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s))
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η) P Q hL)
    (marks : ∀ b p, Disjoint (((R b).torus p).torusMap '' swarmFullThickTorus4D)
      (cdxAstra25_crossingValues Sel))
    (caps : ∀ b, CdxAstra25DonorCaps (R b) (C b))
    (lf : LocallyFinite (fun i : Bool × S2BPuncIdx Sel =>
      range (C i.1 i.2 false).disc.framing ∪ range (C i.1 i.2 true).disc.framing))
    {A : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
    (alf : LocallyFinite fun i => (A i).F '' cdx25B_annulus)
    (hA : Disjoint (⋃ i, (A i).F '' cdx25B_annulus) (cdxAstra25_crossingValues Sel))
    (a b : S2BPuncIdx Sel → ℝ) (ha : ∀ p, 0 < a p) (hb : ∀ p, 0 < b p) :
    ∃ U, CdxAstra25SourceRooms R C A U ∧ LocallyFinite (fun p => closure (U p)) ∧
      Pairwise (fun p q => Disjoint (closure (U p)) (closure (U q))) ∧
      ∀ p i (q : ClosedD2), (G.C i).disc.core q ∈ closure (U p) →
        (i = p.1 ∧ q.1 ∈ ball p.2.1.1 (a p)) ∨
        (i = (Sel.partner p.1 p.2).1 ∧ q.1 ∈ ball (Sel.partner p.1 p.2).2.1 (b p)) := by
  classical
  let O := cdxAstra25_transferProtection R C A
  have hcl : IsClosed O :=
    ((isClosed_iUnion_of_finite (fun b => (R b).properties.2.1.isClosed_iUnion fun p =>
      (SwarmGeom2BTransversePunctureRoute.isCompact_swarmFullThickTorus4D.image_of_continuousOn
        (((R b).torus p).htor_cd.continuousOn.mono ((R b).torus p).htor_dom_full)).isClosed)).union
      (closed_top_union R C lf)).union (alf.isClosed_iUnion fun i => (cdx25B_regular_annulus_compact (A i)).isClosed)
  have hmissing (p : S2BPuncIdx Sel) : (G.C p.1).disc.core p.2.1 ∉ O := by
    rintro ((h | h) | h)
    · obtain ⟨b,q,hq⟩ := mem_iUnion₂.mp h
      exact disjoint_left.mp (marks b q) hq ⟨p,rfl⟩
    · obtain ⟨b,h⟩ := mem_iUnion.mp h
      obtain ⟨q,h⟩ := mem_iUnion.mp h
      obtain ⟨s,hs⟩ := mem_iUnion.mp h
      exact disjoint_left.mp (caps b q s).2.2.2 hs (Or.inr ⟨p,rfl⟩)
    · exact disjoint_left.mp hA h ⟨p,rfl⟩
  obtain ⟨W,op,inside,localW⟩ := exists_locallyFinite_open_expansion _ (selectedHit_lf Sel)
  obtain ⟨V,hV,memV,sub,pw,sheets⟩ := cdxAstraV3B_disjoint_selected_crossing_rooms Sel a b ha hb
    (fun p => W p ∩ Oᶜ) (fun p => (op p).inter hcl.isOpen_compl)
    (fun p => ⟨inside p rfl,hmissing p⟩)
  have shrink (p : S2BPuncIdx Sel) : ∃ U : Set M, IsOpen U ∧
      (G.C p.1).disc.core p.2.1 ∈ U ∧ closure U ⊆ V p := by
    obtain ⟨F,hF,hFc,hFV⟩ := exists_mem_nhds_isClosed_subset ((hV p).mem_nhds (memV p))
    exact ⟨interior F,isOpen_interior,mem_interior_iff_mem_nhds.mpr hF,
      (closure_minimal interior_subset hFc).trans hFV⟩
  choose U hU memU hUV using shrink
  have clos p q (ne : p ≠ q) := (pw ne).mono (hUV p) (hUV q)
  refine ⟨U,⟨hU,memU,fun p q ne => (clos p q ne).mono subset_closure subset_closure,?_,?_⟩,
    localW.subset (fun p => (hUV p).trans ((sub p).trans inter_subset_left)),clos,
    fun p i q h => sheets p i q (hUV p h)⟩
  · exact fun p => subset_compl_iff_disjoint_right.mp ((hUV p).trans ((sub p).trans inter_subset_right))
  · exact fun bank p hs => cdxAstra25_capped_self_transfer hFull (R bank) p hs _ (hU p).isClosed_compl
      (fun h => h (memU p))

/-- Framed exterior annuli whose individual closed neighborhoods avoid the protected
cores, thinned donors, top caps and Stage-1 obstacles. -/
structure CdxAstra25LocallyFiniteFramedExterior (R : Bool → CdxAstraV3BDonorFamily Sel)
    (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s))
    (flipW : Bool × S2BPuncIdx Sel → Bool) (ρ_cap : Bool × S2BPuncIdx Sel → ℝ)
    (A : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M) : Prop where
  disjoint : Pairwise (Disjoint on fun i => (A i).F '' cdx25B_annulus)
  lf : LocallyFinite (fun i => (A i).F '' cdx25B_annulus)
  clearance : ∀ i, ∃ δ : ℝ, 0 < δ ∧ Disjoint (Metric.cthickening δ ((A i).F '' cdx25B_annulus))
    (cdxAstra25_framedExteriorObstacle R C)
  missesMarks : Disjoint (⋃ i, (A i).F '' cdx25B_annulus) (cdxAstra25_crossingValues Sel)
  faces : ∀ i : Bool × S2BPuncIdx Sel,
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
          HasControlDiameter r (stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η))
            ((A i).F '' cdx25B_annulus)

theorem cdxAstra25_locally_finite_framed_annuli
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s))
    (caps : ∀ b, CdxAstra25DonorCaps (R b) (C b))
    (lf : LocallyFinite (fun i : Bool × S2BPuncIdx Sel =>
      range (C i.1 i.2 false).disc.framing ∪ range (C i.1 i.2 true).disc.framing))
    {ε : SwarmV5.SwarmV4CapLabel Q → ℝ} {Z_extra : Set M}
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hClear : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    (H : Sub24ProtStage1HalfwayNeck Q hL S1)
    (flipW : Bool × S2BPuncIdx Sel → Bool) (ρ_cap : Bool × S2BPuncIdx Sel → ℝ)
    (hρcap : ∀ i, 0 < ρ_cap i) :
    ∃ A, CdxAstra25LocallyFiniteFramedExterior R C flipW ρ_cap A := by
  classical
  let tops := ⋃ b, ⋃ p, ⋃ s, range (C b p s).disc.framing
  let O := cdxAstra25_trimmedGenericCores G ∪ tops
  have hTrimClosed : IsClosed (cdxAstra25_trimmedGenericCores G) := by
    apply (G.lf.subset (fun x => (image_subset_range _ _).trans (G.C x).disc.range_core_subset)).isClosed_iUnion
    intro x
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact ((isClosed_le continuous_subtype_val.norm continuous_const).isCompact.image
      (G.C x).disc.core.continuous).isClosed
  have topClosed : IsClosed tops := closed_top_union R C lf
  have hO : IsClosed O := hTrimClosed.union topClosed
  have hStage : Disjoint (cdxAstra25_stageUnion S1) O := by
    apply Disjoint.union_right
    · refine disjoint_iUnion_right.mpr fun x => disjoint_left.mpr ?_
      rintro _ hm ⟨u,hu,rfl⟩
      exact G.open_disj x u (mem_ball_zero_iff.mpr (lt_of_le_of_lt hu (G.hr_col x).2))
        (Or.inl (Or.inl hm))
    · exact disjoint_iUnion_right.mpr fun b => disjoint_iUnion_right.mpr fun p =>
        disjoint_iUnion_right.mpr fun s => ((caps b p s).2.2.2).symm.mono_left subset_union_left
  have stageSub (k) : (S1.T k).stage.toThickened.thickening ⊆ cdxAstra25_stageUnion S1 :=
    subset_iUnion (fun l => (S1.T l).stage.toThickened.thickening) k
  obtain ⟨A,hpw,hlf,hBodies,hF⟩ := sub24Prot_04D_assigned_framed_disjoint_exterior_tubes R
    hCar hClear H flipW ρ_cap hρcap hO
    (fun k => hStage.mono_left (by apply Subset.trans _ (stageSub k); rw [S1.stage1_thickening_eq]; exact subset_union_left))
    (fun k j _ => hStage.mono_left (by
      apply Subset.trans _ (stageSub k)
      rw [S1.stage1_thickening_eq]
      exact fun _ hx => Or.inr (mem_iUnion.mpr ⟨j,hx⟩)))
  have bodyCompact (b p) : IsCompact
      ((((R b).torus p).torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D) :=
    s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((R b).torus p).htor_cd.continuousOn.comp
        ((contDiffOn_torusNormalScale (1/2)).continuousOn.mono modelPuncturedTorus4D_subset_openDom)
        (fun _ hz => ((R b).torus p).htor_dom_full (modelPuncturedTorus4D_subset_swarmFullThickTorus4D
          (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz))))
  have bodyLF b : LocallyFinite (fun p => (((R b).torus p).torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D) :=
    (R b).properties.2.1.subset (fun p _ ⟨z,hz,he⟩ => ⟨_,
      modelPuncturedTorus4D_subset_swarmFullThickTorus4D (torusNormalScale_mem_torus
        (by norm_num : (0:ℝ) < 1/2) (by norm_num) hz),he⟩)
  have hClosed : IsClosed (cdxAstra25_framedExteriorObstacle R C) :=
    ((((s2b_stage1_thickening_lf S1).isClosed_iUnion fun k =>
      (S1.T k).stage.toThickened.isCompact_thickening.isClosed).union
      (donorTubeObstacle_closed (sep := sep))).union hO).union
      (isClosed_iUnion_of_finite fun b => (bodyLF b).isClosed_iUnion fun p => (bodyCompact b p).isClosed)
  have hAvoid : Disjoint (⋃ i, (A i).F '' cdx25B_annulus) (cdxAstra25_framedExteriorObstacle R C) := by
    refine disjoint_iUnion_left.mpr fun i => ?_
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := hF i
    exact h.union_right (disjoint_iUnion_right.mpr fun b => disjoint_iUnion_right.mpr (hBodies i b))
  have hMarks : cdxAstra25_crossingValues Sel ⊆ cdxAstra25_framedExteriorObstacle R C := by
    rintro _ ⟨p,rfl⟩
    exact Or.inl (Or.inr (Or.inl (mem_iUnion.mpr
      ⟨p.1,⟨p.2.1,(Sel.P_lt_rcol p.1 p.2.1 p.2.2).le,rfl⟩⟩)))
  refine ⟨A,hpw,hlf,?_,hAvoid.mono_right hMarks,?_⟩
  · intro i
    obtain ⟨δ,hδ,Hδ⟩ := (cdx25B_regular_annulus_compact (A i)).exists_cthickening_subset_open
      hClosed.isOpen_compl (subset_compl_iff_disjoint_right.mpr (disjoint_iUnion_left.mp hAvoid i))
    exact ⟨δ,hδ,subset_compl_iff_disjoint_right.mp Hδ⟩
  · intro i
    obtain ⟨z,b,a,d,ρ,l,h,hz,hd,hρ,hρle,hl,hlh,hh,hball,hin,hout,hN,hD,_,_⟩ := hF i
    exact ⟨z,b,a,d,ρ,l,h,hz,hd,hρ,hρle,hl,hlh,hh,hball,hin,hout,hN,hD⟩

/-- Choose the two capped banks first. For every prescribed full attaching reflection,
width budget and source-patch radii, construct the exterior tubes and source rooms on them. -/
theorem cdxAstra25_locally_finite_protected_capped_transfers
    (Sel : Extra05EPunctureSelection G)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η) P Q hL)
    (hExtra : SwM1DonorSepExtra sep)
    {ε : SwarmV5.SwarmV4CapLabel Q → ℝ} {Z : Set M}
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z)
    (clear : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Q) S1)
    (halfway : Sub24ProtStage1HalfwayNeck Q hL S1) :
    ∃ (R : Bool → CdxAstraV3BDonorFamily Sel)
      (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s)),
      (∀ p q, Disjoint (((R false).torus p).torusMap '' swarmFullThickTorus4D)
        (((R true).torus q).torusMap '' swarmFullThickTorus4D)) ∧
      (∀ b p, Disjoint (((R b).torus p).torusMap '' swarmFullThickTorus4D) (cdxAstra25_crossingValues Sel)) ∧
      (∀ b, CdxAstra25DonorCaps (R b) (C b)) ∧ CdxAstra25ForeignDonorClear R C ∧
      ∀ (flip : Bool × S2BPuncIdx Sel → Bool) (width : Bool × S2BPuncIdx Sel → ℝ), (∀ i, 0 < width i) →
        ∃ A, CdxAstra25LocallyFiniteFramedExterior R C flip width A ∧
          ∀ a b : S2BPuncIdx Sel → ℝ, (∀ p, 0 < a p) → (∀ p, 0 < b p) →
            ∃ U, CdxAstra25SourceRooms R C A U ∧ LocallyFinite (fun p => closure (U p)) ∧
              Pairwise (fun p q => Disjoint (closure (U p)) (closure (U q))) ∧
              ∀ p i (q : ClosedD2), (G.C i).disc.core q ∈ closure (U p) →
                (i = p.1 ∧ q.1 ∈ ball p.2.1.1 (a p)) ∨
                (i = (Sel.partner p.1 p.2).1 ∧ q.1 ∈ ball (Sel.partner p.1 p.2).2.1 (b p)) := by
  obtain ⟨R,C,banks,marks,caps,foreign,_,lf⟩ :=
    cdxSolUltra_cap_selected_donors_off_all_crossings Sel hFull hExtra clear
  refine ⟨R,C,banks,marks,caps,foreign,?_⟩
  intro flip width hw
  obtain ⟨A,ext⟩ := cdxAstra25_locally_finite_framed_annuli R C caps lf (hCar.trans subset_union_left)
    clear halfway flip width hw
  exact ⟨A,ext,cdxAstra25_locally_finite_capped_rooms R C hFull marks caps lf ext.lf ext.missesMarks⟩

#print axioms cdxAstra25_locally_finite_capped_rooms
#print axioms cdxAstra25_locally_finite_framed_annuli
#print axioms cdxAstra25_locally_finite_protected_capped_transfers
end Poincare4DModern.Core
