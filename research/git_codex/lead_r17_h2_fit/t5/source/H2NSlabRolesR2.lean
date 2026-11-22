import H2NSlabSupplyR2
import H2KRoundedAdapter

/-! T4(b)–(c), short-slab assembly on `designedFitR2`: full `ComponentCollarData`
with interior half-height off-side seeds for all four roles at every index
(including index zero and two-component positive-index `yAway`), plus the exact
reduction of `JointMarkSupply (jointLayoutR2 O B X)` and `A3Target` on R2 to
`ComponentCollarData` on the two pushed raw chambers. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K DifferentialGeometry.Topology
open CompactTriadInterface (Corner5 triadModel CollaredFace)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem frontier_union_disjoint_closed {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B) :
    frontier (A ∪ B) = frontier A ∪ frontier B := by
  ext x; constructor
  · intro hx
    have hmem : x ∈ A ∪ B := (hA.union hB).frontier_subset hx
    rcases hmem with ha | hb
    · exact Or.inl ⟨subset_closure ha,fun hi => hx.2 (interior_mono subset_union_left hi)⟩
    · exact Or.inr ⟨subset_closure hb,fun hi => hx.2 (interior_mono subset_union_right hi)⟩
  · rintro (ha | hb)
    · refine ⟨subset_closure (Or.inl (hA.frontier_subset ha)),fun hi => ha.2 ?_⟩
      have hnb : x ∉ B := fun h => disjoint_left.1 hd (hA.frontier_subset ha) h
      refine interior_maximal (t := interior (A ∪ B) ∩ Bᶜ) (fun y hy => (interior_subset hy.1).resolve_right hy.2)
        (isOpen_interior.inter hB.isOpen_compl) ⟨hi,hnb⟩
    · refine ⟨subset_closure (Or.inr (hB.frontier_subset hb)),fun hi => hb.2 ?_⟩
      have hna : x ∉ A := fun h => disjoint_left.1 hd h (hB.frontier_subset hb)
      refine interior_maximal (t := interior (A ∪ B) ∩ Aᶜ) (fun y hy => (interior_subset hy.1).resolve_left hy.2)
        (isOpen_interior.inter hA.isOpen_compl) ⟨hi,hna⟩

private theorem slabTriad_eq_ballSlab (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole)
    (B : H2L.CoordinateFootprint (P ⊕ U)) (hEq : baseOf (designedFitR2 O) i j = B.carrier) :
    ∃ C : ComponentCollarData (slabTriadOf (designedFitR2 O) i j),
      EqOn C.germ.height (slabHeight O i j) (slabTriadOf (designedFitR2 O) i j).carrier ∧
      ∃ s ∈ interior (slabTriadOf (designedFitR2 O) i j).carrier,
        C.germ.height s = 1/2 ∧ s ∉ C.bands.side := by
  have hBs : B.carrier ⊆ endBases U (slabSide O i j) := hEq ▸ baseOf_side (designedFitR2 O) i j
  obtain ⟨CB,hht,s,hsIn,hsMid,hsOff⟩ := ballSlab_collarData_exists O i j B hBs
  have hC : (ballSlab O i B).carrier = (slabTriadOf (designedFitR2 O) i j).carrier := by
    simp [ballSlab,slabTriadOf,footprintTriad,hEq]
  have hL : (ballSlab O i B).lower = (slabTriadOf (designedFitR2 O) i j).lower := by
    simp [ballSlab,slabTriadOf,footprintTriad,hEq]
  have hU : (ballSlab O i B).upper = (slabTriadOf (designedFitR2 O) i j).upper := by
    simp [ballSlab,slabTriadOf,footprintTriad,hEq]
  have hS : (ballSlab O i B).side = (slabTriadOf (designedFitR2 O) i j).side := by
    simp [ballSlab,slabTriadOf,footprintTriad,hEq]
  have hB : (ballSlab O i B).boundary = (slabTriadOf (designedFitR2 O) i j).boundary := by
    rw [(ballSlab O i B).boundary_eq,(slabTriadOf (designedFitR2 O) i j).boundary_eq,hL,hS,hU]
  have hH : ∀ x : (slabTriadOf (designedFitR2 O) i j).side,
      (((ballSlab O i B).side_chart ⟨x.val,hS.symm.subset x.property⟩).2 : ℝ) =
      (((slabTriadOf (designedFitR2 O) i j).side_chart x).2 : ℝ) := fun x => by
    have h1 := CB.germ.height_side ⟨x.val,hS.symm.subset x.property⟩
    rw [hht] at h1
    let C := frontier (baseOf (designedFitR2 O) i j) ×ˢ Icc collarZero (shortDepth O i)
    let E := (boundaryCollar U).embedding.homeomorphImage C
    obtain ⟨q,rfl⟩ := E.surjective x
    have hp := (baseOf_compact (designedFitR2 O) i j).isClosed.frontier_subset q.property.1
    rw [← h1]; change slabHeight O i j ((boundaryCollar U).map (q.val.1,q.val.2)) =
      (((E.symm (E q)).val.2 : ℝ) - (collarZero : ℝ)) / ((shortDepth O i : ℝ) - (collarZero : ℝ))
    rw [slabHeight_readOf (designedFitR2 O) i j hp,E.symm_apply_apply]
    change (q.val.2 : ℝ) / (shortDepth O i : ℝ) = ((q.val.2 : ℝ) - 0) / ((shortDepth O i : ℝ) - 0); simp
  refine ⟨CB.castEq hC hL hU hS hB hH,fun x _ => by change CB.germ.height x = _; rw [hht],
    s,hC ▸ hsIn,hsMid,hsOff⟩

/-- Full `ComponentCollarData` + interior half-height off-side seed on EVERY short
slab of `designedFitR2`, all four roles and every index including zero. -/
theorem slabTriadR2_collarData_exists (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole) :
    ∃ C : ComponentCollarData (slabTriadOf (designedFitR2 O) i j),
      EqOn C.germ.height (slabHeight O i j) (slabTriadOf (designedFitR2 O) i j).carrier ∧
      ∃ s ∈ interior (slabTriadOf (designedFitR2 O) i j).carrier,
        C.germ.height s = 1/2 ∧ s ∉ C.bands.side := by
  let F := designedFitR2 O i
  cases j with
  | yToward => exact slabTriad_eq_ballSlab O i .yToward F.upperY F.yt_eq
  | qAway => exact slabTriad_eq_ballSlab O i .qAway F.upperQAway F.qa_eq
  | qToward => exact slabTriad_eq_ballSlab O i .qToward F.upperQToward F.qt_eq
  | yAway =>
    by_cases hi : i = 0
    · subst hi
      have hEq : baseOf (designedFitR2 O) 0 .yAway = F.bottomResident.carrier := by
        change F.yAway = _; rw [F.bottom_eq,designedFitR2_zero_no_extra O]; simp
      exact slabTriad_eq_ballSlab O 0 .yAway F.bottomResident hEq
    · obtain ⟨E,hE,hdB⟩ := fit_positive_away_clearance O F
        (joint_first_pos_of_index_pos O (Nat.pos_of_ne_zero hi))
      have hEq : baseOf (designedFitR2 O) i .yAway = F.bottomResident.carrier ∪ E.carrier := by
        change F.yAway = _; rw [F.bottom_eq,hE]; rfl
      have hS1 : F.bottomResident.carrier ⊆ endBases U (slabSide O i .yAway) :=
        subset_union_left.trans (hEq ▸ baseOf_side (designedFitR2 O) i .yAway)
      have hS2 : E.carrier ⊆ endBases U (slabSide O i .yAway) :=
        subset_union_right.trans (hEq ▸ baseOf_side (designedFitR2 O) i .yAway)
      obtain ⟨C1,h1,s,hsIn,hsMid,hsOff⟩ := ballSlab_collarData_exists O i .yAway F.bottomResident hS1
      obtain ⟨C2,h2,_,_,_,_⟩ := ballSlab_collarData_exists O i .yAway E hS2
      have hdC : Disjoint (ballSlab O i F.bottomResident).carrier (ballSlab O i E).carrier := by
        apply disjoint_left.2
        rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,hqp⟩
        exact disjoint_left.1 hdB hp.1 (((boundaryCollar U).embedding.injective hqp) ▸ hq.1)
      let CU := C1.disjointUnion seed hdC C2
      have hhtU : EqOn CU.germ.height (slabHeight O i .yAway) (disjointTriadUnion _ _ hdC).carrier := by
        rintro x (hx | hx)
        · rw [C1.disjointUnion_height_left seed hdC C2 hx,h1]
        · rw [C1.disjointUnion_height_right seed hdC C2 hx,h2]
      have hC : (disjointTriadUnion (ballSlab O i F.bottomResident) (ballSlab O i E) hdC).carrier =
          (slabTriadOf (designedFitR2 O) i .yAway).carrier := by
        change (boundaryCollar U).map '' _ ∪ (boundaryCollar U).map '' _ = (boundaryCollar U).map '' _
        rw [← image_union,← union_prod,hEq]
      have hL : (disjointTriadUnion (ballSlab O i F.bottomResident) (ballSlab O i E) hdC).lower =
          (slabTriadOf (designedFitR2 O) i .yAway).lower := by
        change (boundaryCollar U).map '' _ ∪ (boundaryCollar U).map '' _ = (boundaryCollar U).map '' _
        rw [← image_union,← union_prod,hEq]
      have hU : (disjointTriadUnion (ballSlab O i F.bottomResident) (ballSlab O i E) hdC).upper =
          (slabTriadOf (designedFitR2 O) i .yAway).upper := by
        change (boundaryCollar U).map '' _ ∪ (boundaryCollar U).map '' _ = (boundaryCollar U).map '' _
        rw [← image_union,← union_prod,hEq]
      have hS : (disjointTriadUnion (ballSlab O i F.bottomResident) (ballSlab O i E) hdC).side =
          (slabTriadOf (designedFitR2 O) i .yAway).side := by
        change (boundaryCollar U).map '' _ ∪ (boundaryCollar U).map '' _ = (boundaryCollar U).map '' _
        rw [← image_union,← union_prod,← frontier_union_disjoint_closed F.bottomResident.compact.isClosed
          E.compact.isClosed hdB,hEq]
      have hB : (disjointTriadUnion (ballSlab O i F.bottomResident) (ballSlab O i E) hdC).boundary =
          (slabTriadOf (designedFitR2 O) i .yAway).boundary := by
        rw [(disjointTriadUnion _ _ hdC).boundary_eq,(slabTriadOf (designedFitR2 O) i .yAway).boundary_eq,hL,hS,hU]
      have hH : ∀ x : (slabTriadOf (designedFitR2 O) i .yAway).side,
          (((disjointTriadUnion (ballSlab O i F.bottomResident) (ballSlab O i E) hdC).side_chart
            ⟨x.val,hS.symm.subset x.property⟩).2 : ℝ) =
          (((slabTriadOf (designedFitR2 O) i .yAway).side_chart x).2 : ℝ) := fun x => by
        have hx1 := CU.germ.height_side ⟨x.val,hS.symm.subset x.property⟩
        rw [hhtU ((disjointTriadUnion _ _ hdC).side_in (hS.symm.subset x.property))] at hx1
        let C := frontier (baseOf (designedFitR2 O) i .yAway) ×ˢ Icc collarZero (shortDepth O i)
        let Em := (boundaryCollar U).embedding.homeomorphImage C
        obtain ⟨q,rfl⟩ := Em.surjective x
        have hp := (baseOf_compact (designedFitR2 O) i .yAway).isClosed.frontier_subset q.property.1
        rw [← hx1]; change slabHeight O i .yAway ((boundaryCollar U).map (q.val.1,q.val.2)) =
          (((Em.symm (Em q)).val.2 : ℝ) - (collarZero : ℝ)) / ((shortDepth O i : ℝ) - (collarZero : ℝ))
        rw [slabHeight_readOf (designedFitR2 O) i .yAway hp,Em.symm_apply_apply]
        change (q.val.2 : ℝ) / (shortDepth O i : ℝ) = ((q.val.2 : ℝ) - 0) / ((shortDepth O i : ℝ) - 0); simp
      refine ⟨CU.castEq hC hL hU hS hB hH,hC ▸ hhtU,s,hC ▸ interior_mono subset_union_left hsIn,
        by change CU.germ.height s = 1/2; rw [C1.disjointUnion_height_left seed hdC C2 (interior_subset hsIn)]; exact hsMid,
        by change s ∉ CU.bands.side; rw [C1.disjointUnion_side seed hdC C2]; rintro (hs1 | hs2)
           · exact hsOff hs1
           · have h2sub : C2.bands.side ⊆ (ballSlab O i E).carrier := by
               have h := C2.bands.partition; exact subset_union_right.trans (h ▸ inter_subset_right)
             exact disjoint_left.1 hdC (interior_subset hsIn) (h2sub hs2)⟩

theorem ySlabMarksR2_collarData_exists (O : AnchoredOutput seed) (i : ℕ) :
    ∃ C : ComponentCollarData (ySlabMarksOf (designedFitR2 O) i),
      ∃ s ∈ interior (ySlabMarksOf (designedFitR2 O) i).carrier,
        C.germ.height s = 1/2 ∧ s ∉ C.bands.side := by
  obtain ⟨C1,_,s,hsIn,hsMid,hsOff⟩ := slabTriadR2_collarData_exists O i .yAway
  obtain ⟨C2,_,_,_,_⟩ := slabTriadR2_collarData_exists O i .yToward
  let hd := slab_carriers_pairwiseOf (designedFitR2 O) i (show SlabRole.yAway ≠ .yToward by decide)
  refine ⟨C1.disjointUnion seed hd C2,s,interior_mono subset_union_left hsIn,
    by rw [C1.disjointUnion_height_left seed hd C2 (interior_subset hsIn)]; exact hsMid,?_⟩
  rw [C1.disjointUnion_side seed hd C2]; rintro (h | h)
  · exact hsOff h
  · exact disjoint_left.1 hd (interior_subset hsIn)
      ((subset_union_right.trans (C2.bands.partition ▸ inter_subset_right)) h)

theorem qSlabMarksR2_collarData_exists (O : AnchoredOutput seed) (i : ℕ) :
    ∃ C : ComponentCollarData (qSlabMarksOf (designedFitR2 O) i),
      ∃ s ∈ interior (qSlabMarksOf (designedFitR2 O) i).carrier,
        C.germ.height s = 1/2 ∧ s ∉ C.bands.side := by
  obtain ⟨C1,_,s,hsIn,hsMid,hsOff⟩ := slabTriadR2_collarData_exists O i .qAway
  obtain ⟨C2,_,_,_,_⟩ := slabTriadR2_collarData_exists O i .qToward
  let hd := slab_carriers_pairwiseOf (designedFitR2 O) i (show SlabRole.qAway ≠ .qToward by decide)
  refine ⟨C1.disjointUnion seed hd C2,s,interior_mono subset_union_left hsIn,
    by rw [C1.disjointUnion_height_left seed hd C2 (interior_subset hsIn)]; exact hsMid,?_⟩
  rw [C1.disjointUnion_side seed hd C2]; rintro (h | h)
  · exact hsOff h
  · exact disjoint_left.1 hd (interior_subset hsIn)
      ((subset_union_right.trans (C2.bands.partition ▸ inter_subset_right)) h)

/-- Closed assembly of `JointMarkSupply (jointLayoutR2 O B X)` from `ComponentCollarData`
on the two pushed raw chambers. All short slabs at every index including zero are
discharged unconditionally. -/
def jointMarkSupplyR2OfChambers (O : AnchoredOutput seed) (B X : ℕ → RelTriad U)
    (CY : ∀ i, ComponentCollarData (markImage (rawMotionAt O i) (ySpec O i).rawMarking))
    (CQ : ∀ i, ComponentCollarData (markImage (rawMotionAt O i) (qSpec O i).rawMarking)) :
    JointMarkSupply (jointLayoutR2 O B X) where
  Y i := by
    let hS := ySlabMarksR2_collarData_exists O i
    let CS := hS.choose
    let hseed := hS.choose_spec
    let s := hseed.choose
    have hs := hseed.choose_spec
    let hd := (image_off_slabsOf (designedFitR2 O) i (smoothImage_free O i
      (forward_Y_in_whole i ((canonical_selection O).1.2.2.1 i).2.1.le))).mono_right subset_union_left
    let CU := (CY i).disjointUnion seed hd CS
    refine CU.toMarkedCollarSupply (joint_side_residentsR2 O B X i).1 s (interior_mono subset_union_right hs.1)
      ⟨?_,?_⟩ ?_
    · rw [(CY i).disjointUnion_height_right seed hd CS (interior_subset hs.1),hs.2.1]; exact CU.bands.δ_lt_half
    · rw [(CY i).disjointUnion_height_right seed hd CS (interior_subset hs.1),hs.2.1]; linarith [CU.bands.δ_lt_half]
    · rw [(CY i).disjointUnion_side seed hd CS]; rintro (h | h)
      · exact disjoint_left.1 hd ((subset_union_right.trans ((CY i).bands.partition ▸ inter_subset_right)) h)
          (interior_subset hs.1)
      · exact hs.2.2 h
  Q i := by
    let hS := qSlabMarksR2_collarData_exists O i
    let CS := hS.choose
    let hseed := hS.choose_spec
    let s := hseed.choose
    have hs := hseed.choose_spec
    let hd := (image_off_slabsOf (designedFitR2 O) i (smoothImage_free O i
      (forward_Q_in_whole i ((canonical_selection O).1.2.2.1 i).1.le))).mono_right subset_union_right
    let CU := (CQ i).disjointUnion seed hd CS
    refine CU.toMarkedCollarSupply (joint_side_residentsR2 O B X i).2 s (interior_mono subset_union_right hs.1)
      ⟨?_,?_⟩ ?_
    · rw [(CQ i).disjointUnion_height_right seed hd CS (interior_subset hs.1),hs.2.1]; exact CU.bands.δ_lt_half
    · rw [(CQ i).disjointUnion_height_right seed hd CS (interior_subset hs.1),hs.2.1]; linarith [CU.bands.δ_lt_half]
    · rw [(CQ i).disjointUnion_side seed hd CS]; rintro (h | h)
      · exact disjoint_left.1 hd ((subset_union_right.trans ((CQ i).bands.partition ▸ inter_subset_right)) h)
          (interior_subset hs.1)
      · exact hs.2.2 h

theorem jointMarkSupplyR2_of_chambers (O : AnchoredOutput seed) (B X : ℕ → RelTriad U)
    (hY : ∀ i, Nonempty (ComponentCollarData (markImage (rawMotionAt O i) (ySpec O i).rawMarking)))
    (hQ : ∀ i, Nonempty (ComponentCollarData (markImage (rawMotionAt O i) (qSpec O i).rawMarking))) :
    Nonempty (JointMarkSupply (jointLayoutR2 O B X)) :=
  ⟨jointMarkSupplyR2OfChambers O B X (fun i => Classical.choice (hY i)) (fun i => Classical.choice (hQ i))⟩

theorem a3_on_jointR2_of_chambers (O : AnchoredOutput seed) (B X : ℕ → RelTriad U)
    (hY : ∀ i, Nonempty (ComponentCollarData (markImage (rawMotionAt O i) (ySpec O i).rawMarking)))
    (hQ : ∀ i, Nonempty (ComponentCollarData (markImage (rawMotionAt O i) (qSpec O i).rawMarking))) :
    ∃ A : JointMarkSupply (jointLayoutR2 O B X),
      A3Target (jointLayoutR2 O B X) (jointYInputFrom A) (jointQInputFrom A) ∧
      (∀ i, Nonempty (B2S.StandaloneR3b.AdmissibleInputR3 (jointYInputFrom A i).boundaryData) ∧
        (A.Y i).seed ∈ interior ((jointLayoutR2 O B X).Yplus i).carrier \
          closure (jointYInputFrom A i).boundaryData.N) ∧
      (∀ i, Nonempty (B2S.StandaloneR3b.AdmissibleInputR3 (jointQInputFrom A i).boundaryData) ∧
        (A.Q i).seed ∈ interior ((jointLayoutR2 O B X).Qplus i).carrier \
          closure (jointQInputFrom A i).boundaryData.N) := by
  obtain ⟨A⟩ := jointMarkSupplyR2_of_chambers O B X hY hQ
  exact ⟨A,a3_from_jointMarkSupply A⟩

end Poincare4D.H2N
