import I3CRelativeSubdivision

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport H1I2
open Path.Homotopic.Quotient (mk_trans mk_symm trans_assoc refl_trans trans_refl symm_trans)
local notation "qmk" => Path.Homotopic.Quotient.mk

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {X : Set (W U)} {s : Side}
  {B E : Set X} (D : CompactRelativeCover X Eᶜ B E) (H : HighSideMotion s B) (hEB : E ⊆ B)
  (hInv : Inv2 X)

private theorem sidePath_of_joined (hInv : Inv2 X) {p q : SidePart s X}
    (h : Joined (intoTail s X p) (intoTail s X q)) : Nonempty (Path p q) := by
  have hEnd : EndComponents (sideSet U s) X := by
    cases s
    · exact hInv.1
    · exact hInv.2
  let p' : {x : X | x.val ∈ sideSet U s} := ⟨intoTail s X p, p.property.2⟩
  let q' : {x : X | x.val ∈ sideSet U s} := ⟨intoTail s X q, q.property.2⟩
  obtain ⟨δ⟩ := hEnd.2 p' q' h
  let f (x : {x : X | x.val ∈ sideSet U s}) : SidePart s X :=
    ⟨x.val.val,x.val.property,x.property⟩
  have hf : Continuous f := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  exact ⟨δ.map hf⟩

private theorem joined_path_point {x y : X} (γ : Path x y) (t : unitInterval) :
    Joined x (γ t) :=
  ⟨(γ.subpath 0 t).cast γ.source.symm rfl⟩

private theorem HighSideMotion.word_between_side_points {n : ℕ} {A : Fin n → MarkedPath X}
    (H : HighSideMotion s B) {p q : SidePart s X}
    (γ : Path (intoTail s X p) (intoTail s X q)) (hγ : ∀ t, γ t ∈ B) :
    RelativeWord A s γ := by
  let F : C(unitInterval × unitInterval, X) :=
    H.phase.comp ⟨fun z => (z.1,⟨γ z.2,hγ z.2⟩),
      continuous_fst.prodMk ((γ.continuous.comp continuous_snd).subtype_mk _)⟩
  have hγp : (γ 0).val ∈ sideSet U s := by rw [γ.source]; exact p.property.2
  have hγq : (γ 1).val ∈ sideSet U s := by rw [γ.target]; exact q.property.2
  have hLeft (t : unitInterval) : F (t,0) = intoTail s X p :=
    (H.fix t ⟨γ 0,hγ 0⟩ hγp).trans γ.source
  have hRight (t : unitInterval) : F (t,1) = intoTail s X q :=
    (H.fix t ⟨γ 1,hγ 1⟩ hγq).trans γ.target
  let φ (t : unitInterval) : SidePart s X := H.foot ⟨γ t,hγ t⟩
  have hφ : Continuous φ := (continuous_subtype_val.comp (H.phase.continuous.comp
    (continuous_const.prodMk (γ.continuous.subtype_mk _)))).subtype_mk _
  let δ : Path p q :=
    ⟨⟨φ,hφ⟩,Subtype.ext (congrArg (fun x : X => x.val) (hLeft 1)),
      Subtype.ext (congrArg (fun x : X => x.val) (hRight 1))⟩
  have h := square_boundary_homotopic γ (δ.map (intoTail s X).continuous)
    (Path.refl _) (Path.refl _) F (fun t => H.zero ⟨γ t,hγ t⟩) (fun _ => rfl) hLeft hRight
  exact .hom (.ofSide δ) ((Path.Homotopic.refl_trans _).symm.trans
    (h.symm.trans (Path.Homotopic.trans_refl _)))

namespace CompactRelativeCover

theorem loops_of_marked_cover {n : ℕ} {A : Fin n → MarkedPath X}
    (hE : IsOpen E) (hPair : ∀ i j, D.pairMark H hInv i j ∈ range A)
    (hBase : ∀ i, D.baseMark H hEB hInv i ∈ range A)
    (p : SidePart s X) (γ : Path (intoTail s X p) (intoTail s X p)) :
    RelativeWord A s γ := by
  classical
  by_cases hHit : ∃ i t, γ t ∈ D.patch i
  · obtain ⟨i,t,ht⟩ := hHit
    let a := D.centerAnchor H hInv i
    let q := a.foot
    obtain ⟨β⟩ : Nonempty (Path p q) := sidePath_of_joined hInv
      ((joined_path_point γ t).trans (show Joined (γ t) (intoTail s X q) from
        ⟨((D.localRead i ht).symm).trans a.walk.symm⟩))
    let βX := β.map (intoTail s X).continuous
    let γq := βX.symm.trans (γ.trans βX)
    have hCover : ⋃ j, D.state j = univ := by
      refine eq_univ_of_forall fun x => ?_
      obtain ⟨j,hj⟩ := D.state_covers x
      exact mem_iUnion.mpr ⟨j,hj⟩
    have hγq := word_of_open_segments (A := A) (D.state_open hE) hCover
      (D.chosenAnchor H hEB hInv) (fun j _ _ p hp => D.chosen_segment H hEB hInv hPair j p hp) γq
    have hq : RelativeWord A s (anchoredPath (SideAnchor.atSide q)
        (D.chosenAnchor H hEB hInv (intoTail s X q)) (Path.refl _)) :=
      relativeWord_of_mark_mem _ (hBase i)
    have hQ : RelativeWord A s γq :=
      anchoredWord_to_side (anchoredWord_change_anchors hq (anchoredWord_reverse_refl hq) hγq)
    have hC := RelativeWord.concat (RelativeWord.concat (RelativeWord.ofSide (A := A) β) hQ)
      (RelativeWord.reverse (RelativeWord.ofSide (A := A) β))
    apply RelativeWord.hom hC
    apply Path.Homotopic.Quotient.eq.mp
    simp only [γq,mk_trans,mk_symm,trans_assoc]
    change (qmk βX).trans ((qmk βX).symm.trans
      ((qmk γ).trans ((qmk βX).trans (qmk βX).symm))) = qmk γ
    rw [Path.Homotopic.Quotient.trans_symm,trans_refl,← trans_assoc,
      Path.Homotopic.Quotient.trans_symm,refl_trans]
  · apply H.word_between_side_points γ
    intro t
    by_contra ht
    have htE : γ t ∉ E := fun h => ht (hEB h)
    obtain ⟨i,hi⟩ := mem_iUnion.mp (D.covers htE)
    exact hHit ⟨i,t,hi⟩

private def sideOfBool (b : Bool) : Side := if b then .top else .bottom

private def boolOfSide (s : Side) : Bool := match s with
  | .bottom => false
  | .top => true

private theorem sideOfBool_boolOfSide (s : Side) : sideOfBool (boolOfSide s) = s := by
  cases s <;> rfl

include D hEB hInv in
/-- Pair changes and changes at the finitely many base points give one finite
family of marked paths for both sides at once. -/
theorem loopPresentation_of_cover (motion : ∀ s : Side, HighSideMotion s B)
    (hE : IsOpen E) : Nonempty (LoopPresentation X) := by
  classical
  let J := Bool × ((Fin D.count × Fin D.count) ⊕ Fin D.count)
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let marks (a : J) : MarkedPath X := match a.2 with
    | .inl (i,j) => D.pairMark (motion (sideOfBool a.1)) hInv i j
    | .inr i => D.baseMark (motion (sideOfBool a.1)) hEB hInv i
  refine ⟨⟨Fintype.card J,fun i => marks (e.symm i),?_⟩⟩
  intro s p γ
  apply D.loops_of_marked_cover (motion s) hEB hInv hE _ _ p γ
  · intro i j
    refine ⟨e (boolOfSide s,.inl (i,j)),?_⟩
    dsimp only
    rw [e.symm_apply_apply]
    change D.pairMark (motion (sideOfBool (boolOfSide s))) hInv i j = D.pairMark (motion s) hInv i j
    rw [sideOfBool_boolOfSide]
  · intro i
    refine ⟨e (boolOfSide s,.inr i),?_⟩
    dsimp only
    rw [e.symm_apply_apply]
    change D.baseMark (motion (sideOfBool (boolOfSide s))) hEB hInv i = D.baseMark (motion s) hEB hInv i
    rw [sideOfBool_boolOfSide]

end CompactRelativeCover

theorem finiteLoopPresentationLeaf_holds (R : OriginalRealization U) :
    FiniteLoopPresentationLeaf R := by
  classical
  refine ⟨1,le_rfl,?_⟩
  intro m n hn X N hX hInv hDeep h hHigh
  obtain ⟨D⟩ := actual_compactRelativeCover R h N
  let H (s : Side) := (actual_highSideMotion R h hHigh s).some
  exact D.loopPresentation_of_cover
    (subset_closure.trans (closure_deepOpen_subset_highOpen R h X))
    (hInv.2.1 le_rfl) H (deepOpen_isOpen R h X)

end Poincare4D.H1.Handle.I3C
