import RGXStatements

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.PlacementContractR4
open FiniteBranchingPlumbingTower (LevelTree)
open GlobalSelfPlumbing ThreadingContract PlacementContractR3

theorem offLimit_isOpen {T : LevelTree} (D : SBDefiningData T) :
    IsOpen ((D.q '' D.limitSet)ᶜ) := by
  have hs : IsClosed D.limitSet :=
    isClosed_iInter fun n =>
      (isCompact_iUnion fun v => D.compact n v).isClosed
  let f : D.K → Prop := Quot.lift (fun x => x ∈ D.limitSet) (by
    intro x y h
    apply propext
    rcases h with h | h
    · rw [h]
    · suffices hx : x ∈ D.limitSet ∧ y ∈ D.limitSet from
        ⟨fun _ => hx.2, fun _ => hx.1⟩
      constructor <;> apply mem_iInter.mpr <;> intro n <;> obtain ⟨v,hx,hy⟩ := h n
      · exact mem_iUnion.mpr ⟨v,hx⟩
      · exact mem_iUnion.mpr ⟨v,hy⟩)
  have hf : D.q ⁻¹' (D.q '' D.limitSet) = D.limitSet := by
    ext x
    constructor
    · rintro ⟨y, hy, he⟩
      exact show f (D.q x) from he ▸ (show f (D.q y) from hy)
    · intro hx
      exact mem_image_of_mem D.q hx
  apply (isQuotientMap_quot_mk (r := D.relation)).isCoinducing.isOpen_preimage.mp
  change IsOpen (D.q ⁻¹' (D.q '' D.limitSet)ᶜ)
  rw [preimage_compl, hf]
  exact hs.isOpen_compl

theorem retained_subset_offLimit {T : LevelTree} (D : SBDefiningData T) :
    D.Retained ⊆ (D.q '' D.limitSet)ᶜ := by
  rintro x hx ⟨y, hy, rfl⟩
  exact hx ⟨y, Or.inr hy, rfl⟩

theorem RetainedGeometryR4.isOpen_regular {T : LevelTree} {D : SBDefiningData T}
    (R : RetainedGeometryR4 D) : IsOpen R.regular := by
  rw [R.regular_eq]
  exact offLimit_isOpen D

theorem RetainedGeometryR4.retained_subset_regular {T : LevelTree} {D : SBDefiningData T}
    (R : RetainedGeometryR4 D) : D.Retained ⊆ R.regular := by
  rw [R.regular_eq]
  exact retained_subset_offLimit D

variable {Q : LevelTree} {G : GeometricTower Q 5}

theorem SourcePlacementR4.closedEmbedding (S : SourcePlacementR4 G) : IsClosedEmbedding S.intoTower :=
  S.intoTower.continuous.isClosedEmbedding S.embedding.injective

theorem SourcePlacementR4.retained_not_compact (S : SourcePlacementR4 G) : ¬ CompactSpace S.defining.Retained := by
  intro h
  let _ := h
  let _ := S.geometry.hausdorff
  have hc : IsCompact (range (Subtype.val : S.defining.Retained → S.defining.K)) := isCompact_range continuous_subtype_val
  have hr : range (Subtype.val : S.defining.Retained → S.defining.K) = univ :=
    hc.isClosed.closure_eq.symm.trans S.geometry.dense.closure_range
  have hm : S.defining.q S.geometry.endPoint.val ∈ range (Subtype.val : S.defining.Retained → S.defining.K) := by
    rw [hr]; trivial
  obtain ⟨x,hx⟩ := hm
  exact (hx ▸ x.property) ⟨S.geometry.endPoint.val,Or.inr S.geometry.endPoint.property,rfl⟩

section RawProjection
variable {N : Type} [TopologicalSpace N] {F : FramedTower N Q}
  {C : AdmissibleCollar Q F.cut}

def ControlledSBPlacementR4.toPlacement (P : ControlledSBPlacementR4 G C)
    (B : RawStageComparison Q) (hf : FrameAgreement F B C) :
    OpenCassonPlacement F P.source.defining.Retained where
  intoTower := (⟨B.e,B.e.continuous⟩ : C(_, _)).comp (P.source.intoTower.comp ⟨Subtype.val,continuous_subtype_val⟩)
  embedding := B.e.isEmbedding.comp (P.source.embedding.comp IsEmbedding.subtypeVal)
  attaching := P.lift.collar.comp (PlacementContract.rootInCollar F)
  attaching_embedding := P.lift.embedding.comp (PlacementContract.rootInCollar_embedding F)
  collar := P.lift.collar
  collar_embedding := P.lift.embedding
  collar_root := by
    intro a x hx
    have he : x = PlacementContract.rootInCollar F a := Subtype.ext hx
    rw [he]
    rfl
  frame_eq := by
    intro x
    change F.tower.e (B.e (P.source.intoTower (P.lift.collar x).val)) = F.frame x
    rw [P.lift.restrict_eq,P.lift.closed_eq]
    exact hf x

theorem ControlledSBPlacementR4.projection_root (P : ControlledSBPlacementR4 G C)
    (B : RawStageComparison Q) (hf : FrameAgreement F B C)
    (a : CoreCassonTarget.OpenAttachingRegion Q) :
    (P.toPlacement B hf).intoTower ((P.toPlacement B hf).attaching a) = rootOpenIn Q a := by
  change B.e (P.source.intoTower (P.lift.collar (PlacementContract.rootInCollar F a)).val) = _
  rw [P.lift.root_eq a (PlacementContract.rootInCollar F a) rfl]
  exact B.root_eq (fullParameter _ a)
end RawProjection

theorem SourcePlacementR4.retained_interior (S : SourcePlacementR4 G) (x : S.defining.Retained) :
    S.intoTower x.val ∈ interior (range S.intoTower) := by
  classical
  by_contra hi
  have hf : S.intoTower x.val ∈ frontier (range S.intoTower) := by
    rw [frontier,S.closedEmbedding.isClosed_range.closure_eq]
    exact ⟨mem_range_self _,hi⟩
  rw [S.stage_frontier] at hf
  obtain ⟨z,hz,he⟩ := hf
  exact x.property (S.embedding.injective he ▸ hz)

theorem SourcePlacementR4.root_not_stage_frontier (S : SourcePlacementR4 G)
    (a : OpenTorus (CoreCassonTarget.rootKinks S.tree)) :
    S.intoTower (S.defining.openAttaching a) ∉ frontier (range S.intoTower) := by
  intro hf
  exact hf.2 (S.retained_interior ⟨_,S.geometry.attaching_mem a⟩)

theorem SourcePlacementR4.no_finiteStage_retained (S : SourcePlacementR4 G) (T : LevelTree) (m : ℕ)
    (e : Stage T m ≃ₜ S.defining.Retained) : False :=
  S.retained_not_compact (e.compactSpace)

theorem SourcePlacementR4.no_surjective_K_map (S : SourcePlacementR4 G) : ¬ Function.Surjective S.intoTower := by
  intro hs
  have hp : S.defining.q S.geometry.endPoint.val ∈ S.defining.positiveFrontier :=
    ⟨S.geometry.endPoint.val,Or.inr S.geometry.endPoint.property,rfl⟩
  have hf : S.intoTower (S.defining.q S.geometry.endPoint.val) ∈ frontier (range S.intoTower) := by
    rw [S.stage_frontier]
    exact ⟨_,hp,rfl⟩
  rw [hs.range_eq,frontier_univ] at hf
  exact hf

/-- The same necessary condition follows independently from any lift. -/
theorem CollarLiftR4.lift_boundary_condition {cut : ℝ} {C : AdmissibleCollar Q cut}
    {S : SourcePlacementR4 G} (L : CollarLiftR4 C S) (z : ClosedCollar Q C.closedCut)
    (hz : C.closedFrame z ∈ physicalBoundary Q 5) : C.closedFrame z ∈ range (rootMark Q 5) := by
  have hm : C.closedFrame z ∈ range S.intoTower ∩ physicalBoundary Q 5 :=
    ⟨⟨L.closedCollar z,L.closed_eq z⟩,hz⟩
  rwa [S.boundary_meet] at hm

/-- Every selected retained chart has a certified finite-stage provenance. -/
theorem RetainedGeometryR4.chart_has_finite_origin {T : LevelTree} {D : SBDefiningData T}
    (R : RetainedGeometryR4 D) (r : OpenPartialHomeomorph D.Retained (EuclideanHalfSpace 4))
    (hr : r ∈ R.charts.atlas) : ∃ n c, r = (R.finiteCharts n c).symm := by
  rw [R.atlas_eq] at hr
  obtain ⟨n,c,hc⟩ := mem_iUnion.mp hr
  exact ⟨n,c,hc.symm⟩

theorem RetainedGeometryR4.finite_chart_agrees {T : LevelTree} {D : SBDefiningData T}
    (R : RetainedGeometryR4 D) (n : ℕ) (c : D.FiniteChart n) (p : EuclideanHalfSpace 4)
    (hp : p ∈ c.val.target) (hm : D.stableFinitePoint n (c.val.symm p)) :
    (R.finiteCharts n c p).val = D.finitePoint n (c.val.symm p) :=
  R.value_eq n c p (by rw [R.source_eq]; exact ⟨hp,hm⟩)

end Poincare4D.PlacementContractR4
