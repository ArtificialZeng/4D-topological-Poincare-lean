import RGAStatements
import PlacementProjectionR3
import PlacementSanityR3

/-!
# R4 Retained-Geometry Sanity & Projection Theorems

Proves for ARBITRARY `D : SBDefiningData T` (unconditionally):
1. `isOpen_offLimit_general`: the explicit R4 regular locus `(D.q '' D.limitSet)ᶜ` is open in `D.K`.
2. `retained_subset_offLimit_general`: `D.Retained ⊆ (D.q '' D.limitSet)ᶜ`.
3. For any `R : RetainedGeometryR4 D`: `R.regular` is open in `D.K`, contains `D.Retained`,
   and is contained in the old intrinsic half-space locus of `D.K`.
4. All R3 projection and sanity theorems (`closedEmbedding`, `retained_not_compact`,
   `retained_interior`, `root_not_stage_frontier`, `no_finiteStage_retained`,
   `no_surjective_K_map`, `chart_has_finite_origin`, `finite_chart_agrees`,
   `ControlledSBPlacementR4.toPlacement`, `projection_root`) survive verbatim under R4.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.PlacementContractR4
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open GlobalSelfPlumbing DifferentialGeometry.Topology ThreadingContract
open PlacementContractR3
  (FullHandle Stage rootMark RootTorus OpenTorus fullParameter rootOpen
   physicalBoundary GeometricTower SBDefiningData AdmissibleCollar
   RawStageComparison FrameAgreement)

section GeneralOffLimit
variable {T : LevelTree} (D : SBDefiningData T)

/-- `D.limitSet` is closed in the compact Hausdorff handle `FullHandle T`. -/
theorem isClosed_limitSet_general : IsClosed D.limitSet :=
  isClosed_iInter fun n => isClosed_iUnion_of_finite fun v => (D.compact n v).isClosed

/-- Every relation pair either lies inside `D.limitSet` together or is equal,
so `D.limitSet` is saturated under `D.relation`. -/
theorem mem_limitSet_of_relation {x y : FullHandle T} (h : D.relation x y) :
    x ∈ D.limitSet ↔ y ∈ D.limitSet := by
  rcases h with rfl | hreg
  · rfl
  · have hx : x ∈ D.limitSet := mem_iInter.mpr fun n =>
      let ⟨v, hv, _⟩ := hreg n; mem_iUnion.mpr ⟨v, hv⟩
    have hy : y ∈ D.limitSet := mem_iInter.mpr fun n =>
      let ⟨v, _, hv⟩ := hreg n; mem_iUnion.mpr ⟨v, hv⟩
    exact ⟨fun _ => hy, fun _ => hx⟩

theorem mem_limitSet_of_q_eq {x y : FullHandle T} (h : D.q x = D.q y) :
    x ∈ D.limitSet ↔ y ∈ D.limitSet := by
  have he : Relation.EqvGen D.relation x y := Quot.eqvGen_exact h
  clear h
  induction he with
  | rel _ _ hr => exact mem_limitSet_of_relation D hr
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem preimage_q_image_limitSet : D.q ⁻¹' (D.q '' D.limitSet) = D.limitSet := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact (mem_limitSet_of_q_eq D hxy).mp hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem isClosed_q_image_limitSet : IsClosed (D.q '' D.limitSet) := by
  apply (isQuotientMap_quot_mk (r := D.relation)).isCoinducing.isClosed_preimage.mp
  change IsClosed (D.q ⁻¹' (D.q '' D.limitSet))
  rw [preimage_q_image_limitSet]
  exact isClosed_limitSet_general D

/-- T4 core sanity: the explicit R4 regular locus `(D.q '' D.limitSet)ᶜ` is open in `D.K`
for EVERY `D : SBDefiningData T`. -/
theorem isOpen_offLimit_general : IsOpen ((D.q '' D.limitSet)ᶜ) :=
  (isClosed_q_image_limitSet D).isOpen_compl

/-- T4 core sanity: `D.Retained` is contained in the explicit R4 regular locus for EVERY `D`. -/
theorem retained_subset_offLimit_general : D.Retained ⊆ (D.q '' D.limitSet)ᶜ := by
  intro y hy
  rintro ⟨x, hx, rfl⟩
  exact hy ⟨x, Or.inr hx, rfl⟩

end GeneralOffLimit

section RetainedGeometryR4Sanity
variable {T : LevelTree} {D : SBDefiningData T} (R : RetainedGeometryR4 D)

theorem RetainedGeometryR4.isOpen_regular : IsOpen R.regular := by
  rw [R.regular_eq]
  exact isOpen_offLimit_general D

theorem RetainedGeometryR4.retained_subset_regular : D.Retained ⊆ R.regular := by
  rw [R.regular_eq]
  exact retained_subset_offLimit_general D

private def sampleOpenTorus (n : ℕ) : OpenTorus n :=
  let r := FiniteKinkPorts.outerRadius n
  let hr := FiniteKinkPorts.outerRadius_pos n
  (⟨(r : ℂ), mem_sphere_zero_iff_norm.mpr (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr])⟩,
   ⟨0, mem_ball_self (by norm_num [normalRadius])⟩)

theorem RetainedGeometryR4.nonempty_regular : Nonempty R.regular :=
  let a := sampleOpenTorus (CoreCassonTarget.rootKinks T)
  ⟨⟨D.openAttaching a, R.retained_regular ⟨D.openAttaching a, R.attaching_mem a⟩⟩⟩

/-- Every point of `R.regular` admits an open 4D half-space chart in `D.K`, so the R4 explicit
regular locus is always a subset of the old R3 intrinsic half-space locus. -/
theorem RetainedGeometryR4.regular_subset_intrinsic :
    R.regular ⊆ {x : D.K | ∃ c : OpenPartialHomeomorph (EuclideanHalfSpace 4) D.K, x ∈ c.target} := by
  intro y hy
  let : Nonempty R.regular := R.nonempty_regular
  let : ChartedSpace (EuclideanHalfSpace 4) R.regular := R.regularCharts
  let z : R.regular := ⟨y, hy⟩
  let e : OpenPartialHomeomorph (EuclideanHalfSpace 4) R.regular :=
    (chartAt (EuclideanHalfSpace 4) z).symm
  let j : OpenPartialHomeomorph R.regular D.K :=
    R.isOpen_regular.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
  let c : OpenPartialHomeomorph (EuclideanHalfSpace 4) D.K := e.trans j
  let p : EuclideanHalfSpace 4 := chartAt (EuclideanHalfSpace 4) z z
  have hz : z ∈ (chartAt (EuclideanHalfSpace 4) z).source := mem_chart_source _ z
  have hp_e : p ∈ e.source := (chartAt (EuclideanHalfSpace 4) z).map_source hz
  have hp_c : p ∈ c.source := by
    refine ⟨hp_e, ?_⟩
    change e p ∈ j.source
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]
    trivial
  refine ⟨c, ?_⟩
  have hmem := c.map_source hp_c
  have hval : c p = y := by
    change j (e p) = y
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply]
    change ((chartAt (EuclideanHalfSpace 4) z).symm (chartAt (EuclideanHalfSpace 4) z z)).val = y
    rw [(chartAt (EuclideanHalfSpace 4) z).left_inv hz]
  rwa [hval] at hmem

theorem RetainedGeometryR4.chart_has_finite_origin
    (r : OpenPartialHomeomorph D.Retained (EuclideanHalfSpace 4))
    (hr : r ∈ R.charts.atlas) : ∃ n c, r = (R.finiteCharts n c).symm := by
  rw [R.atlas_eq] at hr
  obtain ⟨n, c, hc⟩ := mem_iUnion.mp hr
  exact ⟨n, c, hc.symm⟩

theorem RetainedGeometryR4.finite_chart_agrees (n : ℕ) (c : D.FiniteChart n)
    (p : EuclideanHalfSpace 4) (hp : p ∈ c.val.target)
    (hm : D.stableFinitePoint n (c.val.symm p)) :
    (R.finiteCharts n c p).val = D.finitePoint n (c.val.symm p) :=
  R.value_eq n c p (by rw [R.source_eq]; exact ⟨hp, hm⟩)

end RetainedGeometryR4Sanity

section SourcePlacementR4Sanity
variable {Q : LevelTree} {G : GeometricTower Q 5}

theorem SourcePlacementR4.closedEmbedding (S : SourcePlacementR4 G) :
    IsClosedEmbedding S.intoTower :=
  S.intoTower.continuous.isClosedEmbedding S.embedding.injective

theorem SourcePlacementR4.retained_not_compact (S : SourcePlacementR4 G) :
    ¬ CompactSpace S.defining.Retained := by
  intro h
  let _ := h
  let _ := S.geometry.hausdorff
  have hc : IsCompact (range (Subtype.val : S.defining.Retained → S.defining.K)) :=
    isCompact_range continuous_subtype_val
  have hr : range (Subtype.val : S.defining.Retained → S.defining.K) = univ :=
    hc.isClosed.closure_eq.symm.trans S.geometry.dense.closure_range
  have hm : S.defining.q S.geometry.endPoint.val ∈
      range (Subtype.val : S.defining.Retained → S.defining.K) := by rw [hr]; trivial
  obtain ⟨x, hx⟩ := hm
  exact (hx ▸ x.property) ⟨S.geometry.endPoint.val, Or.inr S.geometry.endPoint.property, rfl⟩

theorem SourcePlacementR4.retained_interior (S : SourcePlacementR4 G) (x : S.defining.Retained) :
    S.intoTower x.val ∈ interior (range S.intoTower) := by
  classical
  by_contra hi
  have hf : S.intoTower x.val ∈ frontier (range S.intoTower) := by
    rw [frontier, S.closedEmbedding.isClosed_range.closure_eq]
    exact ⟨mem_range_self _, hi⟩
  rw [S.stage_frontier] at hf
  obtain ⟨z, hz, he⟩ := hf
  exact x.property (S.embedding.injective he ▸ hz)

theorem SourcePlacementR4.root_not_stage_frontier (S : SourcePlacementR4 G)
    (a : OpenTorus (CoreCassonTarget.rootKinks S.tree)) :
    S.intoTower (S.defining.openAttaching a) ∉ frontier (range S.intoTower) := by
  intro hf
  exact hf.2 (S.retained_interior ⟨_, S.geometry.attaching_mem a⟩)

theorem SourcePlacementR4.no_finiteStage_retained (S : SourcePlacementR4 G) (T : LevelTree) (m : ℕ)
    (e : Stage T m ≃ₜ S.defining.Retained) : False :=
  S.retained_not_compact e.compactSpace

theorem SourcePlacementR4.no_surjective_K_map (S : SourcePlacementR4 G) :
    ¬ Function.Surjective S.intoTower := by
  intro hs
  have hp : S.defining.q S.geometry.endPoint.val ∈ S.defining.positiveFrontier :=
    ⟨S.geometry.endPoint.val, Or.inr S.geometry.endPoint.property, rfl⟩
  have hf : S.intoTower (S.defining.q S.geometry.endPoint.val) ∈ frontier (range S.intoTower) := by
    rw [S.stage_frontier]
    exact ⟨_, hp, rfl⟩
  rw [hs.range_eq, frontier_univ] at hf
  exact hf

/-- Negative guard: R4 cannot be silently cast into R3 without `IntrinsicRegularMatchesOffLimit`. -/
example {T : LevelTree} {D : SBDefiningData T} (R : RetainedGeometryR4 D) : True := by
  have _ := R.regular_eq
  fail_if_success
    have _R3 : PlacementContractR3.RetainedGeometry D :=
      { hausdorff := R.hausdorff, dense := R.dense, endPoint := R.endPoint,
        attaching_mem := R.attaching_mem, finiteCharts := R.finiteCharts,
        source_eq := R.source_eq, value_eq := R.value_eq, charts := R.charts,
        atlas_eq := R.atlas_eq, manifold := R.manifold, regular := R.regular,
        regular_eq := R.regular_eq, retained_regular := R.retained_regular,
        regularCharts := R.regularCharts, regularManifold := R.regularManifold,
        regular_chart_eq := R.regular_chart_eq, retained_smooth := R.retained_smooth }
  trivial

section RawProjection
variable {N : Type} [TopologicalSpace N] {F : FramedTower N Q}
  {C : AdmissibleCollar Q F.cut}

def ControlledSBPlacementR4.toPlacement (P : ControlledSBPlacementR4 G C)
    (B : RawStageComparison Q) (hf : FrameAgreement F B C) :
    OpenCassonPlacement F P.source.defining.Retained where
  intoTower := (⟨B.e, B.e.continuous⟩ : C(_, _)).comp
    (P.source.intoTower.comp ⟨Subtype.val, continuous_subtype_val⟩)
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
    rw [P.lift.restrict_eq, P.lift.closed_eq]
    exact hf x

theorem ControlledSBPlacementR4.projection_root (P : ControlledSBPlacementR4 G C)
    (B : RawStageComparison Q) (hf : FrameAgreement F B C)
    (a : CoreCassonTarget.OpenAttachingRegion Q) :
    (P.toPlacement B hf).intoTower ((P.toPlacement B hf).attaching a) = rootOpenIn Q a := by
  change B.e (P.source.intoTower (P.lift.collar (PlacementContract.rootInCollar F a)).val) = _
  rw [P.lift.root_eq a (PlacementContract.rootInCollar F a) rfl]
  exact B.root_eq (fullParameter _ a)

end RawProjection
end SourcePlacementR4Sanity
end Poincare4D.PlacementContractR4
