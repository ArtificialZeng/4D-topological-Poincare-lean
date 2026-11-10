import ControlledSBPlacementTarget

/-! Elementary conditional projection and separation ONLY. No placement exists
by virtue of these results; the unproved target remains a definition. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.PlacementContract
open FiniteBranchingPlumbingTower Consumers GlobalSelfPlumbing ThreadingContract
variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 4) N]
  {Q : LevelTree} {F : FramedTower N Q} {G : SixStageGeometry F}

omit [ChartedSpace (EuclideanHalfSpace 4) N] in
theorem rootCut (F : FramedTower N Q) (a : CoreCassonTarget.OpenAttachingRegion Q) :
    F.cut < ‖(a.1 : ℂ)‖ := by
  rw [mem_sphere_zero_iff_norm.mp a.1.property]
  exact F.cut_lt

def rootInCollar (F : FramedTower N Q) :
    C(CoreCassonTarget.OpenAttachingRegion Q,OpenCollar Q F.cut) :=
  ⟨fun a => ⟨CoreCassonTarget.standardAttachingMap Q a,rootCut F a⟩,
    (CoreCassonTarget.standardAttachingMap Q).continuous.subtype_mk _⟩

omit [ChartedSpace (EuclideanHalfSpace 4) N] in
theorem rootInCollar_embedding (F : FramedTower N Q) : IsEmbedding (rootInCollar F) := by
  let g : C(OpenCollar Q F.cut,ℂ × ℂ) :=
    ⟨fun x => ((x.val.1 : ℂ),(x.val.2 : ℂ)), by fun_prop⟩
  apply IsEmbedding.of_comp (rootInCollar F).continuous g.continuous
  change IsEmbedding (fun a : CoreCassonTarget.OpenAttachingRegion Q =>
    ((a.1 : ℂ),(a.2 : ℂ)))
  exact IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal

theorem SBDefiningData.compactK {T : LevelTree} (D : SBDefiningData T) : CompactSpace D.K :=
  inferInstance

/-- The actual K embedding is closed because the native quotient is compact. -/
theorem ControlledSBPlacement.closedEmbedding (P : ControlledSBPlacement G) :
    IsClosedEmbedding P.intoTower :=
  P.intoTower.continuous.isClosedEmbedding P.embedding.injective

/-- Restricts the SAME K embedding and SAME selected collar to the retained CH.
No OpenCassonPlacement, handle chart or standardization is assumed as a field. -/
def ControlledSBPlacement.toPlacement (P : ControlledSBPlacement G) :
    OpenCassonPlacement F P.defining.Retained where
  intoTower := P.intoTower.comp ⟨Subtype.val,continuous_subtype_val⟩
  embedding := P.embedding.comp IsEmbedding.subtypeVal
  attaching := P.collar.comp (rootInCollar F)
  attaching_embedding := P.collar_embedding.comp (rootInCollar_embedding F)
  collar := P.collar
  collar_embedding := P.collar_embedding
  collar_root := by
    intro a x hx
    have he : x = rootInCollar F a := Subtype.ext hx
    rw [he]
    rfl
  frame_eq := P.collar_frame

theorem ControlledSBPlacement.toPlacement_intoTower (P : ControlledSBPlacement G)
    (x : P.defining.Retained) : P.toPlacement.intoTower x = P.intoTower x.val := rfl

theorem ControlledSBPlacement.toPlacement_attaching_model (P : ControlledSBPlacement G)
    (a : CoreCassonTarget.OpenAttachingRegion Q) :
    P.toPlacement.attaching a = P.retainedGeometry.model
      (CoreCassonTarget.attachingMap P.tree (P.root.openMap a)) := by
  apply Subtype.ext
  exact (P.collar_root a (rootInCollar F a) rfl).trans
    (P.retainedGeometry.model_root (P.root.openMap a)).symm

/-- Dense retained locus with an excluded genuine end is noncompact in the
Hausdorff S-B quotient. This is independent of Casson standardness. -/
theorem ControlledSBPlacement.retained_not_compact (P : ControlledSBPlacement G) :
    ¬ CompactSpace P.defining.Retained := by
  intro h
  let _ := h
  let _ := P.retainedGeometry.hausdorff
  have hc : IsCompact (range (Subtype.val : P.defining.Retained → P.defining.K)) :=
    isCompact_range continuous_subtype_val
  have hd : closure (range (Subtype.val : P.defining.Retained → P.defining.K)) = univ :=
    P.retainedGeometry.retained_dense.closure_range
  have hr : range (Subtype.val : P.defining.Retained → P.defining.K) = univ :=
    hc.isClosed.closure_eq.symm.trans hd
  have hm : P.defining.q P.retainedGeometry.endPoint.val ∈
      range (Subtype.val : P.defining.Retained → P.defining.K) := by rw [hr]; trivial
  obtain ⟨z,hz⟩ := hm
  have hp : P.defining.q P.retainedGeometry.endPoint.val ∈ P.defining.positiveFrontier :=
    ⟨P.retainedGeometry.endPoint.val,Or.inr P.retainedGeometry.endPoint.property,rfl⟩
  exact (hz ▸ z.property) hp

/-- In particular the finite stage itself cannot be the retained Casson space. -/
theorem ControlledSBPlacement.no_finiteStage_retained (P : ControlledSBPlacement G)
    (e : Stage Q 5 ≃ₜ P.defining.Retained) : False :=
  P.retained_not_compact e.compactSpace

/-- The old ModelTowerStandard witness is a compact handle. Even with that
witness supplied, identifying its domain with the retained CH is impossible. -/
theorem ControlledSBPlacement.no_compactHandle_substitute (P : ControlledSBPlacement G)
    (_h : ModelTowerStandard Q 5)
    (e : FullHandle Q ≃ₜ P.defining.Retained) : False :=
  P.retained_not_compact e.compactSpace

/-- Compiled type-level check, not a logical nonimplication theorem. The old
finite witness does not itself fill the new output record. Missing fields
include retainedGeometry and intoTower on K, frontier_boundary/four_spines. -/
theorem modelTowerStandard_not_record_cast (_h : ModelTowerStandard Q 5) : True := by
  fail_if_success
    have _p : Nonempty (ControlledSBPlacement G) := _h
  trivial

end Poincare4D.PlacementContract
end
