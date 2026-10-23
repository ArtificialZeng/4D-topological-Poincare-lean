import CorrectedBoundaryTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualCorrectedAttachmentBoundary
open Set Metric Topology Function DifferentialGeometry.Topology GlobalSelfPlumbing
open CoreFramedTubeBridge ActualParentPortCollar ActualStageSpineRelativeCollapse
variable {n : ℕ} (sign : Fin n → Bool) (count : Fin n → ℕ)
  (childSign : ∀ k, Fin (count k) → Bool)

theorem corrected_removed_eq_raw :
    correctedChildMark childSign '' traceInterior count =
      FiniteKinkMarkedAttachment.childMark childSign ''
        FiniteKinkAttachmentAtlas.traceInterior count := by
  ext b
  constructor
  · rintro ⟨a,ha,rfl⟩
    refine ⟨⟨a.1,FiniteCorrectedOuterMark.markingTwist (childSign a.1) a.2⟩,?_,rfl⟩
    change ‖((FiniteCorrectedOuterMark.markingTwist (childSign a.1) a.2).2:Plane)‖<normalRadius
    rw [FiniteCorrectedOuterMark.markingTwist_norm]
    exact ha
  · rintro ⟨a,ha,rfl⟩
    let t := FiniteCorrectedOuterMark.markingTwist (childSign a.1)
    refine ⟨⟨a.1,t.symm a.2⟩,?_,?_⟩
    · change ‖((t.symm a.2).2:Plane)‖<normalRadius
      have h := FiniteCorrectedOuterMark.markingTwist_norm (childSign a.1) (t.symm a.2)
      change ‖((t (t.symm a.2)).2:Plane)‖=‖((t.symm a.2).2:Plane)‖ at h
      rw [t.apply_symm_apply] at h
      exact h ▸ ha
    · change (⟨a.1,FiniteKinkPlumbing.outerMark (childSign a.1) (t (t.symm a.2))⟩ : Children count childSign)=_
      rw [t.apply_symm_apply]
      rfl

theorem keptChildren_eq_raw : keptChildren count childSign =
    FiniteKinkAttachmentAtlas.keptChildren count childSign := by
  unfold keptChildren FiniteKinkAttachmentAtlas.keptChildren
  rw [corrected_removed_eq_raw]
  rfl

include sign in
theorem isClosed_keptChildren : IsClosed (keptChildren count childSign) := by
  rw [keptChildren_eq_raw]
  have hpre :
      adjunctionCell (FiniteKinkMarkedAttachment.childMark childSign)
        (FiniteKinkMarkedAttachment.parentMark (FiniteKinkActualChildren.attachMap sign count)) ⁻¹'
          FiniteKinkAttachmentAtlas.physicalBoundary sign count childSign =
            FiniteKinkAttachmentAtlas.keptChildren count childSign := by
    ext b
    exact FiniteKinkAttachmentAtlas.cell_mem_physicalBoundary_iff sign count childSign b
  rw [←hpre]
  exact (FiniteKinkAttachmentAtlas.isClosed_physicalBoundary sign count childSign).preimage
    (continuous_adjunctionCell _ _)

def boundaryMark (m : ℕ) (k : Fin n) :
    C(FiniteKinkPorts.OuterTorus m,FiniteKinkBoundary.BoundarySpace sign) :=
  ⟨fun a => ⟨explicitAttachMap sign (fun _=>m) k a,
    explicitAttachMap_mem_boundary sign (fun _=>m) k a⟩,
    (explicitAttachMap sign (fun _=>m) k).continuous.subtype_mk _⟩

/-- Unlike openness in positiveBoundary alone, this uses the original FULL
physical-boundary chart; it therefore makes the retained parent subset closed. -/
theorem isOpen_boundaryMark_interior (m : ℕ) (k : Fin n) :
    IsOpen (boundaryMark sign m k '' {a | ‖(a.2:Plane)‖<normalRadius}) := by
  obtain ⟨R,hR,hs⟩ := exists_original_larger_radius sign k
  let δ := ExplicitFiniteGeneratorTubes.radius sign k
  let hδ := ExplicitFiniteGeneratorTubes.radius_pos sign k
  let T := FiniteOuterCoordinates.torusCoordinates m δ hδ
  let e := wideBoundaryChart sign k R hs
  have him : boundaryMark sign m k '' {a | ‖(a.2:Plane)‖<normalRadius} =
      e '' {p : TubeCoordinates R | ‖(p.2:Plane)‖<δ} := by
    ext b
    constructor
    · rintro ⟨a,ha,rfl⟩
      have hn : ‖((T a).2:Plane)‖<δ := (torus_normal_strict_iff m δ hδ a).mpr ha
      let p : TubeCoordinates R := ((T a).1,⟨(T a).2,mem_ball_zero_iff.mpr (hn.trans hR)⟩)
      refine ⟨p,hn,?_⟩
      apply Subtype.ext
      exact widePositiveChart_restrict sign k R hs hR (T a).1 (T a).2
    · rintro ⟨p,hp,rfl⟩
      let q : ExplicitFiniteGeneratorTubes.SolidTorus sign k :=
        (p.1,⟨p.2,mem_closedBall_zero_iff.mpr hp.le⟩)
      let a := T.symm q
      have hTa : T a=q := T.apply_symm_apply q
      have ha : ‖(a.2:Plane)‖<normalRadius :=
        (torus_normal_strict_iff m δ hδ a).mp (by rw [hTa]; exact hp)
      refine ⟨a,ha,?_⟩
      apply Subtype.ext
      change ExplicitFiniteGeneratorTubes.tube sign k (T a)=(e p).val
      rw [hTa]
      exact (widePositiveChart_restrict sign k R hs hR q.1 q.2).symm
  rw [him]
  exact (isOpenEmbedding_wideBoundaryChart sign k R hs).isOpenMap _
    (isOpen_lt (continuous_subtype_val.comp continuous_snd |>.norm) continuous_const)

theorem isOpen_removed_parent_in_boundary :
    IsOpen ((Subtype.val : FiniteKinkBoundary.BoundarySpace sign → _) ⁻¹'
      (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign count) '' traceInterior count)) := by
  have h : (Subtype.val : FiniteKinkBoundary.BoundarySpace sign → _) ⁻¹'
      (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign count) '' traceInterior count) =
      ⋃ k : Fin n, boundaryMark sign (count k) k '' {a | ‖(a.2:Plane)‖<normalRadius} := by
    ext b
    constructor
    · rintro ⟨⟨k,a⟩,ha,h⟩
      exact mem_iUnion.mpr ⟨k,⟨a,ha,Subtype.ext h⟩⟩
    · intro hb
      obtain ⟨k,a,ha,h⟩ := mem_iUnion.mp hb
      exact ⟨⟨k,a⟩,ha,congrArg Subtype.val h⟩
  rw [h]
  exact isOpen_iUnion fun k => isOpen_boundaryMark_interior sign (count k) k

theorem isClosed_keptParent : IsClosed (keptParent sign count) := by
  let O := (Subtype.val : FiniteKinkBoundary.BoundarySpace sign → _) ⁻¹'
    (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign count) '' traceInterior count)
  have h : keptParent sign count = (Subtype.val : FiniteKinkBoundary.BoundarySpace sign → _) '' Oᶜ := by
    ext x
    constructor
    · intro hx
      exact ⟨⟨x,hx.1⟩,hx.2,rfl⟩
    · rintro ⟨b,hb,rfl⟩
      exact ⟨b.2,hb⟩
  rw [h]
  exact (FiniteKinkBoundary.isClosed_boundarySet sign).isClosedEmbedding_subtypeVal.isClosedMap _
    (isOpen_removed_parent_in_boundary sign count).isClosed_compl

theorem injective_parentMark : Injective
    (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign count)) :=
  FiniteKinkMarkedAttachment.injective_parentMark _
    (fun k => (isClosedEmbedding_explicitAttachMap sign count k).injective)
    (disjoint_explicitAttachMaps sign count)

theorem childMark_mem_boundary (a : Trace count) :
    (correctedChildMark childSign a).2 ∈
      FiniteKinkBoundary.boundarySet (childSign (correctedChildMark childSign a).1) := by
  exact FiniteKinkAttachmentAtlas.childMark_mem_boundary count childSign
    ⟨a.1,FiniteCorrectedOuterMark.markingTwist (childSign a.1) a.2⟩

theorem childMark_mem_kept_iff (a : Trace count) :
    correctedChildMark childSign a ∈ keptChildren count childSign ↔ a ∈ traceEdge count :=
  (FiniteKinkAttachmentAtlas.mark_mem_kept_iff _ (injective_correctedChildMark childSign) _
    (childMark_mem_boundary count childSign) (traceInterior count) a).trans
      (FiniteKinkAttachmentAtlas.not_interior_iff_edge count a)

theorem parentMark_mem_kept_iff (a : Trace count) :
    FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign count) a ∈ keptParent sign count ↔
      a ∈ traceEdge count :=
  (FiniteKinkAttachmentAtlas.mark_mem_kept_iff _ (injective_parentMark sign count) _
    (fun a => explicitAttachMap_mem_boundary sign count a.1 a.2) (traceInterior count) a).trans
      (FiniteKinkAttachmentAtlas.not_interior_iff_edge count a)

end Poincare4D.ActualCorrectedAttachmentBoundary
