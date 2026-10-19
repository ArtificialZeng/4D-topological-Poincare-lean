import Poincare4D.FiniteAttachmentBoundary
import Poincare4D.FiniteAttachmentOffTrace

/-! A complete boundary-compatible H4 atlas on the literal finite-family
attachment with independently varying child kink counts. All representative
classes are covered; manifold and boundary statements are derived conclusions. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
open scoped Manifold
namespace Poincare4D.FiniteKinkAttachmentAtlas
open Set Metric Topology Function DifferentialGeometry.Topology GlobalSelfPlumbing
open HalfSpaceBoundaryRestriction ActualAttachmentAtlas
variable {n:ℕ} (sign:Fin n→Bool) (count:Fin n→ℕ) (childSign:∀k,Fin (count k)→Bool)

theorem exists_model_chart (q:Σk:Fin n,ActualPlumbingAttachment.Next (sign k) false) :
    ∃e:OpenPartialHomeomorph (Σk:Fin n,ActualPlumbingAttachment.Next (sign k) false) Model,
      q∈e.source ∧ Compatible e (modelPhysicalBoundary sign) := by
  let hg := @IsOpenEmbedding.sigmaMk (Fin n)
    (fun k=>ActualPlumbingAttachment.Next (sign k) false) (fun _=>inferInstance) q.1
  obtain ⟨e,he,hcomp⟩ := ActualAttachmentBoundary.exists_compatible_chart (sign q.1) false q.2
  refine ⟨e.lift_openEmbedding hg,?_,?_⟩
  · rw [OpenPartialHomeomorph.lift_openEmbedding_source]
    exact ⟨q.2,he,rfl⟩
  · intro z hz
    rw [OpenPartialHomeomorph.lift_openEmbedding_source] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
    exact hcomp y hy

def commonModelMap : CommonAdjunction sign count→Σk:Fin n,ActualPlumbingAttachment.Next (sign k) false :=
  oldModelHomeomorph sign count ∘ commonOldMap sign count
theorem isOpenEmbedding_commonModelMap : IsOpenEmbedding (commonModelMap sign count) :=
  (oldModelHomeomorph sign count).isOpenEmbedding.comp (isOpenEmbedding_commonOldMap sign count)

theorem commonModel_boundary_iff (z:CommonAdjunction sign count) :
    commonModelMap sign count z∈modelPhysicalBoundary sign ↔
      commonNewMap sign count childSign z∈physicalBoundary sign count childSign :=
  (oldModelHomeomorph_boundary_iff sign count _).symm.trans (common_boundary_iff sign count childSign z)

theorem common_compatible_covered (z:CommonAdjunction sign count) :
    ∃e:OpenPartialHomeomorph (FiniteKinkActualChildren.Next sign count childSign) Model,
      commonNewMap sign count childSign z∈e.source ∧ Compatible e (physicalBoundary sign count childSign) := by
  let : Nonempty (CommonAdjunction sign count) := ⟨z⟩
  obtain ⟨e,he,hcomp⟩ := exists_model_chart sign (commonModelMap sign count z)
  refine ⟨transportChart _ (isOpenEmbedding_commonModelMap sign count)
    _ (isOpenEmbedding_commonNewMap sign count childSign) e,
    transportChart_mem _ (isOpenEmbedding_commonModelMap sign count)
      _ (isOpenEmbedding_commonNewMap sign count childSign) e z he,?_⟩
  apply ActualAttachmentBoundary.transportChart_compatible
  exact fun y hy=>(hcomp _ hy).trans (commonModel_boundary_iff sign count childSign y)

theorem trace_compatible_covered (a:FiniteKinkMarkedAttachment.Trace count) :
    ∃e:OpenPartialHomeomorph (FiniteKinkActualChildren.Next sign count childSign) Model,
      adjunctionCell (FiniteKinkMarkedAttachment.childMark childSign)
        (FiniteKinkMarkedAttachment.parentMark (FiniteKinkActualChildren.attachMap sign count))
        (FiniteKinkMarkedAttachment.childMark childSign a)∈e.source ∧
      Compatible e (physicalBoundary sign count childSign) := by
  have h:=common_compatible_covered sign count childSign
    (adjunctionCell (childCommonMark count) (parentCommonMark sign count) (childCommonMark count a))
  rw [commonNewMap_trace] at h
  exact h

theorem childAway_boundary_iff (k:Fin n) (x:FiniteAttachmentOffTrace.ChildAway childSign k) :
    FiniteAttachmentOffTrace.childAwayMap sign count childSign k x∈physicalBoundary sign count childSign ↔
      x.val∈FiniteKinkBoundary.boundarySet (childSign k) := by
  change adjunctionCell (FiniteKinkMarkedAttachment.childMark childSign)
    (FiniteKinkMarkedAttachment.parentMark (FiniteKinkActualChildren.attachMap sign count)) ⟨k,x.val⟩∈_ ↔ _
  rw [cell_mem_physicalBoundary_iff]
  have hn:(⟨k,x.val⟩:FiniteKinkMarkedAttachment.Children childSign)∉
      FiniteKinkMarkedAttachment.childMark childSign '' traceInterior count := by
    rintro ⟨a,_,h⟩
    exact x.2 ((FiniteAttachmentOffTrace.mem_range_childMark_iff childSign k x.val).mp ⟨a,h⟩)
  exact and_iff_left hn

theorem parentAway_boundary_iff (x:FiniteAttachmentOffTrace.ParentAway sign count) :
    FiniteAttachmentOffTrace.parentAwayMap sign count childSign x∈physicalBoundary sign count childSign ↔
      x.val∈FiniteKinkBoundary.boundarySet sign := by
  change adjunctionLower (i:=FiniteKinkMarkedAttachment.childMark childSign)
    (FiniteKinkMarkedAttachment.parentMark (FiniteKinkActualChildren.attachMap sign count)) x.val∈_ ↔ _
  rw [lower_mem_physicalBoundary_iff]
  have hn:x.val∉FiniteKinkMarkedAttachment.parentMark (FiniteKinkActualChildren.attachMap sign count) ''
      traceInterior count := by
    rintro ⟨a,_,h⟩
    exact x.2 ⟨a,h⟩
  exact and_iff_left hn

theorem childAway_compatible_covered (k:Fin n) (x:FiniteAttachmentOffTrace.ChildAway childSign k) :
    ∃e:OpenPartialHomeomorph (FiniteKinkActualChildren.Next sign count childSign) Model,
      FiniteAttachmentOffTrace.childAwayMap sign count childSign k x∈e.source ∧
        Compatible e (physicalBoundary sign count childSign) := by
  let : Nonempty (FiniteAttachmentOffTrace.ChildAway childSign k) := ⟨x⟩
  let hs := (FiniteKinkPlumbing.isClosedEmbedding_outerMark (childSign k)).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal
  let ht := FiniteAttachmentOffTrace.isOpenEmbedding_childAwayMap sign count childSign k
  obtain ⟨e,he,hcomp⟩ := FiniteKinkBoundary.exists_chart (childSign k) x.val
  refine ⟨transportChart Subtype.val hs _ ht e,transportChart_mem Subtype.val hs _ ht e x he,?_⟩
  apply ActualAttachmentBoundary.transportChart_compatible
  exact fun y hy=>(hcomp y.val hy).trans (childAway_boundary_iff sign count childSign k y).symm

theorem parentAway_compatible_covered (x:FiniteAttachmentOffTrace.ParentAway sign count) :
    ∃e:OpenPartialHomeomorph (FiniteKinkActualChildren.Next sign count childSign) Model,
      FiniteAttachmentOffTrace.parentAwayMap sign count childSign x∈e.source ∧
        Compatible e (physicalBoundary sign count childSign) := by
  let : Nonempty (FiniteAttachmentOffTrace.ParentAway sign count) := ⟨x⟩
  let hs := (FiniteAttachmentOffTrace.isClosed_range_parentMark sign count).isOpen_compl.isOpenEmbedding_subtypeVal
  let ht := FiniteAttachmentOffTrace.isOpenEmbedding_parentAwayMap sign count childSign
  obtain ⟨e,he,hcomp⟩ := FiniteKinkBoundary.exists_chart sign x.val
  refine ⟨transportChart Subtype.val hs _ ht e,transportChart_mem Subtype.val hs _ ht e x he,?_⟩
  apply ActualAttachmentBoundary.transportChart_compatible
  exact fun y hy=>(hcomp y.val hy).trans (parentAway_boundary_iff sign count childSign y).symm

/-- Every quotient point, including every attaching edge and n=0, has a
chart whose entire source identifies normal zero with the literal kept boundary. -/
theorem exists_compatible_chart (q:FiniteKinkActualChildren.Next sign count childSign) :
    ∃e:OpenPartialHomeomorph (FiniteKinkActualChildren.Next sign count childSign) Model,
      q∈e.source ∧ Compatible e (physicalBoundary sign count childSign) := by
  rcases FiniteAttachmentOffTrace.point_cases sign count childSign q with ⟨k,x,rfl⟩|⟨x,rfl⟩|⟨a,rfl⟩
  · exact childAway_compatible_covered sign count childSign k x
  · exact parentAway_compatible_covered sign count childSign x
  · exact trace_compatible_covered sign count childSign a

def chosenChart (q:FiniteKinkActualChildren.Next sign count childSign) :
    OpenPartialHomeomorph (FiniteKinkActualChildren.Next sign count childSign) Model :=
  Classical.choose (exists_compatible_chart sign count childSign q)
theorem chosenChart_mem_source (q:FiniteKinkActualChildren.Next sign count childSign) :
    q∈(chosenChart sign count childSign q).source :=
  (Classical.choose_spec (exists_compatible_chart sign count childSign q)).1
theorem chosenChart_compatible (q:FiniteKinkActualChildren.Next sign count childSign) :
    Compatible (chosenChart sign count childSign q) (physicalBoundary sign count childSign) :=
  (Classical.choose_spec (exists_compatible_chart sign count childSign q)).2

@[instance_reducible]
def chartedSpace : ChartedSpace Model (FiniteKinkActualChildren.Next sign count childSign) where
  atlas:=range (chosenChart sign count childSign)
  chartAt:=chosenChart sign count childSign
  mem_chart_source:=chosenChart_mem_source sign count childSign
  chart_mem_atlas:=fun q=>mem_range_self q

theorem isBoundaryPoint_iff (q:FiniteKinkActualChildren.Next sign count childSign) :
    letI:=chartedSpace sign count childSign
    (𝓡∂ 4).IsBoundaryPoint q ↔ q∈physicalBoundary sign count childSign := by
  let : ChartedSpace Model (FiniteKinkActualChildren.Next sign count childSign) := chartedSpace sign count childSign
  change (chosenChart sign count childSign q q).val∈frontier (range (𝓡∂ 4)) ↔ _
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  change 0=(chosenChart sign count childSign q q).val 0 ↔ _
  simpa only [eq_comm] using chosenChart_compatible sign count childSign q q (chosenChart_mem_source sign count childSign q)
theorem manifoldBoundary_eq :
    letI:=chartedSpace sign count childSign
    (𝓡∂ 4).boundary (FiniteKinkActualChildren.Next sign count childSign)=physicalBoundary sign count childSign := by
  let : ChartedSpace Model (FiniteKinkActualChildren.Next sign count childSign) := chartedSpace sign count childSign
  ext q
  exact isBoundaryPoint_iff sign count childSign q
theorem manifoldInterior_eq :
    letI:=chartedSpace sign count childSign
    (𝓡∂ 4).interior (FiniteKinkActualChildren.Next sign count childSign)=(physicalBoundary sign count childSign)ᶜ := by
  let : ChartedSpace Model (FiniteKinkActualChildren.Next sign count childSign) := chartedSpace sign count childSign
  ext q
  change (𝓡∂ 4).IsInteriorPoint q ↔ _
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,isBoundaryPoint_iff]
  rfl
theorem isManifold_zero :
    letI:=chartedSpace sign count childSign
    IsManifold (𝓡∂ 4) 0 (FiniteKinkActualChildren.Next sign count childSign) := by infer_instance
theorem secondCountableSpace : SecondCountableTopology (FiniteKinkActualChildren.Next sign count childSign) := by
  let : ChartedSpace Model (FiniteKinkActualChildren.Next sign count childSign) := chartedSpace sign count childSign
  let : SecondCountableTopology Model := by
    change SecondCountableTopology {x:EuclideanSpace ℝ (Fin 4) // 0≤x 0}
    infer_instance
  exact ChartedSpace.secondCountable_of_sigmaCompact Model _
/-- Closedness is proved directly from actual whole-source compatible
charts, without applying a positive-differentiability boundary theorem. -/
theorem isClosed_physicalBoundary : IsClosed (physicalBoundary sign count childSign) := by
  rw [←isOpen_compl_iff]
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨e,he,hcomp⟩ := exists_compatible_chart sign count childSign x
  let Z:Set Model := {z | z.val 0=0}
  have hZ:IsClosed Z := isClosed_eq (by fun_prop : Continuous (fun z:Model=>z.val 0)) continuous_const
  refine ⟨e.source ∩ e ⁻¹' Zᶜ,?_,e.continuousOn.isOpen_inter_preimage e.open_source hZ.isOpen_compl,?_⟩
  · intro y hy
    exact fun hb=>hy.2 ((hcomp y hy.1).mpr hb)
  · exact ⟨he,fun hz=>hx ((hcomp x he).mp hz)⟩
end Poincare4D.FiniteKinkAttachmentAtlas
