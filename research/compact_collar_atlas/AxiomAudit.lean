import SideBoundaryAtlas
import HalfSpaceProduct
import Poincare4D.GlobalPlumbingInwardCollar

/-! Actual half-space charts on the open complement Q of the core and
retained compact outer collar. This consumes the proved whole Side atlas,
explicit half-space product coordinates, and actual global inward collar.
It constructs no atlas on the whole compact plumbing Space. -/

noncomputable section

namespace Poincare4D.CompactCollarAtlas

open Set

abbrev Side (negative : Bool) := GlobalPlumbingInwardCollar.Side negative
abbrev Time := HalfSpaceCollar.Time
abbrev Target (negative : Bool) := GlobalPlumbingInwardCollar.Target negative
abbrev Model := HalfSpaceCollar.H4
abbrev ChartIndex := CompactPlumbingAtlas.ChartIndex

/-- Existing Side charts times the actual half-open time, with H4 model. -/
@[instance_reducible]
def productModel (negative : Bool) : ChartedSpace Model (Side negative × Time) := by
  letI := CompactPlumbingAtlas.chartedSpaceSide negative
  exact HalfSpaceCollar.productChartedSpace (Side negative)

/-- Explicit Q chart, using the actual collar inverse before the actual
side/time product chart. -/
def targetChart (negative : Bool) (i : ChartIndex) :
    OpenPartialHomeomorph (Target negative) Model :=
  (GlobalPlumbingInwardCollar.collarHomeomorph negative).symm.toOpenPartialHomeomorph.trans
    (HalfSpaceCollar.productChart (CompactPlumbingAtlas.atlasChart negative i))

theorem targetChart_source (negative : Bool) (i : ChartIndex) :
    (targetChart negative i).source =
      (GlobalPlumbingInwardCollar.collarHomeomorph negative).symm ⁻¹'
        ((CompactPlumbingAtlas.atlasChart negative i).source ×ˢ (univ : Set Time)) := by
  ext q
  simp [targetChart]

theorem exists_targetChart (negative : Bool) (q : Target negative) :
    ∃ i : ChartIndex, q ∈ (targetChart negative i).source := by
  let p := (GlobalPlumbingInwardCollar.collarHomeomorph negative).symm q
  obtain ⟨i, hi⟩ := CompactPlumbingAtlas.exists_atlasChart negative p.1
  refine ⟨i, ?_⟩
  rw [targetChart_source]
  exact ⟨hi, mem_univ _⟩

/-- The actual open Q has a half-space atlas, derived from the actual
charts above. Whole-Space coverage is not an input or a conclusion. -/
@[instance_reducible]
def chartedSpaceTarget (negative : Bool) : ChartedSpace Model (Target negative) where
  atlas := range (targetChart negative)
  chartAt q := targetChart negative (Classical.choose (exists_targetChart negative q))
  mem_chart_source q := Classical.choose_spec (exists_targetChart negative q)
  chart_mem_atlas _ := mem_range_self _

theorem targetChart_normal (negative : Bool) (i : ChartIndex) (q : Target negative) :
    (targetChart negative i q).val 0 =
      ((GlobalPlumbingInwardCollar.collarHomeomorph negative).symm q).2.val := rfl

theorem targetChart_tangent (negative : Bool) (i : ChartIndex) (q : Target negative)
    (j : Fin 3) :
    (targetChart negative i q).val j.succ =
      CompactPlumbingAtlas.atlasChart negative i
        ((GlobalPlumbingInwardCollar.collarHomeomorph negative).symm q).1 j := rfl

/-- An actual ambient chart from a genuine side chart and the genuine
open inward collar embedding. -/
def ambientChart (negative : Bool) (i : ChartIndex) :
    OpenPartialHomeomorph (GlobalSelfPlumbing.Space negative) Model :=
  HalfSpaceCollar.collarChart (CompactPlumbingAtlas.atlasChart negative i)
    (GlobalPlumbingInwardCollar.isOpenEmbedding_collarToSpace negative)

theorem ambientChart_source (negative : Bool) (i : ChartIndex) :
    (ambientChart negative i).source = GlobalPlumbingInwardCollar.collarToSpace negative ''
      (range (CompactPlumbingAtlas.chartMap negative i) ×ˢ (univ : Set Time)) := by
  rw [ambientChart, HalfSpaceCollar.collarChart_source, CompactPlumbingAtlas.atlasChart_source]

theorem ambientChart_source_subset_target (negative : Bool) (i : ChartIndex) :
    (ambientChart negative i).source ⊆ GlobalPlumbingInwardHeight.offCoreAndCollar negative := by
  rw [ambientChart_source]
  rintro _ ⟨p, _, rfl⟩
  rw [← GlobalPlumbingInwardCollar.range_collarToSpace]
  exact mem_range_self p

theorem ambientChart_apply_collar (negative : Bool) (i : ChartIndex) (p : Side negative × Time) :
    ambientChart negative i (GlobalPlumbingInwardCollar.collarToSpace negative p) =
      HalfSpaceCollar.productChart (CompactPlumbingAtlas.atlasChart negative i) p :=
  OpenPartialHomeomorph.lift_openEmbedding_apply _
    (GlobalPlumbingInwardCollar.isOpenEmbedding_collarToSpace negative)

/-- The inward time is literally the normal half-space coordinate. -/
theorem ambientChart_normal (negative : Bool) (i : ChartIndex) (p : Side negative × Time) :
    (ambientChart negative i (GlobalPlumbingInwardCollar.collarToSpace negative p)).val 0 = p.2.val := by
  rw [ambientChart_apply_collar]
  rfl

theorem ambientChart_tangent (negative : Bool) (i : ChartIndex) (p : Side negative × Time)
    (j : Fin 3) :
    (ambientChart negative i (GlobalPlumbingInwardCollar.collarToSpace negative p)).val j.succ =
      CompactPlumbingAtlas.atlasChart negative i p.1 j := by
  rw [ambientChart_apply_collar]
  rfl

theorem ambientChart_mem_source (negative : Bool) (i : ChartIndex)
    (p : Side negative) (hp : p ∈ (CompactPlumbingAtlas.atlasChart negative i).source)
    (t : Time) :
    GlobalPlumbingInwardCollar.collarToSpace negative (p, t) ∈
      (ambientChart negative i).source :=
  HalfSpaceCollar.collarChart_mem_source (CompactPlumbingAtlas.atlasChart negative i)
    (GlobalPlumbingInwardCollar.isOpenEmbedding_collarToSpace negative) p hp t

theorem target_covered (negative : Bool) (q : Target negative) :
    ∃ i : ChartIndex, (q : GlobalSelfPlumbing.Space negative) ∈
      (ambientChart negative i).source := by
  let p := (GlobalPlumbingInwardCollar.collarHomeomorph negative).symm q
  obtain ⟨i, hi⟩ := CompactPlumbingAtlas.exists_atlasChart negative p.1
  refine ⟨i, ?_⟩
  have he : GlobalPlumbingInwardCollar.collarToSpace negative p =
      (q : GlobalSelfPlumbing.Space negative) :=
    congrArg Subtype.val ((GlobalPlumbingInwardCollar.collarHomeomorph negative).apply_symm_apply q)
  rw [← he]
  exact ambientChart_mem_source negative i p.1 hi p.2

/-- The ambient charts cover exactly Q, rather than an unspecified
neighbourhood or the entire compact plumbing space. -/
theorem iUnion_ambientChart_source (negative : Bool) :
    (⋃ i : ChartIndex, (ambientChart negative i).source) =
      GlobalPlumbingInwardHeight.offCoreAndCollar negative := by
  apply Subset.antisymm
  · exact iUnion_subset (ambientChart_source_subset_target negative)
  · intro q hq
    obtain ⟨i, hi⟩ := target_covered negative ⟨q, hq⟩
    exact mem_iUnion.mpr ⟨i, hi⟩

theorem inverse_time_of_target (negative : Bool) (q : Target negative) :
    ((GlobalPlumbingInwardCollar.collarHomeomorph negative).symm q).2.val =
      GlobalPlumbingInwardHeight.inverseTime negative q.val := by
  let p := (GlobalPlumbingInwardCollar.collarHomeomorph negative).symm q
  have h := GlobalPlumbingInwardCollar.inverseTimePoint_collar negative p
  have he : GlobalPlumbingInwardCollar.collar negative p = q :=
    (GlobalPlumbingInwardCollar.collarHomeomorph negative).apply_symm_apply q
  rw [he] at h
  exact (congrArg Subtype.val h).symm

theorem ambientChart_normal_at_target (negative : Bool) (i : ChartIndex) (q : Target negative) :
    (ambientChart negative i q.val).val 0 =
      GlobalPlumbingInwardHeight.inverseTime negative q.val := by
  let p := (GlobalPlumbingInwardCollar.collarHomeomorph negative).symm q
  have he : GlobalPlumbingInwardCollar.collarToSpace negative p = q.val :=
    congrArg Subtype.val ((GlobalPlumbingInwardCollar.collarHomeomorph negative).apply_symm_apply q)
  calc
    (ambientChart negative i q.val).val 0 = p.2.val := by
      rw [← he, ambientChart_normal]
    _ = GlobalPlumbingInwardHeight.inverseTime negative q.val := inverse_time_of_target negative q

theorem ambientChart_normal_height (negative : Bool) (i : ChartIndex) (q : Target negative) :
    (ambientChart negative i q.val).val 0 =
      1 - GlobalPlumbingInwardHeight.height negative q.val :=
  ambientChart_normal_at_target negative i q

end Poincare4D.CompactCollarAtlas

#print axioms Poincare4D.CompactCollarAtlas.Side
#print axioms Poincare4D.CompactCollarAtlas.Time
#print axioms Poincare4D.CompactCollarAtlas.Target
#print axioms Poincare4D.CompactCollarAtlas.Model
#print axioms Poincare4D.CompactCollarAtlas.ChartIndex
#print axioms Poincare4D.CompactCollarAtlas.productModel
#print axioms Poincare4D.CompactCollarAtlas.targetChart
#print axioms Poincare4D.CompactCollarAtlas.targetChart_source
#print axioms Poincare4D.CompactCollarAtlas.exists_targetChart
#print axioms Poincare4D.CompactCollarAtlas.chartedSpaceTarget
#print axioms Poincare4D.CompactCollarAtlas.targetChart_normal
#print axioms Poincare4D.CompactCollarAtlas.targetChart_tangent
#print axioms Poincare4D.CompactCollarAtlas.ambientChart
#print axioms Poincare4D.CompactCollarAtlas.ambientChart_source
#print axioms Poincare4D.CompactCollarAtlas.ambientChart_source_subset_target
#print axioms Poincare4D.CompactCollarAtlas.ambientChart_apply_collar
#print axioms Poincare4D.CompactCollarAtlas.ambientChart_normal
#print axioms Poincare4D.CompactCollarAtlas.ambientChart_tangent
#print axioms Poincare4D.CompactCollarAtlas.ambientChart_mem_source
#print axioms Poincare4D.CompactCollarAtlas.target_covered
#print axioms Poincare4D.CompactCollarAtlas.iUnion_ambientChart_source
#print axioms Poincare4D.CompactCollarAtlas.inverse_time_of_target
#print axioms Poincare4D.CompactCollarAtlas.ambientChart_normal_at_target
#print axioms Poincare4D.CompactCollarAtlas.ambientChart_normal_height
