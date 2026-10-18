import HalfSpaceBoundaryRestriction
import CompactCollarAtlas
import CornerHalfSpace

/-! Exact physical-boundary compatibility and genuine E3 boundary charts
from the actual Q collar and retained-corner ambient charts. No prior
E3 charted-space structure on the physical BoundarySpace is assumed. -/
noncomputable section

namespace Poincare4D.CompactBoundaryIdentification

open Set Metric Topology
open GlobalSelfPlumbing GlobalPlumbingBoundaryDefs GlobalPlumbingInwardHeight
open HalfSpaceBoundaryRestriction

/-- Compatibility holds on the complete actual ambient chart source. -/
theorem collarChart_normal_zero_iff (negative : Bool) (i : CompactCollarAtlas.ChartIndex)
    (x : Space negative) (hx : x ∈ (CompactCollarAtlas.ambientChart negative i).source) :
    (CompactCollarAtlas.ambientChart negative i x).val 0 = 0 ↔ x ∈ boundarySet negative := by
  have hq : x ∈ offCoreAndCollar negative :=
    CompactCollarAtlas.ambientChart_source_subset_target negative i hx
  rw [CompactCollarAtlas.ambientChart_normal_height negative i ⟨x, hq⟩]
  constructor
  · intro h
    apply GlobalPlumbingInwardCollar.height_one_mem_boundary negative x
    linarith
  · intro hb
    have hs : x ∈ sideBoundary negative :=
      ⟨hb, fun hc => hq (Or.inr hc)⟩
    rw [height_sideBoundary negative x hs]
    norm_num

theorem collarChart_compatible (negative : Bool) (i : CompactCollarAtlas.ChartIndex) :
    Compatible (CompactCollarAtlas.ambientChart negative i) (boundarySet negative) :=
  collarChart_normal_zero_iff negative i

/-- Every actual Q chart has a genuine boundary point, obtained from its
nonempty side-chart source at literal inward time zero. -/
theorem collarBoundarySource_nonempty (negative : Bool) (i : CompactCollarAtlas.ChartIndex) :
    Nonempty (sourceBoundary (CompactCollarAtlas.ambientChart negative i) (boundarySet negative)) := by
  obtain ⟨u⟩ := CompactPlumbingAtlas.sourceSet_nonempty i
  let p := CompactPlumbingAtlas.chartMap negative i u
  have hp : p ∈ (CompactPlumbingAtlas.atlasChart negative i).source := by
    rw [CompactPlumbingAtlas.atlasChart_source]
    exact mem_range_self u
  have hs := CompactCollarAtlas.ambientChart_mem_source negative i p hp
    LocalPlumbingInwardCollar.zeroTime
  rw [GlobalPlumbingInwardCollar.collarToSpace_zero] at hs
  exact ⟨⟨⟨p.val, p.property.1⟩, hs⟩⟩

def collarBoundaryChart (negative : Bool) (i : CompactCollarAtlas.ChartIndex) :
    OpenPartialHomeomorph (BoundarySpace negative) HalfSpaceCollar.E3 :=
  boundaryChart (CompactCollarAtlas.ambientChart negative i) (boundarySet negative)
    (collarChart_compatible negative i) (collarBoundarySource_nonempty negative i)

theorem collarBoundaryChart_source (negative : Bool) (i : CompactCollarAtlas.ChartIndex) :
    (collarBoundaryChart negative i).source =
      Subtype.val ⁻¹' (CompactCollarAtlas.ambientChart negative i).source :=
  boundaryChart_source _ _ _ _

theorem collarBoundaryChart_target (negative : Bool) (i : CompactCollarAtlas.ChartIndex) :
    (collarBoundaryChart negative i).target =
      zeroInsert ⁻¹' (CompactCollarAtlas.ambientChart negative i).target :=
  boundaryChart_target _ _ _ _

theorem collarBoundaryChart_apply (negative : Bool) (i : CompactCollarAtlas.ChartIndex)
    (x : BoundarySpace negative) (hx : x.val ∈ (CompactCollarAtlas.ambientChart negative i).source) :
    collarBoundaryChart negative i x = zeroProject (CompactCollarAtlas.ambientChart negative i x.val) :=
  boundaryChart_apply _ _ _ _ x hx

theorem exists_collarBoundaryChart_index (negative : Bool) (x : BoundarySpace negative)
    (hx : x.val ∈ sideBoundary negative) :
    ∃ i : CompactCollarAtlas.ChartIndex, x ∈ (collarBoundaryChart negative i).source := by
  obtain ⟨i, hi⟩ := CompactCollarAtlas.target_covered negative
    ⟨x.val, sideBoundary_subset_offCoreAndCollar negative hx⟩
  exact ⟨i, by rw [collarBoundaryChart_source]; exact hi⟩

theorem exists_collarBoundaryChart (negative : Bool) (x : BoundarySpace negative)
    (hx : x.val ∈ sideBoundary negative) :
    ∃ e : OpenPartialHomeomorph (BoundarySpace negative) HalfSpaceCollar.E3, x ∈ e.source := by
  obtain ⟨i, hi⟩ := exists_collarBoundaryChart_index negative x hx
  exact ⟨collarBoundaryChart negative i, hi⟩

theorem iUnion_collarBoundaryChart_source (negative : Bool) :
    (⋃ i : CompactCollarAtlas.ChartIndex, (collarBoundaryChart negative i).source) =
      Subtype.val ⁻¹' offCoreAndCollar negative := by
  simp only [collarBoundaryChart_source, ← preimage_iUnion,
    CompactCollarAtlas.iUnion_ambientChart_source]

/-- Existing retained-corner compatibility, promoted from actual chart
parameters to every point in the complete actual source. -/
theorem cornerChart_normal_zero_iff (negative : Bool) (c d : ℝ) (x : Space negative)
    (hx : x ∈ (CompactAtlasModels.outerCornerChart negative c d).source) :
    (CompactAtlasModels.outerCornerChart negative c d x).val 0 = 0 ↔ x ∈ boundarySet negative := by
  rw [CompactAtlasModels.outerCornerChart_source] at hx
  obtain ⟨p, rfl⟩ := hx
  exact CompactAtlasModels.outerCornerChart_normal_zero_iff negative c d p

theorem cornerChart_compatible (negative : Bool) (c d : ℝ) :
    Compatible (CompactAtlasModels.outerCornerChart negative c d) (boundarySet negative) :=
  cornerChart_normal_zero_iff negative c d

theorem cornerBoundarySource_nonempty (negative : Bool) (c d : ℝ) :
    Nonempty (sourceBoundary (CompactAtlasModels.outerCornerChart negative c d) (boundarySet negative)) := by
  let x := PlumbingCorner.halfSpaceOuterChart negative c d PlumbingCorner.halfCornerCenter
  have hx : x ∈ (CompactAtlasModels.outerCornerChart negative c d).source := by
    rw [CompactAtlasModels.outerCornerChart_source]
    exact mem_range_self PlumbingCorner.halfCornerCenter
  have hz : (CompactAtlasModels.outerCornerChart negative c d x).val 0 = 0 := by
    rw [CompactAtlasModels.outerCornerChart_apply]
    change (PlumbingCorner.halfCornerCenter : PlumbingCorner.HalfSpace4).1.val.2 = 0
    rw [PlumbingCorner.halfCornerCenter_coordinates]
    rfl
  exact ⟨⟨⟨x, (cornerChart_normal_zero_iff negative c d x hx).mp hz⟩, hx⟩⟩

def cornerBoundaryChart (negative : Bool) (c d : ℝ) :
    OpenPartialHomeomorph (BoundarySpace negative) HalfSpaceCollar.E3 :=
  boundaryChart (CompactAtlasModels.outerCornerChart negative c d) (boundarySet negative)
    (cornerChart_compatible negative c d) (cornerBoundarySource_nonempty negative c d)

theorem cornerBoundaryChart_source (negative : Bool) (c d : ℝ) :
    (cornerBoundaryChart negative c d).source =
      Subtype.val ⁻¹' (CompactAtlasModels.outerCornerChart negative c d).source :=
  boundaryChart_source _ _ _ _

theorem cornerBoundaryChart_target (negative : Bool) (c d : ℝ) :
    (cornerBoundaryChart negative c d).target =
      zeroInsert ⁻¹' (CompactAtlasModels.outerCornerChart negative c d).target :=
  boundaryChart_target _ _ _ _

theorem cornerBoundaryChart_apply (negative : Bool) (c d : ℝ) (x : BoundarySpace negative)
    (hx : x.val ∈ (CompactAtlasModels.outerCornerChart negative c d).source) :
    cornerBoundaryChart negative c d x = zeroProject (CompactAtlasModels.outerCornerChart negative c d x.val) :=
  boundaryChart_apply _ _ _ _ x hx

/-- An actual physical outer-corner point is in a genuine E3 boundary chart. -/
theorem exists_cornerBoundaryChart_index (negative : Bool) (x : BoundarySpace negative)
    (p : Outside) (hp : outsideInclusion negative p = x.val)
    (hbase : ‖(p.1 : Plane)‖ = 3) (hnormal : ‖(p.2 : Plane)‖ = normalRadius) :
    ∃ c d : ℝ, x ∈ (cornerBoundaryChart negative c d).source := by
  obtain ⟨c, d, h⟩ := CompactAtlasModels.exists_outerCornerChart negative
    ⟨p.1.val, mem_sphere_zero_iff_norm.mpr hbase⟩
    ⟨p.2.val, mem_sphere_zero_iff_norm.mpr hnormal⟩
  refine ⟨c, d, ?_⟩
  rw [cornerBoundaryChart_source]
  change x.val ∈ (CompactAtlasModels.outerCornerChart negative c d).source
  rw [← hp]
  exact h

theorem exists_cornerBoundaryChart (negative : Bool) (x : BoundarySpace negative)
    (p : Outside) (hp : outsideInclusion negative p = x.val)
    (hbase : ‖(p.1 : Plane)‖ = 3) (hnormal : ‖(p.2 : Plane)‖ = normalRadius) :
    ∃ e : OpenPartialHomeomorph (BoundarySpace negative) HalfSpaceCollar.E3, x ∈ e.source := by
  obtain ⟨c, d, h⟩ := exists_cornerBoundaryChart_index negative x p hp hbase hnormal
  exact ⟨cornerBoundaryChart negative c d, h⟩

end Poincare4D.CompactBoundaryIdentification

#print axioms Poincare4D.CompactBoundaryIdentification.collarChart_normal_zero_iff
#print axioms Poincare4D.CompactBoundaryIdentification.collarChart_compatible
#print axioms Poincare4D.CompactBoundaryIdentification.collarBoundarySource_nonempty
#print axioms Poincare4D.CompactBoundaryIdentification.collarBoundaryChart
#print axioms Poincare4D.CompactBoundaryIdentification.collarBoundaryChart_source
#print axioms Poincare4D.CompactBoundaryIdentification.collarBoundaryChart_target
#print axioms Poincare4D.CompactBoundaryIdentification.collarBoundaryChart_apply
#print axioms Poincare4D.CompactBoundaryIdentification.exists_collarBoundaryChart_index
#print axioms Poincare4D.CompactBoundaryIdentification.exists_collarBoundaryChart
#print axioms Poincare4D.CompactBoundaryIdentification.iUnion_collarBoundaryChart_source
#print axioms Poincare4D.CompactBoundaryIdentification.cornerChart_normal_zero_iff
#print axioms Poincare4D.CompactBoundaryIdentification.cornerChart_compatible
#print axioms Poincare4D.CompactBoundaryIdentification.cornerBoundarySource_nonempty
#print axioms Poincare4D.CompactBoundaryIdentification.cornerBoundaryChart
#print axioms Poincare4D.CompactBoundaryIdentification.cornerBoundaryChart_source
#print axioms Poincare4D.CompactBoundaryIdentification.cornerBoundaryChart_target
#print axioms Poincare4D.CompactBoundaryIdentification.cornerBoundaryChart_apply
#print axioms Poincare4D.CompactBoundaryIdentification.exists_cornerBoundaryChart_index
#print axioms Poincare4D.CompactBoundaryIdentification.exists_cornerBoundaryChart
