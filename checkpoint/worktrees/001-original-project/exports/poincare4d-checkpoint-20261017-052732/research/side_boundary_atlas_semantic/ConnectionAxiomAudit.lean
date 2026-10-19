import SideBoundaryAtlas
import HalfSpaceProduct
import Poincare4D.GlobalPlumbingInwardCollar

/-! Independent consumer check only. No whole compact-space atlas is
asserted: Target is the actual open complement of core and old collar. -/
noncomputable section
namespace Poincare4D.SideAtlasConnectionCheck
open Set

@[instance_reducible]
def productModel (negative : Bool) : ChartedSpace HalfSpaceCollar.H4 (GlobalPlumbingInwardCollar.Source negative) := by
  letI := CompactPlumbingAtlas.chartedSpaceSide negative
  exact HalfSpaceCollar.productChartedSpace (CompactPlumbingAtlas.Side negative)

@[instance_reducible]
def targetModel (negative : Bool) : ChartedSpace HalfSpaceCollar.H4 (GlobalPlumbingInwardCollar.Target negative) := by
  letI := productModel negative
  exact (GlobalPlumbingInwardCollar.collarHomeomorph negative).chartedSpace

def ambientChart (negative : Bool) (i : CompactPlumbingAtlas.ChartIndex) :
    OpenPartialHomeomorph (GlobalSelfPlumbing.Space negative) HalfSpaceCollar.H4 :=
  HalfSpaceCollar.collarChart (CompactPlumbingAtlas.atlasChart negative i) (GlobalPlumbingInwardCollar.isOpenEmbedding_collarToSpace negative)

theorem ambientChart_source (negative : Bool) (i : CompactPlumbingAtlas.ChartIndex) :
    (ambientChart negative i).source = GlobalPlumbingInwardCollar.collarToSpace negative ''
      (range (CompactPlumbingAtlas.chartMap negative i) ×ˢ (univ : Set HalfSpaceCollar.Time)) := by
  rw [ambientChart, HalfSpaceCollar.collarChart_source, CompactPlumbingAtlas.atlasChart_source]

theorem target_covered (negative : Bool) (q : GlobalPlumbingInwardCollar.Target negative) :
    ∃ i : CompactPlumbingAtlas.ChartIndex, (q : GlobalSelfPlumbing.Space negative) ∈
      (ambientChart negative i).source := by
  let p := (GlobalPlumbingInwardCollar.collarHomeomorph negative).symm q
  obtain ⟨i, hi⟩ := CompactPlumbingAtlas.exists_atlasChart negative p.1
  refine ⟨i, ?_⟩
  have he : GlobalPlumbingInwardCollar.collarToSpace negative p = (q : GlobalSelfPlumbing.Space negative) :=
    congrArg Subtype.val ((GlobalPlumbingInwardCollar.collarHomeomorph negative).apply_symm_apply q)
  rw [← he]
  exact HalfSpaceCollar.collarChart_mem_source (CompactPlumbingAtlas.atlasChart negative i)
    (GlobalPlumbingInwardCollar.isOpenEmbedding_collarToSpace negative) p.1 hi p.2
end Poincare4D.SideAtlasConnectionCheck

#print axioms Poincare4D.SideAtlasConnectionCheck.productModel
#print axioms Poincare4D.SideAtlasConnectionCheck.targetModel
#print axioms Poincare4D.SideAtlasConnectionCheck.ambientChart
#print axioms Poincare4D.SideAtlasConnectionCheck.ambientChart_source
#print axioms Poincare4D.SideAtlasConnectionCheck.target_covered
