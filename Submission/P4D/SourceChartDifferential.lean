import Submission.P4D.Port436
import Submission.P4D.FormalSourceChart
import Submission.P4D.RegularSourceChart
import Submission.P4D.RegularDifferential

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The actual differential commutes with source-chart transport on the
original spatial germ carriers. Independently chosen differential sources
are intersected, never asserted equal. -/
noncomputable section
set_option autoImplicit false
universe u
open Set Topology CategoryTheory
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle
open LashofFormalSpatialGerms

namespace LashofSourceChartDifferential

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  {P : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]
  {N M Q : Type u} [TopologicalSpace N] [TopologicalSpace M] [TopologicalSpace Q]
  [ChartedSpace E N] [ChartedSpace E M] [ChartedSpace E Q]
  [TopologicalSpace.MetrizableSpace N] [TopologicalSpace.MetrizableSpace M]
  {X : Set N} {Y : Set M}

-- The compatible metric supplies paracompactness without changing the
-- original topology or any representative/germ type.
local instance domainParacompact {Z : Type*} [TopologicalSpace Z]
    [TopologicalSpace.MetrizableSpace Z] (U : TopologicalSpace.Opens Z) :
    ParacompactSpace (P × U) := by
  let : MetricSpace Z := TopologicalSpace.metrizableSpaceMetric Z
  infer_instance

/-- A true whole-section agreement source is produced from both selected
sources and the open condition that the second physical point stays inside
the original source chart AND the original representative domain. -/
theorem representative_differential_agrees (e : OpenPartialHomeomorph N M)
    (hX : X ⊆ e.source) (hXY : MapsTo e X Y)
    (f : LashofRegularGerms.Representative P M Q Y) :
    UniformlyAgree
      (LashofFormalSourceChart.pullbackRepresentativeTo e hX hXY
        (regularDifferentialRepresentative (E := E) f))
      (regularDifferentialRepresentative (E := E)
        (LashofRegularSourceChart.pullbackRepresentative e hX hXY f)) := by
  let g := LashofRegularSourceChart.pullbackRepresentative e hX hXY f
  let F := LashofFormalSourceChart.pullbackRepresentativeTo e hX hXY
    (regularDifferentialRepresentative (E := E) f)
  let G := regularDifferentialRepresentative (E := E) g
  let U := F.domain
  let S : Set (FamilyTotal (E := E) P N U) :=
    (F.map.source ∩ G.map.source) ∩ internalDomain (E := E) U
  have hS : IsOpen S := (F.map.open_source.inter G.map.open_source).inter
    (internalDomain_isOpen U)
  have hs (b : P × U) : (FamilyBundle (E := E) P N U).sectionMap b ∈ S :=
    ⟨⟨F.map.section_mem_source b,G.map.section_mem_source b⟩,b.2.property⟩
  refine ⟨U,F.contains,le_rfl,le_rfl,S,hS,hs,?_⟩
  intro z hz
  simp only [totalInclusion_id]
  refine ⟨hz.1.1,hz.1.2,?_⟩
  change (ambientDifferential (E := E) f.domain f.family).toFun
      (LashofFormalSourceChart.sourceTotal e f.domain z) =
    (ambientDifferential (E := E) g.domain g.family).toFun z
  rw [ambientDifferential_apply f.domain f.family
      (LashofFormalSourceChart.sourceTotal e f.domain z) hz.2.2,
    ambientDifferential_apply g.domain g.family z hz.2]
  rfl

/-- Equality in the ORIGINAL formal quotient; no equality of chosen source
neighborhoods or a supplied differential naturality witness is required. -/
theorem pullbackTo_regularDifferential (e : OpenPartialHomeomorph N M)
    (hX : X ⊆ e.source) (hXY : MapsTo e X Y)
    (f : LashofRegularGerms.Germ P M Q Y) :
    LashofFormalSourceChart.pullbackTo e hX hXY (regularDifferential (E := E) f) =
      regularDifferential (E := E) (LashofRegularSourceChart.pullbackTo e hX hXY f) := by
  induction f using Quotient.inductionOn with
  | h f => exact Quotient.sound (representative_differential_agrees e hX hXY f)

/-- The source-chart square of the actual simplicial differential commutes
in every degree and for all original simplex parameters. -/
theorem differential_square (e : OpenPartialHomeomorph N M)
    (hX : X ⊆ e.source) (hXY : MapsTo e X Y) :
    LashofFormalGermSSet.differential (E := E) M Q Y ≫
        LashofFormalSourceChart.pullbackMapTo e hX hXY =
      LashofRegularSourceChart.pullbackMap e hX hXY ≫
        LashofFormalGermSSet.differential (E := E) N Q X := by
  ext n f
  exact pullbackTo_regularDifferential e hX hXY f

#print axioms representative_differential_agrees
#print axioms pullbackTo_regularDifferential
#print axioms differential_square

end LashofSourceChartDifferential
