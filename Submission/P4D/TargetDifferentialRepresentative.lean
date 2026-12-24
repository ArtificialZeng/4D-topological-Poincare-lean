import Submission.P4D.Port436
import Submission.P4D.FormalTargetSSet
import Submission.P4D.RegularDifferential

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap

namespace LashofFormalTargetHomeomorph
open LashofFormalSpatialGerms
variable {E P M Q Q' : Type*} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace P] [TopologicalSpace M]
  [TopologicalSpace Q] [TopologicalSpace Q'] [ChartedSpace E M]
  [ChartedSpace E Q] [ChartedSpace E Q']
  [CompactSpace P] [T2Space P] [TopologicalSpace.MetrizableSpace M] {X : Set M}

local instance domainParacompact (U : TopologicalSpace.Opens M) :
    ParacompactSpace (P × U) := by
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  infer_instance

/-- The actual microbundle differential is target-natural on representatives.
Only the literal postcomposition equation for family evaluations is used.
The two independently produced near-diagonal sources are intersected, and
both physical-point evaluations are checked there. -/
theorem target_differential_agrees (e : Q ≃ₜ Q')
    (F : LashofRegularGerms.Representative P M Q X)
    (g : LashofHandleContract.RegularFamily P F.domain Q')
    (hg : ∀ z, g.eval z = e (F.family.eval z)) :
    UniformlyAgree (targetRepresentative e (regularDifferentialRepresentative (E := E) F))
      (regularDifferentialRepresentative (E := E)
        (⟨F.domain,F.contains,g⟩ : LashofRegularGerms.Representative P M Q' X)) := by
  let D := regularDifferentialRepresentative (E := E) F
  let G : LashofRegularGerms.Representative P M Q' X := ⟨F.domain,F.contains,g⟩
  let D' := regularDifferentialRepresentative (E := E) G
  refine ⟨F.domain,F.contains,le_rfl,le_rfl,D.map.source ∩ D'.map.source,
    D.map.open_source.inter D'.map.open_source,?_,?_⟩
  · intro b
    exact ⟨D.map.section_mem_source b,D'.map.section_mem_source b⟩
  · intro z hz
    refine ⟨hz.1,hz.2,?_⟩
    have hy : z.val.2.2 ∈ F.domain :=
      ambientDifferential_second_mem F.domain F.family z hz.1
    change e.prodCongr e ((ambientDifferential F.domain F.family).toFun z) =
      (ambientDifferential F.domain g).toFun z
    rw [ambientDifferential_apply _ _ _ hy,ambientDifferential_apply _ _ _ hy]
    exact Prod.ext (hg _).symm (hg _).symm

end LashofFormalTargetHomeomorph
#print axioms LashofFormalTargetHomeomorph.target_differential_agrees
