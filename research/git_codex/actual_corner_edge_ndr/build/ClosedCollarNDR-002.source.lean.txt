import ClosedCollarNDRGlobal

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCornerEdgeNDR
open Set Topology Function ContinuousMap unitInterval
open RelativeMappingCylinderCollapse
variable {Z B : Type*} [TopologicalSpace Z] [TopologicalSpace B]

/-- An actual closed collar whose initial strip is open supplies NDR data for its zero face. -/
def ndrOfClosedCollar (e : C(Z × I,B)) (he : IsClosedEmbedding e)
    (ho : IsOpen (e '' {p : Z × I | (p.2:ℝ)<1})) :
    NDRData B (range (fun z=>e (z,0))) where
  distance := ⟨collarDistance e he,continuous_collarDistance e he ho⟩
  motion := ⟨collarMotion e he,continuous_collarMotion e he ho⟩
  zero_iff b := by
    change collarDistance e he b=0 ↔ _
    constructor
    · intro hb
      by_cases hu : b∈range e
      · obtain ⟨p,rfl⟩ := hu
        rw [collarDistance_chart,depthDistance_zero_iff] at hb
        exact ⟨p.1,congrArg e (Prod.ext rfl hb.symm)⟩
      · simp [collarDistance,hu] at hb
    · rintro ⟨z,rfl⟩
      rw [collarDistance_chart,depthDistance_zero_iff]
  start b := by
    by_cases hu : b∈range e
    · obtain ⟨p,rfl⟩ := hu
      change collarMotion e he (0,e p)=e p
      rw [collarMotion_chart,depthMotion_start]
    · change collarMotion e he (0,b)=b
      simp [collarMotion,hu]
  fixed s b hb := by
    obtain ⟨z,rfl⟩ := hb
    change collarMotion e he (s,e (z,0))=e (z,0)
    rw [collarMotion_chart,depthMotion_zero]
  finish b hb := by
    change (collarDistance e he b:ℝ)<1 at hb
    by_cases hu : b∈range e
    · obtain ⟨p,rfl⟩ := hu
      rw [collarDistance_chart] at hb
      change collarMotion e he (1,e p)∈range (fun z=>e (z,0))
      rw [collarMotion_chart,depthMotion_finish _ hb]
      exact mem_range_self p.1
    · have hh : collarDistance e he b=1 := by simp [collarDistance,hu]
      rw [hh] at hb
      exact (lt_irrefl _ hb).elim

end Poincare4D.ActualCornerEdgeNDR
