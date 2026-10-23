import AttachingCoreNDRGlobal

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualAttachingCoreNDR
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing ActualStageSpineRelativeCollapse
open RelativeMappingCylinderCollapse
variable {B : Type*} [TopologicalSpace B] {R : ℝ}
variable (hR : 0 < R) (δ ρ : ℝ) (hδ : 0 < δ) (hδρ : δ < ρ) (hρR : ρ < R)
variable (e : C(TubeCoordinates R,B)) (he : IsOpenEmbedding e)

def chartCore : Set B := range (fun z : loopCircle => e (z,⟨0,by simpa using hR⟩))

theorem globalDistance_zero_iff (b : B) :
    globalDistance hR δ hδ e he b = 0 ↔ b ∈ chartCore hR e := by
  classical
  constructor
  · intro hb
    have hu : b ∈ range e := by
      by_contra hn
      simp [globalDistance,hn] at hb
    obtain ⟨p,rfl⟩ := hu
    rw [globalDistance_chart] at hb
    have hw := (distanceMap_zero_iff δ hδ _).mp hb
    refine ⟨p.1,?_⟩
    apply congrArg e
    refine Prod.ext ?_ ?_
    · rfl
    · exact Subtype.ext hw.symm
  · rintro ⟨z,rfl⟩
    rw [globalDistance_chart]
    exact (distanceMap_zero_iff δ hδ 0).mpr rfl

theorem globalMotion_start (b : B) : globalMotion hR δ ρ e he (0,b) = b := by
  classical
  by_cases hu : b ∈ range e
  · obtain ⟨p,rfl⟩ := hu
    rw [globalMotion_chart,coordinateMotion_zero]
  · simp [globalMotion,hu]

theorem globalMotion_fixed (t : I) (b : B) (hb : b ∈ chartCore hR e) :
    globalMotion hR δ ρ e he (t,b) = b := by
  obtain ⟨z,rfl⟩ := hb
  rw [globalMotion_chart,coordinateMotion_center R δ ρ hR]

include hδρ in
theorem globalMotion_finish (b : B)
    (hb : (globalDistance hR δ hδ e he b : ℝ) < 1) :
    globalMotion hR δ ρ e he (1,b) ∈ chartCore hR e := by
  classical
  have hu : b ∈ range e := by
    by_contra hn
    simp [globalDistance,hn] at hb
  obtain ⟨p,rfl⟩ := hu
  rw [globalDistance_chart] at hb
  have hw := distanceMap_lt_one δ hδ _ hb
  rw [globalMotion_chart,coordinateMotion_near R δ ρ hδρ _ _ hw.le]
  refine ⟨p.1,?_⟩
  apply congrArg e
  refine Prod.ext ?_ ?_
  · rfl
  · exact Subtype.ext (radialDisk_one_val R p.2).symm

variable [T2Space B]

def chartNDR : NDRData B (chartCore hR e) where
  distance := ⟨globalDistance hR δ hδ e he,continuous_globalDistance hR δ ρ hδ hδρ hρR e he⟩
  motion := ⟨globalMotion hR δ ρ e he,continuous_globalMotion hR δ ρ hδρ hρR e he⟩
  zero_iff := globalDistance_zero_iff hR δ hδ e he
  start := globalMotion_start hR δ ρ e he
  fixed := globalMotion_fixed hR δ ρ e he
  finish := globalMotion_finish hR δ ρ hδ hδρ e he

end Poincare4D.ActualAttachingCoreNDR
