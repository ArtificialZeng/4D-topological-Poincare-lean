import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_PartnerIntersectionTransport5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Set-level decomposition of the actual double-tubed core, with
explicit retained partner cores rather than their whole framing. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold BigOperators

section
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {L G : AnnularCInfFramedSphere M ∅}
  {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀}
  {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
  (N : SmoothDoubleTubeNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)

def SmoothDoubleTubeNeckData.core_neckBand₁ : Set M :=
  N.toAnnularCInfFramedSphere.core '' {w : SphereS2 | |w.1 2 - 1/2| ≤ 1/8}

def SmoothDoubleTubeNeckData.core_neckBand₂ : Set M :=
  N.toAnnularCInfFramedSphere.core '' {w : SphereS2 | |w.1 2 + 1/2| ≤ 1/8}

/-- Every point of the actual final core is in the old L core, a
parallel partner core, or one of the two actual neck bands. -/
theorem SmoothDoubleTubeNeckData.range_core_subset_step3 :
    Set.range N.toAnnularCInfFramedSphere.core ⊆
      Set.range L.core ∪ Set.range (G.shiftFrame v₁ r₀ hr₀ hb₁).core ∪
      Set.range (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core ∪
      N.core_neckBand₁ ∪ N.core_neckBand₂ := by
  rintro _ ⟨w,rfl⟩
  by_cases h₁ : |w.1 2 - 1/2| ≤ 1/8
  · exact Or.inl (Or.inr ⟨w,h₁,rfl⟩)
  by_cases h₂ : |w.1 2 + 1/2| ≤ 1/8
  · exact Or.inr ⟨w,h₂,rfl⟩
  have hw : w.1 ≠ 0 := by
    intro h
    have hw' := mem_sphere_zero_iff_norm.mp w.2
    rw [h,norm_zero] at hw'
    norm_num at hw'
  have hv : ‖(0:Euc 2)‖ ≤ 1+1/16 := by norm_num
  change N.extMapRaw (w.1,0) ∈ _
  by_cases hN : 5/8 < w.1 2
  · left; left; left; right
    have hw' : doubleCapNorth w.1 ∈ SphereS2 :=
      doubleCapNorth_mem_sphere (by linarith)
    refine ⟨⟨doubleCapNorth w.1,hw'⟩,?_⟩
    rw [N.extMapRaw_eq_north (p := (w.1,(0:Euc 2))) hw (by rw [unitVec3_of_mem_sphere w.2]; linarith) hv,
      unitVec3_of_mem_sphere w.2]
    exact ((G.shiftFrame v₁ r₀ hr₀ hb₁).extMap_eq _ ⟨0,mem_closedBall_self zero_le_one⟩).symm
  · have hw1 : w.1 2 < 3/8 := by
      by_contra h
      apply h₁
      exact abs_le.mpr ⟨by push_neg at h; linarith,by push_neg at hN; linarith⟩
    by_cases hM : -3/8 < w.1 2
    · left; left; left; left
      have hw' : doubleBeltMid w.1 ∈ SphereS2 :=
        doubleBeltMid_mem_sphere (abs_lt.mpr ⟨by linarith,by linarith⟩)
      refine ⟨⟨doubleBeltMid w.1,hw'⟩,?_⟩
      rw [N.extMapRaw_eq_mid (p := (w.1,(0:Euc 2))) hw (by rw [unitVec3_of_mem_sphere w.2]; linarith)
        (by rw [unitVec3_of_mem_sphere w.2]; linarith) hv,
        unitVec3_of_mem_sphere w.2]
      exact (L.extMap_eq _ ⟨0,mem_closedBall_self zero_le_one⟩).symm
    · have hw2 : w.1 2 < -5/8 := by
        by_contra h
        apply h₂
        exact abs_le.mpr ⟨by push_neg at h; linarith,by push_neg at hM; linarith⟩
      left; left; right
      have hw' : doubleCapSouth w.1 ∈ SphereS2 :=
        doubleCapSouth_mem_sphere (by linarith)
      refine ⟨⟨doubleCapSouth w.1,hw'⟩,?_⟩
      rw [N.extMapRaw_eq_south (p := (w.1,(0:Euc 2))) hw (by rw [unitVec3_of_mem_sphere w.2]; linarith) hv,
        unitVec3_of_mem_sphere w.2]
      exact (((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).extMap_eq _
        ⟨0,mem_closedBall_self zero_le_one⟩).symm

end

#print axioms SmoothDoubleTubeNeckData.range_core_subset_step3
end Poincare4DModern.Outer
