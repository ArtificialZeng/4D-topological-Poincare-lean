import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckSourceBounds5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact overlap identities exclude extra intersections of the neck core
with the adjacent, retained strips. The exclusion uses injectivity of
the actual guide-cylinder map, not only a seam derivative. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold RealInnerProductSpace

def smoothNeckGuideCylinder (ε : ℝ) : Set Euc4 :=
  {x | ‖(euc4ToEuc2Prod x).1‖≤5/2 ∧ |x 2|≤2*ε ∧ |x 3|≤1+2*ε}

section Bands
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {K : Set M} {L G : AnnularCInfFramedSphere M K}
  {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0<r₀} {hb₁ : ‖v₁‖+r₀≤1} {hb₂ : ‖v₂‖+r₀≤1}
  (N : SmoothDoubleTubeNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)

/-- The total glued core agrees with the north source model on the ENTIRE
open overlap band, including the adjacent retained strips. -/
theorem SmoothDoubleTubeNeckData.core_eq_neck1_extended (w : SphereS2)
    (hw : |w.1 2-1/2|<9/64) :
    N.toAnnularCInfFramedSphere.core w = N.ψ₁ (neckModelMapZ (1/2) N.ε₁ (w.1,0)) := by
  have hne : w.1≠0 := by
    intro he
    have h := mem_sphere_zero_iff_norm.mp w.2
    rw [he,norm_zero] at h
    norm_num at h
  change N.extMapRaw (w.1,0)=_
  have hl : 23/64<(unitVec3 w.1) 2 := by rw [unitVec3_of_mem_sphere w.2]; linarith [(abs_lt.mp hw).1]
  have hu : (unitVec3 w.1) 2<41/64 := by rw [unitVec3_of_mem_sphere w.2]; linarith [(abs_lt.mp hw).2]
  rw [N.extMapRaw_eq_neck1 (p:=(w.1,0)) hne hl hu (by simp <;> norm_num),
    unitVec3_of_mem_sphere w.2]

/-- The analogous exact agreement at both south overlaps. -/
theorem SmoothDoubleTubeNeckData.core_eq_neck2_extended (w : SphereS2)
    (hw : |w.1 2+1/2|<9/64) :
    N.toAnnularCInfFramedSphere.core w = N.ψ₂ (neckModelMapZ (-1/2) N.ε₂ (w.1,0)) := by
  have hne : w.1≠0 := by
    intro he
    have h := mem_sphere_zero_iff_norm.mp w.2
    rw [he,norm_zero] at h
    norm_num at h
  change N.extMapRaw (w.1,0)=_
  have hl : -41/64<(unitVec3 w.1) 2 := by rw [unitVec3_of_mem_sphere w.2]; linarith [(abs_lt.mp hw).1]
  have hu : (unitVec3 w.1) 2< -23/64 := by rw [unitVec3_of_mem_sphere w.2]; linarith [(abs_lt.mp hw).2]
  rw [N.extMapRaw_eq_neck2 (p:=(w.1,0)) hne hl hu (by simp <;> norm_num),
    unitVec3_of_mem_sphere w.2]

/-- The extended north overlap, including both adjacent retained strips, is
embedded under an injective guide-cylinder map. -/
theorem SmoothDoubleTubeNeckData.inj_core_neck1_extended (hε : N.ε₁≤1/16)
    (hguide : Set.InjOn N.ψ₁ (smoothNeckGuideCylinder N.ε₁)) :
    Set.InjOn N.toAnnularCInfFramedSphere.core {w : SphereS2 | |w.1 2-1/2|<9/64} := by
  intro a ha b hb he
  rw [N.core_eq_neck1_extended a ha,N.core_eq_neck1_extended b hb] at he
  have hm (w : SphereS2) (hw : |w.1 2-1/2|<9/64) :
      neckModelMapZ (1/2) N.ε₁ (w.1,0) ∈ smoothNeckGuideCylinder N.ε₁ := by
    obtain ⟨_,h2,h3,h4⟩ := neckModelMapZ_blendCylinder (c:=1/2) (Or.inl rfl)
      N.hε₁_pos hε w 0 hw.le (by simp <;> norm_num)
    exact ⟨h2.le,h3.le,h4.le⟩
  have hlat (w : SphereS2) (hw : |w.1 2-1/2|<9/64) : |w.1 2|<1 := by
    exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hw).1],by linarith [(abs_lt.mp hw).2]⟩
  exact neckModelMapZ_core_injOn (1/2) N.ε₁ (hlat a ha) (hlat b hb)
    (hguide (hm a ha) (hm b hb) he)

/-- The extended south overlap is embedded under the actual guide-cylinder
embedding. -/
theorem SmoothDoubleTubeNeckData.inj_core_neck2_extended (hε : N.ε₂≤1/16)
    (hguide : Set.InjOn N.ψ₂ (smoothNeckGuideCylinder N.ε₂)) :
    Set.InjOn N.toAnnularCInfFramedSphere.core {w : SphereS2 | |w.1 2+1/2|<9/64} := by
  intro a ha b hb he
  rw [N.core_eq_neck2_extended a ha,N.core_eq_neck2_extended b hb] at he
  have hm (w : SphereS2) (hw : |w.1 2+1/2|<9/64) :
      neckModelMapZ (-1/2) N.ε₂ (w.1,0) ∈ smoothNeckGuideCylinder N.ε₂ := by
    have hd : |w.1 2-(-1/2)|≤9/64 := by rw [show (-(1:ℝ)/2) = -(1/2) by ring,sub_neg_eq_add]; exact hw.le
    obtain ⟨_,h2,h3,h4⟩ := neckModelMapZ_blendCylinder (c:=-1/2) (Or.inr rfl)
      N.hε₂_pos hε w 0 hd (by simp <;> norm_num)
    exact ⟨h2.le,h3.le,h4.le⟩
  have hlat (w : SphereS2) (hw : |w.1 2+1/2|<9/64) : |w.1 2|<1 := by
    exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hw).1],by linarith [(abs_lt.mp hw).2]⟩
  exact neckModelMapZ_core_injOn (-1/2) N.ε₂ (hlat a ha) (hlat b hb)
    (hguide (hm a ha) (hm b hb) he)

/-- No north-neck collision with a retained point in either adjacent overlap.
This discharges the near-seam part of the family's avoid-rest requirement. -/
theorem SmoothDoubleTubeNeckData.neck1_avoid_retained_overlap
    (hε : N.ε₁≤1/16) (hguide : Set.InjOn N.ψ₁ (smoothNeckGuideCylinder N.ε₁))
    (a b : SphereS2) (ha : |a.1 2-1/2|≤1/8)
    (hb : |b.1 2-1/2|<9/64)
    (hbout : 1/8 < |b.1 2-1/2|) :
    N.toAnnularCInfFramedSphere.core a ≠ N.toAnnularCInfFramedSphere.core b := by
  intro he
  have h := N.inj_core_neck1_extended hε hguide
    (ha.trans_lt (by norm_num : (1/8:ℝ)<9/64)) hb he
  subst b
  linarith

/-- No south-neck collision with a retained point in either adjacent overlap. -/
theorem SmoothDoubleTubeNeckData.neck2_avoid_retained_overlap
    (hε : N.ε₂≤1/16) (hguide : Set.InjOn N.ψ₂ (smoothNeckGuideCylinder N.ε₂))
    (a b : SphereS2) (ha : |a.1 2+1/2|≤1/8)
    (hb : |b.1 2+1/2|<9/64)
    (hbout : 1/8 < |b.1 2+1/2|) :
    N.toAnnularCInfFramedSphere.core a ≠ N.toAnnularCInfFramedSphere.core b := by
  intro he
  have h := N.inj_core_neck2_extended hε hguide
    (ha.trans_lt (by norm_num : (1/8:ℝ)<9/64)) hb he
  subst b
  linarith

end Bands

#print axioms SmoothDoubleTubeNeckData.core_eq_neck1_extended
#print axioms SmoothDoubleTubeNeckData.core_eq_neck2_extended
#print axioms SmoothDoubleTubeNeckData.inj_core_neck1_extended
#print axioms SmoothDoubleTubeNeckData.inj_core_neck2_extended
#print axioms SmoothDoubleTubeNeckData.neck1_avoid_retained_overlap
#print axioms SmoothDoubleTubeNeckData.neck2_avoid_retained_overlap

end Poincare4DModern.Outer
