import OriginalPortRayAvoidance

/-! The expanded original port rays avoid the original incoming negative
face at every positive time. This is needed to preserve the relative face
when the local ray changes are patched and blocks are glued. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalPortRay
open Set Metric Topology Function ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing FiniteKinkGeneratorTubes
open ActualReembeddingContract ActualKinkyBlockMappingCylinder ActualKinkyBlockCorner
open ActualStageSpineRelativeCollapse ActualAttachingCoreNDR
variable {n : ℕ}

/-- At positive time an original block ray lies in the incoming negative face
exactly when its original boundary base belongs to the common edge. -/
theorem blockRay_negative_iff (sign : Fin n → Bool) (b : PositiveBoundary sign)
    (s : unitInterval) (hs : (0:ℝ)<s) :
    blockRay sign (b,s) ∈ negativeFace sign ↔ b ∈ edge sign := by
  have hsne : s≠0 := fun he => (ne_of_gt hs) (congrArg Subtype.val he)
  obtain ⟨sp,_hsp,hsp⟩ := blockRay_positive sign b s hsne
  have haw : blockRay sign (b,s) ∉ range (FiniteKinkCore.coreDisk sign) := by
    rw [←hsp]
    exact positiveRay_away sign (b,sp)
  constructor
  · intro hn
    obtain ⟨m,hm,he⟩ := blockRealization_negative_surjective sign hn
    rcases hm with ⟨⟨c,t⟩,⟨hc,_⟩,rfl⟩ | ⟨c,_hc,rfl⟩
    · change blockRay sign (c,t) = blockRay sign (b,s) at he
      by_cases ht : (t:ℝ)=0
      · have ht' : t=0 := Subtype.ext ht
        rw [ht',blockRay_zero] at he
        exact False.elim (haw (he ▸ (blockProjection sign c).property))
      · have htp : (0:ℝ)<t := lt_of_le_of_ne t.property.1 (Ne.symm ht)
        have hb := blockRay_positive_base_eq sign c b t s htp hs he
        exact hb ▸ hc
    · change c.val = blockRay sign (b,s) at he
      exact False.elim (haw (he ▸ c.property))
  · intro hb
    exact blockRay_edge sign b hb s

variable (sign : Fin n → Bool) (k : Fin n) (W R : ℝ)
variable (hscope : univ ×ˢ closedBall (0 : Plane) W ⊆ originalOpenCoordinates sign k)
variable (hR : 0<R) (hRW : R<W)
variable (hsmall : ExplicitFiniteGeneratorTubes.radius sign k < R)

theorem widePositiveChart_not_negative (p : TubeCoordinates W) :
    (widePositiveChart sign k W hscope p).val ∉ negativeFace sign := by
  rw [negativeFace_eq_raw]
  rintro ⟨a,ha⟩
  exact wideBoundaryChart_avoids_collar sign k W hscope p
    ⟨(a,0),(FiniteChildOuterCollar.collar_zero sign a).trans ha⟩

theorem coordinateRay_not_negative (z : loopCircle) (q : NormalDirection)
    (x s : unitInterval) (hs : (0:ℝ)<s) :
    coordinateRay sign k W R hscope hR hRW (z,(q,(x,s))) ∉ negativeFace sign := by
  intro hn
  have hb := (blockRay_negative_iff sign
    (widePositiveChart sign k W hscope (z,normalPoint W R hR hRW q x)) s hs).mp hn
  exact widePositiveChart_not_negative sign k W hscope _ hb

theorem portRay_not_negative (z : loopCircle) (q : NormalDirection)
    (u t : unitInterval) (ht : (0:ℝ)<t) :
    portRay sign k W R hscope hR hRW hsmall (z,(q,(u,t))) ∉ negativeFace sign := by
  let a := ExplicitFiniteGeneratorTubes.radius sign k/R
  let ha : 0<a := div_pos (ExplicitFiniteGeneratorTubes.radius_pos sign k) hR
  let ha1 : a<1 := (div_lt_one hR).mpr hsmall
  have hp := ActualPortRaySquare.positive_coordinates a ha ha1 u t ht
  exact coordinateRay_not_negative sign k W R hscope hR hRW z q
    (ActualPortRaySquare.toSquare a ha ha1 (u,t)).1
    (ActualPortRaySquare.toSquare a ha ha1 (u,t)).2 hp.2

#print axioms blockRay_negative_iff
#print axioms portRay_not_negative
end Poincare4D.ActualOriginalPortRay
