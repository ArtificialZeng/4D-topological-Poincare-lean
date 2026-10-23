import OriginalPortRayBoundary

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalPortRay
open Set Metric Topology Function ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing FiniteKinkGeneratorTubes
open ActualReembeddingContract ActualKinkyBlockMappingCylinder
open ActualStageSpineRelativeCollapse ActualAttachingCoreNDR ActualBlockPortRelativeCollapse
open ActualPlumbingMappingCylinder (PositiveTime unitTime)
variable {n : ℕ}
variable (sign : Fin n → Bool) (k : Fin n) (W R : ℝ)
variable (hscope : univ ×ˢ closedBall (0 : Plane) W ⊆ originalOpenCoordinates sign k)
variable (hR : 0<R) (hRW : R<W)
variable (hsmall : ExplicitFiniteGeneratorTubes.radius sign k < R)

theorem coordinateRay_positive_away (z : loopCircle) (q : NormalDirection)
    (x s : unitInterval) (hs : (0:ℝ)<s) :
    coordinateRay sign k W R hscope hR hRW (z,(q,(x,s))) ∉
      range (FiniteKinkCore.coreDisk sign) := by
  let sp : PositiveTime := ⟨(s:ℝ),hs,s.property.2⟩
  have he : unitTime sp = s := Subtype.ext rfl
  have hh := positiveRay_away sign
    (widePositiveChart sign k W hscope (z,normalPoint W R hR hRW q x),sp)
  change blockRay sign
    (widePositiveChart sign k W hscope (z,normalPoint W R hR hRW q x),unitTime sp) ∉ _ at hh
  rw [he] at hh
  exact hh

theorem blockRay_positive_base_eq (b c : PositiveBoundary sign)
    (s t : unitInterval) (hs : (0:ℝ)<s) (ht : (0:ℝ)<t)
    (he : blockRay sign (b,s) = blockRay sign (c,t)) : b=c := by
  let sp : PositiveTime := ⟨(s:ℝ),hs,s.property.2⟩
  let tp : PositiveTime := ⟨(t:ℝ),ht,t.property.2⟩
  have hs' : unitTime sp=s := Subtype.ext rfl
  have ht' : unitTime tp=t := Subtype.ext rfl
  have hp : positiveRay sign (b,sp) = positiveRay sign (c,tp) := by
    change blockRay sign (b,unitTime sp) = blockRay sign (c,unitTime tp)
    rw [hs',ht']; exact he
  exact congrArg Prod.fst (positiveRay_injective sign hp)

theorem normalPoint_ne_zero (q : NormalDirection) (x : unitInterval) (hx : (0:ℝ)<x) :
    (normalPoint W R hR hRW q x : Plane) ≠ 0 := by
  intro he
  have hn := congrArg norm he
  dsimp only [normalPoint] at hn
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos hR hx),norm_direction,mul_one,norm_zero] at hn
  exact (ne_of_gt (mul_pos hR hx)) hn

include hsmall in
theorem coordinateRay_avoids_portSpine (z : loopCircle) (q : NormalDirection)
    (x s : unitInterval) (hx : (0:ℝ)<x) (hs : (0:ℝ)<s) :
    coordinateRay sign k W R hscope hR hRW (z,(q,(x,s))) ∉ portSpine sign k := by
  rintro (hc | ⟨⟨z',t⟩,he⟩)
  · exact coordinateRay_positive_away sign k W R hscope hR hRW z q x s hs hc
  · change blockRay sign (originalPositiveTube sign k
      (z',ExplicitFiniteGeneratorTubes.center sign k),t) =
        coordinateRay sign k W R hscope hR hRW (z,(q,(x,s))) at he
    by_cases ht : (t:ℝ)=0
    · have ht' : t=0 := Subtype.ext ht
      rw [ht',blockRay_zero] at he
      exact coordinateRay_positive_away sign k W R hscope hR hRW z q x s hs
        (he ▸ (blockProjection sign (originalPositiveTube sign k
          (z',ExplicitFiniteGeneratorTubes.center sign k))).property)
    · have htp : (0:ℝ)<t := lt_of_le_of_ne t.property.1 (Ne.symm ht)
      have hb := blockRay_positive_base_eq sign
        (originalPositiveTube sign k (z',ExplicitFiniteGeneratorTubes.center sign k))
        (widePositiveChart sign k W hscope (z,normalPoint W R hR hRW q x)) t s htp hs he
      rw [←wide_zero sign k W R hscope hR hRW hsmall z' q] at hb
      have hi := (isOpenEmbedding_widePositiveChart sign k W hscope).injective hb
      have hn := congrArg (fun p : loopCircle × ball (0:Plane) W => (p.2:Plane)) hi
      have hz0 : (normalPoint W R hR hRW q 0 : Plane)=0 := by
        change (R*(0:ℝ)) • (q:Plane)=0
        simp
      have hz : (normalPoint W R hR hRW q x : Plane)=0 := hn.symm.trans hz0
      exact normalPoint_ne_zero W R hR hRW q x hx hz

theorem portRay_positive_avoids (z : loopCircle) (q : NormalDirection)
    (u t : unitInterval) (ht : (0:ℝ)<t) :
    portRay sign k W R hscope hR hRW hsmall (z,(q,(u,t))) ∉ portSpine sign k := by
  let a := ExplicitFiniteGeneratorTubes.radius sign k/R
  let ha : 0<a := div_pos (ExplicitFiniteGeneratorTubes.radius_pos sign k) hR
  let ha1 : a<1 := (div_lt_one hR).mpr hsmall
  have hp := ActualPortRaySquare.positive_coordinates a ha ha1 u t ht
  exact coordinateRay_avoids_portSpine sign k W R hscope hR hRW hsmall z q
    (ActualPortRaySquare.toSquare a ha ha1 (u,t)).1
    (ActualPortRaySquare.toSquare a ha ha1 (u,t)).2 hp.1 hp.2

#print axioms portRay_positive_avoids
end Poincare4D.ActualOriginalPortRay
