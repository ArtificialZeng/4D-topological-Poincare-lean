import OriginalPortRayAvoidance
import OriginalPortRayPositive
import MultiportNDRPorts
import MultiportBlockTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalPortRay
open Set Metric Topology Function ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing FiniteKinkGeneratorTubes
open ActualReembeddingContract ActualKinkyBlockMappingCylinder
open ActualStageSpineRelativeCollapse ActualAttachingCoreNDR ActualBlockPortRelativeCollapse
open ActualMultiportCoreNDR
variable {n : ℕ}
variable (sign : Fin n → Bool) (k : Fin n) (W R : ℝ)
variable (hscope : univ ×ˢ closedBall (0 : Plane) W ⊆ originalOpenCoordinates sign k)
variable (hR : 0<R) (hRW : R<W)
variable (hsmall : ExplicitFiniteGeneratorTubes.radius sign k < R)

theorem wide_ne_other_originalTube {j : Fin n} (hkj : k≠j)
    (p : TubeCoordinates W) (z : loopCircle)
    (w : closedBall (0:Plane) (ExplicitFiniteGeneratorTubes.radius sign j)) :
    widePositiveChart sign k W hscope p ≠ originalPositiveTube sign j (z,w) := by
  obtain ⟨V,hV,hj⟩ := exists_original_larger_radius sign j
  have hd := wideCharts_disjoint sign hkj W V hscope hj
  have hm := originalTube_mem_region sign j V hV hj z w
  intro he
  apply disjoint_left.mp hd ⟨p,rfl⟩
  rw [he]
  exact hm

include hsmall in
theorem coordinateRay_avoids_allPortSpine (z : loopCircle) (q : NormalDirection)
    (x s : unitInterval) (hx : (0:ℝ)<x) (hs : (0:ℝ)<s) :
    coordinateRay sign k W R hscope hR hRW (z,(q,(x,s))) ∉ allPortSpine sign := by
  rintro (hc | ⟨j,z',t,he⟩)
  · exact coordinateRay_positive_away sign k W R hscope hR hRW z q x s hs hc
  · by_cases hkj : k=j
    · subst j
      apply coordinateRay_avoids_portSpine sign k W R hscope hR hRW hsmall z q x s hx hs
      exact Or.inr ⟨(z',t),he⟩
    · by_cases ht : (t:ℝ)=0
      · have ht' : t=0 := Subtype.ext ht
        rw [ht',blockRay_zero] at he
        exact coordinateRay_positive_away sign k W R hscope hR hRW z q x s hs
          (he ▸ (blockProjection sign (originalPositiveTube sign j
            (z',ExplicitFiniteGeneratorTubes.center sign j))).property)
      · have htp : (0:ℝ)<t := lt_of_le_of_ne t.property.1 (Ne.symm ht)
        have hb := blockRay_positive_base_eq sign
          (originalPositiveTube sign j (z',ExplicitFiniteGeneratorTubes.center sign j))
          (widePositiveChart sign k W hscope (z,normalPoint W R hR hRW q x)) t s htp hs he
        exact wide_ne_other_originalTube sign k W hscope hkj _ z' _ hb.symm

theorem portRay_positive_avoids_all (z : loopCircle) (q : NormalDirection)
    (u t : unitInterval) (ht : (0:ℝ)<t) :
    portRay sign k W R hscope hR hRW hsmall (z,(q,(u,t))) ∉ allPortSpine sign := by
  let a := ExplicitFiniteGeneratorTubes.radius sign k/R
  let ha : 0<a := div_pos (ExplicitFiniteGeneratorTubes.radius_pos sign k) hR
  let ha1 : a<1 := (div_lt_one hR).mpr hsmall
  have hp := ActualPortRaySquare.positive_coordinates a ha ha1 u t ht
  exact coordinateRay_avoids_allPortSpine sign k W R hscope hR hRW hsmall z q
    (ActualPortRaySquare.toSquare a ha ha1 (u,t)).1
    (ActualPortRaySquare.toSquare a ha ha1 (u,t)).2 hp.1 hp.2

theorem oldCoordinateRay_ne_other {j : Fin n} (hkj : k≠j) (V S : ℝ)
    (hj : univ ×ˢ closedBall (0:Plane) V ⊆ originalOpenCoordinates sign j)
    (hSV : S<V) (p : OldPositiveCoordinates R) (q : OldPositiveCoordinates S) :
    oldCoordinateRay sign k W R hscope hRW p ≠ oldCoordinateRay sign j V S hj hSV q := by
  intro he
  change positiveRay sign
    (widePositiveChart sign k W hscope (p.1,diskInclusion W R hRW p.2.1),p.2.2) =
      positiveRay sign (widePositiveChart sign j V hj (q.1,diskInclusion V S hSV q.2.1),q.2.2) at he
  have hb := congrArg Prod.fst (positiveRay_injective sign he)
  exact disjoint_left.mp (wideCharts_disjoint sign hkj W V hscope hj)
    ⟨_,rfl⟩ ⟨_,hb.symm⟩

theorem positivePortRay_ne_other {j : Fin n} (hkj : k≠j) (V S : ℝ)
    (hj : univ ×ˢ closedBall (0:Plane) V ⊆ originalOpenCoordinates sign j)
    (hS : 0<S) (hSV : S<V) (hjsmall : ExplicitFiniteGeneratorTubes.radius sign j < S)
    (p q : PositiveCoordinates) :
    positivePortRay sign k W R hscope hR hRW hsmall p ≠
      positivePortRay sign j V S hj hS hSV hjsmall q := by
  rw [positivePortRay_retiming,positivePortRay_retiming]
  exact oldCoordinateRay_ne_other sign k W R hscope hRW hkj V S hj hSV _ _

#print axioms portRay_positive_avoids_all
#print axioms positivePortRay_ne_other
end Poincare4D.ActualOriginalPortRay
