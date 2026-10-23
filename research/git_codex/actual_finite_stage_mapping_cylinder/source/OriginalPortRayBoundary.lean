import OriginalPortRay

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalPortRay
open Set Metric Topology Function ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing FiniteKinkGeneratorTubes
open ActualReembeddingContract ActualKinkyBlockMappingCylinder
open ActualStageSpineRelativeCollapse ActualAttachingCoreNDR ActualBlockPortRelativeCollapse
variable {n : ℕ}
variable (sign : Fin n → Bool) (k : Fin n) (W R : ℝ)
variable (hscope : univ ×ˢ closedBall (0 : Plane) W ⊆ originalOpenCoordinates sign k)
variable (hR : 0<R) (hRW : R<W)

/-- The literal radial parameter in the WHOLE original normal disk. -/
def seamNormal (q : NormalDirection) (t : unitInterval) :
    closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign k) :=
  ⟨(ExplicitFiniteGeneratorTubes.radius sign k*(t:ℝ)) • (q:Plane),by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (ExplicitFiniteGeneratorTubes.radius_pos sign k).le t.property.1),
      norm_direction,mul_one]
    exact mul_le_of_le_one_right (ExplicitFiniteGeneratorTubes.radius_pos sign k).le t.property.2⟩

variable (hsmall : ExplicitFiniteGeneratorTubes.radius sign k < R)

def portRay : C(Coordinates,Block sign) :=
  expandedRay sign k W R hscope hR hRW (ExplicitFiniteGeneratorTubes.radius sign k/R)
    (div_pos (ExplicitFiniteGeneratorTubes.radius_pos sign k) hR) ((div_lt_one hR).mpr hsmall)

include hsmall in
theorem wide_zero (z : loopCircle) (q : NormalDirection) :
    widePositiveChart sign k W hscope (z,normalPoint W R hR hRW q 0) =
      originalPositiveTube sign k (z,ExplicitFiniteGeneratorTubes.center sign k) := by
  apply Subtype.ext
  change (widePositiveChart sign k W hscope (z,normalPoint W R hR hRW q 0)).val =
    ExplicitFiniteGeneratorTubes.tube sign k (z,ExplicitFiniteGeneratorTubes.center sign k)
  have hn : normalPoint W R hR hRW q 0 =
      ⟨(ExplicitFiniteGeneratorTubes.center sign k).val,mem_ball_zero_iff.mpr
        ((mem_closedBall_zero_iff.mp (ExplicitFiniteGeneratorTubes.center sign k).property).trans_lt
          (hsmall.trans hRW))⟩ := by
    apply Subtype.ext
    change (R*(0:ℝ)) • (q:Plane) = 0
    simp
  rw [hn]
  exact widePositiveChart_restrict sign k W hscope (hsmall.trans hRW)
    z (ExplicitFiniteGeneratorTubes.center sign k)

theorem portRay_inner (z : loopCircle) (q : NormalDirection) (t : unitInterval) :
    portRay sign k W R hscope hR hRW hsmall (z,(q,(0,t))) =
      ExplicitFiniteGeneratorTubes.tube sign k (z,seamNormal sign k q t) := by
  let a := ExplicitFiniteGeneratorTubes.radius sign k/R
  let ha : 0<a := div_pos (ExplicitFiniteGeneratorTubes.radius_pos sign k) hR
  let ha1 : a<1 := (div_lt_one hR).mpr hsmall
  have hs : (ActualPortRaySquare.toSquare a ha ha1 (0,t)).2 = 1 :=
    Subtype.ext (congrArg Prod.snd (ActualPortRaySquare.inner_edge a (t:ℝ)))
  have hx : ((ActualPortRaySquare.toSquare a ha ha1 (0,t)).1:ℝ) = a*(t:ℝ) :=
    congrArg Prod.fst (ActualPortRaySquare.inner_edge a (t:ℝ))
  change blockRay sign (widePositiveChart sign k W hscope
    (z,normalPoint W R hR hRW q (ActualPortRaySquare.toSquare a ha ha1 (0,t)).1),
    (ActualPortRaySquare.toSquare a ha ha1 (0,t)).2) = _
  rw [hs,blockRay_one]
  have hn : normalPoint W R hR hRW q (ActualPortRaySquare.toSquare a ha ha1 (0,t)).1 =
      ⟨(seamNormal sign k q t).val,mem_ball_zero_iff.mpr
        ((mem_closedBall_zero_iff.mp (seamNormal sign k q t).property).trans_lt (hsmall.trans hRW))⟩ := by
    apply Subtype.ext
    dsimp only [normalPoint,seamNormal]
    rw [hx]
    congr 1
    dsimp [a]
    field_simp
  rw [hn]
  exact widePositiveChart_restrict sign k W hscope (hsmall.trans hRW) z _

theorem portRay_outer (z : loopCircle) (q : NormalDirection) (t : unitInterval) :
    portRay sign k W R hscope hR hRW hsmall (z,(q,(1,t))) =
      coordinateRay sign k W R hscope hR hRW (z,(q,(1,t))) :=
  expandedRay_outer sign k W R hscope hR hRW _ _ _ z q t

theorem portRay_zero_mem (z : loopCircle) (q : NormalDirection) (u : unitInterval) :
    portRay sign k W R hscope hR hRW hsmall (z,(q,(u,0))) ∈ portSpine sign k := by
  let a := ExplicitFiniteGeneratorTubes.radius sign k/R
  let ha : 0<a := div_pos (ExplicitFiniteGeneratorTubes.radius_pos sign k) hR
  let ha1 : a<1 := (div_lt_one hR).mpr hsmall
  let sq := ActualPortRaySquare.toSquare a ha ha1 (u,0)
  change coordinateRay sign k W R hscope hR hRW (z,(q,sq)) ∈ _
  have hx : (sq.1:ℝ) = max (2*(u:ℝ)-1) 0 := congrArg Prod.fst
    (ActualPortRaySquare.time_zero a (u:ℝ))
  have hs : (sq.2:ℝ) = max (1-2*(u:ℝ)) 0 := congrArg Prod.snd
    (ActualPortRaySquare.time_zero a (u:ℝ))
  by_cases hu : (u:ℝ) ≤ 1/2
  · have hx0 : sq.1=0 := Subtype.ext (hx.trans (max_eq_right (by linarith)))
    apply Or.inr
    refine ⟨(z,sq.2),?_⟩
    change blockRay sign _ = blockRay sign _
    rw [hx0,wide_zero sign k W R hscope hR hRW hsmall]
  · have hs0 : sq.2=0 := Subtype.ext (hs.trans (max_eq_right (by linarith)))
    apply Or.inl
    have he : sq=(sq.1,0) := Prod.ext rfl hs0
    rw [he]
    exact coordinateRay_zero sign k W R hscope hR hRW z q sq.1

#print axioms portRay_inner
#print axioms portRay_zero_mem
end Poincare4D.ActualOriginalPortRay
