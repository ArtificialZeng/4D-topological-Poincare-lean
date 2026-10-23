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
variable {n : ℕ}
variable (sign : Fin n → Bool) (k : Fin n) (W R : ℝ)
variable (hscope : univ ×ˢ closedBall (0 : Plane) W ⊆ originalOpenCoordinates sign k)
variable (hR : 0<R) (hRW : R<W)
variable (hsmall : ExplicitFiniteGeneratorTubes.radius sign k < R)

def annulusNormal (q : NormalDirection) (u : unitInterval) : ball (0 : Plane) W :=
  ⟨(ExplicitFiniteGeneratorTubes.radius sign k +
      (R-ExplicitFiniteGeneratorTubes.radius sign k)*(u:ℝ)) • (q:Plane),by
    have hr := (ExplicitFiniteGeneratorTubes.radius_pos sign k).le
    have hb : 0 ≤ ExplicitFiniteGeneratorTubes.radius sign k +
        (R-ExplicitFiniteGeneratorTubes.radius sign k)*(u:ℝ) :=
      add_nonneg hr (mul_nonneg (sub_nonneg.mpr hsmall.le) u.property.1)
    rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg hb,norm_direction,mul_one]
    have hle := mul_le_of_le_one_right (sub_nonneg.mpr hsmall.le) u.property.2
    linarith⟩

theorem annulusNormal_norm (q : NormalDirection) (u : unitInterval) :
    ‖(annulusNormal sign k W R hRW hsmall q u : Plane)‖ =
      ExplicitFiniteGeneratorTubes.radius sign k +
        (R-ExplicitFiniteGeneratorTubes.radius sign k)*(u:ℝ) := by
  dsimp only [annulusNormal]
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg,norm_direction,mul_one]
  exact add_nonneg (ExplicitFiniteGeneratorTubes.radius_pos sign k).le
    (mul_nonneg (sub_nonneg.mpr hsmall.le) u.property.1)

theorem annulusNormal_bounds (q : NormalDirection) (u : unitInterval) :
    ExplicitFiniteGeneratorTubes.radius sign k ≤
        ‖(annulusNormal sign k W R hRW hsmall q u : Plane)‖ ∧
      ‖(annulusNormal sign k W R hRW hsmall q u : Plane)‖ ≤ R := by
  rw [annulusNormal_norm]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hsmall.le) u.property.1)
  · have hle := mul_le_of_le_one_right (sub_nonneg.mpr hsmall.le) u.property.2
    linarith

theorem portRay_one (z : loopCircle) (q : NormalDirection) (u : unitInterval) :
    portRay sign k W R hscope hR hRW hsmall (z,(q,(u,1))) =
      (widePositiveChart sign k W hscope (z,annulusNormal sign k W R hRW hsmall q u)).val := by
  let a := ExplicitFiniteGeneratorTubes.radius sign k/R
  let ha : 0<a := div_pos (ExplicitFiniteGeneratorTubes.radius_pos sign k) hR
  let ha1 : a<1 := (div_lt_one hR).mpr hsmall
  have hs : (ActualPortRaySquare.toSquare a ha ha1 (u,1)).2 = 1 :=
    Subtype.ext (congrArg Prod.snd (ActualPortRaySquare.time_one a (u:ℝ)))
  have hx : ((ActualPortRaySquare.toSquare a ha ha1 (u,1)).1:ℝ) = a+(1-a)*(u:ℝ) :=
    congrArg Prod.fst (ActualPortRaySquare.time_one a (u:ℝ))
  change blockRay sign (widePositiveChart sign k W hscope
    (z,normalPoint W R hR hRW q (ActualPortRaySquare.toSquare a ha ha1 (u,1)).1),
    (ActualPortRaySquare.toSquare a ha ha1 (u,1)).2) = _
  rw [hs,blockRay_one]
  have hn : normalPoint W R hR hRW q (ActualPortRaySquare.toSquare a ha ha1 (u,1)).1 =
      annulusNormal sign k W R hRW hsmall q u := by
    apply Subtype.ext
    dsimp only [normalPoint,annulusNormal]
    rw [hx]
    congr 1
    dsimp [a]
    field_simp
  rw [hn]

#print axioms portRay_one
end Poincare4D.ActualOriginalPortRay
