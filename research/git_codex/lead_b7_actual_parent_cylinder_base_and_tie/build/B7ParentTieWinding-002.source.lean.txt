import B7ParentTieProjection
import Poincare4D.FiniteTubeCoreCoordinates
import Mathlib.Topology.Covering.AddCircle

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function
open DifferentialGeometry.Topology unitInterval
namespace Poincare4D.B7ParentTie

open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open BoundaryPeriodicLocal (longitudinal closed_radii)
open TwoKinkGeneratorTubes (oldLocalCore oldOutsideCore)
open BlockSpineConstruction (localCoordinates)

def radiusParameters (s : Bool) (t : unitInterval) : BoundaryPeriodicLocal.Coordinates :=
  BoundaryPeriodicLocal.localCoordinates s (longitudinal s t,0,0)

theorem continuous_radiusParameters (s : Bool) : Continuous (radiusParameters s) :=
  (BoundaryPeriodicLocal.localCoordinates s).continuous.comp
    ((by unfold longitudinal; fun_prop : Continuous (longitudinal s)).prodMk continuous_const)

theorem oldLocalCore_coordinates (s : Bool) (t : unitInterval) :
    (localCoordinates s (oldLocalCore s t) : Ambient) =
      BoundaryPeriodicLocal.polarMap (radiusParameters s t) := by
  unfold oldLocalCore
  change (localCoordinates s ((localCoordinates s).symm _) : Ambient) = _
  rw [Homeomorph.apply_symm_apply]
  rfl

theorem oldLocalCore_difference (s : Bool) (t : unitInterval) :
    ‖(localCoordinates s (oldLocalCore s t) : Ambient).1‖ -
        ‖(localCoordinates s (oldLocalCore s t) : Ambient).2‖ = (radiusParameters s t).1 := by
  rw [oldLocalCore_coordinates]
  have hb := closed_radii (BoundaryPeriodicLocal.sigma_mem_of_between s (longitudinal s t) 0 0
    (BoundaryPeriodicLocal.longitudinal_mem s t) (by simpa using gap_pos))
  change ‖LocalPlumbingBoundary.firstRadius normalRadius (radiusParameters s t).1 •
      (Circle.exp (radiusParameters s t).2.1 : ℂ)‖ -
    ‖LocalPlumbingBoundary.secondRadius normalRadius (radiusParameters s t).1 •
      (Circle.exp (radiusParameters s t).2.2 : ℂ)‖ = _
  have h₁ : 0 ≤ LocalPlumbingBoundary.firstRadius normalRadius (radiusParameters s t).1 :=
    B7CylinderRim.N_pos.le.trans hb.1
  have h₂ : 0 ≤ LocalPlumbingBoundary.secondRadius normalRadius (radiusParameters s t).1 :=
    B7CylinderRim.N_pos.le.trans hb.2.1
  rw [norm_smul,norm_smul,Circle.norm_coe,Circle.norm_coe,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg h₁,abs_of_nonneg h₂]
  exact LocalPlumbingBoundary.radius_difference _ _

theorem radiusParameters_zero (s : Bool) : (radiusParameters s 0).1 = gap := by
  rw [radiusParameters,BoundaryPeriodicLocal.longitudinal_zero,
    BoundaryPeriodicLocal.coordinates_left s 0 0 (by simpa using gap_pos)]

theorem radiusParameters_one (s : Bool) : (radiusParameters s 1).1 = -gap := by
  rw [radiusParameters,BoundaryPeriodicLocal.longitudinal_one,
    BoundaryPeriodicLocal.coordinates_right s 0 0 (by simpa using gap_pos)]

def localTime (t : unitInterval) : unitInterval := Set.projIcc 0 1 zero_le_one (2*t.val)

theorem continuous_localTime : Continuous localTime :=
  continuous_projIcc.comp (continuous_subtype_val.const_mul _)

def seed (s : Bool) : C(unitInterval,ℝ) :=
  ⟨fun t => clampTurn (radiusParameters s (localTime t)).1,
    (by unfold clampTurn; fun_prop : Continuous clampTurn).comp
      (continuous_fst.comp ((continuous_radiusParameters s).comp continuous_localTime))⟩

theorem seed_zero (s : Bool) : seed s 0 = 0 := by
  change clampTurn (radiusParameters s (localTime 0)).1 = 0
  have h : localTime 0 = 0 := Subtype.ext (by norm_num [localTime])
  rw [h,radiusParameters_zero]
  exact clampTurn_zero le_rfl

theorem seed_one (s : Bool) : seed s 1 = 1 := by
  change clampTurn (radiusParameters s (localTime 1)).1 = 1
  have h : localTime 1 = 1 := Subtype.ext (by norm_num [localTime])
  rw [h,radiusParameters_one]
  exact clampTurn_one le_rfl

theorem seed_projects {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (t : unitInterval) :
    projection sign k (ExplicitFiniteGeneratorTubes.coreCircle sign k (t.val : loopCircle)) =
      (seed (sign k) t : loopCircle) := by
  rw [ExplicitFiniteGeneratorTubes.coreCircle_eq_original]
  by_cases ht : t.val ≤ 1/2
  · have he : (localTime t).val / 2 = t.val := by
      unfold localTime
      rw [Set.projIcc_of_mem _ ⟨by linarith [t.property.1],by linarith⟩]
      change 2*t.val/2 = t.val
      ring
    rw [← he,FiniteKinkGeneratorTubes.coreCircle_first_half,projection_local,ite_eq_left rfl]
    congr 1
    rw [score,oldLocalCore_difference]
    rfl
  · let w : unitInterval := ⟨2*t.val-1,by constructor <;> linarith [t.property.2]⟩
    have he : (1+w.val)/2 = t.val := by dsimp [w]; ring
    have hw : localTime t = 1 := by
      unfold localTime
      rw [Set.projIcc_of_right_le _ (by linarith)]
      rfl
    rw [← he,FiniteKinkGeneratorTubes.coreCircle_second_half,projection_outside]
    have hy : seed (sign k) t = 1 := by
      change clampTurn (radiusParameters (sign k) (localTime t)).1 = 1
      rw [hw,radiusParameters_one]
      exact clampTurn_one le_rfl
    rw [hy,AddCircle.coe_period]

/-- A family of closed loops which starts with a lift of displacement
one still hits the selected half-turn at its far end. -/
theorem half_of_closed_track (H : C(unitInterval × unitInterval,loopCircle))
    (f : C(unitInterval,ℝ))
    (h₀ : ∀ a, H (0,a) = (f a : loopCircle))
    (hclosed : ∀ r, H (r,1) = H (r,0)) (hstep : f 1 - f 0 = 1) :
    ∃ a : unitInterval, H (1,a) = ((1/2:ℝ) : loopCircle) := by
  let cov : IsCoveringMap (fun x : ℝ => (x : loopCircle)) := AddCircle.isCoveringMap_coe (1:ℝ)
  let L := cov.liftHomotopy H f h₀
  have hL (r a : unitInterval) : (L (r,a) : loopCircle) = H (r,a) :=
    congrFun (cov.liftHomotopy_lifts H f h₀) (r,a)
  let d := fun r : unitInterval => L (r,1)-L (r,0)
  have hc : Continuous d := (L.continuous.comp (continuous_id.prodMk continuous_const)).sub
    (L.continuous.comp (continuous_id.prodMk continuous_const))
  have hzero (r : unitInterval) : (d r : loopCircle) = 0 := by
    change ((L (r,1)-L (r,0) : ℝ) : loopCircle) = 0
    rw [AddCircle.coe_sub,hL,hL,hclosed,sub_self]
  have he := cov.const_of_comp hc (fun r r' => (hzero r).trans (hzero r').symm) 1 0
  have h1 : L (1,1)-L (1,0) = 1 := by
    change d 1 = 1
    rw [he]
    change L (0,1)-L (0,0) = 1
    rw [cov.liftHomotopy_zero,cov.liftHomotopy_zero]
    exact hstep
  let j : ℤ := ⌈L (1,0)-1/2⌉
  have hja : L (1,0)-1/2 ≤ (j : ℝ) := Int.le_ceil _
  have hjb : (j : ℝ) < L (1,0)-1/2+1 := Int.ceil_lt_add_one _
  have hm : (j : ℝ)+1/2 ∈ Icc (L (1,0)) (L (1,1)) := by constructor <;> linarith
  have hi := intermediate_value_univ (0 : unitInterval) 1 (f := fun a => L (1,a))
    (L.continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨a,ha⟩ := hi hm
  refine ⟨a,?_⟩
  rw [← hL,show L (1,a) = (j : ℝ)+1/2 from ha,AddCircle.coe_add]
  have hj : ((j : ℝ) : loopCircle) = 0 := (AddCircle.coe_eq_zero_iff (1:ℝ)).2
    ⟨j,by simp⟩
  rw [hj,zero_add]

end Poincare4D.B7ParentTie
