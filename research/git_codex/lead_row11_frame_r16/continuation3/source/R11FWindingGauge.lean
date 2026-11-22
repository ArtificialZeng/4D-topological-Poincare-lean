import R11FAnnularGauge
import Poincare4D.CircleDegreeWinding
import Poincare4D.FreeNormalLoopClassification

noncomputable section

namespace Poincare4D.R11F

open Set Metric Topology
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.LocalDegree
open FramingInvariant CircleDegreeWinding NativeWindingTransport CircleHomologyWinding

/-- Use the positive radial dilation, so both annular boundary loops are
measured in precisely the same angular coordinate. -/
def unitGaugeCircle {r : ℝ} (hr : 0 < r) : GaugeCircle r ≃ₜ Circle where
  toFun z := ⟨(1 / (r : ℂ)) * z.val,by
    exact mem_sphere_zero_iff_norm.mpr (show ‖(1 / (r : ℂ)) * z.val‖ = 1 from by
      rw [norm_mul,norm_div,norm_one,Complex.norm_real,
        Real.norm_of_nonneg hr.le,mem_sphere_zero_iff_norm.mp z.property]
      field_simp)⟩
  invFun z := ⟨(r : ℂ) * z.val,by
    rw [mem_sphere_zero_iff_norm,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le,
      Circle.norm_coe,mul_one]⟩
  left_inv := by
    intro z
    apply Subtype.ext
    change (r : ℂ) * ((1 / (r : ℂ))*z.val) = z.val
    have h : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
  right_inv := by
    intro z
    apply Subtype.ext
    change (1 / (r : ℂ)) * ((r : ℂ) * z.val) = z.val
    have h : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
  continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.mul continuous_subtype_val).subtype_mk _

private def angularModel : loopCircle ≃ₜ Circle :=
  AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero

private def gaugedAngle {r : ℝ} (hr : 0 < r) (φ : C(GaugeCircle r,Circle)) :
    C(loopCircle,loopCircle) :=
  (angularModel.symm : C(Circle,loopCircle)).comp
    (φ.comp (((unitGaugeCircle hr).trans angularModel.symm).symm : C(loopCircle,GaugeCircle r)))

def gaugeWinding {r : ℝ} (hr : 0 < r) (φ : C(GaugeCircle r,Circle)) : ℤ :=
  AddCircle.windingNumber (FundamentalGroup.fromPath ⟦baseCircleLoop.map (gaugedAngle hr φ).continuous⟧)

private theorem gaugedAngle_homotopic_iff {r : ℝ} (hr : 0 < r)
    (φ ψ : C(GaugeCircle r,Circle)) :
    (gaugedAngle hr φ).Homotopic (gaugedAngle hr ψ) ↔ φ.Homotopic ψ := by
  let e := (unitGaugeCircle hr).trans angularModel.symm
  constructor
  · rintro ⟨H⟩
    let hmap : C(unitInterval × GaugeCircle r,Circle) :=
      (angularModel : C(loopCircle,Circle)).comp
        (H.toContinuousMap.comp ⟨fun tx : unitInterval × GaugeCircle r => (tx.1,e tx.2),
          continuous_fst.prodMk (e.continuous.comp continuous_snd)⟩)
    refine ⟨{toContinuousMap := hmap, map_zero_left := ?_, map_one_left := ?_}⟩
    · intro z
      change angularModel (H (0,e z)) = φ z
      rw [H.apply_zero]
      change angularModel (angularModel.symm (φ (e.symm (e z)))) = φ z
      rw [e.symm_apply_apply,angularModel.apply_symm_apply]
    · intro z
      change angularModel (H (1,e z)) = ψ z
      rw [H.apply_one]
      change angularModel (angularModel.symm (ψ (e.symm (e z)))) = ψ z
      rw [e.symm_apply_apply,angularModel.apply_symm_apply]
  · rintro ⟨H⟩
    exact ⟨(ContinuousMap.Homotopy.refl (angularModel.symm : C(Circle,loopCircle))).comp
      (H.comp (ContinuousMap.Homotopy.refl (e.symm : C(loopCircle,GaugeCircle r))))⟩

/-- For oriented unit-vector framing gauges, the exact relative shell
criterion is equality of the two measured integer windings. -/
theorem relativeGaugeExtension_iff_winding {r : ℝ} (hr : 0 < r)
    (φ ψ : C(GaugeCircle r,Circle)) :
    RelativeGaugeExtension hr φ ψ ↔ gaugeWinding hr φ = gaugeWinding hr ψ := by
  rw [relativeGaugeExtension_iff_homotopic,← gaugedAngle_homotopic_iff hr φ ψ]
  constructor
  · rintro ⟨H⟩
    let e := ComplexBoundaryDegree.circleCoordinates
    have hd := euclideanSphereDegree_eq_of_homotopy
      ((ContinuousMap.Homotopy.refl (e : C(loopCircle,EuclideanSphere 1))).comp
        (H.comp (ContinuousMap.Homotopy.refl (e.symm : C(EuclideanSphere 1,loopCircle)))))
    change euclideanSphereDegree (conjugateMap e (gaugedAngle hr φ)) =
      euclideanSphereDegree (conjugateMap e (gaugedAngle hr ψ)) at hd
    rw [degree_eq_native_winding,degree_eq_native_winding,
      standardCircleLoop_eq_baseCircleLoop] at hd
    exact hd
  · intro h
    exact FreeNormalLoopClassification.circleMaps_homotopic_of_native_winding_eq _ _ h

/-- A single full twist cannot be inserted halfway through an oriented
normal marking. The inner gauge is constant and the outer one turns once. -/
theorem reference_full_twist_incompatible :
    ¬ RelativeGaugeExtension (by norm_num : 0 < (1 : ℝ))
      (ContinuousMap.const (GaugeCircle 1) (1 : Circle))
      (unitGaugeCircle (by norm_num : 0 < (1 : ℝ)) : C(GaugeCircle 1,Circle)) := by
  intro h
  have hw := (relativeGaugeExtension_iff_winding _ _ _).mp h
  let hr : (0 : ℝ) < 1 := by norm_num
  let g : C(GaugeCircle 1,Circle) := unitGaugeCircle hr
  have hi : gaugedAngle hr g = ContinuousMap.id loopCircle := by
    ext z
    exact ((unitGaugeCircle hr).trans angularModel.symm).apply_symm_apply z
  have hiw : gaugeWinding hr g = 1 := by
    let wt (f : C(loopCircle,loopCircle)) :=
      AddCircle.windingNumber (FundamentalGroup.fromPath ⟦baseCircleLoop.map f.continuous⟧)
    change wt (gaugedAngle hr g) = 1
    rw [hi]
    unfold wt
    have hp : baseCircleLoop.map (ContinuousMap.id loopCircle).continuous = baseCircleLoop := by
      ext t
      rfl
    rw [hp,← standardCircleLoop_eq_baseCircleLoop]
    exact winding_positiveClass
  have hcw : gaugeWinding hr (ContinuousMap.const (GaugeCircle 1) (1 : Circle)) = 0 := by
    unfold gaugeWinding
    let ν := gaugedAngle hr (ContinuousMap.const (GaugeCircle 1) (1 : Circle))
    have hp : baseCircleLoop.map ν.continuous = Path.refl (ν 0) := by
      ext t
      rfl
    change AddCircle.windingNumber (FundamentalGroup.fromPath ⟦baseCircleLoop.map ν.continuous⟧) = 0
    rw [hp]
    change AddCircle.windingNumber (1 : FundamentalGroup loopCircle (ν 0)) = 0
    simp [AddCircle.windingNumber]
  change gaugeWinding hr _ = gaugeWinding hr g at hw
  rw [hcw,hiw] at hw
  norm_num at hw

end Poincare4D.R11F
