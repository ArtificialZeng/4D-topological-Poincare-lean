import PlumbingCylinderHomeomorph

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualPlumbingMappingCylinder
open Set Metric Topology unitInterval
open GlobalSelfPlumbing

lemma forward_ratio_eq (s a b : ℝ) (ha : normalRadius ≤ a)
    (hb : normalRadius ≤ b) (haR : a ≤ portRadius)
    (hm : min a b = normalRadius) :
    radiusForward s a / a = s + (1-s)*LocalPlumbingRetraction.coefficient 2 a b := by
  rw [coefficient_boundary ha hb haR hm]
  have ha0 : a ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < normalRadius) ha).ne'
  unfold radiusForward normalRadius
  field_simp
  ring

/-- The ray is precisely the reverse of the original, already constructed
plumbing homotopy, including its original zero-time projection. -/
theorem modelRay_eq_homotopy (q : CrossBoundary) (t : I) :
    modelRay q t.val = LocalPlumbingRetraction.homotopyAmbient 2
      (unitInterval.symm t,q.val.val) := by
  have h1 := forward_ratio_eq t.val ‖q.val.val.1‖ ‖q.val.val.2‖
    q.property.1 q.property.2 (cross_norm_bounds q.val).1 (boundary_min q)
  have h2 := forward_ratio_eq t.val ‖q.val.val.2‖ ‖q.val.val.1‖
    q.property.2 q.property.1 (cross_norm_bounds q.val).2.1
      (by simpa only [min_comm] using boundary_min q)
  simp only [modelRay,LocalPlumbingRetraction.homotopyAmbient,
    AffineMap.lineMap_apply_module,LocalPlumbingRetraction.retractionAmbient,
    LocalPlumbingRetraction.scaled,unitInterval.coe_symm_eq,
    Prod.fst_swap,Prod.snd_swap]
  apply Prod.ext
  · dsimp only
    rw [h1,add_smul,mul_smul]
    congr 2
    ring
  · dsimp only
    rw [h2,add_smul,mul_smul]
    congr 2
    ring

end Poincare4D.ActualPlumbingMappingCylinder
