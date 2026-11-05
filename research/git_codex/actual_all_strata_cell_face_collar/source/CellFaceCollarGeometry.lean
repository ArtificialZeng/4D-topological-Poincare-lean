import AllStrataCellFaceCollarTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualAllStrataCellFaceCollar
open DifferentialGeometry.Topology

abbrev negativeCollar (k : ℕ) := {x : ClosedCell k // (1:ℝ)/2 < ‖x.val‖}

def collarScale (t r : ℝ) : ℝ := (1-t)+t/r

theorem collarScale_nonneg (t : unitInterval) {r : ℝ} (hr : 0<r) :
    0≤collarScale t r :=
  add_nonneg (sub_nonneg.mpr t.property.2) (div_nonneg t.property.1 hr.le)

theorem collarScale_mul (t r : ℝ) (hr : r≠0) :
    collarScale t r*r=(1-t)*r+t := by
  unfold collarScale
  rw [add_mul,div_mul_cancel₀ t hr]

theorem collarStep_norm (k : ℕ) (t : unitInterval) (x : negativeCollar k) :
    ‖collarScale t ‖x.val.val‖ • x.val.val‖=(1-(t:ℝ))*‖x.val.val‖+(t:ℝ) := by
  have hr : 0<‖x.val.val‖ := lt_trans (by norm_num) x.property
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (collarScale_nonneg t hr),
    collarScale_mul _ _ hr.ne']

def negativeCollarStep (k : ℕ) (z : unitInterval × negativeCollar k) : negativeCollar k :=
  ⟨⟨collarScale z.1 ‖z.2.val.val‖ • z.2.val.val,by
      rw [collarStep_norm]
      have hmul:=mul_nonneg (sub_nonneg.mpr z.1.property.2)
        (sub_nonneg.mpr z.2.val.property)
      nlinarith [z.1.property.1]⟩,by
    change (1:ℝ)/2 < ‖collarScale z.1 ‖z.2.val.val‖ • z.2.val.val‖
    rw [collarStep_norm]
    have hmul:=mul_nonneg z.1.property.1 (sub_nonneg.mpr z.2.val.property)
    nlinarith [z.2.property]⟩

theorem continuous_negativeCollarStep (k : ℕ) : Continuous (negativeCollarStep k) := by
  have hx : Continuous (fun z : unitInterval × negativeCollar k => z.2.val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
  have ht : Continuous (fun z : unitInterval × negativeCollar k => (z.1:ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hn : ∀z : unitInterval × negativeCollar k,‖z.2.val.val‖≠0 :=
    fun z => (lt_trans (by norm_num) z.2.property).ne'
  have hc : Continuous (fun z : unitInterval × negativeCollar k =>
      collarScale z.1 ‖z.2.val.val‖) :=
    (continuous_const.sub ht).add (ht.div hx.norm hn)
  exact (hc.smul hx).subtype_mk _ |>.subtype_mk _

theorem negativeCollarStep_zero (k : ℕ) (x : negativeCollar k) :
    negativeCollarStep k (0,x)=x := by
  apply Subtype.ext
  apply Subtype.ext
  simp [negativeCollarStep,collarScale]

theorem negativeCollarStep_radius (k : ℕ) (t : unitInterval) (x : negativeCollar k) :
    ‖(negativeCollarStep k (t,x)).val.val‖=(1-(t:ℝ))*‖x.val.val‖+(t:ℝ) :=
  collarStep_norm k t x

theorem negativeCollarStep_face (k : ℕ) (t : unitInterval) (x : negativeCollar k)
    (hx : ‖x.val.val‖=1) : negativeCollarStep k (t,x)=x := by
  apply Subtype.ext
  apply Subtype.ext
  change collarScale t ‖x.val.val‖ • x.val.val=x.val.val
  rw [hx]
  simp [collarScale]

abbrev productCollar (k : ℕ) (Y : Type) :=
  {q : ClosedCell k × Y // (1:ℝ)/2 < ‖q.1.val‖}

def productCollarStep (k : ℕ) {Y : Type} (z : unitInterval × productCollar k Y) :
    productCollar k Y :=
  let x : negativeCollar k := ⟨z.2.val.1,z.2.property⟩
  let y := negativeCollarStep k (z.1,x)
  ⟨(y.val,z.2.val.2),y.property⟩

theorem continuous_productCollarStep (k : ℕ) (Y : Type) [TopologicalSpace Y] :
    Continuous (productCollarStep k (Y:=Y)) := by
  have hx : Continuous (fun z : unitInterval × productCollar k Y =>
      (⟨z.2.val.1,z.2.property⟩ : negativeCollar k)) :=
    ((continuous_subtype_val.comp continuous_snd).fst).subtype_mk _
  have hy := (continuous_negativeCollarStep k).comp (continuous_fst.prodMk hx)
  exact ((continuous_subtype_val.comp hy).prodMk
    (continuous_subtype_val.comp continuous_snd).snd).subtype_mk _

theorem productCollarStep_zero (k : ℕ) {Y : Type} (x : productCollar k Y) :
    productCollarStep k (0,x)=x := by
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg Subtype.val (negativeCollarStep_zero k ⟨x.val.1,x.property⟩)
  · rfl

theorem productCollarStep_face (k : ℕ) {Y : Type} (t : unitInterval)
    (x : productCollar k Y) (hx : ‖x.val.1.val‖=1) : productCollarStep k (t,x)=x := by
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg Subtype.val (negativeCollarStep_face k t ⟨x.val.1,x.property⟩ hx)
  · rfl

theorem productCollarStep_radius (k : ℕ) {Y : Type} (t : unitInterval)
    (x : productCollar k Y) :
    ‖(productCollarStep k (t,x)).val.1.val‖=(1-(t:ℝ))*‖x.val.1.val‖+(t:ℝ) :=
  negativeCollarStep_radius k t ⟨x.val.1,x.property⟩

#print axioms negativeCollarStep
#print axioms continuous_productCollarStep
end Poincare4D.ActualAllStrataCellFaceCollar
