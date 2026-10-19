import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! Restrict a genuine open partial homeomorphism to corresponding literal
fibers. A point of its source fiber supplies the two necessary fallback
values; no global equality of the functions outside the chart is assumed.
Consumer: actual bottom/top regular-level charts of the native capped W. -/

noncomputable section
set_option autoImplicit false
open Set

namespace Poincare4D.NativeLevelRestriction

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable (e : OpenPartialHomeomorph X Y) (f : X → Z) (g : Y → Z) (c : Z)
variable (h : ∀ x ∈ e.source, g (e x) = f x)
variable (x₀ : X) (hx₀ : x₀ ∈ e.source) (hc₀ : f x₀ = c)

def forward : {x : X // f x = c} → {y : Y // g y = c} := by
  classical
  exact fun x => if hx : x.val ∈ e.source then
    ⟨e x.val, (h x.val hx).trans x.property⟩ else
    ⟨e x₀, (h x₀ hx₀).trans hc₀⟩

def backward : {y : Y // g y = c} → {x : X // f x = c} := by
  classical
  exact fun y => if hy : y.val ∈ e.target then
    ⟨e.symm y.val, by
      rw [← h (e.symm y.val) (e.map_target hy), e.right_inv hy]
      exact y.property⟩ else ⟨x₀, hc₀⟩

theorem forward_val (x : {x : X // f x = c}) (hx : x.val ∈ e.source) :
    (forward e f g c h x₀ hx₀ hc₀ x).val = e x.val := by
  classical
  simp only [forward, dite_eq_left hx]

theorem backward_val (y : {y : Y // g y = c}) (hy : y.val ∈ e.target) :
    (backward e f g c h x₀ hc₀ y).val = e.symm y.val := by
  classical
  simp only [backward, dite_eq_left hy]

/-- Actual chart restriction to literal fibers, with source/target exactly
the inverse images of the original source/target under subtype inclusion. -/
def levelRestriction : OpenPartialHomeomorph {x : X // f x = c} {y : Y // g y = c} where
  toFun := forward e f g c h x₀ hx₀ hc₀
  invFun := backward e f g c h x₀ hc₀
  source := Subtype.val ⁻¹' e.source
  target := Subtype.val ⁻¹' e.target
  map_source' := by
    intro x hx
    change (forward e f g c h x₀ hx₀ hc₀ x).val ∈ e.target
    rw [forward_val e f g c h x₀ hx₀ hc₀ x hx]
    exact e.map_source hx
  map_target' := by
    intro y hy
    change (backward e f g c h x₀ hc₀ y).val ∈ e.source
    rw [backward_val e f g c h x₀ hc₀ y hy]
    exact e.map_target hy
  left_inv' := by
    intro x hx
    apply Subtype.ext
    have he : (forward e f g c h x₀ hx₀ hc₀ x).val ∈ e.target := by
      rw [forward_val e f g c h x₀ hx₀ hc₀ x hx]
      exact e.map_source hx
    rw [backward_val e f g c h x₀ hc₀ _ he,
      forward_val e f g c h x₀ hx₀ hc₀ x hx, e.left_inv hx]
  right_inv' := by
    intro y hy
    apply Subtype.ext
    have he : (backward e f g c h x₀ hc₀ y).val ∈ e.source := by
      rw [backward_val e f g c h x₀ hc₀ y hy]
      exact e.map_target hy
    rw [forward_val e f g c h x₀ hx₀ hc₀ _ he,
      backward_val e f g c h x₀ hc₀ y hy, e.right_inv hy]
  open_source := e.open_source.preimage continuous_subtype_val
  open_target := e.open_target.preimage continuous_subtype_val
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : Continuous (fun x : {x : {x : X // f x = c} // x.val ∈ e.source} =>
        e x.val.val) := e.continuousOn.comp_continuous
          (continuous_subtype_val.comp continuous_subtype_val) (fun x => x.property)
    have H : Continuous (fun x : {x : {x : X // f x = c} // x.val ∈ e.source} =>
        (⟨e x.val.val, (h x.val.val x.property).trans x.val.property⟩ : {y : Y // g y = c})) :=
      he.subtype_mk _
    exact H.congr (fun x => by
      apply Subtype.ext
      exact (forward_val e f g c h x₀ hx₀ hc₀ x.val x.property).symm)
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : Continuous (fun y : {y : {y : Y // g y = c} // y.val ∈ e.target} =>
        e.symm y.val.val) := e.symm.continuousOn.comp_continuous
          (continuous_subtype_val.comp continuous_subtype_val) (fun y => y.property)
    have H : Continuous (fun y : {y : {y : Y // g y = c} // y.val ∈ e.target} =>
        (⟨e.symm y.val.val, by
          rw [← h (e.symm y.val.val) (e.map_target y.property), e.right_inv y.property]
          exact y.val.property⟩ : {x : X // f x = c})) := he.subtype_mk _
    exact H.congr (fun y => by
      apply Subtype.ext
      exact (backward_val e f g c h x₀ hc₀ y.val y.property).symm)

@[simp] theorem levelRestriction_source :
    (levelRestriction e f g c h x₀ hx₀ hc₀).source = Subtype.val ⁻¹' e.source := rfl

@[simp] theorem levelRestriction_target :
    (levelRestriction e f g c h x₀ hx₀ hc₀).target = Subtype.val ⁻¹' e.target := rfl

theorem levelRestriction_apply_val (x : {x : X // f x = c}) (hx : x.val ∈ e.source) :
    (levelRestriction e f g c h x₀ hx₀ hc₀ x).val = e x.val :=
  forward_val e f g c h x₀ hx₀ hc₀ x hx

theorem levelRestriction_symm_apply_val (y : {y : Y // g y = c})
    (hy : y.val ∈ e.target) :
    ((levelRestriction e f g c h x₀ hx₀ hc₀).symm y).val = e.symm y.val :=
  backward_val e f g c h x₀ hc₀ y hy

theorem anchor_mem_source :
    (⟨x₀, hc₀⟩ : {x : X // f x = c}) ∈ (levelRestriction e f g c h x₀ hx₀ hc₀).source := hx₀

end Poincare4D.NativeLevelRestriction
