import TriadPresentation

/-! Nonempty collar-comparison CHECK ONLY. This is deliberately not advertised
as either of the required full R2 relative-presentation instances. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open Poincare4D
namespace Poincare4D.CompactTriadInterfaceR2
variable {B : Type} [TopologicalSpace B]

/-- The regular sublevel of height c in a product. -/
def productCutR2 (B : Type) [TopologicalSpace B] (c : ℝ) : Set (B × unitInterval) :=
  {x | (x.2 : ℝ) ≤ c}

/-- A characteristic product copy is reparametrized onto the regular cut.
It is NOT the literal inclusion of that same entire copy in the final product. -/
def productCutHomeomorphR2 (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
    (B × unitInterval) ≃ₜ productCutR2 B c where
  toFun x := ⟨(x.1, ⟨c * (x.2 : ℝ), by
    constructor
    · exact mul_nonneg hc.le x.2.property.1
    · nlinarith [x.2.property.1, x.2.property.2]⟩), by
      change c * (x.2 : ℝ) ≤ c
      nlinarith [x.2.property.2]⟩
  invFun x := (x.val.1, ⟨(x.val.2 : ℝ)/c, by
    constructor
    · exact div_nonneg x.val.2.property.1 hc.le
    · exact (div_le_one hc).mpr x.property⟩)
  left_inv := by
    intro x
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      dsimp
      field_simp
  right_inv := by
    intro x
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      dsimp
      field_simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The regular collar explicitly moves the former outgoing level from c to 1. -/
def productTransportR2 (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    C(unitInterval × (B × unitInterval), B × unitInterval) where
  toFun z := (z.2.1, ⟨((1-(z.1 : ℝ))*c+(z.1 : ℝ))*(z.2.2 : ℝ), by
    have hu := z.1.property
    have ht := z.2.2.property
    have ha : 0 ≤ (1-(z.1 : ℝ))*c+(z.1 : ℝ) :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) hc) hu.1
    have hb : (1-(z.1 : ℝ))*c+(z.1 : ℝ) ≤ 1 := by nlinarith [hu.1, hu.2]
    constructor
    · exact mul_nonneg ha ht.1
    · nlinarith [ht.1, ht.2]⟩)
  continuous_toFun := by fun_prop

theorem productTransport_startR2 (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (x : B × unitInterval) :
    productTransportR2 c hc.le hc1 (0,x) = (productCutHomeomorphR2 c hc hc1 x).val := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext; simp [productTransportR2, productCutHomeomorphR2]

theorem productTransport_endR2 (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (x : B × unitInterval) : productTransportR2 c hc hc1 (1,x) = x := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext; simp [productTransportR2]

theorem productTransport_lowerR2 (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (t : unitInterval) (p : B) : productTransportR2 c hc hc1 (t,(p,0)) = (p,0) := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext; simp [productTransportR2]

/-- A genuine compact five-dimensional product underlying the collar test.
This does not endow it with the full required triad/handle records. -/
abbrev collarTestSpaceR2 := Sphere4 × unitInterval
example : CompactSpace collarTestSpaceR2 := inferInstance

def spherePointR2 : Sphere4 :=
  ⟨EuclideanSpace.single 0 (1 : ℝ), by simp [EuclideanSpace.single, PiLp.norm_single]⟩

/-- Explicitly exhibits the two different images which R1 had wrongly equated. -/
theorem collarTest_moves_upperR2 :
    productTransportR2 (B := Sphere4) (2/3) (by norm_num) (by norm_num)
      (0,(spherePointR2,1)) ≠ (spherePointR2,1) := by
  intro h
  have he := congrArg (fun x : Sphere4 × unitInterval => (x.2 : ℝ)) h
  norm_num [productTransportR2] at he

end Poincare4D.CompactTriadInterfaceR2
