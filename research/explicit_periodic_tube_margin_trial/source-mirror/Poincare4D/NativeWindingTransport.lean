import Mathlib.Topology.Covering.FundamentalGroupCircle

/-!
# Native winding numbers under target translations

The statements use Mathlib's `AddCircle.windingNumber`.  Their proof uses actual
real lifts of paths and the endpoint-difference formula for that winding number.
No identification with a different degree or winding convention is assumed.
-/

open scoped unitInterval

namespace Poincare4D.NativeWindingTransport

variable {p : ℝ} [Fact (0 < p)]

/-- Translate every point of an actual loop by a fixed target-circle point. -/
def translatedLoop {x : AddCircle p} (a : AddCircle p) (γ : Path x x) :
    Path (x + a) (x + a) :=
  γ.map (continuous_id.add continuous_const)

omit [Fact (0 < p)] in
@[simp]
theorem translatedLoop_apply {x : AddCircle p} (a : AddCircle p)
    (γ : Path x x) (t : unitInterval) : translatedLoop a γ t = γ t + a := rfl

/-- Mathlib's native winding is invariant under arbitrary target translation,
including translations which change the loop's basepoint. -/
theorem windingNumber_translatedLoop {x : AddCircle p} (a : AddCircle p)
    (γ : Path x x) :
    AddCircle.windingNumber (FundamentalGroup.fromPath ⟦translatedLoop a γ⟧) =
      AddCircle.windingNumber (FundamentalGroup.fromPath ⟦γ⟧) := by
  let x₀ : ℝ := AddCircle.equivIco p 0 x
  let a₀ : ℝ := AddCircle.equivIco p 0 a
  have hx₀ : (x₀ : AddCircle p) = x := AddCircle.coe_equivIco
  have ha₀ : (a₀ : AddCircle p) = a := AddCircle.coe_equivIco
  obtain ⟨f, hf, _⟩ := (AddCircle.isCoveringMap_coe p).exists_path_lifts
    (⟨γ, γ.continuous⟩ : C(unitInterval, AddCircle p)) x₀ (γ.source.trans hx₀.symm)
  let g : C(unitInterval, ℝ) := ⟨fun t => f t + a₀, by fun_prop⟩
  have hg : ((↑) : ℝ → AddCircle p) ∘ g = translatedLoop a γ := by
    funext t
    change ((f t + a₀ : ℝ) : AddCircle p) = γ t + a
    rw [AddCircle.coe_add, ha₀]
    exact congrArg (· + a) (congrFun hf t)
  have hγ : (AddCircle.windingNumber (FundamentalGroup.fromPath ⟦γ⟧) : ℝ) =
      (f 1 - f 0) / p := AddCircle.windingNumber_eq_div γ f hf
  have hγa : (AddCircle.windingNumber
      (FundamentalGroup.fromPath ⟦translatedLoop a γ⟧) : ℝ) =
      (g 1 - g 0) / p := AddCircle.windingNumber_eq_div (translatedLoop a γ) g hg
  apply Int.cast_injective (α := ℝ)
  rw [hγa, hγ]
  change (f 1 + a₀ - (f 0 + a₀)) / p = (f 1 - f 0) / p
  congr 1
  ring

/-- Changing only the stated basepoint by its equality does not change native winding. -/
theorem windingNumber_cast {x y : AddCircle p} (γ : Path x x) (h : y = x) :
    AddCircle.windingNumber (FundamentalGroup.fromPath ⟦γ.cast h h⟧) =
      AddCircle.windingNumber (FundamentalGroup.fromPath ⟦γ⟧) := by
  subst y
  rfl

/-- Subtract a fixed target-circle point from an actual loop. -/
def subtractedLoop {x : AddCircle p} (a : AddCircle p) (γ : Path x x) :
    Path (x - a) (x - a) :=
  γ.map (continuous_id.sub continuous_const)

omit [Fact (0 < p)] in
@[simp]
theorem subtractedLoop_apply {x : AddCircle p} (a : AddCircle p)
    (γ : Path x x) (t : unitInterval) : subtractedLoop a γ t = γ t - a := rfl

/-- The subtraction version retains arbitrary starting basepoint and constant. -/
theorem windingNumber_subtractedLoop {x : AddCircle p} (a : AddCircle p)
    (γ : Path x x) :
    AddCircle.windingNumber (FundamentalGroup.fromPath ⟦subtractedLoop a γ⟧) =
      AddCircle.windingNumber (FundamentalGroup.fromPath ⟦γ⟧) := by
  have hpath : subtractedLoop a γ =
      (translatedLoop (-a) γ).cast (sub_eq_add_neg x a) (sub_eq_add_neg x a) := by
    ext t
    simp only [Path.cast_coe, translatedLoop_apply, subtractedLoop_apply, sub_eq_add_neg]
  rw [hpath, windingNumber_cast]
  exact windingNumber_translatedLoop (-a) γ

/-- Subtract the actual basepoint; the resulting path is based at zero. -/
def centeredLoop {x : AddCircle p} (γ : Path x x) : Path (0 : AddCircle p) 0 :=
  (subtractedLoop x γ).cast (sub_self x).symm (sub_self x).symm

omit [Fact (0 < p)] in
@[simp]
theorem centeredLoop_apply {x : AddCircle p} (γ : Path x x) (t : unitInterval) :
    centeredLoop γ t = γ t - x := rfl

/-- Centering a loop preserves its winding, with no assumption on the original basepoint. -/
theorem windingNumber_centeredLoop {x : AddCircle p} (γ : Path x x) :
    AddCircle.windingNumber (FundamentalGroup.fromPath ⟦centeredLoop γ⟧) =
      AddCircle.windingNumber (FundamentalGroup.fromPath ⟦γ⟧) := by
  exact (windingNumber_cast (subtractedLoop x γ) (sub_self x).symm).trans
    (windingNumber_subtractedLoop x γ)

/-- An actual continuous circle map centered by its value at the source zero. -/
def centeredCircleMap (φ : C(AddCircle p, AddCircle p)) : C(AddCircle p, AddCircle p) :=
  ⟨fun z => φ z - φ 0, φ.continuous.sub continuous_const⟩

omit [Fact (0 < p)] in
@[simp]
theorem centeredCircleMap_apply (φ : C(AddCircle p, AddCircle p)) (z : AddCircle p) :
    centeredCircleMap φ z = φ z - φ 0 := rfl

omit [Fact (0 < p)] in
@[simp]
theorem centeredCircleMap_zero (φ : C(AddCircle p, AddCircle p)) :
    centeredCircleMap φ 0 = 0 := sub_self _

omit [Fact (0 < p)] in
/-- Centering a mapped loop agrees pointwise with mapping by the centered circle map. -/
theorem centeredLoop_map (φ : C(AddCircle p, AddCircle p))
    (γ : Path (0 : AddCircle p) 0) :
    centeredLoop (γ.map φ.continuous) =
      (γ.map (centeredCircleMap φ).continuous).cast
        (centeredCircleMap_zero φ).symm (centeredCircleMap_zero φ).symm := by
  ext t
  rfl

/-- The actual centered circle map has the same native winding on any loop based
at source zero, even when the original target value at zero is arbitrary. -/
theorem windingNumber_centeredCircleMap (φ : C(AddCircle p, AddCircle p))
    (γ : Path (0 : AddCircle p) 0) :
    AddCircle.windingNumber (FundamentalGroup.fromPath
      ⟦(γ.map (centeredCircleMap φ).continuous).cast
        (centeredCircleMap_zero φ).symm (centeredCircleMap_zero φ).symm⟧) =
      AddCircle.windingNumber (FundamentalGroup.fromPath ⟦γ.map φ.continuous⟧) := by
  rw [← centeredLoop_map]
  exact windingNumber_centeredLoop (γ.map φ.continuous)

end Poincare4D.NativeWindingTransport
