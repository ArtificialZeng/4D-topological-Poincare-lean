import B7ParentIsotopy
import Poincare4D.MappingCylinderHomotopy

/-! Descend the angular and positive vertical motions through the actual mapping cylinder. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7Thinning
open DifferentialGeometry.Topology
open MappingCylinderHomotopy (freeEnd freeEnd_apply)

variable {A X : Type} [TopologicalSpace A] [TopologicalSpace X]
variable (f : C(A, X))

/-- Positive-height representatives in the original mapping cylinder are unique. -/
theorem product_eq_of_nonzero {p q : A × unitInterval} (hp : p.2 ≠ 0)
    (he : mappingCylinderProduct f p = mappingCylinderProduct f q) : p = q := by
  let test : MappingCylinder f → Prop := Quot.lift
    (fun z : (A × unitInterval) ⊕ X => z = Sum.inl p) (by
      rintro a b ⟨x, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
      all_goals
        have hx : (x, (0 : unitInterval)) ≠ p := fun h => hp (congrArg Prod.snd h).symm
        simp [hx])
  have h : ((Sum.inl p : (A × unitInterval) ⊕ X) = Sum.inl p) =
      ((Sum.inl q : (A × unitInterval) ⊕ X) = Sum.inl p) := congrArg test he
  exact (Sum.inl.inj (Eq.mp h rfl)).symm

theorem cylinder_cases (z : MappingCylinder f) :
    (∃ p : A × unitInterval, mappingCylinderProduct f p = z) ∨
      (∃ c : X, mappingCylinderOriginal f c = z) := by
  obtain ⟨p, rfl⟩ := Quot.exists_rep z
  cases p with
  | inl p => exact Or.inl ⟨p, rfl⟩
  | inr c => exact Or.inr ⟨c, rfl⟩

private def cylinderDesc (g : C(A × unitInterval, A × unitInterval))
    (h₀ : ∀ a, g (a, 0) = (a, 0)) : C(MappingCylinder f, MappingCylinder f) :=
  mappingCylinderDesc f ((mappingCylinderProduct f).comp g) (mappingCylinderOriginal f)
    (fun a => (congrArg (mappingCylinderProduct f) (h₀ a)).trans (mappingCylinder_seam f a))

/-- A joint cylinder motion fixing the bottom descends with its joint inverse and fixes the core. -/
def angularCylinder (g : (A × unitInterval) ≃ₜ (A × unitInterval))
    (h₀ : ∀ a, g (a, 0) = (a, 0)) : MappingCylinder f ≃ₜ MappingCylinder f where
  toFun := cylinderDesc f ⟨g, g.continuous⟩ h₀
  invFun := cylinderDesc f ⟨g.symm, g.symm.continuous⟩ (fun a => g.injective ((g.apply_symm_apply _).trans (h₀ a).symm))
  left_inv z := by
    rcases cylinder_cases f z with ⟨p,rfl⟩ | ⟨c,rfl⟩
    · exact congrArg (mappingCylinderProduct f) (g.symm_apply_apply p)
    · rfl
  right_inv z := by
    rcases cylinder_cases f z with ⟨p,rfl⟩ | ⟨c,rfl⟩
    · exact congrArg (mappingCylinderProduct f) (g.apply_symm_apply p)
    · rfl
  continuous_toFun := (cylinderDesc f ⟨g, g.continuous⟩ h₀).continuous
  continuous_invFun := (cylinderDesc f ⟨g.symm, g.symm.continuous⟩ _).continuous

theorem angularCylinder_product (g : (A × unitInterval) ≃ₜ (A × unitInterval))
    (h₀ : ∀ a, g (a, 0) = (a, 0)) (p : A × unitInterval) :
    angularCylinder f g h₀ (mappingCylinderProduct f p) = mappingCylinderProduct f (g p) := rfl

theorem angularCylinder_core (g : (A × unitInterval) ≃ₜ (A × unitInterval))
    (h₀ : ∀ a, g (a, 0) = (a, 0)) (c : X) :
    angularCylinder f g h₀ (mappingCylinderOriginal f c) = mappingCylinderOriginal f c := rfl

section Vertical
variable (ρ : C(A, ℝ)) (hp : ∀ a, 0 < ρ a) (h₁ : ∀ a, ρ a ≤ 1)

def scaledTime (p : A × unitInterval) : unitInterval :=
  ⟨ρ p.1 * p.2.val, mul_nonneg (hp p.1).le p.2.property.1,
    (mul_le_mul_of_nonneg_right (h₁ p.1) p.2.property.1).trans (by simpa using p.2.property.2)⟩

private def vertProduct : C(A × unitInterval, A × unitInterval) :=
  ⟨fun p => (p.1, scaledTime ρ hp h₁ p), continuous_fst.prodMk
    (((ρ.continuous.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).subtype_mk _)⟩

private theorem scaledTime_zero (a : A) : scaledTime ρ hp h₁ (a, 0) = 0 :=
  Subtype.ext (mul_zero _)

theorem scaledTime_eq_zero {p : A × unitInterval} : scaledTime ρ hp h₁ p = 0 ↔ p.2 = 0 := by
  constructor
  · intro he
    have h := congrArg Subtype.val he
    exact Subtype.ext ((mul_eq_zero.mp h).resolve_left (hp p.1).ne')
  · rcases p with ⟨a,t⟩
    intro he
    change t = 0 at he
    subst t
    exact scaledTime_zero ρ hp h₁ a

/-- The actual vertical map, descended through the original bottom identifications. -/
def verticalCylinder : C(MappingCylinder f, MappingCylinder f) :=
  cylinderDesc f (vertProduct ρ hp h₁) (fun a => Prod.ext rfl (scaledTime_zero ρ hp h₁ a))

theorem verticalCylinder_product (p : A × unitInterval) :
    verticalCylinder f ρ hp h₁ (mappingCylinderProduct f p) =
      mappingCylinderProduct f (p.1, scaledTime ρ hp h₁ p) := rfl

theorem verticalCylinder_core (c : X) :
    verticalCylinder f ρ hp h₁ (mappingCylinderOriginal f c) = mappingCylinderOriginal f c := rfl

theorem verticalCylinder_fixed (p : A × unitInterval) (he : ρ p.1 = 1) :
    verticalCylinder f ρ hp h₁ (mappingCylinderProduct f p) = mappingCylinderProduct f p := by
  rw [verticalCylinder_product]
  have ht : scaledTime ρ hp h₁ p = p.2 := Subtype.ext (by change ρ p.1 * p.2.val = _; rw [he, one_mul])
  rw [ht]

private theorem vertical_product_injective (p q : A × unitInterval)
    (he : mappingCylinderProduct f (p.1, scaledTime ρ hp h₁ p) =
      mappingCylinderProduct f (q.1, scaledTime ρ hp h₁ q)) :
    mappingCylinderProduct f p = mappingCylinderProduct f q := by
  have ht : scaledTime ρ hp h₁ p = scaledTime ρ hp h₁ q := congrArg (mappingCylinderHeight f) he
  by_cases hp₀ : p.2 = 0
  · have hq₀ := (scaledTime_eq_zero ρ hp h₁).1 (ht.symm.trans ((scaledTime_eq_zero ρ hp h₁).2 hp₀))
    have hf : f p.1 = f q.1 := congrArg (mappingCylinderRetract f) he
    rcases p with ⟨a,t⟩
    rcases q with ⟨b,u⟩
    change t = 0 at hp₀
    change u = 0 at hq₀
    subst t; subst u
    rw [mappingCylinder_seam, mappingCylinder_seam]
    exact congrArg (mappingCylinderOriginal f) hf
  · have he' := product_eq_of_nonzero f (fun hz => hp₀ ((scaledTime_eq_zero ρ hp h₁).mp hz)) he
    have ha := congrArg Prod.fst he'
    have htime : ρ p.1 * p.2.val = ρ q.1 * q.2.val := congrArg Subtype.val ht
    rw [← ha] at htime
    exact congrArg (mappingCylinderProduct f)
      (Prod.ext ha (Subtype.ext (mul_left_cancel₀ (hp p.1).ne' htime)))

private theorem vertical_product_core (p : A × unitInterval) (c : X)
    (he : mappingCylinderProduct f (p.1, scaledTime ρ hp h₁ p) = mappingCylinderOriginal f c) :
    mappingCylinderProduct f p = mappingCylinderOriginal f c := by
  obtain ⟨hz, hc⟩ := (mappingCylinder_product_eq_original_iff f _ _).1 he
  exact (mappingCylinder_product_eq_original_iff f _ _).2 ⟨(scaledTime_eq_zero ρ hp h₁).1 hz, hc⟩

theorem injective_verticalCylinder : Function.Injective (verticalCylinder f ρ hp h₁) := by
  intro x y he
  rcases cylinder_cases f x with ⟨p,rfl⟩ | ⟨c,rfl⟩ <;>
    rcases cylinder_cases f y with ⟨q,rfl⟩ | ⟨d,rfl⟩
  · exact vertical_product_injective f ρ hp h₁ p q he
  · exact vertical_product_core f ρ hp h₁ p d he
  · exact (vertical_product_core f ρ hp h₁ q c he.symm).symm
  · exact he

theorem isEmbedding_verticalCylinder [CompactSpace (MappingCylinder f)] [T2Space (MappingCylinder f)] :
    IsEmbedding (verticalCylinder f ρ hp h₁) :=
  ((verticalCylinder f ρ hp h₁).continuous.isClosedEmbedding
    (injective_verticalCylinder f ρ hp h₁)).isEmbedding

/-- A point of the literal free end is in the thinned image exactly at scale one. -/
theorem freeEnd_mem_vertical_range (a : A) :
    freeEnd f a ∈ range (verticalCylinder f ρ hp h₁) ↔ ρ a = 1 := by
  constructor
  · rintro ⟨x, hx⟩
    rcases cylinder_cases f x with ⟨p,rfl⟩ | ⟨c,rfl⟩
    · have he : mappingCylinderProduct f (a, 1) =
          mappingCylinderProduct f (p.1, scaledTime ρ hp h₁ p) := hx.symm
      have hz : (1 : unitInterval) ≠ 0 := by
        intro h
        have h' : (1 : ℝ) = 0 := congrArg Subtype.val h
        norm_num at h'
      have h := product_eq_of_nonzero f hz he
      have ha : a = p.1 := congrArg Prod.fst h
      have ht : (1 : ℝ) = ρ p.1 * p.2.val := congrArg (fun z : A × unitInterval => z.2.val) h
      have hle := mul_le_mul_of_nonneg_left p.2.property.2 (hp p.1).le
      rw [ha]
      linarith [h₁ p.1]
    · have h : (1 : ℝ) = 0 := congrArg (fun z => (mappingCylinderHeight f z).val) hx.symm
      norm_num at h
  · intro ha
    exact ⟨freeEnd f a, verticalCylinder_fixed f ρ hp h₁ (a, 1) ha⟩

end Vertical
end Poincare4D.B7Thinning
