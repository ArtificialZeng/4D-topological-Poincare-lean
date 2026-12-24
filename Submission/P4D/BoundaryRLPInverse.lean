import Submission.P4D.Port436
import Submission.P4D.DS031Section

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Complete the genuine endpoint-cylinder lift from DeepSeek's actual
section. No Kan or full-model-category assumption is used. -/
noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial

namespace LashofBoundaryRLPInverse

/-- The concrete two-copy simplicial set; each map is an actual TypeCat hom. -/
def TwoCopies (X : SSet.{u}) : SSet.{u} where
  obj n := X.obj n ⊕ X.obj n
  map f := ↾(Sum.map (X.map f) (X.map f))
  map_id n := by
    ext x
    cases x with
    | inl a => change Sum.inl (X.map (𝟙 n) a) = Sum.inl a; rw [X.map_id]; rfl
    | inr a => change Sum.inr (X.map (𝟙 n) a) = Sum.inr a; rw [X.map_id]; rfl
  map_comp f g := by
    ext x
    cases x with
    | inl a =>
      change Sum.inl (X.map (f ≫ g) a) = Sum.inl (X.map g (X.map f a))
      rw [X.map_comp]
      rfl
    | inr a =>
      change Sum.inr (X.map (f ≫ g) a) = Sum.inr (X.map g (X.map f a))
      rw [X.map_comp]
      rfl

def left (X : SSet.{u}) : X ⟶ TwoCopies X where
  app _ := ↾Sum.inl
  naturality _ _ _ := by ext x; rfl

def right (X : SSet.{u}) : X ⟶ TwoCopies X where
  app _ := ↾Sum.inr
  naturality _ _ _ := by ext x; rfl

/-- Both literal cylinder endpoints, with no categorical coproduct choice. -/
def endpointMap (X : SSet.{u}) : TwoCopies X ⟶ X ⊗ Δ[1] where
  app n := ↾(Sum.elim (SSet.ι₀.app n) (SSet.ι₁.app n))
  naturality n m f := by
    ext x
    cases x with
    | inl a => exact congrArg (fun k => k a) (SSet.ι₀.naturality f)
    | inr a => exact congrArg (fun k => k a) (SSet.ι₁.naturality f)

/-- Equal-side injectivity uses the first coordinate; opposite endpoints
are unequal by the actual interval coordinate at its original vertex zero. -/
instance endpointMap_mono (X : SSet.{u}) : Mono (endpointMap X) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  apply ConcreteCategory.mono_of_injective
  intro x y he
  cases x with
  | inl a =>
    cases y with
    | inl b => exact congrArg Sum.inl (congrArg Prod.fst he)
    | inr b =>
      have hc := congrArg (fun z : (X ⊗ Δ[1]) _⦋n.unop.len⦌ => z.2 0) he
      have h01 : (0 : Fin 2) = 1 := hc
      exact ((by decide : (0 : Fin 2) ≠ 1) h01).elim
  | inr a =>
    cases y with
    | inl b =>
      have hc := congrArg (fun z : (X ⊗ Δ[1]) _⦋n.unop.len⦌ => z.2 0) he
      have h10 : (1 : Fin 2) = 0 := hc
      exact ((by decide : (1 : Fin 2) ≠ 0) h10).elim
    | inr b => exact congrArg Sum.inr (congrArg Prod.fst he)

@[simp] theorem left_endpoint (X : SSet.{u}) : left X ≫ endpointMap X = SSet.ι₀ := by
  ext n x <;> rfl

@[simp] theorem right_endpoint (X : SSet.{u}) : right X ≫ endpointMap X = SSet.ι₁ := by
  ext n x <;> rfl

/-- Join two actual maps only on the two disjoint copies. -/
def mergeMaps {X Z : SSet.{u}} (l r : X ⟶ Z) : TwoCopies X ⟶ Z where
  app n := ↾(Sum.elim (l.app n) (r.app n))
  naturality n m f := by
    ext x
    cases x with
    | inl a => exact congrArg (fun k => k a) (l.naturality f)
    | inr a => exact congrArg (fun k => k a) (r.naturality f)

@[simp] theorem left_merge {X Z : SSet.{u}} (l r : X ⟶ Z) :
    left X ≫ mergeMaps l r = l := by ext n x; rfl

@[simp] theorem right_merge {X Z : SSet.{u}} (l r : X ⟶ Z) :
    right X ≫ mergeMaps l r = r := by ext n x; rfl

/-- Boundary RLP actually produces a strict section and a genuine interval
homotopy from the other composite to identity. No inverse or filler is input. -/
theorem exists_inverse {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : SSet.modelCategoryQuillen.I.rlp f) :
    ∃ r : Y ⟶ X, r ≫ f = 𝟙 Y ∧ Nonempty (SSet.Homotopy (f ≫ r) (𝟙 X)) := by
  obtain ⟨r,hr⟩ := DS031.exists_section f hf
  let top := mergeMaps (f ≫ r) (𝟙 X)
  let bottom := fst X Δ[1] ≫ f
  have : HasLiftingProperty (endpointMap X) f := DS031.hasLift_of_mono f hf (endpointMap X)
  let sq : CommSq top (endpointMap X) f bottom :=
    { w := by
        ext n x
        cases x with
        | inl a =>
          have he : (f ≫ r) ≫ f = f := by rw [Category.assoc,hr,Category.comp_id]
          exact congrArg (fun k : X ⟶ Y => k.app n a) he
        | inr a => rfl }
  have : sq.HasLift := HasLiftingProperty.sq_hasLift sq
  refine ⟨r,hr,⟨?_⟩⟩
  refine { h := sq.lift, h₀ := ?_, h₁ := ?_, rel := ?_ }
  · rw [← left_endpoint X,Category.assoc,sq.fac_left]
    exact left_merge _ _
  · rw [← right_endpoint X,Category.assoc,sq.fac_left]
    exact right_merge _ _
  · ext n x
    exact (show False from x.1.property).elim

/-- Actual two-sided simplicial homotopy inverse data, with the same section
and a literal constant homotopy for its strict composite. -/
theorem exists_homotopy_equivalence {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : SSet.modelCategoryQuillen.I.rlp f) :
    ∃ r : Y ⟶ X,
      Nonempty (SSet.Homotopy (f ≫ r) (𝟙 X)) ∧
      Nonempty (SSet.Homotopy (r ≫ f) (𝟙 Y)) := by
  obtain ⟨r,hr,hH⟩ := exists_inverse f hf
  refine ⟨r,hH,?_⟩
  rw [hr]
  exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩

#print axioms DS031.exists_section
#print axioms endpointMap_mono
#print axioms exists_inverse
#print axioms exists_homotopy_equivalence

end LashofBoundaryRLPInverse
