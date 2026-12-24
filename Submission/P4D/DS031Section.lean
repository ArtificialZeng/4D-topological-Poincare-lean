import Submission.P4D.Port436
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open CategoryTheory Simplicial

namespace DS031

universe u

variable {X Y : SSet.{u}}

/-- The boundary lifting hypothesis in monomorphism form. -/
theorem rlp_mono (f : X ⟶ Y) (hf : SSet.modelCategoryQuillen.I.rlp f) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp f := by
  rw [SSet.rlp_monomorphisms]
  exact hf

/-- The RLP applied at an actual monomorphism. -/
theorem hasLift_of_mono (f : X ⟶ Y) (hf : SSet.modelCategoryQuillen.I.rlp f)
    {A B : SSet.{u}} (i : A ⟶ B) [Mono i] : HasLiftingProperty i f :=
  rlp_mono f hf i (MorphismProperty.monomorphisms.infer_property i)

/-- The RLP against the initial subcomplex inclusion yields a genuine section. -/
theorem exists_section (f : X ⟶ Y) (hf : SSet.modelCategoryQuillen.I.rlp f) :
    ∃ r : Y ⟶ X, r ≫ f = 𝟙 Y := by
  let i : ((⊥ : Y.Subcomplex) : SSet.{u}) ⟶ Y := (⊥ : Y.Subcomplex).ι
  haveI : Mono i := inferInstance
  let top : ((⊥ : Y.Subcomplex) : SSet.{u}) ⟶ X :=
    (SSet.Subcomplex.isInitialBot (X := Y)).to X
  have hLift : HasLiftingProperty i f := hasLift_of_mono f hf i
  let sq : CommSq top i f (𝟙 Y) :=
    { w := by
        rw [Category.comp_id]
        exact (SSet.Subcomplex.isInitialBot (X := Y)).hom_ext (top ≫ f) i }
  haveI : sq.HasLift := HasLiftingProperty.sq_hasLift sq
  exact ⟨sq.lift, sq.fac_right⟩

end DS031
