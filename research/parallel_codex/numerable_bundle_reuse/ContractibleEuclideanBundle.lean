import ClassifyingBundles.NumerableBundle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Actual contractible-base consumers of the ported covering-homotopy proof.
No trivialization or numerability certificate is an input to these consumers. -/

namespace NumerableBundleReuse

open Bundle

/-- A genuine fibre bundle over a paracompact Hausdorff contractible space has an actual
fibre-preserving homeomorphism to a product. -/
theorem exists_product_of_contractible
    (F : Type*) {B : Type*} (E : B → Type*)
    [TopologicalSpace F] [TopologicalSpace B]
    [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [ParacompactSpace B] [T2Space B] [ContractibleSpace B] :
    ∃ h : TotalSpace F E ≃ₜ B × F, ∀ x, (h x).1 = x.proj := by
  exact (Bundle.isTrivial_iff_isHomeomorphicTrivialFiberBundle F E).mp
    (IsTrivial.of_contractibleSpace F E)

/-- In particular the base is the actual Euclidean four-space, for an arbitrary genuine
bundle with arbitrary fibre; the bundle is not assumed trivial. -/
theorem exists_product_over_real_four_space
    (F : Type*) (E : EuclideanSpace ℝ (Fin 4) → Type*)
    [TopologicalSpace F] [TopologicalSpace (TotalSpace F E)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E] :
    ∃ h : TotalSpace F E ≃ₜ EuclideanSpace ℝ (Fin 4) × F,
      ∀ x, (h x).1 = x.proj :=
  exists_product_of_contractible F E

end NumerableBundleReuse
