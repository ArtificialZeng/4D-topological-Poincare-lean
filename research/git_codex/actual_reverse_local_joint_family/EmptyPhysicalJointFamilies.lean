import ActualNativeIndexReversal
import IndexedOriginalJointFamily

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualReverseLocalJointFamily
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles NativeComparisonTransport CountableMorseSupplier

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U:Opens P} {g:CappedCylinder (U:Set P)→ℝ} {f₀:P→ℝ} {f₁:U→ℝ}
  {a b:ℝ} {N:Set (CappedCylinder (U:Set P))}

theorem negative_bottom_index_isEmpty
    (hB:∀x:P,f₀ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x) :
    IsEmpty {x:P | -f₀ x∈Icc (-b) (-a) ∧
      IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun y=>-f₀ y) x} := by
  constructor
  intro x
  exact hB x.val (NegDual.neg_mem_Icc_iff.mp x.property.1)
    ((NegDual.isCriticalPointAt_neg_iff _ f₀ x.val).mp x.property.2)

theorem negative_top_index_isEmpty
    (hT:∀x:U,f₁ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    IsEmpty {x:U | -f₁ x∈Icc (-b) (-a) ∧
      IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun y=>-f₁ y) x} := by
  constructor
  intro x
  exact hT x.val (NegDual.neg_mem_Icc_iff.mp x.property.1)
    ((NegDual.isCriticalPointAt_neg_iff _ f₁ x.val).mp x.property.2)

/-- The ORIGINAL full bottom-family structure on the negative band. Its
index type is PROVED empty, not assumed, so no positive collar formula for
negative g is fabricated at a nonexistent end critical point. -/
def negativeBottomFamily
    (hB:∀x:P,f₀ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x) :
    BottomFamily U (fun x=>-g x) (fun x=>-f₀ x) (-b) (-a) N := by
  letI:=negative_bottom_index_isEmpty hB
  exact {
    finite:=Set.toFinite _
    k:=fun p=>isEmptyElim p
    hk:=fun p=>isEmptyElim p
    D:=fun p=>isEmptyElim p
    e:=fun p=>isEmptyElim p
    center:=fun p=>isEmptyElim p
    positive:=fun p=>isEmptyElim p
    small:=fun p=>isEmptyElim p
    embedding:=fun p=>isEmptyElim p
    band:=fun p=>isEmptyElim p
    value:=fun p=>isEmptyElim p
    zero:=fun p=>isEmptyElim p
    bent_embedding:=fun p=>isEmptyElim p
    bent_value:=fun p=>isEmptyElim p
    bent_lower:=fun p=>isEmptyElim p
    separated:=fun p=>isEmptyElim p
    in_neighborhood:=fun p=>isEmptyElim p }

/-- The same genuine empty-index construction on the original top U. -/
def negativeTopFamily
    (hT:∀x:U,f₁ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    TopFamily U (fun x=>-g x) (fun x=>-f₁ x) (-b) (-a) N := by
  letI:=negative_top_index_isEmpty hT
  exact {
    finite:=Set.toFinite _
    k:=fun p=>isEmptyElim p
    hk:=fun p=>isEmptyElim p
    D:=fun p=>isEmptyElim p
    e:=fun p=>isEmptyElim p
    center:=fun p=>isEmptyElim p
    positive:=fun p=>isEmptyElim p
    small:=fun p=>isEmptyElim p
    embedding:=fun p=>isEmptyElim p
    band:=fun p=>isEmptyElim p
    value:=fun p=>isEmptyElim p
    zero:=fun p=>isEmptyElim p
    bent_embedding:=fun p=>isEmptyElim p
    bent_value:=fun p=>isEmptyElim p
    bent_lower:=fun p=>isEmptyElim p
    separated:=fun p=>isEmptyElim p
    in_neighborhood:=fun p=>isEmptyElim p }

theorem negative_endRegion_eq_empty
    (hB:∀x:P,f₀ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hT:∀x:U,f₁ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    endRegion U (negativeBottomFamily (g:=g) (N:=N) hB)
      (negativeTopFamily (g:=g) (N:=N) hT)=∅ := by
  let :=negative_bottom_index_isEmpty hB
  let :=negative_top_index_isEmpty hT
  simp [endRegion]

end Poincare4D.ActualReverseLocalJointFamily
