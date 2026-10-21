import ActualOppositePhysicalFrontier
import AmbientCollarTerminal

/-!
# Same-point transport of the actual opposite frontier

Only the already proved set equality changes the frontier subtype. Its ambient
point is unchanged, including at the collar's entire zero section. Conditional
transport lemmas here do not supply an absent opposite-side collar.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualProtectedAmbientBicollar
open ProperCobordism OriginalCountableMorseDecomposition
  ActualCofinalFiniteAugmentation ActualCofinalPhysicalHalfhandles
  ActualProtectedCollarSupports ActualOppositePhysicalFrontier CollarPairAmbientGluing

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

def oppositeFrontierToOriginal (F : CofinalFamily R) (n : ℕ) :
    frontier (oppositePhysicalTail F n) ≃ₜ frontier (physicalTail F (n+1)) :=
  Homeomorph.setCongr (oppositePhysicalTail_frontier F n)

@[simp] theorem oppositeFrontierToOriginal_val (F : CofinalFamily R) (n : ℕ)
    (b : frontier (oppositePhysicalTail F n)) :
    (oppositeFrontierToOriginal F n b : CappedCylinder (U:Set P)) = b.val := rfl

@[simp] theorem oppositeFrontierToOriginal_symm_val (F : CofinalFamily R) (n : ℕ)
    (b : frontier (physicalTail F (n+1))) :
    ((oppositeFrontierToOriginal F n).symm b : CappedCylinder (U:Set P)) = b.val := rfl

/-- The source change is a genuine homeomorphism, identical on the ambient
boundary point and on the original clock. -/
def originalToOppositeFrontierClock (F : CofinalFamily R) (n : ℕ) :
    (frontier (physicalTail F (n+1)) × HalfTime) ≃ₜ
      (frontier (oppositePhysicalTail F n) × HalfTime) :=
  (oppositeFrontierToOriginal F n).symm.prodCongr (Homeomorph.refl _)

/-- Literal pullback of a given outside collar along the proved SAME frontier
identity. This is not a theorem asserting such a collar exists. -/
def transportOutsideCollar (F : CofinalFamily R) (n : ℕ)
    (c : C(frontier (oppositePhysicalTail F n) × HalfTime, oppositePhysicalTail F n)) :
    C(frontier (physicalTail F (n+1)) × HalfTime, oppositePhysicalTail F n) :=
  c.comp ⟨originalToOppositeFrontierClock F n, (originalToOppositeFrontierClock F n).continuous⟩

theorem transportOutsideCollar_isOpenEmbedding (F : CofinalFamily R) (n : ℕ)
    (c : C(frontier (oppositePhysicalTail F n) × HalfTime, oppositePhysicalTail F n))
    (hc : IsOpenEmbedding c) : IsOpenEmbedding (transportOutsideCollar F n c) :=
  hc.comp (originalToOppositeFrontierClock F n).isOpenEmbedding

/-- Transport retains the same original ambient boundary parameter. -/
theorem transportOutsideCollar_zero (F : CofinalFamily R) (n : ℕ)
    (c : C(frontier (oppositePhysicalTail F n) × HalfTime, oppositePhysicalTail F n))
    (hz : ∀b,(c (b,halfZero):CappedCylinder (U:Set P))=b.val)
    (b : frontier (physicalTail F (n+1))) :
    (transportOutsideCollar F n c (b,halfZero):CappedCylinder (U:Set P))=b.val := by
  exact hz ((oppositeFrontierToOriginal F n).symm b)

theorem transportOutsideCollar_boundary (F : CofinalFamily R) (n : ℕ)
    (c : C(frontier (oppositePhysicalTail F n) × HalfTime, oppositePhysicalTail F n))
    (hb : ∀q,(c q:CappedCylinder (U:Set P))∈frontier (oppositePhysicalTail F n) ↔
      (q.2:ℝ)=0)
    (q : frontier (physicalTail F (n+1)) × HalfTime) :
    (transportOutsideCollar F n c q:CappedCylinder (U:Set P))∈frontier (physicalTail F (n+1)) ↔
      (q.2:ℝ)=0 := by
  have h : (c (originalToOppositeFrontierClock F n q):CappedCylinder (U:Set P)) ∈
      frontier (oppositePhysicalTail F n) ↔ (q.2:ℝ)=0 :=
    hb (originalToOppositeFrontierClock F n q)
  exact ⟨fun hq=>h.mp ((oppositePhysicalTail_frontier F n).symm.subset hq),
    fun ht=>(oppositePhysicalTail_frontier F n).subset (h.mpr ht)⟩

theorem transportOutsideCollar_control (F : CofinalFamily R) (n : ℕ)
    (c : C(frontier (oppositePhysicalTail F n) × HalfTime, oppositePhysicalTail F n))
    (O : Set (CappedCylinder (U:Set P))) (hO : ∀q,(c q:CappedCylinder (U:Set P))∈O)
    (q : frontier (physicalTail F (n+1)) × HalfTime) :
    (transportOutsideCollar F n c q:CappedCylinder (U:Set P))∈O :=
  hO (originalToOppositeFrontierClock F n q)

theorem transportOutsideCollar_marker (F : CofinalFamily R) (n : ℕ)
    (c : C(frontier (oppositePhysicalTail F n) × HalfTime, oppositePhysicalTail F n))
    (E : Set (CappedCylinder (U:Set P)))
    (hE : ∀q,(c q:CappedCylinder (U:Set P))∈E ↔ (q.1:CappedCylinder (U:Set P))∈E)
    (q : frontier (physicalTail F (n+1)) × HalfTime) :
    (transportOutsideCollar F n c q:CappedCylinder (U:Set P))∈E ↔
      (q.1:CappedCylinder (U:Set P))∈E := by
  exact hE (originalToOppositeFrontierClock F n q)

end Poincare4D.ActualProtectedAmbientBicollar
