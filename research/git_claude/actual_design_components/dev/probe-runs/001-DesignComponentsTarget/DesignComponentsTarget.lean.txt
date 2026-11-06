import DesignDecompositionRoot

/-!
# CL-ACTUAL-DESIGN-COMPONENTS: frozen targets (standardness lane, leaf S4)

Freedman 1982, p. 394, builds the frontier decomposition as follows:
- `X_n` is the disjoint union of the closed solid tori of the `n`-th family, one per branch at level `n`;
- `⋯ ⊂ X_{n+1} ⊂ X_n ⊂ ⋯ ⊂ X_1 ⊂ D² × ∂D²`;
- `Wh_Q` is the set of CONNECTED COMPONENTS of `⋂ X_n`, and the quotient is `D² × ∂D² / Wh_Q`.

Leaf S3 (`actual_design_decomposition`) collapsed "same tube at every depth" classes (`endRel`). Here:

* `componentRel E` is Freedman's decomposition: points are identified when they lie in the same connected component
  of the residual set `E`.
* **`componentsTarget`** (generic). For finitely many compact, preconnected, pairwise disjoint tubes per depth, nested
  along a parent map, the S3 relation and the component relation coincide.
* **`parameterWhiteheadStructureTarget`.** In the coattaching solid torus `Parameters = S¹ × D²` (Freedman's
  `D² × ∂D²`), both the standard tubes `range (stdPath T D w)` and the ORIGINAL actual tubes
  `range (actPath T D w)` have these properties:
  - each tube is a closed solid torus (homeomorphic to `Parameters`);
  - each child tube lies in the interior of its parent tube;
  - every tube of depth `≥ 1` lies in the open solid torus;
  - the end classes are exactly the connected components of the residual set.

  The S3 homeomorphism is restated literally on the component decompositions.
* **`rootComponentsTarget`.** The same on the ORIGINAL root boundary sphere (literal `nodeEmbedding` cofaces), for the
  solid-torus and component clauses and the homeomorphism.

Not claimed: that the cores of the standard tubes form ramified Whitehead links (a knot-type statement the library
does not define); the 4D `K_Q`; geometric control; shrinking; Casson standardness; DET; Poincaré.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualDesignComponents

open Set Topology Function
open Poincare4D.ActualDesignDecomposition (endRel)
open Poincare4D.ActualDesignComplement
open Poincare4D.ActualDepthDesign
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters BoundarySphere)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

/-- Freedman's decomposition (p. 394): connected components of the residual set `E`, and singletons. -/
def componentRel {Z : Type} [TopologicalSpace Z] (E : Set Z) (x y : Z) : Prop :=
  x = y ∨ (x ∈ E ∧ y ∈ E ∧ connectedComponentIn E x = connectedComponentIn E y)

/-- A nested system of tubes on one side. -/
structure IsNestedTubes {Z : Type} [TopologicalSpace Z] (A : ℕ → Set Z) {V : ℕ → Type}
    (par : ∀ D, V (D + 1) → V D) (t : ∀ D, V D → Set Z) : Prop where
  finite : ∀ D, Finite (V D)
  A_eq : ∀ D, A D = ⋃ w, t D w
  isCompact : ∀ D w, IsCompact (t D w)
  isPreconnected : ∀ D w, IsPreconnected (t D w)
  disjoint : ∀ D (w w' : V D), w ≠ w' → Disjoint (t D w) (t D w')
  nest : ∀ D (w : V (D + 1)), t (D + 1) w ⊆ t D (par D w)

/-- **Generic frozen target.** End classes are connected components of the residual set. -/
def componentsTarget : Prop :=
  ∀ {Z : Type} [TopologicalSpace Z] [T2Space Z] (A : ℕ → Set Z) {V : ℕ → Type} (par : ∀ D, V (D + 1) → V D)
    (t : ∀ D, V D → Set Z), IsNestedTubes A par t →
    ∀ x y, endRel (⋂ D, A D) t x y ↔ componentRel (⋂ D, A D) x y

/-- **Freedman p. 394 structure in the coattaching solid torus, and the S3 homeomorphism on components.** -/
def parameterWhiteheadStructureTarget : Prop :=
  ∀ T : LevelTree,
    (∀ D (w : Vertex T D), Nonempty (range (stdPath T D w) ≃ₜ Parameters)) ∧
    (∀ D (w : Vertex T D), Nonempty (range (actPath T D w) ≃ₜ Parameters)) ∧
    (∀ D (w : Vertex T (D + 1)),
      range (stdPath T (D + 1) w) ⊆ interior (range (stdPath T D (T.children D w).1))) ∧
    (∀ D (w : Vertex T (D + 1)),
      range (actPath T (D + 1) w) ⊆ interior (range (actPath T D (T.children D w).1))) ∧
    (∀ D (w : Vertex T (D + 1)), range (stdPath T (D + 1) w) ⊆ interiorP) ∧
    (∀ D (w : Vertex T (D + 1)), range (actPath T (D + 1) w) ⊆ interiorP) ∧
    (∀ x y, endRel (standardEnds T) (fun D w => range (stdPath T D w)) x y ↔
      componentRel (standardEnds T) x y) ∧
    (∀ x y, endRel (actualEnds T) (fun D w => range (actPath T D w)) x y ↔
      componentRel (actualEnds T) x y) ∧
    ∃ h : Quot (componentRel (actualEnds T)) ≃ₜ Quot (componentRel (standardEnds T)),
      (∀ x : actualExterior T, h (Quot.mk _ x.val) = Quot.mk _ (designExteriorHomeomorph T x).val) ∧
      (∀ x ∈ actualEnds T, ∀ y ∈ standardEnds T,
        (∀ D (w : Vertex T D), x ∈ range (actPath T D w) ↔ y ∈ range (stdPath T D w)) →
        h (Quot.mk _ x) = Quot.mk _ y)

/-- **The same on the ORIGINAL root boundary sphere.** -/
def rootComponentsTarget : Prop :=
  ∀ T : LevelTree,
    (∀ D (w : Vertex T D), Nonempty (range (standardPoint T D w) ≃ₜ Parameters)) ∧
    (∀ D (w : Vertex T D), Nonempty (range (actualPoint T D w) ≃ₜ Parameters)) ∧
    (∀ x y, endRel (rootStdEnds T) (fun D w => range (standardPoint T D w)) x y ↔
      componentRel (rootStdEnds T) x y) ∧
    (∀ x y, endRel (rootActualEnds T) (fun D w => range (actualPoint T D w)) x y ↔
      componentRel (rootActualEnds T) x y) ∧
    ∃ h : Quot (componentRel (rootActualEnds T)) ≃ₜ Quot (componentRel (rootStdEnds T)),
      (∀ x : rootActualExterior T, h (Quot.mk _ x.val) = Quot.mk _ (rootExteriorHomeomorph T x).val) ∧
      (∀ x ∈ rootActualEnds T, ∀ y ∈ rootStdEnds T,
        (∀ D (w : Vertex T D), x ∈ range (actualPoint T D w) ↔ y ∈ range (standardPoint T D w)) →
        h (Quot.mk _ x) = Quot.mk _ y)

end Poincare4D.ActualDesignComponents

#print axioms Poincare4D.ActualDesignComponents.componentsTarget
#print axioms Poincare4D.ActualDesignComponents.parameterWhiteheadStructureTarget
#print axioms Poincare4D.ActualDesignComponents.rootComponentsTarget
