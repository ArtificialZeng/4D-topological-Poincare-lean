import DesignComplement

/-!
# CL-ACTUAL-DESIGN-DECOMPOSITION: frozen targets

The proved exterior homeomorphism of the original nested design (`DesignComplement`, `75d7ffb62`) is defined only
off the residual sets. Freedman 1982 §5 (p. 395, Theorem 5.3) does not extend over the residual sets pointwise: each
residual component is collapsed to a point (`K_Q = D² × D² / Wh*_Q`, `Fr⁺(K_Q) = D² × ∂D² / Wh_Q`). Accordingly:

* `IsTubeData F par tA tS` refines a supported family by finitely many INDEXED tubes per depth. Tubes are compact
  and pairwise disjoint at each depth, nested along the parent map, and every finite map `G D` carries each tube of
  depth `d ≤ D` onto the standard tube with the SAME index.
* `endRel E t` is the decomposition into end classes and singletons. Two points are identified when both lie in the
  residual set `E` and in the same tube at EVERY depth.
* **`decompositionHomeomorphTarget`** (generic). The two decomposition spaces are homeomorphic by a map that
  - agrees with the exterior homeomorphism off the residual sets, and
  - sends every actual end class to the standard end class with the same tube path.
  Every end class on either side has a partner with the same path.
* **`rootDecompositionTarget`.** The original root boundary-sphere family is tube data, with the literal original
  tubes `range (actualPoint T D w)` (the original `nodeEmbedding` cofaces) and the standard tubes
  `range (standardPoint T D w)`, indexed by `Vertex T D` with parent `(T.children D w).1`. The decomposition spaces
  are homeomorphic as above.
* **`parameterDecompositionTarget`.** The same for the parameter family, with tubes `range (actPath T D w)` and
  `range (stdPath T D w)`.

No nullity, diameter decay, geometric control (Freedman Theorem 5.1), reembedding, shrinking or standardness input is
used or claimed. Here "standard" means the design lane's `stdPath` patterns. Matching them with the literal ramified
Whitehead pattern `X_n` of p. 394, and the 4D comparison `K_Q`, are separate leaves.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualDesignDecomposition

open Set Topology Function
open Poincare4D.ActualDesignComplement
open Poincare4D.ActualDepthDesign
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters BoundarySphere)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

section Generic

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Indexed tube data** refining a supported family. -/
structure IsTubeData (F : SupportedFamily X Y) {V : ℕ → Type} (par : ∀ D, V (D + 1) → V D)
    (tA : ∀ D, V D → Set X) (tS : ∀ D, V D → Set Y) : Prop where
  finite : ∀ D, Finite (V D)
  A_eq : ∀ D, F.A D = ⋃ w, tA D w
  S_eq : ∀ D, F.S D = ⋃ w, tS D w
  isCompact_tA : ∀ D w, IsCompact (tA D w)
  isCompact_tS : ∀ D w, IsCompact (tS D w)
  disjoint_tA : ∀ D (w w' : V D), w ≠ w' → Disjoint (tA D w) (tA D w')
  disjoint_tS : ∀ D (w w' : V D), w ≠ w' → Disjoint (tS D w) (tS D w')
  nest_A : ∀ D (w : V (D + 1)), tA (D + 1) w ⊆ tA D (par D w)
  nest_S : ∀ D (w : V (D + 1)), tS (D + 1) w ⊆ tS D (par D w)
  image : ∀ D d, d ≤ D → ∀ w : V d, F.G D '' tA d w = tS d w

/-- The decomposition into end classes and singletons: two points are identified when both lie in the residual set
`E` and in the same tube at every depth. -/
def endRel {Z : Type} (E : Set Z) {V : ℕ → Type} (t : ∀ D, V D → Set Z) (x y : Z) : Prop :=
  x = y ∨ (x ∈ E ∧ y ∈ E ∧ ∀ D w, x ∈ t D w ↔ y ∈ t D w)

end Generic

/-- **Generic frozen target.** -/
def decompositionHomeomorphTarget : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    (F : SupportedFamily X Y) {V : ℕ → Type} (par : ∀ D, V (D + 1) → V D)
    (tA : ∀ D, V D → Set X) (tS : ∀ D, V D → Set Y), IsTubeData F par tA tS →
    ∃ h : Quot (endRel F.endsA tA) ≃ₜ Quot (endRel F.endsS tS),
      (∀ x : F.extA, h (Quot.mk _ x.val) = Quot.mk _ (F.exteriorHomeomorph x).val) ∧
      (∀ x ∈ F.endsA, ∃ y ∈ F.endsS, ∀ D w, x ∈ tA D w ↔ y ∈ tS D w) ∧
      (∀ y ∈ F.endsS, ∃ x ∈ F.endsA, ∀ D w, x ∈ tA D w ↔ y ∈ tS D w) ∧
      (∀ x ∈ F.endsA, ∀ y ∈ F.endsS, (∀ D w, x ∈ tA D w ↔ y ∈ tS D w) →
        h (Quot.mk _ x) = Quot.mk _ y)

/-- **Root boundary-sphere frozen target**, on the original tubes. -/
def rootDecompositionTarget : Prop :=
  ∀ T : LevelTree,
    IsTubeData (rootFamily T) (fun D (w : Vertex T (D + 1)) => (T.children D w).1)
      (fun D w => range (actualPoint T D w)) (fun D w => range (standardPoint T D w)) ∧
    ∃ h : Quot (endRel (rootActualEnds T) (fun D w => range (actualPoint T D w))) ≃ₜ
        Quot (endRel (rootStdEnds T) (fun D w => range (standardPoint T D w))),
      (∀ x : rootActualExterior T, h (Quot.mk _ x.val) = Quot.mk _ (rootExteriorHomeomorph T x).val) ∧
      (∀ x ∈ rootActualEnds T, ∃ y ∈ rootStdEnds T,
        ∀ D (w : Vertex T D), x ∈ range (actualPoint T D w) ↔ y ∈ range (standardPoint T D w)) ∧
      (∀ y ∈ rootStdEnds T, ∃ x ∈ rootActualEnds T,
        ∀ D (w : Vertex T D), x ∈ range (actualPoint T D w) ↔ y ∈ range (standardPoint T D w)) ∧
      (∀ x ∈ rootActualEnds T, ∀ y ∈ rootStdEnds T,
        (∀ D (w : Vertex T D), x ∈ range (actualPoint T D w) ↔ y ∈ range (standardPoint T D w)) →
        h (Quot.mk _ x) = Quot.mk _ y)

/-- **Parameter frozen target**, on the original pattern paths. -/
def parameterDecompositionTarget : Prop :=
  ∀ T : LevelTree,
    IsTubeData (designFamily T) (fun D (w : Vertex T (D + 1)) => (T.children D w).1)
      (fun D w => range (actPath T D w)) (fun D w => range (stdPath T D w)) ∧
    ∃ h : Quot (endRel (actualEnds T) (fun D w => range (actPath T D w))) ≃ₜ
        Quot (endRel (standardEnds T) (fun D w => range (stdPath T D w))),
      (∀ x : actualExterior T, h (Quot.mk _ x.val) = Quot.mk _ (designExteriorHomeomorph T x).val) ∧
      (∀ x ∈ actualEnds T, ∃ y ∈ standardEnds T,
        ∀ D (w : Vertex T D), x ∈ range (actPath T D w) ↔ y ∈ range (stdPath T D w)) ∧
      (∀ y ∈ standardEnds T, ∃ x ∈ actualEnds T,
        ∀ D (w : Vertex T D), x ∈ range (actPath T D w) ↔ y ∈ range (stdPath T D w)) ∧
      (∀ x ∈ actualEnds T, ∀ y ∈ standardEnds T,
        (∀ D (w : Vertex T D), x ∈ range (actPath T D w) ↔ y ∈ range (stdPath T D w)) →
        h (Quot.mk _ x) = Quot.mk _ y)

end Poincare4D.ActualDesignDecomposition

#print axioms Poincare4D.ActualDesignDecomposition.decompositionHomeomorphTarget
#print axioms Poincare4D.ActualDesignDecomposition.rootDecompositionTarget
#print axioms Poincare4D.ActualDesignDecomposition.parameterDecompositionTarget
