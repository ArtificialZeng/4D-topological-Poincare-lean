import IdealHandleModel

/-! Explicit ideal alpha decomposition. These definitions make no shrinkability claim. -/
set_option autoImplicit false
namespace Poincare4D.IdealHandleModel
open Set Topology
open Poincare4D.IdealDesign
open Poincare4D.IdealWholeModel
open Poincare4D.BingShrinking.Whitehead (Ambient)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint)

/-- Only the existing path-design, disk-family and separator hypotheses. -/
def AdmissibleDesign (P : List Bool → Set (List Step))
    (θ : List Bool → List Step → ℝ × ℝ → ℝ) : Prop :=
  IsPathDesign P ∧ (∀ e, ([] : List Step) ∉ P e) ∧
  ∃ (ρ ε κ : List Bool → ℝ) (W : List Bool → List Step → ℝ),
    (∀ e, ρ e < rightEndpoint e - leftEndpoint e) ∧ IsDiskFamily P ρ ε κ W θ ∧
    (∀ e, ∀ p ∈ P e, IsDiskSep e (lastSign p) (relBelow P e p) (θ e p))

/-- Types I/II on the open annulus, including amalgamations by disks and holes. -/
def HandleMinusGen (P : List Bool → Set (List Step))
    (θ : List Bool → List Step → ℝ × ℝ → ℝ) (x y : Handle) : Prop :=
  ∃ X Y : Annular, AmbientMinusRel P θ (X : Ambient) (Y : Ambient) ∧
    x = chart X ∧ y = chart Y

/-- Add the central product cell. Points in no generator remain singleton classes. -/
def HandleAlphaGen (P : List Bool → Set (List Step))
    (θ : List Bool → List Step → ℝ × ℝ → ℝ) (x y : Handle) : Prop :=
  HandleMinusGen P θ x y ∨ (x ∈ typeIII ∧ y ∈ typeIII)

def HandleAlphaRel (P : List Bool → Set (List Step))
    (θ : List Bool → List Step → ℝ × ℝ → ℝ) : Handle → Handle → Prop :=
  Relation.EqvGen (HandleAlphaGen P θ)

def handleAlphaElement (P : List Bool → Set (List Step))
    (θ : List Bool → List Step → ℝ × ℝ → ℝ) (x : Handle) : Set Handle :=
  {y | HandleAlphaRel P θ x y}

def handleAlphaDecomposition (P : List Bool → Set (List Step))
    (θ : List Bool → List Step → ℝ × ℝ → ℝ) : Set (Set Handle) :=
  range (handleAlphaElement P θ)

abbrev HandleAlphaQuotient (P : List Bool → Set (List Step))
    (θ : List Bool → List Step → ℝ × ℝ → ℝ) := Quot (HandleAlphaGen P θ)

def handleAlphaProjection (P : List Bool → Set (List Step))
    (θ : List Bool → List Step → ℝ × ℝ → ℝ) : Handle → HandleAlphaQuotient P θ :=
  Quot.mk (HandleAlphaGen P θ)

/-- Quotient topology and exactly the specified fibres; no recognition input. -/
def IsHandleAlphaQuotient (P : List Bool → Set (List Step))
    (θ : List Bool → List Step → ℝ × ℝ → ℝ)
    {Y : Type} [TopologicalSpace Y] (q : Handle → Y) : Prop :=
  IsQuotientMap q ∧ ∀ x y, q x = q y ↔ HandleAlphaRel P θ x y

/-- The evident corestriction to the image, for open restrictions of quotient maps. -/
def imageRestriction {X Y : Type} (q : X → Y) (U : Set X) : ↥U → ↥(q '' U) :=
  fun x => ⟨q x, x, x.2, rfl⟩

end Poincare4D.IdealHandleModel
