import ActualAlphaRecognitionTarget

/-! The alpha-side design carrier BEFORE holes/disks/typeIII are crushed.
Its inner annular seam is retained, including its height-zero Wh classes.
The beta geometric embedding into an actual Casson handle is not defined here. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualAlphaDesign
open Set Metric Topology
open Poincare4D.IdealDesign
open Poincare4D.IdealHandleModel
open Poincare4D.IdealAdapter (vertexPath)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree)
open Poincare4D.BingShrinking.Whitehead (Ambient)

/-- Unlike the shrinking annulus, the uncrushed design retains its inner seam. -/
def designAnnularDomain : Set Ambient := {X | 0 ≤ X.2.1 ∧ X.2.1 < 1 ∧ ‖X.2.2‖ < 4}
abbrev DesignAnnular := ↥designAnnularDomain

def designChart (X : DesignAnnular) : Handle := ⟨rawChart X, X.2.2.2.le, by
  rw [norm_rawChart (by dsimp [radial]; linarith [X.2.1])]
  dsimp [radial]; linarith [X.2.2.1]⟩

def handleHole (e : List Bool) (p : List Step) : Set Handle :=
  chart '' {X : Annular | (X : Ambient) ∈ closedHole e p}

/-- Paper's A: keep central/hole frontiers and the whole attaching collar. -/
def designCarrier (S : CantorTreeCode) : Set Handle :=
  (interior typeIII ∪ ⋃ e, ⋃ p ∈ pathDesignOf S e, interior (handleHole e p))ᶜ

/-- Actual all-depth Wh relation in the CHOSEN ideal coordinates, including
height0. The word 'actual' does not identify these coordinates with original
nodeEmbedding tubes; that heightwise realization is still required. -/
def designWhGen (S : CantorTreeCode) (a b : ↥(designCarrier S)) : Prop :=
  ∃ X Y : DesignAnnular,
    (∀ n, SameStagePiece (pathDesignOf S) n (X : Ambient) (Y : Ambient)) ∧
    (a : Handle) = designChart X ∧ (b : Handle) = designChart Y

def designWhRel (S : CantorTreeCode) := Relation.EqvGen (designWhGen S)
abbrev DesignSpace (S : CantorTreeCode) := Quot (designWhGen S)

def designProjection (S : CantorTreeCode) : ↥(designCarrier S) → DesignSpace S :=
  Quot.mk (designWhGen S)

/-- Alpha half of link5. This supplies a common design-to-quotient map, NOT a
map from an actual Casson handle. The beta producer must realize this SAME
DesignSpace in the actual retained pair, with the same code/disks/markings. -/
def actualAlphaDesignQuotientTarget : Prop :=
  ∀ T : LevelTree, NoTerminalVertices T →
    ∀ S : CantorTreeCode, IsCantorTreeCode T S →
    ∀ θ : List Bool → List Step → ℝ × ℝ → ℝ, AdmissibleDesign (pathDesignOf S) θ →
    ∀ {Y : Type} [MetricSpace Y] (q : Handle → Y), IsAlphaQuotient S θ q →
      protectedCollar ⊆ designCarrier S ∧
      range (fun a : ↥(designCarrier S) => q (a : Handle)) = univ ∧
      ∃ f : DesignSpace S → Y, IsQuotientMap f ∧ IsProperMap f ∧
        (∀ a : ↥(designCarrier S), f (designProjection S a) = q (a : Handle)) ∧
        (∀ a b : ↥(designCarrier S),
          f (designProjection S a) = f (designProjection S b) ↔
            HandleAlphaRel (pathDesignOf S) θ (a : Handle) (b : Handle))

end Poincare4D.ActualAlphaDesign
