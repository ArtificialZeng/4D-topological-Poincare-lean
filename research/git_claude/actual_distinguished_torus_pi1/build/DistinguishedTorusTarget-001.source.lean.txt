import ChildTorus
import CandidateTargets

/-!
# CL-ACTUAL-DISTINGUISHED-TORUS-PI1: frozen targets

**The torus.** `ThreeStageMeridian.childTor T v j : C(Circle × Circle, ThreeStageLowSpineComplement T)` is
the existing actual map of `actual_three_stage_meridian/source/ChildTorus.lean`. It sends `(u₁, u₂)` to the
local face-B point `(normalRadius • u₁, faceRadius • u₂)` of the child block `v` at its kink `j`, with the
complement membership already proved there. It is reused verbatim. No quotient is declared to be the
torus, and no nullity, torus or simple-connectivity input is assumed.

**Mathematical source.**
- Freedman 1982 §2, pp. 377–378: the torus separating the two local components of the Hopf link at a
  double point; the face-B product circles are its local model.
- §4 Lemma 4.2, p. 388: requires the inclusion `π₁(τ) → π₁` to be zero before torus surgery. These
  targets supply that premise in the actual corrected three-stage complement `T₃ − C₁₋₂`.

They do NOT prove the Lemma 4.1 free-group isomorphism, the raw/corrected Kirby marking comparison, a
smooth atlas, or torus surgery.

**Frozen statements.**
- `coordinateLoopsTarget` (CP1): both standard coordinate loops, at every base, are null.
- `torusPi1ZeroTarget` (main): EVERY loop of the torus, i.e. `childTor ∘ γ` for every
  `γ : C(loopCircle, Circle × Circle)`, is freely null in `T₃ − C₁₋₂`. This is the all-loops form of
  "the induced `π₁` map is zero". It is NOT the nullity of the torus map itself, which would also kill
  `π₂`-information and is not claimed.
- `basedPi1ZeroTarget`: the based form. Every based loop of the torus maps to a loop path-homotopic to
  the constant loop. Its equivalence with `torusPi1ZeroTarget` is proved, not assumed.
- `childTorEmbeddingTarget` (CP3, optional qualification): `childTor` is a topological embedding.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.DistinguishedTorus

open Set Metric Topology unitInterval
open DifferentialGeometry.Topology (loopCircle)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian (childTor lineLoop ThreeStageLowSpineComplement)

/-- **CP1 (frozen).** Both coordinate loops of the actual child face-B torus are null, at every base. -/
def coordinateLoopsTarget : Prop :=
  ∀ (T : LevelTree), CoreCassonTarget.NoTerminalVertices T →
    ∀ (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (α β : Circle),
      (lineLoop (childTor T v j) α β 1 0).Nullhomotopic ∧ (lineLoop (childTor T v j) α β 0 1).Nullhomotopic

/-- **Main target (frozen).** Every loop of the actual child face-B torus is null in `T₃ − C₁₋₂`. -/
def torusPi1ZeroTarget : Prop :=
  ∀ (T : LevelTree), CoreCassonTarget.NoTerminalVertices T →
    ∀ (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (γ : C(loopCircle, Circle × Circle)),
      ((childTor T v j).comp γ).Nullhomotopic

/-- **Based form (frozen).** Every based loop of the torus maps to a loop path-homotopic to the constant. -/
def basedPi1ZeroTarget : Prop :=
  ∀ (T : LevelTree), CoreCassonTarget.NoTerminalVertices T →
    ∀ (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (x : Circle × Circle) (p : Path x x),
      (p.map (childTor T v j).continuous).Homotopic (Path.refl _)

/-- **CP3 (frozen, optional qualification).** The actual child face-B torus map is a topological
embedding into `T₃ − C₁₋₂`. -/
def childTorEmbeddingTarget : Prop :=
  ∀ (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)), IsEmbedding (childTor T v j)

end Poincare4D.DistinguishedTorus

#print Poincare4D.DistinguishedTorus.coordinateLoopsTarget
#print Poincare4D.DistinguishedTorus.torusPi1ZeroTarget
#print Poincare4D.DistinguishedTorus.basedPi1ZeroTarget
#print Poincare4D.DistinguishedTorus.childTorEmbeddingTarget
