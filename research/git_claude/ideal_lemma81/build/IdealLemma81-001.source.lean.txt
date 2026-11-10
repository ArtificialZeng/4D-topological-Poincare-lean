import IdealLemma81Target
import DiskShrink
import IdealStepOne
import FlatPersistence

/-!
# Lemma 8.1 for a path design (proof)

Proof of the frozen `idealLemma81Target` (revision 2).

* `diskShrink_holds`: the stages shrink relative to the disk.
* A Step 1 map is a quotient map of the piece system of the stages (`isStepOneMap_iff`); by the generic decomposition
  theorem `pieceQuotient_holds` (clause 5) it is approximated by homeomorphisms which agree with it off any stage and
  on the disk.
* Flatness: the disk is flat (`idealDiskDisjoint_holds`) and the approximating homeomorphism carries it onto its
  image under the Step 1 map (`IsFlatCellOf.image_homeomorph`).
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set
open Poincare4D.BingShrinking (IsFlatTwoCell IsFlatCellOf ShrinksInside)
open Poincare4D.BingShrinking.Whitehead (Ambient)
open Poincare4D.PieceQuotient (IsPieceSystem pieceStage IsPieceQuotient pieceQuotient_holds)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint)

/-- **Lemma 8.1 for a path design.** -/
theorem idealLemma81_holds : idealLemma81Target := by
  intro P hP hne ρ ε κ W θ hρ hF Q _ π hπ e₀ p₀ hp₀ hsep
  have hsh := diskShrink_holds P hP hne ρ ε κ W θ hρ hF e₀ p₀ hp₀ hsep
  have hq : IsPieceQuotient (stageIdx P) stagePiece π := (isStepOneMap_iff π).1 hπ
  obtain ⟨-, -, -, -, happrox⟩ := (pieceQuotient_holds (stageIdx P) stagePiece (isPieceSystem_stage hP)).2 π hq
  have hsh' : ShrinksInside (pieceStage (stageIdx P) stagePiece) (placedDisk p₀ (θ e₀ p₀)) := by
    rw [pieceStage_eq]
    exact hsh
  have happ : ∀ (m : ℕ) (η : ℝ), 0 < η → ∃ g : Ambient ≃ₜ Q, (∀ x, dist (g x) (π x) < η) ∧
      (∀ x, x ∉ stage4 P m → g x = π x) ∧ ∀ x ∈ placedDisk p₀ (θ e₀ p₀), g x = π x := by
    intro m η hη
    obtain ⟨g, h1, h2, h3⟩ := happrox (placedDisk p₀ (θ e₀ p₀)) hsh' m η hη
    refine ⟨g, h1, fun x hx => h2 x ?_, h3⟩
    rw [pieceStage_eq]
    exact hx
  refine ⟨happ, ?_⟩
  obtain ⟨g, -, -, hg⟩ := happ 0 1 one_pos
  have himg : π '' placedDisk p₀ (θ e₀ p₀) = g '' placedDisk p₀ (θ e₀ p₀) :=
    Set.image_congr fun x hx => (hg x hx).symm
  rw [himg]
  exact IsFlatCellOf.image_homeomorph ((idealDiskDisjoint_holds P hP hne ρ ε κ W θ hρ hF).1 e₀ p₀ hp₀) g

end Poincare4D.IdealDesign
