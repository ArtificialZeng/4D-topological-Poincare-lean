import H3XReflectMiddle
import H3XStatementsR5
import R11FCanonical

/-! The exact old row-11 endpoint is empty. The proposed endpoint keeps the
same typed R3 return on the selected anchored H3 witness. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H3X

open OriginalCountableMorseDecomposition Section10Skeleton
open H1 H1.Handle.H1F H2F H2R5 H2R5PortBridge H3

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {seed : OriginalRealization U} {labels : Diagram106Labels}

theorem r11_old_active_returns_false (seed : OriginalRealization U) :
    ¬ R11F.actualActiveReturns seed := by
  rw [R11F.actualActiveReturns_iff]
  rintro ⟨_, _, q, p, active, _⟩
  exact (no_active_R4_joint (Q := q)).false ⟨p, active⟩

/-- One R5 input and the literal R4 row-10 return consumer on its R3 data. -/
structure ActiveReturnsOnR5 (I : AnchoredH3Input seed labels) (T : RawMiddle I.read.blueprint.core) where
  h3 : PackageAtR5 I T
  i : ℕ
  j : Fin (T.Bconstructed (i+1)).count
  h4 : R10F.H4R4.H4Output (h3.toR3 I T)

theorem activeReturnsOnR5_iff (I : AnchoredH3Input seed labels) (T : RawMiddle I.read.blueprint.core) :
    Nonempty (ActiveReturnsOnR5 I T) ↔
      ∃ p : PackageAtR5 I T, ActiveSuccessorB I T ∧ R10F.H4R4.H4TargetAt (p.toR3 I T) := by
  constructor
  · rintro ⟨p⟩
    exact ⟨p.h3, ⟨p.i, Nat.zero_lt_of_lt p.j.isLt⟩, ⟨p.h4⟩⟩
  · rintro ⟨p, ⟨i, hi⟩, ⟨h4⟩⟩
    exact ⟨⟨p, i, ⟨0, hi⟩, h4⟩⟩
#print axioms r11_old_active_returns_false
#print axioms activeReturnsOnR5_iff
end Poincare4D.H3X
