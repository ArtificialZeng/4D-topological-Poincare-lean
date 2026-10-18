import Poincare4D.FiniteOrientationTransitions
import Poincare4D.FiniteZeroGerms

/-! Exact intersection with the ENTIRE old immersed core, not only with
the piece displayed in an outside chart. Used to exclude hidden intersections
when a relative finger move is pasted into that actual core. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CoreReembedding.ActualCoreFreeChart
open Set Metric Topology KinkyPlumbing
open FiniteNormalGerms FiniteKinkCore
variable {n : ℕ}

theorem outsideChart_eq_core_iff (sign : Fin n → Bool) (p : outsideSource n)
    (z : SourceDisk n) :
    outsideChart sign p = coreDisk sign z ↔ (p : Ambient) = ((z : Plane), 0) := by
  constructor
  · intro he
    rcases source_cases z with hz | ⟨a, hz⟩
    · rw [core_on_outerPiece sign ⟨z, hz⟩] at he
      have hh := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective he
      exact congrArg (outsideCoordinates (n := n)) hh
    · rw [core_on_holePiece sign a ⟨z, hz⟩] at he
      exact (FiniteOrientationTransitions.outsideChart_ne_localsInclusion sign p
        ⟨a.1, GlobalPlumbingCore.localAxis (sign a.1) a.2 (holeCoordinate a ⟨z, hz⟩)⟩ he).elim
  · intro he
    have hz : ((z : Plane), (0 : Plane)) ∈ outsideSource n := he ▸ p.2
    rw [core_outsideChart sign z hz]
    exact congrArg (outsideChart sign) (Subtype.ext he)

theorem outsideChart_mem_core_range_iff (sign : Fin n → Bool) (p : outsideSource n) :
    outsideChart sign p ∈ range (coreDisk sign) ↔ p.1.2 = 0 := by
  constructor
  · rintro ⟨z, he⟩
    exact congrArg Prod.snd ((outsideChart_eq_core_iff sign p z).mp he.symm)
  · intro hz
    let z : SourceDisk n := ⟨p.1.1, (FiniteKinkAtlas.freeBase_subset n p.2.1).1⟩
    refine ⟨z, ?_⟩
    symm
    exact (outsideChart_eq_core_iff sign p z).mpr (Prod.ext rfl hz)

theorem outsideChart_ne_oldCore_of_base_ne (sign : Fin n → Bool)
    (p : outsideSource n) (z : SourceDisk n) (hz : p.1.1 ≠ (z : Plane)) :
    outsideChart sign p ≠ coreDisk sign z := by
  intro he
  exact hz (congrArg Prod.fst ((outsideChart_eq_core_iff sign p z).mp he))

theorem outsideChart_ne_oldCore_of_normal_ne (sign : Fin n → Bool)
    (p : outsideSource n) (hz : p.1.2 ≠ 0) (z : SourceDisk n) :
    outsideChart sign p ≠ coreDisk sign z := by
  intro he
  exact hz (congrArg Prod.snd ((outsideChart_eq_core_iff sign p z).mp he))

end Poincare4D.CoreReembedding.ActualCoreFreeChart
