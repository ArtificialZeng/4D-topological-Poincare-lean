import R3CB4PairSelection
import R3CAssembly

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped ContinuousMap BigOperators
namespace Poincare4D.Row34R3
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3
open Thm51Rows34
open Thm51Rows34.R2 (Plane ImmersedSurface BasedSurface FiniteIntersections TransverseSingle
  intersectionLabel intersectionSign groupRingPairing)

/-- A move of one core, retaining a compact support over its full track. -/
structure SupportedCoreHomotopy {Q : LevelTree} (f g : C(Plane, Complement Q)) where
  support : Set Plane
  compact : IsCompact support
  track : f.Homotopy g
  fixed : ∀ t z, z ∉ support → track (t,z) = f z

def SupportedCoreHomotopy.stationary {Q : LevelTree} (f : C(Plane, Complement Q)) :
    SupportedCoreHomotopy f f :=
  ⟨∅, isCompact_empty, ContinuousMap.Homotopy.refl f, fun _ _ _ => rfl⟩

/-- Concatenation fixes every point outside the union of the supports, through
both time halves, including at the joining parameter. -/
def SupportedCoreHomotopy.trans {Q : LevelTree} {f g h : C(Plane, Complement Q)}
    (A : SupportedCoreHomotopy f g) (B : SupportedCoreHomotopy g h) :
    SupportedCoreHomotopy f h where
  support := A.support ∪ B.support
  compact := A.compact.union B.compact
  track := A.track.trans B.track
  fixed := by
    intro t z hz
    have hA : z ∉ A.support := fun h => hz (Or.inl h)
    have hB : z ∉ B.support := fun h => hz (Or.inr h)
    have hagree : g z = f z := (A.track.map_one_left z).symm.trans (A.fixed 1 z hA)
    rw [ContinuousMap.Homotopy.trans_apply]
    split
    · exact A.fixed _ z hA
    · exact (B.fixed _ z hB).trans hagree

/-- The state invariant for weak Whitney descent. In each intermediate state
the actual moved cores have the same diagonal algebraic pairing. -/
structure B4Configuration {Q : LevelTree} (E : Row3Geometry Q) where
  core : PortIndex Q 1 → C(Plane, Complement Q)
  proper : ∀ a, IsProperMap (core a)
  off_boundary : ∀ a z, (core a z).val ∉ physicalBoundary Q 2
  immersion : ∀ a, ImmersedSurface (coreAmbient E) (core a)
  regular : ∀ a, (immersion a).source.regular = univ
  crossings : ∀ a, NormalCrossings (immersion a)
  disjoint : ∀ a b, a ≠ b → Disjoint (range (core a)) (range (core b))
  core_based : ∀ a, BasedSurface (core a) E.base
  dual : PortIndex Q 1 → C(CylinderSphere, Complement Q)
  dual_immersion : ∀ a, ImmersedSurface (coreAmbient E) (dual a)
  dual_regular : ∀ a, (dual_immersion a).source.regular = univ
  dual_based : ∀ a, BasedSurface (dual a) E.base
  intersections : ∀ a b, FiniteIntersections (dual_immersion a) (immersion b)
  pairing : ∀ a b, groupRingPairing (intersections a b) (dual_based a) (core_based b) =
    if a = b then (1 : MonoidAlgebra ℤ (FundamentalGroup (Complement Q) E.base)) else 0

namespace B4Configuration
variable {Q : LevelTree} {E : Row3Geometry Q} (S : B4Configuration E)

def weight : ℕ :=
  ∑ a : PortIndex Q 1, ∑ b : PortIndex Q 1, (S.intersections a b).count

def HasExcessPair : Prop :=
  ∃ a b, HasCancellingPair
    (fun i => intersectionLabel (S.dual_based a) (S.core_based b)
      ((S.intersections a b).first i) ((S.intersections a b).second i)
      ((S.intersections a b).transverse i).incidence)
    (fun i => intersectionSign (S.dual_immersion a) (S.immersion b)
      ((S.intersections a b).first i) ((S.intersections a b).second i))

theorem excess_has_pair {a b : PortIndex Q 1}
    (h : (if a = b then 1 else 0) < (S.intersections a b).count) :
    S.HasExcessPair := by
  classical
  refine ⟨a,b, ?_⟩
  refine algebraic_excess_has_pair _ _ (fun _ => ?_) (if a = b then 1 else 0) ?_ ?_
  · unfold intersectionSign
    split <;> simp
  · change groupRingPairing (S.intersections a b) (S.dual_based a) (S.core_based b) = _
    rw [S.pairing]
    split <;> simp [MonoidAlgebra.one_def]
  · simpa using h

theorem diag_pos (a : PortIndex Q 1) : 0 < (S.intersections a a).count := by
  by_contra hn
  have hz : (S.intersections a a).count = 0 := by omega
  let _ : IsEmpty (Fin (S.intersections a a).count) := by rw [hz]; infer_instance
  have hp := S.pairing a a
  simp [groupRingPairing] at hp

theorem terminal_counts (h : ¬ S.HasExcessPair) :
    (∀ a, (S.intersections a a).count = 1) ∧
    (∀ a b, a ≠ b → (S.intersections a b).count = 0) := by
  refine ⟨fun a => ?_, fun a b hab => ?_⟩
  · have hle : (S.intersections a a).count ≤ 1 :=
      Nat.le_of_not_gt (fun hgt => h (S.excess_has_pair (a := a) (b := a) (by simpa using hgt)))
    have := S.diag_pos a
    omega
  · have hle : (S.intersections a b).count ≤ 0 :=
      Nat.le_of_not_gt (fun hgt => h (S.excess_has_pair (a := a) (b := b) (by simpa [hab] using hgt)))
    omega

private def geometric_of_one (a : PortIndex Q 1) (h : (S.intersections a a).count = 1) :
    TransverseSingle (S.dual_immersion a) (S.immersion a) := by
  let P := S.intersections a a
  have hp : P.count = 1 := h
  let j : Fin P.count := ⟨0, by omega⟩
  refine ⟨P.first j, P.second j, P.transverse j, fun x y => ?_⟩
  constructor
  · intro hxy
    obtain ⟨i, hi, _⟩ := (P.complete x y).mp hxy
    have hij : i = j := Fin.ext (by have := i.isLt; change i.val = 0; omega)
    exact ⟨hij ▸ hi.1.symm, hij ▸ hi.2.symm⟩
  · rintro ⟨rfl,rfl⟩
    exact (P.transverse j).incidence

def toMovedCores (h : ¬ S.HasExcessPair)
    (H : ∀ a, SupportedCoreHomotopy (E.core a) (S.core a)) : MovedCores E where
  core := S.core
  core_proper := S.proper
  off_boundary := S.off_boundary
  support a := (H a).support
  support_compact a := (H a).compact
  track a := (H a).track.toContinuousMap
  track_zero a := (H a).track.map_zero_left
  track_one a := (H a).track.map_one_left
  track_fixed a := (H a).fixed
  immersion := S.immersion
  regular := S.regular
  crossings := S.crossings
  disjoint := S.disjoint
  dual := S.dual
  dual_immersion := S.dual_immersion
  dual_regular := S.dual_regular
  geometric a := S.geometric_of_one a ((S.terminal_counts h).1 a)
  dual_other a b hab := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    obtain ⟨i,_,_⟩ := ((S.intersections a b).complete x y).mp hy.symm
    have hi := i.isLt
    have hz := (S.terminal_counts h).2 a b hab
    omega

end B4Configuration

/-- OPEN. Prepare the diagonal algebraic family for the relative moves, with
the moved cores off the physical boundary and mutually disjoint. -/
def B4InitialConfigurationTarget : Prop :=
  ∀ (Q : LevelTree), LowNonterminal Q 2 →
    ∀ (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (E : Row3Geometry Q),
      (∀ a, Nonempty (NormalCrossings (E.core_immersion a))) →
      Row3AlgebraicDualOutput R E →
      ∃ S : B4Configuration E, ∀ a, Nonempty (SupportedCoreHomotopy (E.core a) (S.core a))

/-- OPEN. Realize a finite weak Whitney step for a state with a pair to cancel.
The support tracks refer to this step alone. The decrease counts all sphere/core
incidences, including those involving a different port. -/
def B4WeakWhitneyStepTarget : Prop :=
  ∀ (Q : LevelTree), LowNonterminal Q 2 → ∀ (E : Row3Geometry Q) (S : B4Configuration E),
    S.HasExcessPair →
    ∃ S' : B4Configuration E, S'.weight < S.weight ∧
      ∀ a, Nonempty (SupportedCoreHomotopy (S.core a) (S'.core a))

/-- The initial off-boundary disjoint algebraic family needs no preparatory move. -/
def B4Configuration.ofOriginal {Q : LevelTree} {R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)}
    {E : Row3Geometry Q} (A : Row3AlgebraicDualOutput R E)
    (cross : ∀ a, NormalCrossings (E.core_immersion a))
    (off : ∀ a z, (E.core a z).val ∉ physicalBoundary Q 2)
    (disj : ∀ a b, a ≠ b → Disjoint (range (E.core a)) (range (E.core b))) :
    B4Configuration E where
  core := E.core
  proper := E.core_proper
  off_boundary := off
  immersion := E.core_immersion
  regular := E.core_regular
  crossings := cross
  disjoint := disj
  core_based := E.core_based
  dual := A.sphere
  dual_immersion := A.immersion
  dual_regular := A.regular
  dual_based := A.based
  intersections := A.intersections
  pairing := A.pairing

/-- Descent with finite compactly supported tracks from the original cores. -/
theorem lemma31MovesTarget_of_descent (hinit : B4InitialConfigurationTarget)
    (hstep : B4WeakWhitneyStepTarget) : lemma31MovesTarget := by
  intro Q hQ R E hcross A
  let P (n : ℕ) := ∃ S : B4Configuration E, S.weight = n ∧
    ∀ a, Nonempty (SupportedCoreHomotopy (E.core a) (S.core a))
  have hex : ∃ n, P n := by
    obtain ⟨S,H⟩ := hinit Q hQ R E hcross A
    exact ⟨S.weight,S,rfl,H⟩
  classical
  obtain ⟨S,hs,H⟩ := Nat.find_spec hex
  have hno : ¬ S.HasExcessPair := by
    intro hp
    obtain ⟨S',hDecrease,K⟩ := hstep Q hQ E S hp
    have hNew : P S'.weight := ⟨S', rfl, fun a => ⟨(H a).some.trans (K a).some⟩⟩
    exact (not_lt_of_ge (Nat.find_min' hex hNew)) (hs ▸ hDecrease)
  exact ⟨S.toMovedCores hno (fun a => (H a).some)⟩

end Poincare4D.Row34R3
