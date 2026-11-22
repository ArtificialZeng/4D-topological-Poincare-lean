import H2FSanityR3

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F

open Section10Skeleton OriginalCountableMorseDecomposition B2S

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {Z : RelTriad U} {A : RoundedInput Z} {S : MorseState A.boundaryData}

theorem b3bR3_of_b3bR2 {M : MorsePresentationR2 S} (old : B3bTargetR2 M) :
    B3bTargetR3 M := by
  refine ⟨⟨old.1,old.2.1⟩,fun p => ⟨?_,?_⟩⟩
  · intro hp
    obtain ⟨j,htrace,hcenter⟩ := (old.2.2 p).1 hp
    exact ⟨j,htrace.symm.subset,hcenter⟩
  · intro hp
    obtain ⟨j,htrace,hcenter⟩ := (old.2.2 p).2 hp
    exact ⟨j,htrace.symm.subset,hcenter⟩

/-- Precise test on a candidate *actual* native presentation. Both B3 leaves
must hold on the same cuts, on the same opened core, and for the whole
critical set. This benchmark is open on an actual sided positive model. -/
def JointB3ModelR3 (M : MorsePresentationR2 S) : Prop :=
  (∃ p r q : Crit S,
    Index S p = 2 ∧ Index S q = 3 ∧ S.f p < S.f r ∧ S.f r < S.f q) ∧
  B3aTargetR3 M ∧ B3bTargetR3 M

/-- A necessary condition on the *same* final R5.1 triad of a candidate.
The accepted no-handle cylinder cannot witness this test. -/
theorem joint_B3_model_requires_positive_R51_R3 {M : MorsePresentationR2 S}
    (h : JointB3ModelR3 M) :
    0 < M.core.canonical.triad.filtration.two ∧ 0 < M.core.canonical.triad.filtration.three := by
  obtain ⟨⟨p,_,q,hp,hq,_,_⟩,_,hm⟩ := h
  obtain ⟨j,_,_⟩ := (hm.2 p).1 hp
  obtain ⟨k,_,_⟩ := (hm.2 q).2 hq
  exact ⟨Nat.zero_lt_of_lt j.isLt,Nat.zero_lt_of_lt k.isLt⟩

end Poincare4D.H2F
