import H2JStatements

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2J
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L B2S

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {O : AnchoredOutput seed} {B X : ℕ → RelTriad U} {J : JointCorrection O B X}

def jointYInputFrom (A : JointMarkSupply J) (i : ℕ) : RoundedInput ((jointLayoutFrom J).Yplus i) :=
  Classical.choose (A.Y i).rounded

def jointQInputFrom (A : JointMarkSupply J) (i : ℕ) : RoundedInput ((jointLayoutFrom J).Qplus i) :=
  Classical.choose (A.Q i).rounded

/-- T3 adapter. The same chosen pieces give the frozen assertion and
both needed protected-band certificates with explicit seed residents. -/
theorem a3_from_jointMarkSupply (A : JointMarkSupply J) :
    A3Target (jointLayoutFrom J) (jointYInputFrom A) (jointQInputFrom A) ∧
    (∀ i, Nonempty (AdmissibleInputR3 (jointYInputFrom A i).boundaryData) ∧
      (A.Y i).seed ∈ interior (J.Y i).carrier \ closure (jointYInputFrom A i).boundaryData.N) ∧
    (∀ i, Nonempty (AdmissibleInputR3 (jointQInputFrom A i).boundaryData) ∧
      (A.Q i).seed ∈ interior (J.Q i).carrier \ closure (jointQInputFrom A i).boundaryData.N) :=
  ⟨a3Target_of_protected_bands (jointLayoutFrom J) _ _ (fun i => (A.Y i).bands) (fun i => (A.Q i).bands),
    fun i => Classical.choose_spec (A.Y i).rounded,fun i => Classical.choose_spec (A.Q i).rounded⟩

end Poincare4D.H2J
