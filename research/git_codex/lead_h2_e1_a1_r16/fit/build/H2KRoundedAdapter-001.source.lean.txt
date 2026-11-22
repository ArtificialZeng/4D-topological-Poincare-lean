import H2KStatements
import A3RResidual

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {O : AnchoredOutput seed} {L : Layout (canonicalWindows O)}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def jointYInputFrom (A : JointMarkSupply L) (i : ℕ) : RoundedInput (L.Yplus i) :=
  Classical.choose (A.Y i).rounded

def jointQInputFrom (A : JointMarkSupply L) (i : ℕ) : RoundedInput (L.Qplus i) :=
  Classical.choose (A.Q i).rounded

theorem a3_from_jointMarkSupply (A : JointMarkSupply L) :
    A3Target L (jointYInputFrom A) (jointQInputFrom A) ∧
    (∀ i, Nonempty (B2S.StandaloneR3b.AdmissibleInputR3 (jointYInputFrom A i).boundaryData) ∧
      (A.Y i).seed ∈ interior (L.Yplus i).carrier \ closure (jointYInputFrom A i).boundaryData.N) ∧
    (∀ i, Nonempty (B2S.StandaloneR3b.AdmissibleInputR3 (jointQInputFrom A i).boundaryData) ∧
      (A.Q i).seed ∈ interior (L.Qplus i).carrier \ closure (jointQInputFrom A i).boundaryData.N) := by
  refine ⟨a3Target_of_protected_bands L _ _ (fun i => (A.Y i).bands) (fun i => (A.Q i).bands),?_,?_⟩
  · intro i
    obtain ⟨⟨D⟩,hx⟩ := Classical.choose_spec (A.Y i).rounded
    exact ⟨⟨reviewedAdmissible D⟩,hx⟩
  · intro i
    obtain ⟨⟨D⟩,hx⟩ := Classical.choose_spec (A.Q i).rounded
    exact ⟨⟨reviewedAdmissible D⟩,hx⟩

end Poincare4D.H2K
