import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.ActualPunctureTangent
import Submission.P4D.Poincare4D.Freedman.Proper.ActualBareProductConsumer
import Mathlib.Geometry.Manifold.Metrizable

noncomputable section

/-!+# The exact remaining smoothing dependency

Freedman (1982), printed p.366, Corollary 1.2 uses an UNSTABLE rank-n
lift of the actual tangent microbundle along BO(n) → BTop(n) on a connected
noncompact manifold, including n = 4. Contractibility eliminates the lifting
obstruction. Neither that lifting theory nor the noncompact smoothing theorem
has been formalized here.

For THIS contractible puncture, a trivialization of the tangent MICROBundle
GERM supplies the trivial rank-four vector-bundle reduction in that argument.
We expose the two remaining specialized mathematical implications as theorem
arguments. They are not structure fields, axioms, or proved declarations.
The conclusion below is literally the smoothing input of the actual consumer.
-/
noncomputable section
set_option autoImplicit false

namespace PunctureSmoothing
open Set Topology TopologicalSpace Poincare4D Poincare4D.ProperRecognition
open scoped ContinuousMap Manifold ContDiff
universe u

variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]

/-- Noncompactness is a direct consequence of the already proved proper
equivalence; its maps and homotopies are reused, not reconstructed. -/
theorem actualPuncture_noncompact (h : M ≃ₕ Sphere4) (p : M) :
    NoncompactSpace ({p}ᶜ : Set M) := by
  obtain ⟨F, G, hF, hG, hrest⟩ := exists_proper_homotopy_equivalence_puncture h p
  refine ⟨?_⟩
  intro hc
  exact noncompact_univ Euclidean4 (by
    simpa only [preimage_univ] using hG.isCompact_preimage hc)

/-- Conditional reduction only. The first explicit residual input is the
contractible-base trivialization theorem for the actual tangent germ. The
second is the noncompact rank-four smoothing theorem restricted to a trivial
tangent germ. Establishing either implication is future work.

Connectedness, noncompactness, second countability, and metrizability are
supplied from proved code. The topology is always the original subtype
topology. The selected smooth atlas need not be the original topological one.
-/
theorem exists_actual_puncture_smoothing_of_microbundle_inputs
    (h : M ≃ₕ Sphere4) (p : M)
    (contractible_trivialization : MetrizableSpace ({p}ᶜ : Set M) →
      ContractibleSpace ({p}ᶜ : Set M) →
      (actualPunctureTangent p).IsTrivial)
    (noncompact_smoothing :
      ConnectedSpace ({p}ᶜ : Set M) →
      NoncompactSpace ({p}ᶜ : Set M) →
      SecondCountableTopology ({p}ᶜ : Set M) →
      MetrizableSpace ({p}ᶜ : Set M) →
      (actualPunctureTangent p).IsTrivial →
      ∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
        letI : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c;
        IsManifold (𝓘(ℝ, Euclidean4)) ∞ ({p}ᶜ : Set M)) :
    ∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      letI : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c;
      IsManifold (𝓘(ℝ, Euclidean4)) ∞ ({p}ᶜ : Set M) := by
  let : ContractibleSpace ({p}ᶜ : Set M) :=
    contractibleSpace_compl_singleton_of_homotopyEquiv_sphere4 h p
  let : SecondCountableTopology M := secondCountableTopology_of_homotopyEquiv_sphere4 h
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) :=
    TopologicalSpace.Opens.instChartedSpace (s := ⟨{p}ᶜ, isOpen_compl_singleton⟩)
  let : LocallyCompactSpace ({p}ᶜ : Set M) :=
    ChartedSpace.locallyCompactSpace Euclidean4 ({p}ᶜ : Set M)
  have hm : MetrizableSpace ({p}ᶜ : Set M) :=
    Manifold.metrizableSpace (𝓘(ℝ, Euclidean4)) ({p}ᶜ : Set M)
  exact noncompact_smoothing inferInstance (actualPuncture_noncompact h p)
    inferInstance hm (contractible_trivialization hm inferInstance)

end PunctureSmoothing
