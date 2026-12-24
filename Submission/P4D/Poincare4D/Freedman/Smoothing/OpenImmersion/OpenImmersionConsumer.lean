import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.FormalImmersionPullback
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.LocalHomeomorphSmoothing

noncomputable section

/-! Existence-only consumer for the equal-dimensional open immersion theorem.
The actual formal germ is constructed and the resulting local homeomorphism
supplies a smooth atlas on the same topology. The realization principle itself
is an explicit, unproved argument. In particular the realized map is NOT
required to equal the original constant base map.
-/

noncomputable section
set_option autoImplicit false
namespace PunctureSmoothing
open Set Topology TopologicalSpace Poincare4D Poincare4D.ActualProductConsumer
open DifferentialGeometry.Topology ProperCobordism
open scoped ContinuousMap Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]

/-- The existence consequence of the open immersion theorem, specialized to
the actual puncture and Euclidean target. This proposition is NOT proved here.
The original puncture supplies every premise, including a genuine formal
pullback germ. The conclusion allows a new map, as immersion theory requires. -/
def ActualPunctureOpenImmersionInput (p : M) : Prop :=
  ConnectedSpace ({p}ᶜ : Set M) →
  NoncompactSpace ({p}ᶜ : Set M) →
  SecondCountableTopology ({p}ᶜ : Set M) →
  MetrizableSpace ({p}ᶜ : Set M) →
  ∀ f : C(({p}ᶜ : Set M), Euclidean4),
    Nonempty (Microbundle.GermEquiv (actualPunctureTangent p)
      (Microbundle.pullback (tangentMicrobundle (E := Euclidean4) (M := Euclidean4)) f)) →
    ∃ g : ({p}ᶜ : Set M) → Euclidean4, IsLocalHomeomorph g

/-- Actual germ data and the unproved open immersion principle give exactly
the existing noncompact smoothing input. The new atlas retains the topology. -/
theorem noncompact_smoothing_of_open_immersion (p : M)
    (realize : ActualPunctureOpenImmersionInput p)
    (hc : ConnectedSpace ({p}ᶜ : Set M))
    (hn : NoncompactSpace ({p}ᶜ : Set M))
    (hs : SecondCountableTopology ({p}ᶜ : Set M))
    (hm : MetrizableSpace ({p}ᶜ : Set M))
    (ht : (actualPunctureTangent p).IsTrivial) :
    ∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c;
      IsManifold (𝓘(ℝ, Euclidean4)) ∞ ({p}ᶜ : Set M) := by
  let f : C(({p}ᶜ : Set M), Euclidean4) := ContinuousMap.const _ 0
  obtain ⟨F⟩ := Microbundle.nonempty_modelTangentRepresentative_of_isTrivial _ ht f
  obtain ⟨g, hg⟩ := realize hc hn hs hm f ⟨F.toPullbackGermEquiv⟩
  obtain ⟨c, hc, _⟩ := LocalHomeomorphSmoothing.exists_euclidean_smooth_structure g hg
  exact ⟨c, hc⟩

/-- All soft hypotheses and the tangent-germ seed come from the original
data. Only the actual open immersion existence theorem remains as input. -/
theorem exists_actual_puncture_smoothing_of_open_immersion
    (h : M ≃ₕ Sphere4) (p : M) (realize : ActualPunctureOpenImmersionInput p) :
    ∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c;
      IsManifold (𝓘(ℝ, Euclidean4)) ∞ ({p}ᶜ : Set M) :=
  exists_actual_puncture_smoothing_of_microbundle_inputs h p
    (fun _ _ ↦ actualPunctureTangent_isTrivial h p)
    (noncompact_smoothing_of_open_immersion p realize)

end PunctureSmoothing
