import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.FormalImmersionSeed
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.PullbackBundleMaps
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.BundleMapLocalEquivalence

noncomputable section

/-! Microbundle-map representatives give actual isomorphisms to the target
pullback. The local isomorphism is produced by Milnor 6.4, not assumed.
This is the formal input to the equal-dimensional open immersion theorem;
it is not a realization by an immersion of the original base. -/

noncomputable section
set_option autoImplicit false
namespace PunctureSmoothing.Microbundle
open scoped ContinuousMap

variable {E B B' T T' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace B] [TopologicalSpace B']
  [TopologicalSpace T] [TopologicalSpace T']

/-- A fibrewise-injective representative covering f is an isomorphism of
germs to the actual f-pullback, after shrinking near the whole section. -/
def BundleMapRepresentative.toPullbackGermEquiv
    {ξ : Microbundle E B T} {η : Microbundle E B' T'} {f : C(B, B')}
    (F : BundleMapRepresentative ξ η f) : GermEquiv ξ (Microbundle.pullback η f) :=
  (pullbackIdentityGermEquiv ξ).symm.trans
    ((F.pullback (ContinuousMap.id B) f (fun _ ↦ rfl)).toGermEquivOfIdentityBase)

end PunctureSmoothing.Microbundle

namespace PunctureSmoothing
open Set Poincare4D DifferentialGeometry.Topology
open scoped ContinuousMap

/-- The original data supply a true germ isomorphism to the model tangent
pullback, including for the constant zero base map used in existence-only
open immersion theory. No smoothing or immersion of the puncture is assumed. -/
theorem nonempty_actual_puncture_formal_pullback
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) (f : C(({p}ᶜ : Set M), Euclidean4)) :
    Nonempty (Microbundle.GermEquiv (actualPunctureTangent p)
      (Microbundle.pullback (tangentMicrobundle (E := Euclidean4) (M := Euclidean4)) f)) := by
  obtain ⟨F⟩ := nonempty_actual_puncture_formal_immersion h p f
  exact ⟨F.toPullbackGermEquiv⟩

end PunctureSmoothing
