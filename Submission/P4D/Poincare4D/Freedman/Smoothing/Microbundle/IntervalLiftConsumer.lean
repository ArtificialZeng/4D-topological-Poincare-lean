import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.PullbackBundleMaps
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.BundleMapLocalEquivalence
import Mathlib.Topology.Homotopy.Contractible

noncomputable section

/-! The actual consumer of Milnor's interval-retraction lift (Lemma 6.9).
The lift is still an explicit input. Endpoint equivalence is constructed from
it, using the proved local equivalence theorem and actual subtype pullbacks.
This file does not claim the remaining lift producer or Theorem 3.1. -/

noncomputable section
set_option autoImplicit false

namespace PunctureSmoothing.Microbundle
open scoped ContinuousMap

variable {E A B T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace T]

def intervalEnd (A : Type*) [TopologicalSpace A] (t : unitInterval) :
    C(A, A × unitInterval) :=
  ⟨fun a ↦ (a, t), continuous_id.prodMk continuous_const⟩

/-- The specific base retraction that the remaining geometric producer must lift. -/
def intervalRetraction (A : Type*) [TopologicalSpace A] :
    C(A × unitInterval, A × unitInterval) :=
  ⟨fun p ↦ (p.1, 1), continuous_fst.prodMk continuous_const⟩

/-- A lift of the interval retraction identifies the two actual endpoint pullbacks. -/
def endpointGermEquivOfLift (ξ : Microbundle E B T) (H : C(A × unitInterval, B))
    (L : BundleMapRepresentative (pullback ξ H) (pullback ξ H)
      (intervalRetraction A)) :
    GermEquiv (pullback ξ (H.comp (intervalEnd A 0)))
      (pullback ξ (H.comp (intervalEnd A 1))) :=
  (pullbackCompositionGermEquiv ξ H (intervalEnd A 0)).symm.trans
    (((L.pullback (intervalEnd A 0) (intervalEnd A 1) (fun _ ↦ rfl))
      |>.toGermEquivOfIdentityBase).trans
        (pullbackCompositionGermEquiv ξ H (intervalEnd A 1)))

/-- Convert Mathlib's time-first homotopy into the base-first interval family. -/
def homotopyFamily {f g : C(A, B)} (H : ContinuousMap.Homotopy f g) :
    C(A × unitInterval, B) :=
  ⟨fun p ↦ H (p.2, p.1), H.continuous.comp continuous_swap⟩

@[simp] theorem homotopyFamily_zero {f g : C(A, B)} (H : ContinuousMap.Homotopy f g) :
    (homotopyFamily H).comp (intervalEnd A 0) = f := by
  ext a
  exact H.apply_zero a

@[simp] theorem homotopyFamily_one {f g : C(A, B)} (H : ContinuousMap.Homotopy f g) :
    (homotopyFamily H).comp (intervalEnd A 1) = g := by
  ext a
  exact H.apply_one a

/-- Conditional homotopy invariance with only the concrete interval lift remaining. -/
theorem nonempty_pullbackGermEquiv_of_intervalLift (ξ : Microbundle E B T)
    {f g : C(A, B)} (H : ContinuousMap.Homotopy f g)
    (L : BundleMapRepresentative (pullback ξ (homotopyFamily H))
      (pullback ξ (homotopyFamily H)) (intervalRetraction A)) :
    Nonempty (GermEquiv (pullback ξ f) (pullback ξ g)) := by
  have e := endpointGermEquivOfLift ξ (homotopyFamily H) L
  rw [homotopyFamily_zero, homotopyFamily_one] at e
  exact ⟨e⟩

/-- A lift for one chosen contraction suffices. The identity and constant endpoints
are identified with the original microbundle and the genuine trivial microbundle. -/
theorem isTrivial_of_contractionLift (ξ : Microbundle E B T) (b : B)
    (H : ContinuousMap.Homotopy (ContinuousMap.id B) (ContinuousMap.const B b))
    (L : BundleMapRepresentative (pullback ξ (homotopyFamily H))
      (pullback ξ (homotopyFamily H)) (intervalRetraction B)) : ξ.IsTrivial := by
  obtain ⟨e⟩ := nonempty_pullbackGermEquiv_of_intervalLift ξ H L
  exact ⟨(pullbackIdentityGermEquiv ξ).symm.trans
    (e.trans (pullbackConstantGermEquiv ξ b))⟩

/-- Contractibility supplies the contraction; producing its interval lift remains
explicit. This is not an unconditional contractible-base triviality theorem. -/
theorem isTrivial_of_contractibleSpace_and_intervalLifts [ContractibleSpace B]
    (ξ : Microbundle E B T)
    (lift : ∀ (b : B)
      (H : ContinuousMap.Homotopy (ContinuousMap.id B) (ContinuousMap.const B b)),
      Nonempty (BundleMapRepresentative (pullback ξ (homotopyFamily H))
        (pullback ξ (homotopyFamily H)) (intervalRetraction B))) : ξ.IsTrivial := by
  obtain ⟨b, ⟨H⟩⟩ := id_nullhomotopic B
  obtain ⟨L⟩ := lift b H
  exact isTrivial_of_contractionLift ξ b H L

end PunctureSmoothing.Microbundle
