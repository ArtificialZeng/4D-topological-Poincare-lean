import H2JStrandFit
import H2LFittedA2

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2J
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L A2X

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The problematic fit can coexist with the full frozen A2 on actual
anchored windows. Any corrected marks on its slab-fixed Y image at zero
still lack a CorneredPiece. This is an obstruction to an A2-only selector. -/
theorem actual_A2_can_lack_slab_fixed_A3 (O : AnchoredOutput seed) :
    let w := canonicalWindows O
    ∃ (F : ∀ i, FittedPatches w i) (L : Layout w),
      A2TargetR2 L (slabsOfFitted F L) (pushOfFitted (canonical_selection O) F L) ∧
      ∀ M : C(W U,W U), Injective M →
        (∀ x ∈ ((slabsOfFitted F L).Yslabs 0).carrier, M x = x) →
        ∀ Z : RelTriad U, Z.carrier = M '' (L.Yplus 0).carrier → IsEmpty (RoundedInput Z) := by
  obtain ⟨D,hno⟩ := allowed_fit_no_fixed_rounded_carrier O
  let w := canonicalWindows O
  let H := canonical_selection O
  let F : ∀ i, FittedPatches w i := fun i => if h : i = 0 then h.symm ▸ D else canonicalFit O i
  have hF : F 0 = D := by simp [F]
  let L : Layout w := {
    Yplus := fun i => (F i).Yplus (H.1.2.2.1 i).2.1.le
    Qplus := fun i => (F i).Qplus (H.1.2.2.1 i).1.le
    Z := fun i => (F i).Z
    B := canonicalY O
    X := canonicalQ O }
  refine ⟨F,L,a2_of_fitted_family H F L (fun _ => ⟨rfl,rfl,rfl⟩),?_⟩
  intro M hinj hfix Z hZ
  have hM : ∀ x ∈ D.Yslabs.carrier, M x = x := by
    change ∀ x ∈ (F 0).Yslabs.carrier, M x = x at hfix
    rw [hF] at hfix
    exact hfix
  have he : Z.carrier = M '' (D.Yplus (H.1.2.2.1 0).2.1.le).carrier := by
    change Z.carrier = M '' ((F 0).Yplus _).carrier at hZ
    rwa [hF] at hZ
  exact ⟨fun A => (hno M hinj hM).false (he ▸ A.piece)⟩

end Poincare4D.H2J
