import ActualClosedCompactComponentDeletion
import RetainedClosedComponents

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace Function
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.ActualRetainedComplementIntervals
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ActualClosedCompactComponentDeletion ActualRegularTailPush

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- The actual compact-component locus in the CLOSED raw tail is closed in
SAME W. Relative clopenness is supplied by the original true instant push,
not inferred from arbitrary closed subsets being locally connected. -/
theorem original_deleted_raw_tail_isClosed (R : OriginalRealization U) (m : ℕ) :
    IsClosed ({x : CappedCylinder (U : Set P) | R.inputs.level m ≤ R.function x} \ retainedSet R m) := by
  let : LocallyConnectedSpace (CappedCylinder (U : Set P)) :=
    ActualImprovedCompactEndComponents.actual_locallyConnectedSpace
  let A : Set (CappedCylinder (U : Set P)) := {x | R.inputs.level m ≤ R.function x}
  let B : Set (CappedCylinder (U : Set P)) := {x | R.inputs.level m < R.function x}
  have hA : IsClosed A := isClosed_le continuous_const R.data.smooth.continuous
  have hB : IsOpen B := isOpen_lt continuous_const R.data.smooth.continuous
  have hBA : B ⊆ A := fun _ hx => (show R.inputs.level m < R.function _ from hx).le
  obtain ⟨D⟩ := original_regular_tail_push R m
  have hcl : IsClopen ((Subtype.val : A → CappedCylinder (U : Set P)) ⁻¹' retainedSet R m) :=
    RetainedClosedComponents.isClopen_preimage_retained hA hB hBA D.deformation D.zero D.positive
  have hc : IsClosed (((Subtype.val : A → CappedCylinder (U : Set P)) ⁻¹'
      retainedSet R m)ᶜ) := hcl.compl.1
  have himg := hA.isClosedMap_subtype_val _ hc
  have heq : (Subtype.val : A → CappedCylinder (U : Set P)) ''
      (((Subtype.val : A → CappedCylinder (U : Set P)) ⁻¹' retainedSet R m)ᶜ) =
      A \ retainedSet R m := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hxA, hxS⟩
      exact ⟨⟨x, hxA⟩, hxS, rfl⟩
  rw [heq] at himg
  exact himg

/-- Real parameter data for SAME original R: the retained preimage is closed,
its height is nonnegative, and the complete positive raw-deleted island set
on Icc01 is actually compact. No compact K or clopen certificate is an input. -/
theorem original_curve_retained_parameter_data
    (R : OriginalRealization U) (m : ℕ)
    {Y : Type*} [TopologicalSpace Y] (e : C(Y, CappedCylinder (U : Set P)))
    (γ : ℝ → Y) (hγ : Continuous γ) (φ : ℝ → ℝ)
    (hheight : ∀ t, R.function (e (γ t)) = φ t) :
    IsClosed {t : ℝ | e (γ t) ∈ retainedSet R m} ∧
      (∀ t, e (γ t) ∈ retainedSet R m → R.inputs.level m ≤ φ t) ∧
      IsCompact {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ R.inputs.level m ≤ φ t ∧
        e (γ t) ∉ retainedSet R m} := by
  have hQ : IsClosed {t : ℝ | e (γ t) ∈ retainedSet R m} :=
    (original_retention_topology R m).1.preimage (e.continuous.comp hγ)
  have hraw : ∀ t, e (γ t) ∈ retainedSet R m → R.inputs.level m ≤ φ t := by
    intro t ht
    have h := ht.1
    change R.inputs.level m ≤ R.function (e (γ t)) at h
    rwa [hheight t] at h
  have hclosed : IsClosed {t : ℝ | R.inputs.level m ≤ φ t ∧
      e (γ t) ∉ retainedSet R m} := by
    have h := (original_deleted_raw_tail_isClosed R m).preimage (e.continuous.comp hγ)
    convert h using 1
    ext t
    change (R.inputs.level m ≤ φ t ∧ e (γ t) ∉ retainedSet R m) ↔
      (R.inputs.level m ≤ R.function (e (γ t)) ∧ e (γ t) ∉ retainedSet R m)
    rw [hheight t]
  exact ⟨hQ, hraw, isCompact_Icc.inter_right hclosed⟩

end Poincare4D.ActualRetainedComplementIntervals
