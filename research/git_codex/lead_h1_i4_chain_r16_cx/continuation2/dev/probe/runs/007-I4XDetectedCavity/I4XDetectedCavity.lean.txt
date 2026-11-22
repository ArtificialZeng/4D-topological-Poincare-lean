import I4XAdjudicate
import I4XCoreBoundary
import H1I2R3Connected
import Poincare4D.HurewiczNaturality

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open Poincare4D.CircleHomologyWinding.HurewiczCompat

theorem h1_inclusion_surjective_of_relativePi1 {Z : Type} [TopologicalSpace Z] {A X : Set Z}
    [PathConnectedSpace X] (a : A) (hAX : A ⊆ X)
    (h : RelativePi1Zero A X hAX) :
    Surjective (integralSingularHomologyMap 1 (inc A X hAX)) := by
  intro y
  let j := inc A X hAX
  obtain ⟨γ, hγ⟩ := hurewiczOne_surjective (j a) (Multiplicative.ofAdd y)
  obtain ⟨γ⟩ := γ
  induction γ using Path.Homotopic.Quotient.ind with
  | mk p =>
    obtain ⟨q, hpq⟩ := h a a p
    refine ⟨integralLoopHomologyClass q, ?_⟩
    have hpy : integralLoopHomologyClass p = y := congrArg Multiplicative.toAdd hγ
    exact (integralLoopHomologyClass_map j q).trans
      ((integralLoopHomologyClass_eq_of_homotopic hpq).symm.trans hpy)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

theorem side_h1_surjective_of_tail_input (R : OriginalRealization U)
    {d m n h : ℕ} {X : Set (W U)} (N : NeatFrontier U X)
    (ht : TailInput R d m n h X) (hne : X.Nonempty) (s : Side) :
    Surjective (integralSingularHomologyMap 1 (inc (X ∩ sideSet U s) X inter_subset_left)) := by
  obtain ⟨x, hx⟩ := hne
  have hInv1 := ht.invariants.1 (by decide)
  have hInv2 := ht.invariants.2.1 (by decide)
  have hInv3 := ht.invariants.2.2.1 (by decide)
  have : PathConnectedSpace X :=
    ⟨⟨⟨x, hx⟩⟩, H1I2.neat_all_joined R N hInv1 h ht.deep⟩
  have h2 : EndComponents (sideSet U s) X := by
    cases s
    · exact hInv2.1
    · exact hInv2.2
  have h3 : RelativePi1Zero (X ∩ sideSet U s) X inter_subset_left := by
    cases s
    · exact hInv3.1
    · exact hInv3.2
  obtain ⟨v, _⟩ := h2.1 ⟨x, hx⟩
  let a : (X ∩ sideSet U s : Set (W U)) := ⟨v.val.val, v.val.property, v.property⟩
  exact h1_inclusion_surjective_of_relativePi1 a inter_subset_left h3

/-- A clopen interior component with a detected class supplies the obstruction
without a separate relative cycle construction. -/
def DetectedClopenFrontier (n : ℕ) (X : Set (W U)) : Prop :=
  ∃ C : Set (W U), C.Nonempty ∧ C ⊆ frontier X ∧
    IsClopen {x : frontier X | x.val ∈ C} ∧ C ⊆ interiorStratum U ∧
    ∃ (a : integralSingularHomology 1 ({x : minusBoundary n X | x.val.val ∈ C} : Set _)),
      integralSingularHomologyMap 1
        ((singularSubspaceInclusion (minusBoundary n X)).comp
          (singularSubspaceInclusion {x : minusBoundary n X | x.val.val ∈ C})) a ≠ 0

theorem hasClopenObstruction_of_detected (R : OriginalRealization U)
    {d m n h : ℕ} {X : Set (W U)} (N : NeatFrontier U X)
    (ht : TailInput R d m n h X) (hc : DetectedClopenFrontier n X) :
    HasClopenObstruction R n X := by
  obtain ⟨C, hne, hsub, hcl, hint, a, ha⟩ := hc
  let V := sideSet U (minusSide n)
  let A := minusBoundary n X
  let D : Set A := {x | x.val.val ∈ C}
  let i : C((X ∩ V : Set (W U)), X) := inc (X ∩ V) X inter_subset_left
  let j : C(D, X) := (singularSubspaceInclusion A).comp (singularSubspaceInclusion D)
  let k : C((Dᶜ : Set A), X) :=
    (singularSubspaceInclusion A).comp (singularSubspaceInclusion Dᶜ)
  let l : C((X ∩ V : Set (W U)), (Dᶜ : Set A)) :=
    ⟨fun x => ⟨⟨⟨x.val, x.property.1⟩, Or.inr x.property⟩,
        fun hC => interiorStratum_avoids_side (minusSide n) (hint hC) x.property.2⟩,
      ((continuous_subtype_val.subtype_mk _).subtype_mk _).subtype_mk _⟩
  have hXne : X.Nonempty := hne.mono (hsub.trans ht.closed.frontier_subset)
  have hi := side_h1_surjective_of_tail_input R N ht hXne (minusSide n)
  obtain ⟨b, hb⟩ := hi (integralSingularHomologyMap 1 j a)
  have he : integralSingularHomologyMap 1 j a =
      integralSingularHomologyMap 1 k (integralSingularHomologyMap 1 l b) := by
    rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp]
    exact hb.symm
  exact ⟨C, ht.closed, hsub, hcl, hint,
    obstruction_of_matching_boundary_classes
      (I4C.clopen_in_minusBoundary R ht.closed hsub hcl hint) a
        (integralSingularHomologyMap 1 l b) he ha⟩

end Poincare4D.H1.Handle.I4X
