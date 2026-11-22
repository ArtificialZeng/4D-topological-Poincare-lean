import H3XPassPresentation

/-! Geometric input for C3a, F:3843. The signed algebraic effect is checked on the
new actual presentation, and the changed belt has the parallel-copy band carrier. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H3X

open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H3 Matrix

abbrev SlideDisk := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
abbrev SlideCircle := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

private def slideBoundary : C(SlideCircle, SlideDisk) where
  toFun x := ⟨x.val, x.property.le⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

private def slideOpenDisk : Set SlideDisk :=
  {x | x.val ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1}

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {i : ℕ} {M : DMatrix (B := B) i}

/-- One real band between a moving descending sphere and a literal marked normal
copy of the stationary descending sphere. The result is the exact new belt in S'. -/
structure SlideBandGeometry (S : PassPresentation (B := B) i M)
    (t : TransvectionStruct (DIndex (B := B) i) ℤ)
    (S' : PassPresentation (B := B) i (M * t.toMatrix)) where
  parallel : C(Sphere2, S.passed.middle)
  in_marked_tube : ∃ z,
    (∀ x, parallel x = S.passed.descending_tube (Fin.cast S.three_eq.symm t.i) (x,z)) ∧
    z.val ≠ 0
  movingDisk : C(SlideDisk, Sphere2)
  copyDisk : C(SlideDisk, Sphere2)
  movingDisk_emb : IsEmbedding movingDisk
  copyDisk_emb : IsEmbedding copyDisk
  annulus : C(SlideCircle × unitInterval, S.passed.middle)
  annulus_emb : IsEmbedding annulus
  first_boundary : ∀ θ, (annulus (θ,0)).val = S.descendingVal t.j (movingDisk (slideBoundary θ))
  second_boundary : ∀ θ, annulus (θ,1) = parallel (copyDisk (slideBoundary θ))
  result_carrier :
    range (S'.descendingVal t.j) =
      (S.descendingVal t.j '' ((movingDisk '' slideOpenDisk)ᶜ)) ∪
      ((fun x => (parallel x).val) '' ((copyDisk '' slideOpenDisk)ᶜ)) ∪
      Subtype.val '' range annulus

/-- The signed single-band producer for C3a. A re-export alone does not provide
the band; the normalization bookkeeping uses the re-export projection. -/
def BandSlideLeaf (S : PassPresentation (B := B) i M)
    (t : TransvectionStruct (DIndex (B := B) i) ℤ) : Prop :=
  ∃ S' : PassPresentation (B := B) i (M * t.toMatrix),
    Nonempty (SlideBandGeometry S t S') ∧
      ∀ k, k ≠ t.j → ∀ x, S'.descendingVal k x = S.descendingVal k x

theorem oneSlideLeaf_of_band {S : PassPresentation (B := B) i M}
    {t : TransvectionStruct (DIndex (B := B) i) ℤ} (h : BandSlideLeaf S t) :
    OneSlideLeaf S t := by
  obtain ⟨S', _, he⟩ := h
  exact ⟨S', he⟩

#print axioms oneSlideLeaf_of_band
end Poincare4D.H3X
