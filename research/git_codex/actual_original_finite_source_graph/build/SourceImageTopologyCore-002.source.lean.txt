import SourceEndpointFiberCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSourceGraph
open Set Function Metric Topology
open ManifoldRelativeImmersion ActualOriginalJointPlumbing
variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  {cap g : ℂ → X} {S C : Set ℂ}

omit [ChartedSpace (EuclideanHalfSpace 4) X] in
lemma source_eval_continuous (hc : ContinuousOn cap S) (hg : ContinuousOn g C) :
    Continuous (sourceEval cap g : SourceSum S C → X) :=
  hc.domRestrict.sumElim hg.domRestrict

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] in
lemma source_eval_mem (p : SourceSum S C) : sourceEval cap g p∈sourceImage cap g S C := by
  rcases p with z|z
  · exact Or.inl ⟨z.val,z.property,rfl⟩
  · exact Or.inr ⟨z.val,z.property,rfl⟩

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] in
lemma source_image_onto (z : X) (hz : z∈sourceImage cap g S C) :
    ∃ p : SourceSum S C,sourceEval cap g p=z := by
  rcases hz with ⟨x,hx,rfl⟩|⟨y,hy,rfl⟩
  · exact ⟨Sum.inl ⟨x,hx⟩,rfl⟩
  · exact ⟨Sum.inr ⟨y,hy⟩,rfl⟩

lemma source_sum_compact (hS : IsCompact S) (hC : IsCompact C) :
    IsCompact (univ : Set (SourceSum S C)) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  exact isCompact_univ

lemma source_quotient_compact (J : JointFinitePlumbing cap g S C) (hS : IsCompact S) (hC : IsCompact C) :
    IsCompact (univ : Set (SourceQuotient J)) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  exact isCompact_univ

omit [ChartedSpace (EuclideanHalfSpace 4) X] in
lemma source_image_compact (hS : IsCompact S) (hC : IsCompact C)
    (hc : ContinuousOn cap S) (hg : ContinuousOn g C) : IsCompact (sourceImage cap g S C) :=
  (hS.image_of_continuousOn hc).union (hC.image_of_continuousOn hg)

/-- Descend the ORIGINAL source maps through explicit endpoint-graph equality. -/
def sourceDesc (J : JointFinitePlumbing cap g S C) : SourceQuotient J → sourceImage cap g S C :=
  Quotient.lift (fun p => ⟨sourceEval cap g p,source_eval_mem p⟩)
    (fun _p _q h => Subtype.ext (source_generated_value J h))

lemma sourceDesc_mk (J : JointFinitePlumbing cap g S C) (p : SourceSum S C) :
    (sourceDesc J (Quotient.mk (sourceSetoid J) p)).val=sourceEval cap g p := rfl

lemma sourceDesc_continuous (J : JointFinitePlumbing cap g S C)
    (hc : ContinuousOn cap S) (hg : ContinuousOn g C) : Continuous (sourceDesc J) :=
  ((source_eval_continuous hc hg).subtype_mk _).quotient_lift _

lemma sourceDesc_injective (J : JointFinitePlumbing cap g S C) : Injective (sourceDesc J) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro p q heq
  exact Quotient.sound (source_value_generated J (congrArg Subtype.val heq))

lemma sourceDesc_surjective (J : JointFinitePlumbing cap g S C) : Surjective (sourceDesc J) := by
  intro z
  obtain ⟨p,hp⟩ := source_image_onto z.val z.property
  exact ⟨Quotient.mk (sourceSetoid J) p,Subtype.ext hp⟩

/-- True compact-source/T2-image quotient Homeomorph, with original values. -/
def sourceImageHomeomorph [T2Space X] (J : JointFinitePlumbing cap g S C)
    (hS : IsCompact S) (hC : IsCompact C) (hc : ContinuousOn cap S) (hg : ContinuousOn g C) :
    SourceQuotient J ≃ₜ sourceImage cap g S C := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let e := Equiv.ofBijective (sourceDesc J) ⟨sourceDesc_injective J,sourceDesc_surjective J⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := e) (sourceDesc_continuous J hc hg)

lemma sourceImageHomeomorph_mk [T2Space X] (J : JointFinitePlumbing cap g S C)
    (hS : IsCompact S) (hC : IsCompact C) (hc : ContinuousOn cap S) (hg : ContinuousOn g C)
    (p : SourceSum S C) :
    (sourceImageHomeomorph J hS hC hc hg (Quotient.mk (sourceSetoid J) p)).val=sourceEval cap g p := rfl

end Poincare4D.ActualOriginalSourceGraph
#print axioms Poincare4D.ActualOriginalSourceGraph.sourceImageHomeomorph
