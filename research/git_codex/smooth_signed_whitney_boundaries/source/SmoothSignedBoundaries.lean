import LiftedOriginalPairs

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped Manifold ContDiff unitInterval BigOperators
namespace Poincare4D.SmoothSignedWhitneyBoundaries
open CleanSphereArcs WhiskeredWhitney ActualWhitneyCircle SignedWhitneyFillings
open SmoothDisjointSphereArcs
universe u v w
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type v} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
    (V : Type w) [TopologicalSpace V] [ChartedSpace H V] [T2Space V] [IsManifold J ∞ V]

/-- DS204/C3 supplies the actual label-preserving signed matching. The new
smooth lifted networks supply ONE actual arc family; C3 fills those SAME arcs. -/
theorem smoothSignedBoundaryTarget_holds : smoothSignedBoundaryTarget J V := by
  intro f g hf hg hfs hgs hfr hgr hfinite W sign hsign hzero
  classical
  let _ : Fintype (ActualIntersection f g) := hfinite.fintype
  obtain ⟨mate,hi,hfixed,hlabel,hreverse⟩ :=
    GroupRingSignPairing.exists_label_preserving_opposite_pairing
      (actualIntersectionLabel W) sign hsign hzero
  have hrep := positive_representatives_unique mate hi sign hsign hreverse
  have hbij := positiveEndpoints_bijective mate hi sign hsign hreverse
  let _ : Fintype (PositiveIndex sign) := Fintype.ofFinite (PositiveIndex sign)
  let e : PositiveIndex sign ⊕ PositiveIndex sign → V :=
    fun z => (positiveEndpoints mate sign z).val
  have he : Injective e := Subtype.val_injective.comp hbij.injective
  have hcover : range e=range f ∩ range g := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact (positiveEndpoints mate sign i).property
    · intro hz
      obtain ⟨i,hi'⟩ := hbij.surjective ⟨z,hz⟩
      exact ⟨i,congrArg Subtype.val hi'⟩
  obtain ⟨A,hA,hdisjoint⟩ :=
    lifted_sheets_of_endpoint_enumeration f g hf hg hfs hgs hfr hgr e he hcover
  have hdisk : ∀ p : PositiveIndex sign, ∃ D : C(ClosedDisk,V),
      IsClosedEmbedding (circleMap (A p).smooth.pair) ∧ ∀ z : Circle,
        D ⟨z.val,sphere_subset_closedBall z.property⟩=circleMap (A p).smooth.pair z := by
    intro p
    exact fill_chosen_actual_arcs f g hf hg W p.val (mate p.val)
      (hlabel p.val).symm (A p).smooth.pair (hA p)
  choose D hD using hdisk
  have hfamily : SignedFamilyGeometry f g mate sign (fun p => (A p).smooth.pair) D :=
    fun p => ⟨hA p,(hD p).1,(hD p).2⟩
  have hcircles : Pairwise (fun p q =>
      Disjoint (range (circleMap (A p).smooth.pair)) (range (circleMap (A q).smooth.pair))) := by
    intro p q hpq
    rw [circleMap_range,circleMap_range]
    exact hdisjoint hpq
  exact ⟨mate,hi,hfixed,hlabel,hreverse,hrep,A,D,hfamily,hcircles⟩

end Poincare4D.SmoothSignedWhitneyBoundaries

#print axioms Poincare4D.SmoothSignedWhitneyBoundaries.smoothSignedBoundaryTarget_holds
