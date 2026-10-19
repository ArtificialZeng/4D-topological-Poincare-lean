import RelativeAgree
import Contract

noncomputable section
open Set Function Metric
open LashofFormalSpatialGerms
open PunctureSmoothing PunctureSmoothing.Microbundle
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyDerivedHandlePair

namespace DS027

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type*} [TopologicalSpace P]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q]
  {s : Finset E}

/-- The DS026 instantiation: on the original derived cell, the pulled-back formal representative
and the two agreements, with the actual isotopy data retained. -/
theorem ds026_instantiation
    (R : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    {V : TopologicalSpace.Opens E}
    (F : FormalRepresentative (E := E) P E Q ((derivedNeighborhoodCell R s).space))
    {c : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) E}
    {Ht : unitInterval → E ≃ₜ E}
    {K : Set E} (hK : IsCompact K) (hKsub : K ⊆ interior (derivedNeighborhoodCell R s).space)
    (hcont : Continuous (fun z : unitInterval × E => Ht z.1 z.2))
    (h0 : Ht 0 = Homeomorph.refl E)
    (hC : ∀ t, Ht t '' (derivedNeighborhoodCell R s).space = (derivedNeighborhoodCell R s).space)
    (hfix : ∀ t x, x ∉ K → Ht t x = x)
    {O : TopologicalSpace.Opens E}
    (hfixO : ∀ t x, x ∈ O → Ht t x = x)
    (htrace : lowerTrace R s ⊆ O)
    (hAX : lowerTrace R s ⊆ (derivedNeighborhoodCell R s).space) :
    (derivedNeighborhoodCell R s).space ⊆ F.domain ∧
    ∃ G : FormalRepresentative (E := E) (P × unitInterval) E Q
        ((derivedNeighborhoodCell R s).space),
      G.domain = F.domain ∧
      UniformlyAgree (G.reparam (atZero (P := P))) F ∧
      UniformlyAgree (restrictRepresentative hAX G)
        ((restrictRepresentative hAX F).reparam (forgetTime (P := P))) := by
  have hCU : (derivedNeighborhoodCell R s).space ⊆ F.domain := F.contains
  have hKC : K ⊆ (derivedNeighborhoodCell R s).space := fun x hx => interior_subset (hKsub hx)
  refine ⟨hCU, Gdef (M := E) (C := (derivedNeighborhoodCell R s).space) (X := (derivedNeighborhoodCell R s).space) (F := F) hCU hKC hcont hC hfix, rfl, ?_, ?_⟩
  · -- time zero
    exact UniformlyAgree.symm (Gdef_reparam_zero_agree (F := F) (M := E) (C := (derivedNeighborhoodCell R s).space) (X := (derivedNeighborhoodCell R s).space) hCU hKC hcont h0 hC hfix)
  · -- relative
    exact Gdef_relative_agree (F := F) (M := E) (C := (derivedNeighborhoodCell R s).space)
      (X := (derivedNeighborhoodCell R s).space) (A := lowerTrace R s)
      hCU hKC hcont hC hfix hAX htrace hfixO

end DS027
