import DerivedHandlePair
import Poincare4D.BasicTopology
noncomputable section
set_option autoImplicit false
open Set Metric Topology Poincare4D
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace DS056OriginalTopcellHoleSpec

def OriginalHoleFamilyGoal : Prop :=
  ∀ {M : Type*} [TopologicalSpace M] [T2Space M]
    (R : Geometry.SimplicialComplex ℝ Euclidean4) [Finite R.faces]
    (T : Set (Finset Euclidean4)) (_hTR : T ⊆ R.faces)
    (_hcard : ∀ s ∈ T, s.card = 5)
    (χ : OpenPartialHomeomorph Euclidean4 M)
    (_hχ : ∀ s : T, (derivedNeighborhoodCell R s.val).space ⊆ χ.source)
    (c : T → OpenPartialHomeomorph Euclidean4 Euclidean4)
    (_hsrc : ∀ s, (c s).source = univ)
    (_hcell : ∀ s, c s '' closedBall (0 : Euclidean4) 1 =
      (derivedNeighborhoodCell R s.val).space)
    (ρ : T → ℝ) (_hρ : ∀ s, 0 < ρ s) (_hρhalf : ∀ s, ρ s < 1/2),
    ∃ d : T → OpenPartialHomeomorph Euclidean4 M,
      (∀ s x, d s x = χ (c s ((ρ s) • x))) ∧
      (∀ s, closedBall (0 : Euclidean4) 2 ⊆ (d s).source) ∧
      (∀ s, d s '' closedBall (0 : Euclidean4) 1 =
        χ '' (c s '' closedBall (0 : Euclidean4) (ρ s))) ∧
      (∀ s, d s '' closedBall (0 : Euclidean4) 2 =
        χ '' (c s '' closedBall (0 : Euclidean4) (2*ρ s))) ∧
      (∀ s, d s '' closedBall (0 : Euclidean4) 2 ⊆
        χ '' (derivedNeighborhoodCell R s.val).space) ∧
      (∀ s, IsCompact (d s '' closedBall (0 : Euclidean4) 2)) ∧
      Pairwise (fun s t => Disjoint
        (d s '' closedBall (0 : Euclidean4) 2)
        (d t '' closedBall (0 : Euclidean4) 2)) ∧
      LocallyFinite (fun s => d s '' closedBall (0 : Euclidean4) 2) ∧
      (⋃ s, d s '' closedBall (0 : Euclidean4) 1) =
        χ '' (⋃ s : T, c s '' closedBall (0 : Euclidean4) (ρ s))

#check OriginalHoleFamilyGoal
#check disjoint_derivedNeighborhoodCell_space
#check subset_or_subset_of_nonempty_derivedNeighborhoodCell_inter
#check OpenPartialHomeomorph.trans_source
#check OpenPartialHomeomorph.coe_trans
#check OpenPartialHomeomorph.injOn
#check Homeomorph.smul
#check Homeomorph.smulOfNeZero
#check locallyFinite_of_finite
end DS056OriginalTopcellHoleSpec
