import I4XStatements
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeFunctoriality
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeVanishing
import DifferentialGeometry.Topology.Homology.Relative.PairVanishing

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {Z : Type} [TopologicalSpace Z]

def enlargeMap (k : ℕ) {A B : Set Z} (h : A ⊆ B) :
    integralRelativeHomology k A →ₗ[ℤ] integralRelativeHomology k B :=
  integralRelativeHomologyMap k (ContinuousMap.id Z) (show MapsTo (ContinuousMap.id Z) A B from h)

/-- The portion of the triple sequence used in I4, derived from the pair LES. -/
theorem enlargeMap_two_surjective {A B : Set Z} (hAB : A ⊆ B)
    (hzero : Subsingleton (integralRelativeHomology 1 (Subtype.val ⁻¹' A : Set B))) :
    Surjective (enlargeMap 2 hAB) := by
  let e := DifferentialGeometry.Topology.homeomorphPreimageVal hAB
  let incl : C(A, B) := singularPairRestriction (ContinuousMap.id Z)
    (show MapsTo (ContinuousMap.id Z) A B from hAB)
  have he : incl.comp e.toHomotopyEquiv.toFun =
      singularSubspaceInclusion (Subtype.val ⁻¹' A : Set B) := by
    ext x
    rfl
  have hsurj : Surjective (integralSingularHomologyMap 1 incl) := by
    intro b
    have hz : integralAbsoluteToRelative 1 (Subtype.val ⁻¹' A : Set B) b = 0 :=
      hzero.allEq _ _
    obtain ⟨a, ha⟩ := (integralRelative_exact_absolute 1 (Subtype.val ⁻¹' A : Set B) b).mp hz
    refine ⟨integralSingularHomologyMap 1 e.toHomotopyEquiv.toFun a, ?_⟩
    rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp, he]
    exact ha
  intro y
  let g := enlargeMap 2 hAB
  obtain ⟨a, ha⟩ := hsurj (integralRelativeConnecting 1 B y)
  have hcomm : (singularSubspaceInclusion B).comp incl = singularSubspaceInclusion A := by
    ext x
    rfl
  have haz : integralSingularHomologyMap 1 (singularSubspaceInclusion A) a = 0 := by
    rw [← hcomm, integralSingularHomologyMap_comp, LinearMap.comp_apply, ha]
    exact (integralRelative_exact_subspace 1 B _).mpr ⟨y, rfl⟩
  obtain ⟨x, hx⟩ := (integralRelative_exact_subspace 1 A a).mp haz
  have hd := DFunLike.congr_fun (integralRelativeConnecting_natural 1 (ContinuousMap.id Z)
    (show MapsTo (ContinuousMap.id Z) A B from hAB)) x
  change integralSingularHomologyMap 1 incl (integralRelativeConnecting 1 A x) =
    integralRelativeConnecting 1 B (g x) at hd
  have hdiff : integralRelativeConnecting 1 B (y - g x) = 0 := by
    rw [map_sub, ← hd, hx, ha, sub_self]
  obtain ⟨z, hz⟩ := (integralRelative_exact_relative 1 B (y - g x)).mp hdiff
  have hg := DFunLike.congr_fun (integralAbsoluteToRelative_natural 2 (ContinuousMap.id Z)
    (show MapsTo (ContinuousMap.id Z) A B from hAB)) z
  rw [integralSingularHomologyMap_id, LinearMap.comp_id] at hg
  change integralAbsoluteToRelative 2 B z = g (integralAbsoluteToRelative 2 A z) at hg
  refine ⟨x + integralAbsoluteToRelative 2 A z, ?_⟩
  change g (_ + _) = y
  rw [map_add, ← hg, hz]
  abel


variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

theorem coreBase_vanishes (R : OriginalRealization U) {m n b : ℕ} {X : Set (W U)}
    {N : NeatFrontier U X} (B : Batch R m n b X N) (hclosed : IsClosed X)
    (hH1 : CorePairH1Leaf R) (hspan : BatchGenerates B) :
    Subsingleton (integralRelativeHomology 2 (coreBase B)) := by
  let A := minusBoundary n X
  let D := coreBase B
  let hAD : A ⊆ D := subset_union_left
  let g := enlargeMap 2 hAD
  have hkill : Submodule.span ℤ (⋃ i, coreClasses n (B.sites i)) ≤ LinearMap.ker g := by
    apply Submodule.span_le.mpr
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    obtain ⟨f, hf, hval, v, rfl⟩ := hi
    let hfull : MapsTo f univ D := by
      intro x _
      apply Or.inr
      refine mem_iUnion.mpr ⟨i, ?_⟩
      exact ⟨x.val, x.property, (hval x).symm⟩
    have hcmp : g.comp (integralRelativeHomologyMap 2 f hf) =
        (integralRelativeHomologyMap 2 f hfull).comp
          (enlargeMap 2 (subset_univ (coreBoundary (B.sites i).placement (B.sites i).k))) := by
      unfold g enlargeMap
      rw [← integralRelativeHomologyMap_comp, ← integralRelativeHomologyMap_comp]
      rfl
    apply LinearMap.mem_ker.mpr
    change (g.comp (integralRelativeHomologyMap 2 f hf)) v = 0
    rw [hcmp, LinearMap.comp_apply]
    have hz := integralRelativeHomology_univ_subsingleton
      (X := coreDom (B.sites i).placement (B.sites i).k) 2
    rw [hz.allEq (enlargeMap 2 (subset_univ _) v) 0, map_zero]
  have htop : (⊤ : Submodule ℤ (integralRelativeHomology 2 A)) ≤ LinearMap.ker g :=
    hspan ▸ hkill
  have hsurj : Surjective g := enlargeMap_two_surjective hAD (hH1 B hclosed)
  refine ⟨fun y z => ?_⟩
  obtain ⟨y', rfl⟩ := hsurj y
  obtain ⟨z', rfl⟩ := hsurj z
  rw [LinearMap.mem_ker.mp (htop (Submodule.mem_top (x := y'))),
    LinearMap.mem_ker.mp (htop (Submodule.mem_top (x := z')))]

end Poincare4D.H1.Handle.I4X
