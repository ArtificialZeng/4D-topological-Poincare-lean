import NormalImmersionComplement
import FiniteWhitneyCancellation

/-! The completed geometric-dual complement theorem consumes the actual finite
weak Whitney operation. A family of boundary-normal collars and cleared
continuous Whitney disks suffices; no geometric-dual sphere, global frame,
nullhomotopy of meridians, or fundamental-group conclusion is input.

This is not yet Freedman Lemma 3.1: the remaining geometric construction must
produce the cleared Whitney disk data from an algebraic dual by actual Casson
moves of the original immersion. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ComplementMeridians.WeakWhitneyComplement
open Set Metric Topology
open FiniteNormalChartSurjectivity
open DifferentialGeometry.Topology.VanKampen
variable {M : Type*} [TopologicalSpace M]

theorem complement_bijective_of_cleared_whitney_disks
    {ι : Type*} [Finite ι]
    [T2Space M] [ConnectedSpace M] [LocallyPathConnectedSpace M]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [ConnectedSpace N]
    (hdim : 1 < Module.rank ℝ E) (f : C(N,M)) {D : Set N} (hD : D.Finite)
    (hclosed : IsClosed (range f))
    (hchart : ∀ x ∉ D, ∃ (r : ℝ) (c : OpenPartialHomeomorph (ℂ × ℂ) M),
      0 < r ∧ ball (0 : ℂ × ℂ) r ⊆ c.source ∧
      (∀ p ∈ ball (0 : ℂ × ℂ) r, c p ∈ range f ↔ p.2 = 0) ∧
      f x ∈ c '' ball (0 : ℂ × ℂ) r)
    (hatlas : ∀ x ∈ range f, ∃ (c : OpenPartialHomeomorph (ℂ × ℂ) M) (crossing : Bool),
      (0 : ℂ × ℂ) ∈ c.source ∧ c 0 = x ∧
      ∀ p ∈ c.source, c p ∈ range f ↔ p ∈ NormalChartBasis.sheets crossing)
    (q : N) (hq : q ∉ D) {r : ℝ} (hr : 0 < r)
    (c : OpenPartialHomeomorph (ℂ × ℂ) M)
    (hsource : ball (0 : ℂ × ℂ) r ⊆ c.source)
    (hsheets : ∀ p ∈ ball (0 : ℂ × ℂ) r, c p ∈ range f ↔ p.2 = 0)
    (hbase : f q = c 0) (a : CoreReembedding.NormalCrossingMeridians.Radius r)
    (dual : C(CoreReembedding.GeometricDualMeridian.Sphere,M))
    (σ : C(CoreReembedding.GeometricDualMeridian.Disk a.val,
      CoreReembedding.GeometricDualMeridian.Sphere))
    (hσ : Function.Injective σ)
    (d : ι → CoreReembedding.FiniteWhitneyCancellation.BoundaryData (range f) dual)
    (hdisjoint : Pairwise (fun i k => Disjoint (range (d i).patch) (range (d k).patch)))
    (hlast : ∀ z, ((∀ i, z ∉ range (d i).patch) ∧ dual z ∈ range f) ↔
      z = σ (CoreReembedding.GeometricDualMeridian.diskCenter a.property.1))
    (hprotected : ∀ w, ∀ i, σ w ∉ range (d i).patch)
    (hpatch : ∀ w, dual (σ w) = c (0,(w : ℂ)))
    (x : ↥((range f)ᶜ : Set M)) :
    Function.Bijective (FundamentalGroup.map (subsetToAmbient (range f)ᶜ) x) := by
  obtain ⟨newDual,_,hnew,hfix⟩ :=
    CoreReembedding.FiniteWhitneyCancellation.exists_single_intersection (range f) dual d
      hdisjoint (σ (CoreReembedding.GeometricDualMeridian.diskCenter a.property.1))
      hlast (range σ) (by
        rintro _ ⟨w,rfl⟩ i
        exact hprotected w i)
  apply NormalImmersionComplement.complement_bijective_of_geometric_dual hdim f hD hclosed
    hchart hatlas q hq hr c hsource hsheets hbase a newDual σ hσ hnew _ x
  intro w
  exact (hfix (σ w) ⟨w,rfl⟩).trans (hpatch w)

end Poincare4D.ComplementMeridians.WeakWhitneyComplement
