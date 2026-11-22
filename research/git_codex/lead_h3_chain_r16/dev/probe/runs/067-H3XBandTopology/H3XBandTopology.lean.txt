import H3XSlideBands
import Mathlib.Analysis.Normed.Module.Connected

/-! A necessary topological condition for a geometric band. This isolates the
component obstruction from the algebraic re-export and the H3a provenance. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H3X

open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H3 Matrix
open DifferentialGeometry.Topology (Disk)

theorem unitSphere_pathConnected {n : ℕ} (hn : 1 < n) :
    IsPathConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  apply isPathConnected_sphere _ _ (by norm_num)
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast hn

private theorem disk_pathConnected : PathConnectedSpace (Disk 2) := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).isPathConnected
    ⟨0, Metric.mem_closedBall_self (by norm_num)⟩

private def circleInsideDisk (x : SlideCircle) : SlideDisk := ⟨x.val, x.property.le⟩

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {i : ℕ} {M : DMatrix (B := B) i}

def PassPresentation.beltInMiddle (S : PassPresentation (B := B) i M)
    (k : DIndex (B := B) i) : C(Sphere2, S.passed.middle) :=
  S.passed.descending (Fin.cast S.three_eq.symm k)

/-- The two belts joined by a slide must lie in the same path component of
the actual bare middle. The return from the parallel copy uses the tube. -/
theorem band_joins_belts {S : PassPresentation (B := B) i M}
    {e : TransvectionStruct (DIndex (B := B) i) ℤ}
    {S' : PassPresentation (B := B) i (M * e.toMatrix)}
    (g : SlideBandGeometry S e S') :
    ∀ x y, Joined (S.beltInMiddle e.j x) (S.beltInMiddle e.i y) := by
  intro x y
  obtain ⟨θ, ht⟩ := (unitSphere_pathConnected (n := 2) (by decide)).nonempty
  let θ₀ : SlideCircle := ⟨θ, ht⟩
  let x₀ := g.movingDisk (circleInsideDisk θ₀)
  let y₀ := g.copyDisk (circleInsideDisk θ₀)
  have h₀ : g.annulus (θ₀,0) = S.beltInMiddle e.j x₀ :=
    Subtype.ext (g.first_boundary θ₀)
  have h₁ : g.annulus (θ₀,1) = g.parallel y₀ := g.second_boundary θ₀
  letI : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected
      ⟨0, by constructor <;> norm_num⟩)
  have hAnn : Joined (g.annulus (θ₀,0)) (g.annulus (θ₀,1)) :=
    (PathConnectedSpace.joined (0 : unitInterval) 1).map
      (g.annulus.continuous.comp (continuous_const.prodMk continuous_id))
  rw [h₀, h₁] at hAnn
  obtain ⟨z, hz, _⟩ := g.in_marked_tube
  let k : Fin S.passed.three := Fin.cast S.three_eq.symm e.i
  letI := disk_pathConnected
  let d₀ := CompactTriadInterface.zeroDisk 2
  have hT : Joined (S.passed.descending_tube k (y₀,z)) (S.passed.descending_tube k (y₀,d₀)) :=
    (PathConnectedSpace.joined z d₀).map
      ((S.passed.descending_tube k).continuous.comp (continuous_const.prodMk continuous_id))
  have hd₀ : d₀.val = 0 := rfl
  rw [← hz y₀, S.passed.descending_core k y₀ d₀ hd₀] at hT
  letI : PathConnectedSpace Sphere2 :=
    isPathConnected_iff_pathConnectedSpace.mp (unitSphere_pathConnected (n := 3) (by decide))
  exact ((PathConnectedSpace.joined x x₀).map (S.beltInMiddle e.j).continuous).trans
    (hAnn.trans (hT.trans ((PathConnectedSpace.joined y₀ y).map (S.beltInMiddle e.i).continuous)))

theorem no_band_slide_across_components {S : PassPresentation (B := B) i M}
    {e : TransvectionStruct (DIndex (B := B) i) ℤ} (x y : Sphere2)
    (h : ¬ Joined (S.beltInMiddle e.j x) (S.beltInMiddle e.i y)) :
    ¬ BandSlideLeaf S e := by
  rintro ⟨_, ⟨g⟩, _⟩
  exact h (band_joins_belts g x y)

#print axioms unitSphere_pathConnected
#print axioms band_joins_belts
#print axioms no_band_slide_across_components
end Poincare4D.H3X
