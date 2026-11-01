import RepairedNativeTarget
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualRepairedCapNativeLedger
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ActualOriginalSameCapBoundaryFrame
open ActualImmersionNormalFrame
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualFiniteTripleExclusion
open ActualOriginalBoundarySelfCleaning
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
omit [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Whole physical image equality uses unchanged actual pair values, not counts. -/
theorem actual_self_images_eq (f f' : ℂ → X)
    (hpairs : selfPairs f' disk=selfPairs f disk)
    (hvalue : ∀ p∈selfPairs f' disk,f' p.1=f p.1) :
    doublePointImages f' disk=doublePointImages f disk := by
  ext q
  constructor
  · rintro ⟨x,⟨p,hp,rfl⟩,heq⟩
    exact ⟨p.1,⟨p,hpairs ▸ hp,rfl⟩,(hvalue p hp).symm.trans heq⟩
  · rintro ⟨x,⟨p,hp,rfl⟩,heq⟩
    have hp' : p∈selfPairs f' disk := hpairs.symm ▸ hp
    exact ⟨p.1,⟨p,hp',rfl⟩,(hvalue p hp').trans heq⟩

/-- Triple exclusion retains both distinct-source equality relations. -/
theorem actual_self_triples_eq (f f' : ℂ → X)
    (hrel : ∀ x∈disk,∀ y∈disk,x≠y → (f' x=f' y ↔ f x=f y)) :
    selfTriples f' disk=selfTriples f disk := by
  ext q
  constructor
  · rintro ⟨h1,h2,h3,hn12,hn13,hn23,he12,he13⟩
    exact ⟨h1,h2,h3,hn12,hn13,hn23,
      (hrel q.1 h1 q.2.1 h2 hn12).mp he12,(hrel q.1 h1 q.2.2 h3 hn13).mp he13⟩
  · rintro ⟨h1,h2,h3,hn12,hn13,hn23,he12,he13⟩
    exact ⟨h1,h2,h3,hn12,hn13,hn23,
      (hrel q.1 h1 q.2.1 h2 hn12).mpr he12,(hrel q.1 h1 q.2.2 h3 hn13).mpr he13⟩

/-- Real boundary cleanliness follows exact distinct-source pair relations. -/
theorem actual_boundary_clean_transfer (f f' : ℂ → X)
    (hrel : ∀ x∈disk,∀ y∈disk,x≠y → (f' x=f' y ↔ f x=f y))
    (hc : BoundarySelfClean f) : BoundarySelfClean f' := by
  intro x hx y hy heq
  by_cases hxy : x=y
  · exact hxy
  · have hxd : x∈disk := Metric.sphere_subset_closedBall hx
    exact hc x hx y hy ((hrel x hxd y hy hxy).mp heq)

/-- Finite actual source pairs give finite physical double images, empty allowed. -/
theorem actual_double_images_finite (f : ℂ → X) (hp : (selfPairs f disk).Finite) :
    (doublePointImages f disk).Finite :=
  (hp.image Prod.fst).image f
end Poincare4D.ActualRepairedCapNativeLedger
