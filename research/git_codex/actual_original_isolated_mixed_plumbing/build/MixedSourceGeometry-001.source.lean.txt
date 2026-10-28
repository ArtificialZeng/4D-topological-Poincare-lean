import NativeComplementaryDifferenceCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalIsolatedMixedPlumbing
open Set Function Filter Metric Topology
variable {X : Type*}

/-- BOTH different mixed-triple exclusions supply unique BOTH original source
preimages at the actual common image, rather than uniqueness in a model cover. -/
theorem mixed_source_unique (f g : ℂ → X) (S K : Set ℂ)
    (hleft : ∀ x∈S, ∀ x'∈S, ∀ y∈K, x≠x' → f x=f x' → f x=g y → False)
    (hright : ∀ x∈S, ∀ y∈K, ∀ y'∈K, y≠y' → g y=g y' → f x=g y → False)
    (x y : ℂ) (hx : x∈S) (hy : y∈K) (heq : f x=g y) :
    (∀ z∈S, f z=f x → z=x) ∧ (∀ z∈K, g z=f x → z=y) := by
  constructor
  · intro z hz hzEq
    by_contra hne
    exact hleft z hz x hx y hy hne hzEq (hzEq.trans heq)
  · intro z hz hzEq
    by_contra hne
    exact hright x hx z hz y hy hne (hzEq.trans heq) hzEq.symm

/-- Actual mixed source-pair labels inject into PHYSICAL intersection images;
no arbitrary enumeration or duplicate surrogate ledger is used. -/
theorem mixed_source_pair_image_injective (f g : ℂ → X) (S K : Set ℂ)
    (hleft : ∀ x∈S, ∀ x'∈S, ∀ y∈K, x≠x' → f x=f x' → f x=g y → False)
    (hright : ∀ x∈S, ∀ y∈K, ∀ y'∈K, y≠y' → g y=g y' → f x=g y → False) :
    Injective (fun p : {p : ℂ × ℂ // p.1∈S ∧ p.2∈K ∧ f p.1=g p.2} => f p.val.1) := by
  intro p p' heq
  obtain ⟨hL,hR⟩ := mixed_source_unique f g S K hleft hright
    p.val.1 p.val.2 p.property.1 p.property.2.1 p.property.2.2
  have hx : p'.val.1=p.val.1 := hL _ p'.property.1 heq.symm
  have hy : p'.val.2=p.val.2 :=
    hR _ p'.property.2.1 (p'.property.2.2.symm.trans heq.symm)
  exact Subtype.ext (Prod.ext hx.symm hy.symm)

/-- The ACTUAL preserved cap collar and opposing-boundary disjointness put
both actual mixed source points strictly inside their original physical disks. -/
theorem mixed_source_interiors (f g : ℂ → X) (R a : ℝ) (ha : 0<a)
    (hcollar : ∀ z:ℂ, |‖z‖-1|<a/2 → ∀ y∈closedBall (0:ℂ) R, f z≠g y)
    (hboundary : Disjoint (f '' closedBall (0:ℂ) 1) (g '' sphere (0:ℂ) R))
    (x y : ℂ) (hx : x∈closedBall (0:ℂ) 1) (hy : y∈closedBall (0:ℂ) R)
    (heq : f x=g y) :
    x∈interior (closedBall (0:ℂ) 1) ∧ y∈interior (closedBall (0:ℂ) R) := by
  have hxi : ‖x‖<1 := by
    by_contra hn
    have hxeq : ‖x‖=1 := le_antisymm (mem_closedBall_zero_iff.mp hx) (le_of_not_gt hn)
    have habs : |‖x‖-1|<a/2 := by
      simpa only [hxeq,sub_self,abs_zero] using half_pos ha
    exact hcollar x habs y hy heq
  have hyi : ‖y‖<R := by
    by_contra hn
    have hyeq : ‖y‖=R := le_antisymm (mem_closedBall_zero_iff.mp hy) (le_of_not_gt hn)
    have hys : y∈sphere (0:ℂ) R := by simpa only [mem_sphere,dist_zero_right] using hyeq
    exact Set.disjoint_left.mp hboundary (mem_image_of_mem f hx) ⟨y,hys,heq.symm⟩
  have hxBall : x∈ball (0:ℂ) 1 := mem_ball_zero_iff.mpr hxi
  have hyBall : y∈ball (0:ℂ) R := mem_ball_zero_iff.mpr hyi
  exact ⟨mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hxBall) ball_subset_closedBall),
    mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hyBall) ball_subset_closedBall)⟩

end Poincare4D.ActualOriginalIsolatedMixedPlumbing
#print axioms Poincare4D.ActualOriginalIsolatedMixedPlumbing.mixed_source_unique
#print axioms Poincare4D.ActualOriginalIsolatedMixedPlumbing.mixed_source_pair_image_injective
#print axioms Poincare4D.ActualOriginalIsolatedMixedPlumbing.mixed_source_interiors
