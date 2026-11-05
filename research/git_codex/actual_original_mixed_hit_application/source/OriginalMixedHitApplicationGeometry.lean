import OriginalMixedHitApplicationTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalMixedHitApplication
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ActualIncomingImmersedCap ActualMarkedComparisonPhysicalRoom
open ActualOriginalSameCapBoundaryFrame
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalFiniteMixedPlumbing

theorem mem_protectedSource_iff (a : ℝ) (z : ℂ) :
    z ∈ protectedSource a ↔ ‖z‖ ≤ 2 ∧ 1-a ≤ ‖z‖ := by
  simp only [protectedSource, Set.mem_sdiff, mem_closedBall_zero_iff,
    mem_ball_zero_iff, not_lt]

theorem protectedSource_compact (a : ℝ) : IsCompact (protectedSource a) := by
  apply (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset
  · exact isClosed_closedBall.inter isOpen_ball.isClosed_compl
  · exact fun _ hz => hz.1

theorem protectedSource_nonempty (a : ℝ) (ha : 0<a) : (protectedSource a).Nonempty := by
  refine ⟨1,(mem_protectedSource_iff a 1).mpr ?_⟩
  simp only [norm_one]
  constructor <;> linarith

theorem original_annulus_in_protectedSource (a : ℝ) (ha : 0<a) (ha1 : a<1) :
    {z : ℂ | |‖z‖-1|<a/2} ⊆ protectedSource a := by
  intro z hz
  change |‖z‖-1|<a/2 at hz
  rcases abs_lt.mp hz with ⟨hl,hu⟩
  apply (mem_protectedSource_iff a z).mpr
  constructor <;> linarith

theorem compactSourceCollar_in_protectedSource (a : ℝ) (ha : 0<a) (ha1 : a<1) :
    compactSourceCollar (a/4) ⊆ protectedSource a := by
  intro z hz
  change |‖z‖-1|≤a/4 at hz
  rcases abs_le.mp hz with ⟨hl,hu⟩
  apply (mem_protectedSource_iff a z).mpr
  constructor <;> linarith

theorem marked_annulus_in_protectedSource (a : ℝ) (ha : 0<a) (ha1 : a<1)
    (δ : ℝ) (_hδ : 0<δ) (hδa : δ<a/2) :
    markedBoundaryAnnulus δ ⊆ protectedSource a := by
  intro z hz
  obtain ⟨y,hy,hzy⟩ := Metric.mem_thickening_iff.mp hz
  have hny : ‖y‖=1 := by simpa only [mem_sphere,dist_zero_right] using hy
  have habs : |‖z‖-1|<a/2 := by
    have hh : |‖z‖-‖y‖| ≤ dist z y := by
      simpa only [dist_eq_norm] using abs_norm_sub_norm_le z y
    rw [hny] at hh
    exact (hh.trans_lt hzy).trans hδa
  exact original_annulus_in_protectedSource a ha ha1 habs

theorem originalProtectedSourceFactsTarget_holds : originalProtectedSourceFactsTarget := by
  intro a ha ha1
  exact ⟨protectedSource_compact a,protectedSource_nonempty a ha,
    original_annulus_in_protectedSource a ha ha1,
    compactSourceCollar_in_protectedSource a ha ha1,
    marked_annulus_in_protectedSource a ha ha1⟩

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

-- True closed-band avoidance supplies actual K clearance.
omit [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X] in
theorem protectedSource_clear_of_band {cap g : ℂ → X} {C K : Set ℂ} (a : ℝ)
    (hCK : C ⊆ K)
    (hband : ∀ z : ℂ, 1-a ≤ ‖z‖ → ‖z‖ ≤ 1 → ∀ y ∈ K, cap z ≠ g y) :
    Disjoint (protectedSource a) {z | z∈disk ∧ cap z∈g '' C} := by
  apply disjoint_left.mpr
  rintro z hz ⟨hzDisk,y,hy,heq⟩
  exact hband z ((mem_protectedSource_iff a z).mp hz).2
    (mem_closedBall_zero_iff.mp hzDisk) y (hCK hy) heq.symm

-- The retained closed band gives the actual left source interior.
omit [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X] in
theorem mixed_left_interior_of_band {cap g : ℂ → X} {C K : Set ℂ} (a : ℝ)
    (ha : 0<a) (hCK : C ⊆ K)
    (hband : ∀ z : ℂ, 1-a ≤ ‖z‖ → ‖z‖ ≤ 1 → ∀ y ∈ K, cap z ≠ g y)
    (p : MixedPairs cap g disk C) : p.val.1∈interior disk := by
  have hlt : ‖p.val.1‖<1-a := by
    by_contra hn
    exact hband p.val.1 (le_of_not_gt hn)
      (mem_closedBall_zero_iff.mp p.property.1) p.val.2 (hCK p.property.2.1) p.property.2.2
  have hb : p.val.1∈ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
  exact mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (isOpen_ball.mem_nhds hb) ball_subset_closedBall)

-- Actual old Q closed source feet, evaluated at their centers.
omit [T2Space X] [IsManifold JFour ∞ X] in
theorem mixed_right_interior_of_closed_feet {cap g : ℂ → X} {C : Set ℂ}
    (Q : FiniteMixedPlumbingFamily cap g disk C)
    (hfeet : ∀ p : MixedPairs cap g disk C,
      closedBall p.val.2 (Q.localData p).plumbing.radius ⊆ interior C)
    (p : MixedPairs cap g disk C) : p.val.2∈interior C := by
  exact hfeet p (mem_closedBall_self (Q.localData p).plumbing.radius_pos.le)

end Poincare4D.ActualOriginalMixedHitApplication
#print axioms Poincare4D.ActualOriginalMixedHitApplication.originalProtectedSourceFactsTarget_holds
#print axioms Poincare4D.ActualOriginalMixedHitApplication.protectedSource_clear_of_band
#print axioms Poincare4D.ActualOriginalMixedHitApplication.mixed_left_interior_of_band
#print axioms Poincare4D.ActualOriginalMixedHitApplication.mixed_right_interior_of_closed_feet
