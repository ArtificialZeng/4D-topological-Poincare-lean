import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S2P2_01_SubtowerAndSplice4D

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Regular surface hits avoid each framed outlet circle. -/
theorem cdxS2P2_goodHits_disjoint_outlet
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    {m : StageType} (st : TowerStage m) {Φ : complexTwoSpace → M}
    (hΦ : InjOn Φ st.support)
    (hGood : P1BStep2GoodSurfaceHits orient C st.surface Φ) (o : st.Outlet) :
    Disjoint (range C.disc.core) (Φ '' (st.outletCircle o).support) := by
  rw [disjoint_left]
  rintro _ ⟨u, rfl⟩ ⟨y, hyO, hyEq⟩
  have hyS : y ∈ st.surface.image :=
    s2p2_surf_int_sub_image st.surface (st.surface.outgoingBoundary_subset_interior o.1 hyO)
  obtain ⟨_, _, x, hx_reg, hx_eq, _⟩ := hGood.2 u ⟨y, hyS, hyEq⟩
  rw [(st.outletCircle o).image_eq_range_circle] at hyO
  obtain ⟨v, hv⟩ := hyO
  have hxy := hΦ (st.body (mem_image_of_mem _ hx_reg.1.1)) (st.body hyS) (hx_eq.trans hyEq.symm)
  have hv_eq : st.surface.parametrization
      (st.surface.sites.generatingCircle o.1.1.1 o.1.2 v) = y := by
    rw [← hv, TowerStage.outletCircle, st.surface.circle_outgoingBoundary o.1]; rfl
  have hv_axis := st.surface.sites.generatingCircle_axisCircles o.1.1.2 o.1.2 v
  have hux := st.surface.embeddingOn_parametrization.injOn hx_reg.1.1
    (st.surface.sites.axisCircles_subset_interior hv_axis).1 (hxy.trans hv_eq.symm)
  exact hx_reg.2 (hux ▸ hv_axis)

/-- Extend the good-hits certificate from one child through an uncapped parent
when all core intersections outside that child's interior are excluded. -/
theorem cdxS2P2_goodHits_attach_uncapped
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    {st : TowerStage .uncapped} {h : st.Outlet → Tower}
    (ha : (Tower.attach st h).Admissible) (o : st.Outlet)
    {Φ : complexTwoSpace → M} {A : Set complexTwoSpace}
    (hA : A ⊆ (h o).interiorSupport)
    (hRest : Disjoint (range C.disc.core) (Φ '' ((Tower.attach st h).support \ A)))
    (hChild : P1BStep2GoodTowerHits orient C (h o) Φ) :
    P1BStep2GoodTowerHits orient C (Tower.attach st h) Φ := by
  refine ⟨s2p2_goodSurfaceHits_of_disjoint orient C st.surface Φ ?_, ?_, ?_⟩
  · have hsub : st.surface.image ⊆ (Tower.attach st h).support \ A := by
      intro x hx
      exact ⟨Tower.stage h (st.body hx), fun hxA => disjoint_left.mp (ha.interior_disjoint o) (hA hxA) (st.body hx)⟩
    exact hRest.mono_right (image_mono hsub)
  · intro hcon; cases hcon
  · intro i
    by_cases heq : i = o
    · subst i; exact hChild
    · have hsub : (h i).support ⊆ (Tower.attach st h).support \ A := by
        intro x hx
        exact ⟨Tower.child_subset h i hx, fun hxA => disjoint_left.mp (ha.sibling_interior_disjoint (Ne.symm heq)) (hA hxA) hx⟩
      exact s2p2_goodTowerHits_of_disjoint orient C (h i) Φ (hRest.mono_right (image_mono hsub))

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxS2P2_goodHits_disjoint_outlet
#print axioms Poincare4DModern.Core.cdxS2P2_goodHits_attach_uncapped
