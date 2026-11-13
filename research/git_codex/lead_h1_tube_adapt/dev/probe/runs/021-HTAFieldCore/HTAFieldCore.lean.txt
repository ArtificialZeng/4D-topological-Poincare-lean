import HTAShrink

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {X : Set (W U)} {N : NeatFrontier U X} {S : HandleSiteR2 X N .attach}
  {G : Set (W U)} (T : HAUnadaptedTube S G)

/-- Smoothness along the whole central coordinate plane, near the unit disk. -/
theorem hta_coreHeight_smooth : ContDiffOn ℝ ∞
    (fun x : Disk S.k => N.ρ (T.tube (x, 0))) (ball 0 40) := by
  have hp : ContMDiff 𝓘(ℝ, Disk S.k) 𝓘(ℝ, MS S.k) ∞
      (fun x : Disk S.k => (x, (0 : Disk (5 - S.k)))) :=
    contMDiff_iff_contDiff.mpr (contDiff_id.prodMk contDiff_const)
  apply contMDiffOn_iff_contDiffOn.mp
  apply (N.smooth.comp_contMDiffOn T.smooth).comp hp.contMDiffOn
  intro x hx
  have hxnorm : ‖x‖ < 40 := by simpa [mem_ball, dist_zero_right] using hx
  have hd : (x, (0 : Disk (5 - S.k))) ∈ modelDomain S.placement S.k := by
    cases hp : S.placement with
    | interior => simp [hp, modelDomain]
    | half e => simp [hp, modelDomain, fc]
    | mixed e => exact False.elim (S.placement_ne_mixed e hp)
  exact ⟨hd, hxnorm.le, by simp⟩

/-- The tube and original core have the same derivative on the closed unit disk. -/
theorem hta_coreHeight_fderiv {x : Disk S.k} (hx : x ∈ closedBall 0 1) :
    fderiv ℝ (fun x : Disk S.k => N.ρ (T.tube (x, 0))) x =
      fderiv ℝ (N.ρ ∘ S.core) x := by
  have hsub : closedBall (0 : Disk S.k) 1 ⊆ coreDom S.placement S.k := by
    cases hp : S.placement with
    | interior => simp [hp, coreDom]
    | half e => simp [hp, coreDom]
    | mixed e => exact False.elim (S.placement_ne_mixed e hp)
  have heq : EqOn (fun x : Disk S.k => N.ρ (T.tube (x, 0))) (N.ρ ∘ S.core)
      (closedBall 0 1) := by
    intro y hy
    change N.ρ (T.tube (y, 0)) = N.ρ (S.core y)
    rw [T.core y (hsub hy)]
  have hball : x ∈ ball (0 : Disk S.k) 40 := by
    have hxn : ‖x‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hx
    simpa [mem_ball, dist_zero_right] using (show ‖x‖ < 40 by linarith)
  have ht := ((hta_coreHeight_smooth T) x hball).contDiffAt (isOpen_ball.mem_nhds hball)
  have hc : ContDiff ℝ ∞ (N.ρ ∘ S.core) :=
    contMDiff_iff_contDiff.mp (N.smooth.comp S.smooth)
  have hi : (interior (closedBall (0 : Disk S.k) 1)).Nonempty := by
    refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    exact Filter.mem_of_superset (ball_mem_nhds _ zero_lt_one) ball_subset_closedBall
  have hu := (uniqueDiffOn_convex (convex_closedBall (0 : Disk S.k) 1) hi) x hx
  rw [← (ht.differentiableAt (by simp)).fderivWithin hu,
    ← (hc.differentiable (by simp) x).fderivWithin hu]
  exact fderivWithin_congr' heq hx

/-- Positivity required to normalise the radial coordinate field on the attaching sphere. -/
theorem hta_core_radial_pos {x : Disk S.k} (hx : x ∈ attachArc S.placement S.k) :
    0 < fderiv ℝ (fun x : Disk S.k => N.ρ (T.tube (x, 0))) x x := by
  have hxs : x ∈ sphere (0 : Disk S.k) 1 := by
    cases hp : S.placement with
    | interior => simpa only [hp, attachArc] using hx
    | half e => simpa only [hp, attachArc] using hx
    | mixed e => exact False.elim (S.placement_ne_mixed e hp)
  rw [hta_coreHeight_fderiv T (sphere_subset_closedBall hxs)]
  exact S.transverse x hx

end Poincare4D.H1.Handle
