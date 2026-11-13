import HNFDomain
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem HNFattach_iff {p : Placement} {k : ℕ} {x : Disk k} (hx : x ∈ coreDom p k) :
    (x ∈ attachArc p k ↔ ‖x‖ = 1) := by
  cases p <;> simp_all [coreDom, attachArc]

theorem HNFcore_negative {X : Set (W U)} {N : NeatFrontier U X}
    (S : HandleSiteR2 X N .attach) {x : Disk S.k} (hx : x ∈ coreDom S.placement S.k)
    (hi : ‖x‖ < 1) : N.ρ (S.core x) < N.c := by
  have ha : x ∉ attachArc S.placement S.k := by
    intro h
    have hh := (HNFattach_iff hx).1 h
    linarith
  have hn : S.core x ∉ X := S.side ⟨x, ⟨hx,ha⟩, rfl⟩
  have hh : ¬ N.c ≤ N.ρ (S.core x) := by
    simpa only [N.eq, Set.mem_setOf_eq] using hn
  exact lt_of_not_ge hh

theorem HNFadapted_level {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}
    {C : CollarData X N S O} (T : TubeData X N S O C) (i : Fin j)
    (x : Disk (S i).k) (hx : x ∈ attachArc (S i).placement (S i).k)
    (z : Disk (5-(S i).k)) (hw : (x,z) ∈ modelRegion (S i).placement (S i).k) :
    N.ρ (T.tube i (x,z)) = N.c :=
  N.frontier_subset (T.adapted i x hx z hw)

/-- A precise derivative-transfer step; core-domain unique differentiability is explicit. -/
theorem HNFcore_radial {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}
    {C : CollarData X N S O} (T : TubeData X N S O C) (i : Fin j)
    (x : Disk (S i).k) (hx : x ∈ attachArc (S i).placement (S i).k)
    (hd : UniqueDiffWithinAt ℝ (coreDom (S i).placement (S i).k) x) :
    0 < fderivWithin ℝ (fun y => N.ρ (T.tube i (y,0)))
      (coreDom (S i).placement (S i).k) x x := by
  have hxc : x ∈ coreDom (S i).placement (S i).k := by
    cases hp : (S i).placement <;> simp_all [attachArc, coreDom]
  have heq : EqOn (fun y => N.ρ (T.tube i (y,0))) (N.ρ ∘ (S i).core)
      (coreDom (S i).placement (S i).k) := by
    intro y hy
    simp only [Function.comp_apply, T.core i y hy]
  rw [fderivWithin_congr heq (heq hxc)]
  rw [fderivWithin_eq_fderiv hd
    (((N.smooth.comp (S i).smooth).contDiff.differentiable (by simp)) x)]
  exact (S i).transverse x hx
end Poincare4D.H1.Handle
