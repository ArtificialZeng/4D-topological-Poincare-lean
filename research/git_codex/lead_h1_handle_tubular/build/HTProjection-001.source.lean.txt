import HTCollar

/-! An actual part of the adapted-boundary construction: the supplied frontier
flow gives a smooth, strata-preserving projection onto the frontier. This is
boundary data only; its rank does not make it an ambient tube. -/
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

def ht_frontierBand {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}
    (C : CollarData X N S O) : Set (W U) :=
  {w | w ∈ C.G ∧ |N.ρ w - N.c| < C.ε}

def ht_frontierProjection {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}
    (C : CollarData X N S O) (w : W U) : W U :=
  C.fflow (w, N.c - N.ρ w)

theorem ht_frontierShift_mem {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}
    (C : CollarData X N S O) {w : W U} (hw : w ∈ ht_frontierBand C) :
    N.c - N.ρ w ∈ Ioo (-C.ε) C.ε := by
  have h := abs_lt.mp hw.2
  constructor <;> linarith

theorem ht_frontierProjection_smooth {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}
    (C : CollarData X N S O) :
    ContMDiffOn nativeModel nativeModel ∞ (ht_frontierProjection C) (ht_frontierBand C) := by
  exact C.fflow_smooth.comp
    (contMDiff_id.prodMk (contMDiff_const.sub N.smooth)).contMDiffOn
    (fun w hw => ⟨hw, ht_frontierShift_mem C hw⟩)

theorem ht_frontierProjection_level {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}
    (C : CollarData X N S O) {w : W U} (hw : w ∈ ht_frontierBand C) :
    N.ρ (ht_frontierProjection C w) = N.c := by
  have h := C.fflow_level w hw.1 hw.2 (N.c - N.ρ w) (ht_frontierShift_mem C hw)
  dsimp [ht_frontierProjection]
  linarith

theorem ht_frontierProjection_mem_frontier {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}
    (C : CollarData X N S O) {w : W U} (hw : w ∈ ht_frontierBand C) :
    ht_frontierProjection C w ∈ frontier X := by
  rw [neatLevelTarget_holds U X N]
  exact ht_frontierProjection_level C hw

theorem ht_frontierProjection_fixed {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}
    (C : CollarData X N S O) {w : W U} (hw : w ∈ C.G) (hlevel : N.ρ w = N.c) :
    ht_frontierProjection C w = w := by
  simpa [ht_frontierProjection, hlevel] using C.fflow_zero w hw

theorem ht_frontierProjection_strata {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}
    (C : CollarData X N S O) {w : W U} (hw : w ∈ ht_frontierBand C) (s : Side) :
    (ht_frontierProjection C w ∈ sideSet U s ↔ w ∈ sideSet U s) :=
  C.fflow_strata w hw.1 hw.2 (N.c - N.ρ w) (ht_frontierShift_mem C hw) s

theorem ht_attachArc_subset_coreDom (p : Placement) (k : ℕ) :
    attachArc p k ⊆ coreDom p k := by
  cases p with
  | interior => exact sphere_subset_closedBall
  | half s => exact sphere_subset_closedBall
  | mixed s => exact inter_subset_inter_left _ sphere_subset_closedBall

theorem ht_frontierProjection_attaching_core {X : Set (W U)} {N : NeatFrontier U X}
    {j : ℕ} {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}
    (C : CollarData X N S O) (i : Fin j) {x : Disk (S i).k}
    (hx : x ∈ attachArc (S i).placement (S i).k) :
    ht_frontierProjection C ((S i).core x) = (S i).core x := by
  apply ht_frontierProjection_fixed C
  · exact C.cores i ⟨x, ht_attachArc_subset_coreDom _ _ hx, rfl⟩
  · exact N.frontier_subset ((S i).attaching ⟨x, hx, rfl⟩)

end Poincare4D.H1.Handle
