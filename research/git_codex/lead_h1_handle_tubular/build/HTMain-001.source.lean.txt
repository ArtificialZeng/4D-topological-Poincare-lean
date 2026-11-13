import HTLocal

/-! Finite assembly conditional on the explicit open single-site geometry. -/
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

/-- Actual field-by-field assembly; the only separation input concerns chosen
open supports, not the desired tube images. -/
def ht_assembleTubes {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}
    (C : CollarData X N S O) (V : Fin j → Set (W U))
    (hVG : ∀ i, V i ⊆ C.G) (hd : Pairwise (fun i i' => Disjoint (V i) (V i')))
    (T : ∀ i, HTLocalTube (S i) (V i)) : TubeData X N S O C where
  tube i := (T i).tube
  smooth i := (T i).smooth
  injOn i := (T i).injOn
  isOpen_image i := (T i).isOpen_image
  inv i := (T i).inv
  inv_smooth i := (T i).inv_smooth
  left_inv i := (T i).left_inv
  core i := (T i).core
  face i := (T i).face
  off_face i := (T i).off_face
  disjoint i i' hii' := (hd hii').mono (T i).in_V (T i').in_V
  in_G i := (T i).in_V.trans (hVG i)
  adapted i := (T i).adapted

/-- HA0b finite-batch theorem, CONDITIONAL on single-site adapted tubes in
arbitrarily small neighborhoods. The residual is geometric, not yet proved. -/
theorem handleTubularTarget_holds (hlocal : ht_singleSiteTubularTarget U) :
    handleTubularTarget U := by
  intro X N j S hd O C
  obtain ⟨V, hVo, hSV, hVG, hVd⟩ := ht_disjoint_core_neighborhoods S hd C
  have hT : ∀ i, Nonempty (HTLocalTube (S i) (V i)) := by
    intro i
    exact hlocal X N j S O C i (V i) (hVo i) (hSV i) (hVG i)
  exact ⟨ht_assembleTubes C V hVG hVd (fun i => Classical.choice (hT i))⟩

/-- The zero-site frozen conclusion is unconditional and does not use collars
beyond their presence as an argument in the exact target. -/
theorem ht_empty_batch {X : Set (W U)} {N : NeatFrontier U X}
    (S : Fin 0 → HandleSiteR2 X N .attach) (O : Set (W U))
    (C : CollarData X N S O) : Nonempty (TubeData X N S O C) := by
  exact ⟨ht_assembleTubes C (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)⟩

end Poincare4D.H1.Handle
