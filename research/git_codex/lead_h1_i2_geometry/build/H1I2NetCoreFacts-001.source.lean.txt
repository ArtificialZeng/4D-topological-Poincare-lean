import H1I2Prelim
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem attachArc_subset_coreDom (p : Placement) (k : ℕ) :
    attachArc p k ⊆ coreDom p k := by
  cases p with
  | interior => exact sphere_subset_closedBall
  | half s => exact sphere_subset_closedBall
  | mixed s =>
    rintro x ⟨hx,hfc⟩
    exact ⟨sphere_subset_closedBall hx,hfc⟩

theorem realized_disk_compact {X : Set (W U)} {N : NeatFrontier U X}
    (S : HandleSiteR2 X N .attach) : IsCompact S.disk := by
  have hc := compact_coresR2 (fun _ : Fin 1 => S)
  have he : (⋃ _ : Fin 1, S.disk) = S.disk :=
    Subset.antisymm (iUnion_subset (fun _ => Subset.rfl)) (subset_iUnion (fun _ : Fin 1 => S.disk) 0)
  rwa [he] at hc

theorem realized_disk_pathConnected {X : Set (W U)} {N : NeatFrontier U X}
    (A : ArcRequest X) (S : HandleSiteR2 X N .attach) (h : Realizes A S) :
    IsPathConnected S.disk := by
  have hdom : IsPathConnected (coreDom S.placement S.k) := by
    cases hp : S.placement with
    | interior =>
      exact (convex_closedBall (0 : Disk S.k) 1).isPathConnected ⟨0,by simp⟩
    | half s =>
      exact (convex_closedBall (0 : Disk S.k) 1).isPathConnected ⟨0,by simp⟩
    | mixed s => exact False.elim (A.not_mixed s (h.2.1.symm.trans hp))
  exact hdom.image S.smooth.continuous

theorem realized_disk_inter {X : Set (W U)} {N : NeatFrontier U X}
    (A : ArcRequest X) (S : HandleSiteR2 X N .attach) (h : Realizes A S) :
    S.disk ∩ X = {A.source,A.target} := by
  ext w
  constructor
  · rintro ⟨⟨u,hu,rfl⟩,hw⟩
    by_cases ha : u ∈ attachArc S.placement S.k
    · rw [← h.2.2.2]; exact ⟨u,ha,rfl⟩
    · exact False.elim ((S.side ⟨u,⟨hu,ha⟩,rfl⟩) hw)
  · intro hw
    rw [← h.2.2.2] at hw
    obtain ⟨u,hu,rfl⟩ := hw
    exact ⟨⟨u,attachArc_subset_coreDom _ _ hu,rfl⟩,
      (neat_isClosed N).frontier_subset (S.attaching ⟨u,hu,rfl⟩)⟩

theorem realized_disk_in_stratum {X : Set (W U)} {N : NeatFrontier U X}
    (A : ArcRequest X) (S : HandleSiteR2 X N .attach) (h : Realizes A S) :
    S.disk ⊆ arcStratum U A.placement := by
  have hs := S.in_stratum
  cases hp : A.placement with
  | interior =>
    have he : S.placement = .interior := h.2.1.trans hp
    simpa only [CoreStratum, he, HandleSiteR2.disk, arcStratum, hp] using hs
  | half s =>
    have he : S.placement = .half s := h.2.1.trans hp
    simpa only [CoreStratum, he, HandleSiteR2.disk, arcStratum, hp] using hs
  | mixed s => exact False.elim (A.not_mixed s hp)

theorem arcStratum_uniform (p : Placement) (hp : ∀ s, p ≠ .mixed s) (s : Side) :
    arcStratum U p ⊆ sideSet U s ∨ Disjoint (arcStratum U p) (sideSet U s) := by
  cases p with
  | interior =>
    right
    apply Set.disjoint_left.mpr
    intro w hw hv
    cases s with
    | bottom => exact hw (Or.inl hv)
    | top => exact hw (Or.inr hv)
  | half t =>
    cases t <;> cases s
    · exact Or.inl Subset.rfl
    · exact Or.inr (CappedBoundary.disjoint_ends U)
    · exact Or.inr (CappedBoundary.disjoint_ends U).symm
    · exact Or.inl Subset.rfl
  | mixed t => exact False.elim (hp t rfl)
end Poincare4D.H1.Handle.H1I2
