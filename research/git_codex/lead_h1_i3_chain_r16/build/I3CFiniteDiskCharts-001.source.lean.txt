import I3CInteriorSiteChart
import I3CActualDiskPreparation

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open DifferentialGeometry.Topology.Manifold
open I3DiskSource I3Collar
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- The compact source has finitely many actual controlled chart reads. The
open balls cover it, and each closed ball stays in its designated chart. -/
theorem finite_native_disk_charts {Z : Type} [MetricSpace Z] {K : Set Z}
    (hK : IsCompact K) (f : Z → W U) (hf : ContinuousOn f K)
    (hI : MapsTo f K (interiorStratum U)) :
    ∃ (n : ℕ) (a : Fin n → K) (r : Fin n → ℝ)
      (d : Fin n → PartialDiffeomorph nativeModel 𝓘(ℝ,Euclidean4 × Disk 1)
        (W U) (Euclidean4 × Disk 1) ∞),
      (∀ i, 0 < r i) ∧ (∀ x : K, ∃ i, x ∈ ball (a i) (r i)) ∧
      ∀ i, MapsTo (fun x : K => f x.val) (closedBall (a i) (r i)) (d i).source := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let g (x : K) := f x.val
  have hg : Continuous g := continuousOn_iff_continuous_restrict.mp hf
  have hLocal (x : K) :
      ∃ (d : PartialDiffeomorph nativeModel 𝓘(ℝ,Euclidean4 × Disk 1)
          (W U) (Euclidean4 × Disk 1) ∞) (r : ℝ), 0 < r ∧
        MapsTo g (closedBall x r) d.source := by
    have hx := hI x.property
    rw [I3Middle.physical_interior_native] at hx
    obtain ⟨d,hd,_,_,_⟩ := DifferentialGeometry.Topology.Manifold.exists_interior_coordinates hx
    obtain ⟨ε,hε,hεd⟩ := Metric.isOpen_iff.mp (d.open_source.preimage hg) x hd
    exact ⟨d,ε/2,half_pos hε,fun y hy => hεd (closedBall_subset_ball (half_lt_self hε) hy)⟩
  choose d r hr hrD using hLocal
  obtain ⟨J,hJ⟩ := (isCompact_univ : IsCompact (univ : Set K)).elim_finite_subcover
    (fun x => ball x (r x)) (fun _ => isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (hr x)⟩)
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J,fun i => (e i).val,fun i => r (e i).val,fun i => d (e i).val,
    fun i => hr _,?_,fun i => hrD _⟩
  intro x
  have h := hJ (mem_univ x)
  simp only [mem_iUnion] at h
  obtain ⟨y,hy,hx⟩ := h
  exact ⟨e.symm ⟨y,hy⟩,by simpa using hx⟩

end Poincare4D.H1.Handle.I3C
