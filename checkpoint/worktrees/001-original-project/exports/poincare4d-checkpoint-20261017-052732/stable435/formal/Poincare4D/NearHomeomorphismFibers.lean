import Poincare4D.FiniteShrinking
import Poincare4D.AlternatingShrinking
import DifferentialGeometry.Topology.Manifold.EuclideanCellCover
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Actual cellular fibers of a near-homeomorphism

A sufficiently close actual homeomorphism pulls a small target cell back to a
cell containing the entire original fiber and lying in any prescribed open
neighborhood. This constructs cellular neighborhoods; it does not assume that
the domain of an arbitrary homotopy equivalence is already a sphere.
-/

noncomputable section

namespace Poincare4D

open Set Metric Topology
open DifferentialGeometry.Topology

/-- Every point of a Hausdorff Euclidean manifold has an actual closed-cell
neighborhood inside any prescribed open set. -/
theorem exists_embeddedClosedCell_in_manifold_open
    {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
    (p : Y) {V : Set Y} (hV : IsOpen V) (hpV : p ∈ V) :
    ∃ c : EmbeddedClosedCell n Y, p ∈ c.interiorSet ∧ c.carrier ⊆ V := by
  obtain ⟨φ, hφ, hφ0⟩ := exists_openEmbedding_euclidean_at (n := n) p
  have h0V : (0 : EuclideanSpace ℝ (Fin n)) ∈ φ ⁻¹' V := by
    simpa only [mem_preimage, hφ0] using hpV
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hV.preimage hφ.continuous) 0 h0V
  let u := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin n)) r
  have hus : u.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hut : u.target = ball 0 r := OpenPartialHomeomorph.univBall_target _ hr
  let ψ := φ ∘ u
  have hψ : IsOpenEmbedding ψ := hφ.comp (u.isOpenEmbedding hus)
  have hpψ : p ∈ range ψ := by
    refine ⟨0, ?_⟩
    change φ (OpenPartialHomeomorph.univBall 0 r 0) = p
    rw [OpenPartialHomeomorph.univBall_apply_zero, hφ0]
  obtain ⟨c, hpc, hcψ⟩ := exists_embeddedClosedCell_in_openEmbedding hψ
    (isCompact_singleton (x := p)) (singleton_subset_iff.mpr hpψ)
  refine ⟨c, hpc (mem_singleton p), ?_⟩
  rintro y hy
  obtain ⟨x, rfl⟩ := hcψ hy
  exact hball (hut ▸ u.map_source (hus ▸ mem_univ x))

/-- A near-homeomorphism onto a Euclidean manifold has actual cellular fibers.
The cell neighborhoods are pulled back through the approximating homeomorphism.
The only compactness input is compactness of the source. -/
theorem NearHomeomorphism.isCellular_fiber
    {n : ℕ} {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
    {f : X → Y} (hnear : NearHomeomorphism f) (hf : Continuous f)
    (hfs : Function.Surjective f) (p : Y) : isCellular n (f ⁻¹' {p}) := by
  apply isCellular_of_cell_neighborhoods (isClosed_singleton.preimage hf)
    (by obtain ⟨x, hx⟩ := hfs p; exact ⟨x, hx⟩)
  intro U hU hKU
  let V : Set Y := (f '' Uᶜ)ᶜ
  have hV : IsOpen V := (hf.isClosedMap _ hU.isClosed_compl).isOpen_compl
  have hpV : p ∈ V := by
    rintro ⟨x, hx, hxp⟩
    exact hx (hKU hxp)
  have hpreV : f ⁻¹' V ⊆ U := by
    intro x hx
    by_contra hnot
    exact hx ⟨x, hnot, rfl⟩
  obtain ⟨c, hpc, hcV⟩ := exists_embeddedClosedCell_in_manifold_open (n := n) p hV hpV
  obtain ⟨r, hr, hrc⟩ := Metric.isOpen_iff.mp c.isOpen_interior p hpc
  obtain ⟨δ, hδ, hδV⟩ := c.isCompact_carrier.exists_thickening_subset_open hV hcV
  obtain ⟨e, he⟩ := hnear (min r δ) (lt_min hr hδ)
  refine ⟨c.mapHomeomorph e.symm, ?_, ?_⟩
  · rw [EmbeddedClosedCell.mapHomeomorph_interiorSet]
    intro x hx
    refine ⟨e x, hrc ?_, e.symm_apply_apply x⟩
    have hclose := (he x).trans_le (min_le_left r δ)
    have hfx : f x = p := hx
    simpa only [hfx, mem_ball, dist_comm] using hclose
  · rw [EmbeddedClosedCell.mapHomeomorph_carrier]
    rintro x ⟨y, hy, rfl⟩
    apply hpreV
    apply hδV
    exact mem_thickening_iff.mpr ⟨y, hy, by
      simpa only [e.apply_symm_apply] using
        (he (e.symm y)).trans_le (min_le_right r δ)⟩

/-- The completed sphere shrinking construction gives cellularity of every
fiber, for the project's explicit flat singular-value hypothesis. -/
theorem isCellular_fiber_of_flat_singularValues
    (f : DiagramSphere → DiagramSphere) (hf : Continuous f)
    (hfs : Function.Surjective f)
    (hflat : HasFlatCellNeighborhoods (SingularValues f))
    (hND : IsNowhereDense (SingularValues f)) (p : DiagramSphere) :
    isCellular 4 (f ⁻¹' {p}) :=
  (nearHomeomorphism_of_flat_singularValues f hf hfs hflat hND).isCellular_fiber hf hfs p

end Poincare4D
