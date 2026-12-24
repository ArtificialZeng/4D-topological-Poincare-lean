import Submission.P4D.Port436
import Submission.P4D.DifferentialGeometry.Topology.Homology.Spheres.HomotopySphereCompactness
import Submission.P4D.DifferentialGeometry.Topology.Manifold.GeneralPosition.ChartDiskComplement

noncomputable section

/-!
# Consequences of the exact topological 4-sphere benchmark hypotheses

Every result below assumes only a Hausdorff topological 4-manifold and a
homotopy equivalence with the standard 4-sphere. In particular, no smooth
structure or Euclidean puncture is assumed.

This file assembles existing reference-library results and constructs a
chart disk centered at an arbitrary specified point. It does not establish
that a puncture is Euclidean, or the 4-dimensional Poincaré theorem.
-/

noncomputable section

open scoped ContinuousMap
open Metric Set
open DifferentialGeometry.Topology

namespace Poincare4D

universe u

abbrev Euclidean4 := EuclideanSpace ℝ (Fin 4)
abbrev Sphere4 := sphere (0 : EuclideanSpace ℝ (Fin 5)) 1

variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace Euclidean4 M]

/-- Compactness follows from manifold local homology and sphere homology. -/
theorem compactSpace_of_homotopyEquiv_sphere4 (h : M ≃ₕ Sphere4) : CompactSpace M :=
  DifferentialGeometry.Topology.compactSpace_of_homotopyEquiv_sphere h

/-- Compactness of the manifold makes its Euclidean atlas second countable. -/
theorem secondCountableTopology_of_homotopyEquiv_sphere4 (h : M ≃ₕ Sphere4) :
    SecondCountableTopology M := by
  let : CompactSpace M := compactSpace_of_homotopyEquiv_sphere4 h
  exact ChartedSpace.secondCountable_of_sigmaCompact Euclidean4 M

omit [T2Space M] [ChartedSpace Euclidean4 M] in
/-- Simple connectivity is transported by the given homotopy equivalence. -/
theorem simplyConnectedSpace_of_homotopyEquiv_sphere4 (h : M ≃ₕ Sphere4) :
    SimplyConnectedSpace M := by
  let : SimplyConnectedSpace Sphere4 :=
    DifferentialGeometry.Topology.simplyConnectedSpace_sphere_of_two_le (by decide : 2 ≤ 4)
  exact h.simplyConnectedSpace

/-- Every puncture has zero positive integral homology and zero reduced H₀. -/
theorem acyclic_compl_singleton_of_homotopyEquiv_sphere4
    (h : M ≃ₕ Sphere4) (p : M) :
    SingularPair.acyclic SingularPair.integerCoefficients.{u}
      (TopCat.of ({p}ᶜ : Set M)) := by
  let : CompactSpace M := compactSpace_of_homotopyEquiv_sphere4 h
  exact SingularPair.acyclic_compl_singleton_integerCoefficients (by decide : 2 ≤ 4) h p

omit [T2Space M] in
/-- A chart disk can be centered at any specified point without a smooth atlas. -/
theorem exists_chartDisk_centered (p : M) :
    ∃ d : Disk 4 → M, isChartDisk d ∧ d (diskCenter 4) = p := by
  let φ := chartAt Euclidean4 p
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (φ.open_target.mem_nhds (mem_chart_target Euclidean4 p))
  let d : Disk 4 → M := fun x => φ.symm (φ p + (r / 2) • (x : Euclidean4))
  refine ⟨d, ⟨φ, φ p, r / 2, chart_mem_atlas Euclidean4 p, by positivity, ?_,
    fun _ => rfl⟩, ?_⟩
  · intro x hx
    apply hball
    exact (closedBall_subset_ball (by linarith : r / 2 < r)) hx
  · simpa [d, coe_diskCenter] using φ.left_inv (mem_chart_source Euclidean4 p)

/-- The complement of any chart disk interior is simply connected and acyclic. -/
theorem simplyConnected_acyclic_compl_chartDisk_of_homotopyEquiv_sphere4
    (h : M ≃ₕ Sphere4) {d : Disk 4 → M} (hd : isChartDisk d) :
    SimplyConnectedSpace ((d '' diskInterior 4)ᶜ : Set M) ∧
      SingularPair.acyclic SingularPair.integerCoefficients.{u}
        (TopCat.of ((d '' diskInterior 4)ᶜ : Set M)) := by
  let : CompactSpace M := compactSpace_of_homotopyEquiv_sphere4 h
  exact DifferentialGeometry.Topology.simplyConnected_acyclic_compl_chartDisk_of_homotopy_sphere
    (by decide : 3 ≤ 4) h hd

/-- Every puncture is simply connected, by radial deformation onto a disk exterior. -/
theorem simplyConnectedSpace_compl_singleton_of_homotopyEquiv_sphere4
    (h : M ≃ₕ Sphere4) (p : M) : SimplyConnectedSpace ({p}ᶜ : Set M) := by
  obtain ⟨d, hd, hdp⟩ := exists_chartDisk_centered p
  let : SimplyConnectedSpace ((d '' diskInterior 4)ᶜ : Set M) :=
    (simplyConnected_acyclic_compl_chartDisk_of_homotopyEquiv_sphere4 h hd).1
  obtain ⟨e, _⟩ := hd.isHomotopyEquivInclusion_compl_diskInterior
  rw [hdp] at e
  exact e.symm.simplyConnectedSpace

/-- Both standard inputs to contractibility of a punctured homotopy sphere. -/
theorem simplyConnected_acyclic_compl_singleton_of_homotopyEquiv_sphere4
    (h : M ≃ₕ Sphere4) (p : M) :
    SimplyConnectedSpace ({p}ᶜ : Set M) ∧
      SingularPair.acyclic SingularPair.integerCoefficients.{u}
        (TopCat.of ({p}ᶜ : Set M)) :=
  ⟨simplyConnectedSpace_compl_singleton_of_homotopyEquiv_sphere4 h p,
    acyclic_compl_singleton_of_homotopyEquiv_sphere4 h p⟩

end Poincare4D
