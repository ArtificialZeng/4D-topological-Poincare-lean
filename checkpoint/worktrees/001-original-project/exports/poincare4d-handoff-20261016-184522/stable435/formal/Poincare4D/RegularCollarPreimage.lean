import Poincare4D.FlatCellSelection
import DifferentialGeometry.Topology.Schoenflies.BrownSchoenflies

/-!
A regular closed height band lifts an actual base collar to the source.
Generalized Schoenflies then proves that its source-side regions are actual
closed cells. Neither a source collar nor a source-side disk is assumed.
The existence of the specified base height collar remains an explicit input.
-/

namespace Poincare4D

open Set Metric _root_.Topology
open DifferentialGeometry.Topology

/-- An actual base height collar lifts through a continuous compact surjection
that has no singular values on its whole closed collar band. The height identity
is derived from the actual regular inverse-image homeomorphism. -/
theorem exists_height_collar_preimage_of_regular_band
    {m : ℕ} {X Z : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Z] [T2Space Z]
    (r : X → Z) (hr : Continuous r) (hrsurj : Function.Surjective r)
    (t0 : Z → ℝ) (ht0 : Continuous t0)
    (ΦZ : (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × SuspensionInterval) ≃ₜ
      {z : Z // t0 z ∈ Icc (-1 : ℝ) 1})
    (hΦZ : ∀ p, t0 (ΦZ p).1 = (p.2 : ℝ))
    (hregular : Disjoint {z : Z | t0 z ∈ Icc (-1 : ℝ) 1} (SingularValues r)) :
    ∃ ΦX : (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × SuspensionInterval) ≃ₜ
      {x : X // t0 (r x) ∈ Icc (-1 : ℝ) 1},
      ∀ p, t0 (r (ΦX p).1) = (p.2 : ℝ) := by
  let K : Set Z := {z | t0 z ∈ Icc (-1 : ℝ) 1}
  have hK : IsClosed K := isClosed_Icc.preimage ht0
  obtain ⟨e, he⟩ := exists_homeomorph_preimage_of_regular_closed_set
    hr hrsurj hK hregular
  refine ⟨ΦZ.trans e.symm, ?_⟩
  intro p
  have hpoint : (ΦZ p).1 = r (e.symm (ΦZ p)).1 := by
    simpa only [Homeomorph.apply_symm_apply] using he (e.symm (ΦZ p))
  change t0 (r (e.symm (ΦZ p)).1) = (p.2 : ℝ)
  rw [← hpoint, hΦZ]

/-- General-dimensional inverse-image-cell recognition from a regular actual
base height collar. The two cell embeddings and their boundary images are
obtained by applying generalized Schoenflies to the lifted source collar. -/
theorem exists_side_disks_preimage_of_regular_height_collar
    {m : ℕ} {X Z : Type*} [MetricSpace X] [CompactSpace X]
    [TopologicalSpace Z] [T2Space Z]
    (eX : X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)
    (r : X → Z) (hr : Continuous r) (hrsurj : Function.Surjective r)
    (t0 : Z → ℝ) (ht0 : Continuous t0)
    (ΦZ : (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × SuspensionInterval) ≃ₜ
      {z : Z // t0 z ∈ Icc (-1 : ℝ) 1})
    (hΦZ : ∀ p, t0 (ΦZ p).1 = (p.2 : ℝ))
    (hregular : Disjoint {z : Z | t0 z ∈ Icc (-1 : ℝ) 1} (SingularValues r)) :
    (∃ e : Disk (m + 1) → X, IsClosedEmbedding e ∧
      range e = {x | t0 (r x) ≤ 0} ∧
      e '' diskSphere (m + 1) = {x | t0 (r x) = 0}) ∧
    (∃ e : Disk (m + 1) → X, IsClosedEmbedding e ∧
      range e = {x | 0 ≤ t0 (r x)} ∧
      e '' diskSphere (m + 1) = {x | t0 (r x) = 0}) := by
  obtain ⟨ΦX, hΦX⟩ := exists_height_collar_preimage_of_regular_band
    r hr hrsurj t0 ht0 ΦZ hΦZ hregular
  exact exists_side_disks_of_height_collar eX (t0 ∘ r) (ht0.comp hr) ΦX hΦX

/-- The four-dimensional case: an actual regular base collar proves that both
closed inverse-image sides are closed four-cells, with the specified common
boundary. -/
theorem exists_four_disks_preimage_of_regular_height_collar
    {X Z : Type*} [MetricSpace X] [CompactSpace X]
    [TopologicalSpace Z] [T2Space Z]
    (eX : X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
    (r : X → Z) (hr : Continuous r) (hrsurj : Function.Surjective r)
    (t0 : Z → ℝ) (ht0 : Continuous t0)
    (ΦZ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × SuspensionInterval) ≃ₜ
      {z : Z // t0 z ∈ Icc (-1 : ℝ) 1})
    (hΦZ : ∀ p, t0 (ΦZ p).1 = (p.2 : ℝ))
    (hregular : Disjoint {z : Z | t0 z ∈ Icc (-1 : ℝ) 1} (SingularValues r)) :
    (∃ e : Disk 4 → X, IsClosedEmbedding e ∧
      range e = r ⁻¹' {z | t0 z ≤ 0} ∧
      e '' diskSphere 4 = r ⁻¹' {z | t0 z = 0}) ∧
    (∃ e : Disk 4 → X, IsClosedEmbedding e ∧
      range e = r ⁻¹' {z | 0 ≤ t0 z} ∧
      e '' diskSphere 4 = r ⁻¹' {z | t0 z = 0}) := by
  exact exists_side_disks_preimage_of_regular_height_collar (m := 3)
    eX r hr hrsurj t0 ht0 ΦZ hΦZ hregular

end Poincare4D
