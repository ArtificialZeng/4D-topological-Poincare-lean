import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Instances.Real.Lemmas

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace Poincare4D.LocalCutFrontierSlices

variable {Y W : Type*} [TopologicalSpace Y] [TopologicalSpace W]
  (φ : OpenPartialHomeomorph (ℝ×Y) W) (A : Set W)
  (hcut : ∀ y∈φ.source, φ y∈A ↔ y.1≤0)

include hcut

/-- The real normal direction supplies the strict interior internally;
no regular-closedness or geometric frontier certificate is assumed. -/
theorem mem_interior_iff {y : ℝ×Y} (hy : y∈φ.source) :
    φ y∈interior A ↔ y.1<0 := by
  constructor
  · intro hi
    let line : ℝ→ℝ×Y := fun t=>(t,y.2)
    let O := line ⁻¹' (φ.source ∩ φ ⁻¹' interior A)
    have hline : Continuous line := continuous_id.prodMk continuous_const
    have hO : IsOpen O :=
      (φ.continuousOn.isOpen_inter_preimage φ.open_source isOpen_interior).preimage hline
    have hsub : O⊆Iic (0:ℝ) := by
      intro t ht
      exact (hcut (line t) ht.1).mp (interior_subset ht.2)
    have hmem : y.1∈O := ⟨hy,hi⟩
    have ht := interior_maximal hsub hO hmem
    simpa only [interior_Iic,mem_Iio] using ht
  · intro ht
    let O : Set (ℝ×Y) := {z | z.1<0}
    have hO : IsOpen O := isOpen_lt continuous_fst continuous_const
    have hi : IsOpen (φ '' (φ.source∩O)) := φ.isOpen_image_source_inter hO
    have hsub : φ '' (φ.source∩O)⊆A := by
      rintro w ⟨z,hz,rfl⟩
      exact (hcut z hz.1).mpr hz.2.le
    exact interior_maximal hsub hi ⟨y,⟨hy,ht⟩,rfl⟩

/-- Membership of the closure is the closed normal halfspace on the actual
open source; global closedness of A is not an input. -/
theorem mem_closure_iff {y : ℝ×Y} (hy : y∈φ.source) :
    φ y∈closure A ↔ y.1≤0 := by
  constructor
  · intro hcl
    by_contra ht
    have ht' : 0<y.1 := lt_of_not_ge ht
    let O : Set (ℝ×Y) := {z | 0<z.1}
    let N := φ '' (φ.source∩O)
    have hO : IsOpen O := isOpen_lt continuous_const continuous_fst
    have hN : IsOpen N := φ.isOpen_image_source_inter hO
    have hsub : A⊆Nᶜ := by
      intro w hw
      rintro ⟨z,hz,he⟩
      have hle := (hcut z hz.1).mp (he.symm ▸ hw)
      exact (not_lt_of_ge hle) hz.2
    exact (closure_minimal hsub hN.isClosed_compl hcl) ⟨y,⟨hy,ht'⟩,rfl⟩
  · intro ht
    exact subset_closure ((hcut y hy).mpr ht)

/-- The zero slice is precisely the actual frontier on the entire actual
open source, obtained from the two sides of the real normal coordinate. -/
theorem mem_frontier_iff {y : ℝ×Y} (hy : y∈φ.source) :
    φ y∈frontier A ↔ y.1=0 := by
  change (φ y∈closure A ∧ φ y∉interior A) ↔ y.1=0
  rw [mem_closure_iff φ A hcut hy,mem_interior_iff φ A hcut hy]
  exact ⟨fun h=>le_antisymm h.1 (le_of_not_gt h.2),fun h=>⟨h.le,not_lt_of_ge h.ge⟩⟩

end Poincare4D.LocalCutFrontierSlices
