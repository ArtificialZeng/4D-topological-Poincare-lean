import OneSidedCollarOpenImage

/-! Internally constructed Connelly-type closed one-sided patches on the actual frontier. -/

noncomputable section
open Set Topology

namespace Poincare4D.ClosedFrontierOneSidedCollar

open LocalRelativeCollarPatch

variable {Y W : Type*} [TopologicalSpace Y] [TopologicalSpace W] [T2Space W]

/-- Faithful output data: both base subsets belong to the actual frontier, and the collar
has the actual closed side A as its target. No such data are assumed by the existence theorem. -/
structure ClosedCollarPatch (A : Set W) (hA : IsClosed A) (O : Set W) (x : frontier A) where
  carrier : Set (frontier A)
  inner : Set (frontier A)
  collar : C(carrier × Icc (0 : ℝ) 1, A)
  carrier_compact : IsCompact carrier
  inner_open : IsOpen inner
  center_mem : x ∈ inner
  inner_subset : inner ⊆ carrier
  closedEmbedding : IsClosedEmbedding collar
  zero : ∀ k : carrier, collar (k, ⟨0, by norm_num, by norm_num⟩) = frontierInA hA k.val
  frontier_iff : ∀ z, (collar z : W) ∈ frontier A ↔ (z.2 : ℝ) = 0
  controlled : ∀ z, (collar z : W) ∈ O
  open_image : IsOpen (collar '' {z | (z.1 : frontier A) ∈ inner ∧ (z.2 : ℝ) < 1})
  center_image : frontierInA hA x ∈
    collar '' {z | (z.1 : frontier A) ∈ inner ∧ (z.2 : ℝ) < 1}

variable {φ : OpenPartialHomeomorph (ℝ × Y) W} {p : Y} {O A : Set W}

/-- All closed-patch properties are supplied by the actual controlled chart construction. -/
def ofControlledBand (b : ControlledBand φ p O)
    (hcut : ∀ y ∈ φ.source, φ y ∈ A ↔ y.1 ≤ 0) (hA : IsClosed A) :
    ClosedCollarPatch A hA O (center b hcut) where
  carrier := compactPatch b hcut
  inner := openPatch b hcut
  collar := oneSidedCollar b hcut
  carrier_compact := compactPatch_isCompact b hcut
  inner_open := openPatch_isOpen b hcut
  center_mem := center_mem_openPatch b hcut
  inner_subset := openPatch_subset_compactPatch b hcut
  closedEmbedding := oneSidedCollar_isClosedEmbedding b hcut
  zero := oneSidedCollar_zero b hcut hA
  frontier_iff := oneSidedCollar_frontier_iff b hcut
  controlled := oneSidedCollar_control b hcut
  open_image := oneSidedCollar_openPart_isOpen b hcut
  center_image := center_mem_openCollarImage b hcut hA

/-- The original chart's unchanged center, regarded in the actual frontier. -/
def chartCenter (φ : OpenPartialHomeomorph (ℝ × Y) W) (A : Set W)
    (hcut : ∀ y ∈ φ.source, φ y ∈ A ↔ y.1 ≤ 0) (p : Y) (hp : (0, p) ∈ φ.source) :
    frontier A :=
  ⟨φ (0, p), (LocalCutFrontierSlices.mem_frontier_iff φ A hcut hp).mpr rfl⟩

/-- Existence is derived from a real chart and arbitrary open control, with no desired
collar, embedding, source-safety or open-image hypothesis. -/
theorem exists_closed_frontier_one_sided_collar [T2Space Y] [LocallyCompactSpace Y]
    (φ : OpenPartialHomeomorph (ℝ × Y) W) (A : Set W) (hA : IsClosed A)
    (hcut : ∀ y ∈ φ.source, φ y ∈ A ↔ y.1 ≤ 0)
    (p : Y) (hp : (0, p) ∈ φ.source) (O : Set W) (hO : IsOpen O)
    (hpO : φ (0, p) ∈ O) :
    Nonempty (ClosedCollarPatch A hA O (chartCenter φ A hcut p hp)) := by
  obtain ⟨b⟩ := exists_controlledBand φ p hp O hO hpO
  exact ⟨ofControlledBand b hcut hA⟩

/-- Physical subsets are preserved setwise on every collar fibre. This does not assert
pointwise fixation of the physical subset. -/
theorem exists_closed_frontier_one_sided_collar_preserving [T2Space Y] [LocallyCompactSpace Y]
    (φ : OpenPartialHomeomorph (ℝ × Y) W) (A : Set W) (hA : IsClosed A)
    (E : Set W) (D : Set Y)
    (hcut : ∀ y ∈ φ.source, φ y ∈ A ↔ y.1 ≤ 0)
    (hphysical : ∀ y ∈ φ.source, φ y ∈ E ↔ y.2 ∈ D)
    (p : Y) (hp : (0, p) ∈ φ.source) (O : Set W) (hO : IsOpen O)
    (hpO : φ (0, p) ∈ O) :
    ∃ d : ClosedCollarPatch A hA O (chartCenter φ A hcut p hp),
      ∀ z, (d.collar z : W) ∈ E ↔ (z.1.val : W) ∈ E := by
  obtain ⟨b⟩ := exists_controlledBand φ p hp O hO hpO
  exact ⟨ofControlledBand b hcut hA, oneSidedCollar_physical_iff b hcut E D hphysical⟩

end Poincare4D.ClosedFrontierOneSidedCollar
