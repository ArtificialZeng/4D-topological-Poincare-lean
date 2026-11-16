import SBaseBlockChartsFamily

noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.ParentCollarLead.PCE
open SmoothStageLead

/-- Every boundary point has a genuine half-space chart reading the retained boundary. -/
theorem block_boundary_chart {n : ℕ} (sign : Fin n → Bool)
    (x : FiniteKinkPlumbing.Space sign) (hx : x ∈ FiniteKinkBoundary.boundarySet sign) :
    ∃ e : OpenPartialHomeomorph (FiniteKinkPlumbing.Space sign) H4,
      x ∈ e.source ∧ ∀ y ∈ e.source,
        y ∈ FiniteKinkBoundary.boundarySet sign ↔ (e y).val 0 = 0 := by
  obtain ⟨i, hi⟩ := SBase.baseChart_covers sign x hx
  exact ⟨SBase.baseChart sign i, hi, (SBase.baseChart_good sign i).1⟩

/-- Canonical interior charts and the base boundary charts cover the entire block. -/
theorem block_halfspace_chart {n : ℕ} (sign : Fin n → Bool)
    (x : FiniteKinkPlumbing.Space sign) :
    ∃ e : OpenPartialHomeomorph (FiniteKinkPlumbing.Space sign) H4,
      x ∈ e.source ∧ ∀ y ∈ e.source,
        y ∈ FiniteKinkBoundary.boundarySet sign ↔ (e y).val 0 = 0 := by
  classical
  by_cases hx : x ∈ FiniteKinkBoundary.boundarySet sign
  · exact block_boundary_chart sign x hx
  · have hxi : x ∈ ThreeStageSmoothAtlas.blockInterior sign := hx
    obtain ⟨i, q, hq⟩ := (ThreeStageSmoothAtlas.blockFamily sign).cover ⟨x, hxi⟩
    let A := SBase.blockPatch sign i
    have hqx : A.map q = x := congrArg Subtype.val hq
    refine ⟨A.half, ?_, ?_⟩
    · rw [AmbientPatch.half_source]
      exact ⟨q, hqx⟩
    · intro y hy
      have hpos : 0 < (A.half y).val 0 := A.half_pos y
      have hnb : y ∉ FiniteKinkBoundary.boundarySet sign := by
        rw [AmbientPatch.half_source] at hy
        obtain ⟨p, rfl⟩ := hy
        exact (ThreeStageSmoothAtlas.blockMap sign i p).property
      exact iff_of_false hnb (ne_of_gt hpos)

end Poincare4D.ParentCollarLead.PCE
