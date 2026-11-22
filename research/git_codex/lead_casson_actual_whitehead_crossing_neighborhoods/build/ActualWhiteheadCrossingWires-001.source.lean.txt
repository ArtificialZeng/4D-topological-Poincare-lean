import ActualWhiteheadCrossingPair

noncomputable section
set_option autoImplicit false
open Set Function Topology Filter Real

namespace Poincare4D.ActualDesignDatum

/-- The two straight wires in the corrected box. The signs give the
physical over/under order rather than a choice of a new link. -/
def standardCrossingWires (b : Bool) (u : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {q | (q.1.2 = 0 ∧ q.2 = originalStraightDepth b u) ∨ (q.1.1 = 0 ∧ q.2 = 0)}

theorem actual_straight_wire_read {b : Bool} {u δ x : ℝ} (hu : u = 1 ∨ u = -1)
    (h : OriginalCrossingRoom b u δ) (hx : x ∈ Icc (-δ) δ) :
    crossingPhysicalWrite b u ((x,0),originalStraightDepth b u) =
      annularSignedCore b (crossingStraightSource u x) := by
  obtain ⟨hProj,hDepth⟩ := original_crossing_box_straight hu h hx
  apply eq_of_annularSignedProjection_of_im
  · exact (crossingPhysicalWrite_projection b u _).trans hProj.symm
  · exact hDepth.symm

theorem actual_hook_wire_read {b : Bool} {u δ y : ℝ} (h : OriginalCrossingRoom b u δ)
    (hy : y ∈ Icc (-δ) δ) :
    crossingPhysicalWrite b u ((0,y),0) = annularSignedCore b (crossingHookSource u y) := by
  obtain ⟨hProj,hDepth⟩ := original_crossing_box_hook h hy
  apply eq_of_annularSignedProjection_of_im
  · exact (crossingPhysicalWrite_projection b u _).trans hProj.symm
  · exact hDepth.symm

/-- Actual deleted-core test at every point of the open box. -/
theorem actual_crossing_core_iff_wires {b : Bool} {u δ : ℝ} (hu : u = 1 ∨ u = -1)
    (h : OriginalCrossingRoom b u δ) (q : (ℝ × ℝ) × ℝ) (hq : q ∈ standardCrossingBox δ) :
    crossingPhysicalWrite b u q ∈ range (annularSignedCore b) ↔ q ∈ standardCrossingWires b u := by
  have hp := crossingOpenSquare_subset_closed δ hq.1
  constructor
  · rintro ⟨s,hs⟩
    have hProj : annularProjectedCore b s = crossingBaseWrite u q.1 :=
      (congrArg (annularSignedProjection b) hs).trans (crossingPhysicalWrite_projection b u q)
    have hDepth : (annularSignedCore b s).2.im = q.2 :=
      (congrArg (fun z : Real.Angle × ℂ => z.2.im) hs).trans (crossingPhysicalWrite_im b u q)
    rcases (original_crossing_box_source_fiber hu h q.1 hp s).mp hProj with ⟨hY,rfl⟩ | ⟨hX,rfl⟩
    · have hc := (original_crossing_box_straight hu h hp.1).2
      exact Or.inl ⟨hY,hDepth.symm.trans hc⟩
    · have hc := (original_crossing_box_hook h hp.2).2
      exact Or.inr ⟨hX,hDepth.symm.trans hc⟩
  · rcases q with ⟨⟨x,y⟩,d⟩
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact ⟨crossingStraightSource u x,(actual_straight_wire_read hu h hp.1).symm⟩
    · exact ⟨crossingHookSource u y,(actual_hook_wire_read h hp.2).symm⟩

theorem actualCrossingBoxChart_mem_core_iff {b : Bool} {u δ : ℝ} (hu : u = 1 ∨ u = -1)
    (h : OriginalCrossingRoom b u δ) (x : actualCrossingBox b u δ) :
    x.val ∈ range (annularSignedCore b) ↔ (actualCrossingBoxChart h x).val ∈ standardCrossingWires b u := by
  let q := actualCrossingBoxChart h x
  have hW : crossingPhysicalWrite b u q.val = x.val :=
    crossingPhysicalWrite_read h x.property
  rw [← hW]
  change crossingPhysicalWrite b u q.val ∈ range (annularSignedCore b) ↔ q.val ∈ standardCrossingWires b u
  exact actual_crossing_core_iff_wires hu h q.val q.property

def actualCrossingBoxDeletedChart {b : Bool} {u δ : ℝ} (hu : u = 1 ∨ u = -1)
    (h : OriginalCrossingRoom b u δ) :
    {x : actualCrossingBox b u δ // x.val ∉ range (annularSignedCore b)} ≃ₜ
      {q : standardCrossingBox δ // q.val ∉ standardCrossingWires b u} :=
  (actualCrossingBoxChart h).subtype fun x => not_congr (actualCrossingBoxChart_mem_core_iff hu h x)

end Poincare4D.ActualDesignDatum
