import ActualAlphaCarrierGeometry
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualAlphaDesign
open Set Metric Topology
open Poincare4D.IdealDesign
open Poincare4D.IdealHandleModel
open Poincare4D.IdealWholeModel
open Poincare4D.BingShrinking.Whitehead (Ambient)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint zero_lt_leftEndpoint rightEndpoint_lt_one leftEndpoint_lt_rightEndpoint)
variable {S : CantorTreeCode} {θ : List Bool → List Step → ℝ × ℝ → ℝ}

/-- Wh pairs at the retained seam are absorbed by the central alpha class. -/
theorem designWhGen_imp_alpha (hA : AdmissibleDesign (pathDesignOf S) θ)
    {a b : ↥(designCarrier S)} (h : designWhGen S a b) :
    HandleAlphaRel (pathDesignOf S) θ (a : Handle) (b : Handle) := by
  obtain ⟨X,Y,hWh,ha,hb⟩ := h
  have ht := same_height hA.1 hWh
  by_cases h0 : (X : Ambient).2.1 = 0
  · have hY0 : (Y : Ambient).2.1 = 0 := ht.symm.trans h0
    obtain ⟨e,p,_,_,hX,hY⟩ := hWh 0
    have hcX := designChart_inner_seam X h0 (piece4_subset_coreU e p hX).2.le
    have hcY := designChart_inner_seam Y hY0 (piece4_subset_coreU e p hY).2.le
    exact .rel _ _ (Or.inr ⟨ha ▸ hcX,hb ▸ hcY⟩)
  · have hX0 : 0 < (X : Ambient).2.1 := lt_of_le_of_ne X.2.1 (Ne.symm h0)
    have hY0 : 0 < (Y : Ambient).2.1 := ht ▸ hX0
    let X' : Annular := ⟨X,hX0,X.2.2⟩
    let Y' : Annular := ⟨Y,hY0,Y.2.2⟩
    exact .rel _ _ (Or.inl ⟨X',Y',.rel _ _ (Or.inl hWh),ha,hb⟩)

/-- Every alpha class has a representative on the design carrier. -/
theorem carrier_representative (hA : AdmissibleDesign (pathDesignOf S) θ) (x : Handle) :
    ∃ a : ↥(designCarrier S), HandleAlphaRel (pathDesignOf S) θ x (a : Handle) := by
  classical
  by_cases hx : x ∈ designCarrier S
  · exact ⟨⟨x,hx⟩,.refl _⟩
  have hu : x ∈ interior typeIII ∪ ⋃ e, ⋃ p ∈ pathDesignOf S e, interior (handleHole e p) := by
    simpa only [designCarrier,mem_compl_iff,not_not] using hx
  rcases hu with hC | hH
  · obtain ⟨z,hz⟩ := central_frontier_nonempty
    exact ⟨⟨z,central_frontier_mem_carrier S hz⟩,
      .rel _ _ (Or.inr ⟨interior_subset hC,typeIII_closed.frontier_subset hz⟩)⟩
  · simp only [mem_iUnion] at hH
    obtain ⟨e,p,hp,hxH⟩ := hH
    obtain ⟨X,hX,hxe⟩ := interior_subset hxH
    let Y : Annular := ⟨((X : Ambient).1,leftEndpoint e,(X : Ambient).2.2),
      zero_lt_leftEndpoint e,(leftEndpoint_lt_rightEndpoint e).trans (rightEndpoint_lt_one e),X.2.2.2⟩
    have hY : (Y : Ambient) ∈ closedHole e p :=
      ⟨hX.1,le_rfl,(leftEndpoint_lt_rightEndpoint e).le⟩
    have hYH : chart Y ∈ handleHole e p := ⟨Y,hY,rfl⟩
    exact ⟨⟨chart Y,hole_face_mem_carrier hA.1 hp Y hYH rfl⟩,
      .rel _ _ (Or.inl ⟨X,Y,.rel _ _ (Or.inr (Or.inr ⟨e,p,hp,hX,hY⟩)),hxe.symm,rfl⟩)⟩

theorem carrier_quotient_range (hA : AdmissibleDesign (pathDesignOf S) θ)
    {Y : Type} [TopologicalSpace Y] (q : Handle → Y) (hq : IsAlphaQuotient S θ q) :
    range (fun a : ↥(designCarrier S) => q (a : Handle)) = univ := by
  ext y
  constructor
  · intro _; trivial
  · intro _
    obtain ⟨x,rfl⟩ := hq.1.surjective y
    obtain ⟨a,ha⟩ := carrier_representative hA x
    exact ⟨a,((hq.2 x a).2 ha).symm⟩

end Poincare4D.ActualAlphaDesign
