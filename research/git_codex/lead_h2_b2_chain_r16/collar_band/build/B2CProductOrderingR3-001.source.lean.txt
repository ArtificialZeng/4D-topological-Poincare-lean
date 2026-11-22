import B2CBandedOrderR3
import B2CClearWindowOrderingR3
import B2CProductBandGeometry
import B2CFiniteWindowR3

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private abbrev PW := W productCapR2

/-- A real, no-side instance of the corrected ordering leaf. The proof
uses the existing native general-position operation in a compact clear
window without asking for a global physical-end Morse restriction. -/
theorem product_b2s2R3_holds (δ : ℝ) (hδ : (1/8 : ℝ) ≤ δ) (hδ' : δ < 1/2) :
    B2S2R3 (productCollarBandR3 δ hδ hδ') := by
  let : CompactSpace PW := ⟨productTriadR2.compact⟩
  let A := productCollarBandR3 δ hδ hδ'
  apply b2s2R3_of_chunk_cutoffs A
  intro S hinj p q hpq hadj
  let T := S.val
  have hFin : {x | T.f x ∈ Icc δ (1-δ) ∧ IsCriticalPointAt nativeModel T.f x}.Finite :=
    T.critical.subset (fun x hx => ⟨mem_univ x,hx.2⟩)
  obtain ⟨a,b,ha,haP,hQb,hb,hreg,hpair⟩ := b2c_exists_finite_pair_substrip hFin
    (fun x hx y hy h => hinj ⟨mem_univ x,hx.2⟩ ⟨mem_univ y,hy.2⟩ h)
    (S.property p hpq.1) (S.property q hpq.2.1) hpq.1.2 hpq.2.1.2
    (fun x _ hc => hadj x ⟨mem_univ x,hc⟩)
  have hroom : T.f ⁻¹' Icc a b ⊆ originalCancellationRoom productBoundaryR2 := by
    intro x hx
    refine ⟨by change x ∈ interior (univ : Set PW); simp,?_⟩
    intro hxN
    have h := b2c_active_fixed_point_side (S := T) A ⟨hxN,mem_univ x⟩ ha hb hx
    exact h
  have hphys (x : PW) (hx : x ∈ T.f ⁻¹' Icc a b) : nativeModel.IsInteriorPoint x := by
    apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
    change x ∉ nativeModel.boundary PW
    rw [CappedBoundary.boundary_eq_ends (E := Euclidean4) productCapR2]
    intro h
    have hz : x ∈ productTriadR2.boundary := h
    exact (hroom hx).2 (subset_closure (productBoundaryR2.faces_in hz))
  obtain ⟨C,hCa,hCb⟩ := chunk_cutoff_of_clear_compact_window T
    (by linarith) (by linarith) hroom hphys
    (fun x hx => hreg x (Or.inl hx)) (fun x hx => hreg x (Or.inr hx)) hpq
    ⟨haP,hpq.2.2.1.trans hQb⟩ ⟨haP.trans hpq.2.2.1,hQb⟩
    (fun x hx hw => hpair x hw hx.2)
  exact ⟨C,hCa.symm ▸ ha,hCb.symm ▸ hb⟩

end Poincare4D.B2S
