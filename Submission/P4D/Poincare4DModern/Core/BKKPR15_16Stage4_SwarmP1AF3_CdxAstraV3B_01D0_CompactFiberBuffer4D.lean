import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_04B2A_GBPushoutHelpers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The compact image of the input disc only uses safe normal fibres.
The source normal coordinate and its pushed position may vary independently. -/

noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

theorem cdxAstraV3B_compactFiberBuffer
    {M : Type} [MetricSpace M] {F : Euc4 → M} {U : Set Euc4}
    (hU : IsOpen U) (hF : ContinuousOn F U)
    {A : Set (Euc 2)} (hA : IsCompact A)
    (hDom : euc2ProdToEuc4 '' (A ×ˢ ClosedD2) ⊆ U)
    {C Z : Set M} (hC : IsClosed C) (hZ : IsClosed Z)
    (hsep : ∀ u ∈ A, ∀ v ∈ (ClosedD2 : Set (Euc 2)), ∀ w ∈ (ClosedD2 : Set (Euc 2)),
      F (euc2ProdToEuc4 (u, v)) ∈ C → F (euc2ProdToEuc4 (u, w)) ∉ Z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Metric.cthickening δ A, ∀ v w : Euc 2,
      ‖v‖ ≤ 1 + δ → ‖w‖ ≤ 1 + δ →
      F (euc2ProdToEuc4 (u,v)) ∈ C → F (euc2ProdToEuc4 (u,w)) ∉ Z := by
  let p : Euc 2 × Euc 2 × Euc 2 → Euc4 := fun x => euc2ProdToEuc4 (x.1, x.2.1)
  let q : Euc 2 × Euc 2 × Euc 2 → Euc4 := fun x => euc2ProdToEuc4 (x.1, x.2.2)
  have hp : Continuous p := euc2ProdToEuc4CLM.continuous.comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hq : Continuous q := euc2ProdToEuc4CLM.continuous.comp
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  let V := p ⁻¹' (U ∩ F ⁻¹' Cᶜ) ∪ q ⁻¹' (U ∩ F ⁻¹' Zᶜ)
  have hV : IsOpen V := ((hF.isOpen_inter_preimage hU hC.isOpen_compl).preimage hp).union
    ((hF.isOpen_inter_preimage hU hZ.isOpen_compl).preimage hq)
  have hD : IsCompact (ClosedD2 : Set (Euc 2)) := isCompact_closedBall _ _
  have hsub : A ×ˢ ((ClosedD2 : Set (Euc 2)) ×ˢ ClosedD2) ⊆ V := by
    rintro ⟨u,v,w⟩ ⟨hu,hv,hw⟩
    by_cases hc : F (euc2ProdToEuc4 (u,v)) ∈ C
    · exact Or.inr ⟨hDom ⟨(u,w), ⟨hu,hw⟩, rfl⟩, hsep u hu v hv w hw hc⟩
    · exact Or.inl ⟨hDom ⟨(u,v), ⟨hu,hv⟩, rfl⟩, hc⟩
  obtain ⟨r, hr, hbuf⟩ := (hA.prod (hD.prod hD)).exists_thickening_subset_open hV hsub
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro u hu v w hv hw hc
  obtain ⟨a, ha, hua⟩ := mem_thickening_iff.mp
    (cthickening_subset_thickening' hr (half_lt_self hr) _ hu)
  have hnear (v : Euc 2) (h : ‖v‖ ≤ 1 + r / 2) :
      ∃ z ∈ (ClosedD2 : Set (Euc 2)), dist v z < r := by
    apply mem_thickening_iff.mp
    apply cthickening_subset_thickening' hr (half_lt_self hr)
    change v ∈ cthickening (r / 2) (closedBall (0 : Euc 2) 1)
    rw [cthickening_closedBall (half_pos hr).le zero_le_one, mem_closedBall_zero_iff, add_comm]
    exact h
  obtain ⟨b, hb, hvb⟩ := hnear v hv
  obtain ⟨c, hc', hwc⟩ := hnear w hw
  have hmem : (u,v,w) ∈ V := hbuf (mem_thickening_iff.mpr
    ⟨(a,b,c), ⟨ha,hb,hc'⟩, by simpa only [Prod.dist_eq,max_lt_iff] using And.intro hua ⟨hvb,hwc⟩⟩)
  exact hmem.elim (fun h => ((h.2) hc).elim) (fun h => h.2)

#print axioms cdxAstraV3B_compactFiberBuffer

end Poincare4DModern.Core
