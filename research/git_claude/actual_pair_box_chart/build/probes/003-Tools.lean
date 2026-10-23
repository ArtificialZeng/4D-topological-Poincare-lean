import FaceUnion
import StandardPairModelTarget

/-!
# CL-ACTUAL-PAIR-BOX-CHART: generic tools

- `isCompact_box`, `isCompact_H2_union_H3`: the model pieces are compact.
- `box_H2_slab`, `box_H3_slab`: a point of `BOX` that also lies on a model handle lies in `slab` (height `0`).
- `exists_box_union_chart`: the closed gluing of a lower piece and a cell piece, by the proved
  `exists_union_homeomorph`. The lower piece is `jl : L → X` with `Ψlow : L ≃ₜ BOX`; the cell piece is a set `C` with
  `G : C ≃ₜ H`; the fibre relation is `jl x = c ↔ Ψlow x = G c`. The result is
  `(range jl ∪ C) ≃ₜ (BOX ∪ H)`, extending both.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace Poincare4D.ActualPairBoxChartTools
open Poincare4D.Geometric23Cancellation
open Poincare4D.ActualReferenceFaceUnionProof (exists_union_homeomorph toUnion)

/-- The closed model block `BOX = slab ∩ {‖a‖ ≤ 2, ‖c‖ ≤ 2}` is compact. -/
theorem isCompact_box :
    IsCompact ({p : StandardPair.Pt | p ∈ slab StandardPair.Base ∧ ‖p.1.1‖ ≤ 2 ∧ ‖p.1.2‖ ≤ 2} : Set StandardPair.Pt) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact ((isClosed_le continuous_const continuous_snd).inter (isClosed_le continuous_snd continuous_const)).inter
      ((isClosed_le (continuous_norm.comp (continuous_fst.comp continuous_fst)) continuous_const).inter
        (isClosed_le (continuous_norm.comp (continuous_snd.comp continuous_fst)) continuous_const))
  · refine (Metric.isBounded_closedBall (x := (0 : StandardPair.Pt)) (r := 2)).subset ?_
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right, norm_prod_le_iff, norm_prod_le_iff, Real.norm_eq_abs, abs_le]
    exact ⟨⟨hp.2.1, hp.2.2⟩, by linarith [hp.1.1], by linarith [hp.1.2]⟩

/-- The two model handles together are compact. -/
theorem isCompact_H2_union_H3 : IsCompact (StandardPair.H2 ∪ StandardPair.H3 : Set StandardPair.Pt) := by
  have ha : Continuous (fun p : StandardPair.Pt => ‖p.1.1‖) := continuous_norm.comp (continuous_fst.comp continuous_fst)
  have hc : Continuous (fun p : StandardPair.Pt => ‖p.1.2‖) := continuous_norm.comp (continuous_snd.comp continuous_fst)
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · refine IsClosed.union ?_ ?_
    · exact (isClosed_le continuous_const continuous_snd).inter ((isClosed_le continuous_const (ha.add continuous_snd)).inter
        ((isClosed_le (ha.add continuous_snd) continuous_const).inter
          (isClosed_le hc (continuous_const.sub (continuous_snd.div_const 2)))))
    · exact (isClosed_le continuous_const continuous_snd).inter ((isClosed_le (ha.add continuous_snd) continuous_const).inter
        (isClosed_le hc (continuous_const.sub (continuous_snd.div_const 2))))
  · refine (Metric.isBounded_closedBall (x := (0 : StandardPair.Pt)) (r := 2)).subset ?_
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right, norm_prod_le_iff, norm_prod_le_iff, Real.norm_eq_abs, abs_le]
    have h1 := norm_nonneg p.1.1
    have h2 := norm_nonneg p.1.2
    rcases hp with ⟨h0, _, h3, h4⟩ | ⟨h0, h3, h4⟩
    · exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- A point of `BOX` on the model 2-handle lies in `slab`, at height `0`. -/
theorem box_H2_slab {p : StandardPair.Pt}
    (hb : p ∈ ({p : StandardPair.Pt | p ∈ slab StandardPair.Base ∧ ‖p.1.1‖ ≤ 2 ∧ ‖p.1.2‖ ≤ 2} : Set StandardPair.Pt))
    (_h : p ∈ StandardPair.H2) : p ∈ slab StandardPair.Base := hb.1

/-- A point of `BOX` on the model 3-handle lies in `slab`, at height `0`. -/
theorem box_H3_slab {p : StandardPair.Pt}
    (hb : p ∈ ({p : StandardPair.Pt | p ∈ slab StandardPair.Base ∧ ‖p.1.1‖ ≤ 2 ∧ ‖p.1.2‖ ≤ 2} : Set StandardPair.Pt))
    (_h : p ∈ StandardPair.H3) : p ∈ slab StandardPair.Base := hb.1

/-- **The closed gluing of a lower piece and a cell piece.** `jl` places a compact lower piece `L ≃ₜ B` in `X`, and
`C ⊆ X` is a cell piece with `G : C ≃ₜ H`. If `jl x = c` holds EXACTLY when `Ψlow x = G c`, then `range jl ∪ C` is
homeomorphic to `B ∪ H` by a map extending `Ψlow` and `G`. -/
theorem exists_box_union_chart {X : Type} [TopologicalSpace X] [T2Space X] {L : Type} [TopologicalSpace L]
    {B H : Set StandardPair.Pt} (hB : IsCompact B) (hH : IsCompact H)
    (Ψlow : L ≃ₜ B) (jl : L → X) (hjl : Continuous jl) (ijl : Injective jl) (C : Set X) (G : C ≃ₜ H)
    (hfib : ∀ (x : L) (c : C), jl x = c.val ↔ (Ψlow x).val = (G c).val) :
    ∃ ΨZ : (range jl ∪ C : Set X) ≃ₜ (B ∪ H : Set StandardPair.Pt),
      (∀ x : L, (ΨZ ⟨jl x, Or.inl ⟨x, rfl⟩⟩).val = (Ψlow x).val) ∧
      (∀ c : C, (ΨZ ⟨c.val, Or.inr c.property⟩).val = (G c).val) := by
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH
  have : CompactSpace L := Ψlow.symm.compactSpace
  have : CompactSpace C := G.symm.compactSpace
  let A := {z : L × C // jl z.1 = z.2.val}
  obtain ⟨Q, hQ⟩ := exists_union_homeomorph (fun z : A => z.val.1) (fun z : A => z.val.2) hjl continuous_subtype_val
    (continuous_subtype_val.comp Ψlow.continuous) (continuous_subtype_val.comp G.continuous) ijl Subtype.val_injective
    (fun x x' h => Ψlow.injective (Subtype.ext h)) (fun c c' h => G.injective (Subtype.ext h))
    (fun x c => ⟨fun h => ⟨⟨(x, c), h⟩, rfl, rfl⟩, by rintro ⟨⟨⟨x', c'⟩, h⟩, rfl, rfl⟩; exact h⟩)
    (fun x c => (hfib x c).symm.trans ⟨fun h => ⟨⟨(x, c), h⟩, rfl, rfl⟩, by rintro ⟨⟨⟨x', c'⟩, h⟩, rfl, rfl⟩; exact h⟩)
  have hX : (range jl ∪ C : Set X) = range jl ∪ range (Subtype.val : C → X) := by rw [Subtype.range_coe]
  have hY : (range (fun x : L => (Ψlow x).val) ∪ range (fun c : C => (G c).val) : Set StandardPair.Pt) = B ∪ H := by
    congr 1
    · ext p
      exact ⟨by rintro ⟨x, rfl⟩; exact (Ψlow x).2, fun hp => ⟨Ψlow.symm ⟨p, hp⟩, by simp⟩⟩
    · ext p
      exact ⟨by rintro ⟨c, rfl⟩; exact (G c).2, fun hp => ⟨G.symm ⟨p, hp⟩, by simp⟩⟩
  refine ⟨(Homeomorph.setCongr hX).trans (Q.trans (Homeomorph.setCongr hY)), fun x => ?_, fun c => ?_⟩
  · show (Q (toUnion jl (Subtype.val : C → X) (Sum.inl x))).val = _
    rw [hQ]
    rfl
  · show (Q (toUnion jl (Subtype.val : C → X) (Sum.inr c))).val = _
    rw [hQ]
    rfl

end Poincare4D.ActualPairBoxChartTools
