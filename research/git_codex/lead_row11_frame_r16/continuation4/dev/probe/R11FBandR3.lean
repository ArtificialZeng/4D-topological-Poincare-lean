import R11FProducer

noncomputable section

namespace Poincare4D.R11F.R3

open Set Function Topology TopologicalSpace
open scoped ContinuousMap unitInterval

structure TransportFlow (W : Type) where
  domain : Set (ℝ × W)
  map : ℝ → W → W

structure TransportSegment {W V : Type} [TopologicalSpace V] (F : TransportFlow W)
    (start finish : V → W) where
  time : C(V,ℝ)
  segment : ∀ (t : unitInterval) x, (t.val * time x,start x) ∈ F.domain
  arrive : ∀ x, finish x = F.map (time x) (start x)

/-- A finite comparison window for the original flow. Its bracket has an
obstacle alternative. The section test reads the exact target carrier. -/
structure ClearingBand {W V : Type} [TopologicalSpace W] [TopologicalSpace V]
    (F : TransportFlow W) (start : V → W) (obstacle target : Set W) where
  duration : C(V,ℝ)
  in_domain : ∀ (t : unitInterval) v, (t.val * duration v,start v) ∈ F.domain
  trace : C(unitInterval × V,W)
  trace_eq : ∀ (t : unitInterval) v, trace (t,v) = F.map (t.val * duration v) (start v)
  score : C(unitInterval × V,ℝ)
  section_read : ∀ t v, score (t,v) = 0 → trace (t,v) ∈ target
  bracket : ∀ v, start v ∈ obstacle ∨
    (score (0,v) ≤ 0 ∧ 0 ≤ score (1,v) ∧ StrictMono (fun t : unitInterval => score (t,v)))

private theorem uniqueZero {V : Type} [TopologicalSpace V] (s : C(unitInterval × V,ℝ))
    (v : V) (h0 : s (0,v) ≤ 0) (h1 : 0 ≤ s (1,v))
    (hs : StrictMono (fun t : unitInterval => s (t,v))) :
    ∃! t : unitInterval, s (t,v) = 0 := by
  have hc : Continuous (fun t : unitInterval => s (t,v)) :=
    s.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨t,ht⟩ := (isPreconnected_range hc).ordConnected.out
    (mem_range_self (0 : unitInterval)) (mem_range_self (1 : unitInterval)) ⟨h0,h1⟩
  exact ⟨t,ht,fun u hu => hs.injective (hu.trans ht.symm)⟩

private def zeroGraph {V : Type} [TopologicalSpace V] (s : C(unitInterval × V,ℝ)) :
    Set (unitInterval × V) := {z | s z = 0}

private def zeroGraphHomeomorph {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V]
    (s : C(unitInterval × V,ℝ)) (h : ∀ v, ∃! t : unitInterval, s (t,v) = 0) :
    zeroGraph s ≃ₜ V := by
  have hs : IsClosed (zeroGraph s) := isClosed_eq s.continuous continuous_const
  letI : CompactSpace (zeroGraph s) := isCompact_iff_compactSpace.mp hs.isCompact
  let f : zeroGraph s → V := fun z => z.val.2
  have hf : Bijective f := by
    constructor
    · intro a b e
      apply Subtype.ext
      have ha : s (a.val.1,b.val.2) = 0 := by
        have he : a.val.2 = b.val.2 := e
        rw [← he]
        exact a.property
      obtain ⟨t,ht,hu⟩ := h b.val.2
      exact Prod.ext ((hu _ ha).trans ((hu _ b.property).symm)) e
    · intro v
      obtain ⟨t,ht,_⟩ := h v
      exact ⟨⟨(t,v),ht⟩,rfl⟩
  exact (continuous_snd.comp continuous_subtype_val).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f hf)

section Exit

variable {W V : Type} [TopologicalSpace W] [TopologicalSpace V] [CompactSpace V] [T2Space V]
    {F : TransportFlow W} {start : V → W} {obstacle target : Set W}
    (B : ClearingBand F start obstacle target) (clear : ∀ v, start v ∉ obstacle)

private def exitGraph : zeroGraph B.score ≃ₜ V :=
  zeroGraphHomeomorph B.score (fun v =>
    let h := (B.bracket v).resolve_left (clear v)
    uniqueZero B.score v h.1 h.2.1 h.2.2)

def ClearingBand.exitClock : C(V,unitInterval) :=
  ⟨fun v => ((exitGraph B clear).symm v).val.1,
    (continuous_fst.comp continuous_subtype_val).comp (exitGraph B clear).symm.continuous⟩

theorem ClearingBand.exit_score (v : V) : B.score (B.exitClock clear v,v) = 0 := by
  let z := (exitGraph B clear).symm v
  have h : z.val.2 = v := (exitGraph B clear).apply_symm_apply v
  change B.score (z.val.1,v) = 0
  rw [← h]
  exact z.property

def ClearingBand.exit : C(V,W) :=
  B.trace.comp ⟨fun v => (B.exitClock clear v,v),(B.exitClock clear).continuous.prodMk continuous_id⟩

theorem ClearingBand.exit_level (v : V) : B.exit clear v ∈ target :=
  B.section_read _ _ (B.exit_score clear v)

/-- The actual duration is the unique section hit inside the supplied signed
window. Subsegments stay in the same original flow domain. -/
def ClearingBand.exit_transport : TransportSegment F start (B.exit clear) where
  time := ⟨fun v => (B.exitClock clear v).val * B.duration v,
    (continuous_subtype_val.comp (B.exitClock clear).continuous).mul B.duration.continuous⟩
  segment := by
    intro t v
    let r := B.exitClock clear v
    let u : unitInterval := ⟨t.val * r.val,
      mul_nonneg t.property.1 r.property.1,
      mul_le_one₀ t.property.2 r.property.1 r.property.2⟩
    change (t.val * (r.val * B.duration v),start v) ∈ F.domain
    rw [← mul_assoc]
    exact B.in_domain u v
  arrive := fun v => B.trace_eq (B.exitClock clear v) v

theorem ClearingBand.no_earlier_section_hit (v : V) (t : unitInterval)
    (ht : t < B.exitClock clear v) : B.score (t,v) < 0 := by
  have hs := (B.bracket v).resolve_left (clear v)
  exact (hs.2.2 ht).trans_le (B.exit_score clear v).le

end Exit
end Poincare4D.R11F.R3
