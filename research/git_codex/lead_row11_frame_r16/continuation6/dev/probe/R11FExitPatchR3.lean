import R11FUniversalFrameR3

noncomputable section

namespace Poincare4D.R11F.R3

open Set Filter Topology TopologicalSpace
open scoped ContinuousMap unitInterval

variable {W V : Type} [TopologicalSpace W] [TopologicalSpace V] [T2Space V]
  {G : BeltWorld W V} {start : V → W} {obs level : Set W} {sgn height : ℝ}

/-- A continuous signed window only on a compact neighborhood of one
starting point. All charts use the same height and read the same cut. -/
structure ExitPatch (G : BeltWorld W V) (start : V → W)
    (obs level : Set W) (sgn height : ℝ) (s : V) where
  carrier : Set V
  compact : IsCompact carrier
  near : s ∈ interior carrier
  band : ClearingBand G.flow (fun x : carrier => start x.val) obs level
  direction : ∀ x, 0 < sgn * band.duration x
  score_read : ∀ t x, band.score (t,x) = sgn * (G.height (band.trace (t,x)) - height)

variable {s s' : V} (A : ExitPatch G start obs level sgn height s)
  (B : ExitPatch G start obs level sgn height s') (clear : ∀ v, start v ∉ obs)

instance (priority := low) ExitPatch.compactCarrier :
    CompactSpace A.carrier := isCompact_iff_compactSpace.mp A.compact

def ExitPatch.clock : C(A.carrier,unitInterval) :=
  A.band.exitClock (fun x => clear x.val)

def ExitPatch.time : C(A.carrier,ℝ) :=
  ⟨fun x => (A.clock clear x).val * A.band.duration x,
    (continuous_subtype_val.comp (A.clock clear).continuous).mul A.band.duration.continuous⟩

theorem ExitPatch.cut (x : A.carrier) :
    sgn * (G.height (G.flow.map (A.time clear x) (start x.val)) - height) = 0 := by
  have h := A.band.exit_score (fun v => clear v.val) x
  rw [A.score_read,A.band.trace_eq] at h
  exact h

theorem ExitPatch.time_nonneg (x : A.carrier) : 0 ≤ sgn * A.time clear x := by
  change 0 ≤ sgn * ((A.clock clear x).val * A.band.duration x)
  calc
    0 ≤ (A.clock clear x).val * (sgn * A.band.duration x) :=
      mul_nonneg (A.clock clear x).property.1 (A.direction x).le
    _ = _ := by ring

theorem ExitPatch.time_le_duration (x : A.carrier) :
    sgn * A.time clear x ≤ sgn * A.band.duration x := by
  change sgn * ((A.clock clear x).val * A.band.duration x) ≤ _
  calc
    _ = (A.clock clear x).val * (sgn * A.band.duration x) := by ring
    _ ≤ 1 * (sgn * A.band.duration x) :=
      mul_le_mul_of_nonneg_right (A.clock clear x).property.2 (A.direction x).le
    _ = _ := one_mul _

private theorem ExitPatch.time_eq_of_le (v : V) (ha : v ∈ A.carrier) (hb : v ∈ B.carrier)
    (h : sgn * A.time clear ⟨v,ha⟩ ≤ sgn * B.time clear ⟨v,hb⟩) :
    A.time clear ⟨v,ha⟩ = B.time clear ⟨v,hb⟩ := by
  let x : A.carrier := ⟨v,ha⟩
  let y : B.carrier := ⟨v,hb⟩
  let q := A.time clear x / B.band.duration y
  have hdur := B.direction y
  have hnz : B.band.duration y ≠ 0 := right_ne_zero_of_mul hdur.ne'
  have hprod : q * B.band.duration y = A.time clear x := div_mul_cancel₀ _ hnz
  have hor : q * (sgn * B.band.duration y) = sgn * A.time clear x := by
    calc
      _ = sgn * (q * B.band.duration y) := by ring
      _ = _ := congrArg (sgn * ·) hprod
  have hq0' : 0 * (sgn * B.band.duration y) ≤ q * (sgn * B.band.duration y) := by
    rw [zero_mul,hor]
    exact A.time_nonneg clear x
  have hq1' : q * (sgn * B.band.duration y) ≤ 1 * (sgn * B.band.duration y) := by
    rw [one_mul,hor]
    exact h.trans (B.time_le_duration clear y)
  have hq0 := le_of_mul_le_mul_right hq0' hdur
  have hq1 := le_of_mul_le_mul_right hq1' hdur
  let u : unitInterval := ⟨q,hq0,hq1⟩
  have hu : B.band.score (u,y) = 0 := by
    rw [B.score_read,B.band.trace_eq]
    change sgn * (G.height (G.flow.map (q * B.band.duration y) (start v)) - height) = 0
    rw [hprod]
    exact A.cut clear x
  have hc := B.band.exit_score (fun w => clear w.val) y
  have hm := ((B.band.bracket y).resolve_left (clear y.val)).2.2
  have he : u = B.clock clear y := hm.injective (hu.trans hc.symm)
  change A.time clear x = (B.clock clear y).val * B.band.duration y
  rw [← he]
  exact hprod.symm

theorem ExitPatch.time_eq (v : V) (ha : v ∈ A.carrier) (hb : v ∈ B.carrier) :
    A.time clear ⟨v,ha⟩ = B.time clear ⟨v,hb⟩ := by
  rcases le_total (sgn * A.time clear ⟨v,ha⟩) (sgn * B.time clear ⟨v,hb⟩) with h | h
  · exact A.time_eq_of_le B clear v ha hb h
  · exact (B.time_eq_of_le A clear v hb ha h).symm

variable (patch : ∀ s, ExitPatch G start obs level sgn height s)

private def clockFn (s : V) : ℝ := (patch s).time clear ⟨s,interior_subset (patch s).near⟩

theorem clockFn_onPatch (x : A.carrier) :
    clockFn clear patch x.val = A.time clear x := by
  exact (patch x.val).time_eq A clear x.val
    (interior_subset (patch x.val).near) x.property

/-- The local cut times glue using the unique cut on the longer of the
two signed windows. No globally selected overrun time is an input. -/
def gluedExitClock : C(V,ℝ) := by
  refine ⟨clockFn clear patch,continuous_iff_continuousAt.mpr ?_⟩
  intro s
  let A := patch s
  have hc : ContinuousOn (clockFn clear patch) A.carrier := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply (A.time clear).continuous.congr
    intro x
    exact (clockFn_onPatch A clear patch x).symm
  have hs : A.carrier ∈ 𝓝 s := mem_interior_iff_mem_nhds.mp A.near
  exact (hc s (interior_subset A.near)).continuousAt hs

theorem gluedExitClock_onPatch (x : A.carrier) :
    gluedExitClock clear patch x.val = A.time clear x := clockFn_onPatch A clear patch x

def gluedExitBelt : C(V,W) := by
  let f := fun s => G.flow.map (gluedExitClock clear patch s) (start s)
  refine ⟨f,continuous_iff_continuousAt.mpr ?_⟩
  intro s
  let A := patch s
  have hc : ContinuousOn f A.carrier := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply (A.band.exit (fun x => clear x.val)).continuous.congr
    intro x
    change _ = G.flow.map (gluedExitClock clear patch x.val) (start x.val)
    rw [gluedExitClock_onPatch A clear patch x]
    exact (A.band.exit_transport (fun x => clear x.val)).arrive x
  exact (hc s (interior_subset A.near)).continuousAt (mem_interior_iff_mem_nhds.mp A.near)

def gluedExitTransport : TransportSegment G.flow start (gluedExitBelt clear patch) where
  time := gluedExitClock clear patch
  segment t s := by
    let A := patch s
    let x : A.carrier := ⟨s,interior_subset A.near⟩
    rw [show gluedExitClock clear patch s = A.time clear x from gluedExitClock_onPatch A clear patch x]
    exact (A.band.exit_transport (fun x => clear x.val)).segment t x
  arrive _ := rfl

theorem gluedExitBelt_level :
    range (gluedExitBelt clear patch) ⊆ level := by
  rintro _ ⟨s,rfl⟩
  let A := patch s
  let x : A.carrier := ⟨s,interior_subset A.near⟩
  change G.flow.map (gluedExitClock clear patch s) (start s) ∈ level
  rw [show gluedExitClock clear patch s = A.time clear x from gluedExitClock_onPatch A clear patch x]
  have hx := (A.band.exit_transport (fun y => clear y.val)).arrive x
  change _ = G.flow.map (A.time clear x) (start s) at hx
  rw [← hx]
  exact A.band.exit_level (fun y => clear y.val) x

end Poincare4D.R11F.R3
