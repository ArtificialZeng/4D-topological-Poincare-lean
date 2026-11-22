import R11FExitPatchR3

noncomputable section

namespace Poincare4D.R11F.R3

open Set Filter Topology TopologicalSpace
open scoped ContinuousMap unitInterval

variable {W V : Type} [TopologicalSpace W] [TopologicalSpace V] [T2Space V]
  {G : BeltWorld W V} {start : V → W} {obs level : Set W} {sgn height : ℝ}
  {s : V} (A : ExitPatch G start obs level sgn height s) (clear : ∀ v, start v ∉ obs)

def ExitPatch.shortened (p : unitInterval × A.carrier) : unitInterval × A.carrier :=
  (⟨p.1.val * (A.clock clear p.2).val,
      mul_nonneg p.1.property.1 (A.clock clear p.2).property.1,
      (mul_le_mul_of_nonneg_right p.1.property.2 (A.clock clear p.2).property.1).trans
        (by simpa only [one_mul] using (A.clock clear p.2).property.2)⟩,p.2)

theorem ExitPatch.shortened_continuous : Continuous (A.shortened clear) := by
  exact (((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp ((A.clock clear).continuous.comp continuous_snd))).subtype_mk _).prodMk
    continuous_snd

theorem ExitPatch.shortened_trace (p : unitInterval × A.carrier) :
    A.band.trace (A.shortened clear p) =
      G.flow.map (p.1.val * A.time clear p.2) (start p.2.val) := by
  rw [show A.band.trace (A.shortened clear p) = A.band.trace
      ((A.shortened clear p).1,(A.shortened clear p).2) from rfl,A.band.trace_eq]
  change G.flow.map ((p.1.val * (A.clock clear p.2).val) * A.band.duration p.2) (start p.2.val) = _
  rw [mul_assoc]
  rfl

variable (patch : ∀ s, ExitPatch G start obs level sgn height s)

theorem gluedExitClock_cut (v : V) :
    sgn * (G.height (G.flow.map (gluedExitClock clear patch v) (start v)) - height) = 0 :=
  (patch v).cut clear ⟨v,interior_subset (patch v).near⟩

theorem gluedExitClock_pos (initial_neg : ∀ v, sgn * (G.height (G.flow.map 0 (start v)) - height) < 0)
    (v : V) : 0 < sgn * gluedExitClock clear patch v := by
  let A := patch v
  let x : A.carrier := ⟨v,interior_subset A.near⟩
  have hne : A.clock clear x ≠ 0 := by
    intro he
    have hc := A.band.exit_score (fun y => clear y.val) x
    change A.band.score (A.clock clear x,x) = 0 at hc
    rw [he,A.score_read,A.band.trace_eq] at hc
    change sgn * (G.height (G.flow.map ((0 : unitInterval).val * A.band.duration x)
      (start v)) - height) = 0 at hc
    have hz := initial_neg v
    simp only [show (0 : unitInterval).val = 0 from rfl,zero_mul] at hc
    exact hz.ne hc
  have hpos : 0 < (A.clock clear x).val := by
    refine lt_of_le_of_ne (A.clock clear x).property.1 ?_
    exact fun he => hne (Subtype.ext he.symm)
  change 0 < sgn * ((A.clock clear x).val * A.band.duration x)
  rw [show sgn * ((A.clock clear x).val * A.band.duration x) =
    (A.clock clear x).val * (sgn * A.band.duration x) by ring]
  exact mul_pos hpos (A.direction x)

theorem gluedExit_trace_zero_read (t : unitInterval) (v : V)
    (h : sgn * (G.height (G.flow.map (t.val * gluedExitClock clear patch v) (start v)) - height) = 0) :
    G.flow.map (t.val * gluedExitClock clear patch v) (start v) ∈ level := by
  let A := patch v
  let x : A.carrier := ⟨v,interior_subset A.near⟩
  let p := A.shortened clear (t,x)
  have ht : A.band.trace p = G.flow.map (t.val * gluedExitClock clear patch v) (start v) := by
    rw [show gluedExitClock clear patch v = A.time clear x from gluedExitClock_onPatch A clear patch x]
    exact A.shortened_trace clear (t,x)
  have hz : A.band.score p = 0 := by
    rw [show A.band.score p = sgn * (G.height (A.band.trace p) - height) from A.score_read p.1 p.2,ht]
    exact h
  exact ht ▸ A.band.section_read p.1 p.2 hz

/-- Height continuity along the assembled trace follows by locally
reparametrizing each patch's exact continuous score. -/
theorem gluedExit_height_continuous :
    Continuous (fun p : unitInterval × V =>
      G.height (G.flow.map (p.1.val * gluedExitClock clear patch p.2) (start p.2))) := by
  let f := fun p : unitInterval × V =>
    G.height (G.flow.map (p.1.val * gluedExitClock clear patch p.2) (start p.2))
  apply continuous_iff_continuousAt.mpr
  intro u
  let A := patch u.2
  let S : Set (unitInterval × V) := Prod.snd ⁻¹' A.carrier
  have hne : sgn ≠ 0 := left_ne_zero_of_mul (A.direction ⟨u.2,interior_subset A.near⟩).ne'
  have hc : ContinuousOn f S := by
    rw [continuousOn_iff_continuous_domRestrict]
    let g : S → unitInterval × A.carrier := fun v => (v.val.1,⟨v.val.2,v.property⟩)
    have hg : Continuous g := (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    have hn : Continuous (fun v : S => A.band.score (A.shortened clear (g v)) / sgn + height) :=
      ((A.band.score.continuous.comp ((A.shortened_continuous clear).comp hg)).div_const sgn).add
        continuous_const
    apply hn.congr
    intro v
    let x := A.shortened clear (g v)
    change A.band.score x / sgn + height = f v.val
    rw [show A.band.score x = sgn * (G.height (A.band.trace x) - height) from A.score_read x.1 x.2]
    have hh := A.shortened_trace clear (g v)
    change A.band.trace x = G.flow.map (v.val.1.val * A.time clear (g v).2) (start v.val.2) at hh
    rw [← show gluedExitClock clear patch v.val.2 = A.time clear (g v).2 from
      gluedExitClock_onPatch A clear patch (g v).2] at hh
    rw [hh]
    change sgn * (f v.val - height) / sgn + height = f v.val
    field_simp
    ring
  have hS : S ∈ 𝓝 u := continuous_snd.continuousAt.tendsto (mem_interior_iff_mem_nhds.mp A.near)
  have hx : u.2 ∈ A.carrier := interior_subset A.near
  exact (hc u hx).continuousAt hS

end Poincare4D.R11F.R3
