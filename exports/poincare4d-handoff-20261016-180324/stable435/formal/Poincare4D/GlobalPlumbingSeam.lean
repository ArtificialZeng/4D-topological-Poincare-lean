import Poincare4D.GlobalSelfPlumbing
import Mathlib.Topology.Piecewise

/-!
Actual coordinates crossing each inner gluing seam of the global compact
plumbing quotient. Continuity is proved by closed-piece pasting and
injectivity by the actual quotient collision criterion. No chart or
manifold conclusion is supplied as an input.
-/

noncomputable section

open Set Metric Topology
open DifferentialGeometry.Topology
open Poincare4D.GlobalSelfPlumbing

namespace Poincare4D.GlobalPlumbingSeam

def width : ℝ := 1 / 32

def source : Set Poincare4D.KinkyPlumbing.Ambient :=
  {p | portRadius - width < ‖p.1‖ ∧ ‖p.1‖ < portRadius + width ∧ ‖p.2‖ < normalRadius}

abbrev Source := source
abbrev Tube := Poincare4D.KinkyPlumbing.closedTube normalRadius portRadius

theorem isOpen_source : IsOpen source :=
  (isOpen_lt continuous_const continuous_fst.norm).inter
    ((isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const))

theorem source_base_gt_normal (p : Source) : normalRadius < ‖(p : Poincare4D.KinkyPlumbing.Ambient).1‖ := by
  have h := p.2.1
  norm_num [portRadius, normalRadius, width] at *
  linarith

def lowPiece : Set Source := {p | ‖(p : Poincare4D.KinkyPlumbing.Ambient).1‖ ≤ portRadius}
def highPiece : Set Source := {p | portRadius ≤ ‖(p : Poincare4D.KinkyPlumbing.Ambient).1‖}

theorem isClosed_lowPiece : IsClosed lowPiece :=
  isClosed_le (continuous_fst.comp continuous_subtype_val).norm continuous_const

theorem isClosed_highPiece : IsClosed highPiece :=
  isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val).norm

theorem pieces_cover : lowPiece ∪ highPiece = univ := by
  ext p
  simp only [lowPiece, highPiece, mem_union, mem_ofPred_eq, mem_univ, iff_true]
  exact le_total _ _

def tubeMap (negative b : Bool) (p : Tube) : LocalPatch negative :=
  if b then adjunctionCell
    (Poincare4D.KinkyPlumbing.closedPortInclusion (by norm_num : normalRadius ≤ portRadius))
    (Poincare4D.KinkyPlumbing.closedPortTransition negative (by norm_num)) p
  else adjunctionLower
    (i := Poincare4D.KinkyPlumbing.closedPortInclusion (by norm_num : normalRadius ≤ portRadius))
    (Poincare4D.KinkyPlumbing.closedPortTransition negative (by norm_num)) p

theorem continuous_tubeMap (negative b : Bool) : Continuous (tubeMap negative b) := by
  cases b
  · exact continuous_adjunctionLower _ _
  · exact continuous_adjunctionCell _ _

@[simp] theorem tubeMap_realization (negative b : Bool) (p : Tube) :
    Poincare4D.KinkyPlumbing.closedRealization negative
      (by norm_num : normalRadius ≤ portRadius) (tubeMap negative b p) =
    if b then Poincare4D.KinkyPlumbing.signedSwap negative p else (p : Poincare4D.KinkyPlumbing.Ambient) := by
  cases b <;> rfl

theorem injective_tubeMap (negative b : Bool) : Function.Injective (tubeMap negative b) := by
  intro p q h
  have he := congrArg (Poincare4D.KinkyPlumbing.closedRealization negative
    (by norm_num : normalRadius ≤ portRadius)) h
  rw [tubeMap_realization, tubeMap_realization] at he
  cases b
  · exact Subtype.ext he
  · exact Subtype.ext ((Poincare4D.KinkyPlumbing.signedSwap negative).injective he)

def lowTube (p : lowPiece) : Tube :=
  ⟨(p.1 : Poincare4D.KinkyPlumbing.Ambient), p.2, p.1.2.2.2.le⟩

theorem continuous_lowTube : Continuous lowTube :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

theorem outsideBase_mem (b : Bool) (p : highPiece) :
    GlobalSelfPlumbing.center b + (p.1 : Poincare4D.KinkyPlumbing.Ambient).1 ∈ outsideBase := by
  have hupper := p.1.2.2.1
  have hlower : portRadius ≤ ‖(p.1 : Poincare4D.KinkyPlumbing.Ambient).1‖ := p.2
  have ho : ‖GlobalSelfPlumbing.center b + (p.1 : Poincare4D.KinkyPlumbing.Ambient).1‖ ≤ 3 := by
    have h := norm_add_le (GlobalSelfPlumbing.center b) (p.1 : Poincare4D.KinkyPlumbing.Ambient).1
    rw [norm_center] at h
    norm_num [portRadius, width] at hupper
    linarith
  refine ⟨mem_closedBall_zero_iff.mpr ho, ?_⟩
  have hd (c : Bool) : portRadius ≤
      dist (GlobalSelfPlumbing.center b + (p.1 : Poincare4D.KinkyPlumbing.Ambient).1)
        (GlobalSelfPlumbing.center c) := by
    by_cases hc : c = b
    · subst c
      simpa [dist_eq_norm] using hlower
    · have h := dist_triangle (GlobalSelfPlumbing.center b)
        (GlobalSelfPlumbing.center b + (p.1 : Poincare4D.KinkyPlumbing.Ambient).1)
        (GlobalSelfPlumbing.center c)
      rw [dist_center_of_ne (Ne.symm hc)] at h
      have he : dist (GlobalSelfPlumbing.center b)
          (GlobalSelfPlumbing.center b + (p.1 : Poincare4D.KinkyPlumbing.Ambient).1) =
          ‖(p.1 : Poincare4D.KinkyPlumbing.Ambient).1‖ := by simp [dist_eq_norm]
      rw [he] at h
      norm_num [portRadius, width] at *
      linarith
  rintro (h | h)
  · exact (not_lt_of_ge (hd false)) (by simpa [GlobalSelfPlumbing.center] using h)
  · exact (not_lt_of_ge (hd true)) (by simpa [GlobalSelfPlumbing.center] using h)

def highOutside (b : Bool) (p : highPiece) : Outside :=
  (⟨GlobalSelfPlumbing.center b + (p.1 : Poincare4D.KinkyPlumbing.Ambient).1,
    outsideBase_mem b p⟩,
    ⟨(p.1 : Poincare4D.KinkyPlumbing.Ambient).2, mem_closedBall_zero_iff.mpr p.1.2.2.2.le⟩)

theorem continuous_highOutside (b : Bool) : Continuous (highOutside b) := by
  have hc : Continuous (fun p : highPiece => (p.1 : Poincare4D.KinkyPlumbing.Ambient)) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact ((continuous_const.add (continuous_fst.comp hc)).subtype_mk _).prodMk
    ((continuous_snd.comp hc).subtype_mk _)

def lowMap (negative b : Bool) (p : lowPiece) : Space negative :=
  localInclusion negative (tubeMap negative b (lowTube p))

def highMap (negative b : Bool) (p : highPiece) : Space negative :=
  outsideInclusion negative (highOutside b p)

theorem continuous_lowMap (negative b : Bool) : Continuous (lowMap negative b) :=
  (isClosedEmbedding_localInclusion negative).continuous.comp
    ((continuous_tubeMap negative b).comp continuous_lowTube)

theorem continuous_highMap (negative b : Bool) : Continuous (highMap negative b) :=
  (isClosedEmbedding_outsideInclusion negative).continuous.comp (continuous_highOutside b)

theorem lowMap_eq_highMap (negative b : Bool) (p : Source)
    (hl : p ∈ lowPiece) (hh : p ∈ highPiece) :
    lowMap negative b ⟨p, hl⟩ = highMap negative b ⟨p, hh⟩ := by
  have hn : ‖(p : Poincare4D.KinkyPlumbing.Ambient).1‖ = portRadius := le_antisymm hl hh
  let a : Ports := (b, ⟨(p : Poincare4D.KinkyPlumbing.Ambient).1, mem_sphere_zero_iff_norm.mpr hn⟩,
    ⟨(p : Poincare4D.KinkyPlumbing.Ambient).2, mem_closedBall_zero_iff.mpr p.2.2.2.le⟩)
  have hlow : localPorts negative a = tubeMap negative b (lowTube ⟨p, hl⟩) := by cases b <;> rfl
  have hhigh : outsidePorts a = highOutside b ⟨p, hh⟩ := rfl
  have h := innerPort_coherence negative a
  rw [hlow, hhigh] at h
  exact h

def seamMap (negative b : Bool) (p : Source) : Space negative := by
  classical
  exact if h : p ∈ lowPiece then lowMap negative b ⟨p, h⟩
    else highMap negative b ⟨p, by
      change ¬ ‖(p : Poincare4D.KinkyPlumbing.Ambient).1‖ ≤ portRadius at h
      exact (lt_of_not_ge h).le⟩

theorem seamMap_low (negative b : Bool) (p : lowPiece) :
    seamMap negative b p.1 = lowMap negative b p := by simp [seamMap, p.2]

theorem seamMap_high (negative b : Bool) (p : highPiece) :
    seamMap negative b p.1 = highMap negative b p := by
  classical
  by_cases h : p.1 ∈ lowPiece
  · rw [seamMap, dite_eq_left h]
    exact lowMap_eq_highMap negative b p.1 h p.2
  · simp [seamMap, h]

theorem continuous_seamMap (negative b : Bool) : Continuous (seamMap negative b) := by
  have hl : ContinuousOn (seamMap negative b) lowPiece := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_lowMap negative b).congr (fun p => (seamMap_low negative b p).symm)
  have hh : ContinuousOn (seamMap negative b) highPiece := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_highMap negative b).congr (fun p => (seamMap_high negative b p).symm)
  rw [← continuousOn_univ, ← pieces_cover]
  exact hl.union_of_isClosed hh isClosed_lowPiece isClosed_highPiece

@[simp] theorem localPorts_realization (negative : Bool) (a : Ports) :
    Poincare4D.KinkyPlumbing.closedRealization negative
      (by norm_num : normalRadius ≤ portRadius) (localPorts negative a) =
    if a.1 then Poincare4D.KinkyPlumbing.signedSwap negative ((a.2.1 : Plane), (a.2.2 : Plane))
      else ((a.2.1 : Plane), (a.2.2 : Plane)) := by
  rcases a with ⟨b, z, w⟩
  cases b <;> rfl

/-- A near-outer tube point can meet a global gluing port only on its own
marked side, with the exact same base and normal coordinates. -/
theorem tubeMap_eq_port (negative b : Bool) (p : Tube) (a : Ports)
    (hp : normalRadius < ‖(p : Poincare4D.KinkyPlumbing.Ambient).1‖)
    (h : tubeMap negative b p = localPorts negative a) :
    a.1 = b ∧ (p : Poincare4D.KinkyPlumbing.Ambient) =
      ((a.2.1 : Plane), (a.2.2 : Plane)) := by
  have he := congrArg (Poincare4D.KinkyPlumbing.closedRealization negative
    (by norm_num : normalRadius ≤ portRadius)) h
  rw [tubeMap_realization, localPorts_realization] at he
  rcases a with ⟨c, z, w⟩
  cases b <;> cases c
  · exact ⟨rfl, he⟩
  · have hn := congrArg (fun q : Poincare4D.KinkyPlumbing.Ambient => ‖q.1‖) he
    have hw := mem_closedBall_zero_iff.mp w.2
    simp only [ite_true, Poincare4D.KinkyPlumbing.signedSwap_apply,
      Poincare4D.KinkyPlumbing.norm_planeTwist] at hn
    exact (not_le_of_gt hp (hn.le.trans hw)).elim
  · have hn := congrArg (fun q : Poincare4D.KinkyPlumbing.Ambient => ‖q.2‖) he
    have hw := mem_closedBall_zero_iff.mp w.2
    simp only [ite_true, Poincare4D.KinkyPlumbing.signedSwap_apply,
      Poincare4D.KinkyPlumbing.norm_planeTwist] at hn
    exact (not_le_of_gt hp (hn.le.trans hw)).elim
  · exact ⟨rfl, (Poincare4D.KinkyPlumbing.signedSwap negative).injective he⟩

theorem injective_lowMap (negative b : Bool) : Function.Injective (lowMap negative b) := by
  intro p q h
  have he := injective_tubeMap negative b
    ((isClosedEmbedding_localInclusion negative).injective h)
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun x : Tube => (x : Poincare4D.KinkyPlumbing.Ambient)) he

theorem injective_highMap (negative b : Bool) : Function.Injective (highMap negative b) := by
  intro p q h
  have he := (isClosedEmbedding_outsideInclusion negative).injective h
  have hb := congrArg (fun x : Outside => (x.1 : Plane)) he
  have hw := congrArg (fun x : Outside => (x.2 : Plane)) he
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext (add_left_cancel hb) hw

theorem lowMap_eq_highMap_imp (negative b : Bool) (p : lowPiece) (q : highPiece)
    (h : lowMap negative b p = highMap negative b q) : p.1 = q.1 := by
  obtain ⟨a, ha, hq⟩ :=
    (adjunction_cell_eq_lower_iff (localPorts negative) outsidePorts injective_outsidePorts
      (tubeMap negative b (lowTube p)) (highOutside b q)).mp h
  obtain ⟨hb, hp⟩ := tubeMap_eq_port negative b (lowTube p) a
    (source_base_gt_normal p.1) ha.symm
  have hz := congrArg (fun x : Outside => (x.1 : Plane)) hq
  have hw := congrArg (fun x : Outside => (x.2 : Plane)) hq
  change GlobalSelfPlumbing.center a.1 + (a.2.1 : Plane) =
    GlobalSelfPlumbing.center b + (q.1 : Poincare4D.KinkyPlumbing.Ambient).1 at hz
  rw [hb] at hz
  apply Subtype.ext
  exact hp.trans (Prod.ext (add_left_cancel hz) hw)

theorem not_low_mem_high {p : Source} (hp : p ∉ lowPiece) : p ∈ highPiece := by
  change ¬ ‖(p : Poincare4D.KinkyPlumbing.Ambient).1‖ ≤ portRadius at hp
  exact (lt_of_not_ge hp).le

theorem injective_seamMap (negative b : Bool) : Function.Injective (seamMap negative b) := by
  intro p q h
  by_cases hp : p ∈ lowPiece <;> by_cases hq : q ∈ lowPiece
  · rw [seamMap_low negative b ⟨p, hp⟩, seamMap_low negative b ⟨q, hq⟩] at h
    exact congrArg Subtype.val (injective_lowMap negative b h)
  · rw [seamMap_low negative b ⟨p, hp⟩,
      seamMap_high negative b ⟨q, not_low_mem_high hq⟩] at h
    exact lowMap_eq_highMap_imp negative b _ _ h
  · rw [seamMap_high negative b ⟨p, not_low_mem_high hp⟩,
      seamMap_low negative b ⟨q, hq⟩] at h
    exact (lowMap_eq_highMap_imp negative b _ _ h.symm).symm
  · rw [seamMap_high negative b ⟨p, not_low_mem_high hp⟩,
      seamMap_high negative b ⟨q, not_low_mem_high hq⟩] at h
    exact congrArg Subtype.val (injective_highMap negative b h)

def portSource (p : Torus) (hp : ‖(p.2 : Plane)‖ < normalRadius) : Source :=
  ⟨((p.1 : Plane), (p.2 : Plane)), by
    change portRadius - width < ‖(p.1 : Plane)‖ ∧
      ‖(p.1 : Plane)‖ < portRadius + width ∧ ‖(p.2 : Plane)‖ < normalRadius
    rw [mem_sphere_zero_iff_norm.mp p.1.2]
    exact ⟨by norm_num [portRadius, width], by norm_num [portRadius, width], hp⟩⟩

/-- Every actual port point with interior normal coordinate is represented
at the central seam of this chart, in its original marked coordinates. -/
theorem seamMap_port (negative b : Bool) (p : Torus)
    (hp : ‖(p.2 : Plane)‖ < normalRadius) :
    seamMap negative b (portSource p hp) = localInclusion negative (localPorts negative (b, p)) := by
  have hl : portSource p hp ∈ lowPiece := (mem_sphere_zero_iff_norm.mp p.1.2).le
  rw [seamMap_low negative b ⟨portSource p hp, hl⟩]
  cases b <;> rfl

theorem seamMap_port_outside (negative b : Bool) (p : Torus)
    (hp : ‖(p.2 : Plane)‖ < normalRadius) :
    seamMap negative b (portSource p hp) = outsideInclusion negative (outsidePort b p) := by
  rw [seamMap_port]
  exact innerPort_coherence negative (b, p)

theorem localPort_mem_range_seamMap (negative b : Bool) (p : Torus)
    (hp : ‖(p.2 : Plane)‖ < normalRadius) :
    localInclusion negative (localPorts negative (b, p)) ∈ range (seamMap negative b) :=
  ⟨portSource p hp, seamMap_port negative b p hp⟩

theorem outsidePort_mem_range_seamMap (negative b : Bool) (p : Torus)
    (hp : ‖(p.2 : Plane)‖ < normalRadius) :
    outsideInclusion negative (outsidePort b p) ∈ range (seamMap negative b) :=
  ⟨portSource p hp, seamMap_port_outside negative b p hp⟩

end Poincare4D.GlobalPlumbingSeam
