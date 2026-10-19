import Poincare4D.GlobalPlumbingBoundaryDefs
import Mathlib.Topology.Piecewise

/-!
Actual coordinates crossing each inner gluing seam of the boundary of the global
compact plumbing quotient, with normal coordinate on its boundary circle. Continuity is proved by closed-piece pasting and
injectivity by the actual quotient collision criterion. No chart or
manifold conclusion is supplied as an input.
-/

noncomputable section

open Set Metric Topology
open DifferentialGeometry.Topology
open Poincare4D.GlobalSelfPlumbing

namespace Poincare4D.GlobalPlumbingBoundarySeam

def width : ℝ := 1 / 32

def source : Set Poincare4D.KinkyPlumbing.Ambient :=
  {p | portRadius - width < ‖p.1‖ ∧ ‖p.1‖ < portRadius + width ∧ ‖p.2‖ = normalRadius}

abbrev Source := source
abbrev Tube := Poincare4D.KinkyPlumbing.closedTube normalRadius portRadius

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

def portSource (p : Torus) (hp : ‖(p.2 : Plane)‖ = normalRadius) : Source :=
  ⟨((p.1 : Plane), (p.2 : Plane)), by
    change portRadius - width < ‖(p.1 : Plane)‖ ∧
      ‖(p.1 : Plane)‖ < portRadius + width ∧ ‖(p.2 : Plane)‖ = normalRadius
    rw [mem_sphere_zero_iff_norm.mp p.1.2]
    exact ⟨by norm_num [portRadius, width], by norm_num [portRadius, width], hp⟩⟩

/-- Every actual port point with boundary normal coordinate is represented
at the central seam of this chart, in its original marked coordinates. -/
theorem seamMap_port (negative b : Bool) (p : Torus)
    (hp : ‖(p.2 : Plane)‖ = normalRadius) :
    seamMap negative b (portSource p hp) = localInclusion negative (localPorts negative (b, p)) := by
  have hl : portSource p hp ∈ lowPiece := (mem_sphere_zero_iff_norm.mp p.1.2).le
  rw [seamMap_low negative b ⟨portSource p hp, hl⟩]
  cases b <;> rfl

theorem seamMap_port_outside (negative b : Bool) (p : Torus)
    (hp : ‖(p.2 : Plane)‖ = normalRadius) :
    seamMap negative b (portSource p hp) = outsideInclusion negative (outsidePort b p) := by
  rw [seamMap_port]
  exact innerPort_coherence negative (b, p)

theorem localPort_mem_range_seamMap (negative b : Bool) (p : Torus)
    (hp : ‖(p.2 : Plane)‖ = normalRadius) :
    localInclusion negative (localPorts negative (b, p)) ∈ range (seamMap negative b) :=
  ⟨portSource p hp, seamMap_port negative b p hp⟩

theorem outsidePort_mem_range_seamMap (negative b : Bool) (p : Torus)
    (hp : ‖(p.2 : Plane)‖ = normalRadius) :
    outsideInclusion negative (outsidePort b p) ∈ range (seamMap negative b) :=
  ⟨portSource p hp, seamMap_port_outside negative b p hp⟩


private def undoSwap (negative b : Bool) :
    KinkyPlumbing.Ambient ≃L[ℝ] KinkyPlumbing.Ambient :=
  if b then KinkyPlumbing.signedSwap negative else ContinuousLinearEquiv.refl ℝ _

private def localCoords (negative b : Bool) (q : LocalPatch negative) :
    KinkyPlumbing.Ambient :=
  undoSwap negative b (KinkyPlumbing.closedRealization negative
    (by norm_num : normalRadius ≤ portRadius) q)

private def outsideCoords (b : Bool) (q : Outside) : KinkyPlumbing.Ambient :=
  ((q.1 : Plane) - GlobalSelfPlumbing.center b, (q.2 : Plane))

private theorem continuous_localCoords (negative b : Bool) :
    Continuous (localCoords negative b) :=
  (undoSwap negative b).continuous.comp
    (continuous_subtype_val.comp
      (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num)).continuous)

private theorem continuous_outsideCoords (b : Bool) : Continuous (outsideCoords b) :=
  ((continuous_subtype_val.comp continuous_fst).sub continuous_const).prodMk
    (continuous_subtype_val.comp continuous_snd)

private theorem injective_localCoords (negative b : Bool) :
    Function.Injective (localCoords negative b) :=
  (undoSwap negative b).injective.comp
    (Subtype.val_injective.comp
      (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num)).injective)

private theorem localCoords_tubeMap (negative b : Bool) (p : Tube) :
    localCoords negative b (tubeMap negative b p) = (p : KinkyPlumbing.Ambient) := by
  unfold localCoords
  rw [tubeMap_realization]
  cases b
  · rfl
  · exact KinkyPlumbing.signedSwap_involutive negative p

private theorem localCoords_same_port (negative b : Bool) (p : Torus) :
    localCoords negative b (localPorts negative (b, p)) =
      ((p.1 : Plane), (p.2 : Plane)) := by
  unfold localCoords
  rw [localPorts_realization]
  cases b
  · rfl
  · exact KinkyPlumbing.signedSwap_involutive negative _

private theorem outsideCoords_same_port (b : Bool) (p : Torus) :
    outsideCoords b (outsidePorts (b, p)) = ((p.1 : Plane), (p.2 : Plane)) := by
  simp [outsideCoords, outsidePorts, outsidePort]

private theorem outsideCoords_highOutside (b : Bool) (p : highPiece) :
    outsideCoords b (highOutside b p) = (p.1 : KinkyPlumbing.Ambient) := by
  simp [outsideCoords, highOutside]

private theorem localCoords_first_le (negative b : Bool) (q : LocalPatch negative) :
    ‖(localCoords negative b q).1‖ ≤ portRadius := by
  have h := (KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius) q).2
  change (‖(KinkyPlumbing.closedRealization negative (by norm_num) q).1‖ ≤ portRadius ∧
    ‖(KinkyPlumbing.closedRealization negative (by norm_num) q).2‖ ≤ normalRadius) ∨
    (‖(KinkyPlumbing.closedRealization negative (by norm_num) q).1‖ ≤ normalRadius ∧
    ‖(KinkyPlumbing.closedRealization negative (by norm_num) q).2‖ ≤ portRadius) at h
  have hR : normalRadius ≤ portRadius := by norm_num
  cases b
  · exact h.elim And.left (fun h => h.1.trans hR)
  · change ‖(KinkyPlumbing.signedSwap negative _).1‖ ≤ portRadius
    rw [KinkyPlumbing.signedSwap_apply, KinkyPlumbing.norm_planeTwist]
    exact h.elim (fun h => h.2.trans hR) And.right

private theorem outsideCoords_first_ge (b : Bool) (q : Outside) :
    portRadius ≤ ‖(outsideCoords b q).1‖ := by
  by_contra h
  have hlt : ‖(q.1 : Plane) - GlobalSelfPlumbing.center b‖ < portRadius := lt_of_not_ge h
  have hnot := q.1.2.2
  apply hnot
  cases b
  · exact Or.inl (by simpa [GlobalSelfPlumbing.center, mem_ball, dist_eq_norm] using hlt)
  · exact Or.inr (by simpa [GlobalSelfPlumbing.center, mem_ball, dist_eq_norm] using hlt)

private theorem localCoords_port_index (negative b : Bool) (a : Ports)
    (h : localCoords negative b (localPorts negative a) ∈ source) : a.1 = b := by
  have hgt := source_base_gt_normal ⟨_, h⟩
  rcases a with ⟨c, z, w⟩
  have hw : ‖(w : Plane)‖ ≤ normalRadius := mem_closedBall_zero_iff.mp w.2
  cases b <;> cases c
  · rfl
  · have he : ‖(localCoords negative false (localPorts negative (true, z, w))).1‖ =
        ‖(w : Plane)‖ := by
      simp [localCoords, undoSwap,
        KinkyPlumbing.signedSwap_apply, KinkyPlumbing.norm_planeTwist]
    exact (not_le_of_gt hgt (he.le.trans hw)).elim
  · have he : ‖(localCoords negative true (localPorts negative (false, z, w))).1‖ =
        ‖(w : Plane)‖ := by
      simp [localCoords, undoSwap,
        KinkyPlumbing.signedSwap_apply, KinkyPlumbing.norm_planeTwist]
    exact (not_le_of_gt hgt (he.le.trans hw)).elim
  · rfl

private theorem outsideCoords_port_index (b : Bool) (a : Ports)
    (h : outsideCoords b (outsidePorts a) ∈ source) : a.1 = b := by
  by_contra hne
  have ht := dist_triangle (GlobalSelfPlumbing.center b)
    (GlobalSelfPlumbing.center a.1 + (a.2.1 : Plane)) (GlobalSelfPlumbing.center a.1)
  rw [dist_center_of_ne (Ne.symm hne)] at ht
  have he : dist (GlobalSelfPlumbing.center a.1 + (a.2.1 : Plane))
      (GlobalSelfPlumbing.center a.1) = portRadius := by
    simp [dist_eq_norm, mem_sphere_zero_iff_norm.mp a.2.1.2]
  rw [he, dist_comm (GlobalSelfPlumbing.center b), dist_eq_norm] at ht
  have hu : ‖GlobalSelfPlumbing.center a.1 + (a.2.1 : Plane) - GlobalSelfPlumbing.center b‖ <
      portRadius + width := h.2.1
  norm_num [portRadius, width] at ht hu
  linarith

private theorem port_coords_agree (negative b : Bool) (a : Ports) (ha : a.1 = b) :
    localCoords negative b (localPorts negative a) = outsideCoords b (outsidePorts a) := by
  rcases a with ⟨c, p⟩
  change c = b at ha
  subst c
  rw [localCoords_same_port, outsideCoords_same_port]

private theorem local_reconstruction (negative b : Bool) (q : LocalPatch negative)
    (hq : localCoords negative b q ∈ source) :
    seamMap negative b ⟨localCoords negative b q, hq⟩ = localInclusion negative q := by
  let p : lowPiece := ⟨⟨localCoords negative b q, hq⟩, localCoords_first_le negative b q⟩
  have he : tubeMap negative b (lowTube p) = q := by
    apply injective_localCoords negative b
    rw [localCoords_tubeMap]
    rfl
  rw [seamMap_low negative b p]
  change localInclusion negative (tubeMap negative b (lowTube p)) = _
  rw [he]

private theorem outside_reconstruction (negative b : Bool) (q : Outside)
    (hq : outsideCoords b q ∈ source) :
    seamMap negative b ⟨outsideCoords b q, hq⟩ = outsideInclusion negative q := by
  let p : highPiece := ⟨⟨outsideCoords b q, hq⟩, outsideCoords_first_ge b q⟩
  have he : highOutside b p = q := by
    apply Prod.ext
    · apply Subtype.ext
      simp [highOutside, p, outsideCoords]
    · rfl
  rw [seamMap_high negative b p]
  change outsideInclusion negative (highOutside b p) = _
  rw [he]

private theorem local_coordinate_recovery (negative b : Bool) (q : LocalPatch negative)
    (p : Source) (h : localInclusion negative q = seamMap negative b p) :
    localCoords negative b q = (p : KinkyPlumbing.Ambient) := by
  by_cases hp : p ∈ lowPiece
  · rw [seamMap_low negative b ⟨p, hp⟩] at h
    have he := (isClosedEmbedding_localInclusion negative).injective h
    change q = tubeMap negative b (lowTube ⟨p, hp⟩) at he
    rw [he, localCoords_tubeMap]
    rfl
  · rw [seamMap_high negative b ⟨p, not_low_mem_high hp⟩] at h
    obtain ⟨a, ha, ho⟩ := (adjunction_cell_eq_lower_iff (localPorts negative)
      outsidePorts injective_outsidePorts q (highOutside b ⟨p, not_low_mem_high hp⟩)).mp h
    have he : outsideCoords b (outsidePorts a) = (p : KinkyPlumbing.Ambient) := by
      rw [ho, outsideCoords_highOutside]
    have hab := outsideCoords_port_index b a (by rw [he]; exact p.2)
    rw [← ha, port_coords_agree negative b a hab, he]

private theorem outside_coordinate_recovery (negative b : Bool) (q : Outside)
    (p : Source) (h : outsideInclusion negative q = seamMap negative b p) :
    outsideCoords b q = (p : KinkyPlumbing.Ambient) := by
  by_cases hp : p ∈ lowPiece
  · rw [seamMap_low negative b ⟨p, hp⟩] at h
    obtain ⟨a, ha, ho⟩ := (adjunction_cell_eq_lower_iff (localPorts negative)
      outsidePorts injective_outsidePorts (tubeMap negative b (lowTube ⟨p, hp⟩)) q).mp h.symm
    have he : localCoords negative b (localPorts negative a) = (p : KinkyPlumbing.Ambient) := by
      rw [ha, localCoords_tubeMap]
      rfl
    have hab := localCoords_port_index negative b a (by rw [he]; exact p.2)
    rw [← ho, ← port_coords_agree negative b a hab, he]
  · rw [seamMap_high negative b ⟨p, not_low_mem_high hp⟩] at h
    have he := (isClosedEmbedding_outsideInclusion negative).injective h
    change q = highOutside b ⟨p, not_low_mem_high hp⟩ at he
    rw [he, outsideCoords_highOutside]

private theorem preimage_local (negative b : Bool) (V : Set Source) :
    localInclusion negative ⁻¹' (seamMap negative b '' V) =
      localCoords negative b ⁻¹' (Subtype.val '' V) := by
  ext q
  constructor
  · rintro ⟨p, hp, he⟩
    exact ⟨p, hp, (local_coordinate_recovery negative b q p he.symm).symm⟩
  · rintro ⟨p, hp, he⟩
    have hq : localCoords negative b q ∈ source := he ▸ p.2
    have hre := local_reconstruction negative b q hq
    have hpq : (⟨localCoords negative b q, hq⟩ : Source) = p := Subtype.ext he.symm
    rw [hpq] at hre
    exact ⟨p, hp, hre⟩

private theorem preimage_outside (negative b : Bool) (V : Set Source) :
    outsideInclusion negative ⁻¹' (seamMap negative b '' V) =
      outsideCoords b ⁻¹' (Subtype.val '' V) := by
  ext q
  constructor
  · rintro ⟨p, hp, he⟩
    exact ⟨p, hp, (outside_coordinate_recovery negative b q p he.symm).symm⟩
  · rintro ⟨p, hp, he⟩
    have hq : outsideCoords b q ∈ source := he ▸ p.2
    have hre := outside_reconstruction negative b q hq
    have hpq : (⟨outsideCoords b q, hq⟩ : Source) = p := Subtype.ext he.symm
    rw [hpq] at hre
    exact ⟨p, hp, hre⟩


open GlobalPlumbingBoundaryDefs

def baseAnnulus : Set Plane :=
  {z | portRadius - width < ‖z‖ ∧ ‖z‖ < portRadius + width}

theorem isOpen_baseAnnulus : IsOpen baseAnnulus :=
  (isOpen_lt continuous_const continuous_id.norm).inter
    (isOpen_lt continuous_id.norm continuous_const)

/-- The actual seam source is an open planar annulus times the normal circle. -/
def sourceHomeomorph : Source ≃ₜ baseAnnulus × sphere (0 : Plane) normalRadius where
  toFun p := (⟨(p : KinkyPlumbing.Ambient).1, p.2.1, p.2.2.1⟩,
    ⟨(p : KinkyPlumbing.Ambient).2, mem_sphere_zero_iff_norm.mpr p.2.2.2⟩)
  invFun p := ⟨((p.1 : Plane), (p.2 : Plane)), p.1.2.1, p.1.2.2,
    mem_sphere_zero_iff_norm.mp p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

theorem seamMap_mem_boundary (negative b : Bool) (p : Source) :
    seamMap negative b p ∈ boundarySet negative := by
  by_cases hp : p ∈ lowPiece
  · rw [seamMap_low negative b ⟨p, hp⟩]
    apply (GlobalPlumbingBoundaryDefs.localInclusion_mem_iff negative _).mpr
    change ¬ (_ < normalRadius ∨ _ < normalRadius)
    rw [tubeMap_realization]
    have hbase := source_base_gt_normal p
    have hnormal := p.2.2.2
    cases b
    · exact not_or_intro (not_lt_of_ge hbase.le) (not_lt_of_ge hnormal.ge)
    · simp only [ite_true, KinkyPlumbing.signedSwap_apply,
        KinkyPlumbing.norm_planeTwist]
      exact not_or_intro (not_lt_of_ge hnormal.ge) (not_lt_of_ge hbase.le)
  · rw [seamMap_high negative b ⟨p, not_low_mem_high hp⟩]
    apply (GlobalPlumbingBoundaryDefs.outsideInclusion_mem_iff negative _).mpr
    intro hgood
    exact (not_lt_of_ge p.2.2.2.ge) hgood.2

def boundarySeamMap (negative b : Bool) : Source → BoundarySpace negative :=
  fun p => ⟨seamMap negative b p, seamMap_mem_boundary negative b p⟩

theorem continuous_boundarySeamMap (negative b : Bool) :
    Continuous (boundarySeamMap negative b) :=
  (continuous_seamMap negative b).subtype_mk _

theorem injective_boundarySeamMap (negative b : Bool) :
    Function.Injective (boundarySeamMap negative b) := by
  intro p q h
  exact injective_seamMap negative b (congrArg Subtype.val h)

private theorem source_normal_of_local_boundary (negative b : Bool)
    (q : localBoundary negative)
    (ha : (localCoords negative b q).1 ∈ baseAnnulus) :
    localCoords negative b q ∈ source := by
  refine ⟨ha.1, ha.2, ?_⟩
  have hbase : normalRadius < ‖(localCoords negative b q).1‖ := by
    have h := ha.1
    norm_num [portRadius, normalRadius, width] at *
    linarith
  have hcross := (KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius) q.1).2
  have hnot := q.2
  change ¬ (_ < normalRadius ∨ _ < normalRadius) at hnot
  have hlo1 := le_of_not_gt (fun h => hnot (Or.inl h))
  have hlo2 := le_of_not_gt (fun h => hnot (Or.inr h))
  cases b
  · change ‖(KinkyPlumbing.closedRealization negative (by norm_num) q.1).2‖ = normalRadius
    change normalRadius < ‖(KinkyPlumbing.closedRealization negative (by norm_num) q.1).1‖ at hbase
    apply le_antisymm _ hlo2
    exact hcross.elim And.right (fun h => (not_le_of_gt hbase h.1).elim)
  · change ‖(KinkyPlumbing.signedSwap negative _).2‖ = normalRadius
    rw [KinkyPlumbing.signedSwap_apply, KinkyPlumbing.norm_planeTwist]
    change normalRadius < ‖(KinkyPlumbing.signedSwap negative _).1‖ at hbase
    rw [KinkyPlumbing.signedSwap_apply, KinkyPlumbing.norm_planeTwist] at hbase
    apply le_antisymm _ hlo1
    exact hcross.elim (fun h => (not_le_of_gt hbase h.2).elim) And.left

private theorem source_normal_of_outside_boundary (b : Bool) (q : outsideBoundary)
    (ha : (outsideCoords b q).1 ∈ baseAnnulus) : outsideCoords b q ∈ source := by
  refine ⟨ha.1, ha.2, ?_⟩
  apply le_antisymm (mem_closedBall_zero_iff.mp q.1.2.2)
  apply le_of_not_gt
  intro hn
  apply q.2
  refine ⟨?_, hn⟩
  have h := norm_add_le (GlobalSelfPlumbing.center b) ((q.1.1 : Plane) - GlobalSelfPlumbing.center b)
  have he : GlobalSelfPlumbing.center b + ((q.1.1 : Plane) - GlobalSelfPlumbing.center b) =
      (q.1.1 : Plane) := by abel
  rw [he, norm_center] at h
  have hu := ha.2
  change ‖(q.1.1 : Plane) - GlobalSelfPlumbing.center b‖ < portRadius + width at hu
  norm_num [portRadius, width] at hu
  linarith

private theorem preimage_boundary_local (negative b : Bool) (O : Set KinkyPlumbing.Ambient) :
    localBoundaryInclusion negative ⁻¹'
      (boundarySeamMap negative b '' (Subtype.val ⁻¹' O)) =
    (fun q : localBoundary negative => localCoords negative b q.1) ⁻¹'
      (O ∩ Prod.fst ⁻¹' baseAnnulus) := by
  ext q
  constructor
  · rintro ⟨p, hp, he⟩
    have hc := local_coordinate_recovery negative b q.1 p (congrArg Subtype.val he).symm
    change localCoords negative b q.1 ∈ O ∧ (localCoords negative b q.1).1 ∈ baseAnnulus
    rw [hc]
    exact ⟨hp, p.2.1, p.2.2.1⟩
  · rintro ⟨hO, ha⟩
    have hs := source_normal_of_local_boundary negative b q ha
    let p : Source := ⟨localCoords negative b q.1, hs⟩
    refine ⟨p, hO, ?_⟩
    apply Subtype.ext
    exact local_reconstruction negative b q.1 hs

private theorem preimage_boundary_outside (negative b : Bool) (O : Set KinkyPlumbing.Ambient) :
    outsideBoundaryInclusion negative ⁻¹'
      (boundarySeamMap negative b '' (Subtype.val ⁻¹' O)) =
    (fun q : outsideBoundary => outsideCoords b q.1) ⁻¹'
      (O ∩ Prod.fst ⁻¹' baseAnnulus) := by
  ext q
  constructor
  · rintro ⟨p, hp, he⟩
    have hc := outside_coordinate_recovery negative b q.1 p (congrArg Subtype.val he).symm
    change outsideCoords b q.1 ∈ O ∧ (outsideCoords b q.1).1 ∈ baseAnnulus
    rw [hc]
    exact ⟨hp, p.2.1, p.2.2.1⟩
  · rintro ⟨hO, ha⟩
    have hs := source_normal_of_outside_boundary b q ha
    let p : Source := ⟨outsideCoords b q.1, hs⟩
    refine ⟨p, hO, ?_⟩
    apply Subtype.ext
    exact outside_reconstruction negative b q.1 hs

/-- Openness is relative to the actual boundary.  The normal equality is
forced by boundary membership near the relevant marked port. -/
theorem isOpenMap_boundarySeamMap (negative b : Bool) : IsOpenMap (boundarySeamMap negative b) := by
  intro V hV
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp hV
  have hW : IsOpen (O ∩ Prod.fst ⁻¹' baseAnnulus) :=
    hO.inter (isOpen_baseAnnulus.preimage continuous_fst)
  apply (isQuotientMap_boundaryMk negative).isCoinducing.isOpen_preimage.mp
  apply isOpen_sum_iff.mpr
  change IsOpen (localBoundaryInclusion negative ⁻¹' (boundarySeamMap negative b '' _)) ∧
    IsOpen (outsideBoundaryInclusion negative ⁻¹' (boundarySeamMap negative b '' _))
  rw [preimage_boundary_local, preimage_boundary_outside]
  exact ⟨hW.preimage ((continuous_localCoords negative b).comp continuous_subtype_val),
    hW.preimage ((continuous_outsideCoords b).comp continuous_subtype_val)⟩

/-- The actual three-dimensional seam source embeds openly in the actual
boundary, with no boundary-manifold or attaching-framing hypothesis. -/
theorem isOpenEmbedding_boundarySeamMap (negative b : Bool) :
    IsOpenEmbedding (boundarySeamMap negative b) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_boundarySeamMap negative b)
    (injective_boundarySeamMap negative b) (isOpenMap_boundarySeamMap negative b)


/-- The same actual boundary chart in product annulus-circle coordinates. -/
def boundarySeamChart (negative b : Bool) :
    baseAnnulus × sphere (0 : Plane) normalRadius → BoundarySpace negative :=
  boundarySeamMap negative b ∘ sourceHomeomorph.symm

theorem isOpenEmbedding_boundarySeamChart (negative b : Bool) :
    IsOpenEmbedding (boundarySeamChart negative b) :=
  (isOpenEmbedding_boundarySeamMap negative b).comp sourceHomeomorph.symm.isOpenEmbedding

theorem boundarySeamMap_low_val (negative b : Bool) (p : lowPiece) :
    (boundarySeamMap negative b p.1 : Space negative) =
      localInclusion negative (tubeMap negative b (lowTube p)) :=
  seamMap_low negative b p

theorem boundarySeamMap_high_val (negative b : Bool) (p : highPiece) :
    (boundarySeamMap negative b p.1 : Space negative) =
      outsideInclusion negative (highOutside b p) :=
  seamMap_high negative b p

theorem localPort_mem_range_boundarySeamMap (negative b : Bool) (p : Torus)
    (hp : ‖(p.2 : Plane)‖ = normalRadius) (x : BoundarySpace negative)
    (hx : (x : Space negative) = localInclusion negative (localPorts negative (b, p))) :
    x ∈ range (boundarySeamMap negative b) :=
  ⟨portSource p hp, Subtype.ext ((seamMap_port negative b p hp).trans hx.symm)⟩

theorem outsidePort_mem_range_boundarySeamMap (negative b : Bool) (p : Torus)
    (hp : ‖(p.2 : Plane)‖ = normalRadius) (x : BoundarySpace negative)
    (hx : (x : Space negative) = outsideInclusion negative (outsidePort b p)) :
    x ∈ range (boundarySeamMap negative b) :=
  ⟨portSource p hp, Subtype.ext ((seamMap_port_outside negative b p hp).trans hx.symm)⟩

end Poincare4D.GlobalPlumbingBoundarySeam
