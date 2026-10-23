import ClosedNormalSeamTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualClosedNormalSeamProof
open Set Metric Topology Function
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualClosedNormalSeamNext

section Basic

theorem base_gt_normal (p : ClosedSource) : normalRadius < ‖(p : Ambient).1‖ := by
  have h := p.2.1
  norm_num [portRadius, normalRadius, GlobalPlumbingSeam.width] at *
  linarith

theorem normal_le (p : ClosedSource) : ‖(p : Ambient).2‖ ≤ normalRadius := p.2.2.2

theorem isClosed_lowPiece : IsClosed lowPiece :=
  isClosed_le (continuous_fst.comp continuous_subtype_val).norm continuous_const

theorem isClosed_highPiece : IsClosed highPiece :=
  isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val).norm

theorem pieces_cover : lowPiece ∪ highPiece = univ := by
  ext p
  simp only [lowPiece, highPiece, mem_union, mem_setOf_eq, mem_univ, iff_true]
  exact le_total _ _

theorem continuous_lowTube : Continuous lowTube :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

theorem continuous_highOutside (b : Bool) : Continuous (highOutside b) := by
  have hc : Continuous (fun p : highPiece => (p.1 : Ambient)) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact ((continuous_const.add (continuous_fst.comp hc)).subtype_mk _).prodMk
    ((continuous_snd.comp hc).subtype_mk _)

def lowMap (negative b : Bool) (p : lowPiece) : Space negative :=
  localInclusion negative (GlobalPlumbingSeam.tubeMap negative b (lowTube p))

def highMap (negative b : Bool) (p : highPiece) : Space negative :=
  outsideInclusion negative (highOutside b p)

theorem continuous_lowMap (negative b : Bool) : Continuous (lowMap negative b) :=
  (isClosedEmbedding_localInclusion negative).continuous.comp
    ((GlobalPlumbingSeam.continuous_tubeMap negative b).comp continuous_lowTube)

theorem continuous_highMap (negative b : Bool) : Continuous (highMap negative b) :=
  (isClosedEmbedding_outsideInclusion negative).continuous.comp (continuous_highOutside b)

theorem lowMap_eq_highMap (negative b : Bool) (p : ClosedSource) (hl : p ∈ lowPiece) (hh : p ∈ highPiece) :
    lowMap negative b ⟨p, hl⟩ = highMap negative b ⟨p, hh⟩ := by
  have hn : ‖(p : Ambient).1‖ = portRadius := le_antisymm hl hh
  let a : Ports := (b, ⟨(p : Ambient).1, mem_sphere_zero_iff_norm.mpr hn⟩,
    ⟨(p : Ambient).2, mem_closedBall_zero_iff.mpr (normal_le p)⟩)
  have hlow : localPorts negative a = GlobalPlumbingSeam.tubeMap negative b (lowTube ⟨p, hl⟩) := by cases b <;> rfl
  have hhigh : outsidePorts a = highOutside b ⟨p, hh⟩ := rfl
  have h := innerPort_coherence negative a
  rw [hlow, hhigh] at h
  exact h

theorem closedSeamMap_low (negative b : Bool) (p : lowPiece) :
    closedSeamMap negative b p.1 = lowMap negative b p := by
  rw [closedSeamMap, dif_pos p.2]
  rfl

theorem closedSeamMap_high (negative b : Bool) (p : highPiece) :
    closedSeamMap negative b p.1 = highMap negative b p := by
  by_cases h : p.1 ∈ lowPiece
  · rw [closedSeamMap_low negative b ⟨p.1, h⟩]
    exact lowMap_eq_highMap negative b p.1 h p.2
  · rw [closedSeamMap, dif_neg h]
    rfl

theorem continuous_closedSeamMap (negative b : Bool) : Continuous (closedSeamMap negative b) := by
  have hl : ContinuousOn (closedSeamMap negative b) lowPiece := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_lowMap negative b).congr (fun p => (closedSeamMap_low negative b p).symm)
  have hh : ContinuousOn (closedSeamMap negative b) highPiece := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_highMap negative b).congr (fun p => (closedSeamMap_high negative b p).symm)
  rw [← continuousOn_univ, ← pieces_cover]
  exact hl.union_of_isClosed hh isClosed_lowPiece isClosed_highPiece

theorem injective_lowMap (negative b : Bool) : Injective (lowMap negative b) := by
  intro p q h
  have he := GlobalPlumbingSeam.injective_tubeMap negative b ((isClosedEmbedding_localInclusion negative).injective h)
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun x : GlobalPlumbingSeam.Tube => (x : Ambient)) he

theorem injective_highMap (negative b : Bool) : Injective (highMap negative b) := by
  intro p q h
  have he := (isClosedEmbedding_outsideInclusion negative).injective h
  have hb := congrArg (fun x : Outside => (x.1 : Plane)) he
  have hw := congrArg (fun x : Outside => (x.2 : Plane)) he
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext (add_left_cancel hb) hw

theorem lowMap_eq_highMap_imp (negative b : Bool) (p : lowPiece) (q : highPiece)
    (h : lowMap negative b p = highMap negative b q) : p.1 = q.1 := by
  obtain ⟨a, ha, hq⟩ := (adjunction_cell_eq_lower_iff (localPorts negative) outsidePorts injective_outsidePorts
    (GlobalPlumbingSeam.tubeMap negative b (lowTube p)) (highOutside b q)).mp h
  obtain ⟨hb, hp⟩ := GlobalPlumbingSeam.tubeMap_eq_port negative b (lowTube p) a (base_gt_normal p.1) ha.symm
  have hz := congrArg (fun x : Outside => (x.1 : Plane)) hq
  have hw := congrArg (fun x : Outside => (x.2 : Plane)) hq
  change GlobalSelfPlumbing.center a.1 + (a.2.1 : Plane) = GlobalSelfPlumbing.center b + (q.1 : Ambient).1 at hz
  rw [hb] at hz
  apply Subtype.ext
  exact hp.trans (Prod.ext (add_left_cancel hz) hw)

theorem injective_closedSeamMap (negative b : Bool) : Injective (closedSeamMap negative b) := by
  intro p q h
  by_cases hp : p ∈ lowPiece <;> by_cases hq : q ∈ lowPiece
  · rw [closedSeamMap_low negative b ⟨p, hp⟩, closedSeamMap_low negative b ⟨q, hq⟩] at h
    exact congrArg Subtype.val (injective_lowMap negative b h)
  · rw [closedSeamMap_low negative b ⟨p, hp⟩, closedSeamMap_high negative b ⟨q, not_low_mem_high hq⟩] at h
    exact lowMap_eq_highMap_imp negative b _ _ h
  · rw [closedSeamMap_high negative b ⟨p, not_low_mem_high hp⟩, closedSeamMap_low negative b ⟨q, hq⟩] at h
    exact (lowMap_eq_highMap_imp negative b _ _ h.symm).symm
  · rw [closedSeamMap_high negative b ⟨p, not_low_mem_high hp⟩,
      closedSeamMap_high negative b ⟨q, not_low_mem_high hq⟩] at h
    exact congrArg Subtype.val (injective_highMap negative b h)

end Basic

section Laws

/-- The low tube point is on the original local boundary iff its normal coordinate is on the rim. -/
theorem lowTube_mem_localBoundary_iff (negative b : Bool) (p : lowPiece) :
    GlobalPlumbingSeam.tubeMap negative b (lowTube p) ∈ GlobalPlumbingBoundaryDefs.localBoundary negative ↔
      ‖(p.1 : Ambient).2‖ = normalRadius := by
  have hw := normal_le p.1
  have hz := base_gt_normal p.1
  change ¬ (_ < normalRadius ∨ _ < normalRadius) ↔ _
  rw [GlobalPlumbingSeam.tubeMap_realization]
  cases b
  · change ¬ (‖(p.1 : Ambient).1‖ < normalRadius ∨ ‖(p.1 : Ambient).2‖ < normalRadius) ↔ _
    constructor
    · intro h
      exact le_antisymm hw (not_lt.mp fun h' => h (Or.inr h'))
    · rintro h (h1 | h2) <;> linarith
  · simp only [↓reduceIte, KinkyPlumbing.signedSwap_apply, KinkyPlumbing.norm_planeTwist]
    change ¬ (‖(p.1 : Ambient).2‖ < normalRadius ∨ ‖(p.1 : Ambient).1‖ < normalRadius) ↔ _
    constructor
    · intro h
      exact le_antisymm hw (not_lt.mp fun h' => h (Or.inl h'))
    · rintro h (h1 | h2) <;> linarith

theorem highBase_norm_lt (b : Bool) (p : highPiece) :
    ‖GlobalSelfPlumbing.center b + (p.1 : Ambient).1‖ ≤ 1 + portRadius + GlobalPlumbingSeam.width := by
  have h := norm_add_le (GlobalSelfPlumbing.center b) (p.1 : Ambient).1
  rw [norm_center] at h
  have hu := p.1.2.2.1
  linarith

theorem closedSeamMap_mem_boundary_iff (negative b : Bool) (p : ClosedSource) :
    closedSeamMap negative b p ∈ GlobalPlumbingBoundaryDefs.boundarySet negative ↔
      ‖(p : Ambient).2‖ = normalRadius := by
  by_cases hp : p ∈ lowPiece
  · rw [closedSeamMap_low negative b ⟨p, hp⟩, lowMap, GlobalPlumbingBoundaryDefs.localInclusion_mem_iff]
    exact lowTube_mem_localBoundary_iff negative b ⟨p, hp⟩
  · rw [closedSeamMap_high negative b ⟨p, not_low_mem_high hp⟩, highMap,
      GlobalPlumbingBoundaryDefs.outsideInclusion_mem_iff]
    have hbase := highBase_norm_lt b ⟨p, not_low_mem_high hp⟩
    have hw := normal_le p
    change ¬ (‖GlobalSelfPlumbing.center b + (p : Ambient).1‖ < 3 ∧ ‖(p : Ambient).2‖ < normalRadius) ↔ _
    norm_num [portRadius, GlobalPlumbingSeam.width] at hbase
    constructor
    · intro h
      exact le_antisymm hw (not_lt.mp fun h' => h ⟨by linarith, h'⟩)
    · rintro h ⟨_, h2⟩
      linarith

/-- The original port point `(z,w)`, with `‖z‖ = R` and the WHOLE closed normal disk, is a source point. -/
def portPoint (p : Torus) : ClosedSource :=
  ⟨((p.1 : Plane), (p.2 : Plane)), by
    have hz := mem_sphere_zero_iff_norm.mp p.1.2
    refine ⟨?_, ?_, mem_closedBall_zero_iff.mp p.2.2⟩
    · change portRadius - GlobalPlumbingSeam.width < ‖(p.1 : Plane)‖
      rw [hz]; norm_num [portRadius, GlobalPlumbingSeam.width]
    · change ‖(p.1 : Plane)‖ < portRadius + GlobalPlumbingSeam.width
      rw [hz]; norm_num [portRadius, GlobalPlumbingSeam.width]⟩

theorem portPoint_low (p : Torus) : portPoint p ∈ lowPiece := (mem_sphere_zero_iff_norm.mp p.1.2).le

theorem closedSeamMap_port (negative b : Bool) (p : Torus) :
    closedSeamMap negative b (portPoint p) = localInclusion negative (localPorts negative (b, p)) := by
  rw [closedSeamMap_low negative b ⟨portPoint p, portPoint_low p⟩]
  cases b <;> rfl

theorem closedSeamMap_port_outside (negative b : Bool) (p : Torus) :
    closedSeamMap negative b (portPoint p) = outsideInclusion negative (outsidePort b p) := by
  rw [closedSeamMap_port]
  exact innerPort_coherence negative (b, p)

theorem strict_mem (s : GlobalPlumbingSeam.Source) : (s : Ambient) ∈ closedSource :=
  ⟨s.2.1, s.2.2.1, s.2.2.2.le⟩

theorem closedSeamMap_strict (negative b : Bool) (s : GlobalPlumbingSeam.Source) :
    closedSeamMap negative b ⟨s, strict_mem s⟩ = GlobalPlumbingSeam.seamMap negative b s := by
  by_cases hp : ‖(s : Ambient).1‖ ≤ portRadius
  · rw [closedSeamMap_low negative b ⟨⟨s, strict_mem s⟩, hp⟩, GlobalPlumbingSeam.seamMap_low negative b ⟨s, hp⟩]
    rfl
  · have hh : portRadius ≤ ‖(s : Ambient).1‖ := (lt_of_not_ge hp).le
    rw [closedSeamMap_high negative b ⟨⟨s, strict_mem s⟩, hh⟩, GlobalPlumbingSeam.seamMap_high negative b ⟨s, hh⟩]
    rfl

theorem boundary_mem (s : GlobalPlumbingBoundarySeam.Source) : (s : Ambient) ∈ closedSource :=
  ⟨s.2.1, s.2.2.1, s.2.2.2.le⟩

theorem closedSeamMap_boundary (negative b : Bool) (s : GlobalPlumbingBoundarySeam.Source) :
    closedSeamMap negative b ⟨s, boundary_mem s⟩ = GlobalPlumbingBoundarySeam.seamMap negative b s := by
  by_cases hp : ‖(s : Ambient).1‖ ≤ portRadius
  · rw [closedSeamMap_low negative b ⟨⟨s, boundary_mem s⟩, hp⟩,
      GlobalPlumbingBoundarySeam.seamMap_low negative b ⟨s, hp⟩]
    rfl
  · have hh : portRadius ≤ ‖(s : Ambient).1‖ := (lt_of_not_ge hp).le
    rw [closedSeamMap_high negative b ⟨⟨s, boundary_mem s⟩, hh⟩,
      GlobalPlumbingBoundarySeam.seamMap_high negative b ⟨s, hh⟩]
    rfl

end Laws
end Poincare4D.ActualClosedNormalSeamProof
