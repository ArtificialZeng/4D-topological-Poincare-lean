import Submission.P4D.Port436
import Submission.P4D.Poincare4D.KinkyPlumbing
import Submission.P4D.DifferentialGeometry.Topology.Manifold.Attachment.AdjunctionSeparation
import Mathlib.Topology.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

noncomputable section

/-!
# A compact global self-plumbing space with a retained outer marking

The two actual local plumbing tubes are attached to the two inner boundary
circles of one planar disk with two holes, times the normal disk.  All maps
and compact Hausdorff gluing proofs are constructed.  This raw compact
marked space is not yet asserted to be a rounded smooth four-manifold or to
have the global zero framing of a kinky-handle attaching region.
-/

noncomputable section

open Set Metric Topology
open DifferentialGeometry.Topology

namespace Poincare4D.GlobalSelfPlumbing

abbrev Plane := Poincare4D.KinkyPlumbing.Plane
abbrev Ambient := Poincare4D.KinkyPlumbing.Ambient
abbrev portRadius : ℝ := 1 / 4
abbrev normalRadius : ℝ := 1 / 8

def center (b : Bool) : Plane := if b then -1 else 1

@[simp] theorem norm_center (b : Bool) : ‖center b‖ = 1 := by
  cases b <;> norm_num [center]

theorem dist_center_of_ne {b c : Bool} (h : b ≠ c) : dist (center b) (center c) = 2 := by
  cases b <;> cases c <;> norm_num [center, dist_eq_norm] at *

/-- One connected outside base, before filling either hole. -/
def outsideBase : Set Plane :=
  closedBall 0 3 \ (ball 1 portRadius ∪ ball (-1) portRadius)

theorem isCompact_outsideBase : IsCompact outsideBase :=
  (isCompact_closedBall _ _).diff (isOpen_ball.union isOpen_ball)

instance : CompactSpace outsideBase := isCompact_iff_compactSpace.mp isCompact_outsideBase

abbrev Outside := outsideBase × closedBall (0 : Plane) normalRadius
abbrev Torus := sphere (0 : Plane) portRadius × closedBall (0 : Plane) normalRadius
abbrev Ports := Bool × Torus

theorem innerPort_mem_outsideBase (b : Bool) (z : sphere (0 : Plane) portRadius) :
    center b + (z : Plane) ∈ outsideBase := by
  have hz : ‖(z : Plane)‖ = portRadius := mem_sphere_zero_iff_norm.mp z.2
  have houter : ‖center b + (z : Plane)‖ ≤ 3 := by
    have h := norm_add_le (center b) (z : Plane)
    rw [norm_center, hz] at h
    norm_num [portRadius] at h ⊢
    linarith
  have hdist (c : Bool) : portRadius ≤ dist (center b + (z : Plane)) (center c) := by
    by_cases hc : c = b
    · subst c
      simp [dist_eq_norm, hz]
    · have hcent := dist_center_of_ne (Ne.symm hc)
      have htriangle := dist_triangle (center b) (center b + (z : Plane)) (center c)
      have hfirst : dist (center b) (center b + (z : Plane)) = portRadius := by
        simp [dist_eq_norm]
      rw [hcent, hfirst] at htriangle
      norm_num [portRadius] at htriangle ⊢
      linarith
  refine ⟨mem_closedBall_zero_iff.mpr houter, ?_⟩
  rintro (h | h)
  · exact (not_lt_of_ge (hdist false)) (by simpa [center] using h)
  · exact (not_lt_of_ge (hdist true)) (by simpa [center] using h)

/-- The actual two inner boundary solid-torus embeddings into the outside piece. -/
def outsidePort (b : Bool) : Torus → Outside :=
  fun p => (⟨center b + (p.1 : Plane), innerPort_mem_outsideBase b p.1⟩, p.2)

theorem continuous_outsidePort (b : Bool) : Continuous (outsidePort b) :=
  ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
    continuous_snd

def outsidePorts : Ports → Outside := fun p => outsidePort p.1 p.2

theorem continuous_outsidePorts : Continuous outsidePorts :=
  continuous_prod_of_discrete_left.mpr continuous_outsidePort

private theorem inner_centers_injective {b c : Bool}
    {z w : sphere (0 : Plane) portRadius}
    (h : center b + (z : Plane) = center c + (w : Plane)) : b = c ∧ z = w := by
  have hb : b = c := by
    by_contra hbc
    have ht := dist_triangle (center b) (center b + (z : Plane)) (center c)
    have hleft : dist (center b) (center b + (z : Plane)) = portRadius := by
      simp [dist_eq_norm]
    have hright : dist (center b + (z : Plane)) (center c) = portRadius := by
      rw [h]
      simp [dist_eq_norm]
    rw [dist_center_of_ne hbc, hleft, hright] at ht
    norm_num [portRadius] at ht
  subst c
  exact ⟨rfl, Subtype.ext (add_left_cancel h)⟩

theorem injective_outsidePorts : Function.Injective outsidePorts := by
  rintro ⟨b, z, v⟩ ⟨c, w, t⟩ h
  have hp : center b + (z : Plane) = center c + (w : Plane) :=
    congrArg (fun p : Outside => (p.1 : Plane)) h
  obtain ⟨rfl, rfl⟩ := inner_centers_injective hp
  have hv : v = t := congrArg Prod.snd h
  subst t
  rfl

theorem isClosedEmbedding_outsidePorts : IsClosedEmbedding outsidePorts :=
  continuous_outsidePorts.isClosedEmbedding injective_outsidePorts

abbrev LocalPatch (negative : Bool) :=
  Poincare4D.KinkyPlumbing.ClosedPlumbing negative (by norm_num : normalRadius ≤ portRadius)

instance (negative : Bool) : T2Space (LocalPatch negative) :=
  Poincare4D.KinkyPlumbing.t2Space_closedPlumbing negative (by norm_num)

instance (negative : Bool) : CompactSpace (LocalPatch negative) := by
  let : CompactSpace (Poincare4D.KinkyPlumbing.closedCrossSet normalRadius portRadius) :=
    isCompact_iff_compactSpace.mp ((Poincare4D.KinkyPlumbing.isCompact_closedTube _ _).union (Poincare4D.KinkyPlumbing.isCompact_closedTube _ _))
  exact (Poincare4D.KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)).symm.compactSpace

def leftOuter (negative : Bool) : Torus → LocalPatch negative :=
  Poincare4D.KinkyPlumbing.outerSolidTorus (by norm_num) negative

def rightOuter (negative : Bool) : Torus → LocalPatch negative :=
  fun p => adjunctionCell (Poincare4D.KinkyPlumbing.closedPortInclusion (by norm_num : normalRadius ≤ portRadius))
    (Poincare4D.KinkyPlumbing.closedPortTransition negative (by norm_num))
    ⟨((p.1 : Plane), (p.2 : Plane)),
      ⟨(mem_sphere_zero_iff_norm.mp p.1.2).le, mem_closedBall_zero_iff.mp p.2.2⟩⟩

theorem continuous_leftOuter (negative : Bool) : Continuous (leftOuter negative) :=
  (Poincare4D.KinkyPlumbing.isClosedEmbedding_outerSolidTorus (by norm_num) negative).continuous

theorem continuous_rightOuter (negative : Bool) : Continuous (rightOuter negative) :=
  (continuous_adjunctionCell _ _).comp
    (((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _)

@[simp] theorem realization_rightOuter (negative : Bool) (p : Torus) :
    Poincare4D.KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      (rightOuter negative p) = Poincare4D.KinkyPlumbing.signedSwap negative ((p.1 : Plane), (p.2 : Plane)) := rfl

theorem injective_rightOuter (negative : Bool) : Function.Injective (rightOuter negative) := by
  intro p q h
  have he := (Poincare4D.KinkyPlumbing.signedSwap negative).injective
    (congrArg (Poincare4D.KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)) h)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))

theorem isClosedEmbedding_rightOuter (negative : Bool) : IsClosedEmbedding (rightOuter negative) :=
  (continuous_rightOuter negative).isClosedEmbedding (injective_rightOuter negative)

theorem disjoint_outer (negative : Bool) : Disjoint (range (leftOuter negative)) (range (rightOuter negative)) := by
  rw [disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  apply disjoint_left.mp (Poincare4D.KinkyPlumbing.outerSolidTorus_disjoint_right
    (by norm_num : normalRadius < portRadius) negative) (mem_range_self p)
  exact ⟨_, hq⟩

def localPorts (negative : Bool) : Ports → LocalPatch negative :=
  fun p => if p.1 then rightOuter negative p.2 else leftOuter negative p.2

theorem continuous_localPorts (negative : Bool) : Continuous (localPorts negative) := by
  apply continuous_prod_of_discrete_left.mpr
  intro b
  cases b
  · exact continuous_leftOuter negative
  · exact continuous_rightOuter negative

theorem injective_localPorts (negative : Bool) : Function.Injective (localPorts negative) := by
  rintro ⟨b, p⟩ ⟨c, q⟩ h
  cases b <;> cases c
  · exact Prod.ext rfl ((Poincare4D.KinkyPlumbing.isClosedEmbedding_outerSolidTorus (by norm_num) negative).injective h)
  · exact (disjoint_left.mp (disjoint_outer negative) (mem_range_self p) ⟨q, h.symm⟩).elim
  · exact (disjoint_left.mp (disjoint_outer negative) (mem_range_self q) ⟨p, h⟩).elim
  · exact Prod.ext rfl (injective_rightOuter negative h)

theorem isClosedEmbedding_localPorts (negative : Bool) : IsClosedEmbedding (localPorts negative) :=
  (continuous_localPorts negative).isClosedEmbedding (injective_localPorts negative)

/-- The two inner boundary solid tori of a single outside disk bundle are
glued back to the two genuine local plumbing pieces. -/
abbrev Space (negative : Bool) := AdjunctionSpace (localPorts negative) outsidePorts

instance (negative : Bool) : T2Space (Space negative) :=
  Manifold.Attachment.adjunction_t2Space (localPorts negative) outsidePorts
    (injective_localPorts negative) injective_outsidePorts
    (continuous_localPorts negative) continuous_outsidePorts

instance (negative : Bool) : CompactSpace (Space negative) :=
  (isQuotientMap_adjunctionMk (localPorts negative) outsidePorts).surjective.compactSpace
    (continuous_adjunctionMk (localPorts negative) outsidePorts)

def localInclusion (negative : Bool) : LocalPatch negative → Space negative :=
  adjunctionCell (localPorts negative) outsidePorts

def outsideInclusion (negative : Bool) : Outside → Space negative :=
  adjunctionLower (i := localPorts negative) outsidePorts

theorem isClosedEmbedding_localInclusion (negative : Bool) : IsClosedEmbedding (localInclusion negative) :=
  Manifold.Attachment.isClosedEmbedding_adjunctionCell (localPorts negative) outsidePorts
    (injective_localPorts negative) injective_outsidePorts
    (continuous_localPorts negative) continuous_outsidePorts

theorem isClosedEmbedding_outsideInclusion (negative : Bool) : IsClosedEmbedding (outsideInclusion negative) :=
  Manifold.Attachment.isClosedEmbedding_adjunctionLower (localPorts negative) outsidePorts
    (injective_localPorts negative) injective_outsidePorts
    (continuous_localPorts negative) continuous_outsidePorts

theorem innerPort_coherence (negative : Bool) (p : Ports) :
    localInclusion negative (localPorts negative p) =
      outsideInclusion negative (outsidePorts p) :=
  adjunction_coherence (localPorts negative) outsidePorts p

/-- No point on the actual radius-three outer boundary belongs to either
deleted inner disk. -/
theorem outerCircle_mem_outsideBase (z : sphere (0 : Plane) 3) : (z : Plane) ∈ outsideBase := by
  have hz : ‖(z : Plane)‖ = 3 := mem_sphere_zero_iff_norm.mp z.2
  refine ⟨mem_closedBall_zero_iff.mpr hz.le, ?_⟩
  have hd (b : Bool) : portRadius ≤ dist (z : Plane) (center b) := by
    have ht := dist_triangle (z : Plane) (center b) 0
    rw [dist_zero_right, dist_zero_right, norm_center, hz] at ht
    norm_num [portRadius] at *
    linarith
  rintro (h | h)
  · exact (not_lt_of_ge (hd false)) (by simpa [center] using h)
  · exact (not_lt_of_ge (hd true)) (by simpa [center] using h)

abbrev OuterTorus := sphere (0 : Plane) 3 × closedBall (0 : Plane) normalRadius

def outerMarkOutside : OuterTorus → Outside :=
  fun p => (⟨p.1, outerCircle_mem_outsideBase p.1⟩, p.2)

theorem continuous_outerMarkOutside : Continuous outerMarkOutside :=
  ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd

theorem injective_outerMarkOutside : Function.Injective outerMarkOutside := by
  intro p q h
  exact Prod.ext (Subtype.ext (congrArg (fun p : Outside => (p.1 : Plane)) h))
    (congrArg (fun p : Outside => p.2) h)

theorem isClosedEmbedding_outerMarkOutside : IsClosedEmbedding outerMarkOutside :=
  continuous_outerMarkOutside.isClosedEmbedding injective_outerMarkOutside

theorem outerMarkOutside_ne_outsidePorts (p : OuterTorus) (a : Ports) :
    outerMarkOutside p ≠ outsidePorts a := by
  intro h
  have he := congrArg (fun q : Outside => ‖(q.1 : Plane)‖) h
  change ‖(p.1 : Plane)‖ = ‖center a.1 + (a.2.1 : Plane)‖ at he
  have hbound := norm_add_le (center a.1) (a.2.1 : Plane)
  rw [norm_center, mem_sphere_zero_iff_norm.mp a.2.1.2] at hbound
  rw [mem_sphere_zero_iff_norm.mp p.1.2] at he
  norm_num [portRadius] at *
  linarith

/-- The retained actual outer solid torus, with its original coordinates. -/
def outerMark (negative : Bool) : OuterTorus → Space negative :=
  outsideInclusion negative ∘ outerMarkOutside

theorem isClosedEmbedding_outerMark (negative : Bool) : IsClosedEmbedding (outerMark negative) :=
  (isClosedEmbedding_outsideInclusion negative).comp isClosedEmbedding_outerMarkOutside

/-- The original outer marking is disjoint from the entire local crossing
piece, hence in particular from both gluing ports. -/
theorem disjoint_outerMark_localInclusion (negative : Bool) :
    Disjoint (range (outerMark negative)) (range (localInclusion negative)) := by
  rw [disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  obtain ⟨a, _, ha⟩ :=
    (adjunction_cell_eq_lower_iff (localPorts negative) outsidePorts injective_outsidePorts
      q (outerMarkOutside p)).mp hq
  exact outerMarkOutside_ne_outsidePorts p a ha.symm

def markedRegion (negative : Bool) : Set (Space negative) := range (outerMark negative)

theorem isCompact_markedRegion (negative : Bool) : IsCompact (markedRegion negative) := by
  rw [markedRegion, ← image_univ]
  exact isCompact_univ.image (isClosedEmbedding_outerMark negative).continuous

theorem isClosed_markedRegion (negative : Bool) : IsClosed (markedRegion negative) :=
  (isCompact_markedRegion negative).isClosed

def markingHomeomorph (negative : Bool) : OuterTorus ≃ₜ markedRegion negative :=
  (isClosedEmbedding_outerMark negative).isEmbedding.toHomeomorph

end Poincare4D.GlobalSelfPlumbing
