import Poincare4D.GlobalPlumbingSeam

/-!
The actual seam map is an open embedding. Its open-image assertion is
proved from the full preimage in both pieces of the defining adjunction.
Coordinate recovery uses the strict separation of the two marked ports.
-/

noncomputable section

open Set Metric Topology
open DifferentialGeometry.Topology
open Poincare4D.GlobalSelfPlumbing Poincare4D.GlobalPlumbingSeam

namespace Poincare4D.GlobalPlumbingSeamOpen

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
      simp [localCoords, undoSwap, localPorts_realization,
        KinkyPlumbing.signedSwap_apply, KinkyPlumbing.norm_planeTwist]
    exact (not_le_of_gt hgt (he.le.trans hw)).elim
  · have he : ‖(localCoords negative true (localPorts negative (false, z, w))).1‖ =
        ‖(w : Plane)‖ := by
      simp [localCoords, undoSwap, localPorts_realization,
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

/-- Open source subsets have open image in the actual gluing quotient. -/
theorem isOpenMap_seamMap (negative b : Bool) : IsOpenMap (seamMap negative b) := by
  intro V hV
  have hW : IsOpen (Subtype.val '' V : Set KinkyPlumbing.Ambient) :=
    isOpen_source.isOpenMap_subtype_val V hV
  apply (isQuotientMap_adjunctionMk (localPorts negative) outsidePorts).isCoinducing.isOpen_preimage.mp
  apply isOpen_sum_iff.mpr
  change IsOpen (localInclusion negative ⁻¹' (seamMap negative b '' V)) ∧
    IsOpen (outsideInclusion negative ⁻¹' (seamMap negative b '' V))
  rw [preimage_local, preimage_outside]
  exact ⟨hW.preimage (continuous_localCoords negative b),
    hW.preimage (continuous_outsideCoords b)⟩

/-- A genuine coordinate chart across either inner gluing seam. -/
theorem isOpenEmbedding_seamMap (negative b : Bool) :
    IsOpenEmbedding (seamMap negative b) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_seamMap negative b)
    (injective_seamMap negative b) (isOpenMap_seamMap negative b)

end Poincare4D.GlobalPlumbingSeamOpen
