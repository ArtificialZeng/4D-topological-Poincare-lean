import WhiteheadBoundaryComponents
import WhiteheadBoundaryNesting
import WhiteheadBoundarySides

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum.WhiteheadDiskCut
open Set Metric Topology Real Schoenflies
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)

private theorem exists_mem_open_interval_near_endpoint {s : Set ℝ} (hs : IsOpen s)
    {t x : ℝ} (ht : 0 < t) (hx : x ∈ Icc 0 t) (hxs : x ∈ s) :
    ∃ r ∈ Ioo 0 t, r ∈ s := by
  have hc : x ∈ closure (Ioo 0 t) := by rwa [closure_Ioo ht.ne]
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp hc s (hs.mem_nhds hxs)
  exact ⟨y,hy',hy⟩

private theorem first_exit_frontier {Y : Type} [TopologicalSpace Y] {K : Set Y}
    {T : ℝ} (hT : 0 < T) {f : ℝ → Y} (hf : Continuous f)
    (h0 : f 0 ∈ interior K) (hT' : f T ∉ interior K) :
    ∃ t ∈ Ioc 0 T, (∀ s ∈ Ico 0 t, f s ∈ interior K) ∧ f t ∈ frontier K := by
  let E := Icc 0 T ∩ f ⁻¹' (interior K)ᶜ
  have hE : IsCompact E :=
    isCompact_Icc.inter_right (isOpen_interior.isClosed_compl.preimage hf)
  obtain ⟨t,ht,hmin⟩ := hE.exists_isMinOn ⟨T,⟨hT.le,le_rfl⟩,hT'⟩ continuous_id.continuousOn
  have htpos : 0 < t := lt_of_le_of_ne ht.1.1 (fun h => ht.2 (h.symm ▸ h0))
  have hbefore : ∀ s ∈ Ico 0 t, f s ∈ interior K := by
    intro s hs
    by_contra he
    exact (not_le_of_gt hs.2) (hmin ⟨⟨hs.1,hs.2.le.trans ht.1.2⟩,he⟩)
  have hcl : t ∈ closure (Ico 0 t) := by
    rw [closure_Ico htpos.ne]
    exact ⟨htpos.le,le_rfl⟩
  refine ⟨t,⟨htpos,ht.1.2⟩,hbefore,?_,ht.2⟩
  exact hf.continuousWithinAt.mem_closure hcl (fun s hs => interior_subset (hbefore s hs))

variable {d : C(Disk, Parameters)} {c : BoundaryBicollar d} (a : EdgeCollarLift c)

private theorem centre_in_closed {p : Plane} (hp : p ∈ planarCurve a) :
    p ∈ closure (inside (planarCurve a)) := by
  rw [(IsRegionOf.inside _).closure_eq (centre_separator a)]
  exact Or.inr hp

include a in
private theorem mark_joined_via_radial_gap (h : EssentialBoundary c) :
    JoinedIn (outerCut d) (outerMark c false) (outerMark c true) := by
  obtain ⟨p,hp,hmax⟩ := exists_norm_max_centre a
  obtain ⟨b,hb,hnb⟩ := planarSides_label a
  let f : ℝ → Plane := fun s => (1 + s) • p
  have hf : Continuous f := (continuous_const.add continuous_id).smul continuous_const
  let T := deckFactor 1 - 1
  have hT : 0 < T := sub_pos.mpr one_lt_deckFactor
  have hstart : f 0 = p := by simp [f]
  have hend : f T = deck 1 p := by
    change (1 + (deckFactor 1 - 1)) • p = deckFactor 1 • p
    rw [show 1 + (deckFactor 1 - 1) = deckFactor 1 by ring]
  have hI : IsOpen (deckInside a 1) := (deckSeparator a 1).isOpen_inside
  have h0 : f 0 ∈ interior (deckInside a 1) := by
    rw [hI.interior_eq,hstart]
    exact base_nested a h (centre_in_closed a hp)
  have hendMem : f T ∈ deckCurve a 1 := hend.symm ▸ mem_image_of_mem (deck 1) hp
  have htOut : f T ∉ interior (deckInside a 1) := by
    rw [hI.interior_eq]
    exact fun hin => inside_subset_compl hin hendMem
  obtain ⟨τ,hτ,hbefore,hfront⟩ :=
    first_exit_frontier hT hf h0 htOut
  have hbefore' {s : ℝ} (hs : s ∈ Ioo 0 τ) : f s ∈ deckInside a 1 := by
    rw [← hI.interior_eq]
    exact hbefore _ ⟨hs.1.le,hs.2⟩
  have hτCurve : f τ ∈ deckCurve a 1 := (deckSeparator a 1).frontier_inside ▸ hfront
  have hband0 : f 0 ∈ planarBand a := by
    obtain ⟨z,hz⟩ := hp
    exact ⟨(z,middle),hz.trans hstart.symm⟩
  have hband1 : f τ ∈ deck 1 '' planarBand a := by
    obtain ⟨x,⟨z,hz⟩,hx⟩ := hτCurve
    exact ⟨x,⟨(z,middle),hz⟩,hx⟩
  obtain ⟨s,hs0,hs⟩ := exists_mem_open_interval_near_endpoint
    ((planarBand_isOpen a).preimage hf) hτ.1 (left_mem_Icc.mpr hτ.1.le) hband0
  obtain ⟨t,ht0,ht⟩ := exists_mem_open_interval_near_endpoint
    (((deck 1).isOpenMap _ (planarBand_isOpen a)).preimage hf) hτ.1
      (right_mem_Icc.mpr hτ.1.le) hband1

  have hOutside {r : ℝ} (hr : r ∈ Ioo 0 τ) : f r ∈ outside (planarCurve a) :=
    radial_outside a hp hmax (show 1 < 1 + r by linarith [hr.1])
  let asPlane : C(↑(Ioo 0 τ),PuncturedPlane) :=
    ⟨fun r => ⟨f r,fun he => disjoint_left.mp disjoint_inside_outside
      (zero_inside_of_essential a h) (he ▸ hOutside r.property)⟩,
      (hf.comp continuous_subtype_val).subtype_mk _⟩
  let asCut : C(↑(Ioo 0 τ),outerCut d) :=
    ⟨fun r => ⟨planeProjection (asPlane r),
      gap_avoids_trace a h (asPlane r) (hOutside r.property) (hbefore' r.property)⟩,
      (planeProjection.continuous.comp asPlane.continuous).subtype_mk _⟩
  let ss : Ioo 0 τ := ⟨s,hs0⟩
  let tt : Ioo 0 τ := ⟨t,ht0⟩

  have hsSide : f s ∈ planarSide a (!b) := by
    obtain ⟨k,hk⟩ := planarBand_split a hs (outside_subset_compl (hOutside hs0))
    have hne : k ≠ b := by
      intro he
      subst k
      exact disjoint_left.mp disjoint_inside_outside (hb hk) (hOutside hs0)
    have he : k = !b := by cases k <;> cases b <;> simp_all
    exact he ▸ hk
  have hStartSide : (asCut ss).val ∈ range (edgeSide c (!b)) :=
    planarProjection_side a (!b) (asPlane ss) hsSide
  have hEndSide : (asCut tt).val ∈ range (edgeSide c b) := by
    obtain ⟨q,hq,hqt⟩ := ht
    have hqi : q ∈ inside (planarCurve a) := by
      obtain ⟨v,hvi,hv⟩ := deckInside_eq_image a 1 ▸ hbefore' ht0
      exact (deck 1).injective (hv.trans hqt.symm) ▸ hvi
    obtain ⟨k,hk⟩ := planarBand_split a hq (inside_subset_compl hqi)
    have hne : k ≠ !b := by
      intro he
      subst k
      exact disjoint_left.mp disjoint_inside_outside hqi (hnb hk)
    have he : k = b := by cases k <;> cases b <;> simp_all
    let qp : PuncturedPlane := ⟨q,by
      intro hz
      apply (asPlane tt).property
      change f t = 0
      rw [← hqt,hz,deck_apply_zero]⟩
    have hr := planarProjection_side a b qp (he ▸ hk)
    have hre : (asCut tt).val = planeProjection qp := by
      change planeProjection (asPlane tt) = planeProjection qp
      rw [← deckProjection 1 qp]
      exact congrArg planeProjection (Subtype.ext hqt.symm)
    exact hre.symm ▸ hr

  let : PathConnectedSpace ↑(Ioo 0 τ) := (convex_Ioo _ _).isPathConnected
    ⟨τ/2,by constructor <;> linarith [hτ.1]⟩ |> isPathConnected_iff_pathConnectedSpace.mp
  have hj : JoinedIn (outerCut d) (asCut ss).val (asCut tt).val :=
    (joinedIn_iff_joined (asCut ss).property (asCut tt).property).mpr
      ((PathConnectedSpace.joined ss tt).map asCut.continuous)
  have hjoin := (edgeSide_joined c (!b) hStartSide).trans
    (hj.trans (edgeSide_joined c b hEndSide).symm)
  cases b
  · exact hjoin.symm
  · exact hjoin

/-- An essential bicollared boundary trace of the actual disk is nonseparating
in the radius-two torus. -/
theorem essentialBoundaryNonseparation_holds : EssentialBoundaryNonseparation := by
  intro d c h
  obtain ⟨a⟩ := edgeCollarLift_exists c
  let : PathConnectedSpace (outerCut d) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((outerCut_pathConnected_iff c).mpr (mark_joined_via_radial_gap a h))
  exact isPathConnected_iff_pathConnectedSpace.mpr (literalCutHomeomorph (d := d)).pathConnectedSpace

/-- The original signed core meets every admitted bicollared compression disk. -/
theorem signedCore_intersects_actual_essential_disk
    (h : EssentialBoundary c) (b : Bool) :
    ∃ u : Real.Angle, ∃ z : Disk, signedTubeParam₀ b (zeroTubeParam u) = d z :=
  signedCore_intersects_of_essentialBoundary c b essentialBoundaryNonseparation_holds h

end Poincare4D.ActualDesignDatum.WhiteheadDiskCut
