import B7RoofCoverGeometry

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7RoofCover

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (Stage)
open SmoothStageLead
open SmoothStageLead.SeamCompression (strip)
open B7BBranch (closedStripImage strip_subset_seamModel strictStrip)
open B7Parent (NormalDisk continuousOn_gamma zeroRead closedImage closedImage_delta)
open DifferentialGeometry.Topology (loopCircle)

abbrev Height (h : ℝ) := ↥(Icc (0 : ℝ) h)

section Coordinates
variable {Q : LevelTree} {J : Input Q} (D : Radii J) (a : PortIndex Q 0)

abbrev StripParams := loopCircle × (Height (D.h a) × NormalDisk (seam Q a).val.delta)
abbrev StripSpace := ↥(closedStripImage (J.collar a) (D.h a))

private def stripPoint (p : ℝ × (Height (D.h a) × NormalDisk (seam Q a).val.delta)) : ℂ × ℂ :=
  (⟨p.1,p.2.1.val⟩,p.2.2.val)

private theorem stripPoint_mem (p : ℝ × (Height (D.h a) × NormalDisk (seam Q a).val.delta)) :
    stripPoint D a p ∈ strip (seam Q a).val.delta (D.h a) :=
  ⟨p.2.1.property.1,p.2.1.property.2,mem_closedBall_zero_iff.mp p.2.2.property⟩

private def stripLift (p : ℝ × (Height (D.h a) × NormalDisk (seam Q a).val.delta)) :
    StripSpace D a :=
  ⟨(J.collar a).Γ (stripPoint D a p), ⟨_,stripPoint_mem D a p,rfl⟩⟩

private theorem continuous_stripLift : Continuous (stripLift D a) := by
  apply Continuous.subtype_mk
  have hp : Continuous (stripPoint D a) := by
    have hmk (t u : ℝ) : (⟨t,u⟩ : ℂ) = (t : ℂ) + (u : ℂ) * Complex.I :=
      Complex.ext (by simp [Complex.mul_re]) (by simp [Complex.mul_im])
    rw [show stripPoint D a = fun p =>
      ((p.1 : ℂ) + (p.2.1.val : ℂ)*Complex.I,p.2.2.val) from
        funext (fun p => Prod.ext (hmk _ _) rfl)]
    fun_prop
  exact (continuousOn_gamma (J.collar a)).comp_continuous hp
    (fun x => strip_subset_seamModel (J.collar a) (D.h_lt a) (stripPoint_mem D a x))

private theorem periodic_stripLift (z : Height (D.h a) × NormalDisk (seam Q a).val.delta) :
    Function.Periodic (fun t : ℝ => stripLift D a (t,z)) 1 := by
  intro t
  apply Subtype.ext
  have he : (⟨t, z.1.val⟩ : ℂ) + 1 = ⟨t+1,z.1.val⟩ :=
    Complex.ext (by simp) (by simp)
  simpa only [stripLift, stripPoint, he] using (J.collar a).periodic
    (stripPoint D a (t,z))
    (strip_subset_seamModel (J.collar a) (D.h_lt a) (stripPoint_mem D a (t,z)))

private def stripRead (p : StripParams D a) : StripSpace D a :=
  (periodic_stripLift D a p.2).lift p.1

private theorem continuous_stripRead : Continuous (stripRead D a) := by
  let q : (ℝ × (Height (D.h a) × NormalDisk (seam Q a).val.delta)) → StripParams D a :=
    Prod.map ((↑) : ℝ → loopCircle) id
  have hq : IsQuotientMap q := by
    have ho : IsOpenMap ((↑) : ℝ → loopCircle) := QuotientAddGroup.isOpenMap_coe
    have hc : Continuous ((↑) : ℝ → loopCircle) := AddCircle.continuous_mk' (1 : ℝ)
    have hs : Function.Surjective ((↑) : ℝ → loopCircle) := QuotientAddGroup.mk_surjective
    exact (ho.prodMap IsOpenMap.id).isQuotientMap (hc.prodMap continuous_id)
      (hs.prodMap Function.surjective_id)
  exact hq.continuous_iff.mpr (continuous_stripLift D a)

private theorem stripRead_eq (t : ℝ) (v : Height (D.h a)) (z : NormalDisk (seam Q a).val.delta) :
    (stripRead D a ((t : loopCircle),v,z)).val = (J.collar a).Γ (⟨t,v.val⟩,z.val) := rfl

private theorem bijective_stripRead : Function.Bijective (stripRead D a) := by
  have hs : Function.Surjective ((↑) : ℝ → loopCircle) := QuotientAddGroup.mk_surjective
  constructor
  · rintro ⟨θ,v,z⟩ ⟨θ',v',z'⟩ he
    obtain ⟨t,rfl⟩ := hs θ
    obtain ⟨u,rfl⟩ := hs θ'
    have h := congrArg (fun x : StripSpace D a => x.val) he
    rw [stripRead_eq, stripRead_eq] at h
    obtain ⟨hn,hv,n,hphase⟩ := (J.collar a).inj _ (strip_subset_seamModel (J.collar a)
      (D.h_lt a) (stripPoint_mem D a (t,v,z))) _ (strip_subset_seamModel (J.collar a)
      (D.h_lt a) (stripPoint_mem D a (u,v',z'))) h
    apply Prod.ext
    · have hu : u = t + n := hphase
      change (t : loopCircle) = (u : loopCircle)
      have hn₀ : ((n : ℝ) : loopCircle) = 0 :=
        (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨n,zsmul_one n⟩
      rw [hu, AddCircle.coe_add, hn₀, add_zero]
    · exact Prod.ext (Subtype.ext hv.symm) (Subtype.ext hn.symm)
  · intro x
    obtain ⟨q,hq,hx⟩ := x.property
    let v : Height (D.h a) := ⟨q.1.im,hq.1,hq.2.1⟩
    let z : NormalDisk (seam Q a).val.delta := ⟨q.2,mem_closedBall_zero_iff.mpr hq.2.2⟩
    refine ⟨((q.1.re : loopCircle),v,z),Subtype.ext ?_⟩
    rw [stripRead_eq]
    exact hx

/-- The literal closed strip, with its physical rim, in periodic phase, depth,
and normal coordinates. -/
def stripCoordinates : StripParams D a ≃ₜ StripSpace D a := by
  let : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  let : CompactSpace (Height (D.h a)) := isCompact_iff_compactSpace.mp isCompact_Icc
  let : CompactSpace (NormalDisk (seam Q a).val.delta) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (stripRead D a) (bijective_stripRead D a)) (continuous_stripRead D a)

theorem stripCoordinates_eq (t : ℝ) (v : Height (D.h a)) (z : NormalDisk (seam Q a).val.delta) :
    (stripCoordinates D a ((t : loopCircle),v,z)).val = (J.collar a).Γ (⟨t,v.val⟩,z.val) :=
  stripRead_eq D a t v z

theorem stripCoordinates_mem_strict (p : StripParams D a) :
    (stripCoordinates D a p).val ∈ childStrip D a ↔ p.2.1.val < D.h a := by
  obtain ⟨t,ht⟩ := (QuotientAddGroup.mk_surjective (α := ℝ)
    (s := AddSubgroup.zmultiples (1 : ℝ))) p.1
  rcases p with ⟨θ,v,z⟩
  change (t : loopCircle) = θ at ht
  subst θ
  rw [stripCoordinates_eq]
  change _ ∈ _ ↔ v.val < D.h a
  constructor
  · rintro ⟨q,hq,he⟩
    have hm := strictStrip_model D a hq
    have hn := strip_subset_seamModel (J.collar a) (D.h_lt a) (stripPoint_mem D a (t,v,z))
    have hi := ((J.collar a).inj q hm _ hn he).2.1
    change v.val = q.1.im at hi
    exact hi.symm ▸ hq.2.1
  · intro hv
    exact ⟨_,⟨v.property.1,hv,mem_closedBall_zero_iff.mp z.property⟩,rfl⟩

theorem stripCoordinates_mem_torus (p : StripParams D a) :
    (stripCoordinates D a p).val ∈ torus Q a ↔ p.2.1.val = 0 := by
  obtain ⟨t,ht⟩ := (QuotientAddGroup.mk_surjective (α := ℝ)
    (s := AddSubgroup.zmultiples (1 : ℝ))) p.1
  rcases p with ⟨θ,v,z⟩
  change (t : loopCircle) = θ at ht
  subst θ
  rw [stripCoordinates_eq]
  change _ ∈ closedSeam Q 3 (seam Q a).val ↔ v.val = 0
  rw [← closedImage_delta (J.collar a)]
  constructor
  · rintro ⟨⟨u,w⟩,hw,he⟩
    have hm := B7Parent.zeroCoord_mem_model (J.collar a) (t := u)
      ((show ‖w‖ ≤ (seam Q a).val.delta from hw).trans_lt
        (lt_add_of_pos_right _ (J.collar a).ε_pos))
    have hn := strip_subset_seamModel (J.collar a) (D.h_lt a) (stripPoint_mem D a (t,v,z))
    exact ((J.collar a).inj _ hm _ hn he).2.1.trans (Complex.ofReal_im _)
  · intro h
    exact ⟨(t,z.val),mem_closedBall_zero_iff.mp z.property,
      congrArg (J.collar a).Γ (Prod.ext (Complex.ext rfl h.symm) rfl)⟩

private def shrinkDepth (u : I) (v : Height (D.h a)) : Height (D.h a) :=
  ⟨(1-u.val)*v.val, mul_nonneg (sub_nonneg.mpr u.property.2) v.property.1,
    (mul_le_of_le_one_left v.property.1 (by linarith [u.property.1])).trans v.property.2⟩

private theorem continuous_shrinkDepth :
    Continuous (fun x : I × Height (D.h a) => shrinkDepth D a x.1 x.2) := by
  apply Continuous.subtype_mk
  fun_prop

private def depthParam (x : I × StripSpace D a) : StripParams D a :=
  let p := (stripCoordinates D a).symm x.2
  (p.1,shrinkDepth D a x.1 p.2.1,p.2.2)

private theorem continuous_depthParam : Continuous (depthParam D a) := by
  let f : I × StripSpace D a → StripParams D a := fun x => (stripCoordinates D a).symm x.2
  have hf : Continuous f := (stripCoordinates D a).symm.continuous.comp continuous_snd
  exact (continuous_fst.comp hf).prodMk
    (((continuous_shrinkDepth D a).comp (continuous_fst.prodMk
      (continuous_fst.comp (continuous_snd.comp hf)))).prodMk (continuous_snd.comp (continuous_snd.comp hf)))

def depthMotion : C(I × StripSpace D a, Stage Q 3) :=
  ⟨fun x => (stripCoordinates D a (depthParam D a x)).val,
    continuous_subtype_val.comp ((stripCoordinates D a).continuous.comp (continuous_depthParam D a))⟩

theorem depthMotion_coords (u : I) (t : ℝ) (v : Height (D.h a)) (z : NormalDisk (seam Q a).val.delta) :
    depthMotion D a (u,stripCoordinates D a ((t : loopCircle),v,z)) =
      (J.collar a).Γ (⟨t,(1-u.val)*v.val⟩,z.val) := by
  change (stripCoordinates D a (depthParam D a (u,stripCoordinates D a ((t : loopCircle),v,z)))).val = _
  simp only [depthParam, Homeomorph.symm_apply_apply]
  exact stripCoordinates_eq D a t _ z

theorem depthMotion_zero (x : StripSpace D a) : depthMotion D a (0,x) = x.val := by
  obtain ⟨p,rfl⟩ := (stripCoordinates D a).surjective x
  rcases p with ⟨θ,v,z⟩
  have he : shrinkDepth D a 0 v = v := Subtype.ext (by simp [shrinkDepth])
  simp only [depthMotion, ContinuousMap.coe_mk, depthParam, Homeomorph.symm_apply_apply, he]

theorem depthMotion_one (x : StripSpace D a) : depthMotion D a (1,x) ∈ torus Q a :=
  (stripCoordinates_mem_torus D a _).2 (by simp [depthParam, shrinkDepth])

theorem depthMotion_fixed (u : I) (x : StripSpace D a) (hx : x.val ∈ torus Q a) :
    depthMotion D a (u,x) = x.val := by
  obtain ⟨p,rfl⟩ := (stripCoordinates D a).surjective x
  rcases p with ⟨θ,v,z⟩
  have hv : v.val = 0 := (stripCoordinates_mem_torus D a (θ,v,z)).1 hx
  have he : shrinkDepth D a u v = v := Subtype.ext (by simp [shrinkDepth,hv])
  simp only [depthMotion, ContinuousMap.coe_mk, depthParam, Homeomorph.symm_apply_apply, he]

theorem depthMotion_strict (u : I) (x : StripSpace D a) (hx : x.val ∈ childStrip D a) :
    depthMotion D a (u,x) ∈ childStrip D a := by
  obtain ⟨p,rfl⟩ := (stripCoordinates D a).surjective x
  rcases p with ⟨θ,v,z⟩
  have hv := (stripCoordinates_mem_strict D a (θ,v,z)).1 hx
  apply (stripCoordinates_mem_strict D a _).2
  simp only [depthParam, Homeomorph.symm_apply_apply]
  change (1-u.val)*v.val < D.h a
  exact (mul_le_of_le_one_left v.property.1 (show 1-u.val ≤ 1 by linarith [u.property.1])).trans_lt hv

end Coordinates
end Poincare4D.B7RoofCover
