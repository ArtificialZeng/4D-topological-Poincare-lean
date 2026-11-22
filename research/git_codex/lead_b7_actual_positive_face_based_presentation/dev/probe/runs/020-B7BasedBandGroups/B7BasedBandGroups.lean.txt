import B7BasedRoofCocone

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology CategoryTheory unitInterval
open scoped ContinuousMap
open DifferentialGeometry.Topology.VanKampen
namespace Poincare4D.B7Based
open B7PositiveRoot B7PositiveFaceCover
open B7Roof (sign)
open FiniteBranchingPlumbingTower (LevelTree rootVertex)

def forgetVertex {Y : Type} [TopologicalSpace Y] {S : Set Y}
    (x : FundamentalGroupoidOn Y S) : End x ≃* FundamentalGroup Y x.val.as where
  toFun f := End.of f.asHom.val
  invFun f := End.of ⟨f.asHom, (Subgroupoid.mem_full_iff _).mpr
    ⟨(Subgroupoid.mem_full_objs_iff _).mp x.2,(Subgroupoid.mem_full_objs_iff _).mp x.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

section Slice
variable {Y : Type} [TopologicalSpace Y] {S : Set I} (E : (TorusPhases × ↥S) ≃ₜ Y)
variable (c : ↥S) {x : Y} (h : (E.symm x).2 = c) (p : Path x x)

def horizontalLoop : Path x x where
  toFun t := E ((E.symm (p t)).1,c)
  continuous_toFun := E.continuous.comp
    (((continuous_fst.comp E.symm.continuous).comp p.continuous).prodMk continuous_const)
  source' := by
    rw [p.source, ← h]
    exact E.apply_symm_apply x
  target' := by
    rw [p.target, ← h]
    exact E.apply_symm_apply x

theorem horizontalLoop_homotopic
    (hm : ∀ (u t : I), blend u ((E.symm (p t)).2 : I) c.val ∈ S) :
    p.Homotopic (horizontalLoop E c h p) := by
  let f : I × I → Y := fun z =>
    E ((E.symm (p z.2)).1,⟨blend z.1 ((E.symm (p z.2)).2 : I) c.val,hm z.1 z.2⟩)
  have hp : Continuous (fun z : I × I => E.symm (p z.2)) :=
    E.symm.continuous.comp (p.continuous.comp continuous_snd)
  refine ⟨{
    toFun := f
    continuous_toFun := E.continuous.comp
      ((continuous_fst.comp hp).prodMk ((continuous_blend.comp
        (continuous_fst.prodMk (((continuous_subtype_val.comp continuous_snd).comp hp).prodMk
          continuous_const))).subtype_mk _))
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro t
    have he : (⟨blend 0 ((E.symm (p t)).2 : I) c.val,hm 0 t⟩ : ↥S) = (E.symm (p t)).2 :=
      Subtype.ext (blend_zero ..)
    change E ((E.symm (p t)).1,_) = p t
    rw [he]
    exact E.apply_symm_apply _
  · intro t
    have he : (⟨blend 1 ((E.symm (p t)).2 : I) c.val,hm 1 t⟩ : ↥S) = c :=
      Subtype.ext (blend_one ..)
    change E ((E.symm (p t)).1,_) = E ((E.symm (p t)).1,c)
    rw [he]
  · intro u t ht
    have ht' : t = 0 ∨ t = 1 := ht
    have hx : p t = x := by rcases ht' with rfl | rfl; exact p.source; exact p.target
    have he : (⟨blend u ((E.symm (p t)).2 : I) c.val,hm u t⟩ : ↥S) = (E.symm (p t)).2 := by
      apply Subtype.ext
      change blend u ((E.symm (p t)).2 : I) c.val = ((E.symm (p t)).2 : I)
      rw [hx,h,blend_same]
    change E ((E.symm (p t)).1,_) = p t
    rw [he]
    exact E.apply_symm_apply _
end Slice

variable (Q : LevelTree) (k : Fin (Q.kinkCount 0 (rootVertex Q)))

def wRead : (TorusPhases × ↥(tails ∩ middle)) ≃ₜ spaceW Q k :=
  (interRead (sign Q) k).trans (roofWHomeo Q k)

def wTime (e : Bool) : ↥(tails ∩ middle) :=
  ⟨objectTime e,overlapBand_subset e (objectTime_mem e)⟩

theorem wRead_mark (e : Bool) :
    wRead Q k (markPhase Q k e,wTime e) = wMark Q k e := rfl

def rawRight : C(spaceW Q k,spaceV Q k) := interToRight (roofU Q k) (roofV Q k)

theorem rawRight_coord (p : TorusPhases × ↥(tails ∩ middle)) :
    rawRight Q k (wRead Q k p) = roofVRead Q k (p.1,⟨p.2.val,p.2.2.2⟩) := rfl

def reenter (e : Bool) : C(spaceV Q k,spaceW Q k) :=
  ⟨fun z => wRead Q k (((roofVRead Q k).symm z).1,wTime e),
    (wRead Q k).continuous.comp ((continuous_fst.comp (roofVRead Q k).symm.continuous).prodMk
      continuous_const)⟩

theorem reenter_mark (e : Bool) : reenter Q k e (vMark Q k e) = wMark Q k e := by
  rw [← vSlice_mark Q k e]
  change wRead Q k (((roofVRead Q k).symm (roofVRead Q k (markPhase Q k e,markTime e))).1,wTime e) = _
  rw [Homeomorph.symm_apply_apply,wRead_mark]

theorem right_reenter_coord (e : Bool) (z : spaceV Q k) :
    rawRight Q k (reenter Q k e z) = roofVRead Q k (((roofVRead Q k).symm z).1,markTime e) :=
  rawRight_coord Q k _

theorem reenter_right_coord (e : Bool) (z : spaceW Q k) :
    reenter Q k e (rawRight Q k z) = wRead Q k (((wRead Q k).symm z).1,wTime e) := by
  obtain ⟨p,rfl⟩ := (wRead Q k).surjective z
  rw [rawRight_coord]
  change wRead Q k (((roofVRead Q k).symm (roofVRead Q k (p.1,⟨p.2.val,p.2.2.2⟩))).1,wTime e) = _
  rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]

theorem wLoop_band (e : Bool) (p : Path (wMark Q k e) (wMark Q k e)) (t : I) :
    ((wRead Q k).symm (p t)).2.val ∈ overlapBand e := by
  let : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0,by norm_num⟩)
  have h := (isPathConnected_range p.continuous).subset_pathComponent
    (show wMark Q k e ∈ range p from ⟨0,p.source⟩) (mem_range_self t)
  have hc : pathComponent (wMark Q k e) = Subtype.val ⁻¹' roofOverlapPiece Q k e := by
    change pathComponent (roofWHomeo Q k (objectW (sign Q) k e)) = _
    rw [← overlapIntoW_object (sign Q) k e]
    exact roofOverlap_pathComponent Q k e _
  rw [hc] at h
  let z := (wRead Q k).symm (p t)
  have hz : wRead Q k z = p t := (wRead Q k).apply_symm_apply _
  rw [← hz] at h
  change z.2.val ∈ overlapBand e
  change (H Q).symm (H Q (atCylinder (sign Q) k (z.1,z.2.val))) ∈ overlapPiece (sign Q) k e at h
  rw [Homeomorph.symm_apply_apply] at h
  obtain ⟨q,hq,he⟩ := h
  have hh := injective_atCylinder (sign Q) k he
  have ht : q.2 = z.2.val := congrArg Prod.snd hh
  have hp : q.2 ∈ overlapBand e := hq
  rwa [ht] at hp

/-- The original upper band reads the same torus loop after projecting through
the accepted midpoint retraction. The chart formula preserves the phase. -/
theorem motion_middle_phase (u : I) (z : spaceV Q k) :
    ((roofVRead Q k).symm (roofVMotion Q k (u,z))).1 = ((roofVRead Q k).symm z).1 := by
  change ((VRead (sign Q) k).symm ((roofVHomeo Q k).symm
    (roofVHomeo Q k (VMotion (sign Q) k (u,(roofVHomeo Q k).symm z))))).1 =
      ((VRead (sign Q) k).symm ((roofVHomeo Q k).symm z)).1
  rw [Homeomorph.symm_apply_apply]
  change ((VRead (sign Q) k).symm (VRead (sign Q) k _)).1 = _
  rw [Homeomorph.symm_apply_apply]
  rfl

def inverseRight : B Q k →* End (pW Q k false) :=
  (forgetVertex (pW Q k false)).symm.toMonoidHom.comp
    ((FundamentalGroup.mapOfEq (reenter Q k false) (reenter_mark Q k false)).comp
      (forgetVertex (pR Q k false)).toMonoidHom)

theorem rightEnd_false_value (f : End (pW Q k false)) :
    forgetVertex (pR Q k false) (rightEndMap Q k false f) =
      FundamentalGroup.map (rawRight Q k) (wMark Q k false) (forgetVertex (pW Q k false) f) := by
  change forgetVertex (pR Q k false) (normalized (rightTrack Q k) ((wR Q k).map f.asHom)) = _
  rw [normalized_base _ (TwoPoints.track_false _ _)]
  rfl

theorem inverseRight_value (f : B Q k) :
    forgetVertex (pW Q k false) (inverseRight Q k f) =
      FundamentalGroup.mapOfEq (reenter Q k false) (reenter_mark Q k false)
        (forgetVertex (pR Q k false) f) :=
  (forgetVertex (pW Q k false)).apply_symm_apply _

theorem inverseRight_left (f : End (pW Q k false)) :
    inverseRight Q k (rightEndMap Q k false f) = f := by
  apply (forgetVertex (pW Q k false)).injective
  rw [inverseRight_value,rightEnd_false_value]
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective
    (forgetVertex (pW Q k false) f).asHom
  have hf : forgetVertex (pW Q k false) f = FundamentalGroup.fromPath ⟦p⟧ :=
    End.ext hp.symm
  rw [hf,FundamentalGroup.mapOfEq_apply]
  let hmark : (wRead Q k).symm (wMark Q k false) = (markPhase Q k false,wTime false) :=
    (congrArg (wRead Q k).symm (wRead_mark Q k false)).symm.trans
      ((wRead Q k).symm_apply_apply _)
  have htime : ((wRead Q k).symm (wMark Q k false)).2 = wTime false := congrArg Prod.snd hmark
  let p' := horizontalLoop (wRead Q k) (wTime false) htime p
  have hh : p.Homotopic p' := horizontalLoop_homotopic _ _ _ _ (fun u t =>
    overlapBand_subset false (blend_band u
      (⟨((wRead Q k).symm (p t)).2.val,wLoop_band Q k false p t⟩ : ↥(overlapBand false))
      ⟨objectTime false,objectTime_mem false⟩))
  apply End.ext
  change Path.Homotopic.Quotient.mk
    (((p.map (rawRight Q k).continuous).map (reenter Q k false).continuous).cast
      (reenter_mark Q k false).symm (reenter_mark Q k false).symm) = _
  have he : (((p.map (rawRight Q k).continuous).map (reenter Q k false).continuous).cast
      (reenter_mark Q k false).symm (reenter_mark Q k false).symm) = p' := by
    apply Path.ext
    funext t
    exact reenter_right_coord Q k false (p t)
  rw [he]
  exact Quotient.sound hh.symm

theorem inverseRight_right (f : B Q k) :
    rightEndMap Q k false (inverseRight Q k f) = f := by
  apply (forgetVertex (pR Q k false)).injective
  rw [rightEnd_false_value,inverseRight_value]
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective
    (forgetVertex (pR Q k false) f).asHom
  have hf : forgetVertex (pR Q k false) f = FundamentalGroup.fromPath ⟦p⟧ :=
    End.ext hp.symm
  rw [hf,FundamentalGroup.mapOfEq_apply]
  have hm : ((roofVRead Q k).symm (vMark Q k false)).2 = markTime false := by
    rw [← vSlice_mark Q k false]
    exact congrArg Prod.snd ((roofVRead Q k).symm_apply_apply _)
  let p' := horizontalLoop (roofVRead Q k) (markTime false) hm p
  have hh : p.Homotopic p' := horizontalLoop_homotopic _ _ _ _ (fun u t =>
    blend_band u ((roofVRead Q k).symm (p t)).2 (markTime false))
  apply End.ext
  change Path.Homotopic.Quotient.mk
    ((((p.map (reenter Q k false).continuous).cast (reenter_mark Q k false).symm
      (reenter_mark Q k false).symm).map (rawRight Q k).continuous)) = _
  have he : ((((p.map (reenter Q k false).continuous).cast (reenter_mark Q k false).symm
      (reenter_mark Q k false).symm).map (rawRight Q k).continuous)) = p' := by
    apply Path.ext
    funext t
    exact right_reenter_coord Q k false (p t)
  rw [he]
  exact Quotient.sound hh.symm

def rightFalseEquiv : End (pW Q k false) ≃* B Q k where
  toFun := rightEndMap Q k false
  invFun := inverseRight Q k
  left_inv := inverseRight_left Q k
  right_inv := inverseRight_right Q k
  map_mul' := (rightEndMap Q k false).map_mul

end Poincare4D.B7Based
