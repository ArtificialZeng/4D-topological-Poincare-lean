import WhiteheadDiskCutGeometry

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum.WhiteheadDiskCut
open Set Metric Topology unitInterval
open ActualSignedRamifiedDesignBridge (Parameters)

variable {d : C(Disk, Parameters)} (c : BoundaryBicollar d)

def overlapCoord : C(overlap c, Disk × CollarTime) :=
  ⟨fun x => (collarHomeomorph c).symm ⟨x,x.property.2⟩,
    (collarHomeomorph c).symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩

def overlapHeight : C(overlap c, ℝ) :=
  ⟨fun x => (overlapCoord c x).2,continuous_subtype_val.comp
    (continuous_snd.comp (overlapCoord c).continuous)⟩

theorem overlapCoord_read (x : overlap c) : c.chart (overlapCoord c x) = x := by
  exact congrArg Subtype.val ((collarHomeomorph c).apply_symm_apply ⟨x,x.property.2⟩)

theorem overlapHeight_ne (x : overlap c) : overlapHeight c x ≠ 0 := by
  intro h
  have he : (overlapCoord c x).2 = middle := Subtype.ext h
  exact (chart_mem_complement c _ _).1 ((overlapCoord_read c x).symm ▸ x.property.1) he

theorem overlapCoord_side (b : Bool) (q : Disk × sideTime b) :
    overlapCoord c (sideInOverlap c b q) = (q.1, timeInCollar b q.2) := by
  apply c.openEmbedding.injective
  exact overlapCoord_read c _

theorem overlapHeight_side (b : Bool) (q : Disk × sideTime b) :
    overlapHeight c (sideInOverlap c b q) = (q.2 : ℝ) :=
  congrArg (fun z : Disk × CollarTime => (z.2 : ℝ)) (overlapCoord_side c b q)

theorem overlapHeight_mark (b : Bool) :
    overlapHeight c (markW c b) = (markedTime b : ℝ) :=
  overlapHeight_side c b _

/-- An overlap path keeps its sign since the deleted central slice has height zero. -/
theorem path_stays_on_side {b : Bool} {x y : overlap c}
    (hx : overlapHeight c x ∈ sideTime b) (p : Path x y) (t : I) :
    overlapHeight c (p t) ∈ sideTime b := by
  let f : C(I, ℝ) := (overlapHeight c).comp p.toContinuousMap
  have hs : f 0 = overlapHeight c x := congrArg (overlapHeight c) p.source
  have ht : f t ≠ 0 := overlapHeight_ne c (p t)
  have hb := (overlapCoord c (p t)).2.property
  cases b
  · refine ⟨hb.1, lt_of_not_ge (fun hn => ?_)⟩
    obtain ⟨v,hv⟩ := intermediate_value_univ 0 t f.continuous
      ⟨hs.symm ▸ hx.2.le, hn⟩
    exact overlapHeight_ne c (p v) hv
  · refine ⟨lt_of_not_ge (fun hn => ?_), hb.2⟩
    obtain ⟨v,hv⟩ := intermediate_value_univ t 0 f.continuous
      ⟨hn, hs.symm ▸ hx.1.le⟩
    exact overlapHeight_ne c (p v) hv

theorem no_cross (b b' : Bool) (hne : b ≠ b') :
    ¬ Joined (markW c b) (markW c b') := by
  rintro ⟨p⟩
  have hm : overlapHeight c (markW c b) ∈ sideTime b := by
    rw [overlapHeight_mark]
    exact (markedTime b).property
  have h := path_stays_on_side c hm p 1
  rw [p.target, overlapHeight_mark] at h
  cases b <;> cases b'
  · exact hne rfl
  · norm_num [markedTime, sideTime] at h
  · norm_num [markedTime, sideTime] at h
  · exact hne rfl

private def readSide (b : Bool) (x : overlap c) (h : overlapHeight c x ∈ sideTime b) :
    Disk × sideTime b := ((overlapCoord c x).1, ⟨overlapHeight c x,h⟩)

private theorem readSide_roundtrip (b : Bool) (x : overlap c)
    (h : overlapHeight c x ∈ sideTime b) : sideInOverlap c b (readSide c b x h) = x :=
  Subtype.ext (overlapCoord_read c x)

/-- Each overlap vertex group is trivial by lifting every loop to its contractible side. -/
theorem overlap_loop_null (b : Bool) (p : Path (markW c b) (markW c b)) :
    p.Homotopic (Path.refl (markW c b)) := by
  have hm : overlapHeight c (markW c b) ∈ sideTime b := by
    rw [overlapHeight_mark]
    exact (markedTime b).property
  let a := readSide c b (markW c b) hm
  let f : C(I, Disk × sideTime b) :=
    ⟨fun t => readSide c b (p t) (path_stays_on_side c hm p t),
      ((continuous_fst.comp (overlapCoord c).continuous).comp p.continuous).prodMk
      (((overlapHeight c).continuous.comp p.continuous).subtype_mk _)⟩
  let q : Path a a :=
    { toContinuousMap := f
      source' := by simp only [f, p.source]; rfl
      target' := by simp only [f, p.target]; rfl }
  let := side_contractible b
  have h := SimplyConnectedSpace.paths_homotopic q (Path.refl a)
  have he := readSide_roundtrip c b _ hm
  have heq : (q.map (sideInOverlap c b).continuous).cast he.symm he.symm = p := by
    apply Path.ext
    funext t
    exact readSide_roundtrip c b _ _
  have hr : ((Path.refl a).map (sideInOverlap c b).continuous).cast he.symm he.symm =
      Path.refl (markW c b) := by
    apply Path.ext
    funext t
    exact he
  exact heq ▸ hr ▸ (h.map (sideInOverlap c b)).pathCast he.symm he.symm

end Poincare4D.ActualDesignDatum.WhiteheadDiskCut
