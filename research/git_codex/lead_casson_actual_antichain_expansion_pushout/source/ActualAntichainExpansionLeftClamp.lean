import ActualAntichainExpansionRightClamp

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier.AntichainExpansion
open Set Topology Metric Function
open scoped unitInterval
open FiniteBranchingPlumbingTower (LevelTree)
open ActualSignedRamifiedDesignBridge (Parameters)

variable {T : LevelTree} (E : AntichainExpansion T)

private def leftChildSet (W : E.RadialWindow) : Set (E.leftOpen W) :=
  {x | x.val.val ∈ E.tube}

private def leftChildRaw (W : E.RadialWindow) :
    C(leftChildSet E W,E.chartGuard) :=
  E.radialInverse
    ⟨fun x => x.val.val.val,continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_subtype_val)⟩
    (fun x => E.tube_subset_collarChart_range x.property)

private theorem leftChildRaw_read (W : E.RadialWindow) (x : leftChildSet E W) :
    E.collarChart (leftChildRaw E W x) = x.val.val.val :=
  E.radialInverse_read _ _ x

private theorem leftChildRaw_bounds (W : E.RadialWindow) (x : leftChildSet E W) :
    W.lower < ‖(leftChildRaw E W x).val.2‖ ∧ ‖(leftChildRaw E W x).val.2‖ ≤ 2 := by
  constructor
  · apply lt_of_not_ge
    intro hn
    apply x.val.property
    rw [← leftChildRaw_read E W x]
    exact (E.mem_closedDisk_iff _ _).mpr hn
  · apply (E.collarChart_tube_iff _).mp
    rw [leftChildRaw_read]
    exact x.property

private theorem leftChildMove_bounds (W : E.RadialWindow) (t : unitInterval) (x : leftChildSet E W) :
    W.lower < ‖(rawInterpolateToRim t (leftChildRaw E W x).val).2‖ ∧
      ‖(rawInterpolateToRim t (leftChildRaw E W x).val).2‖ ≤ 2 := by
  have hp := leftChildRaw_bounds E W x
  have h := rawInterpolateToRim_radius_between t (leftChildRaw E W x).val
    (W.lower_pos.trans hp.1)
  exact ⟨(lt_min hp.1 W.lower_lt).trans_le h.1,h.2.trans (max_eq_right hp.2).le⟩

private def leftChildAt (W : E.RadialWindow) (t : unitInterval) (x : leftChildSet E W) :
    E.chartGuard :=
  ⟨rawInterpolateToRim t (leftChildRaw E W x).val,W.upper_inside
    ((leftChildMove_bounds E W t x).2.trans W.upper_lt.le)⟩

private def leftChildMotion (W : E.RadialWindow) :
    C(unitInterval × leftChildSet E W,E.leftOpen W) :=
  ⟨fun p => ⟨⟨E.collarChart (leftChildAt E W p.1 p.2),
      E.collar_in_total_of_lower W _
        (leftChildMove_bounds E W p.1 p.2).1.le⟩,
      fun h => (not_le_of_gt (leftChildMove_bounds E W p.1 p.2).1)
        ((E.mem_closedDisk_iff _ _).mp h)⟩,by
    let f : unitInterval × leftChildSet E W → unitInterval × rawPositiveRadius :=
      fun p => (p.1,⟨(leftChildRaw E W p.2).val,
        W.lower_pos.trans (leftChildRaw_bounds E W p.2).1⟩)
    have hf : Continuous f := continuous_fst.prodMk
      ((continuous_subtype_val.comp ((leftChildRaw E W).continuous.comp continuous_snd)).subtype_mk _)
    have h := (continuous_rawInterpolateToRim.comp hf).subtype_mk
      (fun p => (leftChildAt E W p.1 p.2).property)
    exact (((E.collarChart).continuous.comp h).subtype_mk _).subtype_mk _⟩

private theorem leftChildMotion_fixed_if_rim (W : E.RadialWindow) (t : unitInterval) (x : leftChildSet E W)
    (hx : x.val.val.val ∈ E.oldShell) :
    leftChildMotion E W (t,x) = x.val := by
  let p := leftChildRaw E W x
  have hp : ‖p.val.2‖ = 2 := by
    apply le_antisymm (leftChildRaw_bounds E W x).2
    apply (E.collar_in_prefix_iff p).mp
    rw [leftChildRaw_read]
    exact hx
  apply Subtype.ext
  apply Subtype.ext
  change E.collarChart (leftChildAt E W t x) = x.val.val.val
  rw [show leftChildAt E W t x = p from Subtype.ext (rawInterpolateToRim_fixed t _ hp)]
  exact leftChildRaw_read E W x

private def leftMotion (W : E.RadialWindow)
    (p : unitInterval × E.leftOpen W) : E.leftOpen W := by
  classical
  exact if h : p.2 ∈ leftChildSet E W then leftChildMotion E W (p.1,⟨p.2,h⟩) else p.2

private theorem leftMotion_fixed_on_earlier (W : E.RadialWindow) (p : unitInterval × E.leftOpen W)
    (h : p.2.val.val ∈ E.oldShell) :
    leftMotion E W p = p.2 := by
  unfold leftMotion
  split
  · rename_i hp
    exact leftChildMotion_fixed_if_rim E W p.1 ⟨p.2,hp⟩ h
  · rfl

private theorem continuous_leftMotion (W : E.RadialWindow) : Continuous (leftMotion E W) := by
  let Z := unitInterval × E.leftOpen W
  let A : Set Z := {p | p.2.val.val ∈ E.oldShell}
  let B : Set Z := Prod.snd ⁻¹' leftChildSet E W
  have hc : Continuous (fun p : Z => p.2.val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
  have hAc : IsClosed A := E.oldShell_closed.preimage hc
  have hBc : IsClosed B := E.tube_closed.preimage hc
  have ha : ContinuousOn (leftMotion E W) A :=
    continuous_snd.continuousOn.congr (fun p hp => leftMotion_fixed_on_earlier E W p hp)
  have hb : ContinuousOn (leftMotion E W) B := by
    rw [continuousOn_iff_continuous_domRestrict]
    let f : B → unitInterval × leftChildSet E W :=
      fun p => (p.val.1,⟨p.val.2,p.property⟩)
    have hf : Continuous f := (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    apply ((leftChildMotion E W).continuous.comp hf).congr
    intro p
    have hp : p.val.2 ∈ leftChildSet E W := p.property
    simp only [Set.domRestrict_apply,leftMotion,dite_eq_left hp]
    rfl
  apply continuousOn_univ.mp ((ha.union_of_isClosed hb hAc hBc).mono ?_)
  intro p _
  rcases p.2.val.property with h | h
  · exact Or.inl h
  · exact Or.inr h.1

/-- The exact left enlargement retracts onto the original finite shell
union. The outer part is fixed and the inner extension moves radially. -/
def leftClamp (W : E.RadialWindow) :
    C(unitInterval × E.leftOpen W,E.leftOpen W) :=
  ⟨leftMotion E W,continuous_leftMotion E W⟩

theorem leftClamp_fixed (W : E.RadialWindow) (t : unitInterval)
    (x : E.leftOpen W) (hx : x.val.val ∈ E.oldShell) :
    E.leftClamp W (t,x) = x :=
  leftMotion_fixed_on_earlier E W (t,x) hx

theorem leftClamp_zero (W : E.RadialWindow) (x : E.leftOpen W) :
    E.leftClamp W (0,x) = x := by
  change leftMotion E W (0,x) = x
  unfold leftMotion
  split
  · rename_i hx
    let y : leftChildSet E W := ⟨x,hx⟩
    apply Subtype.ext
    apply Subtype.ext
    change E.collarChart (leftChildAt E W 0 y) = x.val.val
    rw [show leftChildAt E W 0 y = leftChildRaw E W y from
      Subtype.ext (rawInterpolateToRim_zero _),leftChildRaw_read]
  · rfl

theorem leftClamp_terminal (W : E.RadialWindow) (x : E.leftOpen W) :
    (E.leftClamp W (1,x)).val.val ∈ E.oldShell := by
  change (leftMotion E W (1,x)).val.val ∈ _
  unfold leftMotion
  split
  · rename_i hx
    let y : leftChildSet E W := ⟨x,hx⟩
    let q := leftChildAt E W 1 y
    have hq : ‖q.val.2‖ = 2 := rawInterpolateToRim_terminal _
      (W.lower_pos.trans (leftChildRaw_bounds E W y).1)
    change E.collarChart q ∈ _
    exact (E.collar_in_prefix_iff q).mpr hq.ge
  · rename_i hx
    exact x.val.property.resolve_right (fun h => hx h.1)

end Poincare4D.ActualFrontier.AntichainExpansion
