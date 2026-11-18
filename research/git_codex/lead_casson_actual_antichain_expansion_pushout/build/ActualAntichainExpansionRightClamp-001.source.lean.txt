import ActualAntichainExpansionCover
import ActualUnaryShellRadialClamp

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier.AntichainExpansion
open Set Topology Metric Function
open scoped unitInterval
open FiniteBranchingPlumbingTower (LevelTree)
open ActualSignedRamifiedDesignBridge (Parameters)
open ActualDesignDatum (PrototypeAmbient)

variable {T : LevelTree} (E : AntichainExpansion T)

/-- The same actual chart inverse on a continuously read subset of its range. -/
def radialInverse {X : Type*} [TopologicalSpace X]
    (f : C(X,Parameters)) (h : ∀ x, f x ∈ range (E.collarChart)) :
    C(X,E.chartGuard) :=
  let e := (E.collarChart_openEmbedding).isEmbedding.toHomeomorph
  ⟨fun x => e.symm ⟨f x,h x⟩,e.symm.continuous.comp (f.continuous.subtype_mk _)⟩

theorem radialInverse_read
    {X : Type*} [TopologicalSpace X] (f : C(X,Parameters))
    (h : ∀ x, f x ∈ range (E.collarChart)) (x : X) :
    E.collarChart (E.radialInverse f h x) = f x :=
  congrArg Subtype.val
    (((E.collarChart_openEmbedding).isEmbedding.toHomeomorph).apply_symm_apply ⟨f x,h x⟩)

private def rightRawCoordinate (W : E.RadialWindow) :
    C(E.rightOpen W,E.chartGuard) :=
  E.radialInverse
    ⟨fun x => x.val.val,continuous_subtype_val.comp continuous_subtype_val⟩
    (fun x => by
      obtain ⟨p,_,he⟩ := x.property
      exact ⟨p,he⟩)

private theorem rightRawCoordinate_read (W : E.RadialWindow) (x : E.rightOpen W) :
    E.collarChart (rightRawCoordinate E W x) = x.val.val :=
  E.radialInverse_read _ _ x

private theorem rightRawCoordinate_lt (W : E.RadialWindow) (x : E.rightOpen W) :
    ‖(rightRawCoordinate E W x).val.2‖ < W.upper := by
  apply (E.mem_openDisk_iff _ _).mp
  rw [rightRawCoordinate_read]
  exact x.property

private theorem norm_rawRightClamp_le (t : unitInterval) (p : PrototypeAmbient) :
    ‖(rawRightClamp t p).2‖ ≤ ‖p.2‖ := by
  by_cases h : ‖p.2‖ ≤ 2
  · rw [rawRightClamp_fixes_child t p h]
  · have hge := (lt_of_not_ge h).le
    rw [rawRightClamp_of_ge t p hge]
    exact (rawInterpolateToRim_radius_between t p (lt_of_lt_of_le (by norm_num) hge)).2.trans
      (max_eq_left hge).le

private def rightRawPointAt (W : E.RadialWindow) (t : unitInterval)
    (x : E.rightOpen W) : E.chartGuard :=
  ⟨rawRightClamp t (rightRawCoordinate E W x).val,W.upper_inside
    ((norm_rawRightClamp_le t _).trans (rightRawCoordinate_lt E W x).le)⟩

private theorem rightRawPointAt_in_total (W : E.RadialWindow) (t : unitInterval)
    (x : E.rightOpen W) :
    E.collarChart (rightRawPointAt E W t x) ∈ E.total := by
  let p := rightRawCoordinate E W x
  let q := rightRawPointAt E W t x
  by_cases h : ‖p.val.2‖ ≤ 2
  · have hqp : q = p := Subtype.ext (rawRightClamp_fixes_child t p.val h)
    change E.collarChart q ∈ _
    rw [hqp,rightRawCoordinate_read]
    exact x.val.property
  · apply E.collar_in_total_of_lower W
    have hr := (lt_of_not_ge h).le
    change W.lower ≤ ‖(rawRightClamp t p.val).2‖
    rw [rawRightClamp_of_ge t p.val hr]
    exact W.lower_lt.le.trans ((min_eq_right hr).ge.trans
      (rawInterpolateToRim_radius_between t p.val (lt_of_lt_of_le (by norm_num) hr)).1)

private theorem rightRawPointAt_in_right (W : E.RadialWindow) (t : unitInterval)
    (x : E.rightOpen W) :
    E.collarChart (rightRawPointAt E W t x) ∈
      E.openDisk W.upper :=
  (E.mem_openDisk_iff _ _).mpr
    ((norm_rawRightClamp_le t _).trans_lt (rightRawCoordinate_lt E W x))

/-- The actual right open set retracts radially onto its whole original
later closed shell. Its old shared torus remains pointwise fixed. -/
def rightClamp (W : E.RadialWindow) :
    C(unitInterval × E.rightOpen W,E.rightOpen W) :=
  ⟨fun p => ⟨⟨E.collarChart (rightRawPointAt E W p.1 p.2),
      rightRawPointAt_in_total E W p.1 p.2⟩,rightRawPointAt_in_right E W p.1 p.2⟩,by
    have h := continuous_rawRightClamp.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp ((rightRawCoordinate E W).continuous.comp continuous_snd)))
    exact ((E.collarChart.continuous.comp (h.subtype_mk _)).subtype_mk _).subtype_mk _⟩

theorem rightClamp_zero (W : E.RadialWindow) (x : E.rightOpen W) :
    E.rightClamp W (0,x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  change E.collarChart (rightRawPointAt E W 0 x) = x.val.val
  rw [show rightRawPointAt E W 0 x = rightRawCoordinate E W x from
    Subtype.ext (rawRightClamp_zero _),rightRawCoordinate_read]

theorem rightClamp_fixed (W : E.RadialWindow) (t : unitInterval)
    (x : E.rightOpen W) (hx : x.val.val ∈ E.newShell) :
    E.rightClamp W (t,x) = x := by
  have h : ‖(rightRawCoordinate E W x).val.2‖ ≤ 2 := by
    apply (E.collarChart_tube_iff _).mp
    rw [rightRawCoordinate_read]
    exact hx.1
  apply Subtype.ext
  apply Subtype.ext
  change E.collarChart (rightRawPointAt E W t x) = x.val.val
  rw [show rightRawPointAt E W t x = rightRawCoordinate E W x from
    Subtype.ext (rawRightClamp_fixes_child t _ h),rightRawCoordinate_read]

theorem rightClamp_terminal (W : E.RadialWindow) (x : E.rightOpen W) :
    (E.rightClamp W (1,x)).val.val ∈ E.newShell := by
  let p := rightRawCoordinate E W x
  let q := rightRawPointAt E W 1 x
  refine ⟨(E.collarChart_tube_iff q).mpr ?_,
    E.total_avoids_child_interiors (E.rightClamp W (1,x)).val.property⟩
  by_cases h : ‖p.val.2‖ ≤ 2
  · exact (norm_rawRightClamp_le 1 p.val).trans h
  · have hr := (lt_of_not_ge h).le
    change ‖(rawRightClamp 1 p.val).2‖ ≤ 2
    rw [rawRightClamp_of_ge 1 p.val hr,rawInterpolateToRim_terminal _ (lt_of_lt_of_le (by norm_num) hr)]

end Poincare4D.ActualFrontier.AntichainExpansion
