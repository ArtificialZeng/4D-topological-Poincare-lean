import TypeIIOpenRoomTarget
import TypeIIStagePlacement
import DesignOpenCharts
import WhiteheadStages
import WhiteheadSpanningDiskFlat
import WhiteheadPlacedFlat

/-!
# CL-ACTUAL-TYPE-II-OPEN-ROOM: proofs

`E = levelProd ((mirror.trans Ψ).trans e) (refl ℝ)` is built from three pieces:
- the mirror homeomorphism of `S¹ × ℂ` for the flag `s ^^ true`;
- the S4d child homeomorphism `Ψ` with `Ψ (toPair b) = toPair (childChart (T.sign D v) k b)`
  (`childOpenChart_holds`);
- the S4d parent stage chart `e` at `(D, v)` with `{‖x.2‖ ≤ 2} ⊆ e.source` and
  `e (toPair a) = toPair (stdPath T D v a)` (`openStageChart_holds`).

On the prototype region, `Ψ` lands in `toPair '' interiorP` (`childChart_interior`), inside the source of `e`, so the
region lies in `E.source`, and there `E` is the same-child `stagePlacement` (`stagePlacement_of_le`). Flatness is
`isFlatTwoCell_boxLift` transported by the genuine `IsFlatTwoCell.image_of_openOn` (`WhiteheadPlacedFlat`).
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIOpenRoom

open Set Metric
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters)
open Poincare4D.ActualDepthDesign (stdPath)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualDesignOpenCharts (toPair)
open Poincare4D.ActualTypeIIStagePlacement (stagePlacement mirrorIf place stagePlacement_of_le)

/-! ### The mirror of `S¹ × ℂ` -/

/-- The mirror `(θ, w) ↦ (θ, conj w)` when the flag is set. -/
def mirrorH (m : Bool) : (Real.Angle × ℂ) ≃ₜ (Real.Angle × ℂ) :=
  if m then (Homeomorph.refl Real.Angle).prodCongr Complex.conjCLE.toHomeomorph else Homeomorph.refl _

theorem mirrorH_toPair (m : Bool) (b : Parameters) : mirrorH m (toPair b) = toPair (mirrorIf m b) := by
  cases m
  · rfl
  · rfl

/-! ### The open room -/

theorem exists_room (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) :
    ∃ E : OpenPartialHomeomorph Ambient Ambient,
      {x : Ambient | ‖x.2.2‖ ≤ 2} ⊆ E.source ∧
      (∀ x : Ambient, ‖x.2.2‖ ≤ 2 → E x = stagePlacement T D w x) ∧
      (∀ x ∈ E.source, (E x).2.1 = x.2.1) := by
  obtain ⟨Ψ, hΨ⟩ := Poincare4D.ActualDesignOpenCharts.childOpenChart_holds (T.sign D (T.children D w).1)
    (T.children D w).2
  obtain ⟨e, hes, hea, -⟩ := Poincare4D.ActualDesignOpenCharts.openStageChart_holds T D (T.children D w).1
  let m := T.sign D (T.children D w).1 (T.children D w).2 ^^ true
  let e3 : OpenPartialHomeomorph (Real.Angle × ℂ) (Real.Angle × ℂ) :=
    ((mirrorH m).toOpenPartialHomeomorph.trans Ψ.toOpenPartialHomeomorph).trans e
  let E : OpenPartialHomeomorph Ambient Ambient := levelProd e3 (Homeomorph.refl ℝ)
  -- the parameter of a region point
  have key : ∀ x : Ambient, ∀ h : ‖x.2.2‖ ≤ 2,
      Ψ (mirrorH m (x.1, x.2.2)) =
        toPair (Poincare4D.ActualDesignDatum.childChart (T.sign D (T.children D w).1) (T.children D w).2
          (mirrorIf m (x.1, ⟨x.2.2, mem_closedBall_zero_iff.2 h⟩))) := by
    intro x h
    rw [show ((x.1, x.2.2) : Real.Angle × ℂ) = toPair (x.1, ⟨x.2.2, mem_closedBall_zero_iff.2 h⟩) from rfl,
      mirrorH_toPair, hΨ]
  have hsrc : {x : Ambient | ‖x.2.2‖ ≤ 2} ⊆ E.source := by
    intro x hx
    have hx' : ‖x.2.2‖ ≤ 2 := hx
    show (x.1, x.2.2) ∈ e3.source
    simp only [e3, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source, univ_inter,
      preimage_univ, mem_preimage]
    show Ψ (mirrorH m (x.1, x.2.2)) ∈ e.source
    rw [key x hx']
    apply hes
    show ‖((Poincare4D.ActualDesignDatum.childChart _ _ _).2 : ℂ)‖ ≤ 2
    exact (Poincare4D.ActualDesignDatum.childChart_interior _ _ _).le
  refine ⟨E, hsrc, fun x hx => ?_, fun x _ => rfl⟩
  rw [stagePlacement_of_le T D w hx]
  have he3 : e3 (x.1, x.2.2) = toPair (place T D w (x.1, ⟨x.2.2, mem_closedBall_zero_iff.2 hx⟩)) := by
    show e (Ψ (mirrorH m (x.1, x.2.2))) = _
    rw [key x hx, hea]
    rfl
  show ((e3 (x.1, x.2.2)).1, x.2.1, (e3 (x.1, x.2.2)).2) = _
  rw [he3]
  rfl

theorem boxLift_spanDomain_region {W L : ℝ} :
    boxLift W L '' spanDomain ⊆ {x : Ambient | ‖x.2.2‖ ≤ 2} := by
  rintro _ ⟨p, hp, rfl⟩
  have h2 : (boxLift W L p).2.2 = (spanMap p).2 := congrArg Prod.snd (boxLift_proj W L p)
  show ‖(boxLift W L p).2.2‖ ≤ 2
  rw [h2]
  linarith [norm_spanMap_snd_le hp.1]

/-- **The actual ambient open-chart room** (frozen `stageOpenRoomTarget`). -/
theorem stageOpenRoom_holds : stageOpenRoomTarget := by
  intro T D w
  obtain ⟨E, hsrc, heq, hh⟩ := exists_room T D w
  exact ⟨E, hsrc, fun W L => boxLift_spanDomain_region.trans hsrc,
    fun L w₀ => (Poincare4D.ActualTypeIIStagePlacement.spanBox_subset_region L w₀).trans hsrc, heq, hh⟩

/-- **The placed ORIGINAL type II disk is a flat 2-cell** (frozen `placedDiskFlatTarget`). -/
theorem placedDiskFlat_holds : placedDiskFlatTarget := by
  intro T D w W hW L
  obtain ⟨E, hsrc, heq, -⟩ := exists_room T D w
  have hd : boxLift W L '' truncDisk 2 ⊆ {x : Ambient | ‖x.2.2‖ ≤ 2} := by
    rintro _ ⟨p, hp, rfl⟩
    exact Poincare4D.ActualTypeIIStagePlacement.boxLift_mem_region hp
  have hflat := Poincare4D.BingShrinking.Whitehead.IsFlatTwoCell.image_of_openOn
    (isFlatTwoCell_boxLift (R := 2) (by norm_num) le_rfl hW L) E.open_source
    (hd.trans hsrc) E.continuousOn E.injOn (fun V hV hVs => E.isOpen_image_of_subset_source hV hVs)
  have himg : E '' (boxLift W L '' truncDisk 2) = stagePlacement T D w '' (boxLift W L '' truncDisk 2) :=
    Set.image_congr fun x hx => heq x (hd hx)
  rwa [himg] at hflat

end Poincare4D.ActualTypeIIOpenRoom
