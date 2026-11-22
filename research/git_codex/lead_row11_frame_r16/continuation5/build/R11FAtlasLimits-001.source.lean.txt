import R11FInteriorObstruction
import R11FCalibration

noncomputable section

namespace Poincare4D.R11F

open Set Metric Topology TopologicalSpace
open scoped ContinuousMap

private def wallSide (M : WallModel) (A : Set Standard) : Set WallLevel :=
  (fun x : WallLevel => M.ref x.val) ⁻¹' A

private def wallCenterAtR (M : WallModel) : C(disk (2*(1/2 : ℝ)),WallLevel) :=
  M.center.comp ⟨fun z => ⟨z.val,by convert z.property using 1 <;> norm_num⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- A native chart of the entire return and one coherent adapted perimeter
chart do not force an atlas across the intervening shadow. -/
theorem wallModel_lacks_relative_atlas (M : WallModel) (p q : WallLevel) :
    ¬ Nonempty (RelativeProductAtlas (1/2 : ℝ) (1/8 : ℝ) M.returned (wallCenterAtR M)
      (wallSide M modelD) (wallSide M modelA) p q) := by
  rintro ⟨T⟩
  apply wallModel_no_chart_on_disk M
  refine ⟨T.param.trans T.adapted.chart,?_⟩
  rintro _ ⟨z,rfl⟩
  let y : disk (2*(1/2 : ℝ)) := ⟨z.val,by convert z.property using 1 <;> norm_num⟩
  have hz : (y.val,(0:ℂ)) ∈ disk (2*(1/2 : ℝ)) ×ˢ disk (1/8 : ℝ) :=
    ⟨y.property,mem_closedBall_self (by norm_num)⟩
  have hs : (y.val,0) ∈ (T.param.trans T.adapted.chart).source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨T.domain hz,T.adapted.room (T.in_room hz)⟩
  have h := (T.param.trans T.adapted.chart).map_source hs
  change T.adapted.chart (T.param (y.val,0)) ∈ _ at h
  rw [T.center_eq (by norm_num) y] at h
  exact h

theorem wallModel_lacks_annular_phase_read (M : WallModel) :
    ¬ Nonempty (RelativePhaseRead (1/2 : ℝ) (1/8 : ℝ) M.returned (wallCenterAtR M)
      (wallSide M modelD) (wallSide M modelA)) := by
  rintro ⟨K⟩
  obtain ⟨z,hz₁,hz₂,hzw⟩ := M.shell_point
  let a : annulus (1/2 : ℝ) := ⟨z.val,hz₁.le,by convert hz₂.le using 1 <;> norm_num⟩
  obtain ⟨hs,he⟩ := K.center_read a
  have ha : wallCenterAtR M (annulusInDisk a) = M.center z :=
    congrArg M.center (Subtype.ext rfl)
  have hw := K.tube.map_source hs
  rw [he,ha,hzw] at hw
  exact wallPoint_no_chart K.tube hw

/-- Keep the positive return radius, the one open perimeter chart and both
exact contacts in the obstruction example. -/
theorem return_and_perimeter_without_relative_atlas :
    ∃ M : WallModel,
      (∃ E : OpenPartialHomeomorph Standard WallLevel,
        (∀ z : disk 1, ‖z.val‖ = 1 → M.center z ∈ E.target) ∧
        ∀ x ∈ E.source,
          (E x ∈ wallSide M modelD ↔ x ∈ modelD) ∧
          (E x ∈ wallSide M modelA ↔ x ∈ modelA)) ∧
      ∀ p q : WallLevel, ¬ Nonempty (RelativeProductAtlas (1/2 : ℝ) (1/8 : ℝ)
        M.returned (wallCenterAtR M) (wallSide M modelD) (wallSide M modelA) p q) := by
  obtain ⟨M⟩ := wallModel_nonempty
  exact ⟨M,wallModel_adapted_perimeter M,wallModel_lacks_relative_atlas M⟩

end Poincare4D.R11F
