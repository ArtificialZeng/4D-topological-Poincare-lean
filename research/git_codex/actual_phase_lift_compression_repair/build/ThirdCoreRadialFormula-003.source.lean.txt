import ThirdCoreRadialSource

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualThirdCoreTrack
open Set Metric Topology unitInterval
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)

/-- The actual SDR, not a replacement radial map. Both coordinates retain the
original marked generator phases. -/
theorem actual_radial_track (negative : Bool) (t : I) (r : ℝ) (hr : 1/8 < r) (hr' : r < 1/4) :
    LocalPlumbingRetraction.homotopyAmbient GlobalPlumbingRetraction.C (t, movingAmbient negative r) =
      ((trackRadii (t,r)).1 • ((crossingAngles negative).1 : ℂ),
       (trackRadii (t,r)).2 • ((crossingAngles negative).2 : ℂ)) := by
  have hr0 : 0 < r := by linarith
  have h1 : ‖(movingAmbient negative r).1‖ = 1/8 := by simp [movingAmbient,normalRadius]
  have h2 : ‖(movingAmbient negative r).2‖ = r := by
    simp [movingAmbient,abs_of_pos hr0]
  have hc1 : LocalPlumbingRetraction.coefficient GlobalPlumbingRetraction.C
      ‖(movingAmbient negative r).1‖ ‖(movingAmbient negative r).2‖ = 0 := by
    rw [h1,h2]
    have hn : 2 * (1/8-r) / (1/8) ≤ 0 := by linarith
    simp only [LocalPlumbingRetraction.coefficient,GlobalPlumbingRetraction.C]
    norm_num [normalRadius,portRadius,max_eq_left hn]
  have hc2 : LocalPlumbingRetraction.coefficient GlobalPlumbingRetraction.C
      ‖(movingAmbient negative r).2‖ ‖(movingAmbient negative r).1‖ = 2*(r-1/8)/r := by
    rw [h2,h1]
    have hpos : 0 ≤ 2*(r-1/8)/r := div_nonneg (by linarith) hr0.le
    have hle : 2*(r-1/8)/r ≤ 1 := (div_le_iff₀ hr0).mpr (by linarith)
    simp only [LocalPlumbingRetraction.coefficient,GlobalPlumbingRetraction.C]
    norm_num [normalRadius,portRadius,max_eq_right hpos,min_eq_right hle]
  simp only [LocalPlumbingRetraction.homotopyAmbient,AffineMap.lineMap_apply_module,
    LocalPlumbingRetraction.retractionAmbient,LocalPlumbingRetraction.scaled,
    Prod.fst_swap,Prod.snd_swap,hc1,hc2]
  apply Prod.ext <;> simp [movingAmbient,trackRadii,normalRadius]
  · ring
  · have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    field_simp [hrc]
    ring

/-- The original quotient track itself, with its literal original circle parameter. -/
theorem thirdCoreTrack_radial_formula (T : LevelTree) (w : Vertex T 2)
    (t : I) (r : ℝ) (hr : 1/8 < r) (hr' : r < 1/4) :
    ∃ p : GlobalSelfPlumbing.LocalPatch (T.sign 1 (T.children 1 w).1 (T.children 1 w).2),
      thirdCoreTrack T w t
          (radialSource (T.kinkCount 2 w) (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) r) =
        blockIn T 1 (T.children 1 w).1
          (FiniteKinkPlumbing.localInclusion (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 p) ∧
      KinkyPlumbing.closedRealization (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)
          (by norm_num : normalRadius ≤ portRadius) p =
        ((trackRadii (t,r)).1 • ((crossingAngles (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)).1 : ℂ),
         (trackRadii (t,r)).2 • ((crossingAngles (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)).2 : ℂ)) := by
  let negative := T.sign 1 (T.children 1 w).1 (T.children 1 w).2
  refine ⟨GlobalPlumbingRetraction.localHomotopy negative (t,movingPatch negative r hr hr'), ?_, ?_⟩
  · unfold thirdCoreTrack
    rw [original_attach_radial _ _ _ r hr hr', FiniteKinkRetraction.homotopyFun_local]
  · change ((KinkyPlumbing.closedPlumbingHomeomorph negative
      (by norm_num : normalRadius ≤ portRadius)
      (GlobalPlumbingRetraction.localHomotopy negative (t,movingPatch negative r hr hr'))) :
        KinkyPlumbing.Ambient) = _
    rw [GlobalPlumbingRetraction.localHomotopy, Homeomorph.apply_symm_apply]
    change LocalPlumbingRetraction.homotopyAmbient GlobalPlumbingRetraction.C
      (t,KinkyPlumbing.closedRealization negative _ (movingPatch negative r hr hr')) = _
    rw [moving_realization]
    exact actual_radial_track negative t r hr hr'

end Poincare4D.ActualThirdCoreTrack
