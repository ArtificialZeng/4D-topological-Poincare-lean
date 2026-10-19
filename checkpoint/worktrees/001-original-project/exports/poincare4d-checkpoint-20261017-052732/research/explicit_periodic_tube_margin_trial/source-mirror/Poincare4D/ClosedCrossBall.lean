import Poincare4D.CrossGauge

/-! The actual closed two-tube crossing is a Euclidean closed four-ball,
by an explicit radial map with an explicit inverse. Compactness supplies
inverse continuity after the radial identities; convexity is never used. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.ClosedCrossBall
open Set Metric Topology
open KinkyPlumbing

def radialMap (r R:ℝ) (p:Ambient) : E4 :=
  (crossGauge r R p/‖coordinates p‖) • coordinates p

def radialInverse (r R:ℝ) (y:E4) : Ambient :=
  (‖y‖/crossGauge r R (coordinates.symm y)) • coordinates.symm y

@[simp] theorem radialMap_zero (r R:ℝ) : radialMap r R 0=0 := by simp [radialMap]
@[simp] theorem radialInverse_zero (r R:ℝ) : radialInverse r R 0=0 := by simp [radialInverse]

theorem norm_radialMap {r R:ℝ} (hr:0<r) (hrR:r≤R) (p:Ambient) :
    ‖radialMap r R p‖=crossGauge r R p := by
  by_cases hp:p=0
  · simp [hp]
  · rw [radialMap,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (crossGauge_nonneg hr hrR p) (norm_nonneg _))]
    exact div_mul_cancel₀ _ (norm_coordinates_pos hp).ne'

theorem continuous_radialMap {r R:ℝ} (hr:0<r) (hrR:r≤R) : Continuous (radialMap r R) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp:p=0
  · subst p
    rw [ContinuousAt,radialMap_zero,tendsto_zero_iff_norm_tendsto_zero]
    simpa only [ContinuousAt,Function.comp_def,norm_radialMap hr hrR,crossGauge_zero] using
      ((continuous_crossGauge r R).continuousAt : ContinuousAt (crossGauge r R) 0)
  · exact (((continuous_crossGauge r R).continuousAt.div
      coordinates.continuous.continuousAt.norm (norm_coordinates_pos hp).ne').smul
        coordinates.continuous.continuousAt)

theorem radialInverse_radialMap {r R:ℝ} (hr:0<r) (hrR:r≤R) (p:Ambient) :
    radialInverse r R (radialMap r R p)=p := by
  by_cases hp:p=0
  · simp [hp]
  · have hg:crossGauge r R p≠0:=(crossGauge_pos hr hrR hp).ne'
    have hq:‖coordinates p‖≠0:=(norm_coordinates_pos hp).ne'
    unfold radialInverse
    rw [norm_radialMap hr hrR]
    change (crossGauge r R p/crossGauge r R
      (coordinates.symm ((crossGauge r R p/‖coordinates p‖) • coordinates p))) •
        coordinates.symm ((crossGauge r R p/‖coordinates p‖) • coordinates p)=p
    rw [coordinates_symm_smul,Homeomorph.symm_apply_apply,
      crossGauge_smul _ _ _ (div_nonneg (crossGauge_nonneg hr hrR p) (norm_nonneg _)),smul_smul]
    have h : crossGauge r R p/(crossGauge r R p/‖coordinates p‖*crossGauge r R p)*
        (crossGauge r R p/‖coordinates p‖)=1 := by field_simp
    rw [h,one_smul]

theorem crossGauge_radialInverse {r R:ℝ} (hr:0<r) (hrR:r≤R) (y:E4) :
    crossGauge r R (radialInverse r R y)=‖y‖ := by
  by_cases hy:y=0
  · simp [hy]
  · have hp:coordinates.symm y≠0 := by
      intro h
      have he:=congrArg coordinates h
      rw [Homeomorph.apply_symm_apply,coordinates_zero] at he
      exact hy he
    have hg:crossGauge r R (coordinates.symm y)≠0:=(crossGauge_pos hr hrR hp).ne'
    rw [radialInverse,crossGauge_smul _ _ _
      (div_nonneg (norm_nonneg _) (crossGauge_nonneg hr hrR _))]
    exact div_mul_cancel₀ _ hg

theorem radialMap_radialInverse {r R:ℝ} (hr:0<r) (hrR:r≤R) (y:E4) :
    radialMap r R (radialInverse r R y)=y := by
  by_cases hy:y=0
  · simp [hy]
  · have hp:coordinates.symm y≠0 := by
      intro h
      have he:=congrArg coordinates h
      rw [Homeomorph.apply_symm_apply,coordinates_zero] at he
      exact hy he
    have hg:crossGauge r R (coordinates.symm y)≠0:=(crossGauge_pos hr hrR hp).ne'
    have hn:‖y‖≠0:=norm_ne_zero_iff.mpr hy
    rw [radialMap,crossGauge_radialInverse hr hrR,radialInverse,coordinates_smul,
      Homeomorph.apply_symm_apply,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (norm_nonneg _) (crossGauge_nonneg hr hrR _)),smul_smul]
    have h : ‖y‖/(‖y‖/crossGauge r R (coordinates.symm y)*‖y‖)*
        (‖y‖/crossGauge r R (coordinates.symm y))=1 := by field_simp
    rw [h,one_smul]

def homeomorph {r R:ℝ} (hr:0<r) (hrR:r≤R) :
    closedCrossSet r R ≃ₜ closedBall (0:E4) 1 := by
  letI : CompactSpace (closedCrossSet r R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedCrossSet r R)
  let e : closedCrossSet r R ≃ closedBall (0:E4) 1 :=
    { toFun p:=⟨radialMap r R p,mem_closedBall_zero_iff.mpr
        ((norm_radialMap hr hrR p).trans_le ((mem_closedCrossSet_iff hr hrR p).mp p.property))⟩
      invFun y:=⟨radialInverse r R y,(mem_closedCrossSet_iff hr hrR _).mpr
        ((crossGauge_radialInverse hr hrR y).trans_le (mem_closedBall_zero_iff.mp y.property))⟩
      left_inv p:=Subtype.ext (radialInverse_radialMap hr hrR p)
      right_inv y:=Subtype.ext (radialMap_radialInverse hr hrR y) }
  have he : Continuous e := ((continuous_radialMap hr hrR).comp continuous_subtype_val).subtype_mk _
  exact he.homeoOfEquivCompactToT2

theorem homeomorph_apply {r R:ℝ} (hr:0<r) (hrR:r≤R) (p:closedCrossSet r R) :
    (homeomorph hr hrR p:E4)=radialMap r R p := rfl

theorem homeomorph_symm_apply {r R:ℝ} (hr:0<r) (hrR:r≤R) (y:closedBall (0:E4) 1) :
    ((homeomorph hr hrR).symm y:Ambient)=radialInverse r R y := rfl

theorem homeomorph_norm {r R:ℝ} (hr:0<r) (hrR:r≤R) (p:closedCrossSet r R) :
    ‖(homeomorph hr hrR p:E4)‖=crossGauge r R p := norm_radialMap hr hrR p

end Poincare4D.ClosedCrossBall
