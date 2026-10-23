import AttachingCoreNDRTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualAttachingCoreNDR
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing ActualStageSpineRelativeCollapse

/-- Continuous cutoff, identically one on the entire original closed tube. -/
def cutoff (δ ρ r : ℝ) : I :=
  ⟨max 0 (min ((ρ-r)/(ρ-δ)) 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem cutoff_one {δ ρ r : ℝ} (h : δ < ρ) (hr : r ≤ δ) : cutoff δ ρ r = 1 := by
  apply Subtype.ext
  change max 0 (min ((ρ-r)/(ρ-δ)) 1) = 1
  have hh : 1 ≤ (ρ-r)/(ρ-δ) := (le_div_iff₀ (sub_pos.mpr h)).mpr (by linarith)
  rw [min_eq_right hh,max_eq_right zero_le_one]

theorem cutoff_zero {δ ρ r : ℝ} (h : δ < ρ) (hr : ρ ≤ r) : cutoff δ ρ r = 0 := by
  apply Subtype.ext
  change max 0 (min ((ρ-r)/(ρ-δ)) 1) = 0
  have hh : (ρ-r)/(ρ-δ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr h).le
  exact max_eq_left ((min_le_left _ _).trans hh)

def cutoffMap (δ ρ : ℝ) : C(ℝ,I) where
  toFun := cutoff δ ρ
  continuous_toFun := (continuous_const.max (((continuous_const.sub continuous_id).div_const
    (ρ-δ)).min continuous_const)).subtype_mk _

def distanceMap (δ : ℝ) (hδ : 0 < δ) : C(Plane,I) where
  toFun w := ⟨min (‖w‖ / δ) 1,le_min (div_nonneg (norm_nonneg _) hδ.le) zero_le_one,min_le_right _ _⟩
  continuous_toFun := ((continuous_norm.div_const δ).min continuous_const).subtype_mk _

theorem distanceMap_zero_iff (δ : ℝ) (hδ : 0 < δ) (w : Plane) :
    distanceMap δ hδ w = 0 ↔ w = 0 := by
  constructor
  · intro h
    have hh := congrArg Subtype.val h
    change min (‖w‖/δ) 1 = 0 at hh
    rcases (min_eq_iff.mp hh) with h | h
    · exact norm_eq_zero.mp ((div_eq_zero_iff.mp h.1).resolve_right hδ.ne')
    · norm_num at h
  · rintro rfl
    apply Subtype.ext
    simp [distanceMap]

theorem distanceMap_one (δ : ℝ) (hδ : 0 < δ) (w : Plane) (hw : δ ≤ ‖w‖) :
    distanceMap δ hδ w = 1 := by
  apply Subtype.ext
  exact min_eq_right ((le_div_iff₀ hδ).mpr (by simpa using hw))

theorem distanceMap_lt_one (δ : ℝ) (hδ : 0 < δ) (w : Plane)
    (hw : (distanceMap δ hδ w : ℝ) < 1) : ‖w‖ < δ := by
  change min (‖w‖/δ) 1 < 1 at hw
  exact (div_lt_one hδ).mp ((min_lt_iff.mp hw).resolve_right (lt_irrefl _))

def coordinateMotion (R δ ρ : ℝ) : C(I × TubeCoordinates R,TubeCoordinates R) where
  toFun p := (p.2.1,radialDisk R
    ⟨(p.1 : ℝ) * cutoff δ ρ ‖(p.2.2 : Plane)‖,
      mul_nonneg p.1.2.1 (cutoff _ _ _).2.1,
      (mul_le_mul_of_nonneg_left (cutoff _ _ _).2.2 p.1.2.1).trans (by simpa using p.1.2.2)⟩ p.2.2)
  continuous_toFun := (radialCoordinates R).continuous.comp
    (((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp ((cutoffMap δ ρ).continuous.comp
        (continuous_norm.comp (continuous_subtype_val.comp continuous_snd.snd))))).subtype_mk _ |>.prodMk continuous_snd)

theorem coordinateMotion_zero (R δ ρ : ℝ) (p : TubeCoordinates R) :
    coordinateMotion R δ ρ (0,p) = p := by
  refine Prod.ext ?_ ?_
  · rfl
  · apply Subtype.ext
    simp [coordinateMotion,radialDisk]

theorem coordinateMotion_center (R δ ρ : ℝ) (hR : 0 < R) (t : I) (z : loopCircle) :
    coordinateMotion R δ ρ (t,(z,⟨0,by simpa using hR⟩)) = (z,⟨0,by simpa using hR⟩) := by
  refine Prod.ext ?_ ?_
  · rfl
  · apply Subtype.ext
    simp [coordinateMotion,radialDisk]

theorem coordinateMotion_far (R δ ρ : ℝ) (h : δ < ρ) (t : I) (p : TubeCoordinates R)
    (hp : ρ ≤ ‖(p.2 : Plane)‖) : coordinateMotion R δ ρ (t,p) = p := by
  refine Prod.ext ?_ ?_
  · rfl
  · apply Subtype.ext
    simp [coordinateMotion,radialDisk,cutoff_zero h hp]

theorem coordinateMotion_near (R δ ρ : ℝ) (h : δ < ρ) (t : I) (p : TubeCoordinates R)
    (hp : ‖(p.2 : Plane)‖ ≤ δ) :
    coordinateMotion R δ ρ (t,p) = (p.1,radialDisk R t p.2) := by
  refine Prod.ext ?_ ?_
  · rfl
  · apply Subtype.ext
    simp [coordinateMotion,radialDisk,cutoff_one h hp]

end Poincare4D.ActualAttachingCoreNDR
