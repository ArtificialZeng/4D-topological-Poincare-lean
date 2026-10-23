import PlumbingCylinderRadii

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualPlumbingMappingCylinder
open Set Metric Topology unitInterval
open GlobalSelfPlumbing
open KinkyPlumbing (closedCrossSet closedTube)

lemma cross_mem_of_norms (z : KinkyPlumbing.Ambient) (h1 : ‖z.1‖ ≤ portRadius)
    (h2 : ‖z.2‖ ≤ portRadius) (hm : min ‖z.1‖ ‖z.2‖ ≤ normalRadius) :
    z ∈ closedCrossSet normalRadius portRadius := by
  rcases le_total ‖z.1‖ ‖z.2‖ with h | h
  · exact Or.inr ⟨(min_eq_left h ▸ hm),h2⟩
  · exact Or.inl ⟨h1,(min_eq_right h ▸ hm)⟩

lemma boundary_norm_pos (q : CrossBoundary) : 0 < ‖q.val.val.1‖ ∧ 0 < ‖q.val.val.2‖ :=
  ⟨lt_of_lt_of_le (by norm_num) q.property.1,lt_of_lt_of_le (by norm_num) q.property.2⟩

/-- Explicit complex coordinates retain both original phases. -/
def modelRay (q : CrossBoundary) (s : ℝ) : KinkyPlumbing.Ambient :=
  ((radiusForward s ‖q.val.val.1‖ / ‖q.val.val.1‖) • q.val.val.1,
   (radiusForward s ‖q.val.val.2‖ / ‖q.val.val.2‖) • q.val.val.2)

lemma modelRay_norms (q : CrossBoundary) (t : PositiveTime) :
    ‖(modelRay q t.val).1‖ = radiusForward t.val ‖q.val.val.1‖ ∧
    ‖(modelRay q t.val).2‖ = radiusForward t.val ‖q.val.val.2‖ := by
  have hp := boundary_norm_pos q
  have h1 := radiusForward_pos t.property.1 t.property.2 q.property.1
  have h2 := radiusForward_pos t.property.1 t.property.2 q.property.2
  constructor
  · dsimp only [modelRay]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg h1.le hp.1.le)]
    exact div_mul_cancel₀ _ hp.1.ne'
  · dsimp only [modelRay]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg h2.le hp.2.le)]
    exact div_mul_cancel₀ _ hp.2.ne'

lemma modelRay_min (q : CrossBoundary) (t : PositiveTime) :
    min ‖(modelRay q t.val).1‖ ‖(modelRay q t.val).2‖ = t.val*normalRadius := by
  rw [(modelRay_norms q t).1,(modelRay_norms q t).2,
    radiusForward_min t.property.2,boundary_min,radiusForward_at_inner]

lemma modelRay_mem_cross (q : CrossBoundary) (t : PositiveTime) :
    modelRay q t.val ∈ closedCrossSet normalRadius portRadius := by
  apply cross_mem_of_norms
  · rw [(modelRay_norms q t).1]
    exact radiusForward_le_outer t.property.2 (cross_norm_bounds q.val).1
  · rw [(modelRay_norms q t).2]
    exact radiusForward_le_outer t.property.2 (cross_norm_bounds q.val).2.1
  · rw [modelRay_min]
    nlinarith [t.property.2,show (0 : ℝ) < normalRadius by norm_num]

def modelForward (p : CrossBoundary × PositiveTime) : CrossAway :=
  ⟨⟨modelRay p.1 p.2.val,modelRay_mem_cross p.1 p.2⟩,by
    constructor
    · apply norm_ne_zero_iff.mp
      rw [(modelRay_norms p.1 p.2).1]
      exact (radiusForward_pos p.2.property.1 p.2.property.2 p.1.property.1).ne'
    · apply norm_ne_zero_iff.mp
      rw [(modelRay_norms p.1 p.2).2]
      exact (radiusForward_pos p.2.property.1 p.2.property.2 p.1.property.2).ne'⟩

def inverseTimeValue (p : CrossAway) : ℝ := min ‖p.val.val.1‖ ‖p.val.val.2‖ / normalRadius

lemma inverseTime_pos (p : CrossAway) : 0 < inverseTimeValue p := by
  apply div_pos
  · exact lt_min (norm_pos_iff.mpr p.property.1) (norm_pos_iff.mpr p.property.2)
  · norm_num

lemma inverseTime_le_one (p : CrossAway) : inverseTimeValue p ≤ 1 := by
  apply (div_le_iff₀ (show (0 : ℝ) < normalRadius by norm_num)).mpr
  simpa using (cross_norm_bounds p.val).2.2

def inverseTime (p : CrossAway) : PositiveTime := ⟨inverseTimeValue p,inverseTime_pos p,inverseTime_le_one p⟩

lemma recovered_min (p : CrossAway) :
    min (radiusRecover (inverseTimeValue p) ‖p.val.val.1‖)
      (radiusRecover (inverseTimeValue p) ‖p.val.val.2‖) = normalRadius := by
  rcases le_total ‖p.val.val.1‖ ‖p.val.val.2‖ with h | h
  · rw [min_eq_left (radiusRecover_mono (inverseTime_le_one p) h)]
    have hh : ‖p.val.val.1‖ ≤ normalRadius := by
      simpa [min_eq_left h] using (cross_norm_bounds p.val).2.2
    simpa [inverseTimeValue,min_eq_left h] using radiusRecover_inner hh
  · rw [min_eq_right (radiusRecover_mono (inverseTime_le_one p) h)]
    have hh : ‖p.val.val.2‖ ≤ normalRadius := by
      simpa [min_eq_right h] using (cross_norm_bounds p.val).2.2
    simpa [inverseTimeValue,min_eq_right h] using radiusRecover_inner hh

lemma recovered_bounds (p : CrossAway) :
    (normalRadius ≤ radiusRecover (inverseTimeValue p) ‖p.val.val.1‖ ∧
      radiusRecover (inverseTimeValue p) ‖p.val.val.1‖ ≤ portRadius) ∧
    (normalRadius ≤ radiusRecover (inverseTimeValue p) ‖p.val.val.2‖ ∧
      radiusRecover (inverseTimeValue p) ‖p.val.val.2‖ ≤ portRadius) := by
  have hm := recovered_min p
  constructor
  · constructor
    · exact hm ▸ min_le_left _ _
    · simpa only [radiusRecover_outer (inverseTime_le_one p)] using
        radiusRecover_mono (inverseTime_le_one p) (cross_norm_bounds p.val).1
  · constructor
    · exact hm ▸ min_le_right _ _
    · simpa only [radiusRecover_outer (inverseTime_le_one p)] using
        radiusRecover_mono (inverseTime_le_one p) (cross_norm_bounds p.val).2.1

def inverseAmbient (p : CrossAway) : KinkyPlumbing.Ambient :=
  ((radiusRecover (inverseTimeValue p) ‖p.val.val.1‖ / ‖p.val.val.1‖) • p.val.val.1,
   (radiusRecover (inverseTimeValue p) ‖p.val.val.2‖ / ‖p.val.val.2‖) • p.val.val.2)

lemma inverseAmbient_norms (p : CrossAway) :
    ‖(inverseAmbient p).1‖ = radiusRecover (inverseTimeValue p) ‖p.val.val.1‖ ∧
    ‖(inverseAmbient p).2‖ = radiusRecover (inverseTimeValue p) ‖p.val.val.2‖ := by
  have hp1 := norm_pos_iff.mpr p.property.1
  have hp2 := norm_pos_iff.mpr p.property.2
  have hr := recovered_bounds p
  constructor
  · dsimp only [inverseAmbient]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (le_trans (by norm_num) hr.1.1) hp1.le)]
    exact div_mul_cancel₀ _ hp1.ne'
  · dsimp only [inverseAmbient]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (le_trans (by norm_num) hr.2.1) hp2.le)]
    exact div_mul_cancel₀ _ hp2.ne'

def inverseBoundary (p : CrossAway) : CrossBoundary :=
  ⟨⟨inverseAmbient p,by
    apply cross_mem_of_norms
    · rw [(inverseAmbient_norms p).1]; exact (recovered_bounds p).1.2
    · rw [(inverseAmbient_norms p).2]; exact (recovered_bounds p).2.2
    · rw [(inverseAmbient_norms p).1,(inverseAmbient_norms p).2,recovered_min]⟩,
  by
    constructor
    · rw [(inverseAmbient_norms p).1]; exact (recovered_bounds p).1.1
    · rw [(inverseAmbient_norms p).2]; exact (recovered_bounds p).2.1⟩

def modelInverse (p : CrossAway) : CrossBoundary × PositiveTime := (inverseBoundary p,inverseTime p)

lemma inverseTime_forward (q : CrossBoundary) (t : PositiveTime) :
    inverseTimeValue (modelForward (q,t)) = t.val := by
  change min ‖(modelRay q t.val).1‖ ‖(modelRay q t.val).2‖ / normalRadius = _
  rw [modelRay_min]
  exact mul_div_cancel_right₀ _ (by norm_num)

lemma modelInverse_forward (q : CrossBoundary) (t : PositiveTime) :
    modelInverse (modelForward (q,t)) = (q,t) := by
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · change (radiusRecover (inverseTimeValue (modelForward (q,t))) ‖(modelRay q t.val).1‖ /
        ‖(modelRay q t.val).1‖) • (modelRay q t.val).1 = q.val.val.1
      rw [inverseTime_forward,(modelRay_norms q t).1,radiusRecover_forward t.property.2]
      dsimp only [modelRay]
      rw [smul_smul]
      have hp := (boundary_norm_pos q).1.ne'
      have hf := (radiusForward_pos t.property.1 t.property.2 q.property.1).ne'
      have he : ‖q.val.val.1‖ / radiusForward t.val ‖q.val.val.1‖ *
          (radiusForward t.val ‖q.val.val.1‖ / ‖q.val.val.1‖) = 1 := by field_simp
      rw [he,one_smul]
    · change (radiusRecover (inverseTimeValue (modelForward (q,t))) ‖(modelRay q t.val).2‖ /
        ‖(modelRay q t.val).2‖) • (modelRay q t.val).2 = q.val.val.2
      rw [inverseTime_forward,(modelRay_norms q t).2,radiusRecover_forward t.property.2]
      dsimp only [modelRay]
      rw [smul_smul]
      have hp := (boundary_norm_pos q).2.ne'
      have hf := (radiusForward_pos t.property.1 t.property.2 q.property.2).ne'
      have he : ‖q.val.val.2‖ / radiusForward t.val ‖q.val.val.2‖ *
          (radiusForward t.val ‖q.val.val.2‖ / ‖q.val.val.2‖) = 1 := by field_simp
      rw [he,one_smul]
  · exact Subtype.ext (inverseTime_forward q t)

lemma modelForward_inverse (p : CrossAway) : modelForward (modelInverse p) = p := by
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · change (radiusForward (inverseTimeValue p) ‖(inverseAmbient p).1‖ /
      ‖(inverseAmbient p).1‖) • (inverseAmbient p).1 = p.val.val.1
    rw [(inverseAmbient_norms p).1,radiusForward_recover (inverseTime_le_one p)]
    dsimp only [inverseAmbient]
    rw [smul_smul]
    have hp := (norm_pos_iff.mpr p.property.1).ne'
    have hr := (lt_of_lt_of_le (show (0 : ℝ) < normalRadius by norm_num) (recovered_bounds p).1.1).ne'
    have he : ‖p.val.val.1‖ / radiusRecover (inverseTimeValue p) ‖p.val.val.1‖ *
        (radiusRecover (inverseTimeValue p) ‖p.val.val.1‖ / ‖p.val.val.1‖) = 1 := by field_simp
    rw [he,one_smul]
  · change (radiusForward (inverseTimeValue p) ‖(inverseAmbient p).2‖ /
      ‖(inverseAmbient p).2‖) • (inverseAmbient p).2 = p.val.val.2
    rw [(inverseAmbient_norms p).2,radiusForward_recover (inverseTime_le_one p)]
    dsimp only [inverseAmbient]
    rw [smul_smul]
    have hp := (norm_pos_iff.mpr p.property.2).ne'
    have hr := (lt_of_lt_of_le (show (0 : ℝ) < normalRadius by norm_num) (recovered_bounds p).2.1).ne'
    have he : ‖p.val.val.2‖ / radiusRecover (inverseTimeValue p) ‖p.val.val.2‖ *
        (radiusRecover (inverseTimeValue p) ‖p.val.val.2‖ / ‖p.val.val.2‖) = 1 := by field_simp
    rw [he,one_smul]

end Poincare4D.ActualPlumbingMappingCylinder
