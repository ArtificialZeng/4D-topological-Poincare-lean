import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckConcreteStrips5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! From the actual quantitative cap isolation to strict exclusion of the
retained cores. The source parameter of the cap refers to the reparametrized
sphere (before applying its stretching map); no global injectivity of the
possibly immersed sphere is asserted or needed here. -/

set_option autoImplicit false
noncomputable section
open scoped Topology Manifold ContDiff BigOperators
open Set Metric Filter Poincare4DModern.Core Poincare4DModern.DiffTop
namespace Poincare4DModern.Outer

lemma mobiusBoostZ_eq_iff_sphere {μ : ℝ} (hμ : |μ|<1) {a b : SphereS2} :
    mobiusBoostZ μ a.1=mobiusBoostZ μ b.1 ↔ a=b := by
  constructor
  · intro he
    have h := congrArg (mobiusBoostZ (-μ)) he
    rw [mobiusBoostZ_comp_neg hμ,mobiusBoostZ_comp_neg hμ] at h
    exact Subtype.ext h
  · rintro rfl; rfl

lemma sphereLatStretch_eq_iff_sphere {d : ℝ} (hd : 0<d) {a b : SphereS2} :
    sphereLatStretch d a.1=sphereLatStretch d b.1 ↔ a=b := by
  constructor
  · intro he
    have h := congrArg (sphereLatStretch d⁻¹) he
    rw [sphereLatStretch_comp_inv hd,sphereLatStretch_comp_inv hd] at h
    exact Subtype.ext h
  · rintro rfl; rfl

/-- If q is the original lower-stereo chart coordinate of a retained G
point, it cannot equal the cap coordinate of any neck core parameter. -/
lemma neckRetained_G_coord_ne {δ : ℝ} (hδ : 0<δ) {u q : Euc 2}
    (hu : ‖u‖≤7/4) (b : SphereS2) (hb : -1/4<b.1 2)
    (hchart : neckSouthStereoInv q=mobiusBoostZ (mobiusSouthParam δ) b.1) :
    q ≠ δ • blendCapMap 0 u := by
  intro he
  have hu' : ‖u‖<3 := hu.trans_lt (by norm_num)
  rw [he,neckSouthStereoInv_scaledCap hδ hu'] at hchart
  let a : SphereS2 := ⟨smoothSouthCapDisk u,smoothSouthCapDisk_mem_sphere hu'⟩
  have hab : a=b := (mobiusBoostZ_eq_iff_sphere (a:=a) (b:=b) (mobiusSouthParam_abs_lt_one hδ)).mp hchart
  have hlat := smoothSouthCapDisk_removed_zone hu
  change a.1 2≤-1/4 at hlat
  rw [hab] at hlat
  linarith

lemma neckRetained_L_north_coord_ne {δ : ℝ} (hδ : 0<δ) {u q : Euc 2}
    (hu : ‖u‖≤7/4) (b : SphereS2) (hb : b.1 2<3/4)
    (hchart : neckGnomonicInv 1 q=sphereLatStretch δ⁻¹ b.1) :
    q ≠ δ • blendCapMap 1 u := by
  intro he
  have hu' : ‖u‖<3 := hu.trans_lt (by norm_num)
  rw [he,neckGnomonicInv_scaledNorthCap hδ hu'] at hchart
  let a : SphereS2 := ⟨smoothNorthCapDiskL u,smoothNorthCapDiskL_mem_sphere hu'⟩
  have hab : a=b := (sphereLatStretch_eq_iff_sphere (a:=a) (b:=b) (inv_pos.mpr hδ)).mp hchart
  have hlat := smoothNorthCapDiskL_removed_zone hu
  change 3/4≤a.1 2 at hlat
  rw [hab] at hlat
  linarith

lemma neckRetained_L_south_coord_ne {δ : ℝ} (hδ : 0<δ) {u q : Euc 2}
    (hu : ‖u‖≤7/4) (b : SphereS2) (hb : -3/4<b.1 2)
    (hchart : neckGnomonicInv (-1) q=sphereLatStretch δ⁻¹ b.1) :
    q ≠ δ • blendCapMap 1 u := by
  intro he
  have hu' : ‖u‖<3 := hu.trans_lt (by norm_num)
  rw [he,neckGnomonicInv_scaledSouthCap hδ hu'] at hchart
  let a : SphereS2 := ⟨smoothSouthCapDiskL u,smoothSouthCapDiskL_mem_sphere hu'⟩
  have hab : a=b := (sphereLatStretch_eq_iff_sphere (a:=a) (b:=b) (inv_pos.mpr hδ)).mp hchart
  have hlat := smoothSouthCapDiskL_removed_zone hu
  change a.1 2≤-3/4 at hlat
  rw [hab] at hlat
  linarith

namespace NeckBlendData_A6

/-- North tube: no collision with a retained G point anywhere inside
the fixed original endpoint chart. -/
theorem exists_neck1_avoid_retained_G (D : NeckBlendData_A6)
    (hH : Set.InjOn D.H₀ (Metric.ball 0 D.r_H))
    (hcap : ∀ δ u, D.cap₀ δ u=δ • blendCapMap 0 u) :
    ∃ a>0, a≤D.r_H ∧ ∃ d>0, ∀ δ, 0<δ → δ≤d →
      ∀ ε, 0<ε → ε≤D.ε → ∀ w : SphereS2, |w.1 2-1/2|≤1/8 →
      ∀ (q : Euc 2) (b : SphereS2), ‖q‖<a → -1/4<b.1 2 →
      neckSouthStereoInv q=mobiusBoostZ (mobiusSouthParam δ) b.1 →
      D.Φ_final δ (neckModelMapZ (1/2) ε (w.1,0)) ≠ D.H₀ (euc4IncL_A6 q) := by
  obtain ⟨a,ha,har,d,hd,hiso⟩ := D.exists_lower_core_collision_cap hH
  refine ⟨a,ha,har,d,hd,fun δ hδ hδle ε he he' w hw q b hq hb hchart hEq => ?_⟩
  let z := neckModelMapZ (1/2) ε (w.1,0)
  have hz : z∈D.B_cyl := D.neck_source_mem_cyl (Or.inl rfl) he he' w 0 (hw.trans (by norm_num)) (by simp <;> norm_num)
  obtain ⟨h₂,h₃,hu⟩ := neckModelMapZ_core_radius (ε:=ε) (Or.inl rfl) w hw
  obtain ⟨_,hqeq⟩ := hiso δ hδ hδle z hz h₂ h₃ q hq hEq
  rw [hcap] at hqeq
  exact neckRetained_G_coord_ne hδ hu b hb hchart hqeq

/-- South tube: retained negative G copy, written in unreflected
south chart coordinates. -/
theorem exists_neck2_avoid_retained_G (D : NeckBlendData_A6)
    (hH : Set.InjOn D.H₁ (Metric.ball 0 D.r_H))
    (hcap : ∀ δ u, D.cap₁ δ u=δ • blendCapMap 0 u) :
    ∃ a>0, a≤D.r_H ∧ ∃ d>0, ∀ δ, 0<δ → δ≤d →
      ∀ ε, 0<ε → ε≤D.ε → ∀ w : SphereS2, |w.1 2+1/2|≤1/8 →
      ∀ (q : Euc 2) (b : SphereS2), ‖q‖<a → -1/4<b.1 2 →
      neckSouthStereoInv q=mobiusBoostZ (mobiusSouthParam δ) b.1 →
      D.Φ_final δ (neckModelMapZ (-1/2) ε (w.1,0)) ≠ D.H₁ (euc4IncL_A6 q) := by
  obtain ⟨a,ha,har,d,hd,hiso⟩ := D.exists_upper_core_collision_cap hH
  refine ⟨a,ha,har,d,hd,fun δ hδ hδle ε he he' w hw q b hq hb hchart hEq => ?_⟩
  let z := neckModelMapZ (-1/2) ε (w.1,0)
  have hw' : |w.1 2-(-1/2)|≤1/8 := by simpa [show (-1/2:ℝ)= -(1/2) by ring,sub_neg_eq_add] using hw
  have hz : z∈D.B_cyl := D.neck_source_mem_cyl (Or.inr rfl) he he' w 0 (hw'.trans (by norm_num)) (by simp <;> norm_num)
  obtain ⟨h₂,h₃,hu⟩ := neckModelMapZ_core_radius (ε:=ε) (Or.inr rfl) w hw'
  obtain ⟨_,hqeq⟩ := hiso δ hδ hδle z hz h₂ h₃ q hq hEq
  rw [hcap] at hqeq
  exact neckRetained_G_coord_ne hδ hu b hb hchart hqeq

/-- North tube: retained L belt cannot collide inside the original
north-polar endpoint chart. -/
theorem exists_neck1_avoid_retained_L (D : NeckBlendData_A6)
    (hH : Set.InjOn D.H₁ (Metric.ball 0 D.r_H))
    (hcap : ∀ δ u, D.cap₁ δ u=δ • blendCapMap 1 u) :
    ∃ a>0, a≤D.r_H ∧ ∃ d>0, ∀ δ, 0<δ → δ≤d →
      ∀ ε, 0<ε → ε≤D.ε → ∀ w : SphereS2, |w.1 2-1/2|≤1/8 →
      ∀ (q : Euc 2) (b : SphereS2), ‖q‖<a → b.1 2<3/4 →
      neckGnomonicInv 1 q=sphereLatStretch δ⁻¹ b.1 →
      D.Φ_final δ (neckModelMapZ (1/2) ε (w.1,0)) ≠ D.H₁ (euc4IncL_A6 q) := by
  obtain ⟨a,ha,har,d,hd,hiso⟩ := D.exists_upper_core_collision_cap hH
  refine ⟨a,ha,har,d,hd,fun δ hδ hδle ε he he' w hw q b hq hb hchart hEq => ?_⟩
  let z := neckModelMapZ (1/2) ε (w.1,0)
  have hz : z∈D.B_cyl := D.neck_source_mem_cyl (Or.inl rfl) he he' w 0 (hw.trans (by norm_num)) (by simp <;> norm_num)
  obtain ⟨h₂,h₃,hu⟩ := neckModelMapZ_core_radius (ε:=ε) (Or.inl rfl) w hw
  obtain ⟨_,hqeq⟩ := hiso δ hδ hδle z hz h₂ h₃ q hq hEq
  rw [hcap] at hqeq
  exact neckRetained_L_north_coord_ne hδ hu b hb hchart hqeq

/-- South tube: retained L belt cannot collide inside the original
south-polar endpoint chart. -/
theorem exists_neck2_avoid_retained_L (D : NeckBlendData_A6)
    (hH : Set.InjOn D.H₀ (Metric.ball 0 D.r_H))
    (hcap : ∀ δ u, D.cap₀ δ u=δ • blendCapMap 1 u) :
    ∃ a>0, a≤D.r_H ∧ ∃ d>0, ∀ δ, 0<δ → δ≤d →
      ∀ ε, 0<ε → ε≤D.ε → ∀ w : SphereS2, |w.1 2+1/2|≤1/8 →
      ∀ (q : Euc 2) (b : SphereS2), ‖q‖<a → -3/4<b.1 2 →
      neckGnomonicInv (-1) q=sphereLatStretch δ⁻¹ b.1 →
      D.Φ_final δ (neckModelMapZ (-1/2) ε (w.1,0)) ≠ D.H₀ (euc4IncL_A6 q) := by
  obtain ⟨a,ha,har,d,hd,hiso⟩ := D.exists_lower_core_collision_cap hH
  refine ⟨a,ha,har,d,hd,fun δ hδ hδle ε he he' w hw q b hq hb hchart hEq => ?_⟩
  let z := neckModelMapZ (-1/2) ε (w.1,0)
  have hw' : |w.1 2-(-1/2)|≤1/8 := by simpa [show (-1/2:ℝ)= -(1/2) by ring,sub_neg_eq_add] using hw
  have hz : z∈D.B_cyl := D.neck_source_mem_cyl (Or.inr rfl) he he' w 0 (hw'.trans (by norm_num)) (by simp <;> norm_num)
  obtain ⟨h₂,h₃,hu⟩ := neckModelMapZ_core_radius (ε:=ε) (Or.inr rfl) w hw'
  obtain ⟨_,hqeq⟩ := hiso δ hδ hδle z hz h₂ h₃ q hq hEq
  rw [hcap] at hqeq
  exact neckRetained_L_south_coord_ne hδ hu b hb hchart hqeq

end NeckBlendData_A6

#print axioms NeckBlendData_A6.exists_neck1_avoid_retained_G
#print axioms NeckBlendData_A6.exists_neck2_avoid_retained_G
#print axioms NeckBlendData_A6.exists_neck1_avoid_retained_L
#print axioms NeckBlendData_A6.exists_neck2_avoid_retained_L

end Poincare4DModern.Outer
