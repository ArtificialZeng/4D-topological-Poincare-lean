import A9XLiteralContact5
import A9XPositiveIncidence3
import A9XJoinSpec5
import A9XNegativeIncidence4
import A9XPositiveLeftFlow5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Set Metric Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (longitudinal leftParameter rightParameter)
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)

private theorem circle_scaled_norm (k θ : ℝ) (hk : 0 ≤ k) :
    ‖k • (Circle.exp θ : ℂ)‖ = k := by
  rw [norm_smul,Real.norm_of_nonneg hk,Circle.norm_coe,mul_one]

theorem localFlow_right_norms (b : Bool) (t u : unitInterval)
    (h : normalRadius < ‖(generatorLocalFlowCoords b t u).2‖) :
    ‖(generatorLocalFlowCoords b t u).1‖ = u.val*normalRadius ∧
      ‖(generatorLocalFlowCoords b t u).2‖ =
        u.val*normalRadius+(2-u.val)*(longitudinal b t - if b then 3*Real.pi/2 else 0) := by
  let l := longitudinal b t
  have hm := BoundaryPeriodicLocal.longitudinal_mem b t
  have ht : generatorTimeAt b l hm = t := by
    apply BoundaryPeriodicCore.injective_longitudinal b
    exact generatorTimeAt_read b l hm
  have hn : 0 ≤ normalRadius := by norm_num [normalRadius]
  have h₀ := mul_nonneg u.property.1 hn
  have hU := mul_le_of_le_one_left hn u.property.2
  have ha : 0 ≤ 2-u.val := by linarith [u.property.2]
  rw [← ht] at h
  change ‖(generatorLocalFlowCoords b t u).1‖ = _ ∧
    ‖(generatorLocalFlowCoords b t u).2‖ = u.val*normalRadius+(2-u.val)*(l-if b then 3*Real.pi/2 else 0)
  cases b
  · rcases le_or_gt l 0 with hl | hl
    · rw [positiveFirstArm_flow _ hl hm,circle_scaled_norm _ _ h₀] at h
      exact (h.not_ge hU).elim
    · rw [← ht,positiveSecondArm_flow _ hl.le hm,circle_scaled_norm _ _ h₀,
        circle_scaled_norm _ _ (add_nonneg h₀ (mul_nonneg ha hl.le))]
      simp
  · rcases le_or_gt l (Real.pi/2) with hl | hl
    · rw [negativeLeft_flow _ hl hm,circle_scaled_norm _ _ h₀] at h
      exact (h.not_ge hU).elim
    · rcases le_or_gt l (3*Real.pi/2) with hr | hr
      · rw [negativeMiddle_flow _ hl.le hr hm,circle_scaled_norm _ _ h₀] at h
        exact (h.not_ge hU).elim
      · rw [← ht,negativeRight_flow _ hr.le hm,circle_scaled_norm _ _ h₀,
          circle_scaled_norm _ _ (add_nonneg h₀ (mul_nonneg ha (sub_nonneg.mpr hr.le)))]
        simp

/-- Uniqueness of the entire literal incidence, with both parameters
counted. This compares every pair of points of the inward torus and core. -/
theorem literalContact_unique {Q : LevelTree} (a : PortIndex Q 1) (r : ℝ) (hr : 0 < r ∧ r < 1)
    (p p' : S1 × S1) (z z' : Plane)
    (h : actualExtendedCore Q a z = A9A.inwardTorus Q r hr a p)
    (h' : actualExtendedCore Q a z' = A9A.inwardTorus Q r hr a p') :
    p = p' ∧ z = z' := by
  let R := FiniteKinkPorts.outerRadius_pos (childCount Q 1 a)
  let b := Q.sign 1 a.1 a.2
  obtain ⟨w,t,hw,ht,h₁,h₂⟩ := literalContact_local_generator a r hr p z h
  obtain ⟨w',t',hw',ht',h₁',h₂'⟩ := literalContact_local_generator a r hr p' z' h'
  let u := (coreExteriorCoordinates R w).2
  let u' := (coreExteriorCoordinates R w').2
  have hFace : normalRadius < ThreeStageMeridian.faceRadius := by
    norm_num [ThreeStageMeridian.faceRadius,BoundaryPeriodicLocal.gap,normalRadius,portRadius]
  have hN : normalRadius ≠ 0 := by norm_num [normalRadius]
  have hs := localFlow_right_norms b t u (h₂.symm ▸ hFace)
  have hs' := localFlow_right_norms b t' u' (h₂'.symm ▸ hFace)
  have hu : u.val = r := mul_right_cancel₀ hN (hs.1.symm.trans h₁)
  have hu' : u'.val = r := mul_right_cancel₀ hN (hs'.1.symm.trans h₁')
  have hη : longitudinal b t = longitudinal b t' := by
    have hh := hs.2.symm.trans (h₂.trans (h₂'.symm.trans hs'.2))
    rw [hu,hu'] at hh
    have he : (2-r)*(longitudinal b t-(if b then 3*Real.pi/2 else 0)) =
        (2-r)*(longitudinal b t'-(if b then 3*Real.pi/2 else 0)) :=
      add_left_cancel hh
    have hf := mul_left_cancel₀ (show 2-r ≠ 0 by linarith [hr.2]) he
    linarith
  have hT := BoundaryPeriodicCore.injective_longitudinal b hη
  have hW : w = w' := coreExteriorCoordinates_injective R (Prod.ext (ht.trans (hT ▸ ht'.symm))
    (Subtype.ext (hu.trans hu'.symm)))
  have hZ : z = z' := hw.symm.trans (hW ▸ hw')
  exact ⟨inwardTorus_parameter_injective a r hr (h.symm.trans (hZ ▸ h')),hZ⟩

theorem joinedCoreContact_unique {Q : LevelTree} (a : PortIndex Q 1) (r : ℝ) (hr : 0 < r ∧ r < 1)
    (p p' : S1 × S1) (z z' : Plane)
    (h : joinedCore a z = A9A.inwardTorus Q r hr a p)
    (h' : joinedCore a z' = A9A.inwardTorus Q r hr a p') : p = p' ∧ z = z' :=
  literalContact_unique a r hr p p' z z' ((joinTrack_torus_incidence_iff a r hr 1 z p).mp h)
    ((joinTrack_torus_incidence_iff a r hr 1 z' p').mp h')

theorem joinedCoreContact_existsUnique {Q : LevelTree} (a : PortIndex Q 1) :
    ∃! k : (S1 × S1) × Plane,
      A9A.inwardTorus Q Row34R3.witnessedRadius Row34R3.witnessedRadius_bounds a k.1 = joinedCore a k.2 := by
  let r := Row34R3.witnessedRadius
  let hr := Row34R3.witnessedRadius_bounds
  have he : ∃ p : S1 × S1, ∃ z : Plane,
      A9A.inwardTorus Q r hr a p = actualExtendedCore Q a z := by
    cases hb : Q.sign 1 a.1 a.2
    · exact positiveInwardTorus_incidence a hb
    · obtain ⟨z,hz⟩ := negativeInwardTorus_literal_incidence a hb
      exact ⟨_,z,hz⟩
  obtain ⟨p,z,h⟩ := he
  have h0 := ((joinTrack_torus_incidence_iff a r hr 1 z p).mpr h.symm).symm
  refine ⟨(p,z),h0,?_⟩
  rintro ⟨q,w⟩ hw
  obtain ⟨hp,hz⟩ := joinedCoreContact_unique a r hr q p w z hw.symm h0.symm
  exact Prod.ext hp hz

end Poincare4D.A9X
