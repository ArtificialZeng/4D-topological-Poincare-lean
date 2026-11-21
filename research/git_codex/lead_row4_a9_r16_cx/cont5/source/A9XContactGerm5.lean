import A9XRightArmContact5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Metric Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open GlobalSelfPlumbing (normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)

private theorem literalContact_u_read {Q : LevelTree} (a : PortIndex Q 1)
    (r : ℝ) (hr : 0 < r ∧ r < 1) (p : S1 × S1)
    (w : coreExterior (FiniteKinkPorts.outerRadius (childCount Q 1 a)))
    (h : actualExtendedCore Q a w.val = A9A.inwardTorus Q r hr a p) :
    (coreExteriorCoordinates (FiniteKinkPorts.outerRadius_pos _) w).2.val = r := by
  obtain ⟨w',t,hw',_,h₁,h₂⟩ := literalContact_local_generator a r hr p w.val h
  have he : w' = w := Subtype.ext hw'
  subst w'
  have hFace : normalRadius < ThreeStageMeridian.faceRadius := by
    norm_num [ThreeStageMeridian.faceRadius,BoundaryPeriodicLocal.gap,normalRadius,portRadius]
  have hN : normalRadius ≠ 0 := by norm_num [normalRadius]
  have he := localFlow_right_norms (Q.sign 1 a.1 a.2) t
    (coreExteriorCoordinates (FiniteKinkPorts.outerRadius_pos _) w).2 (h₂.symm ▸ hFace)
  exact mul_right_cancel₀ hN (he.1.symm.trans h₁)

private theorem inwardTorus_ne_leftBendTaper {Q : LevelTree} (a : PortIndex Q 1)
    (r : ℝ) (hr : 0 < r ∧ r < 1) (p : S1 × S1) (u : unitInterval) (s : LeftBendParameter)
    (hu₀ : 0 < u.val) (hu₁ : u.val < 1) (hs : |s.val| ≤ bendWidth u.val) :
    (A9A.inwardTorus Q r hr a p).val ≠ leftBendLocalMotion a (0,u,s) := by
  intro h
  let x : strictStrip := ⟨_,leftBendRaw_strict 0 u hu₀ hu₁ hs⟩
  have hx : leftBendLocalMotion a (0,u,s) = strictStageRead a x :=
    rawCoreStage_strict a _ x.property
  have htor := inwardTorus_raw_snd_norm a r hr p
  rw [h,hx,coreRawRead_native] at htor
  change ‖(stripScaling (unscaleGenerator (leftBendRaw 0 u.val s.val))).2‖ = _ at htor
  rw [stripScaling_unscaleGenerator] at htor
  change ‖(u.val*normalRadius) • (Circle.exp (leftBendAngle 0 u.val s.val) : ℂ)‖ = _ at htor
  rw [norm_smul,Circle.norm_coe,mul_one,
    Real.norm_of_nonneg (mul_nonneg u.property.1 (by norm_num [normalRadius]))] at htor
  norm_num [ThreeStageMeridian.faceRadius,BoundaryPeriodicLocal.gap,normalRadius,portRadius] at htor
  linarith

private theorem inwardTorus_ne_rightBendTaper {Q : LevelTree} (a : PortIndex Q 1)
    (r : ℝ) (hr : 0 < r ∧ r < 1) (p : S1 × S1) (u : unitInterval) (s : LeftBendParameter)
    (hu₀ : 0 < u.val) (hu₁ : u.val < 1) (hs : |s.val| ≤ bendWidth u.val) :
    (A9A.inwardTorus Q r hr a p).val ≠ rightBendLocalMotion a (0,u,s) := by
  intro h
  let x : strictStrip := ⟨_,rightBendRaw_strict 0 u hu₀ hu₁ hs⟩
  have hx : rightBendLocalMotion a (0,u,s) = strictStageRead a x :=
    rawCoreStage_strict a _ x.property
  have htor := inwardTorus_raw_snd_norm a r hr p
  rw [h,hx,coreRawRead_native] at htor
  change ‖(stripScaling (unscaleGenerator (rightBendRaw 0 u.val s.val))).2‖ = _ at htor
  rw [stripScaling_unscaleGenerator] at htor
  have hl := (leftBendRaw_strict 0 u hu₀ hu₁ hs).1
  change ‖(8 : ℝ) • (leftBendRaw 0 u.val s.val).1‖ < 1 at hl
  rw [norm_smul,show ‖(8 : ℝ)‖ = 8 by norm_num] at hl
  change ‖KinkyPlumbing.planeTwist true (leftBendRaw 0 u.val s.val).1‖ = _ at htor
  rw [KinkyPlumbing.norm_planeTwist] at htor
  norm_num [ThreeStageMeridian.faceRadius,BoundaryPeriodicLocal.gap,normalRadius,portRadius] at htor
  linarith

theorem literalContact_off_joinTaper {Q : LevelTree} (a : PortIndex Q 1)
    (r : ℝ) (hr : 0 < r ∧ r < 1) (p : S1 × S1) (z : Plane)
    (h : actualExtendedCore Q a z = A9A.inwardTorus Q r hr a p) :
    z ∉ joinTaperSupport a := by
  let hR := FiniteKinkPorts.outerRadius_pos (childCount Q 1 a)
  have he (w : coreExterior (FiniteKinkPorts.outerRadius (childCount Q 1 a))) :
      (actualExtendedCore Q a w.val).val =
        extendedCoreCylinderStage Q a (coreExteriorCoordinates hR w) :=
    corePlaneMapStage_cylinder hR (extendedCoreDiskStage Q a) (extendedCoreCylinderStage Q a)
      (extendedCore_boundary_agrees Q a) w
  rintro (hall | hall)
  · obtain ⟨w,hw,rfl⟩ := hall
    have htor := (congrArg Subtype.val h).symm.trans (he w)
    rcases hw with ⟨q,_,hq⟩ | ⟨q,_,hq⟩
    · rw [← hq,← ordinaryJoinMotion_literal a false q.2 q.1] at htor
      exact ordinaryJoinMotion_ne_inwardTorus a false r hr p 0 q.2 q.1 htor.symm
    · rw [← hq,← ordinaryJoinMotion_literal a true q.2 q.1] at htor
      exact ordinaryJoinMotion_ne_inwardTorus a true r hr p 0 q.2 q.1 htor.symm
  · by_cases hb : Q.sign 1 a.1 a.2 = true
    · rw [if_pos hb] at hall
      obtain ⟨w,hw,rfl⟩ := hall
      have htor := (congrArg Subtype.val h).symm.trans (he w)
      have hu := literalContact_u_read a r hr p w h
      rcases hw with ⟨q,hq₀,hq⟩ | ⟨q,hq₀,hq⟩
      · have hq₂ : q.2.val = r := (congrArg (fun x : coreCylinderDomain Q a => x.2.val) hq).trans hu
        rw [← hq,← leftBendLocalMotion_literal a hb q.2 q.1] at htor
        exact inwardTorus_ne_leftBendTaper a r hr p q.2 q.1
          (hq₂.symm ▸ hr.1) (hq₂.symm ▸ hr.2) hq₀ htor
      · have hq₂ : q.2.val = r := (congrArg (fun x : coreCylinderDomain Q a => x.2.val) hq).trans hu
        rw [← hq,← rightBendLocalMotion_literal a hb q.2 q.1] at htor
        exact inwardTorus_ne_rightBendTaper a r hr p q.2 q.1
          (hq₂.symm ▸ hr.1) (hq₂.symm ▸ hr.2) hq₀ htor
    · simp [hb] at hall

theorem joinedCore_eq_literal_near_contact {Q : LevelTree} (a : PortIndex Q 1)
    (r : ℝ) (hr : 0 < r ∧ r < 1) (p : S1 × S1) (z : Plane)
    (h : joinedCore a z = A9A.inwardTorus Q r hr a p) :
    (joinedCore a : Plane → Complement Q) =ᶠ[𝓝 z] actualExtendedCore Q a := by
  have hl := (joinTrack_torus_incidence_iff a r hr 1 z p).mp h
  have hz := literalContact_off_joinTaper a r hr p z hl
  filter_upwards [(joinTaperSupport_closed a).isOpen_compl.mem_nhds hz] with w hw
  exact joinTrack_fixed_off_taper a 1 w hw

end Poincare4D.A9X
