import A9XNegativeProperTrack4

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option linter.style.haveILetI false
open Set Topology Metric
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open GlobalSelfPlumbing (normalRadius)
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)

private theorem leftBend_snd_lt (m u : unitInterval) (hu : u.val < 1) (s : ℝ) :
    ‖(leftBendRaw m.val u.val s).2‖ < normalRadius := by
  change ‖(u.val*normalRadius) • (Circle.exp (leftBendAngle m.val u.val s) : ℂ)‖ < normalRadius
  rw [norm_smul,Circle.norm_coe,mul_one,Real.norm_of_nonneg (mul_nonneg u.property.1 (by norm_num [normalRadius]))]
  exact mul_lt_of_lt_one_left (by norm_num [normalRadius]) hu

private theorem rightBend_snd_lt (m u : unitInterval) (hu₀ : 0 < u.val) (hu₁ : u.val < 1)
    {s : ℝ} (hs : |s| ≤ bendWidth u.val) :
    ‖(rightBendRaw m.val u.val s).2‖ < normalRadius := by
  have h := (leftBendRaw_strict m u hu₀ hu₁ hs).1
  change ‖(8 : ℝ) • (leftBendRaw m.val u.val s).1‖ < 1 at h
  rw [norm_smul,show ‖(8 : ℝ)‖ = 8 by norm_num] at h
  change ‖KinkyPlumbing.planeTwist true (leftBendRaw m.val u.val s).1‖ < normalRadius
  rw [KinkyPlumbing.norm_planeTwist]
  norm_num [normalRadius]
  linarith

private def RawInner {Q : LevelTree} (a : PortIndex Q 1) (z : Stage Q 2) : Prop :=
  ∃ x : strictStrip, z = strictStageRead a x ∧ ‖(stripScaling x.val).2‖ < normalRadius

private theorem stageRead_inner {Q : LevelTree} (a : PortIndex Q 1) (x : ClosedCoreCross)
    (hs : unscaleGenerator x.val ∈ strictStrip) (hn : ‖x.val.2‖ < normalRadius) :
    RawInner a (rawCoreStage a x) := by
  refine ⟨⟨_,hs⟩,rawCoreStage_strict a x hs,?_⟩
  change ‖(stripScaling (unscaleGenerator x.val)).2‖ < normalRadius
  rwa [stripScaling_unscaleGenerator]

private theorem leftBendLocalMotion_inner {Q : LevelTree} (a : PortIndex Q 1)
    (m u : unitInterval) (s : LeftBendParameter) (hu₀ : 0 < u.val) (hu₁ : u.val < 1)
    (hs : |s.val| ≤ bendWidth u.val) : RawInner a (leftBendLocalMotion a (m,u,s)) :=
  stageRead_inner a _ (leftBendRaw_strict m u hu₀ hu₁ hs) (leftBend_snd_lt m u hu₁ s.val)

private theorem rightBendLocalMotion_inner {Q : LevelTree} (a : PortIndex Q 1)
    (m u : unitInterval) (s : LeftBendParameter) (hu₀ : 0 < u.val) (hu₁ : u.val < 1)
    (hs : |s.val| ≤ bendWidth u.val) : RawInner a (rightBendLocalMotion a (m,u,s)) :=
  stageRead_inner a _ (rightBendRaw_strict m u hu₀ hu₁ hs) (rightBend_snd_lt m u hu₀ hu₁ hs)

private theorem fixed_or_inner_cylinder {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) (m : unitInterval) (p : coreCylinderDomain Q a)
    (hp : 0 < p.2.val) :
    negativeBendCylinderTrack a hs (m,p) = extendedCoreCylinderStage Q a p ∨
      (RawInner a (negativeBendCylinderTrack a hs (m,p)) ∧ RawInner a (extendedCoreCylinderStage Q a p)) := by
  rcases p with ⟨z,u⟩
  change 0 < u.val at hp
  rcases lt_or_ge u.val 1 with hlt | hge
  · by_cases hR : z ∈ rightBendOpenMark a
    · have hmark := rightBendOpenMark_subset a hR
      rw [rightBendClosedMark_eq_range] at hmark
      obtain ⟨s,he⟩ := hmark
      change rightBendMark a s = z at he
      subst z
      have hm := negativeBendCylinderTrack_right a hs m u s
      have h0 := rightBendLocalMotion_literal a hs u s
      rcases le_total (bendWidth u.val) |s.val| with h | h
      · exact Or.inl (hm.trans ((rightBendLocalMotion_fixed a m u s h).trans h0))
      · exact Or.inr ⟨hm.symm ▸ rightBendLocalMotion_inner a m u s hp hlt h,
          h0 ▸ rightBendLocalMotion_inner a 0 u s hp hlt h⟩
    · by_cases hL : z ∈ leftBendOpenMark a
      · obtain ⟨s,he⟩ := leftBendOpenMark_subset a hL
        change leftBendMark a s = z at he
        subst z
        have hm := negativeBendCylinderTrack_left a hs m u s
        have h0 := leftBendLocalMotion_literal a hs u s
        rcases le_total (bendWidth u.val) |s.val| with h | h
        · exact Or.inl (hm.trans ((leftBendLocalMotion_fixed a m u s h).trans h0))
        · exact Or.inr ⟨hm.symm ▸ leftBendLocalMotion_inner a m u s hp hlt h,
            h0 ▸ leftBendLocalMotion_inner a 0 u s hp hlt h⟩
      · exact Or.inl ((negativeBendCylinderTrack_off_right a hs m (z,u) hR).trans
          (leftBendCylinderTrack_off_open a hs m (z,u) hL))
  · left
    apply negativeBendCylinderTrack_edge_fixed a hs m (z,u)
    change bendWidth u.val = 0
    rw [le_antisymm u.property.2 hge]
    norm_num [bendWidth]

/-- Every change takes place in the strict chart, with the original and
rounded points both on the inner side of the torus's second radius. -/
theorem negativeBendCylinderTrack_fixed_or_inner {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) (m : unitInterval) (p : coreCylinderDomain Q a)
    (hp : 0 < p.2.val) :
    negativeBendCylinderTrack a hs (m,p) = extendedCoreCylinderStage Q a p ∨
    ∃ (x y : strictStrip), negativeBendCylinderTrack a hs (m,p) = strictStageRead a x ∧
      extendedCoreCylinderStage Q a p = strictStageRead a y ∧
      ‖(stripScaling x.val).2‖ < normalRadius ∧ ‖(stripScaling y.val).2‖ < normalRadius := by
  obtain h | ⟨⟨x,hx,hxN⟩,⟨y,hy,hyN⟩⟩ := fixed_or_inner_cylinder a hs m p hp
  · exact Or.inl h
  · exact Or.inr ⟨x,y,hx,hy,hxN,hyN⟩

theorem negativeCoreTrack_fixed_or_inner {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) (m : unitInterval) (z : Plane) :
    negativeCoreTrack a hs (m,z) = actualExtendedCore Q a z ∨
    ∃ (x y : strictStrip), (negativeCoreTrack a hs (m,z)).val = strictStageRead a x ∧
      (actualExtendedCore Q a z).val = strictStageRead a y ∧
      ‖(stripScaling x.val).2‖ < normalRadius ∧ ‖(stripScaling y.val).2‖ < normalRadius := by
  let hr := FiniteKinkPorts.outerRadius_pos (childCount Q 1 a)
  rcases le_total ‖z‖ (FiniteKinkPorts.outerRadius (childCount Q 1 a)) with hz | hz
  · left
    apply Subtype.ext
    let q := (⟨z,mem_closedBall_zero_iff.mpr hz⟩ :
      closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount Q 1 a)))
    have hl := negativeCoreTrack_disk a hs m q
    have hr' := corePlaneMapStage_disk hr (extendedCoreDiskStage Q a)
      (extendedCoreCylinderStage Q a) (extendedCore_boundary_agrees Q a) q
    exact hl.trans hr'.symm
  · let q := (⟨z,hz⟩ : coreExterior (FiniteKinkPorts.outerRadius (childCount Q 1 a)))
    have hl := negativeCoreTrack_cylinder a hs m q
    have hr' : (actualExtendedCore Q a z).val =
        extendedCoreCylinderStage Q a (coreExteriorCoordinates hr q) :=
      corePlaneMapStage_cylinder hr _ _ _ q
    obtain h | ⟨x,y,hx,hy,hxN,hyN⟩ := negativeBendCylinderTrack_fixed_or_inner a hs m
      (coreExteriorCoordinates hr q) (coreExteriorCoordinates_pos hr q)
    · exact Or.inl (Subtype.ext (hl.trans (h.trans hr'.symm)))
    · exact Or.inr ⟨x,y,hl.trans hx,hr'.trans hy,hxN,hyN⟩

end Poincare4D.A9X
