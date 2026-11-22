import A9XNegativeSeamGerm4
import A9XPositiveStationary4
import A9XNegativePin4

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option linter.style.haveILetI false
open Set Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (leftParameter rightParameter gap)
open DifferentialGeometry.Topology (loopCircle)

private theorem leftBendTime_interior (s : LeftBendParameter) : 0 < (leftBendTime s).val ∧
    (leftBendTime s).val < 1 := by
  have hw := sub_pos.mpr (generatorParameter_width true)
  have hg : (1/64 : ℝ) < gap := by norm_num [gap,normalRadius,portRadius]
  change 0 < (Real.pi/2+s.val-leftParameter true)/(rightParameter true-leftParameter true) ∧
    (Real.pi/2+s.val-leftParameter true)/(rightParameter true-leftParameter true) < 1
  refine ⟨div_pos ?_ hw,(div_lt_one hw).mpr ?_⟩
  · change 0 < Real.pi/2+s.val-(Real.pi/2-gap)
    linarith [s.property.1]
  · change Real.pi/2+s.val-(Real.pi/2-gap) < (3*Real.pi/2+gap)-(Real.pi/2-gap)
    linarith [s.property.2,Real.pi_pos]

private theorem joinMark_ne_phase {Q : LevelTree} (a : PortIndex Q 1) (t : unitInterval)
    (ht : t.val < 1) :
    (FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (generatorLocalPhase t) ≠
      negativeJoinMark a := by
  intro h
  have he := (FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm.injective h
  change (((t.val/2 : ℝ)) : loopCircle) = ((1/2 : ℝ) : loopCircle) at he
  have h₁ : t.val/2 ∈ Ico (0 : ℝ) (0+1) :=
    ⟨by linarith [t.property.1],by linarith⟩
  have h₂ : (1/2 : ℝ) ∈ Ico (0 : ℝ) (0+1) := ⟨by norm_num,by norm_num⟩
  have ht' := (AddCircle.coe_eq_coe_iff_of_mem_Ico h₁ h₂).mp he
  linarith

theorem negativeJoinSource_off_bend_neighborhood {Q : LevelTree} (a : PortIndex Q 1) :
    negativeJoinSource a ∉ negativeBendNeighborhood a := by
  intro h
  obtain ⟨z,hz,he⟩ := h
  have ht : 0 < negativeJoinTime.val := by norm_num [negativeJoinTime]
  let q : coreExterior (FiniteKinkPorts.outerRadius (childCount Q 1 a)) :=
    ⟨negativeJoinSource a,bendSourcePoint_mem_exterior (negativeJoinMark a) negativeJoinTime ht⟩
  have heq : z = q := Subtype.ext he
  subst z
  change (coreExteriorCoordinates (FiniteKinkPorts.outerRadius_pos _) q).1 ∈
    leftBendClosedMark a ∪ rightBendClosedMark a at hz
  have hc : coreExteriorCoordinates (FiniteKinkPorts.outerRadius_pos _) q =
      (negativeJoinMark a,negativeJoinTime) := bendSourcePoint_coordinates _ _ ht
  rw [hc] at hz
  rcases hz with hL | hR
  · obtain ⟨s,hs⟩ := hL
    rw [leftBendMark_read] at hs
    exact joinMark_ne_phase a (leftBendTime s) (leftBendTime_interior s).2 hs
  · rw [rightBendClosedMark_eq_range] at hR
    obtain ⟨s,hs⟩ := hR
    rw [rightBendMark_read] at hs
    have hs' : (rightBendTime s).val < 1 := by
      rw [rightBendTime_read]
      linarith [(leftBendTime_interior s).1]
    exact joinMark_ne_phase a (rightBendTime s) hs' hs

/-- Any admissible closed support must also include the ordinary port
join. Its shape persists whenever the entire local source germ is fixed. -/
theorem negativePort_join_outside_R32 {Q : LevelTree} (S : SmoothStage Q 2)
    (B : BendNeighborhoodR32 Q) (a : PortIndex Q 1) (hb : Q.sign 1 a.1 a.2 = true)
    (hB : negativeJoinSource a ∉ B a) :
    IsEmpty (Row3GeometryR32 Q S B) := by
  letI := S.charts
  letI := S.manifold
  refine ⟨fun E => ?_⟩
  let f := E.core a
  let I := E.core_immersion a
  let z := negativeJoinSource a
  have hf (q : Plane) (hq : q ∉ B a) : f q = actualExtendedCore Q a q :=
    (E.core_track_one a q).symm.trans (E.core_track_fixed a 1 q hq)
  obtain ⟨y,w,V,hy,hyz,hVo,hyV,h₀,hV⟩ := negativeRightSeam_germ a hb
  have hzy : (f z).val = y.val :=
    congrArg Subtype.val ((hf z hB).trans hyz.symm)
  have hz : z ∈ I.source.regular := (E.core_regular a).symm ▸ mem_univ z
  obtain ⟨φ,hsrc,hφ⟩ := S.block_charts 1 one_le_two a.1 (some (rightPort a))
  have hw : w.val ∈ φ.source := hsrc.symm ▸ w.property
  have he : φ w.val = (f z).val := (hφ w.val w.property).trans (hy.symm.trans hzy.symm)
  obtain ⟨hN,hiN⟩ := stageCoreSheet_regular E.compatible I z hz φ w.val hw he
  let s := I.source.chart z
  let p := s z
  let G : Plane → Stage Q 2 := fun q => (f (s.symm q)).val
  let N : Plane → FourSpace := fun q => φ.symm (G q)
  have hzs : z ∈ s.source := I.source.mem_source z hz
  have hG : G p = y.val := by
    change (f (s.symm (s z))).val = _
    rw [s.left_inv hzs,hzy]
  have hss := s.continuousAt_symm (s.map_source hzs)
  have hGc : ContinuousAt G p :=
    (continuous_subtype_val.comp f.continuous).continuousAt.comp hss
  let j := φ.toOpenPartialHomeomorph
  have hNp : N p = w.val := by
    change j.symm (G p) = w.val
    rw [hG,← hzy,← he]
    exact j.left_inv hw
  have hshape : ∀ᶠ q in 𝓝 p, positiveRightShape a (N q) := by
    have hv : ∀ᶠ q in 𝓝 p, G q ∈ V :=
      hGc.preimage_mem_nhds (hVo.mem_nhds (hG.symm ▸ hyV))
    have hB' : ∀ᶠ q in 𝓝 p, s.symm q ∈ (B a)ᶜ := by
      apply hss.preimage_mem_nhds
      change (B a)ᶜ ∈ 𝓝 (s.symm (s z))
      rw [s.left_inv hzs]
      exact (E.bend_closed a).isOpen_compl.mem_nhds hB
    filter_upwards [hv,hB'] with q hq hqB
    have hQ : G q ∈ extendedCoreSet Q a := by
      change (f (s.symm q)).val ∈ _
      rw [hf _ hqB,← actualExtendedCore_image Q a]
      exact ⟨_,mem_range_self (s.symm q),rfl⟩
    obtain ⟨x,hx,hs'⟩ := hV _ hQ hq
    have hx' : G q = j x.val := hx.trans (hφ x.val x.property).symm
    change positiveRightShape a (j.symm (G q))
    rw [hx',j.left_inv (hsrc.symm ▸ x.property)]
    exact hs'
  exact positiveRightShape_no_C2_rank a (hN.of_le (by simp))
    (by change (N p).1.im = _; rw [hNp]; exact h₀) hshape hiN

theorem negativePinned_bend_only_R32_empty :
    IsEmpty (Row3GeometryR32 negativeUnaryTower negativePinnedR32.smoothStage negativeBendNeighborhood) :=
  negativePort_join_outside_R32 negativePinnedR32.smoothStage negativeBendNeighborhood negativeUnaryPort
    rfl (negativeJoinSource_off_bend_neighborhood negativeUnaryPort)

end Poincare4D.A9X
