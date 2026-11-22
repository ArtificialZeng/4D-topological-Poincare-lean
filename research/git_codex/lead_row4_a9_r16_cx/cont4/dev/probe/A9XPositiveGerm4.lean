import A9XPositiveSeam4

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open Set Metric Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (leftParameter rightParameter gap longitudinal)
open DifferentialGeometry.Topology (loopCircle)

private def phaseBand : Set ℝ := Ioo (7/16) (9/16)
private def timeBand : Set unitInterval := {u | (1/3 : ℝ) < u.val ∧ u.val < 2/3}

private def seamParameter {Q : LevelTree} (a : PortIndex Q 1) (s : ℝ)
    (u : unitInterval) : coreCylinderDomain Q a :=
  ((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (s : loopCircle),u)

private def seamParameterSet {Q : LevelTree} (a : PortIndex Q 1) : Set (coreCylinderDomain Q a) :=
  ((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm ''
    (((↑) : ℝ → loopCircle) '' phaseBand)) ×ˢ timeBand

private theorem seamParameterSet_open {Q : LevelTree} (a : PortIndex Q 1) :
    IsOpen (seamParameterSet a) := by
  have hop : IsOpenMap ((↑) : ℝ → loopCircle) := QuotientAddGroup.isOpenMap_coe
  have hot : IsOpen timeBand :=
    (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  exact ((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm.isOpenMap _
    (hop _ isOpen_Ioo)).prod hot

private theorem seamParameter_mem {Q : LevelTree} (a : PortIndex Q 1) {s : ℝ} {u : unitInterval}
    (hs : s ∈ phaseBand) (hu : u ∈ timeBand) : seamParameter a s u ∈ seamParameterSet a :=
  ⟨⟨_,⟨s,hs,rfl⟩,rfl⟩,hu⟩

private theorem seamParameter_of_mem {Q : LevelTree} (a : PortIndex Q 1)
    (q : coreCylinderDomain Q a) (hq : q ∈ seamParameterSet a) :
    ∃ s ∈ phaseBand, q = seamParameter a s q.2 ∧ q.2 ∈ timeBand := by
  rcases hq with ⟨⟨_,⟨s,hs,rfl⟩,he⟩,hu⟩
  exact ⟨s,hs,Prod.ext he.symm rfl,hu⟩

def positiveRightShape {Q : LevelTree} (a : PortIndex Q 1) (x : FourSpace) : Prop :=
  x.2.re = 0 ∧
  ((x.1.im ≤ portRadius ∧ x.1.re = (FiniteKinkPorts.center (rightPort a)).re) ∨
  ∃ d ∈ Ioo (0 : ℝ) (1/8),
    x.1.re = (FiniteKinkPorts.center (rightPort a)).re + (6*d^2-4*d^3) ∧
    x.1.im = portRadius + 3*portRadius*d*(1-d))

private theorem rightLocal_read {Q : LevelTree} (a : PortIndex Q 1)
    (ha : Q.sign 1 a.1 a.2 = false) {s : ℝ} (hs : s ∈ phaseBand)
    (hh : s ≤ 1/2) (u : unitInterval) (hu : u ∈ timeBand) :
    ∃ (x : ThreeStageSmoothAtlas.blockSrc (some (rightPort a))),
      extendedCoreCylinderStage Q a (seamParameter a s u) =
        blockIn Q 2 1 one_le_two a.1
          (ThreeStageSmoothAtlas.blockMap (Q.sign 1 a.1) (some (rightPort a)) x).val ∧
        positiveRightShape a x.val := by
  let t : unitInterval := ⟨2*s,by linarith [hs.1],by linarith⟩
  let l := longitudinal false t
  have hl : l = -gap + (2*gap)*(2*s) := by
    simp only [l,longitudinal,AffineMap.lineMap_apply_ring',leftParameter,rightParameter,
      Bool.false_eq_true,ite_false,t]
    ring
  have hgl : 0 < gap := BoundaryPeriodicLocal.gap_pos
  have hpos : 0 ≤ l := by rw [hl]; nlinarith [hs.1]
  have hm := BoundaryPeriodicLocal.longitudinal_mem false t
  have hn : l ≤ gap := hm.2
  have htime : generatorTimeAt false l hm = t := by
    apply BoundaryPeriodicCore.injective_longitudinal false
    rw [generatorTimeAt_read]
  let w := rightPortLocalRaw a l u
  let k := u.val * normalRadius + (2-u.val)*l
  have hk₀ : 0 ≤ k := by
    unfold k
    exact add_nonneg (mul_nonneg u.property.1 (by norm_num)) (mul_nonneg (by linarith [u.property.2]) hpos)
  have hk₁ : k ≤ portRadius := by
    have hmu := mul_le_mul_of_nonneg_left hn (show 0 ≤ 2-u.val by linarith [u.property.2])
    dsimp [k]
    norm_num [normalRadius,portRadius,gap] at *
    linarith
  have hmem : w ∈ ThreeStageSmoothAtlas.blockSrc (some (rightPort a)) := by
    change dist (_ + k • Complex.I) (FiniteKinkPorts.center (rightPort a)) < 1/2 ∧
      ‖(u.val * normalRadius) • Complex.I‖ < normalRadius
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,norm_smul,Complex.norm_I,mul_one,mul_one,
      Real.norm_of_nonneg hk₀,Real.norm_of_nonneg (mul_nonneg u.property.1 (by norm_num))]
    have hu' : u.val < 1 := hu.2.trans (by norm_num)
    exact ⟨hk₁.trans_lt (by norm_num [portRadius]),
      (mul_lt_mul_of_pos_right hu' (by norm_num : 0 < normalRadius)).trans_eq (one_mul _)⟩
  have heq : localCylinderPortParam a t u = seamParameter a s u := by
    change ((FiniteOuterCoordinates.circleCoordinate _).symm ((t.val/2 : ℝ) : loopCircle),u) = _
    have h : t.val/2 = s := by change 2*s/2 = s; ring
    rw [h]
    rfl
  refine ⟨⟨w,hmem⟩,?_,?_⟩
  · have h := positiveRightPort_chart_read a ha l hpos hm u hmem
    rw [htime,heq] at h
    exact h
  · refine ⟨?_,Or.inl ⟨?_,?_⟩⟩
    · change ((u.val * normalRadius) • Complex.I).re = 0
      simp
    · change (FiniteKinkPorts.center (rightPort a) + k • Complex.I).im ≤ portRadius
      simpa [FiniteKinkPorts.center,Complex.add_im] using hk₁
    · change (FiniteKinkPorts.center (rightPort a) + k • Complex.I).re = _
      simp

private theorem outsideNormBounds (d : ℝ) (hd : d ∈ Ioo (0 : ℝ) (1/8)) :
    ‖BoundaryPeriodicOutside.gamma (1-d) 0‖ ≤ 3/2 ∧
      portRadius ≤ ‖BoundaryPeriodicOutside.gamma (1-d) 0 + 1‖ ∧
      ‖BoundaryPeriodicOutside.gamma (1-d) 0 + 1‖ < 1/2 := by
  obtain ⟨hR,hI⟩ := outsideRightSeam_polynomial d
  have hx : 0 ≤ 6*d^2 - 4*d^3 := by
    rw [show 6*d^2-4*d^3 = d^2*(6-4*d) by ring]
    exact mul_nonneg (sq_nonneg _) (by linarith [hd.2])
  have hx' : 6*d^2-4*d^3 ≤ 3/32 := by
    have hd2 := mul_self_le_mul_self hd.1.le hd.2.le
    have hd3 := pow_nonneg hd.1.le 3
    nlinarith
  have hy : 0 < 3*portRadius*d*(1-d) :=
    mul_pos (mul_pos (by norm_num [portRadius]) hd.1) (by linarith [hd.2])
  have hy' : 3*portRadius*d*(1-d) ≤ 3/32 := by
    norm_num [portRadius] at *
    nlinarith [hd.2, sq_nonneg d]
  let z := BoundaryPeriodicOutside.gamma (1-d) 0
  change ‖z‖ ≤ 3/2 ∧ portRadius ≤ ‖z+1‖ ∧ ‖z+1‖ < 1/2
  have hr : z.re = -1 + 6*d^2-4*d^3 := hR
  have hi : z.im = portRadius + 3*portRadius*d*(1-d) := hI
  have hypos : 0 ≤ portRadius + 3*portRadius*d*(1-d) :=
    add_nonneg (by norm_num [portRadius]) hy.le
  refine ⟨(Complex.norm_le_abs_re_add_abs_im z).trans ?_,?_,
    (Complex.norm_le_abs_re_add_abs_im (z+1)).trans_lt ?_⟩
  · rw [hr,hi,abs_of_nonpos (by linarith),abs_of_nonneg hypos]
    norm_num [portRadius] at *
    linarith
  · have he := Complex.im_le_norm (z+1)
    rw [Complex.add_im,Complex.one_im,add_zero,hi] at he
    linarith
  · rw [Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,add_zero,hr,hi,
      abs_of_nonneg (by linarith),abs_of_nonneg hypos]
    norm_num [portRadius] at *
    linarith

private theorem rightOutside_read {Q : LevelTree} (a : PortIndex Q 1) {s : ℝ}
    (hs : s ∈ phaseBand) (hh : 1/2 < s) (u : unitInterval) (hu : u ∈ timeBand) :
    ∃ (x : ThreeStageSmoothAtlas.blockSrc (some (rightPort a))),
      extendedCoreCylinderStage Q a (seamParameter a s u) =
        blockIn Q 2 1 one_le_two a.1
          (ThreeStageSmoothAtlas.blockMap (Q.sign 1 a.1) (some (rightPort a)) x).val ∧
        positiveRightShape a x.val := by
  let d := 2*s-1
  have hd : d ∈ Ioo (0 : ℝ) (1/8) := ⟨by dsimp [d]; linarith,by dsimp [d]; linarith [hs.2]⟩
  let t : unitInterval := ⟨1-d,by linarith [hd.2],by linarith [hd.1]⟩
  have ht : t.val < 1 := by change 1-d < 1; linarith [hd.1]
  obtain ⟨hb₀,hb₁,hb₂⟩ := outsideNormBounds d hd
  let w := generatorOutsideRaw a t u
  have hread : w = (FiniteKinkGeneratorTubes.blockCenter a.2 + BoundaryPeriodicOutside.gamma (1-d) 0,
      (u.val * normalRadius) • Complex.I) := generatorOutsideRaw_read a t u hb₀
  have hc : FiniteKinkPorts.center (rightPort a) = FiniteKinkGeneratorTubes.blockCenter a.2 - 1 := by
    rw [rightPort,← FiniteKinkGeneratorTubes.center_formula]
    simp [GlobalSelfPlumbing.center,sub_eq_add_neg]
  have ha : dist w.1 (FiniteKinkPorts.center (rightPort a)) =
      ‖BoundaryPeriodicOutside.gamma (1-d) 0 + 1‖ := by
    rw [hread,hc]
    change dist (FiniteKinkGeneratorTubes.blockCenter a.2 + BoundaryPeriodicOutside.gamma (1-d) 0)
      (FiniteKinkGeneratorTubes.blockCenter a.2 + (-1)) = _
    rw [dist_add_left,dist_eq_norm,sub_neg_eq_add]
  have hsrc : w ∈ ThreeStageSmoothAtlas.blockSrc (some (rightPort a)) := by
    refine ⟨ha.trans_lt hb₂,?_⟩
    rw [hread]
    change ‖(u.val * normalRadius) • Complex.I‖ < normalRadius
    rw [norm_smul,Real.norm_of_nonneg (mul_nonneg u.property.1 (by norm_num)),Complex.norm_I,mul_one]
    have htau : u.val < 1 := hu.2.trans (by norm_num)
    exact (mul_lt_mul_of_pos_right htau (by norm_num : 0 < normalRadius)).trans_eq (one_mul _)
  refine ⟨⟨w,hsrc⟩,?_,?_⟩
  · have hstage := generatorOutside_chart_read a t u ht hsrc (ha.symm ▸ hb₁)
    have hphase : generatorOutsidePhase t = (s : loopCircle) := by
      unfold generatorOutsidePhase
      change ((1 - (1-d)/2 : ℝ) : loopCircle) = _
      rw [show 1 - (1-d)/2 = s by dsimp [d]; ring]
    rwa [hphase] at hstage
  · change positiveRightShape a w
    rw [hread]
    refine ⟨by simp,Or.inr ⟨d,hd,?_,?_⟩⟩
    · rw [hc,Complex.add_re,Complex.sub_re,Complex.one_re,(outsideRightSeam_polynomial d).1]
      ring
    · rw [Complex.add_im,(outsideRightSeam_polynomial d).2]
      simp [FiniteKinkGeneratorTubes.blockCenter]

theorem positiveRightSeam_germ {Q : LevelTree} (a : PortIndex Q 1) (ha : Q.sign 1 a.1 a.2 = false) :
    ∃ (y : Complement Q) (x : ThreeStageSmoothAtlas.blockSrc (some (rightPort a))) (V : Set (Stage Q 2)),
      y.val = blockIn Q 2 1 one_le_two a.1
        (ThreeStageSmoothAtlas.blockMap (Q.sign 1 a.1) (some (rightPort a)) x).val ∧
      y.val ∈ extendedCoreSet Q a ∧ IsOpen V ∧ y.val ∈ V ∧
      x.val.1.im = portRadius ∧
      ∀ z ∈ extendedCoreSet Q a, z ∈ V →
        ∃ w : ThreeStageSmoothAtlas.blockSrc (some (rightPort a)),
          z = blockIn Q 2 1 one_le_two a.1
            (ThreeStageSmoothAtlas.blockMap (Q.sign 1 a.1) (some (rightPort a)) w).val ∧
          positiveRightShape a w.val := by
  let u : unitInterval := ⟨1/2,by norm_num,by norm_num⟩
  have hs : (1/2 : ℝ) ∈ phaseBand := ⟨by norm_num,by norm_num⟩
  have hu : u ∈ timeBand := ⟨by norm_num [u],by norm_num [u]⟩
  let p := seamParameter a (1/2) u
  have hp₀ : 0 < p.2.val := by change (0 : ℝ) < 1/2; norm_num
  have hp₁ : p.2.val < 1 := by change (1/2 : ℝ) < 1; norm_num
  let y : Complement Q := ⟨extendedCoreCylinderStage Q a p,
    extendedCoreCylinderStage_off Q a p.1 p.2 hp₀⟩
  obtain ⟨V,hVo,hVp,hV⟩ := extendedCore_window Q a hp₀ hp₁ (seamParameterSet_open a)
    (seamParameter_mem a hs hu)
  obtain ⟨x,hx,hShape⟩ := rightLocal_read a ha hs le_rfl u hu
  -- The exact endpoint read gives the height of the seam.
  have hg : gap ∈ Icc (leftParameter false) (rightParameter false) :=
    ⟨by change -gap ≤ gap; linarith [BoundaryPeriodicLocal.gap_pos],le_rfl⟩
  let w := rightPortLocalRaw a gap u
  have hw : w ∈ ThreeStageSmoothAtlas.blockSrc (some (rightPort a)) := by
    change dist (FiniteKinkPorts.center (rightPort a) + _ • Complex.I)
      (FiniteKinkPorts.center (rightPort a)) < 1/2 ∧ ‖_ • Complex.I‖ < normalRadius
    norm_num [u,normalRadius,gap,portRadius,dist_eq_norm,add_sub_cancel_left,norm_smul,Complex.norm_I]
  have hwEq := positiveRightPort_chart_read a ha gap BoundaryPeriodicLocal.gap_pos.le hg u hw
  have hphase : generatorLocalPhase (generatorTimeAt false gap hg) = ((1/2 : ℝ) : loopCircle) := by
    unfold generatorLocalPhase
    have he : (generatorTimeAt false gap hg).val = 1 := by
      have hne : 0 < gap := BoundaryPeriodicLocal.gap_pos
      change (gap - (-gap)) / (gap - (-gap)) = 1
      exact div_self (by linarith)
    rw [he]
  change extendedCoreCylinderStage Q a ((FiniteOuterCoordinates.circleCoordinate _).symm
    (generatorLocalPhase (generatorTimeAt false gap hg)),u) = _ at hwEq
  rw [hphase] at hwEq
  refine ⟨y,⟨w,hw⟩,V,hwEq,?_,hVo,hVp,?_,?_⟩
  · rw [extendedCoreCarrier_eq]
    exact ⟨Or.inr (mem_range_self p),y.property⟩
  · change (FiniteKinkPorts.center (rightPort a) + _ • Complex.I).im = _
    norm_num [u,FiniteKinkPorts.center,Complex.add_im,normalRadius,gap,portRadius]
  · intro z hz hv
    obtain ⟨q,hq,he⟩ := hV z hz hv
    obtain ⟨s,hs',hparam,hu'⟩ := seamParameter_of_mem a q hq
    rw [hparam] at he
    rcases le_or_gt s (1/2) with h | h
    · obtain ⟨f,hf,hshape⟩ := rightLocal_read a ha hs' h q.2 hu'
      exact ⟨f,he.symm.trans hf,hshape⟩
    · obtain ⟨f,hf,hshape⟩ := rightOutside_read a hs' h q.2 hu'
      exact ⟨f,he.symm.trans hf,hshape⟩

end Poincare4D.A9X
