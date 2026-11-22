import A9XJoinAvoidTorus5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open Set Metric Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open DifferentialGeometry.Topology (loopCircle)

theorem generatorAngularCover {Q : LevelTree} (a : PortIndex Q 1) (z : BendMarkSphere a) :
    (∃ t : unitInterval, z = (FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm
      (generatorLocalPhase t)) ∨
    (∃ t : unitInterval, t.val < 1 ∧ z = (FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm
      (generatorOutsidePhase t)) := by
  let C := FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)
  letI : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let q := AddCircle.equivIco (1 : ℝ) 0 (C z)
  have he : (q.val : loopCircle) = C z := AddCircle.coe_equivIco
  have hq₀ : 0 ≤ q.val := q.property.1
  have hq₁ : q.val < 1 := by simpa using q.property.2
  rcases le_or_gt q.val (1/2) with h | h
  · let t : unitInterval := ⟨2*q.val,by linarith,by linarith⟩
    refine Or.inl ⟨t,?_⟩
    apply C.injective
    change C z = C (C.symm (generatorLocalPhase t))
    rw [Homeomorph.apply_symm_apply,← he]
    change (q.val : loopCircle) = ((2*q.val/2 : ℝ) : loopCircle)
    rw [show 2*q.val/2 = q.val by ring]
  · let t : unitInterval := ⟨2*(1-q.val),by linarith,by linarith⟩
    refine Or.inr ⟨t,by dsimp [t]; linarith,?_⟩
    apply C.injective
    change C z = C (C.symm (generatorOutsidePhase t))
    rw [Homeomorph.apply_symm_apply,← he]
    change (q.val : loopCircle) = ((1-2*(1-q.val)/2 : ℝ) : loopCircle)
    rw [show 1-2*(1-q.val)/2 = q.val by ring]

theorem coreExteriorCoordinates_injective {r : ℝ} (hr : 0 < r) :
    Function.Injective (coreExteriorCoordinates hr) := by
  have he (z : coreExterior r) :
      (coreExteriorCoordinates hr z).2.val⁻¹ • (coreExteriorCoordinates hr z).1.val = z.val := by
    change (r/‖z.val‖)⁻¹ • ((r/‖z.val‖) • z.val) = z.val
    have hz : 0 < r / ‖z.val‖ := coreExteriorCoordinates_pos hr z
    rw [smul_smul,inv_mul_cancel₀ hz.ne',one_smul]
  intro z w h
  apply Subtype.ext
  rw [← he z,← he w,h]

theorem rawCoreStage_injective {Q : LevelTree} (a : PortIndex Q 1) :
    Function.Injective (rawCoreStage a) :=
  (SmoothStageLead.blockIn_injective Q 2 1 one_le_two a.1).comp
    ((FiniteKinkPlumbing.isClosedEmbedding_localInclusion (Q.sign 1 a.1) a.2).injective.comp
      (BlockSpineConstruction.localCoordinates (Q.sign 1 a.1 a.2)).symm.injective)

theorem inwardTorus_parameter_injective {Q : LevelTree} (a : PortIndex Q 1) (r : ℝ)
    (hr : 0 < r ∧ r < 1) : Function.Injective (A9A.inwardTorus Q r hr a) := by
  intro p q h
  let x : row3InwardStrip := ⟨(r • (p.1 : ℂ),(p.2 : ℂ)),by
    have h₁ := mem_sphere_zero_iff_norm.mp p.1.property
    have h₂ := mem_sphere_zero_iff_norm.mp p.2.property
    change ‖r • (p.1 : ℂ)‖ ≤ 1 ∧ ‖(p.2 : ℂ)‖ ≤ 4/3 ∧
      r • (p.1 : ℂ) ≠ 0 ∧ (p.2 : ℂ) ≠ 0
    rw [norm_smul,Real.norm_of_nonneg hr.1.le,h₁,mul_one,h₂]
    exact ⟨hr.2.le,by norm_num,smul_ne_zero hr.1.ne' (Circle.coe_ne_zero p.1),
      Circle.coe_ne_zero p.2⟩⟩
  let y : row3InwardStrip := ⟨(r • (q.1 : ℂ),(q.2 : ℂ)),by
    have h₁ := mem_sphere_zero_iff_norm.mp q.1.property
    have h₂ := mem_sphere_zero_iff_norm.mp q.2.property
    change ‖r • (q.1 : ℂ)‖ ≤ 1 ∧ ‖(q.2 : ℂ)‖ ≤ 4/3 ∧
      r • (q.1 : ℂ) ≠ 0 ∧ (q.2 : ℂ) ≠ 0
    rw [norm_smul,Real.norm_of_nonneg hr.1.le,h₁,mul_one,h₂]
    exact ⟨hr.2.le,by norm_num,smul_ne_zero hr.1.ne' (Circle.coe_ne_zero q.1),
      Circle.coe_ne_zero q.2⟩⟩
  have he : row3InwardStripMap Q a x = row3InwardStripMap Q a y := h
  have hxy := congrArg Subtype.val ((row3InwardStrip_embedding Q a).injective he)
  have hf : r • (p.1 : ℂ) = r • (q.1 : ℂ) := congrArg Prod.fst hxy
  have hs : (p.2 : ℂ) = (q.2 : ℂ) := congrArg Prod.snd hxy
  apply Prod.ext (Subtype.ext ?_) (Subtype.ext hs)
  have hh := congrArg (fun z : ℂ => r⁻¹ • z) hf
  simpa only [smul_smul,inv_mul_cancel₀ hr.1.ne',one_smul] using hh

end Poincare4D.A9X
