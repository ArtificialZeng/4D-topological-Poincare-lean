import Submission.P4D.Port436
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! An explicit cusp with proper restriction to the whole closed halfspace.
The permitted square-root radial formula reuses Mathlib's actual unit-ball map.
The exponential open-embedding argument follows the credited primitive seed API.
-/
noncomputable section
set_option autoImplicit false
namespace RadialCuspProducer
open Set Metric Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def height (c scale : ℝ) (x : ℝ × E) : ℝ :=
  c + scale * Real.exp x.1 + ‖x.2‖ ^ 2

def cusp (c scale : ℝ) (w : ℝ → ℝ) (x : ℝ × E) : ℝ × E :=
  (height c scale x, (w (height c scale x) / Real.sqrt (1 + ‖x.2‖ ^ 2)) • x.2)

abbrev ClosedHalf (E : Type*) := {x : ℝ × E // 0 ≤ x.1}

omit [NormedSpace ℝ E] in
theorem continuous_height (c scale : ℝ) : Continuous (height (E := E) c scale) := by
  unfold height
  fun_prop

private def heightShear (c scale : ℝ) (hscale : scale ≠ 0) : (ℝ × E) ≃ₜ (ℝ × E) where
  toFun x := (c + scale * x.1 + ‖x.2‖ ^ 2, x.2)
  invFun x := ((x.1 - c - ‖x.2‖ ^ 2) / scale, x.2)
  left_inv x := by
    apply Prod.ext
    · dsimp
      field_simp
      ring
    · rfl
  right_inv x := by
    apply Prod.ext
    · dsimp
      field_simp
      ring
    · rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def widthHomeomorph (w : ℝ → ℝ) (hw : Continuous w)
    (hpos : ∀ t, 0 < w t) : (ℝ × E) ≃ₜ (ℝ × E) where
  toFun x := (x.1, w x.1 • x.2)
  invFun x := (x.1, (w x.1)⁻¹ • x.2)
  left_inv x := by
    apply Prod.ext
    · rfl
    · dsimp
      rw [smul_smul, inv_mul_cancel₀ (hpos x.1).ne', one_smul]
  right_inv x := by
    apply Prod.ext
    · rfl
    · dsimp
      rw [smul_smul, mul_inv_cancel₀ (hpos x.1).ne', one_smul]
  continuous_toFun := continuous_fst.prodMk ((hw.comp continuous_fst).smul continuous_snd)
  continuous_invFun := continuous_fst.prodMk
    (((hw.comp continuous_fst).inv₀ (fun x => (hpos x.1).ne')).smul continuous_snd)

/-- Openness and injectivity are constructed for the displayed full map. -/
theorem cusp_openEmbedding (c scale : ℝ) (hscale : 0 < scale)
    (w : ℝ → ℝ) (hw : Continuous w) (hpos : ∀ t, 0 < w t) :
    IsOpenEmbedding (cusp (E := E) c scale w) := by
  have hExp : IsOpenEmbedding Real.exp :=
    isOpen_Ioi.isOpenEmbedding_subtypeVal.comp Real.expOrderIso.toHomeomorph.isOpenEmbedding
  have hA : IsOpenEmbedding (fun x : ℝ × E => (height c scale x, x.2)) :=
    (heightShear (E := E) c scale hscale.ne').isOpenEmbedding.comp
      (hExp.prodMap (Homeomorph.refl E).isOpenEmbedding)
  have hβ : IsOpenEmbedding (OpenPartialHomeomorph.univUnitBall (E := E)) :=
    OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl
  have hB := ((Homeomorph.refl ℝ).isOpenEmbedding.prodMap hβ).comp hA
  convert (widthHomeomorph (E := E) w hw hpos).isOpenEmbedding.comp hB using 1
  funext x
  simp [cusp, widthHomeomorph, OpenPartialHomeomorph.univUnitBall_apply,
    div_eq_mul_inv, mul_smul]

/-- Height bounds both the longitudinal and transverse coordinates of the closed halfspace. -/
theorem height_half_proper [FiniteDimensional ℝ E] (c scale : ℝ) (hscale : 0 < scale) :
    IsProperMap (fun x : ClosedHalf E => height c scale x.1) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨(continuous_height c scale).comp continuous_subtype_val, ?_⟩
  intro K hK
  obtain ⟨B, hB⟩ := hK.bddAbove
  let D : ℝ := max B (c + scale + 1) - c
  let S : ℝ := D / scale
  let R : ℝ := 1 + D
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  have himage : Subtype.val '' ((fun x : ClosedHalf E => height c scale x.1) ⁻¹' K) =
      {x : ℝ × E | 0 ≤ x.1} ∩ (height c scale ⁻¹' K) := by
    ext x
    simp [and_comm]
  rw [himage]
  apply (isCompact_Icc.prod (isCompact_closedBall (0 : E) R)).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_fst).inter
      (hK.isClosed.preimage (continuous_height c scale))
  · rintro x ⟨hx, hxK⟩
    have hb : c + scale * Real.exp x.1 + ‖x.2‖ ^ 2 ≤ max B (c + scale + 1) :=
      (hB hxK).trans (le_max_left _ _)
    have hn : ‖x.2‖ ^ 2 ≤ D := by
      dsimp [D]
      nlinarith [mul_pos hscale (Real.exp_pos x.1)]
    have he : Real.exp x.1 ≤ S := by
      apply (le_div_iff₀ hscale).mpr
      dsimp [D]
      nlinarith [sq_nonneg ‖x.2‖]
    have hs : x.1 ≤ S := by linarith [Real.add_one_le_exp x.1]
    have hr : ‖x.2‖ ≤ R := by
      dsimp [R]
      nlinarith [sq_nonneg (‖x.2‖ - 1)]
    exact ⟨⟨hx, hs⟩, mem_closedBall_zero_iff.mpr hr⟩

/-- Properness is for the whole halfspace, without a lower bound on the varying width. -/
theorem cusp_half_proper [FiniteDimensional ℝ E] (c scale : ℝ) (hscale : 0 < scale)
    (w : ℝ → ℝ) (hw : Continuous w) (hpos : ∀ t, 0 < w t) :
    IsProperMap (fun x : ClosedHalf E => cusp c scale w x.1) := by
  apply isProperMap_of_comp_of_t2
    ((cusp_openEmbedding c scale hscale w hw hpos).continuous.comp continuous_subtype_val)
    continuous_fst
  exact height_half_proper c scale hscale

/-- Every actual output lies inside its prescribed transverse width. -/
theorem cusp_image_bound (c scale : ℝ) (hscale : 0 < scale)
    (w : ℝ → ℝ) (hpos : ∀ t, 0 < w t) (x : ℝ × E) :
    c < (cusp c scale w x).1 ∧ ‖(cusp c scale w x).2‖ < w ((cusp c scale w x).1) := by
  constructor
  · change c < c + scale * Real.exp x.1 + ‖x.2‖ ^ 2
    nlinarith [mul_pos hscale (Real.exp_pos x.1), sq_nonneg ‖x.2‖]
  · have hβ : ‖OpenPartialHomeomorph.univUnitBall (E := E) x.2‖ < 1 :=
      mem_ball_zero_iff.mp (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ x.2))
    change ‖(w (height c scale x) / Real.sqrt (1 + ‖x.2‖ ^ 2)) • x.2‖ < w (height c scale x)
    have heq : (w (height c scale x) / Real.sqrt (1 + ‖x.2‖ ^ 2)) • x.2 =
        w (height c scale x) • OpenPartialHomeomorph.univUnitBall x.2 := by
      simp [OpenPartialHomeomorph.univUnitBall_apply, div_eq_mul_inv, mul_smul]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (hpos _)]
    exact mul_lt_of_lt_one_right (hpos _) hβ

@[simp] theorem cusp_center (c scale : ℝ) (w : ℝ → ℝ) :
    cusp (E := E) c scale w (1, 0) = (c + scale * Real.exp 1, 0) := by
  simp [cusp, height]

/-- The actual three-dimensional transverse instance, with all four requested outputs. -/
theorem cusp_E3 (c scale : ℝ) (hscale : 0 < scale)
    (w : ℝ → ℝ) (hw : Continuous w) (hpos : ∀ t, 0 < w t) :
    IsOpenEmbedding (cusp (E := EuclideanSpace ℝ (Fin 3)) c scale w) ∧
    IsProperMap (fun x : ClosedHalf (EuclideanSpace ℝ (Fin 3)) => cusp c scale w x.1) ∧
    (∀ x : ℝ × EuclideanSpace ℝ (Fin 3),
      c < (cusp c scale w x).1 ∧ ‖(cusp c scale w x).2‖ < w ((cusp c scale w x).1)) ∧
    cusp (E := EuclideanSpace ℝ (Fin 3)) c scale w (1, 0) = (c + scale * Real.exp 1, 0) :=
  ⟨cusp_openEmbedding c scale hscale w hw hpos, cusp_half_proper c scale hscale w hw hpos,
    cusp_image_bound c scale hscale w hpos, cusp_center c scale w⟩

end RadialCuspProducer
