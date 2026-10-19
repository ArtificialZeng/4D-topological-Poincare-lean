import Poincare4D.Freedman.Proper.TailInversion
import Mathlib.Analysis.SpecialFunctions.Exp

/-! An actual initial half-space chart in the end at a removed manifold point.
No global chart or prescribed ray is assumed. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.PunctureRaySeed
open Set Metric Topology DifferentialGeometry.Topology
open ProperCoreExtension ProperRecognition

abbrev Model := ℝ × EuclideanSpace ℝ (Fin 3)
abbrev ClosedHalf : Set Model := {z | 0 ≤ z.1}

/-- Splitting off the first of the four actual Euclidean coordinates. -/
def splitFour : Euclidean4 ≃ₜ Model where
  toFun x := (x 0, WithLp.toLp 2 (fun i : Fin 3 => x i.succ))
  invFun z := WithLp.toLp 2 (Fin.cons z.1 (fun i => z.2 i))
  left_inv x := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv z := by cases z; rfl
  continuous_toFun := (PiLp.continuous_apply _ _ 0).prodMk
    ((PiLp.continuous_toLp _ _).comp (continuous_pi (fun i => PiLp.continuous_apply _ _ i.succ)))
  continuous_invFun := (PiLp.continuous_toLp _ _).comp
    (Continuous.finCons (n := 3) (A := fun _ => ℝ) continuous_fst
      (continuous_pi (fun i : Fin 3 =>
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp continuous_snd)))

/-- The full model maps onto the genuine open half-space with first coordinate above two. -/
def escape (z : Model) : Euclidean4 := splitFour.symm (2 + Real.exp z.1, z.2)

@[simp] theorem escape_zero_coord (z : Model) : escape z 0 = 2 + Real.exp z.1 := by
  simp [escape, splitFour]

/-- This is an ambient open embedding, not just a parametrized ray. -/
theorem escape_openEmbedding : IsOpenEmbedding escape := by
  have hExp : IsOpenEmbedding Real.exp :=
    isOpen_Ioi.isOpenEmbedding_subtypeVal.comp Real.expOrderIso.toHomeomorph.isOpenEmbedding
  exact splitFour.symm.isOpenEmbedding.comp
    (((Homeomorph.addLeft (2 : ℝ)).isOpenEmbedding.comp hExp).prodMap
      (Homeomorph.refl (EuclideanSpace ℝ (Fin 3))).isOpenEmbedding)

private theorem escape_norm_gt_one (z : Model) : 1 < ‖escape z‖ := by
  have h := PiLp.norm_apply_le (escape z) 0
  have hp := Real.exp_pos z.1
  rw [escape_zero_coord, Real.norm_eq_abs, abs_of_pos (by positivity)] at h
  linarith

/-- Closed-half escape has exactly the closed coordinate half-space as its range. -/
theorem range_escape_half :
    range (fun z : ClosedHalf => escape z.1) = {x : Euclidean4 | 3 ≤ x 0} := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    have h : 1 ≤ Real.exp z.val.1 := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr z.property
    change 3 ≤ escape z.val 0
    rw [escape_zero_coord]
    linarith
  · intro hx
    change 3 ≤ x 0 at hx
    have hm : x 0 - 2 ∈ Real.exp '' Ici (0 : ℝ) := by
      rw [Real.image_exp_Ici, Real.exp_zero]
      change 1 ≤ x 0 - 2
      linarith
    obtain ⟨t, ht, he⟩ := hm
    refine ⟨⟨(t, (splitFour x).2), ht⟩, ?_⟩
    apply splitFour.injective
    change splitFour (splitFour.symm (2 + Real.exp t, (splitFour x).2)) = splitFour x
    rw [splitFour.apply_symm_apply]
    apply Prod.ext
    · change 2 + Real.exp t = x 0
      linarith
    · rfl

/-- Properness is proved from the actual closed range, including escape in transverse directions. -/
theorem escape_half_closedEmbedding :
    IsClosedEmbedding (fun z : ClosedHalf => escape z.1) := by
  refine ⟨escape_openEmbedding.isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
  rw [range_escape_half]
  exact isClosed_le continuous_const (PiLp.continuous_apply _ _ 0)

/-- The escape chart lies strictly inside the standard closed exterior. -/
def escapeExterior (z : Model) : Exterior := ⟨escape z, (escape_norm_gt_one z).le⟩

private theorem escapeExterior_openEmbedding : IsOpenEmbedding escapeExterior := by
  refine ⟨escape_openEmbedding.isEmbedding.codRestrict Exterior
    (fun z => (escape_norm_gt_one z).le), ?_⟩
  have he : range escapeExterior = Subtype.val ⁻¹' range escape := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩; exact mem_range_self _
    · rintro ⟨z, hz⟩
      exact ⟨z, Subtype.ext hz⟩
  rw [he]
  exact escape_openEmbedding.isOpen_range.preimage continuous_subtype_val

private theorem escapeExterior_half_proper :
    IsProperMap (fun z : ClosedHalf => escapeExterior z.1) := by
  apply IsClosedEmbedding.isProperMap
  refine ⟨escape_half_closedEmbedding.isEmbedding.codRestrict Exterior
    (fun z => (escape_norm_gt_one z.val).le), ?_⟩
  have he : range (fun z : ClosedHalf => escapeExterior z.1) =
      Subtype.val ⁻¹' range (fun z : ClosedHalf => escape z.1) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩; exact mem_range_self _
    · rintro ⟨z, hz⟩; exact ⟨z, Subtype.ext hz⟩
  rw [he]
  exact escape_half_closedEmbedding.isClosed_range.preimage continuous_subtype_val

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]

/-- The concrete chart: exponential escape, sphere inversion, then the original chart disk. -/
def seed (d : Disk 4 → M) (hd : isChartDisk d) (z : Model) : Puncture d :=
  ((tailEquiv d hd).symm (escapeExterior z)).val

/-- The only properness input is the proved closed-half escape map. -/
theorem seed_half_proper (d : Disk 4 → M) (hd : isChartDisk d) :
    IsProperMap (fun z : ClosedHalf => seed d hd z.1) :=
  (isClosed_tail d hd).isClosedEmbedding_subtypeVal.isProperMap.comp
    ((tailEquiv d hd).symm.isProperMap.comp escapeExterior_half_proper)

private theorem seed_mem_inner (d : Disk 4 → M) (hd : isChartDisk d) (z : Model) :
    (seed d hd z).val ∈ d '' diskInterior 4 := by
  refine ⟨exteriorDisk (escapeExterior z), ?_, rfl⟩
  change exteriorDisk (escapeExterior z) ∈ Subtype.val ⁻¹' ball (0 : Euclidean4) 1
  rw [mem_preimage, mem_ball_zero_iff]
  change ‖inv4 (escape z)‖ < 1
  rw [norm_inv4]
  exact (div_lt_one (lt_trans zero_lt_one (escape_norm_gt_one z))).mpr
    (escape_norm_gt_one z)

/-- The open embedding lands in the punctured interior of the actual chart disk. -/
theorem seed_openEmbedding (d : Disk 4 → M) (hd : isChartDisk d) :
    IsOpenEmbedding (seed d hd) := by
  let F : Model → Tail d := (tailEquiv d hd).symm ∘ escapeExterior
  have hF : IsOpenEmbedding F :=
    (tailEquiv d hd).symm.isOpenEmbedding.comp escapeExterior_openEmbedding
  have hi : IsEmbedding (seed d hd) := IsEmbedding.subtypeVal.comp hF.isEmbedding
  have hsub : IsEmbedding (fun x : Tail d => (x : Puncture d)) := IsEmbedding.subtypeVal
  obtain ⟨W, hW, hWF⟩ := hsub.isInducing.isOpen_iff.mp hF.isOpen_range
  let B : Set (Puncture d) := Subtype.val ⁻¹' (d '' diskInterior 4)
  have hB : IsOpen B := hd.isOpen_image_diskInterior.preimage continuous_subtype_val
  have hBR (x : Puncture d) (hx : x ∈ B) : x ∈ Tail d := by
    obtain ⟨v, hv, he⟩ := hx
    exact ⟨v, he⟩
  have hr : range (seed d hd) = B ∩ W := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨seed_mem_inner d hd z, ?_⟩
      have hm : F z ∈ range F := mem_range_self z
      rw [← hWF] at hm
      exact hm
    · intro hx
      have hm : (⟨x, hBR x hx.1⟩ : Tail d) ∈ range F := by
        rw [← hWF]
        exact hx.2
      obtain ⟨z, hz⟩ := hm
      exact ⟨z, congrArg Subtype.val hz⟩
  refine ⟨hi, ?_⟩
  rw [hr]
  exact hB.inter hW

/-- Actual initial seed for the originally specified puncture. No fitted disk or ray is input. -/
theorem exists_puncture_seed (p : M) :
    ∃ F : Model → ({p}ᶜ : Set M), IsOpenEmbedding F ∧
      IsProperMap (fun z : ClosedHalf => F z.1) := by
  obtain ⟨d, hd, hdp⟩ := Poincare4D.exists_chartDisk_centered p
  subst p
  exact ⟨seed d hd, seed_openEmbedding d hd, seed_half_proper d hd⟩

/-- All five stable ray-chart fields are actual outputs. The center calibration
also witnesses that the constructed chart and ray have nonempty image. -/
theorem exists_puncture_ray_seed (p : M) :
    ∃ (F : Model → ({p}ᶜ : Set M)) (ray : Ici (0 : ℝ) → ({p}ᶜ : Set M)),
      IsOpenEmbedding F ∧ IsProperMap (fun z : ClosedHalf => F z.1) ∧
      Continuous ray ∧
      (∀ (t : ℝ) (ht : 0 ≤ t), F (1 + t, 0) = ray ⟨t, ht⟩) ∧
      F (1, 0) = ray ⟨0, by norm_num⟩ ∧ (range F).Nonempty := by
  obtain ⟨F, hF, hP⟩ := exists_puncture_seed p
  let ray : Ici (0 : ℝ) → ({p}ᶜ : Set M) := fun t => F (1 + (t : ℝ), 0)
  refine ⟨F, ray, hF, hP, ?_, fun _ _ => rfl, ?_, ⟨F (1, 0), mem_range_self _⟩⟩
  · exact hF.continuous.comp
      ((continuous_const.add continuous_subtype_val).prodMk continuous_const)
  · change F (1, 0) = F (1 + 0, 0)
    rw [add_zero]

end Poincare4D.PunctureRaySeed
