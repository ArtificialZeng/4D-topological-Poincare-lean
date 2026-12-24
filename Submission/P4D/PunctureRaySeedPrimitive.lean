import Submission.P4D.Port436
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.LocalAtTarget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! An actual puncture half-space chart, with only primitive Mathlib inputs. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.PunctureRaySeedPrimitive
open Set Metric Topology
abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev Exterior : Set E4 := {x | 1 ≤ ‖x‖}
abbrev Disk := closedBall (0 : E4) 1
abbrev PuncturedDisk := {x : Disk // (x : E4) ≠ 0}
abbrev inv4 (x : E4) : E4 := EuclideanGeometry.inversion 0 1 x

@[simp] theorem inv4_inv4 (x : E4) : inv4 (inv4 x) = x :=
  EuclideanGeometry.inversion_inversion 0 (by norm_num) x

@[simp] theorem norm_inv4 (x : E4) : ‖inv4 x‖ = 1 / ‖x‖ := by
  simpa only [dist_zero_right, one_pow] using
    EuclideanGeometry.dist_inversion_center (0 : E4) x 1

private theorem inv4_ne_zero {x : E4} (hx : x ≠ 0) : inv4 x ≠ 0 := by
  change EuclideanGeometry.inversion 0 1 x ≠ 0
  exact mt (EuclideanGeometry.inversion_eq_center (by norm_num : (1 : ℝ) ≠ 0)).mp hx

abbrev Model := ℝ × EuclideanSpace ℝ (Fin 3)
abbrev ClosedHalf : Set Model := {z | 0 ≤ z.1}

/-- Splitting off the first of the four actual Euclidean coordinates. -/
def splitFour : E4 ≃ₜ Model where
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
def escape (z : Model) : E4 := splitFour.symm (2 + Real.exp z.1, z.2)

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
    range (fun z : ClosedHalf => escape z.1) = {x : E4 | 3 ≤ x 0} := by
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


/-- Genuine inversion homeomorphism of the punctured Euclidean model. -/
def puncturedInversion : ({0}ᶜ : Set E4) ≃ₜ ({0}ᶜ : Set E4) where
  toFun x := ⟨inv4 x, inv4_ne_zero x.property⟩
  invFun x := ⟨inv4 x, inv4_ne_zero x.property⟩
  left_inv _x := Subtype.ext (inv4_inv4 _)
  right_inv _x := Subtype.ext (inv4_inv4 _)
  continuous_toFun := (continuous_const.inversion continuous_const continuous_subtype_val
    (fun x => x.property)).subtype_mk _
  continuous_invFun := (continuous_const.inversion continuous_const continuous_subtype_val
    (fun x => x.property)).subtype_mk _

/-- Inversion identifies the true closed exterior with the punctured closed unit ball. -/
def exteriorDiskHomeomorph : Exterior ≃ₜ PuncturedDisk where
  toFun x := ⟨⟨inv4 x, mem_closedBall_zero_iff.mpr (by
    rw [norm_inv4]
    exact (div_le_one (lt_of_lt_of_le zero_lt_one x.property)).mpr x.property)⟩,
    inv4_ne_zero (by intro h; have := x.property; norm_num [h] at this)⟩
  invFun x := ⟨inv4 x.val, by
    change 1 ≤ ‖inv4 x.val.val‖
    rw [norm_inv4]
    exact (one_le_div (norm_pos_iff.mpr x.property)).mpr
      (mem_closedBall_zero_iff.mp x.val.property)⟩
  left_inv x := Subtype.ext (inv4_inv4 _)
  right_inv x := by apply Subtype.ext; apply Subtype.ext; exact inv4_inv4 _
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_const.inversion continuous_const continuous_subtype_val
      (fun x => by intro h; have := x.property; norm_num [h] at this)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_const.inversion continuous_const
      (continuous_subtype_val.comp continuous_subtype_val) (fun x => x.property)

/-- The actual inverted full model chart, before entering the original manifold. -/
def invertedEscape (z : Model) : E4 := inv4 (escape z)

private theorem escape_ne_zero (z : Model) : escape z ≠ 0 := by
  intro h
  have := escape_norm_gt_one z
  norm_num [h] at this

private theorem invertedEscape_ne_zero (z : Model) : invertedEscape z ≠ 0 :=
  inv4_ne_zero (escape_ne_zero z)

private theorem invertedEscape_openEmbedding : IsOpenEmbedding invertedEscape := by
  let e : Model → ({0}ᶜ : Set E4) := fun z => ⟨escape z, escape_ne_zero z⟩
  have he : IsOpenEmbedding e := by
    refine ⟨escape_openEmbedding.isEmbedding.codRestrict ({0}ᶜ : Set E4)
      escape_ne_zero, ?_⟩
    have hr : range e = Subtype.val ⁻¹' range escape := by
      ext x
      constructor
      · rintro ⟨z, rfl⟩; exact mem_range_self _
      · rintro ⟨z, hz⟩; exact ⟨z, Subtype.ext hz⟩
    rw [hr]
    exact escape_openEmbedding.isOpen_range.preimage continuous_subtype_val
  change IsOpenEmbedding ((fun x : ({0}ᶜ : Set E4) => (x : E4)) ∘
    puncturedInversion ∘ e)
  have hs : IsOpen ({0}ᶜ : Set E4) := isClosed_singleton.isOpen_compl
  exact (hs.isOpenEmbedding_subtypeVal.comp
    puncturedInversion.isOpenEmbedding).comp he

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E4 M]

omit [T2Space M] in
/-- A genuine full Euclidean chart centered at the original point, constructed from chartAt.
This elementary construction follows the usual chartAt/univBall argument. -/
theorem exists_point_chart (p : M) :
    ∃ ψ : E4 → M, IsOpenEmbedding ψ ∧ ψ 0 = p := by
  let c := chartAt E4 p
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp c.open_target (c p) (mem_chart_target _ p)
  let u : OpenPartialHomeomorph E4 E4 := OpenPartialHomeomorph.univBall (c p) r
  have hu_source : u.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hu_target : u.target = ball (c p) r := OpenPartialHomeomorph.univBall_target _ hr
  let ψ := u.trans c.symm
  have hsource : ψ.source = univ := by
    ext v
    simp only [ψ, OpenPartialHomeomorph.trans_source, mem_inter_iff, hu_source,
      mem_univ, true_and, mem_preimage, iff_true]
    exact hball (hu_target ▸ u.map_source (hu_source ▸ mem_univ v))
  refine ⟨ψ, ψ.isOpenEmbedding hsource, ?_⟩
  change c.symm (OpenPartialHomeomorph.univBall (c p) r 0) = p
  rw [OpenPartialHomeomorph.univBall_apply_zero]
  exact c.left_inv (mem_chart_source _ p)

private def diskIntoPuncture (p : M) (ψ : E4 → M)
    (hψ : IsOpenEmbedding ψ) (hp : ψ 0 = p) (x : PuncturedDisk) : ({p}ᶜ : Set M) :=
  ⟨ψ x.val, fun h => x.property (hψ.injective (h.trans hp.symm))⟩

omit [ChartedSpace E4 M] in
private theorem diskIntoPuncture_closedEmbedding (p : M) (ψ : E4 → M)
    (hψ : IsOpenEmbedding ψ) (hp : ψ 0 = p) :
    IsClosedEmbedding (diskIntoPuncture p ψ hψ hp) := by
  let d : Disk → M := fun x => ψ x
  let : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E4) 1)
  have hd : IsClosedEmbedding d :=
    (hψ.continuous.comp continuous_subtype_val).isClosedEmbedding
      (hψ.injective.comp Subtype.val_injective)
  have hs : d ⁻¹' ({p}ᶜ : Set M) = {x : Disk | (x : E4) ≠ 0} := by
    ext x
    change ψ x ≠ p ↔ (x : E4) ≠ 0
    constructor
    · intro hx hz; exact hx (hz ▸ hp)
    · intro hx he; exact hx (hψ.injective (he.trans hp.symm))
  let e : PuncturedDisk ≃ₜ (d ⁻¹' ({p}ᶜ : Set M)) := Homeomorph.setCongr hs.symm
  convert (hd.restrictPreimage ({p}ᶜ : Set M)).comp e.isClosedEmbedding using 1
  funext x
  apply Subtype.ext
  rfl

/-- The concrete chart in the original puncture, with its actual values. -/
def seed (p : M) (ψ : E4 → M) (hψ : IsOpenEmbedding ψ) (hp : ψ 0 = p)
    (z : Model) : ({p}ᶜ : Set M) :=
  ⟨ψ (invertedEscape z), fun h => invertedEscape_ne_zero z
    (hψ.injective (h.trans hp.symm))⟩

omit [T2Space M] [ChartedSpace E4 M] in
theorem seed_openEmbedding (p : M) (ψ : E4 → M)
    (hψ : IsOpenEmbedding ψ) (hp : ψ 0 = p) : IsOpenEmbedding (seed p ψ hψ hp) := by
  have h : IsOpenEmbedding (ψ ∘ invertedEscape) := hψ.comp invertedEscape_openEmbedding
  refine ⟨h.isEmbedding.codRestrict ({p}ᶜ : Set M)
    (fun z => (seed p ψ hψ hp z).property), ?_⟩
  have he : range (seed p ψ hψ hp) = Subtype.val ⁻¹' range (ψ ∘ invertedEscape) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩; exact mem_range_self _
    · rintro ⟨z, hz⟩; exact ⟨z, Subtype.ext hz⟩
  rw [he]
  exact h.isOpen_range.preimage continuous_subtype_val

omit [ChartedSpace E4 M] in
theorem seed_half_proper (p : M) (ψ : E4 → M)
    (hψ : IsOpenEmbedding ψ) (hp : ψ 0 = p) :
    IsProperMap (fun z : ClosedHalf => seed p ψ hψ hp z.1) :=
  (diskIntoPuncture_closedEmbedding p ψ hψ hp).isProperMap.comp
    (exteriorDiskHomeomorph.isProperMap.comp escapeExterior_half_proper)

/-- The original p, original puncture topology, and original atlas suffice. -/
theorem exists_puncture_seed (p : M) :
    ∃ F : Model → ({p}ᶜ : Set M), IsOpenEmbedding F ∧
      IsProperMap (fun z : ClosedHalf => F z.1) := by
  obtain ⟨ψ, hψ, hp⟩ := exists_point_chart p
  exact ⟨seed p ψ hψ hp, seed_openEmbedding p ψ hψ hp, seed_half_proper p ψ hψ hp⟩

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

end Poincare4D.PunctureRaySeedPrimitive
