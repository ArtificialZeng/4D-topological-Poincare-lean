import IdealCleanTraceTarget
import WhiteheadRotationPair
import TypeIIHatchMeridian
import Mathlib.Analysis.Complex.Isometry

/-!
# Ideal design: the one-step chart

* `idealStep_apply`: the explicit formula. The angle is the tube chart's angle plus `idealShift`; the normal
  coordinate is `childA k + childC • C₂ (tube chart)`.
* `idealStep_mem_source`, `idealStep_injOn`, `idealStep_sub_le`, `idealStep_norm_lt`, `disjoint_idealStep`: the frame
  `stageT` lies in the source; the chart is injective on it; child `k` lies over the disk of radius
  `childC · 17/64` about `childA k`, strictly inside the frame; different children are disjoint.
* `idealStep_meridian`: on the meridian disk at `branch b α + idealShift`, `α ∈ goodAngles`, the chart is the
  similarity `ζ ↦ c + (childC · wtr) • U ζ` into the meridian disk at `α + idealShift`.
* `idealStep_slice`: the image of the frame meets the meridian disk at `α + idealShift` in exactly the two meridian
  disks at `branch false α` and `branch true α` (`slice_generic` at the generic angle `α`).
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric Real
open Poincare4D.BingShrinking.Whitehead (tubeChart stageT wtr wtr_pos wtR mem_tubeChart_source slice_generic
  tubeChart_arcI tubeChart_arcIII arcMap WI WIII AI AIII ΘI ΘIII sW1 sW2 sW3 sW4 frameMap
  norm_tubeChart_le_seventeen_sixtyfourths pi_gt' pi_lt')
open Poincare4D.ActualDesignOpenCharts (gaugeH twistH conjH affH childA childC childC_ne angleH)
open Poincare4D.ActualTypeIIHatchMeridian (childA_eq childC_eq)

variable {n : ℕ} (sign : Fin n → Bool) (k : Fin n)

/-- Conjugation when the bit is set. -/
def cIf (c : Bool) (z : ℂ) : ℂ := if c then (starRingEnd ℂ) z else z

theorem norm_cIf (c : Bool) (z : ℂ) : ‖cIf c z‖ = ‖z‖ := by
  cases c <;> simp [cIf]

/-- Conjugation when the bit is set, as a real-linear isometry. -/
def cLIE (c : Bool) : ℂ ≃ₗᵢ[ℝ] ℂ := if c then Complex.conjLIE else LinearIsometryEquiv.refl ℝ ℂ

theorem cLIE_apply (c : Bool) (z : ℂ) : cLIE c z = cIf c z := by
  cases c <;> simp [cLIE, cIf]

/-- The tube chart after the gauge and the twist. -/
def core (s : Bool) (p : Real.Angle × ℂ) : Real.Angle × ℂ := tubeChart (twistH (gaugeH s p))

theorem gaugeH_apply (s : Bool) (p : Real.Angle × ℂ) : gaugeH s p = (-p.1, cIf s p.2) := rfl

theorem twistH_apply (p : Real.Angle × ℂ) : twistH p = (p.1, ((angleH p.1 ^ 2 : Circle) : ℂ) * p.2) := rfl

theorem norm_twist_gauge (s : Bool) (p : Real.Angle × ℂ) : ‖(twistH (gaugeH s p)).2‖ = ‖p.2‖ := by
  rw [twistH_apply, gaugeH_apply]
  show ‖((angleH (-p.1) ^ 2 : Circle) : ℂ) * cIf s p.2‖ = _
  rw [norm_mul, Circle.norm_coe, one_mul, norm_cIf]

/-- **The explicit formula of the ideal one-step chart.** -/
theorem idealStep_apply (p : Real.Angle × ℂ) :
    idealStep sign k p =
      ((core (sign k) p).1 + ((idealShift : ℝ) : Real.Angle),
        childA k + childC (n := n) • cIf (sign k ^^ true) (core (sign k) p).2) := by
  simp only [idealStep, OpenPartialHomeomorph.coe_trans, Homeomorph.toOpenPartialHomeomorph_apply, Function.comp_apply]
  rfl

theorem idealStep_mem_source {p : Real.Angle × ℂ} (hp : ‖p.2‖ ≤ 2) : p ∈ (idealStep sign k).source := by
  simp only [idealStep, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
    Homeomorph.toOpenPartialHomeomorph_apply, preimage_univ, inter_univ, univ_inter, mem_preimage]
  apply mem_tubeChart_source
  rw [norm_twist_gauge]
  unfold wtR
  linarith

theorem stageT_subset_source : stageT ⊆ (idealStep sign k).source := fun _ hp =>
  idealStep_mem_source sign k (mem_closedBall_zero_iff.1 hp.2)

theorem idealStep_injOn : InjOn (idealStep sign k) stageT :=
  (idealStep sign k).injOn.mono (stageT_subset_source sign k)

theorem norm_core_le {p : Real.Angle × ℂ} (hp : ‖p.2‖ ≤ 2) : ‖(core (sign k) p).2‖ ≤ 17 / 64 := by
  have h : ‖(twistH (gaugeH (sign k) p)).2‖ ≤ 2 := by rw [norm_twist_gauge]; exact hp
  exact norm_tubeChart_le_seventeen_sixtyfourths (u := (twistH (gaugeH (sign k) p)).1) h

theorem childC_pos : 0 < childC (n := n) := by
  rw [childC_eq]; positivity

/-- Child `k` lies over the disk of radius `childC · 17/64` about `childA k`. -/
theorem idealStep_sub_le {p : Real.Angle × ℂ} (hp : ‖p.2‖ ≤ 2) :
    ‖(idealStep sign k p).2 - childA k‖ ≤ childC (n := n) * (17 / 64) := by
  rw [idealStep_apply]
  show ‖childA k + childC (n := n) • cIf (sign k ^^ true) (core (sign k) p).2 - childA k‖ ≤ _
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (childC_pos (n := n)).le, norm_cIf]
  exact mul_le_mul_of_nonneg_left (norm_core_le sign k hp) (childC_pos (n := n)).le

/-- Child `k` lies strictly inside the frame. -/
theorem idealStep_norm_lt {p : Real.Angle × ℂ} (hp : ‖p.2‖ ≤ 2) : ‖(idealStep sign k p).2‖ < 2 := by
  have h1 := idealStep_sub_le sign k hp
  have hk : (k.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast k.isLt
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hA : ‖childA k‖ = 2 * (k.val : ℝ) / ((n : ℝ) + 1) := by
    rw [childA_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h2 : ‖(idealStep sign k p).2‖ ≤ ‖childA k‖ + childC (n := n) * (17 / 64) := by
    calc ‖(idealStep sign k p).2‖ = ‖childA k + ((idealStep sign k p).2 - childA k)‖ := by rw [add_sub_cancel]
      _ ≤ ‖childA k‖ + ‖(idealStep sign k p).2 - childA k‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  rw [hA, childC_eq] at h2
  have h3 : 2 * (k.val : ℝ) / ((n : ℝ) + 1) + 7 / (16 * ((n : ℝ) + 1)) * (17 / 64) < 2 := by
    rw [div_add' _ _ _ hn.ne', div_lt_iff₀ hn]
    have : 7 / (16 * ((n : ℝ) + 1)) * (17 / 64) * ((n : ℝ) + 1) = 119 / 1024 := by field_simp; ring
    nlinarith
  linarith

theorem idealStep_mapsTo : MapsTo (idealStep sign k) stageT stageT := fun _ hp =>
  ⟨mem_univ _, mem_closedBall_zero_iff.2 (idealStep_norm_lt sign k (mem_closedBall_zero_iff.1 hp.2)).le⟩

/-- Different children are disjoint. -/
theorem disjoint_idealStep {k k' : Fin n} (h : k ≠ k') :
    Disjoint (idealStep sign k '' stageT) (idealStep sign k' '' stageT) := by
  rw [Set.disjoint_left]
  rintro x ⟨p, hp, rfl⟩ ⟨p', hp', he⟩
  have h1 := idealStep_sub_le sign k (mem_closedBall_zero_iff.1 hp.2)
  have h2 := idealStep_sub_le sign k' (mem_closedBall_zero_iff.1 hp'.2)
  rw [he] at h2
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hd : ‖childA k - childA k'‖ ≤ 2 * (childC (n := n) * (17 / 64)) := by
    calc ‖childA k - childA k'‖ = ‖((idealStep sign k p).2 - childA k') - ((idealStep sign k p).2 - childA k)‖ := by
          congr 1; ring
      _ ≤ ‖(idealStep sign k p).2 - childA k'‖ + ‖(idealStep sign k p).2 - childA k‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have hkk : (1 : ℝ) ≤ |(k.val : ℝ) - (k'.val : ℝ)| := by
    have hne : (k.val : ℤ) ≠ (k'.val : ℤ) := fun e => h (Fin.ext (by exact_mod_cast e))
    have : (1 : ℤ) ≤ |(k.val : ℤ) - (k'.val : ℤ)| := Int.one_le_abs (sub_ne_zero.2 hne)
    exact_mod_cast this
  have hA : ‖childA k - childA k'‖ = 2 * |(k.val : ℝ) - (k'.val : ℝ)| / ((n : ℝ) + 1) := by
    rw [childA_eq, childA_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show 2 * (k.val : ℝ) / ((n : ℝ) + 1) - 2 * (k'.val : ℝ) / ((n : ℝ) + 1) =
        2 * ((k.val : ℝ) - (k'.val : ℝ)) / ((n : ℝ) + 1) by ring, abs_div, abs_mul, abs_of_pos hn]
    norm_num
  rw [hA, childC_eq, div_le_iff₀ hn] at hd
  have : 2 * (7 / (16 * ((n : ℝ) + 1)) * (17 / 64)) * ((n : ℝ) + 1) = 119 / 512 := by field_simp; ring
  nlinarith

/-! ### The meridian similarity -/

/-- The arc parameter of branch `b` at the angle `α`. -/
def arcPar (b : Bool) (α : ℝ) : ℝ := if b then (9 * π - 3 / 4 - α) / 4 else (α + 3 * π - 3 / 4) / 4

theorem neg_branch_angle (b : Bool) (α : ℝ) :
    -(((branch b α + idealShift : ℝ)) : Real.Angle) = ((arcPar b α : ℝ) : Real.Angle) := by
  rw [← Real.Angle.coe_neg, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  cases b
  · exact ⟨-1, by simp only [branch, arcPar, idealShift, Bool.false_eq_true, ↓reduceIte]; push_cast; ring⟩
  · exact ⟨-2, by simp only [branch, arcPar, idealShift, ↓reduceIte]; push_cast; ring⟩

theorem goodAngles_generic {α : ℝ} (hα : α ∈ goodAngles) :
    15 / 128 + 33 / 4096 < α ∧ α < 2 * π - 15 / 128 - 33 / 4096 := by
  have hπ := pi_gt'
  obtain ⟨h1, h2⟩ := hα
  constructor <;> linarith

/-- The centre and the frame of branch `b` at the angle `α`. -/
def arcW (b : Bool) (α : ℝ) : ℂ := if b then WIII α else WI α
def arcA (b : Bool) (α : ℝ) : ℝ := if b then AIII α else AI α

/-- The tube chart on the meridian disk at the arc parameter of branch `b`. -/
theorem tubeChart_arcPar (b : Bool) {α : ℝ} (hα : α ∈ goodAngles) (w : ℂ) :
    tubeChart (((arcPar b α : ℝ) : Real.Angle), w) =
      (((α : ℝ) : Real.Angle), arcW b α + (wtr : ℂ) * frameMap (arcA b α) b w) := by
  have hπ := pi_gt'
  have hπ4 := pi_lt'
  obtain ⟨h1, h2⟩ := hα
  cases b
  · have a1 : sW4 < arcPar false α := by
      simp only [arcPar, Bool.false_eq_true, ↓reduceIte]; unfold sW4; linarith
    have a2 : arcPar false α < sW1 := by
      simp only [arcPar, Bool.false_eq_true, ↓reduceIte]; unfold sW1; linarith
    rw [tubeChart_arcI a1 a2]
    have e : ΘI (arcPar false α) = α := by
      simp only [arcPar, Bool.false_eq_true, ↓reduceIte]; unfold ΘI; ring
    simp only [arcMap, e, arcW, arcA, Bool.false_eq_true, ↓reduceIte]
  · have a1 : sW2 < arcPar true α := by
      simp only [arcPar, ↓reduceIte]; unfold sW2; linarith
    have a2 : arcPar true α < sW3 := by
      simp only [arcPar, ↓reduceIte]; unfold sW3; linarith
    rw [tubeChart_arcIII a1 a2]
    have e : ΘIII (arcPar true α) = α := by
      simp only [arcPar, ↓reduceIte]; unfold ΘIII; ring
    simp only [arcMap, e, arcW, arcA, ↓reduceIte]

theorem frameMap_eq_rotation (A : ℝ) (cj : Bool) (z : ℂ) :
    frameMap A cj z = rotation (Circle.exp A) (cLIE cj z) := by
  rw [rotation_apply, cLIE_apply]
  rfl

/-- The centre of the one-step similarity. -/
def stepCentre (b : Bool) (α : ℝ) : ℂ := childA k + childC (n := n) • cIf (sign k ^^ true) (arcW b α)

/-- The isometry of the one-step similarity. -/
def stepIso (b : Bool) (α : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  (cLIE (sign k)).trans ((rotation (angleH ((arcPar b α : ℝ) : Real.Angle) ^ 2)).trans
    ((cLIE b).trans ((rotation (Circle.exp (arcA b α))).trans (cLIE (sign k ^^ true)))))

theorem cIf_add (c : Bool) (z w : ℂ) : cIf c (z + w) = cIf c z + cIf c w := by
  cases c <;> simp [cIf]

theorem cIf_real_mul (c : Bool) (r : ℝ) (z : ℂ) : cIf c ((r : ℂ) * z) = (r : ℂ) * cIf c z := by
  cases c <;> simp [cIf]

/-- **The one-step chart on a meridian disk is a similarity onto its image in the parent meridian disk.** -/
theorem idealStep_meridian (b : Bool) {α : ℝ} (hα : α ∈ goodAngles) (ζ : ℂ) :
    idealStep sign k (((branch b α + idealShift : ℝ) : Real.Angle), ζ) =
      (((α + idealShift : ℝ) : Real.Angle),
        stepCentre sign k b α + (childC (n := n) * wtr) • stepIso sign k b α ζ) := by
  rw [idealStep_apply]
  have hc : core (sign k) (((branch b α + idealShift : ℝ) : Real.Angle), ζ) =
      (((α : ℝ) : Real.Angle), arcW b α + (wtr : ℂ) *
        frameMap (arcA b α) b (((angleH ((arcPar b α : ℝ) : Real.Angle) ^ 2 : Circle) : ℂ) * cIf (sign k) ζ)) := by
    unfold core
    rw [gaugeH_apply, twistH_apply]
    show tubeChart (-(((branch b α + idealShift : ℝ)) : Real.Angle),
      ((angleH (-(((branch b α + idealShift : ℝ)) : Real.Angle)) ^ 2 : Circle) : ℂ) * cIf (sign k) ζ) = _
    rw [neg_branch_angle, tubeChart_arcPar b hα]
  rw [hc]
  refine Prod.ext ?_ ?_
  · show ((α : ℝ) : Real.Angle) + ((idealShift : ℝ) : Real.Angle) = _
    rw [← Real.Angle.coe_add]
  · show childA k + childC (n := n) • cIf (sign k ^^ true) (arcW b α + (wtr : ℂ) *
        frameMap (arcA b α) b (((angleH ((arcPar b α : ℝ) : Real.Angle) ^ 2 : Circle) : ℂ) * cIf (sign k) ζ)) = _
    rw [cIf_add, cIf_real_mul, smul_add, ← add_assoc]
    unfold stepCentre
    congr 1
    rw [mul_smul, Complex.real_smul (x := wtr)]
    congr 2
    unfold stepIso
    simp only [LinearIsometryEquiv.trans_apply, cLIE_apply, rotation_apply]
    rw [frameMap_eq_rotation, rotation_apply, cLIE_apply]

/-- **The one-step slice**: the image of the frame meets the meridian disk at `α + idealShift` in exactly the two
meridian disks at `branch false α` and `branch true α`. -/
theorem idealStep_slice {α : ℝ} (hα : α ∈ goodAngles) :
    idealStep sign k '' stageT ∩ {x | x.1 = ((α + idealShift : ℝ) : Real.Angle)} =
      ⋃ b : Bool, idealStep sign k '' meridian (branch b α) := by
  obtain ⟨g1, g2⟩ := goodAngles_generic hα
  have hslice := slice_generic g1 g2
  ext x
  simp only [mem_inter_iff, mem_iUnion]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hang⟩
    change (idealStep sign k p).1 = ((α + idealShift : ℝ) : Real.Angle) at hang
    have hp2 : ‖p.2‖ ≤ 2 := mem_closedBall_zero_iff.1 hp.2
    rw [idealStep_apply] at hang
    have hang' : (core (sign k) p).1 = ((α : ℝ) : Real.Angle) := by
      have : (core (sign k) p).1 + ((idealShift : ℝ) : Real.Angle) =
          ((α : ℝ) : Real.Angle) + ((idealShift : ℝ) : Real.Angle) := by
        rw [← Real.Angle.coe_add]; exact hang
      exact add_right_cancel this
    have ht : twistH (gaugeH (sign k) p) ∈ stageT :=
      ⟨mem_univ _, mem_closedBall_zero_iff.2 (by rw [norm_twist_gauge]; exact hp2)⟩
    have hmem : core (sign k) p ∈ tubeChart '' stageT ∩ {x | x.1 = ((α : ℝ) : Real.Angle)} :=
      ⟨mem_image_of_mem _ ht, hang'⟩
    rw [hslice] at hmem
    have hsrc : ∀ y : Real.Angle × ℂ, ‖y.2‖ ≤ 2 → y ∈ tubeChart.source := fun y hy =>
      mem_tubeChart_source (lt_of_le_of_lt hy (by unfold wtR; norm_num))
    have key : ∀ b : Bool, core (sign k) p ∈ tubeChart '' ({((arcPar b α : ℝ) : Real.Angle)} ×ˢ closedBall (0 : ℂ) 2) →
        p ∈ meridian (branch b α) := by
      rintro b ⟨y, ⟨hy1, hy2⟩, hy⟩
      have e := tubeChart.injOn (hsrc y (mem_closedBall_zero_iff.1 hy2))
        (hsrc _ (by rw [norm_twist_gauge]; exact hp2)) hy
      have e1 : (twistH (gaugeH (sign k) p)).1 = ((arcPar b α : ℝ) : Real.Angle) := by
        rw [← e]; exact hy1
      have e2 : -p.1 = ((arcPar b α : ℝ) : Real.Angle) := e1
      refine ⟨?_, hp.2⟩
      rw [mem_singleton_iff]
      exact neg_injective (e2.trans (neg_branch_angle b α).symm)
    have ef : arcPar false α = (α + 3 * π - 3 / 4) / 4 := by simp [arcPar]
    have et : arcPar true α = (9 * π - 3 / 4 - α) / 4 := by simp [arcPar]
    rcases hmem with h | h
    · exact ⟨false, mem_image_of_mem _ (key false (by rw [ef]; exact h))⟩
    · exact ⟨true, mem_image_of_mem _ (key true (by rw [et]; exact h))⟩
  · rintro ⟨b, ⟨⟨θ, ζ⟩, ⟨hθ, hζ⟩, rfl⟩⟩
    rw [mem_singleton_iff] at hθ
    subst hθ
    refine ⟨mem_image_of_mem _ ⟨mem_univ _, hζ⟩, ?_⟩
    show (idealStep sign k (((branch b α + idealShift : ℝ) : Real.Angle), ζ)).1 = _
    rw [idealStep_meridian sign k b hα]

end Poincare4D.IdealDesign
