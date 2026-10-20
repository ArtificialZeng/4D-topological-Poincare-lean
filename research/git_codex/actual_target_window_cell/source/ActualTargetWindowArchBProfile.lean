import ActualTargetWindowDeletionBranches
import ActualTargetWindowCell

/-! The actual symmetric B arch and its literal original-parameter profile. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualSignedRamifiedDesignBridge

def archBRadius (x : ℝ × ℂ) : ℝ :=
  Real.sqrt (x.2.im ^ 2 + (max (128 * ((2 * Real.pi + θB) - x.1)) 0) ^ 2)

def archBProfile (x : ℝ × ℂ) : Prop :=
  x.1 ∈ windowInterval ∧ (archBRadius x - 1) ^ 2 + x.2.re ^ 2 < (1 / 32 : ℝ) ^ 2

def inverseWindowR (s : Bool) (x : ℝ × ℂ) : ℝ × ℂ :=
  (4 * Real.pi - x.1, -(bconj (xor s true) I) * x.2)

theorem windowR_inverse (s : Bool) (x : ℝ × ℂ) :
    windowR s (inverseWindowR s x) = x := by
  apply Prod.ext
  · dsimp [windowR, inverseWindowR]; ring
  · change bconj (xor s true) I * (-(bconj (xor s true) I) * x.2) = x.2
    rw [neg_mul, mul_neg, ← mul_assoc, bconj_I_sq]
    ring

theorem inverseWindowR_interval (s : Bool) {x : ℝ × ℂ} (hx : x.1 ∈ windowInterval) :
    (inverseWindowR s x).1 ∈ windowInterval := windowR_interval s hx

theorem archBProfile_windowR (s : Bool) (x : ℝ × ℂ) :
    archBProfile (windowR s x) ↔ archAProfile x := by
  have hr : (windowR s x).2.re ^ 2 = x.2.im ^ 2 := by cases s <;> simp [windowR, bconj]
  have hi : (windowR s x).2.im ^ 2 = x.2.re ^ 2 := by cases s <;> simp [windowR, bconj]
  have hh : 128 * ((2 * Real.pi + θB) - (windowR s x).1) =
      128 * (x.1 - (2 * Real.pi + θA)) := by dsimp [windowR, θA, θB]; ring
  have hrad : archBRadius (windowR s x) = archARadius x := by
    simp only [archBRadius, archARadius, hi, hh]
  have hw : (windowR s x).1 ∈ windowInterval ↔ x.1 ∈ windowInterval := by
    change (thF' ≤ 4 * Real.pi - x.1 ∧ 4 * Real.pi - x.1 ≤ 2 * Real.pi + 1 / 4) ↔ _
    change _ ↔ thF' ≤ x.1 ∧ x.1 ≤ 2 * Real.pi + 1 / 4
    unfold thF'; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  simp only [archBProfile, archAProfile, hw, hrad, hr]

theorem archAProfile_inverseWindowR (s : Bool) (x : ℝ × ℂ) :
    archAProfile (inverseWindowR s x) ↔ archBProfile x := by
  have hr : (inverseWindowR s x).2.re ^ 2 = x.2.im ^ 2 := by cases s <;> simp [inverseWindowR, bconj]
  have hi : (inverseWindowR s x).2.im ^ 2 = x.2.re ^ 2 := by cases s <;> simp [inverseWindowR, bconj]
  have hh : 128 * ((inverseWindowR s x).1 - (2 * Real.pi + θA)) =
      128 * ((2 * Real.pi + θB) - x.1) := by dsimp [inverseWindowR, θA, θB]; ring
  have hrad : archARadius (inverseWindowR s x) = archBRadius x := by
    simp only [archBRadius, archARadius, hr, hh]
  have hw : (inverseWindowR s x).1 ∈ windowInterval ↔ x.1 ∈ windowInterval := by
    change (thF' ≤ 4 * Real.pi - x.1 ∧ 4 * Real.pi - x.1 ≤ 2 * Real.pi + 1 / 4) ↔ _
    change _ ↔ thF' ≤ x.1 ∧ x.1 ≤ 2 * Real.pi + 1 / 4
    unfold thF'; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  simp only [archBProfile, archAProfile, hw, hrad, hi]

/-- Recover the true angle from the already-proved actual target formulas. -/
theorem tubeChart_band_fst_of_le {σ : ℝ} (h1 : sI ≤ σ) (h2 : σ ≤ sIII)
    {ζ : ℂ} (hn : ‖ζ‖ ≤ 2) :
    (tubeChart ((σ : Real.Angle), ζ)).1 = (bandLev (σ, ζ) : Real.Angle) := by
  apply toCircle_inj'
  apply Subtype.ext
  rw [Real.Angle.toCircle_coe]
  have hnr : GlobalSelfPlumbing.normalRadius ≠ 0 := by norm_num [GlobalSelfPlumbing.normalRadius]
  exact smul_right_injective ℂ hnr
    ((target_tubeBoundaryParam false (σ : Real.Angle) ζ hn).2.symm.trans
      (bandPt_target_coordinates false h1 h2 hn).2)

/-- The original reflected B-parameter has exactly windowR of the original
A point, including the physical normal-circle coordinate. -/
theorem archB_target_coordinates (s : Bool) {σ : ℝ}
    (h1 : sI ≤ σ) (h2 : σ ≤ sIII) {ζ : ℂ} (hn : ‖ζ‖ ≤ 2) :
    let a := tubeBoundaryParam ((cA + cB - σ : ℝ) : Real.Angle) ζ hn
    ((target s true false a).1 : ℂ) = (windowR s (bandPt (xor s true) (σ, ζ))).2 ∧
    ((target s true false a).2 : ℂ) = GlobalSelfPlumbing.normalRadius •
      ((Circle.exp (windowR s (bandPt (xor s true) (σ, ζ))).1 : Circle) : ℂ) := by
  obtain ⟨hq, hh⟩ := target_tubeBoundaryParam s ((cA + cB - σ : ℝ) : Real.Angle) ζ hn
  have ht := tubeChart_sym h1 h2 ζ
  constructor
  · rw [hq, ht]
    dsimp only [windowR, bandPt]
    rw [bconj_mul]
    ring
  · rw [hh, ht, tubeChart_band_fst_of_le h1 h2 hn,
      ← Real.Angle.coe_neg, Real.Angle.toCircle_coe]
    change GlobalSelfPlumbing.normalRadius • ((Circle.exp (-bandLev (σ, ζ)) : Circle) : ℂ) =
      GlobalSelfPlumbing.normalRadius • ((Circle.exp (4 * Real.pi - bandLev (σ, ζ)) : Circle) : ℂ)
    rw [exp_four_pi_sub]

/-- The B interval in the same original Parameters used by target. -/
def actualArchBDeleted (s : Bool) : Set (ℝ × ℂ) :=
  {x | x.1 ∈ windowInterval ∧ ∃ (a : Parameters) (σ : ℝ),
    sI ≤ σ ∧ σ ≤ sIII ∧ a.1 = -((cA + cB - σ : ℝ) : Real.Angle) ∧ ‖(a.2 : ℂ)‖ < 2 ∧
    ((target s true false a).1 : ℂ) = x.2 ∧
    ((target s true false a).2 : ℂ) = GlobalSelfPlumbing.normalRadius •
      ((Circle.exp x.1 : Circle) : ℂ)}

theorem actualArchBDeleted_iff_profile (s : Bool) (x : ℝ × ℂ) :
    x ∈ actualArchBDeleted s ↔ archBProfile x := by
  constructor
  · rintro ⟨hxw, a, σ, hσ1, hσ2, haσ, han, haq, hah⟩
    let g := parameterGauge true false a
    let ζ : ℂ := (g.1.toCircle : ℂ) ^ 2 * (g.2 : ℂ)
    have hg : g.1 = ((cA + cB - σ : ℝ) : Real.Angle) := by
      change -a.1 = ((cA + cB - σ : ℝ) : Real.Angle)
      rw [haσ, neg_neg]
    have hζ : ‖ζ‖ < 2 := by
      change ‖(g.1.toCircle : ℂ) ^ 2 * (g.2 : ℂ)‖ < 2
      rw [norm_twist]
      exact han
    let z := windowR s (bandPt (xor s true) (σ, ζ))
    let b := tubeBoundaryParam ((cA + cB - σ : ℝ) : Real.Angle) ζ hζ.le
    have hbase : ((target s true false a).1 : ℂ) = ((target s true false b).1 : ℂ) := by
      rw [target_base_baseConj]
      change 4 * bconj (xor s true) (tubeChart (g.1, ζ)).2 = _
      rw [hg]
      exact (target_tubeBoundaryParam s _ ζ hζ.le).1.symm
    have hnormal : ((target s true false a).2 : ℂ) = ((target s true false b).2 : ℂ) := by
      rw [target_normal]
      change GlobalSelfPlumbing.normalRadius • ((tubeChart (g.1, ζ)).1.toCircle : ℂ) = _
      rw [hg]
      exact (target_tubeBoundaryParam s _ ζ hζ.le).2.symm
    obtain ⟨hbq, hbh⟩ := archB_target_coordinates s hσ1 hσ2 hζ.le
    have hprof : archBProfile z := (archBProfile_windowR s _).mpr
      (archAInterior_subset_profile (xor s true) ⟨σ, ζ, hσ1, hσ2, hζ, rfl⟩)
    have hexp : Circle.exp z.1 = Circle.exp x.1 := by
      apply Subtype.ext
      have hnr : GlobalSelfPlumbing.normalRadius ≠ 0 := by norm_num [GlobalSelfPlumbing.normalRadius]
      exact smul_right_injective ℂ hnr (hbh.symm.trans (hnormal.symm.trans hah))
    have he : z = x := Prod.ext (circle_exp_injective_window hprof.1 hxw hexp)
      (hbq.symm.trans (hbase.symm.trans haq))
    exact he ▸ hprof
  · intro hx
    have hp := (archAProfile_inverseWindowR s x).mpr hx
    obtain ⟨σ, ζ, h1, h2, hn, he⟩ := archAProfile_parameters (xor s true) hp
    refine ⟨hx.1, tubeBoundaryParam ((cA + cB - σ : ℝ) : Real.Angle) ζ hn.le,
      σ, h1, h2, rfl, (norm_untwistDisk _ _ hn.le).trans_lt hn, ?_⟩
    have hh := archB_target_coordinates s h1 h2 hn.le
    rw [he, windowR_inverse] at hh
    exact hh

/-- Full strict deletion in the actual window, with no longitude-branch input. -/
theorem actualDeleted_iff_two_profiles (s : Bool) {x : ℝ × ℂ}
    (hw : x.1 ∈ windowInterval) :
    x ∈ actualDeleted s ↔ archAProfile x ∨ archBProfile x := by
  constructor
  · rintro ⟨a, han, haq, hah⟩
    let g := parameterGauge true false a
    let ζ : ℂ := (g.1.toCircle : ℂ) ^ 2 * (g.2 : ℂ)
    have hang : (tubeChart (g.1, ζ)).1 = (x.1 : Real.Angle) := by
      apply toCircle_inj'
      apply Subtype.ext
      rw [Real.Angle.toCircle_coe]
      have hnr : GlobalSelfPlumbing.normalRadius ≠ 0 := by norm_num [GlobalSelfPlumbing.normalRadius]
      apply smul_right_injective ℂ hnr
      rw [target_normal] at hah
      exact hah
    rcases tube_core_window_cases hw hang with ⟨σ, h1, h2, he⟩ | ⟨σ, h1, h2, he⟩
    · left
      apply (actualArchADeleted_iff_profile s x).mp
      refine ⟨hw, a, σ, h1, h2, ?_, han, haq, hah⟩
      have hh := congrArg (fun u : Real.Angle => -u) he
      change -(-a.1) = -(σ : Real.Angle) at hh
      simpa only [neg_neg] using hh
    · right
      apply (actualArchBDeleted_iff_profile s x).mp
      refine ⟨hw, a, σ, h1, h2, ?_, han, haq, hah⟩
      have hh := congrArg (fun u : Real.Angle => -u) he
      change -(-a.1) = -((cA + cB - σ : ℝ) : Real.Angle) at hh
      simpa only [neg_neg] using hh
  · rintro (ha | hb)
    · exact archAProfile_mem_actualDeleted s ha
    · obtain ⟨_, a, σ, _, _, _, hn, hq, hh⟩ := (actualArchBDeleted_iff_profile s x).mpr hb
      exact ⟨a, hn, hq, hh⟩

/-- The actual literal target complement is exactly the closed outside of
both explicitly scaled arch grooves. All original Parameters are eliminated. -/
theorem targetWindowCoord_iff_two_grooves (s : Bool) (x : ℝ × ℂ) :
    x ∈ targetWindowCoord s ↔ x.1 ∈ windowInterval ∧ ‖x.2‖ ≤ 8 ∧
      (1 / 32 : ℝ) ^ 2 ≤ (archARadius x - 1) ^ 2 + x.2.im ^ 2 ∧
      (1 / 32 : ℝ) ^ 2 ≤ (archBRadius x - 1) ^ 2 + x.2.re ^ 2 := by
  constructor
  · rintro ⟨hw, hq, hd⟩
    refine ⟨hw, hq, ?_, ?_⟩
    · by_contra hc
      exact hd ((actualDeleted_iff_two_profiles s hw).mpr (Or.inl ⟨hw, not_le.mp hc⟩))
    · by_contra hc
      exact hd ((actualDeleted_iff_two_profiles s hw).mpr (Or.inr ⟨hw, not_le.mp hc⟩))
  · rintro ⟨hw, hq, ha, hb⟩
    refine ⟨hw, hq, ?_⟩
    intro hd
    rcases (actualDeleted_iff_two_profiles s hw).mp hd with h | h
    · exact (not_lt.mpr ha) h.2
    · exact (not_lt.mpr hb) h.2

/-- Both signs have the same literal coordinate exterior; s only changes
its parametrization by the original coface. -/
theorem targetWindowCoord_sign_independent (s s' : Bool) :
    targetWindowCoord s = targetWindowCoord s' := by
  ext x
  rw [targetWindowCoord_iff_two_grooves, targetWindowCoord_iff_two_grooves]

/-- The candidate cells are the original signed coordinate quadrants with
the two actual groove inequalities, without any ball/product certificate. -/
theorem cell_iff_two_grooves (s a b : Bool) (x : ℝ × ℂ) :
    x ∈ cell s a b ↔ x.1 ∈ windowInterval ∧ ‖x.2‖ ≤ 8 ∧
      (1 / 32 : ℝ) ^ 2 ≤ (archARadius x - 1) ^ 2 + x.2.im ^ 2 ∧
      (1 / 32 : ℝ) ^ 2 ≤ (archBRadius x - 1) ^ 2 + x.2.re ^ 2 ∧
      0 ≤ sgn a * x.2.re ∧ 0 ≤ sgn b * x.2.im := by
  simp only [cell, Set.mem_inter_iff, targetWindowCoord_iff_two_grooves, quadrant, Set.mem_ofPred_eq]
  tauto

end Poincare4D.ActualBoundaryPsi.TargetWindowCell
