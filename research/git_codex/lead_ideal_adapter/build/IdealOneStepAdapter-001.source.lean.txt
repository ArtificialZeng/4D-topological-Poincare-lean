import IdealOneStepAdapterTarget
import IdealStep
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealAdapter
open Set Metric Function
open Poincare4D.IdealDesign
open Poincare4D.ActualDesignOpenCharts
open Poincare4D.ActualTypeIIHatchMeridian (childA_eq childC_eq)
open Poincare4D.BingShrinking.Whitehead (stageT tubeChart)

/-- A continuous circle-valued function on the plane has a real phase. -/
theorem exists_real_phase (u : ℂ → Circle) (hu : Continuous u) :
    ∃ L : ℂ → ℝ, Continuous L ∧ ∀ z, angleH ((L z : ℝ) : Real.Angle) = u z := by
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (angleH.symm (u 0))
  obtain ⟨L, ⟨_, hL⟩, _⟩ := (AddCircle.isCoveringMap_coe (2 * Real.pi)).existsUnique_continuousMap_lifts
    ⟨fun z => angleH.symm (u z), angleH.symm.continuous.comp hu⟩ (0 : ℂ) t ht
  refine ⟨L, L.continuous, fun z => ?_⟩
  have hz := congrFun hL z
  exact (congrArg angleH hz).trans (angleH.apply_symm_apply (u z))

variable {n : ℕ}

def hostRadius (n : ℕ) : ℝ := (9 / 4 : ℝ) * childC (n := n)

theorem host_gap (n : ℕ) : 0 < hostRadius n - 2 * childC (n := n) := by
  have := childC_pos (n := n)
  unfold hostRadius
  nlinarith

/-- All hosting disks fit in a single explicit radial collar. -/
theorem host_collar (k : Fin n) :
    ‖childA k‖ + hostRadius n < 2 - 1 / ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  rw [childA_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  unfold hostRadius
  rw [childC_eq]
  apply (lt_sub_iff_add_lt).mpr
  have he : 2 * (k.val : ℝ) / ((n : ℝ) + 1) + 9 / 4 * (7 / (16 * ((n : ℝ) + 1))) +
      1 / ((n : ℝ) + 1) = (2 * (k.val : ℝ) + 127 / 64) / ((n : ℝ) + 1) := by field_simp; ring
  rw [he]
  apply (div_lt_iff₀ hn).mpr
  nlinarith

/-- Distinct cores cannot meet another port's hosting disk. -/
theorem centers_separated {k j : Fin n} (h : j ≠ k) :
    hostRadius n + 2 * childC (n := n) ≤ ‖childA k - childA j‖ := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hij : k.val ≠ j.val := fun he => h (Fin.ext he.symm)
  have hd : (1 : ℝ) ≤ |(k.val : ℝ) - j.val| := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hlt.le))]
      have : (k.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hgt.le))]
      have : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast hgt
      linarith
  rw [childA_eq, childA_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have he : 2 * (k.val : ℝ) / ((n : ℝ) + 1) - 2 * (j.val : ℝ) / ((n : ℝ) + 1) =
      (2 / ((n : ℝ) + 1)) * ((k.val : ℝ) - j.val) := by ring
  rw [he, abs_mul, abs_of_pos (div_pos (by norm_num) hn)]
  unfold hostRadius
  rw [childC_eq]
  have hm := mul_le_mul_of_nonneg_left hd (le_of_lt (div_pos (by norm_num : (0 : ℝ) < 2) hn))
  have hb : (9 / 4 : ℝ) * (7 / (16 * ((n : ℝ) + 1))) + 2 * (7 / (16 * ((n : ℝ) + 1))) ≤
      2 / ((n : ℝ) + 1) := by
    field_simp
    nlinarith
  linarith

/-- A scalar cutoff, equal to one on the core and zero outside its host. -/
def hostCut (k : Fin n) (Z : ℂ) : ℝ :=
  max 0 (min 1 ((hostRadius n - ‖Z - childA k‖) / (hostRadius n - 2 * childC (n := n))))

theorem continuous_hostCut (k : Fin n) : Continuous (hostCut k) := by
  unfold hostCut
  fun_prop

theorem hostCut_core (k : Fin n) {Z : ℂ} (hZ : Z ∈ childCore k) : hostCut k Z = 1 := by
  have hz : ‖Z - childA k‖ ≤ 2 * childC (n := n) := by simpa only [childCore, mem_closedBall, dist_eq_norm] using hZ
  have hg := host_gap n
  unfold hostCut
  rw [min_eq_left ((le_div_iff₀ hg).mpr (by linarith)), max_eq_right (by norm_num)]

theorem hostCut_off (k : Fin n) {Z : ℂ} (hZ : hostRadius n ≤ ‖Z - childA k‖) : hostCut k Z = 0 := by
  unfold hostCut
  apply max_eq_left
  exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (host_gap n).le)

theorem hostCut_other {k j : Fin n} (h : j ≠ k) {Z : ℂ} (hZ : Z ∈ childCore k) : hostCut j Z = 0 := by
  apply hostCut_off
  have hz : ‖Z - childA k‖ ≤ 2 * childC (n := n) := by simpa only [childCore, mem_closedBall, dist_eq_norm] using hZ
  have ht : ‖childA k - childA j‖ ≤ ‖Z - childA k‖ + ‖Z - childA j‖ := by
    calc
      _ = ‖(childA k - Z) + (Z - childA j)‖ := by congr 1; abel
      _ ≤ _ := by simpa only [norm_sub_rev (childA k) Z] using norm_add_le (childA k - Z) (Z - childA j)
  have hs := centers_separated h
  linarith


def phaseShear (ℓ : ℂ → ℝ) (hc : Continuous ℓ) : TorusAmbient ≃ₜ TorusAmbient where
  toFun x := (x.1 + ((ℓ x.2 : ℝ) : Real.Angle), x.2)
  invFun x := (x.1 - ((ℓ x.2 : ℝ) : Real.Angle), x.2)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Computational identity; the raw correction has no support assertion. -/
theorem raw_factor (sign : Fin n → Bool) (k : Fin n) (x : TorusAmbient) :
    stepChart sign k x =
      (angleH.symm (correctionPhase sign k (idealStep sign k x).2 * angleH (idealStep sign k x).1),
        (idealStep sign k x).2) := by
  let b := conjH (sign k ^^ true) (tubeChart (twistH (gaugeH (sign k) x)))
  change (angleH.symm (childPhase sign k b.2 * angleH b.1), childA k + childC • b.2) =
    (angleH.symm (correctionPhase sign k (childA k + childC • b.2) *
      angleH (b.1 + (idealShift : Real.Angle))), childA k + childC • b.2)
  simp only [correctionPhase, add_sub_cancel_left, smul_smul,
    inv_mul_cancel₀ (childC_ne (n := n)), one_smul, angleH_apply, Real.Angle.toCircle_add]
  congr 2
  simp [mul_assoc, mul_left_comm, mul_comm]

/-- The simultaneous supported node shear. -/
theorem oneStepAdapter_holds : oneStepAdapterTarget := by
  intro n sign
  classical
  have hp : ∀ k : Fin n, Continuous (correctionPhase sign k) := fun k =>
    ((continuous_childPhase sign k).comp
      ((continuous_id.sub continuous_const).const_smul (childC (n := n))⁻¹)).mul continuous_const
  choose L hLc hLe using fun k : Fin n => exists_real_phase (correctionPhase sign k) (hp k)
  let ℓ : ℂ → ℝ := fun Z => ∑ k : Fin n, hostCut k Z * L k Z
  have hc : Continuous ℓ := continuous_finsetSum _ fun k _ => (continuous_hostCut k).mul (hLc k)
  have hcore : ∀ (k : Fin n) (Z : ℂ), Z ∈ childCore k → ℓ Z = L k Z := by
    intro k Z hz
    dsimp [ℓ]
    rw [Finset.sum_eq_single k]
    · rw [hostCut_core k hz, one_mul]
    · intro j _ hj
      rw [hostCut_other hj hz, zero_mul]
    · simp
  have hoff : ∀ Z ∉ nodeSupport n, ℓ Z = 0 := by
    intro Z hz
    apply Finset.sum_eq_zero
    intro k _
    rw [hostCut_off k, zero_mul]
    exact le_of_not_gt (fun h => hz (mem_iUnion.mpr ⟨k, by simpa [hostRadius, dist_eq_norm] using h⟩))
  refine ⟨ℓ, phaseShear ℓ hc, ⟨hc, fun _ => rfl, ?_, hoff, ?_, ?_, ?_, ?_⟩⟩
  · intro k Z hz
    rw [hcore k Z hz]
    exact hLe k Z
  · let ρ : ℝ := 2 - 1 / ((n : ℝ) + 1)
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 := by
      apply (div_le_iff₀ hn).mpr
      norm_num
    refine ⟨ρ, by dsimp [ρ]; linarith, by dsimp [ρ]; linarith [one_div_pos.mpr hn], ?_⟩
    intro Z hz
    apply hoff
    intro hmem
    obtain ⟨k, hk⟩ := mem_iUnion.mp hmem
    have hk' : ‖Z - childA k‖ < hostRadius n := by simpa [hostRadius, dist_eq_norm] using hk
    have ht := norm_sub_norm_le Z (childA k)
    have hh := host_collar k
    dsimp [ρ] at hz
    linarith
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      refine ⟨(x.1 - ((ℓ x.2 : ℝ) : Real.Angle), x.2), hx, ?_⟩
      ext <;> simp [phaseShear]
  · intro k x hx
    have hm : (idealStep sign k x).2 ∈ childCore k := by
      rw [childCore, mem_closedBall, dist_eq_norm]
      have hb := idealStep_sub_le sign k (mem_closedBall_zero_iff.mp hx.2)
      have hpos := childC_pos (n := n)
      nlinarith
    rw [raw_factor sign k x]
    apply Prod.ext
    · apply angleH.injective
      rw [Homeomorph.apply_symm_apply]
      change _ = angleH ((idealStep sign k x).1 + ((ℓ (idealStep sign k x).2 : ℝ) : Real.Angle))
      calc
        _ = angleH (idealStep sign k x).1 * angleH ((ℓ (idealStep sign k x).2 : ℝ) : Real.Angle) := by
          rw [hcore k _ hm, hLe]
          exact mul_comm _ _
        _ = _ := by simp only [angleH_apply, Real.Angle.toCircle_add]
    · rfl
  · intro k
    simp only [stepChart, idealStep, OpenPartialHomeomorph.trans_source,
      Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ, univ_inter]

end Poincare4D.IdealAdapter
