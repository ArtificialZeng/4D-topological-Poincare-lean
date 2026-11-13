import SBaseStatements

/-! Checked geometry of the explicit A1 plumbing domain. Chart existence and
smooth compatibility are not asserted. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
namespace Poincare4D.SBase
open GlobalSelfPlumbing (normalRadius portRadius)
open SmoothStageLead (H4)
open ThreeStageSmoothAtlas (collarRadius1 collarRadius2 collarRadialInv)

/-- The advertised inverse is exact at the concave corner as well as off it. -/
theorem plumbing_radial_inverse (D σ : ℝ) :
    collarRadialInv (collarRadius1 D σ) (collarRadius2 D σ) = (σ, D) :=
  ThreeStageSmoothAtlas.collarRadialInv_radius σ D

theorem plumbing_radii_continuous (i : Bool) :
    Continuous (fun u : H4 => if i then collarRadius1 (u.val 0) (u.val 1)
      else collarRadius2 (u.val 0) (u.val 1)) := by
  cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    simp only [collarRadius1, collarRadius2] <;> fun_prop

theorem plumbing_domain_open (σ η : ℝ) : IsOpen (plumbingDomain σ η) := by
  have h0 : Continuous (fun u : H4 => u.val 0) := by fun_prop
  have h1 : Continuous (fun u : H4 => u.val 1) := by fun_prop
  have h2 : Continuous (fun u : H4 => u.val 2) := by fun_prop
  have h3 : Continuous (fun u : H4 => u.val 3) := by fun_prop
  have hr1 : Continuous (fun u : H4 => collarRadius1 (u.val 0) (u.val 1)) := by
    simpa using plumbing_radii_continuous true
  have hr2 : Continuous (fun u : H4 => collarRadius2 (u.val 0) (u.val 1)) := by
    simpa using plumbing_radii_continuous false
  exact (isOpen_lt h0 continuous_const).inter
    ((isOpen_lt ((h1.sub continuous_const).abs) continuous_const).inter
    ((isOpen_lt h2.abs continuous_const).inter
    ((isOpen_lt h3.abs continuous_const).inter
    ((isOpen_lt continuous_const hr1).inter
    ((isOpen_lt hr1 continuous_const).inter
    ((isOpen_lt continuous_const hr2).inter
      (isOpen_lt hr2 continuous_const)))))))

/-- Positive model height lies in the cross interior: one radius is strictly
below the plumbing normal radius. Merely one radius equal to r is not a boundary test. -/
theorem plumbing_positive_interior {D : ℝ} (hD : 0 < D) (σ : ℝ) :
    collarRadius1 D σ < normalRadius ∨ collarRadius2 D σ < normalRadius := by
  let Q := Real.sqrt (σ^2 + D^2)
  have hQ : Q^2 = σ^2 + D^2 := Real.sq_sqrt (by positivity)
  have hQ0 : 0 ≤ Q := Real.sqrt_nonneg _
  have hS : Q < |σ| + 2 * D := by
    have hs : 0 < |σ| + 2 * D := by positivity
    have ha : 0 ≤ |σ| := abs_nonneg σ
    have ha2 : |σ|^2 = σ^2 := sq_abs σ
    have hp : 0 < D^2 := sq_pos_of_pos hD
    have hmul : 0 ≤ |σ| * D := mul_nonneg ha hD.le
    nlinarith
  rcases le_total 0 σ with hσ | hσ
  · right
    rw [abs_of_nonneg hσ] at hS
    unfold collarRadius2
    change normalRadius + (-σ + Q) / 2 - D < normalRadius
    linarith
  · left
    rw [abs_of_nonpos hσ] at hS
    unfold collarRadius1
    change normalRadius + (σ + Q) / 2 - D < normalRadius
    linarith

/-- The union of the two actual lateral boundary sheets, including their
intersection, is exactly model height zero. -/
theorem plumbing_boundary_iff (D σ : ℝ) (hD : 0 ≤ D) :
    ((collarRadius1 D σ = normalRadius ∧ normalRadius ≤ collarRadius2 D σ) ∨
     (collarRadius2 D σ = normalRadius ∧ normalRadius ≤ collarRadius1 D σ)) ↔ D = 0 := by
  constructor
  · intro hb
    by_contra hn
    rcases plumbing_positive_interior (lt_of_le_of_ne hD (Ne.symm hn)) σ with h | h
    · rcases hb with hb | hb <;> linarith [hb.1, hb.2]
    · rcases hb with hb | hb <;> linarith [hb.1, hb.2]
  · rintro rfl
    simp only [collarRadius1, collarRadius2]
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
    rcases le_total 0 σ with hσ | hσ
    · right
      rw [abs_of_nonneg hσ]
      constructor <;> linarith
    · left
      rw [abs_of_nonpos hσ]
      constructor <;> linarith

/-- Every requested plumbing centre actually belongs to its explicit domain. -/
theorem plumbing_domain_nonempty (σ η : ℝ) (hσ : |σ| < portRadius - normalRadius) (hη : 0 < η) :
    (plumbingDomain σ η).Nonempty := by
  let u : H4 := ⟨!₂[(0 : ℝ), σ, 0, 0], by simp⟩
  refine ⟨u, ?_⟩
  change 0 < η ∧ |σ - σ| < η ∧ |(0 : ℝ)| < Real.pi ∧ |(0 : ℝ)| < Real.pi ∧
    0 < collarRadius1 0 σ ∧ collarRadius1 0 σ < portRadius ∧
    0 < collarRadius2 0 σ ∧ collarRadius2 0 σ < portRadius
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hr : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
  have habs : 0 ≤ |σ| := abs_nonneg σ
  have hge : -|σ| ≤ σ := neg_abs_le σ
  have hle : σ ≤ |σ| := le_abs_self σ
  refine ⟨hη, by simpa using hη, by simpa using hπ, by simpa using hπ, ?_, ?_, ?_, ?_⟩ <;>
    simp only [collarRadius1, collarRadius2] <;>
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs] <;>
    norm_num [normalRadius, portRadius] at hσ hr ⊢ <;> linarith only [hσ, hle, hge, hr, habs]
end Poincare4D.SBase
