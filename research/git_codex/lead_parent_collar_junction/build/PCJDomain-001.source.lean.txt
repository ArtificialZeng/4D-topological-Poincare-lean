import PCollStatementsR2
import PCollR2Sanity

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas

/-- Candidate width, chosen before the profile. Quantitative sufficiency is separate. -/
def pcjEta : ℝ := 1 / 1024
/-- Candidate upper threshold; later estimates may require a smaller value. -/
def pcjC : ℝ := 1 / 1024

theorem pcj_constants : 0 < pcjEta ∧ pcjEta ≤ 1 / 32 ∧ pcjEta < 9 / 1000 ∧
    0 < pcjC ∧ pcjC < 1 / 8 := by
  norm_num [pcjEta, pcjC]

theorem pcj_kappa_ratio {κ : ℝ} (hκ : κ ≤ pcjC * pcjEta) : κ / pcjEta < 1 / 8 := by
  apply (div_lt_iff₀ pcj_constants.1).2
  have := pcj_constants.2.2.2.2
  nlinarith [pcj_constants.1]

theorem pcj_regDepth_nonneg (lam : ℝ → ℝ) (D : ℝ) (ζ : ℂ) :
    0 ≤ regDepth lam D ζ := Real.sqrt_nonneg _

theorem pcj_depth_le (lam : ℝ → ℝ) (D : ℝ) (ζ : ℂ) :
    |D| ≤ regDepth lam D ζ := by
  unfold regDepth
  exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (lam ‖ζ‖)])

theorem pcj_regDepth_pos {lam : ℝ → ℝ} {δ L κ : ℝ} (hp : IsProfile lam δ L κ)
    {j : Bool} {ρ η : ℝ} {q : ℂ × ℂ} (hq : q ∈ jBoxR2 j δ ρ η) :
    0 < regDepth lam (-q.1.im) q.2 := by
  rcases hq.2.2.2 with hi | hz
  · have h := pcj_depth_le lam (-q.1.im) q.2
    rw [abs_of_pos (neg_pos.mpr hi)] at h
    linarith
  · exact regDepth_pos_annulus lam hp _ hz

theorem pcj_depth_ratio {lam : ℝ → ℝ} {δ L κ : ℝ} (hp : IsProfile lam δ L κ)
    {j : Bool} {ρ η : ℝ} {q : ℂ × ℂ} (hq : q ∈ jBoxR2 j δ ρ η)
    (hi : q.1.im ≤ 0) :
    0 ≤ (-q.1.im) / regDepth lam (-q.1.im) q.2 ∧
    (-q.1.im) / regDepth lam (-q.1.im) q.2 ≤ 1 := by
  have hw := pcj_regDepth_pos hp hq
  constructor
  · exact div_nonneg (neg_nonneg.mpr hi) hw.le
  · apply (div_le_one hw).2
    simpa [abs_of_nonneg (neg_nonneg.mpr hi)] using pcj_depth_le lam (-q.1.im) q.2

theorem pcj_isOpen_box (j : Bool) (δ ρ η : ℝ) : IsOpen (jBoxR2 j δ ρ η) := by
  unfold jBoxR2
  have hx : Continuous (fun q : ℂ × ℂ => |q.1.re - jTau j|) := by fun_prop
  have hi : Continuous (fun q : ℂ × ℂ => |q.1.im|) := by fun_prop
  have hz : Continuous (fun q : ℂ × ℂ => ‖q.2‖) := by fun_prop
  have him : Continuous (fun q : ℂ × ℂ => q.1.im) := by fun_prop
  exact (isOpen_lt hx continuous_const).inter ((isOpen_lt hi continuous_const).inter
    ((isOpen_lt hz continuous_const).inter
      ((isOpen_lt him continuous_const).union (isOpen_lt continuous_const hz))))

end Poincare4D.ParentCollarLead
