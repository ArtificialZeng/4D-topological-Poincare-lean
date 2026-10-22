import CutoffRadialSmoothTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCutoffRadialRoot
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open NativeCriticalAttachment ActualJointRoundingContract

variable {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel 5) H} {f : X → ℝ} {c η : ℝ}
  {D : MorseChart 5 2 (by decide) c I f}

def scalarSlope (q : RoundingData D η) (t a w : ℝ) : ℝ :=
  (1+(1-t)*(cap q a-a+2*q.ε)*
    (deriv Real.smoothTransition ((a+w-q.R₀^2)/(q.R₁^2-q.R₀^2))/(q.R₁^2-q.R₀^2)))/2

theorem scalar_hasDerivAt_radius (q : RoundingData D η) (t a w : ℝ) :
    HasDerivAt (scalar q t a) (scalarSlope q t a w) w := by
  have htr : HasDerivAt (cutoff q a)
      (deriv Real.smoothTransition ((a+w-q.R₀^2)/(q.R₁^2-q.R₀^2))/(q.R₁^2-q.R₀^2)) w := by
    have hd := (((Real.smoothTransition.contDiff (n:=(1:ℕ∞))).differentiable
      (by norm_num)) ((a+w-q.R₀^2)/(q.R₁^2-q.R₀^2))).hasDerivAt
    have hi := (((hasDerivAt_const w a).add (hasDerivAt_id w)).sub_const (q.R₀^2)).div_const
      (q.R₁^2-q.R₀^2)
    convert hd.comp w hi using 1
    · funext z
      rfl
    · simp [div_eq_mul_inv]
  have hd := (((hasDerivAt_id w).sub_const ((1-t)*cap q a+t*(a+2*q.ε))).add
    (htr.const_mul ((1-t)*(cap q a-a+2*q.ε)))).div_const 2
  convert hd using 1
  · funext z
    rfl
  · rfl

theorem scalarSlope_ge (q : RoundingData D η) {b : ℝ} (hb : 0<b) (hq : Ratios q b)
    {t a : ℝ} (ht : t≤1) (ha : a≤3*b/4) (w : ℝ) :
    1/2 ≤ scalarSlope q t a w := by
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) (beta_nonneg q hb hq ha))
    (div_nonneg (smoothTransition_deriv_nonneg ((a+w-q.R₀^2)/(q.R₁^2-q.R₀^2)))
      (gap_pos q).le)
  dsimp [scalarSlope]
  linarith

/-- Joint smooth scalar equation on real time, real negative coordinates,
and the real squared positive radius. -/
def jointScalar (q : RoundingData D η) (z : (ℝ×Neg)×ℝ) : ℝ :=
  scalar q z.1.1 (‖z.1.2‖^2) z.2

theorem jointScalar_contDiff (q : RoundingData D η) : ContDiff ℝ ∞ (jointScalar q) := by
  have hn : ContDiff ℝ ∞ (fun z : (ℝ×Neg)×ℝ => ‖z.1.2‖^2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_snd.comp contDiff_fst)
  have hcap : ContDiff ℝ ∞ (fun z : (ℝ×Neg)×ℝ => cap q (‖z.1.2‖^2)) := by
    exact (smoothCap_contDiff q.ε q.r q.δ).comp hn
  unfold jointScalar scalar cutoff
  fun_prop

theorem jointScalar_partial_radius (q : RoundingData D η) (p : ℝ×Neg) (w : ℝ) :
    fderiv ℝ (jointScalar q) (p,w) ∘L ContinuousLinearMap.inr ℝ (ℝ×Neg) ℝ =
      (1 : ℝ →L[ℝ] ℝ).smulRight (scalarSlope q p.1 (‖p.2‖^2) w) := by
  have h := ((jointScalar_contDiff q).differentiable (by norm_num) (p,w)).hasFDerivAt.comp w
    (hasFDerivAt_prodMk_right p w)
  exact h.unique (scalar_hasDerivAt_radius q p.1 (‖p.2‖^2) w).hasFDerivAt

theorem jointScalar_partial_invertible (q : RoundingData D η) {b : ℝ}
    (hb : 0<b) (hq : Ratios q b) (p : ℝ×Neg) (hp : p∈parameterSet b) (w : ℝ) :
    (fderiv ℝ (jointScalar q) (p,w) ∘L ContinuousLinearMap.inr ℝ (ℝ×Neg) ℝ).IsInvertible := by
  rw [jointScalar_partial_radius]
  let m := scalarSlope q p.1 (‖p.2‖^2) w
  have hm : m≠0 := by
    have h := scalarSlope_ge q hb hq hp.1.2 hp.2 w
    dsimp [m]
    linarith
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := m⁻¹ • ContinuousLinearMap.id ℝ ℝ)
  · apply ContinuousLinearMap.ext
    intro x
    change (m⁻¹*x)*m=x
    field_simp
  · apply ContinuousLinearMap.ext
    intro x
    change m⁻¹*(x*m)=x
    field_simp

end Poincare4D.ActualCutoffRadialRoot
