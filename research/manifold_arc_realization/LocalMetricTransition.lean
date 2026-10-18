import LocalMetricIsometry
import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.CoefficientPullback
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter DifferentialGeometry DifferentialGeometry.Analysis
open scoped ContDiff Topology
namespace Poincare4D.ManifoldArcRealization.LocalMetricTransition
theorem fderiv_fderiv_eq_raisedKoszulOp_of_pullback {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ContinuousDualEquiv E] [FiniteDimensional ℝ E]
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    {b c : E → E →L[ℝ] E →L[ℝ] ℝ} {Φ : E → E}
    (hc : ContDiffOn ℝ 1 c V) (hcsymm : ∀ z ∈ V, ∀ u v : E, c z u v = c z v u)
    (hcco : ∀ z ∈ V, IsCoercive (c z)) (hΦ : ContDiffOn ℝ 2 Φ U) (hΦUV : MapsTo Φ U V)
    (hΦinv : ∀ y ∈ U, (fderiv ℝ Φ y).IsInvertible)
    (hpull : ∀ y ∈ U, ∀ u v : E, b y u v = c (Φ y) (fderiv ℝ Φ y u) (fderiv ℝ Φ y v))
    {y : E} (hy : y ∈ U) (X u : E) :
    fderiv ℝ (fderiv ℝ Φ) y X u =
      fderiv ℝ Φ y (MetricKoszul.raisedKoszulOp (b y) (fderiv ℝ b y) X u) -
        MetricKoszul.raisedKoszulOp (c (Φ y)) (fderiv ℝ c (Φ y)) (fderiv ℝ Φ y X)
          (fderiv ℝ Φ y u) := by
  have hΦy : Φ y ∈ V := hΦUV hy
  have hb1 : ContDiffOn ℝ 1 b U :=
    (contDiffOn_of_pullback (k := 1) hU (hc.of_le (by norm_num)) (hΦ.of_le (by norm_num))
      hΦUV hpull).of_le (by norm_num)
  have hΦ2 : ContDiffAt ℝ 2 Φ y := hΦ.contDiffAt (hU.mem_nhds hy)
  have hBco : IsCoercive (b y) := isCoercive_of_pullback hcco hΦUV hΦinv hpull y hy
  have hCco : IsCoercive (c (Φ y)) := hcco (Φ y) hΦy
  obtain ⟨e, he⟩ := hΦinv y hy
  have hPhi : HasFDerivAt Φ (e : E →L[ℝ] E) y := by
    rw [he]
    exact (hΦ2.differentiableAt (by norm_num)).hasFDerivAt
  have hev : ∀ v : E, e v = fderiv ℝ Φ y v := fun v => by
    rw [← he, ContinuousLinearEquiv.coe_coe]
  have h := Poincare4D.ManifoldArcRealization.LocalMetricIsometry.isom_second_eq b c Φ (fderiv ℝ Φ)
    (fderiv ℝ b y) (fderiv ℝ c (Φ y)) e (fderiv ℝ (fderiv ℝ Φ) y)
    ((hb1.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
    ((hc.contDiffAt (hV.mem_nhds hΦy)).differentiableAt (by norm_num)).hasFDerivAt hPhi
    ((hΦ2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    (Filter.eventually_of_mem (hU.mem_nhds hy) hpull) he.symm (hcsymm (Φ y) hΦy)
    (hΦ2.isSymmSndFDerivAt (by norm_num)).eq hBco hCco X u
  rw [MetricKoszul.raisedKoszulOp_eq hBco, MetricKoszul.raisedKoszulOp_eq hCco, ← hev X, ← hev u,
    ← hev]
  exact h


end Poincare4D.ManifoldArcRealization.LocalMetricTransition
