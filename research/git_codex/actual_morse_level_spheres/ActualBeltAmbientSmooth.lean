import ActualNativeBeltNeighborhood

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualMorseLevelSpheres
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment

/-- The literal formula extends smoothly to the surrounding vector product;
its square-root argument is strictly positive everywhere when r>0. -/
theorem contDiff_beltAmbientModel {n k : ℕ} (hk : k≤n) {r : ℝ} (hr : 0<r) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n-k)) =>
      recombine hk p.1 ((Real.sqrt (r^2+‖p.1‖^2)) • p.2)) := by
  have harg : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n-k)) =>
      r^2+‖p.1‖^2) :=
    contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_fst)
  have hs := harg.sqrt (fun p => (show 0<r^2+‖p.1‖^2 by positivity).ne')
  exact (recombine_pair_contDiff hk).comp (contDiff_fst.prodMk (hs.smul contDiff_snd))

/-- At every point of the actual tube, the ORIGINAL ambient map is C∞.
This does not infer level-valued smoothness from smoothness of its inclusion;
the separate actual level factorization criterion may consume this certificate. -/
theorem beltTube_ambient_smooth {n k : ℕ} {hk : k≤n} {c : ℝ}
    {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ (MorseModel n) H} {f : X→ℝ}
    (D : MorseChart n k hk c I f) (w : BeltTubeDomain D) :
    ContMDiffAt 𝓘(ℝ,EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n-k))) I ∞
      (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n-k)) =>
        D.χ (recombine hk p.1 ((Real.sqrt ((handleRadius D)^2+‖p.1‖^2)) • p.2)))
      (w.1.val,w.2.val) := by
  have hb : beltModelPoint hk (handleRadius D) w.1.val w.2∈
      Metric.ball (0:MorseModel n) D.smoothRadius := by
    rw [Metric.mem_ball,dist_zero_right]
    exact (supNorm_le_morseNorm _).trans_lt
      ((beltModelPoint_inside D _ w.1.property w.2).trans_le (by
        exact (half_le_self (lt_min D.radius_pos D.smoothRadius_pos).le).trans (min_le_right _ _)))
  exact (D.contMDiffOn.contMDiffAt (Metric.isOpen_ball.mem_nhds hb)).comp
    (w.1.val,w.2.val)
    (contDiff_beltAmbientModel hk (beltNormalRadius_pos D)).contMDiff.contMDiffAt

end Poincare4D.ActualMorseLevelSpheres
