import ActualNativeLevelSpheres
import ActualAttachingProductNeighborhood

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualMorseLevelSpheres
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ProperJointHandles ProperCobordism

/-- The literal negative-side formula is C∞ on its surrounding vector product. -/
theorem contDiff_attachingAmbientModel {n k : ℕ} (hk : k≤n) {t : ℝ} (ht : 0<t) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (n-k)) × EuclideanSpace ℝ (Fin k) =>
      recombine hk ((Real.sqrt (t^2+‖p.1‖^2)) • p.2) p.1) := by
  have harg : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (n-k)) × EuclideanSpace ℝ (Fin k) =>
      t^2+‖p.1‖^2) :=
    contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_fst)
  have hs := harg.sqrt (fun p => (show 0<t^2+‖p.1‖^2 by positivity).ne')
  exact (recombine_pair_contDiff hk).comp ((hs.smul contDiff_snd).prodMk contDiff_fst)

/-- Genuine original ambient C∞ local extension; level smoothness is separate. -/
theorem attachingTube_ambient_smooth {n k : ℕ} {hk : k≤n} {c : ℝ}
    {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ (MorseModel n) H} {f : X→ℝ}
    (D : MorseChart n k hk c I f) (w : AttachingTubeDomain D) :
    ContMDiffAt 𝓘(ℝ,EuclideanSpace ℝ (Fin (n-k)) × EuclideanSpace ℝ (Fin k)) I ∞
      (fun p : EuclideanSpace ℝ (Fin (n-k)) × EuclideanSpace ℝ (Fin k) =>
        D.χ (recombine hk ((Real.sqrt ((attachingNormalScale D)^2+‖p.1‖^2)) • p.2) p.1))
      (w.1.val,w.2.val) := by
  have hb : attachingModelPoint hk (attachingNormalScale D) w.1.val w.2∈
      Metric.ball (0:MorseModel n) D.smoothRadius := by
    rw [Metric.mem_ball,dist_zero_right]
    exact (supNorm_le_morseNorm _).trans_lt
      ((attachingModelPoint_inside D _ w.1.property w.2).trans_le (by
        exact (half_le_self (lt_min D.radius_pos D.smoothRadius_pos).le).trans (min_le_right _ _)))
  exact (D.contMDiffOn.contMDiffAt (Metric.isOpen_ball.mem_nhds hb)).comp
    (w.1.val,w.2.val)
    (contDiff_attachingAmbientModel hk (attachingNormalScale_pos D)).contMDiff.contMDiffAt

section Native
variable {P : Type*} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
  {a b : ℝ} {N : Set (CappedCylinder (U:Set P))}
variable (F : JointFamily U g f₀ f₁ a b N)
variable (p : {x : CappedCylinder (U:Set P) | g x∈Icc a b ∧
  IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x})

/-- Every point of the produced attaching tube is in the original native interior. -/
theorem jointAttachingTube_native_interior (w : AttachingTubeDomain (F.interior.D p)) :
    ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).IsInteriorPoint (attachingTubeMap (F.interior.D p) w).val :=
  F.interior.interior p _ ((F.interior.D p).χ.map_source (attachingModelPoint_mem_source _ w))

/-- Exact old attaching energy preserves the original slab for every tube point. -/
theorem jointAttachingTube_original_band (w : AttachingTubeDomain (F.interior.D p)) :
    a<g (attachingTubeMap (F.interior.D p) w).val ∧
      g (attachingTubeMap (F.interior.D p) w).val<b := by
  have hold := jointAttachingSphere_original_band F p w.2
  have hnew := (attachingTubeMap (F.interior.D p) w).property
  have hzero := (attachingSphereAt (F.interior.D p) w.2).property
  rw [hnew]
  simpa only [jointAttachingSphereAt,hzero] using hold

/-- At a genuine original index-three point the normal coordinate rank is two. -/
theorem joint_indexThree_normal_rank (hindex : F.interior.k p=3) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin (5-F.interior.k p)))=2 := by
  simp [hindex]

end Native
end Poincare4D.ActualMorseLevelSpheres
