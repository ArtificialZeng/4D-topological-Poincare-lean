import EndpointCalibrationSplice
import WholeNeatTubeCompactControl

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualOriginalNeatTube
open ManifoldArcRealization RegularEmbeddedArcTube SameTubeEndpointSplice
  WholeNeatTubeCompactControl

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

/-- Actual whole closed tube from the SAME original chart and normal labels.
The correction is genuine produced smooth data, not a desired input. -/
structure NeatTube {D : Set M} {p q : M} (T : RegularArcTube D p q)
    (f : M → ℝ) (a : ℝ) (S : Set M) where
  correction : ArcParameters → ArcParameters
  smooth : ContDiff ℝ ∞ correction
  normal_labels : ∀ z, (correction z).2 = z.2
  axis : ∀ t, correction (t,0) = (t,0)
  middle : ∀ t ∈ Icc ((1:ℝ)/3) ((2:ℝ)/3), ∀ v : Fin 3 → ℝ,
    correction (t,v) = (t,v)
  radius : ℝ
  radius_pos : 0 < radius
  radius_le : radius ≤ T.radius
  source : ∀ z : ClosedArcTubeDomain radius,
    correction ((z.1 : ℝ), (z.2 : Fin 3 → ℝ)) ∈ T.chart.source
  image_mem : ∀ z : ClosedArcTubeDomain radius,
    controlledTubeMap T correction radius z ∈ D
  embedding : IsClosedEmbedding (controlledTubeMap T correction radius)
  interior_outside : ∀ z : ClosedArcTubeDomain radius,
    0 < (z.1 : ℝ) → (z.1 : ℝ) < 1 → controlledTubeMap T correction radius z ∉ S
  feet_level : ∀ v : Metric.closedBall (0 : Fin 3 → ℝ) radius,
    f (controlledTubeMap T correction radius (⟨0, by constructor <;> norm_num⟩, v)) = a ∧
    f (controlledTubeMap T correction radius (⟨1, by constructor <;> norm_num⟩, v)) = a
  time_derivative_pos : ∀ z : ClosedArcTubeDomain radius,
    0 < fderiv ℝ (fun u : ArcParameters => (correction u).1)
      ((z.1 : ℝ), (z.2 : Fin 3 → ℝ)) (1,0)

def NeatTube.map {D : Set M} {p q : M} {T : RegularArcTube D p q}
    {f : M → ℝ} {a : ℝ} {S : Set M} (N : NeatTube T f a S) :
    ClosedArcTubeDomain N.radius → M := controlledTubeMap T N.correction N.radius

/-- The original axis is retained exactly, including both original feet. -/
@[simp] theorem NeatTube.map_axis {D : Set M} {p q : M} {T : RegularArcTube D p q}
    {f : M → ℝ} {a : ℝ} {S : Set M} (N : NeatTube T f a S) (t : Icc (0 : ℝ) 1) :
    N.map (t, ⟨0, Metric.mem_closedBall_self N.radius_pos.le⟩) = T.center t := by
  change T.chart (N.correction ((t : ℝ),0)) = T.center t
  rw [N.axis, T.axis]

/-- No G/calibration/radius/certificate input: construct the actual global
endpoint splice once and consume actual whole-box compact control once. -/
theorem exists_neat_tube
    {D : Set M} {p q : M} (T : RegularArcTube D p q) (hD : IsOpen D)
    {S : Set M} (hS : IsClosed S) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) ∞ f) (a : ℝ)
    (hraw : S ⊆ {x : M | a ≤ f x})
    (hcore : ∀ t ∈ Ioo (0 : ℝ) 1, T.center t ∉ S)
    (h0 : f (T.center 0) = a) (h1 : f (T.center 1) = a)
    (hd0 : deriv (fun t => f (T.center t)) 0 < 0)
    (hd1 : 0 < deriv (fun t => f (T.center t)) 1) :
    Nonempty (NeatTube T f a S) := by
  obtain ⟨G, hG, hnormal, haxis, hmiddle, η, hη, _hηsmall, hread⟩ :=
    exists_same_tube_endpoint_splice T hf hd0.ne hd1.ne'
  obtain ⟨r, hr, hrradius, hbox, hemb, hout, hfeet, hpos⟩ :=
    exists_whole_neat_tube_control T hD hS hf a hraw hcore h0 h1 hd0 hd1
      G hG hnormal haxis η hη hread
  exact ⟨⟨G, hG, hnormal, haxis, hmiddle, r, hr, hrradius,
    fun z => (hbox z).1, fun z => (hbox z).2, hemb, hout, hfeet, hpos⟩⟩

end Poincare4D.ActualOriginalNeatTube
