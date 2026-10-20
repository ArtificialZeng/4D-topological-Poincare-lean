import NeatTubeAmbientChart
import EndpointCalibrationSplice
import WholeNeatTubeCompactControl

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.CollaredNeatTubeProducer
open ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube
  SameTubeEndpointSplice WholeNeatTubeCompactControl

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

/-- The actual endpoint readout of the SAME correction is retained along
with all whole-box properties. No germ is added to an arbitrary chosen N. -/
structure CollaredNeatTube {D : Set M} {p q : M} (T : RegularArcTube D p q)
    (f : M → ℝ) (a : ℝ) (S : Set M) where
  neat : NeatTube T f a S
  width : ℝ
  width_pos : 0 < width
  width_small : width < (1 : ℝ)/4
  readout : ∀ t (v : Fin 3 → ℝ), ‖v‖ ≤ width →
    (|t| < width → neat.correction (t,v) ∈ T.chart.source ∧
      f (T.chart (neat.correction (t,v))) = f (T.center t)) ∧
    (|t-1| < width → neat.correction (t,v) ∈ T.chart.source ∧
      f (T.chart (neat.correction (t,v))) = f (T.center t))

/-- EXACT original neat-tube inputs. Choose ONE real splice and use that SAME
correction to construct the whole neat tube and retain its genuine two collars. -/
theorem exists_collared_neat_tube
    {D : Set M} {p q : M} (T : RegularArcTube D p q) (hD : IsOpen D)
    {S : Set M} (hS : IsClosed S) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) ∞ f) (a : ℝ)
    (hraw : S ⊆ {x : M | a ≤ f x})
    (hcore : ∀ t ∈ Ioo (0 : ℝ) 1, T.center t ∉ S)
    (h0 : f (T.center 0) = a) (h1 : f (T.center 1) = a)
    (hd0 : deriv (fun t => f (T.center t)) 0 < 0)
    (hd1 : 0 < deriv (fun t => f (T.center t)) 1) :
    Nonempty (CollaredNeatTube T f a S) := by
  obtain ⟨G, hG, hnormal, haxis, hmiddle, η, hη, hηsmall, hread⟩ :=
    exists_same_tube_endpoint_splice T hf hd0.ne hd1.ne'
  obtain ⟨r, hr, hrradius, hbox, hemb, hout, hfeet, hpos⟩ :=
    exists_whole_neat_tube_control T hD hS hf a hraw hcore h0 h1 hd0 hd1
      G hG hnormal haxis η hη hread
  let N : NeatTube T f a S :=
    ⟨G, hG, hnormal, haxis, hmiddle, r, hr, hrradius,
      fun z => (hbox z).1, fun z => (hbox z).2, hemb, hout, hfeet, hpos⟩
  exact ⟨⟨N, η, hη, hηsmall, hread⟩⟩

/-- A genuine radius restriction changes neither the global correction nor
the actual collar width/readout. Uses the already proved whole-tube restriction. -/
def CollaredNeatTube.restrictRadius
    {D : Set M} {p q : M} {T : RegularArcTube D p q}
    {f : M → ℝ} {a : ℝ} {S : Set M} (C : CollaredNeatTube T f a S)
    (r : ℝ) (hr : 0 < r) (hrC : r ≤ C.neat.radius) : CollaredNeatTube T f a S where
  neat := NeatTubeAmbientChart.restrictRadius C.neat r hr hrC
  width := C.width
  width_pos := C.width_pos
  width_small := C.width_small
  readout := C.readout

/-- Preserve the SAME actual collar while obtaining ONE ambient smooth chart
around the WHOLE smaller closed cylinder. Its global formula uses the SAME G;
no map/derivative/inverse certificate or new endpoint germ is assumed. -/
theorem exists_charted_collared_neat_tube
    {D : Set M} {p q : M} {T : RegularArcTube D p q}
    {f : M → ℝ} {a : ℝ} {S : Set M} (C : CollaredNeatTube T f a S) :
    ∃ C' : CollaredNeatTube T f a S,
      C'.neat.correction = C.neat.correction ∧ C'.width = C.width ∧
      C'.neat.radius ≤ C.neat.radius ∧ C'.neat.radius < C'.width ∧
      range C'.neat.map ⊆ range C.neat.map ∧
      ∃ A : PartialDiffeomorph ArcModel 𝓘(ℝ, Euclidean4) ArcParameters M ∞,
        (∀ z : ClosedArcTubeDomain C'.neat.radius,
          ((z.1 : ℝ), (z.2 : Fin 3 → ℝ)) ∈ A.source) ∧
        (∀ z : ArcParameters, A z = T.chart (C'.neat.correction z)) := by
  obtain ⟨rA, hrA, hrAC, A, hsource, hformula⟩ :=
    NeatTubeAmbientChart.exists_neat_tube_whole_ambient_chart C.neat
  let r : ℝ := min rA (C.width/2)
  have hr : 0 < r := lt_min hrA (half_pos C.width_pos)
  have hrrA : r ≤ rA := min_le_left _ _
  have hrC : r ≤ C.neat.radius := hrrA.trans hrAC
  let C' := C.restrictRadius r hr hrC
  refine ⟨C', rfl, rfl, hrC, ?_, ?_, A, ?_, ?_⟩
  · exact (min_le_right _ _).trans_lt (half_lt_self C.width_pos)
  · exact NeatTubeAmbientChart.restrictRadius_range_subset C.neat r hr hrC
  · intro z
    exact hsource (NeatTubeAmbientChart.tubeDomainInclusion hrrA z)
  · exact hformula

end Poincare4D.CollaredNeatTubeProducer
