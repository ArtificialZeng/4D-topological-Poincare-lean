import ActualOriginalNeatTube
import WholeSplicedTubePartialDiffeomorph

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.NeatTubeAmbientChart
open ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube
  WholeNeatTubeCompactControl WholeSplicedTubePartialDiffeomorph

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

/-- Literal inclusion of smaller normal labels; the time and the vector are
unchanged. No new center, normal frame or parametrization is selected. -/
def tubeDomainInclusion {r R : ℝ} (hrR : r ≤ R)
    (z : ClosedArcTubeDomain r) : ClosedArcTubeDomain R :=
  (z.1, ⟨(z.2 : Fin 3 → ℝ), by
    have hz : ‖(z.2 : Fin 3 → ℝ)‖ ≤ r := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using z.2.property
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz.trans hrR⟩)

theorem isClosedEmbedding_tubeDomainInclusion {r R : ℝ} (hrR : r ≤ R) :
    IsClosedEmbedding (tubeDomainInclusion hrR) := by
  have hc : Continuous (tubeDomainInclusion hrR) := by
    apply Continuous.prodMk continuous_fst
    exact (continuous_subtype_val.comp continuous_snd).subtype_mk _
  apply hc.isClosedEmbedding
  intro z w h
  apply Prod.ext
  · exact congrArg (fun q : ClosedArcTubeDomain R => q.1) h
  · apply Subtype.ext
    exact congrArg (fun q : ClosedArcTubeDomain R => (q.2 : Fin 3 → ℝ)) h

/-- Restricting the actual positive radius preserves the SAME global
correction and all whole-box and whole-foot assertions. -/
def restrictRadius {D : Set M} {p q : M} {T : RegularArcTube D p q}
    {f : M → ℝ} {a : ℝ} {S : Set M} (N : NeatTube T f a S)
    (r : ℝ) (hr : 0 < r) (hrN : r ≤ N.radius) : NeatTube T f a S where
  correction := N.correction
  smooth := N.smooth
  normal_labels := N.normal_labels
  axis := N.axis
  middle := N.middle
  radius := r
  radius_pos := hr
  radius_le := hrN.trans N.radius_le
  source := fun z => N.source (tubeDomainInclusion hrN z)
  image_mem := fun z => N.image_mem (tubeDomainInclusion hrN z)
  embedding := N.embedding.comp (isClosedEmbedding_tubeDomainInclusion hrN)
  interior_outside := fun z ht0 ht1 =>
    N.interior_outside (tubeDomainInclusion hrN z) ht0 ht1
  feet_level := fun v => N.feet_level
    (tubeDomainInclusion hrN (⟨0, by constructor <;> norm_num⟩,v)).2
  time_derivative_pos := fun z => N.time_derivative_pos (tubeDomainInclusion hrN z)

omit [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M] in
theorem restrictRadius_map {D : Set M} {p q : M} {T : RegularArcTube D p q}
    {f : M → ℝ} {a : ℝ} {S : Set M} (N : NeatTube T f a S)
    (r : ℝ) (hr : 0 < r) (hrN : r ≤ N.radius) (z : ClosedArcTubeDomain r) :
    (restrictRadius N r hr hrN).map z = N.map (tubeDomainInclusion hrN z) := rfl

omit [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M] in
theorem restrictRadius_range_subset {D : Set M} {p q : M}
    {T : RegularArcTube D p q} {f : M → ℝ} {a : ℝ} {S : Set M}
    (N : NeatTube T f a S) (r : ℝ) (hr : 0 < r) (hrN : r ≤ N.radius) :
    range (restrictRadius N r hr hrN).map ⊆ range N.map := by
  rintro _ ⟨z,rfl⟩
  exact ⟨tubeDomainInclusion hrN z,rfl⟩

omit [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M] in
/-- The SAME actual correction admits ONE ambient smooth chart on a
neighborhood of the WHOLE, possibly thinner, closed normal cylinder. The
chart's joint inverse and safe source are constructed, not supplied. -/
theorem exists_neat_tube_whole_ambient_chart
    {D : Set M} {p q : M} {T : RegularArcTube D p q}
    {f : M → ℝ} {a : ℝ} {S : Set M} (N : NeatTube T f a S) :
    ∃ r : ℝ, 0 < r ∧ r ≤ N.radius ∧
      ∃ A : PartialDiffeomorph ArcModel 𝓘(ℝ,Euclidean4) ArcParameters M ∞,
        (∀ z : ClosedArcTubeDomain r,
          ((z.1 : ℝ),(z.2 : Fin 3 → ℝ)) ∈ A.source) ∧
        (∀ z, A z = T.chart (N.correction z)) := by
  let O : Set ArcParameters := N.correction ⁻¹' T.chart.source
  have hO : IsOpen O := T.chart.open_source.preimage N.smooth.continuous
  have haxisO : ∀ t ∈ Icc (0:ℝ) 1, (t,(0:Fin 3 → ℝ)) ∈ O := by
    intro t ht
    change N.correction (t,0) ∈ T.chart.source
    rw [N.axis]
    exact T.source (⟨t,ht⟩,⟨0,Metric.mem_closedBall_self T.radius_pos.le⟩)
  obtain ⟨rC,hrC,C,hCO,hCbox,hCeq⟩ :=
    exists_whole_spliced_tube_partial_diffeomorph N.correction N.smooth
      N.normal_labels N.axis O hO haxisO
  let r : ℝ := min N.radius rC
  have hr : 0 < r := lt_min N.radius_pos hrC
  let A := C.trans T.chart
  refine ⟨r,hr,min_le_left _ _,A,?_,?_⟩
  · intro z
    have hv : ‖(z.2 : Fin 3 → ℝ)‖ ≤ rC := by
      have hz : ‖(z.2 : Fin 3 → ℝ)‖ ≤ r := by
        simpa only [Metric.mem_closedBall,dist_zero_right] using z.2.property
      exact hz.trans (min_le_right _ _)
    have hzC := hCbox _ z.1.property _ hv
    refine ⟨hzC,?_⟩
    change C ((z.1:ℝ),(z.2:Fin 3 → ℝ)) ∈ T.chart.source
    rw [hCeq]
    exact hCO hzC
  · intro z
    change T.chart (C z) = T.chart (N.correction z)
    rw [hCeq]

omit [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M] in
/-- The whole ambient chart is attached to an actual smaller NeatTube, so
all full-box, retained-foot and separation consumers can use the SAME map. -/
theorem exists_charted_neat_tube
    {D : Set M} {p q : M} {T : RegularArcTube D p q}
    {f : M → ℝ} {a : ℝ} {S : Set M} (N : NeatTube T f a S) :
    ∃ N' : NeatTube T f a S,
      N'.correction = N.correction ∧ N'.radius ≤ N.radius ∧
      range N'.map ⊆ range N.map ∧
      ∃ A : PartialDiffeomorph ArcModel 𝓘(ℝ,Euclidean4) ArcParameters M ∞,
        (∀ z : ClosedArcTubeDomain N'.radius,
          ((z.1:ℝ),(z.2:Fin 3 → ℝ)) ∈ A.source) ∧
        (∀ z : ClosedArcTubeDomain N'.radius,
          N'.map z = A ((z.1:ℝ),(z.2:Fin 3 → ℝ))) := by
  obtain ⟨r,hr,hrN,A,hsource,hmap⟩ := exists_neat_tube_whole_ambient_chart N
  let N' := restrictRadius N r hr hrN
  refine ⟨N',rfl,hrN,restrictRadius_range_subset N r hr hrN,A,hsource,?_⟩
  intro z
  exact (hmap ((z.1:ℝ),(z.2:Fin 3 → ℝ))).symm

end Poincare4D.NeatTubeAmbientChart
