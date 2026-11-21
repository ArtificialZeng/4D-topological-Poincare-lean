import I3CExchangeClose

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

theorem disk_frontier_preimage_compact {X : Set (W U)} {N : NeatFrontier U X}
    {f : Disk 2 → W U} (hf : ContinuousOn f cutDisk) : IsCompact (diskFrontierPreimage N f) := by
  let g (z : ↥cutDisk) := N.ρ (f z.val)
  let : CompactSpace (↥cutDisk) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hg : Continuous g :=
    continuousOn_iff_continuous_domRestrict.mp (N.smooth.continuous.comp_continuousOn hf)
  have hPre : IsCompact (g ⁻¹' {N.c}) := (isClosed_singleton.preimage (f := g) hg).isCompact
  have hImage : (Subtype.val : ↥cutDisk → Disk 2) '' (g ⁻¹' {N.c}) =
      diskFrontierPreimage N f := by
    ext z
    exact ⟨fun ⟨w,hw,he⟩ => he ▸ ⟨w.property,hw⟩,fun hz => ⟨⟨z,hz.1⟩,hz.2,rfl⟩⟩
  rw [← hImage]
  exact hPre.image continuous_subtype_val

theorem contour_components_finite_of_locallyConnected {X : Set (W U)} {N : NeatFrontier U X}
    {f : Disk 2 → W U} (hf : ContinuousOn f cutDisk)
    [LocallyConnectedSpace (diskFrontierPreimage N f)] : Finite (contourComponents N f) := by
  let Z := diskFrontierPreimage N f
  let : CompactSpace Z := isCompact_iff_compactSpace.mp (disk_frontier_preimage_compact hf)
  obtain ⟨s,hs⟩ := H1I2.finite_components_meeting_compact (isCompact_univ : IsCompact (univ : Set Z))
  apply Set.finite_coe_iff.mpr
  refine (s.finite_toSet.image (fun y : Z => connectedComponentIn Z y.val)).subset ?_
  rintro C ⟨z,hz,rfl⟩
  obtain ⟨y,hy,hz'⟩ := hs ⟨z,hz⟩ (mem_univ _)
  refine ⟨y,hy,?_⟩
  change connectedComponentIn Z y.val = connectedComponentIn Z z
  rw [connectedComponentIn_eq_image y.property,connectedComponentIn_eq_image hz,hz']

/-- The compactness and finite-family steps are discharged. Only the local
curve chart at the boundary and interior zeros is required. -/
def AnchoredContourLocalChartsLeaf (R : OriginalRealization U) : Prop :=
  ∀ (m b : ℕ) (X : Set (W U)) (N : NeatFrontier U X) (A : Presentation X)
    (D : AnchoredEmbeddedBatch R m b N A) (i : Fin A.count),
      Nonempty (LocallyConnectedSpace (diskFrontierPreimage N (D.disk i).read))

theorem anchored_contour_finiteness_of_local_charts (R : OriginalRealization U)
    (hLocal : AnchoredContourLocalChartsLeaf R) : AnchoredContourFinitenessLeaf R := by
  intro m b X N A D
  have hEach (i : Fin A.count) : Finite (contourComponents N (D.disk i).read) := by
    let _ := Classical.choice (hLocal m b X N A D i)
    exact contour_components_finite_of_locallyConnected (D.disk i).smooth.continuousOn
  change Finite (Σ i : Fin A.count, contourComponents N (D.disk i).read)
  infer_instance

end Poincare4D.H1.Handle.I3C
