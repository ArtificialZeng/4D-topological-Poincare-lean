import ARCTransportStatements
import HTP2CenterCoordinates
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2.ARCTransport
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {X : Set (W U)} {A : ArcRequest X}

/-- A chart of the actual stratum, with ambient smoothness of the inverse and
smooth coordinates on ambient-smooth curves taking values in the stratum. -/
structure NativeStratumChart (A : ArcRequest X) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  chart : OpenPartialHomeomorph (St A) E
  inverse_smooth : ContMDiffOn 𝓘(ℝ,E) nativeModel ∞
    (fun z => (chart.symm z).val) chart.target
  curve_smooth : ∀ (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    (c : D → St A) (S : Set D),
    ContMDiffOn 𝓘(ℝ,D) nativeModel ∞ (fun t => (c t).val) S →
    MapsTo c S chart.source → ContDiffOn ℝ ∞ (chart ∘ c) S

theorem interior_stratum_eq : interiorStratum U = nativeModel.interior (W U) := by
  rw [← nativeModel.compl_boundary, CappedBoundary.boundary_eq_ends (E := Euclidean4) U]
  rfl

/-- At an interior request the local coordinates are those of the actual
boundaryless locus of W. -/
theorem native_interior_chart (hp : A.placement = .interior) (x : St A) :
    ∃ d : NativeStratumChart A (Euclidean4 × Disk 1), x ∈ d.chart.source := by
  have hs : arcStratum U A.placement = nativeModel.interior (W U) := by
    rw [hp]
    exact interior_stratum_eq
  have hx : nativeModel.IsInteriorPoint x.val := by
    change x.val ∈ nativeModel.interior (W U)
    rw [← hs]
    exact x.property
  have hOpen : IsOpen (arcStratum U A.placement) := by
    rw [hs]
    exact nativeModel.isOpen_interior (n := ∞) (by simp)
  obtain ⟨d,hd,hdInt,_,_⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_interior_coordinates hx
  let S : Opens (W U) := ⟨arcStratum U A.placement,hOpen⟩
  let hS : Nonempty S := ⟨x⟩
  let e := d.toOpenPartialHomeomorph.subtypeRestr hS
  have hsrc : e.source = (↑) ⁻¹' d.source :=
    OpenPartialHomeomorph.subtypeRestr_source _ _
  have hex : x ∈ e.source := by rw [hsrc]; exact hd
  have heval : ∀ z ∈ e.source, e z = d z.val := fun _ _ => rfl
  have heinv : ∀ z ∈ e.target, (e.symm z).val = d.symm z := by
    intro z hz
    apply d.injOn
    · have h := e.map_target hz
      rw [hsrc] at h
      exact h
    · exact d.map_target hz.1
    · exact (e.right_inv hz).trans (d.right_inv hz.1).symm
  refine ⟨⟨e,?_,?_⟩,hex⟩
  · exact (d.symm.contMDiffOn.mono (fun _ hz => hz.1)).congr heinv
  · intro D _ _ c S hc hcs
    apply contMDiffOn_iff_contDiffOn.mp
    exact (d.contMDiffOn.comp hc (fun t ht =>
      (show c t ∈ (↑) ⁻¹' d.source from hsrc ▸ hcs ht))).congr
        (fun t ht => heval _ (hcs ht))

private theorem face_chart {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ M] (j : M ≃ₜ St A) (x : St A)
    (hj : ContMDiff 𝓘(ℝ,Euclidean4) nativeModel ∞ (fun p : M => (j p).val))
    (hlift : ∀ (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
      (c : D → St A) (S : Set D),
      ContMDiffOn 𝓘(ℝ,D) nativeModel ∞ (fun t => (c t).val) S →
      ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,Euclidean4) ∞ (j.symm ∘ c) S) :
    ∃ d : NativeStratumChart A Euclidean4, x ∈ d.chart.source := by
  have hx : (𝓘(ℝ,Euclidean4)).IsInteriorPoint (j.symm x) := by
    change j.symm x ∈ (𝓘(ℝ,Euclidean4)).interior M
    rw [ModelWithCorners.interior_eq_univ]
    trivial
  obtain ⟨d,hd,_,_,_⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_interior_coordinates hx
  let e := j.symm.toOpenPartialHomeomorph.trans d.toOpenPartialHomeomorph
  have hex : x ∈ e.source := ⟨mem_univ _,hd⟩
  refine ⟨⟨e,?_,?_⟩,hex⟩
  · exact (hj.comp_contMDiffOn d.symm.contMDiffOn).mono (fun _ hz => hz.1)
  · intro D _ _ c S hc hsrc
    exact contMDiffOn_iff_contDiffOn.mp
      (d.contMDiffOn.comp (hlift D c S hc) (fun t ht => (hsrc ht).2))

/-- The bottom stratum uses the chart of the original P, with the actual
bottom inclusion and its first-coordinate inverse. -/
theorem native_bottom_chart (hp : A.placement = .half .bottom) (x : St A) :
    ∃ d : NativeStratumChart A Euclidean4, x ∈ d.chart.source := by
  let b := bottom (U : Set P)
  have hbe : IsEmbedding b := IsEmbedding.of_comp ha_bottom_smooth.continuous
    (haPi_smooth (U := U)).continuous (show IsEmbedding (id : P → P) from IsEmbedding.id)
  have hbS : range b = arcStratum U A.placement := by rw [hp]; rfl
  let j : P ≃ₜ St A := hbe.toHomeomorph.trans (Homeomorph.setCongr hbS)
  have hj : ∀ p, (j p).val = b p := fun _ => rfl
  have hji : ∀ z, j.symm z = haPi U z.val := by
    intro z
    have he : (j (j.symm z)).val = z.val := congrArg Subtype.val (j.apply_symm_apply z)
    rw [hj] at he
    exact congrArg (haPi U) he
  apply face_chart j x (by simpa only [hj] using (ha_bottom_smooth (U := U))) 
  intro D _ _ c S hc
  have he : j.symm ∘ c = haPi U ∘ fun t => (c t).val := funext (fun t => hji (c t))
  rw [he]
  exact (haPi_smooth (U := U)).comp_contMDiffOn hc

/-- The top stratum uses the chart of the actual open cap U, with smoothness
checked after the open-subtype inclusion into P. -/
theorem native_top_chart (hp : A.placement = .half .top) (x : St A) :
    ∃ d : NativeStratumChart A Euclidean4, x ∈ d.chart.source := by
  let b : U → W U := fun p => top (U : Set P) p
  have hbe : IsEmbedding b := IsEmbedding.of_comp ha_top_smooth.continuous
    (haPi_smooth (U := U)).continuous (show IsEmbedding ((↑) : U → P) from IsEmbedding.subtypeVal)
  have hbS : range b = arcStratum U A.placement := by rw [hp]; rfl
  let j : U ≃ₜ St A := hbe.toHomeomorph.trans (Homeomorph.setCongr hbS)
  have hj : ∀ p, (j p).val = b p := fun _ => rfl
  have hji : ∀ z, (j.symm z).val = haPi U z.val := by
    intro z
    have he : (j (j.symm z)).val = z.val := congrArg Subtype.val (j.apply_symm_apply z)
    rw [hj] at he
    exact congrArg (haPi U) he
  apply face_chart j x (by simpa only [hj] using (ha_top_smooth (U := U)))
  intro D _ _ c S hc t ht
  apply (ContMDiffWithinAt.subtypeVal_comp_iff U (j.symm ∘ c) S t).mp
  have he : Subtype.val ∘ (j.symm ∘ c) = haPi U ∘ fun t => (c t).val :=
    funext (fun t => hji (c t))
  rw [he]
  exact (haPi_smooth (U := U)).comp_contMDiffOn hc t ht
end Poincare4D.H1.Handle.H1I2.ARCTransport
