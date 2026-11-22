import ARCSeedTarget
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric Filter
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2.ARCTransport
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {X : Set (W U)} {A : ArcRequest X}

/-- Native coordinates together with a smooth ambient representative of the
forward map at every point of its stratum chart. -/
structure MoveStratumChart (A : ArcRequest X) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  data : NativeStratumChart A E
  forward : W U → E
  forward_eq : ∀ z ∈ data.chart.source, forward z.val = data.chart z
  forward_smooth : ∀ z ∈ data.chart.source,
    ContMDiffAt nativeModel 𝓘(ℝ,E) ∞ forward z.val

namespace MoveStratumChart

/-- Construct the existing NativeStratumChart interface from the ambient
coordinate. Retain that coordinate for pointwise derivative arguments. -/
def ofAmbient {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph (St A) E)
    (hi : ContMDiffOn 𝓘(ℝ,E) nativeModel ∞ (fun z => (e.symm z).val) e.target)
    (f : W U → E) (he : ∀ z ∈ e.source, f z.val = e z)
    (hf : ∀ z ∈ e.source, ContMDiffAt nativeModel 𝓘(ℝ,E) ∞ f z.val) :
    MoveStratumChart A E where
  data := {
    chart := e
    inverse_smooth := hi
    curve_smooth := by
      intro D _ _ c S hc hs
      apply contMDiffOn_iff_contDiffOn.mp
      have hc' : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ (f ∘ fun t => (c t).val) S := by
        intro t ht
        exact (hf (c t) (hs ht)).comp_contMDiffWithinAt t (hc t ht)
      exact hc'.congr (fun t ht => (he (c t) (hs ht)).symm) }
  forward := f
  forward_eq := he
  forward_smooth := hf

theorem recoord {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (d : MoveStratumChart A E) (L : E ≃L[ℝ] F)
    (x : St A) (hx : x ∈ d.data.chart.source) :
    ∃ d' : MoveStratumChart A F, x ∈ d'.data.chart.source := by
  let e := d.data.chart.trans L.toHomeomorph.toOpenPartialHomeomorph
  let f : W U → F := L ∘ d.forward
  have hi : ContMDiffOn 𝓘(ℝ,F) nativeModel ∞ (fun z => (e.symm z).val) e.target :=
    d.data.inverse_smooth.comp L.symm.contDiff.contMDiff.contMDiffOn (fun _ hz => hz.2)
  have he (z : St A) (hz : z ∈ e.source) : f z.val = e z := by
    change L (d.forward z.val) = L (d.data.chart z)
    rw [d.forward_eq z hz.1]
  have hf (z : St A) (hz : z ∈ e.source) : ContMDiffAt nativeModel 𝓘(ℝ,F) ∞ f z.val :=
    L.contDiff.contMDiff.contMDiffAt.comp z.val (d.forward_smooth z hz.1)
  exact ⟨ofAmbient e hi f he hf,⟨hx,mem_univ _⟩⟩

end MoveStratumChart

/-- Interior chart with its actual ambient extension. -/
theorem interior_move_chart (hp : A.placement = .interior) (x : St A) :
    ∃ d : MoveStratumChart A (Euclidean4 × Disk 1), x ∈ d.data.chart.source := by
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
  obtain ⟨d,hd,_,_,_⟩ := DifferentialGeometry.Topology.Manifold.exists_interior_coordinates hx
  let S : Opens (W U) := ⟨arcStratum U A.placement,hOpen⟩
  let hS : Nonempty S := ⟨x⟩
  let e := d.toOpenPartialHomeomorph.subtypeRestr hS
  have hsrc : e.source = (↑) ⁻¹' d.source := OpenPartialHomeomorph.subtypeRestr_source _ _
  have hex : x ∈ e.source := by rw [hsrc]; exact hd
  have heinv : ∀ z ∈ e.target, (e.symm z).val = d.symm z := by
    intro z hz
    apply d.injOn
    · have h := e.map_target hz
      rw [hsrc] at h
      exact h
    · exact d.map_target hz.1
    · exact (e.right_inv hz).trans (d.right_inv hz.1).symm
  have hi : ContMDiffOn 𝓘(ℝ,Euclidean4 × Disk 1) nativeModel ∞
      (fun z => (e.symm z).val) e.target :=
    (d.symm.contMDiffOn.mono (fun _ hz => hz.1)).congr heinv
  refine ⟨MoveStratumChart.ofAmbient e hi d (fun _ _ => rfl) ?_,hex⟩
  intro z hz
  have hd' : z.val ∈ d.source := by rw [hsrc] at hz; exact hz
  exact d.contMDiffOn.contMDiffAt (d.open_source.mem_nhds hd')

private theorem face_move_chart {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ M] (j : M ≃ₜ St A) (x : St A)
    (hj : ContMDiff 𝓘(ℝ,Euclidean4) nativeModel ∞ (fun p : M => (j p).val))
    (π : W U → M) (hπ : ∀ z : St A, π z.val = j.symm z)
    (hπs : ∀ z : St A, ContMDiffAt nativeModel 𝓘(ℝ,Euclidean4) ∞ π z.val) :
    ∃ d : MoveStratumChart A Euclidean4, x ∈ d.data.chart.source := by
  have hx : (𝓘(ℝ,Euclidean4)).IsInteriorPoint (j.symm x) := by
    change j.symm x ∈ (𝓘(ℝ,Euclidean4)).interior M
    rw [ModelWithCorners.interior_eq_univ]
    trivial
  obtain ⟨d,hd,_,_,_⟩ := DifferentialGeometry.Topology.Manifold.exists_interior_coordinates hx
  let e := j.symm.toOpenPartialHomeomorph.trans d.toOpenPartialHomeomorph
  have hi : ContMDiffOn 𝓘(ℝ,Euclidean4) nativeModel ∞
      (fun z => (e.symm z).val) e.target :=
    (hj.comp_contMDiffOn d.symm.contMDiffOn).mono (fun _ hz => hz.1)
  refine ⟨MoveStratumChart.ofAmbient e hi (d ∘ π) ?_ ?_,⟨mem_univ _,hd⟩⟩
  · intro z hz
    change d (π z.val) = d (j.symm z)
    rw [hπ]
  · intro z hz
    have hs : j.symm z ∈ d.source := hz.2
    apply ContMDiffAt.comp z.val _ (hπs z)
    rw [hπ]
    exact d.contMDiffOn.contMDiffAt (d.open_source.mem_nhds hs)

/-- Bottom coordinates extend by the native first projection. -/
theorem bottom_move_chart (hp : A.placement = .half .bottom) (x : St A) :
    ∃ d : MoveStratumChart A Euclidean4, x ∈ d.data.chart.source := by
  let b := bottom (U : Set P)
  have hbe : IsEmbedding b := IsEmbedding.of_comp ha_bottom_smooth.continuous
    (haPi_smooth (U := U)).continuous (show IsEmbedding (id : P → P) from IsEmbedding.id)
  have hbS : range b = arcStratum U A.placement := by rw [hp]; rfl
  let j : P ≃ₜ St A := hbe.toHomeomorph.trans (Homeomorph.setCongr hbS)
  have hj : ∀ p, (j p).val = b p := fun _ => rfl
  have hji (z : St A) : j.symm z = haPi U z.val := by
    have he : (j (j.symm z)).val = z.val := congrArg Subtype.val (j.apply_symm_apply z)
    rw [hj] at he
    exact congrArg (haPi U) he
  exact face_move_chart j x (by simpa only [hj] using (ha_bottom_smooth (U := U)))
    (haPi U) (fun z => (hji z).symm) (fun _ => haPi_smooth.contMDiffAt)

/-- Top coordinates extend by the first projection followed by the inverse
open-subtype chart of the actual cap. -/
theorem top_move_chart (hp : A.placement = .half .top) (x : St A) :
    ∃ d : MoveStratumChart A Euclidean4, x ∈ d.data.chart.source := by
  let b : U → W U := fun p => top (U : Set P) p
  have hbe : IsEmbedding b := IsEmbedding.of_comp ha_top_smooth.continuous
    (haPi_smooth (U := U)).continuous (show IsEmbedding ((↑) : U → P) from IsEmbedding.subtypeVal)
  have hbS : range b = arcStratum U A.placement := by rw [hp]; rfl
  let j : U ≃ₜ St A := hbe.toHomeomorph.trans (Homeomorph.setCongr hbS)
  have hj : ∀ p, (j p).val = b p := fun _ => rfl
  have hji (z : St A) : (j.symm z).val = haPi U z.val := by
    have he : (j (j.symm z)).val = z.val := congrArg Subtype.val (j.apply_symm_apply z)
    rw [hj] at he
    exact congrArg (haPi U) he
  let i := openSubtypePartialDiffeomorph (𝓘(ℝ,Euclidean4)) U ⟨j.symm x⟩
  have hsrc (z : St A) : j.symm z ∈ i.source := by
    rw [openSubtypePartialDiffeomorph_source]
    trivial
  have himage (z : St A) : i (j.symm z) = haPi U z.val := hji z
  refine face_move_chart j x (by simpa only [hj] using (ha_top_smooth (U := U)))
    (i.symm ∘ haPi U) ?_ ?_
  · intro z
    change i.symm (haPi U z.val) = j.symm z
    rw [← himage z]
    exact i.left_inv (hsrc z)
  · intro z
    have p : haPi U z.val ∈ i.target := himage z ▸ i.map_source (hsrc z)
    exact (i.symm.contMDiffOn.contMDiffAt (i.open_target.mem_nhds p)).comp z.val
      (haPi_smooth (U := U)).contMDiffAt
end Poincare4D.H1.Handle.H1I2.ARCTransport
