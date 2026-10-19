import InteriorLevelAtlas

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularMiddleLevel
open ProperCobordism NativeComparisonTransport DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Manifold

section ModelChange
variable {E F X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [ChartedSpace F X]

/-- Change only the standard vector model by a real continuous linear
equivalence; the point space and its topology are unchanged. -/
@[instance_reducible]
def linearReindexChartedSpace (L : F ≃L[ℝ] E) : ChartedSpace E X where
  atlas := (fun e : OpenPartialHomeomorph X F =>
    e.trans L.toHomeomorph.toOpenPartialHomeomorph) '' atlas F X
  chartAt x := (chartAt F x).trans L.toHomeomorph.toOpenPartialHomeomorph
  mem_chart_source x := by simp
  chart_mem_atlas x := ⟨chartAt F x,chart_mem_atlas F x,rfl⟩

theorem linearReindexIsManifold [IsManifold 𝓘(ℝ,F) ∞ X] (L : F ≃L[ℝ] E) :
    let _ := linearReindexChartedSpace (X := X) L
    IsManifold 𝓘(ℝ,E) ∞ X := by
  let _ := linearReindexChartedSpace (X := X) L
  apply isManifold_of_contDiffOn
  rintro e e' ⟨φ,hφ,rfl⟩ ⟨ψ,hψ,rfl⟩
  simp only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
    Function.comp_id,Function.id_comp,preimage_id,range_id,inter_univ]
  have hraw : ContDiffOn ℝ ∞ (ψ ∘ φ.symm) (φ.target ∩ φ.symm ⁻¹' ψ.source) := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hψ)).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas hφ)).mono inter_subset_left) (fun _ hx => hx.2)
  apply L.contDiff.comp_contDiffOn
  apply hraw.comp L.symm.contDiff.contDiffOn
  intro z hz
  simp only [mfld_simps] at hz
  exact hz

/-- The model change is compatible with the original smooth atlas, not
merely a second unrelated topological atlas on the same point set. -/
theorem linearReindex_id_smooth [IsManifold 𝓘(ℝ,F) ∞ X] (L : F ≃L[ℝ] E) :
    let _ := linearReindexChartedSpace (X := X) L
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ (id : X → X) := by
  let _ := linearReindexChartedSpace (X := X) L
  change ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ (id : X → X)
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuousAt_id,?_⟩
  simp only [extChartAt, modelWithCornersSelf_coe, Function.id_comp, range_id]
  change ContDiffWithinAt ℝ ∞
    (fun z => (chartAt F x) ((chartAt F x).symm (L.symm z))) univ (L (chartAt F x x))
  rw [contDiffWithinAt_univ]
  have he : (fun z => (chartAt F x) ((chartAt F x).symm (L.symm z)))
      =ᶠ[𝓝 (L (chartAt F x x))] L.symm := by
    filter_upwards [(chartAt E x).open_target.mem_nhds (mem_chart_target E x)] with z hz
    apply (chartAt F x).right_inv
    change z ∈ ((chartAt F x).trans L.toHomeomorph.toOpenPartialHomeomorph).target at hz
    simp only [mfld_simps] at hz
    exact hz
  exact L.symm.contDiff.contDiffAt.congr_of_eventuallyEq he

end ModelChange

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Actual Euclidean4 atlas, by the explicit continuous linear equivalence
with the already constructed compatible four-dimensional reference model. -/
@[instance_reducible]
def interiorLevelEuclideanChartedSpace (U : Opens P)
    (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (c : ℝ) (hr : ∀ w : InteriorLevel U g c,
      ¬IsCriticalPointAt nativeModel g w.val) : ChartedSpace Euclidean4 (InteriorLevel U g c) := by
  let _ := interiorLevelMorseChartedSpace U g hg c hr
  exact linearReindexChartedSpace (X := InteriorLevel U g c) (EuclideanSpace.equiv (Fin 4) ℝ).symm

theorem interiorLevelEuclideanIsManifold (U : Opens P)
    (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (c : ℝ) (hr : ∀ w : InteriorLevel U g c,
      ¬IsCriticalPointAt nativeModel g w.val) :
    let _ := interiorLevelEuclideanChartedSpace U g hg c hr
    IsManifold 𝓘(ℝ,Euclidean4) ∞ (InteriorLevel U g c) := by
  let _ := interiorLevelMorseChartedSpace U g hg c hr
  let _ := interiorLevelMorseIsManifold U g hg c hr
  exact linearReindexIsManifold (X := InteriorLevel U g c) (EuclideanSpace.equiv (Fin 4) ℝ).symm

/-- Smooth literal inclusion from the Euclidean4 middle-level atlas back
into the original native capped W. -/
theorem interiorLevelEuclidean_inclusion_smooth (U : Opens P)
    (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (c : ℝ) (hr : ∀ w : InteriorLevel U g c,
      ¬IsCriticalPointAt nativeModel g w.val) :
    let _ := interiorLevelEuclideanChartedSpace U g hg c hr
    ContMDiff 𝓘(ℝ,Euclidean4) nativeModel ∞
      (Subtype.val : InteriorLevel U g c → CappedCylinder (U : Set P)) := by
  let _ := interiorLevelMorseChartedSpace U g hg c hr
  let _ := interiorLevelMorseIsManifold U g hg c hr
  let _ := interiorLevelEuclideanChartedSpace U g hg c hr
  change ContMDiff 𝓘(ℝ,Euclidean4) nativeModel ∞
    (Subtype.val : InteriorLevel U g c → CappedCylinder (U : Set P))
  exact (interiorLevel_inclusion_smooth U g hg c hr).comp
    (linearReindex_id_smooth (X := InteriorLevel U g c) (EuclideanSpace.equiv (Fin 4) ℝ).symm)

end Poincare4D.ActualRegularMiddleLevel
