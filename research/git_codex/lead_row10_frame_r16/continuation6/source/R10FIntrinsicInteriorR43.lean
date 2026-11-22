import R10FHostInteriorR42
import R10FFiniteInteriorR42

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.R10F.R43

open DifferentialGeometry.Topology (invariance_of_domain_isOpen_image_of_finrank_eq)
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3
open R42

-- The argument is the local equal-dimension lemma of H3SelectedSphereTopology.
/-- In equal dimension, a continuous injection takes a source interior point
to a target interior point. The chart image used here is open in the vector
space, including when the target chart is a half-space chart. -/
theorem interior_of_equal_dim_injection
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H G X Y : Type*} [TopologicalSpace H] [TopologicalSpace G]
    [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace H X] [ChartedSpace G Y]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {f : X → Y} (hf : Continuous f) (hi : Injective f)
    {x : X} (hx : I.IsInteriorPoint x) : J.IsInteriorPoint (f x) := by
  let e := extChartAt I x
  let d := extChartAt J (f x)
  let V := interior e.target ∩ (f ∘ e.symm) ⁻¹' d.source
  have hs (z : E) (hz : z ∈ V) : z ∈ e.target := interior_subset hz.1
  have hInv : ContinuousOn (f ∘ e.symm) e.target :=
    hf.comp_continuousOn (continuousOn_extChartAt_symm x)
  have hd : IsOpen d.source := by
    change IsOpen (extChartAt J (f x)).source
    rw [extChartAt_source]
    exact (chartAt G (f x)).open_source
  have hV : IsOpen V :=
    (hInv.mono interior_subset).isOpen_inter_preimage isOpen_interior hd
  have hxV : e x ∈ V := by
    refine ⟨ModelWithCorners.isInteriorPoint_iff.mp hx, ?_⟩
    change f (e.symm (e x)) ∈ d.source
    rw [e.left_inv (mem_extChartAt_source x)]
    exact mem_extChartAt_source (f x)
  let g : E → F := d ∘ f ∘ e.symm
  have hgc : ContinuousOn g V := by
    refine (continuousOn_extChartAt (I := J) (f x)).comp (hInv.mono hs) ?_
    exact fun z hz => hz.2
  have hgi : InjOn g V := by
    intro z hz w hw he
    exact e.symm.injOn (hs z hz) (hs w hw) (hi (d.injOn hz.2 hw.2 he))
  have hopen := invariance_of_domain_isOpen_image_of_finrank_eq hdim hV hgc hgi
  apply ModelWithCorners.isInteriorPoint_iff.mpr
  have htarget : g '' V ⊆ d.target := by
    intro y hy
    obtain ⟨z,hz,he⟩ := hy
    rw [← he]
    exact d.mapsTo hz.2
  apply interior_maximal htarget hopen
  refine ⟨e x,hxV,?_⟩
  change d (f (e.symm (e x))) = d (f x)
  rw [e.left_inv (mem_extChartAt_source x)]

attribute [local instance] TopologicalSpace.Opens.instChartedSpace

theorem placedStage_interior_maps_interior {S T : LevelTree} {m n : ℕ}
    (A : SmoothStage S m) (B : SmoothStage T n)
    (f : C(Stage S m,Stage T n)) (hf : Injective f) {x : Stage S m}
    (hx : x ∉ physicalBoundary S m) : f x ∉ physicalBoundary T n := by
  letI := A.charts
  letI := B.charts
  rw [← A.boundary_eq] at hx
  rw [← B.boundary_eq]
  have h := ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint x).mpr hx
  exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint (f x)).mp
    (interior_of_equal_dim_injection (𝓡∂ 4) (𝓡∂ 4) rfl f.continuous hf h)

theorem raw_ambient_germ_is_interior {T : LevelTree} {m : ℕ}
    (G : SmoothStage T m) {x : Stage T m}
    (hx : ambientHandle x.val ∈
      interior (range (ambientHandle ∘ (Subtype.val : Stage T m → FullHandle T)))) :
    x ∉ physicalBoundary T m := by
  letI := G.charts
  let e : Stage T m ≃ₜ range (ambientHandle ∘ (Subtype.val : Stage T m → FullHandle T)) :=
    ((ambientHandle_embedding T).comp IsEmbedding.subtypeVal).toHomeomorph
  let U : Opens (ℂ × ℂ) :=
    ⟨interior (range (ambientHandle ∘ (Subtype.val : Stage T m → FullHandle T))),isOpen_interior⟩
  let j : U → Stage T m := e.symm ∘ Set.inclusion interior_subset
  have hj : Continuous j := e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hji : Injective j := e.symm.injective.comp (inclusion_injective interior_subset)
  let z : U := ⟨ambientHandle x.val,hx⟩
  have hdim : Module.finrank ℝ (ℂ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    simp [Module.finrank_prod,Complex.finrank_real_complex]
  have h := interior_of_equal_dim_injection 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) hdim hj hji
    (x := z) BoundarylessManifold.isInteriorPoint
  have hzx : j z = x := e.symm_apply_apply x
  rw [hzx] at h
  rw [← G.boundary_eq]
  exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint x).mp h

end Poincare4D.R10F.R43
