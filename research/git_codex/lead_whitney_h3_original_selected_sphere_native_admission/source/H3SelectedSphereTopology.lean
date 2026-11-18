import H3OriginalProtectedMixed
import DifferentialGeometry.Topology.InvarianceOfDomainManifold

noncomputable section
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.ManifoldRelativeImmersion (JFour)
open Poincare4D.ActualFixedSheetTransverseStep (SphereModel)
open Poincare4D.Section10Skeleton (Sphere2)
open DifferentialGeometry.Topology (Disk invariance_of_domain_isOpen_image_of_finrank_eq)

namespace Poincare4D.H3.OriginalImmersedLens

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

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private def openUnitDisk : Opens E2 := ⟨ball 0 1, isOpen_ball⟩

attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The given topological normal tube already gives interiority of its core.
Only the open unit disk in the normal factor is used. -/
theorem tube_zero_isInterior {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    {q : Sphere2 × Disk 2 → X} (hq : Continuous q) (hinj : Injective q)
    (s : Sphere2) :
    JFour.IsInteriorPoint (q (s, ⟨0, by simp⟩)) := by
  let intoDisk (z : openUnitDisk) : Disk 2 := ⟨z.val, ball_subset_closedBall z.property⟩
  have hi : Injective intoDisk := fun _ _ he => Subtype.ext (congrArg (fun z : Disk 2 => z.val) he)
  have hc : Continuous intoDisk := continuous_subtype_val.subtype_mk _
  let f : Sphere2 × openUnitDisk → X := fun p => q (p.1, intoDisk p.2)
  have hf : Continuous f := hq.comp (continuous_fst.prodMk (hc.comp continuous_snd))
  have hif : Injective f := by
    intro p p' he
    have h := hinj he
    exact Prod.ext (congrArg (fun z : Sphere2 × Disk 2 => z.1) h) (hi (congrArg (fun z : Sphere2 × Disk 2 => z.2) h))
  let z : openUnitDisk := ⟨0, mem_ball_self zero_lt_one⟩
  exact interior_of_equal_dim_injection (SphereModel.prod 𝓘(ℝ,E2)) JFour
    (by simp [Module.finrank_prod]) hf hif
    (x := (s,z)) BoundarylessManifold.isInteriorPoint

end Poincare4D.H3.OriginalImmersedLens
