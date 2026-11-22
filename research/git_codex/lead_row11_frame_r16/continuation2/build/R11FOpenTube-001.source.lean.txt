import R11FCanonical
import DifferentialGeometry.Topology.InvarianceOfDomainManifold

noncomputable section

namespace Poincare4D.R11F

open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open OriginalCountableMorseDecomposition Section10Skeleton H3
open DifferentialGeometry.Topology (Disk invariance_of_domain_isOpen_image_of_finrank_eq)
open ManifoldRelativeImmersion (JFour)
open ActualFixedSheetTransverseStep (SphereModel)

/-- Equal-dimensional invariance of domain on charts, also when the target
has boundary. The source is required to be interior everywhere. -/
theorem isOpenMap_of_chart_injection
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H G X Y : Type*} [TopologicalSpace H] [TopologicalSpace G]
    [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace H X] [ChartedSpace G Y]
    (sourceModel : ModelWithCorners ℝ E H) (targetModel : ModelWithCorners ℝ F G)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hinterior : ∀ x : X, sourceModel.IsInteriorPoint x)
    {f : X → Y} (hf : Continuous f) (hi : Injective f) : IsOpenMap f := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  let e := extChartAt sourceModel x
  let d := extChartAt targetModel (f x)
  let V := interior e.target ∩ (f ∘ e.symm) ⁻¹' d.source ∩ e.symm ⁻¹' U
  have hs (z : E) (hz : z ∈ V) : z ∈ e.target := interior_subset hz.1.1
  have hInv : ContinuousOn (f ∘ e.symm) e.target :=
    hf.comp_continuousOn (continuousOn_extChartAt_symm x)
  have hd : IsOpen d.source := by
    change IsOpen (extChartAt targetModel (f x)).source
    rw [extChartAt_source]
    exact (chartAt G (f x)).open_source
  have hV₁ : IsOpen (interior e.target ∩ (f ∘ e.symm) ⁻¹' d.source) :=
    (hInv.mono interior_subset).isOpen_inter_preimage isOpen_interior hd
  have heInv : ContinuousOn e.symm (interior e.target ∩ (f ∘ e.symm) ⁻¹' d.source) :=
    (continuousOn_extChartAt_symm x).mono (fun _ hz => interior_subset hz.1)
  have hV : IsOpen V := heInv.isOpen_inter_preimage hV₁ hU
  have hxV : e x ∈ V := by
    refine ⟨⟨ModelWithCorners.isInteriorPoint_iff.mp (hinterior x),?_⟩,?_⟩
    · change f (e.symm (e x)) ∈ d.source
      rw [e.left_inv (mem_extChartAt_source x)]
      exact mem_extChartAt_source (f x)
    · change e.symm (e x) ∈ U
      rwa [e.left_inv (mem_extChartAt_source x)]
  let g : E → F := d ∘ f ∘ e.symm
  have hgc : ContinuousOn g V :=
    (continuousOn_extChartAt (I := targetModel) (f x)).comp (hInv.mono hs) (fun z hz => hz.1.2)
  have hgi : InjOn g V := by
    intro z hz w hw he
    exact e.symm.injOn (hs z hz) (hs w hw) (hi (d.injOn hz.1.2 hw.1.2 he))
  have hopen := invariance_of_domain_isOpen_image_of_finrank_eq hdim hV hgc hgi
  let Z := d.source ∩ d ⁻¹' (g '' V)
  have hZ : IsOpen Z :=
    (continuousOn_extChartAt (I := targetModel) (f x)).isOpen_inter_preimage hd hopen
  have hxZ : f x ∈ Z := by
    refine ⟨mem_extChartAt_source (f x),e x,hxV,?_⟩
    change d (f (e.symm (e x))) = d (f x)
    rw [e.left_inv (mem_extChartAt_source x)]
  apply Filter.mem_of_superset (hZ.mem_nhds hxZ)
  rintro y ⟨hy, z,hz,he⟩
  exact ⟨e.symm z,hz.2,d.injOn hz.1.2 hy he⟩

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
def openUnitNormal : Opens E2 := ⟨ball 0 1,isOpen_ball⟩
abbrev zeroOpenNormal : openUnitNormal := ⟨0,mem_ball_self zero_lt_one⟩

def includeNormal (z : openUnitNormal) : Disk 2 := ⟨z.val,ball_subset_closedBall z.property⟩

attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Restrict an actual compact normal tube to its open normal factor. Its
image is open in the literal four-level, including at every core point. -/
theorem tubeOpenEmbedding {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (q : C(Sphere2 × Disk 2,X)) (hq : IsEmbedding q) :
    IsOpenEmbedding (fun z : Sphere2 × openUnitNormal => q (z.1,includeNormal z.2)) := by
  let f : Sphere2 × openUnitNormal → X := fun z => q (z.1,includeNormal z.2)
  have hi : IsEmbedding includeNormal := by
    apply IsEmbedding.of_comp (g := (Subtype.val : Disk 2 → E2))
    · exact continuous_subtype_val.subtype_mk _
    · exact continuous_subtype_val
    · change IsEmbedding (Subtype.val : openUnitNormal → E2)
      exact IsEmbedding.subtypeVal
  have he : IsEmbedding f := hq.comp (IsEmbedding.id.prodMap hi)
  have ho : IsOpenMap f :=
    isOpenMap_of_chart_injection (SphereModel.prod 𝓘(ℝ,E2)) JFour
      (by simp [Module.finrank_prod]) (fun _ => BoundarylessManifold.isInteriorPoint)
      he.continuous he.injective
  exact ⟨he, ho.isOpen_range⟩

/-- One full original sphere is the zero section of an open product region
in the literal level. -/
structure OpenSheetTube {S : Type} [TopologicalSpace S] (f : C(Sphere2,S)) where
  map : C(Sphere2 × openUnitNormal,S)
  embedding : IsOpenEmbedding map
  core : ∀ s, map (s,zeroOpenNormal) = f s
  read : ∀ z, map z ∈ range f ↔ z.2 = zeroOpenNormal

def openSheetTubeOfClosedTube {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 4) S] {f : C(Sphere2,S)}
    (q : C(Sphere2 × Disk 2,S)) (hq : IsEmbedding q)
    (core : ∀ s, q (s,includeNormal zeroOpenNormal) = f s) : OpenSheetTube f := by
  let e := tubeOpenEmbedding q hq
  refine ⟨⟨_,e.continuous⟩,e,core,?_⟩
  intro z
  change q (z.1,includeNormal z.2) ∈ range f ↔ _
  constructor
  · rintro ⟨s,hs⟩
    rw [← core] at hs
    exact Subtype.ext (congrArg (fun x : Sphere2 × Disk 2 => x.2.val) (hq.injective hs)).symm
  · intro h
    rw [h,core]
    exact mem_range_self z.1

end Poincare4D.R11F
