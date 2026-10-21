import ActualSlabAllLocalCorners

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCompactSlabCorners
open ProperCobordism OriginalCountableMorseDecomposition NativeComparisonTransport
open DifferentialGeometry.Manifold.RegularLevel

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- Every chart here is internally constructed on the original closed
carrier; this selection is made only after every local case was proved. -/
def actualLocalSlabCorner (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) (x : Slab R n m) :
    MarkedSlabCornerChart R n m x :=
  Classical.choice (exists_actual_slab_smooth_corner R n m hab x)

/-- Compactness of the WHOLE original slab supplies a genuine finite
subcover of the produced smooth marked charts. -/
theorem exists_actual_finite_slab_corner_atlas (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) : Nonempty (FiniteMarkedSlabCornerAtlas R n m) := by
  let D := actualLocalSlabCorner R n m hab
  let _ : CompactSpace (Slab R n m) := (isCompact_iff_compactSpace.mp (isCompact_slabSet R n m))
  obtain ⟨t,ht⟩ := (isCompact_univ : IsCompact (univ : Set (Slab R n m))).elim_finite_subcover
    (fun x => (D x).chart.source) (fun x => (D x).chart.open_source)
    (fun x _ => mem_iUnion.mpr ⟨x,(D x).center_mem⟩)
  refine ⟨⟨t,fun x _ => D x,?_⟩⟩
  intro x
  obtain ⟨y,hy⟩ := mem_iUnion.mp (ht (mem_univ x))
  obtain ⟨hyt,hx⟩ := mem_iUnion.mp hy
  exact ⟨y,hyt,hx⟩

variable {R : OriginalRealization U} {n m : ℕ}

def FiniteMarkedSlabCornerAtlas.index (A : FiniteMarkedSlabCornerAtlas R n m) :=
  {x : Slab R n m // x∈A.centers}

private theorem finite_atlas_index_cover (A : FiniteMarkedSlabCornerAtlas R n m)
    (x : Slab R n m) : ∃i : A.index,x∈(A.charts i.val i.property).chart.source := by
  obtain ⟨y,hy,hx⟩ := A.covers x
  exact ⟨⟨y,hy⟩,hx⟩

def FiniteMarkedSlabCornerAtlas.selectedIndex (A : FiniteMarkedSlabCornerAtlas R n m)
    (x : Slab R n m) : A.index := Classical.choose (finite_atlas_index_cover A x)

private theorem selectedIndex_source (A : FiniteMarkedSlabCornerAtlas R n m)
    (x : Slab R n m) : x∈(A.charts (A.selectedIndex x).val (A.selectedIndex x).property).chart.source :=
  Classical.choose_spec (finite_atlas_index_cover A x)

/-- The charted space uses the actual FINITE selected atlas, with the
original subspace topology on the complete closed slab. -/
@[reducible] def finiteSlabChartedSpace (A : FiniteMarkedSlabCornerAtlas R n m) :
    ChartedSpace Corner5 (Slab R n m) where
  atlas := range (fun i : A.index => (A.charts i.val i.property).chart)
  chartAt x := (A.charts (A.selectedIndex x).val (A.selectedIndex x).property).chart
  mem_chart_source x := selectedIndex_source A x
  chart_mem_atlas x := ⟨A.selectedIndex x,rfl⟩

/-- Actual overlap compatibility gives the real manifold-with-corners
instance. Smoothness is derived through the unchanged original W. -/
theorem finiteSlab_isManifold (A : FiniteMarkedSlabCornerAtlas R n m) :
    let _ := finiteSlabChartedSpace A
    IsManifold cornerModel5 ∞ (Slab R n m) := by
  let _ := finiteSlabChartedSpace A
  apply isManifold_of_contDiffOn cornerModel5 ∞ (Slab R n m)
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
  exact contDiffOn_of_contMDiffOn_modelSpace cornerModel5
    ((A.charts i.val i.property).transition_smooth (A.charts j.val j.property))

/-- The chart inverses prove C∞ smoothness of the literal inclusion into
the SAME five-dimensional native manifold with boundary. -/
theorem finiteSlab_native_inclusion_smooth (A : FiniteMarkedSlabCornerAtlas R n m) :
    let _ := finiteSlabChartedSpace A
    ContMDiff cornerModel5 nativeModel ∞
      (Subtype.val : Slab R n m→CappedCylinder (U:Set P)) := by
  let _ := finiteSlabChartedSpace A
  let _ : IsManifold cornerModel5 ∞ (Slab R n m) := finiteSlab_isManifold A
  change ContMDiff cornerModel5 nativeModel ∞ (Subtype.val : Slab R n m→CappedCylinder (U:Set P))
  intro x
  let C := A.charts (A.selectedIndex x).val (A.selectedIndex x).property
  have hx : x∈C.chart.source := selectedIndex_source A x
  have he : ContMDiffAt cornerModel5 cornerModel5 ∞ C.chart x :=
    contMDiffOn_chart.contMDiffAt (C.chart.open_source.mem_nhds hx)
  have hi : ContMDiffAt cornerModel5 nativeModel ∞
      (fun u => (C.chart.symm u).val) (C.chart x) :=
    C.inverse_smooth.contMDiffAt (C.chart.open_target.mem_nhds (C.chart.map_source hx))
  apply (hi.comp x he).congr_of_eventuallyEq
  filter_upwards [C.chart.open_source.mem_nhds hx] with y hy
  exact (congrArg Subtype.val (C.chart.left_inv hy)).symm

/-- Complete compact smooth-corners foundation on the literal original
closed stage, from the two original cofinal regular cuts. The finite atlas
retains all four original face iff-laws and both codimension-two normals.
This does not assert a side product, a Morse handle presentation or
cancellation. -/
theorem exists_actual_compact_slab_smooth_structure
    (R : OriginalRealization U) (n m : ℕ) (hab : R.inputs.level n<R.inputs.level m) :
    ∃ A : FiniteMarkedSlabCornerAtlas R n m,
    ∃ cs : ChartedSpace Corner5 (Slab R n m),
      let _ := cs
      cs=finiteSlabChartedSpace A ∧
      IsManifold cornerModel5 ∞ (Slab R n m) ∧ CompactSpace (Slab R n m) ∧
      ContMDiff cornerModel5 nativeModel ∞
        (Subtype.val : Slab R n m→CappedCylinder (U:Set P)) := by
  obtain ⟨A⟩ := exists_actual_finite_slab_corner_atlas R n m hab
  exact ⟨A,finiteSlabChartedSpace A,rfl,finiteSlab_isManifold A,
    (isCompact_iff_compactSpace.mp (isCompact_slabSet R n m)),finiteSlab_native_inclusion_smooth A⟩

end Poincare4D.ActualCompactSlabCorners
