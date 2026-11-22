import E1ARestrict
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
import DifferentialGeometry.Topology.Manifold.RegularLevel.HalfSpaceSliceCharts

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open NativeComparisonTransport
open CompactTriadInterface (Corner5 triadModel)
open DifferentialGeometry.Topology DifferentialGeometry.Manifold.RegularLevel

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem e1a_boundary_chart_normal (x y : W U) (hy : y ∈ (extChartAt nativeModel x).source) :
    y ∈ cylinderBoundary U ↔ (extChartAt nativeModel x y).2 0 = 0 := by
  rw [cylinderBoundary, bottomFace, topFace, ← CappedBoundary.boundary_eq_ends (E := Euclidean4)]
  change nativeModel.IsBoundaryPoint y ↔ _
  let e := chartAt (ModelProd Euclidean4 (EuclideanHalfSpace 1)) x
  have hye : y ∈ e.source := by rwa [extChartAt_source] at hy
  have hI : nativeModel.IsInteriorPoint y ↔ extChartAt nativeModel x y ∈ interior (range nativeModel) := by
    rw [nativeModel.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas _ x) hye]
    exact ⟨fun h => e.interior_extend_target_subset_interior_range (I := nativeModel) h, fun h =>
      e.mem_interior_extend_target (e.map_source hye) h⟩
  have he : range (nativeModel : ModelWithCorners ℝ ShellE _) =
      (univ : Set Euclidean4) ×ˢ range (𝓡∂ 1) := by
    ext z
    rw [mem_native_range, range_modelWithCornersEuclideanHalfSpace]
    simp
  rw [← not_iff_not, ← nativeModel.isInteriorPoint_iff_not_isBoundaryPoint, hI, he,
    interior_prod_eq, interior_univ, interior_range_modelWithCornersEuclideanHalfSpace]
  have hz := (mem_native_range _).1
    (extChartAt_target_subset_range x ((extChartAt nativeModel x).map_source hy))
  simp only [mem_prod, mem_univ, true_and, mem_ofPred_eq]
  exact lt_iff_le_and_ne.trans (and_iff_right hz) |>.trans (not_congr eq_comm)

theorem e1a_mem_boundary_iff_normal_zero (x : W U) :
    x ∈ cylinderBoundary U ↔ (extChartAt nativeModel x x).2 0 = 0 :=
  e1a_boundary_chart_normal x x (mem_extChartAt_source x)

theorem e1a_open_before_extChart {x : W U} {D : Set (W U)} (hD : D ∈ 𝓝 x) :
    ∃ V : Opens ShellE, extChartAt nativeModel x x ∈ V ∧
      ∀ z ∈ (V : Set ShellE) ∩ range nativeModel,
        z ∈ (extChartAt nativeModel x).target ∧ (extChartAt nativeModel x).symm z ∈ D := by
  have hc := continuousAt_extChartAt_symm (I := nativeModel) x
  have hi := (extChartAt nativeModel x).left_inv (mem_extChartAt_source x)
  have hpre : (extChartAt nativeModel x).symm ⁻¹' D ∈
      𝓝[range nativeModel] (extChartAt nativeModel x x) := by
    apply mem_nhdsWithin_of_mem_nhds
    apply hc
    rwa [hi]
  have hm := inter_mem (extChartAt_target_mem_nhdsWithin (I := nativeModel) x) hpre
  obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hm
  obtain ⟨V', hV'V, ho, hx⟩ := mem_nhds_iff.mp hV
  exact ⟨⟨V',ho⟩, hx, fun z hz => hsub ⟨hV'V hz.1,hz.2⟩⟩

/-- A Euclidean change of native coordinates restricts to a genuine chart
on the shell if its normal sign recovers the native halfspace and its
other sign recovers exactly the shell. -/
def shellLocalChartOfNative {S C : Set (W U)} (x : S)
    (Φ : PartialDiffeomorph shellEuclidean shellEuclidean ShellE ShellE ∞)
    (hx : extChartAt nativeModel x.val x.val ∈ Φ.source)
    (hsrc : Φ.source ∩ range nativeModel ⊆ (extChartAt nativeModel x.val).target)
    (hdepth : ∀ z ∈ Φ.source, z ∈ range nativeModel ↔ 0 ≤ (Φ z).2 0)
    (hcut : ∀ z ∈ Φ.source ∩ range nativeModel,
      (extChartAt nativeModel x.val).symm z ∈ S ↔ 0 ≤ (Φ z).1 0)
    (hC : (((Φ (extChartAt nativeModel x.val x.val)).1 0 = 0) ∧
      (Φ (extChartAt nativeModel x.val x.val)).2 0 = 0) ↔ x.val ∈ C) :
    ShellLocalChart C x := by
  let ie : PartialHomeomorph (W U) ShellE :=
    { toPartialEquiv := extChartAt nativeModel x.val
      continuousOn_toFun := continuousOn_extChartAt x.val
      continuousOn_invFun := continuousOn_extChartAt_symm x.val }
  let F := Φ.toOpenPartialHomeomorph
  let e : PartialHomeomorph (W U) ShellE :=
    { toPartialEquiv := ie.toPartialEquiv.trans F.toPartialEquiv
      continuousOn_toFun := F.continuousOn.comp (ie.continuousOn.mono inter_subset_left)
        (fun _ hz => hz.2)
      continuousOn_invFun := ie.continuousOn_symm.comp (F.continuousOn_symm.mono inter_subset_left)
        (fun _ hz => hz.2) }
  have hs : e.source = ie.source ∩ ie ⁻¹' Φ.source := rfl
  have ht : e.target = Φ.target ∩ Φ.symm ⁻¹' ie.target := rfl
  have hopen : IsOpen e.source := by
    rw [hs]
    exact (continuousOn_extChartAt x.val).isOpen_inter_preimage (isOpen_extChartAt_source _) Φ.open_source
  have hix : x.val ∈ ie.source := mem_extChartAt_source x.val
  refine shellLocalChartOfRestriction x e ⟨e.source,hopen⟩ ⟨Φ.target,Φ.open_target⟩ rfl
    ⟨hix,hx⟩ ?_ ?_ ?_ ?_ hC
  · intro w hw
    have hir : ie w ∈ range nativeModel := extChartAt_target_subset_range x.val (ie.map_source hw.1)
    have heq := hcut (ie w) ⟨hw.2,hir⟩
    change ie.symm (ie w) ∈ S ↔ _ at heq
    rw [ie.left_inv hw.1] at heq
    rw [mem_triad_range]
    change w ∈ S ↔ 0 ≤ (Φ (ie w)).1 0 ∧ 0 ≤ (Φ (ie w)).2 0
    exact heq.trans (and_iff_left ((hdepth _ hw.2).1 hir)).symm
  · ext z
    constructor
    · exact fun hz => ⟨hz.1.1,hz.2⟩
    · intro hz
      have hh : Φ.symm z ∈ Φ.source := Φ.map_target hz.1
      have hd : 0 ≤ (Φ (Φ.symm z)).2 0 := by
        have heq : Φ (Φ.symm z) = z := Φ.right_inv hz.1
        exact le_of_le_of_eq ((mem_triad_range z).1 hz.2).2
          (congrArg (fun u : ShellE => u.2 0) heq).symm
      exact ⟨⟨hz.1,hsrc ⟨hh,(hdepth _ hh).2 hd⟩⟩,hz.2⟩
  · have he : ContMDiffOn nativeModel shellEuclidean ∞ ie ie.source := by
      change ContMDiffOn nativeModel shellEuclidean ∞ (extChartAt nativeModel x.val)
        (extChartAt nativeModel x.val).source
      rw [extChartAt_source]
      exact contMDiffOn_extChartAt
    exact Φ.contMDiffOn.comp (he.mono inter_subset_left) (fun _ hz => hz.2)
  · exact (contMDiffOn_extChartAt_symm x.val).comp (Φ.symm.contMDiffOn.mono inter_subset_left)
      (fun _ hz => hz.2)

theorem e1a_uncut_chart {S C : Set (W U)} (x : S)
    (hx : x.val ∈ interior S) (hC : x.val ∉ C) :
    Nonempty (ShellLocalChart C x) := by
  let z := extChartAt nativeModel x.val x.val
  obtain ⟨V, hV, hv⟩ := e1a_open_before_extChart (mem_interior_iff_mem_nhds.mp hx)
  let a : Euclidean4 := EuclideanSpace.single 0 (1 - z.1 0)
  let F := (sliceAffine (ContinuousLinearEquiv.refl ℝ ShellE) (a,0)).toPartialDiffeomorph
  let D : Set ShellE := (V : Set ShellE) ∩ {u | 0 < u.1 0 + (1 - z.1 0)}
  have hfst : Continuous (fun u : ShellE => u.1 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0).comp continuous_fst
  have hD : IsOpen D := V.isOpen.inter (isOpen_lt continuous_const (hfst.add continuous_const))
  have hzD : z ∈ D := ⟨hV, by dsimp; linarith⟩
  let Φ := PartialDiffeomorph.restrict F D hD
  have hr₁ (u : ShellE) : (Φ u).1 0 = u.1 0 + (1 - z.1 0) := by
    change (u.1 + a) 0 = _
    simp [a,PiLp.add_apply]
  have hr₂ (u : ShellE) : (Φ u).2 0 = u.2 0 := by
    change (u.2 + 0) 0 = _
    rw [add_zero]
  refine ⟨shellLocalChartOfNative x Φ ⟨mem_univ _,hzD⟩ ?_ ?_ ?_ ?_⟩
  · exact fun u hu => (hv u ⟨hu.1.2.1,hu.2⟩).1
  · intro u hu
    rw [hr₂,mem_native_range]
  · intro u hu
    rw [hr₁]
    exact iff_of_true (hv u ⟨hu.1.2.1,hu.2⟩).2 hu.1.2.2.le
  · rw [hr₁ z]
    exact iff_of_false (fun h => by linarith [h.1]) hC

end Poincare4D.H2F
