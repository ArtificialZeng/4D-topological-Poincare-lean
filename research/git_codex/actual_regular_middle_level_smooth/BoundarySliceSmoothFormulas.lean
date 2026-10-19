import BoundarySliceData

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularMiddleLevelSmooth
open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelBoundary
open DifferentialGeometry.Manifold DifferentialGeometry.Manifold.RegularLevel

variable {S : Type} [TopologicalSpace S] [ChartedSpace Euclidean4 S]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {f : S × unitInterval → ℝ} {c : ℝ} {p : S}

namespace ProductBoundarySliceData

abbrev predicate (D : ProductBoundarySliceData f c p) : D.V → Prop :=
  fun z => D.G z.val=c ∧ 0≤z.val.2

theorem slice_spec (D : ProductBoundarySliceData f c p) (z : D.V) (hz : z∈D.Φ.source) :
    D.predicate z ↔ ((D.Φ z).2=0 ∧ (1 : ℝ)≤(D.Φ z).1.val 0) := by
  rw [(D.readout z hz).1,(D.readout z hz).2]
  dsimp [predicate]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

def auxOrigin (D : ProductBoundarySliceData f c p) : ExtensionSlice D.V D.G c :=
  ⟨⟨(p,0),D.origin_mem⟩,D.G_origin,le_rfl⟩

def auxChart (D : ProductBoundarySliceData f c p) :
    OpenPartialHomeomorph (ExtensionSlice D.V D.G c) (EuclideanHalfSpace 4) :=
  sliceChart D.predicate D.Φ (c := 1) zero_le_one D.slice_spec D.auxOrigin

theorem auxChart_center (D : ProductBoundarySliceData f c p) : D.auxOrigin∈D.auxChart.source :=
  D.center_mem

/-- Literal inverse formula, retaining the actual produced Φ. -/
theorem auxChart_inverse_val (D : ProductBoundarySliceData f c p)
    (u : EuclideanHalfSpace 4) (hu : u∈D.auxChart.target) :
    (D.auxChart.symm u).val=D.Φ.symm (sliceShift 3 1 u,0) :=
  sliceChartInv_val D.predicate D.Φ zero_le_one D.slice_spec D.auxOrigin hu

/-- Actual auxiliary-slice inverse is smooth into its ordinary ambient V;
there is no assumed smooth structure on the level in this statement. -/
theorem auxChart_inverse_smooth (D : ProductBoundarySliceData f c p) :
    ContMDiffOn (𝓡∂ 4) ((𝓘(ℝ,Euclidean4)).prod 𝓘(ℝ,ℝ)) ∞
      (fun u => (D.auxChart.symm u).val) D.auxChart.target := by
  have hk : ContMDiff (𝓡∂ 4) ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) ∞
      (fun u : EuclideanHalfSpace 4 => (sliceShift 3 1 u,(0 : ℝ))) :=
    (contMDiff_sliceShift zero_le_one).prodMk contMDiff_const
  apply (D.Φ.symm.contMDiffOn.comp hk.contMDiffOn (fun _ hu => hu)).congr
  intro u hu
  exact D.auxChart_inverse_val u hu

theorem inverse_height_mem (D : ProductBoundarySliceData f c p) (u : EuclideanHalfSpace 4) :
    (D.auxChart.symm u).val.val.2∈Icc (0 : ℝ) 1 := by
  refine ⟨(D.auxChart.symm u).property.2,?_⟩
  have hh : (D.auxChart.symm u).val.val.2<1/2 := D.depth_bound (D.auxChart.symm u).val.property
  linarith

/-- The exact inverse landing in the ORIGINAL unitInterval, not an
unidentified Euclidean time coordinate. -/
def nativeInverse (D : ProductBoundarySliceData f c p) (u : EuclideanHalfSpace 4) : S × unitInterval :=
  ((D.auxChart.symm u).val.val.1,
    projIcc (0 : ℝ) 1 zero_le_one (D.auxChart.symm u).val.val.2)

theorem nativeInverse_coordinates (D : ProductBoundarySliceData f c p) (u : EuclideanHalfSpace 4) :
    nativeProductCoordinates (D.nativeInverse u)=(D.auxChart.symm u).val.val := by
  apply Prod.ext
  · rfl
  · change (projIcc (0 : ℝ) 1 zero_le_one (D.auxChart.symm u).val.val.2 : ℝ)=_
    rw [projIcc_of_mem zero_le_one (D.inverse_height_mem u)]

/-- The true original-Icc inverse is C∞ on the actual chart target. -/
theorem nativeInverse_smooth (D : ProductBoundarySliceData f c p) :
    ContMDiffOn (𝓡∂ 4) ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) ∞
      D.nativeInverse D.auxChart.target := by
  have hv : ContMDiffOn (𝓡∂ 4) ((𝓘(ℝ,Euclidean4)).prod 𝓘(ℝ,ℝ)) ∞
      (fun u => (D.auxChart.symm u).val.val) D.auxChart.target :=
    contMDiff_subtype_val.comp_contMDiffOn D.auxChart_inverse_smooth
  have hbase := contMDiff_fst.comp_contMDiffOn hv
  have htime := contMDiff_snd.comp_contMDiffOn hv
  exact hbase.prodMk ((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp
    htime (fun u _ => D.inverse_height_mem u))

/-- Native product-to-real coordinates are smooth even at the original
Icc endpoints; the correct native interval atlas is retained. -/
theorem nativeCoordinates_smooth :
    ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      ((𝓘(ℝ,Euclidean4)).prod 𝓘(ℝ,ℝ)) ∞ (nativeProductCoordinates (S := S)) :=
  contMDiff_fst.prodMk (contMDiff_subtypeVal_Icc.comp contMDiff_snd)

def realToV (D : ProductBoundarySliceData f c p) :=
  (openSubtypePartialDiffeomorph ((𝓘(ℝ,Euclidean4)).prod 𝓘(ℝ,ℝ)) D.V
    ⟨⟨(p,0),D.origin_mem⟩⟩).symm

def nativeToV (D : ProductBoundarySliceData f c p) (q : S × unitInterval) : D.V :=
  D.realToV (nativeProductCoordinates q)

def nativeDomain (D : ProductBoundarySliceData f c p) : Set (S × unitInterval) :=
  {q | nativeProductCoordinates q∈D.V ∧ D.nativeToV q∈D.Φ.source}

theorem nativeToV_val (D : ProductBoundarySliceData f c p) (q : S × unitInterval)
    (hq : nativeProductCoordinates q∈D.V) : (D.nativeToV q).val=nativeProductCoordinates q := by
  apply D.realToV.left_inv
  change nativeProductCoordinates q∈(openSubtypePartialDiffeomorph
    ((𝓘(ℝ,Euclidean4)).prod 𝓘(ℝ,ℝ)) D.V ⟨⟨(p,0),D.origin_mem⟩⟩).target
  rw [openSubtypePartialDiffeomorph_target]
  exact hq

def nativeForward (D : ProductBoundarySliceData f c p) (q : S × unitInterval) : EuclideanHalfSpace 4 :=
  sliceUnshift 3 1 (D.Φ (D.nativeToV q)).1

/-- Genuine ambient forward smoothness on the actual positive native
source, proved using the retained depth equality rather than assuming it. -/
theorem nativeForward_smooth (D : ProductBoundarySliceData f c p) :
    ContMDiffOn ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) (𝓡∂ 4) ∞
      D.nativeForward D.nativeDomain := by
  have hV : ContMDiffOn ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      ((𝓘(ℝ,Euclidean4)).prod 𝓘(ℝ,ℝ)) ∞ D.nativeToV D.nativeDomain := by
    exact D.realToV.contMDiffOn.comp nativeCoordinates_smooth.contMDiffOn (fun q hq => by
      change nativeProductCoordinates q∈(openSubtypePartialDiffeomorph
        ((𝓘(ℝ,Euclidean4)).prod 𝓘(ℝ,ℝ)) D.V ⟨⟨(p,0),D.origin_mem⟩⟩).target
      rw [openSubtypePartialDiffeomorph_target]
      exact hq.1)
  have hΦ := D.Φ.contMDiffOn.comp hV (fun _ hq => hq.2)
  apply (contMDiffOn_sliceUnshift (d := 3) 1).comp
    (contMDiff_fst.comp_contMDiffOn hΦ) (fun q hq => ?_)
  change (1 : ℝ)≤(D.Φ (D.nativeToV q)).1.val 0
  rw [(D.readout _ hq.2).1,D.nativeToV_val q hq.1]
  change (1 : ℝ)≤(q.2 : ℝ)+1
  linarith [q.2.property.1]

end ProductBoundarySliceData
end Poincare4D.ActualRegularMiddleLevelSmooth
