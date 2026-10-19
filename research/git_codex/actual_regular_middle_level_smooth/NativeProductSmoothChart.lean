import BoundarySliceSmoothFormulas

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularMiddleLevelSmooth
open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelBoundary
open DifferentialGeometry.Manifold.RegularLevel

variable {S : Type} [TopologicalSpace S] [ChartedSpace Euclidean4 S]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {f : S × unitInterval → ℝ} {c : ℝ} {p : S}

namespace ProductBoundarySliceData

def nativeOrigin (D : ProductBoundarySliceData f c p) : NativeProductLevel f c := ⟨(p,0),D.anchor_value⟩

def nativeOpen (D : ProductBoundarySliceData f c p) := nativeExtensionLevelOpen f c D.V

def openOrigin (D : ProductBoundarySliceData f c p) : D.nativeOpen := ⟨D.nativeOrigin,D.origin_mem⟩

def nativeInclusion (D : ProductBoundarySliceData f c p) :=
  D.nativeOpen.openPartialHomeomorphSubtypeCoe ⟨D.openOrigin⟩

def nativeHomeo (D : ProductBoundarySliceData f c p) :=
  nativeExtensionSliceHomeomorph f c D.V D.depth_bound D.G D.agreement

/-- The prior proved topology is reused by composition, retaining all actual
slice data so that smoothness can now be proved for this particular chart. -/
def nativeChart (D : ProductBoundarySliceData f c p) :
    OpenPartialHomeomorph (NativeProductLevel f c) (EuclideanHalfSpace 4) :=
  D.nativeInclusion.symm.trans (D.nativeHomeo.toOpenPartialHomeomorph.trans D.auxChart)

theorem nativeChart_center (D : ProductBoundarySliceData f c p) : D.nativeOrigin∈D.nativeChart.source := by
  have hi : D.nativeInclusion.symm D.nativeOrigin=D.openOrigin :=
    D.nativeInclusion.left_inv (mem_univ D.openOrigin)
  refine ⟨D.nativeInclusion.map_source (mem_univ D.openOrigin),?_⟩
  change D.nativeInclusion.symm D.nativeOrigin∈univ ∧
    D.nativeHomeo (D.nativeInclusion.symm D.nativeOrigin)∈D.auxChart.source
  rw [hi]
  exact ⟨mem_univ _,D.auxChart_center⟩

theorem nativeChart_source_domain (D : ProductBoundarySliceData f c p)
    (q : NativeProductLevel f c) (hq : q∈D.nativeChart.source) : q.val∈D.nativeDomain := by
  have hiq : (D.nativeInclusion.symm q).val=q := D.nativeInclusion.right_inv hq.1
  have hV : nativeProductCoordinates q.val∈D.V := by
    rw [← hiq]
    exact (D.nativeInclusion.symm q).property
  have hZ : (D.nativeHomeo (D.nativeInclusion.symm q)).val=D.nativeToV q.val := by
    apply Subtype.ext
    rw [D.nativeToV_val q.val hV]
    change nativeProductCoordinates (D.nativeInclusion.symm q).val.val=nativeProductCoordinates q.val
    rw [hiq]
  refine ⟨hV,?_⟩
  have hh : (D.nativeHomeo (D.nativeInclusion.symm q)).val∈D.Φ.source := hq.2.2
  exact hZ ▸ hh

theorem nativeChart_forward_eq (D : ProductBoundarySliceData f c p)
    (q : NativeProductLevel f c) (hq : q∈D.nativeChart.source) :
    D.nativeForward q.val=D.nativeChart q := by
  have hiq : (D.nativeInclusion.symm q).val=q := D.nativeInclusion.right_inv hq.1
  have hV := (D.nativeChart_source_domain q hq).1
  have hZ : (D.nativeHomeo (D.nativeInclusion.symm q)).val=D.nativeToV q.val := by
    apply Subtype.ext
    rw [D.nativeToV_val q.val hV]
    change nativeProductCoordinates (D.nativeInclusion.symm q).val.val=nativeProductCoordinates q.val
    rw [hiq]
  change sliceUnshift 3 1 (D.Φ (D.nativeToV q.val)).1=
    sliceUnshift 3 1 (D.Φ (D.nativeHomeo (D.nativeInclusion.symm q)).val).1
  rw [hZ]

/-- Original-native inverse formula, on the literal point set. -/
theorem nativeChart_inverse_val (D : ProductBoundarySliceData f c p) (u : EuclideanHalfSpace 4) :
    (D.nativeChart.symm u).val=D.nativeInverse u := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (D.auxChart.symm u).val.val.2=
      (projIcc (0 : ℝ) 1 zero_le_one (D.auxChart.symm u).val.val.2 : ℝ)
    rw [projIcc_of_mem zero_le_one (D.inverse_height_mem u)]

theorem nativeChart_inverse_smooth (D : ProductBoundarySliceData f c p) :
    ContMDiffOn (𝓡∂ 4) ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) ∞
      (fun u => (D.nativeChart.symm u).val) D.nativeChart.target := by
  apply (D.nativeInverse_smooth.mono (fun _ hu => hu.1.1)).congr
  intro u _
  exact D.nativeChart_inverse_val u

theorem nativeChart_depth (D : ProductBoundarySliceData f c p)
    (q : NativeProductLevel f c) (hq : q∈D.nativeChart.source) :
    (D.nativeChart q).val 0=(q.val.2 : ℝ) := by
  have hdom := D.nativeChart_source_domain q hq
  have hread := (D.readout (D.nativeToV q.val) hdom.2).1
  have hh : (1 : ℝ)≤(D.Φ (D.nativeToV q.val)).1.val 0 := by
    rw [hread,D.nativeToV_val q.val hdom.1]
    change (1 : ℝ)≤(q.val.2 : ℝ)+1
    linarith [q.val.2.property.1]
  rw [← D.nativeChart_forward_eq q hq]
  change (sliceUnshift 3 1 (D.Φ (D.nativeToV q.val)).1).val 0=(q.val.2 : ℝ)
  rw [sliceUnshift_val hh,slice_coord_sub,hread,D.nativeToV_val q.val hdom.1]
  change (q.val.2 : ℝ)+1-1=(q.val.2 : ℝ)
  ring

/-- Actual data for the native product level, with all smooth chart facts
proved from its actual produced extension and pair coordinates. -/
def nativeSmoothChart (D : ProductBoundarySliceData f c p) :
    AmbientSmoothLevelChart ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      (fun q => f q=c) (fun q => (q.2 : ℝ)=0) D.nativeOrigin where
  chart := D.nativeChart
  center_mem := D.nativeChart_center
  domain := D.nativeDomain
  forward := D.nativeForward
  forward_smooth := D.nativeForward_smooth
  source_domain := D.nativeChart_source_domain
  forward_eq := D.nativeChart_forward_eq
  inverse_smooth := D.nativeChart_inverse_smooth
  boundary_at_center := iff_of_true (D.nativeChart_depth D.nativeOrigin D.nativeChart_center) rfl

end ProductBoundarySliceData
end Poincare4D.ActualRegularMiddleLevelSmooth
