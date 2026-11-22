import H3NativeLensLowerEdgeJet

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff
open Poincare4D.WholeWhitneyCollar
open Poincare4D.PrescribedLocalCornerPatch (openSquare)
open Poincare4D.ActualNativeWhitneyLensSeamCoordinates
open Poincare4D.ActualNativeWhitneyCollarPaste

namespace Poincare4D.H3.OriginalNativeUpper

/-- The existing upper lens chart. Positive height in strip coordinates
moves inward on the physical lens. -/
def upperLensChart : Plane ≃ₜ Plane :=
  let h := nativeWhitneyLensSeamCoordinatesTarget_holds.1 true
  { toFun := seamEdgeChart true
    invFun := seamEdgeChart true
    left_inv := h.2.1
    right_inv := h.2.1
    continuous_toFun := h.1.continuous
    continuous_invFun := h.1.continuous }

theorem upper_chart_source (p : Plane) :
    upperLensChart p = (p.1, p.1 * (1-p.1) - p.2) := rfl

theorem upper_chart_inverse (p : Plane) :
    upperLensChart.symm p = (p.1, p.1 * (1-p.1) - p.2) := rfl

theorem upper_chart_read (t : ℝ) :
    upperLensChart (t,0) = upper t :=
  (nativeWhitneyLensSeamCoordinatesTarget_holds.1 true).2.2 t

def upperChartLinear (t : ℝ) : Plane →L[ℝ] Plane :=
  let x := ContinuousLinearMap.fst ℝ ℝ ℝ
  let y := ContinuousLinearMap.snd ℝ ℝ ℝ
  x.prod ((1 - 2*t) • x - y)

theorem upper_chart_derivative (p : Plane) :
    HasFDerivAt upperLensChart (upperChartLinear p.1) p := by
  have h := (hasFDerivAt_fst.mul ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_sub 1)).sub
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  change HasFDerivAt (fun q : Plane => (q.1,q.1*(1-q.1)-q.2)) (upperChartLinear p.1) p
  convert (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk h using 1
  ext v <;> simp [upperChartLinear] <;> ring

theorem upper_chart_inward (t : ℝ) :
    upperChartLinear t (0,-1) = (0,1) := by simp [upperChartLinear]

/-- The upper patch chart maps the full two-sided open strip onto the
existing geometric patch. Both overlaps contain points of the upper arc. -/
theorem upper_patch_open_overlaps {η w : ℝ} (hη : 0 < η) (hηs : η ≤ 1/64) (hw : 0 < w) :
    IsOpen (nativeEdgePatch true η w) ∧
    (∀ rev, IsOpen (nativeCornerPatch rev η ∩ nativeEdgePatch true η w)) ∧
    upper (3*η/4) ∈ nativeCornerPatch false η ∩ nativeEdgePatch true η w ∧
    upper (1-3*η/4) ∈ nativeCornerPatch true η ∩ nativeEdgePatch true η w := by
  have hEdge : IsOpen (nativeEdgePatch true η w) :=
    upperLensChart.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)
  refine ⟨hEdge,fun rev => ((seamCornerHomeo rev).isOpenMap _
    (isOpen_Ioo.prod isOpen_Ioo)).inter hEdge, ⟨?_,?_⟩, ⟨?_,?_⟩⟩
  · have hp : (0,3*η/4) ∈ openSquare (η/2) := by
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
    refine ⟨(0,3*η/4),hp,?_⟩
    change sourceCornerHomeoZero (0,3*η/4) = _
    rw [sourceCornerHomeoZero_eq (by linarith : η/2 ≤ (1:ℝ)/8) hp]
    simp [cornerSourceZero, upper]
  · exact ⟨(3*η/4,0),⟨⟨by linarith,by linarith⟩,⟨by linarith,hw⟩⟩,upper_chart_read _⟩
  · have hp : (0,3*η/4) ∈ openSquare (η/2) := by
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
    refine ⟨(0,3*η/4),hp,?_⟩
    change sourceCornerHomeoOne (0,3*η/4) = _
    rw [sourceCornerHomeoOne_eq (by linarith : η/2 ≤ (1:ℝ)/8) hp]
    simp [cornerSourceOne, upper, mul_comm]
  · exact ⟨(1-3*η/4,0),⟨⟨by linarith,by linarith⟩,⟨by linarith,hw⟩⟩,upper_chart_read _⟩

end Poincare4D.H3.OriginalNativeUpper
