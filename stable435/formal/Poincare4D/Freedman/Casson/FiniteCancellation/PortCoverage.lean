import Poincare4D.Freedman.Casson.FiniteCancellation.PortCharts

/-! The actual outside port circles are covered by the new ambient charts.
The original outside-surface parameter is preserved, with no chart or
phase-graph witness supplied as a premise. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CassonPortAmbient
open Set Metric Topology
open GlobalSelfPlumbing GlobalPlumbingBoundaryDefs GlobalPlumbingBoundarySeam CassonPortCharts
open CoreFramedTubeBridge GeneratorOutsideSurface GeneratorFiniteSpanningDisk
open Round7ActualUncutBoundary Round7FiniteOuterDiskRead Round7PageChartFromCoordinates

def portAnnulusPoint (b : Bool) (z : outsideBase)
    (hz : dist (z : Plane) (center b) = portRadius) : baseAnnulus :=
  ⟨(z : Plane) - center b,by
    change portRadius - width < ‖(z : Plane) - center b‖ ∧
      ‖(z : Plane) - center b‖ < portRadius + width
    rw [← dist_eq_norm,hz]
    norm_num [width]⟩

theorem pagePoint_port_eq (negative b : Bool) (z : outsideBase)
    (hz : dist (z : Plane) (center b) = portRadius) :
    pagePoint negative b (portAnnulusPoint b z hz) = outsideSurface negative z := by
  let x := portAnnulusPoint b z hz
  have hx : portRadius ≤ ‖(x : Plane)‖ := by
    change portRadius ≤ ‖(z : Plane) - center b‖
    rw [← dist_eq_norm,hz]
  let w : sphere (0 : Plane) normalRadius :=
    ⟨normalRadius • (seamPhase negative b x : Plane),by
      rw [mem_sphere_zero_iff_norm,norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ normalRadius),Circle.norm_coe,mul_one]⟩
  let p : highPiece := ⟨annularPoint x w,hx⟩
  apply Subtype.ext
  change seamMap negative b (annularPoint x w) = _
  rw [seamMap_high negative b p,highMap]
  apply congrArg (outsideInclusion negative)
  apply Prod.ext
  · apply Subtype.ext
    change center b + ((z : Plane) - center b) = (z : Plane)
    abel
  · apply Subtype.ext
    change normalRadius • (seamPhase negative b x : Plane) =
      normalRadius • (surfacePhase negative z : Plane)
    rw [seamPhase_high negative b x hx z (by
      change (z : Plane) = center b + ((z : Plane) - center b)
      abel)]

/-- Both complete original outside port circles, in their original graph
coordinates, are locally flat in the same old finite spanning disk. -/
theorem outside_port_local_flat (sign : Fin 1 → Bool) (b : Bool) (z : outsideBase)
    (hz : dist (z : Plane) (center b) = portRadius)
    (hu : outsideSurface (sign 0) z ∈ uncutSet (sign 0) (radius_protected sign)) :
    ∃ e : OpenPartialHomeomorph S3 E3,
      sphereParent (sign 0) (radius_protected sign) (radius_pos sign)
        ⟨outsideSurface (sign 0) z,hu⟩ ∈ e.source ∧
      ∀ q ∈ e.source,q ∈ range (finiteSpanningDisk sign) ↔ e q 2 = 0 := by
  have he := pagePoint_port_eq (sign 0) b z hz
  have hu' : pagePoint (sign 0) b (portAnnulusPoint b z hz) ∈
      uncutSet (sign 0) (radius_protected sign) := he.symm ▸ hu
  obtain ⟨e,hp,hd⟩ := port_annulus_local_flat sign b (portAnnulusPoint b z hz) hu'
  refine ⟨e,?_,hd⟩
  have hv : (⟨pagePoint (sign 0) b (portAnnulusPoint b z hz),hu'⟩ :
      Uncut (sign 0) (radius_protected sign)) = ⟨outsideSurface (sign 0) z,hu⟩ := Subtype.ext he
  rwa [hv] at hp

end Poincare4D.CassonPortAmbient
