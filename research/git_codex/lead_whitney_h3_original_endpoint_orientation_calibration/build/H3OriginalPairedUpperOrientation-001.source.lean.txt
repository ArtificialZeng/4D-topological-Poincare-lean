import H3OriginalR2EndpointCalibration
import H3R2SourceSignTransport

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.ManifoldRelativeImmersion (JFour)
open Poincare4D.WholeWhitneyCollar (Plane)
open Poincare4D.ActualFixedSheetTransverseStep (SphereModel)
open Poincare4D.Section10Skeleton (Sphere2)
open Poincare4D.Thm51Rows34.R2 (IntersectionAmbient OrientedCharts)
open Poincare4D.H3.OriginalSheetPair
open Poincare4D.H3.OriginalMiddleEdge
open Poincare4D.H3.OriginalCorner
open Poincare4D.H3.OriginalNativeUpper
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.ActualNativeWhitneyPureCornerDiskGerm (originalPureCornerOverlap)

namespace Poincare4D.H3.OriginalNativeLens

def OriginalSourceR2Coverage {χ : NativeChart} {p q : Sphere2} {u v : ℂ}
    (A : ChartArc χ p q u v) (O : OrientedCharts ℂ Sphere2) : Prop :=
  ∀ t : unitInterval, Nonempty (R2OrientationPullback SphereModel O id (A.arc t))

theorem original_arc_source_sign_at_endpoints {χ : NativeChart} {p q : Sphere2} {u v : ℂ}
    (A : ChartArc χ p q u v) (O : OrientedCharts ℂ Sphere2)
    (D₀ : LocalAdmission SphereModel (O.chart p) p)
    (D₁ : LocalAdmission SphereModel (O.chart q) q) (hCover : OriginalSourceR2Coverage A O) :
    endpointRealSign (realDet (fderiv ℝ (sourceTransition χ D₀) (A.curve 0))) =
      endpointRealSign (realDet (fderiv ℝ (sourceTransition χ D₁) (A.curve 1))) := by
  classical
  let F (t : unitInterval) := Classical.choice (hCover t)
  let C₀ := sourceR2Pullback O D₀
  let C₁ := sourceR2Pullback O D₁
  let R₀ : R2OrientationPullback SphereModel O id (A.arc 0) :=
    ⟨C₀.chart, A.start.symm ▸ C₀.center,
      (by simpa only [A.start] using C₀.mapped), (by simpa only [A.start] using C₀.read)⟩
  let R₁ : R2OrientationPullback SphereModel O id (A.arc 1) :=
    ⟨C₁.chart, A.finish.symm ▸ C₁.center,
      (by simpa only [A.finish] using C₁.mapped), (by simpa only [A.finish] using C₁.read)⟩
  have hχ (t : unitInterval) : A.arc t ∈ χ.e.source := by
    rw [A.param]
    exact χ.e.map_target (χ.target_eq.symm ▸ mem_univ _)
  have hρ (t : unitInterval) : χ.e (A.arc t) = A.curve t.val :=
    (congrArg (fun x : Sphere2 => χ.e x) (A.param t)).trans (A.coordinates t.val)
  have h := original_source_r2_sign_transport χ O A.arc A.arc.continuous hχ F 0 1 R₀ R₁
  change endpointRealSign (realDet (fderiv ℝ (sourceTransition χ D₀) (χ.e (A.arc 0)))) =
    endpointRealSign (realDet (fderiv ℝ (sourceTransition χ D₁) (χ.e (A.arc 1)))) at h
  rw [hρ,hρ] at h
  exact h

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
    {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
    {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
    {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
    {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}
    {C : BPairCertificate B first second χd χa ud vd ua va}
    {M : IntersectionAmbient (T.N i 7)} {O : OrientedSheets M B.d B.a}

/-- Assemble the same physical upper strip and signed reads, and deduce
opposite upper signs using actual compatible R2 charts along the retained
ascending ambient arc and the two retained parameter arcs. -/
theorem original_pasted_upper_seam_opposite_of_r2_coverage
    {G₀ : ActualGerms C false} {G₁ : ActualGerms C true}
    {N₀ : ActualCorner C false G₀} {N₁ : ActualCorner C true G₁}
    (Q : CornerPair N₀ N₁) (Tubes : OriginalTubes Q.rooms) (H : Plane → T.N i 7)
    (hH : FourPatchCollar Q Tubes H)
    (hRa : ascCurve C '' trim 0 ⊆ ball (0 : ℂ) Q.rooms.ra)
    (Aa : letI := (T.Nsmooth i 7).charts; DiskAdmission (sheetRead (B.a j) χa) Q.rooms.ra)
    (A₀ : letI := (T.Nsmooth i 7).charts; OriginalHitAdmission O C false G₀.chart)
    (A₁ : letI := (T.Nsmooth i 7).charts; OriginalHitAdmission O C true G₁.chart)
    (oX : letI := (T.Nsmooth i 7).charts; letI := (T.Nsmooth i 7).manifold;
      DifferentialGeometry.ManifoldOrientation JFour (T.N i 7) 4)
    (hCover : OriginalAscendingR2Coverage C M)
    (hDescCover : OriginalSourceR2Coverage C.descending (O.D k).source)
    (hAscCover : OriginalSourceR2Coverage C.ascending (O.A j).source)
    (hLabels : B.signs = O.signed) :
    ∃ (S : Plane → T.N i 7) (ν : ℝ → ℂ),
      (letI := (T.Nsmooth i 7).charts; letI := (T.Nsmooth i 7).manifold;
       PhysicalEdgeQuotientRead (B.a j) χa (ascCurve C) ν Tubes.ascending.chart H S true Q.η) ∧
      OriginalUpperSeamRead N₀ Q.rooms Tubes Q.left H ν ∧
      OriginalUpperSeamRead N₁ Q.rooms Tubes Q.right H ν ∧
      ∀ t₀ ∈ originalPureCornerOverlap false Q.η, ∀ t₁ ∈ originalPureCornerOverlap true Q.η,
        endpointRealSign (originalUpperSeamCoefficient N₀ Q.rooms Tubes Q.left H ν t₀) =
          -endpointRealSign (originalUpperSeamCoefficient N₁ Q.rooms Tubes Q.right H ν t₁) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  have hDesc := original_arc_source_sign_at_endpoints C.descending (O.D k).source
    A₀.desc A₁.desc hDescCover
  have hAsc := (original_arc_source_sign_at_endpoints C.ascending (O.A j).source
    A₁.asc A₀.asc hAscCover).symm
  have hSigns :
      endpointRealSign (realDet (A₀.descJacobian χd (descEndpoint C false))) *
      endpointRealSign (realDet (A₀.ascJacobian χa (ascEndpoint C false))) =
      endpointRealSign (realDet (A₁.descJacobian χd (descEndpoint C true))) *
      endpointRealSign (realDet (A₁.ascJacobian χa (ascEndpoint C true))) := by
    change endpointRealSign (realDet (fderiv ℝ (sourceTransition χd A₀.desc) (C.descending.curve 0))) *
      endpointRealSign (realDet (fderiv ℝ (sourceTransition χa A₀.asc) (C.ascending.curve (1-0)))) =
      endpointRealSign (realDet (fderiv ℝ (sourceTransition χd A₁.desc) (C.descending.curve (1-0)))) *
      endpointRealSign (realDet (fderiv ℝ (sourceTransition χa A₁.asc) (C.ascending.curve 0)))
    rw [sub_zero,hDesc,hAsc]
  obtain ⟨κ,h₀,h₁⟩ := original_endpoint_gauges_common_factor N₀ N₁
    A₀ A₁ oX hCover hLabels hSigns
  obtain ⟨S,ν,hEdge,hLeft,hRight⟩ := original_pasted_upper_seam_sign Q Tubes H hH hRa Aa
  exact ⟨S,ν,hEdge,hLeft,hRight,original_upper_pair_opposite_signs_of_endpoint_gauges
    Q Tubes H S ν oX κ h₀ h₁ hEdge hLeft hRight⟩

end Poincare4D.H3.OriginalNativeLens
