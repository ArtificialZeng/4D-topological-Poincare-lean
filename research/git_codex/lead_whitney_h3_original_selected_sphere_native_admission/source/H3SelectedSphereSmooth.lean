import H3SelectedSphereNative
import H3MiddleDiskAdmission

noncomputable section
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
open Poincare4D.ManifoldRelativeImmersion (IPlane JFour)
open Poincare4D.ActualFixedSheetTransverseStep (SphereModel)
open Poincare4D.Section10Skeleton (Sphere2)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.H3.OriginalSheetPair (NativeChart)
open Poincare4D.H3.OriginalMiddleEdge (DiskAdmission)

namespace Poincare4D.H3.OriginalImmersedLens

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ}

local notation "middleIntoFirst" => (originalMiddleIntoFirst (T := T) (i := i))
local notation "firstIntoSeventh" => (originalFirstIntoSeventh (T := T) (i := i))

attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace

/-- The frozen smooth four-piece supplies the ambient W read of the inclusion.
Its target here is W, with the original five-dimensional model. -/
theorem original_first_into_seventh_ambient_smooth :
    let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 1) := (T.Nsmooth i 1).charts
    ContMDiff JFour NativeComparisonTransport.nativeModel ∞
      (fun x : T.N i 1 => (firstIntoSeventh x).val) :=
  (T.Nsmooth i 1).inclusion_smooth

/-- An admitted original disk gives native sphere germs at its literal
preimages. The native chart is used in the forward direction. -/
theorem native_sheet_smoothAt_of_diskAdmission {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] {f : Sphere2 → X} (χ : NativeChart)
    {r : ℝ} (A : DiskAdmission (f ∘ χ.e.symm) r) {s : Sphere2} (hs : s ∈ χ.e.source)
    (hz : χ.e s ∈ closedBall (0 : ℂ) r) : ContMDiffAt SphereModel JFour ∞ f s := by
  obtain ⟨O,hO,hDisk,hSmooth⟩ := A.smooth_near
  have hχ := χ.e.contMDiffOn.contMDiffAt (χ.e.open_source.mem_nhds hs)
  have hread := hSmooth.contMDiffAt (hO.mem_nhds (hDisk hz))
  apply (hread.comp s hχ).congr_of_eventuallyEq
  filter_upwards [χ.e.open_source.mem_nhds hs] with x hx
  change f x = f (χ.e.symm (χ.e x))
  exact congrArg f (χ.e.left_inv hx).symm

/-- Open sphere domain of an admitted native disk, with its original sheet read. -/
theorem native_sheet_smoothOn_admitted_open_disk {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] {f : Sphere2 → X} (χ : NativeChart)
    {r : ℝ} (A : DiskAdmission (f ∘ χ.e.symm) r) :
    let S := χ.e.source ∩ χ.e ⁻¹' ball (0 : ℂ) r
    IsOpen S ∧ ContMDiffOn SphereModel JFour ∞ f S :=
  ⟨χ.e.contMDiffOn.continuousOn.isOpen_inter_preimage χ.e.open_source isOpen_ball,
    fun _ hs => (native_sheet_smoothAt_of_diskAdmission χ A hs.1
      (ball_subset_closedBall hs.2)).contMDiffWithinAt⟩

/-- Smoothness sufficient for the frozen producer, expressed along its fixed
factorization and only at the points hit by the original maps. -/
structure OriginalSelectedFactorGerms (B : BSystem T i) (k : Fin (Bc.raw.Bhandles i).three)
    (j : Fin (Bc.raw.Bhandles i).two) : Prop where
  asc : letI := (Bc.raw.Bhandles i).smooth.charts
    ContMDiff SphereModel JFour ∞ ((Bc.raw.Bhandles i).ascending j : Sphere2 → _)
  desc : letI := (Bc.raw.Bhandles i).smooth.charts
    ContMDiff SphereModel JFour ∞ ((Bc.raw.Bhandles i).descending k : Sphere2 → _)
  middle_into_first : letI := (Bc.raw.Bhandles i).smooth.charts; letI := (T.Nsmooth i 1).charts
    ∀ s, ContMDiffAt JFour JFour ∞ middleIntoFirst ((Bc.raw.Bhandles i).ascending j s) ∧
      ContMDiffAt JFour JFour ∞ middleIntoFirst ((Bc.raw.Bhandles i).descending k s)
  casson_at_one : letI := (T.Nsmooth i 1).charts
    ∀ s, ContMDiffAt JFour JFour ∞ (originalCassonOnFirst B 1)
      (middleIntoFirst ((Bc.raw.Bhandles i).descending k s))
  first_into_seventh : letI := (T.Nsmooth i 1).charts; letI := (T.Nsmooth i 7).charts
    ∀ s, ContMDiffAt JFour JFour ∞ firstIntoSeventh
        (middleIntoFirst ((Bc.raw.Bhandles i).ascending j s)) ∧
      ContMDiffAt JFour JFour ∞ firstIntoSeventh
        (originalCassonOnFirst B 1 (middleIntoFirst ((Bc.raw.Bhandles i).descending k s)))

theorem selectedSphereAdmission_of_native_germs (B : BSystem T i)
    (k : Fin (Bc.raw.Bhandles i).three) (j : Fin (Bc.raw.Bhandles i).two)
    (hSmooth : letI := (T.Nsmooth i 7).charts
      ∀ b s, ContMDiffAt SphereModel JFour ∞ (selectedOriginalSheet B k j b) s) :
    SelectedSphereAdmission B k j :=
  ⟨fun b s => hSmooth b s, original_selected_spheres_interior B k j⟩

theorem selectedSphereAdmission_of_fixed_factor_germs
    {B : BSystem T i} {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
    (G : OriginalSelectedFactorGerms B k j) : SelectedSphereAdmission B k j := by
  let : ChartedSpace (EuclideanHalfSpace 4) (Bc.raw.Bhandles i).middle :=
    (Bc.raw.Bhandles i).smooth.charts
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 1) := (T.Nsmooth i 1).charts
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  apply selectedSphereAdmission_of_native_germs B k j
  intro b s
  cases b
  · change ContMDiffAt SphereModel JFour ∞ (B.d k : Sphere2 → T.N i 7) s
    rw [original_descending_eq B k]
    exact (G.first_into_seventh s).2.comp s
      ((G.casson_at_one s).comp s ((G.middle_into_first s).2.comp s (G.desc s)))
  · change ContMDiffAt SphereModel JFour ∞ (B.a j : Sphere2 → T.N i 7) s
    rw [original_ascending_eq B j]
    exact (G.first_into_seventh s).1.comp s ((G.middle_into_first s).1.comp s (G.asc s))

end Poincare4D.H3.OriginalImmersedLens
