import ActualCutFaceSmoothStructure

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualSmoothCutCollars

section Transport
variable {E H X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace H Y]
  (e : X ≃ₜ Y)

/-- Explicit pullback of the actual endpoint charts to the literal cut face. -/
@[instance_reducible] def cutTransportChartedSpace : ChartedSpace H X where
  atlas := (fun c : OpenPartialHomeomorph Y H => e.transOpenPartialHomeomorph c) '' atlas H Y
  chartAt x := e.transOpenPartialHomeomorph (chartAt H (e x))
  mem_chart_source x := mem_chart_source H (e x)
  chart_mem_atlas x := ⟨chartAt H (e x),chart_mem_atlas H (e x),rfl⟩

variable (I : ModelWithCorners ℝ E H)

/-- All chart transitions are exactly original canonical level transitions. -/
theorem cutTransport_isManifold [IsManifold I ∞ Y] :
    let _ := cutTransportChartedSpace (H:=H) e
    IsManifold I ∞ X := by
  let _ := cutTransportChartedSpace (H:=H) e
  change IsManifold I ∞ X
  refine { compatible := ?_ }
  rintro _ _ ⟨c,hc,rfl⟩ ⟨d,hd,rfl⟩
  simpa only [Homeomorph.transOpenPartialHomeomorph_symm_trans] using
    (StructureGroupoid.compatible (contDiffGroupoid ∞ I) hc hd)

/-- The displayed literal identification is smooth in these explicit charts. -/
theorem cutTransport_to_smooth :
    let _ := cutTransportChartedSpace (H:=H) e
    ContMDiff I I ∞ e := by
  let _ := cutTransportChartedSpace (H:=H) e
  change ContMDiff I I ∞ e
  intro x
  apply contMDiffAt_iff.mpr
  refine ⟨e.continuous.continuousAt,?_⟩
  have hi := (contMDiffAt_iff.mp (contMDiff_id (I:=I) (n:=∞) (e x))).2
  have hc : (extChartAt I (e x) ∘ e ∘ (extChartAt I x).symm) =
      (extChartAt I (e x) ∘ id ∘ (extChartAt I (e x)).symm) := by
    funext z
    change I ((chartAt H (e x)) (e (e.symm ((chartAt H (e x)).symm (I.symm z))))) =
      I ((chartAt H (e x)) ((chartAt H (e x)).symm (I.symm z)))
    rw [e.apply_symm_apply]
  rw [hc]
  exact hi

/-- The inverse identification is smooth as well, so this is a transported
smooth structure, with compatibility proved rather than presumed. -/
theorem cutTransport_from_smooth :
    let _ := cutTransportChartedSpace (H:=H) e
    ContMDiff I I ∞ e.symm := by
  let _ := cutTransportChartedSpace (H:=H) e
  change ContMDiff I I ∞ e.symm
  intro y
  apply contMDiffAt_iff.mpr
  refine ⟨e.symm.continuous.continuousAt,?_⟩
  have hi := (contMDiffAt_iff.mp (contMDiff_id (I:=I) (n:=∞) y)).2
  convert hi using 1
  · funext z
    change I ((chartAt H (e (e.symm y))) (e (e.symm ((chartAt H y).symm (I.symm z))))) =
      I ((chartAt H y) ((chartAt H y).symm (I.symm z)))
    simp only [e.apply_symm_apply]

end Transport

open ProperCobordism OriginalCountableMorseDecomposition NativeComparisonTransport
open ActualCompactSlabCorners ActualRegularMiddleLevelBoundary

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- The lower literal cut face has the PROVED canonical actual level atlas,
transported by the explicit literal face/full-level identification. -/
@[reducible] def lowerFaceChartedSpace (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) :
    ChartedSpace (EuclideanHalfSpace 4) (lowerFace R n m) := by
  let _ := endpointLevelChartedSpace R n
  exact cutTransportChartedSpace (lowerFaceFullLevel R n m hab)

@[reducible] def upperFaceChartedSpace (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) :
    ChartedSpace (EuclideanHalfSpace 4) (upperFace R n m) := by
  let _ := endpointLevelChartedSpace R m
  exact cutTransportChartedSpace (upperFaceFullLevel R n m hab)

end Poincare4D.ActualSmoothCutCollars
