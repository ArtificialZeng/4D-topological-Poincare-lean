import I3CSeparateBoundaryArcs
import I3CAnchoredBoundaryExtension
import I3CRelativeArcNative

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open I3SmoothMiddle I3UpperSide
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
variable {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
  {N : NeatFrontier U X} {A : Presentation X}

abbrev boundaryBaseModel :=
  (𝓘(ℝ, Euclidean4)).transContinuousLinearEquiv fourCoordinates

instance : boundaryBaseModel.Boundaryless where
  range_eq_univ := by
    rw [boundaryBaseModel, ModelWithCorners.transContinuousLinearEquiv_range,
      ModelWithCorners.range_eq_univ, image_univ, fourCoordinates.surjective.range_eq]

instance : IsManifold boundaryBaseModel ∞ P := by
  dsimp [boundaryBaseModel]
  infer_instance

theorem boundary_base_projection_smooth :
    ContMDiff nativeModel boundaryBaseModel ∞ (haPi U) := by
  simpa only [boundaryBaseModel,ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_right]
    using (haPi_smooth (U := U))

/-- Smooth compact projected arc reads of the actual lower and regularized
upper edges. Enlarging the obstacles by projection permits horizontal
avoidance and works simultaneously for either physical side. -/
def AnchoredCollarBatch.projectedBoundaryRead (F : AnchoredCollarBatch R m b N A)
    (e : Fin A.count × Bool) : ℝ → P :=
  if e.2 then haPi U ∘ (F.admitted e.1).upper.real_read
  else haPi U ∘ (F.raw e.1).E.improved.real_read

theorem AnchoredCollarBatch.projectedBoundaryRead_smooth (F : AnchoredCollarBatch R m b N A)
    (e : Fin A.count × Bool) :
    ContMDiffOn 𝓘(ℝ) boundaryBaseModel ∞ (F.projectedBoundaryRead e) (Icc 0 1) := by
  rcases e with ⟨i,t⟩
  cases t
  · exact boundary_base_projection_smooth.comp_contMDiffOn
      ((F.raw i).E.improved.real_read_smooth.mono (F.raw i).T.lowerOpenInterval_contains)
  · exact (boundary_base_projection_smooth.comp (F.admitted i).upper.smooth).contMDiffOn

def AnchoredCollarBatch.projectedBoundaries (F : AnchoredCollarBatch R m b N A) : Set P :=
  ⋃ e : Fin A.count × Bool, F.projectedBoundaryRead e '' Icc 0 1

theorem AnchoredCollarBatch.projectedBoundaries_compact (F : AnchoredCollarBatch R m b N A) :
    IsCompact F.projectedBoundaries :=
  isCompact_iUnion fun e => isCompact_Icc.image_of_continuousOn
    (F.projectedBoundaryRead_smooth e).continuousOn

theorem AnchoredCollarBatch.image_projects_into_obstacles
    (F : AnchoredCollarBatch R m b N A) (i : Fin A.count) :
    MapsTo (haPi U) (F.entry i).image F.projectedBoundaries := by
  intro w hw
  change w ∈ (F.admitted i).diskTwo.seed '' sphere 0 1 at hw
  rw [F.boundary_eq_arc_union] at hw
  rcases hw with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · apply mem_iUnion.mpr
    refine ⟨(i,false),t.val,t.property,?_⟩
    exact congrArg (haPi U) ((F.raw i).E.improved.real_read_path t)
  · apply mem_iUnion.mpr
    refine ⟨(i,true),t.val,t.property,?_⟩
    exact congrArg (haPi U) ((F.admitted i).upper.real_path t)

/-- The actual projected obstacle set is nowhere dense, as a consequence
of the relative chart induction applied to a constant periodic read. -/
theorem AnchoredCollarBatch.projectedBoundaries_dense_compl (F : AnchoredCollarBatch R m b N A) :
    Dense F.projectedBoundariesᶜ := by
  classical
  let e := Fintype.equivFin (Fin A.count × Bool)
  rw [dense_iff_inter_open]
  intro V hV hne
  obtain ⟨x,hx⟩ := hne
  obtain ⟨O,hO,hDiag,hControl⟩ := compact_clear_diagonal
    (C := {x}) (B := Vᶜ) isCompact_singleton hV.isClosed_compl
    (by simpa using hx)
  obtain ⟨g,_,_,hC,_,hAvoid⟩ :=
    avoid_compact_native_arc_rel_tips (n := 4) (I := boundaryBaseModel) (by decide)
      (γ := fun _ : ℝ => x) contMDiff_const (fun _ => rfl)
      (S := {0}) (A := univ) isCompact_singleton isOpen_univ
      (fun _ => Iff.rfl) (fun j => F.projectedBoundaryRead (e.symm j)) (fun _ => Icc 0 1)
      (fun _ => isCompact_Icc) (fun j => F.projectedBoundaryRead_smooth (e.symm j))
      (fun _ _ h => (h (mem_univ _)).elim) hO hDiag
  have hgV : g 0 ∈ V := by
    simpa using hControl x (g 0) (mem_singleton x) (hC 0)
  have hgC : g 0 ∉ F.projectedBoundaries := by
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    have hdisj := disjoint_left.mp (hAvoid (e j))
    exact hdisj ⟨0,mem_singleton _,rfl⟩ (by simpa using hj)
  exact ⟨g 0,hgV,hgC⟩

end Poincare4D.H1.Handle.I3C
