import SmoothCoordinatesMain

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Bundle Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSmoothNormalTrivialization
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open ActualSmoothNormalQuotientBundle ActualSmoothNormalFrameApproximation
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ→X} {hd : ContMDiff IPlane JFour ∞ d} {S : Set ℂ}

/-- A genuine global Trivialization on the PRE-EXISTING canonical quotient topology. -/
def globalTrivialization (B : SmoothNormalCoordinateData d hd S) :
    Trivialization ℂ (π ℂ (NormalFiber d (B.room.omega : Set ℂ))) := by
  letI : ChartedSpace ℂ (B.room.omega : Set ℂ) := openRoomChartedSpace B.room.omega
  letI := normalFiberBundle hd (B.room.omega : Set ℂ) B.charts
  letI := normalVectorBundle hd (B.room.omega : Set ℂ) B.charts
  letI := quotient_contMDiffVectorBundle hd B.room.omega B.charts
  let h : NormalTotal d (B.room.omega : Set ℂ) ≃ₜ ↥(B.room.omega : Set ℂ) × ℂ := {
    toFun := basisForward B.basis
    invFun := basisInverse B.basis
    left_inv := basisInverse_forward B.basis
    right_inv := basisForward_inverse B.basis
    continuous_toFun := B.smooth.1.continuous
    continuous_invFun := B.smooth.2.continuous }
  exact {
    toOpenPartialHomeomorph := h.toOpenPartialHomeomorph
    baseSet := univ
    open_baseSet := isOpen_univ
    source_eq := by simp
    target_eq := by simp
    proj_toFun := fun _ _=>rfl }

@[simp] theorem globalTrivialization_baseSet (B : SmoothNormalCoordinateData d hd S) :
    (globalTrivialization B).baseSet=univ := rfl

theorem globalTrivialization_linear (B : SmoothNormalCoordinateData d hd S) :
    (globalTrivialization B).IsLinear ℝ := by
  constructor
  intro z _
  change IsLinearMap ℝ (fun q=>basisCoordinate (B.basis z) q)
  exact (basisCoordinate (B.basis z)).toLinearMap.isLinear

def globalTrivializationSmooth (B : SmoothNormalCoordinateData d hd S)
    (e : Trivialization ℂ (π ℂ (NormalFiber d (B.room.omega : Set ℂ)))) : Prop :=
  letI : ChartedSpace ℂ (B.room.omega : Set ℂ) := openRoomChartedSpace B.room.omega
  letI := normalFiberBundle hd (B.room.omega : Set ℂ) B.charts
  letI := normalVectorBundle hd (B.room.omega : Set ℂ) B.charts
  letI := quotient_contMDiffVectorBundle hd B.room.omega B.charts
  ContMDiff (IPlane.prod IPlane) (IPlane.prod IPlane) ∞ e ∧
    ContMDiff (IPlane.prod IPlane) (IPlane.prod IPlane) ∞ e.toOpenPartialHomeomorph.symm

theorem globalTrivialization_smooth (B : SmoothNormalCoordinateData d hd S) :
    globalTrivializationSmooth B (globalTrivialization B) := B.smooth

@[simp] theorem globalTrivialization_apply (B : SmoothNormalCoordinateData d hd S)
    (p : NormalTotal d (B.room.omega : Set ℂ)) :
    globalTrivialization B p=(p.proj,basisCoordinate (B.basis p.proj) p.2) := rfl

@[simp] theorem globalTrivialization_symm_apply (B : SmoothNormalCoordinateData d hd S)
    (p : ↥(B.room.omega : Set ℂ) × ℂ) :
    (globalTrivialization B).toOpenPartialHomeomorph.symm p=
      (⟨p.1,(basisCoordinate (B.basis p.1)).symm p.2⟩ : NormalTotal d (B.room.omega : Set ℂ)) := rfl

/-- Expanded ORIGINAL raw consumer, returning the actual global linear smooth trivialization. -/
theorem exact_raw_global_smooth_trivialization_consumer
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (hS : IsCompact S) [ContractibleSpace S]
    (himm : ∀ z∈S,Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z∈S,JFour.IsInteriorPoint (d z)) :
    ∃ B : SmoothNormalCoordinateData d hd S,
      ∃ e : Trivialization ℂ (π ℂ (NormalFiber d (B.room.omega : Set ℂ))),
        e.baseSet=univ ∧ e.IsLinear ℝ ∧ globalTrivializationSmooth B e := by
  obtain ⟨B⟩ := actualSmoothNormalCoordinatesTarget_holds X d hd S hS himm hint
  exact ⟨B,globalTrivialization B,rfl,globalTrivialization_linear B,globalTrivialization_smooth B⟩

end Poincare4D.ActualSmoothNormalTrivialization
