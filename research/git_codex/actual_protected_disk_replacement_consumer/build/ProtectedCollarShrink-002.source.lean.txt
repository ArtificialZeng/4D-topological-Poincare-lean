import BoundaryCleanStability

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualProtectedDiskReplacement
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open CollarFillingInsertion
open NormalTubeParallelTransversality ActualWhitneyCircle
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b}
  {C : WholeCollar O T Q S a b A} {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}

/-- A genuinely thinner compact whole-frontier collar inside the prescribed
open complex germ and the OLD protected collar. No new map is chosen here. -/
theorem shrink_protected_collar (B : ProtectedGenericDisk C F N)
    (V : Set ℂ) (hVo : IsOpen V) (hVf : planeCoordinates ⁻¹' frontier lens ⊆ V) :
    ∃ K : Set WholeWhitneyCollar.Plane,
      IsCompact K ∧ frontier lens ⊆ interior K ∧
      K ⊆ interior B.K ∩ (planeCoordinates.symm ⁻¹' V) ∧
      IsClosedEmbedding (fun z : K => C.map z.val) ∧
      closure (planeCoordinates ⁻¹' interior K) ⊆ V := by
  have hfront : IsCompact (frontier lens) :=
    isCompact_lens.of_isClosed_subset isClosed_frontier
      (fun z hz => isClosed_lens.closure_eq ▸ hz.1)
  have hU : IsOpen (interior B.K ∩ (planeCoordinates.symm ⁻¹' V)) :=
    isOpen_interior.inter (hVo.preimage planeCoordinates.symm.continuous)
  have hFU : frontier lens ⊆ interior B.K ∩ (planeCoordinates.symm ⁻¹' V) := by
    intro z hz
    refine ⟨B.frontier_K hz,hVf ?_⟩
    simpa only [mem_preimage,ContinuousLinearEquiv.apply_symm_apply] using hz
  obtain ⟨K,hK,hKclosed,hKf,hKU⟩ := exists_compact_closed_between hfront hU hFU
  have hKB : K ⊆ B.K := fun z hz => interior_subset (hKU hz).1
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc : Continuous (fun z : K => C.map z.val) :=
    B.embedded_K.continuous.comp (continuous_inclusion hKB)
  have hi : Injective (fun z : K => C.map z.val) := by
    intro x y h
    have hh := B.embedded_K.injective (show C.map (⟨x.val,hKB x.property⟩ : B.K).val =
      C.map (⟨y.val,hKB y.property⟩ : B.K).val from h)
    exact Subtype.ext (congrArg (fun z : B.K => z.val) hh)
  refine ⟨K,hK,hKf,hKU,hc.isClosedEmbedding hi,?_⟩
  have hcl : closure (planeCoordinates ⁻¹' interior K) ⊆ planeCoordinates ⁻¹' K :=
    closure_minimal (preimage_mono interior_subset) (hKclosed.preimage planeCoordinates.continuous)
  intro z hz
  have h := (hKU (hcl hz)).2
  simpa only [mem_preimage,ContinuousLinearEquiv.symm_apply_apply] using h

end Poincare4D.ActualProtectedDiskReplacement
#print axioms Poincare4D.ActualProtectedDiskReplacement.shrink_protected_collar
