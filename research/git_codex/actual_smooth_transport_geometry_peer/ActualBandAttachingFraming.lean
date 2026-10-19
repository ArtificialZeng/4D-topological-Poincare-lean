import DiffeomorphismTubeTransport

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.FramedSphereTransport
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts ActualMorseSphereNormalFraming
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport OriginalSmoothSphereTubes

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {a b : ℝ}
  {R : RegularBand U g a b} {c : ℝ}
  (D : MorseChart 5 3 three_le_five c fiveModel g)
  (hs : c-handleHeight D∈Icc a b)

/-- Existing original attaching frame instantiated in exactly the canonical band
atlas, without rechoosing a sphere, tube, derivative, or normal vectors. -/
def bandAttachingSourceFrame :
    let _ := bandLevelChartedSpace R hg (c-handleHeight D) hs
    let _ : IsManifold (𝓡∂ 4) ∞ (AttachingLevel D) := actualFullLevel_isManifold U g hg _
      (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs)
    ContinuousNormalFrame (fun v : CellBoundary 3=>attachingSphereAt D v) := by
  let _ := bandLevelChartedSpace R hg (c-handleHeight D) hs
  let _ : IsManifold (𝓡∂ 4) ∞ (AttachingLevel D) := actualFullLevel_isManifold U g hg _
    (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs)
  exact {
    injective_derivative := actualAttachingSphere_derivative_injective U g hg D
      (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs)
    vector := actualAttachingNormalVector U g hg D
      (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs)
    continuous_vector := actualAttachingNormalVectors_continuous U g hg D
      (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs)
    basis := actualAttachingNormalBasis U g hg D
      (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs)
    basis_eq := actualAttachingNormalBasis_apply U g hg D
      (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs) }

variable (B : SmoothTransportFamily U g hg a b R) (t : ℝ) (ht : t∈Icc a b)

/-- Actual original attaching sphere transported by the same produced band flow. -/
def bandAttachingSphere : CellBoundary 3→FullLevel U g t :=
  B.maps (c-handleHeight D) hs t ht ∘ (fun v : CellBoundary 3=>attachingSphereAt D v)

/-- Actual quotient basis and continuous vectors on the literal target
sphere; dF maps old vectors, never a desired target frame assumption. -/
def bandAttachingFrame :
    let _ := bandLevelChartedSpace R hg (c-handleHeight D) hs
    let _ := bandLevelChartedSpace R hg t ht
    let _ : IsManifold (𝓡∂ 4) ∞ (AttachingLevel D) := actualFullLevel_isManifold U g hg _
      (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs)
    let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
      (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
    ContinuousNormalFrame (bandAttachingSphere D hs B t ht) := by
  let _ := bandLevelChartedSpace R hg (c-handleHeight D) hs
  let _ := bandLevelChartedSpace R hg t ht
  let _ : IsManifold (𝓡∂ 4) ∞ (AttachingLevel D) := actualFullLevel_isManifold U g hg _
    (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs)
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
    (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
  exact transportContinuousNormalFrame (B.maps _ hs t ht)
    (fun v : CellBoundary 3=>attachingSphereAt D v)
    (actual_indexThree_attachingSphere_smooth U g hg D
      (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs))
    (bandAttachingSourceFrame D hs)

theorem bandAttachingSphere_smooth :
    let _ := bandLevelChartedSpace R hg t ht
    ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (bandAttachingSphere D hs B t ht) := by
  let _ := bandLevelChartedSpace R hg (c-handleHeight D) hs
  let _ := bandLevelChartedSpace R hg t ht
  exact (B.maps _ hs t ht).contMDiff.comp (actual_indexThree_attachingSphere_smooth U g hg D
    (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs))

theorem bandAttachingSphere_closedEmbedding [T2Space P] :
    IsClosedEmbedding (bandAttachingSphere D hs B t ht) := by
  let _ := bandLevelChartedSpace R hg (c-handleHeight D) hs
  let _ := bandLevelChartedSpace R hg t ht
  exact (B.maps _ hs t ht).toHomeomorph.isClosedEmbedding.comp (isClosedEmbedding_attachingSphereAt D)

/-- Explicit target representatives are the real derivative of the actual
band diffeomorphism on the already proved original dT(e_i,0) vectors. -/
theorem bandAttachingFrame_vector (u : CellBoundary 3) (i : Fin 2) :
    let _ := bandLevelChartedSpace R hg (c-handleHeight D) hs
    let _ := bandLevelChartedSpace R hg t ht
    let _ : IsManifold (𝓡∂ 4) ∞ (AttachingLevel D) := actualFullLevel_isManifold U g hg _
      (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs)
    let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
      (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
    (bandAttachingFrame D hs B t ht).vector u i=
      mfderiv (𝓡∂ 4) (𝓡∂ 4) (B.maps _ hs t ht) (attachingSphereAt D u)
        (actualAttachingNormalVector U g hg D
          (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs) u i) := rfl

/-- Explicit BASIS representatives in the ACTUAL target derivative quotient. -/
theorem bandAttachingFrame_basis (u : CellBoundary 3) (i : Fin 2) :
    let _ := bandLevelChartedSpace R hg (c-handleHeight D) hs
    let _ := bandLevelChartedSpace R hg t ht
    let _ : IsManifold (𝓡∂ 4) ∞ (AttachingLevel D) := actualFullLevel_isManifold U g hg _
      (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs)
    let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
      (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
    (bandAttachingFrame D hs B t ht).basis u i=
      Submodule.Quotient.mk
        (mfderiv (𝓡∂ 4) (𝓡∂ 4) (B.maps _ hs t ht) (attachingSphereAt D u)
          (actualAttachingNormalVector U g hg D
            (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs) u i)) := by
  let _ := bandLevelChartedSpace R hg (c-handleHeight D) hs
  let _ := bandLevelChartedSpace R hg t ht
  let _ : IsManifold (𝓡∂ 4) ∞ (AttachingLevel D) := actualFullLevel_isManifold U g hg _
    (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs)
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
    (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
  exact (bandAttachingFrame D hs B t ht).basis_eq u i

end Poincare4D.FramedSphereTransport
