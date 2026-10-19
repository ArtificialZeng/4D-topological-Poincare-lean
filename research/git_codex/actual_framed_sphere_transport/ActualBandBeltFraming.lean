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
  (D : MorseChart 5 2 two_le_five c fiveModel g)
  (hs : c+(handleRadius D)^2/2∈Icc a b)

/-- Existing original belt frame instantiated in exactly the canonical band
atlas, without rechoosing a sphere, tube, derivative, or normal vectors. -/
def bandBeltSourceFrame :
    let _ := bandLevelChartedSpace R hg (c+(handleRadius D)^2/2) hs
    let _ : IsManifold (𝓡∂ 4) ∞ (BeltLevel D) := actualFullLevel_isManifold U g hg _
      (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs)
    ContinuousNormalFrame (fun v : CellBoundary 3=>beltSphereAt D v) := by
  let _ := bandLevelChartedSpace R hg (c+(handleRadius D)^2/2) hs
  let _ : IsManifold (𝓡∂ 4) ∞ (BeltLevel D) := actualFullLevel_isManifold U g hg _
    (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs)
  exact {
    injective_derivative := actualBeltSphere_derivative_injective U g hg D
      (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs)
    vector := actualBeltNormalVector U g hg D
      (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs)
    continuous_vector := actualBeltNormalVectors_continuous U g hg D
      (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs)
    basis := actualBeltNormalBasis U g hg D
      (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs)
    basis_eq := actualBeltNormalBasis_apply U g hg D
      (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs) }

variable (B : SmoothTransportFamily U g hg a b R) (t : ℝ) (ht : t∈Icc a b)

/-- Actual original belt sphere transported by the same produced band flow. -/
def bandBeltSphere : CellBoundary 3→FullLevel U g t :=
  B.maps (c+(handleRadius D)^2/2) hs t ht ∘ (fun v : CellBoundary 3=>beltSphereAt D v)

/-- Actual quotient basis and continuous vectors on the literal target
sphere; dF maps old vectors, never a desired target frame assumption. -/
def bandBeltFrame :
    let _ := bandLevelChartedSpace R hg (c+(handleRadius D)^2/2) hs
    let _ := bandLevelChartedSpace R hg t ht
    let _ : IsManifold (𝓡∂ 4) ∞ (BeltLevel D) := actualFullLevel_isManifold U g hg _
      (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs)
    let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
      (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
    ContinuousNormalFrame (bandBeltSphere D hs B t ht) := by
  let _ := bandLevelChartedSpace R hg (c+(handleRadius D)^2/2) hs
  let _ := bandLevelChartedSpace R hg t ht
  let _ : IsManifold (𝓡∂ 4) ∞ (BeltLevel D) := actualFullLevel_isManifold U g hg _
    (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs)
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
    (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
  exact transportContinuousNormalFrame (B.maps _ hs t ht)
    (fun v : CellBoundary 3=>beltSphereAt D v)
    (actual_indexTwo_beltSphere_smooth U g hg D
      (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs))
    (bandBeltSourceFrame D hs)

theorem bandBeltSphere_smooth :
    let _ := bandLevelChartedSpace R hg t ht
    ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (bandBeltSphere D hs B t ht) := by
  let _ := bandLevelChartedSpace R hg (c+(handleRadius D)^2/2) hs
  let _ := bandLevelChartedSpace R hg t ht
  exact (B.maps _ hs t ht).contMDiff.comp (actual_indexTwo_beltSphere_smooth U g hg D
    (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs))

theorem bandBeltSphere_closedEmbedding [T2Space P] :
    IsClosedEmbedding (bandBeltSphere D hs B t ht) := by
  let _ := bandLevelChartedSpace R hg (c+(handleRadius D)^2/2) hs
  let _ := bandLevelChartedSpace R hg t ht
  exact (B.maps _ hs t ht).toHomeomorph.isClosedEmbedding.comp (isClosedEmbedding_beltSphereAt D)

/-- Explicit target representatives are the real derivative of the actual
band diffeomorphism on the already proved original dT(e_i,0) vectors. -/
theorem bandBeltFrame_vector (u : CellBoundary 3) (i : Fin 2) :
    let _ := bandLevelChartedSpace R hg (c+(handleRadius D)^2/2) hs
    let _ := bandLevelChartedSpace R hg t ht
    let _ : IsManifold (𝓡∂ 4) ∞ (BeltLevel D) := actualFullLevel_isManifold U g hg _
      (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs)
    let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
      (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
    (bandBeltFrame D hs B t ht).vector u i=
      mfderiv (𝓡∂ 4) (𝓡∂ 4) (B.maps _ hs t ht) (beltSphereAt D u)
        (actualBeltNormalVector U g hg D
          (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs) u i) := rfl

/-- Explicit BASIS representatives in the ACTUAL target derivative quotient. -/
theorem bandBeltFrame_basis (u : CellBoundary 3) (i : Fin 2) :
    let _ := bandLevelChartedSpace R hg (c+(handleRadius D)^2/2) hs
    let _ := bandLevelChartedSpace R hg t ht
    let _ : IsManifold (𝓡∂ 4) ∞ (BeltLevel D) := actualFullLevel_isManifold U g hg _
      (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs)
    let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
      (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
    (bandBeltFrame D hs B t ht).basis u i=
      Submodule.Quotient.mk
        (mfderiv (𝓡∂ 4) (𝓡∂ 4) (B.maps _ hs t ht) (beltSphereAt D u)
          (actualBeltNormalVector U g hg D
            (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs) u i)) := by
  let _ := bandLevelChartedSpace R hg (c+(handleRadius D)^2/2) hs
  let _ := bandLevelChartedSpace R hg t ht
  let _ : IsManifold (𝓡∂ 4) ∞ (BeltLevel D) := actualFullLevel_isManifold U g hg _
    (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs)
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
    (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
  exact (bandBeltFrame D hs B t ht).basis_eq u i

end Poincare4D.FramedSphereTransport
