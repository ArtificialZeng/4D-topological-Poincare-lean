import ActualOriginalFiniteTubeGeometry
import ActualContinuousNormalFrames

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.OriginalSmoothSphereTubes
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport ProperMorseHandleAttachment ProperMorseHandleCharts
open OriginalCountableMorseDecomposition CountableMorseSupplier RegularMorseSphereLevels
open RefinedHandleCollars ActualMorseLevelSpheres ActualMorseSphereNormalFraming
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary ActualSmoothMorseNormalProducts

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Actual continuous representatives and a basis in the literal normal
tangent quotient. This does NOT assert a built normal quotient bundle or
extension of a Whitney boundary framing across a disk. -/
structure ContinuousNormalFrame {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    (e : CellBoundary 3 → X) where
  injective_derivative : ∀u, Injective (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) e u)
  vector : (u : CellBoundary 3) → Fin 2 → TangentSpace (𝓡∂ 4) (e u)
  continuous_vector : ∀i, Continuous (fun u =>
    (⟨e u,vector u i⟩ : TangentBundle (𝓡∂ 4) X))
  basis : ∀u, Module.Basis (Fin 2) ℝ
    (TangentSpace (𝓡∂ 4) (e u) ⧸ (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) e u).range)
  basis_eq : ∀u i, basis u i=Submodule.Quotient.mk (vector u i)

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {c : ℝ}

/-- All smooth maps and continuous normal representatives use ONE atlas. -/
def HasFramedBeltTube (D : MorseChart 5 2 two_le_five c fiveModel g) : Prop :=
  ∃cs : ChartedSpace (EuclideanHalfSpace 4) (BeltLevel D),
    let _ := cs
    ∃hm : IsManifold (𝓡∂ 4) ∞ (BeltLevel D),
      let _ := hm
      ContMDiff NormalProductModel (𝓡∂ 4) ∞
        (fun w : NormalSphereProduct (handleRadius D) => beltTubeMap D w) ∧
      ContMDiff (𝓡∂ 4) NormalProductModel ∞ (beltTubeInverseOnOpen U g D) ∧
      IsOpenEmbedding (beltTubeMap D) ∧
      ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (fun v : CellBoundary 3 => beltSphereAt D v) ∧
      IsClosedEmbedding (beltSphereAt D) ∧ Nonempty (ContinuousNormalFrame (beltSphereAt D))

def HasFramedAttachingTube (D : MorseChart 5 3 three_le_five c fiveModel g) : Prop :=
  ∃cs : ChartedSpace (EuclideanHalfSpace 4) (AttachingLevel D),
    let _ := cs
    ∃hm : IsManifold (𝓡∂ 4) ∞ (AttachingLevel D),
      let _ := hm
      ContMDiff NormalProductModel (𝓡∂ 4) ∞
        (fun w : NormalSphereProduct (handleRadius D) => attachingTubeMap D w) ∧
      ContMDiff (𝓡∂ 4) NormalProductModel ∞ (attachingTubeInverseOnOpen U g D) ∧
      IsOpenEmbedding (attachingTubeMap D) ∧
      ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (fun v : CellBoundary 3 => attachingSphereAt D v) ∧
      IsClosedEmbedding (attachingSphereAt D) ∧ Nonempty (ContinuousNormalFrame (attachingSphereAt D))

def HasActualFramedSphereTubes {k : ℕ} {hk : k ≤ 5}
    (D : MorseChart 5 k hk c fiveModel g) : Prop :=
  (∀h : k=2, HasFramedBeltTube (indexTwoChart D h)) ∧
  (∀h : k=3, HasFramedAttachingTube (indexThreeChart D h))

section Producers
variable [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {f₀ : P → ℝ} {f₁ : U → ℝ} {k : ℕ} {hk : k ≤ 5}

/-- The actual original chart supplies its true frame through its real
diffeomorphism; no desired normal vectors, rank or quotient isomorphism input. -/
theorem actual_framed_sphere_tubes_of_regular
    (A : OriginalMorseData U g f₀ f₁) (D : MorseChart 5 k hk c fiveModel g)
    (hu : RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) (c+(handleRadius D)^2/2))
    (hl : RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) (c-handleHeight D)) :
    HasActualFramedSphereTubes D := by
  rw [←ActualIsolatedCriticalValueGap.original_bottom_restriction_eq A,
    ←ActualIsolatedCriticalValueGap.original_top_restriction_eq A] at hu hl
  constructor
  · intro h
    subst k
    change HasFramedBeltTube D
    let hi := fun w : FullLevel U g (c+(handleRadius D)^2/2) =>
      fun _ : nativeModel.IsInteriorPoint w.val => hu.1 w.val w.property
    let cs := actualFullLevelSmoothChartedSpace U g A.smooth _ hi hu.2.1 hu.2.2
    let _ := cs
    let hm := actualFullLevel_isManifold U g A.smooth _ hi hu.2.1 hu.2.2
    let _ := hm
    let F : ContinuousNormalFrame (beltSphereAt D) := {
      injective_derivative := actualBeltSphere_derivative_injective U g A.smooth D hi hu.2.1 hu.2.2
      vector := actualBeltNormalVector U g A.smooth D hi hu.2.1 hu.2.2
      continuous_vector := actualBeltNormalVectors_continuous U g A.smooth D hi hu.2.1 hu.2.2
      basis := actualBeltNormalBasis U g A.smooth D hi hu.2.1 hu.2.2
      basis_eq := actualBeltNormalBasis_apply U g A.smooth D hi hu.2.1 hu.2.2 }
    exact ⟨cs,hm,actual_indexTwo_beltTube_smooth U g A.smooth D hi hu.2.1 hu.2.2,
      actual_indexTwo_beltTubeInverse_smooth U g A.smooth D hi hu.2.1 hu.2.2,
      beltTube_openEmbedding D,actual_indexTwo_beltSphere_smooth U g A.smooth D hi hu.2.1 hu.2.2,
      isClosedEmbedding_beltSphereAt D,⟨F⟩⟩
  · intro h
    subst k
    change HasFramedAttachingTube D
    let hi := fun w : FullLevel U g (c-handleHeight D) =>
      fun _ : nativeModel.IsInteriorPoint w.val => hl.1 w.val w.property
    let cs := actualFullLevelSmoothChartedSpace U g A.smooth _ hi hl.2.1 hl.2.2
    let _ := cs
    let hm := actualFullLevel_isManifold U g A.smooth _ hi hl.2.1 hl.2.2
    let _ := hm
    let F : ContinuousNormalFrame (attachingSphereAt D) := {
      injective_derivative := actualAttachingSphere_derivative_injective U g A.smooth D hi hl.2.1 hl.2.2
      vector := actualAttachingNormalVector U g A.smooth D hi hl.2.1 hl.2.2
      continuous_vector := actualAttachingNormalVectors_continuous U g A.smooth D hi hl.2.1 hl.2.2
      basis := actualAttachingNormalBasis U g A.smooth D hi hl.2.1 hl.2.2
      basis_eq := actualAttachingNormalBasis_apply U g A.smooth D hi hl.2.1 hl.2.2 }
    exact ⟨cs,hm,actual_indexThree_attachingTube_smooth U g A.smooth D hi hl.2.1 hl.2.2,
      actual_indexThree_attachingTubeInverse_smooth U g A.smooth D hi hl.2.1 hl.2.2,
      attachingTube_openEmbedding D,
      actual_indexThree_attachingSphere_smooth U g A.smooth D hi hl.2.1 hl.2.2,
      isClosedEmbedding_attachingSphereAt D,⟨F⟩⟩

theorem refined_original_actual_framed_tubes (R : OriginalRealization U) (n : ℕ) (q) :
    HasActualFramedSphereTubes
      (((refinedOriginalRealization R).inputs.family n).interior.D q) := by
  have h := refinedOriginalRealization_actual_levels_regular R n q
  exact actual_framed_sphere_tubes_of_regular R.data _ h.1 h.2
end Producers

/-- Original inputs to ONE actual realization carrying the genuine finite
smooth tube geometry and continuous representatives of actual normal bases.
No external regularity or desired frame is supplied. -/
theorem exists_original_realization_with_continuous_normal_frames
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
      ∃hc : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M),
        let : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M) := hc
        ∃U : Opens ({p}ᶜ : Set M), ∃R : OriginalRealization U,
          ∀n, HasActualStageSeparation R n ∧
            ∀q : {x : CappedCylinder (U:Set ({p}ᶜ:Set M)) |
              R.function x∈Icc (R.inputs.buffer n) (R.inputs.level (n+1)) ∧
                IsCriticalPointAt nativeModel R.function x},
              HasActualFramedSphereTubes ((R.inputs.family n).interior.D q) ∧
              Nonempty (ActualHandleCollars ((R.inputs.family n).interior.D q)) := by
  obtain ⟨c,hc,U,⟨R⟩⟩ := exists_original_countable_morse_decomposition h p
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
  let : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M) := hc
  refine ⟨c,hc,U,refinedOriginalRealization R,?_⟩
  intro n
  exact ⟨actual_stage_separation _ n,fun q =>
    ⟨refined_original_actual_framed_tubes R n q,
      actual_refined_realization_has_handle_collars R n q⟩⟩

end Poincare4D.OriginalSmoothSphereTubes
