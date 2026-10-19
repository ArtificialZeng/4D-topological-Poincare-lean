import RefinedRealizationHandleCollars
import NativeTubeDiffeomorphIdentities

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.OriginalSmoothSphereTubes
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport ProperMorseHandleAttachment
open ProperMorseHandleCharts CountableMorseSupplier OriginalCountableMorseDecomposition
open RegularMorseSphereLevels RefinedHandleCollars ActualMorseLevelSpheres
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ActualSmoothMorseNormalProducts

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {c : ℝ}

/-- Only reindex an actual chart along its true index equality. -/
def indexTwoChart {k : ℕ} {hk : k ≤ 5}
    (D : MorseChart 5 k hk c fiveModel g) (h : k = 2) :
    MorseChart 5 2 two_le_five c fiveModel g := by
  subst k
  exact D

def indexThreeChart {k : ℕ} {hk : k ≤ 5}
    (D : MorseChart 5 k hk c fiveModel g) (h : k = 3) :
    MorseChart 5 3 three_le_five c fiveModel g := by
  subst k
  exact D

theorem beltTube_openEmbedding
    (D : MorseChart 5 2 two_le_five c fiveModel g) :
    IsOpenEmbedding (beltTubeMap D) := by
  change IsOpenEmbedding
    ((Subtype.val : beltTubeSet D → BeltLevel D) ∘ beltTubeHomeomorph D)
  exact (isOpen_beltTubeSet D).isOpenEmbedding_subtypeVal.comp
    (beltTubeHomeomorph D).isOpenEmbedding

theorem attachingTube_openEmbedding
    (D : MorseChart 5 3 three_le_five c fiveModel g) :
    IsOpenEmbedding (attachingTubeMap D) := by
  change IsOpenEmbedding
    ((Subtype.val : attachingTubeSet D → AttachingLevel D) ∘ attachingTubeHomeomorph D)
  exact (isOpen_attachingTubeSet D).isOpenEmbedding_subtypeVal.comp
    (attachingTubeHomeomorph D).isOpenEmbedding

/-- Real original maps on one genuine smooth four-dimensional full level. -/
def HasSmoothBeltTube (D : MorseChart 5 2 two_le_five c fiveModel g) : Prop :=
  ∃cs : ChartedSpace (EuclideanHalfSpace 4) (BeltLevel D),
    let _ := cs
    IsManifold (𝓡∂ 4) ∞ (BeltLevel D) ∧
    ContMDiff NormalProductModel (𝓡∂ 4) ∞
      (fun w : NormalSphereProduct (handleRadius D) => beltTubeMap D w) ∧
    ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞
      (fun v : CellBoundary 3 => beltSphereAt D v) ∧
    IsOpenEmbedding (beltTubeMap D) ∧ IsClosedEmbedding (beltSphereAt D) ∧
    ContMDiff (𝓡∂ 4) NormalProductModel ∞ (beltTubeInverseOnOpen U g D)

def HasSmoothAttachingTube (D : MorseChart 5 3 three_le_five c fiveModel g) : Prop :=
  ∃cs : ChartedSpace (EuclideanHalfSpace 4) (AttachingLevel D),
    let _ := cs
    IsManifold (𝓡∂ 4) ∞ (AttachingLevel D) ∧
    ContMDiff NormalProductModel (𝓡∂ 4) ∞
      (fun w : NormalSphereProduct (handleRadius D) => attachingTubeMap D w) ∧
    ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞
      (fun v : CellBoundary 3 => attachingSphereAt D v) ∧
    IsOpenEmbedding (attachingTubeMap D) ∧ IsClosedEmbedding (attachingSphereAt D) ∧
    ContMDiff (𝓡∂ 4) NormalProductModel ∞ (attachingTubeInverseOnOpen U g D)

/-- No index is altered: smoothness is required precisely at its actual value. -/
def HasActualSmoothSphereTubes {k : ℕ} {hk : k ≤ 5}
    (D : MorseChart 5 k hk c fiveModel g) : Prop :=
  (∀h : k = 2, HasSmoothBeltTube (indexTwoChart D h)) ∧
  (∀h : k = 3, HasSmoothAttachingTube (indexThreeChart D h))

section Producers
variable [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {f₀ : P → ℝ} {f₁ : U → ℝ} {k : ℕ} {hk : k ≤ 5}

/-- Use original end identities to eliminate the adapter's three independent
regularity inputs. The actual atlas and actual original maps are constructed. -/
theorem actual_smooth_sphere_tubes_of_regular
    (A : OriginalMorseData U g f₀ f₁) (D : MorseChart 5 k hk c fiveModel g)
    (hu : RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁)
      (c + (handleRadius D)^2/2))
    (hl : RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) (c-handleHeight D)) :
    HasActualSmoothSphereTubes D := by
  rw [←ActualIsolatedCriticalValueGap.original_bottom_restriction_eq A,
    ←ActualIsolatedCriticalValueGap.original_top_restriction_eq A] at hu hl
  constructor
  · intro h
    subst k
    change HasSmoothBeltTube D
    let hi := fun w : FullLevel U g (c+(handleRadius D)^2/2) =>
      fun _ : nativeModel.IsInteriorPoint w.val => hu.1 w.val w.property
    let cs := actualFullLevelSmoothChartedSpace U g A.smooth _ hi hu.2.1 hu.2.2
    refine ⟨cs, ?_, ?_, ?_, beltTube_openEmbedding D, isClosedEmbedding_beltSphereAt D, ?_⟩
    · exact actualFullLevel_isManifold U g A.smooth _ hi hu.2.1 hu.2.2
    · exact actual_indexTwo_beltTube_smooth U g A.smooth D hi hu.2.1 hu.2.2
    · exact actual_indexTwo_beltSphere_smooth U g A.smooth D hi hu.2.1 hu.2.2
    · exact actual_indexTwo_beltTubeInverse_smooth U g A.smooth D hi hu.2.1 hu.2.2
  · intro h
    subst k
    change HasSmoothAttachingTube D
    let hi := fun w : FullLevel U g (c-handleHeight D) =>
      fun _ : nativeModel.IsInteriorPoint w.val => hl.1 w.val w.property
    let cs := actualFullLevelSmoothChartedSpace U g A.smooth _ hi hl.2.1 hl.2.2
    refine ⟨cs, ?_, ?_, ?_, attachingTube_openEmbedding D,
      isClosedEmbedding_attachingSphereAt D, ?_⟩
    · exact actualFullLevel_isManifold U g A.smooth _ hi hl.2.1 hl.2.2
    · exact actual_indexThree_attachingTube_smooth U g A.smooth D hi hl.2.1 hl.2.2
    · exact actual_indexThree_attachingSphere_smooth U g A.smooth D hi hl.2.1 hl.2.2
    · exact actual_indexThree_attachingTubeInverse_smooth U g A.smooth D hi hl.2.1 hl.2.2

/-- This concerns the charts actually IN the newly realized source. -/
theorem refined_original_actual_smooth_tubes (R : OriginalRealization U) (n : ℕ) (q) :
    HasActualSmoothSphereTubes
      (((refinedOriginalRealization R).inputs.family n).interior.D q) := by
  have h := refinedOriginalRealization_actual_levels_regular R n q
  exact actual_smooth_sphere_tubes_of_regular R.data _ h.1 h.2

end Producers

/-- Only original homotopy-sphere data produce ONE actual refined realization
with its same-D collars AND genuine smooth original S2/normal-product maps.
No S/D/chart/regularity/atlas/desired-map premise remains at this endpoint. -/
theorem exists_original_realization_with_smooth_sphere_tubes
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
      ∃hc : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M),
        let : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M) := hc
        ∃U : Opens ({p}ᶜ : Set M), ∃R : OriginalRealization U,
          ∀n (q : {x : CappedCylinder (U:Set ({p}ᶜ:Set M)) |
            R.function x∈Icc (R.inputs.buffer n) (R.inputs.level (n+1)) ∧
              IsCriticalPointAt nativeModel R.function x}),
            HasActualSmoothSphereTubes ((R.inputs.family n).interior.D q) ∧
            Nonempty (ActualHandleCollars ((R.inputs.family n).interior.D q)) := by
  obtain ⟨c,hc,U,⟨R⟩⟩ := exists_original_countable_morse_decomposition h p
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
  let : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M) := hc
  refine ⟨c,hc,U,refinedOriginalRealization R,?_⟩
  intro n q
  exact ⟨refined_original_actual_smooth_tubes R n q,
    actual_refined_realization_has_handle_collars R n q⟩

end Poincare4D.OriginalSmoothSphereTubes
