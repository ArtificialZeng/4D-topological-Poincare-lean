import GivenSphereRegularCollars

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.RefinedHandleCollars
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperMorseHandleAttachment ProperMorseHandleCharts
open CountableMorseSupplier NativeComparisonTransport RegularMorseSphereLevels
open RegularCollarAttachment RegularLevelTransport ActualMorseLevelSpheres

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
  {k : ℕ} {hk : k≤5} {c : ℝ}

/-- The collar data is indexed by the ACTUAL handle chart used in the source.
No alternate selected chart occurs in these fields. Both collars stay on
their own side of the original critical value. -/
structure ActualHandleCollars (D : MorseChart 5 k hk c fiveModel g) where
  δ : ℝ
  positive : 0<δ
  upper_lt : c+(handleRadius D)^2/2<c+δ/2
  lower_lt : c-δ/2<c-handleHeight D
  upper : NativeCollarData U g (c+(handleRadius D)^2/2) (c+δ/2) upper_lt.le
  lower : NativeCollarData U g (c-δ/2) (c-handleHeight D) lower_lt.le

/-- Bind the given selected chart's collars to that very chart. No further
choice of chart, modification of chi, or shrink of D is performed. -/
def actualCollarsForGivenChart [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (D : OriginalMorseData U g f₀ f₁)
    {D₀ : MorseChart 5 k hk c fiveModel g} (S : RegularSphereChart D₀) :
    ActualHandleCollars S.chart :=
  let C := Classical.choice (exists_original_collars_for_given_sphere_chart D S)
  { δ := S.δ, positive := S.positive,
    upper_lt := (regularSphereChart_levels S).2.1,
    lower_lt := (regularSphereChart_levels S).2.2.1,
    upper := C.upper, lower := C.lower }

@[simp] theorem actualCollarsForGivenChart_delta
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (D : OriginalMorseData U g f₀ f₁)
    {D₀ : MorseChart 5 k hk c fiveModel g} (S : RegularSphereChart D₀) :
    (actualCollarsForGivenChart D S).δ=S.δ := rfl

variable {D : MorseChart 5 k hk c fiveModel g}

/-- Actual positive level to its upper regular anchor in the same W. -/
def actualUpperAnchor (C : ActualHandleCollars D) :
    {x : CappedCylinder (U:Set P) // g x=c+(handleRadius D)^2/2} ≃ₜ
      {x : CappedCylinder (U:Set P) // g x=c+C.δ/2} :=
  between C.upper.product _ ⟨le_rfl,C.upper_lt.le⟩ _ ⟨C.upper_lt.le,le_rfl⟩

/-- Actual negative level down to its lower regular anchor in the same W. -/
def actualLowerAnchor (C : ActualHandleCollars D) :
    {x : CappedCylinder (U:Set P) // g x=c-handleHeight D} ≃ₜ
      {x : CappedCylinder (U:Set P) // g x=c-C.δ/2} :=
  between C.lower.product _ ⟨C.lower_lt.le,le_rfl⟩ _ ⟨le_rfl,C.lower_lt.le⟩

def actualBeltAtUpperAnchor (C : ActualHandleCollars D) :=
  actualUpperAnchor C ∘ beltSphereAt D

def actualAttachingAtLowerAnchor (C : ActualHandleCollars D) :=
  actualLowerAnchor C ∘ attachingSphereAt D

theorem actualBeltAtUpperAnchor_closedEmbedding [T2Space P] (C : ActualHandleCollars D) :
    IsClosedEmbedding (actualBeltAtUpperAnchor C) :=
  (actualUpperAnchor C).isClosedEmbedding.comp (isClosedEmbedding_beltSphereAt D)

theorem actualAttachingAtLowerAnchor_closedEmbedding [T2Space P] (C : ActualHandleCollars D) :
    IsClosedEmbedding (actualAttachingAtLowerAnchor C) :=
  (actualLowerAnchor C).isClosedEmbedding.comp (isClosedEmbedding_attachingSphereAt D)

theorem actualUpperAnchor_value (C : ActualHandleCollars D) (x) :
    g (actualUpperAnchor C x).val=c+C.δ/2 := (actualUpperAnchor C x).property

theorem actualLowerAnchor_value (C : ActualHandleCollars D) (x) :
    g (actualLowerAnchor C x).val=c-C.δ/2 := (actualLowerAnchor C x).property

theorem actualUpperAnchor_physical_ends (C : ActualHandleCollars D) (x) :
    ((actualUpperAnchor C x).val∈range (bottom (U:Set P)) ↔
      x.val∈range (bottom (U:Set P))) ∧
    ((actualUpperAnchor C x).val∈range (top (U:Set P)) ↔
      x.val∈range (top (U:Set P))) :=
  between_ends C.upper _ _ _ _ x

theorem actualLowerAnchor_physical_ends (C : ActualHandleCollars D) (x) :
    ((actualLowerAnchor C x).val∈range (bottom (U:Set P)) ↔
      x.val∈range (bottom (U:Set P))) ∧
    ((actualLowerAnchor C x).val∈range (top (U:Set P)) ↔
      x.val∈range (top (U:Set P))) :=
  between_ends C.lower _ _ _ _ x

end Poincare4D.RefinedHandleCollars
