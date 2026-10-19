import ClosedHandleRefinement

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.RegularChartFamilyRefinement
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperMorseHandleAttachment ProperMorseHandleCharts ProperJointHandles
open CountableMorseSupplier RegularMorseSphereLevels

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
  {a b : ℝ} {N : Set (CappedCylinder (U:Set P))}

/-- Select the actual internally produced globally regular gap at each
ORIGINAL interior critical point, retaining its index and original chart map. -/
def selectedSphereChart (D : OriginalMorseData U g f₀ f₁)
    (F : JointFamily U g f₀ f₁ a b N) (p : {p | g p∈Icc a b ∧
      IsCriticalPointAt NativeComparisonTransport.nativeModel g p}) :
    RegularSphereChart (F.interior.D p) :=
  Classical.choice (exists_original_regular_sphere_chart D (F.interior.D p))

/-- Rebuild all genuine interior-handle fields. Separation is proved from
actual SMALLER HANDLE RANGE INCLUSION, not from the shared chart alone. -/
def refinedInteriorFamily (D : OriginalMorseData U g f₀ f₁)
    (F : JointFamily U g f₀ f₁ a b N) :
    InteriorFamily U g a b (endRegion U F.bottom F.top) where
  finite := F.interior.finite
  k := F.interior.k
  hk := F.interior.hk
  D := fun p => (selectedSphereChart D F p).chart
  center := fun p => (regularSphereChart_same_original (selectedSphereChart D F p)).2.trans
    (F.interior.center p)
  embedding := fun p => isClosedEmbedding_closedHandle (selectedSphereChart D F p).chart
  band := by
    intro p q
    obtain ⟨w,hw⟩ := regularSphereChart_closedHandle_range_subset (selectedSphereChart D F p) ⟨q,rfl⟩
    rw [←hw]
    exact F.interior.band p w
  interior := by
    intro p x hx
    apply F.interior.interior p x
    rwa [(regularSphereChart_same_original (selectedSphereChart D F p)).1] at hx
  lower := fun p q => closedHandle_lower_iff (selectedSphereChart D F p).chart q
  separated := by
    intro p q hpq
    exact (F.interior.separated hpq).mono
      (regularSphereChart_closedHandle_range_subset (selectedSphereChart D F p))
      (regularSphereChart_closedHandle_range_subset (selectedSphereChart D F q))
  avoids := by
    intro p
    rw [(regularSphereChart_same_original (selectedSphereChart D F p)).1]
    exact F.interior.avoids p

/-- A new TRUE JointFamily on the same original slab. The physical end
families are literally unchanged; its interior closed handles are smaller. -/
def refinedJointFamily (D : OriginalMorseData U g f₀ f₁)
    (F : JointFamily U g f₀ f₁ a b N) : JointFamily U g f₀ f₁ a b N where
  bottom := F.bottom
  top := F.top
  interior := refinedInteriorFamily D F
  opposite := F.opposite

@[simp] theorem refinedJointFamily_bottom (D : OriginalMorseData U g f₀ f₁)
    (F : JointFamily U g f₀ f₁ a b N) : (refinedJointFamily D F).bottom=F.bottom := rfl
@[simp] theorem refinedJointFamily_top (D : OriginalMorseData U g f₀ f₁)
    (F : JointFamily U g f₀ f₁ a b N) : (refinedJointFamily D F).top=F.top := rfl
@[simp] theorem refinedJointFamily_index (D : OriginalMorseData U g f₀ f₁)
    (F : JointFamily U g f₀ f₁ a b N) (p) :
    (refinedJointFamily D F).interior.k p=F.interior.k p := rfl
@[simp] theorem refinedJointFamily_chart (D : OriginalMorseData U g f₀ f₁)
    (F : JointFamily U g f₀ f₁ a b N) (p) :
    (refinedJointFamily D F).interior.D p=(selectedSphereChart D F p).chart := rfl

theorem refinedJointFamily_same_chart_center (D : OriginalMorseData U g f₀ f₁)
    (F : JointFamily U g f₀ f₁ a b N) (p) :
    ((refinedJointFamily D F).interior.D p).χ=(F.interior.D p).χ ∧
      ((refinedJointFamily D F).interior.D p).p=(F.interior.D p).p :=
  regularSphereChart_same_original (selectedSphereChart D F p)

theorem refinedJointFamily_closedHandle_subset (D : OriginalMorseData U g f₀ f₁)
    (F : JointFamily U g f₀ f₁ a b N) (p) :
    range (closedHandle ((refinedJointFamily D F).interior.D p)) ⊆
      range (closedHandle (F.interior.D p)) :=
  regularSphereChart_closedHandle_range_subset (selectedSphereChart D F p)

/-- Actual global three-stratum regularity at BOTH true sphere values of
EVERY new handle, produced from original Morse data, never a new premise. -/
theorem refinedJointFamily_sphere_levels_regular (D : OriginalMorseData U g f₀ f₁)
    (F : JointFamily U g f₀ f₁ a b N) (p) :
    RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁)
      (g p.val+(handleRadius ((refinedJointFamily D F).interior.D p))^2/2) ∧
    RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁)
      (g p.val-handleHeight ((refinedJointFamily D F).interior.D p)) := by
  have hu := regularSphereChart_upper_regular (selectedSphereChart D F p)
  have hl := regularSphereChart_lower_regular (selectedSphereChart D F p)
  rw [ActualIsolatedCriticalValueGap.original_bottom_restriction_eq D,
    ActualIsolatedCriticalValueGap.original_top_restriction_eq D] at hu hl
  exact ⟨hu,hl⟩

end Poincare4D.RegularChartFamilyRefinement
