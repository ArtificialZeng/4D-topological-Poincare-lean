import OriginalTopRegularFootOpenCorner
import ActualFullLevelSmoothStructure

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCompactSlabCorners
open ProperCobordism OriginalCountableMorseDecomposition NativeComparisonTransport

abbrev Corner5 := EuclideanHalfSpace 1 × (EuclideanSpace ℝ (Fin 3) × EuclideanHalfSpace 1)
abbrev CornerVector5 := EuclideanSpace ℝ (Fin 1) ×
  (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1))

def cornerModel5 : ModelWithCorners ℝ CornerVector5 Corner5 :=
  (𝓡∂ 1).prod ((𝓡 3).prod (𝓡∂ 1))

/-- The explicit model has two independently nonnegative normal coordinates
and three free foot coordinates, with genuine ambient dimension five. -/
theorem cornerModel5_dimension : Module.finrank ℝ CornerVector5=5 := by
  simp [CornerVector5]

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

abbrev slabSet (R : OriginalRealization U) (n m : ℕ) : Set (CappedCylinder (U:Set P)) :=
  R.function ⁻¹' Icc (R.inputs.level n) (R.inputs.level m)
abbrev Slab (R : OriginalRealization U) (n m : ℕ) := slabSet R n m

def lowerFace (R : OriginalRealization U) (n m : ℕ) : Set (Slab R n m) :=
  {w | R.function w.val=R.inputs.level n}
def upperFace (R : OriginalRealization U) (n m : ℕ) : Set (Slab R n m) :=
  {w | R.function w.val=R.inputs.level m}
def bottomFace (R : OriginalRealization U) (n m : ℕ) : Set (Slab R n m) :=
  {w | w.val∈range (bottom (U:Set P))}
def topFace (R : OriginalRealization U) (n m : ℕ) : Set (Slab R n m) :=
  {w | w.val∈range (top (U:Set P))}

/-- The carrier is the complete original CLOSED band; actual compact
sublevels supply compactness, without deleting any physical or cut face. -/
theorem isCompact_slabSet (R : OriginalRealization U) (n m : ℕ) :
    IsCompact (slabSet R n m) :=
  (R.data.sublevels (R.inputs.level m)).of_isClosed_subset
    (isClosed_Icc.preimage R.data.smooth.continuous) (fun _ hx => hx.2)

theorem lower_upper_disjoint (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) :
    Disjoint (lowerFace R n m) (upperFace R n m) := by
  rw [Set.disjoint_left]
  intro x hx hy
  exact hab.ne (hx.symm.trans hy)

theorem bottom_top_disjoint (R : OriginalRealization U) (n m : ℕ) :
    Disjoint (bottomFace R n m) (topFace R n m) := by
  rw [Set.disjoint_left]
  rintro x ⟨p,hp⟩ ⟨q,hq⟩
  have h := congrArg (fun w : CappedCylinder (U:Set P) => (w.val.2:ℝ)) (hp.trans hq.symm)
  change (0:ℝ)=1 at h
  norm_num at h

inductive CutSide where
  | interior | lower | upper
  deriving DecidableEq
inductive PhysicalSide where
  | interior | bottom | top
  deriving DecidableEq

/-- Certified ACTUAL chart output: true homeomorphism, actual ambient
smooth formulas and inverse, with all four face markings on the whole
source. The final producer must construct these fields, not assume them. -/
structure MarkedSlabCornerChart (R : OriginalRealization U) (n m : ℕ)
    (x₀ : Slab R n m) where
  chart : OpenPartialHomeomorph (Slab R n m) Corner5
  center_mem : x₀∈chart.source
  cutSide : CutSide
  physicalSide : PhysicalSide
  domain : Set (CappedCylinder (U:Set P))
  forward : CappedCylinder (U:Set P)→Corner5
  forward_smooth : ContMDiffOn nativeModel cornerModel5 ∞ forward domain
  source_domain : ∀x∈chart.source,x.val∈domain
  forward_eq : ∀x∈chart.source,forward x.val=chart x
  inverse_smooth : ContMDiffOn cornerModel5 nativeModel ∞
    (fun u => (chart.symm u).val) chart.target
  lower_iff : ∀x∈chart.source,x∈lowerFace R n m ↔ cutSide=CutSide.lower ∧ (chart x).1.val 0=0
  upper_iff : ∀x∈chart.source,x∈upperFace R n m ↔ cutSide=CutSide.upper ∧ (chart x).1.val 0=0
  bottom_iff : ∀x∈chart.source,x∈bottomFace R n m ↔
    physicalSide=PhysicalSide.bottom ∧ (chart x).2.2.val 0=0
  top_iff : ∀x∈chart.source,x∈topFace R n m ↔
    physicalSide=PhysicalSide.top ∧ (chart x).2.2.val 0=0
  inactive_cut_pos : cutSide=CutSide.interior → ∀x∈chart.source,0<(chart x).1.val 0
  inactive_physical_pos : physicalSide=PhysicalSide.interior → ∀x∈chart.source,0<(chart x).2.2.val 0

/-- Finite atlas OUTPUT, covering every point of the literal compact slab,
including every physical/cut codimension-two corner. -/
structure FiniteMarkedSlabCornerAtlas (R : OriginalRealization U) (n m : ℕ) where
  centers : Finset (Slab R n m)
  charts : ∀x∈centers,MarkedSlabCornerChart R n m x
  covers : ∀y : Slab R n m,∃x,∃hx : x∈centers,y∈(charts x hx).chart.source

/-- Overlap smoothness follows through the SAME original ambient W. This
is a derived compatibility theorem, never an assumed transition field. -/
theorem MarkedSlabCornerChart.transition_smooth {R : OriginalRealization U} {n m : ℕ}
    {x y : Slab R n m} (C₁ : MarkedSlabCornerChart R n m x)
    (C₂ : MarkedSlabCornerChart R n m y) :
    ContMDiffOn cornerModel5 cornerModel5 ∞ (C₁.chart.symm.trans C₂.chart)
      (C₁.chart.symm.trans C₂.chart).source := by
  have hinv := C₁.inverse_smooth.mono (show
    (C₁.chart.symm.trans C₂.chart).source⊆C₁.chart.target from inter_subset_left)
  have hcomp := C₂.forward_smooth.comp hinv
    (fun u hu => C₂.source_domain (C₁.chart.symm u) hu.2)
  apply hcomp.congr
  intro u hu
  exact (C₂.forward_eq (C₁.chart.symm u) hu.2).symm

end Poincare4D.ActualCompactSlabCorners
