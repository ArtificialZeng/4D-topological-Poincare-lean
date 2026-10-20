import ActualFiniteBranchIsolation
import PhysicalFootCornerAdapter

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualFiniteAugmentationLocalization
open ActualRelativeHalfhandlePairQuotient
open ActualHalfhandleAdjunction
open ProperCobordism OriginalCountableMorseDecomposition ActualCompactEndCollar
  ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube
  CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart RetainedClosedComponents
  ActualWholeCalibratedHalfhandle ActualSmoothRetainedHalfhandle
  ActualClosedTailCompactRegion ActualWholeHalfhandleTailAdjunction
  ActualWholeHalfhandleSeparation ActualWholeHalfhandleNativeExtension
  ActualFiniteSmoothRetainedHalfhandles ActualClosedCompactComponentDeletion

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

variable {Ib Jt : Type} [Fintype Ib] [Fintype Jt]
variable {m : ℕ}
variable {Db : Ib → Set P} {pb qb : Ib → P}
variable {Tb : ∀ i, RegularArcTube (Db i) (pb i) (qb i)}
variable {Cb : ∀ i, CollaredNeatTube (Tb i) R.bottom_function (R.inputs.level m)
  {x | bottom (U:Set P) x ∈ retainedSet R m}}
variable {Hb : ∀ i, RetainedHalfspaceChart (Cb i) R.function (bottom (U:Set P))}
variable {Dt : Jt → Set U} {pt qt : Jt → U}
variable {Tt : ∀ j, RegularArcTube (Dt j) (pt j) (qt j)}
variable {Ct : ∀ j, CollaredNeatTube (Tt j) R.top_function (R.inputs.level m)
  {x | top (U:Set P) x ∈ retainedSet R m}}
variable {Ht : ∀ j, RetainedHalfspaceChart (Ct j) R.function (top (U:Set P))}

variable (F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht)


variable {E : Type*} [TopologicalSpace E]

/-- The actual existing chart restricted on its TARGET to the internally
constructed finite-branch isolation; map and inverse remain the SAME. -/
def isolatedChart (s : Sum Ib Jt)
    (φ : OpenPartialHomeomorph E (CappedCylinder (U:Set P))) :
    OpenPartialHomeomorph E (CappedCylinder (U:Set P)) :=
  ActualFootCornerPullback.restrictTarget φ (isolation F s) (isolation_open F s)

@[simp] theorem isolatedChart_apply (s : Sum Ib Jt)
    (φ : OpenPartialHomeomorph E (CappedCylinder (U:Set P))) (y : E) :
    isolatedChart F s φ y = φ y := rfl

@[simp] theorem isolatedChart_symm_apply (s : Sum Ib Jt)
    (φ : OpenPartialHomeomorph E (CappedCylinder (U:Set P))) (x : CappedCylinder (U:Set P)) :
    (isolatedChart F s φ).symm x = φ.symm x := rfl

theorem isolatedChart_target (s : Sum Ib Jt)
    (φ : OpenPartialHomeomorph E (CappedCylinder (U:Set P))) :
    (isolatedChart F s φ).target = φ.target ∩ isolation F s := rfl

theorem isolatedChart_source (s : Sum Ib Jt)
    (φ : OpenPartialHomeomorph E (CappedCylinder (U:Set P))) :
    (isolatedChart F s φ).source = φ.source ∩ φ ⁻¹' isolation F s := rfl

/-- EVERY chosen whole point already in the chart target remains in the
restricted target; the required isolation is internally supplied. -/
theorem isolatedChart_keeps_own (s : Sum Ib Jt)
    (φ : OpenPartialHomeomorph E (CappedCylinder (U:Set P)))
    {x : CappedCylinder (U:Set P)} (hx : x∈handleRange F s) (hφ : x∈φ.target) :
    x∈(isolatedChart F s φ).target := ⟨hφ,own_subset_isolation F s hx⟩

/-- A proved single-branch old-union chart formula is upgraded to the TRUE
finite Aplus formula. C is the existing chart's parameter halfspace/corner,
not a new certificate about Aplus. -/
theorem isolatedChart_Aplus (s : Sum Ib Jt)
    (φ : OpenPartialHomeomorph E (CappedCylinder (U:Set P))) (C : Set E)
    (hlocal : ∀y∈φ.source,(φ y∈Aold R m ∨ φ y∈handleRange F s) ↔ y∈C) :
    ∀y∈(isolatedChart F s φ).source,
      isolatedChart F s φ y∈enlarged F ↔ y∈C := by
  intro y hy
  exact (enlarged_iff_selected F s hy.2).trans (hlocal y hy.1)

/-- Free-face charts already avoid old tail; only their selected wholeimage
formula is needed. The TRUE finite Aplus formula is an output. -/
theorem isolatedChart_Aplus_free (s : Sum Ib Jt)
    (φ : OpenPartialHomeomorph E (CappedCylinder (U:Set P))) (C : Set E)
    (hlocal : ∀y∈φ.source,φ y∈handleRange F s ↔ y∈C)
    (hnot : ∀y∈φ.source,φ y∉Aold R m) :
    ∀y∈(isolatedChart F s φ).source,
      isolatedChart F s φ y∈enlarged F ↔ y∈C := by
  intro y hy
  exact (enlarged_iff_selected_of_not_old F s hy.2 (hnot y hy.1)).trans (hlocal y hy.1)

/-- Every already proved same-chart physical-face/opposite-face or other
pointwise formula survives this literal target restriction, with SAME map. -/
theorem isolatedChart_inherits (s : Sum Ib Jt)
    (φ : OpenPartialHomeomorph E (CappedCylinder (U:Set P)))
    (D : CappedCylinder (U:Set P) → Prop) (C : E → Prop)
    (hlocal : ∀y∈φ.source,D (φ y) ↔ C y) :
    ∀y∈(isolatedChart F s φ).source,D (isolatedChart F s φ y) ↔ C y := by
  intro y hy
  exact hlocal y hy.1

/-- Explicit simultaneous preservation of a physical ownface and exclusion
of its opposite face, without changing either original range. -/
theorem isolatedChart_preserves_faces (s : Sum Ib Jt)
    (φ : OpenPartialHomeomorph E (CappedCylinder (U:Set P)))
    (own opposite : Set (CappedCylinder (U:Set P))) (D : Set E)
    (hfaces : ∀y∈φ.source,(φ y∈own ↔ y∈D) ∧ φ y∉opposite) :
    ∀y∈(isolatedChart F s φ).source,
      (isolatedChart F s φ y∈own ↔ y∈D) ∧ isolatedChart F s φ y∉opposite := by
  intro y hy
  exact hfaces y hy.1

end Poincare4D.ActualFiniteAugmentationLocalization
