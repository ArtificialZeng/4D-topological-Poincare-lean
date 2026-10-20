import ActualRegularFootHalfcorner
import ActualFilledRegularTailIdentity
import RetainedClosedComponents

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualRetainedFootPreimage
open ProperCobordism OriginalCountableMorseDecomposition ProperMorseSlabCrossing
  ActualRegularFootHalfcorner ActualFilledRegularTailIdentity
  ActualClosedTailCompactRegion RetainedClosedComponents

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- The genuine upper half of an actual original regular-foot corner box:
the physical normal coordinate is constrained to be nonnegative while the
three-dimensional foot coordinate stays in the same closed ball. -/
abbrev UpperFootSource (R : OriginalRealization U) (n : ℕ) (p : P)
    (D : OriginalFootHalfcornerData R n p) : Type :=
  (Icc (0 : ℝ) D.radius × Metric.closedBall (D.chart p).2 D.radius) × unitInterval

/-- The identity normal-coordinate inclusion of the upper half-box into the
full closed actual corner box. -/
def upperFootInclusion (R : OriginalRealization U) (n : ℕ) (p : P)
    (D : OriginalFootHalfcornerData R n p)
    (q : UpperFootSource R n p D) :
    FootCornerBox (D.chart p).2 D.radius × unitInterval :=
  ((⟨q.1.1.val,by
      exact ⟨by linarith [D.radius_pos,q.1.1.property.1],q.1.1.property.2⟩⟩,
    q.1.2),q.2)

theorem continuous_upperFootInclusion (R : OriginalRealization U) (n : ℕ) (p : P)
    (D : OriginalFootHalfcornerData R n p) :
    Continuous (upperFootInclusion R n p D) := by
  unfold upperFootInclusion
  fun_prop

/-- The corner origin of the upper source, obtained by restricting the
actual origin to nonnegative normal coordinate. -/
def upperFootOrigin (R : OriginalRealization U) (n : ℕ) (p : P)
    (D : OriginalFootHalfcornerData R n p) : UpperFootSource R n p D :=
  ((⟨0,⟨le_rfl,D.radius_pos.le⟩⟩,
    ⟨(D.chart p).2,Metric.mem_closedBall_self D.radius_pos.le⟩),0)

theorem upperFootInclusion_origin (R : OriginalRealization U) (n : ℕ) (p : P)
    (D : OriginalFootHalfcornerData R n p) :
    upperFootInclusion R n p D (upperFootOrigin R n p D) =
      (footCornerOrigin (D.chart p).2 D.radius D.radius_pos,0) := by
  apply Prod.ext
  · apply Prod.ext
    · exact Subtype.ext rfl
    · exact Subtype.ext rfl
  · rfl

/-- The actual corner map restricted to the upper source. -/
def upperFootMap (R : OriginalRealization U) (n : ℕ) (p : P)
    (D : OriginalFootHalfcornerData R n p)
    (q : UpperFootSource R n p D) : CappedCylinder (U:Set P) :=
  D.map (upperFootInclusion R n p D q)

theorem continuous_upperFootMap (R : OriginalRealization U) (n : ℕ) (p : P)
    (D : OriginalFootHalfcornerData R n p) :
    Continuous (upperFootMap R n p D) :=
  D.embedding.continuous.comp (continuous_upperFootInclusion R n p D)

theorem upperFootMap_origin (R : OriginalRealization U) (n : ℕ) (p : P)
    (D : OriginalFootHalfcornerData R n p) :
    upperFootMap R n p D (upperFootOrigin R n p D) = bottom (U:Set P) p := by
  unfold upperFootMap
  rw [upperFootInclusion_origin]
  exact D.center

/-- The upper source is a product of two nonempty convex sets and the unit
interval, hence path connected. -/
theorem isPathConnected_upperFootSource (R : OriginalRealization U) (n : ℕ) (p : P)
    (D : OriginalFootHalfcornerData R n p) :
    IsPathConnected (univ : Set (UpperFootSource R n p D)) := by
  have hIccpc : PathConnectedSpace (Icc (0 : ℝ) D.radius) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) D.radius).isPathConnected ⟨0,le_rfl,D.radius_pos.le⟩)
  letI := hIccpc
  have hballpc : PathConnectedSpace (Metric.closedBall (D.chart p).2 D.radius) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_closedBall (D.chart p).2 D.radius).isPathConnected
        ⟨_,Metric.mem_closedBall_self D.radius_pos.le⟩)
  letI := hballpc
  have hIcc : IsPathConnected (univ : Set (Icc (0 : ℝ) D.radius)) :=
    isPathConnected_univ
  have hball : IsPathConnected (univ : Set (Metric.closedBall (D.chart p).2 D.radius)) :=
    isPathConnected_univ
  have hunitpc : PathConnectedSpace unitInterval :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0,le_rfl,by norm_num⟩)
  letI := hunitpc
  have hunit : IsPathConnected (univ : Set unitInterval) := isPathConnected_univ
  have hprod : IsPathConnected
      (univ : Set (Icc (0 : ℝ) D.radius × Metric.closedBall (D.chart p).2 D.radius)) := by
    simpa only [Set.univ_prod_univ] using hIcc.prod hball
  have hall : IsPathConnected
      (univ : Set (UpperFootSource R n p D)) := by
    simpa only [UpperFootSource,Set.univ_prod_univ] using hprod.prod hunit
  exact hall

/-- Every point of the upper source has nonnegative actual total height,
so its image lies in the original closed stage `A`. -/
theorem upperFootMap_mem_stage (R : OriginalRealization U) (n : ℕ) (p : P)
    (D : OriginalFootHalfcornerData R n p) (q : UpperFootSource R n p D) :
    R.inputs.level n ≤ R.function (upperFootMap R n p D q) := by
  unfold upperFootMap
  rw [D.height (upperFootInclusion R n p D q)]
  have hq : 0 ≤ (q.1.1 : ℝ) := q.1.1.property.1
  have hval : ((upperFootInclusion R n p D q).1.1 : ℝ) = (q.1.1 : ℝ) := rfl
  linarith

/-- The actual closed corner map carries the whole upper half-box into the
actual retained component of the prescribed foot point. This is the genuine
same-`R` retained-tail statement, not a superlevel-only substitute. -/
theorem upperFootMap_mem_retained (R : OriginalRealization U) (n : ℕ) (p : P)
    (D : OriginalFootHalfcornerData R n p)
    (hx : bottom (U:Set P) p ∈ retainedSet R n)
    (q : UpperFootSource R n p D) :
    upperFootMap R n p D q ∈ retainedSet R n := by
  let A : Set (CappedCylinder (U:Set P)) := {w | R.inputs.level n ≤ R.function w}
  have hx' : bottom (U:Set P) p ∈ RetainedClosedComponents.retained A := hx
  have hsub : range (upperFootMap R n p D) ⊆ A := by
    rintro _ ⟨y,rfl⟩
    exact upperFootMap_mem_stage R n p D y
  have horigin : bottom (U:Set P) p ∈ range (upperFootMap R n p D) :=
    ⟨upperFootOrigin R n p D,upperFootMap_origin R n p D⟩
  have hpc : PathConnectedSpace (UpperFootSource R n p D) :=
    pathConnectedSpace_iff_univ.mpr (isPathConnected_upperFootSource R n p D)
  letI := hpc
  have hcomp : range (upperFootMap R n p D) ⊆
      connectedComponentIn A (bottom (U:Set P) p) :=
    (isPreconnected_range (continuous_upperFootMap R n p D)).subset_connectedComponentIn
      horigin hsub
  have hret := RetainedClosedComponents.component_subset_retained (A := A) hx'
  exact hret (hcomp ⟨q,rfl⟩)

/-- Exact actual preimage of the literal retained tail and of its literal
frontier in the SAME original `R`. The half-corner data is produced
internally from the prescribed regular bottom foot; no component, collar,
path or saturation certificate is an input. -/
theorem exists_actual_retained_foot_preimage
    (R : OriginalRealization U) (n : ℕ) (p : P)
    (hp : R.bottom_function p = R.inputs.level n)
    (hx : bottom (U:Set P) p ∈ retainedSet R n) :
    ∃ D : OriginalFootHalfcornerData R n p,
      (∀ q, D.map q ∈ retainedSet R n ↔ 0 ≤ q.1.1.val) ∧
      (∀ q, D.map q ∈ frontier (retainedSet R n) ↔ q.1.1.val = 0) := by
  obtain ⟨D⟩ := exists_original_regular_foot_halfcorner R n p hp
  have hfront := original_retained_frontier_eq_level_inter R n
  have hiff : ∀ q, D.map q ∈ retainedSet R n ↔ 0 ≤ q.1.1.val := by
    intro q
    constructor
    · intro hq
      have hle : R.inputs.level n ≤ R.function (D.map q) := hq.1
      rw [D.height q] at hle
      linarith
    · intro hq
      let u : UpperFootSource R n p D :=
        ((⟨q.1.1.val,⟨hq,q.1.1.property.2⟩⟩,q.1.2),q.2)
      have hu : upperFootInclusion R n p D u = q := by
        apply Prod.ext
        · apply Prod.ext
          · exact Subtype.ext rfl
          · rfl
        · rfl
      have h := upperFootMap_mem_retained R n p D hx u
      simpa only [upperFootMap,hu] using h
  have hfrontiff : ∀ q, D.map q ∈ frontier (retainedSet R n) ↔ q.1.1.val = 0 := by
    intro q
    constructor
    · intro hq
      rw [hfront] at hq
      have hlevel : R.function (D.map q) = R.inputs.level n := hq.2
      rw [D.height q] at hlevel
      linarith
    · intro hq
      rw [hfront]
      refine ⟨(hiff q).mpr (by linarith),?_⟩
      change R.function (D.map q) = R.inputs.level n
      rw [D.height q,hq]
      ring
  exact ⟨D,hiff,hfrontiff⟩

end Poincare4D.ActualRetainedFootPreimage
