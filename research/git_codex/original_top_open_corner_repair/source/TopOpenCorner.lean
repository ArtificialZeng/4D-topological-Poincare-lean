import ActualTopRegularFootHalfcorner
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualTopOpenCorner
open ProperCobordism OriginalCountableMorseDecomposition ProperMorseSlabCrossing
  ActualRegularFootHalfcorner ActualFilledRegularTailIdentity
  ActualClosedTailCompactRegion RetainedClosedComponents

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- The nonnegative normal half-line in the top native model. -/
abbrev NonnegativeNormal := Ici (0:ℝ)

/-- The top open-corner model: physical height deviation, three foot
coordinates, and the nonnegative inward normal. -/
abbrev TopOpenModel := (ℝ × EuclideanSpace ℝ (Fin 3)) × NonnegativeNormal

/-- Native top forward map: the base is an honest point of `U`, and the
normal is the actual inward distance `1 - nativeTime`. -/
def nativeTopForward (u₀ : U) (w : CappedCylinder (U:Set P)) : U × NonnegativeNormal :=
  if hU : w.val.1 ∈ U then
    (⟨w.val.1, hU⟩, ⟨1 - (w.val.2:ℝ), by
      change (0:ℝ) ≤ 1 - (w.val.2:ℝ)
      linarith [w.val.2.property.2]⟩)
  else (u₀, ⟨0, by change (0:ℝ) ≤ 0; norm_num⟩)

/-- Native top inverse: the actual capped-space point whose native time is
`1 - min normal (1/2)`, with the base kept in `U`. -/
def nativeTopInverse (q : U × NonnegativeNormal) : CappedCylinder (U:Set P) :=
  ⟨(q.1.val, ⟨1 - min (q.2:ℝ) (1/2), by
      constructor
      · have h : min (q.2:ℝ) (1/2) ≤ 1/2 := min_le_right _ _
        linarith
      · have h : 0 ≤ min (q.2:ℝ) (1/2) :=
          le_min q.2.property (by norm_num)
        linarith⟩),
    Or.inr q.1.property⟩

/-- A genuine native top chart on the literal capped subspace. Its source is
the actual nonempty open corner `{base in U, nativeTime > 1/2}`; its target is
the actual open halfspace `{normal < 1/2}`. No point of the missing top is
used. -/
def nativeTopChart (u₀ : U) :
    OpenPartialHomeomorph (CappedCylinder (U:Set P)) (U × NonnegativeNormal) where
  toFun := nativeTopForward u₀
  invFun := nativeTopInverse
  source := {w | w.val.1 ∈ U ∧ (1/2:ℝ) < (w.val.2:ℝ)}
  target := {q | (q.2:ℝ) < 1/2}
  map_source' := by
    intro w hw
    change ((nativeTopForward u₀ w).2:ℝ) < 1/2
    rw [show ((nativeTopForward u₀ w).2:ℝ) = 1 - (w.val.2:ℝ) by
      simp only [nativeTopForward, dite_eq_left hw.1]]
    linarith [hw.2]
  map_target' := by
    intro q hq
    change q.1.val ∈ U ∧ (1/2:ℝ) < (nativeTopInverse q).val.2.val
    refine ⟨q.1.property, ?_⟩
    change (1/2:ℝ) < 1 - min (q.2:ℝ) (1/2)
    have hq' : (q.2:ℝ) < 1/2 := hq
    rw [min_eq_left hq'.le]
    linarith
  left_inv' := by
    intro w hw
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · change (nativeTopForward u₀ w).1.val = w.val.1
      simp only [nativeTopForward, dite_eq_left hw.1]
    · apply Subtype.ext
      change 1 - min ((nativeTopForward u₀ w).2:ℝ) (1/2) = (w.val.2:ℝ)
      rw [show ((nativeTopForward u₀ w).2:ℝ) = 1 - (w.val.2:ℝ) by
        simp only [nativeTopForward, dite_eq_left hw.1]]
      rw [min_eq_left (by linarith [hw.2])]
      ring
  right_inv' := by
    intro q hq
    have hbase : (nativeTopInverse q).val.1 ∈ U := q.1.property
    simp only [nativeTopForward, dite_eq_left hbase]
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply Subtype.ext
      change 1 - (1 - min (q.2:ℝ) (1/2)) = (q.2:ℝ)
      have hq' : (q.2:ℝ) < 1/2 := hq
      rw [min_eq_left hq'.le]
      ring
  open_source := by
    have hbase : IsOpen {w : CappedCylinder (U:Set P) | w.val.1 ∈ U} :=
      U.isOpen.preimage (by fun_prop)
    have htime : IsOpen {w : CappedCylinder (U:Set P) |
        (1/2:ℝ) < (w.val.2:ℝ)} :=
      isOpen_lt continuous_const (by fun_prop)
    exact hbase.inter htime
  open_target := by
    exact isOpen_lt (by fun_prop) continuous_const
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_restrict]
    let src := {w : CappedCylinder (U:Set P) | w.val.1 ∈ U ∧ (1/2:ℝ) < (w.val.2:ℝ)}
    let f : src → U × NonnegativeNormal := fun w =>
        ((⟨w.val.val.1, w.property.1⟩ : U),
          (⟨1 - (w.val.val.2:ℝ), by
            change (0:ℝ) ≤ 1 - (w.val.val.2:ℝ)
            linarith [w.val.val.2.property.2]⟩ : NonnegativeNormal))
    have hcont : Continuous f := by
      fun_prop
    exact hcont.congr (fun w => by
      change f w = nativeTopForward u₀ w
      unfold nativeTopForward
      rw [dite_eq_left w.property.1])
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_restrict]
    let tgt := {q : U × NonnegativeNormal | (q.2:ℝ) < 1/2}
    have hcont : Continuous (fun q : tgt =>
        nativeTopInverse q.val) := by
      unfold nativeTopInverse
      fun_prop
    exact hcont

end Poincare4D.ActualTopOpenCorner
