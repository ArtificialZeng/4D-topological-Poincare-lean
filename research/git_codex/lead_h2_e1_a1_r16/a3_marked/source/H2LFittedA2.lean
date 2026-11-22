import H2LSharpSlabs
import H2LCanonicalA2

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2L
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F A2X A2XFit

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {O : AnchoredOutput seed} {w : Windows O}

def slabsOfFitted (F : ∀ i, FittedPatches w i) (L : Layout w) : SlabLayout L where
  collar := boundaryCollar U
  Yslabs i := (F i).Yslabs
  Qslabs i := (F i).Qslabs

def pushOfFitted (h : E1SelectionR2 w) (F : ∀ i, FittedPatches w i) (L : Layout w) (i : ℕ) :
    SlabPushR2 (slabsOfFitted F L) i :=
  (F i).push _ rfl (h.1.2.2.1 i).1.le (h.1.2.2.1 i).2.1.le

/-- A new choice of fitted patches retains the exact A2 proof. In particular
one can select the more precise coordinate-ball footprints. -/
theorem a2_of_fitted_family (h : E1SelectionR2 w) (F : ∀ i, FittedPatches w i) (L : Layout w)
    (eq : ∀ i, (L.Yplus i).carrier = ((F i).Yplus (h.1.2.2.1 i).2.1.le).carrier ∧
      (L.Qplus i).carrier = ((F i).Qplus (h.1.2.2.1 i).1.le).carrier ∧
      (L.Z i).carrier = (F i).Z.carrier) :
    A2TargetR2 L (slabsOfFitted F L) (pushOfFitted h F L) := by
  refine ⟨⟨1,?_⟩,fun i => ?_⟩
  · apply (F 1).yAway_adds
    rw [← first_zero_of_e1R2 h]
    exact e1_first_strict h.1 (show 0 < 1 by decide)
  let D := F i
  have hyl := D.footprint_on (hc := D.yAway_compact) D.yAway_side
  have hyu := D.footprint_on (hc := D.yToward_compact) D.yToward_side
  have hql := D.footprint_on (hc := D.qAway_compact) D.qAway_side
  have hqu := D.footprint_on (hc := D.qToward_compact) D.qToward_side
  rw [lowerSide_eq] at hyl
  rw [upperSide_eq] at hyu hql hqu
  refine ⟨?_,?_,?_,D.avoids_slab_interiors,D.yToward_in_Q,hyl,hyu,hql,hqu⟩
  · rw [(eq i).1]
    exact D.Yplus_carrier (h.1.2.2.1 i).2.1.le
  · rw [(eq i).2.1]
    exact D.Qplus_carrier (h.1.2.2.1 i).1.le
  · rw [(eq i).2.2]
    exact D.Z_carrier

/-- Preserve the specific index-zero fit of the actual shared-cut
correction when choosing the uncorrected A2 data at all indices. -/
theorem sharp_fitted_extends_with_A2 (O : AnchoredOutput seed)
    (D : SharpFittedPatches (canonicalWindows O) 0) :
    ∃ (F : ∀ i, SharpFittedPatches (canonicalWindows O) i) (L : Layout (canonicalWindows O)),
      F 0 = D ∧ A2TargetR2 L (slabsOfFitted (fun i => (F i).toFittedPatches) L)
        (pushOfFitted (canonical_selection O) (fun i => (F i).toFittedPatches) L) := by
  let F : ∀ i, SharpFittedPatches (canonicalWindows O) i := fun i =>
    if h : i = 0 then h.symm ▸ D else Classical.choice (sharpFittedPatches_at O i)
  let h := canonical_selection O
  let L : Layout (canonicalWindows O) := {
    Yplus := fun i => (F i).toFittedPatches.Yplus (h.1.2.2.1 i).2.1.le
    Qplus := fun i => (F i).toFittedPatches.Qplus (h.1.2.2.1 i).1.le
    Z := fun i => (F i).toFittedPatches.Z
    B := canonicalY O
    X := canonicalQ O }
  exact ⟨F,L,by simp [F],a2_of_fitted_family h _ L (fun _ => ⟨rfl,rfl,rfl⟩)⟩

end Poincare4D.H2L
