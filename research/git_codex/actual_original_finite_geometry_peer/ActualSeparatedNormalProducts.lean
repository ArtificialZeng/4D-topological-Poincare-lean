import ActualJointTubeFamily

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.FiniteNormalTubeSeparation
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles ProperMorseHandleAttachment ActualMorseLevelSpheres
open ActualNormalTubeObstacleAvoidance

variable {P : Type*} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
  {a b : ℝ} {N : Set (CappedCylinder (U:Set P))}
variable (F : JointFamily U g f₀ f₁ a b N)

/-- Actual ambient carriers of the EXISTING coordinate-defined restricted
normal targets, not an invented substitute for the original tube maps. -/
def restrictedCarrier (i : TubeIndex (U:=U) (g:=g) (a:=a) (b:=b))
    (epsilon : ℝ) : Set (CappedCylinder (U:Set P)) :=
  match i with
  | .inl p => range (fun z : BeltRestrictedTarget (F.interior.D p) epsilon => z.val.val)
  | .inr p => range (fun z : AttachingRestrictedTarget (F.interior.D p) epsilon => z.val.val)

/-- Surjectivity of the original restricted product identifies its entire
coordinate-defined target with the actual small original tube formula. -/
theorem restrictedCarrier_eq_tube_range
    (i : TubeIndex (U:=U) (g:=g) (a:=a) (b:=b)) {epsilon : ℝ}
    (he : epsilon≤tubeRadius F i) :
    restrictedCarrier F i epsilon =
      range (fun w : {x : NormalSpace F i // ‖x‖<epsilon} × TubeSphere F i =>
        originalTube F i (smallNormalInclusion he w)) := by
  cases i with
  | inl p =>
    apply Set.ext
    intro z
    constructor
    · rintro ⟨q,rfl⟩
      obtain ⟨w,hw⟩ := (beltRestrictedProduct (F.interior.D p) he).surjective q
      refine ⟨w,?_⟩
      have hpoint := congrArg Subtype.val (beltRestrictedProduct_point (F.interior.D p) he w)
      exact hpoint.symm.trans (congrArg (fun v => v.val.val) hw)
    · rintro ⟨w,rfl⟩
      exact ⟨beltRestrictedProduct (F.interior.D p) he w,
        congrArg Subtype.val (beltRestrictedProduct_point (F.interior.D p) he w)⟩
  | inr p =>
    apply Set.ext
    intro z
    constructor
    · rintro ⟨q,rfl⟩
      obtain ⟨w,hw⟩ := (attachingRestrictedProduct (F.interior.D p) he).surjective q
      refine ⟨w,?_⟩
      have hpoint := congrArg Subtype.val (attachingRestrictedProduct_point (F.interior.D p) he w)
      exact hpoint.symm.trans (congrArg (fun v => v.val.val) hw)
    · rintro ⟨w,rfl⟩
      exact ⟨attachingRestrictedProduct (F.interior.D p) he w,
        congrArg Subtype.val (attachingRestrictedProduct_point (F.interior.D p) he w)⟩

/-- One original actual finite JointFamily internally produces simultaneously
separated ORIGINAL belt AND attaching normal products, including mixed pairs
at the SAME critical point. All old zero sections survive and every product
avoids complete original end boxes. No separator/radius/avoidance premise. -/
theorem exists_actual_finite_separated_normal_products [T2Space P] :
    ∃epsilon : TubeIndex (U:=U) (g:=g) (a:=a) (b:=b) → ℝ,
      (∀i, 0<epsilon i ∧ epsilon i≤tubeRadius F i) ∧
      Pairwise (fun i j => Disjoint (restrictedCarrier F i (epsilon i))
        (restrictedCarrier F j (epsilon j))) ∧
      (∀i, Disjoint (restrictedCarrier F i (epsilon i)) (endRegion U F.bottom F.top)) ∧
      ∀i s, originalZero F i s∈restrictedCarrier F i (epsilon i) := by
  let : Fintype (Critical U g a b) := F.interior.finite.fintype
  obtain ⟨epsilon,hbound,havoid,hneq⟩ := exists_finite_separated_tube_radii
    (NormalSpace F) (TubeSphere F) (tubeRadius F) (tubeRadius_pos F)
    (originalTube F) (originalTube_continuous F) (originalZero_pairwise F)
    (endRegion U F.bottom F.top) (actualEndHandleObstacle_closed F)
    (originalZero_avoids_ends F)
  refine ⟨epsilon,hbound,?_,?_,?_⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro z hzi hzj
    rw [restrictedCarrier_eq_tube_range F i (hbound i).2] at hzi
    rw [restrictedCarrier_eq_tube_range F j (hbound j).2] at hzj
    obtain ⟨wi,hwi⟩ := hzi
    obtain ⟨wj,hwj⟩ := hzj
    exact hneq i j hij (smallNormalInclusion (hbound i).2 wi).1 wi.1.property.le
      (smallNormalInclusion (hbound j).2 wj).1 wj.1.property.le wi.2 wj.2 (hwi.trans hwj.symm)
  · intro i
    apply disjoint_left.mpr
    intro z hzi hend
    rw [restrictedCarrier_eq_tube_range F i (hbound i).2] at hzi
    obtain ⟨w,hw⟩ := hzi
    rw [←hw] at hend
    exact havoid i (smallNormalInclusion (hbound i).2 w).1 w.1.property.le w.2 hend
  · intro i s
    rw [restrictedCarrier_eq_tube_range F i (hbound i).2]
    exact ⟨(⟨0,by simpa using (hbound i).1⟩,s),rfl⟩

end Poincare4D.FiniteNormalTubeSeparation
