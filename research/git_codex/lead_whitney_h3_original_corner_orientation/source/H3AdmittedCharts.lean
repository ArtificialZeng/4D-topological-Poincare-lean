import H3OrientationAdmission

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff
open Poincare4D.Thm51Rows34.R2 (IntersectionAmbient)
open Poincare4D.ActualFixedSheetTransverseStep (SphereModel)
open Poincare4D.Section10Skeleton (Sphere2)
open Poincare4D.H3.OriginalSheetPair (NativeChart)

namespace Poincare4D.H3.OriginalCorner

section Restriction
variable {H X V : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {I : ModelWithCorners ℝ E H} {c : OpenPartialHomeomorph X V} {q : X}

theorem admitted_restriction_source (A : LocalAdmission I c q) :
    (c.restr A.room).source = A.room := by
  rw [c.restr_source' _ A.open_room, inter_eq_right.mpr A.sub]

theorem admitted_restriction_target (A : LocalAdmission I c q) :
    (c.restr A.room).target = c '' A.room := by
  rw [← (c.restr A.room).image_source_eq_target, admitted_restriction_source A]
  rfl

def LocalAdmission.restriction (A : LocalAdmission I c q) :
    PartialDiffeomorph I 𝓘(ℝ, V) X V ∞ :=
  { toPartialEquiv := (c.restr A.room).toPartialEquiv
    open_source := (c.restr A.room).open_source
    open_target := (c.restr A.room).open_target
    contMDiffOn_toFun := by
      change ContMDiffOn I 𝓘(ℝ, V) ∞ c (c.restr A.room).source
      rw [admitted_restriction_source A]
      exact A.forward
    contMDiffOn_invFun := by
      change ContMDiffOn 𝓘(ℝ, V) I ∞ c.symm (c.restr A.room).target
      rw [admitted_restriction_target A]
      exact A.backward }

@[simp] theorem LocalAdmission.restriction_source (A : LocalAdmission I c q) :
    A.restriction.source = A.room := admitted_restriction_source A

@[simp] theorem LocalAdmission.restriction_target (A : LocalAdmission I c q) :
    A.restriction.target = c '' A.room := admitted_restriction_target A

@[simp] theorem LocalAdmission.restriction_apply (A : LocalAdmission I c q) (x : X) :
    A.restriction x = c x := rfl

@[simp] theorem LocalAdmission.restriction_symm_apply (A : LocalAdmission I c q) (x : V) :
    A.restriction.symm x = c.symm x := rfl

/-- An already admitted smooth chart supplies the local admission by using its
actual domain. -/
def LocalAdmission.ofSmoothChart
    (D : PartialDiffeomorph I 𝓘(ℝ, V) X V ∞)
    (hD : D.toOpenPartialHomeomorph = c) (hq : q ∈ D.source) : LocalAdmission I c q := by
  subst c
  refine ⟨D.source, D.open_source, hq, subset_rfl, D.contMDiffOn, ?_⟩
  rw [show D.toOpenPartialHomeomorph '' D.source = D.target from
    D.toPartialEquiv.image_source_eq_target]
  exact D.symm.contMDiffOn

end Restriction

section Pullback
variable {S : Type*} [TopologicalSpace S] {M : IntersectionAmbient S} {q : S}

/-- Restrict the actual R2 inclusion to its open image around the same hit. -/
def OpenLevelRoom.inclusionChart (V : OpenLevelRoom M q) : OpenPartialHomeomorph S M.Space := by
  letI : Nonempty S := ⟨q⟩
  refine
    { toPartialEquiv :=
        { toFun := M.into
          invFun := invFun M.into
          source := V.room
          target := M.into '' V.room
          map_source' := fun x hx => ⟨x, hx, rfl⟩
          map_target' := ?_
          left_inv' := fun x _ => leftInverse_invFun M.embedding.injective x
          right_inv' := ?_ }
      open_source := V.open_room
      open_target := V.open_image
      continuousOn_toFun := M.into.continuous.continuousOn
      continuousOn_invFun := ?_ }
  · rintro _ ⟨x, hx, rfl⟩
    rwa [leftInverse_invFun M.embedding.injective x]
  · rintro _ ⟨x, _, rfl⟩
    rw [leftInverse_invFun M.embedding.injective x]
  · apply M.embedding.isInducing.continuousOn_iff.mpr
    refine continuous_id.continuousOn.congr ?_
    rintro _ ⟨x, _, rfl⟩
    exact congrArg M.into (leftInverse_invFun M.embedding.injective x)

/-- The old ambient chart pulled back to the original level on the actual
open room, with inverse landing back in that level. -/
def OpenLevelRoom.pullback (V : OpenLevelRoom M q) : OpenPartialHomeomorph S Four :=
  V.inclusionChart.trans (M.charts.chart (M.into q))

@[simp] theorem OpenLevelRoom.pullback_source (V : OpenLevelRoom M q) :
    V.pullback.source = V.room := by
  change V.room ∩ M.into ⁻¹' (M.charts.chart (M.into q)).source = V.room
  exact inter_eq_left.mpr V.in_chart

@[simp] theorem OpenLevelRoom.pullback_apply (V : OpenLevelRoom M q) (s : S) :
    V.pullback s = M.charts.chart (M.into q) (M.into s) := rfl

theorem OpenLevelRoom.pullback_symm_apply (V : OpenLevelRoom M q) (z : Four) :
    letI : Nonempty S := ⟨q⟩
    V.pullback.symm z = invFun M.into ((M.charts.chart (M.into q)).symm z) := rfl

end Pullback

def sourceTransition (χ : NativeChart) {c : OpenPartialHomeomorph Sphere2 ℂ} {p : Sphere2}
    (A : LocalAdmission SphereModel c p) : EuclideanChange ℂ :=
  χ.e.symm.trans A.restriction

theorem sourceTransition_source (χ : NativeChart) {c : OpenPartialHomeomorph Sphere2 ℂ}
    {p : Sphere2} (A : LocalAdmission SphereModel c p) :
    (sourceTransition χ A).source = χ.e.target ∩ (χ.e.symm ⁻¹' A.room) := by
  change χ.e.target ∩ (χ.e.symm ⁻¹' A.restriction.source) = _
  rw [A.restriction_source]

theorem sourceTransition_apply (χ : NativeChart) {c : OpenPartialHomeomorph Sphere2 ℂ}
    {p : Sphere2} (A : LocalAdmission SphereModel c p) (z : ℂ) :
    sourceTransition χ A z = c (χ.e.symm z) := rfl

theorem sourceTransition_symm_apply (χ : NativeChart) {c : OpenPartialHomeomorph Sphere2 ℂ}
    {p : Sphere2} (A : LocalAdmission SphereModel c p) (z : ℂ) :
    (sourceTransition χ A).symm z = χ.e (c.symm z) := rfl

section Ambient
variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 4) S]
    {M : IntersectionAmbient S} {q : S}

def ambientTransition (V : OpenLevelRoom M q) (A : LocalAdmission (𝓡∂ 4) V.pullback q)
    (e : LevelChart (S := S)) : EuclideanChange Four :=
  A.restriction.symm.trans e

theorem ambientTransition_source (V : OpenLevelRoom M q)
    (A : LocalAdmission (𝓡∂ 4) V.pullback q) (e : LevelChart (S := S)) :
    (ambientTransition V A e).source = (V.pullback '' A.room) ∩ (V.pullback.symm ⁻¹' e.source) := by
  change A.restriction.target ∩ (V.pullback.symm ⁻¹' e.source) = _
  rw [A.restriction_target]

theorem ambientTransition_apply (V : OpenLevelRoom M q)
    (A : LocalAdmission (𝓡∂ 4) V.pullback q) (e : LevelChart (S := S)) (z : Four) :
    ambientTransition V A e z = e (V.pullback.symm z) := rfl

theorem ambientTransition_symm_apply (V : OpenLevelRoom M q)
    (A : LocalAdmission (𝓡∂ 4) V.pullback q) (e : LevelChart (S := S)) (z : Four) :
    (ambientTransition V A e).symm z = M.charts.chart (M.into q) (M.into (e.symm z)) := rfl

end Ambient
end Poincare4D.H3.OriginalCorner
