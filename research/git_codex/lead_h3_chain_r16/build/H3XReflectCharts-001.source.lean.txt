import R34IntersectionDefs
import Mathlib.Analysis.Complex.OperatorNorm

/-! A reflection of one sheet reverses its local signs and retains its regular locus. -/
noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContDiff ContinuousMap
namespace Poincare4D.H3X

open Thm51Rows34.R2

private abbrev reflection : Plane ≃L[ℝ] Plane := Complex.conjCLE

private abbrev reflectMap : Plane →L[ℝ] Plane := reflection
private abbrev inverseReflectMap : Plane →L[ℝ] Plane := reflection.symm

private theorem inverse_reflect_apply (z : Plane) : inverseReflectMap (reflectMap z) = z :=
  reflection.symm_apply_apply z

private theorem reflection_det :
    (reflection : Plane →L[ℝ] Plane).toLinearMap.det = -1 :=
  Complex.det_conjLIE

private theorem reflection_inv_det :
    (reflection.symm : Plane →L[ℝ] Plane).toLinearMap.det = -1 := by
  have h : (reflection : Plane →L[ℝ] Plane).toLinearMap.comp
      (reflection.symm : Plane →L[ℝ] Plane).toLinearMap = LinearMap.id := by
    ext x
    exact reflection.apply_symm_apply x
  have hh := congrArg LinearMap.det h
  rw [LinearMap.det_comp, LinearMap.det_id, reflection_det] at hh
  linarith

variable {X : Type} [TopologicalSpace X]

private def oppositeChart (e : OpenPartialHomeomorph X Plane) : OpenPartialHomeomorph X Plane :=
  e.transHomeomorph reflection.toHomeomorph

private theorem oppositeTransition (e f : OpenPartialHomeomorph X Plane) :
    (oppositeChart f : X → Plane) ∘ (oppositeChart e).symm =
      reflectMap ∘ ((f : X → Plane) ∘ e.symm) ∘ inverseReflectMap := rfl

def oppositeCharts (S : OrientedCharts Plane X) : OrientedCharts Plane X where
  regular := S.regular
  open_regular := S.open_regular
  chart x := oppositeChart (S.chart x)
  source_subset := S.source_subset
  mem_source := S.mem_source
  smooth_transition x y := by
    rw [oppositeTransition]
    have hinner : ContDiffOn ℝ ∞ (((S.chart y : X → Plane) ∘ (S.chart x).symm) ∘ inverseReflectMap)
        ((oppositeChart (S.chart x)).target ∩
          (oppositeChart (S.chart x)).symm ⁻¹' (oppositeChart (S.chart y)).source) :=
      (S.smooth_transition x y).comp
        (reflection.symm : Plane →L[ℝ] Plane).contDiff.contDiffOn (fun _ hz => hz)
    exact (reflection : Plane →L[ℝ] Plane).contDiff.comp_contDiffOn hinner
  positive_transition x y z hx hy := by
    rw [oppositeTransition]
    let e := S.chart x
    let f := S.chart y
    change z ∈ e.source at hx
    change z ∈ f.source at hy
    have hz : e z ∈ e.target ∩ e.symm ⁻¹' f.source :=
      ⟨e.map_source hx, by change e.symm (e z) ∈ f.source; simpa [e.left_inv hx] using hy⟩
    have hOpen : IsOpen (e.target ∩ e.symm ⁻¹' f.source) :=
      e.symm.continuousOn.isOpen_inter_preimage e.open_target f.open_source
    have hc : ContDiffAt ℝ ∞ ((f : X → Plane) ∘ e.symm) (e z) :=
      (S.smooth_transition x y).contDiffAt (hOpen.mem_nhds hz)
    have hd : DifferentiableAt ℝ ((f : X → Plane) ∘ e.symm) (e z) :=
      hc.differentiableAt (by simp)
    change 0 < (fderiv ℝ (reflectMap ∘ ((f : X → Plane) ∘ e.symm) ∘ inverseReflectMap)
      (reflectMap (e z))).toLinearMap.det
    have h₁ := (reflection.symm : Plane →L[ℝ] Plane).hasFDerivAt (x := reflection (e z))
    let K := fderiv ℝ ((f : X → Plane) ∘ e.symm) (e z)
    have h₂ : HasFDerivAt ((f : X → Plane) ∘ e.symm) K
        (inverseReflectMap (reflectMap (e z))) := by
      rw [inverse_reflect_apply]
      exact hd.hasFDerivAt
    have h₃ := (reflection : Plane →L[ℝ] Plane).hasFDerivAt
      (x := (((f : X → Plane) ∘ e.symm) ∘ inverseReflectMap) (reflectMap (e z)))
    have hDeriv : HasFDerivAt
        (reflectMap ∘ ((f : X → Plane) ∘ e.symm) ∘ inverseReflectMap)
        ((reflection : Plane →L[ℝ] Plane).comp (K.comp inverseReflectMap))
        (reflectMap (e z)) :=
      h₃.comp _ (h₂.comp _ h₁)
    rw [hDeriv.fderiv, ContinuousLinearMap.toLinearMap_comp,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, LinearMap.det_comp,
      reflection_det, reflection_inv_det]
    simpa using S.positive_transition x y z hx hy

variable {A : Type} [TopologicalSpace A]

private theorem sheetCoordinates_opposite (M : IntersectionAmbient X) (S : OrientedCharts Plane A)
    (g : C(A,X)) (a : A) (x : X) :
    sheetCoordinates M (oppositeCharts S) g a x =
      sheetCoordinates M S g a x ∘ inverseReflectMap := rfl

def ImmersedSurface.opposite {M : IntersectionAmbient X} {g : C(A,X)}
    (G : ImmersedSurface M g) : ImmersedSurface M g where
  source := oppositeCharts G.source
  image_regular := G.image_regular
  smooth a ha := by
    rw [sheetCoordinates_opposite]
    change ContDiffAt ℝ ∞ (sheetCoordinates M G.source g a (g a) ∘ inverseReflectMap)
      (reflectMap (G.source.chart a a))
    apply ContDiffAt.comp _ _ (reflection.symm : Plane →L[ℝ] Plane).contDiff.contDiffAt
    rw [inverse_reflect_apply]
    exact G.smooth a ha
  rank_two a ha := by
    rw [sheetCoordinates_opposite]
    change Injective (fderiv ℝ (sheetCoordinates M G.source g a (g a) ∘ inverseReflectMap)
      (reflectMap (G.source.chart a a)))
    have hd := ((G.smooth a ha).differentiableAt (by simp)).hasFDerivAt
    have hh : HasFDerivAt (sheetCoordinates M G.source g a (g a))
        (fderiv ℝ (sheetCoordinates M G.source g a (g a)) (G.source.chart a a))
        (inverseReflectMap (reflectMap (G.source.chart a a))) := by rw [inverse_reflect_apply]; exact hd
    rw [(hh.comp _ (reflection.symm : Plane →L[ℝ] Plane).hasFDerivAt).fderiv]
    exact (G.rank_two a ha).comp reflection.symm.injective

theorem opposite_second_det {B : Type} [TopologicalSpace B] {M : IntersectionAmbient X}
    {f : C(A,X)} {g : C(B,X)}
    {F : ImmersedSurface M f} {G : ImmersedSurface M g} {a : A} {b : B}
    (h : TransverseAt F G a b) :
    (intersectionDerivative F (ImmersedSurface.opposite G) a b).toLinearMap.det =
      -(intersectionDerivative F G a b).toLinearMap.det := by
  have hdiff : DifferentiableAt ℝ (sheetCoordinates M G.source g b (g b)) (G.source.chart b b) :=
    (G.smooth b h.second_regular).differentiableAt (by simp)
  have hd := hdiff.hasFDerivAt
  rw [← h.incidence] at hd
  have hderiv :
      fderiv ℝ (sheetCoordinates M (oppositeCharts G.source) g b (f a))
        ((oppositeCharts G.source).chart b b) =
      (fderiv ℝ (sheetCoordinates M G.source g b (f a)) (G.source.chart b b)).comp
        (reflection.symm : Plane →L[ℝ] Plane) := by
    rw [sheetCoordinates_opposite]
    change fderiv ℝ (sheetCoordinates M G.source g b (f a) ∘ inverseReflectMap)
      (reflectMap (G.source.chart b b)) = _
    have hh : HasFDerivAt (sheetCoordinates M G.source g b (f a))
        (fderiv ℝ (sheetCoordinates M G.source g b (f a)) (G.source.chart b b))
        (inverseReflectMap (reflectMap (G.source.chart b b))) := by rw [inverse_reflect_apply]; exact hd
    exact (hh.comp _ (reflection.symm : Plane →L[ℝ] Plane).hasFDerivAt).fderiv
  change (intersectionDerivative F (ImmersedSurface.opposite G) a b).toLinearMap.det = _
  have hmap : (intersectionDerivative F (ImmersedSurface.opposite G) a b).toLinearMap =
      (intersectionDerivative F G a b).toLinearMap.comp
        (LinearMap.id.prodMap (reflection.symm : Plane →L[ℝ] Plane).toLinearMap) := by
    unfold intersectionDerivative ImmersedSurface.opposite
    simp only [hderiv]
    apply LinearMap.ext
    intro p
    rfl
  rw [hmap, LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_id, reflection_inv_det]
  ring

theorem opposite_second_transverse {B : Type} [TopologicalSpace B] {M : IntersectionAmbient X}
    {f : C(A,X)} {g : C(B,X)}
    {F : ImmersedSurface M f} {G : ImmersedSurface M g} {a : A} {b : B}
    (h : TransverseAt F G a b) :
    TransverseAt F (ImmersedSurface.opposite G) a b :=
  ⟨h.first_regular, h.second_regular, h.incidence, by
    rw [opposite_second_det h]
    exact neg_ne_zero.mpr h.determinant_ne⟩

theorem opposite_second_sign {B : Type} [TopologicalSpace B] {M : IntersectionAmbient X}
    {f : C(A,X)} {g : C(B,X)}
    {F : ImmersedSurface M f} {G : ImmersedSurface M g} {a : A} {b : B}
    (h : TransverseAt F G a b) :
    intersectionSign F (ImmersedSurface.opposite G) a b = -intersectionSign F G a b := by
  unfold intersectionSign
  rw [opposite_second_det h]
  rcases lt_or_gt_of_ne h.determinant_ne with hn | hp
  · simp [not_lt.mpr hn.le, neg_pos.mpr hn]
  · simp [hp, not_lt.mpr (neg_nonpos.mpr hp.le)]

#print axioms opposite_second_sign
end Poincare4D.H3X
