import NormalClearingTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff
namespace Poincare4D.ActualClearingNormalDataPushforward
open CoreNormalImmersionAtlas.DifferentialNormalComplement
open CoreNormalImmersionAtlas.WholeDoubleChart

variable {N Y X : Type*} [TopologicalSpace N] [TopologicalSpace Y] [TopologicalSpace X]

/-- The inverse of the open embedding is used only at actual image points.
Because its source is all of Y, coordinate equality holds for the entire
branch function, including values outside a source chart's distinguished set. -/
theorem branchCoordinates_openEmbedding [Nonempty Y]
    (e : Y → X) (he : IsOpenEmbedding e) (f : C(N,Y)) (g : C(N,X))
    (hf : ∀ x, g x = e (f x)) (a : OpenPartialHomeomorph ℂ N)
    (c : OpenPartialHomeomorph Ambient Y) :
    branchCoordinates g a (c.trans (he.toOpenPartialHomeomorph e)) =
      branchCoordinates f a c := by
  funext z
  change c.symm ((he.toOpenPartialHomeomorph e).symm (g (a z))) = c.symm (f (a z))
  rw [hf, he.toOpenPartialHomeomorph_left_inv e]

/-- Retains both actual source charts and the full original double fiber. -/
theorem doubleDataPushforwardTarget_holds : doubleDataPushforwardTarget := by
  intro N Y X _ _ _ e he f g hf y h
  let : Nonempty Y := ⟨y⟩
  obtain ⟨a,b,c,ha,hb,hc,hfa,hfb,hcy,hfiber,hA,hB,htrans⟩ := h
  let d := c.trans (he.toOpenPartialHomeomorph e)
  have hd : (0:Ambient) ∈ d.source := by
    simpa only [d, OpenPartialHomeomorph.trans_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, inter_univ] using hc
  have hdc : d 0 = e y := by
    change (he.toOpenPartialHomeomorph e) (c 0) = e y
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply, hcy]
  have hAeq := branchCoordinates_openEmbedding e he f g hf a c
  have hBeq := branchCoordinates_openEmbedding e he f g hf b c
  refine ⟨a,b,d,ha,hb,hd,(hf _).trans (congrArg e hfa),
    (hf _).trans (congrArg e hfb),hdc,?_,?_,?_,?_⟩
  · intro x hx
    exact hfiber x (he.injective ((hf x).symm.trans hx))
  · change ContDiffAt ℝ 1 (branchCoordinates g a (c.trans (he.toOpenPartialHomeomorph e))) 0
    rw [hAeq]
    exact hA
  · change ContDiffAt ℝ 1 (branchCoordinates g b (c.trans (he.toOpenPartialHomeomorph e))) 0
    rw [hBeq]
    exact hB
  · change Function.Bijective (((fderiv ℝ
      (branchCoordinates g a (c.trans (he.toOpenPartialHomeomorph e))) 0).coprod
        (fderiv ℝ (branchCoordinates g b (c.trans (he.toOpenPartialHomeomorph e))) 0)) :
        Ambient → Ambient)
    rw [hAeq,hBeq]
    exact htrans

/-- Retains the actual regular source chart and complete single central fiber. -/
theorem regularDataPushforwardTarget_holds : regularDataPushforwardTarget := by
  intro N Y X _ _ _ e he f g hf y h
  let : Nonempty Y := ⟨y⟩
  obtain ⟨a,c,ha,hc,hfa,hcy,hfiber,hA,hinj⟩ := h
  let d := c.trans (he.toOpenPartialHomeomorph e)
  have hd : (0:Ambient) ∈ d.source := by
    simpa only [d, OpenPartialHomeomorph.trans_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, inter_univ] using hc
  have hdc : d 0 = e y := by
    change (he.toOpenPartialHomeomorph e) (c 0) = e y
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply, hcy]
  have hAeq := branchCoordinates_openEmbedding e he f g hf a c
  refine ⟨a,d,ha,hd,(hf _).trans (congrArg e hfa),hdc,?_,?_,?_⟩
  · intro x hx
    exact hfiber x (he.injective ((hf x).symm.trans hx))
  · change ContDiffAt ℝ 1 (branchCoordinates g a (c.trans (he.toOpenPartialHomeomorph e))) 0
    rw [hAeq]
    exact hA
  · change Function.Injective (fderiv ℝ
      (branchCoordinates g a (c.trans (he.toOpenPartialHomeomorph e))) 0)
    rw [hAeq]
    exact hinj

/-- The SAME finite exceptional source set works after the open inclusion. -/
theorem normalData_openEmbedding
    (e : Y → X) (he : IsOpenEmbedding e) (f : C(N,Y)) (g : C(N,X))
    (hf : ∀ x, g x = e (f x)) (h : normalData f) : normalData g := by
  obtain ⟨A,hA,hu,hd⟩ := h
  refine ⟨A,hA,?_,?_⟩
  · intro x hx y hy
    exact hu x hx y (he.injective ((hf y).symm.trans (hy.trans (hf x))))
  · intro x hx
    rw [hf x]
    exact doubleDataPushforwardTarget_holds N Y X e he f g hf (f x) (hd x hx)

end Poincare4D.ActualClearingNormalDataPushforward
#print axioms Poincare4D.ActualClearingNormalDataPushforward.doubleDataPushforwardTarget_holds
#print axioms Poincare4D.ActualClearingNormalDataPushforward.regularDataPushforwardTarget_holds
#print axioms Poincare4D.ActualClearingNormalDataPushforward.normalData_openEmbedding
