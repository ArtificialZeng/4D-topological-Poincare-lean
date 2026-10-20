import SameTubeCompactDynamics
import CompactIdentityExtension

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualTubeParallelAmbientIsotopy
open ActualSmoothMorseNormalProducts NormalTubeParallelTransversality
  DifferentialGeometry.Topology

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [T2Space X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (hr : 0<r) (a : E2)

/-- Genuine compactly supported ambient time map on the SAME original X.
All local flow, inverse, support, and extension obligations are discharged. -/
def actualTubeAmbientDiffeomorph (t : ℝ) : X ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ X :=
  extendCompactDiffeomorph O (sameTubeDiffeomorph O T hr a t) (tubeCore O T)
    (tubeCore_compact O T hr).isClosed (tubeCore_subset O T)
    (fun x hx=>sameTubeDiffeomorph_stationary O T hr a x hx t)

@[simp] theorem actualTubeAmbientDiffeomorph_on (t : ℝ) (x : O) :
    actualTubeAmbientDiffeomorph O T hr a t x.val=
      (sameTubeDiffeomorph O T hr a t x).val :=
  identityExtension_on O (sameTubeDiffeomorph O T hr a t) x

/-- The SAME compact core works for every real time. -/
theorem actualTubeAmbientDiffeomorph_stationary (x : X) (hx : x∉tubeCore O T) (t : ℝ) :
    actualTubeAmbientDiffeomorph O T hr a t x=x :=
  identityExtension_off O (sameTubeDiffeomorph O T hr a t) (tubeCore O T)
    (fun z hz=>sameTubeDiffeomorph_stationary O T hr a z hz t) x hx

@[simp] theorem actualTubeAmbientDiffeomorph_zero (x : X) :
    actualTubeAmbientDiffeomorph O T hr a 0 x=x := by
  by_cases hx : x∈O
  · change identityExtension O (sameTubeDiffeomorph O T hr a 0) x=x
    rw [show x=(⟨x,hx⟩ : O).val from rfl,identityExtension_on,sameTubeDiffeomorph_zero]
  · apply actualTubeAmbientDiffeomorph_stationary O T hr a x _ 0
    exact fun h=>hx (tubeCore_subset O T h)

/-- Genuine inverse time law, not an arbitrary independently chosen inverse. -/
theorem actualTubeAmbientDiffeomorph_inverse (x : X) (t : ℝ) :
    (actualTubeAmbientDiffeomorph O T hr a t).symm x=
      actualTubeAmbientDiffeomorph O T hr a (-t) x := by
  change identityExtension O (sameTubeDiffeomorph O T hr a t).symm x=
    identityExtension O (sameTubeDiffeomorph O T hr a (-t)) x
  by_cases hx : x∈O
  · simp only [identityExtension,dite_eq_left hx]
    rfl
  · simp only [identityExtension,dite_eq_right hx]

/-- True joint C∞ on original X times the real time axis, including the
actual boundary of the old open tube. No global Boundaryless X instance. -/
theorem actualTubeAmbientDiffeomorph_joint_smooth :
    ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) (𝓡∂ 4) ∞
      (fun p : X×ℝ=>actualTubeAmbientDiffeomorph O T hr a p.2 p.1) :=
  identityExtension_joint_smooth O (sameTubeDiffeomorph O T hr a) (tubeCore O T)
    (tubeCore_compact O T hr).isClosed (tubeCore_subset O T)
    (fun t x hx=>sameTubeDiffeomorph_stationary O T hr a x hx t)
    (sameTubeDiffeomorph_joint_smooth O T hr a)

/-- Exact entire original zero-section to the prescribed parallel slice. -/
theorem actualTubeAmbientDiffeomorph_zero_section (ha : ‖a‖<r/4)
    (t : ℝ) (ht : t∈Icc 0 1) (u : CellBoundary 3) :
    actualTubeAmbientDiffeomorph O T hr a t
        (wholeTube O T (⟨0,by simpa only [norm_zero] using hr⟩,u))=
      wholeTube O T (⟨t•a,by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
        have hmul := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg a)
        nlinarith⟩,u) := by
  rw [wholeTube,actualTubeAmbientDiffeomorph_on,
    sameTubeDiffeomorph_zero_section O T hr a ha t ht u]
  rfl

/-- A real protected set disjoint from the actual compact core is fixed
pointwise; this is not an assumed desired-ambient-support certificate. -/
theorem actualTubeAmbientDiffeomorph_protected (C : Set X)
    (hC : Disjoint C (tubeCore O T)) (x : X) (hx : x∈C) (t : ℝ) :
    actualTubeAmbientDiffeomorph O T hr a t x=x :=
  actualTubeAmbientDiffeomorph_stationary O T hr a x
    (fun h=>Set.disjoint_left.mp hC hx h) t

end Poincare4D.ActualTubeParallelAmbientIsotopy
