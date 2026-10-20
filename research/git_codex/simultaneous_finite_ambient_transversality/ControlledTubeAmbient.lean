import ControlledNormalProducts

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.SimultaneousFiniteAmbientTransversality
open ActualTubeParallelAmbientIsotopy ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
  NormalTubeParallelTransversality ActualMorseSphereNormalFraming

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r ρ : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)

/-- A genuinely smaller core of the ORIGINAL old whole tube. -/
def controlledTubeCore (ρ : ℝ) : Set X :=
  NormalTubeParallelTransversality.wholeTube O T '' normalClosedProduct (r:=r) (3*ρ/4)

theorem controlledTubeCore_subset (ρ : ℝ) : controlledTubeCore O T ρ⊆O := by
  rintro x ⟨w,_hw,rfl⟩
  exact (T w).property

theorem controlledTubeCore_compact (hρ : 0<ρ) (hρr : ρ≤r) :
    IsCompact (controlledTubeCore O T ρ) :=
  (normalClosedProduct_compact (r:=r) (δ:=3*ρ/4) (by linarith)).image
    (wholeTube_continuous O T)

theorem old_zero_mem_controlledTubeCore (hρ : 0<ρ) (hr : 0<r) (u : CellBoundary 3) :
    tubeZeroSphere hr O T u∈controlledTubeCore O T ρ := by
  refine ⟨(⟨0,by simpa using hr⟩,u),?_,rfl⟩
  change ‖(0:E2)‖≤3*ρ/4
  simp only [norm_zero]
  linarith

variable (hρ : 0<ρ) (hρr : ρ≤r) (a : E2)

/-- Smaller-cutoff actual dynamics in the SAME ORIGINAL tube coordinates. -/
def controlledTubeDiffeomorph (t : ℝ) : O ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ O :=
  T.symm.trans ((controlledNormalProductDiffeomorph hρ hρr a t).trans T)

theorem controlledTube_stationary (x : O) (hx : x.val∉controlledTubeCore O T ρ) (t : ℝ) :
    controlledTubeDiffeomorph O T hρ hρr a t x=x := by
  have hn : 3*ρ/4≤‖(T.symm x).1.val‖ := by
    by_contra! hh
    apply hx
    exact ⟨T.symm x,hh.le,congrArg Subtype.val (T.apply_symm_apply x)⟩
  change T (controlledNormalProductDiffeomorph hρ hρr a t (T.symm x))=x
  rw [controlledNormalProduct_stationary hρ hρr a _ hn,T.apply_symm_apply]

theorem controlledTube_zero (x : O) : controlledTubeDiffeomorph O T hρ hρr a 0 x=x := by
  change T (controlledNormalProductDiffeomorph hρ hρr a 0 (T.symm x))=x
  rw [controlledNormalProduct_zero,T.apply_symm_apply]

theorem controlledTube_joint_smooth :
    ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) (𝓡∂ 4) ∞
      (fun p : O×ℝ=>controlledTubeDiffeomorph O T hρ hρr a p.2 p.1) :=
  T.contMDiff.comp ((controlledNormalProduct_joint_smooth hρ hρr a).comp
    ((T.symm.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))

variable [T2Space X]

/-- Actual same-X ambient maps with internally narrowed genuine support. -/
def controlledTubeAmbient (t : ℝ) : X ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ X :=
  extendCompactDiffeomorph O (controlledTubeDiffeomorph O T hρ hρr a t)
    (controlledTubeCore O T ρ) (controlledTubeCore_compact O T hρ hρr).isClosed
    (controlledTubeCore_subset O T ρ)
    (fun x hx=>controlledTube_stationary O T hρ hρr a x hx t)

theorem controlledTubeAmbient_stationary (x : X) (hx : x∉controlledTubeCore O T ρ) (t : ℝ) :
    controlledTubeAmbient O T hρ hρr a t x=x :=
  identityExtension_off O (controlledTubeDiffeomorph O T hρ hρr a t)
    (controlledTubeCore O T ρ) (fun y hy=>controlledTube_stationary O T hρ hρr a y hy t) x hx

theorem controlledTubeAmbient_zero (x : X) : controlledTubeAmbient O T hρ hρr a 0 x=x := by
  by_cases hx : x∈O
  · change identityExtension O (controlledTubeDiffeomorph O T hρ hρr a 0) x=x
    rw [show x=(⟨x,hx⟩ : O).val from rfl,identityExtension_on,controlledTube_zero]
  · exact controlledTubeAmbient_stationary O T hρ hρr a x
      (fun h=>hx (controlledTubeCore_subset O T ρ h)) 0

theorem controlledTubeAmbient_joint_smooth :
    ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) (𝓡∂ 4) ∞
      (fun p : X×ℝ=>controlledTubeAmbient O T hρ hρr a p.2 p.1) :=
  identityExtension_joint_smooth O (controlledTubeDiffeomorph O T hρ hρr a)
    (controlledTubeCore O T ρ) (controlledTubeCore_compact O T hρ hρr).isClosed
    (controlledTubeCore_subset O T ρ)
    (fun t x hx=>controlledTube_stationary O T hρ hρr a x hx t)
    (controlledTube_joint_smooth O T hρ hρr a)

/-- Actual endpoint in the ORIGINAL unrescaled normal coordinate. -/
theorem controlledTubeAmbient_one_zero (hr : 0<r) (a' : NormalBall r)
    (ha' : ‖a'.val‖<ρ/4) (u : CellBoundary 3) :
    controlledTubeAmbient O T hρ hρr a'.val 1 (tubeZeroSphere hr O T u)=normalSlice O T a' u := by
  change identityExtension O (controlledTubeDiffeomorph O T hρ hρr a'.val 1)
    (T (⟨0,by simpa using hr⟩,u)).val=normalSlice O T a' u
  rw [identityExtension_on]
  change (T (controlledNormalProductDiffeomorph hρ hρr a'.val 1
    (T.symm (T (⟨0,by simpa using hr⟩,u))))).val=(T (a',u)).val
  rw [T.symm_apply_apply]
  congr 2
  apply Prod.ext
  · apply Subtype.ext
    change normalPlaneFlow ρ hρ a'.val 0 1=a'.val
    simpa only [one_smul] using normalPlaneFlow_zero_segment ρ hρ a'.val ha' 1
      ⟨by norm_num,by norm_num⟩
  · rfl

end Poincare4D.SimultaneousFiniteAmbientTransversality
