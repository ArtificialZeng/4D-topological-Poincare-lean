import ActualLevelSimultaneousEnds

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.SimultaneousFiniteAmbientTransversality
open ActualTubeParallelAmbientIsotopy ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
  NormalTubeParallelTransversality ActualMorseSphereNormalFraming TransverseSphereIntersections

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Actual inverse of the finite composition is jointly C∞ in point and
time, from the true inverse of each local time map. -/
theorem finiteAmbientCompose_joint_inverse_smooth {ι : Type}
    (Ψ : ι→ℝ→X ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ X)
    (hsm : ∀i,ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) (𝓡∂ 4) ∞
      (fun p : X×ℝ=>(Ψ i p.2).symm p.1)) (l : List ι) :
    ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) (𝓡∂ 4) ∞
      (fun p : X×ℝ=>(finiteAmbientCompose Ψ l p.2).symm p.1) := by
  induction l with
  | nil=>exact contMDiff_fst
  | cons i l ih=>exact (hsm i).comp (ih.prodMk contMDiff_snd)

variable [T2Space X]

/-- Negative time is the true inverse in the ORIGINAL tube even though the
cutoff radius was genuinely made smaller. -/
theorem controlledTubeAmbient_inverse {r ρ : ℝ} (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
    (hρ : 0<ρ) (hρr : ρ≤r) (a : E2) (t : ℝ) (x : X) :
    (controlledTubeAmbient O T hρ hρr a t).symm x=controlledTubeAmbient O T hρ hρr a (-t) x := by
  change identityExtension O (controlledTubeDiffeomorph O T hρ hρr a t).symm x=
    identityExtension O (controlledTubeDiffeomorph O T hρ hρr a (-t)) x
  by_cases hx : x∈O
  · simp only [identityExtension,dite_eq_left hx]
    rfl
  · simp only [identityExtension,dite_eq_right hx]

variable {ι κ : Type} [Fintype ι]
  {r : ι→ℝ} {O : ι→Opens X}
  {T : ∀i,NormalSphereProduct (r i) ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O i}
  {C : Set X} {f : κ→CellBoundary 3→X} {ε : ι→ℝ}
  (D : FiniteParallelData r O T C f ε)

omit [Fintype ι] in
theorem localAmbient_joint_inverse_smooth (i : ι) :
    ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) (𝓡∂ 4) ∞
      (fun p : X×ℝ=>(localAmbient D i p.2).symm p.1) := by
  have hsm := controlledTubeAmbient_joint_smooth (O i) (T i)
    (D.supports.positive i) (D.supports.le_old i) (D.normal i).val
  have hcomp := hsm.comp (contMDiff_fst.prodMk (contMDiff_snd.neg))
  simpa only [localAmbient,controlledTubeAmbient_inverse,Function.comp_def] using hcomp

/-- Both directions of the ONE SAME ambient family are jointly C∞. -/
theorem simultaneousAmbient_joint_inverse_smooth :
    ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) (𝓡∂ 4) ∞
      (fun p : X×ℝ=>(simultaneousAmbient D p.2).symm p.1) :=
  finiteAmbientCompose_joint_inverse_smooth (localAmbient D)
    (localAmbient_joint_inverse_smooth D) _

/-- Actual time-preserving ambient product diffeomorphism. This explicitly
certifies the full isotopy, including genuine joint regularity of the inverse,
not merely separate time maps or separate existential local motions. -/
def simultaneousProductDiffeomorph :
    (X×ℝ) ≃ₘ⟮(𝓡∂ 4).prod 𝓘(ℝ,ℝ),(𝓡∂ 4).prod 𝓘(ℝ,ℝ)⟯ (X×ℝ) where
  toFun p := (simultaneousAmbient D p.2 p.1,p.2)
  invFun p := ((simultaneousAmbient D p.2).symm p.1,p.2)
  left_inv p := Prod.ext ((simultaneousAmbient D p.2).symm_apply_apply p.1) rfl
  right_inv p := Prod.ext ((simultaneousAmbient D p.2).apply_symm_apply p.1) rfl
  contMDiff_toFun := (simultaneousAmbient_joint_smooth D).prodMk contMDiff_snd
  contMDiff_invFun := (simultaneousAmbient_joint_inverse_smooth D).prodMk contMDiff_snd

@[simp] theorem simultaneousProductDiffeomorph_time (p : X×ℝ) :
    (simultaneousProductDiffeomorph D p).2=p.2 := rfl

@[simp] theorem simultaneousProductDiffeomorph_point (p : X×ℝ) :
    (simultaneousProductDiffeomorph D p).1=simultaneousAmbient D p.2 p.1 := rfl

end Poincare4D.SimultaneousFiniteAmbientTransversality
