import CappedBoundary
import DifferentialGeometry.Topology.Morse.Defs
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! True vertical derivatives on products with a closed interval and on the
literal capped cobordism. The native tangent vector 1 on Icc is used;
it is not identified with a constant Euclidean coordinate at both ends. -/
noncomputable section
set_option autoImplicit false
open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ProperVerticalMorse
open DifferentialGeometry.Topology.Morse ProperCobordism

private theorem affine_vertical_deriv (c a : ℝ) (t : unitInterval) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ,ℝ) (fun u : unitInterval => c+a*(u:ℝ)) t 1=a := by
  let q : ℝ → ℝ := fun r => c+a*r
  have hq : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ q :=
    contMDiff_const.add (contMDiff_const.mul contMDiff_id)
  have hD : HasDerivAt q a (t:ℝ) := by
    simpa [q] using ((hasDerivAt_id (t:ℝ)).const_mul a).const_add c
  change mfderiv (𝓡∂ 1) 𝓘(ℝ,ℝ) (q ∘ (Subtype.val : unitInterval → ℝ)) t 1=a
  rw [mfderiv_comp t (hq.mdifferentiableAt (by simp))
    ((contMDiff_subtypeVal_Icc (x := 0) (y := 1) (n := ∞)).mdifferentiableAt (by simp))]
  change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) q (t:ℝ)
    (mfderiv (𝓡∂ 1) 𝓘(ℝ,ℝ) (Subtype.val : unitInterval → ℝ) t 1)=a
  rw [mfderiv_subtypeVal_Icc_one,mfderiv_eq_fderiv,hD.hasFDerivAt.fderiv]
  change (1:ℝ)*a=a
  exact one_mul a

section Generic
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ E H}

private theorem noncritical_of_vertical_germ {g : X → ℝ} {z : X}
    (hg : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ g z) {v : unitInterval → X}
    (hv : ContMDiff (𝓡∂ 1) I ∞ v) (t : unitInterval) (hvt : v t=z)
    (c a : ℝ) (ha : a≠0)
    (heq : (g ∘ v) =ᶠ[𝓝 t] fun u : unitInterval => c+a*(u:ℝ)) :
    ¬IsCriticalPointAt I g z := by
  subst z
  intro hc
  have hd : MDifferentiableAt I 𝓘(ℝ,ℝ) g (v t) := hg.mdifferentiableAt (by simp)
  have hz : mfderiv (𝓡∂ 1) 𝓘(ℝ,ℝ) (g ∘ v) t=0 := by
    rw [mfderiv_comp t hd (hv.mdifferentiableAt (by simp))]
    rw [show mfderiv I 𝓘(ℝ,ℝ) g (v t)=0 from hc,ContinuousLinearMap.zero_comp]
  have he := congrArg (fun L : TangentSpace (𝓡∂ 1) t →L[ℝ] ℝ => L 1) (heq.mfderiv_eq (I := 𝓡∂ 1) (I' := 𝓘(ℝ,ℝ)))
  change mfderiv (𝓡∂ 1) 𝓘(ℝ,ℝ) (g ∘ v) t 1=
    mfderiv (𝓡∂ 1) 𝓘(ℝ,ℝ) (fun u : unitInterval => c+a*(u:ℝ)) t 1 at he
  rw [hz,zero_apply,affine_vertical_deriv] at he
  exact ha he.symm

/-- Every smooth product function with nonzero vertical slope is natively
noncritical, INCLUDING both entire interval faces. No boundaryless product
or hand-chosen orientation of the interval tangent is assumed. -/
theorem product_vertical_noncritical {f : X → ℝ}
    (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) (a : ℝ) (ha : a≠0) (z : X×unitInterval) :
    ¬IsCriticalPointAt (I.prod (𝓡∂ 1))
      (fun p : X×unitInterval => f p.1+a*(p.2:ℝ)) z := by
  have hF : ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞
      (fun p : X×unitInterval => f p.1+a*(p.2:ℝ)) :=
    (hf.comp contMDiff_fst).add
      (contMDiff_const.mul (contMDiff_subtypeVal_Icc.comp contMDiff_snd))
  exact noncritical_of_vertical_germ hF.contMDiffAt
    (contMDiff_const.prodMk contMDiff_id) z.2 rfl (f z.1) a ha Filter.EventuallyEq.rfl
end Generic

section Capped
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Type*} [TopologicalSpace P] [ChartedSpace E P] (U : Opens P)
attribute [local instance] CappedBoundary.cappedChartedSpace

private def middleTime (t u : unitInterval) : unitInterval :=
  ⟨((t:ℝ)+(u:ℝ))/2,by constructor <;> linarith [t.property.1,t.property.2,u.property.1,u.property.2]⟩

/-- A genuine global vertical test curve through ANY actual capped point.
The compressed interval stays below 1 unless the base is in the cap. -/
private def vertical (z : CappedCylinder (U : Set P)) (u : unitInterval) : CappedCylinder (U : Set P) :=
  ⟨(z.val.1,middleTime z.val.2 u),by
    rcases z.property with ht|hp
    · left
      change ((z.val.2:ℝ)+(u:ℝ))/2<1
      have ht' : (z.val.2:ℝ)<1 := ht
      linarith [u.property.2]
    · exact Or.inr hp⟩

private theorem smooth_vertical (z : CappedCylinder (U : Set P)) :
    ContMDiff (𝓡∂ 1) ((𝓘(ℝ,E)).prod (𝓡∂ 1)) ∞ (vertical U z) := by
  have ht : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (middleTime z.val.2) := by
    have hs : ContMDiff (𝓡∂ 1) 𝓘(ℝ,ℝ) ∞
        (fun u : unitInterval => ((z.val.2:ℝ)+(u:ℝ))/2) :=
      (contMDiff_const.add (contMDiff_subtypeVal_Icc (x := 0) (y := 1) (n := ∞))).div_const 2
    exact contMDiff_iff_comp_subtypeVal_Icc.mpr ⟨hs.continuous.subtype_mk _,hs⟩
  apply (ContMDiff.subtypeVal_comp_iff (CappedBoundary.cappedOpen U) _).mp
  exact contMDiff_const.prodMk ht

private theorem vertical_at (z : CappedCylinder (U : Set P)) : vertical U z z.val.2=z := by
  apply Subtype.ext
  refine Prod.ext rfl (Subtype.ext ?_)
  change ((z.val.2:ℝ)+(z.val.2:ℝ))/2=(z.val.2:ℝ)
  ring

/-- Germ agreement with the literal bottom product formula forces a true
nonzero derivative. No smoothness of the bare base function is needed here:
the tested whole function g is smooth, and the vertical base is constant. -/
theorem capped_bottom_germ_noncritical {g : CappedCylinder (U : Set P) → ℝ}
    (hg : ContMDiff ((𝓘(ℝ,E)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g)
    (fBottom : P → ℝ) (z : CappedCylinder (U : Set P))
    (heq : g =ᶠ[𝓝 z] fun x => fBottom x.val.1+(x.val.2:ℝ)) :
    ¬IsCriticalPointAt ((𝓘(ℝ,E)).prod (𝓡∂ 1)) g z := by
  apply noncritical_of_vertical_germ hg.contMDiffAt (smooth_vertical (E := E) U z)
    z.val.2 (vertical_at U z) (fBottom z.val.1+(z.val.2:ℝ)/2) (1/2) (by norm_num)
  have hh : g =ᶠ[𝓝 (vertical U z z.val.2)] fun x => fBottom x.val.1+(x.val.2:ℝ) := by
    simpa only [vertical_at] using heq
  filter_upwards [hh.comp_tendsto (smooth_vertical (E := E) U z).continuous.continuousAt.tendsto] with u hu
  simp only [Function.comp_apply] at hu
  change g (vertical U z u)=_
  rw [hu]
  change fBottom z.val.1+((z.val.2:ℝ)+(u:ℝ))/2=_
  ring

/-- The actual top product formula, on its genuine open base-U region,
is natively noncritical even at the full t=1 end. -/
theorem capped_top_germ_noncritical {g : CappedCylinder (U : Set P) → ℝ}
    (hg : ContMDiff ((𝓘(ℝ,E)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g)
    (fTop : U → ℝ) (z : CappedCylinder (U : Set P)) (hzU : z.val.1∈U)
    (heq : g =ᶠ[𝓝 z] fun x => if hp : x.val.1∈U then
      fTop ⟨x.val.1,hp⟩+(1-(x.val.2:ℝ)) else 0) :
    ¬IsCriticalPointAt ((𝓘(ℝ,E)).prod (𝓡∂ 1)) g z := by
  apply noncritical_of_vertical_germ hg.contMDiffAt (smooth_vertical (E := E) U z)
    z.val.2 (vertical_at U z) (fTop ⟨z.val.1,hzU⟩+1-(z.val.2:ℝ)/2) (-1/2) (by norm_num)
  have hh : g =ᶠ[𝓝 (vertical U z z.val.2)] fun x => if hp : x.val.1∈U then
      fTop ⟨x.val.1,hp⟩+(1-(x.val.2:ℝ)) else 0 := by
    simpa only [vertical_at] using heq
  filter_upwards [hh.comp_tendsto (smooth_vertical (E := E) U z).continuous.continuousAt.tendsto] with u hu
  simp only [Function.comp_apply] at hu
  change g (vertical U z u)=_
  rw [hu]
  change (if hp : z.val.1∈U then fTop ⟨z.val.1,hp⟩+(1-((z.val.2:ℝ)+(u:ℝ))/2) else 0)=_
  rw [dite_eq_left hzU]
  ring

end Capped
end Poincare4D.ProperVerticalMorse
