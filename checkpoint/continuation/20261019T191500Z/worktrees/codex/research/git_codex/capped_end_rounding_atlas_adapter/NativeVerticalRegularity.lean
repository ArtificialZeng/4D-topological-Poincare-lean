import ActualEndBoxFamily
import Mathlib.Geometry.Manifold.Instances.Icc

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.CappedEndRounding
open DifferentialGeometry.Topology.Morse ProperCobordism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Type*} [TopologicalSpace P] [ChartedSpace E P] (U : Opens P)
attribute [local instance] CappedBoundary.cappedChartedSpace

/-- A real vertical test curve in the unchanged capped space. -/
def verticalCurve (z : CappedCylinder (U : Set P)) (u : unitInterval) :
    CappedCylinder (U : Set P) :=
  ⟨(z.val.1, ⟨((z.val.2:ℝ)+(u:ℝ))/2, by
    constructor <;> linarith [z.val.2.property.1,z.val.2.property.2,u.property.1,u.property.2]⟩), by
    rcases z.property with ht | hp
    · left
      change ((z.val.2:ℝ)+(u:ℝ))/2 < 1
      have ht' : (z.val.2:ℝ)<1 := ht
      linarith [u.property.2]
    · exact Or.inr hp⟩

@[simp] theorem verticalCurve_at (z : CappedCylinder (U : Set P)) :
    verticalCurve U z z.val.2=z := by
  apply Subtype.ext
  refine Prod.ext rfl (Subtype.ext ?_)
  change ((z.val.2:ℝ)+(z.val.2:ℝ))/2=(z.val.2:ℝ)
  ring

theorem contMDiff_verticalCurve (z : CappedCylinder (U : Set P)) :
    ContMDiff (𝓡∂ 1) ((𝓘(ℝ,E)).prod (𝓡∂ 1)) ∞ (verticalCurve U z) := by
  have hs : ContMDiff (𝓡∂ 1) 𝓘(ℝ,ℝ) ∞
      (fun u : unitInterval => ((z.val.2:ℝ)+(u:ℝ))/2) :=
    (contMDiff_const.add (contMDiff_subtypeVal_Icc (x:=0) (y:=1) (n:=∞))).div_const 2
  have ht : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞
      (fun u : unitInterval => (verticalCurve U z u).val.2) :=
    contMDiff_iff_comp_subtypeVal_Icc.mpr ⟨hs.continuous.subtype_mk _,hs⟩
  apply (ContMDiff.subtypeVal_comp_iff (CappedBoundary.cappedOpen U) _).mp
  exact contMDiff_const.prodMk ht

/-- A nonzero physical-time derivative gives a nonzero derivative in the
ORIGINAL interval atlas, including both boundary faces. -/
theorem noncritical_of_vertical_derivative
    (F : CappedCylinder (U : Set P) → ℝ) (z : CappedCylinder (U : Set P))
    (hF : ContMDiffAt ((𝓘(ℝ,E)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ F z)
    (q : ℝ → ℝ) (a : ℝ) (ha : a≠0) (hq : HasDerivAt q a (z.val.2:ℝ))
    (heq : ∀u, F (verticalCurve U z u)=q (((z.val.2:ℝ)+(u:ℝ))/2)) :
    ¬IsCriticalPointAt ((𝓘(ℝ,E)).prod (𝓡∂ 1)) F z := by
  let r : ℝ → ℝ := fun t => q (((z.val.2:ℝ)+t)/2)
  have hr : HasDerivAt r (a/2) (z.val.2:ℝ) := by
    have ht : HasDerivAt (fun t : ℝ => ((z.val.2:ℝ)+t)/2) (1/2) (z.val.2:ℝ) := by
      simpa using ((hasDerivAt_id (z.val.2:ℝ)).const_add (z.val.2:ℝ)).div_const 2
    have hq' : HasDerivAt q a (((z.val.2:ℝ)+(z.val.2:ℝ))/2) := by
      convert hq using 1; ring
    convert hq'.comp (z.val.2:ℝ) ht using 1 <;> simp [r,Function.comp_def,div_eq_mul_inv]
  have hEq : F ∘ verticalCurve U z = r ∘ (Subtype.val : unitInterval → ℝ) := by
    funext u
    exact heq u
  intro hcrit
  have hcrit' : mfderiv ((𝓘(ℝ,E)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) F (verticalCurve U z z.val.2)=0 := by
    have hc : IsCriticalPointAt ((𝓘(ℝ,E)).prod (𝓡∂ 1)) F (verticalCurve U z z.val.2) :=
      (verticalCurve_at U z).symm ▸ hcrit
    exact hc
  have hz : mfderiv (𝓡∂ 1) 𝓘(ℝ,ℝ) (F ∘ verticalCurve U z) z.val.2=0 := by
    rw [mfderiv_comp (I':=((𝓘(ℝ,E)).prod (𝓡∂ 1))) z.val.2]
    · rw [hcrit',ContinuousLinearMap.zero_comp]
    · simpa using hF.mdifferentiableAt (by simp)
    · exact (contMDiff_verticalCurve U z).mdifferentiableAt (by simp)
  rw [hEq,mfderiv_comp z.val.2 hr.differentiableAt.mdifferentiableAt
    ((contMDiff_subtypeVal_Icc (x:=0) (y:=1) (n:=∞)).mdifferentiableAt (by simp))] at hz
  have hv := congrArg (fun L => L 1) hz
  change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) r (z.val.2:ℝ)
    (mfderiv (𝓡∂ 1) 𝓘(ℝ,ℝ) (Subtype.val : unitInterval→ℝ) z.val.2 1)=0 at hv
  rw [mfderiv_subtypeVal_Icc_one,mfderiv_eq_fderiv,hr.hasFDerivAt.fderiv] at hv
  change 1*(a/2)=0 at hv
  exact ha (by linarith)

end Poincare4D.CappedEndRounding
