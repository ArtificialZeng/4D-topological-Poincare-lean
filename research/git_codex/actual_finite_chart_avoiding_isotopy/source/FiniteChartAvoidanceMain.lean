import FiniteChartAvoidanceRaw
import ChartIsotopy

noncomputable section
set_option autoImplicit false
universe u
namespace Poincare4D.ActualFiniteChartAvoidingIsotopy
open Set Metric
open GlobalSelfPlumbing (Ambient)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)
open ActualSupportedTranslation ActualSupportedCutoffIsotopy

/-- Construct the supported local isotopy and extend it through the literal
original finite-plumbing chart. No ambient homeomorphism/isotopy is an input. -/
theorem finiteChartAvoidanceTarget_holds : finiteChartAvoidanceTarget.{u} := by
  intro n sign i ι κ _ _ a I b J c r R ε hr hR hε hball hI hJ ha hb hAs hBs hloc
  obtain ⟨ρ,v,h,hρ,hv,hiso,havoid⟩ := compactIsotopyAvoidanceTarget_holds Ambient
    ActualArcAnnulusBadDifferenceProof.finrank_complex_sq ι κ a I b J c r R ε
    hr hR hε hI hJ ha hb hloc
  have hlocalfix : ∀ t x, x ∉ closedBall c R → h t x = x := by
    intro t x hx
    apply (hiso.2.2.2.2.2 t x ?_).1
    intro hs
    exact hx (ball_subset_closedBall (hρ.2.2.2.2 hs))
  obtain ⟨hmem,hmem',H,hmark,hmark',hcont,hcont',hzero,hcomp,hfix,hclosure,hbd,himage,hdis,htail⟩ :=
    ActualFiniteChartIsotopyProof.finiteChartIsotopyTarget_holds n sign i (closedBall c R)
      (isCompact_closedBall c R) hball h hlocalfix
      hiso.2.2.2.1.continuous hiso.2.2.2.2.1.continuous (hiso.2.1 0 le_rfl)
  refine ⟨ρ,v,h,hmem,hmem',H,hρ,hv,hiso,hmark,hmark',hcont,hcont',hzero,
    htail hiso.2.2.1,hcomp,hfix,hclosure,hbd,himage,?_⟩
  intro j k
  apply hdis 1 (a j '' I j) (b k '' J k) (hAs j) (hBs k)
  simpa only [image_image,Function.comp_def] using havoid j k

theorem exact_consumer : finiteChartAvoidanceTarget.{u} :=
  exactRaw finiteChartAvoidanceTarget_holds

end Poincare4D.ActualFiniteChartAvoidingIsotopy
