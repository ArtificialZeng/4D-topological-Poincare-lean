import PCollInj
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas
open BoundaryPeriodicLocal (gap epsilon phaseConstant leftParameter rightParameter)

theorem continuous_mk : Continuous (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) :=
  Complex.equivRealProdCLM.symm.continuous

theorem continuous_weight : Continuous (fun p : ℝ × ℝ => smoothWeight p.1 p.2) := by
  unfold smoothWeight; fun_prop

theorem continuous_graph : Continuous (fun p : ℝ × ℝ => smoothGraph p.1 p.2) := by
  unfold smoothGraph smoothMax; fun_prop

theorem continuous_beta (negative : Bool) :
    Continuous (fun w : ℝ × ℝ × ℝ × ℝ => betaOf negative w.1 w.2) := by
  unfold betaOf imOf
  have := continuous_weight.comp (show Continuous (fun w : ℝ × ℝ × ℝ × ℝ => (w.1, w.2.1)) by fun_prop)
  simp only [Function.comp_def] at this
  fun_prop

theorem continuous_baseInv (negative : Bool) :
    Continuous (fun w : ℝ × ℝ × ℝ × ℝ => collarBaseInv negative w.1 (w.2.1, betaOf negative w.1 w.2)) := by
  have hb := continuous_beta negative
  cases negative
  · simp only [collarBaseInv, Bool.false_eq_true, ↓reduceIte]; fun_prop
  · simp only [collarBaseInv, ↓reduceIte]
    have := continuous_graph.comp (show Continuous (fun w : ℝ × ℝ × ℝ × ℝ =>
      (w.1, betaOf true w.1 w.2 - w.2.1)) by fun_prop)
    simp only [Function.comp_def] at this
    fun_prop

theorem continuous_cornerInv (negative : Bool) :
    Continuous (fun w : ℝ × ℝ × ℝ × ℝ => cornerInv negative w.1 w.2) := by
  have hb := continuous_baseInv negative
  have h1 : Continuous (fun w : ℝ × ℝ × ℝ × ℝ => (collarBaseInv negative w.1 (w.2.1, betaOf negative w.1 w.2)).1) :=
    continuous_fst.comp hb
  have h2 : Continuous (fun w : ℝ × ℝ × ℝ × ℝ => (collarBaseInv negative w.1 (w.2.1, betaOf negative w.1 w.2)).2) :=
    continuous_snd.comp hb
  have h3 : Continuous (fun w : ℝ × ℝ × ℝ × ℝ => imOf negative w.2) := by unfold imOf; fun_prop
  have h4 : Continuous (fun w : ℝ × ℝ × ℝ × ℝ => (⟨(collarBaseInv negative w.1 (w.2.1, betaOf negative w.1 w.2)).2,
      imOf negative w.2⟩ : ℂ)) := continuous_mk.comp (h2.prodMk h3)
  simp only [cornerInv_eq]
  exact ((h1.sub continuous_const).div_const _ |>.div_const _).prodMk h4

theorem continuous_depth (negative : Bool) (lam : ℝ → ℝ) (hlam : Continuous lam) :
    Continuous (fun w : (ℝ × ℝ × ℝ × ℝ) × ℝ => regDepth lam w.1.1 ⟨w.2, imOf negative w.1.2⟩) := by
  have h0 : Continuous (fun w : (ℝ × ℝ × ℝ × ℝ) × ℝ => (w.2, imOf negative w.1.2)) := by unfold imOf; fun_prop
  have h1 : Continuous (fun w : (ℝ × ℝ × ℝ × ℝ) × ℝ => (⟨w.2, imOf negative w.1.2⟩ : ℂ)) := continuous_mk.comp h0
  have hn := continuous_norm.comp h1
  unfold regDepth
  exact Real.continuous_sqrt.comp (((continuous_fst.comp continuous_fst).pow 2).add ((hlam.comp hn).pow 2))

theorem continuous_psi (negative : Bool) (lam : ℝ → ℝ) (hlam : Continuous lam) :
    Continuous (fun w : (ℝ × ℝ × ℝ × ℝ) × ℝ =>
      cornerInv negative (regDepth lam w.1.1 ⟨w.2, imOf negative w.1.2⟩) w.1.2) :=
  (continuous_cornerInv negative).comp ((continuous_depth negative lam hlam).prodMk (continuous_snd.comp continuous_fst))
end Poincare4D.ParentCollarLead
