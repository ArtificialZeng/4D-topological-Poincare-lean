import PCollInj
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas

theorem continuous_sq2 (a : ℝ) : Continuous (fun p : ℝ × ℝ => Real.sqrt ((p.2 + a) ^ 2 + p.1 ^ 2)) :=
  Real.continuous_sqrt.comp (((continuous_snd.add continuous_const).pow 2).add (continuous_fst.pow 2))

theorem continuous_weight : Continuous (fun p : ℝ × ℝ => smoothWeight p.1 p.2) := by
  have e : (fun p : ℝ × ℝ => smoothWeight p.1 p.2) = fun p =>
      1 / 2 + (Real.sqrt ((p.2 + -(BoundaryPeriodicLocal.gap / 2)) ^ 2 + p.1 ^ 2) -
        Real.sqrt ((p.2 + BoundaryPeriodicLocal.gap / 2) ^ 2 + p.1 ^ 2)) / (2 * BoundaryPeriodicLocal.gap) := by
    funext p; simp only [smoothWeight, sub_eq_add_neg]
  rw [e]
  exact continuous_const.add (((continuous_sq2 _).sub (continuous_sq2 _)).div_const _)

theorem continuous_graph : Continuous (fun p : ℝ × ℝ => smoothGraph p.1 p.2) := by
  have e : (fun p : ℝ × ℝ => smoothGraph p.1 p.2) = fun p =>
      Real.pi - p.2 + 2 * ((p.2 + -(Real.pi / 2) + Real.sqrt ((p.2 + -(Real.pi / 2)) ^ 2 + p.1 ^ 2)) / 2) -
        2 * ((p.2 + -(3 * Real.pi / 2) + Real.sqrt ((p.2 + -(3 * Real.pi / 2)) ^ 2 + p.1 ^ 2)) / 2) := by
    funext p; simp only [smoothGraph, smoothMax, sub_eq_add_neg]
  rw [e]
  have h1 := continuous_sq2 (-(Real.pi / 2))
  have h2 := continuous_sq2 (-(3 * Real.pi / 2))
  exact ((continuous_const.sub continuous_snd).add (continuous_const.mul
    (((continuous_snd.add continuous_const).add h1).div_const _))).sub
    (continuous_const.mul (((continuous_snd.add continuous_const).add h2).div_const _))

theorem continuous_mk : Continuous (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) :=
  Complex.equivRealProdCLM.symm.continuous

theorem continuous_imOf (negative : Bool) : Continuous (fun y : ℝ × ℝ × ℝ => imOf negative y) :=
  ((continuous_snd.comp continuous_snd).add
    (continuous_const.mul (continuous_fst.comp continuous_snd))).sub continuous_const

variable {X : Type*} [TopologicalSpace X] {f : X → ℝ} {g : X → ℝ × ℝ × ℝ}

theorem continuous_beta (negative : Bool) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => betaOf negative (f x) (g x)) := by
  have hw : Continuous (fun x => smoothWeight (f x) (g x).1) :=
    continuous_weight.comp (hf.prodMk (continuous_fst.comp hg))
  have hI : Continuous (fun x => imOf negative (g x)) := (continuous_imOf negative).comp hg
  exact (continuous_fst.comp (continuous_snd.comp hg)).sub ((continuous_const.mul hw).mul hI)

theorem continuous_baseInv (negative : Bool) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => collarBaseInv negative (f x) ((g x).1, betaOf negative (f x) (g x))) := by
  have hb := continuous_beta negative hf hg
  have hs : Continuous (fun x => (g x).1) := continuous_fst.comp hg
  cases negative
  · simp only [collarBaseInv, Bool.false_eq_true, ↓reduceIte]
    exact hs.neg.prodMk ((continuous_const.mul hb).sub continuous_const)
  · simp only [collarBaseInv, ↓reduceIte]
    have hgr : Continuous (fun x => smoothGraph (f x) (betaOf true (f x) (g x) - (g x).1)) :=
      continuous_graph.comp (hf.prodMk (hb.sub hs))
    exact (((hb.sub hs).sub (((hb.add hs).sub hgr).div_const _))).prodMk ((hb.add hs).sub hgr)

theorem continuous_cornerInv_comp (negative : Bool) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => cornerInv negative (f x) (g x)) := by
  have hb := continuous_baseInv negative hf hg
  have h1 := continuous_fst.comp hb
  have h2 := continuous_snd.comp hb
  have h3 : Continuous (fun x => imOf negative (g x)) := (continuous_imOf negative).comp hg
  have h4 := continuous_mk.comp (h2.prodMk h3)
  simp only [cornerInv_eq]
  exact ((h1.sub continuous_const).div_const _ |>.div_const _).prodMk h4

theorem continuous_depth (negative : Bool) (lam : ℝ → ℝ) (hlam : Continuous lam) :
    Continuous (fun w : (ℝ × ℝ × ℝ × ℝ) × ℝ => regDepth lam w.1.1 ⟨w.2, imOf negative w.1.2⟩) := by
  have h0 : Continuous (fun w : (ℝ × ℝ × ℝ × ℝ) × ℝ => (w.2, imOf negative w.1.2)) :=
    continuous_snd.prodMk ((continuous_imOf negative).comp (continuous_snd.comp continuous_fst))
  have hn := continuous_norm.comp (continuous_mk.comp h0)
  exact Real.continuous_sqrt.comp (((continuous_fst.comp continuous_fst).pow 2).add ((hlam.comp hn).pow 2))

theorem continuous_psi (negative : Bool) (lam : ℝ → ℝ) (hlam : Continuous lam) :
    Continuous (fun w : (ℝ × ℝ × ℝ × ℝ) × ℝ =>
      cornerInv negative (regDepth lam w.1.1 ⟨w.2, imOf negative w.1.2⟩) w.1.2) :=
  continuous_cornerInv_comp negative (continuous_depth negative lam hlam) (continuous_snd.comp continuous_fst)
end Poincare4D.ParentCollarLead
