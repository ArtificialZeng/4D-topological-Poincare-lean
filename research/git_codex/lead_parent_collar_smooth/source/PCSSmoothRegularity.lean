import PCollHomeo
import Mathlib.Analysis.Calculus.ImplicitContDiff

noncomputable section
set_option autoImplicit false
open Set Metric Topology Filter
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas
open BoundaryPeriodicLocal (epsilon phaseConstant leftParameter rightParameter)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

 theorem cda_profile_norm {lam : ℝ → ℝ} {δ L κ : ℝ} (hδ : 0 < δ)
    (hl : IsProfile lam δ L κ) (ζ : ℂ) : ContDiffAt ℝ ∞ (fun z : ℂ => lam ‖z‖) ζ := by
  by_cases hz : ζ = 0
  · subst ζ
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have hn : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < δ :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using hδ)
    filter_upwards [hn] with z hz
    exact hl.2.1 _ hz.le
  · exact hl.1.contDiffAt.comp ζ (contDiffAt_norm ℝ hz)

 theorem regDepth_pos {lam : ℝ → ℝ} {δ L κ : ℝ} (hl : IsProfile lam δ L κ)
    {p : (ℝ × ℂ) × ℝ} (hp : 0 < p.2 ∨ δ < ‖p.1.2‖) : 0 < regDepth lam p.2 p.1.2 := by
  apply Real.sqrt_pos.2
  rcases hp with hp | hp
  · have := sq_pos_of_pos hp; nlinarith [sq_nonneg (lam ‖p.1.2‖)]
  · have := sq_pos_of_pos (hl.2.2.1 _ hp); nlinarith [sq_nonneg p.2]

 theorem cda_regDepth {lam : ℝ → ℝ} {δ L κ : ℝ} (hδ : 0 < δ) (hl : IsProfile lam δ L κ)
    {p : (ℝ × ℂ) × ℝ} (hp : 0 < regDepth lam p.2 p.1.2) :
    ContDiffAt ℝ ∞ (fun q : (ℝ × ℂ) × ℝ => regDepth lam q.2 q.1.2) p := by
  have hn := (cda_profile_norm hδ hl p.1.2).comp p (contDiffAt_snd.comp p contDiffAt_fst)
  exact ((contDiffAt_snd.pow 2).add (hn.pow 2)).sqrt (by
    exact ne_of_gt (Real.sqrt_pos.1 hp))

 theorem cda_collarCoordR {lam : ℝ → ℝ} {δ L κ : ℝ} (negative : Bool)
    (hδ : 0 < δ) (hl : IsProfile lam δ L κ) {p : (ℝ × ℂ) × ℝ}
    (hp : 0 < regDepth lam p.2 p.1.2) : ContDiffAt ℝ ∞ (collarCoordR negative lam) p := by
  have hd := cda_regDepth hδ hl hp
  have ha := (cda_cA negative (p := (p.1, regDepth lam p.2 p.1.2)) hp.ne').comp p
    (contDiffAt_fst.prodMk hd)
  exact contDiffAt_snd.prodMk ha

 theorem isOpen_regRegion (δ h : ℝ) : IsOpen (regRegion δ h) := by
  change IsOpen {p : (ℝ × ℂ) × ℝ | |p.1.2.im| < h ∧ (0 < p.2 ∨ δ < ‖p.1.2‖)}
  have hi : Continuous (fun p : (ℝ × ℂ) × ℝ => |p.1.2.im|) := by fun_prop
  have hn : Continuous (fun p : (ℝ × ℂ) × ℝ => ‖p.1.2‖) := by fun_prop
  exact (isOpen_lt hi continuous_const).inter
    ((isOpen_lt continuous_const continuous_snd).union (isOpen_lt continuous_const hn))

 theorem cda_imOf (negative : Bool) {g : E → ℝ × ℝ × ℝ} {x : E}
    (hg : ContDiffAt ℝ ∞ g x) : ContDiffAt ℝ ∞ (fun z => imOf negative (g z)) x := by
  exact (hg.snd.snd.add (contDiffAt_const.mul hg.snd.fst)).sub contDiffAt_const

 theorem cda_cornerInv_comp (negative : Bool) {f : E → ℝ} {g : E → ℝ × ℝ × ℝ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (hfx : f x ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => cornerInv negative (f z) (g z)) x := by
  have hw := cda_smoothWeight hf hg.fst hfx
  have hi := cda_imOf negative hg
  have hb : ContDiffAt ℝ ∞ (fun z => betaOf negative (f z) (g z)) x :=
    hg.snd.fst.sub ((contDiffAt_const.mul hw).mul hi)
  have hbase : ContDiffAt ℝ ∞ (fun z => collarBaseInv negative (f z) ((g z).1, betaOf negative (f z) (g z))) x := by
    cases negative
    · exact hg.fst.neg.prodMk ((contDiffAt_const.mul hb).sub contDiffAt_const)
    · have hgr := cda_smoothGraph hf (hb.sub hg.fst) hfx
      exact ((hb.sub hg.fst).sub (((hb.add hg.fst).sub hgr).div_const _)).prodMk
        ((hb.add hg.fst).sub hgr)
  simp only [cornerInv_eq]
  have hmk : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (⟨p.1,p.2⟩ : ℂ)) :=
    Complex.equivRealProdCLM.symm.contDiff
  exact ((hbase.fst.sub contDiffAt_const).div_const _ |>.div_const _).prodMk
    (hmk.contDiffAt.comp x (hbase.snd.prodMk hi))

end Poincare4D.ParentCollarLead
