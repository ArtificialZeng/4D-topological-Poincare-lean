import PCA2Coords2
import PCSSmooth
import PCSOutside

/-! Smoothness of the actual regularized local polar point at negative depth.
Canonical block-chart compatibility for the assembled map is not asserted here. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
namespace PCA2
open ThreeStageSmoothAtlas

/-- The true-depth radial/angle map used in collarRealR. -/
def radialPolar (c : ℝ × ℝ × ℝ × ℝ) : ℂ × ℂ :=
  (collarRadius1 c.1 c.2.1 • expI c.2.2.1, collarRadius2 c.1 c.2.1 • expI c.2.2.2)

theorem radialPolar_contDiffAt (c : ℝ × ℝ × ℝ × ℝ) (hc : c.1 ≠ 0) :
    ContDiffAt ℝ ∞ radialPolar c := by
  have hd : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ × ℝ × ℝ => x.1) c := contDiffAt_fst
  have hs : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ × ℝ × ℝ => x.2.1) c := contDiffAt_snd.fst
  have ha : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ × ℝ × ℝ => x.2.2.1) c := contDiffAt_snd.snd.fst
  have hb : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ × ℝ × ℝ => x.2.2.2) c := contDiffAt_snd.snd.snd
  exact ((cda_collarRadius1 hd hs hc).smul (contDiff_expI.contDiffAt.comp c ha)).prodMk
    ((cda_collarRadius2 hd hs hc).smul (contDiff_expI.contDiffAt.comp c hb))

theorem contDiff_toCollar : ContDiff ℝ ∞ toCollar := by
  have hr : ContDiff ℝ ∞ (fun q : ℂ × ℂ => q.1.re) := Complex.reCLM.contDiff.comp contDiff_fst
  have hi : ContDiff ℝ ∞ (fun q : ℂ × ℂ => q.1.im) := Complex.imCLM.contDiff.comp contDiff_fst
  exact (hr.prodMk contDiff_snd).prodMk hi.neg

/-- The pinned local map itself is smooth at every negative-depth point in the extended disk. -/
theorem local_polar_contDiffAt_neg (negative : Bool) (lam : ℝ → ℝ) {δ κ : ℝ}
    (hδ : 0 < δ) (hp : IsProfile lam δ (1 / 4) κ) (q : ℂ × ℂ)
    (hneg : q.1.im < 0) (hnorm : ‖q.2‖ < 1 / 16) :
    ContDiffAt ℝ ∞ (fun x => collarRealR negative lam (toCollar x)) q := by
  have hreg : toCollar q ∈ regRegion δ (1 / 16) :=
    ⟨(Complex.abs_im_le_norm _).trans_lt hnorm, Or.inl (neg_pos.mpr hneg)⟩
  have hs := (pcollCornerSmoothTarget_holds negative lam δ (1 / 4) κ hδ hp
    (by norm_num) (by norm_num)).1
  have hcorner := hs.contDiffAt ((isOpen_regRegion δ (1 / 16)).mem_nhds hreg)
  have hc := hcorner.comp q contDiff_toCollar.contDiffAt
  have hd : (collarCoordR negative lam (toCollar q)).1 ≠ 0 := (neg_pos.mpr hneg).ne'
  exact (radialPolar_contDiffAt _ hd).comp q hc

/-- Smoothness on every actual negative-depth model window. -/
theorem local_polar_contDiffOn_negWindow (negative : Bool) (lam : ℝ → ℝ) {δ ε κ : ℝ}
    (hδ : 0 < δ) (hp : IsProfile lam δ (1 / 4) κ) (hsmall : δ + ε ≤ 1 / 16) (τ₀ : ℝ) :
    ContDiffOn ℝ ∞ (fun x => collarRealR negative lam (toCollar x)) (negWindow δ ε τ₀) := by
  intro q hq
  apply (local_polar_contDiffAt_neg negative lam hδ hp q ?_ ?_).contDiffWithinAt
  · exact hq.2
  · exact hq.1.1.1.2.1.trans_le hsmall

end PCA2
end Poincare4D.ParentCollarLead
