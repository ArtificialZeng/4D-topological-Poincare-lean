import PCJExactTypes
import PCJWeight2
noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas
-- Exact public interfaces; assignment scan respects named arguments in types.
example {lam : ℝ → ℝ} {δ L κ : ℝ} (hδ : 0 < δ)
    (hp : IsProfile lam δ L κ) {q : ℂ × ℂ} (hW : 0 < regDepth lam (-q.1.im) q.2)
    (v : ℂ × ℂ) :
    |fderiv ℝ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q v +
      pcjDepthT2 lam q * v.1.im| ≤ L * ‖v‖ := by
  exact @pcj_depth_remainder2 lam δ L κ hδ hp q hW v

example {lam : ℝ → ℝ} {δ L κ ρ η : ℝ} {j : Bool} (hδ : 0 < δ)
    (hp : IsProfile lam δ L κ) {q : ℂ × ℂ} (hq : q ∈ jBoxR2 j δ ρ η) (hi : q.1.im ≤ 0)
    (v : ℂ × ℂ) :
    |fderiv ℝ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q v| ≤ (1 + L) * ‖v‖ := by
  exact @pcj_depth_deriv_bound2 lam δ L κ ρ η j hδ hp q hq hi v

example (lam : ℝ → ℝ) (q : ℂ × ℂ) : (ℂ × ℂ) × ℝ := by
  exact @pcjProfileLift2 lam q

example {lam : ℝ → ℝ} {δ L κ ρ η : ℝ} {j : Bool} (hδ : 0 < δ)
    (hp : IsProfile lam δ L κ) {q : ℂ × ℂ} (hq : q ∈ jBoxR2 j δ ρ η) (hi : q.1.im ≤ 0)
    (v : ℂ × ℂ) : ‖fderiv ℝ (pcjProfileLift2 lam) q v‖ ≤ (1 + L) * ‖v‖ := by
  exact @pcj_lift_deriv_bound2 lam δ L κ ρ η j hδ hp q hq hi v

example (j : Bool) (δ ρ η : ℝ) :
    jBoxR2 j δ ρ η ∩ {q | q.1.im < 0} = jPar ρ η j := by
  exact @pcj_negative_box_eq j δ ρ η

example {f : ℂ × ℂ → ℂ × ℂ} {j : Bool} {δ ρ η p μ : ℝ}
    (hf : ContDiffOn ℝ ∞ f (jBoxR2 j δ ρ η))
    (hd : ∀ q ∈ jBoxR2 j δ ρ η ∩ {q | q.1.im < 0}, ∀ v,
      μ * nsq v ≤ jPair p j (fderiv ℝ f q v) v)
    {q r : ℂ × ℂ} (hq : q ∈ jBoxR2 j δ ρ η ∩ {q | q.1.im < 0})
    (hr : r ∈ jBoxR2 j δ ρ η ∩ {q | q.1.im < 0}) :
    μ * nsq (q - r) ≤ jPair p j (f q - f r) (q - r) := by
  exact @pcj_strong_mono_interior f j δ ρ η p μ hf hd q r hq hr

example (negative j : Bool) : ((ℂ × ℂ) × ℝ) →L[ℝ] (ℂ × ℂ) := by
  exact @pcjJetB2 negative j

example (negative j : Bool) (ζ : ℂ) :
    pcjLocalJet2 negative j (((jTau j : ℂ), ζ), 0) = jLocal negative j ((jTau j : ℂ), ζ) := by
  exact @pcj_local_jet_slice2 negative j ζ

example (negative j : Bool) (q : ℂ × ℂ) (W : ℝ) :
    (pcjJetB2 negative j - pcjJetA2 negative j) ((q, W) - (((jTau j : ℂ), q.2), 0)) =
      ((⟨jSide j * (2 * jRL negative - 3 / 2) * (q.1.re - jTau j) + W, 0⟩ : ℂ), 0) := by
  exact @pcj_jet_difference2 negative j q W

example (negative j : Bool) {ρ r ε : ℝ} (hρ : ρ < 1 / 16)
    (hsoft : ∀ (q : ℂ × ℂ) (W : ℝ), ‖q.1 - (jTau j : ℂ)‖ < r → |W| < r → ‖q.2‖ ≤ ρ →
      pcjJetReg2 (q, W) ∈ goodL negative ∧ q ∈ goodB j ∧
        ‖fderiv ℝ (pcjLocalJet2 negative j) (q, W) - pcjJetA2 negative j‖ ≤ ε ∧
        ‖fderiv ℝ (jOut negative j) q - LB negative j‖ ≤ ε)
    (q : ℂ × ℂ) (W : ℝ) (h1 : ‖q.1 - (jTau j : ℂ)‖ < r) (h2 : |W| < r) (h3 : ‖q.2‖ ≤ ρ) :
    ‖(jOut negative j q - pcjLocalJet2 negative j (q, W)) -
      ((⟨jSide j * (2 * jRL negative - 3 / 2) * (q.1.re - jTau j) + W, 0⟩ : ℂ), 0)‖ ≤
        2 * ε * max ‖q.1 - (jTau j : ℂ)‖ |W| := by
  exact @pcj_joint_taylor2 negative j ρ r ε hρ hsoft q W h1 h2 h3

example : ((ℂ × ℂ) × ℝ) →L[ℝ] (ℂ × ℂ) := by
  exact @pcjJetReg2

example (p : (ℂ × ℂ) × ℝ) :
    pcjJetReg2 p = ((⟨p.1.1.re, -p.2⟩ : ℂ), p.1.2) := by
  exact @pcjJetReg2_apply p

example (negative : Bool) (p : (ℂ × ℂ) × ℝ) : ℝ := by
  exact @pcjJetDelta2 negative p

example (negative j : Bool) (p : (ℂ × ℂ) × ℝ) : ℂ × ℂ := by
  exact @pcjLocalJet2 negative j p

example (negative j : Bool) (lam : ℝ → ℝ) (η : ℝ) (q : ℂ × ℂ) :
    jLocalR2 negative j lam η q =
      pcjLocalJet2 negative j (q, regDepth lam (-q.1.im) q.2) +
        ((⟨(1 - jCut η (q.1.re - jTau j)) * (regDepth lam (-q.1.im) q.2 + q.1.im), 0⟩ : ℂ), 0) := by
  exact @pcj_local_jet_identity2 negative j lam η q

example (negative j : Bool) {p : (ℂ × ℂ) × ℝ}
    (hg : pcjJetReg2 p ∈ goodL negative) : ContDiffAt ℝ ∞ (pcjLocalJet2 negative j) p := by
  exact @pcj_cda_local_jet2 negative j p hg

example : ((ℂ × ℂ) × ℝ) →L[ℝ] (ℂ × ℂ) := by
  exact @pcjJetNormal2

example (p : (ℂ × ℂ) × ℝ) :
    pcjJetNormal2 p = ((⟨0, p.2 + p.1.1.im⟩ : ℂ), 0) := by
  exact @pcjJetNormal2_apply p

example (negative j : Bool) : ((ℂ × ℂ) × ℝ) →L[ℝ] (ℂ × ℂ) := by
  exact @pcjJetA2 negative j

example (negative j : Bool) (v : (ℂ × ℂ) × ℝ) :
    pcjJetA2 negative j v =
      ((⟨-jSide j * (2 * jRL negative) * v.1.1.re - v.2, v.1.1.im⟩ : ℂ),
        (⟨jSide j * v.1.2.re / 2, v.1.2.im⟩ : ℂ)) := by
  exact @pcjJetA2_apply negative j v

example (negative j : Bool) (p : (ℂ × ℂ) × ℝ) :
    pcjLocalJet2 negative j p = jLocal negative j (pcjJetReg2 p) +
      pcjJetDelta2 negative p • (((1 + Complex.I : ℂ), 0) : ℂ × ℂ) + pcjJetNormal2 p := by
  exact @pcj_local_jet_decompose2 negative j p

example (negative j : Bool) (ζ : ℂ) (hu : |ζ.re| < 1 / 16) :
    HasFDerivAt (𝕜 := ℝ) (pcjJetDelta2 negative) 0 ((((jTau j : ℂ), ζ), 0) : (ℂ × ℂ) × ℝ) := by
  exact @pcj_delta_slice_deriv2 negative j ζ hu

example (negative j : Bool) (ζ : ℂ) (hu : |ζ.re| < 1 / 16) :
    HasFDerivAt (pcjLocalJet2 negative j) (pcjJetA2 negative j)
      ((((jTau j : ℂ), ζ), 0) : (ℂ × ℂ) × ℝ) := by
  exact @pcj_local_slice_deriv2 negative j ζ hu

example (negative j : Bool) (lam : ℝ → ℝ) (η : ℝ) :
    jLocalR2 negative j lam η = fun q => pcjLocalJet2 negative j (pcjProfileLift2 lam q) +
      (regDepth lam (-q.1.im) q.2 + q.1.im - pcjLowering j lam η q) • (((1 : ℂ), 0) : ℂ × ℂ) := by
  exact @pcj_local_substitution2 negative j lam η

example (negative j : Bool) {lam : ℝ → ℝ} {δ L κ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hp : IsProfile lam δ L κ) {q : ℂ × ℂ}
    (hW : 0 < regDepth lam (-q.1.im) q.2) (hg : pcjRegPoint lam q ∈ goodL negative) (v : ℂ × ℂ) :
    fderiv ℝ (jLocalR2 negative j lam η) q v =
      fderiv ℝ (pcjLocalJet2 negative j) (pcjProfileLift2 lam q)
        (v, fderiv ℝ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q v) +
      (fderiv ℝ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q v + v.1.im -
        fderiv ℝ (pcjLowering j lam η) q v) • (((1 : ℂ), 0) : ℂ × ℂ) := by
  exact @pcj_fderiv_local_substitution2 negative j lam δ L κ η hδ hη hp q hW hg v

example (negative j : Bool) (u : ℝ) (v : ℂ × ℂ) : ℂ × ℂ := by
  exact @pcjLocalD2 negative j u v

example (negative j : Bool) {lam : ℝ → ℝ} {δ L κ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hp : IsProfile lam δ L κ) {q : ℂ × ℂ}
    (hW : 0 < regDepth lam (-q.1.im) q.2) (hg : pcjRegPoint lam q ∈ goodL negative) (v : ℂ × ℂ) :
    fderiv ℝ (jLocalR2 negative j lam η) q v - pcjLocalD2 negative j (pcjCutoffT2 j lam η q) v =
      (fderiv ℝ (pcjLocalJet2 negative j) (pcjProfileLift2 lam q) - pcjJetA2 negative j)
        (v, fderiv ℝ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q v) +
      (-jCut η (q.1.re - jTau j) *
        (fderiv ℝ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q v + pcjDepthT2 lam q * v.1.im) -
        (regDepth lam (-q.1.im) q.2 - -q.1.im) *
          fderiv ℝ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q v) • (((1 : ℂ), 0) : ℂ × ℂ) := by
  exact @pcj_local_error_identity2 negative j lam δ L κ η hδ hη hp q hW hg v

example (negative j : Bool) {lam : ℝ → ℝ} {δ L κ ρ η ε c B : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hp : IsProfile lam δ L κ) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hκ : κ ≤ c * η) {q : ℂ × ℂ} (hq : q ∈ jBoxR2 j δ ρ η) (hi : q.1.im ≤ 0)
    (hg : pcjRegPoint lam q ∈ goodL negative)
    (hjet : ‖fderiv ℝ (pcjLocalJet2 negative j) (pcjProfileLift2 lam q) - pcjJetA2 negative j‖ ≤ ε)
    (hcut : ‖fderiv ℝ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q‖ ≤ 2 * B / η)
    (v : ℂ × ℂ) :
    ‖fderiv ℝ (jLocalR2 negative j lam η) q v - pcjLocalD2 negative j (pcjCutoffT2 j lam η q) v‖ ≤
      (ε * (1 + L) + L + 2 * B * c) * ‖v‖ := by
  exact @pcj_local_error_bound2 negative j lam δ L κ ρ η ε c B hδ hη hp hε hB hκ q hq hi hg hjet hcut v

example (negative : Bool) : Set ((ℂ × ℂ) × ℝ) := by
  exact @pcjJetGood2 negative

example (negative : Bool) : IsOpen (pcjJetGood2 negative) := by
  exact @pcj_isOpen_jetGood2 negative

example (negative j : Bool) :
    ContDiffOn ℝ ∞ (pcjLocalJet2 negative j) (pcjJetGood2 negative) := by
  exact @pcj_cdo_jet2 negative j

example (negative j : Bool) {ρ ε : ℝ} (hρ : ρ < 1 / 16) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ (q : ℂ × ℂ) (W : ℝ),
      ‖q.1 - (jTau j : ℂ)‖ < r → |W| < r → ‖q.2‖ ≤ ρ →
      pcjJetReg2 (q, W) ∈ goodL negative ∧
        ‖fderiv ℝ (pcjLocalJet2 negative j) (q, W) - pcjJetA2 negative j‖ < ε := by
  exact @pcj_local_uniform2 negative j ρ ε hρ hε

example (negative j : Bool) {ρ ε : ℝ} (hρ : ρ < 1 / 16) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ (q : ℂ × ℂ) (W : ℝ),
      ‖q.1 - (jTau j : ℂ)‖ < r → |W| < r → ‖q.2‖ ≤ ρ →
      pcjJetReg2 (q, W) ∈ goodL negative ∧ q ∈ goodB j ∧
        ‖fderiv ℝ (pcjLocalJet2 negative j) (q, W) - pcjJetA2 negative j‖ ≤ ε ∧
        ‖fderiv ℝ (jOut negative j) q - LB negative j‖ ≤ ε := by
  exact @pcj_joint_uniform2 negative j ρ ε hρ hε

example (j : Bool) (lam : ℝ → ℝ) (q : ℂ × ℂ) : ℝ := by
  exact @pcjConeY2 j lam q

example (lam : ℝ → ℝ) (q : ℂ × ℂ) : ℝ := by
  exact @pcjDepthT2 lam q

example (j : Bool) (lam : ℝ → ℝ) (η : ℝ) (q : ℂ × ℂ) : ℝ := by
  exact @pcjCutoffT2 j lam η q

example {j : Bool} {lam : ℝ → ℝ} {δ L κ ρ η : ℝ}
    (hp : IsProfile lam δ L κ) (hη : 0 < η) {q : ℂ × ℂ}
    (hq : q ∈ jBoxR2 j δ ρ η) (hd : stD (pcjConeY2 j lam q) ≠ 0)
    (hφ : jCut η (q.1.re - jTau j) ≠ 1) : η ≤ regDepth lam (-q.1.im) q.2 := by
  exact @pcj_active_width2 j lam δ L κ ρ η hp hη q hq hd hφ

example {j : Bool} {lam : ℝ → ℝ} {δ L κ ρ η : ℝ}
    (hp : IsProfile lam δ L κ) (hη : 0 < η) {q : ℂ × ℂ}
    (hq : q ∈ jBoxR2 j δ ρ η) (hi : q.1.im ≤ 0)
    (hd : stD (pcjConeY2 j lam q) ≠ 0) (hφ : jCut η (q.1.re - jTau j) ≠ 1) :
    0 ≤ pcjCutoffT2 j lam η q - pcjDepthT2 lam q ∧
      pcjCutoffT2 j lam η q - pcjDepthT2 lam q ≤ κ / η := by
  exact @pcj_active_ratio_gap2 j lam δ L κ ρ η hp hη q hq hi hd hφ

example {a A : ℝ} (ha : 1 / 2 ≤ a) (hA : a ≤ A)
    {j : Bool} {lam : ℝ → ℝ} {δ L κ ρ η : ℝ} (hp : IsProfile lam δ L κ)
    (hη : 0 < η) {q : ℂ × ℂ} (hq : q ∈ jBoxR2 j δ ρ η) (hi : q.1.im ≤ 0) :
    |(pcjCutoffT2 j lam η q - pcjDepthT2 lam q) * pcjConeY2 j lam q *
      (1 + (a - 3 / 2) * pcjConeY2 j lam q / 2) * stD (pcjConeY2 j lam q)| ≤
      (κ / η) * (A + 2) * jB := by
  exact @pcj_strip_mismatch2 a A ha hA j lam δ L κ ρ η hp hη q hq hi

example {A : ℝ} (hA : 1 / 2 ≤ A) :
    ∃ c : ℝ, 0 < c ∧ c ≤ pcjC ∧ c < 1 / 8 ∧ c * (A + 2) * jB ≤ 1 / 16 := by
  exact @pcj_exists_strip_threshold2 A hA

example {a A c : ℝ} (ha : 1 / 2 ≤ a) (hA : a ≤ A)
    (hc : c * (A + 2) * jB ≤ 1 / 16) {j : Bool} {lam : ℝ → ℝ} {δ L κ ρ η : ℝ}
    (hp : IsProfile lam δ L κ) (hη : 0 < η) (hκ : κ ≤ c * η)
    {q : ℂ × ℂ} (hq : q ∈ jBoxR2 j δ ρ η) (hi : q.1.im ≤ 0) :
    |(pcjCutoffT2 j lam η q - pcjDepthT2 lam q) * pcjConeY2 j lam q *
      (1 + (a - 3 / 2) * pcjConeY2 j lam q / 2) * stD (pcjConeY2 j lam q)| ≤ 1 / 16 := by
  exact @pcj_strip_budget2 a A c ha hA hc j lam δ L κ ρ η hp hη hκ q hq hi

example (a : ℝ) (j : Bool) (y t u : ℝ) (v : ℂ × ℂ) : ℂ × ℂ := by
  exact @pcjStripD2 a j y t u v

example {a y t u C p : ℝ} (ha : 1 / 2 ≤ a) (hC : 1 ≤ C)
    (hp0 : 0 < p) (hp : p ≤ 1 / (2 * C ^ 2)) (hcr : |pcjCr a y u| ≤ C)
    (hE : |(u - t) * y * (1 + (a - 3 / 2) * y / 2) * stD y| ≤ 1 / 16)
    (j : Bool) (v : ℂ × ℂ) : p / 8 * nsq v ≤ jPair p j (pcjStripD2 a j y t u v) v := by
  exact @pcj_strip_coercive2 a y t u C p ha hC hp0 hp hcr hE j v

example {j : Bool} {lam : ℝ → ℝ} {δ L κ : ℝ} (hδ : 0 < δ)
    (hp : IsProfile lam δ L κ) {q : ℂ × ℂ} (hW : 0 < regDepth lam (-q.1.im) q.2) (v : ℂ × ℂ) :
    fderiv ℝ (jWeightR j lam) q v =
      -(stD (pcjConeY2 j lam q) / regDepth lam (-q.1.im) q.2) *
        (2 * jSide j * v.1.re - pcjConeY2 j lam q *
          fderiv ℝ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q v) := by
  exact @pcj_weight_deriv2 j lam δ L κ hδ hp q hW v

example {j : Bool} {lam : ℝ → ℝ} {δ L κ ρ η : ℝ} (hδ : 0 < δ)
    (hp : IsProfile lam δ L κ) {q : ℂ × ℂ} (hq : q ∈ jBoxR2 j δ ρ η) (hi : q.1.im ≤ 0)
    (v : ℂ × ℂ) : |fderiv ℝ (jWeightR j lam) q v| ≤
      (jB / regDepth lam (-q.1.im) q.2) * ((3 + L) * ‖v‖) := by
  exact @pcj_weight_deriv_bound2 j lam δ L κ ρ η hδ hp q hq hi v

end Poincare4D.ParentCollarLead
