import PCJConsequences

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas

-- Exact signatures copied from accepted source headers.
example {f : ℂ × ℂ → ℂ × ℂ} {j : Bool} {δ ρ η p μ : ℝ}
    (hf : ContinuousOn f (jBoxR2 j δ ρ η))
    (hm : ∀ q ∈ jBoxR2 j δ ρ η ∩ {q | q.1.im < 0},
      ∀ r ∈ jBoxR2 j δ ρ η ∩ {q | q.1.im < 0},
      μ * nsq (q - r) ≤ jPair p j (f q - f r) (q - r))
    {q r : ℂ × ℂ} (hq : q ∈ jBoxR2 j δ ρ η ∩ {q | q.1.im ≤ 0})
    (hr : r ∈ jBoxR2 j δ ρ η ∩ {q | q.1.im ≤ 0}) :
    μ * nsq (q - r) ≤ jPair p j (f q - f r) (q - r) := by
  exact @pcj_strong_mono_closed f j δ ρ η p μ hf hm q r hq hr

example {f : ℂ × ℂ → ℂ × ℂ} {S : Set (ℂ × ℂ)} {j : Bool} {p μ : ℝ}
    (hμ : 0 < μ) (hm : ∀ q ∈ S, ∀ r ∈ S,
      μ * nsq (q - r) ≤ jPair p j (f q - f r) (q - r)) : InjOn f S := by
  exact @pcj_inj_of_coercive f S j p μ hμ hm

example {A : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)} {j : Bool} {p μ : ℝ}
    (hμ : 0 < μ) (hm : ∀ v, μ * nsq v ≤ jPair p j (A v) v) : A.IsInvertible := by
  exact @pcj_inv_of_coercive A j p μ hμ hm

example {f : ℂ × ℂ → ℂ × ℂ} {j : Bool} {δ ρ η : ℝ}
    (hf : ContDiffOn ℝ ∞ f (jBoxR2 j δ ρ η))
    (hi : ∀ q ∈ jBoxR2 j δ ρ η ∩ {q | q.1.im ≤ 0}, (fderiv ℝ f q).IsInvertible) :
    IsOpen (f '' (jBoxR2 j δ ρ η ∩ {q | q.1.im < 0})) := by
  exact @pcj_open_image f j δ ρ η hf hi

example {η X : ℝ} (hη : 0 < η) (hX : |X| ≤ η / 2) : jCut η X = 1 := by
  exact @pcj_jCut_core η X hη hX

example {η : ℝ} (hη : 0 < η) : ContDiff ℝ ∞ (jCut η) := by
  exact @pcj_contDiff_jCut η hη

example {lam : ℝ → ℝ} {δ L κ : ℝ}
    (hδ : 0 < δ) (hp : IsProfile lam δ L κ) :
    ContDiff ℝ ∞ (fun ζ : ℂ => lam ‖ζ‖) := by
  exact @pcj_contDiff_profile_norm lam δ L κ hδ hp

example {lam : ℝ → ℝ} {δ L κ : ℝ}
    (hδ : 0 < δ) (hp : IsProfile lam δ L κ) {q : ℂ × ℂ}
    (hW : 0 < regDepth lam (-q.1.im) q.2) :
    ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q := by
  exact @pcj_cda_regDepth lam δ L κ hδ hp q hW

example {lam : ℝ → ℝ} {δ L κ : ℝ}
    (hδ : 0 < δ) (hp : IsProfile lam δ L κ) {j : Bool} {q : ℂ × ℂ}
    (hW : 0 < regDepth lam (-q.1.im) q.2) : ContDiffAt ℝ ∞ (jWeightR j lam) q := by
  exact @pcj_cda_jWeightR lam δ L κ hδ hp j q hW

example : ∃ B : ℝ, 0 ≤ B ∧ ∀ (η : ℝ), 0 < η → ∀ (j : Bool) (q : ℂ × ℂ),
    ‖fderiv ℝ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q‖ ≤ 2 * B / η := by
  exact @pcj_cutoff_bound

example {lam : ℝ → ℝ} {δ L κ η c B : ℝ}
    (hp : IsProfile lam δ L κ) (hη : 0 < η) (hB : 0 ≤ B)
    (hκ : κ ≤ c * η) (j : Bool) (q v : ℂ × ℂ) (hi : q.1.im ≤ 0)
    (hcut : ‖fderiv ℝ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q‖ ≤ 2 * B / η) :
    |(regDepth lam (-q.1.im) q.2 - -q.1.im) *
      fderiv ℝ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q v| ≤ 2 * B * c * ‖v‖ := by
  exact @pcj_cutoff_cost lam δ L κ η c B hp hη hB hκ j q v hi hcut

example {lam : ℝ → ℝ} {δ L κ : ℝ} (hδ : 0 < δ)
    (hp : IsProfile lam δ L κ) {q : ℂ × ℂ} (hW : 0 < regDepth lam (-q.1.im) q.2)
    (v : ℂ × ℂ) :
    fderiv ℝ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q v =
      (q.1.im * v.1.im + lam ‖q.2‖ *
        fderiv ℝ (fun p : ℂ × ℂ => lam ‖p.2‖) q v) / regDepth lam (-q.1.im) q.2 := by
  exact @pcj_fderiv_depth lam δ L κ hδ hp q hW v

example {lam : ℝ → ℝ} {δ L κ : ℝ} (hδ : 0 < δ)
    (hp : IsProfile lam δ L κ) {q : ℂ × ℂ} (hW : 0 < regDepth lam (-q.1.im) q.2) :
    fderiv ℝ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q (Complex.I, 0) =
      q.1.im / regDepth lam (-q.1.im) q.2 := by
  exact @pcj_fderiv_depth_im lam δ L κ hδ hp q hW

example (negative j : Bool) {lam : ℝ → ℝ} {δ L κ η : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) (hp : IsProfile lam δ L κ) {q : ℂ × ℂ}
    (hW : 0 < regDepth lam (-q.1.im) q.2) (hg : pcjRegPoint lam q ∈ goodL negative)
    (hb : q ∈ goodB j) :
    fderiv ℝ (jPolarR2 negative j lam η) q =
      fderiv ℝ (jLocalR2 negative j lam η) q +
        (jWeightR j lam q • (fderiv ℝ (jOut negative j) q - fderiv ℝ (jLocalR2 negative j lam η) q) +
          (fderiv ℝ (jWeightR j lam) q).smulRight (jOut negative j q - jLocalR2 negative j lam η q)) := by
  exact @pcj_fderiv_blend negative j lam δ L κ η hη hδ hp q hW hg hb

example {j : Bool} {lam : ℝ → ℝ} {δ L κ η : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) (hp : IsProfile lam δ L κ) {q : ℂ × ℂ}
    (hW : 0 < regDepth lam (-q.1.im) q.2) (v : ℂ × ℂ) :
    fderiv ℝ (pcjLowering j lam η) q v =
      jCut η (q.1.re - jTau j) *
        (fderiv ℝ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q v + v.1.im) +
      (regDepth lam (-q.1.im) q.2 - -q.1.im) *
        fderiv ℝ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q v := by
  exact @pcj_fderiv_lowering j lam δ L κ η hη hδ hp q hW v

example : 0 < pcjEta ∧ pcjEta ≤ 1 / 32 ∧ pcjEta < 9 / 1000 ∧
    0 < pcjC ∧ pcjC < 1 / 8 := by
  exact @pcj_constants

example {κ : ℝ} (hκ : κ ≤ pcjC * pcjEta) : κ / pcjEta < 1 / 8 := by
  exact @pcj_kappa_ratio κ hκ

example (lam : ℝ → ℝ) (D : ℝ) (ζ : ℂ) :
    0 ≤ regDepth lam D ζ := by
  exact @pcj_regDepth_nonneg lam D ζ

example (lam : ℝ → ℝ) (D : ℝ) (ζ : ℂ) :
    |D| ≤ regDepth lam D ζ := by
  exact @pcj_depth_le lam D ζ

example {lam : ℝ → ℝ} {δ L κ : ℝ} (hp : IsProfile lam δ L κ)
    {j : Bool} {ρ η : ℝ} {q : ℂ × ℂ} (hq : q ∈ jBoxR2 j δ ρ η) :
    0 < regDepth lam (-q.1.im) q.2 := by
  exact @pcj_regDepth_pos lam δ L κ hp j ρ η q hq

example {lam : ℝ → ℝ} {δ L κ : ℝ} (hp : IsProfile lam δ L κ)
    {j : Bool} {ρ η : ℝ} {q : ℂ × ℂ} (hq : q ∈ jBoxR2 j δ ρ η)
    (hi : q.1.im ≤ 0) :
    0 ≤ (-q.1.im) / regDepth lam (-q.1.im) q.2 ∧
    (-q.1.im) / regDepth lam (-q.1.im) q.2 ≤ 1 := by
  exact @pcj_depth_ratio lam δ L κ hp j ρ η q hq hi

example (j : Bool) (δ ρ η : ℝ) : IsOpen (jBoxR2 j δ ρ η) := by
  exact @pcj_isOpen_box j δ ρ η

example {lam : ℝ → ℝ} {δ L κ : ℝ} (hp : IsProfile lam δ L κ) : 0 ≤ L := by
  exact @pcj_L_nonneg lam δ L κ hp

example {lam : ℝ → ℝ} {δ L κ : ℝ}
    (hp : IsProfile lam δ L κ) (q : ℂ × ℂ) :
    ‖fderiv ℝ (fun p : ℂ × ℂ => lam ‖p.2‖) q‖ ≤ L := by
  exact @pcj_norm_fderiv_profile lam δ L κ hp q

example {lam : ℝ → ℝ} {δ L κ : ℝ} (hp : IsProfile lam δ L κ)
    {q : ℂ × ℂ} (hW : 0 < regDepth lam (-q.1.im) q.2) :
    0 ≤ lam ‖q.2‖ / regDepth lam (-q.1.im) q.2 ∧
      lam ‖q.2‖ / regDepth lam (-q.1.im) q.2 ≤ 1 := by
  exact @pcj_lam_ratio lam δ L κ hp q hW

example {j : Bool} {lam : ℝ → ℝ} {δ L κ η : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) (hp : IsProfile lam δ L κ) {q : ℂ × ℂ}
    (hW : 0 < regDepth lam (-q.1.im) q.2) (v : ℂ) :
    |fderiv ℝ (pcjLowering j lam η) q (0, v)| ≤ L * ‖v‖ := by
  exact @pcj_lowering_zeta_bound j lam δ L κ η hη hδ hp q hW v

example {j : Bool} {lam : ℝ → ℝ} {δ L κ ρ η : ℝ}
    (hp : IsProfile lam δ L κ) {q : ℂ × ℂ} (hq : q ∈ jBoxR2 j δ ρ η) (hi : q.1.im ≤ 0) :
    0 ≤ 1 - jCut η (q.1.re - jTau j) * (1 - (-q.1.im) / regDepth lam (-q.1.im) q.2) ∧
    1 - jCut η (q.1.re - jTau j) * (1 - (-q.1.im) / regDepth lam (-q.1.im) q.2) ≤ 1 := by
  exact @pcj_effective_ratio j lam δ L κ ρ η hp q hq hi

example {j : Bool} {η : ℝ} (hη : 0 < η) (q v : ℂ × ℂ)
    (hv : v.1.re = 0) :
    fderiv ℝ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q v = 0 := by
  exact @pcj_cutoff_direction j η hη q v hv

example {j : Bool} {lam : ℝ → ℝ} {δ L κ η : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) (hp : IsProfile lam δ L κ) {q : ℂ × ℂ}
    (hW : 0 < regDepth lam (-q.1.im) q.2) (v : ℂ) :
    fderiv ℝ (pcjLowering j lam η) q (0, v) =
      jCut η (q.1.re - jTau j) * (lam ‖q.2‖ *
        fderiv ℝ (fun p : ℂ × ℂ => lam ‖p.2‖) q (0, v) /
          regDepth lam (-q.1.im) q.2) := by
  exact @pcj_lowering_zeta j lam δ L κ η hη hδ hp q hW v

example {j : Bool} {lam : ℝ → ℝ} {δ L κ η : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) (hp : IsProfile lam δ L κ) {q : ℂ × ℂ}
    (hW : 0 < regDepth lam (-q.1.im) q.2) :
    fderiv ℝ (pcjLowering j lam η) q (Complex.I, 0) =
      jCut η (q.1.re - jTau j) * (1 - (-q.1.im) / regDepth lam (-q.1.im) q.2) := by
  exact @pcj_lowering_im j lam δ L κ η hη hδ hp q hW

example {a b W X : ℝ} (hW : 0 < W) :
    HasDerivAt (coneModel a b W) (pcjSlope a b (2 * X / W)) X := by
  exact @pcj_hasDerivAt_coneModel a b W X hW

example {a b y : ℝ} (hab : b - a ≤ 2) :
    pcjSlope a b y ≤ - min a b := by
  exact @pcj_slope_le a b y hab

example (y : ℝ) : pcjSlope (1 / 2) (3 / 2) y ≤ -1 / 2 := by
  exact @pcj_slope_pos_sign y

example (y : ℝ) : pcjSlope (2 * Real.pi + 1 / 2) (3 / 2) y ≤ -3 / 2 := by
  exact @pcj_slope_neg_sign y

example {a A y t B : ℝ} (ha : 1 / 2 ≤ a) (hA : a ≤ A)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hB : 0 ≤ B) (hd : stD y ≤ B) :
    |pcjCr a y t| ≤ 1 + (A + 2) * B := by
  exact @pcj_cr_bound a A y t B ha hA ht0 ht1 hB hd

example {a y t C p : ℝ} (ha : 1 / 2 ≤ a) (hC : 1 ≤ C)
    (hp0 : 0 < p) (hp : p ≤ 1 / (2 * C ^ 2)) (hcr : |pcjCr a y t| ≤ C)
    (j : Bool) (v : ℂ × ℂ) : p / 4 * nsq v ≤ jPair p j (pcjModelD a j y t v) v := by
  exact @pcj_model_coercive a y t C p ha hC hp0 hp hcr j v

example {lam : ℝ → ℝ} {δ L κ : ℝ}
    (hp : IsProfile lam δ L κ) (s : ℝ) : 0 ≤ lam s := by
  exact @pcj_profile_nonneg lam δ L κ hp s

example {lam : ℝ → ℝ} {δ L κ : ℝ}
    (hp : IsProfile lam δ L κ) : 0 ≤ κ := by
  exact @pcj_kappa_nonneg lam δ L κ hp

example {lam : ℝ → ℝ} {δ L κ : ℝ}
    (hp : IsProfile lam δ L κ) (D : ℝ) (ζ : ℂ) :
    regDepth lam D ζ ≤ |D| + κ := by
  exact @pcj_regDepth_le lam δ L κ hp D ζ

example {lam : ℝ → ℝ} {δ L κ : ℝ} (hδ : 0 < δ)
    (hp : IsProfile lam δ L κ) {q : ℂ × ℂ} (hW : 0 < regDepth lam (-q.1.im) q.2) :
    ContDiffAt ℝ ∞ (pcjRegPoint lam) q := by
  exact @pcj_cda_regPoint lam δ L κ hδ hp q hW

example {lam : ℝ → ℝ} {δ L κ : ℝ} (hp : IsProfile lam δ L κ)
    {j : Bool} {ρ η r : ℝ} (hη : 0 < η) (hr : 2 * η ≤ r) (hκ : κ ≤ η)
    {q : ℂ × ℂ} (hq : q ∈ jBoxR2 j δ ρ η) : pcjRegPoint lam q ∈ jSrc ρ r j := by
  exact @pcj_regPoint_mem lam δ L κ hp j ρ η r hη hr hκ q hq

example (negative : Bool) (lam : ℝ → ℝ) (p : ℂ × ℂ) :
    jBase negative (pcjRegPoint lam p) = collarBase negative (regDepth lam (-p.1.im) p.2)
      (AffineMap.lineMap (BoundaryPeriodicLocal.leftParameter negative)
        (BoundaryPeriodicLocal.rightParameter negative) (2 * p.1.re), p.2.re) := by
  exact @pcj_jBase_regPoint negative lam p

example (negative j : Bool) {lam : ℝ → ℝ} {δ L κ : ℝ}
    (hδ : 0 < δ) (hp : IsProfile lam δ L κ) {q : ℂ × ℂ}
    (hW : 0 < regDepth lam (-q.1.im) q.2) (hg : pcjRegPoint lam q ∈ goodL negative) :
    ContDiffAt ℝ ∞ (jLocalR negative j lam) q := by
  exact @pcj_cda_jLocalR negative j lam δ L κ hδ hp q hW hg

example (negative j : Bool) {lam : ℝ → ℝ} {δ L κ η : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) (hp : IsProfile lam δ L κ) {q : ℂ × ℂ}
    (hW : 0 < regDepth lam (-q.1.im) q.2) (hg : pcjRegPoint lam q ∈ goodL negative) :
    ContDiffAt ℝ ∞ (jLocalR2 negative j lam η) q := by
  exact @pcj_cda_jLocalR2 negative j lam δ L κ η hη hδ hp q hW hg

example (negative j : Bool) {lam : ℝ → ℝ} {δ L κ η : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) (hp : IsProfile lam δ L κ) {q : ℂ × ℂ}
    (hW : 0 < regDepth lam (-q.1.im) q.2) (hg : pcjRegPoint lam q ∈ goodL negative)
    (hb : q ∈ goodB j) : ContDiffAt ℝ ∞ (jPolarR2 negative j lam η) q := by
  exact @pcj_cda_jPolarR2 negative j lam δ L κ η hη hδ hp q hW hg hb

example (negative j : Bool) {ρ : ℝ} (hρ : ρ < 1 / 16) :
    ∃ η c : ℝ, 0 < η ∧ η ≤ 1 / 32 ∧ η < 9 / 1000 ∧ 0 < c ∧ c < 1 / 8 ∧
      ∀ (δ : ℝ) (lam : ℝ → ℝ) (L κ : ℝ), 0 < δ → δ < ρ →
        IsProfile lam δ L κ → L ≤ c → κ ≤ c * η →
        ContDiffOn ℝ ∞ (jPolarR2 negative j lam η) (jBoxR2 j δ ρ η) := by
  exact @pcj_J0 negative j ρ hρ

example : ℝ := pcjEta
example : ℝ := pcjC
example : (ℝ → ℝ) → (ℂ × ℂ) → (ℂ × ℂ) := pcjRegPoint
example : Bool → (ℝ → ℝ) → ℝ → (ℂ × ℂ) → ℝ := pcjLowering
example : ℝ → ℝ → ℝ → ℝ := pcjSlope
example : ℝ → ℝ → ℝ → ℝ := pcjCr
example : ℝ → Bool → ℝ → ℝ → (ℂ × ℂ) → (ℂ × ℂ) := pcjModelD

-- Definition identity only: this is not a proof of the open target.
example : pcollA3JunctionTargetR2 =
  (∀ (negative j : Bool) (ρ : ℝ), ρ < 1 / 16 → ∃ η₀ c : ℝ, 0 < η₀ ∧ η₀ ≤ 1 / 32 ∧ 0 < c ∧
    ∀ (δ : ℝ) (lam : ℝ → ℝ) (L κ : ℝ), 0 < δ → δ < ρ → IsProfile lam δ L κ → L ≤ c → κ ≤ c * η₀ →
      ContDiffOn ℝ ∞ (jPolarR2 negative j lam η₀) (jBoxR2 j δ ρ η₀) ∧
      InjOn (jPolarR2 negative j lam η₀) (jBoxR2 j δ ρ η₀ ∩ {q | q.1.im ≤ 0}) ∧
      (∀ q ∈ jBoxR2 j δ ρ η₀ ∩ {q | q.1.im ≤ 0}, (fderiv ℝ (jPolarR2 negative j lam η₀) q).IsInvertible) ∧
      IsOpen (jPolarR2 negative j lam η₀ '' (jBoxR2 j δ ρ η₀ ∩ {q | q.1.im < 0}))) := rfl

end Poincare4D.ParentCollarLead
