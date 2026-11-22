import A9ZLocalArcMath

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
open Set Metric Topology Filter
open scoped ContDiff

namespace Poincare4D.A9Y
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open ThreeStageSmoothAtlas (expI collarRadius1 collarRadius2 cda_collarRadius1 cda_collarRadius2
  cda_cA contDiff_expI)

/-- Radial norms of the scaled local-arc core map on `(u, τ) ∈ (0, 1) × [0, 1/2]`. -/
def localArcR1 (b : Bool) (r D₀ u τ : ℝ) : ℝ :=
  s1Prof r D₀ u τ * collarRadius1 (collarDepthProf r D₀ u) (localSigma b (collarDepthProf r D₀ u) τ)

def localArcR2 (b : Bool) (r D₀ u τ : ℝ) : ℝ :=
  s2Prof r D₀ u τ * collarRadius2 (collarDepthProf r D₀ u) (localSigma b (collarDepthProf r D₀ u) τ)

/-- Full 4D scaled local-arc map in `closedCrossSet` coordinates. -/
def localArcCoreMap (b : Bool) (r D₀ : ℝ) (x : ℝ × ℝ) : Ambient :=
  localArcScaled b (s1Prof r D₀ x.1 x.2) (s2Prof r D₀ x.1 x.2) (collarDepthProf r D₀ x.1) x.2

section LocalArcRank
variable {b : Bool} {r D₀ : ℝ} (hr : 0 < r) (hD₀ : 0 < D₀) (hDr : D₀ ≤ r / 32) (hDsmall : 2 * D₀ ≤ 1 / 64)
include hr hD₀ hDr hDsmall

theorem localArcCoreMap_norms {u τ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2) :
    ‖(localArcCoreMap b r D₀ (u, τ)).1‖ = localArcR1 b r D₀ u τ ∧
    ‖(localArcCoreMap b r D₀ (u, τ)).2‖ = localArcR2 b r D₀ u τ := by
  obtain ⟨hd0, hd1⟩ := collarDepthProf_bounds hr hD₀ hDr hu1
  obtain ⟨hl1, hl2, -, -, -⟩ := collarRadii_local_bounds b hd0 (hd1.trans hDsmall) hτ0 hτ1
  have hr1 : 0 ≤ collarRadius1 (collarDepthProf r D₀ u) (localSigma b (collarDepthProf r D₀ u) τ) := by
    norm_num [normalRadius] at hl1; linarith
  have hr2 : 0 ≤ collarRadius2 (collarDepthProf r D₀ u) (localSigma b (collarDepthProf r D₀ u) τ) := by
    norm_num [normalRadius] at hl2; linarith
  have hs0 : 0 ≤ collarScaleProf r D₀ u := (collarScaleProf_bounds hr hD₀ hDr hu0 hu1).1
  have hs1 : 0 ≤ s1Prof r D₀ u τ := hs0.trans (s1Prof_bounds hr hD₀ hDr hu0 hu1).1
  have hs2 : 0 ≤ s2Prof r D₀ u τ := hs0.trans (s2Prof_bounds hr hD₀ hDr hu0 hu1).1
  unfold localArcCoreMap localArcScaled localArcR1 localArcR2
  constructor
  · change ‖(s1Prof r D₀ u τ * _) • (Circle.exp _ : ℂ)‖ = _
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (mul_nonneg hs1 hr1)]
  · change ‖(s2Prof r D₀ u τ * _) • (Circle.exp _ : ℂ)‖ = _
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (mul_nonneg hs2 hr2)]

theorem localArcCoreMap_contDiffAt {u τ : ℝ} (_hu0 : 0 < u) (hu1 : u < 1) :
    ContDiffAt ℝ ∞ (localArcCoreMap b r D₀) (u, τ) := by
  have hdpos : collarDepthProf r D₀ u ≠ 0 := (collarDepthProf_pos hr hD₀ hDr hu1).ne'
  have hD : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => collarDepthProf r D₀ x.1) (u, τ) :=
    (contDiff_collarDepthProf hr hD₀ hDr).contDiffAt.comp (u, τ) contDiffAt_fst
  have hS : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => collarScaleProf r D₀ x.1) (u, τ) :=
    (contDiff_collarScaleProf hr hD₀ hDr).contDiffAt.comp (u, τ) contDiffAt_fst
  have hχ1 : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => chi1 x.2) (u, τ) := contDiff_chi1.contDiffAt.comp (u, τ) contDiffAt_snd
  have hχ2 : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => chi2 x.2) (u, τ) := contDiff_chi2.contDiffAt.comp (u, τ) contDiffAt_snd
  have hs1 : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => s1Prof r D₀ x.1 x.2) (u, τ) :=
    ((contDiffAt_const.sub hχ1).mul hS).add hχ1
  have hs2 : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => s2Prof r D₀ x.1 x.2) (u, τ) :=
    ((contDiffAt_const.sub hχ2).mul hS).add hχ2
  have hp : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => ((x.2, (0 : ℂ)), collarDepthProf r D₀ x.1)) (u, τ) :=
    (contDiffAt_snd.prodMk contDiffAt_const).prodMk hD
  have hcA : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => ThreeStageSmoothAtlas.cA b ((x.2, 0), collarDepthProf r D₀ x.1)) (u, τ) :=
    ContDiffAt.comp (g := ThreeStageSmoothAtlas.cA b) (u, τ)
      (cda_cA b (p := ((τ, 0), collarDepthProf r D₀ u)) hdpos) hp
  have hσ : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => localSigma b (collarDepthProf r D₀ x.1) x.2) (u, τ) := by
    have : (fun x : ℝ × ℝ => localSigma b (collarDepthProf r D₀ x.1) x.2) =
        fun x => (ThreeStageSmoothAtlas.cA b ((x.2, 0), collarDepthProf r D₀ x.1)).1 :=
      funext fun x => localSigma_eq_cA b _ _
    rw [this]; exact hcA.fst
  have hθ : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => localTheta b (collarDepthProf r D₀ x.1) x.2) (u, τ) := by
    have : (fun x : ℝ × ℝ => localTheta b (collarDepthProf r D₀ x.1) x.2) =
        fun x => (ThreeStageSmoothAtlas.cA b ((x.2, 0), collarDepthProf r D₀ x.1)).2.1 :=
      funext fun x => localTheta_eq_cA1 b _ _
    rw [this]; exact hcA.snd.fst
  have hr1 : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ =>
      collarRadius1 (collarDepthProf r D₀ x.1) (localSigma b (collarDepthProf r D₀ x.1) x.2)) (u, τ) :=
    cda_collarRadius1 hD hσ hdpos
  have hr2 : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ =>
      collarRadius2 (collarDepthProf r D₀ x.1) (localSigma b (collarDepthProf r D₀ x.1) x.2)) (u, τ) :=
    cda_collarRadius2 hD hσ hdpos
  unfold localArcCoreMap localArcScaled
  exact ((hs1.mul hr1).smul (contDiff_expI.contDiffAt.comp (u, τ) hθ)).prodMk
    ((hs2.mul hr2).smul (contDiff_expI.contDiffAt.comp (u, τ) hθ))

theorem localArcRadii_partials {u τ : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2) :
    ∃ (a₁ b₁ a₂ b₂ : ℝ),
      HasDerivAt (fun x => localArcR1 b r D₀ x τ) a₁ u ∧
      HasDerivAt (fun t => localArcR1 b r D₀ u t) b₁ τ ∧
      HasDerivAt (fun x => localArcR2 b r D₀ x τ) a₂ u ∧
      HasDerivAt (fun t => localArcR2 b r D₀ u t) b₂ τ ∧
      0 ≤ a₁ ∧ 0 ≤ a₂ ∧ (0 < a₁ ∨ 0 < a₂) ∧ b₁ < 0 ∧ 0 < b₂ := by
  have hdpos : 0 < collarDepthProf r D₀ u := collarDepthProf_pos hr hD₀ hDr hu1
  obtain ⟨hd0, hd1⟩ := collarDepthProf_bounds hr hD₀ hDr hu1.le
  obtain ⟨hl1, hl2, -, -, -⟩ := collarRadii_local_bounds b hd0 (hd1.trans hDsmall) hτ0 hτ1
  have hr1pos : 0 < collarRadius1 (collarDepthProf r D₀ u) (localSigma b (collarDepthProf r D₀ u) τ) := by
    norm_num [normalRadius] at hl1; linarith
  have hr2pos : 0 < collarRadius2 (collarDepthProf r D₀ u) (localSigma b (collarDepthProf r D₀ u) τ) := by
    norm_num [normalRadius] at hl2; linarith
  obtain ⟨hs0, hs1⟩ := collarScaleProf_bounds hr hD₀ hDr hu0.le hu1.le
  have hspos : 0 < collarScaleProf r D₀ u := collarScaleProf_pos hr hD₀ hDr hu0 hu1.le
  have hs1pos : 0 < s1Prof r D₀ u τ := hspos.trans_le (s1Prof_bounds hr hD₀ hDr hu0.le hu1.le).1
  have hs2pos : 0 < s2Prof r D₀ u τ := hspos.trans_le (s2Prof_bounds hr hD₀ hDr hu0.le hu1.le).1
  obtain ⟨⟨r1d, hr1d, hr1dneg⟩, ⟨r2d, hr2d, hr2dneg⟩⟩ := hasDerivAt_collarRadii_d b hdpos τ
  obtain ⟨⟨r1t, hr1t, hr1tneg⟩, ⟨r2t, hr2t, hr2tpos⟩⟩ := hasDerivAt_collarRadii_tau b hdpos τ
  have hDu := hasDerivAt_collarDepthProf hr hD₀ hDr u
  have hSu := hasDerivAt_collarScaleProf hr hD₀ hDr u
  set S' := deriv (collarScaleProf r D₀) u
  have hSu' : HasDerivAt (collarScaleProf r D₀) S' u := hSu.congr_deriv hSu.deriv.symm
  have hSnn : 0 ≤ S' := deriv_collarScaleProf_nonneg hr hD₀ hDr hu1.le
  have hInn : 0 ≤ collarDepthIntegrand r D₀ u := collarDepthIntegrand_nonneg hr D₀ u
  have hs1u : HasDerivAt (fun x => s1Prof r D₀ x τ) ((1 - chi1 τ) * S') u := by
    unfold s1Prof; exact (hSu'.const_mul (1 - chi1 τ)).add_const (chi1 τ)
  have hs2u : HasDerivAt (fun x => s2Prof r D₀ x τ) ((1 - chi2 τ) * S') u := by
    unfold s2Prof; exact (hSu'.const_mul (1 - chi2 τ)).add_const (chi2 τ)
  have hR1u := hs1u.mul (hr1d.comp u hDu)
  have hR2u := hs2u.mul (hr2d.comp u hDu)
  set c1' := deriv chi1 τ
  set c2' := deriv chi2 τ
  have hc1d : HasDerivAt chi1 c1' τ := (hasDerivAt_chi1 τ).congr_deriv (hasDerivAt_chi1 τ).deriv.symm
  have hc2d : HasDerivAt chi2 c2' τ := (hasDerivAt_chi2 τ).congr_deriv (hasDerivAt_chi2 τ).deriv.symm
  have hc1np : c1' ≤ 0 := deriv_chi1_nonpos τ
  have hc2nn : 0 ≤ c2' := deriv_chi2_nonneg τ
  have hs1t : HasDerivAt (fun t => s1Prof r D₀ u t) (c1' * (1 - collarScaleProf r D₀ u)) τ := by
    unfold s1Prof
    exact (((hc1d.const_sub 1).mul_const (collarScaleProf r D₀ u)).add hc1d).congr_deriv (by ring)
  have hs2t : HasDerivAt (fun t => s2Prof r D₀ u t) (c2' * (1 - collarScaleProf r D₀ u)) τ := by
    unfold s2Prof
    exact (((hc2d.const_sub 1).mul_const (collarScaleProf r D₀ u)).add hc2d).congr_deriv (by ring)
  have hR1t := hs1t.mul hr1t
  have hR2t := hs2t.mul hr2t
  obtain ⟨hχ10, hχ11⟩ := chi1_bounds τ
  obtain ⟨hχ20, hχ21⟩ := chi2_bounds τ
  have hterm1 : 0 ≤ (1 - chi1 τ) * S' * collarRadius1 (collarDepthProf r D₀ u) (localSigma b (collarDepthProf r D₀ u) τ) :=
    mul_nonneg (mul_nonneg (by linarith) hSnn) hr1pos.le
  have hterm2 : 0 ≤ (1 - chi2 τ) * S' * collarRadius2 (collarDepthProf r D₀ u) (localSigma b (collarDepthProf r D₀ u) τ) :=
    mul_nonneg (mul_nonneg (by linarith) hSnn) hr2pos.le
  have htermD1 : 0 ≤ s1Prof r D₀ u τ * (r1d * -collarDepthIntegrand r D₀ u) :=
    mul_nonneg hs1pos.le (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
  have htermD2 : 0 ≤ s2Prof r D₀ u τ * (r2d * -collarDepthIntegrand r D₀ u) :=
    mul_nonneg hs2pos.le (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
  refine ⟨_, _, _, _, hR1u, hR1t, hR2u, hR2t, add_nonneg hterm1 htermD1, add_nonneg hterm2 htermD2, ?_, ?_, ?_⟩
  · obtain ⟨_, h23, _, _⟩ := profU_bounds hr hD₀ hDr
    rcases lt_or_ge u (profU3 r D₀) with hlt | hge
    · have hSpos : 0 < S' := deriv_collarScaleProf_pos hr hD₀ hDr hlt
      rcases chi1_or_chi2_zero τ with h0 | h0
      · left; exact add_pos_of_pos_of_nonneg (by rw [h0, sub_zero, one_mul]; exact mul_pos hSpos hr1pos) htermD1
      · right; exact add_pos_of_pos_of_nonneg (by rw [h0, sub_zero, one_mul]; exact mul_pos hSpos hr2pos) htermD2
    · have hIpos : 0 < collarDepthIntegrand r D₀ u := collarDepthIntegrand_pos hr hD₀ hDr (lt_of_lt_of_le h23 hge)
      left; exact add_pos_of_nonneg_of_pos hterm1 (mul_pos hs1pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)))
  · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc1np (by linarith)) hr1pos.le)
      (mul_neg_of_pos_of_neg hs1pos hr1tneg)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hc2nn (by linarith)) hr2pos.le)
      (mul_pos hs2pos hr2tpos)

theorem localArcRadii_rank {u τ : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2) :
    let R : ℝ × ℝ → ℝ × ℝ := fun x => (localArcR1 b r D₀ x.1 x.2, localArcR2 b r D₀ x.1 x.2)
    ContDiffAt ℝ ∞ R (u, τ) ∧ Function.Injective (fderiv ℝ R (u, τ)) := by
  have hcd := localArcCoreMap_contDiffAt hr hD₀ hDr hDsmall (b := b) (τ := τ) hu0 hu1
  obtain ⟨a₁, b₁, a₂, b₂, ha₁, hb₁, ha₂, hb₂, ha₁0, ha₂0, hpos, hb₁neg, hb₂pos⟩ :=
    localArcRadii_partials hr hD₀ hDr hDsmall (b := b) hu0 hu1 hτ0 hτ1
  obtain ⟨hn1, hn2⟩ := localArcCoreMap_norms hr hD₀ hDr hDsmall (b := b) hu0.le hu1.le hτ0 hτ1
  have hdpos : 0 < collarDepthProf r D₀ u := collarDepthProf_pos hr hD₀ hDr hu1
  obtain ⟨hd0, hd1⟩ := collarDepthProf_bounds hr hD₀ hDr hu1.le
  obtain ⟨hl1, hl2, -, -, -⟩ := collarRadii_local_bounds b hd0 (hd1.trans hDsmall) hτ0 hτ1
  have hr1pos : 0 < collarRadius1 (collarDepthProf r D₀ u) (localSigma b (collarDepthProf r D₀ u) τ) := by
    norm_num [normalRadius] at hl1; linarith
  have hr2pos : 0 < collarRadius2 (collarDepthProf r D₀ u) (localSigma b (collarDepthProf r D₀ u) τ) := by
    norm_num [normalRadius] at hl2; linarith
  have hspos : 0 < collarScaleProf r D₀ u := collarScaleProf_pos hr hD₀ hDr hu0 hu1.le
  have hs1pos : 0 < s1Prof r D₀ u τ := hspos.trans_le (s1Prof_bounds hr hD₀ hDr hu0.le hu1.le).1
  have hs2pos : 0 < s2Prof r D₀ u τ := hspos.trans_le (s2Prof_bounds hr hD₀ hDr hu0.le hu1.le).1
  have hRcd : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => (localArcR1 b r D₀ x.1 x.2, localArcR2 b r D₀ x.1 x.2)) (u, τ) := by
    have hnorm : ContDiffAt ℝ ∞ (fun p : Ambient => (‖p.1‖, ‖p.2‖)) (localArcCoreMap b r D₀ (u, τ)) := by
      have hne1 : (localArcCoreMap b r D₀ (u, τ)).1 ≠ 0 :=
        norm_pos_iff.mp (hn1.symm ▸ mul_pos hs1pos hr1pos)
      have hne2 : (localArcCoreMap b r D₀ (u, τ)).2 ≠ 0 :=
        norm_pos_iff.mp (hn2.symm ▸ mul_pos hs2pos hr2pos)
      exact ((contDiffAt_norm ℝ hne1).comp _ contDiffAt_fst).prodMk
        ((contDiffAt_norm ℝ hne2).comp _ contDiffAt_snd)
    have hcomp := hnorm.comp (u, τ) hcd
    have hev : (fun x : ℝ × ℝ => (localArcR1 b r D₀ x.1 x.2, localArcR2 b r D₀ x.1 x.2)) =ᶠ[𝓝 (u, τ)]
        fun x => (‖(localArcCoreMap b r D₀ x).1‖, ‖(localArcCoreMap b r D₀ x).2‖) := by
      have hD : Continuous (fun x : ℝ × ℝ => collarDepthProf r D₀ x.1) := (contDiff_collarDepthProf hr hD₀ hDr).continuous.comp continuous_fst
      have hS : Continuous (fun x : ℝ × ℝ => collarScaleProf r D₀ x.1) := (contDiff_collarScaleProf hr hD₀ hDr).continuous.comp continuous_fst
      have hσ : Continuous (fun x : ℝ × ℝ => localSigma b (collarDepthProf r D₀ x.1) x.2) := by
        have : (fun x : ℝ × ℝ => localSigma b (collarDepthProf r D₀ x.1) x.2) =
            fun x => (ThreeStageSmoothAtlas.cA b ((x.2, 0), collarDepthProf r D₀ x.1)).1 := funext fun x => localSigma_eq_cA b _ _
        rw [this]; exact continuous_fst.comp ((ThreeStageSmoothAtlas.continuous_cA b).comp ((continuous_snd.prodMk continuous_const).prodMk hD))
      have hR1p : ContinuousAt (fun x : ℝ × ℝ => localArcR1 b r D₀ x.1 x.2) (u, τ) := by
        unfold localArcR1 s1Prof collarRadius1
        exact (((continuous_const.sub (contDiff_chi1.continuous.comp continuous_snd)).mul hS).add
          (contDiff_chi1.continuous.comp continuous_snd)).mul
          ((continuous_const.add ((hσ.add ((hσ.pow 2).add (hD.pow 2)).sqrt).div_const 2)).sub hD) |>.continuousAt
      have hR2p : ContinuousAt (fun x : ℝ × ℝ => localArcR2 b r D₀ x.1 x.2) (u, τ) := by
        unfold localArcR2 s2Prof collarRadius2
        exact (((continuous_const.sub (contDiff_chi2.continuous.comp continuous_snd)).mul hS).add
          (contDiff_chi2.continuous.comp continuous_snd)).mul
          ((continuous_const.add ((hσ.neg.add ((hσ.pow 2).add (hD.pow 2)).sqrt).div_const 2)).sub hD) |>.continuousAt
      filter_upwards [hR1p.eventually (lt_mem_nhds (show 0 < localArcR1 b r D₀ u τ from mul_pos hs1pos hr1pos)),
        hR2p.eventually (lt_mem_nhds (show 0 < localArcR2 b r D₀ u τ from mul_pos hs2pos hr2pos))] with x hx1 hx2
      unfold localArcCoreMap localArcScaled
      exact Prod.ext
        (by change localArcR1 b r D₀ x.1 x.2 = ‖(localArcR1 b r D₀ x.1 x.2) • (Circle.exp _ : ℂ)‖; rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hx1.le])
        (by change localArcR2 b r D₀ x.1 x.2 = ‖(localArcR2 b r D₀ x.1 x.2) • (Circle.exp _ : ℂ)‖; rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hx2.le])
    exact hcomp.congr_of_eventuallyEq hev
  refine ⟨hRcd, ?_⟩
  set R : ℝ × ℝ → ℝ × ℝ := fun x => (localArcR1 b r D₀ x.1 x.2, localArcR2 b r D₀ x.1 x.2)
  have hDiff : HasFDerivAt R (fderiv ℝ R (u, τ)) (u, τ) := (hRcd.differentiableAt (by simp)).hasFDerivAt
  have he1 : fderiv ℝ R (u, τ) (1, 0) = (a₁, a₂) := by
    have h1 := hDiff.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u τ))
    exact h1.unique (ha₁.prodMk ha₂)
  have he2 : fderiv ℝ R (u, τ) (0, 1) = (b₁, b₂) := by
    have h2 := hDiff.comp_hasDerivAt τ ((hasDerivAt_const τ u).prodMk (hasDerivAt_id τ))
    exact h2.unique (hb₁.prodMk hb₂)
  rw [injective_iff_map_eq_zero]
  rintro ⟨du, dτ⟩ hker
  have hlin : fderiv ℝ R (u, τ) (du, dτ) = (du * a₁ + dτ * b₁, du * a₂ + dτ * b₂) := by
    have hdec : (du, dτ) = du • (1, 0) + dτ • (0, 1) := by ext <;> simp
    rw [hdec, map_add, map_smul, map_smul, he1, he2]; ext <;> simp
  rw [hlin] at hker
  have e1 : du * a₁ + dτ * b₁ = 0 := congrArg Prod.fst hker
  have e2 : du * a₂ + dτ * b₂ = 0 := congrArg Prod.snd hker
  have hdet : 0 < a₁ * b₂ - a₂ * b₁ := by rcases hpos with h | h <;> nlinarith
  have hdu : du * (a₁ * b₂ - a₂ * b₁) = 0 := by linear_combination b₂ * e1 - b₁ * e2
  have hdτ : dτ * (a₁ * b₂ - a₂ * b₁) = 0 := by linear_combination a₁ * e2 - a₂ * e1
  exact Prod.ext ((mul_eq_zero.mp hdu).resolve_right hdet.ne') ((mul_eq_zero.mp hdτ).resolve_right hdet.ne')

theorem localArcRadii_inj :
    InjOn (fun x : ℝ × ℝ => (localArcR1 b r D₀ x.1 x.2, localArcR2 b r D₀ x.1 x.2))
      (Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 2)) := by
  have hRu_mono : ∀ τ ∈ Icc (0 : ℝ) (1 / 2),
      MonotoneOn (fun u => localArcR1 b r D₀ u τ) (Ioo 0 1) ∧ MonotoneOn (fun u => localArcR2 b r D₀ u τ) (Ioo 0 1) := fun τ hτ =>
    ⟨monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
      (fun u hu => let ⟨_, _, _, _, h1, _, _, _, _⟩ := localArcRadii_partials hr hD₀ hDr hDsmall (b := b) hu.1 hu.2 hτ.1 hτ.2; h1.continuousAt.continuousWithinAt)
      (fun u hu => by rw [interior_Ioo] at hu; exact let ⟨_, _, _, _, h1, _, _, _, _⟩ := localArcRadii_partials hr hD₀ hDr hDsmall (b := b) hu.1 hu.2 hτ.1 hτ.2; h1.differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [interior_Ioo] at hu; obtain ⟨a₁, _, _, _, h1, _, _, _, ha₁, _⟩ := localArcRadii_partials hr hD₀ hDr hDsmall (b := b) hu.1 hu.2 hτ.1 hτ.2; rw [h1.deriv]; exact ha₁),
     monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
      (fun u hu => let ⟨_, _, _, _, _, _, h2, _, _⟩ := localArcRadii_partials hr hD₀ hDr hDsmall (b := b) hu.1 hu.2 hτ.1 hτ.2; h2.continuousAt.continuousWithinAt)
      (fun u hu => by rw [interior_Ioo] at hu; exact let ⟨_, _, _, _, _, _, h2, _, _⟩ := localArcRadii_partials hr hD₀ hDr hDsmall (b := b) hu.1 hu.2 hτ.1 hτ.2; h2.differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [interior_Ioo] at hu; obtain ⟨_, _, a₂, _, _, _, h2, _, _, ha₂, _⟩ := localArcRadii_partials hr hD₀ hDr hDsmall (b := b) hu.1 hu.2 hτ.1 hτ.2; rw [h2.deriv]; exact ha₂)⟩
  have hRt_strict : ∀ u ∈ Ioo (0 : ℝ) 1,
      StrictAntiOn (fun τ => localArcR1 b r D₀ u τ) (Icc 0 (1 / 2)) ∧ StrictMonoOn (fun τ => localArcR2 b r D₀ u τ) (Icc 0 (1 / 2)) := fun u hu =>
    ⟨strictAntiOn_of_deriv_neg (convex_Icc 0 (1 / 2))
      (fun τ hτ => let ⟨_, _, _, _, _, h1, _, _, _⟩ := localArcRadii_partials hr hD₀ hDr hDsmall (b := b) hu.1 hu.2 hτ.1 hτ.2; h1.continuousAt.continuousWithinAt)
      (fun τ hτ => by rw [interior_Icc] at hτ; obtain ⟨_, b₁, _, _, _, h1, _, _, _, _, _, hb₁, _⟩ := localArcRadii_partials hr hD₀ hDr hDsmall (b := b) hu.1 hu.2 hτ.1.le hτ.2.le; rw [h1.deriv]; exact hb₁),
     strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2))
      (fun τ hτ => let ⟨_, _, _, _, _, _, _, h2, _⟩ := localArcRadii_partials hr hD₀ hDr hDsmall (b := b) hu.1 hu.2 hτ.1 hτ.2; h2.continuousAt.continuousWithinAt)
      (fun τ hτ => by rw [interior_Icc] at hτ; obtain ⟨_, _, _, b₂, _, _, _, h2, _, _, _, _, hb₂⟩ := localArcRadii_partials hr hD₀ hDr hDsmall (b := b) hu.1 hu.2 hτ.1.le hτ.2.le; rw [h2.deriv]; exact hb₂)⟩
  have step : ∀ {u₁ u₂ τ₁ τ₂ : ℝ}, u₁ ≤ u₂ →
      (u₁, τ₁) ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 2) →
      (u₂, τ₂) ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 2) →
      localArcR1 b r D₀ u₁ τ₁ = localArcR1 b r D₀ u₂ τ₂ →
      localArcR2 b r D₀ u₁ τ₁ = localArcR2 b r D₀ u₂ τ₂ →
      u₁ = u₂ ∧ τ₁ = τ₂ := by
    intro u₁ u₂ τ₁ τ₂ hle h1 h2 e1 e2
    have hτ : τ₁ = τ₂ := by
      rcases lt_trichotomy τ₁ τ₂ with hlt | heq | hgt
      · have hA := (hRu_mono τ₁ h1.2).2 h1.1 h2.1 hle
        have hB := (hRt_strict u₂ h2.1).2 h1.2 h2.2 hlt
        linarith
      · exact heq
      · have hA := (hRt_strict u₁ h1.1).1 h2.2 h1.2 hgt
        have hB := (hRu_mono τ₂ h2.2).1 h1.1 h2.1 hle
        linarith
    subst hτ
    refine ⟨?_, rfl⟩
    by_contra hne
    have hlt : u₁ < u₂ := lt_of_le_of_ne hle hne
    have hsum : StrictMonoOn (fun u => localArcR1 b r D₀ u τ₁ + localArcR2 b r D₀ u τ₁) (Ioo 0 1) :=
      strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
        (fun u hu => let ⟨_, _, _, _, ha, _, hb, _, _⟩ := localArcRadii_partials hr hD₀ hDr hDsmall (b := b) hu.1 hu.2 h1.2.1 h1.2.2; (ha.add hb).continuousAt.continuousWithinAt)
        fun u hu => by
          rw [interior_Ioo] at hu
          obtain ⟨a₁, _, a₂, _, ha, _, hb, _, ha₁, ha₂, hpos, _, _⟩ := localArcRadii_partials hr hD₀ hDr hDsmall (b := b) hu.1 hu.2 h1.2.1 h1.2.2
          have hsumd : HasDerivAt (fun x => localArcR1 b r D₀ x τ₁ + localArcR2 b r D₀ x τ₁) (a₁ + a₂) u := ha.add hb
          rw [hsumd.deriv]; rcases hpos with h | h <;> linarith
    have := hsum h1.1 h2.1 hlt
    linarith
  rintro ⟨u₁, τ₁⟩ h1 ⟨u₂, τ₂⟩ h2 heq
  have e1 := congrArg Prod.fst heq
  have e2 := congrArg Prod.snd heq
  rcases le_total u₁ u₂ with h | h
  · obtain ⟨hu, hτ⟩ := step h h1 h2 e1 e2; exact Prod.ext hu hτ
  · obtain ⟨hu, hτ⟩ := step h h2 h1 e1.symm e2.symm; exact Prod.ext hu.symm hτ.symm

end LocalArcRank
end Poincare4D.A9Y
