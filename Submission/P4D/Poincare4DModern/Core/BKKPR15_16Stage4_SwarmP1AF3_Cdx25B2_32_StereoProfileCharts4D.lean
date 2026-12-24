import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_29_RawStereoInputs4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Turn the master stereographic puncture profile into the exact open
overlap needed by the independent relative-frame construction. The
radial collar map has bijective derivative because the spherical
parametrization is immersive and factors through it. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

structure Cdx25B2StereoProfileData (ε_punc r₀ : ℝ) (γ_punc : Euc 2 → Euc 3) where
  σ : Euc 2 → Euc 3
  δ_σ : ℝ
  δ_col : ℝ
  γ_rad : ℝ → ℝ
  hδσ_pos : 0 < δ_σ
  hδσ_le : δ_σ ≤ 1 / 16
  hδcol_pos : 0 < δ_col
  hδcol_lt : δ_col ≤ 1 / 8
  hγrad_cd : ContDiffOn ℝ ∞ γ_rad (Set.Ioo (1 - 2 * δ_col) (1 + δ_σ))
  hγrad_1 : γ_rad 1 = 1 + ε_punc
  hγrad_deriv_neg : ∀ ρ, 1 - δ_col ≤ ρ → ρ ≤ 1 + δ_σ / 2 → deriv γ_rad ρ < 0
  hγrad_strictAnti : StrictAntiOn γ_rad (Set.Icc (1 - δ_col) (1 + δ_σ / 2))
  hγrad_bounds : ∀ ρ, 1 - δ_col ≤ ρ → ρ ≤ 1 →
    1 + ε_punc ≤ γ_rad ρ ∧ γ_rad ρ < 1 + (7 / 4) * ε_punc
  hγrad_ext_bounds : ∀ ρ, 1 - δ_col ≤ ρ → ρ ≤ 1 + δ_σ / 2 →
    0 < γ_rad ρ ∧ γ_rad ρ < 1 + (7 / 4) * ε_punc
  hσ_cd : ContDiffOn ℝ ∞ σ (Metric.ball (0 : Euc 2) (1 + δ_σ))
  hσ_sphere : ∀ u, ‖u‖ < 1 + δ_σ → ‖σ u‖ = 1
  hσ_imm : ∀ u, ‖u‖ < 1 + δ_σ → Function.Injective (fderiv ℝ σ u)
  hσ_inj : Set.InjOn σ (Metric.closedBall (0 : Euc 2) (1 + δ_σ / 2))
  hσ_collar : ∀ u, 1 - δ_col ≤ ‖u‖ → ‖u‖ ≤ 1 + δ_σ / 2 →
    σ u = γ_punc (γ_rad ‖u‖ • (‖u‖⁻¹ • u))
  hσ_range : ∀ p : Euc 3, ‖p‖ = 1 →
    (p ∈ σ '' Metric.closedBall (0 : Euc 2) 1 ↔ p ∉ γ_punc '' Metric.ball (0 : Euc 2) (1 + ε_punc))
  c_s : Bool → Euc 2
  R_s : Bool → ℝ
  δ_s : Bool → ℝ
  φ_s : Bool → Euc 2 → Euc 2
  hR_pos : ∀ s, 0 < R_s s
  hδ_pos : ∀ s, 0 < δ_s s
  hBall_half : ∀ s, Metric.closedBall (c_s s) (R_s s + δ_s s) ⊆ Metric.ball (0 : Euc 2) (1 / 2)
  hBalls_disj : Disjoint (Metric.closedBall (c_s true) (R_s true)) (Metric.closedBall (c_s false) (R_s false))
  hφ_cd : ∀ s, ContDiff ℝ ∞ (φ_s s)
  hφ_bij : ∀ s z, z ∈ Metric.closedBall (c_s s) (R_s s) → Function.Bijective (fderiv ℝ (φ_s s) z)
  hφ_inj : ∀ s, Set.InjOn (φ_s s) (Metric.closedBall (c_s s) (R_s s))
  hφ_image : ∀ s, φ_s s '' Metric.closedBall (c_s s) (R_s s) = Metric.closedBall (0 : Euc 2) (1 / 2 - r₀)
  hφ_image_open : ∀ s, φ_s s '' Metric.ball (c_s s) (R_s s) = Metric.ball (0 : Euc 2) (1 / 2 - r₀)
  hφ_le1 : ∀ s z, z ∈ Metric.ball (c_s s) (R_s s + δ_s s) → ‖φ_s s z‖ ≤ 1
  hCap_eq : ∀ s z (hz : z ∈ Metric.ball (c_s s) (R_s s + δ_s s)),
    σ z = (swarmContractionCapParam s ⟨φ_s s z, mem_closedBall_zero_iff.mpr (hφ_le1 s z hz)⟩).1
  hCap_mem_iff : ∀ (s : Bool) (u : ClosedD2) (v : ClosedD2),
    σ u.1 = (swarmContractionCapParam s v).1 →
    (‖(v : Euc 2)‖ < 1 / 2 - r₀ ↔ u.1 ∈ Metric.ball (c_s s) (R_s s))

theorem cdx25B2_stereo_charts_of_profile
    {ε r₀ : ℝ} (_hε : 0 < ε) {γ : Euc 2 → Euc 3}
    (hγcd : ContDiffOn ℝ ∞ γ (Metric.ball (0 : Euc 2) (1+(5/2)*ε)))
    (S : Cdx25B2StereoProfileData ε r₀ γ) :
    Nonempty (Cdx25B2StereoChartData ε r₀ γ) := by
  let l : ℝ := 1 - 3*S.δ_col/4
  let t : ℝ := 1 - S.δ_col/4
  have hl0 : 0 < l := by dsimp [l]; linarith [S.hδcol_lt]
  have hlt : l < t := by dsimp [l,t]; linarith [S.hδcol_pos]
  have ht1 : t < 1 := by dsimp [t]; linarith [S.hδcol_pos]
  have hlcol : 1-S.δ_col ≤ l := by dsimp [l]; linarith [S.hδcol_pos]
  have htop : 1 < 1+S.δ_σ/2 := by linarith [S.hδσ_pos]
  have hlI : l ∈ Set.Icc (1-S.δ_col) (1+S.δ_σ/2) := ⟨hlcol,((hlt.trans ht1).trans htop).le⟩
  have htI : t ∈ Set.Icc (1-S.δ_col) (1+S.δ_σ/2) := ⟨hlcol.trans hlt.le,(ht1.trans htop).le⟩
  have h1I : (1 : ℝ) ∈ Set.Icc (1-S.δ_col) (1+S.δ_σ/2) := ⟨by linarith [S.hδcol_pos],htop.le⟩
  let a := S.γ_rad t
  let b := S.γ_rad l
  have ha : 1+ε < a := by rw [← S.hγrad_1]; exact S.hγrad_strictAnti htI h1I ht1
  have hab : a < b := S.hγrad_strictAnti hlI htI hlt
  have hb : b < 1+2*ε := by
    have h := (S.hγrad_ext_bounds l hlI.1 hlI.2).2
    dsimp [b]; linarith
  have hlat : l ∈ Set.Ioo (1-2*S.δ_col) (1+S.δ_σ) :=
    ⟨by linarith [hlcol,S.hδcol_pos],by linarith [hlt,ht1,S.hδσ_pos]⟩
  have hc := (S.hγrad_cd.contDiffAt (isOpen_Ioo.mem_nhds hlat)).continuousAt
  have hnear : ∀ᶠ s in 𝓝 l, (a+b)/2 < S.γ_rad s :=
    hc.eventually (Ioi_mem_nhds (show (a+b)/2 < S.γ_rad l from by change (a+b)/2 < b; linarith))
  obtain ⟨e,he,heSub⟩ := Metric.mem_nhds_iff.mp hnear
  let s := l+min (e/2) ((1-l)/2)
  have hls : l < s := by dsimp [s]; linarith [lt_min (half_pos he) (show 0<(1-l)/2 by linarith)]
  have hs1 : s < 1 := by dsimp [s]; linarith [min_le_right (e/2) ((1-l)/2),hlt,ht1]
  have hsB : s ∈ Metric.ball l e := by
    rw [Metric.mem_ball,Real.dist_eq]
    have hp : 0 < min (e/2) ((1-l)/2) := lt_min (half_pos he) (by linarith)
    change |l+min (e/2) ((1-l)/2)-l| < e
    rw [add_sub_cancel_left,abs_of_pos hp]
    linarith [min_le_left (e/2) ((1-l)/2)]
  have hsMid : (a+b)/2 < S.γ_rad s := heSub hsB
  have hsI : s ∈ Set.Icc (1-S.δ_col) (1+S.δ_σ/2) := ⟨hlcol.trans hls.le,(hs1.trans htop).le⟩
  let I := Metric.ball (0 : Euc 2) s
  let O : Set (Euc 2) := {u | l < ‖u‖ ∧ ‖u‖ < 1+S.δ_σ/2}
  have hI : IsOpen I := Metric.isOpen_ball
  have hO : IsOpen O := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hIO : Metric.closedBall (0 : Euc 2) 1 ⊆ I ∪ O := by
    intro u hu
    by_cases h : ‖u‖ < s
    · exact Or.inl (mem_ball_zero_iff.mpr h)
    · exact Or.inr ⟨hls.trans_le (le_of_not_gt h),(mem_closedBall_zero_iff.mp hu).trans_lt htop⟩
  have hdom : I ∪ O ⊆ Metric.ball (0 : Euc 2) (1+S.δ_σ) := by
    intro u hu
    apply mem_ball_zero_iff.mpr
    rcases hu with hi|ho
    · linarith [mem_ball_zero_iff.mp hi,hs1,S.hδσ_pos]
    · exact ho.2.trans (by linarith [S.hδσ_pos])
  let v : Euc 2 → Euc 2 := fun u => S.γ_rad ‖u‖ • (‖u‖⁻¹ • u)
  have hOnorm (u : Euc 2) (hu : u ∈ O) : ‖u‖ ∈ Set.Icc (1-S.δ_col) (1+S.δ_σ/2) :=
    ⟨hlcol.trans hu.1.le,hu.2.le⟩
  have hvr (u : Euc 2) (hu : u ∈ O) : ‖v u‖ = S.γ_rad ‖u‖ := by
    have hp := (S.hγrad_ext_bounds ‖u‖ (hOnorm u hu).1 (hOnorm u hu).2).1
    have hnu : 0 < ‖u‖ := hl0.trans hu.1
    dsimp [v]
    rw [norm_smul,Real.norm_of_nonneg hp.le,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hnu.le),inv_mul_cancel₀ hnu.ne',mul_one]
  have hV (u : Euc 2) (hu : u ∈ O) : ‖v u‖ ≤ b ∧ S.σ u = γ (v u) := by
    rw [hvr u hu]
    exact ⟨(S.hγrad_strictAnti hlI (hOnorm u hu) hu.1).le,
      S.hσ_collar u (hOnorm u hu).1 (hOnorm u hu).2⟩
  have hvcd : ContDiffOn ℝ ∞ v O := by
    intro u hu
    have hnu : 0 < ‖u‖ := hl0.trans hu.1
    have hnorm : ContDiffAt ℝ ∞ (fun p : Euc 2 => ‖p‖) u :=
      contDiffAt_norm ℝ (norm_ne_zero_iff.mp hnu.ne')
    have hγr : ContDiffAt ℝ ∞ S.γ_rad ‖u‖ :=
      S.hγrad_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [(hOnorm u hu).1,S.hδcol_pos],
        by linarith [hu.2,S.hδσ_pos]⟩)
    exact ((hγr.comp u hnorm).smul ((hnorm.inv hnu.ne').smul contDiffAt_id)).contDiffWithinAt
  have hvbij (u : Euc 2) (hu : u ∈ O) : Bijective (fderiv ℝ v u) := by
    have huv : ‖v u‖ < 1+(5/2)*ε := by linarith [(hV u hu).1,hb]
    have hev : S.σ =ᶠ[𝓝 u] (γ ∘ v) := by
      filter_upwards [hO.mem_nhds hu] with w hw using (hV w hw).2
    have hfd : fderiv ℝ S.σ u = (fderiv ℝ γ (v u)).comp (fderiv ℝ v u) := by
      rw [hev.fderiv_eq,fderiv_comp u
        ((hγcd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr huv))).differentiableAt (by simp))
        ((hvcd.contDiffAt (hO.mem_nhds hu)).differentiableAt (by simp))]
    have hinj : Injective (fderiv ℝ v u) := by
      intro p q he
      apply S.hσ_imm u (mem_ball_zero_iff.mp (hdom (Or.inr hu)))
      rw [hfd]; simp [he]
    exact ⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  refine ⟨{
    σ := S.σ, I := I, O := O, hI := hI, hO := hO, hIO := hIO
    hσ_cd := S.hσ_cd.mono hdom
    hσ_sphere := fun u hu => S.hσ_sphere u (mem_ball_zero_iff.mp (hdom hu))
    hσ_imm := fun u hu => S.hσ_imm u (mem_ball_zero_iff.mp (hdom hu))
    hσ_inj := S.hσ_inj.mono (Metric.closedBall_subset_closedBall htop.le)
    hσ_range := ?_
    a := a, b := b, ha := ha, hab := hab, hb := hb
    v := v, hv_cd := hvcd, hv_bij := hvbij, hV := hV
    hOverlap := ?_, hBdy := ?_, a_tail := t, ha_tail_pos := hl0.trans hlt,
    ha_tail_lt := ht1, hTail := ?_
    c_s := S.c_s, R_s := S.R_s, δ_s := S.δ_s, φ_s := S.φ_s
    hR := S.hR_pos, hδ := S.hδ_pos
    hHalf := fun s => (Metric.closedBall_subset_closedBall (by linarith [S.hδ_pos s])).trans (S.hBall_half s)
    hDisj := S.hBalls_disj, hφ_cd := fun s => (S.hφ_cd s).contDiffOn
    hφ_bij := S.hφ_bij, hφ_inj := S.hφ_inj
    hφ_image := S.hφ_image, hφ_image_open := S.hφ_image_open
    hParam := ?_, hMem := fun s u v he hv => (S.hCap_mem_iff s u v he).mp hv }⟩
  · intro u hu
    exact (S.hσ_range (S.σ u) (S.hσ_sphere u (mem_ball_zero_iff.mp (hdom (hIO hu))))).mp ⟨u,hu,rfl⟩
  · intro u hu
    rw [hvr u hu.2]
    exact hsMid.le.trans (S.hγrad_strictAnti (hOnorm u hu.2) hsI (mem_ball_zero_iff.mp hu.1)).le
  · intro u hu
    have huu : u ∈ O := by change l < ‖u‖ ∧ ‖u‖ < _; rw [hu]; exact ⟨hlt.trans ht1,htop⟩
    have hvu : v u = (1+ε) • u := by simp [v,hu,S.hγrad_1]
    exact ⟨huu,hvu,by rw [hvr u huu,hu,S.hγrad_1]; exact ha.le⟩
  · intro u hu hu'
    have huu : u ∈ O := ⟨hlt.trans_le hu,hu'.trans htop⟩
    refine ⟨huu,?_,?_⟩
    · rw [hvr u huu,← S.hγrad_1]
      exact S.hγrad_strictAnti (hOnorm u huu) h1I hu'
    · rw [hvr u huu]
      exact S.hγrad_strictAnti.antitoneOn htI (hOnorm u huu) hu
  · intro s u w hu hw
    have h := S.hCap_eq s u.1 (Metric.closedBall_subset_ball (by linarith [S.hδ_pos s]) hu)
    have he : (⟨S.φ_s s u.1,mem_closedBall_zero_iff.mpr
      (S.hφ_le1 s u.1 (Metric.closedBall_subset_ball (by linarith [S.hδ_pos s]) hu))⟩ : ClosedD2) = w :=
      Subtype.ext hw.symm
    rwa [he] at h

#print axioms cdx25B2_stereo_charts_of_profile
end Poincare4DModern.Core
