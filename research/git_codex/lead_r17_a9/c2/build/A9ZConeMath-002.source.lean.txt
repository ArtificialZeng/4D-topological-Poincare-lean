import A9ZLocalArcMath
import JunctionDisk

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Metric Topology Filter
open scoped ContDiff

namespace Poincare4D.A9Y
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center)
open ThreeStageSmoothAtlas (expI jSide jTau jOutT jShift jWeight jWC jLocal jOut jPolar jPolarC
  jDisk jTheta jPolarOK jPar jParC jSrc JBox JBox2 cReg diskSource patchCoord cdisk
  jPolarC_OK jPolarC_rho_lt jp jp_pos strong_mono line_pos jPair nsq nsq_eq_zero
  patchCoord_jLocal jDisk_jOut jLift parentCoord cda_jPolar contDiff_jDisk)

/-! ### Normal-radius scaling `scaleNorm` on port polar coordinates -/

/-- Scale ONLY the normal radius `p.1.im` of a port polar point `p = (⟨r, ρ⟩, ⟨α, θ'⟩)`. -/
def scaleNorm (s : ℝ) (p : ℂ × ℂ) : ℂ × ℂ := (⟨p.1.re, s * p.1.im⟩, p.2)

theorem scaleNorm_one (p : ℂ × ℂ) : scaleNorm 1 p = p := by
  rcases p with ⟨⟨a, b⟩, c⟩; unfold scaleNorm; simp

theorem jPolarOK_scaleNorm (b : Bool) {s : ℝ} {p : ℂ × ℂ}
    (hp : jPolarOK b p) (hs : 0 < s) : jPolarOK b (scaleNorm s p) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp
  exact ⟨h1, h2, mul_pos hs h3, h4, h5⟩

theorem jDisk_scaleNorm_cReg (b : Bool) {n : ℕ} (a : Label n) {s : ℝ} {p : ℂ × ℂ}
    (hp : jPolarOK b p) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hρ : p.1.im ≤ normalRadius) :
    jDisk b (center a) (scaleNorm s p) ∈ cReg a := by
  obtain ⟨h1, h2, h3, -, -⟩ := hp
  have hr : 0 < p.1.re := lt_trans (by norm_num [normalRadius]) h1
  unfold cReg jDisk scaleNorm
  simp only [mem_ofPred_eq, dist_eq_norm, add_sub_cancel_left]
  rw [norm_smul, ThreeStageSmoothAtlas.norm_expI, mul_one, Real.norm_of_nonneg hr.le,
    norm_smul, ThreeStageSmoothAtlas.norm_expI, mul_one, Real.norm_of_nonneg (mul_nonneg hs0 h3.le)]
  exact ⟨h1, h2, by nlinarith⟩

theorem jDisk_scaleNorm_diskSource (b : Bool) {n : ℕ} (a : Label n) {s : ℝ} {p : ℂ × ℂ}
    (hp : jPolarOK b p) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hρ : p.1.im < normalRadius) :
    jDisk b (center a) (scaleNorm s p) ∈ diskSource a := by
  obtain ⟨h1, h2, h3, -, -⟩ := hp
  have hr : 0 < p.1.re := lt_trans (by norm_num [normalRadius]) h1
  unfold diskSource jDisk scaleNorm
  simp only [mem_ofPred_eq, dist_eq_norm, add_sub_cancel_left]
  rw [norm_smul, ThreeStageSmoothAtlas.norm_expI, mul_one, Real.norm_of_nonneg hr.le,
    norm_smul, ThreeStageSmoothAtlas.norm_expI, mul_one, Real.norm_of_nonneg (mul_nonneg hs0 h3.le)]
  exact ⟨h2, by nlinarith⟩

theorem jDisk_scaleNorm_eq (b : Bool) (c : ℂ) (s : ℝ) (p : ℂ × ℂ) :
    jDisk b c (scaleNorm s p) = ((jDisk b c p).1, s • (jDisk b c p).2) := by
  unfold jDisk scaleNorm
  exact Prod.ext rfl (by simp [Complex.real_smul, mul_assoc])

theorem patchCoord_jDisk_scaleNorm_jLocal {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (j : Bool)
    (s d τ : ℝ) :
    patchCoord sign (k, j) (jDisk (sign k) (center ((k, j) : Label n))
      (scaleNorm s (jLocal (sign k) j (⟨τ, -d⟩, 0)))) =
    localArcScaled (sign k) (if j then s else 1) (if j then 1 else s) d τ := by
  set q0 : ℂ × ℂ := (⟨τ, -d⟩, 0)
  have h1 := patchCoord_jLocal sign k j q0
  rw [jDisk_scaleNorm_eq]
  have hpc : ∀ x : Ambient, patchCoord sign (k, j) (x.1, s • x.2) =
      if j then (s • (patchCoord sign (k, j) x).1, (patchCoord sign (k, j) x).2)
      else ((patchCoord sign (k, j) x).1, s • (patchCoord sign (k, j) x).2) := by
    intro x; unfold patchCoord ThreeStageSmoothAtlas.portMap
    cases j
    · simp
    · simp only [ite_true]
      refine Prod.ext ?_ rfl
      change KinkyPlumbing.planeTwist (sign k) (s • x.2) = s • KinkyPlumbing.planeTwist (sign k) x.2
      cases sign k <;> simp [KinkyPlumbing.planeTwist]
  rw [hpc, h1]
  have hc : ThreeStageSmoothAtlas.crossParent (sign k) q0 =
      ThreeStageSmoothAtlas.collarReal (sign k) ((τ, 0), d) := by
    unfold ThreeStageSmoothAtlas.crossParent; simp [q0]
  rw [hc, ← localArcScaled_one (sign k) d τ]
  unfold localArcScaled
  cases j <;> simp [Complex.real_smul, mul_assoc]

theorem jDisk_scaleNorm_jOut {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (j : Bool)
    (s d τ : ℝ) :
    jDisk (sign k) (center ((k, j) : Label n)) (scaleNorm s (jOut (sign k) j (⟨τ, -d⟩, 0))) =
      (FiniteKinkGeneratorTubes.blockCenter k + BoundaryPeriodicOutside.gamma (jOutT j (⟨τ, -d⟩, 0)) 0,
       (s * (normalRadius - d)) • expI (BoundaryPeriodicFamily.normalAngle (sign k) (jOutT j (⟨τ, -d⟩, 0)) 0 0)) := by
  set q0 : ℂ × ℂ := (⟨τ, -d⟩, 0)
  have h1 := jDisk_jOut sign k j q0
  rw [jDisk_scaleNorm_eq, h1]
  unfold parentCoord
  have ht := ThreeStageSmoothAtlas.jOutT_lift j q0
  have him : (q0 + jLift j).1.im = -d := by cases j <;> simp [q0, jLift]
  have hre2 : (q0 + jLift j).2.re = 0 := by cases j <;> simp [q0, jLift]
  have him2 : (q0 + jLift j).2.im = 0 := by cases j <;> simp [q0, jLift]
  simp only [Prod.fst_add, Prod.snd_add, Complex.add_re, Complex.add_im] at ht him hre2 him2
  refine Prod.ext (by dsimp; rw [ht, hre2]) ?_
  dsimp; rw [ht, him, hre2, him2]
  change s • ((normalRadius + -d) • expI _) = (s * (normalRadius - d)) • expI _
  rw [smul_smul, sub_eq_add_neg]

/-! ### 5-line injectivity and rank of `scaleNorm (s u) (jPolar b j (⟨τ, -D u⟩, 0))` -/

theorem scaleNorm_jPolar_inj (b j : Bool) {r D₀ δ η : ℝ}
    (hr : 0 < r) (hD₀ : 0 < D₀) (hDr : D₀ ≤ r / 32) (hDsmall : 2 * D₀ < normalRadius)
    (hbox : JBox2 b j δ η)
    {u u' τ τ' : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (hu' : u' ∈ Ioo (0 : ℝ) 1)
    (hq : ((⟨τ, -collarDepthProf r D₀ u⟩, 0) : ℂ × ℂ) ∈ jPar δ η j)
    (hq' : ((⟨τ', -collarDepthProf r D₀ u'⟩, 0) : ℂ × ℂ) ∈ jPar δ η j)
    (heq : scaleNorm (collarScaleProf r D₀ u) (jPolar b j (⟨τ, -collarDepthProf r D₀ u⟩, 0)) =
           scaleNorm (collarScaleProf r D₀ u') (jPolar b j (⟨τ', -collarDepthProf r D₀ u'⟩, 0))) :
    u = u' ∧ τ = τ' := by
  have step : ∀ {u₁ u₂ τ₁ τ₂ : ℝ}, u₁ ≤ u₂ →
      u₁ ∈ Ioo (0 : ℝ) 1 → u₂ ∈ Ioo (0 : ℝ) 1 →
      ((⟨τ₁, -collarDepthProf r D₀ u₁⟩, 0) : ℂ × ℂ) ∈ jPar δ η j →
      ((⟨τ₂, -collarDepthProf r D₀ u₂⟩, 0) : ℂ × ℂ) ∈ jPar δ η j →
      scaleNorm (collarScaleProf r D₀ u₁) (jPolar b j (⟨τ₁, -collarDepthProf r D₀ u₁⟩, 0)) =
      scaleNorm (collarScaleProf r D₀ u₂) (jPolar b j (⟨τ₂, -collarDepthProf r D₀ u₂⟩, 0)) →
      u₁ = u₂ ∧ τ₁ = τ₂ := by
    intro u₁ u₂ τ₁ τ₂ hle hu1 hu2 hq1 hq2 he
    set q₁ : ℂ × ℂ := (⟨τ₁, -collarDepthProf r D₀ u₁⟩, 0)
    set q₂ : ℂ × ℂ := (⟨τ₂, -collarDepthProf r D₀ u₂⟩, 0)
    set P₁ := jPolar b j q₁
    set P₂ := jPolar b j q₂
    have hre : P₁.1.re = P₂.1.re := by simpa [scaleNorm] using congrArg (fun x : ℂ × ℂ => x.1.re) he
    have him : collarScaleProf r D₀ u₁ * P₁.1.im = collarScaleProf r D₀ u₂ * P₂.1.im := by
      simpa [scaleNorm] using congrArg (fun x : ℂ × ℂ => x.1.im) he
    have hs1 : 0 < collarScaleProf r D₀ u₁ := collarScaleProf_pos hr hD₀ hDr hu1.1 hu1.2.le
    have hsle : collarScaleProf r D₀ u₁ ≤ collarScaleProf r D₀ u₂ :=
      collarScaleProf_monotoneOn hr hD₀ hDr ⟨hu1.1.le, hu1.2.le⟩ ⟨hu2.1.le, hu2.2.le⟩ hle
    have hDle : collarDepthProf r D₀ u₂ ≤ collarDepthProf r D₀ u₁ :=
      collarDepthProf_antitone hr hD₀ hDr hle
    have hP1pos : 0 < P₁.1.im := by
      have hok := jPolarC_OK b j hbox hq1.1
      rw [ThreeStageSmoothAtlas.jPolarC_of_neg b j hq1.2] at hok; exact hok.2.2.1
    have hP2pos : 0 < P₂.1.im := by
      have hok := jPolarC_OK b j hbox hq2.1
      rw [ThreeStageSmoothAtlas.jPolarC_of_neg b j hq2.2] at hok; exact hok.2.2.1
    have hPim : P₂.1.im ≤ P₁.1.im := by nlinarith
    have hsm := strong_mono b j hbox.1 hq1 hq2
    have hpair : jPair jp j (P₁ - P₂) (q₁ - q₂) ≤ 0 := by
      unfold jPair
      have e1 : (P₁ - P₂).1.re = 0 := by simp [hre]
      have e2 : (q₁ - q₂).2.re = 0 := by simp [q₁, q₂]
      have e3 : (q₁ - q₂).2.im = 0 := by simp [q₁, q₂]
      have e4 : (q₁ - q₂).1.im = collarDepthProf r D₀ u₂ - collarDepthProf r D₀ u₁ := by simp [q₁, q₂]; ring
      have e5 : (P₁ - P₂).1.im = P₁.1.im - P₂.1.im := rfl
      rw [e1, e2, e3, e4, e5]; nlinarith
    have hnsq0 : nsq (q₁ - q₂) = 0 := by
      have h0 : 0 ≤ nsq (q₁ - q₂) := by unfold nsq; positivity
      nlinarith [jp_pos]
    have hqq : q₁ = q₂ := sub_eq_zero.mp (nsq_eq_zero hnsq0)
    have hτ : τ₁ = τ₂ := congrArg (fun x : ℂ × ℂ => x.1.re) hqq
    have hD : collarDepthProf r D₀ u₁ = collarDepthProf r D₀ u₂ := by
      have := congrArg (fun x : ℂ × ℂ => x.1.im) hqq; dsimp [q₁, q₂] at this; linarith
    have hPeq : P₁ = P₂ := by dsimp [P₁, P₂]; rw [hqq]
    have hseq : collarScaleProf r D₀ u₁ = collarScaleProf r D₀ u₂ := by rw [hPeq] at him; nlinarith
    have hh : collarHeightProf r D₀ u₁ = collarHeightProf r D₀ u₂ := by
      unfold collarHeightProf; rw [hseq, hD]
    have hu : u₁ = u₂ := (collarHeightProf_strictMonoOn hr hD₀ hDr hDsmall).injOn
      ⟨hu1.1.le, hu1.2.le⟩ ⟨hu2.1.le, hu2.2.le⟩ hh
    exact ⟨hu, hτ⟩
  rcases le_total u u' with h | h
  · exact step h hu hu' hq hq' heq
  · exact (step h hu' hu hq' hq heq.symm).imp Eq.symm Eq.symm

theorem scaleNorm_jPolar_rank (b j : Bool) {r D₀ δ η : ℝ}
    (hr : 0 < r) (hD₀ : 0 < D₀) (hDr : D₀ ≤ r / 32)
    (hbox : JBox2 b j δ η) {u τ : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hq : ((⟨τ, -collarDepthProf r D₀ u⟩, 0) : ℂ × ℂ) ∈ jPar δ η j) :
    let F : ℝ × ℝ → ℂ × ℂ := fun x =>
      scaleNorm (collarScaleProf r D₀ x.1) (jPolar b j (⟨x.2, -collarDepthProf r D₀ x.1⟩, 0))
    ContDiffAt ℝ ∞ F (u, τ) ∧ Function.Injective (fderiv ℝ F (u, τ)) := by
  set q : ℂ × ℂ := (⟨τ, -collarDepthProf r D₀ u⟩, 0)
  set P := jPolar b j q
  obtain ⟨g1, g2, g3, g4, g5⟩ := hbox.1 q hq.1
  have hPcd : ContDiffAt ℝ ∞ (jPolar b j) q := cda_jPolar b j hq.2 g1 g2
  have hqmap : ContDiff ℝ ∞ (fun x : ℝ × ℝ => ((⟨x.2, -collarDepthProf r D₀ x.1⟩, 0) : ℂ × ℂ)) := by
    have hDneg : ContDiff ℝ ∞ (fun x : ℝ × ℝ => -collarDepthProf r D₀ x.1) :=
      (contDiff_collarDepthProf hr hD₀ hDr).neg.comp contDiff_fst
    have h1 : ContDiff ℝ ∞ (fun x : ℝ × ℝ => (x.2 : ℂ) + ((-collarDepthProf r D₀ x.1 : ℝ) : ℂ) * Complex.I) :=
      (Complex.ofRealCLM.contDiff.comp contDiff_snd).add
        ((Complex.ofRealCLM.contDiff.comp hDneg).mul contDiff_const)
    have heq : (fun x : ℝ × ℝ => ((⟨x.2, -collarDepthProf r D₀ x.1⟩, 0) : ℂ × ℂ)) =
        fun x => ((x.2 : ℂ) + ((-collarDepthProf r D₀ x.1 : ℝ) : ℂ) * Complex.I, 0) := by
      funext x; exact Prod.ext (Complex.ext (by simp) (by simp)) rfl
    rw [heq]; exact h1.prodMk contDiff_const
  have hsc : ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => scaleNorm p.1 p.2) := by
    have heq : (fun p : ℝ × (ℂ × ℂ) => scaleNorm p.1 p.2) =
        fun p => ((p.2.1.re : ℂ) + ((p.1 * p.2.1.im : ℝ) : ℂ) * Complex.I, p.2.2) := by
      funext p; exact Prod.ext (Complex.ext (by simp [scaleNorm]) (by simp [scaleNorm])) rfl
    rw [heq]
    exact ((Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp (contDiff_fst.comp contDiff_snd))).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul
        (Complex.imCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)))).mul contDiff_const)).prodMk
      (contDiff_snd.comp contDiff_snd)
  set F : ℝ × ℝ → ℂ × ℂ := fun x =>
    scaleNorm (collarScaleProf r D₀ x.1) (jPolar b j (⟨x.2, -collarDepthProf r D₀ x.1⟩, 0))
  have hFcd : ContDiffAt ℝ ∞ F (u, τ) := by
    have hPcomp : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => jPolar b j (⟨x.2, -collarDepthProf r D₀ x.1⟩, 0)) (u, τ) :=
      ContDiffAt.comp (g := jPolar b j) (u, τ) hPcd hqmap.contDiffAt
    have hScomp : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => collarScaleProf r D₀ x.1) (u, τ) :=
      ((contDiff_collarScaleProf hr hD₀ hDr).comp contDiff_fst).contDiffAt
    exact ContDiffAt.comp (g := fun p : ℝ × (ℂ × ℂ) => scaleNorm p.1 p.2) (u, τ)
      hsc.contDiffAt (hScomp.prodMk hPcomp)
  refine ⟨hFcd, ?_⟩
  rw [injective_iff_map_eq_zero]
  rintro ⟨du, dτ⟩ hker
  have hline_u : HasDerivAt (fun t : ℝ => u + t * du) du 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const du).const_add u
  have hline_τ : HasDerivAt (fun t : ℝ => τ + t * dτ) dτ 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const dτ).const_add τ
  have h0pt : (u + 0 * du, τ + 0 * dτ) = (u, τ) := by simp
  have hu0 : u + 0 * du = u := by simp
  have hdF : HasDerivAt (fun t : ℝ => F (u + t * du, τ + t * dτ)) (fderiv ℝ F (u, τ) (du, dτ)) 0 :=
    (hFcd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline_u.prodMk hline_τ) h0pt.symm
  rw [hker] at hdF
  set D' := -collarDepthIntegrand r D₀ u; set S' := deriv (collarScaleProf r D₀) u
  have hdD : HasDerivAt (fun t : ℝ => collarDepthProf r D₀ (u + t * du)) (D' * du) 0 := by
    have h1 : HasDerivAt (collarDepthProf r D₀) D' (u + 0 * du) := hu0.symm ▸ hasDerivAt_collarDepthProf hr hD₀ hDr u
    exact h1.comp 0 hline_u
  have hdS' : HasDerivAt (fun t : ℝ => collarScaleProf r D₀ (u + t * du)) (S' * du) 0 := by
    have h1 : HasDerivAt (collarScaleProf r D₀) S' (u + 0 * du) := by
      rw [hu0]; exact (hasDerivAt_collarScaleProf hr hD₀ hDr u).congr_deriv (hasDerivAt_collarScaleProf hr hD₀ hDr u).deriv.symm
    exact h1.comp 0 hline_u
  set Δ : ℂ × ℂ := (⟨dτ, -D' * du⟩, 0)
  have hdq : HasDerivAt (fun t : ℝ => ((⟨τ + t * dτ, -collarDepthProf r D₀ (u + t * du)⟩, 0) : ℂ × ℂ)) Δ 0 := by
    have him := hdD.neg.congr_deriv (by ring : -(D' * du) = -D' * du)
    have h1 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hline_τ).add ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 him).mul_const Complex.I)
    have h2 : (fun t : ℝ => ((⟨τ + t * dτ, -collarDepthProf r D₀ (u + t * du)⟩, 0) : ℂ × ℂ)) =
        fun t => (((τ + t * dτ : ℝ) : ℂ) + ((-collarDepthProf r D₀ (u + t * du) : ℝ) : ℂ) * Complex.I, 0) :=
      funext fun t => Prod.ext (Complex.ext (by simp) (by simp)) rfl
    rw [h2]; exact (h1.prodMk (hasDerivAt_const 0 (0 : ℂ))).congr_deriv (Prod.ext (Complex.ext (by simp [Δ]) (by simp [Δ])) rfl)
  set y : ℂ × ℂ := fderiv ℝ (jPolar b j) q Δ
  have hq0 : ((⟨τ + 0 * dτ, -collarDepthProf r D₀ (u + 0 * du)⟩, 0) : ℂ × ℂ) = q := by simp [q]
  have hdP : HasDerivAt (fun t : ℝ => jPolar b j (⟨τ + t * dτ, -collarDepthProf r D₀ (u + t * du)⟩, 0)) y 0 :=
    (hPcd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hdq hq0.symm
  have hyre : y.1.re = 0 := ((Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt.comp_hasDerivAt 0 hdP).unique
    ((Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt.comp_hasDerivAt 0 hdF)
  have hyim_eq : S' * du * P.1.im + collarScaleProf r D₀ u * y.1.im = 0 := by
    have h1 := (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt.comp_hasDerivAt 0 hdF
    have h2 := (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt.comp_hasDerivAt 0 hdP
    simpa [P, q, hq0, hu0] using (hdS'.mul h2).unique h1
  have hline_pos : jp / 8 * nsq Δ ≤ jPair jp j y Δ := by
    have hl := (hPcd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (ThreeStageSmoothAtlas.hasDerivAt_line q Δ) (by simp)
    have hp := line_pos b j hq.2 g3 g4 g5 Δ
    rwa [← hl.unique (ThreeStageSmoothAtlas.hasDerivAt_jPolar_line b j hq.2 g1 g2 Δ)] at hp
  have hPpos : 0 < P.1.im := by have hok := jPolarC_OK b j hbox hq.1; rw [ThreeStageSmoothAtlas.jPolarC_of_neg b j hq.2] at hok; exact hok.2.2.1
  have hspos : 0 < collarScaleProf r D₀ u := collarScaleProf_pos hr hD₀ hDr hu.1 hu.2.le
  have hSnn : 0 ≤ S' := deriv_collarScaleProf_nonneg hr hD₀ hDr hu.2.le
  have hDnp : D' ≤ 0 := by dsimp [D']; linarith [collarDepthIntegrand_nonneg hr D₀ u]
  have hpair_np : jPair jp j y Δ ≤ 0 := by
    unfold jPair; rw [hyre]
    have e1 : Δ.2.re = 0 := rfl; have e2 : Δ.2.im = 0 := rfl; have e3 : Δ.1.im = -D' * du := rfl
    rw [e1, e2, e3, show y.1.im = -(S' * du * P.1.im) / collarScaleProf r D₀ u by rw [eq_div_iff hspos.ne']; linarith]
    rw [show -(S' * du * P.1.im) / collarScaleProf r D₀ u * (-D' * du) = (S' * P.1.im / collarScaleProf r D₀ u) * D' * du ^ 2 by ring]
    simp only [mul_zero, zero_mul, zero_add, add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (mul_nonneg hSnn hPpos.le) hspos.le) hDnp) (sq_nonneg du)
  have hΔ0 : Δ = 0 := nsq_eq_zero (by have h0 : 0 ≤ nsq Δ := by unfold nsq; positivity
                                      nlinarith [jp_pos])
  have hdτ0 : dτ = 0 := congrArg (fun x : ℂ × ℂ => x.1.re) hΔ0
  have hDdu0 : D' * du = 0 := by have := congrArg (fun x : ℂ × ℂ => x.1.im) hΔ0; dsimp [Δ] at this; linarith
  have hy0 : y = 0 := by dsimp [y]; rw [hΔ0, map_zero]
  have hSdu0 : S' * du = 0 := by
    rw [hy0] at hyim_eq; simp at hyim_eq
    rcases hyim_eq with (h | h) | h
    · rw [h, zero_mul]
    · rw [h, mul_zero]
    · linarith
  have hdu0 : du = 0 := by
    obtain ⟨_, h23, _, _⟩ := profU_bounds hr hD₀ hDr
    rcases lt_or_ge u (profU3 r D₀) with h | h
    · exact (mul_eq_zero.mp hSdu0).resolve_left (deriv_collarScaleProf_pos hr hD₀ hDr h).ne'
    · exact (mul_eq_zero.mp hDdu0).resolve_left (by dsimp [D']; linarith [collarDepthIntegrand_pos hr hD₀ hDr (lt_of_lt_of_le h23 h)])
  exact Prod.ext hdu0 hdτ0

end Poincare4D.A9Y
