import SSRimCompat
import Mathlib.Analysis.InnerProductSpace.Calculus
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff Manifold
namespace Poincare4D.SSRimCompat
open SmoothStageLead SSRimCharts
open GlobalSelfPlumbing (Ambient)
open InteriorHalfSpace (E4)

theorem sector_mem_slitPlane {u : ℂ} (hu : u ∈ SSLeafPow.sector) (hne : u ≠ 0) :
    u ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff_arg.mpr
  refine ⟨?_, hne⟩
  intro he
  have hh := SSLeafPow.sector_arg hu
  rw [he, abs_of_pos Real.pi_pos] at hh
  linarith [Real.pi_pos]

theorem pow23_contDiffAt {u : ℂ} (hu : u ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ SSLeafPow.pow23 u := by
  have hh : ContDiffOn ℝ ∞ SSLeafPow.pow23 Complex.slitPlane :=
    SSLeafPow.contDiffOn_pow23.mono (fun _ hz => ⟨hz, Complex.slitPlane_ne_zero hz⟩)
  exact hh.contDiffAt (Complex.isOpen_slitPlane.mem_nhds hu)

theorem pow32_contDiffAt {u : ℂ} (hu : u ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ SSLeafPow.pow32 u := by
  have hh : ContDiffOn ℝ ∞ SSLeafPow.pow32 Complex.slitPlane :=
    SSLeafPow.contDiffOn_pow32.mono (fun _ hz => ⟨hz, Complex.slitPlane_ne_zero hz⟩)
  exact hh.contDiffAt (Complex.isOpen_slitPlane.mem_nhds hu)

theorem forwardNormal_ne_zero {δ : ℝ} {q : Ambient} (hq : ‖q.2‖ < δ) : forwardNormal δ q ≠ 0 := by
  unfold forwardNormal rotateNormal
  apply mul_ne_zero
  · apply neg_ne_zero.mpr
    intro he
    have hr := congrArg Complex.re he
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_self, add_zero, Complex.zero_re] at hr
    linarith
  · simp [Circle.coe_exp, Complex.exp_ne_zero]

def forwardValueExt (δ θ : ℝ) (q : Ambient) : E4 :=
  !₂[(SSLeafPow.pow23 (forwardNormal δ q)).re, q.1.re,
    (SSLeafPow.pow23 (forwardNormal δ q)).im, argNear θ q.2]

theorem forwardValueExt_contDiffAt {δ θ : ℝ} {q : Ambient}
    (hz : q.2 ≠ 0) (ha : q.2 * (Circle.exp (-θ) : ℂ) ∈ Complex.slitPlane)
    (hu : forwardNormal δ q ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ (forwardValueExt δ θ) q := by
  have hn : ContDiffAt ℝ ∞ (fun q : Ambient => ‖q.2‖) q := contDiffAt_snd.norm ℂ hz
  have hi : ContDiffAt ℝ ∞ (fun q : Ambient => q.1.im) q :=
    Complex.imCLM.contDiff.contDiffAt.comp q contDiffAt_fst
  have hr : ContDiffAt ℝ ∞ (fun q : Ambient => ((‖q.2‖ - δ : ℝ) : ℂ)) q :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp q (hn.sub contDiffAt_const)
  have hc : ContDiffAt ℝ ∞ (fun q : Ambient => (q.1.im : ℂ)) q :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp q hi
  have hu' : ContDiffAt ℝ ∞ (forwardNormal δ) q := (hr.add (hc.mul contDiffAt_const)).neg.mul contDiffAt_const
  have hp : ContDiffAt ℝ ∞ (fun q : Ambient => SSLeafPow.pow23 (forwardNormal δ q)) q :=
    (pow23_contDiffAt hu).comp q hu'
  apply (contDiffAt_piLp 2).mpr
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.contDiffAt.comp q hp
  · change ContDiffAt ℝ ∞ (fun q : Ambient => q.1.re) q
    exact Complex.reCLM.contDiff.contDiffAt.comp q contDiffAt_fst
  · exact Complex.imCLM.contDiff.contDiffAt.comp q hp
  · change ContDiffAt ℝ ∞ (fun q : Ambient => argNear θ q.2) q
    exact (contDiffAt_argNear θ ha).comp q contDiffAt_snd

def inverseNormalExt (y : E4) : ℂ :=
  -SSLeafPow.pow32 ((y 0 : ℂ) + (y 2 : ℂ) * Complex.I) * (Circle.exp (Real.pi / 4) : ℂ)

def inverseModelExt (δ : ℝ) (y : E4) : Ambient :=
  ((y 1 : ℂ) + ((inverseNormalExt y).im : ℂ) * Complex.I,
    ((δ + (inverseNormalExt y).re : ℝ) : ℂ) * (Circle.exp (y 3) : ℂ))

theorem inverseModelExt_contDiffAt {δ : ℝ} {y : E4}
    (hw : (y 0 : ℂ) + (y 2 : ℂ) * Complex.I ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (inverseModelExt δ) y := by
  have he (i : Fin 4) : ContDiffAt ℝ ∞ (fun y : E4 => (y i : ℂ)) y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y (by fun_prop)
  have hpow : ContDiffAt ℝ ∞ (fun y : E4 => SSLeafPow.pow32 ((y 0 : ℂ) + (y 2 : ℂ) * Complex.I)) y :=
    (pow32_contDiffAt hw).comp y
      (f := fun y : E4 => (y 0 : ℂ) + (y 2 : ℂ) * Complex.I)
      ((he 0).add ((he 2).mul contDiffAt_const))
  have hn : ContDiffAt ℝ ∞ inverseNormalExt y := hpow.neg.mul contDiffAt_const
  have hr : ContDiffAt ℝ ∞ (fun y : E4 => (inverseNormalExt y).re) y :=
    Complex.reCLM.contDiff.contDiffAt.comp y hn
  have hi : ContDiffAt ℝ ∞ (fun y : E4 => (inverseNormalExt y).im) y :=
    Complex.imCLM.contDiff.contDiffAt.comp y hn
  have hc : ContDiffAt ℝ ∞ (fun y : E4 => (Circle.exp (y 3) : ℂ)) y :=
    (Complex.contDiff_exp : ContDiff ℝ ∞ Complex.exp).contDiffAt.comp y ((he 3).mul contDiffAt_const)
  exact ((he 1).add ((Complex.ofRealCLM.contDiff.contDiffAt.comp y hi).mul contDiffAt_const)).prodMk
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp y (contDiffAt_const.add hr)).mul hc)


open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage)
open GlobalPlumbingInteriorAtlas (ambientEquiv)
open ThreeStageSmoothAtlas (expMap logMap contDiff_expMap contDiffOn_logMap modelChart_val)
open SSLeafCrossing
variable {T : LevelTree} {m : ℕ} {B : StageBase T m} {s : SeamIndex T m}

def phaseShift (n : ℤ) (q : Ambient) : Ambient := (q.1 + (n : ℂ), q.2)

theorem contDiff_phaseShift (n : ℤ) : ContDiff ℝ ∞ (phaseShift n) := by
  unfold phaseShift
  fun_prop

theorem crossing_apply_val (C : SeamCollar B s) (τ : ℝ) {q : Ambient}
    (hq : q ∈ crossingSrc C τ) :
    ((crossingPatch C τ).half (C.Γ q)).val = expMap (ambientEquiv q) := by
  change ((crossingPatch C τ).half ((crossingPatch C τ).map ⟨q, hq⟩)).val = _
  rw [AmbientPatch.half_apply, modelChart_val]

def rimFromCross (n : ℤ) (δ θ : ℝ) (y : E4) : E4 :=
  forwardValueExt δ θ (phaseShift n (ambientEquiv.symm (logMap y)))

def crossFromRim (n : ℤ) (δ : ℝ) (y : E4) : E4 :=
  expMap (ambientEquiv (phaseShift (-n) (inverseModelExt δ y)))

theorem pow23_sector_slit {u : ℂ} (hu : u ∈ SSLeafPow.sector) (hne : u ≠ 0) :
    SSLeafPow.pow23 u ∈ Complex.slitPlane := by
  apply sector_mem_slitPlane
  · right
    have hh := Complex.abs_arg_le_pi_div_two_iff.mpr (SSLeafPow.pow23_mem hu)
    linarith [Real.pi_pos]
  · intro he
    have hh := SSLeafPow.pow32_pow23 hu
    rw [he] at hh
    have hz : SSLeafPow.pow32 0 = 0 := by norm_num [SSLeafPow.pow32]
    exact hne (hh.symm.trans hz)

/-- The rim--crossing overlap avoids both analytic singularities. -/
theorem crossing_rim_branches (C : SeamCollar B s) {τ υ θ : ℝ}
    {a b : Ambient} (ha : a ∈ crossingSrc C τ) (hb : b ∈ rimSrc C υ θ)
    (hab : C.Γ a = C.Γ b) :
    forwardNormal s.delta b ∈ Complex.slitPlane ∧
    ((rimChart C υ θ (C.Γ b)).val 0 : ℂ) +
      ((rimChart C υ θ (C.Γ b)).val 2 : ℂ) * Complex.I ∈ Complex.slitPlane := by
  obtain ⟨hz, _, _⟩ := C.inj a (crossingSrc_model C τ ha).1 b hb.1.1 hab
  have hne : forwardNormal s.delta b ≠ 0 := forwardNormal_ne_zero (by rw [hz]; exact ha.2.1)
  have hsec := forwardNormal_mem_sector C hb.1.1
  refine ⟨sector_mem_slitPlane hsec hne, ?_⟩
  rw [rimChart_apply_val C υ θ hb]
  change ((SSLeafPow.pow23 (forwardNormal s.delta b)).re : ℂ) +
    ((SSLeafPow.pow23 (forwardNormal s.delta b)).im : ℂ) * Complex.I ∈ Complex.slitPlane
  rw [Complex.re_add_im]
  exact pow23_sector_slit hsec hne

theorem crossing_rim_compat (C : SeamCollar B s) (τ υ θ : ℝ) :
    Compat (crossingPatch C τ).half (rimChart C υ θ) := by
  classical
  by_cases ho : ∃ (p : crossingSrc C τ) (q : rimSrc C υ θ), C.Γ p = C.Γ q
  · obtain ⟨p, q, hpq⟩ := ho
    obtain ⟨_, _, n, hn⟩ := C.inj p (crossingSrc_model C τ p.property).1 q q.property.1.1 hpq
    have hshift : ∀ {a b : Ambient}, a ∈ crossingSrc C τ → b ∈ rimSrc C υ θ →
        C.Γ a = C.Γ b → b = phaseShift n a := by
      intro a b ha hb hab
      obtain ⟨hz, hi, k, hk⟩ := C.inj a (crossingSrc_model C τ ha).1 b hb.1.1 hab
      have he : n = k := phase_integer_unique p.property.2.2 q.property.1.2 ha.2.2 hb.1.2 hn hk
      subst k
      apply Prod.ext
      · apply Complex.ext
        · simpa [phaseShift] using hk
        · simpa [phaseShift] using hi
      · exact hz
    apply compat_of_extensions_at (crossingPatch C τ).half (rimChart C υ θ)
      (rimFromCross n s.delta θ) (crossFromRim n s.delta)
    · intro x hx hy
      rw [crossing_source] at hx
      rw [rimChart_source] at hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, hba⟩ := hy
      have hbase : phaseShift n (ambientEquiv.symm (logMap ((crossingPatch C τ).half (C.Γ a)).val)) = b := by
        rw [crossing_apply_val C τ ha, AmbientPatch.logMap_expMap, ambientEquiv.symm_apply_apply]
        exact (hshift ha hb hba.symm).symm
      have hl : ContDiffAt ℝ ∞ logMap ((crossingPatch C τ).half (C.Γ a)).val :=
        contDiffOn_logMap.contDiffAt ((isOpen_lt continuous_const (by fun_prop)).mem_nhds
          ((crossingPatch C τ).half_pos _))
      have ht := (contDiff_phaseShift n).contDiffAt.comp _ (ambientEquiv.symm.contDiff.contDiffAt.comp _ hl)
      have hf : ContDiffAt ℝ ∞ (forwardValueExt s.delta θ)
          (phaseShift n (ambientEquiv.symm (logMap ((crossingPatch C τ).half (C.Γ a)).val))) := by
        rw [hbase]
        exact forwardValueExt_contDiffAt (rimSrc_normal_ne_zero C hb) hb.2.2
          (crossing_rim_branches C ha hb hba.symm).1
      exact hf.comp ((crossingPatch C τ).half (C.Γ a)).val
        (f := fun y : E4 => phaseShift n (ambientEquiv.symm (logMap y))) ht
    · intro x hx hy
      rw [rimChart_source] at hx
      rw [crossing_source] at hy
      obtain ⟨b, hb, rfl⟩ := hx
      obtain ⟨a, ha, hab⟩ := hy
      have hi := inverseModelExt_contDiffAt (δ := s.delta) (crossing_rim_branches C ha hb hab).2
      exact contDiff_expMap.contDiffAt.comp _
        (ambientEquiv.contDiff.contDiffAt.comp _ ((contDiff_phaseShift (-n)).contDiffAt.comp _ hi))
    · intro x hx hy
      rw [crossing_source] at hx
      rw [rimChart_source] at hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, hba⟩ := hy
      change (rimChart C υ θ (C.Γ a)).val = forwardValueExt s.delta θ
        (phaseShift n (ambientEquiv.symm (logMap ((crossingPatch C τ).half (C.Γ a)).val)))
      rw [crossing_apply_val C τ ha, AmbientPatch.logMap_expMap, ambientEquiv.symm_apply_apply,
        ← hshift ha hb hba.symm, ← hba, rimChart_apply_val C υ θ hb]
      rfl
    · intro x hx hy
      rw [rimChart_source] at hx
      rw [crossing_source] at hy
      obtain ⟨b, hb, rfl⟩ := hx
      obtain ⟨a, ha, hab⟩ := hy
      have hi : inverseModelExt s.delta (rimChart C υ θ (C.Γ b)).val = b := by
        rw [show rimChart C υ θ (C.Γ b) = rimValue C υ θ ⟨b, hb⟩ from rimChart_apply C υ θ ⟨b, hb⟩]
        exact inverseModel_rimValue C υ θ ⟨b, hb⟩
      change ((crossingPatch C τ).half (C.Γ b)).val = expMap (ambientEquiv
        (phaseShift (-n) (inverseModelExt s.delta (rimChart C υ θ (C.Γ b)).val)))
      rw [hi, ← hab, crossing_apply_val C τ ha, hshift ha hb hab]
      congr 2
      simp [phaseShift]
  · apply compat_of_disjoint
    rw [disjoint_left]
    intro x hx hy
    rw [crossing_source] at hx
    rw [rimChart_source] at hy
    obtain ⟨p, hp, hpx⟩ := hx
    obtain ⟨q, hq, hqx⟩ := hy
    exact ho ⟨⟨p, hp⟩, ⟨q, hq⟩, hpx.trans hqx.symm⟩

end Poincare4D.SSRimCompat
