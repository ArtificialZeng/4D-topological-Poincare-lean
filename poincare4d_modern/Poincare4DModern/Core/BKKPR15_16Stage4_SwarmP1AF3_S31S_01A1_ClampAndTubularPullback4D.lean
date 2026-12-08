import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_00C1_ShiftedGraphPullback4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_00E1A_StereoCharts4D

/-!
# Frontier #3 `Sub2.5` `ChildB` Dual Sphere (`S31S`) — Module 01A1: Smooth Radial Clamp & Tubular Pullback
(`BKKPR15_16Stage4_SwarmP1AF3_S31S_01A1_ClampAndTubularPullback4D`)

Provides the three smooth differential-topology primitives for normal-frame matching along the
contractible puncture disc `γ_punc`:
1. `s31sClampRad2D`: global `C^∞` radial clamp `Euc 2 → Euc 2` equal to `id` on `‖u‖ ≤ R₁` with
   global norm strictly `< ρ₀`.
2. `s31s_sphere_framed_bijective_of_imm`: regularity of `z ↦ S_fin.extMap (τ (euc4FstCLM z), euc4SndCLM z)`
   for ANY smooth immersion `τ : U_τ → S²`.
3. `S31STubularPullback` & `s31s_exists_tubular_pullback`: smooth tubular transition
   `H = Ψ₁⁻¹ ∘ Ψ₂` on `ball 0 (1 + (15/8)*ε_punc) × ball 0 ρ_H` with `H (v, 0) = (v, 0)` and
   smooth invertible normal Jacobian `A(v) = ∂_w H₂(v, 0) ∈ GL(2, ℝ)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace Classical

/-! ## Section 1: Global `C^∞` Smooth Radial Clamp on `Euc 2` -/

section SmoothRadialClamp

/-- Global `C^∞` radial clamp on `Euc 2`: equals `u` for `‖u‖ ≤ R₁` and satisfies `‖·‖ < ρ₀` everywhere
when `0 < R₁ < ρ₀`. -/
def s31sClampRad2D (R₁ ρ₀ : ℝ) (u : Euc 2) : Euc 2 :=
  let β := Real.smoothTransition ((‖u‖ ^ 2 - R₁ ^ 2) / (ρ₀ ^ 2 - R₁ ^ 2))
  ((1 - β) + β * (ρ₀ / Real.sqrt (‖u‖ ^ 2 + R₁ ^ 2))) • u

lemma s31sClampRad2D_contDiff {R₁ ρ₀ : ℝ} (hR₁ : 0 < R₁) :
    ContDiff ℝ ∞ (s31sClampRad2D R₁ ρ₀) := by
  have hβ : ContDiff ℝ ∞ (fun u : Euc 2 => Real.smoothTransition ((‖u‖ ^ 2 - R₁ ^ 2) / (ρ₀ ^ 2 - R₁ ^ 2))) :=
    Real.smoothTransition.contDiff.comp ((s31s_contDiff_norm_sq_euc2.sub contDiff_const).div_const _)
  have hrt : ContDiff ℝ ∞ (fun u : Euc 2 => Real.sqrt (‖u‖ ^ 2 + R₁ ^ 2)) :=
    (s31s_contDiff_norm_sq_euc2.add contDiff_const).sqrt fun u => by positivity
  have hsc : ContDiff ℝ ∞ (fun u : Euc 2 =>
      (1 - Real.smoothTransition ((‖u‖ ^ 2 - R₁ ^ 2) / (ρ₀ ^ 2 - R₁ ^ 2))) +
      Real.smoothTransition ((‖u‖ ^ 2 - R₁ ^ 2) / (ρ₀ ^ 2 - R₁ ^ 2)) *
        (ρ₀ / Real.sqrt (‖u‖ ^ 2 + R₁ ^ 2))) :=
    (contDiff_const.sub hβ).add (hβ.mul (contDiff_const.div hrt fun u => (Real.sqrt_pos.mpr (by positivity)).ne'))
  exact hsc.smul contDiff_id

lemma s31sClampRad2D_eq_self {R₁ ρ₀ : ℝ} (hR₁ : 0 < R₁) (hRlt : R₁ < ρ₀)
    {u : Euc 2} (hu : ‖u‖ ≤ R₁) :
    s31sClampRad2D R₁ ρ₀ u = u := by
  unfold s31sClampRad2D
  have hden : 0 < ρ₀ ^ 2 - R₁ ^ 2 := by nlinarith
  have hnum : ‖u‖ ^ 2 - R₁ ^ 2 ≤ 0 := by nlinarith [norm_nonneg u]
  have hβ0 : Real.smoothTransition ((‖u‖ ^ 2 - R₁ ^ 2) / (ρ₀ ^ 2 - R₁ ^ 2)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden.le)
  simp [hβ0]

lemma s31sClampRad2D_norm_lt {R₁ ρ₀ : ℝ} (hR₁ : 0 < R₁) (hRlt : R₁ < ρ₀) (u : Euc 2) :
    ‖s31sClampRad2D R₁ ρ₀ u‖ < ρ₀ := by
  unfold s31sClampRad2D
  set β := Real.smoothTransition ((‖u‖ ^ 2 - R₁ ^ 2) / (ρ₀ ^ 2 - R₁ ^ 2))
  have hβ0 : 0 ≤ β := Real.smoothTransition.nonneg _
  have hβ1 : β ≤ 1 := Real.smoothTransition.le_one _
  have hden : 0 < ρ₀ ^ 2 - R₁ ^ 2 := by nlinarith
  have hrt_pos : 0 < Real.sqrt (‖u‖ ^ 2 + R₁ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hrt_gt : ‖u‖ < Real.sqrt (‖u‖ ^ 2 + R₁ ^ 2) := by
    have hsq : ‖u‖ ^ 2 < Real.sqrt (‖u‖ ^ 2 + R₁ ^ 2) ^ 2 := by rw [Real.sq_sqrt (by positivity)]; nlinarith
    nlinarith [norm_nonneg u, hrt_pos]
  have hfrac_lt : ‖u‖ / Real.sqrt (‖u‖ ^ 2 + R₁ ^ 2) < 1 := (div_lt_one hrt_pos).mpr hrt_gt
  have hsc_nn : 0 ≤ (1 - β) + β * (ρ₀ / Real.sqrt (‖u‖ ^ 2 + R₁ ^ 2)) := by
    have : 0 ≤ ρ₀ / Real.sqrt (‖u‖ ^ 2 + R₁ ^ 2) := div_nonneg (by linarith) hrt_pos.le
    nlinarith
  rw [norm_smul, Real.norm_of_nonneg hsc_nn]
  have hmul : ((1 - β) + β * (ρ₀ / Real.sqrt (‖u‖ ^ 2 + R₁ ^ 2))) * ‖u‖ =
      (1 - β) * ‖u‖ + β * ρ₀ * (‖u‖ / Real.sqrt (‖u‖ ^ 2 + R₁ ^ 2)) := by ring
  rw [hmul]
  by_cases hu : ‖u‖ < ρ₀
  · by_cases hβz : β = 0
    · rw [hβz]; linarith
    · have hβp : 0 < β := lt_of_le_of_ne hβ0 (Ne.symm hβz)
      have h1 : (1 - β) * ‖u‖ ≤ (1 - β) * ρ₀ := mul_le_mul_of_nonneg_left hu.le (by linarith)
      have h2 : β * ρ₀ * (‖u‖ / Real.sqrt (‖u‖ ^ 2 + R₁ ^ 2)) < β * ρ₀ * 1 :=
        mul_lt_mul_of_pos_left hfrac_lt (mul_pos hβp (by linarith))
      linarith
  · push Not at hu
    have hβ_one : β = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [one_le_div hden]; nlinarith [norm_nonneg u])
    rw [hβ_one]; nlinarith

end SmoothRadialClamp

/-! ## Section 2: Framed-Sphere Immersion Regularity for Arbitrary `τ : U_τ → S²` -/

section SphereFramedRegularity

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}

private lemma s31s_euc4FstCLM_prod (u v : Euc 2) : euc4FstCLM (euc2ProdToEuc4 (u, v)) = u := by
  ext i; fin_cases i <;> rfl

private lemma s31s_euc4SndCLM_prod (u v : Euc 2) : euc4SndCLM (euc2ProdToEuc4 (u, v)) = v := by
  ext i; fin_cases i <;> rfl

private lemma s31s_euc2ProdToEuc4_inj : Function.Injective euc2ProdToEuc4 :=
  Function.LeftInverse.injective euc4ToEuc2Prod_euc2ProdToEuc4

private lemma sphereS2HemispherePlus_eq_invStereoSouth (w : Euc 2) :
    sphereS2HemispherePlus w = s31sInvStereoSouth w := by
  have hden : stereoDenom w = ‖w‖ ^ 2 + 1 := by
    unfold stereoDenom; rw [s31s_euc2_norm_sq]; ring
  have hnum : 1 - w 0 ^ 2 - w 1 ^ 2 = 1 - ‖w‖ ^ 2 := by rw [s31s_euc2_norm_sq]; ring
  ext i; fin_cases i <;> simp [sphereS2HemispherePlus, s31sInvStereoSouth, hden, hnum]

private lemma sphereS2HemisphereMinusOriented_inv {p : Euc 3} (hp : ‖p‖ = 1) (hp2 : p 2 < 1) :
    sphereS2HemisphereMinusOriented (WithLp.toLp 2 ![p 0 / (1 - p 2), -(p 1 / (1 - p 2))]) = p := by
  have hd : 0 < 1 - p 2 := by linarith
  have hpsq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by rw [← s31s_euc3_norm_sq, hp]; norm_num
  let u : Euc 2 := WithLp.toLp 2 ![p 0 / (1 - p 2), p 1 / (1 - p 2)]
  have hden : stereoDenom u = 2 / (1 - p 2) := by
    unfold stereoDenom u; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hd.ne']; nlinarith
  have harg : (WithLp.toLp 2 ![(WithLp.toLp 2 ![p 0 / (1 - p 2), -(p 1 / (1 - p 2))] : Euc 2) 0,
      -(WithLp.toLp 2 ![p 0 / (1 - p 2), -(p 1 / (1 - p 2))] : Euc 2) 1] : Euc 2) = u := by
    ext i; fin_cases i <;> simp [u]
  unfold sphereS2HemisphereMinusOriented; rw [harg]
  ext i; fin_cases i
  · change 2 * (p 0 / (1 - p 2)) / stereoDenom u = p 0; rw [hden]; field_simp [hd.ne']
  · change 2 * (p 1 / (1 - p 2)) / stereoDenom u = p 1; rw [hden]; field_simp [hd.ne']
  · change ((p 0 / (1 - p 2)) ^ 2 + (p 1 / (1 - p 2)) ^ 2 - 1) / stereoDenom u = p 2
    rw [hden]; field_simp [hd.ne']; nlinarith

/-- For ANY smooth immersion `τ : U_τ → S²` on open `U_τ ⊆ Euc 2` and ANY regular `S_fin : CInfFramedSphere M K`,
the 4D framed pullback `z ↦ S_fin.extMap (τ (euc4FstCLM z), euc4SndCLM z)` has bijective `fderiv`
at every `(u, w) ∈ U_τ × ClosedD2`. -/
theorem s31s_sphere_framed_bijective_of_imm
    (S_fin : CInfFramedSphere M K)
    (hReg : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (S_fin.framing (y, v)) ∘ sphereLocalFramedMap4D S_fin y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    {τ : Euc 2 → Euc 3} {U_τ : Set (Euc 2)} (hU_open : IsOpen U_τ)
    (hτ_cd : ContDiffOn ℝ ∞ τ U_τ)
    (hτ_sphere : ∀ u ∈ U_τ, ‖τ u‖ = 1)
    (hτ_imm : ∀ u ∈ U_τ, Function.Injective (fderiv ℝ τ u))
    {u : Euc 2} (hu : u ∈ U_τ) (w : ClosedD2) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 (S_fin.extMap (τ u, w.1)) ∘
        fun z : Euc4 => S_fin.extMap (τ (euc4FstCLM z), euc4SndCLM z)) (euc2ProdToEuc4 (u, w.1))) := by
  let y : SphereS2 := ⟨τ u, mem_sphere_zero_iff_norm.mpr (hτ_sphere u hu)⟩
  have hτ_at : ContDiffAt ℝ ∞ τ u := hτ_cd.contDiffAt (hU_open.mem_nhds hu)
  have hπ_exists : ∃ π : Euc 2 → Euc 2,
      ContDiffAt ℝ ∞ π u ∧ π u = sphereLocalCoord4D y ∧
      (∀ᶠ x in 𝓝 u, sphereLocalParam4D y (π x) = τ x) ∧
      Function.Bijective (fderiv ℝ π u) := by
    by_cases hy2 : 0 ≤ y.1 2
    · let π (x : Euc 2) : Euc 2 := s31sStereoSouth (τ x)
      have hopen : IsOpen {p : Euc 3 | -1 < p 2} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
      have hmem : τ u ∈ {p : Euc 3 | -1 < p 2} := by change -1 < y.1 2; linarith
      have hπ_at : ContDiffAt ℝ ∞ π u :=
        (contDiffOn_s31sStereoSouth.contDiffAt (hopen.mem_nhds hmem)).comp u hτ_at
      have hπ_u : π u = sphereLocalCoord4D y := by
        ext i; fin_cases i <;> simp [π, s31sStereoSouth, sphereLocalCoord4D, hy2, y]
      have hev : (fun x => sphereLocalParam4D y (π x)) =ᶠ[𝓝 u] τ := by
        filter_upwards [Filter.inter_mem (hU_open.mem_nhds hu) (hτ_at.continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem))] with x hx
        unfold sphereLocalParam4D; simp only [hy2, ↓reduceIte, sphereS2HemispherePlus_eq_invStereoSouth]
        exact s31sInvStereoSouth_stereo (hτ_sphere x hx.1) hx.2
      have hpar_d : DifferentiableAt ℝ (sphereLocalParam4D y) (π u) := by
        have : sphereLocalParam4D y = s31sInvStereoSouth := funext fun z => by
          unfold sphereLocalParam4D; simp only [hy2, ↓reduceIte, sphereS2HemispherePlus_eq_invStereoSouth]
        rw [this]; exact contDiff_s31sInvStereoSouth.differentiable (by simp) _
      have hfd : fderiv ℝ τ u = (fderiv ℝ (sphereLocalParam4D y) (π u)).comp (fderiv ℝ π u) := by
        rw [← hev.fderiv_eq]
        exact (hpar_d.hasFDerivAt.comp u (hπ_at.differentiableAt (by simp)).hasFDerivAt).fderiv
      have hinj : Function.Injective (fderiv ℝ π u) := fun v₁ v₂ hv =>
        hτ_imm u hu (by rw [hfd]; simp [hv])
      exact ⟨π, hπ_at, hπ_u, hev, hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    · push Not at hy2
      let π (x : Euc 2) : Euc 2 := WithLp.toLp 2 ![τ x 0 / (1 - τ x 2), -(τ x 1 / (1 - τ x 2))]
      have hopen : IsOpen {p : Euc 3 | p 2 < 1} :=
        isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous continuous_const
      have hmem : τ u ∈ {p : Euc 3 | p 2 < 1} := by change y.1 2 < 1; linarith
      have hπ_at : ContDiffAt ℝ ∞ π u := by
        have h0 : ContDiffAt ℝ ∞ (fun x => τ x 0 / (1 - τ x 2)) u :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt.comp u hτ_at).div
            (contDiffAt_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp u hτ_at))
            (by change 1 - y.1 2 ≠ 0; linarith)
        have h1 : ContDiffAt ℝ ∞ (fun x => -(τ x 1 / (1 - τ x 2))) u :=
          (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.comp u hτ_at).div
            (contDiffAt_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp u hτ_at))
            (by change 1 - y.1 2 ≠ 0; linarith)).neg
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp _ (contDiffAt_pi.mpr fun i => ?_)
        fin_cases i
        · exact h0
        · exact h1
      have hπ_u : π u = sphereLocalCoord4D y := by
        ext i; fin_cases i <;> simp [π, sphereLocalCoord4D, not_le.mpr hy2, y]
      have hev : (fun x => sphereLocalParam4D y (π x)) =ᶠ[𝓝 u] τ := by
        filter_upwards [Filter.inter_mem (hU_open.mem_nhds hu) (hτ_at.continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem))] with x hx
        unfold sphereLocalParam4D; simp only [not_le.mpr hy2, ↓reduceIte]
        exact sphereS2HemisphereMinusOriented_inv (hτ_sphere x hx.1) hx.2
      have hpar_cd : ContDiff ℝ ∞ (sphereLocalParam4D y) := by
        have : sphereLocalParam4D y = sphereS2HemisphereMinusOriented := funext fun z => by
          unfold sphereLocalParam4D; simp only [not_le.mpr hy2, ↓reduceIte]
        rw [this]; unfold sphereS2HemisphereMinusOriented
        exact contDiff_sphereS2HemisphereMinus.comp (s31s_contDiff_euc2
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg)
      have hfd : fderiv ℝ τ u = (fderiv ℝ (sphereLocalParam4D y) (π u)).comp (fderiv ℝ π u) := by
        rw [← hev.fderiv_eq]
        exact ((hpar_cd.differentiable (by simp) _).hasFDerivAt.comp u (hπ_at.differentiableAt (by simp)).hasFDerivAt).fderiv
      have hinj : Function.Injective (fderiv ℝ π u) := fun v₁ v₂ hv =>
        hτ_imm u hu (by rw [hfd]; simp [hv])
      exact ⟨π, hπ_at, hπ_u, hev, hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  obtain ⟨π, hπ_at, hπ_u, hev_τ, hπ_bij⟩ := hπ_exists
  let Φ (z : Euc4) : Euc4 := euc2ProdToEuc4 (π (euc4FstCLM z), euc4SndCLM z)
  let z₀ : Euc4 := euc2ProdToEuc4 (u, w.1)
  have hΦ_z0 : Φ z₀ = euc2ProdToEuc4 (sphereLocalCoord4D y, w.1) := by
    dsimp only [Φ, z₀]; rw [s31s_euc4FstCLM_prod, s31s_euc4SndCLM_prod, hπ_u]
  have hΦ_fd : HasFDerivAt Φ
      (euc2ProdToEuc4CLM.comp (((fderiv ℝ π u).comp euc4FstCLM).prod euc4SndCLM)) z₀ := by
    have hf1 : HasFDerivAt (fun z : Euc4 => π (euc4FstCLM z)) ((fderiv ℝ π u).comp euc4FstCLM) z₀ := by
      have h1 : euc4FstCLM z₀ = u := s31s_euc4FstCLM_prod u w.1
      have hπ_fd : HasFDerivAt π (fderiv ℝ π u) (euc4FstCLM z₀) := by rw [h1]; exact (hπ_at.differentiableAt (by simp)).hasFDerivAt
      exact hπ_fd.comp z₀ euc4FstCLM.hasFDerivAt
    exact euc2ProdToEuc4CLM.hasFDerivAt.comp z₀ (hf1.prodMk euc4SndCLM.hasFDerivAt)
  have hΦ_bij : Function.Bijective (fderiv ℝ Φ z₀) := by
    rw [hΦ_fd.fderiv]
    have hinj : Function.Injective (euc2ProdToEuc4CLM.comp (((fderiv ℝ π u).comp euc4FstCLM).prod euc4SndCLM)) := by
      intro a b hab
      have hprod := s31s_euc2ProdToEuc4_inj hab
      have h1 : euc4FstCLM a = euc4FstCLM b := hπ_bij.1 (by simpa using congrArg Prod.fst hprod)
      have h2 : euc4SndCLM a = euc4SndCLM b := by simpa using congrArg Prod.snd hprod
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod a, ← euc2ProdToEuc4_euc4ToEuc2Prod b]
      exact congrArg euc2ProdToEuc4 (Prod.ext h1 h2)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hFrame_eq : S_fin.framing (y, w) = S_fin.extMap (τ u, w.1) := (S_fin.extMap_eq y w).symm
  have hev_map : (chartAt Euc4 (S_fin.extMap (τ u, w.1)) ∘ fun z : Euc4 => S_fin.extMap (τ (euc4FstCLM z), euc4SndCLM z)) =ᶠ[𝓝 z₀]
      ((chartAt Euc4 (S_fin.framing (y, w)) ∘ sphereLocalFramedMap4D S_fin y) ∘ Φ) := by
    have hpre : ∀ᶠ z in 𝓝 z₀, sphereLocalParam4D y (π (euc4FstCLM z)) = τ (euc4FstCLM z) :=
      euc4FstCLM.continuous.continuousAt.eventually
        (by rwa [show euc4FstCLM z₀ = u from s31s_euc4FstCLM_prod u w.1])
    filter_upwards [hpre] with z hz
    simp only [Function.comp_apply, hFrame_eq, sphereLocalFramedMap4D, Φ, euc4ToEuc2Prod_euc2ProdToEuc4, hz]
  have hLoc_diff : DifferentiableAt ℝ (chartAt Euc4 (S_fin.framing (y, w)) ∘ sphereLocalFramedMap4D S_fin y) (Φ z₀) := by
    have hsm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalFramedMap4D S_fin y) := by
      have hpar : ContDiff ℝ ∞ (sphereLocalParam4D y) := by
        unfold sphereLocalParam4D; split_ifs
        · exact contDiff_sphereS2HemispherePlus
        · exact contDiff_sphereS2HemisphereMinus.comp (s31s_contDiff_euc2
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg)
      exact S_fin.contMDiff_extMap.comp ((hpar.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff).contMDiff
    have hval : sphereLocalFramedMap4D S_fin y (Φ z₀) = S_fin.framing (y, w) := by
      rw [hΦ_z0]; unfold sphereLocalFramedMap4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hpar_y : sphereLocalParam4D y (sphereLocalCoord4D y) = y.1 := by
        rw [← hπ_u]; exact hev_τ.self_of_nhds
      rw [hpar_y, S_fin.extMap_eq]
    have he_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (S_fin.framing (y, w)))
        (sphereLocalFramedMap4D S_fin y (Φ z₀)) := by
      rw [hval]; exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
    exact (contMDiffAt_iff_contDiffAt.mp (he_at.comp (Φ z₀) (hsm (Φ z₀)))).differentiableAt (by simp)
  rw [hev_map.fderiv_eq, fderiv_comp z₀ hLoc_diff hΦ_fd.differentiableAt, hΦ_z0]
  exact (hReg y w).comp hΦ_bij

end SphereFramedRegularity

/-! ## Section 3: Local Tubular Pullback `H = Ψ₁⁻¹ ∘ Ψ₂` on the Puncture Disc -/

section TubularPullback

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}

/-- Smooth tubular transition `H = Ψ₁⁻¹ ∘ Ψ₂` between `Ψ₁(v, w) = S_fin.extMap (γ_punc v, w)` and
`Ψ₂(v, w) = F_str (x_hit + w, v)` over `ball 0 (1 + (15/8)*ε_punc) × ball 0 ρ_H`. -/
structure S31STubularPullback
    (S_fin : CInfFramedSphere M K)
    (F_str : Euc4 → M) (x_hit : Euc 2) (r_str_box ε_punc : ℝ) (γ_punc : Euc 2 → Euc 3) where
  U_tube : Set Euc4
  hUtube_open : IsOpen U_tube
  hUtube_sub : ∀ z ∈ U_tube, ‖euc4FstCLM z‖ < 1 + (5 / 2) * ε_punc ∧ ‖euc4SndCLM z‖ < 1
  hUtube_inj : Set.InjOn (fun z : Euc4 => S_fin.extMap (γ_punc (euc4FstCLM z), euc4SndCLM z)) U_tube
  r_tube_v : ℝ
  hr_tube_pos : 0 < r_tube_v
  hUtube_box : ∀ v w : Euc 2, ‖v‖ < 1 + (15 / 8) * ε_punc → ‖w‖ < r_tube_v → euc2ProdToEuc4 (v, w) ∈ U_tube
  ρ_H : ℝ
  hρH_pos : 0 < ρ_H
  h2ρH_lt : 2 * ρ_H < r_str_box
  H : Euc 2 × Euc 2 → Euc 2 × Euc 2
  hH_cd : ContDiffOn ℝ ∞ H (Metric.ball (0 : Euc 2) (1 + (15 / 8) * ε_punc) ×ˢ Metric.ball (0 : Euc 2) ρ_H)
  hH_zero : ∀ v ∈ Metric.ball (0 : Euc 2) (1 + (15 / 8) * ε_punc), H (v, 0) = (v, 0)
  hH_in_tube : ∀ v w : Euc 2, ‖v‖ < 1 + (15 / 8) * ε_punc → ‖w‖ < ρ_H →
    euc2ProdToEuc4 (H (v, w)) ∈ U_tube
  hH_eq : ∀ v w : Euc 2, ‖v‖ < 1 + (15 / 8) * ε_punc → ‖w‖ < ρ_H →
    S_fin.extMap (γ_punc (H (v, w)).1, (H (v, w)).2) = F_str (euc2ProdToEuc4 (x_hit + w, v))
  A : Euc 2 → Euc 2 →L[ℝ] Euc 2
  hA_cd : ContDiffOn ℝ ∞ A (Metric.ball (0 : Euc 2) (1 + (15 / 8) * ε_punc))
  hA_def : ∀ v ∈ Metric.ball (0 : Euc 2) (1 + (15 / 8) * ε_punc),
    A v = (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp
      ((fderiv ℝ H (v, 0)).comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2)))
  hA_bij : ∀ v ∈ Metric.ball (0 : Euc 2) (1 + (15 / 8) * ε_punc), Function.Bijective (A v)

set_option maxHeartbeats 800000 in
theorem s31s_exists_tubular_pullback
    (S_fin : CInfFramedSphere M K)
    (hReg : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (S_fin.framing (y, v)) ∘ sphereLocalFramedMap4D S_fin y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    {F_str : Euc4 → M} {U_ret : Set Euc4} (hUret_open : IsOpen U_ret)
    (hFstr_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_str U_ret)
    (hFstr_bij : ∀ z ∈ U_ret, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_str z) ∘ F_str) z))
    (hFstr_inj : Set.InjOn F_str U_ret)
    {x_hit : Euc 2} {r_str_box ε_punc : ℝ} (hr_box : 0 < r_str_box) (hε_pos : 0 < ε_punc)
    (hBox_sub : euc2ProdToEuc4 '' (Metric.closedBall x_hit r_str_box ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_punc)) ⊆ U_ret)
    {γ_punc : Euc 2 → Euc 3}
    (hγ_cd : ContDiffOn ℝ ∞ γ_punc (Metric.ball (0 : Euc 2) (1 + (5 / 2) * ε_punc)))
    (hγ_sphere : ∀ v : Euc 2, ‖v‖ < 1 + (5 / 2) * ε_punc → ‖γ_punc v‖ = 1)
    (hγ_imm : ∀ v : Euc 2, ‖v‖ < 1 + (5 / 2) * ε_punc → Function.Injective (fderiv ℝ γ_punc v))
    (hγ_core_eq : ∀ (v : Euc 2) (hv : ‖v‖ ≤ 1 + 2 * ε_punc),
      S_fin.core ⟨γ_punc v, mem_sphere_zero_iff_norm.mpr (hγ_sphere v (by linarith))⟩ =
        F_str (euc2ProdToEuc4 (x_hit, v))) :
    Nonempty (S31STubularPullback S_fin F_str x_hit r_str_box ε_punc γ_punc) := by
  let Ψ₁ (z : Euc4) : M := S_fin.extMap (γ_punc (euc4FstCLM z), euc4SndCLM z)
  let U₁ : Set Euc4 := {z : Euc4 | ‖euc4FstCLM z‖ < 1 + (5 / 2) * ε_punc ∧ ‖euc4SndCLM z‖ < 1}
  have hU₁_open : IsOpen U₁ :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hΨ₁_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ₁ U₁ :=
    S_fin.contMDiff_extMap.comp_contMDiffOn
      (((hγ_cd.comp euc4FstCLM.contDiff.contDiffOn fun z hz => mem_ball_zero_iff.mpr hz.1).prodMk
        euc4SndCLM.contDiff.contDiffOn).contMDiffOn)
  have hΨ₁_bij : ∀ z ∈ U₁, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ₁ z) ∘ Ψ₁) z) := fun z hz => by
    have hzeq : euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    let w : ClosedD2 := ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr hz.2.le⟩
    have h1 := s31s_sphere_framed_bijective_of_imm S_fin hReg Metric.isOpen_ball hγ_cd
      (fun v hv => hγ_sphere v (mem_ball_zero_iff.mp hv))
      (fun v hv => hγ_imm v (mem_ball_zero_iff.mp hv)) (mem_ball_zero_iff.mpr hz.1) w
    change Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ₁ z) ∘ Ψ₁) (euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z))) at h1
    rwa [hzeq] at h1
  let K_γ : Set Euc4 := euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc 2) (1 + (15 / 8) * ε_punc) ×ˢ {(0 : Euc 2)})
  have hKγ_cpt : IsCompact K_γ :=
    ((isCompact_closedBall (0 : Euc 2) (1 + (15 / 8) * ε_punc)).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hKγ_sub : K_γ ⊆ U₁ := by
    rintro _ ⟨⟨v, w⟩, ⟨hv, rfl⟩, rfl⟩
    rw [mem_closedBall_zero_iff] at hv
    exact ⟨by rw [s31s_euc4FstCLM_prod]; linarith, by rw [s31s_euc4SndCLM_prod, norm_zero]; norm_num⟩
  have hKγ_inj : Set.InjOn Ψ₁ K_γ := by
    rintro _ ⟨⟨v₁, _⟩, ⟨hv₁, rfl⟩, rfl⟩ _ ⟨⟨v₂, _⟩, ⟨hv₂, rfl⟩, rfl⟩ hEq
    rw [mem_closedBall_zero_iff] at hv₁ hv₂
    have hv_eq (v : Euc 2) (hv : ‖v‖ ≤ 1 + (15 / 8) * ε_punc) :
        Ψ₁ (euc2ProdToEuc4 (v, 0)) = F_str (euc2ProdToEuc4 (x_hit, v)) := by
      dsimp only [Ψ₁]; rw [s31s_euc4FstCLM_prod, s31s_euc4SndCLM_prod]
      have h1 := S_fin.extMap_eq ⟨γ_punc v, mem_sphere_zero_iff_norm.mpr (hγ_sphere v (by linarith))⟩
        ⟨0, mem_closedBall_self zero_le_one⟩
      exact h1.trans (hγ_core_eq v (by linarith))
    rw [hv_eq v₁ hv₁, hv_eq v₂ hv₂] at hEq
    have hU (v : Euc 2) (hv : ‖v‖ ≤ 1 + (15 / 8) * ε_punc) : euc2ProdToEuc4 (x_hit, v) ∈ U_ret :=
      hBox_sub ⟨(x_hit, v), ⟨Metric.mem_closedBall_self hr_box.le, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
    have hprod := s31s_euc2ProdToEuc4_inj (hFstr_inj (hU v₁ hv₁) (hU v₂ hv₂) hEq)
    exact congrArg (fun v => euc2ProdToEuc4 (v, (0 : Euc 2))) (congrArg Prod.snd hprod)
  obtain ⟨r_t, hrt_pos, hUt_sub, hUt_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hU₁_open hKγ_cpt hKγ_sub hΨ₁_cd hΨ₁_bij hKγ_inj
  let U_tube : Set Euc4 := Metric.thickening r_t K_γ
  have hUt_open : IsOpen U_tube := Metric.isOpen_thickening
  have hUt_box : ∀ v w : Euc 2, ‖v‖ < 1 + (15 / 8) * ε_punc → ‖w‖ < r_t → euc2ProdToEuc4 (v, w) ∈ U_tube := fun v w hv hw => by
    rw [Metric.mem_thickening_iff]
    refine ⟨euc2ProdToEuc4 (v, 0), ⟨(v, 0), ⟨mem_closedBall_zero_iff.mpr hv.le, rfl⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖euc2ProdToEuc4 (v, w) - euc2ProdToEuc4 (v, 0)‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [v0_euc4_norm_sq_split, map_sub, map_sub, s31s_euc4FstCLM_prod, s31s_euc4FstCLM_prod,
        s31s_euc4SndCLM_prod, s31s_euc4SndCLM_prod, sub_self, sub_zero, norm_zero]; ring
    have hn : ‖euc2ProdToEuc4 (v, w) - euc2ProdToEuc4 (v, 0)‖ = ‖w‖ := by
      nlinarith [norm_nonneg (euc2ProdToEuc4 (v, w) - euc2ProdToEuc4 (v, 0)), norm_nonneg w]
    rwa [hn]
  obtain ⟨Ψ₁_inv, hImg_open, hInv_cd, hInv_left, hInv_right⟩ :=
    s31s_exists_open_localInv hUt_open (hΨ₁_cd.mono hUt_sub) (fun z hz => hΨ₁_bij z (hUt_sub hz)) hUt_inj
  -- Continuous pullback `Ψ₂ (v, w) := F_str (x_hit + w, v)` sends `closedBall 0 (1 + (15/8)*ε_punc) × {0}` into open `Ψ₁ '' U_tube`.
  let Ψ₂ (p : Euc 2 × Euc 2) : M := F_str (euc2ProdToEuc4 (x_hit + p.2, p.1))
  let B_dom : Set (Euc 2 × Euc 2) := Metric.ball (0 : Euc 2) (1 + 2 * ε_punc) ×ˢ Metric.ball (0 : Euc 2) (r_str_box / 2)
  have hBdom_sub : ∀ p ∈ B_dom, euc2ProdToEuc4 (x_hit + p.2, p.1) ∈ U_ret := fun p hp =>
    hBox_sub ⟨(x_hit + p.2, p.1), ⟨by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; linarith [mem_ball_zero_iff.mp hp.2],
      Metric.ball_subset_closedBall hp.1⟩, rfl⟩
  have hΨ₂_cd : ContMDiffOn (𝓘(ℝ, Euc 2 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ Ψ₂ B_dom :=
    hFstr_cd.comp (euc2ProdToEuc4CLM.contDiff.comp ((contDiff_const.add contDiff_snd).prodMk contDiff_fst)).contMDiff.contMDiffOn
      hBdom_sub
  have hK0_sub : (Metric.closedBall (0 : Euc 2) (1 + (15 / 8) * ε_punc) ×ˢ {(0 : Euc 2)}) ⊆
      B_dom ∩ Ψ₂ ⁻¹' (Ψ₁ '' U_tube) := by
    rintro ⟨v, w⟩ ⟨hv, rfl⟩; rw [mem_closedBall_zero_iff] at hv
    refine ⟨⟨mem_ball_zero_iff.mpr (by linarith), Metric.mem_ball_self (by positivity)⟩, ?_⟩
    refine ⟨euc2ProdToEuc4 (v, 0), Metric.self_subset_thickening hrt_pos K_γ ⟨(v, 0), ⟨mem_closedBall_zero_iff.mpr hv, rfl⟩, rfl⟩, ?_⟩
    dsimp only [Ψ₁, Ψ₂]; rw [s31s_euc4FstCLM_prod, s31s_euc4SndCLM_prod, add_zero]
    exact (S_fin.extMap_eq ⟨γ_punc v, mem_sphere_zero_iff_norm.mpr (hγ_sphere v (by linarith))⟩
      ⟨0, mem_closedBall_self zero_le_one⟩).trans (hγ_core_eq v (by linarith))
  have hGood_open : IsOpen (B_dom ∩ Ψ₂ ⁻¹' (Ψ₁ '' U_tube)) :=
    hΨ₂_cd.continuousOn.isOpen_inter_preimage (Metric.isOpen_ball.prod Metric.isOpen_ball) hImg_open
  obtain ⟨ρ_0, hρ0_pos, hρ0_sub⟩ :=
    ((isCompact_closedBall (0 : Euc 2) (1 + (15 / 8) * ε_punc)).prod isCompact_singleton).exists_thickening_subset_open hGood_open hK0_sub
  let ρ_H : ℝ := min (ρ_0 / 2) (r_str_box / 4)
  have hρH_pos : 0 < ρ_H := lt_min (half_pos hρ0_pos) (by positivity)
  have h2ρH_lt : 2 * ρ_H < r_str_box := by have : ρ_H ≤ r_str_box / 4 := min_le_right _ _; linarith
  have hDom_sub : Metric.ball (0 : Euc 2) (1 + (15 / 8) * ε_punc) ×ˢ Metric.ball (0 : Euc 2) ρ_H ⊆
      B_dom ∩ Ψ₂ ⁻¹' (Ψ₁ '' U_tube) := by
    rintro ⟨v, w⟩ ⟨hv, hw⟩; apply hρ0_sub; rw [Metric.mem_thickening_iff]
    refine ⟨(v, 0), ⟨Metric.ball_subset_closedBall hv, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_zero_right]
    exact (mem_ball_zero_iff.mp hw).trans_le ((min_le_left _ _).trans (by linarith))
  let H (p : Euc 2 × Euc 2) : Euc 2 × Euc 2 :=
    (euc4FstCLM (Ψ₁_inv (Ψ₂ p)), euc4SndCLM (Ψ₁_inv (Ψ₂ p)))
  have heuc_fst_snd : ∀ z : Euc4, euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) = z := fun z => by
    ext i; fin_cases i <;> rfl
  have hH_cd : ContDiffOn ℝ ∞ H (Metric.ball (0 : Euc 2) (1 + (15 / 8) * ε_punc) ×ˢ Metric.ball (0 : Euc 2) ρ_H) := by
    have hInvΨ₂ : ContMDiffOn (𝓘(ℝ, Euc 2 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun p => Ψ₁_inv (Ψ₂ p))
        (Metric.ball (0 : Euc 2) (1 + (15 / 8) * ε_punc) ×ˢ Metric.ball (0 : Euc 2) ρ_H) :=
      hInv_cd.comp (hΨ₂_cd.mono fun p hp => (hDom_sub hp).1) fun p hp => (hDom_sub hp).2
    have hmd : ContMDiffOn (𝓘(ℝ, Euc 2 × Euc 2)) (𝓘(ℝ, Euc 2 × Euc 2)) ∞ H
        (Metric.ball (0 : Euc 2) (1 + (15 / 8) * ε_punc) ×ˢ Metric.ball (0 : Euc 2) ρ_H) :=
      ContMDiff.comp_contMDiffOn (euc4FstCLM.contDiff.prodMk euc4SndCLM.contDiff).contMDiff hInvΨ₂
    intro p hp
    exact (contMDiffAt_iff_contDiffAt.mp (hmd.contMDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hp))).contDiffWithinAt
  have hH_in_tube (v w : Euc 2) (hv : ‖v‖ < 1 + (15 / 8) * ε_punc) (hw : ‖w‖ < ρ_H) :
      euc2ProdToEuc4 (H (v, w)) ∈ U_tube := by
    dsimp only [H]; rw [heuc_fst_snd]
    have hmem : (v, w) ∈ Metric.ball (0 : Euc 2) (1 + (15 / 8) * ε_punc) ×ˢ Metric.ball (0 : Euc 2) ρ_H :=
      ⟨mem_ball_zero_iff.mpr hv, mem_ball_zero_iff.mpr hw⟩
    rcases (hDom_sub hmem).2 with ⟨z, hz, hzEq⟩
    rw [← hzEq, hInv_left z hz]; exact hz
  have hH_eq (v w : Euc 2) (hv : ‖v‖ < 1 + (15 / 8) * ε_punc) (hw : ‖w‖ < ρ_H) :
      S_fin.extMap (γ_punc (H (v, w)).1, (H (v, w)).2) = F_str (euc2ProdToEuc4 (x_hit + w, v)) := by
    have hmem : (v, w) ∈ Metric.ball (0 : Euc 2) (1 + (15 / 8) * ε_punc) ×ˢ Metric.ball (0 : Euc 2) ρ_H :=
      ⟨mem_ball_zero_iff.mpr hv, mem_ball_zero_iff.mpr hw⟩
    exact hInv_right (Ψ₂ (v, w)) (hDom_sub hmem).2
  have hH_zero (v : Euc 2) (hv : v ∈ Metric.ball (0 : Euc 2) (1 + (15 / 8) * ε_punc)) : H (v, 0) = (v, 0) := by
    have hv' := mem_ball_zero_iff.mp hv
    have h0ρ : ‖(0 : Euc 2)‖ < ρ_H := by simpa using hρH_pos
    have h0rt : ‖(0 : Euc 2)‖ < r_t := by simpa using hrt_pos
    have h1 := hH_eq v 0 hv' h0ρ
    have h2 : Ψ₁ (euc2ProdToEuc4 (v, 0)) = F_str (euc2ProdToEuc4 (x_hit + 0, v)) := by
      dsimp only [Ψ₁]; rw [s31s_euc4FstCLM_prod, s31s_euc4SndCLM_prod, add_zero]
      exact (S_fin.extMap_eq ⟨γ_punc v, mem_sphere_zero_iff_norm.mpr (hγ_sphere v (by linarith))⟩
        ⟨0, mem_closedBall_self zero_le_one⟩).trans (hγ_core_eq v (by linarith))
    have h3 : Ψ₁ (euc2ProdToEuc4 (H (v, 0))) = Ψ₁ (euc2ProdToEuc4 (v, 0)) := by
      dsimp only [Ψ₁]; rw [s31s_euc4FstCLM_prod, s31s_euc4SndCLM_prod, h1, ← h2]
    exact s31s_euc2ProdToEuc4_inj (hUt_inj (hH_in_tube v 0 hv' h0ρ) (hUt_box v 0 hv' h0rt) h3)
  let A (v : Euc 2) : Euc 2 →L[ℝ] Euc 2 :=
    (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp
      ((fderiv ℝ H (v, 0)).comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2)))
  have hH_fd_cd : ContDiffOn ℝ ∞ (fderiv ℝ H)
      (Metric.ball (0 : Euc 2) (1 + (15 / 8) * ε_punc) ×ˢ Metric.ball (0 : Euc 2) ρ_H) :=
    hH_cd.fderiv_of_isOpen (Metric.isOpen_ball.prod Metric.isOpen_ball) (by simp)
  have hA_cd : ContDiffOn ℝ ∞ A (Metric.ball (0 : Euc 2) (1 + (15 / 8) * ε_punc)) := by
    have hcomp1 : ContDiffOn ℝ ∞ (fun v : Euc 2 => fderiv ℝ H (v, (0 : Euc 2)))
        (Metric.ball (0 : Euc 2) (1 + (15 / 8) * ε_punc)) :=
      hH_fd_cd.comp (contDiffOn_id.prodMk contDiffOn_const) fun v hv => ⟨hv, Metric.mem_ball_self hρH_pos⟩
    let post : ((Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)) →L[ℝ] (Euc 2 →L[ℝ] Euc 2) :=
      (ContinuousLinearMap.compL ℝ (Euc 2) (Euc 2 × Euc 2) (Euc 2)
        (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2))).comp
        ((ContinuousLinearMap.compL ℝ (Euc 2) (Euc 2 × Euc 2) (Euc 2 × Euc 2)).flip
          (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2)))
    exact post.contDiff.comp_contDiffOn hcomp1
  have hA_bij (v : Euc 2) (hv : v ∈ Metric.ball (0 : Euc 2) (1 + (15 / 8) * ε_punc)) : Function.Bijective (A v) := by
    have hmem : (v, (0 : Euc 2)) ∈ Metric.ball (0 : Euc 2) (1 + (15 / 8) * ε_punc) ×ˢ Metric.ball (0 : Euc 2) ρ_H :=
      ⟨hv, Metric.mem_ball_self hρH_pos⟩
    have hop : IsOpen (Metric.ball (0 : Euc 2) (1 + (15 / 8) * ε_punc) ×ˢ Metric.ball (0 : Euc 2) ρ_H) :=
      Metric.isOpen_ball.prod Metric.isOpen_ball
    have hH_at : ContDiffAt ℝ ∞ H (v, 0) := hH_cd.contDiffAt (hop.mem_nhds hmem)
    -- `fderiv ℝ H (v, 0)` is injective because `chartAt ∘ Ψ₁ ∘ euc2ProdToEuc4 ∘ H = chartAt ∘ Ψ₂` has bijective `fderiv`!
    have hH_fd_inj : Function.Injective (fderiv ℝ H (v, 0)) := by
      let y0 : M := Ψ₂ (v, 0)
      let e := chartAt Euc4 y0
      have hev : (e ∘ Ψ₂) =ᶠ[𝓝 (v, (0 : Euc 2))] (e ∘ Ψ₁ ∘ euc2ProdToEuc4) ∘ H := by
        filter_upwards [hop.mem_nhds hmem] with p hp
        change e (F_str (euc2ProdToEuc4 (x_hit + p.2, p.1))) =
          e (S_fin.extMap (γ_punc (euc4FstCLM (euc2ProdToEuc4 (H p))), euc4SndCLM (euc2ProdToEuc4 (H p))))
        rw [s31s_euc4FstCLM_prod, s31s_euc4SndCLM_prod, hH_eq p.1 p.2 (mem_ball_zero_iff.mp hp.1) (mem_ball_zero_iff.mp hp.2)]
      have hΨ₂_bij : Function.Bijective (fderiv ℝ (e ∘ Ψ₂) (v, 0)) := by
        let aff (p : Euc 2 × Euc 2) : Euc4 := euc2ProdToEuc4 (x_hit + p.2, p.1)
        let L_aff : (Euc 2 × Euc 2) →L[ℝ] Euc4 :=
          euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).prod (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)))
        have haff_fd : HasFDerivAt aff L_aff (v, 0) :=
          euc2ProdToEuc4CLM.hasFDerivAt.comp (v, 0)
            (((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).hasFDerivAt.const_add x_hit).prodMk
              (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).hasFDerivAt)
        have hL_bij : Function.Bijective L_aff := by
          have hinj : Function.Injective L_aff := fun a b hab => by
            have h1 := s31s_euc2ProdToEuc4_inj hab
            exact Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1)
          exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
            simp [Module.finrank_prod])).mp hinj⟩
        have hF_diff : DifferentiableAt ℝ (e ∘ F_str) (aff (v, 0)) := by
          have he_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (F_str (aff (v, 0))) :=
            contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
          exact (contMDiffAt_iff_contDiffAt.mp (he_at.comp _ (hFstr_cd.contMDiffAt
            (hUret_open.mem_nhds (hBdom_sub (v, 0) (hDom_sub hmem).1))))).differentiableAt (by simp)
        have hcomp := fderiv_comp (v, (0 : Euc 2)) hF_diff haff_fd.differentiableAt
        rw [show (e ∘ F_str) ∘ aff = e ∘ Ψ₂ from rfl] at hcomp
        rw [hcomp, haff_fd.fderiv]
        exact (hFstr_bij (aff (v, 0)) (hBdom_sub (v, 0) (hDom_sub hmem).1)).comp hL_bij
      have hΨ₁_diff : DifferentiableAt ℝ (e ∘ Ψ₁ ∘ euc2ProdToEuc4) (H (v, 0)) := by
        have h0ρ : ‖(0 : Euc 2)‖ < ρ_H := by simpa using hρH_pos
        have hval : (Ψ₁ ∘ euc2ProdToEuc4) (H (v, 0)) = y0 := by
          change S_fin.extMap (γ_punc (euc4FstCLM (euc2ProdToEuc4 (H (v, 0)))), euc4SndCLM (euc2ProdToEuc4 (H (v, 0)))) = Ψ₂ (v, 0)
          rw [s31s_euc4FstCLM_prod, s31s_euc4SndCLM_prod, hH_eq v 0 (mem_ball_zero_iff.mp hv) h0ρ]
        have he_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e ((Ψ₁ ∘ euc2ProdToEuc4) (H (v, 0))) := by
          rw [hval]; exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
        have h1 : ContMDiffAt (𝓘(ℝ, Euc 2 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ (Ψ₁ ∘ euc2ProdToEuc4) (H (v, 0)) :=
          (hΨ₁_cd.contMDiffAt (hU₁_open.mem_nhds (hUt_sub (hH_in_tube v 0 (mem_ball_zero_iff.mp hv) h0ρ)))).comp
            _ euc2ProdToEuc4CLM.contDiff.contMDiff.contMDiffAt
        exact (contMDiffAt_iff_contDiffAt.mp (he_at.comp _ h1)).differentiableAt (by simp)
      have hcomp := fderiv_comp (v, (0 : Euc 2)) hΨ₁_diff (hH_at.differentiableAt (by simp))
      rw [← hev.fderiv_eq] at hcomp
      intro p₁ p₂ hp; apply hΨ₂_bij.1; rw [hcomp]; simp [hp]
    -- Since `H (v', 0) = (v', 0)` near `v`, `fderiv ℝ H (v, 0) (η, 0) = (η, 0)`.
    have hfd_inl (η : Euc 2) : fderiv ℝ H (v, 0) (η, 0) = (η, 0) := by
      have hev : (fun x : Euc 2 => H (x, 0)) =ᶠ[𝓝 v] fun x => (x, (0 : Euc 2)) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hv] with x hx using hH_zero x hx
      have h1 : HasFDerivAt (fun x : Euc 2 => (x, (0 : Euc 2))) (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)) v :=
        hasFDerivAt_id v |>.prodMk (hasFDerivAt_const _ _)
      have h2 : HasFDerivAt (fun x : Euc 2 => H (x, 0))
          ((fderiv ℝ H (v, 0)).comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))) v :=
        (hH_at.differentiableAt (by simp)).hasFDerivAt.comp v h1
      have heq := (h2.congr_of_eventuallyEq hev.symm).unique h1
      exact congrArg (fun L : Euc 2 →L[ℝ] (Euc 2 × Euc 2) => L η) heq
    have hinj : Function.Injective (A v) := by
      rw [injective_iff_map_eq_zero]; intro ξ hξ
      let η : Euc 2 := -(fderiv ℝ H (v, 0) (0, ξ)).1
      have h0 : fderiv ℝ H (v, 0) (η, ξ) = (0, 0) := by
        rw [show (η, ξ) = (η, 0) + (0, ξ) by ext <;> simp, map_add, hfd_inl η]
        refine Prod.ext ?_ ?_
        · change η + (fderiv ℝ H (v, 0) (0, ξ)).1 = 0; dsimp only [η]; abel
        · change 0 + (fderiv ℝ H (v, 0) (0, ξ)).2 = 0; rw [zero_add]; exact hξ
      have hpair : (η, ξ) = (0, 0) := hH_fd_inj (h0.trans (map_zero _).symm)
      exact congrArg Prod.snd hpair
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  exact ⟨{
    U_tube := U_tube, hUtube_open := hUt_open, hUtube_sub := fun z hz => hUt_sub hz
    hUtube_inj := hUt_inj, r_tube_v := r_t, hr_tube_pos := hrt_pos, hUtube_box := hUt_box
    ρ_H := ρ_H, hρH_pos := hρH_pos, h2ρH_lt := h2ρH_lt, H := H, hH_cd := hH_cd, hH_zero := hH_zero
    hH_in_tube := hH_in_tube, hH_eq := hH_eq, A := A, hA_cd := hA_cd, hA_def := fun _ _ => rfl, hA_bij := hA_bij
  }⟩

end TubularPullback

#print axioms s31sClampRad2D_contDiff
#print axioms s31s_sphere_framed_bijective_of_imm
#print axioms s31s_exists_tubular_pullback

end Poincare4DModern.Core
