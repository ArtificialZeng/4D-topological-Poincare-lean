/-
The proof of `dense_regular_values` is adapted from
qinz1yang/differential-geometry, DifferentialGeometry/Analysis/Calculus/Sard.lean.
Copyright (c) 2026 Joseph Tooby-Smith. Authors: Joseph Tooby-Smith, Codex.
Released under Apache 2.0 license as described in the reference LICENSE.
-/
import TransportedMarkedCasson
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.DiscreteSubset

/-! Relative local general position for actual Whitney disks. A real small
cutoff perturbation produces finitely many transverse intersections on a
compact plateau. The equal-dimensional Sard argument below reuses the proof
in qinz1yang/differential-geometry, Analysis/Calculus/Sard.lean, rather than
assuming genericity or finite intersections as input. Arbitrary-manifold
assembly and production of the original immersed Whitney disk remain open. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.WhitneyGeneralPosition
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff
abbrev Ambient := ℂ × ℂ

/-- Equal-dimensional Sard, specialized to the actual four-dimensional
coincidence map. This is the short Jacobian proof used by the reference. -/
theorem dense_regular_values {F : Ambient → Ambient} (hF : Differentiable ℝ F) :
    Dense {v | ∀ p, F p = v → Function.Bijective (fderiv ℝ F p)} := by
  let S : Set Ambient := {p | (fderiv ℝ F p).det = 0}
  have hnull : Measure.addHaar (F '' S) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero Measure.addHaar
      (fun p _ => (hF p).hasFDerivAt.hasFDerivWithinAt) (fun _ hp => hp)
  have hdense : Dense ((F '' S)ᶜ) := Measure.dense_of_ae (μ := Measure.addHaar) (by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using hnull)
  apply hdense.mono
  intro v hv p hp
  have hdet : (fderiv ℝ F p).det ≠ 0 := fun h => hv ⟨p,h,hp⟩
  have hker : (fderiv ℝ F p).ker = ⊥ := by
    by_contra h
    exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)
  have hi : Function.Injective (fderiv ℝ F p) := LinearMap.ker_eq_bot.mp hker
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

def difference (δ f : ℂ → Ambient) (p : Ambient) : Ambient := δ p.1 - f p.2

def perturb (δ : ℂ → Ambient) (ρ : ℂ → ℝ) (v : Ambient) (z : ℂ) : Ambient :=
  δ z - ρ z • v

/-- Compactness comes from properness of the actual other surface. Local
isolation comes from the actual coincidence derivative and inverse function
theorem; neither finiteness nor discreteness is assumed. -/
theorem finite_regular_coincidences (δ f : ℂ → Ambient)
    (hδ : ContDiff ℝ 1 δ) (hf : ContDiff ℝ 1 f) (hproper : IsProperMap f)
    {K : Set ℂ} (hK : IsCompact K) (v : Ambient)
    (hreg : ∀ p, difference δ f p = v →
      Function.Bijective (fderiv ℝ (difference δ f) p)) :
    {p : Ambient | p.1 ∈ K ∧ δ p.1 - v = f p.2}.Finite := by
  let D := difference δ f
  have hD : ContDiff ℝ 1 D := (hδ.comp contDiff_fst).sub (hf.comp contDiff_snd)
  let S : Set Ambient := {p | p.1 ∈ K ∧ D p = v}
  have hSclosed : IsClosed S := (hK.isClosed.preimage continuous_fst).inter
    (isClosed_singleton.preimage hD.continuous)
  have hScompact : IsCompact S := by
    apply (hK.prod (hproper.isCompact_preimage
      (hK.image (hδ.continuous.sub continuous_const)))).of_isClosed_subset hSclosed
    intro p hp
    refine ⟨hp.1,p.1,hp.1,?_⟩
    change δ p.1 - v = f p.2
    have he : δ p.1 - f p.2 = v := hp.2
    exact sub_eq_iff_eq_add.mpr (by rw [← he]; abel)
  have hSdiscrete : IsDiscrete S := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro p hp
    let L : Ambient ≃L[ℝ] Ambient :=
      (LinearEquiv.ofInjectiveEndo (fderiv ℝ D p).toLinearMap (hreg p hp.2).1).toContinuousLinearEquiv
    have hd : HasStrictFDerivAt D (L : Ambient →L[ℝ] Ambient) p :=
      hD.contDiffAt.hasStrictFDerivAt' ((hD.differentiable (by norm_num) p).hasFDerivAt) (by norm_num)
    let e := hd.toOpenPartialHomeomorph D
    have hpE : p ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
    refine ⟨e.source,e.open_source,?_⟩
    ext q
    constructor
    · rintro ⟨hqE,hq⟩
      exact e.injOn hqE hpE (hq.2.trans hp.2.symm)
    · intro hq
      have hqp : q = p := hq
      subst q
      exact ⟨hpE,hp⟩
  have heq : S = {p : Ambient | p.1 ∈ K ∧ δ p.1 - v = f p.2} := by
    ext p
    simp only [S,mem_ofPred_eq,D,difference]
    constructor <;> rintro ⟨hp,he⟩ <;> refine ⟨hp,?_⟩
    · rw [← he]; abel
    · rw [← he]; abel
  rw [← heq]
  exact hScompact.finite hSdiscrete

/-- A small actual cutoff perturbation fixes the entire zero-cutoff set and
has finitely many transverse intersections on the specified compact plateau.
The target surface can be noncompact; its properness is used above. -/
theorem exists_relative_transverse_perturbation (δ f : ℂ → Ambient) (ρ : ℂ → ℝ)
    (hδ : ContDiff ℝ ∞ δ) (hf : ContDiff ℝ ∞ f) (hρ : ContDiff ℝ ∞ ρ)
    (hproper : IsProperMap f) {K : Set ℂ} (hK : IsCompact K)
    (hplateau : ∀ z ∈ K, ρ =ᶠ[𝓝 z] (fun _ => 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Ambient, ‖v‖ < ε ∧ ContDiff ℝ ∞ (perturb δ ρ v) ∧
      (∀ z, ρ z = 0 → perturb δ ρ v z = δ z) ∧
      {p : Ambient | p.1 ∈ K ∧ perturb δ ρ v p.1 = f p.2}.Finite ∧
      ∀ p : Ambient, p.1 ∈ K → perturb δ ρ v p.1 = f p.2 →
        Function.Bijective (fderiv ℝ (difference (perturb δ ρ v) f) p) := by
  have hD : ContDiff ℝ ∞ (difference δ f) :=
    (hδ.comp contDiff_fst).sub (hf.comp contDiff_snd)
  obtain ⟨v,hvreg,hv⟩ := (dense_regular_values (hD.differentiable (by simp))).exists_mem_open
    isOpen_ball (nonempty_ball.mpr hε : (ball (0 : Ambient) ε).Nonempty)
  have hplateau_value (z : ℂ) (hz : z ∈ K) : ρ z = 1 :=
    (hplateau z hz).self_of_nhds
  have hp (z : ℂ) (hz : z ∈ K) : perturb δ ρ v z = δ z - v := by
    simp only [perturb,hplateau_value z hz,one_smul]
  refine ⟨v,mem_ball_zero_iff.mp hv,hδ.sub (hρ.smul contDiff_const),?_,?_,?_⟩
  · intro z hz
    simp only [perturb,hz,zero_smul,sub_zero]
  · convert finite_regular_coincidences δ f (hδ.of_le (by simp)) (hf.of_le (by simp)) hproper hK v hvreg using 1
    ext p
    constructor <;> rintro ⟨hpK,he⟩ <;> refine ⟨hpK,?_⟩
    · rwa [hp p.1 hpK] at he
    · rwa [hp p.1 hpK]
  · intro p hpK he
    have hDv : difference δ f p = v := by
      rw [hp p.1 hpK] at he
      dsimp [difference]
      rw [← he]
      abel
    have hevent : difference (perturb δ ρ v) f =ᶠ[𝓝 p]
        (fun q => difference δ f q - v) := by
      filter_upwards [(hplateau p.1 hpK).comp_tendsto continuous_fst.continuousAt] with q hq
      change ρ q.1 = 1 at hq
      simp only [difference,perturb,hq,one_smul]
      abel
    rw [hevent.fderiv_eq]
    have hd := ((hD.differentiable (by simp) p).hasFDerivAt.sub_const v).fderiv
    rw [hd]
    exact hvreg p hDv


/-- A uniform smallness bound preserves every actual immersion derivative,
including the cutoff transition region. The bound is derived by compactness
of the actual source support and openness of injective linear maps. -/
theorem exists_small_immersion_perturbations (δ : ℂ → Ambient) (ρ : ℂ → ℝ)
    (hδ : ContDiff ℝ ∞ δ) (hρ : ContDiff ℝ ∞ ρ) (hsupp : HasCompactSupport ρ)
    {S : Set ℂ} (hsuppS : tsupport ρ ⊆ S)
    (himm : ∀ z ∈ S, Function.Injective (fderiv ℝ δ z)) :
    ∃ η : ℝ, 0 < η ∧ ∀ v : Ambient, ‖v‖ < η →
      ∀ z ∈ S, Function.Injective (fderiv ℝ (perturb δ ρ v) z) := by
  let A : Ambient × ℂ → ℂ →L[ℝ] Ambient := fun p =>
    fderiv ℝ δ p.2 - (fderiv ℝ ρ p.2).smulRight p.1
  have hA : Continuous A := by
    have hdδ : ContDiff ℝ ∞ (fderiv ℝ δ) := hδ.fderiv_right (by simp)
    have hdρ : ContDiff ℝ ∞ (fderiv ℝ ρ) := hρ.fderiv_right (by simp)
    have hδd := hdδ.continuous.comp (continuous_snd : Continuous (Prod.snd : Ambient × ℂ → ℂ))
    have hρd := hdρ.continuous.comp (continuous_snd : Continuous (Prod.snd : Ambient × ℂ → ℂ))
    exact hδd.sub (((ContinuousLinearMap.smulRightL ℝ ℂ Ambient).continuous.comp hρd).clm_apply continuous_fst)
  have hderiv (v : Ambient) (z : ℂ) : fderiv ℝ (perturb δ ρ v) z = A (v,z) :=
    ((hδ.differentiable (by simp) z).hasFDerivAt.sub
      ((hρ.differentiable (by simp) z).hasFDerivAt.smul_const v)).fderiv
  let O : Set (Ambient × ℂ) := {p | Function.Injective (A p)}
  have hO : IsOpen O := ContinuousLinearMap.isOpen_injective.preimage hA
  let K : Set (Ambient × ℂ) := {(0 : Ambient)} ×ˢ tsupport ρ
  have hK : IsCompact K := isCompact_singleton.prod hsupp
  have hKO : K ⊆ O := by
    rintro ⟨v,z⟩ ⟨hv,hz⟩
    have hv0 : v = 0 := hv
    subst v
    change Function.Injective (fderiv ℝ δ z - (fderiv ℝ ρ z).smulRight (0 : Ambient))
    simpa using himm z (hsuppS hz)
  obtain ⟨η,hη,hsub⟩ := hK.exists_cthickening_subset_open hO hKO
  refine ⟨η,hη,fun v hv z hzS => ?_⟩
  by_cases hz : z ∈ tsupport ρ
  · rw [hderiv]
    apply hsub
    apply mem_cthickening_of_dist_le (v,z) (0,z) η K ⟨rfl,hz⟩
    simpa [Prod.dist_eq,dist_zero_right] using hv.le
  · have he : perturb δ ρ v =ᶠ[𝓝 z] δ := by
      filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hz] with w hw
      simp only [perturb,image_eq_zero_of_notMem_tsupport hw,zero_smul,sub_zero]
    rw [he.fderiv_eq]
    exact himm z hzS

def homotopy (δ : ℂ → Ambient) (ρ : ℂ → ℝ) (v : Ambient) (t : ℝ) (z : ℂ) : Ambient :=
  perturb δ ρ (Real.smoothTransition t • v) z

/-- The actual relative general-position perturbation is realized by a
jointly smooth regular homotopy with one fixed compact source support. No
immersion or finite-intersection condition is assumed for the output. -/
theorem exists_relative_regular_general_position (δ f : ℂ → Ambient) (ρ : ℂ → ℝ)
    (hδ : ContDiff ℝ ∞ δ) (hf : ContDiff ℝ ∞ f) (hρ : ContDiff ℝ ∞ ρ)
    (hsupp : HasCompactSupport ρ) {S : Set ℂ} (hsuppS : tsupport ρ ⊆ S)
    (himm : ∀ z ∈ S, Function.Injective (fderiv ℝ δ z))
    (hproper : IsProperMap f) {K : Set ℂ} (hK : IsCompact K)
    (hplateau : ∀ z ∈ K, ρ =ᶠ[𝓝 z] (fun _ => 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Ambient, ‖v‖ < ε ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℂ => homotopy δ ρ v p.1 p.2) ∧
      (∀ t z, z ∈ S → Function.Injective (fderiv ℝ (homotopy δ ρ v t) z)) ∧
      (∀ t ≤ 0, ∀ z, homotopy δ ρ v t z = δ z) ∧
      (∀ t ≥ 1, ∀ z, homotopy δ ρ v t z = perturb δ ρ v z) ∧
      (∀ t z, ρ z = 0 → homotopy δ ρ v t z = δ z) ∧
      {p : Ambient | p.1 ∈ K ∧ homotopy δ ρ v 1 p.1 = f p.2}.Finite ∧
      ∀ p : Ambient, p.1 ∈ K → homotopy δ ρ v 1 p.1 = f p.2 →
        Function.Bijective (fderiv ℝ (difference (homotopy δ ρ v 1) f) p) := by
  obtain ⟨η,hη,hsmall⟩ := exists_small_immersion_perturbations δ ρ hδ hρ hsupp hsuppS himm
  obtain ⟨v,hv,hvs,hfix,hfinite,htrans⟩ := exists_relative_transverse_perturbation
    δ f ρ hδ hf hρ hproper hK hplateau (lt_min hε hη)
  have hfinal : homotopy δ ρ v 1 = perturb δ ρ v := by
    funext z
    simp only [homotopy,Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 1),one_smul]
  refine ⟨v,hv.trans_le (min_le_left _ _),?_,?_,?_,?_,?_,?_,?_⟩
  · exact (hδ.comp contDiff_snd).sub ((hρ.comp contDiff_snd).smul
      ((Real.smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const))
  · intro t z hzS
    apply hsmall _ _ z hzS
    have ht : ‖Real.smoothTransition t • v‖ ≤ ‖v‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg t)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one t)
    exact ht.trans_lt (hv.trans_le (min_le_right _ _))
  · intro t ht z
    simp only [homotopy,perturb,Real.smoothTransition.zero_of_nonpos ht,zero_smul,smul_zero,sub_zero]
  · intro t ht z
    simp only [homotopy,Real.smoothTransition.one_of_one_le ht,one_smul]
  · intro t z hz
    simp only [homotopy,perturb,hz,zero_smul,sub_zero]
  · simpa only [hfinal] using hfinite
  · simpa only [hfinal] using htrans

end Poincare4D.CoreReembedding.WhitneyGeneralPosition
