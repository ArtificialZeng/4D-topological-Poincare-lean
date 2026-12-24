import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03C2b1a_TorusSlabAndSqExpel4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03B2a_PrecleanDual4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_02_CapSeamPushDown4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Route B 05A:
# Ambient Height-2 Grope Leaf-Cap Core & Embedded Collar Clearing
(`OAI_SwarmP1BDirect_Step3A_RouteB_05A_LeafCapClear4D`)

Clears ANY generic `SmoothCap4D b_C` `C` off ALL leaf-cap cores AND embedded outer leaf collars
`range (gropeLeafCap G.grope i).disc.core ∪ (gropeLeafCap G.grope i).disc.framing '' {r_L i ≤ ‖p.1‖}`
of a height-2 `P1BStep3OutletHeight2Grope` `G` (where `(r_L i, δ_L i)` come from
`FillTwist_03C1.p1bStep3_gropeLeafCollarRadius`), via pure compactly supported ambient diffeomorphisms
inside `Ω_G \ K_prot`:

1. **`routeB_singleCrossing_pushDown_preserve_Q`**: thin wrapper around
   `exists_flat_fiber_arc_slide_diffeo` pushing one crossing `p` off `T_mid` to `q ∉ T_mid` while
   keeping `(Φ '' A) ∩ T_big ⊆ insert q (A ∩ T_big)` (preserving finiteness on the extended disk!).
2. **`routeB_clear_single_leafCap_core_and_collar`**: clears ONE generic leaf cap `L : SmoothCap4D b_L`
   (`range L.disc.core ∪ L.disc.framing '' {r_L ≤ ‖p.1‖}`) via:
   - Step 1: 1D curve avoidance (`FillTwist_03C2b1a`) off `∂L_core ∪ P_dp(L)`,
   - Step 2: localized ambient transversality (`FillTwist_03B2a`) against `L.disc.extMap (·, 0)` on
     `closedBall 0 (1 + δ')`,
   - Step 3: inductive parabola-arc push-off (`Sub1E_02` + `routeB_singleCrossing_pushDown_preserve_Q`)
     eliminating every crossing on `range L.disc.core`,
   - Step 4: radial normal expulsion (`FillTwist_03C2a.p1bStep3_exists_radialExpel_euc4`) across the
     embedded collar `{r_L ≤ ‖u‖ ≤ 1}` while fixing `range L.disc.core` pointwise!
3. **`routeB_clear_height2Grope_all_leafCaps`**: iterates over the finite `GropeLeafCapIndex G.grope`
   (using `G.leaf_pw` so every cleared leaf cap enters `K_prot`), preserving `P1BStep2GenericCap`,
   exact `discSelfInterSignSum`, exact `𝓝ˢ attachingCircle` collar germ, and `K_prot`-disjointness.

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section RouteBLeafCapClear

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 1 — Elementary Helpers & Extended Flat-Arc Crossing Push-Down -/

private lemma rb05a_apply_compact_diffeo
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b_C : FramedDiskBoundary M K_obs} (C : SmoothCap4D b_C)
    (hGen : P1BStep2GenericCap orient C)
    {Ω_work K_supp : Set M} (hKs_cpt : IsCompact K_supp) (hKs_sub : K_supp ⊆ Ω_work)
    (hΩ_obs : Disjoint Ω_work K_obs) (hΩ_bdy : Disjoint Ω_work (range b_C.map))
    (Φ : SmoothDiffeo4D M) (hΦ_out : ∀ x ∉ K_supp, Φ x = x) :
    ∃ C' : SmoothCap4D b_C,
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ K_supp ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      P1BStep2GenericCap orient C' ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) := by
  have hK : Disjoint (Φ '' range C.disc.framing) K_obs := by
    rw [disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hKo
    by_cases hyK : y ∈ K_supp
    · have hΦK : Φ y ∈ K_supp := by
        by_contra hnot; exact hnot ((Φ.injective (hΦ_out _ hnot)).symm ▸ hyK)
      exact disjoint_left.mp hΩ_obs (hKs_sub hΦK) hKo
    · rw [hΦ_out y hyK] at hKo; exact disjoint_left.mp C.disc.disjoint_K hy hKo
  have hO_bdy : range b_C.map ⊆ K_suppᶜ := disjoint_right.mp (hΩ_bdy.mono_left hKs_sub)
  obtain ⟨hG', hsi', hgm'⟩ := p1bStep3_mapDiffeoRel_preserves_generic_and_signSum orient C Φ
    hKs_cpt.isClosed.isOpen_compl hO_bdy hΦ_out hK hGen
  let hfix : ∀ p : attachingRegion, Φ (b_C.map p) = b_C.map p :=
    fun p => hΦ_out _ (hO_bdy (mem_range_self p))
  let C' := C.mapDiffeoRel Φ hK hfix
  refine ⟨C', by change range (Φ ∘ C.disc.framing) = _; exact Set.range_comp _ _, ?_,
    by change range (Φ ∘ C.disc.core) = _; exact Set.range_comp _ _,
    fun _ => rfl, hG', hsi', hgm'⟩
  rintro _ ⟨p, rfl⟩
  by_cases hyK : C.disc.framing p ∈ K_supp
  · right; by_contra hnot; exact hnot ((Φ.injective (hΦ_out _ hnot)).symm ▸ hyK)
  · left; change Φ (C.disc.framing p) ∈ _; rw [hΦ_out _ hyK]; exact mem_range_self p

private lemma rb05a_diffeo_disj_fixed {Φ : SmoothDiffeo4D M} {A Z : Set M}
    (hAZ : Disjoint A Z) (hfix : ∀ x ∈ Z, Φ x = x) :
    Disjoint (Φ '' A) Z := by
  rw [disjoint_left]; rintro _ ⟨a, ha, rfl⟩ hz
  exact disjoint_left.mp hAZ ha ((Φ.injective (hfix _ hz)).symm ▸ hz)

private lemma rb05a_euc4_sub_norm_sq (u₁ v₁ u₂ v₂ : Euc2) :
    ‖euc2ProdToEuc4 (u₁, v₁) - euc2ProdToEuc4 (u₂, v₂)‖ ^ 2 = ‖u₁ - u₂‖ ^ 2 + ‖v₁ - v₂‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
  ring

private lemma rb05a_euc4_norm_sq (z : Euc4) :
    ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs]
  ring

private lemma rb05a_unit_circle_param (u : Euc2) (hu : ‖u‖ = 1) :
    ∃ t ∈ Icc (0 : ℝ) 1,
      WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] = u := by
  let z : ℂ := complexToEuc2CLE_A8.symm u
  have hz_norm : ‖z‖ = 1 := by rw [complexToEuc2CLE_A8_symm_norm]; exact hu
  have hz_re : z.re = u 0 := rfl
  have hz_im : z.im = u 1 := rfl
  let θ : ℝ := Complex.arg z
  have hθ_lo : -Real.pi < θ := Complex.neg_pi_lt_arg z
  have hθ_hi : θ ≤ Real.pi := Complex.arg_le_pi z
  have hcos : Real.cos θ = u 0 := by
    rw [← hz_re, Complex.cos_arg (by intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm)]
    simp [hz_norm]
  have hsin : Real.sin θ = u 1 := by
    rw [← hz_im, Complex.sin_arg]; simp [hz_norm]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  by_cases h0 : 0 ≤ θ
  · refine ⟨θ / (2 * Real.pi), ⟨div_nonneg h0 h2pi.le, (div_le_one h2pi).mpr (by linarith [Real.pi_pos])⟩, ?_⟩
    rw [mul_div_cancel₀ _ h2pi.ne']
    ext i; fin_cases i <;> simp [hcos, hsin]
  · push Not at h0
    refine ⟨(θ + 2 * Real.pi) / (2 * Real.pi),
      ⟨div_nonneg (by linarith [Real.pi_pos]) h2pi.le, (div_le_one h2pi).mpr (by linarith)⟩, ?_⟩
    rw [mul_div_cancel₀ _ h2pi.ne', Real.cos_add_two_pi, Real.sin_add_two_pi]
    ext i; fin_cases i <;> simp [hcos, hsin]

/-- Extended flat-arc single-crossing push-down: removes exact crossing `p` from `A ∩ T_mid`
and guarantees `(Φ '' A) ∩ T_big ⊆ insert q (A ∩ T_big)` whenever `T_big ∩ L ⊆ Q`! -/
theorem routeB_singleCrossing_pushDown_preserve_Q
    {W : Set Euc4} {F : Euc4 → M} {inv : M → Euc4}
    (hW_open : IsOpen W) (hFW_open : IsOpen (F '' W))
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W)
    (hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (F '' W))
    (hleft : ∀ z ∈ W, inv (F z) = z)
    (hright : ∀ y ∈ F '' W, F (inv y) = y)
    {γ : ℝ → Euc2} (hγ_cd : ContDiff ℝ ∞ γ)
    (hγ_inj : Function.Injective γ) (hγ_imm : ∀ t : ℝ, deriv γ t ≠ 0)
    {r_in r_out : ℝ} (hrin : 0 < r_in) (hrio : r_in < r_out)
    (hγW : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : Euc2, ‖w‖ ≤ r_out → euc2ProdToEuc4 (γ t, w) ∈ W)
    {U_arc : Set Euc2} (hUarc_open : IsOpen U_arc) (hγU : γ '' Icc (0 : ℝ) 1 ⊆ U_arc)
    (A T_mid T_big : Set M) :
    let L := F '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).1 ∈ U_arc ∧ ‖(euc4ToEuc2Prod z).2‖ < r_out}
    let Q := F '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).2 = 0}
    let p := F (euc2ProdToEuc4 (γ 0, 0))
    let q := F (euc2ProdToEuc4 (γ 1, 0))
    p ∈ A ∩ T_mid → T_mid ⊆ T_big → T_big ∩ L ⊆ Q → A ∩ L ∩ Q ⊆ {p} → q ∉ T_mid →
    ∃ Φ : SmoothDiffeo4D M,
      (∀ x ∉ L, Φ x = x) ∧
      Φ p = q ∧
      (Φ '' A) ∩ T_mid = (A ∩ T_mid) \ {p} ∧
      (Φ '' A) ∩ T_big ⊆ insert q (A ∩ T_big) := by
  intro L Q p q hp hSub hTQ hAone hqout
  obtain ⟨Φ, hΦout, hΦpres, hΦshift⟩ := exists_flat_fiber_arc_slide_diffeo
    hW_open hFW_open hF_cd hinv_cd hleft hright hγ_cd hγ_inj hγ_imm hrin hrio hγW hUarc_open hγU
  have hrout : 0 < r_out := hrin.trans hrio
  have hpL : p ∈ L :=
    ⟨euc2ProdToEuc4 (γ 0, 0), ⟨hγW 0 (by simp) 0 (by simpa using hrout.le),
      by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hγU ⟨0, by simp, rfl⟩,
      by simpa only [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero] using hrout⟩, rfl⟩
  have hΦp : Φ p = q := hΦshift 0 (by simpa using hrin.le)
  have hΦ_L : MapsTo Φ L L := fun a ha => by
    by_contra hout
    exact hout ((Φ.injective (hΦout (Φ a) hout)).symm ▸ ha)
  have hinjF : InjOn F W := fun z hz z' hz' heq => by rw [← hleft z hz, ← hleft z' hz', heq]
  have hΦ_preQ : ∀ {a : M}, a ∈ L → Φ a ∈ Q → a ∈ Q := by
    rintro _ ⟨z, ⟨hzW, _, _⟩, rfl⟩ ⟨z₀, ⟨hz₀W, hw₀⟩, heq⟩
    obtain ⟨z', hz'W, he, hcoord⟩ := hΦpres z hzW
    have hez : z' = z₀ := hinjF hz'W hz₀W (he.symm.trans heq.symm)
    rw [hez] at hcoord
    exact ⟨z, ⟨hzW, hcoord.symm.trans hw₀⟩, rfl⟩
  refine ⟨Φ, hΦout, hΦp, ?_, ?_⟩
  · ext y; constructor
    · rintro ⟨⟨a, haA, rfl⟩, hyT⟩
      by_cases haL : a ∈ L
      · have haQ : a ∈ Q := hΦ_preQ haL (hTQ ⟨hSub hyT, hΦ_L haL⟩)
        have hap : a = p := mem_singleton_iff.mp (hAone ⟨⟨haA, haL⟩, haQ⟩)
        exact False.elim (hqout (by rw [← hΦp, ← hap]; exact hyT))
      · have he : Φ a = a := hΦout a haL
        refine ⟨⟨he.symm ▸ haA, hyT⟩, fun hpa => haL ?_⟩
        rw [← he, mem_singleton_iff.mp hpa]; exact hpL
    · rintro ⟨⟨hyA, hyT⟩, hynot⟩
      have hyL : y ∉ L := fun hL => hynot (hAone ⟨⟨hyA, hL⟩, hTQ ⟨hSub hyT, hL⟩⟩)
      exact ⟨⟨y, hyA, hΦout y hyL⟩, hyT⟩
  · rintro _ ⟨⟨a, haA, rfl⟩, hyT⟩
    by_cases haL : a ∈ L
    · have haQ : a ∈ Q := hΦ_preQ haL (hTQ ⟨hyT, hΦ_L haL⟩)
      have hap : a = p := mem_singleton_iff.mp (hAone ⟨⟨haA, haL⟩, haQ⟩)
      exact Or.inl (by rw [hap, hΦp])
    · rw [hΦout a haL] at hyT ⊢
      exact Or.inr ⟨haA, hyT⟩

/-! ## Section 2 — Single Leaf-Cap Core & Embedded Collar Clearing -/

private lemma rb05a_smooth_annulus_cutoff {a b c d : ℝ}
    (ha0 : 0 < a) (hab : a < b) (_hbc : b < c) (hcd : c < d) :
    ∃ χ : Euc2 → ℝ,
      ContDiff ℝ ∞ χ ∧
      (∀ u : Euc2, χ u ∈ Icc (0 : ℝ) 1) ∧
      (∀ u : Euc2, b ≤ ‖u‖ → ‖u‖ ≤ c → χ u = 1) ∧
      (∀ u : Euc2, ‖u‖ ≤ a ∨ d ≤ ‖u‖ → χ u = 0) := by
  let χ : Euc2 → ℝ := fun u =>
    Real.smoothTransition ((‖u‖ - a) / (b - a)) * Real.smoothTransition ((d - ‖u‖) / (d - c))
  have hχ_cd : ContDiff ℝ ∞ χ := by
    rw [contDiff_iff_contDiffAt]; intro u
    by_cases hu0 : ‖u‖ < a
    · have hev : χ =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hu0] with v hv
        dsimp only [χ]
        rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · push Not at hu0
      have hne : u ≠ 0 := fun h => by rw [h, norm_zero] at hu0; linarith
      have hnorm : ContDiffAt ℝ ∞ (fun v : Euc2 => ‖v‖) u := contDiffAt_norm ℝ hne
      have h1 : ContDiffAt ℝ ∞ (fun v : Euc2 => Real.smoothTransition ((‖v‖ - a) / (b - a))) u :=
        Real.smoothTransition.contDiff.contDiffAt.comp u ((hnorm.sub contDiffAt_const).div_const _)
      have h2 : ContDiffAt ℝ ∞ (fun v : Euc2 => Real.smoothTransition ((d - ‖v‖) / (d - c))) u :=
        Real.smoothTransition.contDiff.contDiffAt.comp u ((contDiffAt_const.sub hnorm).div_const _)
      exact h1.mul h2
  refine ⟨χ, hχ_cd, fun u => ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      by nlinarith [Real.smoothTransition.nonneg ((‖u‖ - a) / (b - a)),
        Real.smoothTransition.le_one ((‖u‖ - a) / (b - a)),
        Real.smoothTransition.nonneg ((d - ‖u‖) / (d - c)),
        Real.smoothTransition.le_one ((d - ‖u‖) / (d - c))]⟩,
    fun u hlo hhi => ?_, fun u h => ?_⟩
  · dsimp only [χ]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith)),
      Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith)), mul_one]
  · dsimp only [χ]
    rcases h with hlo | hhi
    · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (show ‖u‖ - a ≤ 0 by linarith) (by linarith)), zero_mul]
    · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (show d - ‖u‖ ≤ 0 by linarith) (by linarith)), mul_zero]

set_option maxHeartbeats 4800000 in
/-- **Single Leaf-Cap Core & Embedded Collar Clearing (`routeB_clear_single_leafCap_core_and_collar`)**:
Clears ANY generic `SmoothCap4D b_C` `C` off `range L.disc.core ∪ L.disc.framing '' {r_L ≤ ‖p.1‖}`
(where `(r_L, δ_L)` is the embedded collar radius from `p1bStep3_gropeLeafCollarRadius L`), via a single
compactly supported ambient `SmoothDiffeo4D` inside `Ω_L \ K_prot`, preserving `P1BStep2GenericCap`,
exact `discSelfInterSignSum`, exact `𝓝ˢ attachingCircle` germ, and `K_prot`-disjointness! -/
theorem routeB_clear_single_leafCap_core_and_collar
    (orient : SmoothOrientation4D M) {K_obs K_L : Set M}
    {b_L : FramedDiskBoundary M K_L} (L : SmoothCap4D b_L)
    (hL_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ L.disc.core p.1 = L.disc.core p.2}.Finite)
    {r_L δ_L : ℝ}
    (hrL_lo : 1 / 2 < r_L) (hrL_lt1 : r_L < 1) (hδL_pos : 0 < δ_L) (hδL_small : 2 * δ_L < r_L - 1 / 2)
    (hCol_bij : ∀ z : Euc4, r_L - 2 * δ_L ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 2 * δ_L →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * δ_L →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (L.disc.extMap z) ∘ L.disc.extMap) z))
    (hCol_inj : InjOn L.disc.extMap
      {z : Euc4 | r_L - 2 * δ_L ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 2 * δ_L ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * δ_L})
    (hCol_disj_in : Disjoint
      (L.disc.extMap '' {z : Euc4 | r_L - δ_L ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + δ_L ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + δ_L})
      (L.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < r_L - δ_L}))
    {b_C : FramedDiskBoundary M K_obs} (C : SmoothCap4D b_C)
    (hGen : P1BStep2GenericCap orient C)
    {Ω_L K_prot : Set M}
    (hΩ_open : IsOpen Ω_L) (hΩ_obs : Disjoint Ω_L K_obs) (hΩ_bdy : Disjoint Ω_L (range b_C.map))
    (hL_sub_Ω : range L.disc.framing ⊆ Ω_L)
    (hKprot_cl : IsClosed K_prot) (hKprot_disj_L : Disjoint K_prot (range L.disc.framing))
    (hC_disj_Kprot : Disjoint (range C.disc.core) K_prot) :
    ∃ (K_supp : Set M) (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b_C),
      IsCompact K_supp ∧ K_supp ⊆ Ω_L \ K_prot ∧
      (∀ x ∉ K_supp, Φ x = x) ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ K_supp ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      P1BStep2GenericCap orient C' ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Disjoint (range C'.disc.core) K_prot ∧
      Disjoint (range C'.disc.core)
        (range L.disc.core ∪ L.disc.framing '' {p : StandardHandle | r_L ≤ ‖(p.1 : Euc2)‖}) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let Ω_work : Set M := Ω_L \ K_prot
  have hΩw_open : IsOpen Ω_work := hΩ_open.sdiff hKprot_cl
  have hΩw_obs : Disjoint Ω_work K_obs := hΩ_obs.mono_left sdiff_subset
  have hΩw_bdy : Disjoint Ω_work (range b_C.map) := hΩ_bdy.mono_left sdiff_subset
  have hL_sub_Ωw : range L.disc.framing ⊆ Ω_work :=
    fun y hy => ⟨hL_sub_Ω hy, fun hK => disjoint_left.mp hKprot_disj_L hK hy⟩
  have hLcore_sub_Ωw : range L.disc.core ⊆ Ω_work := fun _ ⟨u, hu⟩ =>
    hL_sub_Ωw ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu⟩
  -- Shrink `δ_L` to `δ' ∈ (0, δ_L]` so `L.disc.extMap` maps the entire closed collar box into `Ω_work`!
  let K_ann0 : Set Euc4 :=
    {z : Euc4 | r_L ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hKann0_cpt : IsCompact K_ann0 := by
    have hcl : IsClosed K_ann0 :=
      (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const))
    refine (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hcl fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    have hsq := rb05a_euc4_norm_sq z
    nlinarith [hz.2.1, hz.2.2, norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2]
  have hKann0_pre : K_ann0 ⊆ L.disc.extMap ⁻¹' Ω_work := fun z hz => by
    let p : StandardHandle :=
      (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.2.1⟩,
       ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.2⟩)
    have hzeq : z = handleToEuc4 p := by
      change z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
      exact (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
    rw [mem_preimage, hzeq, L.disc.extMap_eq]
    exact hL_sub_Ωw (mem_range_self p)
  obtain ⟨η_col, hηcol0, hηcol_sub⟩ :=
    hKann0_cpt.exists_thickening_subset_open (hΩw_open.preimage L.disc.contMDiff_extMap.continuous) hKann0_pre
  let δ' : ℝ := min δ_L (η_col / 4)
  have hδ'0 : 0 < δ' := lt_min hδL_pos (by positivity)
  have hδ'_le : δ' ≤ δ_L := min_le_left _ _
  have hδ'_lt_η : 2 * δ' < η_col := by linarith [min_le_right δ_L (η_col / 4)]
  have hδ'_small : 2 * δ' < r_L - 1 / 2 := lt_of_le_of_lt (by linarith) hδL_small
  let B_col : Set Euc4 :=
    {z : Euc4 | r_L - δ' ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + δ' ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + δ'}
  have hBcol_Ωw : L.disc.extMap '' B_col ⊆ Ω_work := by
    rintro _ ⟨z, hz, rfl⟩
    let u := (euc4ToEuc2Prod z).1
    let v := (euc4ToEuc2Prod z).2
    have hu_pos : 0 < ‖u‖ := by linarith [hz.1, hδ'_small]
    let u' : Euc2 := (max r_L (min 1 ‖u‖) / ‖u‖) • u
    let v' : Euc2 := if ‖v‖ ≤ 1 then v else (1 / ‖v‖) • v
    have hu'_norm : ‖u'‖ = max r_L (min 1 ‖u‖) := by
      dsimp only [u']
      have hpos_m : 0 < max r_L (min 1 ‖u‖) := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hpos_m.le hu_pos.le), div_mul_cancel₀ _ hu_pos.ne']
    have hv'_norm : ‖v'‖ ≤ 1 := by
      dsimp only [v']; split_ifs with hv1
      · exact hv1
      · push Not at hv1
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one (by linarith)),
          div_mul_cancel₀ _ (by linarith)]
    have hz'_mem : euc2ProdToEuc4 (u', v') ∈ K_ann0 := by
      simp only [K_ann0, mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4, hu'_norm]
      exact ⟨le_max_left _ _, max_le hrL_lt1.le (min_le_left _ _), hv'_norm⟩
    have hdu : ‖u - u'‖ ≤ δ' := by
      have h1 : u - u' = (1 - max r_L (min 1 ‖u‖) / ‖u‖) • u := by
        dsimp only [u']; rw [sub_smul, one_smul]
      have h_eq : |1 - max r_L (min 1 ‖u‖) / ‖u‖| * ‖u‖ = |‖u‖ - max r_L (min 1 ‖u‖)| := by
        calc |1 - max r_L (min 1 ‖u‖) / ‖u‖| * ‖u‖
            = |1 - max r_L (min 1 ‖u‖) / ‖u‖| * |‖u‖| := by rw [abs_of_pos hu_pos]
          _ = |(1 - max r_L (min 1 ‖u‖) / ‖u‖) * ‖u‖| := (abs_mul _ _).symm
          _ = |‖u‖ - max r_L (min 1 ‖u‖)| := by rw [sub_mul, one_mul, div_mul_cancel₀ _ hu_pos.ne']
      rw [h1, norm_smul, Real.norm_eq_abs, h_eq]
      rw [abs_le]; constructor
      · by_cases hlt : ‖u‖ ≤ r_L
        · have : min 1 ‖u‖ = ‖u‖ := min_eq_right (hlt.trans hrL_lt1.le)
          rw [this, max_eq_left hlt]; linarith [hz.1]
        · push Not at hlt
          by_cases h1u : ‖u‖ ≤ 1
          · rw [min_eq_right h1u, max_eq_right hlt.le]; linarith [hδ'0]
          · push Not at h1u
            rw [min_eq_left h1u.le, max_eq_right hrL_lt1.le]; linarith [hδ'0]
      · by_cases h1u : ‖u‖ ≤ 1
        · have : r_L ≤ max r_L (min 1 ‖u‖) := le_max_left _ _
          have : ‖u‖ ≤ max r_L (min 1 ‖u‖) := by rw [min_eq_right h1u]; exact le_max_right _ _
          linarith [hδ'0]
        · push Not at h1u
          rw [min_eq_left h1u.le, max_eq_right hrL_lt1.le]; linarith [hz.2.1]
    have hdv : ‖v - v'‖ ≤ δ' := by
      dsimp only [v']; split_ifs with hv1
      · rw [sub_self, norm_zero]; exact hδ'0.le
      · push Not at hv1
        have h1 : v - (1 / ‖v‖) • v = (1 - 1 / ‖v‖) • v := by rw [sub_smul, one_smul]
        rw [h1, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hv1.le)),
          sub_mul, one_mul, div_mul_cancel₀ _ (by linarith)]
        linarith [hz.2.2]
    have hdist : dist z (euc2ProdToEuc4 (u', v')) < η_col := by
      rw [dist_eq_norm, ← euc2ProdToEuc4_euc4ToEuc2Prod z]
      have hsq := rb05a_euc4_sub_norm_sq u v u' v'
      have hle : ‖euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u', v')‖ ^ 2 ≤ (2 * δ') ^ 2 := by
        nlinarith [hdu, hdv, norm_nonneg (u - u'), norm_nonneg (v - v')]
      have hle' : ‖euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u', v')‖ ≤ 2 * δ' := by
        nlinarith [norm_nonneg (euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u', v'))]
      exact hle'.trans_lt hδ'_lt_η
    exact hηcol_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u', v'), hz'_mem, hdist⟩)
  -- Helper properties for `L.disc.extMap (u, 0)` on `closedBall 0 (1 + δ')`:
  let R_big : ℝ := 1 + δ'
  let R_mid : ℝ := 1 + δ' / 2
  have hRmid_gt1 : 1 < R_mid := by dsimp [R_mid]; linarith
  have hRmid_lt : R_mid < R_big := by dsimp [R_mid, R_big]; linarith
  have hBcol_inj : InjOn L.disc.extMap B_col := hCol_inj.mono (by
    intro z hz; exact ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩)
  have hBcol_disj_in : Disjoint (L.disc.extMap '' B_col) (L.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < r_L - δ_L}) :=
    hCol_disj_in.mono_left (image_mono (by
      intro z hz; exact ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩))
  have hL_ext_Ωw : ∀ u : Euc2, ‖u‖ ≤ R_big → L.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ Ω_work := fun u hu => by
    by_cases hu1 : ‖u‖ ≤ 1
    · exact hLcore_sub_Ωw ⟨⟨u, mem_closedBall_zero_iff.mpr hu1⟩, (discCoreMap4D_eq_core L.disc _).symm⟩
    · push Not at hu1
      exact hBcol_Ωw ⟨euc2ProdToEuc4 (u, 0),
        ⟨by simp [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith,
         by simp [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hu,
         by simp [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith⟩, rfl⟩
  have hL_ext_bij : ∀ u : Euc2, ‖u‖ ≤ R_big →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (L.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ L.disc.extMap)
        (euc2ProdToEuc4 (u, 0))) := fun u hu => by
    by_cases hu1 : ‖u‖ ≤ 1
    · exact L.bij_fderiv (⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    · push Not at hu1
      exact hCol_bij (euc2ProdToEuc4 (u, 0))
        (by simp [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
        (by simp [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
        (by simp [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
  -- Double points of `L.disc.core` (finite):
  let DP_pre : Set Euc2 := {u : Euc2 | ∃ (hu : u ∈ ClosedD2) (v : ClosedD2),
    (⟨u, hu⟩ : ClosedD2) ≠ v ∧ L.disc.core ⟨u, hu⟩ = L.disc.core v}
  have hDPpre_fin : DP_pre.Finite :=
    (hL_fin.image (fun p : ClosedD2 × ClosedD2 => (p.1 : Euc2))).subset fun u ⟨hu, v, hne, hEq⟩ =>
      ⟨(⟨u, hu⟩, v), ⟨hne, hEq⟩, rfl⟩
  let P_dp : Set M := L.disc.extMap '' (euc2ProdToEuc4 '' (DP_pre ×ˢ {(0 : Euc2)}))
  have hPdp_fin : P_dp.Finite := ((hDPpre_fin.prod (finite_singleton _)).image _).image _
  have hPdp_sub : P_dp ⊆ range L.disc.core := by
    rintro _ ⟨_, ⟨⟨u, w⟩, ⟨⟨hu, _, _, _⟩, hw⟩, rfl⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact ⟨⟨u, hu⟩, (discCoreMap4D_eq_core L.disc ⟨u, hu⟩).symm⟩
  -- Key injectivity lemma: any `u ∈ closedBall 0 R_big \ DP_pre` has UNIQUE preimage on `closedBall 0 R_big`!
  have hNoCol_of_notDP : ∀ u ∈ closedBall (0 : Euc2) R_big, u ∉ DP_pre →
      ∀ v ∈ closedBall (0 : Euc2) R_big,
        L.disc.extMap (euc2ProdToEuc4 (u, 0)) = L.disc.extMap (euc2ProdToEuc4 (v, 0)) → u = v := by
    intro u hu huND v hv hEq
    have huR : ‖u‖ ≤ R_big := mem_closedBall_zero_iff.mp hu
    have hvR : ‖v‖ ≤ R_big := mem_closedBall_zero_iff.mp hv
    by_cases h1 : ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1
    · by_contra hne
      exact huND ⟨mem_closedBall_zero_iff.mpr h1.1, ⟨v, mem_closedBall_zero_iff.mpr h1.2⟩,
        fun h => hne (congrArg Subtype.val h),
        (discCoreMap4D_eq_core L.disc ⟨u, mem_closedBall_zero_iff.mpr h1.1⟩).symm.trans
          (hEq.trans (discCoreMap4D_eq_core L.disc ⟨v, mem_closedBall_zero_iff.mpr h1.2⟩))⟩
    · by_cases h2 : r_L - δ' ≤ ‖u‖ ∧ r_L - δ' ≤ ‖v‖
      · have he := hBcol_inj
          ⟨by simp [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [h2.1],
           by simp [euc4ToEuc2Prod_euc2ProdToEuc4]; exact huR,
           by simp [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith⟩
          ⟨by simp [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [h2.2],
           by simp [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hvR,
           by simp [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith⟩ hEq
        simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).1) he
      · exfalso
        have hlt_or : ‖u‖ < r_L - δ' ∨ ‖v‖ < r_L - δ' := by
          by_contra h; push Not at h; exact h2 h
        have hgt_or : 1 < ‖u‖ ∨ 1 < ‖v‖ := by
          by_contra h; push Not at h; exact h1 h
        rcases hlt_or with hul | hvl
        · rcases hgt_or with hug | hvg
          · linarith
          · by_cases huL : ‖u‖ < r_L - δ_L
            · exact disjoint_left.mp hBcol_disj_in
                ⟨euc2ProdToEuc4 (v, 0), ⟨by simp; linarith, by simp; exact hvR, by simp; linarith⟩, hEq.symm⟩
                ⟨⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩, huL, (discCoreMap4D_eq_core L.disc _).symm⟩
            · push Not at huL
              have he := hCol_inj
                ⟨by simp; linarith, by simp; linarith, by simp; linarith⟩
                ⟨by simp; linarith, by simp; linarith, by simp; linarith⟩ hEq
              have huv : u = v := by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).1) he
              linarith [huv ▸ hvg]
        · rcases hgt_or with hug | hvg
          · by_cases hvL : ‖v‖ < r_L - δ_L
            · exact disjoint_left.mp hBcol_disj_in
                ⟨euc2ProdToEuc4 (u, 0), ⟨by simp; linarith, by simp; exact huR, by simp; linarith⟩, hEq⟩
                ⟨⟨v, mem_closedBall_zero_iff.mpr (by linarith)⟩, hvL, (discCoreMap4D_eq_core L.disc _).symm⟩
            · push Not at hvL
              have he := hCol_inj
                ⟨by simp; linarith, by simp; linarith, by simp; linarith⟩
                ⟨by simp; linarith, by simp; linarith, by simp; linarith⟩ hEq
              have huv : u = v := by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).1) he
              linarith [huv ▸ hug]
          · linarith
  -- Step 1: Avoid `∂L_core ∪ P_dp` using `p1bStep3_avoid_smooth1DCurves_keeping_compact` inside `Ω_work`!
  let sP : Finset M := hPdp_fin.toFinset
  let mP : ℕ := sP.card
  let eP : Fin mP ≃ sP := (Fintype.equivFinOfCardEq (Fintype.card_coe sP)).symm
  let γ_curves : Fin (1 + mP) → ℝ → M := fun i t =>
    if h0 : i.1 = 0 then
      L.disc.extMap (euc2ProdToEuc4 (WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)], 0))
    else (eP ⟨i.1 - 1, by omega⟩).1
  have hγ_sm : ∀ i : Fin (1 + mP), ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ (γ_curves i) Set.univ := fun i => by
    dsimp only [γ_curves]; split_ifs with h0
    · have hc : ContDiff ℝ ∞ (fun t : ℝ =>
          euc2ProdToEuc4 (WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)], 0)) :=
        euc2ProdToEuc4CLM.contDiff.comp (((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp
          (contDiff_pi.mpr fun j => by
            fin_cases j
            · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
            · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).prodMk contDiff_const)
      exact (L.disc.contMDiff_extMap.comp hc.contMDiff).contMDiffOn
    · exact contMDiffOn_const
  have hγ_Ωw : ∀ i : Fin (1 + mP), γ_curves i '' Icc (0 : ℝ) 1 ⊆ Ω_work := fun i => by
    rintro _ ⟨t, _, rfl⟩
    dsimp only [γ_curves]; split_ifs with h0
    · have hn : ‖(WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] : Euc2)‖ ≤ 1 := by
        have hsq : ‖(WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] : Euc2)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
        nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] : Euc2)]
      exact hL_ext_Ωw _ (hn.trans (by dsimp [R_big]; linarith))
    · exact hLcore_sub_Ωw (hPdp_sub (hPdp_fin.mem_toFinset.mp (eP ⟨i.1 - 1, by omega⟩).2))
  obtain ⟨K₁, Φ₁, C₁, hK₁_cpt, hK₁_sub, hΦ₁_out, hFr₁, _, hCo₁, hCopt₁, hG₁, hsi₁, hgm₁, hDisj₁⟩ :=
    p1bStep3_avoid_smooth1DCurves_keeping_compact orient C hGen hΩw_open hΩw_obs hΩw_bdy
      isCompact_empty (disjoint_empty _) (fun _ => isOpen_univ) (fun _ => subset_univ _) hγ_sm hγ_Ωw
  have hC₁_disj_Kp : Disjoint (range C₁.disc.core) K_prot := by
    rw [hCo₁]; exact rb05a_diffeo_disj_fixed hC_disj_Kprot fun x hx => hΦ₁_out x fun hxK => (hK₁_sub hxK).2 hx
  have hC₁_disj_Pdp : Disjoint (range C₁.disc.core) P_dp := by
    rw [disjoint_left]; intro y hyC hyP
    let q : sP := ⟨y, hPdp_fin.mem_toFinset.mpr hyP⟩
    let j : Fin mP := eP.symm q
    let i : Fin (1 + mP) := ⟨1 + j.1, by omega⟩
    have hi_ne : i.1 ≠ 0 := by dsimp [i]; omega
    have hyγ : y ∈ γ_curves i '' Icc (0 : ℝ) 1 := by
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      dsimp only [γ_curves]; rw [dite_eq_right hi_ne]
      have hidx : (⟨i.1 - 1, by omega⟩ : Fin mP) = j := Fin.ext (by dsimp [i]; omega)
      rw [hidx, Equiv.apply_symm_apply]
    exact disjoint_left.mp hDisj₁ hyC (Or.inr (mem_iUnion.mpr ⟨i, hyγ⟩))
  -- Step 2: Localized ambient transversality against `L.disc.extMap (·, 0)` on `closedBall 0 R_big` inside `Ω_work \ P_dp`!
  let Q_L : Fin 1 → Euc2 → M := fun _ u => L.disc.extMap (euc2ProdToEuc4 (u, 0))
  have hQL_sm : ∀ q : Fin 1, ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (Q_L q) Set.univ := fun _ =>
    (L.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn
  have hα₁_sm : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D C₁.disc) Set.univ :=
    (C₁.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn
  have hHit_Ω2 : discCoreMap4D C₁.disc '' ClosedD2 ∩ (⋃ q : Fin 1, Q_L q '' closedBall 0 R_big) ⊆ Ω_work \ P_dp := by
    rintro y ⟨⟨u, hu, rfl⟩, hyQ⟩
    rcases mem_iUnion.mp hyQ with ⟨_, v, hv, hvEq⟩
    refine ⟨hvEq ▸ hL_ext_Ωw v (mem_closedBall_zero_iff.mp hv), fun hyP => ?_⟩
    exact disjoint_left.mp hC₁_disj_Pdp ⟨⟨u, hu⟩, (discCoreMap4D_eq_core C₁.disc _).symm⟩ hyP
  obtain ⟨K₂, Φ₂, hK₂_cpt, hK₂_sub, hΦ₂_out, _, hTr₂⟩ :=
    p1bStep3_ambient_transverse_localize_4d (isCompact_closedBall (0 : Euc2) 1) isOpen_univ (subset_univ _) hα₁_sm
      (fun _ => isCompact_closedBall (0 : Euc2) R_big) (fun _ => isOpen_univ) (fun _ => subset_univ _) hQL_sm
      (hΩw_open.sdiff hPdp_fin.isClosed) hHit_Ω2 zero_lt_one
  obtain ⟨C₂, hFr₂, _, hCo₂, hCopt₂, hG₂, hsi₂, hgm₂⟩ :=
    rb05a_apply_compact_diffeo orient C₁ hG₁ hK₂_cpt (hK₂_sub.trans sdiff_subset) hΩw_obs hΩw_bdy Φ₂ hΦ₂_out
  have hC₂_disj_Kp : Disjoint (range C₂.disc.core) K_prot := by
    rw [hCo₂]; exact rb05a_diffeo_disj_fixed hC₁_disj_Kp fun x hx => hΦ₂_out x fun hxK => (hK₂_sub hxK).1.2 hx
  have hC₂_disj_Pdp : Disjoint (range C₂.disc.core) P_dp := by
    rw [hCo₂]; exact rb05a_diffeo_disj_fixed hC₁_disj_Pdp fun x hx => hΦ₂_out x fun hxK => (hK₂_sub hxK).2 hx
  -- Finiteness of `H_big := {u ∈ closedBall 0 R_big | Q_L 0 u ∈ range C₂.disc.core}`!
  have hPairs₂_fin : {pq : Euc2 × Euc2 | pq.1 ∈ ClosedD2 ∧ pq.2 ∈ closedBall (0 : Euc2) R_big ∧
      discCoreMap4D C₂.disc pq.1 = Q_L 0 pq.2}.Finite := by
    have hα₂_sm : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D C₂.disc) Set.univ :=
      (C₂.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn
    have htr : ∀ x ∈ ClosedD2, ∀ w ∈ closedBall (0 : Euc2) R_big,
        IsManifoldTransverseAt 4 (discCoreMap4D C₂.disc) (Q_L 0) x w := fun x hx w hw => by
      have heq : discCoreMap4D C₂.disc = Φ₂ ∘ discCoreMap4D C₁.disc := funext hCopt₂
      rw [heq]; exact hTr₂ 0 x hx w hw
    exact finite_manifold_transverse_intersections (by norm_num : 2 + 2 = 4)
      (isCompact_closedBall 0 1) isOpen_univ (subset_univ _) hα₂_sm
      (isCompact_closedBall 0 R_big) isOpen_univ (subset_univ _) (hQL_sm 0) htr
  let T_mid : Set M := Q_L 0 '' closedBall (0 : Euc2) R_mid
  let T_big : Set M := Q_L 0 '' closedBall (0 : Euc2) R_big
  have hLcore_sub_Tmid : range L.disc.core ⊆ T_mid := by
    rintro _ ⟨u, rfl⟩
    exact ⟨u.1, mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp u.2).trans hRmid_gt1.le),
      discCoreMap4D_eq_core L.disc u⟩
  have hTmid_sub_Tbig : T_mid ⊆ T_big := image_mono (closedBall_subset_closedBall hRmid_lt.le)
  have hTbig_C₂_fin : (range C₂.disc.core ∩ T_big).Finite :=
    (hPairs₂_fin.image (fun pq => Q_L 0 pq.2)).subset fun y ⟨⟨u, huEq⟩, v, hv, hvEq⟩ =>
      ⟨(u.1, v), ⟨u.2, hv, (discCoreMap4D_eq_core C₂.disc u).trans (huEq.trans hvEq.symm)⟩, hvEq⟩
  -- Step 3: Inductively push every crossing in `range C_c.disc.core ∩ T_mid` out past `R_mid` into `ball 0 R_big`!
  have hElim : ∀ (n : ℕ) (C_c : SmoothCap4D b_C),
      P1BStep2GenericCap orient C_c →
      Disjoint (range C_c.disc.core) K_prot →
      Disjoint (range C_c.disc.core) P_dp →
      (range C_c.disc.core ∩ T_big).Finite →
      (range C_c.disc.core ∩ T_mid).ncard ≤ n →
      ∃ (K_e : Set M) (Φ_e : SmoothDiffeo4D M) (C_e : SmoothCap4D b_C),
        IsCompact K_e ∧ K_e ⊆ Ω_work ∧ (∀ x ∉ K_e, Φ_e x = x) ∧
        range C_e.disc.framing = Φ_e '' range C_c.disc.framing ∧
        range C_e.disc.core = Φ_e '' range C_c.disc.core ∧
        (∀ u : Euc2, discCoreMap4D C_e.disc u = Φ_e (discCoreMap4D C_c.disc u)) ∧
        P1BStep2GenericCap orient C_e ∧
        discSelfInterSignSum orient C_e.disc = discSelfInterSignSum orient C_c.disc ∧
        ((C_e.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C_c.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        Disjoint (range C_e.disc.core) K_prot ∧
        Disjoint (range C_e.disc.core) T_mid := by
    intro n
    induction n with
    | zero =>
      intro C_c hGc hKp_c _ hBig_fin hcard
      have hMid_fin : (range C_c.disc.core ∩ T_mid).Finite :=
        hBig_fin.subset (inter_subset_inter_right _ hTmid_sub_Tbig)
      have hemp : range C_c.disc.core ∩ T_mid = ∅ :=
        (Set.ncard_eq_zero hMid_fin).mp (Nat.eq_zero_of_le_zero hcard)
      exact ⟨∅, SmoothDiffeo4D.refl M, C_c, isCompact_empty, empty_subset _, fun _ _ => rfl,
        by simp [SmoothDiffeo4D.refl], by simp [SmoothDiffeo4D.refl], fun _ => rfl, hGc, rfl, EventuallyEq.rfl, hKp_c, disjoint_iff_inter_eq_empty.mpr hemp⟩
    | succ n ih =>
      intro C_c hGc hKp_c hPdp_c hBig_fin hcard
      have hMid_fin : (range C_c.disc.core ∩ T_mid).Finite :=
        hBig_fin.subset (inter_subset_inter_right _ hTmid_sub_Tbig)
      by_cases hemp : range C_c.disc.core ∩ T_mid = ∅
      · exact ⟨∅, SmoothDiffeo4D.refl M, C_c, isCompact_empty, empty_subset _, fun _ _ => rfl,
          by simp [SmoothDiffeo4D.refl], by simp [SmoothDiffeo4D.refl], fun _ => rfl, hGc, rfl, EventuallyEq.rfl, hKp_c, disjoint_iff_inter_eq_empty.mpr hemp⟩
      obtain ⟨p₀, hp₀_C, u₀, hu₀_mid, hu₀_eq⟩ := Set.nonempty_iff_ne_empty.mpr hemp
      have hu₀_big : u₀ ∈ closedBall (0 : Euc2) R_big := closedBall_subset_closedBall hRmid_lt.le hu₀_mid
      have hu₀_notDP : u₀ ∉ DP_pre := fun hdp =>
        disjoint_left.mp hPdp_c hp₀_C ⟨euc2ProdToEuc4 (u₀, 0), ⟨(u₀, 0), ⟨hdp, rfl⟩, rfl⟩, hu₀_eq⟩
      -- Finite set `F_bad ⊆ closedBall 0 R_big` of all DP preimages and all other `C_c ∩ T_big` preimages:
      have hInj_nonDP : InjOn (Q_L 0) (closedBall (0 : Euc2) R_big \ DP_pre) :=
        fun a ha b hb hEq => hNoCol_of_notDP a ha.1 ha.2 b hb.1 hEq
      let H_big_pre : Set Euc2 := {u ∈ closedBall (0 : Euc2) R_big | Q_L 0 u ∈ range C_c.disc.core}
      have hHbig_sub : H_big_pre ⊆ closedBall (0 : Euc2) R_big \ DP_pre := fun u ⟨huR, huC⟩ =>
        ⟨huR, fun hdp => disjoint_left.mp hPdp_c huC ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨hdp, rfl⟩, rfl⟩, rfl⟩⟩
      have hHbig_fin : H_big_pre.Finite :=
        Set.Finite.of_finite_image
          (hBig_fin.subset (by rintro _ ⟨u, ⟨huR, huC⟩, rfl⟩; exact ⟨huC, u, huR, rfl⟩))
          (hInj_nonDP.mono hHbig_sub)
      let F_bad : Set Euc2 := DP_pre ∪ (H_big_pre \ {u₀})
      have hFbad_fin : F_bad.Finite := hDPpre_fin.union (hHbig_fin.subset sdiff_subset)
      -- Pick an exit point `u₁` with `R_mid < ‖u₁‖ < R_big` avoiding `F_bad ∪ {u₀}`:
      have hu₁_ex : ∃ u₁ : Euc2, R_mid < ‖u₁‖ ∧ ‖u₁‖ < R_big ∧ u₁ ∉ F_bad ∧ u₁ ≠ u₀ := by
        let ray : Ioo R_mid R_big → Euc2 := fun t => WithLp.toLp 2 ![t.1, (0 : ℝ)]
        have hray_inj : Injective ray := fun a b hEq => Subtype.ext (by
          simpa [ray] using congrArg (fun w : Euc2 => w 0) hEq)
        have hray_norm : ∀ t : Ioo R_mid R_big, ‖ray t‖ = t.1 := fun t => by
          have ht0 : 0 ≤ t.1 := by linarith [t.2.1]
          have hsq : ‖ray t‖ ^ 2 = t.1 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [ray, Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg (ray t)]
        have _ : Infinite (Ioo R_mid R_big) := (Ioo_infinite hRmid_lt).to_subtype
        obtain ⟨u₁, ⟨t, rfl⟩, hu₁_n⟩ :=
          ((Set.infinite_range_of_injective hray_inj).sdiff (hFbad_fin.union (finite_singleton u₀))).nonempty
        exact ⟨ray t, by rw [hray_norm]; exact t.2.1, by rw [hray_norm]; exact t.2.2,
          fun h => hu₁_n (Or.inl h), fun h => hu₁_n (Or.inr h)⟩
      obtain ⟨u₁, hu₁_gt, hu₁_lt, hu₁_notF, hu₁_ne⟩ := hu₁_ex
      have hu₀_notF : u₀ ∉ F_bad := fun h => by
        rcases h with hdp | ⟨_, hne⟩
        · exact hu₀_notDP hdp
        · exact hne rfl
      -- Smooth embedded parabola arc `γ` in `ball 0 R_big` from `u₀` to `u₁` avoiding `F_bad`:
      obtain ⟨γ, hγ_cd, hγ_inj, hγ_imm, hγ0, hγ1, hγ_ball, hγ_disj_F⟩ :=
        p1bStep3_exists_parabola_arc_in_ball (R := R_big)
          (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hu₀_mid).trans_lt hRmid_lt))
          (mem_ball_zero_iff.mpr hu₁_lt) hu₁_ne.symm hFbad_fin hu₀_notF hu₁_notF
      let Γ : Set Euc2 := γ '' Icc (0 : ℝ) 1
      have hΓ_cpt : IsCompact Γ := isCompact_Icc.image hγ_cd.continuous
      let K_arc4 : Set Euc4 := euc2ProdToEuc4 '' (Γ ×ˢ {(0 : Euc2)})
      have hKarc4_cpt : IsCompact K_arc4 := (hΓ_cpt.prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
      have hKarc4_bij : ∀ z ∈ K_arc4, Function.Bijective (fderiv ℝ (chartAt Euc4 (L.disc.extMap z) ∘ L.disc.extMap) z) := by
        rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
        exact hL_ext_bij u (mem_ball_zero_iff.mp (hγ_ball hu)).le
      have hKarc4_inj : InjOn L.disc.extMap K_arc4 := by
        rintro _ ⟨⟨u, w₁⟩, ⟨hu, hw₁⟩, rfl⟩ _ ⟨⟨v, w₂⟩, ⟨hv, hw₂⟩, rfl⟩ hEq
        have hw₁0 : w₁ = 0 := hw₁; have hw₂0 : w₂ = 0 := hw₂; subst hw₁0; subst hw₂0
        have huv := hNoCol_of_notDP u (ball_subset_closedBall (hγ_ball hu))
          (fun hdp => disjoint_left.mp hγ_disj_F hu (Or.inl hdp))
          v (ball_subset_closedBall (hγ_ball hv)) hEq
        rw [huv]
      obtain ⟨U_reg, hUreg_o, hKarc4_Ureg, _, hUreg_bij⟩ :=
        exists_open_bij_fderiv_of_compact_l4 isOpen_univ (subset_univ _) L.disc.contMDiff_extMap.contMDiffOn hKarc4_bij
      obtain ⟨W_arc, inv_arc, hWarc_o, hKarc4_W, _, _, hFW_o, hinv_cd, hleft_arc, hright_arc⟩ :=
        exists_open_diffeo_of_compact_injOn hUreg_o hKarc4_cpt hKarc4_Ureg
          L.disc.contMDiff_extMap.contMDiffOn hUreg_bij hKarc4_inj
      -- Shrink `W_arc` into `L.disc.extMap ⁻¹' Ω_work`:
      let W_a : Set Euc4 := W_arc ∩ L.disc.extMap ⁻¹' Ω_work
      have hWa_o : IsOpen W_a := hWarc_o.inter (hΩw_open.preimage L.disc.contMDiff_extMap.continuous)
      have hKarc4_Wa : K_arc4 ⊆ W_a := fun z hz => by
        rcases hz with ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
        exact ⟨hKarc4_W ⟨(u, 0), ⟨hu, rfl⟩, rfl⟩, hL_ext_Ωw u (mem_ball_zero_iff.mp (hγ_ball hu)).le⟩
      have hFWa_o : IsOpen (L.disc.extMap '' W_a) := by
        have heq : L.disc.extMap '' W_a = (L.disc.extMap '' W_arc) ∩ Ω_work := by
          ext y; constructor
          · rintro ⟨z, ⟨hzW, hzΩ⟩, rfl⟩; exact ⟨⟨z, hzW, rfl⟩, hzΩ⟩
          · rintro ⟨⟨z, hzW, rfl⟩, hyΩ⟩; exact ⟨z, ⟨hzW, hyΩ⟩, rfl⟩
        rw [heq]; exact hFW_o.inter hΩw_open
      -- Choose thin tube `(U_arc, r_out)` around `Γ × {0}` inside `W_a` avoiding `F_bad` and `T_big \ Q_a`:
      let U_2 : Set Euc2 := ball (0 : Euc2) R_big ∩ F_badᶜ ∩
        ((fun u : Euc2 => euc2ProdToEuc4 (u, 0)) ⁻¹' W_a)
      have hU2_o : IsOpen U_2 := (isOpen_ball.inter hFbad_fin.isClosed.isOpen_compl).inter
        (hWa_o.preimage (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)))
      have hΓ_U2 : Γ ⊆ U_2 := fun u hu =>
        ⟨⟨hγ_ball hu, fun hf => disjoint_left.mp hγ_disj_F hu hf⟩, hKarc4_Wa ⟨(u, 0), ⟨hu, rfl⟩, rfl⟩⟩
      obtain ⟨η₁, hη₁0, hη₁_sub⟩ := hΓ_cpt.exists_thickening_subset_open hU2_o hΓ_U2
      let U_big2 : Set Euc2 := Metric.thickening (η₁ / 2) Γ
      have hUbig2_o : IsOpen U_big2 := Metric.isOpen_thickening
      let S_far : Set M := Q_L 0 '' (closedBall (0 : Euc2) R_big \ U_big2)
      have hSfar_cpt : IsCompact S_far :=
        ((isCompact_closedBall (0 : Euc2) R_big).diff hUbig2_o).image
          (L.disc.contMDiff_extMap.continuous.comp
            (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)))
      have hKarc4_notSfar : K_arc4 ⊆ L.disc.extMap ⁻¹' S_farᶜ := by
        rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩ ⟨v, ⟨hvR, hvNotU⟩, hvEq⟩
        have hw0 : w = 0 := hw; subst hw0
        have huv := hNoCol_of_notDP u (ball_subset_closedBall (hγ_ball hu))
          (fun hdp => disjoint_left.mp hγ_disj_F hu (Or.inl hdp)) v hvR hvEq.symm
        exact hvNotU (huv ▸ Metric.self_subset_thickening (half_pos hη₁0) Γ hu)
      have hWa_far_o : IsOpen (W_a ∩ L.disc.extMap ⁻¹' S_farᶜ) :=
        hWa_o.inter (hSfar_cpt.isClosed.isOpen_compl.preimage L.disc.contMDiff_extMap.continuous)
      obtain ⟨η₂, hη₂0, hη₂_sub⟩ :=
        hKarc4_cpt.exists_thickening_subset_open hWa_far_o (subset_inter hKarc4_Wa hKarc4_notSfar)
      let η_arc : ℝ := min (η₁ / 4) (η₂ / 4)
      let r_out : ℝ := η₂ / 4
      have hηarc0 : 0 < η_arc := lt_min (by positivity) (by positivity)
      have hrout0 : 0 < r_out := by positivity
      let U_arc : Set Euc2 := Metric.thickening η_arc Γ
      have hUarc_o : IsOpen U_arc := Metric.isOpen_thickening
      have hΓ_Uarc : Γ ⊆ U_arc := Metric.self_subset_thickening hηarc0 Γ
      let K_arc2 : Set Euc2 := Metric.cthickening η_arc Γ
      have hKarc2_cpt : IsCompact K_arc2 :=
        Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening hΓ_cpt.isBounded.cthickening
      have hKarc2_U2 : K_arc2 ⊆ U_2 :=
        (Metric.cthickening_subset_thickening' hη₁0
          (by dsimp [η_arc]; linarith [min_le_left (η₁ / 4) (η₂ / 4)]) Γ).trans hη₁_sub
      have hBox_Wa : ∀ u ∈ K_arc2, ∀ w : Euc2, ‖w‖ ≤ r_out →
          euc2ProdToEuc4 (u, w) ∈ W_a ∧ L.disc.extMap (euc2ProdToEuc4 (u, w)) ∉ S_far := fun u hu w hw => by
        obtain ⟨u', hu', hdu⟩ := Metric.mem_thickening_iff.mp
          (Metric.cthickening_subset_thickening' (half_pos hη₂0)
            (by dsimp [η_arc]; linarith [min_le_right (η₁ / 4) (η₂ / 4)]) Γ hu)
        apply hη₂_sub
        refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u', 0), ⟨(u', 0), ⟨hu', rfl⟩, rfl⟩, ?_⟩
        rw [dist_eq_norm]
        have hsq := rb05a_euc4_sub_norm_sq u w u' 0
        rw [sub_zero] at hsq
        have hdu' : ‖u - u'‖ < η₂ / 2 := by simpa [dist_eq_norm] using hdu
        have hw' : ‖w‖ ≤ η₂ / 4 := hw
        nlinarith [norm_nonneg (euc2ProdToEuc4 (u, w) - euc2ProdToEuc4 (u', 0)), norm_nonneg (u - u'), norm_nonneg w]
      have hUbig2_Wa : ∀ v ∈ U_big2, euc2ProdToEuc4 (v, 0) ∈ W_a := fun v hv =>
        (hη₁_sub (Metric.thickening_mono (by linarith) Γ hv)).2
      let L_s : Set M := L.disc.extMap ''
        {z : Euc4 | z ∈ W_a ∧ (euc4ToEuc2Prod z).1 ∈ U_arc ∧ ‖(euc4ToEuc2Prod z).2‖ < r_out}
      let Q_s : Set M := L.disc.extMap '' {z : Euc4 | z ∈ W_a ∧ (euc4ToEuc2Prod z).2 = 0}
      let K_step : Set M := L.disc.extMap '' (euc2ProdToEuc4 '' (K_arc2 ×ˢ closedBall (0 : Euc2) r_out))
      have hKstep_cpt : IsCompact K_step :=
        ((hKarc2_cpt.prod (isCompact_closedBall 0 r_out)).image euc2ProdToEuc4CLM.continuous).image
          L.disc.contMDiff_extMap.continuous
      have hKstep_Ωw : K_step ⊆ Ω_work := by
        rintro _ ⟨_, ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩, rfl⟩
        exact (hBox_Wa u hu w (mem_closedBall_zero_iff.mp hw)).1.2
      have hLs_Kstep : L_s ⊆ K_step := by
        rintro _ ⟨z, ⟨_, hu, hw⟩, rfl⟩
        exact ⟨z, ⟨euc4ToEuc2Prod z, ⟨Metric.thickening_subset_cthickening _ _ hu,
          mem_closedBall_zero_iff.mpr hw.le⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩, rfl⟩
      have hTQ : T_big ∩ L_s ⊆ Q_s := by
        rintro y ⟨⟨v, hvR, rfl⟩, z, ⟨_, hu, hw⟩, hzEq⟩
        have hvU : v ∈ U_big2 := by
          by_contra hvNot
          have hnot := (hBox_Wa (euc4ToEuc2Prod z).1 (Metric.thickening_subset_cthickening _ _ hu)
            (euc4ToEuc2Prod z).2 hw.le).2
          rw [euc2ProdToEuc4_euc4ToEuc2Prod, hzEq] at hnot
          exact hnot ⟨v, ⟨hvR, hvNot⟩, rfl⟩
        exact ⟨euc2ProdToEuc4 (v, 0), ⟨hUbig2_Wa v hvU, by simp [euc4ToEuc2Prod_euc2ProdToEuc4]⟩, rfl⟩
      have hAone : range C_c.disc.core ∩ L_s ∩ Q_s ⊆ {L.disc.extMap (euc2ProdToEuc4 (γ 0, 0))} := by
        rintro y ⟨⟨hyC, z₁, ⟨hz₁W, hu₁, _⟩, rfl⟩, z₂, ⟨hz₂W, hv₂⟩, hEq⟩
        have hz_eq : z₁ = z₂ :=
          (hleft_arc z₁ hz₁W.1).symm.trans ((congrArg inv_arc hEq.symm).trans (hleft_arc z₂ hz₂W.1))
        subst hz_eq
        have hu₁_ok := hKarc2_U2 (Metric.thickening_subset_cthickening _ _ hu₁)
        have hz₁_eq : z₁ = euc2ProdToEuc4 ((euc4ToEuc2Prod z₁).1, 0) := by
          rw [← hv₂, euc2ProdToEuc4_euc4ToEuc2Prod]
        have hu₁_H : (euc4ToEuc2Prod z₁).1 ∈ H_big_pre :=
          ⟨ball_subset_closedBall hu₁_ok.1.1, by dsimp [Q_L]; rw [← hz₁_eq]; exact hyC⟩
        have hu₁_eq : (euc4ToEuc2Prod z₁).1 = u₀ := by
          by_contra hne; exact hu₁_ok.1.2 (Or.inr ⟨hu₁_H, hne⟩)
        rw [mem_singleton_iff, hz₁_eq, hu₁_eq, hγ0]
      have hq_notMid : L.disc.extMap (euc2ProdToEuc4 (γ 1, 0)) ∉ T_mid := by
        rw [hγ1]; rintro ⟨v, hvMid, hvEq⟩
        have huv := hNoCol_of_notDP u₁ (ball_subset_closedBall (mem_ball_zero_iff.mpr hu₁_lt))
          (fun hdp => hu₁_notF (Or.inl hdp)) v (closedBall_subset_closedBall hRmid_lt.le hvMid) hvEq.symm
        linarith [mem_closedBall_zero_iff.mp (huv ▸ hvMid)]
      obtain ⟨Φ_s, hΦs_out, _, hInter_mid, hInter_big⟩ :=
        routeB_singleCrossing_pushDown_preserve_Q hWa_o hFWa_o
          (L.disc.contMDiff_extMap.contMDiffOn) (hinv_cd.mono (image_mono inter_subset_left))
          (fun z hz => hleft_arc z hz.1) (fun y hy => hright_arc y (image_mono inter_subset_left hy))
          hγ_cd hγ_inj hγ_imm (half_pos hrout0) (half_lt_self hrout0)
          (fun t ht w hw => (hBox_Wa (γ t) (Metric.self_subset_cthickening (δ := η_arc) (E := Γ) ⟨t, ht, rfl⟩) w hw).1)
          hUarc_o hΓ_Uarc (range C_c.disc.core) T_mid T_big
          (by rw [hγ0]; exact ⟨(show L.disc.extMap (euc2ProdToEuc4 (u₀, 0)) = p₀ from hu₀_eq).symm ▸ hp₀_C, u₀, hu₀_mid, rfl⟩)
          hTmid_sub_Tbig hTQ hAone hq_notMid
      have hΦs_outK : ∀ x ∉ K_step, Φ_s x = x := fun x hx => hΦs_out x fun hxL => hx (hLs_Kstep hxL)
      obtain ⟨C_next, hFr_n, _, hCo_n, hCopt_n, hG_n, hsi_n, hgm_n⟩ :=
        rb05a_apply_compact_diffeo orient C_c hGc hKstep_cpt hKstep_Ωw hΩw_obs hΩw_bdy Φ_s hΦs_outK
      have hKp_n : Disjoint (range C_next.disc.core) K_prot := by
        rw [hCo_n]; exact rb05a_diffeo_disj_fixed hKp_c fun x hx => hΦs_outK x fun hxK => (hKstep_Ωw hxK).2 hx
      have hPdp_n : Disjoint (range C_next.disc.core) P_dp := by
        rw [hCo_n]; refine rb05a_diffeo_disj_fixed hPdp_c fun x hx => hΦs_out x ?_
        rintro ⟨z, ⟨hzW, hu, hw⟩, rfl⟩
        have hnot := (hBox_Wa (euc4ToEuc2Prod z).1 (Metric.thickening_subset_cthickening _ _ hu)
          (euc4ToEuc2Prod z).2 hw.le).2
        have hmem_Tbig : L.disc.extMap z ∈ T_big := by
          rcases hPdp_sub hx with ⟨v, hv⟩
          exact ⟨v.1, mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp v.2).trans (by dsimp [R_big]; linarith)),
            (discCoreMap4D_eq_core L.disc v).trans hv⟩
        obtain ⟨z₂, ⟨hz₂W, hv₂⟩, hzEq⟩ := hTQ ⟨hmem_Tbig, z, ⟨hzW, hu, hw⟩, rfl⟩
        have hzeq : z = z₂ :=
          (hleft_arc z hzW.1).symm.trans ((congrArg inv_arc hzEq.symm).trans (hleft_arc z₂ hz₂W.1))
        subst hzeq
        have hu_ok := hKarc2_U2 (Metric.thickening_subset_cthickening _ _ hu)
        rcases hx with ⟨_, ⟨⟨u_dp, w_dp⟩, ⟨hdp, hw_dp⟩, rfl⟩, hdpEq⟩
        have hw0 : w_dp = 0 := hw_dp; subst hw0
        have hu_dpR : u_dp ∈ closedBall (0 : Euc2) R_big := by
          rcases hdp with ⟨hu_d, _, _, _⟩
          exact closedBall_subset_closedBall (by dsimp [R_big]; linarith) hu_d
        have heq_u : (euc4ToEuc2Prod z).1 = u_dp :=
          hNoCol_of_notDP (euc4ToEuc2Prod z).1 (ball_subset_closedBall hu_ok.1.1)
            (fun hd => hu_ok.1.2 (Or.inl hd)) u_dp hu_dpR
            (by
              have hz_eq' : euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0) = z := by
                rw [← hv₂, euc2ProdToEuc4_euc4ToEuc2Prod]
              rw [hz_eq']; exact hdpEq.symm)
        exact hu_ok.1.2 (Or.inl (heq_u ▸ hdp))
      have hBig_n : (range C_next.disc.core ∩ T_big).Finite := by
        rw [hCo_n]; exact (hBig_fin.insert _).subset hInter_big
      have hcard_n : (range C_next.disc.core ∩ T_mid).ncard ≤ n := by
        rw [hCo_n, hInter_mid, hγ0]
        have hmem_p : L.disc.extMap (euc2ProdToEuc4 (u₀, 0)) ∈ range C_c.disc.core ∩ T_mid :=
          ⟨(show L.disc.extMap (euc2ProdToEuc4 (u₀, 0)) = p₀ from hu₀_eq).symm ▸ hp₀_C, u₀, hu₀_mid, rfl⟩
        have hlt := Set.ncard_sdiff_singleton_lt_of_mem hmem_p hMid_fin
        omega
      obtain ⟨K_r, Φ_r, C_r, hKr_cpt, hKr_sub, hΦr_out, hFr_r, hCo_r, hCopt_r, hG_r, hsi_r, hgm_r, hKp_r, hMid_r⟩ :=
        ih C_next hG_n hKp_n hPdp_n hBig_n hcard_n
      refine ⟨K_step ∪ K_r, Φ_s.trans Φ_r, C_r, hKstep_cpt.union hKr_cpt, union_subset hKstep_Ωw hKr_sub,
        fun x hx => by
          have h1 : x ∉ K_step := fun h => hx (Or.inl h)
          have h2 : x ∉ K_r := fun h => hx (Or.inr h)
          change Φ_r (Φ_s x) = x; rw [hΦs_outK x h1, hΦr_out x h2],
        by rw [hFr_r, hFr_n]; ext y; simp [SmoothDiffeo4D.trans],
        by rw [hCo_r, hCo_n]; ext y; simp [SmoothDiffeo4D.trans],
        fun u => by rw [hCopt_r, hCopt_n]; rfl,
        hG_r, hsi_r.trans hsi_n, hgm_r.trans hgm_n, hKp_r, hMid_r⟩
  obtain ⟨K₃, Φ₃, C₃, hK₃_cpt, hK₃_sub, hΦ₃_out, hFr₃, hCo₃, hCopt₃, hG₃, hsi₃, hgm₃, hKp₃, hC₃_disj_Tmid⟩ :=
    hElim (range C₂.disc.core ∩ T_mid).ncard C₂ hG₂ hC₂_disj_Kp hC₂_disj_Pdp hTbig_C₂_fin le_rfl
  have hC₃_disj_Lcore : Disjoint (range C₃.disc.core) (range L.disc.core) :=
    hC₃_disj_Tmid.mono_right hLcore_sub_Tmid
  -- Step 4: Radial normal expulsion out of the embedded collar `L.disc.framing '' {r_L ≤ ‖p.1‖}`!
  let K_col4 : Set Euc4 :=
    {z : Euc4 | r_L - δ' / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + δ' / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + δ' / 2}
  have hKcol4_cpt : IsCompact K_col4 := by
    have hcl : IsClosed K_col4 :=
      (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const))
    refine (isCompact_closedBall (0 : Euc4) 3).of_isClosed_subset hcl fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    have hsq := rb05a_euc4_norm_sq z
    nlinarith [hz.2.1, hz.2.2, hδ'_small, norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2]
  have hKcol4_sub_B : K_col4 ⊆ B_col := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩
  let U_col_in : Set Euc4 :=
    {z : Euc4 | r_L - 2 * δ' < ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ < 1 + 2 * δ' ∧ ‖(euc4ToEuc2Prod z).2‖ < 1 + 2 * δ'}
  have hUcol_o : IsOpen U_col_in :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hKcol4_Ucol : K_col4 ⊆ U_col_in := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hUcol_bij : ∀ z ∈ U_col_in, Function.Bijective (fderiv ℝ (chartAt Euc4 (L.disc.extMap z) ∘ L.disc.extMap) z) :=
    fun z hz => hCol_bij z (by linarith [hz.1]) (by linarith [hz.2.1]) (by linarith [hz.2.2])
  obtain ⟨W_col, inv_col, hWcol_o, hKcol4_W, hWcol_U, _, hFWcol_o, hinv_col_cd, hleft_col, hright_col⟩ :=
    exists_open_diffeo_of_compact_injOn hUcol_o hKcol4_cpt hKcol4_Ucol
      L.disc.contMDiff_extMap.contMDiffOn hUcol_bij (hBcol_inj.mono hKcol4_sub_B)
  -- Since `range C₃.disc.core` is compact and disjoint from `T_mid ⊇ L.disc.extMap '' ({r_L - δ'/2 ≤ ‖u‖ ≤ 1 + δ'/2} × {0})`,
  -- find `ε_r ∈ (0, 1)` so `range C₃.disc.core` avoids `L.disc.extMap '' ({r_L - δ'/2 ≤ ‖u‖ ≤ 1 + δ'/2} × closedBall 0 ε_r)`!
  let K_core_ann : Set Euc4 :=
    euc2ProdToEuc4 '' ({u : Euc2 | r_L - δ' / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 1 + δ' / 2} ×ˢ {(0 : Euc2)})
  have hKca_cpt : IsCompact K_core_ann :=
    (((isCompact_closedBall (0 : Euc2) (1 + δ' / 2)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun _ hu => mem_closedBall_zero_iff.mpr hu.2)).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hC₃_cpt : IsCompact (range C₃.disc.core) := isCompact_range C₃.disc.core.continuous
  have hKca_pre : K_core_ann ⊆ L.disc.extMap ⁻¹' (range C₃.disc.core)ᶜ := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩ hmem
    have hw0 : w = 0 := hw; subst hw0
    exact disjoint_left.mp hC₃_disj_Tmid hmem ⟨u, mem_closedBall_zero_iff.mpr hu.2, rfl⟩
  obtain ⟨η_e, hηe0, hηe_sub⟩ :=
    hKca_cpt.exists_thickening_subset_open (hC₃_cpt.isClosed.isOpen_compl.preimage L.disc.contMDiff_extMap.continuous) hKca_pre
  let ε_r : ℝ := min (1 / 2) (η_e / 2)
  have hεr0 : 0 < ε_r := lt_min (by norm_num) (by positivity)
  have hεr_lt1 : ε_r < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hεr_lt_η : ε_r < η_e := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hηe0)
  obtain ⟨χ, hχ_cd, hχ_bnd, hχ_one, hχ_zero⟩ :=
    rb05a_smooth_annulus_cutoff (a := r_L - δ' / 2) (b := r_L) (c := 1) (d := 1 + δ' / 2)
      (by linarith) (by linarith) hrL_lt1 (by linarith)
  have hχ_supp : ∀ z : Euc4, χ (euc4ToEuc2Prod z).1 ≠ 0 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + δ' / 2 → z ∈ K_col4 :=
    fun z hne hv => by
      have hlo : r_L - δ' / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ := by
        by_contra h; push Not at h; exact hne (hχ_zero _ (Or.inl h.le))
      have hhi : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + δ' / 2 := by
        by_contra h; push Not at h; exact hne (hχ_zero _ (Or.inr h.le))
      exact ⟨hlo, hhi, hv⟩
  obtain ⟨Φ₄, hΦ₄_out, hΦ₄_fix, hΦ₄_exp, _⟩ :=
    p1bStep3_exists_radialExpel_euc4 hWcol_o hKcol4_cpt hKcol4_W hFWcol_o
      L.disc.contMDiff_extMap.contMDiffOn hinv_col_cd hleft_col hright_col
      hεr0 hεr_lt1 (by linarith : (1 : ℝ) < 1 + δ' / 2) hχ_cd hχ_bnd hχ_supp
  let K₄ : Set M := L.disc.extMap '' K_col4
  have hK₄_cpt : IsCompact K₄ := hKcol4_cpt.image L.disc.contMDiff_extMap.continuous
  have hK₄_Ωw : K₄ ⊆ Ω_work := (image_mono hKcol4_sub_B).trans hBcol_Ωw
  obtain ⟨C₄, hFr₄, _, hCo₄, hCopt₄, hG₄, hsi₄, hgm₄⟩ :=
    rb05a_apply_compact_diffeo orient C₃ hG₃ hK₄_cpt hK₄_Ωw hΩw_obs hΩw_bdy Φ₄ hΦ₄_out
  have hKp₄ : Disjoint (range C₄.disc.core) K_prot := by
    rw [hCo₄]; exact rb05a_diffeo_disj_fixed hKp₃ fun x hx => hΦ₄_out x fun hxK => (hK₄_Ωw hxK).2 hx
  have hC₄_disj_Lcore : Disjoint (range C₄.disc.core) (range L.disc.core) := by
    rw [hCo₄]; refine rb05a_diffeo_disj_fixed hC₃_disj_Lcore ?_
    rintro _ ⟨u, rfl⟩
    by_cases hu : r_L - δ' / 2 ≤ ‖(u : Euc2)‖
    · have hz_in : euc2ProdToEuc4 (u.1, 0) ∈ K_col4 :=
        ⟨by simp [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith,
         by simp [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [mem_closedBall_zero_iff.mp u.2],
         by simp [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith⟩
      rw [← discCoreMap4D_eq_core]
      exact hΦ₄_fix (euc2ProdToEuc4 (u.1, 0)) (hKcol4_W hz_in) (Or.inr (Or.inl (by simp; positivity)))
    · push Not at hu
      refine hΦ₄_out _ fun hmem => ?_
      rcases hmem with ⟨z, hzK, hzEq⟩
      have hzu : L.disc.extMap z = L.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
        hzEq.trans (discCoreMap4D_eq_core L.disc u).symm
      by_cases huL : ‖(u : Euc2)‖ < r_L - δ_L
      · exact disjoint_left.mp hBcol_disj_in ⟨z, hKcol4_sub_B hzK, hzu⟩
          ⟨u, huL, (discCoreMap4D_eq_core L.disc u).symm⟩
      · push Not at huL
        have he := hCol_inj
          ⟨by linarith [hzK.1], by linarith [hzK.2.1], by linarith [hzK.2.2]⟩
          ⟨by simp; linarith, by simp; linarith [mem_closedBall_zero_iff.mp u.2], by simp; linarith⟩ hzu
        have h1 := congrArg (fun w => ‖(euc4ToEuc2Prod w).1‖) he
        simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at h1
        linarith [hzK.1]
  have hC₄_disj_Lcol : Disjoint (range C₄.disc.core)
      (L.disc.framing '' {p : StandardHandle | r_L ≤ ‖(p.1 : Euc2)‖}) := by
    rw [hCo₄, disjoint_left]; rintro _ ⟨y, hyC, hΦy⟩ ⟨p, hp_ge, hpEq⟩
    have hp_ge' : r_L ≤ ‖(p.1 : Euc2)‖ := hp_ge
    have hzK : handleToEuc4 p ∈ K_col4 :=
      ⟨by simp [handleToEuc4]; linarith,
       by simp [handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p.1.2],
       by simp [handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p.2.2]⟩
    have hΦeq : Φ₄ y = L.disc.extMap (handleToEuc4 p) := hΦy.trans (hpEq.symm.trans (L.disc.extMap_eq p).symm)
    obtain ⟨v₀, _, hv₀_lt, hy_eq⟩ := hΦ₄_exp y (handleToEuc4 p) (hKcol4_W hzK)
      (hχ_one _ (by simp [handleToEuc4]; exact hp_ge') (by simp [handleToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2))
      (by simp [handleToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2) hΦeq
    have hdist : dist (euc2ProdToEuc4 ((euc4ToEuc2Prod (handleToEuc4 p)).1, v₀))
        (euc2ProdToEuc4 ((euc4ToEuc2Prod (handleToEuc4 p)).1, 0)) < η_e := by
      rw [dist_eq_norm]
      have hsq := rb05a_euc4_sub_norm_sq (euc4ToEuc2Prod (handleToEuc4 p)).1 v₀
        (euc4ToEuc2Prod (handleToEuc4 p)).1 0
      rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add, sub_zero] at hsq
      have hle : ‖euc2ProdToEuc4 ((euc4ToEuc2Prod (handleToEuc4 p)).1, v₀) -
          euc2ProdToEuc4 ((euc4ToEuc2Prod (handleToEuc4 p)).1, 0)‖ = ‖v₀‖ := by
        nlinarith [norm_nonneg (euc2ProdToEuc4 ((euc4ToEuc2Prod (handleToEuc4 p)).1, v₀) -
          euc2ProdToEuc4 ((euc4ToEuc2Prod (handleToEuc4 p)).1, 0)), norm_nonneg v₀]
      rw [hle]; exact hv₀_lt.trans hεr_lt_η
    have hnotC := hηe_sub (Metric.mem_thickening_iff.mpr
      ⟨euc2ProdToEuc4 ((euc4ToEuc2Prod (handleToEuc4 p)).1, 0),
       ⟨((euc4ToEuc2Prod (handleToEuc4 p)).1, 0),
        ⟨⟨by simp [handleToEuc4]; linarith,
          by simp [handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p.1.2]⟩, rfl⟩, rfl⟩,
       hdist⟩)
    exact hnotC (hy_eq ▸ hyC)
  let K_tot : Set M := K₁ ∪ K₂ ∪ K₃ ∪ K₄
  let Φ_tot : SmoothDiffeo4D M := ((Φ₁.trans Φ₂).trans Φ₃).trans Φ₄
  have hKtot_sub : K_tot ⊆ Ω_work :=
    union_subset (union_subset (union_subset hK₁_sub (hK₂_sub.trans sdiff_subset)) hK₃_sub) hK₄_Ωw
  have hΦtot_out : ∀ x ∉ K_tot, Φ_tot x = x := fun x hx => by
    have h1 : x ∉ K₁ := fun h => hx (Or.inl (Or.inl (Or.inl h)))
    have h2 : x ∉ K₂ := fun h => hx (Or.inl (Or.inl (Or.inr h)))
    have h3 : x ∉ K₃ := fun h => hx (Or.inl (Or.inr h))
    have h4 : x ∉ K₄ := fun h => hx (Or.inr h)
    change Φ₄ (Φ₃ (Φ₂ (Φ₁ x))) = x
    rw [hΦ₁_out x h1, hΦ₂_out x h2, hΦ₃_out x h3, hΦ₄_out x h4]
  have hFr_tot : range C₄.disc.framing = Φ_tot '' range C.disc.framing := by
    rw [hFr₄, hFr₃, hFr₂, hFr₁]; ext y; simp [Φ_tot, SmoothDiffeo4D.trans]
  refine ⟨K_tot, Φ_tot, C₄, ((hK₁_cpt.union hK₂_cpt).union hK₃_cpt).union hK₄_cpt, hKtot_sub,
    hΦtot_out, hFr_tot, ?_,
    by rw [hCo₄, hCo₃, hCo₂, hCo₁]; ext y; simp [Φ_tot, SmoothDiffeo4D.trans],
    fun u => by rw [hCopt₄, hCopt₃, hCopt₂, hCopt₁]; rfl,
    hG₄, hsi₄.trans (hsi₃.trans (hsi₂.trans hsi₁)), hgm₄.trans (hgm₃.trans (hgm₂.trans hgm₁)),
    hKp₄, Disjoint.union_right hC₄_disj_Lcore hC₄_disj_Lcol⟩
  rw [hFr_tot]; rintro _ ⟨y, hy, rfl⟩
  by_cases hyK : y ∈ K_tot
  · right; by_contra hnot; exact hnot ((Φ_tot.injective (hΦtot_out _ hnot)).symm ▸ hyK)
  · left; rw [hΦtot_out y hyK]; exact hy

/-! ## Section 3 — Clear All Leaf Caps of a Height-2 Grope `P1BStep3OutletHeight2Grope` -/

set_option maxHeartbeats 2400000 in
/-- **All Leaf Caps of a Height-2 Grope (`routeB_clear_height2Grope_all_leafCaps`)**:
Clears ANY generic `C : SmoothCap4D b_C` off ALL leaf-cap cores and embedded outer collars
`(⋃ i, range (gropeLeafCap G.grope i).disc.core) ∪ (⋃ i, (gropeLeafCap G.grope i).disc.framing '' {r_L i ≤ ‖p.1‖})`
of `G : P1BStep3OutletHeight2Grope`, using `p1bStep3_gropeLeafCollarRadius` and `G.leaf_pw`, via one
compactly supported ambient diffeomorphism inside `Ω_G \ K_prot`! -/
theorem routeB_clear_height2Grope_all_leafCaps
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {g : FramedCircle} {ψ : complexTwoSpace → M}
    (G : P1BStep3OutletHeight2Grope orient K_obs g ψ)
    (r_L δ_L : GropeLeafCapIndex G.grope → ℝ)
    (hrL_lo : ∀ i, 1 / 2 < r_L i) (hrL_lt1 : ∀ i, r_L i < 1)
    (hδL_pos : ∀ i, 0 < δ_L i) (hδL_small : ∀ i, 2 * δ_L i < r_L i - 1 / 2)
    (hCol_bij : ∀ i (z : Euc4), r_L i - 2 * δ_L i ≤ ‖(euc4ToEuc2Prod z).1‖ →
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 2 * δ_L i → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * δ_L i →
      Function.Bijective (fderiv ℝ (chartAt Euc4 ((gropeLeafCap G.grope i).disc.extMap z) ∘
        (gropeLeafCap G.grope i).disc.extMap) z))
    (hCol_inj : ∀ i, InjOn (gropeLeafCap G.grope i).disc.extMap
      {z : Euc4 | r_L i - 2 * δ_L i ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 2 * δ_L i ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * δ_L i})
    (hCol_disj_in : ∀ i, Disjoint
      ((gropeLeafCap G.grope i).disc.extMap '' {z : Euc4 | r_L i - δ_L i ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + δ_L i ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + δ_L i})
      ((gropeLeafCap G.grope i).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < r_L i - δ_L i}))
    {b_C : FramedDiskBoundary M K_obs} (C : SmoothCap4D b_C)
    (hGen : P1BStep2GenericCap orient C)
    {Ω_G K_prot : Set M}
    (hΩ_open : IsOpen Ω_G) (hΩ_obs : Disjoint Ω_G K_obs) (hΩ_bdy : Disjoint Ω_G (range b_C.map))
    (hG_sub_Ω : G.grope.carrier ⊆ Ω_G)
    (hKprot_cl : IsClosed K_prot) (hKprot_disj_caps : Disjoint K_prot G.grope.capsCarrier)
    (hC_disj_Kprot : Disjoint (range C.disc.core) K_prot) :
    ∃ (K_supp : Set M) (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b_C),
      IsCompact K_supp ∧ K_supp ⊆ Ω_G \ K_prot ∧
      (∀ x ∉ K_supp, Φ x = x) ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ K_supp ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      P1BStep2GenericCap orient C' ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Disjoint (range C'.disc.core) K_prot ∧
      Disjoint (range C'.disc.core)
        ((⋃ i : GropeLeafCapIndex G.grope, range (gropeLeafCap G.grope i).disc.core) ∪
         (⋃ i : GropeLeafCapIndex G.grope,
            (gropeLeafCap G.grope i).disc.framing '' {p : StandardHandle | r_L i ≤ ‖(p.1 : Euc2)‖})) := by
  classical
  let _ : Finite (GropeLeafCapIndex G.grope) := p1bStep3_gropeLeafCapIndex_finite G.grope
  let _ : Fintype (GropeLeafCapIndex G.grope) := Fintype.ofFinite _
  let leafSet (i : GropeLeafCapIndex G.grope) : Set M :=
    range (gropeLeafCap G.grope i).disc.core ∪
      (gropeLeafCap G.grope i).disc.framing '' {p : StandardHandle | r_L i ≤ ‖(p.1 : Euc2)‖}
  have hLeaf_cpt (i : GropeLeafCapIndex G.grope) : IsCompact (leafSet i) := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
    have : CompactSpace StandardHandle := inferInstance
    exact (isCompact_range (gropeLeafCap G.grope i).disc.core.continuous).union
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
        (gropeLeafCap G.grope i).disc.framing.continuous)
  have hLeaf_sub_fr (i : GropeLeafCapIndex G.grope) : leafSet i ⊆ range (gropeLeafCap G.grope i).disc.framing :=
    union_subset (fun _ ⟨u, hu⟩ => ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu⟩) (image_subset_range _ _)
  have hInd : ∀ s : Finset (GropeLeafCapIndex G.grope),
      ∃ (K_s : Set M) (Φ_s : SmoothDiffeo4D M) (C_s : SmoothCap4D b_C),
        IsCompact K_s ∧ K_s ⊆ Ω_G \ K_prot ∧ (∀ x ∉ K_s, Φ_s x = x) ∧
        range C_s.disc.framing = Φ_s '' range C.disc.framing ∧
        range C_s.disc.framing ⊆ range C.disc.framing ∪ K_s ∧
        range C_s.disc.core = Φ_s '' range C.disc.core ∧
        (∀ u : Euc2, discCoreMap4D C_s.disc u = Φ_s (discCoreMap4D C.disc u)) ∧
        P1BStep2GenericCap orient C_s ∧
        discSelfInterSignSum orient C_s.disc = discSelfInterSignSum orient C.disc ∧
        ((C_s.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        Disjoint (range C_s.disc.core) (K_prot ∪ ⋃ i ∈ s, leafSet i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨∅, SmoothDiffeo4D.refl M, C, isCompact_empty, empty_subset _, fun _ _ => rfl,
        by simp [SmoothDiffeo4D.refl], by simp, by simp [SmoothDiffeo4D.refl], fun _ => rfl, hGen, rfl, EventuallyEq.rfl, ?_⟩
      simpa using hC_disj_Kprot
    | @insert i₀ s hi₀ ih =>
      obtain ⟨K_s, Φ_s, C_s, hKs_cpt, hKs_sub, hΦs_out, hFr_s, _, hCo_s, hCopt_s, hG_s, hsi_s, hgm_s, hDisj_s⟩ := ih
      let K_p : Set M := K_prot ∪ ⋃ i ∈ s, leafSet i
      have hKp_cl : IsClosed K_p :=
        hKprot_cl.union (isClosed_biUnion_finset fun i _ => (hLeaf_cpt i).isClosed)
      have hKp_disj_L : Disjoint K_p (range (gropeLeafCap G.grope i₀).disc.framing) := by
        refine Disjoint.union_left (hKprot_disj_caps.mono_right (p1bStep3_gropeLeafCap_range_subset_caps G.grope i₀)) ?_
        refine disjoint_iUnion₂_left.mpr fun i hi => ?_
        have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
        exact (G.leaf_pw hne).mono_left (hLeaf_sub_fr i)
      have hL_sub_Ω : range (gropeLeafCap G.grope i₀).disc.framing ⊆ Ω_G :=
        ((p1bStep3_gropeLeafCap_range_subset_caps G.grope i₀).trans subset_union_right).trans hG_sub_Ω
      obtain ⟨K_i, Φ_i, C_i, hKi_cpt, hKi_sub, hΦi_out, hFr_i, _, hCo_i, hCopt_i, hG_i, hsi_i, hgm_i, hKp_i, hLeaf_i⟩ :=
        routeB_clear_single_leafCap_core_and_collar orient (gropeLeafCap G.grope i₀) (G.leaf_fin i₀)
          (hrL_lo i₀) (hrL_lt1 i₀) (hδL_pos i₀) (hδL_small i₀)
          (hCol_bij i₀) (hCol_inj i₀) (hCol_disj_in i₀)
          C_s hG_s hΩ_open hΩ_obs hΩ_bdy hL_sub_Ω hKp_cl hKp_disj_L hDisj_s
      let K_n : Set M := K_s ∪ K_i
      let Φ_n : SmoothDiffeo4D M := Φ_s.trans Φ_i
      have hKn_sub : K_n ⊆ Ω_G \ K_prot :=
        union_subset hKs_sub (hKi_sub.trans (sdiff_subset_sdiff_right subset_union_left))
      have hΦn_out : ∀ x ∉ K_n, Φ_n x = x := fun x hx => by
        change Φ_i (Φ_s x) = x
        rw [hΦs_out x fun h => hx (Or.inl h), hΦi_out x fun h => hx (Or.inr h)]
      have hFr_n : range C_i.disc.framing = Φ_n '' range C.disc.framing := by
        rw [hFr_i, hFr_s]; ext y; simp [Φ_n, SmoothDiffeo4D.trans]
      refine ⟨K_n, Φ_n, C_i, hKs_cpt.union hKi_cpt, hKn_sub, hΦn_out, hFr_n, ?_,
        by rw [hCo_i, hCo_s]; ext y; simp [Φ_n, SmoothDiffeo4D.trans],
        fun u => by rw [hCopt_i, hCopt_s]; rfl,
        hG_i, hsi_i.trans hsi_s, hgm_i.trans hgm_s, ?_⟩
      · rw [hFr_n]; rintro _ ⟨y, hy, rfl⟩
        by_cases hyK : y ∈ K_n
        · right; by_contra hnot; exact hnot ((Φ_n.injective (hΦn_out _ hnot)).symm ▸ hyK)
        · left; rw [hΦn_out y hyK]; exact hy
      · rw [disjoint_left]; intro y hyC hyU
        rcases hyU with hyK | hyS
        · exact disjoint_left.mp hKp_i hyC (Or.inl hyK)
        · rcases mem_iUnion₂.mp hyS with ⟨i, hi, hyi⟩
          rcases Finset.mem_insert.mp hi with rfl | his
          · exact disjoint_left.mp hLeaf_i hyC hyi
          · exact disjoint_left.mp hKp_i hyC (Or.inr (mem_iUnion₂.mpr ⟨i, his, hyi⟩))
  obtain ⟨K_s, Φ_s, C_s, hKs_cpt, hKs_sub, hΦs_out, hFr_s, hFr_sub, hCo_s, hCopt_s, hG_s, hsi_s, hgm_s, hDisj_s⟩ :=
    hInd Finset.univ
  refine ⟨K_s, Φ_s, C_s, hKs_cpt, hKs_sub, hΦs_out, hFr_s, hFr_sub, hCo_s, hCopt_s, hG_s, hsi_s, hgm_s,
    hDisj_s.mono_right subset_union_left, ?_⟩
  refine hDisj_s.mono_right ?_
  rintro y (hyC | hyCol)
  · rcases mem_iUnion.mp hyC with ⟨i, hyi⟩
    exact Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, Or.inl hyi⟩)
  · rcases mem_iUnion.mp hyCol with ⟨i, hyi⟩
    exact Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, Or.inr hyi⟩)

end RouteBLeafCapClear

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.routeB_singleCrossing_pushDown_preserve_Q
#print axioms Poincare4DModern.Core.routeB_clear_single_leafCap_core_and_collar
#print axioms Poincare4DModern.Core.routeB_clear_height2Grope_all_leafCaps
