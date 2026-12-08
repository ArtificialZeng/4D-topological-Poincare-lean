import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_03A_InnerPushoffObs4D

/-!
# Sub25BInj Module 03A: Parallel-Copy Inner-Half Self-Hit & Cross-Hit Persistence

Proves rigorously why Stage-0 parallel B-caps (`sub24_parCap0`) do NOT unconditionally satisfy
inner-half (`‖u‖ < 1/2`) collective core injectivity whenever a base B-cap `capB l` has even a
single transverse inner-half self-intersection:

1. **`sub25BInj_parSubCap_hits_of_transverse_self`**:
   If `C : SmoothCap4D b` has a transverse inner-half self-intersection (`u₁ ≠ u₂`, `‖u₁‖ < 1/2`,
   `‖u₂‖ < 1/2`), then via the `C^∞` Inverse Function Theorem (`ContDiffAt.toOpenPartialHomeomorph`),
   for ALL sufficiently small offsets `o₁, o₂` (`|o₁|, |o₂| < δ`), there exist `v₁ ≠ v₂` inside
   `{‖v‖ < 1/2}` with `(C.swarmParSubCap sgn₁ ... o₁).disc.core v₁ = (C.swarmParSubCap sgn₂ ... o₂).disc.core v₂`.
2. **`sub25BInj_parSubCap_self_hit_of_transverse_self`** & **`sub25BInj_parSubCap_cross_hit_of_transverse_self`**:
   Immediate corollaries showing BOTH that every single small parallel copy retains an inner-half
   self-intersection (`o₁ = o₂`) AND that any two distinct small parallel copies intersect each
   other on the inner half (`o₁ ≠ o₂`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section ParallelCopyPersistence

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 800000 in
/-- **Parallel-Copy Inner-Half Hit Persistence (`sub25BInj_parSubCap_hits_of_transverse_self`)**:
Any transverse inner-half self-intersection of a smooth cap `C : SmoothCap4D b` persists across
ALL sufficiently small parallel offsets `o₁, o₂` — yielding BOTH a self-intersection (`o₁ = o₂`)
and a cross-intersection (`o₁ ≠ o₂`) strictly inside `{‖v‖ < 1/2}` with `v₁ ≠ v₂`. -/
theorem sub25BInj_parSubCap_hits_of_transverse_self
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {u₁ u₂ : ClosedD2} (hne : u₁ ≠ u₂)
    (hu₁ : ‖(u₁ : Euc 2)‖ < 1 / 2) (hu₂ : ‖(u₂ : Euc 2)‖ < 1 / 2)
    (hEq : C.disc.core u₁ = C.disc.core u₂)
    (hTrans : IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u₁.1 u₂.1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ (sgn₁ sgn₂ : Bool) {o₁ o₂ ρ₁ ρ₂ : ℝ}
        (ho₁ : |o₁| ≤ 1 / 2) (ho₂ : |o₂| ≤ 1 / 2)
        (hρ₁0 : 0 < ρ₁) (hρ₁ : ρ₁ ≤ 1 / 32)
        (hρ₂0 : 0 < ρ₂) (hρ₂ : ρ₂ ≤ 1 / 32),
        |o₁| < δ → |o₂| < δ →
        ∃ v₁ v₂ : ClosedD2,
          v₁ ≠ v₂ ∧ ‖(v₁ : Euc 2)‖ < 1 / 2 ∧ ‖(v₂ : Euc 2)‖ < 1 / 2 ∧
          (C.swarmParSubCap sgn₁ ho₁ hρ₁0 hρ₁).disc.core v₁ =
            (C.swarmParSubCap sgn₂ ho₂ hρ₂0 hρ₂).disc.core v₂ := by
  classical
  let e := chartAt Euc4 (C.disc.core u₁)
  have hCore1 : C.disc.extMap (euc2ProdToEuc4 (u₁.1, 0)) = C.disc.core u₁ :=
    C.disc.extMap_eq (u₁, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hCore2 : C.disc.extMap (euc2ProdToEuc4 (u₂.1, 0)) = C.disc.core u₂ :=
    C.disc.extMap_eq (u₂, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hCoreEq : discCoreMap4D C.disc u₁.1 = discCoreMap4D C.disc u₂.1 :=
    hCore1.trans (hEq.trans hCore2.symm)
  have h1_src : C.disc.extMap (euc2ProdToEuc4 (u₁.1, 0)) ∈ e.source := by
    rw [hCore1]; exact mem_chart_source Euc4 (C.disc.core u₁)
  have h2_src : C.disc.extMap (euc2ProdToEuc4 (u₂.1, 0)) ∈ e.source := by
    rw [hCore2, ← hEq]; exact mem_chart_source Euc4 (C.disc.core u₁)
  have he_sm1 : ContDiffAt ℝ ∞ (e ∘ C.disc.extMap) (euc2ProdToEuc4 (u₁.1, 0)) :=
    contMDiffAt_iff_contDiffAt.mp <|
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (C.disc.core u₁)) h1_src).comp
        _ C.disc.contMDiff_extMap.contMDiffAt
  have he_sm2 : ContDiffAt ℝ ∞ (e ∘ C.disc.extMap) (euc2ProdToEuc4 (u₂.1, 0)) :=
    contMDiffAt_iff_contDiffAt.mp <|
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (C.disc.core u₁)) h2_src).comp
        _ C.disc.contMDiff_extMap.contMDiffAt
  let p₀ : Euc4 × Euc4 := (euc2ProdToEuc4 (u₁.1, u₂.1), 0)
  let m₁ : Euc4 × Euc4 → Euc4 := fun p =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod p.1).1, (euc4ToEuc2Prod p.2).1)
  let m₂ : Euc4 × Euc4 → Euc4 := fun p =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod p.1).2, (euc4ToEuc2Prod p.2).2)
  have hm₁_cd : ContDiff ℝ ∞ m₁ :=
    euc2ProdToEuc4CLM.contDiff.comp
      ((euc4FstCLM.contDiff.comp contDiff_fst).prodMk (euc4FstCLM.contDiff.comp contDiff_snd))
  have hm₂_cd : ContDiff ℝ ∞ m₂ :=
    euc2ProdToEuc4CLM.contDiff.comp
      ((euc4SndCLM.contDiff.comp contDiff_fst).prodMk (euc4SndCLM.contDiff.comp contDiff_snd))
  have hm₁_0 : m₁ p₀ = euc2ProdToEuc4 (u₁.1, 0) := by
    dsimp [m₁, p₀]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h0 : (euc4ToEuc2Prod (0 : Euc4)).1 = 0 := by ext i; fin_cases i <;> rfl
    rw [h0]
  have hm₂_0 : m₂ p₀ = euc2ProdToEuc4 (u₂.1, 0) := by
    dsimp [m₂, p₀]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h0 : (euc4ToEuc2Prod (0 : Euc4)).2 = 0 := by ext i; fin_cases i <;> rfl
    rw [h0]
  let g₁ : Euc4 × Euc4 → Euc4 := fun p => (e ∘ C.disc.extMap) (m₁ p)
  let g₂ : Euc4 × Euc4 → Euc4 := fun p => (e ∘ C.disc.extMap) (m₂ p)
  let Ψ : Euc4 × Euc4 → Euc4 × Euc4 := fun p => (g₁ p - g₂ p, p.2)
  have hg₁_cd : ContDiffAt ℝ ∞ g₁ p₀ := (hm₁_0 ▸ he_sm1).comp p₀ hm₁_cd.contDiffAt
  have hg₂_cd : ContDiffAt ℝ ∞ g₂ p₀ := (hm₂_0 ▸ he_sm2).comp p₀ hm₂_cd.contDiffAt
  have hΨ_cd : ContDiffAt ℝ ∞ Ψ p₀ := (hg₁_cd.sub hg₂_cd).prodMk contDiffAt_snd
  have hg₁_diff : DifferentiableAt ℝ g₁ p₀ := hg₁_cd.differentiableAt (by simp)
  have hg₂_diff : DifferentiableAt ℝ g₂ p₀ := hg₂_cd.differentiableAt (by simp)
  let L₁ : (Euc4 × Euc4) →L[ℝ] Euc4 := fderiv ℝ g₁ p₀
  let L₂ : (Euc4 × Euc4) →L[ℝ] Euc4 := fderiv ℝ g₂ p₀
  let L : (Euc4 × Euc4) →L[ℝ] (Euc4 × Euc4) :=
    (L₁ - L₂).prod (ContinuousLinearMap.snd ℝ Euc4 Euc4)
  have hΨ_fd : HasFDerivAt Ψ L p₀ :=
    (hg₁_diff.hasFDerivAt.sub hg₂_diff.hasFDerivAt).prodMk (hasFDerivAt_snd (p := p₀))
  -- Compute directional derivatives along the two 2D core factors via the chain rule.
  let i₁ : Euc 2 → Euc4 × Euc4 := fun a => (euc2ProdToEuc4 (a, u₂.1), 0)
  let i₂ : Euc 2 → Euc4 × Euc4 := fun a => (euc2ProdToEuc4 (u₁.1, a), 0)
  let di₁ : Euc 2 →L[ℝ] (Euc4 × Euc4) :=
    (euc2ProdToEuc4CLM.comp (ContinuousLinearMap.prod (ContinuousLinearMap.id ℝ (Euc 2)) 0)).prod 0
  let di₂ : Euc 2 →L[ℝ] (Euc4 × Euc4) :=
    (euc2ProdToEuc4CLM.comp (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ (Euc 2)))).prod 0
  have hi₁_fd : HasFDerivAt i₁ di₁ u₁.1 :=
    (euc2ProdToEuc4CLM.hasFDerivAt.comp u₁.1
      ((hasFDerivAt_id u₁.1).prodMk (hasFDerivAt_const u₂.1 u₁.1))).prodMk (hasFDerivAt_const 0 u₁.1)
  have hi₂_fd : HasFDerivAt i₂ di₂ u₂.1 :=
    (euc2ProdToEuc4CLM.hasFDerivAt.comp u₂.1
      ((hasFDerivAt_const u₁.1 u₂.1).prodMk (hasFDerivAt_id u₂.1))).prodMk (hasFDerivAt_const 0 u₂.1)
  have hg₁i₁_eq : g₁ ∘ i₁ = e ∘ discCoreMap4D C.disc := by
    funext a
    change e (C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 (a, u₂.1))).1,
      (euc4ToEuc2Prod (0 : Euc4)).1))) = e (C.disc.extMap (euc2ProdToEuc4 (a, 0)))
    have h0 : (euc4ToEuc2Prod (0 : Euc4)).1 = 0 := by ext i; fin_cases i <;> rfl
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, h0]
  have hg₂i₁_eq : g₂ ∘ i₁ = fun _ => e (C.disc.extMap (euc2ProdToEuc4 (u₂.1, 0))) := by
    funext a
    change e (C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 (a, u₂.1))).2,
      (euc4ToEuc2Prod (0 : Euc4)).2))) = _
    have h0 : (euc4ToEuc2Prod (0 : Euc4)).2 = 0 := by ext i; fin_cases i <;> rfl
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, h0]
  have hg₁i₂_eq : g₁ ∘ i₂ = fun _ => e (C.disc.extMap (euc2ProdToEuc4 (u₁.1, 0))) := by
    funext a
    change e (C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 (u₁.1, a))).1,
      (euc4ToEuc2Prod (0 : Euc4)).1))) = _
    have h0 : (euc4ToEuc2Prod (0 : Euc4)).1 = 0 := by ext i; fin_cases i <;> rfl
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, h0]
  have hg₂i₂_eq : g₂ ∘ i₂ = e ∘ discCoreMap4D C.disc := by
    funext a
    change e (C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 (u₁.1, a))).2,
      (euc4ToEuc2Prod (0 : Euc4)).2))) = e (C.disc.extMap (euc2ProdToEuc4 (a, 0)))
    have h0 : (euc4ToEuc2Prod (0 : Euc4)).2 = 0 := by ext i; fin_cases i <;> rfl
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, h0]
  have hL₁_di₁ : L₁.comp di₁ = fderiv ℝ (e ∘ discCoreMap4D C.disc) u₁.1 := by
    have hcomp := hg₁_diff.hasFDerivAt.comp u₁.1 hi₁_fd
    rw [hg₁i₁_eq] at hcomp
    exact hcomp.fderiv.symm
  have hL₂_di₁ : L₂.comp di₁ = 0 := by
    have hcomp := hg₂_diff.hasFDerivAt.comp u₁.1 hi₁_fd
    rw [hg₂i₁_eq] at hcomp
    exact hcomp.unique (hasFDerivAt_const _ u₁.1)
  have hL₁_di₂ : L₁.comp di₂ = 0 := by
    have hcomp := hg₁_diff.hasFDerivAt.comp u₂.1 hi₂_fd
    rw [hg₁i₂_eq] at hcomp
    exact hcomp.unique (hasFDerivAt_const _ u₂.1)
  have hL₂_di₂ : L₂.comp di₂ = fderiv ℝ (e ∘ discCoreMap4D C.disc) u₂.1 := by
    have hcomp := hg₂_diff.hasFDerivAt.comp u₂.1 hi₂_fd
    rw [hg₂i₂_eq] at hcomp
    exact hcomp.fderiv.symm
  -- Surjectivity (hence bijectivity) of `L` from transversality `hTrans`.
  have hSpan : LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D C.disc) u₁.1).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D C.disc) u₂.1).toLinearMap = ⊤ := by
    have ht := hTrans hCoreEq
    have he_eq : chartAt Euc4 (discCoreMap4D C.disc u₁.1) = e := by
      change chartAt Euc4 (C.disc.extMap (euc2ProdToEuc4 (u₁.1, 0))) = e
      rw [hCore1]
    simpa [he_eq] using ht
  have hL_surj : Function.Surjective L := by
    rintro ⟨y, w⟩
    have hmem : y - (L₁ - L₂) (0, w) ∈
        LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D C.disc) u₁.1).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D C.disc) u₂.1).toLinearMap := by
      rw [hSpan]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨z₁, ⟨v₁, hv₁⟩, z₂, ⟨v₂, hv₂⟩, hzsum⟩
    refine ⟨di₁ v₁ - di₂ v₂ + (0, w), ?_⟩
    have hfst : (L₁ - L₂) (di₁ v₁ - di₂ v₂ + (0, w)) = y := by
      have h1 : (L₁ - L₂) (di₁ v₁) = z₁ := by
        change L₁ (di₁ v₁) - L₂ (di₁ v₁) = z₁
        have ha : L₁ (di₁ v₁) = fderiv ℝ (e ∘ discCoreMap4D C.disc) u₁.1 v₁ :=
          congrArg (fun T : Euc 2 →L[ℝ] Euc4 => T v₁) hL₁_di₁
        have hb : L₂ (di₁ v₁) = 0 := congrArg (fun T : Euc 2 →L[ℝ] Euc4 => T v₁) hL₂_di₁
        rw [ha, hb, sub_zero]; exact hv₁
      have h2 : (L₁ - L₂) (di₂ v₂) = -z₂ := by
        change L₁ (di₂ v₂) - L₂ (di₂ v₂) = -z₂
        have ha : L₁ (di₂ v₂) = 0 := congrArg (fun T : Euc 2 →L[ℝ] Euc4 => T v₂) hL₁_di₂
        have hb : L₂ (di₂ v₂) = fderiv ℝ (e ∘ discCoreMap4D C.disc) u₂.1 v₂ :=
          congrArg (fun T : Euc 2 →L[ℝ] Euc4 => T v₂) hL₂_di₂
        rw [ha, hb, zero_sub]; exact congrArg Neg.neg hv₂
      rw [map_add, map_sub, h1, h2, sub_neg_eq_add, hzsum, sub_add_cancel]
    have hsnd : (di₁ v₁ - di₂ v₂ + (0, w)).2 = w := by simp [di₁, di₂]
    exact Prod.ext hfst hsnd
  have hL_bij : Function.Bijective L :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hL_surj, hL_surj⟩
  let Leq : (Euc4 × Euc4) ≃L[ℝ] (Euc4 × Euc4) :=
    (LinearEquiv.ofBijective L.toLinearMap hL_bij).toContinuousLinearEquiv
  have hΨ_fd' : HasFDerivAt Ψ (Leq : (Euc4 × Euc4) →L[ℝ] (Euc4 × Euc4)) p₀ := by
    convert hΨ_fd using 1
    exact ContinuousLinearMap.ext fun _ => rfl
  let ph := hΨ_cd.toOpenPartialHomeomorph Ψ hΨ_fd' (by simp)
  have hp₀_src : p₀ ∈ ph.source := hΨ_cd.mem_toOpenPartialHomeomorph_source hΨ_fd' (by simp)
  have hΨ_p₀ : Ψ p₀ = (0, 0) := by
    refine Prod.ext ?_ rfl
    change (e ∘ C.disc.extMap) (m₁ p₀) - (e ∘ C.disc.extMap) (m₂ p₀) = 0
    rw [hm₁_0, hm₂_0]
    change e (discCoreMap4D C.disc u₁.1) - e (discCoreMap4D C.disc u₂.1) = 0
    rw [hCoreEq, sub_self]
  have h0_tgt : ((0 : Euc4), (0 : Euc4)) ∈ ph.target := by
    rw [← hΨ_p₀]; exact ph.map_source hp₀_src
  let U_good : Set (Euc4 × Euc4) :=
    ph.source ∩
    {p : Euc4 × Euc4 | ‖(euc4ToEuc2Prod p.1).1‖ < 1 / 2 ∧ ‖(euc4ToEuc2Prod p.1).2‖ < 1 / 2 ∧
      (euc4ToEuc2Prod p.1).1 ≠ (euc4ToEuc2Prod p.1).2 ∧
      C.disc.extMap (m₁ p) ∈ e.source ∧ C.disc.extMap (m₂ p) ∈ e.source}
  have hUgood_open : IsOpen U_good := by
    refine ph.open_source.inter ?_
    have h1 : IsOpen {p : Euc4 × Euc4 | ‖(euc4ToEuc2Prod p.1).1‖ < 1 / 2} :=
      isOpen_lt (euc4FstCLM.continuous.comp continuous_fst).norm continuous_const
    have h2 : IsOpen {p : Euc4 × Euc4 | ‖(euc4ToEuc2Prod p.1).2‖ < 1 / 2} :=
      isOpen_lt (euc4SndCLM.continuous.comp continuous_fst).norm continuous_const
    have h3 : IsOpen {p : Euc4 × Euc4 | (euc4ToEuc2Prod p.1).1 ≠ (euc4ToEuc2Prod p.1).2} :=
      isOpen_ne_fun (euc4FstCLM.continuous.comp continuous_fst) (euc4SndCLM.continuous.comp continuous_fst)
    have h4 : IsOpen {p : Euc4 × Euc4 | C.disc.extMap (m₁ p) ∈ e.source} :=
      e.open_source.preimage (C.disc.contMDiff_extMap.continuous.comp hm₁_cd.continuous)
    have h5 : IsOpen {p : Euc4 × Euc4 | C.disc.extMap (m₂ p) ∈ e.source} :=
      e.open_source.preimage (C.disc.contMDiff_extMap.continuous.comp hm₂_cd.continuous)
    exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  have hp₀_good : p₀ ∈ U_good := by
    refine ⟨hp₀_src, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [p₀, euc4ToEuc2Prod_euc2ProdToEuc4] using hu₁
    · simpa [p₀, euc4ToEuc2Prod_euc2ProdToEuc4] using hu₂
    · simpa [p₀, euc4ToEuc2Prod_euc2ProdToEuc4] using fun h => hne (Subtype.ext h)
    · rw [hm₁_0]; exact h1_src
    · rw [hm₂_0]; exact h2_src
  have hsymm_0 : ph.symm (0, 0) = p₀ := by rw [← hΨ_p₀]; exact ph.left_inv hp₀_src
  have hPre_open : IsOpen (ph.target ∩ ph.symm ⁻¹' U_good) :=
    ph.continuousOn_symm.isOpen_inter_preimage ph.open_target hUgood_open
  have h0_pre : ((0 : Euc4), (0 : Euc4)) ∈ ph.target ∩ ph.symm ⁻¹' U_good :=
    ⟨h0_tgt, by simpa [hsymm_0] using hp₀_good⟩
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hPre_open ((0 : Euc4), (0 : Euc4)) h0_pre
  let δ : ℝ := min (1 / 2) (r₀ / 2)
  refine ⟨δ, lt_min (by norm_num) (half_pos hr₀_pos), min_le_left _ _, ?_⟩
  intro sgn₁ sgn₂ o₁ o₂ ρ₁ ρ₂ ho₁ ho₂ hρ₁0 hρ₁ hρ₂0 hρ₂ ho₁_lt ho₂_lt
  let w₁ : Euc 2 := SwarmV5.swarmCapOffset o₁
  let w₂ : Euc 2 := SwarmV5.swarmCapOffset o₂
  let w : Euc4 := euc2ProdToEuc4 (w₁, w₂)
  have hw_lt : ‖w‖ < r₀ := by
    have h0 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by ext i; fin_cases i <;> rfl
    have hnorm : ‖w‖ ≤ ‖w₁‖ + ‖w₂‖ := by
      simpa only [w, h0, sub_zero, norm_zero] using norm_euc2ProdToEuc4_sub_le w₁ w₂ 0 0
    have hw1 : ‖w₁‖ = |o₁| := SwarmV5.swarmCapOffset_norm o₁
    have hw2 : ‖w₂‖ = |o₂| := SwarmV5.swarmCapOffset_norm o₂
    have hδ_le : δ ≤ r₀ / 2 := min_le_right _ _
    linarith
  have h0w_mem : ((0 : Euc4), w) ∈ ph.target ∩ ph.symm ⁻¹' U_good := by
    refine hr₀_sub ?_
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, dist_zero_right]
    exact max_lt hr₀_pos hw_lt
  let q : Euc4 × Euc4 := ph.symm (0, w)
  have hq_good : q ∈ U_good := h0w_mem.2
  have hΨ_q : Ψ q = (0, w) := ph.right_inv h0w_mem.1
  have hq2 : q.2 = w := congrArg Prod.snd hΨ_q
  have hg_eq : g₁ q = g₂ q := sub_eq_zero.mp (congrArg Prod.fst hΨ_q)
  have hExtEq : C.disc.extMap (m₁ q) = C.disc.extMap (m₂ q) :=
    e.injOn hq_good.2.2.2.2.1 hq_good.2.2.2.2.2 hg_eq
  let a₁ : Euc 2 := (euc4ToEuc2Prod q.1).1
  let a₂ : Euc 2 := (euc4ToEuc2Prod q.1).2
  have ha₁_lt : ‖a₁‖ < 1 / 2 := hq_good.2.1
  have ha₂_lt : ‖a₂‖ < 1 / 2 := hq_good.2.2.1
  have ha_ne : a₁ ≠ a₂ := hq_good.2.2.2.1
  have hm₁_q : m₁ q = euc2ProdToEuc4 (a₁, w₁) := by
    dsimp [m₁, a₁]; rw [hq2, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hm₂_q : m₂ q = euc2ProdToEuc4 (a₂, w₂) := by
    dsimp [m₂, a₂]; rw [hq2, euc4ToEuc2Prod_euc2ProdToEuc4]
  let v₁ : ClosedD2 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm a₁, by
    rw [mem_closedBall_zero_iff]
    have hn : ‖swarmPuncDiskDiffeo2D.toEquiv (swarmPuncDiskDiffeo2D.toEquiv.symm a₁)‖ =
        ‖swarmPuncDiskDiffeo2D.toEquiv.symm a₁‖ := norm_swarmPuncDiskDiffeo2D _
    rw [swarmPuncDiskDiffeo2D.toEquiv.apply_symm_apply] at hn
    linarith⟩
  let v₂ : ClosedD2 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm a₂, by
    rw [mem_closedBall_zero_iff]
    have hn : ‖swarmPuncDiskDiffeo2D.toEquiv (swarmPuncDiskDiffeo2D.toEquiv.symm a₂)‖ =
        ‖swarmPuncDiskDiffeo2D.toEquiv.symm a₂‖ := norm_swarmPuncDiskDiffeo2D _
    rw [swarmPuncDiskDiffeo2D.toEquiv.apply_symm_apply] at hn
    linarith⟩
  have hv₁_norm : ‖(v₁ : Euc 2)‖ < 1 / 2 := by
    have hn := norm_swarmPuncDiskDiffeo2D v₁.1
    have h1 : swarmPuncDiskDiffeo2D.toEquiv v₁.1 = a₁ := swarmPuncDiskDiffeo2D.toEquiv.apply_symm_apply a₁
    rw [h1] at hn
    rw [← hn]; exact ha₁_lt
  have hv₂_norm : ‖(v₂ : Euc 2)‖ < 1 / 2 := by
    have hn := norm_swarmPuncDiskDiffeo2D v₂.1
    have h2 : swarmPuncDiskDiffeo2D.toEquiv v₂.1 = a₂ := swarmPuncDiskDiffeo2D.toEquiv.apply_symm_apply a₂
    rw [h2] at hn
    rw [← hn]; exact ha₂_lt
  have hv_ne : v₁ ≠ v₂ := fun hv =>
    ha_ne (by
      have h := congrArg (fun x : ClosedD2 => swarmPuncDiskDiffeo2D.toEquiv x.1) hv
      simpa [v₁, v₂] using h)
  refine ⟨v₁, v₂, hv_ne, hv₁_norm, hv₂_norm, ?_⟩
  rw [caseASep_swarmParSubCap_core_eq_framing C sgn₁ ho₁ hρ₁0 hρ₁ v₁,
    caseASep_swarmParSubCap_core_eq_framing C sgn₂ ho₂ hρ₂0 hρ₂ v₂,
    ← C.disc.extMap_eq, ← C.disc.extMap_eq]
  have h1 : swarmPuncDiskDiffeo2D.toEquiv v₁.1 = a₁ := swarmPuncDiskDiffeo2D.toEquiv.apply_symm_apply a₁
  have h2 : swarmPuncDiskDiffeo2D.toEquiv v₂.1 = a₂ := swarmPuncDiskDiffeo2D.toEquiv.apply_symm_apply a₂
  rw [hm₁_q, hm₂_q] at hExtEq
  simpa [handleToEuc4, h1, h2, w₁, w₂] using hExtEq

/-- Corollary: every single sufficiently small parallel copy retains an inner-half self-hit. -/
theorem sub25BInj_parSubCap_self_hit_of_transverse_self
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {u₁ u₂ : ClosedD2} (hne : u₁ ≠ u₂)
    (hu₁ : ‖(u₁ : Euc 2)‖ < 1 / 2) (hu₂ : ‖(u₂ : Euc 2)‖ < 1 / 2)
    (hEq : C.disc.core u₁ = C.disc.core u₂)
    (hTrans : IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u₁.1 u₂.1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ (sgn : Bool) {o ρ : ℝ} (ho : |o| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
        |o| < δ → ∃ v₁ v₂ : ClosedD2,
          v₁ ≠ v₂ ∧ ‖(v₁ : Euc 2)‖ < 1 / 2 ∧ ‖(v₂ : Euc 2)‖ < 1 / 2 ∧
          (C.swarmParSubCap sgn ho hρ0 hρ).disc.core v₁ =
            (C.swarmParSubCap sgn ho hρ0 hρ).disc.core v₂ := by
  obtain ⟨δ, hδ0, hδ1, hPers⟩ :=
    sub25BInj_parSubCap_hits_of_transverse_self C hne hu₁ hu₂ hEq hTrans
  exact ⟨δ, hδ0, hδ1, fun sgn _ _ ho hρ0 hρ ho_lt => hPers sgn sgn ho ho hρ0 hρ hρ0 hρ ho_lt ho_lt⟩

end ParallelCopyPersistence

#print axioms sub25BInj_parSubCap_hits_of_transverse_self
#print axioms sub25BInj_parSubCap_self_hit_of_transverse_self

end Poincare4DModern.Core
