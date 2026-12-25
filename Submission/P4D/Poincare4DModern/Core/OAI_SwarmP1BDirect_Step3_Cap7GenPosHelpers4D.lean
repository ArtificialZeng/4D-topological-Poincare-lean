import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_TorusAndStage6Contract4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09B1_CrossGeneric4D
import Submission.P4D.Poincare4DModern.Core.P1BFAB2_SignSumInvariant4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18PushDownAndTube4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Module 3A: Terminal Disjointness, Thinning & Bad Self-DP Removal

Helper engine for global locally finite `cap7` general position: `p1bStep3_terminalBoundary_pw`,
`p1bStep3_thinDisc_collarShear_eq`, `p1bStep3_collar_of_extMap_eq_norm_ge`, and
`p1bStep3_eliminate_bad_self_dp_extMap`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Terminal Boundary Disjointness & Normal-Thinning Commutation -/

section TerminalDisjointAndThinning

/-- Distinct terminals of any admissible positive-genus 6-level OAI tower have strictly disjoint
boundary circles in `complexTwoSpace`. -/
theorem p1bStep3_terminalBoundary_pw {T : Tower}
    (ha : T.Admissible) (hl : T.HasLevels p1bSixLevelBodyPattern) (hne : AllUncappedNonempty T) :
    Pairwise (fun t₁ t₂ : T.Terminal =>
      Disjoint (T.terminalBoundary t₁).support (T.terminalBoundary t₂).support) := by
  let dec := p1bStep3_unpack_sixLevel hl hne
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ ha
  have ha₂ (i₁) : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ (i₁ i₂) : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible :=
    dec.eq₃ i₁ i₂ ▸ (ha₂ i₁).sub i₂
  have ha₄ (i₁ i₂ i₃) : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible :=
    dec.eq₄ i₁ i₂ i₃ ▸ (ha₃ i₁ i₂).sub i₃
  have ha₅ (i₁ i₂ i₃ i₄) : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).Admissible :=
    dec.eq₅ i₁ i₂ i₃ i₄ ▸ (ha₄ i₁ i₂ i₃).sub i₄
  have ha₆ (j : dec.Stage5Idx) :
      (Tower.attach (dec.stage6 j) (dec.h₆ j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2)).Admissible :=
    dec.eq₆ j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2 ▸ (ha₅ j.1 j.2.1 j.2.2.1 j.2.2.2.1).sub j.2.2.2.2
  have hsupp_eq (t : T.Terminal) :
      (T.terminalBoundary t).support =
        ((dec.stage6 (dec.terminalToSigma t).1).outletCircle (dec.terminalToSigma t).2).support := by
    have ht : t = dec.terminalToSigma.symm (dec.terminalToSigma t) := (dec.terminalToSigma.symm_apply_apply t).symm
    conv_lhs => rw [ht]
    rw [dec.terminalBoundary_symm]
    exact ((ha₆ (dec.terminalToSigma t).1).entry (dec.terminalToSigma t).2).framedCircle_image_eq
  have h6_pw : Pairwise (fun j₁ j₂ : dec.Stage5Idx =>
      Disjoint (dec.stage6 j₁).interiorSupport (dec.stage6 j₂).interiorSupport) := by
    rintro ⟨a₁, a₂, a₃, a₄, a₅⟩ ⟨b₁, b₂, b₃, b₄, b₅⟩ hne'
    have hsub (i₁ i₂ i₃ i₄ i₅) :
        (dec.stage6 ⟨i₁, i₂, i₃, i₄, i₅⟩).interiorSupport ⊆ (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport :=
      congrArg Tower.interiorSupport (dec.eq₆ i₁ i₂ i₃ i₄ i₅) ▸ Tower.stageInterior_subset _
    have hup4 (i₁ i₂ i₃ i₄ i₅) : (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport ⊆ (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport :=
      (dec.h₅ i₁ i₂ i₃ i₄ i₅).nostrict.trans (congrArg Tower.interiorSupport (dec.eq₅ i₁ i₂ i₃ i₄) ▸ (ha₅ i₁ i₂ i₃ i₄).inside i₅)
    have hup3 (i₁ i₂ i₃ i₄) : (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport ⊆ (dec.h₃ i₁ i₂ i₃).interiorSupport :=
      (dec.h₄ i₁ i₂ i₃ i₄).nostrict.trans (congrArg Tower.interiorSupport (dec.eq₄ i₁ i₂ i₃) ▸ (ha₄ i₁ i₂ i₃).inside i₄)
    have hup2 (i₁ i₂ i₃) : (dec.h₃ i₁ i₂ i₃).interiorSupport ⊆ (dec.h₂ i₁ i₂).interiorSupport :=
      (dec.h₃ i₁ i₂ i₃).nostrict.trans (congrArg Tower.interiorSupport (dec.eq₃ i₁ i₂) ▸ (ha₃ i₁ i₂).inside i₃)
    have hup1 (i₁ i₂) : (dec.h₂ i₁ i₂).interiorSupport ⊆ (dec.h₁ i₁).interiorSupport :=
      (dec.h₂ i₁ i₂).nostrict.trans (congrArg Tower.interiorSupport (dec.eq₂ i₁) ▸ (ha₂ i₁).inside i₂)
    by_cases h1 : a₁ = b₁
    · subst b₁; by_cases h2 : a₂ = b₂
      · subst b₂; by_cases h3 : a₃ = b₃
        · subst b₃; by_cases h4 : a₄ = b₄
          · subst b₄
            exact ((ha₅ a₁ a₂ a₃ a₄).apart (fun h => hne' (by subst h; rfl))).mono (hsub _ _ _ _ _) (hsub _ _ _ _ _)
          · exact ((ha₄ a₁ a₂ a₃).apart h4).mono ((hsub _ _ _ _ _).trans (hup4 _ _ _ _ _)) ((hsub _ _ _ _ _).trans (hup4 _ _ _ _ _))
        · exact ((ha₃ a₁ a₂).apart h3).mono (((hsub _ _ _ _ _).trans (hup4 _ _ _ _ _)).trans (hup3 _ _ _ _))
            (((hsub _ _ _ _ _).trans (hup4 _ _ _ _ _)).trans (hup3 _ _ _ _))
      · exact ((ha₂ a₁).apart h2).mono
          ((((hsub _ _ _ _ _).trans (hup4 _ _ _ _ _)).trans (hup3 _ _ _ _)).trans (hup2 _ _ _))
          ((((hsub _ _ _ _ _).trans (hup4 _ _ _ _ _)).trans (hup3 _ _ _ _)).trans (hup2 _ _ _))
    · exact (ha₁.apart h1).mono
        (((((hsub _ _ _ _ _).trans (hup4 _ _ _ _ _)).trans (hup3 _ _ _ _)).trans (hup2 _ _ _)).trans (hup1 _ _))
        (((((hsub _ _ _ _ _).trans (hup4 _ _ _ _ _)).trans (hup3 _ _ _ _)).trans (hup2 _ _ _)).trans (hup1 _ _))
  intro t₁ t₂ htne
  rw [hsupp_eq t₁, hsupp_eq t₂]
  have hsne : dec.terminalToSigma t₁ ≠ dec.terminalToSigma t₂ := dec.terminalToSigma.injective.ne htne
  generalize dec.terminalToSigma t₁ = s₁ at hsne ⊢
  generalize dec.terminalToSigma t₂ = s₂ at hsne ⊢
  rcases s₁ with ⟨j₁, o₁⟩; rcases s₂ with ⟨j₂, o₂⟩
  by_cases hj : j₁ = j₂
  · subst hj
    have ho : o₁ ≠ o₂ := fun h => hsne (by rw [h])
    have hf1 : o₁.1.2 = .second := by cases h : o₁.1.2 with | first => exact absurd (h ▸ o₁.2) (by simp [IsFreeFactor]) | second => rfl
    have hf2 : o₂.1.2 = .second := by cases h : o₂.1.2 with | first => exact absurd (h ▸ o₂.2) (by simp [IsFreeFactor]) | second => rfl
    have hp_ne : o₁.1.1 ≠ o₂.1.1 := fun hp => ho (Subtype.ext (Prod.ext hp (hf1.trans hf2.symm)))
    rw [TowerStage.outletCircle, TowerStage.outletCircle, FramedCircle.image_eq_range_circle,
      FramedCircle.image_eq_range_circle]
    rw [Set.disjoint_left]
    rintro _ ⟨v, rfl⟩ ⟨w, hEq⟩
    exact hp_ne (FramedSurface.outlet_overlap hEq.symm).1
  · exact (h6_pw hj).mono ((dec.stage6 j₁).tips o₁) ((dec.stage6 j₂).tips o₂)

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Scale the normal fiber of `StandardHandle` by `0 < ρ ≤ 1`. -/
def p1bStep3_thinHandle {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) : C(StandardHandle, StandardHandle) where
  toFun p := (p.1, ⟨ρ • p.2.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hρ0.le]
    nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]⟩)
  continuous_toFun := by
    refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
    exact (continuous_subtype_val.comp continuous_snd).const_smul ρ

lemma p1bStep3_thinHandle_inj {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    Function.Injective (p1bStep3_thinHandle hρ0 hρ1) := by
  intro p₁ p₂ h
  have h1 : p₁.1 = p₂.1 := by simpa [p1bStep3_thinHandle] using congrArg Prod.fst h
  have h2 : ρ • p₁.2.1 = ρ • p₂.2.1 := by simpa [p1bStep3_thinHandle] using congrArg (fun q : StandardHandle => q.2.1) h
  exact Prod.ext h1 (Subtype.ext (smul_right_injective Euc2 hρ0.ne' h2))

/-- Scale the normal fiber of a `FramedDiskBoundary M K` by `0 < ρ ≤ 1`. -/
def p1bStep3_thinBoundary {K : Set M} (b : FramedDiskBoundary M K)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) : FramedDiskBoundary M K where
  map := fun p => b.map ⟨p1bStep3_thinHandle hρ0 hρ1 p.1, p.2⟩
  isEmbedding := by
    let ι : attachingRegion → attachingRegion := fun p => ⟨p1bStep3_thinHandle hρ0 hρ1 p.1, p.2⟩
    have hι_cont : Continuous ι :=
      Continuous.subtype_mk ((p1bStep3_thinHandle hρ0 hρ1).continuous.comp continuous_subtype_val) _
    have hι_inj : Function.Injective ι := fun p₁ p₂ h =>
      Subtype.ext (p1bStep3_thinHandle_inj hρ0 hρ1 (congrArg Subtype.val h))
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
      ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst) :
        IsClosed {p : StandardHandle | (p.1 : Euc 2) ∈ BoundaryS1}).isCompact)
    exact b.isEmbedding.comp (hι_cont.isClosedEmbedding hι_inj).isEmbedding
  disjoint_obstacle := b.disjoint_obstacle.mono_left (by rintro _ ⟨p, rfl⟩; exact mem_range_self _)

/-- Normal-fiber thinning `z ↦ D.extMap (scaleV4D ρ z)` of `D : CInfFramedDisc b` (`0 < ρ ≤ 1`). -/
def p1bStep3_thinDisc {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    CInfFramedDisc (p1bStep3_thinBoundary b hρ0 hρ1) where
  framing := D.framing.comp (p1bStep3_thinHandle hρ0 hρ1)
  agrees_boundary := fun p => D.agrees_boundary ⟨p1bStep3_thinHandle hρ0 hρ1 p.1, p.2⟩
  disjoint_K := D.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact mem_range_self _)
  locally_injective := fun p => by
    obtain ⟨U, hU, hinj⟩ := D.locally_injective (p1bStep3_thinHandle hρ0 hρ1 p)
    refine ⟨(p1bStep3_thinHandle hρ0 hρ1) ⁻¹' U,
      (p1bStep3_thinHandle hρ0 hρ1).continuous.continuousAt.preimage_mem_nhds hU, ?_⟩
    intro x hx y hy hEq
    exact p1bStep3_thinHandle_inj hρ0 hρ1 (hinj hx hy hEq)
  extMap := D.extMap ∘ scaleV4D ρ
  contMDiff_extMap := D.contMDiff_extMap.comp (contDiff_scaleV4D ρ).contMDiff
  extMap_eq := fun p => by
    change D.extMap (scaleV4D ρ (handleToEuc4 p)) = D.framing (p1bStep3_thinHandle hρ0 hρ1 p)
    rw [← D.extMap_eq]
    exact congrArg D.extMap (by simp [scaleV4D, handleToEuc4, p1bStep3_thinHandle, euc4ToEuc2Prod_euc2ProdToEuc4])

lemma p1bStep3_thinDisc_core_eq {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    (p1bStep3_thinDisc D hρ0 hρ1).core = D.core := by
  ext u
  change D.framing (u, ⟨ρ • (0 : Euc 2), _⟩) = D.framing (u, ⟨0, _⟩)
  simp only [smul_zero]

lemma p1bStep3_thinDisc_discCoreMap4D_eq {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    discCoreMap4D (p1bStep3_thinDisc D hρ0 hρ1) = discCoreMap4D D := by
  funext u
  change D.extMap (scaleV4D ρ (euc2ProdToEuc4 (u, 0))) = D.extMap (euc2ProdToEuc4 (u, 0))
  simp [scaleV4D, euc4ToEuc2Prod_euc2ProdToEuc4]

lemma p1bStep3_thinDisc_range_subset {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    range (p1bStep3_thinDisc D hρ0 hρ1).framing ⊆ range D.framing := by
  rintro _ ⟨p, rfl⟩; exact mem_range_self _

lemma p1bStep3_thinDisc_bij_fderiv {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (p : StandardHandle) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((p1bStep3_thinDisc D hρ0 hρ1).extMap (handleToEuc4 p)) ∘
        (p1bStep3_thinDisc D hρ0 hρ1).extMap) (handleToEuc4 p)) := by
  let q : StandardHandle := p1bStep3_thinHandle hρ0 hρ1 p
  have hsc : scaleV4D ρ (handleToEuc4 p) = handleToEuc4 q := by
    simp [scaleV4D, handleToEuc4, q, p1bStep3_thinHandle, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hpt : (p1bStep3_thinDisc D hρ0 hρ1).extMap (handleToEuc4 p) = D.extMap (handleToEuc4 q) := by
    change D.extMap (scaleV4D ρ (handleToEuc4 p)) = _; rw [hsc]
  rw [hpt]
  have hd1 : DifferentiableAt ℝ (chartAt Euc4 (D.extMap (handleToEuc4 q)) ∘ D.extMap) (handleToEuc4 q) := by
    have hcd := D.contMDiff_extMap.contMDiffAt (x := handleToEuc4 q)
    rw [contMDiffAt_iff] at hcd
    exact (hcd.2.differentiableWithinAt (by simp)).differentiableAt
      (by simp [chartAt_self_eq])
  have hd2 : DifferentiableAt ℝ (scaleV4D ρ) (handleToEuc4 p) :=
    (contDiff_scaleV4D ρ).differentiable (by simp) _
  change Function.Bijective (fderiv ℝ ((chartAt Euc4 (D.extMap (handleToEuc4 q)) ∘ D.extMap) ∘ scaleV4D ρ) (handleToEuc4 p))
  rw [fderiv_comp (handleToEuc4 p) (hsc.symm ▸ hd1) hd2, hsc]
  exact (hD_bij q).comp (scaleV4D_bijective_fderiv hρ0.ne' (handleToEuc4 p))

/-- **Exact Global Commutation of `collarShearMap4D` and `scaleV4D`**:
Because `collarNormalScaleFactor r₀ R u` depends only on `u`, scaling the normal fiber commutes
verbatim with `collarShearMap4D` on EVERY `z : Euc4`! -/
lemma p1bStep3_collarShearMap4D_scaleV4D (r₀ R ρ : ℝ) (φ : Euc 2 → Euc 2) (z : Euc4) :
    collarShearMap4D r₀ R (fun u => ρ • φ u) (scaleV4D ρ z) =
      scaleV4D ρ (collarShearMap4D r₀ R φ z) := by
  unfold collarShearMap4D scaleV4D
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
  congr 1; apply Prod.ext
  · rfl
  · rw [smul_add, smul_comm]

/-- **Exact Global Commutation of `p1bStep3_thinDisc` and `collarShearDisc`**:
Thinning `(collarShearDisc D ... (ρ • φ))` by `ρ` produces IDENTICAL `extMap`, `framing`, `core`,
and `discCoreMap4D` to applying `collarShearDisc` directly to `(p1bStep3_thinDisc D ρ)` with `φ`! -/
lemma p1bStep3_thinDisc_collarShear_eq {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    {r₀ R : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R) (hR_le : R ≤ 1)
    (φ : Euc 2 → Euc 2) (hφ_cd : ContDiff ℝ ∞ φ)
    (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
    (hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4) :
    let φ' : Euc 2 → Euc 2 := fun u => ρ • φ u
    have hφ'_cd : ContDiff ℝ ∞ φ' := hφ_cd.const_smul ρ
    have hφ'_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ' u = 0 := fun u hu => by simp [φ', hφ_supp u hu]
    have hφ'_bd : ∀ u : Euc 2, ‖φ' u‖ ≤ 1 / 4 := fun u => by
      dsimp only [φ']; rw [norm_smul, Real.norm_of_nonneg hρ0.le]
      nlinarith [hφ_bd u, norm_nonneg (φ u)]
    let D_sh := collarShearDisc D hr₀_pos hr₀_lt hR_le φ' hφ'_cd hφ'_supp hφ'_bd hD_bij
    let D_tsh := collarShearDisc (p1bStep3_thinDisc D hρ0 hρ1) hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd
      (p1bStep3_thinDisc_bij_fderiv D hρ0 hρ1 hD_bij)
    (p1bStep3_thinDisc D_sh hρ0 hρ1).extMap = D_tsh.extMap ∧
    (p1bStep3_thinDisc D_sh hρ0 hρ1).framing = D_tsh.framing ∧
    D_sh.core = D_tsh.core ∧
    discCoreMap4D D_sh = discCoreMap4D D_tsh := by
  intro φ' hφ'_cd hφ'_supp hφ'_bd D_sh D_tsh
  have hext : (p1bStep3_thinDisc D_sh hρ0 hρ1).extMap = D_tsh.extMap := by
    funext z
    change D.extMap (collarShearMap4D r₀ R φ' (scaleV4D ρ z)) =
      D.extMap (scaleV4D ρ (collarShearMap4D r₀ R φ z))
    rw [p1bStep3_collarShearMap4D_scaleV4D]
  have hfr : (p1bStep3_thinDisc D_sh hρ0 hρ1).framing = D_tsh.framing := by
    ext p
    rw [← (p1bStep3_thinDisc D_sh hρ0 hρ1).extMap_eq p, ← D_tsh.extMap_eq p, hext]
  refine ⟨hext, hfr, ?_, ?_⟩
  · rw [← p1bStep3_thinDisc_core_eq D_sh hρ0 hρ1]
    ext u; exact congrArg (fun f : C(StandardHandle, M) => f (u, ⟨0, mem_closedBall_self zero_le_one⟩)) hfr
  · rw [← p1bStep3_thinDisc_discCoreMap4D_eq D_sh hρ0 hρ1]
    funext u; exact congrFun hext (euc2ProdToEuc4 (u, 0))

/-- Any `extMap` agreeing with `D₀.extMap` on `{R ≤ ‖u‖}` (`R < 1`) preserves `SwarmLevel4OutletDisk.collar`! -/
lemma p1bStep3_collar_of_extMap_eq_norm_ge {K : Set M} {b : FramedDiskBoundary M K}
    {D₀ D' : CInfFramedDisc b} {R : ℝ} (hR_lt : R < 1)
    (hext : ∀ u v : Euc 2, R ≤ ‖u‖ → D'.extMap (euc2ProdToEuc4 (u, v)) = D₀.extMap (euc2ProdToEuc4 (u, v))) :
    (D'.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
      (D₀.extMap ∘ complexTwoToEuc4CLE_A8) := by
  let U : Set complexTwoSpace := {p : complexTwoSpace | R < ‖p.1‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_fst.norm
  have hatt_sub : attachingCircle ⊆ U := fun p hp => by
    change R < ‖p.1‖; rw [(attachingCircle_iff.mp hp).1]; exact hR_lt
  refine Filter.eventually_of_mem (hU_open.mem_nhdsSet.mpr hatt_sub) fun p hp => ?_
  change D'.extMap (complexTwoToEuc4CLE_A8 p) = D₀.extMap (complexTwoToEuc4CLE_A8 p)
  rw [complexTwoToEuc4CLE_A8_apply]
  refine hext (complexToEuc2CLE_A8 p.1) (complexToEuc2CLE_A8 p.2) ?_
  rw [complexToEuc2CLE_A8_norm]; exact le_of_lt hp

end TerminalDisjointAndThinning

/-! ## Section 2 — Compact Avoidance, Stability & `extMap`-Preserving Bad Self-DP Elimination -/

section EliminateBadSelfDPExtMap

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

lemma p1bStep3_finset_fold_min {α : Type*} [Fintype α] (ε₀ : ℝ) (f : α → ℝ)
    (hε₀ : 0 < ε₀) (hf : ∀ i, 0 < f i) :
    let ε := Finset.univ.fold min ε₀ f
    0 < ε ∧ ε ≤ ε₀ ∧ ∀ i, ε ≤ f i := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · have h : ∀ s : Finset α, 0 < s.fold min ε₀ f := fun s => by
      induction s using Finset.induction with
      | empty => simpa using hε₀
      | insert a s _ ih => rw [Finset.fold_insert_idem]; exact lt_min (hf a) ih
    exact h Finset.univ
  · have h : ∀ s : Finset α, s.fold min ε₀ f ≤ ε₀ := fun s => by
      induction s using Finset.induction with
      | empty => simp
      | insert a s _ ih => rw [Finset.fold_insert_idem]; exact (min_le_right _ _).trans ih
    exact h Finset.univ
  · intro i
    have h : ∀ s : Finset α, i ∈ s → s.fold min ε₀ f ≤ f i := fun s => by
      induction s using Finset.induction with
      | empty => intro hi; exact False.elim (Finset.notMem_empty _ hi)
      | insert a s _ ih =>
        intro hi; rw [Finset.fold_insert_idem]
        rcases Finset.mem_insert.mp hi with rfl | hs
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih hs)
    exact h Finset.univ (Finset.mem_univ i)

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
lemma p1bStep3_compact_avoid_closed {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {F : A × Euc 2 → M} (hF : Continuous F) {Z : Set M} (hZ : IsClosed Z)
    (hdisj : ∀ a : A, F (a, 0) ∉ Z) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : A, ∀ v : Euc 2, ‖v‖ < ε → F (a, v) ∉ Z := by
  classical
  have hopen : IsOpen (F ⁻¹' Zᶜ) := hZ.isOpen_compl.preimage hF
  have hpt : ∀ a : A, ∃ U : Set A, IsOpen U ∧ a ∈ U ∧ ∃ r : ℝ, 0 < r ∧
      ∀ a' ∈ U, ∀ v : Euc 2, ‖v‖ < r → F (a', v) ∉ Z := fun a => by
    have hmem : F ⁻¹' Zᶜ ∈ 𝓝 (a, (0 : Euc 2)) := hopen.mem_nhds (hdisj a)
    rw [nhds_prod_eq] at hmem
    obtain ⟨U, hU, V, hV, hsub⟩ := Filter.mem_prod_iff.mp hmem
    obtain ⟨W, hW_sub, hW_open, haW⟩ := _root_.mem_nhds_iff.mp hU
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hV
    exact ⟨W, hW_open, haW, r, hr_pos, fun a' ha' v hv => hsub ⟨hW_sub ha', hr_sub (mem_ball_zero_iff.mpr hv)⟩⟩
  choose U hU_open haU r hr_pos hr_spec using hpt
  obtain ⟨t, ht_cov⟩ := (isCompact_univ : IsCompact (Set.univ : Set A)).elim_finite_subcover U hU_open
    (fun a _ => mem_iUnion.mpr ⟨a, haU a⟩)
  by_cases hne : t.Nonempty
  · refine ⟨t.inf' hne r, (Finset.lt_inf'_iff hne).mpr fun a _ => hr_pos a, fun a v hv => ?_⟩
    rcases mem_iUnion₂.mp (ht_cov (Set.mem_univ a)) with ⟨b, hbt, haU'⟩
    exact hr_spec b a haU' v (lt_of_lt_of_le hv (Finset.inf'_le _ hbt))
  · refine ⟨1, zero_lt_one, fun a _ _ => ?_⟩
    rcases mem_iUnion₂.mp (ht_cov (Set.mem_univ a)) with ⟨b, hbt, _⟩
    exact False.elim (hne ⟨b, hbt⟩)

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
lemma p1bStep3_compact_compl_disjoint {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B]
    {F₁ : A × Euc 2 → M} {F₂ : B × Euc 2 → M}
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂)
    {C : Set (A × B)} (hC : IsCompact C)
    (hne : ∀ z ∈ C, F₁ (z.1, 0) ≠ F₂ (z.2, 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ C, ∀ v₁ v₂ : Euc 2, ‖v₁‖ < ε → ‖v₂‖ < ε → F₁ (z.1, v₁) ≠ F₂ (z.2, v₂) := by
  classical
  have hpt : ∀ z : C, ∃ U : Set (A × B), IsOpen U ∧ z.1 ∈ U ∧ ∃ r : ℝ, 0 < r ∧
      ∀ z' ∈ U, ∀ v₁ v₂ : Euc 2, ‖v₁‖ < r → ‖v₂‖ < r → F₁ (z'.1, v₁) ≠ F₂ (z'.2, v₂) := fun z => by
    let d : ℝ := dist (F₁ (z.1.1, 0)) (F₂ (z.1.2, 0))
    have hd : 0 < d := dist_pos.mpr (hne z.1 z.2)
    have h1 : F₁ ⁻¹' Metric.ball (F₁ (z.1.1, 0)) (d / 2) ∈ 𝓝 (z.1.1, (0 : Euc 2)) :=
      (Metric.isOpen_ball.preimage hF₁).mem_nhds (Metric.mem_ball_self (half_pos hd))
    have h2 : F₂ ⁻¹' Metric.ball (F₂ (z.1.2, 0)) (d / 2) ∈ 𝓝 (z.1.2, (0 : Euc 2)) :=
      (Metric.isOpen_ball.preimage hF₂).mem_nhds (Metric.mem_ball_self (half_pos hd))
    rw [nhds_prod_eq] at h1 h2
    obtain ⟨U₁, hU₁, V₁, hV₁, hsub₁⟩ := Filter.mem_prod_iff.mp h1
    obtain ⟨U₂, hU₂, V₂, hV₂, hsub₂⟩ := Filter.mem_prod_iff.mp h2
    obtain ⟨W₁, hW₁_sub, hW₁_open, hz₁⟩ := _root_.mem_nhds_iff.mp hU₁
    obtain ⟨W₂, hW₂_sub, hW₂_open, hz₂⟩ := _root_.mem_nhds_iff.mp hU₂
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hV₁
    obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hV₂
    refine ⟨W₁ ×ˢ W₂, hW₁_open.prod hW₂_open, ⟨hz₁, hz₂⟩, min r₁ r₂, lt_min hr₁ hr₂,
      fun z' hz' v₁ v₂ hv₁ hv₂ hEq => ?_⟩
    have hd1 : dist (F₁ (z'.1, v₁)) (F₁ (z.1.1, 0)) < d / 2 :=
      hsub₁ ⟨hW₁_sub hz'.1, hr₁_sub (mem_ball_zero_iff.mpr (lt_of_lt_of_le hv₁ (min_le_left _ _)))⟩
    have hd2 : dist (F₂ (z'.2, v₂)) (F₂ (z.1.2, 0)) < d / 2 :=
      hsub₂ ⟨hW₂_sub hz'.2, hr₂_sub (mem_ball_zero_iff.mpr (lt_of_lt_of_le hv₂ (min_le_right _ _)))⟩
    have htr := dist_triangle_left (F₁ (z.1.1, 0)) (F₂ (z.1.2, 0)) (F₁ (z'.1, v₁))
    rw [hEq] at hd1
    have : d < d := calc
      d = dist (F₁ (z.1.1, 0)) (F₂ (z.1.2, 0)) := rfl
      _ ≤ dist (F₂ (z'.2, v₂)) (F₁ (z.1.1, 0)) + dist (F₂ (z'.2, v₂)) (F₂ (z.1.2, 0)) := hEq ▸ htr
      _ < d / 2 + d / 2 := add_lt_add hd1 hd2
      _ = d := add_halves d
    exact lt_irrefl d this
  choose U hU_open hzU r hr_pos hr_spec using hpt
  obtain ⟨t, ht_cov⟩ := hC.elim_finite_subcover (fun z : C => U z) (fun z => hU_open z)
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩)
  by_cases hne_t : t.Nonempty
  · refine ⟨t.inf' hne_t r, (Finset.lt_inf'_iff hne_t).mpr fun z _ => hr_pos z, fun z hz v₁ v₂ hv₁ hv₂ => ?_⟩
    rcases mem_iUnion₂.mp (ht_cov hz) with ⟨b, hbt, hzU'⟩
    exact hr_spec b z hzU' v₁ v₂ (lt_of_lt_of_le hv₁ (Finset.inf'_le _ hbt))
      (lt_of_lt_of_le hv₂ (Finset.inf'_le _ hbt))
  · refine ⟨1, zero_lt_one, fun z hz _ _ _ _ => ?_⟩
    rcases mem_iUnion₂.mp (ht_cov hz) with ⟨b, hbt, _⟩
    exact False.elim (hne_t ⟨b, hbt⟩)

private lemma p1bStep3_fderiv_smul_norm_le {f : Euc 2 → ℝ} (hf : ContDiff ℝ ∞ f) (c x : Euc 2) :
    ‖fderiv ℝ (fun y => f y • c) x‖ ≤ ‖fderiv ℝ f x‖ * ‖c‖ := by
  have hd : HasFDerivAt (fun y => f y • c) ((fderiv ℝ f x).smulRight c) x :=
    (hf.differentiable (by simp) x).hasFDerivAt.smul_const c
  rw [hd.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v => ?_
  simp only [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
  calc |fderiv ℝ f x v| * ‖c‖
      ≤ (‖fderiv ℝ f x‖ * ‖v‖) * ‖c‖ :=
        mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using (fderiv ℝ f x).le_opNorm v) (norm_nonneg c)
    _ = ‖fderiv ℝ f x‖ * ‖c‖ * ‖v‖ := by ring

lemma p1bStep3_collar_stability_self
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hint : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y → ‖(x : Euc 2)‖ < 1 ∧ ‖(y : Euc 2)‖ < 1)
    (htransv : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) x.1 y.1 ≠ 0) :
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2}.Finite ∧
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {r₀ R : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R) (hR_le : R ≤ 1)
        (φ : Euc 2 → Euc 2) (hφ_cd : ContDiff ℝ ∞ φ)
        (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
        (hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4),
        (∀ u ∈ ClosedD2, ‖φ u‖ < ε ∧ ‖fderiv ℝ φ u‖ < ε) →
        let D' := collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
        ∃ e : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2} ≃
            {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D'.core p.1 = D'.core p.2},
          ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') (e p).1.1.1 (e p).1.2.1 =
            manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.1.1.1 p.1.2.1 := by
  obtain ⟨hfin, ε, hε, hstab⟩ :=
    disc_pert_transverse_stability_self orient orient.chartSign_locallyConstant D hD_bij hint htransv
  refine ⟨hfin, ε, hε, fun hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hφ_sm => ?_⟩
  obtain ⟨e, he⟩ := hstab hr₀_pos (hr₀_lt.trans_le hR_le) φ hφ_cd hφ_supp hφ_bd hφ_sm
  dsimp only
  rw [collarShearDisc_core_eq_normalShearDisc, collarShearDisc_discCoreMap4D_eq_normalShearDisc]
  exact ⟨e, he⟩

lemma p1bStep3_collar_stability_disc
    (orient : SmoothOrientation4D M) {K : Set M}
    {b₁ b₂ : FramedDiskBoundary M K}
    (D : CInfFramedDisc b₁)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (E : CInfFramedDisc b₂)
    (hint : ∀ x y : ClosedD2, D.core x = E.core y → ‖(x : Euc 2)‖ < 1 ∧ ‖(y : Euc 2)‖ < 1)
    (htransv : ∀ x y : ClosedD2, D.core x = E.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D E) x.1 y.1 ≠ 0) :
    {p : ClosedD2 × ClosedD2 | D.core p.1 = E.core p.2}.Finite ∧
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {r₀ R : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R) (hR_le : R ≤ 1)
        (φ : Euc 2 → Euc 2) (hφ_cd : ContDiff ℝ ∞ φ)
        (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
        (hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4),
        (∀ u ∈ ClosedD2, ‖φ u‖ < ε ∧ ‖fderiv ℝ φ u‖ < ε) →
        let D' := collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
        ∃ e : {p : ClosedD2 × ClosedD2 | D.core p.1 = E.core p.2} ≃
            {p : ClosedD2 × ClosedD2 | D'.core p.1 = E.core p.2},
          ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D E) (e p).1.1.1 (e p).1.2.1 =
            manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D E) p.1.1.1 p.1.2.1 := by
  obtain ⟨hfin, ε, hε, hstab⟩ :=
    disc_pert_transverse_stability_disc orient orient.chartSign_locallyConstant D hD_bij E hint htransv
  refine ⟨hfin, ε, hε, fun hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hφ_sm => ?_⟩
  obtain ⟨e, he⟩ := hstab hr₀_pos (hr₀_lt.trans_le hR_le) φ hφ_cd hφ_supp hφ_bd hφ_sm
  dsimp only
  rw [collarShearDisc_core_eq_normalShearDisc, collarShearDisc_discCoreMap4D_eq_normalShearDisc]
  exact ⟨e, he⟩

set_option maxHeartbeats 800000 in
/-- **`extMap`-Preserving, Thinning-Preserving Bad Self-Double-Point Elimination**:
Applies finitely many localized `collarShearDisc` perturbations inside `{‖u‖ < R}` with `‖φ‖ ≤ ρ / 4`
to eliminate all triple points `(D, D, D)` and `(D, D, E j)` while preserving `extMap` on `{R ≤ ‖u‖}`,
`range (p1bStep3_thinDisc D hρ0 hρ1).framing`, `openBase`, and sign-preserving bijections on both
`fab2DP D` and `{D ∩ E j}`! -/
theorem p1bStep3_eliminate_bad_self_dp_extMap
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    {mE : ℕ} {bE : Fin mE → FramedDiskBoundary M K}
    (E : ∀ j : Fin mE, CInfFramedDisc (bE j))
    {Z_avoid : Set M} (hZ_fin : Z_avoid.Finite)
    (D : CInfFramedDisc b)
    {R ρ : ℝ} (_hR_pos : 0 < R) (hR_le : R ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hD_self_central : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R)
    (hD_E_central : ∀ (j : Fin mE) (x y : ClosedD2), D.core x = (E j).core y → ‖x.1‖ < R ∧ ‖y.1‖ < 1)
    (hD_avoid_bdyE : ∀ (j : Fin mE) (p : StandardHandle) (y : BoundaryS1),
      (p1bStep3_thinDisc D hρ0 hρ1).framing p ≠ (E j).core (boundaryS1ToD2 y))
    (hdisj_Z : Disjoint (Set.range D.core) Z_avoid)
    (htransv_self : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) x.1 y.1 ≠ 0)
    (htransv_E : ∀ (j : Fin mE) (x y : ClosedD2), D.core x = (E j).core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D (E j)) x.1 y.1 ≠ 0) :
    ∃ D' : CInfFramedDisc b,
      Set.range D'.framing ⊆ Set.range D.framing ∧
      Set.range (p1bStep3_thinDisc D' hρ0 hρ1).framing ⊆
        Set.range (p1bStep3_thinDisc D hρ0 hρ1).framing ∧
      D'.framing '' handleInterior ⊆ D.framing '' handleInterior ∧
      D'.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
        D.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ∧
      (∀ u v : Euc 2, R ≤ ‖u‖ → D'.extMap (euc2ProdToEuc4 (u, v)) = D.extMap (euc2ProdToEuc4 (u, v))) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
      (∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R) ∧
      (∀ (j : Fin mE) (x y : ClosedD2), D'.core x = (E j).core y → ‖x.1‖ < R ∧ ‖y.1‖ < 1) ∧
      Disjoint (Set.range D'.core) Z_avoid ∧
      (∃ e_self : fab2DP D ≃ fab2DP D',
        ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') (e_self p).1.1.1 (e_self p).1.2.1 =
          manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.1.1.1 p.1.2.1) ∧
      (∀ j : Fin mE, ∃ e_E : {p : ClosedD2 × ClosedD2 | D.core p.1 = (E j).core p.2} ≃
          {p : ClosedD2 × ClosedD2 | D'.core p.1 = (E j).core p.2},
        ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D (E j)) (e_E p).1.1.1 (e_E p).1.2.1 =
          manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D (E j)) p.1.1.1 p.1.2.1) ∧
      (∀ x₁ x₂ x₃ : ClosedD2, x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
        D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ D'.core x₃) ∧
      (∀ (j : Fin mE) (x₁ x₂ y : ClosedD2), x₁ ≠ x₂ →
        D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ (E j).core y) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let isBad (Dc : CInfFramedDisc b) (p : ClosedD2 × ClosedD2) : Prop :=
    (p.1 ≠ p.2 ∧ Dc.core p.1 = Dc.core p.2) ∧
      ((∃ x₃ : ClosedD2, x₃ ≠ p.1 ∧ x₃ ≠ p.2 ∧ Dc.core p.1 = Dc.core x₃) ∨
       (∃ (j : Fin mE) (y : ClosedD2), Dc.core p.1 = (E j).core y))
  have hmain : ∀ (k : ℕ) (Dc : CInfFramedDisc b),
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (Dc.extMap (handleToEuc4 p)) ∘ Dc.extMap) (handleToEuc4 p))) →
      (∀ x y : ClosedD2, x ≠ y → Dc.core x = Dc.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R) →
      (∀ (j : Fin mE) (x y : ClosedD2), Dc.core x = (E j).core y → ‖x.1‖ < R ∧ ‖y.1‖ < 1) →
      (∀ (j : Fin mE) (p : StandardHandle) (y : BoundaryS1),
        (p1bStep3_thinDisc Dc hρ0 hρ1).framing p ≠ (E j).core (boundaryS1ToD2 y)) →
      Disjoint (Set.range Dc.core) Z_avoid →
      (∀ x y : ClosedD2, x ≠ y → Dc.core x = Dc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D Dc) (discCoreMap4D Dc) x.1 y.1 ≠ 0) →
      (∀ (j : Fin mE) (x y : ClosedD2), Dc.core x = (E j).core y →
        manifoldTransverseSign4D orient (discCoreMap4D Dc) (discCoreMap4D (E j)) x.1 y.1 ≠ 0) →
      {p | isBad Dc p}.ncard ≤ k →
      ∃ D' : CInfFramedDisc b,
        Set.range D'.framing ⊆ Set.range Dc.framing ∧
        Set.range (p1bStep3_thinDisc D' hρ0 hρ1).framing ⊆
          Set.range (p1bStep3_thinDisc Dc hρ0 hρ1).framing ∧
        D'.framing '' handleInterior ⊆ Dc.framing '' handleInterior ∧
        D'.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
          Dc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ∧
        (∀ u v : Euc 2, R ≤ ‖u‖ → D'.extMap (euc2ProdToEuc4 (u, v)) = Dc.extMap (euc2ProdToEuc4 (u, v))) ∧
        (∀ p : StandardHandle, Function.Bijective
          (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
        (∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R) ∧
        (∀ (j : Fin mE) (x y : ClosedD2), D'.core x = (E j).core y → ‖x.1‖ < R ∧ ‖y.1‖ < 1) ∧
        Disjoint (Set.range D'.core) Z_avoid ∧
        (∃ e_self : fab2DP Dc ≃ fab2DP D',
          ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') (e_self p).1.1.1 (e_self p).1.2.1 =
            manifoldTransverseSign4D orient (discCoreMap4D Dc) (discCoreMap4D Dc) p.1.1.1 p.1.2.1) ∧
        (∀ j : Fin mE, ∃ e_E : {p : ClosedD2 × ClosedD2 | Dc.core p.1 = (E j).core p.2} ≃
            {p : ClosedD2 × ClosedD2 | D'.core p.1 = (E j).core p.2},
          ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D (E j)) (e_E p).1.1.1 (e_E p).1.2.1 =
            manifoldTransverseSign4D orient (discCoreMap4D Dc) (discCoreMap4D (E j)) p.1.1.1 p.1.2.1) ∧
        (∀ x₁ x₂ x₃ : ClosedD2, x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
          D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ D'.core x₃) ∧
        (∀ (j : Fin mE) (x₁ x₂ y : ClosedD2), x₁ ≠ x₂ →
          D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ (E j).core y) := by
    intro k
    induction k with
    | zero =>
      intro Dc hDc_bij hDc_selfC hDc_EC _ hDc_Z hDc_self hDc_E hcard0
      have hDP_fin : (fab2DP Dc).Finite :=
        (p1bStep3_collar_stability_self orient Dc hDc_bij
          (fun x y hne hEq => ⟨(hDc_selfC x y hne hEq).1.trans_le hR_le, (hDc_selfC x y hne hEq).2.trans_le hR_le⟩)
          hDc_self).1
      have hbad_fin : {p | isBad Dc p}.Finite := hDP_fin.subset (by exact fun _ hp => hp.1)
      have hbad_empty : {p | isBad Dc p} = ∅ := (Set.ncard_eq_zero hbad_fin).mp (Nat.le_zero.mp hcard0)
      refine ⟨Dc, Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl, fun _ _ _ => rfl, hDc_bij,
        hDc_selfC, hDc_EC, hDc_Z, ⟨Equiv.refl _, fun _ => rfl⟩, fun j => ⟨Equiv.refl _, fun _ => rfl⟩, ?_, ?_⟩
      · intro x₁ x₂ x₃ h12 h13 h23 hEq12 hEq13
        exact Set.notMem_empty (x₁, x₂) (hbad_empty ▸ ⟨⟨h12, hEq12⟩, Or.inl ⟨x₃, h13.symm, h23.symm, hEq13⟩⟩)
      · intro j x₁ x₂ y h12 hEq12 hEqE
        exact Set.notMem_empty (x₁, x₂) (hbad_empty ▸ ⟨⟨h12, hEq12⟩, Or.inr ⟨j, y, hEqE⟩⟩)
    | succ k ih =>
      intro Dc hDc_bij hDc_selfC hDc_EC hDc_bdyE hDc_Z hDc_self hDc_E hcard
      have hDc_open : ∀ x y : ClosedD2, x ≠ y → Dc.core x = Dc.core y → ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 := fun x y hne hEq =>
        ⟨(hDc_selfC x y hne hEq).1.trans_le hR_le, (hDc_selfC x y hne hEq).2.trans_le hR_le⟩
      obtain ⟨hDP_fin, ε_self, hε_self_pos, hstab_self⟩ :=
        p1bStep3_collar_stability_self orient Dc hDc_bij hDc_open hDc_self
      choose hE_fin ε_E hε_E_pos hstab_E using fun j : Fin mE =>
        p1bStep3_collar_stability_disc orient Dc hDc_bij (E j)
          (fun x y hEq => ⟨(hDc_EC j x y hEq).1.trans_le hR_le, (hDc_EC j x y hEq).2⟩) (hDc_E j)
      have hbad_fin : {p | isBad Dc p}.Finite := hDP_fin.subset (by exact fun _ hp => hp.1)
      by_cases hne_bad : {p | isBad Dc p}.Nonempty
      · obtain ⟨p₀, hp₀_bad⟩ := hne_bad
        obtain ⟨δ_inj, hδ_inj_pos, ε_inj, hε_inj_pos, hinj⟩ := disc_uniform_local_inj Dc hDc_bij
        let DP := fab2DP Dc
        let P_self : Set ClosedD2 := Prod.fst '' DP
        have hP_fin : P_self.Finite := hDP_fin.image Prod.fst
        let Others : Set ClosedD2 := P_self \ {p₀.1}
        have : Fintype Others := (hP_fin.subset Set.sdiff_subset).fintype
        let r_raw : ℝ := Finset.univ.fold min (min ((R - ‖p₀.1.1‖) / 2) (δ_inj / 2))
          (fun q : Others => dist p₀.1 q.1 / 2)
        have hr_init : 0 < min ((R - ‖p₀.1.1‖) / 2) (δ_inj / 2) :=
          lt_min (half_pos (sub_pos.mpr (hDc_selfC p₀.1 p₀.2 hp₀_bad.1.1 hp₀_bad.1.2).1)) (half_pos hδ_inj_pos)
        obtain ⟨hr_raw_pos, hr_raw_le, hr_raw_other⟩ :=
          p1bStep3_finset_fold_min _ (fun q : Others => dist p₀.1 q.1 / 2) hr_init
            (fun q => half_pos (dist_pos.mpr (Ne.symm q.2.2)))
        let r : ℝ := min r_raw (min (R - ‖p₀.1.1‖) (δ_inj / 2))
        have hr_pos : 0 < r := lt_min hr_raw_pos (lt_min (sub_pos.mpr (hDc_selfC p₀.1 p₀.2 hp₀_bad.1.1 hp₀_bad.1.2).1) (half_pos hδ_inj_pos))
        have hr_le_R : r ≤ (R - ‖p₀.1.1‖) / 2 := (min_le_left _ _).trans (hr_raw_le.trans (min_le_left _ _))
        have hr_le_inj : r ≤ δ_inj / 2 := (min_le_left _ _).trans (hr_raw_le.trans (min_le_right _ _))
        have hr_le_other : ∀ q : Others, r ≤ dist p₀.1 q.1 / 2 := fun q => (min_le_left _ _).trans (hr_raw_other q)
        let r₀_supp : ℝ := ‖p₀.1.1‖ + 3 / 4 * r
        have hr₀_pos : 0 < r₀_supp := by dsimp only [r₀_supp]; linarith [norm_nonneg p₀.1.1]
        have hr₀_lt : r₀_supp < R := by dsimp only [r₀_supp]; linarith
        have hcore_eq : ∀ u : ClosedD2, Dc.extMap (euc2ProdToEuc4 (u.1, 0)) = Dc.core u := fun u =>
          Dc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        obtain ⟨ε_Z, hε_Z_pos, hε_Z_spec⟩ := p1bStep3_compact_avoid_closed
          (F := fun zv : ClosedD2 × Euc 2 => Dc.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
          (Dc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
            ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
          hZ_fin.isClosed (fun x => by rw [hcore_eq]; exact Set.disjoint_left.mp hDc_Z (mem_range_self x))
        have : Fintype DP := hDP_fin.fintype
        let r_box : ℝ := Finset.univ.fold min (min (r / 4) ((R - ‖p₀.1.1‖) / 4))
          (fun p : DP => min (R - ‖p.1.1.1‖) (R - ‖p.1.2.1‖))
        obtain ⟨hr_box_pos, hr_box_le0, hr_box_le_p⟩ := p1bStep3_finset_fold_min
          (min (r / 4) ((R - ‖p₀.1.1‖) / 4))
          (fun p : DP => min (R - ‖p.1.1.1‖) (R - ‖p.1.2.1‖))
          (lt_min (by linarith) (by linarith))
          (fun p => lt_min (sub_pos.mpr (hDc_selfC p.1.1 p.1.2 p.2.1 p.2.2).1)
            (sub_pos.mpr (hDc_selfC p.1.1 p.1.2 p.2.1 p.2.2).2))
        let K_out : Set (ClosedD2 × ClosedD2) :=
          {z : ClosedD2 × ClosedD2 | δ_inj ≤ ‖z.1.1 - z.2.1‖} \ (⋃ p ∈ DP, Metric.ball p r_box)
        have hK_out_cpt : IsCompact K_out :=
          (isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub
            (continuous_subtype_val.comp continuous_snd)).norm)).isCompact.diff
            (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
        obtain ⟨ε_box, hε_box_pos, hε_box_spec⟩ := p1bStep3_compact_compl_disjoint
          (F₁ := fun zv : ClosedD2 × Euc 2 => Dc.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
          (F₂ := fun zv : ClosedD2 × Euc 2 => Dc.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
          (Dc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
            ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
          (Dc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
            ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
          hK_out_cpt
          (fun z hz hEq => by
            have hne : z.1 ≠ z.2 := fun h => by
              have hge : δ_inj ≤ ‖z.1.1 - z.2.1‖ := hz.1; rw [h, sub_self, norm_zero] at hge; linarith
            rw [hcore_eq, hcore_eq] at hEq
            exact hz.2 (Set.mem_iUnion₂.mpr ⟨z, ⟨hne, hEq⟩, Metric.mem_ball_self hr_box_pos⟩))
        let W_dp : Set M := (fun p : ClosedD2 × ClosedD2 => Dc.core p.1) '' DP
        let W_E : Set M := ⋃ j : Fin mE, (fun p : ClosedD2 × ClosedD2 => Dc.core p.1) ''
          {p : ClosedD2 × ClosedD2 | Dc.core p.1 = (E j).core p.2}
        let W_all : Set M := W_dp ∪ W_E
        have hW_dp_fin : W_dp.Finite := hDP_fin.image _
        have hW_all_fin : W_all.Finite := hW_dp_fin.union (Set.finite_iUnion fun j => (hE_fin j).image _)
        let A_tr : Set ClosedD2 := {x : ClosedD2 | r / 2 ≤ ‖x.1 - p₀.1.1‖ ∧ ‖x.1 - p₀.1.1‖ ≤ 3 / 4 * r}
        have : CompactSpace A_tr := isCompact_iff_compactSpace.mp
          (((isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)).inter
            (isClosed_le ((continuous_subtype_val.sub continuous_const).norm) continuous_const)).isCompact)
        obtain ⟨ε_tr, hε_tr_pos, hε_tr_spec⟩ := p1bStep3_compact_avoid_closed
          (F := fun zv : A_tr × Euc 2 => Dc.extMap (euc2ProdToEuc4 (zv.1.1.1, zv.2)))
          (Dc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
            (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd)))
          hW_dp_fin.isClosed
          (fun x hmem => by
            rw [hcore_eq] at hmem; obtain ⟨q, hqDP, hqEq⟩ := hmem
            have hx_P : x.1 ∈ P_self := by
              by_cases hxq : x.1 = q.1
              · exact hxq ▸ ⟨q, hqDP, rfl⟩
              · exact ⟨(x.1, q.1), ⟨hxq, hqEq.symm⟩, rfl⟩
            by_cases h0 : x.1 = p₀.1
            · have hx1 : r / 2 ≤ ‖x.1.1 - p₀.1.1‖ := x.2.1; rw [h0, sub_self, norm_zero] at hx1; linarith
            · have hle := hr_le_other ⟨x.1, hx_P, h0⟩
              have hdist : dist p₀.1 x.1 = ‖x.1.1 - p₀.1.1‖ := by rw [dist_comm, Subtype.dist_eq, dist_eq_norm]
              linarith [x.2.2])
        let ε_E_all : ℝ := Finset.univ.fold min (1 : ℝ) ε_E
        obtain ⟨hε_E_all_pos, _, hε_E_all_le⟩ := p1bStep3_finset_fold_min (1 : ℝ) ε_E zero_lt_one hε_E_pos
        let ε_all : ℝ := min (min (min ε_self ε_inj) ε_E_all) (min (min ε_Z ε_box) (min ε_tr (ρ / 4)))
        have hε_all_pos : 0 < ε_all :=
          lt_min (lt_min (lt_min hε_self_pos hε_inj_pos) hε_E_all_pos)
            (lt_min (lt_min hε_Z_pos hε_box_pos) (lt_min hε_tr_pos (by linarith)))
        obtain ⟨B_bump, _, hB_le⟩ := radialBump2D_fderiv_bounded p₀.1.1 hr_pos
        let η : ℝ := min ε_all (ε_all / (B_bump + 1))
        have hη_pos : 0 < η := lt_min hε_all_pos (div_pos hε_all_pos (by linarith [norm_nonneg (fderiv ℝ (radialBump2D p₀.1.1 r) 0), hB_le 0]))
        have hK0_D2 : ∀ u ∈ Metric.closedBall p₀.1.1 (r / 2), u ∈ ClosedD2 := fun u hu => by
          rw [ClosedD2, mem_closedBall_zero_iff]
          have h1 : ‖u - p₀.1.1‖ ≤ r / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
          have htr := norm_add_le (u - p₀.1.1) p₀.1.1; rw [sub_add_cancel] at htr; linarith
        obtain ⟨cv, hcv_lt, _, hcv_avoid⟩ := exists_small_normal_shift_transverse_and_avoiding
          Dc.contMDiff_extMap (isCompact_closedBall p₀.1.1 (r / 2))
          (fun u hu => hDc_bij (⟨u, hK0_D2 u hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩))
          (m := 0) (V := Fin.elim0) (surf := Fin.elim0) (fun j => j.elim0) (fun j => j.elim0)
          hW_all_fin hη_pos
        let φ : Euc 2 → Euc 2 := fun u => radialBump2D p₀.1.1 r u • cv
        have hφ_cd : ContDiff ℝ ∞ φ := (radialBump2D_contDiff p₀.1.1 r).smul contDiff_const
        have hφ_supp : ∀ u : Euc 2, r₀_supp < ‖u‖ → φ u = 0 := fun u hu => by
          have hge : 3 / 4 * r ≤ ‖u - p₀.1.1‖ := by
            have htr := norm_add_le (u - p₀.1.1) p₀.1.1; rw [sub_add_cancel] at htr; dsimp only [r₀_supp] at hu; linarith
          dsimp only [φ]; rw [radialBump2D_zero_of_ge hr_pos hge, zero_smul]
        have hφ_norm : ∀ u : Euc 2, ‖φ u‖ < ε_all := fun u => by
          have hIcc := radialBump2D_mem_Icc p₀.1.1 r u
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hIcc.1]
          nlinarith [lt_of_lt_of_le hcv_lt (min_le_left _ _), norm_nonneg cv]
        have hφ_fd : ∀ u : Euc 2, ‖fderiv ℝ φ u‖ < ε_all := fun u => by
          have h1 := p1bStep3_fderiv_smul_norm_le (radialBump2D_contDiff p₀.1.1 r) cv u
          have hc2 : ‖cv‖ < ε_all / (B_bump + 1) := lt_of_lt_of_le hcv_lt (min_le_right _ _)
          have hB1 : 0 < B_bump + 1 := by linarith [norm_nonneg (fderiv ℝ (radialBump2D p₀.1.1 r) 0), hB_le 0]
          calc ‖fderiv ℝ φ u‖ ≤ ‖fderiv ℝ (radialBump2D p₀.1.1 r) u‖ * ‖cv‖ := h1
            _ ≤ B_bump * ‖cv‖ := mul_le_mul_of_nonneg_right (hB_le u) (norm_nonneg cv)
            _ ≤ (B_bump + 1) * ‖cv‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg cv)
            _ < (B_bump + 1) * (ε_all / (B_bump + 1)) := mul_lt_mul_of_pos_left hc2 hB1
            _ = ε_all := mul_div_cancel₀ _ hB1.ne'
        have hφ_rho : ∀ u : Euc 2, ‖φ u‖ ≤ ρ / 4 := fun u =>
          (hφ_norm u).le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        have hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4 := fun u => (hφ_rho u).trans (by linarith)
        let D₁ := collarShearDisc Dc hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hDc_bij
        have hD₁_core := collarShearDisc_core_eq Dc hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hDc_bij
        have hD₁_sub := collarShearDisc_range_subset Dc hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hDc_bij
        have hD₁_thin_sub : Set.range (p1bStep3_thinDisc D₁ hρ0 hρ1).framing ⊆
            Set.range (p1bStep3_thinDisc Dc hρ0 hρ1).framing := by
          let ψ : Euc 2 → Euc 2 := fun u => ρ⁻¹ • φ u
          have hψ_cd : ContDiff ℝ ∞ ψ := hφ_cd.const_smul ρ⁻¹
          have hψ_supp : ∀ u : Euc 2, r₀_supp < ‖u‖ → ψ u = 0 := fun u hu => by simp [ψ, hφ_supp u hu]
          have hψ_bd : ∀ u : Euc 2, ‖ψ u‖ ≤ 1 / 4 := fun u => by
            dsimp only [ψ]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ0.le)]
            rw [inv_mul_le_iff₀ hρ0]; linarith [hφ_rho u]
          have hφ_eq : (fun u => ρ • ψ u) = φ := by funext u; dsimp only [ψ]; rw [smul_inv_smul₀ hρ0.ne']
          have hcomm := (p1bStep3_thinDisc_collarShear_eq Dc hρ0 hρ1 hDc_bij hr₀_pos hr₀_lt hR_le ψ hψ_cd hψ_supp hψ_bd).2.1
          have hD₁_eq : (p1bStep3_thinDisc D₁ hρ0 hρ1).framing =
              (collarShearDisc (p1bStep3_thinDisc Dc hρ0 hρ1) hr₀_pos hr₀_lt hR_le ψ hψ_cd hψ_supp hψ_bd
                (p1bStep3_thinDisc_bij_fderiv Dc hρ0 hρ1 hDc_bij)).framing := by
            convert hcomm using 2; simp only [D₁, hφ_eq]
          rw [hD₁_eq]
          exact collarShearDisc_range_subset (p1bStep3_thinDisc Dc hρ0 hρ1) hr₀_pos hr₀_lt hR_le ψ hψ_cd hψ_supp hψ_bd
            (p1bStep3_thinDisc_bij_fderiv Dc hρ0 hρ1 hDc_bij)
        have hD₁_int := collarShearDisc_int_subset Dc hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hDc_bij
        have hD₁_openB := collarShearDisc_openBase_subset Dc hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hDc_bij
        have hD₁_bij := collarShearDisc_bijective_fderiv Dc hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hDc_bij
        have hD₁_ext : ∀ u v : Euc 2, R ≤ ‖u‖ → D₁.extMap (euc2ProdToEuc4 (u, v)) = Dc.extMap (euc2ProdToEuc4 (u, v)) :=
          fun _ _ hu => collarShearDisc_extMap_eq_of_norm_ge Dc hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hDc_bij hu
        have hD₁_col : ∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → D₁.framing p = Dc.framing p :=
          fun p hp => collarShearDisc_framing_eq_of_norm_ge Dc hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hDc_bij hp
        obtain ⟨e1_self, he1_self⟩ := hstab_self hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd fun u _ =>
          ⟨lt_of_lt_of_le (hφ_norm u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
           lt_of_lt_of_le (hφ_fd u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))⟩
        choose e1_E he1_E using fun j : Fin mE => hstab_E j hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd fun u _ =>
          ⟨lt_of_lt_of_le (hφ_norm u) (((min_le_left _ _).trans (min_le_right _ _)).trans (hε_E_all_le j)),
           lt_of_lt_of_le (hφ_fd u) (((min_le_left _ _).trans (min_le_right _ _)).trans (hε_E_all_le j))⟩
        have hD₁_in_box : ∀ z : ClosedD2 × ClosedD2, z.1 ≠ z.2 → D₁.core z.1 = D₁.core z.2 →
            ∃ p ∈ DP, z ∈ Metric.ball p r_box := fun z hne hEq => by
          have hsep : δ_inj ≤ ‖z.1.1 - z.2.1‖ := by
            by_contra hlt; push Not at hlt; rw [hD₁_core z.1, hD₁_core z.2] at hEq
            exact hinj φ hφ_cd
              (fun u _ => lt_of_lt_of_le (hφ_norm u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
              (fun u _ => lt_of_lt_of_le (hφ_fd u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
              z.1 z.2 hlt hne hEq
          by_contra hnot
          rw [hD₁_core z.1, hD₁_core z.2] at hEq
          exact hε_box_spec z ⟨hsep, fun hm => by obtain ⟨p, hp, hzp⟩ := Set.mem_iUnion₂.mp hm; exact hnot ⟨p, hp, hzp⟩⟩
            (φ z.1.1) (φ z.2.1)
            (lt_of_lt_of_le (hφ_norm z.1.1) ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
            (lt_of_lt_of_le (hφ_norm z.2.1) ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))) hEq
        have hD₁_selfC : ∀ x y : ClosedD2, x ≠ y → D₁.core x = D₁.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R := fun x y hne hEq => by
          obtain ⟨p, hp, hzp⟩ := hD₁_in_box (x, y) hne hEq
          have hdist := Metric.mem_ball.mp hzp
          have hle := hr_box_le_p ⟨p, hp⟩
          have htr1 : ‖x.1‖ ≤ ‖p.1.1‖ + dist x.1 p.1.1 := by
            rw [dist_eq_norm]; have := norm_add_le (x.1 - p.1.1) p.1.1; rw [sub_add_cancel] at this; linarith
          have htr2 : ‖y.1‖ ≤ ‖p.2.1‖ + dist y.1 p.2.1 := by
            rw [dist_eq_norm]; have := norm_add_le (y.1 - p.2.1) p.2.1; rw [sub_add_cancel] at this; linarith
          have hdx : dist x.1 p.1.1 < r_box := by simpa [Subtype.dist_eq] using lt_of_le_of_lt (le_max_left _ _) hdist
          have hdy : dist y.1 p.2.1 < r_box := by simpa [Subtype.dist_eq] using lt_of_le_of_lt (le_max_right _ _) hdist
          exact ⟨by linarith [le_trans hle (min_le_left _ _)],
            by linarith [le_trans hle (min_le_right _ _)]⟩
        have hD₁_bdyE : ∀ (j : Fin mE) (p : StandardHandle) (y : BoundaryS1),
            (p1bStep3_thinDisc D₁ hρ0 hρ1).framing p ≠ (E j).core (boundaryS1ToD2 y) := by
          intro j p y hEq
          obtain ⟨q, hq⟩ := hD₁_thin_sub ⟨p, rfl⟩
          exact hDc_bdyE j q y (hq.trans hEq)
        have hD₁_EC : ∀ (j : Fin mE) (x y : ClosedD2), D₁.core x = (E j).core y → ‖x.1‖ < R ∧ ‖y.1‖ < 1 := fun j x y hEq => by
          constructor
          · by_contra hge; push Not at hge
            exact not_lt.mpr hge (hDc_EC j x y ((hD₁_col (x, ⟨0, mem_closedBall_self zero_le_one⟩) hge).symm.trans hEq)).1
          · by_contra hge
            have h1 : ‖y.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp y.2) (not_lt.mp hge)
            let yb : BoundaryS1 := ⟨y.1, mem_sphere_zero_iff_norm.mpr h1⟩
            have hc : D₁.core x = (p1bStep3_thinDisc D₁ hρ0 hρ1).framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) := by
              rw [← p1bStep3_thinDisc_core_eq D₁ hρ0 hρ1]; rfl
            exact hD₁_bdyE j (x, ⟨0, mem_closedBall_self zero_le_one⟩) yb (hc.symm.trans hEq)
        have hD₁_Z : Disjoint (Set.range D₁.core) Z_avoid := by
          rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hxZ; rw [hD₁_core x] at hxZ
          exact hε_Z_spec x (φ x.1)
            (lt_of_lt_of_le (hφ_norm x.1) ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))) hxZ
        have hD₁_self : ∀ x y : ClosedD2, x ≠ y → D₁.core x = D₁.core y →
            manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₁) x.1 y.1 ≠ 0 := fun x y hne hEq => by
          let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D₁.core p.1 = D₁.core p.2} := ⟨(x, y), hne, hEq⟩
          have h := he1_self (e1_self.symm q)
          have hq : e1_self (e1_self.symm q) = q := e1_self.apply_symm_apply q
          rw [hq] at h; rw [h]
          exact hDc_self _ _ (e1_self.symm q).2.1 (e1_self.symm q).2.2
        have hD₁_E : ∀ (j : Fin mE) (x y : ClosedD2), D₁.core x = (E j).core y →
            manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D (E j)) x.1 y.1 ≠ 0 := fun j x y hEq => by
          let q : {p : ClosedD2 × ClosedD2 | D₁.core p.1 = (E j).core p.2} := ⟨(x, y), hEq⟩
          have h := he1_E j ((e1_E j).symm q)
          have hq : (e1_E j) ((e1_E j).symm q) = q := (e1_E j).apply_symm_apply q
          rw [hq] at h; rw [h]
          exact hDc_E j _ _ ((e1_E j).symm q).2
        have hD₁_out_eq : ∀ u : ClosedD2, 3 / 4 * r ≤ ‖u.1 - p₀.1.1‖ → D₁.core u = Dc.core u := fun u hu => by
          rw [hD₁_core u]; dsimp only [φ]; rw [radialBump2D_zero_of_ge hr_pos hu, zero_smul]; exact hcore_eq u
        have hD₁_moved_avoid_Wall : ∀ u : ClosedD2, ‖u.1 - p₀.1.1‖ ≤ r / 2 → D₁.core u ∉ W_all := fun u hu => by
          rw [hD₁_core u]; dsimp only [φ]; rw [radialBump2D_one_of_le hr_pos hu, one_smul]
          exact hcv_avoid u.1 (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu)
        have hD₁_tr_avoid_Wdp : ∀ u : ClosedD2, r / 2 ≤ ‖u.1 - p₀.1.1‖ → ‖u.1 - p₀.1.1‖ ≤ 3 / 4 * r →
            D₁.core u ∉ W_dp := fun u h1 h2 => by
          rw [hD₁_core u]
          exact hε_tr_spec ⟨u, h1, h2⟩ (φ u.1)
            (lt_of_lt_of_le (hφ_norm u.1) ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
        have hbad1_sub : {z | isBad D₁ z} ⊆ {p | isBad Dc p} \ {p₀} := by
          intro z hz
          obtain ⟨p, hpDP, hzp⟩ := hD₁_in_box z hz.1.1 hz.1.2
          have hdist_p := Metric.mem_ball.mp hzp
          have hd1 : ‖z.1.1 - p.1.1‖ < r / 4 := by
            have : dist z.1 p.1 < r_box := lt_of_le_of_lt (le_max_left _ _) hdist_p
            rw [Subtype.dist_eq, dist_eq_norm] at this; linarith [hr_box_le0, min_le_left (r / 4) ((R - ‖p₀.1.1‖) / 4)]
          have hd2 : ‖z.2.1 - p.2.1‖ < r / 4 := by
            have : dist z.2 p.2 < r_box := lt_of_le_of_lt (le_max_right _ _) hdist_p
            rw [Subtype.dist_eq, dist_eq_norm] at this; linarith [hr_box_le0, min_le_left (r / 4) ((R - ‖p₀.1.1‖) / 4)]
          have hnot_near : ∀ (a b : ClosedD2), a ≠ b → D₁.core a = D₁.core b → ‖a.1 - p₀.1.1‖ < r / 4 →
              ¬ ((∃ x₃ : ClosedD2, x₃ ≠ a ∧ x₃ ≠ b ∧ D₁.core a = D₁.core x₃) ∨
                 (∃ (j : Fin mE) (y : ClosedD2), D₁.core a = (E j).core y)) := by
            intro a b hab hEqab ha_near h3
            have hfar_of_ne : ∀ c : ClosedD2, a ≠ c → D₁.core a = D₁.core c → 3 / 4 * r ≤ ‖c.1 - p₀.1.1‖ := fun c hac hEqac => by
              have hsep : δ_inj ≤ ‖a.1 - c.1‖ := by
                by_contra hlt; push Not at hlt; rw [hD₁_core a, hD₁_core c] at hEqac
                exact hinj φ hφ_cd
                  (fun u _ => lt_of_lt_of_le (hφ_norm u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
                  (fun u _ => lt_of_lt_of_le (hφ_fd u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
                  a c hlt hac hEqac
              have htri := norm_add_le (a.1 - p₀.1.1) (p₀.1.1 - c.1)
              rw [sub_add_sub_cancel, norm_sub_rev p₀.1.1 c.1] at htri; linarith [hr_le_inj]
            have hDb : D₁.core b = Dc.core b := hD₁_out_eq b (hfar_of_ne b hab hEqab)
            rcases h3 with ⟨x₃, hx3a, hx3b, hEq3⟩ | ⟨j, y, hEqE⟩
            · have hDx3 : D₁.core x₃ = Dc.core x₃ := hD₁_out_eq x₃ (hfar_of_ne x₃ hx3a.symm hEq3)
              exact hD₁_moved_avoid_Wall a (by linarith) (Or.inl (by
                rw [hEqab, hDb]; exact ⟨(b, x₃), ⟨hx3b.symm, hDb.symm.trans (hEqab.symm.trans (hEq3.trans hDx3))⟩, rfl⟩))
            · exact hD₁_moved_avoid_Wall a (by linarith) (Or.inr (Set.mem_iUnion.mpr ⟨j, (b, y),
                hDb.symm.trans (hEqab.symm.trans hEqE), hDb.symm.trans hEqab.symm⟩))
          have hp1_ne : p.1 ≠ p₀.1 := fun h => by rw [h] at hd1; exact hnot_near z.1 z.2 hz.1.1 hz.1.2 hd1 hz.2
          have hp2_ne : p.2 ≠ p₀.1 := fun h => by
            rw [h] at hd2
            refine hnot_near z.2 z.1 hz.1.1.symm hz.1.2.symm hd2 ?_
            rcases hz.2 with ⟨x₃, h1, h2, h3⟩ | ⟨j, y, hE⟩
            · exact Or.inl ⟨x₃, h2, h1, hz.1.2.symm.trans h3⟩
            · exact Or.inr ⟨j, y, hz.1.2.symm.trans hE⟩
          have hz1_far : 3 / 4 * r ≤ ‖z.1.1 - p₀.1.1‖ := by
            have h1 := hr_le_other ⟨p.1, ⟨p, hpDP, rfl⟩, hp1_ne⟩
            have hdist : dist p₀.1 p.1 = ‖p.1.1 - p₀.1.1‖ := by rw [dist_comm, Subtype.dist_eq, dist_eq_norm]
            rw [hdist] at h1
            have htri := norm_add_le (p.1.1 - z.1.1) (z.1.1 - p₀.1.1); rw [sub_add_sub_cancel, norm_sub_rev p.1.1 z.1.1] at htri; linarith
          have hz2_far : 3 / 4 * r ≤ ‖z.2.1 - p₀.1.1‖ := by
            have h1 := hr_le_other ⟨p.2, ⟨(p.2, p.1), ⟨hpDP.1.symm, hpDP.2.symm⟩, rfl⟩, hp2_ne⟩
            have hdist : dist p₀.1 p.2 = ‖p.2.1 - p₀.1.1‖ := by rw [dist_comm, Subtype.dist_eq, dist_eq_norm]
            rw [hdist] at h1
            have htri := norm_add_le (p.2.1 - z.2.1) (z.2.1 - p₀.1.1); rw [sub_add_sub_cancel, norm_sub_rev p.2.1 z.2.1] at htri; linarith
          have hDz1 : D₁.core z.1 = Dc.core z.1 := hD₁_out_eq z.1 hz1_far
          have hDz2 : D₁.core z.2 = Dc.core z.2 := hD₁_out_eq z.2 hz2_far
          have hz_ne_p0 : z ≠ p₀ := fun h => by rw [h, sub_self, norm_zero] at hz1_far; linarith
          refine ⟨⟨⟨hz.1.1, hDz1.symm.trans (hz.1.2.trans hDz2)⟩, ?_⟩, hz_ne_p0⟩
          rcases hz.2 with ⟨x₃, hx31, hx32, hEq3⟩ | ⟨j, y, hEqE⟩
          · by_cases hx3_far : 3 / 4 * r ≤ ‖x₃.1 - p₀.1.1‖
            · exact Or.inl ⟨x₃, hx31, hx32, hDz1.symm.trans (hEq3.trans (hD₁_out_eq x₃ hx3_far))⟩
            · push Not at hx3_far
              have hmem_Wdp : D₁.core x₃ ∈ W_dp := by
                rw [← hEq3, hDz1]; exact ⟨z, ⟨hz.1.1, hDz1.symm.trans (hz.1.2.trans hDz2)⟩, rfl⟩
              by_cases hx3_mid : ‖x₃.1 - p₀.1.1‖ ≤ r / 2
              · exact False.elim (hD₁_moved_avoid_Wall x₃ hx3_mid (Or.inl hmem_Wdp))
              · exact False.elim (hD₁_tr_avoid_Wdp x₃ (le_of_not_ge hx3_mid) hx3_far.le hmem_Wdp)
          · exact Or.inr ⟨j, y, hDz1.symm.trans hEqE⟩
        have hcard1 : {z | isBad D₁ z}.ncard ≤ k := by
          have hlt : {z | isBad D₁ z}.ncard < {p | isBad Dc p}.ncard := by
            calc {z | isBad D₁ z}.ncard ≤ ({p | isBad Dc p} \ {p₀}).ncard := Set.ncard_le_ncard hbad1_sub hbad_fin.sdiff
              _ < {p | isBad Dc p}.ncard :=
                Set.ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨Set.sdiff_subset, fun h => (h ▸ hp₀_bad).2 rfl⟩) hbad_fin
          omega
        obtain ⟨D₂, h2_sub, h2_thin, h2_int, h2_openB, h2_ext, h2_bij, h2_selfC, h2_EC, h2_Z,
            ⟨e2_self, he2_self⟩, h2_E, h2_no3, h2_noE⟩ :=
          ih D₁ hD₁_bij hD₁_selfC hD₁_EC hD₁_bdyE hD₁_Z hD₁_self hD₁_E hcard1
        refine ⟨D₂, h2_sub.trans hD₁_sub, h2_thin.trans hD₁_thin_sub, h2_int.trans hD₁_int,
          h2_openB.trans hD₁_openB, fun u v hu => (h2_ext u v hu).trans (hD₁_ext u v hu),
          h2_bij, h2_selfC, h2_EC, h2_Z,
          ⟨e1_self.trans e2_self, fun p => (he2_self (e1_self p)).trans (he1_self p)⟩,
          fun j => by
            obtain ⟨e2, he2⟩ := h2_E j
            exact ⟨(e1_E j).trans e2, fun p => (he2 (e1_E j p)).trans (he1_E j p)⟩,
          h2_no3, h2_noE⟩
      · have hbad_empty : {p | isBad Dc p} = ∅ := Set.not_nonempty_iff_eq_empty.mp hne_bad
        refine ⟨Dc, Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl, fun _ _ _ => rfl, hDc_bij,
          hDc_selfC, hDc_EC, hDc_Z, ⟨Equiv.refl _, fun _ => rfl⟩, fun j => ⟨Equiv.refl _, fun _ => rfl⟩, ?_, ?_⟩
        · intro x₁ x₂ x₃ h12 h13 h23 hEq12 hEq13
          exact Set.notMem_empty (x₁, x₂) (hbad_empty ▸ ⟨⟨h12, hEq12⟩, Or.inl ⟨x₃, h13.symm, h23.symm, hEq13⟩⟩)
        · intro j x₁ x₂ y h12 hEq12 hEqE
          exact Set.notMem_empty (x₁, x₂) (hbad_empty ▸ ⟨⟨h12, hEq12⟩, Or.inr ⟨j, y, hEqE⟩⟩)
  exact hmain {p | isBad D p}.ncard D hD_bij hD_self_central hD_E_central hD_avoid_bdyE
    hdisj_Z htransv_self htransv_E le_rfl

end EliminateBadSelfDPExtMap

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_terminalBoundary_pw
#print axioms Poincare4DModern.Core.p1bStep3_thinDisc_collarShear_eq
#print axioms Poincare4DModern.Core.p1bStep3_collar_of_extMap_eq_norm_ge
#print axioms Poincare4DModern.Core.p1bStep3_eliminate_bad_self_dp_extMap
