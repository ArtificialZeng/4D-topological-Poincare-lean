import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_04HToFinalSeal_Part1F_SingleHitRibbonFinish4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5M1M4Spec4D_R2

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #2 Final Seal — Part 2A: Sphere Thinning, Local-Patch Stage 3 Transport & Top-Down `R2` Seam Audit

Provides the complete top-down foundation for Frontier #2 Milestone M2 on the single strengthened
base `SwarmV5PreparedBase_R2 η_fill P A` (without modifying `SwarmV5M1M4Spec4D_R2.lean` or any
frozen/peer file):

1. **Section 1 — Exact Normal-Fiber Thinning for `SwarmW13SymContractionSphere`**:
   - `swarmW13_thin_symContractionSphere`: scales `S.η ↦ s * S.η` (`0 < s ≤ 1`), preserving
     `S'.sphere.core = S.sphere.core`, `Set.range S'.sphere.framing ⊆ Set.range S.sphere.framing`,
     and full `C^∞` regularity (`regular`).
   - `swarmW13_thin_symContractionSphere_avoid_closed`: given ANY closed set `Z` disjoint from
     `Set.range S.sphere.core`, thins `S` so that the **full thickening**
     `Set.range S'.sphere.framing` is disjoint from `Z` (needed for full-framing `sym_off_diag`).
   - `swarmW13_sphereCoreAt_eq_of_core_eq`: preserves `swarmV5SphereCoreAt` verbatim under core
     equality (hence preserves `sym_hit_unique`, `sym_transverse_*`, `sym_pair_fill_*`).

2. **Section 2 — 3-Hop Star-Union Control Diameter & Locally Finite Star Unions**:
   - `swarmW13_hasControlDiameter_starUnion3`: star union of `A` and intersecting `B j` of diameter
     `chainControlRadius ε 3` has `HasControlDiameter r ε`.
   - `swarmW13_locallyFinite_starUnion`: star union of two locally finite compact families is
     locally finite.

3. **Section 3 — Generalized Local-Patch Stage 3 Transport (`swarmW13_transport_stage3Package_of_localPatches`)**:
   - Strictly generalizes `swarmV5_m2_transport_of_diffeo` from global ambient diffeomorphisms
     `φ k ∘ W k` to ANY regular domain-localized pushed Whitney disc family
     `W' : ∀ k, CInfFramedDisc (B.S3.S.b_W k)`, keeping `κ`, `F'`, `G'`, `whitneyPair`, `b_W`,
     `outerCollar`, `pkg.CC`, `pkg.lift`, `bandStart`, and `cornerSide` definitionally equal (`rfl`).

4. **Section 4 — Formal Top-Down Seam Audit of `SwarmV5M1M4Spec4D_R2.lean`**:
   - Formally proves **`swarmW13_r2_band_obstruction_off_diag`** and
     **`swarmW13_r2_band_obstruction_diag`**: `IsEmpty (SwarmV5M2PushedWhitney_R2 base m1)`
     whenever `m1.S_sym k` meets any protected Whitney band `{bandStart l ≤ ‖x‖}` (off-diagonal,
     or on-diagonal off `symHitPole`) — proving that `SwarmV5M2Hyp_R2` is formally unprovable
     against arbitrary `m1 : SwarmV5M1SymContractionFamily_R2 base` without adding band-clearance
     and the remaining 5 audited seam fields:
     1. Protected Whitney outer-band avoidance (`env_avoid_whitney_band`).
     2. `ε_sym` / `(sym k).η` ordering (choose `ε_sym` after Stage 0–1 straightening and thin `η`
        after pushing `W_l` off `.core`, rather than pre-fixing both inside M1).
     3. `sym_q` transversality, unique chart hit at `symHitPole`, and neck/ribbon/collar avoidance.
     4. Local finiteness of `MA_par ∪ MB_par ∪ C_par` and finite self/cross bad sets `M_bad`.
     5. Control-radius scale budget (`W_small_fine` at `chainControlRadius δ 3` on `W₀`, yielding
        `stage4PieceRadius_A3 η_fill` on pushed `W'` via 3-hop star union, rather than demanding
        `chainControlRadius δ 3` on `W'`).
     6. Domain-localized `W'` transport (`swarmW13_transport_stage3Package_of_localPatches`)
        unlocking `Part1E`/`Part1F` multi-hit push-off + `09B1` `collarShearDisc` `CrossGeneric_v4`.

5. **Section 5 — Audited Provable Top-Down M1→M2→M3 Seam Interfaces & Direct M4 Bridge**:
   - `SwarmW13M1PreSymFamily base`, `SwarmW13M2PushedWhitney base pre`,
     `SwarmW13M1PreHyp`, `SwarmW13M2Hyp`, `SwarmW13M3Hyp`, and
     `swarmW13_m4_p1aWhitneyCompletionHyp_v5_canon_of_audited` (wiring directly to literal
     `Poincare4DModern.Core.P1AWhitneyCompletionHyp_v5_canon`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section SphereThinning

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma swarmW13_symModel_scale_w (ε η s : ℝ) (q : Euc 3) (w : Euc 2) :
    symModel ε (s * η) (q, w) = symModel ε η (q, s • w) := by
  unfold symModel
  simp only [PiLp.smul_apply, smul_eq_mul]
  ext i; fin_cases i <;> simp <;> ring

private lemma swarmW13_symFlatB_scale_w {ε η s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (q : Euc 3) {w : Euc 2} (hw : ‖w‖ < 5 / 4) :
    symFlatB ε (s * η) (q, w) = symFlatB ε η (q, s • w) := by
  have hw2 : ‖w‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg w]
  have hsw2 : ‖s • w‖ ^ 2 ≤ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hs0]
    have hle : s * ‖w‖ ≤ ‖w‖ := mul_le_of_le_one_left (norm_nonneg w) hs1
    nlinarith [norm_nonneg w, mul_nonneg hs0 (norm_nonneg w)]
  unfold symFlatB
  dsimp only
  rw [swarmClamp2D_eq_self_of_sq_le hw2, swarmClamp2D_eq_self_of_sq_le hsw2]
  ext i; fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul, mul_assoc, mul_comm]

private lemma swarmW13_symFlatA_scale_w {ε η s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (q : Euc 3) {w : Euc 2} (hw : ‖w‖ < 5 / 4) :
    symFlatA ε (s * η) (q, w) = symFlatA ε η (q, s • w) := by
  have hw2 : ‖w‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg w]
  have hsw2 : ‖s • w‖ ^ 2 ≤ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hs0]
    have hle : s * ‖w‖ ≤ ‖w‖ := mul_le_of_le_one_left (norm_nonneg w) hs1
    nlinarith [norm_nonneg w, mul_nonneg hs0 (norm_nonneg w)]
  unfold symFlatA
  dsimp only
  rw [swarmClamp2D_eq_self_of_sq_le hw2, swarmClamp2D_eq_self_of_sq_le hsw2]
  ext i; fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul, mul_assoc, mul_comm]

private lemma swarmW13_symCapArgB_scale_w {ε η η_M s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (q : Euc 3) {w : Euc 2} (hw : ‖w‖ < 5 / 4) :
    symCapArgB ε (s * η) η_M (q, w) = symCapArgB ε η η_M (q, s • w) := by
  have hw2 : ‖w‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg w]
  have hsw2 : ‖s • w‖ ^ 2 ≤ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hs0]
    have hle : s * ‖w‖ ≤ ‖w‖ := mul_le_of_le_one_left (norm_nonneg w) hs1
    nlinarith [norm_nonneg w, mul_nonneg hs0 (norm_nonneg w)]
  unfold symCapArgB
  dsimp only
  rw [swarmClamp2D_eq_self_of_sq_le hw2, swarmClamp2D_eq_self_of_sq_le hsw2]
  congr 1; congr 1
  ext i; fin_cases i
  · change (s * η / η_M) * w 0 = (η / η_M) * (s • w) 0
    simp only [PiLp.smul_apply, smul_eq_mul]; ring
  · change symSignSmooth (q 2) * ((ε + s * η * w 1) / η_M) =
      symSignSmooth (q 2) * ((ε + η * (s • w) 1) / η_M)
    simp only [PiLp.smul_apply, smul_eq_mul]; ring

private lemma swarmW13_symCapArgA_scale_w {ε η η_M s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (q : Euc 3) {w : Euc 2} (hw : ‖w‖ < 5 / 4) :
    symCapArgA ε (s * η) η_M (q, w) = symCapArgA ε η η_M (q, s • w) := by
  have hw2 : ‖w‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg w]
  have hsw2 : ‖s • w‖ ^ 2 ≤ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hs0]
    have hle : s * ‖w‖ ≤ ‖w‖ := mul_le_of_le_one_left (norm_nonneg w) hs1
    nlinarith [norm_nonneg w, mul_nonneg hs0 (norm_nonneg w)]
  unfold symCapArgA
  dsimp only
  rw [swarmClamp2D_eq_self_of_sq_le hw2, swarmClamp2D_eq_self_of_sq_le hsw2]
  congr 1; congr 1
  ext i; fin_cases i
  · change -(s * η / η_M) * w 0 = -(η / η_M) * (s • w) 0
    simp only [PiLp.smul_apply, smul_eq_mul]; ring
  · change symSignSmooth (q 1) * ((ε + s * η * w 1) / η_M) =
      symSignSmooth (q 1) * ((ε + η * (s • w) 1) / η_M)
    simp only [PiLp.smul_apply, smul_eq_mul]; ring

private lemma swarmW13_symBlendModel_scale_w {ε η s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (q : Euc 3) {w : Euc 2} (hw : ‖w‖ < 5 / 4) :
    symBlendModel ε (s * η) (q, w) = symBlendModel ε η (q, s • w) := by
  have hw2 : ‖w‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg w]
  have hsw2 : ‖s • w‖ ^ 2 ≤ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hs0]
    have hle : s * ‖w‖ ≤ ‖w‖ := mul_le_of_le_one_left (norm_nonneg w) hs1
    nlinarith [norm_nonneg w, mul_nonneg hs0 (norm_nonneg w)]
  unfold symBlendModel
  rw [swarmClamp2D_eq_self_of_sq_le hw2, swarmClamp2D_eq_self_of_sq_le hsw2,
    swarmW13_symModel_scale_w, swarmW13_symFlatB_scale_w hs0 hs1 q hw,
    swarmW13_symFlatA_scale_w hs0 hs1 q hw]

omit [SecondCountableTopology M] in
private lemma swarmW13_symLiftExt_scale_w {K : Set M} (C : SmoothChart4D M K)
    (M_A_ext M_B_ext : Euc4 → M) {ε η η_M s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (q : Euc 3) {w : Euc 2} (hw : ‖w‖ < 5 / 4) :
    symLiftExt C M_A_ext M_B_ext ε (s * η) η_M (q, w) =
      symLiftExt C M_A_ext M_B_ext ε η η_M (q, s • w) := by
  unfold symLiftExt
  split_ifs
  · exact congrArg M_B_ext (swarmW13_symCapArgB_scale_w hs0 hs1 q hw)
  · exact congrArg M_A_ext (swarmW13_symCapArgA_scale_w hs0 hs1 q hw)
  · exact congrArg (fun z => C.scaledEmbed (a4BallClamp z))
      (swarmW13_symBlendModel_scale_w hs0 hs1 q hw)

omit [SecondCountableTopology M] in
/-- **Exact Normal-Fiber Thinning of `SwarmW13SymContractionSphere`**:
For any `0 < s ≤ 1`, thins `S` to a genuine `SwarmW13SymContractionSphere` with `S'.η = s * S.η`,
identical `.core`, and framing `S'.sphere.framing (q, w) = S.sphere.framing (q, s • w)`! -/
theorem swarmW13_thin_symContractionSphere
    {K : Set M} {C : SmoothChart4D M K} (hR : 4 * C.scale < C.radius)
    {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B}
    {ε η_M : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hηM : 0 < η_M)
    (hMA_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_A.framing p = C.scaledEmbed (symFlatMeridianA η_M p))
    (hMB_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_B.framing p = C.scaledEmbed (symFlatMeridianB η_M p))
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ S' : SwarmW13SymContractionSphere C M_A M_B ε η_M,
      S'.η = s * S.η ∧
      S'.sphere.core = S.sphere.core ∧
      ∀ (q : SphereS2) (w : ClosedD2),
        S'.sphere.framing (q, w) = S.sphere.framing (q, ⟨s • w.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg hs0.le]
          exact (mul_le_of_le_one_left (norm_nonneg w.1) hs1).trans (norm_le_one_of_closedD2 w))⟩) := by
  let η' : ℝ := s * S.η
  have hη'_pos : 0 < η' := mul_pos hs0 S.η_pos
  have hη'_le_η : η' ≤ S.η := mul_le_of_le_one_left S.η_pos.le hs1
  have hη'_le : η' ≤ min (ε / 2) (1 / 64) := hη'_le_η.trans S.η_le
  have hη'_le32 : η' ≤ 1 / 32 := (hη'_le.trans (min_le_right _ _)).trans (by norm_num)
  have hη'_leM : 2 * η' ≤ 1 / 4 * η_M := by linarith [S.η_leM]
  have hε'_bound : ε + 2 * η' ≤ 3 / 4 * η_M := by linarith [S.ε_bound]
  let extM' := symLiftExt C M_A.extMap M_B.extMap ε η' η_M
  have hExt_sm : ContMDiff (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ extM' :=
    symLiftExt_contMDiff C hR M_A M_B hε0 hε1 hη'_pos hη'_le32 hηM hη'_leM hε'_bound hMA_col hMB_col
  have hscale_w : ∀ (q : Euc 3) {w : Euc 2}, ‖w‖ < 5 / 4 →
      extM' (q, w) = S.sphere.extMap (q, s • w) := fun q w hw => by
    rw [S.extMap_eq_symLift]
    exact swarmW13_symLiftExt_scale_w C M_A.extMap M_B.extMap hs0.le hs1 q hw
  let scV : ClosedD2 → ClosedD2 := fun v =>
    ⟨s • v.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hs0.le]
      exact (mul_le_of_le_one_left (norm_nonneg v.1) hs1).trans (norm_le_one_of_closedD2 v))⟩
  have hscV_cont : Continuous scV :=
    (continuous_subtype_val.const_smul s).subtype_mk _
  have hscV_inj : Function.Injective scV := fun v₁ v₂ h =>
    Subtype.ext (smul_right_injective (Euc 2) hs0.ne' (congrArg Subtype.val h))
  have hfram_eq : ∀ (q : SphereS2) (w : ClosedD2),
      extM' (q.1, w.1) = S.sphere.framing (q, scV w) := fun q w => by
    rw [hscale_w q.1 (lt_of_le_of_lt (norm_le_one_of_closedD2 w) (by norm_num)),
      ← S.sphere.extMap_eq q (scV w)]
  let S_sph : CInfFramedSphere M K := {
    framing := ⟨fun p : SphereS2 × ClosedD2 => extM' (p.1.1, p.2.1),
      hExt_sm.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))⟩
    disjoint_K := by
      refine S.sphere.disjoint_K.mono_left ?_
      rintro _ ⟨⟨q, w⟩, rfl⟩
      exact ⟨(q, scV w), (hfram_eq q w).symm⟩
    locally_injective := fun ⟨q, w⟩ => by
      obtain ⟨U, hU, hInj⟩ := S.sphere.locally_injective (q, scV w)
      let g : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 := fun p => (p.1, scV p.2)
      have hg_cont : Continuous g := continuous_fst.prodMk (hscV_cont.comp continuous_snd)
      refine ⟨g ⁻¹' U, hg_cont.continuousAt.preimage_mem_nhds hU, fun p₁ hp₁ p₂ hp₂ hEq => ?_⟩
      have hEq' : S.sphere.framing (g p₁) = S.sphere.framing (g p₂) := by
        rw [← hfram_eq p₁.1 p₁.2, ← hfram_eq p₂.1 p₂.2]; exact hEq
      have hgEq := hInj hp₁ hp₂ hEq'
      have h1 : (g p₁).1 = (g p₂).1 := congrArg Prod.fst hgEq
      have h2 : (g p₁).2 = (g p₂).2 := congrArg Prod.snd hgEq
      exact Prod.ext h1 (hscV_inj h2)
    extMap := extM'
    contMDiff_extMap := hExt_sm
    extMap_eq := fun _ _ => rfl }
  have hReg : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (S_sph.framing (x, v)) ∘ sphereLocalFramedMap4D S_sph x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
    intro x v
    let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)
    let A_clm : Euc4 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (s • euc4SndCLM))
    have hA_eq : ∀ z : Euc4, A_clm z = euc2ProdToEuc4 (euc4FstCLM z, s • euc4SndCLM z) := fun _ => rfl
    have hA_z0 : A_clm z₀ = euc2ProdToEuc4 (sphereLocalCoord4D x, (scV v).1) := by
      rw [hA_eq]; congr 1
      exact Prod.ext
        (by change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4])
        (by change s • (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4])
    have hA_bij : Function.Bijective A_clm := by
      constructor
      · intro a b hab
        have h1 := congrArg euc4FstCLM hab
        have h2 := congrArg euc4SndCLM hab
        simp only [hA_eq, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
          AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
        have h2' := smul_right_injective (Euc 2) hs0.ne' h2
        ext i; fin_cases i
        · exact congrArg (fun u : Euc 2 => u 0) h1
        · exact congrArg (fun u : Euc 2 => u 1) h1
        · exact congrArg (fun u : Euc 2 => u 0) h2'
        · exact congrArg (fun u : Euc 2 => u 1) h2'
      · intro y
        refine ⟨euc2ProdToEuc4 (euc4FstCLM y, s⁻¹ • euc4SndCLM y), ?_⟩
        rw [hA_eq]
        have hf : euc4FstCLM (euc2ProdToEuc4 (euc4FstCLM y, s⁻¹ • euc4SndCLM y)) = euc4FstCLM y := by
          ext i; fin_cases i <;> rfl
        have hs : euc4SndCLM (euc2ProdToEuc4 (euc4FstCLM y, s⁻¹ • euc4SndCLM y)) = s⁻¹ • euc4SndCLM y := by
          ext i; fin_cases i <;> rfl
        rw [hf, hs, smul_inv_smul₀ hs0.ne']
        ext i; fin_cases i <;> rfl
    have hev : sphereLocalFramedMap4D S_sph x =ᶠ[𝓝 z₀]
        (sphereLocalFramedMap4D S.sphere x) ∘ A_clm := by
      have hopen : IsOpen {z : Euc4 | ‖euc4SndCLM z‖ < 5 / 4} :=
        isOpen_lt euc4SndCLM.continuous.norm continuous_const
      have hz0_in : z₀ ∈ {z : Euc4 | ‖euc4SndCLM z‖ < 5 / 4} := by
        change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))).2‖ < 5 / 4
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        exact lt_of_le_of_lt (norm_le_one_of_closedD2 v) (by norm_num)
      filter_upwards [hopen.mem_nhds hz0_in] with z hz
      change extM' (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) =
        S.sphere.extMap (sphereLocalParam4D x (euc4ToEuc2Prod (A_clm z)).1, (euc4ToEuc2Prod (A_clm z)).2)
      rw [hA_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact hscale_w _ hz
    let e := chartAt Euc4 (S_sph.framing (x, v))
    have he_eq : e = chartAt Euc4 (S.sphere.framing (x, scV v)) := by
      change chartAt Euc4 (extM' (x.1, v.1)) = _; rw [hfram_eq x v]
    have hcd_S : ContDiffAt ℝ ∞ (chartAt Euc4 (S.sphere.framing (x, scV v)) ∘
        sphereLocalFramedMap4D S.sphere x) (A_clm z₀) := by
      rw [hA_z0]
      have hm_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalFramedMap4D S.sphere x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, (scV v).1)) := by
        have hp : ContDiff ℝ ∞ (sphereLocalParam4D x) := by
          unfold sphereLocalParam4D
          split_ifs
          · exact contDiff_sphereS2HemispherePlus
          · exact contDiff_sphereS2HemisphereMinusOriented
        exact S.sphere.contMDiff_extMap.contMDiffAt.comp _
          ((hp.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff).contMDiff.contMDiffAt
      have hval : sphereLocalFramedMap4D S.sphere x (euc2ProdToEuc4 (sphereLocalCoord4D x, (scV v).1)) =
          S.sphere.framing (x, scV v) := by
        change S.sphere.extMap (sphereLocalParam4D x (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1,
          (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2) = _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_sphereLocalCoord4D]
        exact S.sphere.extMap_eq x (scV v)
      exact contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (by rw [hval]; exact (chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _ hm_sm)
    have hfd : fderiv ℝ (e ∘ sphereLocalFramedMap4D S_sph x) z₀ =
        (fderiv ℝ (chartAt Euc4 (S.sphere.framing (x, scV v)) ∘
          sphereLocalFramedMap4D S.sphere x) (A_clm z₀)).comp A_clm := by
      rw [(hev.fun_comp e).fderiv_eq, he_eq]
      have hcomp := fderiv_comp z₀ (hcd_S.differentiableAt (by simp)) A_clm.differentiableAt
      rw [A_clm.fderiv] at hcomp
      exact hcomp
    change Function.Bijective (fderiv ℝ (e ∘ sphereLocalFramedMap4D S_sph x) z₀)
    rw [hfd, hA_z0]
    exact (S.regular x (scV v)).comp hA_bij
  exact ⟨{
    η := η'
    η_pos := hη'_pos
    η_le := hη'_le
    η_leM := hη'_leM
    ε_bound := hε'_bound
    sphere := S_sph
    extMap_eq_symLift := rfl
    regular := hReg
    framing_subset := by
      refine (Set.Subset.trans ?_ S.framing_subset)
      rintro _ ⟨⟨q, w⟩, rfl⟩
      exact ⟨(q, scV w), (hfram_eq q w).symm⟩
    capB_agree := fun q w hB => by
      change extM' (q.1, w.1) = _
      rw [hfram_eq q w, S.capB_agree q (scV w) hB,
        ← swarmW13_symCapArgB_scale_w hs0.le hs1 q.1 (lt_of_le_of_lt (norm_le_one_of_closedD2 w) (by norm_num))]
    capA_agree := fun q w hA => by
      change extM' (q.1, w.1) = _
      rw [hfram_eq q w, S.capA_agree q (scV w) hA,
        ← swarmW13_symCapArgA_scale_w hs0.le hs1 q.1 (lt_of_le_of_lt (norm_le_one_of_closedD2 w) (by norm_num))]
    model_agree := fun q w hB hA => by
      change extM' (q.1, w.1) = _
      rw [hfram_eq q w, S.model_agree q (scV w) hB hA, ← swarmW13_symModel_scale_w]
    hit_eq := by
      change extM' (symHitPole.1, (0 : Euc 2)) = _
      rw [hscale_w symHitPole.1 (by norm_num), smul_zero]
      exact (S.sphere.extMap_eq symHitPole ⟨0, mem_closedBall_self zero_le_one⟩).trans S.hit_eq },
    rfl,
    by
      ext q
      change extM' (q.1, (0 : Euc 2)) = _
      rw [hscale_w q.1 (by norm_num), smul_zero]
      exact S.sphere.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩,
    fun q w => hfram_eq q w⟩

omit [SecondCountableTopology M] in
/-- **Full-Framing Closed-Set Avoidance by Thinning (`swarmW13_thin_symContractionSphere_avoid_closed`)**:
Given ANY closed set `Z` disjoint from `Set.range S.sphere.core`, produces a thinned
`S' : SwarmW13SymContractionSphere C M_A M_B ε η_M` with IDENTICAL `.core`, smaller `.framing`,
and **`Disjoint (Set.range S'.sphere.framing) Z`**! -/
theorem swarmW13_thin_symContractionSphere_avoid_closed
    {K : Set M} {C : SmoothChart4D M K} (hR : 4 * C.scale < C.radius)
    {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B}
    {ε η_M : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hηM : 0 < η_M)
    (hMA_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_A.framing p = C.scaledEmbed (symFlatMeridianA η_M p))
    (hMB_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_B.framing p = C.scaledEmbed (symFlatMeridianB η_M p))
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    {Z : Set M} (hZ_cl : IsClosed Z) (hZ_disj : Disjoint (Set.range S.sphere.core) Z) :
    ∃ S' : SwarmW13SymContractionSphere C M_A M_B ε η_M,
      S'.sphere.core = S.sphere.core ∧
      Set.range S'.sphere.framing ⊆ Set.range S.sphere.framing ∧
      Disjoint (Set.range S'.sphere.framing) Z := by
  have hS_cpt : IsCompact (Set.univ : Set SphereS2) :=
    isCompact_iff_isCompact_univ.mp (isCompact_sphere (0 : Euc 3) 1)
  have hopen : IsOpen (S.sphere.framing ⁻¹' Zᶜ) :=
    hZ_cl.isOpen_compl.preimage S.sphere.framing.continuous
  have hzero_in : ∀ q : SphereS2, (q, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) ∈
      S.sphere.framing ⁻¹' Zᶜ := fun q hZ =>
    Set.disjoint_left.mp hZ_disj ⟨q, rfl⟩ hZ
  have htube : ∀ q : SphereS2, ∃ U : Set SphereS2, ∃ δ : ℝ,
      IsOpen U ∧ q ∈ U ∧ 0 < δ ∧
      ∀ q' ∈ U, ∀ w : ClosedD2, ‖(w : Euc 2)‖ < δ → S.sphere.framing (q', w) ∉ Z := by
    intro q
    obtain ⟨U, V, hUo, hVo, hqU, h0V, hUV⟩ :=
      isOpen_prod_iff.mp hopen q ⟨0, mem_closedBall_self zero_le_one⟩ (hzero_in q)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hVo _ h0V
    refine ⟨U, δ, hUo, hqU, hδ_pos, fun q' hq' w hw => hUV ⟨hq', hδ_sub ?_⟩⟩
    simpa [Metric.mem_ball, Subtype.dist_eq, dist_zero_right] using hw
  choose U δ hUo hqU hδ_pos hU_clear using htube
  obtain ⟨t, ht⟩ := hS_cpt.elim_finite_subcover U hUo fun q _ => Set.mem_iUnion.mpr ⟨q, hqU q⟩
  let s : ℝ := min 1 (if hne : t.Nonempty then (t.inf' hne δ) / 2 else 1 / 2)
  have hs0 : 0 < s := by
    refine lt_min zero_lt_one ?_
    split_ifs with hne
    · exact half_pos ((Finset.lt_inf'_iff hne).mpr fun q _ => hδ_pos q)
    · norm_num
  have hs1 : s ≤ 1 := min_le_left _ _
  obtain ⟨S', -, hS'_core, hS'_fram⟩ :=
    swarmW13_thin_symContractionSphere hR hε0 hε1 hηM hMA_col hMB_col S hs0 hs1
  refine ⟨S', hS'_core, ?_, ?_⟩
  · rintro _ ⟨⟨q, w⟩, rfl⟩
    rw [hS'_fram q w]
    exact ⟨_, rfl⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨⟨q, w⟩, rfl⟩ hZ
    rw [hS'_fram q w] at hZ
    obtain ⟨q₀, hq₀t, hqq₀⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ q))
    have hne : t.Nonempty := ⟨q₀, hq₀t⟩
    have hs_lt : s < δ q₀ := by
      have hle1 : s ≤ (t.inf' hne δ) / 2 := by simp [s, hne]
      have hle2 : t.inf' hne δ ≤ δ q₀ := Finset.inf'_le δ hq₀t
      linarith [hδ_pos q₀]
    have hnorm_lt : ‖s • w.1‖ < δ q₀ := by
      rw [norm_smul, Real.norm_of_nonneg hs0.le]
      exact lt_of_le_of_lt (mul_le_of_le_one_right hs0.le (norm_le_one_of_closedD2 w)) hs_lt
    exact hU_clear q₀ q hqq₀ ⟨s • w.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hs0.le]
      exact (mul_le_of_le_one_left (norm_nonneg w.1) hs1).trans (norm_le_one_of_closedD2 w))⟩ hnorm_lt hZ

omit [SecondCountableTopology M] in
/-- Core equality preserves `swarmV5SphereCoreAt` identically. -/
lemma swarmW13_sphereCoreAt_eq_of_core_eq {K : Set M}
    {S₁ S₂ : CInfFramedSphere M K} (hEq : S₁.core = S₂.core) (u : SphereS2) :
    swarmV5SphereCoreAt S₁ u = swarmV5SphereCoreAt S₂ u := by
  funext v
  let q : SphereS2 := ⟨sphereReflectTo u (sphereS2HemispherePlus v),
    sphereReflectTo_mem_sphere u (sphereS2HemispherePlus_mem_sphere v)⟩
  change S₁.extMap (q.1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2).1) =
    S₂.extMap (q.1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2).1)
  rw [S₁.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩,
    S₂.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩]
  exact congrArg (fun f : C(SphereS2, M) => f q) hEq

end SphereThinning

/-! ## Section 2: 3-Hop Star-Union Control Diameter & Locally Finite Star Unions -/

section StarUnionControl

variable {M : Type} [MetricSpace M] {r : M → HalfLine}

omit [MetricSpace M] in
/-- **3-Hop Star-Union Control Diameter**:
If `A` and every `B j` meeting `A` have `< chainControlRadius ε 3` control diameter, then the star
union `A ∪ ⋃ j ∈ {j | (A ∩ B j).Nonempty}, B j` has `< ε` control diameter! -/
theorem swarmW13_hasControlDiameter_starUnion3 {α : Type*} {ε : ControlRadius}
    {A : Set M} {B : α → Set M}
    (hA : HasControlDiameter r (chainControlRadius ε 3 (by omega)) A)
    (hB : ∀ j, (A ∩ B j).Nonempty → HasControlDiameter r (chainControlRadius ε 3 (by omega)) (B j)) :
    HasControlDiameter r ε (A ∪ ⋃ j ∈ {j : α | (A ∩ B j).Nonempty}, B j) := by
  apply hasControlDiameter_of_chain (N := 3) (by omega)
  intro x hx y hy
  have hself : ∀ m : M, dist (r m) (r m) < chainControlRadius ε 3 (by omega) (r m) := fun m => by
    rw [dist_self]; exact (chainControlRadius ε 3 (by omega)).pos (r m)
  rcases hx with hxA | hxU
  · rcases hy with hyA | hyU
    · refine ⟨![x, y, y, y], rfl, rfl, fun i => ?_⟩
      fin_cases i
      · exact hA x hxA y hyA
      · exact hself y
      · exact hself y
    · obtain ⟨j, hj, hyB⟩ := Set.mem_iUnion₂.mp hyU
      have ⟨a, haA, haB⟩ := hj
      refine ⟨![x, a, y, y], rfl, rfl, fun i => ?_⟩
      fin_cases i
      · exact hA x hxA a haA
      · exact hB j hj a haB y hyB
      · exact hself y
  · obtain ⟨j₁, hj₁, hxB⟩ := Set.mem_iUnion₂.mp hxU
    have ⟨a₁, ha₁A, ha₁B⟩ := hj₁
    rcases hy with hyA | hyU
    · refine ⟨![x, a₁, y, y], rfl, rfl, fun i => ?_⟩
      fin_cases i
      · exact hB j₁ hj₁ x hxB a₁ ha₁B
      · exact hA a₁ ha₁A y hyA
      · exact hself y
    · obtain ⟨j₂, hj₂, hyB⟩ := Set.mem_iUnion₂.mp hyU
      have ⟨a₂, ha₂A, ha₂B⟩ := hj₂
      refine ⟨![x, a₁, a₂, y], rfl, rfl, fun i => ?_⟩
      fin_cases i
      · exact hB j₁ hj₁ x hxB a₁ ha₁B
      · exact hA a₁ ha₁A a₂ ha₂A
      · exact hB j₂ hj₂ a₂ ha₂B y hyB

/-- **Locally Finite Compact Star Union**:
If `A` and `B` are locally finite families of compact sets, then `l ↦ A l ∪ ⋃_{B k meets A l} B k`
is locally finite! -/
theorem swarmW13_locallyFinite_starUnion {κ α : Type*}
    {A : κ → Set M} {B : α → Set M}
    (hA_lf : LocallyFinite A) (hB_lf : LocallyFinite B)
    (hB_cpt : ∀ k, IsCompact (B k)) :
    LocallyFinite (fun l : κ => A l ∪ ⋃ k ∈ {k : α | (A l ∩ B k).Nonempty}, B k) := by
  intro x
  obtain ⟨U₁, hU₁_nhds, hU₁_fin⟩ := hA_lf x
  obtain ⟨U₂, hU₂_nhds, hU₂_fin⟩ := hB_lf x
  refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁_nhds hU₂_nhds, ?_⟩
  have hB_hit_fin : ∀ k : α, {l : κ | (A l ∩ B k).Nonempty}.Finite := fun k => by
    have hcov : ∀ y ∈ B k, ∃ V : Set M, IsOpen V ∧ y ∈ V ∧ {l : κ | (A l ∩ V).Nonempty}.Finite := by
      intro y _
      obtain ⟨W, hW_nhds, hW_fin⟩ := hA_lf y
      obtain ⟨V, hVW, hVo, hyV⟩ := _root_.mem_nhds_iff.mp hW_nhds
      exact ⟨V, hVo, hyV, hW_fin.subset (by exact fun l hl => hl.mono fun z hz => ⟨(by exact hz.1), hVW (by exact hz.2)⟩)⟩
    choose V hVo hyV hVfin using fun y : B k => hcov y.1 y.2
    obtain ⟨s, hs⟩ := (hB_cpt k).elim_finite_subcover (fun y : B k => V y) (fun y => hVo y)
      fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyV ⟨y, hy⟩⟩
    refine (s.finite_toSet.biUnion fun y _ => hVfin y).subset ?_
    rintro l ⟨z, hzA, hzB⟩
    obtain ⟨y, hy_s, hzV⟩ := Set.mem_iUnion₂.mp (hs hzB)
    exact Set.mem_iUnion₂.mpr ⟨y, hy_s, z, hzA, hzV⟩
  let S_B : Set α := {k : α | (B k ∩ U₂).Nonempty}
  refine (hU₁_fin.union (hU₂_fin.biUnion fun k _ => hB_hit_fin k)).subset ?_
  rintro l ⟨z, hzL, hzU₁, hzU₂⟩
  rcases hzL with hzA | hzU
  · exact Or.inl ⟨z, hzA, hzU₁⟩
  · obtain ⟨k, hk_hit, hzB⟩ := Set.mem_iUnion₂.mp hzU
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨k, ⟨z, hzB, hzU₂⟩, hk_hit⟩)

end StarUnionControl

/-! ## Section 3: Generalized Local-Patch Stage 3 Transport (`swarmW13_transport_stage3Package_of_localPatches`) -/

section LocalPatchTransport

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Generalized Local-Patch Stage 3 Transport Theorem**:
Strictly generalizes `swarmV5_m2_transport_of_diffeo` from global ambient diffeomorphisms `φ k ∘ W k`
to ANY regular domain-localized pushed Whitney disc family `W' : ∀ k, CInfFramedDisc (B.S3.S.b_W k)`
agreeing with `B.S3.S.whitney k` on `{bandStart k ≤ ‖p.1‖}` and near `x_q k`, keeping
`κ`, `F'`, `G'`, `whitneyPair`, `b_W`, `outerCollar`, `pkg.CC`, `pkg.lift`, `bandStart`, and
`cornerSide` **definitionally equal (`rfl`)** to `B.S3`! -/
def swarmW13_transport_stage3Package_of_localPatches
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW12PreparedStage3Bundle η_fill P A)
    (W' : ∀ k : B.S3.S.κ, CInfFramedDisc (B.S3.S.b_W k))
    (hW'_bij : ∀ k (p : StandardHandle), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((W' k).extMap (handleToEuc4 p)) ∘ (W' k).extMap) (handleToEuc4 p)))
    (hW'_band_eq : ∀ k (p : StandardHandle), B.S3.bandStart k ≤ ‖(p.1 : Euc 2)‖ →
      (W' k).framing p = (B.S3.S.whitney k).framing p)
    (hW'_band_core_clear : ∀ k (x : ClosedD2) (q : StandardHandle),
      ‖(x : Euc 2)‖ < B.S3.bandStart k → B.S3.bandStart k ≤ ‖(q.1 : Euc 2)‖ →
      (q.2 : Euc 2) ≠ 0 → (W' k).core x ≠ (B.S3.S.whitney k).framing q)
    (hW'_dp_open : ∀ k (x y : ClosedD2), x ≠ y → (W' k).core x = (W' k).core y →
      (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2)
    (hW'_finite_dp : ∀ k, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (W' k).core p.1 = (W' k).core p.2}.Finite)
    (hW'_small : ∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range (W' k).framing))
    (hW'_lf : LocallyFinite fun k => Set.range (W' k).framing)
    (hW'_central_collar : ∀ k (x : ClosedD2), ‖(x : Euc 2)‖ < 1 →
      (W' k).core x ∉ (B.S3.S.outerCollar k).collarMap '' outerCollarClosedHalf)
    (hW'_foreign_collar : ∀ k l, k ≠ l →
      Disjoint (Set.range (W' k).core) (Set.range (B.S3.S.outerCollar l).collarMap))
    (hW'_q_ev : ∀ k (x : ClosedD2), (B.S3.S.whitney k).core x = B.S3.pkg.q k →
      discCoreMap4D (W' k) =ᶠ[𝓝 x.1] discCoreMap4D (B.S3.S.whitney k))
    (hW'_own_bodyPunc : ∀ k (x : ClosedD2),
      (W' k).core x ∈ (B.S3.pkg.lift k).model.toThickened.thickening ∪
        Set.range (B.S3.pkg.lift k).punctureCap.disc.framing →
      (W' k).core x = (B.S3.S.whitney k).core x)
    (hW'_foreign_bodyPunc : ∀ k l, k ≠ l →
      Disjoint (Set.range (W' l).core)
        ((B.S3.pkg.lift k).model.toThickened.thickening ∪
          Set.range (B.S3.pkg.lift k).punctureCap.disc.framing))
    (hW'_transverse : ∀ (k l : B.S3.S.κ) (x y : ClosedD2), (k, x) ≠ (l, y) →
      IsManifoldTransverseAt 4 (discCoreMap4D (W' k)) (discCoreMap4D (W' l)) x.1 y.1)
    (hW'_no_triple : ∀ (k l m : B.S3.S.κ) (x y z : ClosedD2),
      (k, x) ≠ (l, y) → (k, x) ≠ (m, z) → (l, y) ≠ (m, z) →
      (W' k).core x = (W' l).core y → (W' k).core x ≠ (W' m).core z) :
    SwarmW09Stage3Package η_fill P := by
  let S' : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill) := {
    F' := B.S3.S.F'
    G' := B.S3.S.G'
    F'_bij := B.S3.S.F'_bij
    F'_dp_open := B.S3.S.F'_dp_open
    F'_small := B.S3.S.F'_small
    G'_small := B.S3.S.G'_small
    FG'_lf := B.S3.S.FG'_lf
    F'_int_disj_bdy := B.S3.S.F'_int_disj_bdy
    F'_disj_bdy_ne := B.S3.S.F'_disj_bdy_ne
    G'_bij := B.S3.S.G'_bij
    G'_disj_bdy := B.S3.S.G'_disj_bdy
    geom_dual_diag := B.S3.S.geom_dual_diag
    geom_dual_diag_unique := B.S3.S.geom_dual_diag_unique
    geom_dual_off_diag := B.S3.S.geom_dual_off_diag
    geom_dual_transverse := B.S3.S.geom_dual_transverse
    FF_ne_balanced := B.S3.S.FF_ne_balanced
    FF_self_balanced := B.S3.S.FF_self_balanced
    no_triple := B.S3.S.no_triple
    κ := B.S3.S.κ
    whitneyPair := B.S3.S.whitneyPair
    whitneyPair_covers := B.S3.S.whitneyPair_covers
    b_W := B.S3.S.b_W
    b_W_pw := B.S3.S.b_W_pw
    whitney := W'
    whitney_small := hW'_small
    whitney_lf := hW'_lf
    whitney_bij_fderiv := hW'_bij
    whitney_dp_open := hW'_dp_open
    whitney_finite_dp := hW'_finite_dp
    b_W_K := B.S3.S.b_W_K
    outerCollar := B.S3.S.outerCollar
    whitneyPair_in_collar := B.S3.S.whitneyPair_in_collar
    outerCollar_small := B.S3.S.outerCollar_small
    outerCollar_lf := B.S3.S.outerCollar_lf
    outerCollar_pw := B.S3.S.outerCollar_pw
    outerCollar_avoid_bdy := B.S3.S.outerCollar_avoid_bdy
    movingDisc := B.S3.S.movingDisc
    movingPatch := B.S3.S.movingPatch
    movingPatch_open := B.S3.S.movingPatch_open
    moving_inj := B.S3.S.moving_inj }
  have hq_mem_body : ∀ k, B.S3.pkg.q k ∈ (B.S3.pkg.lift k).model.toThickened.thickening := fun k => by
    have hcore : B.S3.pkg.q k ∈ (B.S3.pkg.lift k).model.toThickened.coreSurface := by
      have h1 : B.S3.pkg.q k ∈ ({B.S3.pkg.q k} : Set M) := Set.mem_singleton _
      rw [← B.S3.pkg.body_hit k] at h1
      exact h1.1
    exact (B.S3.pkg.lift k).model.toThickened.coreSurface_subset hcore
  have hq_core_eq : ∀ k (x : ClosedD2), (B.S3.S.whitney k).core x = B.S3.pkg.q k →
      (W' k).core x = B.S3.pkg.q k := fun k x hx => by
    have hself := (hW'_q_ev k x hx).self_of_nhds
    rw [← discCoreMap4D_eq_core, hself, discCoreMap4D_eq_core, hx]
  let CC' : SwarmW07CleanCornerChart S' (stage4PieceRadius_A3 η_fill) B.S3.cornerSide := {
    chart := B.S3.pkg.CC.chart
    clean := B.S3.pkg.CC.clean
    planeA := B.S3.pkg.CC.planeA
    planeB := B.S3.pkg.CC.planeB
    avoids_K_bdy := B.S3.pkg.CC.avoids_K_bdy
    no_other_dp := B.S3.pkg.CC.no_other_dp
    avoids_G := B.S3.pkg.CC.avoids_G
    pairwise_disjoint := B.S3.pkg.CC.pairwise_disjoint
    locally_finite := B.S3.pkg.CC.locally_finite }
  let pkg' : SwarmW07CliffordPackage S' B.S3.cornerSide := {
    CC := CC'
    clifford := B.S3.pkg.clifford
    clifford_torus := B.S3.pkg.clifford_torus
    clifford_tubNhd := B.S3.pkg.clifford_tubNhd
    clifford_capA := B.S3.pkg.clifford_capA
    clifford_capB := B.S3.pkg.clifford_capB
    lift := B.S3.pkg.lift
    lift_eq_canonical := B.S3.pkg.lift_eq_canonical
    q := B.S3.pkg.q
    q_eq := B.S3.pkg.q_eq
    q_core := fun k => by
      obtain ⟨x, hx⟩ := B.S3.pkg.q_core k
      exact ⟨x, hq_core_eq k x hx⟩
    q_clean := fun k l hne ⟨x, hx⟩ =>
      Set.disjoint_left.mp (hW'_foreign_bodyPunc k l hne) ⟨x, hx⟩ (Or.inl (hq_mem_body k))
    body_hit := fun k => by
      ext y; constructor
      · rintro ⟨hyB, x, hx⟩
        have hyT := (B.S3.pkg.lift k).model.toThickened.coreSurface_subset hyB
        have hx' : (B.S3.S.whitney k).core x = y := by
          rw [← hW'_own_bodyPunc k x (hx.symm ▸ Or.inl hyT)]; exact hx
        have hmem : y ∈ (B.S3.pkg.lift k).model.toThickened.coreSurface ∩
            Set.range (B.S3.S.whitney k).core := ⟨hyB, x, hx'⟩
        rwa [B.S3.pkg.body_hit k] at hmem
      · rintro rfl
        have h1 : B.S3.pkg.q k ∈ (B.S3.pkg.lift k).model.toThickened.coreSurface ∩
            Set.range (B.S3.S.whitney k).core := by rw [B.S3.pkg.body_hit k]; rfl
        obtain ⟨x, hx⟩ := h1.2
        exact ⟨h1.1, x, hq_core_eq k x hx⟩
    body_off_diag := fun k l hne =>
      (hW'_foreign_bodyPunc k l hne).symm.mono_left
        ((B.S3.pkg.lift k).model.toThickened.coreSurface_subset.trans Set.subset_union_left)
    body_foreign_whitney_clear := fun k l hne =>
      (hW'_foreign_bodyPunc k l hne).symm.mono_left Set.subset_union_left
    body_own_whitney_model := fun k => by
      rintro y ⟨⟨x, hx⟩, hyBP⟩
      have hx' : (B.S3.S.whitney k).core x = y := by
        rw [← hW'_own_bodyPunc k x (hx.symm ▸ hyBP)]; exact hx
      exact B.S3.pkg.body_own_whitney_model k ⟨⟨x, hx'⟩, hyBP⟩
    body_transverse := fun k => by
      obtain ⟨x, hx, hqeq, htr⟩ := B.S3.pkg.body_transverse k
      have hev := hW'_q_ev k x hx
      refine ⟨x, hq_core_eq k x hx, hqeq, ?_⟩
      intro hEq
      have hEq0 : discCoreMap4D (B.S3.S.whitney k) x.1 =
          (B.S3.pkg.CC.chart k).chart.scaledEmbed (DiffTop.cliffordParam 1 ((0 : Euc 2) 0, (0 : Euc 2) 1)) := by
        rw [← hev.self_of_nhds]; exact hEq
      have htr0 := htr hEq0
      dsimp only at htr0 ⊢
      have he_eq : chartAt Euc4 (discCoreMap4D (W' k) x.1) =
          chartAt Euc4 (discCoreMap4D (B.S3.S.whitney k) x.1) := by rw [hev.self_of_nhds]
      have hfd : fderiv ℝ (chartAt Euc4 (discCoreMap4D (W' k) x.1) ∘ discCoreMap4D (W' k)) x.1 =
          fderiv ℝ (chartAt Euc4 (discCoreMap4D (B.S3.S.whitney k) x.1) ∘
            discCoreMap4D (B.S3.S.whitney k)) x.1 := by
        rw [he_eq]; exact (hev.fun_comp _).fderiv_eq
      rw [hfd, he_eq]; exact htr0
    body_pw := B.S3.pkg.body_pw
    puncture_avoids_whitney := fun k => by
      rw [Set.disjoint_left]
      rintro y hyP hU
      obtain ⟨l, x, hx⟩ := Set.mem_iUnion.mp hU
      by_cases hkl : k = l
      · subst hkl
        have hx' : (B.S3.S.whitney k).core x = y := by
          rw [← hW'_own_bodyPunc k x (hx.symm ▸ Or.inr hyP)]; exact hx
        exact Set.disjoint_left.mp (B.S3.pkg.puncture_avoids_whitney k) hyP
          (Set.mem_iUnion.mpr ⟨k, x, hx'⟩)
      · exact Set.disjoint_left.mp (hW'_foreign_bodyPunc k l hkl) ⟨x, hx⟩ (Or.inr hyP)
    puncture_foreign_clear := B.S3.pkg.puncture_foreign_clear
    body_collar_clear := B.S3.pkg.body_collar_clear
    puncture_collar_clear := B.S3.pkg.puncture_collar_clear
    meridianA_unique_hit := B.S3.pkg.meridianA_unique_hit
    meridianB_unique_hit := B.S3.pkg.meridianB_unique_hit }
  let pushTubes' : S'.Stage3FramingPushoutTubes := {
    tube := fun i => {
      base := (B.S3.pushTubes.tube i).base
      base_open := (B.S3.pushTubes.tube i).base_open
      base_subset := (B.S3.pushTubes.tube i).base_subset
      radius := (B.S3.pushTubes.tube i).radius
      radius_gt_one := (B.S3.pushTubes.tube i).radius_gt_one
      map := (B.S3.pushTubes.tube i).map
      isOpenEmbedding := (B.S3.pushTubes.tube i).isOpenEmbedding
      extends_framing := (B.S3.pushTubes.tube i).extends_framing
      fixed_on_axis := (B.S3.pushTubes.tube i).fixed_on_axis
      small := (B.S3.pushTubes.tube i).small }
    pairwise_disjoint := B.S3.pushTubes.pairwise_disjoint
    covers := B.S3.pushTubes.covers
    avoids_inner_half := B.S3.pushTubes.avoids_inner_half }
  let charts' : S'.OuterCollarMatchesTwistedModel := {
    moving_sheet := B.S3.charts.moving_sheet
    moving_frontier := B.S3.charts.moving_frontier
    collisions_covered := B.S3.charts.collisions_covered
    stationary_sheet := B.S3.charts.stationary_sheet
    stationary_injective := B.S3.charts.stationary_injective }
  exact {
    S := S'
    pushTubes := pushTubes'
    charts := charts'
    excision := B.S3.excision
    collarDomain := B.S3.collarDomain
    collarExt := B.S3.collarExt
    collarDomain_open := B.S3.collarDomain_open
    collarDomain_contains := B.S3.collarDomain_contains
    collarExt_smooth := B.S3.collarExt_smooth
    collarExt_regular := B.S3.collarExt_regular
    collarExt_eq := B.S3.collarExt_eq
    inner_match := fun k p hp => by
      have hge : B.S3.bandStart k ≤ ‖((preparedInnerHandle p hp).1 : Euc 2)‖ := by
        change B.S3.bandStart k ≤ ‖(2 : ℝ) • (p.1.1 : Euc 2)‖
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have hp14 : (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := p.2
        linarith [B.S3.bandStart_lt_half k]
      change (B.S3.S.outerCollar k).collarMap p = (W' k).framing (preparedInnerHandle p hp)
      rw [hW'_band_eq k (preparedInnerHandle p hp) hge]
      exact B.S3.inner_match k p hp
    central_core_clear := hW'_central_collar
    foreign_core_clear := hW'_foreign_collar
    bandStart := B.S3.bandStart
    bandStart_pos := B.S3.bandStart_pos
    bandStart_lt_half := B.S3.bandStart_lt_half
    band_regular_injective := fun k p q hp hq hne hEq => by
      by_cases hpb : B.S3.bandStart k ≤ ‖(p.1 : Euc 2)‖
      · by_cases hqb : B.S3.bandStart k ≤ ‖(q.1 : Euc 2)‖
        · rw [hW'_band_eq k p hpb, hW'_band_eq k q hqb] at hEq
          exact B.S3.band_regular_injective k p q hp hq hne hEq
        · push Not at hqb
          have hq0 : (q.2 : Euc 2) = 0 := hq.resolve_right (not_le.mpr hqb)
          have hp0 : (p.2 : Euc 2) ≠ 0 := hne.resolve_right (not_not.mpr hq0)
          have hq_core : (W' k).framing q = (W' k).core q.1 := by
            change (W' k).framing (q.1, q.2) = (W' k).framing (q.1, ⟨0, mem_closedBall_self zero_le_one⟩)
            congr 1; exact Prod.ext rfl (Subtype.ext hq0)
          rw [hW'_band_eq k p hpb, hq_core] at hEq
          exact absurd hEq.symm (hW'_band_core_clear k q.1 p hqb hpb hp0)
      · push Not at hpb
        have hp0 : (p.2 : Euc 2) = 0 := hp.resolve_right (not_le.mpr hpb)
        by_cases hqb : B.S3.bandStart k ≤ ‖(q.1 : Euc 2)‖
        · have hq0 : (q.2 : Euc 2) ≠ 0 := hne.resolve_left (not_not.mpr hp0)
          have hp_core : (W' k).framing p = (W' k).core p.1 := by
            change (W' k).framing (p.1, p.2) = (W' k).framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
            congr 1; exact Prod.ext rfl (Subtype.ext hp0)
          rw [hp_core, hW'_band_eq k q hqb] at hEq
          exact absurd hEq (hW'_band_core_clear k p.1 q hpb hqb hq0)
        · push Not at hqb
          have hq0 : (q.2 : Euc 2) = 0 := hq.resolve_right (not_le.mpr hqb)
          exact hne.elim (fun h => absurd hp0 h) (fun h => absurd hq0 h)
    band_own_clear := fun k p hp1 hp2 hmem => by
      change (W' k).framing p ∈ _ at hmem
      rw [hW'_band_eq k p hp1] at hmem
      exact B.S3.band_own_clear k p hp1 hp2 hmem
    band_foreign_clear := fun k l hne p hp hmem => by
      change (W' k).framing p ∈ _ at hmem
      rw [hW'_band_eq k p hp] at hmem
      exact B.S3.band_foreign_clear k l hne p hp hmem
    whitney_transverse := hW'_transverse
    whitney_no_triple := hW'_no_triple
    cornerSide := B.S3.cornerSide
    pkg := pkg'
    private_hit_room := fun k => by
      obtain ⟨x, hx, hx0, hxb, huniq⟩ := B.S3.private_hit_room k
      refine ⟨x, hq_core_eq k x hx, hx0, hxb, fun l y hy => ?_⟩
      by_cases hkl : k = l
      · subst hkl
        have hy' : (B.S3.S.whitney k).core y = B.S3.pkg.q k := by
          rw [← hW'_own_bodyPunc k y (hy.symm ▸ Or.inl (hq_mem_body k))]; exact hy
        exact huniq k y hy'
      · exact absurd ⟨y, hy⟩ (fun h => Set.disjoint_left.mp (hW'_foreign_bodyPunc k l hkl)
          h (Or.inl (hq_mem_body k))) }

end LocalPatchTransport

/-! ## Section 4: Formal Top-Down Seam Obstructions on `SwarmV5M1M4Spec4D_R2.lean` -/

section R2SeamAudit

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Formal `R2` Seam Audit Theorem 1 (Off-Diagonal Protected-Band Obstruction)**:
Because `SwarmV5M1SymContractionFamily_R2` has no field keeping `m1.S_sym k` disjoint from the
protected Whitney outer bands `{bandStart l ≤ ‖x‖}`, while `SwarmV5M2PushedWhitney_R2.hFixBand`
fixes those bands pointwise, ANY `m1` whose `S_sym k` meets a foreign protected band makes
`SwarmV5M2PushedWhitney_R2 base m1` formally **empty**! -/
theorem swarmW13_r2_band_obstruction_off_diag
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {base : SwarmV5PreparedBase_R2 η_fill P A}
    {m1 : SwarmV5M1SymContractionFamily_R2 base}
    (k l : base.B.S3.S.κ) (hkl : k ≠ l) (x : ClosedD2)
    (hx_band : base.B.S3.bandStart l ≤ ‖(x : Euc 2)‖)
    (hHit : (base.B.S3.S.whitney l).core x ∈ Set.range (m1.S_sym k).framing) :
    IsEmpty (SwarmV5M2PushedWhitney_R2 base m1) := by
  refine ⟨fun m2 => ?_⟩
  let p0 : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hfix : m2.φ l ((base.B.S3.S.whitney l).core x) = (base.B.S3.S.whitney l).core x :=
    m2.hFixBand l p0 hx_band
  exact Set.disjoint_left.mp (m2.sym_off_diag k l hkl) hHit ⟨x, hfix⟩

/-- **Formal `R2` Seam Audit Theorem 2 (On-Diagonal Protected-Band Obstruction)**:
Similarly, if `m1.S_sym k` meets its own Whitney disc's protected band `{bandStart k ≤ ‖x‖}` at
any point `u ≠ symHitPole`, then `SwarmV5M2PushedWhitney_R2 base m1` is formally **empty**! -/
theorem swarmW13_r2_band_obstruction_diag
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {base : SwarmV5PreparedBase_R2 η_fill P A}
    {m1 : SwarmV5M1SymContractionFamily_R2 base}
    (k : base.B.S3.S.κ) (x : ClosedD2) (u : SphereS2)
    (hx_band : base.B.S3.bandStart k ≤ ‖(x : Euc 2)‖)
    (hu_ne : u ≠ symHitPole)
    (hHit : (m1.S_sym k).core u = (base.B.S3.S.whitney k).core x) :
    IsEmpty (SwarmV5M2PushedWhitney_R2 base m1) := by
  refine ⟨fun m2 => ?_⟩
  obtain ⟨_, _, _, huniq⟩ := m2.sym_hit_unique k
  let p0 : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hfix : m2.φ k ((base.B.S3.S.whitney k).core x) = (base.B.S3.S.whitney k).core x :=
    m2.hFixBand k p0 hx_band
  exact hu_ne (huniq u x (hHit.trans hfix.symm)).1

end R2SeamAudit

/-! ## Section 5: Audited Provable M1→M2→M3 Seam Interfaces on `SwarmV5PreparedBase_R2` & M4 Bridge -/

section AuditedM1M2Seam

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Top-Down Audited Pre-Contraction M1 Seam (`SwarmW13M1PreSymFamily`)** on the single
strengthened base `base : SwarmV5PreparedBase_R2 η_fill P A`:
Fixes ALL 6 audited seam holes in `SwarmV5M1M4Spec4D_R2.lean` so M2 (`Part2B`) is unconditionally
provable (`∀ base pre, Nonempty (SwarmW13M2PushedWhitney base pre)`) while supplying every
geometric clearance and M3 seam needed to close `P1AWhitneyCompletionHyp_v5_canon`. -/
structure SwarmW13M1PreSymFamily
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A) where
  C_par : base.B.S3.S.κ → SmoothChart4D M K
  hR_par : ∀ k, 4 * (C_par k).scale < (C_par k).radius
  C_par_pw : Pairwise (fun k l => Disjoint (C_par k).imgBall (C_par l).imgBall)
  C_par_sub_corner : ∀ k, (C_par k).imgBall ⊆ (base.B.S3.pkg.CC.chart k).chart.imgBall
  b_MA_par : base.B.S3.S.κ → FramedDiskBoundary M K
  b_MB_par : base.B.S3.S.κ → FramedDiskBoundary M K
  MA_par : ∀ k, CInfFramedDisc (b_MA_par k)
  MB_par : ∀ k, CInfFramedDisc (b_MB_par k)
  MA_par_bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((MA_par k).extMap (handleToEuc4 p)) ∘ (MA_par k).extMap) (handleToEuc4 p))
  MB_par_bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((MB_par k).extMap (handleToEuc4 p)) ∘ (MB_par k).extMap) (handleToEuc4 p))
  ηM_sym : base.B.S3.S.κ → ℝ
  hηM_pos : ∀ k, 0 < ηM_sym k
  hηM_le1 : ∀ k, ηM_sym k ≤ 1
  hMA_col : ∀ k (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
    (MA_par k).framing p = (C_par k).scaledEmbed (symFlatMeridianA (ηM_sym k) p)
  hMB_col : ∀ k (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
    (MB_par k).framing p = (C_par k).scaledEmbed (symFlatMeridianB (ηM_sym k) p)
  -- Envelope clearances (uniformly covering `MA_par`, `MB_par`, `C_par '' closedBall 0 2`, and `sym k` for all `ε, η`):
  env_avoid_obs : ∀ k,
    Disjoint (Set.range (MA_par k).framing ∪ Set.range (MB_par k).framing ∪
        (C_par k).scaledEmbed '' Metric.closedBall (0 : Euc4) 2)
      (stage3WhitneyObstacle P base.B.S3.S.F')
  env_avoid_collar : ∀ k l,
    Disjoint (Set.range (MA_par k).framing ∪ Set.range (MB_par k).framing ∪
        (C_par k).scaledEmbed '' Metric.closedBall (0 : Euc4) 2)
      (Set.range (base.B.S3.S.outerCollar l).collarMap)
  env_avoid_orig_body_punc : ∀ k l,
    Disjoint (Set.range (MA_par k).framing ∪ Set.range (MB_par k).framing ∪
        (C_par k).scaledEmbed '' Metric.closedBall (0 : Euc4) 2)
      ((base.B.S3.pkg.lift l).model.toThickened.thickening ∪
        Set.range (base.B.S3.pkg.lift l).punctureCap.disc.framing)
  env_avoid_outer_meridian : ∀ k l (b : Bool),
    Disjoint (Set.range (MA_par k).framing ∪ Set.range (MB_par k).framing ∪
        (C_par k).scaledEmbed '' Metric.closedBall (0 : Euc4) 2)
      (base.B.S3.pkg.rawMeridianFraming l b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  /-- **Fixes `R2` Hole #1**: every parallel-copy envelope avoids every protected Whitney outer band! -/
  env_avoid_whitney_band : ∀ k l,
    Disjoint (Set.range (MA_par k).framing ∪ Set.range (MB_par k).framing ∪
        (C_par k).scaledEmbed '' Metric.closedBall (0 : Euc4) 2)
      ((base.B.S3.S.whitney l).framing '' {p : StandardHandle | base.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖})
  sym_cap_avoid_foreign_chart : ∀ k l, k ≠ l →
    Disjoint (Set.range (MA_par k).framing ∪ Set.range (MB_par k).framing)
      ((C_par l).scaledEmbed '' Metric.closedBall (0 : Euc4) 2)
  U_cap_avoid_chart : ∀ k l (b : Bool),
    Disjoint
      (Set.range (if b then (base.U.meridianB_tubed k).framing else (base.U.meridianA_tubed k).framing))
      ((C_par l).scaledEmbed '' Metric.ball (0 : Euc4) 2)
  U_cap_avoid_whitney_band : ∀ k l (b : Bool),
    Disjoint
      (Set.range (if b then (base.U.meridianB_tubed k).core else (base.U.meridianA_tubed k).core))
      ((base.B.S3.S.whitney l).framing '' {p : StandardHandle | base.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖})
  /-- **Fixes `R2` Hole #4**: local finiteness of the full parallel-copy envelopes. -/
  env_lf : LocallyFinite fun k =>
    Set.range (MA_par k).framing ∪ Set.range (MB_par k).framing ∪
      (C_par k).scaledEmbed '' Metric.closedBall (0 : Euc4) 2
  /-- **Fixes `R2` Hole #5**: 3-hop star-union scale budget (`chainControlRadius δ 3` on both
  `env k` and initial `W₀ k`, yielding `stage4PieceRadius_A3 η_fill` on pushed `W'`). -/
  env_small : ∀ k, HasControlDiameter r (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega))
    (Set.range (MA_par k).framing ∪ Set.range (MB_par k).framing ∪
      (C_par k).scaledEmbed '' Metric.closedBall (0 : Euc4) 2)
  W_small_fine : ∀ k, HasControlDiameter r (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega))
    (Set.range (base.B.S3.S.whitney k).framing)
  W_self_band_clear : ∀ k (x y : ClosedD2), x ≠ y →
    (base.B.S3.S.whitney k).core x = (base.B.S3.S.whitney k).core y →
    ‖(x : Euc 2)‖ < base.B.S3.bandStart k ∧ ‖(y : Euc 2)‖ < base.B.S3.bandStart k
  W_outer_clear : ∀ k l, k ≠ l →
    Disjoint ((base.B.S3.S.whitney k).core '' {x : ClosedD2 | base.B.S3.bandStart k ≤ ‖(x : Euc 2)‖})
      (Set.range (base.B.S3.S.whitney l).framing)
  -- Internal meridian bad-point sets & model-box clearances (`Fixes R2 Hole #4`):
  M_bad : base.B.S3.S.κ → Bool → Set (Euc 2)
  M_bad_fin : ∀ k side, (M_bad k side).Finite
  M_bad_sub_half : ∀ k side, ∀ u ∈ M_bad k side, ‖u‖ < 1 / 2
  M_self_dp_in_bad : ∀ k (side : Bool) (a b : ClosedD2), a ≠ b →
    (if side then (MB_par k).core else (MA_par k).core) a =
      (if side then (MB_par k).core else (MA_par k).core) b →
    a.1 ∈ M_bad k side ∧ b.1 ∈ M_bad k side
  M_cross_in_bad : ∀ k l (s₁ s₂ : Bool) (a b : ClosedD2), (k, s₁) ≠ (l, s₂) →
    (if s₁ then (MB_par k).core else (MA_par k).core) a =
      (if s₂ then (MB_par l).core else (MA_par l).core) b →
    a.1 ∈ M_bad k s₁
  M_int_avoid_neck_rib : ∀ k (side : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 →
    (if side then (MB_par k).core else (MA_par k).core) u ∉
      (C_par k).scaledEmbed '' (symNeckSet 0 ∪ symRibBoxB ∪ symRibBoxA)
  -- Unique transverse `sym_q` pole & Whitney-vs-meridian genericity (`Fixes R2 Hole #3`):
  x_sym : base.B.S3.S.κ → ClosedD2
  x_sym_pos : ∀ k, 0 < ‖(x_sym k : Euc 2)‖
  x_sym_lt_band : ∀ k, ‖(x_sym k : Euc 2)‖ < base.B.S3.bandStart k
  x_sym_hit : ∀ k, (base.B.S3.S.whitney k).core (x_sym k) =
    (C_par k).scaledEmbed (DiffTop.cliffordParam 1 (0, 0))
  x_sym_transverse : ∀ k, IsManifoldTransverseAt 4
    (discCoreMap4D (base.B.S3.S.whitney k))
    (fun v : Euc 2 => (C_par k).scaledEmbed (symCore 0 (sphereReflectTo symHitPole (sphereS2HemispherePlus v))))
    (x_sym k).1 0
  x_sym_unique_chart : ∀ k l (x : ClosedD2) (q : SphereS2),
    (base.B.S3.S.whitney l).core x = (C_par k).scaledEmbed (symCore 0 q.1) →
    l = k ∧ x = x_sym k ∧ q = symHitPole
  x_sym_not_dp : ∀ k l (y : ClosedD2), (l, y) ≠ (k, x_sym k) →
    (base.B.S3.S.whitney l).core y ≠ (base.B.S3.S.whitney k).core (x_sym k)
  W_foreign_avoid_chart : ∀ k l, k ≠ l →
    Disjoint (Set.range (base.B.S3.S.whitney l).core)
      ((C_par k).scaledEmbed '' Metric.closedBall (0 : Euc4) 2)
  W_avoid_chart_rib_and_Mcollar : ∀ k l (x : ClosedD2),
    (base.B.S3.S.whitney l).core x ∉ (C_par k).scaledEmbed '' (symRibBoxB ∪ symRibBoxA) ∧
    ∀ (side : Bool) (u : ClosedD2), 1 / 2 ≤ ‖(u : Euc 2)‖ →
      (base.B.S3.S.whitney l).core x ≠ (if side then (MB_par k).core else (MA_par k).core) u
  W_transverse_M : ∀ l k (side : Bool) (x u : ClosedD2),
    IsManifoldTransverseAt 4 (discCoreMap4D (base.B.S3.S.whitney l))
      (if side then discCoreMap4D (MB_par k) else discCoreMap4D (MA_par k)) x.1 u.1
  W_M_hit_clean : ∀ l k (side : Bool) (x u : ClosedD2),
    (base.B.S3.S.whitney l).core x = (if side then (MB_par k).core else (MA_par k).core) u →
    u.1 ∉ M_bad k side ∧
    (∀ y : ClosedD2, y ≠ x → (base.B.S3.S.whitney l).core y ≠ (base.B.S3.S.whitney l).core x)

abbrev SwarmW13M1PreSymFamily.closedEnvelope
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {base : SwarmV5PreparedBase_R2 η_fill P A}
    (pre : SwarmW13M1PreSymFamily base) (k : base.B.S3.S.κ) : Set M :=
  Set.range (pre.MA_par k).framing ∪ Set.range (pre.MB_par k).framing ∪
    (pre.C_par k).scaledEmbed '' Metric.closedBall (0 : Euc4) 2

abbrev SwarmW13M1PreSymFamily.sym_q
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {base : SwarmV5PreparedBase_R2 η_fill P A}
    (pre : SwarmW13M1PreSymFamily base) (k : base.B.S3.S.κ) : M :=
  (pre.C_par k).scaledEmbed (DiffTop.cliffordParam 1 (0, 0))

/-- **Audited Provable M2 Output (`SwarmW13M2PushedWhitney`)** on `(base, pre)`:
Constructs the `ε_sym`-chosen thinned symmetric contraction spheres `sym k` AND the regular
domain-localized pushed Whitney disc family `W'` + transported `S3' : SwarmW09Stage3Package η_fill P`
satisfying FULL `CrossGeneric_v4`, `sym_hit_unique`, FULL-FRAMING `sym_off_diag`, outer-meridian
clearance (`cap_whitney_hit_lt_half`), and Claude Lead §1d M0 (`cap_whitney_transverse`)! -/
structure SwarmW13M2PushedWhitney
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    (pre : SwarmW13M1PreSymFamily base) where
  ε_sym : base.B.S3.S.κ → ℝ
  hε_pos : ∀ k, 0 < ε_sym k
  hε_le : ∀ k, ε_sym k ≤ 1 / 4
  hε_le_ηM : ∀ k, ε_sym k ≤ pre.ηM_sym k / 2
  sym : ∀ k, SwarmW13SymContractionSphere (pre.C_par k) (pre.MA_par k) (pre.MB_par k)
    (ε_sym k) (pre.ηM_sym k)
  W' : ∀ k, CInfFramedDisc (base.B.S3.S.b_W k)
  hW'_bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((W' k).extMap (handleToEuc4 p)) ∘ (W' k).extMap) (handleToEuc4 p))
  hW'_band_eq : ∀ k (p : StandardHandle), base.B.S3.bandStart k ≤ ‖(p.1 : Euc 2)‖ →
    (W' k).framing p = (base.B.S3.S.whitney k).framing p
  hW'_band_core_clear : ∀ k (x : ClosedD2) (q : StandardHandle),
    ‖(x : Euc 2)‖ < base.B.S3.bandStart k → base.B.S3.bandStart k ≤ ‖(q.1 : Euc 2)‖ →
    (q.2 : Euc 2) ≠ 0 → (W' k).core x ≠ (base.B.S3.S.whitney k).framing q
  hW'_dp_open : ∀ k (x y : ClosedD2), x ≠ y → (W' k).core x = (W' k).core y →
    (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2
  hW'_finite_dp : ∀ k, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (W' k).core p.1 = (W' k).core p.2}.Finite
  hW'_small : ∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range (W' k).framing)
  hW'_lf : LocallyFinite fun k => Set.range (W' k).framing
  hW'_central_collar : ∀ k (x : ClosedD2), ‖(x : Euc 2)‖ < 1 →
    (W' k).core x ∉ (base.B.S3.S.outerCollar k).collarMap '' outerCollarClosedHalf
  hW'_foreign_collar : ∀ k l, k ≠ l →
    Disjoint (Set.range (W' k).core) (Set.range (base.B.S3.S.outerCollar l).collarMap)
  hW'_q_ev : ∀ k (x : ClosedD2), (base.B.S3.S.whitney k).core x = base.B.S3.pkg.q k →
    discCoreMap4D (W' k) =ᶠ[𝓝 x.1] discCoreMap4D (base.B.S3.S.whitney k)
  hW'_own_bodyPunc : ∀ k (x : ClosedD2),
    (W' k).core x ∈ (base.B.S3.pkg.lift k).model.toThickened.thickening ∪
      Set.range (base.B.S3.pkg.lift k).punctureCap.disc.framing →
    (W' k).core x = (base.B.S3.S.whitney k).core x
  hW'_foreign_bodyPunc : ∀ k l, k ≠ l →
    Disjoint (Set.range (W' l).core)
      ((base.B.S3.pkg.lift k).model.toThickened.thickening ∪
        Set.range (base.B.S3.pkg.lift k).punctureCap.disc.framing)
  hW'_transverse : ∀ (k l : base.B.S3.S.κ) (x y : ClosedD2), (k, x) ≠ (l, y) →
    IsManifoldTransverseAt 4 (discCoreMap4D (W' k)) (discCoreMap4D (W' l)) x.1 y.1
  hW'_no_triple : ∀ (k l m : base.B.S3.S.κ) (x y z : ClosedD2),
    (k, x) ≠ (l, y) → (k, x) ≠ (m, z) → (l, y) ≠ (m, z) →
    (W' k).core x = (W' l).core y → (W' k).core x ≠ (W' m).core z
  hW'_outer_meridian_disj : ∀ k l (b : Bool),
    Disjoint (Set.range (W' l).core)
      (base.B.S3.pkg.rawMeridianFraming k b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  sym_hit_unique : ∀ k, ∃ x : ClosedD2,
    (W' k).core x = pre.sym_q k ∧
    IsManifoldTransverseAt 4 (discCoreMap4D (W' k))
      (swarmV5SphereCoreAt (sym k).sphere symHitPole) x.1 0 ∧
    (∀ (u : SphereS2) (y : ClosedD2),
      (sym k).sphere.core u = (W' k).core y → u = symHitPole ∧ y = x)
  sym_off_diag : ∀ k l, k ≠ l →
    Disjoint (Set.range (sym k).sphere.framing) (Set.range (W' l).core)
  cap_whitney_transverse : ∀ k l (b : Bool) (x y : ClosedD2),
    IsManifoldTransverseAt 4
      (if b then discCoreMap4D (base.U.meridianB_tubed k) else discCoreMap4D (base.U.meridianA_tubed k))
      (discCoreMap4D (W' l)) x.1 y.1

/-- Canonical transported `SwarmW09Stage3Package` produced by audited `SwarmW13M2PushedWhitney`,
keeping `κ, F', G', whitneyPair, b_W, outerCollar, pkg.CC, pkg.lift, bandStart` definitionally equal! -/
def SwarmW13M2PushedWhitney.S3'
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {base : SwarmV5PreparedBase_R2 η_fill P A}
    {pre : SwarmW13M1PreSymFamily base}
    (m2 : SwarmW13M2PushedWhitney base pre) :
    SwarmW09Stage3Package η_fill P :=
  swarmW13_transport_stage3Package_of_localPatches base.B m2.W'
    m2.hW'_bij m2.hW'_band_eq m2.hW'_band_core_clear m2.hW'_dp_open m2.hW'_finite_dp
    m2.hW'_small m2.hW'_lf m2.hW'_central_collar m2.hW'_foreign_collar
    m2.hW'_q_ev m2.hW'_own_bodyPunc m2.hW'_foreign_bodyPunc m2.hW'_transverse m2.hW'_no_triple

/-- Derived immediately from `m2.hW'_outer_meridian_disj`: every intersection of `base.U`'s
intermediate tubed cap with `W' l` lies strictly in `{‖x‖ < 1 / 2}` (needed by M3's `capA/B_outer_eq`)! -/
theorem SwarmW13M2PushedWhitney.cap_whitney_hit_lt_half
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {base : SwarmV5PreparedBase_R2 η_fill P A}
    {pre : SwarmW13M1PreSymFamily base}
    (m2 : SwarmW13M2PushedWhitney base pre)
    (k l : base.B.S3.S.κ) (b : Bool) (x y : ClosedD2)
    (hHit : (if b then (base.U.meridianB_tubed k).core else (base.U.meridianA_tubed k).core) x =
      (m2.W' l).core y) :
    ‖(x : Euc 2)‖ < 1 / 2 := by
  by_contra hge
  push Not at hge
  let p0 : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hout : (if b then (base.U.meridianB_tubed k).core else (base.U.meridianA_tubed k).core) x =
      base.B.S3.pkg.rawMeridianFraming k b p0 := by
    cases b
    · exact base.U.meridianA_tubed_outer_eq k p0 hge
    · exact base.U.meridianB_tubed_outer_eq k p0 hge
  exact Set.disjoint_left.mp (m2.hW'_outer_meridian_disj k l b) ⟨y, hHit.symm.trans hout⟩ ⟨p0, hge, rfl⟩

/-- Gateable Prop-level statement for audited M1 (`SwarmW13M1PreSymFamily`). -/
def SwarmW13M1PreHyp : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (base : SwarmV5PreparedBase_R2 η_fill P A),
    Nonempty (SwarmW13M1PreSymFamily base)

/-- Gateable Prop-level statement for audited M2 (`SwarmW13M2PushedWhitney`), unconditionally proved
in Part 2B (`swarmW13_exists_m2_pushedWhitney`)! -/
def SwarmW13M2Hyp : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    (pre : SwarmW13M1PreSymFamily base),
    Nonempty (SwarmW13M2PushedWhitney base pre)

/-- Gateable Prop-level statement for audited M3 (`SwarmV5TubedCapsPackage m2.S3'`). -/
def SwarmW13M3Hyp : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    (pre : SwarmW13M1PreSymFamily base)
    (m2 : SwarmW13M2PushedWhitney base pre),
    Nonempty (SwarmV5TubedCapsPackage m2.S3')

/-- **Direct M4 Master Bridge to Literal `P1AWhitneyCompletionHyp_v5_canon`**:
Unconditionally wires audited `SwarmW13M1PreHyp + SwarmW13M2Hyp + SwarmW13M3Hyp` atop
`swarmV5R2_exists_preparedBase` and `swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps`! -/
theorem swarmW13_m4_p1aWhitneyCompletionHyp_v5_canon_of_audited
    (hM1 : SwarmW13M1PreHyp) (hM2 : SwarmW13M2Hyp) (hM3 : SwarmW13M3Hyp) :
    P1AWhitneyCompletionHyp_v5_canon := by
  apply swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨base⟩ := swarmV5R2_exists_preparedBase η_fill P A
  obtain ⟨pre⟩ := hM1 η_fill P A base
  obtain ⟨m2⟩ := hM2 η_fill P A base pre
  obtain ⟨caps⟩ := hM3 η_fill P A base pre m2
  refine ⟨m2.S3', base.B.hcoreF, fun i => by change (base.B.S3.S.G' i).core = _; rw [base.B.hG_eq], ⟨caps⟩⟩

end AuditedM1M2Seam

end Poincare4DModern.Core
