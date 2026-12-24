import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_CapPushOff4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_L17_5_BaseTubeSingle4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDrv_M2_04A_DiscPatchGropeTubing4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Prop. 18.1 Step 1 Piece 2 Engine 1:
# Outer-Annulus Countable Cap Unembedding, Inner-Disc Restriction, & Planar-Patch Target Gropes
(`OAI_SwarmP1BDirect_Step3_FPlus_06C1_UnembedAndPatchNecks4D`)

Provides three reusable, interface-independent engines for Prop. 18.1 Step 1 Piece 2:
1. **`fplus_countable_unembed_caps_with_outerAnnulus`**: upgrades
   `step1_countable_unembed_caps_to_embedded_disjoint` (using compiled `step1_countable_pushOff_tubes`
   and `step1_cap_apply_finite_tubes`) to ALSO expose the exact outer-annulus normal-scaled formula
   `∀ p : StandardHandle, r_in β ≤ ‖(p.1 : Euc2)‖ → (C' β).disc.framing p = (C β).disc.extMap (euc2ProdToEuc4 (p.1.1, η β • p.2.1))`
   matching `UniDrv_M2_04A.p1bStep3_uniDrv_grope_attach_outerAnnulus_rampNormal` verbatim!
2. **`fplus_smoothCap_restrict_inner_disc`**: restricts any globally embedded `C : SmoothCap4D b`
   to the inner sub-disc `{‖u‖ ≤ r₀}` (`0 < r₀ < 1`), preserving global framing injectivity and
   exact `affDisc4D 0 r₀` boundary/framing parametrization.
3. **`FPlusPatchGropeTubeData` & `fplus_singlePatch_build_necks_and_target_gropes`**: exact
   `CInfFramedDisc` planar-patch twin of `step1_l17_5_singleHandle_necks_and_gropes`, wrapping
   compiled `UniDrv_M2_04A.p1bStep3_uniDrv_patch_build_matched_necks` +
   `step1_thin_meridAnnulus_clear_core` + `step1_meridAnnulus_glue_grope` to emit pairwise
   body-disjoint height-`(a + 1)` target gropes `G_tgt k` and matched 4D tube necks `φ_tube k`
   ready for `step1_l17_5_singleCap_tube_grope`.

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Topology Real BigOperators

section UnembedOuterAnnulus

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Helper: exact normal-scaled framing formula for `subCap (α := 0)`. -/
private lemma fplus06c1_subCap_zero_framing
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {η : ℝ} (hη0 : 0 < η) (hη32 : η ≤ 1 / 32) (p : StandardHandle) :
    (C.subCap (α := 0) (by norm_num) hη0 hη32).disc.framing p =
      C.disc.extMap (euc2ProdToEuc4 (p.1.1, η • p.2.1)) := by
  rw [← (C.subCap (α := 0) (by norm_num) hη0 hη32).disc.extMap_eq p]
  change C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod (handleToEuc4 p)).1,
    WithLp.toLp 2 ![η * (euc4ToEuc2Prod (handleToEuc4 p)).2 0,
      Real.sin 0 + η * (euc4ToEuc2Prod (handleToEuc4 p)).2 1])) = _
  congr 1
  rw [euc4ToEuc2Prod_handleToEuc4, Real.sin_zero, zero_add]
  apply congrArg euc2ProdToEuc4
  refine Prod.ext rfl ?_
  ext i; fin_cases i <;> simp

/-- Helper: upgraded `step1_smoothCap_embedded_subDisc_of_core_inj` exposing the exact normal-scaling
formula `C'.disc.framing p = C.disc.extMap (euc2ProdToEuc4 (p.1.1, ρ • p.2.1))` with `η' = η * ρ`. -/
private lemma fplus06c1_smoothCap_embedded_subDisc_exact
    {K : Set M} {b : FramedDiskBoundary M K}
    {η : ℝ} (hη0 : 0 < η) (hη32 : η ≤ 1 / 32)
    (C : SmoothCap4D (b.subDisc (α := 0) (by norm_num) hη0 hη32))
    (hCoreInj : Function.Injective C.disc.core) :
    ∃ (ρ : ℝ) (hη'0 : 0 < η * ρ) (hη'32 : η * ρ ≤ 1 / 32)
      (C' : SmoothCap4D (b.subDisc (α := 0) (by norm_num) hη'0 hη'32)),
      0 < ρ ∧ ρ ≤ 1 / 32 ∧
      Function.Injective C'.disc.framing ∧
      Set.range C'.disc.framing ⊆ Set.range C.disc.framing ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      (∀ p : StandardHandle, C'.disc.framing p = C.disc.extMap (euc2ProdToEuc4 (p.1.1, ρ • p.2.1))) := by
  let Z₀ : Set Euc4 := euc2ProdToEuc4 '' (ClosedD2 ×ˢ {(0 : Euc2)})
  have hZ₀_cpt : IsCompact Z₀ :=
    ((isCompact_closedBall _ _).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hZ₀_sub : Z₀ ⊆ handleToEuc4 '' Set.univ := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact ⟨(⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩), trivial, rfl⟩
  have hZ₀_inj : Set.InjOn C.disc.extMap Z₀ := by
    rintro _ ⟨⟨u₁, w₁⟩, ⟨hu₁, hw₁⟩, rfl⟩ _ ⟨⟨u₂, w₂⟩, ⟨hu₂, hw₂⟩, rfl⟩ hEq
    have hw₁0 : w₁ = 0 := hw₁; have hw₂0 : w₂ = 0 := hw₂; subst hw₁0; subst hw₂0
    have h1 : C.disc.core ⟨u₁, hu₁⟩ = C.disc.core ⟨u₂, hu₂⟩ := by
      have ha := C.disc.extMap_eq (⟨u₁, hu₁⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hb := C.disc.extMap_eq (⟨u₂, hu₂⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      exact ha.symm.trans (hEq.trans hb)
    exact congrArg (fun u : ClosedD2 => euc2ProdToEuc4 (u.1, 0)) (hCoreInj h1)
  obtain ⟨U_bij, hUbij_o, hUbij_sub, hUbij⟩ := C.exists_open_bij_nhds
  obtain ⟨W₀, _, hW₀o, hZ₀W₀, _, hW₀inj, _, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn hUbij_o hZ₀_cpt (hZ₀_sub.trans hUbij_sub)
      C.disc.contMDiff_extMap.contMDiffOn hUbij hZ₀_inj
  obtain ⟨δ, hδ0, hδ_sub⟩ := hZ₀_cpt.exists_thickening_subset_open hW₀o hZ₀W₀
  let ρ : ℝ := min (1 / 32) (δ / 4)
  have hρ0 : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ32 : ρ ≤ 1 / 32 := min_le_left _ _
  have hρδ : ρ < δ := (min_le_right _ _).trans_lt (by linarith)
  have hη'0 : 0 < η * ρ := mul_pos hη0 hρ0
  have hη'32 : η * ρ ≤ 1 / 32 := by nlinarith
  let C_sub := C.subCap (α := 0) (by norm_num) hρ0 hρ32
  have hCsub_fr : ∀ p : StandardHandle,
      C_sub.disc.framing p = C.disc.extMap (euc2ProdToEuc4 (p.1.1, ρ • p.2.1)) :=
    fplus06c1_subCap_zero_framing C hρ0 hρ32
  have hCsub_inj : Function.Injective C_sub.disc.framing := by
    intro p₁ p₂ hEq
    have hmem : ∀ p : StandardHandle, euc2ProdToEuc4 (p.1.1, ρ • p.2.1) ∈ W₀ := fun p => by
      refine hδ_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0), ⟨(p.1.1, 0), ⟨p.1.2, rfl⟩, rfl⟩, ?_⟩)
      rw [dist_eq_norm]
      have h1 := norm_euc2ProdToEuc4_sub_le p.1.1 (ρ • p.2.1) p.1.1 0
      rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0] at h1
      nlinarith [mem_closedBall_zero_iff.mp p.2.2]
    rw [hCsub_fr p₁, hCsub_fr p₂] at hEq
    have h4 := hW₀inj (hmem p₁) (hmem p₂) hEq
    have hp := congrArg euc4ToEuc2Prod h4
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hp
    have hu : p₁.1 = p₂.1 := Subtype.ext (Prod.mk.inj hp).1
    have hv : p₁.2 = p₂.2 := Subtype.ext (smul_right_injective Euc2 hρ0.ne' (Prod.mk.inj hp).2)
    exact Prod.ext hu hv
  have hbdEq := step1_subDisc_zero_comp b hη0 hη32 hρ0 hρ32
  have hcast : ∀ {b₁ b₂ : FramedDiskBoundary M K} (hb : b₁ = b₂) (C₁ : SmoothCap4D b₁),
      Function.Injective C₁.disc.framing →
      Set.range C₁.disc.framing ⊆ Set.range C.disc.framing →
      (∀ u : ClosedD2, C₁.disc.core u = C.disc.core u) →
      (∀ p : StandardHandle, C₁.disc.framing p = C.disc.extMap (euc2ProdToEuc4 (p.1.1, ρ • p.2.1))) →
      let C' : SmoothCap4D b₂ := hb ▸ C₁
      Function.Injective C'.disc.framing ∧
      Set.range C'.disc.framing ⊆ Set.range C.disc.framing ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      (∀ p : StandardHandle, C'.disc.framing p = C.disc.extMap (euc2ProdToEuc4 (p.1.1, ρ • p.2.1))) := by
    rintro b₁ _ rfl C₁ h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
  have hres := hcast hbdEq C_sub hCsub_inj
    (C.subCap_range_subset (α := 0) (by norm_num) hρ0 hρ32)
    (step1_subCap_zero_core C hρ0 hρ32) hCsub_fr
  exact ⟨ρ, hη'0, hη'32, hbdEq ▸ C_sub, hρ0, hρ32, hres.1, hres.2.1, hres.2.2.1, hres.2.2.2⟩

set_option maxHeartbeats 2400000 in
/-- **Countable Cap Unembedding with Exact Outer-Annulus Identity
(`fplus_countable_unembed_caps_with_outerAnnulus`)**:
Upgrades `step1_countable_unembed_caps_to_embedded_disjoint` to ALSO return an explicit
`r_in β ∈ [1/2, 1)` such that on `{r_in β ≤ ‖p.1‖}`, `(C' β).disc.framing p` equals
`(C β).disc.extMap (euc2ProdToEuc4 (p.1.1, η β • p.2.1))` pointwise! -/
theorem fplus_countable_unembed_caps_with_outerAnnulus
    {K : Set M} {B : Type}
    (b : B → FramedDiskBoundary M K) (C : ∀ β, SmoothCap4D (b β))
    (V : B → Set M) (Z_avoid : Set M)
    (hV_open : ∀ β, IsOpen (V β))
    (hV_sub : ∀ β, Set.range (C β).disc.framing ⊆ V β)
    (hV_lf : LocallyFinite V)
    (hV_K : ∀ β, Disjoint (V β) K)
    (hV_Z : ∀ β, Disjoint (V β) Z_avoid)
    (hDisj_bdy : ∀ β₁ β₂ : B, β₁ ≠ β₂ →
      Disjoint (Set.range (C β₁).disc.framing) (Set.range (b β₂).map))
    (hSelfFin : ∀ β : B, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (C β).disc.core p.1 = (C β).disc.core p.2}.Finite)
    (hPairFin : ∀ β₁ β₂ : B, β₁ ≠ β₂ → {p : ClosedD2 × ClosedD2 | (C β₁).disc.core p.1 = (C β₂).disc.core p.2}.Finite)
    (hNoTriple : ∀ (β₁ β₂ β₃ : B) (x y z : ClosedD2),
      (β₁, x) ≠ (β₂, y) → (β₁, x) ≠ (β₃, z) → (β₂, y) ≠ (β₃, z) →
      (C β₁).disc.core x = (C β₂).disc.core y → (C β₁).disc.core x ≠ (C β₃).disc.core z) :
    ∃ (η : B → ℝ) (hη0 : ∀ β, 0 < η β) (hη32 : ∀ β, η β ≤ 1 / 32)
      (C' : ∀ β, SmoothCap4D ((b β).subDisc (α := 0) (by norm_num) (hη0 β) (hη32 β))),
      (∀ β, Function.Injective (C' β).disc.framing) ∧
      Pairwise (fun β₁ β₂ => Disjoint (Set.range (C' β₁).disc.framing) (Set.range (C' β₂).disc.framing)) ∧
      (∀ β, Set.range (C' β).disc.framing ⊆
        Set.range (C β).disc.framing ∪ ⋃ (γ : B) (_ : (Set.range (C β).disc.framing ∩ V γ).Nonempty), V γ) ∧
      (∀ β, ∃ r_in : ℝ, 1 / 2 ≤ r_in ∧ r_in < 1 ∧
        ∀ p : StandardHandle, r_in ≤ ‖(p.1 : Euc2)‖ →
          (C' β).disc.framing p = (C β).disc.extMap (euc2ProdToEuc4 (p.1.1, η β • p.2.1))) ∧
      (∀ β, Disjoint (Set.range (C' β).disc.framing) Z_avoid) ∧
      LocallyFinite (fun β => Set.range (C' β).disc.framing) := by
  classical
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  let Move : (B × ClosedD2) → (B × ClosedD2) → Prop := fun p q =>
    WellOrderingRel p q ∧ (C p.1).disc.core p.2 = (C q.1).disc.core q.2
  have hMove_hit : ∀ p q, Move p q → p ≠ q ∧ (C p.1).disc.core p.2 = (C q.1).disc.core q.2 := fun p q hm =>
    ⟨fun h => @asymm (B × ClosedD2) WellOrderingRel _ _ _ (h ▸ hm.1) (h ▸ hm.1), hm.2⟩
  have hMove_asym : ∀ p q, Move p q → ¬Move q p := fun p q hm hq =>
    @asymm (B × ClosedD2) WellOrderingRel _ _ _ hm.1 hq.1
  obtain ⟨r_mov, Φ, L, L_cl, hMove_fin, hrmov_b, hrmov_sep, hrmov_inj, hL_prop, hLcl_pw,
    hΦ_prop, hLcl_KZ, hLcl_bdy, hLcl_other, hLcl_rest, hLcl_col, hLcl_Aloc, hΦ_disjS, hΦ_disjN⟩ :=
    step1_countable_pushOff_tubes b C V Z_avoid hV_open hV_sub hV_lf hV_K hV_Z
      hDisj_bdy hSelfFin hPairFin hNoTriple Move hMove_hit hMove_asym
  let X := {c : (B × ClosedD2) × (B × ClosedD2) // Move c.1 c.2}
  have hGuide_fin : ∀ β : B, {c : X | c.1.2.1 = β}.Finite := fun β => by
    have hHit_fin : {α : B | (V α ∩ Set.range (C β).disc.framing).Nonempty}.Finite :=
      step1_locallyFinite_finite_hits hV_lf (isCompact_range (C β).disc.framing.continuous)
    refine (hHit_fin.biUnion fun α _ => hMove_fin α).subset ?_
    intro c hc
    have hEq := (hMove_hit _ _ c.2).2
    refine mem_iUnion₂.mpr ⟨c.1.1.1, ?_, rfl⟩
    exact ⟨(C c.1.1.1).disc.core c.1.1.2,
      hV_sub c.1.1.1 ⟨(c.1.1.2, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩,
      ⟨(c.1.2.2, ⟨0, mem_closedBall_self zero_le_one⟩), by rw [← hc]; exact hEq.symm⟩⟩
  let A_in (c : X) : Set M :=
    (C c.1.1.1).disc.core '' {u : ClosedD2 | u.1 ∈ Metric.closedBall (c.1.1.2 : Euc2) (r_mov c / 2)}
  have hAin_cpt : ∀ c : X, IsCompact (A_in c) := fun c =>
    ((isClosed_closedBall.preimage continuous_subtype_val).isCompact).image (C c.1.1.1).disc.core.continuous
  have hη₀_ex : ∀ β : B, ∃ (η₀ : ℝ) (hη0 : 0 < η₀) (hη32 : η₀ ≤ 1 / 32),
      ∀ c : X, c.1.2.1 = β → Disjoint (Φ c '' A_in c) (Set.range ((b β).subDisc (α := 0) (by norm_num) hη0 hη32).map) := fun β => by
    let Bad : Set M := ⋃ c ∈ {c : X | c.1.2.1 = β}, Φ c '' A_in c
    have hBad_cl : IsClosed Bad :=
      ((hGuide_fin β).isCompact_biUnion fun c _ => (hAin_cpt c).image (Φ c).toHomeomorph.continuous).isClosed
    have hBad_circ : Disjoint Bad ((b β).map '' {p : attachingRegion | (p.1.2 : Euc2) = 0}) := by
      rw [Set.disjoint_left]; rintro y hyB ⟨p, hp0, rfl⟩
      rcases mem_iUnion₂.mp hyB with ⟨c, hcβ, hyΦ⟩
      have hcore : (b β).map p = (C β).disc.core p.1.1 := by
        have h1 := (C β).disc.agrees_boundary p
        have hp_eq : p.1 = (p.1.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext hp0)
        rw [← h1, hp_eq]; rfl
      rw [hcore] at hyΦ
      by_cases hSame : c.1.1.1 = c.1.2.1
      · have hdisj := hΦ_disjS c hSame
        have hnotB : (p.1.1 : Euc2) ∉ Metric.ball (c.1.1.2 : Euc2) (3 * r_mov c / 4) := fun hb => by
          have h1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
          have h2 : ‖(p.1.1 : Euc2) - (c.1.1.2 : Euc2)‖ < 3 * r_mov c / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hb
          have htri := norm_sub_norm_le (p.1.1 : Euc2) (c.1.1.2 : Euc2)
          linarith [(hrmov_b c).1, (hrmov_b c).2]
        have hmem : (C β).disc.core p.1.1 ∈ (C c.1.2.1).disc.core '' {u : ClosedD2 | u.1 ∉ Metric.ball (c.1.1.2 : Euc2) (3 * r_mov c / 4)} := by
          rw [hcβ]; exact ⟨p.1.1, hnotB, rfl⟩
        exact Set.disjoint_left.mp hdisj hyΦ hmem
      · have hdisj := hΦ_disjN c hSame
        have hmem : (C β).disc.core p.1.1 ∈ Set.range (C c.1.2.1).disc.core := by
          rw [hcβ]; exact ⟨p.1.1, rfl⟩
        exact Set.disjoint_left.mp hdisj hyΦ hmem
    obtain ⟨η₀, hη0, hη32, hDisj⟩ := step1_exists_subDisc_zero_disjoint_compact (b β) hBad_cl hBad_circ
    exact ⟨η₀, hη0, hη32, fun c hcβ => by
      rw [Set.disjoint_left]; intro y hy1 hy2
      exact Set.disjoint_left.mp hDisj hy2 (mem_iUnion₂.mpr ⟨c, hcβ, hy1⟩)⟩
  choose η₀ hη₀0 hη₀32 hη₀_disj using hη₀_ex
  let b₀ : ∀ β, FramedDiskBoundary M K := fun β => (b β).subDisc (α := 0) (by norm_num) (hη₀0 β) (hη₀32 β)
  let C₀ : ∀ β, SmoothCap4D (b₀ β) := fun β => (C β).subCap (α := 0) (by norm_num) (hη₀0 β) (hη₀32 β)
  have hC₀_core : ∀ β u, (C₀ β).disc.core u = (C β).disc.core u := fun β u => step1_subCap_zero_core (C β) (hη₀0 β) (hη₀32 β) u
  have hC₀_rng : ∀ β, Set.range (C₀ β).disc.framing ⊆ Set.range (C β).disc.framing := fun β =>
    (C β).subCap_range_subset (α := 0) (by norm_num) (hη₀0 β) (hη₀32 β)
  have hC1_ex : ∀ β : B, ∃ C₁ : SmoothCap4D (b₀ β),
      (∀ c : X, c.1.1.1 = β → ∀ u : ClosedD2, u.1 ∈ Metric.closedBall (c.1.1.2 : Euc2) (r_mov c / 2) →
        C₁.disc.core u = Φ c ((C β).disc.core u)) ∧
      (∀ u : ClosedD2, (∀ c : X, c.1.1.1 = β → u.1 ∉ Metric.ball (c.1.1.2 : Euc2) (r_mov c / 2)) →
        C₁.disc.core u = (C β).disc.core u) ∧
      Set.range C₁.disc.framing ⊆ Set.range (C β).disc.framing ∪ ⋃ c : {c : X // c.1.1.1 = β}, L_cl c.1 ∧
      (∃ r_in : ℝ, 0 < r_in ∧ r_in < 1 ∧ ∀ p : StandardHandle, r_in ≤ ‖(p.1 : Euc2)‖ →
        C₁.disc.framing p = (C₀ β).disc.framing p) := fun β => by
    let Sβ : Set X := {c : X | c.1.1.1 = β}
    have hSβ_fin : Sβ.Finite := hMove_fin β
    let eβ : Fin hSβ_fin.toFinset.card ≃ {c : X // c ∈ Sβ} :=
      (hSβ_fin.toFinset.equivFin.symm).trans (Equiv.subtypeEquivRight fun c => hSβ_fin.mem_toFinset)
    let m := hSβ_fin.toFinset.card
    let cs : Fin m → X := fun k => (eβ k).1
    have hcs_in : ∀ k, (cs k).1.1.1 = β := fun k => (eβ k).2
    have hcs_inj : Function.Injective cs := fun k₁ k₂ h => eβ.injective (Subtype.ext h)
    have hcore_eq : ∀ k, (C (cs k).1.1.1).disc.core = (C₀ β).disc.core := fun k => by
      have h := hcs_in k; rw [h]; ext u; exact (hC₀_core β u).symm
    obtain ⟨C₁, hC₁_in, hC₁_out, hC₁_rng, _, hC₁_collar⟩ := step1_cap_apply_finite_tubes (C₀ β) (Z_avoid := Z_avoid)
      (fun k => ((cs k).1.1.2 : Euc2)) (fun k => r_mov (cs k))
      (fun k => Φ (cs k)) (fun k => L (cs k)) (fun k => L_cl (cs k))
      (fun k => (hrmov_b (cs k)).1) (fun k => (hrmov_b (cs k)).2)
      (fun k₁ k₂ hne => hrmov_sep (cs k₁) (cs k₂) (fun h => hne (hcs_inj h)) ((hcs_in k₁).trans (hcs_in k₂).symm))
      (fun k => (hL_prop (cs k)).2.1) (fun k => (hL_prop (cs k)).2.2.1)
      (fun k => (hΦ_prop (cs k)).1) (fun k => (hΦ_prop (cs k)).2.1)
      (fun k => hLcl_KZ (cs k))
      (fun k => by have h := hLcl_col (cs k); rwa [hcore_eq k] at h)
      (fun k => by
        by_cases hSame : (cs k).1.2.1 = β
        · have hdisj := hη₀_disj β (cs k) hSame
          have hAeq : (C₀ β).disc.core '' {u : ClosedD2 | u.1 ∈ Metric.closedBall ((cs k).1.1.2 : Euc2) (r_mov (cs k) / 2)} = A_in (cs k) := by
            dsimp [A_in]; rw [hcore_eq k]
          rwa [hAeq]
        · rw [Set.disjoint_left]; rintro _ ⟨_, ⟨u, huB, rfl⟩, rfl⟩ hB
          by_cases hL : (C₀ β).disc.core u ∈ L (cs k)
          · exact Set.disjoint_left.mp (hLcl_bdy (cs k) β (Ne.symm hSame))
              ((hL_prop (cs k)).2.2.1 ((hΦ_prop (cs k)).2.1 hL)) (Set.range_comp_subset_range _ _ hB)
          · rw [(hΦ_prop (cs k)).1 _ hL] at hB
            have huOpen : (u : Euc2) ∈ OpenD2 := mem_ball_zero_iff.mpr (by
              have htri := norm_sub_norm_le u.1 ((cs k).1.1.2 : Euc2)
              have h2 : ‖u.1 - ((cs k).1.1.2 : Euc2)‖ ≤ r_mov (cs k) / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using huB
              linarith [(hrmov_b (cs k)).1, (hrmov_b (cs k)).2])
            exact Set.disjoint_left.mp (C₀ β).open_disj_bdy ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), huOpen, rfl⟩ hB)
    refine ⟨C₁, ?_, ?_, ?_, hC₁_collar⟩
    · intro c hc u hu
      let k := eβ.symm ⟨c, hc⟩
      have hk : cs k = c := congrArg Subtype.val (eβ.apply_symm_apply ⟨c, hc⟩)
      have h := hC₁_in k u (hk.symm ▸ hu)
      simpa only [hk, hC₀_core] using h
    · intro u hu
      exact (hC₁_out u fun k => hu (cs k) (hcs_in k)).trans (hC₀_core β u)
    · refine hC₁_rng.trans (union_subset_union (hC₀_rng β) ?_)
      rintro y hy; rcases mem_iUnion.mp hy with ⟨k, hk⟩
      exact mem_iUnion.mpr ⟨⟨cs k, hcs_in k⟩, hk⟩
  choose C₁ hC₁_in hC₁_out hC₁_rng hC₁_collar using hC1_ex
  have hC₁_glob_inj : ∀ (β₁ β₂ : B) (u₁ u₂ : ClosedD2),
      (C₁ β₁).disc.core u₁ = (C₁ β₂).disc.core u₂ → (β₁, u₁) = (β₂, u₂) := by
    have hcontra_fixed : ∀ (β₁ β₂ : B) (u₁ u₂ : ClosedD2), (β₁, u₁) ≠ (β₂, u₂) →
        (C β₁).disc.core u₁ = (C β₂).disc.core u₂ →
        (∀ c : X, c.1.1 = (β₁, u₁) → (C β₁).disc.core u₁ ∉ L c) →
        (∀ c : X, c.1.1 = (β₂, u₂) → (C β₂).disc.core u₂ ∉ L c) →
        False := fun β₁ β₂ u₁ u₂ hne hEq hnot1 hnot2 => by
      rcases @trichotomous (B × ClosedD2) WellOrderingRel _ (β₁, u₁) (β₂, u₂) with hlt | heq | hgt
      · let d : X := ⟨((β₁, u₁), (β₂, u₂)), ⟨hlt, hEq⟩⟩
        exact hnot1 d rfl (hΦ_prop d).2.2
      · exact hne heq
      · let d : X := ⟨((β₂, u₂), (β₁, u₁)), ⟨hgt, hEq.symm⟩⟩
        exact hnot2 d rfl (hΦ_prop d).2.2
    have hmixed : ∀ (β₁ β₂ : B) (u₁ u₂ : ClosedD2) (c₁ : X), c₁.1.1.1 = β₁ →
        u₁.1 ∈ Metric.closedBall (c₁.1.1.2 : Euc2) (r_mov c₁ / 2) →
        (∀ c : X, c.1.1.1 = β₂ → u₂.1 ∉ Metric.ball (c.1.1.2 : Euc2) (r_mov c / 2)) →
        Φ c₁ ((C β₁).disc.core u₁) = (C β₂).disc.core u₂ → (β₁, u₁) = (β₂, u₂) := fun β₁ β₂ u₁ u₂ c₁ hc₁ hu₁B hu₂Out hEq => by
      by_contra hne
      have hu₁NotL : (C β₁).disc.core u₁ ∉ L c₁ := by
        intro hL
        have hyL : (C β₂).disc.core u₂ ∈ L_cl c₁ := hEq ▸ (hL_prop c₁).2.2.1 ((hΦ_prop c₁).2.1 hL)
        by_cases h12 : β₂ = β₁
        · subst h12
          by_cases hSelf : c₁.1.1.1 = c₁.1.2.1
          · by_cases hu₂_in34 : u₂.1 ∈ Metric.ball (c₁.1.1.2 : Euc2) (3 * r_mov c₁ / 4)
            · have hge : r_mov c₁ / 2 ≤ ‖u₂.1 - (c₁.1.1.2 : Euc2)‖ := by
                have h := hu₂Out c₁ hc₁; rw [Metric.mem_ball, dist_eq_norm, not_lt] at h; exact h
              have hle : ‖u₂.1 - (c₁.1.1.2 : Euc2)‖ ≤ r_mov c₁ := by
                have h : ‖u₂.1 - (c₁.1.1.2 : Euc2)‖ < 3 * r_mov c₁ / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hu₂_in34
                linarith [(hrmov_b c₁).1]
              exact Set.disjoint_left.mp (hLcl_col c₁) hyL (by rw [hc₁]; exact ⟨u₂, ⟨hge, hle⟩, rfl⟩)
            · have hdisj := hΦ_disjS c₁ hSelf
              have h1 : Φ c₁ ((C β₂).disc.core u₁) ∈ Φ c₁ '' A_in c₁ := by
                refine ⟨(C β₂).disc.core u₁, ?_, rfl⟩; dsimp [A_in]; rw [hc₁]; exact ⟨u₁, hu₁B, rfl⟩
              have h2 : Φ c₁ ((C β₂).disc.core u₁) ∈ (C c₁.1.2.1).disc.core '' {u : ClosedD2 | u.1 ∉ Metric.ball (c₁.1.1.2 : Euc2) (3 * r_mov c₁ / 4)} := by
                rw [← hSelf, hc₁, hEq]; exact ⟨u₂, hu₂_in34, rfl⟩
              exact Set.disjoint_left.mp hdisj h1 h2
          · exact Set.disjoint_left.mp (hLcl_rest c₁ hSelf) hyL (by rw [hc₁]; exact ⟨u₂, hu₂Out c₁ hc₁, rfl⟩)
        · by_cases hg : c₁.1.2.1 = β₂
          · have hdisj := hΦ_disjN c₁ (by rw [hc₁, hg]; exact Ne.symm h12)
            have h1 : Φ c₁ ((C β₁).disc.core u₁) ∈ Φ c₁ '' A_in c₁ := by
              refine ⟨(C β₁).disc.core u₁, ?_, rfl⟩; dsimp [A_in]; rw [hc₁]; exact ⟨u₁, hu₁B, rfl⟩
            have h2 : Φ c₁ ((C β₁).disc.core u₁) ∈ Set.range (C c₁.1.2.1).disc.core := by
              rw [hg, hEq]; exact ⟨u₂, rfl⟩
            exact Set.disjoint_left.mp hdisj h1 h2
          · exact Set.disjoint_left.mp (hLcl_other c₁ β₂ (by rw [hc₁]; exact h12) (Ne.symm hg)) hyL ⟨u₂, rfl⟩
      rw [(hΦ_prop c₁).1 _ hu₁NotL] at hEq
      refine hcontra_fixed β₁ β₂ u₁ u₂ hne hEq (fun c hc => ?_) (fun c hc => ?_)
      · by_cases hcc : c = c₁
        · subst hcc; exact hu₁NotL
        · exfalso
          have hsep := hrmov_sep c c₁ hcc ((congrArg Prod.fst hc).trans hc₁.symm)
          have h2 : ‖u₁.1 - (c₁.1.1.2 : Euc2)‖ ≤ r_mov c₁ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu₁B
          have huEq : (c.1.1.2 : Euc2) = u₁.1 := congrArg (fun p : B × ClosedD2 => (p.2 : Euc2)) hc
          rw [huEq] at hsep
          linarith [(hrmov_b c).1, (hrmov_b c₁).1]
      · exfalso
        have hnotB := hu₂Out c (congrArg Prod.fst hc)
        have huEq : (c.1.1.2 : Euc2) = u₂.1 := congrArg (fun p : B × ClosedD2 => (p.2 : Euc2)) hc
        exact hnotB (by rw [huEq]; exact Metric.mem_ball_self (half_pos (hrmov_b c).1))
    intro β₁ β₂ u₁ u₂ hEq
    by_cases h1 : ∃ c₁ : X, c₁.1.1.1 = β₁ ∧ u₁.1 ∈ Metric.closedBall (c₁.1.1.2 : Euc2) (r_mov c₁ / 2)
    · obtain ⟨c₁, hc₁, hu₁B⟩ := h1
      rw [hC₁_in β₁ c₁ hc₁ u₁ hu₁B] at hEq
      by_cases h2 : ∃ c₂ : X, c₂.1.1.1 = β₂ ∧ u₂.1 ∈ Metric.closedBall (c₂.1.1.2 : Euc2) (r_mov c₂ / 2)
      · obtain ⟨c₂, hc₂, hu₂B⟩ := h2
        rw [hC₁_in β₂ c₂ hc₂ u₂ hu₂B] at hEq
        by_cases hcEq : c₁ = c₂
        · subst hcEq
          have hβEq : β₁ = β₂ := hc₁.symm.trans hc₂; subst hβEq
          have hcoreEq : (C β₁).disc.core u₁ = (C β₁).disc.core u₂ := (Φ c₁).injective hEq
          have huEq : u₁ = u₂ := by
            have hinj := hrmov_inj c₁; rw [hc₁] at hinj
            exact hinj (Metric.closedBall_subset_closedBall (by linarith [(hrmov_b c₁).1]) hu₁B)
              (Metric.closedBall_subset_closedBall (by linarith [(hrmov_b c₁).1]) hu₂B) hcoreEq
          exact Prod.ext rfl huEq
        · exfalso
          have hu₁NotL : (C β₁).disc.core u₁ ∉ L c₁ := fun hL => by
            have h1L : Φ c₁ ((C β₁).disc.core u₁) ∈ L_cl c₁ := (hL_prop c₁).2.2.1 ((hΦ_prop c₁).2.1 hL)
            by_cases h2L : (C β₂).disc.core u₂ ∈ L c₂
            · exact Set.disjoint_left.mp (hLcl_pw hcEq) h1L (hEq ▸ (hL_prop c₂).2.2.1 ((hΦ_prop c₂).2.1 h2L))
            · rw [(hΦ_prop c₂).1 _ h2L] at hEq
              exact Set.disjoint_left.mp (hLcl_Aloc c₁ c₂ (Ne.symm hcEq)) h1L
                (by rw [hEq, hc₂]; exact ⟨u₂, Metric.closedBall_subset_closedBall (by linarith [(hrmov_b c₂).1]) hu₂B, rfl⟩)
          have hu₂NotL : (C β₂).disc.core u₂ ∉ L c₂ := fun hL => by
            have h2L : Φ c₂ ((C β₂).disc.core u₂) ∈ L_cl c₂ := (hL_prop c₂).2.2.1 ((hΦ_prop c₂).2.1 hL)
            rw [(hΦ_prop c₁).1 _ hu₁NotL] at hEq
            exact Set.disjoint_left.mp (hLcl_Aloc c₂ c₁ hcEq) h2L
              (by rw [← hEq, hc₁]; exact ⟨u₁, Metric.closedBall_subset_closedBall (by linarith [(hrmov_b c₁).1]) hu₁B, rfl⟩)
          rw [(hΦ_prop c₁).1 _ hu₁NotL, (hΦ_prop c₂).1 _ hu₂NotL] at hEq
          have hne_pt : (β₁, u₁) ≠ (β₂, u₂) := fun h => by
            have hβ : β₁ = β₂ := (Prod.mk.inj h).1; subst hβ
            have hu : u₁ = u₂ := (Prod.mk.inj h).2; subst hu
            have hsep := hrmov_sep c₁ c₂ hcEq (hc₁.trans hc₂.symm)
            have h1' : ‖u₁.1 - (c₁.1.1.2 : Euc2)‖ ≤ r_mov c₁ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu₁B
            have h2' : ‖u₁.1 - (c₂.1.1.2 : Euc2)‖ ≤ r_mov c₂ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu₂B
            have htri := norm_add_le ((c₁.1.1.2 : Euc2) - u₁.1) (u₁.1 - (c₂.1.1.2 : Euc2))
            rw [show (c₁.1.1.2 : Euc2) - u₁.1 + (u₁.1 - (c₂.1.1.2 : Euc2)) = (c₁.1.1.2 : Euc2) - (c₂.1.1.2 : Euc2) by abel,
              norm_sub_rev (c₁.1.1.2 : Euc2) u₁.1] at htri
            linarith [(hrmov_b c₁).1, (hrmov_b c₂).1]
          refine hcontra_fixed β₁ β₂ u₁ u₂ hne_pt hEq (fun c hc => ?_) (fun c hc => ?_)
          · by_cases hcc : c = c₁
            · subst hcc; exact hu₁NotL
            · exfalso
              have hsep := hrmov_sep c c₁ hcc ((congrArg Prod.fst hc).trans hc₁.symm)
              have h2' : ‖u₁.1 - (c₁.1.1.2 : Euc2)‖ ≤ r_mov c₁ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu₁B
              have huEq : (c.1.1.2 : Euc2) = u₁.1 := congrArg (fun p : B × ClosedD2 => (p.2 : Euc2)) hc
              rw [huEq] at hsep; linarith [(hrmov_b c).1, (hrmov_b c₁).1]
          · by_cases hcc : c = c₂
            · subst hcc; exact hu₂NotL
            · exfalso
              have hsep := hrmov_sep c c₂ hcc ((congrArg Prod.fst hc).trans hc₂.symm)
              have h2' : ‖u₂.1 - (c₂.1.1.2 : Euc2)‖ ≤ r_mov c₂ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu₂B
              have huEq : (c.1.1.2 : Euc2) = u₂.1 := congrArg (fun p : B × ClosedD2 => (p.2 : Euc2)) hc
              rw [huEq] at hsep; linarith [(hrmov_b c).1, (hrmov_b c₂).1]
      · push Not at h2
        have hu₂Out : ∀ c : X, c.1.1.1 = β₂ → u₂.1 ∉ Metric.ball (c.1.1.2 : Euc2) (r_mov c / 2) :=
          fun c hc hb => h2 c hc (Metric.ball_subset_closedBall hb)
        rw [hC₁_out β₂ u₂ hu₂Out] at hEq
        exact hmixed β₁ β₂ u₁ u₂ c₁ hc₁ hu₁B hu₂Out hEq
    · push Not at h1
      have hu₁Out : ∀ c : X, c.1.1.1 = β₁ → u₁.1 ∉ Metric.ball (c.1.1.2 : Euc2) (r_mov c / 2) :=
        fun c hc hb => h1 c hc (Metric.ball_subset_closedBall hb)
      rw [hC₁_out β₁ u₁ hu₁Out] at hEq
      by_cases h2 : ∃ c₂ : X, c₂.1.1.1 = β₂ ∧ u₂.1 ∈ Metric.closedBall (c₂.1.1.2 : Euc2) (r_mov c₂ / 2)
      · obtain ⟨c₂, hc₂, hu₂B⟩ := h2
        rw [hC₁_in β₂ c₂ hc₂ u₂ hu₂B] at hEq
        exact (hmixed β₂ β₁ u₂ u₁ c₂ hc₂ hu₂B hu₁Out hEq.symm).symm
      · push Not at h2
        have hu₂Out : ∀ c : X, c.1.1.1 = β₂ → u₂.1 ∉ Metric.ball (c.1.1.2 : Euc2) (r_mov c / 2) :=
          fun c hc hb => h2 c hc (Metric.ball_subset_closedBall hb)
        rw [hC₁_out β₂ u₂ hu₂Out] at hEq
        by_contra hne
        exact hcontra_fixed β₁ β₂ u₁ u₂ hne hEq
          (fun c hc => absurd (by rw [congrArg (fun p : B × ClosedD2 => (p.2 : Euc2)) hc]; exact Metric.mem_closedBall_self (half_pos (hrmov_b c).1).le)
            (h1 c (congrArg Prod.fst hc)))
          (fun c hc => absurd (by rw [congrArg (fun p : B × ClosedD2 => (p.2 : Euc2)) hc]; exact Metric.mem_closedBall_self (half_pos (hrmov_b c).1).le)
            (h2 c (congrArg Prod.fst hc)))
  have hC₁_coreBdy_pw : Pairwise fun β₁ β₂ : B =>
      Disjoint (Set.range (C₁ β₁).disc.core ∪ Set.range (b₀ β₁).map)
        (Set.range (C₁ β₂).disc.core ∪ Set.range (b₀ β₂).map) := by
    have hcore_bdy : ∀ β₁ β₂ : B, β₁ ≠ β₂ → Disjoint (Set.range (C₁ β₁).disc.core) (Set.range (b₀ β₂).map) := by
      intro β₁ β₂ hne; rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hB
      by_cases h1 : ∃ c : X, c.1.1.1 = β₁ ∧ u.1 ∈ Metric.closedBall (c.1.1.2 : Euc2) (r_mov c / 2)
      · obtain ⟨c, hc₁, huB⟩ := h1
        rw [hC₁_in β₁ c hc₁ u huB] at hB
        by_cases hg : c.1.2.1 = β₂
        · exact Set.disjoint_left.mp (hη₀_disj β₂ c hg)
            ⟨(C β₁).disc.core u, by dsimp [A_in]; rw [hc₁]; exact ⟨u, huB, rfl⟩, rfl⟩ hB
        · by_cases hL : (C β₁).disc.core u ∈ L c
          · exact Set.disjoint_left.mp (hLcl_bdy c β₂ (Ne.symm hg))
              ((hL_prop c).2.2.1 ((hΦ_prop c).2.1 hL)) (Set.range_comp_subset_range _ _ hB)
          · rw [(hΦ_prop c).1 _ hL] at hB
            exact Set.disjoint_left.mp (hDisj_bdy β₁ β₂ hne)
              ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩ (Set.range_comp_subset_range _ _ hB)
      · push Not at h1
        rw [hC₁_out β₁ u fun c hc hb => h1 c hc (Metric.ball_subset_closedBall hb)] at hB
        exact Set.disjoint_left.mp (hDisj_bdy β₁ β₂ hne)
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩ (Set.range_comp_subset_range _ _ hB)
    intro β₁ β₂ hne
    refine Disjoint.union_left ?_ ?_
    · refine Disjoint.union_right ?_ (hcore_bdy β₁ β₂ hne)
      rw [Set.disjoint_left]; rintro _ ⟨u₁, rfl⟩ ⟨u₂, hEq⟩
      exact hne (congrArg Prod.fst (hC₁_glob_inj β₁ β₂ u₁ u₂ hEq.symm))
    · refine Disjoint.union_right (hcore_bdy β₂ β₁ hne.symm).symm ?_
      rw [Set.disjoint_left]; rintro y ⟨p, rfl⟩ hy2
      exact Set.disjoint_left.mp (hDisj_bdy β₁ β₂ hne)
        ⟨(subDiscAttachingCoord (α := 0) (by norm_num) (hη₀0 β₁) (hη₀32 β₁) p).1,
          (C β₁).disc.agrees_boundary (subDiscAttachingCoord (α := 0) (by norm_num) (hη₀0 β₁) (hη₀32 β₁) p)⟩
        (Set.range_comp_subset_range _ _ hy2)
  have hC₁_lf : LocallyFinite (fun β => Set.range (C₁ β).disc.framing) := by
    intro x
    obtain ⟨U, hUm, hUf⟩ := hV_lf x
    have hHit_fin : ∀ γ : B, {β : B | (V β ∩ Set.range (C γ).disc.framing).Nonempty}.Finite := fun γ =>
      step1_locallyFinite_finite_hits hV_lf (isCompact_range (C γ).disc.framing.continuous)
    refine ⟨U, hUm, (hUf.union (hUf.biUnion fun γ _ => hHit_fin γ)).subset ?_⟩
    intro β ⟨y, hyC, hyU⟩
    rcases hC₁_rng β hyC with h1 | h2
    · exact Or.inl ⟨y, hV_sub β h1, hyU⟩
    · rcases mem_iUnion.mp h2 with ⟨⟨c, hcβ⟩, hcL⟩
      refine Or.inr (mem_iUnion₂.mpr ⟨c.1.2.1, ⟨y, (hL_prop c).2.2.2 hcL, hyU⟩, ?_⟩)
      have hEq := (hMove_hit _ _ c.2).2
      exact ⟨(C β).disc.core c.1.1.2,
        hV_sub β ⟨(c.1.1.2, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩,
        ⟨(c.1.2.2, ⟨0, mem_closedBall_self zero_le_one⟩), by rw [← hcβ]; exact hEq.symm⟩⟩
  let A_cb (β : B) : Set M := Set.range (C₁ β).disc.core ∪ Set.range (b₀ β).map
  have hAcb_cpt (β : B) : IsCompact (A_cb β) :=
    (isCompact_range (C₁ β).disc.core.continuous).union (isCompact_range (b₀ β).isEmbedding.continuous)
  have hAcb_sub (β : B) : A_cb β ⊆ Set.range (C₁ β).disc.framing := by
    rintro _ (⟨u, rfl⟩ | ⟨p, rfl⟩)
    · exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
    · exact ⟨p.1, (C₁ β).disc.agrees_boundary p⟩
  obtain ⟨V_sep, hVsep_o, hVsep_sub, hVsep_pw, _, _, _, _⟩ :=
    exists_locallyFinite_disjoint_controlled_thickenings
      (r := fun _ : M => (0 : HalfLine)) continuous_const
      (K := ∅) isClosed_empty A_cb hAcb_cpt (fun _ => disjoint_empty _) hC₁_coreBdy_pw
      (hC₁_lf.subset hAcb_sub) (fun _ => 1) (fun _ => zero_lt_one)
  choose C₂ hC₂_V hC₂_sub _ _ hC₂_core hC₂_col using
    fun β => (C₁ β).exists_thinning_into_open (hVsep_o β) (hVsep_sub β)
  have hC₂_pw : Pairwise (fun β₁ β₂ => Disjoint (Set.range (C₂ β₁).disc.framing) (Set.range (C₂ β₂).disc.framing)) :=
    fun β₁ β₂ hne => (hVsep_pw hne).mono ((hC₂_V β₁).trans subset_closure) ((hC₂_V β₂).trans subset_closure)
  have hC₂_lf : LocallyFinite (fun β => Set.range (C₂ β).disc.framing) := hC₁_lf.subset hC₂_sub
  have hC'_ex : ∀ β : B, ∃ (ρ : ℝ)
      (hη'0 : 0 < η₀ β * ρ) (hη'32 : η₀ β * ρ ≤ 1 / 32)
      (C' : SmoothCap4D ((b β).subDisc (α := 0) (by norm_num) hη'0 hη'32)),
      0 < ρ ∧ ρ ≤ 1 / 32 ∧
      Function.Injective C'.disc.framing ∧
      Set.range C'.disc.framing ⊆ Set.range (C₂ β).disc.framing ∧
      (∀ p : StandardHandle, C'.disc.framing p = (C₂ β).disc.extMap (euc2ProdToEuc4 (p.1.1, ρ • p.2.1))) := fun β => by
    have hInjCore : Function.Injective (C₂ β).disc.core := fun u₁ u₂ hEq => by
      rw [hC₂_core β u₁, hC₂_core β u₂] at hEq
      exact congrArg Prod.snd (hC₁_glob_inj β β u₁ u₂ hEq)
    obtain ⟨ρ, hη'0, hη'32, C', hρ0, hρ32, hInj, hSub, _, hFr⟩ :=
      fplus06c1_smoothCap_embedded_subDisc_exact (hη₀0 β) (hη₀32 β) (C₂ β) hInjCore
    exact ⟨ρ, hη'0, hη'32, C', hρ0, hρ32, hInj, hSub, hFr⟩
  choose ρ_sub hη0 hη32 C' hρs0 hρs32 hC'_inj hC'_sub2 hC'_fr using hC'_ex
  have hC'_1hop : ∀ β : B, Set.range (C' β).disc.framing ⊆
      Set.range (C β).disc.framing ∪ ⋃ (γ : B) (_ : (Set.range (C β).disc.framing ∩ V γ).Nonempty), V γ := fun β y hy => by
    rcases hC₁_rng β (hC₂_sub β (hC'_sub2 β hy)) with h1 | h2
    · exact Or.inl h1
    · rcases mem_iUnion.mp h2 with ⟨⟨c, hcβ⟩, hcL⟩
      refine Or.inr (mem_iUnion₂.mpr ⟨c.1.2.1, ?_, (hL_prop c).2.2.2 hcL⟩)
      have hEq := (hMove_hit _ _ c.2).2
      exact ⟨(C β).disc.core c.1.1.2,
        ⟨(c.1.1.2, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩,
        hV_sub c.1.2.1 ⟨(c.1.2.2, ⟨0, mem_closedBall_self zero_le_one⟩), by rw [← hcβ]; exact hEq.symm⟩⟩
  have hC'_outer : ∀ β : B, ∃ r_in : ℝ, 1 / 2 ≤ r_in ∧ r_in < 1 ∧
      ∀ p : StandardHandle, r_in ≤ ‖(p.1 : Euc2)‖ →
        (C' β).disc.framing p = (C β).disc.extMap (euc2ProdToEuc4 (p.1.1, (η₀ β * ρ_sub β) • p.2.1)) := fun β => by
    obtain ⟨r₁, _, hr11, hC₁_eq⟩ := hC₁_collar β
    obtain ⟨r₂, hr21, hC₂_eq⟩ := hC₂_col β
    let r_in : ℝ := max (1 / 2) (max r₁ r₂)
    refine ⟨r_in, le_max_left _ _, max_lt (by norm_num) (max_lt hr11 hr21), fun p hp => ?_⟩
    have hv_bd : ‖ρ_sub β • p.2.1‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρs0 β)]
      nlinarith [hρs0 β, hρs32 β, norm_nonneg p.2.1, mem_closedBall_zero_iff.mp p.2.2]
    let q : StandardHandle := (p.1, ⟨ρ_sub β • p.2.1, mem_closedBall_zero_iff.mpr hv_bd⟩)
    have hq_ge1 : r₁ ≤ ‖(q.1 : Euc2)‖ := ((le_max_left r₁ r₂).trans (le_max_right _ _)).trans hp
    have hq_ge2 : r₂ ≤ ‖(q.1 : Euc2)‖ := ((le_max_right r₁ r₂).trans (le_max_right _ _)).trans hp
    calc (C' β).disc.framing p
        = (C₂ β).disc.extMap (handleToEuc4 q) := hC'_fr β p
      _ = (C₂ β).disc.framing q := (C₂ β).disc.extMap_eq q
      _ = (C₁ β).disc.framing q := hC₂_eq q hq_ge2
      _ = (C₀ β).disc.framing q := hC₁_eq q hq_ge1
      _ = (C β).disc.extMap (euc2ProdToEuc4 (p.1.1, η₀ β • (ρ_sub β • p.2.1))) :=
          fplus06c1_subCap_zero_framing (C β) (hη₀0 β) (hη₀32 β) q
      _ = (C β).disc.extMap (euc2ProdToEuc4 (p.1.1, (η₀ β * ρ_sub β) • p.2.1)) := by
          rw [smul_smul]
  refine ⟨fun β => η₀ β * ρ_sub β, hη0, hη32, C', hC'_inj,
    fun β₁ β₂ hne => (hC₂_pw hne).mono (hC'_sub2 β₁) (hC'_sub2 β₂),
    hC'_1hop, hC'_outer,
    fun β => by
      rw [Set.disjoint_left]; intro y hy hyZ
      rcases hC'_1hop β hy with h1 | h2
      · exact Set.disjoint_left.mp (hV_Z β) (hV_sub β h1) hyZ
      · rcases mem_iUnion₂.mp h2 with ⟨γ, _, hyγ⟩
        exact Set.disjoint_left.mp (hV_Z γ) hyγ hyZ,
    hC₂_lf.subset hC'_sub2⟩

/-! ## Section 2 — Inner-Disc Restriction of Globally Embedded `SmoothCap4D` -/

/-- **Inner-Disc Restriction (`fplus_smoothCap_restrict_inner_disc`)**:
Restricts any globally embedded `C : SmoothCap4D b` to `{‖u‖ ≤ r₀}` (`0 < r₀ < 1`) via
`affDisc4D 0 r₀`, preserving global framing injectivity and exact `affDisc4D 0 r₀` framing/boundary! -/
theorem fplus_smoothCap_restrict_inner_disc
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (hC_inj : Function.Injective C.disc.framing)
    {r₀ : ℝ} (hr₀0 : 0 < r₀) (hr₀1 : r₀ < 1) :
    ∃ (b_in : FramedDiskBoundary M K) (C_in : SmoothCap4D b_in),
      (∀ p : attachingRegion,
        b_in.map p = C.disc.extMap (affDisc4D 0 r₀ (handleToEuc4 p.1))) ∧
      (∀ z : Euc4, C_in.disc.extMap z = C.disc.extMap (affDisc4D 0 r₀ z)) ∧
      (∀ p : StandardHandle,
        C_in.disc.framing p = C.disc.extMap (affDisc4D 0 r₀ (handleToEuc4 p))) ∧
      Function.Injective C_in.disc.framing ∧
      Set.range C_in.disc.framing =
        C.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r₀} ∧
      C_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
        C.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ < r₀} := by
  let L_aff : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((r₀ • euc4FstCLM).prod euc4SndCLM)
  have hL_eq : ∀ z : Euc4, L_aff z = affDisc4D 0 r₀ z := fun z => by
    simp [L_aff, affDisc4D, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM]
  have hL_bij : Function.Bijective L_aff := by
    let L_inv : Euc4 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp ((r₀⁻¹ • euc4FstCLM).prod euc4SndCLM)
    have h1 : ∀ z : Euc4, L_inv (L_aff z) = z := fun z => by
      simp [L_inv, L_aff, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM,
        smul_smul, inv_mul_cancel₀ hr₀0.ne', euc2ProdToEuc4_euc4ToEuc2Prod]
    have h2 : ∀ z : Euc4, L_aff (L_inv z) = z := fun z => by
      simp [L_inv, L_aff, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM,
        smul_smul, mul_inv_cancel₀ hr₀0.ne', euc2ProdToEuc4_euc4ToEuc2Prod]
    exact ⟨Function.LeftInverse.injective h1, Function.RightInverse.surjective h2⟩
  let scaleH : StandardHandle → StandardHandle := fun p =>
    (⟨r₀ • p.1.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀0]
      nlinarith [mem_closedBall_zero_iff.mp p.1.2])⟩, p.2)
  have hscale_eq : ∀ p : StandardHandle, affDisc4D 0 r₀ (handleToEuc4 p) = handleToEuc4 (scaleH p) := fun p => by
    simp [affDisc4D, handleToEuc4, scaleH]
  have hscale_inj : Function.Injective scaleH := fun p₁ p₂ hEq => by
    have h1 : r₀ • p₁.1.1 = r₀ • p₂.1.1 := congrArg (fun q : StandardHandle => q.1.1) hEq
    have h2 : p₁.2 = p₂.2 := by simpa [scaleH] using congrArg Prod.snd hEq
    exact Prod.ext (Subtype.ext (smul_right_injective Euc2 hr₀0.ne' h1)) h2
  have hscale_fr : ∀ p : StandardHandle,
      C.disc.extMap (affDisc4D 0 r₀ (handleToEuc4 p)) = C.disc.framing (scaleH p) := fun p => by
    rw [hscale_eq p, C.disc.extMap_eq]
  have hmap_cont : Continuous (fun p : attachingRegion => C.disc.extMap (affDisc4D 0 r₀ (handleToEuc4 p.1))) :=
    C.disc.contMDiff_extMap.continuous.comp
      ((L_aff.continuous.congr hL_eq).comp (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val))
  have hmap_inj : Function.Injective (fun p : attachingRegion => C.disc.extMap (affDisc4D 0 r₀ (handleToEuc4 p.1))) := by
    intro p₁ p₂ hEq
    dsimp only at hEq
    rw [hscale_fr p₁.1, hscale_fr p₂.1] at hEq
    exact Subtype.ext (hscale_inj (hC_inj hEq))
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  let b_in : FramedDiskBoundary M K :=
    { map := fun p => C.disc.extMap (affDisc4D 0 r₀ (handleToEuc4 p.1))
      isEmbedding := (hmap_cont.isClosedEmbedding hmap_inj).isEmbedding
      disjoint_obstacle := by
        rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
        dsimp only at hK
        rw [hscale_fr p.1] at hK
        exact Set.disjoint_left.mp C.disc.disjoint_K ⟨scaleH p.1, rfl⟩ hK }
  let ext_in : Euc4 → M := fun z => C.disc.extMap (affDisc4D 0 r₀ z)
  have hext_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ext_in := by
    have hfn : ext_in = C.disc.extMap ∘ ⇑L_aff := funext fun z => by simp [ext_in, hL_eq z]
    rw [hfn]
    exact C.disc.contMDiff_extMap.comp L_aff.contDiff.contMDiff
  let fr_in : C(StandardHandle, M) :=
    ⟨fun p => ext_in (handleToEuc4 p), hext_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
  have hfr_inj : Function.Injective fr_in := fun p₁ p₂ hEq => by
    change C.disc.extMap (affDisc4D 0 r₀ (handleToEuc4 p₁)) =
      C.disc.extMap (affDisc4D 0 r₀ (handleToEuc4 p₂)) at hEq
    rw [hscale_fr p₁, hscale_fr p₂] at hEq
    exact hscale_inj (hC_inj hEq)
  let D_in : CInfFramedDisc b_in :=
    { framing := fr_in
      extMap := ext_in
      contMDiff_extMap := hext_cd
      extMap_eq := fun _ => rfl
      agrees_boundary := fun _ => rfl
      locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ hEq => hfr_inj hEq⟩
      disjoint_K := by
        rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
        change C.disc.extMap (affDisc4D 0 r₀ (handleToEuc4 p)) ∈ K at hK
        rw [hscale_fr p] at hK
        exact Set.disjoint_left.mp C.disc.disjoint_K ⟨scaleH p, rfl⟩ hK }
  have hbij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D_in.extMap (handleToEuc4 p)) ∘ D_in.extMap) (handleToEuc4 p)) := fun p => by
    have hcomp_eq : (chartAt Euc4 (D_in.extMap (handleToEuc4 p)) ∘ D_in.extMap) =
        (chartAt Euc4 (C.disc.extMap (handleToEuc4 (scaleH p))) ∘ C.disc.extMap) ∘ L_aff := by
      funext z; dsimp [D_in, ext_in]; rw [hL_eq z, hscale_eq p]
    rw [hcomp_eq]
    have hdiff_C : DifferentiableAt ℝ (chartAt Euc4 (C.disc.extMap (handleToEuc4 (scaleH p))) ∘ C.disc.extMap)
        (L_aff (handleToEuc4 p)) := by
      rw [hL_eq, hscale_eq p]
      have hE_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (chartAt Euc4 (C.disc.extMap (handleToEuc4 (scaleH p))) ∘ C.disc.extMap) (handleToEuc4 (scaleH p)) :=
        (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          C.disc.contMDiff_extMap.contMDiffAt
      exact (contMDiffAt_iff_contDiffAt.mp hE_at).differentiableAt (by simp)
    rw [fderiv_comp (handleToEuc4 p) hdiff_C L_aff.differentiableAt, L_aff.fderiv]
    rw [hL_eq, hscale_eq p]
    exact (C.bij_fderiv (scaleH p)).comp hL_bij
  let C_in : SmoothCap4D b_in :=
    { disc := D_in
      bij_fderiv := hbij
      open_disj_bdy := by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
        rw [← D_in.agrees_boundary q] at hq
        have hpq := hfr_inj hq.symm
        have h1 : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
        have h2 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
        rw [hpq] at h1; linarith }
  refine ⟨b_in, C_in, fun _ => rfl, fun _ => rfl, fun _ => rfl, hfr_inj, ?_, ?_⟩
  · ext y; constructor
    · rintro ⟨p, rfl⟩
      refine ⟨scaleH p, ?_, (hscale_fr p).symm⟩
      change ‖r₀ • p.1.1‖ ≤ r₀
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀0]
      nlinarith [mem_closedBall_zero_iff.mp p.1.2]
    · rintro ⟨q, hq, rfl⟩
      let p : StandardHandle :=
        (⟨r₀⁻¹ • q.1.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₀0]
          exact (inv_mul_le_iff₀ hr₀0).mpr (by simpa using hq))⟩, q.2)
      refine ⟨p, ?_⟩
      change C.disc.extMap (affDisc4D 0 r₀ (handleToEuc4 p)) = C.disc.framing q
      rw [hscale_fr p]
      congr 1; ext i
      · simp [scaleH, p, smul_smul, mul_inv_cancel₀ hr₀0.ne']
      · rfl
  · ext y; constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨scaleH p, ?_, (hscale_fr p).symm⟩
      change ‖r₀ • p.1.1‖ < r₀
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀0]
      have h1 : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
      nlinarith
    · rintro ⟨q, hq, rfl⟩
      have hlt : ‖(q.1 : Euc2)‖ < r₀ := hq
      let p : StandardHandle :=
        (⟨r₀⁻¹ • q.1.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₀0]
          exact (inv_mul_le_iff₀ hr₀0).mpr (by linarith))⟩, q.2)
      refine ⟨p, ?_, ?_⟩
      · change (p.1 : Euc2) ∈ OpenD2
        rw [OpenD2, mem_ball_zero_iff]
        change ‖r₀⁻¹ • q.1.1‖ < 1
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₀0]
        exact (inv_mul_lt_iff₀ hr₀0).mpr (by linarith)
      · change C.disc.extMap (affDisc4D 0 r₀ (handleToEuc4 p)) = C.disc.framing q
        rw [hscale_fr p]
        congr 1; ext i
        · simp [scaleH, p, smul_smul, mul_inv_cancel₀ hr₀0.ne']
        · rfl

end UnembedOuterAnnulus

/-! ## Section 3 — Planar-Patch Matched 4D Necks & Glued Target Gropes (`CInfFramedDisc`) -/

section PlanarPatchTargetGropes

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Flat data bundle for planar-patch (`CInfFramedDisc`) matched 4D tube necks & pairwise
body-disjoint height-`(a + 1)` glued target gropes (exact twin of `Step1HandleGropeTubeData`). -/
structure FPlusPatchGropeTubeData
    {K : Set M} {a : ℕ} {b_F : FramedDiskBoundary M K} (F_patch : CInfFramedDisc b_F)
    {b_ext : FramedDiskBoundary M K}
    (T_ext : SmoothModelGrope4D b_ext (a + 1)) (D_ext : SmoothCap4D b_ext)
    (W_h V_ext_h O_F Z_core Z_forb Z_capsA Z_allC Z_other : Set M)
    {N m : ℕ} {b_C : Fin N → FramedDiskBoundary M K} (C_fam : ∀ i : Fin N, SmoothCap4D (b_C i))
    (own : Fin m → Fin N) (x_s : Fin m → ClosedD2) (r_0 : Fin m → ℝ) where
  r_k : Fin m → ℝ
  ρ_k : Fin m → ℝ
  wScale : Fin m → ℝ
  U_tube : Fin m → Set Euc4
  φ_tube : Fin m → Euc4 → M
  b_tgt : Fin m → FramedDiskBoundary M K
  G_tgt : ∀ k : Fin m, SmoothModelGrope4D (b_tgt k) (a + 1)
  hrk0 : ∀ k, 0 < r_k k
  hrk_lt : ∀ k, r_k k < r_0 k / 4
  hρk0 : ∀ k, 0 < ρ_k k
  hρk1 : ∀ k, ρ_k k ≤ 1
  hw0 : ∀ k, 0 < wScale k
  hwMax : ∀ k, wScale k ≤ tubeMaxWidth
  hUt_open : ∀ k, IsOpen (U_tube k)
  hUt_sub : ∀ k, tubeNeck4D 1 1 (wScale k) '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_tube k
  hφ_cd : ∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (φ_tube k) (U_tube k)
  hφ_bij : ∀ k, ∀ w ∈ U_tube k, Function.Bijective (fderiv ℝ (chartAt Euc4 (φ_tube k w) ∘ φ_tube k) w)
  hφ_inj : ∀ k, Set.InjOn (φ_tube k) (tubeNeck4D 1 1 (wScale k) '' {z : Euc4 |
    1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
  hOuter : ∀ k (z : Euc4), ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
    φ_tube k (tubeNeck4D 1 1 (wScale k) z) =
      (C_fam (own k)).disc.extMap (euc2ProdToEuc4
        ((x_s k : Euc2) + r_k k • (euc4ToEuc2Prod z).1, ρ_k k • (euc4ToEuc2Prod z).2))
  hInner : ∀ k (p : attachingRegion),
    (b_tgt k).flipV.map p =
      φ_tube k (tubeNeck4D 1 1 (wScale k) (euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1.1, p.1.2.1)))
  hTube_sub : ∀ k, φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' {z : Euc4 |
    1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ⊆
    (O_F ∩ (F_patch.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})) \
      (Z_core ∪ Z_forb ∪ Z_capsA ∪ Set.range b_F.map)
  hTube_pw : Pairwise fun k₁ k₂ => Disjoint
    (φ_tube k₁ '' (tubeNeck4D 1 1 (wScale k₁) '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
    (φ_tube k₂ '' (tubeNeck4D 1 1 (wScale k₂) '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
  hStart_disj : ∀ (k : Fin m) (i : Fin N) (u v : Euc2), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
    (∀ k' : Fin m, own k' = i → r_k k' ≤ ‖u - (x_s k' : Euc2)‖) →
    (∀ k' : Fin m, own k' = i → ‖u - (x_s k' : Euc2)‖ ≤ r_0 k' → ‖v‖ ≤ ρ_k k') →
    (own k ≠ i → (C_fam i).disc.extMap (euc2ProdToEuc4 (u, v)) ∉
      φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' {z : Euc4 |
        1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) ∧
    (own k = i → (C_fam i).disc.extMap (euc2ProdToEuc4 (u, v)) ∉
      φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' {z : Euc4 |
        1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
  hStart_near : ∀ k (u v : Euc2), r_k k ≤ ‖u - (x_s k : Euc2)‖ →
    ‖u - (x_s k : Euc2)‖ ≤ (129 / 128 : ℝ) * r_k k → ‖v‖ ≤ ρ_k k →
    (C_fam (own k)).disc.extMap (euc2ProdToEuc4 (u, v)) ∉ Set.range F_patch.core
  hGtgt_sub_W : ∀ k, SmoothModelGrope4D.bodyCarrier (G_tgt k) ⊆ W_h \ (Z_core ∪ Z_forb)
  hGtgt_pieces : ∀ k, SmoothModelGrope4D.bodyCarrier (G_tgt k) ⊆
    Set.range D_ext.disc.framing ∪ SmoothModelGrope4D.bodyCarrier T_ext ∪ V_ext_h
  hGtgt_capsA_out : ∀ k, SmoothModelGrope4D.bodyCarrier (G_tgt k) ⊆
    SmoothModelGrope4D.bodyCarrier T_ext ∪ Z_capsAᶜ
  hGtgt_caps : ∀ k, SmoothModelGrope4D.capsCarrier (G_tgt k) ⊆ SmoothModelGrope4D.capsCarrier T_ext
  hGtgt_openCaps : ∀ k,
    SmoothModelGrope4D.openCapsCarrier (G_tgt k) ⊆ SmoothModelGrope4D.openCapsCarrier T_ext
  hGtgt_pw : Pairwise fun k₁ k₂ =>
    Disjoint (SmoothModelGrope4D.bodyCarrier (G_tgt k₁)) (SmoothModelGrope4D.bodyCarrier (G_tgt k₂))
  hGtgt_inter_tube : ∀ k, SmoothModelGrope4D.bodyCarrier (G_tgt k) ∩
    (φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' {z : Euc4 |
      1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) =
    Set.range (b_tgt k).map
  hGtgt_disj_other_tube : ∀ k₁ k₂, k₁ ≠ k₂ →
    Disjoint (SmoothModelGrope4D.bodyCarrier (G_tgt k₁))
      (φ_tube k₂ '' (tubeNeck4D 1 1 (wScale k₂) '' {z : Euc4 |
        1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
  hGtgt_disj_allC : ∀ k, Disjoint (SmoothModelGrope4D.bodyCarrier (G_tgt k)) Z_allC
  hGtgt_disj_other : ∀ k, Disjoint (SmoothModelGrope4D.bodyCarrier (G_tgt k)) Z_other

set_option maxHeartbeats 2800000 in
/-- **Planar-Patch Matched Necks & Glued Target Gropes (`fplus_singlePatch_build_necks_and_target_gropes`)**:
Given an embedded planar patch `F_patch : CInfFramedDisc b_F`, an exterior height-`(a + 1)` grope
`(T_ext, D_ext)` with parallel shifted copies `(T_e k, D_e k)` hitting `F_patch` transversely at
distinct points `u_e k ∈ OpenD2`, and `m` transverse hits `(own k, x_s k, u_s k)` of `C_fam`,
wires `UniDrv_M2_04A.p1bStep3_uniDrv_patch_build_matched_necks` +
`step1_thin_meridAnnulus_clear_core` + `step1_meridAnnulus_glue_grope` to construct `m` pairwise
body-disjoint target gropes `G_tgt k` and matched 4D tube necks `φ_tube k`! -/
theorem fplus_singlePatch_build_necks_and_target_gropes
    {K : Set M} {a : ℕ} {b_F : FramedDiskBoundary M K}
    (F_patch : CInfFramedDisc b_F)
    (hF_inj : Function.Injective F_patch.framing)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_patch.extMap (handleToEuc4 p)) ∘ F_patch.extMap) (handleToEuc4 p)))
    {b_ext : FramedDiskBoundary M K}
    (T_ext : SmoothModelGrope4D b_ext (a + 1)) (D_ext : SmoothCap4D b_ext)
    {W_h V_ext_h O_F Z_core Z_forb Z_capsA Z_allC Z_other : Set M}
    (_hWh_open : IsOpen W_h) (hWh_K : Disjoint W_h K)
    (hVext_open : IsOpen V_ext_h) (hVext_sub_W : V_ext_h ⊆ W_h)
    (hOF_open : IsOpen O_F) (hCore_sub_OF : Set.range F_patch.core ⊆ O_F) (hOF_sub_W : O_F ⊆ W_h)
    (hZcore_cl : IsClosed Z_core) (hZforb_cl : IsClosed Z_forb)
    (hZcapsA_cl : IsClosed Z_capsA) (hZallC_cl : IsClosed Z_allC) (hZother_cl : IsClosed Z_other)
    (hCore_sub_Zcore : Set.range F_patch.core ⊆ Z_core)
    (hOF_inter_Zcore : O_F ∩ Z_core ⊆ Set.range F_patch.core)
    (hZforb_disj_core : Disjoint Z_forb (Set.range F_patch.core))
    (hZcapsA_disj_core : Disjoint Z_capsA (Set.range F_patch.core))
    (hD_sub_Vext : Set.range D_ext.disc.framing ⊆ V_ext_h)
    (hD_disj_bad : Disjoint (Set.range D_ext.disc.framing) (Z_forb ∪ Z_capsA))
    (hD_disj_allC : Disjoint (Set.range D_ext.disc.framing) Z_allC)
    (hD_disj_other : Disjoint (Set.range D_ext.disc.framing) Z_other)
    (hD_inter_Zcore : Set.range D_ext.disc.framing ∩ Z_core ⊆ Set.range F_patch.core)
    (hT_sub_W : SmoothModelGrope4D.bodyCarrier T_ext ⊆ W_h)
    (hT_disj_bad : Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) (Z_core ∪ Z_forb))
    (hT_disj_allC : Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) Z_allC)
    (hT_disj_other : Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) Z_other)
    (hT_open_sub_capsA : SmoothModelGrope4D.openCapsCarrier T_ext ⊆ Z_capsA)
    {N m : ℕ} {b_C : Fin N → FramedDiskBoundary M K} (C_fam : ∀ i : Fin N, SmoothCap4D (b_C i))
    (own : Fin m → Fin N) (x_s : Fin m → ClosedD2) (u_s : Fin m → Euc2) (r_0 : Fin m → ℝ)
    (hr0_pos : ∀ k, 0 < r_0 k) (hx_in : ∀ k, ‖(x_s k : Euc2)‖ + 6 * r_0 k < 1)
    (hx_disj : ∀ k₁ k₂, k₁ ≠ k₂ → own k₁ = own k₂ → 6 * r_0 k₁ + 6 * r_0 k₂ < ‖(x_s k₁ : Euc2) - (x_s k₂ : Euc2)‖)
    (hus_open : ∀ k, u_s k ∈ OpenD2)
    (hus_inj : Function.Injective u_s)
    (hHit_s : ∀ k, (C_fam (own k)).disc.core (x_s k) = F_patch.extMap (euc2ProdToEuc4 (u_s k, 0)))
    (hTr_s : ∀ k, IsManifoldTransverseAt 4 (discCoreMap4D (C_fam (own k)).disc)
      (fun u : Euc2 => F_patch.extMap (euc2ProdToEuc4 (u, 0))) (x_s k).1 (u_s k))
    (hC_core_hits : ∀ (i : Fin N) (x : ClosedD2), (C_fam i).disc.core x ∈ Set.range F_patch.core →
      ∃ k : Fin m, own k = i ∧ x = x_s k)
    (hC_far_disj : ∀ i : Fin N,
      Disjoint ((C_fam i).disc.framing '' {p : StandardHandle |
        ∀ k : Fin m, own k = i → r_0 k ≤ ‖(p.1 : Euc2) - (x_s k : Euc2)‖})
        (Set.range F_patch.core))
    -- `m` parallel shifted copies of `(T_ext, D_ext)` hitting `F_patch` off `range u_s`:
    (α_c : Fin m → ℝ) (ρ_c : ℝ)
    (hαc : ∀ k, |α_c k| ≤ gropeShiftBound (a + 1)) (hρc0 : 0 < ρ_c) (hρc32 : ρ_c ≤ 1 / 32)
    (u_e : Fin m → Euc2)
    (hue_open : ∀ k, u_e k ∈ OpenD2)
    (hue_inj : Function.Injective u_e)
    (hue_notUs : ∀ k₁ k₂, u_s k₁ ≠ u_e k₂)
    (hDe_hit : ∀ k,
      let hα16 : |α_c k| ≤ 1 / 16 := ((hαc k).trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)
      (D_ext.subCap hα16 hρc0 hρc32).disc.core ⟨0, mem_closedBall_self zero_le_one⟩ =
        F_patch.extMap (euc2ProdToEuc4 (u_e k, 0)))
    (hDe_uniq : ∀ k (x : ClosedD2),
      let hα16 : |α_c k| ≤ 1 / 16 := ((hαc k).trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)
      (D_ext.subCap hα16 hρc0 hρc32).disc.core x ∈ Set.range F_patch.core →
      x = ⟨0, mem_closedBall_self zero_le_one⟩)
    (hDe_tr : ∀ k,
      let hα16 : |α_c k| ≤ 1 / 16 := ((hαc k).trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)
      IsManifoldTransverseAt 4 (discCoreMap4D (D_ext.subCap hα16 hρc0 hρc32).disc)
        (fun u : Euc2 => F_patch.extMap (euc2ProdToEuc4 (u, 0))) 0 (u_e k))
    (hDe_inj : ∀ k,
      let hα16 : |α_c k| ≤ 1 / 16 := ((hαc k).trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)
      Set.InjOn (D_ext.subCap hα16 hρc0 hρc32).disc.framing Set.univ)
    (hDe_pw : Pairwise fun k₁ k₂ : Fin m =>
      let hα1 : |α_c k₁| ≤ 1 / 16 := ((hαc k₁).trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)
      let hα2 : |α_c k₂| ≤ 1 / 16 := ((hαc k₂).trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)
      Disjoint (Set.range (D_ext.subCap hα1 hρc0 hρc32).disc.framing)
        (Set.range (D_ext.subCap hα2 hρc0 hρc32).disc.framing))
    (hTe_pw : Pairwise fun k₁ k₂ : Fin m =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope T_ext (hαc k₁) hρc0 hρc32).1)
        (SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope T_ext (hαc k₂) hρc0 hρc32).1))
    (hTe_inter_De : ∀ k,
      let hα16 : |α_c k| ≤ 1 / 16 := ((hαc k).trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)
      SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope T_ext (hαc k) hρc0 hρc32).1 ∩
        Set.range (D_ext.subCap hα16 hρc0 hρc32).disc.framing =
        Set.range (b_ext.subDisc hα16 hρc0 hρc32).map)
    (hTe_disj_otherDe : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ →
      let hα2 : |α_c k₂| ≤ 1 / 16 := ((hαc k₂).trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)
      Disjoint (SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope T_ext (hαc k₁) hρc0 hρc32).1)
        (Set.range (D_ext.subCap hα2 hρc0 hρc32).disc.framing)) :
    Nonempty (FPlusPatchGropeTubeData F_patch T_ext D_ext W_h V_ext_h O_F
      Z_core Z_forb Z_capsA Z_allC Z_other C_fam own x_s r_0) := by
  classical
  have hD_sub_W : Set.range D_ext.disc.framing ⊆ W_h := hD_sub_Vext.trans hVext_sub_W
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace StandardHandle := inferInstance
  let : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  let hα16_c (k : Fin m) : |α_c k| ≤ 1 / 16 := ((hαc k).trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)
  let b_e (k : Fin m) : FramedDiskBoundary M K := b_ext.subDisc (hα16_c k) hρc0 hρc32
  let D_e (k : Fin m) : SmoothCap4D (b_e k) := D_ext.subCap (hα16_c k) hρc0 hρc32
  let T_e_sub (k : Fin m) := SmoothModelGrope4D.subGrope T_ext (hαc k) hρc0 hρc32
  let T_e (k : Fin m) : SmoothModelGrope4D (b_e k) (a + 1) := (T_e_sub k).1
  let A_ext : Set M := Z_forb ∪ Z_capsA ∪ SmoothModelGrope4D.bodyCarrier T_ext
  have hAext_cl : IsClosed A_ext :=
    (hZforb_cl.union hZcapsA_cl).union (SmoothModelGrope4D.isCompact_bodyCarrier T_ext).isClosed
  have hAext_disj : Disjoint A_ext (Set.range F_patch.core) :=
    (hZforb_disj_core.union_left hZcapsA_disj_core).union_left
      (hT_disj_bad.mono_right (hCore_sub_Zcore.trans subset_union_left))
  obtain ⟨b_q, sgnV1, r_k, r_mid_s, r_mid_e, ρ_k, ρ_e_thin, wScale, hρe0, hρe32, U_tube, φ_tube,
      hbds, hUt_open, hUt_sub, hφ_cd, hφ_bij, hφ_inj, hOuter, hInner, hTube_sub, hTube_pw,
      hStart_disj, hEnd_disj_other, -, hEnd_disj, hStart_near, hEnd_near, hEnd_far⟩ :=
    p1bStep3_uniDrv_patch_build_matched_necks F_patch hF_inj hF_bij
      hOF_open hCore_sub_OF (hWh_K.mono_left hOF_sub_W) hAext_cl hAext_disj
      C_fam own x_s u_s r_0 hr0_pos hx_in hx_disj hus_open hus_inj hHit_s hTr_s
      Set.finite_empty (empty_subset _) (fun _ h => h)
      (fun i x hx => Or.inl (hC_core_hits i x hx)) hC_far_disj
      D_e hDe_inj hDe_pw u_e hue_open hue_inj (fun _ h => h) hue_notUs
      hDe_hit hDe_uniq hDe_tr
  let K_ann : Set Euc4 := {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  let tubeImg (k : Fin m) : Set M := φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' K_ann)
  have h0_le : |(0 : ℝ)| ≤ gropeShiftBound (a + 1) := by
    rw [abs_zero]; unfold gropeShiftBound; positivity
  let b_e_th (k : Fin m) : FramedDiskBoundary M K :=
    (b_e k).subDisc ((h0_le.trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)) (hρe0 k) (hρe32 k)
  let D_e_th (k : Fin m) : SmoothCap4D (b_e_th k) :=
    (D_e k).subCap ((h0_le.trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)) (hρe0 k) (hρe32 k)
  let T_e_th_sub (k : Fin m) := SmoothModelGrope4D.subGrope (T_e k) h0_le (hρe0 k) (hρe32 k)
  let T_e_th (k : Fin m) : SmoothModelGrope4D (b_e_th k) (a + 1) := (T_e_th_sub k).1
  have hDeth_ext (k : Fin m) (w : Euc4) : (D_e_th k).disc.extMap w =
      (D_e k).disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, ρ_e_thin k • (euc4ToEuc2Prod w).2)) := by
    change (D_e k).disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1,
      WithLp.toLp 2 ![ρ_e_thin k * (euc4ToEuc2Prod w).2 0, Real.sin 0 + ρ_e_thin k * (euc4ToEuc2Prod w).2 1])) = _
    congr 1; rw [Real.sin_zero, zero_add]
    apply congrArg euc2ProdToEuc4; refine Prod.ext rfl ?_
    ext i; fin_cases i <;> simp
  have hDeth_sub_De (k : Fin m) : Set.range (D_e_th k).disc.framing ⊆ Set.range (D_e k).disc.framing :=
    (D_e k).subCap_range_subset _ _ _
  have hDeth_sub (k : Fin m) : Set.range (D_e_th k).disc.framing ⊆ Set.range D_ext.disc.framing :=
    (hDeth_sub_De k).trans (D_ext.subCap_range_subset _ _ _)
  have hTeth_sub_Te (k : Fin m) :
      SmoothModelGrope4D.bodyCarrier (T_e_th k) ⊆ SmoothModelGrope4D.bodyCarrier (T_e k) :=
    (T_e_th_sub k).2.1
  have hTeth_sub (k : Fin m) :
      SmoothModelGrope4D.bodyCarrier (T_e_th k) ⊆ SmoothModelGrope4D.bodyCarrier T_ext :=
    (hTeth_sub_Te k).trans (T_e_sub k).2.1
  have hTeth_caps (k : Fin m) :
      SmoothModelGrope4D.capsCarrier (T_e_th k) ⊆ SmoothModelGrope4D.capsCarrier T_ext :=
    (T_e_th_sub k).2.2.1.trans (T_e_sub k).2.2.1
  have hTeth_open (k : Fin m) :
      SmoothModelGrope4D.openCapsCarrier (T_e_th k) ⊆ SmoothModelGrope4D.openCapsCarrier T_ext :=
    (T_e_th_sub k).2.2.2.1.trans (T_e_sub k).2.2.2.1
  have hDeth_inj (k : Fin m) : Set.InjOn (D_e_th k).disc.framing Set.univ := fun p₁ _ p₂ _ hEq => by
    rw [← (D_e_th k).disc.extMap_eq p₁, ← (D_e_th k).disc.extMap_eq p₂, hDeth_ext k, hDeth_ext k] at hEq
    let mkQ : StandardHandle → StandardHandle := fun s =>
      (s.1, ⟨ρ_e_thin k • s.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρe0 k)]
        nlinarith only [hρe0 k, hρe32 k, norm_nonneg s.2.1, mem_closedBall_zero_iff.mp s.2.2])⟩)
    have hm (s : StandardHandle) :
        euc2ProdToEuc4 ((euc4ToEuc2Prod (handleToEuc4 s)).1, ρ_e_thin k • (euc4ToEuc2Prod (handleToEuc4 s)).2) =
        handleToEuc4 (mkQ s) := by rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
    rw [hm p₁, hm p₂, (D_e k).disc.extMap_eq, (D_e k).disc.extMap_eq] at hEq
    have hqEq := hDe_inj k (mem_univ _) (mem_univ _) hEq
    have h1 : p₁.1 = p₂.1 := by simpa [mkQ] using congrArg Prod.fst hqEq
    have h2 : ρ_e_thin k • p₁.2.1 = ρ_e_thin k • p₂.2.1 :=
      congrArg (fun x : StandardHandle => (x.2 : Euc2)) hqEq
    exact Prod.ext h1 (Subtype.ext (smul_right_injective Euc2 (hρe0 k).ne' h2))
  have htube_cl (k : Fin m) : IsClosed (tubeImg k) := by
    have hTneck_cpt : IsCompact (tubeNeck4D 1 1 (wScale k) '' K_ann) :=
      step1_isCompact_K_ann.image_of_continuousOn
        ((tubeNeck4D_contDiffOn 1 1 (wScale k)).continuousOn.mono fun z hz => by
          change (euc4ToEuc2Prod z).1 ≠ 0; intro h0
          have := hz.1; rw [h0, norm_zero] at this; norm_num at this)
    exact (hTneck_cpt.image_of_continuousOn ((hφ_cd k).continuousOn.mono (hUt_sub k))).isClosed
  let Seam (k : Fin m) : Set M := Set.range (b_e_th k).map
  have hSeam_sub_De (k : Fin m) : Seam k ⊆ Set.range (D_e k).disc.framing :=
    Subset.trans (fun _ ⟨pa, hpa⟩ => hpa ▸ ⟨pa.1, (D_e_th k).disc.agrees_boundary pa⟩) (hDeth_sub_De k)
  let Z_allTubes : Set M := ⋃ k' : Fin m, tubeImg k'
  have hZallTubes_cl : IsClosed Z_allTubes := isClosed_iUnion_of_finite htube_cl
  let Z_othCopy (k : Fin m) : Set M :=
    ⋃ k' : Fin m, if k' = k then ∅ else Set.range (D_e k').disc.framing ∪ SmoothModelGrope4D.bodyCarrier (T_e k')
  have hZothCopy_cl (k : Fin m) : IsClosed (Z_othCopy k) := by
    refine isClosed_iUnion_of_finite fun k' => ?_
    split_ifs
    · exact isClosed_empty
    · exact (isCompact_range (D_e k').disc.framing.continuous).isClosed.union
        (SmoothModelGrope4D.isCompact_bodyCarrier (T_e k')).isClosed
  let Z_glob : Set M := Z_core ∪ Z_forb ∪ Z_capsA ∪ Z_allC ∪ Z_other ∪ Z_allTubes
  have hZglob_cl : IsClosed Z_glob :=
    ((((hZcore_cl.union hZforb_cl).union hZcapsA_cl).union hZallC_cl).union hZother_cl).union hZallTubes_cl
  let U_merid (k : Fin m) : Set M := V_ext_h \ (Z_glob ∪ Z_othCopy k)
  have hSeam_sub_U (k : Fin m) : Seam k ⊆ U_merid k := by
    rintro _ ⟨pa, rfl⟩
    have hp_eq : (b_e_th k).map pa = (D_e_th k).disc.framing pa.1 := ((D_e_th k).disc.agrees_boundary pa).symm
    have hInDe : (D_e_th k).disc.framing pa.1 ∈ Set.range (D_e k).disc.framing := hDeth_sub_De k ⟨pa.1, rfl⟩
    have hInD : (D_e_th k).disc.framing pa.1 ∈ Set.range D_ext.disc.framing := hDeth_sub k ⟨pa.1, rfl⟩
    have h1 : ‖(pa.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp pa.2
    rw [hp_eq]; refine ⟨hD_sub_Vext hInD, ?_⟩
    rintro ((((((hC | hZ) | hCA) | hAllC) | hOthS) | hTb) | hOth)
    · exact hEnd_far k pa.1 (by linarith only [h1, (hbds k).2.2.2.2.1]) (hD_inter_Zcore ⟨hInD, hC⟩)
    · exact Set.disjoint_left.mp hD_disj_bad hInD (Or.inl hZ)
    · exact Set.disjoint_left.mp hD_disj_bad hInD (Or.inr hCA)
    · exact Set.disjoint_left.mp hD_disj_allC hInD hAllC
    · exact Set.disjoint_left.mp hD_disj_other hInD hOthS
    · rcases mem_iUnion.mp hTb with ⟨k', hk'⟩
      by_cases hkk : k' = k
      · subst hkk
        exact Set.disjoint_left.mp (hEnd_disj k') hk' ⟨pa.1, Or.inr (by linarith only [h1, (hbds k').2.2.2.2.1]), rfl⟩
      · exact Set.disjoint_left.mp (hEnd_disj_other k' k hkk) hk' ⟨pa.1, rfl⟩
    · rcases mem_iUnion.mp hOth with ⟨k', hk'⟩
      split_ifs at hk' with hkk
      · exact hk'
      · rcases hk' with hDk' | hTk'
        · exact Set.disjoint_left.mp (hDe_pw (Ne.symm hkk)) hInDe hDk'
        · exact Set.disjoint_left.mp (hTe_disj_otherDe k' k hkk) hTk' hInDe
  obtain ⟨V_merid, hVm_open, hVm_seam, hVm_sub, hVm_pw⟩ :=
    step1_locallyFinite_disjoint_open_nbhds Seam U_merid
      (fun k => isCompact_range (b_e_th k).isEmbedding.continuous)
      (fun k => hVext_open.sdiff (hZglob_cl.union (hZothCopy_cl k)))
      hSeam_sub_U
      (fun k₁ k₂ hne => (hDe_pw hne).mono (hSeam_sub_De k₁) (hSeam_sub_De k₂))
      (locallyFinite_of_finite _)
  have hTgt_ex : ∀ k : Fin m, Nonempty (Step1TgtGropeData (D_e_th k) (T_e_th k)
      (b_q k) (sgnV1 k) (r_k k) (ρ_k k) W_h (V_merid k)
      (Z_core ∪ Z_forb) Z_capsA Z_allC Z_other ∅ (tubeImg k)) := fun k => by
    have hUniq_th (u : ClosedD2) (hu : (D_e_th k).disc.core u ∈ Set.range F_patch.core) :
        u = ⟨0, mem_closedBall_self zero_le_one⟩ := by
      have hEq : (D_e_th k).disc.core u = (D_e k).disc.core u := by
        change (D_e_th k).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) =
          (D_e k).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [← (D_e_th k).disc.extMap_eq, hDeth_ext k, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
        exact (D_e k).disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [hEq] at hu; exact hDe_uniq k u hu
    obtain ⟨D_cl, hDcl_sub, hDcl_inj, hDcl_near, hDcl_pt, hDcl_clear⟩ :=
      step1_thin_meridAnnulus_clear_core (D_e_th k) (hbds k).1 (hbds k).2.2.2.1 (hbds k).2.2.2.2.1
        (hbds k).2.2.2.2.2.1 (hbds k).2.2.2.2.2.2.1 (Set.range F_patch.core)
        (isCompact_range F_patch.core.continuous).isClosed hUniq_th
        (fun u v hlo hhi hv hC => (hEnd_near k u v hlo hhi hv).2 (Or.inl hC)) (hEnd_far k)
    have hDcl_sub_Dext : Set.range D_cl.disc.framing ⊆ Set.range D_ext.disc.framing :=
      hDcl_sub.trans (hDeth_sub k)
    have hTeth_inter_Dcl : SmoothModelGrope4D.bodyCarrier (T_e_th k) ∩ Set.range D_cl.disc.framing =
        Set.range (b_e_th k).map := by
      apply Subset.antisymm
      · intro y ⟨hyT, hyD⟩
        have hy0 : y ∈ SmoothModelGrope4D.bodyCarrier (T_e k) ∩ Set.range (D_e k).disc.framing :=
          ⟨hTeth_sub_Te k hyT, hDeth_sub_De k (hDcl_sub hyD)⟩
        rw [hTe_inter_De k] at hy0
        have hy1 : y ∈ SmoothModelGrope4D.bodyCarrier (T_e_th k) ∩ Set.range (b_e k).map := ⟨hyT, hy0⟩
        rwa [(T_e_th_sub k).2.2.2.2] at hy1
      · rintro _ ⟨pa, rfl⟩
        exact ⟨SmoothModelGrope4D.bdry_subset_bodyCarrier (T_e_th k) ⟨pa, rfl⟩,
          ⟨pa.1, D_cl.disc.agrees_boundary pa⟩⟩
    have hTeth_open_disj_Dcl : Disjoint (SmoothModelGrope4D.openCapsCarrier (T_e_th k))
        (Set.range D_cl.disc.framing) :=
      (hD_disj_bad.mono_right subset_union_right).symm.mono
        ((hTeth_open k).trans hT_open_sub_capsA) hDcl_sub_Dext
    let V_amb : Set M := V_merid k \ (D_cl.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r_k k})
    have hVamb_open : IsOpen V_amb :=
      (hVm_open k).sdiff ((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).isCompact.image
        D_cl.disc.framing.continuous).isClosed
    have hVamb_seam : Set.range (b_e_th k).map ⊆ V_amb := by
      rintro _ ⟨pa, rfl⟩
      refine ⟨hVm_seam k ⟨pa, rfl⟩, ?_⟩
      rintro ⟨q, hq_le, hqEq⟩
      rw [← D_cl.disc.agrees_boundary pa] at hqEq
      have hpq := hDcl_inj (hDeth_inj k) (mem_univ _) (mem_univ _) hqEq
      have hq_le' : ‖(q.1 : Euc2)‖ ≤ r_k k := hq_le
      rw [hpq] at hq_le'
      have h1 : ‖(pa.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp pa.2
      linarith only [h1, hq_le', (hbds k).2.2.2.1, (hbds k).2.2.2.2.1]
    obtain ⟨b_tgt, G_tgt, hbtgt_eq, hGtgt_body, hGtgt_inter_r, hGtgt_caps, hGtgt_open⟩ :=
      step1_meridAnnulus_glue_grope D_cl (hDcl_inj (hDeth_inj k)) (T_e_th k)
        hTeth_inter_Dcl hTeth_open_disj_Dcl
        (b_q k) (sgnV1 k) (hbds k).1 (by linarith only [(hbds k).2.2.2.1, (hbds k).1])
        (hbds k).2.2.2.2.1 (hbds k).2.2.2.2.2.1 (hbds k).2.2.2.2.2.2.1
        V_amb hVamb_open hVamb_seam
        (hWh_K.mono_left ((sdiff_subset.trans (hVm_sub k)).trans (sdiff_subset.trans hVext_sub_W)))
        (Set.disjoint_left.mpr fun y hyV hyO =>
          (hVm_sub k hyV.1).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            (hT_open_sub_capsA (hTeth_open k hyO))))))))
        disjoint_sdiff_left
    refine ⟨{
      b_tgt := b_tgt, G_tgt := G_tgt
      hbdy := fun p => by
        rw [hbtgt_eq p]; apply hDcl_near
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hbds k).1, tgReflX2D_norm,
          mem_sphere_zero_iff_norm.mp p.2, mul_one]
        linarith only [(hbds k).1]
      hsub_pieces := fun y hy => by
        rcases hGtgt_body hy with (⟨p, -, rfl⟩ | hT) | hV
        · exact Or.inl (Or.inl (hDcl_sub ⟨p, rfl⟩))
        · exact Or.inl (Or.inr hT)
        · exact Or.inr hV.1
      hsub_W := fun y hy => by
        rcases hGtgt_body hy with (⟨p, hp, rfl⟩ | hT) | hV
        · have hInD : D_cl.disc.framing p ∈ Set.range D_ext.disc.framing := hDcl_sub_Dext ⟨p, rfl⟩
          refine ⟨hD_sub_W hInD, ?_⟩
          rintro (hC | hZ)
          · exact Set.disjoint_left.mp hDcl_clear ⟨p, hp, rfl⟩ (hD_inter_Zcore ⟨hInD, hC⟩)
          · exact Set.disjoint_left.mp hD_disj_bad hInD (Or.inl hZ)
        · exact ⟨hT_sub_W (hTeth_sub k hT), Set.disjoint_left.mp hT_disj_bad (hTeth_sub k hT)⟩
        · have hVm := hVm_sub k hV.1
          exact ⟨hVext_sub_W hVm.1, fun hbad => hVm.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hbad)))))⟩
      hcapsA_out := fun y hy => by
        rcases hGtgt_body hy with (⟨p, -, rfl⟩ | hT) | hV
        · exact Or.inr fun hCA => Set.disjoint_left.mp hD_disj_bad (hDcl_sub_Dext ⟨p, rfl⟩) (Or.inr hCA)
        · exact Or.inl hT
        · exact Or.inr fun hCA => (hVm_sub k hV.1).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hCA)))))
      hcaps := hGtgt_caps
      hopenCaps := hGtgt_open
      hinter_tube := by
        apply Subset.antisymm
        · intro y ⟨hyG, hyT⟩
          rcases hGtgt_body hyG with (⟨p, hp, rfl⟩ | hT) | hV
          · obtain ⟨w, hw_le, hwEq⟩ := hDcl_pt p
            by_cases hgt : r_k k < ‖(p.1 : Euc2)‖
            · rw [hwEq] at hyT
              refine False.elim (Set.disjoint_left.mp (hEnd_disj k) hyT ⟨(p.1, w), ?_, rfl⟩)
              rcases hp with ⟨_, hhi, hv⟩ | hfar
              · exact Or.inl ⟨hgt, hhi, hw_le.trans hv⟩
              · exact Or.inr hfar
            · have hle : ‖(p.1 : Euc2)‖ ≤ r_k k := not_lt.mp hgt
              rw [← hGtgt_inter_r]; exact ⟨hyG, p, hle, rfl⟩
          · exact False.elim ((hTube_sub k hyT).2 (Or.inl (Or.inr (Or.inr (hTeth_sub k hT)))))
          · exact False.elim ((hVm_sub k hV.1).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨k, hyT⟩))))
        · rintro _ ⟨pa, rfl⟩
          refine ⟨SmoothModelGrope4D.bdry_subset_bodyCarrier G_tgt ⟨pa, rfl⟩, ?_⟩
          let pa_fl : attachingRegion := flipVAttachingCoord pa
          have hflip : b_tgt.map pa = b_tgt.flipV.map pa_fl := by
            change b_tgt.map pa = b_tgt.map (flipVAttachingCoord (flipVAttachingCoord pa))
            rw [flipVAttachingCoord_invol]
          let z_in : Euc4 := euc2ProdToEuc4 ((1 / 2 : ℝ) • pa_fl.1.1.1, pa_fl.1.2.1)
          have hz1 : ‖(euc4ToEuc2Prod z_in).1‖ = 1 / 2 := by
            rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mem_sphere_zero_iff_norm.mp pa_fl.2, mul_one]
          have hz2 : ‖(euc4ToEuc2Prod z_in).2‖ ≤ 1 := by
            rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp pa_fl.1.2.2
          refine ⟨tubeNeck4D 1 1 (wScale k) z_in, ⟨z_in, ⟨by linarith, by linarith, hz2⟩, rfl⟩, ?_⟩
          rw [hInner k z_in hz1 hz2, hflip, hbtgt_eq pa_fl]
          have h2eq : (2 : ℝ) • (euc4ToEuc2Prod z_in).1 = pa_fl.1.1.1 := by
            rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]; norm_num
          rw [h2eq, show (euc4ToEuc2Prod z_in).2 = pa_fl.1.2.1 by rw [euc4ToEuc2Prod_euc2ProdToEuc4]]
          exact (hDcl_near _ _ (by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hbds k).1, tgReflX2D_norm,
              mem_sphere_zero_iff_norm.mp pa_fl.2, mul_one]
            linarith only [(hbds k).1])).symm
      hdisj_allC := Set.disjoint_left.mpr fun y hyG hyC => by
        rcases hGtgt_body hyG with (⟨p, -, rfl⟩ | hT) | hV
        · exact Set.disjoint_left.mp hD_disj_allC (hDcl_sub_Dext ⟨p, rfl⟩) hyC
        · exact Set.disjoint_left.mp hT_disj_allC (hTeth_sub k hT) hyC
        · exact (hVm_sub k hV.1).2 (Or.inl (Or.inl (Or.inl (Or.inr hyC))))
      hdisj_otherSB := Set.disjoint_left.mpr fun y hyG hyS => by
        rcases hGtgt_body hyG with (⟨p, -, rfl⟩ | hT) | hV
        · exact Set.disjoint_left.mp hD_disj_other (hDcl_sub_Dext ⟨p, rfl⟩) hyS
        · exact Set.disjoint_left.mp hT_disj_other (hTeth_sub k hT) hyS
        · exact (hVm_sub k hV.1).2 (Or.inl (Or.inl (Or.inr hyS)))
      hdisj_otherExt := disjoint_empty _ }⟩
  obtain ⟨TgtData⟩ : Nonempty (∀ k : Fin m, Step1TgtGropeData (D_e_th k) (T_e_th k)
      (b_q k) (sgnV1 k) (r_k k) (ρ_k k) W_h (V_merid k)
      (Z_core ∪ Z_forb) Z_capsA Z_allC Z_other ∅ (tubeImg k)) :=
    ⟨fun k => Classical.choice (hTgt_ex k)⟩
  refine ⟨{
    r_k := r_k, ρ_k := ρ_k, wScale := wScale, U_tube := U_tube, φ_tube := φ_tube
    b_tgt := fun k => (TgtData k).b_tgt, G_tgt := fun k => (TgtData k).G_tgt
    hrk0 := fun k => (hbds k).1
    hrk_lt := fun k => by linarith only [(hbds k).2.1, (hbds k).2.2.1]
    hρk0 := fun k => (hbds k).2.2.2.2.2.1
    hρk1 := fun k => (hbds k).2.2.2.2.2.2.1
    hw0 := fun k => (hbds k).2.2.2.2.2.2.2.1
    hwMax := fun k => (hbds k).2.2.2.2.2.2.2.2
    hUt_open := hUt_open, hUt_sub := hUt_sub, hφ_cd := hφ_cd, hφ_bij := hφ_bij, hφ_inj := hφ_inj
    hOuter := hOuter
    hInner := fun k p => by
      let z_in : Euc4 := euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1.1, p.1.2.1)
      have hz1 : ‖(euc4ToEuc2Prod z_in).1‖ = 1 / 2 := by
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mem_sphere_zero_iff_norm.mp p.2, mul_one]
      have hz2 : ‖(euc4ToEuc2Prod z_in).2‖ ≤ 1 := by
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2.2
      rw [hInner k z_in hz1 hz2, (TgtData k).hbdy p]
      have h2eq : (2 : ℝ) • (euc4ToEuc2Prod z_in).1 = p.1.1.1 := by
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]; norm_num
      rw [h2eq, show (euc4ToEuc2Prod z_in).2 = p.1.2.1 by rw [euc4ToEuc2Prod_euc2ProdToEuc4]]
    hTube_sub := fun k y hy => by
      obtain ⟨⟨hyO, hyF⟩, hyNot⟩ := hTube_sub k hy
      refine ⟨⟨hyO, hyF⟩, ?_⟩
      rintro (((hC | hZ) | hCA) | hB)
      · exact hyNot (Or.inl (Or.inl (hOF_inter_Zcore ⟨hyO, hC⟩)))
      · exact hyNot (Or.inl (Or.inr (Or.inl (Or.inl hZ))))
      · exact hyNot (Or.inl (Or.inr (Or.inl (Or.inr hCA))))
      · exact hyNot (Or.inr hB)
    hTube_pw := hTube_pw
    hStart_disj := hStart_disj
    hStart_near := fun k u v hlo hhi hv hC => (hStart_near k u v hlo hhi hv).2 (Or.inl hC)
    hGtgt_sub_W := fun k => (TgtData k).hsub_W
    hGtgt_pieces := fun k y hy => by
      rcases (TgtData k).hsub_pieces hy with (hD | hT) | hV
      · exact Or.inl (Or.inl (hDeth_sub k hD))
      · exact Or.inl (Or.inr (hTeth_sub k hT))
      · exact Or.inr (hVm_sub k hV).1
    hGtgt_capsA_out := fun k y hy => by
      rcases (TgtData k).hcapsA_out hy with hT | hCA
      · exact Or.inl (hTeth_sub k hT)
      · exact Or.inr hCA
    hGtgt_caps := fun k => by rw [(TgtData k).hcaps]; exact hTeth_caps k
    hGtgt_openCaps := fun k => by rw [(TgtData k).hopenCaps]; exact hTeth_open k
    hGtgt_pw := fun k₁ k₂ hne => Set.disjoint_left.mpr fun y hy1 hy2 => by
      rcases (TgtData k₁).hsub_pieces hy1 with (hD1 | hT1) | hV1 <;>
      rcases (TgtData k₂).hsub_pieces hy2 with (hD2 | hT2) | hV2
      · exact Set.disjoint_left.mp (hDe_pw hne) (hDeth_sub_De k₁ hD1) (hDeth_sub_De k₂ hD2)
      · exact Set.disjoint_left.mp (hTe_disj_otherDe k₂ k₁ hne.symm) (hTeth_sub_Te k₂ hT2) (hDeth_sub_De k₁ hD1)
      · exact (hVm_sub k₂ hV2).2 (Or.inr (mem_iUnion.mpr ⟨k₁, by simp [hne, hDeth_sub_De k₁ hD1]⟩))
      · exact Set.disjoint_left.mp (hTe_disj_otherDe k₁ k₂ hne) (hTeth_sub_Te k₁ hT1) (hDeth_sub_De k₂ hD2)
      · exact Set.disjoint_left.mp (hTe_pw hne) (hTeth_sub_Te k₁ hT1) (hTeth_sub_Te k₂ hT2)
      · exact (hVm_sub k₂ hV2).2 (Or.inr (mem_iUnion.mpr ⟨k₁, by simp [hne, hTeth_sub_Te k₁ hT1]⟩))
      · exact (hVm_sub k₁ hV1).2 (Or.inr (mem_iUnion.mpr ⟨k₂, by simp [hne.symm, hDeth_sub_De k₂ hD2]⟩))
      · exact (hVm_sub k₁ hV1).2 (Or.inr (mem_iUnion.mpr ⟨k₂, by simp [hne.symm, hTeth_sub_Te k₂ hT2]⟩))
      · exact Set.disjoint_left.mp (hVm_pw hne) hV1 hV2
    hGtgt_inter_tube := fun k => (TgtData k).hinter_tube
    hGtgt_disj_other_tube := fun k₁ k₂ hne => Set.disjoint_left.mpr fun y hy1 hyT2 => by
      rcases (TgtData k₁).hsub_pieces hy1 with (hD1 | hT1) | hV1
      · exact Set.disjoint_left.mp (hEnd_disj_other k₂ k₁ hne.symm) hyT2 hD1
      · exact (hTube_sub k₂ hyT2).2 (Or.inl (Or.inr (Or.inr (hTeth_sub k₁ hT1))))
      · exact (hVm_sub k₁ hV1).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨k₂, hyT2⟩)))
    hGtgt_disj_allC := fun k => (TgtData k).hdisj_allC
    hGtgt_disj_other := fun k => (TgtData k).hdisj_otherSB }⟩

end PlanarPatchTargetGropes

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.fplus_countable_unembed_caps_with_outerAnnulus
#print axioms Poincare4DModern.Core.fplus_smoothCap_restrict_inner_disc
#print axioms Poincare4DModern.Core.fplus_singlePatch_build_necks_and_target_gropes
