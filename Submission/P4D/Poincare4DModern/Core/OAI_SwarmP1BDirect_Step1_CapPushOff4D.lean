import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_CapPushTubes4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18WholeCapThinning4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 — Countable Cap Push-Offs (Lemmas 17.4 & 17.5 Core)

Builds on `OAI_SwarmP1BDirect_Step1_CapPushTubes4D` (`step1_countable_pushOff_tubes`) and
`OAI_SwarmP1BDirect_Step1_CapPushPrep4D` (`step1_cap_localNormalSquash`,
`step1_cap_localDiffeoReplace`) to export the two clean 1-hop countable cap push-off engines:

1. **`step1_countable_push_A_off_B`** (for BKKPR Lemma 17.4):
   Pushes countable A-caps off countable B-caps along the B-caps themselves, keeping full-width
   `b_A α`, keeping `C_B β` completely untouched, making every `range (C_A' α).disc.framing`
   disjoint from every `range (C_B β).disc.core`, preserving foreign `b_A` disjointness,
   `Z_avoid` clearance, local finiteness, and exact 1-hop rooms!
2. **`step1_countable_unembed_caps_to_embedded_disjoint`** (for BKKPR Lemma 17.5):
   Pushes ALL crossings (both cross-cap and self-crossings) of a countable triple-free cap family
   `C : ∀ β, SmoothCap4D (b β)` simultaneously in 1 hop, shrinks each boundary to
   `(b β).subDisc 0 (η β)` (`η β ∈ (0, 1/32]`), and returns **globally embedded**
   (`Function.Injective (C' β).disc.framing`), **pairwise framing-disjoint** caps strictly inside
   exact 1-hop rooms avoiding `Z_avoid`!
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Function Metric Topology
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section CapPushOffCore

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Helper: `(C.subCap (α := 0) ...).disc.core u = C.disc.core u`. -/
lemma step1_subCap_zero_core
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32) (u : ClosedD2) :
    (C.subCap (α := 0) (by norm_num) hρ0 hρ32).disc.core u = C.disc.core u := by
  unfold SmoothCap4D.subCap
  change C.disc.framing (u, _) = C.disc.framing (u, _)
  congr 1; refine Prod.ext rfl (Subtype.ext ?_); ext i; fin_cases i <;> simp

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Helper: composing two zero-shift `subDisc` boundaries yields `subDisc 0 (η * ρ)`. -/
lemma step1_subDisc_zero_comp
    {K : Set M} (b : FramedDiskBoundary M K)
    {η ρ : ℝ} (hη0 : 0 < η) (hη32 : η ≤ 1 / 32) (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32) :
    (b.subDisc (α := 0) (by norm_num) hη0 hη32).subDisc (α := 0) (by norm_num) hρ0 hρ32 =
      b.subDisc (α := 0) (by norm_num) (mul_pos hη0 hρ0)
        (by nlinarith : η * ρ ≤ 1 / 32) := by
  have hmap : ((b.subDisc (α := 0) (by norm_num) hη0 hη32).subDisc (α := 0) (by norm_num) hρ0 hρ32).map =
      (b.subDisc (α := 0) (by norm_num) (mul_pos hη0 hρ0) (by nlinarith : η * ρ ≤ 1 / 32)).map := by
    funext p; dsimp only [FramedDiskBoundary.subDisc, Function.comp_apply]
    congr 1; apply Subtype.ext; dsimp only [subDiscAttachingCoord]
    refine Prod.ext rfl (Subtype.ext ?_); ext i; fin_cases i <;> simp [mul_assoc]
  cases b; dsimp only [FramedDiskBoundary.subDisc] at hmap ⊢; congr

/-- Helper: a `SmoothCap4D (b.subDisc 0 η)` with injective core restricts via `subCap 0 ρ` to a
**globally embedded** `SmoothCap4D (b.subDisc 0 η')` (`η' ∈ (0, η]`) with unchanged core and smaller
framing image! -/
lemma step1_smoothCap_embedded_subDisc_of_core_inj
    {K : Set M} {b : FramedDiskBoundary M K}
    {η : ℝ} (hη0 : 0 < η) (hη32 : η ≤ 1 / 32)
    (C : SmoothCap4D (b.subDisc (α := 0) (by norm_num) hη0 hη32))
    (hCoreInj : Function.Injective C.disc.core) :
    ∃ (η' : ℝ) (hη'0 : 0 < η') (hη'32 : η' ≤ 1 / 32)
      (C' : SmoothCap4D (b.subDisc (α := 0) (by norm_num) hη'0 hη'32)),
      Function.Injective C'.disc.framing ∧
      Set.range C'.disc.framing ⊆ Set.range C.disc.framing ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      (∀ p : StandardHandle, ∃ w : ClosedD2, C'.disc.framing p = C.disc.framing (p.1, w)) := by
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
  let C_sub := C.subCap (α := 0) (by norm_num) hρ0 hρ32
  have hCsub_inj : Function.Injective C_sub.disc.framing := by
    intro p₁ p₂ hEq
    have hmap : ∀ p : StandardHandle, ∃ w' : Euc2, ‖w'‖ ≤ ρ ∧
        euc2ProdToEuc4 (p.1.1, w') ∈ W₀ ∧
        C_sub.disc.framing p = C.disc.extMap (euc2ProdToEuc4 (p.1.1, w')) ∧
        w' = ρ • p.2.1 := fun p => by
      let w' : Euc2 := WithLp.toLp 2 ![ρ * (p.2 : Euc2) 0, Real.sin 0 + ρ * (p.2 : Euc2) 1]
      have hw'_eq : w' = ρ • p.2.1 := by ext i; fin_cases i <;> simp [w']
      have hw'_norm : ‖w'‖ ≤ ρ := by
        rw [hw'_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]
      have hmem : euc2ProdToEuc4 (p.1.1, w') ∈ W₀ := by
        refine hδ_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0), ⟨(p.1.1, 0), ⟨p.1.2, rfl⟩, rfl⟩, ?_⟩)
        rw [dist_eq_norm]
        have h := norm_euc2ProdToEuc4_sub_le p.1.1 w' p.1.1 0
        rw [sub_self, norm_zero, zero_add, sub_zero] at h
        linarith
      refine ⟨w', hw'_norm, hmem, ?_, hw'_eq⟩
      unfold C_sub SmoothCap4D.subCap
      change C.disc.framing (p.1, ⟨w', _⟩) = C.disc.extMap (euc2ProdToEuc4 (p.1.1, w'))
      rw [← C.disc.extMap_eq]; rfl
    obtain ⟨w₁, _, hw₁W, hEq₁, hw₁s⟩ := hmap p₁
    obtain ⟨w₂, _, hw₂W, hEq₂, hw₂s⟩ := hmap p₂
    rw [hEq₁, hEq₂] at hEq
    have hzEq := hW₀inj hw₁W hw₂W hEq
    have hp1 : p₁.1.1 = p₂.1.1 := by
      have := congrArg (fun z => (euc4ToEuc2Prod z).1) hzEq
      simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
    have hp2 : w₁ = w₂ := by
      have := congrArg (fun z => (euc4ToEuc2Prod z).2) hzEq
      simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
    rw [hw₁s, hw₂s] at hp2
    exact Prod.ext (Subtype.ext hp1) (Subtype.ext (smul_right_injective Euc2 hρ0.ne' hp2))
  have hBdyEq := step1_subDisc_zero_comp b hη0 hη32 hρ0 hρ32
  let η' : ℝ := η * ρ
  have hη'0 : 0 < η' := mul_pos hη0 hρ0
  have hη'32 : η' ≤ 1 / 32 := by dsimp [η']; nlinarith
  let C' : SmoothCap4D (b.subDisc (α := 0) (by norm_num) hη'0 hη'32) := hBdyEq ▸ C_sub
  have hC'_cast : ∀ (b₁ b₂ : FramedDiskBoundary M K) (h : b₁ = b₂) (D : SmoothCap4D b₁),
      (Function.Injective D.disc.framing → Function.Injective (h ▸ D : SmoothCap4D b₂).disc.framing) ∧
      Set.range (h ▸ D : SmoothCap4D b₂).disc.framing = Set.range D.disc.framing ∧
      (∀ u, (h ▸ D : SmoothCap4D b₂).disc.core u = D.disc.core u) ∧
      (∀ p, (h ▸ D : SmoothCap4D b₂).disc.framing p = D.disc.framing p) := by
    intro b₁ b₂ h D; subst h; exact ⟨id, rfl, fun _ => rfl, fun _ => rfl⟩
  have hCast := hC'_cast _ _ hBdyEq C_sub
  refine ⟨η', hη'0, hη'32, C', hCast.1 hCsub_inj,
    hCast.2.1.symm ▸ C.subCap_range_subset (α := 0) (by norm_num) hρ0 hρ32,
    fun u => (hCast.2.2.1 u).trans (step1_subCap_zero_core C hρ0 hρ32 u), fun p => ?_⟩
  rw [hCast.2.2.2 p]
  refine ⟨⟨WithLp.toLp 2 ![ρ * (p.2 : Euc2) 0, Real.sin 0 + ρ * (p.2 : Euc2) 1], mem_closedBall_zero_iff.mpr (by
    have h1 := normalStripBlendMap_maps_closedD2 (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hρ0 hρ32 (u := torusBaseE0)
      (mem_closedBall_zero_iff.mp p.2.2)
    rwa [normalStripBlendMap_eq_affine (by rw [norm_torusBaseE0]; norm_num)] at h1)⟩, rfl⟩

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Helper: given a compact set `Bad` disjoint from the attaching circle `b.map '' {w = 0}`,
there exists `η ∈ (0, 1/32]` such that `Set.range (b.subDisc 0 η).map` is disjoint from `Bad`! -/
lemma step1_exists_subDisc_zero_disjoint_compact
    {K : Set M} (b : FramedDiskBoundary M K) {Bad : Set M} (hBad_cl : IsClosed Bad)
    (hBad_circ : Disjoint Bad (b.map '' {p : attachingRegion | (p.1.2 : Euc2) = 0})) :
    ∃ (η : ℝ) (hη0 : 0 < η) (hη32 : η ≤ 1 / 32),
      Disjoint (Set.range (b.subDisc (α := 0) (by norm_num) hη0 hη32).map) Bad := by
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  let S0 : Set attachingRegion := {p : attachingRegion | (p.1.2 : Euc2) = 0}
  have hS0_cpt : IsCompact S0 :=
    (isClosed_eq (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)) continuous_const).isCompact
  have hOpen : IsOpen (b.map ⁻¹' Badᶜ) := hBad_cl.isOpen_compl.preimage b.isEmbedding.continuous
  have hS0_sub : S0 ⊆ b.map ⁻¹' Badᶜ := fun p hp hB => Set.disjoint_left.mp hBad_circ hB ⟨p, hp, rfl⟩
  obtain ⟨δ, hδ0, hδ_sub⟩ := hS0_cpt.exists_thickening_subset_open hOpen hS0_sub
  let η : ℝ := min (1 / 32) (δ / 4)
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη32 : η ≤ 1 / 32 := min_le_left _ _
  refine ⟨η, hη0, hη32, ?_⟩
  rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hB
  let p0 : attachingRegion := ⟨(p.1.1, ⟨0, mem_closedBall_self zero_le_one⟩), p.2⟩
  have hdist : dist (subDiscAttachingCoord (α := 0) (by norm_num) hη0 hη32 p) p0 < δ := by
    have h1 : dist (subDiscAttachingCoord (α := 0) (by norm_num) hη0 hη32 p) p0 =
        dist ((subDiscAttachingCoord (α := 0) (by norm_num) hη0 hη32 p).1.2 : Euc2) (0 : Euc2) := by
      change max (dist p.1.1 p.1.1) (dist _ (0 : Euc2)) = _
      rw [dist_self, max_eq_right dist_nonneg]
    rw [h1, dist_zero_right]
    have hv : ((subDiscAttachingCoord (α := 0) (by norm_num) hη0 hη32 p).1.2 : Euc2) = η • (p.1.2 : Euc2) := by
      ext i; fin_cases i <;> simp [subDiscAttachingCoord]
    rw [hv, norm_smul, Real.norm_eq_abs, abs_of_pos hη0]
    have hηδ : η ≤ δ / 4 := min_le_right _ _
    nlinarith [mem_closedBall_zero_iff.mp p.1.2.2]
  exact hδ_sub (Metric.mem_thickening_iff.mpr ⟨p0, rfl, hdist⟩) hB

/-- Helper: apply `m` pairwise-disjoint local push-down diffeos `(c k, r k, Φ k, L k, L_cl k)` to a
single `SmoothCap4D b0` via `step1_cap_localNormalSquash` + `step1_cap_localDiffeoReplace`. -/
lemma step1_cap_apply_finite_tubes
    {K : Set M} {b0 : FramedDiskBoundary M K} (C0 : SmoothCap4D b0) {Z_avoid : Set M}
    {m : ℕ} (c : Fin m → Euc2) (r : Fin m → ℝ)
    (Φ : Fin m → SmoothDiffeo4D M) (L L_cl : Fin m → Set M)
    (hr0 : ∀ k, 0 < r k)
    (hc_in : ∀ k, ‖c k‖ + 6 * r k < 1)
    (hc_disj : Pairwise fun k₁ k₂ => 6 * r k₁ + 6 * r k₂ < ‖c k₁ - c k₂‖)
    (hL_cl_cpt : ∀ k, IsCompact (L_cl k))
    (hL_sub : ∀ k, L k ⊆ L_cl k)
    (hΦ_out : ∀ k, ∀ x ∉ L k, Φ k x = x)
    (hΦ_maps : ∀ k, MapsTo (Φ k) (L k) (L k))
    (hL_KZ : ∀ k, Disjoint (L_cl k) (K ∪ Z_avoid))
    (hL_col : ∀ k, Disjoint (L_cl k)
      (C0.disc.core '' {u : ClosedD2 | r k / 2 ≤ ‖u.1 - c k‖ ∧ ‖u.1 - c k‖ ≤ r k}))
    (hΦ_bdy : ∀ k, Disjoint
      (Φ k '' (C0.disc.core '' {u : ClosedD2 | u.1 ∈ Metric.closedBall (c k) (r k / 2)}))
      (Set.range b0.map)) :
    ∃ C' : SmoothCap4D b0,
      (∀ k (u : ClosedD2), u.1 ∈ Metric.closedBall (c k) (r k / 2) →
        C'.disc.core u = Φ k (C0.disc.core u)) ∧
      (∀ u : ClosedD2, (∀ k, u.1 ∉ Metric.ball (c k) (r k / 2)) →
        C'.disc.core u = C0.disc.core u) ∧
      Set.range C'.disc.framing ⊆ Set.range C0.disc.framing ∪ ⋃ k : Fin m, L_cl k ∧
      C'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        C0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪ ⋃ k : Fin m, L_cl k ∧
      (∃ r_in : ℝ, 0 < r_in ∧ r_in < 1 ∧ ∀ p : StandardHandle, r_in ≤ ‖(p.1 : Euc2)‖ →
        C'.disc.framing p = C0.disc.framing p) := by
  classical
  by_cases hm : m = 0
  · subst hm
    exact ⟨C0, fun k => Fin.elim0 k, fun _ _ => rfl, subset_union_left, subset_union_left,
      ⟨1 / 2, by norm_num, by norm_num, fun _ _ => rfl⟩⟩
  have hNe : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  have hBdy_cl : IsClosed (Set.range b0.map) := (isCompact_range b0.isEmbedding.continuous).isClosed
  have hρ_k_ex : ∀ k : Fin m, ∃ ρ_k > 0,
      (∀ u w' : Euc2, r k / 2 ≤ ‖u - c k‖ → ‖u - c k‖ ≤ r k → ‖w'‖ < ρ_k →
        C0.disc.extMap (euc2ProdToEuc4 (u, w')) ∉ L_cl k) ∧
      (∀ u w' : Euc2, ‖u - c k‖ ≤ r k / 2 → ‖w'‖ < ρ_k →
        Φ k (C0.disc.extMap (euc2ProdToEuc4 (u, w'))) ∉ Set.range b0.map) := fun k => by
    let A_col : Set Euc4 := euc2ProdToEuc4 ''
      ({u : Euc2 | r k / 2 ≤ ‖u - c k‖ ∧ ‖u - c k‖ ≤ r k} ×ˢ {(0 : Euc2)})
    have hAcol_cpt : IsCompact A_col := by
      have hU_cpt : IsCompact {u : Euc2 | r k / 2 ≤ ‖u - c k‖ ∧ ‖u - c k‖ ≤ r k} :=
        (isCompact_closedBall (c k) (r k)).of_isClosed_subset
          ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
            (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
          (fun u hu => Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hu.2))
      exact (hU_cpt.prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
    have hAcol_sub : A_col ⊆ C0.disc.extMap ⁻¹' (L_cl k)ᶜ := by
      rintro _ ⟨⟨u, w⟩, ⟨⟨h1, h2⟩, hw0⟩, rfl⟩ hmem
      have hw : w = 0 := hw0; subst hw
      have huD : u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
        have htri := norm_sub_norm_le u (c k)
        linarith [hc_in k, hr0 k])
      have hcore : C0.disc.extMap (euc2ProdToEuc4 (u, 0)) = C0.disc.core ⟨u, huD⟩ :=
        C0.disc.extMap_eq (⟨u, huD⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [hcore] at hmem
      exact Set.disjoint_left.mp (hL_col k) hmem ⟨⟨u, huD⟩, ⟨h1, h2⟩, rfl⟩
    obtain ⟨δ₁, hδ₁0, hδ₁_sub⟩ := hAcol_cpt.exists_thickening_subset_open
      ((hL_cl_cpt k).isClosed.isOpen_compl.preimage C0.disc.contMDiff_extMap.continuous) hAcol_sub
    let A_in : Set Euc4 := euc2ProdToEuc4 '' (Metric.closedBall (c k) (r k / 2) ×ˢ {(0 : Euc2)})
    have hAin_cpt : IsCompact A_in :=
      ((isCompact_closedBall _ _).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
    have hAin_sub : A_in ⊆ (fun z => Φ k (C0.disc.extMap z)) ⁻¹' (Set.range b0.map)ᶜ := by
      rintro _ ⟨⟨u, w⟩, ⟨hu, hw0⟩, rfl⟩ hmem
      have hw : w = 0 := hw0; subst hw
      have huD : u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
        have htri := norm_sub_norm_le u (c k)
        have h2 : ‖u - c k‖ ≤ r k / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
        linarith [hc_in k, hr0 k])
      have hcore : C0.disc.extMap (euc2ProdToEuc4 (u, 0)) = C0.disc.core ⟨u, huD⟩ :=
        C0.disc.extMap_eq (⟨u, huD⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      change Φ k (C0.disc.extMap (euc2ProdToEuc4 (u, 0))) ∈ Set.range b0.map at hmem
      rw [hcore] at hmem
      exact Set.disjoint_left.mp (hΦ_bdy k) ⟨C0.disc.core ⟨u, huD⟩, ⟨⟨u, huD⟩, hu, rfl⟩, rfl⟩ hmem
    obtain ⟨δ₂, hδ₂0, hδ₂_sub⟩ := hAin_cpt.exists_thickening_subset_open
      (hBdy_cl.isOpen_compl.preimage ((Φ k).toHomeomorph.continuous.comp C0.disc.contMDiff_extMap.continuous)) hAin_sub
    refine ⟨min δ₁ δ₂, lt_min hδ₁0 hδ₂0, fun u w' h1 h2 hw' => ?_, fun u w' h1 hw' => ?_⟩
    · refine hδ₁_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨⟨h1, h2⟩, rfl⟩, rfl⟩, ?_⟩)
      rw [dist_eq_norm]
      have h := norm_euc2ProdToEuc4_sub_le u w' u 0
      rw [sub_self, norm_zero, zero_add, sub_zero] at h
      linarith [min_le_left δ₁ δ₂]
    · refine hδ₂_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, 0),
        ⟨(u, 0), ⟨Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact h1), rfl⟩, rfl⟩, ?_⟩)
      rw [dist_eq_norm]
      have h := norm_euc2ProdToEuc4_sub_le u w' u 0
      rw [sub_self, norm_zero, zero_add, sub_zero] at h
      linarith [min_le_right δ₁ δ₂]
  choose ρ_k hρk0 hρk_col hρk_bdy using hρ_k_ex
  let ρ : ℝ := min 1 ((Finset.univ : Finset (Fin m)).inf' hNe ρ_k)
  have hρ0 : 0 < ρ := lt_min zero_lt_one ((Finset.lt_inf'_iff hNe).mpr fun k _ => hρk0 k)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρ_le : ∀ k : Fin m, ρ ≤ ρ_k k := fun k =>
    (min_le_right _ _).trans (Finset.inf'_le ρ_k (Finset.mem_univ k))
  obtain ⟨C_sq, hCsq_core, hCsq_range, hCsq_open, hCsq_in, hCsq_out⟩ :=
    step1_cap_localNormalSquash C0 c r ρ hr0 hρ0 hρ1 hc_in hc_disj
  have hFixCol : ∀ (k : Fin m) (z : Euc4),
      r k / 2 ≤ ‖(euc4ToEuc2Prod z).1 - c k‖ → ‖(euc4ToEuc2Prod z).1 - c k‖ ≤ r k →
      Φ k (C_sq.disc.extMap z) = C_sq.disc.extMap z := fun k z h1 h2 => by
    obtain ⟨w', hw'_lt, _, hEq⟩ := hCsq_in k (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2 (by linarith [hr0 k])
    have hz : C_sq.disc.extMap z = C0.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, w')) := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z, hEq]; simp
    rw [hz]
    exact hΦ_out k _ fun hL => hρk_col k (euc4ToEuc2Prod z).1 w' h1 h2 (hw'_lt.trans_le (hρ_le k)) (hL_sub k hL)
  have hAvoidK : ∀ (k : Fin m) (p : StandardHandle), ‖(p.1 : Euc2) - c k‖ < r k →
      Φ k (C_sq.disc.framing p) ∉ K := fun k p _ hK => by
    by_cases hL : C_sq.disc.framing p ∈ L k
    · exact Set.disjoint_left.mp (hL_KZ k) (hL_sub k (hΦ_maps k hL)) (Or.inl hK)
    · rw [hΦ_out k _ hL] at hK
      exact Set.disjoint_left.mp C_sq.disc.disjoint_K ⟨p, rfl⟩ hK
  have hAvoidBdy : ∀ (k : Fin m) (p : StandardHandle), ‖(p.1 : Euc2) - c k‖ < r k →
      Φ k (C_sq.disc.framing p) ∉ Set.range b0.map := fun k p hp hB => by
    by_cases hle : ‖(p.1 : Euc2) - c k‖ ≤ r k / 2
    · obtain ⟨w', hw'_lt, _, hEq⟩ := hCsq_in k p.1.1 p.2.1 (by linarith [hr0 k])
      have hpf : C_sq.disc.framing p = C0.disc.extMap (euc2ProdToEuc4 (p.1.1, w')) := by
        rw [← C_sq.disc.extMap_eq]; exact hEq
      rw [hpf] at hB
      exact hρk_bdy k p.1.1 w' hle (hw'_lt.trans_le (hρ_le k)) hB
    · push Not at hle
      have hfix : Φ k (C_sq.disc.framing p) = C_sq.disc.framing p := by
        rw [← C_sq.disc.extMap_eq]
        exact hFixCol k (handleToEuc4 p) (by simpa [handleToEuc4] using hle.le) (by simpa [handleToEuc4] using hp.le)
      rw [hfix] at hB
      have hpOpen : (p.1 : Euc2) ∈ OpenD2 := mem_ball_zero_iff.mpr (by
        have htri := norm_sub_norm_le (p.1 : Euc2) (c k)
        linarith [hc_in k, hr0 k])
      exact Set.disjoint_left.mp C_sq.open_disj_bdy ⟨p, hpOpen, rfl⟩ hB
  have hc_in_open : ∀ k : Fin m, Metric.closedBall (c k) (r k) ⊆ OpenD2 := fun k u hu =>
    mem_ball_zero_iff.mpr (by
      have htri := norm_sub_norm_le u (c k)
      have h2 : ‖u - c k‖ ≤ r k := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
      linarith [hc_in k, hr0 k])
  have hc_pw : Pairwise fun k₁ k₂ => Disjoint (Metric.closedBall (c k₁) (r k₁)) (Metric.closedBall (c k₂) (r k₂)) :=
    fun k₁ k₂ hne => by
      dsimp only; rw [Set.disjoint_left]; intro u h1 h2
      have h1' : ‖u - c k₁‖ ≤ r k₁ := by simpa [Metric.mem_closedBall, dist_eq_norm] using h1
      have h2' : ‖u - c k₂‖ ≤ r k₂ := by simpa [Metric.mem_closedBall, dist_eq_norm] using h2
      have htri := norm_add_le (c k₁ - u) (u - c k₂)
      rw [show c k₁ - u + (u - c k₂) = c k₁ - c k₂ by abel, norm_sub_rev (c k₁) u] at htri
      linarith [hc_disj hne, hr0 k₁, hr0 k₂]
  obtain ⟨C', hC'_in, hC'_out⟩ :=
    step1_cap_localDiffeoReplace C_sq c r Φ hr0 hc_in_open hc_pw hFixCol hAvoidK hAvoidBdy
  refine ⟨C', ?_, ?_, ?_, ?_, ?_⟩
  · intro k u hu
    have hball : (euc4ToEuc2Prod (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩))).1 ∈ Metric.ball (c k) (r k) := by
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact Metric.closedBall_subset_ball (by linarith [hr0 k]) hu
    change C'.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [← C'.disc.extMap_eq, hC'_in k _ hball, C_sq.disc.extMap_eq]
    exact congrArg (Φ k) (hCsq_core u)
  · intro u hu
    by_cases hEx : ∃ k : Fin m, u.1 ∈ Metric.ball (c k) (r k)
    · obtain ⟨k, hk⟩ := hEx
      have hball : (euc4ToEuc2Prod (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩))).1 ∈ Metric.ball (c k) (r k) := by
        simpa only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hk
      have hge : r k / 2 ≤ ‖u.1 - c k‖ := by
        have hnot := hu k; rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot; exact hnot
      have hle : ‖u.1 - c k‖ ≤ r k := by simpa [Metric.mem_ball, dist_eq_norm] using (Metric.mem_ball.mp hk).le
      change C'.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
      rw [← C'.disc.extMap_eq, hC'_in k _ hball,
        hFixCol k _ (by simpa [handleToEuc4] using hge) (by simpa [handleToEuc4] using hle), C_sq.disc.extMap_eq]
      exact hCsq_core u
    · push Not at hEx
      change C'.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
      rw [← C'.disc.extMap_eq, hC'_out _ (by simpa only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hEx),
        C_sq.disc.extMap_eq]
      exact hCsq_core u
  · rintro _ ⟨p, rfl⟩
    by_cases hEx : ∃ k : Fin m, (p.1 : Euc2) ∈ Metric.ball (c k) (r k)
    · obtain ⟨k, hk⟩ := hEx
      have hEq : C'.disc.framing p = Φ k (C_sq.disc.framing p) := by
        rw [← C'.disc.extMap_eq, hC'_in k _ (by simpa [handleToEuc4] using hk), C_sq.disc.extMap_eq]
      rw [hEq]
      by_cases hL : C_sq.disc.framing p ∈ L k
      · exact Or.inr (mem_iUnion.mpr ⟨k, hL_sub k (hΦ_maps k hL)⟩)
      · rw [hΦ_out k _ hL]; exact Or.inl (hCsq_range ⟨p, rfl⟩)
    · push Not at hEx
      have hEq : C'.disc.framing p = C_sq.disc.framing p := by
        rw [← C'.disc.extMap_eq, hC'_out _ (by simpa [handleToEuc4] using hEx), C_sq.disc.extMap_eq]
      rw [hEq]; exact Or.inl (hCsq_range ⟨p, rfl⟩)
  · rintro _ ⟨p, hp, rfl⟩
    by_cases hEx : ∃ k : Fin m, (p.1 : Euc2) ∈ Metric.ball (c k) (r k)
    · obtain ⟨k, hk⟩ := hEx
      have hEq : C'.disc.framing p = Φ k (C_sq.disc.framing p) := by
        rw [← C'.disc.extMap_eq, hC'_in k _ (by simpa [handleToEuc4] using hk), C_sq.disc.extMap_eq]
      rw [hEq]
      by_cases hL : C_sq.disc.framing p ∈ L k
      · exact Or.inr (mem_iUnion.mpr ⟨k, hL_sub k (hΦ_maps k hL)⟩)
      · rw [hΦ_out k _ hL]; exact Or.inl (hCsq_open ⟨p, hp, rfl⟩)
    · push Not at hEx
      have hEq : C'.disc.framing p = C_sq.disc.framing p := by
        rw [← C'.disc.extMap_eq, hC'_out _ (by simpa [handleToEuc4] using hEx), C_sq.disc.extMap_eq]
      rw [hEq]; exact Or.inl (hCsq_open ⟨p, hp, rfl⟩)
  · let r_in : ℝ := max (1 / 2) ((Finset.univ : Finset (Fin m)).sup' hNe fun k => ‖c k‖ + 6 * r k)
    refine ⟨r_in, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
      max_lt (by norm_num) ((Finset.sup'_lt_iff hNe).mpr fun k _ => hc_in k), fun p hp => ?_⟩
    have hge6 : ∀ k : Fin m, 6 * r k ≤ ‖(p.1 : Euc2) - c k‖ := fun k => by
      have hle : ‖c k‖ + 6 * r k ≤ r_in := (Finset.le_sup' (f := fun k => ‖c k‖ + 6 * r k) (Finset.mem_univ k)).trans (le_max_right _ _)
      have htri := norm_add_le ((p.1 : Euc2) - c k) (c k)
      rw [sub_add_cancel] at htri; linarith
    have hnot : ∀ k : Fin m, (euc4ToEuc2Prod (handleToEuc4 p)).1 ∉ Metric.ball (c k) (r k) := fun k hb => by
      have hlt : ‖(p.1 : Euc2) - c k‖ < r k := by simpa [handleToEuc4, Metric.mem_ball, dist_eq_norm] using hb
      linarith [hge6 k, hr0 k]
    rw [← C'.disc.extMap_eq, hC'_out _ hnot]
    change C_sq.disc.extMap (euc2ProdToEuc4 (p.1.1, p.2.1)) = C0.disc.framing p
    rw [hCsq_out p.1.1 p.2.1 hge6, ← C0.disc.extMap_eq]; rfl

/-! ## Theorem 1 — Countable A-off-B Push-Off (for BKKPR Lemma 17.4) -/

/-- Dependent sum of two `SmoothCap4D` families on `A ⊕ B`. -/
def step1_sumCap {K : Set M} {A B : Type}
    {b_A : A → FramedDiskBoundary M K} {b_B : B → FramedDiskBoundary M K}
    (C_A : ∀ α, SmoothCap4D (b_A α)) (C_B : ∀ β, SmoothCap4D (b_B β)) :
    ∀ i : A ⊕ B, SmoothCap4D (Sum.elim b_A b_B i)
  | Sum.inl α => C_A α
  | Sum.inr β => C_B β

/-- **Countable A-off-B Cap Push-Off (`step1_countable_push_A_off_B`)**:
Given a countable triple-free cap family `C_A ⊕ C_B`, pushes every `C_A α` off every `C_B β`
simultaneously in 1 hop while keeping full-width `b_A α` and leaving `C_B β` completely untouched!
After normal thinning into `(⋃ β, range (C_B β).disc.core)ᶜ`, every `range (C_A' α).disc.framing`
is disjoint from every `range (C_B β).disc.core`! -/
theorem step1_countable_push_A_off_B
    {K : Set M} {A B : Type}
    (b_A : A → FramedDiskBoundary M K) (b_B : B → FramedDiskBoundary M K)
    (C_A : ∀ α, SmoothCap4D (b_A α)) (C_B : ∀ β, SmoothCap4D (b_B β))
    (V_A : A → Set M) (V_B : B → Set M) (Z_avoid : Set M)
    (hVA_open : ∀ α, IsOpen (V_A α)) (hVB_open : ∀ β, IsOpen (V_B β))
    (hVA_sub : ∀ α, Set.range (C_A α).disc.framing ⊆ V_A α)
    (hVB_sub : ∀ β, Set.range (C_B β).disc.framing ⊆ V_B β)
    (hVA_lf : LocallyFinite V_A) (hVB_lf : LocallyFinite V_B)
    (hVA_K : ∀ α, Disjoint (V_A α) K) (hVB_K : ∀ β, Disjoint (V_B β) K)
    (hVA_Z : ∀ α, Disjoint (V_A α) Z_avoid) (hVB_Z : ∀ β, Disjoint (V_B β) Z_avoid)
    (hDisj_bdy : ∀ i j : A ⊕ B, i ≠ j →
      Disjoint (Set.range (step1_sumCap C_A C_B i).disc.framing) (Set.range (Sum.elim b_A b_B j).map))
    (hSelfFin : ∀ i : A ⊕ B,
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
        (step1_sumCap C_A C_B i).disc.core p.1 = (step1_sumCap C_A C_B i).disc.core p.2}.Finite)
    (hPairFin : ∀ i j : A ⊕ B, i ≠ j →
      {p : ClosedD2 × ClosedD2 |
        (step1_sumCap C_A C_B i).disc.core p.1 = (step1_sumCap C_A C_B j).disc.core p.2}.Finite)
    (hNoTriple : ∀ (i j k : A ⊕ B) (x y z : ClosedD2),
      (i, x) ≠ (j, y) → (i, x) ≠ (k, z) → (j, y) ≠ (k, z) →
      (step1_sumCap C_A C_B i).disc.core x = (step1_sumCap C_A C_B j).disc.core y →
      (step1_sumCap C_A C_B i).disc.core x ≠ (step1_sumCap C_A C_B k).disc.core z) :
    ∃ C_A' : ∀ α, SmoothCap4D (b_A α),
      (∀ α β, Disjoint (Set.range (C_A' α).disc.framing) (Set.range (C_B β).disc.core)) ∧
      (∀ α₁ α₂, α₁ ≠ α₂ → Disjoint (Set.range (C_A' α₁).disc.framing) (Set.range (b_A α₂).map)) ∧
      (∀ α, Set.range (C_A' α).disc.framing ⊆
        Set.range (C_A α).disc.framing ∪ ⋃ (β : B) (_ : (Set.range (C_A α).disc.framing ∩ V_B β).Nonempty), V_B β) ∧
      (∀ α, (C_A' α).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (C_A α).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪
          ⋃ (β : B) (_ : (Set.range (C_A α).disc.framing ∩ V_B β).Nonempty), V_B β) ∧
      (∀ α, Disjoint (Set.range (C_A' α).disc.framing) Z_avoid) ∧
      LocallyFinite (fun α => Set.range (C_A' α).disc.framing) := by
  classical
  let I := A ⊕ B
  let b : I → FramedDiskBoundary M K := Sum.elim b_A b_B
  let C : ∀ i : I, SmoothCap4D (b i) := step1_sumCap C_A C_B
  let V : I → Set M := Sum.elim V_A V_B
  have hV_open : ∀ i : I, IsOpen (V i) := fun i => by cases i with | inl α => exact hVA_open α | inr β => exact hVB_open β
  have hV_sub : ∀ i : I, Set.range (C i).disc.framing ⊆ V i := fun i => by
    cases i with | inl α => exact hVA_sub α | inr β => exact hVB_sub β
  have hV_lf : LocallyFinite V := by
    intro x
    obtain ⟨U₁, hU₁m, hU₁f⟩ := hVA_lf x
    obtain ⟨U₂, hU₂m, hU₂f⟩ := hVB_lf x
    refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁m hU₂m, ((hU₁f.image Sum.inl).union (hU₂f.image Sum.inr)).subset ?_⟩
    intro i ⟨y, hyV, hyU⟩
    cases i with
    | inl α => exact Or.inl ⟨α, ⟨y, hyV, hyU.1⟩, rfl⟩
    | inr β => exact Or.inr ⟨β, ⟨y, hyV, hyU.2⟩, rfl⟩
  have hV_K : ∀ i : I, Disjoint (V i) K := fun i => by cases i with | inl α => exact hVA_K α | inr β => exact hVB_K β
  have hV_Z : ∀ i : I, Disjoint (V i) Z_avoid := fun i => by cases i with | inl α => exact hVA_Z α | inr β => exact hVB_Z β
  let Move : (I × ClosedD2) → (I × ClosedD2) → Prop := fun p q =>
    (∃ α : A, p.1 = Sum.inl α) ∧ (∃ β : B, q.1 = Sum.inr β) ∧ (C p.1).disc.core p.2 = (C q.1).disc.core q.2
  have hMove_hit : ∀ p q, Move p q → p ≠ q ∧ (C p.1).disc.core p.2 = (C q.1).disc.core q.2 := fun p q hm => by
    rcases hm with ⟨⟨α, hα⟩, ⟨β, hβ⟩, hEq⟩
    refine ⟨fun h => ?_, hEq⟩
    have h1 : p.1 = q.1 := congrArg Prod.fst h
    rw [hα, hβ] at h1; exact Sum.inl_ne_inr h1
  have hMove_asym : ∀ p q, Move p q → ¬Move q p := fun p q hm hq => by
    rcases hm with ⟨_, ⟨β, hβ⟩, _⟩
    rcases hq with ⟨⟨α, hα⟩, _, _⟩
    rw [hβ] at hα; exact Sum.inl_ne_inr hα.symm
  obtain ⟨r_mov, Φ, L, L_cl, hMove_fin, hrmov_b, hrmov_sep, _, hL_prop, _,
    hΦ_prop, hLcl_KZ, hLcl_bdy, hLcl_other, _, hLcl_col, _, _, hΦ_disjN⟩ :=
    step1_countable_pushOff_tubes b C V Z_avoid hV_open hV_sub hV_lf hV_K hV_Z
      hDisj_bdy hSelfFin hPairFin hNoTriple Move hMove_hit hMove_asym
  let X := {c : (I × ClosedD2) × (I × ClosedD2) // Move c.1 c.2}
  have hC1_ex : ∀ α : A, ∃ C₁ : SmoothCap4D (b_A α),
      (∀ c : X, c.1.1.1 = Sum.inl α → ∀ u : ClosedD2, u.1 ∈ Metric.closedBall (c.1.1.2 : Euc2) (r_mov c / 2) →
        C₁.disc.core u = Φ c ((C_A α).disc.core u)) ∧
      (∀ u : ClosedD2, (∀ c : X, c.1.1.1 = Sum.inl α → u.1 ∉ Metric.ball (c.1.1.2 : Euc2) (r_mov c / 2)) →
        C₁.disc.core u = (C_A α).disc.core u) ∧
      Set.range C₁.disc.framing ⊆ Set.range (C_A α).disc.framing ∪ ⋃ c : {c : X // c.1.1.1 = Sum.inl α}, L_cl c.1 ∧
      C₁.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (C_A α).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪
          ⋃ c : {c : X // c.1.1.1 = Sum.inl α}, L_cl c.1 := fun α => by
    let Sα : Set X := {c : X | c.1.1.1 = Sum.inl α}
    have hSα_fin : Sα.Finite := hMove_fin (Sum.inl α)
    let eα : Fin hSα_fin.toFinset.card ≃ {c : X // c ∈ Sα} :=
      (hSα_fin.toFinset.equivFin.symm).trans (Equiv.subtypeEquivRight fun c => hSα_fin.mem_toFinset)
    let m := hSα_fin.toFinset.card
    let cs : Fin m → X := fun k => (eα k).1
    have hcs_in : ∀ k, (cs k).1.1.1 = Sum.inl α := fun k => (eα k).2
    have hcs_ne : ∀ k, (cs k).1.2.1 ≠ Sum.inl α := fun k hEq => by
      rcases (cs k).2 with ⟨_, ⟨β, hβ⟩, _⟩; rw [hβ] at hEq; exact Sum.inl_ne_inr hEq.symm
    have hcs_inj : Function.Injective cs := fun k₁ k₂ h => eα.injective (Subtype.ext h)
    have hcore_eq : ∀ k, (C (cs k).1.1.1).disc.core = (C_A α).disc.core := fun k => by
      have h := hcs_in k; rw [h]; rfl
    obtain ⟨C₁, hC₁_in, hC₁_out, hC₁_rng, hC₁_open, _⟩ := step1_cap_apply_finite_tubes (C_A α) (Z_avoid := Z_avoid)
      (fun k => ((cs k).1.1.2 : Euc2)) (fun k => r_mov (cs k))
      (fun k => Φ (cs k)) (fun k => L (cs k)) (fun k => L_cl (cs k))
      (fun k => (hrmov_b (cs k)).1) (fun k => (hrmov_b (cs k)).2)
      (fun k₁ k₂ hne => hrmov_sep (cs k₁) (cs k₂) (fun h => hne (hcs_inj h)) ((hcs_in k₁).trans (hcs_in k₂).symm))
      (fun k => (hL_prop (cs k)).2.1) (fun k => (hL_prop (cs k)).2.2.1)
      (fun k => (hΦ_prop (cs k)).1) (fun k => (hΦ_prop (cs k)).2.1)
      (fun k => hLcl_KZ (cs k))
      (fun k => by have h := hLcl_col (cs k); rwa [hcore_eq k] at h)
      (fun k => by
        rw [Set.disjoint_left]; rintro _ ⟨_, ⟨u, huB, rfl⟩, rfl⟩ hB
        by_cases hL : (C_A α).disc.core u ∈ L (cs k)
        · exact Set.disjoint_left.mp (hLcl_bdy (cs k) (Sum.inl α) (hcs_ne k).symm)
            ((hL_prop (cs k)).2.2.1 ((hΦ_prop (cs k)).2.1 hL)) hB
        · rw [(hΦ_prop (cs k)).1 _ hL] at hB
          have huOpen : (u : Euc2) ∈ OpenD2 := mem_ball_zero_iff.mpr (by
            have htri := norm_sub_norm_le u.1 ((cs k).1.1.2 : Euc2)
            have h2 : ‖u.1 - ((cs k).1.1.2 : Euc2)‖ ≤ r_mov (cs k) / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using huB
            linarith [(hrmov_b (cs k)).1, (hrmov_b (cs k)).2])
          exact Set.disjoint_left.mp (C_A α).open_disj_bdy ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), huOpen, rfl⟩ hB)
    refine ⟨C₁, ?_, ?_, ?_, ?_⟩
    · intro c hc u hu
      let k := eα.symm ⟨c, hc⟩
      have hk : cs k = c := congrArg Subtype.val (eα.apply_symm_apply ⟨c, hc⟩)
      have h := hC₁_in k u (hk.symm ▸ hu)
      simpa only [hk] using h
    · intro u hu
      exact hC₁_out u fun k => hu (cs k) (hcs_in k)
    · refine hC₁_rng.trans (union_subset_union_right _ ?_)
      rintro y hy; rcases mem_iUnion.mp hy with ⟨k, hk⟩
      exact mem_iUnion.mpr ⟨⟨cs k, hcs_in k⟩, hk⟩
    · refine hC₁_open.trans (union_subset_union_right _ ?_)
      rintro y hy; rcases mem_iUnion.mp hy with ⟨k, hk⟩
      exact mem_iUnion.mpr ⟨⟨cs k, hcs_in k⟩, hk⟩
  choose C₁ hC₁_in hC₁_out hC₁_rng hC₁_open using hC1_ex
  have hC₁_core_disj : ∀ α β, Disjoint (Set.range (C₁ α).disc.core) (Set.range (C_B β).disc.core) := fun α β => by
    rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨v, hvEq⟩
    by_cases hEx : ∃ c : X, c.1.1.1 = Sum.inl α ∧ u.1 ∈ Metric.closedBall (c.1.1.2 : Euc2) (r_mov c / 2)
    · obtain ⟨c, hcα, huB⟩ := hEx
      rw [hC₁_in α c hcα u huB] at hvEq
      by_cases hβ : c.1.2.1 = Sum.inr β
      · have hdisj := hΦ_disjN c (by rw [hcα, hβ]; exact Sum.inl_ne_inr)
        have h1 : Φ c ((C_A α).disc.core u) ∈ Φ c '' ((C c.1.1.1).disc.core ''
            {u : ClosedD2 | u.1 ∈ Metric.closedBall (c.1.1.2 : Euc2) (r_mov c / 2)}) := by
          refine ⟨(C_A α).disc.core u, ?_, rfl⟩
          have hcore : (C c.1.1.1).disc.core = (C_A α).disc.core := by rw [hcα]; rfl
          rw [hcore]; exact ⟨u, huB, rfl⟩
        have h2 : Φ c ((C_A α).disc.core u) ∈ Set.range (C c.1.2.1).disc.core := by
          have hcore : (C c.1.2.1).disc.core = (C_B β).disc.core := by rw [hβ]; rfl
          rw [hcore]; exact ⟨v, hvEq⟩
        exact Set.disjoint_left.mp hdisj h1 h2
      · have hnotL : Φ c ((C_A α).disc.core u) ∉ L c := fun hL =>
          Set.disjoint_left.mp (hLcl_other c (Sum.inr β) (by rw [hcα]; exact Sum.inr_ne_inl) (Ne.symm hβ))
            ((hL_prop c).2.2.1 hL) ⟨v, hvEq⟩
        have huNotL : (C_A α).disc.core u ∉ L c := fun hL => hnotL ((hΦ_prop c).2.1 hL)
        rw [(hΦ_prop c).1 _ huNotL] at hvEq
        have hd_m : Move (Sum.inl α, u) (Sum.inr β, v) := ⟨⟨α, rfl⟩, ⟨β, rfl⟩, hvEq.symm⟩
        let d : X := ⟨((Sum.inl α, u), (Sum.inr β, v)), hd_m⟩
        have hdc : d ≠ c := fun hEq => hβ (by simpa [d] using congrArg (fun x : X => x.1.2.1) hEq.symm)
        have hsep := hrmov_sep d c hdc (by simpa [d] using hcα.symm)
        have hdist : ‖(u : Euc2) - (c.1.1.2 : Euc2)‖ ≤ r_mov c / 2 := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using huB
        have h1 : 6 * r_mov d + 6 * r_mov c < ‖(u : Euc2) - (c.1.1.2 : Euc2)‖ := by simpa [d] using hsep
        linarith [(hrmov_b c).1, (hrmov_b d).1]
    · push Not at hEx
      rw [hC₁_out α u fun c hc hball => hEx c hc (Metric.ball_subset_closedBall hball)] at hvEq
      have hd_m : Move (Sum.inl α, u) (Sum.inr β, v) := ⟨⟨α, rfl⟩, ⟨β, rfl⟩, hvEq.symm⟩
      let d : X := ⟨((Sum.inl α, u), (Sum.inr β, v)), hd_m⟩
      exact hEx d rfl (Metric.mem_closedBall_self (half_pos (hrmov_b d).1).le)
  -- Thin each `C₁ α` into `(⋃ β, range (C_B β).disc.core)ᶜ`!
  let Z_B : Set M := ⋃ β : B, Set.range (C_B β).disc.core
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hZB_cl : IsClosed Z_B :=
    (hVB_lf.subset fun β => by rintro _ ⟨u, rfl⟩; exact hVB_sub β ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩).isClosed_iUnion
      fun β => (isCompact_range (C_B β).disc.core.continuous).isClosed
  have hC₁_thin : ∀ α : A, Set.range (C₁ α).disc.core ∪ Set.range (b_A α).map ⊆ Z_Bᶜ := by
    rintro α _ (⟨u, rfl⟩ | ⟨p, rfl⟩) hZ
    · rcases mem_iUnion.mp hZ with ⟨β, hv⟩
      exact Set.disjoint_left.mp (hC₁_core_disj α β) ⟨u, rfl⟩ hv
    · rcases mem_iUnion.mp hZ with ⟨β, ⟨v, hv⟩⟩
      exact Set.disjoint_left.mp (hDisj_bdy (Sum.inr β) (Sum.inl α) Sum.inr_ne_inl)
        ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), hv⟩ ⟨p, rfl⟩
  choose C_A' hCA'_ZB hCA'_sub hCA'_open_sub _ _ _ using fun α => (C₁ α).exists_thinning_into_open hZB_cl.isOpen_compl (hC₁_thin α)
  have hCA'_1hop : ∀ α : A, Set.range (C_A' α).disc.framing ⊆
      Set.range (C_A α).disc.framing ∪ ⋃ (β : B) (_ : (Set.range (C_A α).disc.framing ∩ V_B β).Nonempty), V_B β := fun α y hy => by
    rcases hC₁_rng α (hCA'_sub α hy) with h1 | h2
    · exact Or.inl h1
    · rcases mem_iUnion.mp h2 with ⟨⟨c, hcα⟩, hcL⟩
      rcases c.2 with ⟨_, ⟨β, hβ⟩, hcoreEq⟩
      refine Or.inr (mem_iUnion₂.mpr ⟨β, ?_, by have h := (hL_prop c).2.2.2 hcL; rwa [hβ] at h⟩)
      refine ⟨(C_A α).disc.core c.1.1.2, ⟨(c.1.1.2, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩, ?_⟩
      have hEq1 : (C_A α).disc.core c.1.1.2 = (C_B β).disc.core c.1.2.2 := by
        rw [hcα, hβ] at hcoreEq; exact hcoreEq
      rw [hEq1]; exact hVB_sub β ⟨(c.1.2.2, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  have hCA'_open_1hop : ∀ α : A, (C_A' α).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (C_A α).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪
        ⋃ (β : B) (_ : (Set.range (C_A α).disc.framing ∩ V_B β).Nonempty), V_B β := fun α y hy => by
    rcases hC₁_open α (hCA'_open_sub α hy) with h1 | h2
    · exact Or.inl h1
    · rcases mem_iUnion.mp h2 with ⟨⟨c, hcα⟩, hcL⟩
      rcases c.2 with ⟨_, ⟨β, hβ⟩, hcoreEq⟩
      refine Or.inr (mem_iUnion₂.mpr ⟨β, ?_, by have h := (hL_prop c).2.2.2 hcL; rwa [hβ] at h⟩)
      refine ⟨(C_A α).disc.core c.1.1.2, ⟨(c.1.1.2, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩, ?_⟩
      have hEq1 : (C_A α).disc.core c.1.1.2 = (C_B β).disc.core c.1.2.2 := by
        rw [hcα, hβ] at hcoreEq; exact hcoreEq
      rw [hEq1]; exact hVB_sub β ⟨(c.1.2.2, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  refine ⟨C_A', ?_, ?_, hCA'_1hop, hCA'_open_1hop, ?_, ?_⟩
  · intro α β; rw [Set.disjoint_left]; intro y hy1 hy2
    exact hCA'_ZB α hy1 (mem_iUnion.mpr ⟨β, hy2⟩)
  · intro α₁ α₂ hne; rw [Set.disjoint_left]; intro y hy1 hy2
    rcases hC₁_rng α₁ (hCA'_sub α₁ hy1) with h1 | h2
    · exact Set.disjoint_left.mp (hDisj_bdy (Sum.inl α₁) (Sum.inl α₂) (fun h => hne (Sum.inl.inj h))) h1 hy2
    · rcases mem_iUnion.mp h2 with ⟨⟨c, _⟩, hcL⟩
      rcases c.2 with ⟨_, ⟨β, hβ⟩, _⟩
      exact Set.disjoint_left.mp (hLcl_bdy c (Sum.inl α₂) (by rw [hβ]; exact Sum.inl_ne_inr)) hcL hy2
  · intro α; rw [Set.disjoint_left]; intro y hy1 hyZ
    rcases hCA'_1hop α hy1 with h1 | h2
    · exact Set.disjoint_left.mp (hVA_Z α) (hVA_sub α h1) hyZ
    · rcases mem_iUnion₂.mp h2 with ⟨β, _, hyB⟩
      exact Set.disjoint_left.mp (hVB_Z β) hyB hyZ
  · intro x
    obtain ⟨U₁, hU₁m, hU₁f⟩ := hVA_lf x
    obtain ⟨U₂, hU₂m, hU₂f⟩ := hVB_lf x
    have hHitA_fin : ∀ β : B, {α : A | (V_A α ∩ Set.range (C_B β).disc.framing).Nonempty}.Finite := fun β =>
      step1_locallyFinite_finite_hits hVA_lf (isCompact_range (C_B β).disc.framing.continuous)
    refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁m hU₂m, (hU₁f.union (hU₂f.biUnion fun β _ => hHitA_fin β)).subset ?_⟩
    intro α ⟨y, hyCA, hyU⟩
    rcases hC₁_rng α (hCA'_sub α hyCA) with h1 | h2
    · exact Or.inl ⟨y, hVA_sub α h1, hyU.1⟩
    · rcases mem_iUnion.mp h2 with ⟨⟨c, hcα⟩, hcL⟩
      rcases c.2 with ⟨_, ⟨β, hβ⟩, hcoreEq⟩
      refine Or.inr (mem_iUnion₂.mpr ⟨β, ⟨y, by have h := (hL_prop c).2.2.2 hcL; rwa [hβ] at h, hyU.2⟩, ?_⟩)
      have hEq1 : (C_A α).disc.core c.1.1.2 = (C_B β).disc.core c.1.2.2 := by
        rw [hcα, hβ] at hcoreEq; exact hcoreEq
      exact ⟨(C_A α).disc.core c.1.1.2,
        hVA_sub α ⟨(c.1.1.2, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩,
        ⟨(c.1.2.2, ⟨0, mem_closedBall_self zero_le_one⟩), hEq1.symm⟩⟩

end CapPushOffCore

end Poincare4DModern.Core