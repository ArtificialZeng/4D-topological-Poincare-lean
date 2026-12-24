import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_Sub1Init4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_Sub1Reduction25B4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1A — Sublemma 1A.5: Symmetric Side Truncation (`ContractSide`)
(`OAI_SwarmP1BDirect_Step1_Sub5Contract4D`)

Unconditionally proves 2nd-level Sublemma 1A.5 (`Step1A_Sub5_ContractSide`) from
`OAI_SwarmP1BDirect_Step1_Sub1Reduction4D.lean`:
- **`step1A_contractASide_general`**: contracts all depth-`d` height-`(m + 1)` sub-gropes of the
  A-side of `Step1ABipGropeFamily D ((m + 1) + d) hB flipped rA rB` into caps via
  `step1_multiGrope_contract_and_pushOff`, pushing all B-side leaf caps off the contracted caps
  with exact hop bound `rB + 2 * rA + 1`, grafting via `p1bStep1B_exists_graftCaps` and
  `SmoothModelGrope4D.replaceLeaves` to yield `Step1ABipGropeFamily D d hB flipped rA (rB + 2 * rA + 1)`
  (and also preserving full framing disjointness of new A-caps from new B-caps).
- **`step1A_sub5_contractSide_uncond : Poincare4DModern.Core.Step1A_Sub5_ContractSide`**:
  - Part (a): `m = a, d = 1, hB = a + 3` followed by `step1A_swap_any`.
  - Part (b): `step1A_unswap_true` (restoring literal `(D.G_W k).stage1`), then `m = 0, d = 8, hB = 8`,
    packaging `Step1ABipGropeFamily D 8 8 false rB (rA + 2 * rB + 1)` into
    `Step1AHeight9Family D (max rB (rA + 2 * rB + 1))`.

Complete proof, strictly standard Lean foundational axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

section ContractASide

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

private lemma step1_sigma_sigma_finite {κ : Type*} {J : κ → Type*} {I : ∀ k, J k → Type*}
    (hJ : ∀ k, Finite (J k)) (hI : ∀ k j, Finite (I k j)) (k : κ) :
    Finite (Σ j : J k, I k j) :=
  let _ := hJ k
  let _ := fun j => hI k j
  inferInstance

set_option maxHeartbeats 800000 in
/-- General A-side truncation `((m + 1) + d, hB) → (d, hB)` via
`step1_multiGrope_contract_and_pushOff`, keeping A-side inside `step1HopRoom D rA` and
pushing B-side leaf caps into `step1HopRoom D (rB + 2 * rA + 1)`. -/
theorem step1A_contractASide_general
    {D : P1BDirectPreparedData ε P OG}
    {m d hB rA rB : ℕ} {flipped : Bool}
    (hbd : 2 * (rB + 2 * rA + 1) + 1 ≤ 6_400_000_000)
    (F : Step1ABipGropeFamily D ((m + 1) + d) hB flipped rA rB) :
    Nonempty (Step1ABipGropeFamily D d hB flipped rA (rB + 2 * rA + 1)) := by
  have : Countable OG.κ := step1_countable_kappa D
  have hbdA : 2 * rA + 1 ≤ 6_400_000_000 := by omega
  have hbdB : 2 * rB + 1 ≤ 6_400_000_000 := by omega
  have hLF_A_hop : LocallyFinite (step1HopRoom D rA) := step1HopRoom_locallyFinite D hbdA
  have hLF_B_hop : LocallyFinite (step1HopRoom D rB) := step1HopRoom_locallyFinite D hbdB
  -- Index types for depth-`d` height-`(m + 1)` A-sub-gropes and B-leaf caps.
  let JA (k : OG.κ) := Σ j : Fin (F.G k).stage.toThickened.genus,
    P1BStep1B_DepthIdx (m + 1) d ((F.G k).childA j)
  let JB (k : OG.κ) := Σ j : Fin (F.G k).stage.toThickened.genus,
    SmoothModelGrope4D.LeafIdx ((F.G k).childB j)
  have hJA_fin : ∀ k, Finite (JA k) := fun k =>
    step1_sigma_sigma_finite (fun _ => inferInstance)
      (fun k' j => p1bStep1B_finite_depthIdx (m + 1) d ((F.G k').childA j)) k
  have hJB_fin : ∀ k, Finite (JB k) := fun k =>
    step1_sigma_sigma_finite (fun _ => inferInstance)
      (fun k' j => SmoothModelGrope4D.finite_leafIdx ((F.G k').childB j)) k
  let A := Σ k : OG.κ, JA k
  let B := Σ k : OG.κ, JB k
  have : ∀ k, Countable (JA k) := fun k => let _ := hJA_fin k; inferInstance
  have : ∀ k, Countable (JB k) := fun k => let _ := hJB_fin k; inferInstance
  let b_G : A → FramedDiskBoundary M OG.obstacleW :=
    fun ⟨k, j, i⟩ => p1bStep1B_depthBdy (m + 1) d ((F.G k).childA j) i
  let G_sub : ∀ α : A, SmoothModelGrope4D (b_G α) (m + 1) :=
    fun ⟨k, j, i⟩ => p1bStep1B_depthSubGrope (m + 1) d ((F.G k).childA j) i
  let b_D : B → FramedDiskBoundary M OG.obstacleW :=
    fun ⟨k, j, ℓ⟩ => SmoothModelGrope4D.leafBdy ((F.G k).childB j) ℓ
  let D_cap : ∀ β : B, SmoothCap4D (b_D β) :=
    fun ⟨k, j, ℓ⟩ => SmoothModelGrope4D.leafCap ((F.G k).childB j) ℓ
  -- Useful body / openCaps / carrier inclusions.
  have hGsub_body_ch : ∀ α : A,
      SmoothModelGrope4D.bodyCarrier (G_sub α) ⊆
        SmoothModelGrope4D.bodyCarrier ((F.G α.1).childA α.2.1) :=
    fun ⟨k, j, i⟩ => p1bStep1B_depthSubGrope_body_subset (m + 1) d ((F.G k).childA j) i
  have hGsub_body_F : ∀ α : A,
      SmoothModelGrope4D.bodyCarrier (G_sub α) ⊆ (F.G α.1).bodyCarrier := fun α =>
    (hGsub_body_ch α).trans
      ((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier ((F.G α.1).childA l)) α.2.1).trans
        (subset_union_right.trans subset_union_left))
  have hGsub_open_F : ∀ α : A,
      SmoothModelGrope4D.openCapsCarrier (G_sub α) ⊆ (F.G α.1).openCapsACarrier := fun ⟨k, j, i⟩ =>
    (p1bStep1B_depthSubGrope_openCaps_subset (m + 1) d ((F.G k).childA j) i).trans
      (subset_iUnion (fun l => SmoothModelGrope4D.openCapsCarrier ((F.G k).childA l)) j)
  have hGsub_car_ch : ∀ α : A,
      SmoothModelGrope4D.carrier (G_sub α) ⊆
        SmoothModelGrope4D.carrier ((F.G α.1).childA α.2.1) :=
    fun ⟨k, j, i⟩ => p1bStep1B_depthSubGrope_carrier_subset (m + 1) d ((F.G k).childA j) i
  have hGsub_open_sub_car : ∀ α : A,
      SmoothModelGrope4D.openCapsCarrier (G_sub α) ⊆ SmoothModelGrope4D.carrier (G_sub α) :=
    fun α y hy => by
      right
      rw [SmoothModelGrope4D.openCapsCarrier_eq_iUnion_leafCap] at hy
      rw [SmoothModelGrope4D.capsCarrier_eq_iUnion_leafCap]
      rcases mem_iUnion.mp hy with ⟨ℓ, p, _, rfl⟩
      exact mem_iUnion.mpr ⟨ℓ, p, rfl⟩
  have hbD_sub_ch : ∀ β : B,
      Set.range (b_D β).map ⊆ SmoothModelGrope4D.bodyCarrier ((F.G β.1).childB β.2.1) :=
    fun ⟨k, j, ℓ⟩ => SmoothModelGrope4D.leafBdy_subset_bodyCarrier ((F.G k).childB j) ℓ
  have hbD_sub_F : ∀ β : B, Set.range (b_D β).map ⊆ (F.G β.1).bodyCarrier := fun β =>
    (hbD_sub_ch β).trans
      ((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier ((F.G β.1).childB l)) β.2.1).trans
        subset_union_right)
  have hDcap_open_F : ∀ β : B,
      (D_cap β).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (F.G β.1).openCapsBCarrier := fun ⟨k, j, ℓ⟩ y hy =>
    mem_iUnion.mpr ⟨j, by
      rw [SmoothModelGrope4D.openCapsCarrier_eq_iUnion_leafCap]
      exact mem_iUnion.mpr ⟨ℓ, hy⟩⟩
  have hDcap_rng_ch : ∀ β : B,
      Set.range (D_cap β).disc.framing ⊆ SmoothModelGrope4D.carrier ((F.G β.1).childB β.2.1) :=
    fun ⟨k, j, ℓ⟩ y hy => Or.inr <| by
      rw [SmoothModelGrope4D.capsCarrier_eq_iUnion_leafCap]
      exact mem_iUnion.mpr ⟨ℓ, hy⟩
  -- Kept skeleton `KeptBody k` (Stage 1 + bottom `d` stages of `childA` + full body of `childB`).
  let KeptBody (k : OG.κ) : Set M :=
    (F.G k).stage.toThickened.thickening ∪
      (⋃ j, p1bStep1B_truncBody (m + 1) d ((F.G k).childA j)) ∪
      (⋃ j, SmoothModelGrope4D.bodyCarrier ((F.G k).childB j))
  have hKept_sub_body : ∀ k, KeptBody k ⊆ (F.G k).bodyCarrier := fun k =>
    union_subset
      (union_subset (subset_union_left.trans subset_union_left)
        ((iUnion_mono fun j => p1bStep1B_truncBody_subset_bodyCarrier (m + 1) d ((F.G k).childA j)).trans
          (subset_union_right.trans subset_union_left)))
      subset_union_right
  have hKept_cpt : ∀ k, IsCompact (KeptBody k) := fun k =>
    ((step1_isCompact_surfaceThickening (F.G k).stage).union
      (isCompact_iUnion fun j => p1bStep1B_isCompact_truncBody (m + 1) d ((F.G k).childA j))).union
      (isCompact_iUnion fun j => step1_isCompact_gropeBody ((F.G k).childB j))
  have hKept_sub_cov : ∀ k,
      KeptBody k ⊆ D.N₀ k ∪ step1HopRoom D rA k ∪ step1HopRoom D rB k := fun k => by
    refine union_subset (union_subset ?_ ?_) ?_
    · have hst : (F.G k).stage.toThickened.thickening = (D.G_W k).stage1.toThickened.thickening := by
        rw [F.stage_eq k, step1StageFor_thickening_eq]
      rw [hst]
      exact ((subset_union_left.trans subset_union_left).trans
        (D.G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier).trans
        ((D.hGW_sub k).trans (subset_union_left.trans subset_union_left))
    · exact (iUnion_subset fun j =>
        (p1bStep1B_truncBody_subset_bodyCarrier (m + 1) d ((F.G k).childA j)).trans
          (subset_union_left.trans (F.childA_sub k j))).trans
        (subset_union_right.trans subset_union_left)
    · exact (iUnion_subset fun j => subset_union_left.trans (F.childB_sub k j)).trans
        subset_union_right
  have hLF_cov : LocallyFinite (fun k => D.N₀ k ∪ step1HopRoom D rA k ∪ step1HopRoom D rB k) := by
    intro x
    obtain ⟨U₁, hU₁, hF₁⟩ := D.hNlf x
    obtain ⟨U₂, hU₂, hF₂⟩ := hLF_A_hop x
    obtain ⟨U₃, hU₃, hF₃⟩ := hLF_B_hop x
    refine ⟨U₁ ∩ U₂ ∩ U₃, Filter.inter_mem (Filter.inter_mem hU₁ hU₂) hU₃,
      ((hF₁.union hF₂).union hF₃).subset ?_⟩
    rintro k ⟨y, (hy1 | hy2) | hy3, ⟨hyU₁, hyU₂⟩, hyU₃⟩
    · exact Or.inl (Or.inl ⟨y, hy1, hyU₁⟩)
    · exact Or.inl (Or.inr ⟨y, hy2, hyU₂⟩)
    · exact Or.inr ⟨y, hy3, hyU₃⟩
  have hAllKept_cl : IsClosed (⋃ k : OG.κ, KeptBody k) :=
    (hLF_cov.subset hKept_sub_cov).isClosed_iUnion
      fun k => (hKept_cpt k).isClosed
  let Z_avoid : Set M := OG.obstacleWExt ∪ step1DualUnion D ∪ ⋃ k : OG.κ, KeptBody k
  have hZ_cl : IsClosed Z_avoid :=
    (OG.isClosed_obstacleWExt.union (step1_isClosed_dualUnion D)).union hAllKept_cl
  have hLF_A_sig : LocallyFinite (fun α : A => step1HopRoom D rA α.1) :=
    step1_locallyFinite_sigma_of_finite hLF_A_hop hJA_fin
  have hLF_B_sig : LocallyFinite (fun β : B => step1HopRoom D rB β.1) :=
    step1_locallyFinite_sigma_of_finite hLF_B_hop hJB_fin
  let AllSubA : Set M := ⋃ α : A, SmoothModelGrope4D.bodyCarrier (G_sub α)
  have hAllSubA_cl : IsClosed AllSubA :=
    (hLF_A_sig.subset fun α =>
      (hGsub_body_ch α).trans (subset_union_left.trans (F.childA_sub α.1 α.2.1))).isClosed_iUnion
      fun α => (step1_isCompact_gropeBody (G_sub α)).isClosed
  let W_G : A → Set M := fun α => step1HopRoom D rA α.1 \ Z_avoid
  let V_D : B → Set M := fun β => step1HopRoom D rB β.1 \ (Z_avoid ∪ AllSubA)
  -- Auxiliary disjointness lemmas.
  have hG_pw : Pairwise fun α₁ α₂ : A =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (G_sub α₁))
        (SmoothModelGrope4D.bodyCarrier (G_sub α₂)) := by
    rintro ⟨k₁, j₁, i₁⟩ ⟨k₂, j₂, i₂⟩ hne
    by_cases hk : k₁ = k₂
    · subst hk
      by_cases hj : j₁ = j₂
      · subst hj
        exact p1bStep1B_depthSubGrope_body_pw (m + 1) d ((F.G k₁).childA j₁)
          fun hi => hne (by subst hi; rfl)
      · exact ((F.G k₁).child_body_pw (i := Sum.inl j₁) (j := Sum.inl j₂)
            (fun h => hj (Sum.inl.inj h))).mono
          (hGsub_body_ch ⟨k₁, j₁, i₁⟩) (hGsub_body_ch ⟨k₁, j₂, i₂⟩)
    · exact (F.body_pw hk).mono (hGsub_body_F ⟨k₁, j₁, i₁⟩) (hGsub_body_F ⟨k₂, j₂, i₂⟩)
  have hDbdy_pw : Pairwise fun β₁ β₂ : B =>
      Disjoint (Set.range (b_D β₁).map) (Set.range (b_D β₂).map) := by
    rintro ⟨k₁, j₁, ℓ₁⟩ ⟨k₂, j₂, ℓ₂⟩ hne
    by_cases hk : k₁ = k₂
    · subst hk
      by_cases hj : j₁ = j₂
      · subst hj
        exact SmoothModelGrope4D.leafBdy_pairwiseDisjoint ((F.G k₁).childB j₁)
          fun hℓ => hne (by subst hℓ; rfl)
      · exact ((F.G k₁).child_body_pw (i := Sum.inr j₁) (j := Sum.inr j₂)
            (fun h => hj (Sum.inr.inj h))).mono
          (hbD_sub_ch ⟨k₁, j₁, ℓ₁⟩) (hbD_sub_ch ⟨k₁, j₂, ℓ₂⟩)
    · exact (F.body_pw hk).mono (hbD_sub_F ⟨k₁, j₁, ℓ₁⟩) (hbD_sub_F ⟨k₂, j₂, ℓ₂⟩)
  have hbD_sub_Z : ∀ β : B, Set.range (b_D β).map ⊆ Z_avoid := fun β =>
    (hbD_sub_ch β).trans
      (((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier ((F.G β.1).childB l)) β.2.1).trans
        subset_union_right).trans
        ((subset_iUnion KeptBody β.1).trans subset_union_right))
  have hRoomA_sub : ∀ α : A,
      SmoothModelGrope4D.bodyCarrier (G_sub α) ∪ W_G α ⊆ step1HopRoom D rA α.1 := fun α =>
    union_subset ((hGsub_body_ch α).trans (subset_union_left.trans (F.childA_sub α.1 α.2.1)))
      sdiff_subset
  have hRoomB_sub : ∀ β : B,
      V_D β ∪ Set.range (b_D β).map ⊆ step1HopRoom D rB β.1 := fun β =>
    union_subset sdiff_subset ((hbD_sub_ch β).trans (subset_union_left.trans (F.childB_sub β.1 β.2.1)))
  -- Invoke simultaneous arbitrary-height contraction & clean push-off!
  obtain ⟨Δ, D', -, hΔ_rng, hΔ_Z, hD'_open, hD'_Z, -, -⟩ :=
    step1_multiGrope_contract_and_pushOff P.orient m hZ_cl G_sub W_G
      (fun α => (step1HopRoom_isOpen D rA α.1).sdiff hZ_cl)
      (fun ⟨k, j, i⟩ y ⟨hyB, hyNb⟩ => by
        have hyHop : y ∈ step1HopRoom D rA k :=
          F.childA_sub k j (Or.inl (hGsub_body_ch ⟨k, j, i⟩ hyB))
        refine ⟨hyHop, ?_⟩
        rintro ((hyExt | hyDual) | hyKept)
        · exact step1HopRoom_sub_ext D rA k hyHop hyExt
        · exact Set.disjoint_left.mp (F.dual_higherA_clear k j) hyDual
            (Or.inl (hGsub_body_ch ⟨k, j, i⟩ hyB))
        · rcases mem_iUnion.mp hyKept with ⟨k', hyK'⟩
          by_cases hk : k' = k
          · subst hk
            rcases hyK' with (hyS | hyTr) | hyBB
            · have hy_bas : y ∈ Set.range ((F.G k').stage.toThickened.basisA j).map :=
                (F.G k').childA_inter_stage j ▸ ⟨hGsub_body_ch ⟨k', j, i⟩ hyB, hyS⟩
              have hy_tr : y ∈ p1bStep1B_truncBody (m + 1) d ((F.G k').childA j) :=
                p1bStep1B_bdry_subset_truncBody (m + 1) d ((F.G k').childA j) hy_bas
              exact hyNb (p1bStep1B_depthSubGrope_inter_truncBody (m + 1) d ((F.G k').childA j) i ▸
                ⟨hyB, hy_tr⟩)
            · rcases mem_iUnion.mp hyTr with ⟨j', hyj'⟩
              by_cases hj : j' = j
              · subst hj
                exact hyNb (p1bStep1B_depthSubGrope_inter_truncBody (m + 1) d ((F.G k').childA j') i ▸
                  ⟨hyB, hyj'⟩)
              · exact Set.disjoint_left.mp
                  ((F.G k').child_body_pw (i := Sum.inl j) (j := Sum.inl j')
                    (fun h => hj (Sum.inl.inj h).symm))
                  (hGsub_body_ch ⟨k', j, i⟩ hyB)
                  (p1bStep1B_truncBody_subset_bodyCarrier (m + 1) d ((F.G k').childA j') hyj')
            · rcases mem_iUnion.mp hyBB with ⟨j', hyj'⟩
              exact Set.disjoint_left.mp
                ((F.G k').child_body_pw (i := Sum.inl j) (j := Sum.inr j') Sum.inl_ne_inr)
                (hGsub_body_ch ⟨k', j, i⟩ hyB) hyj'
          · exact Set.disjoint_left.mp (F.body_pw hk) (hKept_sub_body k' hyK')
              (hGsub_body_F ⟨k, j, i⟩ hyB))
      (fun α y hy => by
        have hyHop : y ∈ step1HopRoom D rA α.1 :=
          F.childA_sub α.1 α.2.1 (hGsub_car_ch α (hGsub_open_sub_car α hy))
        refine ⟨hyHop, ?_⟩
        rintro ((hyExt | hyDual) | hyKept)
        · exact step1HopRoom_sub_ext D rA α.1 hyHop hyExt
        · exact Set.disjoint_left.mp (F.dual_higherA_clear α.1 α.2.1) hyDual
            (hGsub_car_ch α (hGsub_open_sub_car α hy))
        · rcases mem_iUnion.mp hyKept with ⟨k', hyK'⟩
          exact Set.disjoint_left.mp (F.openCaps_disj_body α.1 k')
            (Or.inl (hGsub_open_F α hy)) (hKept_sub_body k' hyK'))
      (fun α => (step1HopRoom_disj_K D rA α.1).mono_left sdiff_subset)
      (fun _ => disjoint_sdiff_self_left)
      hG_pw
      (fun α α' => (F.openCaps_disj_body α.1 α'.1).mono
        ((hGsub_open_F α).trans subset_union_left) (hGsub_body_F α'))
      D_cap V_D
      (fun β => (step1HopRoom_isOpen D rB β.1).sdiff (hZ_cl.union hAllSubA_cl))
      (fun β y hy => by
        have hyHop : y ∈ step1HopRoom D rB β.1 :=
          F.childB_sub β.1 β.2.1 (hDcap_rng_ch β (image_subset_range _ _ hy))
        refine ⟨hyHop, ?_⟩
        rintro (((hyExt | hyDual) | hyKept) | hySub)
        · exact step1HopRoom_sub_ext D rB β.1 hyHop hyExt
        · exact Set.disjoint_left.mp (F.dual_higherB_clear β.1 β.2.1) hyDual
            (hDcap_rng_ch β (image_subset_range _ _ hy))
        · rcases mem_iUnion.mp hyKept with ⟨k', hyK'⟩
          exact Set.disjoint_left.mp (F.openCaps_disj_body β.1 k')
            (Or.inr (hDcap_open_F β hy)) (hKept_sub_body k' hyK')
        · rcases mem_iUnion.mp hySub with ⟨α, hyα⟩
          exact Set.disjoint_left.mp (F.openCaps_disj_body β.1 α.1)
            (Or.inr (hDcap_open_F β hy)) (hGsub_body_F α hyα))
      (fun β => (step1HopRoom_disj_K D rB β.1).mono_left sdiff_subset)
      (fun _ => disjoint_sdiff_self_left.mono_right subset_union_left)
      (fun _ α => disjoint_sdiff_self_left.mono_right
        ((subset_iUnion (fun α' => SmoothModelGrope4D.bodyCarrier (G_sub α')) α).trans
          subset_union_right))
      (fun _ β => disjoint_sdiff_self_left.mono_right (hbD_sub_Z β))
      (fun _ β' => disjoint_sdiff_self_left.mono_right ((hbD_sub_Z β').trans subset_union_left))
      hDbdy_pw
      (fun β α => by
        by_cases hk : β.1 = α.1
        · rcases β with ⟨k₁, j₁, ℓ₁⟩; rcases α with ⟨k₂, j₂, i₂⟩
          dsimp only at hk; subst hk
          exact ((F.G k₁).child_body_pw (i := Sum.inr j₁) (j := Sum.inl j₂) Sum.inr_ne_inl).mono
            (hbD_sub_ch ⟨k₁, j₁, ℓ₁⟩) (hGsub_body_ch ⟨k₁, j₂, i₂⟩)
        · exact (F.body_pw hk).mono (hbD_sub_F β) (hGsub_body_F α))
      (hLF_A_sig.subset hRoomA_sub)
      (hLF_B_sig.subset hRoomB_sub)
      (fun α => (step1_finite_hits_of_hasControlDiameter P
          (step1HopRoom_hasControlDiameter D hbdA α.1) hLF_B_sig).subset
        fun β ⟨x, hxV, hxR⟩ => ⟨x, hRoomA_sub α hxR, hxV.1⟩)
  -- Graft contracted caps `Δ` onto bottom `d` stages of `childA`, replace leaves on `childB`.
  have hKept_sub_Z : ∀ k, KeptBody k ⊆ Z_avoid :=
    fun k => (subset_iUnion KeptBody k).trans subset_union_right
  let grA : ∀ (k : OG.κ) (j : Fin (F.G k).stage.toThickened.genus),
      P1BStep1B_GraftedGrope (m + 1) d ((F.G k).childA j) (fun i => Δ ⟨k, j, i⟩) := fun k j =>
    Classical.choice (p1bStep1B_exists_graftCaps (m + 1) d ((F.G k).childA j)
      (fun i => Δ ⟨k, j, i⟩) fun i =>
        (hΔ_Z ⟨k, j, i⟩).mono_right
          (((subset_iUnion (fun l => p1bStep1B_truncBody (m + 1) d ((F.G k).childA l)) j).trans
            (subset_union_right.trans subset_union_left)).trans (hKept_sub_Z k)))
  let repB : ∀ (k : OG.κ) (j : Fin (F.G k).stage.toThickened.genus),
      { G' : SmoothModelGrope4D ((F.G k).stage.toThickened.basisB j) hB //
        SmoothModelGrope4D.bodyCarrier G' = SmoothModelGrope4D.bodyCarrier ((F.G k).childB j) ∧
        SmoothModelGrope4D.capsCarrier G' =
          ⋃ ℓ : SmoothModelGrope4D.LeafIdx ((F.G k).childB j),
            Set.range (D' ⟨k, j, ℓ⟩).disc.framing ∧
        SmoothModelGrope4D.openCapsCarrier G' =
          ⋃ ℓ : SmoothModelGrope4D.LeafIdx ((F.G k).childB j),
            (D' ⟨k, j, ℓ⟩).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} } :=
    fun k j => SmoothModelGrope4D.replaceLeaves ((F.G k).childB j) (fun ℓ => D' ⟨k, j, ℓ⟩)
      fun ℓ => (hD'_Z ⟨k, j, ℓ⟩).mono_right
        (((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier ((F.G k).childB l)) j).trans
          subset_union_right).trans (hKept_sub_Z k))
  let G' : ∀ k : OG.κ, SmoothModelAsymGrope4D (OG.b_W k) d hB := fun k =>
    { stage := (F.G k).stage
      childA := fun j => (grA k j).grope
      childB := fun j => (repB k j).1
      childA_inter_stage := fun j => by
        change SmoothModelGrope4D.bodyCarrier (grA k j).grope ∩ _ = _
        rw [(grA k j).body_eq]
        apply Subset.antisymm
        · exact (inter_subset_inter_left _
            (p1bStep1B_truncBody_subset_bodyCarrier (m + 1) d ((F.G k).childA j))).trans
            ((F.G k).childA_inter_stage j).subset
        · exact subset_inter
            (p1bStep1B_bdry_subset_truncBody (m + 1) d ((F.G k).childA j))
            ((F.G k).stage.toThickened.basisA_subset j)
      childB_inter_stage := fun j => by
        change SmoothModelGrope4D.bodyCarrier (repB k j).1 ∩ _ = _
        rw [(repB k j).2.1]
        exact (F.G k).childB_inter_stage j
      child_body_pw := fun x y hxy => by
        have h0 := (F.G k).child_body_pw hxy
        cases x <;> cases y <;> simp only [Sum.elim_inl, Sum.elim_inr] at h0 ⊢
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (grA k _).grope)
            (SmoothModelGrope4D.bodyCarrier (grA k _).grope)
          rw [(grA k _).body_eq, (grA k _).body_eq]
          exact h0.mono (p1bStep1B_truncBody_subset_bodyCarrier (m + 1) d _)
            (p1bStep1B_truncBody_subset_bodyCarrier (m + 1) d _)
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (grA k _).grope)
            (SmoothModelGrope4D.bodyCarrier (repB k _).1)
          rw [(grA k _).body_eq, (repB k _).2.1]
          exact h0.mono_left (p1bStep1B_truncBody_subset_bodyCarrier (m + 1) d _)
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (repB k _).1)
            (SmoothModelGrope4D.bodyCarrier (grA k _).grope)
          rw [(repB k _).2.1, (grA k _).body_eq]
          exact h0.mono_right (p1bStep1B_truncBody_subset_bodyCarrier (m + 1) d _)
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (repB k _).1)
            (SmoothModelGrope4D.bodyCarrier (repB k _).1)
          rw [(repB k _).2.1, (repB k _).2.1]
          exact h0
      child_openCaps_disj_body := fun x => by
        have hBeq : (F.G k).stage.toThickened.thickening ∪
            (⋃ j, SmoothModelGrope4D.bodyCarrier (grA k j).grope) ∪
            (⋃ j, SmoothModelGrope4D.bodyCarrier (repB k j).1) = KeptBody k := by
          simp only [fun j => (grA k j).body_eq, fun j => (repB k j).2.1]
          rfl
        rw [hBeq]
        cases x with
        | inl j =>
          change Disjoint (SmoothModelGrope4D.openCapsCarrier (grA k j).grope) (KeptBody k)
          rw [(grA k j).openCaps_eq]
          exact disjoint_iUnion_left.mpr fun i => (hΔ_Z ⟨k, j, i⟩).mono_right (hKept_sub_Z k)
        | inr j =>
          change Disjoint (SmoothModelGrope4D.openCapsCarrier (repB k j).1) (KeptBody k)
          rw [(repB k j).2.2.2]
          exact disjoint_iUnion_left.mpr fun ℓ => (hD'_Z ⟨k, j, ℓ⟩).mono_right (hKept_sub_Z k) }
  have hG'_body : ∀ k, (G' k).bodyCarrier = KeptBody k := fun k => by
    change (F.G k).stage.toThickened.thickening ∪
      (⋃ j, SmoothModelGrope4D.bodyCarrier (grA k j).grope) ∪
      (⋃ j, SmoothModelGrope4D.bodyCarrier (repB k j).1) = KeptBody k
    simp only [fun j => (grA k j).body_eq, fun j => (repB k j).2.1]
    rfl
  have hD'_rng_sub : ∀ β : B,
      Set.range (D' β).disc.framing ⊆ step1HopRoom D (rB + 2 * rA + 1) β.1 := fun β y hy => by
    rcases step1_cap_range_subset_open_union_bdy (D' β) hy with hO | hB
    · rcases hD'_open β hO with hV | hU
      · exact step1HopRoom_mono D (by omega) β.1 hV.1
      · rcases mem_iUnion₂.mp hU with ⟨α, ⟨x, hxV, hxR⟩, hyW⟩
        exact step1HopRoom_mono D (by omega) β.1
          (step1HopRoom_jump D hxV.1 (hRoomA_sub α hxR) hyW.1)
    · exact step1HopRoom_mono D (by omega) β.1
        (F.childB_sub β.1 β.2.1 (Or.inl (hbD_sub_ch β hB)))
  have hDual_sub_Z : step1DualUnion D ⊆ Z_avoid := subset_union_right.trans subset_union_left
  refine ⟨{
    G := G'
    stage_eq := F.stage_eq
    body_pw := fun k₁ k₂ hne => by
      dsimp only
      rw [hG'_body k₁, hG'_body k₂]
      exact (F.body_pw hne).mono (hKept_sub_body k₁) (hKept_sub_body k₂)
    openCaps_disj_body := fun k₁ k₂ => by
      rw [hG'_body k₂]
      refine Disjoint.union_left (disjoint_iUnion_left.mpr fun j => ?_)
        (disjoint_iUnion_left.mpr fun j => ?_)
      · change Disjoint (SmoothModelGrope4D.openCapsCarrier (grA k₁ j).grope) (KeptBody k₂)
        rw [(grA k₁ j).openCaps_eq]
        exact disjoint_iUnion_left.mpr fun i => (hΔ_Z ⟨k₁, j, i⟩).mono_right (hKept_sub_Z k₂)
      · change Disjoint (SmoothModelGrope4D.openCapsCarrier (repB k₁ j).1) (KeptBody k₂)
        rw [(repB k₁ j).2.2.2]
        exact disjoint_iUnion_left.mpr fun ℓ => (hD'_Z ⟨k₁, j, ℓ⟩).mono_right (hKept_sub_Z k₂)
    dual_higherA_clear := fun k j => by
      change Disjoint (step1DualUnion D)
        (SmoothModelGrope4D.bodyCarrier (grA k j).grope ∪ SmoothModelGrope4D.capsCarrier (grA k j).grope)
      rw [(grA k j).body_eq, (grA k j).caps_eq]
      refine Disjoint.union_right
        ((F.dual_higherA_clear k j).mono_right
          ((p1bStep1B_truncBody_subset_bodyCarrier (m + 1) d ((F.G k).childA j)).trans subset_union_left))
        (disjoint_iUnion_right.mpr fun i =>
          Disjoint.mono_right (hΔ_rng ⟨k, j, i⟩) (Disjoint.union_right
            ((F.dual_higherA_clear k j).mono_right
              ((hGsub_body_ch ⟨k, j, i⟩).trans subset_union_left))
            (disjoint_sdiff_self_right.mono_left hDual_sub_Z)))
    dual_higherB_clear := fun k j => by
      change Disjoint (step1DualUnion D)
        (SmoothModelGrope4D.bodyCarrier (repB k j).1 ∪ SmoothModelGrope4D.capsCarrier (repB k j).1)
      rw [(repB k j).2.1, (repB k j).2.2.1]
      refine Disjoint.union_right
        ((F.dual_higherB_clear k j).mono_right subset_union_left)
        (disjoint_iUnion_right.mpr fun ℓ =>
          Disjoint.mono_right (step1_cap_range_subset_open_union_bdy (D' ⟨k, j, ℓ⟩))
            (Disjoint.union_right
              ((hD'_Z ⟨k, j, ℓ⟩).symm.mono_left hDual_sub_Z)
              ((F.dual_higherB_clear k j).mono_right ((hbD_sub_ch ⟨k, j, ℓ⟩).trans subset_union_left))))
    childA_sub := fun k j => by
      change SmoothModelGrope4D.bodyCarrier (grA k j).grope ∪
        SmoothModelGrope4D.capsCarrier (grA k j).grope ⊆ step1HopRoom D rA k
      rw [(grA k j).body_eq, (grA k j).caps_eq]
      exact union_subset
        ((p1bStep1B_truncBody_subset_bodyCarrier (m + 1) d ((F.G k).childA j)).trans
          (subset_union_left.trans (F.childA_sub k j)))
        (iUnion_subset fun i => (hΔ_rng ⟨k, j, i⟩).trans (hRoomA_sub ⟨k, j, i⟩))
    childB_sub := fun k j => by
      change SmoothModelGrope4D.bodyCarrier (repB k j).1 ∪
        SmoothModelGrope4D.capsCarrier (repB k j).1 ⊆ step1HopRoom D (rB + 2 * rA + 1) k
      rw [(repB k j).2.1, (repB k j).2.2.1]
      exact union_subset
        ((subset_union_left.trans (F.childB_sub k j)).trans (step1HopRoom_mono D (by omega) k))
        (iUnion_subset fun ℓ => hD'_rng_sub ⟨k, j, ℓ⟩) }⟩

set_option maxHeartbeats 800000 in
/-- **Zero-hop 25B A-side truncation** `((m + 1) + d, hB) → (d, hB)` via
`step1_multiGrope_contract_and_pushOff` with empty B-cap family (`B := Empty`), leaving `childB`
completely untouched and preserving exact hop rooms `(rA, rB)` under `2 * max rA rB + 1 ≤ 25_000_000_000`. -/
theorem step1A_contractASide_zeroHop_25B
    {D : P1BDirectPreparedData ε P OG}
    {m d hB rA rB : ℕ} {flipped : Bool}
    (hbd : 2 * max rA rB + 1 ≤ 25_000_000_000)
    (F : Step1ABipGropeFamily D ((m + 1) + d) hB flipped rA rB) :
    Nonempty (Step1ABipGropeFamily D d hB flipped rA rB) := by
  have : Countable OG.κ := step1_countable_kappa D
  have hbdA : 2 * rA + 1 ≤ 25_000_000_000 := by omega
  have hbdB : 2 * rB + 1 ≤ 25_000_000_000 := by omega
  have hLF_A_hop : LocallyFinite (step1HopRoom D rA) := step1HopRoom_locallyFinite_25B D hbdA
  have hLF_B_hop : LocallyFinite (step1HopRoom D rB) := step1HopRoom_locallyFinite_25B D hbdB
  let JA (k : OG.κ) := Σ j : Fin (F.G k).stage.toThickened.genus,
    P1BStep1B_DepthIdx (m + 1) d ((F.G k).childA j)
  have hJA_fin : ∀ k, Finite (JA k) := fun k =>
    step1_sigma_sigma_finite (fun _ => inferInstance)
      (fun k' j => p1bStep1B_finite_depthIdx (m + 1) d ((F.G k').childA j)) k
  let A := Σ k : OG.κ, JA k
  have : ∀ k, Countable (JA k) := fun k => let _ := hJA_fin k; inferInstance
  let b_G : A → FramedDiskBoundary M OG.obstacleW :=
    fun ⟨k, j, i⟩ => p1bStep1B_depthBdy (m + 1) d ((F.G k).childA j) i
  let G_sub : ∀ α : A, SmoothModelGrope4D (b_G α) (m + 1) :=
    fun ⟨k, j, i⟩ => p1bStep1B_depthSubGrope (m + 1) d ((F.G k).childA j) i
  have hGsub_body_ch : ∀ α : A,
      SmoothModelGrope4D.bodyCarrier (G_sub α) ⊆
        SmoothModelGrope4D.bodyCarrier ((F.G α.1).childA α.2.1) :=
    fun ⟨k, j, i⟩ => p1bStep1B_depthSubGrope_body_subset (m + 1) d ((F.G k).childA j) i
  have hGsub_body_F : ∀ α : A,
      SmoothModelGrope4D.bodyCarrier (G_sub α) ⊆ (F.G α.1).bodyCarrier := fun α =>
    (hGsub_body_ch α).trans
      ((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier ((F.G α.1).childA l)) α.2.1).trans
        (subset_union_right.trans subset_union_left))
  have hGsub_open_F : ∀ α : A,
      SmoothModelGrope4D.openCapsCarrier (G_sub α) ⊆ (F.G α.1).openCapsACarrier := fun ⟨k, j, i⟩ =>
    (p1bStep1B_depthSubGrope_openCaps_subset (m + 1) d ((F.G k).childA j) i).trans
      (subset_iUnion (fun l => SmoothModelGrope4D.openCapsCarrier ((F.G k).childA l)) j)
  have hGsub_car_ch : ∀ α : A,
      SmoothModelGrope4D.carrier (G_sub α) ⊆
        SmoothModelGrope4D.carrier ((F.G α.1).childA α.2.1) :=
    fun ⟨k, j, i⟩ => p1bStep1B_depthSubGrope_carrier_subset (m + 1) d ((F.G k).childA j) i
  have hGsub_open_sub_car : ∀ α : A,
      SmoothModelGrope4D.openCapsCarrier (G_sub α) ⊆ SmoothModelGrope4D.carrier (G_sub α) :=
    fun α y hy => by
      right
      rw [SmoothModelGrope4D.openCapsCarrier_eq_iUnion_leafCap] at hy
      rw [SmoothModelGrope4D.capsCarrier_eq_iUnion_leafCap]
      rcases mem_iUnion.mp hy with ⟨ℓ, p, _, rfl⟩
      exact mem_iUnion.mpr ⟨ℓ, p, rfl⟩
  let KeptBody (k : OG.κ) : Set M :=
    (F.G k).stage.toThickened.thickening ∪
      (⋃ j, p1bStep1B_truncBody (m + 1) d ((F.G k).childA j)) ∪
      (⋃ j, SmoothModelGrope4D.bodyCarrier ((F.G k).childB j))
  have hKept_sub_body : ∀ k, KeptBody k ⊆ (F.G k).bodyCarrier := fun k =>
    union_subset
      (union_subset (subset_union_left.trans subset_union_left)
        ((iUnion_mono fun j => p1bStep1B_truncBody_subset_bodyCarrier (m + 1) d ((F.G k).childA j)).trans
          (subset_union_right.trans subset_union_left)))
      subset_union_right
  have hKept_cpt : ∀ k, IsCompact (KeptBody k) := fun k =>
    ((step1_isCompact_surfaceThickening (F.G k).stage).union
      (isCompact_iUnion fun j => p1bStep1B_isCompact_truncBody (m + 1) d ((F.G k).childA j))).union
      (isCompact_iUnion fun j => step1_isCompact_gropeBody ((F.G k).childB j))
  have hKept_sub_cov : ∀ k,
      KeptBody k ⊆ D.N₀ k ∪ step1HopRoom D rA k ∪ step1HopRoom D rB k := fun k => by
    refine union_subset (union_subset ?_ ?_) ?_
    · have hst : (F.G k).stage.toThickened.thickening = (D.G_W k).stage1.toThickened.thickening := by
        rw [F.stage_eq k, step1StageFor_thickening_eq]
      rw [hst]
      exact ((subset_union_left.trans subset_union_left).trans
        (D.G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier).trans
        ((D.hGW_sub k).trans (subset_union_left.trans subset_union_left))
    · exact (iUnion_subset fun j =>
        (p1bStep1B_truncBody_subset_bodyCarrier (m + 1) d ((F.G k).childA j)).trans
          (subset_union_left.trans (F.childA_sub k j))).trans
        (subset_union_right.trans subset_union_left)
    · exact (iUnion_subset fun j => subset_union_left.trans (F.childB_sub k j)).trans
        subset_union_right
  have hLF_cov : LocallyFinite (fun k => D.N₀ k ∪ step1HopRoom D rA k ∪ step1HopRoom D rB k) := by
    intro x
    obtain ⟨U₁, hU₁, hF₁⟩ := D.hNlf x
    obtain ⟨U₂, hU₂, hF₂⟩ := hLF_A_hop x
    obtain ⟨U₃, hU₃, hF₃⟩ := hLF_B_hop x
    refine ⟨U₁ ∩ U₂ ∩ U₃, Filter.inter_mem (Filter.inter_mem hU₁ hU₂) hU₃,
      ((hF₁.union hF₂).union hF₃).subset ?_⟩
    rintro k ⟨y, (hy1 | hy2) | hy3, ⟨hyU₁, hyU₂⟩, hyU₃⟩
    · exact Or.inl (Or.inl ⟨y, hy1, hyU₁⟩)
    · exact Or.inl (Or.inr ⟨y, hy2, hyU₂⟩)
    · exact Or.inr ⟨y, hy3, hyU₃⟩
  have hAllKept_cl : IsClosed (⋃ k : OG.κ, KeptBody k) :=
    (hLF_cov.subset hKept_sub_cov).isClosed_iUnion
      fun k => (hKept_cpt k).isClosed
  let Z_avoid : Set M := OG.obstacleWExt ∪ step1DualUnion D ∪ ⋃ k : OG.κ, KeptBody k
  have hZ_cl : IsClosed Z_avoid :=
    (OG.isClosed_obstacleWExt.union (step1_isClosed_dualUnion D)).union hAllKept_cl
  have hLF_A_sig : LocallyFinite (fun α : A => step1HopRoom D rA α.1) :=
    step1_locallyFinite_sigma_of_finite hLF_A_hop hJA_fin
  let W_G : A → Set M := fun α => step1HopRoom D rA α.1 \ Z_avoid
  have hG_pw : Pairwise fun α₁ α₂ : A =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (G_sub α₁))
        (SmoothModelGrope4D.bodyCarrier (G_sub α₂)) := by
    rintro ⟨k₁, j₁, i₁⟩ ⟨k₂, j₂, i₂⟩ hne
    by_cases hk : k₁ = k₂
    · subst hk
      by_cases hj : j₁ = j₂
      · subst hj
        exact p1bStep1B_depthSubGrope_body_pw (m + 1) d ((F.G k₁).childA j₁)
          fun hi => hne (by subst hi; rfl)
      · exact ((F.G k₁).child_body_pw (i := Sum.inl j₁) (j := Sum.inl j₂)
            (fun h => hj (Sum.inl.inj h))).mono
          (hGsub_body_ch ⟨k₁, j₁, i₁⟩) (hGsub_body_ch ⟨k₁, j₂, i₂⟩)
    · exact (F.body_pw hk).mono (hGsub_body_F ⟨k₁, j₁, i₁⟩) (hGsub_body_F ⟨k₂, j₂, i₂⟩)
  have hRoomA_sub : ∀ α : A,
      SmoothModelGrope4D.bodyCarrier (G_sub α) ∪ W_G α ⊆ step1HopRoom D rA α.1 := fun α =>
    union_subset ((hGsub_body_ch α).trans (subset_union_left.trans (F.childA_sub α.1 α.2.1)))
      sdiff_subset
  let b_empty : Empty → FramedDiskBoundary M OG.obstacleW := Empty.elim
  let D_empty : ∀ β : Empty, SmoothCap4D (b_empty β) := fun β => Empty.elim β
  let V_empty : Empty → Set M := Empty.elim
  obtain ⟨Δ, -, -, hΔ_rng, hΔ_Z, -, -, -, -⟩ :=
    step1_multiGrope_contract_and_pushOff P.orient m hZ_cl G_sub W_G
      (fun α => (step1HopRoom_isOpen D rA α.1).sdiff hZ_cl)
      (fun ⟨k, j, i⟩ y ⟨hyB, hyNb⟩ => by
        have hyHop : y ∈ step1HopRoom D rA k :=
          F.childA_sub k j (Or.inl (hGsub_body_ch ⟨k, j, i⟩ hyB))
        refine ⟨hyHop, ?_⟩
        rintro ((hyExt | hyDual) | hyKept)
        · exact step1HopRoom_sub_ext D rA k hyHop hyExt
        · exact Set.disjoint_left.mp (F.dual_higherA_clear k j) hyDual
            (Or.inl (hGsub_body_ch ⟨k, j, i⟩ hyB))
        · rcases mem_iUnion.mp hyKept with ⟨k', hyK'⟩
          by_cases hk : k' = k
          · subst hk
            rcases hyK' with (hyS | hyTr) | hyBB
            · have hy_bas : y ∈ Set.range ((F.G k').stage.toThickened.basisA j).map :=
                (F.G k').childA_inter_stage j ▸ ⟨hGsub_body_ch ⟨k', j, i⟩ hyB, hyS⟩
              have hy_tr : y ∈ p1bStep1B_truncBody (m + 1) d ((F.G k').childA j) :=
                p1bStep1B_bdry_subset_truncBody (m + 1) d ((F.G k').childA j) hy_bas
              exact hyNb (p1bStep1B_depthSubGrope_inter_truncBody (m + 1) d ((F.G k').childA j) i ▸
                ⟨hyB, hy_tr⟩)
            · rcases mem_iUnion.mp hyTr with ⟨j', hyj'⟩
              by_cases hj : j' = j
              · subst hj
                exact hyNb (p1bStep1B_depthSubGrope_inter_truncBody (m + 1) d ((F.G k').childA j') i ▸
                  ⟨hyB, hyj'⟩)
              · exact Set.disjoint_left.mp
                  ((F.G k').child_body_pw (i := Sum.inl j) (j := Sum.inl j')
                    (fun h => hj (Sum.inl.inj h).symm))
                  (hGsub_body_ch ⟨k', j, i⟩ hyB)
                  (p1bStep1B_truncBody_subset_bodyCarrier (m + 1) d ((F.G k').childA j') hyj')
            · rcases mem_iUnion.mp hyBB with ⟨j', hyj'⟩
              exact Set.disjoint_left.mp
                ((F.G k').child_body_pw (i := Sum.inl j) (j := Sum.inr j') Sum.inl_ne_inr)
                (hGsub_body_ch ⟨k', j, i⟩ hyB) hyj'
          · exact Set.disjoint_left.mp (F.body_pw hk) (hKept_sub_body k' hyK')
              (hGsub_body_F ⟨k, j, i⟩ hyB))
      (fun α y hy => by
        have hyHop : y ∈ step1HopRoom D rA α.1 :=
          F.childA_sub α.1 α.2.1 (hGsub_car_ch α (hGsub_open_sub_car α hy))
        refine ⟨hyHop, ?_⟩
        rintro ((hyExt | hyDual) | hyKept)
        · exact step1HopRoom_sub_ext D rA α.1 hyHop hyExt
        · exact Set.disjoint_left.mp (F.dual_higherA_clear α.1 α.2.1) hyDual
            (hGsub_car_ch α (hGsub_open_sub_car α hy))
        · rcases mem_iUnion.mp hyKept with ⟨k', hyK'⟩
          exact Set.disjoint_left.mp (F.openCaps_disj_body α.1 k')
            (Or.inl (hGsub_open_F α hy)) (hKept_sub_body k' hyK'))
      (fun α => (step1HopRoom_disj_K D rA α.1).mono_left sdiff_subset)
      (fun _ => disjoint_sdiff_self_left)
      hG_pw
      (fun α α' => (F.openCaps_disj_body α.1 α'.1).mono
        ((hGsub_open_F α).trans subset_union_left) (hGsub_body_F α'))
      D_empty V_empty
      (fun β => Empty.elim β) (fun β => Empty.elim β) (fun β => Empty.elim β)
      (fun β => Empty.elim β) (fun β => Empty.elim β) (fun _ β => Empty.elim β)
      (fun β => Empty.elim β) (fun β => Empty.elim β) (fun β => Empty.elim β)
      (hLF_A_sig.subset hRoomA_sub)
      (fun _ => ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩)
      (fun _ => Set.toFinite _)
  have hKept_sub_Z : ∀ k, KeptBody k ⊆ Z_avoid :=
    fun k => (subset_iUnion KeptBody k).trans subset_union_right
  let grA : ∀ (k : OG.κ) (j : Fin (F.G k).stage.toThickened.genus),
      P1BStep1B_GraftedGrope (m + 1) d ((F.G k).childA j) (fun i => Δ ⟨k, j, i⟩) := fun k j =>
    Classical.choice (p1bStep1B_exists_graftCaps (m + 1) d ((F.G k).childA j)
      (fun i => Δ ⟨k, j, i⟩) fun i =>
        (hΔ_Z ⟨k, j, i⟩).mono_right
          (((subset_iUnion (fun l => p1bStep1B_truncBody (m + 1) d ((F.G k).childA l)) j).trans
            (subset_union_right.trans subset_union_left)).trans (hKept_sub_Z k)))
  let G' : ∀ k : OG.κ, SmoothModelAsymGrope4D (OG.b_W k) d hB := fun k =>
    { stage := (F.G k).stage
      childA := fun j => (grA k j).grope
      childB := (F.G k).childB
      childA_inter_stage := fun j => by
        change SmoothModelGrope4D.bodyCarrier (grA k j).grope ∩ _ = _
        rw [(grA k j).body_eq]
        apply Subset.antisymm
        · exact (inter_subset_inter_left _
            (p1bStep1B_truncBody_subset_bodyCarrier (m + 1) d ((F.G k).childA j))).trans
            ((F.G k).childA_inter_stage j).subset
        · exact subset_inter
            (p1bStep1B_bdry_subset_truncBody (m + 1) d ((F.G k).childA j))
            ((F.G k).stage.toThickened.basisA_subset j)
      childB_inter_stage := (F.G k).childB_inter_stage
      child_body_pw := fun x y hxy => by
        have h0 := (F.G k).child_body_pw hxy
        cases x <;> cases y <;> simp only [Sum.elim_inl, Sum.elim_inr] at h0 ⊢
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (grA k _).grope)
            (SmoothModelGrope4D.bodyCarrier (grA k _).grope)
          rw [(grA k _).body_eq, (grA k _).body_eq]
          exact h0.mono (p1bStep1B_truncBody_subset_bodyCarrier (m + 1) d _)
            (p1bStep1B_truncBody_subset_bodyCarrier (m + 1) d _)
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (grA k _).grope) _
          rw [(grA k _).body_eq]
          exact h0.mono_left (p1bStep1B_truncBody_subset_bodyCarrier (m + 1) d _)
        · change Disjoint _ (SmoothModelGrope4D.bodyCarrier (grA k _).grope)
          rw [(grA k _).body_eq]
          exact h0.mono_right (p1bStep1B_truncBody_subset_bodyCarrier (m + 1) d _)
        · exact h0
      child_openCaps_disj_body := fun x => by
        have hBeq : (F.G k).stage.toThickened.thickening ∪
            (⋃ j, SmoothModelGrope4D.bodyCarrier (grA k j).grope) ∪
            (⋃ j, SmoothModelGrope4D.bodyCarrier ((F.G k).childB j)) = KeptBody k := by
          simp only [fun j => (grA k j).body_eq]
          rfl
        rw [hBeq]
        cases x with
        | inl j =>
          change Disjoint (SmoothModelGrope4D.openCapsCarrier (grA k j).grope) (KeptBody k)
          rw [(grA k j).openCaps_eq]
          exact disjoint_iUnion_left.mpr fun i => (hΔ_Z ⟨k, j, i⟩).mono_right (hKept_sub_Z k)
        | inr j =>
          exact ((F.G k).child_openCaps_disj_body (Sum.inr j)).mono_right (hKept_sub_body k) }
  have hG'_body : ∀ k, (G' k).bodyCarrier = KeptBody k := fun k => by
    change (F.G k).stage.toThickened.thickening ∪
      (⋃ j, SmoothModelGrope4D.bodyCarrier (grA k j).grope) ∪
      (⋃ j, SmoothModelGrope4D.bodyCarrier ((F.G k).childB j)) = KeptBody k
    simp only [fun j => (grA k j).body_eq]
    rfl
  have hDual_sub_Z : step1DualUnion D ⊆ Z_avoid := subset_union_right.trans subset_union_left
  refine ⟨{
    G := G'
    stage_eq := F.stage_eq
    body_pw := fun k₁ k₂ hne => by
      dsimp only
      rw [hG'_body k₁, hG'_body k₂]
      exact (F.body_pw hne).mono (hKept_sub_body k₁) (hKept_sub_body k₂)
    openCaps_disj_body := fun k₁ k₂ => by
      rw [hG'_body k₂]
      refine Disjoint.union_left (disjoint_iUnion_left.mpr fun j => ?_) ?_
      · change Disjoint (SmoothModelGrope4D.openCapsCarrier (grA k₁ j).grope) (KeptBody k₂)
        rw [(grA k₁ j).openCaps_eq]
        exact disjoint_iUnion_left.mpr fun i => (hΔ_Z ⟨k₁, j, i⟩).mono_right (hKept_sub_Z k₂)
      · exact (F.openCaps_disj_body k₁ k₂).mono subset_union_right (hKept_sub_body k₂)
    dual_higherA_clear := fun k j => by
      change Disjoint (step1DualUnion D)
        (SmoothModelGrope4D.bodyCarrier (grA k j).grope ∪ SmoothModelGrope4D.capsCarrier (grA k j).grope)
      rw [(grA k j).body_eq, (grA k j).caps_eq]
      refine Disjoint.union_right
        ((F.dual_higherA_clear k j).mono_right
          ((p1bStep1B_truncBody_subset_bodyCarrier (m + 1) d ((F.G k).childA j)).trans subset_union_left))
        (disjoint_iUnion_right.mpr fun i =>
          Disjoint.mono_right (hΔ_rng ⟨k, j, i⟩) (Disjoint.union_right
            ((F.dual_higherA_clear k j).mono_right
              ((hGsub_body_ch ⟨k, j, i⟩).trans subset_union_left))
            (disjoint_sdiff_self_right.mono_left hDual_sub_Z)))
    dual_higherB_clear := F.dual_higherB_clear
    childA_sub := fun k j => by
      change SmoothModelGrope4D.bodyCarrier (grA k j).grope ∪
        SmoothModelGrope4D.capsCarrier (grA k j).grope ⊆ step1HopRoom D rA k
      rw [(grA k j).body_eq, (grA k j).caps_eq]
      exact union_subset
        ((p1bStep1B_truncBody_subset_bodyCarrier (m + 1) d ((F.G k).childA j)).trans
          (subset_union_left.trans (F.childA_sub k j)))
        (iUnion_subset fun i => (hΔ_rng ⟨k, j, i⟩).trans (hRoomA_sub ⟨k, j, i⟩))
    childB_sub := F.childB_sub }⟩

end ContractASide

private theorem step1A_bip_cast_nat
    {ε : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    {D : P1BDirectPreparedData ε P OG}
    {a₁ a₂ b₁ b₂ rA rB : ℕ} {fl : Bool}
    (ha : a₁ = a₂) (hb : b₁ = b₂)
    (F : Step1ABipGropeFamily D a₁ b₁ fl rA rB) :
    Nonempty (Step1ABipGropeFamily D a₂ b₂ fl rA rB) := by
  subst ha; subst hb; exact ⟨F⟩

private lemma step1A_height9_of_bip_nat8
    {ε : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    {D : P1BDirectPreparedData ε P OG}
    {rA rB : ℕ}
    (F₁ : Step1ABipGropeFamily D (nat_lit 8) (nat_lit 8) false rA rB) :
    Nonempty (Step1AHeight9Family D (max rA rB)) := by
  refine ⟨{
    G9 := F₁.G
    stage1_eq := F₁.stage_eq
    body_pw := F₁.body_pw
    openCaps_disj_body := F₁.openCaps_disj_body
    dual_higherA_clear := F₁.dual_higherA_clear
    dual_higherB_clear := F₁.dual_higherB_clear
    carrier_sdiff_sub := fun k => by
      rintro y ⟨((hyS | hyBA) | hyBB) | (hyCA | hyCB), hynb⟩
      · have hyS' : y ∈ (D.G_W k).stage1.toThickened.thickening := by
          have hs : (F₁.G k).stage = (D.G_W k).stage1 := F₁.stage_eq k
          rwa [← hs]
        exact step1BaseRoom_subset_hopRoom D (max rA rB) k
          (step1_stage1_sdiff_bdy_sub_baseRoom D k ⟨hyS', hynb⟩)
      · rcases mem_iUnion.mp hyBA with ⟨j, hj⟩
        exact step1HopRoom_mono D (le_max_left _ _) k (F₁.childA_sub k j (Or.inl hj))
      · rcases mem_iUnion.mp hyBB with ⟨j, hj⟩
        exact step1HopRoom_mono D (le_max_right _ _) k (F₁.childB_sub k j (Or.inl hj))
      · rcases mem_iUnion.mp hyCA with ⟨j, hj⟩
        exact step1HopRoom_mono D (le_max_left _ _) k (F₁.childA_sub k j (Or.inr hj))
      · rcases mem_iUnion.mp hyCB with ⟨j, hj⟩
        exact step1HopRoom_mono D (le_max_right _ _) k (F₁.childB_sub k j (Or.inr hj)) }⟩

/-- **UNCONDITIONAL**: 2nd-level Sublemma 1A.5 (`Poincare4DModern.Core.Step1A_Sub5_ContractSide`). -/
theorem step1A_sub5_contractSide_uncond : Poincare4DModern.Core.Step1A_Sub5_ContractSide := by
  constructor
  · -- Part (a): `(a + 2, a + 3) → (a + 3, 1)` flipping `A ↔ B`
    intro ε M _ _ _ _ r δ_geom K ι P OG D a flipped rA rB hbd F
    obtain ⟨F'⟩ := step1A_contractASide_general (m := a) (d := 1) (hB := a + 3) hbd F
    exact ⟨step1A_swap_any F'⟩
  · -- Part (b): `(8, 9)` (`flipped = true`) → `Step1AHeight9Family D (max rB (rA + 2 * rB + 1))`
    intro ε M _ _ _ _ r δ_geom K ι P OG D rA rB hbd F
    obtain ⟨F₀⟩ := step1A_bip_cast_nat (a₂ := (0 + 1) + nat_lit 8) (b₂ := nat_lit 8) rfl rfl
      (step1A_unswap_true F)
    have hbd' : 2 * (rA + 2 * rB + 1) + 1 ≤ 6_400_000_000 := by omega
    obtain ⟨F₁⟩ := step1A_contractASide_general (m := 0) (d := nat_lit 8) (hB := nat_lit 8) hbd' F₀
    exact step1A_height9_of_bip_nat8 F₁

/-- **UNCONDITIONAL**: 25B zero-hop Sublemma 1A.5 (`Poincare4DModern.Core.Step1A_Sub5_ContractSide_25B`). -/
theorem step1A_sub5_contractSide_25B_uncond :
    Poincare4DModern.Core.Step1A_Sub5_ContractSide_25B := by
  constructor
  · -- Part (a): `(a + 2, a + 3) → (a + 3, 1)` flipping `A ↔ B` with zero extra hops
    intro ε M _ _ _ _ r δ_geom K ι P OG D a flipped rA rB hbd F
    obtain ⟨F'⟩ := step1A_contractASide_zeroHop_25B (m := a) (d := 1) (hB := a + 3) hbd F
    exact ⟨step1A_swap_any F'⟩
  · -- Part (b): `(8, 9)` (`flipped = true`) → `Step1AHeight9Family D (max rB rA)` with zero extra hops
    intro ε M _ _ _ _ r δ_geom K ι P OG D rA rB hbd F
    obtain ⟨F₀⟩ := step1A_bip_cast_nat (a₂ := (0 + 1) + nat_lit 8) (b₂ := nat_lit 8) rfl rfl
      (step1A_unswap_true F)
    obtain ⟨F₁⟩ := step1A_contractASide_zeroHop_25B (m := 0) (d := nat_lit 8) (hB := nat_lit 8) hbd F₀
    exact step1A_height9_of_bip_nat8 F₁

#print axioms step1A_sub5_contractSide_uncond
#print axioms step1A_sub5_contractSide_25B_uncond

end Poincare4DModern.Core
