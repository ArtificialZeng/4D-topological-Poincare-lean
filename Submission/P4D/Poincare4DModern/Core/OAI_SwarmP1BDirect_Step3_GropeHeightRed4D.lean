import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_SymSeqContract4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Module 5A3b: Grope Height Reduction (`2 → 1` & `3 → 2`) with Push-Off

Proves:
1. **`p1bStep3_symContract_height2_to_height1_pushOff`**: contracts all `2g` Stage-2 capped surfaces
   of `G : SmoothModelGrope4D b 2` inside `U_open`, fixing `G.stage` identically, producing a height-1
   grope `G' : SmoothModelGrope4D b 1` with pairwise full-framing-disjoint, self-transverse, finite-DP,
   triple-free caps, while pushing external self-transverse caps `D t` completely off `G'.carrier`!
2. **`p1bStep3_symContract_height3_to_height2_pushOff`**: contracts all Stage-3 capped surfaces of
   `G : SmoothModelGrope4D b 3` inside `U_open`, fixing Stages 1 & 2 identically, producing a height-2
   grope `G' : SmoothModelGrope4D b 2` while pushing external self-transverse caps `D t` completely
   off `G'.carrier`!
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

section GropeHeightReduction

/-- **Height `2 → 1` Grope Symmetric Contraction with External Multi-Cap Push-Off**:
Contracts all `2g` Stage-2 capped surfaces of `G : SmoothModelGrope4D b 2` inside `U_open` while
fixing `G.stage` identically and pushing external self-transverse caps `D t` completely off the
resulting height-1 grope `G' : SmoothModelGrope4D b 1` (whose top caps are pairwise full-framing
disjoint, self-transverse, finite-DP, and triple-free)! -/
theorem p1bStep3_symContract_height2_to_height1_pushOff
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b 2)
    (U_open : Set M) (hU_open : IsOpen U_open) (hU_K : Disjoint U_open K)
    (hG_U : G.carrier \ Set.range b.map ⊆ U_open)
    {m : ℕ} {K_D : Fin m → Set M} {b_D : ∀ t : Fin m, FramedDiskBoundary M (K_D t)}
    (D : ∀ t : Fin m, SmoothCap4D (b_D t))
    (hD_self : ∀ t (x y : ClosedD2), x ≠ y →
      IsManifoldTransverseAt 4 (discCoreMap4D (D t).disc) (discCoreMap4D (D t).disc) x.1 y.1)
    (hD_disj_body : ∀ t, Disjoint (Set.range (D t).disc.core ∪ Set.range (b_D t).map) G.bodyCarrier)
    (hU_KD : ∀ t, Disjoint U_open (K_D t))
    (hGcaps_disj_bD : ∀ t, Disjoint G.openCapsCarrier (Set.range (b_D t).map)) :
    ∃ (G' : SmoothModelGrope4D b 1) (D' : ∀ t : Fin m, SmoothCap4D (b_D t)),
      G'.stage = G.stage ∧
      G'.bodyCarrier = G.stage.toThickened.thickening ∧
      G'.openCapsCarrier ⊆ U_open \ G.stage.toThickened.thickening ∧
      G'.carrier \ Set.range b.map ⊆ U_open ∧
      G'.carrier ⊆ U_open ∪ Set.range b.map ∧
      Pairwise (fun x y : Fin G'.stage.toThickened.genus ⊕ Fin G'.stage.toThickened.genus =>
        Disjoint
          (Sum.elim (fun j => Set.range (G'.childA j).disc.framing) (fun j => Set.range (G'.childB j).disc.framing) x)
          (Sum.elim (fun j => Set.range (G'.childA j).disc.framing) (fun j => Set.range (G'.childB j).disc.framing) y)) ∧
      (∀ j (x y : ClosedD2), x ≠ y → (G'.childA j).disc.core x = (G'.childA j).disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D (G'.childA j).disc) (discCoreMap4D (G'.childA j).disc) x.1 y.1 ≠ 0) ∧
      (∀ j, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (G'.childA j).disc.core p.1 = (G'.childA j).disc.core p.2}.Finite) ∧
      (∀ j (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
        (G'.childA j).disc.core x = (G'.childA j).disc.core y → (G'.childA j).disc.core x ≠ (G'.childA j).disc.core z) ∧
      (∀ j (x y : ClosedD2), x ≠ y → (G'.childB j).disc.core x = (G'.childB j).disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D (G'.childB j).disc) (discCoreMap4D (G'.childB j).disc) x.1 y.1 ≠ 0) ∧
      (∀ j, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (G'.childB j).disc.core p.1 = (G'.childB j).disc.core p.2}.Finite) ∧
      (∀ j (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
        (G'.childB j).disc.core x = (G'.childB j).disc.core y → (G'.childB j).disc.core x ≠ (G'.childB j).disc.core z) ∧
      (∀ t, Set.range (D' t).disc.framing ⊆ Set.range (D t).disc.framing ∪ (U_open \ G'.carrier)) ∧
      (∀ t, (D' t).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        ((D t).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪ (U_open \ G'.carrier)) ∧
      (∀ t, Disjoint (Set.range (D' t).disc.framing) G'.carrier) ∧
      (∀ t (x y : ClosedD2), x ≠ y →
        IsManifoldTransverseAt 4 (discCoreMap4D (D' t).disc) (discCoreMap4D (D' t).disc) x.1 y.1) := by
  classical
  let g := G.stage.toThickened.genus
  let Idx := Fin g ⊕ Fin g
  let e : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
  let b2 : Idx → FramedDiskBoundary M K := Sum.elim G.stage.toThickened.basisA G.stage.toThickened.basisB
  let G2 : ∀ x : Idx, SmoothModelGrope4D (b2 x) 1 := fun x =>
    match x with | Sum.inl j => G.childA j | Sum.inr j => G.childB j
  have hS2_sub_body : ∀ x : Idx, (G2 x).stage.toThickened.thickening ⊆ G.bodyCarrier := by
    rintro (j | j)
    · exact (subset_union_left.trans subset_union_left).trans
        ((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (G.childA l)) j).trans
          (subset_union_right.trans subset_union_left))
    · exact (subset_union_left.trans subset_union_left).trans
        ((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (G.childB l)) j).trans subset_union_right)
  have hS2_inter_G1 : ∀ x : Idx, (G2 x).stage.toThickened.thickening ∩ G.stage.toThickened.thickening = Set.range (b2 x).map := by
    rintro (j | j)
    · apply Subset.antisymm
      · exact (inter_subset_inter_left _ (subset_union_left.trans subset_union_left)).trans (G.childA_inter_stage j).subset
      · exact subset_inter ((G.childA j).stage.toThickened.bdry_subset) (G.stage.toThickened.basisA_subset j)
    · apply Subset.antisymm
      · exact (inter_subset_inter_left _ (subset_union_left.trans subset_union_left)).trans (G.childB_inter_stage j).subset
      · exact subset_inter ((G.childB j).stage.toThickened.bdry_subset) (G.stage.toThickened.basisB_subset j)
  have hS2_pw : Pairwise fun x₁ x₂ : Idx => Disjoint (G2 x₁).stage.toThickened.thickening (G2 x₂).stage.toThickened.thickening := by
    intro x₁ x₂ hne
    have h1 : (G2 x₁).stage.toThickened.thickening ⊆
        Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier (G.childA j)) (fun j => SmoothModelGrope4D.bodyCarrier (G.childB j)) x₁ := by
      cases x₁ <;> exact subset_union_left.trans subset_union_left
    have h2 : (G2 x₂).stage.toThickened.thickening ⊆
        Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier (G.childA j)) (fun j => SmoothModelGrope4D.bodyCarrier (G.childB j)) x₂ := by
      cases x₂ <;> exact subset_union_left.trans subset_union_left
    exact (G.child_body_pw hne).mono h1 h2
  have hC2_sub_open : ∀ (x : Idx) (s : Bool) (l : Fin (G2 x).stage.toThickened.genus),
      (if s then ((G2 x).childB l).disc.framing else ((G2 x).childA l).disc.framing) ''
        {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        Sum.elim (fun j => SmoothModelGrope4D.openCapsCarrier (G.childA j))
          (fun j => SmoothModelGrope4D.openCapsCarrier (G.childB j)) x := by
    rintro (j | j) s l <;> cases s
    · exact (subset_iUnion (fun r => ((G.childA j).childA r).disc.framing '' _) l).trans subset_union_left
    · exact (subset_iUnion (fun r => ((G.childA j).childB r).disc.framing '' _) l).trans subset_union_right
    · exact (subset_iUnion (fun r => ((G.childB j).childA r).disc.framing '' _) l).trans subset_union_left
    · exact (subset_iUnion (fun r => ((G.childB j).childB r).disc.framing '' _) l).trans subset_union_right
  have hC2_sub_Gopen : ∀ (x : Idx) (s : Bool) (l : Fin (G2 x).stage.toThickened.genus),
      (if s then ((G2 x).childB l).disc.framing else ((G2 x).childA l).disc.framing) ''
        {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ G.openCapsCarrier := by
    intro x s l
    refine (hC2_sub_open x s l).trans ?_
    cases x with
    | inl j => exact (subset_iUnion (fun r => SmoothModelGrope4D.openCapsCarrier (G.childA r)) j).trans subset_union_left
    | inr j => exact (subset_iUnion (fun r => SmoothModelGrope4D.openCapsCarrier (G.childB r)) j).trans subset_union_right
  have hGopen_sub_caps : G.openCapsCarrier ⊆ G.capsCarrier := by
    refine union_subset_union (iUnion_mono fun j => ?_) (iUnion_mono fun j => ?_)
    · exact union_subset_union (iUnion_mono fun l => image_subset_range _ _) (iUnion_mono fun l => image_subset_range _ _)
    · exact union_subset_union (iUnion_mono fun l => image_subset_range _ _) (iUnion_mono fun l => image_subset_range _ _)
  let Z1 : Set M := G.stage.toThickened.thickening
  have hZ1_cl : IsClosed Z1 := G.stage.toThickened.isCompact_thickening.isClosed
  have hZ1_sub_body : Z1 ⊆ G.bodyCarrier := subset_union_left.trans subset_union_left
  have hb_sub_Z1 : Set.range b.map ⊆ Z1 := G.stage.toThickened.bdry_subset
  have hD0_ex : ∀ t : Fin m, ∃ D0 : SmoothCap4D (b_D t),
      Set.range D0.disc.framing ⊆ Set.range (D t).disc.framing ∧
      D0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (D t).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      Disjoint (Set.range D0.disc.framing) Z1 ∧
      Disjoint (Set.range D0.disc.core ∪ Set.range (b_D t).map) G.bodyCarrier ∧
      (∀ x y : ClosedD2, x ≠ y →
        IsManifoldTransverseAt 4 (discCoreMap4D D0.disc) (discCoreMap4D D0.disc) x.1 y.1) := fun t => by
    obtain ⟨D0, hD0_Z, hD0_rng, hD0_open, hD0_cm, hD0_core, _⟩ :=
      (D t).exists_thinning_into_open hZ1_cl.isOpen_compl
        (Set.disjoint_left.mp ((hD_disj_body t).mono_right hZ1_sub_body))
    exact ⟨D0, hD0_rng, hD0_open, disjoint_compl_left.mono_left hD0_Z,
      by rw [show Set.range D0.disc.core = Set.range (D t).disc.core by ext y; simp [hD0_core]]; exact hD_disj_body t,
      fun x y hxy => by rw [hD0_cm]; exact hD_self t x y hxy⟩
  choose D0 hD0_rng hD0_open hD0_Z1 hD0_body hD0_tr using hD0_ex
  obtain ⟨Δ_fin, D', hΔ_UZ, hΔ_rng, _, hΔ_pw, hΔ_sign, hΔ_fin, hΔ_nt, hD'_rng, hD'_open, hD'_disj, hD'_tr⟩ :=
    p1bStep3_symContract_seq_pushOff_4d orient (N := Fintype.card Idx)
      (K := fun _ => K) (b := fun q => b2 (e q)) (S := fun q => (G2 (e q)).stage)
      (C_A := fun q l => (G2 (e q)).childA l) (C_B := fun q l => (G2 (e q)).childB l)
      (fun q₁ q₂ hne => hS2_pw (e.injective.ne hne))
      (fun q l q' => (G.child_openCaps_disj_body (e q)).mono (hC2_sub_open (e q) false l) (hS2_sub_body (e q')))
      (fun q l q' => (G.child_openCaps_disj_body (e q)).mono (hC2_sub_open (e q) true l) (hS2_sub_body (e q')))
      U_open hU_open (fun _ => hU_K) Z1 hZ1_cl
      (fun q y hy => ⟨hG_U ⟨Or.inl (hS2_sub_body (e q) hy.1), fun hb => hy.2 (by
        have hmem : y ∈ (G2 (e q)).stage.toThickened.thickening ∩ Z1 := ⟨hy.1, hb_sub_Z1 hb⟩
        rwa [hS2_inter_G1 (e q)] at hmem)⟩,
        fun hZ => hy.2 (by
          have hmem : y ∈ (G2 (e q)).stage.toThickened.thickening ∩ Z1 := ⟨hy.1, hZ⟩
          rwa [hS2_inter_G1 (e q)] at hmem)⟩)
      (fun q l y hy =>
        have hnotZ : y ∉ Z1 := fun hZ => Set.disjoint_left.mp
          ((G.child_openCaps_disj_body (e q)).mono (hC2_sub_open (e q) false l) hZ1_sub_body) hy hZ
        ⟨hG_U ⟨Or.inr (hGopen_sub_caps (hC2_sub_Gopen (e q) false l hy)), fun hb => hnotZ (hb_sub_Z1 hb)⟩, hnotZ⟩)
      (fun q l y hy =>
        have hnotZ : y ∉ Z1 := fun hZ => Set.disjoint_left.mp
          ((G.child_openCaps_disj_body (e q)).mono (hC2_sub_open (e q) true l) hZ1_sub_body) hy hZ
        ⟨hG_U ⟨Or.inr (hGopen_sub_caps (hC2_sub_Gopen (e q) true l hy)), fun hb => hnotZ (hb_sub_Z1 hb)⟩, hnotZ⟩)
      D0 hD0_tr (fun t q => (hD0_body t).mono_right (hS2_sub_body (e q))) hU_KD
      (fun q l t => (hGcaps_disj_bD t).mono_left (hC2_sub_Gopen (e q) false l))
      (fun q l t => (hGcaps_disj_bD t).mono_left (hC2_sub_Gopen (e q) true l))
  let Δ_idx (x : Idx) : SmoothCap4D (b2 x) := (e.apply_symm_apply x) ▸ Δ_fin (e.symm x)
  have hΔ_fr : ∀ x : Idx, (Δ_idx x).disc.framing = (Δ_fin (e.symm x)).disc.framing := fun x =>
    p1bStep3_cap_transport_framing (K_D := fun _ : Idx => K) (b_D := b2) (e.apply_symm_apply x) (Δ_fin (e.symm x))
  have hΔ_core : ∀ x : Idx, (Δ_idx x).disc.core = (Δ_fin (e.symm x)).disc.core := fun x =>
    ContinuousMap.ext fun u => congrArg (fun f : C(StandardHandle, M) => f (u, ⟨0, mem_closedBall_self zero_le_one⟩)) (hΔ_fr x)
  have hΔ_cm : ∀ x : Idx, discCoreMap4D (Δ_idx x).disc = discCoreMap4D (Δ_fin (e.symm x)).disc := fun x =>
    p1bStep3_cap_transport_coreMap (K_D := fun _ : Idx => K) (b_D := b2) (e.apply_symm_apply x) (Δ_fin (e.symm x))
  have hbody1 : Z1 ∪ (⋃ j : Fin g, Set.range (G.stage.toThickened.basisA j).map) ∪
      (⋃ j : Fin g, Set.range (G.stage.toThickened.basisB j).map) = Z1 :=
    Subset.antisymm (union_subset (union_subset Subset.rfl (iUnion_subset G.stage.toThickened.basisA_subset))
      (iUnion_subset G.stage.toThickened.basisB_subset)) (subset_union_left.trans subset_union_left)
  let G' : SmoothModelGrope4D b 1 :=
    { stage := G.stage
      childA := fun j => Δ_idx (Sum.inl j)
      childB := fun j => Δ_idx (Sum.inr j)
      childA_inter_stage := fun j => inter_eq_left.mpr (G.stage.toThickened.basisA_subset j)
      childB_inter_stage := fun j => inter_eq_left.mpr (G.stage.toThickened.basisB_subset j)
      child_body_pw := by
        rintro (j₁ | j₁) (j₂ | j₂) hne
        · exact p1bStep3_torusBasis_pw_disjoint G.stage (show (j₁, false) ≠ (j₂, false) from fun h => hne (by cases h; rfl))
        · exact p1bStep3_torusBasis_pw_disjoint G.stage (show (j₁, false) ≠ (j₂, true) from by simp)
        · exact p1bStep3_torusBasis_pw_disjoint G.stage (show (j₁, true) ≠ (j₂, false) from by simp)
        · exact p1bStep3_torusBasis_pw_disjoint G.stage (show (j₁, true) ≠ (j₂, true) from fun h => hne (by cases h; rfl))
      child_openCaps_disj_body := by
        rintro (j | j)
        · change Disjoint ((Δ_idx (Sum.inl j)).disc.framing '' _)
            (Z1 ∪ (⋃ l : Fin g, Set.range (G.stage.toThickened.basisA l).map) ∪
              (⋃ l : Fin g, Set.range (G.stage.toThickened.basisB l).map))
          rw [hbody1, hΔ_fr]
          exact Set.disjoint_left.mpr fun _ hy hZ => (hΔ_UZ _ hy).2 hZ
        · change Disjoint ((Δ_idx (Sum.inr j)).disc.framing '' _)
            (Z1 ∪ (⋃ l : Fin g, Set.range (G.stage.toThickened.basisA l).map) ∪
              (⋃ l : Fin g, Set.range (G.stage.toThickened.basisB l).map))
          rw [hbody1, hΔ_fr]
          exact Set.disjoint_left.mpr fun _ hy hZ => (hΔ_UZ _ hy).2 hZ }
  have hG'_body : G'.bodyCarrier = Z1 := hbody1
  have hG'_open : G'.openCapsCarrier ⊆ U_open \ Z1 := by
    refine union_subset (iUnion_subset fun j => ?_) (iUnion_subset fun j => ?_)
    · change (Δ_idx (Sum.inl j)).disc.framing '' _ ⊆ _; rw [hΔ_fr]; exact hΔ_UZ _
    · change (Δ_idx (Sum.inr j)).disc.framing '' _ ⊆ _; rw [hΔ_fr]; exact hΔ_UZ _
  have hG'_caps_eq : G'.capsCarrier = ⋃ q : Fin (Fintype.card Idx), Set.range (Δ_fin q).disc.framing := by
    ext y; constructor
    · rintro (hA | hB)
      · rcases mem_iUnion.mp hA with ⟨j, hj⟩
        change y ∈ Set.range (Δ_idx (Sum.inl j)).disc.framing at hj; rw [hΔ_fr] at hj
        exact mem_iUnion.mpr ⟨_, hj⟩
      · rcases mem_iUnion.mp hB with ⟨j, hj⟩
        change y ∈ Set.range (Δ_idx (Sum.inr j)).disc.framing at hj; rw [hΔ_fr] at hj
        exact mem_iUnion.mpr ⟨_, hj⟩
    · intro hy; rcases mem_iUnion.mp hy with ⟨q, hq⟩
      cases hx : e q with
      | inl j =>
        left; refine mem_iUnion.mpr ⟨j, ?_⟩
        change y ∈ Set.range (Δ_idx (Sum.inl j)).disc.framing
        rw [hΔ_fr, ← hx, e.symm_apply_apply]; exact hq
      | inr j =>
        right; refine mem_iUnion.mpr ⟨j, ?_⟩
        change y ∈ Set.range (Δ_idx (Sum.inr j)).disc.framing
        rw [hΔ_fr, ← hx, e.symm_apply_apply]; exact hq
  have hG'_car_U : G'.carrier \ Set.range b.map ⊆ U_open := by
    rintro y ⟨hcar, hnb⟩
    rcases hcar with hbody | hcaps
    · rw [hG'_body] at hbody
      exact hG_U ⟨Or.inl (hZ1_sub_body hbody), hnb⟩
    · rw [hG'_caps_eq] at hcaps; rcases mem_iUnion.mp hcaps with ⟨q, hq⟩
      rcases hΔ_rng q hq with hUZ | hb2
      · exact hUZ.1
      · have hZ : y ∈ Z1 := by
          cases hx : e q with
          | inl j => rw [hx] at hb2; exact G.stage.toThickened.basisA_subset j hb2
          | inr j => rw [hx] at hb2; exact G.stage.toThickened.basisB_subset j hb2
        exact hG_U ⟨Or.inl (hZ1_sub_body hZ), hnb⟩
  have hUZ_eq : (U_open \ Z1) \ (⋃ q : Fin (Fintype.card Idx), Set.range (Δ_fin q).disc.framing) = U_open \ G'.carrier := by
    rw [← hG'_caps_eq, ← hG'_body]; ext y; simp only [Set.mem_sdiff, mem_union, not_or]; tauto
  refine ⟨G', D', rfl, hG'_body, hG'_open, hG'_car_U,
    fun y hy => by by_cases hb : y ∈ Set.range b.map; exact Or.inr hb; exact Or.inl (hG'_car_U ⟨hy, hb⟩),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hD'_tr⟩
  · rintro (j₁ | j₁) (j₂ | j₂) hne <;> dsimp only [Sum.elim] <;>
      change Disjoint (Set.range (Δ_idx _).disc.framing) (Set.range (Δ_idx _).disc.framing) <;>
      rw [hΔ_fr, hΔ_fr] <;> exact hΔ_pw (e.symm.injective.ne hne)
  · intro j x y hxy hEq
    change (Δ_idx (Sum.inl j)).disc.core x = (Δ_idx (Sum.inl j)).disc.core y at hEq
    rw [hΔ_core] at hEq
    change manifoldTransverseSign4D orient (discCoreMap4D (Δ_idx (Sum.inl j)).disc)
      (discCoreMap4D (Δ_idx (Sum.inl j)).disc) x.1 y.1 ≠ 0
    rw [hΔ_cm]; exact hΔ_sign _ x y hxy hEq
  · intro j
    change {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Δ_idx (Sum.inl j)).disc.core p.1 = (Δ_idx (Sum.inl j)).disc.core p.2}.Finite
    rw [hΔ_core]; exact hΔ_fin (e.symm (Sum.inl j))
  · intro j x y z h1 h2 h3 hEq
    change (Δ_idx (Sum.inl j)).disc.core x = (Δ_idx (Sum.inl j)).disc.core y at hEq
    rw [hΔ_core] at hEq
    change (Δ_idx (Sum.inl j)).disc.core x ≠ (Δ_idx (Sum.inl j)).disc.core z
    rw [hΔ_core]; exact hΔ_nt _ x y z h1 h2 h3 hEq
  · intro j x y hxy hEq
    change (Δ_idx (Sum.inr j)).disc.core x = (Δ_idx (Sum.inr j)).disc.core y at hEq
    rw [hΔ_core] at hEq
    change manifoldTransverseSign4D orient (discCoreMap4D (Δ_idx (Sum.inr j)).disc)
      (discCoreMap4D (Δ_idx (Sum.inr j)).disc) x.1 y.1 ≠ 0
    rw [hΔ_cm]; exact hΔ_sign _ x y hxy hEq
  · intro j
    change {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Δ_idx (Sum.inr j)).disc.core p.1 = (Δ_idx (Sum.inr j)).disc.core p.2}.Finite
    rw [hΔ_core]; exact hΔ_fin (e.symm (Sum.inr j))
  · intro j x y z h1 h2 h3 hEq
    change (Δ_idx (Sum.inr j)).disc.core x = (Δ_idx (Sum.inr j)).disc.core y at hEq
    rw [hΔ_core] at hEq
    change (Δ_idx (Sum.inr j)).disc.core x ≠ (Δ_idx (Sum.inr j)).disc.core z
    rw [hΔ_core]; exact hΔ_nt _ x y z h1 h2 h3 hEq
  · intro t; rw [← hUZ_eq]; exact (hD'_rng t).trans (union_subset_union_left _ (hD0_rng t))
  · intro t; rw [← hUZ_eq]; exact (hD'_open t).trans (union_subset_union_left _ (hD0_open t))
  · intro t
    refine Disjoint.union_right ?_ (by rw [hG'_caps_eq]; exact disjoint_iUnion_right.mpr (hD'_disj t))
    rw [hG'_body]
    exact Disjoint.mono_left (hD'_rng t) (Disjoint.union_left (hD0_Z1 t)
      (Set.disjoint_left.mpr fun _ hy hZ => hy.1.2 hZ))

set_option maxHeartbeats 1200000 in
/-- **Height `3 → 2` Grope Symmetric Contraction with External Multi-Cap Push-Off**:
Contracts all Stage-3 capped surfaces of `G : SmoothModelGrope4D b 3` inside `U_open` while fixing
Stages 1 and 2 identically and pushing external self-transverse caps `D t` completely off the
resulting height-2 grope `G' : SmoothModelGrope4D b 2` (full-framing disjoint from `G'.carrier`!)! -/
theorem p1bStep3_symContract_height3_to_height2_pushOff
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b 3)
    (U_open : Set M) (hU_open : IsOpen U_open) (hU_K : Disjoint U_open K)
    (hG_U : G.carrier \ Set.range b.map ⊆ U_open)
    {m : ℕ} {K_D : Fin m → Set M} {b_D : ∀ t : Fin m, FramedDiskBoundary M (K_D t)}
    (D : ∀ t : Fin m, SmoothCap4D (b_D t))
    (hD_self : ∀ t (x y : ClosedD2), x ≠ y →
      IsManifoldTransverseAt 4 (discCoreMap4D (D t).disc) (discCoreMap4D (D t).disc) x.1 y.1)
    (hD_disj_body : ∀ t, Disjoint (Set.range (D t).disc.core ∪ Set.range (b_D t).map) G.bodyCarrier)
    (hU_KD : ∀ t, Disjoint U_open (K_D t))
    (hGcaps_disj_bD : ∀ t, Disjoint G.openCapsCarrier (Set.range (b_D t).map)) :
    ∃ (G' : SmoothModelGrope4D b 2) (D' : ∀ t : Fin m, SmoothCap4D (b_D t)),
      G'.stage = G.stage ∧
      G'.bodyCarrier ⊆ G.bodyCarrier ∧
      G'.openCapsCarrier ⊆ U_open \ G'.bodyCarrier ∧
      G'.carrier \ Set.range b.map ⊆ U_open ∧
      G'.carrier ⊆ U_open ∪ Set.range b.map ∧
      (∀ t, Set.range (D' t).disc.framing ⊆ Set.range (D t).disc.framing ∪ (U_open \ G'.carrier)) ∧
      (∀ t, (D' t).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        ((D t).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪ (U_open \ G'.carrier)) ∧
      (∀ t, Disjoint (Set.range (D' t).disc.framing) G'.carrier) ∧
      (∀ t (x y : ClosedD2), x ≠ y →
        IsManifoldTransverseAt 4 (discCoreMap4D (D' t).disc) (discCoreMap4D (D' t).disc) x.1 y.1) := by
  classical
  let g1 := G.stage.toThickened.genus
  let Idx1 := Fin g1 ⊕ Fin g1
  let b1 : Idx1 → FramedDiskBoundary M K := Sum.elim G.stage.toThickened.basisA G.stage.toThickened.basisB
  let G1 : ∀ x : Idx1, SmoothModelGrope4D (b1 x) 2 := fun x =>
    match x with | Sum.inl j => G.childA j | Sum.inr j => G.childB j
  let Idx3 := Σ x : Idx1, Fin (G1 x).stage.toThickened.genus ⊕ Fin (G1 x).stage.toThickened.genus
  let e : Fin (Fintype.card Idx3) ≃ Idx3 := (Fintype.equivFin Idx3).symm
  let b3 (p : Idx3) : FramedDiskBoundary M K :=
    Sum.elim (G1 p.1).stage.toThickened.basisA (G1 p.1).stage.toThickened.basisB p.2
  let G3 (p : Idx3) : SmoothModelGrope4D (b3 p) 1 :=
    match p with | ⟨x, Sum.inl l⟩ => (G1 x).childA l | ⟨x, Sum.inr l⟩ => (G1 x).childB l
  have hG1_body_sub : ∀ x : Idx1, SmoothModelGrope4D.bodyCarrier (G1 x) ⊆ G.bodyCarrier := by
    rintro (j | j)
    · exact (subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (G.childA l)) j).trans
        (subset_union_right.trans subset_union_left)
    · exact (subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (G.childB l)) j).trans subset_union_right
  have hS3_sub_G1body : ∀ p : Idx3, (G3 p).stage.toThickened.thickening ⊆ SmoothModelGrope4D.bodyCarrier (G1 p.1) := by
    rintro ⟨x, l | l⟩
    · exact (subset_union_left.trans subset_union_left).trans
        ((subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier ((G1 x).childA r)) l).trans
          (subset_union_right.trans subset_union_left))
    · exact (subset_union_left.trans subset_union_left).trans
        ((subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier ((G1 x).childB r)) l).trans subset_union_right)
  have hS3_sub_body : ∀ p : Idx3, (G3 p).stage.toThickened.thickening ⊆ G.bodyCarrier :=
    fun p => (hS3_sub_G1body p).trans (hG1_body_sub p.1)
  have hS3_pw : Pairwise fun p₁ p₂ : Idx3 =>
      Disjoint (G3 p₁).stage.toThickened.thickening (G3 p₂).stage.toThickened.thickening := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hne
    by_cases hx : x₁ = x₂
    · subst hx
      have hy : y₁ ≠ y₂ := fun h => hne (by subst h; rfl)
      have h1 : (G3 ⟨x₁, y₁⟩).stage.toThickened.thickening ⊆
          Sum.elim (fun l => SmoothModelGrope4D.bodyCarrier ((G1 x₁).childA l))
            (fun l => SmoothModelGrope4D.bodyCarrier ((G1 x₁).childB l)) y₁ := by
        cases y₁ <;> exact subset_union_left.trans subset_union_left
      have h2 : (G3 ⟨x₁, y₂⟩).stage.toThickened.thickening ⊆
          Sum.elim (fun l => SmoothModelGrope4D.bodyCarrier ((G1 x₁).childA l))
            (fun l => SmoothModelGrope4D.bodyCarrier ((G1 x₁).childB l)) y₂ := by
        cases y₂ <;> exact subset_union_left.trans subset_union_left
      exact ((G1 x₁).child_body_pw hy).mono h1 h2
    · have h1 : SmoothModelGrope4D.bodyCarrier (G1 x₁) =
          Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier (G.childA j))
            (fun j => SmoothModelGrope4D.bodyCarrier (G.childB j)) x₁ := by cases x₁ <;> rfl
      have h2 : SmoothModelGrope4D.bodyCarrier (G1 x₂) =
          Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier (G.childA j))
            (fun j => SmoothModelGrope4D.bodyCarrier (G.childB j)) x₂ := by cases x₂ <;> rfl
      exact (G.child_body_pw hx).mono (h1 ▸ hS3_sub_G1body ⟨x₁, y₁⟩) (h2 ▸ hS3_sub_G1body ⟨x₂, y₂⟩)
  have hC3_sub_G1open : ∀ (p : Idx3) (s : Bool) (r : Fin (G3 p).stage.toThickened.genus),
      (if s then ((G3 p).childB r).disc.framing else ((G3 p).childA r).disc.framing) ''
        {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} ⊆
        Sum.elim (fun j => SmoothModelGrope4D.openCapsCarrier (G.childA j))
          (fun j => SmoothModelGrope4D.openCapsCarrier (G.childB j)) p.1 := by
    rintro ⟨x, l | l⟩ s r
    · have hsub : (if s then (((G1 x).childA l).childB r).disc.framing else (((G1 x).childA l).childA r).disc.framing) ''
          {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} ⊆ SmoothModelGrope4D.openCapsCarrier (G1 x) := by
        cases s
        · exact ((subset_iUnion (fun k => (((G1 x).childA l).childA k).disc.framing '' _) r).trans subset_union_left).trans
            ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((G1 x).childA k)) l).trans subset_union_left)
        · exact ((subset_iUnion (fun k => (((G1 x).childA l).childB k).disc.framing '' _) r).trans subset_union_right).trans
            ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((G1 x).childA k)) l).trans subset_union_left)
      cases x <;> exact hsub
    · have hsub : (if s then (((G1 x).childB l).childB r).disc.framing else (((G1 x).childB l).childA r).disc.framing) ''
          {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} ⊆ SmoothModelGrope4D.openCapsCarrier (G1 x) := by
        cases s
        · exact ((subset_iUnion (fun k => (((G1 x).childB l).childA k).disc.framing '' _) r).trans subset_union_left).trans
            ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((G1 x).childB k)) l).trans subset_union_right)
        · exact ((subset_iUnion (fun k => (((G1 x).childB l).childB k).disc.framing '' _) r).trans subset_union_right).trans
            ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((G1 x).childB k)) l).trans subset_union_right)
      cases x <;> exact hsub
  have hC3_sub_Gopen : ∀ (p : Idx3) (s : Bool) (r : Fin (G3 p).stage.toThickened.genus),
      (if s then ((G3 p).childB r).disc.framing else ((G3 p).childA r).disc.framing) ''
        {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} ⊆ G.openCapsCarrier := by
    intro p s r; refine (hC3_sub_G1open p s r).trans ?_
    cases p.1 with
    | inl j => exact (subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier (G.childA k)) j).trans subset_union_left
    | inr j => exact (subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier (G.childB k)) j).trans subset_union_right
  have hGopen_sub_caps : G.openCapsCarrier ⊆ G.capsCarrier := by
    refine union_subset_union (iUnion_mono fun j₁ => ?_) (iUnion_mono fun j₁ => ?_)
    · refine union_subset_union (iUnion_mono fun j₂ => ?_) (iUnion_mono fun j₂ => ?_)
      · exact union_subset_union (iUnion_mono fun r => image_subset_range _ _) (iUnion_mono fun r => image_subset_range _ _)
      · exact union_subset_union (iUnion_mono fun r => image_subset_range _ _) (iUnion_mono fun r => image_subset_range _ _)
    · refine union_subset_union (iUnion_mono fun j₂ => ?_) (iUnion_mono fun j₂ => ?_)
      · exact union_subset_union (iUnion_mono fun r => image_subset_range _ _) (iUnion_mono fun r => image_subset_range _ _)
      · exact union_subset_union (iUnion_mono fun r => image_subset_range _ _) (iUnion_mono fun r => image_subset_range _ _)
  let Z12 : Set M := G.stage.toThickened.thickening ∪
    (⋃ j : Fin g1, (G.childA j).stage.toThickened.thickening) ∪
    (⋃ j : Fin g1, (G.childB j).stage.toThickened.thickening)
  have hZ12_cl : IsClosed Z12 :=
    ((G.stage.toThickened.isCompact_thickening.union
      (isCompact_iUnion fun j : Fin g1 => (G.childA j).stage.toThickened.isCompact_thickening)).union
      (isCompact_iUnion fun j : Fin g1 => (G.childB j).stage.toThickened.isCompact_thickening)).isClosed
  have hZ12_sub_body : Z12 ⊆ G.bodyCarrier :=
    union_subset (union_subset (subset_union_left.trans subset_union_left)
      ((iUnion_mono fun j => subset_union_left.trans subset_union_left).trans (subset_union_right.trans subset_union_left)))
      ((iUnion_mono fun j => subset_union_left.trans subset_union_left).trans subset_union_right)
  have hb_sub_Z12 : Set.range b.map ⊆ Z12 :=
    G.stage.toThickened.bdry_subset.trans (subset_union_left.trans subset_union_left)
  have hS3_inter_Z12 : ∀ p : Idx3, (G3 p).stage.toThickened.thickening ∩ Z12 ⊆ Set.range (b3 p).map := by
    rintro ⟨x, y⟩ z ⟨hz3, hz12⟩
    have hdisj_G1_stage : z ∉ G.stage.toThickened.thickening := by
      intro hzG
      have hmem : z ∈ SmoothModelGrope4D.bodyCarrier (G1 x) ∩ G.stage.toThickened.thickening :=
        ⟨hS3_sub_G1body ⟨x, y⟩ hz3, hzG⟩
      have hb1 : z ∈ Set.range (b1 x).map := by
        cases x with
        | inl j => exact (G.childA_inter_stage j).subset hmem
        | inr j => exact (G.childB_inter_stage j).subset hmem
      have hz2 : z ∈ (G1 x).stage.toThickened.thickening := (G1 x).stage.toThickened.bdry_subset hb1
      have hmem2 : z ∈ (G3 ⟨x, y⟩).stage.toThickened.thickening ∩ (G1 x).stage.toThickened.thickening := ⟨hz3, hz2⟩
      cases y with
      | inl l =>
        have hb3 : z ∈ Set.range ((G1 x).stage.toThickened.basisA l).map :=
          ((inter_subset_inter_left _ (subset_union_left.trans subset_union_left)).trans ((G1 x).childA_inter_stage l).subset) hmem2
        exact Set.disjoint_left.mp (torusMap_disjoint_bdy (G1 x).stage l)
          (((G1 x).stage.basisA_subset_bdry l).trans sdiff_subset hb3) hb1
      | inr l =>
        have hb3 : z ∈ Set.range ((G1 x).stage.toThickened.basisB l).map :=
          ((inter_subset_inter_left _ (subset_union_left.trans subset_union_left)).trans ((G1 x).childB_inter_stage l).subset) hmem2
        exact Set.disjoint_left.mp (torusMap_disjoint_bdy (G1 x).stage l)
          (((G1 x).stage.basisB_subset_bdry l).trans sdiff_subset hb3) hb1
    rcases hz12 with (hzG | hA) | hB
    · exact (hdisj_G1_stage hzG).elim
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      have hxj : x = Sum.inl j := by
        by_contra hne
        have h1 : SmoothModelGrope4D.bodyCarrier (G1 x) =
            Sum.elim (fun r => SmoothModelGrope4D.bodyCarrier (G.childA r))
              (fun r => SmoothModelGrope4D.bodyCarrier (G.childB r)) x := by cases x <;> rfl
        exact Set.disjoint_left.mp (G.child_body_pw hne) (h1 ▸ hS3_sub_G1body ⟨x, y⟩ hz3)
          ((subset_union_left.trans subset_union_left) hj)
      subst hxj
      cases y with
      | inl l => exact (inter_subset_inter_left _ (subset_union_left.trans subset_union_left) |>.trans ((G.childA j).childA_inter_stage l).subset) ⟨hz3, hj⟩
      | inr l => exact (inter_subset_inter_left _ (subset_union_left.trans subset_union_left) |>.trans ((G.childA j).childB_inter_stage l).subset) ⟨hz3, hj⟩
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      have hxj : x = Sum.inr j := by
        by_contra hne
        have h1 : SmoothModelGrope4D.bodyCarrier (G1 x) =
            Sum.elim (fun r => SmoothModelGrope4D.bodyCarrier (G.childA r))
              (fun r => SmoothModelGrope4D.bodyCarrier (G.childB r)) x := by cases x <;> rfl
        exact Set.disjoint_left.mp (G.child_body_pw hne) (h1 ▸ hS3_sub_G1body ⟨x, y⟩ hz3)
          ((subset_union_left.trans subset_union_left) hj)
      subst hxj
      cases y with
      | inl l => exact (inter_subset_inter_left _ (subset_union_left.trans subset_union_left) |>.trans ((G.childB j).childA_inter_stage l).subset) ⟨hz3, hj⟩
      | inr l => exact (inter_subset_inter_left _ (subset_union_left.trans subset_union_left) |>.trans ((G.childB j).childB_inter_stage l).subset) ⟨hz3, hj⟩
  have hD0_ex : ∀ t : Fin m, ∃ D0 : SmoothCap4D (b_D t),
      Set.range D0.disc.framing ⊆ Set.range (D t).disc.framing ∧
      D0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (D t).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      Disjoint (Set.range D0.disc.framing) Z12 ∧
      Disjoint (Set.range D0.disc.core ∪ Set.range (b_D t).map) G.bodyCarrier ∧
      (∀ x y : ClosedD2, x ≠ y →
        IsManifoldTransverseAt 4 (discCoreMap4D D0.disc) (discCoreMap4D D0.disc) x.1 y.1) := fun t => by
    obtain ⟨D0, hD0_Z, hD0_rng, hD0_open, hD0_cm, hD0_core, _⟩ :=
      (D t).exists_thinning_into_open hZ12_cl.isOpen_compl
        (Set.disjoint_left.mp ((hD_disj_body t).mono_right hZ12_sub_body))
    exact ⟨D0, hD0_rng, hD0_open, disjoint_compl_left.mono_left hD0_Z,
      by rw [show Set.range D0.disc.core = Set.range (D t).disc.core by ext y; simp [hD0_core]]; exact hD_disj_body t,
      fun x y hxy => by rw [hD0_cm]; exact hD_self t x y hxy⟩
  choose D0 hD0_rng hD0_open hD0_Z12 hD0_body hD0_tr using hD0_ex
  obtain ⟨Δ_fin, D', hΔ_UZ, hΔ_rng, _, _, _, _, _, hD'_rng, hD'_open, hD'_disj, hD'_tr⟩ :=
    p1bStep3_symContract_seq_pushOff_4d orient (N := Fintype.card Idx3)
      (K := fun _ => K) (b := fun q => b3 (e q)) (S := fun q => (G3 (e q)).stage)
      (C_A := fun q r => (G3 (e q)).childA r) (C_B := fun q r => (G3 (e q)).childB r)
      (fun q₁ q₂ hne => hS3_pw (e.injective.ne hne))
      (fun q r q' => (G.child_openCaps_disj_body (e q).1).mono (hC3_sub_G1open (e q) false r) (hS3_sub_body (e q')))
      (fun q r q' => (G.child_openCaps_disj_body (e q).1).mono (hC3_sub_G1open (e q) true r) (hS3_sub_body (e q')))
      U_open hU_open (fun _ => hU_K) Z12 hZ12_cl
      (fun q y hy => ⟨hG_U ⟨Or.inl (hS3_sub_body (e q) hy.1), fun hb => hy.2 (hS3_inter_Z12 (e q) ⟨hy.1, hb_sub_Z12 hb⟩)⟩,
        fun hZ => hy.2 (hS3_inter_Z12 (e q) ⟨hy.1, hZ⟩)⟩)
      (fun q r y hy =>
        have hnotZ : y ∉ Z12 := fun hZ => Set.disjoint_left.mp
          ((G.child_openCaps_disj_body (e q).1).mono (hC3_sub_G1open (e q) false r) hZ12_sub_body) hy hZ
        ⟨hG_U ⟨Or.inr (hGopen_sub_caps (hC3_sub_Gopen (e q) false r hy)), fun hb => hnotZ (hb_sub_Z12 hb)⟩, hnotZ⟩)
      (fun q r y hy =>
        have hnotZ : y ∉ Z12 := fun hZ => Set.disjoint_left.mp
          ((G.child_openCaps_disj_body (e q).1).mono (hC3_sub_G1open (e q) true r) hZ12_sub_body) hy hZ
        ⟨hG_U ⟨Or.inr (hGopen_sub_caps (hC3_sub_Gopen (e q) true r hy)), fun hb => hnotZ (hb_sub_Z12 hb)⟩, hnotZ⟩)
      D0 hD0_tr (fun t q => (hD0_body t).mono_right (hS3_sub_body (e q))) hU_KD
      (fun q r t => (hGcaps_disj_bD t).mono_left (hC3_sub_Gopen (e q) false r))
      (fun q r t => (hGcaps_disj_bD t).mono_left (hC3_sub_Gopen (e q) true r))
  let Δ_idx (p : Idx3) : SmoothCap4D (b3 p) := (e.apply_symm_apply p) ▸ Δ_fin (e.symm p)
  have hΔ_fr : ∀ p : Idx3, (Δ_idx p).disc.framing = (Δ_fin (e.symm p)).disc.framing := fun p =>
    p1bStep3_cap_transport_framing (K_D := fun _ : Idx3 => K) (b_D := b3) (e.apply_symm_apply p) (Δ_fin (e.symm p))
  have hS1_sub_Z12 : ∀ x : Idx1, (G1 x).stage.toThickened.thickening ⊆ Z12 := by
    rintro (j | j)
    · exact (subset_iUnion (fun k => (G.childA k).stage.toThickened.thickening) j).trans
        (subset_union_right.trans subset_union_left)
    · exact (subset_iUnion (fun k => (G.childB k).stage.toThickened.thickening) j).trans subset_union_right
  have hbody1_eq : ∀ x : Idx1,
      (G1 x).stage.toThickened.thickening ∪
        (⋃ l : Fin (G1 x).stage.toThickened.genus, Set.range ((G1 x).stage.toThickened.basisA l).map) ∪
        (⋃ l : Fin (G1 x).stage.toThickened.genus, Set.range ((G1 x).stage.toThickened.basisB l).map) =
        (G1 x).stage.toThickened.thickening := fun x =>
    Subset.antisymm (union_subset (union_subset Subset.rfl (iUnion_subset (G1 x).stage.toThickened.basisA_subset))
      (iUnion_subset (G1 x).stage.toThickened.basisB_subset)) (subset_union_left.trans subset_union_left)
  let G1' (x : Idx1) : SmoothModelGrope4D (b1 x) 1 :=
    { stage := (G1 x).stage
      childA := fun l => Δ_idx ⟨x, Sum.inl l⟩
      childB := fun l => Δ_idx ⟨x, Sum.inr l⟩
      childA_inter_stage := fun l => inter_eq_left.mpr ((G1 x).stage.toThickened.basisA_subset l)
      childB_inter_stage := fun l => inter_eq_left.mpr ((G1 x).stage.toThickened.basisB_subset l)
      child_body_pw := by
        rintro (l₁ | l₁) (l₂ | l₂) hne
        · exact p1bStep3_torusBasis_pw_disjoint (G1 x).stage (show (l₁, false) ≠ (l₂, false) from fun h => hne (by cases h; rfl))
        · exact p1bStep3_torusBasis_pw_disjoint (G1 x).stage (show (l₁, false) ≠ (l₂, true) from by simp)
        · exact p1bStep3_torusBasis_pw_disjoint (G1 x).stage (show (l₁, true) ≠ (l₂, false) from by simp)
        · exact p1bStep3_torusBasis_pw_disjoint (G1 x).stage (show (l₁, true) ≠ (l₂, true) from fun h => hne (by cases h; rfl))
      child_openCaps_disj_body := by
        rintro (l | l)
        · change Disjoint ((Δ_idx ⟨x, Sum.inl l⟩).disc.framing '' _)
            ((G1 x).stage.toThickened.thickening ∪
              (⋃ r : Fin (G1 x).stage.toThickened.genus, Set.range ((G1 x).stage.toThickened.basisA r).map) ∪
              (⋃ r : Fin (G1 x).stage.toThickened.genus, Set.range ((G1 x).stage.toThickened.basisB r).map))
          rw [hbody1_eq x, hΔ_fr]
          exact Set.disjoint_left.mpr fun _ hy hS => (hΔ_UZ _ hy).2 (hS1_sub_Z12 x hS)
        · change Disjoint ((Δ_idx ⟨x, Sum.inr l⟩).disc.framing '' _)
            ((G1 x).stage.toThickened.thickening ∪
              (⋃ r : Fin (G1 x).stage.toThickened.genus, Set.range ((G1 x).stage.toThickened.basisA r).map) ∪
              (⋃ r : Fin (G1 x).stage.toThickened.genus, Set.range ((G1 x).stage.toThickened.basisB r).map))
          rw [hbody1_eq x, hΔ_fr]
          exact Set.disjoint_left.mpr fun _ hy hS => (hΔ_UZ _ hy).2 (hS1_sub_Z12 x hS) }
  have hG1'_body : ∀ x : Idx1, SmoothModelGrope4D.bodyCarrier (G1' x) = (G1 x).stage.toThickened.thickening :=
    fun x => hbody1_eq x
  have hG'_body_raw : G.stage.toThickened.thickening ∪
      (⋃ j : Fin g1, SmoothModelGrope4D.bodyCarrier (G1' (Sum.inl j))) ∪
      (⋃ j : Fin g1, SmoothModelGrope4D.bodyCarrier (G1' (Sum.inr j))) = Z12 := by
    simp only [hG1'_body]; rfl
  let G' : SmoothModelGrope4D b 2 :=
    { stage := G.stage
      childA := fun j => G1' (Sum.inl j)
      childB := fun j => G1' (Sum.inr j)
      childA_inter_stage := fun j => by
        change SmoothModelGrope4D.bodyCarrier (G1' (Sum.inl j)) ∩ _ = _
        rw [hG1'_body (Sum.inl j)]
        exact Subset.antisymm
          ((inter_subset_inter_left _ (subset_union_left.trans subset_union_left)).trans (G.childA_inter_stage j).subset)
          (subset_inter (G.childA j).stage.toThickened.bdry_subset (G.stage.toThickened.basisA_subset j))
      childB_inter_stage := fun j => by
        change SmoothModelGrope4D.bodyCarrier (G1' (Sum.inr j)) ∩ _ = _
        rw [hG1'_body (Sum.inr j)]
        exact Subset.antisymm
          ((inter_subset_inter_left _ (subset_union_left.trans subset_union_left)).trans (G.childB_inter_stage j).subset)
          (subset_inter (G.childB j).stage.toThickened.bdry_subset (G.stage.toThickened.basisB_subset j))
      child_body_pw := by
        rintro (j₁ | j₁) (j₂ | j₂) hne
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (G1' (Sum.inl j₁))) (SmoothModelGrope4D.bodyCarrier (G1' (Sum.inl j₂)))
          rw [hG1'_body (Sum.inl j₁), hG1'_body (Sum.inl j₂)]
          exact (G.child_body_pw hne).mono (subset_union_left.trans subset_union_left) (subset_union_left.trans subset_union_left)
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (G1' (Sum.inl j₁))) (SmoothModelGrope4D.bodyCarrier (G1' (Sum.inr j₂)))
          rw [hG1'_body (Sum.inl j₁), hG1'_body (Sum.inr j₂)]
          exact (G.child_body_pw hne).mono (subset_union_left.trans subset_union_left) (subset_union_left.trans subset_union_left)
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (G1' (Sum.inr j₁))) (SmoothModelGrope4D.bodyCarrier (G1' (Sum.inl j₂)))
          rw [hG1'_body (Sum.inr j₁), hG1'_body (Sum.inl j₂)]
          exact (G.child_body_pw hne).mono (subset_union_left.trans subset_union_left) (subset_union_left.trans subset_union_left)
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (G1' (Sum.inr j₁))) (SmoothModelGrope4D.bodyCarrier (G1' (Sum.inr j₂)))
          rw [hG1'_body (Sum.inr j₁), hG1'_body (Sum.inr j₂)]
          exact (G.child_body_pw hne).mono (subset_union_left.trans subset_union_left) (subset_union_left.trans subset_union_left)
      child_openCaps_disj_body := by
        rintro (j | j)
        · change Disjoint (SmoothModelGrope4D.openCapsCarrier (G1' (Sum.inl j)))
            (G.stage.toThickened.thickening ∪
              (⋃ r : Fin g1, SmoothModelGrope4D.bodyCarrier (G1' (Sum.inl r))) ∪
              (⋃ r : Fin g1, SmoothModelGrope4D.bodyCarrier (G1' (Sum.inr r))))
          rw [hG'_body_raw]
          refine Disjoint.union_left (disjoint_iUnion_left.mpr fun l => ?_) (disjoint_iUnion_left.mpr fun l => ?_)
          · change Disjoint ((Δ_idx ⟨Sum.inl j, Sum.inl l⟩).disc.framing '' _) _; rw [hΔ_fr]
            exact Set.disjoint_left.mpr fun _ hy hZ => (hΔ_UZ _ hy).2 hZ
          · change Disjoint ((Δ_idx ⟨Sum.inl j, Sum.inr l⟩).disc.framing '' _) _; rw [hΔ_fr]
            exact Set.disjoint_left.mpr fun _ hy hZ => (hΔ_UZ _ hy).2 hZ
        · change Disjoint (SmoothModelGrope4D.openCapsCarrier (G1' (Sum.inr j)))
            (G.stage.toThickened.thickening ∪
              (⋃ r : Fin g1, SmoothModelGrope4D.bodyCarrier (G1' (Sum.inl r))) ∪
              (⋃ r : Fin g1, SmoothModelGrope4D.bodyCarrier (G1' (Sum.inr r))))
          rw [hG'_body_raw]
          refine Disjoint.union_left (disjoint_iUnion_left.mpr fun l => ?_) (disjoint_iUnion_left.mpr fun l => ?_)
          · change Disjoint ((Δ_idx ⟨Sum.inr j, Sum.inl l⟩).disc.framing '' _) _; rw [hΔ_fr]
            exact Set.disjoint_left.mpr fun _ hy hZ => (hΔ_UZ _ hy).2 hZ
          · change Disjoint ((Δ_idx ⟨Sum.inr j, Sum.inr l⟩).disc.framing '' _) _; rw [hΔ_fr]
            exact Set.disjoint_left.mpr fun _ hy hZ => (hΔ_UZ _ hy).2 hZ }
  have hG'_body : G'.bodyCarrier = Z12 := hG'_body_raw
  have hG'_open : G'.openCapsCarrier ⊆ U_open \ Z12 := by
    refine union_subset (iUnion_subset fun j => union_subset (iUnion_subset fun l => ?_) (iUnion_subset fun l => ?_))
      (iUnion_subset fun j => union_subset (iUnion_subset fun l => ?_) (iUnion_subset fun l => ?_))
    · change (Δ_idx ⟨Sum.inl j, Sum.inl l⟩).disc.framing '' _ ⊆ _; rw [hΔ_fr]; exact hΔ_UZ _
    · change (Δ_idx ⟨Sum.inl j, Sum.inr l⟩).disc.framing '' _ ⊆ _; rw [hΔ_fr]; exact hΔ_UZ _
    · change (Δ_idx ⟨Sum.inr j, Sum.inl l⟩).disc.framing '' _ ⊆ _; rw [hΔ_fr]; exact hΔ_UZ _
    · change (Δ_idx ⟨Sum.inr j, Sum.inr l⟩).disc.framing '' _ ⊆ _; rw [hΔ_fr]; exact hΔ_UZ _
  have hG'_caps_eq : G'.capsCarrier = ⋃ q : Fin (Fintype.card Idx3), Set.range (Δ_fin q).disc.framing := by
    ext y; constructor
    · rintro (hA | hB)
      · rcases mem_iUnion.mp hA with ⟨j, hAA | hAB⟩
        · rcases mem_iUnion.mp hAA with ⟨l, hl⟩
          change y ∈ Set.range (Δ_idx ⟨Sum.inl j, Sum.inl l⟩).disc.framing at hl; rw [hΔ_fr] at hl
          exact mem_iUnion.mpr ⟨_, hl⟩
        · rcases mem_iUnion.mp hAB with ⟨l, hl⟩
          change y ∈ Set.range (Δ_idx ⟨Sum.inl j, Sum.inr l⟩).disc.framing at hl; rw [hΔ_fr] at hl
          exact mem_iUnion.mpr ⟨_, hl⟩
      · rcases mem_iUnion.mp hB with ⟨j, hBA | hBB⟩
        · rcases mem_iUnion.mp hBA with ⟨l, hl⟩
          change y ∈ Set.range (Δ_idx ⟨Sum.inr j, Sum.inl l⟩).disc.framing at hl; rw [hΔ_fr] at hl
          exact mem_iUnion.mpr ⟨_, hl⟩
        · rcases mem_iUnion.mp hBB with ⟨l, hl⟩
          change y ∈ Set.range (Δ_idx ⟨Sum.inr j, Sum.inr l⟩).disc.framing at hl; rw [hΔ_fr] at hl
          exact mem_iUnion.mpr ⟨_, hl⟩
    · intro hy; rcases mem_iUnion.mp hy with ⟨q, hq⟩
      rcases hx : e q with ⟨x, y2⟩
      cases x with
      | inl j =>
        left; refine mem_iUnion.mpr ⟨j, ?_⟩
        cases y2 with
        | inl l =>
          left; refine mem_iUnion.mpr ⟨l, ?_⟩
          change y ∈ Set.range (Δ_idx ⟨Sum.inl j, Sum.inl l⟩).disc.framing
          rw [hΔ_fr, ← hx, e.symm_apply_apply]; exact hq
        | inr l =>
          right; refine mem_iUnion.mpr ⟨l, ?_⟩
          change y ∈ Set.range (Δ_idx ⟨Sum.inl j, Sum.inr l⟩).disc.framing
          rw [hΔ_fr, ← hx, e.symm_apply_apply]; exact hq
      | inr j =>
        right; refine mem_iUnion.mpr ⟨j, ?_⟩
        cases y2 with
        | inl l =>
          left; refine mem_iUnion.mpr ⟨l, ?_⟩
          change y ∈ Set.range (Δ_idx ⟨Sum.inr j, Sum.inl l⟩).disc.framing
          rw [hΔ_fr, ← hx, e.symm_apply_apply]; exact hq
        | inr l =>
          right; refine mem_iUnion.mpr ⟨l, ?_⟩
          change y ∈ Set.range (Δ_idx ⟨Sum.inr j, Sum.inr l⟩).disc.framing
          rw [hΔ_fr, ← hx, e.symm_apply_apply]; exact hq
  have hG'_car_U : G'.carrier \ Set.range b.map ⊆ U_open := by
    rintro y ⟨hcar, hnb⟩
    rcases hcar with hbody | hcaps
    · rw [hG'_body] at hbody; exact hG_U ⟨Or.inl (hZ12_sub_body hbody), hnb⟩
    · rw [hG'_caps_eq] at hcaps; rcases mem_iUnion.mp hcaps with ⟨q, hq⟩
      rcases hΔ_rng q hq with hUZ | hb3
      · exact hUZ.1
      · have hZ : y ∈ Z12 := by
          rcases hx : e q with ⟨x, l | l⟩
          · rw [hx] at hb3; exact hS1_sub_Z12 x ((G1 x).stage.toThickened.basisA_subset l hb3)
          · rw [hx] at hb3; exact hS1_sub_Z12 x ((G1 x).stage.toThickened.basisB_subset l hb3)
        exact hG_U ⟨Or.inl (hZ12_sub_body hZ), hnb⟩
  have hUZ_eq : (U_open \ Z12) \ (⋃ q : Fin (Fintype.card Idx3), Set.range (Δ_fin q).disc.framing) = U_open \ G'.carrier := by
    rw [← hG'_caps_eq, ← hG'_body]; ext y; simp only [Set.mem_sdiff, mem_union, not_or]; tauto
  refine ⟨G', D', rfl, hG'_body ▸ hZ12_sub_body, hG'_body ▸ hG'_open, hG'_car_U,
    fun y hy => by by_cases hb : y ∈ Set.range b.map; exact Or.inr hb; exact Or.inl (hG'_car_U ⟨hy, hb⟩),
    fun t => by rw [← hUZ_eq]; exact (hD'_rng t).trans (union_subset_union_left _ (hD0_rng t)),
    fun t => by rw [← hUZ_eq]; exact (hD'_open t).trans (union_subset_union_left _ (hD0_open t)),
    fun t => Disjoint.union_right (by
      rw [hG'_body]; exact Disjoint.mono_left (hD'_rng t)
        (Disjoint.union_left (hD0_Z12 t) (Set.disjoint_left.mpr fun _ hy hZ => hy.1.2 hZ)))
      (by rw [hG'_caps_eq]; exact disjoint_iUnion_right.mpr (hD'_disj t)),
    hD'_tr⟩

end GropeHeightReduction

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_symContract_height2_to_height1_pushOff
#print axioms Poincare4DModern.Core.p1bStep3_symContract_height3_to_height2_pushOff
