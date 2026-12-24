import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1B_Contract75_02_Depth5TreeAndGraft4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_SymSeqContract4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_AsymBalance4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 1B — Stage `7 → 6 → 5` Contraction & Full Target Closure
(`OAI_SwarmP1BDirect_Step1B_Contract75_03_Contract765AndClose4D`)

Unconditionally proves the remaining two 2nd-level sublemmas and **CLOSES** the unique named
Pillar B target `Poincare4DModern.Core.P1BDirectV2Step1Sub2_Contract7To5`:
1. **`p1bStep1B_sub2_stage7SeqContract_proved : P1BStep1B_Sub2_Stage7SeqContract`** —
   contracts all Stage-7 height-1 A-side sub-gropes of `H7.G7 k` sequentially (`7 → 6`) via
   compiled `p1bStep3_symContract_seq_pushOff_4d` (`OAI_SwarmP1BDirect_Step3_SymSeqContract4D`)
   into pairwise full-framing-disjoint, self-transverse, finite-DP, triple-free Stage-6 A-caps.
2. **`p1bStep1B_sub3_stage6BalancedContract_proved : P1BStep1B_Sub3_Stage6BalancedContract`** —
   separates the compact Stage-6 handle packages inside `H7.U k \ p1bStep1B_dualAll D` via
   `exists_pairwise_disjoint_open_nhds_of_compact` and applies compiled
   `asymmetricContractSurfaceStageA_balanced` (`OAI_SwarmSep_AsymBalance4D`) (`6 → 5`) to produce
   pairwise full-framing-disjoint, `body5`-open-clear, generic, triple-free, balanced
   (`discSelfInterSignSum P.orient = 0`) Stage-5 leaf caps.
3. **`swarm_p1b_1B_contract7To5 : Poincare4DModern.Core.P1BDirectV2Step1Sub2_Contract7To5`** —
   unconditional (0 hypotheses) closure of Pillar B named sublemma 1B!

Complete proof; strictly standard Lean foundational axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology
open Poincare4DModern.DiffTop

/-! ## Section 1 — Small Helper for `openCapsCarrier ⊆ capsCarrier` -/

section OpenCapsHelper

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma p1bStep1B_openCapsCarrier_subset_capsCarrier {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h),
      SmoothModelGrope4D.openCapsCarrier G ⊆ SmoothModelGrope4D.capsCarrier G
  | 0, _, _ => image_subset_range _ _
  | _ + 1, _, G =>
      union_subset_union
        (iUnion_mono fun j => p1bStep1B_openCapsCarrier_subset_capsCarrier (G.childA j))
        (iUnion_mono fun j => p1bStep1B_openCapsCarrier_subset_capsCarrier (G.childB j))

private lemma p1bStep1B_cap_core_eq_of_framing_eq {K : Set M} {b₁ b₂ : FramedDiskBoundary M K}
    {C₁ : SmoothCap4D b₁} {C₂ : SmoothCap4D b₂}
    (h : C₁.disc.framing = C₂.disc.framing) (u : ClosedD2) :
    C₁.disc.core u = C₂.disc.core u :=
  congrArg (fun f : C(StandardHandle, M) => f (u, ⟨0, mem_closedBall_self zero_le_one⟩)) h

private lemma p1bStep1B_cap_transport_extMap
    {ι : Type} {K_D : ι → Set M} {b_D : ∀ t : ι, FramedDiskBoundary M (K_D t)}
    {t₁ t₂ : ι} (h : t₁ = t₂) (C : SmoothCap4D (b_D t₁)) :
    (h ▸ C : SmoothCap4D (b_D t₂)).disc.extMap = C.disc.extMap := by
  cases h; rfl

end OpenCapsHelper

/-! ## Section 2 — Unconditional Proof of Sublemma 1B.2 (`7 → 6` Sequential Symmetric Contraction) -/

section Sublemma2Proof

/-- **UNCONDITIONAL**: 2nd-level Sublemma 1B.2 (`P1BStep1B_Sub2_Stage7SeqContract`) via
compiled `p1bStep3_symContract_seq_pushOff_4d`. -/
theorem p1bStep1B_sub2_stage7SeqContract_proved : P1BStep1B_Sub2_Stage7SeqContract := by
  classical
  intro ε M _ _ _ _ r δ_geom K ι P OG D H7 k E
  let H2 (i : Fin E.N) : SmoothModelGrope4D (p1bStep1B_depthBdy 2 5 (H7.G7 k) (E.e i)) 2 :=
    p1bStep1B_depthSubGrope 2 5 (H7.G7 k) (E.e i)
  let S6 (i : Fin E.N) : SmoothModelSurfaceStage4D (p1bStep1B_depthBdy 2 5 (H7.G7 k) (E.e i)) :=
    (H2 i).stage
  let Idx7 := Σ i : Fin E.N, Fin (S6 i).toThickened.genus
  let M7 : ℕ := Fintype.card Idx7
  let e7 : Fin M7 ≃ Idx7 := (Fintype.equivFin Idx7).symm
  let b7 (q : Fin M7) : FramedDiskBoundary M OG.obstacleW :=
    (S6 (e7 q).1).toThickened.basisA (e7 q).2
  let H1 (q : Fin M7) : SmoothModelGrope4D (b7 q) 1 := (H2 (e7 q).1).childA (e7 q).2
  let S7 (q : Fin M7) : SmoothModelSurfaceStage4D (b7 q) := (H1 q).stage
  let C7A (q : Fin M7) (l : Fin (S7 q).toThickened.genus) : SmoothCap4D ((S7 q).toThickened.basisA l) :=
    (H1 q).childA l
  let C7B (q : Fin M7) (l : Fin (S7 q).toThickened.genus) : SmoothCap4D ((S7 q).toThickened.basisB l) :=
    (H1 q).childB l
  have hS7_sub_H1 : ∀ q : Fin M7,
      (S7 q).toThickened.thickening ⊆ SmoothModelGrope4D.bodyCarrier (h := 1) (H1 q) :=
    fun _ => subset_union_left.trans subset_union_left
  have hH1_sub_H2 : ∀ q : Fin M7,
      SmoothModelGrope4D.bodyCarrier (h := 1) (H1 q) ⊆
        SmoothModelGrope4D.bodyCarrier (h := 2) (H2 (e7 q).1) := fun q =>
    (subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (h := 1) ((H2 (e7 q).1).childA l)) (e7 q).2).trans
      (subset_union_right.trans subset_union_left)
  have hS7_sub_H2 : ∀ q : Fin M7,
      (S7 q).toThickened.thickening ⊆ SmoothModelGrope4D.bodyCarrier (h := 2) (H2 (e7 q).1) :=
    fun q => (hS7_sub_H1 q).trans (hH1_sub_H2 q)
  have hS6_sub_H2 : ∀ i : Fin E.N,
      (S6 i).toThickened.thickening ⊆ SmoothModelGrope4D.bodyCarrier (h := 2) (H2 i) :=
    fun _ => subset_union_left.trans subset_union_left
  have hH1_pw : ∀ a₁ a₂ : Idx7, a₁ ≠ a₂ →
      Disjoint
        (SmoothModelGrope4D.bodyCarrier (h := 1) ((H2 a₁.1).childA a₁.2))
        (SmoothModelGrope4D.bodyCarrier (h := 1) ((H2 a₂.1).childA a₂.2)) := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne
    by_cases hi : i₁ = i₂
    · subst hi
      have hj : j₁ ≠ j₂ := fun h => hne (by rw [h])
      exact (H2 i₁).child_body_pw (i := Sum.inl j₁) (j := Sum.inl j₂) (fun h => hj (Sum.inl.inj h))
    · exact (E.sub_body_pw hi).mono
        ((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (h := 1) ((H2 i₁).childA l)) j₁).trans
          (subset_union_right.trans subset_union_left))
        ((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (h := 1) ((H2 i₂).childA l)) j₂).trans
          (subset_union_right.trans subset_union_left))
  have hS7_pw : Pairwise fun q₁ q₂ : Fin M7 =>
      Disjoint (S7 q₁).toThickened.thickening (S7 q₂).toThickened.thickening := fun q₁ q₂ hne =>
    (hH1_pw (e7 q₁) (e7 q₂) (e7.injective.ne hne)).mono (hS7_sub_H1 q₁) (hS7_sub_H1 q₂)
  have hC7A_open_sub : ∀ q l,
      (C7A q l).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        SmoothModelGrope4D.openCapsCarrier (h := 2) (H2 (e7 q).1) := fun q l =>
    ((subset_iUnion (fun r => ((H1 q).childA r).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) l).trans
      subset_union_left).trans
      ((subset_iUnion (fun r => SmoothModelGrope4D.openCapsCarrier (h := 1) ((H2 (e7 q).1).childA r)) (e7 q).2).trans
        subset_union_left)
  have hC7B_open_sub : ∀ q l,
      (C7B q l).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        SmoothModelGrope4D.openCapsCarrier (h := 2) (H2 (e7 q).1) := fun q l =>
    ((subset_iUnion (fun r => ((H1 q).childB r).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) l).trans
      subset_union_right).trans
      ((subset_iUnion (fun r => SmoothModelGrope4D.openCapsCarrier (h := 1) ((H2 (e7 q).1).childA r)) (e7 q).2).trans
        subset_union_left)
  let Z_body : Set M := p1bStep1B_truncBody 2 5 (H7.G7 k) ∪ ⋃ i' : Fin E.N, (S6 i').toThickened.thickening
  let Z_avoid : Set M := p1bStep1B_dualAll D ∪ Z_body
  have hZbody_cl : IsClosed Z_body :=
    E.body5_cpt.isClosed.union
      (isCompact_iUnion fun i' : Fin E.N => step1_isCompact_surfaceThickening (S6 i')).isClosed
  have hZavoid_cl : IsClosed Z_avoid := (p1bStep1B_isClosed_dualAll D).union hZbody_cl
  have hZbody_sub_allBodies : Z_body ⊆
      p1bStep1B_truncBody 2 5 (H7.G7 k) ∪
        ⋃ i' : Fin E.N, SmoothModelGrope4D.bodyCarrier (h := 2) (H2 i') :=
    union_subset_union_right _ (iUnion_mono hS6_sub_H2)
  have hS7_U : ∀ q : Fin M7, (S7 q).toThickened.thickening \ Set.range (b7 q).map ⊆ H7.U k \ Z_avoid := by
    rintro q y ⟨hyS7, hynb⟩
    have hyH1 : y ∈ SmoothModelGrope4D.bodyCarrier (h := 1) (H1 q) := hS7_sub_H1 q hyS7
    have hyH2 : y ∈ SmoothModelGrope4D.bodyCarrier (h := 2) (H2 (e7 q).1) := hH1_sub_H2 q hyH1
    have hyUD : y ∈ H7.U k \ p1bStep1B_dualAll D := E.sub_carrier_sub (e7 q).1 (Or.inl hyH2)
    refine ⟨hyUD.1, ?_⟩
    rintro (hD | (hB5 | hS6all))
    · exact hyUD.2 hD
    · have hyb5 : y ∈ Set.range (p1bStep1B_depthBdy 2 5 (H7.G7 k) (E.e (e7 q).1)).map :=
        E.sub_inter_body5 (e7 q).1 ▸ ⟨hyH2, hB5⟩
      have hyS6 : y ∈ (S6 (e7 q).1).toThickened.thickening := (S6 (e7 q).1).toThickened.bdry_subset hyb5
      exact hynb ((H2 (e7 q).1).childA_inter_stage (e7 q).2 ▸ ⟨hyH1, hyS6⟩)
    · rcases mem_iUnion.mp hS6all with ⟨i', hi'⟩
      by_cases hEq : i' = (e7 q).1
      · subst hEq
        exact hynb ((H2 (e7 q).1).childA_inter_stage (e7 q).2 ▸ ⟨hyH1, hi'⟩)
      · exact Set.disjoint_left.mp (E.sub_body_pw (Ne.symm hEq)) hyH2 (hS6_sub_H2 i' hi')
  have hC7A_U : ∀ q l,
      (C7A q l).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ H7.U k \ Z_avoid := by
    intro q l y hy
    have hyO : y ∈ SmoothModelGrope4D.openCapsCarrier (h := 2) (H2 (e7 q).1) := hC7A_open_sub q l hy
    have hyUD : y ∈ H7.U k \ p1bStep1B_dualAll D :=
      E.sub_carrier_sub (e7 q).1 (Or.inr (p1bStep1B_openCapsCarrier_subset_capsCarrier (H2 (e7 q).1) hyO))
    refine ⟨hyUD.1, ?_⟩
    rintro (hD | hB)
    · exact hyUD.2 hD
    · exact Set.disjoint_left.mp (E.sub_openCaps_disj_body (e7 q).1) hyO (hZbody_sub_allBodies hB)
  have hC7B_U : ∀ q l,
      (C7B q l).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ H7.U k \ Z_avoid := by
    intro q l y hy
    have hyO : y ∈ SmoothModelGrope4D.openCapsCarrier (h := 2) (H2 (e7 q).1) := hC7B_open_sub q l hy
    have hyUD : y ∈ H7.U k \ p1bStep1B_dualAll D :=
      E.sub_carrier_sub (e7 q).1 (Or.inr (p1bStep1B_openCapsCarrier_subset_capsCarrier (H2 (e7 q).1) hyO))
    refine ⟨hyUD.1, ?_⟩
    rintro (hD | hB)
    · exact hyUD.2 hD
    · exact Set.disjoint_left.mp (E.sub_openCaps_disj_body (e7 q).1) hyO (hZbody_sub_allBodies hB)
  obtain ⟨Δ_fin, -, hΔ_open, hΔ_rng, -, hΔ_pw, hΔ_sign, hΔ_fin, hΔ_nt, -, -, -, -⟩ :=
    p1bStep3_symContract_seq_pushOff_4d P.orient S7 C7A C7B hS7_pw
      (fun q l q' => (E.sub_openCaps_disj_body (e7 q).1).mono (hC7A_open_sub q l)
        ((hS7_sub_H2 q').trans ((subset_iUnion (fun i' => SmoothModelGrope4D.bodyCarrier (h := 2) (H2 i')) (e7 q').1).trans
          subset_union_right)))
      (fun q l q' => (E.sub_openCaps_disj_body (e7 q).1).mono (hC7B_open_sub q l)
        ((hS7_sub_H2 q').trans ((subset_iUnion (fun i' => SmoothModelGrope4D.bodyCarrier (h := 2) (H2 i')) (e7 q').1).trans
          subset_union_right)))
      (H7.U k) (H7.U_open k) (fun _ => p1bStep1B_U_disj_obstacleW H7 k)
      Z_avoid hZavoid_cl hS7_U hC7A_U hC7B_U
      (m := 0) (K_D := Fin.elim0) (b_D := fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
      (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
      (fun _ _ t => Fin.elim0 t) (fun _ _ t => Fin.elim0 t)
  let bIdx (a : Idx7) : FramedDiskBoundary M OG.obstacleW := (S6 a.1).toThickened.basisA a.2
  let Δ_idx (a : Idx7) : SmoothCap4D (bIdx a) :=
    (e7.apply_symm_apply a) ▸ Δ_fin (e7.symm a)
  have hΔ_fr : ∀ a : Idx7, (Δ_idx a).disc.framing = (Δ_fin (e7.symm a)).disc.framing := fun a =>
    p1bStep3_cap_transport_framing (K_D := fun _ : Idx7 => OG.obstacleW) (b_D := bIdx)
      (e7.apply_symm_apply a) (Δ_fin (e7.symm a))
  have hΔ_cm : ∀ a : Idx7, discCoreMap4D (Δ_idx a).disc = discCoreMap4D (Δ_fin (e7.symm a)).disc := fun a =>
    p1bStep3_cap_transport_coreMap (K_D := fun _ : Idx7 => OG.obstacleW) (b_D := bIdx)
      (e7.apply_symm_apply a) (Δ_fin (e7.symm a))
  have hΔ_core : ∀ a : Idx7, ∀ u : ClosedD2, (Δ_idx a).disc.core u = (Δ_fin (e7.symm a)).disc.core u :=
    fun a u => p1bStep1B_cap_core_eq_of_framing_eq (hΔ_fr a) u
  refine ⟨{
    Δ7A := fun i j => Δ_idx ⟨i, j⟩
    Δ7A_open_sub := fun i j y hy => by
      rw [hΔ_fr ⟨i, j⟩] at hy
      have h1 := hΔ_open (e7.symm ⟨i, j⟩) hy
      exact ⟨⟨h1.1, fun hD => h1.2 (Or.inl hD)⟩, fun hB => h1.2 (Or.inr hB)⟩
    Δ7A_rng_sub := fun i j y hy => by
      rw [hΔ_fr ⟨i, j⟩] at hy
      rcases hΔ_rng (e7.symm ⟨i, j⟩) hy with hUZ | hb
      · exact ⟨hUZ.1, fun hD => hUZ.2 (Or.inl hD)⟩
      · have hb' : y ∈ Set.range (bIdx ⟨i, j⟩).map := by
          have heq : b7 (e7.symm ⟨i, j⟩) = bIdx ⟨i, j⟩ := congrArg bIdx (e7.apply_symm_apply ⟨i, j⟩)
          rwa [heq] at hb
        exact E.sub_carrier_sub i (Or.inl (hS6_sub_H2 i ((S6 i).toThickened.basisA_subset j hb')))
    Δ7A_pw := fun a b hne => by
      dsimp only
      rw [hΔ_fr a, hΔ_fr b]
      exact hΔ_pw (e7.symm.injective.ne hne)
    Δ7A_sign := fun i j x y hxy hEq => by
      have hEq' := (hΔ_core ⟨i, j⟩ x).symm.trans (hEq.trans (hΔ_core ⟨i, j⟩ y))
      change manifoldTransverseSign4D P.orient (discCoreMap4D (Δ_idx ⟨i, j⟩).disc)
        (discCoreMap4D (Δ_idx ⟨i, j⟩).disc) x.1 y.1 ≠ 0
      rw [hΔ_cm ⟨i, j⟩]
      exact hΔ_sign (e7.symm ⟨i, j⟩) x y hxy hEq'
    Δ7A_fin := fun i j => by
      change {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
        (Δ_idx ⟨i, j⟩).disc.core p.1 = (Δ_idx ⟨i, j⟩).disc.core p.2}.Finite
      have hset : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
            (Δ_idx ⟨i, j⟩).disc.core p.1 = (Δ_idx ⟨i, j⟩).disc.core p.2} =
          {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
            (Δ_fin (e7.symm ⟨i, j⟩)).disc.core p.1 = (Δ_fin (e7.symm ⟨i, j⟩)).disc.core p.2} := by
        ext p; simp only [mem_ofPred_eq, hΔ_core]
      rw [hset]
      exact hΔ_fin (e7.symm ⟨i, j⟩)
    Δ7A_nt := fun i j x y z h1 h2 h3 hEq hEq2 => by
      have hEq' := (hΔ_core ⟨i, j⟩ x).symm.trans (hEq.trans (hΔ_core ⟨i, j⟩ y))
      have hEq2' := (hΔ_core ⟨i, j⟩ x).symm.trans (hEq2.trans (hΔ_core ⟨i, j⟩ z))
      exact hΔ_nt (e7.symm ⟨i, j⟩) x y z h1 h2 h3 hEq' hEq2' }⟩

end Sublemma2Proof

/-! ## Section 3 — Unconditional Proof of Sublemma 1B.3 (`6 → 5` Separation & Balanced Contraction) -/

section Sublemma3Proof

/-- **UNCONDITIONAL**: 2nd-level Sublemma 1B.3 (`P1BStep1B_Sub3_Stage6BalancedContract`) via
`exists_pairwise_disjoint_open_nhds_of_compact` + compiled `asymmetricContractSurfaceStageA_balanced`. -/
theorem p1bStep1B_sub3_stage6BalancedContract_proved : P1BStep1B_Sub3_Stage6BalancedContract := by
  classical
  intro ε M _ _ _ _ r δ_geom K ι P OG D H7 k E S6caps
  let H2 (i : Fin E.N) : SmoothModelGrope4D (p1bStep1B_depthBdy 2 5 (H7.G7 k) (E.e i)) 2 :=
    p1bStep1B_depthSubGrope 2 5 (H7.G7 k) (E.e i)
  let S6 (i : Fin E.N) : SmoothModelSurfaceStage4D (p1bStep1B_depthBdy 2 5 (H7.G7 k) (E.e i)) :=
    (H2 i).stage
  have hS6_sub_H2 : ∀ i : Fin E.N,
      (S6 i).toThickened.thickening ⊆ SmoothModelGrope4D.bodyCarrier (h := 2) (H2 i) :=
    fun _ => subset_union_left.trans subset_union_left
  let K_pkg (i : Fin E.N) : Set M :=
    (S6 i).toThickened.thickening ∪
      ⋃ j : Fin (S6 i).toThickened.genus, Set.range (S6caps.Δ7A i j).disc.framing
  have hKpkg_cpt : ∀ i : Fin E.N, IsCompact (K_pkg i) := fun i =>
    (step1_isCompact_surfaceThickening (S6 i)).union
      (isCompact_iUnion fun j => step1_isCompact_capRange (S6caps.Δ7A i j))
  have hKpkg_sub : ∀ i : Fin E.N, K_pkg i ⊆ H7.U k \ p1bStep1B_dualAll D := fun i =>
    union_subset
      ((hS6_sub_H2 i).trans (subset_union_left.trans (E.sub_carrier_sub i)))
      (iUnion_subset fun j => S6caps.Δ7A_rng_sub i j)
  have hΔ7A_disj_otherS6 : ∀ (i₁ i₂ : Fin E.N), i₁ ≠ i₂ → ∀ j,
      Disjoint (Set.range (S6caps.Δ7A i₁ j).disc.framing) (S6 i₂).toThickened.thickening := by
    intro i₁ i₂ hne j
    refine Disjoint.mono_left (step1_cap_range_subset_open_union_bdy (S6caps.Δ7A i₁ j))
      (Disjoint.union_left ?_ ?_)
    · rw [Set.disjoint_left]; intro y hy hyS
      exact (S6caps.Δ7A_open_sub i₁ j hy).2 (Or.inr (mem_iUnion.mpr ⟨i₂, hyS⟩))
    · exact (E.sub_body_pw hne).mono
        (((S6 i₁).toThickened.basisA_subset j).trans (hS6_sub_H2 i₁))
        (hS6_sub_H2 i₂)
  have hKpkg_pw : Pairwise fun i₁ i₂ : Fin E.N => Disjoint (K_pkg i₁) (K_pkg i₂) := by
    intro i₁ i₂ hne
    refine Disjoint.union_left (Disjoint.union_right ?_ ?_) (Disjoint.union_right ?_ ?_)
    · exact (E.sub_body_pw hne).mono (hS6_sub_H2 i₁) (hS6_sub_H2 i₂)
    · exact disjoint_iUnion_right.mpr fun j₂ => (hΔ7A_disj_otherS6 i₂ i₁ hne.symm j₂).symm
    · exact disjoint_iUnion_left.mpr fun j₁ => hΔ7A_disj_otherS6 i₁ i₂ hne j₁
    · exact disjoint_iUnion_left.mpr fun j₁ => disjoint_iUnion_right.mpr fun j₂ =>
        S6caps.Δ7A_pw (show (⟨i₁, j₁⟩ : Σ i : Fin E.N, Fin (S6 i).toThickened.genus) ≠ ⟨i₂, j₂⟩ from
          fun h => hne (congrArg Sigma.fst h))
  obtain ⟨W_i, hWi_open, hKpkg_W, hWi_sub, hWi_pw⟩ :=
    exists_pairwise_disjoint_open_nhds_of_compact K_pkg (H7.U k \ p1bStep1B_dualAll D)
      ((H7.U_open k).sdiff (p1bStep1B_isClosed_dualAll D)) hKpkg_cpt hKpkg_sub hKpkg_pw
  have hC5_fin_ex : ∀ i : Fin E.N, ∃ C : SmoothCap4D (p1bStep1B_depthBdy 2 5 (H7.G7 k) (E.e i)),
      Set.range C.disc.framing ⊆ W_i i ∧
      Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (p1bStep1B_truncBody 2 5 (H7.G7 k)) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}.Finite ∧
      (∀ u v w : ClosedD2, C.disc.core u = C.disc.core v → C.disc.core u = C.disc.core w →
        u = v ∨ u = w ∨ v = w) ∧
      discSelfInterSignSum P.orient C.disc = 0 := fun i => by
    let V_i : Set M := W_i i \ p1bStep1B_truncBody 2 5 (H7.G7 k)
    have hVi_open : IsOpen V_i := (hWi_open i).sdiff E.body5_cpt.isClosed
    have hVi_tor : ∀ j, (S6 i).torusMap j '' modelPuncturedTorus4D ⊆ V_i := fun j y hy => by
      have hyS6 : y ∈ (S6 i).toThickened.thickening := by
        rw [(S6 i).thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hy⟩)
      refine ⟨hKpkg_W i (Or.inl hyS6), fun hB5 => ?_⟩
      have hyb5 : y ∈ Set.range (p1bStep1B_depthBdy 2 5 (H7.G7 k) (E.e i)).map :=
        E.sub_inter_body5 i ▸ ⟨hS6_sub_H2 i hyS6, hB5⟩
      exact Set.disjoint_left.mp (step1_torus_disjoint_bdy (S6 i) j) hy hyb5
    have hVi_K : Disjoint V_i OG.obstacleW :=
      (p1bStep1B_U_disj_obstacleW H7 k).mono_left (sdiff_subset.trans ((hWi_sub i).trans sdiff_subset))
    obtain ⟨C, -, -, -, hC_rng, hC_open, hC_sign, hC_fin, hC_nt, hC_bal⟩ :=
      asymmetricContractSurfaceStageA_balanced P.orient (S6 i) (S6caps.Δ7A i)
        (fun j => Set.disjoint_left.mpr fun _ hy hyS =>
          (S6caps.Δ7A_open_sub i j hy).2 (Or.inr (mem_iUnion.mpr ⟨i, hyS⟩)))
        (fun j₁ j₂ hne => S6caps.Δ7A_pw
          (show (⟨i, j₁⟩ : Σ r : Fin E.N, Fin (S6 r).toThickened.genus) ≠ ⟨i, j₂⟩ from
            fun h => hne (by cases h; rfl)))
        (S6caps.Δ7A_sign i) (S6caps.Δ7A_fin i) (S6caps.Δ7A_nt i)
        V_i hVi_open hVi_tor hVi_K
    refine ⟨C, ?_, ?_, ?_, hC_fin, ?_, hC_bal⟩
    · exact hC_rng.trans (union_subset (hKpkg_W i) sdiff_subset)
    · refine Disjoint.mono_left hC_open (Disjoint.union_left (Disjoint.union_left ?_ ?_) disjoint_sdiff_left)
      · rw [Set.disjoint_left]; rintro y ⟨hyS6, hynb⟩ hB5
        exact hynb (E.sub_inter_body5 i ▸ ⟨hS6_sub_H2 i hyS6, hB5⟩)
      · exact disjoint_iUnion_left.mpr fun j => Set.disjoint_left.mpr fun _ hy hB5 =>
          (S6caps.Δ7A_open_sub i j hy).2 (Or.inl hB5)
    · intro u hu v hv huv hEq
      have hCoreEq : C.disc.core ⟨u, hu⟩ = C.disc.core ⟨v, hv⟩ := by
        change C.disc.framing (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩) =
          C.disc.framing (⟨v, hv⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [← C.disc.extMap_eq (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
          ← C.disc.extMap_eq (⟨v, hv⟩, ⟨0, mem_closedBall_self zero_le_one⟩)]
        exact hEq
      exact ((manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp
        (hC_sign ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h)) hCoreEq)) hEq
    · intro u v w h1 h2
      by_contra h
      push Not at h
      exact hC_nt u v w h.1 h.2.1 h.2.2 h1 h2
  choose C5_fin hC5_W hC5_open hC5_tr hC5_fin hC5_nt hC5_bal using hC5_fin_ex
  let C5 (idx : P1BStep1B_DepthIdx 2 5 (H7.G7 k)) :
      SmoothCap4D (p1bStep1B_depthBdy 2 5 (H7.G7 k) idx) :=
    (E.e.apply_symm_apply idx) ▸ C5_fin (E.e.symm idx)
  have hC5_fr : ∀ idx, (C5 idx).disc.framing = (C5_fin (E.e.symm idx)).disc.framing := fun idx =>
    p1bStep3_cap_transport_framing
      (K_D := fun _ : P1BStep1B_DepthIdx 2 5 (H7.G7 k) => OG.obstacleW)
      (b_D := p1bStep1B_depthBdy 2 5 (H7.G7 k))
      (E.e.apply_symm_apply idx) (C5_fin (E.e.symm idx))
  have hC5_cm : ∀ idx, discCoreMap4D (C5 idx).disc = discCoreMap4D (C5_fin (E.e.symm idx)).disc := fun idx =>
    p1bStep3_cap_transport_coreMap
      (K_D := fun _ : P1BStep1B_DepthIdx 2 5 (H7.G7 k) => OG.obstacleW)
      (b_D := p1bStep1B_depthBdy 2 5 (H7.G7 k))
      (E.e.apply_symm_apply idx) (C5_fin (E.e.symm idx))
  have hC5_ext : ∀ idx, (C5 idx).disc.extMap = (C5_fin (E.e.symm idx)).disc.extMap := fun idx =>
    p1bStep1B_cap_transport_extMap
      (K_D := fun _ : P1BStep1B_DepthIdx 2 5 (H7.G7 k) => OG.obstacleW)
      (b_D := p1bStep1B_depthBdy 2 5 (H7.G7 k))
      (E.e.apply_symm_apply idx) (C5_fin (E.e.symm idx))
  have hC5_core : ∀ idx (u : ClosedD2), (C5 idx).disc.core u = (C5_fin (E.e.symm idx)).disc.core u :=
    fun idx u => p1bStep1B_cap_core_eq_of_framing_eq (hC5_fr idx) u
  refine ⟨{
    C5 := C5
    C5_rng_sub := fun idx => by
      rw [hC5_fr idx]; exact (hC5_W (E.e.symm idx)).trans (hWi_sub (E.e.symm idx))
    C5_open_disj_body5 := fun idx => by
      rw [hC5_fr idx]; exact hC5_open (E.e.symm idx)
    C5_pw := fun idx₁ idx₂ hne => by
      dsimp only; rw [hC5_fr idx₁, hC5_fr idx₂]
      exact (hWi_pw (E.e.symm.injective.ne hne)).mono (hC5_W (E.e.symm idx₁)) (hC5_W (E.e.symm idx₂))
    C5_self_transverse := fun idx u hu v hv huv => by
      rw [hC5_cm idx]; exact hC5_tr (E.e.symm idx) u hu v hv huv
    C5_self_finite := fun idx => by
      have hset : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
            (C5 idx).disc.core p.1 = (C5 idx).disc.core p.2} =
          {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
            (C5_fin (E.e.symm idx)).disc.core p.1 = (C5_fin (E.e.symm idx)).disc.core p.2} := by
        ext p; simp only [mem_ofPred_eq, hC5_core]
      rw [hset]; exact hC5_fin (E.e.symm idx)
    C5_no_triple := fun idx u v w h1 h2 => by
      rw [hC5_core, hC5_core] at h1 h2
      exact hC5_nt (E.e.symm idx) u v w h1 h2
    C5_balanced := fun idx => by
      unfold discSelfInterSignSum
      rw [hC5_ext idx]; exact hC5_bal (E.e.symm idx) }⟩

end Sublemma3Proof

/-! ## Section 4 — Unconditional Closure of `P1BDirectV2Step1Sub2_Contract7To5` -/

/-- **UNCONDITIONAL CLOSURE OF NAMED PILLAR B SUBLEMMA 1B (`P1BDirectV2Step1Sub2_Contract7To5`)**:
Produces `Nonempty (P1BDirectHeight5GropeFamily D)` from any `P1BDirectHeight7PreData D` with
zero remaining hypotheses, strictly standard axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem swarm_p1b_1B_contract7To5 :
    Poincare4DModern.Core.P1BDirectV2Step1Sub2_Contract7To5 :=
  swarm_p1b_1B_contract7To5_of_sublemmas
    ⟨p1bStep1B_sub1_depth5Extraction_proved,
     p1bStep1B_sub2_stage7SeqContract_proved,
     p1bStep1B_sub3_stage6BalancedContract_proved,
     p1bStep1B_sub4_height5GraftAndClearance_proved⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep1B_sub2_stage7SeqContract_proved
#print axioms Poincare4DModern.Core.p1bStep1B_sub3_stage6BalancedContract_proved
#print axioms Poincare4DModern.Core.swarm_p1b_1B_contract7To5
