import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_P181_04A1B1_ThinLocalL174And1754D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_01_Lemma182Height24D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Prop. 18.1 Engine 04A1B2:
# `thinNormal`-Preserving Height-2 Stage-2 Outlet Balancer (`p1bStep3_uniEng_height2_balance_stage2_outlets`)
(`OAI_SwarmP1BDirect_Step3_UniEng_P181_04A1B2_Height2Stage2Balancer4D`)

Given ANY single height-2 smooth model grope `H₂ : SmoothModelGrope4D b 2` inside an open set
`U_open` whose Stage-2 child surfaces `(H₂.childA j).stage` and `(H₂.childB j).stage` carry
standardized `extBasisModel4D` outer collars, executes the 3-pass `thinNormal`-preserving height
raising chain strictly inside `U_open` (ZERO hop expansion, ZERO collar re-standardization!):
- Pass 1 (`a = 0`): `(1, 1) →17.4 (1, 1)_sep →17.5 (1, 2)`
- `p1bStep3A_swapAB`: `(1, 2) → (2, 1)`
- Pass 2 (`a = 1`): `(2, 1) →17.4 (2, 1)_sep →17.5 (2, 3)`
- `p1bStep3A_swapAB`: `(2, 3) → (3, 2)`
- Truncate B-side (`2 → 1`): `(3, 2) → (3, 1)` (preserving `(childB j).stage` identically)
- Pass 3 (`a = 2`): `(3, 1) →17.4 (3, 1)_sep →17.5 (3, 4)`
- Contract B-side (`4 → 3`): `(3, 4) → (3, 3)` (preserving `(childB j).stage` identically)
- One call to `Close3A_01.p1bStep3_height2_family_balanced_contract` across ALL A-side and B-side
  Stage-2 outlets simultaneously!

Returns `Close3AStageThinOf`-thinned Stage-2 surfaces `S_A_fin j`, `S_B_fin j` together with
**globally pairwise full-framing-disjoint, self-transverse, finite-DP, triple-free, BALANCED
(`discSelfInterSignSum orient = 0`)** smooth caps on EVERY Stage-2 outlet whose open interiors lie
in `U_open \ (H₂.stage.toThickened.thickening ∪ (⋃ j, (S_A_fin j).toThickened.thickening) ∪ (⋃ j, (S_B_fin j).toThickened.thickening))`!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

section Height2Stage2Balancer

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Index type for ALL Stage-2 outlets across all A-side and B-side Stage-2 surfaces of `H₂`. -/
abbrev UniEngStage2OutletIdx {K : Set M} {g : ℕ}
    {bA bB : Fin g → FramedDiskBoundary M K}
    (S_A : ∀ j, SmoothModelSurfaceStage4D (bA j))
    (S_B : ∀ j, SmoothModelSurfaceStage4D (bB j)) : Type :=
  (Σ j : Fin g, Fin (S_A j).toThickened.genus ⊕ Fin (S_A j).toThickened.genus) ⊕
  (Σ j : Fin g, Fin (S_B j).toThickened.genus ⊕ Fin (S_B j).toThickened.genus)

/-- Attaching boundary of a Stage-2 outlet indexed by `UniEngStage2OutletIdx`. -/
def uniEngStage2OutletBdy {K : Set M} {g : ℕ}
    {bA bB : Fin g → FramedDiskBoundary M K}
    (S_A : ∀ j, SmoothModelSurfaceStage4D (bA j))
    (S_B : ∀ j, SmoothModelSurfaceStage4D (bB j))
    (x : UniEngStage2OutletIdx S_A S_B) : FramedDiskBoundary M K :=
  match x with
  | Sum.inl ⟨j, Sum.inl l⟩ => (S_A j).toThickened.basisA l
  | Sum.inl ⟨j, Sum.inr l⟩ => (S_A j).toThickened.basisB l
  | Sum.inr ⟨j, Sum.inl l⟩ => (S_B j).toThickened.basisA l
  | Sum.inr ⟨j, Sum.inr l⟩ => (S_B j).toThickened.basisB l

/-- Stage-equality recast on `SmoothModelAsymGrope4D` keeping `stage = S₀` definitionally. -/
private def SmoothModelAsymGrope4D.withEqStage
    {K : Set M} {b : FramedDiskBoundary M K} {a c : ℕ}
    {S₀ : SmoothModelSurfaceStage4D b}
    (G : SmoothModelAsymGrope4D b a c) (hSt : G.stage = S₀) :
    SmoothModelAsymGrope4D b a c where
  stage := S₀
  childA := G.castChildA hSt
  childB := G.castChildB hSt
  childA_inter_stage := by cases hSt; exact G.childA_inter_stage
  childB_inter_stage := by cases hSt; exact G.childB_inter_stage
  child_body_pw := by cases hSt; exact G.child_body_pw
  child_openCaps_disj_body := by cases hSt; exact G.child_openCaps_disj_body

private lemma SmoothModelAsymGrope4D.withEqStage_bodyCarrier
    {K : Set M} {b : FramedDiskBoundary M K} {a c : ℕ}
    {S₀ : SmoothModelSurfaceStage4D b}
    (G : SmoothModelAsymGrope4D b a c) (hSt : G.stage = S₀) :
    (G.withEqStage hSt).bodyCarrier = G.bodyCarrier := by
  cases hSt; rfl

private lemma SmoothModelAsymGrope4D.withEqStage_capsA
    {K : Set M} {b : FramedDiskBoundary M K} {a c : ℕ}
    {S₀ : SmoothModelSurfaceStage4D b}
    (G : SmoothModelAsymGrope4D b a c) (hSt : G.stage = S₀) :
    (G.withEqStage hSt).capsACarrier = G.capsACarrier := by
  cases hSt; rfl

private lemma SmoothModelAsymGrope4D.withEqStage_capsB
    {K : Set M} {b : FramedDiskBoundary M K} {a c : ℕ}
    {S₀ : SmoothModelSurfaceStage4D b}
    (G : SmoothModelAsymGrope4D b a c) (hSt : G.stage = S₀) :
    (G.withEqStage hSt).capsBCarrier = G.capsBCarrier := by
  cases hSt; rfl

private lemma SmoothModelAsymGrope4D.withEqStage_openCapsA
    {K : Set M} {b : FramedDiskBoundary M K} {a c : ℕ}
    {S₀ : SmoothModelSurfaceStage4D b}
    (G : SmoothModelAsymGrope4D b a c) (hSt : G.stage = S₀) :
    (G.withEqStage hSt).openCapsACarrier = G.openCapsACarrier := by
  cases hSt; rfl

private lemma SmoothModelAsymGrope4D.withEqStage_openCapsB
    {K : Set M} {b : FramedDiskBoundary M K} {a c : ℕ}
    {S₀ : SmoothModelSurfaceStage4D b}
    (G : SmoothModelAsymGrope4D b a c) (hSt : G.stage = S₀) :
    (G.withEqStage hSt).openCapsBCarrier = G.openCapsBCarrier := by
  cases hSt; rfl

private lemma u04B2_collarLinMap_norm_bounds {δ Λ : ℝ}
    (hδ0 : 0 < δ) (hδ8 : δ ≤ 1 / 8) (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2)
    {p : StandardHandle} (hp : 1 - δ / 4 ≤ ‖(p.1 : Euc2)‖) :
    0 < ‖(euc4ToEuc2Prod (collarLinMap Λ (handleToEuc4 p))).1‖ ∧
      ‖(euc4ToEuc2Prod (collarLinMap Λ (handleToEuc4 p))).1‖ < 2 := by
  have hu1 : ‖(p.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
  have hu_pos : 0 < ‖(p.1 : Euc2)‖ := by linarith
  have hr_pos : 0 < 1 - Λ * (1 - ‖(p.1 : Euc2)‖) := by nlinarith
  have hnorm : ‖(euc4ToEuc2Prod (collarLinMap Λ (handleToEuc4 p))).1‖ = 1 - Λ * (1 - ‖(p.1 : Euc2)‖) := by
    unfold collarLinMap handleToEuc4
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs]
    rw [abs_mul, abs_of_pos hr_pos, abs_inv, abs_of_pos hu_pos, mul_assoc, inv_mul_cancel₀ hu_pos.ne', mul_one]
  rw [hnorm]; exact ⟨hr_pos, by nlinarith⟩

/-- Truncates every B-side height-2 child of an asymmetric grope `(a, 2)` down to height 1
strictly inside `U_open`, keeping `G.stage`, `G.childA`, and every `(G.childB j).stage` identical! -/
private theorem u04B2_truncate_asym_B2_to_B1
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ}
    (G : SmoothModelAsymGrope4D b a 2)
    (U_open : Set M) (hU_open : IsOpen U_open) (hU_K : Disjoint U_open K)
    (hBody_U : G.bodyCarrier \ Set.range b.map ⊆ U_open)
    (hCaps_U : G.openCapsACarrier ∪ G.openCapsBCarrier ⊆ U_open) :
    ∃ (G' : SmoothModelAsymGrope4D b a 1) (hSt : G'.stage = G.stage),
      (∀ j, G'.castChildA hSt j = G.childA j) ∧
      (∀ j, (G'.castChildB hSt j).stage = (G.childB j).stage) ∧
      G'.bodyCarrier \ Set.range b.map ⊆ U_open ∧
      G'.openCapsACarrier ∪ G'.openCapsBCarrier ⊆ U_open := by
  classical
  let g := G.stage.toThickened.genus
  let Z_A : Set M := G.stage.toThickened.thickening ∪ ⋃ j : Fin g, SmoothModelGrope4D.bodyCarrier (G.childA j)
  have hZA_cl : IsClosed Z_A :=
    G.stage.toThickened.isCompact_thickening.isClosed.union
      (isClosed_iUnion_of_finite fun j => (SmoothModelGrope4D.isCompact_bodyCarrier (G.childA j)).isClosed)
  have hTr : ∀ j : Fin g,
      ∃ G_B1 : SmoothModelGrope4D (G.stage.toThickened.basisB j) 1,
        G_B1.stage = (G.childB j).stage ∧
        SmoothModelGrope4D.bodyCarrier G_B1 ⊆ SmoothModelGrope4D.bodyCarrier (G.childB j) ∧
        SmoothModelGrope4D.openCapsCarrier G_B1 ⊆ U_open \
          (Z_A ∪ (⋃ j' : Fin g, if j' = j then ∅ else SmoothModelGrope4D.bodyCarrier (G.childB j')) ∪
            SmoothModelGrope4D.bodyCarrier G_B1) := by
    intro j
    let Z_othB : Set M := ⋃ j' : Fin g, if j' = j then ∅ else SmoothModelGrope4D.bodyCarrier (G.childB j')
    have hZothB_cl : IsClosed Z_othB := isClosed_iUnion_of_finite fun j' => by
      split_ifs; exact isClosed_empty; exact (SmoothModelGrope4D.isCompact_bodyCarrier (G.childB j')).isClosed
    let U_j : Set M := U_open \ (Z_A ∪ Z_othB)
    have hUj_open : IsOpen U_j := hU_open.sdiff (hZA_cl.union hZothB_cl)
    have hChildB_Uj : SmoothModelGrope4D.carrier (G.childB j) \ Set.range (G.stage.toThickened.basisB j).map ⊆ U_j := by
      rintro y ⟨hyC, hynb⟩
      rcases hyC with hyB | hyCap
      · have hnotb : y ∉ Set.range b.map := fun hb =>
          hynb ((G.childB_inter_stage j).subset ⟨hyB, G.stage.toThickened.bdry_subset hb⟩)
        refine ⟨hBody_U ⟨Or.inr (mem_iUnion.mpr ⟨j, hyB⟩), hnotb⟩, ?_⟩
        rintro ((hySt | hyA) | hyOth)
        · exact hynb ((G.childB_inter_stage j).subset ⟨hyB, hySt⟩)
        · rcases mem_iUnion.mp hyA with ⟨j', hj'⟩
          exact Set.disjoint_left.mp (G.child_body_pw (show (Sum.inr j : Fin g ⊕ Fin g) ≠ Sum.inl j' from Sum.inr_ne_inl)) hyB hj'
        · rcases mem_iUnion.mp hyOth with ⟨j', hj'⟩
          split_ifs at hj' with hjj
          · exact hj'
          · exact Set.disjoint_left.mp (G.child_body_pw (show (Sum.inr j : Fin g ⊕ Fin g) ≠ Sum.inr j' from fun h => hjj (Sum.inr.inj h).symm)) hyB hj'
      · rcases l17_5_grope_caps_sub_open_union_body (G.childB j) hyCap with hyO | hyB
        · refine ⟨hCaps_U (Or.inr (mem_iUnion.mpr ⟨j, hyO⟩)), ?_⟩
          rintro ((hySt | hyA) | hyOth)
          · exact Set.disjoint_left.mp (G.child_openCaps_disj_body (Sum.inr j)) hyO (Or.inl (Or.inl hySt))
          · exact Set.disjoint_left.mp (G.child_openCaps_disj_body (Sum.inr j)) hyO (Or.inl (Or.inr hyA))
          · rcases mem_iUnion.mp hyOth with ⟨j', hj'⟩
            split_ifs at hj' with hjj
            · exact hj'
            · exact Set.disjoint_left.mp (G.child_openCaps_disj_body (Sum.inr j)) hyO (Or.inr (mem_iUnion.mpr ⟨j', hj'⟩))
        · have hnotb : y ∉ Set.range b.map := fun hb =>
            hynb ((G.childB_inter_stage j).subset ⟨hyB, G.stage.toThickened.bdry_subset hb⟩)
          refine ⟨hBody_U ⟨Or.inr (mem_iUnion.mpr ⟨j, hyB⟩), hnotb⟩, ?_⟩
          rintro ((hySt | hyA) | hyOth)
          · exact hynb ((G.childB_inter_stage j).subset ⟨hyB, hySt⟩)
          · rcases mem_iUnion.mp hyA with ⟨j', hj'⟩
            exact Set.disjoint_left.mp (G.child_body_pw (show (Sum.inr j : Fin g ⊕ Fin g) ≠ Sum.inl j' from Sum.inr_ne_inl)) hyB hj'
          · rcases mem_iUnion.mp hyOth with ⟨j', hj'⟩
            split_ifs at hj' with hjj
            · exact hj'
            · exact Set.disjoint_left.mp (G.child_body_pw (show (Sum.inr j : Fin g ⊕ Fin g) ≠ Sum.inr j' from fun h => hjj (Sum.inr.inj h).symm)) hyB hj'
    obtain ⟨G_B1, _, hGB1_stage, hGB1_body, hGB1_open, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
      p1bStep3_symContract_height2_to_height1_pushOff orient (G.childB j) U_j hUj_open
        (hU_K.mono_left sdiff_subset) hChildB_Uj
        (m := 0) (K_D := fun _ => K) (b_D := Fin.elim0) (fun t => Fin.elim0 t)
        (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
    refine ⟨G_B1, hGB1_stage, ?_, fun y hy => ?_⟩
    · rw [hGB1_body]; exact subset_union_left.trans subset_union_left
    · have h1 := hGB1_open hy
      refine ⟨h1.1.1, ?_⟩
      rintro (hbad | hB1)
      · exact h1.1.2 hbad
      · rw [hGB1_body] at hB1; exact h1.2 hB1
  choose G_B1 hGB1_stage hGB1_body hGB1_open using hTr
  let G' : SmoothModelAsymGrope4D b a 1 :=
    { stage := G.stage
      childA := G.childA
      childB := G_B1
      childA_inter_stage := G.childA_inter_stage
      childB_inter_stage := fun j =>
        Subset.antisymm
          ((inter_subset_inter_left _ (hGB1_body j)).trans (G.childB_inter_stage j).subset)
          (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (G_B1 j)) (G.stage.toThickened.basisB_subset j))
      child_body_pw := by
        rintro (j₁ | j₁) (j₂ | j₂) hne
        · exact G.child_body_pw hne
        · exact (G.child_body_pw hne).mono_right (hGB1_body j₂)
        · exact (G.child_body_pw hne).mono_left (hGB1_body j₁)
        · exact (G.child_body_pw hne).mono (hGB1_body j₁) (hGB1_body j₂)
      child_openCaps_disj_body := by
        rintro (j | j)
        · exact (G.child_openCaps_disj_body (Sum.inl j)).mono_right
            (union_subset_union_right _ (iUnion_mono hGB1_body))
        · refine Set.disjoint_left.mpr fun y hyO hyBody => ?_
          have h1 := hGB1_open j hyO
          rcases hyBody with (hySt | hyA) | hyB
          · exact h1.2 (Or.inl (Or.inl (Or.inl hySt)))
          · exact h1.2 (Or.inl (Or.inl (Or.inr hyA)))
          · rcases mem_iUnion.mp hyB with ⟨j', hj'⟩
            by_cases hjj : j' = j
            · subst hjj; exact h1.2 (Or.inr hj')
            · exact h1.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨j', by simp only [hjj, ↓reduceIte]; exact hGB1_body j' hj'⟩))) }
  refine ⟨G', rfl, fun _ => rfl, hGB1_stage, ?_, ?_⟩
  · rintro y ⟨hyB, hynb⟩
    have hsub : G'.bodyCarrier ⊆ G.bodyCarrier := union_subset_union_right _ (iUnion_mono hGB1_body)
    exact hBody_U ⟨hsub hyB, hynb⟩
  · exact union_subset
      (subset_union_left.trans hCaps_U)
      (iUnion_subset fun j => (hGB1_open j).trans sdiff_subset)

/-- Contracts every B-side height-4 child of an asymmetric grope `(3, 4)` down to height 3
strictly inside `U_open`, keeping `G.stage`, `G.childA`, and every `(G.childB j).stage` identical! -/
private theorem u04B2_contract_asym_34_to_33
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelAsymGrope4D b 3 4)
    (U_open : Set M) (hU_open : IsOpen U_open) (hU_K : Disjoint U_open K)
    (hBody_U : G.bodyCarrier \ Set.range b.map ⊆ U_open)
    (hCaps_U : G.openCapsACarrier ∪ G.openCapsBCarrier ⊆ U_open) :
    ∃ (G' : SmoothModelAsymGrope4D b 3 3) (hSt : G'.stage = G.stage),
      (∀ j, G'.castChildA hSt j = G.childA j) ∧
      (∀ j, (G'.castChildB hSt j).stage = (G.childB j).stage) ∧
      G'.bodyCarrier \ Set.range b.map ⊆ U_open ∧
      G'.openCapsACarrier ∪ G'.openCapsBCarrier ⊆ U_open := by
  classical
  let g := G.stage.toThickened.genus
  let Z_A : Set M := G.stage.toThickened.thickening ∪ ⋃ j : Fin g, SmoothModelGrope4D.bodyCarrier (G.childA j)
  have hZA_cl : IsClosed Z_A :=
    G.stage.toThickened.isCompact_thickening.isClosed.union
      (isClosed_iUnion_of_finite fun j => (SmoothModelGrope4D.isCompact_bodyCarrier (G.childA j)).isClosed)
  have hTr : ∀ j : Fin g,
      ∃ G_B3 : SmoothModelGrope4D (G.stage.toThickened.basisB j) 3,
        G_B3.stage = (G.childB j).stage ∧
        SmoothModelGrope4D.bodyCarrier G_B3 ⊆ SmoothModelGrope4D.bodyCarrier (G.childB j) ∧
        SmoothModelGrope4D.openCapsCarrier G_B3 ⊆ U_open \
          (Z_A ∪ (⋃ j' : Fin g, if j' = j then ∅ else SmoothModelGrope4D.bodyCarrier (G.childB j')) ∪
            SmoothModelGrope4D.bodyCarrier G_B3) := by
    intro j
    let Z_othB : Set M := ⋃ j' : Fin g, if j' = j then ∅ else SmoothModelGrope4D.bodyCarrier (G.childB j')
    have hZothB_cl : IsClosed Z_othB := isClosed_iUnion_of_finite fun j' => by
      split_ifs; exact isClosed_empty; exact (SmoothModelGrope4D.isCompact_bodyCarrier (G.childB j')).isClosed
    let U_j : Set M := U_open \ (Z_A ∪ Z_othB)
    have hUj_open : IsOpen U_j := hU_open.sdiff (hZA_cl.union hZothB_cl)
    have hChildB_Uj : SmoothModelGrope4D.carrier (G.childB j) \ Set.range (G.stage.toThickened.basisB j).map ⊆ U_j := by
      rintro y ⟨hyC, hynb⟩
      rcases hyC with hyB | hyCap
      · have hnotb : y ∉ Set.range b.map := fun hb =>
          hynb ((G.childB_inter_stage j).subset ⟨hyB, G.stage.toThickened.bdry_subset hb⟩)
        refine ⟨hBody_U ⟨Or.inr (mem_iUnion.mpr ⟨j, hyB⟩), hnotb⟩, ?_⟩
        rintro ((hySt | hyA) | hyOth)
        · exact hynb ((G.childB_inter_stage j).subset ⟨hyB, hySt⟩)
        · rcases mem_iUnion.mp hyA with ⟨j', hj'⟩
          exact Set.disjoint_left.mp (G.child_body_pw (show (Sum.inr j : Fin g ⊕ Fin g) ≠ Sum.inl j' from Sum.inr_ne_inl)) hyB hj'
        · rcases mem_iUnion.mp hyOth with ⟨j', hj'⟩
          split_ifs at hj' with hjj
          · exact hj'
          · exact Set.disjoint_left.mp (G.child_body_pw (show (Sum.inr j : Fin g ⊕ Fin g) ≠ Sum.inr j' from fun h => hjj (Sum.inr.inj h).symm)) hyB hj'
      · rcases l17_5_grope_caps_sub_open_union_body (G.childB j) hyCap with hyO | hyB
        · refine ⟨hCaps_U (Or.inr (mem_iUnion.mpr ⟨j, hyO⟩)), ?_⟩
          rintro ((hySt | hyA) | hyOth)
          · exact Set.disjoint_left.mp (G.child_openCaps_disj_body (Sum.inr j)) hyO (Or.inl (Or.inl hySt))
          · exact Set.disjoint_left.mp (G.child_openCaps_disj_body (Sum.inr j)) hyO (Or.inl (Or.inr hyA))
          · rcases mem_iUnion.mp hyOth with ⟨j', hj'⟩
            split_ifs at hj' with hjj
            · exact hj'
            · exact Set.disjoint_left.mp (G.child_openCaps_disj_body (Sum.inr j)) hyO (Or.inr (mem_iUnion.mpr ⟨j', hj'⟩))
        · have hnotb : y ∉ Set.range b.map := fun hb =>
            hynb ((G.childB_inter_stage j).subset ⟨hyB, G.stage.toThickened.bdry_subset hb⟩)
          refine ⟨hBody_U ⟨Or.inr (mem_iUnion.mpr ⟨j, hyB⟩), hnotb⟩, ?_⟩
          rintro ((hySt | hyA) | hyOth)
          · exact hynb ((G.childB_inter_stage j).subset ⟨hyB, hySt⟩)
          · rcases mem_iUnion.mp hyA with ⟨j', hj'⟩
            exact Set.disjoint_left.mp (G.child_body_pw (show (Sum.inr j : Fin g ⊕ Fin g) ≠ Sum.inl j' from Sum.inr_ne_inl)) hyB hj'
          · rcases mem_iUnion.mp hyOth with ⟨j', hj'⟩
            split_ifs at hj' with hjj
            · exact hj'
            · exact Set.disjoint_left.mp (G.child_body_pw (show (Sum.inr j : Fin g ⊕ Fin g) ≠ Sum.inr j' from fun h => hjj (Sum.inr.inj h).symm)) hyB hj'
    obtain ⟨G_B3, hGB3_stage, hGB3_body, hGB3_open, -⟩ :=
      p1bStep3_uniEng_contract_height4_to_height3_local orient (G.childB j) U_j hUj_open
        (hU_K.mono_left sdiff_subset) hChildB_Uj
    exact ⟨G_B3, hGB3_stage, hGB3_body, fun y hy => ⟨(hGB3_open hy).1.1, fun hb => hb.elim (hGB3_open hy).1.2 (hGB3_open hy).2⟩⟩
  choose G_B3 hGB3_stage hGB3_body hGB3_open using hTr
  let G' : SmoothModelAsymGrope4D b 3 3 :=
    { stage := G.stage
      childA := G.childA
      childB := G_B3
      childA_inter_stage := G.childA_inter_stage
      childB_inter_stage := fun j =>
        Subset.antisymm
          ((inter_subset_inter_left _ (hGB3_body j)).trans (G.childB_inter_stage j).subset)
          (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (G_B3 j)) (G.stage.toThickened.basisB_subset j))
      child_body_pw := by
        rintro (j₁ | j₁) (j₂ | j₂) hne
        · exact G.child_body_pw hne
        · exact (G.child_body_pw hne).mono_right (hGB3_body j₂)
        · exact (G.child_body_pw hne).mono_left (hGB3_body j₁)
        · exact (G.child_body_pw hne).mono (hGB3_body j₁) (hGB3_body j₂)
      child_openCaps_disj_body := by
        rintro (j | j)
        · exact (G.child_openCaps_disj_body (Sum.inl j)).mono_right
            (union_subset_union_right _ (iUnion_mono hGB3_body))
        · refine Set.disjoint_left.mpr fun y hyO hyBody => ?_
          have h1 := hGB3_open j hyO
          rcases hyBody with (hySt | hyA) | hyB
          · exact h1.2 (Or.inl (Or.inl (Or.inl hySt)))
          · exact h1.2 (Or.inl (Or.inl (Or.inr hyA)))
          · rcases mem_iUnion.mp hyB with ⟨j', hj'⟩
            by_cases hjj : j' = j
            · subst hjj; exact h1.2 (Or.inr hj')
            · exact h1.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨j', by simp only [hjj, ↓reduceIte]; exact hGB3_body j' hj'⟩))) }
  refine ⟨G', rfl, fun _ => rfl, hGB3_stage, ?_, ?_⟩
  · rintro y ⟨hyB, hynb⟩
    have hsub : G'.bodyCarrier ⊆ G.bodyCarrier := union_subset_union_right _ (iUnion_mono hGB3_body)
    exact hBody_U ⟨hsub hyB, hynb⟩
  · exact union_subset
      (subset_union_left.trans hCaps_U)
      (iUnion_subset fun j => (hGB3_open j).trans sdiff_subset)

/-- Balances ALL Stage-2 outlets of any opaque asymmetric `(3, 3)` grope `G_33` simultaneously
using `Close3A_01.p1bStep3_height2_family_balanced_contract` (opaque parameter prevents `whnf`
unfolding of iterated `p1bStep3A_swapAB` stages!). -/
private theorem u04B2_balance_33_to_caps
    (orient : SmoothOrientation4D M) {K : Set M} {b' : FramedDiskBoundary M K}
    (G_33 : SmoothModelAsymGrope4D b' 3 3)
    (U_open : Set M) (hU_open : IsOpen U_open) (hU_K : Disjoint U_open K)
    (hBody33 : G_33.bodyCarrier \ Set.range b'.map ⊆ U_open)
    (hCaps33 : G_33.openCapsACarrier ∪ G_33.openCapsBCarrier ⊆ U_open) :
    let g := G_33.stage.toThickened.genus
    let S_A_fin : ∀ j : Fin g, SmoothModelSurfaceStage4D (G_33.stage.toThickened.basisA j) :=
      fun j => (G_33.childA j).stage
    let S_B_fin : ∀ j : Fin g, SmoothModelSurfaceStage4D (G_33.stage.toThickened.basisB j) :=
      fun j => (G_33.childB j).stage
    ∃ Δ : ∀ x : UniEngStage2OutletIdx S_A_fin S_B_fin,
        SmoothCap4D (uniEngStage2OutletBdy S_A_fin S_B_fin x),
      (∀ x, (Δ x).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        U_open \ (G_33.stage.toThickened.thickening ∪
          (⋃ j, (S_A_fin j).toThickened.thickening) ∪
          (⋃ j, (S_B_fin j).toThickened.thickening))) ∧
      (∀ x, Set.range (Δ x).disc.framing ⊆
        (U_open \ (G_33.stage.toThickened.thickening ∪
          (⋃ j, (S_A_fin j).toThickened.thickening) ∪
          (⋃ j, (S_B_fin j).toThickened.thickening))) ∪
          Set.range (uniEngStage2OutletBdy S_A_fin S_B_fin x).map) ∧
      Pairwise (fun x₁ x₂ => Disjoint (Set.range (Δ x₁).disc.framing) (Set.range (Δ x₂).disc.framing)) ∧
      (∀ x (u v : ClosedD2), u ≠ v → (Δ x).disc.core u = (Δ x).disc.core v →
        ‖(u : Euc2)‖ < 1 ∧ ‖(v : Euc2)‖ < 1) ∧
      (∀ x (u v : ClosedD2), u ≠ v → (Δ x).disc.core u = (Δ x).disc.core v →
        manifoldTransverseSign4D orient (discCoreMap4D (Δ x).disc) (discCoreMap4D (Δ x).disc) u.1 v.1 ≠ 0) ∧
      (∀ x, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Δ x).disc.core p.1 = (Δ x).disc.core p.2}.Finite) ∧
      (∀ x (u v w : ClosedD2), u ≠ v → u ≠ w → v ≠ w →
        (Δ x).disc.core u = (Δ x).disc.core v → (Δ x).disc.core u ≠ (Δ x).disc.core w) ∧
      (∀ x, discSelfInterSignSum orient (Δ x).disc = 0) := by
  classical
  let g := G_33.stage.toThickened.genus
  let S_A_fin : ∀ j : Fin g, SmoothModelSurfaceStage4D (G_33.stage.toThickened.basisA j) :=
    fun j => (G_33.childA j).stage
  let S_B_fin : ∀ j : Fin g, SmoothModelSurfaceStage4D (G_33.stage.toThickened.basisB j) :=
    fun j => (G_33.childB j).stage
  let Idx := UniEngStage2OutletIdx S_A_fin S_B_fin
  let b_out : Idx → FramedDiskBoundary M K := uniEngStage2OutletBdy S_A_fin S_B_fin
  let G_out2 : ∀ x : Idx, SmoothModelGrope4D (b_out x) 2 := fun x =>
    match x with
    | Sum.inl ⟨j, Sum.inl l⟩ => (G_33.childA j).childA l
    | Sum.inl ⟨j, Sum.inr l⟩ => (G_33.childA j).childB l
    | Sum.inr ⟨j, Sum.inl l⟩ => (G_33.childB j).childA l
    | Sum.inr ⟨j, Sum.inr l⟩ => (G_33.childB j).childB l
  let Z_s12 : Set M := G_33.stage.toThickened.thickening ∪
    (⋃ j : Fin g, (S_A_fin j).toThickened.thickening) ∪
    (⋃ j : Fin g, (S_B_fin j).toThickened.thickening)
  have hZs12_cl : IsClosed Z_s12 :=
    (G_33.stage.toThickened.isCompact_thickening.isClosed.union
      (isClosed_iUnion_of_finite fun j => (S_A_fin j).toThickened.isCompact_thickening.isClosed)).union
      (isClosed_iUnion_of_finite fun j => (S_B_fin j).toThickened.isCompact_thickening.isClosed)
  have hZs12_sub_G33body : Z_s12 ⊆ G_33.bodyCarrier := by
    rintro y ((hyS | hyA) | hyB)
    · exact Or.inl (Or.inl hyS)
    · rcases mem_iUnion.mp hyA with ⟨j, hj⟩
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inl (Or.inl hj)⟩))
    · rcases mem_iUnion.mp hyB with ⟨j, hj⟩
      exact Or.inr (mem_iUnion.mpr ⟨j, Or.inl (Or.inl hj)⟩)
  have hGout_sub_child : ∀ x : Idx,
      (G_out2 x).bodyCarrier ⊆
        match x with
        | Sum.inl ⟨j, _⟩ => SmoothModelGrope4D.bodyCarrier (G_33.childA j)
        | Sum.inr ⟨j, _⟩ => SmoothModelGrope4D.bodyCarrier (G_33.childB j) := by
    rintro (⟨j, l | l⟩ | ⟨j, l | l⟩)
    · exact (subset_iUnion (fun l' => SmoothModelGrope4D.bodyCarrier ((G_33.childA j).childA l')) l).trans
        (subset_union_right.trans subset_union_left)
    · exact (subset_iUnion (fun l' => SmoothModelGrope4D.bodyCarrier ((G_33.childA j).childB l')) l).trans subset_union_right
    · exact (subset_iUnion (fun l' => SmoothModelGrope4D.bodyCarrier ((G_33.childB j).childA l')) l).trans
        (subset_union_right.trans subset_union_left)
    · exact (subset_iUnion (fun l' => SmoothModelGrope4D.bodyCarrier ((G_33.childB j).childB l')) l).trans subset_union_right
  have hGout_body_pw : Pairwise fun x₁ x₂ : Idx => Disjoint (G_out2 x₁).bodyCarrier (G_out2 x₂).bodyCarrier := by
    rintro (⟨j₁, y₁⟩ | ⟨j₁, y₁⟩) (⟨j₂, y₂⟩ | ⟨j₂, y₂⟩) hne
    · by_cases hjj : j₁ = j₂
      · subst hjj
        have hy : y₁ ≠ y₂ := fun h => hne (by subst h; rfl)
        have h := (G_33.childA j₁).child_body_pw hy
        cases y₁ <;> cases y₂ <;> exact h
      · exact (G_33.child_body_pw (show (Sum.inl j₁ : Fin g ⊕ Fin g) ≠ Sum.inl j₂ from fun h => hjj (Sum.inl.inj h))).mono
          (hGout_sub_child _) (hGout_sub_child _)
    · exact (G_33.child_body_pw (show (Sum.inl j₁ : Fin g ⊕ Fin g) ≠ Sum.inr j₂ from Sum.inl_ne_inr)).mono
        (hGout_sub_child _) (hGout_sub_child _)
    · exact (G_33.child_body_pw (show (Sum.inr j₁ : Fin g ⊕ Fin g) ≠ Sum.inl j₂ from Sum.inr_ne_inl)).mono
        (hGout_sub_child _) (hGout_sub_child _)
    · by_cases hjj : j₁ = j₂
      · subst hjj
        have hy : y₁ ≠ y₂ := fun h => hne (by subst h; rfl)
        have h := (G_33.childB j₁).child_body_pw hy
        cases y₁ <;> cases y₂ <;> exact h
      · exact (G_33.child_body_pw (show (Sum.inr j₁ : Fin g ⊕ Fin g) ≠ Sum.inr j₂ from fun h => hjj (Sum.inr.inj h))).mono
          (hGout_sub_child _) (hGout_sub_child _)
  have hGout_open_sub : ∀ x : Idx,
      (G_out2 x).openCapsCarrier ⊆
        match x with
        | Sum.inl ⟨j, _⟩ => SmoothModelGrope4D.openCapsCarrier (G_33.childA j)
        | Sum.inr ⟨j, _⟩ => SmoothModelGrope4D.openCapsCarrier (G_33.childB j) := by
    rintro (⟨j, l | l⟩ | ⟨j, l | l⟩)
    · exact (subset_iUnion (fun l' => SmoothModelGrope4D.openCapsCarrier ((G_33.childA j).childA l')) l).trans subset_union_left
    · exact (subset_iUnion (fun l' => SmoothModelGrope4D.openCapsCarrier ((G_33.childA j).childB l')) l).trans subset_union_right
    · exact (subset_iUnion (fun l' => SmoothModelGrope4D.openCapsCarrier ((G_33.childB j).childA l')) l).trans subset_union_left
    · exact (subset_iUnion (fun l' => SmoothModelGrope4D.openCapsCarrier ((G_33.childB j).childB l')) l).trans subset_union_right
  have hGout_caps_disj_body : ∀ x₁ x₂ : Idx, Disjoint (G_out2 x₁).openCapsCarrier (G_out2 x₂).bodyCarrier := by
    intro x₁ x₂
    have h2 : (G_out2 x₂).bodyCarrier ⊆ G_33.bodyCarrier := by
      rcases x₂ with ⟨j₂, _⟩ | ⟨j₂, _⟩
      · exact (hGout_sub_child _).trans ((subset_iUnion (fun j => SmoothModelGrope4D.bodyCarrier (G_33.childA j)) j₂).trans
          (subset_union_right.trans subset_union_left))
      · exact (hGout_sub_child _).trans ((subset_iUnion (fun j => SmoothModelGrope4D.bodyCarrier (G_33.childB j)) j₂).trans
          subset_union_right)
    rcases x₁ with ⟨j₁, _⟩ | ⟨j₁, _⟩
    · exact (G_33.child_openCaps_disj_body (Sum.inl j₁)).mono (hGout_open_sub _) h2
    · exact (G_33.child_openCaps_disj_body (Sum.inr j₁)).mono (hGout_open_sub _) h2
  have hGout_UZ : ∀ x : Idx, (G_out2 x).carrier \ Set.range (b_out x).map ⊆ U_open \ Z_s12 := by
    intro x y ⟨hyC, hynb⟩
    have hbody_case : y ∈ (G_out2 x).bodyCarrier → y ∈ U_open \ Z_s12 := fun hyB => by
      have hnotZ : y ∉ Z_s12 := by
        rintro ((hyS | hyA) | hyB_s)
        · rcases x with ⟨j, l | l⟩ | ⟨j, l | l⟩
          · have h1 : y ∈ Set.range (G_33.stage.toThickened.basisA j).map :=
              (G_33.childA_inter_stage j).subset ⟨hGout_sub_child (Sum.inl ⟨j, Sum.inl l⟩) hyB, hyS⟩
            exact hynb (((G_33.childA j).childA_inter_stage l).subset ⟨hyB, (S_A_fin j).toThickened.bdry_subset h1⟩)
          · have h1 : y ∈ Set.range (G_33.stage.toThickened.basisA j).map :=
              (G_33.childA_inter_stage j).subset ⟨hGout_sub_child (Sum.inl ⟨j, Sum.inr l⟩) hyB, hyS⟩
            exact hynb (((G_33.childA j).childB_inter_stage l).subset ⟨hyB, (S_A_fin j).toThickened.bdry_subset h1⟩)
          · have h1 : y ∈ Set.range (G_33.stage.toThickened.basisB j).map :=
              (G_33.childB_inter_stage j).subset ⟨hGout_sub_child (Sum.inr ⟨j, Sum.inl l⟩) hyB, hyS⟩
            exact hynb (((G_33.childB j).childA_inter_stage l).subset ⟨hyB, (S_B_fin j).toThickened.bdry_subset h1⟩)
          · have h1 : y ∈ Set.range (G_33.stage.toThickened.basisB j).map :=
              (G_33.childB_inter_stage j).subset ⟨hGout_sub_child (Sum.inr ⟨j, Sum.inr l⟩) hyB, hyS⟩
            exact hynb (((G_33.childB j).childB_inter_stage l).subset ⟨hyB, (S_B_fin j).toThickened.bdry_subset h1⟩)
        · rcases mem_iUnion.mp hyA with ⟨j', hj'⟩
          rcases x with ⟨j, l | l⟩ | ⟨j, l | l⟩
          · by_cases hjj : j = j'
            · subst hjj; exact hynb (((G_33.childA j).childA_inter_stage l).subset ⟨hyB, hj'⟩)
            · exact Set.disjoint_left.mp (G_33.child_body_pw (show (Sum.inl j : Fin g ⊕ Fin g) ≠ Sum.inl j' from fun h => hjj (Sum.inl.inj h)))
                (hGout_sub_child (Sum.inl ⟨j, Sum.inl l⟩) hyB) (Or.inl (Or.inl hj'))
          · by_cases hjj : j = j'
            · subst hjj; exact hynb (((G_33.childA j).childB_inter_stage l).subset ⟨hyB, hj'⟩)
            · exact Set.disjoint_left.mp (G_33.child_body_pw (show (Sum.inl j : Fin g ⊕ Fin g) ≠ Sum.inl j' from fun h => hjj (Sum.inl.inj h)))
                (hGout_sub_child (Sum.inl ⟨j, Sum.inr l⟩) hyB) (Or.inl (Or.inl hj'))
          · exact Set.disjoint_left.mp (G_33.child_body_pw (show (Sum.inr j : Fin g ⊕ Fin g) ≠ Sum.inl j' from Sum.inr_ne_inl))
              (hGout_sub_child (Sum.inr ⟨j, Sum.inl l⟩) hyB) (Or.inl (Or.inl hj'))
          · exact Set.disjoint_left.mp (G_33.child_body_pw (show (Sum.inr j : Fin g ⊕ Fin g) ≠ Sum.inl j' from Sum.inr_ne_inl))
              (hGout_sub_child (Sum.inr ⟨j, Sum.inr l⟩) hyB) (Or.inl (Or.inl hj'))
        · rcases mem_iUnion.mp hyB_s with ⟨j', hj'⟩
          rcases x with ⟨j, l | l⟩ | ⟨j, l | l⟩
          · exact Set.disjoint_left.mp (G_33.child_body_pw (show (Sum.inl j : Fin g ⊕ Fin g) ≠ Sum.inr j' from Sum.inl_ne_inr))
              (hGout_sub_child (Sum.inl ⟨j, Sum.inl l⟩) hyB) (Or.inl (Or.inl hj'))
          · exact Set.disjoint_left.mp (G_33.child_body_pw (show (Sum.inl j : Fin g ⊕ Fin g) ≠ Sum.inr j' from Sum.inl_ne_inr))
              (hGout_sub_child (Sum.inl ⟨j, Sum.inr l⟩) hyB) (Or.inl (Or.inl hj'))
          · by_cases hjj : j = j'
            · subst hjj; exact hynb (((G_33.childB j).childA_inter_stage l).subset ⟨hyB, hj'⟩)
            · exact Set.disjoint_left.mp (G_33.child_body_pw (show (Sum.inr j : Fin g ⊕ Fin g) ≠ Sum.inr j' from fun h => hjj (Sum.inr.inj h)))
                (hGout_sub_child (Sum.inr ⟨j, Sum.inl l⟩) hyB) (Or.inl (Or.inl hj'))
          · by_cases hjj : j = j'
            · subst hjj; exact hynb (((G_33.childB j).childB_inter_stage l).subset ⟨hyB, hj'⟩)
            · exact Set.disjoint_left.mp (G_33.child_body_pw (show (Sum.inr j : Fin g ⊕ Fin g) ≠ Sum.inr j' from fun h => hjj (Sum.inr.inj h)))
                (hGout_sub_child (Sum.inr ⟨j, Sum.inr l⟩) hyB) (Or.inl (Or.inl hj'))
      refine ⟨hBody33 ⟨?_, fun hb => hnotZ (Or.inl (Or.inl (G_33.stage.toThickened.bdry_subset hb)))⟩, hnotZ⟩
      rcases x with ⟨j, l | l⟩ | ⟨j, l | l⟩
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hGout_sub_child (Sum.inl ⟨j, Sum.inl l⟩) hyB⟩))
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hGout_sub_child (Sum.inl ⟨j, Sum.inr l⟩) hyB⟩))
      · exact Or.inr (mem_iUnion.mpr ⟨j, hGout_sub_child (Sum.inr ⟨j, Sum.inl l⟩) hyB⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨j, hGout_sub_child (Sum.inr ⟨j, Sum.inr l⟩) hyB⟩)
    rcases hyC with hyB | hyCap
    · exact hbody_case hyB
    · rcases l17_5_grope_caps_sub_open_union_body (G_out2 x) hyCap with hyO | hyB
      · rcases x with ⟨j, _⟩ | ⟨j, _⟩
        · exact ⟨hCaps33 (Or.inl (mem_iUnion.mpr ⟨j, hGout_open_sub _ hyO⟩)),
            fun hZ => Set.disjoint_left.mp (G_33.child_openCaps_disj_body (Sum.inl j)) (hGout_open_sub _ hyO) (hZs12_sub_G33body hZ)⟩
        · exact ⟨hCaps33 (Or.inr (mem_iUnion.mpr ⟨j, hGout_open_sub _ hyO⟩)),
            fun hZ => Set.disjoint_left.mp (G_33.child_openCaps_disj_body (Sum.inr j)) (hGout_open_sub _ hyO) (hZs12_sub_G33body hZ)⟩
      · exact hbody_case hyB
  obtain ⟨Δ, -, -, -, hΔ_open, hΔ_rng, hΔ_pw, hΔ_tr, hΔ_fin, hΔ_nt, hΔ_bal⟩ :=
    p1bStep3_height2_family_balanced_contract orient G_out2 hGout_body_pw hGout_caps_disj_body
      U_open hU_open hU_K Z_s12 hZs12_cl hGout_UZ
  have hb_sub_Z : ∀ x : Idx, Set.range (b_out x).map ⊆ Z_s12 := by
    rintro (⟨j, l | l⟩ | ⟨j, l | l⟩)
    · exact ((S_A_fin j).toThickened.basisA_subset l).trans
        ((subset_iUnion (fun j' => (S_A_fin j').toThickened.thickening) j).trans (subset_union_right.trans subset_union_left))
    · exact ((S_A_fin j).toThickened.basisB_subset l).trans
        ((subset_iUnion (fun j' => (S_A_fin j').toThickened.thickening) j).trans (subset_union_right.trans subset_union_left))
    · exact ((S_B_fin j).toThickened.basisA_subset l).trans
        ((subset_iUnion (fun j' => (S_B_fin j').toThickened.thickening) j).trans subset_union_right)
    · exact ((S_B_fin j).toThickened.basisB_subset l).trans
        ((subset_iUnion (fun j' => (S_B_fin j').toThickened.thickening) j).trans subset_union_right)
  have hΔ_dp_open : ∀ x (u v : ClosedD2), u ≠ v → (Δ x).disc.core u = (Δ x).disc.core v →
      ‖(u : Euc2)‖ < 1 ∧ ‖(v : Euc2)‖ < 1 := by
    intro x u v huv hEq
    have hcore_open : ∀ w : ClosedD2, ‖(w : Euc2)‖ < 1 → (Δ x).disc.core w ∉ Z_s12 := fun w hw =>
      (hΔ_open x ⟨(w, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hw, rfl⟩).2
    have hcore_bdy : ∀ w : ClosedD2, ‖(w : Euc2)‖ = 1 → (Δ x).disc.core w ∈ Z_s12 := fun w hw => by
      have h1 : (Δ x).disc.core w = (b_out x).map ⟨(w, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hw⟩ :=
        (Δ x).disc.agrees_boundary ⟨(w, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hw⟩
      rw [h1]; exact hb_sub_Z x ⟨_, rfl⟩
    by_cases hu : ‖(u : Euc2)‖ < 1
    · refine ⟨hu, ?_⟩
      by_contra hv; push Not at hv
      have hv1 : ‖(v : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp v.2) hv
      exact hcore_open u hu (hEq ▸ hcore_bdy v hv1)
    · push Not at hu
      have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) hu
      by_cases hv : ‖(v : Euc2)‖ < 1
      · exfalso; exact hcore_open v hv (hEq.symm ▸ hcore_bdy u hu1)
      · push Not at hv
        have hv1 : ‖(v : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp v.2) hv
        exfalso
        have h1 : (b_out x).map ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩ =
            (b_out x).map ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩ := by
          rw [← (Δ x).disc.agrees_boundary, ← (Δ x).disc.agrees_boundary]; exact hEq
        have h2 := (b_out x).isEmbedding.injective h1
        exact huv (congrArg (fun p : attachingRegion => p.1.1) h2)
  exact ⟨Δ, hΔ_open, hΔ_rng, hΔ_pw, hΔ_dp_open, hΔ_tr, hΔ_fin, hΔ_nt, hΔ_bal⟩

set_option maxHeartbeats 3600000 in
/-- **Master `thinNormal`-Preserving Stage-2 Outlet Balancer (`p1bStep3_uniEng_height2_balance_stage2_outlets`)**:
Given any height-2 smooth model grope `H₂ : SmoothModelGrope4D b 2` inside open `U_open` with
standardized `extBasisModel4D` Stage-2 collars, executes the 3-pass `thinNormal`-preserving raise
`(1, 1) → (1, 2) → (2, 1) → (2, 3) → (3, 2) → (3, 1) → (3, 4) → (3, 3)` strictly inside `U_open`
and contracts all Stage-2 height-2 outlet gropes simultaneously into globally pairwise
full-framing-disjoint, self-transverse, finite-DP, triple-free, **BALANCED** caps! -/
theorem p1bStep3_uniEng_height2_balance_stage2_outlets
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (H₂ : SmoothModelGrope4D b 2)
    {δ_A Λ_A δ_B Λ_B : Fin H₂.stage.toThickened.genus → ℝ}
    (hA_bds : ∀ j, 0 < δ_A j ∧ δ_A j ≤ 1 / 8 ∧ 0 < Λ_A j ∧ Λ_A j ≤ 1 / 2)
    (hB_bds : ∀ j, 0 < δ_B j ∧ δ_B j ≤ 1 / 8 ∧ 0 < Λ_B j ∧ Λ_B j ≤ 1 / 2)
    (hGA_col : ∀ j (p : StandardHandle), 1 - δ_A j / 4 ≤ ‖(p.1 : Euc2)‖ →
      (H₂.childA j).stage.baseMap (handleToEuc4 p) =
        H₂.stage.torusMap j (extBasisModel4D false (collarLinMap (Λ_A j) (handleToEuc4 p))))
    (hSB_col : ∀ j (p : StandardHandle), 1 - δ_B j / 4 ≤ ‖(p.1 : Euc2)‖ →
      (H₂.childB j).stage.baseMap (handleToEuc4 p) =
        H₂.stage.torusMap j (extBasisModel4D true (collarLinMap (Λ_B j) (handleToEuc4 p))))
    (U_open : Set M) (hU_open : IsOpen U_open) (hU_K : Disjoint U_open K)
    (hH2_U : H₂.carrier \ Set.range b.map ⊆ U_open) :
    ∃ (ρ_A ρ_B : Fin H₂.stage.toThickened.genus → ℝ)
      (S_A_fin : ∀ j, SmoothModelSurfaceStage4D (H₂.stage.toThickened.basisA j))
      (S_B_fin : ∀ j, SmoothModelSurfaceStage4D (H₂.stage.toThickened.basisB j))
      (Δ : ∀ x : UniEngStage2OutletIdx S_A_fin S_B_fin, SmoothCap4D (uniEngStage2OutletBdy S_A_fin S_B_fin x)),
      (∀ j, 0 < ρ_A j ∧ ρ_A j ≤ 1 / 2 ∧ 0 < ρ_B j ∧ ρ_B j ≤ 1 / 2) ∧
      (∀ j, Close3AStageThinOf (H₂.childA j).stage (S_A_fin j) (ρ_A j)) ∧
      (∀ j, Close3AStageThinOf (H₂.childB j).stage (S_B_fin j) (ρ_B j)) ∧
      (∀ x, (Δ x).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        U_open \ (H₂.stage.toThickened.thickening ∪
          (⋃ j, (S_A_fin j).toThickened.thickening) ∪
          (⋃ j, (S_B_fin j).toThickened.thickening))) ∧
      (∀ x, Set.range (Δ x).disc.framing ⊆
        (U_open \ (H₂.stage.toThickened.thickening ∪
          (⋃ j, (S_A_fin j).toThickened.thickening) ∪
          (⋃ j, (S_B_fin j).toThickened.thickening))) ∪
          Set.range (uniEngStage2OutletBdy S_A_fin S_B_fin x).map) ∧
      Pairwise (fun x₁ x₂ => Disjoint (Set.range (Δ x₁).disc.framing) (Set.range (Δ x₂).disc.framing)) ∧
      (∀ x (u v : ClosedD2), u ≠ v → (Δ x).disc.core u = (Δ x).disc.core v →
        ‖(u : Euc2)‖ < 1 ∧ ‖(v : Euc2)‖ < 1) ∧
      (∀ x (u v : ClosedD2), u ≠ v → (Δ x).disc.core u = (Δ x).disc.core v →
        manifoldTransverseSign4D orient (discCoreMap4D (Δ x).disc) (discCoreMap4D (Δ x).disc) u.1 v.1 ≠ 0) ∧
      (∀ x, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Δ x).disc.core p.1 = (Δ x).disc.core p.2}.Finite) ∧
      (∀ x (u v w : ClosedD2), u ≠ v → u ≠ w → v ≠ w →
        (Δ x).disc.core u = (Δ x).disc.core v → (Δ x).disc.core u ≠ (Δ x).disc.core w) ∧
      (∀ x, discSelfInterSignSum orient (Δ x).disc = 0) := by
  classical
  let g := H₂.stage.toThickened.genus
  let G_0 : SmoothModelAsymGrope4D b 1 1 :=
    { stage := H₂.stage
      childA := H₂.childA
      childB := H₂.childB
      childA_inter_stage := H₂.childA_inter_stage
      childB_inter_stage := H₂.childB_inter_stage
      child_body_pw := H₂.child_body_pw
      child_openCaps_disj_body := H₂.child_openCaps_disj_body }
  have hG0_body : G_0.bodyCarrier \ Set.range b.map ⊆ U_open := fun y ⟨hyB, hynb⟩ => hH2_U ⟨Or.inl hyB, hynb⟩
  have hG0_caps : G_0.openCapsACarrier ∪ G_0.openCapsBCarrier ⊆ U_open := by
    intro y hy
    have hnotb : y ∉ Set.range b.map := fun hb =>
      Set.disjoint_left.mp (step1_grope_openCaps_disj_body H₂) hy (SmoothModelGrope4D.bdry_subset_bodyCarrier H₂ hb)
    exact hH2_U ⟨Or.inr (step1_grope_openCaps_sub_caps H₂ hy), hnotb⟩
  -- Pass 1 (`a = 0`): `(1, 1) → (1, 1)_sep → (1, 2)` on `H₂.stage`!
  obtain ⟨G_0s_raw, hSt0s, δ_A1, ρ_A1, δ_B1, ρ_B1, hBds1, hThinA1, hThinB1, hColA1, hColB1, hBody0s, hCaps0s, hSep0s⟩ :=
    p1bStep3_uniEng_thin_local_l17_4 orient G_0 hA_bds hB_bds hGA_col hSB_col U_open hU_open hU_K hG0_body hG0_caps
  let G_0s : SmoothModelAsymGrope4D b 1 1 := G_0s_raw.withEqStage hSt0s
  obtain ⟨G_12_raw, hSt12, δ_A2, ρ_A2, δ_B2, ρ_B2, hBds2, hThinA2, hThinB2, hColA2, hColB2, hBody12, hCaps12⟩ :=
    p1bStep3_uniEng_thin_local_l17_5 orient G_0s
      (fun j => ⟨(hBds1 j).1, (hBds1 j).2.1, (hA_bds j).2.2.1, (hA_bds j).2.2.2⟩)
      (fun j => ⟨(hBds1 j).2.2.2.2.1, (hBds1 j).2.2.2.2.2.1, (hB_bds j).2.2.1, (hB_bds j).2.2.2⟩)
      hColA1 hColB1 U_open hU_open hU_K
      (by rw [G_0s_raw.withEqStage_bodyCarrier]; exact hBody0s)
      (by rw [G_0s_raw.withEqStage_openCapsA, G_0s_raw.withEqStage_openCapsB]; exact hCaps0s)
      (by rw [G_0s_raw.withEqStage_capsA, G_0s_raw.withEqStage_capsB]; exact hSep0s)
  let G_12 : SmoothModelAsymGrope4D b 1 2 := G_12_raw.withEqStage hSt12
  -- Swap 1: `(1, 2) → (2, 1)` via `p1bStep3A_swapAB` (swaps `A ↔ B` and `extBasisModel4D false ↔ true` verbatim!)
  let G_21 : SmoothModelAsymGrope4D b.p1bStep3A_negV 2 1 := G_12.p1bStep3A_swapAB
  have hColA_21 : ∀ j (p : StandardHandle), 1 - δ_B2 j / 4 ≤ ‖(p.1 : Euc2)‖ →
      (G_21.childA j).stage.baseMap (handleToEuc4 p) =
        G_21.stage.torusMap j (extBasisModel4D false (collarLinMap (Λ_B j) (handleToEuc4 p))) := by
    intro j p hp
    have hb := u04B2_collarLinMap_norm_bounds (hBds2 j).2.2.2.2.1 (hBds2 j).2.2.2.2.2.1 (hB_bds j).2.2.1 (hB_bds j).2.2.2 hp
    change (G_12.childB j).stage.baseMap (handleToEuc4 p) =
      H₂.stage.p1bStep3A_swapAB.torusMap j (extBasisModel4D false (collarLinMap (Λ_B j) (handleToEuc4 p)))
    rw [SmoothModelSurfaceStage4D.p1bStep3A_swapAB_torusMap_extBasis H₂.stage j false hb.1 hb.2]
    exact hColB2 j p hp
  have hColB_21 : ∀ j (p : StandardHandle), 1 - δ_A2 j / 4 ≤ ‖(p.1 : Euc2)‖ →
      (G_21.childB j).stage.baseMap (handleToEuc4 p) =
        G_21.stage.torusMap j (extBasisModel4D true (collarLinMap (Λ_A j) (handleToEuc4 p))) := by
    intro j p hp
    have hb := u04B2_collarLinMap_norm_bounds (hBds2 j).1 (hBds2 j).2.1 (hA_bds j).2.2.1 (hA_bds j).2.2.2 hp
    change (G_12.childA j).stage.baseMap (handleToEuc4 p) =
      H₂.stage.p1bStep3A_swapAB.torusMap j (extBasisModel4D true (collarLinMap (Λ_A j) (handleToEuc4 p)))
    rw [SmoothModelSurfaceStage4D.p1bStep3A_swapAB_torusMap_extBasis H₂.stage j true hb.1 hb.2]
    exact hColA2 j p hp
  have hBody21 : G_21.bodyCarrier \ Set.range b.p1bStep3A_negV.map ⊆ U_open := by
    rw [G_12.p1bStep3A_swapAB_bodyCarrier, G_12_raw.withEqStage_bodyCarrier, b.p1bStep3A_negV_range]; exact hBody12
  have hCaps21 : G_21.openCapsACarrier ∪ G_21.openCapsBCarrier ⊆ U_open := by
    rw [G_12.p1bStep3A_swapAB_openCapsA, G_12.p1bStep3A_swapAB_openCapsB, union_comm,
      G_12_raw.withEqStage_openCapsA, G_12_raw.withEqStage_openCapsB]; exact hCaps12
  -- Pass 2 (`a = 1`): `(2, 1) → (2, 1)_sep → (2, 3)` on `H₂.stage.p1bStep3A_swapAB`!
  obtain ⟨G_21s_raw, hSt21s, δ_B3, ρ_B3, δ_A3, ρ_A3, hBds3, hThinB3, hThinA3, hColB3, hColA3, hBody21s, hCaps21s, hSep21s⟩ :=
    p1bStep3_uniEng_thin_local_l17_4 orient G_21
      (fun j => ⟨(hBds2 j).2.2.2.2.1, (hBds2 j).2.2.2.2.2.1, (hB_bds j).2.2.1, (hB_bds j).2.2.2⟩)
      (fun j => ⟨(hBds2 j).1, (hBds2 j).2.1, (hA_bds j).2.2.1, (hA_bds j).2.2.2⟩)
      hColA_21 hColB_21 U_open hU_open hU_K hBody21 hCaps21
  let G_21s : SmoothModelAsymGrope4D b.p1bStep3A_negV 2 1 := G_21s_raw.withEqStage hSt21s
  obtain ⟨G_23_raw, hSt23, δ_B4, ρ_B4, δ_A4, ρ_A4, hBds4, hThinB4, hThinA4, hColB4, hColA4, hBody23, hCaps23⟩ :=
    p1bStep3_uniEng_thin_local_l17_5 orient G_21s
      (fun j => ⟨(hBds3 j).1, (hBds3 j).2.1, (hB_bds j).2.2.1, (hB_bds j).2.2.2⟩)
      (fun j => ⟨(hBds3 j).2.2.2.2.1, (hBds3 j).2.2.2.2.2.1, (hA_bds j).2.2.1, (hA_bds j).2.2.2⟩)
      hColB3 hColA3 U_open hU_open hU_K
      (by rw [G_21s_raw.withEqStage_bodyCarrier]; exact hBody21s)
      (by rw [G_21s_raw.withEqStage_openCapsA, G_21s_raw.withEqStage_openCapsB]; exact hCaps21s)
      (by rw [G_21s_raw.withEqStage_capsA, G_21s_raw.withEqStage_capsB]; exact hSep21s)
  let G_23 : SmoothModelAsymGrope4D b.p1bStep3A_negV 2 3 := G_23_raw.withEqStage hSt23
  -- Swap 2: `(2, 3) → (3, 2)` via `p1bStep3A_swapAB`, restoring original `basisA`/`basisB` definitionally!
  let G_32 : SmoothModelAsymGrope4D b.p1bStep3A_negV.p1bStep3A_negV 3 2 := G_23.p1bStep3A_swapAB
  have hBody32 : G_32.bodyCarrier \ Set.range b.p1bStep3A_negV.p1bStep3A_negV.map ⊆ U_open := by
    rw [G_23.p1bStep3A_swapAB_bodyCarrier, G_23_raw.withEqStage_bodyCarrier, b.p1bStep3A_negV.p1bStep3A_negV_range]
    exact hBody23
  have hCaps32 : G_32.openCapsACarrier ∪ G_32.openCapsBCarrier ⊆ U_open := by
    rw [G_23.p1bStep3A_swapAB_openCapsA, G_23.p1bStep3A_swapAB_openCapsB, union_comm,
      G_23_raw.withEqStage_openCapsA, G_23_raw.withEqStage_openCapsB]; exact hCaps23
  -- Truncate B-side `(3, 2) → (3, 1)` preserving `(childB j).stage` identically!
  obtain ⟨G_31_raw, hSt31, h31_cA, h31_stB, hBody31, hCaps31⟩ :=
    u04B2_truncate_asym_B2_to_B1 orient G_32 U_open hU_open hU_K hBody32 hCaps32
  let G_31 : SmoothModelAsymGrope4D b.p1bStep3A_negV.p1bStep3A_negV 3 1 := G_31_raw.withEqStage hSt31
  have h31_eqA : ∀ j, G_31.childA j = G_32.childA j := h31_cA
  have h31_eqStB : ∀ j, (G_31.childB j).stage = (G_32.childB j).stage := h31_stB
  have hColA_31 : ∀ j (p : StandardHandle), 1 - δ_A4 j / 4 ≤ ‖(p.1 : Euc2)‖ →
      (G_31.childA j).stage.baseMap (handleToEuc4 p) =
        G_31.stage.torusMap j (extBasisModel4D false (collarLinMap (Λ_A j) (handleToEuc4 p))) := by
    intro j p hp
    have hb := u04B2_collarLinMap_norm_bounds (hBds4 j).2.2.2.2.1 (hBds4 j).2.2.2.2.2.1 (hA_bds j).2.2.1 (hA_bds j).2.2.2 hp
    rw [h31_eqA j]
    change (G_23.childB j).stage.baseMap (handleToEuc4 p) =
      H₂.stage.p1bStep3A_swapAB.p1bStep3A_swapAB.torusMap j (extBasisModel4D false (collarLinMap (Λ_A j) (handleToEuc4 p)))
    rw [SmoothModelSurfaceStage4D.p1bStep3A_swapAB_torusMap_extBasis H₂.stage.p1bStep3A_swapAB j false hb.1 hb.2]
    exact hColA4 j p hp
  have hColB_31 : ∀ j (p : StandardHandle), 1 - δ_B4 j / 4 ≤ ‖(p.1 : Euc2)‖ →
      (G_31.childB j).stage.baseMap (handleToEuc4 p) =
        G_31.stage.torusMap j (extBasisModel4D true (collarLinMap (Λ_B j) (handleToEuc4 p))) := by
    intro j p hp
    have hb := u04B2_collarLinMap_norm_bounds (hBds4 j).1 (hBds4 j).2.1 (hB_bds j).2.2.1 (hB_bds j).2.2.2 hp
    rw [h31_eqStB j]
    change (G_23.childA j).stage.baseMap (handleToEuc4 p) =
      H₂.stage.p1bStep3A_swapAB.p1bStep3A_swapAB.torusMap j (extBasisModel4D true (collarLinMap (Λ_B j) (handleToEuc4 p)))
    rw [SmoothModelSurfaceStage4D.p1bStep3A_swapAB_torusMap_extBasis H₂.stage.p1bStep3A_swapAB j true hb.1 hb.2]
    exact hColB4 j p hp
  -- Pass 3 (`a = 2`): `(3, 1) → (3, 1)_sep → (3, 4)`!
  obtain ⟨G_31s_raw, hSt31s, δ_A5, ρ_A5, δ_B5, ρ_B5, hBds5, hThinA5, hThinB5, hColA5, hColB5, hBody31s, hCaps31s, hSep31s⟩ :=
    p1bStep3_uniEng_thin_local_l17_4 orient G_31
      (fun j => ⟨(hBds4 j).2.2.2.2.1, (hBds4 j).2.2.2.2.2.1, (hA_bds j).2.2.1, (hA_bds j).2.2.2⟩)
      (fun j => ⟨(hBds4 j).1, (hBds4 j).2.1, (hB_bds j).2.2.1, (hB_bds j).2.2.2⟩)
      hColA_31 hColB_31 U_open hU_open hU_K
      (by rw [G_31_raw.withEqStage_bodyCarrier]; exact hBody31)
      (by rw [G_31_raw.withEqStage_openCapsA, G_31_raw.withEqStage_openCapsB]; exact hCaps31)
  let G_31s : SmoothModelAsymGrope4D b.p1bStep3A_negV.p1bStep3A_negV 3 1 := G_31s_raw.withEqStage hSt31s
  obtain ⟨G_34_raw, hSt34, _, ρ_A6, _, ρ_B6, hBds6, hThinA6, hThinB6, -, -, hBody34, hCaps34⟩ :=
    p1bStep3_uniEng_thin_local_l17_5 orient G_31s
      (fun j => ⟨(hBds5 j).1, (hBds5 j).2.1, (hA_bds j).2.2.1, (hA_bds j).2.2.2⟩)
      (fun j => ⟨(hBds5 j).2.2.2.2.1, (hBds5 j).2.2.2.2.2.1, (hB_bds j).2.2.1, (hB_bds j).2.2.2⟩)
      hColA5 hColB5 U_open hU_open hU_K
      (by rw [G_31s_raw.withEqStage_bodyCarrier]; exact hBody31s)
      (by rw [G_31s_raw.withEqStage_openCapsA, G_31s_raw.withEqStage_openCapsB]; exact hCaps31s)
      (by rw [G_31s_raw.withEqStage_capsA, G_31s_raw.withEqStage_capsB]; exact hSep31s)
  let G_34 : SmoothModelAsymGrope4D b.p1bStep3A_negV.p1bStep3A_negV 3 4 := G_34_raw.withEqStage hSt34
  -- Contract B-side `(3, 4) → (3, 3)` preserving `(childB j).stage` identically!
  obtain ⟨G_33_raw, hSt33, h33_cA, h33_stB, hBody33, hCaps33⟩ :=
    u04B2_contract_asym_34_to_33 orient G_34 U_open hU_open hU_K
      (by rw [G_34_raw.withEqStage_bodyCarrier]; exact hBody34)
      (by rw [G_34_raw.withEqStage_openCapsA, G_34_raw.withEqStage_openCapsB]; exact hCaps34)
  let G_33 : SmoothModelAsymGrope4D b.p1bStep3A_negV.p1bStep3A_negV 3 3 := G_33_raw.withEqStage hSt33
  have h33_eqA : ∀ j, G_33.childA j = G_34.childA j := h33_cA
  have h33_eqStB : ∀ j, (G_33.childB j).stage = (G_34.childB j).stage := h33_stB
  have hBody33' : G_33.bodyCarrier \ Set.range b.p1bStep3A_negV.p1bStep3A_negV.map ⊆ U_open := by
    rw [G_33_raw.withEqStage_bodyCarrier]; exact hBody33
  have hCaps33' : G_33.openCapsACarrier ∪ G_33.openCapsBCarrier ⊆ U_open := by
    rw [G_33_raw.withEqStage_openCapsA, G_33_raw.withEqStage_openCapsB]; exact hCaps33
  -- Assemble cumulative `Close3AStageThinOf` from `(H₂.child{A,B} j).stage` to `S_{A,B}_fin j`!
  let S_A_fin : ∀ j : Fin g, SmoothModelSurfaceStage4D (H₂.stage.toThickened.basisA j) :=
    fun j => (G_33.childA j).stage
  let S_B_fin : ∀ j : Fin g, SmoothModelSurfaceStage4D (H₂.stage.toThickened.basisB j) :=
    fun j => (G_33.childB j).stage
  let ρ_A : Fin g → ℝ := fun j => (((((ρ_A1 j * ρ_A2 j) * ρ_A3 j) * ρ_A4 j) * ρ_A5 j) * ρ_A6 j)
  let ρ_B : Fin g → ℝ := fun j => (((((ρ_B1 j * ρ_B2 j) * ρ_B3 j) * ρ_B4 j) * ρ_B5 j) * ρ_B6 j)
  have hρ_bds : ∀ j : Fin g, 0 < ρ_A j ∧ ρ_A j ≤ 1 / 2 ∧ 0 < ρ_B j ∧ ρ_B j ≤ 1 / 2 := fun j => by
    have ha1 := (hBds1 j).2.2.1; have ha1' := (hBds1 j).2.2.2.1
    have hb1 := (hBds1 j).2.2.2.2.2.2.1; have hb1' := (hBds1 j).2.2.2.2.2.2.2
    have ha2 := (hBds2 j).2.2.1; have ha2' := (hBds2 j).2.2.2.1
    have hb2 := (hBds2 j).2.2.2.2.2.2.1; have hb2' := (hBds2 j).2.2.2.2.2.2.2
    have hb3 := (hBds3 j).2.2.1; have hb3' := (hBds3 j).2.2.2.1
    have ha3 := (hBds3 j).2.2.2.2.2.2.1; have ha3' := (hBds3 j).2.2.2.2.2.2.2
    have hb4 := (hBds4 j).2.2.1; have hb4' := (hBds4 j).2.2.2.1
    have ha4 := (hBds4 j).2.2.2.2.2.2.1; have ha4' := (hBds4 j).2.2.2.2.2.2.2
    have ha5 := (hBds5 j).2.2.1; have ha5' := (hBds5 j).2.2.2.1
    have hb5 := (hBds5 j).2.2.2.2.2.2.1; have hb5' := (hBds5 j).2.2.2.2.2.2.2
    have ha6 := (hBds6 j).2.2.1; have ha6' := (hBds6 j).2.2.2.1
    have hb6 := (hBds6 j).2.2.2.2.2.2.1; have hb6' := (hBds6 j).2.2.2.2.2.2.2
    have hmul6 : ∀ {a₁ a₂ a₃ a₄ a₅ a₆ : ℝ},
        0 < a₁ → a₁ ≤ 1 / 2 → 0 < a₂ → a₂ ≤ 1 / 2 → 0 < a₃ → a₃ ≤ 1 / 2 →
        0 < a₄ → a₄ ≤ 1 / 2 → 0 < a₅ → a₅ ≤ 1 / 2 → 0 < a₆ → a₆ ≤ 1 / 2 →
        (((((a₁ * a₂) * a₃) * a₄) * a₅) * a₆) ≤ 1 / 2 := fun {a₁ a₂ a₃ a₄ a₅ a₆} h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6' => by
      have p12 : a₁ * a₂ ≤ 1 / 2 := by nlinarith only [h1, h1', h2, h2']
      have p13 : (a₁ * a₂) * a₃ ≤ 1 / 2 := by nlinarith only [mul_pos h1 h2, p12, h3, h3']
      have p14 : ((a₁ * a₂) * a₃) * a₄ ≤ 1 / 2 := by nlinarith only [mul_pos (mul_pos h1 h2) h3, p13, h4, h4']
      have p15 : (((a₁ * a₂) * a₃) * a₄) * a₅ ≤ 1 / 2 := by nlinarith only [mul_pos (mul_pos (mul_pos h1 h2) h3) h4, p14, h5, h5']
      nlinarith only [mul_pos (mul_pos (mul_pos (mul_pos h1 h2) h3) h4) h5, p15, h6, h6']
    refine ⟨by dsimp [ρ_A]; positivity, hmul6 ha1 ha1' ha2 ha2' ha3 ha3' ha4 ha4' ha5 ha5' ha6 ha6',
      by dsimp [ρ_B]; positivity, hmul6 hb1 hb1' hb2 hb2' hb3 hb3' hb4 hb4' hb5 hb5' hb6 hb6'⟩
  have hThinA_fin : ∀ j : Fin g, Close3AStageThinOf (H₂.childA j).stage (S_A_fin j) (ρ_A j) := fun j => by
    have h12 : Close3AStageThinOf (H₂.childA j).stage (G_12.childA j).stage (ρ_A1 j * ρ_A2 j) :=
      (hThinA1 j).trans (hThinA2 j)
    have h14 : Close3AStageThinOf (H₂.childA j).stage (G_23.childB j).stage (((ρ_A1 j * ρ_A2 j) * ρ_A3 j) * ρ_A4 j) :=
      (h12.trans (hThinA3 j)).trans (hThinA4 j)
    have h15 : Close3AStageThinOf (H₂.childA j).stage (G_31s.childA j).stage ((((ρ_A1 j * ρ_A2 j) * ρ_A3 j) * ρ_A4 j) * ρ_A5 j) := by
      have h5 : Close3AStageThinOf (G_32.childA j).stage (G_31s.childA j).stage (ρ_A5 j) :=
        h31_eqA j ▸ hThinA5 j
      exact h14.trans h5
    have h16 : Close3AStageThinOf (H₂.childA j).stage (G_34.childA j).stage (ρ_A j) := h15.trans (hThinA6 j)
    change Close3AStageThinOf (H₂.childA j).stage (G_33.childA j).stage (ρ_A j)
    rw [h33_eqA j]; exact h16
  have hThinB_fin : ∀ j : Fin g, Close3AStageThinOf (H₂.childB j).stage (S_B_fin j) (ρ_B j) := fun j => by
    have h12 : Close3AStageThinOf (H₂.childB j).stage (G_12.childB j).stage (ρ_B1 j * ρ_B2 j) :=
      (hThinB1 j).trans (hThinB2 j)
    have h14 : Close3AStageThinOf (H₂.childB j).stage (G_23.childA j).stage (((ρ_B1 j * ρ_B2 j) * ρ_B3 j) * ρ_B4 j) :=
      (h12.trans (hThinB3 j)).trans (hThinB4 j)
    have h15 : Close3AStageThinOf (H₂.childB j).stage (G_31s.childB j).stage ((((ρ_B1 j * ρ_B2 j) * ρ_B3 j) * ρ_B4 j) * ρ_B5 j) := by
      have h5 : Close3AStageThinOf (G_32.childB j).stage (G_31s.childB j).stage (ρ_B5 j) :=
        h31_eqStB j ▸ hThinB5 j
      exact h14.trans h5
    have h16 : Close3AStageThinOf (H₂.childB j).stage (G_34.childB j).stage (ρ_B j) := h15.trans (hThinB6 j)
    change Close3AStageThinOf (H₂.childB j).stage (G_33.childB j).stage (ρ_B j)
    rw [h33_eqStB j]; exact h16
  obtain ⟨Δ, hΔ_open, hΔ_rng, hΔ_pw, hΔ_dp_open, hΔ_tr, hΔ_fin, hΔ_nt, hΔ_bal⟩ :=
    u04B2_balance_33_to_caps orient G_33 U_open hU_open hU_K hBody33' hCaps33'
  exact ⟨ρ_A, ρ_B, S_A_fin, S_B_fin, Δ, hρ_bds, hThinA_fin, hThinB_fin,
    hΔ_open, hΔ_rng, hΔ_pw, hΔ_dp_open, hΔ_tr, hΔ_fin, hΔ_nt, hΔ_bal⟩

end Height2Stage2Balancer

#print axioms p1bStep3_uniEng_height2_balance_stage2_outlets

end Poincare4DModern.Core
