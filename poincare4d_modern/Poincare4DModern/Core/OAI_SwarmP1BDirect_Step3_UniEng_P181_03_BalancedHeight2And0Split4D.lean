import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_01_Lemma182Height24D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Skeleton4D

/-!
# Pillar 1B Direct V2 Step 3 — Prop. 18.1 Engine 03:
# Balanced Height-2 + Height-0 Lemma 18.2 Dual Splitter (`4 → N2 × Height2_bal ⊔ N0 × Height0_bal`)
(`OAI_SwarmP1BDirect_Step3_UniEng_P181_03_BalancedHeight2And0Split4D`)

Proves **`p1bStep3_uniEng_split_height4_to_balanced_height2_and_height0`**:
Given ANY height-4 punctured sphere-like grope `T4 : SmoothModelGrope4D b_link 4` with embedded
meridian cap `D_merid : SmoothCap4D b_link` inside `U_open \ Z_ext` and ANY `N2 N0 : ℕ`:
1. Takes `N := N2 + N0` parallel shifted copies `(T_copy q, M_raw q)` via `SmoothModelGrope4D.subGrope`
   and `D_merid.subCap`.
2. Contracts all Stage-2 height-2 sub-gropes across all `N` copies simultaneously via an opaque-`G4`
   wrapper around `p1bStep3_height2_family_balanced_contract` (`Close3A_01`), yielding `N` strictly
   pairwise carrier-disjoint height-2 gropes `(G2_all q, M_raw q)` with balanced leaf caps!
3. Applies `p1bStep3_height2_family_balanced_contract` a SECOND time to the last `N0` copies
   `(G2_all ⟨N2 + r, _⟩)` avoiding the first `N2` height-2 gropes and all meridians, producing
   `N0` strictly pairwise-disjoint **BALANCED height-0 dual caps `(Δ0 r, M0 r)`**, ALSO strictly
   disjoint from all `N2` balanced-leaf height-2 gropes `(G2 q, M2 q)`!
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

section BalancedHeight2And0Split

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma uniEng03_subCap_open_and_inj
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (hInj : Function.Injective C.disc.framing)
    {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    (C.subCap hα hρ0 hρ).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
    Function.Injective (C.subCap hα hρ0 hρ).disc.framing := by
  have hmk : ∀ p : StandardHandle, ∃ v : ClosedD2,
      (C.subCap hα hρ0 hρ).disc.framing p = C.disc.framing (p.1, v) ∧
      v.1 0 = ρ * p.2.1 0 ∧ v.1 1 = Real.sin α + ρ * p.2.1 1 := fun p => by
    have hsin : |Real.sin α| ≤ 1 / 16 := (Real.abs_sin_le_abs).trans hα
    have hmem : (WithLp.toLp 2 ![ρ * p.2.1 0, Real.sin α + ρ * p.2.1 1] : Euc2) ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff]
      have hsp : (WithLp.toLp 2 ![ρ * p.2.1 0, Real.sin α + ρ * p.2.1 1] : Euc2) =
          WithLp.toLp 2 ![0, Real.sin α] + ρ • p.2.1 := by ext i; fin_cases i <;> simp
      rw [hsp]
      calc ‖(WithLp.toLp 2 ![0, Real.sin α] : Euc2) + ρ • p.2.1‖
          ≤ ‖(WithLp.toLp 2 ![0, Real.sin α] : Euc2)‖ + ‖ρ • p.2.1‖ := norm_add_le _ _
        _ = |Real.sin α| + ρ * ‖p.2.1‖ := by
            have hn : ‖(WithLp.toLp 2 ![0, Real.sin α] : Euc2)‖ = |Real.sin α| := by
              have hsq : ‖(WithLp.toLp 2 ![0, Real.sin α] : Euc2)‖ ^ 2 = |Real.sin α| ^ 2 := by
                rw [euc2_norm_sq_expand, sq_abs]; simp
              nlinarith [norm_nonneg (WithLp.toLp 2 ![0, Real.sin α] : Euc2), abs_nonneg (Real.sin α)]
            rw [hn, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
        _ ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp p.2.2]
    refine ⟨⟨_, hmem⟩, ?_, by simp, by simp⟩
    rw [← (C.subCap hα hρ0 hρ).disc.extMap_eq p, ← C.disc.extMap_eq (p.1, ⟨_, hmem⟩)]
    rfl
  constructor
  · rintro _ ⟨p, hp, rfl⟩; obtain ⟨v, hv, _, _⟩ := hmk p; exact ⟨(p.1, v), hp, hv.symm⟩
  · intro p₁ p₂ hEq
    obtain ⟨v₁, hv₁, h10, h11⟩ := hmk p₁; obtain ⟨v₂, hv₂, h20, h21⟩ := hmk p₂
    rw [hv₁, hv₂] at hEq
    have hpair := hInj hEq
    have hu : p₁.1 = p₂.1 := (Prod.mk.inj hpair).1
    have hv : v₁ = v₂ := (Prod.mk.inj hpair).2
    have h0 : p₁.2.1 0 = p₂.2.1 0 :=
      mul_left_cancel₀ hρ0.ne' (h10.symm.trans ((congrArg (fun w : ClosedD2 => w.1 0) hv).trans h20))
    have h1 : p₁.2.1 1 = p₂.2.1 1 :=
      mul_left_cancel₀ hρ0.ne' (by linarith [h11, h21, congrArg (fun w : ClosedD2 => w.1 1) hv])
    exact Prod.ext hu (Subtype.ext (by ext i; fin_cases i <;> assumption))

private lemma uniEng03_openCaps_sub_caps {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h),
      G.openCapsCarrier ⊆ G.capsCarrier
  | 0, _, _C => image_subset_range _ _
  | _ + 1, _, G =>
      union_subset_union
        (iUnion_mono fun j => uniEng03_openCaps_sub_caps (G.childA j))
        (iUnion_mono fun j => uniEng03_openCaps_sub_caps (G.childB j))

private lemma uniEng03_openCaps_disj_body {K : Set M} {b : FramedDiskBoundary M K} {h : ℕ}
    (G : SmoothModelGrope4D b (h + 1)) :
    Disjoint G.openCapsCarrier G.bodyCarrier :=
  Disjoint.union_left
    (disjoint_iUnion_left.mpr fun j => G.child_openCaps_disj_body (Sum.inl j))
    (disjoint_iUnion_left.mpr fun j => G.child_openCaps_disj_body (Sum.inr j))

private lemma uniEng03_caps_sub_open_union_body {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h),
      G.capsCarrier ⊆ G.openCapsCarrier ∪ G.bodyCarrier
  | 0, _, C => by
      rintro _ ⟨u, rfl⟩
      by_cases hu : (u.1 : Euc2) ∈ OpenD2
      · exact Or.inl ⟨u, hu, rfl⟩
      · have hu1 : ‖(u.1 : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.1.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
        exact Or.inr ⟨⟨u, mem_sphere_zero_iff_norm.mpr hu1⟩, (C.disc.agrees_boundary _).symm⟩
  | _ + 1, _, G => by
      rintro w (hA | hB)
      · rcases mem_iUnion.mp hA with ⟨j, hj⟩
        rcases uniEng03_caps_sub_open_union_body (G.childA j) hj with hO | hB'
        · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨j, hO⟩))
        · exact Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hB'⟩)))
      · rcases mem_iUnion.mp hB with ⟨j, hj⟩
        rcases uniEng03_caps_sub_open_union_body (G.childB j) hj with hO | hB'
        · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hO⟩))
        · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨j, hB'⟩))

set_option maxHeartbeats 1600000 in
/-- Fast opaque-`G4` Stage-1 contraction: contracts Stage-2 height-2 sub-gropes of any finite
body-disjoint height-4 family `G4 : ∀ i : ι, SmoothModelGrope4D (b i) 4` with meridian caps `M_raw i`
into globally pairwise-disjoint balanced-leaf height-2 gropes `(G2_all i, M_raw i)`! -/
private theorem uniEng03_contract_opaque_height4_family_with_merid
    (orient : SmoothOrientation4D M)
    {K : Set M} {ι : Type} [Fintype ι] [DecidableEq ι]
    {b : ι → FramedDiskBoundary M K}
    (G4 : ∀ i : ι, SmoothModelGrope4D (b i) 4)
    (M_raw : ∀ i : ι, SmoothCap4D (b i))
    (hBody_pw : Pairwise fun i₁ i₂ : ι => Disjoint (G4 i₁).bodyCarrier (G4 i₂).bodyCarrier)
    (hCaps_disj_body : ∀ i₁ i₂ : ι, Disjoint (G4 i₁).openCapsCarrier (G4 i₂).bodyCarrier)
    (hM_pw : Pairwise fun i₁ i₂ : ι =>
      Disjoint (Set.range (M_raw i₁).disc.framing) (Set.range (M_raw i₂).disc.framing))
    (hM_open_disj_G4 : ∀ i₁ i₂ : ι,
      Disjoint ((M_raw i₁).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G4 i₂).carrier)
    (hG4_openCaps_disj_M : ∀ i₁ i₂ : ι,
      Disjoint (G4 i₁).openCapsCarrier (Set.range (M_raw i₂).disc.framing))
    (U_open : Set M) (hU_open : IsOpen U_open) (hU_K : Disjoint U_open K)
    (Z_ext : Set M) (hZ_cl : IsClosed Z_ext)
    (hG4_UZ : ∀ i : ι, (G4 i).carrier ⊆ U_open \ Z_ext)
    (hM_UZ : ∀ i : ι, Set.range (M_raw i).disc.framing ⊆ U_open \ Z_ext) :
    ∃ G2_all : ∀ i : ι, SmoothModelGrope4D (b i) 2,
      (∀ i, (G2_all i).carrier ∪ Set.range (M_raw i).disc.framing ⊆ U_open \ Z_ext) ∧
      (∀ i, (G2_all i).bodyCarrier ⊆ (G4 i).bodyCarrier) ∧
      (∀ i, IsCompact (G2_all i).carrier) ∧
      (∀ i, Disjoint ((M_raw i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (G2_all i).carrier) ∧
      (∀ i, (G2_all i).bodyCarrier ∩ Set.range (M_raw i).disc.framing = Set.range (b i).map) ∧
      Pairwise (fun i₁ i₂ : ι =>
        Disjoint ((G2_all i₁).carrier ∪ Set.range (M_raw i₁).disc.framing)
          ((G2_all i₂).carrier ∪ Set.range (M_raw i₂).disc.framing)) ∧
      (∀ i : ι,
        Pairwise (fun q₁ q₂ : GropeLeafCapIndex (G2_all i) =>
          Disjoint (Set.range (gropeLeafCap (G2_all i) q₁).disc.framing)
            (Set.range (gropeLeafCap (G2_all i) q₂).disc.framing)) ∧
        (∀ q : GropeLeafCapIndex (G2_all i),
          Disjoint ((gropeLeafCap (G2_all i) q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
            (G2_all i).bodyCarrier) ∧
        (∀ (q : GropeLeafCapIndex (G2_all i)) (x y : ClosedD2), x ≠ y →
          (gropeLeafCap (G2_all i) q).disc.core x = (gropeLeafCap (G2_all i) q).disc.core y →
          manifoldTransverseSign4D orient (discCoreMap4D (gropeLeafCap (G2_all i) q).disc)
            (discCoreMap4D (gropeLeafCap (G2_all i) q).disc) x.1 y.1 ≠ 0) ∧
        (∀ q : GropeLeafCapIndex (G2_all i),
          {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
            (gropeLeafCap (G2_all i) q).disc.core p.1 = (gropeLeafCap (G2_all i) q).disc.core p.2}.Finite) ∧
        (∀ (q : GropeLeafCapIndex (G2_all i)) (x y z : ClosedD2),
          x ≠ y → x ≠ z → y ≠ z →
          (gropeLeafCap (G2_all i) q).disc.core x = (gropeLeafCap (G2_all i) q).disc.core y →
          (gropeLeafCap (G2_all i) q).disc.core x ≠ (gropeLeafCap (G2_all i) q).disc.core z) ∧
        (∀ q : GropeLeafCapIndex (G2_all i),
          discSelfInterSignSum orient (gropeLeafCap (G2_all i) q).disc = 0)) := by
  classical
  have : CompactSpace StandardHandle := inferInstance
  let Idx1 (i : ι) := Fin (G4 i).stage.toThickened.genus ⊕ Fin (G4 i).stage.toThickened.genus
  let b1 (i : ι) (x : Idx1 i) : FramedDiskBoundary M K :=
    Sum.elim (G4 i).stage.toThickened.basisA (G4 i).stage.toThickened.basisB x
  let G1 (i : ι) (x : Idx1 i) : SmoothModelGrope4D (b1 i x) 3 :=
    match x with | Sum.inl j => (G4 i).childA j | Sum.inr j => (G4 i).childB j
  let Idx2 := Σ (i : ι) (x : Idx1 i),
    Fin (G1 i x).stage.toThickened.genus ⊕ Fin (G1 i x).stage.toThickened.genus
  let b2 (p : Idx2) : FramedDiskBoundary M K :=
    Sum.elim (G1 p.1 p.2.1).stage.toThickened.basisA (G1 p.1 p.2.1).stage.toThickened.basisB p.2.2
  let Gsub (p : Idx2) : SmoothModelGrope4D (b2 p) 2 :=
    match p with
    | ⟨i, x, Sum.inl l⟩ => (G1 i x).childA l
    | ⟨i, x, Sum.inr l⟩ => (G1 i x).childB l
  have hG1_body_sub : ∀ i x, SmoothModelGrope4D.bodyCarrier (G1 i x) ⊆ (G4 i).bodyCarrier := by
    intro i x; cases x with
    | inl j =>
      exact (subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier ((G4 i).childA l)) j).trans
        (subset_union_right.trans subset_union_left)
    | inr j =>
      exact (subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier ((G4 i).childB l)) j).trans subset_union_right
  have hGsub_body_G1 : ∀ p : Idx2, (Gsub p).bodyCarrier ⊆ SmoothModelGrope4D.bodyCarrier (G1 p.1 p.2.1) := by
    rintro ⟨i, x, l | l⟩
    · exact (subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier ((G1 i x).childA r)) l).trans
        (subset_union_right.trans subset_union_left)
    · exact (subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier ((G1 i x).childB r)) l).trans subset_union_right
  have hGsub_body_G4 : ∀ p : Idx2, (Gsub p).bodyCarrier ⊆ (G4 p.1).bodyCarrier :=
    fun p => (hGsub_body_G1 p).trans (hG1_body_sub p.1 p.2.1)
  have hGsub_open_G4 : ∀ p : Idx2, (Gsub p).openCapsCarrier ⊆ (G4 p.1).openCapsCarrier := by
    rintro ⟨i, x, l | l⟩
    · have h1 : SmoothModelGrope4D.openCapsCarrier ((G1 i x).childA l) ⊆ SmoothModelGrope4D.openCapsCarrier (G1 i x) :=
        (subset_iUnion (fun r => SmoothModelGrope4D.openCapsCarrier ((G1 i x).childA r)) l).trans subset_union_left
      cases x with
      | inl j => exact h1.trans ((subset_iUnion (fun r => SmoothModelGrope4D.openCapsCarrier ((G4 i).childA r)) j).trans subset_union_left)
      | inr j => exact h1.trans ((subset_iUnion (fun r => SmoothModelGrope4D.openCapsCarrier ((G4 i).childB r)) j).trans subset_union_right)
    · have h1 : SmoothModelGrope4D.openCapsCarrier ((G1 i x).childB l) ⊆ SmoothModelGrope4D.openCapsCarrier (G1 i x) :=
        (subset_iUnion (fun r => SmoothModelGrope4D.openCapsCarrier ((G1 i x).childB r)) l).trans subset_union_right
      cases x with
      | inl j => exact h1.trans ((subset_iUnion (fun r => SmoothModelGrope4D.openCapsCarrier ((G4 i).childA r)) j).trans subset_union_left)
      | inr j => exact h1.trans ((subset_iUnion (fun r => SmoothModelGrope4D.openCapsCarrier ((G4 i).childB r)) j).trans subset_union_right)
  have hGsub_pw : Pairwise fun p₁ p₂ : Idx2 => Disjoint (Gsub p₁).bodyCarrier (Gsub p₂).bodyCarrier := by
    rintro ⟨i₁, x₁, y₁⟩ ⟨i₂, x₂, y₂⟩ hne
    by_cases hi : i₁ = i₂
    · subst hi
      by_cases hx : x₁ = x₂
      · subst hx
        have hy : y₁ ≠ y₂ := fun h => hne (by subst h; rfl)
        have h1 : (Gsub ⟨i₁, x₁, y₁⟩).bodyCarrier =
            Sum.elim (fun l => SmoothModelGrope4D.bodyCarrier ((G1 i₁ x₁).childA l))
              (fun l => SmoothModelGrope4D.bodyCarrier ((G1 i₁ x₁).childB l)) y₁ := by cases y₁ <;> rfl
        have h2 : (Gsub ⟨i₁, x₁, y₂⟩).bodyCarrier =
            Sum.elim (fun l => SmoothModelGrope4D.bodyCarrier ((G1 i₁ x₁).childA l))
              (fun l => SmoothModelGrope4D.bodyCarrier ((G1 i₁ x₁).childB l)) y₂ := by cases y₂ <;> rfl
        rw [h1, h2]; exact (G1 i₁ x₁).child_body_pw hy
      · have h1 : SmoothModelGrope4D.bodyCarrier (G1 i₁ x₁) =
            Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier ((G4 i₁).childA j))
              (fun j => SmoothModelGrope4D.bodyCarrier ((G4 i₁).childB j)) x₁ := by cases x₁ <;> rfl
        have h2 : SmoothModelGrope4D.bodyCarrier (G1 i₁ x₂) =
            Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier ((G4 i₁).childA j))
              (fun j => SmoothModelGrope4D.bodyCarrier ((G4 i₁).childB j)) x₂ := by cases x₂ <;> rfl
        exact ((G4 i₁).child_body_pw hx).mono (h1 ▸ hGsub_body_G1 ⟨i₁, x₁, y₁⟩) (h2 ▸ hGsub_body_G1 ⟨i₁, x₂, y₂⟩)
    · exact (hBody_pw hi).mono (hGsub_body_G4 _) (hGsub_body_G4 _)
  let Z12 (i : ι) : Set M :=
    (G4 i).stage.toThickened.thickening ∪
      (⋃ j : Fin (G4 i).stage.toThickened.genus, ((G4 i).childA j).stage.toThickened.thickening) ∪
      (⋃ j : Fin (G4 i).stage.toThickened.genus, ((G4 i).childB j).stage.toThickened.thickening)
  have hZ12_cpt : ∀ i, IsCompact (Z12 i) := fun i =>
    ((G4 i).stage.toThickened.isCompact_thickening.union
      (isCompact_iUnion fun j => ((G4 i).childA j).stage.toThickened.isCompact_thickening)).union
      (isCompact_iUnion fun j => ((G4 i).childB j).stage.toThickened.isCompact_thickening)
  have hZ12_sub_G4 : ∀ i, Z12 i ⊆ (G4 i).bodyCarrier := fun i =>
    union_subset (union_subset (subset_union_left.trans subset_union_left)
      ((iUnion_mono fun j => subset_union_left.trans subset_union_left).trans (subset_union_right.trans subset_union_left)))
      ((iUnion_mono fun j => subset_union_left.trans subset_union_left).trans subset_union_right)
  have hGsub_body_inter_Z12 : ∀ p : Idx2, (Gsub p).bodyCarrier ∩ Z12 p.1 ⊆ Set.range (b2 p).map := by
    rintro ⟨i, x, y⟩ z ⟨hzB, hz12⟩
    have hnotSt1 : z ∉ (G4 i).stage.toThickened.thickening := by
      intro hzSt1
      have hb1 : z ∈ Set.range (b1 i x).map := by
        cases x with
        | inl j => exact ((G4 i).childA_inter_stage j).subset ⟨hGsub_body_G1 ⟨i, Sum.inl j, y⟩ hzB, hzSt1⟩
        | inr j => exact ((G4 i).childB_inter_stage j).subset ⟨hGsub_body_G1 ⟨i, Sum.inr j, y⟩ hzB, hzSt1⟩
      have hb2 : z ∈ Set.range (b2 ⟨i, x, y⟩).map := by
        cases y with
        | inl l => exact ((G1 i x).childA_inter_stage l).subset ⟨hzB, (G1 i x).stage.toThickened.bdry_subset hb1⟩
        | inr l => exact ((G1 i x).childB_inter_stage l).subset ⟨hzB, (G1 i x).stage.toThickened.bdry_subset hb1⟩
      have htor : z ∈ (G1 i x).stage.torusMap (Sum.elim id id y) '' modelPuncturedTorus4D := by
        cases y with
        | inl l => exact ((G1 i x).stage.basisA_subset_bdry l hb2).1
        | inr l => exact ((G1 i x).stage.basisB_subset_bdry l hb2).1
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy (G1 i x).stage (Sum.elim id id y)) htor hb1
    rcases hz12 with (hSt1 | hA) | hB
    · exact (hnotSt1 hSt1).elim
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      have hxj : x = Sum.inl j := by
        by_contra hne
        have h1 : z ∈ Sum.elim (fun r => SmoothModelGrope4D.bodyCarrier ((G4 i).childA r))
            (fun r => SmoothModelGrope4D.bodyCarrier ((G4 i).childB r)) x := by
          cases x with
          | inl r => exact hGsub_body_G1 ⟨i, Sum.inl r, y⟩ hzB
          | inr r => exact hGsub_body_G1 ⟨i, Sum.inr r, y⟩ hzB
        exact Set.disjoint_left.mp ((G4 i).child_body_pw hne) h1 ((subset_union_left.trans subset_union_left) hj)
      cases x with
      | inr r => exact absurd hxj (by simp)
      | inl r =>
        obtain rfl : r = j := Sum.inl.inj hxj
        cases y with
        | inl l => exact ((G1 i (Sum.inl r)).childA_inter_stage l).subset ⟨hzB, hj⟩
        | inr l => exact ((G1 i (Sum.inl r)).childB_inter_stage l).subset ⟨hzB, hj⟩
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      have hxj : x = Sum.inr j := by
        by_contra hne
        have h1 : z ∈ Sum.elim (fun r => SmoothModelGrope4D.bodyCarrier ((G4 i).childA r))
            (fun r => SmoothModelGrope4D.bodyCarrier ((G4 i).childB r)) x := by
          cases x with
          | inl r => exact hGsub_body_G1 ⟨i, Sum.inl r, y⟩ hzB
          | inr r => exact hGsub_body_G1 ⟨i, Sum.inr r, y⟩ hzB
        exact Set.disjoint_left.mp ((G4 i).child_body_pw hne) h1 ((subset_union_left.trans subset_union_left) hj)
      cases x with
      | inl r => exact absurd hxj (by simp)
      | inr r =>
        obtain rfl : r = j := Sum.inr.inj hxj
        cases y with
        | inl l => exact ((G1 i (Sum.inr r)).childA_inter_stage l).subset ⟨hzB, hj⟩
        | inr l => exact ((G1 i (Sum.inr r)).childB_inter_stage l).subset ⟨hzB, hj⟩
  let Z_all : Set M := Z_ext ∪ (⋃ i : ι, Z12 i) ∪ (⋃ i : ι, Set.range (M_raw i).disc.framing)
  have hZall_cl : IsClosed Z_all :=
    (hZ_cl.union (isCompact_iUnion hZ12_cpt).isClosed).union
      (isCompact_iUnion fun i : ι => isCompact_range (M_raw i).disc.framing.continuous).isClosed
  have hGsub_UZ : ∀ p : Idx2, (Gsub p).carrier \ Set.range (b2 p).map ⊆ U_open \ Z_all := by
    rintro ⟨i, x, y⟩ z ⟨hzC, hznb⟩
    have hbody_case : z ∈ (Gsub ⟨i, x, y⟩).bodyCarrier → z ∈ U_open \ Z_all := fun hzB => by
      have hz4 : z ∈ (G4 i).bodyCarrier := hGsub_body_G4 ⟨i, x, y⟩ hzB
      refine ⟨(hG4_UZ i (Or.inl hz4)).1, ?_⟩
      rintro ((hZ | hZ12) | hM)
      · exact (hG4_UZ i (Or.inl hz4)).2 hZ
      · rcases mem_iUnion.mp hZ12 with ⟨i', hi'⟩
        by_cases hii' : i = i'
        · subst hii'; exact hznb (hGsub_body_inter_Z12 ⟨i, x, y⟩ ⟨hzB, hi'⟩)
        · exact Set.disjoint_left.mp (hBody_pw hii') hz4 (hZ12_sub_G4 i' hi')
      · rcases mem_iUnion.mp hM with ⟨i', ⟨u, huEq⟩⟩
        by_cases hu : (u.1 : Euc2) ∈ OpenD2
        · exact Set.disjoint_left.mp (hM_open_disj_G4 i' i) ⟨u, hu, huEq⟩ (Or.inl hz4)
        · have hu1 : ‖(u.1 : Euc2)‖ = 1 :=
            le_antisymm (mem_closedBall_zero_iff.mp u.1.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
          let qu : attachingRegion := ⟨u, mem_sphere_zero_iff_norm.mpr hu1⟩
          have hSt1' : z ∈ Z12 i' :=
            Or.inl (Or.inl ((G4 i').stage.toThickened.bdry_subset ⟨qu, ((M_raw i').disc.agrees_boundary qu).symm.trans huEq⟩))
          by_cases hii' : i = i'
          · subst hii'; exact hznb (hGsub_body_inter_Z12 ⟨i, x, y⟩ ⟨hzB, hSt1'⟩)
          · exact Set.disjoint_left.mp (hBody_pw hii') hz4 (hZ12_sub_G4 i' hSt1')
    rcases hzC with hzB | hzCap
    · exact hbody_case hzB
    · rcases uniEng03_caps_sub_open_union_body (Gsub ⟨i, x, y⟩) hzCap with hzO | hzB
      · have hz4O : z ∈ (G4 i).openCapsCarrier := hGsub_open_G4 ⟨i, x, y⟩ hzO
        refine ⟨(hG4_UZ i (Or.inr (uniEng03_openCaps_sub_caps (G4 i) hz4O))).1, ?_⟩
        rintro ((hZ | hZ12) | hM)
        · exact (hG4_UZ i (Or.inr (uniEng03_openCaps_sub_caps (G4 i) hz4O))).2 hZ
        · rcases mem_iUnion.mp hZ12 with ⟨i', hi'⟩
          exact Set.disjoint_left.mp (hCaps_disj_body i i') hz4O (hZ12_sub_G4 i' hi')
        · rcases mem_iUnion.mp hM with ⟨i', hi'⟩
          exact Set.disjoint_left.mp (hG4_openCaps_disj_M i i') hz4O hi'
      · exact hbody_case hzB
  obtain ⟨Δ2, _, _, _, hΔ2_open, hΔ2_rng, hΔ2_pw, hΔ2_sign, hΔ2_fin, hΔ2_nt, hΔ2_bal⟩ :=
    p1bStep3_height2_family_balanced_contract orient Gsub hGsub_pw
      (fun p₁ p₂ => (hCaps_disj_body p₁.1 p₂.1).mono (hGsub_open_G4 p₁) (hGsub_body_G4 p₂))
      U_open hU_open hU_K Z_all hZall_cl hGsub_UZ
  have hS1_sub_Z12 : ∀ i x, (G1 i x).stage.toThickened.thickening ⊆ Z12 i := by
    intro i x; cases x with
    | inl j => exact (subset_iUnion (fun k => ((G4 i).childA k).stage.toThickened.thickening) j).trans (subset_union_right.trans subset_union_left)
    | inr j => exact (subset_iUnion (fun k => ((G4 i).childB k).stage.toThickened.thickening) j).trans subset_union_right
  have hbody1_eq : ∀ i x,
      (G1 i x).stage.toThickened.thickening ∪
        (⋃ l : Fin (G1 i x).stage.toThickened.genus, Set.range ((G1 i x).stage.toThickened.basisA l).map) ∪
        (⋃ l : Fin (G1 i x).stage.toThickened.genus, Set.range ((G1 i x).stage.toThickened.basisB l).map) =
        (G1 i x).stage.toThickened.thickening := fun i x =>
    Subset.antisymm (union_subset (union_subset Subset.rfl (iUnion_subset (G1 i x).stage.toThickened.basisA_subset))
      (iUnion_subset (G1 i x).stage.toThickened.basisB_subset)) (subset_union_left.trans subset_union_left)
  let G1' (i : ι) (x : Idx1 i) : SmoothModelGrope4D (b1 i x) 1 :=
    { stage := (G1 i x).stage
      childA := fun l => Δ2 ⟨i, x, Sum.inl l⟩
      childB := fun l => Δ2 ⟨i, x, Sum.inr l⟩
      childA_inter_stage := fun l => inter_eq_left.mpr ((G1 i x).stage.toThickened.basisA_subset l)
      childB_inter_stage := fun l => inter_eq_left.mpr ((G1 i x).stage.toThickened.basisB_subset l)
      child_body_pw := by
        rintro (l₁ | l₁) (l₂ | l₂) hne
        · exact p1bStep3_torusBasis_pw_disjoint (G1 i x).stage (show (l₁, false) ≠ (l₂, false) from fun h => hne (by cases h; rfl))
        · exact p1bStep3_torusBasis_pw_disjoint (G1 i x).stage (show (l₁, false) ≠ (l₂, true) from by simp)
        · exact p1bStep3_torusBasis_pw_disjoint (G1 i x).stage (show (l₁, true) ≠ (l₂, false) from by simp)
        · exact p1bStep3_torusBasis_pw_disjoint (G1 i x).stage (show (l₁, true) ≠ (l₂, true) from fun h => hne (by cases h; rfl))
      child_openCaps_disj_body := by
        rintro (l | l)
        · change Disjoint ((Δ2 ⟨i, x, Sum.inl l⟩).disc.framing '' _)
            ((G1 i x).stage.toThickened.thickening ∪
              (⋃ r : Fin (G1 i x).stage.toThickened.genus, Set.range ((G1 i x).stage.toThickened.basisA r).map) ∪
              (⋃ r : Fin (G1 i x).stage.toThickened.genus, Set.range ((G1 i x).stage.toThickened.basisB r).map))
          rw [hbody1_eq i x]
          exact Set.disjoint_left.mpr fun _ hy hS => (hΔ2_open _ hy).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨i, hS1_sub_Z12 i x hS⟩)))
        · change Disjoint ((Δ2 ⟨i, x, Sum.inr l⟩).disc.framing '' _)
            ((G1 i x).stage.toThickened.thickening ∪
              (⋃ r : Fin (G1 i x).stage.toThickened.genus, Set.range ((G1 i x).stage.toThickened.basisA r).map) ∪
              (⋃ r : Fin (G1 i x).stage.toThickened.genus, Set.range ((G1 i x).stage.toThickened.basisB r).map))
          rw [hbody1_eq i x]
          exact Set.disjoint_left.mpr fun _ hy hS => (hΔ2_open _ hy).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨i, hS1_sub_Z12 i x hS⟩))) }
  have hG1'_body : ∀ i x, SmoothModelGrope4D.bodyCarrier (G1' i x) = (G1 i x).stage.toThickened.thickening :=
    fun i x => hbody1_eq i x
  have hG2_body_raw : ∀ i : ι,
      (G4 i).stage.toThickened.thickening ∪
        (⋃ j : Fin (G4 i).stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier (G1' i (Sum.inl j))) ∪
        (⋃ j : Fin (G4 i).stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier (G1' i (Sum.inr j))) = Z12 i := fun i => by
    simp only [hG1'_body]; rfl
  let G2_all (i : ι) : SmoothModelGrope4D (b i) 2 :=
    { stage := (G4 i).stage
      childA := fun j => G1' i (Sum.inl j)
      childB := fun j => G1' i (Sum.inr j)
      childA_inter_stage := fun j => by
        change SmoothModelGrope4D.bodyCarrier (G1' i (Sum.inl j)) ∩ _ = _
        rw [hG1'_body i (Sum.inl j)]
        exact Subset.antisymm
          ((inter_subset_inter_left _ (subset_union_left.trans subset_union_left)).trans ((G4 i).childA_inter_stage j).subset)
          (subset_inter ((G4 i).childA j).stage.toThickened.bdry_subset ((G4 i).stage.toThickened.basisA_subset j))
      childB_inter_stage := fun j => by
        change SmoothModelGrope4D.bodyCarrier (G1' i (Sum.inr j)) ∩ _ = _
        rw [hG1'_body i (Sum.inr j)]
        exact Subset.antisymm
          ((inter_subset_inter_left _ (subset_union_left.trans subset_union_left)).trans ((G4 i).childB_inter_stage j).subset)
          (subset_inter ((G4 i).childB j).stage.toThickened.bdry_subset ((G4 i).stage.toThickened.basisB_subset j))
      child_body_pw := by
        rintro (j₁ | j₁) (j₂ | j₂) hne
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (G1' i (Sum.inl j₁))) (SmoothModelGrope4D.bodyCarrier (G1' i (Sum.inl j₂)))
          rw [hG1'_body i (Sum.inl j₁), hG1'_body i (Sum.inl j₂)]
          exact ((G4 i).child_body_pw hne).mono (subset_union_left.trans subset_union_left) (subset_union_left.trans subset_union_left)
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (G1' i (Sum.inl j₁))) (SmoothModelGrope4D.bodyCarrier (G1' i (Sum.inr j₂)))
          rw [hG1'_body i (Sum.inl j₁), hG1'_body i (Sum.inr j₂)]
          exact ((G4 i).child_body_pw hne).mono (subset_union_left.trans subset_union_left) (subset_union_left.trans subset_union_left)
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (G1' i (Sum.inr j₁))) (SmoothModelGrope4D.bodyCarrier (G1' i (Sum.inl j₂)))
          rw [hG1'_body i (Sum.inr j₁), hG1'_body i (Sum.inl j₂)]
          exact ((G4 i).child_body_pw hne).mono (subset_union_left.trans subset_union_left) (subset_union_left.trans subset_union_left)
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (G1' i (Sum.inr j₁))) (SmoothModelGrope4D.bodyCarrier (G1' i (Sum.inr j₂)))
          rw [hG1'_body i (Sum.inr j₁), hG1'_body i (Sum.inr j₂)]
          exact ((G4 i).child_body_pw hne).mono (subset_union_left.trans subset_union_left) (subset_union_left.trans subset_union_left)
      child_openCaps_disj_body := by
        rintro (j | j)
        · change Disjoint (SmoothModelGrope4D.openCapsCarrier (G1' i (Sum.inl j)))
            ((G4 i).stage.toThickened.thickening ∪
              (⋃ r : Fin (G4 i).stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier (G1' i (Sum.inl r))) ∪
              (⋃ r : Fin (G4 i).stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier (G1' i (Sum.inr r))))
          rw [hG2_body_raw i]
          refine Disjoint.union_left (disjoint_iUnion_left.mpr fun l => ?_) (disjoint_iUnion_left.mpr fun l => ?_)
          · exact Set.disjoint_left.mpr fun _ hy hZ => (hΔ2_open ⟨i, Sum.inl j, Sum.inl l⟩ hy).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨i, hZ⟩)))
          · exact Set.disjoint_left.mpr fun _ hy hZ => (hΔ2_open ⟨i, Sum.inl j, Sum.inr l⟩ hy).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨i, hZ⟩)))
        · change Disjoint (SmoothModelGrope4D.openCapsCarrier (G1' i (Sum.inr j)))
            ((G4 i).stage.toThickened.thickening ∪
              (⋃ r : Fin (G4 i).stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier (G1' i (Sum.inl r))) ∪
              (⋃ r : Fin (G4 i).stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier (G1' i (Sum.inr r))))
          rw [hG2_body_raw i]
          refine Disjoint.union_left (disjoint_iUnion_left.mpr fun l => ?_) (disjoint_iUnion_left.mpr fun l => ?_)
          · exact Set.disjoint_left.mpr fun _ hy hZ => (hΔ2_open ⟨i, Sum.inr j, Sum.inl l⟩ hy).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨i, hZ⟩)))
          · exact Set.disjoint_left.mpr fun _ hy hZ => (hΔ2_open ⟨i, Sum.inr j, Sum.inr l⟩ hy).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨i, hZ⟩))) }
  have hG2_body : ∀ i, (G2_all i).bodyCarrier = Z12 i := hG2_body_raw
  have hG2_caps_sub : ∀ i, (G2_all i).capsCarrier ⊆
      ⋃ (x : Idx1 i) (y : Fin (G1 i x).stage.toThickened.genus ⊕ Fin (G1 i x).stage.toThickened.genus),
        Set.range (Δ2 ⟨i, x, y⟩).disc.framing := by
    intro i z hz
    rcases hz with hA | hB
    · rcases mem_iUnion.mp hA with ⟨j, hAA | hAB⟩
      · rcases mem_iUnion.mp hAA with ⟨l, hl⟩; exact mem_iUnion₂.mpr ⟨Sum.inl j, Sum.inl l, hl⟩
      · rcases mem_iUnion.mp hAB with ⟨l, hl⟩; exact mem_iUnion₂.mpr ⟨Sum.inl j, Sum.inr l, hl⟩
    · rcases mem_iUnion.mp hB with ⟨j, hBA | hBB⟩
      · rcases mem_iUnion.mp hBA with ⟨l, hl⟩; exact mem_iUnion₂.mpr ⟨Sum.inr j, Sum.inl l, hl⟩
      · rcases mem_iUnion.mp hBB with ⟨l, hl⟩; exact mem_iUnion₂.mpr ⟨Sum.inr j, Sum.inr l, hl⟩
  have hΔ2_bdy_in_Z12 : ∀ p : Idx2, Set.range (b2 p).map ⊆ Z12 p.1 := by
    rintro ⟨i, x, l | l⟩ z hz
    · exact hS1_sub_Z12 i x ((G1 i x).stage.toThickened.basisA_subset l hz)
    · exact hS1_sub_Z12 i x ((G1 i x).stage.toThickened.basisB_subset l hz)
  have hG2_sub_UZ : ∀ i, (G2_all i).carrier ∪ Set.range (M_raw i).disc.framing ⊆ U_open \ Z_ext := by
    intro i z hz
    rcases hz with (hbody | hcaps) | hM
    · rw [hG2_body i] at hbody; exact hG4_UZ i (Or.inl (hZ12_sub_G4 i hbody))
    · rcases mem_iUnion₂.mp (hG2_caps_sub i hcaps) with ⟨x, y, hxy⟩
      rcases hΔ2_rng ⟨i, x, y⟩ hxy with hUZ | hb
      · exact ⟨hUZ.1, fun hZ => hUZ.2 (Or.inl (Or.inl hZ))⟩
      · exact hG4_UZ i (Or.inl (hZ12_sub_G4 i (hΔ2_bdy_in_Z12 ⟨i, x, y⟩ hb)))
    · exact hM_UZ i hM
  have hG2_cpt : ∀ i, IsCompact (G2_all i).carrier := fun i => by
    refine (hG2_body i ▸ hZ12_cpt i).union ?_
    change IsCompact ((⋃ j, SmoothModelGrope4D.capsCarrier (G1' i (Sum.inl j))) ∪
      (⋃ j, SmoothModelGrope4D.capsCarrier (G1' i (Sum.inr j))))
    refine (isCompact_iUnion fun j => ?_).union (isCompact_iUnion fun j => ?_)
    · exact (isCompact_iUnion fun l => isCompact_range (Δ2 ⟨i, Sum.inl j, Sum.inl l⟩).disc.framing.continuous).union
        (isCompact_iUnion fun l => isCompact_range (Δ2 ⟨i, Sum.inl j, Sum.inr l⟩).disc.framing.continuous)
    · exact (isCompact_iUnion fun l => isCompact_range (Δ2 ⟨i, Sum.inr j, Sum.inl l⟩).disc.framing.continuous).union
        (isCompact_iUnion fun l => isCompact_range (Δ2 ⟨i, Sum.inr j, Sum.inr l⟩).disc.framing.continuous)
  have hG2_caps_disj_other : ∀ {i₁ i₂ : ι}, i₁ ≠ i₂ →
      Disjoint (G2_all i₁).capsCarrier ((G2_all i₂).bodyCarrier ∪ Set.range (M_raw i₂).disc.framing) := by
    intro i₁ i₂ hne; rw [hG2_body i₂]
    refine Disjoint.mono_left (hG2_caps_sub i₁) (disjoint_iUnion₂_left.mpr fun x y => ?_)
    rw [Set.disjoint_left]; intro z hz h2
    rcases hΔ2_rng ⟨i₁, x, y⟩ hz with hUZ | hb
    · rcases h2 with hZ2 | hM2
      · exact hUZ.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨i₂, hZ2⟩)))
      · exact hUZ.2 (Or.inr (mem_iUnion.mpr ⟨i₂, hM2⟩))
    · have hZ1 : z ∈ Z12 i₁ := hΔ2_bdy_in_Z12 ⟨i₁, x, y⟩ hb
      rcases h2 with hZ2 | hM2
      · exact Set.disjoint_left.mp (hBody_pw hne) (hZ12_sub_G4 i₁ hZ1) (hZ12_sub_G4 i₂ hZ2)
      · rcases hM2 with ⟨u, rfl⟩
        by_cases hu : (u.1 : Euc2) ∈ OpenD2
        · exact Set.disjoint_left.mp (hM_open_disj_G4 i₂ i₁) ⟨u, hu, rfl⟩ (Or.inl (hZ12_sub_G4 i₁ hZ1))
        · have hu1 : ‖(u.1 : Euc2)‖ = 1 :=
            le_antisymm (mem_closedBall_zero_iff.mp u.1.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
          let qu : attachingRegion := ⟨u, mem_sphere_zero_iff_norm.mpr hu1⟩
          exact Set.disjoint_left.mp (hBody_pw hne) (hZ12_sub_G4 i₁ hZ1)
            ((subset_union_left.trans subset_union_left)
              ((G4 i₂).stage.toThickened.bdry_subset ⟨qu, ((M_raw i₂).disc.agrees_boundary qu).symm⟩))
  have hM_open_disj_G2 : ∀ i,
      Disjoint ((M_raw i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (G2_all i).carrier := by
    intro i; refine Disjoint.union_right ?_ ?_
    · rw [hG2_body i]
      exact (hM_open_disj_G4 i i).mono_right ((hZ12_sub_G4 i).trans subset_union_left)
    · refine Disjoint.mono_right (hG2_caps_sub i) (disjoint_iUnion₂_right.mpr fun x y => ?_)
      rw [Set.disjoint_left]; intro z hzM hzΔ
      rcases hΔ2_rng ⟨i, x, y⟩ hzΔ with hUZ | hb
      · exact hUZ.2 (Or.inr (mem_iUnion.mpr ⟨i, image_subset_range _ _ hzM⟩))
      · exact Set.disjoint_left.mp (hM_open_disj_G4 i i) hzM
          (Or.inl (hZ12_sub_G4 i (hΔ2_bdy_in_Z12 ⟨i, x, y⟩ hb)))
  have hG2_body_inter_M : ∀ i, (G2_all i).bodyCarrier ∩ Set.range (M_raw i).disc.framing = Set.range (b i).map := by
    intro i; apply Subset.antisymm
    · rintro z ⟨hB, ⟨u, rfl⟩⟩
      by_cases hu : (u.1 : Euc2) ∈ OpenD2
      · exact (Set.disjoint_left.mp (hM_open_disj_G2 i) ⟨u, hu, rfl⟩ (Or.inl hB)).elim
      · have hu1 : ‖(u.1 : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.1.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
        exact ⟨⟨u, mem_sphere_zero_iff_norm.mpr hu1⟩, ((M_raw i).disc.agrees_boundary _).symm⟩
    · rintro _ ⟨qu, rfl⟩
      exact ⟨hG2_body i ▸ Or.inl (Or.inl ((G4 i).stage.toThickened.bdry_subset ⟨qu, rfl⟩)),
        ⟨qu.1, (M_raw i).disc.agrees_boundary qu⟩⟩
  have hG2_pw : Pairwise fun i₁ i₂ : ι =>
      Disjoint ((G2_all i₁).carrier ∪ Set.range (M_raw i₁).disc.framing)
        ((G2_all i₂).carrier ∪ Set.range (M_raw i₂).disc.framing) := by
    intro i₁ i₂ hne
    have hcaps_pw : Disjoint (G2_all i₁).capsCarrier (G2_all i₂).capsCarrier :=
      Disjoint.mono (hG2_caps_sub i₁) (hG2_caps_sub i₂)
        (disjoint_iUnion₂_left.mpr fun x₁ y₁ => disjoint_iUnion₂_right.mpr fun x₂ y₂ =>
          hΔ2_pw (fun h => hne (congrArg Sigma.fst h)))
    have hB_M : ∀ {a c : ι}, a ≠ c → Disjoint (G2_all a).bodyCarrier (Set.range (M_raw c).disc.framing) := by
      intro a c hac; rw [hG2_body a, Set.disjoint_left]; rintro z hzA ⟨u, rfl⟩
      by_cases hu : (u.1 : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp (hM_open_disj_G4 c a) ⟨u, hu, rfl⟩ (Or.inl (hZ12_sub_G4 a hzA))
      · have hu1 : ‖(u.1 : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.1.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
        let qu : attachingRegion := ⟨u, mem_sphere_zero_iff_norm.mpr hu1⟩
        exact Set.disjoint_left.mp (hBody_pw hac) (hZ12_sub_G4 a hzA)
          ((subset_union_left.trans subset_union_left)
            ((G4 c).stage.toThickened.bdry_subset ⟨qu, ((M_raw c).disc.agrees_boundary qu).symm⟩))
    have hB_pw : Disjoint (G2_all i₁).bodyCarrier (G2_all i₂).bodyCarrier := by
      rw [hG2_body i₁, hG2_body i₂]; exact (hBody_pw hne).mono (hZ12_sub_G4 i₁) (hZ12_sub_G4 i₂)
    refine Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_
    · exact Disjoint.union_right (Disjoint.union_right hB_pw ((hG2_caps_disj_other hne.symm).mono_right subset_union_left).symm) (hB_M hne)
    · exact Disjoint.union_right (Disjoint.union_right ((hG2_caps_disj_other hne).mono_right subset_union_left) hcaps_pw)
        ((hG2_caps_disj_other hne).mono_right subset_union_right)
    · exact Disjoint.union_right (Disjoint.union_right (hB_M hne.symm).symm ((hG2_caps_disj_other hne.symm).mono_right subset_union_right).symm) (hM_pw hne)
  have hLeaf_toIdx2 : ∀ (i : ι) (q : GropeLeafCapIndex (G2_all i)),
      ∃ p : Idx2, p.1 = i ∧
        (gropeLeafCap (G2_all i) q).disc.framing = (Δ2 p).disc.framing ∧
        (gropeLeafCap (G2_all i) q).disc.core = (Δ2 p).disc.core ∧
        discCoreMap4D (gropeLeafCap (G2_all i) q).disc = discCoreMap4D (Δ2 p).disc ∧
        discSelfInterSignSum orient (gropeLeafCap (G2_all i) q).disc = discSelfInterSignSum orient (Δ2 p).disc := by
    rintro i ⟨j, ⟨l, ⟨⟩ | ⟨⟩⟩ | ⟨l, ⟨⟩ | ⟨⟩⟩⟩
    · exact ⟨⟨i, Sum.inl j, Sum.inl l⟩, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨⟨i, Sum.inl j, Sum.inr l⟩, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨⟨i, Sum.inr j, Sum.inl l⟩, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨⟨i, Sum.inr j, Sum.inr l⟩, rfl, rfl, rfl, rfl, rfl⟩
  have hLeaf_pw : ∀ i : ι, Pairwise fun q₁ q₂ : GropeLeafCapIndex (G2_all i) =>
      Disjoint (Set.range (gropeLeafCap (G2_all i) q₁).disc.framing)
        (Set.range (gropeLeafCap (G2_all i) q₂).disc.framing) := by
    intro i
    rintro ⟨j₁, ⟨l₁, ⟨⟩ | ⟨⟩⟩ | ⟨l₁, ⟨⟩ | ⟨⟩⟩⟩ ⟨j₂, ⟨l₂, ⟨⟩ | ⟨⟩⟩ | ⟨l₂, ⟨⟩ | ⟨⟩⟩⟩ hne <;>
      exact hΔ2_pw (fun h => hne (by
        have h2 := eq_of_heq (Sigma.mk.inj h).2
        have hj := congrArg Sigma.fst h2
        have hl := (Sigma.mk.inj h2).2
        first
        | (cases Sum.inl.inj hj; have hl' := eq_of_heq hl; cases Sum.inl.inj hl'; rfl)
        | (cases Sum.inl.inj hj; have hl' := eq_of_heq hl; cases Sum.inr.inj hl'; rfl)
        | (cases Sum.inr.inj hj; have hl' := eq_of_heq hl; cases Sum.inl.inj hl'; rfl)
        | (cases Sum.inr.inj hj; have hl' := eq_of_heq hl; cases Sum.inr.inj hl'; rfl)
        | (cases Sum.inl.inj hj; have hl' := eq_of_heq hl; exact absurd hl' (by simp))
        | (cases Sum.inr.inj hj; have hl' := eq_of_heq hl; exact absurd hl' (by simp))
        | exact absurd hj (by simp)))
  refine ⟨G2_all, hG2_sub_UZ, fun i => hG2_body i ▸ hZ12_sub_G4 i, hG2_cpt,
    hM_open_disj_G2, hG2_body_inter_M, hG2_pw, fun i => ⟨hLeaf_pw i, fun q => ?_, fun q x y hxy hEq => ?_,
    fun q => ?_, fun q x y z h1 h2 h3 hEq => ?_, fun q => ?_⟩⟩
  · obtain ⟨p, _, hfr, -, -, -⟩ := hLeaf_toIdx2 i q
    rw [hfr, hG2_body i]
    exact Set.disjoint_left.mpr fun _ hy hZ => (hΔ2_open p hy).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨i, hZ⟩)))
  · obtain ⟨p, -, -, hcore, hcm, -⟩ := hLeaf_toIdx2 i q
    rw [hcore] at hEq; rw [hcm]; exact hΔ2_sign p x y hxy hEq
  · obtain ⟨p, -, -, hcore, -, -⟩ := hLeaf_toIdx2 i q
    simpa only [hcore] using hΔ2_fin p
  · obtain ⟨p, -, -, hcore, -, -⟩ := hLeaf_toIdx2 i q
    rw [hcore] at hEq ⊢; exact hΔ2_nt p x y z h1 h2 h3 hEq
  · obtain ⟨p, -, -, -, -, hbal⟩ := hLeaf_toIdx2 i q
    rw [hbal]; exact hΔ2_bal p

set_option maxHeartbeats 1200000 in
/-- **Balanced Height-2 + Height-0 Lemma 18.2 Dual Splitter (`p1bStep3_uniEng_split_height4_to_balanced_height2_and_height0`)**:
Splits ANY height-4 punctured sphere-like grope `(T4, D_merid)` inside `U_open \ Z_ext` into:
- `N2` strictly pairwise-disjoint height-2 capped gropes `(G2 q, M2 q)` whose `gropeLeafCap`s are
  pairwise full-framing-disjoint, open-interior-body-disjoint, self-transverse, finite-DP,
  triple-free, AND **BALANCED (`discSelfInterSignSum orient (gropeLeafCap (G2 q) i).disc = 0`)**!
- `N0` strictly pairwise-disjoint **BALANCED** height-0 dual caps `(Δ0 r, M0 r)`, ALSO strictly
  disjoint from ALL `N2` height-2 gropes `(G2 q, M2 q)`! -/
theorem p1bStep3_uniEng_split_height4_to_balanced_height2_and_height0
    (orient : SmoothOrientation4D M)
    {K : Set M} {b_link : FramedDiskBoundary M K}
    (T4 : SmoothModelGrope4D b_link 4)
    (D_merid : SmoothCap4D b_link) (hM_inj : Function.Injective D_merid.disc.framing)
    (hM_open_disj_T : Disjoint (D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      T4.carrier)
    (hT_openCaps_disj_M : Disjoint T4.openCapsCarrier (Set.range D_merid.disc.framing))
    (U_open : Set M) (hU_open : IsOpen U_open) (hU_K : Disjoint U_open K)
    (Z_ext : Set M) (hZ_cl : IsClosed Z_ext)
    (hT_UZ : T4.carrier ⊆ U_open \ Z_ext)
    (hM_UZ : Set.range D_merid.disc.framing ⊆ U_open \ Z_ext)
    (N2 N0 : ℕ) :
    ∃ (α2 : Fin N2 → ℝ) (α0 : Fin N0 → ℝ) (ρ : ℝ)
      (hα2 : ∀ q, |α2 q| ≤ 1 / 16) (hα0 : ∀ r, |α0 r| ≤ 1 / 16)
      (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32)
      (G2 : ∀ q : Fin N2, SmoothModelGrope4D (b_link.subDisc (hα2 q) hρ0 hρ32) 2)
      (M2 : ∀ q : Fin N2, SmoothCap4D (b_link.subDisc (hα2 q) hρ0 hρ32))
      (Δ0 : ∀ r : Fin N0, SmoothCap4D (b_link.subDisc (hα0 r) hρ0 hρ32))
      (M0 : ∀ r : Fin N0, SmoothCap4D (b_link.subDisc (hα0 r) hρ0 hρ32)),
      (∀ q, (G2 q).carrier ∪ Set.range (M2 q).disc.framing ⊆ U_open \ Z_ext) ∧
      (∀ r, Set.range (Δ0 r).disc.framing ∪ Set.range (M0 r).disc.framing ⊆ U_open \ Z_ext) ∧
      (∀ q, (G2 q).bodyCarrier ⊆ T4.bodyCarrier) ∧
      (∀ q, Set.range (M2 q).disc.framing ⊆ Set.range D_merid.disc.framing ∧
        Function.Injective (M2 q).disc.framing ∧
        (∀ u : ClosedD2, (M2 q).disc.core u = (D_merid.subCap (hα2 q) hρ0 hρ32).disc.core u) ∧
        Disjoint ((M2 q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (G2 q).carrier ∧
        (G2 q).bodyCarrier ∩ Set.range (M2 q).disc.framing =
          Set.range (b_link.subDisc (hα2 q) hρ0 hρ32).map) ∧
      (∀ r, Set.range (M0 r).disc.framing ⊆ Set.range D_merid.disc.framing ∧
        Function.Injective (M0 r).disc.framing ∧
        (∀ u : ClosedD2, (M0 r).disc.core u = (D_merid.subCap (hα0 r) hρ0 hρ32).disc.core u) ∧
        Disjoint ((Δ0 r).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          ((M0 r).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})) ∧
      Pairwise (fun q₁ q₂ : Fin N2 =>
        Disjoint ((G2 q₁).carrier ∪ Set.range (M2 q₁).disc.framing)
          ((G2 q₂).carrier ∪ Set.range (M2 q₂).disc.framing)) ∧
      Pairwise (fun r₁ r₂ : Fin N0 =>
        Disjoint (Set.range (Δ0 r₁).disc.framing ∪ Set.range (M0 r₁).disc.framing)
          (Set.range (Δ0 r₂).disc.framing ∪ Set.range (M0 r₂).disc.framing)) ∧
      (∀ (q : Fin N2) (r : Fin N0),
        Disjoint ((G2 q).carrier ∪ Set.range (M2 q).disc.framing)
          (Set.range (Δ0 r).disc.framing ∪ Set.range (M0 r).disc.framing)) ∧
      (∀ q : Fin N2,
        Pairwise (fun i j : GropeLeafCapIndex (G2 q) =>
          Disjoint (Set.range (gropeLeafCap (G2 q) i).disc.framing)
            (Set.range (gropeLeafCap (G2 q) j).disc.framing)) ∧
        (∀ i : GropeLeafCapIndex (G2 q),
          Disjoint ((gropeLeafCap (G2 q) i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
            (G2 q).bodyCarrier) ∧
        (∀ (i : GropeLeafCapIndex (G2 q)) (x y : ClosedD2), x ≠ y →
          (gropeLeafCap (G2 q) i).disc.core x = (gropeLeafCap (G2 q) i).disc.core y →
          manifoldTransverseSign4D orient (discCoreMap4D (gropeLeafCap (G2 q) i).disc)
            (discCoreMap4D (gropeLeafCap (G2 q) i).disc) x.1 y.1 ≠ 0) ∧
        (∀ i : GropeLeafCapIndex (G2 q),
          {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
            (gropeLeafCap (G2 q) i).disc.core p.1 = (gropeLeafCap (G2 q) i).disc.core p.2}.Finite) ∧
        (∀ (i : GropeLeafCapIndex (G2 q)) (x y z : ClosedD2),
          x ≠ y → x ≠ z → y ≠ z →
          (gropeLeafCap (G2 q) i).disc.core x = (gropeLeafCap (G2 q) i).disc.core y →
          (gropeLeafCap (G2 q) i).disc.core x ≠ (gropeLeafCap (G2 q) i).disc.core z) ∧
        (∀ i : GropeLeafCapIndex (G2 q),
          discSelfInterSignSum orient (gropeLeafCap (G2 q) i).disc = 0)) ∧
      (∀ (r : Fin N0) (x y : ClosedD2), x ≠ y → (Δ0 r).disc.core x = (Δ0 r).disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D (Δ0 r).disc) (discCoreMap4D (Δ0 r).disc) x.1 y.1 ≠ 0) ∧
      (∀ r : Fin N0, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Δ0 r).disc.core p.1 = (Δ0 r).disc.core p.2}.Finite) ∧
      (∀ (r : Fin N0) (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
        (Δ0 r).disc.core x = (Δ0 r).disc.core y → (Δ0 r).disc.core x ≠ (Δ0 r).disc.core z) ∧
      (∀ r : Fin N0, discSelfInterSignSum orient (Δ0 r).disc = 0) := by
  classical
  have : CompactSpace StandardHandle := inferInstance
  let N : ℕ := N2 + N0
  let B : ℝ := gropeShiftBound 4
  have hB_pos : 0 < B := by dsimp [B, gropeShiftBound]; positivity
  let step : ℝ := B / ((N : ℝ) + 1)
  have hstep_pos : 0 < step := div_pos hB_pos (by positivity)
  let α : Fin N → ℝ := fun q => ((q.1 : ℝ) + 1) * step - B / 2
  have hα_gb : ∀ q : Fin N, |α q| ≤ B := fun q => by
    dsimp only [α, step]
    have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := Nat.cast_nonneg q.1
    have hqN : ((q.1 : ℝ) + 1) ≤ (N : ℝ) + 1 := by
      have : (q.1 : ℝ) < (N : ℝ) := Nat.cast_lt.mpr q.2; linarith
    have hmul_le : ((q.1 : ℝ) + 1) * (B / ((N : ℝ) + 1)) ≤ B := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    have hmul_pos : 0 ≤ ((q.1 : ℝ) + 1) * (B / ((N : ℝ) + 1)) := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hα : ∀ q : Fin N, |α q| ≤ 1 / 16 := fun q =>
    ((hα_gb q).trans (gropeShiftBound_le_200 4)).trans (by norm_num)
  let ρ : ℝ := min (step / 6) (1 / 32)
  have hρ0 : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρ32 : ρ ≤ 1 / 32 := min_le_right _ _
  have hsep : ∀ {q₁ q₂ : Fin N}, q₁ ≠ q₂ → 5 * ρ ≤ |α q₁ - α q₂| := fun {q₁ q₂} hne => by
    have hneN : q₁.1 ≠ q₂.1 := fun h => hne (Fin.ext h)
    have hdiff : α q₁ - α q₂ = ((q₁.1 : ℝ) - (q₂.1 : ℝ)) * step := by dsimp only [α]; ring
    rw [hdiff, abs_mul, abs_of_pos hstep_pos]
    have hge1 : (1 : ℝ) ≤ |(q₁.1 : ℝ) - (q₂.1 : ℝ)| := by
      rcases lt_or_gt_of_ne hneN with hlt | hgt
      · have : (q₁.1 : ℝ) + 1 ≤ (q₂.1 : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (q₂.1 : ℝ) + 1 ≤ (q₁.1 : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    have hρ_le : ρ ≤ step / 6 := min_le_left _ _
    nlinarith only [hge1, hρ_le, hstep_pos]
  let b_q (q : Fin N) : FramedDiskBoundary M K := b_link.subDisc (hα q) hρ0 hρ32
  let T_copy (q : Fin N) : SmoothModelGrope4D (b_q q) 4 :=
    (SmoothModelGrope4D.subGrope T4 (hα_gb q) hρ0 hρ32).1
  have hTc_body : ∀ q, (T_copy q).bodyCarrier ⊆ T4.bodyCarrier := fun q =>
    (SmoothModelGrope4D.subGrope T4 (hα_gb q) hρ0 hρ32).2.1
  have hTc_caps : ∀ q, (T_copy q).capsCarrier ⊆ T4.capsCarrier := fun q =>
    (SmoothModelGrope4D.subGrope T4 (hα_gb q) hρ0 hρ32).2.2.1
  have hTc_open : ∀ q, (T_copy q).openCapsCarrier ⊆ T4.openCapsCarrier := fun q =>
    (SmoothModelGrope4D.subGrope T4 (hα_gb q) hρ0 hρ32).2.2.2.1
  have hTc_carrier : ∀ q, (T_copy q).carrier ⊆ T4.carrier := fun q =>
    union_subset_union (hTc_body q) (hTc_caps q)
  have hTc_pw : Pairwise fun q₁ q₂ : Fin N => Disjoint (T_copy q₁).bodyCarrier (T_copy q₂).bodyCarrier :=
    fun q₁ q₂ hne => SmoothModelGrope4D.subGrope_body_disjoint T4 (hα_gb q₁) (hα_gb q₂) hρ0 hρ32 (hsep hne)
  let M_raw (q : Fin N) : SmoothCap4D (b_q q) := D_merid.subCap (hα q) hρ0 hρ32
  have hMraw_rng : ∀ q, Set.range (M_raw q).disc.framing ⊆ Set.range D_merid.disc.framing :=
    fun q => D_merid.subCap_range_subset (hα q) hρ0 hρ32
  have hMraw_open : ∀ q, (M_raw q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
    fun q => (uniEng03_subCap_open_and_inj D_merid hM_inj (hα q) hρ0 hρ32).1
  have hMraw_inj : ∀ q, Function.Injective (M_raw q).disc.framing :=
    fun q => (uniEng03_subCap_open_and_inj D_merid hM_inj (hα q) hρ0 hρ32).2
  have hMraw_pw : Pairwise fun q₁ q₂ : Fin N =>
      Disjoint (Set.range (M_raw q₁).disc.framing) (Set.range (M_raw q₂).disc.framing) := by
    intro q₁ q₂ hne; rw [Set.disjoint_left]; rintro _ ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
    have hEqH := hM_inj hEq.symm
    have hy : Real.sin (α q₁) + ρ * (p₁.2 : Euc2) 1 = Real.sin (α q₂) + ρ * (p₂.2 : Euc2) 1 := by
      have := congrArg (fun p : StandardHandle => (p.2 : Euc2) 1) hEqH
      simpa [Matrix.cons_val_one] using this
    have hw1 : |(p₁.2 : Euc2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p₁.2.1 1).trans (mem_closedBall_zero_iff.mp p₁.2.2)
    have hw2 : |(p₂.2 : Euc2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p₂.2.1 1).trans (mem_closedBall_zero_iff.mp p₂.2.2)
    have h1 : |(Real.sin (α q₁) + ρ * (p₁.2 : Euc2) 1) - Real.sin (α q₁)| ≤ 2 * ρ := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hρ0]; nlinarith only [hw1, hρ0]
    have h2 : |(Real.sin (α q₂) + ρ * (p₂.2 : Euc2) 1) - Real.sin (α q₂)| ≤ 2 * ρ := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hρ0]; nlinarith only [hw2, hρ0]
    exact sin_band_disjoint (hα q₁) (hα q₂) hρ0 (hsep hne) h1 (hy ▸ h2)
  obtain ⟨G2_all, hG2all_sub_UZ, hG2all_body_Tc, hG2all_cpt, hMraw_open_disj_G2all,
      hG2all_body_inter_M, hG2all_pw, hLeaf_all⟩ :=
    uniEng03_contract_opaque_height4_family_with_merid orient T_copy M_raw hTc_pw
      (fun q₁ q₂ => (uniEng03_openCaps_disj_body T4).mono (hTc_open q₁) (hTc_body q₂))
      hMraw_pw
      (fun q₁ q₂ => hM_open_disj_T.mono (hMraw_open q₁) (hTc_carrier q₂))
      (fun q₁ q₂ => hT_openCaps_disj_M.mono (hTc_open q₁) (hMraw_rng q₂))
      U_open hU_open hU_K Z_ext hZ_cl
      (fun q => (hTc_carrier q).trans hT_UZ)
      (fun q => (hMraw_rng q).trans hM_UZ)
  let i2 : Fin N2 → Fin N := Fin.castAdd N0
  let i0 : Fin N0 → Fin N := Fin.natAdd N2
  have hi2_inj : Function.Injective i2 := Fin.castAdd_injective N2 N0
  have hi0_inj : Function.Injective i0 := fun a b h => Fin.ext (by
    have hval := congrArg Fin.val h; simp only [i0, Fin.val_natAdd] at hval; omega)
  have hi2_ne_i0 : ∀ (q : Fin N2) (r : Fin N0), i2 q ≠ i0 r := fun q r h => by
    have hval := congrArg Fin.val h
    simp only [i2, i0, Fin.val_castAdd, Fin.val_natAdd] at hval; omega
  let Z_for0 : Set M :=
    Z_ext ∪
      (⋃ q : Fin N2, (G2_all (i2 q)).carrier ∪ Set.range (M_raw (i2 q)).disc.framing) ∪
      (⋃ r : Fin N0, Set.range (M_raw (i0 r)).disc.framing)
  have hZfor0_cl : IsClosed Z_for0 :=
    (hZ_cl.union (isCompact_iUnion fun q : Fin N2 =>
      (hG2all_cpt (i2 q)).union (isCompact_range (M_raw (i2 q)).disc.framing.continuous)).isClosed).union
      (isCompact_iUnion fun r : Fin N0 => isCompact_range (M_raw (i0 r)).disc.framing.continuous).isClosed
  have hG0_UZ : ∀ r : Fin N0, (G2_all (i0 r)).carrier \ Set.range (b_q (i0 r)).map ⊆ U_open \ Z_for0 := by
    intro r z ⟨hzC, hznb⟩
    have hUZ := hG2all_sub_UZ (i0 r) (Or.inl hzC)
    refine ⟨hUZ.1, ?_⟩
    rintro ((hZ | hG2) | hM0)
    · exact hUZ.2 hZ
    · rcases mem_iUnion.mp hG2 with ⟨q, hq⟩
      exact Set.disjoint_left.mp (hG2all_pw (hi2_ne_i0 q r)) hq (Or.inl hzC)
    · rcases mem_iUnion.mp hM0 with ⟨r', hr'⟩
      by_cases hrr' : r = r'
      · subst hrr'
        rcases hr' with ⟨u, rfl⟩
        by_cases hu : (u.1 : Euc2) ∈ OpenD2
        · exact Set.disjoint_left.mp (hMraw_open_disj_G2all (i0 r)) ⟨u, hu, rfl⟩ hzC
        · have hu1 : ‖(u.1 : Euc2)‖ = 1 :=
            le_antisymm (mem_closedBall_zero_iff.mp u.1.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
          exact hznb ⟨⟨u, mem_sphere_zero_iff_norm.mpr hu1⟩, ((M_raw (i0 r)).disc.agrees_boundary _).symm⟩
      · exact Set.disjoint_left.mp (hG2all_pw (hi0_inj.ne hrr')) (Or.inl hzC) (Or.inr hr')
  obtain ⟨Δ0, _, _, _, hΔ0_open, hΔ0_rng, hΔ0_pw, hΔ0_sign, hΔ0_fin, hΔ0_nt, hΔ0_bal⟩ :=
    p1bStep3_height2_family_balanced_contract orient (fun r : Fin N0 => G2_all (i0 r))
      (fun r₁ r₂ hne => (hG2all_pw (hi0_inj.ne hne)).mono
        (subset_union_left.trans subset_union_left) (subset_union_left.trans subset_union_left))
      (fun r₁ r₂ => by
        by_cases hrr : r₁ = r₂
        · subst hrr; exact uniEng03_openCaps_disj_body (G2_all (i0 r₁))
        · exact (hG2all_pw (hi0_inj.ne hrr)).mono
            (((uniEng03_openCaps_sub_caps (G2_all (i0 r₁))).trans subset_union_right).trans subset_union_left)
            (subset_union_left.trans subset_union_left))
      U_open hU_open hU_K Z_for0 hZfor0_cl hG0_UZ
  let α2 : Fin N2 → ℝ := fun q => α (i2 q)
  let α0 : Fin N0 → ℝ := fun r => α (i0 r)
  have hα2 : ∀ q, |α2 q| ≤ 1 / 16 := fun q => hα (i2 q)
  have hα0 : ∀ r, |α0 r| ≤ 1 / 16 := fun r => hα (i0 r)
  let G2 : ∀ q : Fin N2, SmoothModelGrope4D (b_link.subDisc (hα2 q) hρ0 hρ32) 2 := fun q => G2_all (i2 q)
  let M2 : ∀ q : Fin N2, SmoothCap4D (b_link.subDisc (hα2 q) hρ0 hρ32) := fun q => M_raw (i2 q)
  let M0 : ∀ r : Fin N0, SmoothCap4D (b_link.subDisc (hα0 r) hρ0 hρ32) := fun r => M_raw (i0 r)
  refine ⟨α2, α0, ρ, hα2, hα0, hρ0, hρ32, G2, M2, Δ0, M0,
    fun q => hG2all_sub_UZ (i2 q), ?_, fun q => (hG2all_body_Tc (i2 q)).trans (hTc_body (i2 q)),
    fun q => ⟨hMraw_rng (i2 q), hMraw_inj (i2 q), fun _ => rfl, hMraw_open_disj_G2all (i2 q), hG2all_body_inter_M (i2 q)⟩,
    ?_, fun q₁ q₂ hne => hG2all_pw (hi2_inj.ne hne), ?_, ?_,
    fun q => hLeaf_all (i2 q), hΔ0_sign, hΔ0_fin, hΔ0_nt, hΔ0_bal⟩
  · intro r z hz
    rcases hz with hΔ | hM
    · rcases hΔ0_rng r hΔ with hUZ | hb
      · exact ⟨hUZ.1, fun hZ => hUZ.2 (Or.inl (Or.inl hZ))⟩
      · exact hM_UZ (hMraw_rng (i0 r) (by rcases hb with ⟨p, rfl⟩; exact ⟨p.1, (M_raw (i0 r)).disc.agrees_boundary p⟩))
    · exact hM_UZ (hMraw_rng (i0 r) hM)
  · intro r
    refine ⟨hMraw_rng (i0 r), hMraw_inj (i0 r), fun _ => rfl, ?_⟩
    rw [Set.disjoint_left]; intro z hzΔ hzM
    exact (hΔ0_open r hzΔ).2 (Or.inr (mem_iUnion.mpr ⟨r, image_subset_range _ _ hzM⟩))
  · intro r₁ r₂ hne
    have hΔ1_M2 : Disjoint (Set.range (Δ0 r₁).disc.framing) (Set.range (M0 r₂).disc.framing) := by
      rw [Set.disjoint_left]; intro z hzΔ hzM
      rcases hΔ0_rng r₁ hzΔ with hUZ | hb
      · exact hUZ.2 (Or.inr (mem_iUnion.mpr ⟨r₂, hzM⟩))
      · rcases hb with ⟨p, rfl⟩
        exact Set.disjoint_left.mp (hMraw_pw (hi0_inj.ne hne))
          ⟨p.1, (M_raw (i0 r₁)).disc.agrees_boundary p⟩ hzM
    have hΔ2_M1 : Disjoint (Set.range (M0 r₁).disc.framing) (Set.range (Δ0 r₂).disc.framing) := by
      rw [Set.disjoint_left]; intro z hzM hzΔ
      rcases hΔ0_rng r₂ hzΔ with hUZ | hb
      · exact hUZ.2 (Or.inr (mem_iUnion.mpr ⟨r₁, hzM⟩))
      · rcases hb with ⟨p, rfl⟩
        exact Set.disjoint_left.mp (hMraw_pw (hi0_inj.ne hne))
          hzM ⟨p.1, (M_raw (i0 r₂)).disc.agrees_boundary p⟩
    exact Disjoint.union_left (Disjoint.union_right (hΔ0_pw hne) hΔ1_M2)
      (Disjoint.union_right hΔ2_M1 (hMraw_pw (hi0_inj.ne hne)))
  · intro q r
    have hG2_Δ0 : Disjoint ((G2 q).carrier ∪ Set.range (M2 q).disc.framing) (Set.range (Δ0 r).disc.framing) := by
      rw [Set.disjoint_left]; intro z hzG hzΔ
      rcases hΔ0_rng r hzΔ with hUZ | hb
      · exact hUZ.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨q, hzG⟩)))
      · rcases hb with ⟨p, rfl⟩
        exact Set.disjoint_left.mp (hG2all_pw (hi2_ne_i0 q r)) hzG
          (Or.inr ⟨p.1, (M_raw (i0 r)).disc.agrees_boundary p⟩)
    exact Disjoint.union_right hG2_Δ0 ((hG2all_pw (hi2_ne_i0 q r)).mono_right subset_union_right)

end BalancedHeight2And0Split

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniEng_split_height4_to_balanced_height2_and_height0
