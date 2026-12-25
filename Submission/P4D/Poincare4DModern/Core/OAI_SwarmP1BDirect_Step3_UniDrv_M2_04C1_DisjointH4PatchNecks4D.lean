import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDrv_M2_04B_PatchMultiTubeAndCopies4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_P181_02B_LocalL175AndRaise4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_03_Step1Assembly4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Prop. 18.1 Step 1 Piece 2 Engine 2 (`M2_04C1`):
# Disjoint-Carrier Height-4 Patch Necks/Gropes & Isolated Stage-(3,4) Room Extractor
(`OAI_SwarmP1BDirect_Step3_UniDrv_M2_04C1_DisjointH4PatchNecks4D`)

Provides three reusable, interface-independent engines closing the Stage-(3,4) room-isolation
bottleneck of BKKPR Proposition 18.1 Step 1 Piece 2 (`P1BStep3Step1Piece2V2Data`):

1. **Height-4 Grope Carrier Utilities**:
   - `m2_04c1_openCaps_disj_body`, `m2_04c1_isCompact_capsCarrier`, `m2_04c1_isCompact_carrier`,
     `m2_04c1_carrier_disj_K`, `m2_04c1_sub2_sdiff_disj_stage12`.
2. **`M2PatchDisjointH4TubeData` & `p1bStep3_uniDrv_patch_disjointCarrier_h4_necks_and_gropes`**:
   Given an embedded planar disc `F_patch : CInfFramedDisc b_F`, a height-3 exterior grope
   `T_ext3 : SmoothModelGrope4D b_ext 3` inside a clean open room `U_A1`, and an embedded meridian
   disc `D_ext : SmoothCap4D b_ext` hitting `F_patch.core` uniquely & 4D-transversely at `(0, u₀)`:
   - raises `T_ext3` from height `3 → 4` inside `U_A1 \ range D_ext.disc.framing`
     (`UniEng_P181_02B.p1bStep3_uniEng_raise_height3_to_height4_local`);
   - extracts `m` parallel copies `(D_e k, T_e k)` hitting `F_patch.core` off `range u_s`
     (`M2_04B.p1bStep3_uniDrv_patch_parallelCopies`);
   - contracts all Stage-(3,4) height-2 sub-gropes of all `T_e k` simultaneously inside
     `U_A1 \ (Z_De ∪ ⋃ stage12Body)` (`Close3A_01.p1bStep3_height2_family_balanced_contract`) and
     grafts via `Close3A_03.step1GraftHeight4Caps` to obtain `m` height-2 gropes `G2 k` whose
     **entire carriers** `(G2 k).carrier` are pairwise disjoint inside `U_A1`;
   - separates `(G2 k).carrier` into pairwise-disjoint open rooms `V_copy k ⊆ U_A1` and raises each
     `G2 k` from height `2 → 4` inside `V_copy k \ Z_De`
     (`UniEng_P181_02B.p1bStep3_uniEng_raise_height2_to_height4_local`), producing `m` height-4
     gropes `T_e4 k` with **pairwise-disjoint full carriers `(T_e4 k).carrier ⊆ V_copy k ⊆ U_A1`**;
   - builds matched 4D tube necks `φ_tube k` (`M2_04A.p1bStep3_uniDrv_patch_build_matched_necks`) and
     glues `T_e4 k` (`step1_thin_meridAnnulus_clear_core` + `step1_meridAnnulus_glue_grope`) into
     `m` height-4 target gropes `G_tgt k` with **pairwise-disjoint full carriers
     `(G_tgt k).carrier` (`bodyCarrier` AND `capsCarrier`)**!
3. **`p1bStep3_uniDrv_isolated_rooms_of_disjointCarriers_h4`**:
   Turns ANY locally finite, pairwise carrier-disjoint family `G4 : ∀ a : A, SmoothModelGrope4D (b a) 4`
   inside open control neighborhoods `Ω_ctrl a` (avoiding closed `Z_all` outside `range (b a).map`)
   directly into pairwise-disjoint isolated open rooms `R_room : A → Set M` satisfying EVERY room
   axiom of `P1BStep3Step1Piece2V2Data` (`hR_open`, `hR_obs`, `hR_pw`, `hR_disj_Z`, `hR_disj_stage12`,
   `hSub2_in_room`, `hR_sub_ctrl`, `hRoom_fin`)!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Topology Real BigOperators

open private step1Stage12Body step1Stage12Body_sub_body
  step1Sub2_body_sub_G4 step1Sub2_openCaps_sub_G4 step1Sub2_bdy_sub_stage12
  step1Sub2_body_pw_same step1GraftHeight4Caps step1GraftHeight4Caps_body
  step1GraftHeight4Caps_caps_sub from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_03_Step1Assembly4D

section GropeCarrierUtils

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Every `SmoothModelGrope4D` has `openCapsCarrier` disjoint from `bodyCarrier`. -/
lemma m2_04c1_openCaps_disj_body {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h),
      Disjoint (SmoothModelGrope4D.openCapsCarrier G) (SmoothModelGrope4D.bodyCarrier G)
  | 0, _, C => C.open_disj_bdy
  | _ + 1, _, G =>
    Disjoint.union_left
      (disjoint_iUnion_left.mpr fun j => G.child_openCaps_disj_body (Sum.inl j))
      (disjoint_iUnion_left.mpr fun j => G.child_openCaps_disj_body (Sum.inr j))

/-- Every `SmoothModelGrope4D` has compact `capsCarrier`. -/
lemma m2_04c1_isCompact_capsCarrier {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h),
      IsCompact (SmoothModelGrope4D.capsCarrier G)
  | 0, _, C => by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have : CompactSpace StandardHandle := inferInstance
    exact isCompact_range C.disc.framing.continuous
  | _ + 1, _, G =>
    (isCompact_iUnion fun j => m2_04c1_isCompact_capsCarrier (G.childA j)).union
      (isCompact_iUnion fun j => m2_04c1_isCompact_capsCarrier (G.childB j))

/-- Every `SmoothModelGrope4D` has compact full `carrier`. -/
lemma m2_04c1_isCompact_carrier {K : Set M} {h : ℕ} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b h) : IsCompact G.carrier :=
  (SmoothModelGrope4D.isCompact_bodyCarrier G).union (m2_04c1_isCompact_capsCarrier G)

/-- Every `SmoothModelGrope4D` has `bodyCarrier` disjoint from `K`. -/
lemma m2_04c1_body_disj_K {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h),
      Disjoint (SmoothModelGrope4D.bodyCarrier G) K
  | 0, b, _ => b.disjoint_obstacle
  | _ + 1, _, G =>
    ((G.stage.toThickened.disjoint_K).union_left
      (disjoint_iUnion_left.mpr fun j => m2_04c1_body_disj_K (G.childA j))).union_left
      (disjoint_iUnion_left.mpr fun j => m2_04c1_body_disj_K (G.childB j))

/-- Every `SmoothModelGrope4D` has `capsCarrier` disjoint from `K`. -/
lemma m2_04c1_caps_disj_K {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h),
      Disjoint (SmoothModelGrope4D.capsCarrier G) K
  | 0, _, C => C.disc.disjoint_K
  | _ + 1, _, G =>
    (disjoint_iUnion_left.mpr fun j => m2_04c1_caps_disj_K (G.childA j)).union_left
      (disjoint_iUnion_left.mpr fun j => m2_04c1_caps_disj_K (G.childB j))

/-- Every `SmoothModelGrope4D` has full `carrier` disjoint from `K`. -/
lemma m2_04c1_carrier_disj_K {K : Set M} {h : ℕ} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b h) : Disjoint G.carrier K :=
  (m2_04c1_body_disj_K G).union_left (m2_04c1_caps_disj_K G)

/-- Every Stage-(3,4) height-2 sub-grope of `G4 : SmoothModelGrope4D b 4` minus its attaching
boundary is disjoint from `step1Stage12Body G4`. -/
lemma m2_04c1_sub2_sdiff_disj_stage12 {K : Set M} {b : FramedDiskBoundary M K}
    (G4 : SmoothModelGrope4D b 4) (q : Step1Height4Sub2Idx G4) :
    Disjoint ((step1Height4Sub2Grope G4 q).carrier \ Set.range (step1Height4Sub2Bdy G4 q).map)
      (step1Stage12Body G4) := by
  rw [Set.disjoint_left]
  intro y ⟨hyCar, hyNb⟩ hy12
  have hyBO : y ∈ (step1Height4Sub2Grope G4 q).bodyCarrier ∨
      y ∈ (step1Height4Sub2Grope G4 q).openCapsCarrier := by
    rcases hyCar with hyB | hyC
    · exact Or.inl hyB
    · rcases l17_5_grope_caps_sub_open_union_body (step1Height4Sub2Grope G4 q) hyC with hyO | hyB
      · exact Or.inr hyO
      · exact Or.inl hyB
  rcases hyBO with hyB | hyO
  · rcases q with ⟨j | j, l | l⟩
    · have hyChild : y ∈ SmoothModelGrope4D.bodyCarrier (G4.childA j) :=
        Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hyB⟩))
      rcases hy12 with (hySt | hyA) | hyB'
      · have hySt2 : y ∈ (G4.childA j).stage.toThickened.thickening :=
          (G4.childA j).stage.toThickened.bdry_subset ((G4.childA_inter_stage j).subset ⟨hyChild, hySt⟩)
        exact hyNb (((G4.childA j).childA_inter_stage l).subset ⟨hyB, hySt2⟩)
      · rcases mem_iUnion.mp hyA with ⟨j', hj'⟩
        by_cases hjj : j' = j
        · subst hjj; exact hyNb (((G4.childA j').childA_inter_stage l).subset ⟨hyB, hj'⟩)
        · exact Set.disjoint_left.mp (G4.child_body_pw (show (Sum.inl j : _ ⊕ _) ≠ Sum.inl j' from fun h => hjj (Sum.inl.inj h).symm))
            hyChild (Or.inl (Or.inl hj'))
      · rcases mem_iUnion.mp hyB' with ⟨j', hj'⟩
        exact Set.disjoint_left.mp (G4.child_body_pw (show (Sum.inl j : _ ⊕ _) ≠ Sum.inr j' from Sum.inl_ne_inr))
          hyChild (Or.inl (Or.inl hj'))
    · have hyChild : y ∈ SmoothModelGrope4D.bodyCarrier (G4.childA j) :=
        Or.inr (mem_iUnion.mpr ⟨l, hyB⟩)
      rcases hy12 with (hySt | hyA) | hyB'
      · have hySt2 : y ∈ (G4.childA j).stage.toThickened.thickening :=
          (G4.childA j).stage.toThickened.bdry_subset ((G4.childA_inter_stage j).subset ⟨hyChild, hySt⟩)
        exact hyNb (((G4.childA j).childB_inter_stage l).subset ⟨hyB, hySt2⟩)
      · rcases mem_iUnion.mp hyA with ⟨j', hj'⟩
        by_cases hjj : j' = j
        · subst hjj; exact hyNb (((G4.childA j').childB_inter_stage l).subset ⟨hyB, hj'⟩)
        · exact Set.disjoint_left.mp (G4.child_body_pw (show (Sum.inl j : _ ⊕ _) ≠ Sum.inl j' from fun h => hjj (Sum.inl.inj h).symm))
            hyChild (Or.inl (Or.inl hj'))
      · rcases mem_iUnion.mp hyB' with ⟨j', hj'⟩
        exact Set.disjoint_left.mp (G4.child_body_pw (show (Sum.inl j : _ ⊕ _) ≠ Sum.inr j' from Sum.inl_ne_inr))
          hyChild (Or.inl (Or.inl hj'))
    · have hyChild : y ∈ SmoothModelGrope4D.bodyCarrier (G4.childB j) :=
        Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hyB⟩))
      rcases hy12 with (hySt | hyA) | hyB'
      · have hySt2 : y ∈ (G4.childB j).stage.toThickened.thickening :=
          (G4.childB j).stage.toThickened.bdry_subset ((G4.childB_inter_stage j).subset ⟨hyChild, hySt⟩)
        exact hyNb (((G4.childB j).childA_inter_stage l).subset ⟨hyB, hySt2⟩)
      · rcases mem_iUnion.mp hyA with ⟨j', hj'⟩
        exact Set.disjoint_left.mp (G4.child_body_pw (show (Sum.inr j : _ ⊕ _) ≠ Sum.inl j' from Sum.inr_ne_inl))
          hyChild (Or.inl (Or.inl hj'))
      · rcases mem_iUnion.mp hyB' with ⟨j', hj'⟩
        by_cases hjj : j' = j
        · subst hjj; exact hyNb (((G4.childB j').childA_inter_stage l).subset ⟨hyB, hj'⟩)
        · exact Set.disjoint_left.mp (G4.child_body_pw (show (Sum.inr j : _ ⊕ _) ≠ Sum.inr j' from fun h => hjj (Sum.inr.inj h).symm))
            hyChild (Or.inl (Or.inl hj'))
    · have hyChild : y ∈ SmoothModelGrope4D.bodyCarrier (G4.childB j) :=
        Or.inr (mem_iUnion.mpr ⟨l, hyB⟩)
      rcases hy12 with (hySt | hyA) | hyB'
      · have hySt2 : y ∈ (G4.childB j).stage.toThickened.thickening :=
          (G4.childB j).stage.toThickened.bdry_subset ((G4.childB_inter_stage j).subset ⟨hyChild, hySt⟩)
        exact hyNb (((G4.childB j).childB_inter_stage l).subset ⟨hyB, hySt2⟩)
      · rcases mem_iUnion.mp hyA with ⟨j', hj'⟩
        exact Set.disjoint_left.mp (G4.child_body_pw (show (Sum.inr j : _ ⊕ _) ≠ Sum.inl j' from Sum.inr_ne_inl))
          hyChild (Or.inl (Or.inl hj'))
      · rcases mem_iUnion.mp hyB' with ⟨j', hj'⟩
        by_cases hjj : j' = j
        · subst hjj; exact hyNb (((G4.childB j').childB_inter_stage l).subset ⟨hyB, hj'⟩)
        · exact Set.disjoint_left.mp (G4.child_body_pw (show (Sum.inr j : _ ⊕ _) ≠ Sum.inr j' from fun h => hjj (Sum.inr.inj h).symm))
            hyChild (Or.inl (Or.inl hj'))
  · exact Set.disjoint_left.mp (m2_04c1_openCaps_disj_body G4)
      (step1Sub2_openCaps_sub_G4 G4 q hyO) (step1Stage12Body_sub_body G4 hy12)

/-- Every Stage-(3,4) height-2 sub-grope of `G4 : SmoothModelGrope4D b 4` has `carrier ⊆ G4.carrier`. -/
lemma m2_04c1_sub2_carrier_sub_G4 {K : Set M} {b : FramedDiskBoundary M K}
    (G4 : SmoothModelGrope4D b 4) (q : Step1Height4Sub2Idx G4) :
    (step1Height4Sub2Grope G4 q).carrier ⊆ G4.carrier := by
  intro y hy
  rcases hy with hyB | hyC
  · exact Or.inl (step1Sub2_body_sub_G4 G4 q hyB)
  · rcases l17_5_grope_caps_sub_open_union_body (step1Height4Sub2Grope G4 q) hyC with hyO | hyB
    · exact Or.inr (step1_grope_openCaps_sub_caps G4 (step1Sub2_openCaps_sub_G4 G4 q hyO))
    · exact Or.inl (step1Sub2_body_sub_G4 G4 q hyB)

end GropeCarrierUtils

/-! ## Section 1 — Single-Patch Disjoint-Carrier Height-4 Necks & Target Gropes -/

section PatchDisjointH4Necks

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Flat data bundle for per-planar-patch matched 4D tube necks & **pairwise carrier-disjoint**
height-4 target gropes (`bodyCarrier` AND `capsCarrier` globally disjoint across `k : Fin m`!). -/
structure M2PatchDisjointH4TubeData
    {K : Set M} {b_F : FramedDiskBoundary M K} (F_patch : CInfFramedDisc b_F)
    {b_ext : FramedDiskBoundary M K} (D_ext : SmoothCap4D b_ext)
    (W_h U_A1 V_ext_h O_F Z_core Z_forb Z_allC Z_otherF Z_otherExt : Set M)
    {N m : ℕ} {b_C : Fin N → FramedDiskBoundary M K} (C_fam : ∀ i : Fin N, SmoothCap4D (b_C i))
    (own : Fin m → Fin N) (x_s : Fin m → ClosedD2) (r_0 : Fin m → ℝ) where
  r_k : Fin m → ℝ
  ρ_k : Fin m → ℝ
  wScale : Fin m → ℝ
  U_tube : Fin m → Set Euc4
  φ_tube : Fin m → Euc4 → M
  b_tgt : Fin m → FramedDiskBoundary M K
  G_tgt : ∀ k : Fin m, SmoothModelGrope4D (b_tgt k) 4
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
      (Z_core ∪ Z_forb ∪ U_A1 ∪ Set.range b_F.map)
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
  hGtgt_body_sub_W : ∀ k, SmoothModelGrope4D.bodyCarrier (G_tgt k) ⊆ (V_ext_h ∪ U_A1) \ (Z_core ∪ Z_forb)
  hGtgt_caps_sub_UA1 : ∀ k, SmoothModelGrope4D.capsCarrier (G_tgt k) ⊆ U_A1
  hGtgt_open_sub_UA1 : ∀ k, SmoothModelGrope4D.openCapsCarrier (G_tgt k) ⊆ U_A1
  hGtgt_car_sub_W : ∀ k, (G_tgt k).carrier ⊆ W_h \ (Z_core ∪ Z_forb)
  hGtgt_car_pw : Pairwise fun k₁ k₂ => Disjoint (G_tgt k₁).carrier (G_tgt k₂).carrier
  hGtgt_body_pw : Pairwise fun k₁ k₂ =>
    Disjoint (SmoothModelGrope4D.bodyCarrier (G_tgt k₁)) (SmoothModelGrope4D.bodyCarrier (G_tgt k₂))
  hGtgt_open_disj_body : ∀ k₁ k₂,
    Disjoint (SmoothModelGrope4D.openCapsCarrier (G_tgt k₁)) (SmoothModelGrope4D.bodyCarrier (G_tgt k₂))
  hGtgt_inter_tube : ∀ k, SmoothModelGrope4D.bodyCarrier (G_tgt k) ∩
    (φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' {z : Euc4 |
      1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) =
    Set.range (b_tgt k).map
  hGtgt_disj_other_tube : ∀ k₁ k₂, k₁ ≠ k₂ →
    Disjoint (G_tgt k₁).carrier
      (φ_tube k₂ '' (tubeNeck4D 1 1 (wScale k₂) '' {z : Euc4 |
        1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
  hGtgt_disj_allC : ∀ k, Disjoint (G_tgt k).carrier Z_allC
  hGtgt_disj_otherF : ∀ k, Disjoint (G_tgt k).carrier Z_otherF
  hGtgt_disj_otherExt : ∀ k, Disjoint (G_tgt k).carrier Z_otherExt
  hGtgt_open_disj_tubes : ∀ k₁ k₂,
    Disjoint (SmoothModelGrope4D.openCapsCarrier (G_tgt k₁))
      (φ_tube k₂ '' (tubeNeck4D 1 1 (wScale k₂) '' {z : Euc4 |
        1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))

set_option maxHeartbeats 3200000 in
/-- **Single-Patch Disjoint-Carrier Height-4 Necks & Gropes
(`p1bStep3_uniDrv_patch_disjointCarrier_h4_necks_and_gropes`)**:
Raises `T_ext3 : SmoothModelGrope4D b_ext 3` inside `U_A1` to height 4, extracts `m` parallel
copies hitting `F_patch`, contracts Stage-(3,4) to height-2 pairwise carrier-disjoint gropes,
separates into pairwise-disjoint open rooms `V_copy k ⊆ U_A1`, raises each copy `2 → 4` inside
`V_copy k \ Z_De`, and builds matched 4D tube necks + glued height-4 target gropes `G_tgt k` with
**globally pairwise disjoint full carriers `(G_tgt k).carrier`**! -/
theorem p1bStep3_uniDrv_patch_disjointCarrier_h4_necks_and_gropes
    (orient : SmoothOrientation4D M)
    {K : Set M} {b_F : FramedDiskBoundary M K}
    (F_patch : CInfFramedDisc b_F)
    (hF_inj : Function.Injective F_patch.framing)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_patch.extMap (handleToEuc4 p)) ∘ F_patch.extMap) (handleToEuc4 p)))
    {b_ext : FramedDiskBoundary M K}
    (T_ext3 : SmoothModelGrope4D b_ext 3) (D_ext : SmoothCap4D b_ext)
    (hT3_inter_D : SmoothModelGrope4D.bodyCarrier T_ext3 ∩ Set.range D_ext.disc.framing = Set.range b_ext.map)
    (hT3_open_disj_D : Disjoint (SmoothModelGrope4D.openCapsCarrier T_ext3) (Set.range D_ext.disc.framing))
    (hD_inj : Set.InjOn D_ext.disc.framing Set.univ)
    {u₀ : Euc2} (hu₀_open : u₀ ∈ OpenD2)
    (hHit₀ : D_ext.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ = F_patch.extMap (euc2ProdToEuc4 (u₀, 0)))
    (hUniq₀ : ∀ x : ClosedD2, D_ext.disc.core x ∈ Set.range F_patch.core →
      x = ⟨0, mem_closedBall_self zero_le_one⟩)
    (hTr₀ : IsManifoldTransverseAt 4 (discCoreMap4D D_ext.disc)
      (fun u : Euc2 => F_patch.extMap (euc2ProdToEuc4 (u, 0))) 0 u₀)
    {W_h U_A1 V_ext_h O_F Z_core Z_forb Z_allC Z_otherF Z_otherExt : Set M}
    (hWh_K : Disjoint W_h K)
    (hUA1_open : IsOpen U_A1) (hUA1_sub_W : U_A1 ⊆ W_h)
    (hUA1_disj_bad : Disjoint U_A1 (Z_core ∪ Z_forb))
    (hUA1_disj_allC : Disjoint U_A1 Z_allC)
    (hUA1_disj_otherF : Disjoint U_A1 Z_otherF)
    (hUA1_disj_otherExt : Disjoint U_A1 Z_otherExt)
    (hUA1_disj_OF : Disjoint U_A1 O_F)
    (hT3_sub_UA1 : T_ext3.carrier ⊆ U_A1)
    (hVext_open : IsOpen V_ext_h) (hVext_sub_W : V_ext_h ⊆ W_h)
    (hOF_open : IsOpen O_F) (hCore_sub_OF : Set.range F_patch.core ⊆ O_F) (hOF_sub_W : O_F ⊆ W_h)
    (hZcore_cl : IsClosed Z_core) (hZforb_cl : IsClosed Z_forb)
    (hZallC_cl : IsClosed Z_allC) (hZotherF_cl : IsClosed Z_otherF) (hZotherExt_cl : IsClosed Z_otherExt)
    (hOF_inter_Zcore : O_F ∩ Z_core ⊆ Set.range F_patch.core)
    (hZforb_disj_core : Disjoint Z_forb (Set.range F_patch.core))
    (hD_sub_Vext : Set.range D_ext.disc.framing ⊆ V_ext_h)
    (hD_disj_forb : Disjoint (Set.range D_ext.disc.framing) Z_forb)
    (hD_disj_allC : Disjoint (Set.range D_ext.disc.framing) Z_allC)
    (hD_disj_otherF : Disjoint (Set.range D_ext.disc.framing) Z_otherF)
    (hD_disj_otherExt : Disjoint (Set.range D_ext.disc.framing) Z_otherExt)
    (hD_inter_Zcore : Set.range D_ext.disc.framing ∩ Z_core ⊆ Set.range F_patch.core)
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
        (Set.range F_patch.core)) :
    Nonempty (M2PatchDisjointH4TubeData F_patch D_ext W_h U_A1 V_ext_h O_F
      Z_core Z_forb Z_allC Z_otherF Z_otherExt C_fam own x_s r_0) := by
  classical
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace StandardHandle := inferInstance
  let : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  have hD_cl : IsClosed (Set.range D_ext.disc.framing) :=
    (isCompact_range D_ext.disc.framing.continuous).isClosed
  -- Step 1: Raise `T_ext3` from height `3 → 4` strictly inside `U_A1 \ range D_ext.disc.framing`!
  have hT3_sdiff : T_ext3.carrier \ Set.range b_ext.map ⊆ U_A1 \ Set.range D_ext.disc.framing := by
    rintro y ⟨hyC, hynb⟩
    refine ⟨hT3_sub_UA1 hyC, fun hyD => ?_⟩
    rcases hyC with hyB | hyCap
    · exact hynb (hT3_inter_D.subset ⟨hyB, hyD⟩)
    · rcases l17_5_grope_caps_sub_open_union_body T_ext3 hyCap with hyO | hyB
      · exact Set.disjoint_left.mp hT3_open_disj_D hyO hyD
      · exact hynb (hT3_inter_D.subset ⟨hyB, hyD⟩)
  obtain ⟨T_ext4, hT4_sdiff⟩ :=
    p1bStep3_uniEng_raise_height3_to_height4_local orient T_ext3
      (U_A1 \ Set.range D_ext.disc.framing) (hUA1_open.sdiff hD_cl)
      (hWh_K.mono_left (sdiff_subset.trans hUA1_sub_W)) hT3_sdiff
  have hbext_sub_UA1 : Set.range b_ext.map ⊆ U_A1 :=
    (SmoothModelGrope4D.bdry_subset_bodyCarrier T_ext3).trans (subset_union_left.trans hT3_sub_UA1)
  have hT4_sub_UA1 : T_ext4.carrier ⊆ U_A1 := fun y hy => by
    by_cases hb : y ∈ Set.range b_ext.map
    · exact hbext_sub_UA1 hb
    · exact (hT4_sdiff ⟨hy, hb⟩).1
  have hT4_inter_D : SmoothModelGrope4D.bodyCarrier T_ext4 ∩ Set.range D_ext.disc.framing =
      Set.range b_ext.map := by
    apply Subset.antisymm
    · intro y ⟨hyB, hyD⟩
      by_contra hnb
      exact (hT4_sdiff ⟨Or.inl hyB, hnb⟩).2 hyD
    · exact subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier T_ext4)
        (fun _ ⟨pa, hpa⟩ => hpa ▸ ⟨pa.1, D_ext.disc.agrees_boundary pa⟩)
  have hT4_open_disj_D : Disjoint (SmoothModelGrope4D.openCapsCarrier T_ext4) (Set.range D_ext.disc.framing) := by
    rw [Set.disjoint_left]; intro y hyO hyD
    have hnb : y ∉ Set.range b_ext.map := fun hb =>
      Set.disjoint_left.mp (m2_04c1_openCaps_disj_body T_ext4) hyO (SmoothModelGrope4D.bdry_subset_bodyCarrier T_ext4 hb)
    exact (hT4_sdiff ⟨Or.inr (step1_grope_openCaps_sub_caps T_ext4 hyO), hnb⟩).2 hyD
  -- Step 2: Extract `m` parallel copies `(D_e k, T_e k)` hitting `F_patch.core` off `range u_s`!
  obtain ⟨b_e, D_e, T_e, u_e, hDe_sub, hDe_inj, hDe_pw, hTe_sub, hTe_caps, hTe_open,
      hTe_pw, hTe_inter_De, hTe_disj_otherDe, hue_open, hue_inj, hue_notUs,
      hDe_hit, hDe_uniq, hDe_tr⟩ :=
    p1bStep3_uniDrv_patch_parallelCopies F_patch hF_inj hF_bij T_ext4 D_ext hT4_inter_D hD_inj
      hu₀_open hHit₀ hUniq₀ hTr₀ m (Set.finite_range u_s)
  -- Step 3: Simultaneously contract Stage-(3,4) of all `T_e k` inside `U_A1 \ (Z_De ∪ ⋃ stage12)`
  -- and graft to obtain height-2 gropes `G2 k` with PAIRWISE DISJOINT full carriers!
  let Z_De : Set M := ⋃ k : Fin m, Set.range (D_e k).disc.framing
  have hZDe_cl : IsClosed Z_De :=
    isClosed_iUnion_of_finite fun k => (isCompact_range (D_e k).disc.framing.continuous).isClosed
  have hZDe_sub_Dext : Z_De ⊆ Set.range D_ext.disc.framing := iUnion_subset hDe_sub
  let Z_st12 : Set M := ⋃ k : Fin m, step1Stage12Body (T_e k)
  have hZst12_cl : IsClosed Z_st12 :=
    isClosed_iUnion_of_finite fun k => by
      dsimp only [step1Stage12Body]
      exact ((T_e k).stage.toThickened.isCompact_thickening.isClosed.union
        (isClosed_iUnion_of_finite fun j => ((T_e k).childA j).stage.toThickened.isCompact_thickening.isClosed)).union
        (isClosed_iUnion_of_finite fun j => ((T_e k).childB j).stage.toThickened.isCompact_thickening.isClosed)
  let U_con : Set M := U_A1 \ (Z_De ∪ Z_st12)
  have hUcon_open : IsOpen U_con := hUA1_open.sdiff (hZDe_cl.union hZst12_cl)
  let SubIdx := Σ k : Fin m, Step1Height4Sub2Idx (T_e k)
  have hSub2_in_Ucon (p : SubIdx) :
      (step1Height4Sub2Grope (T_e p.1) p.2).carrier \
        Set.range (step1Height4Sub2Bdy (T_e p.1) p.2).map ⊆ U_con \ ∅ := by
    rw [sdiff_empty]; rintro y ⟨hyCar, hynb⟩
    have hyBO : y ∈ (step1Height4Sub2Grope (T_e p.1) p.2).bodyCarrier ∨
        y ∈ (step1Height4Sub2Grope (T_e p.1) p.2).openCapsCarrier := by
      rcases hyCar with hyB | hyC
      · exact Or.inl hyB
      · rcases l17_5_grope_caps_sub_open_union_body _ hyC with hyO | hyB
        · exact Or.inr hyO
        · exact Or.inl hyB
    refine ⟨?_, ?_⟩
    · rcases hyBO with hyB | hyO
      · exact hT4_sub_UA1 (Or.inl (hTe_sub p.1 (step1Sub2_body_sub_G4 (T_e p.1) p.2 hyB)))
      · exact hT4_sub_UA1 (Or.inr (step1_grope_openCaps_sub_caps T_ext4
          (hTe_open p.1 (step1Sub2_openCaps_sub_G4 (T_e p.1) p.2 hyO))))
    · rintro (hyD | hyS)
      · rcases hyBO with hyB | hyO
        · rcases mem_iUnion.mp hyD with ⟨k', hk'⟩
          by_cases hkk : k' = p.1
          · subst hkk
            have hbe : y ∈ Set.range (b_e p.1).map :=
              (hTe_inter_De p.1).subset ⟨step1Sub2_body_sub_G4 (T_e p.1) p.2 hyB, hk'⟩
            have hst12 : y ∈ step1Stage12Body (T_e p.1) :=
              Or.inl (Or.inl ((T_e p.1).stage.toThickened.bdry_subset hbe))
            exact Set.disjoint_left.mp (m2_04c1_sub2_sdiff_disj_stage12 (T_e p.1) p.2) ⟨hyCar, hynb⟩ hst12
          · exact Set.disjoint_left.mp (hTe_disj_otherDe p.1 k' (Ne.symm hkk))
              (step1Sub2_body_sub_G4 (T_e p.1) p.2 hyB) hk'
        · exact Set.disjoint_left.mp hT4_open_disj_D
            (hTe_open p.1 (step1Sub2_openCaps_sub_G4 (T_e p.1) p.2 hyO)) (hZDe_sub_Dext hyD)
      · rcases mem_iUnion.mp hyS with ⟨k', hk'⟩
        rcases hyBO with hyB | hyO
        · by_cases hkk : k' = p.1
          · subst hkk
            exact Set.disjoint_left.mp (m2_04c1_sub2_sdiff_disj_stage12 (T_e p.1) p.2) ⟨hyCar, hynb⟩ hk'
          · exact Set.disjoint_left.mp (hTe_pw (Ne.symm hkk))
              (step1Sub2_body_sub_G4 (T_e p.1) p.2 hyB) (step1Stage12Body_sub_body (T_e k') hk')
        · exact Set.disjoint_left.mp (m2_04c1_openCaps_disj_body T_ext4)
            (hTe_open p.1 (step1Sub2_openCaps_sub_G4 (T_e p.1) p.2 hyO))
            (hTe_sub k' (step1Stage12Body_sub_body (T_e k') hk'))
  obtain ⟨Δ_all, _, _, _, hΔ_open_Ucon, hΔ_rng_Ucon, hΔ_pw, -, -, -, -⟩ :=
    p1bStep3_height2_family_balanced_contract orient (ι := SubIdx)
      (fun p => step1Height4Sub2Grope (T_e p.1) p.2)
      (fun p₁ p₂ hne => by
        by_cases hk : p₁.1 = p₂.1
        · rcases p₁ with ⟨k₁, q₁⟩; rcases p₂ with ⟨k₂, q₂⟩
          dsimp only at hk; subst hk
          exact step1Sub2_body_pw_same (T_e k₁) (fun hq => hne (by subst hq; rfl))
        · exact (hTe_pw hk).mono (step1Sub2_body_sub_G4 _ _) (step1Sub2_body_sub_G4 _ _))
      (fun p₁ p₂ =>
        (m2_04c1_openCaps_disj_body T_ext4).mono
          ((step1Sub2_openCaps_sub_G4 _ _).trans (hTe_open p₁.1))
          ((step1Sub2_body_sub_G4 _ _).trans (hTe_sub p₂.1)))
      U_con hUcon_open (hWh_K.mono_left (sdiff_subset.trans hUA1_sub_W)) ∅ isClosed_empty hSub2_in_Ucon
  have hΔ_disj_st12 (k : Fin m) (q : Step1Height4Sub2Idx (T_e k)) :
      Disjoint ((Δ_all ⟨k, q⟩).disc.framing '' {u : StandardHandle | (u.1 : Euc2) ∈ OpenD2})
        (step1Stage12Body (T_e k)) :=
    Set.disjoint_left.mpr fun y hyO hy12 =>
      (hΔ_open_Ucon ⟨k, q⟩ hyO).1.2 (Or.inr (mem_iUnion.mpr ⟨k, hy12⟩))
  let G2 (k : Fin m) : SmoothModelGrope4D (b_e k) 2 :=
    step1GraftHeight4Caps (T_e k) (fun q => Δ_all ⟨k, q⟩) (hΔ_disj_st12 k)
  have hG2_body (k : Fin m) : (G2 k).bodyCarrier = step1Stage12Body (T_e k) :=
    step1GraftHeight4Caps_body (T_e k) _ _
  have hG2_caps (k : Fin m) : (G2 k).capsCarrier ⊆ ⋃ q, Set.range (Δ_all ⟨k, q⟩).disc.framing :=
    step1GraftHeight4Caps_caps_sub (T_e k) _ _
  have hG2_sub_UA1 (k : Fin m) : (G2 k).carrier ⊆ U_A1 := by
    rintro y (hyB | hyC)
    · rw [hG2_body k] at hyB
      exact hT4_sub_UA1 (Or.inl (hTe_sub k (step1Stage12Body_sub_body (T_e k) hyB)))
    · rcases mem_iUnion.mp (hG2_caps k hyC) with ⟨q, hq⟩
      rcases hΔ_rng_Ucon ⟨k, q⟩ hq with hyU | hyBdy
      · exact hyU.1.1
      · exact hT4_sub_UA1 (Or.inl (hTe_sub k (step1Stage12Body_sub_body (T_e k) (step1Sub2_bdy_sub_stage12 (T_e k) q hyBdy))))
  have hG2_sdiff_disj_ZDe (k : Fin m) : Disjoint ((G2 k).carrier \ Set.range (b_e k).map) Z_De := by
    rw [Set.disjoint_left]; rintro y ⟨hyB | hyC, hynb⟩ hyD
    · rw [hG2_body k] at hyB
      have hyT := step1Stage12Body_sub_body (T_e k) hyB
      rcases mem_iUnion.mp hyD with ⟨k', hk'⟩
      by_cases hkk : k' = k
      · subst hkk; exact hynb ((hTe_inter_De k').subset ⟨hyT, hk'⟩)
      · exact Set.disjoint_left.mp (hTe_disj_otherDe k k' (Ne.symm hkk)) hyT hk'
    · rcases mem_iUnion.mp (hG2_caps k hyC) with ⟨q, hq⟩
      rcases hΔ_rng_Ucon ⟨k, q⟩ hq with hyU | hyBdy
      · exact hyU.1.2 (Or.inl hyD)
      · have hyT := step1Stage12Body_sub_body (T_e k) (step1Sub2_bdy_sub_stage12 (T_e k) q hyBdy)
        rcases mem_iUnion.mp hyD with ⟨k', hk'⟩
        by_cases hkk : k' = k
        · subst hkk; exact hynb ((hTe_inter_De k').subset ⟨hyT, hk'⟩)
        · exact Set.disjoint_left.mp (hTe_disj_otherDe k k' (Ne.symm hkk)) hyT hk'
  have hG2_pw : Pairwise fun k₁ k₂ : Fin m => Disjoint (G2 k₁).carrier (G2 k₂).carrier := by
    intro k₁ k₂ hne; rw [Set.disjoint_left]; rintro y (hyB1 | hyC1) (hyB2 | hyC2)
    · rw [hG2_body k₁] at hyB1; rw [hG2_body k₂] at hyB2
      exact Set.disjoint_left.mp (hTe_pw hne)
        (step1Stage12Body_sub_body (T_e k₁) hyB1) (step1Stage12Body_sub_body (T_e k₂) hyB2)
    · rw [hG2_body k₁] at hyB1
      rcases mem_iUnion.mp (hG2_caps k₂ hyC2) with ⟨q₂, hq₂⟩
      rcases hΔ_rng_Ucon ⟨k₂, q₂⟩ hq₂ with hyU | hyBdy
      · exact hyU.1.2 (Or.inr (mem_iUnion.mpr ⟨k₁, hyB1⟩))
      · exact Set.disjoint_left.mp (hTe_pw hne)
          (step1Stage12Body_sub_body (T_e k₁) hyB1)
          (step1Stage12Body_sub_body (T_e k₂) (step1Sub2_bdy_sub_stage12 (T_e k₂) q₂ hyBdy))
    · rw [hG2_body k₂] at hyB2
      rcases mem_iUnion.mp (hG2_caps k₁ hyC1) with ⟨q₁, hq₁⟩
      rcases hΔ_rng_Ucon ⟨k₁, q₁⟩ hq₁ with hyU | hyBdy
      · exact hyU.1.2 (Or.inr (mem_iUnion.mpr ⟨k₂, hyB2⟩))
      · exact Set.disjoint_left.mp (hTe_pw hne)
          (step1Stage12Body_sub_body (T_e k₁) (step1Sub2_bdy_sub_stage12 (T_e k₁) q₁ hyBdy))
          (step1Stage12Body_sub_body (T_e k₂) hyB2)
    · rcases mem_iUnion.mp (hG2_caps k₁ hyC1) with ⟨q₁, hq₁⟩
      rcases mem_iUnion.mp (hG2_caps k₂ hyC2) with ⟨q₂, hq₂⟩
      exact Set.disjoint_left.mp (hΔ_pw (show (⟨k₁, q₁⟩ : SubIdx) ≠ ⟨k₂, q₂⟩ from fun h => hne (congrArg Sigma.fst h))) hq₁ hq₂
  -- Step 4: Separate `(G2 k).carrier` into pairwise-disjoint open rooms `V_copy k ⊆ U_A1`,
  -- and raise each `G2 k` from height `2 → 4` inside `V_copy k \ Z_De`!
  obtain ⟨V_copy, hVc_open, hVc_sub_G2, hVc_UA1, hVc_pw⟩ :=
    step1_locallyFinite_disjoint_open_nbhds (fun k => (G2 k).carrier) (fun _ => U_A1)
      (fun k => m2_04c1_isCompact_carrier (G2 k)) (fun _ => hUA1_open)
      hG2_sub_UA1 hG2_pw (locallyFinite_of_finite _)
  have hTe4_ex : ∀ k : Fin m, ∃ T4 : SmoothModelGrope4D (b_e k) 4,
      T4.carrier \ Set.range (b_e k).map ⊆ V_copy k \ Z_De := fun k =>
    p1bStep3_uniEng_raise_height2_to_height4_local orient (G2 k)
      (V_copy k \ Z_De) ((hVc_open k).sdiff hZDe_cl)
      (hWh_K.mono_left (sdiff_subset.trans ((hVc_UA1 k).trans hUA1_sub_W)))
      (fun y ⟨hyC, hynb⟩ => ⟨hVc_sub_G2 k hyC, Set.disjoint_left.mp (hG2_sdiff_disj_ZDe k) ⟨hyC, hynb⟩⟩)
  choose T_e4 hTe4_sdiff using hTe4_ex
  have hbe_sub_Vc (k : Fin m) : Set.range (b_e k).map ⊆ V_copy k :=
    (SmoothModelGrope4D.bdry_subset_bodyCarrier (G2 k)).trans (subset_union_left.trans (hVc_sub_G2 k))
  have hTe4_sub_Vc (k : Fin m) : (T_e4 k).carrier ⊆ V_copy k := fun y hy => by
    by_cases hb : y ∈ Set.range (b_e k).map
    · exact hbe_sub_Vc k hb
    · exact (hTe4_sdiff k ⟨hy, hb⟩).1
  have hTe4_sub_UA1 (k : Fin m) : (T_e4 k).carrier ⊆ U_A1 := (hTe4_sub_Vc k).trans (hVc_UA1 k)
  have hTe4_car_pw : Pairwise fun k₁ k₂ : Fin m => Disjoint (T_e4 k₁).carrier (T_e4 k₂).carrier :=
    fun k₁ k₂ hne => (hVc_pw hne).mono (hTe4_sub_Vc k₁) (hTe4_sub_Vc k₂)
  have hTe4_inter_De (k : Fin m) :
      SmoothModelGrope4D.bodyCarrier (T_e4 k) ∩ Set.range (D_e k).disc.framing = Set.range (b_e k).map := by
    apply Subset.antisymm
    · intro y ⟨hyB, hyD⟩
      by_contra hnb
      exact (hTe4_sdiff k ⟨Or.inl hyB, hnb⟩).2 (mem_iUnion.mpr ⟨k, hyD⟩)
    · exact subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (T_e4 k))
        (fun _ ⟨pa, hpa⟩ => hpa ▸ ⟨pa.1, (D_e k).disc.agrees_boundary pa⟩)
  have hTe4_disj_otherDe (k₁ k₂ : Fin m) (hne : k₁ ≠ k₂) :
      Disjoint (T_e4 k₁).carrier (Set.range (D_e k₂).disc.framing) := by
    rw [Set.disjoint_left]; intro y hyT hyD
    by_cases hb : y ∈ Set.range (b_e k₁).map
    · rcases hb with ⟨pa, rfl⟩
      exact Set.disjoint_left.mp (hDe_pw hne) ⟨pa.1, (D_e k₁).disc.agrees_boundary pa⟩ hyD
    · exact (hTe4_sdiff k₁ ⟨hyT, hb⟩).2 (mem_iUnion.mpr ⟨k₂, hyD⟩)
  have hTe4_open_disj_ZDe (k : Fin m) :
      Disjoint (SmoothModelGrope4D.openCapsCarrier (T_e4 k)) Z_De := by
    rw [Set.disjoint_left]; intro y hyO hyD
    have hnb : y ∉ Set.range (b_e k).map := fun hb =>
      Set.disjoint_left.mp (m2_04c1_openCaps_disj_body (T_e4 k)) hyO
        (SmoothModelGrope4D.bdry_subset_bodyCarrier (T_e4 k) hb)
    exact (hTe4_sdiff k ⟨Or.inr (step1_grope_openCaps_sub_caps (T_e4 k) hyO), hnb⟩).2 hyD
  -- Step 5: Build matched 4D tube necks & glue each `T_e4 k` via `step1_thin_meridAnnulus_clear_core`
  -- + `step1_meridAnnulus_glue_grope`!
  let Z_T4_all : Set M := ⋃ k : Fin m, (T_e4 k).carrier
  have hZT4_cl : IsClosed Z_T4_all :=
    isClosed_iUnion_of_finite fun k => (m2_04c1_isCompact_carrier (T_e4 k)).isClosed
  have hZT4_sub_UA1 : Z_T4_all ⊆ U_A1 := iUnion_subset hTe4_sub_UA1
  let A_ext : Set M := Z_forb ∪ Z_T4_all
  have hAext_cl : IsClosed A_ext := hZforb_cl.union hZT4_cl
  have hAext_disj : Disjoint A_ext (Set.range F_patch.core) :=
    hZforb_disj_core.union_left (hUA1_disj_OF.mono hZT4_sub_UA1 hCore_sub_OF)
  obtain ⟨b_q, sgnV1, r_k, r_mid_s, r_mid_e, ρ_k, ρ_e_thin, wScale, hρe0, hρe32, U_tube, φ_tube,
      hbds, hUt_open, hUt_sub, hφ_cd, hφ_bij, hφ_inj, hOuter, hInner, hTube_sub, hTube_pw,
      hStart_disj, hEnd_disj_other, -, hEnd_disj, hStart_near, hEnd_near, hEnd_far⟩ :=
    p1bStep3_uniDrv_patch_build_matched_necks F_patch hF_inj hF_bij
      hOF_open hCore_sub_OF (hWh_K.mono_left hOF_sub_W) hAext_cl hAext_disj
      C_fam own x_s u_s r_0 hr0_pos hx_in hx_disj hus_open hus_inj hHit_s hTr_s
      Set.finite_empty (empty_subset _) (fun _ h => h)
      (fun i x hx => Or.inl (hC_core_hits i x hx)) hC_far_disj
      D_e hDe_inj hDe_pw u_e hue_open hue_inj (fun _ h => h) (fun k₁ k₂ hEq => hue_notUs k₂ ⟨k₁, hEq⟩)
      hDe_hit hDe_uniq hDe_tr
  let K_ann : Set Euc4 := {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  let tubeImg (k : Fin m) : Set M := φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' K_ann)
  have h0_le : |(0 : ℝ)| ≤ gropeShiftBound 4 := by
    rw [abs_zero]; unfold gropeShiftBound; positivity
  let b_e_th (k : Fin m) : FramedDiskBoundary M K :=
    (b_e k).subDisc ((h0_le.trans (gropeShiftBound_le_200 4)).trans (by norm_num)) (hρe0 k) (hρe32 k)
  let D_e_th (k : Fin m) : SmoothCap4D (b_e_th k) :=
    (D_e k).subCap ((h0_le.trans (gropeShiftBound_le_200 4)).trans (by norm_num)) (hρe0 k) (hρe32 k)
  let T_e_th_sub (k : Fin m) := SmoothModelGrope4D.subGrope (T_e4 k) h0_le (hρe0 k) (hρe32 k)
  let T_e_th (k : Fin m) : SmoothModelGrope4D (b_e_th k) 4 := (T_e_th_sub k).1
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
    (hDeth_sub_De k).trans (hDe_sub k)
  have hTeth_sub_Te (k : Fin m) : SmoothModelGrope4D.bodyCarrier (T_e_th k) ⊆ SmoothModelGrope4D.bodyCarrier (T_e4 k) :=
    (T_e_th_sub k).2.1
  have hTeth_caps (k : Fin m) : SmoothModelGrope4D.capsCarrier (T_e_th k) ⊆ SmoothModelGrope4D.capsCarrier (T_e4 k) :=
    (T_e_th_sub k).2.2.1
  have hTeth_open (k : Fin m) : SmoothModelGrope4D.openCapsCarrier (T_e_th k) ⊆ SmoothModelGrope4D.openCapsCarrier (T_e4 k) :=
    (T_e_th_sub k).2.2.2.1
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
    ⋃ k' : Fin m, if k' = k then ∅ else Set.range (D_e k').disc.framing ∪ (T_e4 k').carrier
  have hZothCopy_cl (k : Fin m) : IsClosed (Z_othCopy k) := by
    refine isClosed_iUnion_of_finite fun k' => ?_
    split_ifs
    · exact isClosed_empty
    · exact (isCompact_range (D_e k').disc.framing.continuous).isClosed.union
        (m2_04c1_isCompact_carrier (T_e4 k')).isClosed
  let Z_glob : Set M := Z_core ∪ Z_forb ∪ Z_allC ∪ Z_otherF ∪ Z_otherExt ∪ Z_allTubes
  have hZglob_cl : IsClosed Z_glob :=
    (((((hZcore_cl.union hZforb_cl).union hZallC_cl).union hZotherF_cl).union hZotherExt_cl).union hZallTubes_cl)
  let U_merid (k : Fin m) : Set M := V_ext_h \ (Z_glob ∪ Z_othCopy k)
  have hSeam_sub_U (k : Fin m) : Seam k ⊆ U_merid k := by
    rintro _ ⟨pa, rfl⟩
    have hp_eq : (b_e_th k).map pa = (D_e_th k).disc.framing pa.1 := ((D_e_th k).disc.agrees_boundary pa).symm
    have hInDe : (D_e_th k).disc.framing pa.1 ∈ Set.range (D_e k).disc.framing := hDeth_sub_De k ⟨pa.1, rfl⟩
    have hInD : (D_e_th k).disc.framing pa.1 ∈ Set.range D_ext.disc.framing := hDeth_sub k ⟨pa.1, rfl⟩
    have h1 : ‖(pa.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp pa.2
    rw [hp_eq]; refine ⟨hD_sub_Vext hInD, ?_⟩
    rintro ((((((hC | hZ) | hAllC) | hOF') | hOExt) | hTb) | hOth)
    · exact hEnd_far k pa.1 (by linarith only [h1, (hbds k).2.2.2.2.1]) (hD_inter_Zcore ⟨hInD, hC⟩)
    · exact Set.disjoint_left.mp hD_disj_forb hInD hZ
    · exact Set.disjoint_left.mp hD_disj_allC hInD hAllC
    · exact Set.disjoint_left.mp hD_disj_otherF hInD hOF'
    · exact Set.disjoint_left.mp hD_disj_otherExt hInD hOExt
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
        · exact Set.disjoint_left.mp (hTe4_disj_otherDe k' k hkk) hTk' hInDe
  obtain ⟨V_merid, hVm_open, hVm_seam, hVm_sub, hVm_pw⟩ :=
    step1_locallyFinite_disjoint_open_nbhds Seam U_merid
      (fun k => isCompact_range (b_e_th k).isEmbedding.continuous)
      (fun k => hVext_open.sdiff (hZglob_cl.union (hZothCopy_cl k)))
      hSeam_sub_U
      (fun k₁ k₂ hne => (hDe_pw hne).mono (hSeam_sub_De k₁) (hSeam_sub_De k₂))
      (locallyFinite_of_finite _)
  have hTgt_ex : ∀ k : Fin m,
      ∃ (b_tgt : FramedDiskBoundary M K) (G_tgt : SmoothModelGrope4D b_tgt 4),
        (∀ p : attachingRegion,
          b_tgt.flipV.map p = (D_e_th k).disc.extMap (euc2ProdToEuc4
            (r_k k • tgReflX2D (b_q k) p.1.1.1, ρ_k k • tgReflY2D (sgnV1 k) (tgReflX2D false p.1.2.1)))) ∧
        SmoothModelGrope4D.bodyCarrier G_tgt ⊆
          Set.range (D_e_th k).disc.framing ∪ SmoothModelGrope4D.bodyCarrier (T_e_th k) ∪ V_merid k ∧
        SmoothModelGrope4D.bodyCarrier G_tgt ⊆ (V_ext_h ∪ U_A1) \ (Z_core ∪ Z_forb) ∧
        SmoothModelGrope4D.capsCarrier G_tgt = SmoothModelGrope4D.capsCarrier (T_e_th k) ∧
        SmoothModelGrope4D.openCapsCarrier G_tgt = SmoothModelGrope4D.openCapsCarrier (T_e_th k) ∧
        SmoothModelGrope4D.bodyCarrier G_tgt ∩ tubeImg k = Set.range b_tgt.map ∧
        Disjoint (SmoothModelGrope4D.bodyCarrier G_tgt) Z_allC ∧
        Disjoint (SmoothModelGrope4D.bodyCarrier G_tgt) Z_otherF ∧
        Disjoint (SmoothModelGrope4D.bodyCarrier G_tgt) Z_otherExt := fun k => by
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
        have hy0 : y ∈ SmoothModelGrope4D.bodyCarrier (T_e4 k) ∩ Set.range (D_e k).disc.framing :=
          ⟨hTeth_sub_Te k hyT, hDeth_sub_De k (hDcl_sub hyD)⟩
        rw [hTe4_inter_De k] at hy0
        have hy1 : y ∈ SmoothModelGrope4D.bodyCarrier (T_e_th k) ∩ Set.range (b_e k).map := ⟨hyT, hy0⟩
        rwa [(T_e_th_sub k).2.2.2.2] at hy1
      · rintro _ ⟨pa, rfl⟩
        exact ⟨SmoothModelGrope4D.bdry_subset_bodyCarrier (T_e_th k) ⟨pa, rfl⟩,
          ⟨pa.1, D_cl.disc.agrees_boundary pa⟩⟩
    have hTeth_open_disj_Dcl : Disjoint (SmoothModelGrope4D.openCapsCarrier (T_e_th k))
        (Set.range D_cl.disc.framing) :=
      (hTe4_open_disj_ZDe k).mono (hTeth_open k) ((hDcl_sub.trans (hDeth_sub_De k)).trans
        (subset_iUnion (fun k' : Fin m => Set.range (D_e k').disc.framing) k))
    let Z_caps_k : Set M := SmoothModelGrope4D.capsCarrier (T_e_th k)
    have hZcapsk_cl : IsClosed Z_caps_k := (m2_04c1_isCompact_capsCarrier (T_e_th k)).isClosed
    have hSeam_disj_caps : Disjoint (Set.range (b_e_th k).map) Z_caps_k := by
      rw [Set.disjoint_left]; rintro y ⟨pa, rfl⟩ hyC
      rcases l17_5_grope_caps_sub_open_union_body (T_e_th k) hyC with hyO | _
      · exact Set.disjoint_left.mp (m2_04c1_openCaps_disj_body (T_e_th k)) hyO
          (SmoothModelGrope4D.bdry_subset_bodyCarrier (T_e_th k) ⟨pa, rfl⟩)
      · rcases hyC with hA | hB
        · rcases mem_iUnion.mp hA with ⟨j, hj⟩
          have hmem : (b_e_th k).map pa ∈
              SmoothModelGrope4D.bodyCarrier ((T_e_th k).childA j) ∩ (T_e_th k).stage.toThickened.thickening := by
            refine ⟨?_, (T_e_th k).stage.toThickened.bdry_subset ⟨pa, rfl⟩⟩
            rcases l17_5_grope_caps_sub_open_union_body ((T_e_th k).childA j) hj with hyO | hyB'
            · exact False.elim (Set.disjoint_left.mp ((T_e_th k).child_openCaps_disj_body (Sum.inl j)) hyO
                (SmoothModelGrope4D.bdry_subset_bodyCarrier (T_e_th k) ⟨pa, rfl⟩))
            · exact hyB'
          rw [(T_e_th k).childA_inter_stage j] at hmem
          exact Set.disjoint_left.mp (torusMap_disjoint_bdy (T_e_th k).stage j)
            ((T_e_th k).stage.basisA_subset_bdry j hmem).1 ⟨pa, rfl⟩
        · rcases mem_iUnion.mp hB with ⟨j, hj⟩
          have hmem : (b_e_th k).map pa ∈
              SmoothModelGrope4D.bodyCarrier ((T_e_th k).childB j) ∩ (T_e_th k).stage.toThickened.thickening := by
            refine ⟨?_, (T_e_th k).stage.toThickened.bdry_subset ⟨pa, rfl⟩⟩
            rcases l17_5_grope_caps_sub_open_union_body ((T_e_th k).childB j) hj with hyO | hyB'
            · exact False.elim (Set.disjoint_left.mp ((T_e_th k).child_openCaps_disj_body (Sum.inr j)) hyO
                (SmoothModelGrope4D.bdry_subset_bodyCarrier (T_e_th k) ⟨pa, rfl⟩))
            · exact hyB'
          rw [(T_e_th k).childB_inter_stage j] at hmem
          exact Set.disjoint_left.mp (torusMap_disjoint_bdy (T_e_th k).stage j)
            ((T_e_th k).stage.basisB_subset_bdry j hmem).1 ⟨pa, rfl⟩
    let V_amb1 : Set M :=
      (V_merid k \ (D_cl.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r_k k})) \ Z_caps_k
    have hVamb1_open : IsOpen V_amb1 :=
      ((hVm_open k).sdiff ((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).isCompact.image
        D_cl.disc.framing.continuous).isClosed).sdiff hZcapsk_cl
    have hVamb1_seam : Set.range (b_e_th k).map ⊆ V_amb1 := by
      rintro _ ⟨pa, rfl⟩
      refine ⟨⟨hVm_seam k ⟨pa, rfl⟩, ?_⟩, Set.disjoint_left.mp hSeam_disj_caps ⟨pa, rfl⟩⟩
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
        V_amb1 hVamb1_open hVamb1_seam
        (hWh_K.mono_left (((sdiff_subset.trans sdiff_subset).trans (hVm_sub k)).trans (sdiff_subset.trans hVext_sub_W)))
        (disjoint_sdiff_left.mono_right (step1_grope_openCaps_sub_caps (T_e_th k)))
        (disjoint_sdiff_left.mono_left sdiff_subset)
    refine ⟨b_tgt, G_tgt, ?_, ?_, ?_, hGtgt_caps, hGtgt_open, ?_, ?_, ?_, ?_⟩
    · intro p
      rw [hbtgt_eq p]; apply hDcl_near
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hbds k).1, tgReflX2D_norm,
        mem_sphere_zero_iff_norm.mp p.2, mul_one]
      linarith only [(hbds k).1]
    · intro y hy
      rcases hGtgt_body hy with (⟨p, -, rfl⟩ | hT) | hV
      · exact Or.inl (Or.inl (hDcl_sub ⟨p, rfl⟩))
      · exact Or.inl (Or.inr hT)
      · exact Or.inr hV.1.1
    · intro y hy
      rcases hGtgt_body hy with (⟨p, hp, rfl⟩ | hT) | hV
      · have hInD : D_cl.disc.framing p ∈ Set.range D_ext.disc.framing := hDcl_sub_Dext ⟨p, rfl⟩
        refine ⟨Or.inl (hD_sub_Vext hInD), ?_⟩
        rintro (hC | hZ)
        · exact Set.disjoint_left.mp hDcl_clear ⟨p, hp, rfl⟩ (hD_inter_Zcore ⟨hInD, hC⟩)
        · exact Set.disjoint_left.mp hD_disj_forb hInD hZ
      · have hUA : y ∈ U_A1 := hTe4_sub_UA1 k (Or.inl (hTeth_sub_Te k hT))
        exact ⟨Or.inr hUA, Set.disjoint_left.mp hUA1_disj_bad hUA⟩
      · have hv := hVm_sub k hV.1.1
        exact ⟨Or.inl hv.1, fun hBad => hv.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hBad)))))⟩
    · apply Subset.antisymm
      · intro y ⟨hyG, hyTb⟩
        rcases hGtgt_body hyG with (⟨p, hp, rfl⟩ | hT) | hV
        · obtain ⟨w, hw_le, hpEq⟩ := hDcl_pt p
          let q : StandardHandle := (p.1, w)
          by_cases hEqr : ‖(p.1 : Euc2)‖ = r_k k
          · have hy_in : D_cl.disc.framing p ∈
                SmoothModelGrope4D.bodyCarrier G_tgt ∩ (D_cl.disc.framing '' {s : StandardHandle | ‖(s.1 : Euc2)‖ ≤ r_k k}) :=
              ⟨hyG, ⟨p, hEqr.le, rfl⟩⟩
            rwa [hGtgt_inter_r] at hy_in
          · have hq_mem : (r_k k < ‖(q.1 : Euc2)‖ ∧ ‖(q.1 : Euc2)‖ ≤ r_mid_e k ∧ ‖(q.2 : Euc2)‖ ≤ ρ_k k) ∨
                r_mid_e k ≤ ‖(q.1 : Euc2)‖ := by
              rcases hp with ⟨hlo, hhi, hv⟩ | hfar
              · exact Or.inl ⟨lt_of_le_of_ne hlo (Ne.symm hEqr), hhi, hw_le.trans hv⟩
              · exact Or.inr hfar
            rw [hpEq] at hyTb
            exact False.elim (Set.disjoint_left.mp (hEnd_disj k) hyTb ⟨q, hq_mem, rfl⟩)
        · exact False.elim ((hTube_sub k hyTb).2 (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨k, Or.inl (hTeth_sub_Te k hT)⟩)))))
        · exact False.elim ((hVm_sub k hV.1.1).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨k, hyTb⟩))))
      · rintro _ ⟨pa, rfl⟩
        refine ⟨SmoothModelGrope4D.bdry_subset_bodyCarrier G_tgt ⟨pa, rfl⟩, ?_⟩
        let q_flip : attachingRegion := ⟨(pa.1.1, ⟨flipV2 pa.1.2.1, mem_closedBall_zero_iff.mpr (by
          have hsq : ‖flipV2 pa.1.2.1‖ ^ 2 = ‖pa.1.2.1‖ ^ 2 := by
            rw [euc2_norm_sq_expand, euc2_norm_sq_expand]; simp [flipV2]
          nlinarith [norm_nonneg (flipV2 pa.1.2.1), norm_nonneg pa.1.2.1, mem_closedBall_zero_iff.mp pa.1.2.2])⟩), pa.2⟩
        have hbf : b_tgt.flipV.map q_flip = b_tgt.map pa := by
          change b_tgt.map _ = b_tgt.map pa
          congr 1; apply Subtype.ext
          exact Prod.ext rfl (Subtype.ext (by ext i; fin_cases i <;> simp [flipVAttachingCoord, q_flip, flipV2]))
        let z_in : Euc4 := euc2ProdToEuc4 ((1 / 2 : ℝ) • q_flip.1.1.1, q_flip.1.2.1)
        have hzin_1 : ‖(euc4ToEuc2Prod z_in).1‖ = 1 / 2 := by
          simp [z_in, norm_smul, mem_sphere_zero_iff_norm.mp q_flip.2]
        have hzin_2 : ‖(euc4ToEuc2Prod z_in).2‖ ≤ 1 := by
          simp [z_in, mem_closedBall_zero_iff.mp q_flip.1.2.2]
        have hEq_tb : φ_tube k (tubeNeck4D 1 1 (wScale k) z_in) = b_tgt.map pa := by
          rw [hInner k z_in hzin_1 hzin_2, ← hbf, hbtgt_eq q_flip, hDcl_near _ _ (by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hbds k).1, tgReflX2D_norm,
              mem_sphere_zero_iff_norm.mp q_flip.2, mul_one]; linarith only [(hbds k).1])]
          congr 1; apply congrArg euc2ProdToEuc4
          simp only [z_in, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]; norm_num
        exact ⟨tubeNeck4D 1 1 (wScale k) z_in, ⟨z_in, ⟨hzin_1.ge, by linarith, hzin_2⟩, rfl⟩, hEq_tb⟩
    · exact Set.disjoint_left.mpr fun y hyG hC => by
        rcases hGtgt_body hyG with (⟨p, -, rfl⟩ | hT) | hV
        · exact Set.disjoint_left.mp hD_disj_allC (hDcl_sub_Dext ⟨p, rfl⟩) hC
        · exact Set.disjoint_left.mp hUA1_disj_allC (hTe4_sub_UA1 k (Or.inl (hTeth_sub_Te k hT))) hC
        · exact (hVm_sub k hV.1.1).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hC)))))
    · exact Set.disjoint_left.mpr fun y hyG hF' => by
        rcases hGtgt_body hyG with (⟨p, -, rfl⟩ | hT) | hV
        · exact Set.disjoint_left.mp hD_disj_otherF (hDcl_sub_Dext ⟨p, rfl⟩) hF'
        · exact Set.disjoint_left.mp hUA1_disj_otherF (hTe4_sub_UA1 k (Or.inl (hTeth_sub_Te k hT))) hF'
        · exact (hVm_sub k hV.1.1).2 (Or.inl (Or.inl (Or.inl (Or.inr hF'))))
    · exact Set.disjoint_left.mpr fun y hyG hE => by
        rcases hGtgt_body hyG with (⟨p, -, rfl⟩ | hT) | hV
        · exact Set.disjoint_left.mp hD_disj_otherExt (hDcl_sub_Dext ⟨p, rfl⟩) hE
        · exact Set.disjoint_left.mp hUA1_disj_otherExt (hTe4_sub_UA1 k (Or.inl (hTeth_sub_Te k hT))) hE
        · exact (hVm_sub k hV.1.1).2 (Or.inl (Or.inl (Or.inr hE)))
  choose b_tgt G_tgt hbtgt_eq hGtgt_pieces hGtgt_body_W hGtgt_caps hGtgt_open
      hGtgt_inter_tb hGtgt_allC hGtgt_otherF hGtgt_otherExt using hTgt_ex
  have hGtgt_caps_UA1 (k : Fin m) : SmoothModelGrope4D.capsCarrier (G_tgt k) ⊆ U_A1 := by
    rw [hGtgt_caps k]; exact (hTeth_caps k).trans (subset_union_right.trans (hTe4_sub_UA1 k))
  have hGtgt_open_UA1 (k : Fin m) : SmoothModelGrope4D.openCapsCarrier (G_tgt k) ⊆ U_A1 :=
    (step1_grope_openCaps_sub_caps (G_tgt k)).trans (hGtgt_caps_UA1 k)
  have hGtgt_car_pieces (k : Fin m) :
      (G_tgt k).carrier ⊆ Set.range (D_e k).disc.framing ∪ (T_e4 k).carrier ∪ V_merid k := by
    rintro y (hyB | hyC)
    · rcases hGtgt_pieces k hyB with (hD | hT) | hV
      · exact Or.inl (Or.inl (hDeth_sub_De k hD))
      · exact Or.inl (Or.inr (Or.inl (hTeth_sub_Te k hT)))
      · exact Or.inr hV
    · rw [hGtgt_caps k] at hyC
      exact Or.inl (Or.inr (Or.inr (hTeth_caps k hyC)))
  have hGtgt_car_pw : Pairwise fun k₁ k₂ : Fin m => Disjoint (G_tgt k₁).carrier (G_tgt k₂).carrier := by
    intro k₁ k₂ hne; rw [Set.disjoint_left]; intro y hy1 hy2
    rcases hGtgt_car_pieces k₁ hy1 with (hD1 | hT1) | hV1
    · rcases hGtgt_car_pieces k₂ hy2 with (hD2 | hT2) | hV2
      · exact Set.disjoint_left.mp (hDe_pw hne) hD1 hD2
      · exact Set.disjoint_left.mp (hTe4_disj_otherDe k₂ k₁ hne.symm) hT2 hD1
      · exact (hVm_sub k₂ hV2).2 (Or.inr (mem_iUnion.mpr ⟨k₁, by simp [hne, hD1]⟩))
    · rcases hGtgt_car_pieces k₂ hy2 with (hD2 | hT2) | hV2
      · exact Set.disjoint_left.mp (hTe4_disj_otherDe k₁ k₂ hne) hT1 hD2
      · exact Set.disjoint_left.mp (hTe4_car_pw hne) hT1 hT2
      · exact (hVm_sub k₂ hV2).2 (Or.inr (mem_iUnion.mpr ⟨k₁, by simp [hne, hT1]⟩))
    · rcases hGtgt_car_pieces k₂ hy2 with (hD2 | hT2) | hV2
      · exact (hVm_sub k₁ hV1).2 (Or.inr (mem_iUnion.mpr ⟨k₂, by simp [hne.symm, hD2]⟩))
      · exact (hVm_sub k₁ hV1).2 (Or.inr (mem_iUnion.mpr ⟨k₂, by simp [hne.symm, hT2]⟩))
      · exact Set.disjoint_left.mp (hVm_pw hne) hV1 hV2
  exact ⟨{
    r_k := r_k, ρ_k := ρ_k, wScale := wScale, U_tube := U_tube, φ_tube := φ_tube
    b_tgt := b_tgt, G_tgt := G_tgt
    hrk0 := fun k => (hbds k).1
    hrk_lt := fun k => by linarith only [(hbds k).2.1, (hbds k).2.2.1]
    hρk0 := fun k => (hbds k).2.2.2.2.2.1
    hρk1 := fun k => (hbds k).2.2.2.2.2.2.1
    hw0 := fun k => (hbds k).2.2.2.2.2.2.2.1
    hwMax := fun k => (hbds k).2.2.2.2.2.2.2.2
    hUt_open := hUt_open, hUt_sub := hUt_sub
    hφ_cd := hφ_cd, hφ_bij := hφ_bij, hφ_inj := hφ_inj
    hOuter := hOuter
    hInner := fun k p => by
      rw [hbtgt_eq k p]
      have hz1 : ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1.1, p.1.2.1))).1‖ = 1 / 2 := by
        simp [norm_smul, mem_sphere_zero_iff_norm.mp p.2]
      have hz2 : ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1.1, p.1.2.1))).2‖ ≤ 1 := by
        simp [mem_closedBall_zero_iff.mp p.1.2.2]
      rw [hInner k _ hz1 hz2]
      congr 1; apply congrArg euc2ProdToEuc4
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]; norm_num
    hTube_sub := fun k y hy => by
      obtain ⟨⟨hyO, hyF⟩, hnot⟩ := hTube_sub k hy
      refine ⟨⟨hyO, hyF⟩, ?_⟩
      rintro (((hC | hF') | hU) | hB)
      · exact hnot (Or.inl (Or.inl (hOF_inter_Zcore ⟨hyO, hC⟩)))
      · exact hnot (Or.inl (Or.inr (Or.inl hF')))
      · exact Set.disjoint_left.mp hUA1_disj_OF hU hyO
      · exact hnot (Or.inr hB)
    hTube_pw := hTube_pw
    hStart_disj := hStart_disj
    hStart_near := fun k u v hlo hhi hv => fun hC => (hStart_near k u v hlo hhi hv).2 (Or.inl hC)
    hGtgt_body_sub_W := hGtgt_body_W
    hGtgt_caps_sub_UA1 := hGtgt_caps_UA1
    hGtgt_open_sub_UA1 := hGtgt_open_UA1
    hGtgt_car_sub_W := fun k y hy => by
      rcases hy with hyB | hyC
      · obtain ⟨hVU, hnb⟩ := hGtgt_body_W k hyB
        exact ⟨hVU.elim (fun h => hVext_sub_W h) (fun h => hUA1_sub_W h), hnb⟩
      · exact ⟨hUA1_sub_W (hGtgt_caps_UA1 k hyC), Set.disjoint_left.mp hUA1_disj_bad (hGtgt_caps_UA1 k hyC)⟩
    hGtgt_car_pw := hGtgt_car_pw
    hGtgt_body_pw := fun k₁ k₂ hne => (hGtgt_car_pw hne).mono subset_union_left subset_union_left
    hGtgt_open_disj_body := fun k₁ k₂ => by
      by_cases hkk : k₁ = k₂
      · subst hkk; exact m2_04c1_openCaps_disj_body (G_tgt k₁)
      · exact (hGtgt_car_pw hkk).mono ((step1_grope_openCaps_sub_caps (G_tgt k₁)).trans subset_union_right) subset_union_left
    hGtgt_inter_tube := hGtgt_inter_tb
    hGtgt_disj_other_tube := fun k₁ k₂ hne => Set.disjoint_left.mpr fun y hyG hyTb => by
      rcases hyG with hyB | hyC
      · rcases hGtgt_pieces k₁ hyB with (hD1 | hT1) | hV1
        · exact Set.disjoint_left.mp (hEnd_disj_other k₂ k₁ hne.symm) hyTb hD1
        · exact Set.disjoint_left.mp hUA1_disj_OF (hTe4_sub_UA1 k₁ (Or.inl (hTeth_sub_Te k₁ hT1))) (hTube_sub k₂ hyTb).1.1
        · exact (hVm_sub k₁ hV1).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨k₂, hyTb⟩)))
      · exact Set.disjoint_left.mp hUA1_disj_OF (hGtgt_caps_UA1 k₁ hyC) (hTube_sub k₂ hyTb).1.1
    hGtgt_disj_allC := fun k => (hGtgt_allC k).union_left (hUA1_disj_allC.mono_left (hGtgt_caps_UA1 k))
    hGtgt_disj_otherF := fun k => (hGtgt_otherF k).union_left (hUA1_disj_otherF.mono_left (hGtgt_caps_UA1 k))
    hGtgt_disj_otherExt := fun k => (hGtgt_otherExt k).union_left (hUA1_disj_otherExt.mono_left (hGtgt_caps_UA1 k))
    hGtgt_open_disj_tubes := fun k₁ k₂ =>
      hUA1_disj_OF.mono (hGtgt_open_UA1 k₁) (fun _ hy => (hTube_sub k₂ hy).1.1) }⟩

end PatchDisjointH4Necks

/-! ## Section 2 — Isolated Open Stage-(3,4) Rooms from Pairwise Carrier-Disjoint Height-4 Gropes -/

section IsolatedRooms

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Isolated Stage-(3,4) Room Extractor (`p1bStep3_uniDrv_isolated_rooms_of_disjointCarriers_h4`)**:
Given ANY locally finite, pairwise carrier-disjoint family `G4 : ∀ a : A, SmoothModelGrope4D (b a) 4`
contained in open control sets `Ω_ctrl a` and avoiding closed `Z_all` away from `range (b a).map`,
constructs pairwise-disjoint isolated open rooms `R_room : A → Set M` housing every Stage-(3,4)
height-2 sub-grope `(step1Height4Sub2Grope (G4 a) q).carrier \ bdy` inside `R_room a ⊆ Ω_ctrl a`,
avoiding `K`, `Z_all`, and ALL Stage-(1,2) bodies `step1Stage12Body (G4 a')`, with finite fibers! -/
theorem p1bStep3_uniDrv_isolated_rooms_of_disjointCarriers_h4
    {K : Set M} (hK_cl : IsClosed K)
    {A : Type} {b : A → FramedDiskBoundary M K}
    (G4 : ∀ a : A, SmoothModelGrope4D (b a) 4)
    (hCar_pw : Pairwise fun a₁ a₂ : A => Disjoint (G4 a₁).carrier (G4 a₂).carrier)
    (hCar_lf : LocallyFinite fun a : A => (G4 a).carrier)
    (Ω_ctrl : A → Set M) (hΩ_open : ∀ a, IsOpen (Ω_ctrl a))
    (hG4_ctrl : ∀ a, (G4 a).carrier ⊆ Ω_ctrl a)
    (Z_all : Set M) (hZ_cl : IsClosed Z_all)
    (hG4_disj_Z : ∀ a, Disjoint ((G4 a).carrier \ Set.range (b a).map) Z_all) :
    ∃ R_room : A → Set M,
      (∀ a, IsOpen (R_room a)) ∧
      (∀ a, Disjoint (R_room a) K) ∧
      (Pairwise fun a₁ a₂ : A => Disjoint (R_room a₁) (R_room a₂)) ∧
      (∀ a, Disjoint (R_room a) Z_all) ∧
      (∀ a a', Disjoint (R_room a) (step1Stage12Body (G4 a'))) ∧
      (∀ a (q : Step1Height4Sub2Idx (G4 a)),
        (step1Height4Sub2Grope (G4 a) q).carrier \ Set.range (step1Height4Sub2Bdy (G4 a) q).map ⊆
          R_room a) ∧
      (∀ a, R_room a ⊆ Ω_ctrl a) ∧
      (∀ a₀ : A, {p : Σ a : A, Step1Height4Sub2Idx (G4 a) | p.1 = a₀}.Finite) := by
  classical
  obtain ⟨Ω_cap, hΩc_open, hΩc_sub, hΩc_ctrl, hΩc_pw⟩ :=
    step1_locallyFinite_disjoint_open_nbhds (fun a => (G4 a).carrier) Ω_ctrl
      (fun a => m2_04c1_isCompact_carrier (G4 a)) hΩ_open hG4_ctrl hCar_pw hCar_lf
  have hSt12_cl (a : A) : IsClosed (step1Stage12Body (G4 a)) := by
    dsimp only [step1Stage12Body]
    exact (((G4 a).stage.toThickened.isCompact_thickening.isClosed.union
      (isClosed_iUnion_of_finite fun j => ((G4 a).childA j).stage.toThickened.isCompact_thickening.isClosed)).union
      (isClosed_iUnion_of_finite fun j => ((G4 a).childB j).stage.toThickened.isCompact_thickening.isClosed))
  let R_room (a : A) : Set M := Ω_cap a \ (K ∪ Z_all ∪ step1Stage12Body (G4 a))
  refine ⟨R_room,
    fun a => (hΩc_open a).sdiff ((hK_cl.union hZ_cl).union (hSt12_cl a)),
    fun a => Set.disjoint_left.mpr fun _ hx hK => hx.2 (Or.inl (Or.inl hK)),
    fun a₁ a₂ hne => (hΩc_pw hne).mono sdiff_subset sdiff_subset,
    fun a => Set.disjoint_left.mpr fun _ hx hZ => hx.2 (Or.inl (Or.inr hZ)),
    fun a a' => ?_,
    fun a q => ?_,
    fun a => sdiff_subset.trans (hΩc_ctrl a),
    fun a₀ => ?_⟩
  · by_cases haa : a' = a
    · subst haa; exact Set.disjoint_left.mpr fun _ hx hS => hx.2 (Or.inr hS)
    · exact (hΩc_pw (Ne.symm haa)).mono sdiff_subset
        ((step1Stage12Body_sub_body (G4 a')).trans (subset_union_left.trans (hΩc_sub a')))
  · rintro y ⟨hyCar, hynb⟩
    have hyG : y ∈ (G4 a).carrier := m2_04c1_sub2_carrier_sub_G4 (G4 a) q hyCar
    have hyNot12 : y ∉ step1Stage12Body (G4 a) :=
      Set.disjoint_left.mp (m2_04c1_sub2_sdiff_disj_stage12 (G4 a) q) ⟨hyCar, hynb⟩
    have hyNotB : y ∉ Set.range (b a).map := fun hb =>
      hyNot12 (Or.inl (Or.inl ((G4 a).stage.toThickened.bdry_subset hb)))
    refine ⟨hΩc_sub a hyG, ?_⟩
    rintro ((hK | hZ) | h12)
    · exact Set.disjoint_left.mp (m2_04c1_carrier_disj_K (G4 a)) hyG hK
    · exact Set.disjoint_left.mp (hG4_disj_Z a) ⟨hyG, hyNotB⟩ hZ
    · exact hyNot12 h12
  · have hEq : {p : Σ a : A, Step1Height4Sub2Idx (G4 a) | p.1 = a₀} =
        Set.range (fun q : Step1Height4Sub2Idx (G4 a₀) => (⟨a₀, q⟩ : Σ a : A, Step1Height4Sub2Idx (G4 a))) := by
      ext ⟨a, q⟩; simp only [Set.mem_ofPred_eq, Set.mem_range]
      constructor
      · intro ha; subst ha; exact ⟨q, rfl⟩
      · rintro ⟨q', h⟩; exact (Sigma.mk.inj h).1.symm
    rw [hEq]; exact Set.finite_range _

end IsolatedRooms

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_patch_disjointCarrier_h4_necks_and_gropes
#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_isolated_rooms_of_disjointCarriers_h4
