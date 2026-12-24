/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_98_MasterAssemblyContract4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0_SelfHitSafeMultiReplace4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupC1_PoleToDonorMultiSlotRooms4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03B_GeneralizedExitRimAndSeamReady4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Cross-Group Base-vs-Tube Disjointness (`SwFinal_CrossAB`: `#22`, `#32`, `#38` + `#21`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_CrossAB_BaseDisjInOut4D`)

Compact (`≤ 28 KB`), non-circular cross-group disjointness engine closing the three hardest
base-cap-vs-tube ledger fields (`#22 hIn_disj_otherBase`, `#32 hOut_disj_allBase`, `#38 hD_disj_allBase`,
plus `#21 hIn_disj_ownBase` and 1-line `SwFinal_98.SwFinalInstCrossPack` assembly):

1. **`swFinalCrossAB_outAndThinDonorUnion_closed_and_clear`**:
   For ANY `A_out` satisfying `hOut_lf`, `#33 hOut_obs`, and `AllCores`-clearance (e.g. `InstC` via
   `SwFinal_GroupC1`'s `W_out`), proves that `Z_outD := OutUnion A_out ∪ ThinDonorUnion R` is
   **closed** and unconditionally disjoint from EVERY `Set.range (G.C y).disc.core`, EVERY Stage-1
   thickening `(S1.T k).stage.toThickened.thickening`, EVERY attaching boundary
   `Set.range (extra05E_sub25_parBdry y).map`, and EVERY Stage-1 torus `(S1.t k).torusMap j '' modelPuncturedTorus4D`
   — matching `SwFinal_GroupA4`'s `Z_user` hypotheses verbatim!
2. **`swFinalCrossAB_fields_32_38_of_unionClear`** & **`swFinalCrossAB_fields_32_38_of_Ubox_clear`**:
   1-line closers of verbatim **`#32 hOut_disj_allBase`** and **`#38 hD_disj_allBase`** from either
   `Z_outD`-avoidance or `GroupC1` `U_box`-room separation.
3. **`swFinalCrossAB_upgrade_base_for_32_38_and_otherBends`**:
   Automatic fiberwise normal-thinning upgrade (`SwFinal_GroupE2`) converting ANY `C_raw` (with
   `SwFinalInstAPack` + punctured-2D-core & puncture-collar clearance of `Z_outD ∪ ForeignBends`)
   into `C` preserving ALL 17 `SwFinalInstAPack` fields, `core`, verbatim `#17 hRim_in`, and
   `BasePunc C x ⊆ BasePunc C_raw x`, while simultaneously closing **`#32 hOut_disj_allBase`**,
   **`#38 hD_disj_allBase`**, AND the entire `A_bend`-half of **`#22 hIn_disj_otherBase`**!
4. **`swFinalCrossAB_allBasePunc_closed_and_clear_wire03B`** & **`swFinalCrossAB_poleCyl_clear_allBasePunc`**:
   Unconditionally proves (from ONLY `#10 hC_punc_lower`, `#13 hBase_lf`, `#14 hBase_P1`, already in
   `SwFinalInstAPack`!) that `Z_bases := ⋃ y, swFinalBasePunc C u δ y` is **closed** and disjoint
   from EVERY `swP1Wire03BRetHalf S1 k` and EVERY `swP1Wire03BOpenTor S1 t` — letting `InstB` pass
   `Z_user ⊇ Z_bases` directly into `SwP1Wire_03B` with ZERO circularity! Also extracts an automatic
   `Z_bases`-clear pole cylinder `(r_u > 0, R_cap > 1)` around every donor pole `z_p i`.
5. **`swFinalCrossAB_fields_21_22_of_split`** & **`swFinalCrossAB_instCrossPack_of_seam_and_outClear`**:
   Closes verbatim **`#22 hIn_disj_otherBase`** and **`#21 hIn_disj_ownBase`** from split incoming
   tubes (`A_bend ∪ A_ext ∪ A_collar`), plus 1-line `SwFinal_98.SwFinalInstCrossPack` assembly!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section CrossABBaseDisjInOut

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
  {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
  {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {R : Bool → CdxAstraV3BDonorFamily Sel}
  {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
    SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
  {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
    SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}

local notation "I_par" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
local notation "I_pos" => SwFinalGroupFPosIdx Sel
local notation "J_don" => Bool × S2BPuncIdx Sel

/-! ## Section 1: Global Union Abbreviations & Compactness/Boundary Helpers -/

/-- Global union of all outgoing pole-to-donor tubes `(A_out i).F '' cdx25B_annulus`. -/
abbrev swFinalCrossABOutUnion
    (A_out : J_don → Cdx25B2RegularAnnulus M) : Set M :=
  ⋃ i : J_don, (A_out i).F '' cdx25B_annulus

/-- Combined outgoing-tube + thin-donor closed obstacle `Z_outD` for Group A (`#32` + `#38`). -/
abbrev swFinalCrossABOutAndThinDonorUnion
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (A_out : J_don → Cdx25B2RegularAnnulus M) : Set M :=
  swFinalCrossABOutUnion A_out ∪ swFinalE1ThinDonorUnion R

/-- Global union of all positive-branch punctured bases `⋃ y, swFinalBasePunc C u δ y` (`Z_bases`). -/
abbrev swFinalCrossABAllBasePunc
    (C : ∀ x : I_pos, SmoothCap4D (extra05E_sub25_parBdry x.1))
    {g : I_pos → ℕ} (u : ∀ x, Fin (g x) → Euc 2) (δ : ∀ x, Fin (g x) → ℝ) : Set M :=
  ⋃ y : I_pos, swFinalBasePunc C u δ y

private lemma swFinalCrossAB_isCompact_annulus : IsCompact cdx25B_annulus := by
  have hEq : cdx25B_annulus =
      euc2ProdToEuc4 '' ((Metric.closedBall (0 : Euc 2) (3 / 2) \ Metric.ball (0 : Euc 2) 1) ×ˢ ClosedD2) := by
    ext z; constructor
    · intro hz
      refine ⟨euc4ToEuc2Prod z, ⟨⟨?_, ?_⟩, mem_closedBall_zero_iff.mpr hz.2.2⟩,
        euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      · exact mem_closedBall_zero_iff.mpr hz.2.1
      · simp only [Metric.mem_ball, dist_zero_right, not_lt]; exact hz.1
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hu2⟩, hv⟩, rfl⟩
      simp only [cdx25B_annulus, mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact ⟨not_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hu2),
        mem_closedBall_zero_iff.mp hu1, mem_closedBall_zero_iff.mp hv⟩
  rw [hEq]
  exact (((isCompact_closedBall (0 : Euc 2) (3 / 2)).diff Metric.isOpen_ball).prod
    (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous

omit [SecondCountableTopology M] in
private lemma swFinalCrossAB_isClosed_annulusImage (A : Cdx25B2RegularAnnulus M) :
    IsClosed (A.F '' cdx25B_annulus) :=
  (swFinalCrossAB_isCompact_annulus.image_of_continuousOn (A.hcd.continuousOn.mono A.hSub)).isClosed

private lemma swFinalCrossAB_isClosed_basePunc
    (C : ∀ x : I_pos, SmoothCap4D (extra05E_sub25_parBdry x.1))
    {g : I_pos → ℕ} (u : ∀ x, Fin (g x) → Euc 2) (δ : ∀ x, Fin (g x) → ℝ) (x : I_pos) :
    IsClosed (swFinalBasePunc C u δ x) := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  have hS : IsClosed {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} := by
    rw [show {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} =
        ⋂ j : Fin (g x), {p : StandardHandle | δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} by ext p; simp]
    exact isClosed_iInter fun j => isClosed_le continuous_const
      (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)
  exact (hS.isCompact.image (C x).disc.framing.continuous).isClosed

private lemma swFinalCrossAB_stage1_sub_slotObs (x : I_par) (k : Qv.Q.S.κ) :
    (S1.T k).stage.toThickened.thickening ⊆ swFinalSlotObs sep x := by
  intro y hy
  by_cases hkx : k = x.1
  · subst hkx; exact Or.inl (Or.inl (Or.inr hy))
  · refine Or.inl (Or.inl (Or.inl ?_))
    unfold swBBPush06ParBranchP1Obs
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨⟨k, hkx⟩, hy⟩)))))

private lemma swFinalCrossAB_parBdry_eq (y : I_par) (q : attachingRegion) :
    (extra05E_sub25_parBdry y).map q =
      (S1.t y.1).torusMap (s2bParBranchTorusIdx y).2.1
        (if y.2.1.isLeft then torusBasisAMap q else torusBasisBMap q) := by
  rcases y with ⟨k, ⟨s, hp⟩⟩
  obtain ⟨hG, _, hA, hB⟩ := S1.stage1_basis_props k
  cases s with
  | inl j₀ =>
    have hcast : (j₀.cast (sep.hG_eq k)).cast hG.symm = j₀ := Fin.ext rfl
    simpa [extra05E_sub25_parBdry, s2bParBdry, s2bParBranchTorusIdx, hcast] using
      hA (j₀.cast (sep.hG_eq k)) q
  | inr j₀ =>
    have hcast : (j₀.cast (sep.hG_eq k)).cast hG.symm = j₀ := Fin.ext rfl
    simpa [extra05E_sub25_parBdry, s2bParBdry, s2bParBranchTorusIdx, hcast] using
      hB (j₀.cast (sep.hG_eq k)) q

private lemma swFinalCrossAB_parBdry_sub_stage1 (y : I_par) :
    Set.range (extra05E_sub25_parBdry y).map ⊆ (S1.T y.1).stage.toThickened.thickening := by
  rintro _ ⟨q, rfl⟩
  rw [swFinalCrossAB_parBdry_eq (sep := sep) y q, S1.stage1_thickening_eq]
  refine Or.inr (Set.mem_iUnion.mpr ⟨(s2bParBranchTorusIdx y).2.1, _, ?_, rfl⟩)
  cases y.2.1.isLeft
  · exact (torusBasis_mem_and_not_bdry.2 q).1
  · exact (torusBasis_mem_and_not_bdry.1 q).1

/-! ## Section 2: Closed `Z_outD` Clearance & Ledger Fields `#32` (`hOut_disj_allBase`) + `#38` (`hD_disj_allBase`) -/

/-- **Closed `Z_outD := OutUnion ∪ ThinDonorUnion` Clearance Package
(`swFinalCrossAB_outAndThinDonorUnion_closed_and_clear`)**:
For ANY `A_out` satisfying `hOut_lf`, `#33 hOut_obs`, and `AllCores`-clearance (e.g. `InstC` via
`SwFinal_GroupC1.W_out`), certifies that `Z_outD` is closed and disjoint from ALL `G.C y` cores,
ALL Stage-1 thickenings `(S1.T k)`, ALL parallel-branch boundaries `extra05E_sub25_parBdry y`,
and ALL Stage-1 tori `(S1.t k).torusMap j '' modelPuncturedTorus4D` — feeding straight into
`SwFinal_GroupA4`'s `Z_user` and `InstA`! -/
theorem swFinalCrossAB_outAndThinDonorUnion_closed_and_clear
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (A_out : J_don → Cdx25B2RegularAnnulus M)
    (hOut_lf : LocallyFinite (fun i : J_don => (A_out i).F '' cdx25B_annulus))
    (hOut_obs : ∀ x (j : Fin (swFinalGroupF_g Sel x)),
      Disjoint ((A_out (swFinalGroupF_slot Sel x j)).F '' cdx25B_annulus) (swFinalSlotObs sep x.1))
    (hOut_allCores : ∀ i : J_don,
      Disjoint ((A_out i).F '' cdx25B_annulus) (⋃ y : I_par, Set.range (G.C y).disc.core)) :
    let Z_outD := swFinalCrossABOutAndThinDonorUnion R A_out
    IsClosed Z_outD ∧
    Disjoint Z_outD (⋃ y : I_par, Set.range (G.C y).disc.core) ∧
    (∀ k : Qv.Q.S.κ, Disjoint Z_outD (S1.T k).stage.toThickened.thickening) ∧
    (∀ y : I_par, Disjoint Z_outD (Set.range (extra05E_sub25_parBdry y).map)) ∧
    (∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g),
      Disjoint Z_outD ((S1.t k).torusMap j '' modelPuncturedTorus4D)) := by
  intro Z_outD
  obtain ⟨_, hThin_cl, _, _, _, _, _, hThin_all, _⟩ := swFinalE1_donorUnions_closed_and_clear h04A
  have hOut_cl : IsClosed (swFinalCrossABOutUnion A_out) :=
    hOut_lf.isClosed_iUnion (fun i => swFinalCrossAB_isClosed_annulusImage (A_out i))
  have hOut_cores : Disjoint (swFinalCrossABOutUnion A_out) (⋃ y : I_par, Set.range (G.C y).disc.core) :=
    Set.disjoint_iUnion_left.mpr hOut_allCores
  have hThin_cores : Disjoint (swFinalE1ThinDonorUnion R) (⋃ y : I_par, Set.range (G.C y).disc.core) :=
    hThin_all.mono_right Set.subset_union_right
  have hOut_stage1 (k : Qv.Q.S.κ) :
      Disjoint (swFinalCrossABOutUnion A_out) (S1.T k).stage.toThickened.thickening := by
    refine Set.disjoint_iUnion_left.mpr fun i => ?_
    obtain ⟨⟨x, j⟩, hEq⟩ := (swFinalGroupF_slot_bijective Sel).2 i
    rw [← hEq]
    exact (hOut_obs x j).mono_right (swFinalCrossAB_stage1_sub_slotObs x.1 k)
  have hThin_stage1 (k : Qv.Q.S.κ) :
      Disjoint (swFinalE1ThinDonorUnion R) (S1.T k).stage.toThickened.thickening :=
    (hThin_all.mono_right (Set.subset_union_left.trans Set.subset_union_left)).mono_right
      ((Set.subset_iUnion (fun m => (S1.T m).stage.toThickened.thickening) k).trans
        (Set.subset_union_left.trans Set.subset_union_left))
  have hZ_stage1 (k : Qv.Q.S.κ) : Disjoint Z_outD (S1.T k).stage.toThickened.thickening :=
    (hOut_stage1 k).union_left (hThin_stage1 k)
  refine ⟨hOut_cl.union hThin_cl, hOut_cores.union_left hThin_cores, hZ_stage1,
    fun y => (hZ_stage1 y.1).mono_right (swFinalCrossAB_parBdry_sub_stage1 (sep := sep) y),
    fun k j => (hZ_stage1 k).mono_right fun _ hy =>
      S1.stage1_thickening_eq k ▸ Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)⟩

/-- **1-Line Closer of Ledger Fields `#32` (`hOut_disj_allBase`) & `#38` (`hD_disj_allBase`) from `Z_outD`**. -/
theorem swFinalCrossAB_fields_32_38_of_unionClear
    (C : ∀ x : I_pos, SmoothCap4D (extra05E_sub25_parBdry x.1))
    {g : I_pos → ℕ} (u : ∀ x, Fin (g x) → Euc 2) (δ : ∀ x, Fin (g x) → ℝ)
    (A_out : J_don → Cdx25B2RegularAnnulus M)
    (hClear : ∀ x : I_pos, Disjoint (swFinalBasePunc C u δ x) (swFinalCrossABOutAndThinDonorUnion R A_out)) :
    -- `#32 hOut_disj_allBase`
    (∀ (i : J_don) (x : I_pos),
      Disjoint ((A_out i).F '' cdx25B_annulus) (swFinalBasePunc C u δ x)) ∧
    -- `#38 hD_disj_allBase`
    (∀ (i : J_don) (x : I_pos),
      Disjoint (swFinalThinDonor R i) (swFinalBasePunc C u δ x)) :=
  ⟨fun i x => ((hClear x).mono_right ((Set.subset_iUnion (fun j => (A_out j).F '' cdx25B_annulus) i).trans
      Set.subset_union_left)).symm,
   fun i x => ((hClear x).mono_right ((Set.subset_iUnion (swFinalE1ThinDonor R) i).trans
      Set.subset_union_right)).symm⟩

/-- **1-Line Closer of Ledger Fields `#32` & `#38` from `SwFinal_GroupC1` `U_box` Room Separation**. -/
theorem swFinalCrossAB_fields_32_38_of_Ubox_clear
    (C : ∀ x : I_pos, SmoothCap4D (extra05E_sub25_parBdry x.1))
    {g : I_pos → ℕ} (u : ∀ x, Fin (g x) → Euc 2) (δ : ∀ x, Fin (g x) → ℝ)
    (U_box : J_don → Set M) (A_out : J_don → Cdx25B2RegularAnnulus M)
    (hOut_in_Ubox : ∀ i : J_don, (A_out i).F '' cdx25B_annulus ⊆ U_box i)
    (hBase_disj_Ubox : ∀ (x : I_pos) (i : J_don), Disjoint (swFinalBasePunc C u δ x) (U_box i))
    (hBase_disj_D : ∀ x : I_pos, Disjoint (swFinalBasePunc C u δ x) (swFinalE1ThinDonorUnion R)) :
    (∀ (i : J_don) (x : I_pos),
      Disjoint ((A_out i).F '' cdx25B_annulus) (swFinalBasePunc C u δ x)) ∧
    (∀ (i : J_don) (x : I_pos),
      Disjoint (swFinalThinDonor R i) (swFinalBasePunc C u δ x)) :=
  ⟨fun i x => ((hBase_disj_Ubox x i).mono_right (hOut_in_Ubox i)).symm,
   fun i x => ((hBase_disj_D x).mono_right (Set.subset_iUnion (swFinalE1ThinDonor R) i)).symm⟩

/-- **Master Base-Cap Cross-Disjointness Upgrade (`swFinalCrossAB_upgrade_base_for_32_38_and_otherBends`)**:
Upgrades ANY `C_raw` satisfying `SwFinalInstAPack` whose punctured 2D core and puncture collars avoid
`Z_outD ∪ ForeignBends x` (with `Z_outD` and `ForeignBends x` clearing `extra05E_sub25_parBdry x.1`)
via `SwFinal_GroupE2.swFinalE2_thin_cap_clear_closed_preserve_keep` into `C` preserving ALL 17
`SwFinalInstAPack` fields, `core`, verbatim `#17 hRim_in` on all puncture collars, and
`swFinalBasePunc C u δ x ⊆ swFinalBasePunc C_raw u δ x`, while simultaneously closing:
- **`#32 hOut_disj_allBase`**,
- **`#38 hD_disj_allBase`**, AND
- **the `A_bend`-half of `#22 hIn_disj_otherBase`** (`∀ x y j, x ≠ y → Disjoint (S_bend (slot x j)) (BasePunc C y)`)! -/
theorem swFinalCrossAB_upgrade_base_for_32_38_and_otherBends
    (C_raw : ∀ x : I_pos, SmoothCap4D (extra05E_sub25_parBdry x.1))
    (R_src : I_pos → ℝ)
    (u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2)
    (δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ)
    (hInstA_raw : SwFinalInstAPack sep Sel R CA_ext CB_ext C_raw R_src u δ ε_p)
    (A_out : J_don → Cdx25B2RegularAnnulus M)
    (hZoutD_cl : IsClosed (swFinalCrossABOutAndThinDonorUnion R A_out))
    (hZoutD_bdy : ∀ x : I_pos,
      Disjoint (Set.range (extra05E_sub25_parBdry x.1).map) (swFinalCrossABOutAndThinDonorUnion R A_out))
    (S_bend : J_don → Set M)
    (hSbend_cl : ∀ i : J_don, IsClosed (S_bend i))
    (hSbend_lf : LocallyFinite S_bend)
    (hSbend_bdy : ∀ (i : J_don) (x : I_pos), i.2.1 ≠ x.1 →
      Disjoint (Set.range (extra05E_sub25_parBdry x.1).map) (S_bend i))
    (hCore_clear : ∀ (x : I_pos) (w : ClosedD2),
      (∀ l : Fin (swFinalGroupF_g Sel x), δ x l ≤ ‖w.1 - u x l‖) →
      (C_raw x).disc.core w ∉
        swFinalCrossABOutAndThinDonorUnion R A_out ∪
          ⋃ i : {i : J_don // i.2.1 ≠ x.1}, S_bend i.1)
    (hCol_clear : ∀ (x : I_pos) (p : StandardHandle),
      (∃ l : Fin (swFinalGroupF_g Sel x), p.1.1 ∈ Metric.closedBall (u x l) ((1 + ε_p x l) * δ x l)) →
      (∀ l : Fin (swFinalGroupF_g Sel x), δ x l ≤ ‖p.1.1 - u x l‖) →
      (C_raw x).disc.framing p ∉
        swFinalCrossABOutAndThinDonorUnion R A_out ∪
          ⋃ i : {i : J_don // i.2.1 ≠ x.1}, S_bend i.1) :
    ∃ C : ∀ x : I_pos, SmoothCap4D (extra05E_sub25_parBdry x.1),
      SwFinalInstAPack sep Sel R CA_ext CB_ext C R_src u δ ε_p ∧
      (∀ x (w : ClosedD2), (C x).disc.core w = (C_raw x).disc.core w) ∧
      (∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
        (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)) =
          (C_raw x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1))) ∧
      (∀ x, swFinalBasePunc C u δ x ⊆ swFinalBasePunc C_raw u δ x) ∧
      -- `#32 hOut_disj_allBase`
      (∀ (i : J_don) (x : I_pos),
        Disjoint ((A_out i).F '' cdx25B_annulus) (swFinalBasePunc C u δ x)) ∧
      -- `#38 hD_disj_allBase`
      (∀ (i : J_don) (x : I_pos),
        Disjoint (swFinalThinDonor R i) (swFinalBasePunc C u δ x)) ∧
      -- Foreign `S_bend` clearance (`A_bend`-half of `#22 hIn_disj_otherBase`)
      (∀ x y (j : Fin (swFinalGroupF_g Sel x)), x ≠ y →
        Disjoint (S_bend (swFinalGroupF_slot Sel x j)) (swFinalBasePunc C u δ y)) := by
  classical
  let Z_outD := swFinalCrossABOutAndThinDonorUnion R A_out
  let Z_for (x : I_pos) : Set M := Z_outD ∪ ⋃ i : {i : J_don // i.2.1 ≠ x.1}, S_bend i.1
  have hZfor_cl (x : I_pos) : IsClosed (Z_for x) :=
    hZoutD_cl.union ((hSbend_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun i => hSbend_cl i.1)
  have hZfor_bdy (x : I_pos) : Disjoint (Set.range (extra05E_sub25_parBdry x.1).map) (Z_for x) :=
    (hZoutD_bdy x).union_right (Set.disjoint_iUnion_right.mpr fun i => hSbend_bdy i.1 x i.2)
  have hStep (x : I_pos) :
      ∃ C' : SmoothCap4D (extra05E_sub25_parBdry x.1),
        (∀ w : ClosedD2, C'.disc.core w = (C_raw x).disc.core w) ∧
        (∀ (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
          C'.disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)) =
            (C_raw x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1))) ∧
        (∀ p : StandardHandle, ∃ v' : ClosedD2, C'.disc.framing p = (C_raw x).disc.framing (p.1, v')) ∧
        Set.InjOn C'.disc.extMap
          (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}) ∧
        Disjoint (C'.disc.framing '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x),
          δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}) (Z_for x) := by
    let E : Set (Euc 2) := {w : Euc 2 | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖w - u x j‖}
    let P_keep : Set (Euc 2) := ⋃ j : Fin (swFinalGroupF_g Sel x), Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j)
    have hE_cl : IsClosed E := by
      rw [show E = ⋂ j : Fin (swFinalGroupF_g Sel x), {w : Euc 2 | δ x j ≤ ‖w - u x j‖} by ext w; simp [E]]
      exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    have hPk_cl : IsClosed P_keep := isClosed_iUnion_of_finite fun j => Metric.isClosed_closedBall
    obtain ⟨C', _, _, _, _, _, _, _, _, hcore', hfr', hfib', hinj', hdisj'⟩ :=
      swFinalE2_thin_cap_clear_closed_preserve_keep (C_raw x) (hZfor_cl x) (hZfor_bdy x)
        hE_cl hPk_cl (r_lo := R_src x) (hInstA_raw.hCollar.hRsrc1 x) (hCore_clear x)
        (fun p hpPk hpE => hCol_clear x p (Set.mem_iUnion.mp hpPk) hpE)
    refine ⟨C', hcore', fun j q => ?_, hfib', hinj' E (hInstA_raw.hC_inj x), hdisj'⟩
    have hu_in_ball : u x j + δ x j • q.1.1.1 ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff]
      have htri := norm_add_le (u x j) (δ x j • q.1.1.1)
      have hq1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
      rw [norm_smul, Real.norm_of_nonneg (hInstA_raw.hCollar.hδ0 x j).le, hq1, mul_one] at htri
      have h1 := hInstA_raw.hCollar.hu_col_in x j
      have h2 := hInstA_raw.hCollar.hRsrc1 x
      have h3 := hInstA_raw.hCollar.hδ0 x j
      have h4 := hInstA_raw.hCollar.hε0 x j
      nlinarith
    let p_q : StandardHandle := (⟨u x j + δ x j • q.1.1.1, hu_in_ball⟩, q.1.2)
    have hp_Pk : p_q.1.1 ∈ P_keep := Set.mem_iUnion.mpr ⟨j, by
      rw [Metric.mem_closedBall, dist_eq_norm]
      change ‖u x j + δ x j • q.1.1.1 - u x j‖ ≤ _
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hInstA_raw.hCollar.hδ0 x j).le,
        mem_sphere_zero_iff_norm.mp q.2, mul_one]
      nlinarith [hInstA_raw.hCollar.hδ0 x j, hInstA_raw.hCollar.hε0 x j]⟩
    change C'.disc.extMap (handleToEuc4 p_q) = (C_raw x).disc.extMap (handleToEuc4 p_q)
    rw [C'.disc.extMap_eq, (C_raw x).disc.extMap_eq]
    exact hfr' p_q (Or.inl hp_Pk)
  choose C hC_core hC_rim hC_fib hC_inj hC_disj using hStep
  have hBase_sub (x : I_pos) : swFinalBasePunc C u δ x ⊆ swFinalBasePunc C_raw u δ x := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨v', hv'⟩ := hC_fib x p
    exact ⟨(p.1, v'), hp, hv'.symm⟩
  have hOpen_sub (x : I_pos) :
      (C x).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧
        ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} ⊆
      (C_raw x).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧
        ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨v', hv'⟩ := hC_fib x p
    exact ⟨(p.1, v'), hp, hv'.symm⟩
  obtain ⟨h32, h38⟩ := swFinalCrossAB_fields_32_38_of_unionClear C u δ A_out
    (fun x => (hC_disj x).mono_right Set.subset_union_left)
  have hInstA : SwFinalInstAPack sep Sel R CA_ext CB_ext C R_src u δ ε_p :=
    { hCollar := hInstA_raw.hCollar
      hC_inj := hC_inj
      hC_punc_lower := fun x => (hInstA_raw.hC_punc_lower x).mono_left (hOpen_sub x)
      hZeroWall := fun x u' hu' hE v => by
        let p : StandardHandle := (⟨u', Metric.ball_subset_closedBall (mem_ball_zero_iff.mpr hu')⟩, v)
        obtain ⟨v', hv'⟩ := hC_fib x p
        change (C x).disc.extMap (handleToEuc4 p) ∉ v6StepDKbB Qv
        rw [(C x).disc.extMap_eq, hv', ← (C_raw x).disc.extMap_eq]
        exact hInstA_raw.hZeroWall x u' hu' hE v'
      hBase_pw := fun x y hxy => (hInstA_raw.hBase_pw hxy).mono (hBase_sub x) (hBase_sub y)
      hBase_lf := hInstA_raw.hBase_lf.subset hBase_sub
      hBase_P1 := fun x => (hInstA_raw.hBase_P1 x).mono_left (hBase_sub x)
      hBase_zero := fun x y => (hInstA_raw.hBase_zero x y).mono_right (hBase_sub x)
      hBase_N := fun x => (hBase_sub x).trans (hInstA_raw.hBase_N x)
      hD_disj_allBase := h38
      hTop_core_base := fun i x => (hInstA_raw.hTop_core_base i x).mono_right (hBase_sub x) }
  refine ⟨C, hInstA, hC_core, hC_rim, hBase_sub, h32, h38, fun x y j hxy => ?_⟩
  have hne : (swFinalGroupF_slot Sel x j).2.1 ≠ y.1 := fun hEq => hxy (Subtype.ext hEq)
  exact ((hC_disj y).mono_right
    ((Set.subset_iUnion (fun i : {i : J_don // i.2.1 ≠ y.1} => S_bend i.1)
      ⟨swFinalGroupF_slot Sel x j, hne⟩).trans Set.subset_union_right)).symm

/-! ## Section 3: Unconditional `Z_bases` Clearance for `SwP1Wire_03B` (`W1`) & Ledger Fields `#22` + `#21` -/

/-- **Unconditional `Z_bases` Clearance for `SwP1Wire_03B` (`swFinalCrossAB_allBasePunc_closed_and_clear_wire03B`)**:
From ONLY `h04A.hHalf` + `#10 hC_punc_lower` + `#13 hBase_lf` + `#14 hBase_P1` (all inside
`SwFinalInstAPack`!), proves that `Z_bases := ⋃ y, swFinalBasePunc C u δ y` is:
1. **Closed**,
2. **Disjoint from `swP1Wire03BRetHalf S1 k`** for EVERY `k : Qv.Q.S.κ`, AND
3. **Disjoint from `swP1Wire03BOpenTor S1 t`** for EVERY `t : SwarmV5.SwarmStage1ParPunctureIdx S1`!
Thus `InstB` can pass `Z_user ⊇ Z_bases` straight into `SwP1Wire_03B` with ZERO circularity! -/
theorem swFinalCrossAB_allBasePunc_closed_and_clear_wire03B
    (H : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (C : ∀ x : I_pos, SmoothCap4D (extra05E_sub25_parBdry x.1))
    {g : I_pos → ℕ} (u : ∀ x, Fin (g x) → Euc 2) (δ : ∀ x, Fin (g x) → ℝ)
    (hC_punc_lower : ∀ x : I_pos, Disjoint
      ((C x).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧
        ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
      (S1.T x.1.1).stage.toThickened.thickening)
    (hBase_lf : LocallyFinite (swFinalBasePunc C u δ))
    (hBase_P1 : ∀ x : I_pos, Disjoint (swFinalBasePunc C u δ x) (swBBPush06ParBranchP1Obs sep x.1)) :
    let Z_bases := swFinalCrossABAllBasePunc C u δ
    IsClosed Z_bases ∧
    (∀ k : Qv.Q.S.κ, Disjoint (swP1Wire03BRetHalf S1 k) Z_bases) ∧
    (∀ t : SwarmV5.SwarmStage1ParPunctureIdx S1, Disjoint (swP1Wire03BOpenTor S1 t) Z_bases) := by
  intro Z_bases
  have hZ_cl : IsClosed Z_bases :=
    hBase_lf.isClosed_iUnion (swFinalCrossAB_isClosed_basePunc C u δ)
  have hRet_sub_base (k : Qv.Q.S.κ) : swP1Wire03BRetHalf S1 k ⊆ S1.B.swarmRetainedBase S1.ρ k := by
    rintro _ ⟨_, ⟨⟨w, v⟩, ⟨⟨hwHalf, hwRet⟩, hv⟩, rfl⟩, rfl⟩
    let p : StandardHandle := (⟨w, mem_closedBall_zero_iff.mpr (hwHalf.le.trans (by norm_num))⟩, ⟨v, hv⟩)
    exact ⟨handleToEuc4 p, ⟨p, hwRet, rfl⟩, rfl⟩
  have hRet_sub_S1 (k : Qv.Q.S.κ) : swP1Wire03BRetHalf S1 k ⊆ (S1.T k).stage.toThickened.thickening :=
    (hRet_sub_base k).trans (by rw [S1.stage1_thickening_eq]; exact Set.subset_union_left)
  have hOpenTor_sub_S1 (t : SwarmV5.SwarmStage1ParPunctureIdx S1) :
      swP1Wire03BOpenTor S1 t ⊆ (S1.T t.1).stage.toThickened.thickening :=
    fun _ hy => S1.stage1_thickening_eq t.1 ▸ Or.inr (Set.mem_iUnion.mpr ⟨t.2.1, Set.image_mono Set.sdiff_subset hy⟩)
  have hBasis_not_ret (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hpar : S1.isParTorus k j)
      (z_ab : Euc4) (hz_ab : z_ab ∈ Set.range torusBasisAMap ∪ Set.range torusBasisBMap) :
      (S1.t k).torusMap j z_ab ∉ S1.B.swarmRetainedBase S1.ρ k := by
    intro hRet
    have hz_mod : z_ab ∈ modelPuncturedTorus4D := by
      rcases hz_ab with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact (torusBasis_mem_and_not_bdry.1 q).1
      · exact (torusBasis_mem_and_not_bdry.2 q).1
    have hInter : (S1.t k).torusMap j z_ab ∈
        (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 ''
          {p : StandardHandle | ‖(p.1 : Euc 2) - (S1.C k).u j‖ = (S1.δ k).1 j}) := by
      rw [← (S1.t k).hbase_inter_torus j]
      exact ⟨hRet, ⟨z_ab, hz_mod, rfl⟩⟩
    rcases hInter with ⟨_, ⟨p, hp, rfl⟩, hEqp⟩
    obtain ⟨b_q0, hCol0⟩ := sub24Prot_04A_outer_collar_inv_eq H k j hpar
    have hδj0 : 0 < (S1.δ k).1 j := (S1.C k).size_pos (S1.δ k) j
    obtain ⟨_, _, _, hcol_eq⟩ := hCol0 p.1.1 p.2.1 (by rw [hp]; linarith) (by rw [hp]; linarith)
      ((mem_closedBall_zero_iff.mp p.2.2).trans_lt (by norm_num))
    set q := sub24Prot_collarQInv b_q0 ((S1.C k).u j) ((S1.δ k).1 j) p.1.1
    have hq_norm : ‖q‖ = 1 / 4 := by
      have hnq := sub24Prot_collarQInv_norm b_q0 hδj0 (by rw [hp]; linarith) (by rw [hp]; linarith)
      change ‖q‖ = _ at hnq
      rw [hnq, hp, div_self hδj0.ne']; norm_num
    have hq_mod : torusChordMap (euc2ProdToEuc4 (q, p.2.1)) ∈ modelPuncturedTorus4D :=
      torusChordMap_mem_modelPuncturedTorus4D
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq_norm])
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq_norm]; norm_num)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2)
    have hzEq : z_ab = torusChordMap (euc2ProdToEuc4 (q, p.2.1)) :=
      (S1.t k).htor_inj j hz_mod hq_mod (hEqp.symm.trans hcol_eq)
    rw [hzEq] at hz_ab
    exact swP1Wire03B_torusChordMap_not_mem_basisAB (by linarith) (mem_closedBall_zero_iff.mp p.2.2) hz_ab
  refine ⟨hZ_cl, fun k => Set.disjoint_iUnion_right.mpr fun y => ?_,
    fun t => Set.disjoint_iUnion_right.mpr fun y => ?_⟩
  · rw [Set.disjoint_left]
    rintro m hmRet ⟨p, hpD, rfl⟩
    by_cases hky : k = y.1.1
    · subst hky
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp p.1.2) with hlt | h1
      · exact Set.disjoint_left.mp (hC_punc_lower y) ⟨p, ⟨mem_ball_zero_iff.mpr hlt, hpD⟩, rfl⟩
          (hRet_sub_S1 _ hmRet)
      · let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
        have hEq : (C y).disc.framing p = (extra05E_sub25_parBdry y.1).map q :=
          (C y).disc.agrees_boundary q
        rw [hEq, swFinalCrossAB_parBdry_eq (sep := sep) y.1 q] at hmRet
        have hz_ab : (if y.1.2.1.isLeft then torusBasisAMap q else torusBasisBMap q) ∈
            Set.range torusBasisAMap ∪ Set.range torusBasisBMap := by
          cases y.1.2.1.isLeft
          · exact Or.inr ⟨q, rfl⟩
          · exact Or.inl ⟨q, rfl⟩
        exact hBasis_not_ret y.1.1 (s2bParBranchTorusIdx y.1).2.1 (s2bParBranchTorusIdx y.1).2.2 _ hz_ab
          (hRet_sub_base _ hmRet)
    · exact Set.disjoint_left.mp (hBase_P1 y) ⟨p, hpD, rfl⟩
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨⟨k, hky⟩, hRet_sub_S1 k hmRet⟩))))))
  · rw [Set.disjoint_left]
    rintro m hmTor ⟨p, hpD, rfl⟩
    by_cases hty : t.1 = y.1.1
    · rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp p.1.2) with hlt | h1
      · exact Set.disjoint_left.mp (hC_punc_lower y) ⟨p, ⟨mem_ball_zero_iff.mpr hlt, hpD⟩, rfl⟩
          (hty ▸ hOpenTor_sub_S1 t hmTor)
      · let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
        have hEq : (C y).disc.framing p = (extra05E_sub25_parBdry y.1).map q :=
          (C y).disc.agrees_boundary q
        rw [hEq, swFinalCrossAB_parBdry_eq (sep := sep) y.1 q] at hmTor
        rcases hmTor with ⟨z, ⟨hzMod, hzNotAB⟩, hEqTor⟩
        have hEqTor' : (S1.t y.1.1).torusMap (t.2.1.cast (by rw [hty])) z =
            (S1.t y.1.1).torusMap (s2bParBranchTorusIdx y.1).2.1
              (if y.1.2.1.isLeft then torusBasisAMap q else torusBasisBMap q) := by
          rcases t with ⟨tk, tj, tpar⟩
          dsimp only at hty hEqTor ⊢
          subst hty; exact hEqTor
        set j_t : Fin (S1.C y.1.1).g := t.2.1.cast (by rw [hty])
        set j_y : Fin (S1.C y.1.1).g := (s2bParBranchTorusIdx y.1).2.1
        have hz_ab_mem : (if y.1.2.1.isLeft then torusBasisAMap q else torusBasisBMap q) ∈
            modelPuncturedTorus4D := by
          cases y.1.2.1.isLeft
          · exact (torusBasis_mem_and_not_bdry.2 q).1
          · exact (torusBasis_mem_and_not_bdry.1 q).1
        by_cases hj : j_t = j_y
        · rw [hj] at hEqTor'
          have hz_eq := (S1.t y.1.1).htor_inj j_y hzMod hz_ab_mem hEqTor'
          apply hzNotAB
          rw [hz_eq]
          cases y.1.2.1.isLeft
          · exact Or.inr ⟨q, rfl⟩
          · exact Or.inl ⟨q, rfl⟩
        · exact Set.disjoint_left.mp ((S1.t y.1.1).htor_pw hj)
            ⟨z, hzMod, rfl⟩ ⟨_, hz_ab_mem, hEqTor'.symm⟩
    · exact Set.disjoint_left.mp (hBase_P1 y) ⟨p, hpD, rfl⟩
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨⟨t.1, hty⟩, hOpenTor_sub_S1 t hmTor⟩))))))

/-- **Automatic `Z_bases`-Clear Pole Cylinder (`swFinalCrossAB_poleCyl_clear_allBasePunc`)**:
For ANY closed `Z_bases` clearing `swP1Wire03BRetHalf S1 l` (e.g. from Theorem 4 above) and any
donor pole `z_p` with `‖z_p.1‖ < 1/2` and `∀ m, (S1.δ l).1 m < ‖z_p.1 - (S1.C l).u m‖`,
automatically extracts `r_u > 0` and `R_cap > 1` so that the ENTIRE product cylinder
`{(u, v) | ‖u - z_p.1‖ ≤ r_u ∧ ‖v‖ ≤ R_cap}` maps via `(S1.B.base l).F (S1.ρ l)` outside `Z_bases`
— discharging `Z_bases`-avoidance for `SwFinal_SeamBC`'s pole-collar taper+lift! -/
theorem swFinalCrossAB_poleCyl_clear_allBasePunc
    {l : Qv.Q.S.κ} {Z_bases : Set M}
    (hZ_cl : IsClosed Z_bases) (hZ_retHalf : Disjoint (swP1Wire03BRetHalf S1 l) Z_bases)
    (z_p : ClosedD2) (hz_half : ‖z_p.1‖ < 1 / 2)
    (hz_ret : ∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖z_p.1 - (S1.C l).u m‖) :
    ∃ (r_u R_cap : ℝ), 0 < r_u ∧ 1 < R_cap ∧
      ∀ (u v : Euc 2), ‖u - z_p.1‖ ≤ r_u → ‖v‖ ≤ R_cap →
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v)) ∉ Z_bases := by
  let Φ_B : Euc4 → M := (S1.B.base l).F (S1.ρ l)
  have hΦ_cont : Continuous Φ_B := by
    change Continuous ((Qv.Q.S.whitney l).extMap ∘ preparedThinMap (S1.ρ l).1 (S1.B.a l))
    have ha0 : 0 < 2 * S1.B.a l := by linarith [(S1.B.a_room l).1, Qv.Q.bandStart_pos l]
    have ha1 : 2 * S1.B.a l < 1 := by linarith [(S1.B.a_room l).2]
    exact (Qv.Q.S.whitney l).contMDiff_extMap.continuous.comp
      (((contDiff_affDisc4DInv 0 2).comp
        ((contDiff_thinNormalMap4D ha0 ha1).comp (contDiff_affDisc4D 0 2))).continuous)
  let K_p : Set Euc4 := euc2ProdToEuc4 '' ({z_p.1} ×ˢ ClosedD2)
  have hKp_cpt : IsCompact K_p :=
    (isCompact_singleton.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hU_open : IsOpen (Φ_B ⁻¹' Z_basesᶜ) := hZ_cl.isOpen_compl.preimage hΦ_cont
  have hKp_sub : K_p ⊆ Φ_B ⁻¹' Z_basesᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨rfl, hv⟩, rfl⟩
    exact Set.disjoint_left.mp hZ_retHalf ⟨euc2ProdToEuc4 (z_p.1, v),
      ⟨(z_p.1, v), ⟨⟨hz_half, fun m => (hz_ret m).le⟩, hv⟩, rfl⟩, rfl⟩
  obtain ⟨r_t, hrt0, hrt_sub⟩ := hKp_cpt.exists_thickening_subset_open hU_open hKp_sub
  refine ⟨r_t / 4, 1 + r_t / 4, by linarith, by linarith, fun u v hu hv => ?_⟩
  apply hrt_sub
  have hv_le : ∃ v₀ : Euc 2, ‖v₀‖ ≤ 1 ∧ ‖v - v₀‖ ≤ r_t / 4 := by
    by_cases hv1 : ‖v‖ ≤ 1
    · exact ⟨v, hv1, by rw [sub_self, norm_zero]; linarith⟩
    · push Not at hv1
      have hvn0 : 0 < ‖v‖ := by linarith
      refine ⟨(1 / ‖v‖) • v, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_cancel₀ hvn0.ne']
      · have hEq : v - (1 / ‖v‖) • v = ((‖v‖ - 1) / ‖v‖) • v := by
          calc v - (1 / ‖v‖) • v = (1 : ℝ) • v - (1 / ‖v‖) • v := by rw [one_smul]
            _ = (1 - 1 / ‖v‖) • v := (sub_smul (1 : ℝ) (1 / ‖v‖) v).symm
            _ = ((‖v‖ - 1) / ‖v‖) • v := by congr 1; field_simp
        rw [hEq, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hvn0.le),
          div_mul_cancel₀ _ hvn0.ne']
        linarith
  obtain ⟨v₀, hv₀1, hdv⟩ := hv_le
  rw [Metric.mem_thickening_iff]
  refine ⟨euc2ProdToEuc4 (z_p.1, v₀), ⟨(z_p.1, v₀), ⟨rfl, mem_closedBall_zero_iff.mpr hv₀1⟩, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have hsub : euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (z_p.1, v₀) = euc2ProdToEuc4 (u - z_p.1, v - v₀) := by
    ext k; fin_cases k <;> simp [euc2ProdToEuc4]
  rw [hsub]
  have hsq : ‖euc2ProdToEuc4 (u - z_p.1, v - v₀)‖ ^ 2 = ‖u - z_p.1‖ ^ 2 + ‖v - v₀‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
  have hle : ‖euc2ProdToEuc4 (u - z_p.1, v - v₀)‖ ≤ ‖u - z_p.1‖ + ‖v - v₀‖ := by
    nlinarith [hsq, norm_nonneg (u - z_p.1), norm_nonneg (v - v₀),
      norm_nonneg (euc2ProdToEuc4 (u - z_p.1, v - v₀))]
  linarith

/-- **Direct Closer of Ledger Fields `#22` (`hIn_disj_otherBase`) & `#21` (`hIn_disj_ownBase`) from Split Incoming Tubes**:
Combines foreign/own `A_bend` separation (`SwFinal_GroupA4` + Theorem 3) with `Z_bases`-avoidance of
`A_ext` (`SwP1Wire_03B` + Theorem 4) and `S_collar` (`SwFinal_SeamBC` + Corollary 4b / `#32`) to
discharge verbatim **`#22`** and **`#21`** simultaneously! -/
theorem swFinalCrossAB_fields_21_22_of_split
    (C : ∀ x : I_pos, SmoothCap4D (extra05E_sub25_parBdry x.1))
    {g : I_pos → ℕ} (u : ∀ x, Fin (g x) → Euc 2) (δ : ∀ x, Fin (g x) → ℝ)
    (slot : ∀ x : I_pos, Fin (g x) → J_don)
    (A_in : J_don → Cdx25B2RegularAnnulus M)
    (S_bend S_bend_strict S_ext S_collar : J_don → Set M)
    (hIn_sub : ∀ i : J_don, (A_in i).F '' cdx25B_annulus ⊆ S_bend i ∪ S_ext i ∪ S_collar i)
    (hIn_strict_sub : ∀ i : J_don,
      (A_in i).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ⊆
        S_bend_strict i ∪ S_ext i ∪ S_collar i)
    (hBend_other : ∀ x y (j : Fin (g x)), x ≠ y → Disjoint (S_bend (slot x j)) (swFinalBasePunc C u δ y))
    (hBend_own : ∀ x (j : Fin (g x)), Disjoint (S_bend_strict (slot x j)) (swFinalBasePunc C u δ x))
    (hExt_bases : ∀ i : J_don, Disjoint (S_ext i) (swFinalCrossABAllBasePunc C u δ))
    (hCol_bases : ∀ i : J_don, Disjoint (S_collar i) (swFinalCrossABAllBasePunc C u δ)) :
    -- `#21 hIn_disj_ownBase`
    (∀ x (j : Fin (g x)),
      Disjoint ((A_in (slot x j)).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖})
        (swFinalBasePunc C u δ x)) ∧
    -- `#22 hIn_disj_otherBase`
    (∀ x y (j : Fin (g x)), x ≠ y →
      Disjoint ((A_in (slot x j)).F '' cdx25B_annulus) (swFinalBasePunc C u δ y)) := by
  refine ⟨fun x j => ?_, fun x y j hxy => ?_⟩
  · exact (((hBend_own x j).union_left
      ((hExt_bases (slot x j)).mono_right (Set.subset_iUnion (swFinalBasePunc C u δ) x))).union_left
      ((hCol_bases (slot x j)).mono_right (Set.subset_iUnion (swFinalBasePunc C u δ) x))).mono_left
      (hIn_strict_sub (slot x j))
  · exact (((hBend_other x y j hxy).union_left
      ((hExt_bases (slot x j)).mono_right (Set.subset_iUnion (swFinalBasePunc C u δ) y))).union_left
      ((hCol_bases (slot x j)).mono_right (Set.subset_iUnion (swFinalBasePunc C u δ) y))).mono_left
      (hIn_sub (slot x j))

/-- **1-Line `SwFinal_98.SwFinalInstCrossPack` Assembler (`swFinalCrossAB_instCrossPack_of_seam_and_outClear`)**:
Directly builds `SwFinal_98.SwFinalInstCrossPack` (`#26, #32, #36, #37`) from `#26 hSeam`,
`#36 hIn_open_ownOut`, `#37 hIn_otherOut`, and `Z_outD`-avoidance of `swFinalBasePunc C u δ x`! -/
theorem swFinalCrossAB_instCrossPack_of_seam_and_outClear
    (C : ∀ x : I_pos, SmoothCap4D (extra05E_sub25_parBdry x.1))
    (u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2)
    (δ : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ)
    (A_in A_out : J_don → Cdx25B2RegularAnnulus M)
    (hSeam : ∀ (i : J_don) (q : attachingRegion),
      (A_in i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = (A_out i).F (handleToEuc4 q.1))
    (hBase_clear_out : ∀ x : I_pos,
      Disjoint (swFinalBasePunc C u δ x) (swFinalCrossABOutUnion A_out))
    (hIn_open_ownOut : ∀ i : J_don,
      Disjoint ((A_in i).F '' cdx25B_openAnnulus) ((A_out i).F '' cdx25B_annulus))
    (hIn_otherOut : ∀ i j : J_don, j ≠ i →
      Disjoint ((A_in i).F '' cdx25B_annulus) ((A_out j).F '' cdx25B_annulus)) :
    SwFinalInstCrossPack sep Sel C u δ A_in A_out :=
  { hSeam := hSeam
    hOut_disj_allBase := fun i x =>
      ((hBase_clear_out x).mono_right (Set.subset_iUnion (fun j => (A_out j).F '' cdx25B_annulus) i)).symm
    hIn_open_ownOut := hIn_open_ownOut
    hIn_otherOut := hIn_otherOut }

end CrossABBaseDisjInOut

#print axioms Poincare4DModern.Core.swFinalCrossAB_outAndThinDonorUnion_closed_and_clear
#print axioms Poincare4DModern.Core.swFinalCrossAB_fields_32_38_of_unionClear
#print axioms Poincare4DModern.Core.swFinalCrossAB_fields_32_38_of_Ubox_clear
#print axioms Poincare4DModern.Core.swFinalCrossAB_upgrade_base_for_32_38_and_otherBends
#print axioms Poincare4DModern.Core.swFinalCrossAB_allBasePunc_closed_and_clear_wire03B
#print axioms Poincare4DModern.Core.swFinalCrossAB_poleCyl_clear_allBasePunc
#print axioms Poincare4DModern.Core.swFinalCrossAB_fields_21_22_of_split
#print axioms Poincare4DModern.Core.swFinalCrossAB_instCrossPack_of_seam_and_outClear

end Poincare4DModern.Core
