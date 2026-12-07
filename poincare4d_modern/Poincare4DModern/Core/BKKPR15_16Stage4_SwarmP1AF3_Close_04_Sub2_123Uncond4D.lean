import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05C_Sub3Reduction4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2_05B_SlabClearFillAndStage14D

/-!
# Frontier #3 (`3 → 2`) Direct Closer — Module 04: Unconditional Discharge of `Sub2.1`, `Sub2.2`, `Sub2.3`
(`BKKPR15_16Stage4_SwarmP1AF3_Close_04_Sub2_123Uncond4D`)

Unconditionally discharges the first 3 of 5 named 2nd-level sublemmas of
`SwarmP1AExtra_05B_Sub2Reduction4D` against the SOLE authoritative `SwarmP1AExtraCanonicalInv2`
(`SwarmP1AExtra_05A_CanonicalInv24D`):

1. **`swarmP1AF3Close_sub2_1_outwardCaps_extraFull_uncond : P1AExtraSub2_1_OutwardCaps SwarmP1AStage3ExtraFullPred`**
   (clean outward-repaired A/B caps at `extra05_r1CapRadius η_fill` via `f3s2_extraFull_outwardCaps_uncond`).
2. **`swarmP1AF3Close_sub2_2_nativeScaleFill_uncond : P1AExtraSub2_2_NativeScaleFill`**
   (`Extra`-independent native-scale simultaneous `SwarmFilledPairing` + closed `Z_fill` at
   `extra05_r1PreSlabRadius η_fill`, valid for BOTH `ExtraCorePred` and `ExtraFullPred`).
3. **`swarmP1AF3Close_sub2_3_slabCupRetraction_extraFull_uncond : P1AExtraSub2_3_SlabCupRetraction SwarmP1AStage3ExtraFullPred`**
   (simultaneous continuous 5-face cup retraction clearing all filling discs off
   `⋃ m, swarmRound2ModelExactNeckAndSlab Qv m` into closed `Z_fill_slab` at
   `extra05_r1SlabClearRadius η_fill`, zero smooth/Lipschitz regularity assumed).
4. **`swarmP1AF3Close_sub2_extraFull_of_sub2_4_sub2_5`**: reduces ALL of
   `P1AStage4Sub2_Round1BranchHandoff SwarmP1AStage3ExtraFullPred SwarmP1AExtraCanonicalInv2`
   strictly to `Sub2.4` + `Sub2.5`.
5. **`swarmP1AF3Close_hP1A_v3_of_sub2_45_and_sub3_123_extraFull`**: wires directly to untouched
   frozen `Poincare4DModern.Core.hP1A_v3` with Frontier #2 `ExtraFull`, Stage-4 `Sub1`/`Sub4`/
   `Sub5`/`Sub6`, `Sub2.1`/`Sub2.2`/`Sub2.3`, and `Sub3.4` ALL unconditionally closed!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Sub2_1_2_3_Uncond

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **UNCONDITIONAL DISCHARGE OF `Sub2.1` (`P1AExtraSub2_1_OutwardCaps SwarmP1AStage3ExtraFullPred`)**:
Packages `f3s2_extraFull_outwardCaps_uncond` directly into `Extra05OutwardCaps`. -/
theorem swarmP1AF3Close_sub2_1_outwardCaps_extraFull_uncond :
    P1AExtraSub2_1_OutwardCaps SwarmP1AStage3ExtraFullPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull
  obtain ⟨oc⟩ := f3s2_extraFull_outwardCaps_uncond Qv hLift hFull
  exact ⟨{
    capA := oc.clean.capA
    capB := oc.clean.capB
    validB := oc.validB
    capA_small := oc.capA_small
    capA_disj_whitney := oc.clean.capA_disj_whitney
    capB_disj_whitney := oc.clean.capB_disj_whitney
    capA_disj_collar := oc.clean.capA_disj_collar
    capB_disj_collar := oc.clean.capB_disj_collar
    capA_open_disj_ownBody := oc.clean.capA_open_disj_own_body
    capA_open_disj_ownPar := fun k sgn α ρ hα0 hα hρ0 hρ =>
      oc.clean.capA_open_disj_own_par k sgn (extra05_abs_le_16_of_le hα0 hα) hρ0
        (extra05_rho_le_32_of_le hα hρ)
    capA_disj_foreignBody := oc.clean.capA_disj_foreign_body
    capB_disj_foreignBody := oc.clean.capB_disj_foreign_body
    capA_disj_punc := oc.clean.capA_disj_punc
    capB_disj_punc := oc.clean.capB_disj_punc
    carrierUnion_closed := oc.carrierUnion_closed
  }⟩

/-- Locally-finite closed union of native-scale filling discs strictly at `extra05_r1PreSlabRadius η_fill`. -/
theorem swarmP1AF3Close_extra05_preSlab_filled_union_closed
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P) :
    ∃ ε : SwarmV5.SwarmV4CapLabel Qv → ℝ,
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) ∧
      ∀ (F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε),
        ∃ (pair : ∀ a b : F.Idx,
            SwarmV5.SwarmFilledPairing r (extra05_r1PreSlabRadius η_fill) Qv.Q.bodyObstacle_v4
              (F.cap a).disc.core (F.cap b).disc.core
              {p : ClosedD2 × ClosedD2 |
                (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
              (fun p => manifoldTransverseSign4D P.orient
                (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc) p.1.1 p.2.1))
          (Z_fill : Set M),
          IsClosed Z_fill ∧
          Disjoint Z_fill Qv.Q.bodyObstacle_v4 ∧
          (∀ (a b : F.Idx) (p : {p : ClosedD2 × ClosedD2 |
              (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
              (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
            ∃ D : C(ClosedD2, M),
              (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
                whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
                  p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
                  ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
              Set.range D ⊆ Z_fill ∧
              HasControlDiameter r (extra05_r1PreSlabRadius η_fill) (Set.range D)) := by
  classical
  obtain ⟨ε, hε, hThresh⟩ :=
    SwarmV5.swarm_v4_simultaneous_parallel_subcap_filled Qv (extra05_r1PreSlabRadius η_fill)
      (extra05_twoRoundEta_le_chain3_r1PreSlab η_fill)
  refine ⟨ε, hε, fun F => ?_⟩
  let S_ab (a b : F.Idx) :=
    {p : ClosedD2 × ClosedD2 |
      (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
      (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
  let pair (a b : F.Idx) := Classical.choice
    (hThresh (F.label a) (F.label b) (F.sgn a) (F.sgn b)
      (F.offset_le a) (F.offset_le b) (F.width_pos a) (F.width_pos b)
      (F.width_le a) (F.width_le b) (F.offset_lt a) (F.offset_lt b))
  choose D_ab hD_bdry hD_disj hD_small using fun a b (p : S_ab a b) => (pair a b).fill p
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  let U_pair (ab : F.Idx × F.Idx) : Set M := ⋃ p : S_ab ab.1 ab.2, Set.range (D_ab ab.1 ab.2 p)
  have hCap_sub_car (a : F.Idx) :
      Set.range (F.cap a).disc.core ⊆ (Qv.Q.transverseSurface (F.label a).1).carrier :=
    ((F.cap a).disc.range_core_subset.trans
      ((Qv.capSmooth (F.label a).1 (F.label a).2).swarmParSubCap_range_subset
        (F.sgn a) (F.offset_le a) (F.width_pos a) (F.width_le a))).trans
      (Qv.swarm_cap_range_sub_carrier (F.label a).1 (F.label a).2)
  have hD_meets_car (a b : F.Idx) (p : S_ab a b) :
      (Set.range (D_ab a b p) ∩ (Qv.Q.transverseSurface (F.label a).1).carrier).Nonempty := by
    refine ⟨D_ab a b p (boundaryS1ToD2 basePointS1), ⟨boundaryS1ToD2 basePointS1, rfl⟩, ?_⟩
    rw [hD_bdry a b p basePointS1]
    have h0 : (basePointS1 : Euc 2) 1 = 0 := rfl
    have h1 : (basePointS1 : Euc 2) 0 = 1 := rfl
    have heq : whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
        p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
        ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) basePointS1 =
        (F.cap a).disc.core p.1.1 := by
      simp only [whitneySegLoop, ContinuousMap.coe_mk, h0, le_refl, ↓reduceIte]
      congr 1; apply Subtype.ext; simp [closedD2Seg, h1]
    rw [heq]; exact hCap_sub_car a ⟨p.1.1, rfl⟩
  have hFin_b (a : F.Idx) : {b : F.Idx | (S_ab a b).Nonempty}.Finite := by
    have hFin_k : {k : Qv.Q.S.κ |
        ((Qv.Q.transverseSurface (F.label a).1).carrier ∩
          (Qv.Q.transverseSurface k).carrier).Nonempty}.Finite := by
      choose U hU_nhds hU_fin using fun x => Qv.Q.transverse_lf x
      obtain ⟨s, hs⟩ := (Qv.Q.transverseSurface (F.label a).1).isCompact_carrier.elim_nhds_subcover U
        (fun x _ => hU_nhds x)
      refine (s.finite_toSet.biUnion fun x _ => hU_fin x).subset ?_
      rintro k ⟨y, hy1, hy2⟩
      obtain ⟨x, hx, hyU⟩ := mem_iUnion₂.mp (hs.2 hy1)
      exact mem_biUnion hx ⟨y, hy2, hyU⟩
    refine (hFin_k.biUnion fun k _ => F.finite_fiber k).subset ?_
    rintro b ⟨p, hp⟩
    exact mem_biUnion ⟨(F.cap a).disc.core p.1, hCap_sub_car a ⟨p.1, rfl⟩,
      hp.2 ▸ hCap_sub_car b ⟨p.2, rfl⟩⟩ rfl
  let U_k (k : Qv.Q.S.κ) : Set M :=
    ⋃ (a : {a : F.Idx // (F.label a).1 = k}),
      ⋃ (b : {b : F.Idx // (S_ab a.1 b).Nonempty}), U_pair (a.1, b.1)
  have hUk_cpt (k : Qv.Q.S.κ) : IsCompact (U_k k) := by
    have : Finite {a : F.Idx // (F.label a).1 = k} := (F.finite_fiber k).to_subtype
    refine isCompact_iUnion fun a => ?_
    have : Finite {b : F.Idx // (S_ab a.1 b).Nonempty} := (hFin_b a.1).to_subtype
    refine isCompact_iUnion fun b => ?_
    have : Finite (S_ab a.1 b.1) := (pair a.1 b.1).finite.to_subtype
    exact isCompact_iUnion fun p => isCompact_range (D_ab a.1 b.1 p).continuous
  have hUk_lf : LocallyFinite U_k := by
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r Qv.Q.transverse_lf ?_
    intro R
    obtain ⟨C, _, hC⟩ := exists_bound_controlRadius_on_Iic (extra05_r1PreSlabRadius η_fill) R
    refine ⟨R + C, fun k x hx hxr => ?_⟩
    rcases mem_iUnion.mp hx with ⟨a, ha⟩
    rcases mem_iUnion.mp ha with ⟨b, hb⟩
    rcases mem_iUnion.mp hb with ⟨p, hp⟩
    obtain ⟨y, hyD, hyCar⟩ := hD_meets_car a.1 b.1 p
    have hd := (hD_small a.1 b.1 p x hp y hyD).le.trans (hC _ hxr)
    have hd' : |(r x).1 - (r y).1| ≤ C := by simpa [Subtype.dist_eq, Real.dist_eq] using hd
    exact ⟨y, a.2 ▸ hyCar, by linarith [(abs_le.mp hd').1]⟩
  refine ⟨pair, ⋃ k : Qv.Q.S.κ, U_k k, hUk_lf.isClosed_iUnion fun k => (hUk_cpt k).isClosed,
    disjoint_iUnion_left.mpr fun k => disjoint_iUnion_left.mpr fun a =>
      disjoint_iUnion_left.mpr fun b => disjoint_iUnion_left.mpr fun p => hD_disj a.1 b.1 p,
    fun a b p => ⟨D_ab a b p, hD_bdry a b p, ?_, hD_small a b p⟩⟩
  have hne : (S_ab a b).Nonempty := ⟨p.1, p.2⟩
  exact (subset_iUnion (fun p' : S_ab a b => Set.range (D_ab a b p')) p).trans
    ((subset_iUnion (fun b' : {b' : F.Idx // (S_ab a b').Nonempty} => U_pair (a, b'.1)) ⟨b, hne⟩).trans
      ((subset_iUnion (fun a' : {a' : F.Idx // (F.label a').1 = (F.label a).1} =>
          ⋃ (b' : {b' : F.Idx // (S_ab a'.1 b').Nonempty}), U_pair (a'.1, b'.1)) ⟨a, rfl⟩).trans
        (subset_iUnion U_k (F.label a).1)))

/-- **UNCONDITIONAL DISCHARGE OF `Sub2.2` (`P1AExtraSub2_2_NativeScaleFill`)**:
`Extra`-independent native-scale simultaneous `SwarmFilledPairing` on `SwarmCombinedCapIdx S1`
at `extra05_r1PreSlabRadius η_fill` (valid for BOTH `ExtraCorePred` and `ExtraFullPred`)! -/
theorem swarmP1AF3Close_sub2_2_nativeScaleFill_uncond : P1AExtraSub2_2_NativeScaleFill := by
  classical
  intro η_fill M _ _ _ _ r K ι P Qv
  obtain ⟨ε, hε, hClosed⟩ := swarmP1AF3Close_extra05_preSlab_filled_union_closed Qv
  refine ⟨ε, hε, fun {hLift} S1 hOff => ?_⟩
  let capIdx (l : Qv.Q.S.κ) (isB : Bool) : PreparedCapIndex (Qv.Q.transverseSurface l) :=
    if isB then extra05_capBIdx Qv l else extra05_capAIdx Qv l
  let F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε := {
    Idx := SwarmV5.SwarmCombinedCapIdx S1
    label := Sum.elim
      (fun p => ⟨S1.parTorusLabel p.1.1 p.1.2.1 p.1.2.2, capIdx (S1.parTorusLabel p.1.1 p.1.2.1 p.1.2.2) p.2⟩)
      (fun p => ⟨p.1, capIdx p.1 p.2⟩)
    finite_fiber := fun l => by
      have hL : (Sum.inl '' ({x : SwarmV5.SwarmStage1ParPunctureIdx S1 |
          S1.parTorusLabel x.1 x.2.1 x.2.2 = l} ×ˢ (Set.univ : Set Bool)) :
          Set (SwarmV5.SwarmCombinedCapIdx S1)).Finite :=
        ((S1.parTorus_finite_fiber l).prod (Set.toFinite _)).image Sum.inl
      have hR : (Sum.inr '' (({l} : Set Qv.Q.S.κ) ×ˢ (Set.univ : Set Bool)) :
          Set (SwarmV5.SwarmCombinedCapIdx S1)).Finite :=
        ((Set.finite_singleton l).prod (Set.toFinite _)).image Sum.inr
      refine (hL.union hR).subset ?_
      rintro (⟨x, b⟩ | ⟨m, b⟩) hmem
      · exact Or.inl ⟨(x, b), ⟨hmem, Set.mem_univ b⟩, rfl⟩
      · exact Or.inr ⟨(m, b), ⟨hmem, Set.mem_univ b⟩, rfl⟩
    sgn := Sum.elim (fun p => S1.parTorusSgn p.1.1 p.1.2.1 p.1.2.2) (fun _ => false)
    offset := Sum.elim
      (fun p => if p.2 then -(8 * S1.parTorusAlpha p.1.1 p.1.2.1 p.1.2.2)
                else 8 * S1.parTorusAlpha p.1.1 p.1.2.1 p.1.2.2)
      (fun _ => 0)
    width := Sum.elim (fun p => S1.parTorusRho p.1.1 p.1.2.1 p.1.2.2) (fun _ => 1 / 32)
    offset_le := by
      rintro (⟨x, b⟩ | ⟨m, b⟩)
      · have hα := (S1.parTorus_bounds x.1 x.2.1 x.2.2).1
        cases b
        · simp only [Sum.elim_inl, Bool.false_eq_true, ↓reduceIte]
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        · simp only [Sum.elim_inl, ↓reduceIte]
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
      · simp
    offset_lt := by
      rintro (⟨x, b⟩ | ⟨m, b⟩)
      · cases b <;> dsimp only [capIdx]
        · exact (hOff x).1
        · exact (hOff x).2
      · simp only [Sum.elim_inr, abs_zero]; exact (hε _).1
    width_pos := by
      rintro (⟨x, b⟩ | ⟨m, b⟩)
      · exact (S1.parTorus_bounds x.1 x.2.1 x.2.2).2.1
      · norm_num
    width_le := by
      rintro (⟨x, b⟩ | ⟨m, b⟩)
      · exact (S1.parTorus_bounds x.1 x.2.1 x.2.2).2.2
      · norm_num }
  obtain ⟨pair, Z_fill, hZ_cl, hZ_disj, hFill⟩ := hClosed F
  exact ⟨F, rfl, pair, Z_fill, hZ_cl, hZ_disj, hFill⟩

private def f3close04_puncDiskMap (u : ClosedD2) : ClosedD2 :=
  ⟨swarmPuncDiskDiffeo2D.toEquiv u.1, mem_closedBall_zero_iff.mpr
    (by rw [norm_swarmPuncDiskDiffeo2D]; exact mem_closedBall_zero_iff.mp u.2)⟩

private lemma f3close04_capIndex_eq_bool
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ)
    (j : PreparedCapIndex (Qv.Q.transverseSurface k)) :
    j = if j.isRight then extra05_capBIdx Qv k else extra05_capAIdx Qv k := by
  rcases j with i | i <;> simp only [Sum.isRight_inl, Sum.isRight_inr, Bool.false_eq_true, ↓reduceIte]
  · congr 1; apply Fin.ext; have hi : i.val < 1 := Qv.Q.genus_one k ▸ i.2; simp only [Fin.val_cast, Fin.val_zero]; omega
  · congr 1; apply Fin.ext; have hi : i.val < 1 := Qv.Q.genus_one k ▸ i.2; simp only [Fin.val_cast, Fin.val_zero]; omega

private lemma f3close04_parSubCap_inner_disj_slab
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} (hEx : V6AttackFrontier2Extra Qv)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} (F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε)
    (a : F.Idx) (k : Qv.Q.S.κ) :
    Disjoint ((F.cap a).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
      (v6attack_capBOuterSlab Qv k) := by
  rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨_, ⟨q, hq, rfl⟩, hEq⟩
  let off_a : ClosedD2 := ⟨swarmCapOffset (F.offset a),
    mem_closedBall_zero_iff.mpr (by rw [swarmCapOffset_norm]; linarith [F.offset_le a])⟩
  let p_a : StandardHandle := (f3close04_puncDiskMap u, off_a)
  have hpa_lt : ‖(p_a.1 : Euc 2)‖ < 1 / 2 := by
    change ‖swarmPuncDiskDiffeo2D.toEquiv u.1‖ < 1 / 2
    rw [norm_swarmPuncDiskDiffeo2D]; exact hu
  have hcore_eq : (F.cap a).disc.core u =
      (Qv.capSmooth (F.label a).1 (F.label a).2).disc.framing p_a := by
    change (F.cap a).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [← (F.cap a).disc.extMap_eq, ← (Qv.capSmooth (F.label a).1 (F.label a).2).disc.extMap_eq]
    exact (Qv.capSmooth (F.label a).1 (F.label a).2).swarm_parallel_coreMap_eq_v5
      (F.sgn a) (F.offset_le a) (F.width_pos a) (F.width_le a) u.1
  rw [hcore_eq] at hEq
  have hja := f3close04_capIndex_eq_bool Qv (F.label a).1 (F.label a).2
  refine hEx.cap_outer_meridian_disj (F.label a).1 k (F.label a).2.isRight true p_a (Or.inr hpa_lt) ?_
  exact ⟨swarmModelMeridianB.framing q, ⟨q, hq.1, rfl⟩,
    hEq.trans (congrArg (fun j => (Qv.capSmooth (F.label a).1 j).disc.framing p_a) hja)⟩

/-- **UNCONDITIONAL DISCHARGE OF `Sub2.3` for ANY `Extra` supplying `V6AttackFrontier2Extra`**:
Simultaneous continuous 5-face cup retraction clearing every filling disc off
`⋃ m, swarmRound2ModelExactNeckAndSlab Qv m` into closed `Z_fill_slab` at `extra05_r1SlabClearRadius η_fill`! -/
theorem swarmP1AF3Close_sub2_3_slabCupRetraction_of_v6Extra
    {Extra : P1AStage3ExtraPred}
    (hToV6 : ∀ (η : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
      {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv},
      Extra η P Qv hLift → V6AttackFrontier2Extra Qv) :
    P1AExtraSub2_3_SlabCupRetraction Extra := by
  classical
  intro η_fill M _ _ _ _ r K ι P Qv hLift hExtra ε F pair
  have hEx : V6AttackFrontier2Extra Qv := hToV6 (stage4TwoRoundEta_v4 η_fill) hExtra
  let S_ab (a b : F.Idx) :=
    {p : ClosedD2 × ClosedD2 |
      (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
      (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
  have hSlab_disj_bodyObs (k : Qv.Q.S.κ) :
      Disjoint (v6attack_capBOuterSlab Qv k \ (Qv.Q.transverseSurface k).body.thickening)
        Qv.Q.bodyObstacle_v4 := by
    rw [Set.disjoint_left]; rintro x ⟨⟨_, ⟨p, ⟨hp_half, _⟩, rfl⟩, rfl⟩, hxNotBody⟩ hxObs
    have hmem : (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p) ∈
        Set.range (preparedCapFraming (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)) :=
      ⟨p, Qv.capB_matches_model_collar k p hp_half⟩
    rcases hxObs with (hK | hCol) | hBP
    · rcases hmem with ⟨q, hq⟩; rw [← Qv.capSmooth_eq k (extra05_capBIdx Qv k)] at hq
      exact Set.disjoint_left.mp (Qv.capSmooth k (extra05_capBIdx Qv k)).disc.disjoint_K ⟨q, hq⟩ hK
    · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
      exact Set.disjoint_left.mp (Qv.Q.transverse_full_collar_clear k m)
        (Or.inr (Set.mem_iUnion.mpr ⟨(0 : Fin 1).cast (Qv.Q.genus_one k).symm, hmem⟩))
        (Set.image_subset_range _ _ hm)
    · rcases Set.mem_iUnion.mp hBP with ⟨m, hB | hP⟩
      · by_cases hkm : k = m
        · subst hkm; exact hxNotBody hB
        · exact Set.disjoint_left.mp (Qv.cap_foreign_body_clear k m hkm (extra05_capBIdx Qv k)) hmem hB
      · exact Set.disjoint_left.mp (Qv.cap_puncture_clear k m (extra05_capBIdx Qv k)) hmem hP
  have hRetract (a b : F.Idx) (p : S_ab a b) :
      ∃ D' : C(ClosedD2, M),
        (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) =
          whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
            p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
            ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
        (∀ m, Disjoint (Set.range D') (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) ∧
        Disjoint (Set.range D') Qv.Q.bodyObstacle_v4 ∧
        HasControlDiameter r (extra05_r1SlabClearRadius η_fill) (Set.range D') := by
    obtain ⟨D, hD_bdry, hD_obs, hD_sm⟩ := (pair a b).fill p
    have hx₁ : ‖(p.1.1 : Euc 2)‖ < 1 / 2 := f3s2_selectedParSubcap_hit_lt_half hEx F p.2.1 p.2.2
    have hy₁ : ‖(p.1.2 : Euc 2)‖ < 1 / 2 :=
      f3s2_selectedParSubcap_hit_lt_half hEx F (Ne.symm p.2.1) p.2.2.symm
    have hx₂ : ‖(((pair a b).inv p).1.1 : Euc 2)‖ < 1 / 2 :=
      f3s2_selectedParSubcap_hit_lt_half hEx F ((pair a b).inv p).2.1 ((pair a b).inv p).2.2
    have hy₂ : ‖(((pair a b).inv p).1.2 : Euc 2)‖ < 1 / 2 :=
      f3s2_selectedParSubcap_hit_lt_half hEx F (Ne.symm ((pair a b).inv p).2.1) ((pair a b).inv p).2.2.symm
    have hD_bdry_slab (k : Qv.Q.S.κ) :
        Disjoint (Set.range (D ∘ boundaryS1ToD2)) (v6attack_capBOuterSlab Qv k) := by
      have heq : (D ∘ boundaryS1ToD2 : BoundaryS1 → M) =
          whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
            p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
            ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) := funext hD_bdry
      rw [heq]
      exact swarmP1AF3R2_whitneySegLoop_inner_disj_capBOuterSlab Qv k
        ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) hx₁ hx₂ hy₁ hy₂
        (f3close04_parSubCap_inner_disj_slab hEx F a k)
        (f3close04_parSubCap_inner_disj_slab hEx F b k)
    obtain ⟨D', hbd, hclr, hobs, hsm⟩ :=
      v6attack_disc_clear_all_neckAndSlabs Qv hLift hEx Qv.swarm_bodyObstacle_v4_closed Subset.rfl
        hSlab_disj_bodyObs (fun _ => le_rfl) (extra05_pieceTwoRound_le_chain3_r1SlabClear η_fill)
        D hD_obs hD_bdry_slab hD_sm
    exact ⟨D', fun z => (hbd z).trans (hD_bdry z), hclr, hobs, hsm⟩
  choose D'_ab hD'_bdry hD'_ns hD'_obs hD'_sm using hRetract
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  let U'_pair (ab : F.Idx × F.Idx) : Set M := ⋃ p : S_ab ab.1 ab.2, Set.range (D'_ab ab.1 ab.2 p)
  have hCap_sub_car (a : F.Idx) :
      Set.range (F.cap a).disc.core ⊆ (Qv.Q.transverseSurface (F.label a).1).carrier :=
    ((F.cap a).disc.range_core_subset.trans
      ((Qv.capSmooth (F.label a).1 (F.label a).2).swarmParSubCap_range_subset
        (F.sgn a) (F.offset_le a) (F.width_pos a) (F.width_le a))).trans
      (Qv.swarm_cap_range_sub_carrier (F.label a).1 (F.label a).2)
  have hD'_meets_car (a b : F.Idx) (p : S_ab a b) :
      (Set.range (D'_ab a b p) ∩ (Qv.Q.transverseSurface (F.label a).1).carrier).Nonempty := by
    refine ⟨D'_ab a b p (boundaryS1ToD2 basePointS1), ⟨boundaryS1ToD2 basePointS1, rfl⟩, ?_⟩
    rw [hD'_bdry a b p basePointS1]
    have h0 : (basePointS1 : Euc 2) 1 = 0 := rfl
    have h1 : (basePointS1 : Euc 2) 0 = 1 := rfl
    have heq : whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
        p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
        ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) basePointS1 =
        (F.cap a).disc.core p.1.1 := by
      simp only [whitneySegLoop, ContinuousMap.coe_mk, h0, le_refl, ↓reduceIte]
      congr 1; apply Subtype.ext; simp [closedD2Seg, h1]
    rw [heq]; exact hCap_sub_car a ⟨p.1.1, rfl⟩
  have hFin_b (a : F.Idx) : {b : F.Idx | (S_ab a b).Nonempty}.Finite := by
    have hFin_k : {k : Qv.Q.S.κ |
        ((Qv.Q.transverseSurface (F.label a).1).carrier ∩
          (Qv.Q.transverseSurface k).carrier).Nonempty}.Finite := by
      choose U hU_nhds hU_fin using fun x => Qv.Q.transverse_lf x
      obtain ⟨s, hs⟩ := (Qv.Q.transverseSurface (F.label a).1).isCompact_carrier.elim_nhds_subcover U
        (fun x _ => hU_nhds x)
      refine (s.finite_toSet.biUnion fun x _ => hU_fin x).subset ?_
      rintro k ⟨y, hy1, hy2⟩
      obtain ⟨x, hx, hyU⟩ := mem_iUnion₂.mp (hs.2 hy1)
      exact mem_biUnion hx ⟨y, hy2, hyU⟩
    refine (hFin_k.biUnion fun k _ => F.finite_fiber k).subset ?_
    rintro b ⟨p, hp⟩
    exact mem_biUnion ⟨(F.cap a).disc.core p.1, hCap_sub_car a ⟨p.1, rfl⟩,
      hp.2 ▸ hCap_sub_car b ⟨p.2, rfl⟩⟩ rfl
  let U'_k (k : Qv.Q.S.κ) : Set M :=
    ⋃ (a : {a : F.Idx // (F.label a).1 = k}),
      ⋃ (b : {b : F.Idx // (S_ab a.1 b).Nonempty}), U'_pair (a.1, b.1)
  have hUk_cpt (k : Qv.Q.S.κ) : IsCompact (U'_k k) := by
    have : Finite {a : F.Idx // (F.label a).1 = k} := (F.finite_fiber k).to_subtype
    refine isCompact_iUnion fun a => ?_
    have : Finite {b : F.Idx // (S_ab a.1 b).Nonempty} := (hFin_b a.1).to_subtype
    refine isCompact_iUnion fun b => ?_
    have : Finite (S_ab a.1 b.1) := (pair a.1 b.1).finite.to_subtype
    exact isCompact_iUnion fun p => isCompact_range (D'_ab a.1 b.1 p).continuous
  have hUk_lf : LocallyFinite U'_k := by
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r Qv.Q.transverse_lf ?_
    intro R
    obtain ⟨C, _, hC⟩ := exists_bound_controlRadius_on_Iic (extra05_r1SlabClearRadius η_fill) R
    refine ⟨R + C, fun k x hx hxr => ?_⟩
    rcases mem_iUnion.mp hx with ⟨a, ha⟩
    rcases mem_iUnion.mp ha with ⟨b, hb⟩
    rcases mem_iUnion.mp hb with ⟨p, hp⟩
    obtain ⟨y, hyD, hyCar⟩ := hD'_meets_car a.1 b.1 p
    have hd := (hD'_sm a.1 b.1 p x hp y hyD).le.trans (hC _ hxr)
    have hd' : |(r x).1 - (r y).1| ≤ C := by simpa [Subtype.dist_eq, Real.dist_eq] using hd
    exact ⟨y, a.2 ▸ hyCar, by linarith [(abs_le.mp hd').1]⟩
  refine ⟨⋃ k : Qv.Q.S.κ, U'_k k, hUk_lf.isClosed_iUnion fun k => (hUk_cpt k).isClosed,
    Disjoint.union_right
      (disjoint_iUnion_left.mpr fun k => disjoint_iUnion_left.mpr fun a =>
        disjoint_iUnion_left.mpr fun b => disjoint_iUnion_left.mpr fun p => hD'_obs a.1 b.1 p)
      (disjoint_iUnion_left.mpr fun k => disjoint_iUnion_left.mpr fun a =>
        disjoint_iUnion_left.mpr fun b => disjoint_iUnion_left.mpr fun p =>
          disjoint_iUnion_right.mpr fun m => hD'_ns a.1 b.1 p m),
    fun a b p => ⟨D'_ab a b p, hD'_bdry a b p, ?_, hD'_sm a b p⟩⟩
  have hne : (S_ab a b).Nonempty := ⟨p.1, p.2⟩
  exact (subset_iUnion (fun p' : S_ab a b => Set.range (D'_ab a b p')) p).trans
    ((subset_iUnion (fun b' : {b' : F.Idx // (S_ab a b').Nonempty} => U'_pair (a, b'.1)) ⟨b, hne⟩).trans
      ((subset_iUnion (fun a' : {a' : F.Idx // (F.label a').1 = (F.label a).1} =>
          ⋃ (b' : {b' : F.Idx // (S_ab a'.1 b').Nonempty}), U'_pair (a'.1, b'.1)) ⟨a, rfl⟩).trans
        (subset_iUnion U'_k (F.label a).1)))

/-- **UNCONDITIONAL DISCHARGE OF `Sub2.3` (`P1AExtraSub2_3_SlabCupRetraction SwarmP1AStage3ExtraFullPred`)**. -/
theorem swarmP1AF3Close_sub2_3_slabCupRetraction_extraFull_uncond :
    P1AExtraSub2_3_SlabCupRetraction SwarmP1AStage3ExtraFullPred :=
  swarmP1AF3Close_sub2_3_slabCupRetraction_of_v6Extra fun _ hFull => hFull.toV6AttackExtra

/-- **SHARPENED `Sub2` REDUCTION (`3/5` SUBLEMMAS CLOSED UNCONDITIONALLY!)**:
Reduces `P1AStage4Sub2_Round1BranchHandoff SwarmP1AStage3ExtraFullPred SwarmP1AExtraCanonicalInv2`
strictly to ONLY `Sub2.4` (Round-1 Cap Separation) and `Sub2.5` (Wide-Shell Tubed Branches)! -/
theorem swarmP1AF3Close_sub2_extraFull_of_sub2_4_sub2_5
    (h2_4 : P1AExtraSub2_4_Round1CapSeparation SwarmP1AStage3ExtraFullPred)
    (h2_5 : P1AExtraSub2_5_WideShellTubedBranches SwarmP1AStage3ExtraFullPred) :
    P1AStage4Sub2_Round1BranchHandoff SwarmP1AStage3ExtraFullPred SwarmP1AExtraCanonicalInv2 :=
  swarmP1AExtra_sub2_extraFull_of_sublemmas {
    sub2_1_outwardCaps := swarmP1AF3Close_sub2_1_outwardCaps_extraFull_uncond
    sub2_2_nativeFill := swarmP1AF3Close_sub2_2_nativeScaleFill_uncond
    sub2_3_slabRetract := swarmP1AF3Close_sub2_3_slabCupRetraction_extraFull_uncond
    sub2_4_round1Sep := h2_4
    sub2_5_wideShell := h2_5
  }

/-- **END-TO-END REDUCTION TO UNTOUCHED FROZEN `Poincare4DModern.Core.hP1A_v3`**
(`Sub1`/`Sub4`/`Sub5`/`Sub6` + `Sub2.1`/`Sub2.2`/`Sub2.3` + `Sub3.4` ALL UNCONDITIONALLY CLOSED!):
Reduces ALL of Pillar 1A strictly to the 5 open 2nd-level sublemmas
`(Sub2.4, Sub2.5, Sub3.1, Sub3.2, Sub3.3)` over the sole authoritative `SwarmP1AExtraCanonicalInv2`! -/
theorem swarmP1AF3Close_hP1A_v3_of_sub2_45_and_sub3_123_extraFull
    (h2_4 : P1AExtraSub2_4_Round1CapSeparation SwarmP1AStage3ExtraFullPred)
    (h2_5 : P1AExtraSub2_5_WideShellTubedBranches SwarmP1AStage3ExtraFullPred)
    (h3_1 : P1AExtraSub3_1_SecondSphereFactory SwarmP1AStage3ExtraFullPred)
    (h3_2 : P1AExtraSub3_2_Round2TubedWhitneyDiscs SwarmP1AStage3ExtraFullPred)
    (h3_3 : P1AExtraSub3_3_SimultaneousPushOffAndMove SwarmP1AStage3ExtraFullPred) :
    Poincare4DModern.Core.hP1A_v3 :=
  swarmP1AExtra_hP1A_v3_of_sub2_sub3_extraFull
    (swarmP1AF3Close_sub2_extraFull_of_sub2_4_sub2_5 h2_4 h2_5)
    (swarmP1AExtra_sub3_of_sub3_123 h3_1 h3_2 h3_3)

end Sub2_1_2_3_Uncond

#print axioms swarmP1AF3Close_sub2_1_outwardCaps_extraFull_uncond
#print axioms swarmP1AF3Close_sub2_2_nativeScaleFill_uncond
#print axioms swarmP1AF3Close_sub2_3_slabCupRetraction_extraFull_uncond
#print axioms swarmP1AF3Close_sub2_extraFull_of_sub2_4_sub2_5
#print axioms swarmP1AF3Close_hP1A_v3_of_sub2_45_and_sub3_123_extraFull

end Poincare4DModern.Core
