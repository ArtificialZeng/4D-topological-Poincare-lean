import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05C_Sub3Reduction4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Close_02D2_UniversalOutwardCapA4D

/-!
# Frontier #3 Stage-4 Unconditional Closures of `Sub2.1`, `Sub2.2`, and `Sub2.3`
(`BKKPR15_16Stage4_SwarmP1AExtra_05D_Sub2Closures4D`)

Directly discharges **three** named 2nd-level sublemmas of `Sub2` (`05B_Sub2Reduction4D`) against
the frozen authoritative `SwarmP1AExtraCanonicalInv2` (`05A_CanonicalInv24D`), with zero edits to
any frozen file and zero imports of active peer files:

1. **`swarmP1AExtra_sub2_1_outwardCaps_extraFull_uncond`** (`P1AExtraSub2_1_OutwardCaps ExtraFullPred`):
   - Outward A-caps via `SwarmV5Close.v5c_exists_outward_capA_universal` (avoiding own body
     thickening, own puncture, own Whitney core, all lifted parallel tori, all foreign bodies/
     punctures/Whitney cores, and all full outer collars).
   - Canonical B-caps `Qv.capSmooth k B` via `swarmP1AExtra_canonicalCapB_valid_r1` +
     `ExtraFull.capSmooth_inner_disj_own_body` + `ExtraFull.cap_outer_meridian_disj` (discharging
     `hInner_clear_neckSlab` directly!).
   - Closed global union `carrierUnion` via `locallyFinite_of_proper_r_proximity`.
2. **`swarmP1AExtra_sub2_2_nativeScaleFill_uncond`** (`P1AExtraSub2_2_NativeScaleFill`,
   **`Extra`-independent — holds for BOTH `ExtraCorePred` AND `ExtraFullPred`!**):
   - Native-scale simultaneous `SwarmFilledPairing` at `extra05_r1PreSlabRadius η_fill` via
     `SwarmV5.swarm_v4_simultaneous_parallel_subcap_filled` + `extra05_twoRoundEta_le_chain3_r1PreSlab`,
     with `F.Idx = SwarmCombinedCapIdx S1` and closed `Z_fill` disjoint from `bodyObstacle_v4`.
3. **`swarmP1AExtra_sub2_3_slabCupRetraction_extraFull_uncond`**
   (`P1AExtraSub2_3_SlabCupRetraction ExtraFullPred`):
   - Proves every paired intersection point `(p.1, p.2)` in `SwarmSelectedParSubcapFamily` lies in
     the strict inner disk `{‖u‖ < 1/2}` (from `ExtraFull.cap_outer_meridian_disj` +
     `capA/B_matches_model_collar` + `swarmMeridianA/B_handle_injective`), hence every
     `whitneySegLoop` avoids every `v6attack_capBOuterSlab Qv m`.
   - Applies `v6attack_disc_clear_all_neckAndSlabs` (`49,211`) to clear all continuous filling discs
     simultaneously off `extra05_bodyAndNeckSlabObs Qv` at `extra05_r1SlabClearRadius η_fill`,
     and closes `Z_fill_slab` via `locallyFinite_of_proper_r_proximity`.
4. **Combined Reduction Corollaries**:
   - `swarmP1AExtra_sub2_extraFull_of_sub2_45` (`Sub2.4 + Sub2.5 → Sub2`)
   - `swarmP1AExtra_hP1A_v3_of_5_open_2ndLevel_extraFull`
     (`Sub2.4 + Sub2.5 + Sub3.1 + Sub3.2 + Sub3.3 → frozen hP1A_v3` — 4/9 sublemmas CLOSED!).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section SharedHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Anchor-union closedness: if each pair `(a, b)` in a `SwarmSelectedParSubcapFamily` has a chosen
continuous filling disc `D_ab a b p` of control diameter `η_D` whose boundary is `whitneySegLoop`,
then the union of all `Set.range (D_ab a b p)` is closed (via `locallyFinite_of_proper_r_proximity`
anchored on `Qv.Q.transverse_lf`). -/
private lemma extra05_filled_disc_union_closed
    {η η_D η_pair : ControlRadius} {Z_obs Z_tgt : Set M}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε)
    (pair : ∀ a b : F.Idx,
      SwarmV5.SwarmFilledPairing r η_pair Z_obs
        (F.cap a).disc.core (F.cap b).disc.core
        {p : ClosedD2 × ClosedD2 |
          (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
          (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
        (fun p => manifoldTransverseSign4D P.orient
          (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc) p.1.1 p.2.1))
    (D_ab : ∀ (a b : F.Idx),
      {p : ClosedD2 × ClosedD2 |
        (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
        (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2} → C(ClosedD2, M))
    (hD_bdry : ∀ (a b : F.Idx)
      (p : {p : ClosedD2 × ClosedD2 |
        (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
        (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}) (z : BoundaryS1),
      D_ab a b p (boundaryS1ToD2 z) =
        whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
          p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
          ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z)
    (hD_disj : ∀ (a b : F.Idx)
      (p : {p : ClosedD2 × ClosedD2 |
        (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
        (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
      Disjoint (Set.range (D_ab a b p)) Z_tgt)
    (hD_small : ∀ (a b : F.Idx)
      (p : {p : ClosedD2 × ClosedD2 |
        (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
        (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
      HasControlDiameter r η_D (Set.range (D_ab a b p))) :
    ∃ Z_fill : Set M,
      IsClosed Z_fill ∧
      Disjoint Z_fill Z_tgt ∧
      (∀ (a b : F.Idx)
        (p : {p : ClosedD2 × ClosedD2 |
          (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
          (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
              p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
              ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
          Set.range D ⊆ Z_fill ∧
          HasControlDiameter r η_D (Set.range D)) := by
  classical
  let S_ab (a b : F.Idx) :=
    {p : ClosedD2 × ClosedD2 |
      (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
      (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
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
    have hcar_cpt : IsCompact (Qv.Q.transverseSurface (F.label a).1).carrier :=
      (Qv.Q.transverseSurface (F.label a).1).isCompact_carrier
    have hFin_k : {k : Qv.Q.S.κ |
        ((Qv.Q.transverseSurface (F.label a).1).carrier ∩
          (Qv.Q.transverseSurface k).carrier).Nonempty}.Finite := by
      choose U hU_nhds hU_fin using fun x => Qv.Q.transverse_lf x
      obtain ⟨s, hs⟩ := hcar_cpt.elim_nhds_subcover U (fun x _ => hU_nhds x)
      refine (s.finite_toSet.biUnion fun x _ => hU_fin x).subset ?_
      rintro k ⟨y, hy1, hy2⟩
      obtain ⟨x, hx, hyU⟩ := mem_iUnion₂.mp (hs.2 hy1)
      exact mem_biUnion hx ⟨y, hy2, hyU⟩
    refine (hFin_k.biUnion fun k _ => F.finite_fiber k).subset ?_
    rintro b ⟨p, hp⟩
    exact mem_biUnion
      ⟨(F.cap a).disc.core p.1, hCap_sub_car a ⟨p.1, rfl⟩, hp.2 ▸ hCap_sub_car b ⟨p.2, rfl⟩⟩ rfl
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
    obtain ⟨C, _, hC⟩ := exists_bound_controlRadius_on_Iic η_D R
    refine ⟨R + C, fun k x hx hxr => ?_⟩
    rcases mem_iUnion.mp hx with ⟨a, ha⟩
    rcases mem_iUnion.mp ha with ⟨b, hb⟩
    rcases mem_iUnion.mp hb with ⟨p, hp⟩
    obtain ⟨y, hyD, hyCar⟩ := hD_meets_car a.1 b.1 p
    have hd := (hD_small a.1 b.1 p x hp y hyD).le.trans (hC _ hxr)
    have hd' : |(r x).1 - (r y).1| ≤ C := by simpa [Subtype.dist_eq, Real.dist_eq] using hd
    exact ⟨y, a.2 ▸ hyCar, by linarith [(abs_le.mp hd').1]⟩
  refine ⟨⋃ k : Qv.Q.S.κ, U_k k,
    hUk_lf.isClosed_iUnion fun k => (hUk_cpt k).isClosed,
    disjoint_iUnion_left.mpr fun k => disjoint_iUnion_left.mpr fun a =>
      disjoint_iUnion_left.mpr fun b => disjoint_iUnion_left.mpr fun p => hD_disj a.1 b.1 p,
    fun a b p => ⟨D_ab a b p, hD_bdry a b p, ?_, hD_small a b p⟩⟩
  intro x hx
  exact mem_iUnion.mpr ⟨(F.label a).1,
    mem_iUnion.mpr ⟨⟨a, rfl⟩,
      mem_iUnion.mpr ⟨⟨b, ⟨p.1, p.2⟩⟩, mem_iUnion.mpr ⟨p, hx⟩⟩⟩⟩

omit [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Two-set overlapping `HasControlDiameter` step via `chainControlRadius _ 3`. -/
private lemma extra05_union_small_of_chain3
    {η_out : ControlRadius} {A B : Set M}
    (hA : HasControlDiameter r (chainControlRadius η_out 3 (by omega)) A)
    (hB : HasControlDiameter r (chainControlRadius η_out 3 (by omega)) B)
    (hAB : (A ∩ B).Nonempty) :
    HasControlDiameter r η_out (A ∪ B) := by
  obtain ⟨z₀, hzA, hzB⟩ := hAB
  intro x hx y hy
  let p : Fin 3 → HalfLine := ![r x, r z₀, r y]
  have hstep : ∀ i : Fin 2,
      dist (p i.castSucc) (p i.succ) < chainControlRadius η_out 3 (by omega) (p i.castSucc) := by
    intro i; fin_cases i
    · rcases hx with hxA | hxB
      · exact hA x hxA z₀ hzA
      · exact hB x hxB z₀ hzB
    · rcases hy with hyA | hyB
      · exact hA z₀ hzA y hyA
      · exact hB z₀ hzB y hyB
  have hbd := chainControlRadius_step_bound η_out (N := 3) (by omega) (by omega) p hstep
  have hlt := chainControlRadius_mul_lt η_out (N := 3) (by omega) (p 0)
  have hpos := (chainControlRadius η_out 3 (by omega)).pos (p 0)
  change dist (p 0) (p 2) < η_out (p 0)
  push_cast at hbd hlt
  linarith

/-- Every point on `closedD2Seg u v t ht0 ht1` (`u, v` strictly inside `ball 0 (1/2)`) satisfies `‖·‖ < 1/2`. -/
private lemma extra05_norm_closedD2Seg_lt_half {u v : ClosedD2}
    (hu : ‖(u : Euc 2)‖ < 1 / 2) (hv : ‖(v : Euc 2)‖ < 1 / 2) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖((closedD2Seg u v t ht0 ht1 : ClosedD2) : Euc 2)‖ < 1 / 2 := by
  change ‖(1 - t) • (u : Euc 2) + t • (v : Euc 2)‖ < 1 / 2
  calc ‖(1 - t) • (u : Euc 2) + t • (v : Euc 2)‖
      ≤ ‖(1 - t) • (u : Euc 2)‖ + ‖t • (v : Euc 2)‖ := norm_add_le _ _
    _ = (1 - t) * ‖(u : Euc 2)‖ + t * ‖(v : Euc 2)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
    _ < (1 - t) * (1 / 2) + t * (1 / 2) := by
        by_cases htz : t = 0
        · subst htz; linarith
        · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htz)
          nlinarith
    _ = 1 / 2 := by ring

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Generic `whitneySegLoop` avoidance for any set `Z` avoided on `{‖u‖ < 1/2}` by both `f` and `g`. -/
private lemma extra05_whitneySegLoop_inner_disj
    {Z : Set M} {f g : C(ClosedD2, M)} {u₁ u₂ v₁ v₂ : ClosedD2}
    (h1 : f u₁ = g v₁) (h2 : f u₂ = g v₂)
    (hu₁ : ‖(u₁ : Euc 2)‖ < 1 / 2) (hu₂ : ‖(u₂ : Euc 2)‖ < 1 / 2)
    (hv₁ : ‖(v₁ : Euc 2)‖ < 1 / 2) (hv₂ : ‖(v₂ : Euc 2)‖ < 1 / 2)
    (hf : ∀ u : ClosedD2, ‖(u : Euc 2)‖ < 1 / 2 → f u ∉ Z)
    (hg : ∀ v : ClosedD2, ‖(v : Euc 2)‖ < 1 / 2 → g v ∉ Z) :
    Disjoint (Set.range (whitneySegLoop f g u₁ u₂ v₁ v₂ h1 h2)) Z := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, rfl⟩ hzS
  have hzx : |(z : Euc 2) 0| ≤ 1 := by
    have h1n : ‖(z : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
    have h2n : |(z : Euc 2) 0| ≤ ‖(z : Euc 2)‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z : Euc 2) 0
    linarith
  have ht0 : 0 ≤ (1 - (z : Euc 2) 0) / 2 := by linarith [(abs_le.mp hzx).2]
  have ht1 : (1 - (z : Euc 2) 0) / 2 ≤ 1 := by linarith [(abs_le.mp hzx).1]
  simp only [whitneySegLoop, ContinuousMap.coe_mk] at hzS
  split_ifs at hzS
  · exact hf _ (extra05_norm_closedD2Seg_lt_half hu₁ hu₂ ht0 ht1) hzS
  · exact hg _ (extra05_norm_closedD2Seg_lt_half hv₁ hv₂ ht0 ht1) hzS

end SharedHelpers

section Sub2_1_Closure

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Under `SwarmP1AStage3ExtraFull`, canonical `Qv.capSmooth k B`'s strict inner core `{‖u‖ < 1/2}`
avoids `swarmRound2ModelExactNeckAndSlab Qv l` for **every** `(k, l)` (both `k = l` and `k ≠ l`). -/
lemma extra05_canonicalCapB_inner_clear_neckSlab
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift) (k l : Qv.Q.S.κ) :
    Disjoint
      ((Qv.capSmooth k (extra05_capBIdx Qv k)).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l) := by
  let jB := extra05_capBIdx Qv k
  rw [Set.disjoint_left]
  rintro x ⟨u, hu_lt, rfl⟩ hxNS
  rcases hxNS with ⟨w, hw, hEq⟩ | ⟨_, ⟨q, hq, rfl⟩, hEq⟩
  · have hmem_bp : (Qv.Q.cornerChart l).chart.scaledEmbed (swarmBlendNeckShifted (1 / 16) (w.1, 0)) ∈
        (Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing := by
      rcases swarmBlendNeckShifted_core_mem_body_or_puncture (1 / 16) hw with hB | ⟨p, hp⟩
      · left; rw [hLift.body_thickening_eq l]; exact ⟨_, hB, rfl⟩
      · right; exact ⟨p, by rw [hLift.puncture_framing_eq l p, hp]⟩
    dsimp only at hEq
    rw [hEq] at hmem_bp
    rcases hmem_bp with hB | hP
    · by_cases hkl : k = l
      · subst hkl
        exact Set.disjoint_left.mp (hFull.capSmooth_inner_disj_own_body k jB)
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
            show ‖(u : Euc 2)‖ ≤ 1 / 2 from le_of_lt hu_lt, rfl⟩ hB
      · exact Set.disjoint_left.mp (Qv.cap_foreign_body_clear k l hkl jB)
          (by rw [← Qv.capSmooth_eq]; exact (Qv.capSmooth k jB).disc.range_core_subset ⟨u, rfl⟩) hB
    · exact Set.disjoint_left.mp (Qv.cap_puncture_clear k l jB)
        (by rw [← Qv.capSmooth_eq]; exact (Qv.capSmooth k jB).disc.range_core_subset ⟨u, rfl⟩) hP
  · exact hFull.cap_outer_meridian_disj k l true true (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      (Or.inr hu_lt) ⟨swarmModelMeridianB.framing q, ⟨q, hq.1, rfl⟩, hEq⟩

/-- **UNCONDITIONAL CLOSURE OF `Sub2.1` (`swarmP1AExtra_sub2_1_outwardCaps_extraFull_uncond`)**:
Constructs clean outward A-caps (via `SwarmV5Close.v5c_exists_outward_capA_universal`) paired with
canonical B-caps (`Qv.capSmooth k B`, discharging `SwarmP1AExtraValidCapB` including
`hInner_clear_neckSlab` via `ExtraFull`). -/
theorem swarmP1AExtra_sub2_1_outwardCaps_extraFull_uncond :
    P1AExtraSub2_1_OutwardCaps SwarmP1AStage3ExtraFullPred := by
  classical
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let _ : CompactSpace outerCollarAnnulus :=
    isCompact_iff_compactSpace.mp
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have hCol_cl : IsClosed (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) :=
    Qv.Q.S.outerCollar_lf.isClosed_iUnion fun l =>
      (isCompact_range (Qv.Q.S.outerCollar l).isEmbedding.continuous).isClosed
  let Z_fix (k : Qv.Q.S.κ) : Set M :=
    (⋃ l : {l : Qv.Q.S.κ // l ≠ k}, Set.range (Qv.Q.S.whitney l.1).core) ∪
      (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) ∪
      (⋃ l : {l : Qv.Q.S.κ // l ≠ k}, (Qv.Q.transverseSurface l.1).body.thickening) ∪
      (⋃ l : {l : Qv.Q.S.κ // l ≠ k}, Set.range (Qv.Q.torusPuncture l.1).framing)
  have hPunc_lf : LocallyFinite fun l : Qv.Q.S.κ => Set.range (Qv.Q.torusPuncture l).framing :=
    hFull.cornerChart_lf.subset fun l =>
      (Qv.Q.puncture_chart l).trans
        ((Qv.Q.clifford l).tubNhd_subset.trans
          ((Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le))
  have hZ_cl (k : Qv.Q.S.κ) : IsClosed (Z_fix k) := by
    have hW_lf : LocallyFinite fun l : {l : Qv.Q.S.κ // l ≠ k} => Set.range (Qv.Q.S.whitney l.1).core :=
      (Qv.Q.S.whitney_lf.subset fun l => (Qv.Q.S.whitney l).range_core_subset).comp_injective
        Subtype.val_injective
    have hB_lf : LocallyFinite fun l : {l : Qv.Q.S.κ // l ≠ k} =>
        (Qv.Q.transverseSurface l.1).body.thickening :=
      (Qv.Q.transverse_lf.subset fun l => subset_union_left.trans subset_union_left).comp_injective
        Subtype.val_injective
    have hP_lf : LocallyFinite fun l : {l : Qv.Q.S.κ // l ≠ k} =>
        Set.range (Qv.Q.torusPuncture l.1).framing :=
      hPunc_lf.comp_injective Subtype.val_injective
    refine (((hW_lf.isClosed_iUnion fun l =>
        (isCompact_range (Qv.Q.S.whitney l.1).core.continuous).isClosed).union hCol_cl).union
      (hB_lf.isClosed_iUnion fun l =>
        (Qv.Q.transverseSurface l.1).body.isCompact_thickening.isClosed)).union
      (hP_lf.isClosed_iUnion fun l =>
        (isCompact_range (Qv.Q.torusPuncture l.1).framing.continuous).isClosed)
  have hZ_disj (k : Qv.Q.S.κ) :
      Disjoint ((Qv.Q.transverseSurface k).body.thickening ∪
        Set.range (Qv.Q.torusPuncture k).framing) (Z_fix k) := by
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_) ?_
    · refine disjoint_iUnion_right.mpr fun l => Disjoint.union_left
        (Qv.body_foreign_whitney_clear k l.1 l.2.symm)
        ((Qv.Q.puncture_avoids_whitney k).mono_right
          (subset_iUnion (fun m : Qv.Q.S.κ => Set.range (Qv.Q.S.whitney m).core) l.1))
    · refine disjoint_iUnion_right.mpr fun l => Disjoint.union_left
        ((Qv.Q.transverse_full_collar_clear k l).mono_left (subset_union_left.trans subset_union_left))
        (Qv.torusPuncture_collar_clear k l)
    · refine disjoint_iUnion_right.mpr fun l => Disjoint.union_left
        (Qv.Q.body_pw l.2.symm)
        ((Qv.torusPuncture_foreign_clear k l.1 l.2.symm).mono_right subset_union_left)
    · refine disjoint_iUnion_right.mpr fun l => Disjoint.union_left
        ((Qv.torusPuncture_foreign_clear l.1 k l.2).mono_right subset_union_left).symm
        ((Qv.torusPuncture_foreign_clear k l.1 l.2.symm).mono_right subset_union_right)
  let outA (k : Qv.Q.S.κ) :=
    Classical.choice (SwarmV5Close.v5c_exists_outward_capA_universal Qv hLift k (hZ_cl k) (hZ_disj k))
  let capB (k : Qv.Q.S.κ) := Qv.capSmooth k (extra05_capBIdx Qv k)
  have hValidB : SwarmP1AExtraValidCapB Qv hLift (extra05_r1CapRadius η_fill) capB :=
    swarmP1AExtra_canonicalCapB_valid_r1 Qv hLift
      (fun k => hFull.capSmooth_inner_disj_own_body k (extra05_capBIdx Qv k))
      (fun k l => extra05_canonicalCapB_inner_clear_neckSlab hFull k l)
  have hNhd_sub_img (k : Qv.Q.S.κ) :
      (Qv.Q.cornerChart k).chart.scaledEmbed ''
        {z : Euc4 | SwarmV5Geom.cliffRhoSq z < (SwarmV5Geom.cliffR0 + (outA k).delta) ^ 2} ⊆
        (Qv.Q.cornerChart k).chart.imgBall := by
    rintro _ ⟨z, hz, rfl⟩
    have hz2 : z ∈ Metric.ball (0 : Euc4) 2 :=
      (SwarmV5Geom.cliffRhoSq_lt_bounds
        (by linarith [SwarmV5Geom.cliffR0_pos, (outA k).delta_pos])
        (by linarith [SwarmV5Geom.cliffR0_lt_16, (outA k).delta_le]) hz.le).2.2.2.2
    exact (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le
      ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz2), rfl⟩
  have hPiece_le_chain3 : ∀ t,
      stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
        chainControlRadius (extra05_r1CapRadius η_fill) 3 (by omega) t := fun t =>
    (stage4PieceRadius_le_fill _ t).trans <|
      (extra05_twoRoundEta_le_r1PreSlab η_fill t).trans <|
        (extra05_r1PreSlab_le_r1SlabClear η_fill t).trans (extra05_r1SlabClear_le_r1Whit η_fill t)
  have hCapA_small (k : Qv.Q.S.κ) :
      HasControlDiameter r (extra05_r1CapRadius η_fill) (Set.range (outA k).capOut.disc.framing) := by
    have hsub : Set.range (outA k).capOut.disc.framing ⊆
        (Qv.Q.transverseSurface k).carrier ∪ (Qv.Q.cornerChart k).chart.imgBall :=
      (outA k).out_range_sub.trans
        (union_subset_union
          (Qv.swarm_cap_range_sub_carrier k (extra05_capAIdx Qv k)) (hNhd_sub_img k))
    have hInter : ((Qv.Q.transverseSurface k).carrier ∩ (Qv.Q.cornerChart k).chart.imgBall).Nonempty := by
      let p₁ : StandardHandle := (boundaryS1ToD2 basePointS1, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hp₁ : (1 / 2 : ℝ) ≤ ‖(p₁.1 : Euc 2)‖ := by
        change (1 / 2 : ℝ) ≤ ‖(basePointS1 : Euc 2)‖
        rw [mem_sphere_zero_iff_norm.mp basePointS1.2]; norm_num
      refine ⟨(Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p₁), ?_, ?_⟩
      · rw [← Qv.capB_matches_model_collar k p₁ hp₁]
        exact Qv.swarm_cap_range_sub_carrier k (extra05_capBIdx Qv k)
          ⟨p₁, by rw [Qv.capSmooth_eq]⟩
      · exact (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le
          ⟨swarmModelMeridianB.framing p₁, Metric.ball_subset_closedBall
            (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (swarmModelMeridianB_framing_subset_ball2 ⟨p₁, rfl⟩)), rfl⟩
    exact (extra05_union_small_of_chain3
      (hasControlDiameter_mono_radius hPiece_le_chain3 (Qv.Q.transverse_small k))
      (hasControlDiameter_mono_radius hPiece_le_chain3 (Qv.Q.cornerChart k).imgBall_small)
      hInter).mono hsub
  have hNhd_disj_Z (k : Qv.Q.S.κ) := (outA k).nhd_disj.mono_right subset_union_left
  refine ⟨{
    capA := fun k => (outA k).capOut
    capB := capB
    validB := hValidB
    capA_small := hCapA_small
    capA_disj_whitney := fun k l => by
      by_cases hlk : l = k
      · subst hlk; exact (outA l).out_disj_own_whitney
      · exact Disjoint.mono_left (outA k).out_range_sub <| Disjoint.union_left
          (by
            rw [Qv.capSmooth_eq]
            exact (Qv.Q.final_cap_whitney_clear k _).mono_right
              (subset_iUnion (fun m : Qv.Q.S.κ => Set.range (Qv.Q.S.whitney m).core) l))
          ((hNhd_disj_Z k).mono_right <|
            (((subset_iUnion (fun m : {m // m ≠ k} => Set.range (Qv.Q.S.whitney m.1).core) ⟨l, hlk⟩).trans
              subset_union_left).trans subset_union_left).trans subset_union_left)
    capB_disj_whitney := fun k l => by
      dsimp only [capB]; rw [Qv.capSmooth_eq]
      exact (Qv.Q.final_cap_whitney_clear k _).mono_right
        (subset_iUnion (fun m : Qv.Q.S.κ => Set.range (Qv.Q.S.whitney m).core) l)
    capA_disj_collar := fun k l =>
      Disjoint.mono_left (outA k).out_range_sub <| Disjoint.union_left
        ((Qv.Q.transverse_full_collar_clear k l).mono_left
          (Qv.swarm_cap_range_sub_carrier k (extra05_capAIdx Qv k)))
        ((hNhd_disj_Z k).mono_right <|
          (((subset_iUnion (fun m => Set.range (Qv.Q.S.outerCollar m).collarMap) l).trans
            subset_union_right).trans subset_union_left).trans subset_union_left)
    capB_disj_collar := fun k l =>
      (Qv.Q.transverse_full_collar_clear k l).mono_left
        (Qv.swarm_cap_range_sub_carrier k (extra05_capBIdx Qv k))
    capA_open_disj_ownBody := fun k => (outA k).out_open_disj_body
    capA_open_disj_ownPar := fun k sgn α ρ hα0 hα hρ0 hρ =>
      (outA k).out_open_disj_par sgn (extra05_abs_le_16_of_le hα0 hα) hρ0
        (extra05_rho_le_32_of_le hα hρ)
    capA_disj_foreignBody := fun k l hkl =>
      Disjoint.mono_left (outA k).out_range_sub <| Disjoint.union_left
        (by rw [Qv.capSmooth_eq]; exact Qv.cap_foreign_body_clear k l hkl _)
        ((hNhd_disj_Z k).mono_right <|
          ((subset_iUnion (fun m : {m // m ≠ k} => (Qv.Q.transverseSurface m.1).body.thickening)
            ⟨l, hkl.symm⟩).trans subset_union_right).trans subset_union_left)
    capB_disj_foreignBody := fun k l hkl => by
      dsimp only [capB]; rw [Qv.capSmooth_eq]; exact Qv.cap_foreign_body_clear k l hkl _
    capA_disj_punc := fun k l => by
      by_cases hlk : l = k
      · subst hlk; exact (outA l).out_disj_own_punc
      · exact Disjoint.mono_left (outA k).out_range_sub <| Disjoint.union_left
          (by rw [Qv.capSmooth_eq]; exact Qv.cap_puncture_clear k l _)
          ((hNhd_disj_Z k).mono_right <|
            (subset_iUnion (fun m : {m // m ≠ k} => Set.range (Qv.Q.torusPuncture m.1).framing)
              ⟨l, hlk⟩).trans subset_union_right)
    capB_disj_punc := fun k l => by
      dsimp only [capB]; rw [Qv.capSmooth_eq]; exact Qv.cap_puncture_clear k l _
    carrierUnion_closed := by
      let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
      let U (k : Qv.Q.S.κ) : Set M :=
        Set.range (outA k).capOut.disc.framing ∪ Set.range (capB k).disc.framing
      have hU_lf : LocallyFinite U := by
        refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r Qv.Q.transverse_lf ?_
        intro R
        obtain ⟨C, _, hC⟩ := exists_bound_controlRadius_on_Iic (extra05_r1CapRadius η_fill) R
        refine ⟨R + C, fun k x hx hxr => ?_⟩
        let a₀ : attachingRegion :=
          ⟨(boundaryS1ToD2 basePointS1, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
        rcases hx with hxA | hxB
        · let y := (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map a₀
          have hyA : y ∈ Set.range (outA k).capOut.disc.framing :=
            ⟨a₀.1, (outA k).capOut.disc.agrees_boundary a₀⟩
          have hyCar : y ∈ (Qv.Q.transverseSurface k).carrier :=
            Qv.swarm_cap_range_sub_carrier k (extra05_capAIdx Qv k)
              ⟨a₀.1, (Qv.capSmooth k (extra05_capAIdx Qv k)).disc.agrees_boundary a₀⟩
          have hd := (hCapA_small k x hxA y hyA).le.trans (hC _ hxr)
          have hd' : |(r x).1 - (r y).1| ≤ C := by simpa [Subtype.dist_eq, Real.dist_eq] using hd
          exact ⟨y, hyCar, by linarith [(abs_le.mp hd').1]⟩
        · exact ⟨x, Qv.swarm_cap_range_sub_carrier k (extra05_capBIdx Qv k) hxB,
            by linarith [(hC (r x) hxr).trans_eq rfl,
              show (0 : ℝ) ≤ C from (le_of_lt ((extra05_r1CapRadius η_fill).pos (r x))).trans (hC (r x) hxr)]⟩
      exact hU_lf.isClosed_iUnion fun k =>
        (isCompact_range (outA k).capOut.disc.framing.continuous).isClosed.union
          (isCompact_range (capB k).disc.framing.continuous).isClosed
  }⟩

end Sub2_1_Closure

section Sub2_2_Closure

/-- **UNCONDITIONAL CLOSURE OF `Sub2.2` (`swarmP1AExtra_sub2_2_nativeScaleFill_uncond`)**:
Zero hypotheses, **`Extra`-independent** (holds for BOTH `SwarmP1AStage3ExtraCorePred` AND
`SwarmP1AStage3ExtraFullPred`!). Delivers simultaneous `SwarmFilledPairing` at native
`extra05_r1PreSlabRadius η_fill` (bypasses `SwarmV5TorusResidual` 54× gap) on `SwarmCombinedCapIdx S1`
with closed `Z_fill` disjoint from `Qv.Q.bodyObstacle_v4`. -/
theorem swarmP1AExtra_sub2_2_nativeScaleFill_uncond :
    P1AExtraSub2_2_NativeScaleFill := by
  classical
  intro η_fill M _ _ _ _ r K ι P Qv
  obtain ⟨ε, hε, hThresh⟩ :=
    SwarmV5.swarm_v4_simultaneous_parallel_subcap_filled Qv
      (extra05_r1PreSlabRadius η_fill) (extra05_twoRoundEta_le_chain3_r1PreSlab η_fill)
  refine ⟨ε, hε, fun {hLift} S1 hOff => ?_⟩
  let capIdx (l : Qv.Q.S.κ) (isB : Bool) : PreparedCapIndex (Qv.Q.transverseSurface l) :=
    if isB then extra05_capBIdx Qv l else extra05_capAIdx Qv l
  let F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε := {
    Idx := SwarmV5.SwarmCombinedCapIdx S1
    label := Sum.elim
      (fun p => ⟨S1.parTorusLabel p.1.1 p.1.2.1 p.1.2.2,
        capIdx (S1.parTorusLabel p.1.1 p.1.2.1 p.1.2.2) p.2⟩)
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
      · norm_num
  }
  let pair (a b : F.Idx) := Classical.choice <|
    hThresh (F.label a) (F.label b) (F.sgn a) (F.sgn b)
      (F.offset_le a) (F.offset_le b) (F.width_pos a) (F.width_pos b)
      (F.width_le a) (F.width_le b) (F.offset_lt a) (F.offset_lt b)
  choose D_ab hD_bdry hD_disj hD_small using fun a b p => (pair a b).fill p
  obtain ⟨Z_fill, hZ_cl, hZ_disj, hZ_mem⟩ :=
    extra05_filled_disc_union_closed Qv F pair D_ab hD_bdry hD_disj hD_small
  exact ⟨F, rfl, pair, Z_fill, hZ_cl, hZ_disj, hZ_mem⟩

end Sub2_2_Closure

section Sub2_3_Closure

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Every cap label `j : PreparedCapIndex (Qv.Q.transverseSurface k)` equals the canonical `Bool`
branch `if j.isRight then extra05_capBIdx Qv k else extra05_capAIdx Qv k` (via `genus_one k`). -/
private lemma extra05_capIndex_eq_bool
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ)
    (j : PreparedCapIndex (Qv.Q.transverseSurface k)) :
    j = if j.isRight then extra05_capBIdx Qv k else extra05_capAIdx Qv k := by
  rcases j with i | i <;> simp only [Sum.isRight_inl, Sum.isRight_inr, Bool.false_eq_true, ↓reduceIte]
  · congr 1; apply Fin.ext; have hi : i.val < 1 := Qv.Q.genus_one k ▸ i.2
    simp only [Fin.val_cast, Fin.val_zero]; omega
  · congr 1; apply Fin.ext; have hi : i.val < 1 := Qv.Q.genus_one k ▸ i.2
    simp only [Fin.val_cast, Fin.val_zero]; omega

/-- Helper rewriting `(F.cap a).disc.core u` into `(Qv.capSmooth k j).disc.framing (φ u, offset)`. -/
private lemma extra05_parSubCap_core_as_framing
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε) (a : F.Idx) (u : ClosedD2) :
    let φu : ClosedD2 := ⟨swarmPuncDiskDiffeo2D.toEquiv u.1,
      by rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]; exact mem_closedBall_zero_iff.mp u.2⟩
    let w : ClosedD2 := ⟨SwarmV5.swarmCapOffset (F.offset a),
      by rw [mem_closedBall_zero_iff, SwarmV5.swarmCapOffset_norm]; linarith [F.offset_le a]⟩
    (F.cap a).disc.core u = (Qv.capSmooth (F.label a).1 (F.label a).2).disc.framing (φu, w) := by
  intro φu w
  change (F.cap a).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
  rw [← (F.cap a).disc.extMap_eq, ← (Qv.capSmooth (F.label a).1 (F.label a).2).disc.extMap_eq]
  exact (Qv.capSmooth (F.label a).1 (F.label a).2).swarm_parallel_coreMap_eq_v5
    (F.sgn a) (F.offset_le a) (F.width_pos a) (F.width_le a) u.1

/-- Under `SwarmP1AStage3ExtraFull`, EVERY distinct-label/point/offset intersection between two
parallel subcaps in `F` satisfies `‖u‖ < 1 / 2 ∧ ‖v‖ < 1 / 2`. -/
private lemma extra05_parSubCap_hit_inner
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε) {a b : F.Idx} {u v : ClosedD2}
    (hne : (F.label a, u, F.offset a) ≠ (F.label b, v, F.offset b))
    (heq : (F.cap a).disc.core u = (F.cap b).disc.core v) :
    ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2 := by
  have hMod : ∀ (k : Qv.Q.S.κ) (j : PreparedCapIndex (Qv.Q.transverseSurface k)) (p : StandardHandle),
      (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (Qv.capSmooth k j).disc.framing p =
        (Qv.Q.cornerChart k).chart.scaledEmbed
          ((if j.isRight then (swarmModelMeridianB.framing : StandardHandle → Euc4)
            else (swarmModelMeridianA.framing : StandardHandle → Euc4)) p) := by
    intro k j p hp
    have hj := extra05_capIndex_eq_bool Qv k j
    rw [Qv.capSmooth_eq]
    rcases j with i | i
    · simp only [Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte] at hj ⊢
      rw [hj]; exact hFull.capA_matches_model_collar k p hp
    · simp only [Sum.isRight_inr, ↓reduceIte] at hj ⊢
      rw [hj]; exact Qv.capB_matches_model_collar k p hp
  have hOne : ∀ (a₁ a₂ : F.Idx) (u₁ u₂ : ClosedD2),
      (F.label a₁, u₁, F.offset a₁) ≠ (F.label a₂, u₂, F.offset a₂) →
      (F.cap a₁).disc.core u₁ = (F.cap a₂).disc.core u₂ →
      ‖(u₁ : Euc 2)‖ < 1 / 2 := by
    intro a₁ a₂ u₁ u₂ hne' heq'
    by_contra hge
    have hu₁ : (1 / 2 : ℝ) ≤ ‖(u₁ : Euc 2)‖ := not_lt.mp hge
    let p₁ : StandardHandle :=
      (⟨swarmPuncDiskDiffeo2D.toEquiv u₁.1,
        by rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]; exact mem_closedBall_zero_iff.mp u₁.2⟩,
       ⟨SwarmV5.swarmCapOffset (F.offset a₁),
        by rw [mem_closedBall_zero_iff, SwarmV5.swarmCapOffset_norm]; linarith [F.offset_le a₁]⟩)
    let p₂ : StandardHandle :=
      (⟨swarmPuncDiskDiffeo2D.toEquiv u₂.1,
        by rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]; exact mem_closedBall_zero_iff.mp u₂.2⟩,
       ⟨SwarmV5.swarmCapOffset (F.offset a₂),
        by rw [mem_closedBall_zero_iff, SwarmV5.swarmCapOffset_norm]; linarith [F.offset_le a₂]⟩)
    have hp₁ : (1 / 2 : ℝ) ≤ ‖(p₁.1 : Euc 2)‖ := by
      change (1 / 2 : ℝ) ≤ ‖swarmPuncDiskDiffeo2D.toEquiv u₁.1‖
      rw [norm_swarmPuncDiskDiffeo2D]; exact hu₁
    rw [extra05_parSubCap_core_as_framing Qv F a₁ u₁,
        extra05_parSubCap_core_as_framing Qv F a₂ u₂] at heq'
    have heq'' : (Qv.capSmooth (F.label a₁).1 (F.label a₁).2).disc.framing p₁ =
        (Qv.capSmooth (F.label a₂).1 (F.label a₂).2).disc.framing p₂ := heq'
    rcases hfl₁ : F.label a₁ with ⟨k₁, j₁⟩
    rcases hfl₂ : F.label a₂ with ⟨k₂, j₂⟩
    rw [hfl₁, hfl₂] at heq''
    dsimp only at heq''
    have hj₂ := extra05_capIndex_eq_bool Qv k₂ j₂
    have hMod₁ := hMod k₁ j₁ p₁ hp₁
    have hMem₂ : (Qv.capSmooth k₂ (if j₂.isRight then extra05_capBIdx Qv k₂ else extra05_capAIdx Qv k₂)).disc.framing p₂ ∈
        (Qv.Q.cornerChart k₁).chart.scaledEmbed ''
          ((if j₁.isRight then swarmModelMeridianB.framing else swarmModelMeridianA.framing) ''
            {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖}) := by
      refine ⟨_, ⟨p₁, hp₁, rfl⟩, ?_⟩
      rw [← hj₂]; exact hMod₁.symm.trans heq''
    by_cases hcond : (k₂, j₂.isRight) ≠ (k₁, j₁.isRight) ∨ ‖(p₂.1 : Euc 2)‖ < 1 / 2
    · exact hFull.cap_outer_meridian_disj k₂ k₁ j₂.isRight j₁.isRight p₂ hcond hMem₂
    · push Not at hcond
      obtain ⟨hkb, hp₂⟩ := hcond
      have hk : k₂ = k₁ := congrArg Prod.fst hkb
      have hb : j₂.isRight = j₁.isRight := congrArg Prod.snd hkb
      have hMod₂ := hMod k₂ j₂ p₂ hp₂
      have hEqSc : (Qv.Q.cornerChart k₁).chart.scaledEmbed
          ((if j₁.isRight then (swarmModelMeridianB.framing : StandardHandle → Euc4)
            else (swarmModelMeridianA.framing : StandardHandle → Euc4)) p₁) =
        (Qv.Q.cornerChart k₁).chart.scaledEmbed
          ((if j₁.isRight then (swarmModelMeridianB.framing : StandardHandle → Euc4)
            else (swarmModelMeridianA.framing : StandardHandle → Euc4)) p₂) := by
        rw [← hMod₁, heq'', hMod₂, hb]; subst hk; rfl
      have hInj4 := (Qv.Q.cornerChart k₁).chart.scaledEmbed_injOn (Qv.Q.cornerChart k₁).scale_four.le
      have hp12 : p₁ = p₂ := by
        cases hjb : j₁.isRight
        · simp only [hjb, Bool.false_eq_true, ↓reduceIte] at hEqSc
          exact swarmMeridianA_handle_injective <| hInj4
            (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (swarmModelMeridianA_framing_subset_ball2 ⟨p₁, rfl⟩)))
            (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (swarmModelMeridianA_framing_subset_ball2 ⟨p₂, rfl⟩))) hEqSc
        · simp only [hjb, ↓reduceIte] at hEqSc
          exact swarmMeridianB_handle_injective <| hInj4
            (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (swarmModelMeridianB_framing_subset_ball2 ⟨p₁, rfl⟩)))
            (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (swarmModelMeridianB_framing_subset_ball2 ⟨p₂, rfl⟩))) hEqSc
      have hu12 : u₁ = u₂ := by
        apply Subtype.ext
        exact swarmPuncDiskDiffeo2D.toEquiv.injective (congrArg (fun p : StandardHandle => p.1.1) hp12)
      have ho12 : F.offset a₁ = F.offset a₂ :=
        SwarmV5.swarmCapOffset_injective (congrArg (fun p : StandardHandle => p.2.1) hp12)
      have hl12 : F.label a₁ = F.label a₂ := by
        rw [hfl₁, hfl₂]; subst hk; congr 1
        rw [extra05_capIndex_eq_bool Qv k₂ j₁, extra05_capIndex_eq_bool Qv k₂ j₂, hb]
      exact hne' (Prod.ext hl12 (Prod.ext hu12 ho12))
  exact ⟨hOne a b u v hne heq, hOne b a v u hne.symm heq.symm⟩

/-- **UNCONDITIONAL CLOSURE OF `Sub2.3` (`swarmP1AExtra_sub2_3_slabCupRetraction_extraFull_uncond`)**:
Simultaneously clears all continuous filling discs off `extra05_bodyAndNeckSlabObs Qv` at
`extra05_r1SlabClearRadius η_fill` via `v6attack_disc_clear_all_neckAndSlabs` (`49,211`). -/
theorem swarmP1AExtra_sub2_3_slabCupRetraction_extraFull_uncond :
    P1AExtraSub2_3_SlabCupRetraction SwarmP1AStage3ExtraFullPred := by
  classical
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull ε F pair
  have hSlab_disj_bodyObs (k : Qv.Q.S.κ) :
      Disjoint (v6attack_capBOuterSlab Qv k \ (Qv.Q.transverseSurface k).body.thickening)
        Qv.Q.bodyObstacle_v4 := by
    rw [Set.disjoint_left]; rintro x ⟨⟨_, ⟨p, ⟨hp_half, _⟩, rfl⟩, rfl⟩, hxNotBody⟩ hxObs
    let jB := extra05_capBIdx Qv k
    have hmem : (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p) ∈
        Set.range (preparedCapFraming (Qv.Q.transverseSurface k) jB) :=
      ⟨p, Qv.capB_matches_model_collar k p hp_half⟩
    rcases hxObs with (hK | hCol) | hBP
    · rcases hmem with ⟨q, hq⟩; rw [← Qv.capSmooth_eq k jB] at hq
      exact Set.disjoint_left.mp (Qv.capSmooth k jB).disc.disjoint_K ⟨q, hq⟩ hK
    · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
      exact Set.disjoint_left.mp (Qv.Q.transverse_full_collar_clear k m)
        (Or.inr (Set.mem_iUnion.mpr ⟨(0 : Fin 1).cast (Qv.Q.genus_one k).symm, hmem⟩))
        (Set.image_subset_range _ _ hm)
    · rcases Set.mem_iUnion.mp hBP with ⟨m, hB | hP⟩
      · by_cases hkm : k = m
        · subst hkm; exact hxNotBody hB
        · exact Set.disjoint_left.mp (Qv.cap_foreign_body_clear k m hkm jB) hmem hB
      · exact Set.disjoint_left.mp (Qv.cap_puncture_clear k m jB) hmem hP
  have hInner_not_slab : ∀ (a : F.Idx) (u : ClosedD2) (k : Qv.Q.S.κ),
      ‖(u : Euc 2)‖ < 1 / 2 → (F.cap a).disc.core u ∉ v6attack_capBOuterSlab Qv k := by
    intro a u k hu ⟨_, ⟨q, hq, rfl⟩, hEq⟩
    rw [extra05_parSubCap_core_as_framing Qv F a u] at hEq
    let φu : ClosedD2 := ⟨swarmPuncDiskDiffeo2D.toEquiv u.1,
      by rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]; exact mem_closedBall_zero_iff.mp u.2⟩
    let w : ClosedD2 := ⟨SwarmV5.swarmCapOffset (F.offset a),
      by rw [mem_closedBall_zero_iff, SwarmV5.swarmCapOffset_norm]; linarith [F.offset_le a]⟩
    have hφ_lt : ‖(φu : Euc 2)‖ < 1 / 2 := by
      change ‖swarmPuncDiskDiffeo2D.toEquiv u.1‖ < 1 / 2
      rw [norm_swarmPuncDiskDiffeo2D]; exact hu
    have hj := extra05_capIndex_eq_bool Qv (F.label a).1 (F.label a).2
    refine hFull.cap_outer_meridian_disj (F.label a).1 k (F.label a).2.isRight true (φu, w)
      (Or.inr hφ_lt) ⟨swarmModelMeridianB.framing q, ⟨q, hq.1, rfl⟩, ?_⟩
    rw [← hj]; exact hEq
  have hRetract : ∀ (a b : F.Idx)
      (p : {p : ClosedD2 × ClosedD2 |
        (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
        (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
      ∃ D' : C(ClosedD2, M),
        (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) =
          whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
            p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
            ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
        Disjoint (Set.range D') (extra05_bodyAndNeckSlabObs Qv) ∧
        HasControlDiameter r (extra05_r1SlabClearRadius η_fill) (Set.range D') := by
    intro a b p
    obtain ⟨D, hD_bdry, hD_obs, hD_small⟩ := (pair a b).fill p
    obtain ⟨hp1, hp2⟩ := extra05_parSubCap_hit_inner hFull F p.2.1 p.2.2
    obtain ⟨hq1, hq2⟩ := extra05_parSubCap_hit_inner hFull F ((pair a b).inv p).2.1 ((pair a b).inv p).2.2
    have hD_bdry_slab (k : Qv.Q.S.κ) :
        Disjoint (Set.range (D ∘ boundaryS1ToD2)) (v6attack_capBOuterSlab Qv k) := by
      have heq : (D ∘ boundaryS1ToD2 : BoundaryS1 → M) =
          whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
            p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
            ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) := funext hD_bdry
      rw [heq]
      exact extra05_whitneySegLoop_inner_disj
        ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) hp1 hq1 hp2 hq2
        (fun u hu => hInner_not_slab a u k hu) (fun v hv => hInner_not_slab b v k hv)
    obtain ⟨D', hbd', hclr_ns, hobs', hsm'⟩ :=
      v6attack_disc_clear_all_neckAndSlabs Qv hLift hFull.toV6AttackExtra
        Qv.swarm_bodyObstacle_v4_closed Subset.rfl hSlab_disj_bodyObs
        (fun _ => le_rfl) (extra05_pieceTwoRound_le_chain3_r1SlabClear η_fill)
        D hD_obs hD_bdry_slab hD_small
    exact ⟨D', fun z => (hbd' z).trans (hD_bdry z),
      Disjoint.union_right hobs' (disjoint_iUnion_right.mpr hclr_ns), hsm'⟩
  choose D' hD'_bdry hD'_disj hD'_small using hRetract
  exact extra05_filled_disc_union_closed Qv F pair D' hD'_bdry hD'_disj hD'_small

end Sub2_3_Closure

section CombinedReductionCorollaries

/-- **`Sub2` (`ExtraFull`) reduced strictly to 2 open sublemmas (`Sub2.4 + Sub2.5`)**:
`Sub2.1`, `Sub2.2`, and `Sub2.3` are unconditionally discharged above! -/
theorem swarmP1AExtra_sub2_extraFull_of_sub2_45
    (h24 : P1AExtraSub2_4_Round1CapSeparation SwarmP1AStage3ExtraFullPred)
    (h25 : P1AExtraSub2_5_WideShellTubedBranches SwarmP1AStage3ExtraFullPred) :
    P1AStage4Sub2_Round1BranchHandoff SwarmP1AStage3ExtraFullPred SwarmP1AExtraCanonicalInv2 :=
  swarmP1AExtra_sub2_extraFull_of_sublemmas {
    sub2_1_outwardCaps := swarmP1AExtra_sub2_1_outwardCaps_extraFull_uncond
    sub2_2_nativeFill := swarmP1AExtra_sub2_2_nativeScaleFill_uncond
    sub2_3_slabRetract := swarmP1AExtra_sub2_3_slabCupRetraction_extraFull_uncond
    sub2_4_round1Sep := h24
    sub2_5_wideShell := h25
  }

/-- **End-to-End Frontier #3 Reduction → Untouched Frozen `hP1A_v3` (4/9 Sublemmas CLOSED!)**:
Unconditionally discharges Frontier #2 (`ExtraFull`), Stage-4 `Sub1/4/5/6`, `Sub2.1`, `Sub2.2`,
`Sub2.3`, and `Sub3.4`; only the 5 genuine geometric sublemmas (`Sub2.4`, `Sub2.5`, `Sub3.1`,
`Sub3.2`, `Sub3.3`) remain! -/
theorem swarmP1AExtra_hP1A_v3_of_5_open_2ndLevel_extraFull
    (h24 : P1AExtraSub2_4_Round1CapSeparation SwarmP1AStage3ExtraFullPred)
    (h25 : P1AExtraSub2_5_WideShellTubedBranches SwarmP1AStage3ExtraFullPred)
    (h31 : P1AExtraSub3_1_SecondSphereFactory SwarmP1AStage3ExtraFullPred)
    (h32 : P1AExtraSub3_2_Round2TubedWhitneyDiscs SwarmP1AStage3ExtraFullPred)
    (h33 : P1AExtraSub3_3_SimultaneousPushOffAndMove SwarmP1AStage3ExtraFullPred) :
    Poincare4DModern.Core.hP1A_v3 :=
  swarmP1AExtra_hP1A_v3_of_sub2_sub3_extraFull
    (swarmP1AExtra_sub2_extraFull_of_sub2_45 h24 h25)
    (swarmP1AExtra_sub3_of_sub3_123 h31 h32 h33)

end CombinedReductionCorollaries

#print axioms extra05_canonicalCapB_inner_clear_neckSlab
#print axioms swarmP1AExtra_sub2_1_outwardCaps_extraFull_uncond
#print axioms swarmP1AExtra_sub2_2_nativeScaleFill_uncond
#print axioms swarmP1AExtra_sub2_3_slabCupRetraction_extraFull_uncond
#print axioms swarmP1AExtra_sub2_extraFull_of_sub2_45
#print axioms swarmP1AExtra_hP1A_v3_of_5_open_2ndLevel_extraFull

end Poincare4DModern.Core
