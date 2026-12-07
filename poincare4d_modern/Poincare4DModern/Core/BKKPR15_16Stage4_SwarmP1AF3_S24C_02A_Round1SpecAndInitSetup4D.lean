import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_01B_Round1Spheres4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_01_SpecAndTransv4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_02_TopCapTransferAndAssembler4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_03_GeneralPositionAndOuterClear4D

/-!
# Frontier #3 Stage-4 `Sub2.4` Accelerator — Module 02A: V2 Separation Spec & Initial Native-Scale Setup
(`BKKPR15_16Stage4_SwarmP1AF3_S24C_02A_Round1SpecAndInitSetup4D`)

Establishes:
1. **`S24CRound1SeparatedCapsGen` / `S24CRound1SeparatedCaps`**: the complete, obstruction-free V2
   Round-1 cap-separation output structure aligned with `V0_01B` (`v0Stage4Obs`, `V0ValidCapBV2`,
   `v0ModelArchedCrescent`, `s24cParTorusShellUnion`, `extra05_r1WhitRadius`, exact outer collar
   agreement of `M_A1/M_B1` on `{r_col_M k ≤ ‖p.1‖}` with `r_col_M k < 1/2`, and exact outer collar
   agreement of `C_parA/C_parB` on `{1/2 ≤ ‖p.1‖}`).
2. **`s24c_twoOffset_inner_thresh`**: compactness + `disc_framing_uniform_local_inj_v3` threshold
   ensuring ANY two small normal offsets `(w₁, w₂)` on `outA k` or `outB k` have all off-diagonal
   intersections strictly inside `{‖u‖ < 1/2 ∧ ‖v‖ < 1/2}`.
3. **`s24cStage1ZExtra` & `S24CRound1InitData` & `s24c_exists_round1_initSetup`**:
   Unconditionally chooses `(outCaps, probe, ε_r1)` (`Z_extra := outCaps.carrierUnion ∪ probe.Z_probe ∪ s24cAngZoneUnion`)
   so that EVERY `Z_extra`-clear Stage-1 handoff `S1` within `ε_r1` yields:
   - initial base caps `(M_A0, M_B0) := (outCaps.clean.capA, outCaps.clean.capB)` and boundary-cast
     parallel subcaps `C_par0 x` (`x : SwarmOblig2BParBranchIdx S1 hG_eq`), all at `sub24_r1PreSlab2`,
   - ALL pairwise intersections (self & cross, `M_0` & `C_par0`) strictly inside `{‖u‖ < 1/2 ∧ ‖v‖ < 1/2}`,
   - ALL `(M_0, M_0)` and `(C_par0 x, M_0)` hits finite, transverse, and paired by a
     `SwarmFilledPairing r (sub24_r1SlabQuarter η_fill) (extra05_bodyAndNeckSlabObs Qv)` inside a
     single closed `Z_fill_slab` disjoint from `extra05_bodyAndNeckSlabObs Qv`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

/-! ## Section 1: Authoritative V2 `Sub2.4` Output Structure -/

section S24CSpec

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Free-radius V2 Round-1 cap-separation output structure aligned with `V0_01B` (`V0Round1WitnessV2`). -/
structure S24CRound1SeparatedCapsGen
    {η : ControlRadius} (η_sep η_cap : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (oc : F3S2ExtraFullOutwardCapsGen η_cap Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Type where
  hG_eq : ∀ k : Qv.Q.S.κ, (S1.T k).stage.toThickened.genus = (S1.C k).g
  M_A1 : ∀ k : Qv.Q.S.κ,
    SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k))
  M_B1 : ∀ k : Qv.Q.S.κ,
    SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k))
  r_col_M : Qv.Q.S.κ → ℝ
  hr_col_M : ∀ k, 0 < r_col_M k ∧ r_col_M k < 1 / 2
  hMA1_collar : ∀ k (p : StandardHandle), r_col_M k ≤ ‖(p.1 : Euc 2)‖ →
    (M_A1 k).disc.framing p = (oc.clean.capA k).disc.framing p
  hMB1_collar : ∀ k (p : StandardHandle), r_col_M k ≤ ‖(p.1 : Euc 2)‖ →
    (M_B1 k).disc.framing p = (oc.clean.capB k).disc.framing p
  hMA1_small : ∀ k, HasControlDiameter r η_sep (Set.range (M_A1 k).disc.framing)
  validMB1 : V0ValidCapBV2 Qv hLift η_sep M_B1
  hMA1_core_clear_neckSlab : ∀ k m,
    Disjoint (Set.range (M_A1 k).disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)
  hMA1_inner_clear_crescent : ∀ k m,
    Disjoint ((M_A1 k).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
      ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)
  hMB1_inner_clear_crescent : ∀ k m,
    Disjoint ((M_B1 k).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
      ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)
  hMA1_inner_clear_capBdy : ∀ k m,
    Disjoint ((M_A1 k).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)
  hMB1_inner_clear_capBdy : ∀ k m,
    Disjoint ((M_B1 k).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)
  hMA1_open_clear_parShell : ∀ k,
    Disjoint ((M_A1 k).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2}) (s24cParTorusShellUnion Qv)
  hMB1_open_clear_parShell : ∀ k,
    Disjoint ((M_B1 k).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2}) (s24cParTorusShellUnion Qv)
  hM1_clear_stage1Tor : ∀ k l j,
    Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (Set.range (M_A1 k).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv k (M_B1 k))
  hM1_clear_retBase : ∀ k l,
    Disjoint (S1.B.swarmRetainedBase S1.ρ l)
      (Set.range (M_A1 k).disc.core ∪ Set.range (M_B1 k).disc.core)
  hMA1_finDP : ∀ k, (M_A1 k).disc.doublePoints.Finite
  hMB1_finDP : ∀ k, (M_B1 k).disc.doublePoints.Finite
  hMB1_finCross : ∀ k l, k ≠ l →
    {uv : ClosedD2 × ClosedD2 | (M_B1 k).disc.core uv.1 = (M_B1 l).disc.core uv.2}.Finite
  hM1_hit_inner : ∀ (k m : Qv.Q.S.κ) (isB : Bool) (u v : ClosedD2),
    let f := if isB then (M_B1 k).disc.core else (M_A1 k).disc.core
    ((k, isB), u) ≠ ((m, true), v) →
    f u = (M_B1 m).disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2
  hM1_hit_transv : ∀ (k m : Qv.Q.S.κ) (isB : Bool) (u v : ClosedD2),
    let d := if isB then discCoreMap4D (M_B1 k).disc else discCoreMap4D (M_A1 k).disc
    let f := if isB then (M_B1 k).disc.core else (M_A1 k).disc.core
    ((k, isB), u) ≠ ((m, true), v) →
    f u = (M_B1 m).disc.core v →
      IsManifoldTransverseAt 4 d (discCoreMap4D (M_B1 m).disc) u.1 v.1
  Z_fill_sep : Set M
  hZfill_closed : IsClosed Z_fill_sep
  hZfill_disj : Disjoint Z_fill_sep (v0Stage4Obs Qv)
  hM1_pair : ∀ (k m : Qv.Q.S.κ) (isB : Bool),
    let f := if isB then (M_B1 k).disc.core else (M_A1 k).disc.core
    let d := if isB then discCoreMap4D (M_B1 k).disc else discCoreMap4D (M_A1 k).disc
    ∃ A : SwarmV5.SwarmFilledPairing r η_sep (v0Stage4Obs Qv) f (M_B1 m).disc.core
      {p : ClosedD2 × ClosedD2 | ((k, isB), p.1) ≠ ((m, true), p.2) ∧ f p.1 = (M_B1 m).disc.core p.2}
      (fun p => manifoldTransverseSign4D P.orient d (discCoreMap4D (M_B1 m).disc) p.1.1 p.2.1),
      ∀ p, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop f (M_B1 m).disc.core p.1.1 (A.inv p).1.1 p.1.2 (A.inv p).1.2
            (A.hit p) (A.hit (A.inv p)) z) ∧
        Set.range D ⊆ Z_fill_sep ∧ HasControlDiameter r η_sep (Set.range D)
  C_parA : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
    S1.isParTorus k (j.cast (hG_eq k)) →
      SmoothCap4D ((S1.T k).stage.toThickened.basisA j)
  C_parB : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
    S1.isParTorus k (j.cast (hG_eq k)) →
      SmoothCap4D ((S1.T k).stage.toThickened.basisB j)
  hCparA_collar : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (hG_eq k))) (p : StandardHandle),
    (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (C_parA k j h).disc.framing p = (s2bModelParSubCapA oc S1 h).disc.framing p
  hCparB_collar : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (hG_eq k))) (p : StandardHandle),
    (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (C_parB k j h).disc.framing p = (s2bModelParSubCapB oc S1 h).disc.framing p
  hCpar_small : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (hG_eq k))),
    HasControlDiameter r η_sep (Set.range (C_parA k j h).disc.framing) ∧
    HasControlDiameter r η_sep (Set.range (C_parB k j h).disc.framing)
  hCpar_finDP : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (hG_eq k))),
    (C_parA k j h).disc.doublePoints.Finite ∧ (C_parB k j h).disc.doublePoints.Finite
  hCpar_disj_M1 : ∀ (k m : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (hG_eq k))),
    Disjoint (Set.range (C_parA k j h).disc.core)
      (Set.range (M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (M_B1 m)) ∧
    Disjoint (Set.range (C_parB k j h).disc.core)
      (Set.range (M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (M_B1 m))
  hCpar_open_disj_S1 : ∀ (k l : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (hG_eq k))),
    Disjoint ((C_parA k j h).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      (S1.T l).stage.toThickened.thickening ∧
    Disjoint ((C_parB k j h).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      (S1.T l).stage.toThickened.thickening
  hCpar_core_disj_ext : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (hG_eq k))),
    Disjoint (Set.range (C_parA k j h).disc.core) (f3s2ExtAndExactObstacle S1 k) ∧
    Disjoint (Set.range (C_parB k j h).disc.core) (f3s2ExtAndExactObstacle S1 k)
  hCpar_open_disj_stage4Obs : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (hG_eq k))),
    Disjoint ((C_parA k j h).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2}) (v0Stage4Obs Qv) ∧
    Disjoint ((C_parB k j h).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2}) (v0Stage4Obs Qv)
  hCpar_core_disj_crescent : ∀ (k m : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (hG_eq k))),
    Disjoint (Set.range (C_parA k j h).disc.core)
      ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent) ∧
    Disjoint (Set.range (C_parB k j h).disc.core)
      ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)
  hCpar_open_disj_parShell : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (hG_eq k))),
    Disjoint ((C_parA k j h).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      (s24cParTorusShellUnion Qv) ∧
    Disjoint ((C_parB k j h).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      (s24cParTorusShellUnion Qv)

/-- Native-scale alias for `S24CRound1SeparatedCapsGen` at `extra05_r1WhitRadius η_fill`. -/
abbrev S24CRound1SeparatedCaps
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (oc : F3S2ExtraFullOutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Type :=
  S24CRound1SeparatedCapsGen (extra05_r1WhitRadius η_fill) (extra05_r1CapRadius η_fill) Qv hLift oc S1

end S24CSpec

/-! ## Section 2: Two-Offset Inner-Hit Threshold & Stage-1 Initial Setup -/

section InitSetup

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
/-- Compactness + `disc_framing_uniform_local_inj_v3`: if all self-double points of `C` lie in
`{‖u‖ < 1/2 ∧ ‖v‖ < 1/2}`, then for all sufficiently small normal offsets `‖w₁‖, ‖w₂‖ < ε`,
EVERY off-diagonal hit `C.disc.framing (u, w₁) = C.disc.framing (v, w₂)` (with `(u, w₁) ≠ (v, w₂)`)
lies strictly inside `{‖u‖ < 1/2 ∧ ‖v‖ < 1/2}`! -/
theorem s24c_twoOffset_inner_thresh
    {K₁ : Set M} {b₁ : FramedDiskBoundary M K₁} (C : SmoothCap4D b₁)
    (hInner : ∀ u v : ClosedD2, u ≠ v → C.disc.core u = C.disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      ∀ (w₁ w₂ : ClosedD2), ‖(w₁ : Euc 2)‖ < ε → ‖(w₂ : Euc 2)‖ < ε →
        ∀ u v : ClosedD2, (u, w₁) ≠ (v, w₂) →
          C.disc.framing (u, w₁) = C.disc.framing (v, w₂) →
            ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2 := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  obtain ⟨δ_inj, ε_inj, hδ_pos, hε_pos, hε_le, hinj⟩ := disc_framing_uniform_local_inj_v3 C.disc
  let K_out : Set (ClosedD2 × ClosedD2) :=
    {p | δ_inj ≤ ‖(p.1 : Euc 2) - (p.2 : Euc 2)‖ ∧
      ((1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∨ (1 / 2 : ℝ) ≤ ‖(p.2 : Euc 2)‖)}
  have hK_cpt : IsCompact K_out :=
    ((isClosed_le continuous_const
        ((continuous_subtype_val.comp continuous_fst).sub
          (continuous_subtype_val.comp continuous_snd)).norm).inter
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).union
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd).norm))).isCompact
  have hdisj : ∀ p ∈ K_out, C.disc.core p.1 ≠ C.disc.core p.2 := fun p hp hEq => by
    have hne : p.1 ≠ p.2 := fun h => by
      have h0 : ‖(p.1 : Euc 2) - (p.2 : Euc 2)‖ = 0 := by rw [h, sub_self, norm_zero]
      linarith [hp.1]
    obtain ⟨h1, h2⟩ := hInner p.1 p.2 hne hEq
    rcases hp.2 with h | h <;> linarith
  have hFar : ∃ ε_far : ℝ, 0 < ε_far ∧ ε_far ≤ 1 / 4 ∧
      ∀ (w₁ w₂ : ClosedD2), ‖(w₁ : Euc 2)‖ < ε_far → ‖(w₂ : Euc 2)‖ < ε_far →
        ∀ p ∈ K_out, C.disc.framing (p.1, w₁) ≠ C.disc.framing (p.2, w₂) := by
    by_cases hne : K_out.Nonempty
    · let f : ClosedD2 × ClosedD2 → ℝ := fun p => dist (C.disc.core p.1) (C.disc.core p.2)
      have hf_cont : Continuous f :=
        (C.disc.core.continuous.comp continuous_fst).dist (C.disc.core.continuous.comp continuous_snd)
      obtain ⟨p₀, hp₀, hmin⟩ := hK_cpt.exists_isMinOn hne hf_cont.continuousOn
      have hd0 : 0 < f p₀ := dist_pos.mpr (hdisj p₀ hp₀)
      have hUC : UniformContinuous (fun q : ClosedD2 × ClosedD2 => C.disc.framing (q.1, q.2)) :=
        CompactSpace.uniformContinuous_of_continuous C.disc.framing.continuous
      rw [Metric.uniformContinuous_iff] at hUC
      obtain ⟨δ, hδ0, hδ⟩ := hUC (f p₀ / 3) (by positivity)
      refine ⟨min δ (1 / 4), lt_min hδ0 (by norm_num), min_le_right _ _,
        fun w₁ w₂ hw₁ hw₂ p hp hEq => ?_⟩
      let zD : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
      have hd1 : dist (C.disc.framing (p.1, w₁)) (C.disc.core p.1) < f p₀ / 3 := by
        change dist (C.disc.framing (p.1, w₁)) (C.disc.framing (p.1, zD)) < f p₀ / 3
        refine @hδ (p.1, w₁) (p.1, zD) ?_
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        change dist (w₁ : Euc 2) 0 < δ; rw [dist_zero_right]
        exact hw₁.trans_le (min_le_left _ _)
      have hd2 : dist (C.disc.framing (p.2, w₂)) (C.disc.core p.2) < f p₀ / 3 := by
        change dist (C.disc.framing (p.2, w₂)) (C.disc.framing (p.2, zD)) < f p₀ / 3
        refine @hδ (p.2, w₂) (p.2, zD) ?_
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        change dist (w₂ : Euc 2) 0 < δ; rw [dist_zero_right]
        exact hw₂.trans_le (min_le_left _ _)
      have htri := dist_triangle (C.disc.core p.1) (C.disc.framing (p.1, w₁)) (C.disc.core p.2)
      rw [dist_comm (C.disc.core p.1) (C.disc.framing (p.1, w₁))] at htri
      rw [hEq] at htri hd1
      have hle : f p₀ ≤ dist (C.disc.core p.1) (C.disc.core p.2) := hmin hp
      linarith only [hd1, hd2, htri, hle, hd0]
    · exact ⟨1 / 4, by norm_num, le_rfl, fun _ _ _ _ p hp _ => hne ⟨p, hp⟩⟩
  obtain ⟨ε_far, hεf0, hεf_le, hfar⟩ := hFar
  refine ⟨min ε_inj ε_far, lt_min hε_pos hεf0, (min_le_left _ _).trans hε_le,
    fun w₁ w₂ hw₁ hw₂ u v hne hEq => ?_⟩
  have hge_inj : δ_inj ≤ ‖(u : Euc 2) - (v : Euc 2)‖ := by
    by_contra hlt
    have hEq' : C.disc.extMap (euc2ProdToEuc4 (u.1, w₁.1)) = C.disc.extMap (euc2ProdToEuc4 (v.1, w₂.1)) := by
      rw [← C.disc.extMap_eq (u, w₁), ← C.disc.extMap_eq (v, w₂)] at hEq; exact hEq
    have hne' : u ≠ v ∨ w₁.1 ≠ w₂.1 := by
      by_cases huv : u = v
      · right; intro hw; exact hne (Prod.ext huv (Subtype.ext hw))
      · exact Or.inl huv
    exact hinj u v w₁.1 w₂.1 (not_le.mp hlt)
      (hw₁.trans_le (min_le_left _ _)) (hw₂.trans_le (min_le_left _ _)) hne' hEq'
  by_contra hnot
  have hp_mem : (u, v) ∈ K_out := by
    refine ⟨hge_inj, ?_⟩
    by_cases h1 : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖
    · exact Or.inl h1
    · right; by_contra h2; exact hnot ⟨not_le.mp h1, not_le.mp h2⟩
  exact hfar w₁ w₂ (hw₁.trans_le (min_le_right _ _)) (hw₂.trans_le (min_le_right _ _)) (u, v) hp_mem hEq

/-- Closed Stage-1 obstacle `Z_extra` combining outward caps, foreign-base probe, and angular zone. -/
def s24cStage1ZExtra
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift) : Set M :=
  outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ s24cAngZoneUnion Qv

lemma s24cStage1ZExtra_props
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift) :
    IsClosed (s24cStage1ZExtra outCaps probe) ∧
    (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) (s24cStage1ZExtra outCaps probe)) ∧
    (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) (s24cStage1ZExtra outCaps probe)) := by
  refine ⟨(outCaps.toF3S2.carrierUnion_closed.union probe.hClosed).union
      (s24cAngZoneUnion_isClosed Qv hFull.cornerChart_lf), fun k => ?_, fun k => ?_⟩
  · refine Disjoint.union_right (Disjoint.union_right ?_ (probe.hDisj_whitney k))
      (s24cAngZoneUnion_disj_whitney Qv hLift k)
    refine disjoint_iUnion_right.mpr fun m => Disjoint.union_right ?_ ?_
    · exact (outCaps.toF3S2.clean.capA_disj_whitney m k).symm
    · exact (outCaps.toF3S2.clean.capB_disj_whitney m k).symm
  · refine Disjoint.union_right (Disjoint.union_right ?_ (probe.hDisj_collar k))
      (s24cAngZoneUnion_disj_collar Qv hLift k)
    refine disjoint_iUnion_right.mpr fun m => Disjoint.union_right ?_ ?_
    · exact (outCaps.toF3S2.clean.capA_disj_collar m k).symm
    · exact (outCaps.toF3S2.clean.capB_disj_collar m k).symm

/-- Unified base-cap label `(k, isB) : Qv.Q.S.κ × Bool` (`false = M_A`, `true = M_B`). -/
abbrev S24CBaseCapIdx
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) : Type :=
  Qv.Q.S.κ × Bool

/-- Boundary of base cap `(k, isB)`. -/
def s24cBaseCapBdy
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (m : S24CBaseCapIdx Qv) :
    FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F') :=
  preparedCapBoundary (Qv.Q.transverseSurface m.1)
    (if m.2 then extra05_capBIdx Qv m.1 else extra05_capAIdx Qv m.1)

/-- Initial base cap `M_0 m` (`outA` for `false`, `outB` for `true`). -/
def s24cInitBaseCap
    {η η_cap : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (oc : F3S2ExtraFullOutwardCapsGen η_cap Qv hLift) (m : S24CBaseCapIdx Qv) :
    SmoothCap4D (s24cBaseCapBdy Qv m) :=
  match m with
  | (k, false) => oc.clean.capA k
  | (k, true) => oc.clean.capB k

/-- Initial Stage-1 parallel caps, native slab-cleared pairings, and all Stage-0 invariants
before the `R = 1/2` Sard cleaning sweep. -/
structure S24CRound1InitDataGen
    {η : ControlRadius} (η_cap η_pre2 η_slabQ : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Type where
  hG_eq : ∀ k : Qv.Q.S.κ, (S1.T k).stage.toThickened.genus = (S1.C k).g
  C_par0 : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq,
    SmoothCap4D (s2bBranchBdy S1 hG_eq x)
  hCpar0_framing_eq : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq,
    (C_par0 x).disc.framing =
      match x with
      | ⟨_, ⟨.inl _, h⟩⟩ => (s2bModelParSubCapA outCaps.toF3S2 S1 h).disc.framing
      | ⟨_, ⟨.inr _, h⟩⟩ => (s2bModelParSubCapB outCaps.toF3S2 S1 h).disc.framing
  hCpar0_small : ∀ x, HasControlDiameter r η_pre2 (Set.range (C_par0 x).disc.framing)
  hCpar0_self_inner : ∀ x (u v : ClosedD2), u ≠ v →
    (C_par0 x).disc.core u = (C_par0 x).disc.core v → ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2
  hCpar0_cross_inner : ∀ x y (u v : ClosedD2), x ≠ y →
    (C_par0 x).disc.core u = (C_par0 y).disc.core v → ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2
  hCpar0_M0_inner : ∀ x m (u v : ClosedD2),
    (C_par0 x).disc.core u = (s24cInitBaseCap outCaps.toF3S2 m).disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2
  hCpar0_M0_transv : ∀ x m (u v : ClosedD2),
    (C_par0 x).disc.core u = (s24cInitBaseCap outCaps.toF3S2 m).disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D (C_par0 x).disc)
        (discCoreMap4D (s24cInitBaseCap outCaps.toF3S2 m).disc) u.1 v.1
  hM0_hit_inner : ∀ m₁ m₂ (u v : ClosedD2), (m₁, u) ≠ (m₂, v) →
    (s24cInitBaseCap outCaps.toF3S2 m₁).disc.core u = (s24cInitBaseCap outCaps.toF3S2 m₂).disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2
  hM0_hit_transv : ∀ m₁ m₂ (u v : ClosedD2), (m₁, u) ≠ (m₂, v) →
    (s24cInitBaseCap outCaps.toF3S2 m₁).disc.core u = (s24cInitBaseCap outCaps.toF3S2 m₂).disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D (s24cInitBaseCap outCaps.toF3S2 m₁).disc)
        (discCoreMap4D (s24cInitBaseCap outCaps.toF3S2 m₂).disc) u.1 v.1
  hCpar0_bdy_disj : ∀ x y, x ≠ y →
    Disjoint (Set.range (C_par0 x).disc.framing) (Set.range (s2bBranchBdy S1 hG_eq y).map)
  hCpar0_open_disj_S1 : ∀ x l,
    Disjoint ((C_par0 x).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      (S1.T l).stage.toThickened.thickening
  hCpar0_core_disj_ext : ∀ x,
    Disjoint (Set.range (C_par0 x).disc.core) (f3s2ExtAndExactObstacle S1 x.1)
  hCpar0_open_disj_stage4Obs : ∀ x,
    Disjoint ((C_par0 x).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2}) (v0Stage4Obs Qv)
  hCpar0_core_disj_crescent : ∀ x m,
    Disjoint (Set.range (C_par0 x).disc.core)
      ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)
  hCpar0_open_disj_parShell : ∀ x,
    Disjoint ((C_par0 x).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      (s24cParTorusShellUnion Qv)
  Z_fill_slab : Set M
  hZslab_closed : IsClosed Z_fill_slab
  hZslab_disj : Disjoint Z_fill_slab (extra05_bodyAndNeckSlabObs Qv)
  pair_par_M0 : ∀ x m,
    SwarmV5.SwarmFilledPairing r η_slabQ (extra05_bodyAndNeckSlabObs Qv)
      (C_par0 x).disc.core (s24cInitBaseCap outCaps.toF3S2 m).disc.core
      {p : ClosedD2 × ClosedD2 | (C_par0 x).disc.core p.1 = (s24cInitBaseCap outCaps.toF3S2 m).disc.core p.2}
      (fun p => manifoldTransverseSign4D P.orient (discCoreMap4D (C_par0 x).disc)
        (discCoreMap4D (s24cInitBaseCap outCaps.toF3S2 m).disc) p.1.1 p.2.1)
  pair_M0_M0 : ∀ m₁ m₂,
    SwarmV5.SwarmFilledPairing r η_slabQ (extra05_bodyAndNeckSlabObs Qv)
      (s24cInitBaseCap outCaps.toF3S2 m₁).disc.core (s24cInitBaseCap outCaps.toF3S2 m₂).disc.core
      {p : ClosedD2 × ClosedD2 | (m₁, p.1) ≠ (m₂, p.2) ∧
        (s24cInitBaseCap outCaps.toF3S2 m₁).disc.core p.1 = (s24cInitBaseCap outCaps.toF3S2 m₂).disc.core p.2}
      (fun p => manifoldTransverseSign4D P.orient (discCoreMap4D (s24cInitBaseCap outCaps.toF3S2 m₁).disc)
        (discCoreMap4D (s24cInitBaseCap outCaps.toF3S2 m₂).disc) p.1.1 p.2.1)
  fill_M0_in_Zslab : ∀ m₁ m₂ p,
    ∃ D : C(ClosedD2, M),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
        whitneySegLoop (s24cInitBaseCap outCaps.toF3S2 m₁).disc.core
          (s24cInitBaseCap outCaps.toF3S2 m₂).disc.core
          p.1.1 ((pair_M0_M0 m₁ m₂).inv p).1.1 p.1.2 ((pair_M0_M0 m₁ m₂).inv p).1.2
          ((pair_M0_M0 m₁ m₂).hit p) ((pair_M0_M0 m₁ m₂).hit ((pair_M0_M0 m₁ m₂).inv p)) z) ∧
      Set.range D ⊆ Z_fill_slab ∧ HasControlDiameter r η_slabQ (Set.range D)

/-- Native-scale alias for `S24CRound1InitDataGen`. -/
abbrev S24CRound1InitData
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Type :=
  S24CRound1InitDataGen (extra05_r1CapRadius η_fill) (sub24_r1PreSlab2 η_fill)
    (sub24_r1SlabQuarter η_fill) Qv hLift outCaps S1

omit [SecondCountableTopology M] in
private lemma s24c_sign_eq_of_eventuallyEq
    (orient : SmoothOrientation4D M) {f₁ f₁' f₂ f₂' : Euc 2 → M} {u v : Euc 2}
    (hf : f₁ =ᶠ[𝓝 u] f₁') (hg : f₂ =ᶠ[𝓝 v] f₂') :
    manifoldTransverseSign4D orient f₁ f₂ u v =
      manifoldTransverseSign4D orient f₁' f₂' u v := by
  have hfeq : f₁ u = f₁' u := hf.eq_of_nhds
  have hfd1 : fderiv ℝ (chartAt Euc4 (f₁' u) ∘ f₁) u = fderiv ℝ (chartAt Euc4 (f₁' u) ∘ f₁') u :=
    (hf.fun_comp (chartAt Euc4 (f₁' u))).fderiv_eq
  have hfd2 : fderiv ℝ (chartAt Euc4 (f₁' u) ∘ f₂) v = fderiv ℝ (chartAt Euc4 (f₁' u) ∘ f₂') v :=
    (hg.fun_comp (chartAt Euc4 (f₁' u))).fderiv_eq
  unfold manifoldTransverseSign4D transverseSign transverseDiffMap
  dsimp only
  rw [hfeq, hfd1, hfd2]

omit [SecondCountableTopology M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma s24c_transv_iff_of_eventuallyEq
    {f₁ f₁' f₂ f₂' : Euc 2 → M} {u v : Euc 2}
    (hf : f₁ =ᶠ[𝓝 u] f₁') (hg : f₂ =ᶠ[𝓝 v] f₂') :
    IsManifoldTransverseAt 4 f₁ f₂ u v ↔ IsManifoldTransverseAt 4 f₁' f₂' u v := by
  have hfeq : f₁ u = f₁' u := hf.eq_of_nhds
  have hgeq : f₂ v = f₂' v := hg.eq_of_nhds
  have hfd1 : fderiv ℝ (chartAt (Euc 4) (f₁' u) ∘ f₁) u = fderiv ℝ (chartAt (Euc 4) (f₁' u) ∘ f₁') u :=
    (hf.fun_comp (chartAt (Euc 4) (f₁' u))).fderiv_eq
  have hfd2 : fderiv ℝ (chartAt (Euc 4) (f₁' u) ∘ f₂) v = fderiv ℝ (chartAt (Euc 4) (f₁' u) ∘ f₂') v :=
    (hg.fun_comp (chartAt (Euc 4) (f₁' u))).fderiv_eq
  unfold IsManifoldTransverseAt
  dsimp only
  rw [hfeq, hgeq, hfd1, hfd2]

private lemma s24c_closedD2Seg_norm_lt_half {u₁ u₂ : ClosedD2}
    (h1 : ‖(u₁ : Euc 2)‖ < 1 / 2) (h2 : ‖(u₂ : Euc 2)‖ < 1 / 2)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖(closedD2Seg u₁ u₂ t ht0 ht1 : Euc 2)‖ < 1 / 2 := by
  change ‖(1 - t) • (u₁ : Euc 2) + t • (u₂ : Euc 2)‖ < 1 / 2
  calc ‖(1 - t) • (u₁ : Euc 2) + t • (u₂ : Euc 2)‖
      ≤ ‖(1 - t) • (u₁ : Euc 2)‖ + ‖t • (u₂ : Euc 2)‖ := norm_add_le _ _
    _ = (1 - t) * ‖(u₁ : Euc 2)‖ + t * ‖(u₂ : Euc 2)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
    _ < (1 - t) * (1 / 2) + t * (1 / 2) := by
        by_cases ht : t = 0
        · subst ht; linarith
        · have ht' : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
          nlinarith
    _ = 1 / 2 := by ring

omit [SecondCountableTopology M] in
private lemma s24c_castBoundary_extMap {K_obs : Set M}
    {b₁ b₂ : FramedDiskBoundary M K_obs} (h : b₁ = b₂) (C : SmoothCap4D b₁) :
    (SwarmV5.swarmGuideCapCastBoundary h C).disc.extMap = C.disc.extMap := by
  subst h; rfl

private def s24cPuncD2 (u : ClosedD2) : ClosedD2 :=
  ⟨swarmPuncDiskDiffeo2D.toEquiv u.1, by
    rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]; exact mem_closedBall_zero_iff.mp u.2⟩

private def s24cOffD2 (o : ℝ) (ho : |o| ≤ 1) : ClosedD2 :=
  ⟨SwarmV5.swarmCapOffset o, by
    rw [mem_closedBall_zero_iff, SwarmV5.swarmCapOffset_norm]; exact ho⟩

private lemma s24c_torusBasisA_mem (p : attachingRegion) :
    torusBasisAMap p ∈ modelPuncturedTorus4D := by
  let φ : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
  let v : ClosedD2 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0, by
    rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩
  refine ⟨((⟨p.1.1.1, p.2⟩, φ), v), ⟨?_, trivial⟩, rfl⟩
  change (1 / 16 : ℝ) ≤ ‖(p.1.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2
  have hφ0 : (φ : Euc 2) 0 = -Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) := by
    simp [φ, rotAngle2D, torusAntiE0]
  have hw0 : |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 0| ≤ 1 / 8 := by
    have h0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
  have hcos : (1 / 2 : ℝ) ≤ Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc 2) 0)
    have hsq : ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw0 2
    linarith
  have hge : 1 ≤ ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 := by
    have h0 : ((φ : Euc 2) - torusBaseE0) 0 = -Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) - 1 := by
      simp [torusBaseE0, hφ0]
    have hle : |((φ : Euc 2) - torusBaseE0) 0| ≤ ‖(φ : Euc 2) - torusBaseE0‖ :=
      Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0
    have h1 : (1 : ℝ) ≤ |((φ : Euc 2) - torusBaseE0) 0| := by
      rw [h0, abs_of_neg (by linarith)]; linarith
    nlinarith
  nlinarith [sq_nonneg ‖(p.1.1 : Euc 2) - torusBaseE0‖]

private lemma s24c_torusBasisB_mem (p : attachingRegion) :
    torusBasisBMap p ∈ modelPuncturedTorus4D := by
  let θ : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
  let v : ClosedD2 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0, by
    rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusAntiE0]⟩
  refine ⟨((θ, ⟨p.1.1.1, p.2⟩), v), ⟨?_, trivial⟩, rfl⟩
  change (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖(p.1.1 : Euc 2) - torusBaseE0‖ ^ 2
  have hθ0 : (θ : Euc 2) 0 = -Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) := by
    simp [θ, rotAngle2D, torusAntiE0]
  have hw0 : |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 0| ≤ 1 / 8 := by
    have h0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
  have hcos : (1 / 2 : ℝ) ≤ Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc 2) 0)
    have hsq : ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw0 2
    linarith
  have hge : 1 ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 := by
    have h0 : ((θ : Euc 2) - torusBaseE0) 0 = -Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) - 1 := by
      simp [torusBaseE0, hθ0]
    have hle : |((θ : Euc 2) - torusBaseE0) 0| ≤ ‖(θ : Euc 2) - torusBaseE0‖ :=
      Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0
    have h1 : (1 : ℝ) ≤ |((θ : Euc 2) - torusBaseE0) 0| := by
      rw [h0, abs_of_neg (by linarith)]; linarith
    nlinarith
  nlinarith [sq_nonneg ‖(p.1.1 : Euc 2) - torusBaseE0‖]

private lemma s24c_torusBasis_disj :
    Disjoint (Set.range torusBasisAMap) (Set.range torusBasisBMap) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hqEq⟩
  have hnorm_eq := congrArg (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) hqEq.symm
  simp only [torusBasisAMap, torusBasisBMap, torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4,
    norm_smul, Real.norm_eq_abs, norm_rotAngle2D, norm_torusAntiE0,
    mem_sphere_zero_iff_norm.mp p.2, mul_one] at hnorm_eq
  have hcp : 0 < Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) := Real.cos_pos_of_mem_Ioo <| by
    have h1 : |(p.1.2 : Euc 2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 1).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, Real.pi_gt_d2]
  have hcq : 0 < Real.cos ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) := Real.cos_pos_of_mem_Ioo <| by
    have h1 : |(q.1.2 : Euc 2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, Real.pi_gt_d2]
  have hvp : (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0) 0 =
      Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) := by simp [rotAngle2D, torusBaseE0]
  have hvq : (rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusAntiE0) 0 =
      -Real.cos ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) := by simp [rotAngle2D, torusAntiE0]
  rw [hvp, hvq, abs_of_pos (by linarith), abs_of_pos (by linarith [Real.cos_le_one ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1)])] at hnorm_eq
  linarith

private lemma s24c_parTorus_disj_crescent_model (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8)
    {w z : Euc4} (hw : w ∈ swarmFullThickTorus4D) (hz : z ∈ v0ModelArchedCrescent) :
    swarmParTorusMap sgn α ρ w ≠ z := fun hEq => by
  have hlt := (swarmParTorusMap_norm_bounds sgn hα0 hα hρ0 hρ hw).2.2.2.1
  have hle := (v0ModelArchedCrescent_bounds hz).2.1
  rw [hEq] at hlt; linarith only [hlt, hle]

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma s24c_transport_filledPairing
    {r : M → HalfLine} {η₁ η₂ : ControlRadius} {Obs₁ Obs₂ Z : Set M}
    {f₁ g₁ f₂ g₂ : C(ClosedD2, M)}
    {S₁ S₂ : Set (ClosedD2 × ClosedD2)}
    {sgn₁ sgn₂ : ClosedD2 × ClosedD2 → ℤ}
    (hS : S₁ = S₂)
    (pF : SwarmV5.SwarmFilledPairing r η₁ Obs₁ f₂ g₂ S₂ sgn₂)
    (hZ_disj : Disjoint Z Obs₂)
    (hFill : ∀ q : S₂, ∃ D' : C(ClosedD2, M),
      (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) =
        whitneySegLoop f₂ g₂ q.1.1 (pF.inv q).1.1 q.1.2 (pF.inv q).1.2 (pF.hit q) (pF.hit (pF.inv q)) z) ∧
      Set.range D' ⊆ Z ∧ HasControlDiameter r η₂ (Set.range D'))
    (hHit₁ : ∀ p : S₁, f₁ p.1.1 = g₁ p.1.2)
    (hSgn : ∀ p : S₁, sgn₁ p.1 = sgn₂ p.1)
    (hf_eq : ∀ {u₁ u₂ : ClosedD2}, (∃ v₁, (u₁, v₁) ∈ S₁) → (∃ v₂, (u₂, v₂) ∈ S₁) →
      ∀ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
        f₁ (closedD2Seg u₁ u₂ t ht0 ht1) = f₂ (closedD2Seg u₁ u₂ t ht0 ht1))
    (hg_eq : ∀ {v₁ v₂ : ClosedD2}, (∃ u₁, (u₁, v₁) ∈ S₁) → (∃ u₂, (u₂, v₂) ∈ S₁) →
      ∀ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
        g₁ (closedD2Seg v₁ v₂ t ht0 ht1) = g₂ (closedD2Seg v₁ v₂ t ht0 ht1)) :
    ∃ A : SwarmV5.SwarmFilledPairing r η₂ Obs₂ f₁ g₁ S₁ sgn₁,
      ∀ p : S₁, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop f₁ g₁ p.1.1 (A.inv p).1.1 p.1.2 (A.inv p).1.2 (A.hit p) (A.hit (A.inv p)) z) ∧
        Set.range D ⊆ Z ∧ HasControlDiameter r η₂ (Set.range D) := by
  subst hS
  have hLoop : ∀ p : S₁, ∀ z : BoundaryS1,
      whitneySegLoop f₂ g₂ p.1.1 (pF.inv p).1.1 p.1.2 (pF.inv p).1.2 (pF.hit p) (pF.hit (pF.inv p)) z =
      whitneySegLoop f₁ g₁ p.1.1 (pF.inv p).1.1 p.1.2 (pF.inv p).1.2 (hHit₁ p) (hHit₁ (pF.inv p)) z := by
    intro p z
    simp only [whitneySegLoop, ContinuousMap.coe_mk]
    split_ifs
    · exact (hf_eq ⟨p.1.2, p.2⟩ ⟨(pF.inv p).1.2, (pF.inv p).2⟩ _ _).symm
    · exact (hg_eq ⟨p.1.1, p.2⟩ ⟨(pF.inv p).1.1, (pF.inv p).2⟩ _ _).symm
  let A : SwarmV5.SwarmFilledPairing r η₂ Obs₂ f₁ g₁ S₁ sgn₁ := {
    finite := pF.finite
    inv := pF.inv
    involutive := pF.involutive
    no_fixed := pF.no_fixed
    sign_abs := fun p => by rw [hSgn p]; exact pF.sign_abs p
    opposite := fun p => by rw [hSgn (pF.inv p), hSgn p]; exact pF.opposite p
    hit := hHit₁
    fill := fun p => by
      obtain ⟨D', hD'_bdy, hD'_sub, hD'_sm⟩ := hFill p
      exact ⟨D', fun z => (hD'_bdy z).trans (hLoop p z), hZ_disj.mono_left hD'_sub, hD'_sm⟩
  }
  refine ⟨A, fun p => ?_⟩
  obtain ⟨D', hD'_bdy, hD'_sub, hD'_sm⟩ := hFill p
  exact ⟨D', fun z => (hD'_bdy z).trans (hLoop p z), hD'_sub, hD'_sm⟩

set_option maxHeartbeats 4000000 in
/-- **Unconditional Stage-1 Setup & Initial Native-Scale Slab-Cleared Data (`s24c_exists_round1_initSetup`)**:
Chooses `(outCaps, probe, ε_r1)` so that for EVERY Stage-1 handoff `S1` satisfying
`P1AStage4Stage1Clear ε_r1 (s24cStage1ZExtra outCaps probe) S1`, we obtain:
- `F3S2Stage1ClearHyp outCaps.toF3S2.clean ε_r1 S1`,
- `∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) probe.Z_probe`,
- `SwarmV5Geom.SwarmV5GeomStage1ExtraClear S1 (s24cAngZoneUnion Qv)`,
- AND complete `S24CRound1InitData Qv hLift outCaps S1`! -/
theorem s24c_exists_round1_initSetup
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift) :
    ∃ (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      (ε_r1 : SwarmV5.SwarmV4CapLabel Qv → ℝ),
      (∀ i, 0 < ε_r1 i ∧ ε_r1 i ≤ 1 / 4) ∧
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        P1AStage4Stage1Clear ε_r1 (s24cStage1ZExtra outCaps probe) S1 →
        F3S2Stage1ClearHyp outCaps.toF3S2.clean ε_r1 S1 ∧
        (∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) probe.Z_probe) ∧
        SwarmV5Geom.SwarmV5GeomStage1ExtraClear S1 (s24cAngZoneUnion Qv) ∧
        Nonempty (S24CRound1InitData Qv hLift outCaps S1) := by
  classical
  obtain ⟨outCaps⟩ := sub24_outwardCaps_uncond Qv hLift hFull
  obtain ⟨probe⟩ := sub24_exists_foreignBaseProbe Qv hLift hFull
  obtain ⟨ε_fill, hεfill, hSlabFill⟩ := sub24_slabClear_nativeFill_r1SlabQuarter Qv hLift hFull
  choose ε_outA hεA0 hεAle hOutA using fun k =>
    s24c_twoOffset_inner_thresh (outCaps.toF3S2.clean.capA k) (outCaps.capA_self_hit_inner k)
  choose ε_outB hεB0 hεBle hOutB using fun k =>
    s24c_twoOffset_inner_thresh (outCaps.toF3S2.clean.capB k) (fun u v hne hEq => by
      rw [outCaps.toF3S2.capB_eq_orig k] at hEq
      exact Qv.cap_inter_central k k (extra05_capBIdx Qv k) (extra05_capBIdx Qv k) u v
        (fun h => hne (by injection h with _ h2; exact (Prod.ext_iff.mp h2).2)) hEq)
  let ε_r1 : SwarmV5.SwarmV4CapLabel Qv → ℝ := fun i =>
    min (min (ε_fill i) (outCaps.toF3S2.deltaInjA i.1 / 2)) (min (ε_outA i.1) (ε_outB i.1))
  have hεr1_pos : ∀ i, 0 < ε_r1 i ∧ ε_r1 i ≤ 1 / 4 := fun i =>
    ⟨lt_min (lt_min (hεfill i).1 (half_pos (outCaps.toF3S2.deltaInjA_pos i.1)))
      (lt_min (hεA0 i.1) (hεB0 i.1)),
     ((min_le_left _ _).trans (min_le_left _ _)).trans (hεfill i).2⟩
  refine ⟨outCaps, probe, ε_r1, hεr1_pos, fun S1 hS1Clear => ?_⟩
  -- Split `SwarmV5GeomStage1ExtraClear` across the 3 components of `s24cStage1ZExtra`:
  have hExtra_mono : ∀ {A B : Set M}, A ⊆ B →
      SwarmV5Geom.SwarmV5GeomStage1ExtraClear S1 B →
      SwarmV5Geom.SwarmV5GeomStage1ExtraClear S1 A := fun hAB hB l j => by
    have h := hB l j
    revert h
    generalize S1.kind l j = kd
    intro h
    cases kd with
    | localFill =>
      exact ⟨h.1.mono_right (Set.union_subset_union_left _ (Set.union_subset_union_left _ hAB)),
             h.2.mono_right (Set.union_subset_union_left _ (Set.union_subset_union_left _ hAB))⟩
    | parallelTorus =>
      rcases h with ⟨K_n, hKc, hsub, hdisj⟩
      exact ⟨K_n, hKc, hsub, hdisj.mono_right (Set.union_subset_union_left _ (Set.union_subset_union_left _ hAB))⟩
  have hS1_f3s2 : F3S2Stage1ClearHyp outCaps.toF3S2.clean ε_r1 S1 := {
    par_bounds := hS1Clear.1
    tor_exact_clear := hS1Clear.2.1
    kind_clear := hS1Clear.2.2.1
    extra_clear := hExtra_mono (Set.subset_union_left.trans Set.subset_union_left) hS1Clear.2.2.2.1
    retained_disj_outCaps := fun k =>
      (hS1Clear.2.2.2.2.1 k).mono_right (Set.subset_union_left.trans Set.subset_union_left)
    retained_disj_origCaps := hS1Clear.2.2.2.2.2
  }
  have hS1_probe : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) probe.Z_probe := fun l =>
    (hS1Clear.2.2.2.2.1 l).mono_right (Set.subset_union_right.trans Set.subset_union_left)
  have hS1_ang : SwarmV5Geom.SwarmV5GeomStage1ExtraClear S1 (s24cAngZoneUnion Qv) :=
    hExtra_mono Set.subset_union_right hS1Clear.2.2.2.1
  refine ⟨hS1_f3s2, hS1_probe, hS1_ang, ?_⟩
  -- Step 1: Genus equalities `hG_eq` and boundary-cast parallel subcaps `C_par0`!
  choose hG_eq hProps using fun k => S1.stage1_basis_props k
  have hBdy_eq_A : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (h : S1.isParTorus k (j.cast (hG_eq k))),
      (preparedCapBoundary (Qv.Q.transverseSurface (S1.parTorusLabel k (j.cast (hG_eq k)) h))
        (extra05_capAIdx Qv (S1.parTorusLabel k (j.cast (hG_eq k)) h))).swarmParSubDisc
        (S1.parTorusSgn k (j.cast (hG_eq k)) h)
        (offset := 8 * S1.parTorusAlpha k (j.cast (hG_eq k)) h)
        (by have hα := (S1.parTorus_bounds k (j.cast (hG_eq k)) h).1
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hα])
        (S1.parTorus_bounds k (j.cast (hG_eq k)) h).2.1
        (S1.parTorus_bounds k (j.cast (hG_eq k)) h).2.2 =
      (S1.T k).stage.toThickened.basisA j := by
    intro k j h
    let j0 := j.cast (hG_eq k)
    have hcast : j0.cast (hG_eq k).symm = j := Fin.ext rfl
    apply framedDiskBoundary_ext_map; funext p
    have h2 := (hProps k).2.1 j0 p; rw [hcast] at h2
    rw [h2]
    cases hk : S1.kind k j0 with
    | localFill =>
      exact False.elim (by change S1.isParTorus k j0 at h; rw [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at h; exact h)
    | parallelTorus l sgn α ρ hα hρ0 hρ hA_eq _ =>
      obtain ⟨hl, hs, ha, hr⟩ := S1.parTorus_eq_of_kind k j0 hk h
      have h1 := ((Qv.capSmooth l (extra05_capAIdx Qv l)).swarmParSubCap sgn
        (show |8 * α| ≤ 1 / 2 by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hα])
        hρ0 hρ).disc.agrees_boundary p
      have h3 := (hA_eq p).trans h1
      subst hl hs ha hr; exact h3.symm
  have hBdy_eq_B : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (h : S1.isParTorus k (j.cast (hG_eq k))),
      (preparedCapBoundary (Qv.Q.transverseSurface (S1.parTorusLabel k (j.cast (hG_eq k)) h))
        (extra05_capBIdx Qv (S1.parTorusLabel k (j.cast (hG_eq k)) h))).swarmParSubDisc
        (S1.parTorusSgn k (j.cast (hG_eq k)) h)
        (offset := -(8 * S1.parTorusAlpha k (j.cast (hG_eq k)) h))
        (by have hα := (S1.parTorus_bounds k (j.cast (hG_eq k)) h).1
            rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hα])
        (S1.parTorus_bounds k (j.cast (hG_eq k)) h).2.1
        (S1.parTorus_bounds k (j.cast (hG_eq k)) h).2.2 =
      (S1.T k).stage.toThickened.basisB j := by
    intro k j h
    let j0 := j.cast (hG_eq k)
    have hcast : j0.cast (hG_eq k).symm = j := Fin.ext rfl
    apply framedDiskBoundary_ext_map; funext p
    have h2 := (hProps k).2.2 j0 p; rw [hcast] at h2
    rw [h2]
    cases hk : S1.kind k j0 with
    | localFill =>
      exact False.elim (by change S1.isParTorus k j0 at h; rw [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at h; exact h)
    | parallelTorus l sgn α ρ hα hρ0 hρ _ hB_eq =>
      obtain ⟨hl, hs, ha, hr⟩ := S1.parTorus_eq_of_kind k j0 hk h
      have h1 := ((Qv.capSmooth l (extra05_capBIdx Qv l)).swarmParSubCap sgn
        (show |-(8 * α)| ≤ 1 / 2 by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hα])
        hρ0 hρ).disc.agrees_boundary p
      have h3 := (hB_eq p).trans h1
      subst hl hs ha hr; exact h3.symm
  let C_par0 : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq, SmoothCap4D (s2bBranchBdy S1 hG_eq x) :=
    fun x => match x with
    | ⟨k, ⟨.inl j, h⟩⟩ => SwarmV5.swarmGuideCapCastBoundary (hBdy_eq_A k j h) (s2bModelParSubCapA outCaps.toF3S2 S1 h)
    | ⟨k, ⟨.inr j, h⟩⟩ => SwarmV5.swarmGuideCapCastBoundary (hBdy_eq_B k j h) (s2bModelParSubCapB outCaps.toF3S2 S1 h)
  have hCpar0_fr (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) :
      (C_par0 x).disc.framing =
        match x with
        | ⟨_, ⟨.inl _, h⟩⟩ => (s2bModelParSubCapA outCaps.toF3S2 S1 h).disc.framing
        | ⟨_, ⟨.inr _, h⟩⟩ => (s2bModelParSubCapB outCaps.toF3S2 S1 h).disc.framing := by
    rcases x with ⟨k, ⟨j | j, h⟩⟩ <;> exact SwarmV5.swarmGuideCapCastBoundary_framing _ _
  have hCpar0_ext (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) :
      (C_par0 x).disc.extMap =
        match x with
        | ⟨_, ⟨.inl _, h⟩⟩ => (s2bModelParSubCapA outCaps.toF3S2 S1 h).disc.extMap
        | ⟨_, ⟨.inr _, h⟩⟩ => (s2bModelParSubCapB outCaps.toF3S2 S1 h).disc.extMap := by
    rcases x with ⟨k, ⟨j | j, h⟩⟩ <;> exact s24c_castBoundary_extMap _ _
  -- Helper accessors on `x : SwarmOblig2BParBranchIdx S1 hG_eq`:
  let parJ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) : Fin (S1.C x.1).g :=
    (Sum.elim id id x.2.1).cast (hG_eq x.1)
  let parL (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) : Qv.Q.S.κ :=
    S1.parTorusLabel x.1 (parJ x) x.2.2
  let parIsB (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) : Bool := x.2.1.isRight
  let parSgn (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) : Bool :=
    S1.parTorusSgn x.1 (parJ x) x.2.2
  let parAlpha (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) : ℝ :=
    S1.parTorusAlpha x.1 (parJ x) x.2.2
  let parRho (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) : ℝ :=
    S1.parTorusRho x.1 (parJ x) x.2.2
  let parOff (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) : ℝ :=
    if parIsB x then -(8 * parAlpha x) else 8 * parAlpha x
  have hParBds (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) :=
    hS1_f3s2.par_bounds ⟨x.1, parJ x, x.2.2⟩
  have hParOff_le1 (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) : |parOff x| ≤ 1 := by
    have hα : |parAlpha x| ≤ 1 / 16 := (S1.parTorus_bounds x.1 (parJ x) x.2.2).1
    dsimp only [parOff]; split_ifs
    · rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hα]
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hα]
  -- Core representation of `C_par0 x` inside `(s24cInitBaseCap outCaps (parL x, parIsB x)).disc.framing`:
  have hCpar0_core_eq_base (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) (u : ClosedD2) :
      (C_par0 x).disc.core u =
        (s24cInitBaseCap outCaps.toF3S2 (parL x, parIsB x)).disc.framing
          (s24cPuncD2 u, s24cOffD2 (parOff x) (hParOff_le1 x)) := by
    change (C_par0 x).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [hCpar0_fr x]
    rcases x with ⟨k, ⟨j | j, h⟩⟩
    · change (s2bModelParSubCapA outCaps.toF3S2 S1 h).disc.framing (u, ⟨0, _⟩) =
        (outCaps.toF3S2.clean.capA _).disc.framing (s24cPuncD2 u, s24cOffD2 _ _)
      rw [← (s2bModelParSubCapA outCaps.toF3S2 S1 h).disc.extMap_eq,
          ← (outCaps.toF3S2.clean.capA _).disc.extMap_eq]
      exact (outCaps.toF3S2.clean.capA _).swarm_parallel_coreMap_eq_v5 _ _ _ _ u.1
    · change (s2bModelParSubCapB outCaps.toF3S2 S1 h).disc.framing (u, ⟨0, _⟩) =
        (outCaps.toF3S2.clean.capB _).disc.framing (s24cPuncD2 u, s24cOffD2 _ _)
      rw [← (s2bModelParSubCapB outCaps.toF3S2 S1 h).disc.extMap_eq,
          ← (outCaps.toF3S2.clean.capB _).disc.extMap_eq]
      exact (outCaps.toF3S2.clean.capB _).swarm_parallel_coreMap_eq_v5 _ _ _ _ u.1
  have hCpar0_sub_base (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) :
      Set.range (C_par0 x).disc.framing ⊆ Set.range (s24cInitBaseCap outCaps.toF3S2 (parL x, parIsB x)).disc.framing := by
    rw [hCpar0_fr x]
    rcases x with ⟨k, ⟨j | j, h⟩⟩
    · exact (outCaps.toF3S2.clean.capA _).swarmParSubCap_range_subset _ _ _ _
    · exact (outCaps.toF3S2.clean.capB _).swarmParSubCap_range_subset _ _ _ _
  have hCpar0_small : ∀ x, HasControlDiameter r (sub24_r1PreSlab2 η_fill) (Set.range (C_par0 x).disc.framing) := by
    intro x
    refine (?_ : HasControlDiameter r (sub24_r1PreSlab2 η_fill)
      (Set.range (s24cInitBaseCap outCaps.toF3S2 (parL x, parIsB x)).disc.framing)).mono (hCpar0_sub_base x)
    cases hB : parIsB x
    · exact outCaps.capA_small_preSlab2 (parL x)
    · exact outCaps.capB_small_preSlab2 (parL x)
  -- Universal inner-hit property for ANY two caps in `M_0 ∪ C_par0` (unified via `(l, isB, off)`):
  have hUnified_inner : ∀ (l₁ l₂ : Qv.Q.S.κ) (b₁ b₂ : Bool) (u₁ u₂ w₁ w₂ : ClosedD2),
      ‖(w₁ : Euc 2)‖ < min (ε_outA l₁) (ε_outB l₁) →
      ‖(w₂ : Euc 2)‖ < min (ε_outA l₂) (ε_outB l₂) →
      ((l₁, b₁), u₁, w₁) ≠ ((l₂, b₂), u₂, w₂) →
      (s24cInitBaseCap outCaps.toF3S2 (l₁, b₁)).disc.framing (u₁, w₁) =
        (s24cInitBaseCap outCaps.toF3S2 (l₂, b₂)).disc.framing (u₂, w₂) →
      ‖(u₁ : Euc 2)‖ < 1 / 2 ∧ ‖(u₂ : Euc 2)‖ < 1 / 2 := by
    have hHalf : ∀ (l₁ l₂ : Qv.Q.S.κ) (b₁ b₂ : Bool) (u₁ u₂ w₁ w₂ : ClosedD2),
        ‖(w₁ : Euc 2)‖ < min (ε_outA l₁) (ε_outB l₁) →
        ‖(w₂ : Euc 2)‖ < min (ε_outA l₂) (ε_outB l₂) →
        ((l₁, b₁), u₁, w₁) ≠ ((l₂, b₂), u₂, w₂) →
        (s24cInitBaseCap outCaps.toF3S2 (l₁, b₁)).disc.framing (u₁, w₁) =
          (s24cInitBaseCap outCaps.toF3S2 (l₂, b₂)).disc.framing (u₂, w₂) →
        ‖(u₁ : Euc 2)‖ < 1 / 2 := by
      intro l₁ l₂ b₁ b₂ u₁ u₂ w₁ w₂ hw₁ hw₂ hne hEq
      by_cases hlb : (l₁, b₁) = (l₂, b₂)
      · rcases Prod.ext_iff.mp hlb with ⟨rfl, rfl⟩
        have hne' : (u₁, w₁) ≠ (u₂, w₂) := fun h => hne (Prod.ext rfl h)
        cases b₁
        · exact (hOutA l₁ w₁ w₂ (hw₁.trans_le (min_le_left _ _)) (hw₂.trans_le (min_le_left _ _)) u₁ u₂ hne' hEq).1
        · exact (hOutB l₁ w₁ w₂ (hw₁.trans_le (min_le_right _ _)) (hw₂.trans_le (min_le_right _ _)) u₁ u₂ hne' hEq).1
      · by_contra hu₁_ge; push Not at hu₁_ge
        cases b₁
        · -- `(l₁, false)` = `outA l₁`, `1/2 ≤ ‖u₁‖`:
          by_cases hl : l₁ = l₂
          · subst hl
            have hb₂ : b₂ = true := by cases b₂; exact (hlb rfl).elim; rfl
            subst hb₂
            exact Set.disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_ownCapB l₁)
              ⟨(u₁, w₁), hu₁_ge, rfl⟩ ⟨(u₂, w₂), hEq.symm⟩
          · -- `l₁ ≠ l₂`:
            cases b₂
            · -- `outA l₁` (outer) vs `outA l₂`:
              by_cases hu₂_lt : ‖(u₂ : Euc 2)‖ < 1 / 2
              · have hmem2 : (outCaps.toF3S2.clean.capA l₂).disc.framing (u₂, w₂) ∈
                    Set.range (Qv.capSmooth l₂ (extra05_capAIdx Qv l₂)).disc.framing := by
                  have h11 : ‖euc4FstCLM (handleToEuc4 (u₂, w₂))‖ < 11 / 16 := by
                    simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using (by linarith : ‖(u₂ : Euc 2)‖ < 11 / 16)
                  rw [← (outCaps.toF3S2.clean.capA l₂).disc.extMap_eq,
                      outCaps.toF3S2.capA_inner_extMap_eq l₂ _ h11, spOutA_thinCl_handle]
                  let q2 : StandardHandle := (u₂, ⟨spOutA_flipW1 (spOutA_lambda ‖(u₂ : Euc 2)‖ • (w₂ : Euc 2)), by
                    rw [mem_closedBall_zero_iff, spOutA_flipW1_norm, norm_smul,
                      Real.norm_of_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 3 / 4) (spOutA_lambda_bounds _).1)]
                    nlinarith [(spOutA_lambda_bounds ‖(u₂ : Euc 2)‖).2, mem_closedBall_zero_iff.mp w₂.2, norm_nonneg (w₂ : Euc 2)]⟩)
                  refine ⟨q2, ?_⟩
                  rw [← (Qv.capSmooth l₂ (extra05_capAIdx Qv l₂)).disc.extMap_eq q2]
                  congr 1
                exact Set.disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_foreignCaps l₁ l₂ hl)
                  ⟨(u₁, w₁), hu₁_ge, rfl⟩ (Or.inl (hEq ▸ hmem2))
              · exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint hl)
                  (outCaps.toF3S2.capA_outer_mem_imgBall l₁ (u₁, w₁) hu₁_ge)
                  (hEq ▸ outCaps.toF3S2.capA_outer_mem_imgBall l₂ (u₂, w₂) (not_lt.mp hu₂_lt))
            · exact Set.disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_foreignCaps l₁ l₂ hl)
                ⟨(u₁, w₁), hu₁_ge, rfl⟩ (Or.inr ⟨(u₂, w₂), by
                  change (Qv.capSmooth l₂ (extra05_capBIdx Qv l₂)).disc.framing (u₂, w₂) = _
                  rw [← outCaps.toF3S2.capB_eq_orig l₂]; exact hEq.symm⟩)
        · -- `(l₁, true)` = `outB l₁ = Qv.capSmooth l₁ B`, `1/2 ≤ ‖u₁‖`:
          have h1mod : (outCaps.toF3S2.clean.capB l₁).disc.framing (u₁, w₁) =
              (Qv.Q.cornerChart l₁).chart.scaledEmbed (swarmModelMeridianB.framing (u₁, w₁)) :=
            outCaps.toF3S2.clean.capB_outer_eq l₁ (u₁, w₁) hu₁_ge
          cases b₂
          · -- vs `outA l₂`:
            by_cases hu₂_ge : (1 / 2 : ℝ) ≤ ‖(u₂ : Euc 2)‖
            · by_cases hl : l₁ = l₂
              · subst hl
                exact Set.disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_ownCapB l₁)
                  ⟨(u₂, w₂), hu₂_ge, rfl⟩ ⟨(u₁, w₁), hEq⟩
              · exact Set.disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_foreignCaps l₂ l₁ (Ne.symm hl))
                  ⟨(u₂, w₂), hu₂_ge, rfl⟩ (Or.inr ⟨(u₁, w₁), by
                    change (Qv.capSmooth l₁ (extra05_capBIdx Qv l₁)).disc.framing (u₁, w₁) = _
                    rw [← outCaps.toF3S2.capB_eq_orig l₁]; exact hEq⟩)
            · have h11 : ‖euc4FstCLM (handleToEuc4 (u₂, w₂))‖ < 11 / 16 := by
                have := not_le.mp hu₂_ge
                simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using (by linarith : ‖(u₂ : Euc 2)‖ < 11 / 16)
              let q2 : StandardHandle := (u₂, ⟨spOutA_flipW1 (spOutA_lambda ‖(u₂ : Euc 2)‖ • (w₂ : Euc 2)), by
                rw [mem_closedBall_zero_iff, spOutA_flipW1_norm, norm_smul,
                  Real.norm_of_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 3 / 4) (spOutA_lambda_bounds _).1)]
                nlinarith [(spOutA_lambda_bounds ‖(u₂ : Euc 2)‖).2, mem_closedBall_zero_iff.mp w₂.2, norm_nonneg (w₂ : Euc 2)]⟩)
              have hq2_eq : (Qv.capSmooth l₂ (extra05_capAIdx Qv l₂)).disc.framing q2 =
                  (outCaps.toF3S2.clean.capA l₂).disc.framing (u₂, w₂) := by
                rw [← (outCaps.toF3S2.clean.capA l₂).disc.extMap_eq,
                    outCaps.toF3S2.capA_inner_extMap_eq l₂ _ h11, spOutA_thinCl_handle,
                    ← (Qv.capSmooth l₂ (extra05_capAIdx Qv l₂)).disc.extMap_eq q2]
                congr 1
              exact hFull.cap_outer_meridian_disj l₂ l₁ false true q2
                (Or.inl (fun h => hlb (Prod.ext (congrArg Prod.fst h).symm (congrArg Prod.snd h).symm)))
                ⟨swarmModelMeridianB.framing (u₁, w₁), ⟨(u₁, w₁), hu₁_ge, rfl⟩,
                  h1mod.symm.trans (hEq.trans hq2_eq.symm)⟩
          · -- vs `outB l₂` (`l₁ ≠ l₂`):
            have hl : l₁ ≠ l₂ := fun h => hlb (Prod.ext h rfl)
            exact hFull.cap_outer_meridian_disj l₂ l₁ true true (u₂, w₂)
              (Or.inl (fun h => hl (congrArg Prod.fst h).symm))
              ⟨swarmModelMeridianB.framing (u₁, w₁), ⟨(u₁, w₁), hu₁_ge, rfl⟩,
                h1mod.symm.trans (hEq.trans (by
                  change (outCaps.toF3S2.clean.capB l₂).disc.framing (u₂, w₂) = _
                  rw [outCaps.toF3S2.capB_eq_orig l₂, ite_eq_left rfl]))⟩
    exact fun l₁ l₂ b₁ b₂ u₁ u₂ w₁ w₂ hw₁ hw₂ hne hEq =>
      ⟨hHalf l₁ l₂ b₁ b₂ u₁ u₂ w₁ w₂ hw₁ hw₂ hne hEq,
       hHalf l₂ l₁ b₂ b₁ u₂ u₁ w₂ w₁ hw₂ hw₁ hne.symm hEq.symm⟩
  -- Deduce inner hits for `C_par0` self, `C_par0` cross, `C_par0` vs `M_0`, and `M_0` vs `M_0`!
  have hParOff_lt (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) :
      |parOff x| < min (ε_outA (parL x)) (ε_outB (parL x)) := by
    have hpb := hParBds x
    cases hB : parIsB x
    · have h1 : |8 * parAlpha x| < ε_r1 ⟨parL x, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one _).symm)⟩ := hpb.2.2.2.1
      have h2 : ε_r1 ⟨parL x, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one _).symm)⟩ ≤ min (ε_outA (parL x)) (ε_outB (parL x)) :=
        min_le_right _ _
      simpa [parOff, hB] using h1.trans_le h2
    · have h1 : |-(8 * parAlpha x)| < ε_r1 ⟨parL x, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one _).symm)⟩ := hpb.2.2.2.2
      have h2 : ε_r1 ⟨parL x, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one _).symm)⟩ ≤ min (ε_outA (parL x)) (ε_outB (parL x)) :=
        min_le_right _ _
      simpa [parOff, hB] using h1.trans_le h2
  have hParOff_ne (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) (hxy : x ≠ y)
      (hl : parL x = parL y) (hb : parIsB x = parIsB y) : parOff x ≠ parOff y := by
    have hkj : (⟨x.1, parJ x⟩ : Σ k, Fin (S1.C k).g) ≠ ⟨y.1, parJ y⟩ := by
      intro hEq
      apply hxy
      rcases x with ⟨kx, ⟨jx | jx, hx⟩⟩ <;> rcases y with ⟨ky, ⟨jy | jy, hy⟩⟩
      · have hk : kx = ky := congrArg Sigma.fst hEq
        subst hk
        have hj : jx = jy := Fin.ext (congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp hEq).2))
        subst hj; rfl
      · simp [parIsB] at hb
      · simp [parIsB] at hb
      · have hk : kx = ky := congrArg Sigma.fst hEq
        subst hk
        have hj : jx = jy := Fin.ext (congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp hEq).2))
        subst hj; rfl
    have hα_ne := extra05E_stage1_parTorus_alpha_ne S1 hkj x.2.2 y.2.2 hl
    dsimp only [parOff]; rw [hb]; split_ifs <;> intro h <;> exact hα_ne (by linarith only [h])
  have hCpar0_self_inner : ∀ x (u v : ClosedD2), u ≠ v →
      (C_par0 x).disc.core u = (C_par0 x).disc.core v → ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2 := by
    intro x u v huv hEq
    rw [hCpar0_core_eq_base x u, hCpar0_core_eq_base x v] at hEq
    have hw : ‖(s24cOffD2 (parOff x) (hParOff_le1 x) : Euc 2)‖ < min (ε_outA (parL x)) (ε_outB (parL x)) := by
      change ‖SwarmV5.swarmCapOffset (parOff x)‖ < _
      rw [SwarmV5.swarmCapOffset_norm]; exact hParOff_lt x
    have hne : ((parL x, parIsB x), s24cPuncD2 u, s24cOffD2 (parOff x) (hParOff_le1 x)) ≠
        ((parL x, parIsB x), s24cPuncD2 v, s24cOffD2 (parOff x) (hParOff_le1 x)) := fun h =>
      huv (Subtype.ext (swarmPuncDiskDiffeo2D.toEquiv.injective (congrArg (fun a => (a.2.1 : Euc 2)) h)))
    have h := hUnified_inner (parL x) (parL x) (parIsB x) (parIsB x) _ _ _ _ hw hw hne hEq
    simpa only [s24cPuncD2, norm_swarmPuncDiskDiffeo2D] using h
  have hCpar0_cross_inner : ∀ x y (u v : ClosedD2), x ≠ y →
      (C_par0 x).disc.core u = (C_par0 y).disc.core v → ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2 := by
    intro x y u v hxy hEq
    rw [hCpar0_core_eq_base x u, hCpar0_core_eq_base y v] at hEq
    have hwx : ‖(s24cOffD2 (parOff x) (hParOff_le1 x) : Euc 2)‖ < min (ε_outA (parL x)) (ε_outB (parL x)) := by
      change ‖SwarmV5.swarmCapOffset (parOff x)‖ < _
      rw [SwarmV5.swarmCapOffset_norm]; exact hParOff_lt x
    have hwy : ‖(s24cOffD2 (parOff y) (hParOff_le1 y) : Euc 2)‖ < min (ε_outA (parL y)) (ε_outB (parL y)) := by
      change ‖SwarmV5.swarmCapOffset (parOff y)‖ < _
      rw [SwarmV5.swarmCapOffset_norm]; exact hParOff_lt y
    have hne : ((parL x, parIsB x), s24cPuncD2 u, s24cOffD2 (parOff x) (hParOff_le1 x)) ≠
        ((parL y, parIsB y), s24cPuncD2 v, s24cOffD2 (parOff y) (hParOff_le1 y)) := fun h => by
      have hl : parL x = parL y := congrArg (fun a => a.1.1) h
      have hb : parIsB x = parIsB y := congrArg (fun a => a.1.2) h
      have ho : parOff x = parOff y :=
        SwarmV5.swarmCapOffset_injective (congrArg (fun a => (a.2.2 : Euc 2)) h)
      exact hParOff_ne x y hxy hl hb ho
    have h := hUnified_inner (parL x) (parL y) (parIsB x) (parIsB y) _ _ _ _ hwx hwy hne hEq
    simpa only [s24cPuncD2, norm_swarmPuncDiskDiffeo2D] using h
  have hCpar0_M0_inner : ∀ x m (u v : ClosedD2),
      (C_par0 x).disc.core u = (s24cInitBaseCap outCaps.toF3S2 m).disc.core v →
        ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2 := by
    intro x m u v hEq
    rw [hCpar0_core_eq_base x u] at hEq
    have hwx : ‖(s24cOffD2 (parOff x) (hParOff_le1 x) : Euc 2)‖ < min (ε_outA (parL x)) (ε_outB (parL x)) := by
      change ‖SwarmV5.swarmCapOffset (parOff x)‖ < _
      rw [SwarmV5.swarmCapOffset_norm]; exact hParOff_lt x
    have hwm : ‖((⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2) : Euc 2)‖ < min (ε_outA m.1) (ε_outB m.1) := by
      simpa using lt_min (hεA0 m.1) (hεB0 m.1)
    have hne : ((parL x, parIsB x), s24cPuncD2 u, s24cOffD2 (parOff x) (hParOff_le1 x)) ≠
        (m, v, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) := fun h => by
      have hα0 : 0 < parAlpha x := (hParBds x).1
      have h0 : SwarmV5.swarmCapOffset (parOff x) = 0 := congrArg (fun a => (a.2.2 : Euc 2)) h
      have hn := congrArg norm h0
      rw [SwarmV5.swarmCapOffset_norm, norm_zero] at hn
      dsimp only [parOff] at hn; split_ifs at hn <;> simp [abs_eq_zero] at hn <;> linarith only [hα0, hn]
    have h := hUnified_inner (parL x) m.1 (parIsB x) m.2 _ v _ ⟨0, mem_closedBall_self zero_le_one⟩ hwx hwm hne hEq
    simpa only [s24cPuncD2, norm_swarmPuncDiskDiffeo2D] using h
  have hM0_hit_inner : ∀ m₁ m₂ (u v : ClosedD2), (m₁, u) ≠ (m₂, v) →
      (s24cInitBaseCap outCaps.toF3S2 m₁).disc.core u = (s24cInitBaseCap outCaps.toF3S2 m₂).disc.core v →
        ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2 := by
    intro m₁ m₂ u v hne hEq
    have hw1 : ‖((⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2) : Euc 2)‖ < min (ε_outA m₁.1) (ε_outB m₁.1) := by
      simpa using lt_min (hεA0 m₁.1) (hεB0 m₁.1)
    have hw2 : ‖((⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2) : Euc 2)‖ < min (ε_outA m₂.1) (ε_outB m₂.1) := by
      simpa using lt_min (hεA0 m₂.1) (hεB0 m₂.1)
    exact hUnified_inner m₁.1 m₂.1 m₁.2 m₂.2 u v ⟨0, _⟩ ⟨0, _⟩ hw1 hw2
      (fun h => hne (Prod.ext
        (Prod.ext (congrArg (fun a => a.1.1) h) (congrArg (fun a => a.1.2) h))
        (congrArg (fun a => a.2.1) h))) hEq
  -- Step 2: Build `F : SwarmSelectedParSubcapFamily Qv ε_fill` matching `C_par0` and `M_0` on `{‖u‖ ≤ 1/2}`!
  let capIdx (l : Qv.Q.S.κ) (isB : Bool) : PreparedCapIndex (Qv.Q.transverseSurface l) :=
    if isB then extra05_capBIdx Qv l else extra05_capAIdx Qv l
  let F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε_fill := {
    Idx := SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq ⊕ S24CBaseCapIdx Qv
    label := Sum.elim (fun x => ⟨parL x, capIdx (parL x) (parIsB x)⟩) (fun m => ⟨m.1, capIdx m.1 m.2⟩)
    finite_fiber := fun l => by
      have h1 := S1.parTorus_finite_fiber l
      let ePar : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq → SwarmV5.SwarmStage1ParPunctureIdx S1 × Bool :=
        fun x => (⟨x.1, parJ x, x.2.2⟩, parIsB x)
      have hePar_inj : Function.Injective ePar := by
        rintro ⟨kx, ⟨jx | jx, hx⟩⟩ ⟨ky, ⟨jy | jy, hy⟩⟩ hEq
        · have hk : kx = ky := congrArg (fun p => p.1.1) hEq
          subst hk
          have hj : jx = jy := Fin.ext (congrArg (fun p => p.1.2.1.val) hEq)
          subst hj; rfl
        · simp [ePar, parIsB] at hEq
        · simp [ePar, parIsB] at hEq
        · have hk : kx = ky := congrArg (fun p => p.1.1) hEq
          subst hk
          have hj : jx = jy := Fin.ext (congrArg (fun p => p.1.2.1.val) hEq)
          subst hj; rfl
      have hL : (Sum.inl '' {x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq | parL x = l} :
          Set (SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq ⊕ S24CBaseCapIdx Qv)).Finite := by
        refine ((h1.prod (Set.toFinite (Set.univ : Set Bool))).preimage hePar_inj.injOn |>.subset ?_).image Sum.inl
        intro x hx; exact ⟨hx, Set.mem_univ _⟩
      have hR : (Sum.inr '' (({l} : Set Qv.Q.S.κ) ×ˢ (Set.univ : Set Bool)) :
          Set (SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq ⊕ S24CBaseCapIdx Qv)).Finite :=
        ((Set.finite_singleton l).prod (Set.toFinite _)).image Sum.inr
      refine (hL.union hR).subset ?_
      rintro (x | ⟨m, b⟩) hmem
      · exact Or.inl ⟨x, hmem, rfl⟩
      · exact Or.inr ⟨(m, b), ⟨hmem, Set.mem_univ b⟩, rfl⟩
    sgn := Sum.elim (fun x => parSgn x) (fun _ => false)
    offset := Sum.elim (fun x => if parIsB x then -(8 * parAlpha x) else -(6 * parAlpha x)) (fun _ => 0)
    width := Sum.elim (fun x => parRho x) (fun _ => 1 / 32)
    offset_le := by
      rintro (x | m)
      · have hα : |parAlpha x| ≤ 1 / 16 := (S1.parTorus_bounds x.1 (parJ x) x.2.2).1
        dsimp only [Sum.elim_inl]; split_ifs
        · rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hα]
        · rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; linarith only [hα]
      · simp
    offset_lt := by
      rintro (x | m)
      · have hpb := hParBds x
        have hα0 : 0 < parAlpha x := hpb.1
        cases hB : parIsB x
        · simp only [Sum.elim_inl, hB, Bool.false_eq_true, ↓reduceIte, capIdx]
          have h1 : |8 * parAlpha x| < ε_r1 ⟨parL x, extra05_capAIdx Qv (parL x)⟩ := hpb.2.2.2.1
          have h2 : ε_r1 ⟨parL x, extra05_capAIdx Qv (parL x)⟩ ≤ ε_fill ⟨parL x, extra05_capAIdx Qv (parL x)⟩ :=
            (min_le_left _ _).trans (min_le_left _ _)
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_pos hα0]
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hα0] at h1
          linarith only [h1, h2, hα0]
        · simp only [Sum.elim_inl, hB, ↓reduceIte, capIdx]
          have h1 : |-(8 * parAlpha x)| < ε_r1 ⟨parL x, extra05_capBIdx Qv (parL x)⟩ := hpb.2.2.2.2
          have h2 : ε_r1 ⟨parL x, extra05_capBIdx Qv (parL x)⟩ ≤ ε_fill ⟨parL x, extra05_capBIdx Qv (parL x)⟩ :=
            (min_le_left _ _).trans (min_le_left _ _)
          exact h1.trans_le h2
      · simp only [Sum.elim_inr, abs_zero]; exact (hεfill _).1
    width_pos := by
      rintro (x | m)
      · exact (S1.parTorus_bounds x.1 (parJ x) x.2.2).2.1
      · norm_num
    width_le := by
      rintro (x | m)
      · exact (S1.parTorus_bounds x.1 (parJ x) x.2.2).2.2
      · norm_num }
  obtain ⟨pairF, Z_fill_slab, hZslab_cl, hZslab_disj, hFillF⟩ := hSlabFill F
  -- Exact inner core agreement between `C_par0 x` / `M_0 m` and `F.cap (Sum.inl x)` / `F.cap (Sum.inr m)` on `{‖u‖ ≤ 1/2}`!
  have hPar_eq_F (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) (u : ClosedD2) (hu : ‖(u : Euc 2)‖ ≤ 1 / 2) :
      (C_par0 x).disc.core u = (F.cap (Sum.inl x)).disc.core u := by
    have hfr : (C_par0 x).disc.core u =
        match x with
        | ⟨k, ⟨.inl j, h⟩⟩ => (s2bModelParSubCapA outCaps.toF3S2 S1 h).disc.core u
        | ⟨k, ⟨.inr j, h⟩⟩ => (s2bModelParSubCapB outCaps.toF3S2 S1 h).disc.core u := by
      change (C_par0 x).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
      rw [hCpar0_fr x]; rcases x with ⟨k, ⟨j | j, h⟩⟩ <;> rfl
    rw [hfr]
    rcases x with ⟨k, ⟨j | j, h⟩⟩
    · have h6 : -(3 / 4 * (8 * S1.parTorusAlpha k (j.cast (hG_eq k)) h)) =
          -(6 * S1.parTorusAlpha k (j.cast (hG_eq k)) h) := by ring
      have h1 := f3s2_outCapA_parSubCap_inner_eq_orig outCaps.toF3S2
        (S1.parTorusLabel k (j.cast (hG_eq k)) h) (S1.parTorusSgn k (j.cast (hG_eq k)) h)
        (S1.parTorusSgn k (j.cast (hG_eq k)) h)
        (o := 8 * S1.parTorusAlpha k (j.cast (hG_eq k)) h)
        (by have hα := (S1.parTorus_bounds k (j.cast (hG_eq k)) h).1
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hα])
        (S1.parTorus_bounds k (j.cast (hG_eq k)) h).2.1 (S1.parTorus_bounds k (j.cast (hG_eq k)) h).2.2
        (S1.parTorus_bounds k (j.cast (hG_eq k)) h).2.1 (S1.parTorus_bounds k (j.cast (hG_eq k)) h).2.2 u hu
      refine Eq.trans h1 ?_
      dsimp only [SwarmV5.SwarmSelectedParSubcapFamily.cap, F, parL, parIsB, parSgn, parAlpha, parRho, parJ, capIdx]
      simp only [Sum.isRight_inl, Sum.elim_inl, id_eq]
      have hsub : ∀ {o₁ o₂ : ℝ} (ho₁ : |o₁| ≤ 1 / 2) (ho₂ : |o₂| ≤ 1 / 2), o₁ = o₂ →
          ((Qv.capSmooth (S1.parTorusLabel k (j.cast (hG_eq k)) h)
            (extra05_capAIdx Qv (S1.parTorusLabel k (j.cast (hG_eq k)) h))).swarmParSubCap
              (S1.parTorusSgn k (j.cast (hG_eq k)) h) (offset := o₁) ho₁
              (S1.parTorus_bounds k (j.cast (hG_eq k)) h).2.1
              (S1.parTorus_bounds k (j.cast (hG_eq k)) h).2.2).disc.core u =
          ((Qv.capSmooth (S1.parTorusLabel k (j.cast (hG_eq k)) h)
            (extra05_capAIdx Qv (S1.parTorusLabel k (j.cast (hG_eq k)) h))).swarmParSubCap
              (S1.parTorusSgn k (j.cast (hG_eq k)) h) (offset := o₂) ho₂
              (S1.parTorus_bounds k (j.cast (hG_eq k)) h).2.1
              (S1.parTorus_bounds k (j.cast (hG_eq k)) h).2.2).disc.core u := by
        rintro o₁ _ ho₁ _ rfl; rfl
      exact hsub _ _ h6
    · dsimp only [SwarmV5.SwarmSelectedParSubcapFamily.cap, F, s2bModelParSubCapB, parL, parIsB, parSgn, parAlpha, parRho, parJ, capIdx]
      simp only [Sum.isRight_inr, Sum.elim_inl, Sum.elim_inr, id_eq, outCaps.toF3S2.capB_eq_orig]
      rfl
  have hM0_eq_F (m : S24CBaseCapIdx Qv) (u : ClosedD2) (hu : ‖(u : Euc 2)‖ ≤ 1 / 2) :
      (s24cInitBaseCap outCaps.toF3S2 m).disc.core u = (F.cap (Sum.inr m)).disc.core u := by
    have hFr : (F.cap (Sum.inr m)).disc.core u =
        (Qv.capSmooth m.1 (capIdx m.1 m.2)).disc.core u := by
      dsimp only [SwarmV5.SwarmSelectedParSubcapFamily.cap, F, Sum.elim_inr]
      rw [← discCoreMap4D_eq_core,
          (Qv.capSmooth m.1 (capIdx m.1 m.2)).swarm_parallel_coreMap_eq_v5 false (o := 0) (ρ := 1 / 32)
            (by simp) (by norm_num) (by norm_num) u.1]
      have hid : swarmPuncDiskDiffeo2D.toEquiv u.1 = u.1 := swarmPuncDiskDiffeo2D_eq_id_of_norm_le hu
      have h0 : SwarmV5.swarmCapOffset 0 = 0 := by ext i; fin_cases i <;> simp [SwarmV5.swarmCapOffset]
      rw [hid, h0]
      exact (Qv.capSmooth m.1 (capIdx m.1 m.2)).disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [hFr]
    rcases m with ⟨k, false | true⟩
    · exact outCaps.capA_core_eq_inner25 k u (by linarith)
    · dsimp only [s24cInitBaseCap, capIdx]
      rw [ite_eq_left rfl, outCaps.toF3S2.capB_eq_orig k]
      rfl
  -- Local `=ᶠ[𝓝 u.1]` equality of `discCoreMap4D` at any `u` with `‖u.1‖ < 1/2`:
  have hPar_evEq_F (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) {u : ClosedD2} (hu : ‖(u : Euc 2)‖ < 1 / 2) :
      discCoreMap4D (C_par0 x).disc =ᶠ[𝓝 u.1] discCoreMap4D (F.cap (Sum.inl x)).disc := by
    filter_upwards [(Metric.isOpen_ball (x := (0 : Euc 2)) (ε := 1 / 2)).mem_nhds (mem_ball_zero_iff.mpr hu)] with y hy
    have hy1 : ‖y‖ ≤ 1 := by have := mem_ball_zero_iff.mp hy; linarith
    let yD : ClosedD2 := ⟨y, mem_closedBall_zero_iff.mpr hy1⟩
    rw [show discCoreMap4D (C_par0 x).disc y = (C_par0 x).disc.core yD from discCoreMap4D_eq_core _ yD,
        show discCoreMap4D (F.cap (Sum.inl x)).disc y = (F.cap (Sum.inl x)).disc.core yD from discCoreMap4D_eq_core _ yD]
    exact hPar_eq_F x yD (mem_ball_zero_iff.mp hy).le
  have hM0_evEq_F (m : S24CBaseCapIdx Qv) {u : ClosedD2} (hu : ‖(u : Euc 2)‖ < 1 / 2) :
      discCoreMap4D (s24cInitBaseCap outCaps.toF3S2 m).disc =ᶠ[𝓝 u.1] discCoreMap4D (F.cap (Sum.inr m)).disc := by
    filter_upwards [(Metric.isOpen_ball (x := (0 : Euc 2)) (ε := 1 / 2)).mem_nhds (mem_ball_zero_iff.mpr hu)] with y hy
    have hy1 : ‖y‖ ≤ 1 := by have := mem_ball_zero_iff.mp hy; linarith
    let yD : ClosedD2 := ⟨y, mem_closedBall_zero_iff.mpr hy1⟩
    rw [show discCoreMap4D (s24cInitBaseCap outCaps.toF3S2 m).disc y = (s24cInitBaseCap outCaps.toF3S2 m).disc.core yD
          from discCoreMap4D_eq_core _ yD,
        show discCoreMap4D (F.cap (Sum.inr m)).disc y = (F.cap (Sum.inr m)).disc.core yD
          from discCoreMap4D_eq_core _ yD]
    exact hM0_eq_F m yD (mem_ball_zero_iff.mp hy).le
  have hCpar0_bdy_disj : ∀ x y, x ≠ y →
      Disjoint (Set.range (C_par0 x).disc.framing) (Set.range (s2bBranchBdy S1 hG_eq y).map) := by
    intro x y hxy
    have hBy_sub : Set.range (s2bBranchBdy S1 hG_eq y).map ⊆ (S1.t y.1).torusMap (parJ y) '' modelPuncturedTorus4D := by
      rcases y with ⟨ky, ⟨jy | jy, hy⟩⟩
      · rintro _ ⟨p, rfl⟩
        have h2 := (hProps ky).2.1 (jy.cast (hG_eq ky)) p
        have hcast : (jy.cast (hG_eq ky)).cast (hG_eq ky).symm = jy := Fin.ext rfl
        rw [hcast] at h2; dsimp only [s2bBranchBdy, parJ]; rw [h2]; exact ⟨torusBasisAMap p, s24c_torusBasisA_mem p, rfl⟩
      · rintro _ ⟨p, rfl⟩
        have h2 := (hProps ky).2.2 (jy.cast (hG_eq ky)) p
        have hcast : (jy.cast (hG_eq ky)).cast (hG_eq ky).symm = jy := Fin.ext rfl
        rw [hcast] at h2; dsimp only [s2bBranchBdy, parJ]; rw [h2]; exact ⟨torusBasisBMap p, s24c_torusBasisB_mem p, rfl⟩
    -- Either `y` is a distinct `.parallelTorus` puncture (so its torus avoids `C_par0 x` via `hS1_f3s2.extra_clear` + `parTorus_pw`)
    -- OR `y` is the opposite A/B basis on the SAME puncture `(x.1, parJ x)` (disjoint by `capA_outer_disj_ownCapB` / `hFull`)!
    rw [Set.disjoint_left]; intro z hzX hzY
    have hzBase : z ∈ Set.range (s24cInitBaseCap outCaps.toF3S2 (parL x, parIsB x)).disc.framing :=
      hCpar0_sub_base x hzX
    have hzCar : z ∈ outCaps.toF3S2.clean.carrierUnion := by
      refine Set.mem_iUnion.mpr ⟨parL x, ?_⟩
      cases hb : parIsB x
      · left; rw [hb] at hzBase; exact hzBase
      · right; rw [hb] at hzBase; exact hzBase
    -- On `(S1.t y.1).torusMap (parJ y)`: decompose via `hS1_f3s2.extra_clear y.1 (parJ y)`!
    have hEx := hS1_f3s2.extra_clear y.1 (parJ y)
    have hTy := hBy_sub hzY
    have hyPar : S1.isParTorus y.1 (parJ y) := y.2.2
    dsimp only [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus] at hyPar
    revert hEx hyPar
    generalize S1.kind y.1 (parJ y) = kd
    intro hEx hyPar
    cases kd with
    | localFill => exact False.elim hyPar
    | parallelTorus ly sgny αy ρy hαy hρ0y hρy hAy hBy =>
      rcases hEx with ⟨K_n, _, hsub_n, hKn_disj⟩
      rcases hsub_n hTy with hInK | hInPar
      · exact Set.disjoint_left.mp hKn_disj hInK (Or.inl (Or.inl hzCar))
      · -- `z ∈ Tpar_y '' swarmFullThickTorus4D` AND `z ∈ C_par0 x .framing`!
        -- First check if `z ∈ C_par0 x .framing '' {‖p.1‖ < 1}` (impossible since `outA/outB` open avoids `body ∪ punc`!)
        rcases hzX with ⟨p, rfl⟩
        by_cases hp1 : ‖(p.1 : Euc 2)‖ < 1
        · -- Open cap of `C_par0 x` is inside `outA/outB '' {‖p.1‖ < 1}` which avoids `body ∪ punc`!
          have hsub_open : (C_par0 x).disc.framing p ∈
              (s24cInitBaseCap outCaps.toF3S2 (parL x, parIsB x)).disc.framing ''
                {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2} := by
            rw [hCpar0_fr x]
            rcases x with ⟨kx, ⟨jx | jx, hx⟩⟩
            · exact (outCaps.toF3S2.clean.capA _).swarmParSubCap_open_subset _ _ _ _ ⟨p, mem_ball_zero_iff.mpr hp1, rfl⟩
            · exact (outCaps.toF3S2.clean.capB _).swarmParSubCap_open_subset _ _ _ _ ⟨p, mem_ball_zero_iff.mpr hp1, rfl⟩
          have hP_car := (SwarmV5.swarmLiftParTorus Qv hLift ly sgny hαy hρ0y hρy).subset_body_union_puncture hInPar
          rcases hP_car with hB | hP
          · by_cases hlxy : parL x = ly
            · rw [hlxy] at hsub_open
              cases hb : parIsB x
              · rw [hb] at hsub_open
                exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capA_open_disj_own_body ly) hsub_open hB
              · rw [hb] at hsub_open
                exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capB_open_disj_own_body ly) hsub_open hB
            · cases hb : parIsB x
              · rw [hb] at hzBase
                exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capA_disj_foreign_body (parL x) ly hlxy) hzBase hB
              · rw [hb] at hzBase
                exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capB_disj_foreign_body (parL x) ly hlxy) hzBase hB
          · cases hb : parIsB x
            · rw [hb] at hzBase
              exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capA_disj_punc (parL x) ly) hzBase hP
            · rw [hb] at hzBase
              exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capB_disj_punc (parL x) ly) hzBase hP
        · -- `‖p.1‖ = 1`: `z ∈ Set.range (s2bBranchBdy S1 hG_eq x).map ∩ Set.range (s2bBranchBdy S1 hG_eq y).map`!
          have hp_eq1 : ‖(p.1 : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hp1)
          let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp_eq1⟩
          have hz_bdyX : (C_par0 x).disc.framing p = (s2bBranchBdy S1 hG_eq x).map pa :=
            (C_par0 x).disc.agrees_boundary pa
          rcases hzY with ⟨qy, hqy⟩
          -- `s2bBranchBdy x` and `s2bBranchBdy y` are disjoint for `x ≠ y`!
          by_cases hkx : x.1 = y.1
          · -- Same `k`: either distinct punctures `(parJ x ≠ parJ y)` or opposite A/B basis on same torus!
            by_cases hj : (⟨x.1, parJ x⟩ : Σ k, Fin (S1.C k).g) = ⟨y.1, parJ y⟩
            · -- Same puncture, so opposite A/B basis on `(S1.t x.1).torusMap (parJ x)`:
              rcases x with ⟨kx, ⟨jx | jx, hx⟩⟩ <;> rcases y with ⟨ky, ⟨jy | jy, hy⟩⟩
              · subst hkx
                have hj' : jx = jy := Fin.ext (congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp hj).2))
                subst hj'; exact hxy rfl
              · subst hkx
                have hj' : jx = jy := Fin.ext (congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp hj).2))
                subst hj'
                have h2A := (hProps kx).2.1 (jx.cast (hG_eq kx)) pa
                have h2B := (hProps kx).2.2 (jx.cast (hG_eq kx)) qy
                have hcast : (jx.cast (hG_eq kx)).cast (hG_eq kx).symm = jx := Fin.ext rfl
                rw [hcast] at h2A h2B
                dsimp only [s2bBranchBdy] at hz_bdyX hqy
                have hEqT : (S1.t kx).torusMap (jx.cast (hG_eq kx)) (torusBasisAMap pa) =
                    (S1.t kx).torusMap (jx.cast (hG_eq kx)) (torusBasisBMap qy) :=
                  h2A.symm.trans (hz_bdyX.symm.trans (hqy.symm.trans h2B))
                have hEqM := (S1.t kx).htor_inj (jx.cast (hG_eq kx))
                  (s24c_torusBasisA_mem pa)
                  (s24c_torusBasisB_mem qy) hEqT
                exact Set.disjoint_left.mp s24c_torusBasis_disj ⟨pa, rfl⟩ ⟨qy, hEqM.symm⟩
              · subst hkx
                have hj' : jx = jy := Fin.ext (congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp hj).2))
                subst hj'
                have h2B := (hProps kx).2.2 (jx.cast (hG_eq kx)) pa
                have h2A := (hProps kx).2.1 (jx.cast (hG_eq kx)) qy
                have hcast : (jx.cast (hG_eq kx)).cast (hG_eq kx).symm = jx := Fin.ext rfl
                rw [hcast] at h2A h2B
                dsimp only [s2bBranchBdy] at hz_bdyX hqy
                have hEqT : (S1.t kx).torusMap (jx.cast (hG_eq kx)) (torusBasisBMap pa) =
                    (S1.t kx).torusMap (jx.cast (hG_eq kx)) (torusBasisAMap qy) :=
                  h2B.symm.trans (hz_bdyX.symm.trans (hqy.symm.trans h2A))
                have hEqM := (S1.t kx).htor_inj (jx.cast (hG_eq kx))
                  (s24c_torusBasisB_mem pa)
                  (s24c_torusBasisA_mem qy) hEqT
                exact Set.disjoint_left.mp s24c_torusBasis_disj ⟨qy, rfl⟩ ⟨pa, hEqM⟩
              · subst hkx
                have hj' : jx = jy := Fin.ext (congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp hj).2))
                subst hj'; exact hxy rfl
            · -- Same `k`, distinct `parJ x ≠ parJ y`: disjoint by `(S1.t x.1).htor_pw`!
              rcases x with ⟨kx, x2⟩; rcases y with ⟨ky, y2⟩
              dsimp only at hkx; subst hkx
              have hne_j : parJ ⟨kx, x2⟩ ≠ parJ ⟨kx, y2⟩ := fun he => hj (congrArg (Sigma.mk kx) he)
              have hx_mem : (C_par0 ⟨kx, x2⟩).disc.framing p ∈ (S1.t kx).torusMap (parJ ⟨kx, x2⟩) '' modelPuncturedTorus4D := by
                rw [hz_bdyX]
                rcases x2 with ⟨jx | jx, hx⟩
                · have h2 := (hProps kx).2.1 (jx.cast (hG_eq kx)) pa
                  have hcast : (jx.cast (hG_eq kx)).cast (hG_eq kx).symm = jx := Fin.ext rfl
                  rw [hcast] at h2; dsimp only [s2bBranchBdy, parJ]; rw [h2]; exact ⟨_, s24c_torusBasisA_mem pa, rfl⟩
                · have h2 := (hProps kx).2.2 (jx.cast (hG_eq kx)) pa
                  have hcast : (jx.cast (hG_eq kx)).cast (hG_eq kx).symm = jx := Fin.ext rfl
                  rw [hcast] at h2; dsimp only [s2bBranchBdy, parJ]; rw [h2]; exact ⟨_, s24c_torusBasisB_mem pa, rfl⟩
              exact Set.disjoint_left.mp ((S1.t kx).htor_pw hne_j) hx_mem (hqy ▸ hTy)
          · -- Distinct `x.1 ≠ y.1`: disjoint by `S1.torus_pw_cross hkx`!
            have hx_mem : (C_par0 x).disc.framing p ∈ (S1.t x.1).torusMap (parJ x) '' modelPuncturedTorus4D := by
              rw [hz_bdyX]
              rcases x with ⟨kx, ⟨jx | jx, hx⟩⟩
              · have h2 := (hProps kx).2.1 (jx.cast (hG_eq kx)) pa
                have hcast : (jx.cast (hG_eq kx)).cast (hG_eq kx).symm = jx := Fin.ext rfl
                rw [hcast] at h2; dsimp only [s2bBranchBdy, parJ]; rw [h2]; exact ⟨_, s24c_torusBasisA_mem pa, rfl⟩
              · have h2 := (hProps kx).2.2 (jx.cast (hG_eq kx)) pa
                have hcast : (jx.cast (hG_eq kx)).cast (hG_eq kx).symm = jx := Fin.ext rfl
                rw [hcast] at h2; dsimp only [s2bBranchBdy, parJ]; rw [h2]; exact ⟨_, s24c_torusBasisB_mem pa, rfl⟩
            exact Set.disjoint_left.mp (S1.torus_pw_cross hkx)
              (Set.mem_iUnion.mpr ⟨parJ x, hx_mem⟩) (Set.mem_iUnion.mpr ⟨parJ y, hTy⟩)
  -- Remaining clearances of `C_par0` (open disj S1, core disj ext, stage4Obs, crescent, open disj parShell):
  have hCpar0_open_sub_base (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) :
      (C_par0 x).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2} ⊆
        (s24cInitBaseCap outCaps.toF3S2 (parL x, parIsB x)).disc.framing ''
          {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2} := by
    rintro _ ⟨u, hu, rfl⟩
    change (C_par0 x).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ _
    rw [hCpar0_fr x]
    rcases x with ⟨k, ⟨j | j, h⟩⟩
    · exact (outCaps.toF3S2.clean.capA _).swarmParSubCap_open_subset _ _ _ _ ⟨(u, ⟨0, _⟩), hu, rfl⟩
    · exact (outCaps.toF3S2.clean.capB _).swarmParSubCap_open_subset _ _ _ _ ⟨(u, ⟨0, _⟩), hu, rfl⟩
  have hCpar0_open_disj_carrier (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) (m : Qv.Q.S.κ) :
      Disjoint ((C_par0 x).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2}) (Qv.swarmClosedTorusCarrier m) := by
    refine Disjoint.union_right ?_ ?_
    · by_cases hlm : parL x = m
      · rw [← hlm]
        have hso := hCpar0_open_sub_base x
        cases hb : parIsB x
        · rw [hb] at hso
          exact (outCaps.toF3S2.clean.capA_open_disj_own_body (parL x)).mono_left hso
        · rw [hb] at hso
          exact (outCaps.toF3S2.clean.capB_open_disj_own_body (parL x)).mono_left hso
      · have hsb := hCpar0_sub_base x
        cases hb : parIsB x
        · rw [hb] at hsb
          exact (outCaps.toF3S2.clean.capA_disj_foreign_body (parL x) m hlm).mono_left
            (((Set.image_subset_range _ _).trans (C_par0 x).disc.range_core_subset).trans hsb)
        · rw [hb] at hsb
          exact (outCaps.toF3S2.clean.capB_disj_foreign_body (parL x) m hlm).mono_left
            (((Set.image_subset_range _ _).trans (C_par0 x).disc.range_core_subset).trans hsb)
    · have hsb := hCpar0_sub_base x
      cases hb : parIsB x
      · rw [hb] at hsb
        exact (outCaps.toF3S2.clean.capA_disj_punc (parL x) m).mono_left
          (((Set.image_subset_range _ _).trans (C_par0 x).disc.range_core_subset).trans hsb)
      · rw [hb] at hsb
        exact (outCaps.toF3S2.clean.capB_disj_punc (parL x) m).mono_left
          (((Set.image_subset_range _ _).trans (C_par0 x).disc.range_core_subset).trans hsb)
  have hCpar0_open_disj_parShell : ∀ x,
      Disjoint ((C_par0 x).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2}) (s24cParTorusShellUnion Qv) :=
    fun x => disjoint_iUnion_right.mpr fun m =>
      (hCpar0_open_disj_carrier x m).mono_right (s24cParTorusShell_sub_carrier Qv hLift m)
  have hCpar0_open_disj_S1 : ∀ x l,
      Disjoint ((C_par0 x).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
        (S1.T l).stage.toThickened.thickening := by
    intro x l; rw [S1.stage1_thickening_eq l]
    refine Disjoint.union_right ?_ (disjoint_iUnion_right.mpr fun j => ?_)
    · exact (hS1_f3s2.retained_disj_outCaps l).symm.mono_left
        (((Set.image_subset_range _ _).trans (C_par0 x).disc.range_core_subset).trans
          ((hCpar0_sub_base x).trans (by
            refine Set.Subset.trans ?_ (Set.subset_iUnion (fun k =>
              Set.range (outCaps.toF3S2.clean.capA k).disc.framing ∪
              Set.range (outCaps.toF3S2.clean.capB k).disc.framing) (parL x))
            cases hb : parIsB x
            · exact Set.subset_union_left
            · exact Set.subset_union_right)))
    · have hEx := hS1_f3s2.extra_clear l j
      have hSubCar : (C_par0 x).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2} ⊆ outCaps.toF3S2.clean.carrierUnion :=
        ((Set.image_subset_range _ _).trans (C_par0 x).disc.range_core_subset).trans
          ((hCpar0_sub_base x).trans (by
            refine Set.Subset.trans ?_ (Set.subset_iUnion (fun k =>
              Set.range (outCaps.toF3S2.clean.capA k).disc.framing ∪
              Set.range (outCaps.toF3S2.clean.capB k).disc.framing) (parL x))
            cases hb : parIsB x
            · exact Set.subset_union_left
            · exact Set.subset_union_right))
      revert hEx
      generalize S1.kind l j = kd
      intro hEx
      cases kd with
      | localFill =>
        exact hEx.2.symm.mono_left (hSubCar.trans (subset_union_left.trans subset_union_left))
      | parallelTorus l' sgn α ρ hα hρ0 hρ _ _ =>
        rcases hEx with ⟨K_n, _, hsub_n, hKn_disj⟩
        rw [Set.disjoint_left]; intro z hzX hzT
        rcases hsub_n hzT with hK | hPar
        · exact Set.disjoint_left.mp hKn_disj hK (Or.inl (Or.inl (hSubCar hzX)))
        · exact Set.disjoint_left.mp (hCpar0_open_disj_carrier x l') hzX
            ((SwarmV5.swarmLiftParTorus Qv hLift l' sgn hα hρ0 hρ).subset_body_union_puncture hPar)
  have hCpar0_bdy_mem_parTorus (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) (p : attachingRegion) :
      (s2bBranchBdy S1 hG_eq x).map p ∈
        (SwarmV5.swarmLiftParTorus Qv hLift (parL x) (parSgn x)
          (S1.parTorus_bounds x.1 (parJ x) x.2.2).1
          (S1.parTorus_bounds x.1 (parJ x) x.2.2).2.1
          (S1.parTorus_bounds x.1 (parJ x) x.2.2).2.2).torusMap '' swarmFullThickTorus4D := by
    rcases x with ⟨k, ⟨j | j, h⟩⟩
    · dsimp only [s2bBranchBdy, parL, parSgn, parJ, Sum.elim_inl, id_eq]
      let j0 := j.cast (hG_eq k)
      have hbds := S1.parTorus_bounds k j0 h
      refine ⟨torusBasisAMap p, modelPuncturedTorus4D_subset_swarmFullThickTorus4D (s24c_torusBasisA_mem p), ?_⟩
      rw [(SwarmV5.swarmLiftParTorus Qv hLift (S1.parTorusLabel k j0 h) (S1.parTorusSgn k j0 h)
        hbds.1 hbds.2.1 hbds.2.2).basisA_eq p]
      have h1 := ((Qv.capSmooth (S1.parTorusLabel k j0 h) (extra05_capAIdx Qv _)).swarmParSubCap
        (S1.parTorusSgn k j0 h)
        (show |8 * S1.parTorusAlpha k j0 h| ≤ 1 / 2 by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hbds.1])
        hbds.2.1 hbds.2.2).disc.agrees_boundary p
      rw [h1, hBdy_eq_A k j h]
    · dsimp only [s2bBranchBdy, parL, parSgn, parJ, Sum.elim_inr, id_eq]
      let j0 := j.cast (hG_eq k)
      have hbds := S1.parTorus_bounds k j0 h
      refine ⟨torusBasisBMap p, modelPuncturedTorus4D_subset_swarmFullThickTorus4D (s24c_torusBasisB_mem p), ?_⟩
      rw [(SwarmV5.swarmLiftParTorus Qv hLift (S1.parTorusLabel k j0 h) (S1.parTorusSgn k j0 h)
        hbds.1 hbds.2.1 hbds.2.2).basisB_eq p]
      have h1 := ((Qv.capSmooth (S1.parTorusLabel k j0 h) (extra05_capBIdx Qv _)).swarmParSubCap
        (S1.parTorusSgn k j0 h)
        (show |-(8 * S1.parTorusAlpha k j0 h)| ≤ 1 / 2 by
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hbds.1])
        hbds.2.1 hbds.2.2).disc.agrees_boundary p
      rw [h1, hBdy_eq_B k j h]
  have hCpar0_core_disj_ns (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) (m : Qv.Q.S.κ) :
      Disjoint (Set.range (C_par0 x).disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
    rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hNS
    by_cases hu : ‖(u : Euc 2)‖ < 1
    · rcases x with ⟨k, ⟨j | j, h⟩⟩
      · exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capA_open_disj_exactNeckAndSlab (parL ⟨k, ⟨.inl j, h⟩⟩) m)
          (hCpar0_open_sub_base ⟨k, ⟨.inl j, h⟩⟩ ⟨u, mem_ball_zero_iff.mpr hu, rfl⟩)
          hNS
      · have hpb := hParBds ⟨k, ⟨.inr j, h⟩⟩
        dsimp only [parL, parSgn, parAlpha, parRho, parJ, Sum.elim_inr, id_eq] at hpb
        have hmem : (C_par0 ⟨k, ⟨.inr j, h⟩⟩).disc.core u ∈
            Set.range (s2bModelParSubCapB outCaps.toF3S2 S1 h).disc.framing := by
          change (C_par0 ⟨k, ⟨.inr j, h⟩⟩).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ _
          rw [hCpar0_fr ⟨k, ⟨.inr j, h⟩⟩]
          exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
        exact Set.disjoint_left.mp
          (outCaps.toF3S2.clean.capB_parSubCap_disj_exactNeckAndSlab _ m _ hpb.1 hpb.2.1
            (S1.parTorus_bounds k (j.cast (hG_eq k)) h).2.1 hpb.2.2.1) hmem hNS
    · have hu1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      let pa : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      have h1 : (C_par0 x).disc.core u = (s2bBranchBdy S1 hG_eq x).map pa := (C_par0 x).disc.agrees_boundary pa
      have hT : (s2bBranchBdy S1 hG_eq x).map pa ∈ (S1.t x.1).torusMap (parJ x) '' modelPuncturedTorus4D := by
        rcases x with ⟨k, ⟨j | j, h⟩⟩
        · have h2 := (hProps k).2.1 (j.cast (hG_eq k)) pa
          have hcast : (j.cast (hG_eq k)).cast (hG_eq k).symm = j := Fin.ext rfl
          rw [hcast] at h2; dsimp only [s2bBranchBdy, parJ]; rw [h2]; exact ⟨_, s24c_torusBasisA_mem pa, rfl⟩
        · have h2 := (hProps k).2.2 (j.cast (hG_eq k)) pa
          have hcast : (j.cast (hG_eq k)).cast (hG_eq k).symm = j := Fin.ext rfl
          rw [hcast] at h2; dsimp only [s2bBranchBdy, parJ]; rw [h2]; exact ⟨_, s24c_torusBasisB_mem pa, rfl⟩
      exact Set.disjoint_left.mp (hS1_f3s2.tor_exact_clear m x.1 (parJ x)) (h1 ▸ hT) hNS
  have hCpar0_core_disj_ext : ∀ x, Disjoint (Set.range (C_par0 x).disc.core) (f3s2ExtAndExactObstacle S1 x.1) := by
    intro x
    refine Disjoint.union_right ?_ (disjoint_iUnion_right.mpr (hCpar0_core_disj_ns x))
    -- `v5cStage1ExtObstacle S1 x.1`: foreign `S1.T l`, `.localFill` closed balls, all `outerCollar`, `stage3WhitneyObstacle`!
    rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hExt
    have hCar : (C_par0 x).disc.core u ∈ outCaps.toF3S2.clean.carrierUnion := by
      refine Set.mem_iUnion.mpr ⟨parL x, ?_⟩
      have h1 := hCpar0_sub_base x ((C_par0 x).disc.range_core_subset ⟨u, rfl⟩)
      cases hb : parIsB x
      · left; rw [hb] at h1; exact h1
      · right; rw [hb] at h1; exact h1
    rcases hExt with (hForS1 | hLoc) | (hOwnCol | hForCol)
    · rcases Set.mem_iUnion.mp hForS1 with ⟨⟨l, hlk⟩, hlS1⟩
      by_cases hu : ‖(u : Euc 2)‖ < 1
      · exact Set.disjoint_left.mp (hCpar0_open_disj_S1 x l) ⟨u, mem_ball_zero_iff.mpr hu, rfl⟩ hlS1
      · have hu1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
        let pa : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
        have h1 : (C_par0 x).disc.core u = (s2bBranchBdy S1 hG_eq x).map pa := (C_par0 x).disc.agrees_boundary pa
        have hInOwn : (C_par0 x).disc.core u ∈ (S1.T x.1).stage.toThickened.thickening := by
          rw [h1]
          rcases x with ⟨k, ⟨j | j, h⟩⟩
          · exact (S1.T k).stage.toThickened.basisA_subset j ⟨pa, rfl⟩
          · exact (S1.T k).stage.toThickened.basisB_subset j ⟨pa, rfl⟩
        exact Set.disjoint_left.mp (S1.stage1_pw (Ne.symm hlk)) hInOwn hlS1
    · rcases Set.mem_iUnion₂.mp hLoc with ⟨k₂, j₂, hj₂⟩
      have hEx := hS1_f3s2.extra_clear k₂ j₂
      revert hEx hj₂
      generalize S1.kind k₂ j₂ = kd
      intro hj₂ hEx
      cases kd with
      | parallelTorus => exact False.elim hj₂
      | localFill =>
        exact Set.disjoint_left.mp hEx.1 hj₂ (Or.inl (Or.inl hCar))
    · have h1 := hCpar0_sub_base x ((C_par0 x).disc.range_core_subset ⟨u, rfl⟩)
      have hl : (C_par0 x).disc.core u ∈ Set.range (Qv.Q.S.outerCollar x.1).collarMap :=
        Set.image_subset_range _ _ hOwnCol
      cases hb : parIsB x
      · rw [hb] at h1
        exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capA_disj_collar (parL x) x.1) h1 hl
      · rw [hb] at h1
        exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capB_disj_collar (parL x) x.1) h1 hl
    · rcases Set.mem_iUnion.mp hForCol with ⟨⟨l, _⟩, hl⟩
      have h1 := hCpar0_sub_base x ((C_par0 x).disc.range_core_subset ⟨u, rfl⟩)
      cases hb : parIsB x
      · rw [hb] at h1
        exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capA_disj_collar (parL x) l) h1 hl
      · rw [hb] at h1
        exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capB_disj_collar (parL x) l) h1 hl
  have hCpar0_open_disj_stage4Obs : ∀ x,
      Disjoint ((C_par0 x).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2}) (v0Stage4Obs Qv) := by
    intro x
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_) ?_
    · exact (C_par0 x).disc.disjoint_K.mono_left
        ((Set.image_subset_range _ _).trans (C_par0 x).disc.range_core_subset)
    · refine disjoint_iUnion_right.mpr fun l => ?_
      have hsub := ((Set.image_subset_range (C_par0 x).disc.core {u : ClosedD2 | (u : Euc 2) ∈ OpenD2}).trans
        (C_par0 x).disc.range_core_subset).trans (hCpar0_sub_base x)
      cases hb : parIsB x
      · rw [hb] at hsub
        exact (outCaps.toF3S2.clean.capA_disj_collar (parL x) l).mono hsub (Set.image_subset_range _ _)
      · rw [hb] at hsub
        exact (outCaps.toF3S2.clean.capB_disj_collar (parL x) l).mono hsub (Set.image_subset_range _ _)
    · refine disjoint_iUnion_right.mpr fun m => (hCpar0_open_disj_carrier x m).mono_right ?_
      rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
      · exact Or.inl ((Qv.Q.transverseSurface m).body.basisA_subset _ ⟨p, rfl⟩)
      · exact Or.inl ((Qv.Q.transverseSurface m).body.basisB_subset _ ⟨p, rfl⟩)
    · exact disjoint_iUnion_right.mpr fun m =>
        (hCpar0_core_disj_ns x m).mono_left (Set.image_subset_range _ _)
  have hCpar0_core_disj_crescent : ∀ x m,
      Disjoint (Set.range (C_par0 x).disc.core)
        ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent) := by
    intro x m; rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨z, hzC, hzEq⟩
    by_cases hu : ‖(u : Euc 2)‖ < 1
    · have hzCar : (Qv.Q.cornerChart m).chart.scaledEmbed z ∈ Qv.swarmClosedTorusCarrier m := by
        have hrho : SwarmV5Geom.cliffRhoSq z ≤ SwarmV5Geom.cliffR0 ^ 2 := by
          have h4 := (v0ModelArchedCrescent_bounds hzC).2.2.2.1
          unfold SwarmV5Geom.cliffRhoSq SwarmV5Geom.cliffR0; rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith only [h4]
        rcases SwarmV5Geom.cliffRhoSq_le_mem_stage_union_puncture hrho with hD | ⟨p, hp⟩
        · left; rw [hLift.body_thickening_eq m]; exact ⟨z, hD, rfl⟩
        · right; exact ⟨p, by rw [hLift.puncture_framing_eq m p, hp]⟩
      exact Set.disjoint_left.mp (hCpar0_open_disj_carrier x m)
        ⟨u, mem_ball_zero_iff.mpr hu, rfl⟩ (hzEq ▸ hzCar)
    · have hu1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      let pa : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      have h1 : (C_par0 x).disc.core u = (s2bBranchBdy S1 hG_eq x).map pa := (C_par0 x).disc.agrees_boundary pa
      rcases hCpar0_bdy_mem_parTorus x pa with ⟨w, hwT, hwEq⟩
      rw [(SwarmV5.swarmLiftParTorus Qv hLift (parL x) (parSgn x)
        (S1.parTorus_bounds x.1 (parJ x) x.2.2).1
        (S1.parTorus_bounds x.1 (parJ x) x.2.2).2.1
        (S1.parTorus_bounds x.1 (parJ x) x.2.2).2.2).torusMap_eq w] at hwEq
      have hpb := hParBds x
      dsimp only [parAlpha, parRho] at hpb
      have hρ0 : 0 < S1.parTorusRho x.1 (parJ x) x.2.2 := (S1.parTorus_bounds x.1 (parJ x) x.2.2).2.1
      let w0 : Euc4 := swarmParTorusMap (parSgn x) (S1.parTorusAlpha x.1 (parJ x) x.2.2) (S1.parTorusRho x.1 (parJ x) x.2.2) w
      have hwS : w0 ∈ s24cModelParTorusShell :=
        s24c_parTorus_subset_modelParTorusShell (parSgn x) hpb.1 hpb.2.1 hρ0 hpb.2.2.1 ⟨w, hwT, rfl⟩
      have hEqAll : (Qv.Q.cornerChart (parL x)).chart.scaledEmbed w0 =
          (Qv.Q.cornerChart m).chart.scaledEmbed z := hwEq.trans (h1.symm.trans hzEq.symm)
      by_cases hlm : parL x = m
      · rw [hlm] at hEqAll
        have hInj4 := (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
        have hweq : w0 = z := hInj4
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (s24cModelParTorusShell_subset_ball2 hwS)))
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (v0ModelArchedCrescent_bounds hzC).2.2.2.2.2.1)) hEqAll
        exact s24c_parTorus_disj_crescent_model (parSgn x) hpb.1 hpb.2.1 hρ0 hpb.2.2.1 hwT hzC hweq
      · have hwImg : (Qv.Q.cornerChart (parL x)).chart.scaledEmbed w0 ∈ (Qv.Q.cornerChart (parL x)).chart.imgBall :=
          (Qv.Q.cornerChart (parL x)).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart (parL x)).scale_four.le
            ⟨w0, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (s24cModelParTorusShell_subset_ball2 hwS)), rfl⟩
        have hzImg : (Qv.Q.cornerChart m).chart.scaledEmbed z ∈ (Qv.Q.cornerChart m).chart.imgBall :=
          (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
            ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (v0ModelArchedCrescent_bounds hzC).2.2.2.2.2.1), rfl⟩
        exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint hlm) hwImg (hEqAll ▸ hzImg)
  -- Step 3: Transfer transversality and `SwarmFilledPairing` at `sub24_r1SlabQuarter` inside `Z_fill_slab`!
  have hPar_F_label_ne (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) (m : S24CBaseCapIdx Qv)
      (u v : ClosedD2) :
      (F.label (Sum.inl x), u, F.offset (Sum.inl x)) ≠ (F.label (Sum.inr m), v, F.offset (Sum.inr m)) := by
    intro h
    have ho : F.offset (Sum.inl x) = F.offset (Sum.inr m) := congrArg (fun a => a.2.2) h
    have hα0 : 0 < parAlpha x := (hParBds x).1
    dsimp only [F] at ho; simp only [Sum.elim_inl, Sum.elim_inr] at ho
    split_ifs at ho <;> linarith only [hα0, ho]
  have hM0_F_label_ne {m₁ m₂ : S24CBaseCapIdx Qv} {u v : ClosedD2} (hne : (m₁, u) ≠ (m₂, v)) :
      (F.label (Sum.inr m₁), u, F.offset (Sum.inr m₁)) ≠ (F.label (Sum.inr m₂), v, F.offset (Sum.inr m₂)) := by
    intro h; apply hne
    have hl : F.label (Sum.inr m₁) = F.label (Sum.inr m₂) := congrArg Prod.fst h
    have huv : u = v := congrArg (fun a => a.2.1) h
    have hk : m₁.1 = m₂.1 := congrArg Sigma.fst hl
    have hb : m₁.2 = m₂.2 := by
      rcases m₁ with ⟨k₁, false | true⟩ <;> rcases m₂ with ⟨k₂, false | true⟩
      · rfl
      · subst hk; have h2 := eq_of_heq (Sigma.ext_iff.mp hl).2
        simp [F, capIdx, extra05_capAIdx, extra05_capBIdx] at h2
      · subst hk; have h2 := eq_of_heq (Sigma.ext_iff.mp hl).2
        simp [F, capIdx, extra05_capAIdx, extra05_capBIdx] at h2
      · rfl
    exact Prod.ext (Prod.ext hk hb) huv
  have hCpar0_M0_set_eq (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) (m : S24CBaseCapIdx Qv) :
      {p : ClosedD2 × ClosedD2 | (C_par0 x).disc.core p.1 = (s24cInitBaseCap outCaps.toF3S2 m).disc.core p.2} =
      {p : ClosedD2 × ClosedD2 | (F.label (Sum.inl x), p.1, F.offset (Sum.inl x)) ≠
        (F.label (Sum.inr m), p.2, F.offset (Sum.inr m)) ∧
        (F.cap (Sum.inl x)).disc.core p.1 = (F.cap (Sum.inr m)).disc.core p.2} := by
    ext p; constructor
    · intro hp
      obtain ⟨hu, hv⟩ := hCpar0_M0_inner x m p.1 p.2 hp
      refine ⟨hPar_F_label_ne x m p.1 p.2, ?_⟩
      rw [← hPar_eq_F x p.1 hu.le, ← hM0_eq_F m p.2 hv.le]; exact hp
    · rintro ⟨hne, hp⟩
      have hu : ‖(p.1 : Euc 2)‖ < 1 / 2 := f3s2_selectedParSubcap_hit_lt_half hFull.toV6AttackExtra F hne hp
      have hv : ‖(p.2 : Euc 2)‖ < 1 / 2 := f3s2_selectedParSubcap_hit_lt_half hFull.toV6AttackExtra F hne.symm hp.symm
      rw [hPar_eq_F x p.1 hu.le, hM0_eq_F m p.2 hv.le]; exact hp
  have hM0_M0_set_eq (m₁ m₂ : S24CBaseCapIdx Qv) :
      {p : ClosedD2 × ClosedD2 | (m₁, p.1) ≠ (m₂, p.2) ∧
        (s24cInitBaseCap outCaps.toF3S2 m₁).disc.core p.1 = (s24cInitBaseCap outCaps.toF3S2 m₂).disc.core p.2} =
      {p : ClosedD2 × ClosedD2 | (F.label (Sum.inr m₁), p.1, F.offset (Sum.inr m₁)) ≠
        (F.label (Sum.inr m₂), p.2, F.offset (Sum.inr m₂)) ∧
        (F.cap (Sum.inr m₁)).disc.core p.1 = (F.cap (Sum.inr m₂)).disc.core p.2} := by
    ext ⟨u, v⟩; constructor
    · rintro ⟨hne, hp⟩
      obtain ⟨hu, hv⟩ := hM0_hit_inner m₁ m₂ u v hne hp
      refine ⟨hM0_F_label_ne hne, ?_⟩
      rw [← hM0_eq_F m₁ u hu.le, ← hM0_eq_F m₂ v hv.le]; exact hp
    · rintro ⟨hne, hp⟩
      have hu : ‖(u : Euc 2)‖ < 1 / 2 := f3s2_selectedParSubcap_hit_lt_half hFull.toV6AttackExtra F hne hp
      have hv : ‖(v : Euc 2)‖ < 1 / 2 := f3s2_selectedParSubcap_hit_lt_half hFull.toV6AttackExtra F hne.symm hp.symm
      refine ⟨fun h => hne (by
        rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; rfl), ?_⟩
      rw [hM0_eq_F m₁ u hu.le, hM0_eq_F m₂ v hv.le]; exact hp
  have hPair_par_M0 (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) (m : S24CBaseCapIdx Qv) :
      SwarmV5.SwarmFilledPairing r (sub24_r1SlabQuarter η_fill) (extra05_bodyAndNeckSlabObs Qv)
        (C_par0 x).disc.core (s24cInitBaseCap outCaps.toF3S2 m).disc.core
        {p : ClosedD2 × ClosedD2 | (C_par0 x).disc.core p.1 = (s24cInitBaseCap outCaps.toF3S2 m).disc.core p.2}
        (fun p => manifoldTransverseSign4D P.orient (discCoreMap4D (C_par0 x).disc)
          (discCoreMap4D (s24cInitBaseCap outCaps.toF3S2 m).disc) p.1.1 p.2.1) :=
    (s24c_transport_filledPairing (hCpar0_M0_set_eq x m) (pairF (Sum.inl x) (Sum.inr m)) hZslab_disj
      (hFillF (Sum.inl x) (Sum.inr m))
      (fun p => p.2)
      (fun p => by
        obtain ⟨hu, hv⟩ := hCpar0_M0_inner x m p.1.1 p.1.2 p.2
        exact s24c_sign_eq_of_eventuallyEq P.orient (hPar_evEq_F x hu) (hM0_evEq_F m hv))
      (fun {u₁ u₂} ⟨v₁, h1⟩ ⟨v₂, h2⟩ {_} ht0 ht1 =>
        hPar_eq_F x _ (s24c_closedD2Seg_norm_lt_half
          (hCpar0_M0_inner x m u₁ v₁ h1).1 (hCpar0_M0_inner x m u₂ v₂ h2).1 ht0 ht1).le)
      (fun {v₁ v₂} ⟨u₁, h1⟩ ⟨u₂, h2⟩ {_} ht0 ht1 =>
        hM0_eq_F m _ (s24c_closedD2Seg_norm_lt_half
          (hCpar0_M0_inner x m u₁ v₁ h1).2 (hCpar0_M0_inner x m u₂ v₂ h2).2 ht0 ht1).le)).choose
  have hPair_M0_M0 (m₁ m₂ : S24CBaseCapIdx Qv) :
      ∃ A : SwarmV5.SwarmFilledPairing r (sub24_r1SlabQuarter η_fill) (extra05_bodyAndNeckSlabObs Qv)
        (s24cInitBaseCap outCaps.toF3S2 m₁).disc.core (s24cInitBaseCap outCaps.toF3S2 m₂).disc.core
        {p : ClosedD2 × ClosedD2 | (m₁, p.1) ≠ (m₂, p.2) ∧
          (s24cInitBaseCap outCaps.toF3S2 m₁).disc.core p.1 = (s24cInitBaseCap outCaps.toF3S2 m₂).disc.core p.2}
        (fun p => manifoldTransverseSign4D P.orient (discCoreMap4D (s24cInitBaseCap outCaps.toF3S2 m₁).disc)
          (discCoreMap4D (s24cInitBaseCap outCaps.toF3S2 m₂).disc) p.1.1 p.2.1),
        ∀ p, ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop (s24cInitBaseCap outCaps.toF3S2 m₁).disc.core
              (s24cInitBaseCap outCaps.toF3S2 m₂).disc.core
              p.1.1 (A.inv p).1.1 p.1.2 (A.inv p).1.2 (A.hit p) (A.hit (A.inv p)) z) ∧
          Set.range D ⊆ Z_fill_slab ∧ HasControlDiameter r (sub24_r1SlabQuarter η_fill) (Set.range D) :=
    s24c_transport_filledPairing (hM0_M0_set_eq m₁ m₂) (pairF (Sum.inr m₁) (Sum.inr m₂)) hZslab_disj
      (hFillF (Sum.inr m₁) (Sum.inr m₂))
      (fun p => p.2.2)
      (fun p => by
        obtain ⟨hu, hv⟩ := hM0_hit_inner m₁ m₂ p.1.1 p.1.2 p.2.1 p.2.2
        exact s24c_sign_eq_of_eventuallyEq P.orient (hM0_evEq_F m₁ hu) (hM0_evEq_F m₂ hv))
      (fun {u₁ u₂} ⟨v₁, h1⟩ ⟨v₂, h2⟩ {_} ht0 ht1 =>
        hM0_eq_F m₁ _ (s24c_closedD2Seg_norm_lt_half
          (hM0_hit_inner m₁ m₂ u₁ v₁ h1.1 h1.2).1 (hM0_hit_inner m₁ m₂ u₂ v₂ h2.1 h2.2).1 ht0 ht1).le)
      (fun {v₁ v₂} ⟨u₁, h1⟩ ⟨u₂, h2⟩ {_} ht0 ht1 =>
        hM0_eq_F m₂ _ (s24c_closedD2Seg_norm_lt_half
          (hM0_hit_inner m₁ m₂ u₁ v₁ h1.1 h1.2).2 (hM0_hit_inner m₁ m₂ u₂ v₂ h2.1 h2.2).2 ht0 ht1).le)
  choose pair_M0 fill_M0 using hPair_M0_M0
  have hCpar0_M0_transv : ∀ x m (u v : ClosedD2),
      (C_par0 x).disc.core u = (s24cInitBaseCap outCaps.toF3S2 m).disc.core v →
        IsManifoldTransverseAt 4 (discCoreMap4D (C_par0 x).disc)
          (discCoreMap4D (s24cInitBaseCap outCaps.toF3S2 m).disc) u.1 v.1 := fun x m u v hEq => by
    have hnz : manifoldTransverseSign4D P.orient (discCoreMap4D (C_par0 x).disc)
        (discCoreMap4D (s24cInitBaseCap outCaps.toF3S2 m).disc) u.1 v.1 ≠ 0 := by
      have habs := (hPair_par_M0 x m).sign_abs ⟨(u, v), hEq⟩
      intro h0; rw [h0] at habs; norm_num at habs
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
      (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq)).mp hnz
  have hM0_hit_transv : ∀ m₁ m₂ (u v : ClosedD2), (m₁, u) ≠ (m₂, v) →
      (s24cInitBaseCap outCaps.toF3S2 m₁).disc.core u = (s24cInitBaseCap outCaps.toF3S2 m₂).disc.core v →
        IsManifoldTransverseAt 4 (discCoreMap4D (s24cInitBaseCap outCaps.toF3S2 m₁).disc)
          (discCoreMap4D (s24cInitBaseCap outCaps.toF3S2 m₂).disc) u.1 v.1 := fun m₁ m₂ u v hne hEq => by
    have hnz : manifoldTransverseSign4D P.orient (discCoreMap4D (s24cInitBaseCap outCaps.toF3S2 m₁).disc)
        (discCoreMap4D (s24cInitBaseCap outCaps.toF3S2 m₂).disc) u.1 v.1 ≠ 0 := by
      have habs := (pair_M0 m₁ m₂).sign_abs ⟨(u, v), hne, hEq⟩
      intro h0; rw [h0] at habs; norm_num at habs
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
      (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq)).mp hnz
  exact ⟨{
    hG_eq := hG_eq
    C_par0 := C_par0
    hCpar0_framing_eq := hCpar0_fr
    hCpar0_small := hCpar0_small
    hCpar0_self_inner := hCpar0_self_inner
    hCpar0_cross_inner := hCpar0_cross_inner
    hCpar0_M0_inner := hCpar0_M0_inner
    hCpar0_M0_transv := hCpar0_M0_transv
    hM0_hit_inner := hM0_hit_inner
    hM0_hit_transv := hM0_hit_transv
    hCpar0_bdy_disj := hCpar0_bdy_disj
    hCpar0_open_disj_S1 := hCpar0_open_disj_S1
    hCpar0_core_disj_ext := hCpar0_core_disj_ext
    hCpar0_open_disj_stage4Obs := hCpar0_open_disj_stage4Obs
    hCpar0_core_disj_crescent := hCpar0_core_disj_crescent
    hCpar0_open_disj_parShell := hCpar0_open_disj_parShell
    Z_fill_slab := Z_fill_slab
    hZslab_closed := hZslab_cl
    hZslab_disj := hZslab_disj
    pair_par_M0 := hPair_par_M0
    pair_M0_M0 := pair_M0
    fill_M0_in_Zslab := fill_M0
  }⟩

end InitSetup

#print axioms s24c_twoOffset_inner_thresh
#print axioms s24cStage1ZExtra_props
#print axioms s24c_exists_round1_initSetup

end Poincare4DModern.Core
