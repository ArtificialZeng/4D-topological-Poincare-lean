import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_05B1A_InnerHitsAndStripHelpers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` Step E.2b (Parametric `K_par`) — Module 05D1A: Paired Filled Fig. 15.9 Push-Off `M_0 → M_1`
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_05D1A_StepE2ParamStep4D`)

Executes the countable `Nat.rec` paired filled Fig. 15.9 push-off over all interior hits of the
inner-hits `FinWhitney` family `D : S24CInnerHitsFinWhitneyFamily ... K_par` (parametric in any closed `K_par`)
against the Stage-3 outward base caps `M_0 = sub24_baseCap0 outCaps`, producing:
1. **`Sub24StepE2Param`**: pushed base caps `M_1 = (M_A1, M_B1)` with:
   - exact outer half-collar `{1/2 ≤ ‖p.1‖}` preserved (`hM1_collar`),
   - protected bottom strips `P_keep` untouched (`hM1_keep`),
   - zero interior hits with any `(D.W i).wCore` (`hM1_clr`),
   - full obstacle/Whitney/C_par/W-core clearance on moved points (`hM1_mov`),
   - `HasControlDiameter r (extra05_r1WhitRadius η_fill)` (`hM1_small`) & `LocallyFinite` (`hM1_lf`),
   - exact inner transverse `(M_1 α, M_1 β)` intersections (`hM1_hit_inner`, `hM1_hit_transv`),
   - closed `v0Stage4Obs`-disjoint `Z_fill_sep` containing controlled filling discs for EVERY
     `(M_1 α, M_1 β)` signed pairing (`hM1_pair`) — updating old `Z_slab` discs by ambient homotopy
     and filling every newly created Fig. 15.9 finger pair in `V_fill`!
2. **`s24c_stepE2_paired_pushOff_baseCaps`**: unconditional builder from `S24CInnerHitsFinWhitneyFamily`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff Classical

section StepE2OutputStructure

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Free-radius output bundle of Step E.2 (`S24C_05B1B`), consumed directly by Step F (`S24C_05B2`). -/
structure Sub24StepE2ParamGen
    {η : ControlRadius} (η_cap η_pre2 η_slab η_r1W η_r1Whit : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (Z_slab : Set M)
    (C0 : Sub24Stage0CleanFamilyGen η_cap η_pre2 η_slab Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollarsGen η_cap η_pre2 η_slab η_r1W Qv hLift outCaps S1 Z_slab C0)
    {K_par : Set M}
    (D : S24CInnerHitsFinWhitneyFamilyGen η_cap η_pre2 η_slab η_r1W Qv hLift outCaps S1 Z_slab C0 B K_par) : Type where
  δ_s : B.Idx → ℝ
  hδs_pos : ∀ j, 0 < δ_s j
  hδs_str : ∀ j, δ_s j ≤ B.δ_strip j
  hδs_rtop : ∀ j, δ_s j ≤ (D.W j).r_top / 8
  hδs_rho : ∀ j, δ_s j ≤ D.ρ' j / 8
  hF_clr : ∀ i j : B.Idx, ∀ p ∈ parabLensInt2D, ∀ s t : ℝ, |s| ≤ 1 + δ_s j → |t| ≤ δ_s j →
    (D.W i).wCore p ≠ D.Φ' j (parabSheetF (WithLp.toLp 2 ![s, t]))
  hG_clr_ne : ∀ i j : B.Idx, i ≠ j → ∀ p ∈ parabLensInt2D, ∀ t s : ℝ, |s| ≤ 1 + δ_s j → |t| ≤ δ_s j →
    (D.W i).wCore p ≠ D.Φ' j (parabSheetG (WithLp.toLp 2 ![t, s]))
  hG_clr_self : ∀ i : B.Idx, ∀ p ∈ parabLensInt2D, ∀ s : ℝ, |s| ≤ 1 + δ_s i →
    (D.W i).wCore p ≠ D.Φ' i (parabSheetG (WithLp.toLp 2 ![0, s]))
  M_1 : ∀ α : Sub24BaseCapIdx Qv, SmoothCap4D (sub24_baseCapBdry Qv α)
  hM1_collar : ∀ α (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (M_1 α).disc.framing p = (sub24_baseCap0 outCaps α).disc.framing p
  hM1_small : ∀ α, HasControlDiameter r η_r1Whit (Set.range (M_1 α).disc.framing)
  hM1_lf : LocallyFinite fun α : Sub24BaseCapIdx Qv => Set.range (M_1 α).disc.framing
  hM1_keep : ∀ (i : B.Idx) (v : ClosedD2),
    v.1 ∈ B.φ_F i '' {q : Euc 2 | |q 0| ≤ 1 + δ_s i ∧ |q 1| ≤ δ_s i} →
      (M_1 (B.baseIdx i)).disc.core v = (sub24_baseCap0 outCaps (B.baseIdx i)).disc.core v
  hM1_mov : ∀ α (v : ClosedD2),
    (M_1 α).disc.core v = (sub24_baseCap0 outCaps α).disc.core v ∨
    ((M_1 α).disc.core v ∉ s24cStage1Obs Qv hLift S1 K_par ∧
     (M_1 α).disc.core v ∉ (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.whitney l).core) ∧
     (M_1 α).disc.core v ∉ (⋃ c : Sub24ParCapIdx S1, Set.range (C0.C_par c).disc.core) ∧
     ∀ j : B.Idx, (M_1 α).disc.core v ∉ (D.W j).wCore '' parabLens2D)
  hM1_clr : ∀ α (i : B.Idx) (p : Euc 2), p ∈ parabLensInt2D → ∀ v : ClosedD2,
    (M_1 α).disc.core v ≠ (D.W i).wCore p
  hM1_hit_inner : ∀ (α β : Sub24BaseCapIdx Qv) (u v : ClosedD2),
    (α, u) ≠ (β, v) → (M_1 α).disc.core u = (M_1 β).disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2
  hM1_hit_transv : ∀ (α β : Sub24BaseCapIdx Qv) (u v : ClosedD2),
    (α, u) ≠ (β, v) → (M_1 α).disc.core u = (M_1 β).disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D (M_1 α).disc) (discCoreMap4D (M_1 β).disc) u.1 v.1
  Z_fill_sep : Set M
  hZfill_closed : IsClosed Z_fill_sep
  hZfill_disj : Disjoint Z_fill_sep (v0Stage4Obs Qv)
  hM1_pair : ∀ (α β : Sub24BaseCapIdx Qv),
    let f := (M_1 α).disc.core
    let g := (M_1 β).disc.core
    let S := {p : ClosedD2 × ClosedD2 | (α, p.1) ≠ (β, p.2) ∧ f p.1 = g p.2}
    ∃ pair : SwarmV5.SwarmFilledPairing r η_r1Whit
        (v0Stage4Obs Qv) f g S
        (fun p => manifoldTransverseSign4D P.orient
          (discCoreMap4D (M_1 α).disc) (discCoreMap4D (M_1 β).disc) p.1.1 p.2.1),
      ∀ p : S, ∃ D_f : C(ClosedD2, M),
        (∀ z : BoundaryS1, D_f (boundaryS1ToD2 z) =
          whitneySegLoop f g p.1.1 (pair.inv p).1.1 p.1.2 (pair.inv p).1.2
            (pair.hit p) (pair.hit (pair.inv p)) z) ∧
        Set.range D_f ⊆ Z_fill_sep ∧
        HasControlDiameter r η_r1Whit (Set.range D_f)

/-- Canonical-radius specialization of `Sub24StepE2ParamGen`. -/
abbrev Sub24StepE2Param
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (Z_slab : Set M)
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    {K_par : Set M}
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B K_par) : Type :=
  Sub24StepE2ParamGen (extra05_r1CapRadius η_fill) (sub24_r1PreSlab2 η_fill)
    (sub24_r1SlabQuarter η_fill) (extra05_r1SlabClearRadius η_fill) (extra05_r1WhitRadius η_fill)
    Qv hLift outCaps S1 Z_slab C0 B D

end StepE2OutputStructure

section StepE2Engine

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Compact static obstacle avoided by every Step-E.2 Fig. 15.9 push-off tube `V_fill`. -/
def sub24E2PStaticObs
    {η η_cap η_pre2 η_slab : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (Z_slab : Set M)
    (C0 : Sub24Stage0CleanFamilyGen η_cap η_pre2 η_slab Qv hLift outCaps S1 Z_slab)
    (K_par : Set M) : Set M :=
  s24cStage1Obs Qv hLift S1 K_par ∪
    (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.whitney l).core) ∪
    (⋃ c : Sub24ParCapIdx S1, Set.range (C0.C_par c).disc.core)

/-- Free-radius interior-hit index type for Step E.2 push-offs of `M_0` off `D.W`. -/
abbrev Sub24E2PHitIdxGen
    {η η_cap η_pre2 η_slab η_r1W : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {Z_slab : Set M}
    {C0 : Sub24Stage0CleanFamilyGen η_cap η_pre2 η_slab Qv hLift outCaps S1 Z_slab}
    {B : S24CStepBRawCollarsGen η_cap η_pre2 η_slab η_r1W Qv hLift outCaps S1 Z_slab C0}
    {K_par : Set M}
    (D : S24CInnerHitsFinWhitneyFamilyGen η_cap η_pre2 η_slab η_r1W Qv hLift outCaps S1 Z_slab C0 B K_par) : Type :=
  {x : B.Idx × Sub24BaseCapIdx Qv × Euc 2 × ClosedD2 //
    x.2.2.1 ∈ parabLensInt2D ∧
    (D.W x.1).wCore x.2.2.1 = (sub24_baseCap0 outCaps x.2.1).disc.core x.2.2.2}

/-- Canonical-radius specialization of `Sub24E2PHitIdxGen`. -/
abbrev Sub24E2PHitIdx
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {Z_slab : Set M}
    {C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab}
    {B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0}
    {K_par : Set M}
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B K_par) : Type :=
  Sub24E2PHitIdxGen D

/-- Free-radius inductive state after pushing the first `n` hits along `e : Sub24E2PHitIdxGen D ↪ ℕ`. -/
structure Sub24E2PStateGen
    {η : ControlRadius} (η_cap η_pre2 η_slab η_r1W : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (Z_slab : Set M)
    (C0 : Sub24Stage0CleanFamilyGen η_cap η_pre2 η_slab Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollarsGen η_cap η_pre2 η_slab η_r1W Qv hLift outCaps S1 Z_slab C0)
    {K_par : Set M}
    (D : S24CInnerHitsFinWhitneyFamilyGen η_cap η_pre2 η_slab η_r1W Qv hLift outCaps S1 Z_slab C0 B K_par)
    (δ_s : B.Idx → ℝ) (e : Sub24E2PHitIdxGen D ↪ ℕ) (n : ℕ) : Type where
  M_cap : ∀ α : Sub24BaseCapIdx Qv, SmoothCap4D (sub24_baseCapBdry Qv α)
  K_push : ∀ h : Sub24E2PHitIdxGen D, e h < n → Set M
  F_push : ∀ h : Sub24E2PHitIdxGen D, e h < n → Set M
  hKF_cpt : ∀ h (hh : e h < n), IsCompact (K_push h hh) ∧ IsCompact (F_push h hh)
  hKF_sub_W : ∀ h (hh : e h < n),
    K_push h hh ∪ F_push h hh ⊆ (D.W h.1.1).Ψ_W '' Metric.thickening (D.W h.1.1).r_W parabLens4D
  hKF_disj : ∀ h (hh : e h < n),
    Disjoint (K_push h hh ∪ F_push h hh) (sub24E2PStaticObs Qv hLift outCaps S1 Z_slab C0 K_par)
  hUnchanged : ∀ α, (∀ h : Sub24E2PHitIdxGen D, e h < n → h.1.2.1 ≠ α) → M_cap α = sub24_baseCap0 outCaps α
  hCollar : ∀ α (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (M_cap α).disc.framing p = (sub24_baseCap0 outCaps α).disc.framing p
  hKeep : ∀ (i : B.Idx) (v : ClosedD2),
    v.1 ∈ B.φ_F i '' {q : Euc 2 | |q 0| ≤ 1 + δ_s i ∧ |q 1| ≤ δ_s i} →
      (M_cap (B.baseIdx i)).disc.core v = (sub24_baseCap0 outCaps (B.baseIdx i)).disc.core v
  hFram_sub : ∀ α, Set.range (M_cap α).disc.framing ⊆
    Set.range (sub24_baseCap0 outCaps α).disc.framing ∪
      ⋃ (h : Sub24E2PHitIdxGen D) (hh : e h < n) (_ : h.1.2.1 = α), K_push h hh
  hMov : ∀ α (v : ClosedD2),
    (M_cap α).disc.core v = (sub24_baseCap0 outCaps α).disc.core v ∨
    ((M_cap α).disc.core v ∉ sub24E2PStaticObs Qv hLift outCaps S1 Z_slab C0 K_par ∧
     ∀ j : B.Idx, (M_cap α).disc.core v ∉ (D.W j).wCore '' parabLens2D)
  hCleared : ∀ (i : B.Idx) (α : Sub24BaseCapIdx Qv) (p : Euc 2) (v : ClosedD2),
    p ∈ parabLensInt2D → (M_cap α).disc.core v = (D.W i).wCore p →
      ∃ h : Sub24E2PHitIdxGen D, h.1 = (i, α, p, v) ∧ n ≤ e h
  hRem_same : ∀ h : Sub24E2PHitIdxGen D, n ≤ e h →
    ∃ r_loc : ℝ, 0 < r_loc ∧
      ∀ v : ClosedD2, v.1 ∈ Metric.ball h.1.2.2.2.1 r_loc →
        (M_cap h.1.2.1).disc.core v = (sub24_baseCap0 outCaps h.1.2.1).disc.core v
  hHit_inner : ∀ (α β : Sub24BaseCapIdx Qv) (u v : ClosedD2),
    (α, u) ≠ (β, v) → (M_cap α).disc.core u = (M_cap β).disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2
  hHit_transv : ∀ (α β : Sub24BaseCapIdx Qv) (u v : ClosedD2),
    (α, u) ≠ (β, v) → (M_cap α).disc.core u = (M_cap β).disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D (M_cap α).disc) (discCoreMap4D (M_cap β).disc) u.1 v.1
  pair : ∀ α β : Sub24BaseCapIdx Qv,
    SwarmV5.SwarmFiniteOppositePairing
      {p : ClosedD2 × ClosedD2 | (α, p.1) ≠ (β, p.2) ∧ (M_cap α).disc.core p.1 = (M_cap β).disc.core p.2}
      (fun p => manifoldTransverseSign4D P.orient
        (discCoreMap4D (M_cap α).disc) (discCoreMap4D (M_cap β).disc) p.1.1 p.2.1)
  hFill : ∀ (α β : Sub24BaseCapIdx Qv)
      (p : {p : ClosedD2 × ClosedD2 | (α, p.1) ≠ (β, p.2) ∧ (M_cap α).disc.core p.1 = (M_cap β).disc.core p.2}),
    ∃ (D_f : C(ClosedD2, M)) (x₀ : M),
      (∀ z : BoundaryS1, D_f (boundaryS1ToD2 z) =
        whitneySegLoop (M_cap α).disc.core (M_cap β).disc.core p.1.1 ((pair α β).inv p).1.1
          p.1.2 ((pair α β).inv p).1.2 p.2.2 ((pair α β).inv p).2.2 z) ∧
      Set.range D_f ⊆ Z_slab ∪
        ⋃ (h : Sub24E2PHitIdxGen D) (hh : e h < n), K_push h hh ∪ F_push h hh ∧
      (∀ y ∈ Set.range D_f, dist (r x₀) (r y) < (3 : ℝ) * η_r1W (r x₀)) ∧
      (∃ a ∈ Set.range (sub24_baseCap0 outCaps α).disc.core,
        dist (r x₀) (r a) < (11 / 10 : ℝ) * η_r1W (r x₀)) ∧
      (∃ b ∈ Set.range (sub24_baseCap0 outCaps β).disc.core,
        dist (r x₀) (r b) < (11 / 10 : ℝ) * η_r1W (r x₀))

/-- Canonical-radius specialization of `Sub24E2PStateGen`. -/
abbrev Sub24E2PState
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (Z_slab : Set M)
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    {K_par : Set M}
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B K_par)
    (δ_s : B.Idx → ℝ) (e : Sub24E2PHitIdx D ↪ ℕ) (n : ℕ) : Type :=
  Sub24E2PStateGen (extra05_r1CapRadius η_fill) (sub24_r1PreSlab2 η_fill)
    (sub24_r1SlabQuarter η_fill) (extra05_r1SlabClearRadius η_fill)
    Qv hLift outCaps S1 Z_slab C0 B D δ_s e n

private lemma sub24_e2p_anchor_jump_lt_3RW
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {Z_slab : Set M}
    {C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab}
    {B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0}
    {K_par : Set M}
    {D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B K_par}
    {x₀ a y : M} {α : Sub24BaseCapIdx Qv} {i : B.Idx} {p_q : Euc 2} {v_q : ClosedD2}
    (ha_mem : a ∈ Set.range (sub24_baseCap0 outCaps α).disc.core)
    (ha_d : dist (r x₀) (r a) < (11 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill (r x₀))
    (hpq : p_q ∈ parabLensInt2D)
    (hEq : (D.W i).wCore p_q = (sub24_baseCap0 outCaps α).disc.core v_q)
    (hy : y ∈ (D.W i).Ψ_W '' Metric.thickening (D.W i).r_W parabLens4D) :
    dist (r x₀) (r y) < (3 : ℝ) * extra05_r1SlabClearRadius η_fill (r x₀) := by
  set R₀ := extra05_r1SlabClearRadius η_fill (r x₀)
  have hR₀ : 0 < R₀ := (extra05_r1SlabClearRadius η_fill).pos (r x₀)
  have hRa : extra05_r1SlabClearRadius η_fill (r a) < (1 + (11 / 10 : ℝ) / 12) * R₀ :=
    s24c_r1SlabClear_le_of_shell ha_d
  have hv_mem : (sub24_baseCap0 outCaps α).disc.core v_q ∈ Set.range (sub24_baseCap0 outCaps α).disc.framing :=
    (sub24_baseCap0 outCaps α).disc.range_core_subset ⟨v_q, rfl⟩
  have ha_fr : a ∈ Set.range (sub24_baseCap0 outCaps α).disc.framing :=
    (sub24_baseCap0 outCaps α).disc.range_core_subset ha_mem
  have hd_av : dist (r a) (r ((sub24_baseCap0 outCaps α).disc.core v_q)) <
      extra05_r1SlabClearRadius η_fill (r a) / 144 := by
    have h := s24c_baseCap0_small outCaps α a ha_fr _ hv_mem
    rwa [s24c_r1PreSlab2_eq_div] at h
  have hd_xv : dist (r x₀) (r ((D.W i).wCore p_q)) < (12 / 10 : ℝ) * R₀ := by
    rw [hEq]
    have htri := dist_triangle (r x₀) (r a) (r ((sub24_baseCap0 outCaps α).disc.core v_q))
    linarith
  have hRv : extra05_r1SlabClearRadius η_fill (r ((D.W i).wCore p_q)) < (1 + (12 / 10 : ℝ) / 12) * R₀ :=
    s24c_r1SlabClear_le_of_shell hd_xv
  have hd_vy : dist (r ((D.W i).wCore p_q)) (r y) < extra05_r1SlabClearRadius η_fill (r ((D.W i).wCore p_q)) :=
    (D.W i).small _ (v6attack_wCore_mem_thickening (D.W i) ⟨hpq.1.le, hpq.2.1.le, hpq.2.2.le⟩) y hy
  have htri := dist_triangle (r x₀) (r ((D.W i).wCore p_q)) (r y)
  linarith

lemma sub24_e2p_staticObs_isClosed
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (Z_slab : Set M)
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    {K_par : Set M} (hKpar_cl : IsClosed K_par) :
    IsClosed (sub24E2PStaticObs Qv hLift outCaps S1 Z_slab C0 K_par) := by
  have h1 : IsClosed (s24cStage1Obs Qv hLift S1 K_par) :=
    s24cStage1Obs_isClosed Qv hLift hFull S1 hKpar_cl
  have h2 : IsClosed (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.whitney l).core) :=
    (Qv.Q.S.whitney_lf.subset fun l => (Qv.Q.S.whitney l).range_core_subset).isClosed_iUnion fun l =>
      (isCompact_range (Qv.Q.S.whitney l).core.continuous).isClosed
  have h3 : IsClosed (⋃ c : Sub24ParCapIdx S1, Set.range (C0.C_par c).disc.core) :=
    (C0.hCpar_lf.subset fun c => (C0.C_par c).disc.range_core_subset).isClosed_iUnion fun c =>
      (isCompact_range (C0.C_par c).disc.core.continuous).isClosed
  exact (h1.union h2).union h3

omit [SecondCountableTopology M] in
private lemma sub24_e2p_wCore_on_lower_bdry
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    {p : Euc 2} (hp0 : |p 0| ≤ 1) (hp1 : p 1 = p 0 ^ 2 - 1) :
    W.wCore p = Φ_col (parabSheetF (WithLp.toLp 2 ![p 0, 0])) := by
  have heq : WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] = parabSheetF (WithLp.toLp 2 ![p 0, 0]) := by
    ext k; fin_cases k <;> simp [parabSheetF, hp1]
  change W.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) = _
  rw [heq]
  exact W.eq_parabSheetF (p 0) 0 (by linarith [W.hrtop_pos]) (by simp [W.hrtop_pos])

omit [SecondCountableTopology M] in
private lemma sub24_e2p_wCore_on_upper_bdry
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    {p : Euc 2} (hp0 : |p 0| ≤ 1) (hp1 : p 1 = 1 - p 0 ^ 2) :
    W.wCore p = Φ_col (parabSheetG (WithLp.toLp 2 ![0, p 0])) := by
  have heq : WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] = parabSheetG (WithLp.toLp 2 ![0, p 0]) := by
    ext k; fin_cases k <;> simp [parabSheetG, hp1]
  change W.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) = _
  rw [heq]
  exact W.eq_parabSheetG 0 (p 0) (by linarith [W.hrtop_pos]) (by simp [W.hrtop_pos])

private def sub24_e2p_pairCast {X : Type} {S₁ S₂ : Set X} {sgn : X → ℤ} (hEq : S₁ = S₂)
    (P : SwarmV5.SwarmFiniteOppositePairing S₁ sgn) : SwarmV5.SwarmFiniteOppositePairing S₂ sgn :=
  { finite := hEq ▸ P.finite
    inv := fun p => ⟨(P.inv ⟨p.1, hEq.symm ▸ p.2⟩).1, hEq ▸ (P.inv ⟨p.1, hEq.symm ▸ p.2⟩).2⟩
    involutive := fun p => by
      apply Subtype.ext
      change (P.inv (P.inv ⟨p.1, hEq.symm ▸ p.2⟩)).1 = p.1
      exact congrArg Subtype.val (P.involutive ⟨p.1, hEq.symm ▸ p.2⟩)
    no_fixed := fun p h =>
      P.no_fixed ⟨p.1, hEq.symm ▸ p.2⟩ (Subtype.ext (congrArg (Subtype.val : ↑S₂ → X) h))
    opposite := fun p => P.opposite ⟨p.1, hEq.symm ▸ p.2⟩
    sign_abs := fun p => P.sign_abs ⟨p.1, hEq.symm ▸ p.2⟩ }

private def sub24_e2p_pairCastSgn {X : Type} {S₁ S₂ : Set X} {sgn₁ sgn₂ : X → ℤ} (hEq : S₁ = S₂)
    (hs : ∀ x ∈ S₁, sgn₂ x = sgn₁ x)
    (P : SwarmV5.SwarmFiniteOppositePairing S₁ sgn₁) : SwarmV5.SwarmFiniteOppositePairing S₂ sgn₂ :=
  { finite := hEq ▸ P.finite
    inv := fun p => ⟨(P.inv ⟨p.1, hEq.symm ▸ p.2⟩).1, hEq ▸ (P.inv ⟨p.1, hEq.symm ▸ p.2⟩).2⟩
    involutive := fun p => by
      apply Subtype.ext
      change (P.inv (P.inv ⟨p.1, hEq.symm ▸ p.2⟩)).1 = p.1
      exact congrArg Subtype.val (P.involutive ⟨p.1, hEq.symm ▸ p.2⟩)
    no_fixed := fun p h =>
      P.no_fixed ⟨p.1, hEq.symm ▸ p.2⟩ (Subtype.ext (congrArg (Subtype.val : ↑S₂ → X) h))
    opposite := fun p => by
      change sgn₂ (P.inv ⟨p.1, hEq.symm ▸ p.2⟩).1 = -sgn₂ p.1
      rw [hs _ (P.inv ⟨p.1, hEq.symm ▸ p.2⟩).2, hs _ (hEq.symm ▸ p.2)]; exact P.opposite ⟨p.1, hEq.symm ▸ p.2⟩
    sign_abs := fun p => by
      rw [hs _ (hEq.symm ▸ p.2)]; exact P.sign_abs ⟨p.1, hEq.symm ▸ p.2⟩ }

private lemma sub24_e2p_add_two_inv_old {X : Type} {S_old : Set X} {sgn_old sgn_new : X → ℤ}
    (P : SwarmV5.SwarmFiniteOppositePairing S_old sgn_old)
    (hsgn_old : ∀ x ∈ S_old, sgn_new x = sgn_old x)
    {p₁ p₂ : X} (hp1 : p₁ ∉ S_old) (hp2 : p₂ ∉ S_old) (h12 : p₁ ≠ p₂)
    (hopp : sgn_new p₂ = -sgn_new p₁) (habs : |sgn_new p₁| = 1)
    (x : ↑(S_old ∪ {p₁, p₂})) (hx : x.1 ∈ S_old) :
    ((s24c_pairing_add_two P hsgn_old p₁ p₂ hp1 hp2 h12 hopp habs).inv x).1 = (P.inv ⟨x.1, hx⟩).1 := by
  dsimp only [s24c_pairing_add_two]
  rw [dite_eq_left hx]

private lemma sub24_e2p_add_two_inv_p1 {X : Type} {S_old : Set X} {sgn_old sgn_new : X → ℤ}
    (P : SwarmV5.SwarmFiniteOppositePairing S_old sgn_old)
    (hsgn_old : ∀ x ∈ S_old, sgn_new x = sgn_old x)
    {p₁ p₂ : X} (hp1 : p₁ ∉ S_old) (hp2 : p₂ ∉ S_old) (h12 : p₁ ≠ p₂)
    (hopp : sgn_new p₂ = -sgn_new p₁) (habs : |sgn_new p₁| = 1)
    (x : ↑(S_old ∪ {p₁, p₂})) (hx : x.1 = p₁) :
    ((s24c_pairing_add_two P hsgn_old p₁ p₂ hp1 hp2 h12 hopp habs).inv x).1 = p₂ := by
  dsimp only [s24c_pairing_add_two]
  rw [dite_eq_right (hx.symm ▸ hp1), ite_eq_left hx]

private lemma sub24_e2p_add_two_inv_p2 {X : Type} {S_old : Set X} {sgn_old sgn_new : X → ℤ}
    (P : SwarmV5.SwarmFiniteOppositePairing S_old sgn_old)
    (hsgn_old : ∀ x ∈ S_old, sgn_new x = sgn_old x)
    {p₁ p₂ : X} (hp1 : p₁ ∉ S_old) (hp2 : p₂ ∉ S_old) (h12 : p₁ ≠ p₂)
    (hopp : sgn_new p₂ = -sgn_new p₁) (habs : |sgn_new p₁| = 1)
    (x : ↑(S_old ∪ {p₁, p₂})) (hx : x.1 = p₂) :
    ((s24c_pairing_add_two P hsgn_old p₁ p₂ hp1 hp2 h12 hopp habs).inv x).1 = p₁ := by
  dsimp only [s24c_pairing_add_two]
  rw [dite_eq_right (hx.symm ▸ hp2), ite_eq_right (hx.symm ▸ h12.symm)]

set_option maxHeartbeats 2400000 in
/-- Single push step `n → n + 1` of the Step-E.2 `Nat.rec` when `e h₀ = n`. -/
theorem sub24_e2p_push_step_at
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (Z_slab : Set M)
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    {K_par : Set M} (hKpar_cl : IsClosed K_par)
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B K_par)
    (δ_s : B.Idx → ℝ)
    (hδs_pos : ∀ j, 0 < δ_s j) (hδs_str : ∀ j, δ_s j ≤ B.δ_strip j)
    (hδs_rtop : ∀ j, δ_s j ≤ (D.W j).r_top / 8)
    (hF_clr : ∀ i j : B.Idx, ∀ p ∈ parabLensInt2D, ∀ s t : ℝ, |s| ≤ 1 + δ_s j → |t| ≤ δ_s j →
      (D.W i).wCore p ≠ D.Φ' j (parabSheetF (WithLp.toLp 2 ![s, t])))
    (e : Sub24E2PHitIdx D ↪ ℕ) (n : ℕ)
    (St : Sub24E2PState Qv hLift outCaps S1 Z_slab C0 B D δ_s e n)
    (h₀ : Sub24E2PHitIdx D) (he₀ : e h₀ = n) :
    ∃ St' : Sub24E2PState Qv hLift outCaps S1 Z_slab C0 B D δ_s e (n + 1),
      (∀ α, α ≠ h₀.1.2.1 → St'.M_cap α = St.M_cap α) ∧
      (∀ h (hlt : e h < n),
        St'.K_push h (Nat.lt_succ_of_lt hlt) = St.K_push h hlt ∧
        St'.F_push h (Nat.lt_succ_of_lt hlt) = St.F_push h hlt) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  set i₀ : B.Idx := h₀.1.1
  set α₀ : Sub24BaseCapIdx Qv := h₀.1.2.1
  set p₀ : Euc 2 := h₀.1.2.2.1
  set v₀ : ClosedD2 := h₀.1.2.2.2
  have hp₀ : p₀ ∈ parabLensInt2D := h₀.2.1
  have hEq₀_M0 : (D.W i₀).wCore p₀ = (sub24_baseCap0 outCaps α₀).disc.core v₀ := h₀.2.2
  have hW_lf : LocallyFinite fun i : B.Idx => (D.W i).wCore '' parabLens2D :=
    B.hShell920_lf.subset fun i _ ⟨p, hp, hEq⟩ =>
      hEq ▸ D.hW_shell i _ (v6attack_wCore_mem_thickening (D.W i) hp)
  have hMcap_lf : LocallyFinite fun α : Sub24BaseCapIdx Qv => Set.range (St.M_cap α).disc.framing := by
    have hCh_fin : {α : Sub24BaseCapIdx Qv | ∃ h : Sub24E2PHitIdx D, e h < n ∧ h.1.2.1 = α}.Finite := by
      let S_lt : Set (Sub24E2PHitIdx D) := e ⁻¹' Set.Iio n
      have hS_fin : S_lt.Finite := (Set.finite_Iio n).preimage e.injective.injOn
      exact (hS_fin.image fun h => h.1.2.1).subset fun α ⟨h, hh, hα⟩ => ⟨h, hh, hα⟩
    intro x
    obtain ⟨U, hUx, hU0⟩ := C0.hM0_lf x
    refine ⟨U, hUx, (hU0.union hCh_fin).subset fun α hα => ?_⟩
    by_cases hch : ∃ h : Sub24E2PHitIdx D, e h < n ∧ h.1.2.1 = α
    · exact Or.inr hch
    · push Not at hch
      change (Set.range (St.M_cap α).disc.framing ∩ U).Nonempty at hα
      rw [St.hUnchanged α hch] at hα; exact Or.inl hα
  -- Step 1: Choose `a_th ∈ (‖v₀‖, 1/2)` and `r_u0 > 0` avoiding boundary, `P_keep`, old hits, other W-hits, and local non-injectivity!
  have hv₀_half : ‖(v₀ : Euc 2)‖ < 1 / 2 := D.hM0_hit_inner i₀ α₀ p₀ v₀ hp₀ hEq₀_M0
  let a_th : ℝ := (‖(v₀ : Euc 2)‖ + 1 / 2) / 2
  have ha0 : 0 < a_th := by dsimp [a_th]; linarith [norm_nonneg (v₀ : Euc 2)]
  have ha_lt : a_th < 1 / 2 := by dsimp [a_th]; linarith
  have hv₀_a : ‖(v₀ : Euc 2)‖ < a_th := by dsimp [a_th]; linarith
  obtain ⟨r_loc, hrloc0, hrloc_eq⟩ := St.hRem_same h₀ (le_of_eq he₀.symm)
  have hEq₀ : (D.W i₀).wCore p₀ = discCoreMap4D (St.M_cap α₀).disc v₀.1 := by
    rw [discCoreMap4D_eq_core, hrloc_eq v₀ (Metric.mem_ball_self hrloc0)]; exact hEq₀_M0
  have htr₀ : IsManifoldTransverseAt 4 (D.W i₀).wCore (discCoreMap4D (St.M_cap α₀).disc) p₀ v₀.1 := by
    have hEv : discCoreMap4D (St.M_cap α₀).disc =ᶠ[𝓝 v₀.1] discCoreMap4D (sub24_baseCap0 outCaps α₀).disc := by
      have hopen : IsOpen (Metric.ball v₀.1 r_loc ∩ OpenD2) := Metric.isOpen_ball.inter Metric.isOpen_ball
      have hmem : v₀.1 ∈ Metric.ball v₀.1 r_loc ∩ OpenD2 :=
        ⟨Metric.mem_ball_self hrloc0, mem_ball_zero_iff.mpr (hv₀_half.trans (by norm_num))⟩
      filter_upwards [hopen.mem_nhds hmem] with u hu
      let uc : ClosedD2 := ⟨u, Metric.ball_subset_closedBall hu.2⟩
      rw [discCoreMap4D_eq_core _ uc, discCoreMap4D_eq_core _ uc]
      exact hrloc_eq uc hu.1
    intro hE
    have hbase := D.hTr_M0 i₀ α₀ p₀ v₀ hp₀ hEq₀_M0 (by rw [discCoreMap4D_eq_core]; exact hEq₀_M0)
    have hev_c : (chartAt Euc4 ((D.W i₀).wCore p₀) ∘ discCoreMap4D (St.M_cap α₀).disc) =ᶠ[𝓝 v₀.1]
        (chartAt Euc4 ((D.W i₀).wCore p₀) ∘ discCoreMap4D (sub24_baseCap0 outCaps α₀).disc) :=
      hEv.fun_comp _
    change LinearMap.range (fderiv ℝ (chartAt Euc4 ((D.W i₀).wCore p₀) ∘ (D.W i₀).wCore) p₀).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (chartAt Euc4 ((D.W i₀).wCore p₀) ∘ discCoreMap4D (St.M_cap α₀).disc) v₀.1).toLinearMap = ⊤
    rw [hev_c.fderiv_eq]; exact hbase
  -- Local injectivity of `(St.M_cap α₀).disc.core` around `v₀`:
  have hLocInj : ∃ r_inj : ℝ, 0 < r_inj ∧ Set.InjOn (St.M_cap α₀).disc.core
      {v : ClosedD2 | v.1 ∈ Metric.ball v₀.1 r_inj} := by
    let pH : StandardHandle := (v₀, ⟨0, mem_closedBall_self zero_le_one⟩)
    obtain ⟨U, hUp, hU_inj⟩ := (St.M_cap α₀).disc.locally_injective pH
    obtain ⟨ε, hε0, hε_sub⟩ := Metric.mem_nhds_iff.mp hUp
    refine ⟨ε, hε0, fun v₁ hv₁ v₂ hv₂ hEq => ?_⟩
    have hm : ∀ v : ClosedD2, v.1 ∈ Metric.ball v₀.1 ε →
        (v, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) ∈ U := fun v hv =>
      hε_sub (by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨by simpa [Subtype.dist_eq] using Metric.mem_ball.mp hv, by simpa [pH] using hε0⟩)
    exact congrArg Prod.fst (hU_inj (hm v₁ hv₁) (hm v₂ hv₂) hEq)
  obtain ⟨r_inj, hrinj0, hrinj⟩ := hLocInj
  -- Protected strip `P_keep α₀` (compact, avoids `v₀.1`):
  let P_keep : Set (Euc 2) :=
    ⋃ j : {j : B.Idx // B.baseIdx j = α₀}, B.φ_F j.1 '' {q : Euc 2 | |q 0| ≤ 1 + δ_s j.1 ∧ |q 1| ≤ δ_s j.1}
  have hPkeep_cl : IsClosed P_keep := by
    have : Finite {j : B.Idx // B.baseIdx j = α₀} := (B.hIB_fin α₀).to_subtype
    refine isClosed_iUnion_of_finite fun j => ?_
    have hcl : IsClosed {q : Euc 2 | |q 0| ≤ 1 + δ_s j.1 ∧ |q 1| ≤ δ_s j.1} :=
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
    have hsub : {q : Euc 2 | |q 0| ≤ 1 + δ_s j.1 ∧ |q 1| ≤ δ_s j.1} ⊆
        Metric.closedBall (0 : Euc 2) ((1 + δ_s j.1) + δ_s j.1) := fun q hq => by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖q‖ ^ 2 = (q 0) ^ 2 + (q 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have h1 : (q 0) ^ 2 ≤ (1 + δ_s j.1) ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (q 0), hδs_pos j.1]) hq.1
      have h2 : (q 1) ^ 2 ≤ (δ_s j.1) ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (q 1), hδs_pos j.1]) hq.2
      nlinarith [norm_nonneg q, hδs_pos j.1]
    exact (((isCompact_closedBall (0 : Euc 2) _).of_isClosed_subset hcl hsub).image (B.φ_F j.1).continuous).isClosed
  have hv₀_not_Pkeep : v₀.1 ∉ P_keep := by
    rintro hv; rcases Set.mem_iUnion.mp hv with ⟨⟨j, hja⟩, q, hq, hqv⟩
    have hqv' : q = WithLp.toLp 2 ![q 0, q 1] := by ext k; fin_cases k <;> rfl
    have hF1 := D.hF_eq j (q 0) (q 1) (hq.1.trans (by linarith [hδs_rtop j])) (hq.2.trans (hδs_rtop j))
    have hF2 := B.hΦ_sheetF j (q 0) (q 1) (hq.1.trans (by linarith [hδs_str j])) (hq.2.trans (hδs_str j))
    rw [← hqv', hqv, discCoreMap4D_eq_core] at hF2
    have hM0_eq : (sub24_baseCap0 outCaps (B.baseIdx j)).disc.core v₀ = (sub24_baseCap0 outCaps α₀).disc.core v₀ := by rw [hja]
    exact hF_clr i₀ j p₀ hp₀ (q 0) (q 1) hq.1 hq.2 (hEq₀_M0.trans (hM0_eq.symm.trans (hF2.symm.trans hF1.symm)))
  -- Finite bad points on `α₀` (existing hits + other hits with `D.W i₀` + other `HitIdx` on `α₀`):
  have hβ_meet_fin : {β : Sub24BaseCapIdx Qv |
      (Set.range (St.M_cap α₀).disc.core ∩ Set.range (St.M_cap β).disc.core).Nonempty}.Finite :=
    ((hMcap_lf.subset fun β => (St.M_cap β).disc.range_core_subset).finite_nonempty_inter_compact
      (isCompact_range (St.M_cap α₀).disc.core.continuous)).subset fun β ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩
  let U_old : Set (Euc 2) := {u : Euc 2 | ∃ v : ClosedD2, v.1 = u ∧
    ∃ β : Sub24BaseCapIdx Qv, ∃ w : ClosedD2, (α₀, v) ≠ (β, w) ∧
      (St.M_cap α₀).disc.core v = (St.M_cap β).disc.core w}
  have hUold_fin : U_old.Finite := by
    refine (hβ_meet_fin.biUnion fun β _ => (St.pair α₀ β).finite.image (fun p => p.1.1)).subset ?_
    rintro u ⟨v, rfl, β, w, hne, hEq⟩
    exact Set.mem_biUnion ⟨(St.M_cap α₀).disc.core v, ⟨v, rfl⟩, ⟨w, hEq.symm⟩⟩ ⟨(v, w), ⟨hne, hEq⟩, rfl⟩
  have hv₀_not_Uold : v₀.1 ∉ U_old := by
    rintro ⟨v, hv1, β, w, hne, hEq⟩
    have hv : v = v₀ := Subtype.ext hv1
    subst hv
    have hM0_v0 : (St.M_cap α₀).disc.core v₀ = (D.W i₀).wCore p₀ := by
      rw [hrloc_eq v₀ (Metric.mem_ball_self hrloc0)]; exact hEq₀_M0.symm
    have hβ_w : (St.M_cap β).disc.core w = (D.W i₀).wCore p₀ := hEq.symm.trans hM0_v0
    have hβ_M0 : (St.M_cap β).disc.core w = (sub24_baseCap0 outCaps β).disc.core w := by
      rcases St.hMov β w with h | ⟨_, hnoW⟩
      · exact h
      · exact absurd ⟨p₀, ⟨hp₀.1.le, hp₀.2.1.le, hp₀.2.2.le⟩, hβ_w.symm⟩ (hnoW i₀)
    by_cases hβα : β = α₀
    · subst hβα
      have hw : w = v₀ := D.hNoDP_M0_M0 i₀ α₀ p₀ v₀ hp₀ hEq₀_M0 w (hβ_M0.symm.trans hβ_w)
      exact hne (by rw [hw])
    · exact D.hNoCross_M0_M0 i₀ α₀ β (Ne.symm hβα) p₀ v₀ hp₀ hEq₀_M0 ⟨w, hβ_M0.symm.trans hβ_w⟩
  have hI_meet_α₀ : {i : B.Idx | ((D.W i).wCore '' parabLens2D ∩
      Set.range (sub24_baseCap0 outCaps α₀).disc.core).Nonempty}.Finite :=
    hW_lf.finite_nonempty_inter_compact (isCompact_range (sub24_baseCap0 outCaps α₀).disc.core.continuous)
  let U_otherW : Set (Euc 2) := {u : Euc 2 | u ≠ v₀.1 ∧
    ∃ i : B.Idx, ∃ p ∈ parabLensInt2D, ∃ v : ClosedD2, v.1 = u ∧
      (D.W i).wCore p = (sub24_baseCap0 outCaps α₀).disc.core v}
  have hUotherW_fin : U_otherW.Finite := by
    refine (hI_meet_α₀.biUnion fun i _ => (D.hFin_M0 i α₀).image (fun pv => pv.2.1)).subset ?_
    rintro u ⟨_, i, p, hp, v, rfl, hEq⟩
    exact Set.mem_biUnion ⟨(D.W i).wCore p, ⟨p, ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩, rfl⟩, ⟨v, hEq.symm⟩⟩
      ⟨(p, v), ⟨hp, hEq⟩, rfl⟩
  let BadU : Set (Euc 2) := {u : Euc 2 | a_th ≤ ‖u‖} ∪ P_keep ∪ U_old ∪ U_otherW
  have hBadU_cl : IsClosed BadU :=
    (((isClosed_le continuous_const continuous_norm).union hPkeep_cl).union hUold_fin.isClosed).union
      hUotherW_fin.isClosed
  have hv₀_not_BadU : v₀.1 ∉ BadU := by
    rintro (((h1 | h2) | h3) | h4)
    · change a_th ≤ ‖(v₀ : Euc 2)‖ at h1; linarith
    · exact hv₀_not_Pkeep h2
    · exact hv₀_not_Uold h3
    · exact h4.1 rfl
  obtain ⟨r_b, hrb0, hrb_sub⟩ := Metric.isOpen_iff.mp hBadU_cl.isOpen_compl v₀.1 hv₀_not_BadU
  let r_u0 : ℝ := min (r_b / 4) (min (r_loc / 4) (r_inj / 4))
  have hru0 : 0 < r_u0 := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hBall2_notBad : ∀ u ∈ Metric.closedBall v₀.1 (2 * r_u0), u ∉ BadU := fun u hu =>
    hrb_sub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hu)
      (by have := min_le_left (r_b / 4) (min (r_loc / 4) (r_inj / 4)); linarith)))
  have hBall2_loc : Metric.closedBall v₀.1 (2 * r_u0) ⊆ Metric.ball v₀.1 r_loc := fun u hu =>
    Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hu)
      (by have := (min_le_right (r_b / 4) _).trans (min_le_left (r_loc / 4) (r_inj / 4)); linarith))
  have hBall2_inj : Metric.closedBall v₀.1 (2 * r_u0) ⊆ Metric.ball v₀.1 r_inj := fun u hu =>
    Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hu)
      (by have := (min_le_right (r_b / 4) _).trans (min_le_right (r_loc / 4) (r_inj / 4)); linarith))
  have hBall2_a : ∀ u ∈ Metric.closedBall v₀.1 (2 * r_u0), ‖u‖ < a_th := fun u hu =>
    lt_of_not_ge fun hge => hBall2_notBad u hu (Or.inl (Or.inl (Or.inl hge)))
  have hBall2_open : Metric.closedBall v₀.1 (2 * r_u0) ⊆ OpenD2 := fun u hu =>
    mem_ball_zero_iff.mpr ((hBall2_a u hu).trans (ha_lt.trans (by norm_num)))
  -- Helper: any `M_cap β` hitting `D.W i₀` on `parabLensBdry2D` is on the `φ_F i₀` arc!
  have hW_bdry_Mcap : ∀ (β : Sub24BaseCapIdx Qv) (p : Euc 2) (v : ClosedD2),
      p ∈ parabLensBdry2D → (St.M_cap β).disc.core v = (D.W i₀).wCore p →
        p 1 = p 0 ^ 2 - 1 ∧ β = B.baseIdx i₀ ∧ v.1 = B.φ_F i₀ (WithLp.toLp 2 ![p 0, 0]) := by
    intro β p v hp hEq
    have hM0_eq : (St.M_cap β).disc.core v = (sub24_baseCap0 outCaps β).disc.core v := by
      rcases St.hMov β v with h | ⟨_, hnoW⟩
      · exact h
      · have hpL : p ∈ parabLens2D := by
          have hsq : p 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (p 0), hp.1]
          rcases hp.2 with h1 | h1 <;> exact ⟨hp.1, by linarith, by linarith⟩
        exact absurd ⟨p, hpL, hEq.symm⟩ (hnoW i₀)
    have hlo : p 1 = p 0 ^ 2 - 1 := by
      rcases hp.2 with hlo | hhi
      · exact hlo
      · by_cases hlt : |p 0| < 1
        · rw [sub24_e2p_wCore_on_upper_bdry (D.W i₀) hp.1 hhi,
              D.hG_eq i₀ 0 (p 0) (by linarith [(D.W i₀).hrtop_pos]) (by simp; linarith [(D.W i₀).hrtop_pos])] at hEq
          exact absurd (hM0_eq.symm.trans hEq) (B.hG_arc_off_B i₀ β v (p 0) hlt)
        · have hab : |p 0| = 1 := le_antisymm hp.1 (not_lt.mp hlt)
          have hsq : p 0 ^ 2 = 1 := by rw [← sq_abs, hab]; norm_num
          linarith
    rw [sub24_e2p_wCore_on_lower_bdry (D.W i₀) hp.1 hlo,
        D.hF_eq i₀ (p 0) 0 (by linarith [hp.1, (D.W i₀).hrtop_pos]) (by simp; linarith [(D.W i₀).hrtop_pos])] at hEq
    obtain ⟨hβ, hv⟩ := B.hF_strip_clean i₀ β v (p 0) 0 (by linarith [hp.1, B.hδs0 i₀])
      (by simp [(B.hδs0 i₀).le]) (hM0_eq.symm.trans hEq)
    exact ⟨hlo, hβ, hv⟩
  have hSrcClean : ∀ u ∈ Metric.closedBall v₀.1 r_u0, ∀ p ∈ parabLens2D,
      discCoreMap4D (St.M_cap α₀).disc u = (D.W i₀).wCore p → u = v₀.1 := by
    intro u hu p hp hEq
    have hu2 : u ∈ Metric.closedBall v₀.1 (2 * r_u0) := Metric.closedBall_subset_closedBall (by linarith) hu
    let uc : ClosedD2 := ⟨u, Metric.ball_subset_closedBall (hBall2_open hu2)⟩
    rw [discCoreMap4D_eq_core _ uc] at hEq
    by_cases hpint : p ∈ parabLensInt2D
    · rw [hrloc_eq uc (hBall2_loc hu2)] at hEq
      by_contra hne
      exact hBall2_notBad u hu2 (Or.inr ⟨hne, i₀, p, hpint, uc, rfl, hEq.symm⟩)
    · have hp_bdry : p ∈ parabLensBdry2D := by
        refine ⟨hp.1, ?_⟩
        by_contra hnb; push Not at hnb
        have h1 : p 0 ^ 2 - 1 < p 1 := lt_of_le_of_ne hp.2.1 (Ne.symm hnb.1)
        have h2 : p 1 < 1 - p 0 ^ 2 := lt_of_le_of_ne hp.2.2 hnb.2
        have h0sq : p 0 ^ 2 < 1 := by linarith
        exact hpint ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, h1, h2⟩
      obtain ⟨_, hα_eq, hu_eq⟩ := hW_bdry_Mcap α₀ p uc hp_bdry hEq
      have hu_Pk : u ∈ P_keep := Set.mem_iUnion.mpr ⟨⟨i₀, hα_eq.symm⟩, WithLp.toLp 2 ![p 0, 0],
        ⟨by simp; linarith [hp.1, hδs_pos i₀], by simp [(hδs_pos i₀).le]⟩, hu_eq.symm⟩
      exact absurd (Or.inl (Or.inl (Or.inr hu_Pk))) (hBall2_notBad u hu2)
  -- Step 2: Build `K_avoid` and finite `Z_W` for `D.W i₀`!
  let OpenStripF : Set (Euc 2) := B.φ_F i₀ '' {q : Euc 2 | |q 0| < 1 + δ_s i₀ ∧ |q 1| < δ_s i₀}
  have hOpenStripF : IsOpen OpenStripF :=
    (B.φ_F i₀).isOpenMap _
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const))
  let K_Wother : Set M := ⋃ j : {j : B.Idx // j ≠ i₀}, (D.W j.1).wCore '' parabLens2D
  have hKWother_cl : IsClosed K_Wother :=
    (hW_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun j =>
      (v6attack_wCore_isCompact (D.W j.1)).isClosed
  let K_capOther : Set M :=
    ⋃ β : {β : Sub24BaseCapIdx Qv // β ≠ α₀ ∧ β ≠ B.baseIdx i₀}, Set.range (St.M_cap β.1).disc.core
  have hKcapOther_cl : IsClosed K_capOther :=
    ((hMcap_lf.subset fun β => (St.M_cap β).disc.range_core_subset).comp_injective
      Subtype.val_injective).isClosed_iUnion fun β =>
        (isCompact_range (St.M_cap β.1).disc.core.continuous).isClosed
  let S_α₀_out : Set ClosedD2 :=
    {v : ClosedD2 | v.1 ∉ Metric.ball v₀.1 r_u0 ∧ (α₀ = B.baseIdx i₀ → v.1 ∉ OpenStripF)}
  have hSα₀_cl : IsClosed S_α₀_out :=
    IsClosed.inter (s₁ := {v : ClosedD2 | v.1 ∉ Metric.ball v₀.1 r_u0})
      (s₂ := {v : ClosedD2 | α₀ = B.baseIdx i₀ → v.1 ∉ OpenStripF})
      (Metric.isOpen_ball.isClosed_compl.preimage continuous_subtype_val) (by
      by_cases h : α₀ = B.baseIdx i₀
      · simp only [h, true_imp_iff]; exact hOpenStripF.isClosed_compl.preimage continuous_subtype_val
      · simp only [h, false_imp_iff]; exact isClosed_univ)
  let K_α₀_out : Set M := (St.M_cap α₀).disc.core '' S_α₀_out
  have hKα₀_cl : IsClosed K_α₀_out := (hSα₀_cl.isCompact.image (St.M_cap α₀).disc.core.continuous).isClosed
  let S_bot_out : Set ClosedD2 := {v : ClosedD2 | v.1 ∉ OpenStripF}
  have hSbot_cl : IsClosed S_bot_out := hOpenStripF.isClosed_compl.preimage continuous_subtype_val
  let K_bot_out : Set M :=
    if α₀ = B.baseIdx i₀ then ∅ else (St.M_cap (B.baseIdx i₀)).disc.core '' S_bot_out
  have hKbot_cl : IsClosed K_bot_out := by
    dsimp only [K_bot_out]; split_ifs
    · exact isClosed_empty
    · exact (hSbot_cl.isCompact.image (St.M_cap (B.baseIdx i₀)).disc.core.continuous).isClosed
  let K_avoid : Set M :=
    sub24E2PStaticObs Qv hLift outCaps S1 Z_slab C0 K_par ∪ K_Wother ∪ K_capOther ∪ K_α₀_out ∪ K_bot_out
  have hKavoid_cl : IsClosed K_avoid :=
    ((((sub24_e2p_staticObs_isClosed Qv hLift hFull outCaps S1 Z_slab C0 hKpar_cl).union hKWother_cl).union
      hKcapOther_cl).union hKα₀_cl).union hKbot_cl
  let Z_W : Set (Euc 2) :=
    {p ∈ parabLens2D | ∃ l : Qv.Q.S.κ, (D.W i₀).wCore p ∈ Set.range (Qv.Q.S.whitney l).core} ∪
    {p ∈ parabLensInt2D | ∃ c : Sub24ParCapIdx S1, ∃ u : ClosedD2, (D.W i₀).wCore p = (C0.C_par c).disc.core u} ∪
    {p ∈ parabLens2D | ∃ j : B.Idx, j ≠ i₀ ∧ (D.W i₀).wCore p ∈ (D.W j).wCore '' parabLens2D} ∪
    {p ∈ parabLensInt2D | p ≠ p₀ ∧ ∃ β : Sub24BaseCapIdx Qv, ∃ v : ClosedD2,
      (D.W i₀).wCore p = (sub24_baseCap0 outCaps β).disc.core v}
  have hZW_fin : Z_W.Finite := by
    have hL_fin : {l : Qv.Q.S.κ | ((D.W i₀).wCore '' parabLens2D ∩ Set.range (Qv.Q.S.whitney l).core).Nonempty}.Finite :=
      ((Qv.Q.S.whitney_lf.subset fun l => (Qv.Q.S.whitney l).range_core_subset).finite_nonempty_inter_compact
        (v6attack_wCore_isCompact (D.W i₀))).subset fun l ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩
    have hZ1 : {p ∈ parabLens2D | ∃ l : Qv.Q.S.κ, (D.W i₀).wCore p ∈ Set.range (Qv.Q.S.whitney l).core}.Finite :=
      (hL_fin.biUnion fun l _ => D.hFin_whit i₀ l).subset fun p ⟨hp, l, hl⟩ =>
        Set.mem_biUnion ⟨(D.W i₀).wCore p, ⟨p, hp, rfl⟩, hl⟩ ⟨hp, hl⟩
    have hC_fin : {c : Sub24ParCapIdx S1 | ((D.W i₀).wCore '' parabLens2D ∩ Set.range (C0.C_par c).disc.core).Nonempty}.Finite :=
      ((C0.hCpar_lf.subset fun c => (C0.C_par c).disc.range_core_subset).finite_nonempty_inter_compact
        (v6attack_wCore_isCompact (D.W i₀))).subset fun c ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩
    have hZ2 : {p ∈ parabLensInt2D | ∃ c : Sub24ParCapIdx S1, ∃ u : ClosedD2, (D.W i₀).wCore p = (C0.C_par c).disc.core u}.Finite :=
      (hC_fin.biUnion fun c _ => (D.hFin_par i₀ c).image Prod.fst).subset fun p ⟨hp, c, u, hEq⟩ =>
        Set.mem_biUnion ⟨(D.W i₀).wCore p, ⟨p, ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩, rfl⟩, ⟨u, hEq.symm⟩⟩
          ⟨(p, u), ⟨hp, hEq⟩, rfl⟩
    have hJ_fin : {j : B.Idx | ((D.W i₀).wCore '' parabLens2D ∩ (D.W j).wCore '' parabLens2D).Nonempty}.Finite :=
      (hW_lf.finite_nonempty_inter_compact (v6attack_wCore_isCompact (D.W i₀))).subset fun j ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩
    have hZ3 : {p ∈ parabLens2D | ∃ j : B.Idx, j ≠ i₀ ∧ (D.W i₀).wCore p ∈ (D.W j).wCore '' parabLens2D}.Finite := by
      let T : B.Idx → Set (Euc 2) := fun j =>
        if i₀ ≠ j then Prod.fst '' {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧
          (D.W i₀).wCore pq.1 = (D.W j).wCore pq.2} else ∅
      refine (hJ_fin.biUnion (t := T) fun j _ => by
        dsimp only [T]; split_ifs with hne
        · exact (D.hFin_cross i₀ j hne).image Prod.fst
        · exact Set.finite_empty).subset ?_
      rintro p ⟨hp, j, hji, q, hq, hEq⟩
      refine Set.mem_biUnion ⟨(D.W i₀).wCore p, ⟨p, hp, rfl⟩, ⟨q, hq, hEq⟩⟩ ?_
      dsimp only [T]; rw [ite_eq_left hji.symm]
      exact ⟨(p, q), ⟨hp, hq, hEq.symm⟩, rfl⟩
    have hB_fin : {β : Sub24BaseCapIdx Qv | ((D.W i₀).wCore '' parabLens2D ∩ Set.range (sub24_baseCap0 outCaps β).disc.core).Nonempty}.Finite :=
      ((C0.hM0_lf.subset fun β => (sub24_baseCap0 outCaps β).disc.range_core_subset).finite_nonempty_inter_compact
        (v6attack_wCore_isCompact (D.W i₀))).subset fun β ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩
    have hZ4 : {p ∈ parabLensInt2D | p ≠ p₀ ∧ ∃ β : Sub24BaseCapIdx Qv, ∃ v : ClosedD2,
        (D.W i₀).wCore p = (sub24_baseCap0 outCaps β).disc.core v}.Finite :=
      (hB_fin.biUnion fun β _ => (D.hFin_M0 i₀ β).image Prod.fst).subset fun p ⟨hp, _, β, v, hEq⟩ =>
        Set.mem_biUnion ⟨(D.W i₀).wCore p, ⟨p, ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩, rfl⟩, ⟨v, hEq.symm⟩⟩
          ⟨(p, v), ⟨hp, hEq⟩, rfl⟩
    exact ((hZ1.union hZ2).union hZ3).union hZ4
  have hp₀_not_ZW : p₀ ∉ Z_W := by
    rintro (((⟨_, l, hl⟩ | ⟨_, c, u, hu⟩) | ⟨_, j, hji, hj⟩) | ⟨_, hne, _⟩)
    · exact Set.disjoint_left.mp (s24c_baseCap0_disj_whitney outCaps α₀ l)
        ((sub24_baseCap0 outCaps α₀).disc.range_core_subset ⟨v₀, hEq₀_M0.symm⟩) hl
    · exact D.hNoPar_M0 i₀ α₀ c p₀ v₀ hp₀ hEq₀_M0 ⟨u, hu.symm⟩
    · exact D.hNoM0_cross i₀ j hji.symm α₀ p₀ v₀ hp₀ hEq₀_M0 hj
    · exact hne rfl
  have hKdisj_W : ∀ p ∈ parabLens2D, p 1 < 1 - p 0 ^ 2 → (D.W i₀).wCore p ∈ K_avoid → p ∈ Z_W := by
    intro p hp hlt hmem
    have hCapHit : ∀ (β : Sub24BaseCapIdx Qv) (v : ClosedD2),
        (St.M_cap β).disc.core v = (D.W i₀).wCore p →
        (p ∈ parabLensInt2D ∧ (St.M_cap β).disc.core v = (sub24_baseCap0 outCaps β).disc.core v) ∨
        (p 1 = p 0 ^ 2 - 1 ∧ β = B.baseIdx i₀ ∧ v.1 = B.φ_F i₀ (WithLp.toLp 2 ![p 0, 0])) := by
      intro β v hEq
      by_cases hpint : p ∈ parabLensInt2D
      · left; refine ⟨hpint, ?_⟩
        rcases St.hMov β v with h | ⟨_, hnoW⟩
        · exact h
        · exact absurd ⟨p, hp, hEq.symm⟩ (hnoW i₀)
      · right
        have hp_bdry : p ∈ parabLensBdry2D := by
          refine ⟨hp.1, ?_⟩
          by_contra hnb; push Not at hnb
          have h1 : p 0 ^ 2 - 1 < p 1 := lt_of_le_of_ne hp.2.1 (Ne.symm hnb.1)
          have h0sq : p 0 ^ 2 < 1 := by linarith
          exact hpint ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, h1, hlt⟩
        exact hW_bdry_Mcap β p v hp_bdry hEq
    rcases hmem with ((((hSt | hWo) | hCo) | hAout) | hBout)
    · rcases hSt with (hObs | hWh) | hPar
      · exact absurd hObs (Set.disjoint_left.mp (D.W i₀).disj_K (v6attack_wCore_mem_thickening (D.W i₀) hp))
      · rcases Set.mem_iUnion.mp hWh with ⟨l, hl⟩
        exact Or.inl (Or.inl (Or.inl ⟨hp, l, hl⟩))
      · rcases Set.mem_iUnion.mp hPar with ⟨c, u, hu⟩
        by_cases hpint : p ∈ parabLensInt2D
        · exact Or.inl (Or.inl (Or.inr ⟨hpint, c, u, hu.symm⟩))
        · have hlo : p 1 = p 0 ^ 2 - 1 := by
            by_contra hne
            have h1 : p 0 ^ 2 - 1 < p 1 := lt_of_le_of_ne hp.2.1 (Ne.symm hne)
            have h0sq : p 0 ^ 2 < 1 := by linarith
            exact hpint ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, h1, hlt⟩
          have hp0_lt : |p 0| < 1 := by
            have h0sq : p 0 ^ 2 < 1 := by linarith
            exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
          rw [sub24_e2p_wCore_on_lower_bdry (D.W i₀) hp.1 hlo,
              D.hF_eq i₀ (p 0) 0 (by linarith [hp.1, (D.W i₀).hrtop_pos]) (by simp; linarith [(D.W i₀).hrtop_pos])] at hu
          exact absurd hu (B.hF_arc_off_T i₀ c u (p 0) hp0_lt)
    · rcases Set.mem_iUnion.mp hWo with ⟨⟨j, hji⟩, hj⟩
      exact Or.inl (Or.inr ⟨hp, j, hji, hj⟩)
    · rcases Set.mem_iUnion.mp hCo with ⟨⟨β, hβα, hβb⟩, v, hv⟩
      rcases hCapHit β v hv with ⟨hpint, hM0⟩ | ⟨_, hβeq, _⟩
      · refine Or.inr ⟨hpint, ?_, β, v, (hM0.symm.trans hv).symm⟩
        intro hp0; subst hp0
        exact D.hNoCross_M0_M0 i₀ α₀ β hβα.symm p₀ v₀ hp₀ hEq₀_M0 ⟨v, hM0.symm.trans hv⟩
      · exact absurd hβeq hβb
    · rcases hAout with ⟨v, hv_out, hv⟩
      rcases hCapHit α₀ v hv with ⟨hpint, hM0⟩ | ⟨_, hαeq, hv_eq⟩
      · refine Or.inr ⟨hpint, ?_, α₀, v, (hM0.symm.trans hv).symm⟩
        intro hp0; subst hp0
        have hv_v0 : v = v₀ := D.hNoDP_M0_M0 i₀ α₀ p₀ v₀ hp₀ hEq₀_M0 v (hM0.symm.trans hv)
        exact hv_out.1 (by rw [hv_v0]; exact Metric.mem_ball_self hru0)
      · exact False.elim (hv_out.2 hαeq ⟨WithLp.toLp 2 ![p 0, 0], ⟨by simp; linarith [hp.1, hδs_pos i₀], by simp [hδs_pos i₀]⟩, hv_eq.symm⟩)
    · dsimp only [K_bot_out] at hBout
      split_ifs at hBout with hαb
      · exact False.elim hBout
      · rcases hBout with ⟨v, hv_out, hv⟩
        rcases hCapHit (B.baseIdx i₀) v hv with ⟨hpint, hM0⟩ | ⟨_, _, hv_eq⟩
        · refine Or.inr ⟨hpint, ?_, B.baseIdx i₀, v, (hM0.symm.trans hv).symm⟩
          intro hp0; subst hp0
          exact D.hNoCross_M0_M0 i₀ α₀ (B.baseIdx i₀) hαb p₀ v₀ hp₀ hEq₀_M0 ⟨v, hM0.symm.trans hv⟩
        · exact False.elim (hv_out ⟨WithLp.toLp 2 ![p 0, 0], ⟨by simp; linarith [hp.1, hδs_pos i₀], by simp [hδs_pos i₀]⟩, hv_eq.symm⟩)
  -- Step 3: Execute paired filled Fig. 15.9 push-off (`S24C_05A2`) + `SmoothCap4D` wrapper (`S24C_05B1A`)!
  have hfbot_eq : ∀ q : Euc 2, |q 0| ≤ 1 + δ_s i₀ → |q 1| ≤ δ_s i₀ →
      discCoreMap4D (St.M_cap (B.baseIdx i₀)).disc (B.φ_F i₀ q) = D.Φ' i₀ (parabSheetF q) := fun q hq0 hq1 => by
    have hqv : q = WithLp.toLp 2 ![q 0, q 1] := by ext k; fin_cases k <;> rfl
    have hmem_F : B.φ_F i₀ q ∈ B.φ_F i₀ '' {w : Euc 2 | |w 0| ≤ 1 + δ_s i₀ ∧ |w 1| ≤ δ_s i₀} :=
      ⟨q, ⟨hq0, hq1⟩, rfl⟩
    let vc : ClosedD2 := ⟨B.φ_F i₀ q, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
      (B.hφF_ball i₀ ⟨q, ⟨hq0.trans (by linarith [hδs_str i₀]), hq1.trans (hδs_str i₀)⟩, rfl⟩))⟩
    rw [discCoreMap4D_eq_core _ vc, St.hKeep i₀ vc hmem_F, ← discCoreMap4D_eq_core _ vc, hqv,
        D.hF_eq i₀ (q 0) (q 1) (hq0.trans (by linarith [hδs_rtop i₀])) (hq1.trans (hδs_rtop i₀))]
    change discCoreMap4D (sub24_baseCap0 outCaps (B.baseIdx i₀)).disc (B.φ_F i₀ q) = _
    rw [hqv]
    exact (B.hΦ_sheetF i₀ (q 0) (q 1) (hq0.trans (by linarith [hδs_str i₀])) (hq1.trans (hδs_str i₀))).symm
  have hKD_cl : IsClosed (stage3WhitneyObstacle P Qv.Q.S.F') := Qv.Q.S.isClosed_obstacleW
  have hv0_sub_st1 : v0Stage4Obs Qv ⊆ s24cStage1Obs Qv hLift S1 K_par :=
    Set.subset_union_left.trans (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left))
  have hKD_disj_W : ∀ p ∈ parabLens2D, (D.W i₀).wCore p ∈ stage3WhitneyObstacle P Qv.Q.S.F' → p ∈ Z_W := fun p hp hK =>
    absurd (hv0_sub_st1 (Or.inl (Or.inl (Or.inl hK))))
      (Set.disjoint_left.mp (D.W i₀).disj_K (v6attack_wCore_mem_thickening (D.W i₀) hp))
  let W_nar : FramedWhitneyDiscOnCollar4D r (extra05_r1SlabClearRadius η_fill)
      (s24cStage1Obs Qv hLift S1 K_par) (D.ρ' i₀) (D.Φ' i₀) :=
    { (D.W i₀) with
      r_top := 8 * δ_s i₀
      hrtop_pos := by linarith [hδs_pos i₀]
      hrtop_le := (by linarith [hδs_rtop i₀] : 8 * δ_s i₀ ≤ (D.W i₀).r_top).trans (D.W i₀).hrtop_le
      hrtop_lt := lt_of_le_of_lt (by linarith [hδs_rtop i₀]) (D.W i₀).hrtop_lt
      eq_topTwist_near_bdry := fun z hz => (D.W i₀).eq_topTwist_near_bdry z
        (Metric.thickening_mono (by linarith [hδs_rtop i₀]) _ hz)
      eq_parabSheetF := fun s t hs ht => (D.W i₀).eq_parabSheetF s t
        (by linarith [hδs_rtop i₀]) (by linarith [hδs_rtop i₀])
      eq_parabSheetG := fun t s hs ht => (D.W i₀).eq_parabSheetG t s
        (by linarith [hδs_rtop i₀]) (by linarith [hδs_rtop i₀]) }
  have hF_disj_W : ∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ 1 + W_nar.r_top / 8 → |q 1| ≤ W_nar.r_top / 8 →
      W_nar.wCore p = D.Φ' i₀ (parabSheetF q) → p ∈ Z_W := fun p hp q hq0 hq1 hEq => by
    have hqv : q = WithLp.toLp 2 ![q 0, q 1] := by ext k; fin_cases k <;> rfl
    have h0 : |q 0| ≤ 1 + δ_s i₀ := by change |q 0| ≤ 1 + 8 * δ_s i₀ / 8 at hq0; linarith
    have h1 : |q 1| ≤ δ_s i₀ := by change |q 1| ≤ 8 * δ_s i₀ / 8 at hq1; linarith
    exact absurd (hEq.trans (by rw [← hqv])) (hF_clr i₀ i₀ p hp (q 0) (q 1) h0 h1)
  have hfbot_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (St.M_cap (B.baseIdx i₀)).disc) :=
    (St.M_cap (B.baseIdx i₀)).disc.contMDiff_extMap.comp
      (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  obtain ⟨r_u, r_f, D_raw, H_disc, K_supp, V_fill, u_pos, u_neg, q_pos, q_neg,
    hru_pos, hru_le, hrf_pos, hrf_le,
    hKsupp_cpt, _, hKsupp_disj_avoid, hKsupp_W,
    hKsupp_Vfill, _, hVfill_disj_avoid, hVfill_W,
    hD'_Vfill, hHdisc_0, hHdisc_1, hHdisc_out_half, hHdisc_out_K, hHdisc_cases,
    hKsupp_half, hD'_out_half, hD'_out_fram, hD'_cases, hD'_rng, hD'_int, hD'_bij,
    hD'_disj_W, hup_rf, hun_rf, hup_ne, hfu_Vfill, hfbot_seg_Vfill, hCone_fill,
    hqp0, hqn0, _, _, hqp1_s, hqn1_s, hqp_ne,
    hqp_eq, hqn_eq, hqp_K, hqn_K, hsgn_ne, hsgn_opp, huniq_F, hD'_inj_ru⟩ :=
    s24c_fig15_9_push_disc_with_fill_4d W_nar (D.hρ'0 i₀) (D.hρ'1 i₀) (D.hΦ'_inj i₀) P.orient
      (St.M_cap α₀).disc (St.M_cap α₀).bij_fderiv (B.φ_F i₀) hfbot_sm.continuous (hδs_pos i₀) hfbot_eq
      hZW_fin hKD_cl hKD_disj_W hp₀ hp₀_not_ZW
      (fun p hp hne hEq => D.hNoDP_W_M0 i₀ α₀ p₀ v₀ hp₀ hEq₀_M0 p hp hne hEq)
      (hv₀_half.trans (by norm_num)) hEq₀ htr₀ hKavoid_cl hKdisj_W hF_disj_W
      isOpen_univ (fun _ _ _ _ => trivial) hru0 hBall2_open hSrcClean
  have hKsupp_disj_bdy : Disjoint K_supp (Set.range (sub24_baseCapBdry Qv α₀).map) := by
    refine hKsupp_disj_avoid.mono_right ?_
    rintro y hy
    have hv0 : y ∈ v0Stage4Obs Qv := by
      refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨α₀.1, ?_⟩))
      rcases α₀ with ⟨k, isB⟩; cases isB
      · exact Or.inl hy
      · exact Or.inr hy
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hv0_sub_st1 hv0))))))
  obtain ⟨M_α₀', hMα₀'_dmap, hMα₀'_core, hMα₀'_col, hMα₀'_rng⟩ :=
    s24c_smoothCap_of_pushed_disc (St.M_cap α₀) D_raw hD'_bij hru_pos ha0 ha_lt
      (fun u hu => hBall2_a u (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith)))
      hKsupp_disj_bdy hD'_out_fram hD'_rng hD'_int
  -- Define updated cap family `M_cap'` with transparent rewrite helpers.
  let M_cap' : ∀ α : Sub24BaseCapIdx Qv, SmoothCap4D (sub24_baseCapBdry Qv α) := fun α =>
    if h : α = α₀ then h ▸ M_α₀' else St.M_cap α
  have hM'_eq : M_cap' α₀ = M_α₀' := by dsimp only [M_cap']; rw [dite_eq_left rfl]
  have hM'_ne : ∀ {α}, α ≠ α₀ → M_cap' α = St.M_cap α := fun h => by dsimp only [M_cap']; rw [dite_eq_right h]
  have hM'_core_eq : ∀ u : ClosedD2, (M_cap' α₀).disc.core u = D_raw.core u := fun u => by
    rw [hM'_eq]; exact hMα₀'_core u
  have hM'_core_ne : ∀ {α} (h : α ≠ α₀) (u : ClosedD2), (M_cap' α).disc.core u = (St.M_cap α).disc.core u :=
    fun h u => by rw [hM'_ne h]
  have hM'_dmap_eq : ∀ u : Euc 2, discCoreMap4D (M_cap' α₀).disc u = discCoreMap4D D_raw u := fun u => by
    rw [hM'_eq]; exact hMα₀'_dmap u
  have hM'_dmap_ne : ∀ {α} (h : α ≠ α₀) (u : Euc 2),
      discCoreMap4D (M_cap' α).disc u = discCoreMap4D (St.M_cap α).disc u :=
    fun h u => by rw [hM'_ne h]
  have hM'_core_out : ∀ (α : Sub24BaseCapIdx Qv) (u : ClosedD2),
      (α ≠ α₀ ∨ u.1 ∉ Metric.ball v₀.1 (r_u / 2)) → (M_cap' α).disc.core u = (St.M_cap α).disc.core u := by
    intro α u h
    by_cases hα : α = α₀
    · subst hα; rw [hM'_core_eq]; exact hD'_out_half u (h.resolve_left (not_not.mpr rfl))
    · exact hM'_core_ne hα u
  have hM'_dmap_ev_old : ∀ (α : Sub24BaseCapIdx Qv) (u : ClosedD2),
      ‖(u : Euc 2)‖ < 1 / 2 → (α ≠ α₀ ∨ u.1 ∉ Metric.closedBall v₀.1 (r_u / 2)) →
      discCoreMap4D (M_cap' α).disc =ᶠ[𝓝 u.1] discCoreMap4D (St.M_cap α).disc := by
    intro α u hu_half hor
    by_cases hα : α = α₀
    · subst hα
      have hout := hor.resolve_left (not_not.mpr rfl)
      have hopen : IsOpen (OpenD2 ∩ (Metric.closedBall v₀.1 (r_u / 2))ᶜ) :=
        Metric.isOpen_ball.inter Metric.isClosed_closedBall.isOpen_compl
      have hmem : u.1 ∈ OpenD2 ∩ (Metric.closedBall v₀.1 (r_u / 2))ᶜ :=
        ⟨mem_ball_zero_iff.mpr (hu_half.trans (by norm_num)), hout⟩
      filter_upwards [hopen.mem_nhds hmem] with w hw
      let wc : ClosedD2 := ⟨w, Metric.ball_subset_closedBall hw.1⟩
      rw [discCoreMap4D_eq_core _ wc, discCoreMap4D_eq_core _ wc, hM'_core_eq]
      exact hD'_out_half wc fun hb => hw.2 (Metric.ball_subset_closedBall hb)
    · exact Filter.EventuallyEq.of_eq (funext (hM'_dmap_ne hα))
  -- Step 4: Construct the new finger points `(u_pos_c, w_pos_c), (u_neg_c, w_neg_c)` and filling disc `D_fg` in `V_fill`!
  set β₀ : Sub24BaseCapIdx Qv := B.baseIdx i₀
  have hup_ball2 : u_pos ∈ Metric.closedBall v₀.1 (2 * r_u0) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hup_rf)
  have hun_ball2 : u_neg ∈ Metric.closedBall v₀.1 (2 * r_u0) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hun_rf)
  have hup_half : ‖u_pos‖ < 1 / 2 := (hBall2_a u_pos hup_ball2).trans ha_lt
  have hun_half : ‖u_neg‖ < 1 / 2 := (hBall2_a u_neg hun_ball2).trans ha_lt
  let u_pos_c : ClosedD2 := ⟨u_pos, Metric.ball_subset_closedBall (hBall2_open hup_ball2)⟩
  let u_neg_c : ClosedD2 := ⟨u_neg, Metric.ball_subset_closedBall (hBall2_open hun_ball2)⟩
  have hwp_half : ‖B.φ_F i₀ q_pos‖ < 1 / 2 :=
    mem_ball_zero_iff.mp (B.hφF_ball i₀ ⟨q_pos, ⟨by linarith [B.hδs0 i₀], hqp1_s.le.trans (hδs_str i₀)⟩, rfl⟩)
  have hwn_half : ‖B.φ_F i₀ q_neg‖ < 1 / 2 :=
    mem_ball_zero_iff.mp (B.hφF_ball i₀ ⟨q_neg, ⟨by linarith [B.hδs0 i₀], hqn1_s.le.trans (hδs_str i₀)⟩, rfl⟩)
  let w_pos_c : ClosedD2 := ⟨B.φ_F i₀ q_pos, Metric.ball_subset_closedBall (mem_ball_zero_iff.mpr (hwp_half.trans (by norm_num)))⟩
  let w_neg_c : ClosedD2 := ⟨B.φ_F i₀ q_neg, Metric.ball_subset_closedBall (mem_ball_zero_iff.mpr (hwn_half.trans (by norm_num)))⟩
  have hM'_keep_F : ∀ q : Euc 2, |q 0| ≤ 1 + δ_s i₀ → |q 1| ≤ δ_s i₀ →
      discCoreMap4D (M_cap' β₀).disc (B.φ_F i₀ q) = D.Φ' i₀ (parabSheetF q) := fun q hq0 hq1 => by
    have hq_ball : B.φ_F i₀ q ∈ OpenD2 := Metric.ball_subset_ball (by norm_num)
      (B.hφF_ball i₀ ⟨q, ⟨hq0.trans (by linarith [hδs_str i₀]), hq1.trans (hδs_str i₀)⟩, rfl⟩)
    let vc : ClosedD2 := ⟨B.φ_F i₀ q, Metric.ball_subset_closedBall hq_ball⟩
    rw [discCoreMap4D_eq_core _ vc]
    have hout : α₀ ≠ β₀ ∨ vc.1 ∉ Metric.ball v₀.1 (r_u / 2) := by
      by_cases hαb : α₀ = β₀
      · right; intro hb
        have h2 : vc.1 ∈ Metric.closedBall v₀.1 (2 * r_u0) :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hb)
        have hPk : vc.1 ∈ P_keep := Set.mem_iUnion.mpr ⟨⟨i₀, hαb.symm⟩, q, ⟨hq0, hq1⟩, rfl⟩
        exact hBall2_notBad vc.1 h2 (Or.inl (Or.inl (Or.inr hPk)))
      · exact Or.inl hαb
    rw [hM'_core_out β₀ vc (hout.imp Ne.symm id), ← discCoreMap4D_eq_core _ vc]
    exact hfbot_eq q hq0 hq1
  have hpos_hit : (M_cap' α₀).disc.core u_pos_c = (M_cap' β₀).disc.core w_pos_c := by
    rw [← discCoreMap4D_eq_core (M_cap' α₀).disc u_pos_c, hM'_dmap_eq u_pos, hqp_eq]
    rw [← hM'_keep_F q_pos (by linarith [hδs_pos i₀]) hqp1_s.le, discCoreMap4D_eq_core _ w_pos_c]
  have hneg_hit : (M_cap' α₀).disc.core u_neg_c = (M_cap' β₀).disc.core w_neg_c := by
    rw [← discCoreMap4D_eq_core (M_cap' α₀).disc u_neg_c, hM'_dmap_eq u_neg, hqn_eq]
    rw [← hM'_keep_F q_neg (by linarith [hδs_pos i₀]) hqn1_s.le, discCoreMap4D_eq_core _ w_neg_c]
  have hup_ne_c : u_pos_c ≠ u_neg_c := fun h => hup_ne (congrArg Subtype.val h)
  have hwp_ne_c : w_pos_c ≠ w_neg_c := fun h => hqp_ne ((B.φ_F i₀).injective (congrArg Subtype.val h))
  have hPair_ne_pos : (α₀, u_pos_c) ≠ (β₀, w_pos_c) := fun h => by
    have hαb : α₀ = β₀ := congrArg Prod.fst h
    have huv : u_pos = B.φ_F i₀ q_pos := congrArg (fun x => (x.2 : Euc 2)) h
    have hPk : u_pos ∈ P_keep := Set.mem_iUnion.mpr ⟨⟨i₀, hαb.symm⟩, q_pos, ⟨by linarith [hδs_pos i₀], hqp1_s.le⟩, huv.symm⟩
    exact hBall2_notBad u_pos hup_ball2 (Or.inl (Or.inl (Or.inr hPk)))
  have hPair_ne_neg : (α₀, u_neg_c) ≠ (β₀, w_neg_c) := fun h => by
    have hαb : α₀ = β₀ := congrArg Prod.fst h
    have huv : u_neg = B.φ_F i₀ q_neg := congrArg (fun x => (x.2 : Euc 2)) h
    have hPk : u_neg ∈ P_keep := Set.mem_iUnion.mpr ⟨⟨i₀, hαb.symm⟩, q_neg, ⟨by linarith [hδs_pos i₀], hqn1_s.le⟩, huv.symm⟩
    exact hBall2_notBad u_neg hun_ball2 (Or.inl (Or.inl (Or.inr hPk)))
  -- Fill the new finger loop in `V_fill` via `hCone_fill`!
  let γ_fg : C(BoundaryS1, M) :=
    whitneySegLoop (M_cap' α₀).disc.core (M_cap' β₀).disc.core u_pos_c u_neg_c w_pos_c w_neg_c hpos_hit hneg_hit
  have hγ_fg_Vfill : Set.range γ_fg ⊆ V_fill := by
    rintro _ ⟨z, rfl⟩
    have ht0 : 0 ≤ (1 - (z : Euc 2) 0) / 2 := by
      have h0 := abs_le.mp (by simpa [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp z.2] using PiLp.norm_apply_le (z : Euc 2) (0 : Fin 2))
      linarith
    have ht1 : (1 - (z : Euc 2) 0) / 2 ≤ 1 := by
      have h0 := abs_le.mp (by simpa [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp z.2] using PiLp.norm_apply_le (z : Euc 2) (0 : Fin 2))
      linarith
    set t := (1 - (z : Euc 2) 0) / 2
    change (if (0 : ℝ) ≤ (z : Euc 2) 1
        then (M_cap' α₀).disc.core (closedD2Seg u_pos_c u_neg_c t ht0 ht1)
        else (M_cap' β₀).disc.core (closedD2Seg w_pos_c w_neg_c t ht0 ht1)) ∈ V_fill
    split_ifs
    · rw [← discCoreMap4D_eq_core, hM'_dmap_eq]
      exact hfu_Vfill _ (convex_ball v₀.1 r_f hup_rf hun_rf (sub_nonneg.mpr ht1) ht0 (by ring))
    · have hbase : (St.M_cap β₀).disc.core (closedD2Seg w_pos_c w_neg_c t ht0 ht1) ∈ V_fill := by
        rw [← discCoreMap4D_eq_core]; exact hfbot_seg_Vfill t ⟨ht0, ht1⟩
      by_cases hαb : α₀ = β₀
      · rw [← hαb] at hbase ⊢; rw [hM'_core_eq]; exact hD'_Vfill _ hbase
      · rw [hM'_core_ne (Ne.symm hαb)]; exact hbase
  obtain ⟨D_fg, hDfg_bdry, hDfg_Vfill⟩ := hCone_fill γ_fg hγ_fg_Vfill
  let F_push_new : Set M := Set.range D_fg
  have hFnew_cpt : IsCompact F_push_new := isCompact_range D_fg.continuous
  -- Helper: horizontal reflection `(x, y) ↦ (-x, y)` swaps `(x₁, y₁) ↔ (x₂, y₂)` on `whitneySegLoop`.
  have hLoop_flip : ∀ {f g : C(ClosedD2, M)} {x₁ x₂ y₁ y₂ : ClosedD2}
      {h₁ : f x₁ = g y₁} {h₂ : f x₂ = g y₂} (D_0 : C(ClosedD2, M)),
      (∀ z : BoundaryS1, D_0 (boundaryS1ToD2 z) = whitneySegLoop f g x₁ x₂ y₁ y₂ h₁ h₂ z) →
      ∃ D_1 : C(ClosedD2, M),
        (∀ z : BoundaryS1, D_1 (boundaryS1ToD2 z) = whitneySegLoop f g x₂ x₁ y₂ y₁ h₂ h₁ z) ∧
        Set.range D_1 ⊆ Set.range D_0 := by
    intro f g x₁ x₂ y₁ y₂ h₁ h₂ D_0 hD0
    let reflX : ClosedD2 → ClosedD2 := fun w =>
      ⟨WithLp.toLp 2 ![-(w : Euc 2) 0, (w : Euc 2) 1], by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖WithLp.toLp 2 ![-(w : Euc 2) 0, (w : Euc 2) 1]‖ ^ 2 = ‖(w : Euc 2)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
          simp [Real.norm_eq_abs, sq_abs]
        have hw := mem_closedBall_zero_iff.mp w.2
        nlinarith [norm_nonneg (WithLp.toLp 2 ![-(w : Euc 2) 0, (w : Euc 2) 1]), norm_nonneg (w : Euc 2)]⟩
    have hrefl_cont : Continuous reflX := Continuous.subtype_mk
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun k => by
        fin_cases k
        · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val).neg
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val)) _
    refine ⟨D_0.comp ⟨reflX, hrefl_cont⟩, fun z => ?_, by rintro _ ⟨w, rfl⟩; exact ⟨reflX w, rfl⟩⟩
    let z' : BoundaryS1 := ⟨WithLp.toLp 2 ![-(z : Euc 2) 0, (z : Euc 2) 1], by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖WithLp.toLp 2 ![-(z : Euc 2) 0, (z : Euc 2) 1]‖ ^ 2 = ‖(z : Euc 2)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      rw [mem_sphere_zero_iff_norm.mp z.2] at hsq
      nlinarith [norm_nonneg (WithLp.toLp 2 ![-(z : Euc 2) 0, (z : Euc 2) 1])]⟩
    change D_0 (boundaryS1ToD2 z') = _
    rw [hD0 z']
    have h0eq : (z' : Euc 2) 0 = -(z : Euc 2) 0 := rfl
    have h1eq : (z' : Euc 2) 1 = (z : Euc 2) 1 := rfl
    have ht_b : ∀ w : BoundaryS1, 0 ≤ (1 - (w : Euc 2) 0) / 2 ∧ (1 - (w : Euc 2) 0) / 2 ≤ 1 := fun w => by
      have h0 := abs_le.mp (by simpa [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp w.2] using PiLp.norm_apply_le (w : Euc 2) (0 : Fin 2))
      exact ⟨by linarith, by linarith⟩
    change (if (0 : ℝ) ≤ (z' : Euc 2) 1 then f (closedD2Seg x₁ x₂ ((1 - (z' : Euc 2) 0) / 2) (ht_b z').1 (ht_b z').2)
        else g (closedD2Seg y₁ y₂ ((1 - (z' : Euc 2) 0) / 2) (ht_b z').1 (ht_b z').2)) =
      (if (0 : ℝ) ≤ (z : Euc 2) 1 then f (closedD2Seg x₂ x₁ ((1 - (z : Euc 2) 0) / 2) (ht_b z).1 (ht_b z).2)
        else g (closedD2Seg y₂ y₁ ((1 - (z : Euc 2) 0) / 2) (ht_b z).1 (ht_b z).2))
    have hseg_eq : ∀ a b : ClosedD2,
        closedD2Seg a b ((1 - (z' : Euc 2) 0) / 2) (ht_b z').1 (ht_b z').2 =
        closedD2Seg b a ((1 - (z : Euc 2) 0) / 2) (ht_b z).1 (ht_b z).2 := fun a b => by
      apply Subtype.ext; change (1 - (1 - (z' : Euc 2) 0) / 2) • (a : Euc 2) + ((1 - (z' : Euc 2) 0) / 2) • (b : Euc 2) =
        (1 - (1 - (z : Euc 2) 0) / 2) • (b : Euc 2) + ((1 - (z : Euc 2) 0) / 2) • (a : Euc 2)
      rw [h0eq]
      have hA : 1 - (1 - -(z : Euc 2) 0) / 2 = (1 - (z : Euc 2) 0) / 2 := by ring
      have hB : (1 - -(z : Euc 2) 0) / 2 = 1 - (1 - (z : Euc 2) 0) / 2 := by ring
      rw [hA, hB, add_comm]
    rw [h1eq, hseg_eq x₁ x₂, hseg_eq y₁ y₂]
  -- Step 5: Exact intersection classification, signs, pairings, fillings, and `Sub24E2PState (n + 1)`!
  let S_old : ∀ α β : Sub24BaseCapIdx Qv, Set (ClosedD2 × ClosedD2) := fun α β =>
    {p : ClosedD2 × ClosedD2 | (α, p.1) ≠ (β, p.2) ∧ (St.M_cap α).disc.core p.1 = (St.M_cap β).disc.core p.2}
  let S_new : ∀ α β : Sub24BaseCapIdx Qv, Set (ClosedD2 × ClosedD2) := fun α β =>
    {p : ClosedD2 × ClosedD2 | (α, p.1) ≠ (β, p.2) ∧ (M_cap' α).disc.core p.1 = (M_cap' β).disc.core p.2}
  have hOld_out_ball2 : ∀ {α β : Sub24BaseCapIdx Qv} {u v : ClosedD2}, (u, v) ∈ S_old α β →
      (α = α₀ → u.1 ∉ Metric.closedBall v₀.1 (2 * r_u0)) ∧
      (β = α₀ → v.1 ∉ Metric.closedBall v₀.1 (2 * r_u0)) := by
    intro α β u v ⟨hne, hEq⟩
    refine ⟨fun hα hmem => ?_, fun hβ hmem => ?_⟩
    · subst hα; exact hBall2_notBad u.1 hmem (Or.inl (Or.inr ⟨u, rfl, β, v, hne, hEq⟩))
    · subst hβ; exact hBall2_notBad v.1 hmem (Or.inl (Or.inr ⟨v, rfl, α, u, Ne.symm hne, hEq.symm⟩))
  have hOld_sub_new : ∀ α β, S_old α β ⊆ S_new α β := fun α β ⟨u, v⟩ hp => by
    refine ⟨hp.1, ?_⟩
    have h1 : (M_cap' α).disc.core u = (St.M_cap α).disc.core u :=
      hM'_core_out α u (by
        by_cases hα : α = α₀
        · right; intro hb; exact (hOld_out_ball2 hp).1 hα (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hb))
        · exact Or.inl hα)
    have h2 : (M_cap' β).disc.core v = (St.M_cap β).disc.core v :=
      hM'_core_out β v (by
        by_cases hβ : β = α₀
        · right; intro hb; exact (hOld_out_ball2 hp).2 hβ (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hb))
        · exact Or.inl hβ)
    rw [h1, h2]; exact hp.2
  have hMoved_hit_char : ∀ {β : Sub24BaseCapIdx Qv} {u v : ClosedD2},
      (α₀, u) ≠ (β, v) → (M_cap' α₀).disc.core u = (M_cap' β).disc.core v →
      (M_cap' α₀).disc.core u ≠ (St.M_cap α₀).disc.core u →
      β = β₀ ∧ ((u = u_pos_c ∧ v = w_pos_c) ∨ (u = u_neg_c ∧ v = w_neg_c)) := by
    intro β u v hne hEq hmov
    have hu_half : u.1 ∈ Metric.ball v₀.1 (r_u / 2) := by
      by_contra hout; exact hmov (hM'_core_out α₀ u (Or.inr hout))
    have hu_ru : u.1 ∈ Metric.closedBall v₀.1 r_u :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hu_half)
    have hy_K : (M_cap' α₀).disc.core u ∈ K_supp := by
      rw [hM'_core_eq] at hmov ⊢
      exact ((hD'_cases u).resolve_left hmov).2
    have hv_unmov : (M_cap' β).disc.core v = (St.M_cap β).disc.core v := by
      by_contra hv_mov
      have hβα : β = α₀ := by
        by_contra hneβ; exact hv_mov (hM'_core_ne hneβ v)
      subst hβα
      have hv_half : v.1 ∈ Metric.ball v₀.1 (r_u / 2) := by
        by_contra hout; exact hv_mov (hM'_core_out α₀ v (Or.inr hout))
      have hv_ru : v.1 ∈ Metric.closedBall v₀.1 r_u :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hv_half)
      rw [hM'_core_eq, hM'_core_eq] at hEq
      have hSt_eq := hD'_inj_ru u v hu_ru hv_ru hEq
      have hu_inj : u.1 ∈ Metric.ball v₀.1 r_inj :=
        hBall2_inj (Metric.closedBall_subset_closedBall (by linarith) hu_ru)
      have hv_inj : v.1 ∈ Metric.ball v₀.1 r_inj :=
        hBall2_inj (Metric.closedBall_subset_closedBall (by linarith) hv_ru)
      exact hne (by rw [hrinj hu_inj hv_inj hSt_eq])
    have hv_K : (St.M_cap β).disc.core v ∈ K_supp := by rw [← hv_unmov, ← hEq]; exact hy_K
    have hv_not_ball : β = α₀ → v.1 ∉ Metric.ball v₀.1 r_u0 := fun hβα hvb => by
      subst hβα
      have hv_half : v.1 ∈ Metric.ball v₀.1 (r_u / 2) :=
        hKsupp_half v.1 (Metric.ball_subset_closedBall hvb) (by rw [discCoreMap4D_eq_core]; exact hv_K)
      have hv_ru : v.1 ∈ Metric.closedBall v₀.1 r_u :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hv_half)
      have hD'_eq : D_raw.core u = D_raw.core v := by rw [← hM'_core_eq, ← hM'_core_eq]; exact hEq
      have hSt_eq := hD'_inj_ru u v hu_ru hv_ru hD'_eq
      have hu_inj : u.1 ∈ Metric.ball v₀.1 r_inj :=
        hBall2_inj (Metric.closedBall_subset_closedBall (by linarith) hu_ru)
      have hv_inj : v.1 ∈ Metric.ball v₀.1 r_inj :=
        hBall2_inj (Metric.closedBall_subset_closedBall (by linarith) hv_ru)
      exact hne (by rw [hrinj hu_inj hv_inj hSt_eq])
    have hβ_eq : β = β₀ := by
      by_contra hβb
      by_cases hβα : β = α₀
      · subst hβα
        have hv_S : v ∈ S_α₀_out := ⟨hv_not_ball rfl, fun h => absurd h hβb⟩
        exact Set.disjoint_left.mp hKsupp_disj_avoid hv_K (Or.inl (Or.inr ⟨v, hv_S, rfl⟩))
      · exact Set.disjoint_left.mp hKsupp_disj_avoid hv_K
          (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨β, hβα, hβb⟩, v, rfl⟩))))
    subst hβ_eq
    have hv_strip : v.1 ∈ OpenStripF := by
      by_contra hnot
      by_cases hαb : α₀ = β₀
      · have hv_S : v ∈ S_α₀_out := ⟨hv_not_ball hαb.symm, fun _ => hnot⟩
        rw [← hαb] at hv_K
        exact Set.disjoint_left.mp hKsupp_disj_avoid hv_K (Or.inl (Or.inr ⟨v, hv_S, rfl⟩))
      · have hBmem : (St.M_cap β₀).disc.core v ∈ K_bot_out := by
          dsimp only [K_bot_out]; rw [ite_eq_right hαb]; exact ⟨v, hnot, rfl⟩
        exact Set.disjoint_left.mp hKsupp_disj_avoid hv_K (Or.inr hBmem)
    rcases hv_strip with ⟨q, ⟨hq0, hq1⟩, hqv⟩
    have hEq_F : discCoreMap4D D_raw u.1 = D.Φ' i₀ (parabSheetF q) := by
      rw [discCoreMap4D_eq_core, ← hM'_core_eq, hEq, hv_unmov, ← discCoreMap4D_eq_core, ← hqv]
      exact hfbot_eq q hq0.le hq1.le
    have hIn_K : discCoreMap4D D_raw u.1 ∈ K_supp := by rw [discCoreMap4D_eq_core, ← hM'_core_eq]; exact hy_K
    have hq0_W : |q 0| ≤ 1 + W_nar.r_top / 8 := by change |q 0| ≤ 1 + 8 * δ_s i₀ / 8; linarith
    have hq1_W : |q 1| ≤ W_nar.r_top / 8 := by change |q 1| ≤ 8 * δ_s i₀ / 8; linarith
    refine ⟨rfl, ?_⟩
    rcases huniq_F u.1 hu_ru q hq0_W hq1_W hEq_F hIn_K with ⟨hu_e, hq_e⟩ | ⟨hu_e, hq_e⟩
    · left; exact ⟨Subtype.ext hu_e, Subtype.ext (by rw [← hqv, hq_e])⟩
    · right; exact ⟨Subtype.ext hu_e, Subtype.ext (by rw [← hqv, hq_e])⟩
  have hNew_hit_cases : ∀ {α β : Sub24BaseCapIdx Qv} {u v : ClosedD2}, (u, v) ∈ S_new α β →
      (u, v) ∈ S_old α β ∨
      (α = α₀ ∧ β = β₀ ∧ ((u = u_pos_c ∧ v = w_pos_c) ∨ (u = u_neg_c ∧ v = w_neg_c))) ∨
      (α = β₀ ∧ β = α₀ ∧ ((u = w_pos_c ∧ v = u_pos_c) ∨ (u = w_neg_c ∧ v = u_neg_c))) := by
    intro α β u v ⟨hne, hEq⟩
    by_cases hm1 : (M_cap' α).disc.core u ≠ (St.M_cap α).disc.core u
    · have hα : α = α₀ := by by_contra h; exact hm1 (hM'_core_ne h u)
      subst hα
      obtain ⟨hβ, hc⟩ := hMoved_hit_char hne hEq hm1
      exact Or.inr (Or.inl ⟨rfl, hβ, hc⟩)
    · push Not at hm1
      by_cases hm2 : (M_cap' β).disc.core v ≠ (St.M_cap β).disc.core v
      · have hβ : β = α₀ := by by_contra h; exact hm2 (hM'_core_ne h v)
        subst hβ
        obtain ⟨hα, hc⟩ := hMoved_hit_char (Ne.symm hne) hEq.symm hm2
        exact Or.inr (Or.inr ⟨hα, rfl, hc.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩)⟩)
      · push Not at hm2
        exact Or.inl ⟨hne, hm1.symm.trans (hEq.trans hm2)⟩
  -- Local sign & transversality congruence helpers:
  have hSign_ev : ∀ {f₁ f₂ g₁ g₂ : Euc 2 → M} {x y : Euc 2},
      f₁ =ᶠ[𝓝 x] f₂ → g₁ =ᶠ[𝓝 y] g₂ →
      manifoldTransverseSign4D P.orient f₁ g₁ x y = manifoldTransverseSign4D P.orient f₂ g₂ x y := by
    intro f₁ f₂ g₁ g₂ x y hf hg
    have hfx : f₁ x = f₂ x := hf.self_of_nhds
    unfold manifoldTransverseSign4D; dsimp only; rw [hfx]; congr 1
    unfold transverseSign
    have htd : transverseDiffMap (show 2 + 2 = 4 by norm_num) (chartAt Euc4 (f₂ x) ∘ f₁) (chartAt Euc4 (f₂ x) ∘ g₁) x y =
        transverseDiffMap (show 2 + 2 = 4 by norm_num) (chartAt Euc4 (f₂ x) ∘ f₂) (chartAt Euc4 (f₂ x) ∘ g₂) x y := by
      ext v; simp [transverseDiffMap, (hf.fun_comp _).fderiv_eq, (hg.fun_comp _).fderiv_eq]
    rw [htd]
  have hTr_ev : ∀ {f₁ f₂ g₁ g₂ : Euc 2 → M} {x y : Euc 2},
      f₁ =ᶠ[𝓝 x] f₂ → g₁ =ᶠ[𝓝 y] g₂ →
      IsManifoldTransverseAt 4 f₁ g₁ x y → IsManifoldTransverseAt 4 f₂ g₂ x y := by
    intro f₁ f₂ g₁ g₂ x y hf hg htr hEq
    have hfx : f₁ x = f₂ x := hf.self_of_nhds
    have hgy : g₁ y = g₂ y := hg.self_of_nhds
    have hbase := htr (hfx.trans (hEq.trans hgy.symm))
    change LinearMap.range (fderiv ℝ (chartAt Euc4 (f₂ x) ∘ f₂) x).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (chartAt Euc4 (f₂ x) ∘ g₂) y).toLinearMap = ⊤
    rw [← (hf.fun_comp _).fderiv_eq, ← (hg.fun_comp _).fderiv_eq, ← hfx]; exact hbase
  -- Transfer opposite nonzero `manifoldTransverseSign4D` from `Φ' i₀ ∘ parabSheetF` to `M_cap' β₀`!
  have hM'β₀_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (M_cap' β₀).disc) :=
    (M_cap' β₀).disc.contMDiff_extMap.comp
      (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  obtain ⟨s_φ, hsφ_pm, hsφ_eq⟩ :=
    s24c_sign_comp_right_diffeo_const P.orient (f := discCoreMap4D (M_cap' α₀).disc) hM'β₀_sm (B.φ_F i₀) (B.hφF_cd i₀) (B.hφF_inv i₀)
  have hEv_F_q : ∀ q : Euc 2, |q 0| < 1 + δ_s i₀ → |q 1| < δ_s i₀ →
      (discCoreMap4D (M_cap' β₀).disc ∘ B.φ_F i₀) =ᶠ[𝓝 q] (D.Φ' i₀ ∘ parabSheetF) := fun q hq0 hq1 => by
    have hopen : IsOpen {w : Euc 2 | |w 0| < 1 + δ_s i₀ ∧ |w 1| < δ_s i₀} :=
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hq0, hq1⟩] with w hw
    exact hM'_keep_F w hw.1.le hw.2.le
  have hSign_fg_pos_ne : manifoldTransverseSign4D P.orient
      (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) u_pos_c.1 w_pos_c.1 ≠ 0 := by
    have h1 := hSign_ev (Filter.EventuallyEq.of_eq (funext hM'_dmap_eq))
      (hEv_F_q q_pos (by linarith [hδs_pos i₀]) hqp1_s) (x := u_pos)
    have h2 := hsφ_eq u_pos q_pos (by rw [hM'_dmap_eq, hqp_eq, ← hM'_keep_F q_pos (by linarith [hδs_pos i₀]) hqp1_s.le])
    have hsne : s_φ ≠ 0 := by rcases hsφ_pm with rfl | rfl <;> decide
    intro h0; apply hsgn_ne; rw [← h1, h2]; change s_φ * _ = 0; rw [h0, mul_zero]
  have hSign_fg_opp : manifoldTransverseSign4D P.orient
      (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) u_neg_c.1 w_neg_c.1 =
      -manifoldTransverseSign4D P.orient
      (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) u_pos_c.1 w_pos_c.1 := by
    have hp1 := hSign_ev (Filter.EventuallyEq.of_eq (funext hM'_dmap_eq))
      (hEv_F_q q_pos (by linarith [hδs_pos i₀]) hqp1_s) (x := u_pos)
    have hn1 := hSign_ev (Filter.EventuallyEq.of_eq (funext hM'_dmap_eq))
      (hEv_F_q q_neg (by linarith [hδs_pos i₀]) hqn1_s) (x := u_neg)
    have hp2 := hsφ_eq u_pos q_pos (by rw [hM'_dmap_eq, hqp_eq, ← hM'_keep_F q_pos (by linarith [hδs_pos i₀]) hqp1_s.le])
    have hn2 := hsφ_eq u_neg q_neg (by rw [hM'_dmap_eq, hqn_eq, ← hM'_keep_F q_neg (by linarith [hδs_pos i₀]) hqn1_s.le])
    have hmul : s_φ * manifoldTransverseSign4D P.orient (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) u_pos_c.1 w_pos_c.1 =
        -(s_φ * manifoldTransverseSign4D P.orient (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) u_neg_c.1 w_neg_c.1) := by
      change s_φ * manifoldTransverseSign4D P.orient (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) u_pos (B.φ_F i₀ q_pos) =
        -(s_φ * manifoldTransverseSign4D P.orient (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) u_neg (B.φ_F i₀ q_neg))
      rw [← hp2, ← hn2, hp1, hn1]; exact hsgn_opp
    rcases hsφ_pm with hs1 | hs1 <;> rw [hs1] at hmul <;> linarith
  have hSign_fg_abs : |manifoldTransverseSign4D P.orient
      (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) u_pos_c.1 w_pos_c.1| = 1 :=
    s24c_sign_abs_one_of_ne_zero P.orient hSign_fg_pos_ne
  have hSign_fg_neg_ne : manifoldTransverseSign4D P.orient
      (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) u_neg_c.1 w_neg_c.1 ≠ 0 := by
    rw [hSign_fg_opp]; exact neg_ne_zero.mpr hSign_fg_pos_ne
  have hSign_swap_pos : manifoldTransverseSign4D P.orient
      (discCoreMap4D (M_cap' β₀).disc) (discCoreMap4D (M_cap' α₀).disc) w_pos_c.1 u_pos_c.1 =
      manifoldTransverseSign4D P.orient
      (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) u_pos_c.1 w_pos_c.1 :=
    manifoldTransverseSign4D_swap P.orient (by rw [discCoreMap4D_eq_core _ u_pos_c, discCoreMap4D_eq_core _ w_pos_c]; exact hpos_hit)
  have hSign_swap_neg : manifoldTransverseSign4D P.orient
      (discCoreMap4D (M_cap' β₀).disc) (discCoreMap4D (M_cap' α₀).disc) w_neg_c.1 u_neg_c.1 =
      manifoldTransverseSign4D P.orient
      (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) u_neg_c.1 w_neg_c.1 :=
    manifoldTransverseSign4D_swap P.orient (by rw [discCoreMap4D_eq_core _ u_neg_c, discCoreMap4D_eq_core _ w_neg_c]; exact hneg_hit)
  have hSign_old_eq : ∀ (α β : Sub24BaseCapIdx Qv) (p : ClosedD2 × ClosedD2), p ∈ S_old α β →
      manifoldTransverseSign4D P.orient (discCoreMap4D (M_cap' α).disc) (discCoreMap4D (M_cap' β).disc) p.1.1 p.2.1 =
      manifoldTransverseSign4D P.orient (discCoreMap4D (St.M_cap α).disc) (discCoreMap4D (St.M_cap β).disc) p.1.1 p.2.1 := by
    intro α β ⟨u, v⟩ hp
    have hin := St.hHit_inner α β u v hp.1 hp.2
    have hEv1 := hM'_dmap_ev_old α u hin.1 (by
      by_cases hα : α = α₀
      · right; intro hb; exact (hOld_out_ball2 hp).1 hα (Metric.closedBall_subset_closedBall (by linarith) hb)
      · exact Or.inl hα)
    have hEv2 := hM'_dmap_ev_old β v hin.2 (by
      by_cases hβ : β = α₀
      · right; intro hb; exact (hOld_out_ball2 hp).2 hβ (Metric.closedBall_subset_closedBall (by linarith) hb)
      · exact Or.inl hβ)
    exact hSign_ev hEv1 hEv2
  -- Non-membership of new finger pairs in `S_old`:
  have hNew_not_old_1 : (u_pos_c, w_pos_c) ∉ S_old α₀ β₀ := fun h =>
    (hOld_out_ball2 h).1 rfl hup_ball2
  have hNew_not_old_2 : (u_neg_c, w_neg_c) ∉ S_old α₀ β₀ := fun h =>
    (hOld_out_ball2 h).1 rfl hun_ball2
  have hNew_not_old_3 : (w_pos_c, u_pos_c) ∉ S_old β₀ α₀ := fun h =>
    (hOld_out_ball2 h).2 rfl hup_ball2
  have hNew_not_old_4 : (w_neg_c, u_neg_c) ∉ S_old β₀ α₀ := fun h =>
    (hOld_out_ball2 h).2 rfl hun_ball2
  have hU_ne_W : ∀ (u w : ClosedD2), (u = u_pos_c ∨ u = u_neg_c) → (w = w_pos_c ∨ w = w_neg_c) →
      α₀ = β₀ → u ≠ w := by
    intro u w hu hw hself heq
    have hu_b : u.1 ∈ Metric.closedBall v₀.1 (2 * r_u0) := by
      rcases hu with rfl | rfl <;> assumption
    have hw_P : w.1 ∈ P_keep := by
      rcases hw with rfl | rfl
      · exact Set.mem_iUnion.mpr ⟨⟨i₀, hself.symm⟩, q_pos, ⟨by linarith [hδs_pos i₀], hqp1_s.le⟩, rfl⟩
      · exact Set.mem_iUnion.mpr ⟨⟨i₀, hself.symm⟩, q_neg, ⟨by linarith [hδs_pos i₀], hqn1_s.le⟩, rfl⟩
    exact hBall2_notBad u.1 hu_b (Or.inl (Or.inl (Or.inr (by rw [heq]; exact hw_P))))
  -- Build `pair' α β` cleanly by cases on `(α, β)`!
  let sgn' : ∀ α β : Sub24BaseCapIdx Qv, ClosedD2 × ClosedD2 → ℤ := fun α β p =>
    manifoldTransverseSign4D P.orient (discCoreMap4D (M_cap' α).disc) (discCoreMap4D (M_cap' β).disc) p.1.1 p.2.1
  let pair' : ∀ α β : Sub24BaseCapIdx Qv, SwarmV5.SwarmFiniteOppositePairing (S_new α β) (sgn' α β) := fun α β =>
    if h1 : α = α₀ ∧ β = β₀ then
      if hself : α₀ = β₀ then
        have hS : (S_old α β ∪ {(u_pos_c, w_pos_c), (u_neg_c, w_neg_c)}) ∪ {(w_pos_c, u_pos_c), (w_neg_c, u_neg_c)} = S_new α β := by
          rcases h1 with ⟨rfl, rfl⟩; ext ⟨u, v⟩; constructor
          · rintro ((h | (h | h)) | (h | h))
            · exact hOld_sub_new α₀ β₀ h
            · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; exact ⟨hPair_ne_pos, hpos_hit⟩
            · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; exact ⟨hPair_ne_neg, hneg_hit⟩
            · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
              refine ⟨fun heq => hU_ne_W u_pos_c w_pos_c (Or.inl rfl) (Or.inl rfl) hself (congrArg Prod.snd heq).symm, ?_⟩
              have hh := hpos_hit; rw [hself] at hh ⊢; exact hh.symm
            · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
              refine ⟨fun heq => hU_ne_W u_neg_c w_neg_c (Or.inr rfl) (Or.inr rfl) hself (congrArg Prod.snd heq).symm, ?_⟩
              have hh := hneg_hit; rw [hself] at hh ⊢; exact hh.symm
          · intro hp
            rcases hNew_hit_cases hp with ho | ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact Or.inl (Or.inl ho)
            · exact Or.inl (Or.inr (Or.inl rfl))
            · exact Or.inl (Or.inr (Or.inr rfl))
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
        let P1 := s24c_pairing_add_two (St.pair α β) (fun x hx => hSign_old_eq α β x hx)
          (u_pos_c, w_pos_c) (u_neg_c, w_neg_c)
          (by rcases h1 with ⟨rfl, rfl⟩; exact hNew_not_old_1)
          (by rcases h1 with ⟨rfl, rfl⟩; exact hNew_not_old_2)
          (fun h => hup_ne_c (congrArg Prod.fst h))
          (by rcases h1 with ⟨rfl, rfl⟩; exact hSign_fg_opp)
          (by rcases h1 with ⟨rfl, rfl⟩; exact hSign_fg_abs)
        sub24_e2p_pairCast hS (s24c_pairing_add_two P1 (fun _ _ => rfl)
          (w_pos_c, u_pos_c) (w_neg_c, u_neg_c)
          (by
            rcases h1 with ⟨rfl, rfl⟩
            rintro (ho | (h | h))
            · have h3 := hNew_not_old_3; rw [hself] at ho h3; exact h3 ho
            · exact hU_ne_W u_pos_c w_pos_c (Or.inl rfl) (Or.inl rfl) hself (congrArg Prod.fst h).symm
            · exact hU_ne_W u_neg_c w_pos_c (Or.inr rfl) (Or.inl rfl) hself (congrArg Prod.fst h).symm)
          (by
            rcases h1 with ⟨rfl, rfl⟩
            rintro (ho | (h | h))
            · have h4 := hNew_not_old_4; rw [hself] at ho h4; exact h4 ho
            · exact hU_ne_W u_pos_c w_neg_c (Or.inl rfl) (Or.inr rfl) hself (congrArg Prod.fst h).symm
            · exact hU_ne_W u_neg_c w_neg_c (Or.inr rfl) (Or.inr rfl) hself (congrArg Prod.fst h).symm)
          (fun h => hwp_ne_c (congrArg Prod.fst h))
          (by
            rcases h1 with ⟨rfl, rfl⟩
            change manifoldTransverseSign4D P.orient (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) w_neg_c.1 u_neg_c.1 =
              -manifoldTransverseSign4D P.orient (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) w_pos_c.1 u_pos_c.1
            have h1' : manifoldTransverseSign4D P.orient (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) w_neg_c.1 u_neg_c.1 =
                manifoldTransverseSign4D P.orient (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) u_neg_c.1 w_neg_c.1 := by
              rw [hself] at hSign_swap_neg ⊢; exact hSign_swap_neg
            have h2' : manifoldTransverseSign4D P.orient (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) w_pos_c.1 u_pos_c.1 =
                manifoldTransverseSign4D P.orient (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) u_pos_c.1 w_pos_c.1 := by
              rw [hself] at hSign_swap_pos ⊢; exact hSign_swap_pos
            rw [h1', h2']; exact hSign_fg_opp)
          (by
            rcases h1 with ⟨rfl, rfl⟩
            change |manifoldTransverseSign4D P.orient (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) w_pos_c.1 u_pos_c.1| = 1
            have h2' : manifoldTransverseSign4D P.orient (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) w_pos_c.1 u_pos_c.1 =
                manifoldTransverseSign4D P.orient (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) u_pos_c.1 w_pos_c.1 := by
              rw [hself] at hSign_swap_pos ⊢; exact hSign_swap_pos
            rw [h2']; exact hSign_fg_abs))
      else
        have hS : S_old α β ∪ {(u_pos_c, w_pos_c), (u_neg_c, w_neg_c)} = S_new α β := by
          rcases h1 with ⟨rfl, rfl⟩; ext ⟨u, v⟩; constructor
          · rintro (h | (h | h))
            · exact hOld_sub_new α₀ β₀ h
            · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; exact ⟨hPair_ne_pos, hpos_hit⟩
            · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; exact ⟨hPair_ne_neg, hneg_hit⟩
          · intro hp
            rcases hNew_hit_cases hp with ho | ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hEqα, _, _⟩
            · exact Or.inl ho
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact absurd hEqα hself
        sub24_e2p_pairCast hS (s24c_pairing_add_two (St.pair α β) (fun x hx => hSign_old_eq α β x hx)
          (u_pos_c, w_pos_c) (u_neg_c, w_neg_c)
          (by rcases h1 with ⟨rfl, rfl⟩; exact hNew_not_old_1)
          (by rcases h1 with ⟨rfl, rfl⟩; exact hNew_not_old_2)
          (fun h => hup_ne_c (congrArg Prod.fst h))
          (by rcases h1 with ⟨rfl, rfl⟩; exact hSign_fg_opp)
          (by rcases h1 with ⟨rfl, rfl⟩; exact hSign_fg_abs))
    else if h2 : α = β₀ ∧ β = α₀ then
      have hS : S_old α β ∪ {(w_pos_c, u_pos_c), (w_neg_c, u_neg_c)} = S_new α β := by
        rcases h2 with ⟨rfl, rfl⟩; ext ⟨u, v⟩; constructor
        · rintro (h | (h | h))
          · exact hOld_sub_new β₀ α₀ h
          · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; exact ⟨Ne.symm hPair_ne_pos, hpos_hit.symm⟩
          · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; exact ⟨Ne.symm hPair_ne_neg, hneg_hit.symm⟩
        · intro hp
          rcases hNew_hit_cases hp with ho | ⟨hEq1, hEq2, _⟩ | ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl ho
          · exact absurd ⟨hEq1, hEq2⟩ h1
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
      sub24_e2p_pairCast hS (s24c_pairing_add_two (St.pair α β) (fun x hx => hSign_old_eq α β x hx)
        (w_pos_c, u_pos_c) (w_neg_c, u_neg_c)
        (by rcases h2 with ⟨rfl, rfl⟩; exact hNew_not_old_3)
        (by rcases h2 with ⟨rfl, rfl⟩; exact hNew_not_old_4)
        (fun h => hwp_ne_c (congrArg Prod.fst h))
        (by rcases h2 with ⟨rfl, rfl⟩; change manifoldTransverseSign4D P.orient _ _ _ _ = -manifoldTransverseSign4D P.orient _ _ _ _; rw [hSign_swap_neg, hSign_swap_pos]; exact hSign_fg_opp)
        (by rcases h2 with ⟨rfl, rfl⟩; change |manifoldTransverseSign4D P.orient _ _ _ _| = 1; rw [hSign_swap_pos]; exact hSign_fg_abs))
    else
      have hS : S_old α β = S_new α β := by
        ext ⟨u, v⟩; constructor
        · exact fun hp => hOld_sub_new α β hp
        · intro hp
          rcases hNew_hit_cases hp with ho | ⟨hα, hβ, _⟩ | ⟨hα, hβ, _⟩
          · exact ho
          · exact absurd ⟨hα, hβ⟩ h1
          · exact absurd ⟨hα, hβ⟩ h2
      sub24_e2p_pairCastSgn hS (fun x hx => hSign_old_eq α β x hx) (St.pair α β)
  -- Helper lemmas evaluating `(pair' α β).inv p` transparently on old & new pairs (zero unfolding inside `hFill`)!
  have hPair'_inv_old : ∀ (α β : Sub24BaseCapIdx Qv) (p : S_new α β) (hp : p.1 ∈ S_old α β),
      ((pair' α β).inv p).1 = ((St.pair α β).inv ⟨p.1, hp⟩).1 := by
    intro α β p hp
    dsimp only [pair']; split_ifs with h1 hself h2
    · exact (sub24_e2p_add_two_inv_old _ _ _ _ _ _ _ _ (Set.mem_union_left _ hp)).trans
        (sub24_e2p_add_two_inv_old _ _ _ _ _ _ _ _ hp)
    · exact sub24_e2p_add_two_inv_old _ _ _ _ _ _ _ _ hp
    · exact sub24_e2p_add_two_inv_old _ _ _ _ _ _ _ _ hp
    · rfl
  have hPair'_inv_1 : ∀ (p : S_new α₀ β₀), p.1 = (u_pos_c, w_pos_c) →
      ((pair' α₀ β₀).inv p).1 = (u_neg_c, w_neg_c) := by
    intro p hpEq
    dsimp only [pair']; rw [dite_eq_left ⟨rfl, rfl⟩]; split_ifs with hself
    · dsimp only [sub24_e2p_pairCast]
      have hm : p.1 ∈ S_old α₀ β₀ ∪ {(u_pos_c, w_pos_c), (u_neg_c, w_neg_c)} :=
        Set.mem_union_right _ (Or.inl hpEq)
      rw [sub24_e2p_add_two_inv_old _ _ _ _ _ _ _ _ hm]
      exact sub24_e2p_add_two_inv_p1 _ _ _ _ _ _ _ ⟨p.1, hm⟩ hpEq
    · dsimp only [sub24_e2p_pairCast]
      exact sub24_e2p_add_two_inv_p1 _ _ _ _ _ _ _ _ hpEq
  have hPair'_inv_2 : ∀ (p : S_new α₀ β₀), p.1 = (u_neg_c, w_neg_c) →
      ((pair' α₀ β₀).inv p).1 = (u_pos_c, w_pos_c) := by
    intro p hpEq
    dsimp only [pair']; rw [dite_eq_left ⟨rfl, rfl⟩]; split_ifs with hself
    · dsimp only [sub24_e2p_pairCast]
      have hm : p.1 ∈ S_old α₀ β₀ ∪ {(u_pos_c, w_pos_c), (u_neg_c, w_neg_c)} :=
        Set.mem_union_right _ (Or.inr hpEq)
      rw [sub24_e2p_add_two_inv_old _ _ _ _ _ _ _ _ hm]
      exact sub24_e2p_add_two_inv_p2 _ _ _ _ _ _ _ ⟨p.1, hm⟩ hpEq
    · dsimp only [sub24_e2p_pairCast]
      exact sub24_e2p_add_two_inv_p2 _ _ _ _ _ _ _ _ hpEq
  have hPair'_inv_3 : ∀ (p : S_new β₀ α₀), p.1 = (w_pos_c, u_pos_c) →
      ((pair' β₀ α₀).inv p).1 = (w_neg_c, u_neg_c) := by
    intro p hpEq
    dsimp only [pair']; split_ifs with h1 hself h2
    · exact sub24_e2p_add_two_inv_p1 _ _ _ _ _ _ _ _ hpEq
    · exact absurd h1.1.symm hself
    · exact sub24_e2p_add_two_inv_p1 _ _ _ _ _ _ _ _ hpEq
    · exact absurd ⟨rfl, rfl⟩ h2
  have hPair'_inv_4 : ∀ (p : S_new β₀ α₀), p.1 = (w_neg_c, u_neg_c) →
      ((pair' β₀ α₀).inv p).1 = (w_pos_c, u_pos_c) := by
    intro p hpEq
    dsimp only [pair']; split_ifs with h1 hself h2
    · exact sub24_e2p_add_two_inv_p2 _ _ _ _ _ _ _ _ hpEq
    · exact absurd h1.1.symm hself
    · exact sub24_e2p_add_two_inv_p2 _ _ _ _ _ _ _ _ hpEq
    · exact absurd ⟨rfl, rfl⟩ h2
  -- Define `K_push'`, `F_push'` for `e h < n + 1`:
  let K_push' : ∀ h : Sub24E2PHitIdx D, e h < n + 1 → Set M := fun h hh =>
    if hlt : e h < n then St.K_push h hlt else K_supp
  let F_push' : ∀ h : Sub24E2PHitIdx D, e h < n + 1 → Set M := fun h hh =>
    if hlt : e h < n then St.F_push h hlt else F_push_new
  have hKF'_sub_old : ∀ h (hlt : e h < n),
      St.K_push h hlt ∪ St.F_push h hlt ⊆ ⋃ (h' : Sub24E2PHitIdx D) (hh' : e h' < n + 1), K_push' h' hh' ∪ F_push' h' hh' := by
    intro h hlt y hy
    refine Set.mem_iUnion.mpr ⟨h, Set.mem_iUnion.mpr ⟨Nat.lt_succ_of_lt hlt, ?_⟩⟩
    dsimp only [K_push', F_push']; rw [dite_eq_left hlt, dite_eq_left hlt]; exact hy
  have hKF'_new_sub : K_supp ∪ F_push_new ⊆
      ⋃ (h' : Sub24E2PHitIdx D) (hh' : e h' < n + 1), K_push' h' hh' ∪ F_push' h' hh' := by
    intro y hy
    refine Set.mem_iUnion.mpr ⟨h₀, Set.mem_iUnion.mpr ⟨by omega, ?_⟩⟩
    dsimp only [K_push', F_push']; rw [dite_eq_right (by omega), dite_eq_right (by omega)]; exact hy
  -- Package `Sub24E2PState (n + 1)`!
  refine ⟨{
    M_cap := M_cap'
    K_push := K_push'
    F_push := F_push'
    hKF_cpt := fun h hh => by
      dsimp only [K_push', F_push']; split_ifs with hlt
      · exact St.hKF_cpt h hlt
      · exact ⟨hKsupp_cpt, hFnew_cpt⟩
    hKF_sub_W := fun h hh => by
      dsimp only [K_push', F_push']; split_ifs with hlt
      · exact St.hKF_sub_W h hlt
      · have hheq : h = h₀ := e.injective (by omega)
        subst hheq; exact Set.union_subset hKsupp_W (hDfg_Vfill.trans hVfill_W)
    hKF_disj := fun h hh => by
      dsimp only [K_push', F_push']; split_ifs with hlt
      · exact St.hKF_disj h hlt
      · exact (hVfill_disj_avoid.mono (Set.union_subset hKsupp_Vfill hDfg_Vfill)
          (Set.subset_union_left.trans (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left))))
    hUnchanged := fun α hall => by
      have hαne : α ≠ α₀ := fun hα => hall h₀ (by omega) hα.symm
      rw [hM'_ne hαne]
      exact St.hUnchanged α fun h hlt => hall h (Nat.lt_succ_of_lt hlt)
    hCollar := fun α p hp => by
      by_cases hα : α = α₀
      · subst hα; rw [hM'_eq]; exact (hMα₀'_col p hp).trans (St.hCollar α₀ p hp)
      · rw [hM'_ne hα]; exact St.hCollar α p hp
    hKeep := fun i v hv => by
      by_cases hα : B.baseIdx i = α₀
      · have hout : v.1 ∉ Metric.ball v₀.1 (r_u / 2) := fun hb =>
          hBall2_notBad v.1 (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hb))
            (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨i, hα⟩, hv⟩))))
        rw [hM'_core_out (B.baseIdx i) v (Or.inr hout)]; exact St.hKeep i v hv
      · rw [hM'_core_ne hα]; exact St.hKeep i v hv
    hFram_sub := fun α => by
      by_cases hα : α = α₀
      · subst hα; rw [hM'_eq]
        refine hMα₀'_rng.trans (Set.union_subset (St.hFram_sub α₀ |>.trans (Set.union_subset_union_right _ ?_)) ?_)
        · rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨h, hy⟩
          rcases Set.mem_iUnion.mp hy with ⟨hlt, hy⟩; rcases Set.mem_iUnion.mp hy with ⟨hαh, hy⟩
          refine Set.mem_iUnion.mpr ⟨h, Set.mem_iUnion.mpr ⟨Nat.lt_succ_of_lt hlt, Set.mem_iUnion.mpr ⟨hαh, ?_⟩⟩⟩
          dsimp only [K_push']; rw [dite_eq_left hlt]; exact hy
        · intro y hy
          refine Or.inr (Set.mem_iUnion.mpr ⟨h₀, Set.mem_iUnion.mpr ⟨by omega, Set.mem_iUnion.mpr ⟨rfl, ?_⟩⟩⟩)
          dsimp only [K_push']; rw [dite_eq_right (by omega)]; exact hy
      · rw [hM'_ne hα]
        refine (St.hFram_sub α).trans (Set.union_subset_union_right _ ?_)
        rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨h, hy⟩
        rcases Set.mem_iUnion.mp hy with ⟨hlt, hy⟩; rcases Set.mem_iUnion.mp hy with ⟨hαh, hy⟩
        refine Set.mem_iUnion.mpr ⟨h, Set.mem_iUnion.mpr ⟨Nat.lt_succ_of_lt hlt, Set.mem_iUnion.mpr ⟨hαh, ?_⟩⟩⟩
        dsimp only [K_push']; rw [dite_eq_left hlt]; exact hy
    hMov := fun α v => by
      by_cases hmov : (M_cap' α).disc.core v = (St.M_cap α).disc.core v
      · rw [hmov]; exact St.hMov α v
      · have hα : α = α₀ := by by_contra h; exact hmov (hM'_core_ne h v)
        subst hα
        have hv_half : v.1 ∈ Metric.ball v₀.1 (r_u / 2) := by
          by_contra hout; exact hmov (hM'_core_out α₀ v (Or.inr hout))
        have hv_ru : v.1 ∈ Metric.closedBall v₀.1 r_u :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hv_half)
        have hy_K : (M_cap' α₀).disc.core v ∈ K_supp := by
          rw [hM'_core_eq] at hmov ⊢; exact ((hD'_cases v).resolve_left hmov).2
        right
        refine ⟨fun hSt => Set.disjoint_left.mp hKsupp_disj_avoid hy_K
            (Or.inl (Or.inl (Or.inl (Or.inl hSt)))), fun j hj => ?_⟩
        by_cases hji : j = i₀
        · subst hji; rcases hj with ⟨p, hp, hEq⟩
          exact hD'_disj_W v.1 hv_ru p hp (by rw [discCoreMap4D_eq_core, ← hM'_core_eq]; exact hEq.symm)
        · exact Set.disjoint_left.mp hKsupp_disj_avoid hy_K
            (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)))))
    hCleared := fun i α p v hp hEq => by
      have hunmov : (M_cap' α).disc.core v = (St.M_cap α).disc.core v := by
        by_contra hmov
        have hα : α = α₀ := by by_contra h; exact hmov (hM'_core_ne h v)
        subst hα
        have hv_half : v.1 ∈ Metric.ball v₀.1 (r_u / 2) := by
          by_contra hout; exact hmov (hM'_core_out α₀ v (Or.inr hout))
        have hv_ru : v.1 ∈ Metric.closedBall v₀.1 r_u :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hv_half)
        have hy_K : (M_cap' α₀).disc.core v ∈ K_supp := by
          rw [hM'_core_eq] at hmov ⊢; exact ((hD'_cases v).resolve_left hmov).2
        by_cases hii : i = i₀
        · subst hii
          exact hD'_disj_W v.1 hv_ru p ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
            (by rw [discCoreMap4D_eq_core, ← hM'_core_eq]; exact hEq)
        · exact Set.disjoint_left.mp hKsupp_disj_avoid hy_K
            (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨i, hii⟩, p, ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩, hEq.symm⟩)))))
      obtain ⟨h, hh1, hge⟩ := St.hCleared i α p v hp (hunmov.symm.trans hEq)
      refine ⟨h, hh1, ?_⟩
      by_contra hlt
      have heqn : e h = n := by omega
      have hheq : h = h₀ := e.injective (heqn.trans he₀.symm)
      subst hheq
      have hi_eq : i = i₀ := congrArg Prod.fst hh1.symm
      have hα_eq : α = α₀ := congrArg (fun x => x.2.1) hh1.symm
      have hp_eq : p = p₀ := congrArg (fun x => x.2.2.1) hh1.symm
      have hv_eq : v = v₀ := congrArg (fun x => x.2.2.2) hh1.symm
      subst hi_eq; subst hα_eq; subst hp_eq; subst hv_eq
      exact hD'_disj_W v₀.1 (Metric.mem_closedBall_self hru_pos.le) p₀ ⟨hp₀.1.le, hp₀.2.1.le, hp₀.2.2.le⟩
        (by rw [discCoreMap4D_eq_core, ← hM'_core_eq]; exact hEq)
    hRem_same := fun h hh => by
      obtain ⟨r_old, hrold0, hrold⟩ := St.hRem_same h (Nat.le_of_succ_le hh)
      by_cases hα : h.1.2.1 = α₀
      · have hne_h0 : h ≠ h₀ := fun heq => by rw [heq, he₀] at hh; omega
        have hv_ne : h.1.2.2.2.1 ≠ v₀.1 := fun hv_eq => by
          have hv_c : h.1.2.2.2 = v₀ := Subtype.ext hv_eq
          have hEqh : (D.W h.1.1).wCore h.1.2.2.1 = (D.W i₀).wCore p₀ := by
            rw [h.2.2, hα, hv_c]; exact hEq₀_M0.symm
          by_cases hi : h.1.1 = i₀
          · by_cases hp : h.1.2.2.1 = p₀
            · exact hne_h0 (Subtype.ext (Prod.ext hi (Prod.ext hα (Prod.ext hp hv_c))))
            · exact D.hNoDP_W_M0 i₀ α₀ p₀ v₀ hp₀ hEq₀_M0 h.1.2.2.1
                ⟨h.2.1.1.le, h.2.1.2.1.le, h.2.1.2.2.le⟩ hp (by rw [hi] at hEqh; exact hEqh)
          · exact D.hNoM0_cross i₀ h.1.1 (Ne.symm hi) α₀ p₀ v₀ hp₀ hEq₀_M0
              ⟨h.1.2.2.1, ⟨h.2.1.1.le, h.2.1.2.1.le, h.2.1.2.2.le⟩, hEqh⟩
        have hv_U : h.1.2.2.2.1 ∈ U_otherW :=
          ⟨hv_ne, h.1.1, h.1.2.2.1, h.2.1, h.1.2.2.2, rfl, by rw [← hα]; exact h.2.2⟩
        have hv_dist : 2 * r_u0 < dist h.1.2.2.2.1 v₀.1 := lt_of_not_ge fun hle =>
          hBall2_notBad h.1.2.2.2.1 (Metric.mem_closedBall.mpr hle) (Or.inr hv_U)
        refine ⟨min r_old r_u0, lt_min hrold0 hru0, fun v hv => ?_⟩
        have hv_old : v.1 ∈ Metric.ball h.1.2.2.2.1 r_old :=
          Metric.ball_subset_ball (min_le_left _ _) hv
        have hv_out : v.1 ∉ Metric.ball v₀.1 (r_u / 2) := fun hb => by
          have hd1 : dist v.1 h.1.2.2.2.1 < r_u0 :=
            lt_of_lt_of_le (Metric.mem_ball.mp hv) (min_le_right _ _)
          have hd2 : dist v.1 v₀.1 < r_u / 2 := Metric.mem_ball.mp hb
          have htri := dist_triangle h.1.2.2.2.1 v.1 v₀.1
          rw [dist_comm h.1.2.2.2.1 v.1] at htri
          linarith
        rw [hM'_core_out h.1.2.1 v (Or.inr hv_out)]
        exact hrold v hv_old
      · refine ⟨r_old, hrold0, fun v hv => ?_⟩
        rw [hM'_core_ne hα]; exact hrold v hv
    hHit_inner := fun α β u v hne hEq => by
      rcases hNew_hit_cases ⟨hne, hEq⟩ with ho | ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact St.hHit_inner α β u v ho.1 ho.2
      · exact ⟨hup_half, hwp_half⟩
      · exact ⟨hun_half, hwn_half⟩
      · exact ⟨hwp_half, hup_half⟩
      · exact ⟨hwn_half, hun_half⟩
    hHit_transv := fun α β u v hne hEq => by
      rcases hNew_hit_cases ⟨hne, hEq⟩ with ho | ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have hin := St.hHit_inner α β u v ho.1 ho.2
        have hEv1 := hM'_dmap_ev_old α u hin.1 (by
          by_cases hα : α = α₀
          · right; intro hb; exact (hOld_out_ball2 ho).1 hα (Metric.closedBall_subset_closedBall (by linarith) hb)
          · exact Or.inl hα)
        have hEv2 := hM'_dmap_ev_old β v hin.2 (by
          by_cases hβ : β = α₀
          · right; intro hb; exact (hOld_out_ball2 ho).2 hβ (Metric.closedBall_subset_closedBall (by linarith) hb)
          · exact Or.inl hβ)
        exact hTr_ev hEv1.symm hEv2.symm (St.hHit_transv α β u v ho.1 ho.2)
      · exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (by rw [discCoreMap4D_eq_core _ u_pos_c, discCoreMap4D_eq_core _ w_pos_c]; exact hpos_hit)).mp hSign_fg_pos_ne
      · exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (by rw [discCoreMap4D_eq_core _ u_neg_c, discCoreMap4D_eq_core _ w_neg_c]; exact hneg_hit)).mp hSign_fg_neg_ne
      · exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (by rw [discCoreMap4D_eq_core _ w_pos_c, discCoreMap4D_eq_core _ u_pos_c]; exact hpos_hit.symm)).mp
          (by rw [hSign_swap_pos]; exact hSign_fg_pos_ne)
      · exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (by rw [discCoreMap4D_eq_core _ w_neg_c, discCoreMap4D_eq_core _ u_neg_c]; exact hneg_hit.symm)).mp
          (by rw [hSign_swap_neg]; exact hSign_fg_neg_ne)
    pair := pair'
    hFill := fun α β p => by
      -- Helper for updating any old filling disc `p.1 ∈ S_old α β`!
      by_cases hp_old : p.1 ∈ S_old α β
      · have hq_eq : ((pair' α β).inv p).1 = ((St.pair α β).inv ⟨p.1, hp_old⟩).1 :=
          hPair'_inv_old α β p hp_old
        set q_old := (St.pair α β).inv ⟨p.1, hp_old⟩
        obtain ⟨D_old, x₀, hDold_bdry, hDold_sub, hDold_rad, ⟨a, ha_m, ha_d⟩, ⟨b, hb_m, hb_d⟩⟩ :=
          St.hFill α β ⟨p.1, hp_old⟩
        have hEq1' : (M_cap' α).disc.core p.1.1 = (M_cap' β).disc.core p.1.2 := p.2.2
        have hEq2' : (M_cap' α).disc.core q_old.1.1 = (M_cap' β).disc.core q_old.1.2 := by
          have h := ((pair' α β).inv p).2.2; rwa [hq_eq] at h
        have hLoop_congr : ∀ z : BoundaryS1,
            whitneySegLoop (M_cap' α).disc.core (M_cap' β).disc.core p.1.1 ((pair' α β).inv p).1.1
              p.1.2 ((pair' α β).inv p).1.2 p.2.2 ((pair' α β).inv p).2.2 z =
            whitneySegLoop (M_cap' α).disc.core (M_cap' β).disc.core p.1.1 q_old.1.1
              p.1.2 q_old.1.2 hEq1' hEq2' z := fun z => by
          have h1 : ((pair' α β).inv p).1.1 = q_old.1.1 := congrArg Prod.fst hq_eq
          have h2 : ((pair' α β).inv p).1.2 = q_old.1.2 := congrArg Prod.snd hq_eq
          simp only [whitneySegLoop, ContinuousMap.coe_mk]; split_ifs
          · exact congrArg (M_cap' α).disc.core (Subtype.ext (by simp [closedD2Seg, h1]))
          · exact congrArg (M_cap' β).disc.core (Subtype.ext (by simp [closedD2Seg, h2]))
        by_cases hαβ : α = α₀ ∨ β = α₀
        · let H₁ : C(unitInterval × ClosedD2, M) :=
            if h : α = α₀ then H_disc else ⟨fun x => (St.M_cap α).disc.core x.2, (St.M_cap α).disc.core.continuous.comp continuous_snd⟩
          let H₂ : C(unitInterval × ClosedD2, M) :=
            if h : β = α₀ then H_disc else ⟨fun x => (St.M_cap β).disc.core x.2, (St.M_cap β).disc.core.continuous.comp continuous_snd⟩
          have hH_props : ∀ (γ : Sub24BaseCapIdx Qv) (H : C(unitInterval × ClosedD2, M)),
              H = (if γ = α₀ then H_disc else ⟨fun x => (St.M_cap γ).disc.core x.2, (St.M_cap γ).disc.core.continuous.comp continuous_snd⟩) →
              (∀ u, H (0, u) = (St.M_cap γ).disc.core u) ∧
              (∀ u, H (1, u) = (M_cap' γ).disc.core u) ∧
              (∀ t u, (γ = α₀ → u.1 ∉ Metric.closedBall v₀.1 (2 * r_u0)) → H (t, u) = (St.M_cap γ).disc.core u) ∧
              (∀ t u, H (t, u) = (St.M_cap γ).disc.core u ∨ H (t, u) ∈ K_supp) := by
            intro γ H hH; subst hH
            by_cases hγ : γ = α₀
            · subst hγ; simp only [ite_true]
              refine ⟨hHdisc_0, fun u => (hHdisc_1 u).trans (hM'_core_eq u).symm,
                fun t u hout => hHdisc_out_half t u fun hb => (hout trivial) (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hb)),
                fun t u => (hHdisc_cases t u).imp id And.right⟩
            · simp only [ite_eq_right hγ]
              refine ⟨fun _ => rfl, fun u => (hM'_core_ne hγ u).symm, fun _ _ _ => rfl, fun _ _ => Or.inl rfl⟩
          obtain ⟨hH1_0, hH1_1, hH1_fix, hH1_cs⟩ := hH_props α H₁ rfl
          obtain ⟨hH2_0, hH2_1, hH2_fix, hH2_cs⟩ := hH_props β H₂ rfl
          obtain ⟨D_new, hDnew_bdry, hDnew_sub⟩ :=
            s24c_update_whitneySegLoop_fill_of_homotopy D_old hDold_bdry H₁ H₂ hH1_0 hH1_1 hH2_0 hH2_1
              (fun t => hH1_fix t p.1.1 (hOld_out_ball2 hp_old).1)
              (fun t => hH1_fix t q_old.1.1 (hOld_out_ball2 q_old.2).1)
              (fun t => hH2_fix t p.1.2 (hOld_out_ball2 hp_old).2)
              (fun t => hH2_fix t q_old.1.2 (hOld_out_ball2 q_old.2).2)
              hH1_cs hH2_cs
          refine ⟨D_new, x₀, fun z => (hDnew_bdry z).trans (hLoop_congr z).symm, ?_, ?_, ⟨a, ha_m, ha_d⟩, ⟨b, hb_m, hb_d⟩⟩
          · refine hDnew_sub.trans (Set.union_subset (hDold_sub.trans (Set.union_subset_union_right _ ?_)) ?_)
            · rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨h, hy⟩
              rcases Set.mem_iUnion.mp hy with ⟨hlt, hy⟩; exact hKF'_sub_old h hlt hy
            · intro y hy; exact Or.inr (hKF'_new_sub (Or.inl hy))
          · intro y hy
            rcases hDnew_sub hy with hy_old | hy_K
            · exact hDold_rad y hy_old
            · rcases hαβ with rfl | rfl
              · exact sub24_e2p_anchor_jump_lt_3RW ha_m ha_d hp₀ hEq₀_M0 (hKsupp_W hy_K)
              · exact sub24_e2p_anchor_jump_lt_3RW hb_m hb_d hp₀ hEq₀_M0 (hKsupp_W hy_K)
        · push Not at hαβ
          refine ⟨D_old, x₀, fun z => ?_, ?_, hDold_rad, ⟨a, ha_m, ha_d⟩, ⟨b, hb_m, hb_d⟩⟩
          · rw [hDold_bdry z, hLoop_congr z]
            simp only [whitneySegLoop, ContinuousMap.coe_mk]; split_ifs
            · exact (hM'_core_ne hαβ.1 _).symm
            · exact (hM'_core_ne hαβ.2 _).symm
          · refine hDold_sub.trans (Set.union_subset_union_right _ ?_)
            rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨h, hy⟩
            rcases Set.mem_iUnion.mp hy with ⟨hlt, hy⟩; exact hKF'_sub_old h hlt hy
      · -- New finger pair! All 4 cases have filling discs inside `F_push_new ⊆ V_fill` with anchor `x₀ := (D.W i₀).wCore p₀`!
        let x₀ : M := (D.W i₀).wCore p₀
        have hx₀_W : x₀ ∈ (D.W i₀).Ψ_W '' Metric.thickening (D.W i₀).r_W parabLens4D :=
          v6attack_wCore_mem_thickening (D.W i₀) ⟨hp₀.1.le, hp₀.2.1.le, hp₀.2.2.le⟩
        have hF_rad : ∀ y ∈ F_push_new, dist (r x₀) (r y) < (3 : ℝ) * extra05_r1SlabClearRadius η_fill (r x₀) := fun y hy => by
          have h1 := (D.W i₀).small x₀ hx₀_W y (hVfill_W (hDfg_Vfill hy))
          linarith [(extra05_r1SlabClearRadius η_fill).pos (r x₀)]
        have hAnchor_α₀ : ∃ a ∈ Set.range (sub24_baseCap0 outCaps α₀).disc.core,
            dist (r x₀) (r a) < (11 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill (r x₀) :=
          ⟨x₀, ⟨v₀, hEq₀_M0.symm⟩, by rw [dist_self]; linarith [(extra05_r1SlabClearRadius η_fill).pos (r x₀)]⟩
        have hAnchor_β₀ : ∃ b ∈ Set.range (sub24_baseCap0 outCaps β₀).disc.core,
            dist (r x₀) (r b) < (11 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill (r x₀) := by
          let v0F : ClosedD2 := ⟨B.φ_F i₀ (WithLp.toLp 2 ![(0 : ℝ), 0]), Metric.ball_subset_closedBall
            (Metric.ball_subset_ball (by norm_num) (B.hφF_ball i₀ ⟨WithLp.toLp 2 ![(0 : ℝ), 0],
              ⟨by simp; linarith [B.hδs0 i₀], by simp [(B.hδs0 i₀).le]⟩, rfl⟩))⟩
          have hv0F_W : (sub24_baseCap0 outCaps β₀).disc.core v0F ∈
              (D.W i₀).Ψ_W '' Metric.thickening (D.W i₀).r_W parabLens4D := by
            have h1 := sub24_e2p_wCore_on_lower_bdry (D.W i₀) (p := WithLp.toLp 2 ![(0 : ℝ), -1]) (by simp) (by simp)
            have h2 := D.hF_eq i₀ 0 0 (by simp; linarith [(D.W i₀).hrtop_pos]) (by simp; linarith [(D.W i₀).hrtop_pos])
            have h3 := B.hΦ_sheetF i₀ 0 0 (by simp; linarith [B.hδs0 i₀]) (by simp [(B.hδs0 i₀).le])
            rw [discCoreMap4D_eq_core _ v0F] at h3
            have hEqW : (D.W i₀).wCore (WithLp.toLp 2 ![(0 : ℝ), -1]) = (sub24_baseCap0 outCaps β₀).disc.core v0F :=
              h1.trans (h2.trans h3)
            rw [← hEqW]
            exact v6attack_wCore_mem_thickening (D.W i₀) ⟨by simp, by simp, by norm_num⟩
          refine ⟨(sub24_baseCap0 outCaps β₀).disc.core v0F, ⟨v0F, rfl⟩, ?_⟩
          have h1 := (D.W i₀).small x₀ hx₀_W _ hv0F_W
          linarith [(extra05_r1SlabClearRadius η_fill).pos (r x₀)]
        rcases hNew_hit_cases p.2 with ho | ⟨rfl, rfl, hpn⟩ | ⟨rfl, rfl, hpn⟩
        · exact absurd ho hp_old
        · rcases hpn with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
          · have hpEq : p.1 = (u_pos_c, w_pos_c) := Prod.ext hp1 hp2
            have hqEq := hPair'_inv_1 p hpEq
            refine ⟨D_fg, x₀, fun z => ?_, fun y hy => Or.inr (hKF'_new_sub (Or.inr hy)), hF_rad, hAnchor_α₀, hAnchor_β₀⟩
            rw [hDfg_bdry z]
            simp only [γ_fg, whitneySegLoop, ContinuousMap.coe_mk]; split_ifs
            · exact congrArg (M_cap' α₀).disc.core (Subtype.ext (by simp [closedD2Seg, hp1, congrArg Prod.fst hqEq]))
            · exact congrArg (M_cap' β₀).disc.core (Subtype.ext (by simp [closedD2Seg, hp2, congrArg Prod.snd hqEq]))
          · have hpEq : p.1 = (u_neg_c, w_neg_c) := Prod.ext hp1 hp2
            have hqEq := hPair'_inv_2 p hpEq
            obtain ⟨D_rev, hDrev_bdry, hDrev_sub⟩ := hLoop_flip D_fg hDfg_bdry
            refine ⟨D_rev, x₀, fun z => ?_, fun y hy => Or.inr (hKF'_new_sub (Or.inr (hDrev_sub hy))),
              fun y hy => hF_rad y (hDrev_sub hy), hAnchor_α₀, hAnchor_β₀⟩
            rw [hDrev_bdry z]
            simp only [whitneySegLoop, ContinuousMap.coe_mk]; split_ifs
            · exact congrArg (M_cap' α₀).disc.core (Subtype.ext (by simp [closedD2Seg, hp1, congrArg Prod.fst hqEq]))
            · exact congrArg (M_cap' β₀).disc.core (Subtype.ext (by simp [closedD2Seg, hp2, congrArg Prod.snd hqEq]))
        · rcases hpn with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
          · have hpEq : p.1 = (w_pos_c, u_pos_c) := Prod.ext hp1 hp2
            have hqEq := hPair'_inv_3 p hpEq
            obtain ⟨D_sym, hDsym_bdry, hDsym_sub⟩ := s24c_whitneySegLoop_symm_fill D_fg hDfg_bdry
            refine ⟨D_sym, x₀, fun z => ?_, fun y hy => Or.inr (hKF'_new_sub (Or.inr (hDsym_sub hy))),
              fun y hy => hF_rad y (hDsym_sub hy), hAnchor_β₀, hAnchor_α₀⟩
            rw [hDsym_bdry z]
            simp only [whitneySegLoop, ContinuousMap.coe_mk]; split_ifs
            · exact congrArg (M_cap' β₀).disc.core (Subtype.ext (by simp [closedD2Seg, hp1, congrArg Prod.fst hqEq]))
            · exact congrArg (M_cap' α₀).disc.core (Subtype.ext (by simp [closedD2Seg, hp2, congrArg Prod.snd hqEq]))
          · have hpEq : p.1 = (w_neg_c, u_neg_c) := Prod.ext hp1 hp2
            have hqEq := hPair'_inv_4 p hpEq
            obtain ⟨D_sym, hDsym_bdry, hDsym_sub⟩ := s24c_whitneySegLoop_symm_fill D_fg hDfg_bdry
            obtain ⟨D_rev, hDrev_bdry, hDrev_sub⟩ := hLoop_flip D_sym hDsym_bdry
            refine ⟨D_rev, x₀, fun z => ?_, fun y hy => Or.inr (hKF'_new_sub (Or.inr (hDsym_sub (hDrev_sub hy)))),
              fun y hy => hF_rad y (hDsym_sub (hDrev_sub hy)), hAnchor_β₀, hAnchor_α₀⟩
            rw [hDrev_bdry z]
            simp only [whitneySegLoop, ContinuousMap.coe_mk]; split_ifs
            · exact congrArg (M_cap' β₀).disc.core (Subtype.ext (by simp [closedD2Seg, hp1, congrArg Prod.fst hqEq]))
            · exact congrArg (M_cap' α₀).disc.core (Subtype.ext (by simp [closedD2Seg, hp2, congrArg Prod.snd hqEq]))
  }, fun α hα => hM'_ne hα, fun h hlt => by
      dsimp only [K_push', F_push']; rw [dite_eq_left hlt, dite_eq_left hlt]; exact ⟨rfl, rfl⟩⟩

end StepE2Engine

#print axioms sub24_e2p_push_step_at

end Poincare4DModern.Core
