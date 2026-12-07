import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05B_Sub2Reduction4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2_05A_ExtraFullOutwardCaps4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2_04_PuncturedAssembler4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5M2Push_03B_FixedCompactTransverse

/-!
# Frontier #3 Stage-4 Sub2 (`S2B`) — Module 01: Strengthened Round-1 Seam & Generic Transversality
(`BKKPR15_16Stage4_SwarmP1AF3_S2B_01_SpecAndTransv4D`)

Establishes the clean Round-1 separated-caps seam (`S2BRound1SeparatedCaps`, extending
`Extra05Round1SeparatedCaps` via `.toExtra05` with the natural collar & obstacle clearances
preserved by `Sub2.4`) and proves the countable locally-finite collar-preserving generic
transversality sweep (`s2b_exists_generic_parCaps`):
- Perturbs every Stage-1 parallel subcap `C_0 x` (`x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq`)
  inside `{‖u‖ < r_col x}` (`1/2 ≤ r_col x < 1`) via `swarmV5M2_disc_make_self_transverse_fixCompact`,
  `swarmV5M2_disc_make_transverse_fixCompact`, and `swarmV5M2_disc_eliminate_bad_self_dp_fixCompact`.
- Preserves `Set.range (C x).disc.framing ⊆ Set.range (C_0 x).disc.framing`, exact outer collar
  agreement on `{r_col x ≤ ‖p.1‖}`, `HasControlDiameter r (extra05_r1CapRadius η_fill)`, and all
  Stage-1 / external / `M_A1, M_B1` / `body ∪ puncture` clearances.
- Makes all self and mutual intersections of `{C x}` finite, transverse, strictly in `OpenD2`, and
  completely triple-point-free.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section S2BSpec

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Boundary of the parallel branch indexed by `x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq`. -/
def s2bBranchBdy
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) :
    FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F') :=
  match x.2.1 with
  | .inl j => (S1.T x.1).stage.toThickened.basisA j
  | .inr j => (S1.T x.1).stage.toThickened.basisB j

/-- Stage-1 parallel subcap of `oc.clean.capA l` matching a `.parallelTorus` A-branch collar. -/
def s2bModelParSubCapA
    {η η_cap : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (oc : F3S2ExtraFullOutwardCapsGen η_cap Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g} (h : S1.isParTorus k j) :
    SmoothCap4D ((preparedCapBoundary (Qv.Q.transverseSurface (S1.parTorusLabel k j h))
      (extra05_capAIdx Qv (S1.parTorusLabel k j h))).swarmParSubDisc
      (S1.parTorusSgn k j h)
      (offset := 8 * S1.parTorusAlpha k j h)
      (by
        have hα := (S1.parTorus_bounds k j h).1
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith)
      (S1.parTorus_bounds k j h).2.1 (S1.parTorus_bounds k j h).2.2) :=
  (oc.clean.capA (S1.parTorusLabel k j h)).swarmParSubCap
    (S1.parTorusSgn k j h)
    (offset := 8 * S1.parTorusAlpha k j h)
    (by
      have hα := (S1.parTorus_bounds k j h).1
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith)
    (S1.parTorus_bounds k j h).2.1 (S1.parTorus_bounds k j h).2.2

/-- Stage-1 parallel subcap of `oc.clean.capB l` matching a `.parallelTorus` B-branch collar. -/
def s2bModelParSubCapB
    {η η_cap : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (oc : F3S2ExtraFullOutwardCapsGen η_cap Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g} (h : S1.isParTorus k j) :
    SmoothCap4D ((preparedCapBoundary (Qv.Q.transverseSurface (S1.parTorusLabel k j h))
      (extra05_capBIdx Qv (S1.parTorusLabel k j h))).swarmParSubDisc
      (S1.parTorusSgn k j h)
      (offset := -(8 * S1.parTorusAlpha k j h))
      (by
        have hα := (S1.parTorus_bounds k j h).1
        rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith)
      (S1.parTorus_bounds k j h).2.1 (S1.parTorus_bounds k j h).2.2) :=
  (oc.clean.capB (S1.parTorusLabel k j h)).swarmParSubCap
    (S1.parTorusSgn k j h)
    (offset := -(8 * S1.parTorusAlpha k j h))
    (by
      have hα := (S1.parTorus_bounds k j h).1
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith)
    (S1.parTorus_bounds k j h).2.1 (S1.parTorus_bounds k j h).2.2

/-- Generic free-radius structure for **Strengthened Round-1 Separated Caps (`S2BRound1SeparatedCapsGen`)**
(avoids unfolding `stage4TwoRoundEta_v4` during structure elaboration). -/
structure S2BRound1SeparatedCapsGen
    {η : ControlRadius} (η_r1 : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (oc : F3S2ExtraFullOutwardCapsGen η_r1 Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Type where
  toExtra05 : Extra05Round1SeparatedCapsGen η_r1 Qv hLift S1
  hMA1_collar : ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (toExtra05.M_A1 k).disc.framing p = (oc.clean.capA k).disc.framing p
  hMA1_disj_foreignBody : ∀ k l : Qv.Q.S.κ, k ≠ l →
    Disjoint (Set.range (toExtra05.M_A1 k).disc.framing) (Qv.Q.transverseSurface l).body.thickening
  hMA1_disj_punc : ∀ k l : Qv.Q.S.κ,
    Disjoint (Set.range (toExtra05.M_A1 k).disc.framing) (Set.range (Qv.Q.torusPuncture l).framing)
  hMA1_open_disj_neckSlab : ∀ k l : Qv.Q.S.κ,
    Disjoint ((toExtra05.M_A1 k).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l)
  hMB1_disj_foreignBody : ∀ k l : Qv.Q.S.κ, k ≠ l →
    Disjoint (Set.range (toExtra05.M_B1 k).disc.framing) (Qv.Q.transverseSurface l).body.thickening
  hMB1_disj_punc : ∀ k l : Qv.Q.S.κ,
    Disjoint (Set.range (toExtra05.M_B1 k).disc.framing) (Set.range (Qv.Q.torusPuncture l).framing)
  hMB1_open_disj_ownPar : ∀ k (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8),
    Disjoint ((toExtra05.M_B1 k).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      ((SwarmV5.swarmLiftParTorus Qv hLift k sgn
        (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap ''
        swarmFullThickTorus4D)
  hM1_hit_inner : ∀ (k m : Qv.Q.S.κ) (isB : Bool) (u v : ClosedD2),
    let f := if isB then (toExtra05.M_B1 k).disc.core else (toExtra05.M_A1 k).disc.core
    ((k, isB), u) ≠ ((m, true), v) →
    f u = (toExtra05.M_B1 m).disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2
  hCparA_collar : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (toExtra05.hG_eq k))) (p : StandardHandle),
    (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (toExtra05.C_parA k j h).disc.framing p = (s2bModelParSubCapA oc S1 h).disc.framing p
  hCparB_collar : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (toExtra05.hG_eq k))) (p : StandardHandle),
    (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (toExtra05.C_parB k j h).disc.framing p = (s2bModelParSubCapB oc S1 h).disc.framing p
  hCpar_open_disj_S1 : ∀ (k l : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (toExtra05.hG_eq k))),
    Disjoint ((toExtra05.C_parA k j h).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      (S1.T l).stage.toThickened.thickening ∧
    Disjoint ((toExtra05.C_parB k j h).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      (S1.T l).stage.toThickened.thickening
  hCpar_core_disj_ext : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (toExtra05.hG_eq k))),
    Disjoint (Set.range (toExtra05.C_parA k j h).disc.core) (f3s2ExtAndExactObstacle S1 k) ∧
    Disjoint (Set.range (toExtra05.C_parB k j h).disc.core) (f3s2ExtAndExactObstacle S1 k)
  hCpar_open_disj_bodyPunc : ∀ (k m : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (toExtra05.hG_eq k))),
    Disjoint ((toExtra05.C_parA k j h).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      ((Qv.Q.transverseSurface m).body.thickening ∪ Set.range (Qv.Q.torusPuncture m).framing) ∧
    Disjoint ((toExtra05.C_parB k j h).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      ((Qv.Q.transverseSurface m).body.thickening ∪ Set.range (Qv.Q.torusPuncture m).framing)

/-- **Strengthened Round-1 Separated Caps (`S2BRound1SeparatedCaps`)** at native `stage4TwoRoundEta_v4`. -/
abbrev S2BRound1SeparatedCaps
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (oc : F3S2ExtraFullOutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Type :=
  S2BRound1SeparatedCapsGen (extra05_r1CapRadius η_fill) Qv hLift oc S1

/-- Initial separated parallel cap indexed uniformly by `x : SwarmOblig2BParBranchIdx`. -/
def s2bInitCap
    {η η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {oc : F3S2ExtraFullOutwardCapsGen η_r1 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : S2BRound1SeparatedCapsGen η_r1 Qv hLift oc S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.toExtra05.hG_eq) :
    SmoothCap4D (s2bBranchBdy S1 sep.toExtra05.hG_eq x) :=
  match x with
  | ⟨k, ⟨.inl j, h⟩⟩ => sep.toExtra05.C_parA k j h
  | ⟨k, ⟨.inr j, h⟩⟩ => sep.toExtra05.C_parB k j h

/-- Generic free-radius output of the countable locally-finite collar-preserving generic
transversality sweep (`S2BGenericParCapsGen`). -/
structure S2BGenericParCapsGen
    {η η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (oc : F3S2ExtraFullOutwardCapsGen η_r1 Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : S2BRound1SeparatedCapsGen η_r1 Qv hLift oc S1) : Type where
  C : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.toExtra05.hG_eq,
    SmoothCap4D (s2bBranchBdy S1 sep.toExtra05.hG_eq x)
  r_col : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.toExtra05.hG_eq → ℝ
  hr_col : ∀ x, 1 / 2 ≤ r_col x ∧ r_col x < 1
  hC_sub : ∀ x, Set.range (C x).disc.framing ⊆ Set.range (s2bInitCap sep x).disc.framing
  hC_collar : ∀ x (p : StandardHandle), r_col x ≤ ‖(p.1 : Euc 2)‖ →
    (C x).disc.framing p = (s2bInitCap sep x).disc.framing p
  hC_small : ∀ x, HasControlDiameter r η_r1 (Set.range (C x).disc.framing)
  hC_open_disj_S1 : ∀ x l,
    Disjoint ((C x).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      (S1.T l).stage.toThickened.thickening
  hC_core_disj_ext : ∀ x,
    Disjoint (Set.range (C x).disc.core) (f3s2ExtAndExactObstacle S1 x.1)
  hC_core_disj_M1 : ∀ x m,
    Disjoint (Set.range (C x).disc.core)
      (Set.range (sep.toExtra05.M_A1 m).disc.core ∪
        SwarmV5.swarmRound2ExactDualCore Qv m (sep.toExtra05.M_B1 m))
  hC_open_disj_bodyPunc : ∀ x m,
    Disjoint ((C x).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      ((Qv.Q.transverseSurface m).body.thickening ∪ Set.range (Qv.Q.torusPuncture m).framing)
  hC_self_tr : ∀ x (u v : ClosedD2), u ≠ v → (C x).disc.core u = (C x).disc.core v →
    ‖(u : Euc 2)‖ < 1 ∧ ‖(v : Euc 2)‖ < 1 ∧
    manifoldTransverseSign4D P.orient (discCoreMap4D (C x).disc) (discCoreMap4D (C x).disc)
      u.1 v.1 ≠ 0
  hC_pair_tr : ∀ x y (u v : ClosedD2), x ≠ y → (C x).disc.core u = (C y).disc.core v →
    ‖(u : Euc 2)‖ < 1 ∧ ‖(v : Euc 2)‖ < 1 ∧
    manifoldTransverseSign4D P.orient (discCoreMap4D (C x).disc) (discCoreMap4D (C y).disc)
      u.1 v.1 ≠ 0
  hC_no_triple : ∀ (x₁ x₂ x₃ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.toExtra05.hG_eq)
    (u₁ u₂ u₃ : ClosedD2),
    (x₁, u₁) ≠ (x₂, u₂) → (x₁, u₁) ≠ (x₃, u₃) → (x₂, u₂) ≠ (x₃, u₃) →
    (C x₁).disc.core u₁ = (C x₂).disc.core u₂ → (C x₁).disc.core u₁ ≠ (C x₃).disc.core u₃
  hC_hits_fin : ∀ x,
    {p : ClosedD2 × (SwarmV5.SwarmOblig2BParBranchIdx S1 sep.toExtra05.hG_eq × ClosedD2) |
      (x, p.1) ≠ p.2 ∧ (C x).disc.core p.1 = (C p.2.1).disc.core p.2.2}.Finite

/-- Output of the countable locally-finite collar-preserving generic transversality sweep at
native `stage4TwoRoundEta_v4`. -/
abbrev S2BGenericParCaps
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (oc : F3S2ExtraFullOutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : S2BRound1SeparatedCaps η_fill Qv hLift oc S1) : Type :=
  S2BGenericParCapsGen oc S1 sep

end S2BSpec

section S2BTransvHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma s2b_lf_finite_inter_compact {ι' : Type*} {f : ι' → Set M}
    (hf : LocallyFinite f) {K_c : Set M} (hK : IsCompact K_c) :
    {i : ι' | (f i ∩ K_c).Nonempty}.Finite := by
  choose U hUx hUfin using hf
  have hcov : K_c ⊆ ⋃ x : M, interior (U x) := fun x _ =>
    mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hUx x)⟩
  obtain ⟨s, hsub⟩ := hK.elim_finite_subcover (fun x => interior (U x)) (fun _ => isOpen_interior) hcov
  refine (s.finite_toSet.biUnion fun x _ => hUfin x).subset ?_
  rintro i ⟨y, hyf, hyK⟩
  rcases mem_iUnion₂.mp (hsub hyK) with ⟨x, hxs, hyU⟩
  exact mem_iUnion₂.mpr ⟨x, hxs, ⟨y, hyf, interior_subset hyU⟩⟩

omit [SecondCountableTopology M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma s2b_lf_of_hasControlDiameter_and_meet
    {κ : Type*} {r : M → HalfLine} {η : ControlRadius}
    (hr_cont : Continuous r) (hr_prop : Tendsto r (cocompact M) (cocompact HalfLine))
    {F S : κ → Set M} (hF_lf : LocallyFinite F)
    (hmeet : ∀ k : κ, (S k ∩ F k).Nonempty) (hsmall : ∀ k : κ, HasControlDiameter r η (S k)) :
    LocallyFinite S := by
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  refine locallyFinite_of_proper_r_proximity hr_cont hr_prop hF_lf ?_
  intro R; obtain ⟨C, _, hC⟩ := exists_bound_controlRadius_on_Iic η R
  refine ⟨R + C, fun k x hx hxr => ?_⟩
  obtain ⟨y, hyS, hyF⟩ := hmeet k
  have hd' : |(r x).1 - (r y).1| ≤ C := by
    simpa [Subtype.dist_eq, Real.dist_eq] using (hsmall k x hx y hyS).le.trans (hC _ hxr)
  exact ⟨y, hyF, by linarith [(abs_le.mp hd').1]⟩

omit [SecondCountableTopology M] in
/-- Upgrades a collar-preserving `CInfFramedDisc b` (with `bij_fderiv` and open-disc core disjoint
from `Set.range b.map`) into a genuine `SmoothCap4D b` via normal thinning, preserving `.core`,
`discCoreMap4D`, `Set.range framing`, and outer collar `{(1 + R)/2 ≤ ‖p.1‖}` identically! -/
private lemma s2b_mkSmoothCap_of_collar
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C₀ : SmoothCap4D b) (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hCol : ∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → D.framing p = C₀.disc.framing p)
    (hCore_bdy : ∀ u : ClosedD2, ‖(u : Euc 2)‖ < 1 → D.core u ∉ Set.range b.map) :
    ∃ C : SmoothCap4D b,
      C.disc.core = D.core ∧
      discCoreMap4D C.disc = discCoreMap4D D ∧
      Set.range C.disc.framing ⊆ Set.range D.framing ∧
      (∀ p : StandardHandle, (1 + R) / 2 ≤ ‖(p.1 : Euc 2)‖ → C.disc.framing p = C₀.disc.framing p) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hAtt_cpt : IsCompact (Set.range b.map) := by
    have hcl : IsClosed {p : StandardHandle | (p.1 : Euc 2) ∈ BoundaryS1} :=
      (isClosed_sphere (x := (0 : Euc 2)) (ε := 1)).preimage
        (continuous_subtype_val.comp continuous_fst)
    have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp hcl.isCompact
    exact isCompact_range b.isEmbedding.continuous
  let A_R : Set ClosedD2 := {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ R}
  have hAR_cl : IsClosed A_R := isClosed_le continuous_subtype_val.norm continuous_const
  have : CompactSpace A_R := isCompact_iff_compactSpace.mp hAR_cl.isCompact
  let F_in : A_R × Euc 2 → M := fun q => D.extMap (euc2ProdToEuc4 (q.1.1.1, q.2))
  have hFin_cont : Continuous F_in :=
    D.contMDiff_extMap.continuous.comp
      (euc2ProdToEuc4CLM.continuous.comp
        ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd))
  have hFin_disj : ∀ a : A_R, F_in (a, 0) ∉ Set.range b.map := fun a => by
    have hEq : F_in (a, 0) = D.core a.1 :=
      D.extMap_eq (a.1, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [hEq]; exact hCore_bdy a.1 (a.2.trans_lt hR1)
  obtain ⟨ε_b, hεb0, hεb_disj⟩ :=
    swarmV5M2_compact_avoid_closed_of_c0_small hFin_cont hAtt_cpt.isClosed hFin_disj
  let ρ : ℝ := min 1 (ε_b / 2)
  have hρ0 : 0 < ρ := lt_min zero_lt_one (half_pos hεb0)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρ_lt : ρ < ε_b := (min_le_right _ _).trans_lt (half_lt_self hεb0)
  let T : Euc4 → Euc4 := thinNormalMap4D ρ R
  have hT_cd : ContDiff ℝ ∞ T := contDiff_thinNormalMap4D hR0 hR1
  let mapH : StandardHandle → StandardHandle := fun p =>
    let s : ℝ := thinNormalScale ρ R ‖(p.1 : Euc 2)‖
    (p.1, ⟨s • p.2.1, by
      have hs0 : 0 ≤ s := le_trans hρ0.le (thinNormalScale_bounds hρ1 _).1
      have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc 2)]⟩)
  have hmapH_eq : ∀ p : StandardHandle, T (handleToEuc4 p) = handleToEuc4 (mapH p) := fun p => by
    simp [T, thinNormalMap4D, mapH, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hmapH_cont : Continuous mapH := by
    refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
    exact ((contDiff_thinNormalScale ρ R).continuous.comp
      (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))).smul
        (continuous_subtype_val.comp continuous_snd)
  have hmapH_inj : Function.Injective mapH := fun p₁ p₂ h => by
    have h1 := congrArg handleToEuc4 h
    rw [← hmapH_eq, ← hmapH_eq] at h1
    have h2 := congrArg (thinNormalInv4D ρ R) h1
    rw [thinNormalMap4D_leftInv hρ0 hρ1, thinNormalMap4D_leftInv hρ0 hρ1] at h2
    exact isEmbedding_handleToEuc4.injective h2
  let D_thin : CInfFramedDisc b := {
    framing := ⟨fun p => D.framing (mapH p), D.framing.continuous.comp hmapH_cont⟩
    agrees_boundary := fun p => by
      change D.framing (mapH p.1) = b.map p
      have h1 : (1 + R) / 2 ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖ := by
        rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp p.2]; linarith
      have hmap_id : mapH p.1 = p.1 := isEmbedding_handleToEuc4.injective
        ((hmapH_eq p.1).symm.trans (thinNormalMap4D_eq_id_of_ge hR1 h1))
      rw [hmap_id]; exact D.agrees_boundary p
    disjoint_K := D.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨mapH p, rfl⟩)
    locally_injective := fun p => by
      obtain ⟨U, hU, hinj⟩ := D.locally_injective (mapH p)
      exact ⟨mapH ⁻¹' U, hmapH_cont.continuousAt.preimage_mem_nhds hU,
        fun x hx y hy h => hmapH_inj (hinj hx hy h)⟩
    extMap := D.extMap ∘ T
    contMDiff_extMap := D.contMDiff_extMap.comp hT_cd.contMDiff
    extMap_eq := fun p => by
      change D.extMap (T (handleToEuc4 p)) = D.framing (mapH p)
      rw [hmapH_eq p, D.extMap_eq] }
  let C_thin : SmoothCap4D b := {
    disc := D_thin
    bij_fderiv := fun p => by
      let z := handleToEuc4 p
      have hT_diff : DifferentiableAt ℝ T z := hT_cd.differentiable (by simp) z
      have hD_diff : DifferentiableAt ℝ (chartAt Euc4 (D.extMap (T z)) ∘ D.extMap) (T z) := by
        let e := chartAt Euc4 (D.extMap (T z))
        exact (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas
            (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)).contMDiffAt
            (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (T z)
              D.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      have hcomp := (hD_diff.hasFDerivAt.comp z hT_diff.hasFDerivAt).fderiv
      change Function.Bijective (fderiv ℝ ((chartAt Euc4 (D.extMap (T z)) ∘ D.extMap) ∘ T) z)
      rw [hcomp, hmapH_eq p]
      exact (hD_bij (mapH p)).comp (thinNormalMap4D_bijective_fderiv hρ0 hρ1 hR0 hR1 z)
    open_disj_bdy := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, hpOpen, rfl⟩ hb
      change D.framing (mapH p) ∈ Set.range b.map at hb
      by_cases hle : ‖(p.1 : Euc 2)‖ ≤ R
      · have hs : thinNormalScale ρ R ‖(p.1 : Euc 2)‖ = ρ :=
          thinNormalScale_eq_rho hR1 hle
        have hvn : ‖(mapH p).2.1‖ < ε_b := by
          change ‖thinNormalScale ρ R ‖(p.1 : Euc 2)‖ • (p.2 : Euc 2)‖ < ε_b
          rw [hs, norm_smul, Real.norm_of_nonneg hρ0.le]
          exact (mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.mp p.2.2)).trans_lt hρ_lt
        have hEq : F_in (⟨p.1, hle⟩, (mapH p).2.1) = D.framing (mapH p) :=
          D.extMap_eq (mapH p)
        exact hεb_disj ⟨p.1, hle⟩ (mapH p).2.1 hvn (hEq.symm ▸ hb)
      · have hge : R ≤ ‖((mapH p).1 : Euc 2)‖ := le_of_not_ge hle
        rw [hCol (mapH p) hge] at hb
        exact Set.disjoint_left.mp C₀.open_disj_bdy ⟨mapH p, hpOpen, rfl⟩ hb }
  refine ⟨C_thin, ?_, ?_, ?_, ?_⟩
  · ext u
    change D.framing (mapH (u, ⟨0, mem_closedBall_self zero_le_one⟩)) =
      D.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    congr 1; exact Prod.ext rfl (Subtype.ext (by simp [mapH]))
  · funext u
    change D.extMap (thinNormalMap4D ρ R (euc2ProdToEuc4 (u, 0))) = D.extMap (euc2ProdToEuc4 (u, 0))
    simp [thinNormalMap4D, euc4ToEuc2Prod_euc2ProdToEuc4]
  · rintro _ ⟨p, rfl⟩; exact ⟨mapH p, rfl⟩
  · intro p hp
    have hmap_id : mapH p = p := isEmbedding_handleToEuc4.injective
      ((hmapH_eq p).symm.trans (thinNormalMap4D_eq_id_of_ge hR1 (by simpa [handleToEuc4] using hp)))
    change D.framing (mapH p) = C₀.disc.framing p
    rw [hmap_id, hCol p (by linarith)]

omit [SecondCountableTopology M] in
/-- Compactness margin `R_x ∈ [1/2, 1)` strictly bounding all self-hits of `D` and all mutual hits
of `D` with finitely many discs `E j`. -/
private lemma s2b_exists_hit_radius_lt_one
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    {mE : ℕ} {KE : Fin mE → Set M} {bE : ∀ j : Fin mE, FramedDiskBoundary M (KE j)}
    (E : ∀ j : Fin mE, CInfFramedDisc (bE j))
    (hSelf_lt1 : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y → ‖x.1‖ < 1 ∧ ‖y.1‖ < 1)
    (hMut_lt1 : ∀ (j : Fin mE) (x y : ClosedD2), D.core x = (E j).core y → ‖x.1‖ < 1) :
    ∃ R : ℝ, 1 / 2 ≤ R ∧ R < 1 ∧
      (∀ x y : ClosedD2, x ≠ y → D.core x = D.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R) ∧
      (∀ (j : Fin mE) (x y : ClosedD2), D.core x = (E j).core y → ‖x.1‖ < R) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  obtain ⟨δ_inj, hδ_pos, ε_inj, hε_inj_pos, hinj⟩ := disc_uniform_local_inj D hD_bij
  let S_self : Set (ClosedD2 × ClosedD2) :=
    {p | δ_inj ≤ ‖(p.1 : Euc 2) - (p.2 : Euc 2)‖ ∧ D.core p.1 = D.core p.2}
  have hS_self_cpt : IsCompact S_self :=
    ((isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).norm)).inter
      (isClosed_eq (D.core.continuous.comp continuous_fst) (D.core.continuous.comp continuous_snd))).isCompact
  have hSep_of_self : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y → δ_inj ≤ ‖x.1 - y.1‖ := by
    intro x y hxy hEq
    by_contra hlt; push Not at hlt
    exact hinj (fun _ => 0) contDiff_const (fun _ _ => by simp [hε_inj_pos])
      (fun _ _ => by simp [fderiv_const_apply, hε_inj_pos]) x y hlt hxy
      (by rw [swarmV5M2_disc_extMap_core_eq, swarmV5M2_disc_extMap_core_eq]; exact hEq)
  have hr_self : ∃ r_s : ℝ, 1 / 2 ≤ r_s ∧ r_s < 1 ∧
      ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y → ‖x.1‖ < r_s ∧ ‖y.1‖ < r_s := by
    by_cases hne : S_self.Nonempty
    · let f : ClosedD2 × ClosedD2 → ℝ := fun p => max ‖p.1.1‖ ‖p.2.1‖
      have hf : Continuous f :=
        (continuous_subtype_val.comp continuous_fst).norm.max
          (continuous_subtype_val.comp continuous_snd).norm
      obtain ⟨p₀, hp₀, hmax⟩ := hS_self_cpt.exists_isMaxOn hne hf.continuousOn
      have hne0 : p₀.1 ≠ p₀.2 := fun h => by
        have hle := hp₀.1; rw [h, sub_self, norm_zero] at hle; linarith
      have hlt0 : f p₀ < 1 := max_lt (hSelf_lt1 p₀.1 p₀.2 hne0 hp₀.2).1 (hSelf_lt1 p₀.1 p₀.2 hne0 hp₀.2).2
      let r_s : ℝ := max (1 / 2) ((f p₀ + 1) / 2)
      refine ⟨r_s, le_max_left _ _, max_lt (by norm_num) (by linarith), fun x y hxy hEq => ?_⟩
      have hle : f (x, y) ≤ f p₀ := hmax ⟨hSep_of_self x y hxy hEq, hEq⟩
      have hgt : f p₀ < r_s := (show f p₀ < (f p₀ + 1) / 2 by linarith).trans_le (le_max_right _ _)
      exact ⟨(le_max_left _ _).trans_lt (hle.trans_lt hgt),
        (le_max_right _ _).trans_lt (hle.trans_lt hgt)⟩
    · refine ⟨1 / 2, le_rfl, by norm_num, fun x y hxy hEq => ?_⟩
      exact False.elim (hne ⟨(x, y), hSep_of_self x y hxy hEq, hEq⟩)
  obtain ⟨r_s, hrs_lo, hrs_hi, hSelf_rs⟩ := hr_self
  have hr_j (j : Fin mE) : ∃ r_j : ℝ, 1 / 2 ≤ r_j ∧ r_j < 1 ∧
      ∀ x y : ClosedD2, D.core x = (E j).core y → ‖x.1‖ < r_j := by
    let S_j : Set (ClosedD2 × ClosedD2) := {p | D.core p.1 = (E j).core p.2}
    have hSj_cpt : IsCompact S_j :=
      (isClosed_eq (D.core.continuous.comp continuous_fst) ((E j).core.continuous.comp continuous_snd)).isCompact
    by_cases hne : S_j.Nonempty
    · let g : ClosedD2 × ClosedD2 → ℝ := fun p => ‖p.1.1‖
      have hg : Continuous g := (continuous_subtype_val.comp continuous_fst).norm
      obtain ⟨p₀, hp₀, hmax⟩ := hSj_cpt.exists_isMaxOn hne hg.continuousOn
      have hlt0 : g p₀ < 1 := hMut_lt1 j p₀.1 p₀.2 hp₀
      let r_j : ℝ := max (1 / 2) ((g p₀ + 1) / 2)
      refine ⟨r_j, le_max_left _ _, max_lt (by norm_num) (by linarith), fun x y hEq => ?_⟩
      have hle : g (x, y) ≤ g p₀ := hmax hEq
      have hgt : g p₀ < r_j := (show g p₀ < (g p₀ + 1) / 2 by linarith).trans_le (le_max_right _ _)
      exact hle.trans_lt hgt
    · exact ⟨1 / 2, le_rfl, by norm_num, fun x y hEq => False.elim (hne ⟨(x, y), hEq⟩)⟩
  choose r_j hrj_lo hrj_hi hMut_rj using hr_j
  have hMax_ex : ∃ R : ℝ, r_s ≤ R ∧ R < 1 ∧ ∀ j : Fin mE, r_j j ≤ R := by
    have hind : ∀ s : Finset (Fin mE), ∃ R : ℝ, r_s ≤ R ∧ R < 1 ∧ ∀ j ∈ s, r_j j ≤ R := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨r_s, le_rfl, hrs_hi, fun _ h => (Finset.notMem_empty _ h).elim⟩
      | @insert a s _ ih =>
        obtain ⟨R₀, hR₀_lo, hR₀_hi, hR₀_mem⟩ := ih
        refine ⟨max (r_j a) R₀, hR₀_lo.trans (le_max_right _ _), max_lt (hrj_hi a) hR₀_hi, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · exact le_max_left _ _
        · exact (hR₀_mem j hjs).trans (le_max_right _ _)
    obtain ⟨R, h1, h2, h3⟩ := hind Finset.univ
    exact ⟨R, h1, h2, fun j => h3 j (Finset.mem_univ j)⟩
  obtain ⟨R, hR_ge_rs, hR_lt1, hR_ge_rj⟩ := hMax_ex
  exact ⟨R, hrs_lo.trans hR_ge_rs, hR_lt1,
    fun x y hxy hEq => ⟨(hSelf_rs x y hxy hEq).1.trans_le hR_ge_rs,
      (hSelf_rs x y hxy hEq).2.trans_le hR_ge_rs⟩,
    fun j x y hEq => (hMut_rj j x y hEq).trans_le (hR_ge_rj j)⟩

end S2BTransvHelpers

section S2BGenericSweep

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Sweep invariant at step `n`: every cap with `enum x < n` is self-transverse, mutually
transverse to every other cap with `enum y < n`, and triple-point-free across `< n`. -/
private structure S2BSweepState
    {η η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {oc : F3S2ExtraFullOutwardCapsGen η_r1 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : S2BRound1SeparatedCapsGen η_r1 Qv hLift oc S1)
    (enum : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.toExtra05.hG_eq → ℕ)
    (Z_S1 Z_M1 Z_bp : Set M)
    (n : ℕ) where
  C : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.toExtra05.hG_eq,
    SmoothCap4D (s2bBranchBdy S1 sep.toExtra05.hG_eq x)
  r_col : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.toExtra05.hG_eq → ℝ
  hr_col : ∀ x, 1 / 2 ≤ r_col x ∧ r_col x < 1
  sub : ∀ x, Set.range (C x).disc.framing ⊆ Set.range (s2bInitCap sep x).disc.framing
  collar : ∀ x (p : StandardHandle), r_col x ≤ ‖(p.1 : Euc 2)‖ →
    (C x).disc.framing p = (s2bInitCap sep x).disc.framing p
  open_S1 : ∀ x (u : ClosedD2), (u : Euc 2) ∈ OpenD2 → (C x).disc.core u ∉ Z_S1
  core_ext : ∀ x, Disjoint (Set.range (C x).disc.core) (f3s2ExtAndExactObstacle S1 x.1)
  core_M1 : ∀ x, Disjoint (Set.range (C x).disc.core) Z_M1
  open_bp : ∀ x (u : ClosedD2), (u : Euc 2) ∈ OpenD2 → (C x).disc.core u ∉ Z_bp
  self_tr : ∀ x, enum x < n → ∀ u v : ClosedD2, u ≠ v → (C x).disc.core u = (C x).disc.core v →
    manifoldTransverseSign4D P.orient (discCoreMap4D (C x).disc) (discCoreMap4D (C x).disc) u.1 v.1 ≠ 0
  pair_tr : ∀ x y, enum x < n → enum y < n → x ≠ y → ∀ u v : ClosedD2,
    (C x).disc.core u = (C y).disc.core v →
    manifoldTransverseSign4D P.orient (discCoreMap4D (C x).disc) (discCoreMap4D (C y).disc) u.1 v.1 ≠ 0
  no_triple : ∀ x₁ x₂ x₃, enum x₁ < n → enum x₂ < n → enum x₃ < n →
    ∀ u₁ u₂ u₃ : ClosedD2,
    (x₁, u₁) ≠ (x₂, u₂) → (x₁, u₁) ≠ (x₃, u₃) → (x₂, u₂) ≠ (x₃, u₃) →
    (C x₁).disc.core u₁ = (C x₂).disc.core u₂ → (C x₁).disc.core u₁ ≠ (C x₃).disc.core u₃

set_option maxHeartbeats 2400000 in
/-- **Collar-Preserving Locally-Finite Generic Transversality (`s2b_exists_generic_parCaps`)**:
Perturbs the Stage-1 separated parallel cap family `{s2bInitCap sep x}` inside `{‖u‖ < r_col x}`
(`1/2 ≤ r_col x < 1`) into a globally self-transverse, mutually transverse, triple-point-free
family preserving all framings, outer collars, control diameters, and obstacle clearances! -/
theorem s2b_exists_generic_parCapsGen
    {η η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (oc : F3S2ExtraFullOutwardCapsGen η_r1 Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : S2BRound1SeparatedCapsGen η_r1 Qv hLift oc S1) :
    Nonempty (S2BGenericParCapsGen oc S1 sep) := by
  classical
  let Idx := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.toExtra05.hG_eq
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hStage1_lf : LocallyFinite (fun l : Qv.Q.S.κ => (S1.T l).stage.toThickened.thickening) := by
    let a₀ : attachingRegion :=
      ⟨(⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
    refine s2b_lf_of_hasControlDiameter_and_meet P.continuous_r P.proper_r Qv.Q.S.whitney_lf
      (fun l => ⟨(Qv.Q.S.b_W l).map a₀, (S1.T l).stage.toThickened.bdry_subset ⟨a₀, rfl⟩,
        ⟨a₀.1, (Qv.Q.S.whitney l).agrees_boundary a₀⟩⟩) S1.stage1_small_capSep
  let Z_S1 : Set M := ⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening
  have hZS1_cl : IsClosed Z_S1 :=
    hStage1_lf.isClosed_iUnion fun l => (S1.T l).stage.toThickened.isCompact_thickening.isClosed
  let Z_M1 : Set M := ⋃ m : Qv.Q.S.κ,
    Set.range (sep.toExtra05.M_A1 m).disc.core ∪
      SwarmV5.swarmRound2ExactDualCore Qv m (sep.toExtra05.M_B1 m)
  have hZM1_cl : IsClosed Z_M1 := by
    have hEq : Z_M1 = (⋃ m : Qv.Q.S.κ, Set.range (sep.toExtra05.M_A1 m).disc.core) ∪
        (⋃ m : Qv.Q.S.κ, Set.range (sep.toExtra05.M_B1 m).disc.core) ∪
        (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
      ext y; simp only [Z_M1, mem_union, mem_iUnion]
      constructor
      · rintro ⟨m, hA | hE⟩
        · exact Or.inl (Or.inl ⟨m, hA⟩)
        · rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.toExtra05.M_B1 m)
            (sep.toExtra05.validMB1.hCollar m)] at hE
          rcases hE with hN | ⟨u, _, rfl⟩
          · exact Or.inr ⟨m, hN⟩
          · exact Or.inl (Or.inr ⟨m, u, rfl⟩)
      · rintro ((⟨m, hA⟩ | ⟨m, hB⟩) | ⟨m, hN⟩)
        · exact ⟨m, Or.inl hA⟩
        · exact ⟨m, Or.inr (Or.inr hB)⟩
        · exact ⟨m, Or.inr (extra05_neckSlab_sub_exactDualCore Qv m (sep.toExtra05.M_B1 m)
            (sep.toExtra05.validMB1.hCollar m) hN)⟩
    rw [hEq]
    let a₀ : attachingRegion :=
      ⟨(⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
    have hMA_lf : LocallyFinite (fun m : Qv.Q.S.κ => Set.range (sep.toExtra05.M_A1 m).disc.core) :=
      s2b_lf_of_hasControlDiameter_and_meet P.continuous_r P.proper_r Qv.Q.transverse_lf
        (fun m => ⟨(preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map a₀,
          ⟨a₀.1.1, (sep.toExtra05.M_A1 m).disc.agrees_boundary a₀⟩,
          Or.inl (Or.inl ((Qv.Q.transverseSurface m).body.basisA_subset _ ⟨a₀, rfl⟩))⟩)
        (fun m => (sep.toExtra05.hMA1_small m).mono (sep.toExtra05.M_A1 m).disc.range_core_subset)
    have hMB_lf : LocallyFinite (fun m : Qv.Q.S.κ => Set.range (sep.toExtra05.M_B1 m).disc.core) :=
      s2b_lf_of_hasControlDiameter_and_meet P.continuous_r P.proper_r Qv.Q.transverse_lf
        (fun m => ⟨(preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map a₀,
          ⟨a₀.1.1, (sep.toExtra05.M_B1 m).disc.agrees_boundary a₀⟩,
          Or.inl (Or.inl ((Qv.Q.transverseSurface m).body.basisB_subset _ ⟨a₀, rfl⟩))⟩)
        (fun m => (sep.toExtra05.validMB1.hSmall m).mono (sep.toExtra05.M_B1 m).disc.range_core_subset)
    exact ((hMA_lf.isClosed_iUnion fun m => (isCompact_range (sep.toExtra05.M_A1 m).disc.core.continuous).isClosed).union
      (hMB_lf.isClosed_iUnion fun m => (isCompact_range (sep.toExtra05.M_B1 m).disc.core.continuous).isClosed)).union
      (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1
  let Z_bp : Set M := Qv.Q.bodyObstacle_v4
  have hZbp_cl : IsClosed Z_bp := Qv.swarm_bodyObstacle_v4_closed
  -- Local finiteness & countability of `Idx`:
  have hInit_small : ∀ x : Idx,
      HasControlDiameter r η_r1 (Set.range (s2bInitCap sep x).disc.framing) := by
    rintro ⟨k, ⟨j | j, h⟩⟩
    · exact (sep.toExtra05.hCpar_small k j h).1
    · exact (sep.toExtra05.hCpar_small k j h).2
  have hBdy_sub_S1 : ∀ x : Idx, Set.range (s2bBranchBdy S1 sep.toExtra05.hG_eq x).map ⊆
      (S1.T x.1).stage.toThickened.thickening := by
    rintro ⟨k, ⟨j | j, _⟩⟩
    · exact (S1.T k).stage.toThickened.basisA_subset j
    · exact (S1.T k).stage.toThickened.basisB_subset j
  have hInit_lf : LocallyFinite (fun x : Idx => Set.range (s2bInitCap sep x).disc.framing) := by
    have hF_lf : LocallyFinite (fun x : Idx => (S1.T x.1).stage.toThickened.thickening) := by
      intro p
      obtain ⟨U, hU, hfin⟩ := hStage1_lf p
      refine ⟨U, hU, ?_⟩
      have hSub : {x : Idx | ((S1.T x.1).stage.toThickened.thickening ∩ U).Nonempty} ⊆
          ⋃ k ∈ {k : Qv.Q.S.κ | ((S1.T k).stage.toThickened.thickening ∩ U).Nonempty},
            {x : Idx | x.1 = k} := fun x hx => mem_iUnion₂.mpr ⟨x.1, hx, rfl⟩
      refine (hfin.biUnion fun k _ => ?_).subset hSub
      have hFinFiber : ({x : Idx | x.1 = k}).Finite := by
        let f : (Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus) → Set Idx :=
          fun s => {x : Idx | ∃ hk : x.1 = k, (hk ▸ x.2.1) = s}
        have hcov : {x : Idx | x.1 = k} ⊆ ⋃ s, f s := fun x hx => by
          refine mem_iUnion.mpr ⟨hx ▸ x.2.1, hx, rfl⟩
        refine (Set.finite_iUnion fun s => ?_).subset hcov
        refine Set.Subsingleton.finite fun x₁ hx₁ x₂ hx₂ => ?_
        rcases hx₁ with ⟨h1, hs1⟩; rcases hx₂ with ⟨h2, hs2⟩
        rcases x₁ with ⟨k₁, ⟨i₁, hp₁⟩⟩; rcases x₂ with ⟨k₂, ⟨i₂, hp₂⟩⟩
        dsimp only at h1 h2; subst h1; subst h2
        dsimp only at hs1 hs2; subst hs1; subst hs2; rfl
      exact hFinFiber
    let a₀ : attachingRegion :=
      ⟨(⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
    exact s2b_lf_of_hasControlDiameter_and_meet P.continuous_r P.proper_r hF_lf
      (fun x => ⟨(s2bBranchBdy S1 sep.toExtra05.hG_eq x).map a₀,
        ⟨a₀.1, (s2bInitCap sep x).disc.agrees_boundary a₀⟩, hBdy_sub_S1 x ⟨a₀, rfl⟩⟩) hInit_small
  have hIdx_cnt : Countable Idx :=
    swarmW09B_countable_of_locallyFinite_nonempty hInit_lf fun x =>
      ⟨(s2bInitCap sep x).disc.framing (⟨0, mem_closedBall_self zero_le_one⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩), ⟨_, rfl⟩⟩
  obtain ⟨enum, henum_inj⟩ := @Countable.exists_injective_nat Idx hIdx_cnt
  -- Helper: pairwise disjointness of distinct branch boundaries
  have hBdy_pw : ∀ {x y : Idx}, x ≠ y →
      Disjoint (Set.range (s2bBranchBdy S1 sep.toExtra05.hG_eq x).map)
        (Set.range (s2bBranchBdy S1 sep.toExtra05.hG_eq y).map) := by
    intro x y hne
    by_cases hk : x.1 = y.1
    · rcases x with ⟨k₁, ⟨i₁, h₁⟩⟩; rcases y with ⟨k₂, ⟨i₂, h₂⟩⟩
      dsimp only at hk; subst hk
      have hbp := (S1.T k₁).stage.toThickened.basis_pairwiseDisjoint
        (fun h => hne (Sigma.ext rfl (heq_of_eq (Subtype.ext h))))
      rcases i₁ with a | a <;> rcases i₂ with b | b <;> exact hbp
    · exact (S1.stage1_pw hk).mono (hBdy_sub_S1 x) (hBdy_sub_S1 y)
  -- Initial state `S₀` (`n = 0`)
  let S₀ : S2BSweepState sep enum Z_S1 Z_M1 Z_bp 0 := {
    C := fun x => s2bInitCap sep x
    r_col := fun _ => 1 / 2
    hr_col := fun _ => ⟨le_rfl, by norm_num⟩
    sub := fun _ => Subset.rfl
    collar := fun _ _ _ => rfl
    open_S1 := fun x u hu hmem => by
      rcases mem_iUnion.mp hmem with ⟨l, hl⟩
      rcases x with ⟨k, ⟨j | j, h⟩⟩
      · exact Set.disjoint_left.mp (sep.hCpar_open_disj_S1 k l j h).1 ⟨u, hu, rfl⟩ hl
      · exact Set.disjoint_left.mp (sep.hCpar_open_disj_S1 k l j h).2 ⟨u, hu, rfl⟩ hl
    core_ext := fun x => by
      rcases x with ⟨k, ⟨j | j, h⟩⟩
      · exact (sep.hCpar_core_disj_ext k j h).1
      · exact (sep.hCpar_core_disj_ext k j h).2
    core_M1 := fun x => disjoint_iUnion_right.mpr fun m => by
      rcases x with ⟨k, ⟨j | j, h⟩⟩
      · exact (sep.toExtra05.hCpar_disj_M1 m k j h).1
      · exact (sep.toExtra05.hCpar_disj_M1 m k j h).2
    open_bp := fun x u hu hmem => by
      rcases hmem with (hObs | hCol) | hBP
      · exact Set.disjoint_left.mp (s2bInitCap sep x).disc.disjoint_K
          ((s2bInitCap sep x).disc.range_core_subset ⟨u, rfl⟩) hObs
      · rcases mem_iUnion.mp hCol with ⟨m, hm⟩
        have hSubExt : (Qv.Q.S.outerCollar m).collarMap '' outerCollarClosedHalf ⊆
            f3s2ExtAndExactObstacle S1 x.1 := by
          by_cases hmk : x.1 = m
          · rw [hmk]
            exact (SwarmV5Close.v5cStage1ExtObstacle_ownCollar_sub S1 m).trans subset_union_left
          · exact (Set.image_subset_range _ _).trans
              ((SwarmV5Close.v5cStage1ExtObstacle_foreignCollar_sub S1 hmk).trans subset_union_left)
        rcases x with ⟨k, ⟨j | j, h⟩⟩
        · exact Set.disjoint_left.mp (sep.hCpar_core_disj_ext k j h).1 ⟨u, rfl⟩ (hSubExt hm)
        · exact Set.disjoint_left.mp (sep.hCpar_core_disj_ext k j h).2 ⟨u, rfl⟩ (hSubExt hm)
      · rcases mem_iUnion.mp hBP with ⟨m, hm⟩
        rcases x with ⟨k, ⟨j | j, h⟩⟩
        · exact Set.disjoint_left.mp (sep.hCpar_open_disj_bodyPunc k m j h).1 ⟨u, hu, rfl⟩ hm
        · exact Set.disjoint_left.mp (sep.hCpar_open_disj_bodyPunc k m j h).2 ⟨u, hu, rfl⟩ hm
    self_tr := fun _ h => (Nat.not_lt_zero _ h).elim
    pair_tr := fun _ _ h => (Nat.not_lt_zero _ h).elim
    no_triple := fun _ _ _ h => (Nat.not_lt_zero _ h).elim }
  -- Inductive step `n → n + 1`
  have hStep : ∀ (n : ℕ) (S : S2BSweepState sep enum Z_S1 Z_M1 Z_bp n),
      ∃ S' : S2BSweepState sep enum Z_S1 Z_M1 Z_bp (n + 1),
        ∀ x : Idx, enum x ≠ n → S'.C x = S.C x ∧ S'.r_col x = S.r_col x := by
    intro n S
    by_cases hex : ∃ x₀ : Idx, enum x₀ = n
    swap
    · refine ⟨{
        C := S.C, r_col := S.r_col, hr_col := S.hr_col, sub := S.sub, collar := S.collar
        open_S1 := S.open_S1, core_ext := S.core_ext, core_M1 := S.core_M1, open_bp := S.open_bp
        self_tr := fun x hx => S.self_tr x (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hx) fun h => hex ⟨x, h⟩)
        pair_tr := fun x y hx hy => S.pair_tr x y
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hx) fun h => hex ⟨x, h⟩)
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hy) fun h => hex ⟨y, h⟩)
        no_triple := fun x₁ x₂ x₃ h1 h2 h3 => S.no_triple x₁ x₂ x₃
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) fun h => hex ⟨x₁, h⟩)
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h2) fun h => hex ⟨x₂, h⟩)
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h3) fun h => hex ⟨x₃, h⟩) },
        fun _ _ => ⟨rfl, rfl⟩⟩
    obtain ⟨x₀, hx₀⟩ := hex
    let NearPrev : Set Idx := {y : Idx | enum y < n ∧
      (Set.range (s2bInitCap sep y).disc.framing ∩ Set.range (s2bInitCap sep x₀).disc.framing).Nonempty}
    have hNear_fin : NearPrev.Finite :=
      (s2b_lf_finite_inter_compact hInit_lf
        (isCompact_range (s2bInitCap sep x₀).disc.framing.continuous)).subset fun _ h => h.2
    let Np : ℕ := hNear_fin.toFinset.card
    let ePrev : Fin Np ≃ NearPrev :=
      (hNear_fin.toFinset.equivFin.symm).trans
        (Equiv.subtypeEquivRight fun _ => Set.Finite.mem_toFinset hNear_fin)
    let bPrev : Fin Np → FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F') :=
      fun i => s2bBranchBdy S1 sep.toExtra05.hG_eq (ePrev i).1
    let EPrev : ∀ i : Fin Np, CInfFramedDisc (bPrev i) := fun i => (S.C (ePrev i).1).disc
    let ClosedAvoid : Set M := Z_S1 ∪ f3s2ExtAndExactObstacle S1 x₀.1 ∪ Z_M1 ∪ Z_bp
    have hCl_closed : IsClosed ClosedAvoid :=
      ((hZS1_cl.union (isClosed_f3s2ExtAndExactObstacle S1 x₀.1)).union hZM1_cl).union hZbp_cl
    have hE_bdy_in_Cl : ∀ (i : Fin Np) (y : ClosedD2), ‖(y : Euc 2)‖ = 1 →
        (EPrev i).core y ∈ ClosedAvoid := by
      intro i y hy1
      let a : attachingRegion := ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hy1⟩
      have hmem : (EPrev i).core y ∈ (S1.T (ePrev i).1.1).stage.toThickened.thickening := by
        have h1 : (EPrev i).core y = (bPrev i).map a := (EPrev i).agrees_boundary a
        rw [h1]; exact hBdy_sub_S1 (ePrev i).1 ⟨a, rfl⟩
      exact Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨(ePrev i).1.1, hmem⟩)))
    -- Every self-hit of `S.C x₀` and mutual hit with `EPrev i` lies in `OpenD2`
    have hSelf_lt1 : ∀ u v : ClosedD2, u ≠ v → (S.C x₀).disc.core u = (S.C x₀).disc.core v →
        ‖u.1‖ < 1 ∧ ‖v.1‖ < 1 := by
      intro u v huv hEq
      have h1 : ‖u.1‖ < 1 := by
        by_contra hge
        have hu1 : ‖u.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hge)
        let au : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
        have hbu : (S.C x₀).disc.core u = (s2bBranchBdy S1 sep.toExtra05.hG_eq x₀).map au :=
          (S.C x₀).disc.agrees_boundary au
        by_cases hv1 : ‖v.1‖ = 1
        · let av : attachingRegion := ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩
          have hbv : (S.C x₀).disc.core v = (s2bBranchBdy S1 sep.toExtra05.hG_eq x₀).map av :=
            (S.C x₀).disc.agrees_boundary av
          have ha_eq : au = av := (s2bBranchBdy S1 sep.toExtra05.hG_eq x₀).isEmbedding.injective
            (hbu.symm.trans (hEq.trans hbv))
          exact huv (congrArg (fun a : attachingRegion => a.1.1) ha_eq)
        · have hvlt : ‖v.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp v.2) hv1
          exact S.open_S1 x₀ v (mem_ball_zero_iff.mpr hvlt)
            (hEq ▸ hbu ▸ mem_iUnion.mpr ⟨x₀.1, hBdy_sub_S1 x₀ ⟨au, rfl⟩⟩)
      have h2 : ‖v.1‖ < 1 := by
        by_contra hge
        have hv1 : ‖v.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp v.2) (not_lt.mp hge)
        let av : attachingRegion := ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩
        have hbv : (S.C x₀).disc.core v = (s2bBranchBdy S1 sep.toExtra05.hG_eq x₀).map av :=
          (S.C x₀).disc.agrees_boundary av
        exact S.open_S1 x₀ u (mem_ball_zero_iff.mpr h1)
          (hEq.symm ▸ hbv ▸ mem_iUnion.mpr ⟨x₀.1, hBdy_sub_S1 x₀ ⟨av, rfl⟩⟩)
      exact ⟨h1, h2⟩
    have hMut_lt1 : ∀ (i : Fin Np) (u v : ClosedD2), (S.C x₀).disc.core u = (EPrev i).core v →
        ‖u.1‖ < 1 := by
      intro i u v hEq
      by_contra hge
      have hu1 : ‖u.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hge)
      let au : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      have hbu : (S.C x₀).disc.core u = (s2bBranchBdy S1 sep.toExtra05.hG_eq x₀).map au :=
        (S.C x₀).disc.agrees_boundary au
      by_cases hv1 : ‖v.1‖ = 1
      · let av : attachingRegion := ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩
        have hbv : (EPrev i).core v = (bPrev i).map av := (EPrev i).agrees_boundary av
        have hne_ix : x₀ ≠ (ePrev i).1 := fun h => by
          have := (ePrev i).2.1; rw [← h, hx₀] at this; exact lt_irrefl _ this
        exact Set.disjoint_left.mp (hBdy_pw hne_ix) ⟨au, rfl⟩ ⟨av, hbv.symm.trans (hEq.symm.trans hbu)⟩
      · have hvlt : ‖v.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp v.2) hv1
        exact S.open_S1 (ePrev i).1 v (mem_ball_zero_iff.mpr hvlt)
          (hEq ▸ hbu ▸ mem_iUnion.mpr ⟨x₀.1, hBdy_sub_S1 x₀ ⟨au, rfl⟩⟩)
    obtain ⟨R_hit, hRhit_lo, hRhit_hi, hSelf_R, hMut_R⟩ :=
      s2b_exists_hit_radius_lt_one (S.C x₀).disc (S.C x₀).bij_fderiv EPrev hSelf_lt1 hMut_lt1
    let R : ℝ := max R_hit (S.r_col x₀)
    have hR_ge_half : (1 / 2 : ℝ) ≤ R := hRhit_lo.trans (le_max_left _ _)
    have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num) hR_ge_half
    have hR_lt1 : R < 1 := max_lt hRhit_hi (S.hr_col x₀).2
    have hR_le1 : R ≤ 1 := hR_lt1.le
    -- Finite previous double-point set `Z_avoid`
    have hPrev_self_fin : ∀ y ∈ NearPrev,
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (S.C y).disc.core p.1 = (S.C y).disc.core p.2}.Finite := by
      intro y hy
      refine (swarmV5M2_collar_stability_self P.orient (S.C y).disc (S.C y).bij_fderiv ?_
        (S.self_tr y hy.1)).1
      intro u v huv hEq
      have h1 : ‖u.1‖ < 1 := by
        by_contra hge
        have hu1 : ‖u.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hge)
        let au : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
        have hbu := (S.C y).disc.agrees_boundary au
        by_cases hv1 : ‖v.1‖ = 1
        · let av : attachingRegion := ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩
          have hbv := (S.C y).disc.agrees_boundary av
          exact huv (congrArg (fun a : attachingRegion => a.1.1)
            ((s2bBranchBdy S1 sep.toExtra05.hG_eq y).isEmbedding.injective (hbu.symm.trans (hEq.trans hbv))))
        · exact S.open_S1 y v (mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp v.2) hv1))
            (hEq ▸ hbu ▸ mem_iUnion.mpr ⟨y.1, hBdy_sub_S1 y ⟨au, rfl⟩⟩)
      have h2 : ‖v.1‖ < 1 := by
        by_contra hge
        have hv1 : ‖v.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp v.2) (not_lt.mp hge)
        let av : attachingRegion := ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩
        exact S.open_S1 y u (mem_ball_zero_iff.mpr h1)
          (hEq.symm ▸ (S.C y).disc.agrees_boundary av ▸ mem_iUnion.mpr ⟨y.1, hBdy_sub_S1 y ⟨av, rfl⟩⟩)
      exact ⟨h1, h2⟩
    have hPrev_pair_fin : ∀ y₁ ∈ NearPrev, ∀ y₂ ∈ NearPrev, y₁ ≠ y₂ →
        {p : ClosedD2 × ClosedD2 | (S.C y₁).disc.core p.1 = (S.C y₂).disc.core p.2}.Finite := by
      intro y₁ hy₁ y₂ hy₂ hne
      refine (swarmV5M2_collar_stability_disc P.orient (S.C y₁).disc (S.C y₁).bij_fderiv (S.C y₂).disc ?_
        (S.pair_tr y₁ y₂ hy₁.1 hy₂.1 hne)).1
      intro u v hEq
      have h1 : ‖u.1‖ < 1 := by
        by_contra hge
        have hu1 : ‖u.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hge)
        let au : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
        have hbu := (S.C y₁).disc.agrees_boundary au
        by_cases hv1 : ‖v.1‖ = 1
        · let av : attachingRegion := ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩
          exact Set.disjoint_left.mp (hBdy_pw hne) ⟨au, rfl⟩
            ⟨av, (S.C y₂).disc.agrees_boundary av |>.symm.trans (hEq.symm.trans hbu)⟩
        · exact S.open_S1 y₂ v (mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp v.2) hv1))
            (hEq ▸ hbu ▸ mem_iUnion.mpr ⟨y₁.1, hBdy_sub_S1 y₁ ⟨au, rfl⟩⟩)
      have h2 : ‖v.1‖ < 1 := by
        by_contra hge
        have hv1 : ‖v.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp v.2) (not_lt.mp hge)
        let av : attachingRegion := ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩
        exact S.open_S1 y₁ u (mem_ball_zero_iff.mpr h1)
          (hEq.symm ▸ (S.C y₂).disc.agrees_boundary av ▸ mem_iUnion.mpr ⟨y₂.1, hBdy_sub_S1 y₂ ⟨av, rfl⟩⟩)
      exact ⟨h1, h2⟩
    let Z_avoid : Set M :=
      (⋃ y ∈ NearPrev, (fun p : ClosedD2 × ClosedD2 => (S.C y).disc.core p.1) ''
        {p | p.1 ≠ p.2 ∧ (S.C y).disc.core p.1 = (S.C y).disc.core p.2}) ∪
      (⋃ y₁ ∈ NearPrev, ⋃ y₂ ∈ NearPrev,
        if y₁ = y₂ then (∅ : Set M) else
          (fun p : ClosedD2 × ClosedD2 => (S.C y₁).disc.core p.1) ''
            {p | (S.C y₁).disc.core p.1 = (S.C y₂).disc.core p.2})
    have hZ_fin : Z_avoid.Finite :=
      (hNear_fin.biUnion fun y hy => (hPrev_self_fin y hy).image _).union
        (hNear_fin.biUnion fun y₁ hy₁ => hNear_fin.biUnion fun y₂ hy₂ => by
          split_ifs with hEq
          · exact Set.finite_empty
          · exact (hPrev_pair_fin y₁ hy₁ y₂ hy₂ hEq).image _)
    have hCl_avoid0 : ∀ u : ClosedD2, ‖u.1‖ < R → u.1 ∉ (∅ : Set (Euc 2)) →
        (S.C x₀).disc.core u ∉ ClosedAvoid := by
      intro u hu _ hmem
      have huO : (u : Euc 2) ∈ OpenD2 := mem_ball_zero_iff.mpr (hu.trans hR_lt1)
      rcases hmem with ((h1 | h2) | h3) | h4
      · exact S.open_S1 x₀ u huO h1
      · exact Set.disjoint_left.mp (S.core_ext x₀) ⟨u, rfl⟩ h2
      · exact Set.disjoint_left.mp (S.core_M1 x₀) ⟨u, rfl⟩ h3
      · exact S.open_bp x₀ u huO h4
    -- Step A: Self-transversality fixing `{R ≤ ‖p.1‖}`
    obtain ⟨ra, hra0, hralt, _, _, _, φa, hφa_cd, hφa_supp, hφa_bd, _, _,
        hDa_selfC, hDa_selfTr, hDa_cl, _⟩ :=
      swarmV5M2_disc_make_self_transverse_fixCompact P.orient (K_S := (∅ : Set M)) (mS := 0) Fin.elim0
        (S.C x₀).disc hR_pos hR_le1 isClosed_empty (fun j => j.elim0) (S.C x₀).bij_fderiv
        (fun u v huv hEq => ⟨(hSelf_R u v huv hEq).1.trans_le (le_max_left _ _),
          (hSelf_R u v huv hEq).2.trans_le (le_max_left _ _), id, id⟩)
        hCl_closed hCl_avoid0 (fun j => j.elim0) zero_lt_one
    let Da := collarShearDisc (S.C x₀).disc hra0 hralt hR_le1 φa hφa_cd hφa_supp hφa_bd (S.C x₀).bij_fderiv
    have hDa_sub : Set.range Da.framing ⊆ Set.range (s2bInitCap sep x₀).disc.framing :=
      (collarShearDisc_range_subset _ _ _ _ _ _ _ _ _).trans (S.sub x₀)
    have hDa_col : ∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → Da.framing p = (S.C x₀).disc.framing p :=
      fun p hp => collarShearDisc_framing_eq_of_norm_ge _ _ _ _ _ _ _ _ _ hp
    have hDa_bij := collarShearDisc_bijective_fderiv (S.C x₀).disc hra0 hralt hR_le1 φa hφa_cd hφa_supp hφa_bd
      (S.C x₀).bij_fderiv
    have hDa_EC : ∀ (i : Fin Np) (u v : ClosedD2), Da.core u = (EPrev i).core v →
        ‖u.1‖ < R ∧ ‖v.1‖ < 1 ∧ u.1 ∉ (∅ : Set (Euc 2)) := by
      intro i u v hEq
      have hu_lt : ‖u.1‖ < R := by
        by_contra hge; push Not at hge
        have h1 : Da.core u = (S.C x₀).disc.core u := hDa_col (u, ⟨0, mem_closedBall_self zero_le_one⟩) hge
        exact not_lt_of_ge hge ((hMut_R i u v (h1.symm.trans hEq)).trans_le (le_max_left _ _))
      have hv_lt : ‖v.1‖ < 1 := by
        by_contra hge
        have hv1 : ‖v.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp v.2) (not_lt.mp hge)
        exact hDa_cl u hu_lt id (hEq ▸ hE_bdy_in_Cl i v hv1)
      exact ⟨hu_lt, hv_lt, id⟩
    have hSC_core_eq : ∀ {y₁ y₂ : Idx}, y₁ = y₂ → (S.C y₁).disc.core = (S.C y₂).disc.core :=
      fun h => by subst h; rfl
    have hSC_map_eq : ∀ {y₁ y₂ : Idx}, y₁ = y₂ →
        discCoreMap4D (S.C y₁).disc = discCoreMap4D (S.C y₂).disc :=
      fun h => by subst h; rfl
    have hDa_ZC : ∀ u : ClosedD2, Da.core u ∈ Z_avoid → ‖u.1‖ < R ∧ u.1 ∉ (∅ : Set (Euc 2)) := by
      intro u huZ
      have hex_i : ∃ i : Fin Np, ∃ v : ClosedD2, Da.core u = (EPrev i).core v := by
        rcases huZ with hZs | hZp
        · obtain ⟨y, hy, p, _, hpEq⟩ := mem_iUnion₂.mp hZs
          refine ⟨ePrev.symm ⟨y, hy⟩, p.1, ?_⟩
          have hval : (ePrev (ePrev.symm ⟨y, hy⟩)).1 = y := congrArg Subtype.val (ePrev.apply_symm_apply ⟨y, hy⟩)
          change Da.core u = (S.C (ePrev (ePrev.symm ⟨y, hy⟩)).1).disc.core p.1
          rw [hSC_core_eq hval]; exact hpEq.symm
        · obtain ⟨y₁, hy₁, hy₂⟩ := mem_iUnion₂.mp hZp
          obtain ⟨y₂, _, hmem⟩ := mem_iUnion₂.mp hy₂
          split_ifs at hmem with hEqy
          · exact hmem.elim
          · obtain ⟨p, _, hpEq⟩ := hmem
            refine ⟨ePrev.symm ⟨y₁, hy₁⟩, p.1, ?_⟩
            have hval : (ePrev (ePrev.symm ⟨y₁, hy₁⟩)).1 = y₁ :=
              congrArg Subtype.val (ePrev.apply_symm_apply ⟨y₁, hy₁⟩)
            change Da.core u = (S.C (ePrev (ePrev.symm ⟨y₁, hy₁⟩)).1).disc.core p.1
            rw [hSC_core_eq hval]; exact hpEq.symm
      obtain ⟨i, v, hEq⟩ := hex_i
      exact ⟨(hDa_EC i u v hEq).1, id⟩
    -- Step B: Mutual transversality & avoiding `Z_avoid` fixing `{R ≤ ‖p.1‖}`
    obtain ⟨rb, hrb0, hrblt, _, _, _, φb, hφb_cd, hφb_supp, hφb_bd, _, _,
        hDb_selfC, hDb_EC, hDb_cl, hDb_Z, ⟨eb_self, heb_self⟩, _, hDb_Etr⟩ :=
      swarmV5M2_disc_make_transverse_fixCompact P.orient (K_S := (∅ : Set M)) (mS := 0) Fin.elim0
        EPrev hZ_fin Da hR_pos hR_le1 isClosed_empty (fun j => j.elim0) hDa_bij
        hDa_selfC hDa_EC hDa_ZC hCl_closed hDa_cl hE_bdy_in_Cl hDa_selfTr (fun j => j.elim0) zero_lt_one
    let Db := collarShearDisc Da hrb0 hrblt hR_le1 φb hφb_cd hφb_supp hφb_bd hDa_bij
    have hDb_sub : Set.range Db.framing ⊆ Set.range (s2bInitCap sep x₀).disc.framing :=
      (collarShearDisc_range_subset _ _ _ _ _ _ _ _ _).trans hDa_sub
    have hDb_col : ∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → Db.framing p = (S.C x₀).disc.framing p :=
      fun p hp => (collarShearDisc_framing_eq_of_norm_ge _ _ _ _ _ _ _ _ _ hp).trans (hDa_col p hp)
    have hDb_bij := collarShearDisc_bijective_fderiv Da hrb0 hrblt hR_le1 φb hφb_cd hφb_supp hφb_bd hDa_bij
    have hDb_selfTr : ∀ u v : ClosedD2, u ≠ v → Db.core u = Db.core v →
        manifoldTransverseSign4D P.orient (discCoreMap4D Db) (discCoreMap4D Db) u.1 v.1 ≠ 0 := by
      intro u v huv hEq
      let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Db.core p.1 = Db.core p.2} := ⟨(u, v), huv, hEq⟩
      have h := heb_self (eb_self.symm q); rw [Equiv.apply_symm_apply] at h
      rw [h]; exact hDa_selfTr _ _ (eb_self.symm q).2.1 (eb_self.symm q).2.2
    -- Step C: Eliminate self-triple points & self-double points landing on `EPrev`
    obtain ⟨Dc, _, _, _, _, _, hDc_sub_b, hDc_col_b, hDc_bij, _, _, hDc_cl, hDc_Z,
        ⟨ec_self, hec_self⟩, _, hEc_stab, hDc_no3, _, hDc_noE⟩ :=
      swarmV5M2_disc_eliminate_bad_self_dp_fixCompact P.orient (K_S := (∅ : Set M)) (mS := 0) Fin.elim0
        EPrev hZ_fin Db hR_pos hR_le1 isClosed_empty (fun j => j.elim0) hDb_bij
        hDb_selfC hDb_EC hCl_closed hDb_cl hE_bdy_in_Cl hDb_Z hDb_selfTr (fun j => j.elim0) hDb_Etr
    have hDc_sub : Set.range Dc.framing ⊆ Set.range (s2bInitCap sep x₀).disc.framing :=
      hDc_sub_b.trans hDb_sub
    have hDc_col : ∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → Dc.framing p = (S.C x₀).disc.framing p :=
      fun p hp => (hDc_col_b p hp).trans (hDb_col p hp)
    have hDc_selfTr : ∀ u v : ClosedD2, u ≠ v → Dc.core u = Dc.core v →
        manifoldTransverseSign4D P.orient (discCoreMap4D Dc) (discCoreMap4D Dc) u.1 v.1 ≠ 0 := by
      intro u v huv hEq
      let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Dc.core p.1 = Dc.core p.2} := ⟨(u, v), huv, hEq⟩
      have h := hec_self (ec_self.symm q); rw [Equiv.apply_symm_apply] at h
      rw [h]; exact hDb_selfTr _ _ (ec_self.symm q).2.1 (ec_self.symm q).2.2
    have hDc_Etr : ∀ (i : Fin Np) (u v : ClosedD2), Dc.core u = (EPrev i).core v →
        manifoldTransverseSign4D P.orient (discCoreMap4D Dc) (discCoreMap4D (EPrev i)) u.1 v.1 ≠ 0 := by
      intro i u v hEq
      obtain ⟨ec_E, hec_E⟩ := hEc_stab i
      let q : {p : ClosedD2 × ClosedD2 | Dc.core p.1 = (EPrev i).core p.2} := ⟨(u, v), hEq⟩
      have h := hec_E (ec_E.symm q); rw [Equiv.apply_symm_apply] at h
      rw [h]; exact hDb_Etr i _ _ (ec_E.symm q).2
    -- Upgrade `Dc` to `SmoothCap4D` preserving `.core` and `discCoreMap4D` identically
    have hDc_core_bdy : ∀ u : ClosedD2, ‖(u : Euc 2)‖ < 1 →
        Dc.core u ∉ Set.range (s2bBranchBdy S1 sep.toExtra05.hG_eq x₀).map := by
      intro u hu hb
      by_cases hlt : ‖(u : Euc 2)‖ < R
      · exact hDc_cl u hlt id (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨x₀.1, hBdy_sub_S1 x₀ hb⟩))))
      · have h1 : Dc.core u = (S.C x₀).disc.core u :=
          hDc_col (u, ⟨0, mem_closedBall_self zero_le_one⟩) (le_of_not_gt hlt)
        rw [h1] at hb
        exact S.open_S1 x₀ u (mem_ball_zero_iff.mpr hu) (mem_iUnion.mpr ⟨x₀.1, hBdy_sub_S1 x₀ hb⟩)
    obtain ⟨C_new, hCn_core, hCn_map, hCn_sub_c, hCn_col_c⟩ :=
      s2b_mkSmoothCap_of_collar (S.C x₀) Dc hDc_bij hR_pos hR_lt1 hDc_col hDc_core_bdy
    have hCn_sub : Set.range C_new.disc.framing ⊆ Set.range (s2bInitCap sep x₀).disc.framing :=
      hCn_sub_c.trans hDc_sub
    have hCn_col : ∀ p : StandardHandle, (1 + R) / 2 ≤ ‖(p.1 : Euc 2)‖ →
        C_new.disc.framing p = (s2bInitCap sep x₀).disc.framing p := fun p hp =>
      (hCn_col_c p hp).trans (S.collar x₀ p ((le_max_right R_hit (S.r_col x₀)).trans (by linarith)))
    -- Helper: `C_new.disc.core` clears `Z_S1`, `f3s2ExtAndExactObstacle`, `Z_M1`, `Z_bp`
    have hCn_open_S1 : ∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 → C_new.disc.core u ∉ Z_S1 := by
      intro u hu; rw [hCn_core]
      by_cases hlt : ‖(u : Euc 2)‖ < R
      · exact fun h => hDc_cl u hlt id (Or.inl (Or.inl (Or.inl h)))
      · rw [show Dc.core u = (S.C x₀).disc.core u from
          hDc_col (u, ⟨0, mem_closedBall_self zero_le_one⟩) (le_of_not_gt hlt)]
        exact S.open_S1 x₀ u hu
    have hCn_core_ext : Disjoint (Set.range C_new.disc.core) (f3s2ExtAndExactObstacle S1 x₀.1) := by
      rw [hCn_core, Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hmem
      by_cases hlt : ‖(u : Euc 2)‖ < R
      · exact hDc_cl u hlt id (Or.inl (Or.inl (Or.inr hmem)))
      · rw [show Dc.core u = (S.C x₀).disc.core u from
          hDc_col (u, ⟨0, mem_closedBall_self zero_le_one⟩) (le_of_not_gt hlt)] at hmem
        exact Set.disjoint_left.mp (S.core_ext x₀) ⟨u, rfl⟩ hmem
    have hCn_core_M1 : Disjoint (Set.range C_new.disc.core) Z_M1 := by
      rw [hCn_core, Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hmem
      by_cases hlt : ‖(u : Euc 2)‖ < R
      · exact hDc_cl u hlt id (Or.inl (Or.inr hmem))
      · rw [show Dc.core u = (S.C x₀).disc.core u from
          hDc_col (u, ⟨0, mem_closedBall_self zero_le_one⟩) (le_of_not_gt hlt)] at hmem
        exact Set.disjoint_left.mp (S.core_M1 x₀) ⟨u, rfl⟩ hmem
    have hCn_open_bp : ∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 → C_new.disc.core u ∉ Z_bp := by
      intro u hu; rw [hCn_core]
      by_cases hlt : ‖(u : Euc 2)‖ < R
      · exact fun h => hDc_cl u hlt id (Or.inr h)
      · rw [show Dc.core u = (S.C x₀).disc.core u from
          hDc_col (u, ⟨0, mem_closedBall_self zero_le_one⟩) (le_of_not_gt hlt)]
        exact S.open_bp x₀ u hu
    -- Update ONLY index `x₀`
    let C' : ∀ x : Idx, SmoothCap4D (s2bBranchBdy S1 sep.toExtra05.hG_eq x) :=
      fun x => if h : x = x₀ then h ▸ C_new else S.C x
    let r_col' : Idx → ℝ := fun x => if x = x₀ then (1 + R) / 2 else S.r_col x
    have hC'_eq : C' x₀ = C_new := by simp [C']
    have hC'_ne : ∀ {x}, x ≠ x₀ → C' x = S.C x := fun {x} hne => by simp [C', hne]
    have hNear_of_hit : ∀ {y : Idx} {u v : ClosedD2}, enum y < n →
        Dc.core u = (S.C y).disc.core v → y ∈ NearPrev := fun {y u v} hy hEq =>
      ⟨hy, Dc.core u, S.sub y ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), hEq.symm⟩,
        hDc_sub ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩⟩
    have hEPrev_val : ∀ {y : Idx} (hy : y ∈ NearPrev),
        (EPrev (ePrev.symm ⟨y, hy⟩)).core = (S.C y).disc.core ∧
        discCoreMap4D (EPrev (ePrev.symm ⟨y, hy⟩)) = discCoreMap4D (S.C y).disc := by
      intro y hy
      have hval : (ePrev (ePrev.symm ⟨y, hy⟩)).1 = y :=
        congrArg Subtype.val (ePrev.apply_symm_apply ⟨y, hy⟩)
      exact ⟨hSC_core_eq hval, hSC_map_eq hval⟩
    refine ⟨{
      C := C'
      r_col := r_col'
      hr_col := fun x => by
        by_cases h : x = x₀
        · subst h; simp only [r_col', ↓reduceIte]; constructor <;> linarith
        · simp only [r_col', h, ↓reduceIte]; exact S.hr_col x
      sub := fun x => by
        by_cases h : x = x₀
        · subst h; rw [hC'_eq]; exact hCn_sub
        · rw [hC'_ne h]; exact S.sub x
      collar := fun x p hp => by
        by_cases h : x = x₀
        · subst h; rw [hC'_eq]; exact hCn_col p (by simpa [r_col'] using hp)
        · rw [hC'_ne h]; exact S.collar x p (by simpa [r_col', h] using hp)
      open_S1 := fun x => by
        by_cases h : x = x₀
        · subst h; rw [hC'_eq]; exact hCn_open_S1
        · rw [hC'_ne h]; exact S.open_S1 x
      core_ext := fun x => by
        by_cases h : x = x₀
        · subst h; rw [hC'_eq]; exact hCn_core_ext
        · rw [hC'_ne h]; exact S.core_ext x
      core_M1 := fun x => by
        by_cases h : x = x₀
        · subst h; rw [hC'_eq]; exact hCn_core_M1
        · rw [hC'_ne h]; exact S.core_M1 x
      open_bp := fun x => by
        by_cases h : x = x₀
        · subst h; rw [hC'_eq]; exact hCn_open_bp
        · rw [hC'_ne h]; exact S.open_bp x
      self_tr := fun x hx => by
        by_cases h : x = x₀
        · subst h; rw [hC'_eq, hCn_core, hCn_map]; exact hDc_selfTr
        · rw [hC'_ne h]
          exact S.self_tr x (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hx) fun he => h (henum_inj (he.trans hx₀.symm)))
      pair_tr := fun x y hx hy hxy u v hEq => by
        by_cases hx0 : x = x₀
        · subst hx0
          have hy_lt : enum y < n :=
            Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hy) fun he => hxy (henum_inj (hx₀.trans he.symm))
          rw [hC'_eq, hC'_ne (Ne.symm hxy), hCn_core] at hEq
          rw [hC'_eq, hC'_ne (Ne.symm hxy), hCn_map]
          have hyN : y ∈ NearPrev := hNear_of_hit hy_lt hEq
          have htr := hDc_Etr (ePrev.symm ⟨y, hyN⟩) u v (by rw [(hEPrev_val hyN).1]; exact hEq)
          rwa [(hEPrev_val hyN).2] at htr
        · by_cases hy0 : y = x₀
          · subst hy0
            have hx_lt : enum x < n :=
              Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hx) fun he => hx0 (henum_inj (he.trans hx₀.symm))
            rw [hC'_eq, hC'_ne hx0, hCn_core] at hEq
            rw [hC'_eq, hC'_ne hx0, hCn_map]
            have hxN : x ∈ NearPrev := hNear_of_hit hx_lt hEq.symm
            have htr := hDc_Etr (ePrev.symm ⟨x, hxN⟩) v u (by rw [(hEPrev_val hxN).1]; exact hEq.symm)
            rw [(hEPrev_val hxN).2] at htr
            intro h0
            have hEq_map : discCoreMap4D (S.C x).disc u.1 = discCoreMap4D Dc v.1 := by
              rw [show discCoreMap4D (S.C x).disc u.1 = (S.C x).disc.core u from
                    (S.C x).disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩),
                  show discCoreMap4D Dc v.1 = Dc.core v from
                    Dc.extMap_eq (v, ⟨0, mem_closedBall_self zero_le_one⟩)]
              exact hEq
            have hsym := manifoldTransverseSign4D_swap P.orient hEq_map
            rw [h0] at hsym; exact htr hsym
          · rw [hC'_ne hx0, hC'_ne hy0] at hEq ⊢
            exact S.pair_tr x y
              (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hx) fun he => hx0 (henum_inj (he.trans hx₀.symm)))
              (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hy) fun he => hy0 (henum_inj (he.trans hx₀.symm)))
              hxy u v hEq
      no_triple := fun x₁ x₂ x₃ h1 h2 h3 u₁ u₂ u₃ h12 h13 h23 hEq12 hEq13 => by
        -- Symmetry helper: if `x₀` appears at least once, dispatch by multiplicity
        have hlt_of_ne : ∀ {x}, enum x < n + 1 → x ≠ x₀ → enum x < n := fun {x} hx hne =>
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hx) fun he => hne (henum_inj (he.trans hx₀.symm))
        by_cases e1 : x₁ = x₀ <;> by_cases e2 : x₂ = x₀ <;> by_cases e3 : x₃ = x₀
        · -- All three equal `x₀`: self-triple point of `Dc`
          subst e1; subst e2; subst e3
          simp only [hC'_eq, hCn_core] at hEq12 hEq13
          exact hDc_no3 u₁ u₂ u₃ (fun h => h12 (by rw [h])) (fun h => h13 (by rw [h]))
            (fun h => h23 (by rw [h])) hEq12 hEq13
        · -- `x₁ = x₂ = x₀ ≠ x₃`: self-double point of `Dc` hitting `S.C x₃`
          subst e1; subst e2
          simp only [hC'_eq, hC'_ne e3, hCn_core] at hEq12 hEq13
          have hN3 : x₃ ∈ NearPrev := hNear_of_hit (hlt_of_ne h3 e3) hEq13
          exact hDc_noE (ePrev.symm ⟨x₃, hN3⟩) u₁ u₂ u₃ (fun h => h12 (by rw [h])) hEq12
            (by rw [(hEPrev_val hN3).1]; exact hEq13)
        · -- `x₁ = x₃ = x₀ ≠ x₂`: self-double point of `Dc` hitting `S.C x₂`
          subst e1; subst e3
          simp only [hC'_eq, hC'_ne e2, hCn_core] at hEq12 hEq13
          have hN2 : x₂ ∈ NearPrev := hNear_of_hit (hlt_of_ne h2 e2) hEq12
          exact hDc_noE (ePrev.symm ⟨x₂, hN2⟩) u₁ u₃ u₂ (fun h => h13 (by rw [h])) hEq13
            (by rw [(hEPrev_val hN2).1]; exact hEq12)
        · -- `x₁ = x₀`, `x₂, x₃ ≠ x₀`: `Dc` hits a double point of `{S.C y}_{< n}` (`Z_avoid`)
          subst e1
          simp only [hC'_eq, hC'_ne e2, hC'_ne e3, hCn_core] at hEq12 hEq13
          have hN2 : x₂ ∈ NearPrev := hNear_of_hit (hlt_of_ne h2 e2) hEq12
          have hN3 : x₃ ∈ NearPrev := hNear_of_hit (hlt_of_ne h3 e3) hEq13
          have h23_eq : (S.C x₂).disc.core u₂ = (S.C x₃).disc.core u₃ := hEq12.symm.trans hEq13
          have hinZ : Dc.core u₁ ∈ Z_avoid := by
            by_cases hx23 : x₂ = x₃
            · subst hx23
              have hu23 : u₂ ≠ u₃ := fun h => h23 (by rw [h])
              exact Or.inl (mem_iUnion₂.mpr ⟨x₂, hN2, (u₂, u₃), ⟨hu23, h23_eq⟩, hEq12.symm⟩)
            · exact Or.inr (mem_iUnion₂.mpr ⟨x₂, hN2, mem_iUnion₂.mpr ⟨x₃, hN3, by
                simp only [hx23, ↓reduceIte]; exact ⟨(u₂, u₃), h23_eq, hEq12.symm⟩⟩⟩)
          exact Set.disjoint_left.mp hDc_Z ⟨u₁, rfl⟩ hinZ
        · -- `x₂ = x₃ = x₀ ≠ x₁`: self-double point of `Dc` hitting `S.C x₁`
          subst e2; subst e3
          simp only [hC'_eq, hC'_ne e1, hCn_core] at hEq12 hEq13
          have hN1 : x₁ ∈ NearPrev := hNear_of_hit (hlt_of_ne h1 e1) hEq12.symm
          exact hDc_noE (ePrev.symm ⟨x₁, hN1⟩) u₂ u₃ u₁ (fun h => h23 (by rw [h]))
            (hEq12.symm.trans hEq13) (by rw [(hEPrev_val hN1).1]; exact hEq12.symm)
        · -- `x₂ = x₀`, `x₁, x₃ ≠ x₀`: `Dc` hits `Z_avoid`
          subst e2
          simp only [hC'_eq, hC'_ne e1, hC'_ne e3, hCn_core] at hEq12 hEq13
          have hN1 : x₁ ∈ NearPrev := hNear_of_hit (hlt_of_ne h1 e1) hEq12.symm
          have hN3 : x₃ ∈ NearPrev := hNear_of_hit (hlt_of_ne h3 e3) (hEq12.symm.trans hEq13)
          have hinZ : Dc.core u₂ ∈ Z_avoid := by
            by_cases hx13 : x₁ = x₃
            · subst hx13
              have hu13 : u₁ ≠ u₃ := fun h => h13 (by rw [h])
              exact Or.inl (mem_iUnion₂.mpr ⟨x₁, hN1, (u₁, u₃), ⟨hu13, hEq13⟩, hEq12⟩)
            · exact Or.inr (mem_iUnion₂.mpr ⟨x₁, hN1, mem_iUnion₂.mpr ⟨x₃, hN3, by
                simp only [hx13, ↓reduceIte]; exact ⟨(u₁, u₃), hEq13, hEq12⟩⟩⟩)
          exact Set.disjoint_left.mp hDc_Z ⟨u₂, rfl⟩ hinZ
        · -- `x₃ = x₀`, `x₁, x₂ ≠ x₀`: `Dc` hits `Z_avoid`
          subst e3
          simp only [hC'_eq, hC'_ne e1, hC'_ne e2, hCn_core] at hEq12 hEq13
          have hN1 : x₁ ∈ NearPrev := hNear_of_hit (hlt_of_ne h1 e1) hEq13.symm
          have hN2 : x₂ ∈ NearPrev := hNear_of_hit (hlt_of_ne h2 e2) (hEq13.symm.trans hEq12)
          have hinZ : Dc.core u₃ ∈ Z_avoid := by
            by_cases hx12 : x₁ = x₂
            · subst hx12
              have hu12 : u₁ ≠ u₂ := fun h => h12 (by rw [h])
              exact Or.inl (mem_iUnion₂.mpr ⟨x₁, hN1, (u₁, u₂), ⟨hu12, hEq12⟩, hEq13⟩)
            · exact Or.inr (mem_iUnion₂.mpr ⟨x₁, hN1, mem_iUnion₂.mpr ⟨x₂, hN2, by
                simp only [hx12, ↓reduceIte]; exact ⟨(u₁, u₂), hEq12, hEq13⟩⟩⟩)
          exact Set.disjoint_left.mp hDc_Z ⟨u₃, rfl⟩ hinZ
        · -- None equal `x₀`: delegate to `S.no_triple`
          simp only [hC'_ne e1, hC'_ne e2, hC'_ne e3] at hEq12 hEq13
          exact S.no_triple x₁ x₂ x₃ (hlt_of_ne h1 e1) (hlt_of_ne h2 e2) (hlt_of_ne h3 e3)
            u₁ u₂ u₃ h12 h13 h23 hEq12 hEq13 },
      fun x hne => by
        have hxne : x ≠ x₀ := fun h => hne (h ▸ hx₀)
        exact ⟨hC'_ne hxne, by simp [r_col', hxne]⟩⟩
  -- Build the sequence `seq : ∀ n, S2BSweepState ... n` by recursion on `n`
  let seq : ∀ n : ℕ, S2BSweepState sep enum Z_S1 Z_M1 Z_bp n :=
    Nat.rec S₀ fun n Sn => (hStep n Sn).choose
  have hSeq_fix : ∀ (n : ℕ) (x : Idx), enum x ≠ n →
      (seq (n + 1)).C x = (seq n).C x ∧ (seq (n + 1)).r_col x = (seq n).r_col x :=
    fun n x hx => (hStep n (seq n)).choose_spec x hx
  have hSeq_stable : ∀ (m n : ℕ) (x : Idx), enum x < m → m ≤ n →
      (seq n).C x = (seq m).C x ∧ (seq n).r_col x = (seq m).r_col x := by
    intro m n x hxm hmn
    induction hmn with
    | refl => exact ⟨rfl, rfl⟩
    | @step k hmk ih =>
      have hne : enum x ≠ k := ne_of_lt (lt_of_lt_of_le hxm hmk)
      exact ⟨(hSeq_fix k x hne).1.trans ih.1, (hSeq_fix k x hne).2.trans ih.2⟩
  -- Limit family `C_lim x := (seq (enum x + 1)).C x`
  let C_lim : ∀ x : Idx, SmoothCap4D (s2bBranchBdy S1 sep.toExtra05.hG_eq x) :=
    fun x => (seq (enum x + 1)).C x
  let r_lim : Idx → ℝ := fun x => (seq (enum x + 1)).r_col x
  have hClim_at : ∀ {n : ℕ} (x : Idx), enum x < n →
      (seq n).C x = C_lim x ∧ (seq n).r_col x = r_lim x := fun {n} x hxn =>
    hSeq_stable (enum x + 1) n x (Nat.lt_succ_self _) hxn
  have hOpen_S1 : ∀ x (u : ClosedD2), (u : Euc 2) ∈ OpenD2 → (C_lim x).disc.core u ∉ Z_S1 :=
    fun x => (seq (enum x + 1)).open_S1 x
  have hHit_lt1_self : ∀ x (u v : ClosedD2), u ≠ v → (C_lim x).disc.core u = (C_lim x).disc.core v →
      ‖(u : Euc 2)‖ < 1 ∧ ‖(v : Euc 2)‖ < 1 := by
    intro x u v huv hEq
    have h1 : ‖u.1‖ < 1 := by
      by_contra hge
      have hu1 : ‖u.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hge)
      let au : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      have hbu := (C_lim x).disc.agrees_boundary au
      by_cases hv1 : ‖v.1‖ = 1
      · let av : attachingRegion := ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩
        exact huv (congrArg (fun a : attachingRegion => a.1.1)
          ((s2bBranchBdy S1 sep.toExtra05.hG_eq x).isEmbedding.injective
            (hbu.symm.trans (hEq.trans ((C_lim x).disc.agrees_boundary av)))))
      · exact hOpen_S1 x v (mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp v.2) hv1))
          (hEq ▸ hbu ▸ mem_iUnion.mpr ⟨x.1, hBdy_sub_S1 x ⟨au, rfl⟩⟩)
    have h2 : ‖v.1‖ < 1 := by
      by_contra hge
      have hv1 : ‖v.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp v.2) (not_lt.mp hge)
      let av : attachingRegion := ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩
      exact hOpen_S1 x u (mem_ball_zero_iff.mpr h1)
        (hEq.symm ▸ (C_lim x).disc.agrees_boundary av ▸ mem_iUnion.mpr ⟨x.1, hBdy_sub_S1 x ⟨av, rfl⟩⟩)
    exact ⟨h1, h2⟩
  have hHit_lt1_pair : ∀ x y (u v : ClosedD2), x ≠ y → (C_lim x).disc.core u = (C_lim y).disc.core v →
      ‖(u : Euc 2)‖ < 1 ∧ ‖(v : Euc 2)‖ < 1 := by
    intro x y u v hxy hEq
    have h1 : ‖u.1‖ < 1 := by
      by_contra hge
      have hu1 : ‖u.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hge)
      let au : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      have hbu := (C_lim x).disc.agrees_boundary au
      by_cases hv1 : ‖v.1‖ = 1
      · let av : attachingRegion := ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩
        exact Set.disjoint_left.mp (hBdy_pw hxy) ⟨au, rfl⟩
          ⟨av, ((C_lim y).disc.agrees_boundary av).symm.trans (hEq.symm.trans hbu)⟩
      · exact hOpen_S1 y v (mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp v.2) hv1))
          (hEq ▸ hbu ▸ mem_iUnion.mpr ⟨x.1, hBdy_sub_S1 x ⟨au, rfl⟩⟩)
    have h2 : ‖v.1‖ < 1 := by
      by_contra hge
      have hv1 : ‖v.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp v.2) (not_lt.mp hge)
      let av : attachingRegion := ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩
      exact hOpen_S1 x u (mem_ball_zero_iff.mpr h1)
        (hEq.symm ▸ (C_lim y).disc.agrees_boundary av ▸ mem_iUnion.mpr ⟨y.1, hBdy_sub_S1 y ⟨av, rfl⟩⟩)
    exact ⟨h1, h2⟩
  have hSelf_tr : ∀ x (u v : ClosedD2), u ≠ v → (C_lim x).disc.core u = (C_lim x).disc.core v →
      ‖(u : Euc 2)‖ < 1 ∧ ‖(v : Euc 2)‖ < 1 ∧
      manifoldTransverseSign4D P.orient (discCoreMap4D (C_lim x).disc) (discCoreMap4D (C_lim x).disc) u.1 v.1 ≠ 0 :=
    fun x u v huv hEq =>
      ⟨(hHit_lt1_self x u v huv hEq).1, (hHit_lt1_self x u v huv hEq).2,
        (seq (enum x + 1)).self_tr x (Nat.lt_succ_self _) u v huv hEq⟩
  have hPair_tr : ∀ x y (u v : ClosedD2), x ≠ y → (C_lim x).disc.core u = (C_lim y).disc.core v →
      ‖(u : Euc 2)‖ < 1 ∧ ‖(v : Euc 2)‖ < 1 ∧
      manifoldTransverseSign4D P.orient (discCoreMap4D (C_lim x).disc) (discCoreMap4D (C_lim y).disc) u.1 v.1 ≠ 0 := by
    intro x y u v hxy hEq
    let N := max (enum x) (enum y) + 1
    have hxN : enum x < N := Nat.lt_succ_of_le (le_max_left _ _)
    have hyN : enum y < N := Nat.lt_succ_of_le (le_max_right _ _)
    have htr := (seq N).pair_tr x y hxN hyN hxy u v
      (by rw [(hClim_at x hxN).1, (hClim_at y hyN).1]; exact hEq)
    rw [(hClim_at x hxN).1, (hClim_at y hyN).1] at htr
    exact ⟨(hHit_lt1_pair x y u v hxy hEq).1, (hHit_lt1_pair x y u v hxy hEq).2, htr⟩
  exact ⟨{
    C := C_lim
    r_col := r_lim
    hr_col := fun x => (seq (enum x + 1)).hr_col x
    hC_sub := fun x => (seq (enum x + 1)).sub x
    hC_collar := fun x => (seq (enum x + 1)).collar x
    hC_small := fun x => (hInit_small x).mono ((seq (enum x + 1)).sub x)
    hC_open_disj_S1 := fun x l => Set.disjoint_left.mpr (by
      rintro _ ⟨u, hu, rfl⟩ hl; exact hOpen_S1 x u hu (mem_iUnion.mpr ⟨l, hl⟩))
    hC_core_disj_ext := fun x => (seq (enum x + 1)).core_ext x
    hC_core_disj_M1 := fun x m =>
      (seq (enum x + 1)).core_M1 x |>.mono_right (subset_iUnion (fun m' =>
        Set.range (sep.toExtra05.M_A1 m').disc.core ∪
          SwarmV5.swarmRound2ExactDualCore Qv m' (sep.toExtra05.M_B1 m')) m)
    hC_open_disj_bodyPunc := fun x m => Set.disjoint_left.mpr (by
      rintro _ ⟨u, hu, rfl⟩ hm
      exact (seq (enum x + 1)).open_bp x u hu (Or.inr (mem_iUnion.mpr ⟨m, hm⟩)))
    hC_self_tr := hSelf_tr
    hC_pair_tr := hPair_tr
    hC_no_triple := fun x₁ x₂ x₃ u₁ u₂ u₃ h12 h13 h23 hEq12 hEq13 => by
      let N := max (enum x₁) (max (enum x₂) (enum x₃)) + 1
      have h1 : enum x₁ < N := Nat.lt_succ_of_le (le_max_left _ _)
      have h2 : enum x₂ < N := Nat.lt_succ_of_le ((le_max_left _ _).trans (le_max_right _ _))
      have h3 : enum x₃ < N := Nat.lt_succ_of_le ((le_max_right _ _).trans (le_max_right _ _))
      exact (seq N).no_triple x₁ x₂ x₃ h1 h2 h3 u₁ u₂ u₃ h12 h13 h23
        (by rw [(hClim_at x₁ h1).1, (hClim_at x₂ h2).1]; exact hEq12)
        (by rw [(hClim_at x₁ h1).1, (hClim_at x₃ h3).1]; exact hEq13)
    hC_hits_fin := fun x => by
      let NearX : Set Idx := {y : Idx |
        (Set.range (s2bInitCap sep y).disc.framing ∩ Set.range (s2bInitCap sep x).disc.framing).Nonempty}
      have hNX_fin : NearX.Finite :=
        s2b_lf_finite_inter_compact hInit_lf (isCompact_range (s2bInitCap sep x).disc.framing.continuous)
      have hSub : {p : ClosedD2 × (Idx × ClosedD2) | (x, p.1) ≠ p.2 ∧ (C_lim x).disc.core p.1 = (C_lim p.2.1).disc.core p.2.2} ⊆
          ⋃ y ∈ NearX, (fun q : ClosedD2 × ClosedD2 => (q.1, (y, q.2))) ''
            (if y = x then {q : ClosedD2 × ClosedD2 | q.1 ≠ q.2 ∧ (C_lim x).disc.core q.1 = (C_lim x).disc.core q.2}
             else {q : ClosedD2 × ClosedD2 | (C_lim x).disc.core q.1 = (C_lim y).disc.core q.2}) := by
        rintro ⟨u, y, v⟩ ⟨hne, hEq⟩
        have hyN : y ∈ NearX := ⟨(C_lim x).disc.core u,
          (seq (enum y + 1)).sub y ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), hEq.symm⟩,
          (seq (enum x + 1)).sub x ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩⟩
        refine mem_iUnion₂.mpr ⟨y, hyN, (u, v), ?_, rfl⟩
        split_ifs with hyx
        · subst hyx; exact ⟨fun h => hne (by rw [h]), hEq⟩
        · exact hEq
      refine (hNX_fin.biUnion fun y _ => ?_).subset hSub
      split_ifs with hyx
      · subst y
        exact ((swarmV5M2_collar_stability_self P.orient (C_lim x).disc (C_lim x).bij_fderiv
          (hHit_lt1_self x) (fun u v huv hEq => (hSelf_tr x u v huv hEq).2.2)).1).image _
      · exact ((swarmV5M2_collar_stability_disc P.orient (C_lim x).disc (C_lim x).bij_fderiv (C_lim y).disc
          (fun u v hEq => hHit_lt1_pair x y u v (Ne.symm hyx) hEq)
          (fun u v hEq => (hPair_tr x y u v (Ne.symm hyx) hEq).2.2)).1).image _ }⟩

/-- Native specialization of `s2b_exists_generic_parCapsGen` at `stage4TwoRoundEta_v4`. -/
theorem s2b_exists_generic_parCaps
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (oc : F3S2ExtraFullOutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : S2BRound1SeparatedCaps η_fill Qv hLift oc S1) :
    Nonempty (S2BGenericParCaps oc S1 sep) :=
  s2b_exists_generic_parCapsGen oc S1 sep

end S2BGenericSweep

#print axioms s2b_exists_generic_parCapsGen
#print axioms s2b_exists_generic_parCaps

end Poincare4DModern.Core
