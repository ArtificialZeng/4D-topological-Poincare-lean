import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_01_TargetAndUncondExport4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_02B_BaseM1WithOwnBody4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Unconditional Full Clean `Extra` Bundle (`SwarmP1AStage3ExtraFull`)
(`BKKPR15_16Stage4_SwarmP1AExtra_02_FullCleanExtra4D`)

Implements Claude Lead Msg 09 §2.2 & Msg 10 §3.8 without creating any `v7` interface version and
without editing `SwarmP1AExtra_01_TargetAndUncondExport4D.lean` or any frozen Frontier #2 file.

## Documented `SwarmP1AStage3ExtraFull` Fields (Obstruction Killed + Unconditional Frontier #2 Proof)
1. **`capA_matches_model_collar`**:
   - *Obstruction killed*: Obstruction 7B (`SwarmV5Geom.v5geom_obstruction7B_manifold_breaks_pairing`,
     Claude PASS `49,857`, missing `capA` model-collar match for outward re-bending).
   - *Unconditional proof*: `Caps.capA_outer_eq` + `m2.S3'.pkg.lift_eq_canonical` inside
     `swarmP1AExtra_exists_v5_and_extraFull`.
2. **`cap_inner_disj_own_body`**:
   - *Obstruction killed*: Obstruction 7B (`49,857`, arbitrary inner-half cap entering own Clifford
     body thickening `cliffRho = cliffR0 / 2` and creating an unpaired intersection under radial push-out).
   - *Unconditional proof*: `swarmP1AExtra_exists_finalBase_m1_extra_with_ownBody` (via normal-bundle
     thinning of `F'` in `02A` + `T.imgBall_sub_F` + `T.g_clear_disj_charts` + model norm bounds)
     combined with M3 piping clearances `(S.caps k b).imgBall_avoid_bodyPunc h k` (`04B2` L210) and
     `swarmV5FinalM3_sym_avoid_orig_body_punc` on `inner_sub` + `outer_eq`.
3. **`cornerChart_imgBall_pairwise_disjoint`**:
   - *Obstruction killed*: Conditional Obstruction 8 (`SwarmV5Close.v5c_round2ExactCoreUpdate_isEmpty_of_linking_slabs`,
     Claude PASS `53,768`; 3-chart `03C2` `54,005`), whose realization requires overlapping corner charts.
   - *Unconditional proof*: `m2.S3'.pkg.CC.pairwise_disjoint`.
4. **`cornerChart_lf`**:
   - *Obstruction killed*: Enables finite chart-hit enumeration for simultaneous 5-face cup retraction
     of continuous Stage-2 filling discs off every `Slab(k)` (`SwarmP1AV6Attack` Msg 09 §2.3 resolution).
   - *Unconditional proof*: `m2.S3'.pkg.CC.locally_finite`.
5. **`cap_outer_meridian_disj`**:
   - *Obstruction killed*: Conditional Obstruction 8 on BOTH `basisA` and `basisB` including diagonal
     `m = k₁/k₂` (`v6attack_obstruction8_basisA/B_impossible`, `54,031`/`54,035`), and clears
     `whitneySegLoop` off every `Slab(k)`.
   - *Unconditional proof*: `Caps.added_outer_meridian` + `Caps.cap_cases` + `m2.S3'.pkg.CC.pairwise_disjoint`
     + `meridianA/B_framing_injective` + `meridians_disjoint`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section ExtraFullDefinition

/-- Full decoupled Frontier #3 `Extra` predicate bundle on `(Qv, hLift)` (5 documented fields;
zero `v7` interface churn; strictly extends Claude-gated `SwarmP1AStage3ExtraCore`). -/
structure SwarmP1AStage3ExtraFull
    (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (Qv : P1APreparedStage3Output_v5 η_fill P)
    (_hLift : SwarmCliffordModelLiftEq_v5 Qv) : Prop where
  /-- Kills Obstruction 7B (`49,857`): `capA` matches the canonical shifted Clifford model on `{1/2 ≤ ‖p.1‖}`. -/
  capA_matches_model_collar :
    ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      preparedCapFraming (Qv.Q.transverseSurface k)
        (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)) p =
      (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianA.framing p)
  /-- Kills Obstruction 7B (`49,857`): both A and B inner halves `{‖p.1‖ ≤ 1/2}` avoid own body thickening. -/
  cap_inner_disj_own_body :
    ∀ (k : Qv.Q.S.κ) (j : PreparedCapIndex (Qv.Q.transverseSurface k)),
      Disjoint
        (preparedCapFraming (Qv.Q.transverseSurface k) j ''
          {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2})
        (Qv.Q.transverseSurface k).body.thickening
  /-- Kills Obstruction 8 (`53,768` / `03C2` `54,005`): corner chart `imgBall`s are pairwise disjoint. -/
  cornerChart_imgBall_pairwise_disjoint :
    Pairwise (Disjoint on fun k : Qv.Q.S.κ => (Qv.Q.cornerChart k).chart.imgBall)
  /-- Supports simultaneous 5-face cup retraction off `Slab(k)`: corner chart `imgBall`s are locally finite. -/
  cornerChart_lf :
    LocallyFinite (fun k : Qv.Q.S.κ => (Qv.Q.cornerChart k).chart.imgBall)
  /-- Kills Obstruction 8 (`54,031`/`54,035`) & clears `whitneySegLoop` off `Slab(k)`:
  no foreign cap or inner half meets any outer model meridian `{1/2 ≤ ‖q.1‖}`. -/
  cap_outer_meridian_disj :
    ∀ (k l : Qv.Q.S.κ) (b b' : Bool) (p : StandardHandle),
      ((k, b) ≠ (l, b') ∨ ‖(p.1 : Euc 2)‖ < 1 / 2) →
      let j : PreparedCapIndex (Qv.Q.transverseSurface k) :=
        if b then Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)
        else Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)
      (Qv.capSmooth k j).disc.framing p ∉
        (Qv.Q.cornerChart l).chart.scaledEmbed ''
          ((if b' then swarmModelMeridianB.framing else swarmModelMeridianA.framing) ''
            {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖})

/-- Bundled `P1AStage3ExtraPred` alias for `SwarmP1AStage3ExtraFull`. -/
abbrev SwarmP1AStage3ExtraFullPred : P1AStage3ExtraPred :=
  fun η_fill _ _ _ _ _ _ _ _ P Qv hLift => SwarmP1AStage3ExtraFull η_fill P Qv hLift

/-- Projection forgetting the 3 additional fields to recover Claude-gated `SwarmP1AStage3ExtraCore`. -/
lemma SwarmP1AStage3ExtraFull.toExtraCore
    {η_fill : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {Qv : P1APreparedStage3Output_v5 η_fill P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull η_fill P Qv hLift) :
    SwarmP1AStage3ExtraCore η_fill P Qv hLift :=
  ⟨hFull.capA_matches_model_collar, hFull.cornerChart_imgBall_pairwise_disjoint⟩

/-- `capSmooth`-phrased form of `cap_inner_disj_own_body`. -/
lemma SwarmP1AStage3ExtraFull.capSmooth_inner_disj_own_body
    {η_fill : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {Qv : P1APreparedStage3Output_v5 η_fill P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull η_fill P Qv hLift)
    (k : Qv.Q.S.κ) (j : PreparedCapIndex (Qv.Q.transverseSurface k)) :
    Disjoint
      ((Qv.capSmooth k j).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2})
      (Qv.Q.transverseSurface k).body.thickening := by
  rw [Qv.capSmooth_eq k j]; exact hFull.cap_inner_disj_own_body k j

/-- `capSmooth`-phrased form of `capA_matches_model_collar`. -/
lemma SwarmP1AStage3ExtraFull.capSmoothA_matches_model_collar
    {η_fill : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {Qv : P1APreparedStage3Output_v5 η_fill P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull η_fill P Qv hLift)
    (k : Qv.Q.S.κ) (p : StandardHandle) (hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖) :
    (Qv.capSmooth k (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing p =
      (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianA.framing p) := by
  rw [Qv.capSmooth_eq]; exact hFull.capA_matches_model_collar k p hp

end ExtraFullDefinition

section UncondExtraFullExport

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
private lemma extra02_transport_pair_fill_U_reflect
    (orient : SmoothOrientation4D M) (η_fill : ControlRadius) (bodyObs : Set M)
    {K₁ K₂ : Set M} {S₁ S₂ : CInfFramedSphere M K₁}
    {b : FramedDiskBoundary M K₂} {D_U : CInfFramedDisc b}
    (hcore : S₁.core = S₂.core)
    (hcoreAt : ∀ u, swarmV5SphereCoreAt S₁ u = swarmV5SphereCoreAt S₂ u)
    (h : ∃ inv : {p : SphereS2 × ClosedD2 | S₁.core p.1 = D_U.core p.2} →
        {p : SphereS2 × ClosedD2 | S₁.core p.1 = D_U.core p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D orient (swarmV5SphereCoreAt S₁ (inv p).1.1)
          (discCoreMap4D D_U) 0 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D orient (swarmV5SphereCoreAt S₁ p.1.1)
          (discCoreMap4D D_U) 0 p.1.2.1))) ∧
      (∀ p : {p : SphereS2 × ClosedD2 | S₁.core p.1 = D_U.core p.2},
        ∃ (γS : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γS ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧
        γS ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        (∀ t, γS t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then S₁.core (γS (swarmV5FinalBdyParam z))
          else D_U.core (closedD2SegPath p.1.2 (inv p).1.2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) bodyObs ∧ HasControlDiameter r η_fill (Set.range D))) :
    ∃ inv : {p : SphereS2 × ClosedD2 | S₂.core p.1 = D_U.core p.2} →
        {p : SphereS2 × ClosedD2 | S₂.core p.1 = D_U.core p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D orient (swarmV5SphereCoreAt S₂ (inv p).1.1)
          (discCoreMap4D D_U) 0 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D orient (swarmV5SphereCoreAt S₂ p.1.1)
          (discCoreMap4D D_U) 0 p.1.2.1))) ∧
      (∀ p : {p : SphereS2 × ClosedD2 | S₂.core p.1 = D_U.core p.2},
        ∃ (γS : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γS ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧
        γS ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        (∀ t, γS t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then S₂.core (γS (swarmV5FinalBdyParam z))
          else D_U.core (closedD2SegPath p.1.2 (inv p).1.2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) bodyObs ∧ HasControlDiameter r η_fill (Set.range D)) := by
  have hcp : ∀ u, S₁.core u = S₂.core u := fun u => congrArg (fun f : C(SphereS2, M) => f u) hcore
  obtain ⟨inv, hi, hnf, hsgn, hfill⟩ := h
  let to1 : {p : SphereS2 × ClosedD2 | S₂.core p.1 = D_U.core p.2} →
      {p : SphereS2 × ClosedD2 | S₁.core p.1 = D_U.core p.2} :=
    fun p => ⟨p.1, (hcp p.1.1).trans p.2⟩
  let to2 : {p : SphereS2 × ClosedD2 | S₁.core p.1 = D_U.core p.2} →
      {p : SphereS2 × ClosedD2 | S₂.core p.1 = D_U.core p.2} :=
    fun p => ⟨p.1, (hcp p.1.1).symm.trans p.2⟩
  refine ⟨fun p => to2 (inv (to1 p)),
    fun p => Subtype.ext (congrArg (fun q => q.1) (hi (to1 p))),
    fun p hEq => hnf (to1 p) (Subtype.ext (congrArg (fun q => q.1) hEq)),
    fun p => by dsimp only [to1, to2]; rw [← hcoreAt, ← hcoreAt]; exact hsgn (to1 p),
    fun p => by
      obtain ⟨γS, D, h0, h1, hne, hbdy, hobs, hsm⟩ := hfill (to1 p)
      refine ⟨γS, D, h0, h1, hne, fun z => ?_, hobs, hsm⟩
      dsimp only [to1, to2]; rw [hbdy z]; split_ifs with hz
      · exact hcp _
      · rfl⟩

omit [SecondCountableTopology M] in
private lemma extra02_transport_pair_fill_sym_reflect
    (orient : SmoothOrientation4D M) (η_fill : ControlRadius) (bodyObs : Set M)
    {κ : Type*} (k l : κ)
    {K₁ K₂ : Set M} {S₁ S₁' : CInfFramedSphere M K₁} {S₂ S₂' : CInfFramedSphere M K₂}
    (hc1 : S₁.core = S₁'.core) (hc2 : S₂.core = S₂'.core)
    (ha1 : ∀ u, swarmV5SphereCoreAt S₁ u = swarmV5SphereCoreAt S₁' u)
    (ha2 : ∀ u, swarmV5SphereCoreAt S₂ u = swarmV5SphereCoreAt S₂' u)
    (h : ∃ inv : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ S₁.core p.1 = S₂.core p.2} →
        {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ S₁.core p.1 = S₂.core p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D orient (swarmV5SphereCoreAt S₁ (inv p).1.1)
          (swarmV5SphereCoreAt S₂ (inv p).1.2) 0 0) =
        !(decide (0 < manifoldTransverseSign4D orient (swarmV5SphereCoreAt S₁ p.1.1)
          (swarmV5SphereCoreAt S₂ p.1.2) 0 0))) ∧
      (∀ p : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ S₁.core p.1 = S₂.core p.2},
        ∃ (γ1 γ2 : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γ1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧
        γ1 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        γ2 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.2 ∧
        γ2 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.2 ∧
        (∀ t, γ1 t ≠ symHitPole) ∧ (∀ t, γ2 t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then S₁.core (γ1 (swarmV5FinalBdyParam z))
          else S₂.core (γ2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) bodyObs ∧ HasControlDiameter r η_fill (Set.range D))) :
    ∃ inv : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ S₁'.core p.1 = S₂'.core p.2} →
        {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ S₁'.core p.1 = S₂'.core p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D orient (swarmV5SphereCoreAt S₁' (inv p).1.1)
          (swarmV5SphereCoreAt S₂' (inv p).1.2) 0 0) =
        !(decide (0 < manifoldTransverseSign4D orient (swarmV5SphereCoreAt S₁' p.1.1)
          (swarmV5SphereCoreAt S₂' p.1.2) 0 0))) ∧
      (∀ p : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ S₁'.core p.1 = S₂'.core p.2},
        ∃ (γ1 γ2 : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γ1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧
        γ1 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        γ2 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.2 ∧
        γ2 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.2 ∧
        (∀ t, γ1 t ≠ symHitPole) ∧ (∀ t, γ2 t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then S₁'.core (γ1 (swarmV5FinalBdyParam z))
          else S₂'.core (γ2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) bodyObs ∧ HasControlDiameter r η_fill (Set.range D)) := by
  have h1 : ∀ u, S₁.core u = S₁'.core u := fun u => congrArg (fun f : C(SphereS2, M) => f u) hc1
  have h2 : ∀ u, S₂.core u = S₂'.core u := fun u => congrArg (fun f : C(SphereS2, M) => f u) hc2
  obtain ⟨inv, hi, hnf, hsgn, hfill⟩ := h
  let to1 : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ S₁'.core p.1 = S₂'.core p.2} →
      {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ S₁.core p.1 = S₂.core p.2} :=
    fun p => ⟨p.1, p.2.1, ((h1 p.1.1).trans p.2.2).trans (h2 p.1.2).symm⟩
  let to2 : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ S₁.core p.1 = S₂.core p.2} →
      {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ S₁'.core p.1 = S₂'.core p.2} :=
    fun p => ⟨p.1, p.2.1, ((h1 p.1.1).symm.trans p.2.2).trans (h2 p.1.2)⟩
  refine ⟨fun p => to2 (inv (to1 p)),
    fun p => Subtype.ext (congrArg (fun q => q.1) (hi (to1 p))),
    fun p hEq => hnf (to1 p) (Subtype.ext (congrArg (fun q => q.1) hEq)),
    fun p => by dsimp only [to1, to2]; rw [← ha1, ← ha2, ← ha1, ← ha2]; exact hsgn (to1 p),
    fun p => by
      obtain ⟨γ1, γ2, D, h10, h11, h20, h21, hne1, hne2, hbdy, hobs, hsm⟩ := hfill (to1 p)
      refine ⟨γ1, γ2, D, h10, h11, h20, h21, hne1, hne2, fun z => ?_, hobs, hsm⟩
      dsimp only [to1, to2]; rw [hbdy z]; split_ifs with hz
      · exact h1 _
      · exact h2 _⟩

/-- Builds `(m2, rep)` from ANY `(fb, pre, hEx)` by invoking the closed Frontier #2 M2 pipeline. -/
private theorem extra02_exists_m2_repaired_of_base
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    (hEx : SwarmW09CFinalM1Extra fb pre) :
    ∃ (pre' : SwarmV5FinalM1Pre fb) (m2 : SwarmV5FinalM2 fb pre'),
      Nonempty (SwarmV5FinalM2SymFillRepaired fb pre' m2) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  obtain ⟨pre', _, hNP, hM_n', hW_n', hM_r'⟩ := swarmV5FinalM2_reparam_MB_northPoleClear fb pre
    hEx.M_int_avoid_neck0 hEx.W_avoid_neck0
    (fun k l hkl => (hEx.M_par_avoid_foreign_ribBox k l hkl).mono_right
      (Set.image_mono swarmV5FinalM2_symRibBoxes_subset_univBox))
  obtain ⟨ε_A1, hε_A1, hStab_A1⟩ := swarmV5FinalM2_A1_exists_epsMax_stability fb pre'
  obtain ⟨ε_NP, hε_NP, hStab_NP⟩ := swarmW13_part2C_exists_epsMax_for_sym_transverse_and_fill fb pre'
  let ε_max : fb.B.S3.S.κ → ℝ := fun k => min (ε_A1 k) (ε_NP k)
  have hε_max_pos : ∀ k, 0 < ε_max k := fun k => lt_min (hε_A1 k).1 (hε_NP k).1
  obtain ⟨st0⟩ := swarmV5FinalM2_exists_step0CleanW fb pre' hW_n'
  obtain ⟨st1⟩ := swarmV5FinalM2_exists_stage1Push fb pre' st0 hM_n' hW_n' hM_r' ε_max hε_max_pos
  obtain ⟨st2⟩ := swarmV5FinalM2_exists_stage2W fb pre' st1
  have out_A1 := hStab_A1 st1.ε_sym st1.hε_pos
    (fun k => (st1.hε_le_max k).trans (min_le_left _ _)) st1.symFam
  have out_NP := hStab_NP st1.ε_sym st1.hε_pos
    (fun k => (st1.hε_le_max k).trans (min_le_right _ _)) st1.symFam
  have hThin_ex : ∀ k : fb.B.S3.S.κ,
      ∃ S' : SwarmW13SymContractionSphere (pre'.C_par k) (pre'.MA_par k) (pre'.MB_par k)
          (st1.ε_sym k) (pre'.ηM_sym k),
        S'.sphere.core = (st1.symFam.sph k).sphere.core ∧
        (∀ q w, ∃ w', S'.sphere.framing (q, w) = (st1.symFam.sph k).sphere.framing (q, w')) ∧
        Set.range S'.sphere.framing ⊆ Set.range (st1.symFam.sph k).sphere.framing ∧
        Disjoint (Set.range S'.sphere.framing)
          (⋃ l : fb.B.S3.S.κ, if l = k then (∅ : Set M) else Set.range (st2.W' l).core) := fun k => by
    let F : fb.B.S3.S.κ → Set M := fun l => if l = k then ∅ else Set.range (st2.W' l).core
    have hF_lf : LocallyFinite F := st2.hW'_lf.subset fun l => by
      dsimp only [F]; split_ifs
      · exact empty_subset _
      · exact (st2.W' l).range_core_subset
    have hZ_cl : IsClosed (⋃ l, F l) := hF_lf.isClosed_iUnion fun l => by
      dsimp only [F]; split_ifs
      · exact isClosed_empty
      · exact (isCompact_range (st2.W' l).core.continuous).isClosed
    have hZ_disj : Disjoint (Set.range (st1.symFam.sph k).sphere.core) (⋃ l, F l) := by
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hmem
      obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hmem
      dsimp only [F] at hl; split_ifs at hl with hlk
      · exact hl
      · obtain ⟨x, hx⟩ := hl
        exact hlk (st2.hW'_sym_clear l k x u hx.symm).1
    exact swarmV5FinalM2_thin_sym_avoid_closed (pre'.hR_par k) (st1.hε_pos k)
      ((st1.hε_le k).trans (by norm_num)) (pre'.hηM_pos k)
      (fun p hp => pre'.hMA_col k p (by linarith))
      (fun p hp => pre'.hMB_col k p (by linarith))
      (st1.symFam.sph k) hZ_cl hZ_disj
  choose sym' hsym_core hsym_fib hsym_sub hsym_disj using hThin_ex
  have hcoreAt_eq : ∀ k u, swarmV5SphereCoreAt (sym' k).sphere u =
      swarmV5SphereCoreAt (st1.symFam.sph k).sphere u :=
    fun k u => swarmW13_sphereCoreAt_eq_of_core_eq (hsym_core k) u
  have hdp_open : ∀ k (x y : ClosedD2), x ≠ y → (st2.W' k).core x = (st2.W' k).core y →
      (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2 := fun k x y hne hEq => by
    have hc := st2.hW'_self_central k x y hne hEq
    have hlt : fb.B.S3.bandStart k < 1 := (fb.B.S3.bandStart_lt_half k).trans (by norm_num)
    exact ⟨mem_ball_zero_iff.mpr (hc.1.trans hlt), mem_ball_zero_iff.mpr (hc.2.trans hlt)⟩
  let m2 : SwarmV5FinalM2 fb pre' := {
    ε_sym := st1.ε_sym, hε_pos := st1.hε_pos, hε_le := st1.hε_le, hε_le_ηM := st1.hε_le_ηM
    sym := sym'
    sym_framing_sub_env := fun k => (hsym_sub k).trans (st1.symFam.framing_sub_env k)
    sym_avoid_bodyObs := fun k => (st1.symFam.framing_disj_bodyObs k).mono_left (hsym_sub k)
    sym_avoid_collar := fun k l => (st1.symFam.framing_disj_outerCollar k l).mono_left (hsym_sub k)
    sym_avoid_outer_meridian := fun k l b =>
      (st1.symFam.framing_disj_outer_rawMer k l b).mono_left (hsym_sub k)
    W' := st2.W', hW'_bij := st2.hW'_bij, hW'_band_eq := st2.hW'_band_eq
    hW'_band_core_clear := fun k x q hx hq _ hEq =>
      st2.hW'_band_self_avoid k x hx ⟨q, hq, hEq.symm⟩
    hW'_dp_open := hdp_open
    hW'_finite_dp := fun k =>
      (swarmV5M2_collar_stability_self P.orient (st2.W' k) (st2.hW'_bij k)
        (fun x y hne hEq => let h := hdp_open k x y hne hEq; ⟨mem_ball_zero_iff.mp h.1, mem_ball_zero_iff.mp h.2⟩)
        (fun x y hne hEq => (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (by simpa only [discCoreMap4D_eq_core] using hEq)).mpr
          (st2.hW'_transverse k k x y (fun h => hne (by cases h; rfl))))).1
    hW'_small := fun k =>
      (hasControlDiameter_mono_radius
        (chainControlRadius_le_self (stage4PieceRadius_A3 η_fill) (by omega))
        (st2.hW'_env_small_fine k)).mono Set.subset_union_left
    hW'_lf := st2.hW'_lf, hW'_central_collar := st2.hW'_central_collar
    hW'_foreign_collar := st2.hW'_foreign_collar, hW'_q_ev := st2.hW'_q_ev
    hW'_own_bodyPunc := st2.hW'_own_bodyPunc, hW'_foreign_bodyPunc := st2.hW'_foreign_bodyPunc
    hW'_transverse := st2.hW'_transverse, hW'_no_triple := st2.hW'_no_triple
    hW'_outer_meridian_disj := st2.hW'_outer_meridian_disj
    sym_hit_unique := fun k => ⟨pre'.x_sym k, st2.hW'_sym_hit k,
      by rw [hcoreAt_eq]; exact st2.hW'_sym_tr k,
      fun u y hEq => by
        rw [hsym_core k] at hEq
        obtain ⟨_, hy, hu⟩ := st2.hW'_sym_clear k k y u hEq; exact ⟨hu, hy⟩⟩
    sym_off_diag := fun k l hkl => (hsym_disj k).mono_right fun y hy =>
      Set.mem_iUnion.mpr ⟨l, by simp [Ne.symm hkl, hy]⟩
    cap_whitney_transverse := st2.cap_whitney_transverse
    hW'_env_small_fine := st2.hW'_env_small_fine
    hW'_band_self_avoid := st2.hW'_band_self_avoid
    hW'_bodyDisc_eq := st2.hW'_bodyDisc_eq
    cap_avoid_W'_dp := st2.cap_avoid_W'_dp
    W'_avoid_U_segs := st2.W'_avoid_U_segs
    W'_avoid_U_M_par_hits := st2.W'_avoid_U_M_par_hits
    sym_model_disj_own_caps := fun l q q' w w' hB hA hcap hEq => by
      obtain ⟨w₁, hw₁⟩ := hsym_fib l q w
      obtain ⟨w₂, hw₂⟩ := hsym_fib l q' w'
      rw [hw₁, hw₂] at hEq
      exact st1.symFam.model_disj_own_caps l q q' w₁ w₂ hB hA hcap hEq
    sym_transverse_U_caps := fun k l b u x => by
      rw [hcoreAt_eq]; exact out_NP.sym_transverse_U_caps k l b u x
    sym_transverse_sym := fun k l u v hne => by
      rw [hcoreAt_eq, hcoreAt_eq]; exact out_NP.sym_transverse_sym k l u v hne
    sym_pair_fill_U := fun k l b => by
      cases b
      · exact extra02_transport_pair_fill_U_reflect (r := r) P.orient η_fill fb.B.S3.pkg.bodyObstacle_v4
          (hsym_core k).symm (fun u => (hcoreAt_eq k u).symm) (out_NP.sym_pair_fill_U_reflect hNP k l false)
      · exact extra02_transport_pair_fill_U_reflect (r := r) P.orient η_fill fb.B.S3.pkg.bodyObstacle_v4
          (hsym_core k).symm (fun u => (hcoreAt_eq k u).symm) (out_NP.sym_pair_fill_U_reflect hNP k l true)
    sym_pair_fill_sym := fun k l =>
      extra02_transport_pair_fill_sym_reflect (r := r) P.orient η_fill fb.B.S3.pkg.bodyObstacle_v4 k l
        (hsym_core k).symm (hsym_core l).symm
        (fun u => (hcoreAt_eq k u).symm) (fun u => (hcoreAt_eq l u).symm)
        (out_NP.sym_pair_fill_sym_reflect hNP k l)
  }
  have out_A1' := out_A1.ofCoreEq hsym_core
  exact ⟨pre', m2, ⟨{
    sym_pair_fill_U_repaired := out_A1'.sym_pair_fill_U
    sym_pair_fill_sym_repaired := out_A1'.sym_pair_fill_sym
  }⟩⟩

/-- Extraction of `SwarmP1AStage3ExtraFull` from `(S3, Caps)` plus diagonal own-body inner-half clearance. -/
theorem swarmP1AExtra_assemble_has_extraFull
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (S3 : SwarmW09Stage3Package η_fill P)
    (Caps : SwarmV5TubedCapsPackage S3)
    (hOwn : ∀ (k : S3.S.κ) (b : Bool),
      Disjoint
        ((if b then (Caps.capB k).disc.framing else (Caps.capA k).disc.framing) ''
          {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2})
        (S3.pkg.lift k).model.toThickened.thickening) :
    SwarmP1AStage3ExtraFull η_fill P
      (swarmV5_assemble_v5_canon S3 Caps).1
      (swarmV5_assemble_v5_canon S3 Caps).2.2 := by
  have hrawA (l : S3.S.κ) (q : StandardHandle) :
      S3.pkg.rawMeridianFraming l false q =
        (S3.pkg.CC.chart l).chart.scaledEmbed (swarmModelMeridianA.framing q) := by
    change (S3.pkg.lift l).meridianA.framing q = _; rw [S3.pkg.lift_eq_canonical l]; rfl
  have hrawB (l : S3.S.κ) (q : StandardHandle) :
      S3.pkg.rawMeridianFraming l true q =
        (S3.pkg.CC.chart l).chart.scaledEmbed (swarmModelMeridianB.framing q) := by
    change (S3.pkg.lift l).meridianB.framing q = _; rw [S3.pkg.lift_eq_canonical l]; rfl
  refine ⟨?_, ?_, S3.pkg.CC.pairwise_disjoint, S3.pkg.CC.locally_finite, ?_⟩
  · intro k p hp
    change (Caps.capA k).disc.framing p = (S3.pkg.CC.chart k).chart.scaledEmbed (swarmModelMeridianA.framing p)
    rw [Caps.capA_outer_eq k p hp, S3.pkg.lift_eq_canonical k]; rfl
  · intro k j
    rcases j with i | i
    · have hi : i = (0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm :=
        Fin.ext (by
          have hlt : i.1 < (S3.pkg.lift k).model.toThickened.genus := i.isLt
          rw [(S3.pkg.lift k).genus_one] at hlt
          simpa only [Fin.val_cast, Fin.val_zero] using Nat.lt_one_iff.mp hlt)
      subst hi; exact hOwn k false
    · have hi : i = (0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm :=
        Fin.ext (by
          have hlt : i.1 < (S3.pkg.lift k).model.toThickened.genus := i.isLt
          rw [(S3.pkg.lift k).genus_one] at hlt
          simpa only [Fin.val_cast, Fin.val_zero] using Nat.lt_one_iff.mp hlt)
      subst hi; exact hOwn k true
  · intro k l b b' p hcond
    dsimp only; rintro ⟨_, ⟨q, hq_half, rfl⟩, hEq⟩
    have hEq' : (if b then (Caps.capB k).disc.framing else (Caps.capA k).disc.framing) p =
        S3.pkg.rawMeridianFraming l b' q := by
      cases b <;> cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte] at hEq ⊢
      · rw [hrawA l q]; exact hEq.symm
      · rw [hrawB l q]; exact hEq.symm
      · rw [hrawA l q]; exact hEq.symm
      · rw [hrawB l q]; exact hEq.symm
    rcases Caps.cap_cases k b p with hraw | hadd
    · rw [hraw] at hEq'
      by_cases hkl : k = l
      · subst hkl
        by_cases hbb : b = b'
        · subst hbb
          have hpq : p = q := by
            cases b
            · exact S3.pkg.meridianA_framing_injective k hEq'
            · exact S3.pkg.meridianB_framing_injective k hEq'
          rcases hcond with hne | hlt
          · exact hne rfl
          · rw [hpq] at hlt; exact not_lt_of_ge hq_half hlt
        · cases b <;> cases b'
          · exact hbb rfl
          · exact Set.disjoint_left.mp (S3.pkg.lift k).meridians_disjoint ⟨p, rfl⟩ ⟨q, hEq'.symm⟩
          · exact Set.disjoint_left.mp (S3.pkg.lift k).meridians_disjoint ⟨q, hEq'.symm⟩ ⟨p, rfl⟩
          · exact hbb rfl
      · exact Set.disjoint_left.mp (S3.pkg.CC.pairwise_disjoint hkl)
          (S3.pkg.rawMeridianFraming_subset_imgBall k b ⟨p, rfl⟩)
          (hEq' ▸ S3.pkg.rawMeridianFraming_subset_imgBall l b' ⟨q, rfl⟩)
    · exact Set.disjoint_left.mp (Caps.added_outer_meridian k l b b') hadd ⟨q, hq_half, hEq'.symm⟩

/-- **UNCONDITIONAL FULL CLEAN `Extra` EXPORT FROM CLOSED FRONTIER #2 (0 HYPOTHESES)**:
Inhabits `P1AWhitneyCompletionWithExtraHyp SwarmP1AStage3ExtraFullPred`, exporting ALL 5 documented
fields (`capA_matches_model_collar`, `cap_inner_disj_own_body`, `cornerChart_imgBall_pairwise_disjoint`,
`cornerChart_lf`, `cap_outer_meridian_disj`) strictly from closed Frontier #2. -/
theorem swarmP1AExtra_exists_v5_and_extraFull :
    P1AWhitneyCompletionWithExtraHyp SwarmP1AStage3ExtraFullPred := by
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨fb, pre, hU_own_body, ⟨hEx⟩⟩ :=
    swarmP1AExtra_exists_finalBase_m1_extra_with_ownBody η_fill P A
  obtain ⟨pre', m2, ⟨rep⟩⟩ := extra02_exists_m2_repaired_of_base fb pre hEx
  obtain ⟨S⟩ := swarmV5FinalM3_exists_clause6Setup fb pre' m2 rep
  let t28 := swarmV5FinalM3_toThinned28 S.sd S.caps
  let caps : SwarmV5TubedCapsPackage m2.S3' :=
    swarmV5FinalM3_build_tubedCapsPackage_thinned t28
      (fun k l b b' hne => by cases b <;> cases b' <;> exact swarmV5FinalM3_distinct_pair_fill S k l _ _ hne)
      (fun k b => by cases b <;> exact swarmV5FinalM3_self_pair_fill S k _)
  have hOwn : ∀ (k : m2.S3'.S.κ) (b : Bool),
      Disjoint
        ((if b then (caps.capB k).disc.framing else (caps.capA k).disc.framing) ''
          {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2})
        (m2.S3'.pkg.lift k).model.toThickened.thickening := by
    intro k b; rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hB
    have hB_orig : (S.caps k b).D_cap.framing p ∈ (fb.B.S3.pkg.lift k).model.toThickened.thickening := by
      cases b <;> exact hB
    rcases lt_or_eq_of_le (show ‖(p.1 : Euc 2)‖ ≤ 1 / 2 from hp) with hlt | heq
    · rcases (S.caps k b).inner_sub p hlt with (⟨q, hq, hqEq⟩ | hP) | hSym
      · rw [← hqEq] at hB_orig
        have hqle : ‖(q.1 : Euc 2)‖ ≤ 1 / 2 := le_of_lt hq
        cases b
        · exact Set.disjoint_left.mp (hU_own_body k false) ⟨q, hqle, rfl⟩ hB_orig
        · exact Set.disjoint_left.mp (hU_own_body k true) ⟨q, hqle, rfl⟩ hB_orig
      · rcases Set.mem_iUnion.mp hP with ⟨h, hh⟩
        exact Set.disjoint_left.mp ((S.caps k b).imgBall_avoid_bodyPunc h k) hh (Or.inl hB_orig)
      · rcases Set.mem_iUnion.mp hSym with ⟨h, hh⟩
        exact Set.disjoint_left.mp (swarmV5FinalM3_sym_avoid_orig_body_punc m2 h.1.1 k) hh (Or.inl hB_orig)
    · rw [(S.caps k b).outer_eq p (le_of_eq heq.symm)] at hB_orig
      cases b
      · exact Set.disjoint_left.mp (hU_own_body k false) ⟨p, hp, rfl⟩ hB_orig
      · exact Set.disjoint_left.mp (hU_own_body k true) ⟨p, hp, rfl⟩ hB_orig
  let res := swarmV5_assemble_v5_canon m2.S3' caps
  refine ⟨res.1, ?_, ?_, res.2.2, swarmP1AExtra_assemble_has_extraFull m2.S3' caps hOwn⟩
  · intro i; have hS := res.2.1; cases hS; exact fb.B.hcoreF i
  · intro i; have hS := res.2.1; cases hS
    change (fb.B.S3.S.G' i).core = _; rw [fb.B.hG_eq]

/-- **Reduction to Untouched Frozen `Poincare4DModern.Core.hP1A_v3`** with ALL 5 fields of
`SwarmP1AStage3ExtraFull` already unconditionally discharged from closed Frontier #2! -/
theorem swarmP1AExtra_hP1A_v3_of_torusExtraFull
    (hT : P1AStage4TorusAttachmentsWithExtraHyp SwarmP1AStage3ExtraFullPred) :
    Poincare4DModern.Core.hP1A_v3 :=
  swarmP1AExtra_hP1A_v3_of_extra swarmP1AExtra_exists_v5_and_extraFull hT

end UncondExtraFullExport

#print axioms swarmP1AExtra_assemble_has_extraFull
#print axioms swarmP1AExtra_exists_v5_and_extraFull
#print axioms swarmP1AExtra_hP1A_v3_of_torusExtraFull

end Poincare4DModern.Core
