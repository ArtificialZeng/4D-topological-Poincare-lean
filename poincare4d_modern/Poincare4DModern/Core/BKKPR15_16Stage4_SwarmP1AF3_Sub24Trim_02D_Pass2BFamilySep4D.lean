import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_02C_Pass2BFullClear4D

/-!
# Frontier #3 `Sub2.4` Trimmed/Narrow-Shell Track — Module 02D: Pass 2B Family Upgrade to Exact `Extra05Round1SeparatedCapsV2`
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_02D_Pass2BFamilySep4D`)

Upgrades any family of Pass-2A fillings `f₁₅` (avoiding `K_out ∪ localFillUnion ∪ retainedBases`
inside `< (7 / 20) * R`) to:
1. `sub24Trim_pass2B_rawFamily_to_stepC`: literal `Nonempty (S24CStepCClearedFills ... (sub24NarrowClosedShellUnionC Qv c_in))`,
2. `sub24Trim_pass2B_rawFamily_to_exact_sep`: literal `Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)`
   (with full all-parameter `V0ValidCapBV2.hCoreDisjPar`, requiring only `1 / 5120 ≤ c_in ≤ c_out`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Pass2BFamily

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Family Pass 2B → Literal `S24CStepCClearedFills` at `sub24NarrowClosedShellUnionC Qv c_in`**! -/
theorem sub24Trim_pass2B_rawFamily_to_stepC
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {ε₀ : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : V0Stage1ClearV3_ClosedLoc ε₀ Z_extra S1)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    {c_in c_out : ℝ} (hcin_le : c_in ≤ c_out)
    (hLo_clear : ∀ l (j : Fin (S1.C l).g), S1.isParTorus l j →
      ∀ (θ φ : BoundaryS1) (v : ClosedD2), (θ, φ) ∈ torusPunctured2D →
      ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ≤ (9 / 32 : ℝ) ^ 2 →
      (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∉ sub24NarrowClosedShellUnionC Qv c_in)
    (hHi_in_out : ∀ l (j : Fin (S1.C l).g), S1.isParTorus l j →
      (S1.t l).torusMap j '' sub24TrimHiNeckModel ⊆ sub24NarrowClosedShellUnionC Qv c_out)
    (G_base : ∀ l : Qv.Q.S.κ, Sub24TrimConvexBaseGuard Qv hLift S1 l
      (Set.range (sph l).sphere.core) (sph l).x_hit.1
      (s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_out)))
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift oc S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift oc S1 Z_slab C0)
    (f₁₅ : B.Idx → Euc 2 → M)
    (hf_cont : ∀ i, ContinuousOn (f₁₅ i) parabLens2D)
    (hf_bdry : ∀ i p, p ∈ parabLensBdry2D →
      f₁₅ i p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj : ∀ i, Disjoint (f₁₅ i '' parabLens2D)
      (s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_out) ∪
        s24cLocalFillUnion S1 ∪ ⋃ m : Qv.Q.S.κ, S1.B.swarmRetainedBase S1.ρ m))
    (hf_shell : ∀ i p, p ∈ parabLens2D →
      dist (r ((sub24_baseCap0 oc (B.baseIdx i)).disc.core (B.vPos i))) (r (f₁₅ i p)) <
        (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill
          (r ((sub24_baseCap0 oc (B.baseIdx i)).disc.core (B.vPos i)))) :
    Nonempty (S24CStepCClearedFills η_fill Qv hLift oc S1 Z_slab C0 B
      (sub24NarrowClosedShellUnionC Qv c_in)) := by
  have hEach : ∀ i : B.Idx, ∃ f : Euc 2 → M,
      ContinuousOn f parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f '' parabLens2D)
        (s24cStage1Obs Qv hLift S1 (sub24NarrowClosedShellUnionC Qv c_in)) ∧
      (∀ p ∈ parabLens2D,
        dist (r ((sub24_baseCap0 oc (B.baseIdx i)).disc.core (B.vPos i))) (r (f p)) <
          (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill
            (r ((sub24_baseCap0 oc (B.baseIdx i)).disc.core (B.vPos i)))) := fun i => by
    have hth_sub : Metric.thickening (B.ρ_c i) parabLensBdry4D ⊆
        Metric.thickening (B.ρ_hi i) parabLensBdry4D :=
      Metric.thickening_mono (B.hρc_lt_hi i).le _
    have hR : 0 < extra05_r1SlabClearRadius η_fill
        (r ((sub24_baseCap0 oc (B.baseIdx i)).disc.core (B.vPos i))) :=
      (extra05_r1SlabClearRadius η_fill).pos _
    exact sub24Trim_pass2B_clear_all_necks_one Qv hLift hFull oc S1 hCar hCr hClear sph
      hcin_le hLo_clear hHi_in_out G_base
      (B.hρc0 i) ((B.hρc_lt_hi i).trans (B.hρhi_lt i))
      ((B.hΦ_sm i).mono hth_sub) ((B.hΦ_inj i).mono hth_sub)
      (fun z hz => B.hΦ_bij i z (hth_sub hz))
      ((B.hCol_disj_stage1Obs i).mono_left (Set.image_mono hth_sub))
      (fun y hy => (B.hCol_shell i y (Set.image_mono hth_sub hy)).trans (by linarith))
      (hf_cont i) (hf_bdry i) (hf_disj i) (hf_shell i)
  choose f_core hf_c hf_b hf_d hf_s using hEach
  exact ⟨{ f_core := f_core, hf_cont := hf_c, hf_bdry := hf_b, hf_disj := hf_d, hf_shell := hf_s }⟩

/-- **Family Pass 2B → Literal `Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)`**
(with full all-parameter `V0ValidCapBV2.hCoreDisjPar`, requiring only `1 / 5120 ≤ c_in ≤ c_out`)! -/
theorem sub24Trim_pass2B_rawFamily_to_exact_sep
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {ε₀ : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : V0Stage1ClearV3_ClosedLoc ε₀ Z_extra S1)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    {c_in c_out : ℝ} (hcin_5120 : (1 / 5120 : ℝ) ≤ c_in) (hcin_le : c_in ≤ c_out)
    (hLo_clear : ∀ l (j : Fin (S1.C l).g), S1.isParTorus l j →
      ∀ (θ φ : BoundaryS1) (v : ClosedD2), (θ, φ) ∈ torusPunctured2D →
      ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ≤ (9 / 32 : ℝ) ^ 2 →
      (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∉ sub24NarrowClosedShellUnionC Qv c_in)
    (hHi_in_out : ∀ l (j : Fin (S1.C l).g), S1.isParTorus l j →
      (S1.t l).torusMap j '' sub24TrimHiNeckModel ⊆ sub24NarrowClosedShellUnionC Qv c_out)
    (G_base : ∀ l : Qv.Q.S.κ, Sub24TrimConvexBaseGuard Qv hLift S1 l
      (Set.range (sph l).sphere.core) (sph l).x_hit.1
      (s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_out)))
    {Z_slab : Set M}
    (hZsl_cl : IsClosed Z_slab) (hZsl_disj : Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv))
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift oc S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift oc S1 Z_slab C0)
    (f₁₅ : B.Idx → Euc 2 → M)
    (hf_cont : ∀ i, ContinuousOn (f₁₅ i) parabLens2D)
    (hf_bdry : ∀ i p, p ∈ parabLensBdry2D →
      f₁₅ i p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj : ∀ i, Disjoint (f₁₅ i '' parabLens2D)
      (s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_out) ∪
        s24cLocalFillUnion S1 ∪ ⋃ m : Qv.Q.S.κ, S1.B.swarmRetainedBase S1.ρ m))
    (hf_shell : ∀ i p, p ∈ parabLens2D →
      dist (r ((sub24_baseCap0 oc (B.baseIdx i)).disc.core (B.vPos i))) (r (f₁₅ i p)) <
        (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill
          (r ((sub24_baseCap0 oc (B.baseIdx i)).disc.core (B.vPos i)))) :
    Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) := by
  obtain ⟨SC⟩ := sub24Trim_pass2B_rawFamily_to_stepC Qv hLift hFull oc S1 hCar hCr hClear sph
    hcin_le hLo_clear hHi_in_out G_base C0 B f₁₅ hf_cont hf_bdry hf_disj hf_shell
  exact sub24_exact_sep_of_narrowShellC_stepC hFull
    (extra05E_stage1Clear_mono_Z hCar hClear.1.1) hZsl_cl hZsl_disj hcin_5120 SC

end Pass2BFamily

#print axioms sub24Trim_pass2B_rawFamily_to_stepC
#print axioms sub24Trim_pass2B_rawFamily_to_exact_sep

end Poincare4DModern.Core
