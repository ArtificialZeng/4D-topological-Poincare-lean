import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03C2A_Stage1NeckSplitRaw4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03B_Stage1ExtAndInv2V3Interface4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Geom_01_ClosersAndAudit
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_03B_OwnProbeAndGraphShear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 V3 Unconditional `Sub1` — Module 03C2: `V0Sub1_Stage1NeckHandoffExt` + `5/16`-Split + `ownProbe`
(`BKKPR15_16Stage4_SwarmP1AF3_V0_03C2_Stage1ExtHandoff4D`)

Unconditionally proves ALL Stage-1 V3 clearances with **ZERO** edits to any frozen or previously
compiled file:
1. **`V0Stage1NeckSplit516`** (clause `(a')`, board `#102`/`#103`): exact `5/16` chord-radius split
   separating the `Z_extra ∪ Z_exact ∪ Z_caps`-clear neck compactum `K_n` from
   `swarmLiftParTorus '' swarmFullThickTorus4D`.
2. **`V0Stage1ClearV3`** & **`V0Sub1_Stage1NeckHandoffV3`**: bundles ALL FOUR Stage-1 guarantees:
   - `P1AStage4Stage1Clear ε Z_extra S1`,
   - `V0Stage1ExtClear S1` (clause `(a)`, `#99`/`#100`),
   - `V0Stage1NeckSplit516 Z_extra S1` (clause `(a')`, `#102`/`#103`), and
   - `∃ ownProbe : S2BOwnBaseProbe Qv hLift, ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe`
     (Obstruction 14 `ownProbe`, `#106` item 2, unconditionally provided by `S2B_03B.s2b_exists_ownBaseProbe`!).
3. **`v0_sub1_stage1NeckHandoffV3_uncond`** and **`v0_sub1_stage1NeckHandoffExt_uncond`**:
   100% unconditional closures of BOTH `V0Sub1_Stage1NeckHandoffV3` and `V0_03B.V0Sub1_Stage1NeckHandoffExt`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section V3Stage1Definitions

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Clause `(a')` (`V0Stage1NeckSplit516`, board `#102`/`#103`)**:
Every `.parallelTorus` Stage-1 puncture `(k, j)` has a compact neck set `K_n` disjoint from
`Z_extra ∪ Z_exact ∪ Z_caps` satisfying the exact `5/16` chord-radius split on
`modelPuncturedTorus4D` (`< 5/16` lands in `K_n`; otherwise lands in `swarmLiftParTorus '' swarmFullThickTorus4D`). -/
def V0Stage1NeckSplit516
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (Z_extra : Set M)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Prop :=
  let Z_exact : Set M := ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m
  let Z_caps : Set M := ⋃ (m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface m)),
    Set.range (Qv.capSmooth m c).disc.framing
  ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g), match S1.kind k j with
    | .localFill .. => True
    | .parallelTorus l sgn _α _ρ_par hα hρ0 hρ _ _ =>
        ∃ K_n : Set M, IsCompact K_n ∧
          Disjoint K_n (Z_extra ∪ Z_exact ∪ Z_caps) ∧
          ∀ z ∈ modelPuncturedTorus4D,
            (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16 →
              (S1.t k).torusMap j z ∈ K_n) ∧
            (¬ (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16) →
              (S1.t k).torusMap j z ∈
                (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D)

/-- Antitonicity of `V0Stage1NeckSplit516` in the closed obstacle `Z_extra`. -/
lemma v0Stage1NeckSplit516_mono_Z
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {Z₁ Z₂ : Set M} (hsub : Z₁ ⊆ Z₂)
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hSplit : V0Stage1NeckSplit516 Z₂ S1) :
    V0Stage1NeckSplit516 Z₁ S1 := by
  intro k j
  have hkj := hSplit k j
  cases hk : S1.kind k j with
  | localFill => trivial
  | parallelTorus l sgn α ρ hα hρ0 hρ hA hB =>
      rw [hk] at hkj
      obtain ⟨K_n, hKn_cpt, hKn_disj, hKn_split⟩ := hkj
      exact ⟨K_n, hKn_cpt,
        hKn_disj.mono_right (Set.union_subset_union_left _ (Set.union_subset_union_left _ hsub)),
        hKn_split⟩

/-- **Full Unified V3 Stage-1 Clearance Predicate (`V0Stage1ClearV3`)**:
Combines `P1AStage4Stage1Clear`, `(a)` `V0Stage1ExtClear`, `(a')` `V0Stage1NeckSplit516`, and
`(c)` Obstruction-14 `S2BOwnBaseProbe` retained-base clearance (`#106`). -/
def V0Stage1ClearV3
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (Z_extra : Set M)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Prop :=
  P1AStage4Stage1Clear ε Z_extra S1 ∧
  V0Stage1ExtClear S1 ∧
  V0Stage1NeckSplit516 Z_extra S1 ∧
  ∃ ownProbe : S2BOwnBaseProbe Qv hLift,
    ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe

/-- **Unified V3 Sublemma 1 (`V0Sub1_Stage1NeckHandoffV3`)**:
Produces `S1` satisfying `V0Stage1ClearV3 ε Z_extra S1` for ANY prescribed `(ε, Z_extra)`. -/
def V0Sub1_Stage1NeckHandoffV3 : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (_hε : ∀ i, 0 < ε i)
    (Z_extra : Set M) (_hZ_cl : IsClosed Z_extra)
    (_hZ_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra)
    (_hZ_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra),
    ∃ S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift,
      V0Stage1ClearV3 ε Z_extra S1

end V3Stage1Definitions

section UnconditionalV3Sub1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Compactness bridge: turns `htor_ext_open_and_eq` on `torusThickOpenDom ∩ T.torusOpenDom`
into an explicit collar thickness `ε_ext > 0` for `V0Stage1ExtClear`. -/
private lemma v0c2_exists_eps_ext_of_extEq
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ_par : ℝ}
    {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ_par} {hρ : ρ_par ≤ 1 / 32}
    {dom : Set Euc4} {tmap : Euc4 → M}
    (hExtEq : ∀ z ∈ torusThickOpenDom ∩ (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusOpenDom,
      (7 / 16 : ℝ) ^ 2 < ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 →
      z ∈ dom ∧ tmap z = (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap z) :
    ∃ ε_ext : ℝ, 0 < ε_ext ∧
      ∀ (θ φ : BoundaryS1) (v : Euc 2),
        ((7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2) →
        ‖v‖ < 1 + ε_ext →
        torusThickMap θ.1 φ.1 v ∈ dom ∧
        tmap (torusThickMap θ.1 φ.1 v) =
          (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap
            (torusThickMap θ.1 φ.1 v) := by
  let T := SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ
  let g : Euc 2 × Euc 2 × Euc 2 → Euc4 := fun p => torusThickMap p.1 p.2.1 p.2.2
  have hg_cont : Continuous g := by
    unfold g torusThickMap
    refine euc2ProdToEuc4CLM.continuous.comp ?_
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_snd.comp continuous_snd)))).smul continuous_fst
    · exact (continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_snd.comp continuous_snd)))).smul (continuous_fst.comp continuous_snd)
  let K_full : Set (Euc 2 × Euc 2 × Euc 2) :=
    Metric.sphere (0 : Euc 2) 1 ×ˢ Metric.sphere (0 : Euc 2) 1 ×ˢ Metric.closedBall (0 : Euc 2) 1
  have hKfull_cpt : IsCompact K_full :=
    (isCompact_sphere (0 : Euc 2) 1).prod
      ((isCompact_sphere (0 : Euc 2) 1).prod (isCompact_closedBall (0 : Euc 2) 1))
  have hKfull_sub : K_full ⊆ g ⁻¹' T.torusOpenDom := by
    rintro ⟨θ, φ, v⟩ ⟨hθ, hφ, hv⟩
    exact T.htor_dom_full ⟨θ, φ, v, mem_sphere_zero_iff_norm.mp hθ,
      mem_sphere_zero_iff_norm.mp hφ, mem_closedBall_zero_iff.mp hv, rfl⟩
  obtain ⟨r_th, hrth_pos, hrth_sub⟩ :=
    hKfull_cpt.exists_thickening_subset_open (T.htor_open.preimage hg_cont) hKfull_sub
  refine ⟨min (r_th / 2) (1 / 8), lt_min (half_pos hrth_pos) (by norm_num), fun θ φ v hgt hv => ?_⟩
  have hv_lt_2 : ‖v‖ < 2 := by
    have : min (r_th / 2) (1 / 8) ≤ 1 / 8 := min_le_right _ _
    linarith
  have hv0 : |v 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt hv_lt_2
  have hv1 : |v 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt hv_lt_2
  obtain ⟨h1, h2, _, hdom_thick⟩ := torusThickInv_leftInverse_open
    (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) hv0 hv1
  have hmem_T : torusThickMap θ.1 φ.1 v ∈ T.torusOpenDom := by
    have hgv : g (θ.1, φ.1, v) = torusThickMap θ.1 φ.1 v := rfl
    rw [← hgv]
    refine Set.mem_preimage.mp ?_
    apply hrth_sub
    by_cases hv1le : ‖v‖ ≤ 1
    · exact Metric.self_subset_thickening hrth_pos K_full ⟨θ.2, φ.2, mem_closedBall_zero_iff.mpr hv1le⟩
    · push Not at hv1le
      have hv_pos : 0 < ‖v‖ := by linarith
      let v₀ : Euc 2 := ‖v‖⁻¹ • v
      have hv₀_norm : ‖v₀‖ = 1 := by
        dsimp only [v₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
          inv_mul_cancel₀ hv_pos.ne']
      refine Metric.mem_thickening_iff.mpr ⟨(θ.1, φ.1, v₀),
        ⟨θ.2, φ.2, mem_closedBall_zero_iff.mpr hv₀_norm.le⟩, ?_⟩
      have hdist : dist (θ.1, φ.1, v) (θ.1, φ.1, v₀) = dist v v₀ := by
        simp [Prod.dist_eq, dist_nonneg]
      rw [hdist, dist_eq_norm]
      have hsub : v - v₀ = (1 - ‖v‖⁻¹) • v := by dsimp only [v₀]; rw [sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_of_nonneg (by
        have hinv_le : ‖v‖⁻¹ ≤ 1 := (inv_le_one₀ hv_pos).mpr hv1le.le
        linarith)]
      have hmul : (1 - ‖v‖⁻¹) * ‖v‖ = ‖v‖ - 1 := by
        rw [sub_mul, one_mul, inv_mul_cancel₀ hv_pos.ne']
      rw [hmul]
      have hle_half : min (r_th / 2) (1 / 8) ≤ r_th / 2 := min_le_left _ _
      linarith
  exact hExtEq (torusThickMap θ.1 φ.1 v) ⟨hdom_thick, hmem_T⟩ (by rwa [h1, h2])

private lemma v0c2_exists_band_and_thin_avoids_closed
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ)
    {Z : Set M} (hZ_cl : IsClosed Z)
    (hZ_whit : Disjoint (Set.range (Qv.Q.S.whitney k).core) Z)
    (hZ_col : Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z) :
    ∃ (a_min ρ_cap : ℝ), a_min < 1 / 2 ∧ 0 < ρ_cap ∧
      ∀ (a ρ : ℝ), a_min ≤ a → a < 1 / 2 → 0 < ρ → ρ ≤ ρ_cap → ρ ≤ 1 →
        Disjoint
          (((Qv.Q.S.whitney k).extMap ∘ preparedThinMap ρ a) '' (handleToEuc4 '' Set.univ))
          Z := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  -- Step 1: Outer half `{1/2 ≤ ‖p.1‖}` lands inside `Set.range (outerCollar k).collarMap`, disjoint from `Z`.
  have hHalf_disj : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (Qv.Q.S.whitney k).framing p ∉ Z := by
    intro p hp
    have hnorm1 : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    let u_col : ClosedD2 := ⟨(1 / 2 : ℝ) • (p.1 : Euc 2), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith⟩
    have hu_norm : ‖(u_col : Euc 2)‖ = (1 / 2 : ℝ) * ‖(p.1 : Euc 2)‖ := by
      change ‖(1 / 2 : ℝ) • (p.1 : Euc 2)‖ = _
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    let q : outerCollarAnnulus := ⟨(u_col, p.2), by
      change (1 / 4 : ℝ) ≤ ‖(u_col : Euc 2)‖; rw [hu_norm]; linarith⟩
    have hq_le : ‖(q.1.1 : Euc 2)‖ ≤ 1 / 2 := by
      change ‖(u_col : Euc 2)‖ ≤ 1 / 2; rw [hu_norm]; linarith
    have hprep : preparedInnerHandle q hq_le = p := by
      apply Prod.ext
      · apply Subtype.ext
        change (2 : ℝ) • ((1 / 2 : ℝ) • (p.1 : Euc 2)) = (p.1 : Euc 2)
        rw [smul_smul]; norm_num
      · rfl
    have hcol_mem : (Qv.Q.S.whitney k).framing p ∈ Set.range (Qv.Q.S.outerCollar k).collarMap := by
      refine ⟨q, ?_⟩
      rw [Qv.Q.inner_match k q hq_le, hprep]
    exact Set.disjoint_left.mp hZ_col hcol_mem
  -- Step 2: By compactness of `preimage Z`, find `a_min < 1/2` so `{a_min ≤ ‖p.1‖}` avoids `Z`.
  let S_pre : Set StandardHandle := (Qv.Q.S.whitney k).framing ⁻¹' Z
  have hSpre_cpt : IsCompact S_pre := (hZ_cl.preimage (Qv.Q.S.whitney k).framing.continuous).isCompact
  have ha_ex : ∃ a_min : ℝ, 0 < a_min ∧ a_min < 1 / 2 ∧
      ∀ p : StandardHandle, a_min ≤ ‖(p.1 : Euc 2)‖ → (Qv.Q.S.whitney k).framing p ∉ Z := by
    by_cases hne : S_pre.Nonempty
    · have hcont : Continuous (fun p : StandardHandle => ‖(p.1 : Euc 2)‖) :=
        (continuous_subtype_val.comp continuous_fst).norm
      obtain ⟨pm, hpm, hmax⟩ := hSpre_cpt.exists_isMaxOn hne hcont.continuousOn
      have hpm_lt : ‖(pm.1 : Euc 2)‖ < 1 / 2 := lt_of_not_ge fun hge => hHalf_disj pm hge hpm
      let a_min : ℝ := max (1 / 4) ((‖(pm.1 : Euc 2)‖ + 1 / 2) / 2)
      refine ⟨a_min, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
        max_lt (by norm_num) (by linarith), fun p hp hZ => ?_⟩
      have hle : ‖(p.1 : Euc 2)‖ ≤ ‖(pm.1 : Euc 2)‖ := hmax hZ
      have hlt : ‖(pm.1 : Euc 2)‖ < a_min := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1 / 4, by norm_num, by norm_num, fun p _ hZ => ?_⟩
      have : p ∈ S_pre := hZ
      rw [hne] at this; exact this
  obtain ⟨a_min, _, ha_lt, ha_disj⟩ := ha_ex
  -- Step 3: By compactness of `S_pre`, find `ρ_cap > 0` so `{‖p.2‖ ≤ ρ_cap}` avoids `Z`.
  have hρ_ex : ∃ ρ_cap : ℝ, 0 < ρ_cap ∧
      ∀ p : StandardHandle, ‖(p.2 : Euc 2)‖ ≤ ρ_cap → (Qv.Q.S.whitney k).framing p ∉ Z := by
    by_cases hne : S_pre.Nonempty
    · have hcont : Continuous (fun p : StandardHandle => ‖(p.2 : Euc 2)‖) :=
        (continuous_subtype_val.comp continuous_snd).norm
      obtain ⟨pv, hpv, hmin⟩ := hSpre_cpt.exists_isMinOn hne hcont.continuousOn
      have hpv_pos : 0 < ‖(pv.2 : Euc 2)‖ := by
        refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
        have hv0 : (pv.2 : Euc 2) = 0 := norm_eq_zero.mp h0.symm
        have hpv_eq : pv = (pv.1, ⟨0, mem_closedBall_self zero_le_one⟩) :=
          Prod.ext rfl (Subtype.ext hv0)
        have hmem : (Qv.Q.S.whitney k).framing pv ∈ Set.range (Qv.Q.S.whitney k).core := by
          rw [hpv_eq]; exact ⟨pv.1, rfl⟩
        exact Set.disjoint_left.mp hZ_whit hmem hpv
      refine ⟨min 1 (‖(pv.2 : Euc 2)‖ / 2), lt_min one_pos (half_pos hpv_pos), fun p hp hZ => ?_⟩
      have hle : ‖(pv.2 : Euc 2)‖ ≤ ‖(p.2 : Euc 2)‖ := hmin hZ
      have hlt : min 1 (‖(pv.2 : Euc 2)‖ / 2) < ‖(pv.2 : Euc 2)‖ :=
        lt_of_le_of_lt (min_le_right _ _) (by linarith)
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, one_pos, fun p _ hZ => ?_⟩
      have : p ∈ S_pre := hZ
      rw [hne] at this; exact this
  obtain ⟨ρ_cap, hρ_pos, hρ_disj⟩ := hρ_ex
  -- Step 4: Combine via `preparedThinMap_product_eq_v3`!
  refine ⟨a_min, ρ_cap, ha_lt, hρ_pos, fun a ρ ha_ge ha1 hρ0 hρ_le hρ1 => ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨p, -, rfl⟩, rfl⟩ hZ
  change (Qv.Q.S.whitney k).extMap (preparedThinMap ρ a (handleToEuc4 p)) ∈ Z at hZ
  let s : ℝ := thinNormalScale ρ (2 * a) (2 * ‖(p.1 : Euc 2)‖)
  have hs0 : 0 ≤ s := le_trans hρ0.le (thinNormalScale_bounds hρ1 _).1
  have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
  let q : StandardHandle := (p.1, ⟨s • (p.2 : Euc 2), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
    nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
  have hprep_eq : preparedThinMap ρ a (handleToEuc4 p) = handleToEuc4 q := by
    unfold handleToEuc4 q s
    exact preparedThinMap_product_eq_v3 ρ a p.1.1 p.2.1
  rw [hprep_eq, (Qv.Q.S.whitney k).extMap_eq q] at hZ
  by_cases hpa : a ≤ ‖(p.1 : Euc 2)‖
  · exact ha_disj q (ha_ge.trans hpa) hZ
  · push Not at hpa
    have hs_eq : s = ρ := thinNormalScale_eq_rho (by linarith : 2 * a < 1) (by linarith)
    have hqn : ‖(q.2 : Euc 2)‖ ≤ ρ_cap := by
      change ‖s • (p.2 : Euc 2)‖ ≤ ρ_cap
      rw [hs_eq, norm_smul, Real.norm_of_nonneg hρ0.le]
      exact (mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.mp p.2.2)).trans hρ_le
    exact hρ_disj q hqn hZ


/-- **Unconditional Extended Stage-1 Handoff (`v0_stage1_exactClear_avoiding_closed_extSplit`)**:
Produces `S1` satisfying `P1AStage4Stage1Clear ε Z_extra S1`, `V0Stage1ExtClear S1`, AND
`V0Stage1NeckSplit516 Z_extra S1` for ANY closed Whitney/collar-clear `Z_extra`! -/
theorem v0_stage1_exactClear_avoiding_closed_extSplit
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (hε : ∀ i, 0 < ε i)
    {Z_extra : Set M} (hZ_cl : IsClosed Z_extra)
    (hZ_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra)
    (hZ_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra) :
    ∃ S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift,
      P1AStage4Stage1Clear ε Z_extra S1 ∧
      V0Stage1ExtClear S1 ∧
      V0Stage1NeckSplit516 Z_extra S1 := by
  classical
  have hBT (k : Qv.Q.S.κ) := v0c2_exists_band_and_thin_avoids_closed Qv k hZ_cl (hZ_whit k) (hZ_col k)
  choose a_min ρ_min_cap ha_lt hρ_pos hAvoid using hBT
  let α_cap (l : Qv.Q.S.κ) : ℝ :=
    min (ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)
        (ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) / 16
  have hα_pos : ∀ l, 0 < α_cap l := fun l => div_pos (lt_min (hε _) (hε _)) (by norm_num)
  have hZ_clear : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < 1 / 2 →
      (Qv.Q.S.whitney l).core x ≠ Qv.Q.q l → (Qv.Q.S.whitney l).core x ∉ Z_extra :=
    fun l x _ _ => Set.disjoint_left.mp (hZ_whit l) ⟨x, rfl⟩
  obtain ⟨S1, ha_ge, hρ_le, hkind, hBaseCaps⟩ :=
    SwarmV5.v0_exists_stage1_exactDual_clear_extSplit Qv hLift
      α_cap (fun _ => 1 / 32) hα_pos (fun _ => by norm_num)
      a_min ha_lt ρ_min_cap hρ_pos hZ_cl hZ_clear
  let Z_exact : Set M := ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m
  let Z_caps : Set M := ⋃ (m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface m)),
    Set.range (Qv.capSmooth m c).disc.framing
  refine ⟨S1, ⟨?_, ?_, ?_, ?_, ?_, hBaseCaps⟩, ?_, ?_⟩
  · intro x
    have hk := hkind x.1 x.2.1
    cases h : S1.kind x.1 x.2.1 with
    | localFill =>
      have hx := x.2.2
      simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, h] at hx
    | parallelTorus l sgn α ρ hα hρ0 hρ hA hB =>
      rw [h] at hk
      obtain ⟨hα0, hαle, hα200, _, hρ8, _, _, _, _⟩ := hk
      obtain ⟨hl, _, hαe, hρe⟩ := S1.parTorus_eq_of_kind x.1 x.2.1 h x.2.2
      have h_cap_eq : ∀ {l₁ l₂ : Qv.Q.S.κ} (_ : l₁ = l₂)
          (hg1 : 1 = (Qv.Q.transverseSurface l₁).body.genus)
          (hg2 : 1 = (Qv.Q.transverseSurface l₂).body.genus),
          (⟨l₁, Sum.inl ((0 : Fin 1).cast hg1)⟩ : SwarmV5.SwarmV4CapLabel Qv) =
            ⟨l₂, Sum.inl ((0 : Fin 1).cast hg2)⟩ ∧
          (⟨l₁, Sum.inr ((0 : Fin 1).cast hg1)⟩ : SwarmV5.SwarmV4CapLabel Qv) =
            ⟨l₂, Sum.inr ((0 : Fin 1).cast hg2)⟩ := by
        rintro l₁ _ rfl hg1 hg2; exact ⟨rfl, rfl⟩
      obtain ⟨hcapA, hcapB⟩ := h_cap_eq hl (Qv.Q.genus_one _).symm (Qv.Q.genus_one l).symm
      dsimp only
      rw [hαe, hρe, hcapA, hcapB]
      have hmin : 0 < min (ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)
          (ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) := lt_min (hε _) (hε _)
      have h8 : 8 * α < min (ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)
          (ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) := by
        dsimp only [α_cap] at hαle; linarith
      refine ⟨hα0, hα200, hρ8, ?_, ?_⟩
      · rw [abs_of_pos (by linarith)]; exact h8.trans_le (min_le_left _ _)
      · rw [abs_neg, abs_of_pos (by linarith)]; exact h8.trans_le (min_le_right _ _)
  · intro k l j
    have hk := hkind l j
    cases h : S1.kind l j with
    | localFill =>
      rw [h] at hk
      exact hk.2.mono_right
        (((subset_iUnion (fun m => SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) k).trans
          subset_union_right).trans subset_union_left)
    | parallelTorus =>
      rw [h] at hk
      exact hk.2.2.2.2.2.2.1.mono_right
        (subset_iUnion (fun m => SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) k)
  · intro k j
    have hk := hkind k j
    have hsub_u : Z_exact ∪ Z_caps ⊆ Z_extra ∪ Z_exact ∪ Z_caps :=
      union_subset (subset_union_right.trans subset_union_left) subset_union_right
    cases h : S1.kind k j with
    | localFill =>
      rw [h] at hk
      exact ⟨hk.1.mono_right hsub_u, hk.2.mono_right hsub_u⟩
    | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
      rw [h] at hk
      obtain ⟨hα0, _, hα200, _, hρ8, ⟨K_n, hKn_cpt, hsub, hKn_disj, _⟩, _, hFor, _⟩ := hk
      exact ⟨hα0, hα200, hρ8, ⟨K_n, hKn_cpt, hsub, hKn_disj.mono_right hsub_u⟩, hFor⟩
  · intro k j
    have hk := hkind k j
    cases h : S1.kind k j with
    | localFill =>
      rw [h] at hk; exact hk
    | parallelTorus =>
      rw [h] at hk
      obtain ⟨_, _, _, _, _, ⟨K_n, hKn_cpt, hsub, hKn_disj, _⟩, _, _, _⟩ := hk
      exact ⟨K_n, hKn_cpt, hsub, hKn_disj⟩
  · intro k
    have hbase_sub : S1.B.swarmRetainedBase S1.ρ k ⊆
        ((Qv.Q.S.whitney k).extMap ∘ preparedThinMap (S1.ρ k).1 (S1.B.a k)) ''
          (handleToEuc4 '' Set.univ) := by
      rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
      exact ⟨handleToEuc4 p, ⟨p, trivial, rfl⟩, rfl⟩
    have hρ1 : (S1.ρ k).1 ≤ 1 := (S1.ρ k).2.2.trans (S1.B.base k).ρmax_le
    exact (hAvoid k (S1.B.a k) (S1.ρ k).1 (ha_ge k) (S1.B.a_room k).2 (S1.ρ k).2.1
      (hρ_le k) hρ1).mono_left hbase_sub
  · intro k j
    have hk := hkind k j
    cases h : S1.kind k j with
    | localFill => trivial
    | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
      rw [h] at hk
      exact v0c2_exists_eps_ext_of_extEq hk.2.2.2.2.2.2.2.2
  · intro k j
    have hk := hkind k j
    cases h : S1.kind k j with
    | localFill => trivial
    | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
      rw [h] at hk
      obtain ⟨_, _, _, _, _, ⟨K_n, hKn_cpt, _, hKn_disj, hKn_split⟩, _, _, _⟩ := hk
      exact ⟨K_n, hKn_cpt, hKn_disj, hKn_split⟩

/-- **UNCONDITIONAL CLOSURE OF `V0Sub1_Stage1NeckHandoffV3`**:
Simultaneously delivers `P1AStage4Stage1Clear`, `(a)` `V0Stage1ExtClear`, `(a')` `V0Stage1NeckSplit516`,
AND `(c)` Obstruction-14 `S2BOwnBaseProbe` retained-base clearance! -/
theorem v0_sub1_stage1NeckHandoffV3_uncond : V0Sub1_Stage1NeckHandoffV3 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift ε hε Z_extra hZ_cl hZ_whit hZ_col
  obtain ⟨ownProbe⟩ := s2b_exists_ownBaseProbe Qv hLift
  obtain ⟨S1, hClearU, hExt, hSplitU⟩ :=
    v0_stage1_exactClear_avoiding_closed_extSplit Qv hLift ε hε
      (hZ_cl.union ownProbe.hZ_closed)
      (fun k => Disjoint.union_right (hZ_whit k) (ownProbe.hZ_whitney k))
      (fun k => Disjoint.union_right (hZ_col k) (ownProbe.hZ_collar k))
  have hClear : P1AStage4Stage1Clear ε Z_extra S1 := by
    refine ⟨hClearU.1, hClearU.2.1, hClearU.2.2.1, ?_,
      fun k => (hClearU.2.2.2.2.1 k).mono_right Set.subset_union_left, hClearU.2.2.2.2.2⟩
    intro k j
    have hkj := hClearU.2.2.2.1 k j
    cases hk : S1.kind k j with
    | localFill =>
      rw [hk] at hkj
      exact ⟨hkj.1.mono_right (Set.union_subset_union_left _ (Set.union_subset_union_left _ Set.subset_union_left)),
        hkj.2.mono_right (Set.union_subset_union_left _ (Set.union_subset_union_left _ Set.subset_union_left))⟩
    | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
      rw [hk] at hkj
      obtain ⟨Kn, hKn_cpt, hKn_sub, hKn_disj⟩ := hkj
      exact ⟨Kn, hKn_cpt, hKn_sub,
        hKn_disj.mono_right (Set.union_subset_union_left _ (Set.union_subset_union_left _ Set.subset_union_left))⟩
  have hSplit : V0Stage1NeckSplit516 Z_extra S1 :=
    v0Stage1NeckSplit516_mono_Z Set.subset_union_left hSplitU
  have hOwn : ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe :=
    fun m => (hClearU.2.2.2.2.1 m).mono_right Set.subset_union_right
  exact ⟨S1, hClear, hExt, hSplit, ownProbe, hOwn⟩

/-- **UNCONDITIONAL CLOSURE OF `V0_03B.V0Sub1_Stage1NeckHandoffExt`** (board `#100`/`#104`)! -/
theorem v0_sub1_stage1NeckHandoffExt_uncond : V0Sub1_Stage1NeckHandoffExt := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift ε hε Z_extra hZ_cl hZ_whit hZ_col
  obtain ⟨S1, hClear, hExt, _, _⟩ :=
    v0_sub1_stage1NeckHandoffV3_uncond η_fill Qv hLift ε hε Z_extra hZ_cl hZ_whit hZ_col
  exact ⟨S1, hClear, hExt⟩

end UnconditionalV3Sub1

#print axioms v0Stage1NeckSplit516_mono_Z
#print axioms v0_stage1_exactClear_avoiding_closed_extSplit
#print axioms v0_sub1_stage1NeckHandoffV3_uncond
#print axioms v0_sub1_stage1NeckHandoffExt_uncond

end Poincare4DModern.Core
