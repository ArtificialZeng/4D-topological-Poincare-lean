import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM2_03A_Stage1Setup4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09C_Part6C2b_SingleHitBall2Finish4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #69 — Frontier #2 Final M2 Module 03B: Stage 1 Multi-Sphere Ribbon Push-Off (`W₁ → W₂`)

Adapts `SwarmV5M2Push_02_Stage1RibbonPush` (`Part1E`/`Part1F`) onto `(fb, pre, st0, hExt)` with
arbitrary positive `ε_max : κ → ℝ`, instantiating `symFam` via `pre.build_sym`, proving
`hW₂_env_small_fine` via `swarmW13_hasControlDiameter_starUnion3`, and fixing an open neighborhood
`V_fix l ⊇ swarmV5FinalM2KChart fb l` while avoiding `swarmV5FinalM2AllChartWCore fb` outside it.
All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section FinalStage1Push

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Output of Stage 1 multi-sphere ribbon push-off (`W₁ ↦ W₂`) with user-prescribed `ε_sym ≤ ε_max`. -/
structure SwarmV5FinalStage1Push
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (ε_max : fb.B.S3.S.κ → ℝ) where
  ε_sym : fb.B.S3.S.κ → ℝ
  hε_pos : ∀ k, 0 < ε_sym k
  hε_le : ∀ k, ε_sym k ≤ 1 / 64
  hε_le_ηM : ∀ k, ε_sym k ≤ pre.ηM_sym k / 2
  hε_le_max : ∀ k, ε_sym k ≤ ε_max k
  symFam : SwarmV5FinalSymSphereFamily fb pre.C_par pre.MA_par pre.MB_par pre.ηM_sym pre.x_sym ε_sym
  W₂ : ∀ l, CInfFramedDisc (fb.B.S3.S.b_W l)
  V_fix : fb.B.S3.S.κ → Set (Euc 2)
  hVf_open : ∀ l, IsOpen (V_fix l)
  hKc_sub : ∀ l, swarmV5FinalM2KChart fb l ⊆ V_fix l
  hVf_core : ∀ l (x : ClosedD2), x.1 ∈ V_fix l → (W₂ l).core x = (fb.B.S3.S.whitney l).core x
  hVf_map_open : ∀ l (u : Euc 2), u ∈ V_fix l → u ∈ OpenD2 →
    discCoreMap4D (W₂ l) u = discCoreMap4D (fb.B.S3.S.whitney l) u
  hW₂_bij : ∀ l (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((W₂ l).extMap (handleToEuc4 p)) ∘ (W₂ l).extMap) (handleToEuc4 p))
  hW₂_band_eq : ∀ l (p : StandardHandle), fb.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖ →
    (W₂ l).framing p = (fb.B.S3.S.whitney l).framing p
  hW₂_rng_sub : ∀ l, Set.range (W₂ l).framing ⊆
    Set.range (fb.B.S3.S.whitney l).framing ∪
      ⋃ k ∈ {k : fb.B.S3.S.κ | (Set.range (fb.B.S3.S.whitney l).framing ∩ pre.closedEnvelope k).Nonempty},
        pre.closedEnvelope k
  hW₂_env_small_fine : ∀ l, HasControlDiameter r
    (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega))
    (Set.range (W₂ l).framing ∪ pre.closedEnvelope l)
  hW₂_lf : LocallyFinite fun l => Set.range (W₂ l).framing
  hW₂_sym_clear : ∀ l k (x : ClosedD2) (u : SphereS2),
    (symFam.sph k).sphere.core u = (W₂ l).core x → l = k ∧ x = pre.x_sym k ∧ u = symHitPole
  hW₂_sym_hit : ∀ k, (W₂ k).core (pre.x_sym k) = pre.sym_q k
  hW₂_sym_tr : ∀ k, IsManifoldTransverseAt 4 (discCoreMap4D (W₂ k))
    (swarmV5SphereCoreAt (symFam.sph k).sphere symHitPole) (pre.x_sym k).1 0
  hW₂_central_collar : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < 1 →
    (W₂ l).core x ∉ (fb.B.S3.S.outerCollar l).collarMap '' outerCollarClosedHalf
  hW₂_foreign_collar : ∀ l m, l ≠ m →
    Disjoint (Set.range (W₂ l).core) (Set.range (fb.B.S3.S.outerCollar m).collarMap)
  hW₂_allChart_avoid : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < fb.B.S3.bandStart l →
    x.1 ∉ swarmV5FinalM2KChart fb l → (W₂ l).core x ∉ swarmV5FinalM2AllChartWCore fb
  hW₂_bodyPunc_avoid : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < fb.B.S3.bandStart l →
    x.1 ∉ swarmV5FinalM2KChart fb l → (W₂ l).core x ∉ ⋃ m, swarmV5FinalM2BodySet fb m
  hW₂_outer_meridian_disj : ∀ k l (b : Bool),
    Disjoint (Set.range (W₂ l).core)
      (fb.B.S3.pkg.rawMeridianFraming k b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  hW₂_band_self_avoid : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < fb.B.S3.bandStart l →
    (W₂ l).core x ∉ (fb.B.S3.S.whitney l).framing '' {p : StandardHandle | fb.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖}
  hW₂_outer_clear : ∀ k l, k ≠ l →
    Disjoint ((W₂ k).core '' {x : ClosedD2 | fb.B.S3.bandStart k ≤ ‖(x : Euc 2)‖})
      (Set.range (W₂ l).framing)
  hW₂_self_central : ∀ l (x y : ClosedD2), x ≠ y → (W₂ l).core x = (W₂ l).core y →
    ‖(x : Euc 2)‖ < fb.B.S3.bandStart l ∧ ‖(y : Euc 2)‖ < fb.B.S3.bandStart l ∧
      x.1 ∉ swarmV5FinalM2KChart fb l ∧ y.1 ∉ swarmV5FinalM2KChart fb l

set_option maxHeartbeats 3600000 in
/-- **Main Stage 1 Theorem (`swarmV5FinalM2_exists_stage1Push`)**:
Given `(fb, pre, st0, hExt)` and ANY positive `ε_max : κ → ℝ`, constructs `SwarmV5FinalStage1Push fb pre ε_max`
directly via `pre.build_sym` and `#48`'s compiled `Part1E`/`Part1F` single-hit ribbon push-off. -/
theorem swarmV5FinalM2_exists_stage1Push
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (st0 : SwarmV5FinalStep0W fb pre)
    (hM_neck0 : ∀ k (side : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 →
      (if side then (pre.MB_par k).core else (pre.MA_par k).core) u ∉ (pre.C_par k).scaledEmbed '' symNeckSet 0)
    (hW_neck0 : ∀ k l (x : ClosedD2) (q : SphereS2), 1 / 64 ≤ symRadSqB q.1 → 1 / 64 ≤ symRadSqA q.1 →
      (fb.B.S3.S.whitney l).core x = (pre.C_par k).scaledEmbed (symCore 0 q.1) → l = k ∧ x = pre.x_sym k ∧ q = symHitPole)
    (hM_forRib : ∀ k l, k ≠ l → Disjoint (Set.range (pre.MA_par k).framing ∪ Set.range (pre.MB_par k).framing)
      ((pre.C_par l).scaledEmbed '' (symRibBoxB ∪ symRibBoxA)))
    (ε_max : fb.B.S3.S.κ → ℝ) (hεmax_pos : ∀ k, 0 < ε_max k) :
    Nonempty (SwarmV5FinalStage1Push fb pre ε_max) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  obtain ⟨st⟩ := swarmV5FinalM2_exists_stage1LocalSetup fb pre st0 hM_neck0
  let κ := fb.B.S3.S.κ
  let W₀ : ∀ l : κ, CInfFramedDisc (fb.B.S3.S.b_W l) := fb.B.S3.S.whitney
  let W₁ : ∀ l : κ, CInfFramedDisc (fb.B.S3.S.b_W l) := st0.W₁
  let bS : κ → ℝ := fb.B.S3.bandStart
  let Hits := swarmV5FinalM2Stage1Hits st0
  let ModS : Set SphereS2 := swarmV5FinalM2ModelSphereSet
  have hModS_cpt : IsCompact ModS := swarmV5FinalM2_isCompact_modelSphereSet
  have hParFraming_mem_env : ∀ (k : κ) (s : Bool) (p : StandardHandle),
      (swarmV5FinalM2ParDisc pre k s).framing p ∈ pre.closedEnvelope k := fun k s p => by
    cases s
    · exact Or.inl (Or.inl ⟨p, rfl⟩)
    · exact Or.inl (Or.inr ⟨p, rfl⟩)
  have hW1_lf : LocallyFinite fun l : κ => Set.range (W₁ l).framing :=
    fb.B.S3.S.whitney_lf.subset st0.hsub
  have hW1_neck0 : ∀ k l (x : ClosedD2) (q : SphereS2), q ∈ ModS →
      (W₁ l).core x = (pre.C_par k).scaledEmbed (symCore 0 q.1) →
      l = k ∧ x = pre.x_sym k ∧ q = symHitPole := by
    intro k l x q hq hEq
    by_cases hxb : bS l ≤ ‖(x : Euc 2)‖
    · have h0 : (W₁ l).core x = (W₀ l).core x :=
        st0.hband_eq l (x, ⟨0, mem_closedBall_self zero_le_one⟩) hxb
      exact hW_neck0 k l x q hq.1 hq.2 (h0.symm.trans hEq)
    · push Not at hxb
      by_cases hxK : x.1 ∈ swarmV5FinalM2KChart fb l
      · have h0 : (W₁ l).core x = (W₀ l).core x := st0.hVf_core l x (st0.hKc_sub l hxK)
        exact hW_neck0 k l x q hq.1 hq.2 (h0.symm.trans hEq)
      · exfalso
        exact st0.hcl_avoid l x hxb hxK (Or.inl (Or.inr (Set.mem_iUnion.mpr
          ⟨k, symCore 0 q.1, Or.inr ⟨q, hq, rfl⟩, hEq.symm⟩)))
  let OwnCond (k l : κ) (h : Hits l) (ε : ℝ) : Prop :=
    4 * ε ≤ min (pre.ηM_sym k * (st.D_hit l h).ρ_cap) (1 / 4) ∧
    Disjoint ((W₁ l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (st.D_hit l h).r_h})
      ((pre.C_par k).scaledEmbed '' symNeckSet ε) ∧
    Disjoint ((W₁ l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (st.D_hit l h).r_h})
      ((swarmV5FinalM2ParDisc pre k (!h.1.2.1)).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k}) ∧
    Disjoint ((swarmV5FinalM2ParDisc pre k h.1.2.1).framing ''
        {p : StandardHandle | p.1.1 ∈ (st.D_hit l h).K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(p.2 : Euc 2)‖ ≤ (st.D_hit l h).ρ_tube})
      ((pre.C_par k).scaledEmbed '' symNeckSet ε) ∧
    Disjoint ((swarmV5FinalM2ParDisc pre k h.1.2.1).framing ''
        {p : StandardHandle | p.1.1 ∈ (st.D_hit l h).K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ (st.D_hit l h).ρ_tube})
      ((swarmV5FinalM2ParDisc pre k (!h.1.2.1)).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k}) ∧
    Disjoint ((swarmV5FinalM2ParDisc pre k h.1.2.1).framing ''
        {p : StandardHandle | p.1.1 ∈ (st.D_hit l h).K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ (st.D_hit l h).ρ_tube})
      ((swarmV5FinalM2ParDisc pre k h.1.2.1).framing ''
        {p : StandardHandle | p.1.1 ∉ (st.D_hit l h).K_u_big ∧ ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k})
  let SymShell (k : κ) (ε : ℝ) (S : Set SphereS2) : Set M :=
    (pre.MA_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
    (pre.MB_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
    (pre.C_par k).scaledEmbed '' ((fun q : SphereS2 => symCore ε q.1) '' S)
  let ForCond (k l : κ) (h : Hits l) (ε : ℝ) : Prop :=
    Disjoint ((st.D_hit l h).Supp01 ∪ (W₁ l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (st.D_hit l h).r_h})
      (SymShell k ε ModS)
  let OutCond (k l : κ) (ε : ℝ) : Prop :=
    Disjoint ((W₁ l).core '' {x : ClosedD2 | ∀ h : Hits l, (st.D_hit l h).r_h ≤ ‖(x : Euc 2) - h.1.2.2.1.1‖})
      (SymShell k ε (ModS ∩ swarmV5M2SymPoleOpenNbhdᶜ))
  -- 1. Choose uniform `ε_sym k ∈ (0, min (ε_max k) (min (1/64) (ηM_sym k / 2))]`
  have hEps_ex : ∀ k : κ, ∃ ε : ℝ,
      0 < ε ∧ ε ≤ 1 / 64 ∧ ε ≤ pre.ηM_sym k / 2 ∧ ε ≤ ε_max k ∧
      (∀ (l : κ) (h : Hits l), h.1.1 = k → OwnCond k l h ε) ∧
      Disjoint ((pre.MB_par k).framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k})
        ((pre.C_par k).scaledEmbed '' symRibBoxB) ∧
      Disjoint ((pre.MA_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k})
        ((pre.C_par k).scaledEmbed '' symRibBoxB) ∧
      Disjoint ((pre.MA_par k).framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k})
        ((pre.C_par k).scaledEmbed '' symRibBoxA) ∧
      Disjoint ((pre.MB_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k})
        ((pre.C_par k).scaledEmbed '' symRibBoxA) ∧
      (∀ (l : κ) (h : Hits l), h.1.1 ≠ k → ForCond k l h ε) ∧
      (∀ (l : κ), OutCond k l ε) := by
    intro k
    have hdiv_le : ∀ {ε ρ : ℝ}, ε ≤ pre.ηM_sym k * ρ → ε / pre.ηM_sym k ≤ ρ := fun h =>
      (div_le_iff₀ (pre.hηM_pos k)).mpr (by rw [mul_comm]; exact h)
    let NearL : Set κ := {l : κ | (pre.closedEnvelope k ∩ Set.range (W₁ l).framing).Nonempty}
    have hNearL_fin : NearL.Finite := swarmV5M2_locallyFinite_finite_inter_compact hW1_lf (st.hEnv_cpt k)
    let NearK' : Set κ := {k' : κ | (pre.closedEnvelope k ∩ pre.closedEnvelope k').Nonempty}
    have hNearK'_fin : NearK'.Finite := swarmV5M2_locallyFinite_finite_inter_compact pre.env_lf (st.hEnv_cpt k)
    let RelL : Set κ := NearL ∪ ⋃ k' ∈ NearK', {l : κ | (pre.closedEnvelope k' ∩ Set.range (W₁ l).framing).Nonempty}
    have hRelL_fin : RelL.Finite := hNearL_fin.union
      (hNearK'_fin.biUnion fun k' _ => swarmV5M2_locallyFinite_finite_inter_compact hW1_lf (st.hEnv_cpt k'))
    have hRibB_cl : IsClosed ((pre.C_par k).scaledEmbed '' symRibBoxB) :=
      (isCompact_symRibBoxB.image_of_continuousOn
        ((OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)).smooth_on.continuousOn.mono
          symRibBoxB_subset_ball4)).isClosed
    have hRibA_cl : IsClosed ((pre.C_par k).scaledEmbed '' symRibBoxA) :=
      (isCompact_symRibBoxA.image_of_continuousOn
        ((OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)).smooth_on.continuousOn.mono
          symRibBoxA_subset_ball4)).isClosed
    have hHalf_cpt : IsCompact {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 1 / 2} :=
      (isClosed_le continuous_subtype_val.norm continuous_const).isCompact
    obtain ⟨ρ_b1, hρb1_pos, _, hρb1⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2 (pre.MB_par k)
      hHalf_cpt hRibB_cl fun u hu ⟨z, hz, hEq⟩ =>
        pre.M_int_avoid_neck_rib k true (1 / 64) (by norm_num) le_rfl u hu ⟨z, Or.inl (Or.inr hz), hEq⟩
    obtain ⟨ρ_b2, hρb2_pos, _, hρb2⟩ := swarmV5M2_disc_tube_avoid_closed_univ (pre.MA_par k) hRibB_cl fun u ⟨z, hz, hEq⟩ => by
      by_cases hu : ‖(u : Euc 2)‖ ≤ 1 / 2
      · exact pre.M_int_avoid_neck_rib k false (1 / 64) (by norm_num) le_rfl u hu ⟨z, Or.inl (Or.inr hz), hEq⟩
      · push Not at hu
        let p0 : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hcol : (pre.MA_par k).core u = (pre.C_par k).scaledEmbed (symFlatMeridianA (pre.ηM_sym k) p0) :=
          pre.hMA_col k p0 (by linarith)
        rw [hcol] at hEq
        let oc := OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)
        have hzeq := oc.injective (symRibBoxB_subset_ball4 hz)
          (swarmV5M2_symFlat_core_mem_ball4 (pre.ηM_sym k) u).2 hEq
        exact (swarmV5M2_symFlat_core_avoid_rib_pole (pre.ηM_sym k) u).2.1 (hzeq ▸ hz)
    obtain ⟨ρ_b3, hρb3_pos, _, hρb3⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2 (pre.MA_par k)
      hHalf_cpt hRibA_cl fun u hu ⟨z, hz, hEq⟩ =>
        pre.M_int_avoid_neck_rib k false (1 / 64) (by norm_num) le_rfl u hu ⟨z, Or.inr hz, hEq⟩
    obtain ⟨ρ_b4, hρb4_pos, _, hρb4⟩ := swarmV5M2_disc_tube_avoid_closed_univ (pre.MB_par k) hRibA_cl fun u ⟨z, hz, hEq⟩ => by
      by_cases hu : ‖(u : Euc 2)‖ ≤ 1 / 2
      · exact pre.M_int_avoid_neck_rib k true (1 / 64) (by norm_num) le_rfl u hu ⟨z, Or.inr hz, hEq⟩
      · push Not at hu
        let p0 : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hcol : (pre.MB_par k).core u = (pre.C_par k).scaledEmbed (symFlatMeridianB (pre.ηM_sym k) p0) :=
          pre.hMB_col k p0 (by linarith)
        rw [hcol] at hEq
        let oc := OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)
        have hzeq := oc.injective (symRibBoxA_subset_ball4 hz)
          (swarmV5M2_symFlat_core_mem_ball4 (pre.ηM_sym k) u).1 hEq
        exact (swarmV5M2_symFlat_core_avoid_rib_pole (pre.ηM_sym k) u).1.1 (hzeq ▸ hz)
    let ε_b : ℝ := min (min (min (1 / 64) (pre.ηM_sym k / 2)) (ε_max k))
      (pre.ηM_sym k * min (min ρ_b1 ρ_b2) (min ρ_b3 ρ_b4))
    have hεb_pos : 0 < ε_b :=
      lt_min (lt_min (lt_min (by norm_num) (half_pos (pre.hηM_pos k))) (hεmax_pos k))
        (mul_pos (pre.hηM_pos k) (lt_min (lt_min hρb1_pos hρb2_pos) (lt_min hρb3_pos hρb4_pos)))
    have hεL_ex : ∀ l : κ, ∃ ε_l : ℝ, 0 < ε_l ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ ε_l →
        (∀ h : Hits l, h.1.1 = k → OwnCond k l h ε) ∧
        (∀ h : Hits l, h.1.1 ≠ k → ForCond k l h ε) ∧ OutCond k l ε := by
      intro l
      let K_out_dom : Set ClosedD2 := {x : ClosedD2 | ∀ h : Hits l, (st.D_hit l h).r_h ≤ ‖(x : Euc 2) - h.1.2.2.1.1‖}
      have hKout_cl : IsClosed K_out_dom := by
        have : K_out_dom = ⋂ h : Hits l, {x : ClosedD2 | (st.D_hit l h).r_h ≤ ‖(x : Euc 2) - h.1.2.2.1.1‖} := by
          ext x; simp [K_out_dom]
        rw [this]; exact isClosed_iInter fun h => isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm
      have hKout_img_cl : IsClosed ((W₁ l).core '' K_out_dom) :=
        (hKout_cl.isCompact.image (W₁ l).core.continuous).isClosed
      obtain ⟨ρ_dA, hρdA_pos, _, hρdA⟩ := swarmV5M2_disc_tube_avoid_closed_univ (pre.MA_par k) hKout_img_cl
        fun u ⟨x, hxOut, hxEq⟩ => by
          have hmem : (k, false, x, u) ∈ Hits l := hxEq
          have hle := hxOut ⟨(k, false, x, u), hmem⟩
          simp only [sub_self, norm_zero] at hle; linarith [(st.D_hit l ⟨(k, false, x, u), hmem⟩).r_h_pos]
      obtain ⟨ρ_dB, hρdB_pos, _, hρdB⟩ := swarmV5M2_disc_tube_avoid_closed_univ (pre.MB_par k) hKout_img_cl
        fun u ⟨x, hxOut, hxEq⟩ => by
          have hmem : (k, true, x, u) ∈ Hits l := hxEq
          have hle := hxOut ⟨(k, true, x, u), hmem⟩
          simp only [sub_self, norm_zero] at hle; linarith [(st.D_hit l ⟨(k, true, x, u), hmem⟩).r_h_pos]
      have hPc_cpt : IsCompact (ModS ∩ swarmV5M2SymPoleOpenNbhdᶜ) :=
        hModS_cpt.inter_right isOpen_swarmV5M2SymPoleOpenNbhd.isClosed_compl
      obtain ⟨ε_dP, hεdP_pos, hεdP⟩ := swarmV5M2_exists_eps_avoid_symCore_on_compact
        (pre.C_par k) (pre.hR_par k) hPc_cpt hKout_img_cl (by
          rw [Set.disjoint_left]; rintro _ ⟨x, _, rfl⟩ ⟨_, ⟨q, ⟨hqM, hqnot⟩, rfl⟩, hEq⟩
          have huniq := hW1_neck0 k l x q hqM hEq.symm
          exact hqnot (huniq.2.2 ▸ symHitPole_mem_swarmV5M2SymPoleOpenNbhd))
      have hPerHit : ∀ h : Hits l, ∃ ε_h : ℝ, 0 < ε_h ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ ε_h →
          (h.1.1 = k → OwnCond k l h ε) ∧ (h.1.1 ≠ k → ForCond k l h ε) := by
        intro h
        let Wball : Set M := (W₁ l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (st.D_hit l h).r_h}
        have hWball_cl : IsClosed Wball :=
          ((isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const).isCompact.image
            (W₁ l).core.continuous).isClosed
        by_cases hkEq : h.1.1 = k
        · let D := st.D_hit l h
          have hMcore_cl : IsClosed ((swarmV5FinalM2ParDisc pre h.1.1 h.1.2.1).framing ''
              {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube}) :=
            (((D.K_u_core_cpt.isClosed.preimage (continuous_subtype_val.comp continuous_fst)).inter
              (isClosed_le (continuous_subtype_val.comp continuous_snd).norm continuous_const)).isCompact.image
              (swarmV5FinalM2ParDisc pre h.1.1 h.1.2.1).framing.continuous).isClosed
          have hMint_cl : IsClosed ((swarmV5FinalM2ParDisc pre h.1.1 h.1.2.1).framing ''
              {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube}) :=
            (((D.K_u_core_cpt.isClosed.preimage (continuous_subtype_val.comp continuous_fst)).inter
              ((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
                (isClosed_le (continuous_subtype_val.comp continuous_snd).norm continuous_const))).isCompact.image
              (swarmV5FinalM2ParDisc pre h.1.1 h.1.2.1).framing.continuous).isClosed
          obtain ⟨ε_n1, hεn1_pos, hεn1⟩ := swarmW13_exists_eps_avoid_neck (pre.C_par h.1.1) (pre.hR_par h.1.1) hWball_cl
            ((st.hD_avInt l h).mono_right fun _ ⟨z, hz, hEq⟩ => Or.inl ⟨z, Or.inr hz, hEq⟩)
          obtain ⟨ε_n2, hεn2_pos, hεn2⟩ := swarmW13_exists_eps_avoid_neck (pre.C_par h.1.1) (pre.hR_par h.1.1) hMint_cl
            ((st.hD_mintInt l h).mono_right fun _ ⟨z, hz, hEq⟩ => Or.inl ⟨z, Or.inr hz, hEq⟩)
          have hW_disj_opp : ∀ u : ClosedD2, (swarmV5FinalM2ParDisc pre h.1.1 (!h.1.2.1)).core u ∉ Wball := fun u hmem =>
            Set.disjoint_left.mp (st.hD_avInt l h) hmem
              (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨u, rfl⟩))))))))
          have hMcore_disj_opp : ∀ u : ClosedD2, (swarmV5FinalM2ParDisc pre h.1.1 (!h.1.2.1)).core u ∉
              ((swarmV5FinalM2ParDisc pre h.1.1 h.1.2.1).framing ''
                {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube}) := fun u hmem =>
            Set.disjoint_left.mp (st.hD_coreExtra l h) hmem
              (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨u, rfl⟩)))))))
          have hOutDom_cpt : IsCompact {u : ClosedD2 | u.1 ∉ D.K_u_open} :=
            (D.K_u_open_isOpen.isClosed_compl.preimage continuous_subtype_val).isCompact
          obtain ⟨ρ_1, hρ1_pos, _, hρ1⟩ := swarmV5M2_disc_tube_avoid_closed_univ
            (swarmV5FinalM2ParDisc pre h.1.1 (!h.1.2.1)) hWball_cl hW_disj_opp
          obtain ⟨ρ_2, hρ2_pos, _, hρ2⟩ := swarmV5M2_disc_tube_avoid_closed_univ
            (swarmV5FinalM2ParDisc pre h.1.1 (!h.1.2.1)) hMcore_cl hMcore_disj_opp
          obtain ⟨ρ_3, hρ3_pos, _, hρ3⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2
            (swarmV5FinalM2ParDisc pre h.1.1 h.1.2.1) hOutDom_cpt hMcore_cl
            (fun u hu hmem => Set.disjoint_left.mp D.core_out_disj hmem ⟨u, hu, rfl⟩)
          let ε_h : ℝ := min (min (min (pre.ηM_sym k * D.ρ_cap) (1 / 4) / 4) (min ε_n1 ε_n2))
            (pre.ηM_sym k * min (min ρ_1 ρ_2) ρ_3)
          have hεh_pos : 0 < ε_h :=
            lt_min (lt_min (div_pos (lt_min (mul_pos (pre.hηM_pos k) D.ρ_cap_pos) (by norm_num)) (by norm_num))
              (lt_min hεn1_pos hεn2_pos)) (mul_pos (pre.hηM_pos k) (lt_min (lt_min hρ1_pos hρ2_pos) hρ3_pos))
          refine ⟨ε_h, hεh_pos, fun {ε} hε0 hεle => ⟨fun _ => ?_, fun hne => absurd hkEq hne⟩⟩
          have hdiv1 : ε / pre.ηM_sym k ≤ ρ_1 := hdiv_le ((hεle.trans (min_le_right _ _)).trans (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) (pre.hηM_pos k).le))
          have hdiv2 : ε / pre.ηM_sym k ≤ ρ_2 := hdiv_le ((hεle.trans (min_le_right _ _)).trans (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) (pre.hηM_pos k).le))
          have hdiv3 : ε / pre.ηM_sym k ≤ ρ_3 := hdiv_le ((hεle.trans (min_le_right _ _)).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (pre.hηM_pos k).le))
          have hcap : 4 * ε ≤ min (pre.ηM_sym k * D.ρ_cap) (1 / 4) := by
            have := hεle.trans ((min_le_left _ _).trans (min_le_left _ _)); linarith
          subst hkEq
          refine ⟨hcap,
            hεn1 ε hε0 (hεle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))),
            hρ1.symm.mono_right (Set.image_mono fun p hp => hp.trans hdiv1),
            hεn2 ε hε0 (hεle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))),
            hρ2.symm.mono_right (Set.image_mono fun p hp => hp.trans hdiv2),
            hρ3.symm.mono_right (Set.image_mono fun p hp =>
              And.intro (fun ho => hp.1 (D.K_u_open_sub_big ho)) (hp.2.trans hdiv3))⟩
        · have hUnion_cl : IsClosed ((st.D_hit l h).Supp01 ∪ Wball) := (st.D_hit l h).Supp01_cpt.isClosed.union hWball_cl
          have hUnion_disj_coreEnv : Disjoint ((st.D_hit l h).Supp01 ∪ Wball) (swarmV5FinalM2CoreEnv pre k) := by
            refine Set.disjoint_union_left.mpr ⟨?_, ?_⟩
            · exact (st.hD_avExtra l h).mono_right fun y hy =>
                Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨k, fun heq => hkEq heq.symm, hy⟩)))))))
            · exact (st.hD_avInt l h).mono_right fun y hy =>
                Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨k, fun heq => hkEq heq.symm, hy⟩))))))))
          obtain ⟨ρ_fA, hρfA_pos, _, hρfA⟩ := swarmV5M2_disc_tube_avoid_closed_univ (pre.MA_par k) hUnion_cl
            fun u hmem => Set.disjoint_left.mp hUnion_disj_coreEnv hmem (Or.inl (Or.inl ⟨u, rfl⟩))
          obtain ⟨ρ_fB, hρfB_pos, _, hρfB⟩ := swarmV5M2_disc_tube_avoid_closed_univ (pre.MB_par k) hUnion_cl
            fun u hmem => Set.disjoint_left.mp hUnion_disj_coreEnv hmem (Or.inl (Or.inr ⟨u, rfl⟩))
          obtain ⟨ε_fS, hεfS_pos, hεfS⟩ := swarmV5M2_exists_eps_avoid_symCore_on_compact
            (pre.C_par k) (pre.hR_par k) hModS_cpt hUnion_cl (hUnion_disj_coreEnv.mono_right (by
              rintro _ ⟨_, ⟨q, hqM, rfl⟩, rfl⟩
              exact Or.inr ⟨symCore 0 q.1,
                swarmV5FinalM2_symCore0_mem_univBox q (by linarith [hqM.1]) (by linarith [hqM.2]), rfl⟩))
          refine ⟨min ε_fS (pre.ηM_sym k * min ρ_fA ρ_fB),
            lt_min hεfS_pos (mul_pos (pre.hηM_pos k) (lt_min hρfA_pos hρfB_pos)),
            fun {ε} hε0 hεle => ⟨fun hEq => absurd hEq hkEq, fun _ => ?_⟩⟩
          have hdivA : ε / pre.ηM_sym k ≤ ρ_fA := hdiv_le ((hεle.trans (min_le_right _ _)).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (pre.hηM_pos k).le))
          have hdivB : ε / pre.ηM_sym k ≤ ρ_fB := hdiv_le ((hεle.trans (min_le_right _ _)).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (pre.hηM_pos k).le))
          refine Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨
            hρfA.symm.mono_right (Set.image_mono fun p hp => hp.trans hdivA),
            hρfB.symm.mono_right (Set.image_mono fun p hp => hp.trans hdivB)⟩,
            hεfS hε0 (hεle.trans (min_le_left _ _))⟩
      choose ε_hit hεhit_pos hεhit_spec using hPerHit
      let _ : Fintype (Hits l) := (st.hHits_fin l).fintype
      let ε_d : ℝ := min ε_dP (pre.ηM_sym k * min ρ_dA ρ_dB)
      have hεd_pos : 0 < ε_d := lt_min hεdP_pos (mul_pos (pre.hηM_pos k) (lt_min hρdA_pos hρdB_pos))
      obtain ⟨hmin_pos, hmin_le_d, hmin_le_h⟩ := swarmV5M2_finset_fold_min_pos ε_d ε_hit hεd_pos hεhit_pos
      refine ⟨Finset.univ.fold min ε_d ε_hit, hmin_pos, fun {ε} hε0 hεle => ⟨
        fun h hk => (hεhit_spec h hε0 (hεle.trans (hmin_le_h h))).1 hk,
        fun h hk => (hεhit_spec h hε0 (hεle.trans (hmin_le_h h))).2 hk, ?_⟩⟩
      have hle_d : ε ≤ ε_d := hεle.trans hmin_le_d
      have hdivA : ε / pre.ηM_sym k ≤ ρ_dA := hdiv_le ((hle_d.trans (min_le_right _ _)).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (pre.hηM_pos k).le))
      have hdivB : ε / pre.ηM_sym k ≤ ρ_dB := hdiv_le ((hle_d.trans (min_le_right _ _)).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (pre.hηM_pos k).le))
      refine Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨
        hρdA.symm.mono_right (Set.image_mono fun p hp => hp.trans hdivA),
        hρdB.symm.mono_right (Set.image_mono fun p hp => hp.trans hdivB)⟩,
        hεdP hε0 (hle_d.trans (min_le_left _ _))⟩
    choose ε_L hεL_pos hεL_spec using hεL_ex
    let _ : Fintype RelL := hRelL_fin.fintype
    obtain ⟨hmin_pos, hmin_le_b, hmin_le_L⟩ :=
      swarmV5M2_finset_fold_min_pos ε_b (fun l : RelL => ε_L l.1) hεb_pos (fun l => hεL_pos l.1)
    let ε : ℝ := Finset.univ.fold min ε_b (fun l : RelL => ε_L l.1)
    have hε0 : 0 < ε := hmin_pos
    have hεle_b : ε ≤ ε_b := hmin_le_b
    have hεle64 : ε ≤ 1 / 64 := hεle_b.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hεleηM : ε ≤ pre.ηM_sym k / 2 := hεle_b.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hεlemax : ε ≤ ε_max k := hεle_b.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hsub_env : SymShell k ε ModS ⊆ pre.closedEnvelope k := by
      rintro y ((⟨p, _, rfl⟩ | ⟨p, _, rfl⟩) | ⟨_, ⟨q, _, rfl⟩, rfl⟩)
      · exact Or.inl (Or.inl ⟨p, rfl⟩)
      · exact Or.inl (Or.inr ⟨p, rfl⟩)
      · exact Or.inr ⟨symCore ε q.1, swarmV5M2_symCore_mem_closedBall2 hε0.le (hεle64.trans (by norm_num)) q, rfl⟩
    have hdivb1 : ε / pre.ηM_sym k ≤ ρ_b1 := hdiv_le ((hεle_b.trans (min_le_right _ _)).trans (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) (pre.hηM_pos k).le))
    have hdivb2 : ε / pre.ηM_sym k ≤ ρ_b2 := hdiv_le ((hεle_b.trans (min_le_right _ _)).trans (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) (pre.hηM_pos k).le))
    have hdivb3 : ε / pre.ηM_sym k ≤ ρ_b3 := hdiv_le ((hεle_b.trans (min_le_right _ _)).trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (pre.hηM_pos k).le))
    have hdivb4 : ε / pre.ηM_sym k ≤ ρ_b4 := hdiv_le ((hεle_b.trans (min_le_right _ _)).trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (pre.hηM_pos k).le))
    refine ⟨ε, hε0, hεle64, hεleηM, hεlemax, ?_,
      hρb1.mono_left (Set.image_mono (by exact fun p hp => And.intro hp.1 (hp.2.trans hdivb1))),
      hρb2.mono_left (Set.image_mono fun p hp => hp.trans hdivb2),
      hρb3.mono_left (Set.image_mono (by exact fun p hp => And.intro hp.1 (hp.2.trans hdivb3))),
      hρb4.mono_left (Set.image_mono fun p hp => hp.trans hdivb4), ?_, ?_⟩
    · intro l h hk
      have hlRel : l ∈ RelL := Or.inl ⟨(W₁ l).core h.1.2.2.1, by
        have hEq : (W₁ l).core h.1.2.2.1 = (swarmV5FinalM2ParDisc pre h.1.1 h.1.2.1).core h.1.2.2.2 := h.2
        rw [hEq, hk]
        exact hParFraming_mem_env k h.1.2.1 (h.1.2.2.2, ⟨0, mem_closedBall_self zero_le_one⟩),
        (W₁ l).range_core_subset ⟨h.1.2.2.1, rfl⟩⟩
      exact (hεL_spec l hε0 (hmin_le_L ⟨l, hlRel⟩)).1 h hk
    · intro l h hk
      by_cases hlRel : l ∈ RelL
      · exact (hεL_spec l hε0 (hmin_le_L ⟨l, hlRel⟩)).2.1 h hk
      · refine (Set.disjoint_union_left.mpr ⟨?_, ?_⟩).mono_right hsub_env
        · refine Set.disjoint_left.mpr fun y hy1 hy2 => hlRel (Or.inr (Set.mem_iUnion₂.mpr ⟨h.1.1, ?_, ?_⟩))
          · refine ⟨y, hy2, ?_⟩
            obtain ⟨p, _, hpEq⟩ := (st.D_hit l h).Supp01_sub hy1
            rw [← hpEq]; exact hParFraming_mem_env h.1.1 h.1.2.1 p
          · refine ⟨(W₁ l).core h.1.2.2.1, ?_, (W₁ l).range_core_subset ⟨h.1.2.2.1, rfl⟩⟩
            have hEq : (W₁ l).core h.1.2.2.1 = (swarmV5FinalM2ParDisc pre h.1.1 h.1.2.1).core h.1.2.2.2 := h.2
            rw [hEq]; exact hParFraming_mem_env h.1.1 h.1.2.1 (h.1.2.2.2, ⟨0, mem_closedBall_self zero_le_one⟩)
        · refine Set.disjoint_left.mpr fun y ⟨x, _, hxEq⟩ hy2 => hlRel (Or.inl ⟨y, hy2, ?_⟩)
          exact (W₁ l).range_core_subset ⟨x, hxEq⟩
    · intro l
      by_cases hlRel : l ∈ RelL
      · exact (hεL_spec l hε0 (hmin_le_L ⟨l, hlRel⟩)).2.2
      · refine Disjoint.mono_right
          ((Set.union_subset_union_right _ (Set.image_mono (Set.image_mono Set.inter_subset_left))).trans hsub_env)
          (Set.disjoint_left.mpr fun y ⟨x, _, hxEq⟩ hy2 =>
            hlRel (Or.inl ⟨y, hy2, (W₁ l).range_core_subset ⟨x, hxEq⟩⟩))
  choose ε_sym hε_pos hε_le hε_le_ηM hε_le_max hEps_a hEps_b1 hEps_b2 hEps_b3 hEps_b4 hEps_c hEps_d using hEps_ex
  -- 2. Instantiate `symFam` directly via `pre.build_sym`!
  let symFam : SwarmV5FinalSymSphereFamily fb pre.C_par pre.MA_par pre.MB_par pre.ηM_sym pre.x_sym ε_sym :=
    Classical.choice (pre.build_sym ε_sym hε_pos hε_le)
  let sym₀ := symFam.sph
  -- 3. Stage 2 finish at every hit `(l, h)` via `Part1F.swarmW13_singleHit_finish{A,B}`
  have hFinish_ex : ∀ (l : κ) (h : Hits l),
      ∃ (Φ_h : SmoothDiffeo4D M) (Supp_h : Set M),
        IsCompact Supp_h ∧
        Supp_h ⊆ (st.D_hit l h).Supp01 ∪ (pre.C_par h.1.1).scaledEmbed '' (Metric.ball (0 : Euc4) 2 ∩ (symRibBoxB ∪ symRibBoxA)) ∧
        Supp_h ⊆ pre.closedEnvelope h.1.1 ∧
        (∀ y : M, y ∉ Supp_h → Φ_h y = y ∧ Φ_h.toHomeomorph.symm y = y) ∧
        (∀ u v : Euc 2, (st.D_hit l h).r_h / 2 < ‖u - h.1.2.2.1.1‖ → ‖u - h.1.2.2.1.1‖ < (st.D_hit l h).r_h → ‖v‖ < 3 / 2 →
          (W₁ l).extMap (euc2ProdToEuc4 (u, (st.D_hit l h).s_thin • v)) ∉ Supp_h) ∧
        (∀ x : ClosedD2, ‖(x : Euc 2) - h.1.2.2.1.1‖ < (st.D_hit l h).r_h →
          ∀ k : κ, Φ_h ((W₁ l).core x) ∉ Set.range (sym₀ k).sphere.core) := by
    intro l ⟨⟨k₀, side, x₀, u₀⟩, hMem⟩
    let h : Hits l := ⟨(k₀, side, x₀, u₀), hMem⟩
    have ha := hEps_a k₀ l h rfl
    have hSupp01_env : (st.D_hit l h).Supp01 ⊆ pre.closedEnvelope k₀ := fun y hy => by
      obtain ⟨p, _, hpEq⟩ := (st.D_hit l h).Supp01_sub hy
      rw [← hpEq]; exact hParFraming_mem_env k₀ side p
    have hBuildFin : ∃ (Φ_h : SmoothDiffeo4D M) (Supp_h : Set M),
        IsCompact Supp_h ∧
        Supp_h ⊆ (st.D_hit l h).Supp01 ∪ (pre.C_par k₀).scaledEmbed '' (Metric.ball (0 : Euc4) 2 ∩ (symRibBoxB ∪ symRibBoxA)) ∧
        (∀ y : M, y ∉ Supp_h → Φ_h y = y ∧ Φ_h.toHomeomorph.symm y = y) ∧
        (∀ u v : Euc 2, (st.D_hit l h).r_h / 2 < ‖u - x₀.1‖ → ‖u - x₀.1‖ < (st.D_hit l h).r_h → ‖v‖ < 3 / 2 →
          (W₁ l).extMap (euc2ProdToEuc4 (u, (st.D_hit l h).s_thin • v)) ∉ Supp_h) ∧
        (∀ x : ClosedD2, ‖(x : Euc 2) - x₀.1‖ < (st.D_hit l h).r_h →
          Φ_h ((W₁ l).core x) ∉ Set.range (sym₀ k₀).sphere.core) := by
      cases side
      · obtain ⟨Φ_h, Supp_h, hcpt, hsub, hout, hann, hclear⟩ := swarmW09C_singleHit_finishA_ball2
          (pre.C_par k₀) (pre.hR_par k₀) (swarmV5FinalM2WeakenW1 st0 l) (pre.MA_par k₀) (pre.MB_par k₀)
          (hε_pos k₀) ((hε_le k₀).trans (by norm_num)) (pre.hηM_pos k₀) (pre.hηM_le1 k₀)
          (fun p hp => pre.hMA_col k₀ p (by linarith)) (fun p hp => pre.hMB_col k₀ p (by linarith))
          (st.D_hit l h) (sym₀ k₀) ha.1
          ((st.hD_avInt l h).mono_right fun _ ⟨z, hz, hEq⟩ => Or.inl ⟨z, Or.inl (Or.inr hz), hEq⟩)
          ha.2.1 ha.2.2.1
          ((st.hD_mintInt l h).mono_right fun _ ⟨z, hz, hEq⟩ => Or.inl ⟨z, Or.inl (Or.inr hz), hEq⟩)
          ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2
          (hEps_b3 k₀) (hEps_b4 k₀)
          (fun u v hlo hhi hv hmem => st.hD_annInt l h u v hlo hhi hv
            (Or.inl (by obtain ⟨z, hz, hEq⟩ := hmem; exact ⟨z, Or.inl (Or.inr hz), hEq⟩)))
        exact ⟨Φ_h, Supp_h, hcpt, hsub.trans (Set.union_subset_union_right _ (Set.image_mono (Set.inter_subset_inter_right _ Set.subset_union_right))),
          hout, hann, hclear⟩
      · obtain ⟨Φ_h, Supp_h, hcpt, hsub, hout, hann, hclear⟩ := swarmW09C_singleHit_finishB_ball2
          (pre.C_par k₀) (pre.hR_par k₀) (swarmV5FinalM2WeakenW1 st0 l) (pre.MA_par k₀) (pre.MB_par k₀)
          (hε_pos k₀) ((hε_le k₀).trans (by norm_num)) (pre.hηM_pos k₀) (pre.hηM_le1 k₀)
          (fun p hp => pre.hMA_col k₀ p (by linarith)) (fun p hp => pre.hMB_col k₀ p (by linarith))
          (st.D_hit l h) (sym₀ k₀) ha.1
          ((st.hD_avInt l h).mono_right fun _ ⟨z, hz, hEq⟩ => Or.inl ⟨z, Or.inl (Or.inl hz), hEq⟩)
          ha.2.1 ha.2.2.1
          ((st.hD_mintInt l h).mono_right fun _ ⟨z, hz, hEq⟩ => Or.inl ⟨z, Or.inl (Or.inl hz), hEq⟩)
          ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2
          (hEps_b1 k₀) (hEps_b2 k₀)
          (fun u v hlo hhi hv hmem => st.hD_annInt l h u v hlo hhi hv
            (Or.inl (by obtain ⟨z, hz, hEq⟩ := hmem; exact ⟨z, Or.inl (Or.inl hz), hEq⟩)))
        exact ⟨Φ_h, Supp_h, hcpt, hsub.trans (Set.union_subset_union_right _ (Set.image_mono (Set.inter_subset_inter_right _ Set.subset_union_left))),
          hout, hann, hclear⟩
    obtain ⟨Φ_h, Supp_h, hcpt, hsub, hout, hann, hclear₀⟩ := hBuildFin
    have hRib_sub_cl2 : (pre.C_par k₀).scaledEmbed '' (Metric.ball (0 : Euc4) 2 ∩ (symRibBoxB ∪ symRibBoxA)) ⊆
        (pre.C_par k₀).scaledEmbed '' Metric.closedBall (0 : Euc4) 2 :=
      Set.image_mono (Set.inter_subset_left.trans Metric.ball_subset_closedBall)
    refine ⟨Φ_h, Supp_h, hcpt, hsub,
      hsub.trans (Set.union_subset hSupp01_env (hRib_sub_cl2.trans Set.subset_union_right)),
      hout, hann, fun x hx k hHit => ?_⟩
    by_cases hkk₀ : k = k₀
    · exact hclear₀ x hx (hkk₀ ▸ hHit)
    · obtain ⟨q, hqEq⟩ := hHit
      have hsym_mem : (sym₀ k).sphere.core q ∈ SymShell k (ε_sym k) ModS := by
        rcases swarmV5M2_symSphere_core_cases (hε_pos k) (pre.hηM_pos k) (sym₀ k) q with hA | hB | ⟨hB, hA, hM⟩
        · exact Or.inl (Or.inl hA)
        · exact Or.inl (Or.inr hB)
        · exact Or.inr ⟨symCore (ε_sym k) q.1, ⟨q, ⟨hB.le, hA.le⟩, rfl⟩, hM.symm⟩
      have hnot_Supp : (sym₀ k).sphere.core q ∉ Supp_h := fun hS => by
        rcases hsub hS with hS01 | hRib
        · exact Set.disjoint_left.mp (hEps_c k l h (Ne.symm hkk₀)) (Or.inl hS01) hsym_mem
        · have hfr : (sym₀ k).sphere.core q ∈ pre.closedEnvelope k :=
            symFam.framing_sub_env k ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
          rcases hfr with hCaps | hCh
          · exact Set.disjoint_left.mp (hM_forRib k k₀ hkk₀) hCaps (Set.image_mono Set.inter_subset_right hRib)
          · exact Set.disjoint_left.mp (pre.C_par_pw hkk₀)
              ((pre.C_par k).scaledEmbed_subset_imgBall (pre.hR_par k).le
                (Set.image_mono (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4)) hCh))
              ((pre.C_par k₀).scaledEmbed_subset_imgBall (pre.hR_par k₀).le
                (Set.image_mono (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4)) (hRib_sub_cl2 hRib)))
      have hWx_eq : (W₁ l).core x = (sym₀ k).sphere.core q := by
        have h1 := congrArg Φ_h.toHomeomorph.symm hqEq.symm
        rw [Φ_h.toHomeomorph.symm_apply_apply, (hout _ hnot_Supp).2] at h1
        exact h1
      exact Set.disjoint_left.mp (hEps_c k l h (Ne.symm hkk₀)) (Or.inr ⟨x, hx.le, hWx_eq⟩) hsym_mem
  choose Φ_hit Supp_hit hSupp_cpt hSupp_sub hSupp_env hΦ_out hAnn_out hIn_clear using hFinish_ex
  have hRib_sub_univ : symRibBoxB ∪ symRibBoxA ⊆ swarmW09CSymRibUnivBox := by
    rintro z (⟨hn, h0, h2, _⟩ | ⟨hn, h2, h0, _⟩)
    · exact ⟨mem_closedBall_zero_iff.mpr hn, Or.inl ⟨by linarith, by linarith⟩⟩
    · exact ⟨mem_closedBall_zero_iff.mpr hn, Or.inr ⟨by linarith, by linarith⟩⟩
  have hSupp_sub_Mrib : ∀ l (h : Hits l),
      Supp_hit l h ⊆ (Set.range (pre.MA_par h.1.1).framing ∪ Set.range (pre.MB_par h.1.1).framing) ∪
        (pre.C_par h.1.1).scaledEmbed '' (Metric.ball (0 : Euc4) 2 ∩ swarmW09CSymRibUnivBox) := by
    rintro l ⟨⟨k₀, side, x₀, u₀⟩, hMem⟩
    refine (hSupp_sub l ⟨(k₀, side, x₀, u₀), hMem⟩).trans
      (Set.union_subset_union (fun y hy => ?_) (Set.image_mono (Set.inter_subset_inter_right _ hRib_sub_univ)))
    obtain ⟨p, _, hpEq⟩ := (st.D_hit l ⟨(k₀, side, x₀, u₀), hMem⟩).Supp01_sub hy
    cases side
    · exact Or.inl ⟨p, hpEq⟩
    · exact Or.inr ⟨p, hpEq⟩
  -- 4. Assemble `W₂ l` via `swarmW13_thin_disc_in_balls` + `swarmW13_piecewise_diffeo_disc`
  have hW₂_ex : ∀ l : κ, ∃ W₂ : CInfFramedDisc (fb.B.S3.S.b_W l),
      (∀ p : StandardHandle, (∀ h : Hits l, 2 * (st.D_hit l h).r_h ≤ ‖(p.1 : Euc 2) - h.1.2.2.1.1‖) →
        W₂.framing p = (W₁ l).framing p) ∧
      (∀ x : ClosedD2, (∃ h : Hits l, ‖(x : Euc 2) - h.1.2.2.1.1‖ < (st.D_hit l h).r_h ∧
        W₂.core x = Φ_hit l h ((W₁ l).core x)) ∨ W₂.core x = (W₁ l).core x) ∧
      Set.range W₂.framing ⊆ Set.range (W₁ l).framing ∪ ⋃ h : Hits l, Supp_hit l h ∧
      (∀ x : ClosedD2, x ≠ pre.x_sym l → ∀ k : κ, W₂.core x ∉ Set.range (sym₀ k).sphere.core) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (W₂.extMap (handleToEuc4 p)) ∘ W₂.extMap) (handleToEuc4 p))) := by
    intro l
    let _ : Fintype (Hits l) := (st.hHits_fin l).fintype
    let N : ℕ := Fintype.card (Hits l)
    let eH : Fin N ≃ Hits l := (Fintype.equivFin (Hits l)).symm
    let c : Fin N → Euc 2 := fun j => (eH j).1.2.2.1.1
    let rad : Fin N → ℝ := fun j => (st.D_hit l (eH j)).r_h
    let sc : Fin N → ℝ := fun j => (st.D_hit l (eH j)).s_thin
    have hrad_pos : ∀ j, 0 < rad j := fun j => (st.D_hit l (eH j)).r_h_pos
    have h2rad_lt_sep : ∀ j, 2 * rad j < st.r_sep l (eH j) := fun j => by
      have := st.hD_rmax l (eH j); linarith [st.hr_sep_pos l (eH j)]
    have h2rad_sub : ∀ j, Metric.ball (c j) (2 * rad j) ⊆ OpenD2 := fun j u hu => by
      rw [mem_ball_zero_iff]
      have h1 : ‖u - c j‖ < st.r_sep l (eH j) :=
        lt_trans (by simpa [Metric.mem_ball, dist_eq_norm] using hu) (h2rad_lt_sep j)
      have h2 := st.hr_sep_band l (eH j)
      have h3 := norm_sub_norm_le u (c j)
      have h4 := fb.B.S3.bandStart_lt_half l
      linarith
    have hpw2 : Pairwise fun i j : Fin N =>
        Disjoint (Metric.ball (c i) (2 * rad i)) (Metric.ball (c j) (2 * rad j)) := fun i j hij => by
      dsimp only; rw [Set.disjoint_left]; intro u hui huj
      have h1 : dist u (c i) < st.r_sep l (eH i) := lt_trans (Metric.mem_ball.mp hui) (h2rad_lt_sep i)
      have h2 : dist u (c j) < st.r_sep l (eH j) := lt_trans (Metric.mem_ball.mp huj) (h2rad_lt_sep j)
      have h3 := st.hr_sep_pw l (eH i) (eH j) (fun h => hij (eH.injective h))
      have htr := dist_triangle (c i) u (c j); rw [dist_comm (c i) u] at htr; linarith
    have hSupp_K : ∀ j, Disjoint (Supp_hit l (eH j)) (stage3WhitneyObstacle P fb.B.S3.S.F') := fun j =>
      ((pre.M_par_avoid_obs (eH j).1.1).union_left
        ((pre.ribBox_avoid_bodyObs (eH j).1.1).mono_right
          (Set.subset_union_left.trans Set.subset_union_left))).mono_left (hSupp_sub_Mrib l (eH j))
    have hOut_clear : ∀ x : ClosedD2, x ≠ pre.x_sym l →
        (∀ j : Fin N, rad j ≤ ‖(x : Euc 2) - c j‖) →
        ∀ k : κ, (W₁ l).core x ∉ Set.range (sym₀ k).sphere.core := by
      intro x hxne hout k ⟨q, hqEq⟩
      have hout' : ∀ h : Hits l, (st.D_hit l h).r_h ≤ ‖(x : Euc 2) - h.1.2.2.1.1‖ := fun h => by
        have h1 := hout (eH.symm h)
        dsimp only [rad, c] at h1; rwa [Equiv.apply_symm_apply] at h1
      rcases swarmV5M2_symSphere_core_cases (hε_pos k) (pre.hηM_pos k) (sym₀ k) q with hA | hB | ⟨hB, hA, hMod⟩
      · exact Set.disjoint_left.mp (hEps_d k l) ⟨x, hout', rfl⟩ (Or.inl (Or.inl (hqEq ▸ hA)))
      · exact Set.disjoint_left.mp (hEps_d k l) ⟨x, hout', rfl⟩ (Or.inl (Or.inr (hqEq ▸ hB)))
      · by_cases hP : q ∈ swarmV5M2SymPoleOpenNbhd
        · rw [swarmV5M2_symCore_eq_zero_of_abs_le (ε_sym k) hP.1.le hP.2.1.le] at hMod
          have huniq := hW1_neck0 k l x q ⟨hB.le, hA.le⟩ (hqEq.symm.trans hMod)
          exact hxne (huniq.1 ▸ huniq.2.1)
        · exact Set.disjoint_left.mp (hEps_d k l) ⟨x, hout', rfl⟩
            (Or.inr ⟨symCore (ε_sym k) q.1, ⟨q, ⟨⟨hB.le, hA.le⟩, hP⟩, rfl⟩, (hqEq.symm.trans hMod).symm⟩)
    obtain ⟨W_thin, _, _, _, _, hlam_core, hWthin_ext, hWthin_core, hWthin_rng, hWthin_out, hWthin_bij⟩ :=
      swarmW13_thin_disc_in_balls (W₁ l) (st0.hbij l) c (fun j => 2 * rad j) sc
        (fun j => by linarith [hrad_pos j]) h2rad_sub hpw2
        (fun j => (st.D_hit l (eH j)).s_thin_pos) (fun j => (st.D_hit l (eH j)).s_thin_le)
    have hAnn_thin : ∀ j (u v : Euc 2), rad j / 2 < ‖u - c j‖ → ‖u - c j‖ < rad j → ‖v‖ < 3 / 2 →
        W_thin.extMap (euc2ProdToEuc4 (u, v)) ∉ Supp_hit l (eH j) := by
      intro j u v hlo hhi hv
      rw [hWthin_ext]
      have h1 : euc4FstCLM (euc2ProdToEuc4 (u, v)) = u := by ext i; fin_cases i <;> rfl
      have h2 : euc4SndCLM (euc2ProdToEuc4 (u, v)) = v := by ext i; fin_cases i <;> rfl
      rw [h1, h2, hlam_core j u (by linarith)]
      exact hAnn_out l (eH j) u v hlo hhi hv
    obtain ⟨W₂', _, hfr_out', hcore_in', hcore_out', hrng', hbij'⟩ := swarmW13_piecewise_diffeo_disc
      W_thin hWthin_bij c rad hrad_pos
      (fun j => (Metric.ball_subset_ball (by linarith [hrad_pos j])).trans (h2rad_sub j))
      (fun i j hij => (hpw2 hij).mono (Metric.ball_subset_ball (by linarith [hrad_pos i]))
        (Metric.ball_subset_ball (by linarith [hrad_pos j])))
      (fun j => Supp_hit l (eH j)) (fun j => Φ_hit l (eH j))
      (fun j => (hSupp_cpt l (eH j)).isClosed) hSupp_K (fun j => hΦ_out l (eH j)) hAnn_thin
    refine ⟨W₂', fun p hp => ?_, fun x => ?_, ?_, fun x hxne k hHit => ?_, hbij'⟩
    · rw [hfr_out' p (fun j => by linarith [hp (eH j), hrad_pos j]), hWthin_out p (fun j => hp (eH j))]
    · by_cases hex : ∃ j : Fin N, ‖(x : Euc 2) - c j‖ < rad j
      · obtain ⟨j, hj⟩ := hex; exact Or.inl ⟨eH j, hj, by rw [hcore_in' j x hj, hWthin_core]⟩
      · push Not at hex; exact Or.inr (by rw [hcore_out' x hex, hWthin_core])
    · refine (hrng'.trans (Set.union_subset_union_left _ hWthin_rng)).trans (Set.union_subset_union_right _ ?_)
      exact Set.iUnion_subset fun j => Set.subset_iUnion (fun h : Hits l => Supp_hit l h) (eH j)
    · by_cases hex : ∃ j : Fin N, ‖(x : Euc 2) - c j‖ < rad j
      · obtain ⟨j, hj⟩ := hex; rw [hcore_in' j x hj, hWthin_core] at hHit
        exact hIn_clear l (eH j) x hj k hHit
      · push Not at hex; rw [hcore_out' x hex, hWthin_core] at hHit
        exact hOut_clear x hxne hex k hHit
  choose W₂ hW₂_fr_out hW₂_core_cases hW₂_rng_supp hW₂_clear hW₂_bij using hW₂_ex
  -- 5. Verify every field of `SwarmV5FinalStage1Push`
  have h2r_lt_sep : ∀ l (h : Hits l), 2 * (st.D_hit l h).r_h < st.r_sep l h := fun l h => by
    have := st.hD_rmax l h; linarith [st.hr_sep_pos l h]
  let V_fix : κ → Set (Euc 2) := fun l => st0.V_fix l ∩ Metric.thickening (st.r_K l) (swarmV5FinalM2KChart fb l)
  have hVf_open : ∀ l, IsOpen (V_fix l) := fun l => (st0.hVf_open l).inter Metric.isOpen_thickening
  have hKc_sub : ∀ l, swarmV5FinalM2KChart fb l ⊆ V_fix l := fun l =>
    Set.subset_inter (st0.hKc_sub l) (Metric.self_subset_thickening (st.hr_K_pos l) _)
  have hVf_core : ∀ l (x : ClosedD2), x.1 ∈ V_fix l → (W₂ l).core x = (W₀ l).core x := by
    intro l x ⟨hx0, hxTh⟩
    obtain ⟨y, hyK, hxy⟩ := Metric.mem_thickening_iff.mp hxTh
    have h1 : (W₂ l).core x = (W₁ l).core x :=
      hW₂_fr_out l (x, ⟨0, mem_closedBall_self zero_le_one⟩) fun h => by
        have hsep := st.hr_sep_K l h y hyK
        have h2r := h2r_lt_sep l h
        have htr := dist_triangle h.1.2.2.1.1 x.1 y
        rw [dist_comm h.1.2.2.1.1 x.1, show dist x.1 h.1.2.2.1.1 = ‖x.1 - h.1.2.2.1.1‖ from dist_eq_norm _ _] at htr
        change 2 * (st.D_hit l h).r_h ≤ ‖x.1 - h.1.2.2.1.1‖
        linarith
    exact h1.trans (st0.hVf_core l x hx0)
  have hVf_map_open : ∀ l (u : Euc 2), u ∈ V_fix l → u ∈ OpenD2 →
      discCoreMap4D (W₂ l) u = discCoreMap4D (W₀ l) u := fun l u huV huO => by
    let uc : ClosedD2 := ⟨u, ball_subset_closedBall huO⟩
    rw [discCoreMap4D_eq_core (W₂ l) uc, discCoreMap4D_eq_core (W₀ l) uc]
    exact hVf_core l uc huV
  have hW₂_band_eq : ∀ l (p : StandardHandle), bS l ≤ ‖(p.1 : Euc 2)‖ → (W₂ l).framing p = (W₀ l).framing p := by
    intro l p hp
    have h1 : (W₂ l).framing p = (W₁ l).framing p := hW₂_fr_out l p fun h => by
      have hsep := st.hr_sep_band l h; have h2r := h2r_lt_sep l h
      have htr := norm_sub_norm_le (p.1 : Euc 2) h.1.2.2.1.1; linarith
    exact h1.trans (st0.hband_eq l p hp)
  have hW₂_rng_sub : ∀ l, Set.range (W₂ l).framing ⊆
      Set.range (W₀ l).framing ∪
        ⋃ k ∈ {k : κ | (Set.range (W₀ l).framing ∩ pre.closedEnvelope k).Nonempty}, pre.closedEnvelope k := fun l =>
    (hW₂_rng_supp l).trans (Set.union_subset_union (st0.hsub l) (Set.iUnion_subset fun h =>
      (hSupp_env l h).trans (Set.subset_biUnion_of_mem (u := fun k => pre.closedEnvelope k)
        ⟨(W₁ l).core h.1.2.2.1, st0.hsub l ((W₁ l).range_core_subset ⟨h.1.2.2.1, rfl⟩),
          by rw [show (W₁ l).core h.1.2.2.1 = (swarmV5FinalM2ParDisc pre h.1.1 h.1.2.1).core h.1.2.2.2 from h.2]
             exact hParFraming_mem_env h.1.1 h.1.2.1 (h.1.2.2.2, ⟨0, mem_closedBall_self zero_le_one⟩)⟩)))
  have hW₂_env_small_fine : ∀ l, HasControlDiameter r
      (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega))
      (Set.range (W₂ l).framing ∪ pre.closedEnvelope l) := fun l => by
    have hsub : Set.range (W₂ l).framing ∪ pre.closedEnvelope l ⊆
        Set.range (W₀ l).framing ∪
          ⋃ k ∈ {k : κ | (Set.range (W₀ l).framing ∩ pre.closedEnvelope k).Nonempty}, pre.closedEnvelope k := by
      refine Set.union_subset (hW₂_rng_sub l) (Set.subset_union_of_subset_right ?_ _)
      exact Set.subset_biUnion_of_mem (u := fun k => pre.closedEnvelope k)
        ⟨pre.sym_q l, (W₀ l).range_core_subset ⟨pre.x_sym l, pre.x_sym_hit l⟩, Or.inr (st.hsymq_mem_cl2 l)⟩
    exact (swarmW13_hasControlDiameter_starUnion3 (fb.W_small_doubleFine l)
      (fun k _ => pre.env_small_doubleFine k)).mono hsub
  have hW₂_sym_hit : ∀ k : κ, (W₂ k).core (pre.x_sym k) = pre.sym_q k := fun k =>
    (hVf_core k (pre.x_sym k) (hKc_sub k (swarmV5FinalM2_xsym_mem_KChart pre k))).trans (pre.x_sym_hit k)
  have hW₂_sym_clear : ∀ l k (x : ClosedD2) (u : SphereS2),
      (sym₀ k).sphere.core u = (W₂ l).core x → l = k ∧ x = pre.x_sym k ∧ u = symHitPole := by
    intro l k x u hEq
    have hx_eq : x = pre.x_sym l := by by_contra hne; exact hW₂_clear l x hne k ⟨u, hEq⟩
    subst hx_eq
    have hEq' : (sym₀ k).sphere.core u = pre.sym_q l := hEq.trans (hW₂_sym_hit l)
    have hkl : l = k := by
      by_contra hne
      have hmem : pre.sym_q l ∈ pre.closedEnvelope k :=
        symFam.framing_sub_env k ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hEq'⟩
      rcases hmem with (hA | hB) | hCh
      · exact Set.disjoint_left.mp (pre.M_par_avoid_corner_W k l false)
          ⟨hA, ⟨pre.x_sym l, pre.x_sym_hit l⟩⟩ (pre.C_par_ball2_sub_corner4 l (st.hsymq_mem_cl2 l))
      · exact Set.disjoint_left.mp (pre.M_par_avoid_corner_W k l true)
          ⟨hB, ⟨pre.x_sym l, pre.x_sym_hit l⟩⟩ (pre.C_par_ball2_sub_corner4 l (st.hsymq_mem_cl2 l))
      · exact Set.disjoint_left.mp (pre.C_par_pw (Ne.symm hne))
          ((pre.C_par k).scaledEmbed_subset_imgBall (pre.hR_par k).le
            (Set.image_mono (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4)) hCh))
          ((pre.C_par l).scaledEmbed_subset_imgBall (pre.hR_par l).le
            (Set.image_mono (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4)) (st.hsymq_mem_cl2 l)))
    subst hkl
    refine ⟨rfl, rfl, ?_⟩
    have hsym_out : pre.x_sym l ∈ {x : ClosedD2 | ∀ h : Hits l, (st.D_hit l h).r_h ≤ ‖(x : Euc 2) - h.1.2.2.1.1‖} :=
      fun h => by
        have h1 := st.hr_sep_K l h (pre.x_sym l).1 (swarmV5FinalM2_xsym_mem_KChart pre l)
        have h2 := h2r_lt_sep l h
        rw [dist_eq_norm, norm_sub_rev] at h1
        linarith [st.hr_K_pos l, (st.D_hit l h).r_h_pos]
    have hW1_sym : (W₁ l).core (pre.x_sym l) = pre.sym_q l :=
      (st0.hVf_core l (pre.x_sym l) (st0.hKc_sub l (swarmV5FinalM2_xsym_mem_KChart pre l))).trans (pre.x_sym_hit l)
    rcases swarmV5M2_symSphere_core_cases (hε_pos l) (pre.hηM_pos l) (sym₀ l) u with hA | hB | ⟨hB, hA, hMod⟩
    · obtain ⟨p, hp, hpe⟩ := hA
      exact False.elim (Set.disjoint_left.mp (hEps_d l l) ⟨pre.x_sym l, hsym_out, hW1_sym⟩
        (Or.inl (Or.inl ⟨p, hp, hpe.trans hEq'⟩)))
    · obtain ⟨p, hp, hpe⟩ := hB
      exact False.elim (Set.disjoint_left.mp (hEps_d l l) ⟨pre.x_sym l, hsym_out, hW1_sym⟩
        (Or.inl (Or.inr ⟨p, hp, hpe.trans hEq'⟩)))
    · by_cases hP : u ∈ swarmV5M2SymPoleOpenNbhd
      · rw [swarmV5M2_symCore_eq_zero_of_abs_le (ε_sym l) hP.1.le hP.2.1.le] at hMod
        exact (hW_neck0 l l (pre.x_sym l) u hB.le hA.le
          ((pre.x_sym_hit l).trans (hEq'.symm.trans hMod))).2.2
      · exact False.elim (Set.disjoint_left.mp (hEps_d l l) ⟨pre.x_sym l, hsym_out, hW1_sym⟩
          (Or.inr ⟨symCore (ε_sym l) u.1, ⟨u, ⟨⟨hB.le, hA.le⟩, hP⟩, rfl⟩, (hEq'.symm.trans hMod).symm⟩))
  have hW₂_sym_tr : ∀ k : κ, IsManifoldTransverseAt 4 (discCoreMap4D (W₂ k))
      (swarmV5SphereCoreAt (sym₀ k).sphere symHitPole) (pre.x_sym k).1 0 := by
    intro k
    have hevW : discCoreMap4D (W₂ k) =ᶠ[𝓝 (pre.x_sym k).1] discCoreMap4D (W₀ k) := by
      have hopen : IsOpen (V_fix k ∩ OpenD2) := (hVf_open k).inter Metric.isOpen_ball
      have hmem : (pre.x_sym k).1 ∈ V_fix k ∩ OpenD2 :=
        ⟨hKc_sub k (swarmV5FinalM2_xsym_mem_KChart pre k),
          mem_ball_zero_iff.mpr ((pre.x_sym_lt_band k).trans ((fb.B.S3.bandStart_lt_half k).trans (by norm_num)))⟩
      filter_upwards [hopen.mem_nhds hmem] with u ⟨huV, huO⟩
      exact hVf_map_open k u huV huO
    have hevS := swarmV5M2_sphereCoreAt_symHitPole_evEq (sym₀ k)
    intro hEq
    have hEq0 : discCoreMap4D (W₀ k) (pre.x_sym k).1 =
        (pre.C_par k).scaledEmbed (symCore 0 (sphereReflectTo symHitPole (sphereS2HemispherePlus 0))) :=
      hevW.self_of_nhds.symm.trans (hEq.trans hevS.self_of_nhds)
    have htr0 := pre.x_sym_transverse k 0 hEq0
    dsimp only [IsManifoldTransverseAt] at htr0 ⊢
    have he_eq : chartAt Euc4 (discCoreMap4D (W₂ k) (pre.x_sym k).1) =
        chartAt Euc4 (discCoreMap4D (W₀ k) (pre.x_sym k).1) := congrArg (chartAt Euc4) hevW.self_of_nhds
    rw [he_eq, (hevW.fun_comp _).fderiv_eq, (hevS.fun_comp _).fderiv_eq]
    exact htr0
  have hPhi_pres : ∀ (l : κ) (h : Hits l) {A_set : Set M},
      Disjoint (Supp_hit l h) A_set → ∀ y : M, Φ_hit l h y ∈ A_set ↔ y ∈ A_set := fun l h _ hdisj y => by
    constructor
    · intro hmem
      have hnot : Φ_hit l h y ∉ Supp_hit l h := fun hS => Set.disjoint_left.mp hdisj hS hmem
      have h1 := (hΦ_out l h _ hnot).2
      rw [(Φ_hit l h).toHomeomorph.symm_apply_apply] at h1; rwa [h1]
    · intro hmem
      have hnot : y ∉ Supp_hit l h := fun hS => Set.disjoint_left.mp hdisj hS hmem
      rwa [(hΦ_out l h y hnot).1]
  have hW1_band_self_avoid : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < bS l →
      (W₁ l).core x ∉ (W₀ l).framing '' {p : StandardHandle | bS l ≤ ‖(p.1 : Euc 2)‖} := by
    intro l x hx hMem
    by_cases hxK : x.1 ∈ swarmV5FinalM2KChart fb l
    · rw [st0.hVf_core l x (st0.hKc_sub l hxK)] at hMem
      obtain ⟨q, hq, hqEq⟩ := hMem
      by_cases hq2 : (q.2 : Euc 2) = 0
      · have hqeq : q = (q.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext hq2)
        have hcore : (W₀ l).core x = (W₀ l).core q.1 := by rw [← hqEq, hqeq]; rfl
        have hne : x ≠ q.1 := fun he => not_le.mpr hx (he ▸ hq)
        exact not_le.mpr (fb.W_self_band_clear l x q.1 hne hcore).2 hq
      · have hpeq := fb.B.S3.band_regular_injective l (x, ⟨0, mem_closedBall_self zero_le_one⟩) q
          (Or.inl rfl) (Or.inr hq) (Or.inr hq2) hqEq.symm
        exact hq2 (congrArg (fun p : StandardHandle => (p.2 : Euc 2)) hpeq.symm)
    · exact st0.hcl_avoid l x hx hxK (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hMem)))))
  have hW₂_band_self_avoid : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < bS l →
      (W₂ l).core x ∉ (W₀ l).framing '' {p : StandardHandle | bS l ≤ ‖(p.1 : Euc 2)‖} := by
    intro l x hx hMem
    rcases hW₂_core_cases l x with ⟨h, _, hEq⟩ | hEq
    · have hd : Disjoint (Supp_hit l h) ((W₀ l).framing '' {p : StandardHandle | bS l ≤ ‖(p.1 : Euc 2)‖}) :=
        ((pre.M_par_avoid_whitney_band h.1.1 l).union_left
          (pre.ribBox_avoid_whitney_band h.1.1 l)).mono_left (hSupp_sub_Mrib l h)
      rw [hEq, hPhi_pres l h hd] at hMem; exact hW1_band_self_avoid l x hx hMem
    · exact hW1_band_self_avoid l x hx (hEq ▸ hMem)
  have hW₂_allChart_avoid : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < bS l →
      x.1 ∉ swarmV5FinalM2KChart fb l → (W₂ l).core x ∉ swarmV5FinalM2AllChartWCore fb := by
    intro l x hx hxK hMem
    have h1 : (W₁ l).core x ∉ swarmV5FinalM2AllChartWCore fb := fun hm =>
      st0.hcl_avoid l x hx hxK (Or.inl (Or.inl (Or.inr hm)))
    rcases hW₂_core_cases l x with ⟨h, _, hEq⟩ | hEq
    · have hd : Disjoint (Supp_hit l h) (swarmV5FinalM2AllChartWCore fb) := by
        refine (Set.disjoint_union_left.mpr ⟨?_, ?_⟩).mono_left (hSupp_sub l h)
        · exact (st.hD_avExtra l h).mono_right Set.subset_union_right
        · rw [Set.disjoint_left]; rintro _ hrib hC
          obtain ⟨m, ⟨y, hy⟩, _⟩ := Set.mem_iUnion.mp hC
          exact (pre.W_avoid_chart_rib_and_Mcollar h.1.1 m y).1 (hy ▸ Set.image_mono Set.inter_subset_right hrib)
      rw [hEq, hPhi_pres l h hd] at hMem; exact h1 hMem
    · exact h1 (hEq ▸ hMem)
  have hW₂_bodyPunc_avoid : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < bS l →
      x.1 ∉ swarmV5FinalM2KChart fb l → (W₂ l).core x ∉ ⋃ m, swarmV5FinalM2BodySet fb m := by
    intro l x hx hxK hMem
    have h1 : (W₁ l).core x ∉ ⋃ m, swarmV5FinalM2BodySet fb m := fun hm =>
      st0.hcl_avoid l x hx hxK (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
    rcases hW₂_core_cases l x with ⟨h, _, hEq⟩ | hEq
    · have hd : Disjoint (Supp_hit l h) (⋃ m, swarmV5FinalM2BodySet fb m) :=
        ((Set.disjoint_iUnion_right.mpr fun m => pre.M_par_avoid_orig_body_punc h.1.1 m).union_left
          ((pre.ribBox_avoid_bodyObs h.1.1).mono_right Set.subset_union_right)).mono_left
            (hSupp_sub_Mrib l h)
      rw [hEq, hPhi_pres l h hd] at hMem; exact h1 hMem
    · exact h1 (hEq ▸ hMem)
  have hW1_of_band_or_K : ∀ l (x : ClosedD2), bS l ≤ ‖(x : Euc 2)‖ ∨ x.1 ∈ swarmV5FinalM2KChart fb l →
      (W₁ l).core x = (W₀ l).core x := fun l x h => h.elim
    (fun hb => st0.hband_eq l (x, ⟨0, mem_closedBall_self zero_le_one⟩) hb)
    (fun hK => st0.hVf_core l x (st0.hKc_sub l hK))
  refine ⟨SwarmV5FinalStage1Push.mk ε_sym hε_pos hε_le hε_le_ηM hε_le_max symFam W₂ V_fix hVf_open hKc_sub
    hVf_core hVf_map_open hW₂_bij hW₂_band_eq hW₂_rng_sub hW₂_env_small_fine
    ((swarmW13_locallyFinite_starUnion fb.B.S3.S.whitney_lf pre.env_lf st.hEnv_cpt).subset hW₂_rng_sub)
    hW₂_sym_clear hW₂_sym_hit hW₂_sym_tr
    (fun l x hx hMem => by
      have h1 : (W₁ l).core x ∉ (fb.B.S3.S.outerCollar l).collarMap '' outerCollarClosedHalf := by
        by_cases hbx : bS l ≤ ‖(x : Euc 2)‖ ∨ x.1 ∈ swarmV5FinalM2KChart fb l
        · rw [hW1_of_band_or_K l x hbx]; exact fb.B.S3.central_core_clear l x hx
        · push Not at hbx
          exact fun hm => st0.hcl_avoid l x hbx.1 hbx.2
            (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hm))))))))
      rcases hW₂_core_cases l x with ⟨h, _, hEq⟩ | hEq
      · have hd := (((pre.M_par_avoid_collar h.1.1 l).union_left
            (pre.ribBox_avoid_collar h.1.1 l)).mono_right
              (Set.image_subset_range (fb.B.S3.S.outerCollar l).collarMap outerCollarClosedHalf)).mono_left
              (hSupp_sub_Mrib l h)
        rw [hEq, hPhi_pres l h hd] at hMem; exact h1 hMem
      · exact h1 (hEq ▸ hMem)
    ) (fun l m hlm => by
      rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hCol
      have h1 : (W₁ l).core x ∉ Set.range (fb.B.S3.S.outerCollar m).collarMap := by
        by_cases hbx : bS l ≤ ‖(x : Euc 2)‖ ∨ x.1 ∈ swarmV5FinalM2KChart fb l
        · rw [hW1_of_band_or_K l x hbx]
          exact fun hm => Set.disjoint_left.mp (fb.B.S3.foreign_core_clear l m hlm) ⟨x, rfl⟩ hm
        · push Not at hbx
          exact fun hm => st0.hcl_avoid l x hbx.1 hbx.2
            (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
              (Set.mem_iUnion₂.mpr ⟨m, Ne.symm hlm, hm⟩)))))))))
      rcases hW₂_core_cases l x with ⟨h, _, hEq⟩ | hEq
      · have hd := ((pre.M_par_avoid_collar h.1.1 m).union_left
            (pre.ribBox_avoid_collar h.1.1 m)).mono_left (hSupp_sub_Mrib l h)
        rw [hEq, hPhi_pres l h hd] at hCol; exact h1 hCol
      · exact h1 (hEq ▸ hCol)
    ) hW₂_allChart_avoid hW₂_bodyPunc_avoid (fun k l b => by
      rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hMer
      have h1 : (W₁ l).core x ∉
          fb.B.S3.pkg.rawMeridianFraming k b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖} := by
        by_cases hbx : bS l ≤ ‖(x : Euc 2)‖ ∨ x.1 ∈ swarmV5FinalM2KChart fb l
        · rw [hW1_of_band_or_K l x hbx]; rintro ⟨p, _, hpEq⟩
          cases b
          · exact Set.disjoint_left.mp (fb.B.hmerA_raw_disj_whitney k l) ⟨p, hpEq⟩ ⟨x, rfl⟩
          · exact Set.disjoint_left.mp (fb.B.hmerB_raw_disj_whitney k l) ⟨p, hpEq⟩ ⟨x, rfl⟩
        · push Not at hbx
          exact fun hm => st0.hcl_avoid l x hbx.1 hbx.2
            (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
              (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨b, hm⟩⟩)))))))
      rcases hW₂_core_cases l x with ⟨h, _, hEq⟩ | hEq
      · have hd := ((pre.M_par_avoid_outer_meridian h.1.1 k b).union_left
            (pre.ribBox_avoid_outer_meridian h.1.1 k b)).mono_left (hSupp_sub_Mrib l h)
        rw [hEq, hPhi_pres l h hd] at hMer; exact h1 hMer
      · exact h1 (hEq ▸ hMer)
    ) hW₂_band_self_avoid (fun k l hkl => by
      rw [Set.disjoint_left]; rintro y ⟨x, hx, rfl⟩ hyL
      have hx0 : (W₂ k).core x = (W₀ k).core x := hW₂_band_eq k (x, ⟨0, mem_closedBall_self zero_le_one⟩) hx
      rw [hx0] at hyL
      rcases hW₂_rng_supp l hyL with hyW1 | hyS
      · exact Set.disjoint_left.mp (fb.W_outer_clear k l hkl) ⟨x, hx, rfl⟩ (st0.hsub l hyW1)
      · obtain ⟨h, hh⟩ := Set.mem_iUnion.mp hyS
        have hd := ((pre.M_par_avoid_whitney_band h.1.1 k).union_left
          (pre.ribBox_avoid_whitney_band h.1.1 k)).mono_left (hSupp_sub_Mrib l h)
        exact Set.disjoint_left.mp hd hh ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hx, rfl⟩
    ) (fun l x y hne hEq => by
      have hband : ‖(x : Euc 2)‖ < bS l ∧ ‖(y : Euc 2)‖ < bS l := by
        by_cases hxb : bS l ≤ ‖(x : Euc 2)‖
        · by_cases hyb : bS l ≤ ‖(y : Euc 2)‖
          · exfalso
            have hx0 := hW₂_band_eq l (x, ⟨0, mem_closedBall_self zero_le_one⟩) hxb
            have hy0 := hW₂_band_eq l (y, ⟨0, mem_closedBall_self zero_le_one⟩) hyb
            linarith [(fb.W_self_band_clear l x y hne (hx0.symm.trans (hEq.trans hy0))).1]
          · push Not at hyb; exfalso
            have hx0 := hW₂_band_eq l (x, ⟨0, mem_closedBall_self zero_le_one⟩) hxb
            exact hW₂_band_self_avoid l y hyb ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hxb, hx0.symm.trans hEq⟩
        · push Not at hxb
          by_cases hyb : bS l ≤ ‖(y : Euc 2)‖
          · exfalso
            have hy0 := hW₂_band_eq l (y, ⟨0, mem_closedBall_self zero_le_one⟩) hyb
            exact hW₂_band_self_avoid l x hxb ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), hyb, hy0.symm.trans hEq.symm⟩
          · push Not at hyb; exact ⟨hxb, hyb⟩
      refine ⟨hband.1, hband.2, ?_, ?_⟩
      · intro hxK
        have hx0 : (W₂ l).core x = (W₀ l).core x := hVf_core l x (hKc_sub l hxK)
        obtain ⟨x', ⟨z, hz, hzx⟩, hxx'⟩ := hxK
        have hxe : x' = x := Subtype.ext hxx'; rw [hxe] at hzx
        have hy_all : (W₂ l).core y ∈ swarmV5FinalM2AllChartWCore fb :=
          Set.mem_iUnion.mpr ⟨l, ⟨x, by rw [← hx0, hEq]⟩, ⟨z, hz, hzx.trans (hx0.symm.trans hEq)⟩⟩
        have hyK : y.1 ∈ swarmV5FinalM2KChart fb l := by
          by_contra hyn; exact hW₂_allChart_avoid l y hband.2 hyn hy_all
        have hy0 : (W₂ l).core y = (W₀ l).core y := hVf_core l y (hKc_sub l hyK)
        exact hne (fb.hQNF_own_inj l x y z hz hzx.symm (by rw [← hy0, ← hEq, hx0, ← hzx]))
      · intro hyK
        have hy0 : (W₂ l).core y = (W₀ l).core y := hVf_core l y (hKc_sub l hyK)
        obtain ⟨y', ⟨z, hz, hzy⟩, hyy'⟩ := hyK
        have hye : y' = y := Subtype.ext hyy'; rw [hye] at hzy
        have hx_all : (W₂ l).core x ∈ swarmV5FinalM2AllChartWCore fb :=
          Set.mem_iUnion.mpr ⟨l, ⟨y, by rw [← hy0, ← hEq]⟩, ⟨z, hz, hzy.trans (hy0.symm.trans hEq.symm)⟩⟩
        have hxK : x.1 ∈ swarmV5FinalM2KChart fb l := by
          by_contra hxn; exact hW₂_allChart_avoid l x hband.1 hxn hx_all
        have hx0 : (W₂ l).core x = (W₀ l).core x := hVf_core l x (hKc_sub l hxK)
        exact hne (fb.hQNF_own_inj l x y z hz (by rw [← hx0, hEq, hy0, ← hzy]) hzy.symm))⟩

end FinalStage1Push

#print axioms swarmV5FinalM2_exists_stage1Push

end Poincare4DModern.Core
