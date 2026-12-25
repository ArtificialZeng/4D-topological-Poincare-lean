import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5M2Push_02A_Stage1LocalSetup

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #64 — Frontier #2 M2 Prover (Module 2): Unconditional Multi-Sphere Ribbon Push-Off (`SwarmV5M2Stage1Push`)

Given ANY `base : SwarmV5PreparedBase_R2 η_fill P A` and ANY `pre : SwarmW13M1PreSymFamily base`,
constructs **100% unconditionally** (`swarmV5M2_exists_stage1Push`, 0 `sorry`, NO extra hypothesis):
1. Uniformly small `ε_sym k ∈ (0, min (1/4) (pre.ηM_sym k / 2)]` across all `k : base.B.S3.S.κ`,
2. Everywhere-regular symmetric contraction 2-spheres
   `sym₀ k : SwarmW13SymContractionSphere (pre.C_par k) (pre.MA_par k) (pre.MB_par k) (ε_sym k) (pre.ηM_sym k)`
   (via `Part1B.swarmW13_build_symContractionSphere`),
3. Globally `C^∞`, everywhere-regular domain-localized pushed Whitney discs `W₁ l`
   (via `Part1E`/`Part1F`) clearing ALL `(sym₀ k).sphere.core` outside `(pre.x_sym k, symHitPole)`
   while preserving `{bandStart l ≤ ‖p.1‖}`, open neighborhoods of `x_q l` and `pre.x_sym l`,
   `HasControlDiameter r (stage4PieceRadius_A3 η_fill)`, `LocallyFinite`, all collar / body /
   puncture / outer-meridian / band clearances, AND zero self-double points in `thickening_l ∪ punc_l`.

All declarations use strictly `[propext, Classical.choice, Quot.sound]` with 0 `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Stage1PushBuilder

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Output of Module 2 (Unconditional Multi-Sphere Ribbon Push-Off, before Module 3–4's fixed-compact
`CrossGeneric_v4` + `cap_whitney_transverse` + full-framing sphere thinning). -/
structure SwarmV5M2Stage1Push
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    (pre : SwarmW13M1PreSymFamily base) where
  ε_sym : base.B.S3.S.κ → ℝ
  hε_pos : ∀ k, 0 < ε_sym k
  hε_le : ∀ k, ε_sym k ≤ 1 / 4
  hε_le_ηM : ∀ k, ε_sym k ≤ pre.ηM_sym k / 2
  sym₀ : ∀ k, SwarmW13SymContractionSphere (pre.C_par k) (pre.MA_par k) (pre.MB_par k)
    (ε_sym k) (pre.ηM_sym k)
  W₁ : ∀ l, CInfFramedDisc (base.B.S3.S.b_W l)
  x_q : base.B.S3.S.κ → ClosedD2
  hx_q_hit : ∀ l, (base.B.S3.S.whitney l).core (x_q l) = base.B.S3.pkg.q l
  hx_q_lt_band : ∀ l, ‖(x_q l : Euc 2)‖ < base.B.S3.bandStart l
  hx_q_uniq : ∀ l m y, (base.B.S3.S.whitney m).core y = base.B.S3.pkg.q l → (m, y) = (l, x_q l)
  r_q : base.B.S3.S.κ → ℝ
  r_s : base.B.S3.S.κ → ℝ
  hr_q_pos : ∀ l, 0 < r_q l
  hr_s_pos : ∀ l, 0 < r_s l
  hW₁_bij : ∀ l (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((W₁ l).extMap (handleToEuc4 p)) ∘ (W₁ l).extMap) (handleToEuc4 p))
  hW₁_band_eq : ∀ l (p : StandardHandle), base.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖ →
    (W₁ l).framing p = (base.B.S3.S.whitney l).framing p
  hW₁_q_ball : ∀ l (p : StandardHandle), ‖(p.1 : Euc 2) - (x_q l).1‖ < r_q l →
    (W₁ l).framing p = (base.B.S3.S.whitney l).framing p
  hW₁_sym_ball : ∀ l (p : StandardHandle), ‖(p.1 : Euc 2) - (pre.x_sym l).1‖ < r_s l →
    (W₁ l).framing p = (base.B.S3.S.whitney l).framing p
  hW₁_rng_sub : ∀ l, Set.range (W₁ l).framing ⊆
    Set.range (base.B.S3.S.whitney l).framing ∪
      ⋃ k ∈ {k : base.B.S3.S.κ | (Set.range (base.B.S3.S.whitney l).framing ∩ pre.closedEnvelope k).Nonempty},
        pre.closedEnvelope k
  hW₁_small : ∀ l, HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range (W₁ l).framing)
  hW₁_lf : LocallyFinite fun l => Set.range (W₁ l).framing
  hW₁_sym_clear : ∀ l k (x : ClosedD2) (u : SphereS2),
    (sym₀ k).sphere.core u = (W₁ l).core x → l = k ∧ x = pre.x_sym k ∧ u = symHitPole
  hW₁_sym_hit : ∀ k, (W₁ k).core (pre.x_sym k) = pre.sym_q k
  hW₁_sym_tr : ∀ k, IsManifoldTransverseAt 4 (discCoreMap4D (W₁ k))
    (swarmV5SphereCoreAt (sym₀ k).sphere symHitPole) (pre.x_sym k).1 0
  hW₁_central_collar : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < 1 →
    (W₁ l).core x ∉ (base.B.S3.S.outerCollar l).collarMap '' outerCollarClosedHalf
  hW₁_foreign_collar : ∀ l m, l ≠ m →
    Disjoint (Set.range (W₁ l).core) (Set.range (base.B.S3.S.outerCollar m).collarMap)
  hW₁_own_bodyPunc : ∀ l (x : ClosedD2),
    (W₁ l).core x ∈ (base.B.S3.pkg.lift l).model.toThickened.thickening ∪
      Set.range (base.B.S3.pkg.lift l).punctureCap.disc.framing →
    (W₁ l).core x = (base.B.S3.S.whitney l).core x
  hW₁_own_body_no_dp : ∀ l (x y : ClosedD2),
    (W₁ l).core x ∈ (base.B.S3.pkg.lift l).model.toThickened.thickening ∪
      Set.range (base.B.S3.pkg.lift l).punctureCap.disc.framing →
    (W₁ l).core y = (W₁ l).core x → y = x
  hW₁_foreign_bodyPunc : ∀ k l, k ≠ l →
    Disjoint (Set.range (W₁ l).core)
      ((base.B.S3.pkg.lift k).model.toThickened.thickening ∪
        Set.range (base.B.S3.pkg.lift k).punctureCap.disc.framing)
  hW₁_outer_meridian_disj : ∀ k l (b : Bool),
    Disjoint (Set.range (W₁ l).core)
      (base.B.S3.pkg.rawMeridianFraming k b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  hW₁_band_self_avoid : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < base.B.S3.bandStart l →
    (W₁ l).core x ∉ (base.B.S3.S.whitney l).framing '' {p : StandardHandle | base.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖}
  hW₁_outer_clear : ∀ k l, k ≠ l →
    Disjoint ((W₁ k).core '' {x : ClosedD2 | base.B.S3.bandStart k ≤ ‖(x : Euc 2)‖})
      (Set.range (W₁ l).framing)
  hW₁_self_central : ∀ l (x y : ClosedD2), x ≠ y → (W₁ l).core x = (W₁ l).core y →
    ‖(x : Euc 2)‖ < base.B.S3.bandStart l ∧ ‖(y : Euc 2)‖ < base.B.S3.bandStart l

set_option maxHeartbeats 3200000 in
/-- **Unconditional Stage 1 Multi-Sphere Ribbon Push-Off (`swarmV5M2_exists_stage1Push`)**:
Proves `Nonempty (SwarmV5M2Stage1Push base pre)` for EVERY `(base, pre)` with 0 `sorry`! -/
theorem swarmV5M2_exists_stage1Push
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    (pre : SwarmW13M1PreSymFamily base) :
    Nonempty (SwarmV5M2Stage1Push base pre) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  obtain ⟨st⟩ := swarmV5M2_exists_stage1LocalSetup base pre
  let κ := base.B.S3.S.κ
  let W₀ : ∀ l : κ, CInfFramedDisc (base.B.S3.S.b_W l) := base.B.S3.S.whitney
  let bS : κ → ℝ := base.B.S3.bandStart
  let Hits := swarmV5M2Stage1Hits base pre
  have hParFraming_mem_env : ∀ (k : κ) (s : Bool) (p : StandardHandle),
      (swarmV5M2ParDisc pre k s).framing p ∈ pre.closedEnvelope k := by
    intro k s p; cases s
    · exact Or.inl (Or.inl ⟨p, rfl⟩)
    · exact Or.inl (Or.inr ⟨p, rfl⟩)
  -- 1. Choose uniform `ε_sym k > 0` for each `k`
  have hEps_ex : ∀ k : κ, ∃ ε : ℝ,
      0 < ε ∧ ε ≤ 1 / 4 ∧ ε ≤ pre.ηM_sym k / 2 ∧
      (∀ (l : κ) (h : Hits l), h.1.1 = k →
        4 * ε ≤ min (pre.ηM_sym k * (st.D_hit l h).ρ_cap) (1 / 4) ∧
        Disjoint ((W₀ l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (st.D_hit l h).r_h})
          ((pre.C_par k).scaledEmbed '' symNeckSet ε) ∧
        Disjoint ((W₀ l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (st.D_hit l h).r_h})
          ((swarmV5M2ParDisc pre k (!h.1.2.1)).framing ''
            {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k}) ∧
        Disjoint ((swarmV5M2ParDisc pre k h.1.2.1).framing ''
            {p : StandardHandle | p.1.1 ∈ (st.D_hit l h).K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧
              ‖(p.2 : Euc 2)‖ ≤ (st.D_hit l h).ρ_tube})
          ((pre.C_par k).scaledEmbed '' symNeckSet ε) ∧
        Disjoint ((swarmV5M2ParDisc pre k h.1.2.1).framing ''
            {p : StandardHandle | p.1.1 ∈ (st.D_hit l h).K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ (st.D_hit l h).ρ_tube})
          ((swarmV5M2ParDisc pre k (!h.1.2.1)).framing ''
            {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k}) ∧
        Disjoint ((swarmV5M2ParDisc pre k h.1.2.1).framing ''
            {p : StandardHandle | p.1.1 ∈ (st.D_hit l h).K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ (st.D_hit l h).ρ_tube})
          ((swarmV5M2ParDisc pre k h.1.2.1).framing ''
            {p : StandardHandle | p.1.1 ∉ (st.D_hit l h).K_u_big ∧ ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k})) ∧
      Disjoint ((pre.MB_par k).framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k})
        ((pre.C_par k).scaledEmbed '' symRibBoxB) ∧
      Disjoint ((pre.MA_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k})
        ((pre.C_par k).scaledEmbed '' symRibBoxB) ∧
      Disjoint ((pre.MA_par k).framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k})
        ((pre.C_par k).scaledEmbed '' symRibBoxA) ∧
      Disjoint ((pre.MB_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k})
        ((pre.C_par k).scaledEmbed '' symRibBoxA) ∧
      (∀ (l : κ) (h : Hits l), h.1.1 ≠ k →
        Disjoint ((st.D_hit l h).Supp01 ∪ (W₀ l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (st.D_hit l h).r_h})
          ((pre.MA_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
           (pre.MB_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
           (pre.C_par k).scaledEmbed '' ((fun q : SphereS2 => symCore ε q.1) '' Set.univ))) ∧
      (∀ (l : κ),
        Disjoint ((W₀ l).core '' {x : ClosedD2 | ∀ h : Hits l, (st.D_hit l h).r_h ≤ ‖(x : Euc 2) - h.1.2.2.1.1‖})
          ((pre.MA_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
           (pre.MB_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
           (pre.C_par k).scaledEmbed '' ((fun q : SphereS2 => symCore ε q.1) '' swarmV5M2SymPoleOpenNbhdᶜ))) := by
    intro k
    have hdiv_le : ∀ {ε ρ : ℝ}, ε ≤ pre.ηM_sym k * ρ → ε / pre.ηM_sym k ≤ ρ := fun h =>
      (div_le_iff₀ (pre.hηM_pos k)).mpr (by rw [mul_comm]; exact h)
    let NearL : Set κ := {l : κ | (pre.closedEnvelope k ∩ Set.range (W₀ l).framing).Nonempty}
    have hNearL_fin : NearL.Finite :=
      swarmV5M2_locallyFinite_finite_inter_compact base.B.S3.S.whitney_lf (st.hEnv_cpt k)
    let NearK' : Set κ := {k' : κ | (pre.closedEnvelope k ∩ pre.closedEnvelope k').Nonempty}
    have hNearK'_fin : NearK'.Finite :=
      swarmV5M2_locallyFinite_finite_inter_compact pre.env_lf (st.hEnv_cpt k)
    let RelL : Set κ := NearL ∪ ⋃ k' ∈ NearK', {l : κ | (pre.closedEnvelope k' ∩ Set.range (W₀ l).framing).Nonempty}
    have hRelL_fin : RelL.Finite := hNearL_fin.union
      (hNearK'_fin.biUnion fun k' _ =>
        swarmV5M2_locallyFinite_finite_inter_compact base.B.S3.S.whitney_lf (st.hEnv_cpt k'))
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
        pre.M_int_avoid_neck_rib k true u hu ⟨z, Or.inl (Or.inr hz), hEq⟩
    obtain ⟨ρ_b2, hρb2_pos, _, hρb2⟩ := swarmV5M2_disc_tube_avoid_closed_univ (pre.MA_par k) hRibB_cl fun u ⟨z, hz, hEq⟩ => by
      by_cases hu : ‖(u : Euc 2)‖ ≤ 1 / 2
      · exact pre.M_int_avoid_neck_rib k false u hu ⟨z, Or.inl (Or.inr hz), hEq⟩
      · push Not at hu
        let p0 : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hcol : (pre.MA_par k).core u = (pre.C_par k).scaledEmbed (symFlatMeridianA (pre.ηM_sym k) p0) :=
          pre.hMA_col k p0 hu.le
        rw [hcol] at hEq
        let oc := OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)
        have hzeq := oc.injective (symRibBoxB_subset_ball4 hz)
          (swarmV5M2_symFlat_core_mem_ball4 (pre.ηM_sym k) u).2 hEq
        exact (swarmV5M2_symFlat_core_avoid_rib_pole (pre.ηM_sym k) u).2.1 (hzeq ▸ hz)
    obtain ⟨ρ_b3, hρb3_pos, _, hρb3⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2 (pre.MA_par k)
      hHalf_cpt hRibA_cl fun u hu ⟨z, hz, hEq⟩ =>
        pre.M_int_avoid_neck_rib k false u hu ⟨z, Or.inr hz, hEq⟩
    obtain ⟨ρ_b4, hρb4_pos, _, hρb4⟩ := swarmV5M2_disc_tube_avoid_closed_univ (pre.MB_par k) hRibA_cl fun u ⟨z, hz, hEq⟩ => by
      by_cases hu : ‖(u : Euc 2)‖ ≤ 1 / 2
      · exact pre.M_int_avoid_neck_rib k true u hu ⟨z, Or.inr hz, hEq⟩
      · push Not at hu
        let p0 : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hcol : (pre.MB_par k).core u = (pre.C_par k).scaledEmbed (symFlatMeridianB (pre.ηM_sym k) p0) :=
          pre.hMB_col k p0 hu.le
        rw [hcol] at hEq
        let oc := OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)
        have hzeq := oc.injective (symRibBoxA_subset_ball4 hz)
          (swarmV5M2_symFlat_core_mem_ball4 (pre.ηM_sym k) u).1 hEq
        exact (swarmV5M2_symFlat_core_avoid_rib_pole (pre.ηM_sym k) u).1.1 (hzeq ▸ hz)
    let ε_b : ℝ := min (min (1 / 4) (pre.ηM_sym k / 2))
      (pre.ηM_sym k * min (min ρ_b1 ρ_b2) (min ρ_b3 ρ_b4))
    have hεb_pos : 0 < ε_b :=
      lt_min (lt_min (by norm_num) (half_pos (pre.hηM_pos k)))
        (mul_pos (pre.hηM_pos k) (lt_min (lt_min hρb1_pos hρb2_pos) (lt_min hρb3_pos hρb4_pos)))
    have hεL_ex : ∀ l : κ, ∃ ε_l : ℝ, 0 < ε_l ∧
        ∀ {ε : ℝ}, 0 < ε → ε ≤ ε_l →
          (∀ h : Hits l, h.1.1 = k →
            4 * ε ≤ min (pre.ηM_sym k * (st.D_hit l h).ρ_cap) (1 / 4) ∧
            Disjoint ((W₀ l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (st.D_hit l h).r_h})
              ((pre.C_par k).scaledEmbed '' symNeckSet ε) ∧
            Disjoint ((W₀ l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (st.D_hit l h).r_h})
              ((swarmV5M2ParDisc pre k (!h.1.2.1)).framing ''
                {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k}) ∧
            Disjoint ((swarmV5M2ParDisc pre k h.1.2.1).framing ''
                {p : StandardHandle | p.1.1 ∈ (st.D_hit l h).K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧
                  ‖(p.2 : Euc 2)‖ ≤ (st.D_hit l h).ρ_tube})
              ((pre.C_par k).scaledEmbed '' symNeckSet ε) ∧
            Disjoint ((swarmV5M2ParDisc pre k h.1.2.1).framing ''
                {p : StandardHandle | p.1.1 ∈ (st.D_hit l h).K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ (st.D_hit l h).ρ_tube})
              ((swarmV5M2ParDisc pre k (!h.1.2.1)).framing ''
                {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k}) ∧
            Disjoint ((swarmV5M2ParDisc pre k h.1.2.1).framing ''
                {p : StandardHandle | p.1.1 ∈ (st.D_hit l h).K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ (st.D_hit l h).ρ_tube})
              ((swarmV5M2ParDisc pre k h.1.2.1).framing ''
                {p : StandardHandle | p.1.1 ∉ (st.D_hit l h).K_u_big ∧ ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k})) ∧
          (∀ h : Hits l, h.1.1 ≠ k →
            Disjoint ((st.D_hit l h).Supp01 ∪ (W₀ l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (st.D_hit l h).r_h})
              ((pre.MA_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
               (pre.MB_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
               (pre.C_par k).scaledEmbed '' ((fun q : SphereS2 => symCore ε q.1) '' Set.univ))) ∧
          Disjoint ((W₀ l).core '' {x : ClosedD2 | ∀ h : Hits l, (st.D_hit l h).r_h ≤ ‖(x : Euc 2) - h.1.2.2.1.1‖})
            ((pre.MA_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
             (pre.MB_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
             (pre.C_par k).scaledEmbed '' ((fun q : SphereS2 => symCore ε q.1) '' swarmV5M2SymPoleOpenNbhdᶜ)) := by
      intro l
      let K_out_dom : Set ClosedD2 := {x : ClosedD2 | ∀ h : Hits l, (st.D_hit l h).r_h ≤ ‖(x : Euc 2) - h.1.2.2.1.1‖}
      have hKout_cl : IsClosed K_out_dom := by
        have : K_out_dom = ⋂ h : Hits l, {x : ClosedD2 | (st.D_hit l h).r_h ≤ ‖(x : Euc 2) - h.1.2.2.1.1‖} := by
          ext x; simp [K_out_dom]
        rw [this]; exact isClosed_iInter fun h => isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm
      have hKout_img_cl : IsClosed ((W₀ l).core '' K_out_dom) :=
        (hKout_cl.isCompact.image (W₀ l).core.continuous).isClosed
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
      have hPc_cpt : IsCompact (swarmV5M2SymPoleOpenNbhdᶜ : Set SphereS2) :=
        isOpen_swarmV5M2SymPoleOpenNbhd.isClosed_compl.isCompact
      obtain ⟨ε_dP, hεdP_pos, hεdP⟩ := swarmV5M2_exists_eps_avoid_symCore_on_compact
        (pre.C_par k) (pre.hR_par k) hPc_cpt hKout_img_cl (by
          rw [Set.disjoint_left]; rintro _ ⟨x, _, rfl⟩ ⟨_, ⟨q, hqnot, rfl⟩, hEq⟩
          have huniq := pre.x_sym_unique_chart k l x q hEq.symm
          exact hqnot (huniq.2.2 ▸ symHitPole_mem_swarmV5M2SymPoleOpenNbhd))
      have hPerHit : ∀ h : Hits l, ∃ ε_h : ℝ, 0 < ε_h ∧
          ∀ {ε : ℝ}, 0 < ε → ε ≤ ε_h →
            (h.1.1 = k →
              4 * ε ≤ min (pre.ηM_sym k * (st.D_hit l h).ρ_cap) (1 / 4) ∧
              Disjoint ((W₀ l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (st.D_hit l h).r_h})
                ((pre.C_par k).scaledEmbed '' symNeckSet ε) ∧
              Disjoint ((W₀ l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (st.D_hit l h).r_h})
                ((swarmV5M2ParDisc pre k (!h.1.2.1)).framing ''
                  {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k}) ∧
              Disjoint ((swarmV5M2ParDisc pre k h.1.2.1).framing ''
                  {p : StandardHandle | p.1.1 ∈ (st.D_hit l h).K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧
                    ‖(p.2 : Euc 2)‖ ≤ (st.D_hit l h).ρ_tube})
                ((pre.C_par k).scaledEmbed '' symNeckSet ε) ∧
              Disjoint ((swarmV5M2ParDisc pre k h.1.2.1).framing ''
                  {p : StandardHandle | p.1.1 ∈ (st.D_hit l h).K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ (st.D_hit l h).ρ_tube})
                ((swarmV5M2ParDisc pre k (!h.1.2.1)).framing ''
                  {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k}) ∧
              Disjoint ((swarmV5M2ParDisc pre k h.1.2.1).framing ''
                  {p : StandardHandle | p.1.1 ∈ (st.D_hit l h).K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ (st.D_hit l h).ρ_tube})
                ((swarmV5M2ParDisc pre k h.1.2.1).framing ''
                  {p : StandardHandle | p.1.1 ∉ (st.D_hit l h).K_u_big ∧ ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k})) ∧
            (h.1.1 ≠ k →
              Disjoint ((st.D_hit l h).Supp01 ∪ (W₀ l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (st.D_hit l h).r_h})
                ((pre.MA_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
                 (pre.MB_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
                 (pre.C_par k).scaledEmbed '' ((fun q : SphereS2 => symCore ε q.1) '' Set.univ))) := by
        intro h
        let Wball : Set M := (W₀ l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (st.D_hit l h).r_h}
        have hWball_cl : IsClosed Wball :=
          ((isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const).isCompact.image
            (W₀ l).core.continuous).isClosed
        by_cases hkEq : h.1.1 = k
        · let D := st.D_hit l h
          have hMcore_cl : IsClosed ((swarmV5M2ParDisc pre h.1.1 h.1.2.1).framing ''
              {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube}) := by
            have hdom : IsCompact {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube} :=
              ((D.K_u_core_cpt.isClosed.preimage (continuous_subtype_val.comp continuous_fst)).inter
                (isClosed_le (continuous_subtype_val.comp continuous_snd).norm continuous_const)).isCompact
            exact (hdom.image (swarmV5M2ParDisc pre h.1.1 h.1.2.1).framing.continuous).isClosed
          have hMint_cl : IsClosed ((swarmV5M2ParDisc pre h.1.1 h.1.2.1).framing ''
              {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube}) := by
            have hdom : IsCompact {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube} :=
              ((D.K_u_core_cpt.isClosed.preimage (continuous_subtype_val.comp continuous_fst)).inter
                ((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
                  (isClosed_le (continuous_subtype_val.comp continuous_snd).norm continuous_const))).isCompact
            exact (hdom.image (swarmV5M2ParDisc pre h.1.1 h.1.2.1).framing.continuous).isClosed
          obtain ⟨ε_n1, hεn1_pos, hεn1⟩ := swarmW13_exists_eps_avoid_neck (pre.C_par h.1.1) (pre.hR_par h.1.1) hWball_cl
            ((st.hD_avInt l h).mono_right fun _ ⟨z, hz, hEq⟩ => Or.inl ⟨z, Or.inr hz, hEq⟩)
          obtain ⟨ε_n2, hεn2_pos, hεn2⟩ := swarmW13_exists_eps_avoid_neck (pre.C_par h.1.1) (pre.hR_par h.1.1) hMint_cl
            ((st.hD_mintInt l h).mono_right fun _ ⟨z, hz, hEq⟩ => Or.inl ⟨z, Or.inr hz, hEq⟩)
          have hW_disj_opp : ∀ u : ClosedD2, (swarmV5M2ParDisc pre h.1.1 (!h.1.2.1)).core u ∉ Wball := fun u hmem =>
            Set.disjoint_left.mp (st.hD_avInt l h) hmem
              (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨u, rfl⟩))))))))
          have hMcore_disj_opp : ∀ u : ClosedD2, (swarmV5M2ParDisc pre h.1.1 (!h.1.2.1)).core u ∉
              ((swarmV5M2ParDisc pre h.1.1 h.1.2.1).framing ''
                {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube}) := fun u hmem =>
            Set.disjoint_left.mp (st.hD_coreExtra l h) hmem
              (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨u, rfl⟩)))))))
          have hOutDom_cpt : IsCompact {u : ClosedD2 | u.1 ∉ D.K_u_open} :=
            (D.K_u_open_isOpen.isClosed_compl.preimage continuous_subtype_val).isCompact
          obtain ⟨ρ_1, hρ1_pos, _, hρ1⟩ := swarmV5M2_disc_tube_avoid_closed_univ
            (swarmV5M2ParDisc pre h.1.1 (!h.1.2.1)) hWball_cl hW_disj_opp
          obtain ⟨ρ_2, hρ2_pos, _, hρ2⟩ := swarmV5M2_disc_tube_avoid_closed_univ
            (swarmV5M2ParDisc pre h.1.1 (!h.1.2.1)) hMcore_cl hMcore_disj_opp
          obtain ⟨ρ_3, hρ3_pos, _, hρ3⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2
            (swarmV5M2ParDisc pre h.1.1 h.1.2.1) hOutDom_cpt hMcore_cl
            (fun u hu hmem => Set.disjoint_left.mp D.core_out_disj hmem ⟨u, hu, rfl⟩)
          let ε_h : ℝ := min (min (min (pre.ηM_sym k * D.ρ_cap) (1 / 4) / 4) (min ε_n1 ε_n2))
            (pre.ηM_sym k * min (min ρ_1 ρ_2) ρ_3)
          have hεh_pos : 0 < ε_h :=
            lt_min (lt_min (div_pos (lt_min (mul_pos (pre.hηM_pos k) D.ρ_cap_pos) (by norm_num)) (by norm_num))
              (lt_min hεn1_pos hεn2_pos)) (mul_pos (pre.hηM_pos k) (lt_min (lt_min hρ1_pos hρ2_pos) hρ3_pos))
          refine ⟨ε_h, hεh_pos, fun {ε} hε0 hεle => ⟨fun _ => ?_, fun hne => absurd hkEq hne⟩⟩
          have hdiv1 : ε / pre.ηM_sym k ≤ ρ_1 := hdiv_le ((hεle.trans (min_le_right _ _)).trans
            (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) (pre.hηM_pos k).le))
          have hdiv2 : ε / pre.ηM_sym k ≤ ρ_2 := hdiv_le ((hεle.trans (min_le_right _ _)).trans
            (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) (pre.hηM_pos k).le))
          have hdiv3 : ε / pre.ηM_sym k ≤ ρ_3 := hdiv_le ((hεle.trans (min_le_right _ _)).trans
            (mul_le_mul_of_nonneg_left (min_le_right _ _) (pre.hηM_pos k).le))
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
          have hUnion_disj_coreEnv : Disjoint ((st.D_hit l h).Supp01 ∪ Wball) (swarmV5M2CoreEnv pre k) := by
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
            (pre.C_par k) (pre.hR_par k) isCompact_univ hUnion_cl (hUnion_disj_coreEnv.mono_right (by
              rintro _ ⟨_, ⟨q, _, rfl⟩, rfl⟩
              exact Or.inr ⟨symCore 0 q.1, swarmV5M2_symCore_mem_closedBall2 le_rfl (by norm_num) q, rfl⟩))
          refine ⟨min ε_fS (pre.ηM_sym k * min ρ_fA ρ_fB),
            lt_min hεfS_pos (mul_pos (pre.hηM_pos k) (lt_min hρfA_pos hρfB_pos)),
            fun {ε} hε0 hεle => ⟨fun hEq => absurd hEq hkEq, fun _ => ?_⟩⟩
          have hdivA : ε / pre.ηM_sym k ≤ ρ_fA := hdiv_le ((hεle.trans (min_le_right _ _)).trans
            (mul_le_mul_of_nonneg_left (min_le_left _ _) (pre.hηM_pos k).le))
          have hdivB : ε / pre.ηM_sym k ≤ ρ_fB := hdiv_le ((hεle.trans (min_le_right _ _)).trans
            (mul_le_mul_of_nonneg_left (min_le_right _ _) (pre.hηM_pos k).le))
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
      have hdivA : ε / pre.ηM_sym k ≤ ρ_dA := hdiv_le ((hle_d.trans (min_le_right _ _)).trans
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (pre.hηM_pos k).le))
      have hdivB : ε / pre.ηM_sym k ≤ ρ_dB := hdiv_le ((hle_d.trans (min_le_right _ _)).trans
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (pre.hηM_pos k).le))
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
    have hεle14 : ε ≤ 1 / 4 := hεle_b.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hεleηM : ε ≤ pre.ηM_sym k / 2 := hεle_b.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hsub_env : ((pre.MA_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
        (pre.MB_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
        (pre.C_par k).scaledEmbed '' ((fun q : SphereS2 => symCore ε q.1) '' Set.univ)) ⊆
        pre.closedEnvelope k := by
      rintro y ((⟨p, _, rfl⟩ | ⟨p, _, rfl⟩) | ⟨_, ⟨q, _, rfl⟩, rfl⟩)
      · exact Or.inl (Or.inl ⟨p, rfl⟩)
      · exact Or.inl (Or.inr ⟨p, rfl⟩)
      · exact Or.inr ⟨symCore ε q.1, swarmV5M2_symCore_mem_closedBall2 hε0.le hεle14 q, rfl⟩
    have hdivb1 : ε / pre.ηM_sym k ≤ ρ_b1 := hdiv_le ((hεle_b.trans (min_le_right _ _)).trans
      (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) (pre.hηM_pos k).le))
    have hdivb2 : ε / pre.ηM_sym k ≤ ρ_b2 := hdiv_le ((hεle_b.trans (min_le_right _ _)).trans
      (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) (pre.hηM_pos k).le))
    have hdivb3 : ε / pre.ηM_sym k ≤ ρ_b3 := hdiv_le ((hεle_b.trans (min_le_right _ _)).trans
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (pre.hηM_pos k).le))
    have hdivb4 : ε / pre.ηM_sym k ≤ ρ_b4 := hdiv_le ((hεle_b.trans (min_le_right _ _)).trans
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (pre.hηM_pos k).le))
    refine ⟨ε, hε0, hεle14, hεleηM, ?_,
      hρb1.mono_left (Set.image_mono (by exact fun p hp => And.intro hp.1 (hp.2.trans hdivb1))),
      hρb2.mono_left (Set.image_mono fun p hp => hp.trans hdivb2),
      hρb3.mono_left (Set.image_mono (by exact fun p hp => And.intro hp.1 (hp.2.trans hdivb3))),
      hρb4.mono_left (Set.image_mono fun p hp => hp.trans hdivb4), ?_, ?_⟩
    · intro l h hk
      have hlRel : l ∈ RelL := Or.inl ⟨(W₀ l).core h.1.2.2.1, by
        have hEq : (W₀ l).core h.1.2.2.1 = (swarmV5M2ParDisc pre h.1.1 h.1.2.1).core h.1.2.2.2 := h.2
        rw [hEq, hk]
        exact hParFraming_mem_env k h.1.2.1 (h.1.2.2.2, ⟨0, mem_closedBall_self zero_le_one⟩),
        ⟨(h.1.2.2.1, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩⟩
      exact (hεL_spec l hε0 (hmin_le_L ⟨l, hlRel⟩)).1 h hk
    · intro l h hk
      by_cases hlRel : l ∈ RelL
      · exact (hεL_spec l hε0 (hmin_le_L ⟨l, hlRel⟩)).2.1 h hk
      · refine (Set.disjoint_union_left.mpr ⟨?_, ?_⟩).mono_right hsub_env
        · refine Set.disjoint_left.mpr fun y hy1 hy2 => hlRel (Or.inr (Set.mem_iUnion₂.mpr ⟨h.1.1, ?_, ?_⟩))
          · refine ⟨y, hy2, ?_⟩
            obtain ⟨p, _, hpEq⟩ := (st.D_hit l h).Supp01_sub hy1
            rw [← hpEq]
            exact hParFraming_mem_env h.1.1 h.1.2.1 p
          · refine ⟨(W₀ l).core h.1.2.2.1, ?_, ⟨(h.1.2.2.1, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩⟩
            have hEq : (W₀ l).core h.1.2.2.1 = (swarmV5M2ParDisc pre h.1.1 h.1.2.1).core h.1.2.2.2 := h.2
            rw [hEq]
            exact hParFraming_mem_env h.1.1 h.1.2.1 (h.1.2.2.2, ⟨0, mem_closedBall_self zero_le_one⟩)
        · refine Set.disjoint_left.mpr fun y ⟨x, _, hxEq⟩ hy2 => hlRel (Or.inl ⟨y, hy2, ?_⟩)
          exact ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hxEq⟩
    · intro l
      by_cases hlRel : l ∈ RelL
      · exact (hεL_spec l hε0 (hmin_le_L ⟨l, hlRel⟩)).2.2
      · refine Disjoint.mono_right
          ((Set.union_subset_union_right _ (Set.image_mono (Set.image_mono (Set.subset_univ _)))).trans hsub_env)
          (Set.disjoint_left.mpr fun y ⟨x, _, hxEq⟩ hy2 =>
            hlRel (Or.inl ⟨y, hy2, ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hxEq⟩⟩))
  choose ε_sym hε_pos hε_le hε_le_ηM hEps_a hEps_b1 hEps_b2 hEps_b3 hEps_b4 hEps_c hEps_d using hEps_ex
  -- 2. Build `sym₀ k` via `Part1B.swarmW13_build_symContractionSphere`
  have hsym₀_ex : ∀ k : κ, Nonempty (SwarmW13SymContractionSphere (pre.C_par k) (pre.MA_par k) (pre.MB_par k)
      (ε_sym k) (pre.ηM_sym k)) := fun k =>
    swarmW13_build_symContractionSphere (pre.C_par k) (pre.hR_par k) (pre.MA_par k) (pre.MB_par k)
      (pre.MA_par_bij k) (pre.MB_par_bij k) (hε_pos k) (hε_le k) (pre.hηM_pos k) (hε_le_ηM k)
      (pre.hMA_col k) (pre.hMB_col k)
  let sym₀ : ∀ k : κ, SwarmW13SymContractionSphere (pre.C_par k) (pre.MA_par k) (pre.MB_par k)
      (ε_sym k) (pre.ηM_sym k) := fun k => Classical.choice (hsym₀_ex k)
  -- 3. Stage 2 finish at every hit `(l, h)` via `Part1F.swarmW13_singleHit_finish{A,B}`
  have hFinish_ex : ∀ (l : κ) (h : Hits l),
      ∃ (Φ_h : SmoothDiffeo4D M) (Supp_h : Set M),
        IsCompact Supp_h ∧
        Supp_h ⊆ pre.closedEnvelope h.1.1 ∧
        (∀ y : M, y ∉ Supp_h → Φ_h y = y ∧ Φ_h.toHomeomorph.symm y = y) ∧
        (∀ u v : Euc 2, (st.D_hit l h).r_h / 2 < ‖u - h.1.2.2.1.1‖ → ‖u - h.1.2.2.1.1‖ < (st.D_hit l h).r_h → ‖v‖ < 3 / 2 →
          (W₀ l).extMap (euc2ProdToEuc4 (u, (st.D_hit l h).s_thin • v)) ∉ Supp_h) ∧
        (∀ x : ClosedD2, ‖(x : Euc 2) - h.1.2.2.1.1‖ < (st.D_hit l h).r_h →
          ∀ k : κ, Φ_h ((W₀ l).core x) ∉ Set.range (sym₀ k).sphere.core) := by
    intro l ⟨⟨k₀, side, x₀, u₀⟩, hMem⟩
    let h : Hits l := ⟨(k₀, side, x₀, u₀), hMem⟩
    have ha := hEps_a k₀ l h rfl
    have hSupp01_env : (st.D_hit l h).Supp01 ⊆ pre.closedEnvelope k₀ := fun y hy => by
      obtain ⟨p, _, hpEq⟩ := (st.D_hit l h).Supp01_sub hy
      rw [← hpEq]; cases side
      · exact Or.inl (Or.inl ⟨p, rfl⟩)
      · exact Or.inl (Or.inr ⟨p, rfl⟩)
    have hBuildFin : ∃ (Φ_h : SmoothDiffeo4D M) (Supp_h : Set M),
        IsCompact Supp_h ∧
        Supp_h ⊆ (st.D_hit l h).Supp01 ∪ (pre.C_par k₀).scaledEmbed '' (symRibBoxB ∪ symRibBoxA) ∧
        (∀ y : M, y ∉ Supp_h → Φ_h y = y ∧ Φ_h.toHomeomorph.symm y = y) ∧
        (∀ u v : Euc 2, (st.D_hit l h).r_h / 2 < ‖u - x₀.1‖ → ‖u - x₀.1‖ < (st.D_hit l h).r_h → ‖v‖ < 3 / 2 →
          (W₀ l).extMap (euc2ProdToEuc4 (u, (st.D_hit l h).s_thin • v)) ∉ Supp_h) ∧
        (∀ x : ClosedD2, ‖(x : Euc 2) - x₀.1‖ < (st.D_hit l h).r_h →
          Φ_h ((W₀ l).core x) ∉ Set.range (sym₀ k₀).sphere.core) := by
      cases side
      · obtain ⟨Φ_h, Supp_h, hcpt, hsub, hout, hann, hclear⟩ := swarmW13_singleHit_finishA
          (pre.C_par k₀) (pre.hR_par k₀) (swarmV5M2WeakenW base l) (pre.MA_par k₀) (pre.MB_par k₀)
          (hε_pos k₀) (hε_le k₀) (pre.hηM_pos k₀) (pre.hηM_le1 k₀)
          (pre.hMA_col k₀) (pre.hMB_col k₀)
          (st.D_hit l h) (sym₀ k₀) ha.1
          ((st.hD_avInt l h).mono_right fun _ ⟨z, hz, hEq⟩ => Or.inl ⟨z, Or.inl (Or.inr hz), hEq⟩)
          ha.2.1 ha.2.2.1
          ((st.hD_mintInt l h).mono_right fun _ ⟨z, hz, hEq⟩ => Or.inl ⟨z, Or.inl (Or.inr hz), hEq⟩)
          ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2
          (hEps_b3 k₀) (hEps_b4 k₀)
          (fun u v hlo hhi hv hmem => st.hD_annInt l h u v hlo hhi hv
            (Or.inl (by obtain ⟨z, hz, hEq⟩ := hmem; exact ⟨z, Or.inl (Or.inr hz), hEq⟩)))
        exact ⟨Φ_h, Supp_h, hcpt, hsub.trans (Set.union_subset_union_right _ (Set.image_mono Set.subset_union_right)),
          hout, hann, hclear⟩
      · obtain ⟨Φ_h, Supp_h, hcpt, hsub, hout, hann, hclear⟩ := swarmW13_singleHit_finishB
          (pre.C_par k₀) (pre.hR_par k₀) (swarmV5M2WeakenW base l) (pre.MA_par k₀) (pre.MB_par k₀)
          (hε_pos k₀) (hε_le k₀) (pre.hηM_pos k₀) (pre.hηM_le1 k₀)
          (pre.hMA_col k₀) (pre.hMB_col k₀)
          (st.D_hit l h) (sym₀ k₀) ha.1
          ((st.hD_avInt l h).mono_right fun _ ⟨z, hz, hEq⟩ => Or.inl ⟨z, Or.inl (Or.inl hz), hEq⟩)
          ha.2.1 ha.2.2.1
          ((st.hD_mintInt l h).mono_right fun _ ⟨z, hz, hEq⟩ => Or.inl ⟨z, Or.inl (Or.inl hz), hEq⟩)
          ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2
          (hEps_b1 k₀) (hEps_b2 k₀)
          (fun u v hlo hhi hv hmem => st.hD_annInt l h u v hlo hhi hv
            (Or.inl (by obtain ⟨z, hz, hEq⟩ := hmem; exact ⟨z, Or.inl (Or.inl hz), hEq⟩)))
        exact ⟨Φ_h, Supp_h, hcpt, hsub.trans (Set.union_subset_union_right _ (Set.image_mono Set.subset_union_left)),
          hout, hann, hclear⟩
    obtain ⟨Φ_h, Supp_h, hcpt, hsub, hout, hann, hclear₀⟩ := hBuildFin
    have hRib_sub_cl2 : (pre.C_par k₀).scaledEmbed '' (symRibBoxB ∪ symRibBoxA) ⊆
        (pre.C_par k₀).scaledEmbed '' Metric.closedBall (0 : Euc4) 2 :=
      Set.image_mono (Set.union_subset (fun z hz => mem_closedBall_zero_iff.mpr hz.1)
        (fun z hz => mem_closedBall_zero_iff.mpr hz.1))
    refine ⟨Φ_h, Supp_h, hcpt,
      hsub.trans (Set.union_subset hSupp01_env (hRib_sub_cl2.trans Set.subset_union_right)),
      hout, hann, fun x hx k hHit => ?_⟩
    by_cases hkk₀ : k = k₀
    · exact hclear₀ x hx (hkk₀ ▸ hHit)
    · obtain ⟨q, hqEq⟩ := hHit
      have hsym_mem : (sym₀ k).sphere.core q ∈
          ((pre.MA_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε_sym k / pre.ηM_sym k} ∪
           (pre.MB_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε_sym k / pre.ηM_sym k} ∪
           (pre.C_par k).scaledEmbed '' ((fun q : SphereS2 => symCore (ε_sym k) q.1) '' Set.univ)) := by
        rcases swarmV5M2_symSphere_core_cases (hε_pos k) (pre.hηM_pos k) (sym₀ k) q with hA | hB | ⟨_, _, hM⟩
        · exact Or.inl (Or.inl hA)
        · exact Or.inl (Or.inr hB)
        · exact Or.inr ⟨symCore (ε_sym k) q.1, ⟨q, trivial, rfl⟩, hM.symm⟩
      have hnot_Supp : (sym₀ k).sphere.core q ∉ Supp_h := fun hS => by
        rcases hsub hS with hS01 | hRib
        · exact Set.disjoint_left.mp (hEps_c k l h (Ne.symm hkk₀)) (Or.inl hS01) hsym_mem
        · have hrib_cl2 := hRib_sub_cl2 hRib
          have hfr : (sym₀ k).sphere.core q ∈ pre.closedEnvelope k :=
            (Set.union_subset_union_right _ (Set.image_mono Metric.ball_subset_closedBall))
              ((sym₀ k).framing_subset ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
          rcases hfr with hCaps | hCh
          · exact Set.disjoint_left.mp (pre.sym_cap_avoid_foreign_chart k k₀ hkk₀) hCaps hrib_cl2
          · exact Set.disjoint_left.mp (pre.C_par_pw hkk₀)
              ((pre.C_par k).scaledEmbed_subset_imgBall (pre.hR_par k).le
                (Set.image_mono (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4)) hCh))
              ((pre.C_par k₀).scaledEmbed_subset_imgBall (pre.hR_par k₀).le
                (Set.image_mono (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4)) hrib_cl2))
      have hWx_eq : (W₀ l).core x = (sym₀ k).sphere.core q := by
        have h1 := congrArg Φ_h.toHomeomorph.symm hqEq.symm
        rw [Φ_h.toHomeomorph.symm_apply_apply, (hout _ hnot_Supp).2] at h1
        exact h1
      exact Set.disjoint_left.mp (hEps_c k l h (Ne.symm hkk₀)) (Or.inr ⟨x, hx.le, hWx_eq⟩) hsym_mem
  choose Φ_hit Supp_hit hSupp_cpt hSupp_env hΦ_out hAnn_out hIn_clear using hFinish_ex
  -- 4. Assemble `W₁ l` via `swarmW13_thin_disc_in_balls` + `swarmW13_piecewise_diffeo_disc`
  have hW₁_ex : ∀ l : κ, ∃ W₁ : CInfFramedDisc (base.B.S3.S.b_W l),
      (∀ p : StandardHandle, (∀ h : Hits l, 2 * (st.D_hit l h).r_h ≤ ‖(p.1 : Euc 2) - h.1.2.2.1.1‖) →
        W₁.framing p = (W₀ l).framing p) ∧
      (∀ x : ClosedD2, (∃ h : Hits l, ‖(x : Euc 2) - h.1.2.2.1.1‖ < (st.D_hit l h).r_h ∧
        W₁.core x = Φ_hit l h ((W₀ l).core x)) ∨ W₁.core x = (W₀ l).core x) ∧
      Set.range W₁.framing ⊆ Set.range (W₀ l).framing ∪
        ⋃ k ∈ {k : κ | (Set.range (W₀ l).framing ∩ pre.closedEnvelope k).Nonempty}, pre.closedEnvelope k ∧
      (∀ x : ClosedD2, x ≠ pre.x_sym l → ∀ k : κ, W₁.core x ∉ Set.range (sym₀ k).sphere.core) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (W₁.extMap (handleToEuc4 p)) ∘ W₁.extMap) (handleToEuc4 p))) := by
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
      have h1 : ‖u - c j‖ < st.r_sep l (eH j) := lt_trans (by simpa [Metric.mem_ball, dist_eq_norm] using hu) (h2rad_lt_sep j)
      have h2 := st.hr_sep_band l (eH j)
      have h3 := norm_sub_norm_le u (c j)
      have h4 := base.B.S3.bandStart_lt_half l
      linarith
    have hpw2 : Pairwise fun i j : Fin N =>
        Disjoint (Metric.ball (c i) (2 * rad i)) (Metric.ball (c j) (2 * rad j)) := fun i j hij => by
      dsimp only; rw [Set.disjoint_left]; intro u hui huj
      have h1 : dist u (c i) < st.r_sep l (eH i) := lt_trans (Metric.mem_ball.mp hui) (h2rad_lt_sep i)
      have h2 : dist u (c j) < st.r_sep l (eH j) := lt_trans (Metric.mem_ball.mp huj) (h2rad_lt_sep j)
      have h3 := st.hr_sep_pw l (eH i) (eH j) (fun h => hij (eH.injective h))
      have htr := dist_triangle (c i) u (c j); rw [dist_comm (c i) u] at htr; linarith
    have hSupp_K : ∀ j, Disjoint (Supp_hit l (eH j)) (stage3WhitneyObstacle P base.B.S3.S.F') := fun j =>
      (pre.env_avoid_obs (eH j).1.1).mono_left (hSupp_env l (eH j))
    have hOut_clear : ∀ x : ClosedD2, x ≠ pre.x_sym l →
        (∀ j : Fin N, rad j ≤ ‖(x : Euc 2) - c j‖) →
        ∀ k : κ, (W₀ l).core x ∉ Set.range (sym₀ k).sphere.core := by
      intro x hxne hout k ⟨q, hqEq⟩
      have hout' : ∀ h : Hits l, (st.D_hit l h).r_h ≤ ‖(x : Euc 2) - h.1.2.2.1.1‖ := fun h => by
        have h1 := hout (eH.symm h)
        dsimp only [rad, c] at h1
        rwa [Equiv.apply_symm_apply] at h1
      rcases swarmV5M2_symSphere_core_cases (hε_pos k) (pre.hηM_pos k) (sym₀ k) q with hA | hB | ⟨_, _, hMod⟩
      · exact Set.disjoint_left.mp (hEps_d k l) ⟨x, hout', rfl⟩ (Or.inl (Or.inl (hqEq ▸ hA)))
      · exact Set.disjoint_left.mp (hEps_d k l) ⟨x, hout', rfl⟩ (Or.inl (Or.inr (hqEq ▸ hB)))
      · by_cases hP : q ∈ swarmV5M2SymPoleOpenNbhd
        · rw [swarmV5M2_symCore_eq_zero_of_abs_le (ε_sym k) hP.1.le hP.2.1.le] at hMod
          have huniq := pre.x_sym_unique_chart k l x q (hqEq.symm.trans hMod)
          exact hxne (huniq.1 ▸ huniq.2.1)
        · exact Set.disjoint_left.mp (hEps_d k l) ⟨x, hout', rfl⟩
            (Or.inr ⟨symCore (ε_sym k) q.1, ⟨q, hP, rfl⟩, (hqEq.symm.trans hMod).symm⟩)
    obtain ⟨W_thin, _, _, _, _, hlam_core, hWthin_ext, hWthin_core, hWthin_rng, hWthin_out, hWthin_bij⟩ :=
      swarmW13_thin_disc_in_balls (W₀ l) (base.B.S3.S.whitney_bij_fderiv l) c (fun j => 2 * rad j) sc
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
    obtain ⟨W₁', _, hfr_out', hcore_in', hcore_out', hrng', hbij'⟩ := swarmW13_piecewise_diffeo_disc
      W_thin hWthin_bij c rad hrad_pos
      (fun j => (Metric.ball_subset_ball (by linarith [hrad_pos j])).trans (h2rad_sub j))
      (fun i j hij => (hpw2 hij).mono (Metric.ball_subset_ball (by linarith [hrad_pos i]))
        (Metric.ball_subset_ball (by linarith [hrad_pos j])))
      (fun j => Supp_hit l (eH j)) (fun j => Φ_hit l (eH j))
      (fun j => (hSupp_cpt l (eH j)).isClosed) hSupp_K (fun j => hΦ_out l (eH j)) hAnn_thin
    refine ⟨W₁', fun p hp => ?_, fun x => ?_, ?_, fun x hxne k hHit => ?_, hbij'⟩
    · rw [hfr_out' p (fun j => by linarith [hp (eH j), hrad_pos j]), hWthin_out p (fun j => hp (eH j))]
    · by_cases hex : ∃ j : Fin N, ‖(x : Euc 2) - c j‖ < rad j
      · obtain ⟨j, hj⟩ := hex
        exact Or.inl ⟨eH j, hj, by rw [hcore_in' j x hj, hWthin_core]⟩
      · push Not at hex
        exact Or.inr (by rw [hcore_out' x hex, hWthin_core])
    · refine (hrng'.trans (Set.union_subset_union_left _ hWthin_rng)).trans (Set.union_subset_union_right _ ?_)
      refine Set.iUnion_subset fun j => (hSupp_env l (eH j)).trans ?_
      refine Set.subset_biUnion_of_mem (u := fun k => pre.closedEnvelope k) ?_
      refine ⟨(W₀ l).core (eH j).1.2.2.1, ⟨((eH j).1.2.2.1, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩, ?_⟩
      have hEq : (W₀ l).core (eH j).1.2.2.1 = (swarmV5M2ParDisc pre (eH j).1.1 (eH j).1.2.1).core (eH j).1.2.2.2 := (eH j).2
      rw [hEq]
      exact hParFraming_mem_env (eH j).1.1 (eH j).1.2.1 ((eH j).1.2.2.2, ⟨0, mem_closedBall_self zero_le_one⟩)
    · by_cases hex : ∃ j : Fin N, ‖(x : Euc 2) - c j‖ < rad j
      · obtain ⟨j, hj⟩ := hex
        rw [hcore_in' j x hj, hWthin_core] at hHit
        exact hIn_clear l (eH j) x hj k hHit
      · push Not at hex
        rw [hcore_out' x hex, hWthin_core] at hHit
        exact hOut_clear x hxne hex k hHit
  choose W₁ hW₁_fr_out hW₁_core_cases hW₁_rng_sub hW₁_clear hW₁_bij using hW₁_ex
  -- 5. Verify every field of `SwarmV5M2Stage1Push`
  have h2r_lt_sep : ∀ l (h : Hits l), 2 * (st.D_hit l h).r_h < st.r_sep l h := fun l h => by
    have := st.hD_rmax l h; linarith [st.hr_sep_pos l h]
  have hW₁_band_eq : ∀ l (p : StandardHandle), bS l ≤ ‖(p.1 : Euc 2)‖ → (W₁ l).framing p = (W₀ l).framing p := by
    intro l p hp
    refine hW₁_fr_out l p fun h => ?_
    have h1 := st.hr_sep_band l h; have h2 := h2r_lt_sep l h
    have h3 := norm_sub_norm_le (p.1 : Euc 2) h.1.2.2.1.1; linarith
  have hW₁_q_ball : ∀ l (p : StandardHandle), ‖(p.1 : Euc 2) - (st.x_q l).1‖ < st.r_q l →
      (W₁ l).framing p = (W₀ l).framing p := by
    intro l p hp
    refine hW₁_fr_out l p fun h => ?_
    have h1 := st.hr_sep_q l h; have h2 := h2r_lt_sep l h
    rw [dist_eq_norm] at h1
    have htr := dist_triangle h.1.2.2.1.1 (p.1 : Euc 2) (st.x_q l).1
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_rev h.1.2.2.1.1 (p.1 : Euc 2)] at htr; linarith
  have hW₁_sym_ball : ∀ l (p : StandardHandle), ‖(p.1 : Euc 2) - (pre.x_sym l).1‖ < st.r_s l →
      (W₁ l).framing p = (W₀ l).framing p := by
    intro l p hp
    refine hW₁_fr_out l p fun h => ?_
    have h1 := st.hr_sep_s l h; have h2 := h2r_lt_sep l h
    rw [dist_eq_norm] at h1
    have htr := dist_triangle h.1.2.2.1.1 (p.1 : Euc 2) (pre.x_sym l).1
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_rev h.1.2.2.1.1 (p.1 : Euc 2)] at htr; linarith
  have hW₁_sym_hit : ∀ k : κ, (W₁ k).core (pre.x_sym k) = pre.sym_q k := fun k =>
    (hW₁_sym_ball k (pre.x_sym k, ⟨0, mem_closedBall_self zero_le_one⟩) (by simp [st.hr_s_pos k])).trans
      (pre.x_sym_hit k)
  have hW₁_sym_clear : ∀ l k (x : ClosedD2) (u : SphereS2),
      (sym₀ k).sphere.core u = (W₁ l).core x → l = k ∧ x = pre.x_sym k ∧ u = symHitPole := by
    intro l k x u hEq
    have hx_eq : x = pre.x_sym l := by
      by_contra hne; exact hW₁_clear l x hne k ⟨u, hEq⟩
    subst hx_eq
    have hEq' : (sym₀ k).sphere.core u = pre.sym_q l := hEq.trans (hW₁_sym_hit l)
    have hkl : l = k := by
      by_contra hne
      have hmem : pre.sym_q l ∈ pre.closedEnvelope k :=
        (Set.union_subset_union_right _ (Set.image_mono Metric.ball_subset_closedBall))
          ((sym₀ k).framing_subset ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hEq'⟩)
      rcases hmem with hCaps | hCh
      · exact Set.disjoint_left.mp (pre.sym_cap_avoid_foreign_chart k l (Ne.symm hne)) hCaps (st.hsymq_mem_cl2 l)
      · exact Set.disjoint_left.mp (pre.C_par_pw (Ne.symm hne))
          ((pre.C_par k).scaledEmbed_subset_imgBall (pre.hR_par k).le
            (Set.image_mono (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4)) hCh))
          ((pre.C_par l).scaledEmbed_subset_imgBall (pre.hR_par l).le
            (Set.image_mono (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4)) (st.hsymq_mem_cl2 l)))
    subst hkl
    refine ⟨rfl, rfl, ?_⟩
    have hsym_out : pre.x_sym l ∈ {x : ClosedD2 | ∀ h : Hits l, (st.D_hit l h).r_h ≤ ‖(x : Euc 2) - h.1.2.2.1.1‖} := fun h => by
      have h1 := st.hr_sep_s l h; have h2 := h2r_lt_sep l h
      rw [dist_eq_norm, norm_sub_rev] at h1
      linarith [st.hr_s_pos l, (st.D_hit l h).r_h_pos]
    rcases swarmV5M2_symSphere_core_cases (hε_pos l) (pre.hηM_pos l) (sym₀ l) u with hA | hB | ⟨_, _, hMod⟩
    · obtain ⟨p, hp, hpe⟩ := hA
      exact False.elim (Set.disjoint_left.mp (hEps_d l l) ⟨pre.x_sym l, hsym_out, pre.x_sym_hit l⟩
        (Or.inl (Or.inl ⟨p, hp, hpe.trans hEq'⟩)))
    · obtain ⟨p, hp, hpe⟩ := hB
      exact False.elim (Set.disjoint_left.mp (hEps_d l l) ⟨pre.x_sym l, hsym_out, pre.x_sym_hit l⟩
        (Or.inl (Or.inr ⟨p, hp, hpe.trans hEq'⟩)))
    · by_cases hP : u ∈ swarmV5M2SymPoleOpenNbhd
      · rw [swarmV5M2_symCore_eq_zero_of_abs_le (ε_sym l) hP.1.le hP.2.1.le] at hMod
        exact (pre.x_sym_unique_chart l l (pre.x_sym l) u ((pre.x_sym_hit l).trans (hEq'.symm.trans hMod))).2.2
      · exact False.elim (Set.disjoint_left.mp (hEps_d l l) ⟨pre.x_sym l, hsym_out, pre.x_sym_hit l⟩
          (Or.inr ⟨symCore (ε_sym l) u.1, ⟨u, hP, rfl⟩, (hEq'.symm.trans hMod).symm⟩))
  have hW₁_sym_tr : ∀ k : κ, IsManifoldTransverseAt 4 (discCoreMap4D (W₁ k))
      (swarmV5SphereCoreAt (sym₀ k).sphere symHitPole) (pre.x_sym k).1 0 := by
    intro k
    have hevW : discCoreMap4D (W₁ k) =ᶠ[𝓝 (pre.x_sym k).1] discCoreMap4D (W₀ k) := by
      have hopen : IsOpen (Metric.ball (pre.x_sym k).1 (st.r_s k) ∩ OpenD2) :=
        Metric.isOpen_ball.inter Metric.isOpen_ball
      have hmem : (pre.x_sym k).1 ∈ Metric.ball (pre.x_sym k).1 (st.r_s k) ∩ OpenD2 :=
        ⟨Metric.mem_ball_self (st.hr_s_pos k),
          mem_ball_zero_iff.mpr ((pre.x_sym_lt_band k).trans ((base.B.S3.bandStart_lt_half k).trans (by norm_num)))⟩
      filter_upwards [hopen.mem_nhds hmem] with u ⟨hu1, hu2⟩
      let uc : ClosedD2 := ⟨u, ball_subset_closedBall hu2⟩
      rw [discCoreMap4D_eq_core (W₁ k) uc, discCoreMap4D_eq_core (W₀ k) uc]
      exact hW₁_sym_ball k (uc, ⟨0, mem_closedBall_self zero_le_one⟩) (by simpa [Metric.mem_ball, dist_eq_norm] using hu1)
    have hevS := swarmV5M2_sphereCoreAt_symHitPole_evEq (sym₀ k)
    intro hEq
    have hEq0 : discCoreMap4D (W₀ k) (pre.x_sym k).1 =
        (pre.C_par k).scaledEmbed (symCore 0 (sphereReflectTo symHitPole (sphereS2HemispherePlus 0))) :=
      hevW.self_of_nhds.symm.trans (hEq.trans hevS.self_of_nhds)
    have htr0 := pre.x_sym_transverse k hEq0
    dsimp only [IsManifoldTransverseAt] at htr0 ⊢
    have he_eq : chartAt Euc4 (discCoreMap4D (W₁ k) (pre.x_sym k).1) =
        chartAt Euc4 (discCoreMap4D (W₀ k) (pre.x_sym k).1) := congrArg (chartAt Euc4) hevW.self_of_nhds
    rw [he_eq, (hevW.fun_comp _).fderiv_eq, (hevS.fun_comp _).fderiv_eq]
    exact htr0
  have hPhi_pres : ∀ (l : κ) (h : Hits l) {A_set : Set M},
      Disjoint (pre.closedEnvelope h.1.1) A_set →
      ∀ y : M, Φ_hit l h y ∈ A_set ↔ y ∈ A_set := fun l h _ hdisj y => by
    constructor
    · intro hmem
      have hnot : Φ_hit l h y ∉ Supp_hit l h := fun hS =>
        Set.disjoint_left.mp hdisj (hSupp_env l h hS) hmem
      have h1 := (hΦ_out l h _ hnot).2
      rw [(Φ_hit l h).toHomeomorph.symm_apply_apply] at h1
      rwa [h1]
    · intro hmem
      have hnot : y ∉ Supp_hit l h := fun hS => Set.disjoint_left.mp hdisj (hSupp_env l h hS) hmem
      rwa [(hΦ_out l h y hnot).1]
  have hW₁_own_bodyPunc : ∀ l (x : ClosedD2),
      (W₁ l).core x ∈ (base.B.S3.pkg.lift l).model.toThickened.thickening ∪
        Set.range (base.B.S3.pkg.lift l).punctureCap.disc.framing →
      (W₁ l).core x = (W₀ l).core x := by
    intro l x hBP
    rcases hW₁_core_cases l x with ⟨h, hx, hEq⟩ | hEq
    · exfalso
      rw [hEq, hPhi_pres l h (pre.env_avoid_orig_body_punc h.1.1 l)] at hBP
      exact Set.disjoint_left.mp (st.hD_avInt l h) ⟨x, hx.le, rfl⟩
        (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hBP⟩))))))
    · exact hEq
  have hW₁_band_self_avoid : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < bS l →
      (W₁ l).core x ∉ (W₀ l).framing '' {p : StandardHandle | bS l ≤ ‖(p.1 : Euc 2)‖} := by
    intro l x hx hMem
    have hW0_not : (W₀ l).core x ∉ (W₀ l).framing '' {p : StandardHandle | bS l ≤ ‖(p.1 : Euc 2)‖} := by
      rintro ⟨q, hq, hqEq⟩
      by_cases hq2 : (q.2 : Euc 2) = 0
      · have hcore : (W₀ l).framing q = (W₀ l).core q.1 := by
          change (W₀ l).framing (q.1, q.2) = (W₀ l).framing (q.1, ⟨0, mem_closedBall_self zero_le_one⟩)
          congr 1; exact Prod.ext rfl (Subtype.ext hq2)
        rw [hcore] at hqEq
        change bS l ≤ ‖(q.1 : Euc 2)‖ at hq
        have hne : q.1 ≠ x := fun h => by rw [h] at hq; linarith
        linarith [(pre.W_self_band_clear l q.1 x hne hqEq).1]
      · have hEqp := base.B.S3.band_regular_injective l q (x, ⟨0, mem_closedBall_self zero_le_one⟩)
          (Or.inr hq) (Or.inl rfl) (Or.inl hq2) hqEq
        exact hq2 (congrArg (fun p : StandardHandle => (p.2 : Euc 2)) hEqp)
    rcases hW₁_core_cases l x with ⟨h, _, hEq⟩ | hEq
    · rw [hEq, hPhi_pres l h (pre.env_avoid_whitney_band h.1.1 l)] at hMem
      exact hW0_not hMem
    · exact hW0_not (hEq ▸ hMem)
  refine ⟨{
    ε_sym := ε_sym
    hε_pos := hε_pos
    hε_le := hε_le
    hε_le_ηM := hε_le_ηM
    sym₀ := sym₀
    W₁ := W₁
    x_q := st.x_q
    hx_q_hit := st.hx_q_hit
    hx_q_lt_band := st.hx_q_lt_band
    hx_q_uniq := st.hx_q_uniq
    r_q := st.r_q
    r_s := st.r_s
    hr_q_pos := st.hr_q_pos
    hr_s_pos := st.hr_s_pos
    hW₁_bij := hW₁_bij
    hW₁_band_eq := hW₁_band_eq
    hW₁_q_ball := hW₁_q_ball
    hW₁_sym_ball := hW₁_sym_ball
    hW₁_rng_sub := hW₁_rng_sub
    hW₁_small := fun l =>
      (swarmW13_hasControlDiameter_starUnion3 (pre.W_small_fine l) (fun k _ => pre.env_small k)).mono (hW₁_rng_sub l)
    hW₁_lf := (swarmW13_locallyFinite_starUnion base.B.S3.S.whitney_lf pre.env_lf st.hEnv_cpt).subset hW₁_rng_sub
    hW₁_sym_clear := hW₁_sym_clear
    hW₁_sym_hit := hW₁_sym_hit
    hW₁_sym_tr := hW₁_sym_tr
    hW₁_central_collar := fun l x hx hMem => by
      have h0 := base.B.S3.central_core_clear l x hx
      rcases hW₁_core_cases l x with ⟨h, _, hEq⟩ | hEq
      · rw [hEq, hPhi_pres l h ((pre.env_avoid_collar h.1.1 l).mono_right (Set.image_subset_range _ _))] at hMem
        exact h0 hMem
      · exact h0 (hEq ▸ hMem)
    hW₁_foreign_collar := fun l m hlm => by
      rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hCol
      have h0 : (W₀ l).core x ∉ Set.range (base.B.S3.S.outerCollar m).collarMap :=
        fun h => Set.disjoint_left.mp (base.B.S3.foreign_core_clear l m hlm) ⟨x, rfl⟩ h
      rcases hW₁_core_cases l x with ⟨h, _, hEq⟩ | hEq
      · rw [hEq, hPhi_pres l h (pre.env_avoid_collar h.1.1 m)] at hCol; exact h0 hCol
      · exact h0 (hEq ▸ hCol)
    hW₁_own_bodyPunc := hW₁_own_bodyPunc
    hW₁_own_body_no_dp := fun l x y hxBP hEq => by
      have hx0 := hW₁_own_bodyPunc l x hxBP
      have hy0 := hW₁_own_bodyPunc l y (hEq ▸ hxBP)
      exact swarmV5M2_W0_body_unique_preimage base l (hx0 ▸ hxBP) (hy0.symm.trans (hEq.trans hx0))
    hW₁_foreign_bodyPunc := fun k l hkl => by
      rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hBP
      have h0 : (W₀ l).core x ∉ (base.B.S3.pkg.lift k).model.toThickened.thickening ∪
          Set.range (base.B.S3.pkg.lift k).punctureCap.disc.framing := by
        rintro (hB | hP)
        · exact Set.disjoint_left.mp (base.B.S3.pkg.body_foreign_whitney_clear k l hkl) hB ⟨x, rfl⟩
        · exact Set.disjoint_left.mp (base.B.S3.pkg.puncture_avoids_whitney k) hP (Set.mem_iUnion.mpr ⟨l, x, rfl⟩)
      rcases hW₁_core_cases l x with ⟨h, _, hEq⟩ | hEq
      · rw [hEq, hPhi_pres l h (pre.env_avoid_orig_body_punc h.1.1 k)] at hBP; exact h0 hBP
      · exact h0 (hEq ▸ hBP)
    hW₁_outer_meridian_disj := fun k l b => by
      rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hMer
      have h0 : (W₀ l).core x ∉ base.B.S3.pkg.rawMeridianFraming k b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖} := by
        rintro ⟨p, _, hpEq⟩
        cases b
        · exact Set.disjoint_left.mp (base.B.hmerA_raw_disj_whitney k l) ⟨p, hpEq⟩ ⟨x, rfl⟩
        · exact Set.disjoint_left.mp (base.B.hmerB_raw_disj_whitney k l) ⟨p, hpEq⟩ ⟨x, rfl⟩
      rcases hW₁_core_cases l x with ⟨h, _, hEq⟩ | hEq
      · rw [hEq, hPhi_pres l h (pre.env_avoid_outer_meridian h.1.1 k b)] at hMer; exact h0 hMer
      · exact h0 (hEq ▸ hMer)
    hW₁_band_self_avoid := hW₁_band_self_avoid
    hW₁_outer_clear := fun k l hkl => by
      rw [Set.disjoint_left]; rintro y ⟨x, hx, rfl⟩ hyL
      have hx0 : (W₁ k).core x = (W₀ k).core x := hW₁_band_eq k (x, ⟨0, mem_closedBall_self zero_le_one⟩) hx
      rw [hx0] at hyL
      rcases hW₁_rng_sub l hyL with hyW0 | hyEnv
      · exact Set.disjoint_left.mp (pre.W_outer_clear k l hkl) ⟨x, hx, rfl⟩ hyW0
      · obtain ⟨m, _, hm⟩ := Set.mem_iUnion₂.mp hyEnv
        exact Set.disjoint_left.mp (pre.env_avoid_whitney_band m k) hm
          ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hx, rfl⟩
    hW₁_self_central := fun l x y hne hEq => by
      by_cases hxb : bS l ≤ ‖(x : Euc 2)‖
      · by_cases hyb : bS l ≤ ‖(y : Euc 2)‖
        · exfalso
          have hx0 : (W₁ l).core x = (W₀ l).core x := hW₁_band_eq l (x, ⟨0, mem_closedBall_self zero_le_one⟩) hxb
          have hy0 : (W₁ l).core y = (W₀ l).core y := hW₁_band_eq l (y, ⟨0, mem_closedBall_self zero_le_one⟩) hyb
          linarith [(pre.W_self_band_clear l x y hne (hx0.symm.trans (hEq.trans hy0))).1]
        · push Not at hyb
          exfalso
          have hx0 : (W₁ l).core x = (W₀ l).core x := hW₁_band_eq l (x, ⟨0, mem_closedBall_self zero_le_one⟩) hxb
          exact hW₁_band_self_avoid l y hyb ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hxb, hx0.symm.trans hEq⟩
      · push Not at hxb
        by_cases hyb : bS l ≤ ‖(y : Euc 2)‖
        · exfalso
          have hy0 : (W₁ l).core y = (W₀ l).core y := hW₁_band_eq l (y, ⟨0, mem_closedBall_self zero_le_one⟩) hyb
          exact hW₁_band_self_avoid l x hxb ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), hyb, hy0.symm.trans hEq.symm⟩
        · push Not at hyb; exact ⟨hxb, hyb⟩ }⟩

end Stage1PushBuilder

end Poincare4DModern.Core
