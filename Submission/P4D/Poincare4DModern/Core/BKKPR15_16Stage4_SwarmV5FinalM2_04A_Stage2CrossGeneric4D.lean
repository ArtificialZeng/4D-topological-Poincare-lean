import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM2_04A1_Stage2Setup4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #69 — Frontier #2 Final M2 Module 04A: Stage 2 Cross-Generic Whitney Induction (`W₂ → W'`)

Adapts `#64`'s compiled `SwarmV5M2Push_04_FinalM2Closure` onto `#66`'s frozen consolidated seam
`(fb : SwarmV5FinalBase η_fill P A, pre : SwarmV5FinalM1Pre fb)` and Stage 1 output
`st1 : SwarmV5FinalStage1Push fb pre ε_max`, adding:
- Step 2.0 (`swarmV5FinalM2_disc_avoid_finite_curves_fixCompact`): avoids all touching 1D pairing
  segments in `swarmV5FinalUSegSet fb k b` (`W'_avoid_U_segs`), appending the compact union `Γ` to
  `ClosedAvoid` for the subsequent steps;
- Augmented finite avoidance set `Z_avoid = (Z_self_prev ∪ Z_pair_prev) ∪ (Z_prev_U ∪ Z_UM)`
  discharging `cap_avoid_W'_dp` and `W'_avoid_U_M_par_hits` simultaneously with `hW'_no_triple`;
- Unified fixed compact `swarmV5FinalM2KChart fb l` preserving `hW'_own_bodyPunc`, `hW'_q_ev`,
  `hW'_bodyDisc_eq`, and `hW'_sym_hit`/`hW'_sym_tr`;
- Direct preservation of `hW'_env_small_fine` via `Set.range (W' l).framing ⊆ Set.range (st1.W₂ l).framing`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Stage2Induction

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Output of Stage 2 induction: all pushed + cross-generic Whitney-disc fields required by
`SwarmV5FinalM2Sublemmas`. -/
structure SwarmV5FinalStage2W
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    {ε_max : fb.B.S3.S.κ → ℝ}
    (st1 : SwarmV5FinalStage1Push fb pre ε_max) where
  W' : ∀ k, CInfFramedDisc (fb.B.S3.S.b_W k)
  hW'_bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((W' k).extMap (handleToEuc4 p)) ∘ (W' k).extMap) (handleToEuc4 p))
  hW'_band_eq : ∀ k (p : StandardHandle), fb.B.S3.bandStart k ≤ ‖(p.1 : Euc 2)‖ →
    (W' k).framing p = (fb.B.S3.S.whitney k).framing p
  hW'_band_self_avoid : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < fb.B.S3.bandStart l →
    (W' l).core x ∉
      (fb.B.S3.S.whitney l).framing '' {p : StandardHandle | fb.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖}
  hW'_self_central : ∀ k (x y : ClosedD2), x ≠ y → (W' k).core x = (W' k).core y →
    ‖(x : Euc 2)‖ < fb.B.S3.bandStart k ∧ ‖(y : Euc 2)‖ < fb.B.S3.bandStart k
  hW'_env_small_fine : ∀ l, HasControlDiameter r
    (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega))
    (Set.range (W' l).framing ∪ pre.closedEnvelope l)
  hW'_lf : LocallyFinite fun k => Set.range (W' k).framing
  hW'_central_collar : ∀ k (x : ClosedD2), ‖(x : Euc 2)‖ < 1 →
    (W' k).core x ∉ (fb.B.S3.S.outerCollar k).collarMap '' outerCollarClosedHalf
  hW'_foreign_collar : ∀ k l, k ≠ l →
    Disjoint (Set.range (W' k).core) (Set.range (fb.B.S3.S.outerCollar l).collarMap)
  hW'_q_ev : ∀ k (x : ClosedD2), (fb.B.S3.S.whitney k).core x = fb.B.S3.pkg.q k →
    discCoreMap4D (W' k) =ᶠ[𝓝 x.1] discCoreMap4D (fb.B.S3.S.whitney k)
  hW'_own_bodyPunc : ∀ k (x : ClosedD2),
    (W' k).core x ∈ swarmV5FinalM2BodySet fb k →
    (W' k).core x = (fb.B.S3.S.whitney k).core x
  hW'_foreign_bodyPunc : ∀ k l, k ≠ l →
    Disjoint (Set.range (W' l).core) (swarmV5FinalM2BodySet fb k)
  hW'_bodyDisc_eq : ∀ l (x : ClosedD2),
    (fb.B.S3.S.whitney l).core x ∈ (fb.B.S3.pkg.CC.chart l).chart.scaledEmbed '' swarmV5SealBodyModelDisc →
    (W' l).core x = (fb.B.S3.S.whitney l).core x
  hW'_transverse : ∀ (k l : fb.B.S3.S.κ) (x y : ClosedD2), (k, x) ≠ (l, y) →
    IsManifoldTransverseAt 4 (discCoreMap4D (W' k)) (discCoreMap4D (W' l)) x.1 y.1
  hW'_no_triple : ∀ (k l m : fb.B.S3.S.κ) (x y z : ClosedD2),
    (k, x) ≠ (l, y) → (k, x) ≠ (m, z) → (l, y) ≠ (m, z) →
    (W' k).core x = (W' l).core y → (W' k).core x ≠ (W' m).core z
  hW'_outer_meridian_disj : ∀ k l (b : Bool),
    Disjoint (Set.range (W' l).core)
      (fb.B.S3.pkg.rawMeridianFraming k b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  hW'_sym_hit : ∀ k, (W' k).core (pre.x_sym k) = pre.sym_q k
  hW'_sym_tr : ∀ k, IsManifoldTransverseAt 4 (discCoreMap4D (W' k))
    (swarmV5SphereCoreAt (st1.symFam.sph k).sphere symHitPole) (pre.x_sym k).1 0
  hW'_sym_clear : ∀ l k (x : ClosedD2) (u : SphereS2),
    (st1.symFam.sph k).sphere.core u = (W' l).core x → l = k ∧ x = pre.x_sym k ∧ u = symHitPole
  cap_whitney_transverse : ∀ k l (b : Bool) (x y : ClosedD2),
    IsManifoldTransverseAt 4
      (if b then discCoreMap4D (fb.U.meridianB_tubed k) else discCoreMap4D (fb.U.meridianA_tubed k))
      (discCoreMap4D (W' l)) x.1 y.1
  cap_avoid_W'_dp : ∀ k b (x : ClosedD2) (l₁ l₂ : fb.B.S3.S.κ) (y₁ y₂ : ClosedD2),
    (l₁, y₁) ≠ (l₂, y₂) → (W' l₁).core y₁ = (W' l₂).core y₂ →
    swarmV5FinalUCore fb k b x ≠ (W' l₁).core y₁
  W'_avoid_U_segs : ∀ k l (b : Bool) (x : ClosedD2),
    x ∈ swarmV5FinalUSegSet fb k b → swarmV5FinalUCore fb k b x ∉ Set.range (W' l).core
  W'_avoid_U_M_par_hits : ∀ k l m (b s : Bool) (x u : ClosedD2),
    swarmV5FinalUCore fb k b x = (if s then (pre.MB_par m).core else (pre.MA_par m).core) u →
    swarmV5FinalUCore fb k b x ∉ Set.range (W' l).core

set_option maxHeartbeats 4000000 in
/-- **Main Stage 2 Theorem (`swarmV5FinalM2_exists_stage2W`)**:
Unconditionally upgrades ANY `st1 : SwarmV5FinalStage1Push fb pre ε_max` to `SwarmV5FinalStage2W fb pre st1`. -/
theorem swarmV5FinalM2_exists_stage2W
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    {ε_max : fb.B.S3.S.κ → ℝ}
    (st1 : SwarmV5FinalStage1Push fb pre ε_max) :
    Nonempty (SwarmV5FinalStage2W fb pre st1) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  let κ := fb.B.S3.S.κ
  let W₀ : ∀ l : κ, CInfFramedDisc (fb.B.S3.S.b_W l) := fb.B.S3.S.whitney
  let bS : κ → ℝ := fb.B.S3.bandStart
  have hbS_pos : ∀ l : κ, 0 < bS l := fb.B.S3.bandStart_pos
  have hbS_le1 : ∀ l : κ, bS l ≤ 1 := fun l => (fb.B.S3.bandStart_lt_half l).le.trans (by norm_num)
  have hCnt : Countable κ := swarmW09B_countable_of_locallyFinite_nonempty st1.hW₂_lf fun l =>
    ⟨(st1.W₂ l).core ⟨0, mem_closedBall_self zero_le_one⟩,
      (st1.W₂ l).range_core_subset ⟨⟨0, mem_closedBall_self zero_le_one⟩, rfl⟩⟩
  let hEnc : Encodable κ := @Encodable.ofCountable κ hCnt
  let enum : κ → ℕ := @Encodable.encode κ hEnc
  have henum_inj : Function.Injective enum := @Encodable.encode_injective κ hEnc
  choose E_seg hEseg_fin hEseg_sub using swarmV5FinalM2_U_seg_endpoints_finite fb
  -- Inductive step `n → n + 1`
  have hStep : ∀ (n : ℕ) (S : SwarmV5FinalStage2State fb pre st1 enum n),
      ∃ S' : SwarmV5FinalStage2State fb pre st1 enum (n + 1),
        ∀ l, enum l < n → S'.D l = S.D l ∧ S'.V_fix l = S.V_fix l := by
    intro n S
    by_cases hex : ∃ l₀ : κ, enum l₀ = n
    swap
    · have hlt : ∀ {a : κ}, enum a < n + 1 → enum a < n := fun {a} ha =>
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ha) fun h => hex ⟨a, h⟩
      exact ⟨{
        D := S.D, V_fix := S.V_fix, hVf_open := S.hVf_open, hKc_sub := S.hKc_sub,
        hVf_map := S.hVf_map, hVf_core := S.hVf_core, sub := S.sub, band_eq := S.band_eq,
        bij := S.bij, self_central := S.self_central, cl_avoid := S.cl_avoid,
        self_tr := fun l hl => S.self_tr l (hlt hl),
        pair_tr := fun k l hk hl => S.pair_tr k l (hlt hk) (hlt hl),
        no_triple := fun k l m x y z hk hl hm => S.no_triple k l m x y z (hlt hk) (hlt hl) (hlt hm),
        cap_tr := fun l hl => S.cap_tr l (hlt hl),
        cap_avoid_dp := fun k b x l₁ l₂ y₁ y₂ h1 h2 => S.cap_avoid_dp k b x l₁ l₂ y₁ y₂ (hlt h1) (hlt h2),
        avoid_U_segs := fun l hl => S.avoid_U_segs l (hlt hl),
        avoid_UM := fun l hl => S.avoid_UM l (hlt hl),
        init_ge := fun l hl => S.init_ge l (Nat.le_of_succ_le hl) }, fun _ _ => ⟨rfl, rfl⟩⟩
    obtain ⟨l₀, hl₀_eq⟩ := hex
    have hlt_of_ne : ∀ {a : κ}, enum a < n + 1 → a ≠ l₀ → enum a < n := fun {a} ha hne =>
      Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ha) fun he => hne (henum_inj (he.trans hl₀_eq.symm))
    let NearPrev : Set κ :=
      {m : κ | enum m < n ∧ (Set.range (st1.W₂ l₀).framing ∩ Set.range (st1.W₂ m).framing).Nonempty}
    have hNearPrev_fin : NearPrev.Finite :=
      (swarmV5M2_locallyFinite_finite_inter_compact st1.hW₂_lf
        (isCompact_range (st1.W₂ l₀).framing.continuous)).subset fun _ h => h.2
    let NearU : Set κ := {k : κ | (Set.range (st1.W₂ l₀).framing ∩
      ((fb.B.S3.pkg.lift k).model.toThickened.thickening ∪
        Set.range (fb.U.meridianA_tubed k).framing ∪ Set.range (fb.U.meridianB_tubed k).framing)).Nonempty}
    have hNearU_fin : NearU.Finite :=
      swarmV5M2_locallyFinite_finite_inter_compact fb.U.transverse_lf
        (isCompact_range (st1.W₂ l₀).framing.continuous)
    let NearM : Set κ := {m : κ | (Set.range (st1.W₂ l₀).framing ∩ pre.closedEnvelope m).Nonempty}
    have hNearM_fin : NearM.Finite :=
      swarmV5M2_locallyFinite_finite_inter_compact pre.env_lf
        (isCompact_range (st1.W₂ l₀).framing.continuous)
    let _ : Fintype NearPrev := hNearPrev_fin.fintype
    let _ : Fintype NearU := hNearU_fin.fintype
    let Np : ℕ := Fintype.card NearPrev
    let Nu : ℕ := Fintype.card NearU
    let ePrev : Fin Np ≃ NearPrev := (Fintype.equivFin NearPrev).symm
    let eU : Fin Nu ≃ NearU := (Fintype.equivFin NearU).symm
    let bPrev : Fin Np → FramedDiskBoundary M (∅ : Set M) := fun i => swarmV5M2EraseBdy (S.D (ePrev i).1)
    let EPrev : ∀ i : Fin Np, CInfFramedDisc (bPrev i) := fun i => swarmV5M2EraseDisc (S.D (ePrev i).1)
    let bUA : Fin Nu → FramedDiskBoundary M (∅ : Set M) := fun i => swarmV5M2EraseBdy (fb.U.meridianA_tubed (eU i).1)
    let EUA : ∀ i : Fin Nu, CInfFramedDisc (bUA i) := fun i => swarmV5M2EraseDisc (fb.U.meridianA_tubed (eU i).1)
    let bUB : Fin Nu → FramedDiskBoundary M (∅ : Set M) := fun i => swarmV5M2EraseBdy (fb.U.meridianB_tubed (eU i).1)
    let EUB : ∀ i : Fin Nu, CInfFramedDisc (bUB i) := fun i => swarmV5M2EraseDisc (fb.U.meridianB_tubed (eU i).1)
    let bUAll := swarmV5M2AppendBdy bUA bUB
    let EUAll := swarmV5M2AppendDisc EUA EUB
    let bAll := swarmV5M2AppendBdy bPrev bUAll
    let EAll := swarmV5M2AppendDisc EPrev EUAll
    have hePrev_val : ∀ m (hm : m ∈ NearPrev), (ePrev (ePrev.symm ⟨m, hm⟩)).1 = m := fun m hm =>
      congrArg Subtype.val (ePrev.apply_symm_apply ⟨m, hm⟩)
    have heU_val : ∀ k (hk : k ∈ NearU), (eU (eU.symm ⟨k, hk⟩)).1 = k := fun k hk =>
      congrArg Subtype.val (eU.apply_symm_apply ⟨k, hk⟩)
    have hU_mem_fr : ∀ k (b : Bool) (u : ClosedD2), swarmV5FinalUCore fb k b u ∈
        Set.range (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) := by
      intro k b u; cases b
      · exact (fb.U.meridianA_tubed k).range_core_subset ⟨u, rfl⟩
      · exact (fb.U.meridianB_tubed k).range_core_subset ⟨u, rfl⟩
    have hU_avoid_W0_band_K : ∀ k (b : Bool) (u x : ClosedD2),
        (W₀ l₀).core x = swarmV5FinalUCore fb k b u →
        ‖(x : Euc 2)‖ < bS l₀ ∧ x.1 ∉ swarmV5FinalM2KChart fb l₀ := by
      intro k b u x hEq
      have huf := hU_mem_fr k b u
      constructor
      · by_contra hge; push Not at hge
        exact Set.disjoint_left.mp (fb.U_cap_avoid_whitney_band k l₀ b) huf
          ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hge, hEq⟩
      · rintro ⟨x', hx'4, hxx'⟩
        rw [(Subtype.ext hxx' : x' = x)] at hx'4
        exact Set.disjoint_left.mp (fb.U_avoid_whitney_in_chart k l₀ b) huf ⟨⟨x, hEq⟩, hEq ▸ hx'4⟩
    -- Step 2.0: Finite 1D pairing segments `Γ` for `k ∈ NearU`
    let AllSeg : Set (κ × Bool × ClosedD2 × ClosedD2) :=
      ⋃ k ∈ NearU, ⋃ b : Bool, (fun e : ClosedD2 × ClosedD2 => (k, b, e.1, e.2)) '' E_seg k b
    have hAllSeg_fin : AllSeg.Finite :=
      hNearU_fin.biUnion fun k _ => Set.finite_iUnion fun b => (hEseg_fin k b).image _
    let _ : Fintype AllSeg := hAllSeg_fin.fintype
    let Ns : ℕ := Fintype.card AllSeg
    let eSeg : Fin Ns ≃ AllSeg := (Fintype.equivFin AllSeg).symm
    let γ : Fin Ns → ℝ → M := fun i t =>
      (if (eSeg i).1.2.1 then discCoreMap4D (fb.U.meridianB_tubed (eSeg i).1.1)
       else discCoreMap4D (fb.U.meridianA_tubed (eSeg i).1.1))
        ((1 - t) • (eSeg i).1.2.2.1.1 + t • (eSeg i).1.2.2.2.1)
    have hγ_sm : ∀ i : Fin Ns, ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ (γ i) := fun i => by
      dsimp only [γ]; split_ifs
      · exact swarmV5FinalM2_contMDiff_discSeg (fb.U.meridianB_tubed _) _ _
      · exact swarmV5FinalM2_contMDiff_discSeg (fb.U.meridianA_tubed _) _ _
    have hγ_on_Icc : ∀ (i : Fin Ns) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
        γ i t = swarmV5FinalUCore fb (eSeg i).1.1 (eSeg i).1.2.1
          (closedD2Seg (eSeg i).1.2.2.1 (eSeg i).1.2.2.2 t ht.1 ht.2) := fun i t ht => by
      dsimp only [γ, swarmV5FinalUCore]
      have hv : ((1 - t) • (eSeg i).1.2.2.1.1 + t • (eSeg i).1.2.2.2.1) =
          (closedD2Seg (eSeg i).1.2.2.1 (eSeg i).1.2.2.2 t ht.1 ht.2).1 := rfl
      rw [hv]; cases (eSeg i).1.2.1 <;> simp [discCoreMap4D_eq_core]
    let Γ : Set M := ⋃ i : Fin Ns, γ i '' Set.Icc (0 : ℝ) 1
    have hΓ_cl : IsClosed Γ := isClosed_iUnion_of_finite fun i =>
      (isCompact_Icc.image (hγ_sm i).continuous).isClosed
    have hΓ_covers : ∀ k ∈ NearU, ∀ (b : Bool) (u : ClosedD2),
        u ∈ swarmV5FinalUSegSet fb k b → swarmV5FinalUCore fb k b u ∈ Γ := by
      intro k hk b u hu
      obtain ⟨e, he, t, rfl⟩ := Set.mem_iUnion₂.mp (hEseg_sub k b hu)
      have hmem : (k, b, e.1, e.2) ∈ AllSeg :=
        Set.mem_iUnion₂.mpr ⟨k, hk, Set.mem_iUnion.mpr ⟨b, e, he, rfl⟩⟩
      let i : Fin Ns := eSeg.symm ⟨(k, b, e.1, e.2), hmem⟩
      have hi : (eSeg i).1 = (k, b, e.1, e.2) := congrArg Subtype.val (eSeg.apply_symm_apply _)
      refine Set.mem_iUnion.mpr ⟨i, t.1, t.2, ?_⟩
      rw [hγ_on_Icc i t.1 t.2]
      have hcongr : ∀ q₁ q₂ : κ × Bool × ClosedD2 × ClosedD2, q₁ = q₂ →
          swarmV5FinalUCore fb q₁.1 q₁.2.1 (closedD2Seg q₁.2.2.1 q₁.2.2.2 t.1 t.2.1 t.2.2) =
          swarmV5FinalUCore fb q₂.1 q₂.2.1 (closedD2Seg q₂.2.2.1 q₂.2.2.2 t.1 t.2.1 t.2.2) :=
        fun _ _ h => by subst h; rfl
      exact hcongr _ _ hi
    have hγ_central : ∀ (i : Fin Ns) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → ∀ x : ClosedD2,
        (st1.W₂ l₀).core x = γ i t → ‖x.1‖ < bS l₀ ∧ x.1 ∉ swarmV5FinalM2KChart fb l₀ := by
      intro i t ht x hEq
      rw [hγ_on_Icc i t ht] at hEq
      constructor
      · by_contra hge; push Not at hge
        have h0 := st1.hW₂_band_eq l₀ (x, ⟨0, mem_closedBall_self zero_le_one⟩) hge
        exact not_le.mpr (hU_avoid_W0_band_K _ _ _ x (h0.symm.trans hEq)).1 hge
      · intro hxK
        have h0 := st1.hVf_core l₀ x (st1.hKc_sub l₀ hxK)
        exact (hU_avoid_W0_band_K _ _ _ x (h0.symm.trans hEq)).2 hxK
    obtain ⟨r0, hr0_pos, hr0_lt, Vf0, hVf0_open, hKc_Vf0, φ0, hφ0_cd, hφ0_supp, hφ0_bd, hφ0_Vf, _,
        hD0_selfC, hD0_cl0, hD0_disjΓ⟩ :=
      swarmV5FinalM2_disc_avoid_finite_curves_fixCompact γ hγ_sm (st1.W₂ l₀) (hbS_pos l₀) (hbS_le1 l₀)
        (swarmV5FinalM2_KChart_closed fb l₀) (st1.hW₂_bij l₀) (st1.hW₂_self_central l₀) hγ_central
        (swarmV5FinalM2_stage2_ClosedAvoid_closed st1 l₀) (swarmV5FinalM2_stage2_W2_clAv st1 l₀) zero_lt_one
    let D0 := collarShearDisc (st1.W₂ l₀) hr0_pos hr0_lt (hbS_le1 l₀) φ0 hφ0_cd hφ0_supp hφ0_bd (st1.hW₂_bij l₀)
    have hD0_sub : Set.range D0.framing ⊆ Set.range (st1.W₂ l₀).framing := collarShearDisc_range_subset _ _ _ _ _ _ _ _ _
    have hD0_band : ∀ p : StandardHandle, bS l₀ ≤ ‖(p.1 : Euc 2)‖ → D0.framing p = (st1.W₂ l₀).framing p :=
      fun p hp => collarShearDisc_framing_eq_of_norm_ge _ _ _ _ _ _ _ _ _ hp
    have hD0_bij := collarShearDisc_bijective_fderiv (st1.W₂ l₀) hr0_pos hr0_lt (hbS_le1 l₀) φ0 hφ0_cd hφ0_supp hφ0_bd (st1.hW₂_bij l₀)
    have hD0_Vf0_map : ∀ u ∈ Vf0, discCoreMap4D D0 u = discCoreMap4D (st1.W₂ l₀) u := fun u hu => by
      rw [collarShearDisc_discCoreMap4D_eq]; dsimp only; rw [hφ0_Vf u hu]; rfl
    have hD0_Vf0_core : ∀ x : ClosedD2, x.1 ∈ Vf0 → D0.core x = (st1.W₂ l₀).core x := fun x hx => by
      rw [collarShearDisc_core_eq, hφ0_Vf x.1 hx, swarmV5M2_disc_extMap_core_eq]
    let ClAv' : Set M := swarmV5FinalM2Stage2ClosedAvoid st1 l₀ ∪ Γ
    have hClAv'_cl : IsClosed ClAv' := (swarmV5FinalM2_stage2_ClosedAvoid_closed st1 l₀).union hΓ_cl
    have hD0_cl' : ∀ x : ClosedD2, ‖x.1‖ < bS l₀ → x.1 ∉ swarmV5FinalM2KChart fb l₀ → D0.core x ∉ ClAv' :=
      fun x hx hxK hm => hm.elim (hD0_cl0 x hx hxK) (fun hG => Set.disjoint_left.mp hD0_disjΓ ⟨x, rfl⟩ hG)
    -- Finite avoidance set `Z_avoid = (Z_self_prev ∪ Z_pair_prev) ∪ (Z_prev_U ∪ Z_UM)`
    have hPrev_self_fin : ∀ m ∈ NearPrev, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (S.D m).core p.1 = (S.D m).core p.2}.Finite :=
      fun m hm => (swarmV5M2_collar_stability_self P.orient (S.D m) (S.bij m)
        (fun x y hne hEq => let h := S.self_central m x y hne hEq; ⟨h.1.trans_le (hbS_le1 m), h.2.1.trans_le (hbS_le1 m)⟩)
        (S.self_tr m hm.1)).1
    have hPrev_pair_fin : ∀ m₁ ∈ NearPrev, ∀ m₂ ∈ NearPrev, m₁ ≠ m₂ →
        {p : ClosedD2 × ClosedD2 | (S.D m₁).core p.1 = (S.D m₂).core p.2}.Finite := fun m₁ hm₁ m₂ hm₂ hne =>
      swarmV5FinalM2_finite_disc_inter (S.D m₁) (S.D m₂) fun x y hEq =>
        ((manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp
          (S.pair_tr m₁ m₂ hm₁.1 hm₂.1 hne x y (by simpa only [discCoreMap4D_eq_core] using hEq))) hEq
    have hPrev_U_fin : ∀ m ∈ NearPrev, ∀ k (b : Bool),
        {p : ClosedD2 × ClosedD2 | (S.D m).core p.1 = swarmV5FinalUCore fb k b p.2}.Finite := fun m hm k b => by
      cases b
      · exact swarmV5FinalM2_finite_disc_inter (S.D m) (fb.U.meridianA_tubed k) fun x y =>
          swarmV5M2_isManifoldTransverseAt_symm (S.cap_tr m hm.1 k false y x)
      · exact swarmV5FinalM2_finite_disc_inter (S.D m) (fb.U.meridianB_tubed k) fun x y =>
          swarmV5M2_isManifoldTransverseAt_symm (S.cap_tr m hm.1 k true y x)
    have hUM_fin : ∀ k m (b s : Bool),
        {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb k b p.1 = (swarmV5FinalM2ParDisc pre m s).core p.2}.Finite :=
      fun k m b s => by
        cases b <;> cases s
        · exact swarmV5FinalM2_finite_disc_inter (fb.U.meridianA_tubed k) (pre.MA_par m) (pre.U_transverse_M_par k m false false)
        · exact swarmV5FinalM2_finite_disc_inter (fb.U.meridianA_tubed k) (pre.MB_par m) (pre.U_transverse_M_par k m false true)
        · exact swarmV5FinalM2_finite_disc_inter (fb.U.meridianB_tubed k) (pre.MA_par m) (pre.U_transverse_M_par k m true false)
        · exact swarmV5FinalM2_finite_disc_inter (fb.U.meridianB_tubed k) (pre.MB_par m) (pre.U_transverse_M_par k m true true)
    let Z_self_prev : Set M := ⋃ m ∈ NearPrev,
      (fun p : ClosedD2 × ClosedD2 => (S.D m).core p.1) '' {p | p.1 ≠ p.2 ∧ (S.D m).core p.1 = (S.D m).core p.2}
    let Z_pair_prev : Set M := ⋃ m₁ ∈ NearPrev, ⋃ m₂ ∈ NearPrev,
      if m₁ = m₂ then (∅ : Set M) else
        (fun p : ClosedD2 × ClosedD2 => (S.D m₁).core p.1) '' {p | (S.D m₁).core p.1 = (S.D m₂).core p.2}
    let Z_prev_U : Set M := ⋃ m ∈ NearPrev, ⋃ k ∈ NearU, ⋃ b : Bool,
      (fun p : ClosedD2 × ClosedD2 => (S.D m).core p.1) '' {p | (S.D m).core p.1 = swarmV5FinalUCore fb k b p.2}
    let Z_UM : Set M := ⋃ k ∈ NearU, ⋃ m ∈ NearM, ⋃ b : Bool, ⋃ s : Bool,
      (fun p : ClosedD2 × ClosedD2 => swarmV5FinalUCore fb k b p.1) ''
        {p | swarmV5FinalUCore fb k b p.1 = (swarmV5FinalM2ParDisc pre m s).core p.2}
    let Z_avoid : Set M := (Z_self_prev ∪ Z_pair_prev) ∪ (Z_prev_U ∪ Z_UM)
    have hZ_fin : Z_avoid.Finite :=
      ((hNearPrev_fin.biUnion fun m hm => (hPrev_self_fin m hm).image _).union
        (hNearPrev_fin.biUnion fun m₁ hm₁ => hNearPrev_fin.biUnion fun m₂ hm₂ => by
          split_ifs with hEq; exact Set.finite_empty; exact (hPrev_pair_fin m₁ hm₁ m₂ hm₂ hEq).image _)).union
        ((hNearPrev_fin.biUnion fun m hm => hNearU_fin.biUnion fun k _ =>
            Set.finite_iUnion fun b => (hPrev_U_fin m hm k b).image _).union
          (hNearU_fin.biUnion fun k _ => hNearM_fin.biUnion fun m _ =>
            Set.finite_iUnion fun b => Set.finite_iUnion fun s => (hUM_fin k m b s).image _))
    have hE_bdy_in_Cl : ∀ (j : Fin (Np + (Nu + Nu))) (y : ClosedD2), ‖(y : Euc 2)‖ = 1 →
        (EAll j).core y ∈ ClAv' := fun j y hy1 => Or.inl <| by
      rcases swarmV5M2_fin_add_cases j with ⟨i, rfl⟩ | ⟨j', rfl⟩
      · rw [swarmV5M2AppendDisc_core_left]
        have hml : (ePrev i).1 ≠ l₀ := fun h => by have := (ePrev i).2.1; rw [h, hl₀_eq] at this; exact lt_irrefl _ this
        have hyb : bS (ePrev i).1 ≤ ‖y.1‖ := (hbS_le1 (ePrev i).1).trans hy1.ge
        have h1 : (EPrev i).core y = (W₀ (ePrev i).1).core y :=
          (S.band_eq (ePrev i).1 (y, ⟨0, mem_closedBall_self zero_le_one⟩) hyb).trans
            (st1.hW₂_band_eq (ePrev i).1 (y, ⟨0, mem_closedBall_self zero_le_one⟩) hyb)
        rw [h1]; exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨(ePrev i).1, hml, y, hyb, rfl⟩)))
      · rw [swarmV5M2AppendDisc_core_right]
        have hyh : (1 / 2 : ℝ) ≤ ‖y.1‖ := by linarith
        rcases swarmV5M2_fin_add_cases j' with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · rw [swarmV5M2AppendDisc_core_left]
          have h1 : (EUA i).core y = fb.B.S3.pkg.rawMeridianFraming (eU i).1 false (y, ⟨0, mem_closedBall_self zero_le_one⟩) :=
            fb.U.meridianA_tubed_outer_eq (eU i).1 (y, ⟨0, mem_closedBall_self zero_le_one⟩) hyh
          rw [h1]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr
            ⟨(eU i).1, Set.mem_iUnion.mpr ⟨false, (y, ⟨0, mem_closedBall_self zero_le_one⟩), hyh, rfl⟩⟩)))))
        · rw [swarmV5M2AppendDisc_core_right]
          have h1 : (EUB i).core y = fb.B.S3.pkg.rawMeridianFraming (eU i).1 true (y, ⟨0, mem_closedBall_self zero_le_one⟩) :=
            fb.U.meridianB_tubed_outer_eq (eU i).1 (y, ⟨0, mem_closedBall_self zero_le_one⟩) hyh
          rw [h1]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr
            ⟨(eU i).1, Set.mem_iUnion.mpr ⟨true, (y, ⟨0, mem_closedBall_self zero_le_one⟩), hyh, rfl⟩⟩)))))
    have hE_central : ∀ (Dc : CInfFramedDisc (fb.B.S3.S.b_W l₀)),
        (∀ p : StandardHandle, bS l₀ ≤ ‖(p.1 : Euc 2)‖ → Dc.framing p = (st1.W₂ l₀).framing p) →
        (∀ x : ClosedD2, x.1 ∈ swarmV5FinalM2KChart fb l₀ → Dc.core x = (st1.W₂ l₀).core x) →
        (∀ x : ClosedD2, ‖x.1‖ < bS l₀ → x.1 ∉ swarmV5FinalM2KChart fb l₀ → Dc.core x ∉ ClAv') →
        ∀ (j : Fin (Np + (Nu + Nu))) (x y : ClosedD2), Dc.core x = (EAll j).core y →
          ‖x.1‖ < bS l₀ ∧ ‖y.1‖ < 1 ∧ x.1 ∉ swarmV5FinalM2KChart fb l₀ := by
      intro Dc hband hKc hcl j x y hEq
      have hx_lt : ‖x.1‖ < bS l₀ := by
        by_contra hge; push Not at hge
        have h2 : Dc.core x = (st1.W₂ l₀).core x := hband (x, ⟨0, mem_closedBall_self zero_le_one⟩) hge
        have h0 : (st1.W₂ l₀).core x = (W₀ l₀).core x := st1.hW₂_band_eq l₀ (x, ⟨0, mem_closedBall_self zero_le_one⟩) hge
        rcases swarmV5M2_fin_add_cases j with ⟨i, rfl⟩ | ⟨j', rfl⟩
        · rw [swarmV5M2AppendDisc_core_left] at hEq
          have hml : (ePrev i).1 ≠ l₀ := fun h => by have := (ePrev i).2.1; rw [h, hl₀_eq] at this; exact lt_irrefl _ this
          exact Set.disjoint_left.mp (st1.hW₂_outer_clear l₀ (ePrev i).1 (Ne.symm hml))
            ⟨x, hge, h2.symm.trans hEq⟩ (S.sub (ePrev i).1 ((S.D _).range_core_subset ⟨y, rfl⟩))
        · rw [swarmV5M2AppendDisc_core_right] at hEq
          rcases swarmV5M2_fin_add_cases j' with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · rw [swarmV5M2AppendDisc_core_left] at hEq
            exact not_le.mpr (hU_avoid_W0_band_K (eU i).1 false y x (h0.symm.trans (h2.symm.trans hEq))).1 hge
          · rw [swarmV5M2AppendDisc_core_right] at hEq
            exact not_le.mpr (hU_avoid_W0_band_K (eU i).1 true y x (h0.symm.trans (h2.symm.trans hEq))).1 hge
      have hx_notK : x.1 ∉ swarmV5FinalM2KChart fb l₀ := fun hxK => by
        have h0 : Dc.core x = (W₀ l₀).core x := (hKc x hxK).trans (st1.hVf_core l₀ x (st1.hKc_sub l₀ hxK))
        rcases swarmV5M2_fin_add_cases j with ⟨i, rfl⟩ | ⟨j', rfl⟩
        · rw [swarmV5M2AppendDisc_core_left] at hEq
          have hml : (ePrev i).1 ≠ l₀ := fun h => by have := (ePrev i).2.1; rw [h, hl₀_eq] at this; exact lt_irrefl _ this
          obtain ⟨x', hx'4, hxx'⟩ := hxK; rw [(Subtype.ext hxx' : x' = x)] at hx'4
          exact Set.disjoint_left.mp (swarmV5FinalM2_stage2_state_foreign_chart S (ePrev i).1 l₀ hml)
            ⟨y, hEq.symm.trans h0⟩ ⟨⟨x, rfl⟩, hx'4⟩
        · rw [swarmV5M2AppendDisc_core_right] at hEq
          rcases swarmV5M2_fin_add_cases j' with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · rw [swarmV5M2AppendDisc_core_left] at hEq
            exact (hU_avoid_W0_band_K (eU i).1 false y x (h0.symm.trans hEq)).2 hxK
          · rw [swarmV5M2AppendDisc_core_right] at hEq
            exact (hU_avoid_W0_band_K (eU i).1 true y x (h0.symm.trans hEq)).2 hxK
      have hy_lt : ‖y.1‖ < 1 := by
        by_contra hge
        have hy1 : ‖y.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp y.2) (not_lt.mp hge)
        exact hcl x hx_lt hx_notK (hEq ▸ hE_bdy_in_Cl j y hy1)
      exact ⟨hx_lt, hy_lt, hx_notK⟩
    -- Step 2a: self-transversality on `D0`
    obtain ⟨ra, hra0, hralt, Vfa, hVfa_open, hKc_Vfa, φa, hφa_cd, hφa_supp, hφa_bd, hφa_Vf, _,
        hDa_selfC, hDa_selfTr, hDa_cl, _⟩ :=
      swarmV5M2_disc_make_self_transverse_fixCompact P.orient (K_S := (∅ : Set M)) (mS := 0) Fin.elim0
        D0 (hbS_pos l₀) (hbS_le1 l₀) (swarmV5FinalM2_KChart_closed fb l₀) (fun j => j.elim0)
        hD0_bij hD0_selfC hClAv'_cl hD0_cl' (fun j => j.elim0) zero_lt_one
    let Da := collarShearDisc D0 hra0 hralt (hbS_le1 l₀) φa hφa_cd hφa_supp hφa_bd hD0_bij
    have hDa_sub : Set.range Da.framing ⊆ Set.range (st1.W₂ l₀).framing :=
      (collarShearDisc_range_subset _ _ _ _ _ _ _ _ _).trans hD0_sub
    have hDa_band : ∀ p : StandardHandle, bS l₀ ≤ ‖(p.1 : Euc 2)‖ → Da.framing p = (st1.W₂ l₀).framing p :=
      fun p hp => (collarShearDisc_framing_eq_of_norm_ge _ _ _ _ _ _ _ _ _ hp).trans (hD0_band p hp)
    have hDa_bij := collarShearDisc_bijective_fderiv D0 hra0 hralt (hbS_le1 l₀) φa hφa_cd hφa_supp hφa_bd hD0_bij
    have hDa_Vfa_map : ∀ u ∈ Vfa, discCoreMap4D Da u = discCoreMap4D D0 u := fun u hu => by
      rw [collarShearDisc_discCoreMap4D_eq]; dsimp only; rw [hφa_Vf u hu]; rfl
    have hDa_Vfa_core : ∀ x : ClosedD2, x.1 ∈ Vfa → Da.core x = D0.core x := fun x hx => by
      rw [collarShearDisc_core_eq, hφa_Vf x.1 hx, swarmV5M2_disc_extMap_core_eq]
    have hDa_EC := hE_central Da hDa_band
      (fun x hx => (hDa_Vfa_core x (hKc_Vfa hx)).trans (hD0_Vf0_core x (hKc_Vf0 hx))) hDa_cl
    have hSD_core_eq : ∀ {m₁ m₂ : κ}, m₁ = m₂ → (S.D m₁).core = (S.D m₂).core := fun h => by subst h; rfl
    have hSD_map_eq : ∀ {m₁ m₂ : κ}, m₁ = m₂ → discCoreMap4D (S.D m₁) = discCoreMap4D (S.D m₂) := fun h => by subst h; rfl
    have hUA_core_eq : ∀ {k₁ k₂ : κ}, k₁ = k₂ → (fb.U.meridianA_tubed k₁).core = (fb.U.meridianA_tubed k₂).core := fun h => by subst h; rfl
    have hUA_map_eq : ∀ {k₁ k₂ : κ}, k₁ = k₂ → discCoreMap4D (fb.U.meridianA_tubed k₁) = discCoreMap4D (fb.U.meridianA_tubed k₂) := fun h => by subst h; rfl
    have hUB_core_eq : ∀ {k₁ k₂ : κ}, k₁ = k₂ → (fb.U.meridianB_tubed k₁).core = (fb.U.meridianB_tubed k₂).core := fun h => by subst h; rfl
    have hUB_map_eq : ∀ {k₁ k₂ : κ}, k₁ = k₂ → discCoreMap4D (fb.U.meridianB_tubed k₁) = discCoreMap4D (fb.U.meridianB_tubed k₂) := fun h => by subst h; rfl
    have hHitPrev : ∀ {m} (hm : m ∈ NearPrev) (x y : ClosedD2), Da.core x = (S.D m).core y →
        ‖x.1‖ < bS l₀ ∧ x.1 ∉ swarmV5FinalM2KChart fb l₀ := fun {m} hm x y hEq => by
      have h := hDa_EC (Fin.castAdd (Nu + Nu) (ePrev.symm ⟨m, hm⟩)) x y (by
        rw [swarmV5M2AppendDisc_core_left]
        change Da.core x = (S.D (ePrev (ePrev.symm ⟨m, hm⟩)).1).core y
        rw [hSD_core_eq (hePrev_val m hm)]; exact hEq)
      exact ⟨h.1, h.2.2⟩
    have hDa_Z_central : ∀ x : ClosedD2, Da.core x ∈ Z_avoid →
        ‖x.1‖ < bS l₀ ∧ x.1 ∉ swarmV5FinalM2KChart fb l₀ := by
      intro x hxZ
      rcases hxZ with (hZs | hZp) | (hZpu | hZum)
      · obtain ⟨m, hm, p, _, hpEq⟩ := Set.mem_iUnion₂.mp hZs; exact hHitPrev hm x p.1 hpEq.symm
      · obtain ⟨m₁, hm₁, hm₂⟩ := Set.mem_iUnion₂.mp hZp; obtain ⟨m₂, _, hm₃⟩ := Set.mem_iUnion₂.mp hm₂
        split_ifs at hm₃; exact hm₃.elim
        obtain ⟨p, _, hpEq⟩ := hm₃; exact hHitPrev hm₁ x p.1 hpEq.symm
      · obtain ⟨m, hm, hk⟩ := Set.mem_iUnion₂.mp hZpu; obtain ⟨k, _, hb⟩ := Set.mem_iUnion₂.mp hk
        obtain ⟨b, p, _, hpEq⟩ := Set.mem_iUnion.mp hb; exact hHitPrev hm x p.1 hpEq.symm
      · obtain ⟨k, hk, hm⟩ := Set.mem_iUnion₂.mp hZum; obtain ⟨m, _, hb⟩ := Set.mem_iUnion₂.mp hm
        obtain ⟨b, hs⟩ := Set.mem_iUnion.mp hb; obtain ⟨s, p, _, hpEq⟩ := Set.mem_iUnion.mp hs
        let i : Fin Nu := eU.symm ⟨k, hk⟩
        cases b
        · have h := hDa_EC (Fin.natAdd Np (Fin.castAdd Nu i)) x p.1 (by
            rw [swarmV5M2AppendDisc_core_right, swarmV5M2AppendDisc_core_left]
            change Da.core x = (fb.U.meridianA_tubed (eU i).1).core p.1
            rw [hUA_core_eq (heU_val k hk)]; exact hpEq.symm)
          exact ⟨h.1, h.2.2⟩
        · have h := hDa_EC (Fin.natAdd Np (Fin.natAdd Nu i)) x p.1 (by
            rw [swarmV5M2AppendDisc_core_right, swarmV5M2AppendDisc_core_right]
            change Da.core x = (fb.U.meridianB_tubed (eU i).1).core p.1
            rw [hUB_core_eq (heU_val k hk)]; exact hpEq.symm)
          exact ⟨h.1, h.2.2⟩
    -- Step 2b: mutual transversality & finite avoidance on `Da`
    obtain ⟨rb, hrb0, hrblt, Vfb, hVfb_open, hKc_Vfb, φb, hφb_cd, hφb_supp, hφb_bd, hφb_Vf, _,
        hDb_selfC, hDb_EC, hDb_cl, hDb_Z, ⟨eb_self, heb_self⟩, _, hDb_Etr⟩ :=
      swarmV5M2_disc_make_transverse_fixCompact P.orient (K_S := (∅ : Set M)) (mS := 0) Fin.elim0
        EAll hZ_fin Da (hbS_pos l₀) (hbS_le1 l₀) (swarmV5FinalM2_KChart_closed fb l₀) (fun j => j.elim0)
        hDa_bij hDa_selfC hDa_EC hDa_Z_central hClAv'_cl hDa_cl hE_bdy_in_Cl hDa_selfTr (fun j => j.elim0) zero_lt_one
    let Db := collarShearDisc Da hrb0 hrblt (hbS_le1 l₀) φb hφb_cd hφb_supp hφb_bd hDa_bij
    have hDb_sub : Set.range Db.framing ⊆ Set.range (st1.W₂ l₀).framing :=
      (collarShearDisc_range_subset _ _ _ _ _ _ _ _ _).trans hDa_sub
    have hDb_band : ∀ p : StandardHandle, bS l₀ ≤ ‖(p.1 : Euc 2)‖ → Db.framing p = (st1.W₂ l₀).framing p :=
      fun p hp => (collarShearDisc_framing_eq_of_norm_ge _ _ _ _ _ _ _ _ _ hp).trans (hDa_band p hp)
    have hDb_bij := collarShearDisc_bijective_fderiv Da hrb0 hrblt (hbS_le1 l₀) φb hφb_cd hφb_supp hφb_bd hDa_bij
    have hDb_Vfb_map : ∀ u ∈ Vfb, discCoreMap4D Db u = discCoreMap4D Da u := fun u hu => by
      rw [collarShearDisc_discCoreMap4D_eq]; dsimp only; rw [hφb_Vf u hu]; rfl
    have hDb_Vfb_core : ∀ x : ClosedD2, x.1 ∈ Vfb → Db.core x = Da.core x := fun x hx => by
      rw [collarShearDisc_core_eq, hφb_Vf x.1 hx, swarmV5M2_disc_extMap_core_eq]
    have hDb_selfTr : ∀ x y : ClosedD2, x ≠ y → Db.core x = Db.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D Db) (discCoreMap4D Db) x.1 y.1 ≠ 0 := fun x y hne hEq => by
      let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Db.core p.1 = Db.core p.2} := ⟨(x, y), hne, hEq⟩
      have h := heb_self (eb_self.symm q); rw [Equiv.apply_symm_apply] at h
      rw [h]; exact hDa_selfTr _ _ (eb_self.symm q).2.1 (eb_self.symm q).2.2
    -- Step 2c: eliminate all bad self-double points on `Db`
    obtain ⟨Dc, Vfc, hVfc_open, hKc_Vfc, hDc_Vfc_map, hDc_Vfc_core, hDc_sub_b, hDc_band_b, hDc_bij,
        hDc_selfC, _, hDc_cl', hDc_Z, ⟨ec_self, hec_self⟩, _, hEc_stab, hDc_no3, _, hDc_noE⟩ :=
      swarmV5M2_disc_eliminate_bad_self_dp_fixCompact P.orient (K_S := (∅ : Set M)) (mS := 0) Fin.elim0
        EAll hZ_fin Db (hbS_pos l₀) (hbS_le1 l₀) (swarmV5FinalM2_KChart_closed fb l₀) (fun j => j.elim0)
        hDb_bij hDb_selfC hDb_EC hClAv'_cl hDb_cl hE_bdy_in_Cl hDb_Z hDb_selfTr (fun j => j.elim0) hDb_Etr
    have hDc_sub : Set.range Dc.framing ⊆ Set.range (st1.W₂ l₀).framing := hDc_sub_b.trans hDb_sub
    have hDc_band : ∀ p : StandardHandle, bS l₀ ≤ ‖(p.1 : Euc 2)‖ → Dc.framing p = (st1.W₂ l₀).framing p :=
      fun p hp => (hDc_band_b p hp).trans (hDb_band p hp)
    let V_new : Set (Euc 2) := Vf0 ∩ (Vfa ∩ (Vfb ∩ Vfc))
    have hVn_open : IsOpen V_new := hVf0_open.inter (hVfa_open.inter (hVfb_open.inter hVfc_open))
    have hKc_Vn : swarmV5FinalM2KChart fb l₀ ⊆ V_new :=
      Set.subset_inter hKc_Vf0 (Set.subset_inter hKc_Vfa (Set.subset_inter hKc_Vfb hKc_Vfc))
    have hDc_Vn_map : ∀ u ∈ V_new, discCoreMap4D Dc u = discCoreMap4D (st1.W₂ l₀) u := fun u ⟨h0, ha, hb, hc⟩ =>
      (hDc_Vfc_map u hc).trans ((hDb_Vfb_map u hb).trans ((hDa_Vfa_map u ha).trans (hD0_Vf0_map u h0)))
    have hDc_Vn_core : ∀ x : ClosedD2, x.1 ∈ V_new → Dc.core x = (st1.W₂ l₀).core x := fun x ⟨h0, ha, hb, hc⟩ =>
      (hDc_Vfc_core x hc).trans ((hDb_Vfb_core x hb).trans ((hDa_Vfa_core x ha).trans (hD0_Vf0_core x h0)))
    have hDc_selfTr : ∀ x y : ClosedD2, x ≠ y → Dc.core x = Dc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D Dc) (discCoreMap4D Dc) x.1 y.1 ≠ 0 := fun x y hne hEq => by
      let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Dc.core p.1 = Dc.core p.2} := ⟨(x, y), hne, hEq⟩
      have h := hec_self (ec_self.symm q); rw [Equiv.apply_symm_apply] at h
      rw [h]; exact hDb_selfTr _ _ (ec_self.symm q).2.1 (ec_self.symm q).2.2
    have hDc_Etr : ∀ (j : Fin (Np + (Nu + Nu))) (x y : ClosedD2), Dc.core x = (EAll j).core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D Dc) (discCoreMap4D (EAll j)) x.1 y.1 ≠ 0 := fun j x y hEq => by
      obtain ⟨ec_E, hec_E⟩ := hEc_stab j
      let q : {p : ClosedD2 × ClosedD2 | Dc.core p.1 = (EAll j).core p.2} := ⟨(x, y), hEq⟩
      have h := hec_E (ec_E.symm q); rw [Equiv.apply_symm_apply] at h
      rw [h]; exact hDb_Etr j _ _ (ec_E.symm q).2
    have hNearPrev_hit : ∀ {m : κ} {x y : ClosedD2}, enum m < n → Dc.core x = (S.D m).core y → m ∈ NearPrev :=
      fun {m x y} hm hEq => ⟨hm, Dc.core x, hDc_sub (Dc.range_core_subset ⟨x, rfl⟩),
        S.sub m ((S.D m).range_core_subset ⟨y, hEq.symm⟩)⟩
    have hNearU_hit : ∀ {k : κ} {b : Bool} {x y : ClosedD2}, Dc.core y = swarmV5FinalUCore fb k b x → k ∈ NearU :=
      fun {k b x y} hEq => ⟨Dc.core y, hDc_sub (Dc.range_core_subset ⟨y, rfl⟩), by
        rw [hEq]; cases b
        · left; right; exact (fb.U.meridianA_tubed k).range_core_subset ⟨x, rfl⟩
        · right; exact (fb.U.meridianB_tubed k).range_core_subset ⟨x, rfl⟩⟩
    have hDc_avoid_U_segs : ∀ k (b : Bool) (u : ClosedD2), u ∈ swarmV5FinalUSegSet fb k b →
        swarmV5FinalUCore fb k b u ∉ Set.range Dc.core := by
      rintro k b u hu ⟨y, hyEq⟩
      have hkU : k ∈ NearU := hNearU_hit hyEq
      have hmemΓ : Dc.core y ∈ Γ := hyEq ▸ hΓ_covers k hkU b u hu
      by_cases hyb : bS l₀ ≤ ‖y.1‖
      · have h0 := (hDc_band (y, ⟨0, mem_closedBall_self zero_le_one⟩) hyb).trans
          (st1.hW₂_band_eq l₀ (y, ⟨0, mem_closedBall_self zero_le_one⟩) hyb)
        exact not_le.mpr (hU_avoid_W0_band_K k b u y (h0.symm.trans hyEq)).1 hyb
      · push Not at hyb
        by_cases hyK : y.1 ∈ swarmV5FinalM2KChart fb l₀
        · have h0 := (hDc_Vn_core y (hKc_Vn hyK)).trans (st1.hVf_core l₀ y (st1.hKc_sub l₀ hyK))
          exact (hU_avoid_W0_band_K k b u y (h0.symm.trans hyEq)).2 hyK
        · exact hDc_cl' y hyb hyK (Or.inr hmemΓ)
    have hDc_avoid_UM : ∀ k m (b s : Bool) (x u : ClosedD2),
        swarmV5FinalUCore fb k b x = (if s then (pre.MB_par m).core else (pre.MA_par m).core) u →
        swarmV5FinalUCore fb k b x ∉ Set.range Dc.core := by
      rintro k m b s x u hUM ⟨y, hyEq⟩
      have hkU : k ∈ NearU := hNearU_hit hyEq
      have hmM : m ∈ NearM := ⟨Dc.core y, hDc_sub (Dc.range_core_subset ⟨y, rfl⟩), by
        rw [hyEq, hUM]; cases s
        · exact Or.inl (Or.inl ((pre.MA_par m).range_core_subset ⟨u, rfl⟩))
        · exact Or.inl (Or.inr ((pre.MB_par m).range_core_subset ⟨u, rfl⟩))⟩
      have hUM' : swarmV5FinalUCore fb k b x = (swarmV5FinalM2ParDisc pre m s).core u := by
        cases s <;> exact hUM
      exact Set.disjoint_left.mp hDc_Z ⟨y, rfl⟩
        (Or.inr (Or.inr (Set.mem_iUnion₂.mpr ⟨k, hkU, Set.mem_iUnion₂.mpr ⟨m, hmM,
          Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨s, (x, u), hUM', hyEq.symm⟩⟩⟩⟩)))
    let D' : ∀ l : κ, CInfFramedDisc (fb.B.S3.S.b_W l) := fun l => if h : l = l₀ then h ▸ Dc else S.D l
    let Vf' : κ → Set (Euc 2) := fun l => if l = l₀ then V_new else S.V_fix l
    have hD'_eq : D' l₀ = Dc := by simp [D']
    have hD'_ne : ∀ {l}, l ≠ l₀ → D' l = S.D l := fun {l} hne => by simp [D', hne]
    refine ⟨{
      D := D'
      V_fix := Vf'
      hVf_open := fun l => by by_cases h : l = l₀ <;> simp [Vf', h, hVn_open, S.hVf_open]
      hKc_sub := fun l => by by_cases h : l = l₀; subst h; simpa [Vf'] using hKc_Vn; simpa [Vf', h] using S.hKc_sub l
      hVf_map := fun l u hu => by
        by_cases h : l = l₀; subst h; rw [hD'_eq]; exact hDc_Vn_map u (by simpa [Vf'] using hu)
        rw [hD'_ne h]; exact S.hVf_map l u (by simpa [Vf', h] using hu)
      hVf_core := fun l x hx => by
        by_cases h : l = l₀; subst h; rw [hD'_eq]; exact hDc_Vn_core x (by simpa [Vf'] using hx)
        rw [hD'_ne h]; exact S.hVf_core l x (by simpa [Vf', h] using hx)
      sub := fun l => by by_cases h : l = l₀; subst h; rwa [hD'_eq]; rw [hD'_ne h]; exact S.sub l
      band_eq := fun l p hp => by by_cases h : l = l₀; subst h; rw [hD'_eq]; exact hDc_band p hp; rw [hD'_ne h]; exact S.band_eq l p hp
      bij := fun l => by by_cases h : l = l₀; subst h; rwa [hD'_eq]; rw [hD'_ne h]; exact S.bij l
      self_central := fun l => by by_cases h : l = l₀; subst h; rwa [hD'_eq]; rw [hD'_ne h]; exact S.self_central l
      cl_avoid := fun l x hx hxK hm => by
        by_cases h : l = l₀
        · subst h; rw [hD'_eq] at hm; exact hDc_cl' x hx hxK (Or.inl hm)
        · rw [hD'_ne h] at hm; exact S.cl_avoid l x hx hxK hm
      self_tr := fun l hl => by
        by_cases h : l = l₀; subst h; rwa [hD'_eq]; rw [hD'_ne h]; exact S.self_tr l (hlt_of_ne hl h)
      pair_tr := fun k l hk hl hkl x y hEq => by
        by_cases hk0 : k = l₀
        · subst hk0; rw [hD'_eq, hD'_ne (Ne.symm hkl)] at hEq ⊢
          have hm := hNearPrev_hit (hlt_of_ne hl (Ne.symm hkl)) hEq
          let i := ePrev.symm ⟨l, hm⟩
          have htr := hDc_Etr (Fin.castAdd (Nu + Nu) i) x y (by
            rw [swarmV5M2AppendDisc_core_left]; change Dc.core x = (S.D (ePrev i).1).core y
            rw [hSD_core_eq (hePrev_val l hm)]; exact hEq)
          rw [swarmV5M2AppendDisc_map_left] at htr
          change manifoldTransverseSign4D P.orient (discCoreMap4D Dc) (discCoreMap4D (S.D (ePrev i).1)) x.1 y.1 ≠ 0 at htr
          rwa [hSD_map_eq (hePrev_val l hm)] at htr
        · by_cases hl0 : l = l₀
          · subst hl0; rw [hD'_ne hk0, hD'_eq] at hEq ⊢
            have hm := hNearPrev_hit (hlt_of_ne hk hk0) hEq.symm
            let i := ePrev.symm ⟨k, hm⟩
            have htr := hDc_Etr (Fin.castAdd (Nu + Nu) i) y x (by
              rw [swarmV5M2AppendDisc_core_left]; change Dc.core y = (S.D (ePrev i).1).core x
              rw [hSD_core_eq (hePrev_val k hm)]; exact hEq.symm)
            rw [swarmV5M2AppendDisc_map_left] at htr
            change manifoldTransverseSign4D P.orient (discCoreMap4D Dc) (discCoreMap4D (S.D (ePrev i).1)) y.1 x.1 ≠ 0 at htr
            rw [hSD_map_eq (hePrev_val k hm)] at htr
            exact swarmV5M2_transverseSign_ne_zero_symm P.orient (by simpa [discCoreMap4D_eq_core] using hEq.symm) htr
          · rw [hD'_ne hk0, hD'_ne hl0] at hEq ⊢; exact S.pair_tr k l (hlt_of_ne hk hk0) (hlt_of_ne hl hl0) hkl x y hEq
      no_triple := fun k l m x y z hk hl hm h12 h13 h23 hEq12 hEq13 => by
        have h1_prev2 : ∀ (x₀ : ClosedD2) {a b : κ} (ya yb : ClosedD2),
            enum a < n → enum b < n → (a, ya) ≠ (b, yb) →
            Dc.core x₀ = (S.D a).core ya → Dc.core x₀ = (S.D b).core yb → False := fun x₀ a b ya yb ha hb hab hEa hEb => by
          have haN := hNearPrev_hit ha hEa; have hbN := hNearPrev_hit hb hEb
          refine Set.disjoint_left.mp hDc_Z ⟨x₀, rfl⟩ (Or.inl ?_)
          by_cases hab' : a = b
          · subst hab'; exact Or.inl (Set.mem_iUnion₂.mpr ⟨a, haN, (ya, yb), ⟨fun hy => hab (congrArg (Prod.mk a) hy), hEa.symm.trans hEb⟩, hEa.symm⟩)
          · exact Or.inr (Set.mem_iUnion₂.mpr ⟨a, haN, Set.mem_iUnion₂.mpr ⟨b, hbN, by
              simp only [hab', ↓reduceIte]; exact ⟨(ya, yb), hEa.symm.trans hEb, hEa.symm⟩⟩⟩)
        have h2_prev1 : ∀ (x₁ x₂ : ClosedD2) {a : κ} (ya : ClosedD2),
            x₁ ≠ x₂ → enum a < n → Dc.core x₁ = Dc.core x₂ → Dc.core x₁ = (S.D a).core ya → False := fun x₁ x₂ a ya hxne ha hE12 hEa => by
          have haN := hNearPrev_hit ha hEa; let i := ePrev.symm ⟨a, haN⟩
          exact hDc_noE (Fin.castAdd (Nu + Nu) i) x₁ x₂ ya hxne hE12 (by
            rw [swarmV5M2AppendDisc_core_left]; change Dc.core x₁ = (S.D (ePrev i).1).core ya
            rw [hSD_core_eq (hePrev_val a haN)]; exact hEa)
        by_cases hk0 : k = l₀ <;> by_cases hl0 : l = l₀ <;> by_cases hm0 : m = l₀
        · subst hk0 hl0 hm0; simp only [hD'_eq] at hEq12 hEq13
          exact hDc_no3 x y z (fun h => h12 (by rw [h])) (fun h => h13 (by rw [h])) (fun h => h23 (by rw [h])) hEq12 hEq13
        · subst hk0 hl0; simp only [hD'_eq, hD'_ne hm0] at hEq12 hEq13
          exact h2_prev1 x y z (fun h => h12 (by rw [h])) (hlt_of_ne hm hm0) hEq12 hEq13
        · subst hk0 hm0; simp only [hD'_eq, hD'_ne hl0] at hEq12 hEq13
          exact h2_prev1 x z y (fun h => h13 (by rw [h])) (hlt_of_ne hl hl0) hEq13 hEq12
        · subst hk0; simp only [hD'_eq, hD'_ne hl0, hD'_ne hm0] at hEq12 hEq13
          exact h1_prev2 x y z (hlt_of_ne hl hl0) (hlt_of_ne hm hm0) h23 hEq12 hEq13
        · subst hl0 hm0; simp only [hD'_eq, hD'_ne hk0] at hEq12 hEq13
          exact h2_prev1 y z x (fun h => h23 (by rw [h])) (hlt_of_ne hk hk0) (hEq12.symm.trans hEq13) hEq12.symm
        · subst hl0; simp only [hD'_eq, hD'_ne hk0, hD'_ne hm0] at hEq12 hEq13
          exact h1_prev2 y x z (hlt_of_ne hk hk0) (hlt_of_ne hm hm0) h13 hEq12.symm (hEq12.symm.trans hEq13)
        · subst hm0; simp only [hD'_eq, hD'_ne hk0, hD'_ne hl0] at hEq12 hEq13
          exact h1_prev2 z x y (hlt_of_ne hk hk0) (hlt_of_ne hl hl0) h12 hEq13.symm (hEq13.symm.trans hEq12)
        · simp only [hD'_ne hk0, hD'_ne hl0, hD'_ne hm0] at hEq12 hEq13
          exact S.no_triple k l m x y z (hlt_of_ne hk hk0) (hlt_of_ne hl hl0) (hlt_of_ne hm hm0) h12 h13 h23 hEq12 hEq13
      cap_tr := fun l hl k b x y => by
        by_cases hl0 : l = l₀
        · subst hl0; rw [hD'_eq]; intro hEq
          have hEqC : swarmV5FinalUCore fb k b x = Dc.core y := by cases b <;> simpa [swarmV5FinalUCore, discCoreMap4D_eq_core] using hEq
          have hkU := hNearU_hit hEqC.symm; let i := eU.symm ⟨k, hkU⟩
          cases b
          · have htr := hDc_Etr (Fin.natAdd Np (Fin.castAdd Nu i)) y x (by
              rw [swarmV5M2AppendDisc_core_right, swarmV5M2AppendDisc_core_left]
              change Dc.core y = (fb.U.meridianA_tubed (eU i).1).core x
              rw [hUA_core_eq (heU_val k hkU)]; exact hEqC.symm)
            rw [swarmV5M2AppendDisc_map_right, swarmV5M2AppendDisc_map_left] at htr
            change manifoldTransverseSign4D P.orient (discCoreMap4D Dc) (discCoreMap4D (fb.U.meridianA_tubed (eU i).1)) y.1 x.1 ≠ 0 at htr
            rw [hUA_map_eq (heU_val k hkU)] at htr
            exact swarmV5M2_isManifoldTransverseAt_symm ((manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq.symm).mp htr) hEq
          · have htr := hDc_Etr (Fin.natAdd Np (Fin.natAdd Nu i)) y x (by
              rw [swarmV5M2AppendDisc_core_right, swarmV5M2AppendDisc_core_right]
              change Dc.core y = (fb.U.meridianB_tubed (eU i).1).core x
              rw [hUB_core_eq (heU_val k hkU)]; exact hEqC.symm)
            rw [swarmV5M2AppendDisc_map_right, swarmV5M2AppendDisc_map_right] at htr
            change manifoldTransverseSign4D P.orient (discCoreMap4D Dc) (discCoreMap4D (fb.U.meridianB_tubed (eU i).1)) y.1 x.1 ≠ 0 at htr
            rw [hUB_map_eq (heU_val k hkU)] at htr
            exact swarmV5M2_isManifoldTransverseAt_symm ((manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq.symm).mp htr) hEq
        · rw [hD'_ne hl0]; exact S.cap_tr l (hlt_of_ne hl hl0) k b x y
      cap_avoid_dp := fun k b x l₁ l₂ y₁ y₂ h1 h2 hne hEq hU => by
        by_cases h10 : l₁ = l₀ <;> by_cases h20 : l₂ = l₀
        · subst h10 h20; simp only [hD'_eq] at hEq hU
          have hkU := hNearU_hit hU.symm; let i := eU.symm ⟨k, hkU⟩
          have hyne : y₁ ≠ y₂ := fun h => hne (by rw [h])
          cases b
          · exact hDc_noE (Fin.natAdd Np (Fin.castAdd Nu i)) y₁ y₂ x hyne hEq (by
              rw [swarmV5M2AppendDisc_core_right, swarmV5M2AppendDisc_core_left]
              change Dc.core y₁ = (fb.U.meridianA_tubed (eU i).1).core x
              rw [hUA_core_eq (heU_val k hkU)]; exact hU.symm)
          · exact hDc_noE (Fin.natAdd Np (Fin.natAdd Nu i)) y₁ y₂ x hyne hEq (by
              rw [swarmV5M2AppendDisc_core_right, swarmV5M2AppendDisc_core_right]
              change Dc.core y₁ = (fb.U.meridianB_tubed (eU i).1).core x
              rw [hUB_core_eq (heU_val k hkU)]; exact hU.symm)
        · subst h10; simp only [hD'_eq, hD'_ne h20] at hEq hU
          have hmN := hNearPrev_hit (hlt_of_ne h2 h20) hEq; have hkU := hNearU_hit hU.symm
          exact Set.disjoint_left.mp hDc_Z ⟨y₁, rfl⟩
            (Or.inr (Or.inl (Set.mem_iUnion₂.mpr ⟨l₂, hmN, Set.mem_iUnion₂.mpr ⟨k, hkU,
              Set.mem_iUnion.mpr ⟨b, (y₂, x), hEq.symm.trans hU.symm, hEq.symm⟩⟩⟩)))
        · subst h20; simp only [hD'_ne h10, hD'_eq] at hEq hU
          have hmN := hNearPrev_hit (hlt_of_ne h1 h10) hEq.symm; have hkU := hNearU_hit (hEq.symm.trans hU.symm)
          exact Set.disjoint_left.mp hDc_Z ⟨y₂, rfl⟩
            (Or.inr (Or.inl (Set.mem_iUnion₂.mpr ⟨l₁, hmN, Set.mem_iUnion₂.mpr ⟨k, hkU,
              Set.mem_iUnion.mpr ⟨b, (y₁, x), hU.symm, hEq⟩⟩⟩)))
        · simp only [hD'_ne h10, hD'_ne h20] at hEq hU
          exact S.cap_avoid_dp k b x l₁ l₂ y₁ y₂ (hlt_of_ne h1 h10) (hlt_of_ne h2 h20) hne hEq hU
      avoid_U_segs := fun l hl => by
        by_cases h : l = l₀; subst h; rw [hD'_eq]; exact hDc_avoid_U_segs
        rw [hD'_ne h]; exact S.avoid_U_segs l (hlt_of_ne hl h)
      avoid_UM := fun l hl => by
        by_cases h : l = l₀; subst h; rw [hD'_eq]; exact hDc_avoid_UM
        rw [hD'_ne h]; exact S.avoid_UM l (hlt_of_ne hl h)
      init_ge := fun l hl => by
        have hne : l ≠ l₀ := fun h => by rw [h, hl₀_eq] at hl; omega
        rw [hD'_ne hne]; simp only [Vf', hne, ↓reduceIte]; exact S.init_ge l (Nat.le_of_succ_le hl) },
      fun l hl => by
        have hne : l ≠ l₀ := fun h => by rw [h, hl₀_eq] at hl; exact lt_irrefl _ hl
        exact ⟨hD'_ne hne, by simp [Vf', hne]⟩⟩
  -- Stabilized sequence `seq` and limit `W'`
  let nextFn (n : ℕ) (S : SwarmV5FinalStage2State fb pre st1 enum n) := Classical.choose (hStep n S)
  have hnext_stab : ∀ n S l, enum l < n → (nextFn n S).D l = S.D l ∧ (nextFn n S).V_fix l = S.V_fix l :=
    fun n S => Classical.choose_spec (hStep n S)
  let seq : ∀ n : ℕ, SwarmV5FinalStage2State fb pre st1 enum n :=
    fun n => Nat.rec (swarmV5FinalM2_stage2_initState fb pre st1 enum) (fun k S => nextFn k S) n
  have hseq_stab : ∀ (n m : ℕ) (l : κ), enum l < n → n ≤ m →
      (seq m).D l = (seq n).D l ∧ (seq m).V_fix l = (seq n).V_fix l := by
    intro n m l hlt hle; induction hle with
    | refl => exact ⟨rfl, rfl⟩
    | @step k hnk ih =>
      have h1 := hnext_stab k (seq k) l (lt_of_lt_of_le hlt hnk)
      exact ⟨h1.1.trans ih.1, h1.2.trans ih.2⟩
  let W' : ∀ l : κ, CInfFramedDisc (fb.B.S3.S.b_W l) := fun l => (seq (enum l + 1)).D l
  have hW'_at : ∀ (n : ℕ) (l : κ), enum l < n → (seq n).D l = W' l := fun n l hlt =>
    (hseq_stab (enum l + 1) n l (Nat.lt_succ_self _) hlt).1
  have hW'_sub : ∀ l, Set.range (W' l).framing ⊆ Set.range (st1.W₂ l).framing := fun l => (seq (enum l + 1)).sub l
  have hW'_band_eq : ∀ k (p : StandardHandle), bS k ≤ ‖(p.1 : Euc 2)‖ → (W' k).framing p = (W₀ k).framing p :=
    fun k p hp => ((seq (enum k + 1)).band_eq k p hp).trans (st1.hW₂_band_eq k p hp)
  have hW'_band_core : ∀ k (x : ClosedD2), bS k ≤ ‖x.1‖ → (W' k).core x = (W₀ k).core x :=
    fun k x hx => hW'_band_eq k (x, ⟨0, mem_closedBall_self zero_le_one⟩) hx
  have hW'_Kc_core : ∀ k (x : ClosedD2), x.1 ∈ swarmV5FinalM2KChart fb k → (W' k).core x = (W₀ k).core x :=
    fun k x hxK => ((seq (enum k + 1)).hVf_core k x ((seq (enum k + 1)).hKc_sub k hxK)).trans
      (st1.hVf_core k x (st1.hKc_sub k hxK))
  refine ⟨{
    W' := W'
    hW'_bij := fun k => (seq (enum k + 1)).bij k
    hW'_band_eq := hW'_band_eq
    hW'_band_self_avoid := fun l x hx hm => by
      by_cases hxK : x.1 ∈ swarmV5FinalM2KChart fb l
      · rw [(seq (enum l + 1)).hVf_core l x ((seq (enum l + 1)).hKc_sub l hxK)] at hm
        exact st1.hW₂_band_self_avoid l x hx hm
      · exact (seq (enum l + 1)).cl_avoid l x hx hxK (Or.inl (Or.inl (Or.inl (Or.inr hm))))
    hW'_self_central := fun k x y hne hEq =>
      let h := (seq (enum k + 1)).self_central k x y hne hEq; ⟨h.1, h.2.1⟩
    hW'_env_small_fine := fun l =>
      (st1.hW₂_env_small_fine l).mono (Set.union_subset_union_left _ (hW'_sub l))
    hW'_lf := st1.hW₂_lf.subset hW'_sub
    hW'_central_collar := fun k x hx hCol => by
      by_cases hxb : bS k ≤ ‖x.1‖
      · rw [hW'_band_core k x hxb] at hCol; exact fb.B.S3.central_core_clear k x hx hCol
      · push Not at hxb
        by_cases hxK : x.1 ∈ swarmV5FinalM2KChart fb k
        · rw [hW'_Kc_core k x hxK] at hCol; exact fb.B.S3.central_core_clear k x hx hCol
        · exact (seq (enum k + 1)).cl_avoid k x hxb hxK
            (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hCol)))))))
    hW'_foreign_collar := fun k l hkl => by
      rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hCol
      by_cases hxb : bS k ≤ ‖x.1‖
      · rw [hW'_band_core k x hxb] at hCol; exact Set.disjoint_left.mp (fb.B.S3.foreign_core_clear k l hkl) ⟨x, rfl⟩ hCol
      · push Not at hxb
        by_cases hxK : x.1 ∈ swarmV5FinalM2KChart fb k
        · rw [hW'_Kc_core k x hxK] at hCol; exact Set.disjoint_left.mp (fb.B.S3.foreign_core_clear k l hkl) ⟨x, rfl⟩ hCol
        · exact (seq (enum k + 1)).cl_avoid k x hxb hxK
            (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨l, Ne.symm hkl, hCol⟩))))))))
    hW'_q_ev := fun k x hx => by
      obtain ⟨xq, _, _, hxq_lt, hxq_uniq⟩ := fb.B.S3.private_hit_room k
      have hxe : x = xq := congrArg Prod.snd (hxq_uniq k x hx); subst hxe
      have hxK : x.1 ∈ swarmV5FinalM2KChart fb k := swarmV5FinalM2_q_mem_KChart fb k x hx
      have hopen : IsOpen ((seq (enum k + 1)).V_fix k ∩ st1.V_fix k ∩ OpenD2) :=
        (((seq (enum k + 1)).hVf_open k).inter (st1.hVf_open k)).inter Metric.isOpen_ball
      have hmem : x.1 ∈ (seq (enum k + 1)).V_fix k ∩ st1.V_fix k ∩ OpenD2 :=
        ⟨⟨(seq (enum k + 1)).hKc_sub k hxK, st1.hKc_sub k hxK⟩,
          mem_ball_zero_iff.mpr (hxq_lt.trans ((fb.B.S3.bandStart_lt_half k).trans (by norm_num)))⟩
      filter_upwards [hopen.mem_nhds hmem] with u ⟨⟨hu1, hu2⟩, huO⟩
      exact ((seq (enum k + 1)).hVf_map k u hu1).trans (st1.hVf_map_open k u hu2 huO)
    hW'_own_bodyPunc := fun k x hxB => by
      by_cases hxb : bS k ≤ ‖x.1‖
      · exact hW'_band_core k x hxb
      · push Not at hxb
        by_cases hxK : x.1 ∈ swarmV5FinalM2KChart fb k
        · exact hW'_Kc_core k x hxK
        · exact False.elim ((seq (enum k + 1)).cl_avoid k x hxb hxK
            (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, hxB⟩))))))))
    hW'_foreign_bodyPunc := fun k l hkl =>
      swarmV5FinalM2_stage2_state_foreign_B (seq (enum l + 1)) l k (Ne.symm hkl)
    hW'_bodyDisc_eq := fun l x hx =>
      hW'_Kc_core l x ⟨x, Set.image_mono swarmV5FinalM2_bodyDisc_subset_closedBall4 hx, rfl⟩
    hW'_transverse := fun k l x y hne => by
      let N := max (enum k) (enum l) + 1
      have hkN : enum k < N := Nat.lt_succ_of_le (le_max_left _ _)
      have hlN : enum l < N := Nat.lt_succ_of_le (le_max_right _ _)
      rw [← hW'_at N k hkN, ← hW'_at N l hlN]; intro hEq
      have hEqC : ((seq N).D k).core x = ((seq N).D l).core y := by simpa [discCoreMap4D_eq_core] using hEq
      by_cases hkl : k = l
      · subst hkl
        exact ((manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp
          ((seq N).self_tr k hkN x y (fun h => hne (by rw [h])) hEqC)) hEq
      · exact ((manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp
          ((seq N).pair_tr k l hkN hlN hkl x y hEqC)) hEq
    hW'_no_triple := fun k l m x y z h12 h13 h23 hEq12 hEq13 => by
      let N := max (enum k) (max (enum l) (enum m)) + 1
      have hkN : enum k < N := Nat.lt_succ_of_le (le_max_left _ _)
      have hlN : enum l < N := Nat.lt_succ_of_le ((le_max_left _ _).trans (le_max_right _ _))
      have hmN : enum m < N := Nat.lt_succ_of_le ((le_max_right _ _).trans (le_max_right _ _))
      simp only [← hW'_at N k hkN, ← hW'_at N l hlN, ← hW'_at N m hmN] at hEq12 hEq13
      exact (seq N).no_triple k l m x y z hkN hlN hmN h12 h13 h23 hEq12 hEq13
    hW'_outer_meridian_disj := fun k l b => by
      rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hMer
      by_cases hxb : bS l ≤ ‖x.1‖
      · rw [hW'_band_core l x hxb] at hMer
        exact Set.disjoint_left.mp (st1.hW₂_outer_meridian_disj k l b)
          ⟨x, st1.hW₂_band_eq l (x, ⟨0, mem_closedBall_self zero_le_one⟩) hxb⟩ hMer
      · push Not at hxb
        by_cases hxK : x.1 ∈ swarmV5FinalM2KChart fb l
        · rw [(seq (enum l + 1)).hVf_core l x ((seq (enum l + 1)).hKc_sub l hxK)] at hMer
          exact Set.disjoint_left.mp (st1.hW₂_outer_meridian_disj k l b) ⟨x, rfl⟩ hMer
        · exact (seq (enum l + 1)).cl_avoid l x hxb hxK
            (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨b, hMer⟩⟩))))))
    hW'_sym_hit := fun k =>
      (hW'_Kc_core k (pre.x_sym k) (swarmV5FinalM2_xsym_mem_KChart pre k)).trans (pre.x_sym_hit k)
    hW'_sym_tr := fun k => by
      have hev : discCoreMap4D (W' k) =ᶠ[𝓝 (pre.x_sym k).1] discCoreMap4D (st1.W₂ k) := by
        filter_upwards [((seq (enum k + 1)).hVf_open k).mem_nhds
          ((seq (enum k + 1)).hKc_sub k (swarmV5FinalM2_xsym_mem_KChart pre k))] with u hu
        exact (seq (enum k + 1)).hVf_map k u hu
      intro hEq
      have htr2 := st1.hW₂_sym_tr k (hev.self_of_nhds.symm.trans hEq)
      dsimp only [IsManifoldTransverseAt] at htr2 ⊢
      rw [congrArg (chartAt Euc4) hev.self_of_nhds, (hev.fun_comp _).fderiv_eq]
      exact htr2
    hW'_sym_clear := fun l k x u hEq =>
      swarmV5FinalM2_stage2_state_sym_clear (seq (enum l + 1)) l k x u hEq
    cap_whitney_transverse := fun k l b x y =>
      (seq (enum l + 1)).cap_tr l (Nat.lt_succ_self _) k b x y
    cap_avoid_W'_dp := fun k b x l₁ l₂ y₁ y₂ hne hEq => by
      let N := max (enum l₁) (enum l₂) + 1
      have h1N : enum l₁ < N := Nat.lt_succ_of_le (le_max_left _ _)
      have h2N : enum l₂ < N := Nat.lt_succ_of_le (le_max_right _ _)
      rw [← hW'_at N l₁ h1N] at hEq ⊢; rw [← hW'_at N l₂ h2N] at hEq
      exact (seq N).cap_avoid_dp k b x l₁ l₂ y₁ y₂ h1N h2N hne hEq
    W'_avoid_U_segs := fun k l b x hx =>
      (seq (enum l + 1)).avoid_U_segs l (Nat.lt_succ_self _) k b x hx
    W'_avoid_U_M_par_hits := fun k l m b s x u hUM =>
      (seq (enum l + 1)).avoid_UM l (Nat.lt_succ_self _) k m b s x u hUM }⟩

end Stage2Induction

#print axioms swarmV5FinalM2_exists_stage2W

end Poincare4DModern.Core
