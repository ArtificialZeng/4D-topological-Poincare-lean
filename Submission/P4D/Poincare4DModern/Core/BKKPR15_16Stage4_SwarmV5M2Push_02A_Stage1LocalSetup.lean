import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5M2Push_01_ObstructionAndHelpers

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #64 — Frontier #2 M2 Prover (Module 2A): Stage 1 Local Setup (`SwarmV5M2Stage1LocalSetup`)

Given ANY `base : SwarmV5PreparedBase_R2 η_fill P A` and ANY `pre : SwarmW13M1PreSymFamily base`,
constructs unconditionally the finite hit set `swarmV5M2Stage1Hits base pre l`, pairwise-separated
radii `r_q, r_s, r_sep`, closed avoidance sets `swarmV5M2AvoidExtra` / `swarmV5M2AvoidInt`, and
Stage 0–1 local data `D_hit l h : SwarmW13SingleHitStage01 ...` (via `Part1E`).

All declarations use strictly `[propext, Classical.choice, Quot.sound]` with 0 `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Stage1Aux

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] in
theorem swarmV5M2_symSphere_core_cases
    {K' : Set M} {C : SmoothChart4D M K'} {b_A b_B : FramedDiskBoundary M K'}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (hε0 : 0 < ε) (hηM : 0 < η_M)
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M) (q : SphereS2) :
    S.sphere.core q ∈ M_A.framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / η_M} ∨
    S.sphere.core q ∈ M_B.framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / η_M} ∨
    (1 / 64 < symRadSqB q.1 ∧ 1 / 64 < symRadSqA q.1 ∧ S.sphere.core q = C.scaledEmbed (symCore ε q.1)) := by
  have hcl0 : swarmClamp2D (0 : Euc 2) = 0 := swarmClamp2D_eq_self (by simp)
  by_cases hB : symRadSqB q.1 ≤ 1 / 64
  · right; left
    obtain ⟨hz, hax0, hrad⟩ := sphereS2_of_symRadSqB_le (hB.trans (by norm_num))
    have hss : symSignSmooth (q.1 2) = symSign (q.1 2) := symSignSmooth_eq_symSign (by linarith)
    let u : Euc 2 := WithLp.toLp 2 ![8 * q.1 0, 8 * q.1 1]
    let v : Euc 2 := WithLp.toLp 2 ![0, symSign (q.1 2) * (ε / η_M)]
    have hu_sq : ‖u‖ ^ 2 = 64 * symRadSqB q.1 := by rw [norm_sq_toLp2, hrad]; ring
    have hu_le : ‖u‖ ≤ 1 := by nlinarith [norm_nonneg u]
    have hv_norm : ‖v‖ = ε / η_M := by
      have hs : symSign (q.1 2) ^ 2 = 1 := by rw [← sq_abs (symSign (q.1 2)), abs_symSign, one_pow]
      have hsq : ‖v‖ ^ 2 = (ε / η_M) ^ 2 := by rw [norm_sq_toLp2]; nlinarith
      nlinarith [norm_nonneg v, div_nonneg hε0.le hηM.le]
    have hv_le : ‖v‖ ≤ 1 := by rw [hv_norm, div_le_one hηM]; linarith [S.ε_bound, S.η_pos]
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_le⟩, ⟨v, mem_closedBall_zero_iff.mpr hv_le⟩)
    refine ⟨p, hv_norm.le, ?_⟩
    change M_B.framing p = S.sphere.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [S.capB_agree q ⟨0, mem_closedBall_self zero_le_one⟩ hB, ← M_B.extMap_eq p]
    congr 1; ext i; fin_cases i <;>
      simp [symCapArgB, handleToEuc4, euc2ProdToEuc4, mkEuc4, p, u, v, hcl0, hax0, hss]
  · push Not at hB
    by_cases hA : symRadSqA q.1 ≤ 1 / 64
    · left
      obtain ⟨hy, hax0, hrad⟩ := sphereS2_of_symRadSqA_le (hA.trans (by norm_num))
      have hss : symSignSmooth (q.1 1) = symSign (q.1 1) := symSignSmooth_eq_symSign (by linarith)
      let u : Euc 2 := WithLp.toLp 2 ![8 * q.1 0, 8 * q.1 2]
      let v : Euc 2 := WithLp.toLp 2 ![0, symSign (q.1 1) * (ε / η_M)]
      have hu_sq : ‖u‖ ^ 2 = 64 * symRadSqA q.1 := by rw [norm_sq_toLp2, hrad]; ring
      have hu_le : ‖u‖ ≤ 1 := by nlinarith [norm_nonneg u]
      have hv_norm : ‖v‖ = ε / η_M := by
        have hs : symSign (q.1 1) ^ 2 = 1 := by rw [← sq_abs (symSign (q.1 1)), abs_symSign, one_pow]
        have hsq : ‖v‖ ^ 2 = (ε / η_M) ^ 2 := by rw [norm_sq_toLp2]; nlinarith
        nlinarith [norm_nonneg v, div_nonneg hε0.le hηM.le]
      have hv_le : ‖v‖ ≤ 1 := by rw [hv_norm, div_le_one hηM]; linarith [S.ε_bound, S.η_pos]
      let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_le⟩, ⟨v, mem_closedBall_zero_iff.mpr hv_le⟩)
      refine ⟨p, hv_norm.le, ?_⟩
      change M_A.framing p = S.sphere.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [S.capA_agree q ⟨0, mem_closedBall_self zero_le_one⟩ hA, ← M_A.extMap_eq p]
      congr 1; ext i; fin_cases i <;>
        simp [symCapArgA, handleToEuc4, euc2ProdToEuc4, mkEuc4, p, u, v, hcl0, hax0, hss]
    · push Not at hA
      right; right
      refine ⟨hB, hA, ?_⟩
      change S.sphere.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = _
      rw [S.model_agree q ⟨0, mem_closedBall_self zero_le_one⟩ (by linarith) (by linarith), symModel_zero]

omit [SecondCountableTopology M] in
theorem swarmV5M2_disc_tube_avoid_closed_univ
    {K' : Set M} {b_M : FramedDiskBoundary M K'} (M_cap : CInfFramedDisc b_M)
    {Avoid : Set M} (hAv_cl : IsClosed Avoid)
    (hAv_disj : ∀ u : ClosedD2, M_cap.core u ∉ Avoid) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      Disjoint (M_cap.framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ρ}) Avoid := by
  have hcpt : IsCompact (Set.univ : Set ClosedD2) := isCompact_univ
  obtain ⟨ρ, hρ0, hρ1, hdisj⟩ :=
    swarmW13_disc_tube_avoid_closed_on_closedD2 M_cap hcpt hAv_cl fun x _ => hAv_disj x
  exact ⟨ρ, hρ0, hρ1, hdisj.mono_left (by rintro _ ⟨p, hp, rfl⟩; exact ⟨p, ⟨trivial, hp⟩, rfl⟩)⟩

theorem swarmV5M2_finset_fold_min_pos {α : Type*} [Fintype α]
    (c : ℝ) (f : α → ℝ) (hc : 0 < c) (hf : ∀ a, 0 < f a) :
    0 < Finset.univ.fold min c f ∧ Finset.univ.fold min c f ≤ c ∧
      ∀ a : α, Finset.univ.fold min c f ≤ f a := by
  have hgen : ∀ s : Finset α,
      0 < s.fold min c f ∧ s.fold min c f ≤ c ∧ ∀ a ∈ s, s.fold min c f ≤ f a := by
    intro s
    induction s using Finset.cons_induction with
    | empty => exact ⟨hc, le_rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | cons a s _ ih =>
      rw [Finset.fold_cons]
      refine ⟨lt_min (hf a) ih.1, (min_le_right _ _).trans ih.2.1, fun b hb => ?_⟩
      rcases Finset.mem_cons.mp hb with rfl | hbs
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih.2.2 b hbs)
  have h := hgen Finset.univ
  exact ⟨h.1, h.2.1, fun a => h.2.2 a (Finset.mem_univ a)⟩

end Stage1Aux

section Stage1LocalSetup

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

abbrev swarmV5M2WeakenBdy {K₁ K₂ : Set M} (hsub : K₁ ⊆ K₂) (b : FramedDiskBoundary M K₂) :
    FramedDiskBoundary M K₁ where
  map := b.map
  isEmbedding := b.isEmbedding
  disjoint_obstacle := b.disjoint_obstacle.mono_right hsub

abbrev swarmV5M2WeakenDisc {K₁ K₂ : Set M} (hsub : K₁ ⊆ K₂) {b : FramedDiskBoundary M K₂}
    (W : CInfFramedDisc b) : CInfFramedDisc (swarmV5M2WeakenBdy hsub b) where
  framing := W.framing
  agrees_boundary := W.agrees_boundary
  disjoint_K := W.disjoint_K.mono_right hsub
  locally_injective := W.locally_injective
  extMap := W.extMap
  contMDiff_extMap := W.contMDiff_extMap
  extMap_eq := W.extMap_eq

abbrev swarmV5M2WeakenW
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A) (l : base.B.S3.S.κ) :
    CInfFramedDisc (swarmV5M2WeakenBdy (Set.subset_union_left.trans Set.subset_union_left :
      K ⊆ stage3WhitneyObstacle P base.B.S3.S.F') (base.B.S3.S.b_W l)) :=
  swarmV5M2WeakenDisc (Set.subset_union_left.trans Set.subset_union_left) (base.B.S3.S.whitney l)

abbrev swarmV5M2ParBdy
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {base : SwarmV5PreparedBase_R2 η_fill P A}
    (pre : SwarmW13M1PreSymFamily base) (k : base.B.S3.S.κ) : Bool → FramedDiskBoundary M K
  | false => pre.b_MA_par k
  | true => pre.b_MB_par k

abbrev swarmV5M2ParDisc
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {base : SwarmV5PreparedBase_R2 η_fill P A}
    (pre : SwarmW13M1PreSymFamily base) (k : base.B.S3.S.κ) :
    (side : Bool) → CInfFramedDisc (swarmV5M2ParBdy pre k side)
  | false => pre.MA_par k
  | true => pre.MB_par k

abbrev swarmV5M2CoreEnv
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {base : SwarmV5PreparedBase_R2 η_fill P A}
    (pre : SwarmW13M1PreSymFamily base) (k : base.B.S3.S.κ) : Set M :=
  Set.range (pre.MA_par k).core ∪ Set.range (pre.MB_par k).core ∪
    (pre.C_par k).scaledEmbed '' Metric.closedBall (0 : Euc4) 2

abbrev swarmV5M2Stage1Hits
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    (pre : SwarmW13M1PreSymFamily base) (l : base.B.S3.S.κ) :
    Set (base.B.S3.S.κ × Bool × ClosedD2 × ClosedD2) :=
  {h | (base.B.S3.S.whitney l).core h.2.2.1 = (swarmV5M2ParDisc pre h.1 h.2.1).core h.2.2.2}

abbrev swarmV5M2AvoidExtra
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    (pre : SwarmW13M1PreSymFamily base) (k : base.B.S3.S.κ) (side : Bool) : Set M :=
  Set.range (swarmV5M2ParDisc pre k (!side)).core ∪
  (⋃ k' ∈ {k' : base.B.S3.S.κ | k' ≠ k}, swarmV5M2CoreEnv pre k') ∪
  stage3WhitneyObstacle P base.B.S3.S.F' ∪
  (⋃ m : base.B.S3.S.κ, Set.range (base.B.S3.S.outerCollar m).collarMap) ∪
  (⋃ m : base.B.S3.S.κ, (base.B.S3.pkg.lift m).model.toThickened.thickening ∪
    Set.range (base.B.S3.pkg.lift m).punctureCap.disc.framing) ∪
  (⋃ m : base.B.S3.S.κ, ⋃ b : Bool,
    base.B.S3.pkg.rawMeridianFraming m b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) ∪
  (⋃ m : base.B.S3.S.κ,
    (base.B.S3.S.whitney m).framing '' {p : StandardHandle | base.B.S3.bandStart m ≤ ‖(p.1 : Euc 2)‖}) ∪
  {pre.sym_q k}

abbrev swarmV5M2AvoidInt
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    (pre : SwarmW13M1PreSymFamily base) (k : base.B.S3.S.κ) (side : Bool) : Set M :=
  (pre.C_par k).scaledEmbed '' (symRibBoxB ∪ symRibBoxA ∪ symNeckSet 0) ∪
    swarmV5M2AvoidExtra base pre k side

/-- Local Stage 0–1 setup across all hits `(l, h)` for Stage 1 multi-sphere ribbon push-off. -/
structure SwarmV5M2Stage1LocalSetup
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    (pre : SwarmW13M1PreSymFamily base) where
  hEnv_cpt : ∀ k, IsCompact (pre.closedEnvelope k)
  hsymq_mem_cl2 : ∀ k, pre.sym_q k ∈ (pre.C_par k).scaledEmbed '' Metric.closedBall (0 : Euc4) 2
  x_q : base.B.S3.S.κ → ClosedD2
  hx_q_hit : ∀ l, (base.B.S3.S.whitney l).core (x_q l) = base.B.S3.pkg.q l
  hx_q_lt_band : ∀ l, ‖(x_q l : Euc 2)‖ < base.B.S3.bandStart l
  hx_q_uniq : ∀ l m y, (base.B.S3.S.whitney m).core y = base.B.S3.pkg.q l → (m, y) = (l, x_q l)
  hHits_fin : ∀ l, (swarmV5M2Stage1Hits base pre l).Finite
  r_q : base.B.S3.S.κ → ℝ
  r_s : base.B.S3.S.κ → ℝ
  r_sep : ∀ l, swarmV5M2Stage1Hits base pre l → ℝ
  hr_q_pos : ∀ l, 0 < r_q l
  hr_s_pos : ∀ l, 0 < r_s l
  hr_sep_pos : ∀ l h, 0 < r_sep l h
  hr_sep_band : ∀ l h, ‖(h.1.2.2.1 : Euc 2)‖ + r_sep l h < base.B.S3.bandStart l
  hr_sep_q : ∀ l h, r_sep l h + r_q l ≤ dist (h.1.2.2.1 : Euc 2) (x_q l).1
  hr_sep_s : ∀ l h, r_sep l h + r_s l ≤ dist (h.1.2.2.1 : Euc 2) (pre.x_sym l).1
  hr_sep_pw : ∀ l (h₁ h₂ : swarmV5M2Stage1Hits base pre l), h₁ ≠ h₂ →
    r_sep l h₁ + r_sep l h₂ ≤ dist (h₁.1.2.2.1 : Euc 2) (h₂.1.2.2.1 : Euc 2)
  D_hit : ∀ l (h : swarmV5M2Stage1Hits base pre l),
    SwarmW13SingleHitStage01 (swarmV5M2WeakenW base l) (swarmV5M2ParDisc pre h.1.1 h.1.2.1)
      h.1.2.2.1.1 h.1.2.2.2.1 (base.B.S3.bandStart l)
  hD_rmax : ∀ l h, (D_hit l h).r_h ≤ r_sep l h / 3
  hD_avExtra : ∀ l h, Disjoint (D_hit l h).Supp01 (swarmV5M2AvoidExtra base pre h.1.1 h.1.2.1)
  hD_coreExtra : ∀ l h,
    Disjoint ((swarmV5M2ParDisc pre h.1.1 h.1.2.1).framing ''
        {p : StandardHandle | p.1.1 ∈ (D_hit l h).K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ (D_hit l h).ρ_tube})
      (swarmV5M2AvoidExtra base pre h.1.1 h.1.2.1)
  hD_avInt : ∀ l h,
    Disjoint ((base.B.S3.S.whitney l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (D_hit l h).r_h})
      (swarmV5M2AvoidInt base pre h.1.1 h.1.2.1)
  hD_mintInt : ∀ l h,
    Disjoint ((swarmV5M2ParDisc pre h.1.1 h.1.2.1).framing ''
        {p : StandardHandle | p.1.1 ∈ (D_hit l h).K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧
          ‖(p.2 : Euc 2)‖ ≤ (D_hit l h).ρ_tube})
      (swarmV5M2AvoidInt base pre h.1.1 h.1.2.1)
  hD_annInt : ∀ l h (u v : Euc 2),
    (D_hit l h).r_h / 2 < ‖u - h.1.2.2.1.1‖ → ‖u - h.1.2.2.1.1‖ < (D_hit l h).r_h → ‖v‖ < 3 / 2 →
    (base.B.S3.S.whitney l).extMap (euc2ProdToEuc4 (u, (D_hit l h).s_thin • v)) ∉
      swarmV5M2AvoidInt base pre h.1.1 h.1.2.1

set_option maxHeartbeats 2400000 in
theorem swarmV5M2_exists_stage1LocalSetup
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    (pre : SwarmW13M1PreSymFamily base) :
    Nonempty (SwarmV5M2Stage1LocalSetup base pre) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  let κ := base.B.S3.S.κ
  let W₀ : ∀ l : κ, CInfFramedDisc (base.B.S3.S.b_W l) := base.B.S3.S.whitney
  let bS : κ → ℝ := base.B.S3.bandStart
  have hParCore_eq : ∀ k (s : Bool) (u : ClosedD2),
      (swarmV5M2ParDisc pre k s).core u = (if s then (pre.MB_par k).core else (pre.MA_par k).core) u := by
    intro k s u; cases s <;> rfl
  -- 0. Compactness, closedness, and pole clearances
  have hCpar_cl2_cpt : ∀ k : κ, IsCompact ((pre.C_par k).scaledEmbed '' Metric.closedBall (0 : Euc4) 2) := fun k =>
    (isCompact_closedBall (0 : Euc4) 2).image_of_continuousOn
      ((OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)).smooth_on.continuousOn.mono
        (Metric.closedBall_subset_ball (by norm_num)))
  have hEnv_cpt : ∀ k : κ, IsCompact (pre.closedEnvelope k) := fun k =>
    ((isCompact_range (pre.MA_par k).framing.continuous).union
      (isCompact_range (pre.MB_par k).framing.continuous)).union (hCpar_cl2_cpt k)
  have hCoreEnv_sub : ∀ k, swarmV5M2CoreEnv pre k ⊆ pre.closedEnvelope k := fun k => by
    refine Set.union_subset_union_left _ (Set.union_subset_union ?_ ?_)
    · rintro _ ⟨u, rfl⟩; exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
    · rintro _ ⟨u, rfl⟩; exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  have hCoreEnv_cl : ∀ k, IsClosed (swarmV5M2CoreEnv pre k) := fun k =>
    (((isCompact_range (pre.MA_par k).core.continuous).union
      (isCompact_range (pre.MB_par k).core.continuous)).union (hCpar_cl2_cpt k)).isClosed
  have hCoreEnv_lf : LocallyFinite (swarmV5M2CoreEnv pre) := pre.env_lf.subset hCoreEnv_sub
  have hObs_cl : IsClosed (stage3WhitneyObstacle P base.B.S3.S.F') := by
    refine P.isClosed_K_union_bdy.union ?_
    exact (base.B.hF_lf.subset fun i => by
      rintro _ ⟨x, rfl⟩; exact ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩).isClosed_iUnion
        fun i => (isCompact_range (base.B.S3.S.F' i).core.continuous).isClosed
  have hColAll_cl : IsClosed (⋃ m : κ, Set.range (base.B.S3.S.outerCollar m).collarMap) := by
    have : CompactSpace outerCollarAnnulus :=
      isCompact_iff_compactSpace.mp
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
    exact base.B.S3.S.outerCollar_lf.isClosed_iUnion fun m =>
      (isCompact_range (base.B.S3.S.outerCollar m).isEmbedding.continuous).isClosed
  have hBodyPunc_cpt : ∀ m : κ, IsCompact
      ((base.B.S3.pkg.lift m).model.toThickened.thickening ∪
        Set.range (base.B.S3.pkg.lift m).punctureCap.disc.framing) := fun m =>
    (base.B.S3.pkg.lift m).model.toThickened.isCompact_thickening.union
      (isCompact_range (base.B.S3.pkg.lift m).punctureCap.disc.framing.continuous)
  have hBodyPunc_lf : LocallyFinite (fun m : κ =>
      (base.B.S3.pkg.lift m).model.toThickened.thickening ∪
        Set.range (base.B.S3.pkg.lift m).punctureCap.disc.framing) :=
    base.B.S3.pkg.CC.locally_finite.subset fun m => base.B.S3.pkg.body_and_puncture_subset_imgBall m
  have hBodyPuncAll_cl : IsClosed (⋃ m : κ, (base.B.S3.pkg.lift m).model.toThickened.thickening ∪
      Set.range (base.B.S3.pkg.lift m).punctureCap.disc.framing) :=
    hBodyPunc_lf.isClosed_iUnion fun m => (hBodyPunc_cpt m).isClosed
  have hOuterMer_cpt : ∀ (m : κ) (b : Bool), IsCompact
      (base.B.S3.pkg.rawMeridianFraming m b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) := fun m b => by
    have hdom : IsCompact {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖} :=
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
    cases b
    · exact hdom.image (base.B.S3.pkg.lift m).meridianA.framing.continuous
    · exact hdom.image (base.B.S3.pkg.lift m).meridianB.framing.continuous
  have hOuterMerAll_cl : IsClosed (⋃ m : κ, ⋃ b : Bool,
      base.B.S3.pkg.rawMeridianFraming m b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) := by
    have hlf : LocallyFinite (fun m : κ => ⋃ b : Bool,
        base.B.S3.pkg.rawMeridianFraming m b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) := by
      refine base.U.transverse_lf.subset fun m => Set.iUnion_subset fun b => ?_
      rintro _ ⟨p, hp, rfl⟩
      cases b
      · left; right; exact ⟨p, base.U.meridianA_tubed_outer_eq m p hp⟩
      · right; exact ⟨p, base.U.meridianB_tubed_outer_eq m p hp⟩
    exact hlf.isClosed_iUnion fun m =>
      isClosed_iUnion_of_finite fun b => (hOuterMer_cpt m b).isClosed
  have hWBandAll_cl : IsClosed (⋃ m : κ, (W₀ m).framing '' {p : StandardHandle | bS m ≤ ‖(p.1 : Euc 2)‖}) :=
    (base.B.S3.S.whitney_lf.subset fun m => Set.image_subset_range _ _).isClosed_iUnion fun m =>
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
        (W₀ m).framing.continuous).isClosed
  choose x_q hx_q_hit _ hx_q_lt_band hx_q_uniq using base.B.S3.private_hit_room
  have hq_mem_body : ∀ l : κ, base.B.S3.pkg.q l ∈ (base.B.S3.pkg.lift l).model.toThickened.thickening := fun l => by
    have h1 : base.B.S3.pkg.q l ∈ ({base.B.S3.pkg.q l} : Set M) := Set.mem_singleton _
    rw [← base.B.S3.pkg.body_hit l] at h1
    exact (base.B.S3.pkg.lift l).model.toThickened.coreSurface_subset h1.1
  have hcp_cl2 : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.closedBall (0 : Euc4) 2 := by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [DiffTop.cliffordParam, Real.cos_zero, Real.sin_zero]; norm_num
    nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
  have hsymq_mem_cl2 : ∀ k : κ, pre.sym_q k ∈ (pre.C_par k).scaledEmbed '' Metric.closedBall (0 : Euc4) 2 :=
    fun k => ⟨DiffTop.cliffordParam 1 (0, 0), hcp_cl2, rfl⟩
  have hsymq_not_M : ∀ k l (side : Bool) (u : ClosedD2),
      pre.sym_q k ≠ (swarmV5M2ParDisc pre l side).core u := by
    intro k l side u hEq
    by_cases hkl : k = l
    · subst hkl
      by_cases hu : ‖(u : Euc 2)‖ ≤ 1 / 2
      · rw [hParCore_eq] at hEq
        exact pre.M_int_avoid_neck_rib k side u hu (hEq ▸ ⟨DiffTop.cliffordParam 1 (0, 0),
          Or.inl (Or.inl cliffordParam_mem_symNeckSet0), rfl⟩)
      · push Not at hu
        let p0 : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        let oc := OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)
        have hcp_b4 : DiffTop.cliffordParam 1 (0, 0) ∈ oc.dom :=
          Metric.closedBall_subset_ball (by norm_num) hcp_cl2
        cases side
        · have hcol : (pre.MA_par k).core u = (pre.C_par k).scaledEmbed (symFlatMeridianA (pre.ηM_sym k) p0) :=
            pre.hMA_col k p0 hu.le
          rw [show (swarmV5M2ParDisc pre k false).core u = (pre.MA_par k).core u from rfl, hcol] at hEq
          have hz := oc.injective hcp_b4 (swarmV5M2_symFlat_core_mem_ball4 (pre.ηM_sym k) u).2 hEq
          exact (swarmV5M2_symFlat_core_avoid_rib_pole (pre.ηM_sym k) u).2.2 hz.symm
        · have hcol : (pre.MB_par k).core u = (pre.C_par k).scaledEmbed (symFlatMeridianB (pre.ηM_sym k) p0) :=
            pre.hMB_col k p0 hu.le
          rw [show (swarmV5M2ParDisc pre k true).core u = (pre.MB_par k).core u from rfl, hcol] at hEq
          have hz := oc.injective hcp_b4 (swarmV5M2_symFlat_core_mem_ball4 (pre.ηM_sym k) u).1 hEq
          exact (swarmV5M2_symFlat_core_avoid_rib_pole (pre.ηM_sym k) u).1.2 hz.symm
    · refine Set.disjoint_left.mp (pre.sym_cap_avoid_foreign_chart l k (Ne.symm hkl)) ?_ (hsymq_mem_cl2 k)
      cases side
      · exact Or.inl ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hEq.symm⟩
      · exact Or.inr ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hEq.symm⟩
  -- 1. Finite hit set `Hits l` and pairwise-separated radii `r_sep l h`
  let Hits := swarmV5M2Stage1Hits base pre
  have hHit_bounds : ∀ l h, h ∈ Hits l →
      ‖(h.2.2.1 : Euc 2)‖ < bS l ∧ ‖(h.2.2.2 : Euc 2)‖ < 1 / 2 ∧
      h.2.2.1 ≠ x_q l ∧ h.2.2.1 ≠ pre.x_sym l := by
    intro l ⟨k, side, x, u⟩ hMem
    change (W₀ l).core x = (swarmV5M2ParDisc pre k side).core u at hMem
    have hx_lt : ‖(x : Euc 2)‖ < bS l := by
      by_contra hge; push Not at hge
      refine Set.disjoint_left.mp (pre.env_avoid_whitney_band k l) ?_
        ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hge, rfl⟩
      change (W₀ l).core x ∈ _
      rw [hMem]; cases side
      · exact Or.inl (Or.inl ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
      · exact Or.inl (Or.inr ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
    have hu_lt : ‖(u : Euc 2)‖ < 1 / 2 := by
      by_contra hge; push Not at hge
      rw [hParCore_eq] at hMem
      exact (pre.W_avoid_chart_rib_and_Mcollar k l x).2 side u hge hMem
    have hne_q : x ≠ x_q l := by
      rintro rfl
      refine Set.disjoint_left.mp (pre.env_avoid_orig_body_punc k l) ?_ (Or.inl (hq_mem_body l))
      rw [← hx_q_hit l, hMem]; cases side
      · exact Or.inl (Or.inl ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
      · exact Or.inl (Or.inr ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
    have hne_s : x ≠ pre.x_sym l := by
      rintro rfl; exact hsymq_not_M l k side u ((pre.x_sym_hit l).symm.trans hMem)
    exact ⟨hx_lt, hu_lt, hne_q, hne_s⟩
  have hHit_x_inj : ∀ l h₁ h₂, h₁ ∈ Hits l → h₂ ∈ Hits l → h₁.2.2.1 = h₂.2.2.1 → h₁ = h₂ := by
    intro l ⟨k₁, s₁, x₁, u₁⟩ ⟨k₂, s₂, x₂, u₂⟩ h₁ h₂ hxEq
    dsimp only at hxEq; subst hxEq
    have h₁' : (W₀ l).core x₁ = (if s₁ then (pre.MB_par k₁).core else (pre.MA_par k₁).core) u₁ :=
      h₁.trans (hParCore_eq k₁ s₁ u₁)
    have h₂' : (W₀ l).core x₁ = (if s₂ then (pre.MB_par k₂).core else (pre.MA_par k₂).core) u₂ :=
      h₂.trans (hParCore_eq k₂ s₂ u₂)
    have hEqM := h₁'.symm.trans h₂'
    have hcl := (pre.W_M_hit_clean l k₁ s₁ x₁ u₁ h₁').1
    by_cases hks : (k₁, s₁) = (k₂, s₂)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hks
      by_cases hu : u₁ = u₂
      · subst hu; rfl
      · exact absurd (pre.M_self_dp_in_bad k₁ s₁ u₁ u₂ hu hEqM).1 hcl
    · exact absurd (pre.M_cross_in_bad k₁ k₂ s₁ s₂ u₁ u₂ hks hEqM) hcl
  have hHits_fin : ∀ l : κ, (Hits l).Finite := fun l => by
    let NearK : Set κ := {k : κ | (Set.range (W₀ l).core ∩ pre.closedEnvelope k).Nonempty}
    have hNearK_fin : NearK.Finite :=
      swarmV5M2_locallyFinite_finite_inter_compact pre.env_lf (isCompact_range (W₀ l).core.continuous)
    have hPair_fin : ∀ (k : κ) (s : Bool),
        {p : ClosedD2 × ClosedD2 | (W₀ l).core p.1 = (swarmV5M2ParDisc pre k s).core p.2}.Finite := by
      intro k s
      have hint : ∀ x u : ClosedD2, (W₀ l).core x = (swarmV5M2ParDisc pre k s).core u →
          ‖(x : Euc 2)‖ < 1 ∧ ‖(u : Euc 2)‖ < 1 := fun x u hEq =>
        let hb := hHit_bounds l (k, s, x, u) hEq
        ⟨hb.1.trans ((base.B.S3.bandStart_lt_half l).trans (by norm_num)), hb.2.1.trans (by norm_num)⟩
      cases s
      · exact swarmV5M2_finite_transverse_disc_hits P.orient (W₀ l) (pre.MA_par k)
          (base.B.S3.S.whitney_bij_fderiv l) hint (pre.W_transverse_M l k false)
      · exact swarmV5M2_finite_transverse_disc_hits P.orient (W₀ l) (pre.MB_par k)
          (base.B.S3.S.whitney_bij_fderiv l) hint (pre.W_transverse_M l k true)
    refine (hNearK_fin.biUnion fun k _ => Set.finite_iUnion fun s => (hPair_fin k s).image
      (fun p : ClosedD2 × ClosedD2 => (k, s, p.1, p.2))).subset ?_
    rintro ⟨k, s, x, u⟩ hMem
    refine Set.mem_iUnion₂.mpr ⟨k, ⟨(W₀ l).core x, ⟨x, rfl⟩, ?_⟩,
      Set.mem_iUnion.mpr ⟨s, ⟨(x, u), hMem, rfl⟩⟩⟩
    rw [hMem]; cases s
    · exact Or.inl (Or.inl ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
    · exact Or.inl (Or.inr ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
  have hSep_ex : ∀ l : κ, ∃ (r_q_l r_s_l : ℝ) (r_sep : Hits l → ℝ),
      0 < r_q_l ∧ 0 < r_s_l ∧ (∀ h, 0 < r_sep h) ∧
      (∀ h, ‖(h.1.2.2.1 : Euc 2)‖ + r_sep h < bS l) ∧
      (∀ h, r_sep h + r_q_l ≤ dist (h.1.2.2.1 : Euc 2) (x_q l).1) ∧
      (∀ h, r_sep h + r_s_l ≤ dist (h.1.2.2.1 : Euc 2) (pre.x_sym l).1) ∧
      (∀ h₁ h₂ : Hits l, h₁ ≠ h₂ → r_sep h₁ + r_sep h₂ ≤ dist (h₁.1.2.2.1 : Euc 2) (h₂.1.2.2.1 : Euc 2)) := by
    intro l
    let F : Finset (κ × Bool × ClosedD2 × ClosedD2) := (hHits_fin l).toFinset
    let Pts : Finset (Euc 2) := F.image (fun h => h.2.2.1.1) ∪ {(x_q l).1, (pre.x_sym l).1}
    let Dists : Finset ℝ :=
      ((Pts ×ˢ Pts).filter fun p => p.1 ≠ p.2).image (fun p => dist p.1 p.2) ∪
      F.image (fun h => bS l - ‖(h.2.2.1 : Euc 2)‖) ∪ {1 / 2}
    have hDists_ne : Dists.Nonempty := ⟨1 / 2, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
    have hDists_pos : ∀ d ∈ Dists, 0 < d := by
      intro d hd
      rcases Finset.mem_union.mp hd with hd1 | hd3
      · rcases Finset.mem_union.mp hd1 with hd_pair | hd_band
        · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hd_pair
          exact dist_pos.mpr (Finset.mem_filter.mp hab).2
        · obtain ⟨h, hhF, rfl⟩ := Finset.mem_image.mp hd_band
          exact sub_pos.mpr (hHit_bounds l h ((hHits_fin l).mem_toFinset.mp hhF)).1
      · rw [Finset.mem_singleton.mp hd3]; norm_num
    let δ : ℝ := (Dists.inf' hDists_ne id) / 4
    have hδ_pos : 0 < δ := by
      have : 0 < Dists.inf' hDists_ne id := (Finset.lt_inf'_iff hDists_ne).mpr hDists_pos
      dsimp only [δ]; linarith
    have hδ_le : ∀ d ∈ Dists, 4 * δ ≤ d := fun d hd => by
      have : Dists.inf' hDists_ne id ≤ d := Finset.inf'_le id hd
      dsimp only [δ]; linarith
    refine ⟨δ, δ, fun _ => δ, hδ_pos, hδ_pos, fun _ => hδ_pos, ?_, ?_, ?_, ?_⟩
    · intro h
      have hmem : bS l - ‖(h.1.2.2.1 : Euc 2)‖ ∈ Dists :=
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨h.1, (hHits_fin l).mem_toFinset.mpr h.2, rfl⟩))
      linarith [hδ_le _ hmem]
    · intro h
      have hne : (h.1.2.2.1 : Euc 2) ≠ (x_q l).1 := fun heq => (hHit_bounds l h.1 h.2).2.2.1 (Subtype.ext heq)
      have hmem : dist (h.1.2.2.1 : Euc 2) (x_q l).1 ∈ Dists :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨((h.1.2.2.1 : Euc 2), (x_q l).1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨h.1, (hHits_fin l).mem_toFinset.mpr h.2, rfl⟩),
             Finset.mem_union_right _ (Finset.mem_insert_self _ _)⟩, hne⟩, rfl⟩))
      linarith [hδ_le _ hmem]
    · intro h
      have hne : (h.1.2.2.1 : Euc 2) ≠ (pre.x_sym l).1 := fun heq => (hHit_bounds l h.1 h.2).2.2.2 (Subtype.ext heq)
      have hmem : dist (h.1.2.2.1 : Euc 2) (pre.x_sym l).1 ∈ Dists :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨((h.1.2.2.1 : Euc 2), (pre.x_sym l).1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨h.1, (hHits_fin l).mem_toFinset.mpr h.2, rfl⟩),
             Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩, hne⟩, rfl⟩))
      linarith [hδ_le _ hmem]
    · intro h₁ h₂ hne
      have hxne : (h₁.1.2.2.1 : Euc 2) ≠ (h₂.1.2.2.1 : Euc 2) := fun heq =>
        hne (Subtype.ext (hHit_x_inj l h₁.1 h₂.1 h₁.2 h₂.2 (Subtype.ext heq)))
      have hmem : dist (h₁.1.2.2.1 : Euc 2) (h₂.1.2.2.1 : Euc 2) ∈ Dists :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨((h₁.1.2.2.1 : Euc 2), (h₂.1.2.2.1 : Euc 2)), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨h₁.1, (hHits_fin l).mem_toFinset.mpr h₁.2, rfl⟩),
             Finset.mem_union_left _ (Finset.mem_image.mpr ⟨h₂.1, (hHits_fin l).mem_toFinset.mpr h₂.2, rfl⟩)⟩, hxne⟩, rfl⟩))
      linarith [hδ_le _ hmem]
  choose r_q r_s r_sep hr_q_pos hr_s_pos hr_sep_pos hr_sep_band hr_sep_q hr_sep_s hr_sep_pw using hSep_ex
  -- 2. Closed avoidance sets `AvoidExtra` and `AvoidInt`
  have hAvoidExtra_cl : ∀ k side, IsClosed (swarmV5M2AvoidExtra base pre k side) := fun k side => by
    have hOpp_cl : IsClosed (Set.range (swarmV5M2ParDisc pre k (!side)).core) :=
      (isCompact_range (swarmV5M2ParDisc pre k (!side)).core.continuous).isClosed
    have hFor_cl : IsClosed (⋃ k' ∈ {k' : κ | k' ≠ k}, swarmV5M2CoreEnv pre k') := by
      have : (⋃ k' ∈ {k' : κ | k' ≠ k}, swarmV5M2CoreEnv pre k') =
          ⋃ k' : {k' : κ // k' ≠ k}, swarmV5M2CoreEnv pre k'.1 := by ext x; simp
      rw [this]; exact (hCoreEnv_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun k' => hCoreEnv_cl k'.1
    exact ((((((hOpp_cl.union hFor_cl).union hObs_cl).union hColAll_cl).union
      hBodyPuncAll_cl).union hOuterMerAll_cl).union hWBandAll_cl).union isClosed_singleton
  have hAvoidExtra_disj : ∀ (k : κ) (side : Bool) (u : Euc 2) (hu : ‖u‖ < 15 / 16),
      u ∉ pre.M_bad k side →
      (swarmV5M2ParDisc pre k side).core ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩ ∉
        swarmV5M2AvoidExtra base pre k side := by
    intro k side u hu hnot hIn
    let uc : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩
    have hEnv : (swarmV5M2ParDisc pre k side).core uc ∈ pre.closedEnvelope k := by
      cases side
      · exact Or.inl (Or.inl ⟨(uc, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
      · exact Or.inl (Or.inr ⟨(uc, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
    rcases hIn with ((((((hOpp | hFor) | hObs) | hCol) | hBP) | hMer) | hWB) | hSym
    · obtain ⟨a, ha⟩ := hOpp
      rw [hParCore_eq, hParCore_eq] at ha
      exact hnot (pre.M_cross_in_bad k k side (!side) uc a (by cases side <;> simp) ha.symm)
    · obtain ⟨k', hk', hk'm⟩ := Set.mem_iUnion₂.mp hFor
      rcases hk'm with (⟨a, ha⟩ | ⟨a, ha⟩) | hCh
      · rw [hParCore_eq] at ha
        exact hnot (pre.M_cross_in_bad k k' side false uc a (fun h => hk' (congrArg Prod.fst h).symm) ha.symm)
      · rw [hParCore_eq] at ha
        exact hnot (pre.M_cross_in_bad k k' side true uc a (fun h => hk' (congrArg Prod.fst h).symm) ha.symm)
      · refine Set.disjoint_left.mp (pre.sym_cap_avoid_foreign_chart k k' (Ne.symm hk')) ?_ hCh
        cases side
        · exact Or.inl ⟨(uc, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
        · exact Or.inr ⟨(uc, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
    · exact Set.disjoint_left.mp (pre.env_avoid_obs k) hEnv hObs
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hCol
      exact Set.disjoint_left.mp (pre.env_avoid_collar k m) hEnv hm
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hBP
      exact Set.disjoint_left.mp (pre.env_avoid_orig_body_punc k m) hEnv hm
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hMer; obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hm
      exact Set.disjoint_left.mp (pre.env_avoid_outer_meridian k m b) hEnv hb
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hWB
      exact Set.disjoint_left.mp (pre.env_avoid_whitney_band k m) hEnv hm
    · exact hsymq_not_M k k side uc hSym.symm
  have hAvoidInt_cl : ∀ k side, IsClosed (swarmV5M2AvoidInt base pre k side) := fun k side => by
    have hcpt : IsCompact (symRibBoxB ∪ symRibBoxA ∪ symNeckSet 0) :=
      (isCompact_symRibBoxB.union isCompact_symRibBoxA).union (isCompact_symNeckSet 0)
    have hsub : symRibBoxB ∪ symRibBoxA ∪ symNeckSet 0 ⊆ Metric.ball (0 : Euc4) 4 :=
      Set.union_subset (Set.union_subset symRibBoxB_subset_ball4 symRibBoxA_subset_ball4)
        (by rintro _ ⟨q, _, rfl⟩
            exact Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (symCore_mem_ball3 le_rfl (by norm_num) q))
    exact (hcpt.image_of_continuousOn
      ((OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)).smooth_on.continuousOn.mono hsub)).isClosed.union
        (hAvoidExtra_cl k side)
  have hAvoidInt_disj : ∀ (k : κ) (side : Bool) (u : Euc 2) (hu : ‖u‖ ≤ 1 / 2),
      u ∉ pre.M_bad k side →
      (swarmV5M2ParDisc pre k side).core ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩ ∉
        swarmV5M2AvoidInt base pre k side := by
    intro k side u hu hnot hIn
    rcases hIn with ⟨z, hz, hzEq⟩ | hEx
    · rw [hParCore_eq] at hzEq
      apply pre.M_int_avoid_neck_rib k side ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩ hu
      refine ⟨z, ?_, hzEq⟩
      rcases hz with (hB | hA) | hN
      · exact Or.inl (Or.inr hB)
      · exact Or.inr hA
      · exact Or.inl (Or.inl hN)
    · exact hAvoidExtra_disj k side u (by linarith) hnot hEx
  -- 3. Construct Stage 0–1 for every `(l, h)` using `Part1E.swarmW13_exists_singleHit_stage01`
  have hStage01_ex : ∀ (l : κ) (h : Hits l),
      ∃ D : SwarmW13SingleHitStage01 (swarmV5M2WeakenW base l) (swarmV5M2ParDisc pre h.1.1 h.1.2.1)
          h.1.2.2.1.1 h.1.2.2.2.1 (bS l),
        D.r_h ≤ r_sep l h / 3 ∧
        Disjoint D.Supp01 (swarmV5M2AvoidExtra base pre h.1.1 h.1.2.1) ∧
        Disjoint
          ((swarmV5M2ParDisc pre h.1.1 h.1.2.1).framing ''
            {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube})
          (swarmV5M2AvoidExtra base pre h.1.1 h.1.2.1) ∧
        Disjoint ((W₀ l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ D.r_h})
          (swarmV5M2AvoidInt base pre h.1.1 h.1.2.1) ∧
        Disjoint
          ((swarmV5M2ParDisc pre h.1.1 h.1.2.1).framing ''
            {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube})
          (swarmV5M2AvoidInt base pre h.1.1 h.1.2.1) ∧
        (∀ u v : Euc 2, D.r_h / 2 < ‖u - h.1.2.2.1.1‖ → ‖u - h.1.2.2.1.1‖ < D.r_h → ‖v‖ < 3 / 2 →
          (W₀ l).extMap (euc2ProdToEuc4 (u, D.s_thin • v)) ∉ swarmV5M2AvoidInt base pre h.1.1 h.1.2.1) := by
    intro l ⟨⟨k, side, x, u⟩, hMem⟩
    have hb := hHit_bounds l (k, side, x, u) hMem
    have hMem' : (W₀ l).core x = (if side then (pre.MB_par k).core else (pre.MA_par k).core) u :=
      hMem.trans (hParCore_eq k side u)
    have hcl := pre.W_M_hit_clean l k side x u hMem'
    have hR_le1 : bS l ≤ 1 := (base.B.S3.bandStart_lt_half l).le.trans (by norm_num)
    have hseg_notF : ∀ t : ℝ, -(7 / 8 : ℝ) ≤ t → t ≤ -(1 / 2 : ℝ) →
        (WithLp.toLp 2 ![t, 0] : Euc 2) ∉ pre.M_bad k side := fun t htl hth hF => by
      have hlt := pre.M_bad_sub_half k side _ hF
      have hsq : ‖(WithLp.toLp 2 ![t, 0] : Euc 2)‖ ^ 2 = t ^ 2 := by rw [norm_sq_toLp2]; ring
      nlinarith [norm_nonneg (WithLp.toLp 2 ![t, 0] : Euc 2)]
    have hParBij : ∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((swarmV5M2ParDisc pre k side).extMap (handleToEuc4 p)) ∘
          (swarmV5M2ParDisc pre k side).extMap) (handleToEuc4 p)) := by
      cases side
      · exact pre.MA_par_bij k
      · exact pre.MB_par_bij k
    have hTr : IsManifoldTransverseAt 4 (discCoreMap4D (W₀ l))
        (discCoreMap4D (swarmV5M2ParDisc pre k side)) x.1 u.1 := by
      cases side
      · exact pre.W_transverse_M l k false x u
      · exact pre.W_transverse_M l k true x u
    have hSelfBad : ∀ a b : ClosedD2, a ≠ b →
        (swarmV5M2ParDisc pre k side).core a = (swarmV5M2ParDisc pre k side).core b →
        a.1 ∈ pre.M_bad k side ∧ b.1 ∈ pre.M_bad k side := fun a b hab hEq => by
      rw [hParCore_eq, hParCore_eq] at hEq
      exact pre.M_self_dp_in_bad k side a b hab hEq
    obtain ⟨D, hrmax, hS, hCore, _, hWint, hMint, hAnn⟩ := swarmW13_exists_singleHit_stage01
      (swarmV5M2WeakenW base l) (swarmV5M2ParDisc pre k side) (base.B.S3.S.whitney_bij_fderiv l) hParBij
      hb.1 hR_le1 (hb.2.1.trans (by norm_num))
      (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hMem)
      hTr (pre.M_bad_fin k side) hcl.1 hseg_notF hSelfBad
      (hAvoidExtra_cl k side) (hAvoidExtra_disj k side)
      (hAvoidInt_cl k side) (hAvoidInt_disj k side)
      (hAvoidInt_disj k side u.1 hb.2.1.le hcl.1)
      (div_pos (hr_sep_pos l ⟨(k, side, x, u), hMem⟩) (by norm_num : (0 : ℝ) < 3))
    exact ⟨D, hrmax, hS, hCore, hWint, hMint, hAnn⟩
  choose D_hit hD_rmax hD_avExtra hD_coreExtra hD_avInt hD_mintInt hD_annInt using hStage01_ex
  exact ⟨{
    hEnv_cpt := hEnv_cpt
    hsymq_mem_cl2 := hsymq_mem_cl2
    x_q := x_q
    hx_q_hit := hx_q_hit
    hx_q_lt_band := hx_q_lt_band
    hx_q_uniq := hx_q_uniq
    hHits_fin := hHits_fin
    r_q := r_q
    r_s := r_s
    r_sep := r_sep
    hr_q_pos := hr_q_pos
    hr_s_pos := hr_s_pos
    hr_sep_pos := hr_sep_pos
    hr_sep_band := hr_sep_band
    hr_sep_q := hr_sep_q
    hr_sep_s := hr_sep_s
    hr_sep_pw := hr_sep_pw
    D_hit := D_hit
    hD_rmax := hD_rmax
    hD_avExtra := hD_avExtra
    hD_coreExtra := hD_coreExtra
    hD_avInt := hD_avInt
    hD_mintInt := hD_mintInt
    hD_annInt := hD_annInt
  }⟩

end Stage1LocalSetup

end Poincare4DModern.Core
