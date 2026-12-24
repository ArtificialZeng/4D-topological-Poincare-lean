import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_02_TopCapTransferAndAssembler4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5M2Push_03B_FixedCompactTransverse

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 `Sub2.5` — Module 03: Distinct Stage-1 Offsets, Obstacle-Parametric Generic Transversality & Canonical Puncture Selection
(`BKKPR15_16Stage4_SwarmP1AExtra_05E_03_GeneralPositionAndOuterClear4D`)

Completely obstacle-parametric (independent of `V0_01B` and `Sub2.4`), providing the three geometric
foundations for `Sub2.5` wide-shell tubed branches:

1. **Distinct Stage-1 `.parallelTorus` Offsets (`extra05E_stage1_parTorus_alpha_ne`)**:
   Proves that any two distinct Stage-1 `.parallelTorus` punctures `(k₁, j₁) ≠ (k₂, j₂)` targeting
   the same Clifford torus label `l₁ = l₂` necessarily have `α₁ ≠ α₂` (independent of `sgn` and
   `ρ_par`), plus outer-collar disjointness and injectivity of `SmoothCap4D.swarmParSubCap` on
   `{R ≤ ‖u‖}` whenever the parent cap is injective on `{R ≤ ‖p.1‖ ∧ ‖p.2‖ ≤ δ_inj}`.
2. **Obstacle-Parametric Countable Locally-Finite Generic Transversality (`extra05E_exists_generic_capFamily`)**:
   Perturbs any locally-finite family of smooth caps `C₀ : ∀ x : Idx, SmoothCap4D (b x)` with
   pairwise-disjoint boundaries, closed open-disk obstacle `Z_open` (containing all `Set.range (b x).map`),
   and per-index closed core obstacle `Z_core x` inside `{‖u‖ < r_col x}` (`1/2 ≤ r_col x < 1`)
   into a globally self-transverse, mutually transverse, triple-point-free family `C x` preserving
   `Set.range (C x).disc.framing ⊆ Set.range (C₀ x).disc.framing`, exact outer collars on
   `{r_col x ≤ ‖p.1‖}`, and strict inner hit containment `‖u‖ < r_col x ∧ ‖v‖ < r_col y` for EVERY
   self-hit and cross-hit!
3. **Canonical Puncture Selection (`extra05E_select_punctures_of_generic`)**:
   Using the strict total order `(enum x, u.1 0, u.1 1)`, canonically selects one side of every
   self-double-point and cross-double-point into a finite puncture set `P x ⊂ {‖u‖ < r_col x}` with
   a unique unpunctured transverse partner `(y_u, v_u)` (`v_u ∉ P y_u`, `‖v_u‖ < r_col y_u`,
   globally embedded & pairwise disjoint off `P`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Distinct Stage-1 `.parallelTorus` Offsets & Outer-Collar Disjointness -/

section Stage1ParTorusDistinctAlpha

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- The canonical base attaching point `(basePointS1, 0) : attachingRegion`. -/
def extra05E_baseAttPt : attachingRegion :=
  ⟨(⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩,
    ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩

lemma extra05E_torusBasisAMap_baseAtt_mem :
    torusBasisAMap extra05E_baseAttPt ∈ modelPuncturedTorus4D := by
  refine ⟨((⟨basePointS1.1, basePointS1.2⟩, ⟨torusAntiE0, by
    rw [mem_sphere_zero_iff_norm, norm_torusAntiE0]⟩),
    ⟨torusBaseE0, by rw [mem_closedBall_zero_iff, norm_torusBaseE0]⟩), ⟨?_, trivial⟩, ?_⟩
  · change (1 / 16 : ℝ) ≤ ‖basePointS1.1 - torusBaseE0‖ ^ 2 + ‖torusAntiE0 - torusBaseE0‖ ^ 2
    have hdiff : torusAntiE0 - torusBaseE0 = (-2 : ℝ) • torusBaseE0 := by
      ext i; fin_cases i <;> (simp [torusAntiE0, torusBaseE0]; try ring)
    have hnorm : ‖torusAntiE0 - torusBaseE0‖ = 2 := by
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        norm_torusBaseE0, mul_one]
    rw [hnorm]
    nlinarith [sq_nonneg ‖basePointS1.1 - torusBaseE0‖]
  · unfold torusBasisAMap extra05E_baseAttPt
    simp [rotAngle2D]

/-- Any two distinct Stage-1 `.parallelTorus` punctures `(k₁, j₁) ≠ (k₂, j₂)` targeting the SAME
Clifford torus label `l₁ = l₂` necessarily have `α₁ ≠ α₂` (regardless of `sgn` and `ρ_par`),
because at `(basePointS1, 0)` the `±ρ_par * 0` normal term vanishes. -/
theorem extra05E_stage1_parTorus_alpha_ne
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {k₁ k₂ : Qv.Q.S.κ} {j₁ : Fin (S1.C k₁).g} {j₂ : Fin (S1.C k₂).g}
    (hne : (⟨k₁, j₁⟩ : Σ k, Fin (S1.C k).g) ≠ ⟨k₂, j₂⟩)
    (h₁ : S1.isParTorus k₁ j₁) (h₂ : S1.isParTorus k₂ j₂)
    (hl : S1.parTorusLabel k₁ j₁ h₁ = S1.parTorusLabel k₂ j₂ h₂) :
    S1.parTorusAlpha k₁ j₁ h₁ ≠ S1.parTorusAlpha k₂ j₂ h₂ := by
  intro hα
  have hmem := extra05E_torusBasisAMap_baseAtt_mem
  have hcore_eq (l : Qv.Q.S.κ) (s : Bool) {o ρ : ℝ} (ho : |o| ≤ 1 / 2)
      (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
      ((Qv.capSmooth l (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
        s ho hρ0 hρ).disc.framing extra05E_baseAttPt.1 =
      discOffsetCore4D
        (Qv.capSmooth l (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).disc
        (SwarmV5.swarmCapOffset o)
        (swarmPuncDiskDiffeo2D.toEquiv basePointS1.1) := by
    let C := Qv.capSmooth l (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))
    change (C.swarmParSubCap s ho hρ0 hρ).disc.framing
      (⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [← (C.swarmParSubCap s ho hρ0 hρ).disc.extMap_eq
      (⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩, ⟨0, mem_closedBall_self zero_le_one⟩)]
    exact C.swarm_parallel_coreMap_eq_v5 s ho hρ0 hρ basePointS1.1
  cases hk₁ : S1.kind k₁ j₁ with
  | localFill =>
    simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk₁] at h₁
  | parallelTorus l₁ sgn₁ α₁ ρ₁ hα₁ hρ₁0 hρ₁ hbasisA₁ _ =>
    cases hk₂ : S1.kind k₂ j₂ with
    | localFill =>
      simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk₂] at h₂
    | parallelTorus l₂ sgn₂ α₂ ρ₂ hα₂ hρ₂0 hρ₂ hbasisA₂ _ =>
      obtain ⟨hl₁, _, hαe₁, _⟩ := S1.parTorus_eq_of_kind k₁ j₁ hk₁ h₁
      obtain ⟨hl₂, _, hαe₂, _⟩ := S1.parTorus_eq_of_kind k₂ j₂ hk₂ h₂
      have hl' : l₁ = l₂ := hl₁.symm.trans (hl.trans hl₂)
      have hα' : α₁ = α₂ := hαe₁.symm.trans (hα.trans hαe₂)
      have h1 := hbasisA₁ extra05E_baseAttPt
      have h2 := hbasisA₂ extra05E_baseAttPt
      rw [hcore_eq] at h1 h2
      have hpt : (S1.t k₁).torusMap j₁ (torusBasisAMap extra05E_baseAttPt) =
          (S1.t k₂).torusMap j₂ (torusBasisAMap extra05E_baseAttPt) := by
        rw [h1, h2, hl', hα']
      by_cases hk : k₁ = k₂
      · subst hk
        have hj : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
        exact Set.disjoint_left.mp ((S1.t k₁).htor_pw hj)
          ⟨torusBasisAMap extra05E_baseAttPt, hmem, rfl⟩
          ⟨torusBasisAMap extra05E_baseAttPt, hmem, hpt.symm⟩
      · exact Set.disjoint_left.mp (S1.torus_pw_cross hk)
          (Set.mem_iUnion.mpr ⟨j₁, torusBasisAMap extra05E_baseAttPt, hmem, rfl⟩)
          (Set.mem_iUnion.mpr ⟨j₂, torusBasisAMap extra05E_baseAttPt, hmem, hpt.symm⟩)

omit [SecondCountableTopology M] in
/-- If `C.disc.framing` is injective on `{p | R ≤ ‖p.1‖ ∧ ‖p.2‖ ≤ δ_inj}`, then two parallel
subcaps of `C` with distinct offsets `o₁ ≠ o₂` (`|o₁|, |o₂| ≤ δ_inj`) have disjoint cores on
`{u : ClosedD2 | R ≤ ‖u.1‖}`. -/
theorem extra05E_parSubCap_disjoint_collar_of_ne_offset
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) {R δ_inj : ℝ}
    (hInj : Set.InjOn C.disc.framing
      {p : StandardHandle | R ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ δ_inj})
    {s₁ s₂ : Bool} {o₁ o₂ ρ₁ ρ₂ : ℝ}
    (ho₁ : |o₁| ≤ 1 / 2) (ho₂ : |o₂| ≤ 1 / 2)
    (hρ₁0 : 0 < ρ₁) (hρ₁ : ρ₁ ≤ 1 / 32) (hρ₂0 : 0 < ρ₂) (hρ₂ : ρ₂ ≤ 1 / 32)
    (hδ₁ : |o₁| ≤ δ_inj) (hδ₂ : |o₂| ≤ δ_inj) (hne : o₁ ≠ o₂) :
    Disjoint
      ((C.swarmParSubCap s₁ ho₁ hρ₁0 hρ₁).disc.core '' {u : ClosedD2 | R ≤ ‖(u : Euc 2)‖})
      ((C.swarmParSubCap s₂ ho₂ hρ₂0 hρ₂).disc.core '' {u : ClosedD2 | R ≤ ‖(u : Euc 2)‖}) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, hEq⟩
  let u₁' : ClosedD2 := ⟨swarmPuncDiskDiffeo2D.toEquiv u₁.1, by
    rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]; exact mem_closedBall_zero_iff.mp u₁.2⟩
  let u₂' : ClosedD2 := ⟨swarmPuncDiskDiffeo2D.toEquiv u₂.1, by
    rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]; exact mem_closedBall_zero_iff.mp u₂.2⟩
  let w₁ : ClosedD2 := ⟨SwarmV5.swarmCapOffset o₁, by
    rw [mem_closedBall_zero_iff, SwarmV5.swarmCapOffset_norm]; linarith⟩
  let w₂ : ClosedD2 := ⟨SwarmV5.swarmCapOffset o₂, by
    rw [mem_closedBall_zero_iff, SwarmV5.swarmCapOffset_norm]; linarith⟩
  have h1 : (C.swarmParSubCap s₁ ho₁ hρ₁0 hρ₁).disc.core u₁ = C.disc.framing (u₁', w₁) := by
    change (C.swarmParSubCap s₁ ho₁ hρ₁0 hρ₁).disc.framing (u₁, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [← (C.swarmParSubCap s₁ ho₁ hρ₁0 hρ₁).disc.extMap_eq (u₁, ⟨0, mem_closedBall_self zero_le_one⟩)]
    exact (C.swarm_parallel_coreMap_eq_v5 s₁ ho₁ hρ₁0 hρ₁ u₁.1).trans (C.disc.extMap_eq (u₁', w₁))
  have h2 : (C.swarmParSubCap s₂ ho₂ hρ₂0 hρ₂).disc.core u₂ = C.disc.framing (u₂', w₂) := by
    change (C.swarmParSubCap s₂ ho₂ hρ₂0 hρ₂).disc.framing (u₂, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [← (C.swarmParSubCap s₂ ho₂ hρ₂0 hρ₂).disc.extMap_eq (u₂, ⟨0, mem_closedBall_self zero_le_one⟩)]
    exact (C.swarm_parallel_coreMap_eq_v5 s₂ ho₂ hρ₂0 hρ₂ u₂.1).trans (C.disc.extMap_eq (u₂', w₂))
  have hm₁ : (u₁', w₁) ∈ {p : StandardHandle | R ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ δ_inj} :=
    ⟨by change R ≤ ‖swarmPuncDiskDiffeo2D.toEquiv u₁.1‖; rw [norm_swarmPuncDiskDiffeo2D]; exact hu₁,
     by change ‖SwarmV5.swarmCapOffset o₁‖ ≤ δ_inj; rw [SwarmV5.swarmCapOffset_norm]; exact hδ₁⟩
  have hm₂ : (u₂', w₂) ∈ {p : StandardHandle | R ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ δ_inj} :=
    ⟨by change R ≤ ‖swarmPuncDiskDiffeo2D.toEquiv u₂.1‖; rw [norm_swarmPuncDiskDiffeo2D]; exact hu₂,
     by change ‖SwarmV5.swarmCapOffset o₂‖ ≤ δ_inj; rw [SwarmV5.swarmCapOffset_norm]; exact hδ₂⟩
  have hp_eq := hInj hm₁ hm₂ (h1.symm.trans (hEq.symm.trans h2))
  exact hne (SwarmV5.swarmCapOffset_injective (congrArg (fun p : StandardHandle => (p.2 : Euc 2)) hp_eq))

omit [SecondCountableTopology M] in
/-- If `C.disc.framing` is injective on `{p | R ≤ ‖p.1‖ ∧ ‖p.2‖ ≤ δ_inj}`, then a parallel subcap
of `C` at offset `|o| ≤ δ_inj` has injective core on `{u : ClosedD2 | R ≤ ‖u.1‖}`. -/
theorem extra05E_parSubCap_inj_collar
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) {R δ_inj : ℝ}
    (hInj : Set.InjOn C.disc.framing
      {p : StandardHandle | R ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ δ_inj})
    {s : Bool} {o ρ : ℝ}
    (ho : |o| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) (hδ : |o| ≤ δ_inj) :
    Set.InjOn (C.swarmParSubCap s ho hρ0 hρ).disc.core {u : ClosedD2 | R ≤ ‖(u : Euc 2)‖} := by
  intro u₁ hu₁ u₂ hu₂ hEq
  let u₁' : ClosedD2 := ⟨swarmPuncDiskDiffeo2D.toEquiv u₁.1, by
    rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]; exact mem_closedBall_zero_iff.mp u₁.2⟩
  let u₂' : ClosedD2 := ⟨swarmPuncDiskDiffeo2D.toEquiv u₂.1, by
    rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]; exact mem_closedBall_zero_iff.mp u₂.2⟩
  let w : ClosedD2 := ⟨SwarmV5.swarmCapOffset o, by
    rw [mem_closedBall_zero_iff, SwarmV5.swarmCapOffset_norm]; linarith⟩
  have h1 : (C.swarmParSubCap s ho hρ0 hρ).disc.core u₁ = C.disc.framing (u₁', w) := by
    change (C.swarmParSubCap s ho hρ0 hρ).disc.framing (u₁, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [← (C.swarmParSubCap s ho hρ0 hρ).disc.extMap_eq (u₁, ⟨0, mem_closedBall_self zero_le_one⟩)]
    exact (C.swarm_parallel_coreMap_eq_v5 s ho hρ0 hρ u₁.1).trans (C.disc.extMap_eq (u₁', w))
  have h2 : (C.swarmParSubCap s ho hρ0 hρ).disc.core u₂ = C.disc.framing (u₂', w) := by
    change (C.swarmParSubCap s ho hρ0 hρ).disc.framing (u₂, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [← (C.swarmParSubCap s ho hρ0 hρ).disc.extMap_eq (u₂, ⟨0, mem_closedBall_self zero_le_one⟩)]
    exact (C.swarm_parallel_coreMap_eq_v5 s ho hρ0 hρ u₂.1).trans (C.disc.extMap_eq (u₂', w))
  have hm₁ : (u₁', w) ∈ {p : StandardHandle | R ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ δ_inj} :=
    ⟨by change R ≤ ‖swarmPuncDiskDiffeo2D.toEquiv u₁.1‖; rw [norm_swarmPuncDiskDiffeo2D]; exact hu₁,
     by change ‖SwarmV5.swarmCapOffset o‖ ≤ δ_inj; rw [SwarmV5.swarmCapOffset_norm]; exact hδ⟩
  have hm₂ : (u₂', w) ∈ {p : StandardHandle | R ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ δ_inj} :=
    ⟨by change R ≤ ‖swarmPuncDiskDiffeo2D.toEquiv u₂.1‖; rw [norm_swarmPuncDiskDiffeo2D]; exact hu₂,
     by change ‖SwarmV5.swarmCapOffset o‖ ≤ δ_inj; rw [SwarmV5.swarmCapOffset_norm]; exact hδ⟩
  have hp_eq := hInj hm₁ hm₂ (h1.symm.trans (hEq.trans h2))
  have hu' : swarmPuncDiskDiffeo2D.toEquiv u₁.1 = swarmPuncDiskDiffeo2D.toEquiv u₂.1 :=
    congrArg (fun p : StandardHandle => (p.1 : Euc 2)) hp_eq
  exact Subtype.ext (swarmPuncDiskDiffeo2D.toEquiv.injective hu')

end Stage1ParTorusDistinctAlpha

/-! ## Section 2: Obstacle-Parametric Countable Locally-Finite Generic Transversality Sweep -/

section GenericCapFamilySweep

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
lemma extra05E_lf_finite_inter_compact {ι' : Type*} {f : ι' → Set M} {K_c : Set M}
    (hf : LocallyFinite f) (hK : IsCompact K_c) :
    {i : ι' | (f i ∩ K_c).Nonempty}.Finite := by
  choose U hUx hUfin using hf
  have hcov : K_c ⊆ ⋃ x : M, interior (U x) := fun x _ =>
    mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hUx x)⟩
  obtain ⟨s, hsub⟩ := hK.elim_finite_subcover (fun x => interior (U x)) (fun _ => isOpen_interior) hcov
  refine (s.finite_toSet.biUnion fun x _ => hUfin x).subset ?_
  rintro i ⟨y, hyf, hyK⟩
  rcases mem_iUnion₂.mp (hsub hyK) with ⟨x, hxs, hyU⟩
  exact mem_iUnion₂.mpr ⟨x, hxs, ⟨y, hyf, interior_subset hyU⟩⟩

omit [SecondCountableTopology M] in
/-- Upgrades a collar-preserving `CInfFramedDisc b` (with `bij_fderiv` and open-disc core disjoint
from `Set.range b.map`) into a genuine `SmoothCap4D b` via normal thinning, preserving `.core`,
`discCoreMap4D`, `Set.range framing ⊆`, `framing '' {p | p.1 ∈ OpenD2} ⊆`, and outer collar
`{(1 + R)/2 ≤ ‖p.1‖}` identically. -/
lemma extra05E_mkSmoothCap_of_collar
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
      (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
        D.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∧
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
  refine ⟨C_thin, ?_, ?_, ?_, ?_, ?_⟩
  · ext u
    change D.framing (mapH (u, ⟨0, mem_closedBall_self zero_le_one⟩)) =
      D.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    congr 1; exact Prod.ext rfl (Subtype.ext (by simp [mapH]))
  · funext u
    change D.extMap (thinNormalMap4D ρ R (euc2ProdToEuc4 (u, 0))) = D.extMap (euc2ProdToEuc4 (u, 0))
    simp [thinNormalMap4D, euc4ToEuc2Prod_euc2ProdToEuc4]
  · rintro _ ⟨p, rfl⟩; exact ⟨mapH p, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩; exact ⟨mapH p, hp, rfl⟩
  · intro p hp
    have hmap_id : mapH p = p := isEmbedding_handleToEuc4.injective
      ((hmapH_eq p).symm.trans (thinNormalMap4D_eq_id_of_ge hR1 (by simpa [handleToEuc4] using hp)))
    change D.framing (mapH p) = C₀.disc.framing p
    rw [hmap_id, hCol p (by linarith)]

omit [SecondCountableTopology M] in
/-- Compactness margin `R ∈ [1/2, 1)` strictly bounding all self-hits of `D` and all mutual hits
of `D` with finitely many discs `E j`. -/
lemma extra05E_exists_hit_radius_lt_one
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

/-- Output of the obstacle-parametric generic transversality sweep: a locally-finite, self-transverse,
mutually transverse, triple-point-free family of smooth caps `C x` preserving framings, outer
collars `{r_col x ≤ ‖p.1‖}`, all obstacle clearances, and strict inner hit containment
`‖u‖ < r_col x ∧ ‖v‖ < r_col y` for EVERY self-hit and cross-hit. -/
structure Extra05EGenericCapFamily
    {Idx : Type} {K_obs : Set M}
    (b : Idx → FramedDiskBoundary M K_obs)
    (C₀ : ∀ x : Idx, SmoothCap4D (b x))
    (orient : SmoothOrientation4D M)
    (Z_open : Set M) (Z_core : Idx → Set M) where
  C : ∀ x : Idx, SmoothCap4D (b x)
  r_col : Idx → ℝ
  hr_col : ∀ x, 1 / 2 ≤ r_col x ∧ r_col x < 1
  sub : ∀ x, Set.range (C x).disc.framing ⊆ Set.range (C₀ x).disc.framing
  collar : ∀ x (p : StandardHandle), r_col x ≤ ‖(p.1 : Euc 2)‖ →
    (C x).disc.framing p = (C₀ x).disc.framing p
  open_disj : ∀ x (u : ClosedD2), (u : Euc 2) ∈ OpenD2 → (C x).disc.core u ∉ Z_open
  core_disj : ∀ x, Disjoint (Set.range (C x).disc.core) (Z_core x)
  self_tr : ∀ x (u v : ClosedD2), u ≠ v → (C x).disc.core u = (C x).disc.core v →
    manifoldTransverseSign4D orient (discCoreMap4D (C x).disc) (discCoreMap4D (C x).disc) u.1 v.1 ≠ 0
  pair_tr : ∀ x y, x ≠ y → ∀ u v : ClosedD2, (C x).disc.core u = (C y).disc.core v →
    manifoldTransverseSign4D orient (discCoreMap4D (C x).disc) (discCoreMap4D (C y).disc) u.1 v.1 ≠ 0
  no_triple : ∀ x₁ x₂ x₃ (u₁ u₂ u₃ : ClosedD2),
    (x₁, u₁) ≠ (x₂, u₂) → (x₁, u₁) ≠ (x₃, u₃) → (x₂, u₂) ≠ (x₃, u₃) →
    (C x₁).disc.core u₁ = (C x₂).disc.core u₂ → (C x₁).disc.core u₁ ≠ (C x₃).disc.core u₃
  self_fin : ∀ x, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (C x).disc.core p.1 = (C x).disc.core p.2}.Finite
  pair_fin : ∀ x y, x ≠ y → {p : ClosedD2 × ClosedD2 | (C x).disc.core p.1 = (C y).disc.core p.2}.Finite
  hit_lt_rcol_self : ∀ x (u v : ClosedD2), u ≠ v → (C x).disc.core u = (C x).disc.core v →
    ‖(u : Euc 2)‖ < r_col x ∧ ‖(v : Euc 2)‖ < r_col x
  hit_lt_rcol_pair : ∀ x y, x ≠ y → ∀ u v : ClosedD2, (C x).disc.core u = (C y).disc.core v →
    ‖(u : Euc 2)‖ < r_col x ∧ ‖(v : Euc 2)‖ < r_col y
  lf : LocallyFinite fun x : Idx => Set.range (C x).disc.framing
  enum : Idx → ℕ
  enum_inj : Function.Injective enum

private structure Extra05ESweepState
    {Idx : Type} {K_obs : Set M}
    (b : Idx → FramedDiskBoundary M K_obs)
    (C₀ : ∀ x : Idx, SmoothCap4D (b x))
    (orient : SmoothOrientation4D M)
    (enum : Idx → ℕ)
    (Z_open : Set M) (Z_core : Idx → Set M)
    (n : ℕ) where
  C : ∀ x : Idx, SmoothCap4D (b x)
  r_col : Idx → ℝ
  hr_col : ∀ x, 1 / 2 ≤ r_col x ∧ r_col x < 1
  sub : ∀ x, Set.range (C x).disc.framing ⊆ Set.range (C₀ x).disc.framing
  collar : ∀ x (p : StandardHandle), r_col x ≤ ‖(p.1 : Euc 2)‖ →
    (C x).disc.framing p = (C₀ x).disc.framing p
  open_disj : ∀ x (u : ClosedD2), (u : Euc 2) ∈ OpenD2 → (C x).disc.core u ∉ Z_open
  core_disj : ∀ x, Disjoint (Set.range (C x).disc.core) (Z_core x)
  self_tr : ∀ x, enum x < n → ∀ u v : ClosedD2, u ≠ v → (C x).disc.core u = (C x).disc.core v →
    manifoldTransverseSign4D orient (discCoreMap4D (C x).disc) (discCoreMap4D (C x).disc) u.1 v.1 ≠ 0
  pair_tr : ∀ x y, enum x < n → enum y < n → x ≠ y → ∀ u v : ClosedD2,
    (C x).disc.core u = (C y).disc.core v →
    manifoldTransverseSign4D orient (discCoreMap4D (C x).disc) (discCoreMap4D (C y).disc) u.1 v.1 ≠ 0
  no_triple : ∀ x₁ x₂ x₃, enum x₁ < n → enum x₂ < n → enum x₃ < n →
    ∀ u₁ u₂ u₃ : ClosedD2,
    (x₁, u₁) ≠ (x₂, u₂) → (x₁, u₁) ≠ (x₃, u₃) → (x₂, u₂) ≠ (x₃, u₃) →
    (C x₁).disc.core u₁ = (C x₂).disc.core u₂ → (C x₁).disc.core u₁ ≠ (C x₃).disc.core u₃

set_option maxHeartbeats 2400000 in
/-- **Obstacle-Parametric Countable Locally-Finite Generic Transversality Sweep
(`extra05E_exists_generic_capFamily`)**:
Perturbs any locally-finite smooth cap family `C₀` (with pairwise-disjoint boundaries contained in
closed `Z_open`, and per-index closed core obstacles `Z_core x`) inside `{‖u‖ < r_col x}`
(`1/2 ≤ r_col x < 1`) into a globally self-transverse, mutually transverse, triple-point-free
family `Extra05EGenericCapFamily` whose self and cross hits all lie strictly inside `{‖u‖ < r_col x}`. -/
theorem extra05E_exists_generic_capFamily
    {Idx : Type} {K_obs : Set M}
    (b : Idx → FramedDiskBoundary M K_obs)
    (C₀ : ∀ x : Idx, SmoothCap4D (b x))
    (orient : SmoothOrientation4D M)
    (Z_open : Set M) (Z_core : Idx → Set M)
    (hZopen_cl : IsClosed Z_open)
    (hZcore_cl : ∀ x, IsClosed (Z_core x))
    (hBdy_sub_Zopen : ∀ x, Set.range (b x).map ⊆ Z_open)
    (hBdy_pw : Pairwise fun x y : Idx => Disjoint (Set.range (b x).map) (Set.range (b y).map))
    (hInit_lf : LocallyFinite fun x : Idx => Set.range (C₀ x).disc.framing)
    (hInit_open : ∀ x (u : ClosedD2), (u : Euc 2) ∈ OpenD2 → (C₀ x).disc.core u ∉ Z_open)
    (hInit_core : ∀ x, Disjoint (Set.range (C₀ x).disc.core) (Z_core x)) :
    Nonempty (Extra05EGenericCapFamily b C₀ orient Z_open Z_core) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hIdx_cnt : Countable Idx :=
    swarmW09B_countable_of_locallyFinite_nonempty hInit_lf fun x =>
      ⟨(C₀ x).disc.framing (⟨0, mem_closedBall_self zero_le_one⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩), ⟨_, rfl⟩⟩
  obtain ⟨enum, henum_inj⟩ := @Countable.exists_injective_nat Idx hIdx_cnt
  -- Helper: any self-hit or mutual hit of caps avoiding `Z_open` on `OpenD2` has both preimages in `OpenD2`
  have hSelf_lt1_of : ∀ (C : ∀ x : Idx, SmoothCap4D (b x)),
      (∀ x (u : ClosedD2), (u : Euc 2) ∈ OpenD2 → (C x).disc.core u ∉ Z_open) →
      ∀ x (u v : ClosedD2), u ≠ v → (C x).disc.core u = (C x).disc.core v →
        ‖(u : Euc 2)‖ < 1 ∧ ‖(v : Euc 2)‖ < 1 := by
    intro C hOpen x u v huv hEq
    have h1 : ‖u.1‖ < 1 := by
      by_contra hge
      have hu1 : ‖u.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hge)
      let au : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      have hbu := (C x).disc.agrees_boundary au
      by_cases hv1 : ‖v.1‖ = 1
      · let av : attachingRegion := ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩
        exact huv (congrArg (fun a : attachingRegion => a.1.1)
          ((b x).isEmbedding.injective (hbu.symm.trans (hEq.trans ((C x).disc.agrees_boundary av)))))
      · exact hOpen x v (mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp v.2) hv1))
          (hEq ▸ hbu ▸ hBdy_sub_Zopen x ⟨au, rfl⟩)
    have h2 : ‖v.1‖ < 1 := by
      by_contra hge
      have hv1 : ‖v.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp v.2) (not_lt.mp hge)
      let av : attachingRegion := ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩
      exact hOpen x u (mem_ball_zero_iff.mpr h1)
        (hEq.symm ▸ (C x).disc.agrees_boundary av ▸ hBdy_sub_Zopen x ⟨av, rfl⟩)
    exact ⟨h1, h2⟩
  have hPair_lt1_of : ∀ (C : ∀ x : Idx, SmoothCap4D (b x)),
      (∀ x (u : ClosedD2), (u : Euc 2) ∈ OpenD2 → (C x).disc.core u ∉ Z_open) →
      ∀ x y, x ≠ y → ∀ u v : ClosedD2, (C x).disc.core u = (C y).disc.core v →
        ‖(u : Euc 2)‖ < 1 ∧ ‖(v : Euc 2)‖ < 1 := by
    intro C hOpen x y hxy u v hEq
    have h1 : ‖u.1‖ < 1 := by
      by_contra hge
      have hu1 : ‖u.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hge)
      let au : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      have hbu := (C x).disc.agrees_boundary au
      by_cases hv1 : ‖v.1‖ = 1
      · let av : attachingRegion := ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩
        exact Set.disjoint_left.mp (hBdy_pw hxy) ⟨au, rfl⟩
          ⟨av, ((C y).disc.agrees_boundary av).symm.trans (hEq.symm.trans hbu)⟩
      · exact hOpen y v (mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp v.2) hv1))
          (hEq ▸ hbu ▸ hBdy_sub_Zopen x ⟨au, rfl⟩)
    have h2 : ‖v.1‖ < 1 := by
      by_contra hge
      have hv1 : ‖v.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp v.2) (not_lt.mp hge)
      let av : attachingRegion := ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩
      exact hOpen x u (mem_ball_zero_iff.mpr h1)
        (hEq.symm ▸ (C y).disc.agrees_boundary av ▸ hBdy_sub_Zopen y ⟨av, rfl⟩)
    exact ⟨h1, h2⟩
  -- Initial state `S₀` (`n = 0`)
  let S₀ : Extra05ESweepState b C₀ orient enum Z_open Z_core 0 := {
    C := C₀
    r_col := fun _ => 1 / 2
    hr_col := fun _ => ⟨le_rfl, by norm_num⟩
    sub := fun _ => Subset.rfl
    collar := fun _ _ _ => rfl
    open_disj := hInit_open
    core_disj := hInit_core
    self_tr := fun _ h => (Nat.not_lt_zero _ h).elim
    pair_tr := fun _ _ h => (Nat.not_lt_zero _ h).elim
    no_triple := fun _ _ _ h => (Nat.not_lt_zero _ h).elim }
  -- Inductive step `n → n + 1`
  have hStep : ∀ (n : ℕ) (S : Extra05ESweepState b C₀ orient enum Z_open Z_core n),
      ∃ S' : Extra05ESweepState b C₀ orient enum Z_open Z_core (n + 1),
        ∀ x : Idx, enum x ≠ n → S'.C x = S.C x ∧ S'.r_col x = S.r_col x := by
    intro n S
    by_cases hex : ∃ x₀ : Idx, enum x₀ = n
    swap
    · refine ⟨{
        C := S.C, r_col := S.r_col, hr_col := S.hr_col, sub := S.sub, collar := S.collar
        open_disj := S.open_disj, core_disj := S.core_disj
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
      (Set.range (C₀ y).disc.framing ∩ Set.range (C₀ x₀).disc.framing).Nonempty}
    have hNear_fin : NearPrev.Finite :=
      (extra05E_lf_finite_inter_compact hInit_lf
        (isCompact_range (C₀ x₀).disc.framing.continuous)).subset fun _ h => h.2
    let Np : ℕ := hNear_fin.toFinset.card
    let ePrev : Fin Np ≃ NearPrev :=
      (hNear_fin.toFinset.equivFin.symm).trans
        (Equiv.subtypeEquivRight fun _ => Set.Finite.mem_toFinset hNear_fin)
    let bPrev : Fin Np → FramedDiskBoundary M K_obs := fun i => b (ePrev i).1
    let EPrev : ∀ i : Fin Np, CInfFramedDisc (bPrev i) := fun i => (S.C (ePrev i).1).disc
    let ClosedAvoid : Set M := Z_open ∪ Z_core x₀
    have hCl_closed : IsClosed ClosedAvoid := hZopen_cl.union (hZcore_cl x₀)
    have hE_bdy_in_Cl : ∀ (i : Fin Np) (y : ClosedD2), ‖(y : Euc 2)‖ = 1 →
        (EPrev i).core y ∈ ClosedAvoid := by
      intro i y hy1
      let a : attachingRegion := ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hy1⟩
      exact Or.inl (hBdy_sub_Zopen (ePrev i).1 ⟨a, ((EPrev i).agrees_boundary a).symm⟩)
    have hSelf_lt1 := hSelf_lt1_of S.C S.open_disj x₀
    have hMut_lt1 : ∀ (i : Fin Np) (u v : ClosedD2), (S.C x₀).disc.core u = (EPrev i).core v →
        ‖(u : Euc 2)‖ < 1 := fun i u v hEq => by
      have hne_ix : x₀ ≠ (ePrev i).1 := fun h => by
        have := (ePrev i).2.1; rw [← h, hx₀] at this; exact lt_irrefl _ this
      exact (hPair_lt1_of S.C S.open_disj x₀ (ePrev i).1 hne_ix u v hEq).1
    obtain ⟨R_hit, hRhit_lo, hRhit_hi, hSelf_R, hMut_R⟩ :=
      extra05E_exists_hit_radius_lt_one (S.C x₀).disc (S.C x₀).bij_fderiv EPrev hSelf_lt1 hMut_lt1
    let R : ℝ := max R_hit (S.r_col x₀)
    have hR_ge_half : (1 / 2 : ℝ) ≤ R := hRhit_lo.trans (le_max_left _ _)
    have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num) hR_ge_half
    have hR_lt1 : R < 1 := max_lt hRhit_hi (S.hr_col x₀).2
    have hR_le1 : R ≤ 1 := hR_lt1.le
    -- Finite previous double-point set `Z_avoid`
    have hPrev_self_fin : ∀ y ∈ NearPrev,
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (S.C y).disc.core p.1 = (S.C y).disc.core p.2}.Finite :=
      fun y hy => (swarmV5M2_collar_stability_self orient (S.C y).disc (S.C y).bij_fderiv
        (hSelf_lt1_of S.C S.open_disj y) (S.self_tr y hy.1)).1
    have hPrev_pair_fin : ∀ y₁ ∈ NearPrev, ∀ y₂ ∈ NearPrev, y₁ ≠ y₂ →
        {p : ClosedD2 × ClosedD2 | (S.C y₁).disc.core p.1 = (S.C y₂).disc.core p.2}.Finite :=
      fun y₁ hy₁ y₂ hy₂ hne => (swarmV5M2_collar_stability_disc orient (S.C y₁).disc (S.C y₁).bij_fderiv
        (S.C y₂).disc (hPair_lt1_of S.C S.open_disj y₁ y₂ hne) (S.pair_tr y₁ y₂ hy₁.1 hy₂.1 hne)).1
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
      rcases hmem with h1 | h2
      · exact S.open_disj x₀ u (mem_ball_zero_iff.mpr (hu.trans hR_lt1)) h1
      · exact Set.disjoint_left.mp (S.core_disj x₀) ⟨u, rfl⟩ h2
    -- Step A: Self-transversality fixing `{R ≤ ‖p.1‖}`
    obtain ⟨ra, hra0, hralt, _, _, _, φa, hφa_cd, hφa_supp, hφa_bd, _, _,
        hDa_selfC, hDa_selfTr, hDa_cl, _⟩ :=
      swarmV5M2_disc_make_self_transverse_fixCompact orient (K_S := (∅ : Set M)) (mS := 0) Fin.elim0
        (S.C x₀).disc hR_pos hR_le1 isClosed_empty (fun j => j.elim0) (S.C x₀).bij_fderiv
        (fun u v huv hEq => ⟨(hSelf_R u v huv hEq).1.trans_le (le_max_left _ _),
          (hSelf_R u v huv hEq).2.trans_le (le_max_left _ _), id, id⟩)
        hCl_closed hCl_avoid0 (fun j => j.elim0) zero_lt_one
    let Da := collarShearDisc (S.C x₀).disc hra0 hralt hR_le1 φa hφa_cd hφa_supp hφa_bd (S.C x₀).bij_fderiv
    have hDa_sub : Set.range Da.framing ⊆ Set.range (C₀ x₀).disc.framing :=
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
      swarmV5M2_disc_make_transverse_fixCompact orient (K_S := (∅ : Set M)) (mS := 0) Fin.elim0
        EPrev hZ_fin Da hR_pos hR_le1 isClosed_empty (fun j => j.elim0) hDa_bij
        hDa_selfC hDa_EC hDa_ZC hCl_closed hDa_cl hE_bdy_in_Cl hDa_selfTr (fun j => j.elim0) zero_lt_one
    let Db := collarShearDisc Da hrb0 hrblt hR_le1 φb hφb_cd hφb_supp hφb_bd hDa_bij
    have hDb_sub : Set.range Db.framing ⊆ Set.range (C₀ x₀).disc.framing :=
      (collarShearDisc_range_subset _ _ _ _ _ _ _ _ _).trans hDa_sub
    have hDb_col : ∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → Db.framing p = (S.C x₀).disc.framing p :=
      fun p hp => (collarShearDisc_framing_eq_of_norm_ge _ _ _ _ _ _ _ _ _ hp).trans (hDa_col p hp)
    have hDb_bij := collarShearDisc_bijective_fderiv Da hrb0 hrblt hR_le1 φb hφb_cd hφb_supp hφb_bd hDa_bij
    have hDb_selfTr : ∀ u v : ClosedD2, u ≠ v → Db.core u = Db.core v →
        manifoldTransverseSign4D orient (discCoreMap4D Db) (discCoreMap4D Db) u.1 v.1 ≠ 0 := by
      intro u v huv hEq
      let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Db.core p.1 = Db.core p.2} := ⟨(u, v), huv, hEq⟩
      have h := heb_self (eb_self.symm q); rw [Equiv.apply_symm_apply] at h
      rw [h]; exact hDa_selfTr _ _ (eb_self.symm q).2.1 (eb_self.symm q).2.2
    -- Step C: Eliminate self-triple points & self-double points landing on `EPrev`
    obtain ⟨Dc, _, _, _, _, _, hDc_sub_b, hDc_col_b, hDc_bij, _, _, hDc_cl, hDc_Z,
        ⟨ec_self, hec_self⟩, _, hEc_stab, hDc_no3, _, hDc_noE⟩ :=
      swarmV5M2_disc_eliminate_bad_self_dp_fixCompact orient (K_S := (∅ : Set M)) (mS := 0) Fin.elim0
        EPrev hZ_fin Db hR_pos hR_le1 isClosed_empty (fun j => j.elim0) hDb_bij
        hDb_selfC hDb_EC hCl_closed hDb_cl hE_bdy_in_Cl hDb_Z hDb_selfTr (fun j => j.elim0) hDb_Etr
    have hDc_sub : Set.range Dc.framing ⊆ Set.range (C₀ x₀).disc.framing :=
      hDc_sub_b.trans hDb_sub
    have hDc_col : ∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → Dc.framing p = (S.C x₀).disc.framing p :=
      fun p hp => (hDc_col_b p hp).trans (hDb_col p hp)
    have hDc_selfTr : ∀ u v : ClosedD2, u ≠ v → Dc.core u = Dc.core v →
        manifoldTransverseSign4D orient (discCoreMap4D Dc) (discCoreMap4D Dc) u.1 v.1 ≠ 0 := by
      intro u v huv hEq
      let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Dc.core p.1 = Dc.core p.2} := ⟨(u, v), huv, hEq⟩
      have h := hec_self (ec_self.symm q); rw [Equiv.apply_symm_apply] at h
      rw [h]; exact hDb_selfTr _ _ (ec_self.symm q).2.1 (ec_self.symm q).2.2
    have hDc_Etr : ∀ (i : Fin Np) (u v : ClosedD2), Dc.core u = (EPrev i).core v →
        manifoldTransverseSign4D orient (discCoreMap4D Dc) (discCoreMap4D (EPrev i)) u.1 v.1 ≠ 0 := by
      intro i u v hEq
      obtain ⟨ec_E, hec_E⟩ := hEc_stab i
      let q : {p : ClosedD2 × ClosedD2 | Dc.core p.1 = (EPrev i).core p.2} := ⟨(u, v), hEq⟩
      have h := hec_E (ec_E.symm q); rw [Equiv.apply_symm_apply] at h
      rw [h]; exact hDb_Etr i _ _ (ec_E.symm q).2
    -- Upgrade `Dc` to `SmoothCap4D` preserving `.core` and `discCoreMap4D` identically
    have hDc_core_bdy : ∀ u : ClosedD2, ‖(u : Euc 2)‖ < 1 → Dc.core u ∉ Set.range (b x₀).map := by
      intro u hu hb
      by_cases hlt : ‖(u : Euc 2)‖ < R
      · exact hDc_cl u hlt id (Or.inl (hBdy_sub_Zopen x₀ hb))
      · have h1 : Dc.core u = (S.C x₀).disc.core u :=
          hDc_col (u, ⟨0, mem_closedBall_self zero_le_one⟩) (le_of_not_gt hlt)
        rw [h1] at hb
        exact S.open_disj x₀ u (mem_ball_zero_iff.mpr hu) (hBdy_sub_Zopen x₀ hb)
    obtain ⟨C_new, hCn_core, hCn_map, hCn_sub_c, _, hCn_col_c⟩ :=
      extra05E_mkSmoothCap_of_collar (S.C x₀) Dc hDc_bij hR_pos hR_lt1 hDc_col hDc_core_bdy
    have hCn_sub : Set.range C_new.disc.framing ⊆ Set.range (C₀ x₀).disc.framing :=
      hCn_sub_c.trans hDc_sub
    have hCn_col : ∀ p : StandardHandle, (1 + R) / 2 ≤ ‖(p.1 : Euc 2)‖ →
        C_new.disc.framing p = (C₀ x₀).disc.framing p := fun p hp =>
      (hCn_col_c p hp).trans (S.collar x₀ p ((le_max_right R_hit (S.r_col x₀)).trans (by linarith)))
    have hCn_open : ∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 → C_new.disc.core u ∉ Z_open := by
      intro u hu; rw [hCn_core]
      by_cases hlt : ‖(u : Euc 2)‖ < R
      · exact fun h => hDc_cl u hlt id (Or.inl h)
      · rw [show Dc.core u = (S.C x₀).disc.core u from
          hDc_col (u, ⟨0, mem_closedBall_self zero_le_one⟩) (le_of_not_gt hlt)]
        exact S.open_disj x₀ u hu
    have hCn_core_disj : Disjoint (Set.range C_new.disc.core) (Z_core x₀) := by
      rw [hCn_core, Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hmem
      by_cases hlt : ‖(u : Euc 2)‖ < R
      · exact hDc_cl u hlt id (Or.inr hmem)
      · rw [show Dc.core u = (S.C x₀).disc.core u from
          hDc_col (u, ⟨0, mem_closedBall_self zero_le_one⟩) (le_of_not_gt hlt)] at hmem
        exact Set.disjoint_left.mp (S.core_disj x₀) ⟨u, rfl⟩ hmem
    -- Update ONLY index `x₀`
    let C' : ∀ x : Idx, SmoothCap4D (b x) := fun x => if h : x = x₀ then h ▸ C_new else S.C x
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
      have hval : (ePrev (ePrev.symm ⟨y, hy⟩)).1 = y := congrArg Subtype.val (ePrev.apply_symm_apply ⟨y, hy⟩)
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
      open_disj := fun x => by
        by_cases h : x = x₀
        · subst h; rw [hC'_eq]; exact hCn_open
        · rw [hC'_ne h]; exact S.open_disj x
      core_disj := fun x => by
        by_cases h : x = x₀
        · subst h; rw [hC'_eq]; exact hCn_core_disj
        · rw [hC'_ne h]; exact S.core_disj x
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
            have hsym := manifoldTransverseSign4D_swap orient hEq_map
            rw [h0] at hsym; exact htr hsym
          · rw [hC'_ne hx0, hC'_ne hy0] at hEq ⊢
            exact S.pair_tr x y
              (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hx) fun he => hx0 (henum_inj (he.trans hx₀.symm)))
              (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hy) fun he => hy0 (henum_inj (he.trans hx₀.symm)))
              hxy u v hEq
      no_triple := fun x₁ x₂ x₃ h1 h2 h3 u₁ u₂ u₃ h12 h13 h23 hEq12 hEq13 => by
        have hlt_of_ne : ∀ {x}, enum x < n + 1 → x ≠ x₀ → enum x < n := fun {x} hx hne =>
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hx) fun he => hne (henum_inj (he.trans hx₀.symm))
        by_cases e1 : x₁ = x₀ <;> by_cases e2 : x₂ = x₀ <;> by_cases e3 : x₃ = x₀
        · subst e1; subst e2; subst e3
          simp only [hC'_eq, hCn_core] at hEq12 hEq13
          exact hDc_no3 u₁ u₂ u₃ (fun h => h12 (by rw [h])) (fun h => h13 (by rw [h]))
            (fun h => h23 (by rw [h])) hEq12 hEq13
        · subst e1; subst e2
          simp only [hC'_eq, hC'_ne e3, hCn_core] at hEq12 hEq13
          have hN3 : x₃ ∈ NearPrev := hNear_of_hit (hlt_of_ne h3 e3) hEq13
          exact hDc_noE (ePrev.symm ⟨x₃, hN3⟩) u₁ u₂ u₃ (fun h => h12 (by rw [h])) hEq12
            (by rw [(hEPrev_val hN3).1]; exact hEq13)
        · subst e1; subst e3
          simp only [hC'_eq, hC'_ne e2, hCn_core] at hEq12 hEq13
          have hN2 : x₂ ∈ NearPrev := hNear_of_hit (hlt_of_ne h2 e2) hEq12
          exact hDc_noE (ePrev.symm ⟨x₂, hN2⟩) u₁ u₃ u₂ (fun h => h13 (by rw [h])) hEq13
            (by rw [(hEPrev_val hN2).1]; exact hEq12)
        · subst e1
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
        · subst e2; subst e3
          simp only [hC'_eq, hC'_ne e1, hCn_core] at hEq12 hEq13
          have hN1 : x₁ ∈ NearPrev := hNear_of_hit (hlt_of_ne h1 e1) hEq12.symm
          exact hDc_noE (ePrev.symm ⟨x₁, hN1⟩) u₂ u₃ u₁ (fun h => h23 (by rw [h]))
            (hEq12.symm.trans hEq13) (by rw [(hEPrev_val hN1).1]; exact hEq12.symm)
        · subst e2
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
        · subst e3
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
        · simp only [hC'_ne e1, hC'_ne e2, hC'_ne e3] at hEq12 hEq13
          exact S.no_triple x₁ x₂ x₃ (hlt_of_ne h1 e1) (hlt_of_ne h2 e2) (hlt_of_ne h3 e3)
            u₁ u₂ u₃ h12 h13 h23 hEq12 hEq13 },
      fun x hne => by
        have hxne : x ≠ x₀ := fun h => hne (h ▸ hx₀)
        exact ⟨hC'_ne hxne, by simp [r_col', hxne]⟩⟩
  -- Build the sequence `seq : ∀ n, Extra05ESweepState ... n` by recursion on `n`
  let seq : ∀ n : ℕ, Extra05ESweepState b C₀ orient enum Z_open Z_core n :=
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
  let C_lim : ∀ x : Idx, SmoothCap4D (b x) := fun x => (seq (enum x + 1)).C x
  let r_lim : Idx → ℝ := fun x => (seq (enum x + 1)).r_col x
  have hClim_at : ∀ {n : ℕ} (x : Idx), enum x < n →
      (seq n).C x = C_lim x ∧ (seq n).r_col x = r_lim x := fun {n} x hxn =>
    hSeq_stable (enum x + 1) n x (Nat.lt_succ_self _) hxn
  have hLim_open : ∀ x (u : ClosedD2), (u : Euc 2) ∈ OpenD2 → (C_lim x).disc.core u ∉ Z_open :=
    fun x => (seq (enum x + 1)).open_disj x
  have hLim_sub : ∀ x, Set.range (C_lim x).disc.framing ⊆ Set.range (C₀ x).disc.framing :=
    fun x => (seq (enum x + 1)).sub x
  have hLim_lf : LocallyFinite fun x : Idx => Set.range (C_lim x).disc.framing :=
    hInit_lf.subset hLim_sub
  have hLim_self_tr : ∀ x (u v : ClosedD2), u ≠ v → (C_lim x).disc.core u = (C_lim x).disc.core v →
      manifoldTransverseSign4D orient (discCoreMap4D (C_lim x).disc) (discCoreMap4D (C_lim x).disc) u.1 v.1 ≠ 0 :=
    fun x => (seq (enum x + 1)).self_tr x (Nat.lt_succ_self _)
  have hLim_pair_tr : ∀ x y, x ≠ y → ∀ u v : ClosedD2, (C_lim x).disc.core u = (C_lim y).disc.core v →
      manifoldTransverseSign4D orient (discCoreMap4D (C_lim x).disc) (discCoreMap4D (C_lim y).disc) u.1 v.1 ≠ 0 := by
    intro x y hxy u v hEq
    let N := max (enum x) (enum y) + 1
    have hxN : enum x < N := Nat.lt_succ_of_le (le_max_left _ _)
    have hyN : enum y < N := Nat.lt_succ_of_le (le_max_right _ _)
    have hcx := (hClim_at x hxN).1
    have hcy := (hClim_at y hyN).1
    rw [← hcx, ← hcy] at hEq ⊢
    exact (seq N).pair_tr x y hxN hyN hxy u v hEq
  have hLim_no_triple : ∀ x₁ x₂ x₃ (u₁ u₂ u₃ : ClosedD2),
      (x₁, u₁) ≠ (x₂, u₂) → (x₁, u₁) ≠ (x₃, u₃) → (x₂, u₂) ≠ (x₃, u₃) →
      (C_lim x₁).disc.core u₁ = (C_lim x₂).disc.core u₂ →
      (C_lim x₁).disc.core u₁ ≠ (C_lim x₃).disc.core u₃ := by
    intro x₁ x₂ x₃ u₁ u₂ u₃ h12 h13 h23 hEq12
    let N := max (max (enum x₁) (enum x₂)) (enum x₃) + 1
    have h1N : enum x₁ < N := Nat.lt_succ_of_le ((le_max_left _ _).trans (le_max_left _ _))
    have h2N : enum x₂ < N := Nat.lt_succ_of_le ((le_max_right _ _).trans (le_max_left _ _))
    have h3N : enum x₃ < N := Nat.lt_succ_of_le (le_max_right _ _)
    rw [← (hClim_at x₁ h1N).1, ← (hClim_at x₂ h2N).1] at hEq12
    rw [← (hClim_at x₁ h1N).1, ← (hClim_at x₃ h3N).1]
    exact (seq N).no_triple x₁ x₂ x₃ h1N h2N h3N u₁ u₂ u₃ h12 h13 h23 hEq12
  have hLim_self_fin : ∀ x,
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (C_lim x).disc.core p.1 = (C_lim x).disc.core p.2}.Finite :=
    fun x => (swarmV5M2_collar_stability_self orient (C_lim x).disc (C_lim x).bij_fderiv
      (hSelf_lt1_of C_lim hLim_open x) (hLim_self_tr x)).1
  have hLim_pair_fin : ∀ x y, x ≠ y →
      {p : ClosedD2 × ClosedD2 | (C_lim x).disc.core p.1 = (C_lim y).disc.core p.2}.Finite :=
    fun x y hxy => (swarmV5M2_collar_stability_disc orient (C_lim x).disc (C_lim x).bij_fderiv
      (C_lim y).disc (hPair_lt1_of C_lim hLim_open x y hxy) (hLim_pair_tr x y hxy)).1
  -- Post-sweep collar tightening: raise `r_col x` to `r_final x ∈ [r_lim x, 1)` strictly above ALL
  -- self-hit and cross-hit preimage norms on `C_lim x`!
  have hR_final_ex (x : Idx) : ∃ r_f : ℝ, r_lim x ≤ r_f ∧ r_f < 1 ∧
      (∀ u v : ClosedD2, u ≠ v → (C_lim x).disc.core u = (C_lim x).disc.core v →
        ‖(u : Euc 2)‖ < r_f ∧ ‖(v : Euc 2)‖ < r_f) ∧
      (∀ y : Idx, x ≠ y → ∀ u v : ClosedD2, (C_lim x).disc.core u = (C_lim y).disc.core v →
        ‖(u : Euc 2)‖ < r_f) := by
    let NearAll : Set Idx := {y : Idx | x ≠ y ∧
      (Set.range (C_lim y).disc.framing ∩ Set.range (C_lim x).disc.framing).Nonempty}
    have hNearAll_fin : NearAll.Finite :=
      (extra05E_lf_finite_inter_compact hLim_lf
        (isCompact_range (C_lim x).disc.framing.continuous)).subset fun _ h => h.2
    let mA : ℕ := hNearAll_fin.toFinset.card
    let eA : Fin mA ≃ NearAll :=
      (hNearAll_fin.toFinset.equivFin.symm).trans
        (Equiv.subtypeEquivRight fun _ => Set.Finite.mem_toFinset hNearAll_fin)
    let EA : ∀ j : Fin mA, CInfFramedDisc (b (eA j).1) := fun j => (C_lim (eA j).1).disc
    obtain ⟨R_all, _, hRall_lt1, hRall_self, hRall_mut⟩ :=
      extra05E_exists_hit_radius_lt_one (C_lim x).disc (C_lim x).bij_fderiv EA
        (hSelf_lt1_of C_lim hLim_open x)
        (fun j u v hEq => (hPair_lt1_of C_lim hLim_open x (eA j).1 (eA j).2.1 u v hEq).1)
    let r_f : ℝ := max (r_lim x) R_all
    refine ⟨r_f, le_max_left _ _, max_lt ((seq (enum x + 1)).hr_col x).2 hRall_lt1,
      fun u v huv hEq => ⟨(hRall_self u v huv hEq).1.trans_le (le_max_right _ _),
        (hRall_self u v huv hEq).2.trans_le (le_max_right _ _)⟩,
      fun y hxy u v hEq => ?_⟩
    have hyN : y ∈ NearAll :=
      ⟨hxy, (C_lim x).disc.core u,
        (C_lim y).disc.range_core_subset ⟨v, hEq.symm⟩,
        (C_lim x).disc.range_core_subset ⟨u, rfl⟩⟩
    have hval : (eA (eA.symm ⟨y, hyN⟩)).1 = y := congrArg Subtype.val (eA.apply_symm_apply ⟨y, hyN⟩)
    have hCore_eq : (EA (eA.symm ⟨y, hyN⟩)).core = (C_lim y).disc.core := by
      change (C_lim (eA (eA.symm ⟨y, hyN⟩)).1).disc.core = (C_lim y).disc.core
      rw [hval]
    exact (hRall_mut (eA.symm ⟨y, hyN⟩) u v (by rw [hCore_eq]; exact hEq)).trans_le (le_max_right _ _)
  choose r_f hrf_ge hrf_lt1 hrf_self hrf_pair using hR_final_ex
  exact ⟨{
    C := C_lim
    r_col := r_f
    hr_col := fun x => ⟨((seq (enum x + 1)).hr_col x).1.trans (hrf_ge x), hrf_lt1 x⟩
    sub := hLim_sub
    collar := fun x p hp => (seq (enum x + 1)).collar x p ((hrf_ge x).trans hp)
    open_disj := hLim_open
    core_disj := fun x => (seq (enum x + 1)).core_disj x
    self_tr := hLim_self_tr
    pair_tr := hLim_pair_tr
    no_triple := hLim_no_triple
    self_fin := hLim_self_fin
    pair_fin := hLim_pair_fin
    hit_lt_rcol_self := hrf_self
    hit_lt_rcol_pair := fun x y hxy u v hEq =>
      ⟨hrf_pair x y hxy u v hEq, hrf_pair y x hxy.symm v u hEq.symm⟩
    lf := hLim_lf
    enum := enum
    enum_inj := henum_inj }⟩

end GenericCapFamilySweep

/-! ## Section 3: Canonical Puncture Selection via Total Lexicographic Order -/

section PunctureSelection

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Canonical strict total order on `Idx × ClosedD2` induced by `enum : Idx → ℕ` and
lexicographic coordinates `(u.1 0, u.1 1)` on `Euc 2`. -/
def extra05E_hitLt {Idx : Type} (enum : Idx → ℕ) (a b : Idx × ClosedD2) : Prop :=
  enum a.1 < enum b.1 ∨
    (enum a.1 = enum b.1 ∧
      ((a.2 : Euc 2) 0 < (b.2 : Euc 2) 0 ∨
        ((a.2 : Euc 2) 0 = (b.2 : Euc 2) 0 ∧ (a.2 : Euc 2) 1 < (b.2 : Euc 2) 1)))

lemma extra05E_hitLt_asymm {Idx : Type} {enum : Idx → ℕ} {a b : Idx × ClosedD2}
    (h1 : extra05E_hitLt enum a b) (h2 : extra05E_hitLt enum b a) : False := by
  rcases h1 with h1 | ⟨he1, h10 | ⟨he10, h11⟩⟩ <;>
  rcases h2 with h2 | ⟨he2, h20 | ⟨he20, h21⟩⟩ <;>
  first | omega | linarith

lemma extra05E_hitLt_trichotomy {Idx : Type} {enum : Idx → ℕ} (henum : Function.Injective enum)
    {a b : Idx × ClosedD2} (hne : a ≠ b) :
    extra05E_hitLt enum a b ∨ extra05E_hitLt enum b a := by
  rcases lt_trichotomy (enum a.1) (enum b.1) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy ((a.2 : Euc 2) 0) ((b.2 : Euc 2) 0) with h0lt | h0eq | h0gt
    · exact Or.inl (Or.inr ⟨heq, Or.inl h0lt⟩)
    · rcases lt_trichotomy ((a.2 : Euc 2) 1) ((b.2 : Euc 2) 1) with h1lt | h1eq | h1gt
      · exact Or.inl (Or.inr ⟨heq, Or.inr ⟨h0eq, h1lt⟩⟩)
      · exfalso; apply hne
        refine Prod.ext (henum heq) (Subtype.ext ?_)
        ext i; fin_cases i <;> assumption
      · exact Or.inr (Or.inr ⟨heq.symm, Or.inr ⟨h0eq.symm, h1gt⟩⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, Or.inl h0gt⟩)
  · exact Or.inr (Or.inl hgt)

/-- Canonical puncture selection on a generic cap family `G`: for every cap `x`, a finite set
`P x ⊂ {‖u‖ < G.r_col x}` containing exactly one side of every self-DP and cross-DP, together
with its unique unpunctured transverse partner `(y_u, v_u)`. -/
structure Extra05EPunctureSelection
    {Idx : Type} {K_obs : Set M}
    {b : Idx → FramedDiskBoundary M K_obs}
    {C₀ : ∀ x : Idx, SmoothCap4D (b x)}
    {orient : SmoothOrientation4D M}
    {Z_open : Set M} {Z_core : Idx → Set M}
    (G : Extra05EGenericCapFamily b C₀ orient Z_open Z_core) where
  P : Idx → Finset ClosedD2
  P_lt_rcol : ∀ x, ∀ u ∈ P x, ‖(u : Euc 2)‖ < G.r_col x
  partner : ∀ (x : Idx), P x → Idx × ClosedD2
  partner_hit : ∀ x (u : P x),
    (G.C x).disc.core u.1 = (G.C (partner x u).1).disc.core (partner x u).2
  partner_ne : ∀ x (u : P x), (x, u.1) ≠ partner x u
  partner_not_P : ∀ x (u : P x), (partner x u).2 ∉ P (partner x u).1
  partner_lt_rcol : ∀ x (u : P x), ‖((partner x u).2 : Euc 2)‖ < G.r_col (partner x u).1
  partner_transv : ∀ x (u : P x),
    manifoldTransverseSign4D orient
      (discCoreMap4D (G.C x).disc) (discCoreMap4D (G.C (partner x u).1).disc)
      u.1.1 (partner x u).2.1 ≠ 0
  partner_unique : ∀ x (u : P x) (z : Idx) (w : ClosedD2),
    (G.C (partner x u).1).disc.core (partner x u).2 = (G.C z).disc.core w →
      (z, w) = (x, u.1) ∨ (z, w) = partner x u
  self_inj_off_P : ∀ x (u v : ClosedD2), u ∉ P x → v ∉ P x → u ≠ v →
    (G.C x).disc.core u ≠ (G.C x).disc.core v
  pair_disj_off_P : ∀ x y, x ≠ y → ∀ (u v : ClosedD2), u ∉ P x → v ∉ P y →
    (G.C x).disc.core u ≠ (G.C y).disc.core v
  partner_set_fin : ∀ y : Idx,
    {v : ClosedD2 | ∃ (x : Idx) (u : P x), partner x u = (y, v)}.Finite

omit [SecondCountableTopology M] in
/-- **Canonical Puncture Selection (`extra05E_select_punctures_of_generic`)**:
Every generic cap family `G` admits a canonical finite puncture selection `P x ⊂ {‖u‖ < G.r_col x}`
making all punctured cores globally embedded and pairwise disjoint, with every puncture paired to
a unique unpunctured transverse partner `(y_u, v_u)`. -/
theorem extra05E_select_punctures_of_generic
    {Idx : Type} {K_obs : Set M}
    {b : Idx → FramedDiskBoundary M K_obs}
    {C₀ : ∀ x : Idx, SmoothCap4D (b x)}
    {orient : SmoothOrientation4D M}
    {Z_open : Set M} {Z_core : Idx → Set M}
    (G : Extra05EGenericCapFamily b C₀ orient Z_open Z_core) :
    Nonempty (Extra05EPunctureSelection G) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let Pset (x : Idx) : Set ClosedD2 :=
    {u : ClosedD2 | ∃ (y : Idx) (v : ClosedD2),
      extra05E_hitLt G.enum (y, v) (x, u) ∧ (G.C x).disc.core u = (G.C y).disc.core v}
  have hNear_fin (x : Idx) :
      {y : Idx | (Set.range (G.C y).disc.framing ∩ Set.range (G.C x).disc.framing).Nonempty}.Finite :=
    extra05E_lf_finite_inter_compact G.lf (isCompact_range (G.C x).disc.framing.continuous)
  have hPset_fin (x : Idx) : (Pset x).Finite := by
    let Near := {y : Idx | (Set.range (G.C y).disc.framing ∩ Set.range (G.C x).disc.framing).Nonempty}
    have hSub : Pset x ⊆
        (Prod.fst '' {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (G.C x).disc.core p.1 = (G.C x).disc.core p.2}) ∪
        (⋃ y ∈ Near, if x = y then (∅ : Set ClosedD2) else
          Prod.fst '' {p : ClosedD2 × ClosedD2 | (G.C x).disc.core p.1 = (G.C y).disc.core p.2}) := by
      rintro u ⟨y, v, hlt, hEq⟩
      by_cases hxy : x = y
      · subst hxy
        have huv : u ≠ v := fun h => by
          subst h; exact extra05E_hitLt_asymm hlt hlt
        exact Or.inl ⟨(u, v), ⟨huv, hEq⟩, rfl⟩
      · have hyN : y ∈ Near :=
          ⟨(G.C x).disc.core u,
            (G.C y).disc.range_core_subset ⟨v, hEq.symm⟩,
            (G.C x).disc.range_core_subset ⟨u, rfl⟩⟩
        refine Or.inr (mem_iUnion₂.mpr ⟨y, hyN, ?_⟩)
        simp only [hxy, ↓reduceIte]
        exact ⟨(u, v), hEq, rfl⟩
    refine ((G.self_fin x).image Prod.fst |>.union ((hNear_fin x).biUnion fun y _ => ?_)).subset hSub
    split_ifs with hxy
    · exact Set.finite_empty
    · exact (G.pair_fin x y hxy).image Prod.fst
  let P (x : Idx) : Finset ClosedD2 := (hPset_fin x).toFinset
  have hmemP {x : Idx} {u : ClosedD2} : u ∈ P x ↔ u ∈ Pset x := Set.Finite.mem_toFinset (hPset_fin x)
  have hP_ex (x : Idx) (u : P x) :
      ∃ q : Idx × ClosedD2, extra05E_hitLt G.enum q (x, u.1) ∧ (G.C x).disc.core u.1 = (G.C q.1).disc.core q.2 := by
    obtain ⟨y, v, hlt, hEq⟩ := hmemP.mp u.2
    exact ⟨(y, v), hlt, hEq⟩
  let partner (x : Idx) (u : P x) : Idx × ClosedD2 := (hP_ex x u).choose
  have hpart_lt (x : Idx) (u : P x) : extra05E_hitLt G.enum (partner x u) (x, u.1) :=
    (hP_ex x u).choose_spec.1
  have hpart_hit (x : Idx) (u : P x) :
      (G.C x).disc.core u.1 = (G.C (partner x u).1).disc.core (partner x u).2 :=
    (hP_ex x u).choose_spec.2
  have hpart_ne (x : Idx) (u : P x) : (x, u.1) ≠ partner x u := fun h => by
    have hlt := hpart_lt x u; rw [← h] at hlt; exact extra05E_hitLt_asymm hlt hlt
  have hpart_unique (x : Idx) (u : P x) (z : Idx) (w : ClosedD2)
      (hEq : (G.C (partner x u).1).disc.core (partner x u).2 = (G.C z).disc.core w) :
      (z, w) = (x, u.1) ∨ (z, w) = partner x u := by
    by_contra h
    push Not at h
    exact G.no_triple x (partner x u).1 z u.1 (partner x u).2 w
      (hpart_ne x u) (Ne.symm h.1) (Ne.symm h.2) (hpart_hit x u) ((hpart_hit x u).trans hEq)
  refine ⟨{
    P := P
    P_lt_rcol := fun x u hu => by
      obtain ⟨y, v, hlt, hEq⟩ := hmemP.mp hu
      by_cases hxy : x = y
      · subst hxy
        have huv : u ≠ v := fun h => by subst h; exact extra05E_hitLt_asymm hlt hlt
        exact (G.hit_lt_rcol_self x u v huv hEq).1
      · exact (G.hit_lt_rcol_pair x y hxy u v hEq).1
    partner := partner
    partner_hit := hpart_hit
    partner_ne := hpart_ne
    partner_not_P := fun x u hmem => by
      obtain ⟨z, w, hlt_zw, hEq_zw⟩ := hmemP.mp hmem
      rcases hpart_unique x u z w hEq_zw with hzx | hzp
      · rw [hzx] at hlt_zw
        exact extra05E_hitLt_asymm hlt_zw (hpart_lt x u)
      · rw [hzp] at hlt_zw
        exact extra05E_hitLt_asymm hlt_zw hlt_zw
    partner_lt_rcol := fun x u => by
      by_cases hxy : x = (partner x u).1
      · have huv : u.1 ≠ (partner x u).2 := fun h => hpart_ne x u (Prod.ext hxy h)
        have hEq : (G.C x).disc.core u.1 = (G.C x).disc.core (partner x u).2 := by
          have := hpart_hit x u; rwa [← hxy] at this
        simpa [← hxy] using (G.hit_lt_rcol_self x u.1 (partner x u).2 huv hEq).2
      · exact (G.hit_lt_rcol_pair x (partner x u).1 hxy u.1 (partner x u).2 (hpart_hit x u)).2
    partner_transv := fun x u => by
      by_cases hxy : x = (partner x u).1
      · have huv : u.1 ≠ (partner x u).2 := fun h => hpart_ne x u (Prod.ext hxy h)
        have hEq : (G.C x).disc.core u.1 = (G.C x).disc.core (partner x u).2 := by
          have := hpart_hit x u; rwa [← hxy] at this
        have htr := G.self_tr x u.1 (partner x u).2 huv hEq
        have hmap : discCoreMap4D (G.C (partner x u).1).disc = discCoreMap4D (G.C x).disc := by
          rw [← hxy]
        rwa [hmap]
      · exact G.pair_tr x (partner x u).1 hxy u.1 (partner x u).2 (hpart_hit x u)
    partner_unique := hpart_unique
    self_inj_off_P := fun x u v hu hv huv hEq => by
      rcases extra05E_hitLt_trichotomy G.enum_inj (show (x, u) ≠ (x, v) from fun h => huv (congrArg Prod.snd h)) with hlt | hlt
      · exact hv (hmemP.mpr ⟨x, u, hlt, hEq.symm⟩)
      · exact hu (hmemP.mpr ⟨x, v, hlt, hEq⟩)
    pair_disj_off_P := fun x y hxy u v hu hv hEq => by
      rcases extra05E_hitLt_trichotomy G.enum_inj (show (x, u) ≠ (y, v) from fun h => hxy (congrArg Prod.fst h)) with hlt | hlt
      · exact hv (hmemP.mpr ⟨x, u, hlt, hEq.symm⟩)
      · exact hu (hmemP.mpr ⟨y, v, hlt, hEq⟩)
    partner_set_fin := fun y => by
      let Near := {x : Idx | (Set.range (G.C x).disc.framing ∩ Set.range (G.C y).disc.framing).Nonempty}
      have hSub : {v : ClosedD2 | ∃ (x : Idx) (u : P x), partner x u = (y, v)} ⊆
          (Prod.snd '' {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (G.C y).disc.core p.1 = (G.C y).disc.core p.2}) ∪
          (⋃ x ∈ Near, if x = y then (∅ : Set ClosedD2) else
            Prod.snd '' {p : ClosedD2 × ClosedD2 | (G.C x).disc.core p.1 = (G.C y).disc.core p.2}) := by
        rintro v ⟨x, u, hpu⟩
        have hEq : (G.C x).disc.core u.1 = (G.C y).disc.core v := by
          have := hpart_hit x u; rwa [hpu] at this
        by_cases hxy : x = y
        · subst hxy
          have huv : u.1 ≠ v := fun h => hpart_ne x u (by rw [hpu, h])
          exact Or.inl ⟨(u.1, v), ⟨huv, hEq⟩, rfl⟩
        · have hxN : x ∈ Near :=
            ⟨(G.C y).disc.core v,
              (G.C x).disc.range_core_subset ⟨u.1, hEq⟩,
              (G.C y).disc.range_core_subset ⟨v, rfl⟩⟩
          refine Or.inr (mem_iUnion₂.mpr ⟨x, hxN, ?_⟩)
          simp only [hxy, ↓reduceIte]
          exact ⟨(u.1, v), hEq, rfl⟩
      refine ((G.self_fin y).image Prod.snd |>.union ((hNear_fin y).biUnion fun x _ => ?_)).subset hSub
      split_ifs with hxy
      · exact Set.finite_empty
      · exact (G.pair_fin x y hxy).image Prod.snd }⟩

end PunctureSelection

#print axioms Poincare4DModern.Core.extra05E_stage1_parTorus_alpha_ne
#print axioms Poincare4DModern.Core.extra05E_parSubCap_disjoint_collar_of_ne_offset
#print axioms Poincare4DModern.Core.extra05E_parSubCap_inj_collar
#print axioms Poincare4DModern.Core.extra05E_mkSmoothCap_of_collar
#print axioms Poincare4DModern.Core.extra05E_exists_generic_capFamily
#print axioms Poincare4DModern.Core.extra05E_select_punctures_of_generic

end Poincare4DModern.Core
