import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_03B2_Round1StepBFamily4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_04A2_Round1BaseAndTorusCaps4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03D1B_C0CloseShellResmooth4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` Step C — Module 04B1: Parametric Two-Pass Round-1 Stage-1 Clearing Driver
(`BKKPR15_16Stage4_SwarmP1AF3_S24C_04B1_Round1StepCPushDown4D`)

Executes the full two-pass Round-1 Step-C clearing loop on every Whitney disc pair `i : B.Idx`
of `B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0` inside the `(9/20) * R_W` shell
(`R_W := extra05_r1SlabClearRadius η_fill = r1Whit / 12`), parameterized by any closed
`K_par ⊆ s24cParTorusShellUnion Qv` (instantiated with both `K_par = ∅` and
`K_par = s24cParTorusShellUnion Qv` in `S24C_06*`):

1. **`S24CStepCClearedFillsGen` / `S24CStepCClearedFills`**: free-radius Step-C → Step-D handoff
   exporting `f_core i` matching `B.Φ_col i` on `parabLensBdry2D`, globally disjoint from
   `s24cStage1Obs Qv hLift S1 K_par` (`v0Stage4Obs ∪ crescentUnion ∪ K_par ∪ ⋃ l, S1.T l ∪ localFill`),
   and lying strictly inside the open `(9/20) * R_W` shell around `p₀ i`.
2. **`S24CRound1StepCOracleGen` / `S24CRound1StepCOracle`**: minimal single-step interface
   (4 closed-`.localFill` ball axioms + `hBase_step` + `hParTor_step`).
3. **`s24c_wCore_eq_bdry`** & **`s24c_resmooth_miss_finite_pts`**: boundary equality on
   `parabLensBdry2D` and `03D1B` re-smoothing avoiding any finite point set `P_pts` globally on
   `parabLens2D` (via `Q := P_pts`).
4. **`s24c_stepC_pass1_clear_localFill_one`**: clears ALL closed `.localFill` puncture balls
   `s24cLocalFillUnion S1` globally in ONE `03D1B` call + `Finset.induction` calling
   `s24c_clear_localFill_puncture`, keeping `f₁` strictly inside the open `(3/10) * R_W` shell!
5. **`s24c_stepC_pass2_clear_stage1_one`** & **`s24c_stepC_clear_all`**: clears ALL Stage-1
   thickenings `⋃ l, (S1.T l).stage.toThickened.thickening` via `Finset.induction` over the
   finitely many labels meeting `{dist ≤ (9/20) * R_W}`, keeping unvisited hits below
   `(7/20) * R_W` via the closed far-tail obstacle `K_far`, so every visited label satisfies
   `s24c_stage1_localFill_and_sphere_in_shell` inside `< (2/5) * R_W < (9/20) * R_W`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff InnerProductSpace Classical

section StepCHandoffAndOracle

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Free-radius Step-C output bundle: continuous lens fills `f_core i` matching `B.Φ_col i` on
`parabLensBdry2D`, disjoint from `s24cStage1Obs Qv hLift S1 K_par`, in open `(9/20) * η_r1W`. -/
structure S24CStepCClearedFillsGen
    {η : ControlRadius} (η_cap η_pre2 η_slab η_r1W : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (Z_slab : Set M)
    (C0 : Sub24Stage0CleanFamilyGen η_cap η_pre2 η_slab Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollarsGen η_cap η_pre2 η_slab η_r1W Qv hLift outCaps S1 Z_slab C0)
    (K_par : Set M) : Type where
  f_core : B.Idx → Euc 2 → M
  hf_cont : ∀ i, ContinuousOn (f_core i) parabLens2D
  hf_bdry : ∀ i, ∀ p ∈ parabLensBdry2D,
    f_core i p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])
  hf_disj : ∀ i, Disjoint (f_core i '' parabLens2D) (s24cStage1Obs Qv hLift S1 K_par)
  hf_shell : ∀ i, ∀ p ∈ parabLens2D,
    dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f_core i p)) <
      (2 / 5 : ℝ) * η_r1W
        (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))

/-- Canonical-radius specialization of `S24CStepCClearedFillsGen`. -/
abbrev S24CStepCClearedFills
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (Z_slab : Set M)
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    (K_par : Set M) : Type :=
  S24CStepCClearedFillsGen (extra05_r1CapRadius η_fill) (sub24_r1PreSlab2 η_fill)
    (sub24_r1SlabQuarter η_fill) (extra05_r1SlabClearRadius η_fill)
    Qv hLift outCaps S1 Z_slab C0 B K_par

/-- Minimal single-step Round-1 Step-C clearing oracle for a closed `K_par ⊆ s24cParTorusShellUnion Qv`
and contraction sphere family `sph`. Discharged in `S24C_06*`. -/
structure S24CRound1StepCOracleGen
    {η : ControlRadius} (η_r1W η_sph : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOneGen η_sph Qv hLift S1 m ∅)
    (K_par : Set M) : Prop where
  hKpar_cl : IsClosed K_par
  hKpar_sub : K_par ⊆ s24cParTorusShellUnion Qv
  hLoc_sub : ∀ l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
    euc2ProdToEuc4 ''
      (Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j) ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆
      (S1.B.base l).UF (S1.ρ l)
  hLoc_inj : ∀ l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
    Set.InjOn ((S1.B.base l).F (S1.ρ l))
      (euc2ProdToEuc4 ''
        (Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j) ×ˢ Metric.closedBall (0 : Euc 2) 1))
  hLoc_pw : ∀ l₁ (j₁ : Fin (S1.C l₁).g) l₂ (j₂ : Fin (S1.C l₂).g),
    ¬ S1.isParTorus l₁ j₁ → ¬ S1.isParTorus l₂ j₂ →
    (⟨l₁, j₁⟩ : Σ l : Qv.Q.S.κ, Fin (S1.C l).g) ≠ ⟨l₂, j₂⟩ →
    Disjoint (s24cPunctureClosedBall S1 l₁ j₁) (s24cPunctureClosedBall S1 l₂ j₂)
  hLoc_disj_baseObs : ∀ l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
    Disjoint (s24cPunctureClosedBall S1 l j) (s24cBaseObs Qv K_par)
  hLoc_disj_foreign_stage1 : ∀ l (j : Fin (S1.C l).g) (m : Qv.Q.S.κ),
    ¬ S1.isParTorus l j → m ≠ l →
    Disjoint (s24cPunctureClosedBall S1 l j) (S1.T m).stage.toThickened.thickening
  hLoc_disj_own_parTor : ∀ l (j j' : Fin (S1.C l).g),
    ¬ S1.isParTorus l j → S1.isParTorus l j' →
    Disjoint (s24cPunctureClosedBall S1 l j) ((S1.t l).torusMap j' '' modelPuncturedTorus4D)
  hBase_step : ∀ (l : Qv.Q.S.κ) (p₀ : M) {ρ_c : ℝ} {Φ_col : Euc4 → M},
    0 < ρ_c → ρ_c < 1 / 4 →
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D) →
    Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D) →
    (∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z)) →
    Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv)) →
    (∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (2 / 5 : ℝ) * η_r1W (r p₀)) →
    (S1.T l).stage.toThickened.thickening ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * η_r1W (r p₀)} →
    Set.range (sph l).sphere.core ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * η_r1W (r p₀)} →
    ∀ {K_cur : Set M}, IsClosed K_cur →
      s24cBaseObs Qv K_par ∪ s24cLocalFillUnion S1 ⊆ K_cur →
      K_cur ⊆ s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) →
      Disjoint K_cur (Set.range (sph l).sphere.core) →
      K_cur ∩ S1.B.swarmRetainedBase S1.ρ l ⊆ s24cBaseObs Qv K_par ∪ s24cLocalFillAt S1 l →
      ∀ {f : Euc 2 → M}, ContinuousOn f parabLens2D →
        (∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) →
        Disjoint (f '' parabLens2D) K_cur →
        (∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < (2 / 5 : ℝ) * η_r1W (r p₀)) →
        ∃ f' : Euc 2 → M,
          ContinuousOn f' parabLens2D ∧
          (∀ p ∈ parabLensBdry2D, f' p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
          Disjoint (f' '' parabLens2D) (K_cur ∪ S1.B.swarmRetainedBase S1.ρ l) ∧
          (∀ p ∈ parabLens2D, dist (r p₀) (r (f' p)) < (2 / 5 : ℝ) * η_r1W (r p₀))
  hParTor_step : ∀ (l : Qv.Q.S.κ) (j : Fin (S1.C l).g), S1.isParTorus l j →
    ∀ (p₀ : M) {ρ_c : ℝ} {Φ_col : Euc4 → M},
    0 < ρ_c → ρ_c < 1 / 4 →
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D) →
    Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D) →
    (∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z)) →
    Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv)) →
    (∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (2 / 5 : ℝ) * η_r1W (r p₀)) →
    (S1.T l).stage.toThickened.thickening ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * η_r1W (r p₀)} →
    Set.range (sph l).sphere.core ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * η_r1W (r p₀)} →
    ∀ {K_ext : Set M}, IsClosed K_ext →
      s24cBaseObs Qv K_par ∪ s24cLocalFillUnion S1 ⊆ K_ext →
      K_ext ⊆ s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) →
      Disjoint K_ext (Set.range (sph l).sphere.core) →
      K_ext ∩ S1.B.swarmRetainedBase S1.ρ l ⊆
        s24cBaseObs Qv K_par ∪ s24cLocalFillAt S1 l ∪
          ⋃ j' : {j' : Fin (S1.C l).g // j' ≠ j}, (S1.t l).torusMap j'.1 '' modelPuncturedTorus4D →
      K_ext ∩ ((S1.t l).torusMap j '' modelPuncturedTorus4D) ⊆ s24cBaseObs Qv K_par →
      ∀ {f : Euc 2 → M}, ContinuousOn f parabLens2D →
        (∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) →
        Disjoint (f '' parabLens2D) (K_ext ∪ S1.B.swarmRetainedBase S1.ρ l) →
        (∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < (2 / 5 : ℝ) * η_r1W (r p₀)) →
        ∃ f' : Euc 2 → M,
          ContinuousOn f' parabLens2D ∧
          (∀ p ∈ parabLensBdry2D, f' p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
          Disjoint (f' '' parabLens2D)
            (K_ext ∪ S1.B.swarmRetainedBase S1.ρ l ∪ (S1.t l).torusMap j '' modelPuncturedTorus4D) ∧
          (∀ p ∈ parabLens2D, dist (r p₀) (r (f' p)) < (2 / 5 : ℝ) * η_r1W (r p₀))

/-- Canonical-radius specialization of `S24CRound1StepCOracleGen`. -/
abbrev S24CRound1StepCOracle
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    (K_par : Set M) : Prop :=
  S24CRound1StepCOracleGen (extra05_r1SlabClearRadius η_fill)
    (chainControlRadius (extra05_r1PreSlabRadius η_fill) 2 (by omega))
    Qv hLift S1 sph K_par

end StepCHandoffAndOracle

section ResmoothHelpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Every `FramedWhitneyDiscOnCollar4D.wCore` equals `Φ_col (0, p 0, p 1, 0)` on `parabLensBdry2D`. -/
lemma s24c_wCore_eq_bdry {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M}
    {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    {p : Euc 2} (hp : p ∈ parabLensBdry2D) :
    W.wCore p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
  have hrp : 0 < W.r_top / 8 := by linarith [W.hrtop_pos]
  rcases hp.2 with hlo | hhi
  · have hEq : (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) =
        parabSheetF (WithLp.toLp 2 ![p 0, (0 : ℝ)]) := by
      ext i; fin_cases i <;> simp [parabSheetF, hlo]
    change W.Ψ_W _ = _; rw [hEq]
    exact W.eq_parabSheetF (p 0) 0 (by linarith [hp.1]) (by simpa using hrp)
  · have hEq : (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) =
        parabSheetG (WithLp.toLp 2 ![(0 : ℝ), p 0]) := by
      ext i; fin_cases i <;> simp [parabSheetG, hhi]
    change W.Ψ_W _ = _; rw [hEq]
    exact W.eq_parabSheetG 0 (p 0) (by linarith [hp.1]) (by simpa using hrp)

/-- Re-smooth a continuous fill `f` via `03D1B` inside a `(c, L)`-shell so that `f₀` avoids closed
`K_full` AND avoids every point of a finite set `P_pts` disjoint from `Φ_col '' thickening ρ_c`. -/
theorem s24c_resmooth_miss_finite_pts
    {r : M → HalfLine} (hr : Continuous r)
    {η_r2W : ControlRadius} {c L : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hcL : 2 * c + c * L ≤ 1)
    (hη_lip : ∀ x y : HalfLine, |η_r2W x - η_r2W y| ≤ L * dist x y)
    {p₀ : M} {K_full P_pts : Set M} (hK_full : IsClosed K_full) (hP_fin : P_pts.Finite)
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) K_full)
    (hΦ_disj_P : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) P_pts)
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < c * η_r2W (r p₀))
    {f : Euc 2 → M}
    (hf_cont : ContinuousOn f parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj : Disjoint (f '' parabLens2D) K_full)
    (hf_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < c * η_r2W (r p₀)) :
    ∃ f₀ : Euc 2 → M,
      ContinuousOn f₀ parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f₀ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f₀ '' parabLens2D) (K_full ∪ P_pts) ∧
      (∀ p ∈ parabLens2D, dist (r p₀) (r (f₀ p)) < c * η_r2W (r p₀)) := by
  have hQ_col : ∀ p ∈ parabLensInt2D,
      (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ Metric.thickening ρ_c parabLensBdry4D →
      Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∉ P_pts :=
    fun p _ hth => Set.disjoint_left.mp hΦ_disj_P ⟨_, hth, rfl⟩
  obtain ⟨W, τ, hW_sh, _, _, _, _, _, hInner_P, _, hBand_P, hOut_th, _⟩ :=
    v6attack_resmooth_tubed_whitney_band_margin_shell_c0 hr hc hL hcL hη_lip
      hK_full hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell
      hf_cont hf_bdry hf_disj hf_shell zero_lt_one
      hP_fin.isClosed hQ_col
      (B_pr := 0) (surf := Fin.elim0) (fun j => Fin.elim0 j)
      hP_fin (C_pr := 0) (K_c := Fin.elim0) (curve := Fin.elim0)
      (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
  have hLens_cont : Continuous (fun p : Euc 2 => (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4)) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp <| continuous_pi fun k => by
      fin_cases k
      · exact continuous_const
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
      · exact continuous_const
  have hMem_th : ∀ p ∈ parabLens2D,
      (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ Metric.thickening W.r_W parabLens4D :=
    fun p hp => Metric.self_subset_thickening W.hrW_pos parabLens4D ⟨rfl, rfl, hp⟩
  refine ⟨W.wCore, W.contMDiffOn_Ψ.continuousOn.comp hLens_cont.continuousOn hMem_th,
    fun p hp => s24c_wCore_eq_bdry W hp, ?_,
    fun p hp => hW_sh (W.wCore p) ⟨_, hMem_th p hp, rfl⟩⟩
  rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ (hK | hP)
  · exact Set.disjoint_left.mp W.disj_K ⟨_, hMem_th p hp, rfl⟩ hK
  · by_cases h1 : p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ
    · exact hInner_P p h1 hP
    · by_cases h2 : p ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8)
      · exact hBand_P p h2 h1 hP
      · have hEq := W.core_outer_eq_collarTwist p hp h2
        change W.Ψ_W _ ∈ P_pts at hP; rw [hEq] at hP
        exact Set.disjoint_left.mp hΦ_disj_P ⟨_, hOut_th p hp h2, rfl⟩ hP

end ResmoothHelpers

section TwoPassStepC

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Small helper: if a closed `.localFill` puncture ball `(l, j)` meets `{dist < (1/4) * R_W}`,
the entire closed ball sits in `{dist < (3/10) * R_W}`. -/
private lemma s24c_localFillBall_in_3_10
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {p₀ y₁ : M} {l : Qv.Q.S.κ} {j : Fin (S1.C l).g}
    (hy₁ : y₁ ∈ s24cPunctureClosedBall S1 l j)
    (hy₁_sh : dist (r p₀) (r y₁) < (26 / 100 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) :
    s24cPunctureClosedBall S1 l j ⊆
      {y : M | dist (r p₀) (r y) < (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)} := by
  intro y hy
  set R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  have hη₁ := s24c_r1SlabClear_le_of_shell hy₁_sh
  have hd : dist (r y₁) (r y) < extra05_r1SlabClearRadius η_fill (r y₁) / 144 := by
    have h := (s24c_punctureClosedBall_small Qv hLift S1 l j y₁ hy₁ y hy).trans_le
      (sub24_twoRoundEta_le_preSlab2 η_fill (r y₁))
    rwa [s24c_r1PreSlab2_eq_div] at h
  have htri := dist_triangle (r p₀) (r y₁) (r y)
  change dist (r p₀) (r y) < (3 / 10 : ℝ) * R
  linarith

/-- **Pass 1 (`s24c_stepC_pass1_clear_localFill_one`)**: clears ALL closed `.localFill` puncture
balls `s24cLocalFillUnion S1` globally on a single disc fill inside the open `(3/10) * R_W` shell! -/
theorem s24c_stepC_pass1_clear_localFill_one
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅}
    {K_par : Set M}
    (hOr : S24CRound1StepCOracle η_fill Qv hLift S1 sph K_par)
    {p₀ : M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv)))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (1 / 4 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀))
    {f_raw : Euc 2 → M}
    (hf_cont : ContinuousOn f_raw parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f_raw p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj : Disjoint (f_raw '' parabLens2D) (s24cBaseObs Qv K_par))
    (hf_shell : ∀ p ∈ parabLens2D,
      dist (r p₀) (r (f_raw p)) < (1 / 4 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) :
    ∃ f₁ : Euc 2 → M,
      ContinuousOn f₁ parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f₁ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f₁ '' parabLens2D) (s24cBaseObs Qv K_par ∪ s24cLocalFillUnion S1) ∧
      (∀ p ∈ parabLens2D,
        dist (r p₀) (r (f₁ p)) < (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) := by
  let R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  let L_fin : Finset Qv.Q.S.κ := (s24c_finite_stage1_in_shell Qv hLift S1 p₀ (3 / 10)).toFinset
  let LocIdx := Σ l : Qv.Q.S.κ, Fin (S1.C l).g
  let S_loc : Finset LocIdx :=
    (L_fin.sigma fun l => (Finset.univ : Finset (Fin (S1.C l).g))).filter
      fun x => ¬ S1.isParTorus x.1 x.2
  have hSloc_notPar : ∀ x ∈ S_loc, ¬ S1.isParTorus x.1 x.2 := fun x hx =>
    (Finset.mem_filter.mp hx).2
  let ctr : LocIdx → M := fun x =>
    (S1.B.base x.1).F (S1.ρ x.1) (euc2ProdToEuc4 ((S1.C x.1).u x.2, 0))
  have hctr_in_ball : ∀ x : LocIdx, ctr x ∈ s24cPunctureClosedBall S1 x.1 x.2 := fun x =>
    ⟨euc2ProdToEuc4 ((S1.C x.1).u x.2, 0),
     ⟨(⟨(S1.C x.1).u x.2, mem_closedBall_zero_iff.mpr
         (by linarith [(S1.C x.1).size_pos (S1.δ x.1) x.2, (S1.C x.1).size_in (S1.δ x.1) x.2])⟩,
       ⟨0, mem_closedBall_self zero_le_one⟩),
      by simpa using ((S1.C x.1).size_pos (S1.δ x.1) x.2).le, rfl⟩, rfl⟩
  have hBall_in_union : ∀ x ∈ S_loc, s24cPunctureClosedBall S1 x.1 x.2 ⊆ s24cLocalFillUnion S1 := by
    intro x hx y hy
    refine Set.mem_iUnion.mpr ⟨x.1, Set.mem_iUnion.mpr ⟨x.2, ?_⟩⟩
    cases hk : S1.kind x.1 x.2 with
    | localFill => exact hy
    | parallelTorus =>
      exact False.elim (hSloc_notPar x hx (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
  let P_pts : Set M := (S_loc.image ctr : Set M)
  have hBase_sub_big : s24cBaseObs Qv K_par ⊆ s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) :=
    fun y hy => Or.inl (Or.inl (hy.imp_right fun hp => hOr.hKpar_sub hp))
  have hΦ_disj_P : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) P_pts := by
    refine hΦ_disj.mono_right ?_
    rintro _ hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨x, hxS, rfl⟩
    exact Or.inr (hBall_in_union x hxS (hctr_in_ball x))
  -- Step 1: One-shot `03D1B` re-smoothing missing all `.localFill` centers inside `< (26/100) * R`!
  obtain ⟨f₀, hf₀_c, hf₀_b, hf₀_d, hf₀_s⟩ :=
    s24c_resmooth_miss_finite_pts P.continuous_r
      (by norm_num : (0 : ℝ) < 26 / 100) (by norm_num : (0 : ℝ) ≤ 1 / 12)
      (by norm_num : 2 * (26 / 100 : ℝ) + (26 / 100) * (1 / 12) ≤ 1)
      (s24c_r1SlabClear_lipschitz η_fill)
      (s24cBaseObs_isClosed Qv hLift hFull hOr.hKpar_cl) (Finset.finite_toSet _)
      hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij
      (hΦ_disj.mono_right hBase_sub_big) hΦ_disj_P
      (fun y hy => (hΦ_shell y hy).trans (by linarith [(extra05_r1SlabClearRadius η_fill).pos (r p₀)]))
      hf_cont hf_bdry hf_disj
      (fun p hp => (hf_shell p hp).trans (by linarith [(extra05_r1SlabClearRadius η_fill).pos (r p₀)]))
  -- Step 2: `Finset.induction` over `done ⊆ S_loc` clearing each `.localFill` ball!
  have hBall_cl : ∀ x : LocIdx, IsClosed (s24cPunctureClosedBall S1 x.1 x.2) := fun x => by
    have hK_cpt : IsCompact (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C x.1).u x.2‖ ≤ (S1.δ x.1).1 x.2}) := by
      have : CompactSpace StandardHandle :=
        @instCompactSpaceProd _ _ _ _
          (isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1))
          (isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1))
      exact (isClosed_le ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
        continuous_const).isCompact.image
        (euc2ProdToEuc4CLM.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd)))
    exact (hK_cpt.image (s24c_baseF_continuous S1 x.1)).isClosed
  let U₃ : Set M := {y : M | dist (r p₀) (r y) < (3 / 10 : ℝ) * R}
  have hU₃_open : IsOpen U₃ := isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
  have hInd : ∀ done : Finset LocIdx, done ⊆ S_loc →
      ∃ f : Euc 2 → M,
        ContinuousOn f parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (f '' parabLens2D)
          (s24cBaseObs Qv K_par ∪ ⋃ x ∈ done, s24cPunctureClosedBall S1 x.1 x.2) ∧
        (∀ x ∈ S_loc \ done, ctr x ∉ f '' parabLens2D) ∧
        (∀ x ∈ S_loc \ done, ∀ y ∈ f '' parabLens2D ∩ s24cPunctureClosedBall S1 x.1 x.2,
          dist (r p₀) (r y) < (26 / 100 : ℝ) * R) ∧
        f '' parabLens2D ⊆ U₃ := by
    intro done
    induction done using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨f₀, hf₀_c, hf₀_b, ?_, fun x hx hmem => ?_, fun x _ y hy => ?_, ?_⟩
      · simpa using hf₀_d.mono_right Set.subset_union_left
      · exact Set.disjoint_left.mp hf₀_d hmem
          (Or.inr (Finset.mem_coe.mpr (Finset.mem_image_of_mem ctr (Finset.mem_sdiff.mp hx).1)))
      · rcases hy.1 with ⟨p, hp, rfl⟩; exact hf₀_s p hp
      · rintro _ ⟨p, hp, rfl⟩; exact (hf₀_s p hp).trans (by dsimp only [R]; linarith)
    | @insert a s ha_not ih =>
      intro hsub
      have haS : a ∈ S_loc := hsub (Finset.mem_insert_self a s)
      have hsS : s ⊆ S_loc := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      obtain ⟨f, hf_c, hf_b, hf_d, hf_ctr, hf_far, hf_u⟩ := ih hsS
      by_cases hAlready : Disjoint (f '' parabLens2D) (s24cPunctureClosedBall S1 a.1 a.2)
      · refine ⟨f, hf_c, hf_b, ?_, fun x hx => hf_ctr x (by
            have := Finset.mem_sdiff.mp hx
            exact Finset.mem_sdiff.mpr ⟨this.1, fun h => this.2 (Finset.mem_insert_of_mem h)⟩),
          fun x hx => hf_far x (by
            have := Finset.mem_sdiff.mp hx
            exact Finset.mem_sdiff.mpr ⟨this.1, fun h => this.2 (Finset.mem_insert_of_mem h)⟩), hf_u⟩
        rw [Set.disjoint_left]; rintro y hy (hb | hu)
        · exact Set.disjoint_left.mp hf_d hy (Or.inl hb)
        · rcases Set.mem_iUnion₂.mp hu with ⟨x, hx, hyx⟩
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact Set.disjoint_left.mp hAlready hy hyx
          · exact Set.disjoint_left.mp hf_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨x, hxs, hyx⟩))
      · obtain ⟨y₁, hy₁_f, hy₁_a⟩ := Set.not_disjoint_iff.mp hAlready
        have ha_sd : a ∈ S_loc \ s := Finset.mem_sdiff.mpr ⟨haS, ha_not⟩
        have hBa_sub_U : s24cPunctureClosedBall S1 a.1 a.2 ⊆ U₃ :=
          s24c_localFillBall_in_3_10 Qv hLift S1 hy₁_a (hf_far a ha_sd y₁ ⟨hy₁_f, hy₁_a⟩)
        let K_rem_ctr : Set M := ((S_loc \ insert a s).image ctr : Set M)
        let K_rem_far : Set M :=
          (⋃ x ∈ S_loc \ insert a s, s24cPunctureClosedBall S1 x.1 x.2) ∩
            {y : M | (26 / 100 : ℝ) * R ≤ dist (r p₀) (r y)}
        let K_av : Set M :=
          (s24cBaseObs Qv K_par ∪ ⋃ x ∈ s, s24cPunctureClosedBall S1 x.1 x.2) ∪
            (K_rem_ctr ∪ K_rem_far)
        have hKav_cl : IsClosed K_av :=
          ((s24cBaseObs_isClosed Qv hLift hFull hOr.hKpar_cl).union
            (s.finite_toSet.isClosed_biUnion fun x _ => hBall_cl x)).union
          ((Finset.finite_toSet _).isClosed.union
            (((S_loc \ insert a s).finite_toSet.isClosed_biUnion fun x _ => hBall_cl x).inter
              (isClosed_le continuous_const (continuous_const.dist P.continuous_r))))
        have hBa_av : Disjoint (s24cPunctureClosedBall S1 a.1 a.2) K_av := by
          rw [Set.disjoint_left]; rintro y hya ((hb | hs') | (hc' | hfar'))
          · exact Set.disjoint_left.mp (hOr.hLoc_disj_baseObs a.1 a.2 (hSloc_notPar a haS)) hya hb
          · rcases Set.mem_iUnion₂.mp hs' with ⟨x, hxs, hyx⟩
            have hne : a ≠ x := fun h => ha_not (h ▸ hxs)
            exact Set.disjoint_left.mp
              (hOr.hLoc_pw a.1 a.2 x.1 x.2 (hSloc_notPar a haS) (hSloc_notPar x (hsS hxs)) hne) hya hyx
          · rcases Finset.mem_image.mp (Finset.mem_coe.mp hc') with ⟨x, hx, rfl⟩
            have hxsd := Finset.mem_sdiff.mp hx
            have hne : a ≠ x := fun h => hxsd.2 (h ▸ Finset.mem_insert_self a s)
            exact Set.disjoint_left.mp
              (hOr.hLoc_pw a.1 a.2 x.1 x.2 (hSloc_notPar a haS) (hSloc_notPar x hxsd.1) hne)
              hya (hctr_in_ball x)
          · rcases Set.mem_iUnion₂.mp hfar'.1 with ⟨x, hx, hyx⟩
            have hxsd := Finset.mem_sdiff.mp hx
            have hne : a ≠ x := fun h => hxsd.2 (h ▸ Finset.mem_insert_self a s)
            exact Set.disjoint_left.mp
              (hOr.hLoc_pw a.1 a.2 x.1 x.2 (hSloc_notPar a haS) (hSloc_notPar x hxsd.1) hne) hya hyx
        have hf_av : Disjoint (f '' parabLens2D) K_av := by
          rw [Set.disjoint_left]; rintro y hy (hd' | (hc' | hfar'))
          · exact Set.disjoint_left.mp hf_d hy hd'
          · rcases Finset.mem_image.mp (Finset.mem_coe.mp hc') with ⟨x, hx, rfl⟩
            have hxsd := Finset.mem_sdiff.mp hx
            exact hf_ctr x (Finset.mem_sdiff.mpr ⟨hxsd.1, fun h => hxsd.2 (Finset.mem_insert_of_mem h)⟩) hy
          · rcases Set.mem_iUnion₂.mp hfar'.1 with ⟨x, hx, hyx⟩
            have hxsd := Finset.mem_sdiff.mp hx
            have hlt := hf_far x
              (Finset.mem_sdiff.mpr ⟨hxsd.1, fun h => hxsd.2 (Finset.mem_insert_of_mem h)⟩) y ⟨hy, hyx⟩
            have hge : (26 / 100 : ℝ) * R ≤ dist (r p₀) (r y) := hfar'.2
            linarith
        have hf_bdry_a : Disjoint (f '' parabLensBdry2D) (s24cPunctureClosedBall S1 a.1 a.2) := by
          rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hya
          rw [hf_b p hp] at hya
          exact Set.disjoint_left.mp hΦ_disj
            ⟨_, Metric.self_subset_thickening hρc0 _ ⟨rfl, rfl, hp.1, hp.2⟩, rfl⟩
            (Or.inr (hBall_in_union a haS hya))
        obtain ⟨_, f', _, hf'_c, hf'_b, hf'_d, hf'_u, _⟩ :=
          s24c_clear_localFill_puncture S1 a.1 a.2 (hSloc_notPar a haS)
            (hOr.hLoc_sub a.1 a.2 (hSloc_notPar a haS))
            (hOr.hLoc_inj a.1 a.2 (hSloc_notPar a haS))
            hKav_cl hU₃_open hBa_av hBa_sub_U
            hf_c hf_av hf_u hf_bdry_a (hf_ctr a ha_sd)
        refine ⟨f', hf'_c, fun p hp => (hf'_b p hp).trans (hf_b p hp), ?_, ?_, ?_, hf'_u⟩
        · rw [Set.disjoint_left]; rintro y hy (hb | hu)
          · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inl (Or.inl (Or.inl hb))))
          · rcases Set.mem_iUnion₂.mp hu with ⟨x, hx, hyx⟩
            rcases Finset.mem_insert.mp hx with rfl | hxs
            · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inr hyx))
            · exact Set.disjoint_left.mp hf'_d hy
                (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨x, hxs, hyx⟩)))))
        · intro x hx hmem
          exact Set.disjoint_left.mp hf'_d hmem
            (Or.inl (Or.inl (Or.inr (Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem ctr hx))))))
        · intro x hx y ⟨hyf, hyx⟩
          by_contra hge; push Not at hge
          exact Set.disjoint_left.mp hf'_d hyf
            (Or.inl (Or.inl (Or.inr (Or.inr ⟨Set.mem_iUnion₂.mpr ⟨x, hx, hyx⟩, hge⟩))))
  obtain ⟨f₁, hf₁_c, hf₁_b, hf₁_d, _, _, hf₁_u⟩ := hInd S_loc (Finset.Subset.refl _)
  refine ⟨f₁, hf₁_c, hf₁_b, ?_, fun p hp => hf₁_u ⟨p, hp, rfl⟩⟩
  rw [Set.disjoint_left]; rintro y hy (hb | hloc)
  · exact Set.disjoint_left.mp hf₁_d hy (Or.inl hb)
  · rcases Set.mem_iUnion.mp hloc with ⟨l, hl⟩
    rcases Set.mem_iUnion.mp hl with ⟨j, hj⟩
    cases hk : S1.kind l j with
    | parallelTorus => simp [hk] at hj
    | localFill =>
      simp only [hk] at hj
      have hl_mem : l ∈ L_fin :=
        (s24c_finite_stage1_in_shell Qv hLift S1 p₀ (3 / 10)).mem_toFinset.mpr
          ⟨y, Or.inr (Set.mem_iUnion.mpr ⟨j, by simp only [hk]; exact hj⟩),
            le_of_lt (show dist (r p₀) (r y) < (3 / 10 : ℝ) * R from hf₁_u hy)⟩
      have hnp : ¬ S1.isParTorus l j := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
      have hxS : (⟨l, j⟩ : LocIdx) ∈ S_loc :=
        Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨hl_mem, Finset.mem_univ j⟩, hnp⟩
      exact Set.disjoint_left.mp hf₁_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨⟨l, j⟩, hxS, hj⟩))

/-- **Pass 2 (`s24c_stepC_pass2_clear_stage1_one`)**: clears ALL Stage-1 thickenings
`⋃ l, (S1.T l).stage.toThickened.thickening` from a `.localFill`-cleared fill inside `(2/5) * R_W`. -/
theorem s24c_stepC_pass2_clear_stage1_one
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅}
    {K_par : Set M}
    (hOr : S24CRound1StepCOracle η_fill Qv hLift S1 sph K_par)
    {p₀ : M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv)))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀))
    {f₁ : Euc 2 → M}
    (hf₁_cont : ContinuousOn f₁ parabLens2D)
    (hf₁_bdry : ∀ p ∈ parabLensBdry2D, f₁ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf₁_disj : Disjoint (f₁ '' parabLens2D) (s24cBaseObs Qv K_par ∪ s24cLocalFillUnion S1))
    (hf₁_shell : ∀ p ∈ parabLens2D,
      dist (r p₀) (r (f₁ p)) < (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) :
    ∃ f₂ : Euc 2 → M,
      ContinuousOn f₂ parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f₂ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f₂ '' parabLens2D) (s24cStage1Obs Qv hLift S1 K_par) ∧
      (∀ p ∈ parabLens2D,
        dist (r p₀) (r (f₂ p)) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) := by
  let R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  let L_fin : Finset Qv.Q.S.κ := (s24c_finite_stage1_in_shell Qv hLift S1 p₀ (2 / 5)).toFinset
  have hK0_cl : IsClosed (s24cBaseObs Qv K_par ∪ s24cLocalFillUnion S1) :=
    (s24cBaseObs_isClosed Qv hLift hFull hOr.hKpar_cl).union (s24cLocalFillUnion_isClosed S1)
  have hK0_sub_big : s24cBaseObs Qv K_par ∪ s24cLocalFillUnion S1 ⊆
      s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) := by
    rintro y (hb | hl)
    · exact Or.inl (Or.inl (hb.imp_right fun hp => hOr.hKpar_sub hp))
    · exact Or.inr hl
  have hSph_disj_K0 : ∀ l : Qv.Q.S.κ,
      Disjoint (s24cBaseObs Qv K_par ∪ s24cLocalFillUnion S1) (Set.range (sph l).sphere.core) := fun l => by
    rw [Set.disjoint_right]; rintro y hy (((hV | hCr) | hP) | hloc)
    · exact Set.disjoint_left.mp (sph l).clear_stage4Obs hy hV
    · rcases Set.mem_iUnion.mp hCr with ⟨m, hm⟩
      exact Set.disjoint_left.mp ((sph l).clear_crescent m) hy hm
    · rcases Set.mem_iUnion.mp (hOr.hKpar_sub hP) with ⟨m, hm⟩
      exact Set.disjoint_left.mp ((sph l).clear_parTorusShell m) hy hm
    · rcases Set.mem_iUnion.mp hloc with ⟨m, hm⟩
      rcases Set.mem_iUnion.mp hm with ⟨j, hj⟩
      cases hk : S1.kind m j with
      | parallelTorus => simp [hk] at hj
      | localFill =>
        simp only [hk] at hj
        exact Set.disjoint_left.mp ((sph l).clear_allLocalFill m j
          (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk])) hy hj
  have hSph_disj_T : ∀ l m : Qv.Q.S.κ, m ≠ l →
      Disjoint (S1.T m).stage.toThickened.thickening (Set.range (sph l).sphere.core) := fun l m hne => by
    rw [S1.stage1_thickening_eq m, Set.disjoint_right]; rintro y hy (hret | htor)
    · exact Set.disjoint_left.mp ((sph l).clear_foreignRetBase m hne.symm) hy hret
    · rcases Set.mem_iUnion.mp htor with ⟨j, hj⟩
      exact Set.disjoint_left.mp ((sph l).clear_stage1Tor m j) hy hj
  have hT_cl : ∀ m : Qv.Q.S.κ, IsClosed (S1.T m).stage.toThickened.thickening := fun m =>
    (S1.T m).stage.toThickened.isCompact_thickening.isClosed
  have hRet_cl : ∀ l : Qv.Q.S.κ, IsClosed (S1.B.swarmRetainedBase S1.ρ l) := fun l => by
    have : CompactSpace StandardHandle :=
      @instCompactSpaceProd _ _ _ _
        (isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1))
        (isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1))
    have hcl : IsClosed {p : StandardHandle | ∀ j, (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖} := by
      have hEq : {p : StandardHandle | ∀ j, (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖} =
          ⋂ j : Fin (S1.C l).g, {p : StandardHandle | (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖} := by
        ext p; simp
      rw [hEq]
      exact isClosed_iInter fun j =>
        isClosed_le continuous_const ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
    exact ((hcl.isCompact.image (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)))).image (s24c_baseF_continuous S1 l)).isClosed
  have hTor_cl : ∀ l (j : Fin (S1.C l).g), IsClosed ((S1.t l).torusMap j '' modelPuncturedTorus4D) :=
    fun l j => (SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((S1.t l).htor_cd j).continuousOn.mono ((S1.t l).htor_dom j))).isClosed
  have hInd : ∀ done : Finset Qv.Q.S.κ, done ⊆ L_fin →
      ∃ f : Euc 2 → M,
        ContinuousOn f parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (f '' parabLens2D)
          (s24cBaseObs Qv K_par ∪ s24cLocalFillUnion S1 ∪
            ⋃ m ∈ done, (S1.T m).stage.toThickened.thickening) ∧
        (∀ m ∈ L_fin \ done, ∀ y ∈ f '' parabLens2D ∩ (S1.T m).stage.toThickened.thickening,
          dist (r p₀) (r y) < (7 / 20 : ℝ) * R) ∧
        (∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < (2 / 5 : ℝ) * R) := by
    intro done
    induction done using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨f₁, hf₁_cont, hf₁_bdry, by simpa using hf₁_disj, fun m _ y hy => ?_, fun p hp => ?_⟩
      · rcases hy.1 with ⟨p, hp, rfl⟩
        exact (hf₁_shell p hp).trans (by dsimp only [R]; linarith)
      · exact (hf₁_shell p hp).trans (by dsimp only [R]; linarith)
    | @insert l s hl_not ih =>
      intro hsub
      have hlL : l ∈ L_fin := hsub (Finset.mem_insert_self l s)
      have hsL : s ⊆ L_fin := fun m hm => hsub (Finset.mem_insert_of_mem hm)
      obtain ⟨f, hf_c, hf_b, hf_d, hf_far, hf_s⟩ := ih hsL
      by_cases hAlready : Disjoint (f '' parabLens2D) (S1.T l).stage.toThickened.thickening
      · refine ⟨f, hf_c, hf_b, ?_, fun m hm => hf_far m (by
            have := Finset.mem_sdiff.mp hm
            exact Finset.mem_sdiff.mpr ⟨this.1, fun h => this.2 (Finset.mem_insert_of_mem h)⟩), hf_s⟩
        rw [Set.disjoint_left]; rintro y hy (h0 | hu)
        · exact Set.disjoint_left.mp hf_d hy (Or.inl h0)
        · rcases Set.mem_iUnion₂.mp hu with ⟨m, hm, hym⟩
          rcases Finset.mem_insert.mp hm with rfl | hms
          · exact Set.disjoint_left.mp hAlready hy hym
          · exact Set.disjoint_left.mp hf_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨m, hms, hym⟩))
      · obtain ⟨y₁, hy₁_f, hy₁_T⟩ := Set.not_disjoint_iff.mp hAlready
        have hSh := s24c_stage1_localFill_and_sphere_in_shell Qv hLift S1 sph l
          ⟨y₁, Or.inl hy₁_T, hf_far l (Finset.mem_sdiff.mpr ⟨hlL, hl_not⟩) y₁ ⟨hy₁_f, hy₁_T⟩⟩
        let K_far : Set M :=
          (⋃ m ∈ L_fin \ insert l s, (S1.T m).stage.toThickened.thickening) ∩
            {y : M | (7 / 20 : ℝ) * R ≤ dist (r p₀) (r y)}
        let K_cur : Set M :=
          (s24cBaseObs Qv K_par ∪ s24cLocalFillUnion S1 ∪
            ⋃ m ∈ s, (S1.T m).stage.toThickened.thickening) ∪ K_far
        have hKcur_cl : IsClosed K_cur :=
          (hK0_cl.union (s.finite_toSet.isClosed_biUnion fun m _ => hT_cl m)).union
            (((L_fin \ insert l s).finite_toSet.isClosed_biUnion fun m _ => hT_cl m).inter
              (isClosed_le continuous_const (continuous_const.dist P.continuous_r)))
        have hKcur_sub_big : K_cur ⊆ s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) := by
          rintro y ((h0 | hs') | hfar')
          · exact hK0_sub_big h0
          · rcases Set.mem_iUnion₂.mp hs' with ⟨m, _, hm⟩
            exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hm⟩))
          · rcases Set.mem_iUnion₂.mp hfar'.1 with ⟨m, _, hm⟩
            exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hm⟩))
        have hKcur_sph : Disjoint K_cur (Set.range (sph l).sphere.core) := by
          refine Disjoint.union_left (Disjoint.union_left (hSph_disj_K0 l) ?_) ?_
          · exact disjoint_iUnion₂_left.mpr fun m hm => hSph_disj_T l m (fun h => hl_not (h ▸ hm))
          · exact (disjoint_iUnion₂_left.mpr fun m hm =>
              hSph_disj_T l m (fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s))).mono_left
              Set.inter_subset_left
        have hKcur_ret : K_cur ∩ S1.B.swarmRetainedBase S1.ρ l ⊆
            s24cBaseObs Qv K_par ∪ s24cLocalFillAt S1 l := by
          have hRet_T : S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening := by
            rw [S1.stage1_thickening_eq l]; exact Set.subset_union_left
          rintro y ⟨((hb | hloc) | hs') | hfar', hyR⟩
          · exact Or.inl hb
          · rcases Set.mem_iUnion.mp hloc with ⟨m, hm⟩
            by_cases hml : m = l
            · subst hml; exact Or.inr hm
            · rcases Set.mem_iUnion.mp hm with ⟨j, hj⟩
              cases hk : S1.kind m j with
              | parallelTorus => simp [hk] at hj
              | localFill =>
                simp only [hk] at hj
                have hnp : ¬ S1.isParTorus m j := by
                  simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
                exact False.elim (Set.disjoint_left.mp
                  (hOr.hLoc_disj_foreign_stage1 m j l hnp (Ne.symm hml)) hj (hRet_T hyR))
          · rcases Set.mem_iUnion₂.mp hs' with ⟨m, hm, hym⟩
            have hne : m ≠ l := fun h => hl_not (h ▸ hm)
            exact False.elim (Set.disjoint_left.mp (S1.stage1_pw hne) hym (hRet_T hyR))
          · rcases Set.mem_iUnion₂.mp hfar'.1 with ⟨m, hm, hym⟩
            have hne : m ≠ l := fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s)
            exact False.elim (Set.disjoint_left.mp (S1.stage1_pw hne) hym (hRet_T hyR))
        have hf_kcur : Disjoint (f '' parabLens2D) K_cur := by
          refine Disjoint.union_right hf_d ?_
          rw [Set.disjoint_left]; rintro y hy ⟨hmu, hge⟩
          rcases Set.mem_iUnion₂.mp hmu with ⟨m, hm, hym⟩
          have hmsd := Finset.mem_sdiff.mp hm
          have hlt := hf_far m (Finset.mem_sdiff.mpr ⟨hmsd.1, fun h => hmsd.2 (Finset.mem_insert_of_mem h)⟩)
            y ⟨hy, hym⟩
          change (7 / 20 : ℝ) * R ≤ dist (r p₀) (r y) at hge
          linarith
        -- Sub-step 2a: clear `S1.B.swarmRetainedBase S1.ρ l`!
        obtain ⟨fb, hfb_c, hfb_b, hfb_d, hfb_s⟩ :=
          hOr.hBase_step l p₀ hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell
            hSh.1 hSh.2.2 hKcur_cl (Set.subset_union_left.trans Set.subset_union_left)
            hKcur_sub_big hKcur_sph hKcur_ret hf_c hf_b hf_kcur hf_s
        -- Sub-step 2b: clear all `j : Fin (S1.C l).g` tori (`.localFill` already in `s24cLocalFillUnion`!)
        have hTor_ind : ∀ n : ℕ, n ≤ (S1.C l).g →
            ∃ ft : Euc 2 → M,
              ContinuousOn ft parabLens2D ∧
              (∀ p ∈ parabLensBdry2D, ft p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
              Disjoint (ft '' parabLens2D)
                (K_cur ∪ S1.B.swarmRetainedBase S1.ρ l ∪
                  ⋃ (j : Fin (S1.C l).g) (_ : j.1 < n), (S1.t l).torusMap j '' modelPuncturedTorus4D) ∧
              (∀ p ∈ parabLens2D, dist (r p₀) (r (ft p)) < (2 / 5 : ℝ) * R) := by
          intro n
          induction n with
          | zero =>
            intro _; exact ⟨fb, hfb_c, hfb_b, by simpa using hfb_d, hfb_s⟩
          | succ n ihn =>
            intro hn
            obtain ⟨ft, hft_c, hft_b, hft_d, hft_s⟩ := ihn (Nat.le_of_succ_le hn)
            let j : Fin (S1.C l).g := ⟨n, hn⟩
            let K_ext_j : Set M := K_cur ∪
              ⋃ (j' : Fin (S1.C l).g) (_ : j'.1 < n), (S1.t l).torusMap j' '' modelPuncturedTorus4D
            by_cases hpar : S1.isParTorus l j
            · have hKej_cl : IsClosed K_ext_j :=
                hKcur_cl.union
                  (isClosed_iUnion_of_finite fun j' => isClosed_iUnion_of_finite fun _ => hTor_cl l j')
              have hKej_sub_big : K_ext_j ⊆ s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) := by
                rintro y (hk | ht)
                · exact hKcur_sub_big hk
                · rcases Set.mem_iUnion₂.mp ht with ⟨j', _, hj'⟩
                  exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, by
                    rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j', hj'⟩)⟩))
              have hKej_sph : Disjoint K_ext_j (Set.range (sph l).sphere.core) :=
                Disjoint.union_left hKcur_sph
                  (disjoint_iUnion₂_left.mpr fun j' _ => ((sph l).clear_stage1Tor l j').symm)
              have hKej_ret : K_ext_j ∩ S1.B.swarmRetainedBase S1.ρ l ⊆
                  s24cBaseObs Qv K_par ∪ s24cLocalFillAt S1 l ∪
                    ⋃ j' : {j' : Fin (S1.C l).g // j' ≠ j},
                      (S1.t l).torusMap j'.1 '' modelPuncturedTorus4D := by
                rintro y ⟨hk | ht, hyR⟩
                · exact Or.inl (hKcur_ret ⟨hk, hyR⟩)
                · rcases Set.mem_iUnion₂.mp ht with ⟨j', hj'lt, hj'⟩
                  exact Or.inr (Set.mem_iUnion.mpr
                    ⟨⟨j', fun h => by subst h; exact Nat.lt_irrefl _ hj'lt⟩, hj'⟩)
              have hTor_T : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆
                  (S1.T l).stage.toThickened.thickening := by
                rw [S1.stage1_thickening_eq l]
                exact fun y hy => Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)
              have hKej_tor : K_ext_j ∩ ((S1.t l).torusMap j '' modelPuncturedTorus4D) ⊆
                  s24cBaseObs Qv K_par := by
                rintro y ⟨(((hb | hloc) | hs') | hfar') | ht, hyJ⟩
                · exact hb
                · rcases Set.mem_iUnion.mp hloc with ⟨m, hm⟩
                  rcases Set.mem_iUnion.mp hm with ⟨j', hj'⟩
                  cases hk : S1.kind m j' with
                  | parallelTorus => simp [hk] at hj'
                  | localFill =>
                    simp only [hk] at hj'
                    have hnp : ¬ S1.isParTorus m j' := by
                      simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
                    by_cases hml : m = l
                    · subst hml
                      exact False.elim (Set.disjoint_left.mp
                        (hOr.hLoc_disj_own_parTor m j' j hnp hpar) hj' hyJ)
                    · exact False.elim (Set.disjoint_left.mp
                        (hOr.hLoc_disj_foreign_stage1 m j' l hnp (Ne.symm hml)) hj' (hTor_T hyJ))
                · rcases Set.mem_iUnion₂.mp hs' with ⟨m, hm, hym⟩
                  have hne : m ≠ l := fun h => hl_not (h ▸ hm)
                  exact False.elim (Set.disjoint_left.mp (S1.stage1_pw hne) hym (hTor_T hyJ))
                · rcases Set.mem_iUnion₂.mp hfar'.1 with ⟨m, hm, hym⟩
                  have hne : m ≠ l := fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s)
                  exact False.elim (Set.disjoint_left.mp (S1.stage1_pw hne) hym (hTor_T hyJ))
                · rcases Set.mem_iUnion₂.mp ht with ⟨j', hj'lt, hyj'⟩
                  have hne : j' ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hj'lt
                  exact False.elim (Set.disjoint_left.mp ((S1.t l).htor_pw hne) hyj' hyJ)
              have hft_d' : Disjoint (ft '' parabLens2D) (K_ext_j ∪ S1.B.swarmRetainedBase S1.ρ l) := by
                refine hft_d.mono_right ?_
                rintro y ((hk | ht) | hr)
                · exact Or.inl (Or.inl hk)
                · exact Or.inr ht
                · exact Or.inl (Or.inr hr)
              obtain ⟨ft', hft'_c, hft'_b, hft'_d, hft'_s⟩ :=
                hOr.hParTor_step l j hpar p₀ hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell
                  hSh.1 hSh.2.2 hKej_cl
                  ((Set.subset_union_left.trans Set.subset_union_left).trans Set.subset_union_left)
                  hKej_sub_big hKej_sph hKej_ret hKej_tor hft_c hft_b hft_d' hft_s
              refine ⟨ft', hft'_c, hft'_b, ?_, hft'_s⟩
              rw [Set.disjoint_left]; rintro y hy ((hk | hr) | ht)
              · exact Set.disjoint_left.mp hft'_d hy (Or.inl (Or.inl (Or.inl hk)))
              · exact Set.disjoint_left.mp hft'_d hy (Or.inl (Or.inr hr))
              · rcases Set.mem_iUnion₂.mp ht with ⟨j', hj'lt, hyj'⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp hj'lt with hlt | heq
                · exact Set.disjoint_left.mp hft'_d hy
                    (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨j', hlt, hyj'⟩))))
                · have hjeq : j' = j := Fin.ext heq; subst hjeq
                  exact Set.disjoint_left.mp hft'_d hy (Or.inr hyj')
            · -- `.localFill`: already inside `s24cPunctureClosedBall S1 l j ⊆ s24cLocalFillUnion S1 ⊆ K_cur`!
              have hsub_loc : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ s24cLocalFillUnion S1 := by
                cases hk : S1.kind l j with
                | parallelTorus =>
                  exact False.elim (hpar (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
                | localFill _ fill hteq _ _ _ _ _ =>
                  intro y hy; rw [hteq] at hy
                  refine Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
                  simp only [hk]; exact fill.htor_sub hy
              refine ⟨ft, hft_c, hft_b, ?_, hft_s⟩
              rw [Set.disjoint_left]; rintro y hy (h0 | ht)
              · exact Set.disjoint_left.mp hft_d hy (Or.inl h0)
              · rcases Set.mem_iUnion₂.mp ht with ⟨j', hj'lt, hyj'⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp hj'lt with hlt | heq
                · exact Set.disjoint_left.mp hft_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨j', hlt, hyj'⟩))
                · have hjeq : j' = j := Fin.ext heq; subst hjeq
                  exact Set.disjoint_left.mp hft_d hy
                    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hsub_loc hyj'))))))
        obtain ⟨f', hf'_c, hf'_b, hf'_d, hf'_s⟩ := hTor_ind (S1.C l).g le_rfl
        refine ⟨f', hf'_c, hf'_b, ?_, ?_, hf'_s⟩
        · rw [Set.disjoint_left]; rintro y hy (h0 | hu)
          · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inl (Or.inl (Or.inl h0))))
          · rcases Set.mem_iUnion₂.mp hu with ⟨m, hm, hym⟩
            rcases Finset.mem_insert.mp hm with rfl | hms
            · rw [S1.stage1_thickening_eq m] at hym
              rcases hym with hr | ht
              · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inr hr))
              · rcases Set.mem_iUnion.mp ht with ⟨j, hj⟩
                exact Set.disjoint_left.mp hf'_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨j, j.2, hj⟩))
            · exact Set.disjoint_left.mp hf'_d hy
                (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨m, hms, hym⟩)))))
        · intro m hm y ⟨hyf, hym⟩
          by_contra hge; push Not at hge
          exact Set.disjoint_left.mp hf'_d hyf
            (Or.inl (Or.inl (Or.inr ⟨Set.mem_iUnion₂.mpr ⟨m, hm, hym⟩, hge⟩)))
  obtain ⟨f₂, hf₂_c, hf₂_b, hf₂_d, _, hf₂_s⟩ := hInd L_fin (Finset.Subset.refl _)
  refine ⟨f₂, hf₂_c, hf₂_b, ?_, hf₂_s⟩
  rw [Set.disjoint_left]; rintro y hy ((hb | hT) | hloc)
  · exact Set.disjoint_left.mp hf₂_d hy (Or.inl (Or.inl hb))
  · rcases Set.mem_iUnion.mp hT with ⟨l, hl⟩
    have hlL : l ∈ L_fin := (s24c_finite_stage1_in_shell Qv hLift S1 p₀ (2 / 5)).mem_toFinset.mpr
      ⟨y, Or.inl hl, (by rcases hy with ⟨p, hp, rfl⟩; exact (hf₂_s p hp).le)⟩
    exact Set.disjoint_left.mp hf₂_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨l, hlL, hl⟩))
  · exact Set.disjoint_left.mp hf₂_d hy (Or.inl (Or.inr hloc))

/-- **Global Round-1 Step-C Driver (`s24c_stepC_clear_all`)**:
Applies Pass 1 (`.localFill` balls) + Pass 2 (Stage-1 thickenings) to every pair `i : B.Idx`,
producing `S24CStepCClearedFills` inside the open `(9/20) * R_W` shell! -/
theorem s24c_stepC_clear_all
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    {sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅}
    {K_par : Set M}
    (hOr : S24CRound1StepCOracle η_fill Qv hLift S1 sph K_par) :
    Nonempty (S24CStepCClearedFills η_fill Qv hLift outCaps S1 Z_slab C0 B K_par) := by
  have hEach : ∀ i : B.Idx, ∃ f : Euc 2 → M,
      ContinuousOn f parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f '' parabLens2D) (s24cStage1Obs Qv hLift S1 K_par) ∧
      (∀ p ∈ parabLens2D,
        dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f p)) <
          (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill
            (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))) := fun i => by
    have hth_sub : Metric.thickening (B.ρ_c i) parabLensBdry4D ⊆
        Metric.thickening (B.ρ_hi i) parabLensBdry4D :=
      Metric.thickening_mono (B.hρc_lt_hi i).le _
    have hρc1 : B.ρ_c i < 1 / 4 := (B.hρc_lt_hi i).trans (B.hρhi_lt i)
    have hR : 0 < extra05_r1SlabClearRadius η_fill
        (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) :=
      (extra05_r1SlabClearRadius η_fill).pos _
    obtain ⟨f₁, hf₁_c, hf₁_b, hf₁_d, hf₁_s⟩ :=
      s24c_stepC_pass1_clear_localFill_one Qv hLift hFull S1 hOr
        (B.hρc0 i) hρc1 ((B.hΦ_sm i).mono hth_sub) ((B.hΦ_inj i).mono hth_sub)
        (fun z hz => B.hΦ_bij i z (hth_sub hz))
        ((B.hCol_disj_stage1Obs i).mono_left (Set.image_mono hth_sub))
        (fun y hy => B.hCol_shell i y (Set.image_mono hth_sub hy))
        (B.hf_raw_cont i) (B.hf_raw_bdry i)
        ((B.hf_raw_disj_bodyNeckSlab i).mono_right
          (s24cBaseObs_subset_bodyAndNeckSlab Qv hLift hOr.hKpar_sub))
        (B.hf_raw_shell i)
    obtain ⟨f₂, hf₂_c, hf₂_b, hf₂_d, hf₂_s⟩ :=
      s24c_stepC_pass2_clear_stage1_one Qv hLift hFull S1 hOr
        (B.hρc0 i) hρc1 ((B.hΦ_sm i).mono hth_sub) ((B.hΦ_inj i).mono hth_sub)
        (fun z hz => B.hΦ_bij i z (hth_sub hz))
        ((B.hCol_disj_stage1Obs i).mono_left (Set.image_mono hth_sub))
        (fun y hy => (B.hCol_shell i y (Set.image_mono hth_sub hy)).trans (by linarith))
        hf₁_c hf₁_b hf₁_d hf₁_s
    exact ⟨f₂, hf₂_c, hf₂_b, hf₂_d, hf₂_s⟩
  choose f_core hf_c hf_b hf_d hf_s using hEach
  exact ⟨{ f_core := f_core, hf_cont := hf_c, hf_bdry := hf_b, hf_disj := hf_d, hf_shell := hf_s }⟩

end TwoPassStepC

#print axioms s24c_wCore_eq_bdry
#print axioms s24c_resmooth_miss_finite_pts
#print axioms s24c_stepC_pass1_clear_localFill_one
#print axioms s24c_stepC_pass2_clear_stage1_one
#print axioms s24c_stepC_clear_all

end Poincare4DModern.Core
