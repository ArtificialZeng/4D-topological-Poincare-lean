import I4DArchFreeStage15
import I4CReductionR23

/-!
# Stage 1.5 Assembly, Arch-Removal Non-Vacuity Check, and T3 Reduction (`I4DStage15Assembly`)

Proves UNCONDITIONALLY (zero open hypotheses):
1. `i4Stage1ArchFree_holds (R) : I4Stage1ArchFree R` (**T2** — exact frozen R23 statement, derived
   directly from `i4Stage1ArchFree_connectedFrontierSide R`).
2. `exists_terminal_of_iterProg_stepW`: extracts an actual terminal neat subtail `Y` from any
   `iterProg (stepW allowed) L B X N P` using `handleNeatTargetR2_holds`.
3. `stage15_removes_arch_on_archTail` & `stage15_removes_arch_of_archWitness`: **T2 NON-VACUOUS
   check** — on the polynomial arch tail `archTail n Φ`, `¬ I4ArchFree (minusSide n) (archTail n Φ)`
   while `i4Stage1ArchFree_connectedFrontierSide R` produces an actual terminal subtail
   `Y ⊆ archTail n Φ` with `Y ≠ archTail n Φ`, `I4ArchFree (minusSide n) Y`, connected
   `frontierSide (minusSide n) Y`, and every R23 invariant.
4. `i4GeometryWR22_of_bandLeaf_stage2_R23 (R) : I4BandRelPi1Leaf R → I4Stage2ArchFreeR23 R → i4GeometryWR22 R`
   (**T3**).
5. `h1Target_of_i3_stage2R23_i5` & `exists_anchored_h1Target_of_stage2R23` (ambient NON-VACUITY).
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff Classical

namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle Poincare4D.H1.Handle.H1F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- **T2 HEADLINE (UNCONDITIONAL)**: `i4Stage1ArchFree_holds R : I4Stage1ArchFree R`. -/
theorem i4Stage1ArchFree_holds (R : OriginalRealization U) : I4Stage1ArchFree R := by
  intro m n hn X N hX hInv hQ4 habove h hdeep
  obtain ⟨b₁, r, L₁, hb₁, hprog⟩ :=
    i4Stage1ArchFree_connectedFrontierSide R m n hn X N hX hInv hQ4 habove h hdeep
  refine ⟨b₁, r, L₁, hb₁, iterProg_stepW_mono Subset.rfl ?_ hprog⟩
  rintro Y NY ⟨h1, h2, h3, h4, h5, h6, h7, _, h8, h9, h10, h11⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- Every `iterProg (stepW allowed) L B X N P` produces an actual terminal neat subtail `(Y, NY)`
satisfying `P Y NY`, via `handleNeatTargetR2_holds` (structural induction on `L`). -/
theorem exists_terminal_of_iterProg_stepW {allowed : Mode → Placement → ℕ → Prop} {B : Set (W U)} :
    ∀ {L : ℕ} {X : Set (W U)} {N : NeatFrontier U X} {P : ∀ Y : Set (W U), NeatFrontier U Y → Prop},
      iterProg (stepW allowed) L B X N P → ∃ (Y : Set (W U)) (NY : NeatFrontier U Y), P Y NY
  | 0, X, N, _, h => ⟨X, N, h⟩
  | L + 1, _, _, _, ⟨mode, j, S, _, hdisj, O, hO, hSO, _, hnext⟩ => by
    obtain ⟨Res⟩ := handleNeatTargetR2_holds mode _ _ j S hdisj O hO hSO
    exact exists_terminal_of_iterProg_stepW (hnext Res)

/-- **T2 NON-VACUOUS ARCH-REMOVAL CHECK ON `archTail n Φ`**:
`archTail n Φ` is NOT arch-free (`not_i4ArchFree_archTail`), and when fed to Stage 1.5
(`i4Stage1ArchFree_connectedFrontierSide R`) it yields an ACTUAL terminal neat subtail
`Y ⊆ archTail n Φ` with `Y ≠ archTail n Φ`, `I4ArchFree (minusSide n) Y`, connected
`frontierSide (minusSide n) Y`, `FrontierComponentsMeetSide`, `InvUpTo 3`, and `H2GenBound`. -/
theorem stage15_removes_arch_on_archTail (R : OriginalRealization U) {m n h : ℕ} (hn : 0 < n)
    {X_init : Set (W U)} (hX : IsClosed X_init) (Φ : ProductChartInTail U X_init)
    (N : NeatFrontier U (archTail n Φ))
    (hInv : InvUpTo 3 n (archTail n Φ))
    (hQ4 : ComponentsMeetFrontier U (minusSide n) (archTail n Φ))
    (habove : archTail n Φ ⊆ {x | R.inputs.level m < R.function x})
    (hdeep : {x | R.inputs.level h ≤ R.function x} ⊆ archTail n Φ) :
    ¬ I4ArchFree (minusSide n) (archTail n Φ) ∧
    ∃ (b₁ r L₁ : ℕ), h ≤ b₁ ∧
      iterProg (stepW i4AllowedR22) L₁ (band R m b₁) (archTail n Φ) N
        (fun Y _ => Y ⊆ archTail n Φ ∧ Y ≠ archTail n Φ ∧
          IsClosed Y ∧ InvUpTo 3 n Y ∧ ComponentsMeetFrontier U (minusSide n) Y ∧
          FrontierComponentsMeetSide U (minusSide n) Y ∧
          Subsingleton (ConnectedComponents (frontierSide (minusSide n) Y)) ∧
          I4ArchFree (minusSide n) Y ∧ H2GenBound n r Y) ∧
      ∃ (Y : Set (W U)) (_NY : NeatFrontier U Y),
        Y ⊆ archTail n Φ ∧ Y ≠ archTail n Φ ∧
        IsClosed Y ∧ InvUpTo 3 n Y ∧ ComponentsMeetFrontier U (minusSide n) Y ∧
        FrontierComponentsMeetSide U (minusSide n) Y ∧
        Subsingleton (ConnectedComponents (frontierSide (minusSide n) Y)) ∧
        I4ArchFree (minusSide n) Y ∧ H2GenBound n r Y := by
  have hnotAF : ¬ I4ArchFree (minusSide n) (archTail n Φ) := not_i4ArchFree_archTail n hX Φ
  obtain ⟨b₁, r, L₁, hb₁, hprog⟩ :=
    i4Stage1ArchFree_connectedFrontierSide R m n hn (archTail n Φ) N
      (isClosed_archTail n hX Φ) hInv hQ4 habove h hdeep
  have hprog' : iterProg (stepW i4AllowedR22) L₁ (band R m b₁) (archTail n Φ) N
      (fun Y _ => Y ⊆ archTail n Φ ∧ Y ≠ archTail n Φ ∧
        IsClosed Y ∧ InvUpTo 3 n Y ∧ ComponentsMeetFrontier U (minusSide n) Y ∧
        FrontierComponentsMeetSide U (minusSide n) Y ∧
        Subsingleton (ConnectedComponents (frontierSide (minusSide n) Y)) ∧
        I4ArchFree (minusSide n) Y ∧ H2GenBound n r Y) :=
    iterProg_stepW_mono Subset.rfl (fun Y _ ⟨h1, h2, _, _, h5, h6, h7, hsub, hAF, hBnd, _, _⟩ =>
      ⟨h2, fun heq => hnotAF (heq ▸ hAF), h1, h5, h6, h7, hsub, hAF, hBnd⟩) hprog
  obtain ⟨Y, NY, hY⟩ := exists_terminal_of_iterProg_stepW hprog'
  exact ⟨hnotAF, b₁, r, L₁, hb₁, hprog', Y, NY, hY⟩

/-- Same T2 non-vacuous arch-removal check packaged directly over `ArchWitnessPacket R`. -/
theorem stage15_removes_arch_of_archWitness (R : OriginalRealization U)
    (hw : ArchWitnessPacket R) :
    ∃ (m n : ℕ) (X_init : Set (W U)) (Φ : ProductChartInTail U X_init) (Y : Set (W U)),
      0 < n ∧ ¬ I4ArchFree (minusSide n) (archTail n Φ) ∧
      Y ⊆ archTail n Φ ∧ Y ≠ archTail n Φ ∧
      IsClosed Y ∧ InvUpTo 3 n Y ∧
      Subsingleton (ConnectedComponents (frontierSide (minusSide n) Y)) ∧
      I4ArchFree (minusSide n) Y := by
  obtain ⟨m, n, h, X_init, Φ, hn, hX, hab, hdeep, ⟨Nbad⟩, hInv, hQ4, _⟩ := hw 0
  have hab' : archTail n Φ ⊆ {x | R.inputs.level m < R.function x} := fun x hx => hab hx.1
  obtain ⟨hnotAF, _, _, _, _, _, Y, _, hsub, hne, hYcl, hYinv, _, _, hYconn, hYAF, _⟩ :=
    stage15_removes_arch_on_archTail R hn hX Φ Nbad hInv hQ4 hab' hdeep
  exact ⟨m, n, X_init, Φ, Y, hn, hnotAF, hsub, hne, hYcl, hYinv, hYconn, hYAF⟩

/-- **T3 HEADLINE (UNCONDITIONAL)**: reduces `i4GeometryWR22 R` to the TWO remaining Stage 2 R23 leaves
(`I4BandRelPi1Leaf R` and `I4Stage2ArchFreeR23 R`), discharging `I4Stage1ArchFree R` completely! -/
theorem i4GeometryWR22_of_bandLeaf_stage2_R23 (R : OriginalRealization U) :
    I4BandRelPi1Leaf R → I4Stage2ArchFreeR23 R → i4GeometryWR22 R :=
  fun hBand hStage2 =>
    i4GeometryWR22_of_stage1_stage2_R23 R (i4Stage1ArchFree_holds R) hBand hStage2

/-- Anchored H1 assembly with Stage 1 + 1.5 completely discharged. -/
theorem h1Target_of_i3_stage2R23_i5 (R : OriginalRealization U)
    (h3 : i3GeometryW R) (hBand : I4BandRelPi1Leaf R) (hStage2 : I4Stage2ArchFreeR23 R)
    (h5 : i5GeometryW R) (hC : stagesMeetFrontier R) : H1Target R :=
  h1Target_of_i3_i4R23_i5 R h3 (i4Stage1ArchFree_holds R) hBand hStage2 h5 hC

/-- Ambient NON-VACUITY producer: every homotopy 4-sphere `M ≃ₕ Sphere4` produces an actual
`OriginalRealization U` with `I4Stage1ArchFree R` ALREADY PROVED and feeding `h1Target_of_i3_stage2R23_i5`. -/
theorem exists_anchored_h1Target_of_stage2R23
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
      ∃ hc : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M),
        let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
        ∃ U : Opens ({p}ᶜ : Set M), ∃ R : OriginalRealization U,
          InitialExhaustionMeetsSides R ∧ stagesMeetFrontier R ∧ I4Stage1ArchFree R ∧
            (i3GeometryW R → I4BandRelPi1Leaf R → I4Stage2ArchFreeR23 R →
              i5GeometryW R → H1Target R) := by
  obtain ⟨c, hc, U, R, init, meets, hasm⟩ := exists_anchored_r23_realization h p
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
  let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
  exact ⟨c, hc, U, R, init, meets, i4Stage1ArchFree_holds R,
    fun h3 hB hS2 h5 => hasm h3 (i4Stage1ArchFree_holds R) hB hS2 h5⟩

end Poincare4D.H1.Handle.I4C
