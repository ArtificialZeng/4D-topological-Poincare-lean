import I4SStage2Reduction
import H1FNonContainment
import I2CClosure
import H1FAnchoredRealization
import HNFCFinal

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4S
open Poincare4D.H1 Poincare4D.H1.Handle I4C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Instantiate the actual preceding stage once I3 is supplied. Both earlier
improvements and the side-meeting condition are already supplied on this R. -/
theorem actual_anchored_stage_three (R : OriginalRealization U)
    (h3 : i3GeometryW (H1F.anchoredOriginalRealization R)) :
    let S := H1F.anchoredOriginalRealization R
    ∃ T : ProtectedTails S, T.Cumulative 3 ∧
      ∀ n, 0 < n → ComponentsMeetFrontier U (minusSide n) (T.tail n) := by
  let S := H1F.anchoredOriginalRealization R
  obtain ⟨T₁,h₁⟩ := improve_step (improveTarget_zero_holds S) (stage0 S) (stage0_cumulative S)
  obtain ⟨T₂,h₂⟩ := improve_step
    (improveTarget_one_of_W S (handleNeatTargetR2_holds .attach) (H1I2.R16.i2GeometryW_holds S)) T₁ h₁
  obtain ⟨T₃,hT₃⟩ := improve_step (improveTarget_two_of_W S (handleNeatTargetR2_holds .attach) h3) T₂ h₂
  exact ⟨T₃,hT₃,H1F.anchoredOriginalRealization_stagesMeetFrontier R T₃⟩

/-- Every weak sequence in this scope has an actual terminal result, because
the checked handle supplier gives a result for each selected batch. -/
theorem exists_result_of_iterProg_stepW {allowed : Mode → Placement → ℕ → Prop}
    {B : Set (W U)} {Q : ∀ X : Set (W U), NeatFrontier U X → Prop} :
    ∀ (L : ℕ) (X : Set (W U)) (N : NeatFrontier U X),
      iterProg (stepW allowed) L B X N Q → ∃ Y NY, Q Y NY := by
  intro L
  induction L with
  | zero => intro X N h; exact ⟨X,N,h⟩
  | succ L ih =>
    intro X N h
    obtain ⟨mode,j,S,_,hDis,O,hO,hSO,_,hAll⟩ := h
    obtain ⟨Res⟩ := handleNeatTargetR2_holds mode X N j S hDis O hO hSO
    exact ih Res.tail Res.neat (hAll Res)

/-- The exact Stage 2 input is produced on an anchored realization by the
actual preceding stage and Stage 1.5. The open inputs here are explicit. -/
theorem actual_anchored_stage2_input (R : OriginalRealization U)
    (h3 : i3GeometryW (H1F.anchoredOriginalRealization R))
    (hStage1 : I4Stage1ArchFree (H1F.anchoredOriginalRealization R))
    (hBand : I4BandRelPi1Leaf (H1F.anchoredOriginalRealization R)) :
    let S := H1F.anchoredOriginalRealization R
    ∀ m : ℕ, ∃ (n b₂ r : ℕ) (Y : Set (W U)) (_NY : NeatFrontier U Y),
      0 < n ∧ IsClosed Y ∧ Y ⊆ {x | S.inputs.level m < S.function x} ∧
      InvUpTo 3 n Y ∧ ComponentsMeetFrontier U (minusSide n) Y ∧
      FrontierComponentsMeetSide U (minusSide n) Y ∧ H2GenBound n r Y ∧ Stage2BandState S m n b₂ Y := by
  dsimp only
  let S := H1F.anchoredOriginalRealization R
  intro m
  obtain ⟨T,hT,hMeet⟩ := actual_anchored_stage_three R h3
  obtain ⟨d,hBd⟩ := hBand
  let n := m+d+1
  have hn : 0 < n := by omega
  let X := T.tail n
  let N := T.neat n hn
  let h := T.provenance.hi n
  have hmono : StrictMono S.inputs.level :=
    strictMono_nat_of_lt_succ (fun j => (S.inputs.lower j).trans (S.inputs.upper j))
  have hLo : m+d ≤ T.provenance.lo n := by
    have h3n := H1F.three_mul_le_lo S T n
    omega
  have hAbove : X ⊆ {x | S.inputs.level (m+d) < S.function x} := fun x hx =>
    (hmono.monotone hLo).trans_lt (T.provenance.above hn hx)
  have hAb₀ : X ⊆ {x | S.inputs.level m < S.function x} := fun x hx =>
    (hmono.monotone (Nat.le_add_right m d)).trans_lt (hAbove hx)
  have hDeep : originalTail S h ⊆ X := fun x hx => T.provenance.deep hn hx
  obtain ⟨b₁,r,L,hb₁,h1⟩ := hStage1 m n hn X N (T.closed n) (hT n hn) (hMeet n hn)
    hAb₀ h hDeep
  have hDeep₁ : originalTail S b₁ ⊆ X := fun x hx => hDeep ((hmono.monotone hb₁).trans hx)
  obtain ⟨b₂,hb₂,hBP⟩ := hBd m n hn X N (T.closed n) (hT n hn) hAbove b₁ hDeep₁
  obtain ⟨Y,NY,hY,hYX,hFront,_,hInv,hQ,hF,hAF,hGen,hDeepY,hReturn⟩ :=
    exists_result_of_iterProg_stepW L X N h1
  exact ⟨n,b₂,r,Y,NY,hn,hY,hYX.trans hAb₀,hInv,hQ,hF,hGen,
    stage2BandState_of_r23_input S hb₂ hFront hDeepY hAF (hReturn b₂ hb₂ hBP)⟩

end Poincare4D.H1.Handle.I4S
