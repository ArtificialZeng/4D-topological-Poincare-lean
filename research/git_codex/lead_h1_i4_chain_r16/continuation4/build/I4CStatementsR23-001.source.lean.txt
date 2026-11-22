import I4CFrontierPi0
import I4CStage2Reduction
import I3CAdmitted

/-!
# R23 Frozen Statements: Arch-Free Stage 1 + Single-Move Hurewicz-Free Stage 2 (`I4CStatementsR23`)

Definitions and frozen leaf statements ONLY (no proof of open leaves).
Supersedes the refuted `I4GeneratorBatchConnected`, `I4RealizeRelDisk`, `I4SingleKillConnected`,
and multi-handle `I4PreservesInv123` (`j ≥ 2` without disjoint cocores), per the independent review
and lead decision (Continuation 4):
1. `I4ArchFree s X`: injectivity of `π₀(frontier X ∩ sideSet U s) → π₀(frontier X)`.
2. `I4Stage1ArchFree R`: Stage 1 + 1.5 achieving `FrontierComponentsMeetSide` and `I4ArchFree`
   via single moves in `band R m b₁` (NO `∃ b` before `∀ X`), tracking `H2GenBound`.
3. `I4SingleMovePreservesInv3 R`: preservation stated for single moves (`j = 1`) ONLY.
4. `I4Stage2ArchFreeR23 R`: Stage 2 single-move contract WITH `I4ArchFree`, `H2GenBound`, and
   `BandRelPi1From` (NO `∃ b` before `∀ X`, NO degenerate unbounded-rank input).
5. `I4NullLoopInteriorCollar U`: the minimal Hurewicz-free collar leaf feeding
   `DGP.diskGeneralPosition_holds`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff Classical

namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## 1. Arch-free frontier condition & generator bound -/

/-- The corner stratum `frontier X ∩ sideSet U s` (a closed 3-manifold for neat compact-frontier `X`). -/
def frontierSide (s : Side) (X : Set (W U)) : Set (W U) :=
  frontier X ∩ sideSet U s

/-- Continuous inclusion `frontier X ∩ sideSet U s ↪ frontier X`. -/
def inclFrontierSide (s : Side) (X : Set (W U)) : C(frontierSide s X, frontier X) :=
  ⟨fun x => ⟨x.val, x.property.1⟩, continuous_subtype_val.subtype_mk _⟩

/-- Arch-free condition (R23): `π₀(frontier X ∩ sideSet U s) → π₀(frontier X)` is INJECTIVE.
Rules out multi-foot arches (which refuted `I4GeneratorBatchConnected` and `I4RealizeRelDisk`). -/
def I4ArchFree (s : Side) (X : Set (W U)) : Prop :=
  Function.Injective (ccMap (inclFrontierSide s X))

/-- Explicit finite generator bound on `H₂(Y, ∂⁻_n Y; ℤ)` (prevents degenerate arbitrarily high-rank
subtails inside a fixed band). -/
def H2GenBound (n r : ℕ) (Y : Set (W U)) : Prop :=
  ∃ s : Finset (integralRelativeHomology 2 (minusBoundary n Y)),
    s.card ≤ r ∧ Submodule.span ℤ (s : Set (integralRelativeHomology 2 (minusBoundary n Y))) = ⊤

/-- Band-local `Inv3` property: every path in `Y ∩ B₁` between points of `Y ∩ B₁ ∩ sideSet U s`
is homotopic rel endpoints inside `Y ∩ B₂` to a path in `Y ∩ B₂ ∩ sideSet U s`. -/
def BandRelPi1From (s : Side) (B₁ B₂ Y : Set (W U)) : Prop :=
  B₁ ⊆ B₂ ∧
  ∀ (x y : (Y ∩ B₁ ∩ sideSet U s : Set (W U)))
    (γ : Path (⟨x.val, x.property.1⟩ : (Y ∩ B₁ : Set (W U))) ⟨y.val, y.property.1⟩),
    ∃ (hB : B₁ ⊆ B₂) (δ : Path (⟨x.val, ⟨x.property.1.1, hB x.property.1.2⟩, x.property.2⟩ :
        (Y ∩ B₂ ∩ sideSet U s : Set (W U)))
      ⟨y.val, ⟨y.property.1.1, hB y.property.1.2⟩, y.property.2⟩),
      Path.Homotopic
        (γ.map (continuous_subtype_val.subtype_mk fun z => ⟨z.property.1, hB z.property.2⟩ :
          Continuous (fun z : (Y ∩ B₁ : Set (W U)) =>
            (⟨z.val, z.property.1, hB z.property.2⟩ : (Y ∩ B₂ : Set (W U))))))
        (δ.map (continuous_subtype_val.subtype_mk fun z => z.property.1 :
          Continuous (fun z : (Y ∩ B₂ ∩ sideSet U s : Set (W U)) =>
            (⟨z.val, z.property.1⟩ : (Y ∩ B₂ : Set (W U))))))

/-! ## 2. Stage 1 + 1.5 target (proved unconditionally in T2) -/

/-- Stage 1 + 1.5 (R23): from any `InvUpTo 3` tail with `ComponentsMeetFrontier`, reach a closed
neat subtail `Y ⊆ X` inside a band `band R m b₁` (chosen AFTER `∀ X`) achieving BOTH
`FrontierComponentsMeetSide` and `I4ArchFree`, preserving `InvUpTo 3`, `ComponentsMeetFrontier`,
`{level b₁ ≤ f} ⊆ Y`, `Y \ band R m b₁ = X \ band R m b₁`, and a uniform `H₂` generator bound `r`
(plus preserving `BandRelPi1From` for any enclosing `b₂ ≥ b₁`). -/
def I4Stage1ArchFree (R : OriginalRealization U) : Prop :=
  ∀ m n : ℕ, 0 < n → ∀ (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
    InvUpTo 3 n X → ComponentsMeetFrontier U (minusSide n) X →
    X ⊆ {x | R.inputs.level m < R.function x} →
    ∀ h : ℕ, {x | R.inputs.level h ≤ R.function x} ⊆ X →
      ∃ b₁ r L₁ : ℕ, h ≤ b₁ ∧ iterProg (stepW i4AllowedR22) L₁ (band R m b₁) X N
        (fun Y _ => IsClosed Y ∧ Y ⊆ X ∧ frontier Y ⊆ band R m b₁ ∧
          Y \ band R m b₁ = X \ band R m b₁ ∧
          InvUpTo 3 n Y ∧ ComponentsMeetFrontier U (minusSide n) Y ∧
          FrontierComponentsMeetSide U (minusSide n) Y ∧
          I4ArchFree (minusSide n) Y ∧
          H2GenBound n r Y ∧
          {x | R.inputs.level b₁ ≤ R.function x} ⊆ Y ∧
          ∀ b₂, b₁ ≤ b₂ → BandRelPi1From (minusSide n) (band R m b₁) (band R m b₂) X →
            BandRelPi1From (minusSide n) (band R m b₁) (band R m b₂) Y)

/-! ## 3. Single-move preservation (`j = 1` only) -/

/-- Single-move `InvUpTo 3` preservation for `.interior` (`k ∈ {1, 2}`) and `.half` (`k = 1`).
Replaces the batch `j ≥ 2` leaf `I4PreservesInv123`. -/
def I4SingleMovePreservesInv3 (R : OriginalRealization U) : Prop :=
  ∀ {m n b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}, IsClosed X →
    ∀ {S : Fin 1 → HandleSiteR2 X N .subtract},
      ((S 0).placement = .interior ∨ ((S 0).placement = .half (minusSide n) ∧ (S 0).k = 1)) →
      ∀ {O : Set (W U)}, O ⊆ band R m b →
      ∀ (Res : HandleResultR2 X N .subtract S O), InvUpTo 3 n X → InvUpTo 3 n Res.tail

/-! ## 4. Stage 2 single-move contract WITH `I4ArchFree` (NO `∃ b` before `∀ X`) -/

/-- Band-local `Inv3` existence leaf (AFTER `∀ X` and `∀ b₁`, NO `∃ b` before `∀ X`):
for any fixed neat closed `InvUpTo 3` tail `X` and band level `b₁`, there exists `b₂ ≥ b₁` such
that all relative `π₁` homotopies of `X ∩ band R m b₁` to `sideSet U (minusSide n)` lie in `band R m b₂`. -/
def I4BandRelPi1Leaf (R : OriginalRealization U) : Prop :=
  ∃ d : ℕ, ∀ m n : ℕ, 0 < n → ∀ (X : Set (W U)) (_N : NeatFrontier U X), IsClosed X →
    InvUpTo 3 n X → X ⊆ {x | R.inputs.level (m + d) < R.function x} →
    ∀ b₁ : ℕ, {x | R.inputs.level b₁ ≤ R.function x} ⊆ X →
      ∃ b₂ : ℕ, b₁ ≤ b₂ ∧ BandRelPi1From (minusSide n) (band R m b₁) (band R m b₂) X

/-- Stage 2 single-move contract (R23): given ANY fixed band `band R m b₂` (`b₁ ≤ b₂`) and
rank bound `r`, drives ANY closed neat arch-free `InvUpTo 3` tail `Y` with `frontier Y ⊆ band R m b₁`,
`H2GenBound n r Y`, and `BandRelPi1From (minusSide n) (band R m b₁) (band R m b₂) Y` to `InvUpTo 4 n`
in a uniform number of single moves inside `band R m b₂` (NO `∃ b` before `∀ X`!). -/
def I4Stage2ArchFreeR23 (R : OriginalRealization U) : Prop :=
  ∀ (m n b₁ b₂ r : ℕ), 0 < n → b₁ ≤ b₂ →
    ∃ L₂ : ℕ, ∀ (Y : Set (W U)) (NY : NeatFrontier U Y), IsClosed Y →
      Y ⊆ {x | R.inputs.level m < R.function x} →
      frontier Y ⊆ band R m b₁ →
      {x | R.inputs.level b₁ ≤ R.function x} ⊆ Y →
      InvUpTo 3 n Y → ComponentsMeetFrontier U (minusSide n) Y →
      FrontierComponentsMeetSide U (minusSide n) Y →
      I4ArchFree (minusSide n) Y →
      H2GenBound n r Y →
      BandRelPi1From (minusSide n) (band R m b₁) (band R m b₂) Y →
      iterProg (stepW i4AllowedR22) L₂ (band R m b₂) Y NY (fun Z _ => InvUpTo 4 n Z)

/-! ## 5. Minimal Hurewicz-free geometric collar leaf (for T3 + `DGP.diskGeneralPosition_holds`) -/

variable (U) in
/-- Minimal Hurewicz-free collar leaf (R23): given ONE continuous 2-disk `g : D² → X ∩ O` with
boundary loop `g|_{S¹}` in `frontier X ∩ O` (open `O ⊆ interiorStratum U`), smooth an embedded
transverse collar around a homotopic loop in `frontier X ∩ O` to produce an
`I3C.InteriorDiskRequest O X N .subtract` (which `DGP.diskGeneralPosition_holds` upgrades directly
to a smooth `.interior` 2-handle via `admittedInteriorGeneralPosition_of_diskGeneralPosition`). -/
def I4NullLoopInteriorCollar : Prop :=
  ∀ (X O : Set (W U)) (N : NeatFrontier U X), IsClosed X →
    IsOpen O → O ⊆ interiorStratum U →
    ∀ (g : C(closedBall (0 : Disk 2) 1, X))
      (_hgO : ∀ z : closedBall (0 : Disk 2) 1, (g z).val ∈ O)
      (hgF : ∀ z : closedBall (0 : Disk 2) 1, z.val ∈ sphere (0 : Disk 2) 1 → (g z).val ∈ frontier X),
      ∃ Q : InteriorDiskRequest O X N .subtract,
        let gS : C(sphere (0 : Disk 2) 1, frontier X) :=
          ⟨fun z => ⟨(g ⟨z.val, sphere_subset_closedBall z.property⟩).val, hgF _ z.property⟩,
            (continuous_subtype_val.comp (g.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _⟩
        let qS : C(sphere (0 : Disk 2) 1, frontier X) :=
          ⟨fun z => ⟨Q.seed z.val, Q.attaching z.property⟩,
            (Q.continuous.comp continuous_subtype_val).subtype_mk _⟩
        gS.Homotopic qS

end Poincare4D.H1.Handle.I4C
