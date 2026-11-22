import H1HandleTargetR2
import Mathlib.Topology.Connected.Clopen

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap BigOperators

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Based loops are transported only within their actual frontier component. -/
def transportedLoops {A : Type} [TopologicalSpace A] {j : ℕ}
    (base : Fin j → A) (loops : ∀ i, FundamentalGroup A (base i))
    (x : A) : Set (FundamentalGroup A x) :=
  {g | ∃ i, ∃ p : Path (base i) x, FundamentalGroup.fundamentalGroupMulEquivOfPath p
    (loops i) = g}

/-- A single finite set of marked loops for all the frontier components. -/
structure LoopFamily (A : Type) [TopologicalSpace A] where
  count : ℕ
  base : Fin count → A
  loop : ∀ i, Path (base i) (base i)
  generates : ∀ x, Subgroup.normalClosure
    (transportedLoops base (fun i => .fromPath (.mk (loop i))) x) = ⊤

def LoopFamily.ambient {X : Set (W U)} (G : LoopFamily (frontier X)) (i : Fin G.count) :
    Path (G.base i).val (G.base i).val :=
  (G.loop i).map continuous_subtype_val

variable (U) in
/-- I5a, finite generation at every actual basepoint, before moving marks off the sides. -/
def compactFrontierFGTarget : Prop :=
  ∀ (X : Set (W U)) (_ : NeatFrontier U X), IsCompact (frontier X) →
    ∀ x : frontier X, ∃ s : Finset (FundamentalGroup (frontier X) x),
      Subgroup.closure (s : Set (FundamentalGroup (frontier X) x)) = ⊤

variable (U) in
/-- Collect finite generators over the components and represent them by interior loops. -/
def interiorLoopFamilyTarget : Prop :=
  ∀ (X : Set (W U)) (_ : NeatFrontier U X), IsCompact (frontier X) →
    (∀ x : frontier X, ∃ s : Finset (FundamentalGroup (frontier X) x),
      Subgroup.closure (s : Set (FundamentalGroup (frontier X) x)) = ⊤) →
    ∃ G : LoopFamily (frontier X), ∀ i t, G.ambient i t ∈ interiorStratum U

/-- The I5b end-control input uses the additive margin in the literal program. -/
def ambientContractionsTarget (R : OriginalRealization U) : Prop :=
  ∀ m h : ℕ, ∀ (X : Set (W U)), IsClosed X →
    X ⊆ {w | R.inputs.level (m + 1) < R.function w} →
    ∀ G : LoopFamily (frontier X), ∃ b : ℕ, h ≤ b ∧
      ∃ F : ∀ i, (G.ambient i).Homotopy (.refl (G.base i).val),
        ∀ i z, F i z ∈ band R m b

/-- A transverse filling disk and its interior frontier intersections. -/
def innerLevel {X : Set (W U)} (N : NeatFrontier U X) (f : Disk 2 → W U) :=
  {z : Disk 2 | z ∈ ball 0 1 ∧ N.ρ (f z) = N.c}

structure FrontierDisk (B X : Set (W U)) (N : NeatFrontier U X) where
  core : Disk 2 → W U
  smooth : ContMDiff 𝓘(ℝ, Disk 2) nativeModel ∞ core
  injOn : InjOn core (closedBall 0 1)
  immersion : ∀ z ∈ closedBall 0 1, Injective (mfderiv 𝓘(ℝ, Disk 2) nativeModel core z)
  in_band_interior : core '' closedBall 0 1 ⊆ B ∩ interiorStratum U
  attaching : core '' sphere 0 1 ⊆ frontier X
  regular : ∀ z ∈ closedBall 0 1, N.ρ (core z) = N.c → fderiv ℝ (N.ρ ∘ core) z ≠ 0
  finitely_many : Finite (ConnectedComponents (innerLevel N core))

abbrev CircleSource := sphere (0 : Disk 2) 1

def diskBoundary {X : Set (W U)} (f : Disk 2 → W U) (hf : Continuous f)
    (h : f '' CircleSource ⊆ frontier X) : C(CircleSource, frontier X) :=
  ⟨fun z => ⟨f z, h (mem_image_of_mem f z.property)⟩,
    (hf.comp continuous_subtype_val).subtype_mk _⟩

def boundaryLoops {X : Set (W U)} (f : C(CircleSource, frontier X))
    (x : frontier X) : Set (FundamentalGroup (frontier X) x) :=
  {g | ∃ z, ∃ a : FundamentalGroup CircleSource z, ∃ p : Path (f z) x,
    FundamentalGroup.fundamentalGroupMulEquivOfPath p (FundamentalGroup.map f z a) = g}

def FrontierDisk.boundary {B X : Set (W U)} {N : NeatFrontier U X}
    (D : FrontierDisk B X N) : C(CircleSource, frontier X) :=
  diskBoundary D.core D.smooth.continuous D.attaching

structure DiskFamily (B X : Set (W U)) (N : NeatFrontier U X) where
  count : ℕ
  disk : Fin count → FrontierDisk B X N
  disjoint : Pairwise (fun i j => Disjoint
    ((disk i).core '' closedBall 0 1) ((disk j).core '' closedBall 0 1))
  generates : ∀ x, Subgroup.normalClosure (⋃ i, boundaryLoops (disk i).boundary x) = ⊤

/-- One unit for each marked boundary and one for each inner contour. -/
def DiskFamily.cost {B X : Set (W U)} {N : NeatFrontier U X} (D : DiskFamily B X N) : ℕ :=
  D.count + ∑ i, Nat.card (ConnectedComponents (innerLevel N (D.disk i).core))

variable (U) in
/-- Relative interior displacement and global general position for a finite filling family.
Incoming marks must survive as free homotopy classes of the resulting boundary maps. -/
def initialDiskFamilyTarget : Prop :=
  ∀ (B X : Set (W U)) (_ : IsOpen B) (N : NeatFrontier U X)
    (G : LoopFamily (frontier X)), (∀ i t, G.ambient i t ∈ interiorStratum U) →
    (∀ i, ∃ F : (G.ambient i).Homotopy (.refl (G.base i).val), ∀ z, F z ∈ B) →
    ∃ D : DiskFamily B X N, ∀ x,
      transportedLoops G.base (fun i => .fromPath (.mk (G.loop i))) x ⊆
        ⋃ i, boundaryLoops (D.disk i).boundary x

/-- A fixed-dimension site, so the group calculation uses the literal attaching circle. -/
structure InteriorTwoCore (X : Set (W U)) (N : NeatFrontier U X) (mode : Mode) where
  core : Disk 2 → W U
  smooth : ContMDiff 𝓘(ℝ, Disk 2) nativeModel ∞ core
  injOn : InjOn core (closedBall 0 1)
  immersion : ∀ z ∈ closedBall 0 1, Injective (mfderiv 𝓘(ℝ, Disk 2) nativeModel core z)
  in_stratum : core '' closedBall 0 1 ⊆ interiorStratum U
  attaching : core '' sphere 0 1 ⊆ frontier X
  side : core '' (closedBall 0 1 \ sphere 0 1) ⊆ coreSide X mode
  transverse : ∀ z ∈ sphere 0 1, Transverse mode (N.ρ ∘ core) z

def InteriorTwoCore.site {X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    (D : InteriorTwoCore X N mode) : HandleSiteR2 X N mode :=
  ⟨2, by decide, by decide, .interior, D.core, D.smooth, D.injOn, D.immersion,
    D.in_stratum, D.attaching, D.side, D.transverse, trivial⟩

structure TradeMove (B X : Set (W U)) (N : NeatFrontier U X) (mode : Mode) where
  core : InteriorTwoCore X N mode
  support : Set (W U)
  open_support : IsOpen support
  contains_core : core.site.disk ⊆ support
  within : support ⊆ B ∩ interiorStratum U

def TradeMove.sites {B X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    (M : TradeMove B X N mode) : Fin 1 → HandleSiteR2 X N mode := fun _ => M.core.site

abbrev TradeMove.Result {B X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    (M : TradeMove B X N mode) := HandleResultR2 X N mode M.sites M.support

def pi1Surj {Z : Type} [TopologicalSpace Z] (A T : Set Z) (h : A ⊆ T) : Prop :=
  (∀ y : T, ∃ x : A, Joined (inc A T h x) y) ∧
  (∀ x y : A, Joined (inc A T h x) (inc A T h y) → Joined x y) ∧
  ∀ x : A, Surjective (FundamentalGroup.map (inc A T h) x)

def frontierTradePi1 {B X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    (M : TradeMove B X N mode) (Res : M.Result) : Prop :=
  let T := trace mode X Res.tail
  ∃ (hX : frontier X ⊆ T) (hY : frontier Res.tail ⊆ T),
    pi1Surj (frontier X) T hX ∧ Pi1Iso (frontier Res.tail) T hY ∧
      ∀ x, (FundamentalGroup.map (inc (frontier X) T hX) x).ker =
        Subgroup.normalClosure
          (boundaryLoops (diskBoundary M.core.core M.core.smooth.continuous M.core.attaching) x)

variable (U) in
def frontierTradePi1Target : Prop :=
  ∀ (B X : Set (W U)) (N : NeatFrontier U X) (mode : Mode)
    (M : TradeMove B X N mode) (Res : M.Result), frontierTradePi1 M Res

def tailTradePi1 (mode : Mode) (X Y : Set (W U)) : Prop :=
  match mode with
  | .attach => ∃ h : X ⊆ Y, pi1Surj X Y h
  | .subtract => ∃ h : Y ⊆ X, Pi1Iso Y X h

variable (U) in
def tailTradePi1Target : Prop :=
  ∀ (B X : Set (W U)) (N : NeatFrontier U X) (mode : Mode)
    (M : TradeMove B X N mode) (Res : M.Result), tailTradePi1 mode X Res.tail

variable (U) in
/-- The local relative homology transfer needs both the trace pair and the actual parity side. -/
def inv4TradeTarget : Prop :=
  ∀ (n : ℕ) (B X : Set (W U)) (N : NeatFrontier U X) (mode : Mode)
    (M : TradeMove B X N mode) (Res : M.Result), Inv4 n X → Inv4 n Res.tail

variable (U) in
/-- The highest-risk step: innermost-disk selection and replacement for every result.
One band and one natural rank work for the entire adaptive sequence. -/
def rankedTradeTarget : Prop :=
  ∀ (B X : Set (W U)) (_ : IsOpen B) (N : NeatFrontier U X)
    (D : DiskFamily B X N), 0 < D.cost →
    ∃ mode, ∃ M : TradeMove B X N mode, ∀ Res : M.Result,
      frontierTradePi1 M Res →
        ∃ D' : DiskFamily B Res.tail Res.neat, D'.cost < D.cost

variable (U) in
/-- I5d below the relative H₂ calculation. A bounded band supplies compact change. -/
def inv123TradeTarget : Prop :=
  ∀ (n : ℕ) (B X : Set (W U)) (_ : IsCompact (closure B))
    (N : NeatFrontier U X) (mode : Mode) (M : TradeMove B X N mode) (Res : M.Result),
      tailTradePi1 mode X Res.tail →
      InvUpTo 4 n X → Inv1 Res.tail ∧ Inv2 Res.tail ∧ Inv3 Res.tail

end Poincare4D.H1.Handle.I5X
