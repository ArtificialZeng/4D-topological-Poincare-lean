import H1Target
import H1NeatLevel

/-!
# §10 H1 — the one-handle neat-frontier sub-leaf and the I2–I5 sub-statements (FROZEN, LEAD-CL-H1-HANDLE)

Definitions and targets ONLY. Nothing here is proved; the original theorem is INCOMPLETE.
Freedman 1982, proof of Theorem 10.3, pp. 440–442 (F:3476–3536). See `SPEC.md`.

* `HandleSite X N mode`: a k-handle (k = 1, 2) for the neat closed set `X = {c ≤ ρ}`:
  a smooth embedded closed k-disk (the core) whose boundary sphere lies in `frontier X`,
  meeting it transversally (measured with `N.ρ`), with interior outside `X` (attach) or inside
  `interior X` (subtract), and lying in one stratum of `W U`: the interior of `W U` (away from
  the bottom and from the cap), the bottom `V`, or the top `V'` (half-handles of `(W,V)`, `(W,V')`).
* `HandleResult X N mode S O`: the result of the batch `S` of disjoint handles with support in the
  open set `O`: a closed tail with a `NeatFrontier`, equal to `X` outside `O`, containing (attach) or
  missing (subtract) the cores, with cocores, and with two strata-preserving strong deformation
  retractions of the trace (the region between the old and the new frontier): onto the old frontier
  plus the cores, and onto the new frontier plus the cocores. The framing is the prover's choice.
* `handleNeatTarget U mode`: every admissible batch, every open support, has a result.
* `AfterBatch`, `improvementGeometry`: the Freedman-specific geometry of I2–I5, phrased so that
  `improveTarget R k` follows from `handleNeatTarget` (module `H1HandleReduce`).
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The model k-disk lives in `ℝ^k`; the closed disk is `closedBall 0 1`. -/
abbrev Disk (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- Attaching a handle to the tail, or subtracting a handle from it. -/
inductive Mode
  | attach
  | subtract
  deriving DecidableEq

/-- Where the handle lives: in the interior of `W U` (away from the bottom `V` and the cap
`V'`), or as a half-handle along the bottom `V` or along the top `V'`. -/
inductive Stratum
  | interior
  | bottom
  | top
  deriving DecidableEq

variable (U) in
/-- The points of a stratum. -/
def stratumSet : Stratum → Set (W U)
  | .interior => (range (bottom (U : Set P)) ∪ range (top (U : Set P)))ᶜ
  | .bottom => range (bottom (U : Set P))
  | .top => range (top (U : Set P))

/-- Dimension of the cocore: `5 - k` for an interior handle of the 5-manifold `W U`,
`4 - k` for a half-handle (its cocore lies in the 4-dimensional stratum). -/
def cocoreDim : Stratum → ℕ → ℕ
  | .interior, k => 5 - k
  | .bottom, k => 4 - k
  | .top, k => 4 - k

/-- The side of `X` on which the open core lies. -/
def coreSide (X : Set (W U)) : Mode → Set (W U)
  | .attach => Xᶜ
  | .subtract => interior X

/-- Transversality of the core to the frontier at a boundary point `x` of the disk: the radial
derivative of `ρ ∘ core` is positive (attach: the core leaves `X`) or negative (subtract). -/
def Transverse {k : ℕ} (mode : Mode) (g : Disk k → ℝ) (x : Disk k) : Prop :=
  match mode with
  | .attach => 0 < fderiv ℝ g x x
  | .subtract => fderiv ℝ g x x < 0

/-- A k-handle site (k = 1, 2) for the neat set `X` with defining function `N`. -/
structure HandleSite (X : Set (W U)) (N : NeatFrontier U X) (mode : Mode) where
  k : ℕ
  one_le : 1 ≤ k
  le_two : k ≤ 2
  stratum : Stratum
  core : Disk k → W U
  smooth : ContMDiff 𝓘(ℝ, Disk k) nativeModel ∞ core
  injOn : InjOn core (closedBall 0 1)
  immersion : ∀ x ∈ closedBall (0 : Disk k) 1,
    Injective (mfderiv 𝓘(ℝ, Disk k) nativeModel core x)
  in_stratum : core '' closedBall 0 1 ⊆ stratumSet U stratum
  attaching : core '' sphere 0 1 ⊆ frontier X
  side : core '' ball 0 1 ⊆ coreSide X mode
  transverse : ∀ x ∈ sphere (0 : Disk k) 1, Transverse mode (N.ρ ∘ core) x

/-- The closed core disk of a site. -/
def HandleSite.disk {X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    (S : HandleSite X N mode) : Set (W U) :=
  S.core '' closedBall 0 1

/-- The trace of the move from `X` to `Y`: the closed region between the two frontiers
(`Y \ interior X` when attaching, `X \ interior Y` when subtracting). -/
def trace (mode : Mode) (X Y : Set (W U)) : Set (W U) :=
  match mode with
  | .attach => Y \ interior X
  | .subtract => X \ interior Y

/-- Old and new tail are nested in the direction of the move. -/
def Nested (mode : Mode) (X Y : Set (W U)) : Prop :=
  match mode with
  | .attach => X ⊆ Y
  | .subtract => Y ⊆ X

/-- The core is absorbed (attach: into the interior of the new tail) or removed (subtract). -/
def CoreDone (mode : Mode) (D Y : Set (W U)) : Prop :=
  match mode with
  | .attach => D ⊆ interior Y
  | .subtract => Disjoint D Y

variable (U) in
/-- A STRATA-PRESERVING STRONG DEFORMATION RETRACTION of `T` onto `S ⊆ T`: a homotopy of `T`
inside `T`, from the identity, fixing `S` pointwise, ending in `S`, keeping points of the bottom
`V` in `V` and points of the cap `V'` in `V'`. -/
def StratRetract (T S : Set (W U)) : Prop :=
  S ⊆ T ∧ ∃ H : C(unitInterval × T, W U),
    (∀ x : T, H (0, x) = x) ∧ (∀ t x, H (t, x) ∈ T) ∧ (∀ x : T, H (1, x) ∈ S) ∧
    (∀ t (x : T), (x : W U) ∈ S → H (t, x) = x) ∧
    (∀ t (x : T), (x : W U) ∈ range (bottom (U : Set P)) → H (t, x) ∈ range (bottom (U : Set P))) ∧
    (∀ t (x : T), (x : W U) ∈ range (top (U : Set P)) → H (t, x) ∈ range (top (U : Set P)))

/-- A cocore of dimension `m` for the new tail `Y`: a topologically embedded closed `m`-disk in
the trace `T`, with boundary sphere in the new frontier and interior off it, inside the stratum
of the handle and inside the support `O`. -/
structure Cocore (Y T O : Set (W U)) (m : ℕ) (s : Stratum) where
  map : Disk m → W U
  continuous : Continuous map
  injOn : InjOn map (closedBall 0 1)
  boundary : map '' sphere 0 1 ⊆ frontier Y
  inside : map '' ball 0 1 ⊆ T \ frontier Y
  in_stratum : map '' closedBall 0 1 ⊆ stratumSet U s
  in_support : map '' closedBall 0 1 ⊆ O

/-- THE RESULT of the batch `S` of handle moves with support `O`. -/
structure HandleResult (X : Set (W U)) (N : NeatFrontier U X) (mode : Mode) {j : ℕ}
    (S : Fin j → HandleSite X N mode) (O : Set (W U)) where
  tail : Set (W U)
  closed : IsClosed tail
  neat : NeatFrontier U tail
  outside : tail \ O = X \ O
  nested : Nested mode X tail
  core_done : ∀ i, CoreDone mode (S i).disk tail
  cocore : ∀ i, Cocore tail (trace mode X tail) O (cocoreDim (S i).stratum (S i).k) (S i).stratum
  retract_core : StratRetract U (trace mode X tail) (frontier X ∪ ⋃ i, (S i).disk)
  retract_cocore : StratRetract U (trace mode X tail)
    (frontier tail ∪ ⋃ i, (cocore i).map '' closedBall 0 1)

variable (U) in
/-- FROZEN COMMON SUB-LEAF (OPEN). Attaching (or subtracting) a finite batch of pairwise disjoint
k-handles (k = 1, 2) to a neat closed tail, along embedded attaching spheres in its frontier,
inside ANY prescribed open support, gives a new closed tail with a new regular defining function,
equal to the old tail outside the support, with the homotopy type of a handle move. -/
def handleNeatTarget (mode : Mode) : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X) (j : ℕ) (S : Fin j → HandleSite X N mode),
    Pairwise (fun i i' => Disjoint (S i).disk (S i').disk) →
    ∀ O : Set (W U), IsOpen O → (∀ i, (S i).disk ⊆ O) → Nonempty (HandleResult X N mode S O)

/-! ## Freedman-specific programs of handle moves -/

/-- A program of handle moves: given a band `B`, a neat closed tail `X`, and a goal `Q` on the
final tail, the program asserts that Freedman's geometry finds handle sites in `B` such that
every result satisfies `Q`. -/
abbrev Program (U : Opens P) :=
  Set (W U) → (X : Set (W U)) → NeatFrontier U X → ((Y : Set (W U)) → NeatFrontier U Y → Prop) → Prop

/-- One batch of handle moves of the given mode, of the allowed kinds, pairwise disjoint, with an
open support inside `B`; EVERY result of the batch satisfies `Q`. -/
def AfterBatch (mode : Mode) (allowed : Stratum → ℕ → Prop) : Program U :=
  fun B X N Q => ∃ (j : ℕ) (S : Fin j → HandleSite X N mode),
    (∀ i, allowed (S i).stratum (S i).k) ∧
    Pairwise (fun i i' => Disjoint (S i).disk (S i').disk) ∧
    ∃ O : Set (W U), IsOpen O ∧ (∀ i, (S i).disk ⊆ O) ∧ O ⊆ B ∧
      ∀ Res : HandleResult X N mode S O, Q Res.tail Res.neat

/-- Improvement `k+1` reduced to a program: for some level margin `d`, every closed neat tail with
the first `k` invariants lying above `level (m + d)` and containing `{f ≥ level h}` can be moved by
the program inside a band `(level m, level b)`, `b ≥ h`, to a tail with the first `k+1`
invariants (for the same parity index `n`). The margin is Freedman's "one level shallower"
(y1–y4; arcs in `V_{n-1}`, F:3481). -/
def improvementGeometry (R : OriginalRealization U) (k : ℕ) (prog : Program U) : Prop :=
  ∃ d : ℕ, ∀ m n : ℕ, 0 < n → ∀ (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
    InvUpTo k n X → X ⊆ {x | R.inputs.level (m + d) < R.function x} →
    ∀ h : ℕ, {x | R.inputs.level h ≤ R.function x} ⊆ X →
      ∃ b, h ≤ b ∧ prog (band R m b) X N (fun Y _ => InvUpTo (k+1) n Y)

/-- I2 (pp. 440–441, F:3476–3500): ONE batch of attached 1-handles (interior, or half-handles
along `V` / `V'`) makes both `π0(V_n) → π0(W_n)` and `π0(V'_n) → π0(W_n)` bijective. -/
def i2Geometry (R : OriginalRealization U) : Prop :=
  improvementGeometry R 1 (AfterBatch .attach (fun _ k => k = 1))

/-- I3 (p. 441, F:3501–3509): ONE batch of attached interior 2-handles (along the sub-disks of
the null-homotopies, made transverse to the frontier) kills `π1(W_n, V_n)` and `π1(W_n, V'_n)`. -/
def i3Geometry (R : OriginalRealization U) : Prop :=
  improvementGeometry R 2 (AfterBatch .attach (fun s k => s = .interior ∧ k = 2))

/-- I4 (pp. 441–442, F:3514–3529): ONE batch of subtracted 2-handles kills
`H2(W_n, Fr W_n ∪ V'_n)` (n odd) / `H2(W_n, Fr W_n ∪ V_n)` (n even). Any stratum is allowed.
DESIGN-OPEN: whether Freedman's subtracted handles may have attaching circles in `V'_n` (not in
`Fr W_n`); such handles are NOT `HandleSite`s (SPEC §4.3). -/
def i4Geometry (R : OriginalRealization U) : Prop :=
  improvementGeometry R 3 (AfterBatch .subtract (fun _ k => k = 2))

/-- I5 (p. 442, F:3530–3536): a back-and-forth trade, ONE batch of attached interior 2-handles,
then (sites chosen after seeing the result) ONE batch of subtracted interior 2-handles, makes
every component of the frontier simply connected and keeps the first four invariants. -/
def i5Geometry (R : OriginalRealization U) : Prop :=
  improvementGeometry R 4 (fun B X N Q =>
    AfterBatch .attach (fun s k => s = .interior ∧ k = 2) B X N (fun Y NY =>
      AfterBatch .subtract (fun s k => s = .interior ∧ k = 2) B Y NY Q))

end Poincare4D.H1.Handle
