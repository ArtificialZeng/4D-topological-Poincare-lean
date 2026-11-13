import H1HandleReduce

/-!
# §10 H1 handle sub-leaf, REVISION 2 (FROZEN, LEAD-CL-H1-HANDLE r2) — answers review R1–R4

Definitions and targets ONLY. Original theorem INCOMPLETE. `H1HandleTarget` (r1) is not edited;
it is superseded by this module. Freedman 1982 pp. 440–442, F:3462–3536.

* Placements: `interior`; `half s` (core inside the stratum `V_s`, the (5,4) handle pairs of
  F:3495); `mixed s` (core a HALF-disk, curved arc in `Fr X`, flat face in `V_s`, crossing the
  corner transversally: I4's attaching circles in `Fr ∪ V'_n`, F:3510–3515; I3's Δ along `V_{n−1}`,
  F:3504–3505).
* R1: cocores per placement — interior: a (5−k)-disk; half: a (5−k)-dimensional HALF-disk whose
  flat face lies in `V_s` (review F1.2/F1.3); mixed: a (5−k)-disk inside `V_s` (the dual of the
  (k−1)-handle that the face adds to `X ∩ V_s`).
* R3/R5: programs are finite sequences of batches, each chosen after the previous result; the
  official batch step `AfterBatchR2` contains `Nonempty` of a result (no vacuous discharge, review F2);
  `AfterBatchW` is the weak (∀-only) step, usable together with `handleNeatTargetR2`.
* R4: `HandleModel` (explicit model charts and normal form), `handleModelExistsTarget` (HA0),
  `handleNeatModelTarget` (HA1), `modelRetractTarget` (HA2a), `handleGlueTarget` (HA2b).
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

/-! ## Placements -/

inductive Side
  | bottom
  | top
  deriving DecidableEq

inductive Placement
  | interior
  | half (s : Side)
  | mixed (s : Side)
  deriving DecidableEq

variable (U) in
/-- `V` (bottom) or `V'` (top). -/
def sideSet : Side → Set (W U)
  | .bottom => range (bottom (U : Set P))
  | .top => range (top (U : Set P))

variable (U) in
/-- The interior stratum of `W U` (off `V ∪ V'`). -/
def interiorStratum : Set (W U) := stratumSet U .interior

/-- First coordinate (0 if the space is 0-dimensional). -/
def fc {k : ℕ} (x : Disk k) : ℝ := if h : 0 < k then x ⟨0, h⟩ else 0

/-- Domain of the core: the closed unit disk, or (mixed) the half-disk `fc ≥ 0`. -/
def coreDom (p : Placement) (k : ℕ) : Set (Disk k) :=
  match p with
  | .mixed _ => closedBall 0 1 ∩ {x | 0 ≤ fc x}
  | _ => closedBall 0 1

/-- The part of the core boundary attached in `Fr X`. -/
def attachArc (p : Placement) (k : ℕ) : Set (Disk k) :=
  match p with
  | .mixed _ => sphere 0 1 ∩ {x | 0 ≤ fc x}
  | _ => sphere 0 1

/-- The flat face of a mixed core (mapped into `V_s`); empty otherwise. -/
def coreFace (p : Placement) (k : ℕ) : Set (Disk k) :=
  match p with
  | .mixed _ => closedBall 0 1 ∩ {x | fc x = 0}
  | _ => ∅

/-- Where the core lies, by placement. -/
def CoreStratum (p : Placement) {k : ℕ} (core : Disk k → W U) : Prop :=
  match p with
  | .interior => core '' coreDom p k ⊆ interiorStratum U
  | .half s => core '' coreDom p k ⊆ sideSet U s
  | .mixed s => core '' (coreDom p k \ coreFace p k) ⊆ interiorStratum U ∧
      core '' coreFace p k ⊆ sideSet U s

/-- A tangent vector at `w` is NOT tangent to the stratum `V_s`. -/
def NotTangent (s : Side) (v : Euclidean4 × EuclideanSpace ℝ (Fin 1)) (w : W U) : Prop :=
  match s with
  | .bottom => ∀ q : P, bottom (U : Set P) q = w →
      v ∉ range (mfderiv 𝓘(ℝ,Euclidean4) nativeModel (bottom (U : Set P)) q)
  | .top => ∀ u : U, top (U : Set P) u = w →
      v ∉ range (mfderiv 𝓘(ℝ,Euclidean4) nativeModel (fun q : U => top (U : Set P) q) u)

/-- Transversality of a mixed core to its stratum along the face (the inward normal `e₀`). -/
def FaceTransverse (p : Placement) {k : ℕ} (core : Disk k → W U) : Prop :=
  match p with
  | .mixed s => ∀ x ∈ coreFace p k, ∀ h : 0 < k,
      NotTangent s (mfderiv 𝓘(ℝ, Disk k) nativeModel core x (EuclideanSpace.single ⟨0, h⟩ 1)) (core x)
  | _ => True

/-- A k-handle site (k = 1, 2), revision 2. -/
structure HandleSiteR2 (X : Set (W U)) (N : NeatFrontier U X) (mode : Mode) where
  k : ℕ
  one_le : 1 ≤ k
  le_two : k ≤ 2
  placement : Placement
  core : Disk k → W U
  smooth : ContMDiff 𝓘(ℝ, Disk k) nativeModel ∞ core
  injOn : InjOn core (coreDom placement k)
  immersion : ∀ x ∈ coreDom placement k, Injective (mfderiv 𝓘(ℝ, Disk k) nativeModel core x)
  in_stratum : CoreStratum placement core
  attaching : core '' attachArc placement k ⊆ frontier X
  side : core '' (coreDom placement k \ attachArc placement k) ⊆ coreSide X mode
  transverse : ∀ x ∈ attachArc placement k, Transverse mode (N.ρ ∘ core) x
  face_transverse : FaceTransverse placement core

def HandleSiteR2.disk {X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    (S : HandleSiteR2 X N mode) : Set (W U) :=
  S.core '' coreDom S.placement S.k

/-! ## Cocores (R1) and results -/

/-- Cocore parameter space, of dimension `5 − k`. -/
abbrev CD (k : ℕ) := Disk (4 - k) × ℝ

/-- Cocore domain: closed (sup-norm) unit ball; for a half-handle the half `q.2 ≥ 0`. -/
def cocoreDom (p : Placement) (k : ℕ) : Set (CD k) :=
  match p with
  | .half _ => closedBall 0 1 ∩ {q | 0 ≤ q.2}
  | _ => closedBall 0 1

/-- Where the cocore lies: interior — off `V ∪ V'`; half — flat face `q.2 = 0` in `V_s`, the rest
off `V ∪ V'`; mixed — inside `V_s`. -/
def CocoreStratum (p : Placement) {k : ℕ} (f : CD k → W U) : Prop :=
  match p with
  | .interior => f '' cocoreDom p k ⊆ interiorStratum U
  | .half s => f '' (cocoreDom p k ∩ {q | q.2 = 0}) ⊆ sideSet U s ∧
      f '' (cocoreDom p k ∩ {q | 0 < q.2}) ⊆ interiorStratum U
  | .mixed s => f '' cocoreDom p k ⊆ sideSet U s

/-- A cocore (revision 2): curved boundary in the new frontier, rest of it in the trace off the
new frontier, placed by `CocoreStratum`, inside the support. -/
structure CocoreR2 (Y T O : Set (W U)) (p : Placement) (k : ℕ) where
  map : CD k → W U
  continuous : Continuous map
  injOn : InjOn map (cocoreDom p k)
  boundary : map '' (sphere 0 1 ∩ cocoreDom p k) ⊆ frontier Y
  inside : map '' (ball 0 1 ∩ cocoreDom p k) ⊆ T \ frontier Y
  in_stratum : CocoreStratum p map
  in_support : map '' cocoreDom p k ⊆ O

def CocoreR2.set {Y T O : Set (W U)} {p : Placement} {k : ℕ} (C : CocoreR2 Y T O p k) : Set (W U) :=
  C.map '' cocoreDom p k

/-- THE RESULT of a batch, revision 2. -/
structure HandleResultR2 (X : Set (W U)) (N : NeatFrontier U X) (mode : Mode) {j : ℕ}
    (S : Fin j → HandleSiteR2 X N mode) (O : Set (W U)) where
  tail : Set (W U)
  closed : IsClosed tail
  neat : NeatFrontier U tail
  outside : tail \ O = X \ O
  nested : Nested mode X tail
  core_done : ∀ i, CoreDone mode (S i).disk tail
  cocore : ∀ i, CocoreR2 tail (trace mode X tail) O (S i).placement (S i).k
  retract_core : StratRetract U (trace mode X tail) (frontier X ∪ ⋃ i, (S i).disk)
  retract_cocore : StratRetract U (trace mode X tail) (frontier tail ∪ ⋃ i, (cocore i).set)

variable (U) in
/-- FROZEN COMMON SUB-LEAF, revision 2 (OPEN). -/
def handleNeatTargetR2 (mode : Mode) : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X) (j : ℕ) (S : Fin j → HandleSiteR2 X N mode),
    Pairwise (fun i i' => Disjoint (S i).disk (S i').disk) →
    ∀ O : Set (W U), IsOpen O → (∀ i, (S i).disk ⊆ O) → Nonempty (HandleResultR2 X N mode S O)

/-! ## Programs: finite sequences of batches (R3), non-vacuous steps (R5) -/

/-- Official batch step: an admissible batch in `B` that HAS a result, and every result meets `Q`. -/
def AfterBatchR2 (mode : Mode) (allowed : Placement → ℕ → Prop) : Program U :=
  fun B X N Q => ∃ (j : ℕ) (S : Fin j → HandleSiteR2 X N mode),
    (∀ i, allowed (S i).placement (S i).k) ∧
    Pairwise (fun i i' => Disjoint (S i).disk (S i').disk) ∧
    ∃ O : Set (W U), IsOpen O ∧ (∀ i, (S i).disk ⊆ O) ∧ O ⊆ B ∧
      Nonempty (HandleResultR2 X N mode S O) ∧ ∀ Res : HandleResultR2 X N mode S O, Q Res.tail Res.neat

/-- Weak batch step (no existence of a result asked); sound only together with `handleNeatTargetR2`. -/
def AfterBatchW (mode : Mode) (allowed : Placement → ℕ → Prop) : Program U :=
  fun B X N Q => ∃ (j : ℕ) (S : Fin j → HandleSiteR2 X N mode),
    (∀ i, allowed (S i).placement (S i).k) ∧
    Pairwise (fun i i' => Disjoint (S i).disk (S i').disk) ∧
    ∃ O : Set (W U), IsOpen O ∧ (∀ i, (S i).disk ⊆ O) ∧ O ⊆ B ∧
      ∀ Res : HandleResultR2 X N mode S O, Q Res.tail Res.neat

/-- One step: a batch of either mode ("back and forth", F:3478, F:3502, F:3531). -/
def stepR2 (allowed : Mode → Placement → ℕ → Prop) : Program U :=
  fun B X N Q => ∃ mode, AfterBatchR2 mode (allowed mode) B X N Q

def stepW (allowed : Mode → Placement → ℕ → Prop) : Program U :=
  fun B X N Q => ∃ mode, AfterBatchW mode (allowed mode) B X N Q

/-- `L` steps, each chosen after the previous result. -/
noncomputable def iterProg (step : Program U) : ℕ → Program U
  | 0 => fun _ X N Q => Q X N
  | L + 1 => fun B X N Q => step B X N (fun Y NY => iterProg step L B Y NY Q)

/-- A finite sequence of steps. -/
def seqProg (step : Program U) : Program U := fun B X N Q => ∃ L, iterProg step L B X N Q

/-- I2 (F:3476–3500): 1-handles, both modes, any placement ((5,4) pairs = `half`). -/
def i2Allowed : Mode → Placement → ℕ → Prop := fun _ _ k => k = 1
/-- I3 (F:3501–3509): 1- and 2-handles, both modes, any placement (Δ ends in `V_{n−1}`). -/
def i3Allowed : Mode → Placement → ℕ → Prop := fun _ _ k => k ≤ 2
/-- I4 (F:3510–3529): subtracted 2-handles; attaching circles in `Fr ∪ V'` (mixed allowed). -/
def i4Allowed : Mode → Placement → ℕ → Prop := fun m _ k => m = .subtract ∧ k = 2
/-- I5 (F:3530–3536): interior 2-handles attached in `Fr`, both modes ("trading"). -/
def i5Allowed : Mode → Placement → ℕ → Prop := fun _ p k => p = .interior ∧ k = 2

/-- The OFFICIAL I2–I5 geometry leaves (non-vacuous form). -/
def i2GeometryR2 (R : OriginalRealization U) : Prop := improvementGeometry R 1 (seqProg (stepR2 i2Allowed))
def i3GeometryR2 (R : OriginalRealization U) : Prop := improvementGeometry R 2 (seqProg (stepR2 i3Allowed))
def i4GeometryR2 (R : OriginalRealization U) : Prop := improvementGeometry R 3 (seqProg (stepR2 i4Allowed))
def i5GeometryR2 (R : OriginalRealization U) : Prop := improvementGeometry R 4 (seqProg (stepR2 i5Allowed))

/-- The weak forms (what a Freedman-geometry worker proves; combined with `handleNeatTargetR2`). -/
def i2GeometryW (R : OriginalRealization U) : Prop := improvementGeometry R 1 (seqProg (stepW i2Allowed))
def i3GeometryW (R : OriginalRealization U) : Prop := improvementGeometry R 2 (seqProg (stepW i3Allowed))
def i4GeometryW (R : OriginalRealization U) : Prop := improvementGeometry R 3 (seqProg (stepW i4Allowed))
def i5GeometryW (R : OriginalRealization U) : Prop := improvementGeometry R 4 (seqProg (stepW i5Allowed))

/-! ## R4: the handle model split (attach mode; subtraction is attachment to the complement) -/

/-- Model space `ℝ^k × ℝ^(5−k)`, coordinates `(x, z)`. -/
abbrev MS (k : ℕ) := Disk k × Disk (5 - k)

/-- Model domain: all of `MS k`; half — `fc z ≥ 0` (`V_s` ↔ `fc z = 0`); mixed — `fc x ≥ 0`. -/
def modelDomain (p : Placement) (k : ℕ) : Set (MS k) :=
  match p with
  | .interior => univ
  | .half _ => {w | 0 ≤ fc w.2}
  | .mixed _ => {w | 0 ≤ fc w.1}

/-- The model face (↔ `V_s`). -/
def modelFace (p : Placement) (k : ℕ) : Set (MS k) :=
  match p with
  | .interior => ∅
  | .half _ => {w | fc w.2 = 0}
  | .mixed _ => {w | fc w.1 = 0}

/-- Closed chart region (radius 40) and its relatively open part. -/
def modelRegion (p : Placement) (k : ℕ) : Set (MS k) :=
  modelDomain p k ∩ {w | ‖w.1‖ ≤ 40 ∧ ‖w.2‖ ≤ 40}
def modelOpen (p : Placement) (k : ℕ) : Set (MS k) :=
  modelDomain p k ∩ {w | ‖w.1‖ < 40 ∧ ‖w.2‖ < 40}

/-- Old tail in the chart: `μ₀ ≥ 0`. -/
def mu0 {k : ℕ} (w : MS k) : ℝ := ‖w.1‖ ^ 2 - ‖w.2‖ ^ 2 - 1
/-- Fixed cut-off: `1` on `s ≤ 1`, `0` on `s ≥ 1000`, slope ≥ −(1/999)·max smoothTransition'. -/
def beta (s : ℝ) : ℝ := Real.smoothTransition ((1000 - s) / 999)
/-- New tail in the chart: `μ₁ ≥ 0` (Milnor-type handle function; equals `μ₀` off `ξ + 2η < 1000`). -/
def mu1 {k : ℕ} (w : MS k) : ℝ := mu0 w + 2 * beta (‖w.1‖ ^ 2 + 2 * ‖w.2‖ ^ 2)

def modelTrace (p : Placement) (k : ℕ) : Set (MS k) :=
  modelRegion p k ∩ {w | 0 ≤ mu1 w ∧ mu0 w ≤ 0}
def modelCore (p : Placement) (k : ℕ) : Set (MS k) :=
  modelDomain p k ∩ {w | w.2 = 0 ∧ ‖w.1‖ ≤ 1}
def modelCocore (p : Placement) (k : ℕ) : Set (MS k) :=
  modelDomain p k ∩ {w | w.1 = 0 ∧ 0 ≤ mu1 w}

/-- HANDLE MODEL for an attaching batch: one explicit chart per site, smooth embedding of the
model region, core = `x ↦ (x,0)`, face ↔ `V_s`, rest off `V ∪ V'`, pairwise disjoint, inside `O`,
and the NORMAL FORM `chart w ∈ X ↔ μ₀ w ≥ 0` on the region. -/
structure HandleModel (X : Set (W U)) (N : NeatFrontier U X) {j : ℕ}
    (S : Fin j → HandleSiteR2 X N .attach) (O : Set (W U)) where
  chart : ∀ i, MS (S i).k → W U
  smooth : ∀ i, ContMDiffOn 𝓘(ℝ, MS (S i).k) nativeModel ∞ (chart i) (modelRegion (S i).placement (S i).k)
  injOn : ∀ i, InjOn (chart i) (modelRegion (S i).placement (S i).k)
  immersion : ∀ i, ∀ w ∈ modelRegion (S i).placement (S i).k,
    Injective (mfderivWithin 𝓘(ℝ, MS (S i).k) nativeModel (chart i)
      (modelRegion (S i).placement (S i).k) w)
  isOpen_image : ∀ i, IsOpen (chart i '' modelOpen (S i).placement (S i).k)
  core : ∀ i, ∀ x ∈ coreDom (S i).placement (S i).k, chart i (x, 0) = (S i).core x
  face : ∀ i, ∀ s, ((S i).placement = .half s ∨ (S i).placement = .mixed s) →
    chart i '' (modelRegion (S i).placement (S i).k ∩ modelFace (S i).placement (S i).k) ⊆ sideSet U s
  off_face : ∀ i, chart i '' (modelRegion (S i).placement (S i).k \ modelFace (S i).placement (S i).k)
    ⊆ interiorStratum U
  disjoint : Pairwise (fun i i' => Disjoint (chart i '' modelRegion (S i).placement (S i).k)
    (chart i' '' modelRegion (S i').placement (S i').k))
  in_support : ∀ i, chart i '' modelRegion (S i).placement (S i).k ⊆ O
  normal : ∀ i, ∀ w ∈ modelRegion (S i).placement (S i).k, (chart i w ∈ X ↔ 0 ≤ mu0 w)

/-- The new tail defined by a model: `X` off the charts, `{μ₁ ≥ 0}` in them. -/
def HandleModel.tail {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)} (M : HandleModel X N S O) : Set (W U) :=
  (X \ ⋃ i, M.chart i '' modelRegion (S i).placement (S i).k) ∪
    ⋃ i, M.chart i '' (modelRegion (S i).placement (S i).k ∩ {w | 0 ≤ mu1 w})

variable (U) in
/-- HA0 (OPEN, XL): tubular neighbourhood + collar + normal form. -/
def handleModelExistsTarget : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X) (j : ℕ) (S : Fin j → HandleSiteR2 X N .attach),
    Pairwise (fun i i' => Disjoint (S i).disk (S i').disk) →
    ∀ O : Set (W U), IsOpen O → (∀ i, (S i).disk ⊆ O) → Nonempty (HandleModel X N S O)

variable (U) in
/-- HA1 (OPEN, L): the model tail is closed and has a regular defining function. -/
def handleNeatModelTarget : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X) (j : ℕ) (S : Fin j → HandleSiteR2 X N .attach)
    (O : Set (W U)) (M : HandleModel X N S O), IsClosed M.tail ∧ Nonempty (NeatFrontier U M.tail)

/-- Euclidean strong deformation retraction of `T` onto `S`, preserving the model face. -/
def ModelRetract {k : ℕ} (F T S : Set (MS k)) : Prop :=
  S ⊆ T ∧ ∃ H : C(unitInterval × T, MS k),
    (∀ x : T, H (0, x) = x) ∧ (∀ t x, H (t, x) ∈ T) ∧ (∀ x : T, H (1, x) ∈ S) ∧
    (∀ t (x : T), (x : MS k) ∈ S → H (t, x) = x) ∧ (∀ t (x : T), (x : MS k) ∈ F → H (t, x) ∈ F)

/-- HA2a (OPEN, M–L): the two model retractions, for every placement and k = 1, 2. -/
def modelRetractTarget : Prop :=
  ∀ (p : Placement) (k : ℕ), 1 ≤ k → k ≤ 2 →
    ModelRetract (modelFace p k) (modelTrace p k)
        ((modelTrace p k ∩ {w | mu0 w = 0}) ∪ modelCore p k) ∧
      ModelRetract (modelFace p k) (modelTrace p k)
        ((modelTrace p k ∩ {w | mu1 w = 0}) ∪ modelCocore p k)

variable (U) in
/-- HA2b (OPEN, L): gluing through the charts (identity off them; continuity where the trace
thins to the frontier) gives a result whose tail is the model tail. -/
def handleGlueTarget : Prop :=
  modelRetractTarget →
    ∀ (X : Set (W U)) (N : NeatFrontier U X) (j : ℕ) (S : Fin j → HandleSiteR2 X N .attach)
      (O : Set (W U)) (M : HandleModel X N S O), IsClosed M.tail → NeatFrontier U M.tail →
      ∃ Res : HandleResultR2 X N .attach S O, Res.tail = M.tail

end Poincare4D.H1.Handle
