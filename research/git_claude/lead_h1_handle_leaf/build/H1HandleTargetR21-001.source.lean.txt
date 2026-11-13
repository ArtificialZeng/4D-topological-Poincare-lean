import H1HandleReduceR2

/-!
# §10 H1 handle sub-leaf, REVISION 2.1 (FROZEN) — re-review C1 and C2

Definitions and targets ONLY. Original theorem INCOMPLETE. R2 files are not edited.
* C1: `HandleModelR21` = `HandleModel` + a smooth inverse of every chart on the chart image
  (including points of `V`, `V'`; the inverse is smooth into the model vector space, values in the
  corner/half-space model domain). HA1 is restated over it (`handleNeatModelTargetR21`, same content).
* C2: HA0 split into `handleCollarTarget` (HA0a), `handleTubularTarget` (HA0b),
  `handleNormalFormTarget` (HA0c), chained through the data `CollarData` and `TubeData`.
* Q4 condition: `ComponentsMeetFrontier` (every component of `X ∩ V_s` meets `Fr X`, `s` the ∂⁻ side
  of the parity), an explicit hypothesis of `i4GeometryR21` / `i4GeometryWR21` and of the I4 reduction.
* Cited, not imported: `muSlopeCited` (proved by the reviewer as `RevHHSlope.mu1_partials`,
  `lead_review_h1_handle/build/RevHHR2Checks-002.json`; that object is not on this LEAN_PATH).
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

/-- CITED FACT (reviewer, `RevHHSlope.mu1_partials`, compiled elsewhere; NOT used as a hypothesis
anywhere here): the two partial-derivative signs of `μ₁` in `|x|²` and `|z|²`. -/
def muSlopeCited : Prop :=
  ∀ s : ℝ, 0 < 1 + 2 * deriv beta s ∧ -1 + 4 * deriv beta s < 0

/-! ## C1: model charts with a smooth inverse -/

/-- `HandleModel` plus, for each chart, a smooth inverse on the image of the open model region. -/
structure HandleModelR21 (X : Set (W U)) (N : NeatFrontier U X) {j : ℕ}
    (S : Fin j → HandleSiteR2 X N .attach) (O : Set (W U)) extends HandleModel X N S O where
  inv : ∀ i, W U → MS (S i).k
  inv_smooth : ∀ i, ContMDiffOn nativeModel 𝓘(ℝ, MS (S i).k) ∞ (inv i)
    (chart i '' modelOpen (S i).placement (S i).k)
  left_inv : ∀ i, ∀ w ∈ modelRegion (S i).placement (S i).k, inv i (chart i w) = w

def HandleModelR21.tail {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)} (M : HandleModelR21 X N S O) : Set (W U) :=
  M.toHandleModel.tail

variable (U) in
/-- HA0 (r2.1 form): models WITH smooth inverses exist. Assembled from HA0a–HA0c (PROVED). -/
def handleModelExistsTargetR21 : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X) (j : ℕ) (S : Fin j → HandleSiteR2 X N .attach),
    Pairwise (fun i i' => Disjoint (S i).disk (S i').disk) →
    ∀ O : Set (W U), IsOpen O → (∀ i, (S i).disk ⊆ O) → Nonempty (HandleModelR21 X N S O)

variable (U) in
/-- HA1 (r2.1): same content as `handleNeatModelTarget`, over models with inverses (no inverse
function theorem needed). -/
def handleNeatModelTargetR21 : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X) (j : ℕ) (S : Fin j → HandleSiteR2 X N .attach)
    (O : Set (W U)) (M : HandleModelR21 X N S O), IsClosed M.tail ∧ Nonempty (NeatFrontier U M.tail)

/-! ## C2: HA0a collars, HA0b tubes, HA0c normal form -/

/-- COLLARS near the cores, inside a relatively compact open `G ⊆ O` containing the cores:
* `fflow`: a collar flow of the frontier: smooth on `G' × (−ε, ε)` (`G'` = points of `G` with
  `|ρ − c| < ε`), raising `ρ` by exactly `s`, keeping `V` and `V'`;
* `bflow`, `tflow`: collars of `V` and `V'` near the frontier: smooth maps from
  `(V ∩ G') × [0, ε)` (resp. `V'`), injective, leaving the stratum for `t > 0`, preserving `ρ`. -/
structure CollarData (X : Set (W U)) (N : NeatFrontier U X) {j : ℕ}
    (S : Fin j → HandleSiteR2 X N .attach) (O : Set (W U)) where
  G : Set (W U)
  isOpen : IsOpen G
  compact_closure : IsCompact (closure G)
  cores : ∀ i, (S i).disk ⊆ G
  sub : G ⊆ O
  ε : ℝ
  ε_pos : 0 < ε
  fflow : W U × ℝ → W U
  fflow_smooth : ContMDiffOn (nativeModel.prod 𝓘(ℝ)) nativeModel ∞ fflow
    ({w | w ∈ G ∧ |N.ρ w - N.c| < ε} ×ˢ Ioo (-ε) ε)
  fflow_zero : ∀ w ∈ G, fflow (w, 0) = w
  fflow_level : ∀ w ∈ G, |N.ρ w - N.c| < ε → ∀ s ∈ Ioo (-ε) ε, N.ρ (fflow (w, s)) = N.ρ w + s
  fflow_strata : ∀ w ∈ G, |N.ρ w - N.c| < ε → ∀ s ∈ Ioo (-ε) ε, ∀ e : Side,
    (fflow (w, s) ∈ sideSet U e ↔ w ∈ sideSet U e)
  bflow : P × ℝ → W U
  bflow_smooth : ContMDiffOn (𝓘(ℝ,Euclidean4).prod 𝓘(ℝ)) nativeModel ∞ bflow
    ({p | bottom (U : Set P) p ∈ G ∧ |N.ρ (bottom (U : Set P) p) - N.c| < ε} ×ˢ Ico 0 ε)
  bflow_zero : ∀ p, bflow (p, 0) = bottom (U : Set P) p
  bflow_level : ∀ p, bottom (U : Set P) p ∈ G → |N.ρ (bottom (U : Set P) p) - N.c| < ε →
    ∀ t ∈ Ico 0 ε, N.ρ (bflow (p, t)) = N.ρ (bottom (U : Set P) p)
  bflow_off : ∀ p, bottom (U : Set P) p ∈ G → |N.ρ (bottom (U : Set P) p) - N.c| < ε →
    ∀ t ∈ Ioo 0 ε, bflow (p, t) ∈ interiorStratum U
  bflow_inj : InjOn bflow
    ({p | bottom (U : Set P) p ∈ G ∧ |N.ρ (bottom (U : Set P) p) - N.c| < ε} ×ˢ Ico 0 ε)
  tflow : U × ℝ → W U
  tflow_smooth : ContMDiffOn (𝓘(ℝ,Euclidean4).prod 𝓘(ℝ)) nativeModel ∞ tflow
    ({u | top (U : Set P) u ∈ G ∧ |N.ρ (top (U : Set P) u) - N.c| < ε} ×ˢ Ico 0 ε)
  tflow_zero : ∀ u, tflow (u, 0) = top (U : Set P) u
  tflow_level : ∀ u, top (U : Set P) u ∈ G → |N.ρ (top (U : Set P) u) - N.c| < ε →
    ∀ t ∈ Ico 0 ε, N.ρ (tflow (u, t)) = N.ρ (top (U : Set P) u)
  tflow_off : ∀ u, top (U : Set P) u ∈ G → |N.ρ (top (U : Set P) u) - N.c| < ε →
    ∀ t ∈ Ioo 0 ε, tflow (u, t) ∈ interiorStratum U
  tflow_inj : InjOn tflow
    ({u | top (U : Set P) u ∈ G ∧ |N.ρ (top (U : Set P) u) - N.c| < ε} ×ˢ Ico 0 ε)

/-- TUBES: a trivialised tubular neighbourhood of each core in `G`, as a smooth embedding of the
model region with a smooth inverse, extending the core, face ↔ `V_s`, rest off `V ∪ V'`, pairwise
disjoint, and ADAPTED to the frontier: over the attaching arc the normal slices lie in `Fr X`.
No normal form of `X` is asked. -/
structure TubeData (X : Set (W U)) (N : NeatFrontier U X) {j : ℕ}
    (S : Fin j → HandleSiteR2 X N .attach) (O : Set (W U)) (C : CollarData X N S O) where
  tube : ∀ i, MS (S i).k → W U
  smooth : ∀ i, ContMDiffOn 𝓘(ℝ, MS (S i).k) nativeModel ∞ (tube i) (modelRegion (S i).placement (S i).k)
  injOn : ∀ i, InjOn (tube i) (modelRegion (S i).placement (S i).k)
  isOpen_image : ∀ i, IsOpen (tube i '' modelOpen (S i).placement (S i).k)
  inv : ∀ i, W U → MS (S i).k
  inv_smooth : ∀ i, ContMDiffOn nativeModel 𝓘(ℝ, MS (S i).k) ∞ (inv i)
    (tube i '' modelOpen (S i).placement (S i).k)
  left_inv : ∀ i, ∀ w ∈ modelRegion (S i).placement (S i).k, inv i (tube i w) = w
  core : ∀ i, ∀ x ∈ coreDom (S i).placement (S i).k, tube i (x, 0) = (S i).core x
  face : ∀ i, ∀ s, ((S i).placement = .half s ∨ (S i).placement = .mixed s) →
    tube i '' (modelRegion (S i).placement (S i).k ∩ modelFace (S i).placement (S i).k) ⊆ sideSet U s
  off_face : ∀ i, tube i '' (modelRegion (S i).placement (S i).k \ modelFace (S i).placement (S i).k)
    ⊆ interiorStratum U
  disjoint : Pairwise (fun i i' => Disjoint (tube i '' modelRegion (S i).placement (S i).k)
    (tube i' '' modelRegion (S i').placement (S i').k))
  in_G : ∀ i, tube i '' modelRegion (S i).placement (S i).k ⊆ C.G
  adapted : ∀ i, ∀ x ∈ attachArc (S i).placement (S i).k, ∀ z : Disk (5 - (S i).k),
    ((x, z) : MS (S i).k) ∈ modelRegion (S i).placement (S i).k → tube i (x, z) ∈ frontier X

variable (U) in
/-- HA0a (OPEN): collars exist near any admissible batch. -/
def handleCollarTarget : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X) (j : ℕ) (S : Fin j → HandleSiteR2 X N .attach),
    Pairwise (fun i i' => Disjoint (S i).disk (S i').disk) →
    ∀ O : Set (W U), IsOpen O → (∀ i, (S i).disk ⊆ O) → Nonempty (CollarData X N S O)

variable (U) in
/-- HA0b (OPEN): adapted tubes exist inside the collar region (the cores may not lie in one chart). -/
def handleTubularTarget : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X) (j : ℕ) (S : Fin j → HandleSiteR2 X N .attach),
    Pairwise (fun i i' => Disjoint (S i).disk (S i').disk) →
    ∀ (O : Set (W U)) (C : CollarData X N S O), Nonempty (TubeData X N S O C)

variable (U) in
/-- HA0c (OPEN): with collars and adapted tubes, model charts with inverses in the normal form
`chart w ∈ X ↔ |x|² − |z|² − 1 ≥ 0` exist. -/
def handleNormalFormTarget : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X) (j : ℕ) (S : Fin j → HandleSiteR2 X N .attach),
    Pairwise (fun i i' => Disjoint (S i).disk (S i').disk) →
    ∀ (O : Set (W U)) (C : CollarData X N S O), TubeData X N S O C → Nonempty (HandleModelR21 X N S O)

/-! ## Q4 condition for I4 -/

/-- The ∂⁻ side for the parity index `n` (F:3510: `V'` for n odd, `V` for n even). -/
def minusSide (n : ℕ) : Side := if n % 2 = 1 then .top else .bottom

variable (U) in
/-- Every component of `X ∩ V_s` meets `Fr X` (needed for the finger move of circles lying wholly
in `V'_n`; holds e.g. when no component of `V_s` lies in `X`). -/
def ComponentsMeetFrontier (s : Side) (X : Set (W U)) : Prop :=
  ∀ x ∈ X ∩ sideSet U s, (connectedComponentIn (X ∩ sideSet U s) x ∩ frontier X).Nonempty

/-- `improvementGeometry` with an extra hypothesis `C n X` on the input tail. -/
def improvementGeometryIf (R : OriginalRealization U) (k : ℕ) (C : ℕ → Set (W U) → Prop)
    (prog : Program U) : Prop :=
  ∃ d : ℕ, ∀ m n : ℕ, 0 < n → ∀ (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
    InvUpTo k n X → C n X → X ⊆ {x | R.inputs.level (m + d) < R.function x} →
    ∀ h : ℕ, {x | R.inputs.level h ≤ R.function x} ⊆ X →
      ∃ b, h ≤ b ∧ prog (band R m b) X N (fun Y _ => InvUpTo (k+1) n Y)

/-- I4, r2.1: official (non-vacuous) and weak forms, with the Q4 condition on the ∂⁻ side. -/
def i4GeometryR21 (R : OriginalRealization U) : Prop :=
  improvementGeometryIf R 3 (fun n X => ComponentsMeetFrontier U (minusSide n) X)
    (seqProg (stepR2 i4Allowed))
def i4GeometryWR21 (R : OriginalRealization U) : Prop :=
  improvementGeometryIf R 3 (fun n X => ComponentsMeetFrontier U (minusSide n) X)
    (seqProg (stepW i4Allowed))

/-- The Q4 condition for every positive tail of every stage (an explicit hypothesis of the I4
reduction; NOT a leaf of H1 — true e.g. when `V'` and `V` are connected and not inside a tail). -/
def stagesMeetFrontier (R : OriginalRealization U) : Prop :=
  ∀ (T : ProtectedTails R) (m : ℕ), 0 < m → ComponentsMeetFrontier U (minusSide m) (T.tail m)

end Poincare4D.H1.Handle
