import H1I3InitialStripRank
import H1I3OriginalMarkedAnnulusFilling
import H1I2CoreTransfer

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open I3DiskSource I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic
open I3UpperSide I3AttachingCircle I3AttachingAnnulus I3RelativeNormal I3Collar
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

abbrev SidePart (s : Side) (X : Set (W U)) := ↥(X ∩ sideSet U s)
abbrev intoTail (s : Side) (X : Set (W U)) : C(SidePart s X, X) :=
  inc (X ∩ sideSet U s) X inter_subset_left
abbrev intoSide (s : Side) {X Y : Set (W U)} (h : X ⊆ Y) :
    C(SidePart s X, SidePart s Y) :=
  inc _ _ (fun _ hx => ⟨h hx.1, hx.2⟩)

structure MarkedPath (X : Set (W U)) where
  side : Side
  left : SidePart side X
  right : SidePart side X
  path : Path (intoTail side X left) (intoTail side X right)

inductive RelativeWord {X : Set (W U)} {j : ℕ} (A : Fin j → MarkedPath X) :
    (s : Side) → {p q : SidePart s X} → Path (intoTail s X p) (intoTail s X q) → Prop
  | ofSide {s p q} (δ : Path p q) :
      RelativeWord A s (δ.map (intoTail s X).continuous)
  | ofMark (i : Fin j) : RelativeWord A (A i).side (A i).path
  | hom {s p q} {γ δ : Path (intoTail s X p) (intoTail s X q)} :
      RelativeWord A s γ → γ.Homotopic δ → RelativeWord A s δ
  | reverse {s p q} {γ : Path (intoTail s X p) (intoTail s X q)} :
      RelativeWord A s γ → RelativeWord A s γ.symm
  | concat {s p q r} {γ : Path (intoTail s X p) (intoTail s X q)}
      {δ : Path (intoTail s X q) (intoTail s X r)} :
      RelativeWord A s γ → RelativeWord A s δ → RelativeWord A s (γ.trans δ)

structure Presentation (X : Set (W U)) where
  count : ℕ
  mark : Fin count → MarkedPath X
  spans : ∀ (s : Side) (p q : SidePart s X)
    (γ : Path (intoTail s X p) (intoTail s X q)), RelativeWord mark s γ

def MarkedRelations {X Y : Set (W U)} (h : X ⊆ Y) (A : Presentation X) : Prop :=
  ∀ i, let M := A.mark i
       ∃ δ : Path (intoSide M.side h M.left) (intoSide M.side h M.right),
         (M.path.map (inc X Y h).continuous).Homotopic
           (δ.map (intoTail M.side Y).continuous)

def OriginalDisks (R : OriginalRealization U) (m b : ℕ) {X : Set (W U)}
    (A : Presentation X) : Prop :=
  let γ := fun i : Fin A.count => (A.mark i).path.map
    (f := (Subtype.val : X → W U)) continuous_subtype_val
  ∃ δ : ∀ i, Path (A.mark i).left.val (A.mark i).right.val,
    ∃ Δ : ∀ i, (γ i).Homotopy (δ i), ∃ D : Fin A.count → C(ClosedDisk, W U),
      (∀ i t, δ i t ∈ sideSet U (A.mark i).side) ∧
      (∀ i z, D i z ∈ H1.band R m b) ∧
      (∀ i z, D i (diskQuotient z) = Δ i z) ∧
      (∀ i z, Δ i z = match (A.mark i).side with
        | .bottom => R.bottom_deformation (z.1, γ i z.2)
        | .top => R.top_deformation (z.1, γ i z.2)) ∧
      (∀ i t, D i (lowerSemicircle t) = γ i t) ∧
      (∀ i t, D i (upperSemicircle t) = δ i t)

/-- The old tails and the literal side inclusions, with finite generators on both sides. -/
def FinitePresentationLeaf (R : OriginalRealization U) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ ∀ m n : ℕ, 0 < n → ∀ (X : Set (W U)) (_ : NeatFrontier U X),
    IsClosed X → InvUpTo 2 n X → X ⊆ {x | R.inputs.level (m + d) < R.function x} →
    ∀ h : ℕ, {x | R.inputs.level h ≤ R.function x} ⊆ X → Nonempty (Presentation X)

variable (U) in
def MarkedStripLeaf : Prop :=
  ∀ {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
    {s : Side} {p q : W U} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
    {D : EmbeddedLowerMiddle T} (E : FullLowerEmbedding D) (K : FullUpperEmbedding T),
    Nonempty (MarkedStripGerm E K)

variable (U) in
def MarkedAnnulusLeaf : Prop :=
  ∀ {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
    {s : Side} {p q : W U} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
    {D : EmbeddedLowerMiddle T} (E : FullLowerEmbedding D) (K : FullUpperEmbedding T),
    Nonempty (OriginalMarkedAnnulus E K)

abbrev complexDisk := closedBall (0 : ℂ) 1

/-- The prescribed shell must itself be regular at every crossing it fixes. -/
def AdmittedCollar {s : Side} {p q : W U} {R : OriginalRealization U}
    {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X} {L A : Path p q}
    {T : PreparedTipPair R m b N s L A} {D : EmbeddedLowerMiddle T}
    {E : FullLowerEmbedding D} {K : FullUpperEmbedding T}
    (M : OriginalMarkedAnnulus E K) : Prop :=
  (∀ z ∈ puncturedShell M.r, N.ρ (M.read z) = N.c →
    mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ) (N.ρ ∘ M.read) (puncturedShell M.r) z ≠ 0) ∧
  ∀ z : Circle, N.ρ (diskBoundaryRead E K z) = N.c →
    mfderiv (𝓡 1) 𝓘(ℝ) (N.ρ ∘ diskBoundaryRead E K) z ≠ 0

/-- Relative smooth embedded surface in the original complex source, prior to cutting. -/
structure MarkedSurface {s : Side} {p q : W U} {R : OriginalRealization U}
    {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X} {L A : Path p q}
    {T : PreparedTipPair R m b N s L A} {D : EmbeddedLowerMiddle T}
    {E : FullLowerEmbedding D} {K : FullUpperEmbedding T}
    (M : OriginalMarkedAnnulus E K) (v : ℝ) (hv : M.r ≤ v) where
  read : ℂ → W U
  smooth : ContMDiffOn 𝓘(ℝ, ℂ) nativeModel ∞ read complexDisk
  injOn : InjOn read complexDisk
  rank : ∀ z ∈ complexDisk, Injective (mfderivWithin 𝓘(ℝ, ℂ) nativeModel read complexDisk z)
  band : MapsTo read complexDisk (H1.band R m b)
  interior : MapsTo read (ball 0 1) (interiorStratum U)
  exact_shell : ∀ z : ClosedDisk, ∀ hz : v ≤ diskRadius z,
    read z.val = M.collar (diskInAnnulus z (hv.trans hz))
  regular : ∀ z ∈ complexDisk, N.ρ (read z) = N.c →
    fderivWithin ℝ (N.ρ ∘ read) complexDisk z ≠ 0

variable (U) in
def MarkedSurfaceLeaf : Prop :=
  ∀ {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
    {s : Side} {p q : W U} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
    {D : EmbeddedLowerMiddle T} {E : FullLowerEmbedding D} {K : FullUpperEmbedding T}
    {p₀ q₀ : W U} {γ δ : Path p₀ q₀} (Δ : γ.Homotopy δ)
    (left : Path p p₀) (right : Path q₀ q)
    (η : ((left.trans γ).trans right).Homotopy L),
    A = (left.trans δ).trans right →
    (∀ z, η z ∈ X ∩ H1.band R m b) →
    (∀ t, left t ∈ (X ∩ sideSet U s) ∩ H1.band R m b) →
    (∀ t, right t ∈ (X ∩ sideSet U s) ∩ H1.band R m b) →
    (∀ z, Δ z ∈ H1.band R m b) →
    ∀ M : OriginalMarkedAnnulus E K, AdmittedCollar M →
      ∃ (v : ℝ) (hv : M.r < v), v < 1 ∧ Nonempty (MarkedSurface M v hv.le)

variable (U) in
def MarkedRelativeGeneralPosition : Prop :=
  ∀ {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
    {s : Side} {p q : W U} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
    {D : EmbeddedLowerMiddle T} {E : FullLowerEmbedding D} {K : FullUpperEmbedding T}
    (M : OriginalMarkedAnnulus E K), AdmittedCollar M →
    ∀ (v : ℝ) (hv : M.r < v), v < 1 → ∀ F : C(ClosedDisk, W U),
      (∀ z, F z ∈ H1.band R m b) →
      (∀ z (hz : v ≤ diskRadius z), F z = M.collar (diskInAnnulus z (hv.le.trans hz))) →
      ∃ (w : ℝ) (hw : M.r < w), v < w ∧ w < 1 ∧ Nonempty (MarkedSurface M w hw.le)

/-- A cut disk with an exact admissible collar, lying on the required side. -/
structure InteriorDiskRequest (O X : Set (W U)) (N : NeatFrontier U X) (mode : Mode) where
  seed : Disk 2 → W U
  continuous : Continuous seed
  r : ℝ
  r_nonneg : 0 ≤ r
  r_lt_one : r < 1
  support : IsOpen O
  band : MapsTo seed (closedBall 0 1) O
  stratum : MapsTo seed (closedBall 0 1) (interiorStratum U)
  attaching : MapsTo seed (sphere 0 1) (frontier X)
  side : MapsTo seed (ball 0 1) (coreSide X mode)
  collar_smooth : ContMDiffOn 𝓘(ℝ, Disk 2) nativeModel ∞ seed {x | r < ‖x‖}
  collar_inj : InjOn seed (closedBall 0 1 ∩ {x | r < ‖x‖})
  collar_rank : ∀ x ∈ closedBall 0 1 ∩ {x | r < ‖x‖},
    Injective (mfderiv 𝓘(ℝ, Disk 2) nativeModel seed x)
  collar_sign : ∀ x ∈ sphere 0 1, Transverse mode (N.ρ ∘ seed) x

variable (U) in
def InteriorSiteLeaf : Prop :=
  ∀ {O X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    (Q : InteriorDiskRequest O X N mode),
    ∃ S : HandleSiteR2 X N mode, ∃ hk : S.k = 2,
      S.placement = .interior ∧ S.disk ⊆ O ∧
      ∀ x : Disk 2, Q.r < ‖x‖ → S.core (cast (congrArg Disk hk.symm) x) = Q.seed x

variable (U) in
def InteriorDiskGeneralPosition : Prop :=
  ∀ {O X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    (Q : InteriorDiskRequest O X N mode),
    ∃ f : Disk 2 → W U,
      ContMDiff 𝓘(ℝ, Disk 2) nativeModel ∞ f ∧ InjOn f (closedBall 0 1) ∧
      (∀ x ∈ closedBall 0 1, Injective (mfderiv 𝓘(ℝ, Disk 2) nativeModel f x)) ∧
      MapsTo f (closedBall 0 Q.r) (O ∩ interiorStratum U ∩ coreSide X mode) ∧
      ∀ x, Q.r < ‖x‖ → f x = Q.seed x

abbrev coreUnion {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    (S : Fin j → HandleSiteR2 X N .attach) : Set (W U) :=
  X ∪ ⋃ i, (S i).disk

/-- The fixed final batch sites and its finite relations on the literal union with its cores. -/
def TerminalSites (B X : Set (W U)) (N : NeatFrontier U X) : Prop :=
  ∃ (j : ℕ) (S : Fin j → HandleSiteR2 X N .attach),
    (∀ i, (S i).k = 2 ∧ (S i).placement = .interior) ∧
    Pairwise (fun i i' => Disjoint (S i).disk (S i').disk) ∧
    (∀ i, (S i).disk ⊆ B) ∧ ∃ A : Presentation X,
      MarkedRelations (subset_union_left (s := X) (t := ⋃ i, (S i).disk)) A

/-- Route the original disk family, selecting later sites after seeing earlier results.
All bounds are chosen before a result is read, and each terminal test is finite. -/
def ExchangeRoutingLeaf (R : OriginalRealization U) : Prop :=
  MarkedAnnulusLeaf U → MarkedSurfaceLeaf U → InteriorSiteLeaf U →
  ∀ (m n h b₀ : ℕ) (_ : 0 < n) (_ : h ≤ b₀)
    (X : Set (W U)) (N : NeatFrontier U X), IsClosed X → InvUpTo 2 n X →
    X ⊆ {x | R.inputs.level (m + 1) < R.function x} →
    {x | R.inputs.level h ≤ R.function x} ⊆ X →
    ∀ A : Presentation X, OriginalDisks R m b₀ A →
      ∃ b, b₀ ≤ b ∧ seqProg (stepW i3Allowed) (H1.band R m b) X N
        (fun Y NY => InvUpTo 2 n Y ∧ TerminalSites (H1.band R m b) Y NY)

/-- Enough of the index-two batch effect for the relative π₁ argument.
The two whiskers explicitly transport the endpoints in the physical side. -/
def BatchPathLift {X Y : Set (W U)} (h : X ⊆ Y) : Prop :=
  ∀ (s : Side) (p q : SidePart s Y) (γ : Path (intoTail s Y p) (intoTail s Y q)),
    ∃ (x y : SidePart s X) (α : Path p (intoSide s h x)) (β : Path (intoSide s h y) q)
      (δ : Path (intoTail s X x) (intoTail s X y)),
      γ.Homotopic (((α.map (intoTail s Y).continuous).trans
        (δ.map (inc X Y h).continuous)).trans (β.map (intoTail s Y).continuous))

variable (U) in
def InteriorTwoBatchEffectLeaf : Prop :=
  ∀ n (X : Set (W U)) (N : NeatFrontier U X) {j : ℕ}
    (S : Fin j → HandleSiteR2 X N .attach) (O : Set (W U)),
    Pairwise (fun i i' => Disjoint (S i).disk (S i').disk) →
    (∀ i, (S i).k = 2 ∧ (S i).placement = .interior) →
    ∀ Res : HandleResultR2 X N .attach S O, InvUpTo 2 n X →
      InvUpTo 2 n Res.tail ∧ BatchPathLift (show X ⊆ Res.tail from Res.nested)

end Poincare4D.H1.Handle.I3C
