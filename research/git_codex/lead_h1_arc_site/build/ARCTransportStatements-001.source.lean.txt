import ARCSite
import ARCEndStraight
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.H1I2.ARCTransport
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

abbrev St {X : Set (W U)} (A : ArcRequest X) := ↥(arcStratum U A.placement)
def exterior {X : Set (W U)} (A : ArcRequest X) : Set (St A) :=
  {x | x.val ∈ A.support ∧ x.val ∉ X}
def left : Disk 1 := EuclideanSpace.single 0 (-1)
def right : Disk 1 := EuclideanSpace.single 0 1
abbrev ambient {X : Set (W U)} {A : ArcRequest X} (c : Disk 1 → St A) : Disk 1 → W U :=
  fun t => (c t).val

/-- One chart-supported move of the stratum; the finite composites are separate.
Smoothness and immersion laws are obligations of the chart extension construction. -/
structure ChartMove {X : Set (W U)} (A : ArcRequest X) where
  dim : ℕ
  chart : OpenPartialHomeomorph (St A) (EuclideanSpace ℝ (Fin dim))
  euclidean : EuclideanSpace ℝ (Fin dim) ≃ₜ EuclideanSpace ℝ (Fin dim)
  smooth : ContDiff ℝ ∞ (euclidean : _ → _)
  smooth_symm : ContDiff ℝ ∞ (euclidean.symm : _ → _)
  local_support : ∃ L : Set (EuclideanSpace ℝ (Fin dim)), IsCompact L ∧
    L ⊆ chart.target ∧ ∀ z, z ∉ L → euclidean z = z
  homeo : St A ≃ₜ St A
  conjugate : ∀ z ∈ chart.source, homeo z = chart.symm (euclidean (chart z))
  conjugate_symm : ∀ z ∈ chart.source, homeo.symm z = chart.symm (euclidean.symm (chart z))
  support_set : Set (St A)
  compact_support : IsCompact support_set
  support_inside : support_set ⊆ chart.source ∩ exterior A
  outside : ∀ z, z ∉ support_set → homeo z = z
  curve_smooth : ∀ c : Disk 1 → St A,
    ContMDiff 𝓘(ℝ,Disk 1) nativeModel ∞ (ambient c) →
    ContMDiff 𝓘(ℝ,Disk 1) nativeModel ∞ (ambient (homeo ∘ c))
  curve_immersion : ∀ (c : Disk 1 → St A) (t : Disk 1),
    Injective (mfderiv 𝓘(ℝ,Disk 1) nativeModel (ambient c) t) →
    Injective (mfderiv 𝓘(ℝ,Disk 1) nativeModel (ambient (homeo ∘ c)) t)
  curve_smooth_symm : ∀ c : Disk 1 → St A,
    ContMDiff 𝓘(ℝ,Disk 1) nativeModel ∞ (ambient c) →
    ContMDiff 𝓘(ℝ,Disk 1) nativeModel ∞ (ambient (homeo.symm ∘ c))
  curve_immersion_symm : ∀ (c : Disk 1 → St A) (t : Disk 1),
    Injective (mfderiv 𝓘(ℝ,Disk 1) nativeModel (ambient c) t) →
    Injective (mfderiv 𝓘(ℝ,Disk 1) nativeModel (ambient (homeo.symm ∘ c)) t)

def composite {X : Set (W U)} {A : ArcRequest X} (ms : List (ChartMove A)) : St A ≃ₜ St A :=
  ms.foldr (fun m f => m.homeo.trans f) (Homeomorph.refl _)

/-- Step 1: local transitivity by one actual chart move in the exterior. -/
def MoveTarget (U : Opens P) : Prop :=
  ∀ {X : Set (W U)} (A : ArcRequest X) (x : St A), x ∈ exterior A →
    ∃ V : Set (St A), IsOpen V ∧ x ∈ V ∧ V ⊆ exterior A ∧
      ∀ y ∈ V, ∃ m : ChartMove A, m.homeo x = y

/-- One source seed, including its already transverse source endpoint. -/
structure Seed {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X) where
  core : Disk 1 → St A
  smooth : ContMDiff 𝓘(ℝ,Disk 1) nativeModel ∞ (ambient core)
  injOn : InjOn core (coreDom A.placement 1)
  immersion : ∀ t ∈ coreDom A.placement 1,
    Injective (mfderiv 𝓘(ℝ,Disk 1) nativeModel (ambient core) t)
  start : (core left).val = A.source
  attach_image : ambient core '' attachArc A.placement 1 = {A.source, (core right).val}
  outside : ∀ t ∈ coreDom A.placement 1, t ≠ left → (core t).val ∉ X
  support : ambient core '' coreDom A.placement 1 ⊆ A.support
  transverse : Transverse .attach (N.ρ ∘ ambient core) left
  tip_exterior : core right ∈ exterior A

def Seed.tip {X : Set (W U)} {N : NeatFrontier U X} {A : ArcRequest X} (B : Seed N A) := B.core right

/-- A full target collar chart in the stratum; tangential dimension is at least 3.
The sign convention is N.ρ = N.c-s, hence positive s is exterior. -/
structure TargetCollar {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X) where
  dim : ℕ
  three_le : 3 ≤ dim
  chart : OpenPartialHomeomorph (St A) (EuclideanSpace ℝ (Fin dim) × ℝ)
  ε : ℝ
  positive : 0 < ε
  axis_in : ∀ s ∈ Ioo (-ε) (5*ε), ((0,s) : EuclideanSpace ℝ (Fin dim) × ℝ) ∈ chart.target
  center : (chart.symm (0,0)).val = A.target
  level : ∀ s ∈ Icc 0 (4*ε), N.ρ (chart.symm (0,s)).val = N.c-s
  exterior : ∀ s ∈ Ioc 0 (4*ε), (chart.symm (0,s)).val ∉ X
  support : ∀ s ∈ Icc 0 (4*ε), (chart.symm (0,s)).val ∈ A.support
  smooth_inverse : ContMDiffOn 𝓘(ℝ,EuclideanSpace ℝ (Fin dim) × ℝ) nativeModel ∞
    (fun z => (chart.symm z).val) chart.target
  smooth_coordinate : ∀ c : Disk 1 → St A,
    ContMDiff 𝓘(ℝ,Disk 1) nativeModel ∞ (ambient c) →
    ContDiffOn ℝ ∞ (chart ∘ c) (c ⁻¹' chart.source)

def TargetCollar.axis {X : Set (W U)} {N : NeatFrontier U X} {A : ArcRequest X}
    (C : TargetCollar N A) (s : ℝ) : St A := C.chart.symm (0,s)

/-- The collar and seed producer is distinct from the movement/reach statements. -/
def SeedTarget (U : Opens P) : Prop :=
  ∀ {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X),
    Nonempty (Seed N A) ∧ Nonempty (TargetCollar N A)

/-- The half-ball/collar argument needed before orbit propagation. -/
def JoinedTipsTarget (U : Opens P) : Prop :=
  ∀ {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X)
    (B : Seed N A) (C : TargetCollar N A), JoinedIn (exterior A) B.tip (C.axis (3*C.ε))

/-- Step 3: the actual request path connects the seed tip to the target axis tip. -/
def ReachTarget (U : Opens P) : Prop :=
  MoveTarget U → ∀ {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X)
    (B : Seed N A) (C : TargetCollar N A),
    ∃ ms : List (ChartMove A), composite ms B.tip = C.axis (3*C.ε)

/-- The moved seed still carries every seed property, with a straight terminal germ. -/
structure Prepared {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X)
    (C : TargetCollar N A) where
  seed : Seed N A
  tip : seed.tip = C.axis (3*C.ε)
  b : ℝ
  d : ℝ
  b_pos : 0 < b
  b_le : b ≤ 1
  d_pos : 0 < d
  straight : ∀ t ∈ Icc (1-b) 1,
    seed.core (EuclideanSpace.single 0 t) = C.axis (3*C.ε + d*(1-t))

/-- Step 4: endpoint turning and compact graph straightening in the target chart. -/
def EndTarget (U : Opens P) : Prop :=
  ∀ {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X)
    (B : Seed N A) (C : TargetCollar N A) (ms : List (ChartMove A)),
    composite ms B.tip = C.axis (3*C.ε) →
    ∃ D : Prepared N A C, ∃ ns : List (ChartMove A),
      D.seed.core = composite ns ∘ composite ms ∘ B.core

/-- The single connector from the prepared tip to the target. The image
intersection condition is the geometric content needed by injective gluing. -/
structure Connector {X : Set (W U)} {N : NeatFrontier U X} {A : ArcRequest X}
    {C : TargetCollar N A} (D : Prepared N A C) where
  core : Disk 1 → St A
  smooth : ContMDiff 𝓘(ℝ,Disk 1) nativeModel ∞ (ambient core)
  injOn : InjOn core (coreDom A.placement 1)
  immersion : ∀ t ∈ coreDom A.placement 1,
    Injective (mfderiv 𝓘(ℝ,Disk 1) nativeModel (ambient core) t)
  start : core left = D.seed.tip
  finish : (core right).val = A.target
  outside : ∀ t ∈ coreDom A.placement 1, t ≠ right → (core t).val ∉ X
  support : ambient core '' coreDom A.placement 1 ⊆ A.support
  transverse : Transverse .attach (N.ρ ∘ ambient core) right
  intersection : (D.seed.core '' coreDom A.placement 1) ∩
    (core '' coreDom A.placement 1) = {D.seed.tip}
  b : ℝ
  d : ℝ
  b_pos : 0 < b
  b_le : b ≤ 1
  d_pos : 0 < d
  straight : ∀ t ∈ Icc (-1) (-1+b),
    core (EuclideanSpace.single 0 t) = C.axis (3*C.ε-d*(t+1))

/-- Step 5: the small tangential connector avoids the whole prepared seed. -/
def ConnectorTarget (U : Opens P) : Prop :=
  ∀ {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X)
    (C : TargetCollar N A) (D : Prepared N A C), Nonempty (Connector D)

/-- The literal per-request core conclusion, for the final gluing interface. -/
def CoreFor {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X) : Prop :=
  ∃ f : Disk 1 → W U,
    ContMDiff 𝓘(ℝ,Disk 1) nativeModel ∞ f ∧ InjOn f (coreDom A.placement 1) ∧
    (∀ x ∈ coreDom A.placement 1, Injective (mfderiv 𝓘(ℝ,Disk 1) nativeModel f x)) ∧
    CoreStratum A.placement f ∧ f '' attachArc A.placement 1 = {A.source,A.target} ∧
    f '' (coreDom A.placement 1 \ attachArc A.placement 1) ⊆ Xᶜ ∧
    (∀ x ∈ attachArc A.placement 1, Transverse .attach (N.ρ ∘ f) x) ∧
    f '' coreDom A.placement 1 ⊆ A.support

/-- Step 6: rescale the two matching germs, glue once, and retain all core clauses. -/
def AssemblyTarget (U : Opens P) : Prop :=
  ∀ {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X)
    (C : TargetCollar N A) (D : Prepared N A C), Connector D → CoreFor N A
end Poincare4D.H1.Handle.H1I2.ARCTransport
