import PostPassRawTarget

/-! N-indexed post-pass pairing and tower statements. Original theorem INCOMPLETE.
Oriented local-sheet comparison, Whitney framing origin and existence are open.
The fields specify supplied geometry and never produce a tower. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.Section10RequestBridge
open Section10Skeleton Section10SkeletonR3 OriginalCountableMorseDecomposition
open FiniteBranchingPlumbingTower Consumers
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {B : BlueprintR3 E} {T : RawMiddle B}

abbrev IntersectionEvent (N : PassNormalization T) (i : ℕ) :=
  Σ k : Fin (B.raw.Xhandles i).three, Σ a : AIndex T i, SheetIntersection N i k a

/-- Oriented data on the actual passed sheets. Signs remain an unverified
orientation port until the geometric producer identifies local orientations.
The integer comparison refers to the same N.basis and raw intersection map. -/
structure PostPassConfiguration (N : PassNormalization T) where
  finite : ∀ i k a, Fintype (SheetIntersection N i k a)
  sign : ∀ i k a, SheetIntersection N i k a → ℤ
  sign_unit : ∀ i k a p, sign i k a p = 1 ∨ sign i k a p = -1
  on_main : ∀ i k a (p : SheetIntersection N i k a), p.ap ∈ (T.Xsystem i).mainSection a
  standard : ∀ i k, SheetIntersection N i k (N.matching i k)
  standard_positive : ∀ i k, sign i k (N.matching i k) (standard i k) = 1
  coefficient_comparison : ∀ i (v : Fin (B.raw.Xhandles i).three → ℤ) a,
    letI := fun k a => finite i k a
    (T.unverifiedCoefficients i).intersectionMap (N.basis i v) a =
      ∑ k, v k * ∑ p : SheetIntersection N i k a, sign i k a p

/-- Exactly one distinguished intersection is retained on each matched pair. -/
def Excess {N : PassNormalization T} (C : PostPassConfiguration N) {i : ℕ}
    (e : IntersectionEvent N i) : Prop :=
  e ≠ ⟨e.1, N.matching i e.1, C.standard i e.1⟩

/-- Two excess intersections on the very same D and A, with clean sheet arcs.
The A arc runs back from the second intersection to the first. -/
structure WhitneyPair {N : PassNormalization T} (C : PostPassConfiguration N) (i : ℕ) where
  k : Fin (B.raw.Xhandles i).three
  a : AIndex T i
  first : SheetIntersection N i k a
  second : SheetIntersection N i k a
  first_excess : Excess C ⟨k,a,first⟩
  second_excess : Excess C ⟨k,a,second⟩
  distinct : first ≠ second
  opposite : C.sign i k a first = -C.sign i k a second
  dArc : C(unitInterval, Sphere2)
  aArc : C(unitInterval, (T.Xsystem i).domain a)
  d_start : dArc 0 = first.d
  d_end : dArc 1 = second.d
  a_start : aArc 0 = second.ap
  a_end : aArc 1 = first.ap
  d_embedded : IsEmbedding dArc
  a_embedded : IsEmbedding aArc
  d_clean : ∀ t : unitInterval, 0 < t.val → t.val < 1 →
    ∀ a' (p : (T.Xsystem i).domain a'), N.descending i k (dArc t) ≠ ascending T i a' p
  a_clean : ∀ t : unitInterval, 0 < t.val → t.val < 1 →
    ∀ k' (p : Sphere2), ascending T i a (aArc t) ≠ N.descending i k' p

/-- Ordered endpoints used by the coverage equivalence. -/
def WhitneyPair.event {N : PassNormalization T} {C : PostPassConfiguration N} {i : ℕ}
    (p : WhitneyPair C i) (b : Bool) : IntersectionEvent N i :=
  ⟨p.k,p.a,if b then p.second else p.first⟩

/-- Root loop and sheet shadow for the supplied FULL framed collar. The
prescribed Whitney-framing comparison to oriented normal sheets is an H3d
producer obligation. These continuous data alone do not certify that comparison. -/
structure WhitneyAttachment {N : PassNormalization T} {C : PostPassConfiguration N}
    {i : ℕ} (p : WhitneyPair C i) {Q : LevelTree}
    (F : ThreadingContract.ActualFramedTower R (T.M2 i) Q) where
  root : C(unitInterval, CoreCassonTarget.OpenAttachingRegion Q)
  root_closed : root 0 = root 1
  root_normal_zero : ∀ t, ((root t).2 : ℂ) = 0
  root_covers : ∀ z : CoreCassonTarget.OpenAttachingRegion Q,
    (z.2 : ℂ) = 0 → ∃ t, root t = z
  root_simple : Set.InjOn root {t : unitInterval | t.val < 1}
  loop : C(unitInterval, T.M2 i)
  d_half : ∀ t : unitInterval, loop ⟨t.val / 2, by constructor <;> linarith [t.property.1,t.property.2]⟩ =
    N.descending i p.k (p.dArc t)
  a_half : ∀ t : unitInterval, loop ⟨(t.val + 1) / 2, by constructor <;> linarith [t.property.1,t.property.2]⟩ =
    ascending T i p.a (p.aArc t)
  shadow : C(unitInterval × unitInterval, T.M2 i)
  shadow_root : ∀ t, shadow (0,t) = F.framed.tower.e (ThreadingContract.rootOpenIn Q (root t))
  shadow_loop : ∀ t, shadow (1,t) = loop t
  shadow_closed : ∀ s, shadow (s,0) = shadow (s,1)

/-- Finite X towers chosen AFTER N. Coverage is a bijection from tower endpoints
to ALL excess sheet intersections, hence retains no extra or repeated pair.
Actual source/destination full collar maps are fixed here for later requests. -/
structure PostPassTowers (N : PassNormalization T) (C : PostPassConfiguration N) where
  XT : ∀ i, TowerFamily (T.M2 i)
  pair : ∀ i, Fin (XT i).count → WhitneyPair C i
  coverage : ∀ i, (Fin (XT i).count × Bool) ≃ {e : IntersectionEvent N i // Excess C e}
  coverage_eq : ∀ i j b, (coverage i (j,b)).val = (pair i j).event b
  sourceFrame : ∀ i j, ThreadingContract.ActualFramedTower R (T.M2 i) ((XT i).tree j)
  targetFrame : ∀ i j, ThreadingContract.ActualFramedTower R (T.M2 i) ((XT i).tree j)
  source_tower : ∀ i j, (sourceFrame i j).framed.tower = (XT i).tower j
  target_tower : ∀ i j, (targetFrame i j).framed.tower = (XT i).tower j
  attachment : ∀ i j, WhitneyAttachment (pair i j) (targetFrame i j)

/-- OPEN H3c to H3d producer. No tower existence theorem is claimed. -/
def postPassTowerTarget (N : PassNormalization T) : Prop :=
  ∃ C : PostPassConfiguration N, Nonempty (PostPassTowers N C)

end Poincare4D.Section10RequestBridge
