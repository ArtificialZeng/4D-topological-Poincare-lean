import Section10SkeletonR3

/-! Post-pass dependency statements. Original theorem INCOMPLETE.
No raw phase stores X towers. No geometric producer is proved. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.Section10RequestBridge
open Section10Skeleton Section10SkeletonR3 OriginalCountableMorseDecomposition
open FiniteBranchingPlumbingTower Consumers
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-- The same actual W, R, selected ends and blueprint. M1inM2 is an explicit
restriction map between the named nested levels. X towers occur only later. -/
structure RawMiddle {R : OriginalRealization U}
    {E : Section10SkeletonR2.ImprovedEndsR2 R} (B : BlueprintR3 E) where
  N : ℕ → Fin 8 → Set (W U)
  Nfirst : ∀ i, N i 0 = (B.raw.Bhandles i).middle
  Nsmooth : ∀ i j, SmoothFourPiece U (N i j)
  Nnested : ∀ i (j : Fin 7), N i j.castSucc ⊆ N i j.succ
  Ndeath : ∀ i (j : Fin 7), Pi1Zero (N i j.castSucc) (N i j.succ) (Nnested i j)
  Bmiddle_in : ∀ i, (B.raw.Bhandles i).middle ⊆ N i 7
  M1 : ℕ → Set (W U)
  M8 : ℕ → Set (W U)
  M2 : ℕ → Set (W U)
  M1smooth : ∀ i, SmoothFourPiece U (M1 i)
  M8smooth : ∀ i, SmoothFourPiece U (M8 i)
  M2smooth : ∀ i, SmoothFourPiece U (M2 i)
  firstIn : ∀ i, M1 i ⊆ M8 i
  firstDeath : ∀ i, Pi1Zero (M1 i) (M8 i) (firstIn i)
  remaining : ℕ → Fin 7 → Set (W U)
  remaining_first : ∀ i, remaining i 0 = M8 i
  remaining_last : ∀ i, remaining i 6 = M2 i
  remaining_in : ∀ i (j : Fin 6), remaining i j.castSucc ⊆ remaining i j.succ
  remaining_death : ∀ i (j : Fin 6),
    Pi1Zero (remaining i j.castSucc) (remaining i j.succ) (remaining_in i j)
  K : Section10SkeletonR2.KFamilyR2 U
  Xsystem : ∀ i, Section10SkeletonR2.XSystemR2 (B.raw.Xhandles i) K i (M1 i)
  unverifiedCoefficients : ∀ i, Section10SkeletonR2.SignedIntersectionsR2 (Xsystem i)
  Bconstructed : ∀ i, TowerFamily (N i 7)
  BthreadLevel : ℕ → Set (W U)
  Bthread : ∀ i j, TowerIn (BthreadLevel i) ((Bconstructed i).tree j) 5
  M1inM2 : ∀ i, M1 i ⊆ M2 i


/-- Supplied normalization with actual passed descending spheres.
Its geometric realization and orientation comparison remain H3c obligations. -/
structure PassNormalization {R : OriginalRealization U}
    {E : Section10SkeletonR2.ImprovedEndsR2 R} {B : BlueprintR3 E} (T : RawMiddle B) where
  basis : ∀ i, (Fin (B.raw.Xhandles i).three → ℤ) ≃ₗ[ℤ] (Fin (B.raw.Xhandles i).three → ℤ)
  matching : ∀ i, Fin (B.raw.Xhandles i).three ≃
    Section10SkeletonR2.AIndexR2 (B.raw.Xhandles i) T.K i
  delta : ∀ i (v : Fin (B.raw.Xhandles i).three → ℤ) a,
    (T.unverifiedCoefficients i).intersectionMap (basis i v) a = v ((matching i).symm a)
  descending : ∀ i, Fin (B.raw.Xhandles i).three → C(Sphere2,T.M2 i)
  embedded : ∀ i k, IsClosedEmbedding (descending i k)


variable {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {B : BlueprintR3 E} {T : RawMiddle B}

abbrev AIndex (T : RawMiddle B) (i : ℕ) :=
  Section10SkeletonR2.AIndexR2 (B.raw.Xhandles i) T.K i

/-- Restrict the very augmented A maps into M2, retaining component domains. -/
def ascending (T : RawMiddle B) (i : ℕ) (a : AIndex T i) :
    C((T.Xsystem i).domain a, T.M2 i) :=
  (inc (T.M1 i) (T.M2 i) (T.M1inM2 i)).comp ((T.Xsystem i).ascending a)

/-- A sheet intersection is a pair of actual preimages for the passed D and A. -/
structure SheetIntersection (N : PassNormalization T) (i : ℕ)
    (k : Fin (B.raw.Xhandles i).three) (a : AIndex T i) where
  d : Sphere2
  ap : (T.Xsystem i).domain a
  equal : N.descending i k d = ascending T i a ap

end Poincare4D.Section10RequestBridge
