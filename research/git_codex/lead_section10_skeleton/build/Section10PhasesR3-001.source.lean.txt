import Section10CanonicalR3

/-!
R3 conditional phase/data interfaces only. Original theorem INCOMPLETE.
No nonsingularity, passes, Whitney towers, standardness or return is constructed.
Framed charts and SAME-track return use the IMPORTED frozen threading types.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.Section10SkeletonR3
open Section10Skeleton OriginalCountableMorseDecomposition
open FiniteBranchingPlumbingTower Consumers
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-- RAW augmented coefficient/tower phase. In particular there are NO passBasis,
passMatching or pass_delta fields from which to derive nonsingularity for free.
Coefficients remain explicitly UNVERIFIED until oriented local-sheet comparison
is supplied; their free signs are not called a proved intersection invariant.
Exact diagram/mini-slab realization and full Whitney coverage remain DESIGN-OPEN. -/
structure RawMiddleR3 {R : OriginalRealization U}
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
  XT : ∀ i, TowerFamily (M2 i)

/-- Nonsingularity is an actual OUTPUT obligation of the raw coefficient phase. -/
def AugmentedNonsingularTargetR3 {R : OriginalRealization U}
    {E : Section10SkeletonR2.ImprovedEndsR2 R} {B : BlueprintR3 E}
    (T : RawMiddleR3 B) : Prop := ∀ i, (T.unverifiedCoefficients i).Nonsingular

/-- Separate SUBSEQUENT pass phase. Geometric realization of this basis change
by actual handle passes remains an open producer, not an isotopy assertion. -/
structure PassNormalizationR3 {R : OriginalRealization U}
    {E : Section10SkeletonR2.ImprovedEndsR2 R} {B : BlueprintR3 E} (T : RawMiddleR3 B) where
  basis : ∀ i, (Fin (B.raw.Xhandles i).three → ℤ) ≃ₗ[ℤ] (Fin (B.raw.Xhandles i).three → ℤ)
  matching : ∀ i, Fin (B.raw.Xhandles i).three ≃
    Section10SkeletonR2.AIndexR2 (B.raw.Xhandles i) T.K i
  delta : ∀ i (v : Fin (B.raw.Xhandles i).three → ℤ) a,
    (T.unverifiedCoefficients i).intersectionMap (basis i v) a = v ((matching i).symm a)
  descending : ∀ i, Fin (B.raw.Xhandles i).three → C(Sphere2,T.M2 i)
  embedded : ∀ i k, IsClosedEmbedding (descending i k)

/-- Family bookkeeping ONLY around the imported frozen framing/flow types.
It neither restates their fields nor implements collar/placement geometry. -/
structure ThreadingRequestR3 (R : OriginalRealization U) (S₀ S₁ : Set (W U)) (Q : LevelTree) where
  sourceFrame : ThreadingContract.ActualFramedTower R S₀ Q
  targetFrame : ThreadingContract.ActualFramedTower R S₁ Q
  flow : ThreadingContract.LocalMorseFlow R
  protectedSet : Set (W U)
  radius : ℝ
  radius_ok : 0 < radius ∧ radius < GlobalSelfPlumbing.normalRadius

/-- H4's retained choice uses the supplier's actual ChosenHandle, SameTrackTube
and ReturnedHandle, including its endpoint and framing equations, verbatim. -/
structure ReturnedChartR3 {R : OriginalRealization U} {S₀ S₁ : Set (W U)} {Q : LevelTree}
    (J : ThreadingRequestR3 R S₀ S₁ Q) where
  chosen : ThreadingContract.ChosenHandle J.sourceFrame.framed J.radius J.radius_ok
  tube : ThreadingContract.SameTrackTube R J.flow S₀ S₁ J.protectedSet
  returned : ThreadingContract.ReturnedHandle J.sourceFrame J.targetFrame chosen tube

structure RequestFamilyR3 {R : OriginalRealization U}
    {E : Section10SkeletonR2.ImprovedEndsR2 R} {B : BlueprintR3 E} (T : RawMiddleR3 B) where
  Brequest : ∀ i j, ThreadingRequestR3 R (T.BthreadLevel i) (T.N i 7) ((T.Bconstructed i).tree j)
  Xrequest : ∀ i j, ThreadingRequestR3 R (T.M2 i) (T.M2 i) ((T.XT i).tree j)
  Bsource : ∀ i j, (Brequest i j).sourceFrame.framed.tower = T.Bthread i j
  Btarget : ∀ i j, (Brequest i j).targetFrame.framed.tower = (T.Bconstructed i).tower j
  Xsource : ∀ i j, (Xrequest i j).sourceFrame.framed.tower = (T.XT i).tower j
  Xtarget : ∀ i j, (Xrequest i j).targetFrame.framed.tower = (T.XT i).tower j

structure ReturnedFamilyR3 {R : OriginalRealization U}
    {E : Section10SkeletonR2.ImprovedEndsR2 R} {B : BlueprintR3 E}
    {T : RawMiddleR3 B} (J : RequestFamilyR3 T) where
  Bchosen : ∀ i j, ReturnedChartR3 (J.Brequest i j)
  Xchosen : ∀ i j, ReturnedChartR3 (J.Xrequest i j)

/-- Required prescribed coordinate motion about THESE returned charts. The actual
Whitney formula construction is OPEN. Equality below binds the chosen charts to
H5; this interface does not claim arbitrary motions are the Whitney formula. -/
structure PrescribedMotionR3 {R : OriginalRealization U}
    {E : Section10SkeletonR2.ImprovedEndsR2 R} {B : BlueprintR3 E} {T : RawMiddleR3 B}
    {J : RequestFamilyR3 T} (H : ReturnedFamilyR3 J) where
  Bformula : ∀ i j, C(unitInterval × ThreadingContract.CompactHandle
    ((T.Bconstructed i).tree j) (J.Brequest i j).radius, W U)
  Xformula : ∀ i j, C(unitInterval × ThreadingContract.CompactHandle
    ((T.XT i).tree j) (J.Xrequest i j).radius, W U)
  Bstart : ∀ i j z, Bformula i j (0,z) = ((H.Bchosen i j).returned.chart z).val
  Xstart : ∀ i j z, Xformula i j (0,z) = ((H.Xchosen i j).returned.chart z).val

end Poincare4D.Section10SkeletonR3
