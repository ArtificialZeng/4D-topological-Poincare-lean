import RevH3Check
import H3AssemblyR2

/-!
# LEAD-CL-REVIEW-H3, revision-2 spot checks (reviewer; not part of the reviewed package)

1. Sign-flip trick retried: rejected by `G0middle`'s `Agrees` (fixed orientation data).
2. Tower-on-sheet trick retried: rejected by `towers_off_sheets`.
3. The flow in `G0middle` is unconstrained: the STATIONARY flow (zero field, identity
   map) is a `LocalMorseFlow` and satisfies `EvenConvention` whenever faces are disjoint.
4. Both the K⁺ and the K⁻ request of a tower of `B_{i+1}` return to the SAME tower.
5. Consumers of `PackageR2` typecheck.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.H3.RevH3R2
open Poincare4D.H2R5 (BlueprintCore BlueprintR21)
open Section10Skeleton H2R5Port H2R5PortBridge OriginalCountableMorseDecomposition
open FiniteBranchingPlumbingTower Consumers

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

section Signs
variable {Z : RelTriad U} {Q : Relative23 Z} {K : Section10SkeletonR2.KFamilyR2 U} {i : ℕ}
  {S S₂ : Set (W U)} {F : Section10SkeletonR2.XSystemR2 Q K i S} {h : S ⊆ S₂}

/-- 1. COMPILED: the review's `sigResign` with `-1` at one hit breaks `Agrees`. -/
theorem signFlip_rejected (o : AugmentedOrientation F h)
    {q : Section10SkeletonR2.SignedIntersectionsR2 F} (hq : o.Agrees q)
    (ε : Fin Q.three → Section10SkeletonR2.AIndexR2 Q K i → S → ℤ)
    (hε : ∀ k a p, ε k a p = 1 ∨ ε k a p = -1)
    {k : Fin Q.three} {α : Section10SkeletonR2.AIndexR2 Q K i} {p : S} (hp : p ∈ q.hits k α)
    (hneg : ε k α p = -1) : ¬ o.Agrees (RevH3.sigResign q ε hε) :=
  o.flip_rejected hq hp (by show ε k α p * q.sign k α p = _; rw [hneg]; ring)
end Signs

section Middle
variable {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E}

/-- 2. COMPILED: no tower point of a certified B system lies on a descending sheet. -/
theorem towerOnSheet_rejected {T : RawMiddle Bc} {L : SlabLevelsR2 T} {i : ℕ}
    (b : BSystemR2 T L i) (t : Fin (T.Bconstructed i).count) (x) (k) :
    ((T.Bconstructed i).tower t).e x ∉ range (b.d k) :=
  fun hx => b.towers_off_sheets t x (Or.inl ⟨k, hx⟩)

variable (R) in
/-- 3. The stationary flow: zero field, identity map, all times. -/
def zeroFlow : ThreadingContract.LocalMorseFlow R where
  height := fun _ => 0
  field := fun _ => 0
  map := fun _ w => w
  domain := univ
  domain_open := isOpen_univ
  continuous := continuous_snd.continuousOn
  zero := fun _ _ => rfl
  add := fun _ _ _ _ _ _ => rfl
  integral := fun w => by
    letI := @CappedBoundary.cappedChartedSpace Euclidean4 _ P _ _ U
    exact (isMIntegralCurve_const (I := NativeComparisonTransport.nativeModel)
      (M := ↥(ThreadingContract.RealW U)) (x := w) (v := fun _ => 0) rfl).isMIntegralCurveOn _

/-- 3. COMPILED: `EvenConvention` holds for the stationary flow as soon as the lower and
upper faces of every `B_i`, `X_i` are disjoint. It carries no Morse content. -/
theorem evenConvention_zeroFlow
    (hB : ∀ i, Disjoint (Bc.raw.B i).lower (Bc.raw.B i).upper)
    (hX : ∀ i, Disjoint (Bc.raw.X i).lower (Bc.raw.X i).upper) :
    EvenConvention Bc (zeroFlow R) := fun i =>
  ⟨fun x hx _ _ hu => absurd hu (Set.disjoint_left.mp (hB i) hx),
   fun x hx _ _ hu => absurd hu (Set.disjoint_left.mp (hX i) hx)⟩

end Middle

section Package
variable {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O} (p : PackageR2 B)

/-- 4. COMPILED: the K⁺ request (bridge `BtargetFrame (i+1) j`) and the K⁻ request
(`minusRequest i j`) of tower `j` of `B_{i+1}` return to the SAME tower in `N¹_{i+1}`. -/
theorem two_returns_same_tower (i : ℕ) (j : Fin (p.T.Bconstructed (i+1)).count) :
    (p.J.BtargetFrame (i+1) j).framed.tower = (p.d.minusRequest i j).targetFrame.framed.tower :=
  (p.J.Btarget (i+1) j).trans (p.d.minus_target i j).symm

/-- 5. Consumers typecheck. -/
example : requestBridgeTarget p.J := p.bridge_target
example (D : RemainingGeometryR3 R) (H : ReturnedFamilyR3 p.legacyRequests) : Prop :=
  H5TargetR3 R D p.legacyPass H
example (H : ReturnedFamilyR3 p.J.toLegacy) (M : PrescribedMotionR3 H)
    (I : WhitneyActionR3 (p.N.toLegacy p.X) H M) (i : ℕ) : Prop :=
  H2R5PortH6.oneChunkExchangeTarget I i
example (H : ReturnedFamilyR3 p.J.toLegacy) (Hm : MinusReturned p.d)
    (M : PrescribedMotionR3 H) (I : WhitneyActionR3 (p.N.toLegacy p.X) H M) :
    BsupportR2 p.d H Hm I.Bmove := bsupportR2_of_port p.d Hm I

end Package
end Poincare4D.H3.RevH3R2
