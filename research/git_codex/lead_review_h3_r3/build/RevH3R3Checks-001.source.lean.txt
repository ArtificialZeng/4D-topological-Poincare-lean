import H3SanityR3
import OneChunkTarget
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.H3.RevH3R3
open Poincare4D.H2R5 (BlueprintCore BlueprintR21)
open Section10Skeleton H2R5Port H2R5PortBridge OriginalCountableMorseDecomposition
open FiniteBranchingPlumbingTower Consumers
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
section Signs
variable {Z : RelTriad U} {Q : Relative23 Z} {K : Section10SkeletonR2.KFamilyR2 U} {i : ℕ}
  {S S₂ : Set (W U)} {F : Section10SkeletonR2.XSystemR2 Q K i S} {h : S ⊆ S₂}
def sigResign (q : Section10SkeletonR2.SignedIntersectionsR2 F)
    (ε : Fin Q.three → Section10SkeletonR2.AIndexR2 Q K i → S → ℤ)
    (hε : ∀ k a p, ε k a p = 1 ∨ ε k a p = -1) : Section10SkeletonR2.SignedIntersectionsR2 F where
  hits := q.hits
  exact_hits := q.exact_hits
  on_main := q.on_main
  sign := fun k a p => ε k a p * q.sign k a p
  sign_unit := fun k a p hp => by
    rcases hε k a p with h | h <;> rcases q.sign_unit k a p hp with h' | h' <;> simp [h, h']

theorem signFlip_rejected (o : AugmentedOrientation F h)
    {q : Section10SkeletonR2.SignedIntersectionsR2 F} (hq : o.Agrees q)
    (ε : Fin Q.three → Section10SkeletonR2.AIndexR2 Q K i → S → ℤ)
    (hε : ∀ k a p, ε k a p = 1 ∨ ε k a p = -1)
    {k : Fin Q.three} {α : Section10SkeletonR2.AIndexR2 Q K i} {p : S} (hp : p ∈ q.hits k α)
    (hneg : ε k α p = -1) : ¬ o.Agrees (sigResign q ε hε) :=
  o.flip_rejected hq hp (by show ε k α p * q.sign k α p = _; rw [hneg]; ring)
end Signs
section Middle
variable {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E}
theorem towerOnSheet_rejected {T : RawMiddle Bc} (A : H3aCertificateR3 T)
    (i : ℕ) (t : Fin (T.Bconstructed i).count) (x) (k) :
    ((T.Bconstructed i).tower t).e x ∉ range ((A.bsys i).d k) :=
  fun hx => (A.bsys i).towers_off_sheets t x (Or.inl ⟨k, hx⟩)

theorem zeroFlow_rejected {O : H1.H1Output R} {B : BlueprintR21 O} (F : FlowExportR3 B)
    (hnc : ∃ w, w ∉ criticalSet B) : F.flow ≠ Sanity.zeroFlow R :=
  Sanity.zeroFlow_not_export F hnc

theorem twoReturns {O : H1.H1Output R} {B : BlueprintR21 O} {F : FlowExportR3 B}
    (p : PackageR3 B F) (i : ℕ) (j : Fin (p.T.Bconstructed (i+1)).count) :
    (p.J.BtargetFrame (i+1) j).framed.tower =
      (p.d.base.minusRequest i j).targetFrame.framed.tower :=
  two_returns_same_towerR3 p i j

theorem oneFormula {Φ : ThreadingContract.LocalMorseFlow R} {T : RawMiddle Bc}
    {A : H3aCertificateR3 T} {N : PassNormalization T} {C : PostPassConfiguration N}
    {X : PostPassTowers N C} {J : RequestFamily N C X} {D : H3dCertificateR3 Φ A X J}
    {H : ReturnedFamilyR3 J.toLegacy} {Hm : MinusReturned D.base}
    (I : OneMoveActionR3 Φ D H Hm) (i) (j) (t) (z) :
    (I.whitney (i+1)).map t ((Hm.chosen i j).returned.chart z).val = I.formula i j (t,z) :=
  I.action i j t z
end Middle
end Poincare4D.H3.RevH3R3
#print axioms Poincare4D.H3.RevH3R3.signFlip_rejected
#print axioms Poincare4D.H3.RevH3R3.towerOnSheet_rejected
#print axioms Poincare4D.H3.RevH3R3.zeroFlow_rejected
#print axioms Poincare4D.H3.RevH3R3.twoReturns
#print axioms Poincare4D.H3.RevH3R3.oneFormula
#print axioms Poincare4D.H3.Sanity.oneMove_trivial
