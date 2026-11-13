import H3Assembly

/-!
# LEAD-CL-REVIEW-H3: compiled spot checks (reviewer, not part of the reviewed package)

1. `resign`: the H3a certificate is blind to the signs of the K columns of the
   augmented pairing (orientation is not in the certificate nor in `Package`).
2. Consumer spot checks: `Package` types the bridge, H4, H5 and H6 ports.
3. D3: in the H5/H6 ports the K⁻_{i+1} columns of chunk `i` are moved by `Bmove (i+1)`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.H3.RevH3
open Poincare4D.H2R5 (BlueprintCore BlueprintR21)
open Section10Skeleton H2R5Port H2R5PortBridge OriginalCountableMorseDecomposition
open FiniteBranchingPlumbingTower Consumers

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

section Resign
variable {Z : RelTriad U} {Q : Relative23 Z} {K : Section10SkeletonR2.KFamilyR2 U} {i : ℕ}
  {S : Set (W U)} {F : Section10SkeletonR2.XSystemR2 Q K i S}

/-- Re-sign every hit by an arbitrary unit `ε`. Same hits, same geometry. -/
def sigResign (q : Section10SkeletonR2.SignedIntersectionsR2 F)
    (ε : Fin Q.three → Section10SkeletonR2.AIndexR2 Q K i → S → ℤ)
    (hε : ∀ k a p, ε k a p = 1 ∨ ε k a p = -1) : Section10SkeletonR2.SignedIntersectionsR2 F where
  hits := q.hits
  exact_hits := q.exact_hits
  on_main := q.on_main
  sign := fun k a p => ε k a p * q.sign k a p
  sign_unit := fun k a p hp => by
    rcases hε k a p with h | h <;> rcases q.sign_unit k a p hp with h' | h' <;> simp [h, h']

theorem resign_honest (q : Section10SkeletonR2.SignedIntersectionsR2 F)
    (ε : Fin Q.three → Section10SkeletonR2.AIndexR2 Q K i → S → ℤ)
    (hε : ∀ k a p, ε k a p = 1 ∨ ε k a p = -1)
    (h1 : ∀ k j p, ε k (Sum.inl j) p = 1) (v : Fin Q.three → ℤ) (j : Fin Q.two) :
    (sigResign q ε hε).intersectionMap v (Sum.inl j) = q.intersectionMap v (Sum.inl j) := by
  simp [Section10SkeletonR2.SignedIntersectionsR2.intersectionMap,
    Section10SkeletonR2.SignedIntersectionsR2.entry, sigResign, h1]

end Resign

section Middle
variable {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E}

/-- The same raw middle phase with re-signed coefficients (all geometry unchanged). -/
def rawResign (T : RawMiddle Bc)
    (ε : ∀ i, Fin (Bc.raw.Xhandles i).three → AIndex T i → T.M1 i → ℤ)
    (hε : ∀ i k a p, ε i k a p = 1 ∨ ε i k a p = -1) : RawMiddle Bc :=
  { T with unverifiedCoefficients := fun i => sigResign (T.unverifiedCoefficients i) (ε i) (hε i) }

/-- COMPILED: an H3a certificate survives ANY re-signing of the K columns. Hence the
certificate (and `Package`, which stores no provenance) does not see orientations. -/
def certResign {T : RawMiddle Bc} (A : H3aCertificate T)
    (ε : ∀ i, Fin (Bc.raw.Xhandles i).three → AIndex T i → T.M1 i → ℤ)
    (hε : ∀ i k a p, ε i k a p = 1 ∨ ε i k a p = -1)
    (h1 : ∀ i k j p, ε i k (Sum.inl j) p = 1) : H3aCertificate (rawResign T ε hε) where
  slabs :=
    { nSlab := A.slabs.nSlab, mSlab := A.slabs.mSlab, mSlab' := A.slabs.mSlab'
      eSlab := A.slabs.eSlab, eSlab' := A.slabs.eSlab', N_in := A.slabs.N_in
      N_middle := A.slabs.N_middle, M1_in := A.slabs.M1_in, M1_middle := A.slabs.M1_middle
      M2_in := A.slabs.M2_in }
  bsys := fun i =>
    { casson := (A.bsys i).casson, casson_level := (A.bsys i).casson_level
      casson_boundary := (A.bsys i).casson_boundary, d := (A.bsys i).d, a := (A.bsys i).a
      d_eq := (A.bsys i).d_eq, a_eq := (A.bsys i).a_eq, d_first := (A.bsys i).d_first
      signs := (A.bsys i).signs, cover := (A.bsys i).cover, negligible := (A.bsys i).negligible }
  ksys := fun i =>
    { plusIndex := (A.ksys i).plusIndex, minusIndex := (A.ksys i).minusIndex
      pushPlus_embedding := (A.ksys i).pushPlus_embedding
      pushMinus_embedding := (A.ksys i).pushMinus_embedding
      push_disjoint := (A.ksys i).push_disjoint, honest_disjoint := (A.ksys i).honest_disjoint
      thread_level := (A.ksys i).thread_level, thread_in_plus := (A.ksys i).thread_in_plus }
  xsys := fun i =>
    { transverse := (A.xsys i).transverse
      honest_block := fun v j => by
        show (sigResign (T.unverifiedCoefficients i) (ε i) (hε i)).intersectionMap v (Sum.inl j) = _
        rw [resign_honest _ _ _ (h1 i)]
        exact (A.xsys i).honest_block v j
      A_negligible := (A.xsys i).A_negligible
      D_negligible := (A.xsys i).D_negligible }

end Middle

section Consumers
variable {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O} (p : Package B)

example : postPassTowerTarget p.N := p.towers_target
example : requestFamilyTarget p.X := p.request_target
example : requestBridgeTarget p.J := p.bridge_target
/-- H4 typed on the package. -/
example : Prop := h4RequestTarget p.J
example : Prop := H4TargetR3 p.legacyRequests
/-- H5 typed on the package. -/
example (D : RemainingGeometryR3 R) (H : ReturnedFamilyR3 p.legacyRequests) : Prop :=
  H5TargetR3 R D p.legacyPass H
/-- H6 typed on the package, directly through the port (not through `exchangePort`). -/
example (H : ReturnedFamilyR3 p.J.toLegacy) (M : PrescribedMotionR3 H)
    (I : WhitneyActionR3 (p.N.toLegacy p.X) H M) (i : ℕ) : Prop :=
  H2R5PortH6.oneChunkExchangeTarget I i
example (H : ReturnedFamilyR3 p.J.toLegacy) (M : PrescribedMotionR3 H)
    (I : WhitneyActionR3 (p.N.toLegacy p.X) H M) (i : ℕ) :
    p.exchangePort I i ↔ H2R5PortH6.oneChunkExchangeTarget I i := Iff.rfl

/-- D3: the K⁻_{i+1} columns of chunk `i` are moved by the B-motion of chunk `i+1`. -/
example (H : ReturnedFamilyR3 p.J.toLegacy) (M : PrescribedMotionR3 H)
    (I : WhitneyActionR3 (p.N.toLegacy p.X) H M) (i : ℕ)
    (c : ConnectedComponents (p.T.K.minus (i+1))) :
    H2R5PortH6.movedAscending I i (Sum.inr (Sum.inr c)) =
      (I.Bmove (i+1)).map 1 '' (p.T.withPostPass p.X).Xascending i (Sum.inr (Sum.inr c)) := rfl

/-- D3: the only B-thread slot of chunk `i+1` is at level `M1 (i+1)`, not `M1 i`. -/
example (i : ℕ) : p.T.BthreadLevel (i+1) = p.T.M1 (i+1) := (p.a.ksys (i+1)).thread_level

end Consumers
end Poincare4D.H3.RevH3
