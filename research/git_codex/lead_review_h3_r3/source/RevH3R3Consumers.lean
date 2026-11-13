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
section H6
variable {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {B : BlueprintCore E} {T : RawMiddle B} {N : PassNormalization T}
  {C : PostPassConfiguration N} {X : PostPassTowers N C} {J : RequestFamily N C X}
  {H : ReturnedFamilyR3 J.toLegacy} {M : PrescribedMotionR3 H}
  (I : WhitneyActionR3 (N.toLegacy X) H M) (i : ℕ)

theorem h6_plus (c : ConnectedComponents (T.K.plus i)) :
    H2R5PortH6.movedAscending I i (.inr (.inl c)) =
      (I.Bmove i).map 1 '' (T.withPostPass X).Xascending i (.inr (.inl c)) := rfl

theorem h6_uses_every_column (Z : H2R5PortH6.ExchangedChunk I i) (a : AIndex T i) :
    ∃ k, Z.presentation.keptPoint k ∈ H2R5PortH6.movedAscending I i a := by
  let k := Z.threeIndex.symm ((N.matching i).symm a)
  refine ⟨k, ?_⟩
  have h := (Z.kept k).2
  simpa [k] using h

theorem h6_zero_removed (k : Fin (B.raw.Bhandles 0).three) :
    (I.Bmove 0).map 1 '' B.BhandleTrace 0 k ⊆ I.removed 0 := by
  intro x hx
  exact Set.mem_iUnion.mpr ⟨k, hx⟩

theorem plus_transport_endpoint {Φ : ThreadingContract.LocalMorseFlow R}
    {A : H3aCertificateR3 T} {D : H3dCertificateR3 Φ A X J}
    {Hm : MinusReturned D.base} (K : OneMoveActionR3 Φ D H Hm) (m : ℕ)
    (x : (A.ksrc m).plusCore) : ∃ t : ℝ,
    (K.Bmove m).map 1 ((T.Xsystem m).pushPlus ((A.ksrc m).plusIso x)).val =
      Φ.map t ((K.Bmove m).map 1 x.val) :=
  ⟨(K.plus_transport m).time x, (K.plus_transport m).arrive x⟩
theorem combined_endpoint {Φ : ThreadingContract.LocalMorseFlow R}
    {A : H3aCertificateR3 T} {D : H3dCertificateR3 Φ A X J}
    {Hm : MinusReturned D.base} (K : OneMoveActionR3 Φ D H Hm) (m : ℕ) (x : W U) :
    (K.Bmove m).map 1 x = (K.whitney m).map 1 ((A.bsys m).casson.map 1 x) := by
  have h := K.half_whitney m 1 x
  have hs : secondHalf 1 = 1 := by ext; norm_num [secondHalf]
  rw [hs] at h
  exact h
end H6
end Poincare4D.H3.RevH3R3

namespace Poincare4D.Section10H6.RevH3R3Legacy
open Section10Skeleton Section10SkeletonR3 OriginalCountableMorseDecomposition
open Section10RequestBridge
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {B : BlueprintR3 E} {T : RawMiddle B} {N : PassNormalization T}
  {C : PostPassConfiguration N} {X : PostPassTowers N C} {J : RequestFamily N C X}
  {H : ReturnedFamilyR3 J.toLegacy} {M : PrescribedMotionR3 H}
  (I : WhitneyActionR3 (N.toLegacy X) H M) (i : ℕ)
theorem original_h6_uses_every_column (Z : ExchangedChunk I i) (a : AIndex T i) :
    ∃ k, Z.presentation.keptPoint k ∈ movedAscending I i a := by
  let k := Z.threeIndex.symm ((N.matching i).symm a)
  refine ⟨k, ?_⟩
  have h := (Z.kept k).2
  simpa [k] using h
end Poincare4D.Section10H6.RevH3R3Legacy

-- A flow-box check. The endpoint of this ordinary shear isotopy fails to
-- preserve the vertical foliation. This is an algebraic example, not a compact
-- Whitney motion or a realization of the blueprint.
namespace RevH3R3Transport
noncomputable def shear (s : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (p.1 + s * p.2, p.2)
  invFun p := (p.1 - s * p.2, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := (continuous_fst.add (continuous_const.mul continuous_snd)).prodMk continuous_snd
  continuous_invFun := (continuous_fst.sub (continuous_const.mul continuous_snd)).prodMk continuous_snd

def vertical (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 + t)
theorem original_transport : vertical 1 (0,0) = (0,1) := by norm_num [vertical]
theorem shear_breaks_transport : ¬ ∃ t : ℝ,
    shear 1 (0,1) = vertical t (shear 1 (0,0)) := by
  rintro ⟨t, ht⟩
  have := congrArg Prod.fst ht
  norm_num [shear, vertical] at this
end RevH3R3Transport
#print axioms Poincare4D.H3.RevH3R3.h6_uses_every_column
#print axioms Poincare4D.H3.RevH3R3.h6_plus
#print axioms Poincare4D.H3.RevH3R3.h6_zero_removed
#print axioms Poincare4D.H3.RevH3R3.plus_transport_endpoint
#print axioms RevH3R3Transport.shear_breaks_transport

#print axioms Poincare4D.H3.RevH3R3.combined_endpoint
#print axioms Poincare4D.Section10H6.RevH3R3Legacy.original_h6_uses_every_column
