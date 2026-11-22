import H3XSignedPassProduct

/-! C4 from the literal calibrated final hit family. Chart recognition is
still a named geometric leaf. The normalized count and retained positive
hits are consequences of the certified signed counts. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.H3X

open OriginalCountableMorseDecomposition Section10Skeleton H2F H2R5 H2R5PortBridge H3 Matrix
open Thm51Rows34.R2 (intersectionSign)

theorem signed_entry_has_positive {D A : Type*} (H : SignedHitTable D A) (k : D) (α : A)
    (h : H.entry k α = 1) : ∃ p, H.sign k α p = 1 := by
  classical
  by_contra! hn
  letI := H.finite k α
  have hn' : ∀ p, H.sign k α p ≤ 0 := by
    intro p
    rcases H.sign_unit k α p with hh | hh
    · exact (hn p hh).elim
    · rw [hh]
      norm_num
  have hz : H.entry k α ≤ 0 := Finset.sum_nonpos fun p _ => hn' p
  omega

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {T : RawMiddle B.core} {a : H3aCertificateR3 T} {f : PassBasis T}

abbrev FinalSignedFamily (a : H3aCertificateR3 T) (f : PassBasis T) :=
  ∀ i, SignedPresentation a i (f.basis i).toLinearMap.toMatrix'

def finalExports (G : FinalSignedFamily a f) : PresentationFamily f := fun i => (G i).exported

def finalNorm (G : FinalSignedFamily a f) : PassNormalization T :=
  normalizePresentation f (finalExports G)

def finalHitEquiv (G : FinalSignedFamily a f) (i : ℕ)
    (k : DIndex (B := B) i) (α : AIndex T i) :
    ActualBeltHit (T := T) (G i).exported k α ≃ SheetIntersection (finalNorm G) i k α where
  toFun h := ⟨h.d, h.ap, h.equal⟩
  invFun h := ⟨h.d, h.ap, h.equal⟩
  left_inv h := by cases h; rfl
  right_inv h := by cases h; rfl

theorem final_signed_delta (G : FinalSignedFamily a f) (i : ℕ)
    (k : DIndex (B := B) i) (α : AIndex T i) :
    (G i).hits.table.entry k α = if k = (f.matching i).symm α then 1 else 0 := by
  have h := (G i).read (Pi.single k 1) α
  rw [LinearMap.toMatrix'_mulVec] at h
  change (G i).hits.table.eval (Pi.single k 1) α =
    (T.unverifiedCoefficients i).intersectionMap (f.basis i (Pi.single k 1)) α at h
  rw [f.delta] at h
  simpa [SignedHitTable.eval, Pi.single_apply, ite_mul, eq_comm] using h

def finalPositive (G : FinalSignedFamily a f) (i : ℕ) (k : DIndex (B := B) i) :
    ActualBeltHit (T := T) (G i).exported k (f.matching i k) :=
  (signed_entry_has_positive (G i).hits.table k (f.matching i k) (by rw [final_signed_delta]; simp)).choose

theorem finalPositive_sign (G : FinalSignedFamily a f) (i : ℕ) (k : DIndex (B := B) i) :
    (G i).hits.table.sign k (f.matching i k) (finalPositive G i k) = 1 :=
  (signed_entry_has_positive (G i).hits.table k (f.matching i k) (by rw [final_signed_delta]; simp)).choose_spec

#print axioms signed_entry_has_positive
#print axioms final_signed_delta
#print axioms finalPositive_sign
end Poincare4D.H3X
