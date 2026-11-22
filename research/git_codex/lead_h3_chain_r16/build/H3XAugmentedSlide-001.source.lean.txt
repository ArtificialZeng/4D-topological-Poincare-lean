import H3XStatementsR5
import H3XSlideIncidence
import H3XSlideBands
import H3XPostPass

/-! Literal augmented hits for a changed X presentation on the selected R5
middle. The pre-pass IDENT and G0middle still name the original presentation. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H3X

open OriginalCountableMorseDecomposition Section10Skeleton H2F H2R5 H2R5PortBridge H3 Matrix
open Thm51Rows34.R2 (ImmersedSurface TransverseAt intersectionSign)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {T : RawMiddle B.core} {i : ℕ} {M : DMatrix (B := B) i}

def PassPresentation.beltInM2 (S : PassPresentation (B := B) i M)
    (k : DIndex (B := B) i) : C(Sphere2, T.M2 i) :=
  (inc (S.passed.middle) (T.M2 i)
    (fun _ h => T.M1inM2 i ((T.Xsystem i).middle_in (S.middle_eq ▸ h)))).comp
      (S.passed.descending (Fin.cast S.three_eq.symm k))

structure ActualBeltHit (S : PassPresentation (B := B) i M)
    (k : DIndex (B := B) i) (α : AIndex T i) where
  d : Sphere2
  ap : (T.Xsystem i).domain α
  equal : S.beltInM2 k d = ascending T i α ap

/-- Every signed entry is read from actual post-step transverse hits, in the
same oriented ambient as the selected H3a sheets. -/
structure OrientedBeltHits (a : H3aCertificateR3 T) (S : PassPresentation (B := B) i M) where
  D : ∀ k, ImmersedSurface (a.xsys i).orient.ambient (S.beltInM2 k)
  D_regular : ∀ k x, x ∈ (D k).source.regular
  finite : ∀ k α, Fintype (ActualBeltHit (T := T) S k α)
  on_main : ∀ k α (h : ActualBeltHit (T := T) S k α), h.ap ∈ (T.Xsystem i).mainSection α
  oriented : ∀ k α (h : ActualBeltHit (T := T) S k α), TransverseAt (D k) ((a.xsys i).orient.A α) h.d h.ap

def OrientedBeltHits.table {a : H3aCertificateR3 T} {S : PassPresentation (B := B) i M}
    (H : OrientedBeltHits a S) : SignedHitTable (DIndex (B := B) i) (AIndex T i) where
  hit := ActualBeltHit (T := T) S
  finite := H.finite
  sign k α h := intersectionSign (H.D k) ((a.xsys i).orient.A α) h.d h.ap
  sign_unit _ _ _ := by unfold intersectionSign; split <;> simp

/-- C3a. The two still-geometric requirements are the band/re-export on the
literal belts and the signed hit split against all augmented columns. -/
structure CertifiedBandStep {a : H3aCertificateR3 T} {S : PassPresentation (B := B) i M}
    (H : OrientedBeltHits a S) (e : TransvectionStruct (DIndex (B := B) i) ℤ) where
  next : PassPresentation (B := B) i (M * e.toMatrix)
  band : SlideBandGeometry S e next
  unchanged : ∀ k, k ≠ e.j → ∀ x, next.descendingVal k x = S.descendingVal k x
  hits : OrientedBeltHits a next
  split : SignedSlideSplit H.table hits.table e

theorem CertifiedBandStep.incidence {a : H3aCertificateR3 T} {S : PassPresentation (B := B) i M}
    {H : OrientedBeltHits a S} {e : TransvectionStruct (DIndex (B := B) i) ℤ}
    (g : CertifiedBandStep H e) (v : DIndex (B := B) i → ℤ) (α : AIndex T i) :
    g.hits.table.eval v α = H.table.eval (e.toMatrix.mulVec v) α :=
  signed_hits_follow_transvection g.split v α

variable {seed : OriginalRealization U} {labels : Diagram106Labels}
  {I : AnchoredH3Input seed labels} {T₀ : RawMiddle I.read.blueprint.core}

theorem selected_G0_and_slide_incidence (m : MiddleAtR5 I T₀) (i : ℕ)
    {M : DMatrix (B := I.read.blueprint) i} {S : PassPresentation (B := I.read.blueprint) i M}
    {H : OrientedBeltHits m.a S} {e : TransvectionStruct (DIndex (B := I.read.blueprint) i) ℤ}
    (g : CertifiedBandStep H e) :
    G0middleR3 I.draft.flow.flow T₀ m.a ∧
      ∀ v α, g.hits.table.eval v α = H.table.eval (e.toMatrix.mulVec v) α :=
  ⟨m.provenance, g.incidence⟩

/-- A nontrivial unit slide cannot be asserted as the unchanged IDENT of
the raw pre-pass matrix. The separate post-step count is necessary. -/
theorem unchanged_raw_ident_excludes_transvection (m : MiddleAtR5 I T₀)
    (ident : IdentOnR5 I T₀ m) (i : ℕ)
    (e : TransvectionStruct (DIndex (B := I.read.blueprint) i) ℤ) (he : e.c ≠ 0) :
    ¬ ∀ v, (T₀.unverifiedCoefficients i).intersectionMap (e.toMatrix.mulVec v) =
      (T₀.unverifiedCoefficients i).intersectionMap v := by
  intro h
  exact transvection_not_identity_on_column e he
    ((nonsingular_of_ident_on I T₀ m ident i).1 (h (Pi.single e.j 1)))

#print axioms CertifiedBandStep.incidence
#print axioms selected_G0_and_slide_incidence
#print axioms unchanged_raw_ident_excludes_transvection
end Poincare4D.H3X
