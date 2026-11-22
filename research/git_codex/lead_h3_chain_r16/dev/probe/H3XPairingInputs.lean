import H3XPostPass
import H3XBookkeeping

/-! Exact data for the native spherical dual and based path obligations, without
assuming a B-level integral intersection-form producer. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.H3X

open OriginalCountableMorseDecomposition Section10Skeleton
open H2R5 H2R5PortBridge H3
open Thm51Rows34.R2 (IntersectionAmbient ImmersedSurface FiniteIntersections
  BasedSurface intersectionSign intersectionLabel)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {T : RawMiddle B.core}

abbrev BSheetIndex (B : BlueprintR21 O) (i : ℕ) :=
  Fin (B.core.raw.Bhandles i).three ⊕ Fin (B.core.raw.Bhandles i).two

private theorem rawBMiddle_in_first (T : RawMiddle B.core) (i : ℕ) :
    (B.core.raw.Bhandles i).middle ⊆ T.N i 1 := by
  rw [← T.Nfirst i]
  exact T.Nnested i (0 : Fin 7)

def preCassonSheet (T : RawMiddle B.core) (i : ℕ) :
    BSheetIndex B i → C(Sphere2, T.N i 1)
  | .inl k =>
    (inc _ _ (rawBMiddle_in_first T i)).comp ((B.core.raw.Bhandles i).descending k)
  | .inr j =>
    (inc _ _ (rawBMiddle_in_first T i)).comp ((B.core.raw.Bhandles i).ascending j)

/-- A2, F:3783–3814. The spherical integral read in N(1), prior to the
Casson moves. The native H2 and duality argument must supply these maps. The
separate group-ring pairing input for Lemma 10.1 still belongs to A3. -/
structure SphericalBIntegralDuals (T : RawMiddle B.core) (i : ℕ) where
  ambient : IntersectionAmbient (T.N i 1)
  sheet : ∀ j, ImmersedSurface ambient (preCassonSheet T i j)
  dual : BSheetIndex B i → C(Sphere2, T.N i 1)
  dual_immersion : ∀ j, ImmersedSurface ambient (dual j)
  intersections : ∀ k j, FiniteIntersections (sheet k) (dual_immersion j)
  delta : ∀ k j,
    (∑ l : Fin (intersections k j).count,
      intersectionSign (sheet k) (dual_immersion j)
        ((intersections k j).first l) ((intersections k j).second l)) =
      if k = j then 1 else 0

variable {f : PassBasis T} (S : PresentationFamily f)

def passedInFirst (i : ℕ) (k : DIndex (B := B) i) : C(Sphere2, T.M1 i) :=
  (inc (S i).passed.middle (T.M1 i)
    (fun _ h => (T.Xsystem i).middle_in ((S i).middle_eq ▸ h))).comp
    ((S i).passed.descending (Fin.cast (S i).three_eq.symm k))

theorem passedHit_in_first (i : ℕ) (k : DIndex (B := B) i) (α : AIndex T i)
    (p : SheetIntersection (normalizePresentation f S) i k α) :
    passedInFirst S i k p.d = (T.Xsystem i).ascending α p.ap :=
  Subtype.ext (congrArg (fun x : T.M2 i => x.val) p.equal)

/-- D1, F:3846–3850, on the literal sheets before inclusion into M8. -/
structure PostPassAccess (S : PresentationFamily f) (i : ℕ)
    (k : DIndex (B := B) i) (α : AIndex T i) where
  base : T.M1 i
  D : BasedSurface (passedInFirst S i k) base
  A : BasedSurface ((T.Xsystem i).ascending α) base

theorem post_pass_group_ring_delta (C : PostPassConfiguration (normalizePresentation f S))
    (i : ℕ) (k : DIndex (B := B) i) (α : AIndex T i) (W : PostPassAccess S i k α) :
    letI := C.finite i k α
    let m := FundamentalGroup.map (inc (T.M1 i) (T.M8 i) (T.firstIn i)) W.base
    (∑ p : SheetIntersection (normalizePresentation f S) i k α,
      MonoidAlgebra.single (m (intersectionLabel W.D W.A p.d p.ap (passedHit_in_first S i k α p)))
        (C.sign i k α p)) =
      MonoidAlgebra.single (1 : FundamentalGroup (T.M8 i) ((inc _ _ (T.firstIn i)) W.base))
        (if k = ((normalizePresentation f S).matching i).symm α then 1 else 0) := by
  dsimp only
  letI := C.finite i k α
  rw [group_ring_after_first_death i W.base
    (fun p : SheetIntersection (normalizePresentation f S) i k α =>
      intersectionLabel W.D W.A p.d p.ap (passedHit_in_first S i k α p))
    (C.sign i k α)]
  rw [configuration_count_delta C i k α]

#print axioms passedHit_in_first
#print axioms post_pass_group_ring_delta
end Poincare4D.H3X
