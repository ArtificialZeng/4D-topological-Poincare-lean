import H3XAugmentedSlide

/-! The initial signed table is the literal H3a coefficient table. Finiteness
and sign agreement are transported along the unique parameter pair at each hit. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.H3X

open OriginalCountableMorseDecomposition Section10Skeleton H2F H2R5 H2R5PortBridge H3 Matrix
open Section10SkeletonR2 (SignedIntersectionsR2)
open Thm51Rows34.R2 (intersectionSign)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {T : RawMiddle B.core} (a : H3aCertificateR3 T) (i : ℕ)

private abbrev oldD (k : DIndex (B := B) i) := (T.Xsystem i).descending k
private abbrev oldA (α : AIndex T i) := (T.Xsystem i).ascending α

private theorem oldD_injective (k : DIndex (B := B) i) : Injective (oldD (T := T) i k) := by
  intro x y he
  apply ((B.core.raw.Xhandles i).descending_emb k).injective
  exact Subtype.ext (congrArg (fun z : T.M1 i => z.val) he)

include a in
private theorem oldA_injective (α : AIndex T i) : Injective (oldA (T := T) i α) := by
  cases α with
  | inl j =>
    intro x y he
    apply ((B.core.raw.Xhandles i).ascending_emb j).injective
    exact Subtype.ext (congrArg (fun z : T.M1 i => z.val) he)
  | inr s =>
    cases s with
    | inl c =>
      intro x y he
      exact Subtype.ext ((a.xsys i).pushPlus_embedding.injective he)
    | inr c =>
      intro x y he
      exact Subtype.ext ((a.xsys i).pushMinus_embedding.injective he)

abbrev InitialBeltHit (k : DIndex (B := B) i) (α : AIndex T i) :=
  ActualBeltHit (T := T) (initialPassPresentation (B := B) i) k α

private theorem initial_hit_eq (k : DIndex (B := B) i) (α : AIndex T i)
    (p : InitialBeltHit (T := T) i k α) :
    oldD (T := T) i k p.d = oldA (T := T) i α p.ap :=
  Subtype.ext (congrArg (fun z : T.M2 i => z.val) p.equal)

private theorem initial_mem_hits (k : DIndex (B := B) i) (α : AIndex T i)
    (p : InitialBeltHit (T := T) i k α) :
    oldD (T := T) i k p.d ∈ (T.unverifiedCoefficients i).hits k α := by
  change oldD (T := T) i k p.d ∈ ((↑((T.unverifiedCoefficients i).hits k α)) : Set (T.M1 i))
  rw [(T.unverifiedCoefficients i).exact_hits]
  exact ⟨mem_range_self _, ⟨p.ap, (initial_hit_eq i k α p).symm⟩⟩

include a in
def initialHitEquiv (k : DIndex (B := B) i) (α : AIndex T i) :
    InitialBeltHit (T := T) i k α ≃ ↥((T.unverifiedCoefficients i).hits k α) := by
  let f : InitialBeltHit (T := T) i k α → ↥((T.unverifiedCoefficients i).hits k α) :=
    fun p => ⟨oldD (T := T) i k p.d, initial_mem_hits i k α p⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro p q he
    have he' := congrArg Subtype.val he
    change oldD (T := T) i k p.d = oldD (T := T) i k q.d at he'
    have hd := oldD_injective (T := T) i k he'
    have ha := oldA_injective a i α
      ((initial_hit_eq i k α p).symm.trans (he'.trans (initial_hit_eq i k α q)))
    cases p
    cases q
    simp only [ActualBeltHit.mk.injEq]
    exact ⟨hd,ha⟩
  · intro p
    have hp : p.val ∈ (↑((T.unverifiedCoefficients i).hits k α) : Set (T.M1 i)) := p.property
    rw [(T.unverifiedCoefficients i).exact_hits] at hp
    obtain ⟨x, hx⟩ := hp.1
    obtain ⟨y, hy⟩ := hp.2
    change oldA (T := T) i α y = p.val at hy
    exact ⟨⟨x,y, Subtype.ext (congrArg (fun z : T.M1 i => z.val) (hx.trans hy.symm))⟩, Subtype.ext hx⟩

include a in
private theorem initial_hit_on_main (k : DIndex (B := B) i) (α : AIndex T i)
    (p : InitialBeltHit (T := T) i k α) :
    p.ap ∈ (T.Xsystem i).mainSection α := by
  obtain ⟨y, hy, he⟩ := (T.unverifiedCoefficients i).on_main k α _
    (initial_mem_hits i k α p)
  exact (oldA_injective a i α (he.trans (initial_hit_eq i k α p))) ▸ hy

def initialOrientedHits (F : FlowExportR3 B) (h : G0middleR3 F.flow T a) :
    OrientedBeltHits a (initialPassPresentation (B := B) i) where
  D := (a.xsys i).orient.D
  D_regular := (a.xsys i).orient.D_regular
  finite k α := Fintype.ofEquiv _ (initialHitEquiv a i k α).symm
  on_main := initial_hit_on_main a i
  oriented k α p := (h.2.2.2.2 i k α p.d p.ap
    (initial_hit_on_main a i k α p) (initial_hit_eq i k α p)).1

theorem initial_entry_eq_selected (F : FlowExportR3 B) (h : G0middleR3 F.flow T a)
    (k : DIndex (B := B) i) (α : AIndex T i) :
    (initialOrientedHits a i F h).table.entry k α = (T.unverifiedCoefficients i).entry k α := by
  let E := initialHitEquiv a i k α
  letI := (initialOrientedHits a i F h).finite k α
  calc
    _ = ∑ p : ↥((T.unverifiedCoefficients i).hits k α), (T.unverifiedCoefficients i).sign k α p.val := by
      apply Fintype.sum_equiv E
      intro p
      exact (h.2.2.2.2 i k α p.d p.ap
        (initial_hit_on_main a i k α p) (initial_hit_eq i k α p)).2.symm
    _ = _ := Finset.sum_coe_sort _ _

theorem initial_eval_eq_selected (F : FlowExportR3 B) (h : G0middleR3 F.flow T a)
    (v : DIndex (B := B) i → ℤ) (α : AIndex T i) :
    (initialOrientedHits a i F h).table.eval v α = (T.unverifiedCoefficients i).intersectionMap v α := by
  simp [SignedHitTable.eval, initial_entry_eq_selected, SignedIntersectionsR2.intersectionMap,
    mul_comm]

#print axioms initialHitEquiv
#print axioms initial_eval_eq_selected
end Poincare4D.H3X
