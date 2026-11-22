import H3XAugmentedSlide
import H3XBandHitPartition

/-! C3 hit transport at physical points in the ambient W. Retaining a cap
off the cut preserves every old hit. The parallel-copy correspondence
and oriented normal comparison are the remaining local inputs. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H3X
open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H2R5PortBridge H3 Matrix

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {T : RawMiddle B.core} {i : ℕ} {M N : DMatrix (B := B) i}

abbrev beltCarrier (S : PassPresentation (B := B) i M) (k : DIndex (B := B) i) :=
  range (S.descendingVal k)

abbrev augmentedCarrier (α : AIndex T i) : Set (W U) :=
  Subtype.val '' range (ascending T i α)

private theorem ascendingVal_injective (a : H3aCertificateR3 T) (α : AIndex T i) :
    Injective (fun x => (ascending T i α x).val) := by
  cases α with
  | inl j =>
    intro x y he
    exact ((B.core.raw.Xhandles i).ascending_emb j).injective (Subtype.ext he)
  | inr s =>
    cases s with
    | inl c =>
      intro x y he
      exact Subtype.ext ((a.xsys i).pushPlus_embedding.injective (Subtype.ext he))
    | inr c =>
      intro x y he
      exact Subtype.ext ((a.xsys i).pushMinus_embedding.injective (Subtype.ext he))

private def hitPoint (S : PassPresentation (B := B) i M)
    (k : DIndex (B := B) i) (α : AIndex T i) (p : ActualBeltHit (T := T) S k α) :
    ↥(beltCarrier S k ∩ augmentedCarrier α) :=
  ⟨S.descendingVal k p.d, ⟨mem_range_self _, ⟨_,mem_range_self p.ap,
    (congrArg Subtype.val p.equal).symm⟩⟩⟩

/-- The intersection table counts physical points, since both marked sheet
parameterizations are injective on their actual domains. -/
def actualHitPointEquiv (a : H3aCertificateR3 T) (S : PassPresentation (B := B) i M)
    (k : DIndex (B := B) i) (α : AIndex T i) :
    ActualBeltHit (T := T) S k α ≃ ↥(beltCarrier S k ∩ augmentedCarrier α) := by
  refine Equiv.ofBijective (hitPoint S k α) ⟨?_,?_⟩
  · intro p q hpq
    have hv := congrArg (fun z : ↥(beltCarrier S k ∩ augmentedCarrier α) => z.val) hpq
    change S.descendingVal k p.d = S.descendingVal k q.d at hv
    have hd : p.d = q.d :=
      (S.passed.descending_emb (Fin.cast S.three_eq.symm k)).injective (Subtype.ext hv)
    have heP := congrArg (fun z : T.M2 i => z.val) p.equal
    have heQ := congrArg (fun z : T.M2 i => z.val) q.equal
    have hA := heP.symm.trans (hv.trans heQ)
    have ha : p.ap = q.ap := ascendingVal_injective a α hA
    cases p
    cases q
    cases hd
    cases ha
    rfl
  · rintro ⟨x,⟨d,hd⟩,v,⟨ap,rfl⟩,ha⟩
    exact ⟨⟨d,ap,Subtype.ext (hd.trans ha.symm)⟩, Subtype.ext hd⟩

theorem clean_cut_preserves_hits {X : Type*} {D A cut : Set X}
    (h : Disjoint cut A) : (D \ cut) ∩ A = D ∩ A := by
  ext x
  exact ⟨fun hx => ⟨hx.1.1,hx.2⟩,
    fun hx => ⟨⟨hx.1, fun hc => Set.disjoint_left.mp h hc hx.2⟩,hx.2⟩⟩

/-- Unmoved rows have a canonical hit equivalence from the existing
pointwise preservation of the belt. -/
def untouchedHitEquiv (a : H3aCertificateR3 T)
    (S : PassPresentation (B := B) i M) (S' : PassPresentation (B := B) i N)
    (k : DIndex (B := B) i) (α : AIndex T i)
    (h : ∀ x, S'.descendingVal k x = S.descendingVal k x) :
    ActualBeltHit (T := T) S' k α ≃ ActualBeltHit S k α := by
  have he : beltCarrier S' k = beltCarrier S k := congrArg range (funext h)
  refine (actualHitPointEquiv a S' k α).trans ?_
  refine (Equiv.cast (congrArg (fun U : Set (W U) => ↥(U ∩ augmentedCarrier α)) he)).trans ?_
  exact (actualHitPointEquiv a S k α).symm

/-- The moved-row correspondence follows from the literal support split,
the clean original cut, and the hit correspondence of the parallel cap. -/
def movingHitEquiv (a : H3aCertificateR3 T)
    (S : PassPresentation (B := B) i M) (S' : PassPresentation (B := B) i N)
    (j k : DIndex (B := B) i) (α : AIndex T i)
    (cut cap wall : Set (W U))
    (new_carrier : beltCarrier S' j = ((beltCarrier S j \ cut) ∪ cap) ∪ wall)
    (cut_clear : Disjoint cut (augmentedCarrier α))
    (wall_clear : Disjoint wall (augmentedCarrier α))
    (caps_disjoint : Disjoint (beltCarrier S j \ cut) cap)
    (parallel_hits : ↥(cap ∩ augmentedCarrier α) ≃ ActualBeltHit S k α) :
    ActualBeltHit (T := T) S' j α ≃ ActualBeltHit S j α ⊕ ActualBeltHit S k α := by
  let parts := band_point_hit_split new_carrier wall_clear caps_disjoint
  let kept := Equiv.cast (congrArg (fun C : Set (W U) => ↥C)
    (clean_cut_preserves_hits (D := beltCarrier S j) cut_clear))
  exact (actualHitPointEquiv a S' j α).trans
    (parts.trans (Equiv.sumCongr (kept.trans (actualHitPointEquiv a S j α).symm) parallel_hits))

#print axioms actualHitPointEquiv
#print axioms clean_cut_preserves_hits
#print axioms untouchedHitEquiv
#print axioms movingHitEquiv
end Poincare4D.H3X
