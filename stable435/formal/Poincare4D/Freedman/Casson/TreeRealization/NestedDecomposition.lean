import Poincare4D.Freedman.Casson.TreeRealization.ShrinkingEnds
import DifferentialGeometry.Topology.Attachment.BoundaryGluing

/-! The actual decomposition quotient of finite nested compact regions.
No diameter condition is imposed in the original space: a branch intersection
may be a nondegenerate continuum. Only the quotient collapses it to a point. -/
noncomputable section
set_option autoImplicit false
namespace CassonDecompositionEnds
open Set Metric Topology Function
universe u
variable {width : ℕ → ℕ}
variable (parent : ∀ n, Fin (width (n+1)) → Fin (width n))

/-- Literal finite defining regions, without a shrinking or recognition field. -/
structure Regions (H : Type u) [TopologicalSpace H] where
  region : ∀ n, Fin (width n) → Set H
  compact : ∀ n v, IsCompact (region n v)
  nonempty : ∀ n v, (region n v).Nonempty
  nested : ∀ n v, region (n+1) v ⊆ region n (parent n v)
  disjoint : ∀ n, Pairwise (fun v w => Disjoint (region n v) (region n w))

abbrev Branch := ShrinkingEnds.Branch parent

namespace Regions
variable {parent} {H : Type u} [TopologicalSpace H] [T2Space H]
variable (S : Regions parent H)

def limitSet : Set H := ⋂ n, ⋃ v, S.region n v

def branchFiber (b : Branch parent) : Set H := ⋂ n, S.region n (b.val n)

theorem nonempty_branchFiber (b : Branch parent) : (S.branchFiber b).Nonempty := by
  apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
  · intro n
    simpa only [b.property n] using S.nested n (b.val (n+1))
  · exact fun n => S.nonempty n (b.val n)
  · exact S.compact 0 (b.val 0)
  · exact fun n => (S.compact n (b.val n)).isClosed

omit [T2Space H] in
theorem branchFiber_subset_limit (b : Branch parent) : S.branchFiber b ⊆ S.limitSet := by
  intro x hx
  exact mem_iInter.mpr fun n => mem_iUnion.mpr ⟨b.val n,mem_iInter.mp hx n⟩

def branchPoint (b : Branch parent) : H := (S.nonempty_branchFiber b).choose

theorem branchPoint_mem (b : Branch parent) : S.branchPoint b ∈ S.branchFiber b :=
  (S.nonempty_branchFiber b).choose_spec

/-- Points are equivalent precisely when equal, or in the same region at every
finite stage. The next lemmas identify the latter classes with entire branch fibers. -/
def Related (x y : H) : Prop := x=y ∨ ∀ n, ∃ v, x∈S.region n v ∧ y∈S.region n v

omit [T2Space H] in
theorem related_refl (x : H) : S.Related x x := Or.inl rfl

omit [T2Space H] in
theorem related_symm {x y : H} (h : S.Related x y) : S.Related y x := by
  rcases h with h|h
  · exact Or.inl h.symm
  · exact Or.inr fun n => by obtain ⟨v,hx,hy⟩:=h n; exact ⟨v,hy,hx⟩

omit [T2Space H] in
theorem related_trans {x y z : H} (hxy : S.Related x y) (hyz : S.Related y z) :
    S.Related x z := by
  rcases hxy with rfl|hxy
  · exact hyz
  rcases hyz with rfl|hyz
  · exact Or.inr hxy
  right
  intro n
  obtain ⟨v,hx,hy⟩:=hxy n
  obtain ⟨w,hy',hz⟩:=hyz n
  have he : v=w := by
    by_contra hne
    exact disjoint_left.mp (S.disjoint n hne) hy hy'
  exact ⟨v,hx,he.symm ▸ hz⟩

def setoid : Setoid H where
  r := S.Related
  iseqv := ⟨S.related_refl,fun h=>S.related_symm h,fun h k=>S.related_trans h k⟩

/-- Closedness uses finite unions of closed products, never shrinking diameters. -/
theorem isClosed_related : IsClosed {p : H×H | S.Related p.1 p.2} := by
  have he : {p : H×H | S.Related p.1 p.2}=
      ⋂ n, (diagonal H ∪ ⋃ v, S.region n v ×ˢ S.region n v) := by
    ext p
    constructor
    · rintro (h|h)
      · exact mem_iInter.mpr fun _=>Or.inl h
      · exact mem_iInter.mpr fun n=>Or.inr (mem_iUnion.mpr (h n))
    · intro hp
      by_cases he:p.1=p.2
      · exact Or.inl he
      · exact Or.inr fun n=>mem_iUnion.mp ((mem_iInter.mp hp n).resolve_left he)
  rw [he]
  exact isClosed_iInter fun n=>isClosed_diagonal.union
    (isCompact_iUnion fun v=>(S.compact n v).prod (S.compact n v)).isClosed

abbrev Space := Quotient S.setoid

def quotientMap : H → S.Space := Quotient.mk S.setoid

omit [T2Space H] in
theorem continuous_quotientMap : Continuous S.quotientMap := continuous_quotient_mk'

omit [T2Space H] in
theorem quotientMap_eq_iff (x y : H) : S.quotientMap x=S.quotientMap y ↔ S.Related x y :=
  Quotient.eq

instance quotient_t2Space [CompactSpace H] : T2Space S.Space :=
  DifferentialGeometry.Topology.t2Space_quotient_of_isClosed_rel S.isClosed_related

instance quotient_compactSpace [CompactSpace H] : CompactSpace S.Space := inferInstance

theorem related_branchPoint_iff (b : Branch parent) (x : H) :
    S.Related (S.branchPoint b) x ↔ x∈S.branchFiber b := by
  constructor
  · rintro (h|h)
    · exact h ▸ S.branchPoint_mem b
    · apply mem_iInter.mpr
      intro n
      obtain ⟨v,hp,hx⟩:=h n
      have hb:=mem_iInter.mp (S.branchPoint_mem b) n
      have he : v=b.val n := by
        by_contra hne
        exact disjoint_left.mp (S.disjoint n hne) hp hb
      exact he ▸ hx
  · intro hx
    exact Or.inr fun n=>⟨b.val n,mem_iInter.mp (S.branchPoint_mem b) n,mem_iInter.mp hx n⟩

/-- The whole preimage of a quotient end is its branch intersection, not a
selected singleton representative in the original space. -/
theorem quotient_branch_fiber (b : Branch parent) :
    S.quotientMap ⁻¹' {S.quotientMap (S.branchPoint b)}=S.branchFiber b := by
  ext x
  change S.quotientMap x=S.quotientMap (S.branchPoint b) ↔ _
  rw [eq_comm,S.quotientMap_eq_iff,S.related_branchPoint_iff]

omit [T2Space H] in
theorem singleton_off_limit {x : H} (hx : x∉S.limitSet) (y : H) :
    S.quotientMap y=S.quotientMap x ↔ y=x := by
  constructor
  · intro h
    rcases (S.quotientMap_eq_iff y x).mp h with h|h
    · exact h
    · exact False.elim (hx (mem_iInter.mpr fun n=>by
        obtain ⟨v,_hy,hx⟩:=h n
        exact mem_iUnion.mpr ⟨v,hx⟩))
  · rintro rfl; rfl

omit [T2Space H] in
/-- Every limit point determines its unique compatible branch, using actual
same-level disjointness and the given parent nesting. -/
theorem exists_unique_branch {x : H} (hx : x∈S.limitSet) :
    ∃! b : Branch parent, x∈S.branchFiber b := by
  have hex (n : ℕ) : ∃v, x∈S.region n v := mem_iUnion.mp (mem_iInter.mp hx n)
  let v (n : ℕ) : Fin (width n):=(hex n).choose
  have hv (n : ℕ) : x∈S.region n (v n):=(hex n).choose_spec
  have hp (n : ℕ) : parent n (v (n+1))=v n := by
    by_contra hne
    exact disjoint_left.mp (S.disjoint n hne) (S.nested n _ (hv (n+1))) (hv n)
  let b : Branch parent:=⟨v,hp⟩
  refine ⟨b,mem_iInter.mpr hv,?_⟩
  intro c hc
  apply Subtype.ext
  funext n
  by_contra hne
  exact disjoint_left.mp (S.disjoint n hne) (mem_iInter.mp hc n) (hv n)

end Regions
end CassonDecompositionEnds
