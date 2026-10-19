import ProtectedHandleAdjoining
import PartialStageGlobalization

noncomputable section
set_option autoImplicit false
open Set Topology
open LashofHandleContract (RegularFamily Cube)
open LashofChartHandleAssembly (ProtectedAdjoiningOn)

namespace LashofOrderedGlobalization

variable {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q]

private structure Stage (k : ℕ) (D : Set M) (f : RegularFamily (Cube k) M Q) where
  domain : TopologicalSpace.Opens M
  family : RegularFamily (Cube k × unitInterval) domain Q
  contains : D ⊆ domain
  front : ∀ (p : Cube k) (x : domain), family.eval ((p,0),x) = f.eval (p,x.val)

private def Follows {k : ℕ} {D D' : Set M} {f : RegularFamily (Cube k) M Q}
    (T : Set M) (s : Stage k D f) (t : Stage k D' f) : Prop :=
  (∀ x : M, x ∉ T → (x ∈ t.domain ↔ x ∈ s.domain)) ∧
  (∀ (p : Cube k × unitInterval) (x : M) (hs : x ∈ s.domain)
    (ht : x ∈ t.domain), x ∉ T →
      t.family.eval (p,⟨x,ht⟩) = s.family.eval (p,⟨x,hs⟩)) ∧
  (∀ (p : Cube k × unitInterval) (x : M) (hs : x ∈ s.domain)
    (ht : x ∈ t.domain), x ∈ D →
      t.family.eval (p,⟨x,ht⟩) = s.family.eval (p,⟨x,hs⟩))

private theorem exists_next {k : ℕ} {D D' K X : Set M}
    {f : RegularFamily (Cube k) M Q} (T : TopologicalSpace.Opens M)
    (hnext : D' = D ∪ K) (hD : IsClosed D) (hXD : X ⊆ D)
    (hKD : K ∩ D ⊆ X) (hKT : K ⊆ T)
    (hlift : ProtectedAdjoiningOn (Q := Q) K X) (s : Stage k D f) :
    ∃ t : Stage k D' f, Follows (T : Set M) s t := by
  obtain ⟨N,W,hKN,_hNT,hDW,hWU,_hWout,hout,F,hfront,hW,_hgerm,hval⟩ :=
    hlift k s.domain T D hD s.contains hXD hKD hKT f s.family s.front
  have hcontains : D' ⊆ N ⊔ W := by
    rw [hnext]
    intro x hx
    rcases hx with hx | hx
    · exact Or.inr (hDW hx)
    · exact Or.inl (hKN hx)
  let t : Stage k D' f := ⟨N ⊔ W,F,hcontains,hfront⟩
  refine ⟨t,hout,?_,?_⟩
  · intro p x hs ht hx
    obtain ⟨hz,he⟩ := hval p x hs hx
    exact he
  · intro p x hs ht hx
    exact hW p ⟨x,hDW hx⟩

/-- Construct all partial stages from actual local protected adjoining, then
globalize them. No selected sequence, local tail certificate or limit is an
input. The original whole front and initial protected values are retained. -/
theorem exists_global_of_ordered_protected_adjoining
    (k : ℕ) (D K X : ℕ → Set M) (T : ℕ → TopologicalSpace.Opens M)
    (hD : ∀ n, IsClosed (D n)) (hnext : ∀ n, D (n+1) = D n ∪ K n)
    (hXD : ∀ n, X n ⊆ D n) (hKD : ∀ n, K n ∩ D n ⊆ X n)
    (hKT : ∀ n, K n ⊆ T n) (hT : LocallyFinite (fun n => (T n : Set M)))
    (hlift : ∀ n, ProtectedAdjoiningOn (Q := Q) (K n) (X n))
    (hcover : ∀ x : M, ∃ n, x ∈ D n)
    (f : RegularFamily (Cube k) M Q)
    (U : TopologicalSpace.Opens M) (hDU : D 0 ⊆ U)
    (g : RegularFamily (Cube k × unitInterval) U Q)
    (hfront : ∀ (p : Cube k) (x : U), g.eval ((p,0),x) = f.eval (p,x.val)) :
    ∃ F : RegularFamily (Cube k × unitInterval) M Q,
      (∀ (p : Cube k) (x : M), F.eval ((p,0),x) = f.eval (p,x)) ∧
      (∀ (p : Cube k × unitInterval) (x : M) (hx : x ∈ D 0),
        F.eval (p,x) = g.eval (p,⟨x,hDU hx⟩)) := by
  classical
  have hchoose : ∀ n (s : Stage k (D n) f),
      ∃ t : Stage k (D (n+1)) f, Follows (T n : Set M) s t := by
    intro n s
    exact exists_next (T n) (hnext n) (hD n) (hXD n) (hKD n) (hKT n) (hlift n) s
  choose advance hadvance using hchoose
  let initial : Stage k (D 0) f := ⟨U,g,hDU,hfront⟩
  let stages : ∀ n, Stage k (D n) f :=
    fun n => Nat.rec initial (fun j s => advance j s) n
  have hstep (n : ℕ) : Follows (T n : Set M) (stages n) (stages (n+1)) :=
    hadvance n (stages n)
  have hmono : Monotone D := monotone_nat_of_le_succ (fun n => by
    rw [hnext n]
    exact subset_union_left)
  obtain ⟨F,hF⟩ := LashofSpatialPasting.exists_partial_limit_of_protected_exhaustion
    (fun n => (stages n).domain) (fun n => (stages n).family)
    (fun n => (T n : Set M)) D hT hmono (fun n => (stages n).contains) hcover
    (fun n x hx hn => ((hstep n).1 x hx).mpr hn)
    (fun n p x hs ht hx => (hstep n).2.1 p x hs ht hx)
  have hinitial : ∀ n (p : Cube k × unitInterval) (x : M) (hx : x ∈ D 0),
      (stages n).family.eval (p,⟨x,(stages n).contains (hmono (Nat.zero_le n) hx)⟩) =
        g.eval (p,⟨x,hDU hx⟩) := by
    intro n
    induction n with
    | zero => exact fun _ _ _ => rfl
    | succ n ih =>
      intro p x hx
      exact ((hstep n).2.2 p x
        ((stages n).contains (hmono (Nat.zero_le n) hx))
        ((stages (n+1)).contains (hmono (Nat.zero_le (n+1)) hx))
        (hmono (Nat.zero_le n) hx)).trans (ih p x hx)
  refine ⟨F,?_,?_⟩
  · intro p x
    obtain ⟨W,hx,N,he⟩ := hF x
    obtain ⟨hWN,heq⟩ := he N le_rfl
    exact (heq (p,0) ⟨x,hx⟩).trans ((stages N).front p ⟨x,hWN hx⟩)
  · intro p x hx
    obtain ⟨W,hxW,N,he⟩ := hF x
    obtain ⟨hWN,heq⟩ := he N le_rfl
    exact (heq p ⟨x,hxW⟩).trans (hinitial N p x hx)

/-- Literal finite prefixes of the ordered original cores. -/
def protectedPrefix (D : Set M) (K : ℕ → Set M) : ℕ → Set M
  | 0 => D
  | n+1 => protectedPrefix D K n ∪ K n

/-- Compact original cores give closed prefixes and actual late coverage;
the ordered partial families are still constructed by the theorem above. -/
theorem exists_global_of_ordered_compact_cores [T2Space M]
    (k : ℕ) (D : Set M) (K X : ℕ → Set M) (T : ℕ → TopologicalSpace.Opens M)
    (hD : IsClosed D) (hK : ∀ n, IsCompact (K n))
    (hXD : ∀ n, X n ⊆ protectedPrefix D K n)
    (hKD : ∀ n, K n ∩ protectedPrefix D K n ⊆ X n)
    (hKT : ∀ n, K n ⊆ T n) (hT : LocallyFinite (fun n => (T n : Set M)))
    (hlift : ∀ n, ProtectedAdjoiningOn (Q := Q) (K n) (X n))
    (hcover : ∀ x : M, x ∈ D ∨ ∃ n, x ∈ K n)
    (f : RegularFamily (Cube k) M Q)
    (U : TopologicalSpace.Opens M) (hDU : D ⊆ U)
    (g : RegularFamily (Cube k × unitInterval) U Q)
    (hfront : ∀ (p : Cube k) (x : U), g.eval ((p,0),x) = f.eval (p,x.val)) :
    ∃ F : RegularFamily (Cube k × unitInterval) M Q,
      (∀ (p : Cube k) (x : M), F.eval ((p,0),x) = f.eval (p,x)) ∧
      (∀ (p : Cube k × unitInterval) (x : M) (hx : x ∈ D),
        F.eval (p,x) = g.eval (p,⟨x,hDU hx⟩)) := by
  have hclosed : ∀ n, IsClosed (protectedPrefix D K n) := by
    intro n
    induction n with
    | zero => exact hD
    | succ n ih => exact ih.union (hK n).isClosed
  have hcov : ∀ x : M, ∃ n, x ∈ protectedPrefix D K n := by
    intro x
    rcases hcover x with hx | ⟨n,hx⟩
    · exact ⟨0,hx⟩
    · exact ⟨n+1,Or.inr hx⟩
  exact exists_global_of_ordered_protected_adjoining k (protectedPrefix D K) K X T
    hclosed (fun _ => rfl) hXD hKD hKT hT hlift hcov f U hDU g hfront

private theorem unit_neighborhood_lift (K X : Set Unit) :
    LashofNeighborhoodLiftTransport.NeighborhoodLiftOn Unit Unit K X := by
  intro V hKV k U f g hfg
  let F := (RegularFamily.identity (Cube k × unitInterval) Unit).restrict V
  obtain ⟨O,hXO,hOV,hOU,_heq⟩ := hfg
  exact ⟨V,hKV,le_rfl,F,(fun _ _ => Subsingleton.elim _ _),
    O,hXO,hOV,hOU,(fun _ _ => Subsingleton.elim _ _)⟩

/-- A nonempty original space is built from an EMPTY initial domain and one
nonempty core. The actual countable producer, rather than an assumed global
family, supplies the result, for every parameter dimension. -/
theorem one_nonempty_core_example (k : ℕ) :
    ∃ F : RegularFamily (Cube k × unitInterval) Unit Unit,
      ∀ p x, F.eval (p,x) = x := by
  let D : Set Unit := ∅
  let K : ℕ → Set Unit := fun n => if n = 0 then univ else ∅
  let X : ℕ → Set Unit := fun _ => ∅
  let T : ℕ → TopologicalSpace.Opens Unit := fun n => if n = 0 then ⊤ else ⊥
  have hK : ∀ n, IsCompact (K n) := fun _ => (Set.toFinite _).isCompact
  have hXD : ∀ n, X n ⊆ protectedPrefix D K n := fun _ => empty_subset _
  have hKD : ∀ n, K n ∩ protectedPrefix D K n ⊆ X n := by
    intro n
    by_cases hn : n = 0
    · subst n
      simp [K,D,X,protectedPrefix]
    · simp [K,X,hn]
  have hKT : ∀ n, K n ⊆ T n := by
    intro n
    by_cases hn : n = 0 <;> simp [K,T,hn]
  have hT : LocallyFinite (fun n => (T n : Set Unit)) := by
    intro x
    refine ⟨univ,Filter.univ_mem,?_⟩
    apply (Set.finite_singleton (0 : ℕ)).subset
    intro n hn
    by_contra hne
    have hn0 : n ≠ 0 := hne
    simp [T,hn0] at hn
  have hlift : ∀ n, ProtectedAdjoiningOn (Q := Unit) (K n) (X n) :=
    fun n => LashofChartHandleAssembly.protected_adjoining (hK n)
      (unit_neighborhood_lift (K n) (X n))
  have hcover : ∀ x : Unit, x ∈ D ∨ ∃ n, x ∈ K n := by
    intro x
    exact Or.inr ⟨0,by simp [K]⟩
  let f := RegularFamily.identity (Cube k) Unit
  let U : TopologicalSpace.Opens Unit := ⊥
  let g := (RegularFamily.identity (Cube k × unitInterval) Unit).restrict U
  obtain ⟨F,_hf,_hg⟩ := exists_global_of_ordered_compact_cores k D K X T
    isClosed_empty hK hXD hKD hKT hT hlift hcover f U (empty_subset _) g
    (fun _ _ => Subsingleton.elim _ _)
  exact ⟨F,fun _ _ => Subsingleton.elim _ _⟩

end LashofOrderedGlobalization
