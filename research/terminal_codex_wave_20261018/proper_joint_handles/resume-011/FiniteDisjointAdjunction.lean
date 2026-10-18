import DifferentialGeometry.Topology.Attachment.Union

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Classical
namespace Poincare4D.FiniteDisjointAdjunction
open DifferentialGeometry.Topology

variable {ι X : Type} [Fintype ι] [TopologicalSpace X]
  {A B : ι → Type} [∀i,TopologicalSpace (B i)]
  {L Y : Set X} {Y₀ S : ι → Set X}
  (inc : ∀i,A i → B i) (φ : ∀i,A i → L)
  (e : ∀i,AdjunctionSpace (inc i) (φ i) ≃ₜ Y₀ i)

abbrev lower (i : ι) (x : L) : X := (e i (adjunctionLower (φ i) x)).val
abbrev cell (i : ι) (d : B i) : X := (e i (adjunctionCell (inc i) (φ i) d)).val

def sigmaInclusion (a : Sigma A) : Sigma B := ⟨a.1,inc a.1 a.2⟩
def sigmaAttaching (a : Sigma A) : L := φ a.1 a.2
abbrev Space := AdjunctionSpace (sigmaInclusion inc) (sigmaAttaching φ)

/-- Insert one actual quotient into the simultaneous quotient, with the same lower copy. -/
def insert (i : ι) : AdjunctionSpace (inc i) (φ i) → Space inc φ :=
  Quot.lift (Sum.elim (fun d => adjunctionCell (sigmaInclusion inc) (sigmaAttaching φ) ⟨i,d⟩)
    (adjunctionLower (sigmaAttaching φ))) (by
      rintro a b ⟨z,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
      · exact adjunction_coherence (sigmaInclusion inc) (sigmaAttaching φ) ⟨i,z⟩
      · exact (adjunction_coherence (sigmaInclusion inc) (sigmaAttaching φ) ⟨i,z⟩).symm)

variable (hsep : Pairwise fun i j => Disjoint (S i) (S j))
  (hoff : ∀i (x : L), x.val ∉ S i → lower inc φ e i x=x.val)
  (hstay : ∀i (x : L), x.val∈S i → lower inc φ e i x∈S i)
  (hcell : ∀i d,cell inc φ e i d∈S i)

/-- The lower map uses the unique actual closed support containing its point. -/
def patchedLower (x : L) : X :=
  if h : ∃i,x.val∈S i then lower inc φ e h.choose x else x.val

include hsep in
theorem patchedLower_local (i : ι) (x : L) (hx : x.val∈S i) :
    patchedLower inc φ e (S:=S) x=lower inc φ e i x := by
  have h : ∃j,x.val∈S j := ⟨i,hx⟩
  rw [patchedLower,dite_eq_left h]
  have hi : h.choose=i := by
    by_contra hn
    exact disjoint_left.mp (hsep hn) h.choose_spec hx
  rw [hi]

theorem patchedLower_outside (x : L) (hx : ∀i,x.val∉S i) :
    patchedLower inc φ e (S:=S) x=x.val := by
  rw [patchedLower,dite_eq_right (by simpa using hx)]

include hsep hoff in
theorem patchedLower_local_of_others (i : ι) (x : L) (hx : ∀j,j≠i → x.val∉S j) :
    patchedLower inc φ e (S:=S) x=lower inc φ e i x := by
  by_cases hi : x.val∈S i
  · exact patchedLower_local inc φ e hsep i x hi
  · rw [patchedLower_outside inc φ e x (fun j=>by
      by_cases he : j=i
      · simpa [he] using hi
      · exact hx j he),hoff i x hi]

include hsep hstay in
theorem patchedLower_mem_iff (i : ι) (x : L) :
    patchedLower inc φ e (S:=S) x∈S i ↔ x.val∈S i := by
  constructor
  · intro hx
    by_cases h : ∃j,x.val∈S j
    · obtain ⟨j,hj⟩ := h
      rw [patchedLower_local inc φ e hsep j x hj] at hx
      by_cases he : j=i
      · simpa [he] using hj
      · exact False.elim (disjoint_left.mp (hsep he) (hstay j x hj) hx)
    · rw [patchedLower,dite_eq_right h] at hx
      exact hx
  · intro hx
    rw [patchedLower_local inc φ e hsep i x hx]
    exact hstay i x hx

include hsep hoff in
theorem continuous_patchedLower (hclosed : ∀i,IsClosed (S i)) :
    Continuous (patchedLower inc φ e (S:=S)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : ∃i,x.val∈S i
  · obtain ⟨i,hi⟩ := hx
    have hn : ∀ᶠy : L in 𝓝 x,∀j,j≠i → y.val∉S j := by
      apply Filter.eventually_all.mpr
      intro j
      by_cases hj : j=i
      · exact Filter.Eventually.of_forall (fun _ h=>False.elim (h hj))
      · have hnot : x.val∉S j := fun h=>disjoint_left.mp (hsep hj) h hi
        have hh := (hclosed j).isOpen_compl.preimage (continuous_subtype_val : Continuous (Subtype.val : L→X))
        filter_upwards [hh.mem_nhds hnot] with y hy
        exact fun _=>hy
    have he : patchedLower inc φ e (S:=S) =ᶠ[𝓝 x] lower inc φ e i :=
      hn.mono (fun y hy=>patchedLower_local_of_others inc φ e hsep hoff i y hy)
    exact ((continuous_subtype_val.comp ((e i).continuous.comp
      (continuous_adjunctionLower (inc i) (φ i)))).continuousAt).congr he.symm
  · have hn : ∀ᶠy : L in 𝓝 x,∀i,y.val∉S i := by
      apply Filter.eventually_all.mpr
      intro i
      exact ((hclosed i).isOpen_compl.preimage continuous_subtype_val).mem_nhds
        (fun h=>hx ⟨i,h⟩)
    exact continuous_subtype_val.continuousAt.congr
      (hn.mono (fun y hy=>(patchedLower_outside inc φ e y hy).symm))

variable (hlocal : ∀i x,x∈S i → (x∈Y ↔ x∈Y₀ i))
  (hout : ∀x,(∀i,x∉S i) → (x∈Y ↔ x∈L))

include hsep hstay hlocal hout in
theorem patchedLower_mem (x : L) : patchedLower inc φ e (S:=S) x∈Y := by
  by_cases h : ∃i,x.val∈S i
  · obtain ⟨i,hi⟩ := h
    rw [patchedLower_local inc φ e hsep i x hi]
    exact (hlocal i _ (hstay i x hi)).mpr (e i (adjunctionLower (φ i) x)).property
  · have hn : ∀i,x.val∉S i := fun i hi=>h ⟨i,hi⟩
    rw [patchedLower_outside inc φ e x hn]
    exact (hout x.val hn).mpr x.property

omit [Fintype ι] in
include hcell hlocal in
theorem cell_mem (i : ι) (d : B i) : cell inc φ e i d∈Y :=
  (hlocal i _ (hcell i d)).mpr (e i (adjunctionCell (inc i) (φ i) d)).property

include hsep hoff hcell in
theorem seam (i : ι) (a : A i) :
    cell inc φ e i (inc i a)=patchedLower inc φ e (S:=S) (φ i a) := by
  have he : cell inc φ e i (inc i a)=lower inc φ e i (φ i a) :=
    congrArg (fun z=>(e i z).val) (adjunction_coherence (inc i) (φ i) a)
  have hm : (φ i a).val∈S i := by
    by_contra hn
    have hh := hcell i (inc i a)
    rw [he,hoff i _ hn] at hh
    exact hn hh
  rw [patchedLower_local inc φ e hsep i _ hm]
  exact he

def realization : Space inc φ → Y := Quot.lift
  (Sum.elim (fun d : Sigma B=>⟨cell inc φ e d.1 d.2,cell_mem inc φ e hcell hlocal _ _⟩)
    (fun x : L=>⟨patchedLower inc φ e (S:=S) x,patchedLower_mem inc φ e hsep hstay hlocal hout x⟩))
  (by
    rintro a b ⟨⟨i,z⟩,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact Subtype.ext (seam inc φ e hsep hoff hcell i z)
    · exact Subtype.ext (seam inc φ e hsep hoff hcell i z).symm)

theorem realization_continuous (hclosed : ∀i,IsClosed (S i)) :
    Continuous (realization inc φ e hsep hoff hstay hcell hlocal hout) := by
  apply continuous_quot_lift
  apply Continuous.sumElim
  · apply Continuous.subtype_mk
    apply continuous_sigma
    intro i
    exact continuous_subtype_val.comp ((e i).continuous.comp
      (continuous_adjunctionCell (inc i) (φ i)))
  · exact (continuous_patchedLower inc φ e hsep hoff hclosed).subtype_mk _

theorem realization_surjective :
    Surjective (realization inc φ e hsep hoff hstay hcell hlocal hout) := by
  intro y
  by_cases hy : ∃i,y.val∈S i
  · obtain ⟨i,hi⟩ := hy
    let yi : Y₀ i := ⟨y.val,(hlocal i _ hi).mp y.property⟩
    obtain ⟨z,hz⟩ := (e i).surjective yi
    revert hz
    refine Quot.induction_on z ?_
    intro s hs
    cases s with
    | inl d =>
      exact ⟨adjunctionCell (sigmaInclusion inc) (sigmaAttaching φ) ⟨i,d⟩,
        Subtype.ext (show cell inc φ e i d=y.val from congrArg (fun z : Y₀ i=>z.val) hs)⟩
    | inr x =>
      have he : lower inc φ e i x=y.val := congrArg Subtype.val hs
      have hx : x.val∈S i := by
        by_contra hn
        rw [hoff i x hn] at he
        exact hn (he.symm ▸ hi)
      refine ⟨adjunctionLower (sigmaAttaching φ) x,Subtype.ext ?_⟩
      exact (patchedLower_local inc φ e hsep i x hx).trans he
  · have hn : ∀i,y.val∉S i := fun i h=>hy ⟨i,h⟩
    let x : L := ⟨y.val,(hout y.val hn).mp y.property⟩
    exact ⟨adjunctionLower (sigmaAttaching φ) x,
      Subtype.ext (patchedLower_outside inc φ e x hn)⟩

theorem realization_injective :
    Injective (realization inc φ e hsep hoff hstay hcell hlocal hout) := by
  intro z w
  refine Quot.induction_on₂ z w ?_
  intro s t he
  have hv := congrArg Subtype.val he
  cases s with
  | inl d =>
    cases t with
    | inl d' =>
      change cell inc φ e d.1 d.2=cell inc φ e d'.1 d'.2 at hv
      have hi : d.1=d'.1 := by
        by_contra hn
        exact disjoint_left.mp (hsep hn) (hcell _ _) (hv.symm ▸ hcell _ _)
      obtain ⟨i,b⟩ := d
      obtain ⟨j,b'⟩ := d'
      dsimp at hi
      subst j
      exact congrArg (insert inc φ i) ((e i).injective (Subtype.ext hv))
    | inr x =>
      change cell inc φ e d.1 d.2=patchedLower inc φ e (S:=S) x at hv
      have hx : x.val∈S d.1 := (patchedLower_mem_iff inc φ e hsep hstay d.1 x).mp
        (hv ▸ hcell _ _)
      rw [patchedLower_local inc φ e hsep d.1 x hx] at hv
      exact congrArg (insert inc φ d.1) ((e d.1).injective (Subtype.ext hv))
  | inr x =>
    cases t with
    | inl d =>
      change patchedLower inc φ e (S:=S) x=cell inc φ e d.1 d.2 at hv
      have hx : x.val∈S d.1 := (patchedLower_mem_iff inc φ e hsep hstay d.1 x).mp
        (hv.symm ▸ hcell _ _)
      rw [patchedLower_local inc φ e hsep d.1 x hx] at hv
      exact congrArg (insert inc φ d.1) ((e d.1).injective (Subtype.ext hv))
    | inr y =>
      change patchedLower inc φ e (S:=S) x=patchedLower inc φ e (S:=S) y at hv
      by_cases hx : ∃i,x.val∈S i
      · obtain ⟨i,hi⟩ := hx
        have hy : y.val∈S i := (patchedLower_mem_iff inc φ e hsep hstay i y).mp
          (hv ▸ (patchedLower_mem_iff inc φ e hsep hstay i x).mpr hi)
        rw [patchedLower_local inc φ e hsep i x hi,
          patchedLower_local inc φ e hsep i y hy] at hv
        exact congrArg (insert inc φ i) ((e i).injective (Subtype.ext hv))
      · have hn : ∀i,x.val∉S i := fun i hi=>hx ⟨i,hi⟩
        have hn' : ∀i,y.val∉S i := by
          intro i hy
          exact hn i ((patchedLower_mem_iff inc φ e hsep hstay i x).mp
            (hv.symm ▸ (patchedLower_mem_iff inc φ e hsep hstay i y).mpr hy))
        rw [patchedLower_outside inc φ e x hn,patchedLower_outside inc φ e y hn'] at hv
        exact congrArg (adjunctionLower (sigmaAttaching φ)) (Subtype.ext hv)

def homeomorph [T2Space X] [CompactSpace L] [∀i,CompactSpace (B i)] (hclosed : ∀i,IsClosed (S i)) :
    Space inc φ ≃ₜ Y :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨realization_injective inc φ e hsep hoff hstay hcell hlocal hout,
      realization_surjective inc φ e hsep hoff hstay hcell hlocal hout⟩)
    (realization_continuous inc φ e hsep hoff hstay hcell hlocal hout hclosed)


theorem realization_protected (Q : Set X) (hQ : ∀i,Disjoint (S i) Q) (z : Space inc φ) :
    (realization inc φ e hsep hoff hstay hcell hlocal hout z).val∈Q ↔
      ∃x : L,x.val∈Q ∧ z=adjunctionLower (sigmaAttaching φ) x := by
  constructor
  · refine Quot.induction_on z ?_
    intro s hz
    cases s with
    | inl d => exact False.elim (disjoint_left.mp (hQ d.1) (hcell _ _) hz)
    | inr x =>
      refine ⟨x,?_,rfl⟩
      have hn : ∀i,x.val∉S i := by
        intro i hi
        exact disjoint_left.mp (hQ i)
          ((patchedLower_mem_iff inc φ e hsep hstay i x).mpr hi) hz
      change patchedLower inc φ e (S:=S) x∈Q at hz
      rwa [patchedLower_outside inc φ e x hn] at hz
  · rintro ⟨x,hx,rfl⟩
    change patchedLower inc φ e (S:=S) x∈Q
    rw [patchedLower_outside inc φ e x (fun i hi=>disjoint_left.mp (hQ i) hi hx)]
    exact hx

end Poincare4D.FiniteDisjointAdjunction
