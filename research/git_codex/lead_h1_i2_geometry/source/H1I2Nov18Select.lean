import H1I2Nov18Gap

noncomputable section
open Set Function Topology
namespace Poincare4D.H1.Handle.H1I2

/-- It suffices to keep one actual gap per ordered pair of local equivalence
classes. Compactness supplies finite class representatives even if the old
path has infinitely many gaps. -/
theorem finite_gap_selection {K : Set ℝ} (hK : IsCompact K)
    (r : K → K → Prop) (hr : Equivalence r)
    (hopen : ∀ a : K, IsOpen {b : K | r a b}) :
    ∃ S : Finset (K × K),
      (∀ z ∈ S, FrontierGap K z.1 z.2) ∧
      ∀ a b : K, FrontierGap K a b →
        ∃ z ∈ S, r a z.1 ∧ r b z.2 := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let V : K → Set K := fun a => {b | r a b}
  have hcov : (univ : Set K) ⊆ ⋃ a, V a := fun a _ => mem_iUnion.mpr ⟨a,hr.refl a⟩
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover V hopen hcov
  have rep (a : K) : ∃ u ∈ T, r u a := by
    have h := hT (mem_univ a)
    simp only [mem_iUnion, V, mem_ofPred_eq] at h
    obtain ⟨u,hu,hua⟩ := h
    exact ⟨u,hu,hua⟩
  let witnesses : K × K → Prop := fun uv =>
    ∃ z : K × K, FrontierGap K z.1 z.2 ∧ r uv.1 z.1 ∧ r uv.2 z.2
  let pairs := (T ×ˢ T).filter witnesses
  let f : pairs → K × K := fun uv =>
    Classical.choose ((Finset.mem_filter.mp uv.property).2)
  have hf (uv : pairs) : FrontierGap K (f uv).1 (f uv).2 ∧
      r uv.val.1 (f uv).1 ∧ r uv.val.2 (f uv).2 :=
    Classical.choose_spec ((Finset.mem_filter.mp uv.property).2)
  refine ⟨pairs.attach.image f,?_,?_⟩
  · intro z hz
    obtain ⟨uv,_,rfl⟩ := Finset.mem_image.mp hz
    exact (hf uv).1
  · intro a b hab
    obtain ⟨u,hu,hua⟩ := rep a
    obtain ⟨v,hv,hvb⟩ := rep b
    let uv : pairs := ⟨(u,v),Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hu,hv⟩,⟨(a,b),hab,hua,hvb⟩⟩⟩
    exact ⟨f uv,Finset.mem_image.mpr ⟨uv,Finset.mem_attach _ _,rfl⟩,
      hr.trans (hr.symm hua) (hf uv).2.1,hr.trans (hr.symm hvb) (hf uv).2.2⟩

/-- Openness of the original local classes passes to every coarser equivalence. -/
theorem open_coarser_classes {K : Set ℝ} {r s : K → K → Prop}
    (hs : Equivalence s) (hle : ∀ a b, r a b → s a b)
    (hopen : ∀ a, IsOpen {b | r a b}) (hr : ∀ a, r a a) (a : K) :
    IsOpen {b | s a b} := by
  have he : {b | s a b} = ⋃ c : {c // s a c}, {b | r c.val b} := by
    ext b
    change s a b ↔ b ∈ ⋃ c : {c // s a c}, {b | r c.val b}
    rw [mem_iUnion]
    exact ⟨fun h => ⟨⟨b,h⟩,hr b⟩,fun ⟨c,h⟩ => hs.trans c.property (hle c.val b h)⟩
  rw [he]
  exact isOpen_iUnion (fun c => hopen c.val)

end Poincare4D.H1.Handle.H1I2
