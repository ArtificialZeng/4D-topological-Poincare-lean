import CompactQuotientTarget
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Compactness.Compact

/-!
# Quotients of compact metric spaces by closed equivalence relations (proof)

Proof of the frozen `compactQuotientTarget`.

1. The quotient `Quotient s` of a compact metric space by a closed equivalence relation, with the quotient topology:
   the quotient map is closed (`isClosedMap_mk`: the saturation of a closed set is the projection of a compact set);
   the quotient is Hausdorff (`t2Space_quotient`: two classes are disjoint closed sets, separated by open sets, and
   the saturated cores of these have disjoint open images) and second countable (`secondCountable_quotient`: the
   images of the saturated cores of the finite unions of a countable basis form a basis, since a class is compact).
   Urysohn's metrization theorem gives the metric.
2. The relation of a null family: off the relation, the pair has a neighbourhood on which the distance stays above
   `δ` and which misses the finitely many products `C i × C i` of the `δ`-large members.
3. Factorization: a continuous surjection of a compact space onto a Hausdorff space is a quotient map.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.CompactQuotient

open Set Topology

section Quot

variable {X : Type} [MetricSpace X] [CompactSpace X] (s : Setoid X)

/-- The quotient map of a closed equivalence relation on a compact metric space is closed. -/
theorem isClosedMap_mk (hcl : IsClosed {p : X × X | s.r p.1 p.2}) :
    IsClosedMap (Quotient.mk s : X → Quotient s) := by
  intro A hA
  have hq : IsQuotientMap (Quotient.mk s : X → Quotient s) := isQuotientMap_quotient_mk'
  rw [← hq.isCoinducing.isClosed_preimage]
  have hset : (Quotient.mk s : X → Quotient s) ⁻¹' (Quotient.mk s '' A) =
      Prod.snd '' ({p : X × X | s.r p.1 p.2} ∩ (A ×ˢ (univ : Set X))) := by
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨(x, y), ⟨Quotient.exact hxy, hx, mem_univ _⟩, rfl⟩
    · rintro ⟨⟨x, y'⟩, ⟨hr, hx, -⟩, rfl⟩
      exact ⟨x, hx, Quotient.sound hr⟩
  rw [hset]
  exact ((hcl.inter (hA.prod isClosed_univ)).isCompact.image continuous_snd).isClosed

omit [CompactSpace X] in
/-- The class of a point is closed. -/
theorem isClosed_class (hcl : IsClosed {p : X × X | s.r p.1 p.2}) (x : X) : IsClosed {z : X | s.r x z} :=
  hcl.preimage (continuous_const.prodMk continuous_id)

omit [MetricSpace X] [CompactSpace X] in
/-- The image of the saturated core of a neighbourhood of a class contains the class. -/
theorem mk_mem_core {x : X} {U : Set X} (hU : {z : X | s.r x z} ⊆ U) :
    Quotient.mk s x ∈ (Quotient.mk s '' Uᶜ)ᶜ := by
  rintro ⟨z, hz, hzx⟩
  exact hz (hU (Quotient.exact hzx.symm))

omit [MetricSpace X] [CompactSpace X] in
/-- A point whose class lies in the core lies in the set. -/
theorem mem_of_mk_mem_core {z : X} {U : Set X} (h : Quotient.mk s z ∈ (Quotient.mk s '' Uᶜ)ᶜ) : z ∈ U := by
  by_contra hz
  exact h ⟨z, hz, rfl⟩

theorem t2Space_quotient (hcl : IsClosed {p : X × X | s.r p.1 p.2}) : T2Space (Quotient s) := by
  have hcm := isClosedMap_mk s hcl
  refine ⟨fun a b hab => ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep a
  obtain ⟨y, rfl⟩ := Quotient.exists_rep b
  have hnr : ¬ s.r x y := fun h => hab (Quotient.sound h)
  have hdisj : Disjoint {z : X | s.r x z} {z : X | s.r y z} := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    exact hnr (s.trans hz1 (s.symm hz2))
  obtain ⟨U, V, hU, hV, hFU, hFV, hUV⟩ :=
    normal_separation (isClosed_class s hcl x) (isClosed_class s hcl y) hdisj
  refine ⟨(Quotient.mk s '' Uᶜ)ᶜ, (Quotient.mk s '' Vᶜ)ᶜ, (hcm _ hU.isClosed_compl).isOpen_compl,
    (hcm _ hV.isClosed_compl).isOpen_compl, mk_mem_core s hFU, mk_mem_core s hFV, ?_⟩
  rw [Set.disjoint_left]
  intro c hc1 hc2
  obtain ⟨z, rfl⟩ := Quotient.exists_rep c
  exact Set.disjoint_left.1 hUV (mem_of_mk_mem_core s hc1) (mem_of_mk_mem_core s hc2)

theorem secondCountable_quotient (hcl : IsClosed {p : X × X | s.r p.1 p.2}) :
    SecondCountableTopology (Quotient s) := by
  have hcm := isClosedMap_mk s hcl
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis X
  have hUc : ((fun t : Set (Set X) => ⋃₀ t) '' {t | t.Finite ∧ t ⊆ b}).Countable :=
    (Set.countable_ofPred_finite_subset hbc).image _
  have hUo : ∀ U ∈ (fun t : Set (Set X) => ⋃₀ t) '' {t | t.Finite ∧ t ⊆ b}, IsOpen U := by
    rintro _ ⟨t, ⟨-, htb⟩, rfl⟩
    exact isOpen_sUnion fun u hu => hb.isOpen (htb hu)
  have hbasis : TopologicalSpace.IsTopologicalBasis
      ((fun U : Set X => (Quotient.mk s '' Uᶜ)ᶜ) '' ((fun t : Set (Set X) => ⋃₀ t) '' {t | t.Finite ∧ t ⊆ b})) := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨U, hU, rfl⟩
      exact (hcm _ (hUo U hU).isClosed_compl).isOpen_compl
    · intro a W haW hW
      obtain ⟨x, rfl⟩ := Quotient.exists_rep a
      have hO : IsOpen ((Quotient.mk s : X → Quotient s) ⁻¹' W) := hW.preimage continuous_quotient_mk'
      have hFc : IsCompact {z : X | s.r x z} := (isClosed_class s hcl x).isCompact
      have hFO : {z : X | s.r x z} ⊆ (Quotient.mk s : X → Quotient s) ⁻¹' W := fun z hz => by
        show Quotient.mk s z ∈ W
        rw [← Quotient.sound hz]
        exact haW
      have hch : ∀ z ∈ {z : X | s.r x z}, ∃ v ∈ b, z ∈ v ∧ v ⊆ (Quotient.mk s : X → Quotient s) ⁻¹' W :=
        fun z hz => hb.exists_subset_of_mem_open (hFO hz) hO
      choose! v hvb hzv hvO using hch
      obtain ⟨t, hts, hcov⟩ := hFc.elim_nhds_subcover v
        (fun z hz => (hb.isOpen (hvb z hz)).mem_nhds (hzv z hz))
      have hFU : {z : X | s.r x z} ⊆ ⋃₀ (v '' (t : Set X)) := by
        intro z hz
        obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (hcov hz)
        exact ⟨v w, ⟨w, hw, rfl⟩, hzw⟩
      have hUO : ⋃₀ (v '' (t : Set X)) ⊆ (Quotient.mk s : X → Quotient s) ⁻¹' W := by
        rintro z ⟨_, ⟨w, hw, rfl⟩, hzw⟩
        exact hvO w (hts w hw) hzw
      refine ⟨(Quotient.mk s '' (⋃₀ (v '' (t : Set X)))ᶜ)ᶜ, ⟨⋃₀ (v '' (t : Set X)), ⟨v '' (t : Set X),
        ⟨(Finset.finite_toSet t).image v, ?_⟩, rfl⟩, rfl⟩, mk_mem_core s hFU, ?_⟩
      · rintro _ ⟨w, hw, rfl⟩
        exact hvb w (hts w hw)
      · intro c hc
        obtain ⟨z, rfl⟩ := Quotient.exists_rep c
        exact hUO (mem_of_mk_mem_core s hc)
  exact hbasis.secondCountableTopology (hUc.image _)

end Quot

/-- **The quotient of a compact metric space by a closed equivalence relation.** -/
theorem exists_compactQuotient {X : Type} [MetricSpace X] [CompactSpace X] (r : X → X → Prop)
    (hr : Equivalence r) (hcl : IsClosed {p : X × X | r p.1 p.2}) :
    ∃ (Y : Type) (_ : MetricSpace Y) (q : X → Y), CompactSpace Y ∧ Continuous q ∧ Function.Surjective q ∧
      ∀ x y : X, q x = q y ↔ r x y := by
  let s : Setoid X := ⟨r, hr⟩
  have hcl' : IsClosed {p : X × X | s.r p.1 p.2} := hcl
  have : T2Space (Quotient s) := t2Space_quotient s hcl'
  have : SecondCountableTopology (Quotient s) := secondCountable_quotient s hcl'
  have : TopologicalSpace.MetrizableSpace (Quotient s) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  refine ⟨Quotient s, TopologicalSpace.metrizableSpaceMetric (Quotient s), Quotient.mk s, ?_, ?_, ?_, ?_⟩
  · exact Quotient.compactSpace
  · exact continuous_quotient_mk'
  · exact Quotient.exists_rep
  · intro x y
    exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- The relation of a family of pairwise disjoint sets is an equivalence relation. -/
theorem familyRel_equivalence {X ι : Type} (C : ι → Set X) (hdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j)) :
    Equivalence (FamilyRel C) where
  refl := fun _ => Or.inl rfl
  symm := by
    rintro x y (h | ⟨i, hx, hy⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨i, hy, hx⟩
  trans := by
    rintro x y z (h1 | ⟨i, hx, hy⟩) h2
    · rw [h1]
      exact h2
    · rcases h2 with h2 | ⟨j, hy', hz⟩
      · rw [← h2]
        exact Or.inr ⟨i, hx, hy⟩
      · by_cases hij : i = j
        · rw [← hij] at hz
          exact Or.inr ⟨i, hx, hz⟩
        · exact absurd hy' (Set.disjoint_left.1 (hdisj i j hij) hy)

/-- The relation of a null family of closed sets is closed. -/
theorem isClosed_familyRel {X : Type} [MetricSpace X] {ι : Type} (C : ι → Set X) (hC : ∀ i, IsClosed (C i))
    (hnull : ∀ δ : ℝ, 0 < δ → {i | ∃ x ∈ C i, ∃ x' ∈ C i, δ ≤ dist x x'}.Finite) :
    IsClosed {p : X × X | FamilyRel C p.1 p.2} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x, y⟩ hxy
  have hne : x ≠ y := fun h => hxy (Or.inl h)
  have hall : ∀ i, ¬ (x ∈ C i ∧ y ∈ C i) := fun i h => hxy (Or.inr ⟨i, h⟩)
  have hd : 0 < dist x y := dist_pos.2 hne
  have hF := hnull (dist x y / 2) (half_pos hd)
  have hO : IsOpen {p : X × X | dist x y / 2 < dist p.1 p.2} :=
    isOpen_lt continuous_const (continuous_fst.dist continuous_snd)
  have hI : IsOpen (⋂ i ∈ {i | ∃ x' ∈ C i, ∃ x'' ∈ C i, dist x y / 2 ≤ dist x' x''}, (C i ×ˢ C i)ᶜ) :=
    hF.isOpen_biInter fun i _ => ((hC i).prod (hC i)).isOpen_compl
  have hmem : (x, y) ∈ {p : X × X | dist x y / 2 < dist p.1 p.2} ∩
      ⋂ i ∈ {i | ∃ x' ∈ C i, ∃ x'' ∈ C i, dist x y / 2 ≤ dist x' x''}, (C i ×ˢ C i)ᶜ := by
    refine ⟨?_, mem_iInter₂.2 fun i _ h => hall i ⟨h.1, h.2⟩⟩
    show dist x y / 2 < dist x y
    linarith
  refine Filter.mem_of_superset ((hO.inter hI).mem_nhds hmem) ?_
  rintro ⟨a, c⟩ ⟨hac, hacI⟩ hrel
  have hac' : dist x y / 2 < dist a c := hac
  rcases hrel with h | ⟨i, ha, hc⟩
  · have h' : a = c := h
    rw [h', dist_self] at hac'
    linarith
  · exact (mem_iInter₂.1 hacI i ⟨a, ha, c, hc, hac'.le⟩) ⟨ha, hc⟩

/-- A continuous map constant on the fibres of a continuous surjection of a compact metric space factors. -/
theorem exists_factor {X Y Z : Type} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [MetricSpace Z] (q : X → Y)
    (f : X → Z) (hq : Continuous q) (hqs : Function.Surjective q) (hf : Continuous f)
    (hfq : ∀ x y, q x = q y → f x = f y) : ∃ g : Y → Z, Continuous g ∧ ∀ x, g (q x) = f x := by
  have hqm : IsQuotientMap q := hq.isClosedMap.isQuotientMap hq hqs
  have hg : ∀ x, f (Function.surjInv hqs (q x)) = f x := fun x => hfq _ _ (Function.surjInv_eq hqs (q x))
  refine ⟨fun y => f (Function.surjInv hqs y), ?_, hg⟩
  rw [hqm.continuous_iff]
  have he : (fun y => f (Function.surjInv hqs y)) ∘ q = f := funext hg
  rw [he]
  exact hf

/-- **Quotients of compact metric spaces by closed equivalence relations.** -/
theorem compactQuotient_holds : compactQuotientTarget :=
  ⟨fun r hr hcl => exists_compactQuotient r hr hcl,
    fun C hC hdisj hnull => ⟨familyRel_equivalence C hdisj, isClosed_familyRel C hC hnull⟩,
    fun q f hq hqs hf hfq => exists_factor q f hq hqs hf hfq⟩

end Poincare4D.CompactQuotient
