import Submission.P4D.Port436
import Submission.P4D.CompactLocalHomeomorph
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Homeomorph.Lemmas

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-!
# Nearby regular immersions over an actual compact-source neighbourhood

This constructs the compact-neighbourhood factorization in Lashof, Aarhus 1970,
pp.310--311. The inverse branch comes from the actual open embedding of
`(x,y) ↦ (x,f y)` near the compact diagonal. Regularity always means that the
map of total parameter products is a local homeomorphism.
-/

noncomputable section
set_option autoImplicit false

open Set Topology

namespace NearbyImmersionFactorization

variable {P M N : Type*} [TopologicalSpace P] [TopologicalSpace M] [TopologicalSpace N]

private theorem localHomeomorph_id_prod {f : M → N} (hf : IsLocalHomeomorph f) :
    IsLocalHomeomorph (fun q : P × M => (q.1, f q.2)) := by
  intro q
  obtain ⟨e, he, hfe⟩ := hf q.2
  refine ⟨(OpenPartialHomeomorph.refl P).prod e, ⟨mem_univ _, he⟩, ?_⟩
  funext z
  exact Prod.ext rfl (congrFun hfe z.2)

/-- A jointly continuous nearby family has one jointly continuous actual inverse
branch on a rectangular open neighbourhood of the compact source. No fibrewise
immersion assumption is needed for this intermediate factorization. -/
theorem exists_continuous_factorization_near_compact
    [T2Space M] [T2Space N] {f : M → N} (hf : IsLocalHomeomorph f)
    (p₀ : P) {K : Set M} (hK : IsCompact K) (g : P × M → N)
    (hg : Continuous g) (hg₀ : ∀ x, g (p₀, x) = f x) :
    ∃ (V : TopologicalSpace.Opens P) (hp₀ : p₀ ∈ V) (L : TopologicalSpace.Opens M),
      K ⊆ L ∧ ∃ h : C(V × L, M),
        (∀ x : L, h (⟨p₀, hp₀⟩, x) = x.1) ∧
        (∀ q : V × L, f (h q) = g (q.1.1, q.2.1)) := by
  let J : M × M → M × N := fun q => (q.1, f q.2)
  have hJ : IsLocalHomeomorph J := localHomeomorph_id_prod hf
  have hdK : IsCompact ((fun x : M => (x, x)) '' K) :=
    hK.image (continuous_id.prodMk continuous_id)
  have hiK : InjOn J ((fun x : M => (x, x)) '' K) := by
    rintro a ⟨x, hx, rfl⟩ b ⟨y, hy, rfl⟩ he
    exact congrArg (fun z : M => (z, z)) (congrArg Prod.fst he)
  obtain ⟨U, hU, hKU, hJU⟩ := hJ.exists_open_isOpenEmbedding_of_isCompact hdK hiK
  let e : U ≃ₜ range (U.domRestrict J) := hJU.isEmbedding.toHomeomorph
  let a : P × M → M × N := fun q => (q.2, g q)
  have ha : Continuous a := continuous_snd.prodMk hg
  let W : Set (P × M) :=
    a ⁻¹' range (U.domRestrict J) ∩ (fun q => (q.2, q.2)) ⁻¹' U
  have hW : IsOpen W :=
    (hJU.isOpen_range.preimage ha).inter
      (hU.preimage (continuous_snd.prodMk continuous_snd))
  have hbase : ({p₀} : Set P) ×ˢ K ⊆ W := by
    rintro ⟨p, x⟩ ⟨hp, hx⟩
    have hpx : p = p₀ := mem_singleton_iff.mp hp
    subst p
    have hdiag : (x, x) ∈ U := hKU ⟨x, hx, rfl⟩
    refine ⟨?_, hdiag⟩
    refine ⟨⟨(x, x), hdiag⟩, ?_⟩
    exact Prod.ext rfl (hg₀ x).symm
  obtain ⟨V, L, hV, hL, hpV, hKL, hVL⟩ :=
    generalized_tube_lemma isCompact_singleton hK hW hbase
  have hp₀ : p₀ ∈ V := hpV (mem_singleton p₀)
  let qmap : V × L → range (U.domRestrict J) :=
    fun q => ⟨a (q.1.1, q.2.1), (hVL ⟨q.1.2, q.2.2⟩).1⟩
  have hqmap : Continuous qmap :=
    (ha.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  let h : C(V × L, M) :=
    ⟨fun q => (e.symm (qmap q)).1.2,
      continuous_snd.comp (continuous_subtype_val.comp (e.symm.continuous.comp hqmap))⟩
  refine ⟨⟨V, hV⟩, hp₀, ⟨L, hL⟩, hKL, h, ?_, ?_⟩
  · intro x
    let d : U := ⟨(x.1, x.1),
      (hVL (show (p₀, x.1) ∈ V ×ˢ L from ⟨hp₀, x.2⟩)).2⟩
    have heq : qmap (⟨p₀, hp₀⟩, x) = e d := by
      apply Subtype.ext
      exact Prod.ext rfl (hg₀ x.1)
    change (e.symm (qmap (⟨p₀, hp₀⟩, x))).1.2 = x.1
    rw [heq, e.symm_apply_apply]
  · intro q
    have heq := congrArg (fun z : range (U.domRestrict J) => z.1.2)
      (e.apply_symm_apply (qmap q))
    exact heq

/-- A genuine regular family factors near a compact source through an actual
isotopy: its total branch map is an open embedding on one rectangular open
parameter/source neighbourhood. The source topology and neighbourhood are the
original ones. -/
theorem exists_nearby_regular_factorization
    [T2Space P] [T2Space M] [T2Space N] {f : M → N} (hf : IsLocalHomeomorph f)
    (p₀ : P) {K : Set M} (hK : IsCompact K) (g : P × M → N)
    (hg : Continuous g) (hg₀ : ∀ x, g (p₀, x) = f x)
    (hreg : IsLocalHomeomorph (fun q : P × M => (q.1, g q))) :
    ∃ (V : TopologicalSpace.Opens P) (hp₀ : p₀ ∈ V) (L : TopologicalSpace.Opens M),
      K ⊆ L ∧ ∃ h : C(V × L, M),
        (∀ x : L, h (⟨p₀, hp₀⟩, x) = x.1) ∧
        (∀ q : V × L, f (h q) = g (q.1.1, q.2.1)) ∧
        IsOpenEmbedding (fun q : V × L => (q.1.1, h q)) := by
  obtain ⟨V, hp₀, L, hKL, h, h₀, hfactor⟩ :=
    exists_continuous_factorization_near_compact hf p₀ hK g hg hg₀
  let i : V × L → P × M := fun q => (q.1.1, q.2.1)
  have hi : IsOpenEmbedding i :=
    V.isOpen.isOpenEmbedding_subtypeVal.prodMap L.isOpen.isOpenEmbedding_subtypeVal
  let H : V × L → P × M := fun q => (q.1.1, h q)
  have hHc : Continuous H := (continuous_subtype_val.comp continuous_fst).prodMk h.continuous
  have hFH : IsLocalHomeomorph ((fun q : P × M => (q.1, f q.2)) ∘ H) := by
    have heq : (fun q : P × M => (q.1, f q.2)) ∘ H =
        (fun q : P × M => (q.1, g q)) ∘ i := by
      funext q
      exact Prod.ext rfl (hfactor q)
    rw [heq]
    exact hreg.comp hi.isLocalHomeomorph
  have hH : IsLocalHomeomorph H := hFH.of_comp (localHomeomorph_id_prod hf) hHc
  let k : K → L := fun x => ⟨x.1, hKL x.2⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hk : Continuous k := continuous_subtype_val.subtype_mk _
  have hkK : IsCompact (range k) := isCompact_range hk
  let pbase : V := ⟨p₀, hp₀⟩
  have hiK : InjOn H (({pbase} : Set V) ×ˢ range k) := by
    intro a ha b hb heq
    have ha₀ : a.1 = pbase := mem_singleton_iff.mp ha.1
    have hb₀ : b.1 = pbase := mem_singleton_iff.mp hb.1
    refine Prod.ext (ha₀.trans hb₀.symm) (Subtype.ext ?_)
    have hs := congrArg Prod.snd heq
    change h a = h b at hs
    calc
      a.2.1 = h (pbase, a.2) := (h₀ a.2).symm
      _ = h a := congrArg h (Prod.ext ha₀.symm rfl)
      _ = h b := hs
      _ = h (pbase, b.2) := congrArg h (Prod.ext hb₀ rfl)
      _ = b.2.1 := h₀ b.2
  obtain ⟨W, hW, hKW, hHW⟩ :=
    hH.exists_open_isOpenEmbedding_of_isCompact (isCompact_singleton.prod hkK) hiK
  obtain ⟨A, B, hA, hB, hpA, hkB, hAB⟩ :=
    generalized_tube_lemma isCompact_singleton hkK hW hKW
  let V₁ : TopologicalSpace.Opens P :=
    ⟨Subtype.val '' A, V.isOpen.isOpenMap_subtype_val _ hA⟩
  let L₁ : TopologicalSpace.Opens M :=
    ⟨Subtype.val '' B, L.isOpen.isOpenMap_subtype_val _ hB⟩
  have hp₁ : p₀ ∈ V₁ := ⟨pbase, hpA (mem_singleton pbase), rfl⟩
  have hKL₁ : K ⊆ L₁ := by
    intro x hx
    exact ⟨k ⟨x, hx⟩, hkB ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  have hV₁ : (V₁ : Set P) ⊆ V := by
    rintro x ⟨y, hy, rfl⟩
    exact y.2
  have hL₁ : (L₁ : Set M) ⊆ L := by
    rintro x ⟨y, hy, rfl⟩
    exact y.2
  let j : V₁ × L₁ → V × L :=
    fun q => (⟨q.1.1, hV₁ q.1.2⟩, ⟨q.2.1, hL₁ q.2.2⟩)
  have hjc : Continuous j :=
    ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  have hj : IsOpenEmbedding j := by
    apply hi.isLocalHomeomorph.isOpenEmbedding_of_comp _ hjc
    exact V₁.isOpen.isOpenEmbedding_subtypeVal.prodMap L₁.isOpen.isOpenEmbedding_subtypeVal
  have hjW : ∀ q, j q ∈ W := by
    intro q
    have hqA : (j q).1 ∈ A := by
      rcases q.1.2 with ⟨x, hx, heq⟩
      have he : (j q).1 = x := Subtype.ext heq.symm
      exact he ▸ hx
    have hqB : (j q).2 ∈ B := by
      rcases q.2.2 with ⟨x, hx, heq⟩
      have he : (j q).2 = x := Subtype.ext heq.symm
      exact he ▸ hx
    exact hAB ⟨hqA, hqB⟩
  let jW : V₁ × L₁ → W := fun q => ⟨j q, hjW q⟩
  have hjWc : Continuous jW := hjc.subtype_mk _
  have hjWe : IsOpenEmbedding jW := by
    apply hW.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isOpenEmbedding_of_comp _ hjWc
    exact hj
  let h₁ : C(V₁ × L₁, M) := ⟨fun q => h (j q), h.continuous.comp hjc⟩
  refine ⟨V₁, hp₁, L₁, hKL₁, h₁, ?_, ?_, ?_⟩
  · intro x
    exact h₀ ⟨x.1, hL₁ x.2⟩
  · intro q
    exact hfactor (j q)
  · exact hHW.comp hjWe

end NearbyImmersionFactorization
