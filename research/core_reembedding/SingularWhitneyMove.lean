import WhitneyIsotopyDiffeomorph
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Homotopy.Basic

/-! The weak Whitney operation may be transported through a singular continuous
map. No embedding or framing is required of the ambient transport. Its whole
preimage condition is explicit: constructing this map from a weak Whitney disk
is a separate geometric obligation, not a consequence of this theorem. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.SingularWhitneyMove
open Set Filter Topology ReferenceWhitneyIsotopy
open scoped ContDiff

section Extension
variable {X Y M T : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace M] [TopologicalSpace T] [T2Space X]

/-- Glue a compactly supported source-patch deformation into the entire source.
The target map is allowed to have arbitrary singularities and self-intersections. -/
theorem exists_extension {j : Y → X} (hj : IsOpenEmbedding j)
    {K : Set Y} (hK : IsCompact K) (f : C(X,M)) (H : C(T × Y,M))
    (hfix : ∀ t y, y ∉ K → H (t,y) = f (j y)) :
    ∃ G : C(T × X,M), (∀ t y, G (t,j y) = H (t,y)) ∧
      ∀ t x, x ∉ j '' K → G (t,x) = f x := by
  classical
  let e : Y ≃ₜ range j := hj.isEmbedding.toHomeomorph
  let G : T × X → M := fun p => if h : p.2 ∈ range j
    then H (p.1,e.symm ⟨p.2,h⟩) else f p.2
  have hlocal (t : T) (y : Y) : G (t,j y) = H (t,y) := by
    dsimp [G]
    rw [dite_eq_left (mem_range_self y)]
    change H (t,e.symm (e y)) = H (t,y)
    rw [e.symm_apply_apply]
  have hglobal (t : T) (x : X) (hx : x ∉ j '' K) : G (t,x) = f x := by
    dsimp only [G]
    split_ifs with h
    · have he : j (e.symm ⟨x,h⟩) = x := congrArg Subtype.val (e.apply_symm_apply ⟨x,h⟩)
      rw [hfix t _ (fun hk => hx ⟨_,hk,he⟩),he]
    · rfl
  have hcont : Continuous G := by
    have hcomp : Continuous (G ∘ Prod.map id j) :=
      H.continuous.congr (fun p => (hlocal p.1 p.2).symm)
    have hjprod : IsOpenEmbedding (Prod.map (id : T → T) j) :=
      (Homeomorph.refl T).isOpenEmbedding.prodMap hj
    apply continuous_iff_continuousAt.mpr
    rintro ⟨t,x⟩
    by_cases hx : x ∈ range j
    · obtain ⟨y,rfl⟩ := hx
      exact hjprod.continuousAt_iff.mp (hcomp.continuousAt (x := (t,y)))
    · have hxK : x ∉ j '' K := fun hm => hx ((image_subset_range _ _) hm)
      apply (f.continuous.comp continuous_snd).continuousAt.congr_of_eventuallyEq
      filter_upwards [(((hK.image hj.continuous).isClosed.isOpen_compl).preimage
        continuous_snd).mem_nhds (show (t,x) ∈ Prod.snd ⁻¹' (j '' K)ᶜ from hxK)] with p hp
      exact hglobal p.1 p.2 hp
  exact ⟨⟨G,hcont⟩,hlocal,hglobal⟩

end Extension

abbrev Space := Fin 4 → ℝ
abbrev Domain (η : ℝ) := whitneyDom 4 η
abbrev Patch (η : ℝ) := whitneyA 4 2 ∩ Domain η

theorem isClosed_sheet : IsClosed (whitneyA 4 2) := by
  have he : whitneyA 4 2 = {y : Space | y 1 = 0 ∧ y 3 = 0} := by
    ext y
    constructor
    · intro h
      exact ⟨by simpa [coordN] using h.1,by simpa [coordN] using h.2 3 (by omega)⟩
    · intro h
      refine ⟨by simpa [coordN] using h.1,?_⟩
      intro j hj
      by_cases hlt : j < 4
      · have : j = 3 := by omega
        subst j
        simpa [coordN] using h.2
      · simp [coordN,hlt]
  rw [he]
  exact (isClosed_eq (continuous_apply 1) continuous_const).inter
    (isClosed_eq (continuous_apply 3) continuous_const)

/-- A singular transport of the reference move, with compact support in the
moving sheet and no condition on the self-intersections of the transport. -/
theorem exists_singular_local_move {M : Type*} [TopologicalSpace M]
    {η : ℝ} (hη : 0 < η) (S : Set M) (F : C(Domain η,M))
    (hpre : ∀ y : Domain η, F y ∈ S ↔ y.val ∈ whitneyB 4 2) :
    ∃ K : Set (Patch η), IsCompact K ∧ ∃ H : C(ℝ × Patch η,M),
      (∀ t y, t ≤ 0 → H (t,y) = F ⟨y.val,y.property.2⟩) ∧
      (∀ t y, y ∉ K → H (t,y) = F ⟨y.val,y.property.2⟩) ∧
      (∀ t y, 1 ≤ t → H (t,y) = H (1,y)) ∧
      ∀ y, H (1,y) ∉ S := by
  obtain ⟨K,hK,hKs,D,hD,_,hfix,hzero,hone,havoid⟩ :=
    WhitneyIsotopyDiffeomorph.exists_whitney_diffeomorph hη
  have hmap (t : ℝ) : MapsTo (D t) (Domain η) (Domain η) := by
    intro y hy
    by_contra hn
    have he := (hfix t (D t y) (fun hk => hn (hKs hk))).1
    have he' : D t y = y := (D t).injective he
    exact hn (he'.symm ▸ hy)
  let C : Set (Patch η) := Subtype.val ⁻¹' K
  have hCimage : Subtype.val '' C = K ∩ whitneyA 4 2 := by
    ext y
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨hq,q.property.1⟩
    · rintro ⟨hk,ha⟩
      exact ⟨⟨y,ha,hKs hk⟩,hk,rfl⟩
  have hC : IsCompact C := (IsEmbedding.subtypeVal.isCompact_iff).mpr (by
    rw [hCimage]
    exact hK.inter_right isClosed_sheet)
  let H : C(ℝ × Patch η,M) :=
    F.comp ⟨fun p => ⟨D p.1 p.2.val,hmap p.1 p.2.property.2⟩,
      (hD.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  refine ⟨C,hC,H,?_,?_,?_,?_⟩
  · intro t y ht
    change F ⟨D t y.val,_⟩ = _
    congr 1
    exact Subtype.ext (hzero t ht y.val)
  · intro t y hy
    change F ⟨D t y.val,_⟩ = _
    congr 1
    exact Subtype.ext ((hfix t y.val hy).1)
  · intro t y ht
    change F ⟨D t y.val,_⟩ = F ⟨D 1 y.val,_⟩
    congr 1
    exact Subtype.ext (hone t ht y.val)
  · intro y hy
    exact havoid y.val y.property.1 ((hpre _).mp hy)

/-- The weak operation on the whole auxiliary source. All intersections outside
the chosen open source patch are retained exactly; every intersection in the
patch is removed. A prescribed retained dual disk outside the support is fixed
pointwise at every time. The singular transport F remains an explicit input. -/
theorem exists_singular_whitney_move {X M : Type*} [TopologicalSpace X]
    [T2Space X] [TopologicalSpace M] {η : ℝ} (hη : 0 < η)
    (S : Set M) (F : C(Domain η,M))
    (hpre : ∀ y : Domain η, F y ∈ S ↔ y.val ∈ whitneyB 4 2)
    (f : C(X,M)) {j : Patch η → X} (hj : IsOpenEmbedding j)
    (hmatch : ∀ y, f (j y) = F ⟨y.val,y.property.2⟩) :
    ∃ C : Set X, IsCompact C ∧ C ⊆ range j ∧ ∃ G : C(ℝ × X,M),
      (∀ t x, t ≤ 0 → G (t,x) = f x) ∧
      (∀ t x, x ∉ C → G (t,x) = f x) ∧
      (∀ t x, 1 ≤ t → G (t,x) = G (1,x)) ∧
      ∀ x, G (1,x) ∈ S ↔ x ∉ range j ∧ f x ∈ S := by
  obtain ⟨K,hK,H,hzero,hfix,hone,havoid⟩ := exists_singular_local_move hη S F hpre
  obtain ⟨G,hlocal,hglobal⟩ := exists_extension hj hK f H
    (fun t y hy => (hfix t y hy).trans (hmatch y).symm)
  refine ⟨j '' K,hK.image hj.continuous,image_subset_range _ _,G,?_,hglobal,?_,?_⟩
  · intro t x ht
    by_cases hx : x ∈ range j
    · obtain ⟨y,rfl⟩ := hx
      rw [hlocal,hzero t y ht,hmatch]
    · exact hglobal t x (fun hk => hx (image_subset_range _ _ hk))
  · intro t x ht
    by_cases hx : x ∈ range j
    · obtain ⟨y,rfl⟩ := hx
      rw [hlocal,hlocal,hone t y ht]
    · rw [hglobal t x (fun hk => hx (image_subset_range _ _ hk)),
        hglobal 1 x (fun hk => hx (image_subset_range _ _ hk))]
  · intro x
    by_cases hx : x ∈ range j
    · obtain ⟨y,rfl⟩ := hx
      rw [hlocal]
      exact iff_of_false (havoid y) (fun h => h.1 (mem_range_self y))
    · rw [hglobal 1 x (fun hk => hx (image_subset_range _ _ hk))]
      exact (and_iff_right hx).symm

end Poincare4D.CoreReembedding.SingularWhitneyMove
