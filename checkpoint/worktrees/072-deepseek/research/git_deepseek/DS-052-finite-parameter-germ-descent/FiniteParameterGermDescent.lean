import RegularFamilyGerms
import FiniteGermAgreement
import FiniteParameterFamilyPasting

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open LashofHandleContract (RegularFamily AgreeNear)
open LashofRegularGerms

namespace DS052FiniteParameterGermDescent

variable {P₀ : Type*} [TopologicalSpace P₀]

def overlapLeft (S T : Set P₀) : C(↥(S ∩ T), S) :=
  ⟨fun p => ⟨p.val, p.property.1⟩,
    continuous_subtype_val.subtype_mk _⟩

def overlapRight (S T : Set P₀) : C(↥(S ∩ T), T) :=
  ⟨fun p => ⟨p.val, p.property.2⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- Spatial restriction of an actual regular family to a smaller open source. -/
private def restrictFamily {M Q P : Type*} [TopologicalSpace M] [TopologicalSpace Q]
    [TopologicalSpace P] {U V : TopologicalSpace.Opens M} (hVU : V ≤ U)
    (f : RegularFamily P U Q) : RegularFamily P V Q where
  eval := f.eval.comp ⟨fun z => (z.1, ⟨z.2.val, hVU z.2.property⟩),
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)⟩
  regular := by
    have hi : IsOpenEmbedding (fun x : V => (⟨x.val, hVU x.property⟩ : U)) :=
      IsOpenEmbedding.of_comp _ U.isOpen.isOpenEmbedding_subtypeVal
        V.isOpen.isOpenEmbedding_subtypeVal
    exact f.regular.comp ((Homeomorph.refl P).isOpenEmbedding.prodMap hi).isLocalHomeomorph

/-! ### 1. The primary producer -/

theorem exists_common_representative_of_closed_cover
    {P M Q ι : Type*} [TopologicalSpace P] [TopologicalSpace M]
    [TopologicalSpace Q] [Finite ι] {X : Set M}
    (S : ι → Set P)
    (hclosed : ∀ i, IsClosed (S i))
    (hcover : ∀ p, ∃ i, p ∈ S i)
    (r : ∀ i, LashofRegularGerms.Representative (S i) M Q X)
    (hcompat : ∀ i j,
      LashofRegularGerms.germ ((r i).reparam (overlapLeft (S i) (S j))) =
      LashofRegularGerms.germ ((r j).reparam (overlapRight (S i) (S j)))) :
    ∃ (U : TopologicalSpace.Opens M) (_hXU : X ⊆ U)
      (hUi : ∀ i, U ≤ (r i).domain)
      (F : LashofHandleContract.RegularFamily P U Q),
      ∀ i (p : S i) (x : U),
        F.eval (p.val, x) =
          (r i).family.eval (p, ⟨x.val, hUi i x.property⟩) := by
  classical
  have hw : ∀ (i j : ι), ∃ (W : TopologicalSpace.Opens M) (_hX : X ⊆ W)
      (hWi : W ≤ (r i).domain) (hWj : W ≤ (r j).domain),
      ∀ (p : ↥(S i ∩ S j)) (x : W),
        (r i).family.eval (overlapLeft (S i) (S j) p, ⟨x.val, hWi x.property⟩) =
        (r j).family.eval (overlapRight (S i) (S j) p, ⟨x.val, hWj x.property⟩) := by
    intro i j
    obtain ⟨W, hX, hWi, hWj, he⟩ :=
      LashofRegularGerms.exists_common_neighborhood_of_eq (hcompat i j)
    exact ⟨W, hX, hWi, hWj, fun p x => he p x⟩
  choose W hXW hWi hWj he using hw
  let U : TopologicalSpace.Opens M :=
    ⟨(⋂ i, ((r i).domain : Set M)) ∩ ⋂ p : ι × ι, (W p.1 p.2 : Set M),
      (isOpen_iInter_of_finite fun i => (r i).domain.isOpen).inter
        (isOpen_iInter_of_finite fun p => (W p.1 p.2).isOpen)⟩
  have hXU : X ⊆ U := fun x hx =>
    ⟨mem_iInter.mpr (fun i => (r i).contains hx),
      mem_iInter.mpr (fun p => hXW p.1 p.2 hx)⟩
  have hUi : ∀ i, U ≤ (r i).domain := fun i _ hx => mem_iInter.mp hx.1 i
  have hUW : ∀ i j, U ≤ W i j := fun i j _ hx => mem_iInter.mp hx.2 (i, j)
  let f : ∀ i, RegularFamily (S i) U Q := fun i => restrictFamily (hUi i) ((r i).family)
  have hjoin : ∀ i j p (hi : p ∈ S i) (hj : p ∈ S j) (x : U),
      (f i).eval (⟨p, hi⟩, x) = (f j).eval (⟨p, hj⟩, x) := by
    intro i j p hi hj x
    exact he i j ⟨p, ⟨hi, hj⟩⟩ ⟨x.val, hUW i j x.property⟩
  obtain ⟨F, hF⟩ := LashofFiniteParameterPasting.exists_paste_finite S hclosed hcover f hjoin
  exact ⟨U, hXU, hUi, F, fun i p x => hF i p x⟩

/-! ### 2. Representatives from original piece germs -/

theorem exists_representative_of_closed_germ_cover
    {P M Q ι : Type*} [TopologicalSpace P] [TopologicalSpace M]
    [TopologicalSpace Q] [Finite ι] {X : Set M}
    (S : ι → Set P)
    (hclosed : ∀ i, IsClosed (S i))
    (hcover : ∀ p, ∃ i, p ∈ S i)
    (g : ∀ i, LashofRegularGerms.Germ (S i) M Q X)
    (hcompat : ∀ i j,
      LashofRegularGerms.reparam (g i) (overlapLeft (S i) (S j)) =
      LashofRegularGerms.reparam (g j) (overlapRight (S i) (S j))) :
    ∃ R : LashofRegularGerms.Representative P M Q X,
      ∀ i, LashofRegularGerms.reparam (LashofRegularGerms.germ R)
        (LashofRegularGerms.parameterInclusion (S i)) = g i := by
  classical
  choose R hR using fun i => LashofRegularGerms.exists_representative (g i)
  have hcompatR : ∀ i j,
      LashofRegularGerms.germ ((R i).reparam (overlapLeft (S i) (S j))) =
      LashofRegularGerms.germ ((R j).reparam (overlapRight (S i) (S j))) := by
    intro i j
    have h := hcompat i j
    rw [← hR i, ← hR j] at h
    rwa [LashofRegularGerms.reparam_germ, LashofRegularGerms.reparam_germ] at h
  obtain ⟨U, hXU, hUi, F, hF⟩ :=
    exists_common_representative_of_closed_cover S hclosed hcover R hcompatR
  refine ⟨LashofRegularGerms.ofFamily U hXU F, fun i => ?_⟩
  rw [← hR i]
  apply (LashofRegularGerms.germ_eq_iff _ _).mpr
  exact ⟨U, hXU, le_rfl, hUi i, fun z x => hF i z x⟩

/-! ### 3. Preserving the prescribed whole parameter trace -/

theorem exists_common_representative_preserving_parameter_trace
    {P M Q ι : Type*} [TopologicalSpace P] [TopologicalSpace M]
    [TopologicalSpace Q] [Finite ι] {X : Set M}
    (S : ι → Set P)
    (hclosed : ∀ i, IsClosed (S i))
    (hcover : ∀ p, ∃ i, p ∈ S i)
    (r : ∀ i, LashofRegularGerms.Representative (S i) M Q X)
    (B : Set P) (rB : LashofRegularGerms.Representative B M Q X)
    (hcompat : ∀ i j,
      LashofRegularGerms.germ ((r i).reparam (overlapLeft (S i) (S j))) =
      LashofRegularGerms.germ ((r j).reparam (overlapRight (S i) (S j))))
    (hcompatB : ∀ i,
      LashofRegularGerms.germ ((r i).reparam (overlapLeft (S i) B)) =
      LashofRegularGerms.germ (rB.reparam (overlapRight (S i) B))) :
    ∃ (U : TopologicalSpace.Opens M) (_hXU : X ⊆ U)
      (hUi : ∀ i, U ≤ (r i).domain) (hUB : U ≤ rB.domain)
      (F : LashofHandleContract.RegularFamily P U Q),
      (∀ i (p : S i) (x : U),
        F.eval (p.val, x) =
          (r i).family.eval (p, ⟨x.val, hUi i x.property⟩)) ∧
      (∀ (p : B) (x : U),
        F.eval (p.val, x) = rB.family.eval (p, ⟨x.val, hUB x.property⟩)) := by
  classical
  have hw : ∀ (i j : ι), ∃ (W : TopologicalSpace.Opens M) (_hX : X ⊆ W)
      (hWi : W ≤ (r i).domain) (hWj : W ≤ (r j).domain),
      ∀ (p : ↥(S i ∩ S j)) (x : W),
        (r i).family.eval (overlapLeft (S i) (S j) p, ⟨x.val, hWi x.property⟩) =
        (r j).family.eval (overlapRight (S i) (S j) p, ⟨x.val, hWj x.property⟩) := by
    intro i j
    obtain ⟨W, hX, hWi, hWj, he⟩ :=
      LashofRegularGerms.exists_common_neighborhood_of_eq (hcompat i j)
    exact ⟨W, hX, hWi, hWj, fun p x => he p x⟩
  choose W hXW hWi hWj he using hw
  have hwB : ∀ i, ∃ (V : TopologicalSpace.Opens M) (_hX : X ⊆ V)
      (hVi : V ≤ (r i).domain) (hVB : V ≤ rB.domain),
      ∀ (p : ↥(S i ∩ B)) (x : V),
        (r i).family.eval (overlapLeft (S i) B p, ⟨x.val, hVi x.property⟩) =
        rB.family.eval (overlapRight (S i) B p, ⟨x.val, hVB x.property⟩) := by
    intro i
    obtain ⟨V, hX, hVi, hVB, he⟩ :=
      LashofRegularGerms.exists_common_neighborhood_of_eq (hcompatB i)
    exact ⟨V, hX, hVi, hVB, fun p x => he p x⟩
  choose V hXV hVi hVB heB using hwB
  let U : TopologicalSpace.Opens M :=
    ⟨(⋂ i, ((r i).domain : Set M)) ∩ rB.domain ∩
        ((Set.iInter (fun i => Set.iInter (fun j => (W i j : Set M)))) ∩
          Set.iInter (fun i => (V i : Set M))),
      ((isOpen_iInter_of_finite fun i => (r i).domain.isOpen).inter rB.domain.isOpen).inter
        ((isOpen_iInter_of_finite fun i =>
            isOpen_iInter_of_finite fun j => (W i j).isOpen).inter
          (isOpen_iInter_of_finite fun i => (V i).isOpen))⟩
  have hXU : X ⊆ U := fun x hx =>
    ⟨⟨mem_iInter.mpr (fun i => (r i).contains hx), rB.contains hx⟩,
      ⟨mem_iInter.mpr (fun i => mem_iInter.mpr (fun j => hXW i j hx)),
        mem_iInter.mpr (fun i => hXV i hx)⟩⟩
  have hUi : ∀ i, U ≤ (r i).domain := fun i _ hx => mem_iInter.mp hx.1.1 i
  have hUB : U ≤ rB.domain := fun _ hx => hx.1.2
  have hUW : ∀ i j, U ≤ W i j := fun i j _ hx => mem_iInter.mp (mem_iInter.mp hx.2.1 i) j
  have hUV : ∀ i, U ≤ V i := fun i _ hx => mem_iInter.mp hx.2.2 i
  let f : ∀ i, RegularFamily (S i) U Q := fun i => restrictFamily (hUi i) ((r i).family)
  have hjoin : ∀ i j p (hi : p ∈ S i) (hj : p ∈ S j) (x : U),
      (f i).eval (⟨p, hi⟩, x) = (f j).eval (⟨p, hj⟩, x) := by
    intro i j p hi hj x
    exact he i j ⟨p, ⟨hi, hj⟩⟩ ⟨x.val, hUW i j x.property⟩
  obtain ⟨F, hF⟩ := LashofFiniteParameterPasting.exists_paste_finite S hclosed hcover f hjoin
  refine ⟨U, hXU, hUi, hUB, F, fun i p x => hF i p x, ?_⟩
  intro p x
  obtain ⟨i, hi⟩ := hcover p.val
  have hFi := hF i ⟨p.val, hi⟩ x
  have hb := heB i ⟨p.val, ⟨hi, p.property⟩⟩ ⟨x.val, hUV i x.property⟩
  have hfv : (f i).eval (⟨p.val, hi⟩, x) =
      rB.family.eval (p, ⟨x.val, hUB x.property⟩) := hb
  exact hFi.trans hfv

end DS052FiniteParameterGermDescent
#print axioms DS052FiniteParameterGermDescent.exists_common_representative_of_closed_cover
#print axioms DS052FiniteParameterGermDescent.exists_representative_of_closed_germ_cover
#print axioms DS052FiniteParameterGermDescent.exists_common_representative_preserving_parameter_trace
