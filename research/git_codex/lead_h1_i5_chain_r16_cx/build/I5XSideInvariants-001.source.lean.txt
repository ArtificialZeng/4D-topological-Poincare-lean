import I5XPathClasses

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

section Inclusion

variable {Z : Type} [TopologicalSpace Z] {A C V : Set Z}

private def sideHomeomorph (h : A ⊆ C) (hV : A ∩ V = C ∩ V) :
    {a : A | a.val ∈ V} ≃ₜ {c : C | c.val ∈ V} where
  toFun a := ⟨inc A C h a.val, a.property⟩
  invFun c := ⟨⟨c.val.val, (Set.ext_iff.mp hV _ |>.mpr ⟨c.val.property, c.property⟩).1⟩,
    c.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((inc A C h).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

theorem endComponents_iff_of_side_eq {A C V : Set (W U)} (h : A ⊆ C) (hV : A ∩ V = C ∩ V)
    (hs : ∀ c : C, ∃ a : A, Joined (inc A C h a) c)
    (hi : ∀ a b : A, Joined (inc A C h a) (inc A C h b) → Joined a b) :
    EndComponents V A ↔ EndComponents V C := by
  let f := inc A C h
  let e := sideHomeomorph h hV
  constructor
  · intro hA
    constructor
    · intro c
      obtain ⟨a, hac⟩ := hs c
      obtain ⟨z, hza⟩ := hA.1 a
      exact ⟨e z, (hza.map f.continuous).trans hac⟩
    · intro x y hxy
      have hp : Joined (f (e.symm x).val) (f (e.symm y).val) := hxy
      have hq := (hA.2 _ _ (hi _ _ hp)).map e.continuous
      simpa only [Homeomorph.apply_symm_apply] using hq
  · intro hC
    constructor
    · intro a
      obtain ⟨z, hz⟩ := hC.1 (f a)
      exact ⟨e.symm z, hi _ _ hz⟩
    · intro x y hxy
      have hp : Joined (e x).val (e y).val := hxy.map f.continuous
      have hq := (hC.2 _ _ hp).map e.symm.continuous
      simpa only [Homeomorph.symm_apply_apply] using hq

private theorem relativePi1Zero_of_eq {E E' : Set Z} (h : E = E')
    (hE : E ⊆ C) (hE' : E' ⊆ C) (hπ : RelativePi1Zero E C hE) :
    RelativePi1Zero E' C hE' := by
  subst E'
  exact hπ

private theorem map_sidePath_eq {E : Set Z} (hE : E ⊆ A) (h : A ⊆ C)
    {x y : E} (δ : Path x y) :
    (δ.map (inc E A hE).continuous).map (inc A C h).continuous =
      δ.map (inc E C (hE.trans h)).continuous := by
  ext t
  rfl

theorem relativePi1Zero_of_surj (h : A ⊆ C) (hV : A ∩ V = C ∩ V)
    (hs : pi1Surj A C h) (hπ : RelativePi1Zero (A ∩ V) A inter_subset_left) :
    RelativePi1Zero (C ∩ V) C inter_subset_left := by
  let E := A ∩ V
  let hE : E ⊆ A := inter_subset_left
  apply relativePi1Zero_of_eq hV (hE.trans h) inter_subset_left
  intro x y γ
  obtain ⟨δ⟩ := hs.2.1 (inc E A hE x) (inc E A hE y) (Nonempty.intro γ)
  obtain ⟨ζ, hζ⟩ := lift_path_of_pi1_surj (inc A C h) δ
    (hs.2.2 (inc E A hE x)) γ
  obtain ⟨η, hη⟩ := hπ x y ζ
  refine ⟨η, hζ.trans ?_⟩
  rw [← map_sidePath_eq hE h]
  exact hη.map (inc A C h)

theorem relativePi1Zero_of_inj (h : A ⊆ C) (hV : A ∩ V = C ∩ V)
    (hi : ∀ a : A, Injective (FundamentalGroup.map (inc A C h) a))
    (hπ : RelativePi1Zero (C ∩ V) C inter_subset_left) :
    RelativePi1Zero (A ∩ V) A inter_subset_left := by
  let E := A ∩ V
  let hE : E ⊆ A := inter_subset_left
  have hπ' := relativePi1Zero_of_eq hV.symm inter_subset_left (hE.trans h) hπ
  intro x y γ
  obtain ⟨δ, hδ⟩ := hπ' x y (γ.map (inc A C h).continuous)
  refine ⟨δ, reflect_path_homotopy_of_pi1_inj (inc A C h)
    (hi (inc E A hE x)) γ (δ.map (inc E A hE).continuous) ?_⟩
  rwa [map_sidePath_eq hE h]

end Inclusion

theorem TradeMove.inter_side_eq {B X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    (M : TradeMove B X N mode) (Res : M.Result) (s : Side) :
    X ∩ sideSet U s = Res.tail ∩ sideSet U s := by
  have hdisj : Disjoint (interiorStratum U) (sideSet U s) := by
    cases s
    · exact disjoint_left.mpr (fun _ hx hV => hx (Or.inl hV))
    · exact disjoint_left.mpr (fun _ hx hV => hx (Or.inr hV))
  ext w
  constructor
  · rintro ⟨hw, hV⟩
    have hn : w ∉ M.support := fun hO => disjoint_left.mp hdisj (M.within hO).2 hV
    exact ⟨(Set.ext_iff.mp Res.outside w |>.mpr ⟨hw, hn⟩).1, hV⟩
  · rintro ⟨hw, hV⟩
    have hn : w ∉ M.support := fun hO => disjoint_left.mp hdisj (M.within hO).2 hV
    exact ⟨(Set.ext_iff.mp Res.outside w |>.mp ⟨hw, hn⟩).1, hV⟩

theorem inv23_of_tailTradePi1 {B X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    (M : TradeMove B X N mode) (Res : M.Result) (hp : tailTradePi1 mode X Res.tail)
    (h2 : Inv2 X) (h3 : Inv3 X) : Inv2 Res.tail ∧ Inv3 Res.tail := by
  have hb := M.inter_side_eq Res .bottom
  have ht := M.inter_side_eq Res .top
  cases mode with
  | attach =>
    obtain ⟨h, hs⟩ := hp
    exact ⟨⟨(endComponents_iff_of_side_eq h hb hs.1 hs.2.1).mp h2.1,
      (endComponents_iff_of_side_eq h ht hs.1 hs.2.1).mp h2.2⟩,
      relativePi1Zero_of_surj h hb hs h3.1, relativePi1Zero_of_surj h ht hs h3.2⟩
  | subtract =>
    obtain ⟨h, hs⟩ := hp
    exact ⟨⟨(endComponents_iff_of_side_eq h hb.symm hs.1 hs.2.1).mpr h2.1,
      (endComponents_iff_of_side_eq h ht.symm hs.1 hs.2.1).mpr h2.2⟩,
      relativePi1Zero_of_inj h hb.symm (fun a => (hs.2.2 a).1) h3.1,
      relativePi1Zero_of_inj h ht.symm (fun a => (hs.2.2 a).1) h3.2⟩

end Poincare4D.H1.Handle.I5X
