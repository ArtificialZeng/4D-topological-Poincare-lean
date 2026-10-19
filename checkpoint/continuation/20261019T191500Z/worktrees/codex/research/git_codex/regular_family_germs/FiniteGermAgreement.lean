import RegularFamilyGerms

/-! Finite compatible parameter faces in Lashof's germ quotient have one
common actual spatial witness. This is needed before whole-horn lifting. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open LashofHandleContract (RegularFamily AgreeNear)
open scoped ContinuousMap

namespace LashofRegularGerms

variable {P M Q : Type*} [TopologicalSpace P] [TopologicalSpace M]
  [TopologicalSpace Q] {X : Set M}

def parameterInclusion (S : Set P) : C(S,P) := ⟨Subtype.val,continuous_subtype_val⟩

/-- Finitely many whole-face equalities of germs give one common open source.
No closedness is required for this equality step; regular face gluing is a
separate proved operation. The parameter cover is retained literally. -/
theorem agreeNear_of_finite_parameter_cover {ι : Type*} [Finite ι]
    (S : ι → Set P) (hcover : ∀ p, ∃ i, p ∈ S i)
    (f g : Representative P M Q X)
    (heq : ∀ i, germ (f.reparam (parameterInclusion (S i))) =
      germ (g.reparam (parameterInclusion (S i)))) :
    AgreeNear X f.family.eval g.family.eval := by
  classical
  have hw (i : ι) := exists_common_neighborhood_of_eq (heq i)
  choose W hX hWf hWg he using hw
  let V : TopologicalSpace.Opens M :=
    ⟨(f.domain : Set M) ∩ g.domain ∩ ⋂ i, (W i : Set M),
      (f.domain.isOpen.inter g.domain.isOpen).inter
        (isOpen_iInter_of_finite (fun i => (W i).isOpen))⟩
  have hXV : X ⊆ V := by
    intro x hx
    exact ⟨⟨f.contains hx,g.contains hx⟩,mem_iInter.mpr (fun i => hX i hx)⟩
  refine ⟨V,hXV,(fun _ hx => hx.1.1),(fun _ hx => hx.1.2),?_⟩
  intro p x
  obtain ⟨i,hi⟩ := hcover p
  exact he i ⟨p,hi⟩ ⟨x.val,mem_iInter.mp x.property.2 i⟩

theorem germ_eq_of_finite_parameter_cover {ι : Type*} [Finite ι]
    (S : ι → Set P) (hcover : ∀ p, ∃ i, p ∈ S i)
    (f g : Representative P M Q X)
    (heq : ∀ i, reparam (germ f) (parameterInclusion (S i)) =
      reparam (germ g) (parameterInclusion (S i))) : germ f = germ g :=
  (germ_eq_iff f g).mpr (agreeNear_of_finite_parameter_cover S hcover f g heq)

/-- The exact square-compatibility conversion used by a regular horn family
and a chosen simplex germ representative, after restricting the latter to
the horn. It supplies the original AgreeNear input uniformly in all faces. -/
theorem agreeNear_of_germ_faces {ι : Type*} [Finite ι]
    (S : ι → Set P) (hcover : ∀ p, ∃ i, p ∈ S i)
    (E U : TopologicalSpace.Opens M) (hXE : X ⊆ E) (hXU : X ⊆ U)
    (f : RegularFamily P E Q) (g : RegularFamily P U Q)
    (heq : ∀ i,
      germ (ofFamily E hXE (f.reparam (parameterInclusion (S i)))) =
      germ (ofFamily U hXU (g.reparam (parameterInclusion (S i))))) :
    AgreeNear X f.eval g.eval :=
  agreeNear_of_finite_parameter_cover S hcover (ofFamily E hXE f) (ofFamily U hXU g) heq

end LashofRegularGerms
