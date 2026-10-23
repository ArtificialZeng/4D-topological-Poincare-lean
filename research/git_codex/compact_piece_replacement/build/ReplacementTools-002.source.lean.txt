import ReplacementTarget
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CompactPieceReplacement
open Set Topology

/-- Use a map on a closed piece and a background map elsewhere. -/
def pieceMap {X Y : Type} (Z : Set X) (f : Z → Y) (g : X → Y) (x : X) : Y := by
  classical
  exact if h : x ∈ Z then f ⟨x, h⟩ else g x

@[simp] theorem pieceMap_mem {X Y : Type} {Z : Set X} {f : Z → Y} {g : X → Y}
    {x : X} (hx : x ∈ Z) : pieceMap Z f g x = f ⟨x,hx⟩ := by
  simp only [pieceMap, dite_eq_left hx]

@[simp] theorem pieceMap_not_mem {X Y : Type} {Z : Set X} {f : Z → Y} {g : X → Y}
    {x : X} (hx : x ∉ Z) : pieceMap Z f g x = g x := by
  simp only [pieceMap, dite_eq_right hx]

/-- Closed gluing through an ambient open inner region. No compactness needed. -/
theorem continuous_pieceMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {Z O : Set X} (hZ : IsClosed Z) (hO : IsOpen O) (hOZ : O ⊆ Z)
    (f : Z → Y) (g : X → Y) (hf : Continuous f) (hg : Continuous g)
    (hfix : ∀ z : Z, z.val ∉ O → f z = g z.val) :
    Continuous (pieceMap Z f g) := by
  classical
  have hfZ : ContinuousOn (pieceMap Z f g) Z := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : Z.domRestrict (pieceMap Z f g) = f :=
      funext fun z => pieceMap_mem z.property
    rw [heq]
    exact hf
  have heq (x : X) (hx : x ∈ Oᶜ) : pieceMap Z f g x = g x := by
    by_cases hz : x ∈ Z
    · rw [pieceMap_mem hz]; exact hfix ⟨x,hz⟩ hx
    · exact pieceMap_not_mem hz
  have hgO : ContinuousOn (pieceMap Z f g) Oᶜ :=
    hg.continuousOn.congr (fun x hx => heq x hx)
  have hcover : Z ∪ Oᶜ = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ O
    · exact Or.inl (hOZ hx)
    · exact Or.inr hx
  rw [← continuousOn_univ, ← hcover]
  exact hfZ.union_of_isClosed hgO hZ hO.isClosed_compl

end Poincare4D.CompactPieceReplacement
