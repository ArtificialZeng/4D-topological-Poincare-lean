import GPLGlobalStatements

noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2

/-- Compactness is not needed for this algebraic support/range argument. -/
theorem invariant_of_fixed_compl {Z : Type*} [TopologicalSpace Z]
    (h : Z ≃ₜ Z) {K V : Set Z} (hKV : K ⊆ V)
    (hfix : ∀ x, x ∉ K → h x = x) : ∀ x, x ∈ V ↔ h x ∈ V := by
  intro x
  constructor
  · intro hx
    by_contra hn
    have hf : h (h x) = h x := hfix (h x) (fun hk => hn (hKV hk))
    have he : h x = x := h.injective hf
    exact hn (he.symm ▸ hx)
  · intro hx
    by_contra hn
    have he : h x = x := hfix x (fun hk => hn (hKV hk))
    exact hn (he ▸ hx)

/-- A supported ambient homeomorphism lifts to the SAME original carrier X.
The invariant range is derived, not assumed as a successful lift. -/
theorem exists_native_lift {X : Type*} [TopologicalSpace X]
    (M : IntersectionAmbient X) (h : M.Space ≃ₜ M.Space) {K : Set M.Space}
    (hK : K ⊆ range M.into) (hfix : ∀ x, x ∉ K → h x = x) :
    ∃ k : X ≃ₜ X, ∀ x, M.into (k x) = h (M.into x) := by
  let e : X ≃ₜ ↥(range M.into) := M.embedding.toHomeomorph
  let r : ↥(range M.into) ≃ₜ ↥(range M.into) :=
    h.subtype (invariant_of_fixed_compl h hK hfix)
  refine ⟨e.trans (r.trans e.symm), ?_⟩
  intro x
  have he := congrArg Subtype.val (e.apply_symm_apply (r (e x)))
  exact he

end Poincare4D.GPL.Global
