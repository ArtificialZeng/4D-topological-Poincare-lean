import FiniteGermAgreement
import ThreeHandleHornExtension

/-! The literal p3 handle consumer accepts equality of germs on each actual
horn face, produces one common spatial witness, and invokes the genuine
whole-horn extension. This is a local germ-lifting statement, not full B. -/
noncomputable section
set_option autoImplicit false
open Set Topology LashofThreeHandleGeometry LashofSimplexHornPair
open LashofHandleContract (RegularFamily)
open scoped ContinuousMap

namespace LashofThreeHandleGermHorn
open LashofRegularGerms

def face (m : ℕ) (i : Fin (m+2)) (j : {j : Fin (m+2) // j ≠ i}) :
    Set (horn m i) := {z | z.val.val j.val = 0}

theorem faces_cover (m : ℕ) (i : Fin (m+2)) :
    ∀ z : horn m i, ∃ j : {j : Fin (m+2) // j ≠ i}, z ∈ face m i j := by
  intro z
  obtain ⟨j,hji,hj⟩ := z.property
  exact ⟨⟨j,hji⟩,hj⟩

theorem attaching_subset_core : attaching ⊆ core := fun _ hx => ⟨hx.1.le,hx.2⟩

theorem attaching_subset_expanded : attaching ⊆ expanded :=
  attaching_subset_core.trans core_subset_expanded

/-- Original regular horn data plus quotient equality on every face produces
an actual filler representing the SAME prescribed simplex germ. The original
open domain conditions are retained, not hidden in a new germ definition. -/
theorem exists_lift_of_face_germ_equalities
    (m : ℕ) (i : Fin (m+2))
    (f : RegularFamily (horn m i) expanded Space)
    (g : Representative (Simplex m) Space Space attaching)
    (hUE : g.domain ≤ expanded) (houter : outerAttaching ⊆ g.domain)
    (heq : ∀ j : {j : Fin (m+2) // j ≠ i},
      germ ((ofFamily expanded attaching_subset_expanded f).reparam
        (parameterInclusion (face m i j))) =
      germ ((g.reparam ⟨Subtype.val,continuous_subtype_val⟩).reparam
        (parameterInclusion (face m i j)))) :
    ∃ (N : TopologicalSpace.Opens Space) (hKN : core ⊆ N)
      (hNE : N ≤ expanded) (F : RegularFamily (Simplex m) N Space),
      (∀ (z : horn m i) (x : N), F.eval (z.val,x) =
        f.eval (z,⟨x.val,hNE x.property⟩)) ∧
      germ (ofFamily N (attaching_subset_core.trans hKN) F) = germ g := by
  have hfg := agreeNear_of_finite_parameter_cover (face m i) (faces_cover m i)
    (ofFamily expanded attaching_subset_expanded f)
    (g.reparam ⟨Subtype.val,continuous_subtype_val⟩) heq
  obtain ⟨N,hKN,hNE,F,hfront,hgerm⟩ :=
    LashofThreeHandleHornExtension.exists_original_horn_extension m i g.domain
      hUE houter f g.family hfg
  exact ⟨N,hKN,hNE,F,hfront,(germ_eq_iff _ _).mpr hgerm⟩

end LashofThreeHandleGermHorn
