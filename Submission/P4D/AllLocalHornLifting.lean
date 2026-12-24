import Submission.P4D.Port436
import Submission.P4D.HornHandleTransport
import Submission.P4D.GenericIndexOneHandle
import Submission.P4D.GenericIndexTwoHandle
import Submission.P4D.GenericIndexThreeHandle
import Submission.P4D.ZeroHandleExtension

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Lashof pp312–317, p<n=4. Every actual local handle index has a proved
whole-horn lifting property, into any Hausdorff target. General-source spatial
assembly and the restriction Kan fibration are separate obligations. -/
noncomputable section
set_option autoImplicit false
open Set Topology LashofSimplexHornPair
open LashofHandleContract (RegularFamily Cube front AgreeNear)

namespace LashofLocalHorn

/-- Local representative-level lifting with original U/f/g and full horn.
The definition does not include a certificate of global B or an assumed filler. -/
def HornExtensionOn (M Q : Type*) [TopologicalSpace M] [TopologicalSpace Q]
    (E : TopologicalSpace.Opens M) (K X O : Set M) : Prop :=
  ∀ (m : ℕ) (i : Fin (m+2)) (U : TopologicalSpace.Opens M), U ≤ E → O ⊆ U →
    ∀ (f : RegularFamily (horn m i) E Q) (g : RegularFamily (Simplex m) U Q),
    AgreeNear X f.eval (g.along ⟨Subtype.val,continuous_subtype_val⟩) →
    ∃ (N : TopologicalSpace.Opens M) (_hKN : K ⊆ N)
      (hNE : N ≤ E) (F : RegularFamily (Simplex m) N Q),
      (∀ (z : horn m i) (x : N), F.eval (z.val,x) =
        f.eval (z,⟨x.val,hNE x.property⟩)) ∧ AgreeNear X F.eval g.eval

theorem of_cubical {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q]
    (E : TopologicalSpace.Opens M) (K X O : Set M)
    (hc : ∀ (m : ℕ) (U : TopologicalSpace.Opens M), U ≤ E → O ⊆ U →
      ∀ (f : RegularFamily (Cube m) E Q)
        (g : RegularFamily (Cube m × unitInterval) U Q),
        AgreeNear X f.eval (g.along (front m)) →
        ∃ (N : TopologicalSpace.Opens M) (_hKN : K ⊆ N)
          (hNE : N ≤ E) (F : RegularFamily (Cube m × unitInterval) N Q),
          (∀ (p : Cube m) (x : N), F.eval ((p,0),x) =
            f.eval (p,⟨x.val,hNE x.property⟩)) ∧ AgreeNear X F.eval g.eval) :
    HornExtensionOn M Q E K X O := by
  intro m i U hUE hOU f g hfg
  exact LashofHornHandleTransport.exists_horn_extension m i E U K X
    (hc m U hUE hOU) f g hfg

theorem index_zero (Q : Type*) [TopologicalSpace Q] :
    HornExtensionOn LashofZeroHandle.Space Q LashofZeroHandle.expanded
      LashofZeroHandle.core LashofZeroHandle.attaching LashofZeroHandle.outerAttaching :=
  of_cubical _ _ _ _ LashofZeroHandle.exists_cubical_handle_extension

theorem index_one (Q : Type*) [TopologicalSpace Q] [T2Space Q] :
    HornExtensionOn Poincare4D.Euclidean4 Q LashofHandleContract.expanded
      LashofHandleContract.handleCore LashofHandleContract.attaching
      LashofHandleContract.outerAttaching :=
  of_cubical _ _ _ _ (LashofGenericIndexOne.cubical_index_one_handle Q)

theorem index_two (Q : Type*) [TopologicalSpace Q] [T2Space Q] :
    HornExtensionOn LashofTwoHandleGeometry.Space Q LashofTwoHandleGeometry.expanded
      LashofTwoHandleGeometry.core LashofTwoHandleGeometry.attaching
      LashofTwoHandleGeometry.outerAttaching :=
  of_cubical _ _ _ _ (LashofGenericIndexTwo.cubical_index_two_handle Q)

theorem index_three (Q : Type*) [TopologicalSpace Q] [T2Space Q] :
    HornExtensionOn LashofThreeHandleGeometry.Space Q LashofThreeHandleGeometry.expanded
      LashofThreeHandleGeometry.core LashofThreeHandleGeometry.attaching
      LashofThreeHandleGeometry.outerAttaching :=
  of_cubical _ _ _ _ (LashofGenericIndexThree.cubical_index_three_handle Q)

end LashofLocalHorn
