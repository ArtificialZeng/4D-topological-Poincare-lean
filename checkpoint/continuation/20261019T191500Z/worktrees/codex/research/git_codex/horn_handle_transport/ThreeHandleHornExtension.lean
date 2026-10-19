import HornHandleTransport
import OriginalCubicalThreeHandleBinding

/-! Actual original simplex-horn lifting on D³×D¹, with no cubical-lifting
or pair-homeomorphism premise. General source manifolds remain a separate step. -/
noncomputable section
set_option autoImplicit false
open Set Topology LashofThreeHandleGeometry LashofSimplexHornPair
open LashofHandleContract (RegularFamily AgreeNear)

namespace LashofThreeHandleHornExtension

theorem exists_original_horn_extension
    (m : ℕ) (i : Fin (m+2)) (U : TopologicalSpace.Opens Space)
    (hUE : U ≤ expanded) (houter : outerAttaching ⊆ U)
    (f : RegularFamily (horn m i) expanded Space)
    (g : RegularFamily (Simplex m) U Space)
    (hfg : AgreeNear attaching f.eval
      (g.along ⟨Subtype.val,continuous_subtype_val⟩)) :
    ∃ (N : TopologicalSpace.Opens Space) (_hMN : core ⊆ N)
      (hNE : N ≤ expanded) (F : RegularFamily (Simplex m) N Space),
      (∀ (z : horn m i) (x : N), F.eval (z.val,x) =
        f.eval (z,⟨x.val,hNE x.property⟩)) ∧ AgreeNear attaching F.eval g.eval :=
  LashofHornHandleTransport.exists_horn_extension m i expanded U core attaching
    (LashofOriginalCubicalThreeHandleBinding.cubicalIndexThreeHandle m U hUE houter)
    f g hfg

end LashofThreeHandleHornExtension
