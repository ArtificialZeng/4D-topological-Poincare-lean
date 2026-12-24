import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Proper.CappedMaps

noncomputable section

/-! Minimal proper-homotopy operations consumed immediately by the actual
capped-cobordism end construction. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ProperCobordism
open Set Topology
open scoped ContinuousMap
universe u v w z
variable {X : Type u} {Y : Type v} {A : Type w} {B : Type z}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace A] [TopologicalSpace B]

/-- Reversal preserves whole-cylinder properness. -/
theorem proper_homotopy_symm {f g : C(X,Y)} (H : f.Homotopy g) (hH : IsProperMap H) :
    IsProperMap H.symm :=
  hH.comp (unitInterval.symmHomeomorph.isProperMap.prodMap isProperMap_id)

/-- Fixed proper pre/post-composition preserves uniform properness. -/
theorem proper_homotopy_whisker {f g : C(X,Y)} (H : f.Homotopy g) (hH : IsProperMap H)
    (a : C(A,X)) (ha : IsProperMap a) (b : C(Y,B)) (hb : IsProperMap b) :
    IsProperMap (((ContinuousMap.Homotopy.refl b).comp H).compContinuousMap a) :=
  hb.comp (hH.comp (isProperMap_id.prodMap ha))

/-- Concatenation uses compact preimage projections from BOTH complete
input homotopies. This proves uniform, not time-slice, properness. -/
theorem proper_homotopy_trans [T2Space Y] [LocallyCompactSpace Y]
    {f g k : C(X,Y)} (H : f.Homotopy g) (K : g.Homotopy k)
    (hH : IsProperMap H) (hK : IsProperMap K) : IsProperMap (H.trans K) := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨(H.trans K).continuous, ?_⟩
  intro C hC
  let L : Set X := Prod.snd '' (H ⁻¹' C) ∪ Prod.snd '' (K ⁻¹' C)
  have hL : IsCompact L :=
    ((hH.isCompact_preimage hC).image continuous_snd).union
      ((hK.isCompact_preimage hC).image continuous_snd)
  apply (isCompact_univ.prod hL).of_isClosed_subset
    (hC.isClosed.preimage (H.trans K).continuous)
  intro q hq
  refine ⟨mem_univ _, ?_⟩
  change (H.trans K) q ∈ C at hq
  rw [ContinuousMap.Homotopy.trans_apply] at hq
  split_ifs at hq with hs
  · exact Or.inl ⟨(_, q.2), hq, rfl⟩
  · exact Or.inr ⟨(_, q.2), hq, rfl⟩

/-- The actual full proper inverse homotopy on P lifts to the literal W,
using its exact cap-preimage control at every time. -/
def cappedInverseHomotopy {U : Set X} {V : Set Y}
    (F : C(X,Y)) (G : C(Y,X))
    (hF : ∀ x, x ∈ U ↔ F x ∈ V) (hG : ∀ y, y ∈ V ↔ G y ∈ U)
    (H : (G.comp F).Homotopy (ContinuousMap.id X))
    (hU : ∀ s x, x ∈ U ↔ H (s,x) ∈ U) :
    ((capLift G hG).comp (capLift F hF)).Homotopy (ContinuousMap.id (CappedCylinder U)) where
  toContinuousMap := capFamily H.toContinuousMap hU
  map_zero_left q := Subtype.ext (Prod.ext (H.apply_zero q.val.1) rfl)
  map_one_left q := Subtype.ext (Prod.ext (H.apply_one q.val.1) rfl)

end Poincare4D.ProperCobordism
