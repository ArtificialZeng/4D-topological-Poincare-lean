import Submission.P4D.Port436
import Submission.P4D.PoincareLib.Topology.Homotopy.Simplex.LegacySingularInterface
import Submission.P4D.PoincareLib.Topology.Homotopy.Simplex.Singular.SimplexHornFilling
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

noncomputable section

/-!
# The singular simplicial set is a Kan complex

Intersections of topological faces realize the simplicial compatibility
identities. The continuous horn filler therefore supplies each simplicial
filler required by the Kan condition.
-/

set_option autoImplicit false

open CategoryTheory Simplicial
open scoped Topology

universe u

namespace Poincare.Topology

/-- A simplex face map is injective. -/
theorem stdSimplex_face_map_injective (n : Nat) (i : Fin (n + 2)) :
    Function.Injective (Convexity.StdSimplex.coordinateMap (S := Real) i.succAbove) := by
  intro z w h
  apply Subtype.ext
  funext l
  calc
    z l = Convexity.StdSimplex.coordinateMap i.succAbove z (i.succAbove l) :=
      (stdSimplex_face_succAbove n i z l).symm
    _ = Convexity.StdSimplex.coordinateMap i.succAbove w (i.succAbove l) :=
      DFunLike.congr_fun h (i.succAbove l)
    _ = w l := stdSimplex_face_succAbove n i w l

/-- The two ordered ways to include a codimension-two face agree. -/
theorem stdSimplex_two_face_comp (n : Nat) (j k : Fin (n + 3)) (hjk : j < k)
    (t : Convexity.StdSimplex.coordinateSet Real (Fin (n + 1))) :
    Convexity.StdSimplex.coordinateMap j.succAbove
      (Convexity.StdSimplex.coordinateMap (k.pred (Fin.ne_zero_of_lt hjk)).succAbove t) =
    Convexity.StdSimplex.coordinateMap k.succAbove
      (Convexity.StdSimplex.coordinateMap (j.castPred (Fin.ne_last_of_lt hjk)).succAbove t) := by
  rw [Convexity.StdSimplex.coordinateMap_comp_apply, Convexity.StdSimplex.coordinateMap_comp_apply]
  apply congrArg (fun a : Fin (n + 1) → Fin (n + 3) => Convexity.StdSimplex.coordinateMap a t)
  funext l
  have h := Fin.succAbove_succAbove_succAbove_predAbove j
    (k.pred (Fin.ne_zero_of_lt hjk)) l
  rw [Fin.succAbove_pred_of_lt j k hjk, Fin.predAbove_pred_of_lt k j hjk] at h
  exact h.symm

/-- A point common to two faces comes from their common lower face. -/
theorem exists_stdSimplex_two_face_preimage (n : Nat) (j k : Fin (n + 3))
    (hjk : j < k) (z w : Convexity.StdSimplex.coordinateSet Real (Fin (n + 2)))
    (hzw : Convexity.StdSimplex.coordinateMap j.succAbove z = Convexity.StdSimplex.coordinateMap k.succAbove w) :
    ∃ t : Convexity.StdSimplex.coordinateSet Real (Fin (n + 1)),
      Convexity.StdSimplex.coordinateMap (k.pred (Fin.ne_zero_of_lt hjk)).succAbove t = z ∧
        Convexity.StdSimplex.coordinateMap (j.castPred (Fin.ne_last_of_lt hjk)).succAbove t = w := by
  have hzk : z (k.pred (Fin.ne_zero_of_lt hjk)) = 0 := by
    calc
      z (k.pred (Fin.ne_zero_of_lt hjk)) =
          Convexity.StdSimplex.coordinateMap j.succAbove z (j.succAbove (k.pred (Fin.ne_zero_of_lt hjk))) :=
        (stdSimplex_face_succAbove (n + 1) j z _).symm
      _ = Convexity.StdSimplex.coordinateMap j.succAbove z k := by rw [Fin.succAbove_pred_of_lt j k hjk]
      _ = Convexity.StdSimplex.coordinateMap k.succAbove w k := DFunLike.congr_fun hzw k
      _ = 0 := stdSimplex_face_zero (n + 1) k w
  obtain ⟨t, ht⟩ :=
    (stdSimplex_face_range_iff n (k.pred (Fin.ne_zero_of_lt hjk)) z).mpr hzk
  refine ⟨t, ht, stdSimplex_face_map_injective (n + 1) k ?_⟩
  rw [← stdSimplex_two_face_comp n j k hjk t, ht]
  exact hzw

/-- Simplicially compatible singular faces agree at every common point. -/
theorem singular_horn_faces_agree (X : TopCat.{u}) (n : Nat) (i : Fin (n + 2))
    (f : ∀ j : Fin (n + 2), j ≠ i → ((Δ[n] : SSet.{u}) ⟶ TopCat.toSSet.obj X))
    (hf : SSet.horn.IsCompatible f)
    (j k : Fin (n + 2)) (hj : j ≠ i) (hk : k ≠ i)
    (z w : Convexity.StdSimplex.coordinateSet Real (Fin (n + 1)))
    (hzw : Convexity.StdSimplex.coordinateMap j.succAbove z = Convexity.StdSimplex.coordinateMap k.succAbove w) :
    X.legacyToSSetObjEquiv _ (SSet.yonedaEquiv (f j hj)) z =
      X.legacyToSSetObjEquiv _ (SSet.yonedaEquiv (f k hk)) w := by
  cases n with
  | zero =>
    have hjk : j = k := by
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hj
      obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hk
      exact ha.symm.trans ((congrArg i.succAbove (Subsingleton.elim a b)).trans hb)
    subst k
    have h := stdSimplex_face_map_injective 0 j hzw
    subst w
    rfl
  | succ n =>
    let g (j : Fin (n + 3)) (hj : j ≠ i) :=
      X.legacyToSSetObjEquiv _ (SSet.yonedaEquiv (f j hj))
    have hlt (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k)
        (z w : Convexity.StdSimplex.coordinateSet Real (Fin (n + 2)))
        (hzw : Convexity.StdSimplex.coordinateMap j.succAbove z = Convexity.StdSimplex.coordinateMap k.succAbove w) :
        g j hj z = g k hk w := by
      obtain ⟨t, htj, htk⟩ := exists_stdSimplex_two_face_preimage n j k hjk z w hzw
      have h := congrArg (fun a : (Δ[n] : SSet.{u}) ⟶ TopCat.toSSet.obj X =>
        X.legacyToSSetObjEquiv _ (SSet.yonedaEquiv a) t) (hf j k hj hk hjk)
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp,
        TopCat.legacyToSSetObjEquiv_δ_apply, TopCat.legacyToSSetObjEquiv_δ_apply, htj, htk] at h
      exact h
    rcases lt_trichotomy j k with hjk | hjk | hjk
    · exact hlt j k hj hk hjk z w hzw
    · subst k
      have h := stdSimplex_face_map_injective (n + 1) j hzw
      subst w
      rfl
    · exact (hlt k j hk hj hjk w z hzw.symm).symm

/-- The actual singular simplicial set of any topological space is Kan. -/
theorem singular_kanComplex (X : TopCat.{u}) :
    SSet.KanComplex (TopCat.toSSet.obj X) := by
  apply SSet.KanComplex.iff.mpr
  intro n i f hf
  obtain ⟨F, hF⟩ := exists_stdSimplex_compatible_face_extension n i
    (fun j hj => X.legacyToSSetObjEquiv _ (SSet.yonedaEquiv (f j hj)))
    (fun j k hj hk z w hzw => singular_horn_faces_agree X n i f hf j k hj hk z w hzw)
  refine ⟨SSet.yonedaEquiv.symm ((X.legacyToSSetObjEquiv _).symm F), ?_⟩
  intro j hj
  apply SSet.yonedaEquiv.injective
  apply (X.legacyToSSetObjEquiv _).injective
  ext z
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
    TopCat.legacyToSSetObjEquiv_δ_apply, Equiv.apply_symm_apply]
  exact hF j hj z

end Poincare.Topology
