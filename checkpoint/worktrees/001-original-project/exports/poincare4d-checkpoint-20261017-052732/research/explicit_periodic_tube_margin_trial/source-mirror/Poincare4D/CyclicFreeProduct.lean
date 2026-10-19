import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.FreeGroup.Basic

/-! An explicit free-product isomorphism, with its actual generator formula.
No freeness or presentation is supplied as an input. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.CyclicFreeProduct

universe u v

def cyclicHom {G : Type v} [Group G] (g : G) : Multiplicative ℤ →* G where
  toFun n := g ^ Multiplicative.toAdd n
  map_one' := by simp
  map_mul' a b := by simp [zpow_add]

abbrev CyclicProduct (ι : Type u) := Monoid.CoprodI (fun _ : ι => Multiplicative ℤ)

def toFree (ι : Type u) : CyclicProduct ι →* FreeGroup ι :=
  Monoid.CoprodI.lift (fun i => cyclicHom (FreeGroup.of i))

def fromFree (ι : Type u) : FreeGroup ι →* CyclicProduct ι :=
  FreeGroup.lift (fun i => Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd (1 : ℤ)))

theorem toFree_of (ι : Type u) (i : ι) (n : Multiplicative ℤ) :
    toFree ι (Monoid.CoprodI.of (i := i) n) = FreeGroup.of i ^ Multiplicative.toAdd n := by
  simp [toFree, cyclicHom]

theorem fromFree_of (ι : Type u) (i : ι) :
    fromFree ι (FreeGroup.of i) =
      Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd (1 : ℤ)) := by
  simp [fromFree]

theorem fromFree_toFree (ι : Type u) (x : CyclicProduct ι) :
    fromFree ι (toFree ι x) = x := by
  have he : (fromFree ι).comp (toFree ι) = MonoidHom.id _ := by
    apply Monoid.CoprodI.ext_hom
    intro i
    apply MonoidHom.ext
    intro n
    change fromFree ι (toFree ι (Monoid.CoprodI.of (i := i) n)) =
      Monoid.CoprodI.of (i := i) n
    rw [toFree_of, map_zpow, fromFree_of, ← map_zpow]
    congr 1
    exact (ofAdd_zsmul (Multiplicative.toAdd n) (1 : ℤ)).symm.trans (by simp)
  exact DFunLike.congr_fun he x

theorem toFree_fromFree (ι : Type u) (x : FreeGroup ι) :
    toFree ι (fromFree ι x) = x := by
  have he : (toFree ι).comp (fromFree ι) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro i
    simp [MonoidHom.comp_apply, fromFree_of, toFree_of]
  exact DFunLike.congr_fun he x

def equivFreeGroup (ι : Type u) : CyclicProduct ι ≃* FreeGroup ι where
  toFun := toFree ι
  invFun := fromFree ι
  left_inv := fromFree_toFree ι
  right_inv := toFree_fromFree ι
  map_mul' := (toFree ι).map_mul

theorem equivFreeGroup_generator (ι : Type u) (i : ι) :
    equivFreeGroup ι (Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd (1 : ℤ))) =
      FreeGroup.of i := by
  simp [equivFreeGroup, toFree_of]

end Poincare4D.CyclicFreeProduct
