import ClaspZeroFraming
import DifferentialGeometry.Topology.FundamentalGroup.Product

/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the reference LICENSE.
Authors of the reference: DifferentialGeometry contributors
The product decomposition proof is adapted from the read-only
DifferentialGeometry/Topology/Homology/FirstHomologyProduct.lean, using
Poincare4D's compiled HurewiczCompat implementation and naturality.
-/
/-! The actual integral H1 product and group laws needed to evaluate the
frozen signed clasp's normal correction in its actual knot complement. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.ClaspHomology
open Set Metric Topology ContinuousMap
open DifferentialGeometry.Topology

abbrev H1 (X : Type) [TopologicalSpace X] := integralSingularHomology 1 X
abbrev Hmap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) :=
  integralSingularHomologyMap 1 f

def pair {S X Y : Type} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(S,X)) (g : C(S,Y)) : C(S,X×Y) :=
  ⟨fun s => (f s,g s),f.continuous.prodMk g.continuous⟩

abbrev leftAxis {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (y : Y) : C(X,X×Y) :=
  ⟨fun x => (x,y),continuous_id.prodMk continuous_const⟩

abbrev rightAxis {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (x : X) : C(Y,X×Y) :=
  ⟨fun y => (x,y),continuous_const.prodMk continuous_id⟩

theorem Hmap_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X,Y)) (g : C(Y,Z)) (c : H1 X) :
    Hmap (g.comp f) c=Hmap g (Hmap f c) :=
  LinearMap.congr_fun (integralSingularHomologyMap_comp 1 f g) c

theorem Hmap_id {X : Type} [TopologicalSpace X] (c : H1 X) :
    Hmap (ContinuousMap.id X) c=c :=
  LinearMap.congr_fun (integralSingularHomologyMap_id 1) c

theorem Hmap_const {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (y : Y) (c : H1 X) : Hmap (ContinuousMap.const X y) c=0 :=
  LinearMap.congr_fun (integralSingularHomologyMap_const 1 one_ne_zero y) c

/-- Actual Hurewicz and the actual product of loops supply H1 decomposition.
This local port avoids importing the unavailable native PL product closure. -/
theorem product_decomposition {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y] (x : X) (y : Y)
    (a : H1 (X×Y)) :
    Hmap (leftAxis y) (Hmap ContinuousMap.fst a)+
      Hmap (rightAxis x) (Hmap ContinuousMap.snd a)=a := by
  have hX (p : FundamentalGroup X x) :
      FundamentalGroup.map (leftAxis y) x p=CategoryTheory.End.of (Path.Homotopic.prod p.asHom (1:FundamentalGroup Y y).asHom) := by
    rcases p with ⟨p⟩
    induction p using Path.Homotopic.Quotient.ind with
    | mk p => rfl
  have hY (q : FundamentalGroup Y y) :
      FundamentalGroup.map (rightAxis x) y q=CategoryTheory.End.of (Path.Homotopic.prod (1:FundamentalGroup X x).asHom q.asHom) := by
    rcases q with ⟨q⟩
    induction q using Path.Homotopic.Quotient.ind with
    | mk q => rfl
  have hd (p : FundamentalGroup (X×Y) (x,y)) :
      FundamentalGroup.map (leftAxis y) x (FundamentalGroup.map ContinuousMap.fst (x,y) p)*
        FundamentalGroup.map (rightAxis x) y (FundamentalGroup.map ContinuousMap.snd (x,y) p)=p := by
    change FundamentalGroup.map (leftAxis y) x (CategoryTheory.End.of (Path.Homotopic.projLeft p.asHom))*
      FundamentalGroup.map (rightAxis x) y (CategoryTheory.End.of (Path.Homotopic.projRight p.asHom))=p
    rw [hX,hY]
    apply (fundamentalGroupProdEquiv x y).injective
    rw [map_mul]
    simp only [fundamentalGroupProdEquiv_apply,Path.Homotopic.projLeft_prod,
      Path.Homotopic.projRight_prod,Prod.mk_mul_mk]
    exact Prod.ext (@mul_one (FundamentalGroup X x) inferInstance (CategoryTheory.End.of (Path.Homotopic.projLeft p.asHom)))
      (@one_mul (FundamentalGroup Y y) inferInstance (CategoryTheory.End.of (Path.Homotopic.projRight p.asHom)))
  obtain ⟨p,hp⟩ := CircleHomologyWinding.HurewiczCompat.hurewiczOne_surjective
    (x,y) (Multiplicative.ofAdd a)
  have ha : (CircleHomologyWinding.HurewiczCompat.hurewiczOne (x,y) p).toAdd=a :=
    congrArg Multiplicative.toAdd hp
  rw [←ha]
  unfold Hmap
  rw [←CircleHomologyWinding.HurewiczCompat.hurewiczOne_map,
    ←CircleHomologyWinding.HurewiczCompat.hurewiczOne_map,
    ←CircleHomologyWinding.HurewiczCompat.hurewiczOne_map,
    ←CircleHomologyWinding.HurewiczCompat.hurewiczOne_map]
  change (CircleHomologyWinding.HurewiczCompat.hurewiczOne (x,y)
      (FundamentalGroup.map (leftAxis y) x (FundamentalGroup.map ContinuousMap.fst (x,y) p))*
    CircleHomologyWinding.HurewiczCompat.hurewiczOne (x,y)
      (FundamentalGroup.map (rightAxis x) y (FundamentalGroup.map ContinuousMap.snd (x,y) p))).toAdd=_
  rw [←map_mul,hd]

/-- Decomposition of the map of an arbitrary actual circle homology class. -/
theorem pair_homology {S X Y : Type} [TopologicalSpace S] [TopologicalSpace X]
    [TopologicalSpace Y] [PathConnectedSpace X] [PathConnectedSpace Y]
    (x : X) (y : Y) (f : C(S,X)) (g : C(S,Y)) (c : H1 S) :
    Hmap (pair f g) c=
      Hmap (leftAxis y) (Hmap f c)+Hmap (rightAxis x) (Hmap g c) := by
  have hd := (product_decomposition x y (Hmap (pair f g) c)).symm
  rw [←Hmap_comp (pair f g) ContinuousMap.fst,←Hmap_comp (pair f g) ContinuousMap.snd] at hd
  exact hd

def circleMul : C(Circle×Circle,Circle) :=
  ⟨fun p => p.1*p.2,continuous_fst.mul continuous_snd⟩

/-- Pointwise multiplication of actual circle maps adds their actual H1 maps.
No winding convention or choice of a generator is an input. -/
theorem circle_mul_homology {S : Type} [TopologicalSpace S]
    (f g : C(S,Circle)) (c : H1 S) :
    Hmap (circleMul.comp (pair f g)) c=Hmap f c+Hmap g c := by
  rw [Hmap_comp,pair_homology (1:Circle) (1:Circle),map_add,
    ←Hmap_comp (leftAxis (1:Circle)) circleMul,←Hmap_comp (rightAxis (1:Circle)) circleMul]
  have hl : circleMul.comp (leftAxis (1:Circle))=ContinuousMap.id Circle := by
    apply ContinuousMap.ext
    intro q
    exact mul_one q
  have hr : circleMul.comp (rightAxis (1:Circle))=ContinuousMap.id Circle := by
    apply ContinuousMap.ext
    intro q
    exact one_mul q
  rw [hl,hr,Hmap_id,Hmap_id]

def square : C(Circle,Circle) := ⟨fun q => q^2,by fun_prop⟩
def inverse : C(Circle,Circle) := ⟨fun q => q⁻¹,by fun_prop⟩

theorem square_homology (c : H1 Circle) : Hmap square c=(2:ℤ) • c := by
  have he : square=circleMul.comp (pair (ContinuousMap.id Circle) (ContinuousMap.id Circle)) := by
    apply ContinuousMap.ext
    intro q
    exact pow_two q
  rw [he,circle_mul_homology,Hmap_id,two_zsmul]

theorem inverse_homology (c : H1 Circle) : Hmap inverse c= -c := by
  have he : circleMul.comp (pair (ContinuousMap.id Circle) inverse)=
      ContinuousMap.const Circle 1 := by
    apply ContinuousMap.ext
    intro q
    exact mul_inv_cancel q
  have hh := circle_mul_homology (ContinuousMap.id Circle) inverse c
  rw [he,Hmap_const,Hmap_id] at hh
  exact eq_neg_of_add_eq_zero_right hh.symm

def signedPower (negative : Bool) : C(Circle,Circle) :=
  ⟨fun q => q^(if negative then (2:ℤ) else -2),by fun_prop⟩

theorem signedPower_homology (negative : Bool) (c : H1 Circle) :
    Hmap (signedPower negative) c=(if negative then (2:ℤ) else -2) • c := by
  cases negative
  · have he : signedPower false=inverse.comp square := by
      apply ContinuousMap.ext
      intro q
      change q^(-2:ℤ)=(q^2)⁻¹
      rw [zpow_neg,zpow_ofNat]
    rw [he,Hmap_comp,inverse_homology,square_homology]
    simp [neg_zsmul]
  · have he : signedPower true=square := by apply ContinuousMap.ext; intro q; simp [signedPower,square]
    rw [he,square_homology]
    rfl

end Poincare4D.ClaspHomology
