import PinnedPantsGeometry
import ActualPantsBoundaryTransport
import DifferentialGeometry.Topology.FundamentalGroup.Circle

/-! Minimal circle transport required for the ACTUAL closed-pants proof.
The integer isomorphism is existing reference mathematics, not re-proved here.
The conjugacy calculation below retains all based connectors. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
open DifferentialGeometry.Topology
open scoped ContinuousMap Topology unitInterval ComplexConjugate
namespace Poincare4D.PreferredFramingPantsBoundaryCell.ReferencePants

def markedMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (x : X) {y : Y} (β : Path y (f x)) :
    FundamentalGroup X x →* FundamentalGroup Y y :=
  (fundamentalGroupChangeBasepoint β).toMonoidHom.comp (FundamentalGroup.map f x)

theorem comm_transport_independent {X G : Type*} [TopologicalSpace X] [CommGroup G]
    {p q : X} (φ : FundamentalGroup X p →* G) (α β : Path p q) (a : FundamentalGroup X q) :
    φ (fundamentalGroupChangeBasepoint α a) = φ (fundamentalGroupChangeBasepoint β a) := by
  rw [fundamentalGroupChangeBasepoint_connector α β a,MulAut.conj_apply]
  simp only [map_mul,map_inv]
  simp [mul_comm]

theorem comm_marked_homotopy {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CommGroup G] (f g : C(X,Y)) (H : f.Homotopy g) (x : X) {p : Y}
    (φ : FundamentalGroup Y p →* G) (α : Path p (f x)) (β : Path p (g x))
    (a : FundamentalGroup X x) :
    φ (markedMap f x α a) = φ (markedMap g x β a) := by
  change φ (fundamentalGroupChangeBasepoint α (FundamentalGroup.map f x a)) = _
  rw [map_homotopy_transport f g H x a,←transport_trans]
  exact comm_transport_independent φ _ β _

theorem changeBasepoint_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) {p q : X} (β : Path p q) (a : FundamentalGroup X q) :
    FundamentalGroup.map f p (fundamentalGroupChangeBasepoint β a) =
      fundamentalGroupChangeBasepoint (β.map f.continuous) (FundamentalGroup.map f q a) := by
  simp only [fundamentalGroupChangeBasepoint_apply]
  apply CategoryTheory.End.ext
  change (((Path.Homotopic.Quotient.mk β).trans a.asHom).trans
    (Path.Homotopic.Quotient.mk β).symm).map f =
      ((Path.Homotopic.Quotient.mk (β.map f.continuous)).trans (a.asHom.map f)).trans
        (Path.Homotopic.Quotient.mk (β.map f.continuous)).symm
  generalize a.asHom = z
  induction z using Path.Homotopic.Quotient.ind with
  | mk γ =>
    change Path.Homotopic.Quotient.mk (((β.trans γ).trans β.symm).map f.continuous) =
      Path.Homotopic.Quotient.mk (((β.map f.continuous).trans (γ.map f.continuous)).trans
        (β.map f.continuous).symm)
    rw [Path.map_trans,Path.map_trans,Path.map_symm]

def circleRead {Y : Type*} [TopologicalSpace Y] (ρ : C(Y,Circle)) (y : Y) :
    FundamentalGroup Y y →* Multiplicative ℤ :=
  fundamentalGroupCircleEquivInt.toMonoidHom.comp
    (markedMap ρ y (PathConnectedSpace.somePath 1 (ρ y)))

theorem circleRead_homotopy {Y : Type*} [TopologicalSpace Y] (f g : C(Y,Circle))
    (H : f.Homotopy g) (y : Y) (a : FundamentalGroup Y y) :
    circleRead f y a = circleRead g y a :=
  comm_marked_homotopy f g H y fundamentalGroupCircleEquivInt.toMonoidHom _ _ a

theorem circleRead_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (ρ : C(Y,Circle)) (f : C(X,Y)) (x : X) (a : FundamentalGroup X x) :
    circleRead ρ (f x) (FundamentalGroup.map f x a) = circleRead (ρ.comp f) x a := by
  unfold circleRead markedMap
  simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom]
  rw [fundamentalGroup_map_comp]
  rfl

theorem circleRead_marked {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (ρ : C(Y,Circle)) (f : C(X,Y)) (x : X) {y : Y} (β : Path y (f x))
    (a : FundamentalGroup X x) :
    circleRead ρ y (markedMap f x β a) = circleRead (ρ.comp f) x a := by
  have he : FundamentalGroup.map ρ y (markedMap f x β a) =
      fundamentalGroupChangeBasepoint (β.map ρ.continuous)
        (FundamentalGroup.map (ρ.comp f) x a) := by
    change FundamentalGroup.map ρ y (fundamentalGroupChangeBasepoint β (FundamentalGroup.map f x a)) = _
    rw [changeBasepoint_map,fundamentalGroup_map_comp]
    rfl
  change fundamentalGroupCircleEquivInt
    (fundamentalGroupChangeBasepoint (PathConnectedSpace.somePath 1 (ρ y))
      (FundamentalGroup.map ρ y (markedMap f x β a))) =
    fundamentalGroupCircleEquivInt
      (fundamentalGroupChangeBasepoint (PathConnectedSpace.somePath 1 ((ρ.comp f) x))
        (FundamentalGroup.map (ρ.comp f) x a))
  rw [he,←transport_trans]
  exact comm_transport_independent fundamentalGroupCircleEquivInt.toMonoidHom _ _ _

theorem circleRead_id (a : FundamentalGroup Circle 1) :
    circleRead (ContinuousMap.id Circle) 1 a = fundamentalGroupCircleEquivInt a := by
  unfold circleRead markedMap
  simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom]
  have h := comm_transport_independent fundamentalGroupCircleEquivInt.toMonoidHom
    (PathConnectedSpace.somePath 1 (ContinuousMap.id Circle 1)) (Path.refl 1)
    (FundamentalGroup.map (ContinuousMap.id Circle) 1 a)
  refine h.trans ?_
  simp only [fundamentalGroupChangeBasepoint_apply]
  apply congrArg fundamentalGroupCircleEquivInt
  apply CategoryTheory.End.ext
  change ((Path.Homotopic.Quotient.refl 1).trans
    (Path.Homotopic.Quotient.map a.asHom (ContinuousMap.id Circle))).trans
      (Path.Homotopic.Quotient.refl 1) = a.asHom
  simp only [Path.Homotopic.Quotient.refl_trans]
  generalize a.asHom = z
  induction z using Path.Homotopic.Quotient.ind with
  | mk γ =>
    change (Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.refl 1) = Path.Homotopic.Quotient.mk γ
    exact Path.Homotopic.Quotient.trans_refl _

theorem injective_circleRead {Y : Type*} [TopologicalSpace Y] (f : C(Circle,Y))
    (ρ : C(Y,Circle)) {y : Y} (β : Path y (f 1))
    (hf : Function.Bijective (FundamentalGroup.map f 1))
    (hρ : ρ.comp f = ContinuousMap.id Circle) : Function.Injective (circleRead ρ y) := by
  have hb : Function.Bijective (markedMap f 1 β) := (fundamentalGroupChangeBasepoint β).bijective.comp hf
  intro a b he
  obtain ⟨a,rfl⟩ := hb.surjective a
  obtain ⟨b,rfl⟩ := hb.surjective b
  rw [circleRead_marked,circleRead_marked,hρ,circleRead_id,circleRead_id] at he
  exact congrArg (markedMap f 1 β) (fundamentalGroupCircleEquivInt.injective he)

theorem fundamentalGroup_map_const {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (c : Y) (x : X) (a : FundamentalGroup X x) :
    FundamentalGroup.map (ContinuousMap.const X c) x a = 1 := by
  apply CategoryTheory.End.ext
  change a.asHom.map (ContinuousMap.const X c) = Path.Homotopic.Quotient.refl c
  generalize a.asHom = z
  induction z using Path.Homotopic.Quotient.ind with
  | mk γ =>
    change Path.Homotopic.Quotient.mk (γ.map continuous_const) = Path.Homotopic.Quotient.refl c
    rw [←Path.Homotopic.Quotient.mk_refl]
    congr 1

theorem circleRead_const {Y : Type*} [TopologicalSpace Y] (c : Circle) (y : Y)
    (a : FundamentalGroup Y y) : circleRead (ContinuousMap.const Y c) y a = 1 := by
  unfold circleRead markedMap
  simp only [MonoidHom.comp_apply,fundamentalGroup_map_const,map_one]

end Poincare4D.PreferredFramingPantsBoundaryCell.ReferencePants
