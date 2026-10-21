import ActualPantsConnectors

/-! Exact based transport needed by the ACTUAL radial and Hopf annuli.
Connector independence is proved through the existing conjugation theorem,
not inferred by silently identifying different fundamental-group basepoints. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.PreferredFramingPantsBoundaryCell
open DifferentialGeometry.Topology

theorem abelian_transport_independent {X : Type*} [TopologicalSpace X] {p q : X}
    (α β : Path p q) (a : FundamentalGroup X q) :
    Abelianization.of (fundamentalGroupChangeBasepoint α a) =
      Abelianization.of (fundamentalGroupChangeBasepoint β a) := by
  rw [fundamentalGroupChangeBasepoint_connector α β a,MulAut.conj_apply]
  simp only [map_mul,map_inv]
  simp [mul_comm]

/-- Faithful local source port of PantsDegrees.changeBasepoint_trans:62--76. -/
theorem transport_trans {X : Type*} [TopologicalSpace X] {p q r : X}
    (α : Path p q) (β : Path q r) (a : FundamentalGroup X r) :
    fundamentalGroupChangeBasepoint (α.trans β) a =
      fundamentalGroupChangeBasepoint α (fundamentalGroupChangeBasepoint β a) := by
  simp only [fundamentalGroupChangeBasepoint_apply]
  apply CategoryTheory.End.ext
  change ((Path.Homotopic.Quotient.mk (α.trans β)).trans a.asHom).trans
      (Path.Homotopic.Quotient.mk (α.trans β)).symm =
    ((Path.Homotopic.Quotient.mk α).trans (((Path.Homotopic.Quotient.mk β).trans a.asHom).trans
      (Path.Homotopic.Quotient.mk β).symm)).trans (Path.Homotopic.Quotient.mk α).symm
  rw [←Path.Homotopic.Quotient.mk_symm,Path.trans_symm,Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_symm]
  simp only [Path.Homotopic.Quotient.trans_assoc]

/-- Naturality of an ACTUAL free homotopy, including its actual base track.
Same argument as MarkedFundamentalGroup.homotopy_track, without choosing a path. -/
theorem map_homotopy_transport {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f g : C(X,Y)) (H : f.Homotopy g) (x : X) (a : FundamentalGroup X x) :
    FundamentalGroup.map f x a =
      fundamentalGroupChangeBasepoint (H.evalAt x) (FundamentalGroup.map g x a) := by
  apply CategoryTheory.End.ext
  let c := Path.Homotopic.Quotient.mk (H.evalAt x)
  have hn := (FundamentalGroupoidFunctor.homotopicMapsNatIso H).naturality a.asHom
  change (FundamentalGroup.map f x a).asHom.trans c = c.trans (FundamentalGroup.map g x a).asHom at hn
  have he := congrArg (fun q => q.trans c.symm) hn
  change (FundamentalGroup.map f x a).asHom = (c.trans (FundamentalGroup.map g x a).asHom).trans c.symm
  simpa only [Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl] using he

/-- The TWO specified based markings have the same actual abelianized class
under a genuine homotopy. The differing connectors are explicitly accounted for. -/
theorem abelian_map_homotopy {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f g : C(X,Y)) (H : f.Homotopy g) (x : X) {p : Y}
    (α : Path p (f x)) (β : Path p (g x)) (a : FundamentalGroup X x) :
    Abelianization.of (fundamentalGroupChangeBasepoint α (FundamentalGroup.map f x a)) =
      Abelianization.of (fundamentalGroupChangeBasepoint β (FundamentalGroup.map g x a)) := by
  have he := congrArg (fun b => Abelianization.of (fundamentalGroupChangeBasepoint α b))
    (map_homotopy_transport f g H x a)
  rw [←transport_trans] at he
  exact he.trans (abelian_transport_independent (α.trans (H.evalAt x)) β _)

end Poincare4D.PreferredFramingPantsBoundaryCell
