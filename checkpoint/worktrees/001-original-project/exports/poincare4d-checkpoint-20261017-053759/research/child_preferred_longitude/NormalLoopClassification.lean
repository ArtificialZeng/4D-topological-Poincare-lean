import Poincare4D.PuncturedNormalWinding
import DifferentialGeometry.Topology.FundamentalGroup.Product
import Mathlib.Analysis.Convex.Contractible

/-! Based loops in the actual punctured normal disk are classified by their
native normal winding. This is a peripheral comparison, not a definition of
preferred longitude or a claim about the parent's Kirby framing. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ChildNormalLoop
open Set Metric Topology
open FramingInvariant FiniteOuterTorusTwist
open DifferentialGeometry.Topology

def normalCoordinates (r : ℝ) : PuncturedDisk r ≃ₜ (Ioc (0 : ℝ) r × loopCircle) :=
  (polarCoordinates r).trans ((Homeomorph.refl _).prodCongr phaseCoordinate.symm)

@[simp] theorem normalCoordinates_angle (r : ℝ) (w : PuncturedDisk r) :
    (normalCoordinates r w).2 = normalAngle r w := rfl

theorem normalWinding_eq_iff_homotopic {r : ℝ} {w : PuncturedDisk r} (p q : Path w w) :
    normalWinding p = normalWinding q ↔ p.Homotopic q := by
  constructor
  · intro h
    let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    let e := normalCoordinates r
    let : ContractibleSpace (Ioc (0 : ℝ) r) :=
      (convex_Ioc (0 : ℝ) r).contractibleSpace ⟨(e w).1, (e w).1.property⟩
    have hang : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.map (normalAngle r).continuous)) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q.map (normalAngle r).continuous)) := by
      apply (AddCircle.windingNumberIso (normalAngle r w)).injective
      exact congrArg Multiplicative.ofAdd h
    have hprod : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.map e.continuous)) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q.map e.continuous)) := by
      apply (fundamentalGroupProdRightEquivOfSimplyConnected (e w).1 (e w).2).injective
      exact hang
    have hpq : (p.map e.continuous).Homotopic (q.map e.continuous) :=
      Quotient.exact (congrArg CategoryTheory.End.asHom hprod)
    have hb := (hpq.map ⟨e.symm, e.symm.continuous⟩).pathCast
      (e.symm_apply_apply w).symm (e.symm_apply_apply w).symm
    have hp : ((p.map e.continuous).map e.symm.continuous).cast
        (e.symm_apply_apply w).symm (e.symm_apply_apply w).symm = p := by
      apply Path.ext
      funext t
      exact e.symm_apply_apply (p t)
    have hq : ((q.map e.continuous).map e.symm.continuous).cast
        (e.symm_apply_apply w).symm (e.symm_apply_apply w).symm = q := by
      apply Path.ext
      funext t
      exact e.symm_apply_apply (q t)
    rw [hp, hq] at hb
    exact hb
  · exact normalWinding_homotopic

theorem positive_normalWinding_eq_iff_homotopic (r a : ℝ) (ha : 0 < a) (har : a ≤ r)
    (p q : Path (positivePoint r a ha har) (positivePoint r a ha har)) :
    normalWinding p = normalWinding q ↔ p.Homotopic q :=
  normalWinding_eq_iff_homotopic p q

end Poincare4D.ChildNormalLoop
