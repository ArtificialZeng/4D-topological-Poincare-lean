import I5XCollarCircleRead
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology TopologicalSpace CategoryTheory
open scoped ContinuousMap FundamentalGroupoid

namespace Poincare4D.H1.Handle.I5X

open DifferentialGeometry.Topology

local notation "qmk" => Path.Homotopic.Quotient.mk

def readCollarLoop {T : Type*} [TopologicalSpace T] (f : C(CollarCircle,T)) :
    Path (f (collarTurn 0)) (f (collarTurn 0)) := collarTurnLoop.map f.continuous

/-- A free homotopy changes the based class by its actual basepoint track. -/
theorem collar_loop_conjugacy {T : Type*} [TopologicalSpace T] {f g : C(CollarCircle,T)}
    (H : f.Homotopy g) :
    fundamentalGroupChangeBasepoint (H.evalAt (collarTurn 0))
        (CategoryTheory.End.of ⟦readCollarLoop g⟧) =
      CategoryTheory.End.of ⟦readCollarLoop f⟧ := by
  have hn := Path.Homotopic.map_trans_evalAt H collarTurnLoop
  have hh := Path.Homotopic.Quotient.eq.mpr hn
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at hh
  rw [fundamentalGroupChangeBasepoint_apply]
  apply CategoryTheory.End.ext
  change ((qmk (H.evalAt (collarTurn 0))).trans (qmk (readCollarLoop g))).trans
    ((qmk (H.evalAt (collarTurn 0))).symm) = qmk (readCollarLoop f)
  change (qmk (readCollarLoop f)).trans (qmk (H.evalAt (collarTurn 0))) =
    (qmk (H.evalAt (collarTurn 0))).trans (qmk (readCollarLoop g)) at hh
  rw [← hh,Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm,Path.Homotopic.Quotient.trans_refl]

private theorem collar_changeBase_trans {T : Type*} [TopologicalSpace T]
    {x y z : T} (a : Path x y) (b : Path y z) :
    fundamentalGroupChangeBasepoint (a.trans b) =
      (fundamentalGroupChangeBasepoint b).trans (fundamentalGroupChangeBasepoint a) := by
  ext p
  let α : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := ⟦a⟧
  let β : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk z := ⟦b⟧
  change ((α ≫ β) ≫ p.asHom) ≫ CategoryTheory.Groupoid.inv (α ≫ β) =
    (α ≫ ((β ≫ p.asHom) ≫ CategoryTheory.Groupoid.inv β)) ≫ CategoryTheory.Groupoid.inv α
  simp

/-- The normal generators may move through different free homotopies,
even when their initial or final basepoints coincide. -/
theorem collar_normal_generators_of_free_homotopy {T : Type*} [TopologicalSpace T] {k : ℕ}
    (f g : Fin k → C(CollarCircle,T)) (H : ∀ i, (f i).Homotopy (g i))
    (hgen : I5C.GeneratesPi1Normal (fun i => f i (collarTurn 0)) (fun i => readCollarLoop (f i))) :
    I5C.GeneratesPi1Normal (fun i => g i (collarTurn 0)) (fun i => readCollarLoop (g i)) := by
  intro x
  let S (u : Fin k → C(CollarCircle,T)) : Set (FundamentalGroup T x) :=
    {a | ∃ (i : Fin k) (p : Path x (u i (collarTurn 0))),
      a = fundamentalGroupChangeBasepoint p (CategoryTheory.End.of ⟦readCollarLoop (u i)⟧)}
  have hS : S f ⊆ S g := by
    rintro a ⟨i,p,rfl⟩
    refine ⟨i,p.trans ((H i).evalAt (collarTurn 0)),?_⟩
    rw [collar_changeBase_trans, MulEquiv.trans_apply, collar_loop_conjugacy (H i)]
  have h := Subgroup.normalClosure_mono hS
  have htop : Subgroup.normalClosure (S f) = ⊤ := hgen x
  change Subgroup.normalClosure (S g) = ⊤
  rw [htop] at h
  exact top_unique h

theorem readCollarLoop_null_of_free_homotopy {T : Type*} [TopologicalSpace T]
    {f : C(CollarCircle,T)} {p : T}
    (H : f.Homotopy (ContinuousMap.const CollarCircle p)) :
    (readCollarLoop f).Homotopic (Path.refl (f (collarTurn 0))) := by
  have h := collar_loop_conjugacy H
  have hconst : readCollarLoop (ContinuousMap.const CollarCircle p) = Path.refl p := by
    apply Path.ext
    rfl
  rw [hconst] at h
  change fundamentalGroupChangeBasepoint (H.evalAt (collarTurn 0))
    (1 : FundamentalGroup T p) = _ at h
  have hOne := (fundamentalGroupChangeBasepoint (H.evalAt (collarTurn 0))).map_one
  exact Path.Homotopic.Quotient.eq.mp
    (congrArg CategoryTheory.End.asHom (h.symm.trans hOne))

/-- Descend a literal based homotopy. The original pointwise relation to
the quotient circle is retained at the specified initial end. -/
theorem free_circle_homotopy_of_based {T : Type*} [TopologicalSpace T]
    {a : T} {p : Path a a} (F : p.Homotopy (Path.refl a))
    (f : C(CollarCircle,T)) (hread : ∀ t, f (collarTurn t) = p t) :
    ∃ H : f.Homotopy (ContinuousMap.const CollarCircle a),
      ∀ s t, H (s,collarTurn t) = F (s,t) := by
  let L : C(unitInterval × unitInterval,T) := ⟨F,F.continuous⟩
  obtain ⟨g,hg⟩ := factor_collar_turn L (fun s => (F.source s).trans (F.target s).symm)
  let H : f.Homotopy (ContinuousMap.const CollarCircle a) := {
    toFun := g
    continuous_toFun := g.continuous
    map_zero_left := by
      intro q
      obtain ⟨u,rfl⟩ := collarTurn_surjective q
      exact (hg 0 u).trans ((F.apply_zero u).trans (hread u).symm)
    map_one_left := by
      intro q
      obtain ⟨u,rfl⟩ := collarTurn_surjective q
      exact (hg 1 u).trans (F.apply_one u) }
  exact ⟨H,hg⟩

end Poincare4D.H1.Handle.I5X
