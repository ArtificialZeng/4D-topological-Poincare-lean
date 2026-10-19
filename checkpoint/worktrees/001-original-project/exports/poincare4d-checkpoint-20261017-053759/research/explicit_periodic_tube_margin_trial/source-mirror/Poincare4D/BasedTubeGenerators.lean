import Poincare4D.TwoKinkGeneratorLoops
import Poincare4D.TubeGeneratorHomotopy

/-! Actual based tube generators, with the actual moving-basepoint track
of the constructed positive free homotopy. At creation both imported research
branches were frozen author-stage dependencies awaiting independent review;
the README records this dependency status separately from the proof. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoKinkBasedTubeGenerators
open Set Topology ContinuousMap
open DifferentialGeometry.Topology
open TwoKinkFundamentalGroup

private theorem mapped_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x y : X} (γ : Path x y) {f : X→Y} (hf : Continuous f) (t : unitInterval) :
    γ.map hf t=f (γ t) := rfl

private theorem casted_apply {X : Type*} [TopologicalSpace X] {x y x' y' : X}
    (γ : Path x y) (hx : x'=x) (hy : y'=y) (t : unitInterval) :
    γ.cast hx hy t=γ t := rfl

abbrev ActualSpace (sign : Bool→Bool) := TwoKinkPlumbing.Space sign

theorem connector_source_eq (sign : Bool→Bool) (k : Bool) :
    actualBasepoint sign=(TwoKinkHomotopyType.homotopyEquivPinchedInterval sign).invFun
      (sideToAmbient k (sideBasepoint k)) := by
  rw [sideToAmbient_basepoint]
  rfl

theorem connector_target_eq (sign : Bool→Bool) (k : Bool) :
    TwoKinkCoreCircles.circleMap sign k 0=
      (TwoKinkHomotopyType.homotopyEquivPinchedInterval sign).invFun
        (sideToAmbient k (sideCircle k 0)) :=
  (congrArg (fun f : C(loopCircle,ActualSpace sign)=>f 0)
    (actual_circle_factorization sign k)).symm

def canonicalConnector (sign : Bool→Bool) (k : Bool) :
    Path (actualBasepoint sign) (TwoKinkCoreCircles.circleMap sign k 0) :=
  ((bridgeConnector k).map
    (((TwoKinkHomotopyType.homotopyEquivPinchedInterval sign).invFun.comp (sideToAmbient k)).continuous)).cast
    (connector_source_eq sign k) (connector_target_eq sign k)

def canonicalCircleLoop (sign : Bool→Bool) (k : Bool) :
    Path (TwoKinkCoreCircles.circleMap sign k 0) (TwoKinkCoreCircles.circleMap sign k 0) :=
  standardCircleLoop.map (TwoKinkCoreCircles.circleMap sign k).continuous

def canonicalBasedLoop (sign : Bool→Bool) (k : Bool) : Path (actualBasepoint sign) (actualBasepoint sign) :=
  ((canonicalConnector sign k).trans (canonicalCircleLoop sign k)).trans (canonicalConnector sign k).symm

set_option backward.isDefEq.respectTransparency false in
theorem canonicalBasedLoop_eq_actualBasedLoop (sign : Bool→Bool) (k : Bool) :
    canonicalBasedLoop sign k=actualBasedLoop sign k := by
  apply Path.ext
  funext t
  simp only [canonicalBasedLoop,canonicalConnector,canonicalCircleLoop,actualBasedLoop,pinchedBasedLoop,
    sideBasedLoop,mapped_apply,casted_apply,ContinuousMap.comp_apply,Path.trans_apply,Path.symm_apply]
  split_ifs <;> try simp_all only []
  all_goals try rfl
  exact (DFunLike.congr_fun (actual_circle_factorization sign k) _).symm

def centerComparison (sign : Bool→Bool) (k : Bool) :
    (TwoKinkGeneratorTubes.coreCircle sign k).Homotopy (TwoKinkCoreCircles.circleMap sign k) :=
  (TwoKinkTubeGenerators.centerCircle_homotopic_canonicalCircle sign k).some

def centerTrack (sign : Bool→Bool) (k : Bool) :
    Path (TwoKinkGeneratorTubes.coreCircle sign k 0) (TwoKinkCoreCircles.circleMap sign k 0) :=
  (centerComparison sign k).evalAt 0

def tubeConnector (sign : Bool→Bool) (k : Bool) :
    Path (actualBasepoint sign) (TwoKinkGeneratorTubes.coreCircle sign k 0) :=
  (canonicalConnector sign k).trans (centerTrack sign k).symm

def tubeCircleLoop (sign : Bool→Bool) (k : Bool) :
    Path (TwoKinkGeneratorTubes.coreCircle sign k 0) (TwoKinkGeneratorTubes.coreCircle sign k 0) :=
  standardCircleLoop.map (TwoKinkGeneratorTubes.coreCircle sign k).continuous

def tubeBasedLoop (sign : Bool→Bool) (k : Bool) : Path (actualBasepoint sign) (actualBasepoint sign) :=
  ((tubeConnector sign k).trans (tubeCircleLoop sign k)).trans (tubeConnector sign k).symm
/-- The actual comparison square on the unit-speed loop retains its
moving-basepoint track at both ends. -/
theorem comparison_square (sign : Bool→Bool) (k : Bool) :
    ((tubeCircleLoop sign k).trans (centerTrack sign k)).Homotopic
      ((centerTrack sign k).trans (canonicalCircleLoop sign k)) :=
  Path.Homotopic.map_trans_evalAt (centerComparison sign k) standardCircleLoop

set_option backward.isDefEq.respectTransparency false in
/-- Correcting the bridge by the inverse actual track gives equal based
classes. No assertion that the free homotopy fixes the circle basepoint is used. -/
theorem tubeBasedLoop_class_eq (sign : Bool→Bool) (k : Bool) :
    FundamentalGroup.fromPath ⟦tubeBasedLoop sign k⟧=
      FundamentalGroup.fromPath ⟦canonicalBasedLoop sign k⟧ := by
  have hn : Path.Homotopic.Quotient.trans ⟦tubeCircleLoop sign k⟧ ⟦centerTrack sign k⟧=
      Path.Homotopic.Quotient.trans ⟦centerTrack sign k⟧ ⟦canonicalCircleLoop sign k⟧ :=
    Quotient.sound (comparison_square sign k)
  simp only [Path.Homotopic.Quotient.mk''_eq_mk] at hn
  apply CategoryTheory.End.ext
  change ⟦tubeBasedLoop sign k⟧=⟦canonicalBasedLoop sign k⟧
  simp only [tubeBasedLoop,tubeConnector,canonicalBasedLoop,Path.trans_symm,Path.symm_symm,
    Path.Homotopic.Quotient.mk''_eq_mk,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rw [←Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (tubeCircleLoop sign k))
    (Path.Homotopic.Quotient.mk (centerTrack sign k))
    (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk (canonicalConnector sign k))),hn]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [←Path.Homotopic.Quotient.trans_assoc
    (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk (centerTrack sign k)))
    (Path.Homotopic.Quotient.mk (centerTrack sign k))
    (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk (canonicalCircleLoop sign k))
      (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk (canonicalConnector sign k)))),
    Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.refl_trans]

/-- The two actual tube-center loops, with the specified actual bridges,
are exactly the two displayed free generators of the actual whole space. -/
theorem freeGroup_generator_tubeLoop (sign : Bool→Bool) (k : Bool) :
    freeGroupEquivActual sign (FreeGroup.of k)=FundamentalGroup.fromPath ⟦tubeBasedLoop sign k⟧ := by
  rw [tubeBasedLoop_class_eq,canonicalBasedLoop_eq_actualBasedLoop]
  exact freeGroupEquivActual_generator_loop sign k

theorem tubeLoop_freeGroup_coordinate (sign : Bool→Bool) (k : Bool) :
    (freeGroupEquivActual sign).symm (FundamentalGroup.fromPath ⟦tubeBasedLoop sign k⟧)=FreeGroup.of k := by
  rw [←freeGroup_generator_tubeLoop,MulEquiv.symm_apply_apply]
end Poincare4D.TwoKinkBasedTubeGenerators
