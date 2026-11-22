import B7ChildMarkedMeridian
import Poincare4D.FreeNormalLoopClassification
import Mathlib.Topology.TietzeExtension

/-! Winding and real lifts for the original marked solid-torus parameter. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7ChildOutgoing

open DifferentialGeometry.Topology (loopCircle)
open GlobalPlumbingCore (normalZero)
open GlobalPlumbingPushOff (NormalDisk)
open GlobalSelfPlumbing (normalRadius)
open FramingInvariant (baseCircleLoop rotatedNormal)
open B7RoofCover (shrinkNormal continuous_shrinkNormal shrinkNormal_zero shrinkNormal_one)

def winding (f : C(loopCircle,loopCircle)) : ℤ :=
  AddCircle.windingNumber
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (baseCircleLoop.map f.continuous)))

theorem winding_zero_of_simplyConnected {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    (c : C(loopCircle,X)) (f : C(X,loopCircle)) :
    winding (f.comp c) = 0 := by
  let p := baseCircleLoop.map c.continuous
  have hp : p.Homotopic (Path.refl (c 0)) := SimplyConnectedSpace.paths_homotopic _ _
  have hh := hp.map f
  change AddCircle.windingNumber (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (baseCircleLoop.map (f.comp c).continuous))) = 0
  have he : baseCircleLoop.map (f.comp c).continuous = p.map f.continuous := Path.ext rfl
  rw [he]
  have he' : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.map f.continuous)) = 1 :=
    congrArg FundamentalGroup.fromPath (Quotient.sound hh)
  rw [he']
  exact congrArg Multiplicative.toAdd (map_one (AddCircle.windingNumberIso (f (c 0))))

@[simp] theorem winding_const (y : loopCircle) : winding (ContinuousMap.const loopCircle y) = 0 := by
  let c := ContinuousMap.const loopCircle (0 : ℝ)
  let f := ContinuousMap.const ℝ y
  exact (winding_zero_of_simplyConnected c f)

def longitudeParam (n : ℕ) : C(loopCircle,FiniteKinkPorts.OuterTorus n) :=
  ⟨fun x => ((FiniteOuterCoordinates.circleCoordinate n).symm x,normalZero),
    (FiniteOuterCoordinates.circleCoordinate n).symm.continuous.prodMk continuous_const⟩

def meridianParam (n : ℕ) : C(loopCircle,FiniteKinkPorts.OuterTorus n) :=
  let c := rotatedNormal normalRadius 1 B7ChildRootCore.markedNormal
  ⟨fun x => ((FiniteOuterCoordinates.circleCoordinate n).symm (0 : loopCircle),(c x).val),
    continuous_const.prodMk (continuous_subtype_val.comp c.continuous)⟩

def phaseParam (n : ℕ) : C(FiniteKinkPorts.OuterTorus n,loopCircle) :=
  ⟨fun p => FiniteOuterCoordinates.circleCoordinate n p.1,
    (FiniteOuterCoordinates.circleCoordinate n).continuous.comp continuous_fst⟩

def centerHomotopy (n : ℕ) :
    (ContinuousMap.id (FiniteKinkPorts.OuterTorus n)).Homotopy
      ((longitudeParam n).comp (phaseParam n)) where
  toFun p := (p.2.1,shrinkNormal p.1 p.2.2)
  continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
    (continuous_shrinkNormal.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  map_zero_left p := Prod.ext rfl (shrinkNormal_zero p.2)
  map_one_left p := Prod.ext
    ((FiniteOuterCoordinates.circleCoordinate n).symm_apply_apply p.1).symm
    (shrinkNormal_one p.2)

def realQuotient : C(ℝ,loopCircle) :=
  ⟨(↑),(AddCircle.continuous_mk' (1 : ℝ))⟩

theorem solidTorus_lift_iff (n : ℕ) (f : C(FiniteKinkPorts.OuterTorus n,loopCircle)) :
    (∃ l : C(FiniteKinkPorts.OuterTorus n,ℝ), realQuotient.comp l = f) ↔
      winding (f.comp (longitudeParam n)) = 0 := by
  constructor
  · rintro ⟨l,rfl⟩
    exact winding_zero_of_simplyConnected (l.comp (longitudeParam n)) realQuotient
  · intro h
    obtain ⟨H⟩ := FreeNormalLoopClassification.circleMaps_homotopic_of_native_winding_eq
      (ContinuousMap.const loopCircle 0) (f.comp (longitudeParam n))
      ((winding_const 0).trans h.symm)
    let E := FiniteKinkPorts.OuterTorus n
    let P := (centerHomotopy n).symm
    let H' : (ContinuousMap.const E (0 : loopCircle)).Homotopy f :=
      (H.compContinuousMap (phaseParam n)).trans ((ContinuousMap.Homotopy.refl f).comp P)
    let g := ContinuousMap.const E (0 : ℝ)
    have hzero (x : E) : H'.toContinuousMap (0,x) = (realQuotient : ℝ → loopCircle) (g x) :=
      H'.apply_zero x
    let cov := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).isCoveringMap
    let L := cov.liftHomotopy H'.toContinuousMap g hzero
    refine ⟨L.comp ((ContinuousMap.const E (1 : I)).prodMk (ContinuousMap.id E)),?_⟩
    apply ContinuousMap.ext
    intro x
    exact (congr_fun (cov.liftHomotopy_lifts H'.toContinuousMap g hzero) (1,x)).trans
      (H'.apply_one x)

theorem meridian_winding_zero (n : ℕ) (f : C(FiniteKinkPorts.OuterTorus n,loopCircle)) :
    winding (f.comp (meridianParam n)) = 0 := by
  let c := rotatedNormal normalRadius 1 B7ChildRootCore.markedNormal
  let j : C(loopCircle,NormalDisk) := ⟨fun x => (c x).val,continuous_subtype_val.comp c.continuous⟩
  let F : C(NormalDisk,loopCircle) := f.comp
    ⟨fun w => ((FiniteOuterCoordinates.circleCoordinate n).symm (0 : loopCircle),w),
      continuous_const.prodMk continuous_id⟩
  let : ContractibleSpace NormalDisk :=
    (convex_closedBall (0 : ℂ) normalRadius).contractibleSpace
      ⟨B7ChildRootCore.markedNormal.val.val,B7ChildRootCore.markedNormal.val.property⟩
  exact winding_zero_of_simplyConnected j F

end Poincare4D.B7ChildOutgoing
