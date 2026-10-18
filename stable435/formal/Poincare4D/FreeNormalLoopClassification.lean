import Poincare4D.NativeWindingTransport
import Poincare4D.ActualPeripheralHomotopy

/-! Free homotopy of actual punctured-normal-disk circle maps from equality
of native winding, with no equality or positivity condition on their values
at the source basepoint. Peripheral homotopies remain in the actual core
complement; no ambient isotopy or preferred framing is asserted. -/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.FreeNormalLoopClassification

open Set Metric Topology
open FramingInvariant ChildNormalLoop NativeWindingTransport
open DifferentialGeometry.Topology
open scoped unitInterval

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- An actual joint homotopy subtracting the chosen real representative of
the target basepoint continuously. -/
def phaseCenteringHomotopy (ρ : C(loopCircle, loopCircle)) :
    ρ.Homotopy (centeredCircleMap ρ) where
  toFun q := ρ q.2 -
    (((q.1 : ℝ) * (AddCircle.equivIco (1 : ℝ) 0 (ρ 0) : ℝ) : ℝ) : loopCircle)
  continuous_toFun := by fun_prop
  map_zero_left z := by simp
  map_one_left z := by
    change ρ z - (((1 : ℝ) *
      (AddCircle.equivIco (1 : ℝ) 0 (ρ 0) : ℝ) : ℝ) : loopCircle) = _
    rw [one_mul, AddCircle.coe_equivIco]
    rfl

/-- The centered interval loop descends to precisely the centered circle map,
including the identified interval endpoints. -/
theorem pathToCircle_centeredLoop (ρ : C(loopCircle, loopCircle)) :
    pathToCircle (centeredLoop (baseCircleLoop.map ρ.continuous)) =
      centeredCircleMap ρ := by
  ext θ
  obtain ⟨t, rfl⟩ := unitInterval_to_loopCircle_surjective θ
  rw [pathToCircle_coe]
  change ρ (baseCircleLoop t) - ρ 0 = ρ ((t : ℝ) : loopCircle) - ρ 0
  rw [baseCircleLoop_apply]

/-- Arbitrary continuous target-circle maps with equal native winding are
freely homotopic, proved by centering and native winding injectivity. -/
theorem circleMaps_homotopic_of_native_winding_eq
    (ρ τ : C(loopCircle, loopCircle))
    (h : AddCircle.windingNumber
        (FundamentalGroup.fromPath ⟦baseCircleLoop.map ρ.continuous⟧) =
      AddCircle.windingNumber
        (FundamentalGroup.fromPath ⟦baseCircleLoop.map τ.continuous⟧)) :
    ρ.Homotopic τ := by
  let p := centeredLoop (baseCircleLoop.map ρ.continuous)
  let q := centeredLoop (baseCircleLoop.map τ.continuous)
  have hw : AddCircle.windingNumber (FundamentalGroup.fromPath ⟦p⟧) =
      AddCircle.windingNumber (FundamentalGroup.fromPath ⟦q⟧) :=
    (windingNumber_centeredLoop _).trans (h.trans (windingNumber_centeredLoop _).symm)
  have he : FundamentalGroup.fromPath ⟦p⟧ = FundamentalGroup.fromPath ⟦q⟧ := by
    apply (AddCircle.windingNumberIso (0 : loopCircle)).injective
    exact congrArg Multiplicative.ofAdd hw
  have hpq : p.Homotopic q := Quotient.exact (congrArg CategoryTheory.End.asHom he)
  have hc := pathToCircle_homotopic hpq
  change (pathToCircle (centeredLoop (baseCircleLoop.map ρ.continuous))).Homotopic
    (pathToCircle (centeredLoop (baseCircleLoop.map τ.continuous))) at hc
  rw [pathToCircle_centeredLoop, pathToCircle_centeredLoop] at hc
  exact (ContinuousMap.Homotopic.trans ⟨phaseCenteringHomotopy ρ⟩ hc).trans
    ⟨(phaseCenteringHomotopy τ).symm⟩

/-- The actual phase map in the existing punctured-disk polar coordinates. -/
def angleMap {r : ℝ} (α : C(loopCircle, PuncturedDisk r)) : C(loopCircle, loopCircle) :=
  (normalAngle r).comp α

@[simp]
theorem normalWinding_map_eq_angle {r : ℝ} (α : C(loopCircle, PuncturedDisk r)) :
    normalWinding (baseCircleLoop.map α.continuous) =
      AddCircle.windingNumber
        (FundamentalGroup.fromPath ⟦baseCircleLoop.map (angleMap α).continuous⟧) := by
  change AddCircle.windingNumber (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk ((baseCircleLoop.map α.continuous).map
      (normalAngle r).continuous))) = _
  rw [Path.map_map]
  rfl

/-- The radial component lies in the actual positive-radius interval. -/
def radiusMap {r : ℝ} (α : C(loopCircle, PuncturedDisk r)) : C(loopCircle, Ioc (0 : ℝ) r) :=
  (ContinuousMap.fst : C(Ioc (0 : ℝ) r × loopCircle, Ioc (0 : ℝ) r)).comp
    ((normalCoordinates r : C(PuncturedDisk r, Ioc (0 : ℝ) r × loopCircle)).comp α)

/-- Any two actual radial maps are homotopic, since their nonempty convex
radius interval is genuinely contractible. -/
theorem radiusMaps_homotopic {r : ℝ} (α β : C(loopCircle, PuncturedDisk r)) :
    (radiusMap α).Homotopic (radiusMap β) := by
  let : ContractibleSpace (Ioc (0 : ℝ) r) :=
    (convex_Ioc (0 : ℝ) r).contractibleSpace
      ⟨((normalCoordinates r) (α 0)).1, ((normalCoordinates r) (α 0)).1.property⟩
  obtain ⟨a, H⟩ := id_nullhomotopic (Ioc (0 : ℝ) r)
  have hα := H.comp (ContinuousMap.Homotopic.refl (radiusMap α))
  have hβ := H.comp (ContinuousMap.Homotopic.refl (radiusMap β))
  exact hα.trans hβ.symm

/-- Free classification on the actual punctured disk. The two values at
source zero can be unrelated points, with unrelated positive radii. -/
theorem normalMaps_homotopic_of_winding_eq {r : ℝ}
    (α β : C(loopCircle, PuncturedDisk r))
    (h : normalWinding (baseCircleLoop.map α.continuous) =
      normalWinding (baseCircleLoop.map β.continuous)) : α.Homotopic β := by
  have ha : (angleMap α).Homotopic (angleMap β) :=
    circleMaps_homotopic_of_native_winding_eq _ _
      ((normalWinding_map_eq_angle α).symm.trans
        (h.trans (normalWinding_map_eq_angle β)))
  have hp := (radiusMaps_homotopic α β).prodMk ha
  have he := (ContinuousMap.Homotopic.refl
    ((normalCoordinates r).symm : C(Ioc (0 : ℝ) r × loopCircle, PuncturedDisk r))).comp hp
  have hα : ((normalCoordinates r).symm : C(Ioc (0 : ℝ) r × loopCircle, PuncturedDisk r)).comp
      ((radiusMap α).prodMk (angleMap α)) = α := by
    apply ContinuousMap.ext
    intro θ
    change (normalCoordinates r).symm ((normalCoordinates r) (α θ)) = α θ
    exact (normalCoordinates r).symm_apply_apply (α θ)
  have hβ : ((normalCoordinates r).symm : C(Ioc (0 : ℝ) r × loopCircle, PuncturedDisk r)).comp
      ((radiusMap β).prodMk (angleMap β)) = β := by
    apply ContinuousMap.ext
    intro θ
    change (normalCoordinates r).symm ((normalCoordinates r) (β θ)) = β θ
    exact (normalCoordinates r).symm_apply_apply (β θ)
  rwa [hα, hβ] at he

/-- Equal native normal winding produces an actual homotopy of peripheral
parallels inside the complement of the actual immersed core. -/
theorem peripheralParallels_homotopic_of_free_winding_eq (negative : Bool)
    (α β : C(loopCircle, PuncturedDisk GlobalSelfPlumbing.normalRadius))
    (h : normalWinding (baseCircleLoop.map α.continuous) =
      normalWinding (baseCircleLoop.map β.continuous)) :
    (peripheralParallel negative α).Homotopic (peripheralParallel negative β) :=
  peripheralParallels_homotopic negative α β (normalMaps_homotopic_of_winding_eq α β h)

end Poincare4D.FreeNormalLoopClassification
