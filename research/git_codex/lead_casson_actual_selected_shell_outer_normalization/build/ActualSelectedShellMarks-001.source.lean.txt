import ActualSelectedShellCoordinates
import ActualUnaryOuterGroup

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology Metric Function
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀ parameterGauge)
open ActualDepthDesign (stdPath continuous_stdPath injective_stdPath)
open ActualDesignDatum (childChart childChart_interior actualInnerBoundary actualOuterBoundary
  actualOuterBase actualOuterMeridian actualOuterBoundary_pi1_injective_iff
  prototypeExterior wholeInnerBoundaryParameter continuous_wholeInnerBoundaryParameter
  InnerBoundaryParameters originalInnerPhaseHomeomorph innerPeripheralPhaseBase innerMeridianClass
  fundamentalGroup_map_comp_apply)

variable (T : LevelTree) (n : ℕ) (v : Vertex T n) (k : Fin (T.kinkCount n v))

theorem selectedFilledShellInnerMark_exact :
    (multiChildShellIntoFilled T n v k).comp (multiChildInnerMark T n v k) =
      (⟨selectedFilledShellHomeomorph T n v k,
        (selectedFilledShellHomeomorph T n v k).continuous⟩ : C(_, _)).comp
      (actualInnerBoundary (xor (T.sign n v k) true)) := by
  apply ContinuousMap.ext
  intro p
  apply Subtype.ext
  change (multiChildInnerMark T n v k p).val =
    (selectedFilledShellHomeomorph T n v k (actualInnerBoundary (xor (T.sign n v k) true) p)).val
  rw [selectedFilledShellHomeomorph_read]
  change selectedHostPlacement T n v k (signedTubeParam₀ _ (wholeInnerBoundaryParameter p)) =
    (selectedParentCoordinates T n v k (signedTubeParam₀ _ (wholeInnerBoundaryParameter p))).val
  exact (selectedParentCoordinates_prototype T n v k _).symm

private theorem parentOuter_not_in_port (p : Parameters) (hp : ‖(p.2 : ℂ)‖ = 2)
    (j : Fin (T.kinkCount n v)) : stdPath T n v p ∉ portChildTube T n v j := by
  intro h
  rw [portChildTube_eq_placement_image] at h
  obtain ⟨a,-,ha⟩ := h
  have he : childChart (T.sign n v) j a = p := injective_stdPath T n v ha
  have hf := childChart_interior (T.sign n v) j a
  change ‖((childChart (T.sign n v) j a).2 : ℂ)‖ < 2 at hf
  rw [he,hp] at hf
  exact lt_irrefl _ hf

private def outerPhaseParam (p : Real.Angle × Real.Angle) : Parameters :=
  wholeInnerBoundaryParameter (originalInnerPhaseHomeomorph p)

private theorem outerPhaseParam_radius (p : Real.Angle × Real.Angle) :
    ‖((outerPhaseParam p).2 : ℂ)‖ = 2 :=
  mem_sphere_zero_iff_norm.mp (originalInnerPhaseHomeomorph p).2.property

/-- On the literal exposed shell the parent outer rim keeps its exact longitude
and normal phase, independently of the selected child. -/
def multiChildOuterPhaseMark : C(Real.Angle × Real.Angle,multiChildShell T n v) where
  toFun p := ⟨stdPath T n v (outerPhaseParam p),⟨_,rfl⟩,by
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact parentOuter_not_in_port T n v _ (outerPhaseParam_radius p) j (interior_subset hj)⟩
  continuous_toFun := ((continuous_stdPath T n v).comp
    (continuous_wholeInnerBoundaryParameter.comp originalInnerPhaseHomeomorph.continuous)).subtype_mk _

theorem multiChildOuterPhaseMark_read (p : Real.Angle × Real.Angle) :
    (multiChildOuterPhaseMark T n v p).val =
      stdPath T n v (wholeInnerBoundaryParameter (originalInnerPhaseHomeomorph p)) :=
  rfl

/-- Fill the complete original sibling tori and read the remaining exterior in
the normalized parent coordinates. -/
def selectedOuterPrototypeRead :
    C(multiChildShell T n v,prototypeExterior (xor (T.sign n v k) true)) :=
  (⟨(selectedFilledShellHomeomorph T n v k).symm,
    (selectedFilledShellHomeomorph T n v k).symm.continuous⟩ : C(_, _)).comp
    (multiChildShellIntoFilled T n v k)

theorem multiChildOuterPhaseMark_factor :
    (selectedOuterPrototypeRead T n v k).comp (multiChildOuterPhaseMark T n v) =
      actualOuterBoundary (xor (T.sign n v k) true) := by
  apply ContinuousMap.ext
  intro p
  apply (selectedFilledShellHomeomorph T n v k).injective
  change (selectedFilledShellHomeomorph T n v k)
    ((selectedFilledShellHomeomorph T n v k).symm
      (multiChildShellIntoFilled T n v k (multiChildOuterPhaseMark T n v p))) = _
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  rw [selectedFilledShellHomeomorph_read]
  change stdPath T n v (outerPhaseParam p) =
    (selectedParentCoordinates T n v k (outerPhaseParam p)).val
  rw [selectedParentCoordinates_outer T n v k _ (outerPhaseParam_radius p)]

/-- The actual displayed outer meridian at the usual phase base. -/
abbrev multiChildOuterMeridian :
    FundamentalGroup (multiChildShell T n v) (multiChildOuterPhaseMark T n v innerPeripheralPhaseBase) :=
  FundamentalGroup.map (multiChildOuterPhaseMark T n v) innerPeripheralPhaseBase innerMeridianClass

theorem multiChildOuterMeridian_transport :
    (⟨selectedOuterPrototypeRead T n v k
        (multiChildOuterPhaseMark T n v innerPeripheralPhaseBase),
      FundamentalGroup.map (selectedOuterPrototypeRead T n v k)
        (multiChildOuterPhaseMark T n v innerPeripheralPhaseBase) (multiChildOuterMeridian T n v)⟩ :
      Σ p : prototypeExterior (xor (T.sign n v k) true), FundamentalGroup _ p) =
    ⟨actualOuterBase (xor (T.sign n v k) true),actualOuterMeridian (xor (T.sign n v k) true)⟩ := by
  let mer := fun f : C(Real.Angle × Real.Angle,prototypeExterior (xor (T.sign n v k) true)) =>
    (⟨f innerPeripheralPhaseBase,FundamentalGroup.map f innerPeripheralPhaseBase innerMeridianClass⟩ :
      Σ p : prototypeExterior (xor (T.sign n v k) true), FundamentalGroup _ p)
  calc
    _ = mer ((selectedOuterPrototypeRead T n v k).comp (multiChildOuterPhaseMark T n v)) := by
      apply Sigma.ext rfl
      apply heq_of_eq
      exact (fundamentalGroup_map_comp_apply (multiChildOuterPhaseMark T n v)
        (selectedOuterPrototypeRead T n v k) innerPeripheralPhaseBase innerMeridianClass).symm
    _ = _ := congrArg mer (multiChildOuterPhaseMark_factor T n v k)

theorem multiChildOuterMeridian_power_detect (e : ℤ)
    (h : multiChildOuterMeridian T n v ^ e = 1) :
    actualOuterMeridian (xor (T.sign n v k) true) ^ e = 1 := by
  have hf : (FundamentalGroup.map
    ((selectedOuterPrototypeRead T n v k).comp (multiChildOuterPhaseMark T n v)) innerPeripheralPhaseBase
      innerMeridianClass) ^ e = 1 := by
    rw [fundamentalGroup_map_comp_apply]
    let F := FundamentalGroup.map (selectedOuterPrototypeRead T n v k)
      (multiChildOuterPhaseMark T n v innerPeripheralPhaseBase)
    change (F (multiChildOuterMeridian T n v)) ^ e = 1
    calc
      _ = F (multiChildOuterMeridian T n v ^ e) := (map_zpow F _ e).symm
      _ = 1 := by rw [h,map_one]
  rwa [multiChildOuterPhaseMark_factor] at hf

/-- The literal exposed-shell outer injection follows from the exact
prototype meridian condition; the filling map need not inject on π₁. -/
theorem multiChildOuterPhaseMark_pi1_injective_of_meridian
    (hmer : ∀ e : ℤ, actualOuterMeridian (xor (T.sign n v k) true) ^ e = 1 → e = 0) :
    Injective (FundamentalGroup.map (multiChildOuterPhaseMark T n v) innerPeripheralPhaseBase) := by
  have hp : Injective (FundamentalGroup.map
    ((selectedOuterPrototypeRead T n v k).comp (multiChildOuterPhaseMark T n v)) innerPeripheralPhaseBase) := by
    rw [multiChildOuterPhaseMark_factor]
    exact (actualOuterBoundary_pi1_injective_iff _).mpr hmer
  intro a b h
  apply hp
  simp only [fundamentalGroup_map_comp_apply,h]

end Poincare4D.ActualFrontier
