import ActualFiniteMarkedPair
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Poincare4D
open DifferentialGeometry.Topology GlobalSelfPlumbing
open CassonFiniteStandardPair CassonStandardHandle StandardKirbyReference
open CoreFramedTubeBridge GeneratorCompressionSphere

-- The endpoint elaborates with only sign and the literal original quotient,
-- original radii, and original corrected parent inclusion written out.
example (sign : Fin 1 → Bool) :
    ∃ H : CoreFramedTubeBridge.CorrectedNext sign
        FiniteSingleCancellation.zeroCount FiniteSingleCancellation.childSigns ≃ₜ
        (closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius 1) ×
          closedBall (0 : ℂ) normalRadius),
      ∀ p : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius 1) ×
          closedBall (0 : ℂ) normalRadius,
        H (CoreFramedTubeBridge.parentInclusion sign
          FiniteSingleCancellation.zeroCount FiniteSingleCancellation.childSigns
          (FiniteCorrectedOuterMark.correctedMark sign p)) =
            (⟨p.1, sphere_subset_closedBall p.1.property⟩, p.2) :=
  exists_actual_finite_marked_pair sign

example (sign : Fin 1 → Bool) :
    ∃ H : FiniteSingleCancellation.Filled sign ≃ₜ (Disk × Disk),
      H '' range (correctedInclusion sign) = range standardAttaching :=
  exists_actual_finite_standard_pair sign

example (w : closedBall (0 : ℂ) canonicalRadius) :
    (standardNormalHomeomorph w : ℂ) = (height w)⁻¹ • (w : ℂ) :=
  standardNormalHomeomorph_coe w

example (w : Disk) : ∃ v : closedBall (0 : ℂ) canonicalRadius,
    standardNormalHomeomorph v = w := standardNormalHomeomorph.surjective w

-- The denominator is positive on the whole closed disk, including its rim.
example (w : closedBall (0 : ℂ) canonicalRadius) : 0 < height (w : ℂ) := by
  apply height_pos
  exact mem_ball_zero_iff.mpr
    ((mem_closedBall_zero_iff.mp w.property).trans_lt canonicalRadius_lt_one)

example : FiniteKinkPorts.outerRadius 1 = 8 := by
  norm_num [FiniteKinkPorts.outerRadius]
example : normalRadius = 1 / 8 := rfl
example : ∃ _sign : Fin 1 → Bool, True := ⟨fun _ => false, trivial⟩

-- An actual original rim parameter exists, and the same H fixes it too.
example (sign : Fin 1 → Bool) :
    ∃ p : FiniteKinkPorts.OuterTorus 1, ‖(p.2 : ℂ)‖ = normalRadius ∧
      ∃ H : FiniteSingleCancellation.Filled sign ≃ₜ OriginalCompactHandle,
        H (correctedInclusion sign p) =
          (⟨p.1, sphere_subset_closedBall p.1.property⟩, p.2) := by
  let w : closedBall (0 : ℂ) normalRadius :=
    ⟨(normalRadius : ℂ), by norm_num [normalRadius, mem_closedBall_zero_iff]⟩
  let p : FiniteKinkPorts.OuterTorus 1 :=
    ((FiniteOuterCoordinates.circleCoordinate 1).symm 0, w)
  obtain ⟨H, hH⟩ := exists_actual_finite_marked_pair sign
  exact ⟨p, by norm_num [p, w, normalRadius], H, hH p⟩

example (sign : Fin 1 → Bool) (p : FiniteKinkPorts.OuterTorus 1) :
    finiteBallCoordinates sign (correctedInclusion sign p) =
      (⟨CassonTorusProfile.actualCorrectedPoint sign p,
        sphere_subset_closedBall (CassonTorusProfile.actualCorrectedPoint sign p).property⟩ : Ball) :=
  finiteBallCoordinates_corrected sign p

#check @exists_actual_finite_marked_pair
#check @exists_actual_finite_standard_pair
#check @standardNormalHomeomorph
#check @standardNormalRead_surjective
#check @finite_pair_of_sphere_standardization
