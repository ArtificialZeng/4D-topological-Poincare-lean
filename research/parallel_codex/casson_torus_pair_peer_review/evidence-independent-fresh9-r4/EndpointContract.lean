import ActualTorusStandardization
noncomputable section
set_option autoImplicit false
open Set Metric Poincare4D
open GlobalSelfPlumbing StandardKirbyReference CassonTorusPair CassonTorusProfile
open Round7FiniteOuterDiskRead

-- Exact independent elaboration of the advertised endpoint, with no
-- additional geometric hypothesis or typeclass assumption.
example (sign : Fin 1 → Bool) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ B : sphere (0 : E4) 1 ≃ₜ sphere (0 : E4) 1,
      ∀ p : FiniteKinkPorts.OuterTorus 1,
        B (finiteOuter sign (FiniteSingleCancellation.outerCoordinates
          (FiniteCorrectedOuterMark.markingTwist sign p))) =
        sphereHomeomorph (tube r hr hr1
          (FiniteOuterCoordinates.circleCoordinate 1 p.1,
            ⟨(r / normalRadius) • (p.2 : Plane), (standardNormal hr p.2).property⟩)) :=
  exists_actual_torus_standardization sign hr hr1

example : ∃ _sign : Fin 1 → Bool, ∃ r : ℝ, 0 < r ∧ r < 1 :=
  ⟨fun _ => false, 1/2, by norm_num, by norm_num⟩

-- The closed parameter domain has actual rim points.
example : ∃ p : FiniteKinkPorts.OuterTorus 1, ‖(p.2 : Plane)‖ = normalRadius := by
  let w : closedBall (0 : Plane) normalRadius :=
    ⟨(normalRadius : Plane), by norm_num [normalRadius, mem_closedBall_zero_iff]⟩
  exact ⟨((FiniteOuterCoordinates.circleCoordinate 1).symm 0, w), by
    norm_num [w, normalRadius]⟩

-- A boundary normal parameter is sent exactly to radius r.
example {r : ℝ} (hr : 0 < r) (w : closedBall (0 : Plane) normalRadius)
    (hw : ‖(w : Plane)‖ = normalRadius) : ‖(standardNormal hr w : Plane)‖ = r := by
  change ‖(r / normalRadius) • (w : Plane)‖ = r
  rw [norm_smul, Real.norm_of_nonneg (div_pos hr (by norm_num [normalRadius])).le, hw]
  exact div_mul_cancel₀ _ (by norm_num [normalRadius])

-- One fixed Bool controls a single involution, independent of longitude.
example (b : Bool) (z : Plane) : normalReflection b (normalReflection b z) = z := by
  cases b <;> simp [normalReflection]

#check Poincare4D.CassonTorusPair.exists_actual_torus_standardization
#check Poincare4D.CassonTorusPair.standardNormal
