import ThirdCoreBoundary

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualThirdCoreTrack
open Set Metric Topology unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open ThreeStageMeridian

def crossingLongitudinal (negative : Bool) : ℝ :=
  if negative then 3 * Real.pi / 2 + 5 / 72 else 5 / 72

theorem localCoordinates_crossing (negative : Bool) :
    BoundaryPeriodicLocal.localCoordinates negative (crossingLongitudinal negative, 0, 0) =
      (-(5 / 72 : ℝ), (facePuncture negative).1, (facePuncture negative).2) := by
  cases negative
  · change BoundaryPeriodicLocal.angleMap false (-(5 / 72), Real.pi / 2 + 0 / 2, 0) = _
    simp [BoundaryPeriodicLocal.angleMap, BoundaryPeriodicLocal.epsilon,
      BoundaryPeriodicLocal.phaseConstant, facePuncture]
    ring
  · have hr : 3 * Real.pi / 2 ≤ 3 * Real.pi / 2 + 5 / 72 := by linarith
    change BoundaryPeriodicLocal.angleMap true
      ((BoundaryLocalFlowbox.graph (3 * Real.pi / 2 + 5 / 72 + 0 / 2) -
        (3 * Real.pi / 2 + 5 / 72) + 0 / 2) / 2,
       (BoundaryLocalFlowbox.graph (3 * Real.pi / 2 + 5 / 72 + 0 / 2) +
        (3 * Real.pi / 2 + 5 / 72) + 3 * 0 / 2) / 2, 0) = _
    simp only [zero_div, add_zero, mul_zero]
    rw [BoundaryLocalFlowbox.graph_right hr]
    ext <;> simp [BoundaryPeriodicLocal.angleMap, BoundaryPeriodicLocal.epsilon,
      BoundaryPeriodicLocal.phaseConstant, facePuncture]; ring

theorem longitudinal_of_crossing (negative : Bool) (ℓ : ℝ)
    (h : (BoundaryPeriodicLocal.localCoordinates negative (ℓ, 0, 0)).1 = -(5 / 72 : ℝ)) :
    ℓ = crossingLongitudinal negative := by
  cases negative
  · change -ℓ = -(5 / 72 : ℝ) at h
    change ℓ = 5 / 72
    linarith
  · change (BoundaryLocalFlowbox.graph (ℓ + 0 / 2) - ℓ + 0 / 2) / 2 = -(5 / 72 : ℝ) at h
    change ℓ = 3 * Real.pi / 2 + 5 / 72
    simp only [zero_div, add_zero] at h
    by_cases h1 : ℓ ≤ Real.pi / 2
    · rw [BoundaryLocalFlowbox.graph_left h1] at h
      linarith
    · by_cases h2 : ℓ ≤ 3 * Real.pi / 2
      · rw [BoundaryLocalFlowbox.graph_middle (le_of_not_ge h1) h2] at h
        linarith
      · rw [BoundaryLocalFlowbox.graph_right (le_of_not_ge h2)] at h
        linarith

theorem polarMap_crossing (negative : Bool) :
    BoundaryPeriodicLocal.polarMap (-(5 / 72 : ℝ), (facePuncture negative).1,
      (facePuncture negative).2) = boundaryAmbient (crossingAngles negative) := by
  simp [BoundaryPeriodicLocal.polarMap, LocalPlumbingBoundary.firstRadius,
    LocalPlumbingBoundary.secondRadius, boundaryAmbient, crossingAngles, normalRadius]
  norm_num

theorem boundaryAmbient_injective : Function.Injective boundaryAmbient := by
  intro u v h
  apply Prod.ext
  · apply Circle.ext
    exact smul_right_injective Plane (by norm_num [normalRadius] : normalRadius ≠ 0)
      (congrArg Prod.fst h)
  · apply Circle.ext
    exact smul_right_injective Plane (by norm_num : (7 / 36 : ℝ) ≠ 0) (congrArg Prod.snd h)

/-- The ORIGINAL periodic core curve meets the required boundary torus at these exact phases. -/
theorem original_coreCircle_crossing (negative : Bool) (θ : loopCircle) (u : Circle × Circle)
    (h : (BoundaryPeriodicFamily.coreCircle negative θ : GlobalSelfPlumbing.Space negative) =
      GlobalSelfPlumbing.localInclusion negative (boundaryPatch negative u)) :
    u = crossingAngles negative := by
  obtain ⟨t, rfl⟩ := exists_interval_rep θ
  rw [BoundaryPeriodicFamily.coreCircle_apply, BoundaryPeriodicFamily.periodicFamily_interval] at h
  unfold ParametricCirclePasting.closedPath at h
  rw [Path.trans_apply] at h
  split_ifs at h with ht
  · change GlobalSelfPlumbing.localInclusion negative
        ((KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)).symm
          ⟨BoundaryPeriodicLocal.polarMap (BoundaryPeriodicLocal.localCoordinates negative
            (BoundaryPeriodicLocal.longitudinal negative ⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩,
              0, 0)), _⟩) = _ at h
    have hloc := (GlobalSelfPlumbing.isClosedEmbedding_localInclusion negative).injective h
    have hval := congrArg (fun q => ((KinkyPlumbing.closedPlumbingHomeomorph negative
      (by norm_num : normalRadius ≤ portRadius) q) : KinkyPlumbing.Ambient)) hloc
    simp only [Homeomorph.apply_symm_apply] at hval
    change BoundaryPeriodicLocal.polarMap _ =
      KinkyPlumbing.closedRealization negative _ (boundaryPatch negative u) at hval
    rw [boundary_realization] at hval
    set ℓ := BoundaryPeriodicLocal.longitudinal negative
      ⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩
    set L := BoundaryPeriodicLocal.localCoordinates negative (ℓ, 0, 0) with hL
    have hn2 := congrArg (fun p : KinkyPlumbing.Ambient => ‖p.2‖) hval
    change ‖LocalPlumbingBoundary.secondRadius normalRadius L.1 • (Circle.exp L.2.2 : Plane)‖ =
      ‖(boundaryAmbient u).2‖ at hn2
    rw [norm_smul, Circle.norm_coe, mul_one, (boundary_norms u).2] at hn2
    have hσ : L.1 = -(5 / 72 : ℝ) := by
      dsimp [LocalPlumbingBoundary.secondRadius] at hn2
      rw [abs_of_nonneg (by have := le_max_right (-L.1) 0; nlinarith [normalRadius_pos])] at hn2
      by_cases hs : 0 ≤ -L.1
      · rw [max_eq_left hs] at hn2
        norm_num [normalRadius] at hn2
        linarith
      · rw [max_eq_right (le_of_not_ge hs)] at hn2
        norm_num [normalRadius] at hn2
    have hℓ := longitudinal_of_crossing negative ℓ hσ
    change BoundaryPeriodicLocal.polarMap L = boundaryAmbient u at hval
    rw [hL, hℓ, localCoordinates_crossing, polarMap_crossing] at hval
    exact boundaryAmbient_injective hval.symm
  · exfalso
    obtain ⟨o, ho⟩ : ∃ o, ((ParametricCirclePasting.returnPath (BoundaryPeriodicFamily.localFamily negative)
        (BoundaryPeriodicFamily.outsideFamily negative) (BoundaryPeriodicFamily.faces_zero negative)
        (BoundaryPeriodicFamily.faces_one negative) BoundaryPeriodicFamily.zeroTransverse
        ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.2]⟩ : GlobalPlumbingBoundaryDefs.BoundarySpace negative) :
          GlobalSelfPlumbing.Space negative) = GlobalSelfPlumbing.outsideInclusion negative o := ⟨_, rfl⟩
    rw [ho] at h
    obtain ⟨⟨b, sv⟩, ha, -⟩ := (adjunction_cell_eq_lower_iff (GlobalSelfPlumbing.localPorts negative)
      GlobalSelfPlumbing.outsidePorts GlobalSelfPlumbing.injective_outsidePorts (boundaryPatch negative u) o).mp h.symm
    have hr := congrArg (KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)) ha
    rw [GlobalPlumbingCore.localPorts_realization, boundary_realization] at hr
    have hs := mem_sphere_zero_iff_norm.mp sv.1.2
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hr
      have hbad := congrArg (fun p : KinkyPlumbing.Ambient => ‖p.1‖) hr
      rw [(boundary_norms u).1, hs] at hbad
      norm_num [portRadius] at hbad
    · simp only [↓reduceIte, KinkyPlumbing.signedSwap_apply] at hr
      have hbad := congrArg (fun p : KinkyPlumbing.Ambient => ‖p.2‖) hr
      rw [(boundary_norms u).2, norm_planeTwist, hs] at hbad
      norm_num [portRadius] at hbad

end Poincare4D.ActualThirdCoreTrack
