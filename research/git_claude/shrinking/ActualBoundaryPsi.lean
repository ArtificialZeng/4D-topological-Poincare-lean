import ActualFilledCutBallBoundary

/-!
# The actual boundary identification ψ — CP1, the forced pieces (CL-ACTUAL-BOUNDARY-PSI)

Dispatch `74a9db1b9`; ACK `d10732f5d`; blueprint `actual-signed-coface-build/PSI-BLUEPRINT.md` (`f141fb1a7`).

Every ψ of `exists_actual_boundary_psi` is prescribed on two pieces, and this file constructs that prescribed part
explicitly with its seams.

* **Target coface.** `target s rL rN a := cofaceParam 1 (signedTubeParam₀ (s xor true) (parameterGauge rL rN a))`,
  the packet's corrected zero-framed target.
  - `norm_tubeChart_le_half` and `norm_target_base`: its base coordinate has norm `≤ 2 < 8`, so it misses the whole
    parent torus. This is the well-posedness check.
  - `isClosedEmbedding_target`: a closed embedding for every gauge.
* **Source coface.** `sourceCoface s a` is the actual child cell `(a.2/2, r·e^{i a.1})` (`sourceCoface_val`).
  - `sourceCoface_corner`: on the parameter edge `‖a.2‖ = 2` it IS the folded actual tube point
    `lowerPoint (ballTube (t, r e^{i a.1}))`, at the phase `3/4 + t` read by `phaseCoordinate`.
* **Source parent torus.** `sourceOuter s a = lowerPoint (ballPoint (sideOf q) q v)` with
  `q = (3/8)·a.1` and `v = phase(a.1)^{correction} · a.2` (`sourceOuter_val`, `sourceOuter_q`, `sourceOuter_v`).
  On `‖a.2‖ = normalRadius` it lies on the roof's normal boundary (`norm_sourceOuter_v`).
* **Disjointness on both sides** (`sourceOuter_ne_sourceCoface`, `target_ne_parentOuter`).
* **The forced part of ψ.** `forcedHomeomorph s rL rN : range (forcedSource s) ≃ₜ range (forcedTarget s rL rN)`
  sends the whole parent torus to `parentOuter` and the whole coface to `target` (`forced_outer`, `forced_coface`).

Not claimed: the exterior map, the gluing, ψ, the gauge table, CP2/CP3.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology unitInterval
open DifferentialGeometry.Topology
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualFilledCutBallBoundary
open Poincare4D.CassonDesignRealization.ArbitraryFinite (CompactHandle)

/-! ### Well-posedness: the corrected target tube stays deep inside the parent coface -/

section Bound

open Poincare4D.BingShrinking.Whitehead

/-- The prototype tube's base coordinate is at most `1/2` (the existing proof shows `1/4 + 4 wtr`). -/
theorem norm_tubeChart_le_half {u : Real.Angle} {ζ : ℂ} (hζ : ‖ζ‖ ≤ 2) : ‖(tubeChart (u, ζ)).2‖ ≤ 1 / 2 := by
  have hu : u = ((sOf u : ℝ) : Real.Angle) := (coe_sOf u).symm
  rw [hu]
  have hre : |ζ.re| ≤ 2 := (Complex.abs_re_le_norm ζ).trans hζ
  have him : |ζ.im| ≤ 2 := (Complex.abs_im_le_norm ζ).trans hζ
  rcases sOf_cases u with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [tubeChart_arcI h1 h2]
    show ‖WI (ΘI (sOf u)) + (wtr : ℂ) * frameMap (AI (ΘI (sOf u))) false ζ‖ ≤ 1 / 2
    calc _ ≤ ‖WI (ΘI (sOf u))‖ + ‖(wtr : ℂ) * frameMap (AI (ΘI (sOf u))) false ζ‖ := norm_add_le _ _
      _ ≤ 1 / 4 + wtr * 2 := by
        rw [norm_mul, Complex.norm_real, norm_frameMap, Real.norm_eq_abs, abs_of_pos (by norm_num [wtr])]
        exact add_le_add (norm_WI_le _) (mul_le_mul_of_nonneg_left hζ (by norm_num [wtr]))
      _ ≤ 1 / 2 := by unfold wtr; norm_num
  · rw [tubeChart_hookA h1 h2]
    calc _ ≤ ‖(((1 / 4 + wtr * ζ.re) * Real.sin (φA (sOf u)) : ℝ) : ℂ)‖ + ‖((wtr * ζ.im : ℝ) : ℂ) * Complex.I‖ :=
          norm_add_le _ _
      _ ≤ (1 / 4 + wtr * 2) + wtr * 2 := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num [wtr] : (0 : ℝ) < wtr)]
        have hs := Real.abs_sin_le_one (φA (sOf u))
        have hd : |1 / 4 + wtr * ζ.re| ≤ 1 / 4 + wtr * 2 := by
          rw [abs_le]; unfold wtr; constructor <;> nlinarith [abs_le.1 hre]
        refine add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hs).trans hd)
          (mul_le_mul_of_nonneg_left him (by norm_num [wtr]))
      _ ≤ 1 / 2 := by unfold wtr; norm_num
  · rw [tubeChart_arcIII h1 h2]
    show ‖WIII (ΘIII (sOf u)) + (wtr : ℂ) * frameMap (AIII (ΘIII (sOf u))) true ζ‖ ≤ 1 / 2
    calc _ ≤ ‖WIII (ΘIII (sOf u))‖ + ‖(wtr : ℂ) * frameMap (AIII (ΘIII (sOf u))) true ζ‖ := norm_add_le _ _
      _ ≤ 1 / 4 + wtr * 2 := by
        rw [norm_mul, Complex.norm_real, norm_frameMap, Real.norm_eq_abs, abs_of_pos (by norm_num [wtr]), WIII,
          norm_neg]
        exact add_le_add (norm_WI_le _) (mul_le_mul_of_nonneg_left hζ (by norm_num [wtr]))
      _ ≤ 1 / 2 := by unfold wtr; norm_num
  · rw [tubeChart_hookB h1 h2]
    calc _ ≤ ‖(((1 / 4 + wtr * ζ.re) * Real.sin (φB (sOf u)) : ℝ) : ℂ) * Complex.I‖ + ‖((wtr * ζ.im : ℝ) : ℂ)‖ :=
          _root_.norm_sub_le _ _
      _ ≤ (1 / 4 + wtr * 2) + wtr * 2 := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num [wtr] : (0 : ℝ) < wtr)]
        have hs := Real.abs_sin_le_one (φB (sOf u))
        have hd : |1 / 4 + wtr * ζ.re| ≤ 1 / 4 + wtr * 2 := by
          rw [abs_le]; unfold wtr; constructor <;> nlinarith [abs_le.1 hre]
        refine add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hs).trans hd)
          (mul_le_mul_of_nonneg_left him (by norm_num [wtr]))
      _ ≤ 1 / 2 := by unfold wtr; norm_num

end Bound

/-! ### The corrected target coface -/

variable (s : Bool)

/-- The packet's corrected zero-framed target coface for a constant gauge `(rL, rN)`. -/
def target (rL rN : Bool) (a : Parameters) : CompactHandle 1 :=
  cofaceParam 1 (signedTubeParam₀ (xor s true) (parameterGauge rL rN a))

theorem norm_signedTubeParam₀_snd (b : Bool) (x : Parameters) :
    ‖((signedTubeParam₀ b x).2 : ℂ)‖ =
      ‖(BingShrinking.Whitehead.tubeChart (x.1, (x.1.toCircle : ℂ) ^ 2 * (x.2 : ℂ))).2‖ := by
  unfold signedTubeParam₀
  cases b
  · rfl
  · exact Complex.norm_conj _

/-- **Well-posedness.** The target's base coordinate has norm at most `2`, far inside `outerRadius 1 = 8`. -/
theorem norm_target_base (rL rN : Bool) (a : Parameters) : ‖((target s rL rN a).1 : ℂ)‖ ≤ 2 := by
  let g := parameterGauge rL rN a
  have hz : ‖(g.1.toCircle : ℂ) ^ 2 * (g.2 : ℂ)‖ ≤ 2 := by
    rw [norm_twist]
    exact mem_closedBall_zero_iff.1 g.2.2
  have hy := norm_tubeChart_le_half (u := g.1) hz
  change ‖(FiniteKinkPorts.outerRadius 1 / 2) • ((signedTubeParam₀ (xor s true) g).2 : ℂ)‖ ≤ 2
  rw [norm_smul, norm_signedTubeParam₀_snd, Real.norm_of_nonneg (by norm_num [FiniteKinkPorts.outerRadius])]
  norm_num [FiniteKinkPorts.outerRadius]
  linarith

theorem target_mem_boundary (rL rN : Bool) (a : Parameters) : target s rL rN a ∈ boundarySet 1 :=
  Or.inr (cofaceParam_normal_norm 1 _)

theorem target_ne_parentOuter (rL rN : Bool) (a : Parameters) (b : FiniteKinkPorts.OuterTorus 1) :
    target s rL rN a ≠ (parentOuter b).val := by
  intro h
  have h1 := norm_target_base s rL rN a
  rw [h] at h1
  have h2 : ‖((parentOuter b).val.1 : ℂ)‖ = FiniteKinkPorts.outerRadius 1 := mem_sphere_zero_iff_norm.1 b.1.2
  rw [h2] at h1
  norm_num [FiniteKinkPorts.outerRadius] at h1

theorem continuous_parameterGauge (rL rN : Bool) : Continuous (parameterGauge rL rN) := by
  unfold parameterGauge
  cases rL <;> cases rN <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

theorem injective_parameterGauge (rL rN : Bool) : Function.Injective (parameterGauge rL rN) := by
  intro x y h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun p : Parameters => ((p.2 : ℂ))) h
  unfold parameterGauge at h1 h2
  apply Prod.ext
  · cases rL
    · exact h1
    · exact neg_injective h1
  · apply Subtype.ext
    cases rN
    · exact h2
    · exact (starRingEnd ℂ).injective h2

theorem mem_tubeChart_source_twist (x : Parameters) :
    (x.1, (x.1.toCircle : ℂ) ^ 2 * (x.2 : ℂ)) ∈ BingShrinking.Whitehead.tubeChart.source := by
  apply BingShrinking.Whitehead.mem_tubeChart_source
  change ‖(x.1.toCircle : ℂ) ^ 2 * (x.2 : ℂ)‖ < BingShrinking.Whitehead.wtR
  rw [norm_twist]
  have := mem_closedBall_zero_iff.1 x.2.2
  unfold BingShrinking.Whitehead.wtR
  linarith

theorem continuous_toCircle_coe : Continuous (fun θ : Real.Angle => ((θ.toCircle : Circle) : ℂ)) := by
  have h : (fun θ : Real.Angle => ((θ.toCircle : Circle) : ℂ)) =
      fun θ => (Real.Angle.cos θ : ℂ) + (Real.Angle.sin θ : ℂ) * Complex.I := by
    funext θ
    exact Real.Angle.coe_toCircle θ
  rw [h]
  exact (Complex.continuous_ofReal.comp Real.Angle.continuous_cos).add
    ((Complex.continuous_ofReal.comp Real.Angle.continuous_sin).mul continuous_const)

theorem continuous_signedTubeParam₀ (b : Bool) : Continuous (signedTubeParam₀ b) := by
  have hin : Continuous (fun x : Parameters => (x.1, (x.1.toCircle : ℂ) ^ 2 * (x.2 : ℂ))) :=
    continuous_fst.prodMk (((continuous_toCircle_coe.comp continuous_fst).pow 2).mul
      (continuous_subtype_val.comp continuous_snd))
  have hy : Continuous (fun x : Parameters =>
      BingShrinking.Whitehead.tubeChart (x.1, (x.1.toCircle : ℂ) ^ 2 * (x.2 : ℂ))) :=
    BingShrinking.Whitehead.tubeChart.continuousOn.comp_continuous hin mem_tubeChart_source_twist
  unfold signedTubeParam₀
  apply Continuous.prodMk (continuous_fst.comp hy)
  apply Continuous.subtype_mk
  cases b
  · exact continuous_snd.comp hy
  · exact Complex.continuous_conj.comp (continuous_snd.comp hy)

theorem injective_signedTubeParam₀ (b : Bool) : Function.Injective (signedTubeParam₀ b) := by
  intro x y h
  have hy : BingShrinking.Whitehead.tubeChart (x.1, (x.1.toCircle : ℂ) ^ 2 * (x.2 : ℂ)) =
      BingShrinking.Whitehead.tubeChart (y.1, (y.1.toCircle : ℂ) ^ 2 * (y.2 : ℂ)) := by
    have h1 := congrArg Prod.fst h
    change (BingShrinking.Whitehead.tubeChart (x.1, (x.1.toCircle : ℂ) ^ 2 * (x.2 : ℂ))).1 =
        (BingShrinking.Whitehead.tubeChart (y.1, (y.1.toCircle : ℂ) ^ 2 * (y.2 : ℂ))).1 at h1
    have h2' := congrArg (fun p : Parameters => ((p.2 : ℂ))) h
    have h2 : (if b then (starRingEnd ℂ) (BingShrinking.Whitehead.tubeChart
          (x.1, (x.1.toCircle : ℂ) ^ 2 * (x.2 : ℂ))).2 else (BingShrinking.Whitehead.tubeChart
          (x.1, (x.1.toCircle : ℂ) ^ 2 * (x.2 : ℂ))).2) =
        (if b then (starRingEnd ℂ) (BingShrinking.Whitehead.tubeChart
          (y.1, (y.1.toCircle : ℂ) ^ 2 * (y.2 : ℂ))).2 else (BingShrinking.Whitehead.tubeChart
          (y.1, (y.1.toCircle : ℂ) ^ 2 * (y.2 : ℂ))).2) := h2'
    apply Prod.ext h1
    cases b
    · exact h2
    · exact (starRingEnd ℂ).injective h2
  have he := BingShrinking.Whitehead.tubeChart.injOn (mem_tubeChart_source_twist x)
    (mem_tubeChart_source_twist y) hy
  obtain ⟨h1, h2⟩ := Prod.mk_inj.mp he
  rw [h1] at h2
  have hne : (y.1.toCircle : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Circle.coe_ne_zero _)
  exact Prod.ext h1 (Subtype.ext (mul_left_cancel₀ hne h2))

theorem continuous_target (rL rN : Bool) : Continuous (target s rL rN) :=
  (continuous_cofaceParam 1).comp ((continuous_signedTubeParam₀ _).comp (continuous_parameterGauge rL rN))

theorem injective_target (rL rN : Bool) : Function.Injective (target s rL rN) :=
  (cofaceParam_injective 1).comp ((injective_signedTubeParam₀ _).comp (injective_parameterGauge rL rN))

theorem isClosedEmbedding_target (rL rN : Bool) : IsClosedEmbedding (target s rL rN) :=
  (continuous_target s rL rN).isClosedEmbedding (injective_target s rL rN)

/-! ### The source pieces on the fixed actual filled boundary -/

/-- The original attaching radius. -/
abbrev rad : ℝ := FiniteSingleCancellation.tubeRadius (sgn s)

abbrev RFs := SingleKinkCancellation.RestrictedFilled s (FiniteSingleCancellation.tubeRadius_le (sgn s))

instance : T2Space (RFs s) :=
  (SingleKinkCancellation.cancellation s (FiniteSingleCancellation.tubeRadius_pos (sgn s))
    (FiniteSingleCancellation.tubeRadius_le (sgn s))).isEmbedding.t2Space

/-- The whole actual child coface on the fixed boundary. -/
def sourceCoface (a : Parameters) : actualBoundary s := ⟨_, filledToSingle_coface_mem s a⟩

/-- The whole actual parent attaching torus on the fixed boundary. -/
def sourceOuter (a : FiniteKinkPorts.OuterTorus 1) : actualBoundary s := ⟨_, filledToSingle_outerIn_mem s a⟩

theorem zeroHomeomorph_capCoordinates_fst (x : CompactHandle 0) :
    ((FiniteKinkPlumbing.zeroHomeomorph FiniteSingleCancellation.zeroSign
      (CassonDesignRealization.ArbitraryTree.capCoordinates 0 x)).1 : ℂ) = (x.1 : ℂ) := by
  have h := congrArg (fun y : CompactHandle 0 => ((y.1 : closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius 0)) : ℂ))
    ((CassonDesignRealization.ArbitraryFinite.zeroParentCoordinates Fin.elim0).apply_symm_apply
      (CassonMarkedFamily.Arbitrary.baseRescale 0 x))
  have hb : ((CassonMarkedFamily.Arbitrary.baseRescale 0 x).1 : ℂ) =
      (FiniteKinkPorts.outerRadius 0 / FiniteKinkPorts.outerRadius 0) • (x.1 : ℂ) := rfl
  rw [hb, div_self (FiniteKinkPorts.outerRadius_pos 0).ne', one_smul] at h
  exact h

theorem zeroHomeomorph_capCoordinates_snd (x : CompactHandle 0) :
    ((FiniteKinkPlumbing.zeroHomeomorph FiniteSingleCancellation.zeroSign
      (CassonDesignRealization.ArbitraryTree.capCoordinates 0 x)).2 : ℂ) = (x.2 : ℂ) :=
  congrArg (fun y : CompactHandle 0 => ((y.2 : closedBall (0 : ℂ) GlobalSelfPlumbing.normalRadius) : ℂ))
    ((CassonDesignRealization.ArbitraryFinite.zeroParentCoordinates Fin.elim0).apply_symm_apply
      (CassonMarkedFamily.Arbitrary.baseRescale 0 x))

theorem coface_cell_mem_disk (a : Parameters) : (1 / 2 : ℝ) • (a.2 : ℂ) ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have := mem_closedBall_zero_iff.1 a.2.2
  linarith

theorem coface_cell_mem_normal (a : Parameters) : (rad s) • (a.1.toCircle : ℂ) ∈ closedBall (0 : ℂ) (rad s) := by
  rw [mem_closedBall_zero_iff, norm_smul, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (FiniteSingleCancellation.tubeRadius_pos (sgn s)).le]

/-- **The whole coface in actual cell coordinates**: `(a.2 / 2, r · a.1.toCircle)`. -/
theorem sourceCoface_val (a : Parameters) :
    (sourceCoface s a : RFs s) = adjunctionCell (ReferenceCancellation.attachingInclusion (rad s))
      (SingleKinkCancellation.restrictedTube s (FiniteSingleCancellation.tubeRadius_le (sgn s)))
      (⟨(1 / 2 : ℝ) • (a.2 : ℂ), coface_cell_mem_disk a⟩, ⟨(rad s) • (a.1.toCircle : ℂ), coface_cell_mem_normal s a⟩) := by
  change adjunctionCell _ _ (FiniteSingleCancellation.childrenCoordinates (FiniteSingleCancellation.tubeRadius_pos (sgn s))
      ⟨0, CassonDesignRealization.ArbitraryTree.capCoordinates 0 (cofaceParam 0 a)⟩) = _
  congr 1
  apply Prod.ext
  · apply Subtype.ext
    change (1 / 4 : ℝ) • ((FiniteKinkPlumbing.zeroHomeomorph FiniteSingleCancellation.zeroSign
      (CassonDesignRealization.ArbitraryTree.capCoordinates 0 (cofaceParam 0 a))).1 : ℂ) = _
    rw [zeroHomeomorph_capCoordinates_fst]
    change (1 / 4 : ℝ) • ((FiniteKinkPorts.outerRadius 0 / 2) • (a.2 : ℂ)) = _
    rw [smul_smul]
    norm_num [FiniteKinkPorts.outerRadius]
  · apply Subtype.ext
    change (rad s / GlobalSelfPlumbing.normalRadius) • ((FiniteKinkPlumbing.zeroHomeomorph FiniteSingleCancellation.zeroSign
      (CassonDesignRealization.ArbitraryTree.capCoordinates 0 (cofaceParam 0 a))).2 : ℂ) = _
    rw [zeroHomeomorph_capCoordinates_snd]
    change (rad s / GlobalSelfPlumbing.normalRadius) • (GlobalSelfPlumbing.normalRadius • (a.1.toCircle : ℂ)) = _
    rw [smul_smul, div_mul_cancel₀ _ (by norm_num [GlobalSelfPlumbing.normalRadius])]

/-- A unit complex number as a circle point. -/
def circleOf (z : ℂ) (hz : ‖z‖ = 1) : Circle := ⟨z, mem_sphere_zero_iff_norm.2 hz⟩

theorem norm_half_of_edge {a : Parameters} (ha : ‖(a.2 : ℂ)‖ = 2) : ‖(1 / 2 : ℝ) • (a.2 : ℂ)‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num), ha]
  norm_num

theorem coface_tube_mem (a : Parameters) :
    (rad s) • (a.1.toCircle : ℂ) ∈ closedBall (0 : ℂ) (ExplicitPeriodicTube.radius s) :=
  closedBall_subset_closedBall (FiniteSingleCancellation.tubeRadius_le (sgn s)) (coface_cell_mem_normal s a)

/-- **Corner seam.** On the parameter edge `‖a.2‖ = 2` the coface point IS the folded actual tube point at normal
parameter `r · a.1.toCircle`, at the phase `3/4 + t` read by `phaseCoordinate` from `a.2 / 2`. -/
theorem sourceCoface_corner (a : Parameters) (ha : ‖(a.2 : ℂ)‖ = 2) :
    ∃ t : I, FiniteOuterTorusTwist.phaseCoordinate ((((3/4 + (t : ℝ)) : ℝ) : loopCircle)) =
        circleOf ((1 / 2 : ℝ) • (a.2 : ℂ)) (norm_half_of_edge ha) ∧
      (sourceCoface s a : RFs s) = lowerPoint s (FiniteSingleCancellation.tubeRadius_le (sgn s))
        (CutParentBall.ballTube s (t, ⟨(rad s) • (a.1.toCircle : ℂ), coface_tube_mem s a⟩)) := by
  let θ := FiniteOuterTorusTwist.phaseCoordinate.symm (circleOf ((1 / 2 : ℝ) • (a.2 : ℂ)) (norm_half_of_edge ha))
  obtain ⟨t, ht⟩ := exists_phase θ
  refine ⟨t, by rw [ht, Homeomorph.apply_symm_apply], ?_⟩
  rw [sourceCoface_val, lowerPoint_ballTube s (FiniteSingleCancellation.tubeRadius_le (sgn s)) t _
    (mem_closedBall_zero_iff.1 (coface_cell_mem_normal s a)), ht]
  congr 1
  apply Prod.ext
  · apply Subtype.ext
    change (1 / 2 : ℝ) • (a.2 : ℂ) = ((FiniteOuterTorusTwist.phaseCoordinate θ : Circle) : ℂ)
    rw [Homeomorph.apply_symm_apply]
    rfl
  · rfl

/-- **The whole parent torus in cut-ball coordinates.** -/
theorem sourceOuter_val (a : FiniteKinkPorts.OuterTorus 1) :
    (sourceOuter s a : RFs s) = lowerPoint s (FiniteSingleCancellation.tubeRadius_le (sgn s))
      ⟨ActualCofaceCutBall.ballPoint s
          (ActualCofaceCutBall.sideOf ((FiniteSingleCancellation.outerCoordinates
            (FiniteCorrectedOuterMark.markingTwist (sgn s) a)).1 : ℂ))
          ((FiniteSingleCancellation.outerCoordinates (FiniteCorrectedOuterMark.markingTwist (sgn s) a)).1 : ℂ)
          ((FiniteSingleCancellation.outerCoordinates (FiniteCorrectedOuterMark.markingTwist (sgn s) a)).2 : ℂ),
        ActualCofaceCutBall.ballPoint_mem s _ (mem_sphere_zero_iff_norm.1
          (FiniteSingleCancellation.outerCoordinates (FiniteCorrectedOuterMark.markingTwist (sgn s) a)).1.2)⟩ := by
  change adjunctionLower _ (CoreFramedTubeBridge.SingleKink.homeomorph (sgn s)
    (FiniteCorrectedOuterMark.correctedMark (sgn s) a)) = adjunctionLower _ (CutParentBall.ballFold s _)
  rw [ActualCofaceCutBall.ballFold_actualCorrected (sgn s) a]

theorem sourceOuter_q (a : FiniteKinkPorts.OuterTorus 1) :
    ((FiniteSingleCancellation.outerCoordinates (FiniteCorrectedOuterMark.markingTwist (sgn s) a)).1 : ℂ) =
      (3 / 8 : ℝ) • (a.1 : ℂ) := by
  rw [FiniteSingleCancellation.outerCoordinates_base, FiniteCorrectedOuterMark.markingTwist_base]

theorem sourceOuter_v (a : FiniteKinkPorts.OuterTorus 1) :
    ((FiniteSingleCancellation.outerCoordinates (FiniteCorrectedOuterMark.markingTwist (sgn s) a)).2 : ℂ) =
      ((FiniteOuterTorusTwist.phaseCoordinate (FiniteOuterCoordinates.circleCoordinate 1 a.1)) ^
        (FiniteCorrectedOuterMark.correction (sgn s)) : Circle) * (a.2 : ℂ) :=
  FiniteCorrectedOuterMark.markingTwist_normal (sgn s) a

/-- On the parent torus's normal boundary the cut-ball point lies on the roof's normal boundary. -/
theorem norm_sourceOuter_v (a : FiniteKinkPorts.OuterTorus 1) :
    ‖((FiniteSingleCancellation.outerCoordinates (FiniteCorrectedOuterMark.markingTwist (sgn s) a)).2 : ℂ)‖ =
      ‖(a.2 : ℂ)‖ :=
  FiniteCorrectedOuterMark.markingTwist_norm (sgn s) a

theorem sourceOuter_ne_sourceCoface (a : FiniteKinkPorts.OuterTorus 1) (b : Parameters) :
    sourceOuter s a ≠ sourceCoface s b := by
  intro h
  have h1 : FiniteSingleCancellation.filledToSingle (sgn s)
        (CassonDesignRealization.ArbitraryFinite.outerIn (sgn s) a) =
      FiniteSingleCancellation.filledToSingle (sgn s) (childPoint (sgn s) 0 (cofaceParam 0 b)) :=
    congrArg Subtype.val h
  have h2 := (FiniteSingleCancellation.filledToSingle (sgn s)).injective h1
  have h3 := congrArg (CassonDesignRealization.ArbitraryFinite.finitePair (sgn s)) h2
  rw [CassonDesignRealization.ArbitraryFinite.finitePair_outer] at h3
  exact (coface_boundary_checkpoint s b).2 ⟨a, h3⟩

/-! ### The forced part of ψ -/

def forcedSource : FiniteKinkPorts.OuterTorus 1 ⊕ Parameters → actualBoundary s :=
  Sum.elim (sourceOuter s) (sourceCoface s)

def forcedTarget (rL rN : Bool) : FiniteKinkPorts.OuterTorus 1 ⊕ Parameters → BoundarySphere 1 :=
  Sum.elim parentOuter (fun a => ⟨target s rL rN a, target_mem_boundary s rL rN a⟩)

theorem injective_sourceOuter : Function.Injective (sourceOuter s) := by
  intro a b h
  have h1 := (FiniteSingleCancellation.filledToSingle (sgn s)).injective (congrArg Subtype.val h)
  have h2 := congrArg (CassonDesignRealization.ArbitraryFinite.finitePair (sgn s)) h1
  rw [CassonDesignRealization.ArbitraryFinite.finitePair_outer,
    CassonDesignRealization.ArbitraryFinite.finitePair_outer] at h2
  have e1 := congrArg (fun p : CompactHandle 1 => ((p.1 : ℂ))) h2
  have e2 := congrArg (fun p : CompactHandle 1 => p.2) h2
  exact Prod.ext (Subtype.ext e1) e2

theorem injective_sourceCoface : Function.Injective (sourceCoface s) := by
  intro a b h
  have h1 := (FiniteSingleCancellation.filledToSingle (sgn s)).injective (congrArg Subtype.val h)
  exact cofaceParam_injective 0 ((isEmbedding_childPoint (sgn s) 0).injective h1)

theorem continuous_sourceOuter : Continuous (sourceOuter s) := by
  apply Continuous.subtype_mk
  exact (FiniteSingleCancellation.filledToSingle (sgn s)).continuous.comp
    ((CoreFramedTubeBridge.isClosedEmbedding_parentInclusion (sgn s) (fun _ => 0) (fun _ => Fin.elim0)).continuous.comp
      (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark (sgn s)).continuous)

theorem continuous_sourceCoface : Continuous (sourceCoface s) := by
  apply Continuous.subtype_mk
  exact (FiniteSingleCancellation.filledToSingle (sgn s)).continuous.comp
    ((isEmbedding_childPoint (sgn s) 0).continuous.comp (continuous_cofaceParam 0))

theorem isClosedEmbedding_forcedSource : IsClosedEmbedding (forcedSource s) := by
  refine (continuous_sumElim.2 ⟨continuous_sourceOuter s, continuous_sourceCoface s⟩).isClosedEmbedding ?_
  rintro (a | a) (b | b) h
  · exact congrArg Sum.inl (injective_sourceOuter s h)
  · exact (sourceOuter_ne_sourceCoface s a b h).elim
  · exact (sourceOuter_ne_sourceCoface s b a h.symm).elim
  · exact congrArg Sum.inr (injective_sourceCoface s h)

theorem isClosedEmbedding_forcedTarget (rL rN : Bool) : IsClosedEmbedding (forcedTarget s rL rN) := by
  have hP : Continuous (parentOuter) := by
    unfold parentOuter
    apply Continuous.subtype_mk
    exact ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd
  have hT : Continuous (fun a => (⟨target s rL rN a, target_mem_boundary s rL rN a⟩ : BoundarySphere 1)) :=
    (continuous_target s rL rN).subtype_mk _
  refine (continuous_sumElim.2 ⟨hP, hT⟩).isClosedEmbedding ?_
  rintro (a | a) (b | b) h
  · have e := congrArg Subtype.val h
    have e1 := congrArg (fun p : CompactHandle 1 => ((p.1 : ℂ))) e
    have e2 := congrArg (fun p : CompactHandle 1 => p.2) e
    exact congrArg Sum.inl (Prod.ext (Subtype.ext e1) e2)
  · exact (target_ne_parentOuter s rL rN b a (congrArg Subtype.val h).symm).elim
  · exact (target_ne_parentOuter s rL rN a b (congrArg Subtype.val h)).elim
  · exact congrArg Sum.inr (injective_target s rL rN (congrArg Subtype.val h))

/-- **The forced part of ψ**: the whole parent torus and the whole coface, for any gauge. -/
def forcedHomeomorph (rL rN : Bool) : range (forcedSource s) ≃ₜ range (forcedTarget s rL rN) :=
  (isClosedEmbedding_forcedSource s).isEmbedding.toHomeomorph.symm.trans
    (isClosedEmbedding_forcedTarget s rL rN).isEmbedding.toHomeomorph

theorem forced_apply (rL rN : Bool) (x : FiniteKinkPorts.OuterTorus 1 ⊕ Parameters) :
    (forcedHomeomorph s rL rN ⟨forcedSource s x, x, rfl⟩ : BoundarySphere 1) = forcedTarget s rL rN x := by
  have h : (isClosedEmbedding_forcedSource s).isEmbedding.toHomeomorph.symm ⟨forcedSource s x, x, rfl⟩ = x := by
    rw [Homeomorph.symm_apply_eq]
    rfl
  change ((isClosedEmbedding_forcedTarget s rL rN).isEmbedding.toHomeomorph
    ((isClosedEmbedding_forcedSource s).isEmbedding.toHomeomorph.symm ⟨forcedSource s x, x, rfl⟩) :
      BoundarySphere 1) = _
  rw [h]
  rfl

/-- ψ's required parent-torus equation on the forced piece. -/
theorem forced_outer (rL rN : Bool) (a : FiniteKinkPorts.OuterTorus 1) :
    (forcedHomeomorph s rL rN ⟨sourceOuter s a, Sum.inl a, rfl⟩ : BoundarySphere 1) = parentOuter a :=
  forced_apply s rL rN (Sum.inl a)

/-- ψ's required coface equation on the forced piece. -/
theorem forced_coface (rL rN : Bool) (a : Parameters) :
    ((forcedHomeomorph s rL rN ⟨sourceCoface s a, Sum.inr a, rfl⟩ : BoundarySphere 1) : CompactHandle 1) =
      target s rL rN a :=
  congrArg Subtype.val (forced_apply s rL rN (Sum.inr a))

end Poincare4D.ActualBoundaryPsi

#print axioms Poincare4D.ActualBoundaryPsi.norm_tubeChart_le_half
#print axioms Poincare4D.ActualBoundaryPsi.norm_target_base
#print axioms Poincare4D.ActualBoundaryPsi.target_ne_parentOuter
#print axioms Poincare4D.ActualBoundaryPsi.isClosedEmbedding_target
#print axioms Poincare4D.ActualBoundaryPsi.sourceCoface_val
#print axioms Poincare4D.ActualBoundaryPsi.sourceCoface_corner
#print axioms Poincare4D.ActualBoundaryPsi.sourceOuter_val
#print axioms Poincare4D.ActualBoundaryPsi.sourceOuter_ne_sourceCoface
#print axioms Poincare4D.ActualBoundaryPsi.forced_outer
#print axioms Poincare4D.ActualBoundaryPsi.forced_coface
