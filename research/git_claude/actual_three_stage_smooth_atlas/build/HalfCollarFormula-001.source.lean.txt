import HalfCollarAlgebra

/-!
# CL-ACTUAL-LOCAL-ARC-HALF-COLLAR: the original attaching map over the local arc

`localArcFormula`: for `τ ∈ [0, 1/2]` and EVERY normal `n` of the closed disk,

```
explicitAttachMap sign count k (circleCoordinate.symm τ, n)
  = localInclusion sign k (closedPlumbingHomeomorph.symm (collarReal (sign k) ((τ, (δ/normalRadius)·n), 0))).
```

The proof follows the original construction, as `SeamFormula` does for the outside arc.
1. `explicitAttachMap = tube ∘ torusCoordinates`.
2. `tube = actualMap ∘ coordinateLift`.
3. `ExplicitProtectedTube.tube_apply` gives the periodic family. On `τ ≤ 1/2`, `Path.trans` gives the local family
   at time `2τ` (`periodicFamily_local`). Its value is the original patch point of
   `polarMap (localCoordinates (longitudinal (2τ), Re ζ, Im ζ))`, with the original sigma bound
   `sigma_mem_of_between`.
4. Injectivity of `oldMap` and `oldMap_local` identify the lift with the cell point. `actualMap_local` then gives the
   ORIGINAL `localInclusion` in the finite block.
5. `collarReal_zero` identifies that realization with the regularized collar at depth zero.

This is the full-normal formula; the zero-normal core `coreCircle_first_half` alone would not suffice.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageSmoothAtlas

open Set Metric Function Topology unitInterval
open DifferentialGeometry.Topology (loopCircle adjunctionLower adjunctionCell)
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)

theorem localArcParam_mem {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (1 / 2)) : 2 * τ ∈ unitInterval :=
  ⟨by linarith [hτ.1], by linarith [hτ.2]⟩

/-- On the local arc the original periodic family is the local family at time `2τ`. -/
theorem periodicFamily_local (negative : Bool) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (1 / 2))
    (q : BoundaryPeriodicFamily.Transverse) :
    BoundaryPeriodicFamily.periodicFamily negative ((τ : loopCircle), q) =
      BoundaryPeriodicFamily.localFamily negative (⟨2 * τ, localArcParam_mem hτ⟩, q) := by
  have hτI : τ ∈ unitInterval := ⟨hτ.1, by linarith [hτ.2]⟩
  have := BoundaryPeriodicFamily.periodicFamily_interval negative ⟨τ, hτI⟩ q
  simp only at this
  rw [this]
  unfold ParametricCirclePasting.closedPath
  rw [Path.trans_apply]
  split_ifs with h
  · rfl
  · exact absurd hτ.2 h

/-- **The original local-arc formula over the WHOLE normal disk.** -/
theorem localArcFormula {n : ℕ} (sign : Fin n → Bool) (count : Fin n → ℕ) (k : Fin n) (τ : ℝ)
    (hτ : τ ∈ Icc (0 : ℝ) (1 / 2)) (nn : closedBall (0 : ℂ) normalRadius) :
    ∃ h : collarReal (sign k) ((τ, (ExplicitFiniteGeneratorTubes.radius sign k / normalRadius) • (nn : ℂ)), 0) ∈
        KinkyPlumbing.closedCrossSet normalRadius portRadius,
      CoreFramedTubeBridge.explicitAttachMap sign count k
          ((FiniteOuterCoordinates.circleCoordinate (count k)).symm (τ : loopCircle), nn) =
        FiniteKinkPlumbing.localInclusion sign k
          ((KinkyPlumbing.closedPlumbingHomeomorph (sign k) (by norm_num : normalRadius ≤ portRadius)).symm ⟨_, h⟩) := by
  have hδ := ExplicitFiniteGeneratorTubes.radius_pos sign k
  set δ := ExplicitFiniteGeneratorTubes.radius sign k with hδdef
  set z := (FiniteOuterCoordinates.circleCoordinate (count k)).symm (τ : loopCircle) with hz
  let w : closedBall (0 : Plane) δ := BoundaryTubeMarking.diskScale normalRadius δ (by norm_num) hδ nn
  have hattach : CoreFramedTubeBridge.explicitAttachMap sign count k (z, nn) =
      ExplicitFiniteGeneratorTubes.tube sign k ((τ : loopCircle), w) := by
    change ExplicitFiniteGeneratorTubes.tube sign k (FiniteOuterCoordinates.torusCoordinates (count k) δ hδ (z, nn)) = _
    congr 1
    refine Prod.ext ?_ rfl
    change FiniteOuterCoordinates.circleCoordinate (count k) z = _
    rw [hz, Homeomorph.apply_symm_apply]
  set q : BoundaryPeriodicFamily.Transverse :=
    (⟨(ExplicitFiniteGeneratorTubes.diskInclusion sign k w : Plane).re,
      ExplicitPeriodicTube.re_mem_width (ExplicitProtectedTube.radius_lt_width (sign k))
        (ExplicitFiniteGeneratorTubes.diskInclusion sign k w)⟩,
      (ExplicitFiniteGeneratorTubes.diskInclusion sign k w : Plane).im) with hq
  set t : unitInterval := ⟨2 * τ, localArcParam_mem hτ⟩ with ht
  -- the original sigma bound, hence the physical boundary point
  have hσ : (BoundaryPeriodicLocal.localCoordinates (sign k)
      (BoundaryPeriodicLocal.longitudinal (sign k) t, (BoundaryPeriodicFamily.localTransverse q).1,
        (BoundaryPeriodicFamily.localTransverse q).2)).1 ∈ Icc (-BoundaryPeriodicLocal.gap) BoundaryPeriodicLocal.gap :=
    BoundaryPeriodicLocal.sigma_mem_of_between (sign k) _ _ _ (BoundaryPeriodicLocal.longitudinal_mem (sign k) t)
      (abs_lt.mpr (BoundaryPeriodicFamily.localTransverse q).1.2)
  set P : GlobalSelfPlumbing.LocalPatch (sign k) :=
    (KinkyPlumbing.closedPlumbingHomeomorph (sign k) (by norm_num : normalRadius ≤ portRadius)).symm
      ⟨BoundaryPeriodicLocal.polarMap (BoundaryPeriodicLocal.localCoordinates (sign k)
        (BoundaryPeriodicLocal.longitudinal (sign k) t, (BoundaryPeriodicFamily.localTransverse q).1,
          (BoundaryPeriodicFamily.localTransverse q).2)), (BoundaryPeriodicLocal.polarMap_mem _ hσ).1⟩ with hP
  have hsingle : (ExplicitProtectedTube.tube (sign k) ((τ : loopCircle), ExplicitFiniteGeneratorTubes.diskInclusion sign k w) :
      GlobalSelfPlumbing.Space (sign k)) = GlobalSelfPlumbing.localInclusion (sign k) P := by
    rw [ExplicitProtectedTube.tube_apply, periodicFamily_local (sign k) hτ]
    rfl
  have hold : FiniteKinkGeneratorTubes.oldMap sign
      (adjunctionCell (FiniteKinkPlumbing.localPorts sign) FiniteKinkGeneratorTubes.commonPort ⟨k, P⟩) =
      ExplicitFiniteGeneratorTubes.oldTube sign k ((τ : loopCircle), w) := by
    rw [FiniteKinkGeneratorTubes.oldMap_local]
    change (⟨k, GlobalSelfPlumbing.localInclusion (sign k) P⟩ : Σ j, GlobalSelfPlumbing.Space (sign j)) = ⟨k, _⟩
    rw [← hsingle]
  have hlift : ExplicitFiniteGeneratorTubes.coordinateLift sign k ((τ : loopCircle), w) =
      adjunctionCell (FiniteKinkPlumbing.localPorts sign) FiniteKinkGeneratorTubes.commonPort ⟨k, P⟩ :=
    (FiniteKinkGeneratorTubes.isOpenEmbedding_oldMap sign).injective
      ((ExplicitFiniteGeneratorTubes.coordinateLift_spec sign k _).trans hold.symm)
  -- the regularized collar at depth zero is the same realization point
  have hreal : collarReal (sign k) ((τ, (δ / normalRadius) • (nn : ℂ)), 0) =
      BoundaryPeriodicLocal.polarMap (BoundaryPeriodicLocal.localCoordinates (sign k)
        (BoundaryPeriodicLocal.longitudinal (sign k) t, (BoundaryPeriodicFamily.localTransverse q).1,
          (BoundaryPeriodicFamily.localTransverse q).2)) := by
    rw [collarReal_zero]
    congr 3
  refine ⟨hreal ▸ (BoundaryPeriodicLocal.polarMap_mem _ hσ).1, ?_⟩
  rw [hattach]
  change FiniteKinkGeneratorTubes.actualMap sign (ExplicitFiniteGeneratorTubes.coordinateLift sign k _) = _
  rw [hlift, FiniteKinkGeneratorTubes.actualMap_local]
  congr 1
  rw [hP]
  congr 1
  exact Subtype.ext hreal.symm

end Poincare4D.ThreeStageSmoothAtlas
