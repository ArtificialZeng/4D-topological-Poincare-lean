import SeamJacobian

/-!
# Corrected seam, leaf: the exact original attaching map over the outside arc

`outsideArcFormula_holds : outsideArcFormulaTarget`.

The proof follows the original construction step by step, with nothing replaced.
1. `explicitAttachMap = tube ∘ torusCoordinates`. Here `torusCoordinates (z(τ), n) = (τ, (δ/normalRadius)·n)`.
2. `ExplicitFiniteGeneratorTubes.tube = actualMap ∘ coordinateLift`. By `coordinateLift_spec`, the lift is the
   unique common-space point whose `oldMap` image is the single-kink protected tube point.
3. The single-kink point comes from `ExplicitProtectedTube.tube_apply`. It is the `periodicFamily` at `τ`,
   which on `τ ∈ [1/2, 1]` is the reversed outside family `outsideFamily (2 − 2τ)` (`periodicFamily_outside`).
   At `τ = 1/2` this uses the original face law `faces_one`.
4. Its base lies in the generator corridor (`gamma_mem_corridor`). So the lift is the corridor lower point
   `⟨k, pc⟩`, by injectivity of `oldMap` and `oldMap_outside`.
5. `actualMap_outside` gives the translated outside point. Its coordinates are exactly
   `parentCoord sign k (τ, (δ/normalRadius)·n)`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageSmoothAtlas

open Set Metric Function Topology unitInterval
open DifferentialGeometry.Topology (loopCircle adjunctionLower adjunctionCell)
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open BoundaryPeriodicOutside (gamma)

/-- The single-kink outside point of the actual tube at arc parameter `τ` and transverse `ζ`. -/
theorem transverse_mem {n : ℕ} (sign : Fin n → Bool) (k : Fin n) {ζ : ℂ}
    (hζ : ‖ζ‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k) : |ζ.re| ≤ 1 / 16 :=
  (Complex.abs_re_le_norm ζ).trans (hζ.trans (seamRadius_lt n sign k).le)

theorem outsideArcFormula_holds : outsideArcFormulaTarget := by
  intro n sign count k τ hτ nn
  have hδ := ExplicitFiniteGeneratorTubes.radius_pos sign k
  set δ := ExplicitFiniteGeneratorTubes.radius sign k with hδdef
  set z := (FiniteOuterCoordinates.circleCoordinate (count k)).symm (τ : loopCircle) with hz
  -- the transverse point of the solid torus
  let w : closedBall (0 : Plane) δ := BoundaryTubeMarking.diskScale normalRadius δ (by norm_num) hδ nn
  have hw : (w : Plane) = (δ / normalRadius) • (nn : Plane) := BoundaryTubeMarking.diskScale_coe _ _ _ _ nn
  have hattach : CoreFramedTubeBridge.explicitAttachMap sign count k (z, nn) =
      ExplicitFiniteGeneratorTubes.tube sign k ((τ : loopCircle), w) := by
    change ExplicitFiniteGeneratorTubes.tube sign k (FiniteOuterCoordinates.torusCoordinates (count k) δ hδ (z, nn)) = _
    congr 1
    refine Prod.ext ?_ rfl
    change FiniteOuterCoordinates.circleCoordinate (count k) z = _
    rw [hz, Homeomorph.apply_symm_apply]
  -- the single-kink tube value is the reversed outside family
  set q : BoundaryPeriodicFamily.Transverse :=
    (⟨(ExplicitFiniteGeneratorTubes.diskInclusion sign k w : Plane).re,
      ExplicitPeriodicTube.re_mem_width (ExplicitProtectedTube.radius_lt_width (sign k))
        (ExplicitFiniteGeneratorTubes.diskInclusion sign k w)⟩,
      (ExplicitFiniteGeneratorTubes.diskInclusion sign k w : Plane).im) with hq
  set t : unitInterval := ⟨2 - 2 * τ, arcParam_mem hτ⟩ with ht
  have hsingle : (ExplicitProtectedTube.tube (sign k) ((τ : loopCircle), ExplicitFiniteGeneratorTubes.diskInclusion sign k w) :
      GlobalSelfPlumbing.Space (sign k)) =
      GlobalSelfPlumbing.outsideInclusion (sign k) (BoundaryPeriodicFamily.outsidePoint (sign k) t q) := by
    rw [ExplicitProtectedTube.tube_apply, periodicFamily_outside (sign k) hτ]
    rfl
  -- corridor point
  have hcorr : ((BoundaryPeriodicFamily.outsidePoint (sign k) t q).1 : Plane) ∈ TwoKinkGeneratorTubes.corridor := by
    change gamma (t : ℝ) (q.1 : ℝ) ∈ _
    apply gamma_mem_corridor t.2
    change |(w : Plane).re| ≤ 1 / 16
    exact transverse_mem sign k (mem_closedBall_zero_iff.mp w.2)
  let pc : TwoKinkGeneratorTubes.CorridorOutside :=
    (⟨(BoundaryPeriodicFamily.outsidePoint (sign k) t q).1, hcorr⟩,
      (BoundaryPeriodicFamily.outsidePoint (sign k) t q).2)
  have hold : FiniteKinkGeneratorTubes.oldMap sign
      (adjunctionLower (i := FiniteKinkPlumbing.localPorts sign) FiniteKinkGeneratorTubes.commonPort ⟨k, pc⟩) =
      ExplicitFiniteGeneratorTubes.oldTube sign k ((τ : loopCircle), w) := by
    rw [FiniteKinkGeneratorTubes.oldMap_outside]
    change (⟨k, GlobalSelfPlumbing.outsideInclusion (sign k) (BoundaryPeriodicFamily.outsidePoint (sign k) t q)⟩ :
      Σ j, GlobalSelfPlumbing.Space (sign j)) = ⟨k, _⟩
    rw [← hsingle]
  have hlift : ExplicitFiniteGeneratorTubes.coordinateLift sign k ((τ : loopCircle), w) =
      adjunctionLower (i := FiniteKinkPlumbing.localPorts sign) FiniteKinkGeneratorTubes.commonPort ⟨k, pc⟩ :=
    (FiniteKinkGeneratorTubes.isOpenEmbedding_oldMap sign).injective
      ((ExplicitFiniteGeneratorTubes.coordinateLift_spec sign k _).trans hold.symm)
  refine ⟨FiniteKinkGeneratorTubes.translatedOutside k pc, ?_, ?_⟩
  · rw [hattach]
    change FiniteKinkGeneratorTubes.actualMap sign (ExplicitFiniteGeneratorTubes.coordinateLift sign k _) = _
    rw [hlift, FiniteKinkGeneratorTubes.actualMap_outside]
  · unfold parentCoord
    simp only [Complex.ofReal_re, Complex.ofReal_im, add_zero]
    refine Prod.ext ?_ ?_
    · change FiniteKinkGeneratorTubes.translation k (gamma (t : ℝ) (q.1 : ℝ)) = _
      rw [FiniteKinkGeneratorTubes.translation, Homeomorph.coe_addLeft]
      change _ + gamma (2 - 2 * τ) ((ExplicitFiniteGeneratorTubes.diskInclusion sign k w : Plane).re) = _
      congr 2
    · change normalRadius • (Circle.exp (BoundaryPeriodicFamily.normalAngle (sign k) (t : ℝ) (q.1 : ℝ) q.2) : Plane) = _
      congr 3

end Poincare4D.ThreeStageSmoothAtlas

