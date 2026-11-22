import B7SpliceRankRead

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped ContDiff Manifold
namespace Poincare4D.B7SpliceRank

open GlobalSelfPlumbing (Ambient)
open InteriorHalfSpace (E4)
open SmoothStageLead (argNear)
open B7RimGerm (radialDepth)
open B7SectorSplice (Scale normalXY jac R K normal_cartesian_det)

abbrev Polar4 := (ℝ × ℝ) × (ℝ × ℝ)

def sourcePolar (w : E4) : Polar4 :=
  (B7SectorSplice.realCoords (SSLeafPow.pow32 (B7RimGerm.normal w)), (w 1,w 3))

def targetPolar (r θ : ℝ) (q : Ambient) : Polar4 :=
  (B7SectorSplice.realCoords (radialDepth r q), (q.1.re,argNear θ q.2))

def polarBlock (P : Scale) (p : Polar4) : Polar4 := (normalXY P p.1,p.2)

/-- The actual chart formula has exactly unchanged phase and angle after
the positive-radius host polar read. -/
theorem targetPolar_lift (P : Scale) (r θ : ℝ) {w : E4}
    (hr : 0 < r + (wNormal P w).re) (hθ : |w 3 - θ| < Real.pi) :
    targetPolar r θ (polarLift P r w) = polarBlock P (sourcePolar w) := by
  have ha : argNear θ (polarLift P r w).2 = w 3 := SSRimCharts.polar_argNear hr hθ
  unfold targetPolar polarBlock
  rw [polarLift_normal P r hr,ha]
  apply Prod.ext
  · change B7SectorSplice.realCoords (wNormal P w) =
      B7SectorSplice.realCoords (B7SectorSplice.normal P
        (B7SectorSplice.realCoords.symm
          (B7SectorSplice.realCoords (SSLeafPow.pow32 (B7RimGerm.normal w)))))
    rw [B7SectorSplice.realCoords.symm_apply_apply]
    rfl
  · apply Prod.ext
    · simp [polarLift,sourcePolar]
    · rfl

/-- In normal, phase and angle coordinates the derivative is the actual
two-dimensional derivative and the identity on the other two coordinates. -/
theorem polarBlock_derivative (P : Scale) {u : ℂ} (hu : u ∈ SSLeafPow.sector) (hn : u ≠ 0)
    (phase angular : ℝ) :
    let v := B7SectorSplice.realCoords u
    let D := fderiv ℝ (normalXY P) v
    HasFDerivAt (polarBlock P)
      ((D.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))).prod
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))) (v,(phase,angular)) ∧
      jac D = R P ‖u‖ * deriv (R P) ‖u‖ * K P ‖u‖ / ‖u‖ := by
  dsimp only
  let v := B7SectorSplice.realCoords u
  let x : Polar4 := (v,(phase,angular))
  have h : DifferentiableAt ℝ (normalXY P) v := by
    have ht : DifferentiableAt ℝ (B7SectorSplice.normal P) (B7SectorSplice.realCoords.symm v) := by
      change DifferentiableAt ℝ (B7SectorSplice.normal P)
        (B7SectorSplice.realCoords.symm (B7SectorSplice.realCoords u))
      rw [B7SectorSplice.realCoords.symm_apply_apply]
      exact (B7SectorSplice.normal_contDiffAt P hu hn).differentiableAt (by simp)
    exact B7SectorSplice.realCoords.differentiableAt.comp v
      (ht.comp v B7SectorSplice.realCoords.symm.differentiableAt)
  refine ⟨?_,normal_cartesian_det P hu hn⟩
  exact (h.hasFDerivAt.comp x ((ContinuousLinearMap.fst ℝ _ _).hasFDerivAt (x := x))).prodMk
    ((ContinuousLinearMap.snd ℝ _ _).hasFDerivAt (x := x))

end Poincare4D.B7SpliceRank
