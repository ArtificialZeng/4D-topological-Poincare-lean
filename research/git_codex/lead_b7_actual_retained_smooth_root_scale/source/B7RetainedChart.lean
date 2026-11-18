import B7RetainedActual

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace Poincare4D.B7RetainedScale

open FiniteBranchingPlumbingTower (LevelTree)
open B7Thinning (RootPositive RootPort)
open B7Parent (NormalDisk)
open DifferentialGeometry.Topology

variable {Q : LevelTree}

/-- An admission uses the literal boundary coordinate and open inner disk
on the same original port. The chart is admitted only for this theorem. -/
theorem replacement_contMDiffOn (D : RootRooms Q) (k : RootPort Q)
    [ChartedSpace (ℝ × ℂ) (RootPositive Q)]
    (e : OpenPartialHomeomorph (RootPositive Q) (ℝ × ℂ))
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, ℝ × ℂ)) ∞ (RootPositive Q))
    (read : ∀ p ∈ e.source, ∃ (τ : ℝ) (z : NormalDisk (D.radius k)),
      ‖z.val‖ < innerRadius D k ∧ e p = (τ,z.val) ∧
        p = point D k ((τ : loopCircle),z)) :
    ContMDiffOn (𝓘(ℝ, ℝ × ℂ)) (𝓘(ℝ, ℝ)) ∞ (replacement D).scale e.source := by
  obtain ⟨f,hf,readFlat⟩ := actual_chart_flat D k
  intro p hp
  have hchart := e.contMDiffAt_extend he hp
  have hext : (e.extend (𝓘(ℝ, ℝ × ℂ)) : RootPositive Q → ℝ × ℂ) = e := rfl
  rw [hext] at hchart
  have hsmooth := (hf.contMDiff.contMDiffAt.comp p hchart).contMDiffWithinAt (s := e.source)
  apply hsmooth.congr
  · intro q hq
    obtain ⟨τ,z,hz,hcoordinate,hpoint⟩ := read q hq
    exact (congrArg (replacement D).scale hpoint).trans
      ((readFlat τ z hz).symm.trans (congrArg f hcoordinate).symm)
  · obtain ⟨τ,z,hz,hcoordinate,hpoint⟩ := read p hp
    exact (congrArg (replacement D).scale hpoint).trans
      ((readFlat τ z hz).symm.trans (congrArg f hcoordinate).symm)

end Poincare4D.B7RetainedScale
