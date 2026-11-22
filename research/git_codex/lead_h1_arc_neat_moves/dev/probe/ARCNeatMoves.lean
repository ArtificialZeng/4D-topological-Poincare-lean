import ARCNeatCurveAction
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric Filter
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2.ARCTransport
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {X : Set (W U)} {A : ArcRequest X}

set_option linter.unusedVariables false in
/-- The local move target restricted by the actual supplied neat frontier.
The witness N supplies closedness in the proof of this target. -/
def NeatMoveTarget (U : Opens P) : Prop :=
  ∀ {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X) (x : St A), x ∈ exterior A →
    ∃ V : Set (St A), IsOpen V ∧ x ∈ V ∧ V ⊆ exterior A ∧
      ∀ y ∈ V, ∃ m : ChartMove A, m.homeo x = y

theorem exterior_isOpen_of_neat (N : NeatFrontier U X) (A : ArcRequest X) :
    IsOpen (exterior A) :=
  (A.open_support.inter (neat_isClosed N).isOpen_compl).preimage continuous_subtype_val

/-- Local Euclidean displacement supported in a closed ball strictly inside
the chart and the image of the exterior. -/
theorem local_chart_moves {n : ℕ} (hn : 0 < n)
    (d : MoveStratumChart A (EuclideanSpace ℝ (Fin n)))
    (hO : IsOpen (exterior A)) (x : St A)
    (hx : x ∈ exterior A) (hxs : x ∈ d.data.chart.source) :
    ∃ V : Set (St A), IsOpen V ∧ x ∈ V ∧ V ⊆ exterior A ∧
      ∀ y ∈ V, ∃ m : ChartMove A, m.homeo x = y := by
  let E := EuclideanSpace ℝ (Fin n)
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (by simpa [E] using hn : 0 < Module.finrank ℝ E)
  let e := d.data.chart
  let T : Set E := e.target ∩ e.symm ⁻¹' exterior A
  have hT : IsOpen T := e.symm.continuousOn.isOpen_inter_preimage e.open_target hO
  have hxT : e x ∈ T := ⟨e.map_source hxs,by change e.symm (e x) ∈ exterior A; rwa [e.left_inv hxs]⟩
  obtain ⟨r,hr,hBall⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hT.mem_nhds hxT)
  let O : Set E := ball (e x) r
  let K : Set E := closedBall (e x) r
  have hOK : O ⊆ K := ball_subset_closedBall
  have hKt : K ⊆ e.target := hBall.trans inter_subset_left
  have hKO : ∀ z ∈ K, e.symm z ∈ exterior A := fun _ hz => (hBall hz).2
  let p : E := e x + EuclideanSpace.single ⟨0,hn⟩ (r + 1)
  have hp : p ∉ K := by
    change ¬ dist p (e x) ≤ r
    rw [dist_eq_norm,show p - e x = EuclideanSpace.single ⟨0,hn⟩ (r+1) by dsimp [p]; abel]
    rw [show (EuclideanSpace.single ⟨0,hn⟩ (r+1) : E) =
      PiLp.single 2 ⟨0,hn⟩ (r+1) from rfl,PiLp.norm_single,Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < r+1)]
    linarith
  have hpne : e x ≠ p := fun h => hp (h ▸ mem_closedBall_self hr.le)
  obtain ⟨δ,hδ,hmove⟩ := ARC.local_ambient_move (O := O) isOpen_ball p (e x)
    (mem_ball_self hr) hpne
  let V := e.source ∩ e ⁻¹' (ball (e x) δ ∩ O)
  have hV : IsOpen V := e.continuousOn.isOpen_inter_preimage e.open_source
    (isOpen_ball.inter isOpen_ball)
  have hxV : x ∈ V := ⟨hxs,mem_ball_self hδ,mem_ball_self hr⟩
  refine ⟨V,hV,hxV,?_,?_⟩
  · intro y hy
    have h := hKO (e y) (hOK hy.2.2)
    rwa [e.left_inv hy.1] at h
  · intro y hy
    obtain ⟨v,hv⟩ := hmove (e y) hy.2.1
    have hoff (z : E) (hz : z ∉ K) : v.homeo z = z := v.outside z (fun h => hz (hOK h))
    obtain ⟨m,hm⟩ := chartMove_of_supported d v.homeo v.smooth v.smooth_symm
      (isCompact_closedBall _ _) hKt hKO hoff
    refine ⟨m,?_⟩
    rw [hm x hxs]
    change e.symm (v.homeo (e x)) = y
    rw [hv,e.left_inv hy.1]

/-- All actual placements admit the requested compactly supported chart move. -/
theorem neatMoveTarget_holds : NeatMoveTarget U := by
  intro X N A x hx
  have hO := exterior_isOpen_of_neat N A
  have hp : A.placement = .interior ∨ ∃ s : Side, A.placement = .half s := by
    cases h : A.placement with
    | interior => exact Or.inl rfl
    | half s => exact Or.inr ⟨s,rfl⟩
    | mixed s => exact (A.not_mixed s h).elim
  rcases hp with hp | ⟨s,hp⟩
  · obtain ⟨d,hd⟩ := interior_move_chart hp x
    let L : (Euclidean4 × Disk 1) ≃L[ℝ] EuclideanSpace ℝ (Fin 5) :=
      (LinearEquiv.ofFinrankEq _ _ (by simp [Euclidean4,Disk])).toContinuousLinearEquiv
    obtain ⟨d',hd'⟩ := d.recoord L x hd
    exact local_chart_moves (by decide) d' hO x hx hd'
  · have hs : ∃ d : MoveStratumChart A Euclidean4, x ∈ d.data.chart.source := by
      cases s with
      | bottom => exact bottom_move_chart hp x
      | top => exact top_move_chart hp x
    obtain ⟨d,hd⟩ := hs
    exact local_chart_moves (n := 4) (by decide) d hO x hx hd
end Poincare4D.H1.Handle.H1I2.ARCTransport
