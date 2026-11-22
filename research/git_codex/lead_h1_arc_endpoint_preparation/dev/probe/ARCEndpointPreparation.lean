import ARCEndpointGerms
import ARCEndpointGermMatch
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

/-- Prepare the actual prescribed tip in any suitable native stratum chart.
The output is an actual supported ChartMove and keeps the real parameter of
the supplied target axis. -/
theorem match_seed_endpoint_in_chart {n : ℕ} (hn : 2 ≤ n)
    {N : NeatFrontier U X} (B : Seed N A) (C : TargetCollar N A)
    (hTip : B.tip = C.axis (3*C.ε))
    (d : MoveStratumChart A (EuclideanSpace ℝ (Fin n)))
    (hqd : B.tip ∈ d.data.chart.source) :
    ∃ m : ChartMove A, m.homeo B.tip = C.axis (3*C.ε) ∧
      (∀ᶠ t in 𝓝 (1:ℝ), m.homeo (seedTrace B t) = targetEndTrace C t) := by
  let E := EuclideanSpace ℝ (Fin n)
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by simpa [E] using (show 0 < n by omega) : 0 < Module.finrank ℝ E)
  let e := d.data.chart
  let q := B.tip
  let Q : Set E := e.target ∩ e.symm ⁻¹' exterior A
  have hQ : IsOpen Q := e.symm.continuousOn.isOpen_inter_preimage e.open_target
    (exterior_isOpen_of_neat N A)
  have hqQ : e q ∈ Q := by
    refine ⟨e.map_source hqd,?_⟩
    change e.symm (e q) ∈ exterior A
    rw [e.left_inv hqd]
    exact B.tip_exterior
  obtain ⟨r,hr,hrQ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hQ.mem_nhds hqQ)
  let K := closedBall (e q) r
  let p : E := e q + EuclideanSpace.single ⟨0,by omega⟩ (r+1)
  have hp : p ∉ K := by
    change ¬ dist p (e q) ≤ r
    rw [dist_eq_norm,show p-e q = EuclideanSpace.single ⟨0,by omega⟩ (r+1) by dsimp [p]; abel]
    rw [show (EuclideanSpace.single ⟨0,by omega⟩ (r+1) : E) =
      PiLp.single 2 ⟨0,by omega⟩ (r+1) from rfl,PiLp.norm_single,Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < r+1)]
    linarith
  have hqp : e q ≠ p := fun h => hp (h ▸ mem_closedBall_self hr.le)
  have hBt : seedTrace B 1 = q := seedTrace_tip B
  have hCt : targetEndTrace C 1 = q := (targetEndTrace_tip C).trans hTip.symm
  obtain ⟨hBs,hBD⟩ := seedTrace_regular_end B
  obtain ⟨J,hJ,hJ1,hCs,hCD⟩ := targetEndTrace_regular C
  obtain ⟨f,hf,hf1,hfD,hfNear⟩ := native_regular_end_germ d (seedTrace B)
    (hBt.symm ▸ hqd) isOpen_univ (mem_univ _) hBs.contMDiffOn hBD
  obtain ⟨g,hg,hg1,hgD,hgNear⟩ := native_regular_end_germ d (targetEndTrace C)
    (hCt.symm ▸ hqd) hJ hJ1 hCs hCD
  have hfq : f 1 = e q := hf1.trans (congrArg e hBt)
  have hgq : g 1 = e q := hg1.trans (congrArg e hCt)
  obtain ⟨φ,hφ,hφi,_,hφoff,hφNear⟩ := ARC.supported_match_endpoint_germs
    (by simpa [E] using hn) hf hg hfD hgD (e q) p hfq hgq hqp hr
  obtain ⟨m,hm⟩ := chartMove_of_supported d φ hφ hφi (isCompact_closedBall _ _)
    (hrQ.trans inter_subset_left) (fun _ hz => (hrQ hz).2)
    (fun z hz => hφoff z (fun h => hz (ball_subset_closedBall h)))
  have hnear : ∀ᶠ t in 𝓝 (1:ℝ), m.homeo (seedTrace B t) = targetEndTrace C t := by
    filter_upwards [hfNear,hgNear,hφNear] with t hft hgt hφt
    rw [hm _ hft.1,← hft.2,hφt,hgt.2,e.left_inv hgt.1]
  refine ⟨m,?_,hnear⟩
  simpa only [seedTrace_tip,targetEndTrace_tip] using hnear.self_of_nhds

/-- Choose the actual chart according to the original interior or face
placement. The supplied target collar enters only as its axis germ. -/
theorem match_seed_endpoint {N : NeatFrontier U X} (B : Seed N A) (C : TargetCollar N A)
    (hTip : B.tip = C.axis (3*C.ε)) :
    ∃ m : ChartMove A, m.homeo B.tip = C.axis (3*C.ε) ∧
      (∀ᶠ t in 𝓝 (1:ℝ), m.homeo (seedTrace B t) = targetEndTrace C t) := by
  have hp : A.placement = .interior ∨ ∃ s : Side, A.placement = .half s := by
    cases h : A.placement with
    | interior => exact Or.inl rfl
    | half s => exact Or.inr ⟨s,rfl⟩
    | mixed s => exact (A.not_mixed s h).elim
  rcases hp with hp | ⟨s,hp⟩
  · obtain ⟨d,hd⟩ := interior_move_chart hp B.tip
    let L : (Euclidean4 × Disk 1) ≃L[ℝ] EuclideanSpace ℝ (Fin 5) :=
      (LinearEquiv.ofFinrankEq _ _ (by simp [Euclidean4,Disk])).toContinuousLinearEquiv
    obtain ⟨d',hd'⟩ := d.recoord L B.tip hd
    exact match_seed_endpoint_in_chart (by decide) B C hTip d' hd'
  · have hs : ∃ d : MoveStratumChart A Euclidean4, B.tip ∈ d.data.chart.source := by
      cases s with
      | bottom => exact bottom_move_chart hp B.tip
      | top => exact top_move_chart hp B.tip
    obtain ⟨d,hd⟩ := hs
    exact match_seed_endpoint_in_chart (n := 4) (by decide) B C hTip d hd

/-- The frozen ambient endpoint preparation for the arbitrary supplied
seed, collar and prescribed move list. The additional list is a singleton. -/
theorem endTarget_holds : EndTarget U := by
  intro X N A B C ms hTip
  let B' := B.afterMoves ms
  have hTip' : B'.tip = C.axis (3*C.ε) := hTip
  obtain ⟨m,hmTip,hmNear⟩ := match_seed_endpoint B' C hTip'
  obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp hmNear
  let b := min (r/2) 1
  let D : Prepared N A C := {
    seed := B'.afterMoves [m]
    tip := hmTip
    b := b
    d := 1
    b_pos := lt_min (half_pos hr) zero_lt_one
    b_le := min_le_right _ _
    d_pos := zero_lt_one
    straight := by
      intro t ht
      have htr : t ∈ ball (1:ℝ) r := by
        rw [mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.2)]
        have hb : b ≤ r/2 := min_le_left _ _
        linarith [ht.1]
      change m.homeo (seedTrace B' t) = C.axis (3*C.ε+1*(1-t))
      have ht' : m.homeo (seedTrace B' t) = targetEndTrace C t := hrsub htr
      simpa only [one_mul,targetEndTrace] using ht' }
  exact ⟨D,[m],rfl⟩

/-- The established joined-tip consumer now needs only its connector
and assembly inputs. -/
theorem arcSiteLeaf_of_connector_assembly (hc : ConnectorTarget U) (ha : AssemblyTarget U) :
    ArcSiteLeaf U :=
  arcSiteLeaf_of_end_connector_assembly endTarget_holds hc ha
end Poincare4D.H1.Handle.H1I2.ARCTransport
