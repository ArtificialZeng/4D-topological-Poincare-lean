import I4VJoinedTipsHomotopy
import ARCEndpointPreparation

/-!
# Homotopy-Retaining Endpoint Preparation (`I4VEndPrepareHomotopy`)

Proves UNCONDITIONALLY (zero recursive defs, standard axioms only):
`homotopic_end_prepare`: upgrades `ARCEndpointPreparation.endTarget_holds` to return
`D : Prepared N A C` together with a path homotopy rel endpoints in `Dom N A` from
`seedPathDom N A D.seed` to `seedPathDom N A (B.afterMoves ms)`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff Classical unitInterval

namespace Poincare4D.H1.Handle.I4V
open Poincare4D Poincare4D.H1 Poincare4D.H1.Handle Poincare4D.H1.Handle.I4C
open Poincare4D.H1.Handle.I4U Poincare4D.H1.Handle.H1I2 Poincare4D.H1.Handle.H1I2.ARCTransport
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem match_seed_endpoint_homotopic_in_chart {X : Set (W U)} {N : NeatFrontier U X}
    {A : ArcRequest X} {n : ℕ} (hn : 2 ≤ n) (B : Seed N A) (C : TargetCollar N A)
    (hTip : B.tip = C.axis (3 * C.ε))
    (d : MoveStratumChart A (EuclideanSpace ℝ (Fin n))) (hqd : B.tip ∈ d.data.chart.source) :
    ∃ m : ChartMove A, m.homeo B.tip = C.axis (3 * C.ε) ∧
      (∀ᶠ t in 𝓝 (1 : ℝ), m.homeo (seedTrace B t) = targetEndTrace C t) ∧
      ∃ H : C(unitInterval × Dom N A, Dom N A),
        (∀ w, H (0, w) = w) ∧ (∀ w, (H (1, w)).val = m.homeo w.val) ∧
        (∀ u, H (u, requestSourceDom N A) = requestSourceDom N A) ∧
        (∀ u, H (u, seedTipDom N A B) = seedTipDom N A B) := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by simpa [E] using (show 0 < n by omega) : 0 < Module.finrank ℝ E)
  let e := d.data.chart
  let q := B.tip
  let Q : Set E := e.target ∩ e.symm ⁻¹' exterior A
  have hQ : IsOpen Q := e.symm.continuousOn.isOpen_inter_preimage e.open_target (exterior_isOpen_of_neat N A)
  have hqQ : e q ∈ Q := ⟨e.map_source hqd, by change e.symm (e q) ∈ exterior A; rw [e.left_inv hqd]; exact B.tip_exterior⟩
  obtain ⟨r, hr, hrQ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hQ.mem_nhds hqQ)
  let K : Set E := closedBall (e q) r
  let p : E := e q + EuclideanSpace.single ⟨0, by omega⟩ (r + 1)
  have hp : p ∉ K := by
    change ¬ dist p (e q) ≤ r
    rw [dist_eq_norm, show p - e q = EuclideanSpace.single ⟨0, by omega⟩ (r + 1) by dsimp [p]; abel,
      show (EuclideanSpace.single ⟨0, by omega⟩ (r + 1) : E) = PiLp.single 2 ⟨0, by omega⟩ (r + 1) from rfl,
      PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r + 1)]
    linarith
  have hqp : e q ≠ p := fun h => hp (h ▸ mem_closedBall_self hr.le)
  have hBt : seedTrace B 1 = q := seedTrace_tip B
  have hCt : targetEndTrace C 1 = q := (targetEndTrace_tip C).trans hTip.symm
  obtain ⟨hBs, hBD⟩ := seedTrace_regular_end B
  obtain ⟨J, hJ, hJ1, hCs, hCD⟩ := targetEndTrace_regular C
  obtain ⟨f, hf, hf1, hfD, hfNear⟩ := native_regular_end_germ d (seedTrace B) (hBt.symm ▸ hqd) isOpen_univ (mem_univ _) hBs.contMDiffOn hBD
  obtain ⟨g, hg, hg1, hgD, hgNear⟩ := native_regular_end_germ d (targetEndTrace C) (hCt.symm ▸ hqd) hJ hJ1 hCs hCD
  obtain ⟨φ, hφ, hφi, _, hφoff, hφNear⟩ := ARC.supported_match_endpoint_germs
    (by simpa [E] using hn) hf hg hfD hgD (e q) p (hf1.trans (congrArg e hBt)) (hg1.trans (congrArg e hCt)) hqp hr
  have hoff : ∀ z, z ∉ K → φ z = z := fun z hz => hφoff z (fun h => hz (ball_subset_closedBall h))
  obtain ⟨m, hm, hout⟩ := chartMove_of_supported_exact d φ hφ hφi (isCompact_closedBall _ _)
    (hrQ.trans inter_subset_left) (fun _ hz => (hrQ hz).2) hoff
  have hnear : ∀ᶠ t in 𝓝 (1 : ℝ), m.homeo (seedTrace B t) = targetEndTrace C t := by
    filter_upwards [hfNear, hgNear, hφNear] with t hft hgt hφt
    rw [hm _ hft.1, ← hft.2, hφt, hgt.2, e.left_inv hgt.1]
  have hmTip : m.homeo B.tip = C.axis (3 * C.ε) := by simpa only [seedTrace_tip, targetEndTrace_tip] using hnear.self_of_nhds
  obtain ⟨H, hH0, hH1, hHoff, hHfix, _⟩ :=
    convex_chartMove_homotopic_id N e φ (hrQ.trans inter_subset_left) (fun _ hz => (hrQ hz).2) hoff m hm hout
  refine ⟨m, hmTip, hnear, H, hH0, hH1, fun u => hHoff u (requestSourceDom N A) ?_,
    fun u => hHfix u (seedTipDom N A B) (hmTip.trans hTip.symm)⟩
  rintro ⟨z, hzK, hz⟩
  exact ((hrQ hzK).2).2 (hz.symm ▸ request_source_mem_neat N A)

/-- Homotopy-retaining endpoint preparation: `seedPathDom N A D.seed` is path-homotopic rel endpoints
in `Dom N A` to `seedPathDom N A (B.afterMoves ms)`. -/
theorem homotopic_end_prepare {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X)
    (B : Seed N A) (C : TargetCollar N A) (ms : List (ChartMove A))
    (hTip : composite ms B.tip = C.axis (3 * C.ε)) :
    ∃ D : Prepared N A C,
      Path.Homotopic
        ((seedPathDom N A D.seed).cast rfl (Subtype.ext (a1 := axisTipDom N A C) D.tip.symm))
        ((seedPathDom N A (B.afterMoves ms)).cast rfl (Subtype.ext (a1 := axisTipDom N A C) hTip.symm)) := by
  let B' := B.afterMoves ms
  have hTip' : B'.tip = C.axis (3 * C.ε) := hTip
  have hmatch : ∃ m : ChartMove A, m.homeo B'.tip = C.axis (3 * C.ε) ∧
      (∀ᶠ t in 𝓝 (1 : ℝ), m.homeo (seedTrace B' t) = targetEndTrace C t) ∧
      ∃ H : C(unitInterval × Dom N A, Dom N A),
        (∀ w, H (0, w) = w) ∧ (∀ w, (H (1, w)).val = m.homeo w.val) ∧
        (∀ u, H (u, requestSourceDom N A) = requestSourceDom N A) ∧
        (∀ u, H (u, seedTipDom N A B') = seedTipDom N A B') := by
    have hp : A.placement = .interior ∨ ∃ s : Side, A.placement = .half s := by
      cases h : A.placement with
      | interior => exact Or.inl rfl
      | half s => exact Or.inr ⟨s, rfl⟩
      | mixed s => exact (A.not_mixed s h).elim
    rcases hp with hp | ⟨s, hp⟩
    · obtain ⟨d, hd⟩ := interior_move_chart hp B'.tip
      let L : (Euclidean4 × Disk 1) ≃L[ℝ] EuclideanSpace ℝ (Fin 5) :=
        (LinearEquiv.ofFinrankEq _ _ (by simp [Euclidean4, Disk])).toContinuousLinearEquiv
      obtain ⟨d', hd'⟩ := d.recoord L B'.tip hd
      exact match_seed_endpoint_homotopic_in_chart (by decide) B' C hTip' d' hd'
    · have hs : ∃ d : MoveStratumChart A Euclidean4, B'.tip ∈ d.data.chart.source := by
        cases s with | bottom => exact bottom_move_chart hp B'.tip | top => exact top_move_chart hp B'.tip
      obtain ⟨d, hd⟩ := hs
      exact match_seed_endpoint_homotopic_in_chart (n := 4) (by decide) B' C hTip' d hd
  obtain ⟨m, hmTip, hmNear, H, hH0, hH1, hHsrc, hHtip⟩ := hmatch
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp hmNear
  let b := min (r / 2) 1
  let D : Prepared N A C := {
    seed := B'.afterMoves [m]
    tip := hmTip
    b := b, d := 1
    b_pos := lt_min (half_pos hr) zero_lt_one, b_le := min_le_right _ _, d_pos := zero_lt_one
    straight := fun t ht => by
      have htr : t ∈ ball (1 : ℝ) r := by
        rw [mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
        have hb : b ≤ r / 2 := min_le_left _ _; linarith [ht.1]
      change m.homeo (seedTrace B' t) = C.axis (3 * C.ε + 1 * (1 - t))
      simpa only [one_mul, targetEndTrace, mem_setOf_eq] using hrsub htr }
  refine ⟨D, Path.Homotopic.symm ⟨{
    toFun := fun p => H (p.1, seedPathDom N A B' p.2)
    continuous_toFun := H.continuous.comp (continuous_fst.prodMk ((seedPathDom N A B').continuous.comp continuous_snd))
    map_zero_left := fun t => by simp [hH0]; rfl
    map_one_left := fun t => Subtype.ext (by
      rw [hH1]; change m.homeo (seedPathDom N A B' t).val = (seedPathDom N A D.seed t).val
      simp only [seedPathDom, Path.cast_coe, intervalPath_apply]
      have hm : -1 + (1 - -1) * (t : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith [unitInterval.nonneg t], by nlinarith [unitInterval.le_one t]⟩
      rw [seedTraceDom_eq N A B' hm, seedTraceDom_eq N A D.seed hm]; rfl)
    prop' := fun u t ht => by
      rcases ht with rfl | rfl
      · change H (u, seedPathDom N A B' 0) = seedPathDom N A B' 0; rw [(seedPathDom N A B').source, hHsrc]
      · change H (u, seedPathDom N A B' 1) = seedPathDom N A B' 1; rw [(seedPathDom N A B').target, hHtip] }⟩⟩

end Poincare4D.H1.Handle.I4V
