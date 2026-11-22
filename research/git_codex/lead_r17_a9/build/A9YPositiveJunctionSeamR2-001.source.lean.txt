import A9YPositiveJunctionRead

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
open Set Metric Topology Filter
open scoped Manifold ContDiff

namespace Poincare4D.A9Y
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount)
open GlobalSelfPlumbing (normalRadius portRadius)
open DifferentialGeometry.Topology (loopCircle)
open SmoothStageLead (SeamIndex eArg childCoord)
open ThreeStageSmoothAtlas (parentCoord blockMap diskSource)
open A9X

private theorem outside_eq_of_port_eq {Q : LevelTree} {p a : PortIndex Q 1} (h : p = a)
    {q : FourSpace} {o : FiniteKinkPorts.Outside (Q.kinkCount 1 p.1)}
    (ho : ((o.1 : ℂ), (o.2 : ℂ)) = parentCoord (Q.sign 1 p.1) p.2 q)
    (x : FiniteKinkPorts.Outside (Q.kinkCount 1 a.1))
    (hx : ((x.1 : ℂ), (x.2 : ℂ)) = parentCoord (Q.sign 1 a.1) a.2 q) :
    blockIn Q 2 1 one_le_two p.1 (FiniteKinkPlumbing.outsideInclusion (Q.sign 1 p.1) o) =
      blockIn Q 2 1 one_le_two a.1 (FiniteKinkPlumbing.outsideInclusion (Q.sign 1 a.1) x) := by
  subst h; congr 2
  exact Prod.ext (Subtype.ext (congrArg Prod.fst (ho.trans hx.symm)))
    (Subtype.ext (congrArg Prod.snd (ho.trans hx.symm)))

private theorem outsideInclusion_mem_blockInterior {n : ℕ} (sign : Fin n → Bool)
    (o : FiniteKinkPorts.Outside n)
    (h1 : ‖(o.1 : ℂ)‖ < FiniteKinkPorts.outerRadius n) (h2 : ‖(o.2 : ℂ)‖ < normalRadius) :
    FiniteKinkPlumbing.outsideInclusion sign o ∈ ThreeStageSmoothAtlas.blockInterior sign := by
  by_cases h : ∃ j : FiniteKinkPorts.Label n, dist (o.1 : ℂ) (FiniteKinkPorts.center j) ≤ portRadius
  · obtain ⟨j, hj⟩ := h
    have hp : ((o.1 : ℂ), (o.2 : ℂ)) ∈ diskSource j := ⟨hj.trans_lt (by norm_num [portRadius]), h2⟩
    have hge : portRadius ≤ dist (o.1 : ℂ) (FiniteKinkPorts.center j) :=
      le_of_not_gt fun hlt => o.1.property.2 (mem_iUnion.mpr ⟨j, hlt⟩)
    have heq : (blockMap sign (some j) ⟨((o.1 : ℂ), (o.2 : ℂ)), hp⟩).val =
        FiniteKinkPlumbing.outsideInclusion sign o := by
      change ThreeStageSmoothAtlas.diskChart sign j ⟨((o.1 : ℂ), (o.2 : ℂ)), hp⟩ = _
      rw [ThreeStageSmoothAtlas.diskChart_out sign j ⟨_, hp⟩ hge]
    exact heq ▸ (blockMap sign (some j) ⟨((o.1 : ℂ), (o.2 : ℂ)), hp⟩).property
  · have hp : ((o.1 : ℂ), (o.2 : ℂ)) ∈ FiniteNormalGerms.outsideSource n :=
      ⟨⟨h1, fun j => lt_of_not_ge fun hj => h ⟨j, hj⟩⟩, h2⟩
    exact (blockMap sign none ⟨((o.1 : ℂ), (o.2 : ℂ)), hp⟩).property

private theorem joinedCore_disk_eq_actual (z : Plane)
    (hz : ‖z‖ ≤ FiniteKinkPorts.outerRadius (childCount unaryTower 1 unaryPort)) :
    (joinedCore unaryPort z).val = (actualExtendedCore unaryTower unaryPort z).val := by
  let r := FiniteKinkPorts.outerRadius (childCount unaryTower 1 unaryPort)
  let d : closedBall (0 : ℂ) r := ⟨z, mem_closedBall_zero_iff.mpr hz⟩
  exact (joinTrack_disk unaryPort 1 d).trans
    (corePlaneMapStage_disk (FiniteKinkPorts.outerRadius_pos _) (extendedCoreDiskStage unaryTower unaryPort)
      (extendedCoreCylinderStage unaryTower unaryPort)
      (extendedCore_boundary_agrees unaryTower unaryPort) d).symm

private theorem eArg_norm (τ : ℝ) : ‖eArg τ‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (Circle.exp (2 * Real.pi * τ)).property

def positiveJunctionParamZero :
    OrdinaryJoinParameter (unaryTower.sign 1 unaryPort.1 unaryPort.2) :=
  ⟨0, by
    change (0 : ℝ) ∈ Icc (-joinBandWidth false) (joinBandWidth false)
    have hb := (joinBandWidth_bounds false).1; exact ⟨by linarith, hb.le⟩⟩

def positiveJunctionAttachingSource : Plane :=
  (ordinaryJoinMark unaryPort true positiveJunctionParamZero).val

/-- Two-sided crossing-chart data for cont5's fixed map `joinedCore unaryPort` at the
attaching-circle junction point `positiveJunctionAttachingSource` (`τ = 1/2, ‖z‖ = r`) in any
stage `S` satisfying `SeamRead S`. -/
theorem positiveJunction_seam_data (S : SmoothStage unaryTower 2) (hS : SeamRead S) :
    letI := S.charts
    let z₀ := positiveJunctionAttachingSource
    ∃ (φ : PartialDiffeomorph 𝓘(ℝ, FourSpace) (𝓡∂ 4) FourSpace (Stage unaryTower 2) ∞)
      (q₀ : FourSpace),
      q₀ ∈ φ.source ∧ q₀.1.im = 0 ∧ φ q₀ = (joinedCore unaryPort z₀).val ∧
      (∃ zpos : ℕ → Plane, Tendsto zpos atTop (𝓝 z₀) ∧
        ∀ n, ∃ q ∈ φ.source, 0 < q.1.im ∧ φ q = (joinedCore unaryPort (zpos n)).val) ∧
      (∀ᶠ z in 𝓝 z₀, ∀ q ∈ φ.source, φ q = (joinedCore unaryPort z).val →
        0 < q.1.im → q.1.im < FiniteKinkPorts.outerRadius (childCount unaryTower 1 unaryPort) / 2 →
        q.2 = 0) ∧
      (∃ (c : ℝ) (zseq : ℕ → Plane), 0 < c ∧ Tendsto zseq atTop (𝓝 z₀) ∧
        ∀ n, zseq n ≠ z₀ ∧ ∃ q ∈ φ.source, φ q = (joinedCore unaryPort (zseq n)).val ∧
          c * ‖q.1 - q₀.1‖ ^ 2 ≤ q.2.re) := by
  let _ := S.charts
  let w : Vertex unaryTower 2 := (unaryTower.children 1).symm unaryPort
  have hw : unaryTower.children 1 w = unaryPort := (unaryTower.children 1).apply_symm_apply unaryPort
  let s_idx : SeamIndex unaryTower 2 := ⟨1, by decide, w⟩
  obtain ⟨ε, _, Γ, hε, hεδ, _, _, _, hφAll, hseam, hchild, hout, _, _⟩ := hS s_idx
  obtain ⟨φ, hφ_src, hφ_eq⟩ := hφAll (1 / 2)
  let r := FiniteKinkPorts.outerRadius (childCount unaryTower 1 unaryPort)
  have hr : 0 < r := FiniteKinkPorts.outerRadius_pos _; have hδ : 0 < s_idx.delta := hε.trans hεδ
  let s₀ := positiveJunctionParamZero; let m₀ : BendMarkSphere unaryPort := ordinaryJoinMark unaryPort true s₀; let z₀ : Plane := positiveJunctionAttachingSource
  have hz₀_eq : z₀ = r • eArg (1 / 2) := by
    have hph : ordinaryJoinPhase true (0 : ℝ) = ((1 / 2 : ℝ) : loopCircle) := by
      rw [ordinaryJoinPhase_eq]; simp
    change ((FiniteOuterCoordinates.circleCoordinate _).symm (ordinaryJoinPhase true 0)).val = _
    rw [hph, circleCoord_symm_eq]
  have hz₀_norm : ‖z₀‖ = r := by
    rw [hz₀_eq, norm_smul, Real.norm_of_nonneg hr.le, eArg_norm, mul_one]
  let q₀ : FourSpace := ((1 / 2 : ℂ), (0 : ℂ))
  have hq₀_mem : q₀ ∈ φ.source := by
    rw [hφ_src]; refine ⟨by simpa [q₀] using hε, by simpa [q₀] using hδ, by simp [q₀]⟩
  have hq₀_val : φ q₀ = (joinedCore unaryPort z₀).val := by
    rw [joinedCore_disk_eq_actual z₀ hz₀_norm.le, hφ_eq q₀ hq₀_mem]
    obtain ⟨m, hm1, hm2, hΓ⟩ := hseam q₀ (by simpa [q₀] using hε) (by simpa [q₀] using hδ) (by simp [q₀])
    rw [hΓ]
    have h1 := actualCore_eq_childMark w (1 / 2) z₀ hz₀_eq m (by simpa [q₀] using hm1) (by simpa [q₀] using hm2)
    rwa [hw] at h1
  refine ⟨φ, q₀, hq₀_mem, by simp [q₀], hq₀_val, ?_, ?_, ?_⟩
  · -- Child-disk approaching sequence
    let α := min (r / 2) (ε / 2)
    have hα : 0 < α := lt_min (by linarith) (by linarith)
    let zpos : ℕ → Plane := fun n => (r - α / ((n : ℝ) + 2)) • eArg (1 / 2)
    refine ⟨zpos, ?_, fun n => ?_⟩
    · change Tendsto zpos atTop (𝓝 z₀)
      rw [hz₀_eq]
      have hdiv : Tendsto (fun n : ℕ => α / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact (by simpa using tendsto_const_nhds.sub hdiv : Tendsto (fun n : ℕ => r - α / ((n : ℝ) + 2)) atTop (𝓝 r)).smul tendsto_const_nhds
    · set t := α / ((n : ℝ) + 2)
      have ht0 : 0 < t := div_pos hα (by positivity)
      have ht_α : t < α := div_lt_self hα (by linarith)
      have ht_r : t < r := by linarith [min_le_left (r / 2) (ε / 2)]
      have ht_ε : t < ε := by linarith [min_le_right (r / 2) (ε / 2)]
      have hz_norm : ‖zpos n‖ = r - t := by
        change ‖(r - t) • eArg (1 / 2)‖ = r - t
        rw [norm_smul, Real.norm_of_nonneg (by linarith), eArg_norm, mul_one]
      let q : FourSpace := ((1 / 2 : ℝ) + t • Complex.I, 0)
      have hq_src : q ∈ φ.source := by
        rw [hφ_src]; refine ⟨by simpa [q, abs_of_pos ht0] using ht_ε, by simpa [q] using hδ, by simp [q]⟩
      refine ⟨q, hq_src, by simpa [q] using ht0, ?_⟩
      rw [joinedCore_disk_eq_actual (zpos n) (by linarith), hφ_eq q hq_src]
      obtain ⟨o, ho, hΓ⟩ := hchild q (by simpa [q, abs_of_pos ht0] using ht_ε)
        (by simpa [q] using hδ) (by simpa [q] using ht0)
      rw [hΓ]
      have h1 := actualCore_eq_childOutside w (zpos n) (by change ‖zpos n‖ ≤ r; linarith) o (by
        rw [ho]; unfold childCoord
        have hqre : q.1.re = 1 / 2 := by simp [q]
        have hqim : q.1.im = t := by simp [q]
        rw [hqre, hqim, show q.2 = 0 from rfl, smul_zero, mul_zero]; rfl)
      rwa [hw] at h1
  · -- Flatness on {0 < q.1.im < r / 2} near z₀
    let lift := seamPhaseLift (1 / 2)
    have hLift0 : lift z₀ = 1 / 2 := by rw [hz₀_eq]; exact (seamPhaseLift_at_circle r (1 / 2) hr).2
    have hLiftC : ContinuousAt lift z₀ := by rw [hz₀_eq]; exact seamPhaseLift_continuousAt r (1 / 2) hr
    have hN1 : ∀ᶠ z in 𝓝 z₀, |r - ‖z‖| < ε :=
      (continuousAt_const.sub continuous_norm.continuousAt).abs.preimage_mem_nhds
        (Iio_mem_nhds (by change |r - ‖z₀‖| < ε; rw [hz₀_norm, sub_self, abs_zero]; exact hε))
    have hN2 : ∀ᶠ z in 𝓝 z₀, |lift z - 1 / 2| < 1 / 4 :=
      (hLiftC.sub continuousAt_const).abs.preimage_mem_nhds
        (Iio_mem_nhds (by change |lift z₀ - 1 / 2| < 1 / 4; rw [hLift0, sub_self, abs_zero]; norm_num))
    filter_upwards [hN1, hN2] with z hnorm_ε hlift_d
    intro q hq_src hφq hq_im hq_half
    have hq_dom : |q.1.im| < ε ∧ ‖q.2‖ < s_idx.delta ∧ |q.1.re - 1 / 2| < 1 / 4 := by
      rwa [hφ_src] at hq_src
    have hz_lt : ‖z‖ < r := by
      by_contra hge; push Not at hge
      obtain ⟨o, ho, hΓ⟩ := hchild q hq_dom.1 hq_dom.2.1 hq_im
      have hchild_eq : (joinedCore unaryPort z).val =
          blockIn unaryTower 2 2 le_rfl w (FiniteKinkPlumbing.outsideInclusion (unaryTower.sign 2 w) o) := by
        rw [← hΓ, ← hφ_eq q hq_src, hφq]
      have ho1 : ‖(o.1 : ℂ)‖ < FiniteKinkPorts.outerRadius s_idx.count := by
        have h1 : (o.1 : ℂ) = (FiniteKinkPorts.outerRadius s_idx.count - q.1.im) • eArg q.1.re :=
          congrArg Prod.fst ho
        rw [h1, norm_smul, eArg_norm, mul_one, Real.norm_of_nonneg (by change 0 ≤ r - q.1.im; linarith)]
        change r - q.1.im < r; linarith
      have ho2 : ‖(o.2 : ℂ)‖ < normalRadius := by
        have h2 : (o.2 : ℂ) = eArg q.1.re ^ s_idx.twist * (normalRadius / s_idx.delta) • q.2 :=
          congrArg Prod.snd ho
        rw [h2, norm_mul, norm_zpow, eArg_norm, one_zpow, one_mul, norm_smul,
          Real.norm_of_nonneg (div_nonneg (by norm_num [normalRadius]) hδ.le)]
        calc normalRadius / s_idx.delta * ‖q.2‖
            < normalRadius / s_idx.delta * s_idx.delta :=
              mul_lt_mul_of_pos_left hq_dom.2.1 (div_pos (by norm_num [normalRadius]) hδ)
          _ = normalRadius := div_mul_cancel₀ _ hδ.ne'
      have hint := outsideInclusion_mem_blockInterior (unaryTower.sign 2 w) o ho1 ho2
      obtain ⟨p, hp⟩ := joinedCore_exterior_read_parent unaryPort z hge
      have hnode := SmoothStageLead.nodeBlock_eq_of_interior unaryTower hint
        (congrArg Subtype.val (hchild_eq.symm.trans hp))
      exact (by decide : (2 : ℕ) ≠ 1) (congrArg (fun t => t.1.1) hnode)
    set t := r - ‖z‖
    have ht0 : 0 < t := sub_pos.mpr hz_lt
    have ht_ε : t < ε := by simpa [t, abs_of_pos ht0] using hnorm_ε
    let q' : FourSpace := ((lift z : ℂ) + t • Complex.I, 0)
    have hq'_src : q' ∈ φ.source := by
      rw [hφ_src]; refine ⟨by simpa [q', abs_of_pos ht0] using ht_ε, by simpa [q'] using hδ,
        by simpa [q'] using hlift_d⟩
    have hq'_val : φ q' = (joinedCore unaryPort z).val := by
      rw [joinedCore_disk_eq_actual z hz_lt.le, hφ_eq q' hq'_src]
      obtain ⟨o, ho, hΓ⟩ := hchild q' (by simpa [q', abs_of_pos ht0] using ht_ε)
        (by simpa [q'] using hδ) (by simpa [q'] using ht0)
      rw [hΓ]
      have h1 := actualCore_eq_childOutside w z hz_lt.le o (by
        rw [ho]; unfold childCoord
        simp only [q', Complex.add_im, Complex.ofReal_im, Complex.smul_im, Complex.I_im,
          smul_eq_mul, mul_one, zero_add, Complex.add_re, Complex.ofReal_re, Complex.smul_re,
          Complex.I_re, mul_zero, add_zero, smul_zero, mul_zero]
        refine Prod.ext ?_ rfl
        change (r - (r - ‖z‖)) • eArg (lift z) = z
        rw [sub_sub_cancel]; exact seamPhaseLift_reconstruct (1 / 2) z)
      rwa [hw] at h1
    rw [φ.toPartialEquiv.injOn hq_src hq'_src (hφq.trans hq'_val.symm)]
  · -- Outside-ray approaching sequence with quadratic normal deviation
    let c₀ := joinHingeUnit 0
    have hc₀ : 0 < c₀ := joinHingeUnit_zero_pos
    let δ₀ := min (1 / 8 : ℝ) (min (ε / 2) (s_idx.delta / 2))
    have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
    let δseq : ℕ → ℝ := fun n => δ₀ / ((n : ℝ) + 2)
    have hδ_pos : ∀ n, 0 < δseq n := fun n => div_pos hδ₀ (by positivity)
    have hδ_lt : ∀ n, δseq n < δ₀ := fun n => div_lt_self hδ₀ (by linarith)
    let useq : ℕ → unitInterval := fun n =>
      ⟨1 - δseq n, by constructor <;> linarith [hδ_pos n, hδ_lt n, min_le_left (1 / 8 : ℝ) (min (ε / 2) (s_idx.delta / 2))]⟩
    let zseq : ℕ → Plane := fun n => bendSourcePoint m₀ (useq n); let c : ℝ := 40 * (c₀ / 640) ^ 2
    refine ⟨c, zseq, by positivity, ?_, fun n => ?_⟩
    · have hδ_lim : Tendsto δseq atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hu_lim : Tendsto (fun n => (useq n).val) atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub hδ_lim
      have hinv : Tendsto (fun n => (useq n).val⁻¹) atTop (𝓝 (1 : ℝ)) := by simpa using hu_lim.inv₀ one_ne_zero
      simpa [zseq, bendSourcePoint, z₀, positiveJunctionAttachingSource] using hinv.smul (tendsto_const_nhds (x := m₀.val))
    · set δ := δseq n
      have hδk0 : 0 < δ := hδ_pos n; have hδk1 : δ ≤ 1 / 8 := (hδ_lt n).le.trans (min_le_left _ _)
      have hδk_ε : δ < ε / 2 := (hδ_lt n).trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hδk_d : δ < s_idx.delta / 2 := (hδ_lt n).trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hne : zseq n ≠ z₀ := by
        intro heq; have hn_eq := congrArg norm heq
        have hn1 : ‖zseq n‖ = (useq n).val⁻¹ * r := by
          change ‖(useq n).val⁻¹ • z₀‖ = _
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by dsimp [useq]; linarith)), hz₀_norm]
        rw [hn1, hz₀_norm] at hn_eq
        have h2 : (useq n).val = 1 := inv_eq_one.mp (mul_right_cancel₀ hr.ne' (by simpa using hn_eq))
        dsimp [useq] at h2; linarith
      refine ⟨hne, ?_⟩
      obtain ⟨σ, u, v, hσlo, hσhi, hulo, huhi, hv_le, hpar⟩ := positiveJunction_outside_solve hδk0 hδk1
      set P := joinHinge (joinTaperWidth false (1 - δ)) 0
      have hw_eq : joinTaperWidth false (1 - δ) = (1 - δ) * δ / 320 := by
        unfold joinTaperWidth joinBandWidth joinGeneratorWidth
        simp only [BoundaryPeriodicLocal.leftParameter, BoundaryPeriodicLocal.rightParameter, Bool.false_eq_true, ite_false]
        norm_num [BoundaryPeriodicLocal.gap, normalRadius, portRadius]; ring
      have hP_eq : P = ((1 - δ) * δ / 320) * c₀ := by
        dsimp [P, c₀]; rw [joinHinge, ite_eq_left (by rw [hw_eq]; nlinarith), zero_div, hw_eq]
      have hc₀_le : c₀ ≤ 1 := (joinHingeUnit_middle (by norm_num : |(0 : ℝ)| ≤ 1)).2
      have hP_lo : (c₀ / 640) * δ ≤ P := by rw [hP_eq]; nlinarith
      have hP_hi : P ≤ δ / 320 := by have h1 : (1 - δ) * δ ≤ δ := (by nlinarith); rw [hP_eq]; nlinarith
      have hP0 : 0 < P := by have h1 : 0 < 1 - δ := (by linarith); rw [hP_eq]; positivity
      let q : FourSpace := ((1 / 2 + σ / 2 : ℝ) - (δ * normalRadius) • Complex.I, ⟨u, v⟩)
      have hq_im : |q.1.im| < ε := by
        rw [show q.1.im = -(δ * normalRadius) by simp [q], abs_neg, abs_of_pos (by dsimp [normalRadius]; positivity)]
        norm_num [normalRadius]; linarith
      have hq_norm2 : ‖q.2‖ < s_idx.delta := by
        have h1 : ‖(⟨u, v⟩ : ℂ)‖ ≤ |u| + |v| := Complex.norm_le_abs_re_add_abs_im _
        rw [abs_of_nonneg (by nlinarith : 0 ≤ u)] at h1; have h2 : 1600 * P ^ 2 < δ := by nlinarith
        change ‖(⟨u, v⟩ : ℂ)‖ < s_idx.delta; linarith
      have hq_re : |q.1.re - 1 / 2| < 1 / 4 := by
        rw [show q.1.re = 1 / 2 + σ / 2 by simp [q], add_sub_cancel_left, abs_of_pos (by linarith)]; linarith
      have hq_src : q ∈ φ.source := by rw [hφ_src]; exact ⟨hq_im, hq_norm2, hq_re⟩
      refine ⟨q, hq_src, ?_, ?_⟩
      · rw [hφ_eq q hq_src]
        obtain ⟨o, ho, hΓ⟩ := hout q hq_im hq_norm2
          (by rw [show q.1.im = -(δ * normalRadius) by simp [q]]; norm_num [normalRadius]; linarith)
          (by rw [show q.1.re = 1 / 2 + σ / 2 by simp [q]]; linarith)
          (by rw [show q.1.re = 1 / 2 + σ / 2 by simp [q]]; linarith)
        rw [hΓ]
        have hu_pos : 0 < (useq n).val := by dsimp [useq]; linarith
        let ze : coreExterior r := ⟨zseq n, bendSourcePoint_mem_exterior m₀ (useq n) hu_pos⟩
        have hcyl : (joinedCore unaryPort (zseq n)).val = ordinaryJoinMotion unaryPort true (1, useq n, s₀) := by
          change (joinTrack unaryPort (1, ze.val)).val = _
          rw [joinTrack_cylinder unaryPort 1 ze, bendSourcePoint_coordinates m₀ (useq n) hu_pos]
          exact joinCylinderTrack_on_ordinary unaryPort true 1 (useq n) s₀
        rw [hcyl]
        let pt := ordinaryMotionPoint unaryPort true 1 (useq n) s₀
        have hdist : portRadius ≤ dist pt.val.1 (FiniteKinkPorts.center (ordinaryPort unaryPort true)) := by
          have him : portRadius ≤ pt.val.1.im := by
            change portRadius ≤ (ordinaryJoinRaw (ordinaryPort unaryPort true) false 1 (1 - δ) 0).1.im
            rw [ordinaryJoinRaw_im, joinHingeMove_one]; unfold joinLongitudinal joinGeneratorWidth
            simp only [BoundaryPeriodicLocal.leftParameter, BoundaryPeriodicLocal.rightParameter, Bool.false_eq_true, ite_false]
            norm_num [BoundaryPeriodicLocal.gap, normalRadius, portRadius]; nlinarith
          have hle := Complex.abs_im_le_norm (pt.val.1 - FiniteKinkPorts.center (ordinaryPort unaryPort true))
          rw [Complex.sub_im, show (FiniteKinkPorts.center (ordinaryPort unaryPort true)).im = 0 by simp [FiniteKinkPorts.center], sub_zero] at hle
          rw [dist_eq_norm]; exact him.trans ((le_abs_self _).trans hle)
        change _ = blockIn unaryTower 2 1 one_le_two unaryPort.1 (closedPortMap (unaryTower.sign 1 unaryPort.1) (ordinaryPort unaryPort true) pt)
        rw [closedPortMap_outside _ _ pt hdist]; exact outside_eq_of_port_eq hw ho _ hpar.symm
      · have hdiff_norm : ‖q.1 - q₀.1‖ ≤ δ := by
          have hle := Complex.norm_le_abs_re_add_abs_im (q.1 - q₀.1)
          rw [show (q.1 - q₀.1).re = σ / 2 by simp [q, q₀], show (q.1 - q₀.1).im = -(δ * normalRadius) by simp [q, q₀],
            abs_of_pos (by linarith), abs_neg, abs_of_pos (by norm_num [normalRadius]; linarith)] at hle
          norm_num [normalRadius] at hle; linarith
        have hsq : ‖q.1 - q₀.1‖ ^ 2 ≤ δ ^ 2 := by nlinarith [norm_nonneg (q.1 - q₀.1)]
        have h1 : c * δ ^ 2 ≤ 40 * P ^ 2 := by
          dsimp [c]; have h2 : (c₀ / 640 * δ) ^ 2 ≤ P ^ 2 := by nlinarith [mul_nonneg (by positivity : 0 ≤ c₀ / 640) hδk0.le]
          nlinarith
        have hc_pos : 0 < c := by positivity
        change c * ‖q.1 - q₀.1‖ ^ 2 ≤ u
        nlinarith

end Poincare4D.A9Y
