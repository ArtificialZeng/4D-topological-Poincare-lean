import ActualBoundaryShrink
import Poincare4D.BoundaryPeriodicOutsideInverse
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Immediate consumer: the global unit-normal phase graph on the ACTUAL
outside pair of pants. The planar strip is derived from the actual Bezier
map and its proved local inverses, not assumed from the 3D tube embedding. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.Round4ActualPageStrip
open Set Metric Topology Function unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open BoundaryPeriodicOutside

private def baseFamily : C(I × ℝ, Plane) :=
  ⟨fun p => gamma p.1 p.2,
    continuous_gamma.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩

private theorem local_base_injective (t : I) :
    ∃ U ∈ 𝓝 (t,(0:ℝ)), InjOn baseFamily U := by
  let j : I × ℝ → ℝ × ℝ := fun p => ((p.1:ℝ),p.2)
  have hj : Continuous j :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  let e := BoundaryPeriodicOutsideInverse.planarLocalChart t t.property
  have ht : j (t,0) ∈ e.source :=
    BoundaryPeriodicOutsideInverse.center_mem_planarLocalChart_source t t.property
  refine ⟨j ⁻¹' e.source, (e.open_source.preimage hj).mem_nhds ht, ?_⟩
  intro x hx y hy he
  have h := e.injOn hx hy he
  exact Prod.ext (Subtype.ext (congrArg (fun p : ℝ × ℝ => p.1) h))
    (congrArg (fun p : ℝ × ℝ => p.2) h)

/- Immediate consumer: the real correction on the closed embedded strip.
The chosen strip has both WHOLE endpoint faces, stays in the upper half-plane,
and is in the actual holed base, strictly away from ports at interior times. -/
theorem exists_narrow_strip {r : ℝ} (hr : 0 < r) :
    ∃ d : ℝ, 0 < d ∧ d < r ∧ d < BoundaryPeriodicFamily.width ∧
      IsClosedEmbedding (fun p : I × Icc (-d) d => gamma p.1 p.2) ∧
      (∀ p : I × Icc (-d) d,
        gamma p.1 p.2 ∈ outsideBase ∧ ‖gamma p.1 p.2‖ < 3 ∧
        0 < (gamma p.1 p.2).im) ∧
      (∀ (t : I) (u : Icc (-d) d), (t:ℝ) ∈ Ioo 0 1 →
        gamma t u ∈ BoundaryOutsideFlowbox.baseSet) := by
  obtain ⟨ε,hε,hinj⟩ := CompactCoreTube.exists_uniform_closedBall_injOn
    baseFamily (0:ℝ) injective_core local_base_injective
  let W : Set (I × ℝ) := {p | 0 < (gamma p.1 p.2).im}
  have hW : IsOpen W := isOpen_lt continuous_const
    (Complex.continuous_im.comp baseFamily.continuous)
  have hcore : (univ ×ˢ {(0:ℝ)} : Set (I × ℝ)) ⊆ W := by
    rintro ⟨t,u⟩ ⟨_,hu⟩
    rcases mem_singleton_iff.mp hu with rfl
    change 0 < (gamma t 0).im
    rw [gamma_core_im]
    have ht := hump_nonneg t.property
    dsimp [hump] at ht
    norm_num [portRadius]
    nlinarith
  obtain ⟨A,B,_,hB,hA,hB0,hAB⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hW hcore
  obtain ⟨η,hη,hball⟩ := Metric.isOpen_iff.mp hB 0 (hB0 (mem_singleton 0))
  let m := min r (min BoundaryPeriodicFamily.width (min ε η))
  have hm : 0 < m := lt_min hr (lt_min BoundaryPeriodicFamily.width_pos (lt_min hε hη))
  let d := m/2
  have hd : 0 < d := half_pos hm
  have hdm : d < m := half_lt_self hm
  have hdr : d < r := hdm.trans_le (min_le_left _ _)
  have hdw : d < BoundaryPeriodicFamily.width := hdm.trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hdε : d < ε := hdm.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hdη : d < η := hdm.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have habs (u : Icc (-d) d) : |(u:ℝ)| ≤ d := abs_le.mpr u.property
  have hw (u : Icc (-d) d) : |(u:ℝ)| < BoundaryPeriodicFamily.outsideWidth :=
    ((habs u).trans_lt hdw).trans BoundaryPeriodicFamily.width_lt_outside
  refine ⟨d,hd,hdr,hdw,?_,?_,?_⟩
  · apply (continuous_gamma.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).isClosedEmbedding
    intro p q hpq
    have hp : ((p.1,(p.2:ℝ)) : I × ℝ) ∈ univ ×ˢ closedBall 0 ε := by
      refine ⟨mem_univ _, ?_⟩
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      exact (habs p.2).trans hdε.le
    have hq : ((q.1,(q.2:ℝ)) : I × ℝ) ∈ univ ×ˢ closedBall 0 ε := by
      refine ⟨mem_univ _, ?_⟩
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      exact (habs q.2).trans hdε.le
    have he := hinj hp hq hpq
    exact Prod.ext (congrArg (fun x : I × ℝ => x.1) he)
      (Subtype.ext (congrArg (fun x : I × ℝ => x.2) he))
  · intro p
    have hb := BoundaryPeriodicOutside.exists_uniform_strip_strict.choose_spec.2.1
      p.1 p.1.property p.2 (hw p.2)
    refine ⟨hb.1,hb.2,?_⟩
    have hmem : (p.1,(p.2:ℝ)) ∈ W := hAB ⟨hA (mem_univ p.1), hball (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      exact (habs p.2).trans_lt hdη)⟩
    exact hmem
  · intro t u ht
    exact BoundaryPeriodicOutside.exists_uniform_strip_strict.choose_spec.2.2 t ht u (hw u)

end Poincare4D.Round4ActualPageStrip
