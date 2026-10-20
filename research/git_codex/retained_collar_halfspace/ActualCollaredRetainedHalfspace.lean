import RetainedCollarHalfspace
import CollaredNeatTubeProducer

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualCollaredRetainedHalfspace
open ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube
  CollaredNeatTubeProducer RetainedCollarHalfspace RetainedClosedComponents

/-- The actual endpoint derivatives give a two-sided monotone coordinate,
including the inward retained side, not just the old tube's outward half. -/
theorem exists_endpoint_monotone_widths {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (hd0 : deriv h 0 < 0) (hd1 : 0 < deriv h 1) :
    ∃ d0 d1 : ℝ, 0 < d0 ∧ 0 < d1 ∧
      StrictAntiOn h (Ioo (-d0) d0) ∧
      StrictMonoOn h (Ioo (1-d1) (1+d1)) := by
  have hder : Continuous (deriv h) := hh.continuous_deriv le_rfl
  obtain ⟨d0,hd0pos,hball0⟩ := Metric.mem_nhds_iff.mp
    (hder.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hd0))
  obtain ⟨d1,hd1pos,hball1⟩ := Metric.mem_nhds_iff.mp
    (hder.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hd1))
  refine ⟨d0,d1,hd0pos,hd1pos,?_,?_⟩
  · apply strictAntiOn_of_deriv_neg (convex_Ioo _ _) hh.continuous.continuousOn
    intro t ht
    apply hball0
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    have ht' : t ∈ Ioo (-d0) d0 := interior_subset ht
    exact ⟨ht'.1,ht'.2⟩
  · apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) hh.continuous.continuousOn
    intro t ht
    apply hball1
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    have ht' : t ∈ Ioo (1-d1) (1+d1) := interior_subset ht
    constructor <;> linarith [ht'.1,ht'.2]

variable {M : Type} {X : Type*} [TopologicalSpace M] [TopologicalSpace X]
  [ChartedSpace Euclidean4 M] [IsManifold 𝓘(ℝ,Euclidean4) ∞ M] [T2Space M]

/-- The real collar producer's height germ, true retained anchors, and
original scalar derivatives identify BOTH actual retained halfspaces. The
ambient component test is performed in X, including for physical ends in W. -/
theorem exists_actual_retained_halfspace_width
    {D : Set M} {p q : M} {T : RegularArcTube D p q}
    {f : M → ℝ} {a : ℝ} (g : X → ℝ) (ι : M → X) (hι : Continuous ι)
    (hbaseline : ∀ x, g (ι x) = f x)
    (C : CollaredNeatTube T f a {x : M | ι x ∈ retained {y : X | a ≤ g y}})
    (hf : ContMDiff 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) ∞ f)
    (h0 : f (T.center 0) = a) (h1 : f (T.center 1) = a)
    (hanchor0 : ι (T.center 0) ∈ retained {y : X | a ≤ g y})
    (hanchor1 : ι (T.center 1) ∈ retained {y : X | a ≤ g y})
    (hd0 : deriv (fun t => f (T.center t)) 0 < 0)
    (hd1 : 0 < deriv (fun t => f (T.center t)) 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε < C.width ∧
      ∀ t (v : Fin 3 → ℝ), ‖v‖ ≤ ε →
        (|t| < ε →
          (ι (T.chart (C.neat.correction (t,v))) ∈ retained {y : X | a ≤ g y} ↔ t ≤ 0)) ∧
        (|t-1| < ε →
          (ι (T.chart (C.neat.correction (t,v))) ∈ retained {y : X | a ≤ g y} ↔ 1 ≤ t)) := by
  let h : ℝ → ℝ := fun t => f (T.center t)
  let H : ArcParameters → X := fun z => ι (T.chart (C.neat.correction z))
  have hh : ContDiff ℝ 1 h := (hf.comp T.smooth).contDiff.of_le (by norm_num)
  obtain ⟨d0,d1,hd0pos,hd1pos,hanti,hmono⟩ := exists_endpoint_monotone_widths hh hd0 hd1
  let e0 : ℝ := min d0 C.width
  let e1 : ℝ := min d1 C.width
  have he0 : 0 < e0 := lt_min hd0pos C.width_pos
  have he1 : 0 < e1 := lt_min hd1pos C.width_pos
  have he0d : e0 ≤ d0 := min_le_left _ _
  have he0C : e0 ≤ C.width := min_le_right _ _
  have he1d : e1 ≤ d1 := min_le_left _ _
  have he1C : e1 ≤ C.width := min_le_right _ _
  have hH0 : ContinuousOn H {z : ArcParameters | |z.1-0| < e0 ∧ ‖z.2‖ < e0} := by
    apply hι.comp_continuousOn
    apply T.chart.toOpenPartialHomeomorph.continuousOn.comp C.neat.smooth.continuous.continuousOn
    intro z hz
    exact ((C.readout z.1 z.2 (hz.2.le.trans he0C)).1
      (by simpa using hz.1.trans_le he0C)).1
  have hH1 : ContinuousOn H {z : ArcParameters | |z.1-1| < e1 ∧ ‖z.2‖ < e1} := by
    apply hι.comp_continuousOn
    apply T.chart.toOpenPartialHomeomorph.continuousOn.comp C.neat.smooth.continuous.continuousOn
    intro z hz
    exact ((C.readout z.1 z.2 (hz.2.le.trans he1C)).2 (hz.1.trans_le he1C)).1
  have hread0 : ∀ t v, |t-0| < e0 → ‖v‖ < e0 → g (H (t,v)) = h t := by
    intro t v ht hv
    exact (hbaseline _).trans ((C.readout t v (hv.le.trans he0C)).1
      (by simpa using ht.trans_le he0C)).2
  have hread1 : ∀ t v, |t-1| < e1 → ‖v‖ < e1 → g (H (t,v)) = h t := by
    intro t v ht hv
    exact (hbaseline _).trans ((C.readout t v (hv.le.trans he1C)).2 (ht.trans_le he1C)).2
  have ha0 : H (0,0) ∈ retained {x : X | h 0 ≤ g x} := by
    simpa only [H,h,C.neat.axis,T.axis,h0] using hanchor0
  have ha1 : H (1,0) ∈ retained {x : X | h 1 ≤ g x} := by
    simpa only [H,h,C.neat.axis,T.axis,h1] using hanchor1
  have hanti0 : StrictAntiOn h (Ioo (0-e0) (0+e0)) := by
    apply hanti.mono
    intro t ht
    constructor <;> linarith [ht.1,ht.2,he0d]
  have hmono1 : StrictMonoOn h (Ioo (1-e1) (1+e1)) := by
    apply hmono.mono
    intro t ht
    constructor <;> linarith [ht.1,ht.2,he1d]
  obtain ⟨r0,hr0,hr0e,hside0⟩ := retained_iff_time_le_of_strictAnti
    H g h 0 e0 he0 hH0 hread0 hanti0 ha0
  obtain ⟨r1,hr1,hr1e,hside1⟩ := retained_iff_time_ge_of_strictMono
    H g h 1 e1 he1 hH1 hread1 hmono1 ha1
  let ε : ℝ := min r0 r1
  have hε : 0 < ε := lt_min hr0 hr1
  have hε0 : ε ≤ r0 := min_le_left _ _
  have hε1 : ε ≤ r1 := min_le_right _ _
  refine ⟨ε,hε,(hε0.trans_lt hr0e).trans_le he0C,?_⟩
  intro t v hv
  constructor
  · intro ht
    have hs := hside0 t v (by simpa using ht.trans_le hε0) (hv.trans hε0)
    simpa only [H,h,h0] using hs
  · intro ht
    have hs := hside1 t v (ht.trans_le hε1) (hv.trans hε1)
    simpa only [H,h,h1] using hs

end Poincare4D.ActualCollaredRetainedHalfspace
