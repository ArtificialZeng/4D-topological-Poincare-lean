import ActualRegularArcTube
import SameTubeFiberMonotonicity
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Poincare4D.WholeNeatTubeCompactControl
open ManifoldArcRealization RegularEmbeddedArcTube SameTubeFiberMonotonicity

/-- Genuine scalar endpoint sign control, derived from the actual derivatives.
The positive endpoint width is an output. -/
theorem exists_endpoint_below_width {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (a : ℝ) (h0 : h 0 = a) (h1 : h 1 = a)
    (hd0 : deriv h 0 < 0) (hd1 : 0 < deriv h 1) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ t ∈ Ioo (0 : ℝ) δ, h t < a) ∧
      (∀ t ∈ Ioo (1-δ) (1 : ℝ), h t < a) := by
  have hder : Continuous (deriv h) := hh.continuous_deriv le_rfl
  obtain ⟨d0, hd0pos, hball0⟩ := Metric.mem_nhds_iff.mp
    (hder.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hd0))
  obtain ⟨d1, hd1pos, hball1⟩ := Metric.mem_nhds_iff.mp
    (hder.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hd1))
  have hanti : StrictAntiOn h (Ioo (-d0) d0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _) hh.continuous.continuousOn
    intro t ht
    apply hball0
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    have ht' : t ∈ Ioo (-d0) d0 := interior_subset ht
    exact ⟨ht'.1, ht'.2⟩
  have hmono : StrictMonoOn h (Ioo (1-d1) (1+d1)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) hh.continuous.continuousOn
    intro t ht
    apply hball1
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have ht' : t ∈ Ioo (1-d1) (1+d1) := interior_subset ht
    constructor <;> linarith [ht'.1, ht'.2]
  refine ⟨min d0 d1, lt_min hd0pos hd1pos, ?_, ?_⟩
  · intro t ht
    have ht' : t ∈ Ioo (-d0) d0 := ⟨by linarith [ht.1], ht.2.trans_le (min_le_left _ _)⟩
    simpa only [h0] using hanti ⟨by linarith, hd0pos⟩ ht' ht.1
  · intro t ht
    have ht' : t ∈ Ioo (1-d1) (1+d1) :=
      ⟨by linarith [ht.1, min_le_right d0 d1], by linarith [ht.2]⟩
    simpa only [h1] using hmono ht' ⟨by linarith, by linarith⟩ ht.2

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

/-- The literal whole-map consumer. G is an explicit intermediate actual
endpoint splice; root's final original-data theorem constructs G internally. -/
def controlledTubeMap {D : Set M} {p q : M} (T : RegularArcTube D p q)
    (G : ArcParameters → ArcParameters) (r : ℝ) (z : ClosedArcTubeDomain r) : M :=
  T.chart (G ((z.1 : ℝ), (z.2 : Fin 3 → ℝ)))

/-- Whole normal-box compact control for the SAME actual tube and SAME G.
No radius, full-box safety, positivity or embedding is a hypothesis. -/
theorem exists_whole_neat_tube_control
    {D : Set M} {p q : M} (T : RegularArcTube D p q) (hD : IsOpen D)
    {S : Set M} (hS : IsClosed S) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) ∞ f) (a : ℝ)
    (hraw : S ⊆ {x : M | a ≤ f x})
    (hcore : ∀ t ∈ Ioo (0 : ℝ) 1, T.center t ∉ S)
    (h0 : f (T.center 0) = a) (h1 : f (T.center 1) = a)
    (hd0 : deriv (fun t => f (T.center t)) 0 < 0)
    (hd1 : 0 < deriv (fun t => f (T.center t)) 1)
    (G : ArcParameters → ArcParameters) (hG : ContDiff ℝ ∞ G)
    (hnormal : ∀ z, (G z).2 = z.2) (haxis : ∀ t, G (t,0) = (t,0))
    (η : ℝ) (hη : 0 < η)
    (hread : ∀ t v, ‖v‖ ≤ η →
      (|t| < η → G (t,v) ∈ T.chart.source ∧
        f (T.chart (G (t,v))) = f (T.center t)) ∧
      (|t-1| < η → G (t,v) ∈ T.chart.source ∧
        f (T.chart (G (t,v))) = f (T.center t))) :
    ∃ r : ℝ, 0 < r ∧ r ≤ T.radius ∧
      (∀ z : ClosedArcTubeDomain r,
        G ((z.1 : ℝ), (z.2 : Fin 3 → ℝ)) ∈ T.chart.source ∧
        controlledTubeMap T G r z ∈ D) ∧
      IsClosedEmbedding (controlledTubeMap T G r) ∧
      (∀ z : ClosedArcTubeDomain r, 0 < (z.1 : ℝ) → (z.1 : ℝ) < 1 →
        controlledTubeMap T G r z ∉ S) ∧
      (∀ v : Metric.closedBall (0 : Fin 3 → ℝ) r,
        f (controlledTubeMap T G r (⟨0, by constructor <;> norm_num⟩, v)) = a ∧
        f (controlledTubeMap T G r (⟨1, by constructor <;> norm_num⟩, v)) = a) ∧
      (∀ z : ClosedArcTubeDomain r,
        0 < fderiv ℝ (fun u : ArcParameters => (G u).1)
          ((z.1 : ℝ), (z.2 : Fin 3 → ℝ)) (1,0)) := by
  have hh : ContDiff ℝ 1 (fun t => f (T.center t)) :=
    (contMDiff_iff_contDiff.mp (hf.comp T.smooth)).of_le (by simp)
  obtain ⟨δ0, hδ0, hlow0, hlow1⟩ := exists_endpoint_below_width hh a h0 h1 hd0 hd1
  let δ : ℝ := min δ0 η
  have hδ : 0 < δ := lt_min hδ0 hη
  have hδη : δ ≤ η := min_le_right _ _
  have hδlow : δ ≤ δ0 := min_le_left _ _
  let H : ArcParameters → M := fun z => T.chart (G z)
  let O0 : Set ArcParameters := G ⁻¹' T.chart.source
  have hO0 : IsOpen O0 := T.chart.open_source.preimage hG.continuous
  have hH : ContinuousOn H O0 :=
    T.chart.toOpenPartialHomeomorph.continuousOn.comp hG.continuous.continuousOn
      (fun _ hz => hz)
  let O00 : Set ArcParameters := O0 ∩ H ⁻¹' D
  have hO00 : IsOpen O00 := hH.isOpen_inter_preimage hO0 hD
  have hH00 : ContinuousOn H O00 := hH.mono inter_subset_left
  let N : Set ArcParameters := {z | z.1 < δ ∨ 1-δ < z.1}
  have hN : IsOpen N := (isOpen_lt continuous_fst continuous_const).union
    (isOpen_lt continuous_const continuous_fst)
  let O : Set ArcParameters := O00 ∩ (N ∪ H ⁻¹' Sᶜ)
  have hO : IsOpen O := by
    change IsOpen (O00 ∩ (N ∪ H ⁻¹' Sᶜ))
    rw [inter_union_distrib_left]
    exact (hO00.inter hN).union (hH00.isOpen_inter_preimage hO00 hS.isOpen_compl)
  have hHaxis (t : ℝ) : H (t,0) = T.center t := by
    change T.chart (G (t,0)) = T.center t
    rw [haxis, T.axis]
  have haxisO : ∀ t ∈ Icc (0 : ℝ) 1, (t,(0 : Fin 3 → ℝ)) ∈ O := by
    intro t ht
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change G (t,0) ∈ T.chart.source
      rw [haxis]
      exact T.source (⟨t, ht⟩, ⟨0, Metric.mem_closedBall_self T.radius_pos.le⟩)
    · change H (t,0) ∈ D
      rw [hHaxis]
      exact T.center_mem t ht
    · by_cases ht0 : t = 0
      · left
        left
        simpa only [ht0] using hδ
      · by_cases ht1 : t = 1
        · left
          right
          dsimp only
          linarith
        · right
          change H (t,0) ∉ S
          rw [hHaxis]
          exact hcore t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
  let s : ArcParameters → ℝ := fun z => (G z).1
  have hs : ContDiffOn ℝ 1 s O := ((contDiff_fst.comp hG).of_le (by simp)).contDiffOn
  have hsaxis : ∀ t : ℝ, (t,(0 : Fin 3 → ℝ)) ∈ O → s (t,0) = t := by
    intro t _
    exact congrArg Prod.fst (haxis t)
  obtain ⟨r0, hr0, hbound, hmono, hemb0⟩ :=
    exists_same_normal_closed_embedding hO haxisO hs hsaxis
  let r : ℝ := min r0 (min η T.radius)
  have hr : 0 < r := lt_min hr0 (lt_min hη T.radius_pos)
  have hrr0 : r ≤ r0 := min_le_left _ _
  have hrη : r ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hrradius : r ≤ T.radius := (min_le_right _ _).trans (min_le_right _ _)
  have hbox (z : ClosedArcTubeDomain r) :
      G ((z.1 : ℝ), (z.2 : Fin 3 → ℝ)) ∈ T.chart.source ∧ H ((z.1 : ℝ), (z.2 : Fin 3 → ℝ)) ∈ D := by
    have hv : ‖(z.2 : Fin 3 → ℝ)‖ ≤ r := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using z.2.property
    exact (hbound _ z.1.property _ (hv.trans hrr0)).1.1
  have hcont : Continuous (controlledTubeMap T G r) :=
    T.chart.toOpenPartialHomeomorph.continuousOn.comp_continuous
      (hG.continuous.comp (by fun_prop)) (fun z => (hbox z).1)
  have hinj : Injective (controlledTubeMap T G r) := by
    intro z w he
    have heG : G ((z.1 : ℝ), (z.2 : Fin 3 → ℝ)) = G ((w.1 : ℝ), (w.2 : Fin 3 → ℝ)) :=
      T.chart.toPartialEquiv.injOn (hbox z).1 (hbox w).1 he
    have hv : (z.2 : Fin 3 → ℝ) = (w.2 : Fin 3 → ℝ) :=
      (hnormal _).symm.trans ((congrArg Prod.snd heG).trans (hnormal _))
    have ht : (z.1 : ℝ) = (w.1 : ℝ) := by
      apply (hmono (z.2 : Fin 3 → ℝ) (by
        have hvz : ‖(z.2 : Fin 3 → ℝ)‖ ≤ r := by
          simpa only [Metric.mem_closedBall, dist_zero_right] using z.2.property
        exact hvz.trans hrr0)).injOn z.1.property w.1.property
      have he' := congrArg Prod.fst heG
      change s ((z.1 : ℝ), (z.2 : Fin 3 → ℝ)) = s ((w.1 : ℝ), (w.2 : Fin 3 → ℝ)) at he'
      simpa only [hv] using he'
    exact Prod.ext (Subtype.ext ht) (Subtype.ext hv)
  refine ⟨r, hr, hrradius, hbox, hcont.isClosedEmbedding hinj, ?_, ?_, ?_⟩
  · intro z ht0 ht1
    have hv : ‖(z.2 : Fin 3 → ℝ)‖ ≤ r := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using z.2.property
    have hzO := (hbound _ z.1.property _ (hv.trans hrr0)).1.2
    rcases hzO with hnear | hout
    · rcases hnear with hn0 | hn1
      · have htη : |(z.1 : ℝ)| < η := by
          rw [abs_of_pos ht0]
          exact hn0.trans_le hδη
        have hread0 := (hread _ _ (hv.trans hrη)).1 htη
        have hlt := hread0.2.trans_lt (hlow0 _ ⟨ht0, hn0.trans_le hδlow⟩)
        intro hzS
        exact not_lt_of_ge (hraw hzS) hlt
      · have htη : |(z.1 : ℝ)-1| < η := by
          rw [abs_of_neg (sub_neg.mpr ht1)]
          dsimp only [N, mem_ofPred_eq] at hn1
          linarith [hδη]
        have hread1 := (hread _ _ (hv.trans hrη)).2 htη
        have hlt := hread1.2.trans_lt (hlow1 _ ⟨by linarith [hδlow], ht1⟩)
        intro hzS
        exact not_lt_of_ge (hraw hzS) hlt
    · exact hout
  · intro v
    have hv : ‖(v : Fin 3 → ℝ)‖ ≤ η := by
      have hv' : ‖(v : Fin 3 → ℝ)‖ ≤ r := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using v.property
      exact hv'.trans hrη
    exact ⟨((hread 0 v hv).1 (by simpa using hη)).2.trans h0,
      ((hread 1 v hv).2 (by simpa using hη)).2.trans h1⟩

  · intro z
    have hv : ‖(z.2 : Fin 3 → ℝ)‖ ≤ r := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using z.2.property
    exact (hbound _ z.1.property _ (hv.trans hrr0)).2

end Poincare4D.WholeNeatTubeCompactControl
