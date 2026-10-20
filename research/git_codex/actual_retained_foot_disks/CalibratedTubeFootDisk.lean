import LocalSameTubeLevelCalibration

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualRetainedFootDisks
open ManifoldArcRealization RegularEmbeddedArcTube LocalSameTubeLevelCalibration

abbrev NormalFootBall (r : ℝ) := Metric.closedBall (0 : Fin 3 → ℝ) r

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

/-- Literal map from the original normal labels, through the produced
same-tube calibration and the SAME original tube chart. -/
def calibratedFootMap {D : Set M} {p q : M} (T : RegularArcTube D p q)
    (Ψ : PartialDiffeomorph ArcModel ArcModel ArcParameters ArcParameters ∞)
    (t₀ r : ℝ) (v : NormalFootBall r) : M := T.chart (Ψ (t₀, (v : Fin 3 → ℝ)))

/-- A small closed normal disk of the given tube; its map is the literal
composition above, rather than an independently selected level chart. -/
structure CalibratedFootDisk {D : Set M} {p q : M} (T : RegularArcTube D p q)
    (f : M → ℝ) (a t₀ : ℝ) (V : Set M) where
  calibration : PartialDiffeomorph ArcModel ArcModel ArcParameters ArcParameters ∞
  radius : ℝ
  radius_pos : 0 < radius
  radius_le : radius ≤ T.radius
  source : ∀ v : NormalFootBall radius, (t₀, (v : Fin 3 → ℝ)) ∈ calibration.source
  old_source : ∀ v : NormalFootBall radius,
    calibration (t₀, (v : Fin 3 → ℝ)) ∈ T.chart.source
  normal_labels : ∀ v : NormalFootBall radius,
    (calibration (t₀, (v : Fin 3 → ℝ))).2 = (v : Fin 3 → ℝ)
  axis : calibration (t₀, 0) = (t₀, 0)
  level : ∀ v : NormalFootBall radius,
    f (calibratedFootMap T calibration t₀ radius v) = a
  image_mem : ∀ v : NormalFootBall radius,
    calibratedFootMap T calibration t₀ radius v ∈ V
  embedding : IsClosedEmbedding (calibratedFootMap T calibration t₀ radius)

def CalibratedFootDisk.map {D : Set M} {p q : M} {T : RegularArcTube D p q}
    {f : M → ℝ} {a t₀ : ℝ} {V : Set M} (B : CalibratedFootDisk T f a t₀ V) :
    NormalFootBall B.radius → M := calibratedFootMap T B.calibration t₀ B.radius

def CalibratedFootDisk.zero {D : Set M} {p q : M} {T : RegularArcTube D p q}
    {f : M → ℝ} {a t₀ : ℝ} {V : Set M} (B : CalibratedFootDisk T f a t₀ V) :
    NormalFootBall B.radius := ⟨0, Metric.mem_closedBall_self B.radius_pos.le⟩

@[simp] theorem CalibratedFootDisk.map_zero {D : Set M} {p q : M}
    {T : RegularArcTube D p q} {f : M → ℝ} {a t₀ : ℝ} {V : Set M}
    (B : CalibratedFootDisk T f a t₀ V) : B.map B.zero = T.center t₀ := by
  change T.chart (B.calibration (t₀,0)) = T.center t₀
  rw [B.axis, T.axis]

/-- Produce the actual same-normal-label foot disk in any prescribed open
neighborhood. The positive radius, calibration, map and embedding are outputs. -/
theorem exists_calibrated_foot_disk
    {D : Set M} {p q : M} (T : RegularArcTube D p q)
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) ∞ f)
    (a t₀ : ℝ) (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hlevel : f (T.center t₀) = a)
    (htrans : deriv (fun t => f (T.center t)) t₀ ≠ 0)
    {V : Set M} (hV : IsOpen V) (hfoot : T.center t₀ ∈ V) :
    Nonempty (CalibratedFootDisk T f a t₀ V) := by
  obtain ⟨Ψ, hx, hlaws, ε, hε, r₀, hr₀, hrect, haxis⟩ :=
    exists_local_same_tube_level_calibration T hf t₀ ht₀ htrans
  have haxis₀ : Ψ (t₀, 0) = (t₀, 0) := haxis t₀ (by simpa using hε)
  have hΨ : ContinuousAt Ψ (t₀, 0) :=
    Ψ.toOpenPartialHomeomorph.continuousOn.continuousAt (Ψ.open_source.mem_nhds hx)
  have hχ : ContinuousAt T.chart (Ψ (t₀, 0)) :=
    T.chart.toOpenPartialHomeomorph.continuousOn.continuousAt
      (T.chart.open_source.mem_nhds (hlaws _ hx).1)
  have hc : ContinuousAt (fun z : ArcParameters => T.chart (Ψ z)) (t₀, 0) :=
    hχ.comp hΨ
  have hcenter : T.chart (Ψ (t₀, 0)) ∈ V := by rwa [haxis₀, T.axis]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (Ψ.open_source.mem_nhds hx) (hc.preimage_mem_nhds (hV.mem_nhds hcenter)))
  let r : ℝ := min T.radius (δ/2)
  have hr : 0 < r := lt_min T.radius_pos (half_pos hδ)
  have hsmall (v : NormalFootBall r) :
      (t₀, (v : Fin 3 → ℝ)) ∈ Ψ.source ∧ T.chart (Ψ (t₀, (v : Fin 3 → ℝ))) ∈ V := by
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_self, abs_zero,
      dist_zero_right]
    have hv : ‖(v : Fin 3 → ℝ)‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using v.property
    exact max_lt (by linarith) (hv.trans_lt ((min_le_right _ _).trans_lt (by linarith)))
  have hsrc (v : NormalFootBall r) : (t₀, (v : Fin 3 → ℝ)) ∈ Ψ.source := (hsmall v).1
  have hold (v : NormalFootBall r) : Ψ (t₀, (v : Fin 3 → ℝ)) ∈ T.chart.source :=
    (hlaws _ (hsrc v)).1
  have hnormal (v : NormalFootBall r) :
      (Ψ (t₀, (v : Fin 3 → ℝ))).2 = (v : Fin 3 → ℝ) := (hlaws _ (hsrc v)).2.1
  have hcont : Continuous (calibratedFootMap T Ψ t₀ r) := by
    apply T.chart.toOpenPartialHomeomorph.continuousOn.comp_continuous
    · exact Ψ.toOpenPartialHomeomorph.continuousOn.comp_continuous
        (continuous_const.prodMk continuous_subtype_val) hsrc
    · exact hold
  have hemb : IsClosedEmbedding (calibratedFootMap T Ψ t₀ r) := by
    apply hcont.isClosedEmbedding
    intro v w he
    have he' : Ψ (t₀, (v : Fin 3 → ℝ)) = Ψ (t₀, (w : Fin 3 → ℝ)) :=
      (T.chart.left_inv (hold v)).symm.trans
        ((congrArg T.chart.symm he).trans (T.chart.left_inv (hold w)))
    apply Subtype.ext
    exact (hnormal v).symm.trans ((congrArg Prod.snd he').trans (hnormal w))
  refine ⟨⟨Ψ, r, hr, min_le_left _ _, hsrc, hold, hnormal, haxis₀, ?_, ?_, hemb⟩⟩
  · intro v
    exact (hlaws _ (hsrc v)).2.2.trans hlevel
  · intro v
    exact (hsmall v).2

end Poincare4D.ActualRetainedFootDisks
