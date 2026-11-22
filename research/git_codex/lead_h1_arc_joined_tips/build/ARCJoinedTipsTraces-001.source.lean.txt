import ARCJoinedTipsLocal
import Mathlib.Topology.Subpath
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric Filter
open scoped Manifold ContDiff ContinuousMap unitInterval
namespace Poincare4D.H1.Handle.H1I2.ARCTransport
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {X : Set (W U)} {A : ArcRequest X}

/-- The given path lifted pointwise to the same original stratum. -/
def liftedRequestPath (A : ArcRequest X) : Path (requestSource A) (requestTarget A) where
  toFun := fun t => ⟨A.path t,A.in_stratum ⟨t,rfl⟩⟩
  continuous_toFun := A.path.continuous.subtype_mk _
  source' := Subtype.ext A.path.source
  target' := Subtype.ext A.path.target

theorem liftedRequestPath_exterior (A : ArcRequest X) (t : unitInterval)
    (h0 : t ≠ 0) (h1 : t ≠ 1) : liftedRequestPath A t ∈ exterior A :=
  ⟨A.in_support ⟨t,rfl⟩,A.outside t h0 h1⟩

/-- Take the actual subpath at ordered, strictly interior times. -/
theorem liftedRequestPath_joined (A : ArcRequest X) (t u : unitInterval)
    (ht0 : 0 < t) (htu : t ≤ u) (hu1 : u < 1) :
    JoinedIn (exterior A) (liftedRequestPath A t) (liftedRequestPath A u) := by
  let γ := liftedRequestPath A
  refine ⟨γ.subpath t u,?_⟩
  intro s
  have hs : γ.subpath t u s ∈ range (γ.subpath t u) := ⟨s,rfl⟩
  rw [Path.range_subpath_of_le _ _ _ htu] at hs
  obtain ⟨r,hr,he⟩ := hs
  rw [← he]
  exact liftedRequestPath_exterior A r (ne_of_gt (ht0.trans_le hr.1)) (ne_of_lt (hr.2.trans_lt hu1))

/-- Affinely parametrize a continuous trace between ordered real parameters. -/
theorem joinedAlongInterval {M : Type*} [TopologicalSpace M] {S : Set M}
    (f : ℝ → M) {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hS : MapsTo f (Icc a b) S) : JoinedIn S (f a) (f b) := by
  let τ : ℝ → ℝ := fun t => a + (b - a) * t
  have hτ : Continuous τ := continuous_const.add (continuous_const.mul continuous_id)
  have hτI : MapsTo τ (Icc 0 1) (Icc a b) := by
    intro t ht
    have hba := sub_nonneg.mpr hab
    exact ⟨by dsimp [τ]; nlinarith [mul_nonneg hba ht.1],
      by dsimp [τ]; nlinarith [mul_nonneg hba (sub_nonneg.mpr ht.2)]⟩
  refine JoinedIn.ofLine (hf.comp hτ.continuousOn hτI) ?_ ?_ ?_
  · simp [τ]
  · change f (a+(b-a)*1) = f b
    congr 1
    ring
  · rintro _ ⟨t,ht,rfl⟩
    exact hS (hτI ht)

private theorem continuous_disk_line :
    Continuous (fun s : ℝ => (EuclideanSpace.single 0 s : Disk 1)) := by
  have he : (fun s : ℝ => (EuclideanSpace.single 0 s : Disk 1)) =
      fun s : ℝ => s • (EuclideanSpace.single 0 1 : Disk 1) := by
    funext s
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [EuclideanSpace.single]
  rw [he]
  exact continuous_id.smul continuous_const

/-- The actual one-dimensional trace of the supplied seed. -/
def seedTrace {N : NeatFrontier U X} (B : Seed N A) (s : ℝ) : St A :=
  B.core (EuclideanSpace.single 0 s)

theorem seedTrace_continuous {N : NeatFrontier U X} (B : Seed N A) :
    Continuous (seedTrace B) := by
  have h : Continuous B.core := Topology.IsInducing.subtypeVal.continuous_iff.mpr B.smooth.continuous
  exact h.comp continuous_disk_line

theorem seedTrace_source {N : NeatFrontier U X} (B : Seed N A) :
    seedTrace B (-1) = requestSource A := Subtype.ext B.start

theorem seedTrace_tip {N : NeatFrontier U X} (B : Seed N A) :
    seedTrace B 1 = B.tip := rfl

theorem seedTrace_exterior {N : NeatFrontier U X} (B : Seed N A) {s : ℝ}
    (hs₀ : -1 < s) (hs₁ : s ≤ 1) : seedTrace B s ∈ exterior A := by
  let d : Disk 1 := EuclideanSpace.single 0 s
  have hdom : coreDom A.placement 1 = closedBall 0 1 := by
    cases h : A.placement with
    | interior => rfl
    | half t => rfl
    | mixed t => exact (A.not_mixed t h).elim
  have hd : d ∈ coreDom A.placement 1 := by
    rw [hdom,mem_closedBall_zero_iff]
    change ‖(EuclideanSpace.single 0 s : Disk 1)‖ ≤ 1
    rw [show (EuclideanSpace.single 0 s : Disk 1) = PiLp.single 2 0 s from rfl,
      PiLp.norm_single,Real.norm_eq_abs]
    exact abs_le.mpr ⟨hs₀.le,hs₁⟩
  have hne : d ≠ left := by
    intro he
    have hh := congrArg (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) he
    have he' : s = -1 := by simpa [d,left] using hh
    exact (ne_of_gt hs₀) he'
  exact ⟨B.support ⟨d,hd,rfl⟩,B.outside d hd hne⟩

theorem seedTip_joined_trace {N : NeatFrontier U X} (B : Seed N A) {s : ℝ}
    (hs₀ : -1 < s) (hs₁ : s ≤ 1) :
    JoinedIn (exterior A) B.tip (seedTrace B s) := by
  have h := joinedAlongInterval (seedTrace B) hs₁ (seedTrace_continuous B).continuousOn
    (fun _ ht => seedTrace_exterior B (hs₀.trans_le ht.1) ht.2)
  rw [seedTrace_tip] at h
  exact h.symm

/-- The supplied target axis is continuous on its original chart interval. -/
theorem supplied_axis_continuousOn {N : NeatFrontier U X} (C : TargetCollar N A) :
    ContinuousOn C.axis (Ioo (-C.ε) (5*C.ε)) := by
  have h : Continuous (fun t : ℝ => ((0,t) : EuclideanSpace ℝ (Fin C.dim) × ℝ)) :=
    continuous_const.prodMk continuous_id
  exact C.chart.symm.continuousOn.comp h.continuousOn C.axis_in

theorem supplied_axis_target {N : NeatFrontier U X} (C : TargetCollar N A) :
    C.axis 0 = requestTarget A := Subtype.ext C.center

theorem supplied_axis_profile {N : NeatFrontier U X} (C : TargetCollar N A) {s : ℝ}
    (hs : s ∈ Icc 0 (3*C.ε)) :
    N.ρ (C.axis s).val = N.c-s ∧ (C.axis s).val ∈ A.support ∧
      (0 < s → C.axis s ∈ exterior A) := by
  have hs₄ : s ≤ 4*C.ε := by linarith [hs.2,C.positive]
  have hI : s ∈ Icc 0 (4*C.ε) := ⟨hs.1,hs₄⟩
  exact ⟨C.level s hI,C.support s hI,fun h => ⟨C.support s hI,C.exterior s ⟨h,hs₄⟩⟩⟩

theorem supplied_axis_exterior {N : NeatFrontier U X} (C : TargetCollar N A) {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s ≤ 3*C.ε) : C.axis s ∈ exterior A :=
  (supplied_axis_profile C ⟨hs₀.le,hs₁⟩).2.2 hs₀

theorem supplied_axis_joined_tip {N : NeatFrontier U X} (C : TargetCollar N A) {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s ≤ 3*C.ε) :
    JoinedIn (exterior A) (C.axis s) (C.axis (3*C.ε)) :=
  joinedAlongInterval C.axis hs₁
    ((supplied_axis_continuousOn C).mono (fun t ht =>
      ⟨by linarith [ht.1,C.positive],by linarith [ht.2,C.positive]⟩))
    (fun _ ht => supplied_axis_exterior C (hs₀.trans_le ht.1) ht.2)
end Poincare4D.H1.Handle.H1I2.ARCTransport
