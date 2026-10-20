import NativeTimeInverse
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualOpenHalfhandleFootPairChart
open NativeArcNormalLift ManifoldArcRealization ActualWholeHalfhandleAmbientFeet
  NativeSmoothEndCollar

/-- Affine height normalization fixes the entire old foot, while making the
physical height affine in the new real time on the resulting whole open chart. -/
def normalizedHeight (f : ArcEndParameters → ℝ) (c a d : ℝ) (z : ArcEndParameters) : ℝ :=
  c + (f z-a)/d

theorem normalizedHeight_smoothOn {O : Set ArcEndParameters}
    {f : ArcEndParameters → ℝ} (hf : ContMDiffOn arcEndModel 𝓘(ℝ,ℝ) ∞ f O)
    (c a d : ℝ) : ContMDiffOn arcEndModel 𝓘(ℝ,ℝ) ∞ (normalizedHeight f c a d) O :=
  contMDiffOn_const.add ((hf.sub contMDiffOn_const).div_const d)

theorem normalizedHeight_time_derivative {O : Set ArcEndParameters} (hO : IsOpen O)
    {f : ArcEndParameters → ℝ} (hf : ContMDiffOn arcEndModel 𝓘(ℝ,ℝ) ∞ f O)
    {z : ArcEndParameters} (hz : z ∈ O) (c a d : ℝ) (hd : d ≠ 0)
    (hderiv : timeDerivative f z=d) :
    timeDerivative (normalizedHeight f c a d) z=1 := by
  have hg : HasDerivAt (fun t => f (realTimeSlice z t)) d z.1.1 := by
    have h := ((realTimeSlice_contDiffAt hO hf hz).differentiableAt (by simp)).hasDerivAt
    simpa only [← hderiv, timeDerivative] using h
  have hn := ((hg.sub_const a).div_const d).const_add c
  simpa only [normalizedHeight,timeDerivative,div_self hd] using hn.deriv

/-- Compact fixed-foot injectivity glues the genuinely native local inverses.
The source remains OPEN in all native parameters, rather than being a closed
normal disk or a truncated roof. -/
theorem exists_compact_foot_straightening
    {O : Set ArcEndParameters} (hO : IsOpen O) {f : ArcEndParameters → ℝ}
    (hf : ContMDiffOn arcEndModel 𝓘(ℝ,ℝ) ∞ f O)
    (r : ℝ) (hr : 0 ≤ r) (c a d : ℝ) (hd : d ≠ 0)
    (hfoot : ∀ y : FootParameters r, footAmbient c y ∈ O)
    (hheight : ∀ y : FootParameters r, f (footAmbient c y)=a)
    (hderiv : ∀ y : FootParameters r, timeDerivative f (footAmbient c y)=d) :
    ∃ Θ : PartialDiffeomorph arcEndModel arcEndModel ArcEndParameters ArcEndParameters ∞,
      (∀ y : FootParameters r, footAmbient c y ∈ Θ.source ∧ Θ (footAmbient c y)=footAmbient c y) ∧
      Θ.source ⊆ O ∧
      ∀ z, Θ z=timeChange (normalizedHeight f c a d) z := by
  let N := normalizedHeight f c a d
  let K : Set ArcEndParameters := range (footAmbient c : FootParameters r → ArcEndParameters)
  have hcont : Continuous (footAmbient c : FootParameters r → ArcEndParameters) := by
    unfold footAmbient
    exact (continuous_const.prodMk (continuous_subtype_val.comp continuous_fst)).prodMk
      (halfClock_continuous.comp continuous_snd)
  have hK : IsCompact K := isCompact_range hcont
  have hne : K.Nonempty := by
    let v : Metric.closedBall (0:Fin 3 → ℝ) r := ⟨0,by simpa using hr⟩
    exact ⟨footAmbient c (v,0),mem_range_self (v,0)⟩
  have hfix (y : FootParameters r) : timeChange N (footAmbient c y)=footAmbient c y := by
    change ((c + (f (footAmbient c y)-a)/d,(y.1:Fin 3 → ℝ)),halfClock y.2) = footAmbient c y
    rw [hheight y]
    simp [footAmbient]
  have hlocal : IsLocalDiffeomorphOn arcEndModel arcEndModel ∞ (timeChange N) K := by
    rintro ⟨z,⟨y,rfl⟩⟩
    apply isLocalDiffeomorphAt_time_change hO (normalizedHeight_smoothOn hf c a d) (hfoot y)
    · change (1/2:ℝ) * (y.2:ℝ) < 1
      linarith [y.2.property.2]
    · rw [normalizedHeight_time_derivative hO hf (hfoot y) c a d hd (hderiv y)]
      norm_num
  have hinj : InjOn (timeChange N) K := by
    rintro _ ⟨y,rfl⟩ _ ⟨w,rfl⟩ heq
    simpa only [hfix] using heq
  obtain ⟨Θ,hKΘ,hΘ⟩ :=
    DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_isCompact hlocal hK hne hinj
  let Ξ := DifferentialGeometry.Topology.PartialDiffeomorph.restrict Θ O hO
  refine ⟨Ξ,?_,fun _ hz => hz.2,?_⟩
  · intro y
    refine ⟨⟨hKΘ (mem_range_self y),hfoot y⟩,?_⟩
    change Θ (footAmbient c y)=footAmbient c y
    rw [hΘ]
    exact hfix y
  · intro z
    change Θ z=timeChange N z
    rw [hΘ]

/-- Every inverse label law follows from the actual partial inverse identity. -/
theorem straightening_inverse_labels
    (Θ : PartialDiffeomorph arcEndModel arcEndModel ArcEndParameters ArcEndParameters ∞)
    {N : ArcEndParameters → ℝ} (hΘ : ∀ z, Θ z=timeChange N z)
    (z : ArcEndParameters) (hz : z ∈ Θ.target) :
    (Θ.symm z).1.2=z.1.2 ∧ (Θ.symm z).2=z.2 := by
  have h := (hΘ (Θ.symm z)).symm.trans (Θ.right_inv hz)
  constructor
  · simpa only [timeChange] using congrArg (fun w : ArcEndParameters => w.1.2) h
  · simpa only [timeChange] using congrArg (fun w : ArcEndParameters => w.2) h

end Poincare4D.ActualOpenHalfhandleFootPairChart
