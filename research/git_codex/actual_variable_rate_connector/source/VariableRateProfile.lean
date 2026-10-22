import VariableRateClock

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff Classical
namespace Poincare4D.VariableRateProfile
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap MonotoneConnectorTargets ProtectedConnectorTargets
open RegularLevelSmoothTransport LevelPathTargets VariableRateTargets VariableRateSpeedTargets InteriorCorridorField
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

theorem modelSpeed_smooth (D₀ : OriginalMorseData U g f₀ f₁)
    {X : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x}
    (hX : ContMDiff nativeModel nativeModel.tangent ∞ (fun x=>(⟨x,X x⟩ : TangentBundle nativeModel _))) :
    ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ (modelSpeed g X) :=
  ((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ,ℝ)).comp
    ((D₀.smooth.contMDiff_tangentMap (by simp)).comp hX)).neg

theorem positive_blend {p u : ℝ} (hp : p∈Icc 0 1) (hu : 0<u) :
    0<p*u+(1-p)*1 := by
  rcases lt_or_eq_of_le hp.2 with h | h
  · have h1 := mul_nonneg hp.1 hu.le
    linarith
  · simp only [h,one_mul,sub_self,zero_mul,add_zero]
    exact hu

theorem real_buffer (K L : Set ℝ) (hK : IsCompact K) (hL : IsOpen L) (hKL : K⊆L) :
    ∃B : Set ℝ,IsCompact B ∧ K⊆interior B ∧ B⊆L := by
  obtain ⟨beta,hs,hb,hone,hc,hsub⟩ := NativeRelativeCriticalSwap.NativeLocalRateCutoff.exists_compact_cutoff
    𝓘(ℝ,ℝ) K L hK hL hKL
  refine ⟨tsupport beta,hc,?_,hsub⟩
  intro x hx
  apply mem_interior_iff_mem_nhds.mpr
  have hn : beta x≠0 := by rw [hone x hx];norm_num
  have he : ∀ᶠy in 𝓝 x,beta y≠0 := hs.continuous.continuousAt.eventually_ne hn
  filter_upwards [he] with y hy
  exact subset_tsupport beta hy

/-- Literal positive smooth speed interpolation. It equals each arbitrary
ORIGINAL speed on a full open endpoint-height room and is1 off a compact set. -/
theorem exists_speed_profile (D₀ : OriginalMorseData U g f₀ f₁)
    {l h a b c delta0 : ℝ} (B : SmoothRegularFlow U g l h)
    {alpha : ℝ→CappedCylinder (U:Set P)} {x0 x1 : CappedCylinder (U:Set P)}
    (D : DerivedConnector B a b c delta0 alpha x0 x1)
    {X0 X1 : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x}
    {H0 H1 : Set (CappedCylinder (U:Set P))}
    (hp : RatePlacement B a b c x0 x1 X0 X1 H0 H1) :
    Nonempty (SpeedProfile g a b (connectorCurve B a b c alpha) X0 X1 H0 H1) := by
  let gamma0 := connectorCurve B a b c alpha
  let r0 : ℝ→ℝ := fun u=>modelSpeed g X0 (gamma0 u)
  let r1 : ℝ→ℝ := fun u=>modelSpeed g X1 (gamma0 u)
  have hr0 : ContDiff ℝ ∞ r0 := ((modelSpeed_smooth D₀ hp.smooth0).comp D.smooth).contDiff
  have hr1 : ContDiff ℝ ∞ r1 := ((modelSpeed_smooth D₀ hp.smooth1).comp D.smooth).contDiff
  let L0 := (gamma0 ⁻¹' H0∩r0 ⁻¹' Ioi (0:ℝ))∩Iio (a+plateauWidth a b)
  let L1 := (gamma0 ⁻¹' H1∩r1 ⁻¹' Ioi (0:ℝ))∩Ioi (b-plateauWidth a b)
  have ho0 : IsOpen L0 := ((hp.open0.preimage D.smooth.continuous).inter
    (isOpen_Ioi.preimage hr0.continuous)).inter isOpen_Iio
  have ho1 : IsOpen L1 := ((hp.open1.preimage D.smooth.continuous).inter
    (isOpen_Ioi.preimage hr1.continuous)).inter isOpen_Ioi
  have haH : gamma0 a∈H0 := by
    rw [show gamma0 a=B.flow x0 (c-a) from D.endpoint0 a (by linarith [D.width])]
    exact hp.contains0
  have hbH : gamma0 b∈H1 := by
    rw [show gamma0 b=B.flow x1 (c-b) from D.endpoint1 b (by linarith [D.width])]
    exact hp.contains1
  have haL : a∈L0 := ⟨⟨haH,hp.positive0 _ haH⟩,by change a<a+plateauWidth a b;linarith [D.width]⟩
  have hbL : b∈L1 := ⟨⟨hbH,hp.positive1 _ hbH⟩,by change b-plateauWidth a b<b;linarith [D.width]⟩
  have hdis : Disjoint L0 L1 := by
    apply disjoint_left.mpr
    intro u hu hv
    have h0 : u<a+plateauWidth a b := hu.2
    have h1 : b-plateauWidth a b<u := hv.2
    linarith [D.short]
  obtain ⟨B0,hB0,hKB0,hB0L⟩ := real_buffer {a} L0 isCompact_singleton ho0 (singleton_subset_iff.mpr haL)
  obtain ⟨B1,hB1,hKB1,hB1L⟩ := real_buffer {b} L1 isCompact_singleton ho1 (singleton_subset_iff.mpr hbL)
  obtain ⟨p0,hp0,hp0b,hp0one,hp0c,hp0L⟩ := NativeRelativeCriticalSwap.NativeLocalRateCutoff.exists_compact_cutoff
    𝓘(ℝ,ℝ) B0 L0 hB0 ho0 hB0L
  obtain ⟨p1,hp1,hp1b,hp1one,hp1c,hp1L⟩ := NativeRelativeCriticalSwap.NativeLocalRateCutoff.exists_compact_cutoff
    𝓘(ℝ,ℝ) B1 L1 hB1 ho1 hB1L
  have hz1 : ∀u∈L0,p1 u=0 := by
    intro u hu
    apply image_eq_zero_of_notMem_tsupport
    intro hv
    exact disjoint_left.mp hdis hu (hp1L hv)
  have hz0 : ∀u∈L1,p0 u=0 := by
    intro u hu
    apply image_eq_zero_of_notMem_tsupport
    intro hv
    exact disjoint_left.mp hdis (hp0L hv) hu
  let v : ℝ→ℝ := fun u=>p0 u*r0 u+p1 u*r1 u+(1-p0 u-p1 u)
  have hv : ContDiff ℝ ∞ v := ((hp0.contDiff.mul hr0).add (hp1.contDiff.mul hr1)).add
    ((contDiff_const.sub hp0.contDiff).sub hp1.contDiff)
  have hvp : ∀u,0<v u := by
    intro u
    dsimp [v]
    by_cases h0 : p0 u=0
    · rw [h0]
      by_cases h1 : p1 u=0
      · simp [h1]
      · simpa using positive_blend (hp1b u) (hp1L (subset_tsupport p1 h1)).1.2
    · have hL := hp0L (subset_tsupport p0 h0)
      rw [hz1 u hL]
      simpa using positive_blend (hp0b u) hL.1.2
  let C := tsupport p0∪tsupport p1
  have hC : IsCompact C := hp0c.union hp1c
  have hsup : tsupport (fun u=>v u-1)⊆C := by
    apply closure_minimal ?_ hC.isClosed
    intro u hu
    by_contra hnot
    have h0 : p0 u=0 := image_eq_zero_of_notMem_tsupport (fun h=>hnot (Or.inl h))
    have h1 : p1 u=0 := image_eq_zero_of_notMem_tsupport (fun h=>hnot (Or.inr h))
    exact hu (by dsimp [v];rw [h0,h1];ring)
  exact ⟨{
    speed := v
    smooth := hv
    positive := hvp
    compact := hC.of_isClosed_subset (isClosed_tsupport _) hsup
    E0 := interior B0
    open0 := isOpen_interior
    contains0 := hKB0 (mem_singleton a)
    room0 := fun u hu=>⟨(hB0L (interior_subset hu)).1.1,(hB0L (interior_subset hu)).2⟩
    matches0 := by
      intro u hu
      change v u=r0 u
      dsimp [v]
      rw [hp0one u (interior_subset hu),hz1 u (hB0L (interior_subset hu))]
      ring
    E1 := interior B1
    open1 := isOpen_interior
    contains1 := hKB1 (mem_singleton b)
    room1 := fun u hu=>⟨(hB1L (interior_subset hu)).1.1,(hB1L (interior_subset hu)).2⟩
    matches1 := by
      intro u hu
      change v u=r1 u
      dsimp [v]
      rw [hp1one u (interior_subset hu),hz0 u (hB1L (interior_subset hu))]
      ring }⟩

#print axioms exists_speed_profile
end Poincare4D.VariableRateProfile
