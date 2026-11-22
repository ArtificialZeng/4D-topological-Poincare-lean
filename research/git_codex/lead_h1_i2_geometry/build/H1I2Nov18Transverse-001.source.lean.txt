import H1I2Nov18Batch
import HLFMain
import HTPFlow
import CompactFlowLocalization

noncomputable section
open Set Function Topology Filter Metric TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open DifferentialGeometry.Analysis.ODE RegularLevelArcTransversality
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The native compactly supported flow makes a smooth side curve transverse
to the level. A sufficiently small common time keeps the entire curve in
its prescribed open set and preserves both old-side endpoint connections. -/
theorem transverse_side_curve {X B : Set (W U)} (N : NeatFrontier U X)
    (hB : IsOpen B) (s : Side) (γ : ℝ → W U)
    (hγ : ContMDiff 𝓘(ℝ) nativeModel ∞ γ)
    (hBγ : ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ B ∩ sideSet U s)
    (hι : InjOn γ (Icc (0:ℝ) 1)) (hp : N.c < N.ρ (γ 0)) (hq : N.c < N.ρ (γ 1)) :
    ∃ η : ℝ → W U,
      ContMDiff 𝓘(ℝ) nativeModel ∞ η ∧
      (∀ t ∈ Icc (0:ℝ) 1, η t ∈ B ∩ sideSet U s) ∧
      InjOn η (Icc (0:ℝ) 1) ∧
      (∀ t ∈ Icc (0:ℝ) 1, N.ρ (η t) = N.c → deriv (N.ρ ∘ η) t ≠ 0) ∧
      JoinedIn (X ∩ (B ∩ sideSet U s)) (γ 0) (η 0) ∧
      JoinedIn (X ∩ (B ∩ sideSet U s)) (γ 1) (η 1) := by
  let K := γ '' (Icc (0:ℝ) 1 ∩ (N.ρ ∘ γ) ⁻¹' {N.c})
  have hK : IsCompact K := (isCompact_Icc.inter_right
    (isClosed_singleton.preimage (N.smooth.continuous.comp hγ.continuous))).image hγ.continuous
  have hLevel : K ⊆ {w | N.ρ w = N.c} := by
    rintro _ ⟨t,⟨ht,hl⟩,rfl⟩
    exact mem_singleton_iff.mp hl
  obtain ⟨F⟩ := ha_levelFieldTarget_holds X N K hK hLevel
  obtain ⟨Φ,hzero,hcurve,hgroup,hstrata,_,_,hΦ⟩ :=
    ha_flowRegularityTarget_holds F.V F.smooth F.tangent F.compact
  have hc : Continuous (fun z : ℝ × W U => Φ z.2 z.1) := hΦ.continuous
  obtain ⟨δ,hδ,hlocal⟩ := exists_uniform_level_flow_localization Φ hc hzero N.ρ
    N.smooth.continuous γ hγ.continuous N.c F.N0_open (fun t ht hs =>
      F.K_sub ⟨t,⟨ht,hs⟩,rfl⟩)
  have hc2 : Continuous (fun z : ℝ × ℝ => Φ (γ z.2) z.1) :=
    hc.comp (continuous_fst.prodMk (hγ.continuous.comp continuous_snd))
  have hclose : ∀ᶠ τ : ℝ in 𝓝 0, ∀ t ∈ Icc (0:ℝ) 1, Φ (γ t) τ ∈ B :=
    isCompact_Icc.eventually_forall_of_forall_eventually (fun t ht => by
      apply (hB.preimage hc2).mem_nhds
      change Φ (γ t) 0 ∈ B
      rw [hzero]
      exact (hBγ t ht).1)
  have hpq : ∀ t ∈ ({0,1} : Set ℝ), N.c < N.ρ (γ t) := by
    intro t ht
    rcases ht with ht | ht
    · exact ht.symm ▸ hp
    · have ht' : t = 1 := mem_singleton_iff.mp ht
      exact ht'.symm ▸ hq
  have hEnds : ∀ᶠ τ : ℝ in 𝓝 0, ∀ t ∈ ({0,1} : Set ℝ), N.c < N.ρ (Φ (γ t) τ) :=
    ((isCompact_singleton : IsCompact ({1} : Set ℝ)).insert 0).eventually_forall_of_forall_eventually
      (fun t ht => by
        apply ((isOpen_Ioi : IsOpen (Ioi N.c)).preimage (N.smooth.continuous.comp hc2)).mem_nhds
        change N.c < N.ρ (Φ (γ t) 0)
        rw [hzero]
        exact hpq t ht)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hclose.and hEnds)
  have hsmooth : ContDiff ℝ ∞ (N.ρ ∘ γ) := (N.smooth.comp hγ).contDiff
  obtain ⟨b,hb,hregular⟩ := exists_close_scalar_regular_value
    (hsmooth.differentiable (by simp)) N.c (lt_min (half_pos hδ) hε)
  let τ := N.c - b
  have hτ : |τ| < min (δ/2) ε := by simpa only [τ,abs_sub_comm] using hb
  have hτδ : |τ| < δ/2 := hτ.trans_le (min_le_left _ _)
  have hτε : |τ| < ε := hτ.trans_le (min_le_right _ _)
  let η : ℝ → W U := fun t => Φ (γ t) τ
  have hη : ContMDiff 𝓘(ℝ) nativeModel ∞ η := hΦ.comp (contMDiff_const.prodMk hγ)
  have hstay (u : ℝ) (hu : |u| < ε) := hball (show u ∈ ball 0 ε by
    simpa only [mem_ball,Real.dist_eq,sub_zero] using hu)
  have endpoint_path (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (htEnds : t ∈ ({0,1} : Set ℝ)) :
      JoinedIn (X ∩ (B ∩ sideSet U s)) (γ t) (η t) := by
    let f : ℝ → W U := fun r => Φ (γ t) (τ*r)
    have hf : Continuous f := hc.comp ((continuous_const.mul continuous_id).prodMk continuous_const)
    apply JoinedIn.ofLine hf.continuousOn
    · simp [f,hzero]
    · simp [f,η]
    · rintro w ⟨v,hv,rfl⟩
      have hv0 : 0 ≤ v := hv.1
      have hv1 : v ≤ 1 := hv.2
      have hbnd : |τ*v| < ε := by
        rw [abs_mul,abs_of_nonneg hv0]
        exact (mul_le_of_le_one_right (abs_nonneg τ) hv1).trans_lt hτε
      refine ⟨?_,(hstay _ hbnd).1 _ ht,(hstrata _ _ _).mpr (hBγ t ht).2⟩
      exact (Set.ext_iff.mp N.eq _).mpr ((hstay _ hbnd).2 t htEnds).le
  refine ⟨η,hη,fun t ht => ⟨(hstay τ hτε).1 t ht,(hstrata _ _ _).mpr (hBγ t ht).2⟩,?_,?_,
    endpoint_path 0 (by simp) (by simp),endpoint_path 1 (by simp) (by simp)⟩
  · intro t ht u hu he
    apply hι ht hu
    have hi (w : W U) : Φ (Φ w τ) (-τ) = w := by rw [← hgroup,neg_add_cancel,hzero]
    simpa only [η,hi] using congrArg (fun w => Φ w (-τ)) he
  · intro t ht hs
    have hinside (u : ℝ) (hu : u ∈ Icc (-(δ/2)) (δ/2)) :
        Φ (γ t) u ∈ F.N0 :=
      hlocal τ u (hτδ.trans (half_lt_self hδ)) ((abs_le.mpr hu).trans_lt (half_lt_self hδ)) t ht hs
    have hcont : Continuous (fun z : ℝ × ℝ => Φ (γ z.1) z.2) :=
      hc.comp (continuous_snd.prodMk (hγ.continuous.comp continuous_fst))
    have hnear : ∀ᶠ r in 𝓝 t, ∀ u ∈ Icc (-(δ/2)) (δ/2), Φ (γ r) u ∈ F.N0 :=
      isCompact_Icc.eventually_forall_of_forall_eventually
        (fun u hu => (F.N0_open.preimage hcont).mem_nhds (hinside u hu))
    have hgerm : (N.ρ ∘ η) =ᶠ[𝓝 t] (fun r => (N.ρ ∘ γ) r + τ) := by
      filter_upwards [hnear] with r hr
      have ha := ha_flow_affine (hcurve (γ r)) N.ρ
        (fun w _ => N.smooth.mdifferentiableAt (by simp))
        (fun u hu => hr u ⟨hu.1.le,hu.2.le⟩) F.rate τ (abs_lt.mp hτδ)
      change N.ρ (Φ (γ r) τ) = N.ρ (γ r) + τ
      simpa only [hzero,one_mul] using ha
    have heq := hgerm.eq_of_nhds
    change N.ρ (η t) = N.ρ (γ t) + τ at heq
    have htReg : (N.ρ ∘ γ) t = b := by
      change N.ρ (γ t) = b
      dsimp [τ] at heq
      linarith
    rw [hgerm.deriv_eq,deriv_add_const]
    exact hregular t htReg
end Poincare4D.H1.Handle.H1I2
