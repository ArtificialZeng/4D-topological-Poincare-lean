import NoncompactNormalDiskClearing
import ManifoldPiecewiseExitArc

/-! One actual clearing step in a general four-manifold, starting from a
continuous auxiliary disk smooth away from finitely many corners. The clean
exit arc and its source half-plane chart are constructed from the original
disk; the same source normalization reparametrizes the exit sheet. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Poincare4D.ManifoldArcRealization.Noncompact
open Set Filter Metric Topology
open Poincare4D.CleanArcRealization Poincare4D.CoreReembedding
open Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement
open ActualArcCassonTransport CleanDiskExitArc
open scoped ContDiff Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H' M : Type*} [TopologicalSpace H'] [TopologicalSpace M] [ChartedSpace H' M]
variable {J : ModelWithCorners ℝ E H'}
variable {H N : Type*} [TopologicalSpace H] [TopologicalSpace N] [T2Space N]
  [ChartedSpace H N] {I : ModelWithCorners ℝ ℂ H}
variable [T2Space M] [CompactlyCoherentSpace M]

/-- A genuine finite-corner disk and the two original local surface germs
produce the whole-source proper regular move, its complete auxiliary-disk
deletion, and final finite normal-crossing data. The source model may have
boundary. Only the original central arc must avoid the protected closed set;
the entire moving trace is then constructed in its complement. -/
theorem exists_manifold_protected_unit_disk_clearing
    [FiniteDimensional ℝ E] [J.Boundaryless] [IsManifold J ∞ M] 
    (hdim : Module.finrank ℝ E=4)
    (metric : DifferentialGeometry.SmoothRiemannianMetric J M)
    (δ : ℂ → M) (hδcont : ContinuousOn δ (closedBall (0 : ℂ) 1))
    (Eδ : Set ℂ) (hEδ : Eδ.Finite) (hδ : ContMDiffOn 𝓘(ℝ,ℂ) J ∞ δ Eδᶜ)
    (hδimm : ∀ z,‖z‖≤1 → z∉Eδ → Function.Injective (mfderiv 𝓘(ℝ,ℂ) J δ z))
    (hδunique : ∀ z,‖z‖≤1 → z∉Eδ → ∀ w,‖w‖≤1 → δ w=δ z → w=z)
    (p q : ℂ) (hp : ‖p‖<1) (hq : ‖q‖=1) (hpE : p∉Eδ) (hqE : q∉Eδ)
    (f₀ f₁ : ℂ → M) (U₀ U₁ : Set ℂ) (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    (hU₀0 : (0:ℂ)∈U₀) (hU₁0 : (0:ℂ)∈U₁)
    (hf₀ : ContMDiffOn 𝓘(ℝ,ℂ) J ∞ f₀ U₀)
    (hf₁ : ContMDiffOn 𝓘(ℝ,ℂ) J ∞ f₁ U₁)
    (hstart : f₀ 0=δ p) (hf₀reg : Function.Injective (mfderiv 𝓘(ℝ,ℂ) J f₀ 0))
    (htrans : Disjoint (LinearMap.range (mfderiv 𝓘(ℝ,ℂ) J δ p).toLinearMap)
      (LinearMap.range (mfderiv 𝓘(ℝ,ℂ) J f₀ 0).toLinearMap))
    (hexit : mfderiv 𝓘(ℝ,ℂ) J f₁ 0 Complex.I∉
      LinearMap.range (mfderiv 𝓘(ℝ,ℂ) J δ q).toLinearMap)
    (hshared : ∀ᶠ u : ℝ in 𝓝 0,f₁ (u : ℂ)=δ (boundaryCurve q u))
    (a₀ b₀ : PartialDiffeomorph I 𝓘(ℝ,ℂ) N ℂ ∞)
    (ha₀ : (0 : ℂ)∈a₀.target) (hb₀ : (0 : ℂ)∈b₀.target)
    (hab₀ : Disjoint a₀.source b₀.source)
    (f : C(N,M)) (hf : ContMDiff I J ∞ f)
    (himm : ∀ x,IsDiffImmersionAt I J f x) (hproper : IsProperMap f)
    (hca : ∀ x∈a₀.source,f x=f₀ (a₀ x))
    (hcb : ∀ x∈b₀.source,f x=f₁ (b₀ x))
    (hcenter₀ : ∀ x,f x=δ p → x=a₀.symm 0)
    (hcenter₁ : ∀ x,f x=δ q → x=b₀.symm 0)
    (hintersections : {z : ℂ | ‖z‖<1 ∧ δ z∈range f}.Finite)
    {Ef : Set N} (hEf : Ef.Finite)
    (hfunique : ∀ x∉Ef,∀ y,f y=f x → y=x)
    (hfdouble : ∀ x∈Ef,DoubleDifferentialData f (f x))
    (U : Set N) (hU : IsOpen U) (hcenterU : a₀.symm 0∈U)
    (Q : Set M) (hQ : IsClosed Q)
    (hfiniteQ : {z : ℂ | ‖z‖<1 ∧ δ z∈Q}.Finite)
    (hpQ : δ p∉Q) (hqQ : δ q∉Q) :
    ∃ β : ℂ → M,β 0=δ p ∧ β 1=δ q ∧
      ManifoldNormalClearingResult (I:=I) (J:=J)
        f (fun z : UnitSourceDisk => δ z.val) β Qᶜ U b₀.source := by
  have hfiniteAll : {z : ℂ | ‖z‖<1 ∧ δ z∈range f∪Q}.Finite := by
    apply (hintersections.union hfiniteQ).subset
    rintro z ⟨hz,hzF|hzQ⟩
    · exact Or.inl ⟨hz,hzF⟩
    · exact Or.inr ⟨hz,hzQ⟩
  obtain ⟨c,hc,σ,ε,hε,hσ,hσ0,hσ1,hboundary,hbox,
    β,Uβ,hUβ,hTβ,_,hβ,hβ0,hβ1,hβboundary,hβinj,hβreg,hderiv,
    hcleanAll,_,hδclosed,d,hδcoord,hδfibers⟩ :=
    exists_manifold_piecewise_clean_disk_exit δ hδcont Eδ hEδ hδ hδimm hδunique
      (range f∪Q) hfiniteAll ∅ finite_empty p q hp hq hpE hqE
  have hclean (t : ℝ) (ht : t∈Ioo (0 : ℝ) 1) : β (t : ℂ)∉range f :=
    fun hx => (hcleanAll t ht).1 (Or.inl hx)
  have hOarc (t : ℝ) (ht : t∈Icc (0 : ℝ) 1) : β (t : ℂ)∈Qᶜ := by
    by_cases ht0 : t=0
    · subst t
      simpa only [Complex.ofReal_zero,hβ0,mem_compl_iff] using hpQ
    by_cases ht1 : t=1
    · subst t
      simpa only [Complex.ofReal_one,hβ1,mem_compl_iff] using hqQ
    exact fun hx => (hcleanAll t
      ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),lt_of_le_of_ne ht.2 ht1⟩).1 (Or.inr hx)
  have hβrange (t : ℝ) (ht : t∈Icc (0 : ℝ) 1) :
      LinearMap.range (mfderiv 𝓘(ℝ,ℂ) J β (t : ℂ)).toLinearMap ≤
        LinearMap.range (mfderiv 𝓘(ℝ,ℂ) J δ (σ (t : ℂ))).toLinearMap := by
    rintro y ⟨v,rfl⟩
    erw [hderiv t ht]
    exact ⟨mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (σ:ℂ→ℂ) (t:ℂ) v,rfl⟩
  have hβtrans : Disjoint (LinearMap.range (mfderiv 𝓘(ℝ,ℂ) J β 0).toLinearMap)
      (LinearMap.range (mfderiv 𝓘(ℝ,ℂ) J f₀ 0).toLinearMap) := by
    apply htrans.mono_left
    have hh := hβrange 0 (by norm_num)
    change LinearMap.range (mfderiv 𝓘(ℝ,ℂ) J β 0).toLinearMap ≤
      LinearMap.range (mfderiv 𝓘(ℝ,ℂ) J δ (σ 0)).toLinearMap at hh
    erw [hσ0] at hh
    exact hh
  have hcC : (c : ℂ)≠0 := by exact_mod_cast hc
  let L : ℂ ≃L[ℝ] ℂ := complexScale (c : ℂ) hcC
  let f₁' : ℂ → M := f₁ ∘ L
  let U₁' : Set ℂ := L ⁻¹' U₁
  have hU₁' : IsOpen U₁' := hU₁.preimage L.continuous
  have hU₁'0 : (0:ℂ)∈U₁' := by change L 0∈U₁; simpa only [map_zero] using hU₁0
  have hf₁' : ContMDiffOn 𝓘(ℝ,ℂ) J ∞ f₁' U₁' :=
    hf₁.comp L.contDiff.contMDiff.contMDiffOn (fun _ hz => hz)
  let b := reparamSource b₀ L
  have hb0 : (0 : ℂ)∈b.target := zero_mem_reparamSource_target b₀ L hb₀
  have hbsource : b.source=b₀.source := reparamSource_source b₀ L
  have hbcenter : b.symm 0=b₀.symm 0 := by
    change b₀.symm (L 0)=b₀.symm 0
    rw [map_zero]
  have hcb' (x : N) (hx : x∈b.source) : f x=f₁' (b x) := by
    rw [hcb x (hbsource ▸ hx)]
    change f₁ (b₀ x)=f₁ (L (L.symm (b₀ x)))
    rw [L.apply_symm_apply]
  have hshared' : ∀ᶠ u : ℝ in 𝓝 0,f₁' (u : ℂ)=β (1+(u : ℂ)*Complex.I) := by
    have hct : Tendsto (fun u : ℝ => c*u) (𝓝 0) (𝓝 0) := by
      have hh : Continuous (fun u : ℝ => c*u) := continuous_const.mul continuous_id
      simpa only [mul_zero] using hh.tendsto (0 : ℝ)
    filter_upwards [hct.eventually hshared] with u hu
    change f₁ (L (u : ℂ))=β (1+(u : ℂ)*Complex.I)
    rw [hβboundary]
    simpa only [L,complexScale_apply,Complex.ofReal_mul] using hu
  have hfd : mfderiv 𝓘(ℝ,ℂ) J f₁' 0 Complex.I=
      c • mfderiv 𝓘(ℝ,ℂ) J f₁ 0 Complex.I := by
    have hf₁0 : MDifferentiableAt 𝓘(ℝ,ℂ) J f₁ 0 :=
      (hf₁.contMDiffAt (hU₁.mem_nhds hU₁0)).mdifferentiableAt (by simp)
    have hf₁L : MDifferentiableAt 𝓘(ℝ,ℂ) J f₁ (L 0) := by
      simpa only [map_zero] using hf₁0
    have hL : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (L:ℂ→ℂ) := L.contDiff.contMDiff
    erw [mfderiv_comp_apply (I':=𝓘(ℝ,ℂ)) 0 hf₁L
      (hL.mdifferentiable (by simp) 0)]
    have hLI : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (L:ℂ→ℂ) 0 Complex.I=c • Complex.I := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ (L:ℂ→ℂ) 0 Complex.I=c • Complex.I
      rw [L.fderiv]
      change L Complex.I=c • Complex.I
      rw [Complex.real_smul]
      rfl
    erw [hLI]
    erw [map_smul,map_zero]
  have hexit' : mfderiv 𝓘(ℝ,ℂ) J f₁' 0 Complex.I∉
      LinearMap.range (mfderiv 𝓘(ℝ,ℂ) J β 1).toLinearMap := by
    intro hh
    have hm := hβrange 1 (by norm_num) hh
    change mfderiv 𝓘(ℝ,ℂ) J f₁' 0 Complex.I∈
      LinearMap.range (mfderiv 𝓘(ℝ,ℂ) J δ (σ 1)).toLinearMap at hm
    erw [hσ1,hfd] at hm
    exact hexit (((LinearMap.range (mfderiv 𝓘(ℝ,ℂ) J δ q).toLinearMap).smul_mem_iff hc).mp hm)
  have hc0 (x : N) (hx : f x=β 0) : x=a₀.symm 0 := hcenter₀ x (hx.trans hβ0)
  have hc1 (x : N) (hx : f x=β 1) : x=b.symm 0 :=
    (hcenter₁ x (hx.trans hβ1)).trans hbcenter.symm
  refine ⟨β,hβ0,hβ1,?_⟩
  have hm := exists_actual_manifold_normal_disk_clearing_within hdim metric
    hUβ hU₀ hU₁' hβ hf₀ hf₁' hTβ hU₀0 hU₁'0 hβinj hβreg
    (hstart.trans hβ0.symm) hf₀reg hβtrans hexit' hshared'
    a₀ b ha₀ hb0 (by rw [hbsource];exact hab₀)
    f hf himm hproper hca hcb' hc0 hc1 hclean
    (manifoldPiecewiseDiskMap δ hδcont) hδclosed d hδcoord hδfibers
    hEf hfunique hfdouble Qᶜ hQ.isOpen_compl hOarc U hU hcenterU
  change ManifoldNormalClearingResult (I:=I) (J:=J) f
    (manifoldPiecewiseDiskMap δ hδcont) β Qᶜ U b₀.source
  simpa only [hbsource] using hm

end Poincare4D.ManifoldArcRealization.Noncompact
