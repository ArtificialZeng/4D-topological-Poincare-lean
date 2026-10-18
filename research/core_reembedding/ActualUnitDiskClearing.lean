import ActualNormalDiskClearing
import CleanDiskExitArc
import SourceDiskHalfPlaneChart
import ActualArcRelativeDiskMove

/-! A full actual Casson clearing move from finite disk data. The clean
exit arc and the genuine half-plane source chart are constructed, not
hypotheses. The boundary sheet is reparametrized by the same boundary
scale produced by the source normalization. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.ActualUnitDiskClearing
open Set Filter Metric Topology
open Poincare4D.CleanArcRealization
open Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement
open ActualArcCassonTransport ActualNormalDiskClearing CleanDiskExitArc
open scoped ContDiff Manifold
abbrev Ambient := ℂ × ℂ
variable {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℝ,ℂ) ∞ N]

/-- Starting from a genuine immersed unit disk with finitely many interior
intersections and self-fiber exceptions, construct one whole-source proper
regular clearing homotopy, preserving the normal-immersion class and
strictly decreasing the finite intersection count. The remaining endpoint
hypotheses are literal original surface charts and differential conditions,
not the desired ambient chart, clean arc, disk-side chart, trace or result. -/
theorem exists_actual_unit_disk_clearing_within
    (δ : ℂ → Ambient) (hδ : ContDiff ℝ ∞ δ)
    (hδimm : ∀ z,‖z‖≤1 → Function.Injective (fderiv ℝ δ z))
    (Eδ : Set ℂ) (hEδ : Eδ.Finite)
    (hδunique : ∀ z,‖z‖≤1 → z∉Eδ → ∀ w,‖w‖≤1 → δ w=δ z → w=z)
    (p q : ℂ) (hp : ‖p‖<1) (hq : ‖q‖=1) (hpE : p∉Eδ) (hqE : q∉Eδ)
    (f₀ f₁ : ℂ → Ambient) (hf₀ : ContDiff ℝ ∞ f₀) (hf₁ : ContDiff ℝ ∞ f₁)
    (hstart : f₀ 0=δ p) (hf₀reg : Function.Injective (fderiv ℝ f₀ 0))
    (htrans : Disjoint (LinearMap.range (fderiv ℝ δ p).toLinearMap)
      (LinearMap.range (fderiv ℝ f₀ 0).toLinearMap))
    (hexit : fderiv ℝ f₁ 0 Complex.I∉LinearMap.range (fderiv ℝ δ q).toLinearMap)
    (hshared : ∀ᶠ u : ℝ in 𝓝 0,f₁ (u : ℂ)=δ (boundaryCurve q u))
    (a₀ b₀ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) N ℂ ∞)
    (ha₀ : (0 : ℂ)∈a₀.target) (hb₀ : (0 : ℂ)∈b₀.target)
    (hab₀ : Disjoint a₀.source b₀.source)
    (f : C(N,Ambient)) (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) ∞ f)
    (himm : ∀ x,IsDiffImmersionAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) f x) (hproper : IsProperMap f)
    (hca : ∀ x∈a₀.source,f x=f₀ (a₀ x))
    (hcb : ∀ x∈b₀.source,f x=f₁ (b₀ x))
    (hcenter₀ : ∀ x,f x=δ p → x=a₀.symm 0)
    (hcenter₁ : ∀ x,f x=δ q → x=b₀.symm 0)
    (hintersections : {z : ℂ | ‖z‖<1 ∧ δ z∈range f}.Finite)
    {Ef : Set N} (hEf : Ef.Finite)
    (hfunique : ∀ x∉Ef,∀ y,f y=f x → y=x)
    (hfdouble : ∀ x∈Ef,DoubleDifferentialData f (f x))
    (U : Set N) (hU : IsOpen U) (hcenterU : a₀.symm 0∈U) :
    ∃ β : ℂ → Ambient,β 0=δ p ∧ β 1=δ q ∧
      ClearingResult f (fun z : UnitSourceDisk => δ z.val) β U b₀.source := by
  obtain ⟨c,hc,σ,ε,hε,hσ,hσ0,hσ1,hboundary,hnorm,hinside,hbox,
    hβ,hβinj,hβreg,hclean,hδaxis,hfibers⟩ := exists_clean_disk_source_strip
      δ hδ hδimm (range f) hintersections Eδ hEδ hδunique p q hp hq hpE hqE
  let β : ℂ → Ambient := δ ∘ σ
  have hβ0 : β 0=δ p := congrArg δ hσ0
  have hβ1 : β 1=δ q := congrArg δ hσ1
  have haxis (t : ℝ) (ht : t∈Icc (0 : ℝ) 1) : (t : ℂ)∈σ.source :=
    hbox t ht 0 (by simpa using hε.le)
  have hb (u : ℝ) : ‖σ (1+(u : ℂ)*Complex.I)‖=1 := by
    rw [hboundary]
    exact norm_boundaryCurve hq (c*u)
  obtain ⟨d,hd,hparam⟩ := exists_normalized_disk_halfplane_chart σ hσ
    (fun t : ℝ => σ (t : ℂ)) (hσ.comp Complex.ofRealCLM.contDiff) (fun _ => rfl)
    haxis hinside hb (ne_of_gt hnorm)
  let δdisk : UnitSourceDisk → Ambient := fun z => δ z.val
  have hδclosed : IsClosedMap δdisk := (hδ.continuous.comp continuous_subtype_val).isClosedMap
  have hδcoord (z : UnitSourceDisk) (hz : z∈d.source) : δdisk z=β (d z).val := by
    change δ z.val=δ (σ (d z).val)
    rw [hd z hz]
  have hδfibers (z : UnitSourceDisk) (t : ℝ) (ht : t∈Icc (0 : ℝ) 1)
      (he : δdisk z=β (t : ℂ)) : z∈d.source ∧ (d z).val=(t : ℂ) := by
    have hz : z.val=σ (t : ℂ) := hfibers z.val (mem_closedBall_zero_iff.mp z.property) t ht he
    obtain ⟨v,hv,hvd,hvt⟩ := hparam t ht
    have hzv : z=v := Subtype.ext (hz.trans hv.symm)
    exact hzv ▸ And.intro hvd hvt
  have hβrange (z : ℂ) : LinearMap.range (fderiv ℝ β z).toLinearMap ≤
      LinearMap.range (fderiv ℝ δ (σ z)).toLinearMap := by
    rintro y ⟨v,rfl⟩
    rw [fderiv_comp z (hδ.differentiable (by simp) _) (hσ.differentiable (by simp) _)]
    exact ⟨fderiv ℝ (σ : ℂ → ℂ) z v,rfl⟩
  have hβtrans : Disjoint (LinearMap.range (fderiv ℝ β 0).toLinearMap)
      (LinearMap.range (fderiv ℝ f₀ 0).toLinearMap) := by
    apply htrans.mono_left
    simpa only [hσ0] using hβrange 0
  have hcC : (c : ℂ)≠0 := by exact_mod_cast hc
  let L : ℂ ≃L[ℝ] ℂ := complexScale (c : ℂ) hcC
  let f₁' : ℂ → Ambient := f₁ ∘ L
  have hf₁' : ContDiff ℝ ∞ f₁' := hf₁.comp L.contDiff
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
    change f₁ (L (u : ℂ))=δ (σ (1+(u : ℂ)*Complex.I))
    rw [hboundary]
    simpa only [L,complexScale_apply,Complex.ofReal_mul] using hu
  have hfd : fderiv ℝ f₁' 0 Complex.I=c • fderiv ℝ f₁ 0 Complex.I := by
    rw [fderiv_comp 0 (hf₁.differentiable (by simp) _) L.differentiable.differentiableAt]
    rw [L.fderiv]
    change fderiv ℝ f₁ (L 0) (L Complex.I)=c • fderiv ℝ f₁ 0 Complex.I
    rw [map_zero]
    have hLI : L Complex.I=c • Complex.I := by rw [Complex.real_smul]; rfl
    rw [hLI,map_smul]
  have hexit' : fderiv ℝ f₁' 0 Complex.I∉LinearMap.range (fderiv ℝ β 1).toLinearMap := by
    intro hh
    have hm := hβrange 1 hh
    rw [hσ1,hfd] at hm
    exact hexit (((LinearMap.range (fderiv ℝ δ q).toLinearMap).smul_mem_iff hc).mp hm)
  have hc0 (x : N) (hx : f x=β 0) : x=a₀.symm 0 := hcenter₀ x (hx.trans hβ0)
  have hc1 (x : N) (hx : f x=β 1) : x=b.symm 0 :=
    (hcenter₁ x (hx.trans hβ1)).trans hbcenter.symm
  refine ⟨β,hβ0,hβ1,?_⟩
  obtain ⟨L₀,a₁,b₁,C,_,_,_,haU,hbSub,hCβ,hmove⟩ :=
    ActualArcDiskClearing.exists_actual_clean_disk_move_within hβ hf₀ hf₁' hβinj hβreg
    (hstart.trans hβ0.symm) hf₀reg hβtrans hexit' hshared'
    a₀ b ha₀ hb0 (by rw [hbsource]; exact hab₀)
    f hf himm hproper hca hcb' hc0 hc1 hclean δdisk hδclosed d hδcoord hδfibers
    U hU hcenterU
  exact clearing_result_of_whole_disk_move f δdisk hEf hfunique hfdouble a₁ b₁ C β hCβ hmove
    haU (fun x hx => hbsource ▸ hbSub hx)

/-- Unrestricted-source specialization of the same actual relative theorem. -/
theorem exists_actual_unit_disk_clearing
    (δ : ℂ → Ambient) (hδ : ContDiff ℝ ∞ δ)
    (hδimm : ∀ z,‖z‖≤1 → Function.Injective (fderiv ℝ δ z))
    (Eδ : Set ℂ) (hEδ : Eδ.Finite)
    (hδunique : ∀ z,‖z‖≤1 → z∉Eδ → ∀ w,‖w‖≤1 → δ w=δ z → w=z)
    (p q : ℂ) (hp : ‖p‖<1) (hq : ‖q‖=1) (hpE : p∉Eδ) (hqE : q∉Eδ)
    (f₀ f₁ : ℂ → Ambient) (hf₀ : ContDiff ℝ ∞ f₀) (hf₁ : ContDiff ℝ ∞ f₁)
    (hstart : f₀ 0=δ p) (hf₀reg : Function.Injective (fderiv ℝ f₀ 0))
    (htrans : Disjoint (LinearMap.range (fderiv ℝ δ p).toLinearMap)
      (LinearMap.range (fderiv ℝ f₀ 0).toLinearMap))
    (hexit : fderiv ℝ f₁ 0 Complex.I∉LinearMap.range (fderiv ℝ δ q).toLinearMap)
    (hshared : ∀ᶠ u : ℝ in 𝓝 0,f₁ (u : ℂ)=δ (boundaryCurve q u))
    (a₀ b₀ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) N ℂ ∞)
    (ha₀ : (0 : ℂ)∈a₀.target) (hb₀ : (0 : ℂ)∈b₀.target)
    (hab₀ : Disjoint a₀.source b₀.source)
    (f : C(N,Ambient)) (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) ∞ f)
    (himm : ∀ x,IsDiffImmersionAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) f x) (hproper : IsProperMap f)
    (hca : ∀ x∈a₀.source,f x=f₀ (a₀ x))
    (hcb : ∀ x∈b₀.source,f x=f₁ (b₀ x))
    (hcenter₀ : ∀ x,f x=δ p → x=a₀.symm 0)
    (hcenter₁ : ∀ x,f x=δ q → x=b₀.symm 0)
    (hintersections : {z : ℂ | ‖z‖<1 ∧ δ z∈range f}.Finite)
    {Ef : Set N} (hEf : Ef.Finite)
    (hfunique : ∀ x∉Ef,∀ y,f y=f x → y=x)
    (hfdouble : ∀ x∈Ef,DoubleDifferentialData f (f x)) :
    ∃ β : ℂ → Ambient,β 0=δ p ∧ β 1=δ q ∧
      ClearingResult f (fun z : UnitSourceDisk => δ z.val) β := by
  obtain ⟨β,hβ0,hβ1,hresult⟩ := exists_actual_unit_disk_clearing_within
    δ hδ hδimm Eδ hEδ hδunique p q hp hq hpE hqE
    f₀ f₁ hf₀ hf₁ hstart hf₀reg htrans hexit hshared a₀ b₀ ha₀ hb₀ hab₀
    f hf himm hproper hca hcb hcenter₀ hcenter₁ hintersections hEf hfunique hfdouble
    univ isOpen_univ (mem_univ _)
  exact ⟨β,hβ0,hβ1,clearing_result_mono hresult (Subset.refl _) (subset_univ _)⟩

end Poincare4D.CoreReembedding.ActualUnitDiskClearing
