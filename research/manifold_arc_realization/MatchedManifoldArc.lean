import ManifoldEndpointDerivative

/-! Actual endpoint matching in a manifold arc chart. All Euclidean maps are
constructed by compact smooth germ extension inside the genuine target.
No global surface containment in that target is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Metric Topology Filter Manifold
open scoped ContDiff Manifold Topology
namespace Poincare4D.ManifoldArcRealization
open Poincare4D.CleanArcRealization
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Both original surface germs are imposed on one actual manifold chart.
The given ambient arc chart is used only on its open target. -/
theorem exists_matched_arc_in_chart
    (A : PartialDiffeomorph 𝓘(ℝ,FourSpace) I FourSpace M ∞)
    {β f₀ f₁ : ℂ → M}
    (hβ : ContMDiff 𝓘(ℝ,ℂ) I ∞ β)
    (hf₀ : ContMDiff 𝓘(ℝ,ℂ) I ∞ f₀) (hf₁ : ContMDiff 𝓘(ℝ,ℂ) I ∞ f₁)
    (haxis : ∀ t : ℝ,A (axis t)=β (t:ℂ))
    (hasource : ∀ t∈Icc (0:ℝ) 1,axis t∈A.source)
    (hβreg : ∀ t∈Icc (0:ℝ) 1,Function.Injective (mfderiv 𝓘(ℝ,ℂ) I β (t:ℂ)))
    (hstart : f₀ 0=β 0) (hf₀reg : Function.Injective (mfderiv 𝓘(ℝ,ℂ) I f₀ 0))
    (htrans : Disjoint (LinearMap.range (mfderiv 𝓘(ℝ,ℂ) I β 0).toLinearMap)
      (LinearMap.range (mfderiv 𝓘(ℝ,ℂ) I f₀ 0).toLinearMap))
    (hexit : mfderiv 𝓘(ℝ,ℂ) I f₁ 0 Complex.I∉
      LinearMap.range (mfderiv 𝓘(ℝ,ℂ) I β 1).toLinearMap)
    (hshared : ∀ᶠ u : ℝ in 𝓝 0,f₁ (u:ℂ)=β (1+(u:ℂ)*Complex.I)) :
    ∃ K : ℂ ≃L[ℝ] ℂ,
      ∃ D : PartialDiffeomorph 𝓘(ℝ,FourSpace) I FourSpace M ∞,
      ∃ δ : ℝ,0<δ ∧
      (fun z : ℂ => D (z,0))=ᶠ[𝓝ˢ ((fun t:ℝ => (t:ℂ)) '' Icc 0 1)] β ∧
      (∀ t∈Icc (0:ℝ) 1,∀ u:ℝ,∀ w:ℂ,
        max |u| ‖w‖≤δ → ((⟨t,u⟩:ℂ),w)∈D.source) ∧
      ((fun w:ℂ => D (0,w))=ᶠ[𝓝 0] (fun w => f₀ (K w))) ∧
      ((fun z:ℂ => D (1+(z.re:ℂ)*Complex.I,(z.im:ℂ)))=ᶠ[𝓝 0] f₁) := by
  let T : Set ℂ := (fun t:ℝ => (t:ℂ)) '' Icc (0:ℝ) 1
  have hT : IsCompact T := isCompact_Icc.image Complex.continuous_ofReal
  have hmem (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : (t:ℂ)∈T := ⟨t,ht,rfl⟩
  have hTA : ∀ z∈T,β z∈A.target := by
    rintro z ⟨t,ht,rfl⟩
    rw [← haxis]
    exact A.toPartialEquiv.map_source (hasource t ht)
  have hzero : (0:ℂ)∈T := by exact_mod_cast hmem 0 (by norm_num)
  have hone : (1:ℂ)∈T := by exact_mod_cast hmem 1 (by norm_num)
  have hlast : f₁ 0=β 1 := by simpa using hshared.self_of_nhds
  obtain ⟨B,hB,hBc,hBe,hBr,hBs⟩ := exists_chart_coordinate_extension A hβ hT hTA
  obtain ⟨F,hF,hFc,hFe,hFr,hFs⟩ := exists_chart_coordinate_extension A hf₀ isCompact_singleton
    (by intro z hz; rw [Set.mem_singleton_iff.mp hz,hstart];exact hTA 0 hzero)
  obtain ⟨G,hG,hGc,hGe,hGr,hGs⟩ := exists_chart_coordinate_extension A hf₁ isCompact_singleton
    (by intro z hz; rw [Set.mem_singleton_iff.mp hz,hlast];exact hTA 1 hone)
  have hbe (z:ℂ) (hz:z∈T) : B=ᶠ[𝓝 z] (fun p => A.symm (β p)) :=
    hBe.filter_mono (nhds_le_nhdsSet hz)
  have hbr (z:ℂ) (hz:z∈T) : (fun p => A (B p))=ᶠ[𝓝 z] β :=
    hBr.filter_mono (nhds_le_nhdsSet hz)
  have hbs (z:ℂ) (hz:z∈T) : B z∈A.source :=
    (hBs.filter_mono (nhds_le_nhdsSet hz)).self_of_nhds
  have hfe : F=ᶠ[𝓝 0] (fun p => A.symm (f₀ p)) := by
    simpa only [nhdsSet_singleton] using hFe
  have hge : G=ᶠ[𝓝 0] (fun p => A.symm (f₁ p)) := by
    simpa only [nhdsSet_singleton] using hGe
  have hfr : (fun p => A (F p))=ᶠ[𝓝 0] f₀ := by
    simpa only [nhdsSet_singleton] using hFr
  have hgr : (fun p => A (G p))=ᶠ[𝓝 0] f₁ := by
    simpa only [nhdsSet_singleton] using hGr
  have hfs : F 0∈A.source := by
    have hs : ∀ᶠ z:ℂ in 𝓝 0,F z∈A.source := by simpa only [nhdsSet_singleton] using hFs
    exact hs.self_of_nhds
  have hgs : G 0∈A.source := by
    have hs : ∀ᶠ z:ℂ in 𝓝 0,G z∈A.source := by simpa only [nhdsSet_singleton] using hGs
    exact hs.self_of_nhds
  have hbaxis (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : B (t:ℂ)=axis t := by
    rw [(hbe (t:ℂ) (hmem t ht)).self_of_nhds]
    dsimp only
    rw [← haxis]
    exact A.toPartialEquiv.left_inv (hasource t ht)
  have hstartB : F 0=B 0 := by
    rw [hfe.self_of_nhds,(hbe 0 hzero).self_of_nhds]
    dsimp only
    rw [hstart]
  have hendB : B 1=G 0 := by
    rw [hge.self_of_nhds,(hbe 1 hone).self_of_nhds]
    dsimp only
    rw [hlast]
  have hBi : InjOn (fun t:ℝ => B (t:ℂ)) (Icc (0:ℝ) 1) := by
    intro t ht s hs he
    change B (t:ℂ)=B (s:ℂ) at he
    rw [hbaxis t ht,hbaxis s hs] at he
    exact congrArg (fun p:FourSpace => p.1.re) he
  have hBreg : ∀ t∈Icc (0:ℝ) 1,Function.Injective (fderiv ℝ B (t:ℂ)) :=
    fun t ht => injective_coordinate_derivative A hB (hbs _ (hmem t ht))
      (hbr _ (hmem t ht)) (hβreg t ht)
  have hFreg : Function.Injective (fderiv ℝ F 0) :=
    injective_coordinate_derivative A hF hfs hfr hf₀reg
  have htransB := disjoint_coordinate_derivative_ranges A hB hF (hbs 0 hzero) hfs
    hstartB.symm (hbr 0 hzero) hfr htrans
  have hexitB := not_mem_coordinate_derivative_range A hB hG (hbs 1 hone) hgs
    hendB (hbr 1 hone) hgr Complex.I hexit
  have hsharedB : ∀ᶠ u:ℝ in 𝓝 0,G (u:ℂ)=B (1+(u:ℂ)*Complex.I) := by
    have ht : Tendsto (fun u:ℝ => 1+(u:ℂ)*Complex.I) (𝓝 0) (𝓝 (1:ℂ)) := by
      convert (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt.tendsto (x:=(0:ℝ)) using 1; simp
    have ht0 : Tendsto (fun u:ℝ => (u:ℂ)) (𝓝 0) (𝓝 (0:ℂ)) := by
      simpa using Complex.continuous_ofReal.continuousAt.tendsto (x:=(0:ℝ))
    filter_upwards [hge.comp_tendsto ht0,(hbe 1 hone).comp_tendsto ht,hshared] with u hu hv hw
    dsimp only [Function.comp_apply] at hu hv
    rw [hu,hv,hw]
  obtain ⟨K,n,Q,ε,hε,hQaxis,hQbox,hQstart,hQend,hQf,hQg⟩ :=
    exists_whole_matched_arc hB hF hG hBi hBreg hstartB hFreg htransB hexitB hsharedB
  let D := Q.trans A
  let C : Set FourSpace := axis '' Icc (0:ℝ) 1
  have hC : IsCompact C := isCompact_Icc.image
    (Complex.continuous_ofReal.prodMk continuous_const)
  have hCD : C⊆D.source := by
    rintro _ ⟨t,ht,rfl⟩
    change axis t∈Q.source ∩ Q ⁻¹' A.source
    refine ⟨?_,?_⟩
    · have hc : (⟨t,0⟩:ℂ)=(t:ℂ) := by apply Complex.ext <;> simp
      simpa only [axis,hc] using hQbox t ht 0 0 (by simpa using hε.le)
    · change Q ((t:ℂ),0)∈A.source
      rw [hQaxis]
      exact hbs _ (hmem t ht)
  obtain ⟨δ,hδ,hsub⟩ := hC.exists_cthickening_subset_open D.open_source hCD
  refine ⟨K,D,δ,hδ,?_,?_,?_,?_⟩
  · filter_upwards [hBr] with z hz
    change A (Q (z,0))=β z
    rw [hQaxis]
    exact hz
  · intro t ht u w huw
    apply hsub
    apply mem_cthickening_of_dist_le ((⟨t,u⟩:ℂ),w) (axis t) δ C ⟨t,ht,rfl⟩
    have hh : (⟨t,u⟩:ℂ)-(t:ℂ)=(u:ℂ)*Complex.I := by apply Complex.ext <;> simp
    simpa [axis,dist_eq_norm,Prod.norm_def,hh,norm_mul,Complex.norm_real,Complex.norm_I,
      Real.norm_eq_abs] using huw
  · have ht := K.continuous.continuousAt.tendsto (x:=(0:ℂ))
    simp only [map_zero] at ht
    filter_upwards [hQf,hfr.comp_tendsto ht] with w hw hf
    change A (Q (0,w))=f₀ (K w)
    rw [hw]
    exact hf
  · filter_upwards [hQg,hgr] with z hz hg
    change A (Q (1+(z.re:ℂ)*Complex.I,(z.im:ℂ)))=f₁ z
    rw [hz]
    exact hg

/-- The final endpoint-matched neighborhood is constructed directly from an
actual compact-manifold arc and its two actual surface germs. -/
theorem exists_whole_compact_matched_manifold_arc
    [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M]
    (hdim : Module.finrank ℝ E=4)
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    {β f₀ f₁ : ℂ → M}
    (hβ : ContMDiff 𝓘(ℝ,ℂ) I ∞ β)
    (hf₀ : ContMDiff 𝓘(ℝ,ℂ) I ∞ f₀) (hf₁ : ContMDiff 𝓘(ℝ,ℂ) I ∞ f₁)
    (hβinj : InjOn (fun t:ℝ => β (t:ℂ)) (Icc (0:ℝ) 1))
    (hβreg : ∀ t∈Icc (0:ℝ) 1,Function.Injective (mfderiv 𝓘(ℝ,ℂ) I β (t:ℂ)))
    (hstart : f₀ 0=β 0) (hf₀reg : Function.Injective (mfderiv 𝓘(ℝ,ℂ) I f₀ 0))
    (htrans : Disjoint (LinearMap.range (mfderiv 𝓘(ℝ,ℂ) I β 0).toLinearMap)
      (LinearMap.range (mfderiv 𝓘(ℝ,ℂ) I f₀ 0).toLinearMap))
    (hexit : mfderiv 𝓘(ℝ,ℂ) I f₁ 0 Complex.I∉
      LinearMap.range (mfderiv 𝓘(ℝ,ℂ) I β 1).toLinearMap)
    (hshared : ∀ᶠ u : ℝ in 𝓝 0,f₁ (u:ℂ)=β (1+(u:ℂ)*Complex.I)) :
    ∃ K : ℂ ≃L[ℝ] ℂ,
      ∃ D : PartialDiffeomorph 𝓘(ℝ,FourSpace) I FourSpace M ∞,
      ∃ δ : ℝ,0<δ ∧
      (fun z : ℂ => D (z,0))=ᶠ[𝓝ˢ ((fun t:ℝ => (t:ℂ)) '' Icc 0 1)] β ∧
      (∀ t∈Icc (0:ℝ) 1,∀ u:ℝ,∀ w:ℂ,
        max |u| ‖w‖≤δ → ((⟨t,u⟩:ℂ),w)∈D.source) ∧
      ((fun w:ℂ => D (0,w))=ᶠ[𝓝 0] (fun w => f₀ (K w))) ∧
      ((fun z:ℂ => D (1+(z.re:ℂ)*Complex.I,(z.im:ℂ)))=ᶠ[𝓝 0] f₁) := by
  let γ : ℝ → M := fun t => β (t:ℂ)
  have hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ γ :=
    hβ.comp Complex.ofRealCLM.contDiff.contMDiff
  have hγreg : ∀ t∈Icc (0:ℝ) 1,Function.Injective (mfderiv 𝓘(ℝ,ℝ) I γ t) := by
    intro t ht u v huv
    have hd (a:ℝ) : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun t:ℝ => (t:ℂ)) t a=(a:ℂ) := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ (Complex.ofRealCLM : ℝ → ℂ) t a=(a:ℂ)
      rw [Complex.ofRealCLM.fderiv]
      rfl
    have hofs : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ (fun t:ℝ => (t:ℂ)) :=
      Complex.ofRealCLM.contDiff.contMDiff
    have hc := mfderiv_comp (f := fun t:ℝ => (t:ℂ)) (g := β) (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℂ)) (I'' := I) t
      (hβ.mdifferentiable (by simp) (t:ℂ))
      (hofs.mdifferentiable (by simp) t)
    change mfderiv 𝓘(ℝ,ℝ) I (β ∘ fun t:ℝ => (t:ℂ)) t u=
      mfderiv 𝓘(ℝ,ℝ) I (β ∘ fun t:ℝ => (t:ℂ)) t v at huv
    erw [hc] at huv
    change mfderiv 𝓘(ℝ,ℂ) I β (t:ℂ) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun t:ℝ => (t:ℂ)) t u)=
      mfderiv 𝓘(ℝ,ℂ) I β (t:ℂ) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun t:ℝ => (t:ℂ)) t v) at huv
    erw [hd u,hd v] at huv
    have he := hβreg t ht huv
    exact congrArg Complex.re he
  obtain ⟨A,haxis,hasource⟩ :=
    exists_whole_compact_complex_arc_chart hdim g γ hγ hγreg hβinj
  exact exists_matched_arc_in_chart A hβ hf₀ hf₁ haxis hasource hβreg
    hstart hf₀reg htrans hexit hshared

end Poincare4D.ManifoldArcRealization
