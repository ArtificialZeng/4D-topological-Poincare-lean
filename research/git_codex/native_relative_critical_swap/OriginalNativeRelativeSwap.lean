import OriginalNativePairSubstrip

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit:Finset (CappedCylinder (U:Set P))}
  {f₀:P→ℝ} {f₁:U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
open CountableMorseSupplier

/-- ORIGINAL-data relative adjacent critical-value swap on the real native
W. The boundary-regular window is explicit. All substrip/charts/fields/
flows/scales/GP/cutoff/large shift and complete new Morse data are produced
inside the proof. This does not interchange across boundary critical values. -/
theorem exists_original_native_relative_swap
    (D₀:OriginalMorseData U g f₀ f₁)
    (hinj:InjOn g {x|g x∈Ioo a b∧IsCriticalPointAt nativeModel g x})
    (hB:∀x:P,f₀ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hT:∀x:U,f₁ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x)
    {p q:CappedCylinder (U:Set P)} (hp:g p∈Ioo a b) (hq:g q∈Ioo a b)
    (hcp:IsCriticalPointAt nativeModel g p) (hcq:IsCriticalPointAt nativeModel g q)
    (hlt:g p<g q)
    (hadj:∀x,g x∈Ioo a b→IsCriticalPointAt nativeModel g x→g x∉Ioo (g p) (g q))
    (hidx:morseIndex nativeModel g q<morseIndex nativeModel g p) :
    ∃ (g':CappedCylinder (U:Set P)→ℝ) (D':OriginalMorseData U g' f₀ f₁)
      (K:Set (CappedCylinder (U:Set P))),
      IsCompact K ∧ K⊆g ⁻¹' Ioo a b ∧ (∀x∈K,nativeModel.IsInteriorPoint x) ∧
      EqOn g' g Kᶜ ∧ ModifiedWithin g a b g' ∧
      (∀x,IsCriticalPointAt nativeModel g' x↔IsCriticalPointAt nativeModel g x) ∧
      (∀x,IsCriticalPointAt nativeModel g x→morseIndex nativeModel g' x=morseIndex nativeModel g x) ∧
      g' p=g p ∧ g' q<g p ∧ g' q∈Ioo a b ∧
      (∀x,IsCriticalPointAt nativeModel g x→x≠q→g' x=g x) ∧
      InjOn g' {x|g' x∈Ioo a b∧IsCriticalPointAt nativeModel g' x} ∧
      (∀x,g x∈Ioo a b→IsCriticalPointAt nativeModel g x→g' q<g x→g p≤g x) ∧
      D'.neighborhood=D₀.neighborhood ∧
      D'.bottom_neighborhood=D₀.bottom_neighborhood\K ∧
      D'.top_neighborhood=D₀.top_neighborhood\K := by
  have hpq:p≠q := fun h=>by rw [h] at hlt;exact (lt_irrefl _ hlt)
  have hqp:q≠p := hpq.symm
  obtain ⟨a',b',haa',ha'p,hqb',hb'b,hreg,hsub⟩ :=
    exists_original_native_pair_substrip D₀ hinj hp hq hcp hcq hadj
  have hab':a'<b' := by linarith
  obtain ⟨crit,G₀,hcrit,hint₀,htan₀,_⟩ := exists_original_relative_gradient_strip D₀ hab'
    (fun x hx=>hreg x (Or.inl hx)) (fun x hx=>hreg x (Or.inr hx))
    (fun x hx=>hB x ⟨haa'.le.trans hx.1,hx.2.trans hb'b.le⟩)
    (fun x hx=>hT x ⟨haa'.le.trans hx.1,hx.2.trans hb'b.le⟩)
  have hpc:p∈crit := (hcrit p).mpr ⟨⟨ha'p,by linarith⟩,hcp⟩
  have hqc:q∈crit := (hcrit q).mpr ⟨⟨by linarith,hqb'⟩,hcq⟩
  have hpair:∀x∈crit,x=p∨x=q := fun x hx=>hsub x ((hcrit x).mp hx).1 ((hcrit x).mp hx).2
  have hg5:ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g := by
    have heq:g ∘ (modelChange U).symm=g := rfl
    simpa only [heq] using D₀.smooth.comp (modelChange U).symm.contMDiff
  have hrmp₀:=G₀.rm_pos p hpc
  have hrmq₀:=G₀.rm_pos q hqc
  let ε:ℝ := min (min (G₀.rm p hpc^2/25) (G₀.rm q hqc^2/25)) ((g q-g p)/10)
  have hε:0<ε := by dsimp [ε];refine lt_min (lt_min ?_ ?_) ?_ <;> positivity
  have hεRp:ε≤G₀.rm p hpc^2/25 := (min_le_left _ _).trans (min_le_left _ _)
  have hεRq:ε≤G₀.rm q hqc^2/25 := (min_le_left _ _).trans (min_le_right _ _)
  have hεpq:ε≤(g q-g p)/10 := min_le_right _ _
  let r₁:ℝ := min (min (G₀.chart p hpc).r₀ (G₀.chart q hqc).r₀) (Real.sqrt ε)
  have hr₁:0<r₁ := lt_min (lt_min (G₀.chart p hpc).hr₀ (G₀.chart q hqc).hr₀) (Real.sqrt_pos.mpr hε)
  have hle₁:r₁≤(G₀.chart p hpc).r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hle₂:r₁≤(G₀.chart q hqc).r₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hr₁ε:r₁^2≤ε := by
    calc r₁^2≤Real.sqrt ε^2 := pow_le_pow_left₀ hr₁.le (min_le_right _ _) 2
         _=ε := Real.sq_sqrt hε.le
  let G:=shrink₂ (D:=G₀) hg5 hpc hqc hqp hr₁ hle₁ hr₁ hle₂
  have hχ:∀r hr,(G.chart r hr).χ=(G₀.chart r hr).χ := fun _ _=>rfl
  have hR':∀r hr,(G.chart r hr).R'=(G₀.chart r hr).R' := fun _ _=>rfl
  have hGr₀p:(G.chart p hpc).r₀=r₁ := shrink₂_r₀_p _ _ _ _ _ _ _ _
  have hGr₀q:(G.chart q hqc).r₀=r₁ := shrink₂_r₀_q _ _ _ _ _ _ _ _
  have hGrm:G.rm=G₀.rm := rfl
  have hint:∀r hr x,x∈(G.chart r hr).χ '' Metric.ball 0 (G.chart r hr).R'→nativeModel.IsInteriorPoint x := by
    intro r hr x hx;rw [hχ,hR'] at hx;exact hint₀ r hr x hx
  have htan:NativeFlow.TangentToEnds U (toNativeField G.V) := by
    intro x hx
    have hbdy:x∈nativeModel.boundary (CappedCylinder (U:Set P)) := by
      rw [CappedBoundary.boundary_eq_ends (E:=Euclidean4) U];exact hx
    have hout (r) (hr:r∈crit):x∉(G₀.chart r hr).χ '' Metric.ball 0 (G₀.chart r hr).R' := by
      intro hm;exact (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp (hint₀ r hr x hm) hbdy
    have heq:G.V x=G₀.V x := shrink₂_V_of_notMem hg5 hpc hqc hqp hr₁ hle₁ hr₁ hle₂ (hout p hpc) (hout q hqc)
    have hn:=congrArg (mfderiv fiveModel nativeModel (modelChange U).symm x) heq
    rw [show toNativeField G.V x=toNativeField G₀.V x from hn]
    exact htan₀ x hx
  obtain ⟨F⟩ := exists_relative_gradient_flow G htan
  have hr₀p:(G.chart p hpc).r₀^2<2*ε := by rw [hGr₀p];linarith
  have hr₀q:(G.chart q hqc).r₀^2<2*ε := by rw [hGr₀q];linarith
  have hrmp:24*ε<G.rm p hpc^2 := by rw [hGrm];linarith
  have hrmq:4*ε<G.rm q hqc^2 := by rw [hGrm];linarith
  let c:ℝ := (g p+8*ε+(g q-ε))/2
  have hc:g p+8*ε<c := by dsimp [c];linarith
  have hcq':c<g q-ε := by dsimp [c];linarith
  obtain ⟨g',D',K,hK,hKsub,hKi,heq,hmod,hcritical,hindex,hgp,hgq,hgqmem,hother,hN,hBN,hTN⟩ :=
    exists_native_pair_large_swap D₀ F hcrit htan hint hpc hqc hpq hpair hidx
      hε hr₀p hr₀q hrmp hrmq hc hcq'
  have hqin:(g' q)∈Ioo a' b' := hgqmem
  have hmodOld:ModifiedWithin g a b g' := hmod.mono haa'.le hb'b.le
  have hsep:∀x,g x∈Ioo a b→IsCriticalPointAt nativeModel g x→g' q<g x→g p≤g x := by
    intro x hx hcx hqgx
    by_contra hn
    have hxp:g x<g p := lt_of_not_ge hn
    have hx':g x∈Ioo a' b' := ⟨hqin.1.trans hqgx,hxp.trans (by linarith)⟩
    rcases hsub x hx' hcx with rfl|rfl <;> linarith
  have hinj':InjOn g' {x|g' x∈Ioo a b∧IsCriticalPointAt nativeModel g' x} := by
    intro x hx y hy hxy
    have hcx:IsCriticalPointAt nativeModel g x := (hcritical x).mp hx.2
    have hcy:IsCriticalPointAt nativeModel g y := (hcritical y).mp hy.2
    have hxg:g x∈Ioo a b := by
      have hx':x∈g' ⁻¹' Ioo a b := hx.1
      rwa [hmodOld.preimage_Ioo] at hx'
    have hyg:g y∈Ioo a b := by
      have hy':y∈g' ⁻¹' Ioo a b := hy.1
      rwa [hmodOld.preimage_Ioo] at hy'
    by_cases hxq:x=q
    · subst x
      by_contra hyq
      have heqy:g' y=g y := hother y hcy (Ne.symm hyq)
      have hy':g y∈Ioo a' b' := by rw [←heqy,←hxy];exact hqin
      rcases hsub y hy' hcy with rfl|rfl
      · rw [hgp] at hxy;exact (ne_of_lt hgq) hxy
      · exact hyq rfl
    · by_cases hyq:y=q
      · subst y
        have heqx:g' x=g x := hother x hcx hxq
        have hx':g x∈Ioo a' b' := by rw [←heqx,hxy];exact hqin
        rcases hsub x hx' hcx with rfl|rfl
        · rw [hgp] at hxy;exact ((ne_of_lt hgq).symm hxy).elim
        · exact (hxq rfl).elim
      · exact hinj ⟨hxg,hcx⟩ ⟨hyg,hcy⟩ ((hother x hcx hxq).symm.trans (hxy.trans (hother y hcy hyq)))
  exact ⟨g',D',K,hK,fun x hx=>⟨haa'.trans (hKsub hx).1,(hKsub hx).2.trans hb'b⟩,
    hKi,heq,hmodOld,hcritical,hindex,hgp,hgq,⟨haa'.trans hqin.1,hqin.2.trans hb'b⟩,
    hother,hinj',hsep,hN,hBN,hTN⟩

end Poincare4D.NativeRelativeCriticalSwap
