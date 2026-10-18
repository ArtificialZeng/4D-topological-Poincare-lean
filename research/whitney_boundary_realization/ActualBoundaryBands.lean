import CleanOpenBandMap

/-! Actual full-boundary assembly. The two bands, their four-dimensional
corner agreement, and all remote-sheet exclusion are constructed from the
original parametrizations and literal central fibers. No collar, ambient
chart, or neighborhood membership equation occurs as an input. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Poincare4D.WhitneyBoundaryRealization
open Set Filter Metric Topology Function CleanArcRealization
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

theorem exists_actual_boundary_band_map
    {H N : Type*} [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ Plane H}
    (f : N → FourSpace) (hf : IsClosedMap f)
    (a : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞)
    {δ χ S : Plane → FourSpace}
    (hδ : ContDiff ℝ ∞ δ) (hχ : ContDiff ℝ ∞ χ) (hS : ContDiff ℝ ∞ S)
    (hmclean : ∀ t∈Icc (-1 : ℝ) 1,LinearIndependent ℝ (boundaryColumns δ χ t))
    (hsclean : ∀ t∈Icc (-1 : ℝ) 1,LinearIndependent ℝ (boundaryColumns (δ ∘ UpperArc.radial) S t))
    (hpm : 0 < volumeCovector (boundaryColumns δ χ (-1)) (fderiv ℝ S (-1 : Plane) Complex.I))
    (hpp : 0 < volumeCovector (boundaryColumns δ χ 1) (fderiv ℝ S (1 : Plane) Complex.I))
    (htarget : ∀ t∈Icc (-1 : ℝ) 1,(t : Plane)∈a.target)
    (hformula : ∀ u∈a.target,S u=f (a.symm u))
    (J : Set ℝ) (hJ : IsOpen J) (hIJ : Icc (-1 : ℝ) 1⊆J)
    (hshared : ∀ t∈J,S (t : Plane)=δ (UpperArc.circle t))
    (hfull : ∀ t∈Icc (-1 : ℝ) 1,∀ x : N,f x=δ (UpperArc.circle t) → x∈a.source ∧ a x=(t : Plane))
    (hdiam : ∀ t∈Ioo (-1 : ℝ) 1,δ (t : Plane)∉range f) :
    ∃ U V : Set FourSpace,IsOpen U ∧ IsOpen V ∧ movingZero⊆U ∧ stationaryZero⊆V ∧
    ∃ F : C(↥(U∪V),FourSpace),
      (∀ z : Plane,∀ hz : (z,0)∈U∪V,F ⟨(z,0),hz⟩=δ z) ∧
      (∀ p : ↥(U∪V),F p∈range f ↔ p.val∈stationaryModel) ∧
      (∀ p : ↥(U∪V),p.val∈U → p.val.2.im=0 → F p=movingBoundaryMap δ χ p.val) := by
  obtain ⟨E,hE,hEs,Fm,hFm,hMz,hMp,hMminus,hMplus,hMloc⟩ :=
    exists_circular_moving_band hδ hχ hS hmclean hpm hpp
  obtain ⟨Fs,hFs,hSz,hSp,hSminus,hSplus,hSloc⟩ :=
    exists_circular_stationary_band hδ hχ hS E hE hEs hsclean hpm hpp
  have hinj : InjOn (fun t : ℝ => δ (UpperArc.circle t)) (Icc (-1 : ℝ) 1) := by
    intro t ht u hu heq
    have hh : f (a.symm (t : Plane))=δ (UpperArc.circle u) :=
      (hformula _ (htarget t ht)).symm.trans ((hshared t (hIJ ht)).trans heq)
    have hax := (hfull u hu (a.symm (t : Plane)) hh).2
    have hhC : (t : Plane)=(u : Plane) := (a.right_inv (htarget t ht)).symm.trans hax
    exact Complex.ofReal_injective hhC
  have hlocal : IsLocalDiffeomorphOn 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞ Fs movingZero := by
    rintro ⟨p,⟨t,ht,rfl⟩⟩
    exact hSloc t ht
  have hKi : InjOn Fs movingZero := by
    rintro p ⟨t,ht,rfl⟩ q ⟨u,hu,rfl⟩ heq
    have hh : δ (UpperArc.circle t)=δ (UpperArc.circle u) := by
      simpa only [boundaryAxis,← UpperArc.radial_real,hSz] using heq
    exact congrArg boundaryAxis (hinj ht hu hh)
  have hne : movingZero.Nonempty := ⟨boundaryAxis 0,0,by norm_num,rfl⟩
  obtain ⟨D₀,hKD₀,hD₀⟩ := DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_isCompact
    hlocal isCompact_movingZero hne hKi
  have hcentral₀ (t : ℝ) (ht : t∈Icc (-1 : ℝ) 1) : boundaryAxis t∈D₀.source := hKD₀ ⟨t,ht,rfl⟩
  have hzero₀ (z : Plane) : D₀ (z,0)=δ (UpperArc.radial z) := by rw [hD₀];exact hSz z
  have hsheet₀ (t v : ℝ) (hs : S (t : Plane)=δ (UpperArc.circle t)) :
      D₀ ((t : Plane),(v : Plane)*Complex.I)=S (⟨t,v⟩ : Plane) := by
    rw [hD₀]
    exact (hSp _ (by simp)).trans (stationaryBoundaryMap_sheet δ S t v hs)
  obtain ⟨D,ε,hε,hD,hzero,hbox,hpre⟩ := clean_stationary_chart_from_fibers f hf a δ S
    D₀ hcentral₀ hzero₀ hsheet₀ htarget hformula J hJ hIJ hshared hfull
  have hDF (p : FourSpace) : D p=Fs p := (congrFun hD p).trans (congrFun hD₀ p)
  let P : FourSpace → FourSpace := fun p => D (inverseBoundary E p)
  let O : Set FourSpace := {p | p.1∈E.target ∧ inverseBoundary E p∈D.source}
  have hO : IsOpen O := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have h₁ : Prod.fst ⁻¹' E.target∈𝓝 p := (E.open_target.preimage continuous_fst).mem_nhds hp.1
    have h₂ : inverseBoundary E ⁻¹' D.source∈𝓝 p :=
      (contDiffAt_inverseBoundary E hp.1).continuousAt.preimage_mem_nhds (D.open_source.mem_nhds hp.2)
    exact inter_mem h₁ h₂
  have hP : ContinuousOn P O := by
    intro p hp
    have hcont : ContinuousAt P p := by
      change ContinuousAt (fun q => D (inverseBoundary E q)) p
      have hDcont := (D.contMDiffOn.contDiffOn.contDiffAt (D.open_source.mem_nhds hp.2)).continuousAt
      exact hDcont.comp (contDiffAt_inverseBoundary E hp.1).continuousAt
    exact hcont.continuousWithinAt
  have hK : stationaryZero⊆O := by
    rintro p ⟨t,ht,rfl⟩
    have hEc : E (t : Plane)=UpperArc.circle t := by rw [hE,UpperArc.radial_real]
    have hEt : UpperArc.circle t∈E.target := hEc ▸ E.map_source (hEs t ht)
    have hInv : E.symm (UpperArc.circle t)=(t : Plane) := by
      calc
        E.symm (UpperArc.circle t)=E.symm (E (t : Plane)) := congrArg E.symm hEc.symm
        _=(t : Plane) := E.left_inv (hEs t ht)
    refine ⟨hEt,?_⟩
    change (E.symm (UpperArc.circle t),0)∈D.source
    rw [hInv]
    exact hbox t ht 0 0 (by simpa using hε.le)
  have hPzero (z : Plane) (hz : (z,0)∈O) : P (z,0)=δ z := by
    change D (E.symm z,0)=δ z
    rw [hzero]
    have he : UpperArc.radial (E.symm z)=z := by
      rw [← hE]
      exact E.right_inv hz.1
    rw [he]
  have hPpre (p : FourSpace) (hp : p∈O) : P p∈range f ↔ p∈stationaryModel := by
    have he : UpperArc.radial (E.symm p.1)=p.1 := by
      rw [← hE]
      exact E.right_inv hp.1
    have hh := hpre (inverseBoundary E p) hp.2
    simpa only [P,inverseBoundary,he,stationaryModel,mem_ofPred_eq] using hh
  have hPs : P=Fs ∘ inverseBoundary E := by
    funext p
    exact hDF (inverseBoundary E p)
  have hMinus : Fm=ᶠ[𝓝 (boundaryAxis (-1))] P := by
    rw [hPs]
    exact physical_band_corner_germ E hE δ χ S Fm Fs (Or.inl rfl)
      (hEs (-1) (by norm_num)) hMminus hSminus
  have hPlus : Fm=ᶠ[𝓝 (boundaryAxis 1)] P := by
    rw [hPs]
    exact physical_band_corner_germ E hE δ χ S Fm Fs (Or.inr rfl)
      (hEs 1 (by norm_num)) hMplus hSplus
  have hclosed : IsClosed (range f) := by
    simpa only [Set.image_univ] using hf univ isClosed_univ
  exact exists_clean_open_band_map (range f) hclosed δ χ Fm P hFm.continuous O hO hK hP
    hMz hPzero hMp hPpre hdiam hMinus hPlus

end Poincare4D.WhitneyBoundaryRealization
