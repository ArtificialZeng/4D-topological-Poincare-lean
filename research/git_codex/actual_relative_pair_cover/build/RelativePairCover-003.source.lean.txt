import RelativePairCoverTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRelativePairCover
open ManifoldRelativeImmersion ManifoldRelativeCompletion
open CoreReembedding.WhitneyGeneralPosition
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

theorem pairLeft_contMDiff (b : Bool) :
    ContMDiff (IPlane.prod IPlane) IPlane ∞ (pairLeft b) := by
  cases b
  · exact contMDiff_fst
  · exact contMDiff_snd

theorem pairRight_contMDiff (b : Bool) :
    ContMDiff (IPlane.prod IPlane) IPlane ∞ (pairRight b) := by
  cases b
  · exact contMDiff_snd
  · exact contMDiff_fst

theorem pairLeft_ne_pairRight (b : Bool) {p : ℂ × ℂ} (hp : p.1≠p.2) :
    pairLeft b p≠pairRight b p := by
  cases b <;> simp only [pairLeft,pairRight,Bool.false_eq_true,↓reduceIte]
  · exact hp
  · exact hp.symm

/-- Relative bump and compact buffers at one genuine original coincidence.
The permitted set constrains the moving endpoint, not the protected endpoint. -/
theorem exists_local_relative_buffers
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (U : Set ℂ) (hU : IsOpen U) (p : ℂ × ℂ) (b : Bool)
    (hmove : pairLeft b p∈U) (hneq : p.1≠p.2)
    (hp : JFour.IsInteriorPoint (d p.1)) (heq : d p.1=d p.2) :
    ∃ (ρ : ℂ → ℝ) (V : Set (ℂ × ℂ)) (B : Set ℂ),
      ContMDiff IPlane 𝓘(ℝ) ∞ ρ ∧ HasCompactSupport ρ ∧
      (∀ z, ρ z∈Icc (0 : ℝ) 1) ∧ tsupport ρ⊆U ∧
      IsOpen V ∧ p∈V ∧ IsCompact (closure V) ∧ IsCompact B ∧
      tsupport ρ⊆B ∧ MapsTo Prod.fst (closure V) B ∧
      MapsTo Prod.snd (closure V) B ∧
      B⊆d ⁻¹' (nativeInteriorChart (d p.1)).source ∧
      ∀ q∈closure V, ρ (pairLeft b q)=1 ∧ ρ (pairRight b q)=0 := by
  let e := nativeInteriorChart (d p.1)
  let W : Set ℂ := d ⁻¹' e.source
  have hW : IsOpen W := e.open_source.preimage hd.continuous
  have hpW : p.1∈W := mem_nativeInteriorChart_source _ hp
  have hqW : p.2∈W := by
    change d p.2∈e.source
    rw [←heq]
    exact hpW
  have hlW : pairLeft b p∈W := by
    cases b <;> simp only [pairLeft,Bool.false_eq_true,↓reduceIte]
    · exact hpW
    · exact hqW
  have hdistinct := pairLeft_ne_pairRight b hneq
  obtain ⟨φ, _, hφ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := IPlane) (pairLeft b p)).mem_iff.mp
      (inter_mem ((hU.inter hW).mem_nhds ⟨hmove,hlW⟩)
        (isClosed_singleton.isOpen_compl.mem_nhds hdistinct))
  have hsupp : tsupport φ⊆U∩W := fun _ h => (hφ h).1
  have hzero : (φ : ℂ → ℝ)=ᶠ[𝓝 (pairRight b p)] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun h => (hφ h).2 (mem_singleton _))
  have hev : ∀ᶠ q in 𝓝 p,
      φ (pairLeft b q)=1 ∧ φ (pairRight b q)=0 ∧ q.1∈W ∧ q.2∈W := by
    filter_upwards [
      (pairLeft_contMDiff b).continuous.continuousAt.tendsto.eventually φ.eventuallyEq_one,
      (pairRight_contMDiff b).continuous.continuousAt.tendsto.eventually hzero,
      continuous_fst.continuousAt.preimage_mem_nhds (hW.mem_nhds hpW),
      continuous_snd.continuousAt.preimage_mem_nhds (hW.mem_nhds hqW)]
      with q h1 h0 hq1 hq2
    exact ⟨h1,h0,hq1,hq2⟩
  obtain ⟨V₀,hV₀all,hV₀,hpV₀⟩ := _root_.eventually_nhds_iff.mp hev
  obtain ⟨V,hV,hpV,hVV₀,hVc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := p)) hV₀ (singleton_subset_iff.mpr hpV₀)
  let B : Set ℂ := tsupport φ ∪ (Prod.fst '' closure V) ∪ (Prod.snd '' closure V)
  have hBc : IsCompact B := (φ.hasCompactSupport.union (hVc.image continuous_fst)).union
    (hVc.image continuous_snd)
  have hsB : tsupport φ⊆B := fun _ h => Or.inl (Or.inl h)
  have hfB : MapsTo Prod.fst (closure V) B := fun q h => Or.inl (Or.inr ⟨q,h,rfl⟩)
  have hgB : MapsTo Prod.snd (closure V) B := fun q h => Or.inr ⟨q,h,rfl⟩
  have hBsafe : B⊆W := by
    intro z hz
    rcases hz with (hz | ⟨q,hq,rfl⟩) | ⟨q,hq,rfl⟩
    · exact (hsupp hz).2
    · exact (hV₀all q (hVV₀ hq)).2.2.1
    · exact (hV₀all q (hVV₀ hq)).2.2.2
  exact ⟨φ,V,B,φ.contMDiff,φ.hasCompactSupport,fun _ => ⟨φ.nonneg,φ.le_one⟩,
    fun _ h => (hsupp h).1,hV,hpV (mem_singleton _),hVc,hBc,hsB,hfB,hgB,hBsafe,
    fun q hq => ⟨(hV₀all q (hVV₀ hq)).1,(hV₀all q (hVV₀ hq)).2.1⟩⟩

/-- Both compact pair core and larger open buffer are genuinely selected
inside the actual chart-safe relative bump neighbourhood. -/
theorem exists_pair_cover_data
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (U : Set ℂ) (hU : IsOpen U) (p : ℂ × ℂ) (b : Bool)
    (hmove : pairLeft b p∈U) (hneq : p.1≠p.2)
    (hp : JFour.IsInteriorPoint (d p.1)) (heq : d p.1=d p.2) :
    Nonempty (PairCoverData d U p) := by
  obtain ⟨ρ,V,B,hρ,hρc,hρb,hsU,hV,hpV,hVc,hBc,hsB,hfB,hgB,hBsafe,hpairs⟩ :=
    exists_local_relative_buffers d hd U hU p b hmove hneq hp heq
  obtain ⟨W,hW,hpW,hWV,hWc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := p)) hV (singleton_subset_iff.mpr hpV)
  exact ⟨{
    swapped := b
    bump := ρ
    pairBuffer := V
    pairCore := closure W
    sourceBuffer := B
    smooth_bump := hρ
    compact_support := hρc
    bump_bounds := hρb
    support_permitted := hsU
    open_pairBuffer := hV
    center_in_buffer := hpV
    compact_closure := hVc
    compact_pairCore := hWc
    center_in_core := mem_interior.mpr ⟨W,subset_closure,hW,hpW (mem_singleton _)⟩
    core_subset_buffer := hWV
    compact_sourceBuffer := hBc
    support_subset_source := hsB
    fst_buffer := hfB
    snd_buffer := hgB
    chart_safe := hBsafe
    left_one := fun q hq => (hpairs q hq).1
    right_zero := fun q hq => (hpairs q hq).2 }⟩

/-- Raw finite relative cover on the SAME original map d and pair set K.
No rank, local-chart-cover or successful perturbation certificate is used. -/
theorem finite_relative_pair_cover
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (S U : Set ℂ) (hU : IsOpen U)
    (hinterior : ∀ z∈S, JFour.IsInteriorPoint (d z))
    (hprotected : InjOn d (S \ U))
    (K : Set (ℂ × ℂ)) (hK : IsCompact K)
    (hKS : K⊆S ×ˢ S) (hneq : ∀ p∈K, p.1≠p.2) :
    ∃ (t : Finset (coincidences d K))
      (data : ∀ p : coincidences d K, PairCoverData d U p),
      coincidences d K ⊆ ⋃ i∈t, interior (data i).pairCore := by
  classical
  let Z := coincidences d K
  have hZ : IsCompact Z := hK.inter_right
    (isClosed_eq (hd.continuous.comp continuous_fst) (hd.continuous.comp continuous_snd))
  have hlocal (i : Z) : Nonempty (PairCoverData d U i) := by
    have hiS := hKS i.property.1
    have hmove : i.val.1∈U ∨ i.val.2∈U := by
      by_contra! hn
      exact hneq i i.property.1
        (hprotected ⟨hiS.1,hn.1⟩ ⟨hiS.2,hn.2⟩ i.property.2)
    have hb : ∃ b : Bool, pairLeft b i∈U := by
      rcases hmove with h | h
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
    obtain ⟨b,hb⟩ := hb
    exact exists_pair_cover_data d hd U hU i b hb (hneq i i.property.1)
      (hinterior i.val.1 hiS.1) i.property.2
  let data : ∀ p : Z, PairCoverData d U p := fun p => Classical.choice (hlocal p)
  obtain ⟨t,ht⟩ := hZ.elim_finite_subcover (fun i => interior (data i).pairCore)
    (fun _ => isOpen_interior)
    (fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,(data ⟨p,hp⟩).center_in_core⟩)
  exact ⟨t,data,ht⟩

theorem relativeFinitePairCoverTarget_holds : relativeFinitePairCoverTarget := by
  intro X _ _ _ _ d hd S U _ hU hinterior hprotected K hK hKS hneq
  exact finite_relative_pair_cover d hd S U hU hinterior hprotected K hK hKS hneq

/-- A real coincidence forces a genuinely nonempty selected index set. -/
theorem selected_indices_nonempty
    {d : ℂ → X} {K : Set (ℂ × ℂ)} {U : Set ℂ}
    (t : Finset (coincidences d K))
    (data : ∀ p : coincidences d K, PairCoverData d U p)
    (hcover : coincidences d K ⊆ ⋃ i∈t, interior (data i).pairCore)
    (hne : (coincidences d K).Nonempty) : t.Nonempty := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp (hcover hp)
  exact ⟨i,hi⟩

#print axioms relativeFinitePairCoverTarget_holds
end Poincare4D.ActualRelativePairCover
