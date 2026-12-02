import H1I3FullLowerProtected

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3SmoothMiddle.FullLowerWindows
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open DifferentialGeometry.Topology.IndexOnePartner
open I3Middle I3StrictLower I3NativePeriodic I3AuxiliaryModel
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
  {s : Side} {p q : W U} {L A : Path p q}
  {T : PreparedTipPair R m b N s L A} {D : EmbeddedLowerMiddle T}
  (B : FullLowerWindows D)

theorem graph_diagonal (g : ℝ → PhysicalInterior U) (hg : Continuous g)
    (hread : ∀ t ∈ Icc T.a T.d, (t,(g (T.sampleTime t)).val) ∈ B.targetGraph) :
    ∃ O : Set (PhysicalInterior U × PhysicalInterior U), IsOpen O ∧
      (∀ x, (x,x) ∈ O) ∧ ∀ t ∈ Icc T.a T.d, ∀ y, (g (T.sampleTime t), y) ∈ O →
        (t,y.val) ∈ B.targetGraph := by
  let read : I → PhysicalInterior U := fun t => g (T.sampleTime t)
  have hr : Continuous read :=
    hg.comp (T.sampleTime_continuous.comp continuous_subtype_val)
  let bad : Set (I × (PhysicalInterior U × PhysicalInterior U)) :=
    {z | z.1 ∈ Icc T.a T.d ∧ read z.1 = z.2.1 ∧ (z.1,z.2.2.val) ∉ B.targetGraph}
  have ht : Continuous (fun z : I × (PhysicalInterior U × PhysicalInterior U) =>
      (z.1,z.2.2.val)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd.snd)
  have hbad : IsClosed bad :=
    (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_eq (hr.comp continuous_fst) continuous_snd.fst).inter
        (B.targetGraph_open.preimage ht).isClosed_compl)
  refine ⟨(Prod.snd '' bad)ᶜ,(isClosedMap_snd_of_compactSpace _ hbad).isOpen_compl,?_,?_⟩
  · rintro x ⟨⟨t,xy⟩,ht,hxy⟩
    change xy = (x,x) at hxy
    subst xy
    exact ht.2.2 ((show read t = x from ht.2.1) ▸ hread t ht.1)
  · intro t ht y hy
    by_contra h
    exact hy ⟨(t,read t,y),⟨ht,rfl,h⟩,rfl⟩

/-- Use the existing six-dimensional auxiliary zero slice with an arbitrary
open diagonal in the actual native five-dimensional interior. -/
theorem embed_native_loop_in_diagonal {g : ℝ → PhysicalInterior U}
    {V K : Set ℝ} {O : Set (PhysicalInterior U × PhysicalInterior U)}
    (hO : IsOpen O) (hdiag : ∀ x, (x,x) ∈ O)
    (hV : IsOpen V) (hVper : ∀ θ, θ ∈ V ↔ θ+1 ∈ V)
    (hK : IsClosed K) (hKper : ∀ θ, θ ∈ K ↔ θ+1 ∈ K) (hKV : K ⊆ V) :
    let _ := physicalAtlas U
    ContMDiff 𝓘(ℝ) physicalModel ∞ g → Periodic g 1 →
    (∀ θ ∈ V, mfderiv 𝓘(ℝ) physicalModel g θ 1 ≠ 0) →
    (∀ θ θ', θ ∈ V → θ' ∈ V → g θ = g θ' → ∃ k : ℤ, θ' = θ+k) →
    ∃ g' : ℝ → PhysicalInterior U, ContMDiff 𝓘(ℝ) physicalModel ∞ g' ∧
      Periodic g' 1 ∧ EqOn g' g K ∧
      (∀ θ, mfderiv 𝓘(ℝ) physicalModel g' θ 1 ≠ 0) ∧
      (∀ θ θ', g' θ = g' θ' → ∃ k : ℤ, θ' = θ+k) ∧
      ∀ θ, (g θ,g' θ) ∈ O := by
  let _ := physicalAtlas U
  let _ : IsManifold physicalModel ∞ (PhysicalInterior U) := physicalInterior_manifold U
  change ContMDiff 𝓘(ℝ) physicalModel ∞ g → _
  intro hg hp hr hi
  let V' : Set (ℝ × ℝ) := V ×ˢ univ
  let K' : Set (ℝ × ℝ) := K ×ˢ univ
  let h : ℝ → ℝ → PhysicalInterior U × ℝ := fun θ _ => (g θ,0)
  have hs : ContMDiff 𝓘(ℝ,ℝ × ℝ) (productModel physicalModel) ∞ (uncurry h) :=
    contMDiff_lift physicalModel (hg.comp contDiff_fst.contMDiff)
  have hper (θ s : ℝ) : h (θ+1) s = h θ s := Prod.ext (hp θ) rfl
  have hz (θ s : ℝ) : (h θ s).2 = 0 := rfl
  have hV' : IsOpen V' := hV.prod isOpen_univ
  have hK' : IsClosed K' := hK.prod isClosed_univ
  have hVp (θ s : ℝ) : (θ,s) ∈ V' ↔ (θ+1,s) ∈ V' :=
    ⟨fun h => ⟨(hVper θ).mp h.1,h.2⟩,fun h => ⟨(hVper θ).mpr h.1,h.2⟩⟩
  have hKp (θ s : ℝ) : (θ,s) ∈ K' ↔ (θ+1,s) ∈ K' :=
    ⟨fun h => ⟨(hKper θ).mp h.1,h.2⟩,fun h => ⟨(hKper θ).mpr h.1,h.2⟩⟩
  have hVreg (z : ℝ × ℝ) (hz : z ∈ V') :
      mfderiv 𝓘(ℝ) (productModel physicalModel) (fun θ => h θ z.2) z.1 (1:ℝ) ≠ 0 :=
    lift_immersion physicalModel hg z.1 (hr z.1 hz.1)
  have hVinj (θ θ' s : ℝ) (hθ : (θ,s) ∈ V') (hθ' : (θ',s) ∈ V')
      (e : h θ s = h θ' s) : ∃ k : ℤ, θ' = θ+k :=
    hi θ θ' hθ.1 hθ'.1 (congrArg Prod.fst e)
  let O' : Set ((PhysicalInterior U × ℝ) × (PhysicalInterior U × ℝ)) :=
    (Prod.map Prod.fst Prod.fst) ⁻¹' O
  have hO' : IsOpen O' := hO.preimage (continuous_fst.prodMap continuous_fst)
  obtain ⟨h',hh',hp',hz',he,hnear,hEmb⟩ :=
    exists_embedded_slices (by decide : 5 ≤ 6) (contMDiff_snd physicalModel)
      (fun x _ => snd_not_isCriticalPointAt physicalModel x)
      hs hper hz hV' hVp hK' hKp (fun _ k => ⟨hKV k.1,k.2⟩) hVreg hVinj
      hO' (fun x => hdiag x.1)
  let c : ℝ → PhysicalInterior U × ℝ := fun θ => h' θ 0
  have hc : ContMDiff 𝓘(ℝ) (productModel physicalModel) ∞ c :=
    hh'.comp ((contDiff_id.prodMk contDiff_const).contMDiff)
  have hE := hEmb 0 ⟨le_rfl,zero_le_one⟩
  refine ⟨Prod.fst ∘ c,contMDiff_fst_comp physicalModel hc,
    fun θ => congrArg Prod.fst (hp' θ 0),?_,?_,?_,fun θ => hnear θ 0⟩
  · intro θ hθ
    exact congrArg Prod.fst (he θ 0 ⟨hθ,mem_univ _⟩)
  · intro θ
    exact descent_immersion physicalModel hc (fun t => hz' t 0) θ (hE.1 θ)
  · intro θ θ' e
    exact hE.2 θ θ' (Prod.ext e ((hz' θ 0).trans (hz' θ' 0).symm))

/-- Each approximation is controlled by the same open graph, with its
diagonal centered on the current actual read. -/
theorem exists_embedded_read :
    let _ := physicalAtlas U
    ∃ g : ℝ → PhysicalInterior U, ContMDiff 𝓘(ℝ) physicalModel ∞ g ∧ Periodic g 1 ∧
      EqOn g B.doubledCurve B.fixed ∧
      (∀ θ, mfderiv 𝓘(ℝ) physicalModel g θ 1 ≠ 0) ∧
      (∀ θ θ', g θ = g θ' → ∃ k : ℤ, θ' = θ+k) ∧
      ∀ t ∈ Icc T.a T.d, (t,(g (T.sampleTime t)).val) ∈ B.targetGraph := by
  let _ := physicalAtlas U
  let _ : IsManifold physicalModel ∞ (PhysicalInterior U) := physicalInterior_manifold U
  obtain ⟨O,hO,hdiag,hcontrol⟩ := B.graph_diagonal B.doubledCurve
    B.doubledCurve_continuous (fun _ ht => B.enlarged_actual_graph ht)
  obtain ⟨g,hg,hp,he,hclose⟩ :=
    exists_smooth_loop_approx B.doubledCurve_continuous B.doubledCurve_periodic B.wide_open
      (periodicWindow_periodic _) B.doubledCurve_smooth B.envelope_closed
      (periodicWindow_periodic _) B.envelope_subset_wide hO hdiag
  have hread (t : I) (ht : t ∈ Icc T.a T.d) :
      (t,(g (T.sampleTime t)).val) ∈ B.targetGraph :=
    hcontrol t ht _ (hclose (T.sampleTime t))
  have hsub := B.slice_subset_envelope.trans B.envelope_subset_wide
  have hr (θ : ℝ) (ht : θ ∈ B.slice) : mfderiv 𝓘(ℝ) physicalModel g θ 1 ≠ 0 := by
    have hEq : g =ᶠ[𝓝 θ] B.doubledCurve := by
      filter_upwards [B.slice_open.mem_nhds ht] with u hu
      exact he u (B.slice_subset_envelope hu)
    rw [hEq.mfderiv_eq]
    exact B.doubledCurve_regular θ (hsub ht)
  have hi (θ θ' : ℝ) (hθ : θ ∈ B.slice) (hθ' : θ' ∈ B.slice) (e : g θ = g θ') :
      ∃ k : ℤ, θ' = θ+k :=
    B.doubledCurve_inj θ θ' (hsub hθ) (hsub hθ') ((he θ (B.slice_subset_envelope hθ)).symm.trans
      (e.trans (he θ' (B.slice_subset_envelope hθ'))))
  obtain ⟨Q,hQ,hQdiag,hQcontrol⟩ := B.graph_diagonal g hg.continuous hread
  obtain ⟨g',hg',hp',he',hr',hi',hnear⟩ :=
    embed_native_loop_in_diagonal hQ hQdiag B.slice_open (periodicWindow_periodic _)
      B.fixed_closed (periodicWindow_periodic _) B.fixed_subset_slice hg hp hr hi
  exact ⟨g',hg',hp',fun θ h => (he' h).trans
      (he θ (B.slice_subset_envelope (B.fixed_subset_slice h))),hr',hi',
    fun t ht => hQcontrol t ht _ (hnear (T.sampleTime t))⟩

end Poincare4D.H1.Handle.I3SmoothMiddle.FullLowerWindows
