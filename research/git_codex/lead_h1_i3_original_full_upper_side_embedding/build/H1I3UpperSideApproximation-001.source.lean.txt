import H1I3UpperSideProtected
import H1I3UpperSideAux

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3UpperSide
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open DifferentialGeometry.Topology.IndexOnePartner
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic I3UpperSideAux
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
  {N : NeatFrontier U X} {L A : Path p q}

/-- Use the existing five-dimensional auxiliary zero slice with an arbitrary
open diagonal in the actual native four-dimensional side. -/
theorem embed_native_loop_in_diagonal {g : ℝ → sideBase U s}
    {V K : Set ℝ} {O : Set (sideBase U s × sideBase U s)}
    (hO : IsOpen O) (hdiag : ∀ x, (x,x) ∈ O)
    (hV : IsOpen V) (hVper : ∀ θ, θ ∈ V ↔ θ+1 ∈ V)
    (hK : IsClosed K) (hKper : ∀ θ, θ ∈ K ↔ θ+1 ∈ K) (hKV : K ⊆ V) :
    ContMDiff 𝓘(ℝ) sideModel ∞ g → Periodic g 1 →
    (∀ θ ∈ V, mfderiv 𝓘(ℝ) sideModel g θ 1 ≠ 0) →
    (∀ θ θ', θ ∈ V → θ' ∈ V → g θ = g θ' → ∃ k : ℤ, θ' = θ+k) →
    ∃ g' : ℝ → sideBase U s, ContMDiff 𝓘(ℝ) sideModel ∞ g' ∧
      Periodic g' 1 ∧ EqOn g' g K ∧
      (∀ θ, mfderiv 𝓘(ℝ) sideModel g' θ 1 ≠ 0) ∧
      (∀ θ θ', g' θ = g' θ' → ∃ k : ℤ, θ' = θ+k) ∧
      ∀ θ, (g θ,g' θ) ∈ O := by
  intro hg hp hr hi
  let V' : Set (ℝ × ℝ) := V ×ˢ univ
  let K' : Set (ℝ × ℝ) := K ×ˢ univ
  let h : ℝ → ℝ → sideBase U s × ℝ := fun θ _ => (g θ,0)
  have hs : ContMDiff 𝓘(ℝ,ℝ × ℝ) (productModel sideModel) ∞ (uncurry h) :=
    contMDiff_lift sideModel (hg.comp contDiff_fst.contMDiff)
  have hper (θ s : ℝ) : h (θ+1) s = h θ s := Prod.ext (hp θ) rfl
  have hz (θ s : ℝ) : (h θ s).2 = 0 := rfl
  have hV' : IsOpen V' := hV.prod isOpen_univ
  have hK' : IsClosed K' := hK.prod isClosed_univ
  have hVp (θ s : ℝ) : (θ,s) ∈ V' ↔ (θ+1,s) ∈ V' :=
    ⟨fun h => ⟨(hVper θ).mp h.1,h.2⟩,fun h => ⟨(hVper θ).mpr h.1,h.2⟩⟩
  have hKp (θ s : ℝ) : (θ,s) ∈ K' ↔ (θ+1,s) ∈ K' :=
    ⟨fun h => ⟨(hKper θ).mp h.1,h.2⟩,fun h => ⟨(hKper θ).mpr h.1,h.2⟩⟩
  have hVreg (z : ℝ × ℝ) (hz : z ∈ V') :
      mfderiv 𝓘(ℝ) (productModel sideModel) (fun θ => h θ z.2) z.1 (1:ℝ) ≠ 0 :=
    lift_immersion sideModel hg z.1 (hr z.1 hz.1)
  have hVinj (θ θ' s : ℝ) (hθ : (θ,s) ∈ V') (hθ' : (θ',s) ∈ V')
      (e : h θ s = h θ' s) : ∃ k : ℤ, θ' = θ+k :=
    hi θ θ' hθ.1 hθ'.1 (congrArg Prod.fst e)
  let O' : Set ((sideBase U s × ℝ) × (sideBase U s × ℝ)) :=
    (Prod.map Prod.fst Prod.fst) ⁻¹' O
  have hO' : IsOpen O' := hO.preimage (continuous_fst.prodMap continuous_fst)
  obtain ⟨h',hh',hp',hz',he,hnear,hEmb⟩ :=
    exists_embedded_slices (by decide : 5 ≤ 5) (contMDiff_snd sideModel)
      (fun x _ => snd_not_isCriticalPointAt sideModel x)
      hs hper hz hV' hVp hK' hKp (fun _ k => ⟨hKV k.1,k.2⟩) hVreg hVinj
      hO' (fun x => hdiag x.1)
  let c : ℝ → sideBase U s × ℝ := fun θ => h' θ 0
  have hc : ContMDiff 𝓘(ℝ) (productModel sideModel) ∞ c :=
    hh'.comp ((contDiff_id.prodMk contDiff_const).contMDiff)
  have hE := hEmb 0 ⟨le_rfl,zero_le_one⟩
  refine ⟨Prod.fst ∘ c,contMDiff_fst_comp sideModel hc,
    fun θ => congrArg Prod.fst (hp' θ 0),?_,?_,?_,fun θ => hnear θ 0⟩
  · intro θ hθ
    exact congrArg Prod.fst (he θ 0 ⟨hθ,mem_univ _⟩)
  · intro θ
    exact descent_immersion sideModel hc (fun t => hz' t 0) θ (hE.1 θ)
  · intro θ θ' e
    exact hE.2 θ θ' (Prod.ext e ((hz' θ 0).trans (hz' θ' 0).symm))

variable (T : PreparedTipPair R m b N s L A)

theorem upperCurve_embedded_approx
    (D : MiddleWindows (upperSidePath T).toContinuousMap (sideBand R m b s) (Icc T.a T.d)) :
    ∃ g : ℝ → sideBase U s, ContMDiff 𝓘(ℝ) sideModel ∞ g ∧ Periodic g 1 ∧
      EqOn g (upperCurve T) (upperFixed T) ∧
      (∀ θ, mfderiv 𝓘(ℝ) sideModel g θ 1 ≠ 0) ∧
      (∀ θ θ', g θ = g θ' → ∃ k : ℤ, θ' = θ+k) ∧
      ∀ t ∈ Icc T.a T.d, (t,g (T.sampleTime t)) ∈ D.control.domain := by
  let read : C(I,sideBase U s) :=
    ⟨fun t => upperCurve T (T.sampleTime t),
      (upperCurve_continuous T).comp (T.sampleTime_continuous.comp continuous_subtype_val)⟩
  obtain ⟨O,hO,hdiag,hcontrol⟩ :=
    open_diagonal_for_read isClosed_Icc D read (fun t _ => actual_upper_graph T D t)
  obtain ⟨g,hg,hp,he,hclose⟩ :=
    exists_smooth_loop_approx (upperCurve_continuous T) (upperCurve_periodic T) (upperWide_open T)
      (periodicWindow_periodic _) (upperCurve_smooth T) (upperEnvelope_closed T)
      (periodicWindow_periodic _) (upperEnvelope_subset_wide T) hO hdiag
  have hread (t : I) (ht : t ∈ Icc T.a T.d) :
      (t,g (T.sampleTime t)) ∈ D.control.domain :=
    hcontrol t ht _ (hclose (T.sampleTime t))
  have hsub := (upperSlice_subset_envelope T).trans (upperEnvelope_subset_wide T)
  have hr (θ : ℝ) (ht : θ ∈ upperSlice T) : mfderiv 𝓘(ℝ) sideModel g θ 1 ≠ 0 := by
    have hEq : g =ᶠ[𝓝 θ] upperCurve T := by
      filter_upwards [(upperSlice_open T).mem_nhds ht] with u hu
      exact he u (upperSlice_subset_envelope T hu)
    rw [hEq.mfderiv_eq]
    exact upperCurve_regular T (hsub ht)
  have hi (θ θ' : ℝ) (hθ : θ ∈ upperSlice T) (hθ' : θ' ∈ upperSlice T) (e : g θ = g θ') :
      ∃ k : ℤ, θ' = θ+k :=
    upperCurve_protected_inj T θ θ' (hsub hθ) (hsub hθ')
      ((he θ (upperSlice_subset_envelope T hθ)).symm.trans
      (e.trans (he θ' (upperSlice_subset_envelope T hθ'))))
  let current : C(I,sideBase U s) :=
    ⟨fun t => g (T.sampleTime t),hg.continuous.comp (T.sampleTime_continuous.comp continuous_subtype_val)⟩
  obtain ⟨Q,hQ,hQdiag,hQcontrol⟩ := open_diagonal_for_read isClosed_Icc D current hread
  obtain ⟨g',hg',hp',he',hr',hi',hnear⟩ :=
    embed_native_loop_in_diagonal hQ hQdiag (upperSlice_open T) (periodicWindow_periodic _)
      (upperFixed_closed T) (periodicWindow_periodic _) (upperFixed_subset_slice T) hg hp hr hi
  exact ⟨g',hg',hp',fun θ h => (he' h).trans
    (he θ (upperSlice_subset_envelope T (upperFixed_subset_slice T h))),hr',hi',
    fun t ht => hQcontrol t ht _ (hnear (T.sampleTime t))⟩

end Poincare4D.H1.Handle.I3UpperSide
