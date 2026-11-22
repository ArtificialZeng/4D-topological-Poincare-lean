import B2CIntrinsicFlowRoomR3b

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Topology Classical
namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap DifferentialGeometry.Analysis.ODE

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P} {Z : RelTriad U}
  {D : BoundaryData Z} {A : AdmissibleInputR3 D} {S : AdmissibleState A} {p q : W U}

private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

variable {J : B2CIntrinsicPairWindowR3b S p q} {G : B2CIntrinsicChartBackgroundR3b J}
  {E : B2CIntrinsicStripR3b G} (F : B2CIntrinsicFlowR3b E)

def B2CIntrinsicFlowR3b.projection (c : ℝ) (x : W U) : W U :=
  F.flow (S.val.f x-c) x

theorem B2CIntrinsicFlowR3b.projection_smooth (c : ℝ) :
    ContMDiff fiveModel fiveModel ∞ (F.projection c) := by
  have hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ S.val.f :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.val.smooth
  exact F.smooth.comp ((hg.sub contMDiff_const).prodMk contMDiff_id)

private theorem intrinsic_read_derivative_zero (c : ℝ) {ν : W U → ℝ}
    (hν : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ ν) (x : W U)
    (hUnit : dfV fiveModel S.val.f E.V x = -1) :
    (mfderiv fiveModel 𝓘(ℝ,ℝ) (ν ∘ F.projection c) x) (E.V x) = 0 := by
  let t₀ : ℝ → ℝ := fun t => t + (S.val.f (F.flow t x)-c)
  let k : ℝ → ℝ := fun t => ν (F.flow t x)
  have hheight := F.hasDerivAt_f_flow x 0
  rw [F.initial,hUnit] at hheight
  have hTime : HasDerivAt t₀ 0 0 := by
    have h := (hasDerivAt_id (0:ℝ)).add (hheight.sub_const c)
    change HasDerivAt ((id : ℝ → ℝ) + (fun t => S.val.f (F.flow t x)-c)) 0 0
    simpa only [add_neg_cancel] using h
  have hk : Differentiable ℝ k := fun t =>
    (hasDerivAt_df_comp_integralCurve ν hν E.V (F.integral x) t).differentiableAt
  have hComp : HasDerivAt (k ∘ t₀) 0 0 := by
    simpa only [mul_zero] using ((hk (t₀ 0)).hasDerivAt.comp 0 hTime)
  have hp := hasDerivAt_df_comp_integralCurve (ν ∘ F.projection c)
    (hν.comp (F.projection_smooth c)) E.V (F.integral x) 0
  rw [F.initial] at hp
  have he : k ∘ t₀ = (fun t => (ν ∘ F.projection c) (F.flow t x)) := by
    funext t
    simp [k,t₀,B2CIntrinsicFlowR3b.projection,F.add]
  rw [he] at hComp
  exact hp.deriv.symm.trans hComp.deriv

/-- Separation required from the intrinsic general-position and
section-footprint construction. The actual read is the flow at the
literal unit time. No height move or cutoff is assumed. -/
structure B2CIntrinsicSeparationR3b where
  c : ℝ
  c_mid : c ∈ Ioo (S.val.f p) (S.val.f q)
  regular : Opens (W U)
  zeroZone : Opens (W U)
  oneZone : Opens (W U)
  separate_zones : Disjoint (zeroZone : Set (W U)) oneZone
  cover : S.val.f ⁻¹' Ioo J.a J.b ⊆ zeroZone ∪ oneZone ∪ regular
  regular_unit : (regular : Set (W U)) ⊆ J.carrierBand \ normalSmallBalls G.chart
  lower_in_zero : p ∈ zeroZone
  upper_in_one : q ∈ oneZone
  excluded_in_zero : ∀ x, (x ∉ originalCancellationRoom D ∨ ¬ nativeModel.IsInteriorPoint x) →
    S.val.f x ∈ Ioo J.a J.b → x ∈ zeroZone
  zeroFoot : Set (W U)
  oneFoot : Set (W U)
  zero_closed : IsClosed zeroFoot
  one_closed : IsClosed oneFoot
  separate_feet : Disjoint zeroFoot oneFoot
  read_zero : MapsTo (F.projection c) ((regular : Set (W U)) ∩ zeroZone) zeroFoot
  read_one : MapsTo (F.projection c) ((regular : Set (W U)) ∩ oneZone) oneFoot

/-- The two separated section footprints give a genuine ambient-smooth
relative cutoff. Its derivative on the carrier is proved from the strip. -/
theorem intrinsic_cutoff_of_separated_footprintsR3b [SigmaCompactSpace (W U)]
    (H : B2CIntrinsicSeparationR3b F) :
    ∃ C : B2CChunkTrajectoryCutoff S.val p q, C.a = J.a ∧ C.b = J.b := by
  let : LocallyCompactSpace (Fin 5 → ℝ) := inferInstance
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) :=
    fiveModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) :=
    ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  obtain ⟨ν,hν0,hν1,hν01⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed fiveModel
      (n := ⊤) H.zero_closed H.one_closed H.separate_feet
  have h0 (x : W U) (hx : x ∈ H.zeroFoot) : ν x = 0 :=
    (show (fun y => ν y) =ᶠ[𝓝 x] (fun _ => 0) from hν0.filter_mono (nhds_le_nhdsSet hx)).eq_of_nhds
  have h1 (x : W U) (hx : x ∈ H.oneFoot) : ν x = 1 :=
    (show (fun y => ν y) =ᶠ[𝓝 x] (fun _ => 1) from hν1.filter_mono (nhds_le_nhdsSet hx)).eq_of_nhds
  let k := ν ∘ F.projection H.c
  have hk : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ k := ν.contMDiff.comp (F.projection_smooth H.c)
  let μ : W U → ℝ := fun x => if x ∈ H.zeroZone then 0 else if x ∈ H.oneZone then 1 else
    if x ∈ H.regular then k x else 0
  have hμ0 (x : W U) (hx : x ∈ H.zeroZone) : μ x = 0 := by simp [μ,hx]
  have hμ1 (x : W U) (hx : x ∈ H.oneZone) : μ x = 1 := by
    have hn : x ∉ H.zeroZone := fun he => disjoint_left.mp H.separate_zones he hx
    simp [μ,hn,hx]
  have hμr (x : W U) (hx : x ∈ H.regular) : μ x = k x := by
    by_cases hz : x ∈ H.zeroZone
    · exact (hμ0 x hz).trans (h0 _ (H.read_zero ⟨hx,hz⟩)).symm
    by_cases ho : x ∈ H.oneZone
    · exact (hμ1 x ho).trans (h1 _ (H.read_one ⟨hx,ho⟩)).symm
    simp [μ,hz,ho,hx]
  have hGerm (O : Opens (W U)) (g : W U → ℝ)
      (h : EqOn μ g O) {x : W U} (hx : x ∈ O) : μ =ᶠ[𝓝 x] g := by
    filter_upwards [O.isOpen.mem_nhds hx] with y hy
    exact h hy
  have hLow {x : W U} (hx : x ∈ H.zeroZone) :
      μ =ᶠ[𝓝 x] (fun _ => 0) := hGerm H.zeroZone _ (fun _ hx => hμ0 _ hx) hx
  have hHigh {x : W U} (hx : x ∈ H.oneZone) :
      μ =ᶠ[𝓝 x] (fun _ => 1) := hGerm H.oneZone _ (fun _ hx => hμ1 _ hx) hx
  have hReg {x : W U} (hx : x ∈ H.regular) : μ =ᶠ[𝓝 x] k :=
    hGerm H.regular _ (fun _ hx => hμr _ hx) hx
  have hSmooth (x : W U) (hx : S.val.f x ∈ Ioo J.a J.b) :
      ContMDiffAt fiveModel 𝓘(ℝ,ℝ) ∞ μ x := by
    rcases H.cover hx with (hl | hu) | hr
    · exact contMDiffAt_const.congr_of_eventuallyEq (hLow hl)
    · exact contMDiffAt_const.congr_of_eventuallyEq (hHigh hu)
    · exact (hk x).congr_of_eventuallyEq (hReg hr)
  have hKernel (x : W U) (hx : S.val.f x ∈ Ioo J.a J.b) :
      (mfderiv fiveModel 𝓘(ℝ,ℝ) μ x) (E.V x) = 0 := by
    rcases H.cover hx with (hl | hu) | hr
    · rw [(hLow hl).mfderiv_eq,mfderiv_const]
      rfl
    · rw [(hHigh hu).mfderiv_eq,mfderiv_const]
      rfl
    · rw [(hReg hr).mfderiv_eq]
      exact intrinsic_read_derivative_zero F H.c ν.contMDiff x (E.unit x (H.regular_unit hr))
  refine ⟨{ a := J.a
            b := J.b
            a_nonneg := (A.δ_pos.trans J.a_in).le
            b_le_one := by linarith [A.δ_pos,J.b_in]
            hp := J.p_in
            hq := J.q_in
            pair_only := fun x hCrit hx => (J.critical_closed x hCrit).mp (Ioo_subset_Icc_self hx)
            cutoff := μ
            smooth := fun x hx => (hSmooth x hx).contMDiffWithinAt
            unit_interval := ?_
            regular_descent := ?_
            lower_germ := hLow H.lower_in_zero
            upper_germ := hHigh H.upper_in_one
            excluded_germ := fun x hx hw => hLow (H.excluded_in_zero x hx hw) },rfl,rfl⟩
  · intro x
    unfold μ
    split_ifs
    · exact ⟨le_rfl,zero_le_one⟩
    · exact ⟨zero_le_one,le_rfl⟩
    · exact hν01 _
    · exact ⟨le_rfl,zero_le_one⟩
  · intro x hx hw hc
    have hX : x ∉ G.crit := fun h => hc ((G.critical x).mp h).1
    exact ⟨E.V x,E.neg x ⟨hx,Ioo_subset_Icc_self hw⟩ hX,hKernel x hw⟩

end Poincare4D.B2S.StandaloneR3b
