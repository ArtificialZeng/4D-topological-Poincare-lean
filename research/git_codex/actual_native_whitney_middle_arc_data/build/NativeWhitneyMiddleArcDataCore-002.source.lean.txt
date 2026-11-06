import NativeWhitneyMiddleArcDataLiteral
import NativeWhitneySphereMiddleTubeCore
import NativeWhitneyMiddleTubeChartCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology

namespace Poincare4D.ActualNativeWhitneyMiddleArcData
open ManifoldRelativeImmersion (IPlane JFour)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel middleTubeOverlap)
open ActualNativeWhitneySphereMiddleTube (nativeWhitneySphereMiddleTubeTarget_holds)
open ActualNativeWhitneyDiskMiddleTube (nativeWhitneyDiskMiddleTubeTarget_holds)
open ActualNativeWhitneyMiddleTubeChart (nativeWhitneyMiddleTubeChartTarget_holds)

private theorem open_interval_around_trimmed {a b : ℝ} (hab : a ≤ b)
    {O : Set ℝ} (hO : IsOpen O) (hK : Icc a b ⊆ O) :
    ∃ l u : ℝ, l < a ∧ b < u ∧ Ioo l u ⊆ O := by
  obtain ⟨ε,hε,hThick⟩ := isCompact_Icc.exists_cthickening_subset_open hO hK
  refine ⟨a - ε,b + ε,by linarith,by linarith,?_⟩
  intro t ht
  apply hThick
  rcases lt_or_ge t a with hta | hta
  · apply Metric.mem_cthickening_of_dist_le t a ε (Icc a b) ⟨le_rfl,hab⟩
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hta.le)]
    linarith [ht.1]
  · rcases le_or_gt t b with htb | htb
    · exact self_subset_cthickening (Icc a b) ⟨hta,htb⟩
    · apply Metric.mem_cthickening_of_dist_le t b ε (Icc a b) ⟨hab,le_rfl⟩
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr htb.le)]
      linarith [ht.2]

/-- The same chart recovers the original source curve from the original
physical edge. Its old physical regularity forces native regularity. -/
private theorem native_middle_arc_of_chart
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (W : Set ℂ) (U sheet : Set X) (ρ l u : ℝ) (d : ℂ → X)
    (γ : ℝ → ℂ) (A : ℝ → X)
    (hρ : 0 < ρ) (hW : IsOpen W) (hSource : Φ.source = W ×ˢ ball (0 : ℂ) ρ)
    (hTarget : Φ.target ⊆ U) (hSheet : ∀ z ∈ Φ.source, Φ z ∈ sheet ↔ z.2 = 0)
    (hd : ContMDiff IPlane JFour ∞ d)
    (hAxis : ∀ z ∈ W, Φ (z,0) = d z ∧ Φ.symm (d z) = (z,0))
    (hKernel : ∀ z ∈ W, ∀ v : TangentSpace JFour (d z),
      (mfderiv JFour TubeModel Φ.symm (d z) v).2 = 0 ↔
        v ∈ LinearMap.range (mfderiv IPlane JFour d z).toLinearMap)
    (hγW : MapsTo γ (Ioo l u) W) (hγInj : InjOn γ (Ioo l u))
    (hdγ : ∀ t ∈ Ioo l u, d (γ t) = A t)
    (hA : ContMDiff 𝓘(ℝ,ℝ) JFour ∞ A)
    (hAreg : ∀ t ∈ Ioo l u, mfderiv 𝓘(ℝ,ℝ) JFour A t (1 : ℝ) ≠ 0) :
    nativeMiddleArcChartProperty Φ W U sheet ρ l u d γ A := by
  have hZeroMem (z : ℂ) (hz : z ∈ W) : (z,0) ∈ Φ.source := by
    rw [hSource]
    exact ⟨hz,mem_ball_self hρ⟩
  have hDTarget (z : ℂ) (hz : z ∈ W) : d z ∈ Φ.target := by
    rw [← (hAxis z hz).1]
    exact Φ.map_source (hZeroMem z hz)
  have hDSheet : MapsTo d W sheet := by
    intro z hz
    rw [← (hAxis z hz).1]
    exact (hSheet _ (hZeroMem z hz)).mpr rfl
  have hAΦ : MapsTo A (Ioo l u) Φ.target := by
    intro t ht
    rw [← hdγ t ht]
    exact hDTarget (γ t) (hγW ht)
  have hARead (t : ℝ) (ht : t ∈ Ioo l u) : Φ.symm (A t) = (γ t,0) := by
    rw [← hdγ t ht]
    exact (hAxis _ (hγW ht)).2
  have hReadSm : ContMDiffOn 𝓘(ℝ,ℝ) TubeModel ∞ (Φ.symm ∘ A) (Ioo l u) :=
    Φ.symm.contMDiffOn.comp hA.contMDiffOn hAΦ
  have hγSm : ContDiffOn ℝ ∞ γ (Ioo l u) :=
    (contMDiff_fst.comp_contMDiffOn hReadSm).contDiffOn.congr
      (fun t ht => (congrArg Prod.fst (hARead t ht)).symm)
  have hγReg (t : ℝ) (ht : t ∈ Ioo l u) : fderiv ℝ γ t (1 : ℝ) ≠ 0 := by
    intro hz
    let lift : ℝ → ℂ × ℂ := fun v => (γ v,0)
    have hEq : A =ᶠ[𝓝 t] Φ ∘ lift := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with v hv
      exact (hdγ v hv).symm.trans (hAxis _ (hγW hv)).1.symm
    have hγD : DifferentiableAt ℝ γ t :=
      (hγSm.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
    have hγMD : MDifferentiableAt 𝓘(ℝ,ℝ) IPlane γ t := hγD.mdifferentiableAt
    have hConst : MDifferentiableAt 𝓘(ℝ,ℝ) IPlane (fun _ : ℝ => (0 : ℂ)) t :=
      mdifferentiableAt_const
    have hLift : MDifferentiableAt 𝓘(ℝ,ℝ) TubeModel lift t := hγMD.prodMk hConst
    have hLiftZero : mfderiv 𝓘(ℝ,ℝ) TubeModel lift t (1 : ℝ) = 0 := by
      rw [mfderiv_prodMk hγMD hConst]
      apply Prod.ext
      · change mfderiv 𝓘(ℝ,ℝ) IPlane γ t (1 : ℝ) = 0
        rw [mfderiv_eq_fderiv]
        exact hz
      · change mfderiv 𝓘(ℝ,ℝ) IPlane (fun _ : ℝ => (0 : ℂ)) t (1 : ℝ) = 0
        have hZero : mfderiv 𝓘(ℝ,ℝ) IPlane (fun _ : ℝ => (0 : ℂ)) t = 0 := mfderiv_const
        exact DFunLike.congr_fun hZero (1 : ℝ)
    have hΦD : MDifferentiableAt TubeModel JFour Φ (lift t) :=
      Φ.mdifferentiableAt (by simp) (hZeroMem _ (hγW ht))
    apply hAreg t ht
    rw [hEq.mfderiv_eq,mfderiv_comp t hΦD hLift]
    change mfderiv TubeModel JFour Φ (lift t)
      (mfderiv 𝓘(ℝ,ℝ) TubeModel lift t (1 : ℝ)) = 0
    rw [hLiftZero,map_zero]
  refine ⟨hρ,hW,hSource,hTarget,hSheet,hγSm,hγInj,hγReg,?_⟩
  intro t ht
  refine ⟨hγW ht,(hAxis _ (hγW ht)).1.trans (hdγ t ht),hARead t ht,hdγ t ht,?_⟩
  exact ⟨hW,hd,hDSheet,hγW ht,hDTarget _ (hγW ht),hKernel _ (hγW ht)⟩

/-- Both actual original middle arcs on one open real interval, with the
same selected disjoint room witnesses and full original sheet incidence. -/
theorem nativeWhitneyMiddleArcDataTarget_holds : nativeWhitneyMiddleArcDataTarget := by
  intro X _ _ _ _ S g R δ Γ Δ hR hδ hδhalf hS hg hSRank hSInt hgRank hgInt
    hΓ hΔ hΓInj hΔInj hA hB hΔBall hVel hRooms
  let K := Icc δ (1 - δ)
  have hKNonempty : δ ≤ 1 - δ := by linarith
  have hK01 : K ⊆ Ioo (0 : ℝ) 1 := by
    intro t ht
    exact ⟨hδ.trans_le ht.1,ht.2.trans_lt (by linarith)⟩
  obtain ⟨U,V,hU,hV,hUV,hAU,hBV,hAvoidU,hAvoidV,hCloseU,hCloseV⟩ := hRooms
  let KD := Δ '' K
  have hKDball : KD ⊆ ball (0 : ℂ) R := by
    rintro _ ⟨t,ht,rfl⟩
    exact hΔBall t (Ioo_subset_Icc_self (hK01 ht))
  have hKDV : g '' KD ⊆ V := by
    rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
    exact hBV ⟨t,ht,rfl⟩
  obtain ⟨FD,DD,WD,ρD,hWD,hKDWD,hWDSub,hρD,hρDD,_hSmD,_hEmbD,hMapD,_hZeroD,_hArcD,hSheetD⟩ :=
    nativeWhitneyDiskMiddleTubeTarget_holds X g Δ R δ V hR hδ hδhalf hg hΔ
      hgRank hgInt hKDball hV hKDV hCloseV
  obtain ⟨e,heSrc,heTgt,_heInv,_heRank,hdS,_hKSc,_hArcSrc,_hKSU,_hInjS,
    M,FS,DS,WS,ρS,_hM,hWS,hKSWS,hWSSub,hρS,hρDS,_hSmS,_hEmbS,hMapS,_hZeroS,_hArcS,hSheetS⟩ :=
    nativeWhitneySphereMiddleTubeTarget_holds X S Γ δ U hδ hδhalf hS hΓ hΓInj
      hSRank hSInt hU hAU hCloseU
  let γS := e ∘ Γ
  let dS := S ∘ e.symm
  let KS := γS '' K
  have hΓSrc : MapsTo Γ (Ioo (0 : ℝ) 1) e.source := by
    intro t ht
    rw [heSrc,mem_compl_iff,mem_singleton_iff]
    exact fun h => (ne_of_gt ht.1) (hΓInj h)
  have hγSCont : ContinuousOn γS (Ioo (0 : ℝ) 1) :=
    e.contMDiffOn.continuousOn.comp hΓ.continuousOn hΓSrc
  have hγSInj : InjOn γS (Ioo (0 : ℝ) 1) := by
    intro t ht s hs hEq
    exact hΓInj (e.toPartialEquiv.injOn (hΓSrc ht) (hΓSrc hs) hEq)
  let OS := Ioo (0 : ℝ) 1 ∩ γS ⁻¹' WS
  let O := OS ∩ Δ ⁻¹' WD
  have hOS : IsOpen OS := hγSCont.isOpen_inter_preimage isOpen_Ioo hWS
  have hO : IsOpen O := hOS.inter (hWD.preimage hΔ)
  have hKO : K ⊆ O := by
    intro t ht
    exact ⟨⟨hK01 ht,hKSWS ⟨t,ht,rfl⟩⟩,hKDWD ⟨t,ht,rfl⟩⟩
  obtain ⟨l,u,hl,hu,hSmall⟩ := open_interval_around_trimmed hKNonempty hO hKO
  have hI01 : Ioo l u ⊆ Ioo (0 : ℝ) 1 := fun _ ht => (hSmall ht).1.1
  have hγSW : MapsTo γS (Ioo l u) WS := fun _ ht => (hSmall ht).1.2
  have hΔW : MapsTo Δ (Ioo l u) WD := fun _ ht => (hSmall ht).2
  have hdSγ (t : ℝ) (ht : t ∈ Ioo l u) : dS (γS t) = (S ∘ Γ) t :=
    congrArg S (e.left_inv (hΓSrc (hI01 ht)))
  obtain ⟨ΦS,hΦSSource,hΦSTargetEq,hΦSMap,hΦSAxis,hΦSKernel⟩ :=
    nativeWhitneyMiddleTubeChartTarget_holds X dS (closedBall (0 : ℂ) M) KS WS U ρS FS DS
      hWS (fun _ hz => (hWSSub hz).1) hρS hρDS.le
  obtain ⟨ΦD,hΦDSource,hΦDTargetEq,hΦDMap,hΦDAxis,hΦDKernel⟩ :=
    nativeWhitneyMiddleTubeChartTarget_holds X g (closedBall (0 : ℂ) R) KD WD V ρD FD DD
      hWD (fun _ hz => (hWDSub hz).1) hρD hρDD.le
  have hΦSTarget : ΦS.target ⊆ U := by
    rw [hΦSTargetEq]
    rintro _ ⟨p,hp,rfl⟩
    exact hMapS hp
  have hΦDTarget : ΦD.target ⊆ V := by
    rw [hΦDTargetEq]
    rintro _ ⟨p,hp,rfl⟩
    exact hMapD hp
  have hΦSSheet (p : ℂ × ℂ) (hp : p ∈ ΦS.source) : ΦS p ∈ range S ↔ p.2 = 0 := by
    rw [hΦSMap]
    exact hSheetS p (hΦSSource ▸ hp)
  have hΦDSheet (p : ℂ × ℂ) (hp : p ∈ ΦD.source) :
      ΦD p ∈ g '' closedBall (0 : ℂ) R ↔ p.2 = 0 := by
    rw [hΦDMap]
    exact hSheetD p (hΦDSource ▸ hp)
  have hSphere := native_middle_arc_of_chart ΦS WS U (range S) ρS l u dS γS (S ∘ Γ)
    hρS hWS hΦSSource hΦSTarget hΦSSheet hdS hΦSAxis hΦSKernel hγSW
    (hγSInj.mono hI01) hdSγ hA (fun t ht => (hVel t (Ioo_subset_Icc_self (hI01 ht))).1)
  have hDisk := native_middle_arc_of_chart ΦD WD V (g '' closedBall (0 : ℂ) R) ρD l u g Δ (g ∘ Δ)
    hρD hWD hΦDSource hΦDTarget hΦDSheet hg hΦDAxis hΦDKernel hΔW
    hΔInj.injOn (fun _ _ => rfl) hB (fun t ht => (hVel t (Ioo_subset_Icc_self (hI01 ht))).2)
  exact ⟨U,V,hU,hV,hUV,hAU,hBV,hAvoidU,hAvoidV,hCloseU,hCloseV,e,ΦS,ΦD,WS,WD,ρS,ρD,l,u,
    heSrc,heTgt,hl,hu,hI01,hSphere,hDisk,hUV.mono hΦSTarget hΦDTarget⟩

end Poincare4D.ActualNativeWhitneyMiddleArcData
#print axioms Poincare4D.ActualNativeWhitneyMiddleArcData.nativeWhitneyMiddleArcDataTarget_holds
