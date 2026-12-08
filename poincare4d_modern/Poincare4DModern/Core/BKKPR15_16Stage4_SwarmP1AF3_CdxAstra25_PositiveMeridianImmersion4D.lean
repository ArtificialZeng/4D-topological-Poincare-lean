import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PositivePairFill4D
import Poincare4DModern.Core.OAI_P1C_AmbientGenericCores4D

/-! Relative immersion on a positive-genus ChildB handle. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private def meridianSlice : Euc2 →L[ℝ] Euc4 :=
  euc2ProdToEuc4CLM.comp (((3/2:ℝ) • ContinuousLinearMap.id ℝ Euc2).prod 0)

private theorem slice_coords (u : Euc2) :
    euc4ToEuc2Prod (meridianSlice u) = ((3/2:ℝ) • u,0) :=
  euc4ToEuc2Prod_euc2ProdToEuc4 _

private theorem slice_inj : Injective meridianSlice := by
  intro x y h
  have he := congrArg (fun z => (euc4ToEuc2Prod z).1) h
  simpa only [slice_coords,Prod.fst] using smul_right_injective Euc2
    (by norm_num : (3/2:ℝ) ≠ 0) (by simpa only [slice_coords] using he)

private theorem slice_dom {u : Euc2} (h : 1/2 ≤ ‖u‖) (h' : ‖u‖ ≤ 7/6) :
    meridianSlice u ∈ cdxUltra25_meridianExitAnnulusDom := by
  change 1/2 < ‖(euc4ToEuc2Prod _).1‖ ∧ _
  simp only [slice_coords,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
  refine ⟨by linarith,by linarith,by norm_num,by norm_num⟩

private theorem slice_ann {u : Euc2} (h : 2/3 ≤ ‖u‖) (h' : ‖u‖ ≤ 1) :
    meridianSlice u ∈ cdx25B_annulus := by
  change 1 ≤ ‖(euc4ToEuc2Prod _).1‖ ∧ _
  simp only [slice_coords,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
  refine ⟨by linarith,by linarith,by norm_num⟩

private theorem clipped_slice_regular {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M] (L : Euc4 → M) (col : Euc2 → M) (u : Euc2)
    (hcd : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ L (meridianSlice u))
    (hbij : Bijective (fderiv ℝ (chartAt Euc4 (L (meridianSlice u)) ∘ L) (meridianSlice u)))
    (he : col =ᶠ[𝓝 u] L ∘ meridianSlice) : IsManifoldImmersionAt 2 4 col u := by
  let z := meridianSlice u
  let e := chartAt Euc4 (L z)
  have hch : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ e (L z) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,Euc4)) (n := ∞) _) (mem_chart_source _ _)
  have hD : DifferentiableAt ℝ (e ∘ L) z :=
    (contMDiffAt_iff_contDiffAt.mp (hch.comp _ hcd)).differentiableAt (by simp)
  have hv : chartAt Euc4 (col u) = e := congrArg (chartAt Euc4) he.self_of_nhds
  have hq : e ∘ col =ᶠ[𝓝 u] (e ∘ L) ∘ meridianSlice :=
    he.mono fun v hv => congrArg (fun w => e w) hv
  change Injective (fderiv ℝ (chartAt Euc4 (col u) ∘ col) u)
  rw [hv,hq.fderiv_eq,(hD.hasFDerivAt.comp u meridianSlice.hasFDerivAt).fderiv]
  exact hbij.injective.comp slice_inj

private theorem inner_margin {O : Set Euc2} (hO : IsOpen O)
    (hA : ∀ u : Euc2, 2/3 ≤ ‖u‖ → ‖u‖ ≤ 1 → u ∈ O) :
    ∃ a : ℝ, 1/2 < a ∧ a < 2/3 ∧ ∀ u : Euc2, a ≤ ‖u‖ → ‖u‖ ≤ 1 → u ∈ O := by
  let B := (Metric.closedBall (0:Euc2) 1) ∩ Oᶜ
  have hb : IsCompact B := (isCompact_closedBall _ _).inter_right hO.isClosed_compl
  have hgood : (2/3 : ℝ) ∈ (norm '' B)ᶜ := by
    rintro ⟨u,hu,he⟩
    exact hu.2 (hA u he.ge (mem_closedBall_zero_iff.mp hu.1))
  obtain ⟨e,he,heB⟩ := Metric.isOpen_iff.mp (hb.image continuous_norm).isClosed.isOpen_compl _ hgood
  let k := min (1/12:ℝ) (e/2)
  have hk : 0 < k := lt_min (by norm_num) (half_pos he)
  have hk1 : k ≤ 1/12 := min_le_left _ _
  have hk2 : k ≤ e/2 := min_le_right _ _
  refine ⟨2/3-k,by linarith,by linarith,?_⟩
  intro u hu hu'
  by_cases h : 2/3 ≤ ‖u‖
  · exact hA u h hu'
  by_contra ho
  have hn : ‖u‖ ∈ Metric.ball (2/3:ℝ) e := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  exact heB hn ⟨u,⟨mem_closedBall_zero_iff.mpr hu',ho⟩,rfl⟩

private theorem fill_clear_loop {M : Type} [TopologicalSpace M] {O : Set M} {r : M → HalfLine}
    {δ η : ControlRadius} (hfill : IsDeltaEtaOneConnected (fun v : {u : M // u ∉ O} => r v.1) δ η)
    (γ : C(BoundaryS1,M)) (hO : ∀ z, γ z ∉ O) (hs : HasControlDiameter r δ (range γ)) :
    ∃ f : C(ClosedD2,M), (∀ z, f (boundaryS1ToD2 z) = γ z) ∧
      Disjoint (range f) O ∧ HasControlDiameter r η (range f) := by
  let β : C(BoundaryS1,{u : M // u ∉ O}) :=
    ⟨fun z => ⟨γ z,hO z⟩,γ.continuous.subtype_mk _⟩
  have hβ : HasControlDiameter (fun v : {u : M // u ∉ O} => r v.1) δ (range β) := by
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    exact hs _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
  obtain ⟨f,hf,hfSize⟩ := hfill β hβ
  let disk : C(ClosedD2,M) := ⟨fun u => (f u).1,continuous_subtype_val.comp f.continuous⟩
  refine ⟨disk,fun z => congrArg Subtype.val (hf z),disjoint_left.mpr ?_,?_⟩
  · rintro _ ⟨u,rfl⟩
    exact (f u).2
  · rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    exact hfSize _ ⟨u,rfl⟩ _ ⟨v,rfl⟩

private theorem regular_exit_slice_fill
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {η_fill : ControlRadius} (hr : Continuous r)
    {O : Set M} (hOc : IsClosed O) (L : Euc4 → M)
    {U : Set Euc4} (hU : IsOpen U) (hsub : cdx25B_annulus ⊆ U)
    (hdom : cdxUltra25_meridianExitAnnulusDom ⊆ U)
    (hcd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ L U)
    (hbij : ∀ z ∈ U, Bijective (fderiv ℝ (chartAt Euc4 (L z) ∘ L) z))
    (hi : InjOn L U) (hclear : Disjoint (L '' cdx25B_annulus) O)
    (hsize : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (L '' cdx25B_annulus))
    (hfill : IsDeltaEtaOneConnected (fun v : {u : M // u ∉ O} => r v.1)
      (stage4TwoRoundEta_v4 η_fill) (cdx25B_directIncomingRadius η_fill)) :
    ∃ (g : Euc2 → M) (Vg : Set Euc2),
      IsOpen Vg ∧ ClosedD2 ⊆ Vg ∧ ContMDiffOn (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ g Vg ∧
      (∀ u : Euc2, 2/3 ≤ ‖u‖ → ‖u‖ ≤ 1 → g u = L (meridianSlice u)) ∧
      Disjoint (g '' ClosedD2) O ∧
      HasControlDiameter r (cdx25B_directMerRadius η_fill) (g '' ClosedD2) ∧
      (∀ u ∈ ClosedD2, IsManifoldImmersionAt 2 4 g u) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → IsManifoldTransverseAt 4 g g u v) ∧
      {q : Euc2 × Euc2 | q.1 ∈ ClosedD2 ∧ q.2 ∈ ClosedD2 ∧ q.1 ≠ q.2 ∧ g q.1 = g q.2}.Finite ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → g u = g v → ‖u‖ < 1 ∧ ‖v‖ < 1) := by
  let raw : Euc2 → M := L ∘ meridianSlice
  let A := {u : Euc2 | (1/2:ℝ) < ‖u‖ ∧ ‖u‖ < 7/6}
  have hA : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hraw : ContMDiffOn (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ raw A :=
    hcd.comp meridianSlice.contDiff.contMDiff.contMDiffOn (fun _ h => hdom (slice_dom h.1.le h.2.le))
  obtain ⟨N,hN,hinto,hsmall⟩ := s2b_exists_open_nhd_controlDiam hr
    (cdx25B_annulus_compact.image_of_continuousOn (hcd.continuousOn.mono hsub)) hsize
  let N' := N ∩ Oᶜ
  have hN' : IsOpen N' := hN.inter hOc.isOpen_compl
  have hreg := hraw.continuousOn.isOpen_inter_preimage hA hN'
  obtain ⟨a,ha,ha',haGood⟩ := inner_margin hreg (by
    intro u hu hu'
    have hm : raw u ∈ L '' cdx25B_annulus := ⟨_,slice_ann hu hu',rfl⟩
    exact ⟨⟨by linarith,by linarith⟩,hinto hm,disjoint_left.mp hclear hm⟩)
  let κ : Euc2 → Euc2 := fun u => ((7/6:ℝ) / max (7/6) ‖u‖) • u
  have hκ : Continuous κ := (continuous_const.div (continuous_const.max continuous_norm)
    (fun u => ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 7/6) (le_max_left _ _)))).smul continuous_id
  have hfix {u : Euc2} (hu : ‖u‖ ≤ 7/6) : κ u = u := by simp [κ,max_eq_left hu]
  have hκb {u : Euc2} (hu : 7/6 < ‖u‖) : ‖κ u‖ = 7/6 := by
    have hn : 0 < ‖u‖ := by linarith
    dsimp only [κ]
    rw [max_eq_right hu.le,norm_smul,Real.norm_of_nonneg (div_nonneg (by norm_num : (0:ℝ) ≤ 7/6) hn.le),
      div_mul_cancel₀ _ hn.ne']
  let col := raw ∘ κ
  have hcCont : ContinuousOn col {u : Euc2 | a ≤ ‖u‖} := by
    have hmap : MapsTo (meridianSlice ∘ κ) {u : Euc2 | a ≤ ‖u‖} U := by
      intro u hu
      change a ≤ ‖u‖ at hu
      change meridianSlice (κ u) ∈ U
      by_cases h : ‖u‖ ≤ 7/6
      · rw [hfix h]
        exact hdom (slice_dom (ha.le.trans hu) h)
      · have ht := hκb (lt_of_not_ge h)
        exact hdom (slice_dom (by linarith only [ht]) ht.le)
    change ContinuousOn (L ∘ (meridianSlice ∘ κ)) {u : Euc2 | a ≤ ‖u‖}
    exact hcd.continuousOn.comp (meridianSlice.continuous.comp hκ).continuousOn hmap
  have hcolEq {u : Euc2} (hu : ‖u‖ ≤ 7/6) : col u = raw u := congrArg raw (hfix hu)
  have hcolInj : InjOn col {u : Euc2 | (5*a+2/3)/6 ≤ ‖u‖ ∧ ‖u‖ ≤ 1} := by
    intro u hu v hv he
    have hu' : (5*a+2/3)/6 ≤ ‖u‖ ∧ ‖u‖ ≤ 1 := hu
    have hv' : (5*a+2/3)/6 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 := hv
    rw [hcolEq (u := u) (by linarith only [hu'.2]),hcolEq (u := v) (by linarith only [hv'.2])] at he
    exact slice_inj (hi (hdom (slice_dom (u := u) (by linarith only [hu'.1,ha,ha']) (by linarith only [hu'.2])))
      (hdom (slice_dom (u := v) (by linarith only [hv'.1,ha,ha']) (by linarith only [hv'.2]))) he)
  have hcolImm (u : Euc2) (hcu : (5*a+2/3)/6 ≤ ‖u‖) (hu : ‖u‖ ≤ 1) :
      IsManifoldImmersionAt 2 4 col u := by
    have hz : meridianSlice u ∈ U := hdom (slice_dom (by linarith only [ha,hcu,ha']) (by linarith only [hu]))
    apply clipped_slice_regular L col u (hcd.contMDiffAt (hU.mem_nhds hz)) (hbij _ hz)
    have hut : ‖u‖ < (7/6:ℝ) := by linarith only [hu]
    have hn : ∀ᶠ v in 𝓝 u, ‖v‖ < (7/6:ℝ) :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds hut
    exact hn.mono fun v hv => hcolEq hv.le
  have hnorm (z : BoundaryS1) : ‖a • z.1‖ = a := by
    rw [norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ a),mem_sphere_zero_iff_norm.mp z.2,mul_one]
  have ha1 : a ≤ 1 := by linarith only [ha']
  have hgood (z : BoundaryS1) := haGood (a • z.1) (hnorm z).ge ((hnorm z).le.trans ha1)
  let loop (z : BoundaryS1) : Euc2 := a • z.1
  have hlc : Continuous loop := continuous_subtype_val.const_smul a
  have hla (z : BoundaryS1) : loop z ∈ A := (hgood z).1
  have hln (z : BoundaryS1) : raw (loop z) ∈ N := (hgood z).2.1
  have hlo (z : BoundaryS1) : raw (loop z) ∉ O := (hgood z).2.2
  let γ : C(BoundaryS1,M) := ⟨raw ∘ loop,hraw.continuousOn.comp_continuous hlc hla⟩
  have hγ : range γ ⊆ N := by
    rintro _ ⟨z,rfl⟩
    exact hln z
  obtain ⟨disk,hdisk,hdO,hds⟩ := fill_clear_loop hfill γ hlo (HasControlDiameter.mono hγ hsmall)
  have hseam (z : BoundaryS1) : disk (boundaryS1ToD2 z) = col (a • z.1) :=
    (hdisk z).trans (hcolEq (u := a • z.1) (by rw [hnorm]; linarith only [ha'])).symm
  let S := col '' {u : Euc2 | a ≤ ‖u‖ ∧ ‖u‖ ≤ 1}
  have hSN : S ⊆ N' := by
    rintro _ ⟨u,hu,rfl⟩
    rw [hcolEq (u := u) (by linarith only [hu.2])]
    exact (haGood _ hu.1 hu.2).2
  have hMeet : (Set.range disk ∩ S).Nonempty := by
    let z := basePointS1
    exact ⟨_,⟨boundaryS1ToD2 z,rfl⟩,a • z.1,⟨(hnorm z).ge,by rw [hnorm]; linarith⟩,(hseam z).symm⟩
  have hclear' : Disjoint (Set.range disk ∪ S) O :=
    hdO.union_left (disjoint_left.mpr fun _ hy => (hSN hy).2)
  have hcd' : ContMDiffOn (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ col {u : Euc2 | a < ‖u‖ ∧ ‖u‖ < 9/8} :=
    (hraw.mono (t := {u : Euc2 | a < ‖u‖ ∧ ‖u‖ < 9/8}) (fun u h => ⟨ha.trans h.1,by linarith only [h.2]⟩)).congr
      fun u h => hcolEq (u := u) (by linarith only [h.2])
  obtain ⟨g,Vg,hVo,hV,hg,hfixg,hgO,hgD,hgImm,hgTr,hgFin,hgInt⟩ :=
    exists_ambientGenericCore_with_fixedCollar_P1C hr hOc
      (a := a) (b := (11*a+2/3)/12) (c := (5*a+2/3)/6) (d := (a+2/3)/2) (R := 17/16) (S := 9/8)
      (by linarith only [ha]) (by linarith only [ha']) (by linarith only [ha']) (by linarith only [ha'])
      (by linarith only [ha']) (by norm_num) (by norm_num)
      col hcCont hcd' hcolImm hcolInj disk hseam hclear'
      (cdx25B_incoming_and_exit_small η_fill hds (HasControlDiameter.mono (hSN.trans inter_subset_left) hsmall) hMeet)
  have he (u : Euc2) (hu : 2/3 ≤ ‖u‖) (hu' : ‖u‖ ≤ 1) : g u = raw u :=
    (hfixg u (by linarith only [ha',hu]) hu').trans (hcolEq (u := u) (by linarith only [hu']))
  exact ⟨g,Vg,hVo,hV,hg,he,hgO,hgD,hgImm,hgTr,hgFin,hgInt⟩

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}


/-- The B-child of an actual handle admits a controlled, self-transverse core
in the Stage 3 complement. It agrees on the full exit annulus after the
linear change of radius carrying the unit circle to the attaching rim. -/
theorem cdxAstra25_positive_meridian_immersion
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (B.branch x).g) :
    let p : S2BPuncIdx Sel := ⟨x,(B.branch x).puncEquiv j⟩
    let F := cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1
    ∃ (d : ℝ) (g : Euc2 → M) (Vg : Set Euc2), 0 < d ∧ d ≤ 1/16 ∧
      IsOpen Vg ∧ ClosedD2 ⊆ Vg ∧ ContMDiffOn (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ g Vg ∧
      (∀ u : Euc2, 2/3 ≤ ‖u‖ → ‖u‖ ≤ 1 →
        g u = (F ∘ cdxUltra25_meridianExitAnnulusModel d) (euc2ProdToEuc4 ((3/2:ℝ) • u,0))) ∧
      (∀ z : BoundaryS1, g z.1 = ((B.branch x).bB j).map
        ⟨(boundaryS1ToD2 z,⟨0,mem_closedBall_self zero_le_one⟩),z.2⟩) ∧
      Disjoint (g '' ClosedD2) (stage3WhitneyObstacle P Qv.Q.S.F') ∧
      HasControlDiameter r (cdx25B_directMerRadius η_fill) (g '' ClosedD2) ∧
      (∀ u ∈ ClosedD2, IsManifoldImmersionAt 2 4 g u) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → IsManifoldTransverseAt 4 g g u v) ∧
      {q : Euc2 × Euc2 | q.1 ∈ ClosedD2 ∧ q.2 ∈ ClosedD2 ∧ q.1 ≠ q.2 ∧ g q.1 = g q.2}.Finite ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → g u = g v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      let L := F ∘ cdxUltra25_meridianExitAnnulusModel d
      Disjoint (L '' cdx25B_openAnnulus) (cdxUltra25_directChildCarrierObs B x) ∧
      Disjoint (L '' cdx25B_annulus) (stage3WhitneyObstacle P Qv.Q.S.F' ∪
        ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (L '' cdx25B_annulus) ∧
      ∀ q : attachingRegion, L (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        ((B.branch x).bB j).map q := by
  intro p F
  obtain ⟨d,hd,hd',hU,hsub,hcd,hbij,hi,_,hbdy,hCar,hclear,hsize⟩ := cdx25B_wide_regular_exit B x j
  let L := F ∘ cdxUltra25_meridianExitAnnulusModel d
  let U := cdxUltra25_meridianExitAnnulusDom
  let O := stage3WhitneyObstacle P Qv.Q.S.F'
  change ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ L U at hcd
  change ∀ z ∈ U, Bijective (fderiv ℝ (chartAt Euc4 (L z) ∘ L) z) at hbij
  change InjOn L U at hi
  have hOc : IsClosed O := Qv.Q.S.isClosed_obstacleW
  obtain ⟨g,Vg,hVo,hV,hg,he,hgO,hgD,hgImm,hgTr,hgFin,hgInt⟩ :=
    regular_exit_slice_fill P.continuous_r hOc L hU hsub Subset.rfl hcd hbij hi
      (hclear.mono_right (show O ⊆ _ from subset_union_left))
      hsize (cdxAstra25_stage3_native_loop_fill Qv)
  refine ⟨d,g,Vg,hd,hd',hVo,hV,hg,he,?_,hgO,hgD,hgImm,hgTr,hgFin,hgInt,hCar,hclear,hsize,hbdy⟩
  intro z
  have hzone := mem_sphere_zero_iff_norm.mp z.2
  exact (he z.1 (by rw [hzone]; norm_num) hzone.le).trans
    (hbdy ⟨(boundaryS1ToD2 z,⟨0,mem_closedBall_self zero_le_one⟩),z.2⟩)

#print axioms cdxAstra25_positive_meridian_immersion
end Poincare4DModern.Core
