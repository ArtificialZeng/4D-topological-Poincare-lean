import NativeCrossingRegionCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.CrossingRegion
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
open NativeLevelTransitionTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

open NativeCrossingRegionTargets
variable [T2Space P] {p q : CappedCylinder (U:Set P)}
  (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
  (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
  (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
  (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ} (hε : 0<ε)
  (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
  (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
  (K : NativeFullCancelConsts C.data C.σ ε)
  (G : NativeGood C K hg hε hchart hlt)
local notation "k" => (parameters C K hg hε hchart hlt)


include hg hε hchart hlt K

include G

theorem normsq_antitone_of_band (Φ : Flow ℝ (CappedCylinder (U:Set P)))
    (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field)
    (x : CappedCylinder (U:Set P)) {s t : ℝ}
    (hb : ∀ u∈Icc s t,Φ u x∈(k).middle.orientedTube ∧
      (k).middle.lo₂≤g (Φ u x) ∧ g (Φ u x)≤(k).middle.hi₁) :
    AntitoneOn (fun u=>‖(k).middle.ζ (Φ u x)‖^2) (Icc s t) := by
  have hd : ∀ u∈Icc s t,HasDerivAt (fun v=>‖(k).middle.ζ (Φ v x)‖^2)
      (-(4*((k).middle.lam*(k).middle.β' (Φ u x)))*‖(k).middle.ζ (Φ u x)‖^2) u := by
    intro u hu
    have h := (NativeMiddleNewFlowDerivatives.rates D F hp hq hg hε hchart hlt ⟨C,K⟩
      Φ hΦ (hb u hu).1 (hb u hu).2.1 (hb u hu).2.2).2
    exact FlowCompactLyapunov.hasDerivAt_comp_flow_shift Φ
      (L:=fun z=>‖(k).middle.ζ z‖^2) (x:=x) (t:=u) h
  have hlam : 0<(k).middle.lam := CanonicalFullCancelConsts.middleParameters_lam_pos (C:=⟨C,K⟩) hg hε hchart hlt
  exact NativeQPositiveFaceCore.antitoneOn_Icc_of_hasDerivAt_nonpos' hd (fun u hu=>
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (by norm_num)
      (mul_nonneg hlam.le ((k).middle.β'_nonneg _)))) (sq_nonneg _))

theorem local_middle_open (Φ : Flow ℝ (CappedCylinder (U:Set P)))
    (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field)
    {z : CappedCylinder (U:Set P)} (hz : z∈middle C K hg hε hchart hlt)
    (hlo : (k).middle.lo₂<g z) (hhi : g z<(k).middle.hi₁) (ρs : ℝ) :
    ∃ d : ℝ,0<d ∧ ∀ u∈Icc 0 d,Φ u z∈crossingRegion C K hg hε hchart hlt ρs := by
  have hγ : Continuous (fun t : ℝ=>Φ t z) := (hΦ z).continuous
  have hO : Φ 0 z∈(k).middle.orientedTube∩{w | (k).middle.lo₂<g w ∧ g w<(k).middle.hi₁} := by
    rw [Φ.map_zero_apply]
    exact ⟨(k).middle.carrier_subset_orientedTube hg hz.1,hlo,hhi⟩
  obtain ⟨d,hd,hmem⟩ := PAnnulusMiddleEntry.exists_Icc_curve_mem_open hγ
    (((k).middle.isOpen_orientedTube hg).inter
      ((isOpen_lt continuous_const hg.continuous).inter (isOpen_lt hg.continuous continuous_const))) hO
  simp only [zero_add] at hmem
  refine ⟨d,hd,fun u hu=>?_⟩
  have hband : ∀ v∈Icc 0 u,Φ v z∈(k).middle.orientedTube ∧
      (k).middle.lo₂≤g (Φ v z) ∧ g (Φ v z)≤(k).middle.hi₁ := by
    intro v hv
    have h := hmem v ⟨hv.1,hv.2.trans hu.2⟩
    exact ⟨h.1,h.2.1.le,h.2.2.le⟩
  have ha := normsq_antitone_of_band D F hg hp hq hε hchart hlt C K G Φ hΦ z hband
  have hn : ‖(k).middle.ζ (Φ u z)‖^2≤‖(k).middle.ζ z‖^2 := by
    simpa only [Φ.map_zero_apply] using ha (left_mem_Icc.2 hu.1) (right_mem_Icc.2 hu.1) hu.1
  have h0 := pow_le_pow_left₀ (norm_nonneg _) (middle_norm D F hg hp hq hε hchart hlt C K G hz) 2
  have hbound : ‖(k).middle.ζ (Φ u z)‖≤K.δ' :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) K.hδ'.le two_ne_zero).mp (hn.trans h0)
  have h := hmem u hu
  have hheight : g (Φ u z)∈Icc ((k).middle.c₁-(k).middle.η/2) ((k).middle.c₂+(k).middle.η/2) := by
    have hη := (k).middle.hη
    have hlow := h.2.1
    have hhigh := h.2.2
    change (k).middle.c₁+(k).middle.η/4<g (Φ u z) at hlow
    change g (Φ u z)<(k).middle.c₂-(k).middle.η/4 at hhigh
    constructor <;> linarith
  exact Or.inl (Or.inr ⟨(NativeMiddleCarrierCharacterization.mem_carrier_iff_of_mem_orientedTube
    D F hq (k).middle hg (Φ u z) h.1).mpr ⟨hheight,hbound⟩,h.2.1.le,h.2.2.le⟩)

theorem local_pClosedAnnulus {ρs : ℝ} (hAs : C.data.ρA≤ρs) (hsB : ρs<C.data.ρB)
    (Φ : Flow ℝ (CappedCylinder (U:Set P))) (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field)
    {z : CappedCylinder (U:Set P)} (hz : z∈pClosedAnnulus C ρs)
    (hF : z∉crossingExitSet C K hg hε hchart hlt ρs) :
    ∃ d : ℝ,0<d ∧ ∀ u∈Icc 0 d,Φ u z∈crossingRegion C K hg hε hchart hlt ρs := by
  have hγ : Continuous (fun t : ℝ=>Φ t z) := (hΦ z).continuous
  have hpB := pClosedAnnulus_subset_pBall D F hp hq hε hchart C ρs hz
  have hpT := pBall_target D F hg hp hq hε hchart hlt C K hpB
  have hs := pClosedAnnulus_inverse D F hp hq C hz
  have hlo : ρs<morseNorm 5 ((D.chart p hp).χ.symm z) := by
    rcases hs.1.lt_or_eq with h|h
    · exact h
    · exact False.elim (hF (Or.inl ⟨(D.chart p hp).χ.symm z,h.symm,(D.chart p hp).χ.right_inv hpT⟩))
  have hsq := pBall_inverse_sq D F hg hp hq hε hchart hlt C K hpB
  rcases hs.2.lt_or_eq with hltB|heqB
  · have hO : IsOpen ((D.chart p hp).χ '' {y | ρs<morseNorm 5 y ∧ morseNorm 5 y<C.data.ρB}) := by
      apply (OpenPartialHomeomorph.isOpen_image_iff_of_subset_source (D.chart p hp).χ
        (fun y hy=>PFirstAxialEntry.closed_coordinate_source C hy.2.le)).mpr
      exact (isOpen_lt continuous_const continuous_morseNorm).inter (isOpen_lt continuous_morseNorm continuous_const)
    have hzO : Φ 0 z∈(D.chart p hp).χ '' {y | ρs<morseNorm 5 y ∧ morseNorm 5 y<C.data.ρB} := by
      rw [Φ.map_zero_apply]
      exact ⟨(D.chart p hp).χ.symm z,⟨hlo,hltB⟩,(D.chart p hp).χ.right_inv hpT⟩
    obtain ⟨d,hd,hmem⟩ := PAnnulusMiddleEntry.exists_Icc_curve_mem_open hγ hO hzO
    simp only [zero_add] at hmem
    exact ⟨d,hd,fun u hu=>by
      obtain ⟨y,hy,hχ⟩ := hmem u hu
      exact Or.inl (Or.inl ⟨y,⟨hy.1.le,hy.2.le⟩,hχ⟩)⟩
  by_cases hlarge : K.τ^2/4≤CancelModel.axialDefect C.e₁ ((D.chart p hp).χ.symm z)
  · have hdot := POuterSphereInward.outer_sphere_dot_negative D F hg hp hq hε hchart hlt C K G heqB hlarge
    have hd := PFirstAxialEntry.morseNormSq_rate (k) Φ hΦ z 0 (by rw [Φ.map_zero_apply];exact hpB)
    rw [Φ.map_zero_apply] at hd
    have hdec := PFirstAxialEntry.eventually_lt_of_hasDerivAt_neg (by linarith :
      2*CancelModel.dot ((D.chart p hp).χ.symm z)
        (PChartFlowRates.actualPVelocity (k) ((D.chart p hp).χ.symm z))<0) hd
    have hO : z∈PAnnulusMiddleEntry.pOpenAnnulus C ρs :=
      ⟨(D.chart p hp).χ.symm z,⟨hlo,hsq⟩,(D.chart p hp).χ.right_inv hpT⟩
    have hev : ∀ᶠ u in 𝓝[>] (0:ℝ),Φ u z∈PAnnulusMiddleEntry.pOpenAnnulus C ρs :=
      nhdsWithin_le_nhds (hγ.continuousAt.preimage_mem_nhds
        ((PAnnulusMiddleEntry.isOpen_pOpenAnnulus C hchart ρs).mem_nhds (by simpa only [Φ.map_zero_apply] using hO)))
    have hall : ∀ᶠ u in 𝓝[>] (0:ℝ),Φ u z∈pClosedAnnulus C ρs := by
      filter_upwards [hev,hdec] with u hu hdu
      have hN := PAnnulusMiddleEntry.inverse_mem_openAnnulus C hchart hu
      rw [Φ.map_zero_apply,heqB] at hdu
      have hBpos : 0<C.data.ρB := C.data.rhoA_pos.trans_le (hAs.trans hsB.le)
      have hB := (pow_lt_pow_iff_left₀ (ModelField.morseNorm_nonneg _) hBpos.le two_ne_zero).mp hdu
      obtain ⟨y,hy,hχ⟩ := hu
      have hinv := (D.chart p hp).χ.left_inv (PAnnulusMiddleEntry.coordinate_source_of_sq_lt hchart hy.2)
      rw [←hχ,hinv] at hB
      exact ⟨y,⟨hy.1.le,hB.le⟩,hχ⟩
    obtain ⟨d,hd,hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hall
    refine ⟨d,hd,fun u hu=>?_⟩
    rcases hu.1.eq_or_lt with h0|hpos
    · rw [←h0,Φ.map_zero_apply]
      exact Or.inl (Or.inl hz)
    · exact Or.inl (Or.inl (hsub ⟨hpos,hu.2⟩))
  · have hsmall : CancelModel.axialDefect C.e₁ ((D.chart p hp).χ.symm z)≤K.τ^2/4 := (not_le.mp hlarge).le
    obtain ⟨_,hT,hζ⟩ := PAxialAnnulusGeometry.annulus_geometry hg hε hchart hlt C K
      (hAs.trans hs.1) hs.2 hsmall
    rw [(D.chart p hp).χ.right_inv hpT] at hT hζ
    have hf : g z=(k).middle.lo₂ := by
      have H := LevelTransition.index_zero_level (hkp:=C.data.hkp) hp
        (((k).norm_lt_rm_of_sq_lt_three_ε hp hsq).le.trans (D.hrm p hp).2)
      rw [(D.chart p hp).χ.right_inv hpT,heqB,rhoB_sq D F hg hp hq hε hchart hlt C K] at H
      change g z=g p+C.data.γ+bufferEta D hp hq ε/4
      linarith
    let O := ((k).middle.orientedTube∩((k).middle.tube∩(k).middle.ζ ⁻¹' {v | ‖v‖<K.δ'}))∩
      {w | (k).middle.c₁-(k).middle.η/2<g w ∧ g w<(k).middle.hi₁}∩PAnnulusMiddleEntry.pOpenAnnulus C ρs
    have hcont := (TransverseField.contMDiffOn_ζ F hq hg ((k).middle.c₁-(k).middle.η)
      ((k).middle.c₂+(k).middle.η) (k).middle.c₂).continuousOn
    have hOo : IsOpen O := (((k).middle.isOpen_orientedTube hg).inter
      (hcont.isOpen_inter_preimage ((k).middle.isOpen_tube hg) (isOpen_lt continuous_norm continuous_const))).inter
        ((isOpen_lt continuous_const hg.continuous).inter (isOpen_lt hg.continuous continuous_const)) |>.inter
          (PAnnulusMiddleEntry.isOpen_pOpenAnnulus C hchart ρs)
    have hzO : Φ 0 z∈O := by
      rw [Φ.map_zero_apply]
      refine ⟨⟨⟨hT,hT.1,hζ⟩,?_,?_⟩,⟨(D.chart p hp).χ.symm z,⟨hlo,hsq⟩,(D.chart p hp).χ.right_inv hpT⟩⟩
      · rw [hf]
        change (k).middle.c₁-(k).middle.η/2<(k).middle.c₁+(k).middle.η/4
        linarith [(k).middle.hη]
      · rw [hf]
        exact NativeQPositiveFaceCore.lo₂_lt_hi₁ D F hp hq hg hε hchart hlt C K G
    obtain ⟨d,hd,hmem⟩ := PAnnulusMiddleEntry.exists_Icc_curve_mem_open hγ hOo hzO
    simp only [zero_add] at hmem
    refine ⟨d,hd,fun u hu=>?_⟩
    obtain ⟨⟨⟨huT,_,huζ⟩,huLo,huHi⟩,huA⟩ := hmem u hu
    have hheight : g (Φ u z)∈Icc ((k).middle.c₁-(k).middle.η/2) ((k).middle.c₂+(k).middle.η/2) := by
      refine ⟨huLo.le,?_⟩
      change g (Φ u z)<(k).middle.c₂-(k).middle.η/4 at huHi
      linarith [(k).middle.hη]
    have hcar := (NativeMiddleCarrierCharacterization.mem_carrier_iff_of_mem_orientedTube
      D F hq (k).middle hg (Φ u z) huT).mpr ⟨hheight,huζ.le⟩
    rcases le_or_gt (k).middle.lo₂ (g (Φ u z)) with hm|hbelow
    · exact Or.inl (Or.inr ⟨hcar,hm,huHi.le⟩)
    · have hb := carrier_low_closedBall D F hg hp hq hε hchart hlt C K G hcar hbelow.le
      have hlow := (PAnnulusMiddleEntry.inverse_mem_openAnnulus C hchart huA).1
      exact Or.inl (Or.inl ⟨(D.chart p hp).χ.symm (Φ u z),
        ⟨hlow.le,PFirstAxialEntry.closedBall_inverse_norm C hb⟩,
          (D.chart p hp).χ.right_inv (PFirstAxialEntry.closedBall_target C hb)⟩)

theorem hi₁_iff_qCoordinate {y : Fin 5→ℝ} (hy : morseNorm 5 y^2<3*ε) :
    ((k).middle.hi₁≤g ((D.chart q hq).χ y) ↔
      CancelModel.uq (D.chart q hq).hk C.data.hkq y^2≤
        (k).uB^2+‖posPart (D.chart q hq).hk y‖^2) := by
  have hform := (D.chart q hq).hnorm y (((k).norm_lt_rm_of_sq_lt_three_ε hq hy).le.trans (D.hrm q hq).2)
  rw [morseNormalForm_split,CancelModel.norm_negPart_sq (D.chart q hq).hk C.data.hkq] at hform
  have hB : (k).uB^2=2*C.data.ν+bufferEta D hp hq ε/2 := by
    have he : (k).uB=Real.sqrt (2*C.data.ν+bufferEta D hp hq ε/2) := by rw [C.nu_eq];rfl
    have hη : 0<bufferEta D hp hq ε := (k).middle.hη
    rw [he,Real.sq_sqrt (by linarith [C.data.hν])]
  change g q-C.data.ν-bufferEta D hp hq ε/4≤g ((D.chart q hq).χ y) ↔ _
  rw [hB]
  constructor <;> intro h <;> linarith

theorem isOpen_qBall_signed : IsOpen (qBall C∩{z | 0<C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm z)}) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hmem : x∈(D.chart q hq).χ '' Metric.ball 0 (D.chart q hq).R' := by
    obtain ⟨y,hy,hχ⟩ := hx.1
    exact ⟨y,mem_ball_of_morseNorm_lt (((k).norm_lt_rm_of_sq_lt_three_ε hq hy).trans (D.rm_lt_R' q hq)),hχ⟩
  have hc : ContinuousAt (fun z=>C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm z)) x :=
    continuousAt_const.mul ((CancelModel.contDiff_uq _ _).continuous.continuousAt.comp
      ((D.chart q hq).contMDiffAt_symm hmem).continuousAt)
  exact inter_mem ((isOpen_qBall D F hg hp hq hε hchart hlt C K G).mem_nhds hx.1)
    (hc.preimage_mem_nhds (isOpen_Ioi.mem_nhds hx.2))

theorem qPositive_conditions (Φ : Flow ℝ (CappedCylinder (U:Set P)))
    (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field)
    {z : CappedCylinder (U:Set P)} (hz : z∈NativeQPositiveFaceTargets.qPositiveRegion C K hg hε hchart hlt)
    {u : ℝ} (hu : 0≤u) (hb : ∀ v∈Icc 0 u,Φ v z∈qBall C)
    (hσ : ∀ v∈Icc 0 u,0≤C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm (Φ v z))) :
    ‖posPart (D.chart q hq).hk ((D.chart q hq).χ.symm (Φ u z))‖≤νMax C K hg hε hchart hlt ∧
      NativeQPositiveFaceTargets.qNormProductSq C ((D.chart q hq).χ.symm (Φ u z))≤
        NativeQPositiveFaceTargets.qNormProductBound C K := by
  have hcoord := qPositive_inverse D F hg hp hq hε hchart hlt C K G hz
  have hdata := NativeQPositiveLyapunovTargets.nativeQPositiveLyapunovTarget_proof D F hp hq hg hε hchart hlt ⟨C,K⟩
  have hvAnti : AntitoneOn (fun t=>‖posPart (D.chart q hq).hk ((D.chart q hq).χ.symm (Φ t z))‖^2) (Icc 0 u) :=
    NativeQPositiveFaceCore.antitoneOn_Icc_of_hasDerivAt_nonpos'
      (fun t ht=>(hdata.2 Φ hΦ z t (hb t ht)).1)
      (fun t ht=>(hdata.2 Φ hΦ z t (hb t (Ioo_subset_Icc_self ht))).2.1)
  have hn : ‖posPart (D.chart q hq).hk ((D.chart q hq).χ.symm (Φ u z))‖^2≤
      ‖posPart (D.chart q hq).hk ((D.chart q hq).χ.symm z)‖^2 := by
    simpa only [Φ.map_zero_apply] using hvAnti (left_mem_Icc.2 hu) (right_mem_Icc.2 hu) hu
  have h0 := pow_le_pow_left₀ (norm_nonneg _) hcoord.2.2.1 2
  refine ⟨(pow_le_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).mp (hn.trans h0),?_⟩
  have hAnti := q_product_antitone D F hg hp hq hε hchart hlt C K Φ hΦ z hb (fun v hv=>Or.inr (hσ v hv))
  have hQ : NativeQPositiveFaceTargets.qNormProductSq C ((D.chart q hq).χ.symm (Φ u z))≤
      NativeQPositiveFaceTargets.qNormProductSq C ((D.chart q hq).χ.symm z) := by
    simpa only [Φ.map_zero_apply] using hAnti (left_mem_Icc.2 hu) (right_mem_Icc.2 hu) hu
  exact hQ.trans hcoord.2.2.2

theorem local_qPositiveRegion (Φ : Flow ℝ (CappedCylinder (U:Set P)))
    (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field) (ρs : ℝ)
    {z : CappedCylinder (U:Set P)} (hz : z∈NativeQPositiveFaceTargets.qPositiveRegion C K hg hε hchart hlt)
    (hF : z∉crossingExitSet C K hg hε hchart hlt ρs) :
    ∃ d : ℝ,0<d ∧ ∀ u∈Icc 0 d,Φ u z∈crossingRegion C K hg hε hchart hlt ρs := by
  have hγ : Continuous (fun t : ℝ=>Φ t z) := (hΦ z).continuous
  have hqB := qPositive_subset_qBall D F hg hp hq hε hchart hlt C K G hz
  obtain ⟨hsq,hχ⟩ := qBall_inverse D F hg hp hq hε hchart hlt C K G hqB
  have hsign : 0<C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm z) := by
    by_contra h
    exact hF (Or.inr ⟨hz,⟨(D.chart q hq).χ.symm z,⟨hsq.le,not_lt.mp h⟩,hχ⟩⟩)
  have hhi := hi₁_le_of_qPositive D F hg hp hq hε hchart hlt C K G hz
  rcases hhi.lt_or_eq with hhi|hhi
  · have hO : Φ 0 z∈(qBall C∩{w | 0<C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm w)})∩
        {w | (k).middle.hi₁<g w} := by rw [Φ.map_zero_apply];exact ⟨⟨hqB,hsign⟩,hhi⟩
    obtain ⟨d,hd,hmem⟩ := PAnnulusMiddleEntry.exists_Icc_curve_mem_open hγ
      ((isOpen_qBall_signed D F hg hp hq hε hchart hlt C K G).inter (isOpen_lt continuous_const hg.continuous)) hO
    simp only [zero_add] at hmem
    refine ⟨d,hd,fun u hu=>?_⟩
    have hb : ∀ v∈Icc 0 u,Φ v z∈qBall C := fun v hv=>(hmem v ⟨hv.1,hv.2.trans hu.2⟩).1.1
    have hσ : ∀ v∈Icc 0 u,0≤C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm (Φ v z)) := fun v hv=>(hmem v ⟨hv.1,hv.2.trans hu.2⟩).1.2.le
    obtain ⟨hv,hQ⟩ := qPositive_conditions D F hg hp hq hε hchart hlt C K G Φ hΦ hz hu.1 hb hσ
    obtain ⟨⟨hbu,hsu⟩,hgu⟩ := hmem u hu
    obtain ⟨hsqu,hχu⟩ := qBall_inverse D F hg hp hq hε hchart hlt C K G hbu
    have hcoord := (hi₁_iff_qCoordinate D F hg hp hq hε hchart hlt C K G hsqu).mp (by rw [hχu];exact hgu.le)
    exact Or.inr ⟨(D.chart q hq).χ.symm (Φ u z),⟨hsu.le,hcoord,hv,hQ⟩,hχu⟩
  · have hQ := NativeQPositiveFaceCore.positive_subset D F hp hq hg hε hchart hlt C K hz
    have hcoords := (NativeQPositiveFaceCore.q_inverse D F hp hq hg hε hchart hlt C K G hQ).1
    have hface := NativeQPositiveFaceCore.hi₁_face D F hp hq hg hε hchart hlt C K G
      NativeQHiFaceSign.nativeQHiFaceSignTarget_proof hcoords (by rw [hχ];exact hhi.symm)
    rw [hχ] at hface
    have hT := hface.2
    have hO : Φ 0 z∈((qBall C∩{w | 0<C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm w)})∩
        (k).middle.orientedTube)∩{w | (k).middle.lo₂<g w} := by
      rw [Φ.map_zero_apply]
      refine ⟨⟨⟨hqB,hsign⟩,hT⟩,?_⟩
      change (k).middle.lo₂<g z
      rw [←hhi]
      exact NativeQPositiveFaceCore.lo₂_lt_hi₁ D F hp hq hg hε hchart hlt C K G
    obtain ⟨d,hd,hmem⟩ := PAnnulusMiddleEntry.exists_Icc_curve_mem_open hγ
      (((isOpen_qBall_signed D F hg hp hq hε hchart hlt C K G).inter ((k).middle.isOpen_orientedTube hg)).inter
        (isOpen_lt continuous_const hg.continuous)) hO
    simp only [zero_add] at hmem
    refine ⟨d,hd,fun u hu=>?_⟩
    have hb : ∀ v∈Icc 0 u,Φ v z∈qBall C := fun v hv=>(hmem v ⟨hv.1,hv.2.trans hu.2⟩).1.1.1
    have hσ : ∀ v∈Icc 0 u,0≤C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm (Φ v z)) := fun v hv=>(hmem v ⟨hv.1,hv.2.trans hu.2⟩).1.1.2.le
    obtain ⟨hv,hQ⟩ := qPositive_conditions D F hg hp hq hε hchart hlt C K G Φ hΦ hz hu.1 hb hσ
    obtain ⟨⟨⟨hbu,hsu⟩,huT⟩,hgu⟩ := hmem u hu
    obtain ⟨hsqu,hχu⟩ := qBall_inverse D F hg hp hq hε hchart hlt C K G hbu
    rcases le_or_gt (k).middle.hi₁ (g (Φ u z)) with habove|hbelow
    · have hcoord := (hi₁_iff_qCoordinate D F hg hp hq hε hchart hlt C K G hsqu).mp (by rw [hχu];exact habove)
      exact Or.inr ⟨(D.chart q hq).χ.symm (Φ u z),⟨hsu.le,hcoord,hv,hQ⟩,hχu⟩
    · have he := ζ_eq_ζhat D F hg hp hq hε hchart hlt C K G hsqu (by rw [hχu];exact huT)
      rw [hχu] at he
      have hn : ‖(k).middle.ζ (Φ u z)‖≤K.δ' := by rw [he];exact norm_ζhat_le_δ' D F hg hp hq hε hchart hlt C K hQ
      have hheight : g (Φ u z)∈Icc ((k).middle.c₁-(k).middle.η/2) ((k).middle.c₂+(k).middle.η/2) := by
        change (k).middle.c₁+(k).middle.η/4<g (Φ u z) at hgu
        change g (Φ u z)<(k).middle.c₂-(k).middle.η/4 at hbelow
        constructor <;> linarith [(k).middle.hη]
      exact Or.inl (Or.inr ⟨(NativeMiddleCarrierCharacterization.mem_carrier_iff_of_mem_orientedTube
        D F hq (k).middle hg (Φ u z) huT).mpr ⟨hheight,hn⟩,hgu.le,hbelow.le⟩)

variable (Hhigh : NativeTubeHighQPositiveTargets.nativeTubeHighQPositiveTarget
  (P:=P) (U:=U) (g:=g) (a:=a) (b:=b))

include Hhigh in
theorem local_crossingRegion {ρs : ℝ} (hAs : C.data.ρA≤ρs) (hsB : ρs<C.data.ρB)
    (Φ : Flow ℝ (CappedCylinder (U:Set P))) (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field)
    {z : CappedCylinder (U:Set P)} (hz : z∈crossingRegion C K hg hε hchart hlt ρs)
    (hF : z∉crossingExitSet C K hg hε hchart hlt ρs) :
    ∃ d : ℝ,0<d ∧ ∀ u∈Icc 0 d,Φ u z∈crossingRegion C K hg hε hchart hlt ρs := by
  rcases hz with (hA|hM)|hQ
  · exact local_pClosedAnnulus D F hg hp hq hε hchart hlt C K G hAs hsB Φ hΦ hA hF
  · rcases hM.2.1.eq_or_lt with hlo|hlo
    · exact local_pClosedAnnulus D F hg hp hq hε hchart hlt C K G hAs hsB Φ hΦ
        (middle_lo₂_annulus D F hg hp hq hε hchart hlt C K G hsB hM hlo.symm) hF
    rcases hM.2.2.eq_or_lt with hhi|hhi
    · exact local_qPositiveRegion D F hg hp hq hε hchart hlt C K G Φ hΦ ρs
        (Hhigh D F hp hq hg hε hchart hlt C K G z hM.1 hhi.ge) hF
    · exact local_middle_open D F hg hp hq hε hchart hlt C K G Φ hΦ hM hlo hhi ρs
  · exact local_qPositiveRegion D F hg hp hq hε hchart hlt C K G Φ hΦ ρs hQ hF

include Hhigh in
theorem crossingRegion_until_exitSet {ρs : ℝ} (hAs : C.data.ρA≤ρs) (hsB : ρs<C.data.ρB)
    (Φ : Flow ℝ (CappedCylinder (U:Set P))) (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field)
    {x : CappedCylinder (U:Set P)} (hx : x∈crossingRegion C K hg hε hchart hlt ρs) {t : ℝ}
    (hF : ∀ s∈Icc 0 t,Φ s x∉crossingExitSet C K hg hε hchart hlt ρs) :
    ∀ s∈Icc 0 t,Φ s x∈crossingRegion C K hg hε hchart hlt ρs := by
  have hQ : IsClosed {s : ℝ | Φ s x∈crossingRegion C K hg hε hchart hlt ρs} :=
    (isCompact_crossingRegion D F hg hp hq hε hchart hlt C K G ρs).isClosed.preimage (hΦ x).continuous
  refine Icc_subset_of_isClosed_of_step hQ (by
    change Φ 0 x∈crossingRegion C K hg hε hchart hlt ρs
    rw [Φ.map_zero_apply]
    exact hx) (fun s hs hIcc=>?_)
  have hsC := hIcc (right_mem_Icc.2 hs.1)
  obtain ⟨d,hd,hmem⟩ := local_crossingRegion D F hg hp hq hε hchart hlt C K G Hhigh hAs hsB Φ hΦ
    hsC (hF s (Ico_subset_Icc_self hs))
  refine mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨min (s+d) t,lt_min (by linarith) hs.2,fun u hu=>?_⟩
  have h := hmem (u-s) ⟨by linarith [hu.1],by linarith [hu.2.trans (min_le_left _ _)]⟩
  rwa [←Φ.map_add,sub_add_cancel] at h

include Hhigh in
/-- The genuine local barrier turns any actual crossing-region exit time
into the designated first hit, retaining the whole preceding closed segment.
This is an auxiliary reduction, not a proof of the frozen raw hit Target. -/
theorem crossing_hit_of_exit_time {ρs : ℝ} (hAs : C.data.ρA≤ρs) (hsB : ρs<C.data.ρB)
    (Φ : Flow ℝ (CappedCylinder (U:Set P))) (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field)
    {x : CappedCylinder (U:Set P)} (hx : x∈crossingRegion C K hg hε hchart hlt ρs) {T : ℝ}
    (hT : 0≤T) (hExit : Φ T x∉crossingRegion C K hg hε hchart hlt ρs) :
    ∃ t : ℝ,0≤t ∧ Φ t x∈crossingExitSet C K hg hε hchart hlt ρs ∧
      ∀ s∈Icc 0 t,Φ s x∈crossingRegion C K hg hε hchart hlt ρs := by
  obtain ⟨t,ht,hF,hall,_⟩ := NativeQRegionFirstFace.exists_first_hit_of_barrier (hΦ x).continuous
    (isCompact_crossingRegion D F hg hp hq hε hchart hlt C K G ρs).isClosed
    (isClosed_crossingExitSet D F hg hp hq hε hchart hlt C K G hsB)
    (by simpa only [Φ.map_zero_apply] using hx)
    (fun t _hpos hno=>crossingRegion_until_exitSet D F hg hp hq hε hchart hlt C K G Hhigh hAs hsB Φ hΦ hx hno)
    hT hExit
  exact ⟨t,ht,hF,hall⟩

end Poincare4D.NativeRelativeCriticalSwap.CrossingRegion
