import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3TriplePointsRelativeGerms4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3CleanActualLocalGuideSources4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ThinCleanSupport4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3CleanActualHitRecovery4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3NarrowWhitneyFraming4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Clean the actual active Whitney disc before the stationary F branch
pushes. The other pending Whitney maps are fixed; every actual old and
new crossing with them keeps the exact active-map germ. All actual
current sheet-hit geometry is recovered from the selected closed
source-exclusion obstacle and the finite exact source charts. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

section PreFClear
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  (D : Stage3MixedWhitneyArcs S) (k : D.κ)
  {τ : Type} (β : τ → Euc 2 → M)

/-- The pre-F preparation is a genuine framed active Whitney disc in
the chosen old compact carrier. It requires only the reciprocal
foreign-self-double clearance already proved for that active disc,
not any assumption that later F-push geometry is available. -/
theorem exists_stage3_preF_triple_clearance
    (b : Bool) {δW : ControlRadius} {ρ : ℝ} {Φ : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δW (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ Φ)
    (hρ : 0 < ρ)
    (hΦsm : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ Φ (Metric.thickening ρ parabLensBdry4D))
    (hΦinj : Set.InjOn Φ (Metric.thickening ρ parabLensBdry4D))
    {d : ℝ} (hd : 0 < d)
    (hF : ∀ q : Euc 2, |q 0|≤1+d/8 → |q 1|≤d/8 → Φ (parabSheetF q)=D.clearDiscCore k b q)
    (hG : ∀ q : Euc 2, |q 1|≤1+d/8 → |q 0|≤d/8 → Φ (parabSheetG q)=D.sphereStripCore k q)
    (htrD : ∀ p∈parabLensInt2D, ∀ i (x : ClosedD2),
      IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (S.F₁ i)) p x.1)
    (htrG : ∀ p∈parabLensInt2D, ∀ i (u : SphereS2),
      IsManifoldTransverseAt 4 W.wCore (sphereLocalCoreMap4D (S.G₁ i) u) p (sphereLocalCoord4D u))
    (hnoDp : ∀ p∈parabLensInt2D, ∀ x y : SheetDom ι, x≠y →
      sheetCore S.F₁ S.G₁ x=sheetCore S.F₁ S.G₁ y → W.wCore p≠sheetCore S.F₁ S.G₁ x)
    (harc : ∀ p∈parabLensInt2D, ∀ l (u : unitInterval),
      W.wCore p≠D.discArc l u ∧ W.wCore p≠D.sphereArc l u)
    (hfinite : {pa : Euc 2 × SheetDom ι | pa.1∈parabLensInt2D ∧
      W.wCore pa.1=sheetCore S.F₁ S.G₁ pa.2}.Finite)
    (hβ : ∀ i, ContinuousOn (β i) parabLens2D)
    (hLF : LocallyFinite (fun i => β i '' parabLens2D))
    (htrForeign : ∀ p∈parabLens2D, ∀ i y, y∈parabLens2D →
      IsManifoldTransverseAt 4 W.wCore (β i) p y)
    (hNoSelfForeign : ∀ p∈parabLens2D, ∀ q∈parabLens2D, p≠q →
      W.wCore p=W.wCore q → ∀ i y, y∈parabLens2D → W.wCore p≠β i y)
    {L_guard : Set M} (hLguard : IsClosed L_guard)
    (hGuardCore : Disjoint (W.wCore '' parabLens2D) L_guard) :
    ∃ (ρ' d' : ℝ) (Φ' : Euc4 → M)
      (W' : FramedWhitneyDiscOnCollar4D r δW
        (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ' Φ'),
      0<ρ' ∧ ρ'<1/4 ∧ 0<d' ∧ d'=W'.r_top ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ Φ' (Metric.thickening ρ' parabLensBdry4D) ∧
      Set.InjOn Φ' (Metric.thickening ρ' parabLensBdry4D) ∧
      (∀ z∈Metric.thickening ρ' parabLensBdry4D, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (Φ' z) ∘ Φ') z)) ∧
      W'.Ψ_W '' Metric.thickening W'.r_W parabLens4D ⊆ W.compactCarrier ∧
      Disjoint (W'.Ψ_W '' Metric.thickening W'.r_W parabLens4D) L_guard ∧
      (∀ q : Euc 2, |q 0|≤1+d'/8 → |q 1|≤d'/8 →
        Φ' (parabSheetF q)=D.clearDiscCore k b q) ∧
      (∀ q : Euc 2, |q 1|≤1+d'/8 → |q 0|≤d'/8 →
        Φ' (parabSheetG q)=D.sphereStripCore k q) ∧
      (∀ p∈parabLensInt2D, ∀ q : Euc 2, |q 0|≤1+W'.r_top/8 → |q 1|≤W'.r_top/8 →
        W'.wCore p≠Φ' (parabSheetF q)) ∧
      (∀ p∈parabLensInt2D, ∀ q : Euc 2, |q 1|≤1+W'.r_top/8 → |q 0|≤W'.r_top/8 →
        W'.wCore p≠Φ' (parabSheetG q)) ∧
      (∀ p∈parabLensInt2D, ∀ i (x : ClosedD2),
        IsManifoldTransverseAt 4 W'.wCore (discCoreMap4D (S.F₁ i)) p x.1) ∧
      (∀ p∈parabLensInt2D, ∀ i (u : SphereS2),
        IsManifoldTransverseAt 4 W'.wCore (sphereLocalCoreMap4D (S.G₁ i) u) p (sphereLocalCoord4D u)) ∧
      (∀ p∈parabLensInt2D, ∀ x y : SheetDom ι, x≠y →
        sheetCore S.F₁ S.G₁ x=sheetCore S.F₁ S.G₁ y → W'.wCore p≠sheetCore S.F₁ S.G₁ x) ∧
      {pa : Euc 2 × SheetDom ι | pa.1∈parabLensInt2D ∧
        W'.wCore pa.1=sheetCore S.F₁ S.G₁ pa.2}.Finite ∧
      (∀ p∈parabLensInt2D, ∀ a : SheetDom ι, W'.wCore p=sheetCore S.F₁ S.G₁ a →
        ∀ q∈parabLens2D, p≠q → W'.wCore p≠W'.wCore q) ∧
      (∀ p∈parabLensInt2D, ∀ l (u : unitInterval),
        W'.wCore p≠D.discArc l u ∧ W'.wCore p≠D.sphereArc l u) ∧
      (∀ p∈parabLens2D, ∀ i y, y∈parabLens2D →
        (W'.wCore p=β i y ↔ W.wCore p=β i y)) ∧
      (∀ p∈parabLens2D, ∀ i y, y∈parabLens2D → W'.wCore p=β i y →
        W'.wCore =ᶠ[𝓝 p] W.wCore) ∧
      (∀ p∈parabLens2D, ∀ i y, y∈parabLens2D →
        IsManifoldTransverseAt 4 W'.wCore (β i) p y) ∧
      (∀ p∈parabLens2D, ∀ q∈parabLens2D, p≠q →
        W'.wCore p=W'.wCore q → ∀ i y, y∈parabLens2D → W'.wCore p≠β i y) := by
  obtain ⟨n,source,surf,c,rad,Q,a,rW,rt,C,hsrc,hrad,hmap,hc,hdom,hQ,hQK,
    ha,haTop,haStrip,haD,hAF,hAG,hAFdom,hAGdom,hFmodel,hGmodel,hFclear,hGclear,
    hFsep,hGsep,hQF,hQG,hsm,hcenter,hhit,hΨ,himg,hrW,hrt,hcover,_⟩ :=
    D.exists_clean_actual_whitney_state_with_local_guides k W hρ hd hF hG htrD htrG hnoDp harc hfinite
  have hCmap : C.coreMap=W.wCore := by
    unfold CleanWhitneyState.coreMap FramedWhitneyDiscOnCollar4D.wCore
    rw [hΨ]
  have hCG : ∀ p∈parabLens2D, C.coreMap p∉L_guard := by
    rw [hCmap]
    exact fun p hp => Set.disjoint_left.mp hGuardCore ⟨p,hp,rfl⟩
  obtain ⟨u,Cthin,hu,hut,huW,hthinΨ,hthinImg,hthinCpt,hthinSub,hthinDis⟩ :=
    C.exists_thin_support hLguard hCG
  have hthinCore : Cthin.coreMap=W.wCore := by
    unfold CleanWhitneyState.coreMap
    rw [hthinΨ]
    exact hCmap
  let A_F := (Φ ∘ parabSheetF) '' stage3GuideFRect a
  let A_G := (Φ ∘ parabSheetG) '' stage3GuideGRect a
  let Arcs := ⋃ l, D.image l
  let Foreign := ⋃ i, β i '' parabLens2D
  let Rel := ((A_F∪A_G)∪Arcs)∪Foreign
  have hRel : IsClosed Rel := by
    apply IsClosed.union
    · apply IsClosed.union
      · exact ((hAF.image_of_continuousOn (hΦsm.continuousOn.comp
          parabSheetF_contDiff.continuous.continuousOn hAFdom)).union
          (hAG.image_of_continuousOn (hΦsm.continuousOn.comp
            parabSheetG_contDiff.continuous.continuousOn hAGdom))).isClosed
      · exact D.locallyFinite_image.isClosed_iUnion (fun l => (D.isCompact_image l).isClosed)
    · exact hLF.isClosed_iUnion (fun i => (isCompact_parabLens2D.image_of_continuousOn (hβ i)).isClosed)
  have hRelTriple : ∀ p∈Cthin.tripleSet, Cthin.Ψ_W (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0])∉Rel := by
    intro p hp h
    have hpair : ∃ q∈parabLens2D, p≠q ∧ Cthin.coreMap p=Cthin.coreMap q := by
      rcases hp.2 with ⟨q,hq,_,_,hne,_,_,he,_⟩ | ⟨q,hq,hne,he,_⟩
      · exact ⟨q,hq,hne,he⟩
      · exact ⟨q,hq,hne,he⟩
    obtain ⟨q,hq,hne,he⟩ := hpair
    have hpint := (Cthin.dp_int p hp.1 q hq hne he).1
    change Cthin.coreMap p∈Rel at h
    rw [hthinCore] at h he
    rcases h with ((⟨z,hz,heq⟩|⟨z,hz,heq⟩)|hA)|hB
    · exact hFclear p hpint z hz heq.symm
    · exact hGclear p hpint z hz heq.symm
    · obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hA
      rcases hl with ⟨t,ht⟩|⟨t,ht⟩
      · exact (harc p hpint l t).1 ht.symm
      · exact (harc p hpint l t).2 ht.symm
    · obtain ⟨i,y,hy,hyEq⟩ := Set.mem_iUnion.mp hB
      exact hNoSelfForeign p hp.1 q hq hne he i y hy hyEq.symm
  obtain ⟨rW',rt',Cclean,hRt,hImg,hClean,hGerm⟩ :=
    eliminate_whitney_triple_points_preserving_germs_4d hQ hsm
      (fun j => isCompact_closedBall (c j) (rad j)) Cthin hRel hRelTriple
  have hRelGerm : ∀ p∈parabLens2D, W.wCore p∈Rel ∨ Cclean.coreMap p∈Rel →
      Cclean.coreMap =ᶠ[𝓝 p] W.wCore := by
    intro p hp h
    have hh : Cthin.coreMap p∈Rel ∨ Cclean.coreMap p∈Rel := by rwa [hthinCore]
    have he : Cclean.coreMap =ᶠ[𝓝 p] Cthin.coreMap := hGerm p hp hh
    rwa [hthinCore] at he
  have hFClear : ∀ p∈parabLensInt2D, ∀ q∈stage3GuideFRect a,
      Cclean.coreMap p≠Φ (parabSheetF q) := by
    intro p hp q hq he
    have hL : Cclean.coreMap p∈Rel := Or.inl (Or.inl (Or.inl ⟨q,hq,he.symm⟩))
    exact hFclear p hp q hq ((hRelGerm p (parabLensInt2D_subset_parabLens2D hp) (Or.inr hL)).eq_of_nhds.symm.trans he)
  have hGClear : ∀ p∈parabLensInt2D, ∀ q∈stage3GuideGRect a,
      Cclean.coreMap p≠Φ (parabSheetG q) := by
    intro p hp q hq he
    have hL : Cclean.coreMap p∈Rel := Or.inl (Or.inl (Or.inr ⟨q,hq,he.symm⟩))
    exact hGclear p hp q hq ((hRelGerm p (parabLensInt2D_subset_parabLens2D hp) (Or.inr hL)).eq_of_nhds.symm.trans he)
  have hNewCover : ∀ p∈parabLensInt2D, ∀ z : SheetDom ι,
      Cclean.coreMap p=sheetCore S.F₁ S.G₁ z →
      ∃ j, ∃ y∈Metric.closedBall (c j) (rad j),
        stage3ActualSourceChartLift (source j) y=z ∧ Cclean.coreMap p=surf j y := by
    intro p hp z he
    have hNot : sheetCore S.F₁ S.G₁ z∉Q := by
      rw [← he]
      exact Cclean.disj_K p (parabLensInt2D_subset_parabLens2D hp)
    rcases z with ⟨i,x⟩|⟨i,v⟩
    · rcases hQF i x hNot with ⟨_,q,hq,hqE,_⟩|⟨j,y,hy,hLift⟩
      · exact (hFClear p hp q hq (he.trans (hqE.symm.trans (hFmodel q hq).symm))).elim
      · have hy' := Metric.ball_subset_closedBall hy
        have hEq := stage3ActualSourceChartLift_map_eq (S:=S) (source j) (hdom j hy')
        rw [← hmap j,hLift] at hEq
        exact ⟨j,y,hy',hLift,he.trans hEq.symm⟩
    · rcases hQG i v hNot with ⟨_,q,hq,hqE,_⟩|⟨j,y,hy,hLift⟩
      · exact (hGClear p hp q hq (he.trans (hqE.symm.trans (hGmodel q hq).symm))).elim
      · have hy' := Metric.ball_subset_closedBall hy
        have hEq := stage3ActualSourceChartLift_map_eq (S:=S) (source j) (hdom j hy')
        rw [← hmap j,hLift] at hEq
        exact ⟨j,y,hy',hLift,he.trans hEq.symm⟩
  obtain ⟨hNewD,hNewG,hNewNoDp,hNewFinite,hNewSelf⟩ :=
    Cclean.recover_actual_hit_geometry source hmap hdom hNewCover hClean
  let Cfixed := Cclean.weakenObstacle hQK
  have hImgSub : Cfixed.img_sub⊆W.compactCarrier := by
    change Cclean.img_sub⊆W.compactCarrier
    rw [hImg]
    exact hthinSub.trans (by rw [himg])
  have hImgGuard : Disjoint Cfixed.img_sub L_guard := by
    change Disjoint Cclean.img_sub L_guard
    rw [hImg]
    exact hthinDis
  obtain ⟨ρ',Wraw,hρ',hρ'lt,hInj',hSm',hBij',hΨ',hCore',hImg',hF',hG'⟩ :=
    Cfixed.exists_rebased_framed_whitney P.isClosed_K_union_bdy
      (W.compactCarrier_small.mono hImgSub) hρ hΦinj
  let d' := min Wraw.r_top (min d a)
  have hd' : 0<d' := lt_min Wraw.hrtop_pos (lt_min hd ha)
  have hd't : d'≤Wraw.r_top := min_le_left _ _
  have hd'd : d'≤d := (min_le_right _ _).trans (min_le_left _ _)
  have hd'a : d'≤a := (min_le_right _ _).trans (min_le_right _ _)
  have hd'W : d'≤Wraw.r_W := hd't.trans Wraw.hrtop_le
  let W' := Wraw.narrow d' hd' hd'W
  have hdEq : d'=W'.r_top := by change d'=min Wraw.r_top d'; rw [min_eq_right hd't]
  have hImgW : W'.Ψ_W '' Metric.thickening W'.r_W parabLens4D ⊆ Cfixed.img_sub :=
    (Set.image_mono (Metric.thickening_mono hd'W _)).trans hImg'
  have hW'core : W'.wCore=Cclean.coreMap := hCore'

  have hNewArc : ∀ p∈parabLensInt2D, ∀ l (t : unitInterval),
      Cclean.coreMap p≠D.discArc l t ∧ Cclean.coreMap p≠D.sphereArc l t := by
    intro p hp l t
    constructor
    · intro he
      have hL : Cclean.coreMap p∈Rel := Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l,Or.inl ⟨t,he.symm⟩⟩))
      exact (harc p hp l t).1 ((hRelGerm p (parabLensInt2D_subset_parabLens2D hp) (Or.inr hL)).eq_of_nhds.symm.trans he)
    · intro he
      have hL : Cclean.coreMap p∈Rel := Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l,Or.inr ⟨t,he.symm⟩⟩))
      exact (harc p hp l t).2 ((hRelGerm p (parabLensInt2D_subset_parabLens2D hp) (Or.inr hL)).eq_of_nhds.symm.trans he)
  have hForeignGerm : ∀ p∈parabLens2D, ∀ i y, y∈parabLens2D →
      (W.wCore p=β i y ∨ Cclean.coreMap p=β i y) → Cclean.coreMap =ᶠ[𝓝 p] W.wCore := by
    intro p hp i y hy he
    apply hRelGerm p hp
    exact he.imp (fun h => Or.inr (Set.mem_iUnion.mpr ⟨i,⟨y,hy,h.symm⟩⟩))
      (fun h => Or.inr (Set.mem_iUnion.mpr ⟨i,⟨y,hy,h.symm⟩⟩))
  have hForeignIff : ∀ p∈parabLens2D, ∀ i y, y∈parabLens2D →
      (Cclean.coreMap p=β i y ↔ W.wCore p=β i y) := by
    intro p hp i y hy
    constructor
    · intro he
      exact (hForeignGerm p hp i y hy (Or.inr he)).eq_of_nhds.symm.trans he
    · intro he
      exact (hForeignGerm p hp i y hy (Or.inl he)).eq_of_nhds.trans he
  refine ⟨ρ',d',Cfixed.Ψ_W,W',hρ',hρ'lt,hd',hdEq,hSm',hInj',hBij',
    hImgW.trans hImgSub,hImgGuard.mono_left hImgW,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro q h0 h1
    have hq : (WithLp.toLp 2 ![q 0,q 1] : Euc 2)=q := by ext i; fin_cases i <;> rfl
    have he := hF' (q 0) (q 1) (by linarith) (by linarith)
    rw [hq] at he
    exact he.trans (hF q (by linarith) (by linarith))
  · intro q h1 h0
    have hq : (WithLp.toLp 2 ![q 0,q 1] : Euc 2)=q := by ext i; fin_cases i <;> rfl
    have he := hG' (q 0) (q 1) (by linarith) (by linarith)
    rw [hq] at he
    exact he.trans (hG q (by linarith) (by linarith))
  · intro p hp q h0 h1 he
    rw [hW'core] at he
    rw [← hdEq] at h0 h1
    have hq : (WithLp.toLp 2 ![q 0,q 1] : Euc 2)=q := by ext i; fin_cases i <;> rfl
    have hNewOld := hF' (q 0) (q 1) (by linarith) (by linarith)
    rw [hq] at hNewOld
    exact hFClear p hp q ⟨by linarith,by linarith⟩ (he.trans hNewOld)
  · intro p hp q h1 h0 he
    rw [hW'core] at he
    rw [← hdEq] at h1 h0
    have hq : (WithLp.toLp 2 ![q 0,q 1] : Euc 2)=q := by ext i; fin_cases i <;> rfl
    have hNewOld := hG' (q 0) (q 1) (by linarith) (by linarith)
    rw [hq] at hNewOld
    exact hGClear p hp q ⟨by linarith,by linarith⟩ (he.trans hNewOld)
  · rw [hW'core]; exact hNewD
  · rw [hW'core]; exact hNewG
  · rw [hW'core]; exact hNewNoDp
  · rw [hW'core]; exact hNewFinite
  · rw [hW'core]; exact hNewSelf
  · rw [hW'core]; exact hNewArc
  · rw [hW'core]; exact hForeignIff
  · rw [hW'core]
    exact fun p hp i y hy he => hForeignGerm p hp i y hy (Or.inr he)
  · rw [hW'core]
    intro p hp i y hy he
    have hev := hForeignGerm p hp i y hy (Or.inr he)
    have heOld := (hForeignIff p hp i y hy).mp he
    have htr := htrForeign p hp i y hy heOld
    change LinearMap.range
        (fderiv ℝ (chartAt Euc4 (Cclean.coreMap p) ∘ Cclean.coreMap) p).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (chartAt Euc4 (Cclean.coreMap p) ∘ β i) y).toLinearMap=⊤
    rw [hev.eq_of_nhds,(hev.fun_comp (chartAt Euc4 (W.wCore p))).fderiv_eq]
    exact htr
  · rw [hW'core]
    intro p hp q hq hne he i y hy heY
    have hpOld := (hForeignIff p hp i y hy).mp heY
    have hqOld := (hForeignIff q hq i y hy).mp (he.symm.trans heY)
    exact hNoSelfForeign p hp q hq hne (hpOld.trans hqOld.symm) i y hy hpOld

end PreFClear
#print axioms exists_stage3_preF_triple_clearance
end Poincare4DModern.Core
