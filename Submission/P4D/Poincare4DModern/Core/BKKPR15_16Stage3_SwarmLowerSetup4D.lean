import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3CleanExternalMerge4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3CleanActualLocalGuideSources4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3NarrowWhitneyFraming4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3StationaryDoubleObstacle4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3SphereStripPatchTransport4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Actual source isolation, boundary-in-guide recovery, disc-strip sign
transport, and closed obstacles for the stationary lower-side Casson Fig. 15.9
move. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

section LowerSetup
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ δW : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ} (D : Stage3MixedWhitneyArcs S) (k : D.κ)
  (b : Bool) {ρ : ℝ} {Φ : Euc4 → M}
  (W : FramedWhitneyDiscOnCollar4D r δW (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ Φ)

private lemma swarm_lower_edge_of_not_int {p : Euc 2}
    (hp : p ∈ parabLens2D) (hbelow : p 1 < 1-p 0^2) (hnot : p ∉ parabLensInt2D) :
    p 1 = p 0^2-1 ∧ |p 0| < 1 := by
  have hs : p 0^2 < 1 := by linarith [hp.2.1]
  have hs' : |p 0| < 1 := by rw [← sq_abs] at hs; nlinarith [abs_nonneg (p 0)]
  refine ⟨?_,hs'⟩
  by_contra hn
  exact hnot ⟨hs',lt_of_le_of_ne hp.2.1 (Ne.symm hn),hbelow⟩

private lemma swarm_lower_edge_eq_collar {p : Euc 2}
    (hp : p ∈ parabLens2D) (hlo : p 1 = p 0^2-1) :
    W.wCore p = Φ (parabSheetF (WithLp.toLp 2 ![p 0,(0:ℝ)])) := by
  unfold FramedWhitneyDiscOnCollar4D.wCore
  have he : (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0] : Euc4) =
      parabSheetF (WithLp.toLp 2 ![p 0,(0:ℝ)]) := by ext j; fin_cases j <;> simp [parabSheetF,hlo]
  rw [he,W.eq_parabSheetF (p 0) 0 (by linarith [hp.1,W.hrtop_pos])
    (by rw [abs_zero]; exact div_pos W.hrtop_pos (by norm_num))]

private lemma swarm_upper_edge_eq_collar {p : Euc 2}
    (hp : p ∈ parabLens2D) (hhi : p 1 = 1-p 0^2) :
    W.wCore p = Φ (parabSheetG (WithLp.toLp 2 ![(0:ℝ),p 0])) := by
  unfold FramedWhitneyDiscOnCollar4D.wCore
  have he : (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0] : Euc4) =
      parabSheetG (WithLp.toLp 2 ![(0:ℝ),p 0]) := by ext j; fin_cases j <;> simp [parabSheetG,hhi]
  rw [he,W.eq_parabSheetG 0 (p 0) (by linarith [hp.1,W.hrtop_pos])
    (by rw [abs_zero]; exact div_pos W.hrtop_pos (by norm_num))]

/-- On the entire boundary `parabLens2D \ parabLensInt2D`, `W.wCore` lands in
`D.image k` for any positive width `d > 0` where `Φ` agrees with the two
guide core strips. -/
theorem swarm_wCore_boundary_in_guide
    {d : ℝ} (hd : 0 < d)
    (hF : ∀ q : Euc 2, |q 0| ≤ 1+d/8 → |q 1| ≤ d/8 →
      Φ (parabSheetF q) = D.clearDiscCore k b q)
    (hG : ∀ q : Euc 2, |q 1| ≤ 1+d/8 → |q 0| ≤ d/8 →
      Φ (parabSheetG q) = D.sphereStripCore k q) :
    W.wCore '' (parabLens2D \ parabLensInt2D) ⊆ D.image k := by
  rintro _ ⟨p,⟨hp,hnot⟩,rfl⟩
  have hsI : p 0 ∈ Set.Icc (-1:ℝ) 1 := abs_le.mp hp.1
  let t := Stage3MixedWhitneyArcs.stripClock (p 0) hsI
  by_cases hhi : p 1 = 1 - p 0 ^ 2
  · right
    refine ⟨t,?_⟩
    have hc := swarm_upper_edge_eq_collar W hp hhi
    rw [hG _ (by change |p 0| ≤ _; linarith [hp.1,hd])
      (by change |(0:ℝ)| ≤ _; rw [abs_zero]; linarith [hd])] at hc
    rw [hc]
    unfold Stage3MixedWhitneyArcs.sphereStripCore
    exact (D.sphereStripMap_on_arc k (p 0) hsI).symm
  · left
    refine ⟨t,?_⟩
    have hbelow : p 1 < 1 - p 0 ^ 2 := lt_of_le_of_ne hp.2.2 hhi
    obtain ⟨hlo,_⟩ := swarm_lower_edge_of_not_int hp hbelow hnot
    have hc := swarm_lower_edge_eq_collar W hp hlo
    rw [hF _ (by change |p 0| ≤ _; linarith [hp.1,hd])
      (by change |(0:ℝ)| ≤ _; rw [abs_zero]; linarith [hd])] at hc
    rw [hc]
    change D.discArc k t = D.orientedDiscStripMap k b (WithLp.toLp 2 ![p 0,(0:ℝ),0,0])
    rw [D.orientedDiscStripMap_on_arc,D.discStripMap_on_arc k (p 0) hsI]

/-- The complete actual stationary-source lower exclusion setup passed
to the genuine Fig. 15.9 local move. -/
structure SwarmStationaryLowerSetup (i : ι) (x : ClosedD2) (p : Euc 2) (B : Set M) where
  narrowed : FramedWhitneyDiscOnCollar4D r δW (K ∪ ⋃ j, Set.range (P.boundary j).map) ρ Φ
  core_eq : narrowed.wCore = W.wCore
  carrier_sub : narrowed.Ψ_W '' Metric.thickening narrowed.r_W parabLens4D ⊆ W.compactCarrier
  radius_le : narrowed.r_top ≤ D.stripRadius k
  r_u0 : ℝ
  r_u0_pos : 0 < r_u0
  sourceBall : Metric.closedBall x.1 (2*r_u0) ⊆ OpenD2
  sourceClean : ∀ u ∈ Metric.closedBall x.1 r_u0, ∀ q ∈ parabLens2D,
    discCoreMap4D (S.F₁ i) u = narrowed.wCore q → u=x.1
  sourceGuideClear : ∀ u ∈ Metric.closedBall x.1 r_u0, ∀ l (t : unitInterval),
    discCoreMap4D (S.F₁ i) u ≠ D.discArc l t ∧ discCoreMap4D (S.F₁ i) u ≠ D.sphereArc l t
  Z : Set (Euc 2)
  Z_finite : Z.Finite
  p_not_Z : p ∉ Z
  avoid : Set M
  avoid_closed : IsClosed avoid
  avoid_B : B ⊆ avoid
  avoid_obstacle : (K ∪ ⋃ j, Set.range (P.boundary j).map) ⊆ avoid
  avoid_G : (⋃ j, Set.range (S.G₁ j).core) ⊆ avoid
  avoid_below : ∀ q ∈ parabLens2D, q 1 < 1-q 0^2 → narrowed.wCore q ∈ avoid → q∈Z
  F_clear : ∀ q ∈ parabLensInt2D, ∀ y : Euc 2, |y 0| ≤ 1+narrowed.r_top/8 →
    |y 1| ≤ narrowed.r_top/8 → narrowed.wCore q ≠ Φ (parabSheetF y)
  F_model : ∀ q : Euc 2, |q 0| ≤ 1+narrowed.r_top/8 → |q 1| ≤ narrowed.r_top/8 →
    Φ (parabSheetF q) = D.orientedDiscStripMap k b (euc2ProdToEuc4 (q,0))
  source_cover : ∀ j (y : ClosedD2), (S.F₁ j).core y ∉ avoid →
    (j=i ∧ y.1∈Metric.ball x.1 r_u0) ∨
    (j=(D.pair k).disc ∧ ∃ q : Euc 2,
      |q 0| < 1+narrowed.r_top/8 ∧ |q 1| < narrowed.r_top/8 ∧
      D.orientedDiscStripMap k b (euc2ProdToEuc4 (q,0)) = (S.F₁ j).core y ∧
      D.discStripBase k (flipEuc2 b q)=y.1)
  mover_off_guide : ∀ u∈Metric.closedBall x.1 r_u0, ∀ q : Euc 2,
    |q 0| ≤ 1+narrowed.r_top/8 → |q 1| ≤ narrowed.r_top/8 →
    discCoreMap4D (S.F₁ i) u ≠ Φ (parabSheetF q)

set_option maxHeartbeats 1800000 in
/-- Choose the actual isolated lower guide and moving disc source ball,
with every excluded source image closed. The extra obstacle `B` is allowed
to meet finitely many model points below the upper edge (e.g. foreign
Whitney cores); the chosen hit is outside that finite set. -/
theorem exists_swarm_stationary_lower_setup
    (hρ : 0 < ρ)
    (hΦsm : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ Φ (Metric.thickening ρ parabLensBdry4D))
    (hΦinj : InjOn Φ (Metric.thickening ρ parabLensBdry4D))
    {d : ℝ} (hd : 0 < d)
    (hF : ∀ q : Euc 2, |q 0| ≤ 1+d/8 → |q 1| ≤ d/8 →
      Φ (parabSheetF q) = D.clearDiscCore k b q)
    (hG : ∀ q : Euc 2, |q 1| ≤ 1+d/8 → |q 0| ≤ d/8 →
      Φ (parabSheetG q) = D.sphereStripCore k q)
    (htrD : ∀ p ∈ parabLensInt2D, ∀ i (x : ClosedD2),
      IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (S.F₁ i)) p x.1)
    (htrG : ∀ p ∈ parabLensInt2D, ∀ i (u : SphereS2),
      IsManifoldTransverseAt 4 W.wCore (sphereLocalCoreMap4D (S.G₁ i) u) p (sphereLocalCoord4D u))
    (hnoDp : ∀ p ∈ parabLensInt2D, ∀ a d : SheetDom ι, a ≠ d →
      sheetCore S.F₁ S.G₁ a = sheetCore S.F₁ S.G₁ d → W.wCore p ≠ sheetCore S.F₁ S.G₁ a)
    (harc : ∀ p ∈ parabLensInt2D, ∀ l (t : unitInterval),
      W.wCore p ≠ D.discArc l t ∧ W.wCore p ≠ D.sphereArc l t)
    (hfinite : {pa : Euc 2 × SheetDom ι | pa.1 ∈ parabLensInt2D ∧
      W.wCore pa.1 = sheetCore S.F₁ S.G₁ pa.2}.Finite)
    (i : ι) (x : ClosedD2) {p : Euc 2} (hp : p ∈ parabLensInt2D)
    (hHit : W.wCore p = (S.F₁ i).core x)
    {B : Set M} (hB : IsClosed B) {Z_B : Set (Euc 2)} (hZB : Z_B.Finite)
    (hpZB : p∉Z_B)
    (hBhit : ∀ q∈parabLens2D, q 1 < 1-q 0^2 → W.wCore q∈B → q∈Z_B) :
    Nonempty (SwarmStationaryLowerSetup D k b W i x p B) := by
  classical
  obtain ⟨n,source,surf,c,rad,Q,a,rW,rt,C,hsrc,hrad,hmap,hc,hdom,hQ,hQK,
    ha,haTop,haStrip,haD,hAF,hAG,hAFdom,hAGdom,hFmodel,hGmodel,hFclear,hGclear,
    hFsep,hGsep,hQF,hQG,hsm,hcenter,hhit,hΨ,himg,hrW,hrt,hcover,_⟩ :=
    D.exists_clean_actual_whitney_state_with_local_guides k W hρ hd hF hG htrD htrG hnoDp harc hfinite
  let dom (j : Fin n) := Metric.closedBall (c j) (rad j)
  have hcmap : C.coreMap = W.wCore := by unfold CleanWhitneyState.coreMap FramedWhitneyDiscOnCollar4D.wCore; rw [hΨ]
  have hQdis (q : Euc 2) (hq : q∈parabLens2D) : W.wCore q∉Q := by
    rw [← hcmap]; exact C.disj_K q hq
  have hexact (j : Fin n) (q : Euc 2) (hq : q∈parabLens2D) (y : Euc 2) (hy : y∈dom j)
      (he : W.wCore q=surf j y) : q∈parabLensInt2D ∧ y=c j := by
    have hpint := C.ext_int j q hq y hy (by rw [hΨ]; exact he)
    have hLift : surf j y = sheetCore S.F₁ S.G₁ (stage3ActualSourceChartLift (source j) y) := by
      rw [hmap]; exact stage3ActualSourceChartLift_map_eq (S := S) _ (hdom j hy)
    obtain ⟨l,hl,hEl⟩ := hcover q hpint _ (he.trans hLift)
    have hn : j=l ∧ y=c l := by
      by_contra hh
      push Not at hh
      exact C.ext_no_dp_on_W j l y hy (c l) (Metric.mem_closedBall_self (hrad l).le)
        (by tauto) (he.symm.trans hEl) q hq (by rw [hΨ]; exact he)
    exact ⟨hpint,by rw [hn.1]; exact hn.2⟩
  obtain ⟨j₀,hj₀,hjHit⟩ := hcover p hp (Sum.inl (i,x)) hHit
  have hc₀ : c j₀=x.1 := by rw [hc,hj₀,stage3ActualSourceChartCenter_disc]
  have hf₀ : surf j₀=discCoreMap4D (S.F₁ i) := by rw [hmap,hj₀,stage3ActualSourceChartMap_disc]
  have hdom₀ : dom j₀ ⊆ OpenD2 := by
    have h := hdom j₀
    rw [hj₀] at h
    exact h
  let Guides := ⋃ l, D.image l
  have hGuides : IsClosed Guides := D.locallyFinite_image.isClosed_iUnion (fun l => (D.isCompact_image l).isClosed)
  have hCenterClear : surf j₀ (c j₀) ∉ Guides := by
    rw [← hjHit]
    intro he
    obtain ⟨l,he⟩ := Set.mem_iUnion.mp he
    rcases he with ⟨t,he⟩|⟨t,he⟩
    · exact (harc p hp l t).1 he.symm
    · exact (harc p hp l t).2 he.symm
  have hOpen := hGuides.isOpen_compl.preimage (hsm j₀).continuous
  obtain ⟨e,he,hEsub⟩ := Metric.isOpen_iff.mp hOpen _ hCenterClear
  let r₀ := min (rad j₀/2) (e/2)
  have hr₀ : 0 < r₀ := lt_min (half_pos (hrad j₀)) (half_pos he)
  have hr₀rad : r₀ ≤ rad j₀/2 := min_le_left _ _
  have hr₀e : r₀ < e := (min_le_right _ _).trans_lt (half_lt_self he)
  have hBall : Metric.closedBall x.1 (2*r₀) ⊆ OpenD2 := by
    rw [← hc₀]
    exact (Metric.closedBall_subset_closedBall (by linarith)).trans hdom₀
  have hBallDom : Metric.closedBall x.1 r₀ ⊆ dom j₀ := by
    rw [← hc₀]
    exact Metric.closedBall_subset_closedBall (by linarith [hrad j₀])
  have hMovingClean (u : Euc 2) (hu : u∈Metric.closedBall x.1 r₀) (q : Euc 2) (hq : q∈parabLens2D)
      (heq : discCoreMap4D (S.F₁ i) u=W.wCore q) : u=x.1 := by
    have he' : W.wCore q=surf j₀ u := by rw [hf₀]; exact heq.symm
    exact (hexact j₀ q hq u (hBallDom hu) he').2.trans hc₀
  have hMovingGuide (u : Euc 2) (hu : u∈Metric.closedBall x.1 r₀) :
      discCoreMap4D (S.F₁ i) u∉Guides := by
    rw [← hf₀]
    apply hEsub
    rw [hc₀]
    exact Metric.closedBall_subset_ball hr₀e hu
  let w := min a (W.r_W/2)
  have hw : 0 < w := lt_min ha (half_pos W.hrW_pos)
  have hwW : w ≤ W.r_W := (min_le_right _ _).trans (half_le_self W.hrW_pos.le)
  let Wn := W.narrow w hw hwW
  have hrt : Wn.r_top ≤ a := Wn.hrtop_le.trans (min_le_left _ _)
  have hWnsub : Wn.Ψ_W '' Metric.thickening Wn.r_W parabLens4D ⊆ W.compactCarrier :=
    (W.narrow_image_sub_closed _ _ _).trans (Set.image_mono (Metric.cthickening_mono (min_le_right _ _) _))
  have hFnew (q : Euc 2) (h0 : |q 0|≤1+Wn.r_top/8) (h1 : |q 1|≤Wn.r_top/8) :
      Φ (parabSheetF q)=D.orientedDiscStripMap k b (euc2ProdToEuc4 (q,0)) :=
    hFmodel q ⟨by linarith,by linarith⟩
  let Other := ⋃ j : {j : Fin n // j≠j₀}, surf j.1 '' dom j.1
  have hOther : IsClosed Other := isClosed_iUnion_of_finite (fun j =>
    ((isCompact_closedBall (c j.1) (rad j.1)).image (hsm j.1).continuous).isClosed)
  let FarSource := surf j₀ '' (dom j₀ \ Metric.ball x.1 r₀)
  have hFarSource : IsClosed FarSource :=
    (((isCompact_closedBall (c j₀) (rad j₀)).diff Metric.isOpen_ball).image (hsm j₀).continuous).isClosed
  let NewRect : Set (Euc 2) := {q | |q 0|<1+Wn.r_top/8 ∧ |q 1|<Wn.r_top/8}
  have hNewOpen : IsOpen NewRect :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).continuous.abs continuous_const).inter
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 2)).continuous.abs continuous_const)
  let FarGuide := (Φ ∘ parabSheetF) '' (stage3GuideFRect a \ NewRect)
  have hFarGuide : IsClosed FarGuide :=
    ((hAF.diff hNewOpen).image_of_continuousOn
      (hΦsm.continuousOn.comp parabSheetF_contDiff.continuous.continuousOn
        (fun q hq => hAFdom hq.1))).isClosed
  let G := ⋃ j, Set.range (S.G₁ j).core
  have hGclosed : IsClosed G := stage3SphereCoreUnion_closed S
  let Qall := Q ∪ Other ∪ FarSource ∪ FarGuide ∪ G ∪ B
  have hQall : IsClosed Qall := ((((hQ.union hOther).union hFarSource).union hFarGuide).union hGclosed).union hB
  let HitPar := Prod.fst '' {pa : Euc 2 × SheetDom ι | pa.1 ∈ parabLensInt2D ∧
    W.wCore pa.1=sheetCore S.F₁ S.G₁ pa.2}
  let Z := (HitPar \ {p}) ∪ Z_B
  have hZ : Z.Finite := ((hfinite.image Prod.fst).sdiff).union hZB
  have hpZ : p∉Z := fun h => h.elim (fun h' => h'.2 rfl) hpZB
  have hOtherHit (q : Euc 2) (hq : q∈parabLens2D) (heq : W.wCore q∈Other) : q∈HitPar \ {p} := by
    obtain ⟨j,y,hy,hj⟩ := Set.mem_iUnion.mp heq
    have hqint := (hexact j.1 q hq y hy hj.symm).1
    have hLift : surf j.1 y=sheetCore S.F₁ S.G₁ (stage3ActualSourceChartLift (source j.1) y) := by
      rw [hmap]; exact stage3ActualSourceChartLift_map_eq (S := S) _ (hdom j.1 hy)
    refine ⟨⟨(q,_),⟨hqint,hj.symm.trans hLift⟩,rfl⟩,?_⟩
    intro h
    have he : q=p := Set.mem_singleton_iff.mp h
    subst q
    exact C.ext_no_dp_on_W j₀ j.1 (c j₀) (Metric.mem_closedBall_self (hrad j₀).le) y hy
      (Or.inl j.2.symm) (hjHit.symm.trans hj.symm) p (parabLensInt2D_subset_parabLens2D hp)
      (by rw [hΨ]; exact hjHit)
  have hFarSourceHit (q : Euc 2) (hq : q∈parabLens2D) : W.wCore q∉FarSource := by
    rintro ⟨u,⟨hu,hnot⟩,heq⟩
    have h := (hexact j₀ q hq u hu heq.symm).2.trans hc₀
    rw [h] at hnot
    exact hnot (Metric.mem_ball_self hr₀)
  have hFarGuideHit (q : Euc 2) (hq : q∈parabLens2D) (hbelow : q 1 < 1-q 0^2) : W.wCore q∉FarGuide := by
    rintro ⟨y,⟨hy,hyN⟩,heq⟩
    by_cases hint : q∈parabLensInt2D
    · exact hFclear q hint y hy heq.symm
    · obtain ⟨hlo,hs⟩ := swarm_lower_edge_of_not_int hq hbelow hint
      let u : Euc 2 := WithLp.toLp 2 ![q 0,(0:ℝ)]
      have huA : u∈stage3GuideFRect a := ⟨by change |q 0|≤_; linarith [ha],by change |(0:ℝ)|≤_; rw [abs_zero]; linarith⟩
      have huN : u∈NewRect := ⟨by change |q 0|<_; linarith [Wn.hrtop_pos],
        by change |(0:ℝ)|<_; rw [abs_zero]; linarith [Wn.hrtop_pos]⟩
      have he' : Φ (parabSheetF y)=Φ (parabSheetF u) := heq.trans (swarm_lower_edge_eq_collar W hq hlo)
      have he'' := hΦinj (hAFdom hy) (hAFdom huA) he'
      have hEq : y=u := by
        ext j
        fin_cases j
        · exact congrArg (fun z : Euc4 => z 1) he''
        · exact congrArg (fun z : Euc4 => z 3) he''
      exact hyN (by rw [hEq]; exact huN)
  have hGHit (q : Euc 2) (hq : q∈parabLens2D) (hbelow : q 1 < 1-q 0^2)
      (heq : W.wCore q∈G) : q∈HitPar \ {p} := by
    obtain ⟨j,u,he⟩ := Set.mem_iUnion.mp heq
    have hint : q∈parabLensInt2D := by
      by_contra hn
      exact D.lower_axis_off_spheres k W
        (fun s hs => hF _ (by change |s| ≤ _; linarith) (by change |(0:ℝ)| ≤ _; rw [abs_zero]; linarith))
        q hq hbelow hn (Set.mem_iUnion.mpr ⟨j,u,he⟩)
    refine ⟨⟨(q,Sum.inr (j,u)),⟨hint,he.symm⟩,rfl⟩,?_⟩
    intro h
    have h' : q=p := Set.mem_singleton_iff.mp h
    subst q
    exact hnoDp p hp (Sum.inl (i,x)) (Sum.inr (j,u)) (by simp)
      (hHit.symm.trans he.symm) hHit
  have hAvoidBelow (q : Euc 2) (hq : q∈parabLens2D) (hbelow : q 1<1-q 0^2) (he : Wn.wCore q∈Qall) : q∈Z := by
    rcases he with ((((h|h)|h)|h)|h)|h
    · exact (hQdis q hq h).elim
    · exact Or.inl (hOtherHit q hq h)
    · exact (hFarSourceHit q hq h).elim
    · exact (hFarGuideHit q hq hbelow h).elim
    · exact Or.inl (hGHit q hq hbelow h)
    · exact Or.inr (hBhit q hq hbelow h)
  have hSourceCover (j : ι) (y : ClosedD2) (hy : (S.F₁ j).core y ∉ Qall) :
      (j=i ∧ y.1∈Metric.ball x.1 r₀) ∨
      (j=(D.pair k).disc ∧ ∃ q : Euc 2, |q 0|<1+Wn.r_top/8 ∧ |q 1|<Wn.r_top/8 ∧
        D.orientedDiscStripMap k b (euc2ProdToEuc4 (q,0)) = (S.F₁ j).core y ∧
        D.discStripBase k (flipEuc2 b q)=y.1) := by
    have hyQ : (S.F₁ j).core y∉Q := fun h => hy (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
    rcases hQF j y hyQ with ⟨hj,q,hq,he,hpar⟩|⟨l,u,hu,hLift⟩
    · have hqN : q∈NewRect := by
        by_contra hnot
        exact hy (Or.inl (Or.inl (Or.inr ⟨q,⟨hq,hnot⟩,(hFmodel q hq).trans he⟩)))
      exact Or.inr ⟨hj,q,hqN.1,hqN.2,he,hpar⟩
    · have huC : u∈dom l := Metric.ball_subset_closedBall hu
      have hEval : surf l u=(S.F₁ j).core y := by
        rw [hmap,stage3ActualSourceChartLift_map_eq (S := S) _ (hdom l huC),hLift]
        rfl
      have hl : l=j₀ := by
        by_contra hnot
        exact hy (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨l,hnot⟩,⟨u,huC,hEval⟩⟩))))))
      subst l
      have hu₀ : u∈Metric.ball x.1 r₀ := by
        by_contra hnot
        exact hy (Or.inl (Or.inl (Or.inl (Or.inr ⟨u,⟨huC,hnot⟩,hEval⟩))))
      have huD : u∈OpenD2 := hdom₀ huC
      let y' : ClosedD2 := ⟨u,Metric.ball_subset_closedBall huD⟩
      have hLift' : stage3ActualSourceChartLift (source j₀) u = Sum.inl (i,y') := by
        rw [hj₀]
        exact stage3ActualSourceChartLift_disc i x y' huD
      have he := Sum.inl.inj (hLift'.symm.trans hLift)
      exact Or.inl ⟨(congrArg Prod.fst he).symm,by rw [← congrArg (fun z : ι×ClosedD2 => z.2.1) he]; exact hu₀⟩
  refine ⟨{
    narrowed := Wn
    core_eq := rfl
    carrier_sub := hWnsub
    radius_le := hrt.trans haStrip
    r_u0 := r₀
    r_u0_pos := hr₀
    sourceBall := hBall
    sourceClean := hMovingClean
    sourceGuideClear := fun u hu l t => ⟨fun he => hMovingGuide u hu (Set.mem_iUnion.mpr ⟨l,Or.inl ⟨t,he.symm⟩⟩),
      fun he => hMovingGuide u hu (Set.mem_iUnion.mpr ⟨l,Or.inr ⟨t,he.symm⟩⟩)⟩
    Z := Z
    Z_finite := hZ
    p_not_Z := hpZ
    avoid := Qall
    avoid_closed := hQall
    avoid_B := Set.subset_union_right
    avoid_obstacle := fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hQK h)))))
    avoid_G := fun _ h => Or.inl (Or.inr h)
    avoid_below := hAvoidBelow
    F_clear := fun q hq y h0 h1 => hFclear q hq y ⟨by linarith,by linarith⟩
    F_model := hFnew
    source_cover := hSourceCover
    mover_off_guide := ?_ }⟩
  intro u hu y h0 h1 he
  have hy : y∈stage3GuideFRect a := ⟨by linarith,by linarith⟩
  have hz : (WithLp.toLp 2 ![y 0,y 1,(0:ℝ),0] : Euc4) = euc2ProdToEuc4 (y,0) := by ext j; fin_cases j <;> rfl
  apply hFsep y hy j₀ u (hBallDom hu)
  unfold Stage3MixedWhitneyArcs.clearDiscCore
  rw [hz,← hFmodel y hy,hf₀]
  exact he.symm

/-- The oriented disc-strip parameter map `q ↦ D.discStripBase k (flipEuc2 b q)`
is globally smooth, bijective in derivative, and injective. -/
theorem swarm_orientedDiscStripBase_regular_inj :
    ContDiff ℝ ∞ (fun q : Euc 2 => D.discStripBase k (flipEuc2 b q)) ∧
    (∀ q, Function.Bijective (fderiv ℝ (fun t : Euc 2 => D.discStripBase k (flipEuc2 b t)) q)) ∧
    Function.Injective (fun q : Euc 2 => D.discStripBase k (flipEuc2 b q)) := by
  let T : Euc 2 → Euc 2 := D.discStripBase k ∘ (flipEuc2CLE b : Euc 2 → Euc 2)
  have hT_eq : (fun q : Euc 2 => D.discStripBase k (flipEuc2 b q)) = T := by
    funext q; cases b <;> rfl
  rw [hT_eq]
  have hReg := D.discStripBase_regular k
  have hFlipCD : ContDiff ℝ ∞ (flipEuc2CLE b : Euc 2 → Euc 2) := (flipEuc2CLE b).contDiff
  have hFlipBij : ∀ q, Function.Bijective (fderiv ℝ (flipEuc2CLE b : Euc 2 → Euc 2) q) := by
    intro q
    rw [(flipEuc2CLE b).hasFDerivAt.fderiv]
    exact (flipEuc2CLE b).bijective
  refine ⟨hReg.1.comp hFlipCD, fun q => ?_, ?_⟩
  · dsimp only [T]
    rw [fderiv_comp q (hReg.1.differentiable (by simp) _) (hFlipCD.differentiable (by simp) q)]
    exact (hReg.2 _).comp (hFlipBij q)
  · have hAffInj : Function.Injective (stage3ArcAffine (D.discY k) false) := by
      intro x y h
      ext j
      fin_cases j
      · have h0 := congrArg (fun v : Euc 2 => v 0) h
        change x 0 / 4 = y 0 / 4 at h0
        change x 0 = y 0
        linarith
      · have h1 := congrArg (fun v : Euc 2 => v 1) h
        change D.discY k + x 1 = D.discY k + y 1 at h1
        change x 1 = y 1
        linarith
    exact ((D.discMap k).injective.comp hAffInj).comp (flipEuc2CLE b).injective

/-- Constant orientation sign factor for transporting a transverse intersection
sign from `Φ ∘ parabSheetF` (which agrees locally with `discCoreMap4D F_guide ∘ T_strip`)
to the actual disc core map `discCoreMap4D F_guide`. -/
theorem swarm_discStrip_constant_sign
    {b_disc : FramedDiskBoundary M K} (F_guide : CInfFramedDisc b_disc) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ (f_left g : Euc 2 → M) (u q : Euc 2),
        g =ᶠ[𝓝 q] (fun t => discCoreMap4D F_guide (D.discStripBase k (flipEuc2 b t))) →
        f_left u = g q →
        manifoldTransverseSign4D P.orient f_left g u q =
          ε * manifoldTransverseSign4D P.orient f_left (discCoreMap4D F_guide) u
            (D.discStripBase k (flipEuc2 b q)) := by
  let T : Euc 2 → Euc 2 := fun t => D.discStripBase k (flipEuc2 b t)
  obtain ⟨hTcd,hTbij,_⟩ := swarm_orientedDiscStripBase_regular_inj D k b
  obtain ⟨ε,hε,hεeq⟩ := stage3_const_sign_of_regular_plane_map T hTcd hTbij
  have hBsm : ContMDiff (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ (discCoreMap4D F_guide) :=
    F_guide.contMDiff_extMap.comp (euc2ProdToEuc4_contDiff_local.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  refine ⟨ε,hε,?_⟩
  intro f_left g u q hEv hHit
  have hHit' : f_left u = discCoreMap4D F_guide (T q) := hHit.trans hEv.eq_of_nhds
  have hBd : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D F_guide (T q)) ∘ discCoreMap4D F_guide) (T q) :=
    (contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp (T q)
          hBsm.contMDiffAt).differentiableAt (by simp)
  rw [p1a_transverseSign_congr_nhds P.orient EventuallyEq.rfl hEv]
  have hSwapL : manifoldTransverseSign4D P.orient f_left ((discCoreMap4D F_guide) ∘ T) u q =
      manifoldTransverseSign4D P.orient ((discCoreMap4D F_guide) ∘ T) f_left q u :=
    (manifoldTransverseSign4D_swap P.orient (β := (discCoreMap4D F_guide) ∘ T) hHit').symm
  have hSwapR : manifoldTransverseSign4D P.orient (discCoreMap4D F_guide) f_left (T q) u =
      manifoldTransverseSign4D P.orient f_left (discCoreMap4D F_guide) u (T q) :=
    manifoldTransverseSign4D_swap P.orient hHit'
  change manifoldTransverseSign4D P.orient f_left ((discCoreMap4D F_guide) ∘ T) u q = _
  rw [hSwapL, manifoldTransverseSign4D_comp_diffeo_left P.orient hBd (hTcd.differentiable (by simp) q)
    (det_ne_zero_of_bijective_euc2 (hTbij q)), hεeq q, hSwapR]

end LowerSetup

#print axioms swarm_wCore_boundary_in_guide
#print axioms exists_swarm_stationary_lower_setup
#print axioms swarm_orientedDiscStripBase_regular_inj
#print axioms swarm_discStrip_constant_sign
end Poincare4DModern.Core
