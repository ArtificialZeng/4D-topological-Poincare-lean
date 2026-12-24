import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04E6_GPFamily4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 04E7 — the actual Whitney discs satisfy the general-position bundle (except `dp_avoid`)

For the general-position A4 family `F : SwarmW04EGPFamily A` (Module 04E6) and a Whitney pair `k`:

- `SwarmW04EGPFamily.exists_discGP`: Module 04D's reparametrisation `x ↦ W.wCore (L (κ x))` of the
  inner Whitney disc, now with the level `κ` avoiding the hits with the `F'` AND `G'` cores. Re-typed
  to the Casson obstacle `K`, it is a disc `D₀` on `b₀` with the same map as a framed boundary `b_W`
  of the exact type `FramedDiskBoundary M (stage3WhitneyObstacle P A.F)`. EVERY field of Module
  04E5's `SwarmW04EDiscGP A D₀` holds, except `dp_avoid`, which follows from the explicit hypothesis
  `SwarmW04EDPAvoidAt F k`: the double points of the inner Whitney disc miss the `F'`/`G'` cores.
  Transversality is transported through `x ↦ lensInnerMap ε (κ x)` with
  `manifoldTransverseSign4D_comp_diffeo_left`.
- **`SwarmW04EGPFamily.exists_whitney`**: under `SwarmW04EDPAvoidAt F k`, the exact `whitney k`
  disc: `W : CInfFramedDisc b_W` with bijective chart derivative and finitely many interior double
  points. On the boundary circle its core is `x ↦ W.wCore (L (κ x))`. Its thickening lies in A4's
  Whitney carrier plus finitely many Casson thickenings that meet the carrier.

All results are unconditional (`[propext, Classical.choice, Quot.sound]`); `SwarmW04EDPAvoidAt` is a
hypothesis, NOT proved here (see the report).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Transport

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- The reparametrisation `v ↦ lensInnerMap ε (κ v)` is differentiable with bijective derivative
where `‖κ v‖ < 1`. -/
lemma swarmW04E_lensScale_bij {ε κ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hκ : κ ≠ 0) {u : Euc 2}
    (hu : ‖κ • u‖ < 1) :
    DifferentiableAt ℝ (fun v : Euc 2 => lensInnerMap ε (κ • v)) u ∧
      Function.Bijective (fderiv ℝ (fun v : Euc 2 => lensInnerMap ε (κ • v)) u) := by
  obtain ⟨hw0, hp0, -⟩ := swarmW04D_lens_dom hε0 hε1 hu.le
  have hSo : IsOpen {v : Euc 2 | v 0 ^ 2 < 1 + ε ^ 2} :=
    isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2) continuous_const
  have hLd : HasFDerivAt (lensInnerMap ε) (fderiv ℝ (lensInnerMap ε) (κ • u))
      ((fun v : Euc 2 => κ • v) u) :=
    (((lensInnerMap_contDiffOn hε0).contDiffAt (hSo.mem_nhds hw0)).differentiableAt
      (by simp)).hasFDerivAt
  have hc : HasFDerivAt (fun v : Euc 2 => κ • v) (κ • ContinuousLinearMap.id ℝ (Euc 2)) u :=
    (hasFDerivAt_id u).const_smul κ
  have hcomp : HasFDerivAt (fun v : Euc 2 => lensInnerMap ε (κ • v))
      ((fderiv ℝ (lensInnerMap ε) (κ • u)).comp (κ • ContinuousLinearMap.id ℝ (Euc 2))) u :=
    hLd.comp u hc
  refine ⟨hcomp.differentiableAt, ?_⟩
  rw [hcomp.fderiv]
  have hb := lensInnerMap_bijective_fderiv hε0 hε1 hw0 hp0
  have happ : ∀ v : Euc 2, (κ • ContinuousLinearMap.id ℝ (Euc 2)) v = κ • v := fun _ => rfl
  have hg : Function.Bijective (κ • ContinuousLinearMap.id ℝ (Euc 2)) := by
    refine ⟨fun v₁ v₂ h => ?_, fun v => ⟨κ⁻¹ • v, ?_⟩⟩
    · rw [happ, happ] at h
      exact smul_right_injective (Euc 2) hκ h
    · rw [happ, smul_smul, mul_inv_cancel₀ hκ, one_smul]
  exact hb.comp hg

/-- The lens core of a framed Whitney disc is differentiable in charts on the lens thickening. -/
lemma swarmW04E_wCore_chart_diff {r : M → HalfLine} {δW : ControlRadius} {K_fill : Set M}
    {ρ_c : ℝ} {Φ_col : Euc4 → M} (W : FramedWhitneyDiscOnCollar4D r δW K_fill ρ_c Φ_col)
    {p : Euc 2} (hp : swarmW04LensLift p ∈ Metric.thickening W.r_W parabLens4D) :
    DifferentiableAt ℝ (chartAt Euc4 (W.wCore p) ∘ W.wCore) p := by
  have hU : IsOpen (swarmW04LensLift ⁻¹' Metric.thickening W.r_W parabLens4D) :=
    Metric.isOpen_thickening.preimage swarmW04_contDiff_lensLift.continuous
  have hsm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ W.wCore p :=
    (swarmW04_wCore_contMDiffOn W).contMDiffAt (hU.mem_nhds hp)
  let c := chartAt Euc4 (W.wCore p)
  have hc_max : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas _
  exact (contMDiffAt_iff_contDiffAt.mp
    (((contMDiffOn_of_mem_maximalAtlas hc_max).contMDiffAt
      (c.open_source.mem_nhds (mem_chart_source _ _))).comp p hsm)).differentiableAt (by simp)

/-- **Transversality transport.** If the lens core is transverse to `β` at `lensInnerMap ε (κ z)`,
then its reparametrisation `v ↦ W.wCore (lensInnerMap ε (κ v))` has nonzero sign against `β` at `z`. -/
lemma swarmW04E_tr_transport (orient : SmoothOrientation4D M) {r : M → HalfLine}
    {δW : ControlRadius} {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δW K_fill ρ_c Φ_col) {κ : ℝ} (hκ : κ ≠ 0)
    {β : Euc 2 → M} {z y : Euc 2} (hz : ‖κ • z‖ < 1)
    (hlens : swarmW04LensLift (lensInnerMap W.ε (κ • z)) ∈ Metric.thickening W.r_W parabLens4D)
    (hEq : W.wCore (lensInnerMap W.ε (κ • z)) = β y)
    (htr : IsManifoldTransverseAt 4 W.wCore β (lensInnerMap W.ε (κ • z)) y) :
    manifoldTransverseSign4D orient (fun v => W.wCore (lensInnerMap W.ε (κ • v))) β z y ≠ 0 := by
  have hε0 : 0 < W.ε := W.hε_pos
  have hε1 : W.ε < 1 := by linarith [swarmW04D_eps_lt W]
  obtain ⟨hd, hb⟩ := swarmW04E_lensScale_bij hε0 hε1 hκ hz
  have hfun : (fun v => W.wCore (lensInnerMap W.ε (κ • v))) =
      W.wCore ∘ (fun v : Euc 2 => lensInnerMap W.ε (κ • v)) := rfl
  rw [hfun, manifoldTransverseSign4D_comp_diffeo_left orient
    (h := fun v : Euc 2 => lensInnerMap W.ε (κ • v)) (x := z)
    (swarmW04E_wCore_chart_diff W hlens) hd (det_ne_zero_of_bijective_euc2 hb)]
  refine mul_ne_zero ?_ ((manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mpr htr)
  split_ifs <;> norm_num

end Transport

section Reparam

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- `SwarmW04EDiscGP` without its last field `dp_avoid`. -/
structure SwarmW04EDiscGP0 {δ_geom δ : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (A : Stage3CassonGeometricData P δ) {b₀ : FramedDiskBoundary M K} (D₀ : CInfFramedDisc b₀) :
    Prop where
  bij : SwarmW04EDiscBij D₀
  dp_fin : {zz : ClosedD2 × ClosedD2 | zz.1 ≠ zz.2 ∧ D₀.core zz.1 = D₀.core zz.2}.Finite
  dp_open : ∀ z₁ z₂ : ClosedD2, z₁ ≠ z₂ → D₀.core z₁ = D₀.core z₂ →
    (z₁ : Euc 2) ∈ OpenD2 ∧ (z₂ : Euc 2) ∈ OpenD2
  bdy_avoid : ∀ z : ClosedD2, D₀.core z ∉ ⋃ l, Set.range (P.boundary l).map
  b_avoid_F : ∀ (q : attachingRegion) (l : ι) (w : ClosedD2), b₀.map q ≠ (A.F l).core w
  b_avoid_G : ∀ (q : attachingRegion) (l : ι) (u : SphereS2), b₀.map q ≠ (A.G l).core u
  hitF_fin : {q : ClosedD2 × ι × ClosedD2 | D₀.core q.1 = (A.F q.2.1).core q.2.2}.Finite
  hitF_tr : ∀ (z : ClosedD2) (l : ι) (w : ClosedD2), D₀.core z = (A.F l).core w →
    manifoldTransverseSign4D P.orient (discCoreMap4D D₀) (discCoreMap4D (A.F l))
      (z : Euc 2) (w : Euc 2) ≠ 0
  hitG_fin : ∀ l : ι, {q : ClosedD2 × SphereS2 | D₀.core q.1 = (A.G l).core q.2}.Finite
  hitG_tr : ∀ (z : ClosedD2) (l : ι) (u : SphereS2), D₀.core z = (A.G l).core u →
    manifoldTransverseSign4D P.orient (discCoreMap4D D₀) (sphereLocalCoreMap4D (A.G l) u)
      (z : Euc 2) (sphereLocalCoord4D u) ≠ 0
  avoid_dp : ∀ (z : ClosedD2) (a b : SheetDom ι), a ≠ b →
    sheetCore A.F A.G a = sheetCore A.F A.G b → D₀.core z ≠ sheetCore A.F A.G a

theorem SwarmW04EDiscGP0.toGP {δ_geom δ : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {A : Stage3CassonGeometricData P δ} {b₀ : FramedDiskBoundary M K} {D₀ : CInfFramedDisc b₀}
    (h : SwarmW04EDiscGP0 A D₀)
    (hdp : ∀ z₁ z₂ : ClosedD2, z₁ ≠ z₂ → D₀.core z₁ = D₀.core z₂ →
      ∀ a : SheetDom ι, D₀.core z₁ ≠ sheetCore A.F A.G a) : SwarmW04EDiscGP A D₀ :=
  ⟨h.bij, h.dp_fin, h.dp_open, h.bdy_avoid, h.b_avoid_F, h.b_avoid_G, h.hitF_fin, h.hitF_tr,
    h.hitG_fin, h.hitG_tr, h.avoid_dp, hdp⟩

/-- **The residual hypothesis**: the double points of the inner Whitney disc of pair `k` miss every
`F'` and `G'` core. -/
def SwarmW04EDPAvoidAt {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (F : SwarmW04EGPFamily A) (k : F.D.κ) : Prop :=
  ∀ p ∈ swarmW04InnerDisc (F.W k).ε, ∀ q ∈ swarmW04InnerDisc (F.W k).ε, p ≠ q →
    (F.W k).wCore p = (F.W k).wCore q → ∀ a : SheetDom ι, (F.W k).wCore p ≠ sheetCore A.F A.G a

set_option maxHeartbeats 800000 in
/-- **The reparametrised Whitney disc and its general-position bundle.** -/
theorem SwarmW04EGPFamily.exists_discGP {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (F : SwarmW04EGPFamily A) (k : F.D.κ) {κ₁ κ₂ : ℝ} (h0 : 0 < κ₁) (h12 : κ₁ < κ₂)
    (h2 : κ₂ ≤ 1 - (F.W k).ε ^ 2 / 4) :
    ∃ κ ∈ Set.Ioo κ₁ κ₂, ∃ (b₀ : FramedDiskBoundary M K) (D₀ : CInfFramedDisc b₀)
      (b_W : FramedDiskBoundary M (stage3WhitneyObstacle P A.F)),
      (∀ p, b_W.map p = b₀.map p) ∧
      (∀ x : ClosedD2, D₀.core x = (F.W k).wCore (lensInnerMap (F.W k).ε (κ • (x : Euc 2)))) ∧
      Set.range D₀.framing ⊆ (F.W k).Ψ_W '' Metric.thickening (F.W k).r_W parabLens4D ∧
      HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range D₀.framing) ∧
      Disjoint (Set.range D₀.framing) (⋃ l, Set.range (P.boundary l).map) ∧
      SwarmW04EDiscGP0 A D₀ ∧
      (SwarmW04EDPAvoidAt F k → SwarmW04EDiscGP A D₀) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  set W := F.W k with hW_def
  set ε := W.ε with hε_def
  set L := lensInnerMap ε with hL_def
  have hε1 : ε < 1 := by linarith [swarmW04D_eps_lt W]
  have hε14 : ε < 1 / 4 := swarmW04D_eps_lt W
  have hεpos : 0 < ε := W.hε_pos
  have hκ₂1 : κ₂ < 1 := by
    have : 0 < ε ^ 2 / 4 := by positivity
    linarith
  set ZF : Set M := ⋃ i, Set.range (A.F i).core with hZF_def
  set ZG : Set M := ⋃ i, Set.range (A.G i).core with hZG_def
  have hZF : IsClosed ZF := swarmW04E_isClosed_coreUnion A
  have hZG : IsClosed ZG := by
    refine LocallyFinite.isClosed_iUnion (A.FG_lf.subset fun j => ?_) fun j =>
      (isCompact_range (A.G j).core.continuous).isClosed
    rintro _ ⟨y, rfl⟩
    exact Or.inr ((A.G j).range_core_subset ⟨y, rfl⟩)
  have hdcm : ∀ (i : ι) (y : ClosedD2), discCoreMap4D (A.F i) (y : Euc 2) = (A.F i).core y :=
    fun i y => (A.F i).extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hLinj : Set.InjOn L (Metric.closedBall (0 : Euc 2) 1) := by
    intro u hu v hv h
    have hdu := swarmW04D_lens_dom hεpos hε1 (mem_closedBall_zero_iff.mp hu)
    have hdv := swarmW04D_lens_dom hεpos hε1 (mem_closedBall_zero_iff.mp hv)
    exact lensInnerMap_injOn hεpos hε1 ⟨hdu.1, hdu.2.1⟩ ⟨hdv.1, hdv.2.1⟩ h
  have hinner : ∀ u : Euc 2, ‖u‖ ≤ κ₂ → L u ∈ swarmW04InnerDisc ε := fun u hu =>
    ⟨u, mem_closedBall_zero_iff.mpr (hu.trans h2), rfl⟩
  have hZfin : {u : Euc 2 | ‖u‖ ≤ κ₂ ∧ W.wCore (L u) ∈ ZF ∪ ZG}.Finite := by
    refine Set.Finite.of_finite_image (f := L)
      ((((F.inner_finite k).image Prod.fst).union ((F.G_finite k).image Prod.fst)).subset ?_) ?_
    · rintro _ ⟨u, ⟨hu, hZu⟩, rfl⟩
      rcases hZu with hZu | hZu
      · obtain ⟨i, y, hy⟩ := mem_iUnion.mp hZu
        exact Or.inl ⟨(L u, i, (y : Euc 2)), ⟨hinner u hu, y.2, by rw [hdcm, hy]⟩, rfl⟩
      · obtain ⟨i, y, hy⟩ := mem_iUnion.mp hZu
        exact Or.inr ⟨(L u, i, y), ⟨hinner u hu, hy.symm⟩, rfl⟩
    · exact hLinj.mono fun u hu => mem_closedBall_zero_iff.mpr (hu.1.trans (by linarith))
  obtain ⟨κ, hκI, b, D, hbZ, hcore, hrange, hsmall, hbij, hdp, hfin⟩ :=
    swarmW04D_exists_reparam W h0 h12 hκ₂1 (ZF ∪ ZG) (hZF.union hZG) hZfin
  have hκ0 : 0 < κ := lt_trans h0 hκI.1
  have hxκ : ∀ x : ClosedD2, ‖κ • (x : Euc 2)‖ ≤ κ₂ := fun x => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ0]
    have := norm_le_one_of_closedD2 x
    nlinarith [hκI.2]
  have hxκ1 : ∀ x : ClosedD2, ‖κ • (x : Euc 2)‖ < 1 := fun x => lt_of_le_of_lt (hxκ x) hκ₂1
  -- re-typing to the Casson obstacle `K`
  let b₀ : FramedDiskBoundary M K :=
    ⟨b.map, b.isEmbedding, b.disjoint_obstacle.mono_right Set.subset_union_left⟩
  have hD₀K : Disjoint (Set.range D.framing) K := D.disjoint_K.mono_right Set.subset_union_left
  let D₀ : CInfFramedDisc b₀ := swarmW04CReobstacle D b₀ (fun _ => rfl) hD₀K
  have hD₀core : ∀ x : ClosedD2, D₀.core x = D.core x := fun _ => rfl
  let b_W : FramedDiskBoundary M (stage3WhitneyObstacle P A.F) :=
    swarmW04DBoundaryUnion b (hbZ.mono_right Set.subset_union_left)
  have hD₀bd : Disjoint (Set.range D₀.framing) (⋃ l, Set.range (P.boundary l).map) :=
    D.disjoint_K.mono_right Set.subset_union_right
  -- the general-position bundle
  have hlens : ∀ x : ClosedD2, swarmW04LensLift (L (κ • (x : Euc 2))) ∈
      Metric.thickening W.r_W parabLens4D := fun x =>
    Metric.self_subset_thickening W.hrW_pos _ (swarmW04_inner_mem_lens hεpos hε14 (hinner _ (hxκ x)))
  have hbZ' : ∀ (q : attachingRegion), b₀.map q ∉ ZF ∪ ZG := fun q h =>
    Set.disjoint_left.mp hbZ ⟨q, rfl⟩ h
  have hopen : ∀ z : ClosedD2, D₀.core z ∈ ZF ∪ ZG → (z : Euc 2) ∈ OpenD2 := fun z hz =>
    swarmW04E_core_open_of_not_bdy D₀ fun ⟨q, hq⟩ => hbZ' q (hq ▸ hz)
  have hgerm : ∀ z : ClosedD2, (z : Euc 2) ∈ OpenD2 →
      discCoreMap4D D₀ =ᶠ[𝓝 (z : Euc 2)] (fun v => W.wCore (L (κ • v))) := by
    intro z hz
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with v hv
    rw [discCoreMap4D_eq_core D₀ ⟨v, Metric.ball_subset_closedBall hv⟩]
    exact hcore ⟨v, Metric.ball_subset_closedBall hv⟩
  have hfinmap : ∀ {Y : Type} (S : Set (Euc 2 × ι × Y)), S.Finite →
      {q : ClosedD2 × ι × Y | (L (κ • (q.1 : Euc 2)), q.2.1, q.2.2) ∈ S}.Finite := by
    intro Y S hS
    refine Set.Finite.of_finite_image (f := fun q : ClosedD2 × ι × Y =>
      (L (κ • (q.1 : Euc 2)), q.2.1, q.2.2)) (hS.subset ?_) ?_
    · rintro _ ⟨q, hq, rfl⟩; exact hq
    · intro q _ q' _ h
      simp only [Prod.mk.injEq] at h
      have hx : (κ • (q.1 : Euc 2)) = κ • (q'.1 : Euc 2) :=
        hLinj (mem_closedBall_zero_iff.mpr ((hxκ q.1).trans (by linarith)))
          (mem_closedBall_zero_iff.mpr ((hxκ q'.1).trans (by linarith))) h.1
      exact Prod.ext (Subtype.ext (smul_right_injective (Euc 2) hκ0.ne' hx))
        (Prod.ext h.2.1 h.2.2)
  have hGP0 : SwarmW04EDiscGP0 A D₀ := by
    refine
      { bij := hbij
        dp_fin := hfin
        dp_open := hdp
        bdy_avoid := fun z hz => Set.disjoint_left.mp D.disjoint_K
          (D.range_core_subset ⟨z, rfl⟩) (Or.inr hz)
        b_avoid_F := fun q l w h => hbZ' q (Or.inl (mem_iUnion.mpr ⟨l, w, h.symm⟩))
        b_avoid_G := fun q l u h => hbZ' q (Or.inr (mem_iUnion.mpr ⟨l, u, h.symm⟩))
        hitF_fin := ?_
        hitF_tr := ?_
        hitG_fin := ?_
        hitG_tr := ?_
        avoid_dp := fun z a b' hab hEq => by
          rw [hD₀core, hcore]
          exact F.avoid_dp k _ (hinner _ (hxκ z)) a b' hab hEq }
    · -- `hitF_fin`
      have hinjf : Function.Injective (fun q : ClosedD2 × ι × ClosedD2 =>
          ((q.1, q.2.1, (q.2.2 : Euc 2)) : ClosedD2 × ι × Euc 2)) := by
        intro q q' h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (Prod.ext h.2.1 (Subtype.ext h.2.2))
      refine ((hfinmap _ (F.inner_finite k)).preimage hinjf.injOn).subset fun q hq => ?_
      refine ⟨hinner _ (hxκ q.1), q.2.2.2, ?_⟩
      have hq' : D₀.core q.1 = (A.F q.2.1).core q.2.2 := hq
      rw [hD₀core, hcore] at hq'
      change W.wCore (L (κ • (q.1 : Euc 2))) = discCoreMap4D (A.F q.2.1) (q.2.2 : Euc 2)
      rw [hq', hdcm]
    · -- `hitF_tr`
      intro z l w hzw
      have hz : (z : Euc 2) ∈ OpenD2 := hopen z (Or.inl (mem_iUnion.mpr ⟨l, w, hzw.symm⟩))
      rw [swarmW04E_sign_congr_nhds P.orient (hgerm z hz)]
      have hEq : W.wCore (L (κ • (z : Euc 2))) = discCoreMap4D (A.F l) (w : Euc 2) := by
        rw [hdcm, ← hcore, ← hD₀core, hzw]
      exact swarmW04E_tr_transport P.orient W hκ0.ne' (hxκ1 z) (hlens z) hEq
        (F.inner_transverse k l _ (hinner _ (hxκ z)) _ w.2)
    · -- `hitG_fin`
      intro l
      refine ((hfinmap _ (F.G_finite k)).image fun q : ClosedD2 × ι × SphereS2 =>
        (q.1, q.2.2)).subset fun q hq => ?_
      refine ⟨(q.1, l, q.2), ⟨hinner _ (hxκ q.1), ?_⟩, rfl⟩
      have hq' : D₀.core q.1 = (A.G l).core q.2 := hq
      rw [hD₀core, hcore] at hq'
      exact hq'
    · -- `hitG_tr`
      intro z l u hzu
      have hz : (z : Euc 2) ∈ OpenD2 := hopen z (Or.inr (mem_iUnion.mpr ⟨l, u, hzu.symm⟩))
      rw [swarmW04E_sign_congr_nhds P.orient (hgerm z hz)]
      have hEq : W.wCore (L (κ • (z : Euc 2))) =
          sphereLocalCoreMap4D (A.G l) u (sphereLocalCoord4D u) := by
        rw [swarmW04E_sphereLocalCoreMap4D_coord, ← hcore, ← hD₀core, hzu]
      exact swarmW04E_tr_transport P.orient W hκ0.ne' (hxκ1 z) (hlens z) hEq
        (F.G_transverse k l u _ (hinner _ (hxκ z)) _
          (mem_closedBall_zero_iff.mpr (swarmW04E_sphereLocalCoord4D_norm_le u)))
  refine ⟨κ, hκI, b₀, D₀, b_W, fun _ => rfl, hcore, hrange,
    hasControlDiameter_mono_radius (swarmW04_discWhitneyRadius_le_piece η_fill) hsmall,
    hD₀bd, hGP0, fun hdpA => hGP0.toGP fun z₁ z₂ hne hEq a => ?_⟩
  rw [hD₀core, hcore]
  rw [hD₀core, hD₀core, hcore, hcore] at hEq
  refine hdpA _ (hinner _ (hxκ z₁)) _ (hinner _ (hxκ z₂)) (fun h => hne ?_) hEq a
  have hx : (κ • (z₁ : Euc 2)) = κ • (z₂ : Euc 2) :=
    hLinj (mem_closedBall_zero_iff.mpr ((hxκ z₁).trans (by linarith)))
      (mem_closedBall_zero_iff.mpr ((hxκ z₂).trans (by linarith))) h
  exact Subtype.ext (smul_right_injective (Euc 2) hκ0.ne' hx)

/-- **The exact `whitney k` disc from the residual hypothesis.** -/
theorem SwarmW04EGPFamily.exists_whitney {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (F : SwarmW04EGPFamily A) (k : F.D.κ) {κ₁ κ₂ : ℝ} (h0 : 0 < κ₁) (h12 : κ₁ < κ₂)
    (h2 : κ₂ ≤ 1 - (F.W k).ε ^ 2 / 4) (hdpA : SwarmW04EDPAvoidAt F k) :
    ∃ κ ∈ Set.Ioo κ₁ κ₂, ∃ (b_W : FramedDiskBoundary M (stage3WhitneyObstacle P A.F))
      (Wd : CInfFramedDisc b_W),
      SwarmW04EDiscBij Wd ∧
      (∀ z₁ z₂ : ClosedD2, z₁ ≠ z₂ → Wd.core z₁ = Wd.core z₂ →
        (z₁ : Euc 2) ∈ OpenD2 ∧ (z₂ : Euc 2) ∈ OpenD2) ∧
      {zz : ClosedD2 × ClosedD2 | zz.1 ≠ zz.2 ∧ Wd.core zz.1 = Wd.core zz.2}.Finite ∧
      (∀ x : ClosedD2, (x : Euc 2) ∈ BoundaryS1 →
        Wd.core x = (F.W k).wCore (lensInnerMap (F.W k).ε (κ • (x : Euc 2)))) ∧
      ∃ I : Set ι, I.Finite ∧
        (∀ l ∈ I, (Set.range (A.F l).framing ∩
          (F.W k).Ψ_W '' Metric.thickening (F.W k).r_W parabLens4D).Nonempty) ∧
        Set.range Wd.framing ⊆ (F.W k).Ψ_W '' Metric.thickening (F.W k).r_W parabLens4D ∪
          ⋃ l ∈ I, (Set.range (A.F l).framing ∪ Set.range (A.G l).framing) := by
  obtain ⟨κ, hκI, b₀, D₀, b_W, hmap, hcore, hrange, -, -, -, hGP⟩ := F.exists_discGP k h0 h12 h2
  obtain ⟨Wd, hb, hdo, hdf, I, hIfin, hImeet, hr⟩ :=
    swarmW04E_whitney_of_discGP A (hGP hdpA) b_W hmap
  refine ⟨κ, hκI, b_W, Wd, hb, hdo, hdf, fun x hx => ?_, I, hIfin,
    fun l hl => (hImeet l hl).mono (Set.inter_subset_inter_right _ hrange), ?_⟩
  · have h1 := Wd.agrees_boundary ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hx⟩
    have h2 := D₀.agrees_boundary ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hx⟩
    change Wd.core x = _
    rw [← hcore x]
    exact h1.trans ((hmap _).trans h2.symm)
  · intro v hv
    rcases hr hv with h | h
    · exact Or.inl (hrange h)
    · exact Or.inr h

end Reparam

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.swarmW04E_lensScale_bij
#print axioms Poincare4DModern.Core.swarmW04E_tr_transport
#print axioms Poincare4DModern.Core.SwarmW04EGPFamily.exists_discGP
#print axioms Poincare4DModern.Core.SwarmW04EGPFamily.exists_whitney
