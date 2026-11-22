import I3ADoubleField
import DifferentialGeometry.Analysis.ODE.Flow.IntegralCurveTransport

/-!
# H1 Improvement 3 — Positive-Time Product Flow Strip (`I3AFlowStrip`)

Flows the compactly supported smooth product vector field `Y` from
`original_marked_product_extension` along `doubledRead E K` on boundaryless `P × ℝ`,
and proves that for a uniform positive width `w₀ > 0`, every `(z, t)` with `0 < t ≤ w₀`
maps strictly into `P × (0, 1)`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Filter Function Topology TopologicalSpace Bundle Metric
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I3A
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open DifferentialGeometry.Analysis.ODE
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic I3UpperSide I3AttachingCircle
open I3AttachingAnnulus I3RelativeNormal
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

def sideDepthProd (s : Side) (q : P × ℝ) : ℝ :=
  match s with
  | .bottom => q.2
  | .top => 1 - q.2

theorem sideDepthProd_smooth (s : Side) :
    ContMDiff productModel 𝓘(ℝ) ∞ (sideDepthProd (P := P) s) := by
  cases s with
  | bottom => exact contMDiff_snd
  | top => exact contMDiff_const.sub contMDiff_snd

theorem sideDepthProd_capInProduct (s : Side) (w : W U) :
    sideDepthProd s (capInProduct w) = sideDepth U s w := by
  cases s <;> rfl

theorem sideDepthProd_between_iff (s : Side) (q : P × ℝ) :
    (0 < sideDepthProd s q ∧ sideDepthProd s q < 1) ↔ (0 < q.2 ∧ q.2 < 1) := by
  cases s with
  | bottom => rfl
  | top =>
    change (0 < 1 - q.2 ∧ 1 - q.2 < 1) ↔ (0 < q.2 ∧ q.2 < 1)
    constructor <;> intro h <;> constructor <;> linarith

theorem sideDepthProd_deriv_capInProduct (s : Side) (w : W U) (v : NativeVector) :
    mfderiv productModel 𝓘(ℝ) (sideDepthProd (P := P) s) (capInProduct w)
        (mfderiv nativeModel productModel capInProduct w v) =
      mfderiv nativeModel 𝓘(ℝ) (sideDepth U s) w v := by
  have hc := mfderiv_comp w
    ((sideDepthProd_smooth (P := P) s).mdifferentiableAt (by simp) (x := capInProduct w))
    (capInProduct_smooth.mdifferentiableAt (by simp) (x := w))
  have heq : sideDepthProd (P := P) s ∘ capInProduct = sideDepth U s :=
    funext (sideDepthProd_capInProduct s)
  rw [heq] at hc
  exact (congrArg (fun L : NativeVector →L[ℝ] ℝ => L v) hc).symm

def sideDepthVel (s : Side) (Y : ∀ q : P × ℝ, TangentSpace productModel q) (q : P × ℝ) : ℝ :=
  mfderiv productModel 𝓘(ℝ) (sideDepthProd (P := P) s) q (Y q)

theorem sideDepthVel_continuous (s : Side) {Y : ∀ q : P × ℝ, TangentSpace productModel q}
    (hY : ContMDiff productModel productModel.tangent ∞
      (fun q => (⟨q, Y q⟩ : TangentBundle productModel (P × ℝ)))) :
    Continuous (sideDepthVel s Y) := by
  have ht : ContMDiff productModel (𝓘(ℝ)).tangent ∞
      (fun q => tangentMap productModel 𝓘(ℝ) (sideDepthProd (P := P) s) ⟨q, Y q⟩) :=
    ((sideDepthProd_smooth (P := P) s).contMDiff_tangentMap (m := ∞) (by simp)).comp hY
  have hs : ContMDiff productModel 𝓘(ℝ) ∞ (sideDepthVel s Y) :=
    (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ)).comp ht
  exact hs.continuous

theorem height_mem_Ioo_of_interiorStratum {w : W U} (hw : w ∈ interiorStratum U) :
    0 < haHeight U w ∧ haHeight U w < 1 := by
  have h0 : 0 ≤ haHeight U w := w.val.2.2.1
  have h1 : haHeight U w ≤ 1 := w.val.2.2.2
  have hne0 : haHeight U w ≠ 0 := by
    intro h
    have hb : w ∈ range (bottom (U : Set P)) := by rw [ha_range_bottom]; exact h
    exact hw (Or.inl hb)
  have hne1 : haHeight U w ≠ 1 := by
    intro h
    have ht : w ∈ range (top (U : Set P)) := by rw [ha_range_top]; exact h
    exact hw (Or.inr ht)
  exact ⟨lt_of_le_of_ne h0 hne0.symm, lt_of_le_of_ne h1 hne1⟩

variable {s : Side} {p q : W U} {R : OriginalRealization U} {m b : ℕ}
  {X : Set (W U)} {N : NeatFrontier U X} {L A : Path p q}
  {T : PreparedTipPair R m b N s L A} {D : EmbeddedLowerMiddle T}
  {E : FullLowerEmbedding D} {K : FullUpperEmbedding T}

theorem diskBoundaryRead_interior_of_not_side {z : Circle}
    (hz : diskBoundaryRead E K z ∉ sideSet U s) :
    diskBoundaryRead E K z ∈ interiorStratum U := by
  have hr : diskBoundaryRead E K z ∈ range E.improved.lower ∪ range K.upper := by
    rw [← diskBoundaryRead_range E K]; exact mem_range_self z
  rcases hr with ⟨t, ht⟩ | ⟨t, ht⟩
  · by_cases h0 : t = 0
    · subst t
      have hp : p ∈ sideSet U s := K.upper.source ▸ (K.upper_side_band 0).1
      rw [E.improved.lower.source] at ht
      exact absurd (ht ▸ hp) hz
    · by_cases h1 : t = 1
      · subst t
        have hq : q ∈ sideSet U s := K.upper.target ▸ (K.upper_side_band 1).1
        rw [E.improved.lower.target] at ht
        exact absurd (ht ▸ hq) hz
      · exact ht ▸ E.improved.lower_nonendpoint_interior t h0 h1
  · exact absurd (ht ▸ (K.upper_side_band t).1) hz

/-- A global smooth product flow extending `doubledRead E K` with positive-time interior
width `w₀ > 0`. -/
structure ProductFlowStrip (S : OriginalMarkedNormalField E K) where
  Y : ∀ y : P × ℝ, TangentSpace productModel y
  Y_smooth : ContMDiff productModel productModel.tangent ∞
    (fun y => (⟨y, Y y⟩ : TangentBundle productModel (P × ℝ)))
  Y_compact : IsCompact (tsupport Y)
  Y_on_circle : ∀ z : Circle, Y (doubledRead E K z) =
    mfderiv nativeModel productModel capInProduct (diskBoundaryRead E K z) (S.field z).2
  hcomp : ∀ x : P × ℝ, ∃ γ, γ 0 = x ∧ IsMIntegralCurve γ Y
  w₀ : ℝ
  w₀_pos : 0 < w₀
  flow_interior : ∀ z : Circle, ∀ t ∈ Ioc 0 w₀,
    0 < (curveAt Y hcomp (doubledRead E K z) t).2 ∧
    (curveAt Y hcomp (doubledRead E K z) t).2 < 1

def ProductFlowStrip.flow {S : OriginalMarkedNormalField E K}
    (F : ProductFlowStrip S) (u : Circle × ℝ) : P × ℝ :=
  curveAt F.Y F.hcomp (doubledRead E K u.1) u.2

theorem ProductFlowStrip.flow_smooth {S : OriginalMarkedNormalField E K}
    (F : ProductFlowStrip S) : ContMDiff radialModel productModel ∞ F.flow := by
  have hf := contMDiff_curveAt F.Y F.Y_smooth F.hcomp
  have hg : ContMDiff radialModel (𝓘(ℝ).prod productModel) ∞
      (fun u : Circle × ℝ => (u.2, doubledRead E K u.1)) :=
    contMDiff_snd.prodMk ((capInProduct_smooth.comp (diskBoundaryRead_smooth E K)).comp contMDiff_fst)
  exact hf.comp hg

theorem ProductFlowStrip.flow_zero {S : OriginalMarkedNormalField E K}
    (F : ProductFlowStrip S) (z : Circle) :
    F.flow (z, 0) = capInProduct (diskBoundaryRead E K z) :=
  curveAt_zero F.Y F.hcomp (doubledRead E K z)

theorem hasDerivAt_sideDepthProd_integralCurve (s : Side)
    {Y : ∀ q : P × ℝ, TangentSpace productModel q}
    {γ : ℝ → P × ℝ} (hγ : IsMIntegralCurve γ Y) (t : ℝ) :
    HasDerivAt (fun τ => sideDepthProd s (γ τ)) (sideDepthVel s Y (γ t)) t := by
  have hf : MDifferentiableAt productModel 𝓘(ℝ) (sideDepthProd (P := P) s) (γ t) :=
    (sideDepthProd_smooth (P := P) s).mdifferentiableAt (by simp)
  have h := hasMFDerivAt_iff_hasFDerivAt.mp (hf.hasMFDerivAt.comp t (hγ t))
  rw [hasDerivAt_iff_hasFDerivAt]
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro r
  change ℝ at r
  change mfderiv productModel 𝓘(ℝ) (sideDepthProd (P := P) s) (γ t) ((r : ℝ) • Y (γ t)) =
    r • sideDepthVel s Y (γ t)
  rw [map_smul]; rfl

theorem ProductFlowStrip.hasDerivAt_sideDepth {S : OriginalMarkedNormalField E K}
    (F : ProductFlowStrip S) (z : Circle) (t : ℝ) :
    HasDerivAt (fun τ => sideDepthProd s (F.flow (z, τ)))
      (sideDepthVel s F.Y (F.flow (z, t))) t :=
  hasDerivAt_sideDepthProd_integralCurve s
    (curveAt_integralCurve F.Y F.hcomp (doubledRead E K z)) t

theorem exists_productFlowStrip (S : OriginalMarkedNormalField E K) :
    Nonempty (ProductFlowStrip S) := by
  obtain ⟨Y, hY, hSupp, hEq⟩ := original_marked_product_extension S
  have hcomp := exists_globalIntegralCurve_of_compactSupport Y hY hSupp
  let flow : Circle × ℝ → P × ℝ := fun u => curveAt Y hcomp (doubledRead E K u.1) u.2
  have hflow_sm : ContMDiff radialModel productModel ∞ flow :=
    (contMDiff_curveAt Y hY hcomp).comp
      (contMDiff_snd.prodMk ((capInProduct_smooth.comp (diskBoundaryRead_smooth E K)).comp contMDiff_fst))
  have hflow_cont : Continuous flow := hflow_sm.continuous
  have hg_cont : Continuous (fun u : Circle × ℝ => sideDepthProd s (flow u)) :=
    (sideDepthProd_smooth (P := P) s).continuous.comp hflow_cont
  have hvel_cont : Continuous (fun u : Circle × ℝ => sideDepthVel s Y (flow u)) :=
    (sideDepthVel_continuous s hY).comp hflow_cont
  have hlocal (z : Circle) : ∃ V : Set Circle, IsOpen V ∧ z ∈ V ∧
      ∃ δ > 0, ∀ z' ∈ V, ∀ t ∈ Ioc 0 δ, 0 < (flow (z', t)).2 ∧ (flow (z', t)).2 < 1 := by
    by_cases hs : diskBoundaryRead E K z ∈ sideSet U s
    · have hg0 : sideDepthProd s (flow (z, 0)) = 0 := by
        change sideDepthProd s (curveAt Y hcomp (doubledRead E K z) 0) = 0
        rw [curveAt_zero, doubledRead, Function.comp_apply, sideDepthProd_capInProduct,
          (sideDepth_zero_iff s _).mpr hs]
      have hvel0 : sideDepthVel s Y (flow (z, 0)) = 1 := by
        change mfderiv productModel 𝓘(ℝ) (sideDepthProd (P := P) s)
          (curveAt Y hcomp (doubledRead E K z) 0)
          (Y (curveAt Y hcomp (doubledRead E K z) 0)) = 1
        rw [curveAt_zero, hEq z]
        exact (sideDepthProd_deriv_capInProduct (P := P) (U := U) s
          (diskBoundaryRead E K z) (S.field z).2).trans (S.inward z hs)
      have hopen : IsOpen {u : Circle × ℝ | sideDepthProd s (flow u) < 1 ∧ 0 < sideDepthVel s Y (flow u)} :=
        (isOpen_lt hg_cont continuous_const).inter (isOpen_lt continuous_const hvel_cont)
      have hmem : (z, (0 : ℝ)) ∈ {u : Circle × ℝ | sideDepthProd s (flow u) < 1 ∧ 0 < sideDepthVel s Y (flow u)} :=
        ⟨by linarith, by linarith⟩
      obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.mp (hopen.mem_nhds hmem)
      obtain ⟨V₀, hV₀sub, hV₀open, hzV₀⟩ := _root_.mem_nhds_iff.mp hV
      obtain ⟨δ, hδpos, hδsub⟩ := Metric.mem_nhds_iff.mp hW
      refine ⟨V₀, hV₀open, hzV₀, δ / 2, half_pos hδpos, ?_⟩
      intro z' hz' t ht
      rw [← sideDepthProd_between_iff s]
      have hsub_t : ∀ τ ∈ Icc (0 : ℝ) (δ / 2), (z', τ) ∈ V ×ˢ W := fun τ hτ =>
        ⟨hV₀sub hz', hδsub (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]
          linarith [hτ.2])⟩
      have hmono : StrictMonoOn (fun τ => sideDepthProd s (flow (z', τ))) (Icc 0 (δ / 2)) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc 0 (δ / 2))
        · exact (hg_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
        · intro τ hτ
          have hd := hasDerivAt_sideDepthProd_integralCurve s
            (curveAt_integralCurve Y hcomp (doubledRead E K z')) τ
          rw [hd.deriv]
          exact (hVW (hsub_t τ (interior_subset hτ))).2
      have hnonneg : 0 ≤ sideDepthProd s (flow (z', 0)) := by
        change 0 ≤ sideDepthProd s (curveAt Y hcomp (doubledRead E K z') 0)
        rw [curveAt_zero, doubledRead, Function.comp_apply, sideDepthProd_capInProduct]
        exact sideDepth_nonneg s _
      exact ⟨hnonneg.trans_lt (hmono ⟨le_rfl, (half_pos hδpos).le⟩ ⟨ht.1.le, ht.2⟩ ht.1),
        (hVW (hsub_t t ⟨ht.1.le, ht.2⟩)).1⟩
    · have hint := height_mem_Ioo_of_interiorStratum (diskBoundaryRead_interior_of_not_side (E := E) (K := K) hs)
      have h0 : 0 < (flow (z, 0)).2 ∧ (flow (z, 0)).2 < 1 := by
        change 0 < (curveAt Y hcomp (doubledRead E K z) 0).2 ∧
          (curveAt Y hcomp (doubledRead E K z) 0).2 < 1
        rw [curveAt_zero]; exact hint
      have hopen : IsOpen {u : Circle × ℝ | 0 < (flow u).2 ∧ (flow u).2 < 1} :=
        (isOpen_lt continuous_const (continuous_snd.comp hflow_cont)).inter
          (isOpen_lt (continuous_snd.comp hflow_cont) continuous_const)
      obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.mp (hopen.mem_nhds h0)
      obtain ⟨V₀, hV₀sub, hV₀open, hzV₀⟩ := _root_.mem_nhds_iff.mp hV
      obtain ⟨δ, hδpos, hδsub⟩ := Metric.mem_nhds_iff.mp hW
      refine ⟨V₀, hV₀open, hzV₀, δ / 2, half_pos hδpos, ?_⟩
      intro z' hz' t ht
      exact hVW ⟨hV₀sub hz', hδsub (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1.le]
        linarith [ht.2])⟩
  choose V hVopen hzV δ hδpos hVflow using hlocal
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover V hVopen
    (fun z _ => mem_iUnion.mpr ⟨z, hzV z⟩)
  have hJne : J.Nonempty := by
    obtain ⟨j, hj, _⟩ := mem_iUnion₂.mp (hJ (mem_univ (1 : Circle)))
    exact ⟨j, hj⟩
  let w₀ : ℝ := J.inf' hJne δ
  have hw₀ : 0 < w₀ := (Finset.lt_inf'_iff hJne).mpr (fun j _ => hδpos j)
  refine ⟨⟨Y, hY, hSupp, hEq, hcomp, w₀, hw₀, ?_⟩⟩
  intro z t ht
  obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.mp (hJ (mem_univ z))
  exact hVflow j z hzj t ⟨ht.1, ht.2.trans (Finset.inf'_le δ hj)⟩

end Poincare4D.H1.Handle.I3A
