import H2NSlabCollarR2
import H2NDisjointBands
import H2JFieldChart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! T4(b), short slabs (product germ, protected bands, and single ball-slab supply). -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace WithLp
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K ProperMorseHandleCharts B2S DifferentialGeometry.Topology NativeRelativeCriticalSwap
open Poincare4D.H2K.CoordinateFootprint
open CompactTriadInterface (Corner5 triadModel CollaredFace)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

local instance : IsManifold fiveModel ∞ (W U) := instIsManifoldFiveModel
local instance : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩

private theorem contMDiffAt_opens {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {V : Opens P} {f : M → V} {m : M} (hc : ContinuousAt f m)
    (hf : ContMDiffAt I 𝓘(ℝ,Euclidean4) ∞ (fun x => (f x).val) m) :
    ContMDiffAt I 𝓘(ℝ,Euclidean4) ∞ f m := by
  rw [contMDiffAt_iff_target]
  refine ⟨hc,?_⟩
  have h1 := ((contMDiffOn_chart (I := 𝓘(ℝ,Euclidean4)) (x := (f m).val)).contMDiffAt
    ((chartAt Euclidean4 (f m).val).open_source.mem_nhds (mem_chart_source _ _))).comp m hf
  exact h1

private theorem stripDepth_smooth (s : H1.Handle.Side) :
    ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ (stripDepth (U := U) s) := by
  cases s
  · exact contMDiff_const.mul level_smooth
  · exact contMDiff_const.mul (contMDiff_const.sub level_smooth)

private theorem endBases_isOpen (s : H1.Handle.Side) : IsOpen (endBases U s) := by
  cases s
  · exact IsOpenEmbedding.inl.isOpen_range
  · exact IsOpenEmbedding.inr.isOpen_range

/-- Smooth global vector field on `W U` agreeing with the exact vertical collar
velocity `-d * ∂/∂a` on a single coordinate-ball short slab `ballSlab O i B`. -/
theorem ballSlab_field_exists (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole)
    (B : H2L.CoordinateFootprint (P ⊕ U)) (hBside : B.carrier ⊆ endBases U (slabSide O i j)) :
    ∃ V : NativeField U,
      ContMDiff nativeModel nativeModel.tangent ∞ (fun x => (⟨x,V x⟩ : TangentBundle nativeModel (W U))) ∧
      (∀ x ∈ (ballSlab O i B).carrier, dfV fiveModel (slabHeight O i j) (toFiveField V) x = -1) ∧
      (∀ p ∈ B.carrier, ∀ a ∈ Icc collarZero (shortDepth O i), ∀ t₀ t₁ : ℝ, t₀ ≤ t₁ →
        Icc t₀ t₁ ⊆ Icc ((a : ℝ)/(shortDepth O i : ℝ) - 1) ((a : ℝ)/(shortDepth O i : ℝ)) →
        IsMIntegralCurveOn (I := fiveModel) (slabLine O i p a) (toFiveField V) (Icc t₀ t₁)) ∧
      (∀ x ∈ (ballSlab O i B).side \ ((ballSlab O i B).lower ∪ (ballSlab O i B).upper),
        ∃ c : ℝ → W U, ContMDiff 𝓘(ℝ) fiveModel ∞ c ∧ c 0 = x ∧
          (∃ ε : ℝ, 0 < ε ∧ ∀ t, |t| < ε → c t ∈ (ballSlab O i B).side) ∧
          mfderiv 𝓘(ℝ) fiveModel c 0 1 = toFiveField V x) := by
  classical
  let s := slabSide O i j
  let d := shortDepth O i
  have hd : 0 < (d : ℝ) := shortDepth_pos O i
  have hd2 : (d : ℝ) < 2 := mark_slab_depth_lt_two O i
  let e := chartAt Euclidean4 B.centre
  let lc := chartAt (EuclideanHalfSpace 1) (collarZero : WidthTwo)
  have hcz : ((collarZero : WidthTwo) : ℝ) < 2 := by change (0 : ℝ) < 2; norm_num
  have hlc_src : lc.source = {a : WidthTwo | (a : ℝ) < 2} := by
    ext a; simp [lc,Icc_chartedSpaceChartAt,IccLeftChart,hcz]
  have hlc_tgt : lc.target = {z : EuclideanHalfSpace 1 | z.val 0 < 2} := by
    ext z; simp [lc,Icc_chartedSpaceChartAt,IccLeftChart,hcz]
  have hlc_val : ∀ a : WidthTwo, (lc a).val 0 = (a : ℝ) := fun a => by
    simp [lc,Icc_chartedSpaceChartAt,IccLeftChart,hcz]
  let Φ : Euclidean4 × EuclideanHalfSpace 1 → W U :=
    fun z => (boundaryCollar U).map (e.symm z.1,lc.symm z.2)
  let toEnd : W U → P ⊕ U := fun x =>
    match s with
    | .bottom => Sum.inl x.val.1
    | .top => if h : x.val.1 ∈ (U : Set P) then Sum.inr ⟨x.val.1,h⟩ else Sum.inl x.val.1
  let stripHalf : W U → EuclideanHalfSpace 1 := fun x =>
    ⟨toLp 2 fun _ => max 0 (stripDepth s x),by simp⟩
  let Ψ : W U → Euclidean4 × EuclideanHalfSpace 1 := fun x => (e (toEnd x),stripHalf x)
  let VB : Set (P ⊕ U) := e.source ∩ endBases U s
  let UB : Set (W U) := (boundaryCollar U).map '' (VB ×ˢ lc.source)
  have hUB_open : IsOpen UB :=
    collar_open_image_shallow ((e.open_source.inter (endBases_isOpen s)).prod lc.open_source)
      fun q hq => by simpa [hlc_src] using hq.2
  have hS_sub : (ballSlab O i B).carrier ⊆ UB := by
    rintro _ ⟨⟨p,a⟩,⟨hp,ha⟩,rfl⟩
    exact ⟨(p,a),⟨⟨mark_footprint_source B hp,hBside hp⟩,
      by rw [hlc_src]; exact lt_of_le_of_lt (show (a : ℝ) ≤ (d : ℝ) from ha.2) hd2⟩,rfl⟩
  have htoEnd_eq : ∀ p ∈ endBases U s, ∀ a : WidthTwo, toEnd ((boundaryCollar U).map (p,a)) = p := by
    intro p hp a; cases hs : s with
    | bottom =>
      rw [hs] at hp; obtain ⟨q,rfl⟩ := hp; simp [toEnd,hs,boundaryCollar,bottomStrip]
    | top =>
      rw [hs] at hp; obtain ⟨q,rfl⟩ := hp; simp [toEnd,hs,boundaryCollar,topStrip]
  have hΨ_eq : ∀ p ∈ VB, ∀ a ∈ lc.source, Ψ ((boundaryCollar U).map (p,a)) = (e p,lc a) := by
    intro p hp a ha; apply Prod.ext
    · dsimp only [Ψ]; rw [htoEnd_eq p hp.2 a]
    · apply Subtype.ext; ext k; fin_cases k
      change max 0 (stripDepth s ((boundaryCollar U).map (p,a))) = (lc a).val 0
      rw [stripDepth_on hp.2,max_eq_right a.property.1,hlc_val]
  have hΦΨ : ∀ x ∈ UB, Φ (Ψ x) = x := by
    rintro _ ⟨⟨p,a⟩,⟨hp,ha⟩,rfl⟩
    rw [hΨ_eq p hp a ha]; dsimp only [Φ]; rw [e.left_inv hp.1,lc.left_inv ha]
  have hΦ_sm : ContMDiffOn nativeModel nativeModel ∞ Φ (e.target ×ˢ lc.target) :=
    (boundaryCollar_smooth U).comp_contMDiffOn
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ,Euclidean4)) (x := B.centre)).prodMap
        (contMDiffOn_chart_symm (I := 𝓡∂ 1) (x := (collarZero : WidthTwo))))
  have hΨ_sm : ContMDiffOn nativeModel nativeModel ∞ Ψ UB := by
    intro x hx; obtain ⟨⟨p,a⟩,⟨hp,ha⟩,rfl⟩ := hx
    have h1 : ContMDiffAt nativeModel 𝓘(ℝ,Euclidean4) ∞ (fun y => e (toEnd y)) ((boundaryCollar U).map (p,a)) := by
      have hto : ContMDiffAt nativeModel 𝓘(ℝ,Euclidean4) ∞ toEnd ((boundaryCollar U).map (p,a)) := by
        cases hs : slabSide O i j with
        | bottom =>
          have hteq : toEnd = fun y : W U => Sum.inl y.val.1 := by funext y; simp [toEnd,s,hs]
          rw [hteq]
          exact ContMDiff.inl.contMDiffAt.comp _
            (contMDiff_fst.comp (contMDiff_subtype_val (U := CappedBoundary.cappedOpen U))).contMDiffAt
        | top =>
          have hp2 : p ∈ endBases U .top := by simpa [s,hs] using hp.2
          obtain ⟨q,rfl⟩ := hp2
          have hcap : (boundaryCollar U).map (Sum.inr q,a) ∈ backedByCap U := q.property
          let toU : W U → U := fun y => if h : y.val.1 ∈ (U : Set P) then ⟨y.val.1,h⟩ else q
          have htoU_eq : ∀ y : W U, y ∈ backedByCap U → (toU y).val = y.val.1 := fun y hy => by
            have hy' : y.val.1 ∈ (U : Set P) := hy; dsimp only [toU]; rw [dite_eq_left hy']
          have htoU_cont : ContinuousAt toU ((boundaryCollar U).map (Sum.inr q,a)) :=
            IsInducing.subtypeVal.continuousAt_iff.2
              ((continuous_fst.comp continuous_subtype_val).continuousAt.congr
                (Filter.mem_of_superset ((backedByCap_open U).mem_nhds hcap) fun y hy => (htoU_eq y hy).symm))
          have htoU_sm : ContMDiffAt nativeModel 𝓘(ℝ,Euclidean4) ∞ toU ((boundaryCollar U).map (Sum.inr q,a)) :=
            contMDiffAt_opens htoU_cont ((contMDiff_fst.comp (contMDiff_subtype_val (U := CappedBoundary.cappedOpen U))).contMDiffAt.congr_of_eventuallyEq
              (Filter.mem_of_superset ((backedByCap_open U).mem_nhds hcap) fun y hy => htoU_eq y hy))
          exact (ContMDiff.inr.contMDiffAt.comp _ htoU_sm).congr_of_eventuallyEq
            (Filter.mem_of_superset ((backedByCap_open U).mem_nhds hcap) fun y hy => by
              have hy' : y.val.1 ∈ (U : Set P) := hy
              change toEnd y = Sum.inr (toU y); simp only [toEnd,s,hs,toU,dite_eq_left hy'])
      have hsrc : toEnd ((boundaryCollar U).map (p,a)) ∈ e.source := by rw [htoEnd_eq p hp.2 a]; exact hp.1
      exact ((contMDiffOn_chart (I := 𝓘(ℝ,Euclidean4)) (x := B.centre)).contMDiffAt
        (e.open_source.mem_nhds hsrc)).comp _ hto
    have h2 : ContMDiffAt nativeModel (𝓡∂ 1) ∞ stripHalf ((boundaryCollar U).map (p,a)) := by
      have hcont : ContinuousAt stripHalf ((boundaryCollar U).map (p,a)) := by
        refine Continuous.continuousAt ?_
        exact Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp
          (continuous_pi fun _ => continuous_const.max (stripDepth_smooth s).continuous)) _
      refine contMDiffAt_halfSpace1 hcont ?_
      exact ((stripDepth_smooth s) _).congr_of_eventuallyEq (Filter.mem_of_superset
        (hUB_open.mem_nhds ⟨(p,a),⟨hp,ha⟩,rfl⟩) fun y hy => by
          obtain ⟨⟨p',a'⟩,⟨hp',_⟩,rfl⟩ := hy
          change max 0 (stripDepth s ((boundaryCollar U).map (p',a'))) = _
          rw [stripDepth_on hp'.2,max_eq_right a'.property.1])
    exact (h1.prodMk h2).contMDiffWithinAt
  let v₀ : ShellE := (0,toLp 2 fun _ => -(d : ℝ))
  let Vloc : NativeField U := fun x => mfderiv nativeModel nativeModel Φ (Ψ x) v₀
  have hVloc_sm : ContMDiffOn nativeModel nativeModel.tangent ∞
      (fun x => (⟨x,Vloc x⟩ : TangentBundle nativeModel (W U))) UB := by
    let lift : Euclidean4 × EuclideanHalfSpace 1 →
        TangentBundle nativeModel (Euclidean4 × EuclideanHalfSpace 1) := fun z => ⟨z,v₀⟩
    have hlift : ContMDiff nativeModel nativeModel.tangent ∞ lift := by
      intro z₀
      rw [Bundle.contMDiffAt_totalSpace]
      refine ⟨contMDiffAt_id,(contMDiffAt_const (c := v₀)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)⟩
      have hsrc : z ∈ (chartAt (ModelProd Euclidean4 (EuclideanHalfSpace 1)) z₀).source := ⟨trivial,trivial⟩
      change ((tangentBundleCore nativeModel (Euclidean4 × EuclideanHalfSpace 1)).localTriv
        (achart (ModelProd Euclidean4 (EuclideanHalfSpace 1)) z₀) ⟨z,v₀⟩).2 = v₀
      rw [(tangentBundleCore nativeModel (Euclidean4 × EuclideanHalfSpace 1)).localTriv_apply]
      exact (tangentBundleCore nativeModel (Euclidean4 × EuclideanHalfSpace 1)).coordChange_self
        (achart (ModelProd Euclidean4 (EuclideanHalfSpace 1)) z₀) z hsrc v₀
    intro x hx
    obtain ⟨⟨p,a⟩,⟨hp,ha⟩,rfl⟩ := hx
    have hmem : Ψ ((boundaryCollar U).map (p,a)) ∈ e.target ×ˢ lc.target := by
      rw [hΨ_eq p hp a ha]; exact ⟨e.map_source hp.1,lc.map_source ha⟩
    have htm := (hΦ_sm.contMDiffAt ((e.open_target.prod lc.open_target).mem_nhds hmem)).contMDiffAt_tangentMap
      (X := (⟨Ψ ((boundaryCollar U).map (p,a)),v₀⟩ : TangentBundle nativeModel (Euclidean4 × EuclideanHalfSpace 1)))
      (m := ∞) (by simp)
    have hcomp := htm.comp ((boundaryCollar U).map (p,a))
      (hlift.contMDiffAt.comp ((boundaryCollar U).map (p,a))
        ((hΨ_sm _ ⟨(p,a),⟨hp,ha⟩,rfl⟩).contMDiffAt (hUB_open.mem_nhds ⟨(p,a),⟨hp,ha⟩,rfl⟩)))
    exact (hcomp.congr_of_eventuallyEq (Filter.mem_of_superset (hUB_open.mem_nhds ⟨(p,a),⟨hp,ha⟩,rfl⟩)
      fun y hy => congrArg (fun u : W U => (⟨u,Vloc y⟩ : TangentBundle nativeModel (W U))) (hΦΨ y hy).symm)).contMDiffWithinAt
  letI : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) := nativeModel.locallyCompactSpace
  letI : LocallyCompactSpace (W U) := ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  letI : SigmaCompactSpace (W U) := SigmaCompactSpace_iff_exists_compact_covering.mpr
    ⟨seed.original_exhaustion,seed.original_exhaustion.isCompact,seed.original_exhaustion.iUnion_eq'⟩
  obtain ⟨K₁,hK₁,hSK₁,hK₁U⟩ := exists_compact_between (ballSlab O i B).compact hUB_open hS_sub
  let T (x : W U) : Set (TangentSpace nativeModel x) := if x ∈ K₁ then {Vloc x} else univ
  obtain ⟨sec,hsec⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    (I := nativeModel) (n := (⊤ : ℕ∞)) (F_fiber := ShellE) (TangentSpace nativeModel) T
    (fun x => by by_cases hx : x ∈ K₁ <;> simp [T,hx,convex_singleton,convex_univ])
    (fun x => by
      by_cases hx : x ∈ K₁
      · refine ⟨UB,hUB_open.mem_nhds (hK₁U hx),Vloc,hVloc_sm,fun y _ => ?_⟩
        by_cases hy : y ∈ K₁ <;> simp [T,hy]
      · refine ⟨K₁ᶜ,hK₁.isClosed.isOpen_compl.mem_nhds hx,fun _ => 0,
          (0 : ContMDiffSection nativeModel ShellE ∞ (TangentSpace nativeModel)).contMDiff.contMDiffOn,fun y hy => ?_⟩
        simp [T,show y ∉ K₁ from hy])
  have hV_eq : ∀ x ∈ K₁, (sec x : TangentSpace nativeModel x) = Vloc x := fun x hx => by
    have h := hsec x; simpa [T,hx] using h
  refine ⟨fun x => sec x,sec.contMDiff,?_,?_,?_⟩
  · intro x hx
    obtain ⟨⟨p,a⟩,⟨hp,ha⟩,rfl⟩ := hx
    have hmem : (boundaryCollar U).map (p,a) ∈ (ballSlab O i B).carrier := ⟨(p,a),⟨hp,ha⟩,rfl⟩
    rw [dfV_toFiveField (slabHeight_smooth O i j) _ _,hV_eq _ (interior_subset (hSK₁ hmem))]
    have hpV : p ∈ VB := ⟨mark_footprint_source B hp,hBside hp⟩
    have haL : a ∈ lc.source := by rw [hlc_src]; exact lt_of_le_of_lt (show (a : ℝ) ≤ (d : ℝ) from ha.2) hd2
    have hz : (e p,lc a) ∈ e.target ×ˢ lc.target := ⟨e.map_source hpV.1,lc.map_source haL⟩
    have hΨx : Ψ ((boundaryCollar U).map (p,a)) = (e p,lc a) := hΨ_eq p hpV a haL
    dsimp only [Vloc]; rw [hΨx]
    have hcomp := mvfderiv_comp (I := nativeModel) (I' := nativeModel) (e p,lc a)
      ((slabHeight_smooth O i j _).mdifferentiableAt (by simp))
      ((hΦ_sm.contMDiffAt ((e.open_target.prod lc.open_target).mem_nhds hz)).mdifferentiableAt (by simp))
    have hΦeq : Φ (e p,lc a) = (boundaryCollar U).map (p,a) := by rw [← hΨx]; exact hΦΨ _ (hS_sub hmem)
    rw [hΦeq] at hcomp
    have h1 : mvfderiv nativeModel (slabHeight O i j) ((boundaryCollar U).map (p,a))
        (mfderiv nativeModel nativeModel Φ (e p,lc a) v₀) =
        mvfderiv nativeModel (slabHeight O i j ∘ Φ) (e p,lc a) v₀ := by
      exact (congrArg (fun L => L v₀) hcomp).symm
    rw [h1]
    have hlin : (slabHeight O i j ∘ Φ) =ᶠ[𝓝 (e p,lc a)]
        fun z : Euclidean4 × EuclideanHalfSpace 1 => (z.2.val 0) / (d : ℝ) := by
      have hopen : IsOpen ((e.target ∩ e.symm ⁻¹' endBases U s) ×ˢ lc.target) :=
        (e.continuousOn_symm.isOpen_inter_preimage e.open_target (endBases_isOpen s)).prod lc.open_target
      filter_upwards [hopen.mem_nhds ⟨⟨e.map_source hpV.1,by change e.symm (e p) ∈ endBases U s; rw [e.left_inv hpV.1]; exact hpV.2⟩,
        lc.map_source haL⟩] with z hz'
      change slabHeight O i j ((boundaryCollar U).map (e.symm z.1,lc.symm z.2)) = z.2.val 0 / (d : ℝ)
      rw [slabHeight,stripDepth_on hz'.1.2]
      have h2 := congrArg (fun w : EuclideanHalfSpace 1 => w.val 0) (lc.right_inv hz'.2)
      rw [hlc_val] at h2; rw [h2]
    let L1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := (1 / (d : ℝ)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
    have hL1 : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) (fun w : EuclideanHalfSpace 1 => (w.val 0) / (d : ℝ)) (lc a) L1 := by
      have hLeq : (fun w : EuclideanHalfSpace 1 => (w.val 0) / (d : ℝ)) = fun w => L1 ((𝓡∂ 1) w) :=
        funext fun w => by simp [L1,div_eq_inv_mul]
      rw [hLeq]
      refine ⟨(L1.continuous.comp (𝓡∂ 1).continuous).continuousAt,?_⟩
      exact L1.hasFDerivWithinAt.congr
        (fun w hw => congrArg L1 ((𝓡∂ 1).right_inv hw))
        (congrArg L1 ((𝓡∂ 1).right_inv (mem_range_self _)))
    have hL : HasMFDerivAt nativeModel 𝓘(ℝ)
        (fun z : Euclidean4 × EuclideanHalfSpace 1 => (z.2.val 0) / (d : ℝ)) (e p,lc a)
        (L1.comp (ContinuousLinearMap.snd ℝ Euclidean4 (EuclideanSpace ℝ (Fin 1)))) :=
      hL1.comp (e p,lc a) (hasMFDerivAt_snd (I := 𝓘(ℝ,Euclidean4)) (I' := 𝓡∂ 1) (e p,lc a))
    unfold mvfderiv; rw [hlin.mfderiv_eq,hL.mfderiv]
    change (1 / (d : ℝ)) * (-(d : ℝ)) = -1; field_simp [hd.ne']
  · intro p hp a ha t₀ t₁ ht₀₁ hI
    apply integralCurveOn_toFiveField
    intro t ht
    have ht_in : t ∈ Icc ((a : ℝ)/(d : ℝ) - 1) ((a : ℝ)/(d : ℝ)) := hI ht
    have h_rng : ∀ r ∈ Icc t₀ t₁, (a : ℝ) - (d : ℝ) * r ∈ Icc (0 : ℝ) (d : ℝ) := fun r hr => by
      have hri := hI hr
      have h1 := mul_le_mul_of_nonneg_right hri.1 hd.le
      have h2 := mul_le_mul_of_nonneg_right hri.2 hd.le
      rw [sub_mul,div_mul_cancel₀ _ hd.ne',one_mul] at h1
      rw [div_mul_cancel₀ _ hd.ne'] at h2
      exact ⟨by linarith,by linarith⟩
    let γ₂ : ℝ → EuclideanHalfSpace 1 := fun r => ⟨toLp 2 fun _ => max 0 ((a : ℝ) - (d : ℝ) * r),by simp⟩
    let γ₀ : ℝ → Euclidean4 × EuclideanHalfSpace 1 := fun r => (e p,γ₂ r)
    have hγ₀_eq : ∀ r ∈ Icc t₀ t₁, Φ (γ₀ r) = slabLine O i p a r := fun r hr => by
      have hrr := h_rng r hr
      have hlt2 : (a : ℝ) - (d : ℝ) * r < 2 := lt_of_le_of_lt hrr.2 hd2
      have hlc_eq : lc.symm (γ₀ r).2 = projIcc (0 : ℝ) 2 (by norm_num) ((a : ℝ) - (d : ℝ) * r) := by
        apply Subtype.ext
        have hmem : (γ₀ r).2 ∈ lc.target := by
          rw [hlc_tgt]; change max 0 ((a : ℝ) - (d : ℝ) * r) < 2; rw [max_eq_right hrr.1]; exact hlt2
        have h1 := congrArg (fun w : EuclideanHalfSpace 1 => w.val 0) (lc.right_inv hmem)
        rw [hlc_val] at h1
        have h2 := congrArg Subtype.val (projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 2) ⟨hrr.1,hlt2.le⟩)
        have h3 : ((γ₀ r).2.val 0 : ℝ) = (a : ℝ) - (d : ℝ) * r := by
          change max 0 ((a : ℝ) - (d : ℝ) * r) = _; exact max_eq_right hrr.1
        exact (h1.trans h3).trans h2.symm
      change (boundaryCollar U).map (e.symm (e p),lc.symm (γ₀ r).2) = _
      rw [e.left_inv (mark_footprint_source B hp),hlc_eq]; rfl
    have hγ₀_mem : γ₀ t ∈ e.target ×ˢ lc.target := by
      refine ⟨e.map_source (mark_footprint_source B hp),?_⟩
      rw [hlc_tgt]; change max 0 ((a : ℝ) - (d : ℝ) * t) < 2
      rw [max_eq_right (h_rng t ht).1]; exact lt_of_le_of_lt (h_rng t ht).2 hd2
    have hslab_mem : slabLine O i p a t ∈ (ballSlab O i B).carrier := by
      have hrr := h_rng t ht
      have h2 := congrArg Subtype.val (projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 2) ⟨hrr.1,(lt_of_le_of_lt hrr.2 hd2).le⟩)
      refine ⟨(p,projIcc 0 2 (by norm_num) ((a : ℝ) - (d : ℝ) * t)),⟨hp,⟨?_,?_⟩⟩,rfl⟩
      · change (0 : ℝ) ≤ _; rw [h2]; exact hrr.1
      · change _ ≤ (d : ℝ); rw [h2]; exact hrr.2
    have hΨt : Ψ (slabLine O i p a t) = γ₀ t := by
      have hrr := h_rng t ht
      have h2 := congrArg Subtype.val (projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 2) ⟨hrr.1,(lt_of_le_of_lt hrr.2 hd2).le⟩)
      have haL : projIcc 0 2 (by norm_num) ((a : ℝ) - (d : ℝ) * t) ∈ lc.source := by
        rw [hlc_src]; change (projIcc (0 : ℝ) 2 (by norm_num) ((a : ℝ) - (d : ℝ) * t) : ℝ) < 2
        rw [h2]; exact lt_of_le_of_lt hrr.2 hd2
      rw [slabLine,hΨ_eq p ⟨mark_footprint_source B hp,hBside hp⟩ _ haL]
      refine Prod.ext rfl (Subtype.ext ?_); ext k; fin_cases k
      change (lc (projIcc 0 2 (by norm_num) ((a : ℝ) - (d : ℝ) * t))).val 0 = max 0 ((a : ℝ) - (d : ℝ) * t)
      rw [hlc_val,h2,max_eq_right hrr.1]
    have hsec_eq : (sec (slabLine O i p a t) : TangentSpace nativeModel (slabLine O i p a t)) =
        mfderiv nativeModel nativeModel Φ (γ₀ t) v₀ := by
      rw [hV_eq _ (interior_subset (hSK₁ hslab_mem))]; dsimp only [Vloc]; rw [hΨt]
    have hγ₂_deriv : HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ 1) γ₂ (Icc t₀ t₁) t
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (toLp 2 fun _ : Fin 1 => -(d : ℝ))) := by
      refine ⟨(Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp
        (continuous_pi fun _ => continuous_const.max (continuous_const.sub (continuous_const.mul continuous_id)))) _).continuousWithinAt,?_⟩
      let aff : ℝ → EuclideanSpace ℝ (Fin 1) := fun r => (toLp 2 fun _ => (a : ℝ)) + r • (toLp 2 fun _ => -(d : ℝ))
      have haff : HasFDerivAt aff (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (toLp 2 fun _ => -(d : ℝ))) t :=
        ((hasFDerivAt_id t).smul_const (toLp 2 fun _ : Fin 1 => -(d : ℝ))).const_add (toLp 2 fun _ => (a : ℝ))
      exact haff.hasFDerivWithinAt.congr
        (fun r hr => by
          ext k; fin_cases k; change max 0 ((a : ℝ) - (d : ℝ) * r) = (a : ℝ) + r * -(d : ℝ)
          rw [max_eq_right (h_rng r hr.1).1]; ring)
        (by
          ext k; fin_cases k; change max 0 ((a : ℝ) - (d : ℝ) * t) = (a : ℝ) + t * -(d : ℝ)
          rw [max_eq_right (h_rng t ht).1]; ring)
    have hγ₀_deriv : HasMFDerivWithinAt 𝓘(ℝ) nativeModel γ₀ (Icc t₀ t₁) t
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v₀) := by
      have hp1 := (hasMFDerivWithinAt_const (I := 𝓘(ℝ)) (I' := 𝓘(ℝ,Euclidean4)) (c := e p) (x := t) (s := Icc t₀ t₁)).prodMk hγ₂_deriv
      refine HasMFDerivWithinAt.congr_mfderiv hp1 ?_
      apply ContinuousLinearMap.ext; intro r; let r' : ℝ := r; apply Prod.ext
      · change (0 : Euclidean4) = r' • (0 : Euclidean4); simp
      · change r' • (toLp 2 fun _ : Fin 1 => -(d : ℝ)) = r' • (toLp 2 fun _ : Fin 1 => -(d : ℝ)); rfl
    have hΦ_deriv := ((hΦ_sm.contMDiffAt ((e.open_target.prod lc.open_target).mem_nhds hγ₀_mem)).mdifferentiableAt (by simp)).hasMFDerivAt
    have hcomp := HasMFDerivAt.comp_hasMFDerivWithinAt t hΦ_deriv hγ₀_deriv
    have heq_t : Φ (γ₀ t) = slabLine O i p a t := hγ₀_eq t ht
    have hcomp1 : HasMFDerivWithinAt 𝓘(ℝ) nativeModel (Φ ∘ γ₀) (Icc t₀ t₁) t
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (sec (slabLine O i p a t))) :=
      HasMFDerivWithinAt.congr_mfderiv hcomp (by
        apply ContinuousLinearMap.ext; intro r; let r' : ℝ := r
        exact ((mfderiv nativeModel nativeModel Φ (γ₀ t)).map_smul r' (v₀ : TangentSpace nativeModel (γ₀ t))).trans
          (congrArg (r' • ·) hsec_eq.symm))
    refine ⟨hcomp1.1.congr (fun r hr => (hγ₀_eq r hr).symm) heq_t.symm,?_⟩
    have hf := hcomp1.2
    change HasFDerivWithinAt (extChartAt nativeModel (Φ (γ₀ t)) ∘ (Φ ∘ γ₀) ∘ (extChartAt 𝓘(ℝ) t).symm)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (sec (slabLine O i p a t))) _ _ at hf
    rw [heq_t] at hf
    exact hf.congr
      (fun r hr => by
        change extChartAt nativeModel (slabLine O i p a t) (slabLine O i p a r) =
          extChartAt nativeModel (slabLine O i p a t) (Φ (γ₀ r))
        rw [hγ₀_eq r hr.1])
      (by
        change extChartAt nativeModel (slabLine O i p a t) (slabLine O i p a t) =
          extChartAt nativeModel (slabLine O i p a t) (Φ (γ₀ t))
        rw [heq_t])
  · rintro x ⟨⟨⟨p,a⟩,⟨hpF,ha⟩,rfl⟩,hnu⟩
    have hp : p ∈ B.carrier := B.compact.isClosed.frontier_subset hpF
    have ha0 : 0 < (a : ℝ) := lt_of_le_of_ne ha.1 fun h0 =>
      hnu (Or.inl ⟨(p,collarZero),⟨hp,rfl⟩,by congr 2; exact Subtype.ext h0⟩)
    have had : (a : ℝ) < (d : ℝ) := lt_of_le_of_ne ha.2 fun h1 =>
      hnu (Or.inr ⟨(p,d),⟨hp,rfl⟩,by congr 2; exact Subtype.ext h1.symm⟩)
    let ε : ℝ := min ((a : ℝ) / (2 * Real.pi * (d : ℝ))) (((d : ℝ) - (a : ℝ)) / (2 * Real.pi * (d : ℝ)))
    have hπ : 0 < Real.pi := Real.pi_pos
    have hε : 0 < ε := lt_min (by positivity) (div_pos (sub_pos.2 had) (by positivity))
    let ρ : ℝ → ℝ := fun r => (a : ℝ) - (d : ℝ) * (ε * Real.arctan (r / ε))
    have hρ_in : ∀ r : ℝ, 0 < ρ r ∧ ρ r < (d : ℝ) := fun r => by
      have ha1 : |Real.arctan (r / ε)| < Real.pi / 2 :=
        abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan (r / ε),Real.arctan_lt_pi_div_two (r / ε)⟩
      have hε1 : (d : ℝ) * ε ≤ (a : ℝ) / (2 * Real.pi) := by
        have hm := min_le_left ((a : ℝ) / (2 * Real.pi * (d : ℝ))) (((d : ℝ) - (a : ℝ)) / (2 * Real.pi * (d : ℝ)))
        have h := mul_le_mul_of_nonneg_left hm hd.le
        rwa [show (d : ℝ) * ((a : ℝ) / (2 * Real.pi * (d : ℝ))) = (a : ℝ) / (2 * Real.pi) by field_simp] at h
      have hε2 : (d : ℝ) * ε ≤ ((d : ℝ) - (a : ℝ)) / (2 * Real.pi) := by
        have hm := min_le_right ((a : ℝ) / (2 * Real.pi * (d : ℝ))) (((d : ℝ) - (a : ℝ)) / (2 * Real.pi * (d : ℝ)))
        have h := mul_le_mul_of_nonneg_left hm hd.le
        rwa [show (d : ℝ) * (((d : ℝ) - (a : ℝ)) / (2 * Real.pi * (d : ℝ))) = ((d : ℝ) - (a : ℝ)) / (2 * Real.pi) by field_simp] at h
      have hbd : |(d : ℝ) * (ε * Real.arctan (r / ε))| < (Real.pi / 2) * ((d : ℝ) * ε) := by
        rw [← mul_assoc,abs_mul,abs_of_pos (mul_pos hd hε)]
        linarith [mul_lt_mul_of_pos_left ha1 (mul_pos hd hε)]
      have h1 : (Real.pi / 2) * ((d : ℝ) * ε) ≤ (a : ℝ) / 4 := by
        have h := mul_le_mul_of_nonneg_left hε1 (by positivity : (0 : ℝ) ≤ Real.pi / 2)
        rwa [show (Real.pi / 2) * ((a : ℝ) / (2 * Real.pi)) = (a : ℝ) / 4 by field_simp; ring] at h
      have h2 : (Real.pi / 2) * ((d : ℝ) * ε) ≤ ((d : ℝ) - (a : ℝ)) / 4 := by
        have h := mul_le_mul_of_nonneg_left hε2 (by positivity : (0 : ℝ) ≤ Real.pi / 2)
        rwa [show (Real.pi / 2) * (((d : ℝ) - (a : ℝ)) / (2 * Real.pi)) = ((d : ℝ) - (a : ℝ)) / 4 by field_simp; ring] at h
      rw [abs_lt] at hbd; exact ⟨by dsimp [ρ]; linarith,by dsimp [ρ]; linarith⟩
    let γ₂ : ℝ → EuclideanHalfSpace 1 := fun r => ⟨toLp 2 fun _ => ρ r,by simp [(hρ_in r).1.le]⟩
    let γ : ℝ → Euclidean4 × EuclideanHalfSpace 1 := fun r => (e p,γ₂ r)
    let c : ℝ → W U := fun r => Φ (γ r)
    have hρ_sm : ContDiff ℝ ∞ ρ :=
      contDiff_const.sub (contDiff_const.mul (contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_id.div_const ε))))
    have hγ_sm : ContMDiff 𝓘(ℝ) nativeModel ∞ γ := by
      intro r
      refine contMDiffAt_const.prodMk (contMDiffAt_halfSpace1 ?_ hρ_sm.contMDiff.contMDiffAt)
      exact (Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp
        (continuous_pi fun _ => hρ_sm.continuous)) _).continuousAt
    have hγ_mem : ∀ r, γ r ∈ e.target ×ˢ lc.target := fun r =>
      ⟨e.map_source (mark_footprint_source B hp),by rw [hlc_tgt]; exact lt_trans (hρ_in r).2 hd2⟩
    have hc_nat : ContMDiff 𝓘(ℝ) nativeModel ∞ c := fun r =>
      (hΦ_sm.contMDiffAt ((e.open_target.prod lc.open_target).mem_nhds (hγ_mem r))).comp r (hγ_sm r)
    have hρ0 : ρ 0 = (a : ℝ) := by simp [ρ]
    have hγ0 : γ 0 = (e p,lc a) := by
      refine Prod.ext rfl (Subtype.ext ?_); ext k; fin_cases k; simp [γ,γ₂,hρ0,hlc_val]
    have hc0 : c 0 = (boundaryCollar U).map (p,a) := by
      dsimp only [c]; rw [hγ0]; dsimp only [Φ]
      rw [e.left_inv (mark_footprint_source B hp),lc.left_inv (by rw [hlc_src]; exact lt_trans had hd2)]
    refine ⟨c,contMDiff_native_to_five hc_nat,hc0,⟨1,zero_lt_one,fun r _ => ?_⟩,?_⟩
    · have hlc_r : lc.symm (γ r).2 ∈ Icc collarZero d := by
        have h1 := congrArg (fun w : EuclideanHalfSpace 1 => w.val 0) (lc.right_inv (hγ_mem r).2)
        rw [hlc_val] at h1
        exact ⟨by change (0 : ℝ) ≤ _; rw [h1]; exact (hρ_in r).1.le,
          by change _ ≤ (d : ℝ); rw [h1]; exact (hρ_in r).2.le⟩
      exact ⟨(p,lc.symm (γ r).2),⟨hpF,hlc_r⟩,by dsimp only [c,Φ]; rw [e.left_inv (mark_footprint_source B hp)]⟩
    · refine (mfderiv_toFiveField ((hc_nat 0).mdifferentiableAt (by simp)) ?_).trans (by rw [hc0])
      have hsec0 : (sec ((boundaryCollar U).map (p,a)) : TangentSpace nativeModel _) =
          mfderiv nativeModel nativeModel Φ (e p,lc a) v₀ := by
        rw [hV_eq _ (interior_subset (hSK₁ ⟨(p,a),⟨hp,ha⟩,rfl⟩))]
        dsimp only [Vloc]; rw [hΨ_eq p ⟨mark_footprint_source B hp,hBside hp⟩ a (by rw [hlc_src]; exact lt_trans had hd2)]
      rw [hc0,hsec0]
      have hρ_d : HasDerivAt ρ (-(d : ℝ)) 0 := by
        have h1 : HasDerivAt (fun r : ℝ => r / ε) (1 / ε) 0 := (hasDerivAt_id (0 : ℝ)).div_const ε
        have h2 : HasDerivAt (fun r : ℝ => Real.arctan (r / ε)) (1 / ε) 0 := by
          have h := (Real.hasDerivAt_arctan (0 / ε)).comp (0 : ℝ) h1
          have hval : 1 / (1 + (0 / ε) ^ 2) * (1 / ε) = 1 / ε := by simp
          rw [hval] at h; exact h
        have h3 := (h2.const_mul ε).const_mul (d : ℝ) |>.const_sub (a : ℝ)
        have h4 : -((d : ℝ) * (ε * (1 / ε))) = -(d : ℝ) := by field_simp [hε.ne']
        rwa [h4] at h3
      have hγ₂_d : HasMFDerivAt 𝓘(ℝ) (𝓡∂ 1) γ₂ 0
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (toLp 2 fun _ : Fin 1 => -(d : ℝ))) := by
        refine ⟨(Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp
          (continuous_pi fun _ => hρ_sm.continuous)) _).continuousAt,?_⟩
        let L1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (toLp 2 fun _ => (1 : ℝ))
        have hcomp := (L1.hasFDerivAt.comp (0 : ℝ) hρ_d.hasFDerivAt).hasFDerivWithinAt (s := range 𝓘(ℝ))
        have hLeq : L1.comp (ContinuousLinearMap.toSpanSingleton ℝ (-(d : ℝ))) =
            ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (toLp 2 fun _ : Fin 1 => -(d : ℝ)) := by
          apply ContinuousLinearMap.ext; intro r; ext k; fin_cases k; simp [L1]
        rw [hLeq] at hcomp
        exact hcomp.congr (fun r _ => by ext k; fin_cases k; simp [γ₂,L1]) (by ext k; fin_cases k; simp [γ₂,L1])
      have hγ_d : HasMFDerivAt 𝓘(ℝ) nativeModel γ 0 (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v₀) := by
        have hp1 := (hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := 𝓘(ℝ,Euclidean4)) (c := e p) (x := (0 : ℝ))).prodMk hγ₂_d
        refine HasMFDerivAt.congr_mfderiv hp1 ?_
        apply ContinuousLinearMap.ext; intro r; let r' : ℝ := r; apply Prod.ext
        · change (0 : Euclidean4) = r' • (0 : Euclidean4); simp
        · change r' • (toLp 2 fun _ : Fin 1 => -(d : ℝ)) = r' • (toLp 2 fun _ : Fin 1 => -(d : ℝ)); rfl
      have hcomp := mfderiv_comp (I := 𝓘(ℝ)) (I' := nativeModel) (I'' := nativeModel) 0
        ((hΦ_sm.contMDiffAt ((e.open_target.prod lc.open_target).mem_nhds (hγ_mem 0))).mdifferentiableAt (by simp))
        hγ_d.mdifferentiableAt
      change (mfderiv 𝓘(ℝ) nativeModel (Φ ∘ γ) 0) 1 = _
      rw [hcomp,hγ_d.mfderiv,hγ0]
      change mfderiv nativeModel nativeModel Φ (e p,lc a) ((1 : ℝ) • v₀) = _
      rw [one_smul]

end Poincare4D.H2N
