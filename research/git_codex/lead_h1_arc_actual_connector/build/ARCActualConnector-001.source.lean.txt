import ARCActualConnectorAvoid
import ARCActualConnectorParameter

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric Filter
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2.ARCTransport
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {X : Set (W U)} {A : ArcRequest X} {N : NeatFrontier U X}

theorem connector_for_prepared (C : TargetCollar N A) (D : Prepared N A C) :
    Nonempty (Connector D) := by
  let L := 3*C.ε
  have hL : 0 < L := by dsimp [L]; linarith [C.positive]
  obtain ⟨K⟩ := actual_connector_cutoff C D
  obtain ⟨v,V,hV,hIV,htube,hintersection⟩ := actual_connector_offset C D K
  obtain ⟨σ,hσ,hσV,hσid⟩ := smooth_clip_interval hL hV hIV
  let p := connectorPoint K.χ v
  let depth := connectorDepth L
  let f : Disk 1 → St A := fun x => C.chart.symm (p (σ (depth x)))
  have hdepth (x : Disk 1) (hx : x ∈ coreDom A.placement 1) : depth x ∈ Icc 0 L :=
    connectorDepth_mem_Icc A hL hx
  have hleft : left ∈ coreDom A.placement 1 :=
    single_mem_coreDom A (by norm_num [mem_Icc])
  have hright : right ∈ coreDom A.placement 1 := right_mem_seed_coreDom A
  have hdepthl : depth left = L := connectorDepth_left L
  have hdepthr : depth right = 0 := connectorDepth_right L
  have hψ : ContDiff ℝ ∞ (fun x => p (σ (depth x))) :=
    (connectorPoint_contDiff K.smooth v).comp (hσ.comp (connectorDepth_contDiff L))
  have hfs : ContMDiff 𝓘(ℝ,Disk 1) nativeModel ∞ (ambient f) := by
    intro x
    have hz := (htube _ (hσV (depth x))).1
    change ContMDiffAt 𝓘(ℝ,Disk 1) nativeModel ∞
      ((fun z => (C.chart.symm z).val) ∘ (fun y => p (σ (depth y)))) x
    exact (C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds hz)).comp x
      hψ.contMDiff.contMDiffAt
  have hclip (x : Disk 1) (hx : x ∈ coreDom A.placement 1) :
      (fun y => σ (depth y)) =ᶠ[𝓝 x] depth :=
    (hσid (depth x) (hdepth x hx)).comp_tendsto
      (connectorDepth_contDiff L).continuous.continuousAt
  have hf (x : Disk 1) (hx : x ∈ coreDom A.placement 1) :
      f x = C.chart.symm (p (depth x)) := by
    change C.chart.symm (p (σ (depth x))) = C.chart.symm (p (depth x))
    rw [show σ (depth x) = depth x from (hclip x hx).self_of_nhds]
  have hchart (s : ℝ) (hs : s ∈ Icc 0 L) : p s ∈ C.chart.target :=
    (htube s (hIV hs)).1
  have hχ0 : K.χ 0 = 0 := K.zero_off 0 (fun h => (not_lt_of_ge K.lo_pos.le) h.1)
  have hχL : K.χ L = 0 := K.zero_off L (fun h => (not_lt_of_ge K.hi_lt.le) h.2)
  have hstart : f left = D.seed.tip := by
    rw [hf left hleft,hdepthl]
    simpa only [p,connectorPoint,hχL,zero_smul,TargetCollar.axis,L] using D.tip.symm
  have hfinish : (f right).val = A.target := by
    rw [hf right hright,hdepthr]
    simpa only [p,connectorPoint,hχ0,zero_smul] using C.center
  have hstrict : StrictAntiOn (connectorHeight C ∘ p) (Icc 0 L) :=
    connector_height_strictAnti C K.smooth v
      (fun s hs => ⟨hchart s hs,(htube s (hIV hs)).2.2⟩)
  have hbase : (connectorHeight C ∘ p) 0 = N.c := by
    have h0 := C.level 0 ⟨le_rfl,by linarith [C.positive]⟩
    simpa only [comp_apply,p,connectorPoint,hχ0,zero_smul,connectorHeight,sub_zero]
      using h0
  have hder (x : Disk 1) (hx : x ∈ coreDom A.placement 1) :
      fderiv ℝ (N.ρ ∘ ambient f) x =
        (connectorSlope C K.χ v (depth x) * (-L/2)) • connectorCoord := by
    have h := connector_graph_height_hasDerivAt C K.smooth v (depth x) (hchart _ (hdepth x hx))
    have hc := h.comp_hasFDerivAt x (connectorDepth_hasFDerivAt L x)
    have he : (N.ρ ∘ ambient f) =ᶠ[𝓝 x] (connectorHeight C ∘ p) ∘ depth := by
      filter_upwards [hclip x hx] with y hy
      change connectorHeight C (p (σ (depth y))) = connectorHeight C (p (depth y))
      rw [show σ (depth y) = depth y from hy]
    exact he.fderiv_eq.trans (by simpa only [smul_smul] using hc.fderiv)
  have hcoef (x : Disk 1) (hx : x ∈ coreDom A.placement 1) :
      0 < connectorSlope C K.χ v (depth x) * (-L/2) :=
    mul_pos_of_neg_of_neg (htube _ (hIV (hdepth x hx))).2.2 (by linarith)
  let b := min 1 ((L-K.hi)/L)
  refine ⟨{
    core := f
    smooth := hfs
    injOn := ?_
    immersion := ?_
    start := hstart
    finish := hfinish
    outside := ?_
    support := ?_
    transverse := ?_
    intersection := ?_
    b := b
    d := L/2
    b_pos := lt_min zero_lt_one (div_pos (sub_pos.mpr K.hi_lt) hL)
    b_le := min_le_left _ _
    d_pos := half_pos hL
    straight := ?_ }⟩
  · intro x hx y hy hxy
    have h := congrArg C.chart hxy
    rw [hf x hx,hf y hy,C.chart.right_inv (hchart _ (hdepth x hx)),
      C.chart.right_inv (hchart _ (hdepth y hy))] at h
    exact connectorDepth_injective hL (congrArg Prod.snd h)
  · intro x hx a b' hab
    have hchain := mfderiv_comp (I := 𝓘(ℝ,Disk 1)) (I' := nativeModel) (I'' := 𝓘(ℝ))
      x (N.smooth.contMDiffAt.mdifferentiableAt (by simp))
        (hfs.contMDiffAt.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv,hder x hx] at hchain
    have h := congrArg (mfderiv nativeModel 𝓘(ℝ) N.ρ (ambient f x)) hab
    have ha := DFunLike.congr_fun hchain a
    have hb := DFunLike.congr_fun hchain b'
    change (connectorSlope C K.χ v (depth x) * (-L/2)) * connectorCoord a = _ at ha
    change (connectorSlope C K.χ v (depth x) * (-L/2)) * connectorCoord b' = _ at hb
    exact connectorCoord_injective
      (mul_left_cancel₀ (ne_of_gt (hcoef x hx)) (ha.trans (h.trans hb.symm)))
  · intro x hx hne
    have hpos : 0 < depth x := lt_of_le_of_ne (hdepth x hx).1
      (fun he => hne (connectorDepth_injective hL (he.symm.trans hdepthr.symm)))
    have hv := hstrict (show 0 ∈ Icc 0 L from ⟨le_rfl,hL.le⟩) (hdepth x hx) hpos
    apply (positive_depth_iff_outside N (f x).val).mp
    rw [hf x hx]
    change 0 < N.c - (connectorHeight C ∘ p) (depth x)
    exact sub_pos.mpr (hbase ▸ hv)
  · rintro _ ⟨x,hx,rfl⟩
    change (f x).val ∈ A.support
    rw [hf x hx]
    exact (htube _ (hIV (hdepth x hx))).2.1
  · change 0 < fderiv ℝ (N.ρ ∘ ambient f) right right
    rw [hder right hright,smul_apply]
    change 0 < (connectorSlope C K.χ v (depth right) * (-L/2)) *
      connectorCoord (EuclideanSpace.single 0 1)
    simpa only [connectorCoord_single,mul_one] using hcoef right hright
  · apply Subset.antisymm
    · intro z hz
      apply hintersection ▸ (show z ∈ (D.seed.core '' coreDom A.placement 1) ∩
          ((fun s => C.chart.symm (p s)) '' Icc 0 L) from ?_)
      obtain ⟨hseed,⟨x,hx,hxz⟩⟩ := hz
      exact ⟨hseed,⟨depth x,hdepth x hx,(hf x hx).symm.trans hxz⟩⟩
    · intro z hz
      have he : z = D.seed.tip := hz
      subst z
      exact ⟨⟨right,hright,rfl⟩,⟨left,hleft,hstart⟩⟩
  · intro t ht
    have hb1 : b ≤ 1 := min_le_left _ _
    have ht' : t ∈ Icc (-1:ℝ) 1 := ⟨ht.1,by linarith [ht.2]⟩
    have hbd : b * L ≤ L-K.hi := (le_div_iff₀ hL).mp (min_le_right _ _)
    have hprod := mul_le_mul_of_nonneg_right (show t+1 ≤ b by linarith [ht.2]) hL.le
    have hwindow : K.hi ≤ L-L/2*(t+1) := by
      linarith [mul_nonneg (show 0 ≤ t+1 by linarith [ht.1]) hL.le]
    rw [hf _ (single_mem_coreDom A ht'),show depth (EuclideanSpace.single 0 t) =
      L-L/2*(t+1) from connectorDepth_straight L t]
    have hzero := K.zero_off _ (fun h => (not_lt_of_ge hwindow) h.2)
    simp only [p,connectorPoint,hzero,zero_smul,TargetCollar.axis,L]

theorem connectorTarget_holds : ConnectorTarget U := by
  intro X N A C D
  exact connector_for_prepared C D

theorem arcSiteLeaf_of_assembly (ha : AssemblyTarget U) : ArcSiteLeaf U :=
  arcSiteLeaf_of_connector_assembly connectorTarget_holds ha

end Poincare4D.H1.Handle.H1I2.ARCTransport
