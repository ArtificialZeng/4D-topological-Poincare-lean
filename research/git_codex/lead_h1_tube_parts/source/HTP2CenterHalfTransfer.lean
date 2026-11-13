import HTP2EndProduct
import HTP2CenterSplit
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap Classical
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Transfer an ordinary base normal chart times physical height to the frozen half chart. -/
theorem htp2_center_half_transfer {B : Type} [TopologicalSpace B] [ChartedSpace Euclidean4 B]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ B]
    {X : Set (W U)} {N : NeatFrontier U X} (S : HandleSiteR2 X N .attach)
    (s : Side) (hp : S.placement = .half s) (E : HTP2EndProduct B U s)
    (c : Disk S.k → B) (GB : Set B)
    (C : HTP2NormalCoordinates (Z:=Disk (4-S.k)) 𝓘(ℝ,Euclidean4) c GB)
    (hcore : ∀ x ∈ closedBall (0 : Disk S.k) 1, E.embed (c x,0) = S.core x)
    (G : Set (W U)) (hG : IsOpen G) (hSG : S.disk ⊆ G) : Nonempty (HACenterChart S G) := by
  let L := htp2_split S.k S.le_two
  let qb : MS S.k → Disk S.k × Disk (4-S.k) := fun y => (y.1,(L y.2).2)
  let t : MS S.k → ℝ := fun y => (L y.2).1
  have hqb : ContDiff ℝ ∞ qb := contDiff_fst.prodMk ((L.contDiff.comp contDiff_snd).snd)
  have ht : ContDiff ℝ ∞ t := (L.contDiff.comp contDiff_snd).fst
  have htf (y : MS S.k) : t y = fc y.2 := htp2_split_first _ _ _
  let chart : MS S.k → W U := fun y => E.embed (C.chart (qb y),t y)
  let inv : W U → MS S.k := fun w => ((C.inv (E.pi w)).1,L.symm (E.height w,(C.inv (E.pi w)).2))
  let B0 := qb ⁻¹' C.source
  have hB0 : IsOpen B0 := C.open_source.preimage hqb.continuous
  have hch : ContinuousOn chart B0 := E.embed_continuous.comp_continuousOn
    ((C.smooth.continuousOn.comp hqb.continuous.continuousOn (fun _ hx => hx)).prodMk ht.continuous.continuousOn)
  have hqb0 : qb 0 = (0,0) := by simp [qb]
  have ht0 : t 0 = 0 := by simp [t]
  have hzeroC : chart 0 = S.core 0 := by
    change E.embed (C.chart (qb 0),t 0) = S.core 0
    rw [hqb0,ht0,C.core 0 C.zero_mem]
    exact hcore 0 (by simp)
  let Q := (B0 ∩ chart ⁻¹' (G ∩ E.A)) ∩ {y | t y < 1/2 ∧ ‖y.1‖ < 1}
  have hQ : IsOpen Q :=
    (hch.isOpen_inter_preimage hB0 (hG.inter E.open_A)).inter
      ((isOpen_Iio.preimage ht.continuous).inter (isOpen_Iio.preimage continuous_fst.norm))
  have h0SG : S.core 0 ∈ G := hSG ⟨0,by rw [htp2_coreDom S]; simp,rfl⟩
  have h0EA : S.core 0 ∈ E.A := (hcore 0 (by simp)) ▸ (E.embed_props (c 0) 0 (by norm_num) (by norm_num)).2.2
  have h0Q : (0 : MS S.k) ∈ Q := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · change qb 0 ∈ C.source
      rw [hqb0]
      exact C.zero_mem
    · change chart 0 ∈ G ∩ E.A
      rw [hzeroC]; exact ⟨h0SG,h0EA⟩
    · change (L 0).1 < 1/2 ∧ ‖(0 : Disk S.k)‖ < 1
      simp
  obtain ⟨r,hr,hrQ⟩ := Metric.nhds_basis_ball.mem_iff.mp (hQ.mem_nhds h0Q)
  let D := haBox S.placement S.k r
  have hD (y : MS S.k) : y ∈ D ↔ 0 ≤ t y ∧ y ∈ ball (0 : MS S.k) r := by
    simp [D,haBox,hp,modelDomain,htf,Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff]
  have hDQ {y : MS S.k} (hy : y ∈ D) : y ∈ Q := hrQ ((hD y).mp hy).2
  have hDb {y : MS S.k} (hy : y ∈ D) : qb y ∈ C.source := (hDQ hy).1.1
  have hprops {y : MS S.k} (hy : y ∈ D) : E.pi (chart y) = C.chart (qb y) ∧
      E.height (chart y) = t y ∧ chart y ∈ E.A :=
    E.embed_props _ _ ((hD y).mp hy).1 (hDQ hy).2.1
  let A := E.A ∩ E.pi ⁻¹' (C.chart '' C.source)
  have hA : IsOpen A := E.pi_smooth.continuousOn.isOpen_inter_preimage E.open_A C.open_image
  have hInv : ContMDiffOn nativeModel 𝓘(ℝ,MS S.k) ∞ inv A := by
    have hc : ContMDiffOn nativeModel 𝓘(ℝ,Disk S.k × Disk (4-S.k)) ∞
        (fun w => C.inv (E.pi w)) A :=
      C.inv_smooth.comp (E.pi_smooth.mono inter_subset_left) (fun _ hx => hx.2)
    have hc1 := contDiff_fst.contMDiff.comp_contMDiffOn hc
    have hc2 := contDiff_snd.contMDiff.comp_contMDiffOn hc
    exact hc1.prodMk_space (L.symm.contDiff.contMDiff.comp_contMDiffOn
      ((E.height_smooth.contMDiffOn).prodMk_space hc2))
  have hleft {y : MS S.k} (hy : y ∈ D) : inv (chart y) = y := by
    have he := hprops hy
    change ((C.inv (E.pi (chart y))).1,L.symm (E.height (chart y),(C.inv (E.pi (chart y))).2)) = y
    rw [he.1,he.2.1,C.left_inv _ (hDb hy)]
    change (y.1,L.symm ((L y.2).1,(L y.2).2)) = y
    rw [Prod.mk.eta,L.symm_apply_apply]
  have hIA : chart '' D ⊆ A := by
    rintro w ⟨y,hy,rfl⟩
    refine ⟨(hprops hy).2.2,?_⟩
    change E.pi (chart y) ∈ C.chart '' C.source
    rw [(hprops hy).1]
    exact ⟨qb y,hDb hy,rfl⟩
  have hqinv (w : W U) : qb (inv w) = C.inv (E.pi w) := by
    change ((C.inv (E.pi w)).1,(L (L.symm (E.height w,(C.inv (E.pi w)).2))).2) = _
    rw [L.apply_symm_apply,Prod.mk.eta]
  have htinv (w : W U) : t (inv w) = E.height w := by
    change (L (L.symm (E.height w,(C.inv (E.pi w)).2))).1 = _
    rw [L.apply_symm_apply]
  have hright (w : W U) (hw : w ∈ A) : chart (inv w) = w := by
    obtain ⟨q,hq,hqw⟩ := hw.2
    have hc : C.chart (C.inv (E.pi w)) = E.pi w := by rw [← hqw,C.left_inv q hq]
    change E.embed (C.chart (qb (inv w)),t (inv w)) = w
    rw [hqinv,htinv,hc]
    exact (E.inverse_props w hw.1).2.2
  have himage : chart '' D = A ∩ inv ⁻¹' ball (0 : MS S.k) r := by
    ext w
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨hIA ⟨y,hy,rfl⟩,?_⟩
      change inv (chart y) ∈ ball (0 : MS S.k) r
      rw [hleft hy]
      exact ((hD y).mp hy).2
    · intro hw
      refine ⟨inv w,?_,hright w hw.1⟩
      apply (hD _).mpr
      exact ⟨by rw [htinv]; exact (E.inverse_props w hw.1.1).1,hw.2⟩
  have hopen : IsOpen (chart '' D) := by
    rw [himage]
    exact hInv.continuousOn.isOpen_inter_preimage hA isOpen_ball
  have hchart : ContMDiffOn 𝓘(ℝ,MS S.k) nativeModel ∞ chart D :=
    E.embed_smooth.comp
      ((C.smooth.comp hqb.contMDiff.contMDiffOn (fun y hy => hDb hy)).prodMk ht.contMDiff.contMDiffOn)
      (fun y hy => ⟨mem_univ _,((hD y).mp hy).1,(hDQ hy).2.1⟩)
  refine ⟨{
    r := r
    r_pos := hr
    chart := chart
    smooth := hchart
    isOpen_image := hopen
    inv := inv
    inv_smooth := hInv.mono hIA
    left_inv := fun y hy => hleft hy
    core := ?_
    face := ?_
    off_face := ?_
    in_G := ?_ }⟩
  · intro x hx
    have hxD : (x,0) ∈ D := by
      apply (hD _).mpr
      constructor
      · change 0 ≤ (L 0).1; simp
      · simpa [Metric.mem_ball,dist_zero_right,Prod.norm_def,hr] using hx
    have hq := hDQ hxD
    have hxb : x ∈ closedBall (0 : Disk S.k) 1 := by
      rw [mem_closedBall,dist_zero_right]
      exact hq.2.2.le
    change E.embed (C.chart (x,(L 0).2),(L 0).1) = S.core x
    simp only [map_zero,Prod.fst_zero,Prod.snd_zero]
    rw [C.core x (by simpa [qb] using hDb hxD)]
    exact hcore x hxb
  · intro s' hs'
    have hss : s' = s := by simpa [hp] using hs'.symm
    subst s'
    rintro w ⟨y,hy,rfl⟩
    apply E.side _ (hprops hy.1).2.2
    rw [(hprops hy.1).2.1,htf]
    simpa [modelFace,hp] using hy.2
  · rintro w ⟨y,hy,rfl⟩
    apply E.off_side _ (hprops hy.1).2.2
    rw [(hprops hy.1).2.1]
    apply lt_of_le_of_ne ((hD y).mp hy.1).1
    intro hz
    apply hy.2
    simpa [modelFace,hp,htf] using hz.symm
  · rintro w ⟨y,hy,rfl⟩
    exact (hDQ hy).1.2.1
end Poincare4D.H1.Handle
