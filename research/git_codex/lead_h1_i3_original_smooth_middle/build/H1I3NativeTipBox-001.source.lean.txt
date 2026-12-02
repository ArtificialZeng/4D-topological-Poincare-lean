import H1I3NativeSideDepth
import DifferentialGeometry.Topology.Manifold.InteriorCoordinates

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3SmoothMiddle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

structure NativeTipBox (U : Opens P) (s : Side) (p : W U) (G : Set (W U)) where
  center : Euclidean4
  radius : ℝ
  depth : ℝ
  radius_pos : 0 < radius
  depth_pos : 0 < depth
  depth_small : depth < 1/2
  region : Set (W U)
  open_region : IsOpen region
  tip_mem : p ∈ region
  read : W U → Euclidean4 × ℝ
  write : Euclidean4 × ℝ → W U
  read_tip : read p = (center,0)
  read_depth : ∀ w, (read w).2 = sideDepth U s w
  continuous_read : ContinuousOn read region
  smooth_base : ContMDiffOn nativeModel 𝓘(ℝ,Euclidean4) ∞ (fun w => (read w).1) region
  map_read : MapsTo read region (closedBall center radius ×ˢ Icc 0 depth)
  smooth_write : ContMDiffOn (𝓘(ℝ,Euclidean4).prod 𝓘(ℝ)) nativeModel ∞ write
    (closedBall center radius ×ˢ Icc 0 depth)
  map_write : MapsTo write (closedBall center radius ×ˢ Icc 0 depth) G
  map_inner : MapsTo write (ball center radius ×ˢ Ico 0 depth) region
  read_write : ∀ z ∈ closedBall center radius ×ˢ Icc 0 depth, read (write z) = z
  write_read : ∀ w ∈ region, write (read w) = w

theorem NativeTipBox.write_tip {s : Side} {p : W U} {G : Set (W U)}
    (D : NativeTipBox U s p G) : D.write (D.center,0) = p := by
  rw [← D.read_tip]
  exact D.write_read p D.tip_mem

theorem native_tip_box_exists (s : Side) {p : W U} {G : Set (W U)} (hp : p ∈ sideSet U s)
    (hG : IsOpen G) (hpG : p ∈ G) : Nonempty (NativeTipBox U s p G) := by
  obtain ⟨D⟩ := native_side_write_exists s hp
  let x := haPi U p
  have hi : (𝓘(ℝ,Euclidean4)).IsInteriorPoint x := by
    change x ∈ (𝓘(ℝ,Euclidean4)).interior P
    rw [ModelWithCorners.interior_eq_univ]
    exact mem_univ _
  obtain ⟨e,hx,_,_,_⟩ := DifferentialGeometry.Topology.Manifold.exists_interior_coordinates hi
  have hex : e.symm.toPartialEquiv (e.toPartialEquiv x) = x := e.left_inv hx
  let c := e x
  let B := e.target ∩ e.symm ⁻¹' D.base
  have hB : IsOpen B :=
    e.symm.contMDiffOn.continuousOn.isOpen_inter_preimage e.open_target D.base_open
  have hcB : c ∈ B := ⟨e.map_source hx,by
    change e.symm (e x) ∈ D.base
    rw [hex]
    exact D.tip_base⟩
  let qread : W U → Euclidean4 × ℝ := fun w => (e (haPi U w),sideDepth U s w)
  let lift : Euclidean4 × ℝ → P × ℝ := fun z => (e.symm z.1,z.2)
  let out := D.write ∘ lift
  have hLift : ContinuousOn lift (B ×ˢ (univ : Set ℝ)) :=
    (e.symm.contMDiffOn.continuousOn.comp continuous_fst.continuousOn
      (fun _ hz => hz.1.1)).prodMk continuous_snd.continuousOn
  have hout : ContinuousOn out (B ×ˢ (univ : Set ℝ)) :=
    D.continuous_write.comp hLift (fun z hz => ⟨hz.1.2,mem_univ z.2⟩)
  have hcp : out (c,0) = p := by
    change D.write (e.symm (e x),0) = p
    rw [hex]
    exact D.tip_exact hp
  have hOpen : IsOpen (B ×ˢ (univ : Set ℝ)) := hB.prod isOpen_univ
  have hmem : (c,(0:ℝ)) ∈ B ×ˢ (univ : Set ℝ) := ⟨hcB,mem_univ _⟩
  have hOutAt := hout.continuousAt (hOpen.mem_nhds hmem)
  have hnear : out ⁻¹' G ∩ (B ×ˢ (univ : Set ℝ)) ∈ 𝓝 (c,(0:ℝ)) :=
    inter_mem (hOutAt.preimage_mem_nhds (hG.mem_nhds (hcp.symm ▸ hpG))) (hOpen.mem_nhds hmem)
  obtain ⟨A,hA,C,hC,hAC⟩ := mem_nhds_prod_iff.mp hnear
  obtain ⟨rr,hrr,hrrA⟩ := Metric.mem_nhds_iff.mp hA
  obtain ⟨dd,hdd,hddC⟩ := Metric.mem_nhds_iff.mp hC
  let r := rr/2
  let d := min (dd/2) (1/4)
  have hr : 0 < r := half_pos hrr
  have hd : 0 < d := lt_min (half_pos hdd) (by norm_num)
  have hdhalf : d < 1/2 := (min_le_right _ _).trans_lt (by norm_num)
  let K := closedBall c r ×ˢ Icc (0:ℝ) d
  have hK (z : Euclidean4 × ℝ) (hz : z ∈ K) : out z ∈ G ∧ z.1 ∈ B := by
    have hza : z.1 ∈ A := hrrA (mem_ball.mpr ((mem_closedBall.mp hz.1).trans_lt (half_lt_self hrr)))
    have hzc : z.2 ∈ C := hddC (by
      rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hz.2.1]
      exact (hz.2.2.trans (min_le_left _ _)).trans_lt (half_lt_self hdd))
    have h := hAC ⟨hza,hzc⟩
    exact ⟨h.1,h.2.1⟩
  have hKmap : MapsTo lift K (D.base ×ˢ Ico 0 (1/2)) := fun z hz =>
    ⟨(hK z hz).2.2,hz.2.1,hz.2.2.trans_lt hdhalf⟩
  have hLiftS : ContMDiffOn (𝓘(ℝ,Euclidean4).prod 𝓘(ℝ))
      (𝓘(ℝ,Euclidean4).prod 𝓘(ℝ)) ∞ lift K :=
    (e.symm.contMDiffOn.comp contMDiffOn_fst (fun z hz => (hK z hz).2.1)).prodMk contMDiffOn_snd
  have houtS : ContMDiffOn (𝓘(ℝ,Euclidean4).prod 𝓘(ℝ)) nativeModel ∞ out K :=
    D.smooth_write.comp hLiftS hKmap
  have hleft (z : Euclidean4 × ℝ) (hz : z ∈ K) : qread (out z) = z := by
    have hb := D.base_exact _ (hKmap hz)
    have hd' := D.depth_exact _ (hKmap hz)
    apply Prod.ext
    · change e (haPi U (D.write (lift z))) = z.1
      rw [hb]
      exact e.right_inv (hK z hz).2.1
    · exact hd'
  let S := {w : W U | haPi U w ∈ D.base ∩ e.source}
  have hS : IsOpen S := (D.base_open.inter e.open_source).preimage haPi_smooth.continuous
  have hBase : ContMDiffOn nativeModel 𝓘(ℝ,Euclidean4) ∞ (fun w => e (haPi U w)) S :=
    e.contMDiffOn.comp haPi_smooth.contMDiffOn (fun _ hw => hw.2)
  have hRead : ContinuousOn qread S := hBase.continuousOn.prodMk (sideDepth_continuous s).continuousOn
  let V := S ∩ qread ⁻¹' (ball c r ×ˢ Iio d)
  have hV : IsOpen V := hRead.isOpen_inter_preimage hS (isOpen_ball.prod isOpen_Iio)
  have hp0 := (sideDepth_zero_iff s p).mpr hp
  have hpRead : qread p = (c,0) := Prod.ext rfl hp0
  have hpV : p ∈ V := ⟨⟨D.tip_base,hx⟩,by
    change qread p ∈ ball c r ×ˢ Iio d
    rw [hpRead]
    exact ⟨mem_ball_self hr,hd⟩⟩
  have hreadK : MapsTo qread V K := fun w hw =>
    ⟨ball_subset_closedBall hw.2.1,sideDepth_nonneg s w,hw.2.2.le⟩
  refine ⟨⟨c,r,d,hr,hd,hdhalf,V,hV,hpV,qread,out,hpRead,fun _ => rfl,
    hRead.mono inter_subset_left,hBase.mono inter_subset_left,hreadK,houtS,
    fun z hz => (hK z hz).1,?_,hleft,?_⟩⟩
  · intro z hz
    have hzK : z ∈ K := ⟨ball_subset_closedBall hz.1,hz.2.1,hz.2.2.le⟩
    refine ⟨?_,?_⟩
    · change haPi U (D.write (lift z)) ∈ D.base ∩ e.source
      rw [D.base_exact _ (hKmap hzK)]
      exact ⟨(hK z hzK).2.2,e.map_target (hK z hzK).2.1⟩
    · change qread (out z) ∈ ball c r ×ˢ Iio d
      rw [hleft z hzK]
      exact ⟨hz.1,hz.2.2⟩
  · intro w hw
    apply sideDepth_injective_base s
    · change haPi U (D.write (lift (qread w))) = haPi U w
      rw [D.base_exact _ (hKmap (hreadK hw))]
      exact e.left_inv hw.1.2
    · exact D.depth_exact _ (hKmap (hreadK hw))

end Poincare4D.H1.Handle.I3SmoothMiddle
