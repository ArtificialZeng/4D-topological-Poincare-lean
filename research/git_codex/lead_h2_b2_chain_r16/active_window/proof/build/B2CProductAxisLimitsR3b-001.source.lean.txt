import B2CProductAxisOrbitR3b
import B2CProductCubicStripR3b

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff Topology Classical
namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
private local instance : IsManifold fiveModel ∞ ProductNativeR3b := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ ProductNativeR3b
  infer_instance

namespace B2CProductCubicStripR3b
variable {B : B2CProductBornStateR3b} (C : B2CProductCubicStripR3b B)

def axisParameter (t : ℝ) : ℝ := C.read (B.e (axis 0)) t 0

theorem gamma_read_axis (t : ℝ) :
    C.axisParameter t ∈ Ioo (-B.r) B.r ∧ C.gamma t = B.e (axis (C.axisParameter t)) := by
  obtain ⟨z,⟨s,hs,hSz⟩,he⟩ := C.gamma_stays_axis t
  subst z
  have hRead : C.axisParameter t = s := by
    change B.e5.symm (C.gamma t) 0 = s
    rw [← he]
    change B.e5.symm (B.e5 (axis s)) 0 = s
    rw [show B.e5.symm (B.e5 (axis s)) = axis s from
      B.e5.toOpenPartialHomeomorph.left_inv (B.box_source5 (B.openBox_sub (B.center_in hs)))]
    simp [axis]
  rw [hRead]
  refine ⟨⟨lt_of_le_of_ne hs.1 (fun h => (C.gamma_avoids_centers t).2 ?_),
    lt_of_le_of_ne hs.2 (fun h => (C.gamma_avoids_centers t).1 ?_)⟩,he.symm⟩
  · exact he.symm.trans (congrArg (fun v => B.e (axis v)) h.symm)
  · exact he.symm.trans (congrArg (fun v => B.e (axis v)) h)

private theorem gamma_in_box (t : ℝ) : C.gamma t ∈ B.e '' B.box := by
  obtain ⟨h,he⟩ := C.gamma_read_axis t
  exact ⟨axis (C.axisParameter t),B.openBox_sub (B.center_in (Ioo_subset_Icc_self h)),he.symm⟩

theorem axisParameter_zero : C.axisParameter 0 = 0 := by
  unfold axisParameter read
  rw [C.flow.initial]
  change B.e5.symm (B.e5 (axis 0)) 0 = 0
  have hz := B.box_source5 (B.openBox_sub (B.center_in
    (show (0:ℝ) ∈ Icc (-B.r) B.r from ⟨by linarith [B.r_pos],B.r_pos.le⟩)))
  rw [show B.e5.symm (B.e5 (axis 0)) = axis 0 from B.e5.toOpenPartialHomeomorph.left_inv hz]
  simp [axis]

theorem axisParameter_strictMono : StrictMono C.axisParameter := by
  apply strictMono_of_deriv_pos
  intro t
  have hd := C.coord_deriv (C.gamma_in_box t) 0
  change HasDerivAt C.axisParameter _ t at hd
  rw [hd.deriv]
  obtain ⟨k,hk,he⟩ := (C.velocity _ (B.read_image_box (C.gamma_in_box t))).1
  have hb := (C.gamma_read_axis t).1
  change 0 < C.fieldInChart (C.read (B.e (axis 0)) t) 0
  change C.fieldInChart (C.read (B.e (axis 0)) t) 0 =
    k * (B.r^2 - C.axisParameter t ^ 2) at he
  rw [he]
  exact mul_pos hk (sub_pos.mpr (sq_lt_sq' hb.1 hb.2))

private theorem axis_limit_eq_end {l : Filter ℝ} [NeBot l]
    (shift : ∀ s, Tendsto (fun t : ℝ => s+t) l l)
    {a : ℝ} (ha : Tendsto C.axisParameter l (𝓝 a)) : a = -B.r ∨ a = B.r := by
  have haI : a ∈ Icc (-B.r) B.r := isClosed_Icc.mem_of_tendsto ha
    (Eventually.of_forall (fun t => Ioo_subset_Icc_self (C.gamma_read_axis t).1))
  have haxis (u : ℝ) (hu : u ∈ Icc (-B.r) B.r) : axis u ∈ B.e.source :=
    B.box_source (B.openBox_sub (B.center_in hu))
  have hE : ContinuousOn (B.e ∘ axis) (Icc (-B.r) B.r) :=
    B.e.contMDiffOn.continuousOn.comp axis_continuousR3b.continuousOn haxis
  have haWithin : Tendsto C.axisParameter l (𝓝[Icc (-B.r) B.r] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha,Eventually.of_forall
      (fun t => Ioo_subset_Icc_self (C.gamma_read_axis t).1)⟩
  have hET : Tendsto (B.e ∘ axis) (𝓝[Icc (-B.r) B.r] a) (𝓝 (B.e (axis a))) := hE a haI
  have hγ : Tendsto C.gamma l (𝓝 (B.e (axis a))) := by
    simpa only [Function.comp_def,
      show (fun t => B.e (axis (C.axisParameter t))) = C.gamma from
        funext fun t => (C.gamma_read_axis t).2.symm] using hET.comp haWithin
  have hfix (s : ℝ) : C.flow.flow s (B.e (axis a)) = B.e (axis a) := by
    have h₁ := hγ.comp (shift s)
    have h₂ := ((C.flow.continuous_flow s).tendsto _).comp hγ
    have h₃ : (fun t => C.gamma (s+t)) = fun t => C.flow.flow s (C.gamma t) :=
      funext (C.gamma_orbit s)
    rw [Function.comp_def,h₃] at h₁
    exact tendsto_nhds_unique h₂ h₁
  have haBox : axis a ∈ B.box := B.openBox_sub (B.center_in haI)
  have hc := C.coord_deriv (x := B.e (axis a)) (t := 0)
    (by rw [hfix]; exact mem_image_of_mem _ haBox) 0
  have hread (t : ℝ) : C.read (B.e (axis a)) t = axis a := by
    unfold read
    rw [hfix]
    exact B.e5.toOpenPartialHomeomorph.left_inv (B.box_source5 haBox)
  have hconst : (fun u => C.read (B.e (axis a)) u 0) = fun _ : ℝ => a :=
    funext fun t => by rw [hread]; simp [axis]
  rw [hconst,hread] at hc
  have hzero := hc.deriv.symm.trans (deriv_const (0:ℝ) a)
  obtain ⟨k,hk,he⟩ := (C.velocity _ haBox).1
  change C.fieldInChart (axis a) 0 = _ at he
  change C.fieldInChart (axis a) 0 = 0 at hzero
  rw [hzero] at he
  have haSq : B.r^2 - a^2 = 0 := (mul_eq_zero.mp he.symm).resolve_left hk.ne'
  have hf : (a+B.r)*(a-B.r) = 0 := by nlinarith
  exact (mul_eq_zero.mp hf).imp (fun h => by linarith) (fun h => by linarith)

theorem gamma_limits : Tendsto C.gamma atTop (𝓝 B.p) ∧ Tendsto C.gamma atBot (𝓝 B.q) := by
  have hAbove : BddAbove (range C.axisParameter) :=
    ⟨B.r,fun x ⟨t,he⟩ => he ▸ (C.gamma_read_axis t).1.2.le⟩
  have hBelow : BddBelow (range C.axisParameter) :=
    ⟨-B.r,fun x ⟨t,he⟩ => he ▸ (C.gamma_read_axis t).1.1.le⟩
  have hP := tendsto_atTop_ciSup C.axisParameter_strictMono.monotone hAbove
  have hQ := tendsto_atBot_ciInf C.axisParameter_strictMono.monotone hBelow
  have hP_end : (⨆ t, C.axisParameter t) = B.r := by
    have h := le_ciSup hAbove (0:ℝ)
    rw [C.axisParameter_zero] at h
    rcases C.axis_limit_eq_end (fun s => by
      simpa [add_comm] using tendsto_atTop_add_const_right _ s tendsto_id) hP with hh | hh
    · linarith [B.r_pos]
    · exact hh
  have hQ_end : (⨅ t, C.axisParameter t) = -B.r := by
    have h := ciInf_le hBelow (0:ℝ)
    rw [C.axisParameter_zero] at h
    rcases C.axis_limit_eq_end (fun s => by
      simpa [add_comm] using tendsto_atBot_add_const_right _ s tendsto_id) hQ with hh | hh
    · exact hh
    · linarith [B.r_pos]
  rw [hP_end] at hP
  rw [hQ_end] at hQ
  have hcomp {l : Filter ℝ} {a : ℝ} (h : a ∈ Icc (-B.r) B.r)
      (ht : Tendsto C.axisParameter l (𝓝 a)) :
      Tendsto C.gamma l (𝓝 (B.e (axis a))) := by
    have he : ContinuousOn (B.e ∘ axis) (Icc (-B.r) B.r) :=
      B.e.contMDiffOn.continuousOn.comp axis_continuousR3b.continuousOn
        (fun _ hu => B.box_source (B.openBox_sub (B.center_in hu)))
    have hw := tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall
      (fun t => Ioo_subset_Icc_self (C.gamma_read_axis t).1)⟩
    have he' : Tendsto (B.e ∘ axis) (𝓝[Icc (-B.r) B.r] a) (𝓝 (B.e (axis a))) := he a h
    convert he'.comp hw using 1
    exact funext fun t => (C.gamma_read_axis t).2
  exact ⟨hcomp ⟨by linarith [B.r_pos],le_rfl⟩ hP,
    hcomp ⟨le_rfl,by linarith [B.r_pos]⟩ hQ⟩

end B2CProductCubicStripR3b

theorem exists_product_active_connecting_orbitR3b :
    ∃ (S : AdmissibleState compactProductA3b) (C : NativePair S.val)
      (gamma : ℝ → ProductNativeR3b),
      B2CActiveStripBand compactProductA3b S.val C.strip ∧ Crit S.val = {C.p,C.q} ∧
      (∀ s t, gamma (s+t) = C.flow.flow s (gamma t)) ∧
      range gamma ⊆ C.tube ∧
      Tendsto gamma atTop (𝓝 C.p) ∧ Tendsto gamma atBot (𝓝 C.q) := by
  obtain ⟨B⟩ := exists_product_born_stateR3b
  obtain ⟨G⟩ := exists_cubic_product_stripR3b B
  refine ⟨B.T,B.nativePair G.strip G.flow,G.gamma,
    B.active_pair_strip G.strip G.flow,B.critical,G.gamma_orbit,?_,G.gamma_limits⟩
  rintro _ ⟨t,rfl⟩
  rw [(G.gamma_read_axis t).2]
  exact Ioo_subset_Icc_self (B.born_points_in_band (B.openBox_sub
    (B.center_in (Ioo_subset_Icc_self (G.gamma_read_axis t).1))))

end Poincare4D.B2S
