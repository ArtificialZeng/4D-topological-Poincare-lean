import CompactParameterTube
import FinitePatchAlgebra

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.FiniteNativePatchFamily
open ManifoldRelativeImmersion CoreReembedding.WhitneyGeneralPosition
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {n : ℕ} (e : Fin n→PartialDiffeomorph JFour ICoord X Ambient ∞)
  (ρ : Fin n→ℂ→ℝ) (d : ℂ→X)

/-- Actual translated-coordinate control for a previously constructed smooth
family, derived from the old compact chart containment. -/
theorem exists_patch_step_control (i : Fin n) (K : Set ℂ) (hK : IsCompact K)
    (hsupp : tsupport (ρ i)⊆K) (hρ : ContDiff ℝ ∞ (ρ i))
    (hchart : MapsTo d K (e i).source)
    (f : Parameters n→ℂ→X) (U : Set (Parameters n)) (hU : IsOpen U) (h0U : (0:Parameters n)∈U)
    (hf : ContMDiffOn (JointModel n) JFour ∞ (uncurry f) (U ×ˢ univ))
    (hzero : ∀x,f 0 x=d x) :
    ∃V : Set (Parameters n),IsOpen V ∧ (0:Parameters n)∈V ∧ V⊆U ∧
      (∀v∈V,MapsTo (f v) K (e i).source) ∧
      ∀v∈V,∀x,f v x∈(e i).source → e i (f v x)-ρ i x • v i∈(e i).target := by
  have hfat (x : ℂ) : ContMDiffAt (JointModel n) JFour ∞ (uncurry f) (0,x) :=
    hf.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨h0U,mem_univ _⟩)
  obtain ⟨Vs,hVso,h0Vs,hVs⟩ := compact_parameter_open_tube (uncurry f) K hK
    (e i).source (e i).open_source (fun x _=>(hfat x).continuousAt)
    (fun x hx=>by simpa only [uncurry_apply_pair,hzero] using hchart hx)
  let g : Parameters n × ℂ→Ambient := fun q=>e i (f q.1 q.2)-ρ i q.2 • q.1 i
  have hr : ContDiff ℝ ∞ (fun q : Parameters n × ℂ=>ρ i q.2) := hρ.comp contDiff_snd
  have hv : ContDiff ℝ ∞ (fun q : Parameters n × ℂ=>q.1 i) := by fun_prop
  have hg (x : ℂ) (hx : x∈K) : ContMDiffAt (JointModel n) ICoord ∞ g (0,x) := by
    have hsrc : f 0 x∈(e i).source := by rw [hzero]; exact hchart hx
    exact (((e i).contMDiffOn.contMDiffAt ((e i).open_source.mem_nhds hsrc)).comp
      (0,x) (hfat x)).sub (hr.contMDiff.contMDiffAt.smul hv.contMDiff.contMDiffAt)
  obtain ⟨Vt,hVto,h0Vt,hVt⟩ := compact_parameter_open_tube g K hK
    (e i).target (e i).open_target (fun x hx=>(hg x hx).continuousAt)
    (fun x hx=>by
      change e i (f 0 x)-ρ i x • (0:Parameters n) i∈(e i).target
      rw [hzero]
      simpa only [Pi.zero_apply,smul_zero,sub_zero] using (e i).map_source (hchart hx))
  let V : Set (Parameters n) := U∩Vs∩Vt
  refine ⟨V,(hU.inter hVso).inter hVto,⟨⟨h0U,h0Vs⟩,h0Vt⟩,
    fun _ h=>h.1.1,?_,?_⟩
  · intro v hv x hx
    exact hVs v hv.1.2 x hx
  · intro v hv x hsrc
    by_cases hx : x∈K
    · exact hVt v hv.2 x hx
    · have hxs : x∉tsupport (ρ i) := fun h=>hx (hsupp h)
      rw [image_eq_zero_of_notMem_tsupport hxs,zero_smul,sub_zero]
      exact (e i).map_source hsrc

/-- One true joint-smooth stage of the finite master family. -/
theorem exists_smooth_patch_step (i : Fin n) (K : Set ℂ) (hK : IsCompact K)
    (hsupp : tsupport (ρ i)⊆K) (hρ : ContDiff ℝ ∞ (ρ i))
    (hchart : MapsTo d K (e i).source)
    (f : Parameters n→ℂ→X) (U : Set (Parameters n)) (hU : IsOpen U) (h0U : (0:Parameters n)∈U)
    (hf : ContMDiffOn (JointModel n) JFour ∞ (uncurry f) (U ×ˢ univ))
    (hzero : ∀x,f 0 x=d x) :
    ∃V : Set (Parameters n),IsOpen V ∧ (0:Parameters n)∈V ∧ V⊆U ∧
      ContMDiffOn (JointModel n) JFour ∞
        (fun q : Parameters n × ℂ=>patchStep e ρ i q.1 (f q.1) q.2) (V ×ˢ univ) := by
  obtain ⟨V,hVo,h0V,hVU,hsource,htarget⟩ :=
    exists_patch_step_control e ρ d i K hK hsupp hρ hchart f U hU h0U hf hzero
  have hf' : ContMDiffOn (JointModel n) JFour ∞ (uncurry f) (V ×ˢ univ) :=
    hf.mono (prod_mono hVU subset_rfl)
  let g : Parameters n × ℂ→Ambient := fun q=>e i (f q.1 q.2)-ρ i q.2 • q.1 i
  have hr : ContDiff ℝ ∞ (fun q : Parameters n × ℂ=>ρ i q.2) := hρ.comp contDiff_snd
  have hv : ContDiff ℝ ∞ (fun q : Parameters n × ℂ=>q.1 i) := by fun_prop
  have hg : ContMDiffOn (JointModel n) ICoord ∞ g
      ((V ×ˢ univ)∩(uncurry f) ⁻¹' (e i).source) :=
    ((e i).contMDiffOn.comp (hf'.mono inter_subset_left) inter_subset_right).sub
      (hr.contMDiff.contMDiffOn.smul hv.contMDiff.contMDiffOn)
  refine ⟨V,hVo,h0V,hVU,?_⟩
  apply PartialDiffeomorph.contMDiffOn_patchMap (e i) hf' hg
  · intro q hq
    exact htarget q.1 hq.1.1 q.2 hq.2
  · exact (isClosed_tsupport (ρ i)).preimage continuous_snd
  · intro q hq
    exact hsource q.1 hq.1.1 (hsupp hq.2)
  · intro q _ hq
    change e i (f q.1 q.2)-ρ i q.2 • q.1 i=e i (f q.1 q.2)
    rw [image_eq_zero_of_notMem_tsupport hq,zero_smul,sub_zero]
end Poincare4D.FiniteNativePatchFamily
