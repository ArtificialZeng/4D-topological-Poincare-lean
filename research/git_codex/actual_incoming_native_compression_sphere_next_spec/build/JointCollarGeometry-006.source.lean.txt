import JointCollarScalar

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace Poincare4D.ActualIncomingJointCollar
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open CoreReembedding.WhitneyGeneralPosition (Ambient)
open ActualIncomingImmersedCap

variable {X:Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold JFour ∞ X]
  (c:PartialDiffeomorph ICoord JFour Ambient X ∞)
  {R ε:ℝ} (hR:0<R) (hε:0<ε) (hεR:ε<R) (hsmall:ε<1/4)
  (hsrc:NativeImmersedCap.annulus R⊆c.source) (β:Circle) (d:ℂ→X)
  (hcol:∀ z:ℂ,|‖z‖-1|<ε → d z=c.toPartialEquiv (z,(β:ℂ)))

include hε hsmall in
theorem turnedArgument_smooth : ContDiff ℝ ∞ (turnedArgument ε β) := by
  have hρ:ContDiff ℝ ∞ (fun p:ℝ × ℂ=>phaseBump ε p.2) :=
    (phaseBump_smooth hε hsmall).comp contDiff_snd
  have hs:ContDiff ℝ ∞ (fun p:ℝ × ℂ=>phase (p.1*phaseBump ε p.2)) :=
    phase_smooth.comp (contDiff_fst.mul hρ)
  exact contDiff_snd.prodMk (contDiff_const.mul hs)

include hR hεR hsrc in
theorem turnedArgument_mem {p:ℝ × ℂ} (hp:|‖p.2‖-1|<ε) :
    turnedArgument ε β p∈c.source := by
  apply hsrc
  refine ⟨hp.trans hεR,?_⟩
  simp [turnedArgument,phase_norm,hR]

theorem jointCap_inside_germ {p:ℝ × ℂ} (hp:|‖p.2‖-1|<ε) :
    jointCap c d ε β =ᶠ[𝓝 p] (c.toPartialEquiv ∘ turnedArgument ε β) := by
  have hO:IsOpen {q:ℝ × ℂ | |‖q.2‖-1|<ε} :=
    isOpen_lt ((continuous_snd.norm.sub continuous_const).abs) continuous_const
  filter_upwards [hO.mem_nhds hp] with q hq
  simp [jointCap,hq]

include hε hcol in
theorem jointCap_fixed {t:ℝ} {z:ℂ} (hz:ε/2≤|‖z‖-1|) :
    jointCap c d ε β (t,z)=d z := by
  by_cases hu:|‖z‖-1|<ε
  · simp only [jointCap,hu,ite_eq_left,turnedArgument,phaseBump_zero hε hz,mul_zero,
      phase_zero,mul_one]
    exact (hcol z hu).symm
  · simp [jointCap,hu]

include hε hcol in
theorem jointCap_outside_germ {p:ℝ × ℂ} (hp:ε/2< |‖p.2‖-1|) :
    jointCap c d ε β =ᶠ[𝓝 p] (fun q:ℝ × ℂ=>d q.2) := by
  have hO:IsOpen {q:ℝ × ℂ | ε/2< |‖q.2‖-1|} :=
    isOpen_lt continuous_const ((continuous_snd.norm.sub continuous_const).abs)
  filter_upwards [hO.mem_nhds hp] with q hq
  exact jointCap_fixed c hε β d hcol hq.le

include hR hε hεR hsmall hsrc hcol in
theorem jointCap_smooth (hd:ContMDiff IPlane JFour ∞ d) :
    ContMDiff ((𝓘(ℝ,ℝ)).prod IPlane) JFour ∞ (jointCap c d ε β) := by
  intro p
  by_cases hp:|‖p.2‖-1|<ε
  · have ha : ContMDiffAt ((𝓘(ℝ,ℝ)).prod IPlane) ICoord ∞ (turnedArgument ε β) p :=
      by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (turnedArgument_smooth hε hsmall β).contMDiff.contMDiffAt
    have hc:ContMDiffAt ICoord JFour ∞ c.toPartialEquiv (turnedArgument ε β p) :=
      (c.contMDiffOn _ (turnedArgument_mem c hR hεR hsrc β hp)).contMDiffAt
        (c.open_source.mem_nhds (turnedArgument_mem c hR hεR hsrc β hp))
    exact (hc.comp p ha).congr_of_eventuallyEq (jointCap_inside_germ c β d hp)
  · have hnot:ε/2< |‖p.2‖-1| := by linarith [le_of_not_gt hp]
    exact ((hd.comp contMDiff_snd).contMDiffAt).congr_of_eventuallyEq
      (jointCap_outside_germ c hε β d hcol hnot)

include hcol in
theorem jointCap_initial (z:ℂ) : jointCap c d ε β (0,z)=d z := by
  by_cases hu:|‖z‖-1|<ε
  · simp only [jointCap,hu,ite_eq_left,turnedArgument,zero_mul,phase_zero,mul_one]
    exact (hcol z hu).symm
  · simp [jointCap,hu]

include hε in
theorem jointCap_plateau (t:ℝ) {z:ℂ} (hz:|‖z‖-1|≤ε/4) :
    jointCap c d ε β (t,z)=c.toPartialEquiv (z,(β:ℂ)*phase t) := by
  have hu:|‖z‖-1|<ε := by linarith
  simp [jointCap,hu,turnedArgument,phaseBump_one hε hz]

include hR hε hεR hsmall hsrc in
theorem jointCap_rank_inside (t:ℝ) {z:ℂ} (hz:|‖z‖-1|<ε) :
    Injective (mfderiv IPlane JFour (fun w=>jointCap c d ε β (t,w)) z) := by
  let f : ℂ→Ambient := fun w=>turnedArgument ε β (t,w)
  have hf:ContDiff ℝ ∞ f :=
    (turnedArgument_smooth hε hsmall β).comp (contDiff_const.prodMk contDiff_id)
  have hfn:ContMDiffAt IPlane ICoord ∞ f z := hf.contMDiff.contMDiffAt
  have hc:ContMDiffAt ICoord JFour ∞ c.toPartialEquiv (f z) :=
    (c.contMDiffOn _ (turnedArgument_mem c hR hεR hsrc β (p:=(t,z)) hz)).contMDiffAt
      (c.open_source.mem_nhds (turnedArgument_mem c hR hεR hsrc β (p:=(t,z)) hz))
  have heq:(fun w=>jointCap c d ε β (t,w)) =ᶠ[𝓝 z] (c.toPartialEquiv ∘ f) := by
    have hO:IsOpen {w:ℂ | |‖w‖-1|<ε} :=
      isOpen_lt ((continuous_norm.sub continuous_const).abs) continuous_const
    filter_upwards [hO.mem_nhds hz] with w hw
    simp [jointCap,hw,f]
  rw [heq.mfderiv_eq,ContinuousLinearMap.coe_comp]
  refine (tangentSpaceCast JFour ((c.toPartialEquiv ∘ f) z) (jointCap c d ε β (t,z))).injective.comp ?_
  rw [mfderiv_comp z (hc.mdifferentiableAt (by simp))
    (hfn.mdifferentiableAt (by simp))]
  obtain ⟨e,he⟩ := (PartialDiffeomorph.isLocalDiffeomorphAt ICoord JFour ∞ c
    (turnedArgument_mem c hR hεR hsrc β (p:=(t,z)) hz)).isInvertible_mfderiv (by simp)
  have hci:Injective (mfderiv ICoord JFour c (f z)) := by
    rw [←he]
    exact e.injective
  have hfi:Injective (mfderiv IPlane ICoord f z) := by
    have hsec:DifferentiableAt ℝ (fun w:ℂ=>(turnedArgument ε β (t,w)).2) z :=
      (contDiff_snd.comp hf).contDiffAt.differentiableAt (by simp)
    have hdf:mfderiv IPlane ICoord f z=
        (ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ (fun w:ℂ=>(turnedArgument ε β (t,w)).2) z) := by
      rw [mfderiv_eq_fderiv]
      exact ((hasFDerivAt_id z).prodMk hsec.hasFDerivAt).fderiv
    rw [hdf]
    intro a b hab
    exact congrArg Prod.fst hab
  exact hci.comp hfi

include hR hε hεR hsmall hsrc hcol in
theorem jointCap_rank (hrank:∀ z∈closedBall (0:ℂ) 1,Injective (mfderiv IPlane JFour d z))
    (t:ℝ) {z:ℂ} (hz:z∈closedBall (0:ℂ) 1 ∪ compactSourceCollar (ε/4)) :
    Injective (mfderiv IPlane JFour (fun w=>jointCap c d ε β (t,w)) z) := by
  by_cases hu:|‖z‖-1|<ε
  · exact jointCap_rank_inside c hR hε hεR hsmall hsrc β d t hu
  · have hnot:ε/2< |‖z‖-1| := by linarith [le_of_not_gt hu]
    have hzd:z∈closedBall (0:ℂ) 1 := hz.elim id (fun hh=>False.elim (hu (by
      change |‖z‖-1|≤ε/4 at hh; linarith)))
    have heq:(fun w=>jointCap c d ε β (t,w)) =ᶠ[𝓝 z] d := by
      have hO:IsOpen {w:ℂ | ε/2< |‖w‖-1|} :=
        isOpen_lt continuous_const ((continuous_norm.sub continuous_const).abs)
      filter_upwards [hO.mem_nhds hnot] with w hw
      exact jointCap_fixed c hε β d hcol hw.le
    rw [heq.mfderiv_eq]
    exact hrank z hzd
end Poincare4D.ActualIncomingJointCollar
