import StationaryRemoteExclusion

/-! A local actual chart germ is extended by a compact cutoff relative to
all points on which the original maps agree.  This lets the stationary arc
consume the already constructed partial moving chart, without pretending its
arbitrary global forward function is globally smooth. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Poincare4D.WhitneyBoundaryRealization
open Set Filter Metric Topology Function CleanArcRealization
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

theorem exists_relative_smooth_germ
    {F₀ F₁ : FourSpace → FourSpace} (hF₀ : ContDiff ℝ ∞ F₀)
    {O : Set FourSpace} (hO : IsOpen O) (hF₁ : ContDiffOn ℝ ∞ F₁ O)
    (p : FourSpace) (hp : p∈O) :
    ∃ F : FourSpace → FourSpace,ContDiff ℝ ∞ F ∧
      (F=ᶠ[𝓝 p] F₁) ∧
      (∀ q : FourSpace,F₁ q=F₀ q → F q=F₀ q) ∧
      (∀ q : FourSpace,q∉O → F q=F₀ q) ∧
      HasCompactSupport (fun q => F q-F₀ q) := by
  obtain ⟨ε,hε,hεO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hp)
  let r := ε/2
  have hr : 0<r := by dsimp [r];positivity
  let β : ContDiffBump p := ⟨r/2,r,by positivity,by linarith⟩
  have hs : tsupport β⊆O := by
    rw [β.tsupport_eq]
    intro q hq
    exact hεO (lt_of_le_of_lt hq (half_lt_self hε))
  let T : FourSpace → FourSpace := fun q => β q • (F₁ q-F₀ q)
  have hT : ContDiff ℝ ∞ T := by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : q∈tsupport β
    · exact β.contDiff.contDiffAt.smul
        ((hF₁.contDiffAt (hO.mem_nhds (hs hq))).sub hF₀.contDiffAt)
    · apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport β).isOpen_compl.mem_nhds hq] with z hz
      change β z • (F₁ z-F₀ z)=0
      rw [image_eq_zero_of_notMem_tsupport hz,zero_smul]
  let F : FourSpace → FourSpace := fun q => F₀ q+T q
  refine ⟨F,hF₀.add hT,?_,?_,?_,?_⟩
  · filter_upwards [β.eventuallyEq_one] with q hq
    change F₀ q+β q • (F₁ q-F₀ q)=F₁ q
    rw [hq,Pi.one_apply,one_smul]
    module
  · intro q hq
    change F₀ q+β q • (F₁ q-F₀ q)=F₀ q
    rw [hq,sub_self,smul_zero,add_zero]
  · intro q hq
    change F₀ q+β q • (F₁ q-F₀ q)=F₀ q
    have hnot : q∉tsupport β := fun ht => hq (hs ht)
    rw [image_eq_zero_of_notMem_tsupport hnot,zero_smul,add_zero]
  · have heq : (fun q => F q-F₀ q)=T := by
      funext q;dsimp [F];module
    rw [heq]
    exact β.hasCompactSupport.smul_right

/-- Entire relative sets are preserved even when the given germ equality is
only known inside its actual open domain. This is the case for stationary
normal-plane germs at the two actual corners. -/
theorem exists_relative_smooth_germ_preserving
    {F₀ F₁ : FourSpace → FourSpace} (hF₀ : ContDiff ℝ ∞ F₀)
    {O Z : Set FourSpace} (hO : IsOpen O) (hF₁ : ContDiffOn ℝ ∞ F₁ O)
    (hZ : ∀ q∈O,q∈Z → F₁ q=F₀ q)
    (p : FourSpace) (hp : p∈O) :
    ∃ F : FourSpace → FourSpace,ContDiff ℝ ∞ F ∧
      (F=ᶠ[𝓝 p] F₁) ∧
      (∀ q∈Z,F q=F₀ q) ∧
      (∀ q : FourSpace,F₁ q=F₀ q → F q=F₀ q) := by
  obtain ⟨F,hF,hg,hcommon,hfix,-⟩ := exists_relative_smooth_germ hF₀ hO hF₁ p hp
  refine ⟨F,hF,hg,?_,hcommon⟩
  intro q hq
  by_cases hqo : q∈O
  · exact hcommon q (hZ q hqo hq)
  · exact hfix q hqo

end Poincare4D.WhitneyBoundaryRealization
