import SameGMixedHitTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualSameGMixedHitContinuation
open ManifoldRelativeImmersion OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualOriginalFiniteMixedPlumbing
open ActualOriginalMixedTransversality

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Actual SAME-G masked family. Only the original cap smoothness, the actual
compatible plumbing and genuine scalar mask facts are inputs. Global smooth
slices, all-source-disk rank, protected germs and the literal time homotopy
are conclusions, never successful family or immersion premises. -/
def maskedParallelFamilyTarget : Prop :=
  ∀ (cap : ℂ → X) (_hc : ContMDiff IPlane JFour ∞ cap)
    (P : IsolatedDoublePointPacket cap sourceDisk)
    (G : CompatiblePlumbingData cap sourceDisk P)
    (χ : ℂ → ℝ) (_hχ : ContDiff ℝ ∞ χ)
    (_hχrange : ∀ z : ℂ,χ z∈Icc (0:ℝ) 1)
    (_hχsupport : tsupport χ⊆G.Omega),
    maskedParallel G χ 0=cap ∧
    ContMDiffOn (IPlane.prod IPlane) JFour ∞
      (fun p : ℂ × ℂ => maskedParallel G χ p.2 p.1)
      (univ ×ˢ ball (0:ℂ) G.rho) ∧
    (∀ (v : ℂ),v∈ball (0:ℂ) G.rho →
      ContMDiff IPlane JFour ∞ (maskedParallel G χ v) ∧
      ∀ z∈sourceDisk,Injective (mfderiv IPlane JFour (maskedParallel G χ v) z)) ∧
    ∀ (V : Set ℂ),IsOpen V → EqOn χ (fun _=>0) V →
      (∀ (v z : ℂ),z∈V → maskedParallel G χ v =ᶠ[𝓝 z] cap) ∧
      ∀ (v : ℂ),v∈ball (0:ℂ) G.rho →
        ∃ H : C(unitInterval × ℂ,X),
          (∀ z : ℂ,H (0,z)=cap z ∧ H (1,z)=maskedParallel G χ v z) ∧
          (∀ (t : unitInterval) (z : ℂ),H (t,z)=maskedParallel G χ ((t:ℝ) • v) z) ∧
          ∀ (t : unitInterval) (z : ℂ),z∈V → H (t,z)=cap z

#print axioms maskedParallelFamilyTarget
end Poincare4D.ActualSameGMixedHitContinuation

namespace Poincare4D.ActualSameGMixedHitContinuation
open ManifoldRelativeImmersion OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {P : IsolatedDoublePointPacket cap sourceDisk}

theorem maskedParallel_eq_H_on_Omega
    (G : CompatiblePlumbingData cap sourceDisk P) (χ : ℂ → ℝ)
    (v z : ℂ) (hz : z∈G.Omega) :
    maskedParallel G χ v z=G.H (z,χ z • v) := by
  classical
  by_cases h : χ z=0
  · simp [maskedParallel,h,G.zero z hz]
  · simp [maskedParallel,h]

theorem maskedParallel_zero
    (G : CompatiblePlumbingData cap sourceDisk P) (χ : ℂ → ℝ)
    (hsupport : tsupport χ⊆G.Omega) : maskedParallel G χ 0=cap := by
  classical
  funext z
  by_cases hz : χ z=0
  · simp [maskedParallel,hz]
  · have hΩ : z∈G.Omega := hsupport (subset_closure (show z∈Function.support χ from hz))
    simp [maskedParallel,hz,G.zero z hΩ]

theorem maskedParallel_normal_mem
    (G : CompatiblePlumbingData cap sourceDisk P) (χ : ℂ → ℝ)
    (hrange : ∀ z : ℂ,χ z∈Icc (0:ℝ) 1)
    (v : ℂ) (hv : v∈ball (0:ℂ) G.rho) (z : ℂ) :
    χ z • v∈ball (0:ℂ) G.rho := by
  have hχnorm : ‖χ z‖≤1 := by
    rw [Real.norm_of_nonneg (hrange z).1]
    exact (hrange z).2
  have hn : ‖χ z • v‖<G.rho := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right hχnorm (norm_nonneg v)).trans_lt
      (by simpa using hv)
  simpa using hn

theorem maskedParallel_germ_of_zero
    (G : CompatiblePlumbingData cap sourceDisk P) (χ : ℂ → ℝ)
    (V : Set ℂ) (hV : IsOpen V) (hzero : EqOn χ (fun _=>0) V)
    (v z : ℂ) (hz : z∈V) : maskedParallel G χ v =ᶠ[𝓝 z] cap := by
  filter_upwards [hV.mem_nhds hz] with y hy
  simp [maskedParallel,hzero hy]

theorem maskedParallel_joint_smooth
    (hc : ContMDiff IPlane JFour ∞ cap)
    (G : CompatiblePlumbingData cap sourceDisk P) (χ : ℂ → ℝ)
    (hχ : ContDiff ℝ ∞ χ)
    (hrange : ∀ z : ℂ,χ z∈Icc (0:ℝ) 1)
    (hsupport : tsupport χ⊆G.Omega) :
    ContMDiffOn (IPlane.prod IPlane) JFour ∞
      (fun p : ℂ × ℂ => maskedParallel G χ p.2 p.1)
      (univ ×ˢ ball (0:ℂ) G.rho) := by
  let θ : ℂ × ℂ → ℂ × ℂ := fun p=>(p.1,χ p.1 • p.2)
  have hχm : ContMDiff IPlane 𝓘(ℝ,ℝ) ∞ χ := hχ.contMDiff
  have hθ : ContMDiff (IPlane.prod IPlane) (IPlane.prod IPlane) ∞ θ :=
    contMDiff_fst.prodMk ((hχm.comp contMDiff_fst).smul contMDiff_snd)
  intro p hp
  by_cases hz : p.1∈G.Omega
  · have hθp : θ p∈G.Omega ×ˢ ball (0:ℂ) G.rho :=
      ⟨hz,maskedParallel_normal_mem G χ hrange p.2 hp.2 p.1⟩
    have hH:=G.smooth.contMDiffAt ((G.open_Omega.prod isOpen_ball).mem_nhds hθp)
    have hcomp:=hH.comp p (hθ p)
    have hEq : (fun q : ℂ × ℂ=>maskedParallel G χ q.2 q.1) =ᶠ[𝓝 p] G.H ∘ θ := by
      filter_upwards [(G.open_Omega.preimage continuous_fst).mem_nhds hz] with q hq
      exact maskedParallel_eq_H_on_Omega G χ q.2 q.1 hq
    exact (hcomp.congr_of_eventuallyEq hEq).contMDiffWithinAt
  · have hs : p.1∉tsupport χ := fun h=>hz (hsupport h)
    have hop : IsOpen ((fun q : ℂ × ℂ=>q.1) ⁻¹' (tsupport χ)ᶜ) :=
      isClosed_closure.isOpen_compl.preimage continuous_fst
    have hEq : (fun q : ℂ × ℂ=>maskedParallel G χ q.2 q.1) =ᶠ[𝓝 p] cap ∘ Prod.fst := by
      filter_upwards [hop.mem_nhds hs] with q hq
      have h0 : χ q.1=0 := by
        by_contra hn
        exact hq (subset_closure (show q.1∈Function.support χ from hn))
      simp [maskedParallel,h0]
    exact (((hc.comp contMDiff_fst).contMDiffAt).congr_of_eventuallyEq hEq).contMDiffWithinAt

#print axioms maskedParallel_zero
#print axioms maskedParallel_germ_of_zero
#print axioms maskedParallel_joint_smooth
end Poincare4D.ActualSameGMixedHitContinuation

namespace Poincare4D.ActualSameGMixedHitContinuation
open ManifoldRelativeImmersion OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {P : IsolatedDoublePointPacket cap sourceDisk}

theorem maskedParallel_smooth
    (hc : ContMDiff IPlane JFour ∞ cap)
    (G : CompatiblePlumbingData cap sourceDisk P) (χ : ℂ → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hrange : ∀ z : ℂ,χ z∈Icc (0:ℝ) 1)
    (hsupport : tsupport χ⊆G.Omega)
    (v : ℂ) (hv : v∈ball (0:ℂ) G.rho) :
    ContMDiff IPlane JFour ∞ (maskedParallel G χ v) := by
  intro z
  have hj:=maskedParallel_joint_smooth hc G χ hχ hrange hsupport
  have ha : ContMDiffAt (IPlane.prod IPlane) JFour ∞
      (fun p : ℂ × ℂ=>maskedParallel G χ p.2 p.1) (z,v) :=
    hj.contMDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ z,hv⟩)
  exact ha.comp z (contMDiffAt_id.prodMk contMDiffAt_const)

/-- The actual graph has identity first coordinate. Its derivative is
injective, so the SAME G.rank gives rank without any perturbed immersion input. -/
theorem maskedParallel_rank
    (G : CompatiblePlumbingData cap sourceDisk P) (χ : ℂ → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hrange : ∀ z : ℂ,χ z∈Icc (0:ℝ) 1)
    (v : ℂ) (hv : v∈ball (0:ℂ) G.rho)
    (z : ℂ) (hz : z∈sourceDisk) :
    Injective (mfderiv IPlane JFour (maskedParallel G χ v) z) := by
  let ψ : ℂ → ℂ × ℂ := fun y=>(y,χ y • v)
  have hχm : ContMDiff IPlane 𝓘(ℝ,ℝ) ∞ χ := hχ.contMDiff
  have hχv : ContMDiff IPlane IPlane ∞ (fun y=>χ y • v) :=
    hχm.smul contMDiff_const
  have hψ : ContMDiff IPlane (IPlane.prod IPlane) ∞ ψ :=
    contMDiff_id.prodMk hχv
  have hψmd := (hψ z).mdifferentiableAt (by simp)
  have hgraphRank : Injective (mfderiv IPlane (IPlane.prod IPlane) ψ z) := by
    change Injective (mfderiv IPlane (IPlane.prod IPlane) (fun y=>(id y,χ y • v)) z)
    have hid : MDifferentiableAt IPlane IPlane (id : ℂ → ℂ) z := mdifferentiableAt_id
    have hvd : MDifferentiableAt IPlane IPlane (fun y=>χ y • v) z :=
      (hχv z).mdifferentiableAt (by simp)
    rw [mfderiv_prodMk hid hvd]
    intro a b hab
    have hfst:=congrArg Prod.fst hab
    change (mfderiv IPlane IPlane (id : ℂ → ℂ) z) a=
      (mfderiv IPlane IPlane (id : ℂ → ℂ) z) b at hfst
    rw [mfderiv_id] at hfst
    change a=b at hfst
    exact hfst
  have hpoint : ψ z∈G.Omega ×ˢ ball (0:ℂ) G.rho :=
    ⟨G.source_sub hz,maskedParallel_normal_mem G χ hrange v hv z⟩
  have hH:=G.smooth.contMDiffAt ((G.open_Omega.prod isOpen_ball).mem_nhds hpoint)
  have hcompRank : Injective (mfderiv IPlane JFour (G.H ∘ ψ) z) := by
    rw [mfderiv_comp z (hH.mdifferentiableAt (by simp)) hψmd]
    exact (G.rank (ψ z) hpoint).comp hgraphRank
  have hEq : maskedParallel G χ v =ᶠ[𝓝 z] G.H ∘ ψ := by
    filter_upwards [G.open_Omega.mem_nhds (G.source_sub hz)] with y hy
    exact maskedParallel_eq_H_on_Omega G χ v y hy
  rw [hEq.mfderiv_eq]
  exact (tangentSpaceCast JFour _ _).injective.comp hcompRank

/-- Literal all-source homotopy, at every point equal to the SAME masked
family at t*v, with the entire zero-mask open set fixed for every time. -/
theorem maskedParallel_homotopy
    (hc : ContMDiff IPlane JFour ∞ cap)
    (G : CompatiblePlumbingData cap sourceDisk P) (χ : ℂ → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hrange : ∀ z : ℂ,χ z∈Icc (0:ℝ) 1)
    (hsupport : tsupport χ⊆G.Omega)
    (V : Set ℂ) (_hV : IsOpen V) (hzero : EqOn χ (fun _=>0) V)
    (v : ℂ) (hv : v∈ball (0:ℂ) G.rho) :
    ∃ H : C(unitInterval × ℂ,X),
      (∀ z : ℂ,H (0,z)=cap z ∧ H (1,z)=maskedParallel G χ v z) ∧
      (∀ (t : unitInterval) (z : ℂ),H (t,z)=maskedParallel G χ ((t:ℝ) • v) z) ∧
      ∀ (t : unitInterval) (z : ℂ),z∈V → H (t,z)=cap z := by
  have htv (t : unitInterval) : (t:ℝ) • v∈ball (0:ℂ) G.rho :=
    maskedParallel_normal_mem G (fun _=>(t:ℝ)) (fun _=>t.property) v hv 0
  let φ : unitInterval × ℂ → ℂ × ℂ := fun p=>(p.2,(p.1:ℝ) • v)
  have ht : Continuous (fun p : unitInterval × ℂ=>(p.1:ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hφ : Continuous φ := continuous_snd.prodMk (ht.smul continuous_const)
  have hj:=maskedParallel_joint_smooth hc G χ hχ hrange hsupport
  have hmaps : ∀ p : unitInterval × ℂ,φ p∈univ ×ˢ ball (0:ℂ) G.rho :=
    fun p=>⟨mem_univ p.2,htv p.1⟩
  let H : C(unitInterval × ℂ,X) :=
    ⟨fun p=>maskedParallel G χ ((p.1:ℝ) • v) p.2,
      hj.continuousOn.comp_continuous hφ hmaps⟩
  refine ⟨H,?_,?_,?_⟩
  · intro z
    constructor
    · simpa [H] using congrFun (maskedParallel_zero G χ hsupport) z
    · simp [H]
  · intro t z
    rfl
  · intro t z hz
    change maskedParallel G χ ((t:ℝ) • v) z=cap z
    simp [maskedParallel,hzero hz]

theorem maskedParallelFamilyTarget_holds : maskedParallelFamilyTarget (X:=X) := by
  intro cap hc P G χ hχ hrange hsupport
  refine ⟨maskedParallel_zero G χ hsupport,
    maskedParallel_joint_smooth hc G χ hχ hrange hsupport,?_,?_⟩
  · intro v hv
    exact ⟨maskedParallel_smooth hc G χ hχ hrange hsupport v hv,
      fun z hz=>maskedParallel_rank G χ hχ hrange v hv z hz⟩
  · intro V hV hzero
    exact ⟨fun v z hz=>maskedParallel_germ_of_zero G χ V hV hzero v z hz,
      fun v hv=>maskedParallel_homotopy hc G χ hχ hrange hsupport V hV hzero v hv⟩

theorem actual_masked_parallel_family : maskedParallelFamilyTarget (X:=X) :=
  maskedParallelFamilyTarget_holds

#print axioms maskedParallel_rank
#print axioms maskedParallel_homotopy
#print axioms maskedParallelFamilyTarget_holds
#print axioms actual_masked_parallel_family
end Poincare4D.ActualSameGMixedHitContinuation
