import ARCEndpointMovedSeed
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

variable {X : Set (W U)} {A : ArcRequest X}

/-- Ambient projection for a real-parameter curve in the same stratum. -/
abbrev realAmbient (c : ℝ → St A) : ℝ → W U := fun t => (c t).val

private def seedLine : ℝ →L[ℝ] Disk 1 :=
  ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 0 1)

private theorem seedLine_eq (t : ℝ) : seedLine t = EuclideanSpace.single 0 t := by
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp [seedLine,EuclideanSpace.single]

private theorem seedLine_injective : Injective seedLine := by
  intro a b h
  have h' := congrArg (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) h
  simpa only [seedLine_eq,EuclideanSpace.proj,PiLp.proj_apply,EuclideanSpace.single,
    PiLp.single_apply,Pi.single_eq_same,ite_true] using h'

/-- An actual seed has a globally smooth ambient trace, with nonzero
manifold derivative at its prescribed terminal parameter. -/
theorem seedTrace_regular_end {N : NeatFrontier U X} (B : Seed N A) :
    ContMDiff 𝓘(ℝ) nativeModel ∞ (realAmbient (seedTrace B)) ∧
      mfderiv 𝓘(ℝ) nativeModel (realAmbient (seedTrace B)) 1 ≠ 0 := by
  have htrace : realAmbient (seedTrace B) = ambient B.core ∘ seedLine := by
    funext t
    change (B.core (EuclideanSpace.single 0 t)).val = (B.core (seedLine t)).val
    rw [seedLine_eq]
  have hs : ContMDiff 𝓘(ℝ) 𝓘(ℝ,Disk 1) ∞ seedLine := seedLine.contDiff.contMDiff
  rw [htrace]
  refine ⟨B.smooth.comp hs,?_⟩
  have hi : Injective (mfderiv 𝓘(ℝ) 𝓘(ℝ,Disk 1) seedLine 1) := by
    rw [mfderiv_eq_fderiv,seedLine.hasFDerivAt.fderiv]
    exact (NormedSpace.fromTangentSpace (seedLine 1)).symm.injective.comp
      (seedLine_injective.comp (NormedSpace.fromTangentSpace (1:ℝ)).injective)
  have hr : seedLine 1 = right := seedLine_eq 1
  have hj : Injective (mfderiv 𝓘(ℝ,Disk 1) nativeModel (ambient B.core) (seedLine 1)) := by
    rw [hr]
    exact B.immersion right (right_mem_seed_coreDom A)
  rw [mfderiv_comp 1 (B.smooth.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))]
  intro hz
  have hinj := hj.comp hi
  change Injective (⇑((mfderiv 𝓘(ℝ,Disk 1) nativeModel (ambient B.core) (seedLine 1)).comp
    (mfderiv 𝓘(ℝ) 𝓘(ℝ,Disk 1) seedLine 1))) at hinj
  rw [hz] at hinj
  have hne : (0:ℝ) ≠ 1 := zero_ne_one
  apply hne
  exact hinj (a₁ := (show TangentSpace 𝓘(ℝ) (1:ℝ) from (0:ℝ)))
    (a₂ := (show TangentSpace 𝓘(ℝ) (1:ℝ) from (1:ℝ))) rfl

/-- Start the supplied target axis at its prescribed tip and run it with
the required slope of one in the incoming parameter. -/
def targetEndTrace {N : NeatFrontier U X} (C : TargetCollar N A) (t : ℝ) : St A :=
  C.axis (3*C.ε + (1-t))

theorem targetEndTrace_tip {N : NeatFrontier U X} (C : TargetCollar N A) :
    targetEndTrace C 1 = C.axis (3*C.ε) := by simp [targetEndTrace]

/-- The ambient derivative of the supplied axis is nonzero because its
height derivative is one in the incoming parameter. -/
theorem targetEndTrace_regular {N : NeatFrontier U X} (C : TargetCollar N A) :
    ∃ J : Set ℝ, IsOpen J ∧ (1:ℝ) ∈ J ∧
      ContMDiffOn 𝓘(ℝ) nativeModel ∞ (realAmbient (targetEndTrace C)) J ∧
      mfderiv 𝓘(ℝ) nativeModel (realAmbient (targetEndTrace C)) 1 ≠ 0 := by
  let k : ℝ → ℝ := fun t => 3*C.ε + (1-t)
  have hk : ContDiff ℝ ∞ k := contDiff_const.add (contDiff_const.sub contDiff_id)
  let J := k ⁻¹' Ioo 0 (4*C.ε)
  have hJ : IsOpen J := isOpen_Ioo.preimage hk.continuous
  have h1 : (1:ℝ) ∈ J := by
    change k 1 ∈ Ioo 0 (4*C.ε)
    dsimp [k]
    constructor <;> linarith [C.positive]
  have hpair : ContDiff ℝ ∞ (fun t => ((0,k t) : EuclideanSpace ℝ (Fin C.dim) × ℝ)) :=
    contDiff_const.prodMk hk
  have htrace : ContMDiffOn 𝓘(ℝ) nativeModel ∞ (realAmbient (targetEndTrace C)) J := by
    apply C.smooth_inverse.comp hpair.contMDiff.contMDiffOn
    intro t ht
    have ht' : k t ∈ Ioo 0 (4*C.ε) := ht
    exact C.axis_in _ ⟨by linarith [ht'.1,C.positive],by linarith [ht'.2,C.positive]⟩
  refine ⟨J,hJ,h1,htrace,?_⟩
  let F := realAmbient (targetEndTrace C)
  let g : ℝ → ℝ := fun t => t + (N.c-3*C.ε-1)
  have hρ : N.ρ ∘ F =ᶠ[𝓝 (1:ℝ)] g := by
    filter_upwards [hJ.mem_nhds h1] with t ht
    have hkt : k t ∈ Ioo 0 (4*C.ε) := ht
    change N.ρ (C.chart.symm (0,k t)).val = g t
    rw [C.level _ ⟨hkt.1.le,hkt.2.le⟩]
    dsimp [k,g]
    ring
  have hD : HasFDerivAt g (ContinuousLinearMap.id ℝ ℝ) 1 :=
    (hasFDerivAt_id (1:ℝ)).add_const (N.c-3*C.ε-1)
  have hC := mfderiv_comp (I := 𝓘(ℝ)) (I' := nativeModel) (I'' := 𝓘(ℝ))
    (f := F) (g := N.ρ) 1 (N.smooth.mdifferentiableAt (by simp))
    ((htrace.contMDiffAt (hJ.mem_nhds h1)).mdifferentiableAt (by simp))
  change mfderiv 𝓘(ℝ) nativeModel F 1 ≠ 0
  intro hz
  rw [hz,ContinuousLinearMap.comp_zero] at hC
  have hzero : mfderiv 𝓘(ℝ) 𝓘(ℝ) g 1 = 0 := hρ.mfderiv_eq.symm.trans hC
  rw [mfderiv_eq_fderiv,hD.fderiv] at hzero
  have hh := DFunLike.congr_fun hzero (show TangentSpace 𝓘(ℝ) (1:ℝ) from (1:ℝ))
  exact one_ne_zero (show (1:ℝ) = 0 from hh)
end Poincare4D.H1.Handle.H1I2.ARCTransport
