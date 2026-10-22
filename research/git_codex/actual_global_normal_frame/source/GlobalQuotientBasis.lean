import GlobalNormalFrameTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Set Function Metric Bundle Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualGlobalNormalFrame
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open CompactContractibleLinearBundle
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Inverse global linear coordinates transport the fixed real complex basis.
The section continuity is proved in the CANONICAL quotient total topology. -/
theorem continuous_basis_from_global_trivialization (d : ℂ→X) (S : Set ℂ)
    (B : ActualNormalBundle d S)
    (e : Trivialization ℂ (π ℂ (NormalFiber d S)))
    (he : e.baseSet=univ) (hlin : e.IsLinear ℝ) :
    ∃ b : ∀ z : S, Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z),
      (∀ z i, e ⟨z,b z i⟩=(z,Complex.basisOneI i)) ∧
      (∀ i, Continuous (fun z : S=> (⟨z,b z i⟩ : NormalTotal d S))) := by
  letI := B.fiberBundle
  letI := B.vectorBundle
  letI := hlin
  have hz : ∀ z : S, z∈e.baseSet := by intro z; rw [he]; trivial
  let b : ∀ z : S, Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z) :=
    fun z=>Complex.basisOneI.map (e.continuousLinearEquivAt ℝ z (hz z)).symm.toLinearEquiv
  have hb : ∀ z i, b z i=(e.continuousLinearEquivAt ℝ z (hz z)).symm (Complex.basisOneI i) := by
    intro z i
    rfl
  refine ⟨b,?_,?_⟩
  · intro z i
    rw [hb,e.apply_eq_prod_continuousLinearEquivAt ℝ z (hz z)]
    simp only [ContinuousLinearEquiv.apply_symm_apply]
  · intro i
    have hc : ContinuousOn
        (fun z : S=>e.toOpenPartialHomeomorph.symm (z,Complex.basisOneI i)) e.baseSet :=
      e.continuousOn_invFun.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun z hz=>e.mem_target.mpr hz)
    have hcu : Continuous (fun z : S=>e.toOpenPartialHomeomorph.symm (z,Complex.basisOneI i)) :=
      continuousOn_univ.mp (by simpa only [he] using hc)
    apply hcu.congr
    intro z
    rw [e.symm_apply_eq_mk_continuousLinearEquivAt_symm (R:=ℝ) z (hz z)]
    exact congrArg (fun q=> (⟨z,q⟩ : NormalTotal d S)) (hb z i).symm

/-- Construct the actual quotient bundle, then use the genuine compact
contractible LINEAR bundle producer, not a topological product assumption. -/
theorem globalQuotientBasisTarget_holds : globalQuotientBasisTarget := by
  intro X _ _ _ _ d hd S hS _ himm hint
  obtain ⟨B⟩ := actualNormalBundleTarget_holds X d hd S hS himm hint
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  letI := B.fiberBundle
  letI := B.vectorBundle
  obtain ⟨e,he,hlin⟩ := compactContractibleLinearTarget_holds S (NormalFiber d S)
  obtain ⟨b,hcoord,hcont⟩ := continuous_basis_from_global_trivialization d S B e he hlin
  exact ⟨B,e,he,hlin,b,hcoord,hcont⟩

end Poincare4D.ActualGlobalNormalFrame
