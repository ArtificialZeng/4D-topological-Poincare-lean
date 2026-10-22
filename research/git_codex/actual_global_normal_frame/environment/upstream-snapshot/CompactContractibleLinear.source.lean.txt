import LinearBundleIso

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Bundle Set Function Filter Topology unitInterval
open scoped Classical
namespace Poincare4D.CompactContractibleLinearBundle

/-- An actual global linear trivialization of the original vector bundle.
The terminal fibre is identified by an actual linear atlas coordinate. -/
theorem exists_global_linear_trivialization
    (B : Type*) [TopologicalSpace B] [CompactSpace B] [T2Space B]
    [ContractibleSpace B] (E : B → Type*)
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℝ ℂ E] :
    ∃ e : Trivialization ℂ (π ℂ E), e.baseSet = univ ∧ e.IsLinear ℝ := by
  obtain ⟨b₀,H⟩ := id_nullhomotopic B
  obtain ⟨e,he⟩ := linear_pullback_iso E H
  let L := (trivializationAt ℂ E b₀).continuousLinearEquivAt ℝ b₀
    (FiberBundle.mem_baseSet_trivializationAt ℂ E b₀)
  let h : TotalSpace ℂ E ≃ₜ B × ℂ :=
    (ContinuousBundleIso.pullbackHomeomorph (F := ℂ) (E := E) (Homeomorph.refl B)).symm.toHomeomorph
      |>.trans e.toHomeomorph
      |>.trans (ContinuousBundleIso.pullbackConstIsoTrivial (F := ℂ) (E := E) (B' := B) b₀).toHomeomorph
      |>.trans (Trivial.homeomorphProd B (E b₀))
      |>.trans (Homeomorph.prodCongr (Homeomorph.refl B) L.toHomeomorph)
  have hproj : ∀ x, (h x).1 = x.proj := by intro x; rfl
  let T : Trivialization ℂ (π ℂ E) := {
    toOpenPartialHomeomorph := h.toOpenPartialHomeomorph
    baseSet := univ
    open_baseSet := isOpen_univ
    source_eq := by simp
    target_eq := by simp
    proj_toFun := fun x _ => hproj x }
  refine ⟨T,rfl,?_⟩
  constructor
  intro b _
  change IsLinearMap ℝ (fun v : E b => L (e b v))
  exact (L.toLinearMap.comp ((he b).mk' (e b))).isLinear

/-- The unchanged raw target: no successful strip or transport is assumed. -/
theorem compactContractibleLinearTarget_holds : compactContractibleLinearTarget := by
  intro B _ _ _ _ E _ _ _ _ _ _
  exact exists_global_linear_trivialization B E

#print axioms compactContractibleLinearTarget_holds
end Poincare4D.CompactContractibleLinearBundle
