import GlobalAssembly
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualGlobalSourceNormalization
open ActualGlobalPlumbingCompatibility ActualGlobalPlumbingPasting ActualSupportedPlumbingIsotopy
open ActualTriangularPlumbingIsotopy ManifoldRelativeImmersion OriginalRawGenericWhitneyFilling
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket d S}

theorem actual_local_witnesses (G : CompatiblePlumbingData d S P) :
    ∃ ε > 0, ∃ N : ∀ k : BranchLabel P,
      SourceNormalization (branchChange G k) (originalRoom G) ε,
      ∀ k t, t ∈ Icc (0:ℝ) 1 → ∀ p, p ∈ (N k).V →
        G.H (shift (branchCenter k) ((N k).Psi t p)) =
          branchMap P k (triangularPath (branchChange G k) t p) := by
  classical
  obtain ⟨ε,hε,h⟩ := rawActualGSupportedConsumer X d S P G
  choose NL NR hL hR eL eR using h
  let N : ∀ k : BranchLabel P, SourceNormalization (branchChange G k) (originalRoom G) ε :=
    fun k => match k with
      | (i,false) => NL i
      | (i,true) => NR i
  refine ⟨ε,hε,N,?_⟩
  rintro ⟨i,b⟩ t ht p hp
  cases b
  · exact hL i t ht p hp
  · exact hR i t ht p hp

theorem actual_global_assembly (G : CompatiblePlumbingData d S P) :
    ∃ ε > 0, ∃ N : ∀ k : BranchLabel P,
      SourceNormalization (branchChange G k) (originalRoom G) ε,
      ∃ A : SourceAssembly G ε N,
        A = assemble G ε N ∧
        (∀ k t, t ∈ Icc (0:ℝ) 1 → ∀ p, p ∈ (N k).V →
          G.H (shift (branchCenter k) ((N k).Psi t p)) =
            branchMap P k (triangularPath (branchChange G k) t p)) := by
  obtain ⟨ε,hε,N,hN⟩ := actual_local_witnesses G
  exact ⟨ε,hε,N,assemble G ε N,rfl,hN⟩
end Poincare4D.ActualGlobalSourceNormalization
