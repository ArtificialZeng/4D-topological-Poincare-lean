import NativeSourceAdapter
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
open scoped ContDiff Manifold
namespace Poincare4D.ActualGlobalSourceNormalization
open ActualGlobalPlumbingCompatibility ActualGlobalPlumbingPasting ActualSupportedPlumbingIsotopy
open ActualTriangularPlumbingIsotopy ManifoldRelativeImmersion OriginalRawGenericWhitneyFilling
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket d S}
  {G : CompatiblePlumbingData d S P} {ε : ℝ}
  {N : ∀ k : BranchLabel P, SourceNormalization (branchChange G k) (originalRoom G) ε}

theorem moved_smooth (A : SourceAssembly G ε N) (t : ℝ) :
    ContMDiffOn (IPlane.prod IPlane) JFour ∞ (movedMap G A.K t) (originalDomain G) :=
  G.smooth.comp (diffeo_product_smooth (A.K t)).contMDiffOn (A.preserves t).1

theorem moved_rank (A : SourceAssembly G ε N) (t : ℝ) (p : Ambient)
    (hp : p ∈ originalDomain G) :
    Injective (mfderiv (IPlane.prod IPlane) JFour (movedMap G A.K t) p) := by
  have hGp : A.K t p ∈ originalDomain G := (A.preserves t).1 hp
  have hG : MDifferentiableAt (IPlane.prod IPlane) JFour G.H (A.K t p) :=
    (G.smooth.contMDiffAt ((G.open_Omega.prod isOpen_ball).mem_nhds hGp)).mdifferentiableAt (by simp)
  have hK : MDifferentiableAt (IPlane.prod IPlane) (IPlane.prod IPlane) (A.K t) p :=
    (diffeo_product_smooth (A.K t)).mdifferentiableAt (by simp)
  change Injective (mfderiv (IPlane.prod IPlane) JFour (G.H ∘ A.K t) p)
  rw [mfderiv_comp p hG hK]
  exact (G.rank _ hGp).comp (diffeo_product_rank (A.K t) p)

def upgrade (A : SourceAssembly G ε N)
    (hN : ∀ k t, t ∈ Icc (0:ℝ) 1 → ∀ p, p ∈ (N k).V →
      G.H (shift (branchCenter k) ((N k).Psi t p)) =
        branchMap P k (triangularPath (branchChange G k) t p)) : GlobalNormalization G ε N := by
  have hb : ∀ k t, t ∈ Icc (0:ℝ) 1 → ∀ p, p ∈ (N k).V →
      movedMap G A.K t (shift (branchCenter k) p) =
        branchMap P k (triangularPath (branchChange G k) t p) := by
    intro k t ht p hp
    change G.H (A.K t (shift (branchCenter k) p)) = _
    rw [A.room_eq k t p ((N k).V_sub hp)]
    exact hN k t ht p hp
  refine
    { toSourceAssembly := A
      moved_smooth := moved_smooth A
      moved_rank := moved_rank A
      moved_axis := ?_
      moved_frontier := ?_
      branch_eq := hb
      endpoint := ?_ }
  · intro t z hz
    change G.H (A.K t (z,0)) = d z
    rw [(A.axis t z).1]
    exact G.zero z hz
  · intro t z hz w
    change G.H (A.K t (z,w)) = G.H (z,w)
    rw [(A.frontier_fixed t z hz w).1]
  · intro k p hp
    rw [hb k 1 ⟨by norm_num,le_rfl⟩ p ((N k).core_sub hp)]
    exact congrArg (branchMap P k) (triangularPath_after_formula (branchChange G k) 1 le_rfl p.1 p.2)

theorem actualGlobalSourceNormalizationTarget_holds : actualGlobalSourceNormalizationTarget := by
  intro X _ _ _ _ d S P G
  obtain ⟨ε,hε,N,hN⟩ := actual_local_witnesses G
  exact ⟨ε,hε,N,⟨upgrade (assemble G ε N) hN⟩⟩
end Poincare4D.ActualGlobalSourceNormalization
