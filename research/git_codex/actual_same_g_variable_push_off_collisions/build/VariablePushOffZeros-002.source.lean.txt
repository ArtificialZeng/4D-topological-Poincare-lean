import VariablePushOffTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGVariablePushOffCollisions
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualSameGGlobalPushOff ActualSameGPushOffCells

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket cap S}
  {G : CompatiblePlumbingData cap S P} {D : SameGGlobalPushOffData G}
  {h : ℂ → ℂ} {δ : ℂ}

/-- The primitive whole-foot conditions include the original endpoints. -/
theorem field_left_endpoint (A : VariableFieldConstraints D h δ) (i : P.representatives) :
    h i.val.val.1 = δ := by
  simpa only [add_zero] using A.left_constant i 0 (mem_closedBall_self G.delta_pos.le)

theorem field_right_endpoint (A : VariableFieldConstraints D h δ) (i : P.representatives) :
    h i.val.val.2 = δ := by
  simpa only [add_zero] using A.right_constant i 0 (mem_closedBall_self G.delta_pos.le)

/-- Completeness of the ORIGINAL representative orbits excludes all hidden
original source identifications at a zero. Neither cap injectivity nor
clean zero images are an input. -/
theorem field_at_self_pair_first (A : VariableFieldConstraints D h δ)
    (z u : ℂ) (hz : z ∈ S) (hu : u ∈ S) (hne : z ≠ u) (he : cap z = cap u) :
    h z = δ := by
  let p : selfPairs cap S := ⟨(z,u),hz,hu,hne,he⟩
  rcases (P.representative_orbits p).1 with hp | hp
  · let i : P.representatives := ⟨p,hp⟩
    exact field_left_endpoint A i
  · let i : P.representatives := ⟨P.mate p,hp⟩
    have hsecond : i.val.val.2 = z := congrArg Prod.snd (P.mate_swap p)
    simpa only [hsecond] using field_right_endpoint A i

/-- A zero has exactly one original cap preimage on the ENTIRE S. -/
theorem zero_source_original_unique (A : VariableFieldConstraints D h δ)
    (z : ℂ) (hz : z ∈ zeroSource S h) (u : ℂ) (hu : u ∈ S)
    (he : cap u = cap z) : u = z := by
  by_contra hne
  have hδ := field_at_self_pair_first A z u hz.1 hu (fun heq : z = u => hne heq.symm) he.symm
  exact A.delta_nonzero (hδ.symm.trans hz.2)

theorem zero_cap_injective (A : VariableFieldConstraints D h δ) :
    InjOn cap (zeroSource S h) := by
  intro z hz u hu he
  exact zero_source_original_unique A u hu z hz.1 he

end Poincare4D.ActualSameGVariablePushOffCollisions
#print axioms Poincare4D.ActualSameGVariablePushOffCollisions.field_at_self_pair_first
#print axioms Poincare4D.ActualSameGVariablePushOffCollisions.zero_source_original_unique
#print axioms Poincare4D.ActualSameGVariablePushOffCollisions.zero_cap_injective
