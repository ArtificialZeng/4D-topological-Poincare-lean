import DifferentialGeometry.Topology.Manifold.PuncturedConnected

/-! The regular source of a connected surface remains connected after
removing the finite preimage of its normal double points. This supplies
the connectedness input in the geometric-dual meridian propagation. -/
noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.ComplementMeridians.RegularSourceConnected

/-- Finite punctures do not disconnect a connected boundaryless manifold
of real dimension at least two. The proof iterates actual open-submanifold
charts and the existing one-puncture theorem. -/
theorem finite_complement_pathConnected
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [ConnectedSpace N]
    (hdim : 1 < Module.rank ℝ E) {D : Set N} (hD : D.Finite) :
    IsPathConnected Dᶜ := by
  let : T1Space N := ChartedSpace.t1Space E N
  let : LocallyPathConnectedSpace N := ChartedSpace.locallyPathConnectedSpace E N
  let : PathConnectedSpace N := PathConnectedSpace.of_locallyPathConnectedSpace
  induction D, hD using Set.Finite.induction_on with
  | empty => simpa only [compl_empty] using (isPathConnected_univ : IsPathConnected (univ : Set N))
  | @insert a D ha hD ih =>
    let U : TopologicalSpace.Opens N := ⟨Dᶜ,hD.isClosed.isOpen_compl⟩
    let : ChartedSpace E U := TopologicalSpace.Opens.instChartedSpace U
    let : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp ih
    let p : U := ⟨a,ha⟩
    have hp := ChartedSpace.isPathConnected_compl_singleton (M := U) hdim p
    have he : Subtype.val '' ({p}ᶜ : Set U) = (insert a D)ᶜ := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩ hx
        rcases hx with hx|hx
        · exact hy (Subtype.ext hx)
        · exact y.property hx
      · intro hx
        have hxD : x ∉ D := fun h => hx (Or.inr h)
        refine ⟨⟨x,hxD⟩,?_,rfl⟩
        intro h
        exact hx (Or.inl (congrArg Subtype.val h))
    rw [← he]
    exact hp.image' continuous_subtype_val.continuousOn

end Poincare4D.ComplementMeridians.RegularSourceConnected
