import ActualRetainedComponentMaps

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualPhysicalForestConnectivity
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ActualFiniteBoundaryComponentSelection FiniteFibreForest

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U)
  {X : Type} [TopologicalSpace X] (e : C(X,CappedCylinder (U:Set P)))
  {m n : ℕ} (hmn : m ≤ n)
  [Finite (ConnectedComponents (physicalTrace R e n))]

/-- Reuse DS123's actual star forest of the SAME-deep-W component map, keeping
exactly the edges not already connected in the middle physical trace. -/
def retainedStarEdges : Finset
    (ConnectedComponents (physicalTrace R e n) × ConnectedComponents (physicalTrace R e n)) := by
  classical
  let _ : Fintype (ConnectedComponents (physicalTrace R e n)) := Fintype.ofFinite _
  exact (starEdges (physicalComponentToW R e n)).filter (fun edge =>
    physicalComponentToMiddle R e hmn edge.1 ≠
      physicalComponentToMiddle R e hmn edge.2)

/-- The discarded edges are discarded ONLY on equality of their actual
middle physical components. No converse implication to deep W is used. -/
theorem mem_retainedStarEdges (a b : ConnectedComponents (physicalTrace R e n)) :
    (a,b) ∈ retainedStarEdges R e hmn ↔
      (let _ : Fintype (ConnectedComponents (physicalTrace R e n)) := Fintype.ofFinite _;
        (a,b) ∈ starEdges (physicalComponentToW R e n)) ∧
      physicalComponentToMiddle R e hmn a ≠ physicalComponentToMiddle R e hmn b := by
  classical
  simp only [retainedStarEdges, Finset.mem_filter]

/-- Every retained edge remains a non-loop within ONE actual deep-W component. -/
theorem retainedStarEdges_spec (edge : ↑(retainedStarEdges R e hmn)) :
    edge.val.1 ≠ edge.val.2 ∧
      physicalComponentToW R e n edge.val.1 = physicalComponentToW R e n edge.val.2 := by
  classical
  let _ : Fintype (ConnectedComponents (physicalTrace R e n)) := Fintype.ofFinite _
  exact starEdges_spec ((mem_retainedStarEdges R e hmn _ _).mp edge.property).1

/-- Exact finite-edge consumer on an actual original-R trace. The supplied
endpoint paths are ONLY for retained finite star edges. All other paths,
including skipped middle-component edges and arbitrary points within deep
components, are produced internally from the genuine physical topology.
This is a one-way deep-to-middle connectivity result, NOT global π₀ injection. -/
theorem physical_forest_connectivity
    [LocallyPathConnectedSpace (physicalTrace R e n)]
    [LocallyPathConnectedSpace (physicalTrace R e m)]
    {T : Set X} (hT : physicalTrace R e m ⊆ T)
    (p q : ↑(retainedStarEdges R e hmn) → physicalTrace R e n)
    (hp : ∀ edge, ConnectedComponents.mk (p edge) = edge.val.1)
    (hq : ∀ edge, ConnectedComponents.mk (q edge) = edge.val.2)
    (hedge : ∀ edge, JoinedIn T (p edge).val (q edge).val)
    (x y : physicalTrace R e n)
    (hxy : physicalComponentToW R e n (ConnectedComponents.mk x) =
      physicalComponentToW R e n (ConnectedComponents.mk y)) :
    JoinedIn T x.val y.val := by
  classical
  let K := ConnectedComponents (physicalTrace R e n)
  let _ : Fintype K := Fintype.ofFinite K
  let w : K → ConnectedComponents (retainedSet R n) := physicalComponentToW R e n
  let b : K → ConnectedComponents (physicalTrace R e m) := physicalComponentToMiddle R e hmn
  have hdeepT : physicalTrace R e n ⊆ T := fun _ hz =>
    hT (original_retained_stage_antitone R hmn hz)
  have hclass : ∀ (u v : physicalTrace R e n),
      ConnectedComponents.mk u = ConnectedComponents.mk v → JoinedIn T u.val v.val := by
    intro u v huv
    exact ((joinedIn_iff_joined u.property v.property).mpr
      ((connectedComponent_eq_iff_joined u v).mp
        (ConnectedComponents.coe_eq_coe.mp huv))).mono hdeepT
  have hmiddle : ∀ (u v : physicalTrace R e n),
      b (ConnectedComponents.mk u) = b (ConnectedComponents.mk v) →
        JoinedIn T u.val v.val := by
    intro u v huv
    have hc : ConnectedComponents.mk (physicalToMiddle R e hmn u) =
        ConnectedComponents.mk (physicalToMiddle R e hmn v) := huv
    exact ((joinedIn_iff_joined (physicalToMiddle R e hmn u).property
      (physicalToMiddle R e hmn v).property).mpr
      ((connectedComponent_eq_iff_joined _ _).mp
        (ConnectedComponents.coe_eq_coe.mp hc))).mono hT
  have hstep : ∀ (a c : K), (a,c) ∈ starEdges w →
      ∀ (u v : physicalTrace R e n),
        ConnectedComponents.mk u = a → ConnectedComponents.mk v = c →
          JoinedIn T u.val v.val := by
    intro a c hac u v hu hv
    by_cases hbc : b a = b c
    · apply hmiddle u v
      simpa only [hu,hv] using hbc
    · let edge : ↑(retainedStarEdges R e hmn) :=
        ⟨(a,c), (mem_retainedStarEdges R e hmn a c).mpr ⟨hac,hbc⟩⟩
      exact (hclass u (p edge) (hu.trans (hp edge).symm)).trans
        ((hedge edge).trans (hclass (q edge) v ((hq edge).trans hv.symm)))
  have hclosure : ∀ (a c : K),
      Relation.EqvGen (fun a c => (a,c) ∈ starEdges w) a c →
      ∀ (u v : physicalTrace R e n),
        ConnectedComponents.mk u = a → ConnectedComponents.mk v = c →
          JoinedIn T u.val v.val := by
    intro a c hac
    induction hac with
    | rel a c hac => exact hstep a c hac
    | refl a =>
      intro u v hu hv
      exact hclass u v (hu.trans hv.symm)
    | symm a c _ ih =>
      intro u v hu hv
      exact (ih v u hv hu).symm
    | trans a b c _ _ ih₁ ih₂ =>
      intro u v hu hv
      obtain ⟨z,hz⟩ := ConnectedComponents.surjective_coe b
      exact (ih₁ u z hu hz).trans (ih₂ z v hz hv)
  exact hclosure _ _ ((eqvGen_starEdges_iff w _ _).mp hxy) x y rfl rfl

end Poincare4D.ActualPhysicalForestConnectivity
