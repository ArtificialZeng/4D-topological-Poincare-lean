import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.Clopen

/-!
# Compact-hole frontiers

Let `X` be a locally connected topological space.  For an open set `U` and a
point `x ∈ U`, the frontier of the connected component of `x` in `U` is
contained in the complement of `U` (the component is clopen inside `U`).

If moreover `X` is connected and `K` is a nonempty closed set with
`x ∈ Kᶜ`, then the frontier of the component of `x` in `Kᶜ` meets `K`.

Finally, if `L` is closed and `K ⊆ interior L`, then any component of `Kᶜ`
which is not contained in `L` actually meets the frontier of `L`.

These are the frontier facts needed when absorbing relatively compact
complementary components in the first end improvement.
-/

namespace Poincare4D.CompactHoleFrontier

variable {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]

/-- The frontier of the connected component in an open set `U` of a point of
`U` is contained in the complement of `U`. -/
theorem frontier_connectedComponentIn_subset_compl
    {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    frontier (connectedComponentIn U x) ⊆ Uᶜ := by
  intro y hy
  have hycl : y ∈ closure (connectedComponentIn U x) := hy.1
  have hynint : y ∉ interior (connectedComponentIn U x) := hy.2
  intro hyU
  have hCopen : IsOpen (connectedComponentIn U x) := hU.connectedComponentIn
  have hDopen : IsOpen (connectedComponentIn U y) := hU.connectedComponentIn
  have hyD : y ∈ connectedComponentIn U y := mem_connectedComponentIn hyU
  have hne : (connectedComponentIn U y ∩ connectedComponentIn U x).Nonempty :=
    (mem_closure_iff_nhds.mp hycl) _ (hDopen.mem_nhds hyD)
  rcases hne with ⟨z, hzD, hzC⟩
  have hD : connectedComponentIn U y = connectedComponentIn U z :=
    connectedComponentIn_eq hzD
  have hC : connectedComponentIn U x = connectedComponentIn U z :=
    connectedComponentIn_eq hzC
  have hyC : y ∈ connectedComponentIn U x := by
    rw [hC, ← hD]
    exact hyD
  have hyint : y ∈ interior (connectedComponentIn U x) := by
    rw [hCopen.interior_eq]
    exact hyC
  exact hynint hyint

/-- In a connected locally connected space, the frontier of the component in
the complement of a nonempty closed set `K` meets `K`. -/
theorem component_frontier_meets_closed [ConnectedSpace X]
    {K : Set X} (hK : IsClosed K) (hKn : K.Nonempty)
    {x : X} (hx : x ∈ Kᶜ) :
    (frontier (connectedComponentIn Kᶜ x) ∩ K).Nonempty := by
  have hKopen : IsOpen Kᶜ := hK.isOpen_compl
  have hsub : frontier (connectedComponentIn Kᶜ x) ⊆ K := by
    simpa using frontier_connectedComponentIn_subset_compl hKopen hx
  have hne : (frontier (connectedComponentIn Kᶜ x)).Nonempty := by
    rw [nonempty_frontier_iff]
    refine ⟨⟨x, mem_connectedComponentIn hx⟩, ?_⟩
    intro hCuniv
    obtain ⟨k, hkK⟩ := hKn
    have hkC : k ∈ connectedComponentIn Kᶜ x := by
      rw [hCuniv]
      exact Set.mem_univ k
    exact (connectedComponentIn_subset Kᶜ x hkC) hkK
  simpa [Set.inter_eq_left.mpr hsub] using hne

/-- If `L` is closed and `K ⊆ interior L`, then a component of `Kᶜ` which is
not contained in `L` meets the frontier of `L`. -/
theorem component_meets_outer_frontier [ConnectedSpace X]
    {K L : Set X} (hK : IsClosed K) (hKn : K.Nonempty)
    (hL : IsClosed L) (hKL : K ⊆ interior L)
    {x : X} (hx : x ∈ Kᶜ)
    (hnot : ¬ connectedComponentIn Kᶜ x ⊆ L) :
    (connectedComponentIn Kᶜ x ∩ frontier L).Nonempty := by
  let C := connectedComponentIn Kᶜ x
  obtain ⟨z, hzCfr, hzK⟩ := component_frontier_meets_closed hK hKn hx
  have hzcl : z ∈ closure C := hzCfr.1
  have hzint : z ∈ interior L := hKL hzK
  have hCint : (C ∩ interior L).Nonempty := by
    have h : (interior L ∩ C).Nonempty :=
      (mem_closure_iff_nhds.mp hzcl) _ (isOpen_interior.mem_nhds hzint)
    simpa [Set.inter_comm] using h
  have hCout : (C ∩ Lᶜ).Nonempty := by
    rcases Set.not_subset.mp hnot with ⟨y, hyC, hyL⟩
    exact ⟨y, hyC, hyL⟩
  by_contra hno
  have hnotfr : ∀ y, y ∈ C → y ∉ frontier L := by
    intro y hyC hyfr
    exact hno ⟨y, hyC, hyfr⟩
  have hCsub : C ⊆ interior L ∪ Lᶜ := by
    intro y hyC
    by_cases hyL : y ∈ L
    · left
      by_contra hyint
      exact hnotfr y hyC ⟨subset_closure hyL, hyint⟩
    · exact Or.inr hyL
  have hpre : IsPreconnected C := isPreconnected_connectedComponentIn
  have hdisjInt : Disjoint (interior L) Lᶜ :=
    Set.disjoint_left.mpr fun y hyint hyL => hyL (interior_subset hyint)
  rcases hpre.subset_or_subset isOpen_interior hL.isOpen_compl hdisjInt hCsub with
    hsub | hsub
  · obtain ⟨y, hyC, hyL⟩ := hCout
    exact hyL (interior_subset (hsub hyC))
  · obtain ⟨y, hyC, hyint⟩ := hCint
    exact (hsub hyC) (interior_subset hyint)

end Poincare4D.CompactHoleFrontier
