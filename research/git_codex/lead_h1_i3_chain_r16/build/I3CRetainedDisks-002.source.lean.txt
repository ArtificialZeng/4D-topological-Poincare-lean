import I3CReduction

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3DiskSource
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- Keep the exact witness of the original disk producer. If all its points
have already been retained, its literal side paths give the terminal relations. -/
theorem markedRelations_of_retained_originalDisks {R : OriginalRealization U} {m b : ℕ}
    {X Y : Set (W U)} (hXY : X ⊆ Y) (A : Presentation X)
    (γ : ∀ i : Fin A.count, Path (A.mark i).left.val (A.mark i).right.val)
    (Δ : ∀ i, ((A.mark i).path.map (f := (Subtype.val : X → W U))
      continuous_subtype_val).Homotopy (γ i))
    (D : Fin A.count → C(ClosedDisk, W U))
    (hδ : ∀ i t, γ i t ∈ sideSet U (A.mark i).side)
    (hD : ∀ i z, D i (diskQuotient z) = Δ i z)
    (hY : ∀ i z, D i z ∈ Y) :
    MarkedRelations hXY A := by
  intro i
  let M := A.mark i
  have hΔY (z : I3DiskSource.Square) : Δ i z ∈ Y := hD i z ▸ hY i (diskQuotient z)
  have hγY (t : unitInterval) : γ i t ∈ Y := by
    have h := hΔY (1,t)
    change (Δ i).toFun (1,t) ∈ Y at h
    rwa [(Δ i).map_one_left] at h
  let δ : Path (intoSide M.side hXY M.left) (intoSide M.side hXY M.right) :=
    ⟨⟨fun t => ⟨γ i t,hγY t,hδ i t⟩,(γ i).continuous.subtype_mk _⟩,
      Subtype.ext (γ i).source,Subtype.ext (γ i).target⟩
  refine ⟨δ,⟨?_⟩⟩
  refine {
    toFun := fun z => ⟨Δ i z,hΔY z⟩
    continuous_toFun := (Δ i).continuous.subtype_mk _
    map_zero_left := fun t => Subtype.ext ((Δ i).map_zero_left t)
    map_one_left := fun t => Subtype.ext ((Δ i).map_one_left t)
    prop' := ?_ }
  intro t x hx
  exact Subtype.ext ((Δ i).prop' t x hx)

theorem terminalSites_of_old_relations {B X : Set (W U)} {N : NeatFrontier U X}
    (A : Presentation X) (hA : MarkedRelations (Subset.rfl : X ⊆ X) A) :
    TerminalSites B X N := by
  let S : Fin 0 → HandleSiteR2 X N .attach := fun i => Fin.elim0 i
  refine ⟨0,S,fun i => Fin.elim0 i, fun i => Fin.elim0 i,fun i => Fin.elim0 i,A,?_⟩
  exact markedRelations_mono (Subset.rfl : X ⊆ X) subset_union_left A hA

/-- The no-exchange branch really has zero preliminary moves. This statement
also handles a finite presentation with an empty marker family. -/
theorem terminal_route_of_old_relations {R : OriginalRealization U} (m b n : ℕ)
    {X : Set (W U)} {N : NeatFrontier U X}
    (hInv : InvUpTo 2 n X) (A : Presentation X)
    (hA : MarkedRelations (Subset.rfl : X ⊆ X) A) :
    ∃ b', b ≤ b' ∧ seqProg (stepW i3Allowed) (H1.band R m b') X N
      (fun Y NY => InvUpTo 2 n Y ∧ TerminalSites (H1.band R m b') Y NY) :=
  ⟨b,le_rfl,0,hInv,terminalSites_of_old_relations A hA⟩

end Poincare4D.H1.Handle.I3C
