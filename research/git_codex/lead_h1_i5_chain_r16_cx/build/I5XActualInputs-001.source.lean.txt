import I5XAssembly
import HNFCFinal

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

theorem TradeMove.result_nonempty {B X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    (M : TradeMove B X N mode) : Nonempty M.Result := by
  apply handleNeatTargetR2_holds mode X N 1 M.sites
  · intro i j h
    exact (h (Subsingleton.elim _ _)).elim
  · exact M.open_support
  · intro i
    exact M.contains_core

/-- The actual starting rank family, pending the initial relative disk supply. -/
theorem actual_disk_family_of_initial (R : OriginalRealization U)
    (hDisks : interiorInitialDiskFamilyTarget U) (m h : ℕ)
    (X : Set (W U)) (N : NeatFrontier U X) (hX : IsClosed X)
    (hdeep : X ⊆ {w | R.inputs.level (m + 1) < R.function w})
    (hup : {w | R.inputs.level h ≤ R.function w} ⊆ X) :
    ∃ b, h ≤ b ∧ Nonempty (DiskFamily (band R m b) X N) := by
  have hK := H1I2.frontier_compact_of_upper_tail R h hup
  obtain ⟨G, hG⟩ := interiorLoopFamilyTarget_holds X N hK (compactFrontierFGTarget_holds X N hK)
  obtain ⟨b, hb, F, hF⟩ := ambientContractionsTarget_holds R m h X hX hdeep G
  obtain ⟨D, _⟩ := initialDiskFamilyTarget_of_interior hDisks
    (band R m b) X (isOpen_band R m b) N G hG (fun i => ⟨F i, hF i⟩)
  exact ⟨b, hb, ⟨D⟩⟩

end Poincare4D.H1.Handle.I5X
