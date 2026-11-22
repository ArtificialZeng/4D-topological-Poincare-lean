import I5XFrontierPush
import I5XFiniteLoopFamily
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

noncomputable section
set_option autoImplicit false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

section Transport

variable {A : Type} [TopologicalSpace A]

local notation "Q" => Path.Homotopic.Quotient
local notation "qmk" => Path.Homotopic.Quotient.mk

/-- Tracks of a homotopy carry the exact free class of every marked loop. -/
theorem transport_mark_along_homotopy {e : C(A, A)}
    (H : (ContinuousMap.id A).Homotopy e) {a x : A} (γ : Path a a) (p : Path a x) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath ((H.evalAt a).symm.trans p)
      (FundamentalGroup.fromPath (qmk (γ.map e.continuous))) =
    FundamentalGroup.fundamentalGroupMulEquivOfPath p (FundamentalGroup.fromPath (qmk γ)) := by
  let t : Path a (e a) := H.evalAt a
  let γ' := γ.map e.continuous
  have hid : γ.map (ContinuousMap.id A).continuous = γ := by
    apply Path.ext
    rfl
  have hnat := Path.Homotopic.map_trans_evalAt H γ
  rw [hid] at hnat
  have hq : (qmk γ).trans (qmk t) = (qmk t).trans (qmk γ') :=
    Path.Homotopic.Quotient.eq.mpr hnat
  have hsym : (qmk (t.symm.trans p)).symm = (qmk p).symm.trans (qmk t) := by
    rw [← Path.Homotopic.Quotient.mk_symm, Path.trans_symm, Path.symm_symm,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  have ht : (qmk t).trans ((qmk γ').trans ((qmk t).symm.trans (qmk p))) =
      (qmk γ).trans (qmk p) := by
    rw [← Path.Homotopic.Quotient.trans_assoc (qmk t) (qmk γ'), ← hq]
    rw [Path.Homotopic.Quotient.trans_assoc (qmk γ),
      ← Path.Homotopic.Quotient.trans_assoc (qmk t) (qmk t).symm]
    simp
  change FundamentalGroup.fromPath
      ((qmk (t.symm.trans p)).symm.trans ((qmk γ').trans (qmk (t.symm.trans p)))) =
    FundamentalGroup.fromPath ((qmk p).symm.trans ((qmk γ).trans (qmk p)))
  rw [hsym, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, ht]

def LoopFamily.mapAlongHomotopy (G : LoopFamily A) {e : C(A, A)}
    (H : (ContinuousMap.id A).Homotopy e) : LoopFamily A where
  count := G.count
  base i := e (G.base i)
  loop i := (G.loop i).map e.continuous
  generates := by
    intro x
    apply eq_top_iff.mpr
    rw [← G.generates x]
    apply Subgroup.normalClosure_mono
    rintro g ⟨i, p, rfl⟩
    exact ⟨i, (H.evalAt (G.base i)).symm.trans p, transport_mark_along_homotopy H (G.loop i) p⟩

end Transport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

theorem interiorLoopFamilyTarget_holds : interiorLoopFamilyTarget U := by
  intro X N hK hFG
  let : CompactSpace (frontier X) := isCompact_iff_compactSpace.mp hK
  let : LocallyPathConnectedSpace (frontier X) := frontier_locallyPathConnected_of_compact N hK
  obtain ⟨G⟩ := nonempty_loopFamily_of_finitely_generated_basepoints hFG
  obtain ⟨e, ⟨H⟩, hI⟩ := exists_frontier_interior_homotopy N hK
  refine ⟨G.mapAlongHomotopy H, fun i t => ?_⟩
  exact hI (G.loop i t)

end Poincare4D.H1.Handle.I5X
