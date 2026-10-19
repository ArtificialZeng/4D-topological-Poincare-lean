import Poincare4D.InfiniteLinearTower
import Poincare4D.TowerLimitConnectivity
import DifferentialGeometry.Topology.Homotopy.FreeLoopNullhomotopy

/-! The actual infinite linear quotient is simply connected, and every
map from a compact space into it is nullhomotopic. Factorization through
an open stage and the actual nullity of the next complete-stage map
construct the homotopies. No Euclidean or contractibility conclusion is
inferred from these compact-source statements. -/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.InfiniteActualTower

open Set Topology
open DifferentialGeometry.Topology
open scoped ContinuousMap

universe u

theorem wholeInclusion_nullhomotopic (sign : ℕ → Bool) (n : ℕ) :
    (wholeInclusion sign n).Nullhomotopic := by
  have hn := (FiniteActualTower.Linear.step_nullhomotopic sign n).comp_right
    (wholeInclusion sign (n + 1))
  have he : (wholeInclusion sign (n + 1)).comp
      (FiniteActualTower.Linear.step sign n) = wholeInclusion sign n := by
    ext x
    exact wholeInclusion_step sign n x
  rw [he] at hn
  exact hn

/-- Every compact-source map factors through a genuine open finite
piece and hence through a complete stage whose actual inclusion is null. -/
theorem compactMap_nullhomotopic (sign : ℕ → Bool)
    {K : Type u} [TopologicalSpace K] [CompactSpace K]
    (f : C(K, Limit sign)) : f.Nullhomotopic := by
  obtain ⟨n, g, hg⟩ := TowerLimitConnectivity.exists_continuousMap_stage_factor
    (system sign) f
  let g' : C(K, FiniteActualTower.Linear.Stage sign n) :=
    (⟨Subtype.val, continuous_subtype_val⟩ :
      C(OpenStage sign n, FiniteActualTower.Linear.Stage sign n)).comp g
  have he : (wholeInclusion sign n).comp g' = f := by
    ext x
    exact (wholeInclusion_restrict sign n (g x)).trans (hg x)
  rw [← he]
  exact (wholeInclusion_nullhomotopic sign n).comp_left g'

theorem pathConnectedSpace_limit (sign : ℕ → Bool) : PathConnectedSpace (Limit sign) := by
  refine ⟨⟨wholeInclusion sign 0 (FiniteActualTower.Linear.coreCircle sign 0 0)⟩, ?_⟩
  intro x y
  let f : C(Bool, Limit sign) :=
    ⟨fun b => if b then x else y, continuous_of_discreteTopology⟩
  obtain ⟨c, ⟨H⟩⟩ := compactMap_nullhomotopic sign f
  let p (b : Bool) : Path (f b) c :=
    ⟨⟨fun t => H (t, b), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      H.apply_zero b, H.apply_one b⟩
  exact ⟨(p true).trans (p false).symm⟩

/-- Freely nullhomotopic actual circle maps make every based loop null
by the reference circle/loop equivalence, with fixed endpoints. -/
theorem simplyConnectedSpace_limit (sign : ℕ → Bool) : SimplyConnectedSpace (Limit sign) := by
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨pathConnectedSpace_limit sign, ?_⟩
  intro x p
  exact (pathToCircle_nullhomotopic_iff p).mp
    (compactMap_nullhomotopic sign (pathToCircle p))

end Poincare4D.InfiniteActualTower
