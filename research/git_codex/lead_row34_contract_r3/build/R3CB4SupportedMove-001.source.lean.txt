import R3CB4WhitneyLoop
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

set_option autoImplicit false
open Set
open scoped ContinuousMap
namespace Poincare4D.Row34R3
open FiniteBranchingPlumbingTower (LevelTree)
open Thm51Rows34.R2 (Plane)

private theorem proper_of_agrees_off_compact {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] [CompactlyCoherentSpace Y]
    {f g : X → Y} (hf : IsProperMap f) (hg : Continuous g)
    {K : Set X} (hK : IsCompact K) (heq : Set.EqOn g f Kᶜ) : IsProperMap g := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hg, fun L hL => ?_⟩
  apply ((hf.isCompact_preimage hL).union hK).of_isClosed_subset (hL.isClosed.preimage hg)
  intro x hx
  by_cases hxK : x ∈ K
  · exact Or.inr hxK
  · apply Or.inl
    change f x ∈ L
    rw [← heq hxK]
    exact hx

/-- Compact support preserves properness on every slice of the actual
complement-valued move, including the joining time of a concatenation. -/
theorem SupportedCoreHomotopy.proper_slice {Q : LevelTree} {f g : C(Plane,Complement Q)}
    (H : SupportedCoreHomotopy f g) (hf : IsProperMap f) (t : unitInterval) :
    IsProperMap (fun z => H.track (t,z)) :=
  proper_of_agrees_off_compact hf (H.track.continuous.comp (continuous_const.prodMk continuous_id))
    H.compact (fun z hz => H.fixed t z hz)

theorem SupportedCoreHomotopy.proper_end {Q : LevelTree} {f g : C(Plane,Complement Q)}
    (H : SupportedCoreHomotopy f g) (hf : IsProperMap f) : IsProperMap g := by
  have hend : (fun z => H.track (1,z)) = g := funext H.track.map_one_left
  exact hend ▸ H.proper_slice hf 1

end Poincare4D.Row34R3
