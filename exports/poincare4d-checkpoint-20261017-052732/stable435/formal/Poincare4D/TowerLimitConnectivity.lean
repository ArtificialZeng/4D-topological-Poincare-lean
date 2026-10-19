import DifferentialGeometry.Topology.DirectLimit.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
Connectivity of the actual sequential open-embedding direct limit. Compact
maps are lifted continuously to an actual stage, and stage loop fillings are
mapped into the limit. No simply-connectedness, Euclidean model, CW structure,
or homotopy-type conclusion about the limit is assumed.
-/

noncomputable section

open Set Topology

namespace Poincare4D.TowerLimitConnectivity

universe u v

variable {A : ℕ → Type u} [∀ k, TopologicalSpace (A k)]
    (S : DifferentialGeometry.SeqSystem A)

/-- Every continuous map from a compact space into the actual direct limit
factors continuously through one actual stage. No separation axiom is needed. -/
theorem exists_continuousMap_stage_factor
    {K : Type v} [TopologicalSpace K] [CompactSpace K] (f : C(K, S.Lim)) :
    ∃ k : ℕ, ∃ g : C(K, A k), ∀ x, S.incl k (g x) = f x := by
  obtain ⟨k, hk⟩ := S.compact_subset_range (isCompact_range f.continuous)
  choose g hg using fun x : K => hk (mem_range_self x)
  have hcomp : S.incl k ∘ g = f := funext hg
  have hgcont : Continuous g :=
    (S.incl_isOpenEmb k).isEmbedding.continuous_iff.mpr (hcomp ▸ f.continuous)
  exact ⟨k, ⟨g, hgcont⟩, hg⟩

/-- Path connected stages give path connectedness of the actual limit by
moving two representatives to their common maximum stage. -/
theorem pathConnectedSpace_lim [∀ k, PathConnectedSpace (A k)] :
    PathConnectedSpace S.Lim := by
  refine ⟨⟨S.incl 0 (Classical.choice (PathConnectedSpace.nonempty (X := A 0)))⟩, ?_⟩
  intro x y
  obtain ⟨k, a, rfl⟩ := S.exists_incl_eq x
  obtain ⟨ℓ, b, rfl⟩ := S.exists_incl_eq y
  let p := PathConnectedSpace.somePath
    (S.map (le_max_left k ℓ) a) (S.map (le_max_right k ℓ) b)
  exact ⟨(p.map (S.continuous_incl (max k ℓ))).cast
    (S.incl_comp (le_max_left k ℓ) a).symm
    (S.incl_comp (le_max_right k ℓ) b).symm⟩

/-- A loop in the limit is null-homotopic if every stage loop becomes
null-homotopic after some actual later-stage inclusion. The returned homotopy
is obtained from a stage homotopy, with the original loop and basepoint. -/
theorem loop_nullhomotopic_of_eventually_nullhomotopic
    (hkill : ∀ k (a : A k) (p : Path a a),
      ∃ m : ℕ, ∃ h : k ≤ m,
        Path.Homotopic (p.map (S.isOpenEmb h).continuous) (Path.refl (S.map h a)))
    (x : S.Lim) (p : Path x x) : Path.Homotopic p (Path.refl x) := by
  obtain ⟨k, g, hg⟩ := exists_continuousMap_stage_factor S p.toContinuousMap
  have hend : g 1 = g 0 := by
    apply S.incl_injective k
    rw [hg, hg]
    exact p.target.trans p.source.symm
  let q : Path (g 0) (g 0) := ⟨g, rfl, hend⟩
  obtain ⟨m, hkm, hnull⟩ := hkill k (g 0) q
  have hx : x = S.incl m (S.map hkm (g 0)) := by
    rw [S.incl_comp, hg]
    exact p.source.symm
  have hnullLim := hnull.map ⟨S.incl m, S.continuous_incl m⟩
  have hpath : (((q.map (S.isOpenEmb hkm).continuous).map (S.continuous_incl m)).cast
      hx hx) = p := by
    ext t
    change S.incl m (S.map hkm (g t)) = p t
    rw [S.incl_comp]
    exact hg t
  have hrefl : (((Path.refl (S.map hkm (g 0))).map (S.continuous_incl m)).cast
      hx hx) = Path.refl x := by
    ext t
    exact hx.symm
  simpa only [hpath, hrefl] using hnullLim.pathCast hx hx

/-- Actual simply connectedness of the open-embedding direct limit from path
connected stages and eventual actual fillings of every stage loop. This is
a generic direct-limit theorem; no tower is asserted to satisfy its premise. -/
theorem simplyConnectedSpace_lim_of_eventually_nullhomotopic
    [∀ k, PathConnectedSpace (A k)]
    (hkill : ∀ k (a : A k) (p : Path a a),
      ∃ m : ℕ, ∃ h : k ≤ m,
        Path.Homotopic (p.map (S.isOpenEmb h).continuous) (Path.refl (S.map h a))) :
    SimplyConnectedSpace S.Lim := by
  exact simply_connected_iff_loops_nullhomotopic.mpr
    ⟨pathConnectedSpace_lim S, loop_nullhomotopic_of_eventually_nullhomotopic S hkill⟩

/-- It suffices that each actual successor bonding map kills all loops;
no statement about a hypothetical final Euclidean space is used. -/
theorem simplyConnectedSpace_lim_of_successor_nullhomotopic
    [∀ k, PathConnectedSpace (A k)]
    (hkill : ∀ k (a : A k) (p : Path a a),
      Path.Homotopic (p.map (S.isOpenEmb (Nat.le_succ k)).continuous)
        (Path.refl (S.map (Nat.le_succ k) a))) : SimplyConnectedSpace S.Lim := by
  exact simplyConnectedSpace_lim_of_eventually_nullhomotopic S
    (fun k a p => ⟨k + 1, Nat.le_succ k, hkill k a p⟩)

/-- A homotopy between included stage paths already occurs in an actual
later stage. Compactness of its square domain supplies the stage; injectivity
of the limit inclusion verifies every boundary and fixed-endpoint equation. -/
theorem exists_stage_homotopy_of_incl_homotopic
    {k : ℕ} {a b : A k} (p q : Path a b)
    (h : Path.Homotopic (p.map (S.continuous_incl k)) (q.map (S.continuous_incl k))) :
    ∃ m : ℕ, ∃ hkm : k ≤ m,
      Path.Homotopic (p.map (S.isOpenEmb hkm).continuous)
        (q.map (S.isOpenEmb hkm).continuous) := by
  obtain ⟨H⟩ := h
  obtain ⟨ℓ, g, hg⟩ := exists_continuousMap_stage_factor S H.toContinuousMap
  let m := max k ℓ
  let F : C(unitInterval × unitInterval, A m) :=
    ⟨S.map (le_max_right k ℓ) ∘ g, (S.isOpenEmb _).continuous.comp g.continuous⟩
  have hF (t) : S.incl m (F t) = H t := by
    change S.incl m (S.map (le_max_right k ℓ) (g t)) = H t
    rw [S.incl_comp]
    exact hg t
  refine ⟨m, le_max_left k ℓ, ⟨{
    toFun := F
    continuous_toFun := F.continuous
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_
  }⟩⟩
  · intro t
    apply S.incl_injective m
    change S.incl m (F (0, t)) = S.incl m (S.map (le_max_left k ℓ) (p t))
    rw [hF, S.incl_comp]
    exact H.map_zero_left t
  · intro t
    apply S.incl_injective m
    change S.incl m (F (1, t)) = S.incl m (S.map (le_max_left k ℓ) (q t))
    rw [hF, S.incl_comp]
    exact H.map_one_left t
  · intro t z hz
    apply S.incl_injective m
    change S.incl m (F (t, z)) = S.incl m (S.map (le_max_left k ℓ) (p z))
    rw [hF, S.incl_comp]
    exact H.prop' t z hz

/-- Under stage path connectedness, the eventual stage-loop filling condition
is exactly equivalent to simply connectedness of this actual direct limit. -/
theorem simplyConnectedSpace_lim_iff_eventually_nullhomotopic
    [∀ k, PathConnectedSpace (A k)] :
    SimplyConnectedSpace S.Lim ↔
      ∀ k (a : A k) (p : Path a a),
        ∃ m : ℕ, ∃ h : k ≤ m,
          Path.Homotopic (p.map (S.isOpenEmb h).continuous) (Path.refl (S.map h a)) := by
  constructor
  · intro hSC k a p
    let : SimplyConnectedSpace S.Lim := hSC
    have hnull : Path.Homotopic (p.map (S.continuous_incl k))
        ((Path.refl a).map (S.continuous_incl k)) :=
      SimplyConnectedSpace.paths_homotopic _ _
    obtain ⟨m, hkm, hm⟩ := exists_stage_homotopy_of_incl_homotopic S p (Path.refl a) hnull
    have hrefl : (Path.refl a).map (S.isOpenEmb hkm).continuous =
        Path.refl (S.map hkm a) := by ext t; rfl
    exact ⟨m, hkm, hrefl ▸ hm⟩
  · exact simplyConnectedSpace_lim_of_eventually_nullhomotopic S

end Poincare4D.TowerLimitConnectivity
