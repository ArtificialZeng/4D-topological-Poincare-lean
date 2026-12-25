import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_ObligationV2_5D
import Submission.P4D.Poincare4DModern.DiffTop.GuidingArcChart4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Controlled block paths avoiding inactive cores. The enlargement only
depends on the prescribed shell constant, not on the widths of inactive
tubes. This is useful for choosing a stride before performing the rounds. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff

theorem exists_pathConnected_openSlab_avoiding_cores_4d
    {M κ : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (r : M → ℝ) (hr : Continuous r)
    (hrcompact : ∀ a b : ℝ, IsCompact (r ⁻¹' Icc a b))
    (C a b : ℝ) (hC : 0 ≤ C) (hp : HasControlledPaths r C)
    (core : κ → Set M)
    (hcoreCompact : ∀ j, IsCompact (core j))
    (hcoreTrace : ∀ j, IsSmooth2DTrace (core j))
    (hcoreNonempty : ∀ j, (core j).Nonempty)
    (hcoreDisj : Pairwise (Disjoint on core))
    (hcoreLF : LocallyFinite core)
    (S : Finset κ) (hS : S.Nonempty)
    (hactive : ∀ j ∈ S, core j ⊆ r ⁻¹' Ioo a b) :
    ∃ U_blk : Set M, IsOpen U_blk ∧ IsPathConnected U_blk ∧
      (∀ j ∈ S, core j ⊆ U_blk) ∧
      (∀ j ∉ S, Disjoint U_blk (core j)) ∧
      U_blk ⊆ r ⁻¹' Ioo (a - C - 1) (b + C + 1) := by
  classical
  let A := r ⁻¹' Ioo (a - C - 1) (b + C + 1)
  let Acl := r ⁻¹' Icc (a - C - 1) (b + C + 1)
  have hAcl : IsCompact Acl := hrcompact _ _
  have hAopen : IsOpen A := isOpen_Ioo.preimage hr
  have hA_sub : A ⊆ Acl := preimage_mono Ioo_subset_Icc_self
  let J₀ : Set κ := {j | (core j ∩ Acl).Nonempty}
  have hJ₀ : J₀.Finite := hcoreLF.finite_nonempty_inter_compact hAcl
  let J := hJ₀.toFinset.filter (fun j => j ∉ S)
  let Z := ⋃ j ∈ J, core j
  have hZclosed : IsClosed Z := isClosed_biUnion_finset fun j _ => (hcoreCompact j).isClosed
  have hZtrace : IsSmooth2DTrace Z := isSmooth2DTrace_biUnion_finset J fun j _ => hcoreTrace j
  have hJnot {j : κ} (hj : j ∈ J) : j ∉ S := (Finset.mem_filter.mp hj).2
  have hZ_avoid {j : κ} (hj : j ∈ S) {x : M} (hx : x ∈ core j) : x ∉ Z := by
    intro h
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp h
    have hne : j ≠ k := fun he => hJnot hk (he ▸ hj)
    exact Set.disjoint_left.mp (hcoreDisj hne) hx hxk
  have hActiveA {j : κ} (hj : j ∈ S) {x : M} (hx : x ∈ core j) : x ∈ A := by
    have hx' := hactive j hj hx
    change a < r x ∧ r x < b at hx'
    change a - C - 1 < r x ∧ r x < b + C + 1
    constructor <;> linarith [hx'.1, hx'.2]
  obtain ⟨j₀, hj₀⟩ := hS
  obtain ⟨base, hbase⟩ := hcoreNonempty j₀
  let V := A \ Z
  have hVopen : IsOpen V := hAopen.sdiff hZclosed
  have hbaseV : base ∈ V := ⟨hActiveA hj₀ hbase, hZ_avoid hj₀ hbase⟩
  letI : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace Euc4 M
  let U_blk := pathComponentIn V base
  refine ⟨U_blk, hVopen.pathComponentIn _, isPathConnected_pathComponentIn hbaseV, ?_, ?_, ?_⟩
  · intro j hj x hx
    by_cases hbx : base = x
    · subst x
      exact ⟨Path.refl base, fun t => hbaseV⟩
    · obtain ⟨p, hpr⟩ := hp base x
      have hb := hactive j₀ hj₀ hbase
      have hxa := hactive j hj hx
      have hpA : ∀ t : unitInterval, p t ∈ A := by
        intro t
        have h := hpr (mem_range_self t)
        change min (r base) (r x) - C ≤ r (p t) ∧ r (p t) ≤ max (r base) (r x) + C at h
        change a < r base ∧ r base < b at hb
        change a < r x ∧ r x < b at hxa
        change a - C - 1 < r (p t) ∧ r (p t) < b + C + 1
        constructor
        · linarith [lt_min hb.1 hxa.1, h.1]
        · linarith [max_lt hb.2 hxa.2, h.2]
      obtain ⟨γ, hγsm, hγ0, hγ1, hγV, _, _⟩ :=
        exists_smooth_embedded_arc_avoiding_2d_trace_4d hAopen hZclosed hZtrace
          hbx (hZ_avoid hj₀ hbase) (hZ_avoid hj hx) p hpA
      let q : Path base x :=
        { toFun := fun t => γ t.1
          continuous_toFun := continuousOn_iff_continuous_restrict.mp
            (hγsm.continuousOn.mono (by exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))
          source' := hγ0
          target' := hγ1 }
      refine ⟨q, fun t => ?_⟩
      exact hγV t.1 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  · intro j hj
    apply Set.disjoint_left.mpr
    intro x hx hxj
    have hxV := pathComponentIn_subset hx
    have hxA : x ∈ A := hxV.1
    have hj₀ : j ∈ J₀ := ⟨x, hxj, hA_sub hxA⟩
    have hjJ : j ∈ J := Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset hJ₀).mpr hj₀, hj⟩
    exact hxV.2 (mem_iUnion₂.mpr ⟨j, hjJ, hxj⟩)
  · exact pathComponentIn_subset.trans sdiff_subset

/-- A finite family of compact path-connected sets inside an open
path-connected set can be enclosed by one open path-connected region
with closure still contained in that open set. -/
theorem exists_connected_neighborhood_closure_of_finite_cores
    {M κ : Type} [MetricSpace M] [LocallyPathConnectedSpace M]
    {V : Set M} (hVopen : IsOpen V) (hVpath : IsPathConnected V)
    (core : κ → Set M) (S : Finset κ)
    (hcoreCompact : ∀ j ∈ S, IsCompact (core j))
    (hcorePath : ∀ j ∈ S, IsPathConnected (core j))
    (hcoreV : ∀ j ∈ S, core j ⊆ V) :
    ∃ U : Set M, IsOpen U ∧ IsPathConnected U ∧ closure U ⊆ V ∧
      ∀ j ∈ S, core j ⊆ U := by
  classical
  obtain ⟨base, hb⟩ := hVpath.nonempty
  have hcarrier : ∀ s : Finset κ, s ⊆ S →
      ∃ K : Set M, IsCompact K ∧ IsPathConnected K ∧ base ∈ K ∧ K ⊆ V ∧
        ∀ j ∈ s, core j ⊆ K := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨{base}, isCompact_singleton, isPathConnected_singleton base,
        mem_singleton base, singleton_subset_iff.mpr hb, fun _ hj => False.elim (by simpa using hj)⟩
    | insert j s hjs ih =>
      intro hsub
      have hjS := hsub (Finset.mem_insert_self _ _)
      obtain ⟨K, hKc, hKp, hbK, hKV, hKcores⟩ :=
        ih fun k hk => hsub (Finset.mem_insert_of_mem hk)
      obtain ⟨x, hx⟩ := (hcorePath j hjS).nonempty
      obtain ⟨p, hp⟩ := hVpath.joinedIn base hb x (hcoreV j hjS hx)
      let L := K ∪ Set.range p
      have hxL : x ∈ L := Or.inr ⟨1, p.target⟩
      have hbP : base ∈ Set.range p := ⟨0, p.source⟩
      have hLc : IsCompact L := hKc.union (isCompact_range p.continuous)
      letI : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.mp
        ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, le_rfl, by norm_num⟩)
      have hLp : IsPathConnected L :=
        hKp.union (isPathConnected_range p.continuous) ⟨base, hbK, hbP⟩
      refine ⟨L ∪ core j, hLc.union (hcoreCompact j hjS),
        hLp.union (hcorePath j hjS) ⟨x, hxL, hx⟩,
        Or.inl (Or.inl hbK), ?_, ?_⟩
      · rintro z ((hz | ⟨t, rfl⟩) | hz)
        · exact hKV hz
        · exact hp t
        · exact hcoreV j hjS hz
      · intro k hk z hz
        rcases Finset.mem_insert.mp hk with rfl | hks
        · exact Or.inr hz
        · exact Or.inl (Or.inl (hKcores k hks hz))
  obtain ⟨K, hKc, hKp, hbK, hKV, hKcores⟩ := hcarrier S (Finset.Subset.refl S)
  obtain ⟨ε, hε, hεV⟩ := hKc.exists_cthickening_subset_open hVopen hKV
  let W := Metric.thickening ε K
  let U := pathComponentIn W base
  have hWopen : IsOpen W := Metric.isOpen_thickening
  have hKW : K ⊆ W := Metric.self_subset_thickening hε _
  have hKU : K ⊆ U := hKp.subset_pathComponentIn hbK hKW
  have hcl : closure U ⊆ V :=
    (closure_mono pathComponentIn_subset).trans
      ((Metric.closure_thickening_subset_cthickening ε K).trans hεV)
  exact ⟨U, hWopen.pathComponentIn _, isPathConnected_pathComponentIn (hKW hbK), hcl,
    fun j hj => (hKcores j hj).trans hKU⟩

/-- A continuous radius-2 tube whose core lies in an open set can be
shrunk to a positive closed normal radius entirely in that open set. -/
theorem exists_scaledTube_range_subset_open
    {M : Type} [TopologicalSpace M]
    (T : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 → M)
    (hT : Continuous T) {U : Set M} (hU : IsOpen U)
    (hcore : ∀ θ : unitSphere 3, T (θ, ⟨0, mem_closedBall_self (by norm_num)⟩) ∈ U) :
    ∃ (ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 2),
      ∀ (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2),
        T (θ, ⟨ρ • w.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
          nlinarith [mem_closedBall_zero_iff.mp w.2, norm_nonneg w.1]⟩) ∈ U := by
  let z : Metric.closedBall (0 : Euc 2) 2 := ⟨0, mem_closedBall_self (by norm_num)⟩
  letI : CompactSpace (unitSphere 3) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  let K := Set.range (fun θ : unitSphere 3 => (θ, z))
  have hKc : IsCompact K := isCompact_range (continuous_id.prodMk continuous_const)
  have hKsub : K ⊆ T ⁻¹' U := by
    rintro _ ⟨θ, rfl⟩
    exact hcore θ
  obtain ⟨ε, hε, hεsub⟩ := hKc.exists_thickening_subset_open (hU.preimage hT) hKsub
  let ρ := min (1 / 2 : ℝ) (ε / 4)
  have hr : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hrle : ρ ≤ 1 / 2 := min_le_left _ _
  refine ⟨ρ, hr, hrle, fun θ w => hεsub ?_⟩
  apply Metric.mem_thickening_iff.mpr
  refine ⟨(θ, z), ⟨θ, rfl⟩, ?_⟩
  rw [Prod.dist_eq, dist_self, Subtype.dist_eq]
  change max 0 (dist (ρ • w.1) (0 : Euc 2)) < ε
  rw [dist_zero_right, max_eq_right (norm_nonneg _), norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hρe : ρ ≤ ε / 4 := min_le_right _ _
  nlinarith [mem_closedBall_zero_iff.mp w.2, norm_nonneg w.1]

#print axioms exists_pathConnected_openSlab_avoiding_cores_4d
#print axioms exists_connected_neighborhood_closure_of_finite_cores
#print axioms exists_scaledTube_range_subset_open

end Poincare4DModern.Outer
