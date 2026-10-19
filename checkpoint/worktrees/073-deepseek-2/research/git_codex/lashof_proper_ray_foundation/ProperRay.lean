import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Combinatorics.SimpleGraph.Ends.Defs
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Module.LocallyConvex
import DifferentialGeometry.Topology.PathConcatenation
import Mathlib.Tactic

/-! A proper continuous ray, before any local flatness or tube construction. -/
noncomputable section
open Set Filter Topology
namespace LashofProperRay

universe u v
variable {M : Type u} [TopologicalSpace M]

/-- The cover is produced from the original local topological assumptions. -/
theorem exists_precompact_pathConnected_cover
    [T2Space M] [LocallyCompactSpace M] [SigmaCompactSpace M]
    [LocallyPathConnectedSpace M] :
    ∃ (α : Type u) (U : α → Set M) (c : α → M),
      (∀ i, IsOpen (U i) ∧ c i ∈ U i ∧ IsPathConnected (U i) ∧
        IsCompact (closure (U i))) ∧
      (⋃ i, U i) = univ ∧ LocallyFinite U := by
  have hb (x : M) : (𝓝 x).HasBasis
      (fun U : Set M => IsOpen U ∧ x ∈ U ∧ IsPathConnected U ∧
        IsCompact (closure U)) id := by
    refine ⟨fun s => ⟨fun hs => ?_, ?_⟩⟩
    · obtain ⟨K, hK, hKs, hKc⟩ := local_compact_nhds hs
      obtain ⟨U, ⟨hU, hx, hpath⟩, hUK⟩ :=
        (isOpen_isPathConnected_basis x).mem_iff.mp (interior_mem_nhds.mpr hK)
      refine ⟨U, ⟨hU, hx, hpath, ?_⟩, hUK.trans (interior_subset.trans hKs)⟩
      exact hKc.of_isClosed_subset isClosed_closure
        (closure_minimal (hUK.trans interior_subset) hKc.isClosed)
    · rintro ⟨U, hp, hUs⟩
      exact mem_of_superset (hp.1.mem_nhds hp.2.1) hUs
  obtain ⟨α, c, U, hp, hcov, hlf⟩ :=
    refinement_of_locallyCompact_sigmaCompact_of_nhds_basis hb
  exact ⟨α, fun i => U i, c, hp, hcov, hlf⟩

/-- Two distinct cover pieces are adjacent exactly when they meet. -/
def overlapGraph {α : Type v} (U : α → Set M) : SimpleGraph α where
  Adj i j := i ≠ j ∧ (U i ∩ U j).Nonempty
  symm := ⟨fun i j h => ⟨h.1.symm, by simpa only [inter_comm] using h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

/-- Compact closures and local finiteness make the actual intersection graph locally finite. -/
@[instance_reducible] def overlapGraph_locallyFinite {α : Type v} {U : α → Set M}
    (hcompact : ∀ i, IsCompact (closure (U i))) (hlf : LocallyFinite U) :
    (overlapGraph U).LocallyFinite := by
  classical
  intro i
  apply Set.Finite.fintype
  apply (hlf.finite_nonempty_inter_compact (hcompact i)).subset
  rintro j ⟨hne, x, hxi, hxj⟩
  exact ⟨x, hxj, subset_closure hxi⟩

/-- Connectedness of the original space forces preconnectedness of this cover graph. -/
theorem overlapGraph_preconnected [PreconnectedSpace M] {α : Type v}
    {U : α → Set M} {c : α → M} (hopen : ∀ i, IsOpen (U i))
    (hc : ∀ i, c i ∈ U i) (hcover : (⋃ i, U i) = univ) :
    (overlapGraph U).Preconnected := by
  classical
  let G := overlapGraph U
  have reach {i j} (h : (U i ∩ U j).Nonempty) : G.Reachable i j := by
    by_cases hij : i = j
    · subst j; exact .rfl
    · exact SimpleGraph.Adj.reachable ⟨hij, h⟩
  intro i j
  let S : Set M := ⋃ (a) (_ : G.Reachable i a), U a
  have hSopen : IsOpen S := isOpen_iUnion fun a => isOpen_iUnion fun _ => hopen a
  have hSc : Sᶜ = ⋃ (a) (_ : ¬G.Reachable i a), U a := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha⟩ := mem_iUnion.mp (hcover.symm ▸ mem_univ x)
      refine mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨?_, ha⟩⟩
      intro hr
      exact hx (mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨hr, ha⟩⟩)
    · intro hx hxS
      obtain ⟨a, hna, hxa⟩ := mem_iUnion₂.mp hx
      obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp hxS
      exact hna (hb.trans (reach ⟨x, hxb, hxa⟩))
  have hSclopen : IsClopen S := ⟨by
    rw [← isOpen_compl_iff, hSc]
    exact isOpen_iUnion fun a => isOpen_iUnion fun _ => hopen a, hSopen⟩
  have hSall : S = univ := hSclopen.eq_univ
    ⟨c i, mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨.rfl, hc i⟩⟩⟩
  obtain ⟨a, ha, hca⟩ := mem_iUnion₂.mp (hSall.symm ▸ mem_univ (c j))
  exact ha.trans (reach ⟨c j, hca, hc j⟩)

/-- A finite precompact cover would make the whole original space compact. -/
theorem overlapGraph_infinite [NoncompactSpace M] {α : Type v} {U : α → Set M}
    (hcompact : ∀ i, IsCompact (closure (U i)))
    (hcover : (⋃ i, U i) = univ) : Infinite α := by
  classical
  by_contra h
  have : Finite α := not_infinite_iff_finite.mp h
  have hcomp : IsCompact (⋃ i, closure (U i)) := isCompact_iUnion hcompact
  have hall : (⋃ i, closure (U i)) = univ := eq_univ_iff_forall.mpr fun x => by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨i, subset_closure hi⟩
  exact noncompact_univ M (hall ▸ hcomp)

/-- The native finite inverse-system proof works in the universe of the actual cover.
Mathlib's short end-existence wrapper currently specializes its vertex universe to `Type`. -/
theorem nonempty_ends {α : Type v} (G : SimpleGraph α)
    [G.LocallyFinite] [Fact G.Preconnected] [Infinite α] : G.end.Nonempty := by
  have (K : (Finset α)ᵒᵖ) : Nonempty (G.componentComplFunctor.obj K) :=
    G.componentCompl_nonempty_of_infinite K.unop
  have (K : (Finset α)ᵒᵖ) : Finite (G.componentComplFunctor.obj K) :=
    G.componentCompl_finite K.unop
  exact nonempty_sections_of_finite_inverse_system G.componentComplFunctor

/-- A reachable finite cover walk is realized by a path in the original space,
inside the specified surviving open pieces. -/
theorem joinedIn_of_reachable {α : Type v} {U : α → Set M} {c : α → M}
    (hc : ∀ i, c i ∈ U i) (hpath : ∀ i, IsPathConnected (U i))
    {s : Set α} {A : Set M} (hUA : ∀ i ∈ s, U i ⊆ A)
    {i j : s} (hr : ((overlapGraph U).induce s).Reachable i j) :
    JoinedIn A (c i) (c j) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact JoinedIn.refl (hUA _ i.property (hc i))
  | @tail b d hbd hadj ih =>
    have hmeet : (U b.val ∩ U d.val).Nonempty := hadj.2
    have hjoin := ((hpath b.val).union (hpath d.val) hmeet).joinedIn
      (c b.val) (Or.inl (hc b.val)) (c d.val) (Or.inr (hc d.val))
    exact ih.trans (hjoin.mono (union_subset (hUA _ b.property) (hUA _ d.property)))

/-- Escape of the actual path images, not just of vertices, gives properness
of the continuous interval concatenation. Its first segment may start anywhere. -/
theorem proper_ray_of_escaping_paths [T2Space M] [LocallyCompactSpace M]
    (K : CompactExhaustion M) (x : ℕ → M) (γ : ∀ n, Path (x n) (x (n + 1)))
    (hescape : ∀ n t, γ (n + 1) t ∉ K n) :
    ∃ r : C(Ici (0 : ℝ), M), r ⟨0, by simp⟩ = x 0 ∧ IsProperMap r := by
  let f (n : ℕ) : ℝ → M := (γ n).extend
  have hj : ∀ n, f n 1 = f (n + 1) 0 := by
    intro n; simp only [f, Path.extend_one, Path.extend_zero]
  have hcont := continuousOn_intervalConcatenation
    (fun n => (γ n).continuous_extend.continuousOn) hj
  let r : C(Ici (0 : ℝ), M) := ⟨fun t => intervalConcatenation f t,
    continuousOn_iff_continuous_domRestrict.mp hcont⟩
  refine ⟨r, ?_, isProperMap_iff_isCompact_preimage.mpr ⟨r.continuous, ?_⟩⟩
  · simp [r, intervalConcatenation, f]
  · intro D hD
    obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hD
    have hb : IsCompact ((Subtype.val : Ici (0 : ℝ) → ℝ) ⁻¹' Icc 0 (n + 1 : ℝ)) :=
      isClosed_Ici.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc
    refine hb.of_isClosed_subset (hD.isClosed.preimage r.continuous) ?_
    intro t ht
    refine ⟨t.property, ?_⟩
    by_contra hle
    have hlarge : (n + 1 : ℕ) ≤ ⌊t.val⌋₊ := Nat.le_floor (by push_cast; linarith)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ⌊t.val⌋₊ ≠ 0)
    have hnm : n ≤ m := by omega
    have hunit : t.val - (⌊t.val⌋₊ : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Nat.floor_le t.property), (Nat.self_sub_floor_lt_one t.val).le⟩
    have heval : r t = γ (m + 1) ⟨_, hunit⟩ := by
      change (γ ⌊t.val⌋₊).extend (t.val - ⌊t.val⌋₊) = _
      exact (congrArg (fun k => (γ k).extend (t.val - ⌊t.val⌋₊)) hm).trans
        (Path.extend_apply _ hunit)
    exact hescape m ⟨_, hunit⟩ (heval ▸ K.subset hnm (hn ht))

/-- The actual producer. Every cover, graph end, vertex, and path is chosen in this
proof from the original hypotheses; none is a ray/escape premise. -/
theorem exists_proper_ray [T2Space M] [SecondCountableTopology M]
    [LocallyCompactSpace M] [LocallyPathConnectedSpace M]
    [ConnectedSpace M] [NoncompactSpace M] (p : M) :
    ∃ r : C(Ici (0 : ℝ), M), r ⟨0, by simp⟩ = p ∧ IsProperMap r := by
  classical
  obtain ⟨α, U, c, hp, hcover, hlf⟩ := exists_precompact_pathConnected_cover (M := M)
  let G := overlapGraph U
  let : G.LocallyFinite := overlapGraph_locallyFinite (fun i => (hp i).2.2.2) hlf
  have : Fact G.Preconnected := ⟨overlapGraph_preconnected
    (fun i => (hp i).1) (fun i => (hp i).2.1) hcover⟩
  have : Infinite α := overlapGraph_infinite (fun i => (hp i).2.2.2) hcover
  obtain ⟨sec, hsec⟩ := nonempty_ends G
  let e : G.end := ⟨sec, hsec⟩
  let K := CompactExhaustion.choice M
  let F (n : ℕ) : Finset α := (hlf.finite_nonempty_inter_compact (K.isCompact n)).toFinset
  have hF (n : ℕ) : (F n : Set α) ⊆ F (n + 1) := by
    intro i hi
    obtain ⟨x, hxU, hxK⟩ := (Set.Finite.mem_toFinset _).mp hi
    exact (Set.Finite.mem_toFinset _).mpr ⟨x, hxU, K.subset_succ n hxK⟩
  let C (n : ℕ) : G.ComponentCompl (F n) := e.val (Opposite.op (F n))
  have hC (n : ℕ) : (C (n + 1) : Set α) ⊆ C n := by
    have heq : (C (n + 1)).hom (hF n) = C n :=
      e.property (CategoryTheory.opHomOfLE (hF n))
    exact heq ▸ (C (n + 1)).subset_hom (hF n)
  choose v hv using fun n => (C n).nonempty
  have hjoined (n : ℕ) : JoinedIn (K n)ᶜ (c (v n)) (c (v (n + 1))) := by
    obtain ⟨hn, heqn⟩ := hv n
    obtain ⟨hs, heqs⟩ := hC n (hv (n + 1))
    have hr : (G.induce (F n : Set α)ᶜ).Reachable ⟨v n, hn⟩ ⟨v (n + 1), hs⟩ :=
      SimpleGraph.ConnectedComponent.exact (heqn.trans heqs.symm)
    refine joinedIn_of_reachable (fun i => (hp i).2.1)
      (fun i => (hp i).2.2.1) (s := (F n : Set α)ᶜ) ?_ hr
    intro i hi x hx hxK
    exact hi ((Set.Finite.mem_toFinset _).mpr ⟨x, hx, hxK⟩)
  let q (n : ℕ) := (hjoined n).somePath
  let x : ℕ → M := fun n => Nat.casesOn n p (fun m => c (v m))
  have : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  let γ : ∀ n, Path (x n) (x (n + 1)) := fun n => by
    cases n with
    | zero => exact PathConnectedSpace.somePath p (c (v 0))
    | succ n => exact q n
  have hesc (n : ℕ) (t : unitInterval) : γ (n + 1) t ∉ K n :=
    (hjoined n).somePath_mem t
  exact proper_ray_of_escaping_paths K x γ hesc

/-- A nonempty concrete instance of the actual producer, with any prescribed real basepoint. -/
theorem real_example (p : ℝ) :
    ∃ r : C(Ici (0 : ℝ), ℝ), r ⟨0, by simp⟩ = p ∧ IsProperMap r :=
  exists_proper_ray p

end LashofProperRay
