import ProperRay

noncomputable section
set_option autoImplicit false
open Set Filter Topology CategoryTheory

namespace LashofLocallyFiniteProperRays
universe u v

/-- Every infinite component outside a finite graph barrier is reached by an end.
The end is selected here, rather than supplied as a desired escape certificate. -/
theorem exists_end_through {α : Type v} (G : SimpleGraph α)
    [G.LocallyFinite] [Fact G.Preconnected] [Infinite α]
    (K : Finset α) (C : G.ComponentCompl K) (hC : (C : Set α).Infinite) :
    ∃ e : G.end, e.val (Opposite.op K) = C := by
  let F := G.componentComplFunctor
  have hfinite (j : (Finset α)ᵒᵖ) : Finite (F.obj j) :=
    G.componentCompl_finite j.unop
  have hnonempty (j : (Finset α)ᵒᵖ) : Nonempty (F.obj j) :=
    G.componentCompl_nonempty_of_infinite j.unop
  have hml : F.IsMittagLeffler :=
    F.isMittagLeffler_of_exists_finite_range (fun j => ⟨j, 𝟙 j, Set.toFinite _⟩)
  have hne (j : (Finset α)ᵒᵖ) : Nonempty (F.toEventualRanges.obj j) :=
    F.toEventualRanges_nonempty hml j
  have hmem : C ∈ F.eventualRange (Opposite.op K) := by
    apply mem_iInter₂.mpr
    intro L f
    obtain ⟨D, hD⟩ := C.infinite_iff_in_all_ranges.mp hC L.unop
      (CategoryTheory.le_of_op_hom f)
    exact ⟨D, hD⟩
  obtain ⟨s, hs⟩ := F.toEventualRanges.eval_section_surjective_of_surjective
    (F.surjective_toEventualRanges hml) (Opposite.op K) ⟨C, hmem⟩
  exact ⟨F.toEventualRangesSectionsEquiv s, congrArg Subtype.val hs⟩

/-- Filling all finite components after deleting a finite barrier adds only finitely
many vertices; no one-endedness assumption is needed. -/
def badVertices {α : Type v} (G : SimpleGraph α) (K : Finset α) : Set α := by
  classical
  exact (K : Set α) ∪ ⋃ C : G.ComponentCompl K,
    ⋃ (_ : (C : Set α).Finite), (C : Set α)

theorem badVertices_finite {α : Type v} (G : SimpleGraph α)
    [G.LocallyFinite] [Fact G.Preconnected] (K : Finset α) :
    (badVertices G K).Finite := by
  classical
  unfold badVertices
  apply K.finite_toSet.union
  apply Set.finite_iUnion
  intro C
  apply Set.finite_iUnion
  intro h
  exact h

theorem infinite_component_of_not_bad {α : Type v} (G : SimpleGraph α)
    (K : Finset α) {a : α} (ha : a ∉ badVertices G K) :
    ∃ C : G.ComponentCompl K, a ∈ C ∧ (C : Set α).Infinite := by
  classical
  have hak : a ∉ (K : Set α) := fun h => ha (Or.inl h)
  let C := G.componentComplMk hak
  have hac : a ∈ C := G.componentComplMk_mem hak
  refine ⟨C, hac, ?_⟩
  intro hfin
  apply ha
  right
  exact mem_iUnion₂.mpr ⟨C, hfin, hac⟩


variable {M : Type u} [TopologicalSpace M]

/-- Range-controlled version of the frozen original interval-concatenation proof.
Properness is proved against compact subsets of original M, not of A. -/
theorem proper_ray_of_paths_in [T2Space M] [LocallyCompactSpace M]
    (K : CompactExhaustion M) (x : ℕ → M) (γ : ∀ n, Path (x n) (x (n + 1)))
    (hescape : ∀ n t, γ (n + 1) t ∉ K n)
    (A : Set M) (hA : ∀ n t, γ n t ∈ A) :
    ∃ r : C(Ici (0 : ℝ), M), r ⟨0, by simp⟩ = x 0 ∧
      IsProperMap r ∧ range r ⊆ A := by
  let f (n : ℕ) : ℝ → M := (γ n).extend
  have hj : ∀ n, f n 1 = f (n + 1) 0 := by
    intro n; simp only [f, Path.extend_one, Path.extend_zero]
  have hcont := continuousOn_intervalConcatenation
    (fun n => (γ n).continuous_extend.continuousOn) hj
  let r : C(Ici (0 : ℝ), M) := ⟨fun t => intervalConcatenation f t,
    continuousOn_iff_continuous_domRestrict.mp hcont⟩
  have heval (t : Ici (0 : ℝ)) :
      r t = γ ⌊t.val⌋₊ ⟨t.val - ⌊t.val⌋₊,
        sub_nonneg.mpr (Nat.floor_le t.property),
        (Nat.self_sub_floor_lt_one t.val).le⟩ :=
    Path.extend_apply _ _
  refine ⟨r, ?_, isProperMap_iff_isCompact_preimage.mpr ⟨r.continuous, ?_⟩, ?_⟩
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
    have heval' : r t = γ (m + 1) ⟨_, hunit⟩ := by
      change (γ ⌊t.val⌋₊).extend (t.val - ⌊t.val⌋₊) = _
      exact (congrArg (fun k => (γ k).extend (t.val - ⌊t.val⌋₊)) hm).trans
        (Path.extend_apply _ hunit)
    exact hescape m ⟨_, hunit⟩ (heval' ▸ K.subset hnm (hn ht))
  · rintro y ⟨t, rfl⟩
    rw [heval]
    exact hA _ _

/-- An end through a chosen good start gives a whole proper curve outside the
specified original compact level. All finite connecting paths stay outside it. -/
theorem proper_ray_avoiding_of_end [T2Space M] [LocallyCompactSpace M]
    {α : Type v} (U : α → Set M) (c : α → M)
    (hc : ∀ a, c a ∈ U a) (hpath : ∀ a, IsPathConnected (U a))
    (K : CompactExhaustion M) (F : ℕ → Finset α) (hF : Monotone F)
    (havoid : ∀ n a, a ∉ F n → U a ⊆ (K n)ᶜ)
    (e : (LashofProperRay.overlapGraph U).end) (m : ℕ)
    (C0 : (LashofProperRay.overlapGraph U).ComponentCompl (F m))
    (he : e.val (Opposite.op (F m)) = C0)
    {a : α} {p : M} (hp : p ∈ U a) (ha : a ∈ C0) :
    ∃ r : C(Ici (0 : ℝ), M), r ⟨0, by simp⟩ = p ∧
      IsProperMap r ∧ Disjoint (range r) (K m) := by
  classical
  let G := LashofProperRay.overlapGraph U
  let C (n : ℕ) : G.ComponentCompl (F (m + n)) := e.val (Opposite.op (F (m + n)))
  have hC {n n' : ℕ} (h : n ≤ n') : (C n' : Set α) ⊆ C n := by
    have hsub : (F (m + n) : Set α) ⊆ F (m + n') := hF (by omega)
    have heq : (C n').hom hsub = C n := e.property (CategoryTheory.opHomOfLE hsub)
    exact heq ▸ (C n').subset_hom hsub
  choose v hv using fun n => (C n).nonempty
  have hjoined (n : ℕ) : JoinedIn (K (m + n))ᶜ (c (v n)) (c (v (n + 1))) := by
    obtain ⟨hn, heqn⟩ := hv n
    obtain ⟨hs, heqs⟩ := hC (Nat.le_succ n) (hv (n + 1))
    have hr : (G.induce (F (m + n) : Set α)ᶜ).Reachable
        ⟨v n, hn⟩ ⟨v (n + 1), hs⟩ :=
      SimpleGraph.ConnectedComponent.exact (heqn.trans heqs.symm)
    exact LashofProperRay.joinedIn_of_reachable hc hpath
      (fun i hi => havoid (m + n) i hi) hr
  have he0 : C 0 = C0 := he
  have ha0 : a ∈ C 0 := he0.symm ▸ ha
  obtain ⟨haF, hea⟩ := ha0
  obtain ⟨hvF, hev⟩ := hv 0
  have hr : (G.induce (F (m + 0) : Set α)ᶜ).Reachable ⟨a, haF⟩ ⟨v 0, hvF⟩ :=
    SimpleGraph.ConnectedComponent.exact (hea.trans hev.symm)
  have hstart : JoinedIn (K m)ᶜ p (c (v 0)) := by
    have hpa := ((hpath a).joinedIn p hp (c a) (hc a)).mono (havoid m a haF)
    exact hpa.trans (LashofProperRay.joinedIn_of_reachable hc hpath
      (fun i hi => havoid m i hi) hr)
  let x : ℕ → M := fun n => Nat.casesOn n p (fun l => c (v l))
  let γ : ∀ n, Path (x n) (x (n + 1)) := fun n => by
    cases n with
    | zero => exact hstart.somePath
    | succ n => exact (hjoined n).somePath
  have hesc (n : ℕ) (t : unitInterval) : γ (n + 1) t ∉ K n := by
    intro ht
    exact (hjoined n).somePath_mem t (K.subset (show n ≤ m + n by omega) ht)
  have hwhole (n : ℕ) (t : unitInterval) : (γ n).toContinuousMap t ∈ (K m)ᶜ := by
    cases n with
    | zero => exact hstart.somePath_mem t
    | succ n =>
      intro ht
      exact (hjoined n).somePath_mem t (K.subset (show m ≤ m + n by omega) ht)
  obtain ⟨r, hr, hproper, hmem⟩ := proper_ray_of_paths_in K x γ hesc (K m)ᶜ hwhole
  exact ⟨r, hr, hproper, Set.disjoint_left.mpr (fun y hy hK => hmem hy hK)⟩


/-- Actual simultaneous escape-curve producer. Every cover, barrier, good component,
end and path is produced from the stated hypotheses in ORIGINAL M. -/
theorem exists_locallyFinite_proper_rays
    [T2Space M] [SecondCountableTopology M] [LocallyCompactSpace M]
    [LocallyPathConnectedSpace M] [ConnectedSpace M] [NoncompactSpace M]
    {ι : Type v} [Countable ι] (p : ι → M)
    (hp : LocallyFinite (fun i => ({p i} : Set M))) :
    ∃ r : ι → C(Ici (0 : ℝ), M),
      (∀ i, r i ⟨0, by simp⟩ = p i ∧ IsProperMap (r i)) ∧
      LocallyFinite (fun i => range (r i)) := by
  classical
  obtain ⟨α, U, c, hU, hcover, hlf⟩ :=
    LashofProperRay.exists_precompact_pathConnected_cover (M := M)
  let G := LashofProperRay.overlapGraph U
  let : G.LocallyFinite := LashofProperRay.overlapGraph_locallyFinite
    (fun a => (hU a).2.2.2) hlf
  have : Fact G.Preconnected := ⟨LashofProperRay.overlapGraph_preconnected
    (fun a => (hU a).1) (fun a => (hU a).2.1) hcover⟩
  have : Infinite α := LashofProperRay.overlapGraph_infinite
    (fun a => (hU a).2.2.2) hcover
  let K := CompactExhaustion.choice M
  let F (n : ℕ) : Finset α := (hlf.finite_nonempty_inter_compact (K.isCompact n)).toFinset
  have hF : Monotone F := by
    intro n n' h a ha
    obtain ⟨x, hxU, hxK⟩ := (Set.Finite.mem_toFinset _).mp ha
    exact (Set.Finite.mem_toFinset _).mpr ⟨x, hxU, K.subset h hxK⟩
  have havoid (n : ℕ) (a : α) (ha : a ∉ F n) : U a ⊆ (K n)ᶜ := by
    intro x hx hxK
    exact ha ((Set.Finite.mem_toFinset _).mpr ⟨x, hx, hxK⟩)
  choose a ha using fun i => mem_iUnion.mp (hcover.symm ▸ mem_univ (p i))
  have hpreimage (S : Set α) (hS : S.Finite) : {i | a i ∈ S}.Finite := by
    let D : Set M := ⋃ j ∈ S, closure (U j)
    have hD : IsCompact D := hS.isCompact_biUnion (fun j _ => (hU j).2.2.2)
    refine (hp.finite_nonempty_inter_compact hD).subset ?_
    intro i hi
    exact ⟨p i, mem_singleton _, mem_iUnion₂.mpr ⟨a i, hi, subset_closure (ha i)⟩⟩
  let B (n : ℕ) := badVertices G (F n)
  have hbad (n : ℕ) : {i | a i ∈ B n}.Finite :=
    hpreimage (B n) (badVertices_finite G (F n))
  have hex (i : ι) : ∃ n, a i ∈ B n := by
    obtain ⟨n, hn⟩ := K.exists_mem (p i)
    exact ⟨n, Or.inl ((Set.Finite.mem_toFinset _).mpr ⟨p i, ha i, hn⟩)⟩
  let height (i : ι) := Nat.find (hex i)
  have hsmall (n : ℕ) : {i | height i ≤ n}.Finite := by
    have hf : (⋃ m ∈ Iic n, {i | a i ∈ B m}).Finite :=
      (finite_Iic n).biUnion (fun m _ => hbad m)
    refine hf.subset ?_
    intro i hi
    exact mem_iUnion₂.mpr ⟨height i, hi, Nat.find_spec (hex i)⟩
  have hchoose (i : ι) : ∃ r : C(Ici (0 : ℝ), M),
      r ⟨0, by simp⟩ = p i ∧ IsProperMap r ∧
      (∀ n, height i = n + 1 → Disjoint (range r) (K n)) := by
    cases hh : height i with
    | zero =>
      obtain ⟨r, hr, hproper⟩ := LashofProperRay.exists_proper_ray (p i)
      exact ⟨r, hr, hproper, fun n hn => by omega⟩
    | succ m =>
      have hgood : a i ∉ B m := Nat.find_min (hex i) (show m < height i by omega)
      obtain ⟨C, hac, hCinf⟩ := infinite_component_of_not_bad G (F m) hgood
      obtain ⟨e, he⟩ := exists_end_through G (F m) C hCinf
      obtain ⟨r, hr, hproper, hmiss⟩ := proper_ray_avoiding_of_end U c
        (fun j => (hU j).2.1) (fun j => (hU j).2.2.1) K F hF havoid e m C he (ha i) hac
      refine ⟨r, hr, hproper, ?_⟩
      intro n hn
      have hnm : n = m := by omega
      subst n
      exact hmiss
  choose r hr hproper hmiss using hchoose
  refine ⟨r, fun i => ⟨hr i, hproper i⟩, ?_⟩
  intro x
  obtain ⟨n, hn⟩ := K.exists_mem_nhds x
  refine ⟨K n, hn, (hsmall (n + 1)).subset ?_⟩
  rintro i ⟨y, hy, hyK⟩
  by_contra hi
  have hh : n + 1 < height i := Nat.lt_of_not_ge hi
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show height i ≠ 0 by omega)
  have hnm : n ≤ m := by omega
  exact Set.disjoint_left.mp (hmiss i m hm) hy (K.subset hnm hyK)


/-- A literal infinite nonvacuity family: starts n and curves n+t in original ℝ. -/
def realNatRay (n : ℕ) : C(Ici (0 : ℝ), ℝ) :=
  ⟨fun t => (n : ℝ) + t.val, continuous_const.add continuous_subtype_val⟩

theorem realNatRay_proper (n : ℕ) : IsProperMap (realNatRay n) :=
  (Homeomorph.addLeft (n : ℝ)).isProperMap.comp isClosed_Ici.isProperMap_subtypeVal

theorem realNatRay_locallyFinite : LocallyFinite (fun n => range (realNatRay n)) := by
  intro x
  refine ⟨Iio (x + 1), Iio_mem_nhds (by linarith), (finite_lt_nat ⌈x + 1⌉₊).subset ?_⟩
  rintro n ⟨y, ⟨t, rfl⟩, hy⟩
  have hlt : (n : ℝ) < x + 1 := by
    change (n : ℝ) + t.val < x + 1 at hy
    have ht : 0 ≤ t.val := t.property
    linarith [ht]
  exact Nat.lt_ceil.mpr hlt

/-- The requested explicit example satisfies all conclusions and records its formula. -/
theorem real_nat_example :
    ∃ r : ℕ → C(Ici (0 : ℝ), ℝ),
      (∀ n, r n ⟨0, by simp⟩ = (n : ℝ) ∧ IsProperMap (r n)) ∧
      LocallyFinite (fun n => range (r n)) ∧
      (∀ n t, r n t = (n : ℝ) + t.val) := by
  refine ⟨realNatRay, fun n => ⟨?_, realNatRay_proper n⟩,
    realNatRay_locallyFinite, fun _ _ => rfl⟩
  simp [realNatRay]

/-- The actual general producer, also instantiated on the same nonempty point family. -/
theorem real_general_producer_example :
    ∃ r : ℕ → C(Ici (0 : ℝ), ℝ),
      (∀ n, r n ⟨0, by simp⟩ = (n : ℝ) ∧ IsProperMap (r n)) ∧
      LocallyFinite (fun n => range (r n)) := by
  apply exists_locallyFinite_proper_rays (fun n : ℕ => (n : ℝ))
  exact realNatRay_locallyFinite.subset (fun n y hy => by
    rcases mem_singleton_iff.mp hy with rfl
    exact ⟨⟨0, by simp⟩, by simp [realNatRay]⟩)

end LashofLocallyFiniteProperRays
