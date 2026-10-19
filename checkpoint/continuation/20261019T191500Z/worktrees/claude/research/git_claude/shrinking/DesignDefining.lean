import DesignTree
import WhiteheadDefining

/-!
# The defining sequence of a design (general design tree)

For a design tree `D` and a root chart `e`, the nondegenerate elements of the decomposition are the branches
`⋂ k, torus k (a k)` of the tree (Freedman 1982, p. 423: "the components of `⋂ T_i`", here in branch form: two
points lie in one element iff for every depth they lie in one torus). For a continuous `π : X → Y` with exactly
these fibres (`hfib`), the three fields of `DefiningSequenceData π (D.stage e)` are proved from the actual stages:
tori compact, connected, pairwise disjoint and nested; the components of a stage are its tori; smallness by a
subsequence argument in the compact first stage using the closed relation "in a common torus of depth `k`". With
`shrinksInside_rel_stage` this gives `ShrinkableRel π (e '' (relPlane ∩ solidTorus 2))`.

No compactness of `X`, no quotient construction, no assumption on diameters.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Topology Filter Function

namespace DesignTree

variable (D : DesignTree) {X : Type*} [MetricSpace X] (e : OpenPartialHomeomorph Ambient X)
  (he : solidTorus 2 ⊆ e.source)

/-- Two points lie in a common torus of depth `k`. -/
def sameTorus (k : ℕ) (x y : X) : Prop := ∃ a : D.N k, x ∈ D.torus e k a ∧ y ∈ D.torus e k a

include he

theorem χe_source (k : ℕ) (a : D.N k) : solidTorus 2 ⊆ ((D.χ k a).trans e).source := by
  intro p hp
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨(D.χ_spec k a).1 hp, he ((D.χ_spec k a).2 p hp)⟩

theorem isCompact_torus (k : ℕ) (a : D.N k) : IsCompact (D.torus e k a) :=
  (isCompact_solidTorus 2).image_of_continuousOn (((D.χ k a).trans e).continuousOn.mono (D.χe_source e he k a))

theorem isConnected_torus (k : ℕ) (a : D.N k) : IsConnected (D.torus e k a) :=
  (isConnected_solidTorus (by norm_num)).image _ (((D.χ k a).trans e).continuousOn.mono (D.χe_source e he k a))

omit he in
/-- A torus of depth `k + 1` lies in its parent torus. -/
theorem torus_succ_subset (k : ℕ) (a' : D.N (k + 1)) :
    D.torus e (k + 1) a' ⊆ D.torus e k (D.parent k a').1.1 := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨_, D.place_mem_solidTorus k _ (D.parent k a').1.2 (childD_mem_solidTorus (D.parent k a').2 hp), rfl⟩

omit he in
/-- Every torus of depth `j ≥ k` lies in a torus of depth `k`. -/
theorem exists_torus_subset {k j : ℕ} (hkj : k ≤ j) (a : D.N j) : ∃ b : D.N k, D.torus e j a ⊆ D.torus e k b := by
  induction hkj with
  | refl => exact ⟨a, subset_rfl⟩
  | @step m hkm ih =>
    obtain ⟨b, hb⟩ := ih (D.parent m a).1.1
    exact ⟨b, (D.torus_succ_subset e m a).trans hb⟩

omit he in
theorem sameTorus_mono {k j : ℕ} (hkj : k ≤ j) {x y : X} (h : D.sameTorus e j x y) : D.sameTorus e k x y := by
  obtain ⟨a, hx, hy⟩ := h
  obtain ⟨b, hb⟩ := D.exists_torus_subset e hkj a
  exact ⟨b, hb hx, hb hy⟩

theorem isClosed_sameTorus (k : ℕ) : IsClosed {p : X × X | D.sameTorus e k p.1 p.2} := by
  have h : {p : X × X | D.sameTorus e k p.1 p.2} = ⋃ a : D.N k, D.torus e k a ×ˢ D.torus e k a := by
    ext p
    simp only [sameTorus, Set.mem_ofPred_eq, mem_iUnion, mem_prod]
  rw [h]
  exact isClosed_iUnion_of_finite fun a => (D.isCompact_torus e he k a).isClosed.prod
    (D.isCompact_torus e he k a).isClosed

theorem connectedComponentIn_stage {k : ℕ} {a : D.N k} {x : X} (hx : x ∈ D.torus e k a) :
    connectedComponentIn (D.stage e k) x = D.torus e k a := by
  apply Subset.antisymm
  · exact connectedComponentIn_iUnion_subset (fun b => (D.isCompact_torus e he k b).isClosed)
      (D.torus_disjoint e he k) hx
  · exact (D.isConnected_torus e he k a).isPreconnected.subset_connectedComponentIn hx
      (subset_iUnion (D.torus e k) a)

theorem isCompact_stage (k : ℕ) : IsCompact (D.stage e k) := isCompact_iUnion fun a => D.isCompact_torus e he k a

/-- **The defining-sequence data of a design**, for the exact branch decomposition `hfib`. -/
theorem definingSequenceData_stage {Y : Type*} [MetricSpace Y] (π : X → Y) (hπ : Continuous π)
    (hfib : ∀ x y, π x = π y ↔ x = y ∨ ∀ k, D.sameTorus e k x y) :
    Poincare4D.BingShrinking.DefiningSequenceData π (D.stage e) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i x hx y hy
    obtain ⟨a, hxa⟩ := mem_iUnion.1 hx
    rw [D.connectedComponentIn_stage e he hxa]
    rcases (hfib y x).1 hy with rfl | h
    · exact hxa
    · obtain ⟨b, hyb, hxb⟩ := h i
      by_cases hab : b = a
      · subst hab; exact hyb
      · exact absurd hxa (Set.disjoint_left.1 (D.torus_disjoint e he i hab) hxb)
  · intro i x hx x' hx'
    rcases (hfib x' x).1 hx' with h | h
    · exact h
    · obtain ⟨b, -, hxb⟩ := h i
      exact absurd (mem_iUnion.2 ⟨b, hxb⟩) hx
  · intro ε hε
    by_contra hcon
    push Not at hcon
    choose x hxT x' hx' hdist using hcon
    have hxa : ∀ n, ∃ a : D.N n, x n ∈ D.torus e n a ∧ x' n ∈ D.torus e n a := fun n => by
      obtain ⟨a, ha⟩ := mem_iUnion.1 (hxT n)
      have h' := hx' n
      rw [D.connectedComponentIn_stage e he ha] at h'
      exact ⟨a, ha, h'⟩
    have h0 : ∀ n, x n ∈ D.stage e 0 ∧ x' n ∈ D.stage e 0 := fun n => by
      obtain ⟨a, h1, h2⟩ := hxa n
      obtain ⟨b, hb⟩ := D.exists_torus_subset e (Nat.zero_le n) a
      exact ⟨mem_iUnion.2 ⟨b, hb h1⟩, mem_iUnion.2 ⟨b, hb h2⟩⟩
    obtain ⟨u, -, φ, hφ, hlim⟩ := (D.isCompact_stage e he 0).tendsto_subseq (x := x) (fun n => (h0 n).1)
    obtain ⟨u', -, ψ, hψ, hlim'⟩ := (D.isCompact_stage e he 0).tendsto_subseq (x := fun n => x' (φ n))
      (fun n => (h0 (φ n)).2)
    have hψat : Tendsto ψ atTop atTop := tendsto_atTop_mono hψ.id_le tendsto_id
    have hlim2 : Tendsto (fun n => x (φ (ψ n))) atTop (𝓝 u) := hlim.comp hψat
    have hsame : ∀ k, D.sameTorus e k u u' := by
      intro k
      have hev : ∀ᶠ n in atTop, (x (φ (ψ n)), x' (φ (ψ n))) ∈ {p : X × X | D.sameTorus e k p.1 p.2} := by
        filter_upwards [eventually_ge_atTop k] with n hn
        have h1 : n ≤ ψ n := hψ.id_le n
        have h2 : ψ n ≤ φ (ψ n) := hφ.id_le (ψ n)
        obtain ⟨a, ha1, ha2⟩ := hxa (φ (ψ n))
        exact D.sameTorus_mono e (show k ≤ φ (ψ n) by omega) ⟨a, ha1, ha2⟩
      exact (D.isClosed_sameTorus e he k).mem_of_tendsto (hlim2.prodMk_nhds hlim') hev
    have hπeq : π u = π u' := (hfib u u').2 (Or.inr hsame)
    have hd : Tendsto (fun n => dist (π (x (φ (ψ n)))) (π (x' (φ (ψ n))))) atTop (𝓝 (dist (π u) (π u'))) :=
      ((hπ.tendsto u).comp hlim2).dist ((hπ.tendsto u').comp hlim')
    rw [hπeq, dist_self] at hd
    have hge : ε ≤ 0 := ge_of_tendsto hd (Eventually.of_forall fun n => hdist _)
    linarith

/-- **Relative shrinkability of a design's decomposition** (Step 1 and Lemma 8.1 at the root disk), for the exact
branch decomposition `hfib`. -/
theorem shrinkableRel_stage {Y : Type*} [MetricSpace Y] (π : X → Y) (hπ : Continuous π)
    (hfib : ∀ x y, π x = π y ↔ x = y ∨ ∀ k, D.sameTorus e k x y) :
    Poincare4D.BingShrinking.ShrinkableRel π (e '' (relPlane ∩ solidTorus 2)) :=
  Poincare4D.BingShrinking.shrinkableRel_of_definingSequence (D.definingSequenceData_stage e he π hπ hfib)
    (D.shrinksInside_rel_stage e he)

end DesignTree

end Poincare4D.BingShrinking.Whitehead
