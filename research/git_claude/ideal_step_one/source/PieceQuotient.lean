import PieceQuotientTarget
import DesignAmbientEquivalence

/-!
# Decompositions given by a piece system (proof)

Proof of the frozen `pieceQuotientTarget`. The proofs of the October design quotient (`DesignDefining`,
`DesignQuotient`, `DesignProperQuotient`, `DesignAmbientEquivalence`) are repeated for an abstract piece system:

* `definingSequenceData_of_pieceSystem`: the stages are a defining sequence for every continuous map with the fibre
  characterization (smallness by a sequence argument in the compact stage of depth `0`);
* `pieceQuotMap`: the product of the finite collapses of all depths (`exists_finiteCollapse`), corestricted to its
  range; closed by the metric lower bound of the collapse of depth `0` (`isClosedMap_of_modulus`);
* `IsPieceSystem.fibre_eq_component`: the classes are the components of the intersection of the stages
  (`isPreconnected_iInter_nat`: a decreasing intersection of compact connected sets is connected);
* `IsPieceSystem.forall_samePiece_iff`: the classes depend only on the intersection of the stages;
* `exists_homeomorph_of_pieceQuotient`: from `ShrinksInside` by `nearHomeomorphismRel_restrictPiece` for the
  stages from depth `m` on and `exists_homeomorph_glue_rel` along the stage of depth `m`. The shrinking
  homeomorphisms fix the closure of the complement of that stage (`shrinksInside_closure`), so no interior
  hypothesis is needed (argument of the independent reviewer of the target, re-proved here).
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.PieceQuotient

open Set Metric Topology Filter Function
open Poincare4D.BingShrinking (DefiningSequenceData ShrinksInside NearHomeomorphismRel restrictPiece SupportedIn
  exists_homeomorph_glue_rel nearHomeomorphismRel_restrictPiece isClosedMap_of_modulus)
open Poincare4D.BingShrinking.Whitehead (exists_finiteCollapse connectedComponentIn_iUnion_subset)

/-! ### A decreasing intersection of compact connected sets -/

theorem isPreconnected_iInter_nat {Z : Type} [TopologicalSpace Z] [T2Space Z] (C : ℕ → Set Z)
    (hanti : ∀ n, C (n + 1) ⊆ C n) (hc : ∀ n, IsCompact (C n)) (hp : ∀ n, IsPreconnected (C n)) :
    IsPreconnected (⋂ n, C n) := by
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro u v hu hv hsub hdisj
  have hs : IsCompact (⋂ n, C n) :=
    (hc 0).of_isClosed_subset (isClosed_iInter fun n => (hc n).isClosed) (iInter_subset _ 0)
  have hA : IsCompact ((⋂ n, C n) ∩ u) := hs.inter_right hu
  have hB : IsCompact ((⋂ n, C n) ∩ v) := hs.inter_right hv
  have hAB : Disjoint ((⋂ n, C n) ∩ u) ((⋂ n, C n) ∩ v) := by
    rw [Set.disjoint_left]
    rintro z ⟨hz, hzu⟩ ⟨-, hzv⟩
    have hmem : z ∈ (⋂ n, C n) ∩ (u ∩ v) := ⟨hz, hzu, hzv⟩
    rw [hdisj] at hmem
    exact hmem
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact hA hB hAB
  have hex : ∃ n, C n ⊆ U ∪ V := by
    by_contra hcon
    have hne : ∀ n, (C n \ (U ∪ V)).Nonempty := fun n => by
      obtain ⟨z, hz, hz'⟩ := Set.not_subset.1 (fun hn => hcon ⟨n, hn⟩)
      exact ⟨z, hz, hz'⟩
    have hcl : ∀ n, IsClosed (C n \ (U ∪ V)) := fun n => (hc n).isClosed.sdiff (hU.union hV)
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => C n \ (U ∪ V)) (fun n => sdiff_subset_sdiff_left (hanti n)) hne
      ((hc 0).diff (hU.union hV)) hcl
    have hz' := mem_iInter.1 hz
    have hzC : z ∈ ⋂ n, C n := mem_iInter.2 fun n => (hz' n).1
    rcases hsub hzC with h | h
    · exact (hz' 0).2 (Or.inl (hAU ⟨hzC, h⟩))
    · exact (hz' 0).2 (Or.inr (hBV ⟨hzC, h⟩))
  obtain ⟨n, hn⟩ := hex
  have hsn : (⋂ n, C n) ⊆ C n := iInter_subset _ n
  rcases (hp n).subset_or_subset hU hV hUV hn with h | h
  · left
    intro z hz
    rcases hsub hz with hzu | hzv
    · exact hzu
    · exact absurd (h (hsn hz)) (Set.disjoint_right.1 hUV (hBV ⟨hz, hzv⟩))
  · right
    intro z hz
    rcases hsub hz with hzu | hzv
    · exact absurd (h (hsn hz)) (Set.disjoint_left.1 hUV (hAU ⟨hz, hzu⟩))
    · exact hzv

section

variable {X : Type} [MetricSpace X] {ι : Type} {S : ℕ → Set ι} {K : ι → Set X}

/-! ### Pieces and stages -/

theorem IsPieceSystem.exists_piece_subset (h : IsPieceSystem S K) (k : ℕ) :
    ∀ j, k ≤ j → ∀ b ∈ S j, ∃ a ∈ S k, K b ⊆ K a := by
  intro j hkj
  induction hkj with
  | refl => exact fun b hb => ⟨b, hb, subset_rfl⟩
  | @step m _ ih =>
    intro b hb
    obtain ⟨c, hc, hbc⟩ := h.nest m b hb
    obtain ⟨a, ha, hca⟩ := ih c hc
    exact ⟨a, ha, hbc.trans hca⟩

theorem IsPieceSystem.samePiece_mono (h : IsPieceSystem S K) {k j : ℕ} (hkj : k ≤ j) {x y : X}
    (hxy : SamePiece S K j x y) : SamePiece S K k x y := by
  obtain ⟨b, hb, hx, hy⟩ := hxy
  obtain ⟨a, ha, hba⟩ := h.exists_piece_subset k j hkj b hb
  exact ⟨a, ha, hba hx, hba hy⟩

omit [MetricSpace X] in
theorem samePiece_symm {n : ℕ} {x y : X} (hxy : SamePiece S K n x y) : SamePiece S K n y x := by
  obtain ⟨a, ha, hx, hy⟩ := hxy
  exact ⟨a, ha, hy, hx⟩

theorem IsPieceSystem.isClosed_samePiece (h : IsPieceSystem S K) (k : ℕ) :
    IsClosed {p : X × X | SamePiece S K k p.1 p.2} := by
  have e : {p : X × X | SamePiece S K k p.1 p.2} = ⋃ a ∈ S k, K a ×ˢ K a := by
    ext p
    simp only [SamePiece, mem_ofPred_eq, mem_iUnion, mem_prod, exists_prop]
  rw [e]
  exact (h.finite k).isClosed_biUnion fun a ha => (h.compact k a ha).isClosed.prod (h.compact k a ha).isClosed

theorem IsPieceSystem.isCompact_stage (h : IsPieceSystem S K) (k : ℕ) : IsCompact (pieceStage S K k) :=
  (h.finite k).isCompact_biUnion (h.compact k)

theorem IsPieceSystem.stage_anti (h : IsPieceSystem S K) {k j : ℕ} (hkj : k ≤ j) :
    pieceStage S K j ⊆ pieceStage S K k := by
  intro x hx
  obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 hx
  obtain ⟨a, ha, hba⟩ := h.exists_piece_subset k j hkj b hb
  exact mem_biUnion ha (hba hxb)

theorem IsPieceSystem.component (h : IsPieceSystem S K) {k : ℕ} {a : ι} (ha : a ∈ S k) {x : X} (hx : x ∈ K a) :
    connectedComponentIn (pieceStage S K k) x = K a := by
  apply Subset.antisymm
  · have hfin : Finite ↥(S k) := (h.finite k).to_subtype
    have hU : pieceStage S K k = ⋃ j : ↥(S k), K j.1 := by
      ext y
      simp only [pieceStage, mem_iUnion, exists_prop, Subtype.exists]
    rw [hU]
    exact connectedComponentIn_iUnion_subset (C := fun j : ↥(S k) => K j.1)
      (fun j => (h.compact k j.1 j.2).isClosed)
      (fun i j hij => h.disjoint k i.1 i.2 j.1 j.2 (fun e => hij (Subtype.ext e))) (i := ⟨a, ha⟩) hx
  · exact (h.connected k a ha).isPreconnected.subset_connectedComponentIn hx (subset_biUnion_of_mem ha)

/-! ### The stages are a defining sequence -/

theorem definingSequenceData_of_pieceSystem (h : IsPieceSystem S K) {Y : Type} [MetricSpace Y] {π : X → Y}
    (hπ : Continuous π) (hfib : ∀ x y, π x = π y ↔ x = y ∨ ∀ n, SamePiece S K n x y) :
    DefiningSequenceData π (pieceStage S K) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i x hx y hy
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 hx
    rw [h.component ha hxa]
    rcases (hfib y x).1 hy with rfl | hs
    · exact hxa
    · obtain ⟨b, hb, hyb, hxb⟩ := hs i
      by_cases hab : b = a
      · subst hab
        exact hyb
      · exact absurd hxa (Set.disjoint_left.1 (h.disjoint i b hb a ha hab) hxb)
  · intro i x hx x' hx'
    rcases (hfib x' x).1 hx' with e | hs
    · exact e
    · obtain ⟨b, hb, -, hxb⟩ := hs i
      exact absurd (mem_biUnion hb hxb) hx
  · intro ε hε
    by_contra hcon
    push Not at hcon
    choose x hxT x' hx' hdist using hcon
    have hxa : ∀ n, SamePiece S K n (x n) (x' n) := fun n => by
      obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hxT n)
      have h' := hx' n
      rw [h.component ha hxa] at h'
      exact ⟨a, ha, hxa, h'⟩
    have h0 : ∀ n, x n ∈ pieceStage S K 0 ∧ x' n ∈ pieceStage S K 0 := fun n => by
      obtain ⟨a, ha, h1, h2⟩ := h.samePiece_mono (Nat.zero_le n) (hxa n)
      exact ⟨mem_biUnion ha h1, mem_biUnion ha h2⟩
    obtain ⟨u, -, φ, hφ, hlim⟩ := (h.isCompact_stage 0).tendsto_subseq (x := x) (fun n => (h0 n).1)
    obtain ⟨u', -, ψ, hψ, hlim'⟩ := (h.isCompact_stage 0).tendsto_subseq (x := fun n => x' (φ n))
      (fun n => (h0 (φ n)).2)
    have hψat : Tendsto ψ atTop atTop := tendsto_atTop_mono hψ.id_le tendsto_id
    have hlim2 : Tendsto (fun n => x (φ (ψ n))) atTop (𝓝 u) := hlim.comp hψat
    have hsame : ∀ k, SamePiece S K k u u' := by
      intro k
      have hev : ∀ᶠ n in atTop, (x (φ (ψ n)), x' (φ (ψ n))) ∈ {p : X × X | SamePiece S K k p.1 p.2} := by
        filter_upwards [eventually_ge_atTop k] with n hn
        have h1 : n ≤ ψ n := hψ.id_le n
        have h2 : ψ n ≤ φ (ψ n) := hφ.id_le (ψ n)
        exact h.samePiece_mono (show k ≤ φ (ψ n) by omega) (hxa (φ (ψ n)))
      exact (h.isClosed_samePiece k).mem_of_tendsto (hlim2.prodMk_nhds hlim') hev
    have hπeq : π u = π u' := (hfib u u').2 (Or.inr hsame)
    have hd : Tendsto (fun n => dist (π (x (φ (ψ n)))) (π (x' (φ (ψ n))))) atTop (𝓝 (dist (π u) (π u'))) :=
      ((hπ.tendsto u).comp hlim2).dist ((hπ.tendsto u').comp hlim')
    rw [hπeq, dist_self] at hd
    have hge : ε ≤ 0 := ge_of_tendsto hd (Eventually.of_forall fun n => hdist _)
    linarith

/-! ### The classes are the components of the intersection of the stages -/

theorem IsPieceSystem.fibre_eq_component (h : IsPieceSystem S K) {x : X} (hx : x ∈ ⋂ n, pieceStage S K n) :
    {y | ∀ n, SamePiece S K n x y} = connectedComponentIn (⋂ n, pieceStage S K n) x := by
  have hx' : ∀ n, ∃ a, a ∈ S n ∧ x ∈ K a := fun n => by
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (mem_iInter.1 hx n)
    exact ⟨a, ha, hxa⟩
  choose a ha hxa using hx'
  have hF : {y | ∀ n, SamePiece S K n x y} = ⋂ n, K (a n) := by
    ext y
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro hy n
      obtain ⟨b, hb, hxb, hyb⟩ := hy n
      by_cases hab : b = a n
      · rw [← hab]
        exact hyb
      · exact absurd (hxa n) (Set.disjoint_left.1 (h.disjoint n b hb (a n) (ha n) hab) hxb)
    · intro hy n
      exact ⟨a n, ha n, hxa n, hy n⟩
  have hanti : ∀ n, K (a (n + 1)) ⊆ K (a n) := fun n => by
    obtain ⟨b, hb, hsub⟩ := h.nest n (a (n + 1)) (ha (n + 1))
    by_cases hab : b = a n
    · rw [← hab]
      exact hsub
    · exact absurd (hxa n) (Set.disjoint_left.1 (h.disjoint n b hb (a n) (ha n) hab) (hsub (hxa (n + 1))))
  rw [hF]
  apply Subset.antisymm
  · refine (isPreconnected_iInter_nat (fun n => K (a n)) hanti (fun n => h.compact n _ (ha n))
      (fun n => (h.connected n _ (ha n)).isPreconnected)).subset_connectedComponentIn (mem_iInter.2 hxa) ?_
    exact iInter_mono fun n => subset_biUnion_of_mem (ha n)
  · intro y hy
    refine mem_iInter.2 fun n => ?_
    have h1 : connectedComponentIn (⋂ n, pieceStage S K n) x ⊆ connectedComponentIn (pieceStage S K n) x :=
      connectedComponentIn_mono x (iInter_subset _ n)
    have h2 := h1 hy
    rw [h.component (ha n) (hxa n)] at h2
    exact h2

/-! ### The quotient -/

/-- The pieces of depth `k`, as a list. -/
def pieceList (h : IsPieceSystem S K) (k : ℕ) : List (Set X) := (h.finite k).toFinset.toList.map K

theorem mem_toList_iff (h : IsPieceSystem S K) (k : ℕ) (a : ι) : a ∈ (h.finite k).toFinset.toList ↔ a ∈ S k := by
  rw [Finset.mem_toList, Set.Finite.mem_toFinset]

theorem pieceList_spec (h : IsPieceSystem S K) (k : ℕ) :
    (∀ C ∈ pieceList h k, IsCompact C) ∧ (∀ C ∈ pieceList h k, C.Nonempty) ∧
      (pieceList h k).Pairwise Disjoint := by
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hC
    exact h.compact k a ((mem_toList_iff h k a).1 ha)
  · intro C hC
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hC
    exact (h.connected k a ((mem_toList_iff h k a).1 ha)).nonempty
  · unfold pieceList
    rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem
      (fun {a b} ha hb hab => h.disjoint k a ((mem_toList_iff h k a).1 ha) b ((mem_toList_iff h k b).1 hb) hab)
      (Finset.nodup_toList _)

theorem mem_pieceList_iff (h : IsPieceSystem S K) (k : ℕ) (x y : X) :
    (∃ C ∈ pieceList h k, x ∈ C ∧ y ∈ C) ↔ SamePiece S K k x y := by
  constructor
  · rintro ⟨C, hC, hx, hy⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hC
    exact ⟨a, (mem_toList_iff h k a).1 ha, hx, hy⟩
  · rintro ⟨a, ha, hx, hy⟩
    exact ⟨K a, List.mem_map.2 ⟨a, (mem_toList_iff h k a).2 ha, rfl⟩, hx, hy⟩

theorem exists_depthCollapse (h : IsPieceSystem S K) (k : ℕ) :
    ∃ (Y : Type) (_ : MetricSpace Y) (π : X → Y), LipschitzWith 1 π ∧ Surjective π ∧
      (∀ x y, π x = π y ↔ x = y ∨ SamePiece S K k x y) ∧
      ∀ x y (r : ℝ), r ≤ dist x y → (∀ a ∈ S k, r ≤ infDist x (K a)) → r ≤ dist (π x) (π y) := by
  obtain ⟨hc, hne, hd⟩ := pieceList_spec h k
  obtain ⟨Y, inst, π, hlip, hsurj, hfib, hlb⟩ := exists_finiteCollapse (pieceList h k) hc hne hd
  refine ⟨Y, inst, π, hlip, hsurj, fun x y => by rw [hfib, mem_pieceList_iff],
    fun x y r hr hall => hlb x y r hr fun C hC => ?_⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hC
  exact hall a ((mem_toList_iff h k a).1 ha)

/-- The collapse space of the pieces of depth `k`. -/
def depthY (h : IsPieceSystem S K) (k : ℕ) : Type := (exists_depthCollapse h k).choose

instance (h : IsPieceSystem S K) (k : ℕ) : MetricSpace (depthY h k) :=
  (exists_depthCollapse h k).choose_spec.choose

/-- The collapse of the pieces of depth `k`. -/
def depthMap (h : IsPieceSystem S K) (k : ℕ) : X → depthY h k :=
  (exists_depthCollapse h k).choose_spec.choose_spec.choose

theorem depthMap_spec (h : IsPieceSystem S K) (k : ℕ) :
    LipschitzWith 1 (depthMap h k) ∧ Surjective (depthMap h k) ∧
      (∀ x y, depthMap h k x = depthMap h k y ↔ x = y ∨ SamePiece S K k x y) ∧
      ∀ x y (r : ℝ), r ≤ dist x y → (∀ a ∈ S k, r ≤ infDist x (K a)) →
        r ≤ dist (depthMap h k x) (depthMap h k y) :=
  (exists_depthCollapse h k).choose_spec.choose_spec.choose_spec

/-- The product of the collapse spaces (countable product metric). -/
def PieceProd (h : IsPieceSystem S K) : Type := ∀ k : ℕ, depthY h k

instance (h : IsPieceSystem S K) : MetricSpace (PieceProd h) := PiCountable.metricSpace

/-- The product map. -/
def prodMap (h : IsPieceSystem S K) (x : X) : PieceProd h := fun k => depthMap h k x

theorem continuous_prodMap (h : IsPieceSystem S K) : Continuous (prodMap h) :=
  continuous_pi fun k => (depthMap_spec h k).1.continuous

/-- The quotient space. -/
abbrev PieceQuot (h : IsPieceSystem S K) : Type := Set.range (prodMap h)

/-- The quotient map. -/
def pieceQuotMap (h : IsPieceSystem S K) (x : X) : PieceQuot h := ⟨prodMap h x, mem_range_self x⟩

theorem continuous_pieceQuotMap (h : IsPieceSystem S K) : Continuous (pieceQuotMap h) :=
  (continuous_prodMap h).subtype_mk _

theorem surjective_pieceQuotMap (h : IsPieceSystem S K) : Surjective (pieceQuotMap h) := by
  rintro ⟨_, x, rfl⟩
  exact ⟨x, rfl⟩

theorem pieceQuotMap_eq_iff (h : IsPieceSystem S K) (x y : X) :
    pieceQuotMap h x = pieceQuotMap h y ↔ x = y ∨ ∀ k, SamePiece S K k x y := by
  rw [pieceQuotMap, pieceQuotMap, Subtype.mk.injEq]
  show (fun k => depthMap h k x) = (fun k => depthMap h k y) ↔ _
  rw [funext_iff]
  simp only [(depthMap_spec h _).2.2.1]
  exact forall_or_left

theorem pieceQuotMap_lowerBound (h : IsPieceSystem S K) (x y : X) (r : ℝ) (hr : r ≤ dist x y)
    (hall : ∀ a ∈ S 0, r ≤ infDist x (K a)) : min 1 r ≤ dist (pieceQuotMap h x) (pieceQuotMap h y) := by
  have h0 : r ≤ dist (depthMap h 0 x) (depthMap h 0 y) := (depthMap_spec h 0).2.2.2 x y r hr hall
  have h1 : min ((2⁻¹ : ℝ) ^ Encodable.encode (0 : ℕ)) (dist (prodMap h x 0) (prodMap h y 0)) ≤
      dist (prodMap h x) (prodMap h y) := PiCountable.min_dist_le_dist_pi _ _ 0
  have h2 : ((2⁻¹ : ℝ) ^ Encodable.encode (0 : ℕ)) = 1 := by simp
  rw [h2] at h1
  show min 1 r ≤ dist (prodMap h x) (prodMap h y)
  exact (min_le_min le_rfl h0).trans h1

theorem isClosedMap_of_lowerBound (h : IsPieceSystem S K) {Y : Type} [MetricSpace Y] {π : X → Y}
    (hπ : Continuous π) (hsurj : Surjective π)
    (hlb : ∀ x y (r : ℝ), r ≤ dist x y → (∀ a ∈ S 0, r ≤ infDist x (K a)) → min 1 r ≤ dist (π x) (π y)) :
    IsClosedMap π := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · intro F _
    have hF : π '' F = ∅ := by
      rw [Set.eq_empty_of_isEmpty F, image_empty]
    rw [hF]
    exact isClosed_empty
  · have hK₀ : IsCompact (pieceStage S K 0 ∪ {x₀}) := (h.isCompact_stage 0).union isCompact_singleton
    refine isClosedMap_of_modulus hπ hsurj hK₀ ⟨x₀, Or.inr rfl⟩ fun ε hε => ⟨min ε 1, lt_min hε one_pos, ?_⟩
    intro x y hlt
    have hall : ∀ a ∈ S 0, min (dist x y) (infDist x (pieceStage S K 0 ∪ {x₀})) ≤ infDist x (K a) :=
      fun a ha => (min_le_right _ _).trans (infDist_le_infDist_of_subset
        ((subset_biUnion_of_mem ha).trans subset_union_left) (h.connected 0 a ha).nonempty)
    have h3 := lt_of_le_of_lt (hlb x y _ (min_le_left _ _) hall) hlt
    rcases le_total 1 (min (dist x y) (infDist x (pieceStage S K 0 ∪ {x₀}))) with h1 | h1
    · rw [min_eq_left h1] at h3
      exact absurd (h3.trans_le (min_le_right _ _)) (lt_irrefl _)
    · rw [min_eq_right h1] at h3
      exact h3.trans_le (min_le_left _ _)

theorem exists_pieceQuotient (h : IsPieceSystem S K) :
    ∃ (Y : Type) (_ : MetricSpace Y) (π : X → Y), IsPieceQuotient S K π :=
  ⟨PieceQuot h, inferInstance, pieceQuotMap h, continuous_pieceQuotMap h, surjective_pieceQuotMap h,
    isClosedMap_of_lowerBound h (continuous_pieceQuotMap h) (surjective_pieceQuotMap h)
      (pieceQuotMap_lowerBound h), pieceQuotMap_eq_iff h⟩

/-! ### A second piece system with the same intersection -/

theorem IsPieceSystem.forall_samePiece_iff (h : IsPieceSystem S K) (x y : X) :
    (∀ n, SamePiece S K n x y) ↔
      x ∈ ⋂ n, pieceStage S K n ∧ y ∈ connectedComponentIn (⋂ n, pieceStage S K n) x := by
  constructor
  · intro hs
    have hx : x ∈ ⋂ n, pieceStage S K n := mem_iInter.2 fun n => by
      obtain ⟨a, ha, hxa, -⟩ := hs n
      exact mem_biUnion ha hxa
    refine ⟨hx, ?_⟩
    rw [← h.fibre_eq_component hx]
    exact hs
  · rintro ⟨hx, hy⟩
    rw [← h.fibre_eq_component hx] at hy
    exact hy

/-! ### Approximation by homeomorphisms -/

/-- The shrinking homeomorphisms of the stages from depth `m` on also fix the closure of the complement of the
stage of depth `m`. -/
theorem shrinksInside_closure {T : ℕ → Set X} {A : Set X} (hsh : ShrinksInside T A)
    (hnest : ∀ i, T (i + 1) ⊆ T i) (m : ℕ) : ShrinksInside (fun i => T (max i m)) (A ∪ closure (T m)ᶜ) := by
  have hanti : Antitone T := antitone_nat_of_succ_le hnest
  intro i ε hε
  obtain ⟨j, g, hA, hsupp, hcomp, hsmall⟩ := hsh (max i m) ε hε
  refine ⟨j, g, ?_, hsupp, hcomp, ?_⟩
  · rintro x (hx | hx)
    · exact hA x hx
    · have hcl : IsClosed {y : X | g y = y} := isClosed_eq g.continuous continuous_id
      have hsub : (T m)ᶜ ⊆ {y : X | g y = y} := fun y hy =>
        hsupp y fun h' => hy (hanti (le_max_right i m) h')
      exact closure_minimal hsub hcl hx
  · intro x hx x' hx'
    exact hsmall x (hanti (le_max_left j m) hx) x' (connectedComponentIn_mono x (hanti (le_max_left j m)) hx')

theorem exists_homeomorph_of_pieceQuotient (h : IsPieceSystem S K) {Y : Type} [MetricSpace Y] {π : X → Y}
    (hq : IsPieceQuotient S K π) {A : Set X} (hsh : ShrinksInside (pieceStage S K) A) (m : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ g : X ≃ₜ Y, (∀ x, dist (g x) (π x) < ε) ∧ (∀ x, x ∉ pieceStage S K m → g x = π x) ∧
      ∀ x ∈ A, g x = π x := by
  obtain ⟨hπ, hsurj, hclosed, hfib⟩ := hq
  have hT := definingSequenceData_of_pieceSystem h hπ hfib
  have hnest : ∀ i, pieceStage S K (i + 1) ⊆ pieceStage S K i := fun i => h.stage_anti (Nat.le_succ i)
  have hanti : Antitone (pieceStage S K) := antitone_nat_of_succ_le hnest
  have hsupp : SupportedIn π (pieceStage S K m) :=
    { isCompact := h.isCompact_stage m
      saturated := by
        intro x hx y hy
        rcases (hfib y x).1 hy with rfl | hs
        · exact hx
        · obtain ⟨a, ha, hya, -⟩ := hs m
          exact mem_biUnion ha hya
      singleton_of_notMem := by
        intro x hx x' hx'
        rcases (hfib x' x).1 hx' with e | hs
        · exact e
        · obtain ⟨a, ha, -, hxa⟩ := hs m
          exact absurd (mem_biUnion ha hxa) hx }
  have hrel := nearHomeomorphismRel_restrictPiece hπ (hT.shift hnest m) (shrinksInside_closure hsh hnest m)
    (h.isCompact_stage m) (fun i => hanti (le_max_right i m))
  have hrel' : NearHomeomorphismRel (restrictPiece π (pieceStage S K m))
      {x : ↥(pieceStage S K m) | (x : X) ∈ frontier (pieceStage S K m) ∨ (x : X) ∈ A} :=
    hrel.mono_set fun x hx => by
      rcases hx with hx | hx
      · have hx' : (x : X) ∈ closure (pieceStage S K m) ∩ closure (pieceStage S K m)ᶜ := by
          rw [← frontier_eq_closure_inter_closure]
          exact hx
        exact Or.inr hx'.2
      · exact Or.inl hx
  exact exists_homeomorph_glue_rel hπ hsurj hclosed hsupp hrel' hε

end

/-- **The decomposition of a piece system.** -/
theorem pieceQuotient_holds : pieceQuotientTarget := by
  intro X _ ι S K h
  refine ⟨exists_pieceQuotient h, ?_⟩
  intro Y _ π hq
  refine ⟨definingSequenceData_of_pieceSystem h hq.1 hq.2.2.2, ?_, ?_, ?_,
    fun A hsh m ε hε => exists_homeomorph_of_pieceQuotient h hq hsh m hε⟩
  · intro x hx
    rw [← h.fibre_eq_component hx]
    ext y
    simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
    rw [hq.2.2.2 y x]
    constructor
    · rintro (rfl | hs)
      · intro n
        obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 (mem_iInter.1 hx n)
        exact ⟨a, ha, hya, hya⟩
      · exact fun n => samePiece_symm (hs n)
    · exact fun hs => Or.inr fun n => samePiece_symm (hs n)
  · intro x hx
    ext y
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro hy
      rcases (hq.2.2.2 y x).1 hy with e | hs
      · exact e
      · exfalso
        refine hx (mem_iInter.2 fun n => ?_)
        obtain ⟨a, ha, -, hxa⟩ := hs n
        exact mem_biUnion ha hxa
    · rintro rfl
      rfl
  · intro ι' S' K' h' heq
    refine ⟨hq.1, hq.2.1, hq.2.2.1, fun x y => ?_⟩
    rw [hq.2.2.2 x y, h.forall_samePiece_iff, h'.forall_samePiece_iff, heq]

end Poincare4D.PieceQuotient
