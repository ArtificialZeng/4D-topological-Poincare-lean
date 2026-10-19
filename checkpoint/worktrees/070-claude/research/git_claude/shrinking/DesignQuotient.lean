import DesignDefining
import WhiteheadQuotient
import Mathlib.Topology.MetricSpace.PiNat

/-!
# The actual quotient of a design's branch decomposition (CL-003-WHQUOTIENT second consumer; CL-003-DESIGNQUOTIENT)

* `exists_finiteCollapse`: finitely many pairwise disjoint nonempty compact sets of a metric space can be collapsed,
  each to its own point, by a 1-Lipschitz surjection onto a metric space with exactly these fibres (iterating
  `collapseMap` of `WhiteheadQuotient.lean` along a list).
* For a design tree `D` and root chart `e`: collapsing the tori of depth `k` gives `πk k`; the product over all
  depths (Mathlib's countable product metric `PiCountable.metricSpace`, inducing the product topology), corestricted to
  its range, is an actual map `designQuotMap D e he : X → DesignQuot D e he` onto a metric space, continuous and
  surjective, with exactly the branch fibres `π x = π y ↔ x = y ∨ ∀ k, D.sameTorus e k x y`.
* Hence `DefiningSequenceData` and `ShrinkableRel ... (e '' (relPlane ∩ solidTorus 2))` for this actual map, with
  no hypothesis left. The single continuum (`WhiteheadQuotient.lean`) is a separate, simpler instance.
* `exists_designQuotient_ambient`: the packet's literal form, domain `Ambient`; nonvacuity
  `exists_designQuotient_uniformTree_model` (identity chart, uniform trees).
* Metric lower bound (added 2026-10-19 under the user's authorization, CL-003-DESIGNAMBIENT): the finite collapse
  also records `r ≤ dist x y → (∀ C ∈ l, r ≤ infDist x C) → r ≤ dist (π x) (π y)`, hence
  `designQuotMap_lowerBound : min 1 (min (dist x y) (infDist x (D.stage e 0))) ≤ dist (π x) (π y)`. This is the
  metric data from which `DesignProperQuotient.lean` proves that `π` is a closed map.
* Not claimed here: identification with an arbitrary Casson handle. The near-homeomorphism on all of `X` is proved
  downstream, in `DesignAmbientEquivalence.lean`.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Topology Function

universe u

/-! ### Collapsing finitely many disjoint compact sets -/

theorem mem_image_iff_of_fib {X Y : Type*} {π : X → Y} {C : Set X} {l : List (Set X)}
    (hfib : ∀ x y, π x = π y ↔ x = y ∨ ∃ D ∈ l, x ∈ D ∧ y ∈ D) (hd : ∀ D ∈ l, Disjoint C D) (x : X) :
    π x ∈ π '' C ↔ x ∈ C := by
  constructor
  · rintro ⟨c, hc, hcx⟩
    rcases (hfib c x).1 hcx with rfl | ⟨D, hD, hcD, -⟩
    · exact hc
    · exact absurd hcD (Set.disjoint_left.1 (hd D hD) hc)
  · exact fun h => ⟨x, h, rfl⟩

/-- **Finite collapse.** -/
theorem exists_finiteCollapse {X : Type u} [MetricSpace X] (l : List (Set X)) (hc : ∀ C ∈ l, IsCompact C)
    (hne : ∀ C ∈ l, C.Nonempty) (hd : l.Pairwise Disjoint) :
    ∃ (Y : Type u) (_inst : MetricSpace Y) (π : X → Y), LipschitzWith 1 π ∧ Surjective π ∧
      (∀ x y, π x = π y ↔ x = y ∨ ∃ C ∈ l, x ∈ C ∧ y ∈ C) ∧
      ∀ x y (r : ℝ), r ≤ dist x y → (∀ C ∈ l, r ≤ infDist x C) → r ≤ dist (π x) (π y) := by
  induction l with
  | nil => exact ⟨X, inferInstance, id, LipschitzWith.id, surjective_id, fun x y => by simp, fun x y r h _ => h⟩
  | cons C l ih =>
    obtain ⟨Y, inst, π, hlip, hsurj, hfib, hlb⟩ := ih (fun D hD => hc D (List.mem_cons_of_mem C hD))
      (fun D hD => hne D (List.mem_cons_of_mem C hD)) (List.pairwise_cons.1 hd).2
    have hCd : ∀ D ∈ l, Disjoint C D := (List.pairwise_cons.1 hd).1
    have hCc : IsCompact (π '' C) := (hc C List.mem_cons_self).image hlip.continuous
    have hCne : (π '' C).Nonempty := (hne C List.mem_cons_self).image π
    refine ⟨Collapse (π '' C), inferInstance, collapseMap (π '' C) ∘ π, ?_, ?_, ?_, ?_⟩
    · simpa using (lipschitzWith_collapseMap (π '' C)).comp hlip
    · exact (surjective_collapseMap _).comp hsurj
    · intro x y
      show collapseMap (π '' C) (π x) = collapseMap (π '' C) (π y) ↔ _
      rw [collapseMap_eq_iff _ hCc.isClosed hCne, hfib, mem_image_iff_of_fib hfib hCd,
        mem_image_iff_of_fib hfib hCd]
      simp only [List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
    · intro x y r hr hall
      show r ≤ collapseDist (π '' C) (π x) (π y)
      have h1 : r ≤ dist (π x) (π y) := hlb x y r hr fun D hD => hall D (List.mem_cons_of_mem C hD)
      have h2 : r ≤ infDist (π x) (π '' C) := by
        rw [le_infDist hCne]
        rintro _ ⟨c, hc', rfl⟩
        exact hlb x c r ((hall C List.mem_cons_self).trans (infDist_le_dist_of_mem hc'))
          fun D hD => hall D (List.mem_cons_of_mem C hD)
      unfold collapseDist
      exact le_min h1 (le_add_of_le_of_nonneg h2 infDist_nonneg)

/-! ### The design quotient -/

namespace DesignTree

variable (D : DesignTree) {X : Type u} [MetricSpace X] (e : OpenPartialHomeomorph Ambient X)
  (he : solidTorus 2 ⊆ e.source)

/-- The tori of depth `k`, as a list. -/
def torusList (k : ℕ) : List (Set X) := (Finset.univ : Finset (D.N k)).toList.map (D.torus e k)

include he

theorem torusList_spec (k : ℕ) : (∀ C ∈ D.torusList e k, IsCompact C) ∧ (∀ C ∈ D.torusList e k, C.Nonempty) ∧
    (D.torusList e k).Pairwise Disjoint := by
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hC
    exact D.isCompact_torus e he k a
  · intro C hC
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hC
    exact ((isConnected_solidTorus (by norm_num)).nonempty).image _
  · unfold torusList
    rw [List.pairwise_map]
    exact (Finset.nodup_toList _).imp fun hab => D.torus_disjoint e he k hab

omit he in
theorem mem_torusList_iff (k : ℕ) (x y : X) :
    (∃ C ∈ D.torusList e k, x ∈ C ∧ y ∈ C) ↔ D.sameTorus e k x y := by
  unfold torusList sameTorus
  constructor
  · rintro ⟨C, hC, hx, hy⟩
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hC
    exact ⟨a, hx, hy⟩
  · rintro ⟨a, hx, hy⟩
    exact ⟨_, List.mem_map.2 ⟨a, Finset.mem_toList.2 (Finset.mem_univ a), rfl⟩, hx, hy⟩

theorem exists_depthCollapse (k : ℕ) :
    ∃ (Y : Type u) (_inst : MetricSpace Y) (π : X → Y), LipschitzWith 1 π ∧ Surjective π ∧
      (∀ x y, π x = π y ↔ x = y ∨ D.sameTorus e k x y) ∧
      ∀ x y (r : ℝ), r ≤ dist x y → (∀ a, r ≤ infDist x (D.torus e k a)) → r ≤ dist (π x) (π y) := by
  obtain ⟨hc, hne, hd⟩ := D.torusList_spec e he k
  obtain ⟨Y, inst, π, hlip, hsurj, hfib, hlb⟩ := exists_finiteCollapse (D.torusList e k) hc hne hd
  refine ⟨Y, inst, π, hlip, hsurj, fun x y => by rw [hfib, D.mem_torusList_iff],
    fun x y r hr hall => hlb x y r hr fun C hC => ?_⟩
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hC
  exact hall a

/-- The collapse space of the tori of depth `k`. -/
def depthY (k : ℕ) : Type u := (D.exists_depthCollapse e he k).choose

instance (k : ℕ) : MetricSpace (D.depthY e he k) := (D.exists_depthCollapse e he k).choose_spec.choose

/-- The collapse of the tori of depth `k`. -/
def depthMap (k : ℕ) : X → D.depthY e he k := (D.exists_depthCollapse e he k).choose_spec.choose_spec.choose

theorem depthMap_spec (k : ℕ) : LipschitzWith 1 (D.depthMap e he k) ∧ Surjective (D.depthMap e he k) ∧
    (∀ x y, D.depthMap e he k x = D.depthMap e he k y ↔ x = y ∨ D.sameTorus e k x y) ∧
    ∀ x y (r : ℝ), r ≤ dist x y → (∀ a, r ≤ infDist x (D.torus e k a)) →
      r ≤ dist (D.depthMap e he k x) (D.depthMap e he k y) :=
  (D.exists_depthCollapse e he k).choose_spec.choose_spec.choose_spec

/-- The product of the depth collapses (countable product metric). -/
def DesignProd : Type u := ∀ k : ℕ, D.depthY e he k

instance : MetricSpace (D.DesignProd e he) := PiCountable.metricSpace

/-- The product map. -/
def prodMap (x : X) : D.DesignProd e he := fun k => D.depthMap e he k x

omit he in
/-- The countable product metric induces exactly the product topology. -/
theorem designProd_topology (he : solidTorus 2 ⊆ e.source) :
    (inferInstance : TopologicalSpace (D.DesignProd e he)) =
      (Pi.topologicalSpace : TopologicalSpace (∀ k : ℕ, D.depthY e he k)) := rfl

theorem continuous_prodMap : Continuous (D.prodMap e he) :=
  continuous_pi fun k => (D.depthMap_spec e he k).1.continuous

/-- **The actual quotient space** of the design's branch decomposition. -/
abbrev DesignQuot : Type u := Set.range (D.prodMap e he)

/-- **The actual quotient map** of the design's branch decomposition. -/
def designQuotMap (x : X) : D.DesignQuot e he := ⟨D.prodMap e he x, mem_range_self x⟩

theorem continuous_designQuotMap : Continuous (D.designQuotMap e he) :=
  (D.continuous_prodMap e he).subtype_mk _

theorem surjective_designQuotMap : Surjective (D.designQuotMap e he) := by
  rintro ⟨_, x, rfl⟩
  exact ⟨x, rfl⟩

/-- **The fibres of the design quotient map**: exactly the branches. -/
theorem designQuotMap_eq_iff (x y : X) :
    D.designQuotMap e he x = D.designQuotMap e he y ↔ x = y ∨ ∀ k, D.sameTorus e k x y := by
  rw [designQuotMap, designQuotMap, Subtype.mk.injEq]
  show (fun k => D.depthMap e he k x) = (fun k => D.depthMap e he k y) ↔ _
  rw [funext_iff]
  simp only [(D.depthMap_spec e he _).2.2.1]
  exact forall_or_left

/-- The defining-sequence data, for the actual design quotient map. -/
theorem definingSequenceData_designQuotMap :
    Poincare4D.BingShrinking.DefiningSequenceData (D.designQuotMap e he) (D.stage e) :=
  D.definingSequenceData_stage e he _ (D.continuous_designQuotMap e he) (D.designQuotMap_eq_iff e he)

/-- **The actual quotient map of a design is relatively shrinkable** (Step 1 and Lemma 8.1 at the root disk). -/
theorem shrinkableRel_designQuotMap :
    Poincare4D.BingShrinking.ShrinkableRel (D.designQuotMap e he) (e '' (relPlane ∩ solidTorus 2)) :=
  D.shrinkableRel_stage e he _ (D.continuous_designQuotMap e he) (D.designQuotMap_eq_iff e he)

omit he in
theorem torus_zero_eq (a : D.N 0) : D.torus e 0 a = D.stage e 0 := by
  ext x
  constructor
  · intro hx
    exact mem_iUnion.2 ⟨a, hx⟩
  · intro hx
    obtain ⟨b, hb⟩ := mem_iUnion.1 hx
    rwa [show b = a from (D.uniq.uniq b).trans (D.uniq.uniq a).symm] at hb

/-- **Metric lower bound of the actual design quotient map** (from the depth-0 coordinate). -/
theorem designQuotMap_lowerBound (x y : X) :
    min 1 (min (dist x y) (infDist x (D.stage e 0))) ≤ dist (D.designQuotMap e he x) (D.designQuotMap e he y) := by
  have h0 : min (dist x y) (infDist x (D.stage e 0)) ≤ dist (D.depthMap e he 0 x) (D.depthMap e he 0 y) :=
    (D.depthMap_spec e he 0).2.2.2 x y _ (min_le_left _ _) fun a => by
      rw [D.torus_zero_eq e a]
      exact min_le_right _ _
  have h1 : min ((2⁻¹ : ℝ) ^ Encodable.encode (0 : ℕ)) (dist (D.prodMap e he x 0) (D.prodMap e he y 0)) ≤
      dist (D.prodMap e he x) (D.prodMap e he y) := PiCountable.min_dist_le_dist_pi _ _ 0
  have h2 : ((2⁻¹ : ℝ) ^ Encodable.encode (0 : ℕ)) = 1 := by simp
  rw [h2] at h1
  show min 1 (min (dist x y) (infDist x (D.stage e 0))) ≤ dist (D.prodMap e he x) (D.prodMap e he y)
  exact (min_le_min le_rfl h0).trans h1

end DesignTree

/-! ### The packet's literal form (CL-003-DESIGNQUOTIENT): the domain is `Ambient` -/

/-- **CL-003-DESIGNQUOTIENT.** For the actual stages `D.stage e` of any design tree `D` in any root chart `e` of
`Ambient` with `solidTorus 2 ⊆ e.source`: an actual metric space `Y` and a continuous surjection `π : Ambient → Y`
with exactly the branch fibres, its defining-sequence data and its relative shrinkability at the root disk. -/
theorem exists_designQuotient_ambient (D : DesignTree) (e : OpenPartialHomeomorph Ambient Ambient)
    (he : solidTorus 2 ⊆ e.source) :
    ∃ (Y : Type) (_inst : MetricSpace Y) (π : Ambient → Y), Continuous π ∧ Surjective π ∧
      (∀ x y, π x = π y ↔ x = y ∨ ∀ k, D.sameTorus e k x y) ∧
      Poincare4D.BingShrinking.DefiningSequenceData π (D.stage e) ∧
      Poincare4D.BingShrinking.ShrinkableRel π (e '' (relPlane ∩ solidTorus 2)) :=
  ⟨D.DesignQuot e he, inferInstance, D.designQuotMap e he, D.continuous_designQuotMap e he,
    D.surjective_designQuotMap e he, D.designQuotMap_eq_iff e he, D.definingSequenceData_designQuotMap e he,
    D.shrinkableRel_designQuotMap e he⟩

/-- Nonvacuity: the model chart (identity of `Ambient`) and every uniform design tree `uniformTree r s`. -/
theorem exists_designQuotient_uniformTree_model (r : ℕ) (s : Fin r → Bool) :
    ∃ (Y : Type) (_inst : MetricSpace Y) (π : Ambient → Y), Continuous π ∧ Surjective π ∧
      (∀ x y, π x = π y ↔ x = y ∨
        ∀ k, (uniformTree r s).sameTorus (OpenPartialHomeomorph.refl Ambient) k x y) ∧
      Poincare4D.BingShrinking.DefiningSequenceData π
        ((uniformTree r s).stage (OpenPartialHomeomorph.refl Ambient)) ∧
      Poincare4D.BingShrinking.ShrinkableRel π
        ((OpenPartialHomeomorph.refl Ambient) '' (relPlane ∩ solidTorus 2)) :=
  exists_designQuotient_ambient (uniformTree r s) (OpenPartialHomeomorph.refl Ambient) (fun _ _ => mem_univ _)

#print axioms Poincare4D.BingShrinking.Whitehead.exists_finiteCollapse
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.designProd_topology
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.continuous_designQuotMap
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.surjective_designQuotMap
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.designQuotMap_eq_iff
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.definingSequenceData_designQuotMap
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.shrinkableRel_designQuotMap
#print axioms Poincare4D.BingShrinking.Whitehead.exists_designQuotient_ambient
#print axioms Poincare4D.BingShrinking.Whitehead.exists_designQuotient_uniformTree_model

end Poincare4D.BingShrinking.Whitehead
