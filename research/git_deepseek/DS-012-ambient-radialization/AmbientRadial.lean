import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Compactness.Compact
import DS003CorridorsReview
import CountableRadialSelection
import BoundedFinitePointMove
import LocallyFinitePasting

/-!
# DS-012: ambient radialization of the original centers

`E4 = ℝ^4`, `P0 = {0}ᶜ`, `q : ι → P0` an injective locally finite family of centers inside the bound
`5/16`.  This file builds, step by step, an actual `H : P0 ≃ₜ P0` fixing the complement of the bound,
keeping the centers inside the bound and putting them on pairwise disjoint whole positive rays, with
finitely many centers outside any `ε`-ball.

Step 1 (this file's first part): the separated locally finite open neighborhoods around the centers,
inside the bound, via the accepted `DisjointCorridors.exists_locallyFinite_disjoint_open_thickenings`.
-/

noncomputable section

set_option autoImplicit false

open Set Metric
open scoped Topology

namespace DSTubeModel

abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The punctured space, the ambient space of the centers. -/
abbrev P0 := ({0}ᶜ : Set E4)

/-- The whole positive ray through a nonzero point. -/
def posRay (x : E4) : Set E4 := {y : E4 | ∃ t : ℝ, 0 < t ∧ y = t • x}

variable {ι : Type*} [Countable ι]

/-- The bound used by the task. -/
def bound : ℝ := 5 / 16

theorem bound_pos : 0 < bound := by norm_num [bound]

/-- The ball of radius `bound` (inside `E4`), as a subset of `P0`. -/
def boundSet : Set P0 := {x : P0 | ‖(x : E4)‖ < bound}

theorem mem_boundSet_iff {x : P0} : x ∈ boundSet ↔ ‖(x : E4)‖ < bound := Iff.rfl

/-- **Step 1**: separated locally finite open neighborhoods of the original centers, inside the
bound, with disjoint closures. -/
theorem exists_neighborhoods (q : ι → P0) (hinj : Function.Injective q)
    (hLF : LocallyFinite (fun i => ({q i} : Set P0)))
    (hbound : ∀ i, (q i) ∈ boundSet) :
    ∃ U : ι → Set P0, (∀ i, IsOpen (U i)) ∧ (∀ i, q i ∈ U i) ∧
      (∀ i, closure (U i) ⊆ boundSet) ∧
      (∀ i j, i ≠ j → Disjoint (closure (U i)) (closure (U j))) ∧
      LocallyFinite U := by
  classical
  have hS : ∀ i : ι, IsClosed ({q i} : Set P0) := fun i => isClosed_singleton
  have hdisj : ∀ i j : ι, i ≠ j → Disjoint ({q i} : Set P0) ({q j} : Set P0) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hx hy
    simp only [Set.mem_singleton_iff] at hx hy
    exact hij (hinj (hx.symm.trans hy))
  have hW : ∀ _ : ι, IsOpen (boundSet : Set P0) :=
    fun _ => isOpen_lt (Continuous.norm continuous_subtype_val) continuous_const
  have hSW : ∀ i : ι, ({q i} : Set P0) ⊆ boundSet := by
    intro i x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact hbound i
  obtain ⟨U, hU, hSU, hcl, hdisjU, hLFU⟩ :=
    DisjointCorridors.exists_locallyFinite_disjoint_open_thickenings
      (fun i => ({q i} : Set P0)) (fun _ => boundSet) hS hLF hdisj hW hSW
  exact ⟨U, hU, fun i => hSU i (Set.mem_singleton _), hcl, hdisjU, hLFU⟩


/-- **Step 2**: around each center there is a small closed ball (in `E4`) that avoids the origin,
lies inside the chosen neighborhood (as points of `P0`) and stays inside the bound. -/
theorem exists_ball (q : P0) (U : Set P0) (hU : IsOpen U) (hq : q ∈ U)
    (hcl : closure U ⊆ boundSet) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ z : E4, z ∈ Metric.closedBall (q : E4) ε → z ≠ 0) ∧
      (∀ z : E4, ∀ hz : z ≠ 0, z ∈ Metric.closedBall (q : E4) ε →
        (⟨z, by simpa using hz⟩ : P0) ∈ U) ∧
      (∀ z : E4, z ∈ Metric.closedBall (q : E4) ε → ‖z‖ < bound) := by
  classical
  have hqne : (q : E4) ≠ 0 := q.2
  have hqbound : ‖(q : E4)‖ < bound := hcl (subset_closure hq)
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.mp hU q hq
  have hnq : 0 < ‖(q : E4)‖ := norm_pos_iff.mpr hqne
  have hbq : 0 < bound - ‖(q : E4)‖ := sub_pos.mpr hqbound
  set ε : ℝ := min (ρ / 2) (min (‖(q : E4)‖ / 2) ((bound - ‖(q : E4)‖) / 2)) with hεdef
  have hε : 0 < ε := by
    rw [hεdef]
    positivity
  have hερ : ε ≤ ρ / 2 := by rw [hεdef]; exact min_le_left _ _
  have hεq : ε ≤ ‖(q : E4)‖ / 2 := by
    rw [hεdef]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hεb : ε ≤ (bound - ‖(q : E4)‖) / 2 := by
    rw [hεdef]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨ε, hε, ?_, ?_, ?_⟩
  · intro z hz h0
    have h1 : dist z (q : E4) ≤ ε := Metric.mem_closedBall.mp hz
    have h2 : ‖z‖ = 0 := by rw [h0]; exact norm_zero
    have h4 : ‖(q : E4)‖ ≤ ‖z‖ + dist z (q : E4) := by
      have h := norm_sub_le z (z - (q : E4))
      rw [show z - (z - (q : E4)) = (q : E4) by abel] at h
      rwa [dist_eq_norm]
    linarith
  · intro z hz hzmem
    have h1 : dist z (q : E4) ≤ ε := Metric.mem_closedBall.mp hzmem
    have h3 : dist (⟨z, by simpa using hz⟩ : P0) q ≤ ρ / 2 := by
      show dist z (q : E4) ≤ ρ / 2
      exact h1.trans hερ
    apply hρU
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt h3 (by linarith)
  · intro z hz
    have h1 : dist z (q : E4) ≤ ε := Metric.mem_closedBall.mp hz
    have h3 : dist z (q : E4) ≤ (bound - ‖(q : E4)‖) / 2 := h1.trans hεb
    have h4 : ‖z‖ ≤ ‖(q : E4)‖ + dist z (q : E4) := by
      have h := norm_sub_le (q : E4) (z - (q : E4))
      rw [show (q : E4) - (z - (q : E4)) = (q : E4) + ((q : E4) - z) by abel] at h
      have h' : ‖z‖ = ‖(q : E4) + (z - (q : E4))‖ := by abel_nf
      rw [h'] 
      calc ‖(q : E4) + (z - (q : E4))‖ ≤ ‖(q : E4)‖ + ‖z - (q : E4)‖ := norm_add_le _ _
        _ = ‖(q : E4)‖ + dist z (q : E4) := by rw [dist_eq_norm]
    linarith


/-- **Step 3**: choose one nonzero point in each available open ball, with pairwise disjoint whole
positive rays.  The countable index set is injected into `ℕ`, unused `ℕ`-indices get `univ`, and the
accepted radial selection runs on `ℕ`. -/
theorem exists_radial_selection (B : ι → Set E4) (hB : ∀ i, IsOpen (B i))
    (hne : ∀ i, (B i).Nonempty) (h0 : ∀ i, (0 : E4) ∉ B i) :
    ∃ b : ι → E4, (∀ i, b i ∈ B i) ∧ (∀ i, b i ≠ 0) ∧
      ∀ i j, i ≠ j → Disjoint (posRay (b i)) (posRay (b j)) := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  -- the ℕ-indexed family: the prescribed ball at used indices, `univ` elsewhere
  set U' : ℕ → Set E4 := fun n => if h : ∃ i, e i = n then B (Classical.choose h) else Set.univ
    with hU'
  have hU'_open : ∀ n, IsOpen (U' n) := by
    intro n
    by_cases h : ∃ i, e i = n
    · have hU'n : U' n = B (Classical.choose h) := by
        rw [hU']; exact dif_pos h
      rw [hU'n]; exact hB _
    · have hU'n : U' n = Set.univ := by
        rw [hU']; exact dif_neg h
      rw [hU'n]; exact isOpen_univ
  have hU'_ne : ∀ n, (U' n).Nonempty := by
    intro n
    by_cases h : ∃ i, e i = n
    · have hU'n : U' n = B (Classical.choose h) := by
        rw [hU']; exact dif_pos h
      rw [hU'n]; exact hne _
    · have hU'n : U' n = Set.univ := by
        rw [hU']; exact dif_neg h
      rw [hU'n]; exact Set.univ_nonempty
  obtain ⟨q', hq'U, hq'0, hq'disj⟩ :=
    CountableRadialSelection.exists_disjoint_positive_stems U' hU'_open hU'_ne
  refine ⟨fun i => q' (e i), ?_, ?_, ?_⟩
  · -- the selected point at a used index lies in the prescribed ball
    intro i
    have hex : ∃ j, e j = e i := ⟨i, rfl⟩
    have hU'eq : U' (e i) = B (Classical.choose hex) := by
      rw [hU']
      exact dif_pos hex
    have hch : Classical.choose hex = i := he (Classical.choose_spec hex)
    have hmem : q' (e i) ∈ B (Classical.choose hex) := by
      rw [← hU'eq]; exact hq'U (e i)
    rwa [hch] at hmem
  · intro i
    exact hq'0 (e i)
  · intro i j hij
    have heij : e i ≠ e j := fun h => hij (he h)
    exact hq'disj (e i) (e j) heij


/-- A homeomorphism of `E4` fixing the origin restricts to the punctured space. -/
theorem exists_punctured (h : E4 ≃ₜ E4) (h0 : h 0 = 0) :
    ∃ h' : P0 ≃ₜ P0, ∀ x : P0, ((h' x : E4)) = h (x : E4) := by
  have hne : ∀ x : E4, x ≠ 0 → h x ≠ 0 := by
    intro x hx hh
    exact hx (h.injective (hh.trans h0.symm))
  have hne' : ∀ x : E4, x ≠ 0 → h.symm x ≠ 0 := by
    intro x hx hh
    apply hx
    calc x = h (h.symm x) := (h.apply_symm_apply x).symm
      _ = h 0 := by rw [hh]
      _ = 0 := h0
  let f : P0 → P0 := fun x => ⟨h (x : E4), hne (x : E4) x.2⟩
  let g : P0 → P0 := fun x => ⟨h.symm (x : E4), hne' (x : E4) x.2⟩
  have hf : Continuous f :=
    Continuous.subtype_mk (h.continuous.comp continuous_subtype_val)
      (fun x => hne (x : E4) x.2)
  have hg : Continuous g :=
    Continuous.subtype_mk (h.symm.continuous.comp continuous_subtype_val)
      (fun x => hne' (x : E4) x.2)
  have hfg : Function.LeftInverse g f := by
    intro x
    apply Subtype.ext
    show h.symm (h (x : E4)) = (x : E4)
    exact h.symm_apply_apply (x : E4)
  have hgf : Function.RightInverse g f := by
    intro x
    apply Subtype.ext
    show h (h.symm (x : E4)) = (x : E4)
    exact h.apply_symm_apply (x : E4)
  refine ⟨Homeomorph.mk (Equiv.mk f g hfg hgf) hf hg, ?_⟩
  intro x
  rfl

/-- **Step 4**: for each center, an actual homeomorphism of `P0` moving it to the selected point,
fixing everything outside the center's ball. -/
theorem exists_moves (B : ι → Set E4) (hB : ∀ i, IsOpen (B i))
    (hBc : ∀ i, IsPreconnected (B i)) (q : ι → P0) (hq : ∀ i, (q i : E4) ∈ B i)
    (b : ι → E4) (hb : ∀ i, b i ∈ B i) (hb0 : ∀ i, b i ≠ 0)
    (h0 : ∀ i, (0 : E4) ∉ B i) :
    ∃ h : ι → (P0 ≃ₜ P0),
      (∀ i, (h i) (q i) = (⟨b i, by simpa using hb0 i⟩ : P0)) ∧
      (∀ i (x : P0), (x : E4) ∉ B i → (h i) x = x) := by
  classical
  have key : ∀ i, ∃ h' : P0 ≃ₜ P0,
      h' (q i) = (⟨b i, by simpa using hb0 i⟩ : P0) ∧
      (∀ x : P0, (x : E4) ∉ B i → h' x = x) := by
    intro i
    obtain ⟨H, hHfix, hHmove⟩ :=
      BoundedFinitePointMove.exists_move_in_open (hB i) (hBc i) (hq i) (hb i)
    have hH0 : H 0 = 0 := by
      have h0not : (0 : E4) ∉ B i := h0 i
      exact hHfix (by simpa using h0not)
    obtain ⟨H', hH'⟩ := exists_punctured H hH0
    refine ⟨H', ?_, ?_⟩
    · apply Subtype.ext
      rw [hH']
      exact hHmove
    · intro x hx
      apply Subtype.ext
      rw [hH']
      exact hHfix (by simpa using hx)
  choose h hprop using key
  exact ⟨h, fun i => (hprop i).1, fun i => (hprop i).2⟩


/-- The union of a locally finite family of closed sets is closed (the support union used by the
pasting). -/
theorem isClosed_iUnion_of_locallyFinite {S : ι → Set P0} (hS : ∀ i, IsClosed (S i))
    (hLF : LocallyFinite S) : IsClosed (⋃ i, S i) :=
  hLF.isClosed_iUnion hS





/-- A homeomorphism fixing the complement of a set preserves that set. -/
theorem image_eq_of_fixes_compl {g : P0 ≃ₜ P0} {B : Set P0}
    (hfix : ∀ x, x ∉ B → g x = x) : g '' B = B := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_contra hc
    have h2 : g (g x) = g x := hfix (g x) hc
    have h3 : g x = x := g.injective h2
    exact hc (h3.symm ▸ hx)
  · intro hy
    refine ⟨g.symm y, ?_, g.apply_symm_apply y⟩
    by_contra hc
    have h2 : g (g.symm y) = g.symm y := hfix (g.symm y) hc
    rw [g.apply_symm_apply] at h2
    exact hc (h2 ▸ hy)

/-- Around a point of one member of a locally finite family of pairwise disjoint closed sets, the
union of all the *other* members is closed and avoids the point; hence its complement is a
neighbourhood of the point. -/
theorem mem_nhds_compl_iUnion {S : ι → Set P0} (hLF : LocallyFinite S)
    (hS : ∀ i, IsClosed (S i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j)) (x : P0) (i : ι) (hi : x ∈ S i) :
    ((⋃ j ∈ {j : ι | j ≠ i}, S j)ᶜ) ∈ nhds x := by
  have hsub : LocallyFinite (fun j : {j : ι // j ≠ i} => S ↑j) :=
    hLF.comp_injective (fun a b hab => Subtype.ext hab)
  have hclosed : IsClosed (⋃ j ∈ {j : ι | j ≠ i}, S j) := by
    rw [Set.biUnion_eq_iUnion]
    exact hsub.isClosed_iUnion (fun j => hS _)
  have hxnot : x ∉ ⋃ j ∈ {j : ι | j ≠ i}, S j := by
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
    rintro ⟨j, hj, hxj⟩
    exact hj (by
      by_contra hji
      exact Set.disjoint_left.mp (hdisj j i hji) hxj hi)
  exact hclosed.isOpen_compl.mem_nhds hxnot



/-- **Step 6**: paste the local homeomorphisms supported on the pairwise disjoint closed sets
`closure (U i)`; the pasted map is `h i` on the support of `i` and the identity outside the union. -/
theorem exists_paste (U : ι → Set P0) (hU : ∀ i, IsOpen (U i))
    (hUdisj : ∀ i j, i ≠ j → Disjoint (closure (U i)) (closure (U j)))
    (hLF : LocallyFinite U)
    (B : ι → Set P0) (hBsub : ∀ i, B i ⊆ U i)
    (h : ι → P0 ≃ₜ P0)
    (hfix : ∀ i, ∀ x : P0, x ∉ B i → h i x = x) :
    ∃ H : P0 ≃ₜ P0,
      (∀ i (x : P0), x ∈ closure (U i) → H x = h i x) ∧
      (∀ x : P0, x ∉ ⋃ i, closure (U i) → H x = x) := by
  classical
  have hinv_cl : ∀ i, h i '' closure (U i) = closure (U i) := by
    intro i
    have hinvB : h i '' (B i) = B i := image_eq_of_fixes_compl (hfix i)
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases em (x ∈ B i) with hxb | hxb
      · have h : h i x ∈ h i '' B i := Set.mem_image_of_mem (h i) hxb
        rw [hinvB] at h
        exact subset_closure (hBsub i h)
      · rw [hfix i x hxb]; exact hx
    · intro hy
      refine ⟨(h i).symm y, ?_, (h i).apply_symm_apply y⟩
      rcases em ((h i).symm y ∈ B i) with hyb | hyb
      · exact subset_closure (hBsub i hyb)
      · have hsym : (h i).symm y = y := by
          have h1 : h i ((h i).symm y) = (h i).symm y := hfix i _ hyb
          rw [(h i).apply_symm_apply y] at h1
          exact h1.symm
        rw [hsym]; exact hy
  have hSclosed : IsClosed (⋃ i, closure (U i)) :=
    isClosed_iUnion_of_locallyFinite (fun i => isClosed_closure) hLF.closure
  let S : Set P0 := ⋃ i, closure (U i)
  have hSmem : ∀ x ∈ S, ∃ i, x ∈ closure (U i) := fun x hx => Set.mem_iUnion.mp hx
  have hSmemS : ∀ (x : P0) (i : ι), x ∈ closure (U i) → x ∈ S :=
    fun x i hi => Set.mem_iUnion.mpr ⟨i, hi⟩
  have huniq : ∀ x (i j : ι), x ∈ closure (U i) → x ∈ closure (U j) → i = j := by
    intro x i j hi hj
    by_contra hij
    exact Set.disjoint_left.mp (hUdisj i j hij) hi hj
  have mem_image : ∀ (i : ι) {x : P0}, x ∈ closure (U i) → h i x ∈ closure (U i) := by
    intro i x hx
    have hmem : h i x ∈ h i '' closure (U i) := Set.mem_image_of_mem (h i) hx
    rwa [hinv_cl i] at hmem
  have mem_symm : ∀ (i : ι) {x : P0}, x ∈ closure (U i) → (h i).symm x ∈ closure (U i) := by
    intro i x hx
    have hmem : x ∈ h i '' closure (U i) := by rw [hinv_cl i]; exact hx
    obtain ⟨z, hz, hzy⟩ := hmem
    rw [← hzy, (h i).symm_apply_apply]
    exact hz
  let F : P0 → P0 := fun x => if hx : x ∈ S then h (Classical.choose (hSmem x hx)) x else x
  let G : P0 → P0 := fun x => if hx : x ∈ S then (h (Classical.choose (hSmem x hx))).symm x else x
  have hF_apply : ∀ x (i : ι), x ∈ closure (U i) → F x = h i x := by
    intro x i hi
    have hx : x ∈ S := hSmemS x i hi
    have hch : Classical.choose (hSmem x hx) = i :=
      huniq x _ i (Classical.choose_spec (hSmem x hx)) hi
    simp only [F, dif_pos hx]
    rw [hch]
  have hF_out : ∀ x, x ∉ S → F x = x := fun x hx => by simp only [F, dif_neg hx]
  have hG_apply : ∀ x (i : ι), x ∈ closure (U i) → G x = (h i).symm x := by
    intro x i hi
    have hx : x ∈ S := hSmemS x i hi
    have hch : Classical.choose (hSmem x hx) = i :=
      huniq x _ i (Classical.choose_spec (hSmem x hx)) hi
    simp only [G, dif_pos hx]
    rw [hch]
  have hG_out : ∀ x, x ∉ S → G x = x := fun x hx => by simp only [G, dif_neg hx]
  have hFG : Function.LeftInverse G F := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨i, hi⟩ := hSmem x hx
      rw [hF_apply x i hi, hG_apply _ i (mem_image i hi), (h i).symm_apply_apply]
    · rw [hF_out x hx, hG_out x hx]
  have hGF : Function.RightInverse G F := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨i, hi⟩ := hSmem x hx
      rw [hG_apply x i hi, hF_apply _ i (mem_symm i hi), (h i).apply_symm_apply]
    · rw [hG_out x hx, hF_out x hx]
  -- near a point of one support, the only support meeting the point is that one
  have hnear : ∀ (x : P0) (i : ι), x ∈ closure (U i) →
      ((⋃ j ∈ {j : ι | j ≠ i}, closure (U j))ᶜ) ∈ nhdsWithin x S :=
    fun x i hi => nhdsWithin_le_nhds (s := S) (a := x)
      (mem_nhds_compl_iUnion hLF.closure (fun i => isClosed_closure) hUdisj x i hi)
  have hOnly : ∀ (i : ι) (x y : P0), x ∈ closure (U i) →
      y ∈ S → y ∈ ((⋃ j ∈ {j : ι | j ≠ i}, closure (U j))ᶜ) →
      y ∈ closure (U i) := by
    intro i x y hx hyS hyV
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hyS
    by_contra hji
    exact hyV (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨fun h => hji (h ▸ hj), hj⟩⟩)
  -- continuity
  have hcontAt : ∀ x : P0, ContinuousAt F x := by
    intro x
    by_cases hxS : x ∈ S
    · obtain ⟨i, hi⟩ := hSmem x hxS
      have hwithin : ContinuousWithinAt F S x := by
        refine ContinuousWithinAt.congr_of_eventuallyEq
          ((h i).continuous.continuousAt).continuousWithinAt ?_ ?_
        · filter_upwards [self_mem_nhdsWithin, hnear x i hi] with y hyS hyV
          exact hF_apply y i (hOnly i x y hi hyS hyV)
        · exact hF_apply x i hi
      have hwithin' : ContinuousWithinAt F Sᶜ x := by
        by_cases hcl : x ∈ closure (Sᶜ)
        · have hxU : x ∉ U i := by
            intro hxU
            obtain ⟨y, hyU, hyS⟩ := mem_closure_iff.mp hcl (U i) (hU i) hxU
            exact hyS (Set.mem_iUnion.mpr ⟨i, subset_closure hyU⟩)
          have hfixx : h i x = x := hfix i x (fun hc => hxU (hBsub i hc))
          exact continuousWithinAt_id.congr (fun y hy => hF_out y hy)
            (by simp only [hF_apply x i hi, hfixx, id_eq])
        · rw [ContinuousWithinAt, notMem_closure_iff_nhdsWithin_eq_bot.mp hcl]
          exact Filter.tendsto_bot
      have hunion := hwithin.union hwithin'
      rw [Set.union_compl_self] at hunion
      exact (continuousWithinAt_univ F x).mp hunion
    · have hcomp : Sᶜ ∈ nhds x := hSclosed.isOpen_compl.mem_nhds hxS
      exact ContinuousAt.congr continuousAt_id (Filter.eventuallyEq_of_mem hcomp (fun y hy => (hF_out y hy).symm))
  have hcontGAt : ∀ x : P0, ContinuousAt G x := by
    intro x
    by_cases hxS : x ∈ S
    · obtain ⟨i, hi⟩ := hSmem x hxS
      have hwithin : ContinuousWithinAt G S x := by
        refine ContinuousWithinAt.congr_of_eventuallyEq
          ((h i).symm.continuous.continuousAt).continuousWithinAt ?_ ?_
        · filter_upwards [self_mem_nhdsWithin, hnear x i hi] with y hyS hyV
          exact hG_apply y i (hOnly i x y hi hyS hyV)
        · exact hG_apply x i hi
      have hwithin' : ContinuousWithinAt G Sᶜ x := by
        by_cases hcl : x ∈ closure (Sᶜ)
        · have hxU : x ∉ U i := by
            intro hxU
            obtain ⟨y, hyU, hyS⟩ := mem_closure_iff.mp hcl (U i) (hU i) hxU
            exact hyS (Set.mem_iUnion.mpr ⟨i, subset_closure hyU⟩)
          have hfixx : (h i).symm x = x := by
            have h1 : h i x = x := hfix i x (fun hc => hxU (hBsub i hc))
            calc (h i).symm x = (h i).symm (h i x) := by rw [h1]
              _ = x := (h i).symm_apply_apply x
          exact continuousWithinAt_id.congr (fun y hy => hG_out y hy)
            (by simp only [hG_apply x i hi, hfixx, id_eq])
        · rw [ContinuousWithinAt, notMem_closure_iff_nhdsWithin_eq_bot.mp hcl]
          exact Filter.tendsto_bot
      have hunion := hwithin.union hwithin'
      rw [Set.union_compl_self] at hunion
      exact (continuousWithinAt_univ G x).mp hunion
    · have hcomp : Sᶜ ∈ nhds x := hSclosed.isOpen_compl.mem_nhds hxS
      exact ContinuousAt.congr continuousAt_id (Filter.eventuallyEq_of_mem hcomp (fun y hy => (hG_out y hy).symm))
  exact ⟨Homeomorph.mk (Equiv.mk F G hFG hGF) (continuous_iff_continuousAt.mpr hcontAt)
      (continuous_iff_continuousAt.mpr hcontGAt),
    fun i x hx => hF_apply x i hx, fun x hx => hF_out x hx⟩


/-- **The fourth conclusion's engine**: a compact set avoiding the origin meets only finitely many
members of a locally finite family of `P0`-sets.  (The statement uses explicit set-builders rather
than `Subtype.val ⁻¹' K`, which costs a `whnf` blow-up.) -/
theorem finite_of_isCompact_of_locallyFinite {S : ι → Set P0} (hLF : LocallyFinite S)
    {K : Set E4} (hK : IsCompact K) (hK0 : ∀ x ∈ K, x ≠ 0) :
    {i | ∃ z : P0, z ∈ S i ∧ (z : E4) ∈ K}.Finite := by
  classical
  have hcover : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧
      {i | ∃ z : P0, z ∈ S i ∧ (z : E4) ∈ Metric.ball x r}.Finite := by
    intro x hxK
    have hxP : x ≠ 0 := hK0 x hxK
    obtain ⟨O, hO, hfin⟩ := hLF (⟨x, by simpa using hxP⟩ : P0)
    obtain ⟨O'', hsub, hO''open, hxO''⟩ := _root_.mem_nhds_iff.mp hO
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO''open (⟨x, by simpa using hxP⟩ : P0) hxO''
    refine ⟨r, hr, hfin.subset ?_⟩
    rintro i ⟨z, hzS, hzball⟩
    refine ⟨z, hzS, hsub (hball ?_)⟩
    rw [Metric.mem_ball, Subtype.dist_eq]
    rwa [Metric.mem_ball] at hzball
  choose r hr hfin using hcover
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball (x : E4) (r x.1 x.2))
    (fun x => Metric.isOpen_ball)
    (fun x hxK => Set.mem_iUnion.mpr ⟨⟨x, hxK⟩, Metric.mem_ball_self (hr x hxK)⟩)
  refine (t.finite_toSet.biUnion fun x _ => hfin x.1 x.2).subset ?_
  rintro i ⟨z, hzS, hzK⟩
  obtain ⟨x, hxt, hzx⟩ := Set.mem_iUnion₂.mp (ht hzK)
  exact Set.mem_iUnion₂.mpr ⟨x, hxt, ⟨z, hzS, hzx⟩⟩


/-- **Step 7 (core)**: the ambient radialization, with the bound-fixing, the inside-bound and the
disjoint-ray conclusions. -/
theorem exists_ambient_radialization_core (q : ι → P0) (hinj : Function.Injective q)
    (hLF : LocallyFinite (fun i => ({q i} : Set P0)))
    (hbound : ∀ i, (q i) ∈ boundSet) :
    ∃ H : P0 ≃ₜ P0,
      (∀ x : P0, bound ≤ ‖(x : E4)‖ → H x = x) ∧
      (∀ i, ‖(H (q i) : E4)‖ < bound) ∧
      (∀ i j, i ≠ j → Disjoint (posRay (H (q i) : E4)) (posRay (H (q j) : E4))) ∧
      (∀ ε : ℝ, 0 < ε → {i | ε ≤ ‖(H (q i) : E4)‖}.Finite) := by
  classical
  -- step 1: separated locally finite neighborhoods inside the bound
  obtain ⟨U, hU, hqU, hcl, hUdisj, hLFU⟩ := exists_neighborhoods q hinj hLF hbound
  -- step 2: a small ball around each center (avoiding the origin, inside the neighborhood and bound)
  have hball : ∀ i, ∃ ε : ℝ, 0 < ε ∧ (∀ z : E4, z ∈ ball (q i : E4) ε → z ≠ 0) ∧
      (∀ z : E4, z ∈ ball (q i : E4) ε → ‖z‖ < bound) ∧
      (∀ z : P0, (z : E4) ∈ ball (q i : E4) ε → z ∈ U i) := by
    intro i
    obtain ⟨ε, hε, hne, hU', hb⟩ := exists_ball (q i) (U i) (hU i) (hqU i) (hcl i)
    refine ⟨ε, hε, ?_, ?_, ?_⟩
    · intro z hz
      exact hne z (ball_subset_closedBall hz)
    · intro z hz
      exact hb z (ball_subset_closedBall hz)
    · intro z hz
      have hz' : (z : E4) ∈ closedBall (q i : E4) ε := ball_subset_closedBall hz
      have := hU' (z : E4) z.2 hz'
      simpa using this
  choose ε hε0 hεne hεb hεU using hball
  -- step 3: the radial selection
  have hBopen : ∀ i, IsOpen (ball (q i : E4) (ε i)) := fun i => isOpen_ball
  have hBne : ∀ i, (ball (q i : E4) (ε i)).Nonempty := fun i => ⟨_, mem_ball_self (hε0 i)⟩
  have hB0 : ∀ i, (0 : E4) ∉ ball (q i : E4) (ε i) := fun i hz => hεne i 0 hz rfl
  obtain ⟨b, hbB, hb0, hbdisj⟩ := exists_radial_selection
    (fun i => ball (q i : E4) (ε i)) hBopen hBne hB0
  -- steps 4-5: the local moves
  have hBpc : ∀ i, IsPreconnected (ball (q i : E4) (ε i)) := fun i => (convex_ball _ _).isPreconnected
  obtain ⟨h, hhq, hhfix⟩ := exists_moves (fun i => ball (q i : E4) (ε i)) hBopen hBpc q
    (fun i => mem_ball_self (hε0 i)) b hbB hb0 hB0
  -- step 6: the pasting
  obtain ⟨H, hHsupp, hHout⟩ := exists_paste U hU hUdisj hLFU
    (fun i => {x : P0 | (x : E4) ∈ ball (q i : E4) (ε i)})
    (fun i z hz => hεU i z hz) h
    (fun i z hz => hhfix i z hz)
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · -- the bound exterior is fixed
    intro x hx
    apply hHout
    intro hxS
    -- `x ∈ S ⊆ boundSet` contradicts `bound ≤ ‖x‖`
    have hx' : x ∈ ⋃ i, closure (U i) := hxS
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx'
    exact absurd (hcl i hi) (not_lt.mpr hx)
  · -- the centers stay inside the bound
    intro i
    have hqmem : q i ∈ closure (U i) := subset_closure (hqU i)
    have hEq : (H (q i) : E4) = b i := by
      have h1 : H (q i) = h i (q i) := hHsupp i (q i) hqmem
      rw [h1, hhq i]
    rw [hEq]
    exact hεb i (b i) (hbB i)
  · -- the radial images are pairwise disjoint
    intro i j hij
    have hqmem : q i ∈ closure (U i) := subset_closure (hqU i)
    have hqmemj : q j ∈ closure (U j) := subset_closure (hqU j)
    have h1 : H (q i) = h i (q i) := hHsupp i (q i) hqmem
    have h2 : H (q j) = h j (q j) := hHsupp j (q j) hqmemj
    rw [h1, h2, hhq i, hhq j]
    exact hbdisj i j hij
  · -- finitely many images outside any `ε`-ball
    intro ε hε
    have himg : ∀ i, (H (q i) : E4) = b i := by
      intro i
      have hqmem : q i ∈ closure (U i) := subset_closure (hqU i)
      rw [hHsupp i (q i) hqmem, hhq i]
    -- the singleton family of the selected points is locally finite
    have hLFb : LocallyFinite (fun i => ({(⟨b i, hb0 i⟩ : P0)} : Set P0)) :=
      hLFU.closure.subset (fun i z hz => by
        rw [mem_singleton_iff] at hz
        rw [hz]
        exact subset_closure (hεU i ⟨b i, hb0 i⟩ (hbB i)))
    -- the punctured annulus is compact and avoids the origin
    have hK : IsCompact (closedBall (0 : E4) bound ∩ {x : E4 | ε ≤ ‖x‖}) :=
      (isCompact_closedBall (0 : E4) bound).inter_right
        (isClosed_le continuous_const continuous_norm)
    have hK0 : ∀ x ∈ closedBall (0 : E4) bound ∩ {x : E4 | ε ≤ ‖x‖}, x ≠ 0 := by
      rintro x ⟨-, hx⟩ h0
      have h1 : ε ≤ ‖(0 : E4)‖ := by rw [← h0]; exact hx
      rw [norm_zero] at h1
      linarith
    refine (finite_of_isCompact_of_locallyFinite hLFb hK hK0).subset ?_
    intro i hi
    refine ⟨⟨b i, hb0 i⟩, Set.mem_singleton _, ?_⟩
    constructor
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_lt (hεb i (b i) (hbB i))
    · have hnorm : ε ≤ ‖(H (q i) : E4)‖ := hi
      simpa only [himg i, Set.mem_setOf_eq] using hnorm
/-- A locally finite family of sets meets a compact set in only finitely many members. -/
theorem finite_of_locallyFinite_of_isCompact {X : Type*} [TopologicalSpace X] {f : ι → Set X}
    (hLF : LocallyFinite f) {K : Set X} (hK : IsCompact K) :
    {i | (f i ∩ K).Nonempty}.Finite := by
  classical
  -- each point of `K` has an open neighbourhood meeting only finitely many members
  have hx : ∀ x : K, ∃ O : Set X, IsOpen O ∧ (x : X) ∈ O ∧ {i | (f i ∩ O).Nonempty}.Finite := by
    intro x
    obtain ⟨O, hO, hfin⟩ := hLF (x : X)
    obtain ⟨O', hsub, hO', hxO'⟩ := mem_nhds_iff.mp hO
    exact ⟨O', hO', hxO', hfin.subset (fun i hi => by
      obtain ⟨z, hzf, hzO⟩ := hi
      exact ⟨z, hzf, hsub hzO⟩)⟩
  choose O hOopen hxO hfin using hx
  -- a finite subcover of the compact set
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => O x)
    (fun x => hOopen x) (fun x hxK => Set.mem_iUnion.mpr ⟨⟨x, hxK⟩, hxO ⟨x, hxK⟩⟩)
  -- any member meeting `K` meets one of the finitely many neighbourhoods
  refine (t.finite_toSet.biUnion fun x _ => hfin x).subset ?_
  rintro i ⟨z, hzf, hzK⟩
  have hzcover : z ∈ ⋃ x ∈ t, O x := ht hzK
  obtain ⟨x, hxt, hzx⟩ := Set.mem_iUnion₂.mp hzcover
  exact Set.mem_iUnion₂.mpr ⟨x, hxt, ⟨z, hzf, hzx⟩⟩




/-- The first standard basis vector of `E4`. -/
def e0 : E4 := EuclideanSpace.single (0 : Fin 4) 1

theorem e0_ne_zero : (e0 : E4) ≠ 0 := by
  intro h
  have hc := congrArg (fun v : E4 => v 0) h
  have h1 : (e0 : E4) 0 = 1 := by
    simp [e0, EuclideanSpace.single]
  rw [h1] at hc
  exact zero_ne_one hc.symm

theorem e0_norm : ‖(e0 : E4)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [e0, EuclideanSpace.single, Fin.sum_univ_four]

/-- The rays through two positive multiples of `e0` coincide. -/
theorem posRay_smul_e0 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    posRay (a • e0) = posRay (b • e0) := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t * a / b, by positivity, ?_⟩
    show t • (a • e0) = (t * a / b) • (b • e0)
    rw [smul_smul, smul_smul]
    congr 1
    field_simp
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t * b / a, by positivity, ?_⟩
    show t • (b • e0) = (t * b / a) • (a • e0)
    rw [smul_smul, smul_smul]
    congr 1
    field_simp


/-- The `Fin 2` collinear calibration: `(3/32) e0` and `(1/32) e0`. -/
def q2 (i : Fin 2) : P0 :=
  ⟨((if i = 0 then (3 : ℝ) else 1) / 32) • e0, by
    simp only [mem_compl_iff, mem_singleton_iff]
    intro hzero
    rcases smul_eq_zero.mp hzero with hc | hc
    · split_ifs at hc <;> norm_num at hc
    · exact e0_ne_zero hc⟩

theorem q2_val (i : Fin 2) :
    (q2 i : E4) = ((if i = 0 then (3 : ℝ) else 1) / 32) • e0 := rfl

theorem q2_inj : Function.Injective q2 := by
  intro i j hij
  have hval : ((if i = 0 then (3 : ℝ) else 1) / 32) • e0 =
      ((if j = 0 then (3 : ℝ) else 1) / 32) • e0 := congrArg Subtype.val hij
  have hcoef : (if i = 0 then (3 : ℝ) else 1) / 32 = (if j = 0 then (3 : ℝ) else 1) / 32 := by
    by_contra hc
    have hzero : (((if i = 0 then (3 : ℝ) else 1) / 32) -
        ((if j = 0 then (3 : ℝ) else 1) / 32)) • e0 = 0 := by
      rw [sub_smul, hval, sub_self]
    rcases smul_eq_zero.mp hzero with h1 | h1
    · exact hc (sub_eq_zero.mp h1)
    · exact e0_ne_zero h1
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num at hcoef)

/-- **The `Fin 2` collinear calibration**: the producer's output cannot fix both collinear centers. -/
theorem calibration_fin2 :
    ∃ H : P0 ≃ₜ P0,
      (∀ x : P0, bound ≤ ‖(x : E4)‖ → H x = x) ∧
      (∀ i, ‖(H (q2 i) : E4)‖ < bound) ∧
      (∀ i j, i ≠ j → Disjoint (posRay (H (q2 i) : E4)) (posRay (H (q2 j) : E4))) ∧
      (∀ ε : ℝ, 0 < ε → {i : Fin 2 | ε ≤ ‖(H (q2 i) : E4)‖}.Finite) ∧
      ¬ (H (q2 0) = q2 0 ∧ H (q2 1) = q2 1) := by
  have hLF : LocallyFinite (fun i : Fin 2 => ({(q2 i)} : Set P0)) :=
    locallyFinite_of_finite _
  have hbound : ∀ i : Fin 2, (q2 i) ∈ boundSet := by
    intro i
    show ‖(q2 i : E4)‖ < bound
    rw [q2_val, norm_smul, Real.norm_eq_abs, e0_norm, mul_one]
    have hcoef : (if i = 0 then (3 : ℝ) else 1) / 32 = (if i = 0 then 3/32 else 1/32) := by
      split_ifs <;> norm_num
    rw [hcoef, abs_of_pos (by split_ifs <;> norm_num)]
    split_ifs <;> norm_num [bound]
  obtain ⟨H, h1, h2, h3, h4⟩ := exists_ambient_radialization_core q2 q2_inj hLF hbound
  refine ⟨H, h1, h2, h3, h4, ?_⟩
  rintro ⟨hH0, hH1⟩
  have hdisj := h3 0 1 (by decide : (0 : Fin 2) ≠ 1)
  rw [hH0, hH1] at hdisj
  have hq_ray : ∀ i : Fin 2, posRay (q2 i : E4) = posRay (e0 : E4) := by
    intro i
    rw [q2_val]
    have hc : (0 : ℝ) < (if i = 0 then (3 : ℝ) else 1) / 32 := by split_ifs <;> norm_num
    have h := posRay_smul_e0 (a := (if i = 0 then (3 : ℝ) else 1) / 32) (b := 1) hc one_pos
    rwa [one_smul] at h
  rw [hq_ray 0, hq_ray 1] at hdisj
  exact Set.disjoint_left.mp hdisj ⟨1, one_pos, by rw [one_smul]⟩ ⟨1, one_pos, by rw [one_smul]⟩


/-- The infinite collinear family `q n = e0/(16(n+1))` in `P0`. -/
def qInf (n : ℕ) : P0 :=
  ⟨((1 : ℝ) / (16 * (n + 1))) • e0, by
    simp only [mem_compl_iff, mem_singleton_iff]
    intro hzero
    rcases smul_eq_zero.mp hzero with hc | hc
    · have : (1 : ℝ) / (16 * (n + 1)) ≠ 0 := by positivity
      exact this hc
    · exact e0_ne_zero hc⟩

theorem qInf_val (n : ℕ) : (qInf n : E4) = ((1 : ℝ) / (16 * (n + 1))) • e0 := rfl

theorem qInf_norm (n : ℕ) : ‖(qInf n : E4)‖ = 1 / (16 * (n + 1)) := by
  rw [qInf_val, norm_smul, Real.norm_eq_abs, e0_norm, mul_one, abs_of_pos (by positivity)]

theorem qInf_inj : Function.Injective qInf := by
  intro m n h
  have hval : ((1 : ℝ) / (16 * (m + 1))) • e0 = ((1 : ℝ) / (16 * (n + 1))) • e0 := congrArg Subtype.val h
  have hcoef : (1 / (16 * (m + 1)) : ℝ) = 1 / (16 * (n + 1)) := by
    by_contra hc
    have hzero : ((1 / (16 * (m + 1)) : ℝ) - 1 / (16 * (n + 1))) • e0 = 0 := by
      rw [sub_smul, hval, sub_self]
    rcases smul_eq_zero.mp hzero with h1 | h1
    · exact hc (sub_eq_zero.mp h1)
    · exact e0_ne_zero h1
  have h1 : (16 : ℝ) * (m + 1) = 16 * (n + 1) := by
    field_simp at hcoef
    linarith
  have h2 : (m : ℝ) + 1 = (n : ℝ) + 1 := by linarith
  exact Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))


/-- The singleton family of the collinear calibration is locally finite in `P0`. -/
theorem qInf_locallyFinite : LocallyFinite (fun n : ℕ => ({(qInf n)} : Set P0)) := by
  intro x
  have hx : (x : E4) ≠ 0 := x.2
  have hr : 0 < ‖(x : E4)‖ := norm_pos_iff.mpr hx
  refine ⟨{y : P0 | ‖(y : E4)‖ > ‖(x : E4)‖ / 2}, ?_, ?_⟩
  · apply IsOpen.mem_nhds _ ?_
    · exact isOpen_lt continuous_const (Continuous.norm continuous_subtype_val)
    · show ‖(x : E4)‖ / 2 < ‖(x : E4)‖
      linarith
  · refine (Set.finite_lt_nat ⌈2 / ‖(x : E4)‖⌉₊).subset ?_
    intro n hn
    obtain ⟨z, hz, hzO⟩ := hn
    rw [Set.mem_singleton_iff] at hz
    subst hz
    rw [Set.mem_setOf_eq]
    have hmem : ‖(x : E4)‖ / 2 < 1 / (16 * ((n : ℝ) + 1)) := by
      have h1 : ‖(qInf n : E4)‖ > ‖(x : E4)‖ / 2 := hzO
      rwa [qInf_norm] at h1
    have hmain : (n : ℝ) < 2 / ‖(x : E4)‖ := by
      have h16 : (0 : ℝ) < 16 * ((n : ℝ) + 1) := by positivity
      have h1 : ‖(x : E4)‖ / 2 * (16 * ((n : ℝ) + 1)) < 1 := by
        have := mul_lt_mul_of_pos_right hmem h16
        rwa [one_div_mul_cancel (ne_of_gt h16)] at this
      have h2 : ‖(x : E4)‖ * (8 * ((n : ℝ) + 1)) < 1 := by nlinarith
      rw [lt_div_iff₀ hr]
      nlinarith
    have hle : (n : ℝ) < ⌈2 / ‖(x : E4)‖⌉₊ :=
      lt_of_lt_of_le hmain (Nat.le_ceil _)
    exact_mod_cast hle


theorem qInf_bound (n : ℕ) : (qInf n) ∈ boundSet := by
  show ‖(qInf n : E4)‖ < bound
  rw [qInf_norm]
  have h : (16 : ℝ) * ((n : ℝ) + 1) > 1 := by
    have : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  rw [div_lt_iff₀ (by positivity)]
  have hb : (5:ℝ) / 16 * (16 * ((n : ℝ) + 1)) = 5 * ((n : ℝ) + 1) := by field_simp
  rw [bound, hb]
  nlinarith

/-- **The infinite collinear calibration**: the producer's output cannot fix all centers. -/
theorem calibration_infinite :
    ∃ H : P0 ≃ₜ P0,
      (∀ x : P0, bound ≤ ‖(x : E4)‖ → H x = x) ∧
      (∀ n, ‖(H (qInf n) : E4)‖ < bound) ∧
      (∀ m n, m ≠ n → Disjoint (posRay (H (qInf m) : E4)) (posRay (H (qInf n) : E4))) ∧
      (∀ ε : ℝ, 0 < ε → {n : ℕ | ε ≤ ‖(H (qInf n) : E4)‖}.Finite) ∧
      ¬ (∀ n, H (qInf n) = qInf n) := by
  obtain ⟨H, h1, h2, h3, h4⟩ := exists_ambient_radialization_core qInf qInf_inj
    qInf_locallyFinite qInf_bound
  refine ⟨H, h1, h2, h3, h4, ?_⟩
  intro hfix
  have hdisj := h3 0 1 (by norm_num : (0 : ℕ) ≠ 1)
  rw [hfix 0, hfix 1] at hdisj
  have hray : ∀ n : ℕ, posRay (qInf n : E4) = posRay (e0 : E4) := by
    intro n
    rw [qInf_val]
    have hc : (0:ℝ) < 1 / (16 * ((n:ℝ) + 1)) := by positivity
    have h := posRay_smul_e0 (a := 1 / (16 * ((n:ℝ) + 1))) (b := 1) hc one_pos
    rwa [one_smul] at h
  rw [hray 0, hray 1] at hdisj
  exact Set.disjoint_left.mp hdisj ⟨1, one_pos, by rw [one_smul]⟩ ⟨1, one_pos, by rw [one_smul]⟩



/-- The general positive-scaling ray identity: positive multiples have the same whole ray. -/
theorem posRay_smul {c : ℝ} (hc : 0 < c) (x : E4) : posRay (c • x) = posRay x := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t * c, by positivity, by rw [smul_smul]⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t / c, by positivity, ?_⟩
    rw [smul_smul]
    congr 1
    field_simp

/-- A locally finite family of sets is carried to a locally finite family by a homeomorphism. -/
theorem LocallyFinite.image_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : ι → Set X} (hLF : LocallyFinite f) (S : X ≃ₜ Y) :
    LocallyFinite (fun i => S '' f i) := by
  intro y
  obtain ⟨O, hO, hfin⟩ := hLF (S.symm y)
  obtain ⟨O', hsub, hO'open, hyO'⟩ := _root_.mem_nhds_iff.mp hO
  have hopen : IsOpen (S '' O') := S.isOpenMap O' hO'open
  have hmem : y ∈ S '' O' := ⟨S.symm y, hyO', S.apply_symm_apply y⟩
  refine ⟨S '' O', hopen.mem_nhds hmem, ?_⟩
  refine hfin.subset ?_
  rintro i ⟨w, hwi, hwO⟩
  obtain ⟨a, ha, rfl⟩ := hwi
  obtain ⟨b, hb, hbeq⟩ := hwO
  have hba : b = a := S.injective hbeq
  rw [hba] at hb
  exact ⟨a, ha, hsub hb⟩

/-- Positive scaling of `E4`. -/
def scaleE4 (c : ℝ) (hc : c ≠ 0) : E4 ≃ₜ E4 := Homeomorph.smul (Units.mk0 c hc)

theorem scaleE4_apply (c : ℝ) (hc : c ≠ 0) (x : E4) : scaleE4 c hc x = c • x := by
  simp [scaleE4, Homeomorph.smul_apply, Units.val_mk0]

theorem scaleE4_zero (c : ℝ) (hc : c ≠ 0) : scaleE4 c hc 0 = (0 : E4) := by
  rw [scaleE4_apply, smul_zero]


/-- The positive scaling of `P0` (the scaling of `E4` fixing the origin, restricted). -/
def scaleP0 (c : ℝ) (hc : 0 < c) : P0 ≃ₜ P0 :=
  Classical.choose (exists_punctured (scaleE4 c (ne_of_gt hc)) (scaleE4_zero c (ne_of_gt hc)))

theorem scaleP0_val (c : ℝ) (hc : 0 < c) (x : P0) :
    ((scaleP0 c hc x : P0) : E4) = scaleE4 c (ne_of_gt hc) (x : E4) :=
  Classical.choose_spec (exists_punctured (scaleE4 c (ne_of_gt hc))
    (scaleE4_zero c (ne_of_gt hc))) x

theorem scaleP0_val' (c : ℝ) (hc : 0 < c) (x : P0) :
    ((scaleP0 c hc x : P0) : E4) = c • (x : E4) := by
  rw [scaleP0_val, scaleE4_apply]

theorem scaleP0_norm (c : ℝ) (hc : 0 < c) (x : P0) :
    ‖(scaleP0 c hc x : E4)‖ = c * ‖(x : E4)‖ := by
  rw [scaleP0_val', norm_smul, Real.norm_eq_abs, abs_of_pos hc]

theorem scaleP0_posRay (c : ℝ) (hc : 0 < c) (x : P0) :
    posRay (scaleP0 c hc x : E4) = posRay (x : E4) := by
  rw [scaleP0_val']
  exact posRay_smul hc _

theorem scaleP0_inj (c : ℝ) (hc : 0 < c) : Function.Injective (scaleP0 c hc) :=
  (scaleP0 c hc).injective


/-- **The general ambient radialization at an arbitrary positive bound `R`**, by scaling reduction
from the `5/16` core. -/
theorem exists_ambient_radialization_gen (R : ℝ) (hR : 0 < R) (q : ι → P0)
    (hinj : Function.Injective q) (hLF : LocallyFinite (fun i => ({q i} : Set P0)))
    (hbound : ∀ i, ‖(q i : E4)‖ < R) :
    ∃ H : P0 ≃ₜ P0,
      (∀ x : P0, R ≤ ‖(x : E4)‖ → H x = x) ∧
      (∀ i, ‖(H (q i) : E4)‖ < R) ∧
      (∀ i j, i ≠ j → Disjoint (posRay (H (q i) : E4)) (posRay (H (q j) : E4))) ∧
      (∀ ε : ℝ, 0 < ε → {i | ε ≤ ‖(H (q i) : E4)‖}.Finite) := by
  classical
  set c : ℝ := bound / R with hcdef
  have hc : 0 < c := div_pos bound_pos hR
  have hcne : c ≠ 0 := ne_of_gt hc
  have hcR : c * R = bound := by
    rw [hcdef]; field_simp
  -- the scaled family
  set q' : ι → P0 := fun i => scaleP0 c hc (q i) with hq'def
  have hinj' : Function.Injective q' := fun i j h => hinj (scaleP0_inj c hc h)
  have hLF' : LocallyFinite (fun i => ({q' i} : Set P0)) := by
    have h := LocallyFinite.image_homeomorph hLF (scaleP0 c hc)
    simpa [q', Set.image_singleton] using h
  have hbound' : ∀ i, ‖(q' i : E4)‖ < bound := by
    intro i
    have h1 : ‖(q' i : E4)‖ = c * ‖(q i : E4)‖ := by
      rw [hq'def]; exact scaleP0_norm c hc (q i)
    rw [h1, ← hcR]
    have := hbound i
    nlinarith
  obtain ⟨H', h1', h2', h3', h4'⟩ := exists_ambient_radialization_core q' hinj' hLF' hbound'
  -- the conjugate of `H'` by the scaling
  refine ⟨(scaleP0 c hc).trans (H'.trans (scaleP0 c hc).symm), ?_, ?_, ?_, ?_⟩
  · -- the bound exterior is fixed
    intro x hx
    show (scaleP0 c hc).symm (H' (scaleP0 c hc x)) = x
    have hSx : bound ≤ ‖(scaleP0 c hc x : E4)‖ := by
      rw [scaleP0_norm, ← hcR]
      nlinarith
    rw [h1' _ hSx]
    exact (scaleP0 c hc).symm_apply_apply x
  · -- the centers stay inside the bound
    intro i
    show ‖((scaleP0 c hc).symm (H' (scaleP0 c hc (q i))) : E4)‖ < R
    have hq'eq : scaleP0 c hc (q i) = q' i := rfl
    rw [hq'eq]
    have hSinv : ((scaleP0 c hc).symm (H' (q' i)) : E4) = c⁻¹ • (H' (q' i) : E4) := by
      have h := scaleP0_val' c hc ((scaleP0 c hc).symm (H' (q' i)))
      rw [(scaleP0 c hc).apply_symm_apply] at h
      calc ((scaleP0 c hc).symm (H' (q' i)) : E4)
          = c⁻¹ • (c • ((scaleP0 c hc).symm (H' (q' i)) : E4)) := by
            rw [smul_smul, inv_mul_cancel₀ hcne, one_smul]
        _ = c⁻¹ • (H' (q' i) : E4) := by rw [h]
    rw [hSinv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), inv_mul_lt_iff₀ hc]
    rw [hcR]
    exact h2' i
  · -- the radial images are pairwise disjoint
    intro i j hij
    have hray : ∀ k : ι, posRay ((scaleP0 c hc).symm (H' (q' k)) : E4) = posRay (H' (q' k) : E4) := by
      intro k
      have hSinv : ((scaleP0 c hc).symm (H' (q' k)) : E4) = c⁻¹ • (H' (q' k) : E4) := by
        have h := scaleP0_val' c hc ((scaleP0 c hc).symm (H' (q' k)))
        rw [(scaleP0 c hc).apply_symm_apply] at h
        calc ((scaleP0 c hc).symm (H' (q' k)) : E4)
            = c⁻¹ • (c • ((scaleP0 c hc).symm (H' (q' k)) : E4)) := by
              rw [smul_smul, inv_mul_cancel₀ hcne, one_smul]
          _ = c⁻¹ • (H' (q' k) : E4) := by rw [h]
      rw [hSinv]
      exact posRay_smul (inv_pos.mpr hc) _
    show Disjoint (posRay ((scaleP0 c hc).symm (H' (scaleP0 c hc (q i))) : E4))
      (posRay ((scaleP0 c hc).symm (H' (scaleP0 c hc (q j))) : E4))
    have hi : scaleP0 c hc (q i) = q' i := rfl
    have hj : scaleP0 c hc (q j) = q' j := rfl
    rw [hi, hj, hray i, hray j]
    exact h3' i j hij
  · -- finitely many images outside any `ε`-ball
    intro ε hε'
    have hfin := h4' (c * ε) (by positivity)
    have hset : {i | ε ≤ ‖((scaleP0 c hc).symm (H' (scaleP0 c hc (q i))) : E4)‖} ⊆
        {i | c * ε ≤ ‖(H' (q' i) : E4)‖} := by
      intro i hi
      have hi' : ε ≤ ‖((scaleP0 c hc).symm (H' (scaleP0 c hc (q i))) : E4)‖ := hi
      have hSinv : ((scaleP0 c hc).symm (H' (q' i)) : E4) = c⁻¹ • (H' (q' i) : E4) := by
        have h := scaleP0_val' c hc ((scaleP0 c hc).symm (H' (q' i)))
        rw [(scaleP0 c hc).apply_symm_apply] at h
        calc ((scaleP0 c hc).symm (H' (q' i)) : E4)
            = c⁻¹ • (c • ((scaleP0 c hc).symm (H' (q' i)) : E4)) := by
              rw [smul_smul, inv_mul_cancel₀ hcne, one_smul]
          _ = c⁻¹ • (H' (q' i) : E4) := by rw [h]
      have hq'eq : scaleP0 c hc (q i) = q' i := rfl
      rw [hq'eq, hSinv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)] at hi'
      have hmul : c * ε ≤ ‖(H' (q' i) : E4)‖ := by
        have h1 : c * ε ≤ c * (c⁻¹ * ‖(H' (q' i) : E4)‖) := by
          exact mul_le_mul_of_nonneg_left hi' (le_of_lt hc)
        rwa [← mul_assoc, mul_inv_cancel₀ hcne, one_mul] at h1
      exact hmul
    exact hfin.subset hset


/-- The consumer-facing package: a genuine ambient homeomorphism of `P0` that radializes the original
centers (the four contract conclusions, at the fixed bound `5/16`). -/
structure AmbientRadialization (q : ι → P0) where
  /-- the ambient homeomorphism -/
  H : P0 ≃ₜ P0
  /-- it fixes the exterior of the bound -/
  fixed : ∀ x : P0, bound ≤ ‖(x : E4)‖ → H x = x
  /-- it keeps the centers inside the bound -/
  inside : ∀ i, ‖(H (q i) : E4)‖ < bound
  /-- the images have pairwise disjoint whole positive rays -/
  rays : ∀ i j, i ≠ j → Disjoint (posRay (H (q i) : E4)) (posRay (H (q j) : E4))
  /-- finitely many images outside any `ε`-ball -/
  finite : ∀ ε : ℝ, 0 < ε → {i | ε ≤ ‖(H (q i) : E4)‖}.Finite

/-- The package exists for every injective locally finite family inside the bound. -/
theorem exists_ambient_radialization (q : ι → P0) (hinj : Function.Injective q)
    (hLF : LocallyFinite (fun i => ({q i} : Set P0)))
    (hbound : ∀ i, (q i) ∈ boundSet) :
    Nonempty (AmbientRadialization q) := by
  obtain ⟨H, h1, h2, h3, h4⟩ := exists_ambient_radialization_core q hinj hLF hbound
  exact ⟨{ H := H, fixed := h1, inside := h2, rays := h3, finite := h4 }⟩


/-- **A nonempty instance of the general theorem**: at the bound `1/2`, the infinite collinear family
satisfies the hypotheses, so the arbitrary-`R` producer is not vacuous. -/
theorem calibration_general :
    ∃ H : P0 ≃ₜ P0,
      (∀ x : P0, (1/2 : ℝ) ≤ ‖(x : E4)‖ → H x = x) ∧
      (∀ n, ‖(H (qInf n) : E4)‖ < 1/2) ∧
      (∀ m n, m ≠ n → Disjoint (posRay (H (qInf m) : E4)) (posRay (H (qInf n) : E4))) ∧
      (∀ ε : ℝ, 0 < ε → {n : ℕ | ε ≤ ‖(H (qInf n) : E4)‖}.Finite) := by
  refine exists_ambient_radialization_gen (1/2) (by norm_num) qInf qInf_inj qInf_locallyFinite ?_
  intro n
  rw [qInf_norm]
  have hn : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [div_lt_iff₀ (by positivity)]
  have : (1/2 : ℝ) * (16 * ((n : ℝ) + 1)) = 8 * ((n : ℝ) + 1) := by ring
  rw [this]
  nlinarith


/-- **Coherence**: the arbitrary-`R` theorem at `R = 5/16` specializes to the core statement, so the
two deliverables agree (no statement drift between them). -/
theorem core_from_gen (q : ι → P0) (hinj : Function.Injective q)
    (hLF : LocallyFinite (fun i => ({q i} : Set P0)))
    (hbound : ∀ i, (q i) ∈ boundSet) :
    ∃ H : P0 ≃ₜ P0,
      (∀ x : P0, bound ≤ ‖(x : E4)‖ → H x = x) ∧
      (∀ i, ‖(H (q i) : E4)‖ < bound) ∧
      (∀ i j, i ≠ j → Disjoint (posRay (H (q i) : E4)) (posRay (H (q j) : E4))) ∧
      (∀ ε : ℝ, 0 < ε → {i | ε ≤ ‖(H (q i) : E4)‖}.Finite) :=
  exists_ambient_radialization_gen bound bound_pos q hinj hLF hbound


/-- **Consumer bridge to DS-015**: a radially separated image family has no positive-multiple
relation (`H (q i) ≠ a • H (q j)` for `a > 0`, `i ≠ j`) — DS-015's hypothesis (2). -/
theorem AmbientRadialization.no_positive_multiple {q : ι → P0} (R : AmbientRadialization q)
    {i j : ι} (hij : i ≠ j) {a : ℝ} (ha : 0 < a) :
    (R.H (q i) : E4) ≠ a • (R.H (q j) : E4) := by
  intro heq
  have hx1 : (R.H (q i) : E4) ∈ posRay (R.H (q i) : E4) :=
    ⟨1, one_pos, by rw [one_smul]⟩
  have hx2 : (R.H (q i) : E4) ∈ posRay (R.H (q j) : E4) := ⟨a, ha, heq⟩
  exact Set.disjoint_left.mp (R.rays i j hij) hx1 hx2

/-- **The composition certificate**: the conclusions of a radialization are exactly DS-015's two
hypotheses on the image family — (1) finite superlevels and (2) no positive-multiple relation. -/
theorem AmbientRadialization.generic_hypotheses {q : ι → P0} (R : AmbientRadialization q) :
    (∀ ε : ℝ, 0 < ε → {i | ε ≤ ‖(R.H (q i) : E4)‖}.Finite) ∧
    (∀ i j, i ≠ j → ∀ a : ℝ, 0 < a → (R.H (q i) : E4) ≠ a • (R.H (q j) : E4)) :=
  ⟨R.finite, fun i j hij a ha => R.no_positive_multiple hij ha⟩


/-- The image family is injective (so it can serve as DS-015's original family). -/
theorem AmbientRadialization.image_injective {q : ι → P0} (R : AmbientRadialization q)
    (hinj : Function.Injective q) : Function.Injective (fun i => R.H (q i)) :=
  R.H.injective.comp hinj

/-- The image family's norms are uniformly below `3 * bound = 15/16 < 1`, so the chart ranges that
DS-015 places inside `3‖q'_i‖` stay inside the unit ball. -/
theorem AmbientRadialization.image_range_bound {q : ι → P0} (R : AmbientRadialization q) (i : ι) :
    3 * ‖(R.H (q i) : E4)‖ < 15 / 16 := by
  have h := R.inside i
  have hb : bound = 5 / 16 := rfl
  nlinarith [h, bound_pos]

end DSTubeModel











