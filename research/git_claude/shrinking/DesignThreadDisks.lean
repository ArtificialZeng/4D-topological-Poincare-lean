import DesignDiskLemma81
import Theorem81Assembly

/-!
# CL-003-THREADDISKS — the actual selected threading disk family

Freedman 1982, pp. 425–427: the threading disks `d^j_k` are pairwise disjoint, each Whitehead continuum meets at
most one of them, and Step 2 divides out their images. Model translation (proposal `8973c9a0`): the selected disks
are the root plane disk and the plane disk of every *high* child, whose level bit is `true`. The family of all plane
disks would be wrong, because a low child's disk lies inside its parent's.

* `childD_true_notMem_relPlane`: a high child moves plane points of the slice off the plane (level `-1/256 ≠ cz`).
* `disjoint_relPlane_highTorus` (model) and `disjoint_rootDisk_highTorus` (in `X`): the root plane disk avoids the
  whole torus of every high child.
* `ThreadDiskIndex`, `threadDisk`: exactly the packet's family.
* **`threadDisk_pairwise_disjoint`**.
* **`threadDisk_fiber_unique`**: each class of the actual fibre relation `designQuotMap_eq_iff` meets at most one
  selected disk; hence **`threadDisk_image_pairwise_disjoint`**, pairwise disjoint images under the actual
  `designQuotMap`.

* Nullity, the item after these (root's message): `threadDisk_diam_le` is the model bound. The plane disk of a
  vertex of depth `n` has model diameter at most `4 * wtr ^ n`, by `χ_slice`. Then **`threadDisk_null`**:
  `NullFamily (D.threadDisk e)` in `X`. It uses only uniform continuity of `e` on the compact `solidTorus 2`; `e` is
  not assumed Lipschitz, and no uniform exponential decay in `X` is claimed. Also **`threadDisk_image_null`**: the
  images under the actual `designQuotMap` form a null family, using uniform continuity of the map on the compact
  core.

Not claimed: flatness of the images, identification with the actual `α`, arbitrary Casson standardness,
Theorem 8.1.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Topology Function

/-- A high child moves plane points of the slice off the plane. -/
theorem childD_true_notMem_relPlane {q : Ambient} (hqS : q ∈ solidTorus 2) (hqP : q ∈ relPlane) :
    childD (lvlC true) q ∉ relPlane := by
  intro h
  rw [childD_apply_of_slice true hqS hqP.1] at h
  have h2 : lvlMap (lvlC true) q.2.1 = cz := h.2
  rw [lvlMap_apply, hqP.2] at h2
  simp only [lvlC, ↓reduceIte, sub_self, zero_div, add_zero] at h2
  unfold cz at h2
  norm_num at h2

namespace DesignTree

variable (D : DesignTree)

/-- **The root plane disk avoids the whole torus of every high child** (model coordinates). -/
theorem disjoint_relPlane_highTorus (m : ℕ) (b : D.N (m + 1)) (hb : (D.parent m b).2 = true) :
    Disjoint (relPlane ∩ solidTorus 2) (D.χ (m + 1) b '' solidTorus 2) := by
  refine Set.disjoint_left.2 ?_
  rintro x ⟨hxP, -⟩ ⟨q, hq, rfl⟩
  rw [D.χ_succ_apply m b q] at hxP
  have hy := D.place_mem_solidTorus m (D.parent m b).1.1 (D.parent m b).1.2
    (childD_mem_solidTorus (D.parent m b).2 hq)
  obtain ⟨y', ⟨hy'P, hy'S⟩, hy'e⟩ := D.χ_plane m (D.parent m b).1.1 ⟨hxP, _, hy, rfl⟩
  have hinj := D.χ_injOn m _ hy'S hy hy'e
  rw [hinj, place_mem_relPlane_iff] at hy'P
  have hqP : q ∈ relPlane := mem_relPlane_of_childD _ hq hy'P
  rw [hb] at hy'P
  exact childD_true_notMem_relPlane hq hqP hy'P

/-- The index set of the selected threading disks: the root, and every high child. -/
def ThreadDiskIndex : Type := Unit ⊕ (Σ k : ℕ, {a : D.N (k + 1) // (D.parent k a).2 = true})

variable {X : Type*} [MetricSpace X] (e : OpenPartialHomeomorph Ambient X) (he : solidTorus 2 ⊆ e.source)

/-- **The selected threading disks.** -/
def threadDisk : D.ThreadDiskIndex → Set X
  | Sum.inl () => e '' (relPlane ∩ solidTorus 2)
  | Sum.inr ⟨k, a⟩ => ((D.χ (k + 1) a.val).trans e) '' (relPlane ∩ solidTorus 2)

theorem threadDisk_inl : D.threadDisk e (Sum.inl ()) = e '' (relPlane ∩ solidTorus 2) := rfl

theorem threadDisk_inr (k : ℕ) (a : {a : D.N (k + 1) // (D.parent k a).2 = true}) :
    D.threadDisk e (Sum.inr ⟨k, a⟩) = ((D.χ (k + 1) a.val).trans e) '' (relPlane ∩ solidTorus 2) := rfl

theorem threadDisk_inr_subset_torus (k : ℕ) (a : {a : D.N (k + 1) // (D.parent k a).2 = true}) :
    D.threadDisk e (Sum.inr ⟨k, a⟩) ⊆ D.torus e (k + 1) a.val :=
  image_mono inter_subset_right

include he

/-- The root plane disk avoids the whole torus of every high child (in `X`). -/
theorem disjoint_rootDisk_highTorus (m : ℕ) (b : D.N (m + 1)) (hb : (D.parent m b).2 = true) :
    Disjoint (e '' (relPlane ∩ solidTorus 2)) (D.torus e (m + 1) b) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
  have hqp' : e (D.χ (m + 1) b q) = e p := hqp
  have hinj : D.χ (m + 1) b q = p := e.injOn (he ((D.χ_spec (m + 1) b).2 q hq)) (he hp.2) hqp'
  exact Set.disjoint_left.1 (D.disjoint_relPlane_highTorus m b hb) hp ⟨q, hq, hinj⟩

/-- A point lies in at most one torus of a given depth. -/
theorem torus_eq_of_mem {n : ℕ} {b b' : D.N n} {x : X} (hx : x ∈ D.torus e n b) (hx' : x ∈ D.torus e n b') :
    b = b' := by
  by_contra h
  exact Set.disjoint_left.1 (D.torus_disjoint e he n h) hx hx'

/-- A shallower selected high disk avoids the torus of a deeper high child. -/
theorem threadDisk_disjoint_torus_of_lt {k k' : ℕ} (a : {a : D.N (k + 1) // (D.parent k a).2 = true})
    (a' : {a' : D.N (k' + 1) // (D.parent k' a').2 = true}) (hlt : k < k') :
    Disjoint (D.threadDisk e (Sum.inr ⟨k, a⟩)) (D.torus e (k' + 1) a'.val) := by
  obtain ⟨m, rfl⟩ : ∃ m, k' = k + 1 + m := Nat.exists_eq_add_of_le hlt
  by_cases hc : D.anc (k + 1) (m + 1) a'.val = a.val
  · have he' := D.sub_root_source e he (k + 1) a.val
    have h := (D.sub (k + 1) a.val).disjoint_rootDisk_highTorus ((D.χ (k + 1) a.val).trans e) he' m
      ⟨a'.val, hc⟩ a'.2
    rw [D.sub_torus e (k + 1) a.val (m + 1) ⟨a'.val, hc⟩] at h
    exact h
  · refine Set.disjoint_of_subset_left (D.threadDisk_inr_subset_torus e k a) ?_
    exact (D.torus_disjoint e he (k + 1) (Ne.symm hc)).mono_right
      (D.torus_subset_anc e (k + 1) (m + 1) a'.val)

/-- **The selected threading disks are pairwise disjoint.** -/
theorem threadDisk_pairwise_disjoint :
    Pairwise (fun i j : D.ThreadDiskIndex => Disjoint (D.threadDisk e i) (D.threadDisk e j)) := by
  rintro (⟨⟩ | ⟨k, a⟩) (⟨⟩ | ⟨k', a'⟩) hij
  · exact absurd rfl hij
  · exact (D.disjoint_rootDisk_highTorus e he k' a'.val a'.2).mono_right (D.threadDisk_inr_subset_torus e k' a')
  · exact ((D.disjoint_rootDisk_highTorus e he k a.val a.2).mono_right
      (D.threadDisk_inr_subset_torus e k a)).symm
  · rcases lt_trichotomy k k' with hlt | rfl | hgt
    · exact (D.threadDisk_disjoint_torus_of_lt e he a a' hlt).mono_right (D.threadDisk_inr_subset_torus e k' a')
    · have hne : a ≠ a' := fun h => hij (by rw [h])
      exact ((D.torus_disjoint e he (k + 1) fun h => hne (Subtype.ext h)).mono_left
        (D.threadDisk_inr_subset_torus e k a)).mono_right (D.threadDisk_inr_subset_torus e k a')
    · exact ((D.threadDisk_disjoint_torus_of_lt e he a' a hgt).mono_right
        (D.threadDisk_inr_subset_torus e k a)).symm

/-- **Each class of the actual fibre relation meets at most one selected disk.** -/
theorem threadDisk_fiber_unique {i j : D.ThreadDiskIndex} {x y : X} (hx : x ∈ D.threadDisk e i)
    (hy : y ∈ D.threadDisk e j) (hxy : D.designQuotMap e he x = D.designQuotMap e he y) : i = j := by
  by_contra hij
  rcases (D.designQuotMap_eq_iff e he x y).1 hxy with rfl | hk
  · exact Set.disjoint_left.1 (D.threadDisk_pairwise_disjoint e he hij) hx hy
  · rcases i with ⟨⟩ | ⟨k, a⟩ <;> rcases j with ⟨⟩ | ⟨k', a'⟩
    · exact hij rfl
    · obtain ⟨b, hxb, hyb⟩ := hk (k' + 1)
      have hya := D.threadDisk_inr_subset_torus e k' a' hy
      rw [D.torus_eq_of_mem e he hyb hya] at hxb
      exact Set.disjoint_left.1 (D.disjoint_rootDisk_highTorus e he k' a'.val a'.2) hx hxb
    · obtain ⟨b, hxb, hyb⟩ := hk (k + 1)
      have hxa := D.threadDisk_inr_subset_torus e k a hx
      rw [D.torus_eq_of_mem e he hxb hxa] at hyb
      exact Set.disjoint_left.1 (D.disjoint_rootDisk_highTorus e he k a.val a.2) hy hyb
    · rcases lt_trichotomy k k' with hlt | rfl | hgt
      · obtain ⟨b, hxb, hyb⟩ := hk (k' + 1)
        have hya := D.threadDisk_inr_subset_torus e k' a' hy
        rw [D.torus_eq_of_mem e he hyb hya] at hxb
        exact Set.disjoint_left.1 (D.threadDisk_disjoint_torus_of_lt e he a a' hlt) hx hxb
      · obtain ⟨b, hxb, hyb⟩ := hk (k + 1)
        have hxa := D.threadDisk_inr_subset_torus e k a hx
        have hya := D.threadDisk_inr_subset_torus e k a' hy
        have h1 := D.torus_eq_of_mem e he hxb hxa
        have h2 := D.torus_eq_of_mem e he hyb hya
        exact hij (by rw [Subtype.ext (h1.symm.trans h2)])
      · obtain ⟨b, hxb, hyb⟩ := hk (k + 1)
        have hxa := D.threadDisk_inr_subset_torus e k a hx
        rw [D.torus_eq_of_mem e he hxb hxa] at hyb
        exact Set.disjoint_left.1 (D.threadDisk_disjoint_torus_of_lt e he a' a hgt) hy hyb

/-- **The images of the selected disks under the actual design quotient map are pairwise disjoint** (the
`hdisj₂`-type input of Step 2). -/
theorem threadDisk_image_pairwise_disjoint :
    Pairwise (fun i j : D.ThreadDiskIndex =>
      Disjoint (D.designQuotMap e he '' D.threadDisk e i) (D.designQuotMap e he '' D.threadDisk e j)) := by
  intro i j hij
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  exact hij (D.threadDisk_fiber_unique e he hx hy hyx.symm)

omit he

/-! ### Nullity of the selected family -/

/-- The depth of a selected disk. -/
def threadDepth : D.ThreadDiskIndex → ℕ
  | Sum.inl () => 0
  | Sum.inr ⟨k, _⟩ => k + 1

theorem relPlane_inter_subset_slice : relPlane ∩ solidTorus 2 ⊆ slice := fun _ hp => ⟨hp.2, hp.1.1⟩

theorem dist_le_four_of_mem_plane {p q : Ambient} (hp : p ∈ relPlane ∩ solidTorus 2) (hq : q ∈ relPlane ∩ solidTorus 2) :
    dist p q ≤ 4 := by
  have hθ : p.1 = q.1 := hp.1.1.trans hq.1.1.symm
  have hp2 : ‖p.2‖ ≤ 2 := hp.2
  have hq2 : ‖q.2‖ ≤ 2 := hq.2
  rw [Prod.dist_eq, hθ, dist_self, max_eq_right dist_nonneg]
  linarith [dist_le_norm_add_norm p.2 q.2]

/-- **Model diameter bound**: every selected disk is the image under `e` of a set in `solidTorus 2` whose points are
at model distance at most `4 * wtr ^ depth`. -/
theorem threadDisk_diam_le (i : D.ThreadDiskIndex) {x x' : X} (hx : x ∈ D.threadDisk e i)
    (hx' : x' ∈ D.threadDisk e i) : ∃ p ∈ solidTorus 2, ∃ q ∈ solidTorus 2, x = e p ∧ x' = e q ∧
      dist p q ≤ 4 * wtr ^ D.threadDepth i := by
  rcases i with ⟨⟩ | ⟨k, a⟩
  · obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨q, hq, rfl⟩ := hx'
    refine ⟨p, hp.2, q, hq.2, rfl, rfl, ?_⟩
    show dist p q ≤ 4 * wtr ^ 0
    rw [pow_zero, mul_one]
    exact dist_le_four_of_mem_plane hp hq
  · obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨q, hq, rfl⟩ := hx'
    refine ⟨D.χ (k + 1) a.val p, (D.χ_spec (k + 1) a.val).2 p hp.2, D.χ (k + 1) a.val q,
      (D.χ_spec (k + 1) a.val).2 q hq.2, rfl, rfl, ?_⟩
    have h := (D.χ_slice (k + 1) a.val p (relPlane_inter_subset_slice hp) q (relPlane_inter_subset_slice hq)).2
    show dist (D.χ (k + 1) a.val p) (D.χ (k + 1) a.val q) ≤ 4 * wtr ^ (k + 1)
    calc dist (D.χ (k + 1) a.val p) (D.χ (k + 1) a.val q) ≤ wtr ^ (k + 1) * dist p q := h
      _ ≤ wtr ^ (k + 1) * 4 := mul_le_mul_of_nonneg_left (dist_le_four_of_mem_plane hp hq)
          (pow_nonneg (by norm_num [wtr]) _)
      _ = 4 * wtr ^ (k + 1) := mul_comm _ _

/-- Only finitely many selected disks have depth below a given bound. -/
theorem finite_threadDepth_lt (K : ℕ) : {i : D.ThreadDiskIndex | D.threadDepth i < K}.Finite := by
  let f : Option (Σ k : Fin K, {a : D.N (k.1 + 1) // (D.parent k.1 a).2 = true}) → D.ThreadDiskIndex :=
    fun o => match o with
      | none => Sum.inl ()
      | some ⟨k, a⟩ => Sum.inr ⟨k.1, a⟩
  refine (Set.finite_range f).subset ?_
  rintro (⟨⟩ | ⟨k, a⟩) hi
  · exact ⟨none, rfl⟩
  · have hk : k < K := Nat.lt_of_succ_lt hi
    exact ⟨some ⟨⟨k, hk⟩, a⟩, rfl⟩

include he

/-- **Nullity of the selected family in `X`.** Only uniform continuity of `e` on the compact `solidTorus 2` is used;
`e` is not assumed Lipschitz. -/
theorem threadDisk_null : NullFamily (D.threadDisk e) := by
  intro δ hδ
  have hc : ContinuousOn e (solidTorus 2) := e.continuousOn.mono he
  obtain ⟨η, hη, hηδ⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_solidTorus 2).uniformContinuousOn_of_continuous hc) δ hδ
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < η / 4 by positivity) (show wtr < 1 by norm_num [wtr])
  refine (D.finite_threadDepth_lt K).subset ?_
  rintro i ⟨x, hx, x', hx', hdist⟩
  show D.threadDepth i < K
  by_contra hge
  push Not at hge
  obtain ⟨p, hp, q, hq, rfl, rfl, hpq⟩ := D.threadDisk_diam_le e i hx hx'
  have hpow : wtr ^ D.threadDepth i ≤ wtr ^ K :=
    pow_le_pow_of_le_one (by norm_num [wtr]) (by norm_num [wtr]) hge
  have hsmall : dist p q < η := by linarith
  exact absurd (hηδ p hp q hq hsmall) (not_lt.2 hdist)

omit he in
/-- Every selected disk lies in the compact core. -/
theorem threadDisk_subset_core (i : D.ThreadDiskIndex) : D.threadDisk e i ⊆ D.stage e 0 := by
  rcases i with ⟨⟩ | ⟨k, a⟩
  · rw [D.stage_zero_eq e]
    exact image_mono inter_subset_right
  · exact (D.threadDisk_inr_subset_torus e k a).trans
      ((subset_iUnion (D.torus e (k + 1)) a.val).trans (D.stage_subset_stage_zero e (k + 1)))

/-- **Nullity of the images under the actual design quotient map.** -/
theorem threadDisk_image_null : NullFamily (fun i => D.designQuotMap e he '' D.threadDisk e i) := by
  intro δ hδ
  have hc : ContinuousOn (D.designQuotMap e he) (D.stage e 0) := (D.continuous_designQuotMap e he).continuousOn
  obtain ⟨η, hη, hηδ⟩ := Metric.uniformContinuousOn_iff.1
    ((D.isCompact_stage e he 0).uniformContinuousOn_of_continuous hc) δ hδ
  refine (D.threadDisk_null e he η hη).subset ?_
  rintro i ⟨_, ⟨x, hx, rfl⟩, _, ⟨x', hx', rfl⟩, hdist⟩
  refine ⟨x, hx, x', hx', ?_⟩
  by_contra hlt
  push Not at hlt
  exact absurd (hηδ x (D.threadDisk_subset_core e i hx) x' (D.threadDisk_subset_core e i hx') hlt)
    (not_lt.2 hdist)

end DesignTree

#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.threadDisk_diam_le
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.threadDisk_null
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.threadDisk_image_null
#print axioms Poincare4D.BingShrinking.Whitehead.childD_true_notMem_relPlane
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.disjoint_relPlane_highTorus
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.disjoint_rootDisk_highTorus
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.threadDisk_disjoint_torus_of_lt
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.threadDisk_pairwise_disjoint
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.threadDisk_fiber_unique
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.threadDisk_image_pairwise_disjoint

end Poincare4D.BingShrinking.Whitehead
