import FirstChangeCells
noncomputable section
set_option autoImplicit false
namespace Poincare4D.AnnularLayers
open Set Metric Topology
variable {X Y ι : Type} [MetricSpace X] [MetricSpace Y]

theorem interior_piece_of_interior_union [Finite ι] (T : ι → Set X)
    (hc : ∀ i, IsClosed (T i)) (hd : Pairwise (fun i j => Disjoint (T i) (T j)))
    (i : ι) {x : X} (hx : x ∈ T i) (hu : x ∈ interior (⋃ j, T j)) : x ∈ interior (T i) := by
  let B := ⋃ j : {j : ι // j ≠ i}, T j.1
  have hB : IsClosed B := isClosed_iUnion_of_finite (fun j => hc j.1)
  have hxB : x ∉ B := by
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.1 h
    exact Set.disjoint_left.1 (hd j.2) hj hx
  apply mem_interior.2
  refine ⟨interior (⋃ j, T j) ∩ Bᶜ,?_,isOpen_interior.inter hB.isOpen_compl,⟨hu,hxB⟩⟩
  rintro y ⟨hy,hyB⟩
  obtain ⟨j,hj⟩ := mem_iUnion.1 (interior_subset hy)
  by_cases hji : j = i
  · simpa [hji] using hj
  · exact False.elim (hyB (mem_iUnion.2 ⟨⟨j,hji⟩,hj⟩))

theorem restrict_piece_of_approximants [Finite ι] (q : X → Y) (hq : Continuous q)
    (hs : Function.Surjective q) (T : ι → Set X) (hc : ∀ i, IsCompact (T i))
    (hd : Pairwise (fun i j => Disjoint (T i) (T j)))
    (sat : ∀ i, q ⁻¹' (q '' T i) = T i) (i : ι) (A : Set X)
    (approx : ∀ δ : ℝ, 0 < δ → ∃ h : X ≃ₜ Y,
      (∀ x, dist (q x) (h x) < δ) ∧
      (∀ x, x ∉ ⋃ j, T j → h x = q x) ∧
      ∀ x ∈ A, h x = q x) :
    ∀ ε : ℝ, 0 < ε → ∃ e : ↥(T i) ≃ₜ ↥(q '' T i),
      (∀ x : ↥(T i), dist (q x) (e x : Y) < ε) ∧
      ∀ x : ↥(T i), (x : X) ∈ A → (e x : Y) = q x := by
  intro ε hε
  classical
  let U := ⋃ j, T j
  let B := ⋃ j : {j : ι // j ≠ i}, q '' T j.1
  have hBd : Disjoint (q '' T i) B := by
    rw [Set.disjoint_left]
    intro y hy hz
    obtain ⟨j,hj⟩ := mem_iUnion.1 hz
    exact Set.disjoint_left.1 (disjoint_images q T hd sat (Ne.symm j.2)) hy hj
  have hBc : IsClosed B := isClosed_iUnion_of_finite (fun j => (hc j.1 |>.image hq).isClosed)
  obtain ⟨r,hr,hsep⟩ := Metric.exists_pos_forall_lt_edist (hc i |>.image hq) hBc hBd
  have hrd : ∀ x ∈ q '' T i, ∀ y ∈ B, (r : ℝ) < dist x y := by
    intro x hx y hy
    have hh := hsep x hx y hy
    rw [edist_nndist] at hh
    exact_mod_cast (ENNReal.coe_lt_coe.mp hh)
  obtain ⟨h,hclose,hoff,hfront⟩ := approx (min ε (r : ℝ)) (lt_min hε (by exact_mod_cast hr))
  have satU : q ⁻¹' (q '' U) = U := by
    ext x
    constructor
    · rintro ⟨z,hz,he⟩
      obtain ⟨j,hj⟩ := mem_iUnion.1 hz
      exact mem_iUnion.2 ⟨j,(Set.ext_iff.1 (sat j) x).1 ⟨z,hj,he⟩⟩
    · exact fun hx => ⟨x,hx,rfl⟩
  have hU : ∀ x, h x ∈ q '' U ↔ x ∈ U := by
    intro x
    constructor
    · intro hx
      by_contra hxu
      rw [hoff x hxu] at hx
      exact hxu ((Set.ext_iff.1 satU x).1 hx)
    · intro hx
      by_contra hxi
      obtain ⟨z,hz⟩ := hs (h x)
      have hzU : z ∉ U := fun hzU => hxi ⟨z,hzU,hz⟩
      have hez : h z = h x := (hoff z hzU).trans hz
      exact hzU (h.injective hez ▸ hx)
  have hm : ∀ x, x ∈ T i ↔ h x ∈ q '' T i := by
    intro x
    constructor
    · intro hx
      obtain ⟨z,hz,he⟩ := (hU x).2 (mem_iUnion.2 ⟨i,hx⟩)
      obtain ⟨j,hj⟩ := mem_iUnion.1 hz
      by_cases hji : j = i
      · exact ⟨z,hji ▸ hj,he⟩
      · have hxB : h x ∈ B := mem_iUnion.2 ⟨⟨j,hji⟩,z,hj,he⟩
        have hsep' := hrd (q x) ⟨x,hx,rfl⟩ (h x) hxB
        exact False.elim ((not_lt_of_ge ((hclose x).le.trans (min_le_right _ _))) hsep')
    · intro hx
      have hxU : x ∈ U := (hU x).1 (image_mono (fun z hz => mem_iUnion.2 ⟨i,hz⟩) hx)
      obtain ⟨j,hj⟩ := mem_iUnion.1 hxU
      by_cases hji : j = i
      · exact hji ▸ hj
      · have hxB : q x ∈ B := mem_iUnion.2 ⟨⟨j,hji⟩,x,hj,rfl⟩
        have hsep' := hrd (h x) hx (q x) hxB
        have hh := (hclose x).trans_le (min_le_right _ _)
        rw [dist_comm] at hh
        exact False.elim ((not_lt_of_ge hsep'.le) hh)
  exact ⟨h.subtype hm,fun x => (hclose x).trans_le (min_le_left _ _),fun x hx => hfront x hx⟩
end Poincare4D.AnnularLayers
