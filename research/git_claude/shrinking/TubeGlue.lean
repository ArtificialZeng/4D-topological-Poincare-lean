import TubeCharts

/-!
# Gluing open partial homeomorphisms

Two generic constructions used to assemble the explicit chart of the standard Whitehead tube from its pieces.

* `glueCharts`: open partial homeomorphisms that agree with one global map `F` on their sources and share one global
  left inverse `G` glue to an open partial homeomorphism (source and target: the unions).  Injectivity across the
  pieces is exactly the existence of `G`.
* `junction`: two charts restricted to an open set `U` and glued along the frontier of a set `s` (Mathlib's
  `OpenPartialHomeomorph.piecewise`); this handles the walls where two pieces of different shape (a straight graph
  piece and a polar hook) agree only on the wall itself.

Also elementary facts on `Real.Angle.toReal` and the half-circles `{0 ≤ sin (θ - c)}` used to describe walls.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Topology Function Real Filter

attribute [local instance] Classical.propDecidable

section Glue

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem glue_G_eq_symm (f : ι → OpenPartialHomeomorph X Y) (G : Y → X)
    (hG : ∀ i, ∀ x ∈ (f i).source, G (f i x) = x) (i : ι) {y : Y} (hy : y ∈ (f i).target) :
    G y = (f i).symm y := by
  have h := hG i _ ((f i).map_target hy)
  rwa [(f i).right_inv hy] at h

/-- **Gluing.** Open partial homeomorphisms `f i` agreeing with one global map `F` on their sources and sharing one
global left inverse `G` glue to an open partial homeomorphism with source `⋃ (f i).source`. -/
def glueCharts (f : ι → OpenPartialHomeomorph X Y) (F : X → Y) (G : Y → X)
    (hF : ∀ i, EqOn F (f i) (f i).source) (hG : ∀ i, ∀ x ∈ (f i).source, G (f i x) = x) :
    OpenPartialHomeomorph X Y where
  toFun := F
  invFun := G
  source := ⋃ i, (f i).source
  target := ⋃ i, (f i).target
  map_source' := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨i, by rw [hF i hi]; exact (f i).map_source hi⟩
  map_target' := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    refine mem_iUnion.2 ⟨i, ?_⟩
    rw [glue_G_eq_symm f G hG i hi]
    exact (f i).map_target hi
  left_inv' := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [hF i hi, hG i x hi]
  right_inv' := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    rw [glue_G_eq_symm f G hG i hi, hF i ((f i).map_target hi), (f i).right_inv hi]
  open_source := isOpen_iUnion fun i => (f i).open_source
  open_target := isOpen_iUnion fun i => (f i).open_target
  continuousOn_toFun := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    have hev : (f i : X → Y) =ᶠ[𝓝 x] F :=
      Filter.eventuallyEq_of_mem ((f i).open_source.mem_nhds hi) fun x hx => (hF i hx).symm
    exact (((f i).continuousAt hi).congr hev).continuousWithinAt
  continuousOn_invFun := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    have hev : ((f i).symm : Y → X) =ᶠ[𝓝 y] G :=
      Filter.eventuallyEq_of_mem ((f i).open_target.mem_nhds hi) fun y hy =>
        (glue_G_eq_symm f G hG i hy).symm
    exact (((f i).continuousAt_symm hi).congr hev).continuousWithinAt

theorem glueCharts_apply (f : ι → OpenPartialHomeomorph X Y) (F : X → Y) (G : Y → X)
    (hF : ∀ i, EqOn F (f i) (f i).source) (hG : ∀ i, ∀ x ∈ (f i).source, G (f i x) = x) (x : X) :
    glueCharts f F G hF hG x = F x := rfl

theorem glueCharts_symm_apply (f : ι → OpenPartialHomeomorph X Y) (F : X → Y) (G : Y → X)
    (hF : ∀ i, EqOn F (f i) (f i).source) (hG : ∀ i, ∀ x ∈ (f i).source, G (f i x) = x) (y : Y) :
    (glueCharts f F G hF hG).symm y = G y := rfl

theorem glueCharts_source (f : ι → OpenPartialHomeomorph X Y) (F : X → Y) (G : Y → X)
    (hF : ∀ i, EqOn F (f i) (f i).source) (hG : ∀ i, ∀ x ∈ (f i).source, G (f i x) = x) :
    (glueCharts f F G hF hG).source = ⋃ i, (f i).source := rfl

/-- **Wall junction.** Two charts restricted to an open set `U` and glued along the frontier of `s`: `e` on `s`,
`e'` off `s`. -/
def junction (e e' : OpenPartialHomeomorph X Y) (U : Set X) (hU : IsOpen U) (s : Set X) (t : Set Y)
    (H : ∀ x ∈ e.source ∩ U, e x ∈ t ↔ x ∈ s) (H' : ∀ x ∈ e'.source ∩ U, e' x ∈ t ↔ x ∈ s)
    (hfr : U ∩ frontier s ⊆ e.source ∩ e'.source) (heq : ∀ x ∈ U ∩ frontier s, e x = e' x) :
    OpenPartialHomeomorph X Y :=
  (e.restrOpen U hU).piecewise (e'.restrOpen U hU) s t (by intro x hx; exact H x hx) (by intro x hx; exact H' x hx)
    (by
      show (e.source ∩ U) ∩ frontier s = (e'.source ∩ U) ∩ frontier s
      ext x
      constructor
      · rintro ⟨⟨_, hxU⟩, hxf⟩
        exact ⟨⟨(hfr ⟨hxU, hxf⟩).2, hxU⟩, hxf⟩
      · rintro ⟨⟨_, hxU⟩, hxf⟩
        exact ⟨⟨(hfr ⟨hxU, hxf⟩).1, hxU⟩, hxf⟩)
    (fun x hx => heq x ⟨hx.1.2, hx.2⟩)

section Junction

variable (e e' : OpenPartialHomeomorph X Y) (U : Set X) (hU : IsOpen U) (s : Set X) (t : Set Y)
  (H : ∀ x ∈ e.source ∩ U, e x ∈ t ↔ x ∈ s) (H' : ∀ x ∈ e'.source ∩ U, e' x ∈ t ↔ x ∈ s)
  (hfr : U ∩ frontier s ⊆ e.source ∩ e'.source) (heq : ∀ x ∈ U ∩ frontier s, e x = e' x)

theorem junction_source : (junction e e' U hU s t H H' hfr heq).source = (e.source ∩ U) ∩ s ∪ (e'.source ∩ U) \ s :=
  rfl

theorem junction_apply_of_mem {x : X} (hx : x ∈ s) : junction e e' U hU s t H H' hfr heq x = e x := by
  show s.piecewise e e' x = e x
  exact Set.piecewise_eq_of_mem _ _ _ hx

theorem junction_apply_of_notMem {x : X} (hx : x ∉ s) : junction e e' U hU s t H H' hfr heq x = e' x := by
  show s.piecewise e e' x = e' x
  exact Set.piecewise_eq_of_notMem _ _ _ hx

theorem mem_junction_source {x : X} (hxU : x ∈ U) (h1 : x ∈ s → x ∈ e.source) (h2 : x ∉ s → x ∈ e'.source) :
    x ∈ (junction e e' U hU s t H H' hfr heq).source := by
  rw [junction_source]
  by_cases hx : x ∈ s
  · exact Or.inl ⟨⟨h1 hx, hxU⟩, hx⟩
  · exact Or.inr ⟨⟨h2 hx, hxU⟩, hx⟩

end Junction

end Glue

/-! ### Angles -/

/-- Changing the base point of `(θ - c).toReal`. -/
theorem toReal_sub_coe_shift {θ : Real.Angle} {c₁ c₂ x : ℝ} (h : (θ - (c₁ : Real.Angle)).toReal = x)
    (h1 : -π < x + c₁ - c₂) (h2 : x + c₁ - c₂ ≤ π) : (θ - (c₂ : Real.Angle)).toReal = x + c₁ - c₂ := by
  have hθ : θ = ((x + c₁ : ℝ) : Real.Angle) := by
    have := Real.Angle.coe_toReal (θ - (c₁ : Real.Angle))
    rw [h] at this
    rw [Real.Angle.coe_add, this, sub_add_cancel]
  rw [hθ, ← Real.Angle.coe_sub, Real.Angle.toReal_coe_eq_self_iff]
  exact ⟨h1, h2⟩

theorem eq_coe_of_toReal_sub {θ : Real.Angle} {c x : ℝ} (h : (θ - (c : Real.Angle)).toReal = x) :
    θ = ((c + x : ℝ) : Real.Angle) := by
  have := Real.Angle.coe_toReal (θ - (c : Real.Angle))
  rw [h] at this
  rw [Real.Angle.coe_add, this, add_sub_cancel]

theorem sin_nonneg_iff_toReal_nonneg (θ : Real.Angle) : 0 ≤ Real.Angle.sin θ ↔ 0 ≤ θ.toReal := by
  rw [← Real.Angle.sin_toReal]
  constructor
  · intro h
    by_contra hneg
    have := Real.sin_neg_of_neg_of_neg_pi_lt (not_le.1 hneg) (Real.Angle.neg_pi_lt_toReal θ)
    linarith
  · intro h
    exact Real.sin_nonneg_of_nonneg_of_le_pi h (Real.Angle.toReal_le_pi θ)

theorem sin_nonpos_iff_toReal_nonpos {θ : Real.Angle} (hθ : θ.toReal < π) :
    Real.Angle.sin θ ≤ 0 ↔ θ.toReal ≤ 0 := by
  rw [← Real.Angle.sin_toReal]
  constructor
  · intro h
    by_contra hpos
    have := Real.sin_pos_of_pos_of_lt_pi (not_le.1 hpos) hθ
    linarith
  · intro h
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le h (Real.Angle.neg_pi_lt_toReal θ).le

theorem frontier_sin_nonneg_subset (c : Real.Angle) :
    frontier {x : Real.Angle × ℂ | 0 ≤ Real.Angle.sin (x.1 - c)} ⊆ {x | x.1 - c = 0 ∨ x.1 - c = π} := by
  intro x hx
  have h := frontier_le_subset_eq (f := fun _ : Real.Angle × ℂ => (0 : ℝ))
    (g := fun x : Real.Angle × ℂ => Real.Angle.sin (x.1 - c)) continuous_const
    (Real.Angle.continuous_sin.comp (continuous_fst.sub continuous_const)) hx
  exact Real.Angle.sin_eq_zero_iff.1 h.symm

theorem frontier_sin_nonpos_subset (c : Real.Angle) :
    frontier {x : Real.Angle × ℂ | Real.Angle.sin (x.1 - c) ≤ 0} ⊆ {x | x.1 - c = 0 ∨ x.1 - c = π} := by
  intro x hx
  have h := frontier_le_subset_eq (g := fun _ : Real.Angle × ℂ => (0 : ℝ))
    (f := fun x : Real.Angle × ℂ => Real.Angle.sin (x.1 - c))
    (Real.Angle.continuous_sin.comp (continuous_fst.sub continuous_const)) continuous_const hx
  exact Real.Angle.sin_eq_zero_iff.1 h

/-- On a slab `|(x.1 - c).toReal| < π` (no antipode), a frontier point of a half-circle lies on the wall. -/
theorem eq_of_mem_frontier_sin {c : Real.Angle} {x : Real.Angle × ℂ}
    (hx : x.1 - c = 0 ∨ x.1 - c = π) (hne : (x.1 - c).toReal < π) : x.1 = c := by
  rcases hx with h | h
  · exact sub_eq_zero.1 h
  · rw [h, Real.Angle.toReal_pi] at hne
    exact absurd hne (lt_irrefl _)

end Poincare4D.BingShrinking.Whitehead
