import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions

/-!
# The metric open cone over a compact metric space

Freedman 1982, §7, printed p. 417: `C(Z) = Z × [0,∞) / Z × 0` is the open cone on a compact metric
space `Z`. We present it as the quotient of `Z × ℝ` collapsing all points of height `≤ 0` to one point
(the cone point); this is homeomorphic to Freedman's cone. The quotient topology is *the* topology of
`Cone Z`, and `Cone Z` carries the compatible metric

  `d((z,s),(z',t)) = |s⁺ - t⁺| + min s⁺ t⁺ · min (dist z z') 1`     (`s⁺ = max s 0`),

which has the three properties Freedman asks of a metric on `C(Z)` (p. 418): (1) moving a point
radially outward away from a point of smaller radius does not decrease the distance; (2) on a cone
line the distance is the difference of radii; (3) at equal radii the distance grows with the radius.
Compactness of `Z` is used exactly once: the metric topology agrees with the quotient topology at the
cone point (`isOpen_iff_forall_ball`).
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking

open Set Metric Topology

variable {Z : Type*}

/-- Representatives of the same cone point: equal, or both of height `≤ 0`. -/
def ConeRel (p q : Z × ℝ) : Prop := p = q ∨ (p.2 ≤ 0 ∧ q.2 ≤ 0)

theorem coneRel_equivalence : Equivalence (ConeRel (Z := Z)) where
  refl _ := Or.inl rfl
  symm h := h.elim (fun h => Or.inl h.symm) fun h => Or.inr ⟨h.2, h.1⟩
  trans := by
    rintro p q r (rfl | ⟨hp, hq⟩) hqr
    · exact hqr
    · rcases hqr with rfl | ⟨_, hr⟩
      · exact Or.inr ⟨hp, hq⟩
      · exact Or.inr ⟨hp, hr⟩

/-- The setoid defining the cone. -/
def coneSetoid (Z : Type*) : Setoid (Z × ℝ) := ⟨ConeRel, coneRel_equivalence⟩

/-- The open cone over `Z` (Freedman p. 417), as the quotient of `Z × ℝ` by `coneSetoid`. -/
def Cone (Z : Type*) : Type _ := Quotient (coneSetoid Z)

namespace Cone

instance [TopologicalSpace Z] : TopologicalSpace (Cone Z) :=
  inferInstanceAs (TopologicalSpace (Quotient (coneSetoid Z)))

/-- The quotient map `Z × ℝ → Cone Z`. -/
def mk (p : Z × ℝ) : Cone Z := Quotient.mk (coneSetoid Z) p

theorem ind {motive : Cone Z → Prop} (h : ∀ p, motive (mk p)) : ∀ w, motive w := Quotient.ind h

theorem mk_eq_mk {p q : Z × ℝ} : mk p = mk q ↔ p = q ∨ (p.2 ≤ 0 ∧ q.2 ≤ 0) := Quotient.eq

theorem mk_eq_mk_of_nonpos {p q : Z × ℝ} (hp : p.2 ≤ 0) (hq : q.2 ≤ 0) : mk p = mk q :=
  mk_eq_mk.2 (Or.inr ⟨hp, hq⟩)

theorem mk_eq_mk_of_pos {p q : Z × ℝ} (hp : 0 < p.2) (h : mk p = mk q) : p = q := by
  rcases mk_eq_mk.1 h with h | ⟨h, _⟩
  · exact h
  · exact absurd hp (not_lt.2 h)

theorem continuous_mk [TopologicalSpace Z] : Continuous (mk : Z × ℝ → Cone Z) := continuous_quotient_mk'

theorem isOpen_iff [TopologicalSpace Z] {s : Set (Cone Z)} : IsOpen s ↔ IsOpen (mk ⁻¹' s) := Iff.rfl

theorem isQuotientMap_mk [TopologicalSpace Z] : IsQuotientMap (mk : Z × ℝ → Cone Z) := isQuotientMap_quotient_mk'

/-- The radial coordinate: the height clipped to `[0, ∞)`. -/
def radius : Cone Z → ℝ :=
  Quotient.lift (fun p : Z × ℝ => max p.2 0) (by
    rintro p q (rfl | ⟨hp, hq⟩)
    · rfl
    · simp [max_eq_right hp, max_eq_right hq])

@[simp] theorem radius_mk (p : Z × ℝ) : radius (mk p) = max p.2 0 := rfl

theorem radius_nonneg (w : Cone Z) : 0 ≤ radius w := by
  induction w using ind with
  | h p => exact le_max_right _ _

theorem continuous_radius [TopologicalSpace Z] : Continuous (radius : Cone Z → ℝ) :=
  (continuous_snd.max continuous_const).quotient_lift _

/-- Every point is `mk (z, radius w)` for some direction `z`. -/
theorem exists_rep (w : Cone Z) : ∃ z : Z, w = mk (z, radius w) := by
  induction w using ind with
  | h p =>
    refine ⟨p.1, ?_⟩
    rcases le_or_gt p.2 0 with h | h
    · exact mk_eq_mk_of_nonpos h (by simp [max_eq_right h])
    · simp [max_eq_left h.le]

/-! ### Radial maps -/

/-- A fibrewise reparametrisation of heights descends to the cone when it preserves `≤ 0`. -/
def radial (φ : Z → ℝ → ℝ) (hφ : ∀ z t, t ≤ 0 → φ z t ≤ 0) : Cone Z → Cone Z :=
  Quotient.lift (fun p : Z × ℝ => mk (p.1, φ p.1 p.2)) (by
    rintro p q (rfl | ⟨hp, hq⟩)
    · rfl
    · exact mk_eq_mk_of_nonpos (hφ _ _ hp) (hφ _ _ hq))

@[simp] theorem radial_mk (φ : Z → ℝ → ℝ) (hφ : ∀ z t, t ≤ 0 → φ z t ≤ 0) (p : Z × ℝ) :
    radial φ hφ (mk p) = mk (p.1, φ p.1 p.2) := rfl

theorem continuous_radial [TopologicalSpace Z] (φ : Z → ℝ → ℝ) (hφ : ∀ z t, t ≤ 0 → φ z t ≤ 0)
    (h : Continuous fun p : Z × ℝ => φ p.1 p.2) : Continuous (radial φ hφ) :=
  (continuous_mk.comp (continuous_fst.prodMk h)).quotient_lift _

/-- A pair of mutually inverse continuous radial reparametrisations gives a homeomorphism of the
cone. -/
def radialHomeomorph [TopologicalSpace Z] (φ ψ : Z → ℝ → ℝ) (hφ : ∀ z t, t ≤ 0 → φ z t ≤ 0)
    (hψ : ∀ z t, t ≤ 0 → ψ z t ≤ 0) (hφc : Continuous fun p : Z × ℝ => φ p.1 p.2)
    (hψc : Continuous fun p : Z × ℝ => ψ p.1 p.2) (h1 : ∀ z t, ψ z (φ z t) = t)
    (h2 : ∀ z t, φ z (ψ z t) = t) : Cone Z ≃ₜ Cone Z where
  toFun := radial φ hφ
  invFun := radial ψ hψ
  left_inv w := by
    induction w using ind with
    | h p => simp [h1]
  right_inv w := by
    induction w using ind with
    | h p => simp [h2]
  continuous_toFun := continuous_radial φ hφ hφc
  continuous_invFun := continuous_radial ψ hψ hψc

@[simp] theorem radialHomeomorph_apply_mk [TopologicalSpace Z] (φ ψ : Z → ℝ → ℝ) (hφ : ∀ z t, t ≤ 0 → φ z t ≤ 0)
    (hψ : ∀ z t, t ≤ 0 → ψ z t ≤ 0) (hφc : Continuous fun p : Z × ℝ => φ p.1 p.2)
    (hψc : Continuous fun p : Z × ℝ => ψ p.1 p.2) (h1 : ∀ z t, ψ z (φ z t) = t)
    (h2 : ∀ z t, φ z (ψ z t) = t) (p : Z × ℝ) :
    radialHomeomorph φ ψ hφ hψ hφc hψc h1 h2 (mk p) = mk (p.1, φ p.1 p.2) := rfl

/-! ### The cone distance -/

variable [MetricSpace Z]

/-- The cone distance on representatives. -/
def cdist (p q : Z × ℝ) : ℝ :=
  |max p.2 0 - max q.2 0| + min (max p.2 0) (max q.2 0) * min (dist p.1 q.1) 1

theorem cdist_nonneg (p q : Z × ℝ) : 0 ≤ cdist p q :=
  add_nonneg (abs_nonneg _)
    (mul_nonneg (le_min (le_max_right _ _) (le_max_right _ _)) (le_min dist_nonneg zero_le_one))

theorem cdist_comm (p q : Z × ℝ) : cdist p q = cdist q p := by
  simp only [cdist, abs_sub_comm, min_comm (max p.2 0), dist_comm]

theorem cdist_self (p : Z × ℝ) : cdist p p = 0 := by simp [cdist]

theorem cdist_of_nonpos_left {p q : Z × ℝ} (hp : p.2 ≤ 0) : cdist p q = max q.2 0 := by
  rw [cdist, max_eq_right hp, zero_sub, abs_neg, abs_of_nonneg (le_max_right _ _),
    min_eq_left (le_max_right _ _), zero_mul, add_zero]

theorem cdist_of_nonpos_right {p q : Z × ℝ} (hq : q.2 ≤ 0) : cdist p q = max p.2 0 := by
  rw [cdist_comm, cdist_of_nonpos_left hq]

theorem cdist_respects (a₁ b₁ a₂ b₂ : Z × ℝ) (ha : ConeRel a₁ a₂) (hb : ConeRel b₁ b₂) :
    cdist a₁ b₁ = cdist a₂ b₂ := by
  rcases ha with rfl | ⟨ha₁, ha₂⟩ <;> rcases hb with rfl | ⟨hb₁, hb₂⟩
  · rfl
  · rw [cdist_of_nonpos_right hb₁, cdist_of_nonpos_right hb₂]
  · rw [cdist_of_nonpos_left ha₁, cdist_of_nonpos_left ha₂]
  · rw [cdist_of_nonpos_left ha₁, cdist_of_nonpos_left ha₂, max_eq_right hb₁, max_eq_right hb₂]

theorem min_add_one_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min (x + y) 1 ≤ min x 1 + min y 1 := by
  have h0x : 0 ≤ min x 1 := le_min hx zero_le_one
  have h0y : 0 ≤ min y 1 := le_min hy zero_le_one
  have hle : min (x + y) 1 ≤ 1 := min_le_right _ _
  rcases le_or_gt x 1 with hx1 | hx1
  · rcases le_or_gt y 1 with hy1 | hy1
    · rw [min_eq_left hx1, min_eq_left hy1]; exact min_le_left _ _
    · rw [min_eq_right hy1.le]; linarith
  · rw [min_eq_right hx1.le]; linarith

theorem cone_triangle_aux {a b c r₁ r₂ r₃ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h1 : 0 ≤ r₁) (h2 : 0 ≤ r₂) (h3le : r₃ ≤ 1) (htri : r₃ ≤ r₁ + r₂) :
    |a - c| + min a c * r₃ ≤ |a - b| + min a b * r₁ + (|b - c| + min b c * r₂) := by
  have habs := abs_sub_le a b c
  rcases le_or_gt (min a c) b with hm | hm
  · have hab : min a c ≤ min a b := le_min (min_le_left _ _) hm
    have hbc : min a c ≤ min b c := le_min hm (min_le_right _ _)
    have e1 := mul_le_mul_of_nonneg_left htri (le_min ha hc)
    have e2 := mul_le_mul_of_nonneg_right hab h1
    have e3 := mul_le_mul_of_nonneg_right hbc h2
    rw [mul_add] at e1
    linarith
  · have hba : b < a := lt_of_lt_of_le hm (min_le_left _ _)
    have hbc : b < c := lt_of_lt_of_le hm (min_le_right _ _)
    rw [min_eq_right hba.le, min_eq_left hbc.le, abs_of_pos (sub_pos.2 hba),
      abs_of_neg (sub_neg.2 hbc)]
    have habsac : |a - c| = max a c - min a c := by
      rcases le_total a c with h | h
      · rw [abs_of_nonpos (sub_nonpos.2 h), max_eq_right h, min_eq_left h]; ring
      · rw [abs_of_nonneg (sub_nonneg.2 h), max_eq_left h, min_eq_right h]
    have hmax : min a c + max a c = a + c := min_add_max a c
    have e1 : 0 ≤ (min a c - b) * (2 - r₃) := mul_nonneg (by linarith) (by linarith)
    have e2 : b * r₃ ≤ b * (r₁ + r₂) := mul_le_mul_of_nonneg_left htri hb
    nlinarith [e1, e2, habsac, hmax]

theorem cdist_triangle (p q r : Z × ℝ) : cdist p r ≤ cdist p q + cdist q r := by
  have hρ : min (dist p.1 r.1) 1 ≤ min (dist p.1 q.1) 1 + min (dist q.1 r.1) 1 :=
    (min_le_min_right 1 (dist_triangle p.1 q.1 r.1)).trans
      (min_add_one_le dist_nonneg dist_nonneg)
  exact cone_triangle_aux (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
    (le_min dist_nonneg zero_le_one) (le_min dist_nonneg zero_le_one) (min_le_right _ _) hρ

theorem coneRel_of_cdist_eq_zero {p q : Z × ℝ} (h : cdist p q = 0) : ConeRel p q := by
  have hm : 0 ≤ min (max p.2 0) (max q.2 0) * min (dist p.1 q.1) 1 :=
    mul_nonneg (le_min (le_max_right _ _) (le_max_right _ _)) (le_min dist_nonneg zero_le_one)
  have habs := abs_nonneg (max p.2 0 - max q.2 0)
  have h1 : |max p.2 0 - max q.2 0| = 0 := by unfold cdist at h; linarith
  have h2 : min (max p.2 0) (max q.2 0) * min (dist p.1 q.1) 1 = 0 := by unfold cdist at h; linarith
  have heq : max p.2 0 = max q.2 0 := sub_eq_zero.1 (abs_eq_zero.1 h1)
  rcases le_or_gt p.2 0 with hp | hp
  · right
    refine ⟨hp, ?_⟩
    have h0 : max q.2 0 = 0 := by rw [← heq, max_eq_right hp]
    exact max_eq_right_iff.1 h0
  · left
    have hqpos : 0 < q.2 := by
      by_contra hq
      push Not at hq
      rw [max_eq_right hq] at heq
      linarith [le_max_left p.2 0]
    have hmin : min (max p.2 0) (max q.2 0) = p.2 := by
      rw [heq, min_self, ← heq, max_eq_left hp.le]
    rw [hmin] at h2
    have hd : min (dist p.1 q.1) 1 = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd h hp.ne'
      · exact h
    have hd0 : dist p.1 q.1 = 0 := by
      rcases min_eq_iff.1 hd with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h one_ne_zero
    rw [max_eq_left hp.le, max_eq_left hqpos.le] at heq
    exact Prod.ext (dist_eq_zero.1 hd0) heq

theorem continuous_cdist_right (p : Z × ℝ) : Continuous fun q : Z × ℝ => cdist p q := by
  unfold cdist
  exact ((continuous_const.sub (continuous_snd.max continuous_const)).abs).add
    ((continuous_const.min (continuous_snd.max continuous_const)).mul
      ((continuous_const.dist continuous_fst).min continuous_const))

instance : Dist (Cone Z) := ⟨Quotient.lift₂ cdist cdist_respects⟩

theorem dist_mk_mk (p q : Z × ℝ) : dist (mk p) (mk q) = cdist p q := rfl

/-- The metric topology agrees with the quotient topology (compactness of `Z` is used at the cone
point). -/
theorem isOpen_iff_forall_ball [CompactSpace Z] {s : Set (Cone Z)} :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, dist x y < ε → y ∈ s := by
  constructor
  · intro hs x hx
    have hpre : IsOpen (mk ⁻¹' s) := hs
    induction x using ind with
    | h p =>
      rcases le_or_gt p.2 0 with ht | ht
      · -- the cone point: use the tube lemma around `Z × {0}`
        have hsub : (univ : Set Z) ×ˢ ({0} : Set ℝ) ⊆ mk ⁻¹' s := by
          rintro ⟨z', t'⟩ ⟨-, ht'⟩
          simp only [mem_singleton_iff] at ht'
          show mk (z', t') ∈ s
          rw [mk_eq_mk_of_nonpos (by simp [ht']) ht]
          exact hx
        obtain ⟨u, v, -, hv, huniv, h0v, huv⟩ :=
          generalized_tube_lemma isCompact_univ isCompact_singleton hpre hsub
        obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
        refine ⟨η, hη, ?_⟩
        intro y hy
        induction y using ind with
        | h q =>
          rw [dist_mk_mk, cdist_of_nonpos_left ht] at hy
          rcases le_or_gt q.2 0 with hq | hq
          · rw [mk_eq_mk_of_nonpos hq ht]; exact hx
          · rw [max_eq_left hq.le] at hy
            have hq' : q ∈ u ×ˢ v := by
              refine ⟨huniv (mem_univ _), hball ?_⟩
              rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hq]
              exact hy
            exact huv hq'
      · -- positive height: a product ball
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hpre p hx
        set t := p.2 with ht_def
        set η := min ε 1 with hη_def
        have hη : 0 < η := lt_min hε one_pos
        have hη1 : η ≤ 1 := min_le_right _ _
        have hηε : η ≤ ε := min_le_left _ _
        refine ⟨min (min η (t / 2)) (t * η / 2),
          lt_min (lt_min hη (by positivity)) (by positivity), ?_⟩
        intro y hy
        induction y using ind with
        | h q =>
          rw [dist_mk_mk] at hy
          have hm : 0 ≤ min (max p.2 0) (max q.2 0) * min (dist p.1 q.1) 1 :=
            mul_nonneg (le_min (le_max_right _ _) (le_max_right _ _))
              (le_min dist_nonneg zero_le_one)
          have habs := abs_nonneg (max p.2 0 - max q.2 0)
          have hy1 : |max p.2 0 - max q.2 0| < min (min η (t / 2)) (t * η / 2) := by
            unfold cdist at hy; linarith
          have hy2 : min (max p.2 0) (max q.2 0) * min (dist p.1 q.1) 1 <
              min (min η (t / 2)) (t * η / 2) := by
            unfold cdist at hy; linarith
          have hlt1 : |max p.2 0 - max q.2 0| < t / 2 :=
            lt_of_lt_of_le hy1 ((min_le_left _ _).trans (min_le_right _ _))
          have hltη : |max p.2 0 - max q.2 0| < η :=
            lt_of_lt_of_le hy1 ((min_le_left _ _).trans (min_le_left _ _))
          have hy3 : min (max p.2 0) (max q.2 0) * min (dist p.1 q.1) 1 < t * η / 2 :=
            lt_of_lt_of_le hy2 (min_le_right _ _)
          rw [max_eq_left ht.le] at hlt1 hltη hy3
          have hqpos : 0 < q.2 := by
            by_contra hq
            push Not at hq
            rw [max_eq_right hq, sub_zero, abs_of_pos ht] at hlt1
            linarith
          rw [max_eq_left hqpos.le] at hltη hy3 hlt1
          have hq2 : t / 2 < q.2 := by
            have := (abs_lt.1 hlt1).2
            linarith
          have hmin : t / 2 ≤ min t q.2 := le_min (by linarith) hq2.le
          have hd : min (dist p.1 q.1) 1 < η := by
            by_contra hcon
            push Not at hcon
            have : t / 2 * η ≤ min t q.2 * min (dist p.1 q.1) 1 :=
              mul_le_mul hmin hcon hη.le (by linarith)
            linarith
          have hdist : dist p.1 q.1 < ε := by
            rcases min_lt_iff.1 hd with h | h
            · exact lt_of_lt_of_le h hηε
            · exact absurd h (not_lt.2 hη1)
          apply hball
          rw [mem_ball, Prod.dist_eq, max_lt_iff]
          refine ⟨by rwa [dist_comm], ?_⟩
          rw [Real.dist_eq, abs_sub_comm]
          exact lt_of_lt_of_le hltη hηε
  · intro h
    rw [isOpen_iff, isOpen_iff_forall_mem_open]
    intro p hp
    obtain ⟨ε, hε, hball⟩ := h (mk p) hp
    refine ⟨{q | cdist p q < ε}, fun q hq => hball (mk q) hq, ?_, ?_⟩
    · exact isOpen_lt (continuous_cdist_right p) continuous_const
    · simp [cdist_self p, hε]

instance [CompactSpace Z] : MetricSpace (Cone Z) :=
  MetricSpace.ofDistTopology dist
    (fun x => by induction x using ind with | h p => exact cdist_self p)
    (fun x y => by
      induction x using ind with
      | h p =>
        induction y using ind with
        | h q => exact cdist_comm p q)
    (fun x y z => by
      induction x using ind with
      | h p =>
        induction y using ind with
        | h q =>
          induction z using ind with
          | h r => exact cdist_triangle p q r)
    (fun _ => isOpen_iff_forall_ball)
    (fun x y hxy => by
      induction x using ind with
      | h p =>
        induction y using ind with
        | h q => exact mk_eq_mk.2 (coneRel_of_cdist_eq_zero hxy))

/-- Freedman's property (2): on a cone line the distance is the difference of the radii. -/
theorem dist_mk_same_dir (z : Z) (s t : ℝ) :
    dist (mk (z, s)) (mk (z, t)) = |max s 0 - max t 0| := by
  rw [dist_mk_mk, cdist]; simp

theorem dist_mk_le (p q : Z × ℝ) :
    dist (mk p) (mk q) ≤ |max p.2 0 - max q.2 0| + min (max p.2 0) (max q.2 0) := by
  rw [dist_mk_mk, cdist]
  have h0 : 0 ≤ min (max p.2 0) (max q.2 0) := le_min (le_max_right _ _) (le_max_right _ _)
  have := mul_le_of_le_one_right h0 (min_le_right (dist p.1 q.1) 1)
  linarith

/-- The radius is `1`-Lipschitz. -/
theorem abs_radius_sub_le (w w' : Cone Z) : |radius w - radius w'| ≤ dist w w' := by
  induction w using ind with
  | h p =>
    induction w' using ind with
    | h q =>
      rw [dist_mk_mk, cdist, radius_mk, radius_mk]
      have : 0 ≤ min (max p.2 0) (max q.2 0) * min (dist p.1 q.1) 1 :=
        mul_nonneg (le_min (le_max_right _ _) (le_max_right _ _)) (le_min dist_nonneg zero_le_one)
      linarith

end Cone

end Poincare4D.BingShrinking

end
