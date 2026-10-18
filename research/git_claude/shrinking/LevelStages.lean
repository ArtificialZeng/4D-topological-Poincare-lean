import StandardStages

/-!
# Level-wise standard Whitehead stages: the criterion behind Freedman's Theorem 7.4

Freedman 1982, Theorem 7.4 (Shapiro, Bing, Andrews–Rubin; printed p. 422): `(D² × S¹ / Wh) × ℝ` is homeomorphic to
`D² × S¹ × ℝ`; "in particular the quotient `π : D² × S¹ × ℝ → (D² × S¹ / Wh) × ℝ` is ABH". Here `Wh` is a
3-dimensional Whitehead continuum in the 3-dimensional solid torus `D² × S¹` and the nondegenerate elements of the
decomposition are the *level sets* `Δ × {t}` (`Δ` a component of `Wh`, `t ∈ ℝ`). Addendum A (p. 423) allows any
"Whitehead decomposition" (a finitely branching tree of solid tori); Addenda C and E (pp. 424–425) are the forms
consumed by §8 Step 3 (the star-like neighbourhoods of the `Q_i`, p. 429–430).

This decomposition is *not* of the kind treated in `DefiningSequence`: the level sets are not the components of the
intersection of a defining sequence (the components of `⋂ₖ (Tₖ × ℝ)` are the sets `Δ × ℝ`), so
`nearHomeomorphismRel_of_definingSequence` does not apply, and a translation-equivariant homeomorphism cannot shrink
them at all (it induces a homeomorphism of the 3-dimensional level). Freedman's proof (p. 423, Diagram 7.4): the
shrinking homeomorphism of stage `i` is "a lift followed by a twist", the lift shears in the fourth coordinate to
exchange the self-clasping of each `T_{i+1} × r` for a clasping of `T_{i+1} × r₀` with `T_{i+1} × r₁`, and the twist
"places each `T_{i+1}` in a fixed rod `D² × θ × ℝ` and is tapered continuously (but not uniformly continuously) to
the identity near `∂T_i`".

This file isolates the *criterion*: a compact metric space `X` carrying, at every stage `k`, finitely many pairwise
disjoint charted copies `φ k m '' solidTorus 1` of the model solid torus (the level coordinate is `y₁ = p.2.1`, the
3-dimensional part is `(θ, w) = (p.1, p.2.2)`), such that every nontrivial fibre of `f : X → Y` lies in a charted
*level set* of a thin standard tube, with radii `r k → 0`. The standard tube and its unclasping move are abstracted
into `LevelMoveData` (to be supplied by the level model: CL-003-LEVELMODEL/LEVELUNCLASP); the two metric hypotheses
replace the usc smallness that compactness gave for free in `DefiningSequence`:

* `hvert` (vertical equicontinuity, uniform in the stage): charted vertical segments of model height `≤ s` are
  `ε`-small — the stages of a level decomposition preserve the level coordinate;
* `hslab` (slab smallness at deep stages): for every `ε` there is a slab height `s` such that, at all stages
  `k ≥ K`, any two points of a charted torus whose model levels differ by `≤ s` have `ε`-close images under `f`
  (all elements inside a stage torus run along its core, so a thin slab is close to each of them in the quotient).

The conclusion is `NearHomeomorphism f` (Theorem 7.1, `nearHomeomorphism_of_shrinkable`): at a deep stage the
transported model move makes every level fibre `ε`-small (3-dimensional smallness from the move with the charts'
uniform continuity on the compact model torus, vertical smallness from `hvert`) and moves `f` by less than `ε`
(`hslab`). Nothing about the §6 design or about the geometry of the clasped tube is claimed here; `LevelMoveData.empty`
only records that the interface is consistent.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking

open Set Metric Topology Filter Function Whitehead

namespace Whitehead

/-! ### Levels and level sets of the model -/

/-- The 3-dimensional part `(θ, w)` of a model point; the level coordinate is `p.2.1`. -/
def levelProj (p : Ambient) : Real.Angle × ℂ := (p.1, p.2.2)

/-- The level set at height `t` of a 3-dimensional set `S`: the points of `S × {t}`. -/
def levelSet (S : Set (Real.Angle × ℂ)) (t : ℝ) : Set Ambient := {p | levelProj p ∈ S ∧ p.2.1 = t}

theorem levelSet_mono {S S' : Set (Real.Angle × ℂ)} (h : S ⊆ S') (t : ℝ) : levelSet S t ⊆ levelSet S' t :=
  fun _ hp => ⟨h hp.1, hp.2⟩

/-- **The interface to the level model.** A standard level tube `tube r` (a 3-dimensional set, the closed `r`-tube
around the standard level-clasped loop) together with its unclasping move: for every level tolerance `s` there is a
radius `r₀` such that, for every `ρ`, a homeomorphism of the model supported in `solidTorus 1`, preserving it, moving
the level coordinate by at most `s`, places every level set of the `r₀`-tube (levels `|t| ≤ 1/2`) in a
3-dimensionally `ρ`-small set. The radius depends on `s` only: the smallness `ρ` is obtained by iterating a
level-preserving shrink after the unclasping. -/
structure LevelMoveData where
  /-- the closed `r`-tube around the standard level loop -/
  tube : ℝ → Set (Real.Angle × ℂ)
  tube_mono : ∀ {r r' : ℝ}, r ≤ r' → tube r ⊆ tube r'
  /-- thin tubes lie in the unit disk of the fibre -/
  tube_norm : ∀ {r : ℝ}, r ≤ 1 / 2 → ∀ q ∈ tube r, ‖q.2‖ ≤ 1
  /-- the unclasping move -/
  move : ∀ s : ℝ, 0 < s → ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 2 ∧ ∀ ρ : ℝ, 0 < ρ → ∃ h : Ambient ≃ₜ Ambient,
    (∀ p, p ∉ solidTorus 1 → h p = p) ∧ (∀ p ∈ solidTorus 1, h p ∈ solidTorus 1) ∧
    (∀ p, |(h p).2.1 - p.2.1| ≤ s) ∧
    ∀ t : ℝ, |t| ≤ 1 / 2 → ∀ p ∈ levelSet (tube r₀) t, ∀ p' ∈ levelSet (tube r₀) t,
      dist (levelProj (h p)) (levelProj (h p')) < ρ

/-- Level sets of thin tubes at levels `|t| ≤ 1/2` lie in the model solid torus. -/
theorem LevelMoveData.levelSet_subset_solidTorus (D : LevelMoveData) {r t : ℝ} (hr : r ≤ 1 / 2)
    (ht : |t| ≤ 1 / 2) : levelSet (D.tube r) t ⊆ solidTorus 1 := by
  rintro p ⟨hp, hpt⟩
  show ‖p.2‖ ≤ 1
  rw [Prod.norm_def]
  refine max_le ?_ (D.tube_norm hr _ hp)
  rw [Real.norm_eq_abs, hpt]
  linarith

/-- Consistency check only: the empty tube with the identity move satisfies the interface. The actual clasped tube
and its unclasping are the content of the level model (CL-003-LEVELMODEL / CL-003-LEVELUNCLASP). -/
def LevelMoveData.empty : LevelMoveData where
  tube _ := ∅
  tube_mono _ := Subset.rfl
  tube_norm _ _ hq := (Set.notMem_empty _ hq).elim
  move s hs := ⟨1 / 2, by norm_num, le_rfl, fun _ _ => ⟨Homeomorph.refl _, fun _ _ => rfl, fun _ hp => hp,
    fun _ => by simp [hs.le], fun _ _ _ hp => (Set.notMem_empty _ hp.1).elim⟩⟩

end Whitehead

/-- A positive lower bound for finitely many positive reals. -/
theorem exists_pos_forall_le_fin {n : ℕ} (δ : Fin n → ℝ) (hδ : ∀ m, 0 < δ m) :
    ∃ d : ℝ, 0 < d ∧ ∀ m, d ≤ δ m := by
  induction n with
  | zero => exact ⟨1, one_pos, fun m => m.elim0⟩
  | succ n ih =>
    obtain ⟨d, hd, hdle⟩ := ih (fun m => δ m.succ) (fun m => hδ m.succ)
    refine ⟨min (δ 0) d, lt_min (hδ 0) hd, fun m => ?_⟩
    refine Fin.cases ?_ (fun m => ?_) m
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hdle m)

/-- **Theorem 7.4, chart criterion.** Let `X`, `Y` be compact metric spaces and `f : X → Y` a continuous surjection.
Suppose every stage `k` carries finitely many pairwise disjoint charted model tori `φ k m '' solidTorus 1`
(`φ k m : OpenPartialHomeomorph Ambient X`, source containing `solidTorus 1`), every nontrivial fibre of `f` lies
in a charted level set `φ k m '' levelSet (D.tube (r k)) t` (`|t| ≤ 1/2`) at every stage, with `r k → 0`, the charts
are vertically equicontinuous uniformly in the stage (`hvert`), and slabs of small model height are `f`-small at
deep stages (`hslab`). Then `f` is approximable by homeomorphisms. -/
theorem nearHomeomorphism_of_levelWhiteheadStages {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] (D : LevelMoveData) {f : X → Y} (hf : Continuous f)
    (hsurj : Surjective f) {n : ℕ → ℕ} (φ : ∀ k, Fin (n k) → OpenPartialHomeomorph Ambient X)
    (hsrc : ∀ k m, solidTorus 1 ⊆ (φ k m).source)
    (hdisj : ∀ k, Pairwise fun m m' => Disjoint (φ k m '' solidTorus 1) (φ k m' '' solidTorus 1))
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hcomp : ∀ k y, (f ⁻¹' {y}).Nontrivial →
      ∃ m, ∃ t : ℝ, |t| ≤ 1 / 2 ∧ f ⁻¹' {y} ⊆ φ k m '' levelSet (D.tube (r k)) t)
    (hvert : ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 < s ∧ ∀ k m, ∀ p ∈ solidTorus 1, ∀ q ∈ solidTorus 1,
      p.1 = q.1 → p.2.2 = q.2.2 → |p.2.1 - q.2.1| ≤ s → dist (φ k m p) (φ k m q) < ε)
    (hslab : ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 < s ∧ ∃ K : ℕ, ∀ k, K ≤ k → ∀ m, ∀ p ∈ solidTorus 1,
      ∀ q ∈ solidTorus 1, |p.2.1 - q.2.1| ≤ s → dist (f (φ k m p)) (f (φ k m q)) < ε) :
    NearHomeomorphism f := by
  refine nearHomeomorphism_of_shrinkable f hf hsurj ?_
  intro ε hε
  obtain ⟨s₁, hs₁, hvert'⟩ := hvert (ε / 3) (by positivity)
  obtain ⟨s₂, hs₂, K, hslab'⟩ := hslab ε hε
  set s : ℝ := min (s₁ / 2) s₂ with hs_def
  have hspos : 0 < s := lt_min (by positivity) hs₂
  have hs_le₁ : s ≤ s₁ / 2 := min_le_left _ _
  have hs_le₂ : s ≤ s₂ := min_le_right _ _
  obtain ⟨r₀, hr₀, hr₀half, hmove⟩ := D.move s hspos
  obtain ⟨K', hK'⟩ := Metric.tendsto_atTop.1 hr r₀ hr₀
  set k : ℕ := max K K' with hk_def
  have hrk : r k ≤ r₀ := by
    have h := hK' k (le_max_right _ _)
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans h.le
  -- uniform continuity of the finitely many charts of stage `k` on the compact model torus
  have hunif : ∀ m, ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ solidTorus 1, ∀ q ∈ solidTorus 1,
      dist p q < δ → dist (φ k m p) (φ k m q) < ε / 3 := by
    intro m
    have hc : ContinuousOn (φ k m) (solidTorus 1) := (φ k m).continuousOn.mono (hsrc k m)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_solidTorus 1).uniformContinuousOn_of_continuous hc) (ε / 3) (by positivity)
    exact ⟨δ, hδ, hδ'⟩
  choose δ hδpos hδ using hunif
  obtain ⟨d, hd, hdle⟩ := exists_pos_forall_le_fin δ hδpos
  obtain ⟨h, hid, hinv, hlev, hsmall⟩ := hmove d hd
  -- transport the model move along each chart of stage `k` and combine over the disjoint charted tori
  have htr : ∀ m, ∃ H : X ≃ₜ X, (∀ z ∈ (φ k m).source, H (φ k m z) = φ k m (h z)) ∧
      ∀ x, x ∉ φ k m '' solidTorus 1 → H x = x :=
    fun m => (φ k m).exists_transport' h (isCompact_solidTorus 1) (hsrc k m) hid hinv
  choose H hH hHid using htr
  obtain ⟨G, hG, hGid⟩ := exists_homeomorph_of_pairwise_disjoint_supports
    (fun m => φ k m '' solidTorus 1) H (hdisj k)
    (by
      rintro m x ⟨p, hp, rfl⟩
      rw [hH m p (hsrc k m hp)]
      exact ⟨h p, hinv p hp, rfl⟩)
    hHid
  refine ⟨G, ?_, ?_⟩
  · -- every fibre becomes `ε`-small
    intro x x' hxx'
    by_cases hnt : (f ⁻¹' {f x}).Nontrivial
    · obtain ⟨m, t, ht, hsub⟩ := hcomp k (f x) hnt
      have hx : x ∈ f ⁻¹' {f x} := Set.mem_singleton _
      have hx' : x' ∈ f ⁻¹' {f x} := Set.mem_singleton_iff.2 hxx'.symm
      obtain ⟨p, hp, rfl⟩ := hsub hx
      obtain ⟨p', hp', rfl⟩ := hsub hx'
      have hp₀ : p ∈ levelSet (D.tube r₀) t := levelSet_mono (D.tube_mono hrk) t hp
      have hp₀' : p' ∈ levelSet (D.tube r₀) t := levelSet_mono (D.tube_mono hrk) t hp'
      have hpT : p ∈ solidTorus 1 := D.levelSet_subset_solidTorus hr₀half ht hp₀
      have hpT' : p' ∈ solidTorus 1 := D.levelSet_subset_solidTorus hr₀half ht hp₀'
      rw [hG m _ ⟨p, hpT, rfl⟩, hG m _ ⟨p', hpT', rfl⟩, hH m p (hsrc k m hpT), hH m p' (hsrc k m hpT')]
      -- the image points `a = h p`, `b = h p'`: levels within `2 s`, 3-dimensional parts `d`-close
      set a : Ambient := h p with ha
      set b : Ambient := h p' with hb
      have haT : ‖a.2‖ ≤ 1 := hinv p hpT
      have hbT : ‖b.2‖ ≤ 1 := hinv p' hpT'
      have h3 : dist (levelProj a) (levelProj b) < d := hsmall t ht p hp₀ p' hp₀'
      have hlev_ab : |a.2.1 - b.2.1| ≤ s₁ := by
        have h1 : |a.2.1 - t| ≤ s := by have := hlev p; rwa [hp.2] at this
        have h2 : |b.2.1 - t| ≤ s := by have := hlev p'; rwa [hp'.2] at this
        calc |a.2.1 - b.2.1| ≤ |a.2.1 - t| + |t - b.2.1| := abs_sub_le _ _ _
          _ = |a.2.1 - t| + |b.2.1 - t| := by rw [abs_sub_comm t]
          _ ≤ s + s := add_le_add h1 h2
          _ ≤ s₁ := by linarith
      -- the intermediate point: 3-dimensional part of `a`, level of `b`
      set q : Ambient := (a.1, (b.2.1, a.2.2)) with hq
      have hqT : q ∈ solidTorus 1 := by
        show ‖(b.2.1, a.2.2)‖ ≤ 1
        rw [Prod.norm_def]
        exact max_le ((norm_fst_le b.2).trans hbT) ((norm_snd_le a.2).trans haT)
      have h₁ : dist (φ k m a) (φ k m q) < ε / 3 := hvert' k m a haT q hqT rfl rfl hlev_ab
      have h₂ : dist (φ k m q) (φ k m b) < ε / 3 := by
        refine hδ m q hqT b hbT ?_
        refine lt_of_le_of_lt ?_ (h3.trans_le (hdle m))
        simp only [hq, levelProj, Prod.dist_eq, dist_self]
        exact max_le_max le_rfl (max_le dist_nonneg le_rfl)
      calc dist (φ k m a) (φ k m b) ≤ dist (φ k m a) (φ k m q) + dist (φ k m q) (φ k m b) :=
            dist_triangle _ _ _
        _ < ε / 3 + ε / 3 := add_lt_add h₁ h₂
        _ < ε := by linarith
    · rw [Set.not_nontrivial_iff] at hnt
      have hxx : x = x' := hnt (Set.mem_singleton _) (Set.mem_singleton_iff.2 hxx'.symm)
      subst hxx
      simpa using hε
  · -- `G` moves `f` by less than `ε`
    intro x
    by_cases hx : ∃ m, x ∈ φ k m '' solidTorus 1
    · obtain ⟨m, p, hp, rfl⟩ := hx
      rw [hG m _ ⟨p, hp, rfl⟩, hH m p (hsrc k m hp)]
      refine hslab' k (le_max_left _ _) m p hp (h p) (hinv p hp) ?_
      have := hlev p
      rw [abs_sub_comm] at this
      exact this.trans hs_le₂
    · have hx' : ∀ m, x ∉ φ k m '' solidTorus 1 := fun m hm => hx ⟨m, hm⟩
      rw [hGid x hx']
      simpa using hε

end Poincare4D.BingShrinking
