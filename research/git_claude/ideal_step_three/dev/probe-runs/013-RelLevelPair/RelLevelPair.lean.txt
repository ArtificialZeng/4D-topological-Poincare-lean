import RelLevelPairTarget

/-!
# The level criterion for pairs (proof)

Proof of the frozen `relLevelPairTarget`. The statement and this proof were written by the independent reviewer of
the Step 3 route (`REVIEW-STEP3-ROUTE-20261110.md`, MAJOR 2, scratch file `RelLevelPair.lean`, sha256
`27303ce3…ea9e66`, archived in `dev/review-scratch/`); the lead adapted the namespace and the last theorem to the
frozen target and is responsible for the official compile and the audit.

* `nearHomeomorphismRel_pair`: the relative Bing criterion for pairs. If the shrinking homeomorphisms fix `A`
  pointwise and preserve a closed saturated set `C` whose frontier lies in `A`, the approximating homeomorphisms can
  be chosen with `e = f` on `A` and `e '' C = f '' C` (the Baire argument of `RelativeBing` with two more closed
  conditions: values on `C` in `f '' C`, values on the closure of the complement in its image).
* `torus_dichotomy`: a charted model torus which misses the frontier of a closed set lies in its interior or in its
  complement (the torus is connected).
* `relLevelPair_holds`: `C` is saturated and preserved by the transported level moves because of the dichotomy; the
  rest is the proof of the level criterion (`exists_levelMove`, `exists_transport'`,
  `exists_homeomorph_of_pairwise_disjoint_supports`, three kinds of fibres).
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.RelLevelStages

open Set Metric Topology Filter Function BoundedContinuousFunction
open Poincare4D.BingShrinking
open Poincare4D.BingShrinking.Whitehead

section Pair

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]

omit [CompactSpace X] [CompactSpace Y] in
/-- "The values on `C` lie in the closed set `F`" is a closed condition. -/
theorem isClosed_mapsInto (C : Set X) {F : Set Y} (hF : IsClosed F) :
    IsClosed {g : X →ᵇ Y | ∀ x ∈ C, g x ∈ F} := by
  have : {g : X →ᵇ Y | ∀ x ∈ C, g x ∈ F} = ⋂ x ∈ C, {g : X →ᵇ Y | g x ∈ F} := by
    ext g; simp
  rw [this]
  exact isClosed_biInter fun x _ => hF.preimage (continuous_evalPoint x)

/-- **Relative Bing criterion for pairs** (compact form). -/
theorem nearHomeomorphismRel_pair (f : X → Y) (hf : Continuous f) (hsurj : Surjective f) {A C : Set X}
    (hC : IsClosed C) (hfr : frontier C ⊆ A) (hsat : ∀ x ∈ C, ∀ x', f x' = f x → x' ∈ C)
    (hsh : ∀ ε : ℝ, 0 < ε → ∃ k : X ≃ₜ X, (∀ x ∈ A, k x = x) ∧ (∀ x, k x ∈ C ↔ x ∈ C) ∧
      (∀ x x', f x = f x' → dist (k x) (k x') < ε) ∧ ∀ x, dist (f x) (f (k x)) < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ e : X ≃ₜ Y, (∀ x, dist (f x) (e x) < ε) ∧ (∀ x ∈ A, e x = f x) ∧
      e '' C = f '' C := by
  intro ε hε
  classical
  set C₂ : Set X := closure Cᶜ with hC₂
  have hFC : IsClosed (f '' C) := (hC.isCompact.image hf).isClosed
  have hFC₂ : IsClosed (f '' C₂) := (isClosed_closure.isCompact.image hf).isClosed
  set S : Set (X →ᵇ Y) :=
    {g | ∃ k : X ≃ₜ X, (∀ x ∈ A, k x = x) ∧ (∀ x, k x ∈ C ↔ x ∈ C) ∧ g = comp f hf k ∧
      dist g (base f hf) < ε / 2} with hSdef
  set E : Set (X →ᵇ Y) := closure S with hEdef
  have hFS : base f hf ∈ S := ⟨Homeomorph.refl X, fun _ _ => rfl, fun _ => Iff.rfl, by
    ext x; simp [base_apply], by rw [dist_self]; positivity⟩
  have hFE : base f hf ∈ E := subset_closure hFS
  have hEball : E ⊆ closedBall (base f hf) (ε / 2) :=
    closure_minimal (fun g hg => mem_closedBall.2 (le_of_lt hg.choose_spec.2.2.2)) isClosed_closedBall
  have hEagree : E ⊆ {g : X →ᵇ Y | ∀ x ∈ A, g x = f x} := by
    refine closure_minimal ?_ (isClosed_agree f A)
    rintro g ⟨k, hkA, -, rfl, -⟩ x hx
    simp [hkA x hx]
  have hEC : E ⊆ {g : X →ᵇ Y | ∀ x ∈ C, g x ∈ f '' C} := by
    refine closure_minimal ?_ (isClosed_mapsInto C hFC)
    rintro g ⟨k, -, hkC, rfl, -⟩ x hx
    exact ⟨k x, (hkC x).2 hx, rfl⟩
  have hEC₂ : E ⊆ {g : X →ᵇ Y | ∀ x ∈ C₂, g x ∈ f '' C₂} := by
    refine closure_minimal ?_ (isClosed_mapsInto C₂ hFC₂)
    rintro g ⟨k, -, hkC, rfl, -⟩ x hx
    refine ⟨k x, ?_, rfl⟩
    have h1 : k '' Cᶜ ⊆ Cᶜ := by
      rintro _ ⟨z, hz, rfl⟩ hkz
      exact hz ((hkC z).1 hkz)
    exact closure_mono h1 (image_closure_subset_closure_image k.continuous ⟨x, hx, rfl⟩)
  have : Nonempty E := ⟨⟨_, hFE⟩⟩
  have hEclosed : IsClosed E := isClosed_closure
  let U : ℕ → Set E := fun n => Subtype.val ⁻¹' smallFibres X Y n
  have hUopen : ∀ n, IsOpen (U n) := fun n => (isOpen_smallFibres n).preimage continuous_subtype_val
  have hUdense : ∀ n, Dense (U n) := by
    intro n
    rw [Metric.dense_iff]
    rintro ⟨g, hgE⟩ r hr
    obtain ⟨s, hsS, hsg⟩ := Metric.mem_closure_iff.1 hgE (r / 2) (by positivity)
    obtain ⟨k, hkA, hkC, rfl, hsF⟩ := hsS
    set τ := ε / 2 - dist (comp f hf k) (base f hf) with hτ
    have hτpos : 0 < τ := by rw [hτ]; linarith
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨θ₁, hθ₁, hθ₁uc⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous k.symm.continuous) _ hn
    set θ := min (min (r / 2) τ) θ₁ with hθ
    have hθpos : 0 < θ := lt_min (lt_min (by positivity) hτpos) hθ₁
    have hθr : θ ≤ r / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hθτ : θ ≤ τ := (min_le_left _ _).trans (min_le_right _ _)
    have hθθ₁ : θ ≤ θ₁ := min_le_right _ _
    obtain ⟨k₀, hk₀A, hk₀C, hk₀fib, hk₀move⟩ := hsh θ hθpos
    let k' : X ≃ₜ X := k.trans k₀.symm
    have hk'A : ∀ x ∈ A, k' x = x := by
      intro x hx
      show k₀.symm (k x) = x
      rw [hkA x hx]
      exact k₀.symm_apply_eq.2 (hk₀A x hx).symm
    have hk'C : ∀ x, k' x ∈ C ↔ x ∈ C := by
      intro x
      show k₀.symm (k x) ∈ C ↔ x ∈ C
      rw [← hkC x, ← hk₀C (k₀.symm (k x)), Homeomorph.apply_symm_apply]
    have hclose : dist (comp f hf k') (comp f hf k) < θ := by
      rw [dist_lt_iff_of_compact hθpos]
      intro x
      have := hk₀move (k₀.symm (k x))
      rw [Homeomorph.apply_symm_apply] at this
      show dist (f (k₀.symm (k x))) (f (k x)) < θ
      exact this
    have hk'S : comp f hf k' ∈ S := by
      refine ⟨k', hk'A, hk'C, rfl, ?_⟩
      calc dist (comp f hf k') (base f hf)
          ≤ dist (comp f hf k') (comp f hf k) + dist (comp f hf k) (base f hf) := dist_triangle _ _ _
        _ < θ + dist (comp f hf k) (base f hf) := by linarith
        _ ≤ ε / 2 := by rw [hτ] at hθτ; linarith
    have hk'small : comp f hf k' ∈ smallFibres X Y n := by
      intro x x' hxx' heq
      change f (k₀.symm (k x)) = f (k₀.symm (k x')) at heq
      have hfib := hk₀fib _ _ heq
      rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at hfib
      have hlt : dist (k x) (k x') < θ₁ := lt_of_lt_of_le hfib hθθ₁
      have := hθ₁uc hlt
      simp only [Homeomorph.symm_apply_apply] at this
      linarith
    refine ⟨⟨comp f hf k', subset_closure hk'S⟩, ?_, hk'small⟩
    rw [mem_ball, Subtype.dist_eq]
    calc dist (comp f hf k') g ≤ dist (comp f hf k') (comp f hf k) + dist (comp f hf k) g :=
          dist_triangle _ _ _
      _ < θ + r / 2 := by rw [dist_comm (comp f hf k) g]; exact add_lt_add hclose hsg
      _ ≤ r := by linarith
  have hdense : Dense (⋂ n, U n) := dense_iInter_of_isOpen_nat hUopen hUdense
  obtain ⟨⟨g, hgE⟩, hg⟩ := hdense.nonempty
  have hgsmall : ∀ n, g ∈ smallFibres X Y n := fun n => (mem_iInter.1 hg n)
  have hinj : Injective g := injective_of_mem_smallFibres g hgsmall
  have hgsurj : Surjective g := by
    refine surjective_of_mem_closure S ?_ g hgE
    rintro s ⟨k, -, -, rfl, -⟩ y
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨k.symm x, by simp [hx]⟩
  let e : X ≃ₜ Y := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hinj, hgsurj⟩)
    g.continuous
  have he : ∀ x, e x = g x := fun _ => rfl
  refine ⟨e, fun x => ?_, fun x hx => hEagree hgE x hx, ?_⟩
  · have hdist : dist g (base f hf) ≤ ε / 2 := mem_closedBall.1 (hEball hgE)
    have h1 : dist (g x) (base f hf x) ≤ dist g (base f hf) := dist_coe_le_dist x
    rw [base_apply] at h1
    have : dist (g x) (f x) ≤ ε / 2 := le_trans h1 hdist
    show dist (f x) (g x) < ε
    rw [dist_comm]
    linarith
  · apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hEC hgE x hx
    · rintro _ ⟨c, hc, rfl⟩
      obtain ⟨x, hx⟩ := hgsurj (f c)
      by_cases hxC : x ∈ C
      · exact ⟨x, hxC, hx⟩
      · have hx₂ : x ∈ C₂ := subset_closure hxC
        obtain ⟨c₂, hc₂, hfc₂⟩ := hEC₂ hgE x hx₂
        have hc₂C : c₂ ∈ C := hsat c hc c₂ (hfc₂.trans hx)
        have hc₂fr : c₂ ∈ frontier C := by
          rw [hC.frontier_eq]
          refine ⟨hc₂C, fun hint => ?_⟩
          have : c₂ ∈ (interior C)ᶜ := by rw [← closure_compl]; exact hc₂
          exact this hint
        refine ⟨c₂, hc₂C, ?_⟩
        rw [he, hEagree hgE c₂ (hfr hc₂fr), hfc₂, hx]

end Pair

/-- A charted torus missing the frontier of a closed set lies in its interior or in its complement. -/
theorem torus_dichotomy {X : Type} [MetricSpace X] {C : Set X} (hC : IsClosed C)
    (φ : OpenPartialHomeomorph Ambient X) (hsrc : solidTorus 1 ⊆ φ.source)
    (hmiss : Disjoint (φ '' solidTorus 1) (frontier C)) :
    φ '' solidTorus 1 ⊆ interior C ∨ φ '' solidTorus 1 ⊆ Cᶜ := by
  have hconn : IsPreconnected (φ '' solidTorus 1) :=
    ((isConnected_solidTorus (r := 1) zero_le_one).image _ (φ.continuousOn.mono hsrc)).isPreconnected
  refine hconn.subset_or_subset isOpen_interior hC.isOpen_compl ?_ ?_
  · exact disjoint_left.2 fun x hx hx' => hx' (interior_subset hx)
  · intro x hx
    by_cases hxC : x ∈ C
    · left
      by_contra hint
      exact disjoint_left.1 hmiss hx (by rw [hC.frontier_eq]; exact ⟨hxC, hint⟩)
    · exact Or.inr hxC

/-- **The level criterion for pairs.** -/
theorem relLevelPair_holds : relLevelPairTarget := by
  intro X Y _ _ _ _ f hf hsurj A C hC hfr hyp
  have hlevT : ∀ {t : ℝ}, |t| ≤ 1 / 2 → levelSet (levelTube (1 / 64)) t ⊆ solidTorus 1 := fun ht =>
    fixedLevelMoveData.levelSet_subset_solidTorus (r := 1 / 64) (by norm_num) ht
  refine nearHomeomorphismRel_pair f hf hsurj hC hfr ?_ ?_
  · -- `C` is saturated
    intro x hx x' hxx'
    by_cases hne : x' = x
    · rw [hne]; exact hx
    have hpos : 0 < dist x' x := dist_pos.2 hne
    obtain ⟨n, φ, s, hs, hsrc, hdisj, hA, hvert, hslab, hfib⟩ := hyp (dist x' x) hpos
    have hnt : (f ⁻¹' {f x}).Nontrivial := ⟨x', hxx', x, rfl, hne⟩
    have key : ∀ m, x ∈ φ m '' solidTorus 1 → x' ∈ φ m '' solidTorus 1 → x' ∈ C := by
      intro m hxT hx'T
      rcases torus_dichotomy hC (φ m) (hsrc m) ((hA m).mono_right hfr) with h | h
      · exact interior_subset (h hx'T)
      · exact absurd hx (h hxT)
    rcases hfib (f x) hnt with ⟨m, t, ht, hsub⟩ | ⟨m, S, hS, hsub, -⟩ | ⟨-, hsm⟩
    · exact key m (image_mono (hlevT ht) (hsub rfl)) (image_mono (hlevT ht) (hsub hxx'))
    · exact key m (image_mono hS (hsub rfl)) (image_mono hS (hsub hxx'))
    · exact absurd (hsm x' hxx' x rfl) (lt_irrefl _)
  · -- the shrinking homeomorphisms preserve `C`
    intro ε hε
    obtain ⟨n, φ, s, hs, hsrc, hdisj, hA, hvert, hslab, hfib⟩ := hyp (ε / 2) (by positivity)
    have hunif : ∀ m, ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ solidTorus 1, ∀ q ∈ solidTorus 1,
        dist p q < δ → dist (φ m p) (φ m q) < ε / 2 := by
      intro m
      have hc : ContinuousOn (φ m) (solidTorus 1) := (φ m).continuousOn.mono (hsrc m)
      obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1
        ((isCompact_solidTorus 1).uniformContinuousOn_of_continuous hc) (ε / 2) (by positivity)
      exact ⟨δ, hδ, hδ'⟩
    choose δ hδpos hδ using hunif
    obtain ⟨d, hd, hdle⟩ := exists_pos_forall_le_fin δ hδpos
    obtain ⟨h, hid, hinv, hlev, hsmall⟩ := exists_levelMove hs hd
    have htr : ∀ m, ∃ H : X ≃ₜ X, (∀ z ∈ (φ m).source, H (φ m z) = φ m (h z)) ∧
        ∀ x, x ∉ φ m '' solidTorus 1 → H x = x :=
      fun m => (φ m).exists_transport' h (isCompact_solidTorus 1) (hsrc m) hid hinv
    choose H hH hHid using htr
    have hHmaps : ∀ m, ∀ x ∈ φ m '' solidTorus 1, H m x ∈ φ m '' solidTorus 1 := by
      rintro m x ⟨p, hp, rfl⟩
      rw [hH m p (hsrc m hp)]
      exact ⟨h p, hinv p hp, rfl⟩
    obtain ⟨G, hG, hGid⟩ := exists_homeomorph_of_pairwise_disjoint_supports
      (fun m => φ m '' solidTorus 1) H hdisj hHmaps hHid
    refine ⟨G, ?_, ?_, ?_, ?_⟩
    · intro x hx
      exact hGid x (fun m hm => Set.disjoint_left.1 (hA m) hm hx)
    · intro x
      by_cases hx : ∃ m, x ∈ φ m '' solidTorus 1
      · obtain ⟨m, hxm⟩ := hx
        have hGx : G x ∈ φ m '' solidTorus 1 := by rw [hG m x hxm]; exact hHmaps m x hxm
        rcases torus_dichotomy hC (φ m) (hsrc m) ((hA m).mono_right hfr) with hT | hT
        · exact ⟨fun _ => interior_subset (hT hxm), fun _ => interior_subset (hT hGx)⟩
        · exact ⟨fun hG' => absurd hG' (hT hGx), fun hx' => absurd hx' (hT hxm)⟩
      · rw [hGid x (fun m hm => hx ⟨m, hm⟩)]
    · intro x x' hxx'
      by_cases hnt : (f ⁻¹' {f x}).Nontrivial
      · have hx : x ∈ f ⁻¹' {f x} := Set.mem_singleton _
        have hx' : x' ∈ f ⁻¹' {f x} := Set.mem_singleton_iff.2 hxx'.symm
        rcases hfib (f x) hnt with ⟨m, t, ht, hsub⟩ | ⟨m, S, hS, hsub, hslabS⟩ | ⟨hmiss, hsm⟩
        · obtain ⟨p, hp, rfl⟩ := hsub hx
          obtain ⟨p', hp', rfl⟩ := hsub hx'
          have hpT : p ∈ solidTorus 1 := hlevT ht hp
          have hpT' : p' ∈ solidTorus 1 := hlevT ht hp'
          rw [hG m _ ⟨p, hpT, rfl⟩, hG m _ ⟨p', hpT', rfl⟩, hH m p (hsrc m hpT), hH m p' (hsrc m hpT')]
          set a : Ambient := h p with ha
          set b : Ambient := h p' with hb
          have haT : ‖a.2‖ ≤ 1 := hinv p hpT
          have hbT : ‖b.2‖ ≤ 1 := hinv p' hpT'
          have h3 : dist (levelProj a) (levelProj b) < d := hsmall t ht p hp p' hp'
          have hlev_ab : |a.2.1 - b.2.1| ≤ 2 * s := by
            have h1 : |a.2.1 - t| ≤ s := by have := hlev p; rwa [hp.2] at this
            have h2 : |b.2.1 - t| ≤ s := by have := hlev p'; rwa [hp'.2] at this
            calc |a.2.1 - b.2.1| ≤ |a.2.1 - t| + |t - b.2.1| := abs_sub_le _ _ _
              _ = |a.2.1 - t| + |b.2.1 - t| := by rw [abs_sub_comm t]
              _ ≤ s + s := add_le_add h1 h2
              _ = 2 * s := by ring
          set q : Ambient := (a.1, (b.2.1, a.2.2)) with hq
          have hqT : q ∈ solidTorus 1 := by
            show ‖(b.2.1, a.2.2)‖ ≤ 1
            rw [Prod.norm_def]
            exact max_le ((norm_fst_le b.2).trans hbT) ((norm_snd_le a.2).trans haT)
          have h₁ : dist (φ m a) (φ m q) < ε / 2 := hvert m a haT q hqT rfl rfl hlev_ab
          have h₂ : dist (φ m q) (φ m b) < ε / 2 := by
            refine hδ m q hqT b hbT ?_
            refine lt_of_le_of_lt ?_ (h3.trans_le (hdle m))
            simp only [hq, levelProj, Prod.dist_eq, dist_self]
            exact max_le_max le_rfl (max_le dist_nonneg le_rfl)
          calc dist (φ m a) (φ m b) ≤ dist (φ m a) (φ m q) + dist (φ m q) (φ m b) := dist_triangle _ _ _
            _ < ε / 2 + ε / 2 := add_lt_add h₁ h₂
            _ = ε := by ring
        · obtain ⟨p, hp, rfl⟩ := hsub hx
          obtain ⟨p', hp', rfl⟩ := hsub hx'
          have hpT : p ∈ solidTorus 1 := hS hp
          have hpT' : p' ∈ solidTorus 1 := hS hp'
          rw [hG m _ ⟨p, hpT, rfl⟩, hG m _ ⟨p', hpT', rfl⟩, hH m p (hsrc m hpT), hH m p' (hsrc m hpT')]
          have := hslabS (h p) (hinv p hpT) (h p') (hinv p' hpT') ⟨p, hp, hlev p⟩ ⟨p', hp', hlev p'⟩
          linarith
        · rw [hGid x (fun m hm => Set.disjoint_left.1 (hmiss m) hx hm),
            hGid x' (fun m hm => Set.disjoint_left.1 (hmiss m) hx' hm)]
          have := hsm x hx x' hx'
          linarith
      · rw [Set.not_nontrivial_iff] at hnt
        have hxx : x = x' := hnt (Set.mem_singleton _) (Set.mem_singleton_iff.2 hxx'.symm)
        subst hxx
        simpa using hε
    · intro x
      by_cases hx : ∃ m, x ∈ φ m '' solidTorus 1
      · obtain ⟨m, p, hp, rfl⟩ := hx
        rw [hG m _ ⟨p, hp, rfl⟩, hH m p (hsrc m hp)]
        have := hslab m p hp (h p) (hinv p hp) (by have := hlev p; rwa [abs_sub_comm] at this)
        linarith
      · have hx' : ∀ m, x ∉ φ m '' solidTorus 1 := fun m hm => hx ⟨m, hm⟩
        rw [hGid x hx']
        simpa using hε


end Poincare4D.RelLevelStages
