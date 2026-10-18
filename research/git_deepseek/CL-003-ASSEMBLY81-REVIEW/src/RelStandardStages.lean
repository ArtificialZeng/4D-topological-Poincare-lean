import StandardStages
import RelUnclasp

/-!
# Relative standard Whitehead stages: Lemma 8.1's shrinking for standard inclusions

Freedman 1982, Lemma 8.1 (p. 427) and Diagram 8.2 (p. 428): the shrinking homeomorphisms of Addendum D "can be chosen
to be the identity on `d` and near boundary `d`" — an unclasping away from `d` followed by an isotopy fixed near `d`;
this gives `α_{1/3}` ABH *rel* `d` (Addendum to Theorem 7.1), the input of Step 2 (flatness of `α₁(d_i)`).

Design-facing form, parallel to `shrinksInside_of_standardWhiteheadStages` (`StandardStages`): every stage `T k`
contains finitely many pairwise disjoint charted copies `φ k m '' solidTorus 2` of the model torus; inside each, the
fixed set `A` is the charted transverse plane `dPlane` (or absent), and the components of `T (k+1)` are charted
standard tubes `whiteheadTube (r k)` with radii `r k → 0`. If the charts are equicontinuous at the base point `z₀`,
then `ShrinksInside T A`: the move at stage `k` is the transported relative unclasping `exists_unclasp_rel`
(`RelUnclasp`), which fixes the plane pointwise and collapses the tube to a small ball around `z₀`; the stage is
chosen late enough that its tube radius is below the radius the move can handle, and the chart images of the small
model ball are small in `X`.

What the §6 design must supply is the chart data with the plane; the equicontinuity holds, for instance, when the
charts at all stages are restrictions of finitely many maps composed with contractions.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking

open Set Metric Topology Function Filter Whitehead

theorem Whitehead.whiteheadTube_mono {r r' : ℝ} (h : r ≤ r') : whiteheadTube r ⊆ whiteheadTube r' := by
  intro p hp
  obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 hp
  exact mem_iUnion₂.2 ⟨x, hx, closedBall_subset_closedBall h hpx⟩

/-- **Relative standard Whitehead stages shrink (Lemma 8.1 for standard inclusions).** -/
theorem shrinksInside_rel_of_standardWhiteheadStages {X : Type*} [MetricSpace X] {T : ℕ → Set X} {A : Set X}
    (hnest : ∀ k, T (k + 1) ⊆ T k) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    {n : ℕ → ℕ} (φ : ∀ k, Fin (n k) → OpenPartialHomeomorph Ambient X)
    (hsrc : ∀ k m, solidTorus 2 ⊆ (φ k m).source)
    (hsub : ∀ k m, φ k m '' solidTorus 2 ⊆ T k)
    (hdisj : ∀ k, Pairwise fun m m' => Disjoint (φ k m '' solidTorus 2) (φ k m' '' solidTorus 2))
    (hA : ∀ k m, A ∩ φ k m '' solidTorus 2 ⊆ φ k m '' (dPlane ∩ solidTorus 2))
    (hcomp : ∀ k, ∀ x ∈ T (k + 1), ∃ m, connectedComponentIn (T (k + 1)) x ⊆ φ k m '' whiteheadTube (r k))
    (hequi : ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 < s ∧ ∀ k m, φ k m '' ball z₀ s ⊆ ball (φ k m z₀) ε) :
    ShrinksInside T A := by
  intro i ε hε
  obtain ⟨s, hs, hsε⟩ := hequi (ε / 2) (by positivity)
  obtain ⟨g, r₀, hr₀, hgd, hgT, hgtor, hgball⟩ := exists_unclasp_rel hs
  -- a late stage whose tube radius is below `min r₀ (1/2)`
  set ρ := min r₀ (1 / 2) with hρ
  have hρpos : 0 < ρ := lt_min hr₀ (by norm_num)
  obtain ⟨k, hki, hk⟩ : ∃ k, i ≤ k ∧ r k ≤ ρ := by
    obtain ⟨k, hk1, hk2⟩ := ((hr.eventually (gt_mem_nhds hρpos)).and (eventually_ge_atTop i)).exists
    exact ⟨k, hk2, hk1.le⟩
  have hTk : T k ⊆ T i := antitone_nat_of_succ_le hnest hki
  have h12 : solidTorus 1 ⊆ solidTorus 2 := solidTorus_mono (by norm_num)
  -- the transported moves
  have hmove : ∀ m, ∃ H : X ≃ₜ X, (∀ z ∈ (φ k m).source, H (φ k m z) = φ k m (g z)) ∧
      ∀ x, x ∉ φ k m '' solidTorus 2 → H x = x := fun m =>
    (φ k m).exists_transport' g (isCompact_solidTorus _) (hsrc k m) (fun z hz => hgT z hz)
      (fun z hz => hgtor 2 le_rfl z hz)
  choose H hH using hmove
  have hmaps : ∀ m, ∀ x ∈ φ k m '' solidTorus 2, H m x ∈ φ k m '' solidTorus 2 := by
    rintro m x ⟨z, hz, rfl⟩
    rw [(hH m).1 z (hsrc k m hz)]
    exact ⟨_, hgtor 2 le_rfl z hz, rfl⟩
  obtain ⟨G, hG₁, hG₂⟩ := exists_homeomorph_of_pairwise_disjoint_supports (fun m => φ k m '' solidTorus 2) H
    (hdisj k) hmaps (fun m x hx => (hH m).2 x hx)
  refine ⟨k + 1, G, ?_, ?_, ?_, ?_⟩
  · -- `A` is fixed: inside a charted torus it is the charted plane, which the model move fixes
    intro x hx
    by_cases htor : ∃ m, x ∈ φ k m '' solidTorus 2
    · obtain ⟨m, hm⟩ := htor
      obtain ⟨z, ⟨hzd, hz2⟩, rfl⟩ := hA k m ⟨hx, hm⟩
      rw [hG₁ m _ hm, (hH m).1 z (hsrc k m hz2), hgd z hzd]
    · push Not at htor
      exact hG₂ x htor
  · intro x hx
    exact hG₂ x fun m hm => hx (hTk (hsub k m hm))
  · intro x hx
    by_cases htor : ∃ m, x ∈ φ k m '' solidTorus 2
    · obtain ⟨m, hm⟩ := htor
      rw [hG₁ m x hm]
      have hconn : IsConnected (φ k m '' solidTorus 2) :=
        (isConnected_solidTorus (by norm_num)).image _ ((φ k m).continuousOn.mono (hsrc k m))
      exact hconn.isPreconnected.subset_connectedComponentIn hm ((hsub k m).trans hTk) (hmaps m x hm)
    · push Not at htor
      rw [hG₂ x htor]
      exact mem_connectedComponentIn hx
  · intro x hx x' hx'
    obtain ⟨m, hm⟩ := hcomp k x hx
    -- both points lie in the charted tube; their images lie in the charted small ball
    have key : ∀ y ∈ connectedComponentIn (T (k + 1)) x, dist (G y) (φ k m z₀) < ε / 2 := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := hm hy
      have hzρ : z ∈ whiteheadTube ρ := whiteheadTube_mono hk hz
      have hz1 : z ∈ solidTorus 1 := whiteheadTube_subset_solidTorus (min_le_right _ _) hzρ
      have hz2 : z ∈ solidTorus 2 := h12 hz1
      rw [hG₁ m _ ⟨z, hz2, rfl⟩, (hH m).1 z (hsrc k m hz2)]
      have hgz : g z ∈ ball z₀ s := hgball z (whiteheadTube_mono (min_le_left _ _) hzρ)
      exact hsε k m ⟨g z, hgz, rfl⟩
    calc dist (G x) (G x') ≤ dist (G x) (φ k m z₀) + dist (G x') (φ k m z₀) := dist_triangle_right _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (key x (mem_connectedComponentIn hx)) (key x' hx')
      _ = ε := by ring

end Poincare4D.BingShrinking

end
