import A2GTransition
import A2GSimpleCollar
import OriginalCountableMorseDecomposition

/-!
# Tube widths and smooth shrinking slopes for `OriginalRealization U`

Using `R.data.bottom_proper`, `R.data.top_proper`, `R.function_bounded_below`, and
`generalized_tube_lemma`, produces smooth positive slopes `realizationBottomWidth R : P → ℝ`
and `realizationTopWidth R : U → ℝ` bounded by `1 / 12` such that width-three collar segments
stay inside `R.data.bottom_neighborhood ∩ R.data.neighborhood` and
`R.data.top_neighborhood ∩ R.data.neighborhood`, and `realizationTopWidth R` vanishes at
infinity on `U`.
-/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.A2G
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def bottomSublevel (R : OriginalRealization U) (c : ℝ) : Set P :=
  {p : P | R.bottom_function p ≤ c}

def topSublevel (R : OriginalRealization U) (c : ℝ) : Set U :=
  {u : U | R.top_function u ≤ c}

theorem isCompact_bottomSublevel (R : OriginalRealization U) (c : ℝ) :
    IsCompact (bottomSublevel R c) := by
  have heq : bottomSublevel R c = R.bottom_function ⁻¹' Set.Icc (-3) c := by
    ext p; constructor
    · intro hp
      have hlow : -3 < R.bottom_function p :=
        R.bottom_baseline p ▸ R.function_bounded_below (bottom (U : Set P) p)
      exact ⟨hlow.le, hp⟩
    · intro hp; exact hp.2
  rw [heq]
  exact R.data.bottom_proper.isCompact_preimage isCompact_Icc

theorem isCompact_topSublevel (R : OriginalRealization U) (c : ℝ) :
    IsCompact (topSublevel R c) := by
  have heq : topSublevel R c = R.top_function ⁻¹' Set.Icc (-3) c := by
    ext u; constructor
    · intro hu
      have hlow : -3 < R.top_function u :=
        R.top_baseline u ▸ R.function_bounded_below (top (U : Set P) u)
      exact ⟨hlow.le, hu⟩
    · intro hu; exact hu.2
  rw [heq]
  exact R.data.top_proper.isCompact_preimage isCompact_Icc

theorem exists_bottom_tube (R : OriginalRealization U) (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 12 ∧
      ∀ z : W U, z.val.1 ∈ bottomSublevel R (n : ℝ) → (z.val.2 : ℝ) ≤ 3 * ε →
        z ∈ R.data.bottom_neighborhood ∩ R.data.neighborhood := by
  let O_bot : Set (W U) := R.data.bottom_neighborhood ∩ R.data.neighborhood
  have hO_bot : IsOpen O_bot := R.data.bottom_open.inter R.data.neighborhood_open
  let N_bot : Set (P × unitInterval) := (Subtype.val : W U → P × unitInterval) '' O_bot
  have hN_bot : IsOpen N_bot :=
    (isOpen_capped U.isOpen).isOpenEmbedding_subtypeVal.isOpenMap _ hO_bot
  have hsub : bottomSublevel R (n : ℝ) ×ˢ ({(0 : unitInterval)} : Set unitInterval) ⊆ N_bot := by
    rintro ⟨p, t⟩ ⟨-, ht⟩
    have ht0 : t = 0 := ht; subst ht0
    refine ⟨bottom (U : Set P) p, ⟨R.data.bottom_in (mem_range_self p), ?_⟩, rfl⟩
    apply R.data.boundary_in
    rw [CappedBoundary.boundary_eq_ends (E := Euclidean4) U]
    exact Or.inl (mem_range_self p)
  obtain ⟨u, v, _, hv_open, hsu, htv, huv⟩ :=
    generalized_tube_lemma (isCompact_bottomSublevel R (n : ℝ)) isCompact_singleton hN_bot hsub
  have hv0 : (0 : unitInterval) ∈ v := htv rfl
  have hpre : Set.projIcc (0 : ℝ) 1 zero_le_one ⁻¹' v ∈ nhds (0 : ℝ) := by
    refine continuous_projIcc.continuousAt.preimage_mem_nhds ?_
    have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one (0 : ℝ) = (0 : unitInterval) :=
      Subtype.ext (by change max (0 : ℝ) (min (1 : ℝ) 0) = 0; norm_num)
    rw [h0]; exact hv_open.mem_nhds hv0
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hpre
  let ε : ℝ := min (r / 4) (1 / 12)
  have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε_le : ε ≤ 1 / 12 := min_le_right _ _
  refine ⟨ε, hε_pos, hε_le, fun z hp ht => ?_⟩
  have ht_ball : (z.val.2 : ℝ) ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg z.val.2.property.1]
    have h1 : ε ≤ r / 4 := min_le_left _ _
    linarith
  have htv_mem : z.val.2 ∈ v := by
    have h1 := hr ht_ball
    have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one (z.val.2 : ℝ) = z.val.2 :=
      Set.projIcc_of_mem zero_le_one z.val.2.property
    simpa [hproj] using h1
  obtain ⟨w, hw, hweq⟩ := huv (Set.mk_mem_prod (hsu hp) htv_mem)
  have hweq' : z = w := Subtype.ext hweq.symm
  rw [hweq']; exact hw

theorem exists_top_tube (R : OriginalRealization U) (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 12 ∧
      ∀ (u : U) (z : W U), u ∈ topSublevel R (n : ℝ) → z.val.1 = u.val →
        1 - 3 * ε ≤ (z.val.2 : ℝ) →
        z ∈ R.data.top_neighborhood ∩ R.data.neighborhood := by
  let O_top : Set (W U) := R.data.top_neighborhood ∩ R.data.neighborhood
  have hO_top : IsOpen O_top := R.data.top_open.inter R.data.neighborhood_open
  let topEmbed : U × unitInterval → W U := fun q => ⟨(q.1.val, q.2), Or.inr q.1.property⟩
  have htopEmbed : Continuous topEmbed :=
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _
  let M_top : Set (U × unitInterval) := topEmbed ⁻¹' O_top
  have hM_top : IsOpen M_top := hO_top.preimage htopEmbed
  have hsub : topSublevel R (n : ℝ) ×ˢ ({(1 : unitInterval)} : Set unitInterval) ⊆ M_top := by
    rintro ⟨u, t⟩ ⟨-, ht⟩
    have ht1 : t = 1 := ht; subst ht1
    refine ⟨R.data.top_in (mem_range_self u), ?_⟩
    apply R.data.boundary_in
    rw [CappedBoundary.boundary_eq_ends (E := Euclidean4) U]
    exact Or.inr (mem_range_self u)
  obtain ⟨uSet, vSet, _, hv_open, hsu, htv, huv⟩ :=
    generalized_tube_lemma (isCompact_topSublevel R (n : ℝ)) isCompact_singleton hM_top hsub
  have hv1 : (1 : unitInterval) ∈ vSet := htv rfl
  let γ : ℝ → unitInterval := fun s => Set.projIcc (0 : ℝ) 1 zero_le_one (1 - s)
  have hγ_cont : Continuous γ := continuous_projIcc.comp (continuous_const.sub continuous_id)
  have hpre : γ ⁻¹' vSet ∈ nhds (0 : ℝ) := by
    refine hγ_cont.continuousAt.preimage_mem_nhds ?_
    have h0 : γ 0 = (1 : unitInterval) :=
      Subtype.ext (by change max (0 : ℝ) (min (1 : ℝ) (1 - 0)) = 1; norm_num)
    rw [h0]; exact hv_open.mem_nhds hv1
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hpre
  let ε : ℝ := min (r / 4) (1 / 12)
  have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε_le : ε ≤ 1 / 12 := min_le_right _ _
  refine ⟨ε, hε_pos, hε_le, fun u z hu hzu ht => ?_⟩
  let s : ℝ := 1 - (z.val.2 : ℝ)
  have hs0 : 0 ≤ s := by dsimp [s]; linarith [z.val.2.property.2]
  have hs_ball : s ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs0]
    have h1 : ε ≤ r / 4 := min_le_left _ _
    dsimp [s]; linarith
  have htv_mem : z.val.2 ∈ vSet := by
    have h1 := hr hs_ball
    have hproj : γ s = z.val.2 := by
      have hs1 : 1 - s = (z.val.2 : ℝ) := by dsimp [s]; ring
      change Set.projIcc (0 : ℝ) 1 zero_le_one (1 - s) = z.val.2
      rw [hs1]
      exact Set.projIcc_of_mem zero_le_one z.val.2.property
    simpa [hproj] using h1
  have hmem : topEmbed (u, z.val.2) ∈ O_top := huv (Set.mk_mem_prod (hsu hu) htv_mem)
  have hzeq : z = topEmbed (u, z.val.2) := Subtype.ext (Prod.ext hzu rfl)
  rw [hzeq]; exact hmem

def bottomTubeEps (R : OriginalRealization U) (n : ℕ) : ℝ :=
  (exists_bottom_tube R n).choose

def topTubeEps (R : OriginalRealization U) (n : ℕ) : ℝ :=
  (exists_top_tube R n).choose

theorem bottomTubeEps_pos (R : OriginalRealization U) (n : ℕ) :
    0 < bottomTubeEps R n := (exists_bottom_tube R n).choose_spec.1

theorem topTubeEps_pos (R : OriginalRealization U) (n : ℕ) :
    0 < topTubeEps R n := (exists_top_tube R n).choose_spec.1

theorem bottomTubeEps_le (R : OriginalRealization U) (n : ℕ) :
    bottomTubeEps R n ≤ 1 / 12 := (exists_bottom_tube R n).choose_spec.2.1

theorem topTubeEps_le (R : OriginalRealization U) (n : ℕ) :
    topTubeEps R n ≤ 1 / 12 := (exists_top_tube R n).choose_spec.2.1

/-- Smooth positive bottom-collar slope adapted to `R.bottom_function` and `bottom_neighborhood`. -/
def realizationBottomWidth (R : OriginalRealization U) (p : P) : ℝ :=
  shrinkFn (bottomTubeEps R) (R.bottom_function p)

/-- Smooth positive top-collar slope adapted to `R.top_function` and `top_neighborhood`. -/
def realizationTopWidth (R : OriginalRealization U) (u : U) : ℝ :=
  shrinkFn (topTubeEps R) (R.top_function u)

theorem contMDiff_realizationBottomWidth (R : OriginalRealization U) :
    ContMDiff 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) ∞ (realizationBottomWidth R) :=
  (contDiff_shrinkFn (bottomTubeEps R)).contMDiff.comp R.data.bottom_smooth

theorem contMDiff_realizationTopWidth (R : OriginalRealization U) :
    ContMDiff 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) ∞ (realizationTopWidth R) :=
  (contDiff_shrinkFn (topTubeEps R)).contMDiff.comp R.data.top_smooth

theorem realizationBottomWidth_bounds (R : OriginalRealization U) (p : P) :
    0 < realizationBottomWidth R p ∧ 3 * realizationBottomWidth R p < 1 / 2 := by
  refine ⟨shrinkFn_pos (bottomTubeEps_pos R) _, ?_⟩
  have hle : realizationBottomWidth R p ≤ bottomTubeEps R 0 :=
    shrinkFn_le_zero (bottomTubeEps_pos R) _
  linarith [bottomTubeEps_le R 0]

theorem realizationTopWidth_bounds (R : OriginalRealization U) (u : U) :
    0 < realizationTopWidth R u ∧ 3 * realizationTopWidth R u < 1 / 2 := by
  refine ⟨shrinkFn_pos (topTubeEps_pos R) _, ?_⟩
  have hle : realizationTopWidth R u ≤ topTubeEps R 0 :=
    shrinkFn_le_zero (topTubeEps_pos R) _
  linarith [topTubeEps_le R 0]

theorem realizationBottomWidth_bounds2 (R : OriginalRealization U) (p : P) :
    0 < realizationBottomWidth R p ∧ 2 * realizationBottomWidth R p < 1 / 2 :=
  ⟨(realizationBottomWidth_bounds R p).1, by linarith [(realizationBottomWidth_bounds R p).2]⟩

theorem realizationTopWidth_bounds2 (R : OriginalRealization U) (u : U) :
    0 < realizationTopWidth R u ∧ 2 * realizationTopWidth R u < 1 / 2 :=
  ⟨(realizationTopWidth_bounds R u).1, by linarith [(realizationTopWidth_bounds R u).2]⟩

theorem realizationTopWidth_vanish (R : OriginalRealization U) :
    ∀ η > 0, ∃ K : Set U, IsCompact K ∧ ∀ u, u ∉ K → realizationTopWidth R u < η := by
  intro η hη
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (tendsto_shrinkFn_atTop (topTubeEps_pos R)) η hη
  refine ⟨topSublevel R M, isCompact_topSublevel R M, fun u hu => ?_⟩
  have hge : M ≤ R.top_function u := le_of_lt (lt_of_not_ge hu)
  have hdist := hM (R.top_function u) hge
  rw [Real.dist_eq, sub_zero] at hdist
  change |realizationTopWidth R u| < η at hdist
  rwa [abs_of_pos (realizationTopWidth_bounds R u).1] at hdist

end Poincare4D.A2G
