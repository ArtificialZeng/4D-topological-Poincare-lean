import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16GlobalProp16Unconditional4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A two-independent-normal-offset stability theorem for immersed
discs, using the compiled local transverse stability lemma. This
is needed for symmetric contractions: opposite oriented parallel
copies have literally the same double-point labels and signed
crossings, including the mutual positive/negative copies. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff
private lemma equiv_of_local_unique_boxes {X : Type*} {S S' : Set X} {sgn sgn' : X → ℤ}
    (U : S → Set X) (hU_pw : Pairwise fun a b => Disjoint (U a) (U b))
    (hcov : S' ⊆ ⋃ a : S, U a)
    (huniq : ∀ a : S, ∃ y, y ∈ U a ∧ y ∈ S' ∧ sgn' y = sgn a.1 ∧ ∀ z ∈ U a, z ∈ S' → z = y) :
    ∃ e : S ≃ S', ∀ a : S, sgn' (e a).1 = sgn a.1 := by
  classical
  choose f hfU hfS' hfsgn hfuniq using huniq
  have hinv_ex : ∀ y : S', ∃ a : S, y.1 ∈ U a := fun y => mem_iUnion.mp (hcov y.2)
  choose g hgU using hinv_ex
  let e : S ≃ S' :=
    { toFun := fun a => ⟨f a, hfS' a⟩
      invFun := g
      left_inv := fun a => by
        by_contra hne
        have hdisj := hU_pw hne
        exact Set.disjoint_left.mp hdisj (hgU ⟨f a, hfS' a⟩) (hfU a)
      right_inv := fun y => Subtype.ext (hfuniq (g y) y.1 (hgU y) y.2).symm }
  exact ⟨e, fun a => hfsgn a⟩


private lemma compact_compl_disjoint_of_c0_small
    {A B M : Type*} [TopologicalSpace A] [TopologicalSpace B] [MetricSpace M]
    {F₁ : A × Euc 2 → M} {F₂ : B × Euc 2 → M}
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂)
    {K_rest : Set (A × B)} (hK : IsCompact K_rest)
    (hne : ∀ p ∈ K_rest, F₁ (p.1, 0) ≠ F₂ (p.2, 0)) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ p ∈ K_rest, ∀ v₁ v₂ : Euc 2, ‖v₁‖ < ε → ‖v₂‖ < ε → F₁ (p.1, v₁) ≠ F₂ (p.2, v₂) := by
  classical
  by_cases hneK : K_rest.Nonempty
  · let d₀ : A × B → ℝ := fun p => dist (F₁ (p.1, 0)) (F₂ (p.2, 0))
    have hd₀_cont : Continuous d₀ :=
      (hF₁.comp (continuous_fst.prodMk continuous_const)).dist
        (hF₂.comp (continuous_snd.prodMk continuous_const))
    obtain ⟨p₀, hp₀K, hp₀_min⟩ := hK.exists_isMinOn hneK hd₀_cont.continuousOn
    let m : ℝ := d₀ p₀
    have hm_pos : 0 < m := dist_pos.mpr (hne p₀ hp₀K)
    -- By compactness of `K_rest`, choose `ε > 0` such that `dist (F₁ (p.1, v₁)) (F₁ (p.1, 0)) < m / 3`
    -- and `dist (F₂ (p.2, v₂)) (F₂ (p.2, 0)) < m / 3` on `K_rest × ball 0 ε`!
    have htube : ∀ p ∈ K_rest, ∃ U : Set (A × B), IsOpen U ∧ p ∈ U ∧ ∃ r : ℝ, 0 < r ∧
        ∀ q ∈ U, ∀ v₁ v₂ : Euc 2, ‖v₁‖ < r → ‖v₂‖ < r →
          dist (F₁ (q.1, v₁)) (F₁ (q.1, 0)) < m / 3 ∧ dist (F₂ (q.2, v₂)) (F₂ (q.2, 0)) < m / 3 := by
      intro p _
      have h1 : ContinuousAt (fun z : (A × B) × Euc 2 => dist (F₁ (z.1.1, z.2)) (F₁ (z.1.1, 0))) (p, 0) :=
        ((hF₁.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).dist
          (hF₁.comp ((continuous_fst.comp continuous_fst).prodMk continuous_const))).continuousAt
      have h2 : ContinuousAt (fun z : (A × B) × Euc 2 => dist (F₂ (z.1.2, z.2)) (F₂ (z.1.2, 0))) (p, 0) :=
        ((hF₂.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).dist
          (hF₂.comp ((continuous_snd.comp continuous_fst).prodMk continuous_const))).continuousAt
      have hv1 : {z : (A × B) × Euc 2 | dist (F₁ (z.1.1, z.2)) (F₁ (z.1.1, 0)) < m / 3} ∈ 𝓝 (p, (0 : Euc 2)) :=
        h1.preimage_mem_nhds (Iio_mem_nhds (by simp [hm_pos]))
      have hv2 : {z : (A × B) × Euc 2 | dist (F₂ (z.1.2, z.2)) (F₂ (z.1.2, 0)) < m / 3} ∈ 𝓝 (p, (0 : Euc 2)) :=
        h2.preimage_mem_nhds (Iio_mem_nhds (by simp [hm_pos]))
      rw [nhds_prod_eq] at hv1 hv2
      obtain ⟨U₁, hU₁, V₁, hV₁, hsub₁⟩ := Filter.mem_prod_iff.mp hv1
      obtain ⟨U₂, hU₂, V₂, hV₂, hsub₂⟩ := Filter.mem_prod_iff.mp hv2
      obtain ⟨W, hW_sub, hW_open, hpW⟩ := _root_.mem_nhds_iff.mp (Filter.inter_mem hU₁ hU₂)
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hV₁ hV₂)
      refine ⟨W, hW_open, hpW, r, hr_pos, fun q hqW v₁ v₂ hv₁ hv₂ => ⟨?_, ?_⟩⟩
      · exact hsub₁ (Set.mk_mem_prod (hW_sub hqW).1 (hr_sub (mem_ball_zero_iff.mpr hv₁)).1)
      · exact hsub₂ (Set.mk_mem_prod (hW_sub hqW).2 (hr_sub (mem_ball_zero_iff.mpr hv₂)).2)
    choose U hU_open hpU r hr_pos hr_spec using fun p : K_rest => htube p.1 p.2
    obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover (fun p : K_rest => U p) hU_open
      (fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, hpU ⟨p, hp⟩⟩)
    have ht_ne : t.Nonempty := by
      rcases mem_iUnion₂.mp (ht_cov hp₀K) with ⟨p, hpt, _⟩; exact ⟨p, hpt⟩
    let ε := t.inf' ht_ne r
    have hε_pos : 0 < ε := (Finset.lt_inf'_iff ht_ne).mpr fun p _ => hr_pos p
    refine ⟨ε, hε_pos, fun q hqK v₁ v₂ hv₁ hv₂ hEq => ?_⟩
    rcases mem_iUnion₂.mp (ht_cov hqK) with ⟨p, hpt, hqU⟩
    have hε_le : ε ≤ r p := Finset.inf'_le _ hpt
    obtain ⟨hd1, hd2⟩ := hr_spec p q hqU v₁ v₂ (lt_of_lt_of_le hv₁ hε_le) (lt_of_lt_of_le hv₂ hε_le)
    have hmin : m ≤ d₀ q := hp₀_min hqK
    have htri : dist (F₁ (q.1, 0)) (F₂ (q.2, 0)) ≤
        dist (F₁ (q.1, v₁)) (F₁ (q.1, 0)) + dist (F₂ (q.2, v₂)) (F₂ (q.2, 0)) := by
      calc dist (F₁ (q.1, 0)) (F₂ (q.2, 0))
          ≤ dist (F₁ (q.1, 0)) (F₁ (q.1, v₁)) + dist (F₁ (q.1, v₁)) (F₂ (q.2, 0)) :=
            dist_triangle _ _ _
        _ = dist (F₁ (q.1, v₁)) (F₁ (q.1, 0)) + dist (F₂ (q.2, v₂)) (F₂ (q.2, 0)) := by
            rw [dist_comm (F₁ (q.1, 0)) _, hEq]
    linarith [hmin]
  · refine ⟨1, zero_lt_one, fun p hp => False.elim (hneK ⟨p, hp⟩)⟩


private lemma exists_pairwise_disjoint_ball_radii {X : Type*} [MetricSpace X]
    {S : Set X} (hS_fin : S.Finite) (r₀ : S → ℝ) (hr₀ : ∀ a : S, 0 < r₀ a) :
    ∃ r : S → ℝ, (∀ a, 0 < r a) ∧ (∀ a, r a ≤ r₀ a) ∧
      Pairwise (fun a b : S => Disjoint (Metric.ball a.1 (r a)) (Metric.ball b.1 (r b))) := by
  classical
  have : Fintype S := hS_fin.fintype
  let r : S → ℝ := fun a =>
    let others : Finset S := Finset.univ.filter fun b => b ≠ a
    if h : others.Nonempty then
      min (r₀ a) ((others.inf' h fun b => dist a.1 b.1) / 3)
    else r₀ a
  have hr_pos : ∀ a : S, 0 < r a := fun a => by
    dsimp only [r]
    split_ifs with h
    · refine lt_min (hr₀ a) (div_pos ((Finset.lt_inf'_iff h).mpr fun b hb => ?_) (by norm_num))
      exact dist_pos.mpr fun heq => (Finset.mem_filter.mp hb).2 (Subtype.ext heq.symm)
    · exact hr₀ a
  have hr_le : ∀ a : S, r a ≤ r₀ a := fun a => by
    dsimp only [r]; split_ifs; exact min_le_left _ _; exact le_rfl
  have hr_pw : Pairwise (fun a b : S => Disjoint (Metric.ball a.1 (r a)) (Metric.ball b.1 (r b))) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro z hza hzb
    have ha_mem : b ∈ Finset.univ.filter fun c : S => c ≠ a :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab.symm⟩
    have hb_mem : a ∈ Finset.univ.filter fun c : S => c ≠ b :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩
    have hra : r a ≤ dist a.1 b.1 / 3 := by
      dsimp only [r]
      rw [dite_eq_left ⟨b, ha_mem⟩]
      exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (Finset.inf'_le _ ha_mem) (by norm_num))
    have hrb : r b ≤ dist b.1 a.1 / 3 := by
      dsimp only [r]
      rw [dite_eq_left ⟨a, hb_mem⟩]
      exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (Finset.inf'_le _ hb_mem) (by norm_num))
    have hda : dist z a.1 < r a := Metric.mem_ball.mp hza
    have hdb : dist z b.1 < r b := Metric.mem_ball.mp hzb
    have htri := dist_triangle a.1 z b.1
    rw [dist_comm a.1 z] at htri
    rw [dist_comm b.1 a.1] at hrb
    have hpos : 0 < dist a.1 b.1 := dist_pos.mpr fun h => hab (Subtype.ext h)
    linarith
  exact ⟨r, hr_pos, hr_le, hr_pw⟩


private lemma finset_fold_min_spec {ι : Type*} [Fintype ι] (ε₀ : ℝ) (f : ι → ℝ)
    (hε₀ : 0 < ε₀) (hf : ∀ i, 0 < f i) :
    let ε := Finset.univ.fold min ε₀ f
    0 < ε ∧ ε ≤ ε₀ ∧ ∀ i, ε ≤ f i := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · have h : ∀ s : Finset ι, 0 < s.fold min ε₀ f := fun s => by
      induction s using Finset.induction with
      | empty => simpa using hε₀
      | insert a s _ ih => rw [Finset.fold_insert_idem]; exact lt_min (hf a) ih
    exact h Finset.univ
  · have h : ∀ s : Finset ι, s.fold min ε₀ f ≤ ε₀ := fun s => by
      induction s using Finset.induction with
      | empty => simp
      | insert a s _ ih => rw [Finset.fold_insert_idem]; exact (min_le_right _ _).trans ih
    exact h Finset.univ
  · intro i
    have h : ∀ s : Finset ι, i ∈ s → s.fold min ε₀ f ≤ f i := fun s => by
      induction s using Finset.induction with
      | empty => intro hi; exact False.elim (Finset.notMem_empty _ hi)
      | insert a s _ ih =>
        intro hi; rw [Finset.fold_insert_idem]
        rcases Finset.mem_insert.mp hi with rfl | hs
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih hs)
    exact h Finset.univ (Finset.mem_univ i)


lemma disc_framing_uniform_local_inj_v3
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b) :
    ∃ (δ_inj ε_inj : ℝ), 0 < δ_inj ∧ 0 < ε_inj ∧ ε_inj ≤ 1 / 4 ∧
      ∀ (y₁ y₂ : ClosedD2) (v₁ v₂ : Euc 2),
        ‖(y₁ : Euc 2) - (y₂ : Euc 2)‖ < δ_inj → ‖v₁‖ < ε_inj → ‖v₂‖ < ε_inj →
        (y₁ ≠ y₂ ∨ v₁ ≠ v₂) → D.extMap (euc2ProdToEuc4 (y₁.1, v₁)) ≠ D.extMap (euc2ProdToEuc4 (y₂.1, v₂)) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let zeroD2 : ClosedD2 := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hloc : ∀ y : ClosedD2, ∃ ρ > 0, ρ ≤ 1 / 4 ∧
      ∀ (p₁ p₂ : ClosedD2 × ClosedD2),
        dist p₁.1 y < ρ → dist p₁.2 zeroD2 < ρ →
        dist p₂.1 y < ρ → dist p₂.2 zeroD2 < ρ →
        D.framing p₁ = D.framing p₂ → p₁ = p₂ := by
    intro y
    obtain ⟨U, hU_nhds, hU_inj⟩ := D.locally_injective (y, zeroD2)
    obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
    refine ⟨min ρ₀ (1 / 4), lt_min hρ₀_pos (by norm_num), min_le_right _ _, fun p₁ p₂ h1a h1b h2a h2b hEq => ?_⟩
    have hp₁ : p₁ ∈ U := hρ₀_sub (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_lt_of_le h1a (min_le_left _ _), lt_of_lt_of_le h1b (min_le_left _ _)⟩)
    have hp₂ : p₂ ∈ U := hρ₀_sub (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_lt_of_le h2a (min_le_left _ _), lt_of_lt_of_le h2b (min_le_left _ _)⟩)
    exact hU_inj hp₁ hp₂ hEq
  choose ρ hρ_pos hρ_le hρ_inj using hloc
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover (fun y : ClosedD2 => Metric.ball y (ρ y / 2))
    (fun _ => Metric.isOpen_ball) (fun y _ => Set.mem_iUnion.mpr ⟨y, Metric.mem_ball_self (half_pos (hρ_pos y))⟩)
  have ht_ne : t.Nonempty := by
    rcases Set.mem_iUnion₂.mp (ht_cov (Set.mem_univ zeroD2)) with ⟨y₀, hy₀t, _⟩
    exact ⟨y₀, hy₀t⟩
  let S_rad : Finset ℝ := t.image (fun y => ρ y / 2)
  have hS_ne : S_rad.Nonempty := ht_ne.image _
  obtain ⟨r₀, hr₀_pos, hr₀_le_q, hr₀_le_t⟩ :
      ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧ ∀ y ∈ t, r₀ ≤ ρ y / 2 := by
    refine ⟨min (1 / 4) (S_rad.min' hS_ne), lt_min (by norm_num) ?_, min_le_left _ _, fun y hy => ?_⟩
    · rw [Finset.lt_min'_iff]
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
      exact half_pos (hρ_pos y)
    · exact (min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hy))
  refine ⟨r₀, r₀, hr₀_pos, hr₀_pos, hr₀_le_q, fun y₁ y₂ v₁ v₂ hd hv₁ hv₂ hne hEq => ?_⟩
  rcases Set.mem_iUnion₂.mp (ht_cov (Set.mem_univ y₁)) with ⟨y₀, hy₀t, hy₁_b⟩
  have hle : r₀ ≤ ρ y₀ / 2 := hr₀_le_t y₀ hy₀t
  have hy₁_d : dist y₁ y₀ < ρ y₀ := lt_of_lt_of_le (Metric.mem_ball.mp hy₁_b) (half_le_self (hρ_pos y₀).le)
  have hy₂_d : dist y₂ y₀ < ρ y₀ := by
    calc dist y₂ y₀ ≤ dist y₂ y₁ + dist y₁ y₀ := dist_triangle _ _ _
      _ = ‖(y₁ : Euc 2) - (y₂ : Euc 2)‖ + dist y₁ y₀ := by
          rw [dist_comm y₂ y₁, Subtype.dist_eq, dist_eq_norm]
      _ < r₀ + ρ y₀ / 2 := add_lt_add hd (Metric.mem_ball.mp hy₁_b)
      _ ≤ ρ y₀ / 2 + ρ y₀ / 2 := add_le_add hle le_rfl
      _ = ρ y₀ := add_halves (ρ y₀)
  let w₁ : ClosedD2 := ⟨v₁, mem_closedBall_zero_iff.mpr ((hv₁.le.trans hr₀_le_q).trans (by norm_num))⟩
  let w₂ : ClosedD2 := ⟨v₂, mem_closedBall_zero_iff.mpr ((hv₂.le.trans hr₀_le_q).trans (by norm_num))⟩
  have hw₁_d : dist w₁ zeroD2 < ρ y₀ := by
    rw [Subtype.dist_eq, dist_zero_right]
    exact hv₁.trans_le (hle.trans (half_le_self (hρ_pos y₀).le))
  have hw₂_d : dist w₂ zeroD2 < ρ y₀ := by
    rw [Subtype.dist_eq, dist_zero_right]
    exact hv₂.trans_le (hle.trans (half_le_self (hρ_pos y₀).le))
  have hfr_eq : D.framing (y₁, w₁) = D.framing (y₂, w₂) := by
    rw [← D.extMap_eq (y₁,w₁), ← D.extMap_eq (y₂,w₂)]; exact hEq
  have hpair := hρ_inj y₀ (y₁, w₁) (y₂, w₂) hy₁_d hw₁_d hy₂_d hw₂_d hfr_eq
  rcases hne with hyne | hvne
  · exact hyne (Prod.mk.inj hpair).1
  · exact hvne (congrArg Subtype.val (Prod.mk.inj hpair).2)


def discOffsetCore4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    (v u : Euc2) : M := D.extMap (euc2ProdToEuc4 (u,v))

private lemma parallelDisc_core_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b) (u : ClosedD2) :
    D.extMap (euc2ProdToEuc4 (u.1,0)) = D.core u :=
  D.extMap_eq (u,⟨0,mem_closedBall_self zero_le_one⟩)

/-- Every sufficiently small independent pair of normal offsets,
including the pair of identical offsets (self-intersections), has
a sign-preserving bijection with the original ordered double points.
Different offsets have no same-sheet intersections near the diagonal. -/
theorem disc_parallelOffset_signs
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    (hint : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y → ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1)
    (htransv : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) x.1 y.1 ≠ 0)
    (hS_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2}.Finite) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ ∀ v w : Euc2, ‖v‖ < ε → ‖w‖ < ε →
      ∃ e : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2} ≃
        {p : ClosedD2 × ClosedD2 | (p.1 ≠ p.2 ∨ v ≠ w) ∧
          discOffsetCore4D D v p.1.1 = discOffsetCore4D D w p.2.1},
        ∀ p, manifoldTransverseSign4D orient (discOffsetCore4D D v) (discOffsetCore4D D w) (e p).1.1.1 (e p).1.2.1 =
          manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.1.1.1 p.1.2.1 := by
  classical
  let S : Set (ClosedD2 × ClosedD2) := {p | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2}
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have horient_loc := orient.chartSign_locallyConstant
  obtain ⟨δ_inj,ε_inj,hδ_inj_pos,hε_inj_pos,hε_inj_le,hinj⟩ := disc_framing_uniform_local_inj_v3 D
  have hloc : ∀ (p : S) (δ : ℝ), 0 < δ → ∃ (r_box ε_p : ℝ), 0 < r_box ∧ r_box ≤ δ ∧ 0 < ε_p ∧
      ∀ (v w : Euc2), ‖v‖ < ε_p → ‖w‖ < ε_p →
        ∃ q : ClosedD2 × ClosedD2,
          q ∈ Metric.ball p.1 r_box ∧ (q.1 ≠ q.2 ∧ discOffsetCore4D D v q.1.1 = discOffsetCore4D D w q.2.1) ∧
          manifoldTransverseSign4D orient (discOffsetCore4D D v) (discOffsetCore4D D w) q.1.1 q.2.1 =
          manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.1.1.1 p.1.2.1 ∧
          ∀ q' ∈ Metric.ball p.1 r_box, (q'.1 ≠ q'.2 ∧ discOffsetCore4D D v q'.1.1 = discOffsetCore4D D w q'.2.1) → q' = q := by
    intro p δ hδ
    have hEq0 : D.extMap (euc2ProdToEuc4 (p.1.1.1, 0)) = D.extMap (euc2ProdToEuc4 (p.1.2.1, 0)) := by
      rw [parallelDisc_core_eq D p.1.1, parallelDisc_core_eq D p.1.2]; exact p.2.2
    obtain ⟨ρ_st, ε_st, hρ_st, hε_st, hstab⟩ :=
      local_manifold_transverse_stability_normal_pert orient horient_loc
        D.contMDiff_extMap D.contMDiff_extMap hEq0 (htransv p.1.1 p.1.2 p.2.1 p.2.2)
    have ⟨hn1, hn2⟩ := hint p.1.1 p.1.2 p.2.1 p.2.2
    have hdist_pos : 0 < dist p.1.1 p.1.2 := dist_pos.mpr p.2.1
    let r_box : ℝ := min δ (min (min ρ_st (dist p.1.1 p.1.2 / 3))
      (min ((1 - ‖(p.1.1 : Euc 2)‖) / 4) ((1 - ‖(p.1.2 : Euc 2)‖) / 4)))
    have hr_box_pos : 0 < r_box :=
      lt_min hδ (lt_min (lt_min hρ_st (by linarith)) (lt_min (by linarith) (by linarith)))
    have hr_box_le_δ : r_box ≤ δ := min_le_left _ _
    have hr_box_le_ρ : r_box ≤ ρ_st := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have hr_box_le_sep : r_box ≤ dist p.1.1 p.1.2 / 3 :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have hr_box_le_1 : r_box ≤ (1 - ‖(p.1.1 : Euc 2)‖) / 4 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hr_box_le_2 : r_box ≤ (1 - ‖(p.1.2 : Euc 2)‖) / 4 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    let W_euc : Set (Euc 2 × Euc 2) := Metric.ball p.1.1.1 r_box ×ˢ Metric.ball p.1.2.1 r_box
    let K_ann : Set (Euc 2 × Euc 2) :=
      (Metric.closedBall p.1.1.1 ρ_st ×ˢ Metric.closedBall p.1.2.1 ρ_st) \ W_euc
    have hK_ann_cpt : IsCompact K_ann :=
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).diff (Metric.isOpen_ball.prod Metric.isOpen_ball)
    have hK_ann_ne : ∀ z ∈ K_ann, D.extMap (euc2ProdToEuc4 (z.1, 0)) ≠ D.extMap (euc2ProdToEuc4 (z.2, 0)) := by
      intro z hz hEqz
      obtain ⟨p_u, _, _, _, _, huniq0⟩ := hstab (fun _ => 0) (fun _ => 0) contDiff_const contDiff_const
        (fun _ _ => by simp [hε_st]) (fun _ _ => by simp [hε_st])
      have hzp : z = (p.1.1.1, p.1.2.1) :=
        (huniq0 z hz.1.1 hz.1.2 hEqz).trans
          (huniq0 (p.1.1.1, p.1.2.1) (mem_closedBall_self hρ_st.le) (mem_closedBall_self hρ_st.le) hEq0).symm
      exact hz.2 (by rw [hzp]; exact ⟨Metric.mem_ball_self hr_box_pos, Metric.mem_ball_self hr_box_pos⟩)
    obtain ⟨ε_ann, hε_ann_pos, hε_ann_spec⟩ := compact_compl_disjoint_of_c0_small
      (F₁ := fun zv : Euc 2 × Euc 2 => D.extMap (euc2ProdToEuc4 zv))
      (F₂ := fun zv : Euc 2 × Euc 2 => D.extMap (euc2ProdToEuc4 zv))
      (D.contMDiff_extMap.continuous.comp continuous_euc2ProdToEuc4)
      (D.contMDiff_extMap.continuous.comp continuous_euc2ProdToEuc4)
      hK_ann_cpt hK_ann_ne
    let ε_p : ℝ := min ε_st ε_ann
    have hε_p_pos : 0 < ε_p := lt_min hε_st hε_ann_pos
    refine ⟨r_box, ε_p, hr_box_pos, hr_box_le_δ, hε_p_pos, fun v w hv hw => ?_⟩
    obtain ⟨uv, huv1_b, huv2_b, huv_Eq, huv_sgn, huv_uniq⟩ :=
      hstab (fun _ => v) (fun _ => w) contDiff_const contDiff_const
        (fun _ _ => by rw [fderiv_const_apply,norm_zero]; exact ⟨hv.trans_le (min_le_left _ _),hε_st⟩)
        (fun _ _ => by rw [fderiv_const_apply,norm_zero]; exact ⟨hw.trans_le (min_le_left _ _),hε_st⟩)
    have huv_W : uv ∈ W_euc := by
      by_contra hnotW
      exact hε_ann_spec uv ⟨⟨Metric.ball_subset_closedBall huv1_b, Metric.ball_subset_closedBall huv2_b⟩, hnotW⟩
        v w (hv.trans_le (min_le_right _ _)) (hw.trans_le (min_le_right _ _)) huv_Eq
    have huv1_D2 : uv.1 ∈ ClosedD2 := by
      rw [ClosedD2, mem_closedBall_zero_iff]
      have h1 : ‖uv.1 - p.1.1.1‖ < r_box := by simpa [Metric.mem_ball, dist_eq_norm] using huv_W.1
      have htr := norm_add_le (uv.1 - p.1.1.1) p.1.1.1; rw [sub_add_cancel] at htr; linarith
    have huv2_D2 : uv.2 ∈ ClosedD2 := by
      rw [ClosedD2, mem_closedBall_zero_iff]
      have h1 : ‖uv.2 - p.1.2.1‖ < r_box := by simpa [Metric.mem_ball, dist_eq_norm] using huv_W.2
      have htr := norm_add_le (uv.2 - p.1.2.1) p.1.2.1; rw [sub_add_cancel] at htr; linarith
    let q : ClosedD2 × ClosedD2 := (⟨uv.1, huv1_D2⟩, ⟨uv.2, huv2_D2⟩)
    have hq_ball : q ∈ Metric.ball p.1 r_box := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Subtype.dist_eq, dist_eq_norm] using huv_W.1,
        by simpa [Subtype.dist_eq, dist_eq_norm] using huv_W.2⟩
    have hq_ne : q.1 ≠ q.2 := by
      intro heq
      have hd1 : dist q.1 p.1.1 < r_box := (max_lt_iff.mp (by simpa [Metric.mem_ball, Prod.dist_eq] using hq_ball)).1
      have hd2 : dist q.2 p.1.2 < r_box := (max_lt_iff.mp (by simpa [Metric.mem_ball, Prod.dist_eq] using hq_ball)).2
      rw [heq] at hd1
      have htri := dist_triangle p.1.1 q.2 p.1.2
      rw [dist_comm p.1.1 q.2] at htri; linarith
    have hq_Eq : discOffsetCore4D D v q.1.1 = discOffsetCore4D D w q.2.1 := huv_Eq
    have hq_sgn : manifoldTransverseSign4D orient (discOffsetCore4D D v) (discOffsetCore4D D w) q.1.1 q.2.1 =
        manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.1.1.1 p.1.2.1 := huv_sgn
    refine ⟨q, hq_ball, ⟨hq_ne, hq_Eq⟩, hq_sgn, fun q' hq'_ball hq'_Eq => ?_⟩
    have hq'1_cl : q'.1.1 ∈ Metric.closedBall p.1.1.1 ρ_st := by
      have hlt : dist q'.1 p.1.1 < r_box := (max_lt_iff.mp (by simpa [Metric.mem_ball, Prod.dist_eq] using hq'_ball)).1
      rw [Metric.mem_closedBall, ← Subtype.dist_eq]; exact hlt.le.trans hr_box_le_ρ
    have hq'2_cl : q'.2.1 ∈ Metric.closedBall p.1.2.1 ρ_st := by
      have hlt : dist q'.2 p.1.2 < r_box := (max_lt_iff.mp (by simpa [Metric.mem_ball, Prod.dist_eq] using hq'_ball)).2
      rw [Metric.mem_closedBall, ← Subtype.dist_eq]; exact hlt.le.trans hr_box_le_ρ
    have hq'_eEq : D.extMap (euc2ProdToEuc4 (q'.1.1,v)) = D.extMap (euc2ProdToEuc4 (q'.2.1,w)) := hq'_Eq.2
    have hpair_eq := huv_uniq (q'.1.1, q'.2.1) hq'1_cl hq'2_cl hq'_eEq
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hpair_eq)) (Subtype.ext (congrArg Prod.snd hpair_eq))
  obtain ⟨δ_d, hδ_d_pos, _, hδ_d_pw⟩ := exists_pairwise_disjoint_ball_radii hS_fin (fun _ => 1) (fun _ => zero_lt_one)
  choose r_d ε_p hr_d_pos hr_d_le hε_p_pos hloc_spec using fun p : S => hloc p (δ_d p) (hδ_d_pos p)
  have hr_d_pw : Pairwise (fun a b : S => Disjoint (Metric.ball a.1 (r_d a)) (Metric.ball b.1 (r_d b))) :=
    fun a b hab => (hδ_d_pw hab).mono (Metric.ball_subset_ball (hr_d_le a)) (Metric.ball_subset_ball (hr_d_le b))
  let K_rest : Set (ClosedD2 × ClosedD2) :=
    {z : ClosedD2 × ClosedD2 | δ_inj ≤ ‖(z.1 : Euc 2) - (z.2 : Euc 2)‖} \ (⋃ p : S, Metric.ball p.1 (r_d p))
  have hK_rest_cpt : IsCompact K_rest :=
    (isClosed_le continuous_const
      (((continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd)).norm)).isCompact.diff
      (isOpen_iUnion fun _ => Metric.isOpen_ball)
  have hK_rest_ne : ∀ z ∈ K_rest, D.extMap (euc2ProdToEuc4 (z.1.1, 0)) ≠ D.extMap (euc2ProdToEuc4 (z.2.1, 0)) := by
    intro z hz hEq
    have hne : z.1 ≠ z.2 := fun h => by
      have hge : δ_inj ≤ ‖(z.1 : Euc 2) - (z.2 : Euc 2)‖ := hz.1
      rw [h, sub_self, norm_zero] at hge; linarith
    have hzS : z ∈ S := ⟨hne, by
      rw [parallelDisc_core_eq D z.1, parallelDisc_core_eq D z.2] at hEq
      exact hEq⟩
    exact hz.2 (mem_iUnion.mpr ⟨⟨z, hzS⟩, Metric.mem_ball_self (hr_d_pos ⟨z, hzS⟩)⟩)
  obtain ⟨ε_rest, hε_rest_pos, hε_rest_spec⟩ := compact_compl_disjoint_of_c0_small
    (F₁ := fun zv : ClosedD2 × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
    (F₂ := fun zv : ClosedD2 × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
    (D.contMDiff_extMap.continuous.comp (continuous_euc2ProdToEuc4.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    (D.contMDiff_extMap.continuous.comp (continuous_euc2ProdToEuc4.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    hK_rest_cpt hK_rest_ne
  have : Fintype S := hS_fin.fintype
  let ε : ℝ := Finset.univ.fold min (min ε_rest ε_inj) ε_p
  obtain ⟨hε_pos, hε_le_base, hε_le_p⟩ :=
    finset_fold_min_spec (min ε_rest ε_inj) ε_p (lt_min hε_rest_pos hε_inj_pos) hε_p_pos
  have hε_le_rest : ε ≤ ε_rest := hε_le_base.trans (min_le_left _ _)
  have hε_le_inj : ε ≤ ε_inj := hε_le_base.trans (min_le_right _ _)
  refine ⟨ε,hε_pos,hε_le_inj.trans hε_inj_le,fun v w hv hw => ?_⟩
  let S' : Set (ClosedD2 × ClosedD2) := {p | (p.1 ≠ p.2 ∨ v ≠ w) ∧
    discOffsetCore4D D v p.1.1 = discOffsetCore4D D w p.2.1}
  have hcov : S' ⊆ ⋃ p : S, Metric.ball p.1 (r_d p) := by
    intro q hq
    by_contra hnot
    have hEq' : D.extMap (euc2ProdToEuc4 (q.1.1,v)) =
        D.extMap (euc2ProdToEuc4 (q.2.1,w)) := hq.2
    have hge : δ_inj ≤ ‖(q.1 : Euc2) - (q.2 : Euc2)‖ := by
      by_contra hlt
      exact hinj q.1 q.2 v w (not_le.mp hlt) (hv.trans_le hε_le_inj) (hw.trans_le hε_le_inj) hq.1 hEq'
    exact hε_rest_spec q ⟨hge,hnot⟩ v w (hv.trans_le hε_le_rest) (hw.trans_le hε_le_rest) hEq'
  refine equiv_of_local_unique_boxes
    (sgn := fun p : ClosedD2 × ClosedD2 =>
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.1.1 p.2.1)
    (sgn' := fun p : ClosedD2 × ClosedD2 =>
      manifoldTransverseSign4D orient (discOffsetCore4D D v) (discOffsetCore4D D w) p.1.1 p.2.1)
    (fun p : S => Metric.ball p.1 (r_d p)) hr_d_pw hcov fun p => ?_
  obtain ⟨q,hq_box,hq_Eq,hq_sgn,hq_uniq⟩ :=
    hloc_spec p v w (hv.trans_le (hε_le_p p)) (hw.trans_le (hε_le_p p))
  refine ⟨q,hq_box,⟨Or.inl hq_Eq.1,hq_Eq.2⟩,hq_sgn,fun z hz hEqz => ?_⟩
  have hzne : z.1 ≠ z.2 := by
    -- All boxes were chosen strictly separated from the diagonal;
    -- alternatively hEqz.1 and uniform local injectivity exclude it.
    intro he
    have hn : v ≠ w := hEqz.1.resolve_left (fun h => h he)
    have hel : ‖(z.1 : Euc2) - (z.2 : Euc2)‖ < δ_inj := by rw [he,sub_self,norm_zero]; exact hδ_inj_pos
    exact hinj z.1 z.2 v w hel (hv.trans_le hε_le_inj) (hw.trans_le hε_le_inj) (Or.inr hn) hEqz.2
  exact hq_uniq z hz ⟨hzne,hEqz.2⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.disc_framing_uniform_local_inj_v3
#print axioms Poincare4DModern.Core.disc_parallelOffset_signs
