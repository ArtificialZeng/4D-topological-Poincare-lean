import Poincare4DModern.Core.OAI_SwarmSep_V2Assembly_ExteriorCaps4D

/-!
# Hybrid Exterior-ThinBody Cross-Offset Stability & Gap-2 Collision Obstruction (`OAI_SwarmSep_Hybrid_CrossOffset4D`)

Provides the foundational cross-cap parallel-offset stability, collar-disjoint radial zoom,
one-sided relative genericity for `K_A`, and the formal Gap-2 non-embedded dual collision
obstruction:
1. **`hybrid_parallelOffset_selfDP_collision_obstruction`**: Formally proves from
   `disc_parallelOffset_signs` that if an immersed cap `D` has at least one transverse
   self-double-point, then EVERY sufficiently small normal pushoff `discOffsetCore4D D.disc w`
   (`‖w‖ < ε`) necessarily intersects `range D.disc.core` (exact formal obstruction to
   non-embedded exterior-dual cap separation without colliding with `D_dual`).
2. **`hybrid_exists_collar_inj_and_disj_half`**: Upgrades `SmoothCap4D.exists_collar_inj_half`
   so that `C' = C.radZoom ha` is BOTH collar-injective on `{1/2 ≤ ‖u‖}` AND has its
   `{1/2 ≤ ‖u‖}` collar completely disjoint from any compact set `A` avoiding `range b.map`,
   while preserving exact double points, transverse signs, and `discSelfInterSignSum`.
3. **`hybrid_cross_parallelOffset_signs`**: Two-sheet parallel-offset transverse sign and
   triple-free stability between a fixed cap `D_self` and small normal offsets
   `discOffsetCore4D C₁.disc w` (`‖w‖ < ε_cross`) of a jointly transverse, jointly triple-free
   cap `C₁`.
4. **`hybrid_make_KA_generic_vs_self`**: Perturbs `K_A` from `exists_exterior_torus_stage_ST`
   strictly inside `range K_A.disc.framing` (leaving `D_self_std` identically fixed!) so that
   `K_A'` is self-transverse, finite, triple-free, avoids `D_self_std`'s self-DPs and `p_hit`,
   and is jointly transverse and jointly triple-free against `D_self_std`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology Manifold ContDiff BigOperators

section HybridCrossOffset

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Part 1 — Formal Gap-2 Parallel-Offset Self-DP Collision Obstruction -/

/-- **Formal Non-Embedded Parallel-Offset Collision Obstruction
(`hybrid_parallelOffset_selfDP_collision_obstruction`)**:
Whenever an immersed smooth cap `D : SmoothCap4D b` possesses at least one transverse
self-intersection `D.disc.core a = D.disc.core b'` (`a ≠ b'`), EVERY sufficiently small
normal pushoff `discOffsetCore4D D.disc w` (`‖w‖ < ε`) necessarily intersects
`range D.disc.core`! Consequently, any exterior dual contraction `D_contr` built from
small parallel pushoffs of a non-embedded dual cap `D_dual` MUST intersect `D_dual`. -/
theorem hybrid_parallelOffset_selfDP_collision_obstruction
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (D : SmoothCap4D b)
    (hint : ∀ x y : ClosedD2, x ≠ y → D.disc.core x = D.disc.core y →
      ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1)
    (htransv : ∀ x y : ClosedD2, x ≠ y → D.disc.core x = D.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) x.1 y.1 ≠ 0)
    (hfin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.disc.core p.1 = D.disc.core p.2}.Finite)
    (hhasDP : ∃ a c : ClosedD2, a ≠ c ∧ D.disc.core a = D.disc.core c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Euc2, ‖w‖ < ε →
      ¬ Disjoint (discOffsetCore4D D.disc w '' ClosedD2) (range D.disc.core) := by
  obtain ⟨ε, hε0, _, hpar⟩ := disc_parallelOffset_signs orient D.disc hint htransv hfin
  refine ⟨ε, hε0, fun w hw hdisj => ?_⟩
  obtain ⟨a, c, hac, hEq⟩ := hhasDP
  obtain ⟨e, _⟩ := hpar 0 w (by simpa using hε0) hw
  let q := e ⟨(a, c), hac, hEq⟩
  have hmem_core : D.disc.core q.1.1 ∈ range D.disc.core := ⟨q.1.1, rfl⟩
  have hmem_off : D.disc.core q.1.1 ∈ discOffsetCore4D D.disc w '' ClosedD2 := by
    refine ⟨q.1.2.1, q.1.2.2, ?_⟩
    have h0 : discOffsetCore4D D.disc 0 q.1.1.1 = D.disc.core q.1.1 :=
      D.disc.extMap_eq (q.1.1, ⟨0, mem_closedBall_self zero_le_one⟩)
    exact q.2.2.symm.trans h0
  exact Set.disjoint_left.mp hdisj hmem_off hmem_core

/-! ## Part 2 — Local Helper Lemmas (Compact Separation & Box Equivalence) -/

lemma hybrid_equiv_of_local_unique_boxes {X : Type*} {S S' : Set X} {sgn sgn' : X → ℤ}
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
        exact Set.disjoint_left.mp (hU_pw hne) (hgU ⟨f a, hfS' a⟩) (hfU a)
      right_inv := fun y => Subtype.ext (hfuniq (g y) y.1 (hgU y) y.2).symm }
  exact ⟨e, fun a => hfsgn a⟩

lemma hybrid_compact_compl_disjoint_of_c0_small
    {A B N : Type*} [TopologicalSpace A] [TopologicalSpace B] [MetricSpace N]
    {F₁ : A × Euc2 → N} {F₂ : B × Euc2 → N}
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂)
    {K_rest : Set (A × B)} (hK : IsCompact K_rest)
    (hne : ∀ p ∈ K_rest, F₁ (p.1, 0) ≠ F₂ (p.2, 0)) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ p ∈ K_rest, ∀ v₁ v₂ : Euc2, ‖v₁‖ < ε → ‖v₂‖ < ε → F₁ (p.1, v₁) ≠ F₂ (p.2, v₂) := by
  classical
  by_cases hneK : K_rest.Nonempty
  · let d₀ : A × B → ℝ := fun p => dist (F₁ (p.1, 0)) (F₂ (p.2, 0))
    have hd₀_cont : Continuous d₀ :=
      (hF₁.comp (continuous_fst.prodMk continuous_const)).dist
        (hF₂.comp (continuous_snd.prodMk continuous_const))
    obtain ⟨p₀, hp₀K, hp₀_min⟩ := hK.exists_isMinOn hneK hd₀_cont.continuousOn
    let m : ℝ := d₀ p₀
    have hm_pos : 0 < m := dist_pos.mpr (hne p₀ hp₀K)
    have htube : ∀ p ∈ K_rest, ∃ U : Set (A × B), IsOpen U ∧ p ∈ U ∧ ∃ r : ℝ, 0 < r ∧
        ∀ q ∈ U, ∀ v₁ v₂ : Euc2, ‖v₁‖ < r → ‖v₂‖ < r →
          dist (F₁ (q.1, v₁)) (F₁ (q.1, 0)) < m / 3 ∧ dist (F₂ (q.2, v₂)) (F₂ (q.2, 0)) < m / 3 := by
      intro p _
      have h1 : ContinuousAt (fun z : (A × B) × Euc2 => dist (F₁ (z.1.1, z.2)) (F₁ (z.1.1, 0))) (p, 0) :=
        ((hF₁.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).dist
          (hF₁.comp ((continuous_fst.comp continuous_fst).prodMk continuous_const))).continuousAt
      have h2 : ContinuousAt (fun z : (A × B) × Euc2 => dist (F₂ (z.1.2, z.2)) (F₂ (z.1.2, 0))) (p, 0) :=
        ((hF₂.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).dist
          (hF₂.comp ((continuous_snd.comp continuous_fst).prodMk continuous_const))).continuousAt
      have hv1 : {z : (A × B) × Euc2 | dist (F₁ (z.1.1, z.2)) (F₁ (z.1.1, 0)) < m / 3} ∈ 𝓝 (p, (0 : Euc2)) :=
        h1.preimage_mem_nhds (Iio_mem_nhds (by simp [hm_pos]))
      have hv2 : {z : (A × B) × Euc2 | dist (F₂ (z.1.2, z.2)) (F₂ (z.1.2, 0)) < m / 3} ∈ 𝓝 (p, (0 : Euc2)) :=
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

lemma hybrid_exists_pairwise_disjoint_ball_radii {X : Type*} [MetricSpace X]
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
    dsimp only [r]; split_ifs with h
    · refine lt_min (hr₀ a) (div_pos ((Finset.lt_inf'_iff h).mpr fun b hb => ?_) (by norm_num))
      exact dist_pos.mpr fun heq => (Finset.mem_filter.mp hb).2 (Subtype.ext heq.symm)
    · exact hr₀ a
  have hr_le : ∀ a : S, r a ≤ r₀ a := fun a => by
    dsimp only [r]; split_ifs; exact min_le_left _ _; exact le_rfl
  have hr_pw : Pairwise (fun a b : S => Disjoint (Metric.ball a.1 (r a)) (Metric.ball b.1 (r b))) := by
    intro a b hab
    rw [Set.disjoint_left]; intro z hza hzb
    have ha_mem : b ∈ Finset.univ.filter fun c : S => c ≠ a :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab.symm⟩
    have hb_mem : a ∈ Finset.univ.filter fun c : S => c ≠ b :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩
    have hra : r a ≤ dist a.1 b.1 / 3 := by
      dsimp only [r]; rw [dite_eq_left ⟨b, ha_mem⟩]
      exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (Finset.inf'_le _ ha_mem) (by norm_num))
    have hrb : r b ≤ dist b.1 a.1 / 3 := by
      dsimp only [r]; rw [dite_eq_left ⟨a, hb_mem⟩]
      exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (Finset.inf'_le _ hb_mem) (by norm_num))
    have htri := dist_triangle a.1 z b.1
    rw [dist_comm a.1 z] at htri
    rw [dist_comm b.1 a.1] at hrb
    have hpos : 0 < dist a.1 b.1 := dist_pos.mpr fun h => hab (Subtype.ext h)
    linarith [Metric.mem_ball.mp hza, Metric.mem_ball.mp hzb]
  exact ⟨r, hr_pos, hr_le, hr_pw⟩

lemma hybrid_finset_fold_min_spec {ι : Type*} [Fintype ι] (ε₀ : ℝ) (f : ι → ℝ)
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

/-! ## Part 3 — Collar-Injective + Closed-Obstacle-Disjoint Radial Zoom -/

/-- Upgrades `SmoothCap4D.exists_collar_inj_half` so that `C' = C.radZoom ha` is BOTH
collar-injective on `{1/2 ≤ ‖u‖}` AND has its entire `{1/2 ≤ ‖u‖}` collar completely disjoint
from any closed set `A` avoiding `range b.map`! -/
theorem hybrid_exists_collar_inj_and_disj_half
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (htransv : ∀ x y : ClosedD2, x ≠ y → C.disc.core x = C.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) x.1 y.1 ≠ 0)
    (hfin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}.Finite)
    (hnt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z → C.disc.core x = C.disc.core y →
      C.disc.core x ≠ C.disc.core z)
    (A : Set M) (hA_closed : IsClosed A) (hA_disj : Disjoint A (range b.map)) :
    ∃ (a : ℝ) (ha : 1 ≤ a),
      let C' := C.radZoom ha
      (∀ p q : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc2)‖ → C'.disc.framing p = C'.disc.framing q → p = q) ∧
      Disjoint (C'.disc.framing '' {p : StandardHandle | 1 / 2 ≤ ‖(p.1 : Euc2)‖}) A ∧
      (∀ x y : ClosedD2, x ≠ y → C'.disc.core x = C'.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C'.disc.core p.1 = C'.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z → C'.disc.core x = C'.disc.core y →
        C'.disc.core x ≠ C'.disc.core z) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨r₀, hr₀_lo, hr₀_hi, hcol₀⟩ := C.exists_collar_inj
  -- Also find `r_A < 1` so `{r_A ≤ ‖p.1‖}` avoids closed `A`:
  let S_att : Set StandardHandle := {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1}
  have hSatt_cpt : IsCompact S_att :=
    (isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const).isCompact
  have hSatt_sub : S_att ⊆ C.disc.framing ⁻¹' Aᶜ := fun p hp hA => by
    let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp⟩
    exact Set.disjoint_left.mp hA_disj hA ⟨q, (C.disc.agrees_boundary q).symm⟩
  obtain ⟨η, hη_pos, hη_sub⟩ :=
    hSatt_cpt.exists_thickening_subset_open (hA_closed.isOpen_compl.preimage C.disc.framing.continuous) hSatt_sub
  let r₁ : ℝ := max r₀ (1 - min (η / 2) (1 / 4))
  have hr₁_lo : 0 < r₁ := lt_of_lt_of_le (lt_trans (by norm_num) hr₀_lo) (le_max_left _ _)
  have hr₁_hi : r₁ < 1 := max_lt hr₀_hi (by linarith [lt_min (show 0 < η / 2 by positivity) (by norm_num : (0 : ℝ) < 1 / 4)])
  have hcol_disj_A : ∀ p : StandardHandle, r₁ ≤ ‖(p.1 : Euc2)‖ → C.disc.framing p ∉ A := fun p hp => by
    have hp_pos : 0 < ‖(p.1 : Euc2)‖ := lt_of_lt_of_le hr₁_lo hp
    let u₁ : Euc2 := ‖(p.1 : Euc2)‖⁻¹ • (p.1 : Euc2)
    have hu₁ : ‖u₁‖ = 1 := by
      dsimp only [u₁]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp_pos, inv_mul_cancel₀ hp_pos.ne']
    let q : StandardHandle := (⟨u₁, mem_closedBall_zero_iff.mpr hu₁.le⟩, p.2)
    have hdist : dist p q < η := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Subtype.dist_eq, dist_eq_norm]
      have hsub : (p.1 : Euc2) - u₁ = (‖(p.1 : Euc2)‖ - 1) • u₁ := by
        dsimp only [u₁]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hp_pos.ne', one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, hu₁, mul_one,
        abs_of_nonpos (by linarith [mem_closedBall_zero_iff.mp p.1.2])]
      have hge : 1 - min (η / 2) (1 / 4) ≤ r₁ := le_max_right _ _
      have hml : min (η / 2) (1 / 4) ≤ η / 2 := min_le_left _ _
      linarith
    exact hη_sub (Metric.mem_thickening_iff.mpr ⟨q, hu₁, hdist⟩)
  let a : ℝ := max 1 (4 / (1 - r₁ ^ 2))
  have ha : 1 ≤ a := le_max_left _ _
  have ha_ge : 4 / (1 - r₁ ^ 2) ≤ a := le_max_right _ _
  let C' := C.radZoom ha
  let rz : ClosedD2 → ClosedD2 := fun u =>
    ⟨radZoom2D a u.1, mem_closedBall_zero_iff.mpr ((radZoom2D_norm_le_one_iff ha u.1).mpr
      (mem_closedBall_zero_iff.mp u.2))⟩
  have hrz_inj : Function.Injective rz := fun u v h => Subtype.ext <| by
    have h2 := congrArg (radZoomInv2D a) (congrArg Subtype.val h)
    rwa [radZoom2D_leftInv ha, radZoom2D_leftInv ha] at h2
  have hcore_rz : ∀ u : ClosedD2, C'.disc.core u = C.disc.core (rz u) := fun _ => rfl
  refine ⟨a, ha, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q hp hEq
    have hgt : r₁ < ‖radZoom2D a p.1.1‖ := radZoom2D_norm_gt_of_ge_half hr₁_lo.le hr₁_hi ha ha_ge hp
    have hpair := hcol₀ (rz p.1, p.2) (rz q.1, q.2) ((le_max_left _ _).trans hgt.le) hEq
    exact Prod.ext (hrz_inj (Prod.mk.inj hpair).1) (Prod.mk.inj hpair).2
  · rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hA
    have hgt : r₁ < ‖radZoom2D a p.1.1‖ := radZoom2D_norm_gt_of_ge_half hr₁_lo.le hr₁_hi ha ha_ge hp
    exact hcol_disj_A (rz p.1, p.2) hgt.le hA
  · intro x y hxy hEq
    rw [(C.radZoom_core_props orient ha).2 x y hEq]
    exact htransv (rz x) (rz y) (fun h => hxy (hrz_inj h)) (by rwa [← hcore_rz, ← hcore_rz])
  · refine hfin.preimage (f := fun p : ClosedD2 × ClosedD2 => (rz p.1, rz p.2))
      (fun a _ b _ h => Prod.ext (hrz_inj (congrArg Prod.fst h)) (hrz_inj (congrArg Prod.snd h))) |>.subset ?_
    rintro ⟨x, y⟩ ⟨hxy, hEq⟩
    exact ⟨fun h => hxy (hrz_inj h), by rwa [← hcore_rz, ← hcore_rz]⟩
  · intro x y z hxy hxz hyz hEq
    rw [hcore_rz x, hcore_rz y] at hEq
    rw [hcore_rz x, hcore_rz z]
    exact hnt (rz x) (rz y) (rz z) (fun h => hxy (hrz_inj h)) (fun h => hxz (hrz_inj h))
      (fun h => hyz (hrz_inj h)) hEq

/-! ## Part 4 — Cross-Cap Parallel-Offset Sign & Triple-Free Stability -/

/-- **Two-Sheet Cross-Cap Parallel-Offset Sign & Triple-Free Stability
(`hybrid_cross_parallelOffset_signs`)**:
Given a fixed cap `D_self` and a jointly transverse, jointly triple-free cap `C₁` whose
`{1/2 ≤ ‖u‖}` collar avoids `range D_self.disc.core`, there exists `ε > 0` (`ε ≤ 1/4`)
such that for all normal offsets `w, w₁, w₂` of norm `< ε`:
1. There is a sign-preserving bijection between `{p | D_self.core p.1 = C₁.core p.2}` and
   `{p | D_self.core p.1 = discOffsetCore4D C₁ w p.2.1}`;
2. No self-double-point of `D_self` lies on `discOffsetCore4D C₁ w`;
3. No point of `D_self` equals both `discOffsetCore4D C₁ w₁ y₁` and `discOffsetCore4D C₁ w₂ y₂`
   for distinct `(y₁, w₁) ≠ (y₂, w₂)`! -/
theorem hybrid_cross_parallelOffset_signs
    (orient : SmoothOrientation4D M) {K : Set M} {b_self b_C : FramedDiskBoundary M K}
    (D_self : SmoothCap4D b_self) (C₁ : SmoothCap4D b_C)
    (hCross_open : ∀ x y : ClosedD2, D_self.disc.core x = C₁.disc.core y →
      ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1)
    (hCross_tr : ∀ x y : ClosedD2, D_self.disc.core x = C₁.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D C₁.disc) x.1 y.1 ≠ 0)
    (hCross_fin : {p : ClosedD2 × ClosedD2 | D_self.disc.core p.1 = C₁.disc.core p.2}.Finite)
    (hSelf_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_self.disc.core p.1 = D_self.disc.core p.2}.Finite)
    (hNoTriple_self : ∀ x₁ x₂ y : ClosedD2, x₁ ≠ x₂ →
      D_self.disc.core x₁ = D_self.disc.core x₂ → D_self.disc.core x₁ ≠ C₁.disc.core y)
    (hNoTriple_C : ∀ x y₁ y₂ : ClosedD2, y₁ ≠ y₂ →
      C₁.disc.core y₁ = C₁.disc.core y₂ → C₁.disc.core y₁ ≠ D_self.disc.core x) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      (∀ w : Euc2, ‖w‖ < ε →
        ∃ e : {p : ClosedD2 × ClosedD2 | D_self.disc.core p.1 = C₁.disc.core p.2} ≃
          {p : ClosedD2 × ClosedD2 | D_self.disc.core p.1 = discOffsetCore4D C₁.disc w p.2.1},
          ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discOffsetCore4D C₁.disc w)
              (e p).1.1.1 (e p).1.2.1 =
            manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D C₁.disc)
              p.1.1.1 p.1.2.1) ∧
      (∀ (x₁ x₂ y : ClosedD2) (w : Euc2), ‖w‖ < ε → x₁ ≠ x₂ →
        D_self.disc.core x₁ = D_self.disc.core x₂ →
        D_self.disc.core x₁ ≠ discOffsetCore4D C₁.disc w y.1) ∧
      (∀ (x y₁ y₂ : ClosedD2) (w₁ w₂ : Euc2), ‖w₁‖ < ε → ‖w₂‖ < ε →
        (y₁ ≠ y₂ ∨ w₁ ≠ w₂) →
        D_self.disc.core x = discOffsetCore4D C₁.disc w₁ y₁.1 →
        D_self.disc.core x ≠ discOffsetCore4D C₁.disc w₂ y₂.1) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have horient_loc := orient.chartSign_locallyConstant
  let Q : Set (ClosedD2 × ClosedD2) := {p | D_self.disc.core p.1 = C₁.disc.core p.2}
  have hcore_eq_ext : ∀ {K' : Set M} {b' : FramedDiskBoundary M K'} (D : CInfFramedDisc b') (u : ClosedD2),
      D.extMap (euc2ProdToEuc4 (u.1, 0)) = D.core u := fun D u =>
    D.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
  -- Step 1: Local unique-box stability around each transverse crossing `p ∈ Q`.
  have hloc : ∀ (p : Q) (δ : ℝ), 0 < δ → ∃ (r_box ε_p : ℝ), 0 < r_box ∧ r_box ≤ δ ∧ 0 < ε_p ∧
      ∀ (w : Euc2), ‖w‖ < ε_p →
        ∃ q : ClosedD2 × ClosedD2,
          q ∈ Metric.ball p.1 r_box ∧ D_self.disc.core q.1 = discOffsetCore4D C₁.disc w q.2.1 ∧
          manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discOffsetCore4D C₁.disc w) q.1.1 q.2.1 =
            manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D C₁.disc) p.1.1.1 p.1.2.1 ∧
          ∀ q' ∈ Metric.ball p.1 r_box, D_self.disc.core q'.1 = discOffsetCore4D C₁.disc w q'.2.1 → q' = q := by
    intro p δ hδ
    have hEq0 : D_self.disc.extMap (euc2ProdToEuc4 (p.1.1.1, 0)) = C₁.disc.extMap (euc2ProdToEuc4 (p.1.2.1, 0)) := by
      rw [hcore_eq_ext D_self.disc p.1.1, hcore_eq_ext C₁.disc p.1.2]
      exact p.2
    obtain ⟨ρ_st, ε_st, hρ_st, hε_st, hstab⟩ :=
      local_manifold_transverse_stability_normal_pert orient horient_loc
        D_self.disc.contMDiff_extMap C₁.disc.contMDiff_extMap hEq0 (hCross_tr p.1.1 p.1.2 p.2)
    have ⟨hn1, hn2⟩ := hCross_open p.1.1 p.1.2 p.2
    let r_box : ℝ := min δ (min ρ_st (min ((1 - ‖(p.1.1 : Euc2)‖) / 4) ((1 - ‖(p.1.2 : Euc2)‖) / 4)))
    have hr_box_pos : 0 < r_box := lt_min hδ (lt_min hρ_st (lt_min (by linarith) (by linarith)))
    have hr_box_le_δ : r_box ≤ δ := min_le_left _ _
    have hr_box_le_ρ : r_box ≤ ρ_st := (min_le_right _ _).trans (min_le_left _ _)
    have hr_box_le_1 : r_box ≤ (1 - ‖(p.1.1 : Euc2)‖) / 4 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hr_box_le_2 : r_box ≤ (1 - ‖(p.1.2 : Euc2)‖) / 4 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    let W_euc : Set (Euc2 × Euc2) := Metric.ball p.1.1.1 r_box ×ˢ Metric.ball p.1.2.1 r_box
    let K_ann : Set (Euc2 × Euc2) :=
      (Metric.closedBall p.1.1.1 ρ_st ×ˢ Metric.closedBall p.1.2.1 ρ_st) \ W_euc
    have hK_ann_cpt : IsCompact K_ann :=
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).diff (Metric.isOpen_ball.prod Metric.isOpen_ball)
    have hK_ann_ne : ∀ z ∈ K_ann, D_self.disc.extMap (euc2ProdToEuc4 (z.1, 0)) ≠
        C₁.disc.extMap (euc2ProdToEuc4 (z.2, 0)) := by
      intro z hz hEqz
      obtain ⟨_, _, _, _, _, huniq0⟩ := hstab (fun _ => 0) (fun _ => 0) contDiff_const contDiff_const
        (fun _ _ => by simp [hε_st]) (fun _ _ => by simp [hε_st])
      have hzp : z = (p.1.1.1, p.1.2.1) :=
        (huniq0 z hz.1.1 hz.1.2 hEqz).trans
          (huniq0 (p.1.1.1, p.1.2.1) (mem_closedBall_self hρ_st.le) (mem_closedBall_self hρ_st.le) hEq0).symm
      exact hz.2 (by rw [hzp]; exact ⟨Metric.mem_ball_self hr_box_pos, Metric.mem_ball_self hr_box_pos⟩)
    obtain ⟨ε_ann, hε_ann_pos, hε_ann_spec⟩ := hybrid_compact_compl_disjoint_of_c0_small
      (F₁ := fun zv : Euc2 × Euc2 => D_self.disc.extMap (euc2ProdToEuc4 zv))
      (F₂ := fun zv : Euc2 × Euc2 => C₁.disc.extMap (euc2ProdToEuc4 zv))
      (D_self.disc.contMDiff_extMap.continuous.comp continuous_euc2ProdToEuc4)
      (C₁.disc.contMDiff_extMap.continuous.comp continuous_euc2ProdToEuc4)
      hK_ann_cpt hK_ann_ne
    let ε_p : ℝ := min ε_st ε_ann
    have hε_p_pos : 0 < ε_p := lt_min hε_st hε_ann_pos
    refine ⟨r_box, ε_p, hr_box_pos, hr_box_le_δ, hε_p_pos, fun w hw => ?_⟩
    obtain ⟨uv, huv1_b, huv2_b, huv_Eq, huv_sgn, huv_uniq⟩ :=
      hstab (fun _ => 0) (fun _ => w) contDiff_const contDiff_const
        (fun _ _ => by simp [hε_st])
        (fun _ _ => by rw [fderiv_const_apply, norm_zero]; exact ⟨hw.trans_le (min_le_left _ _), hε_st⟩)
    have huv_W : uv ∈ W_euc := by
      by_contra hnotW
      exact hε_ann_spec uv ⟨⟨Metric.ball_subset_closedBall huv1_b, Metric.ball_subset_closedBall huv2_b⟩, hnotW⟩
        0 w (by simpa using hε_ann_pos) (hw.trans_le (min_le_right _ _)) huv_Eq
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
    have hq_Eq : D_self.disc.core q.1 = discOffsetCore4D C₁.disc w q.2.1 := by
      rw [← hcore_eq_ext D_self.disc q.1]; exact huv_Eq
    refine ⟨q, hq_ball, hq_Eq, huv_sgn, fun q' hq'_ball hq'_Eq => ?_⟩
    have hq'1_cl : q'.1.1 ∈ Metric.closedBall p.1.1.1 ρ_st := by
      have hlt : dist q'.1 p.1.1 < r_box := (max_lt_iff.mp (by simpa [Metric.mem_ball, Prod.dist_eq] using hq'_ball)).1
      rw [Metric.mem_closedBall, ← Subtype.dist_eq]; exact hlt.le.trans hr_box_le_ρ
    have hq'2_cl : q'.2.1 ∈ Metric.closedBall p.1.2.1 ρ_st := by
      have hlt : dist q'.2 p.1.2 < r_box := (max_lt_iff.mp (by simpa [Metric.mem_ball, Prod.dist_eq] using hq'_ball)).2
      rw [Metric.mem_closedBall, ← Subtype.dist_eq]; exact hlt.le.trans hr_box_le_ρ
    have hq'_eEq : D_self.disc.extMap (euc2ProdToEuc4 (q'.1.1, 0)) = C₁.disc.extMap (euc2ProdToEuc4 (q'.2.1, w)) := by
      rw [hcore_eq_ext D_self.disc q'.1]; exact hq'_Eq
    have hpair_eq := huv_uniq (q'.1.1, q'.2.1) hq'1_cl hq'2_cl hq'_eEq
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hpair_eq)) (Subtype.ext (congrArg Prod.snd hpair_eq))
  obtain ⟨δ_d, hδ_d_pos, _, hδ_d_pw⟩ :=
    hybrid_exists_pairwise_disjoint_ball_radii hCross_fin (fun _ => 1) (fun _ => zero_lt_one)
  choose r_d ε_p hr_d_pos hr_d_le hε_p_pos hloc_spec using fun p : Q => hloc p (δ_d p) (hδ_d_pos p)
  have hr_d_pw : Pairwise (fun a b : Q => Disjoint (Metric.ball a.1 (r_d a)) (Metric.ball b.1 (r_d b))) :=
    fun a b hab => (hδ_d_pw hab).mono (Metric.ball_subset_ball (hr_d_le a)) (Metric.ball_subset_ball (hr_d_le b))
  -- Step 2: Compact complement outside `⋃ p : Q, ball p.1 (r_d p)` avoids crossings for `‖w‖ < ε_rest`.
  let K_rest : Set (ClosedD2 × ClosedD2) := univ \ (⋃ p : Q, Metric.ball p.1 (r_d p))
  have hK_rest_cpt : IsCompact K_rest :=
    isCompact_univ.diff (isOpen_iUnion fun _ => Metric.isOpen_ball)
  have hK_rest_ne : ∀ z ∈ K_rest, D_self.disc.extMap (euc2ProdToEuc4 (z.1.1, 0)) ≠
      C₁.disc.extMap (euc2ProdToEuc4 (z.2.1, 0)) := by
    intro z hz hEq
    have hzQ : z ∈ Q := by
      rw [hcore_eq_ext D_self.disc z.1, hcore_eq_ext C₁.disc z.2] at hEq
      exact hEq
    exact hz.2 (mem_iUnion.mpr ⟨⟨z, hzQ⟩, Metric.mem_ball_self (hr_d_pos ⟨z, hzQ⟩)⟩)
  obtain ⟨ε_rest, hε_rest_pos, hε_rest_spec⟩ := hybrid_compact_compl_disjoint_of_c0_small
    (F₁ := fun zv : ClosedD2 × Euc2 => D_self.disc.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
    (F₂ := fun zv : ClosedD2 × Euc2 => C₁.disc.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
    (D_self.disc.contMDiff_extMap.continuous.comp (continuous_euc2ProdToEuc4.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    (C₁.disc.contMDiff_extMap.continuous.comp (continuous_euc2ProdToEuc4.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    hK_rest_cpt hK_rest_ne
  -- Step 3: Self-DP of `D_self` avoids `discOffsetCore4D C₁ w` for `‖w‖ < ε_dpSelf`.
  let P_dp : Set M := (fun p : ClosedD2 × ClosedD2 => D_self.disc.core p.1) ''
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_self.disc.core p.1 = D_self.disc.core p.2}
  have hPdp_cpt : IsCompact P_dp := (hSelf_fin.image _).isCompact
  have hKdp_cpt : IsCompact (P_dp ×ˢ (univ : Set ClosedD2)) := hPdp_cpt.prod isCompact_univ
  have hKdp_ne : ∀ z ∈ P_dp ×ˢ (univ : Set ClosedD2),
      z.1 ≠ C₁.disc.extMap (euc2ProdToEuc4 (z.2.1, 0)) := by
    rintro ⟨m, y⟩ ⟨⟨⟨x₁, x₂⟩, ⟨hne, hEq⟩, rfl⟩, _⟩ hEq2
    rw [hcore_eq_ext C₁.disc y] at hEq2
    exact hNoTriple_self x₁ x₂ y hne hEq hEq2
  obtain ⟨ε_dpSelf, hε_dpSelf_pos, hε_dpSelf_spec⟩ := hybrid_compact_compl_disjoint_of_c0_small
    (F₁ := fun zv : M × Euc2 => zv.1)
    (F₂ := fun zv : ClosedD2 × Euc2 => C₁.disc.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
    continuous_fst
    (C₁.disc.contMDiff_extMap.continuous.comp (continuous_euc2ProdToEuc4.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    hKdp_cpt hKdp_ne
  -- Step 4: No point of `D_self` equals two distinct offset points `(y₁, w₁) ≠ (y₂, w₂)` of `C₁`.
  obtain ⟨δ_inj, ε_inj, hδ_inj_pos, hε_inj_pos, _, hinj⟩ := disc_framing_uniform_local_inj_v3 C₁.disc
  let K₃ : Set (ClosedD2 × (ClosedD2 × ClosedD2)) :=
    {z | δ_inj ≤ ‖(z.2.1 : Euc2) - (z.2.2 : Euc2)‖}
  have hK₃_cpt : IsCompact K₃ :=
    (isClosed_le continuous_const
      (((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).sub
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).norm)).isCompact
  have hε_tri_ex : ∃ ε_tri : ℝ, 0 < ε_tri ∧
      ∀ (x y₁ y₂ : ClosedD2) (w₁ w₂ : Euc2), ‖w₁‖ < ε_tri → ‖w₂‖ < ε_tri →
        δ_inj ≤ ‖(y₁ : Euc2) - (y₂ : Euc2)‖ →
        D_self.disc.core x = discOffsetCore4D C₁.disc w₁ y₁.1 →
        D_self.disc.core x ≠ discOffsetCore4D C₁.disc w₂ y₂.1 := by
    by_cases hne3 : K₃.Nonempty
    · let g : ClosedD2 × (ClosedD2 × ClosedD2) → ℝ := fun z =>
        max (dist (D_self.disc.core z.1) (C₁.disc.core z.2.1))
            (dist (D_self.disc.core z.1) (C₁.disc.core z.2.2))
      have hg_cont : Continuous g :=
        ((D_self.disc.core.continuous.comp continuous_fst).dist
          (C₁.disc.core.continuous.comp (continuous_fst.comp continuous_snd))).max
        ((D_self.disc.core.continuous.comp continuous_fst).dist
          (C₁.disc.core.continuous.comp (continuous_snd.comp continuous_snd)))
      obtain ⟨z₀, hz₀K, hz₀_min⟩ := hK₃_cpt.exists_isMinOn hne3 hg_cont.continuousOn
      have hg_pos : 0 < g z₀ := by
        by_contra hle
        have hle0 : g z₀ ≤ 0 := not_lt.mp hle
        have h1 : dist (D_self.disc.core z₀.1) (C₁.disc.core z₀.2.1) = 0 :=
          le_antisymm ((le_max_left _ _).trans hle0) dist_nonneg
        have h2 : dist (D_self.disc.core z₀.1) (C₁.disc.core z₀.2.2) = 0 :=
          le_antisymm ((le_max_right _ _).trans hle0) dist_nonneg
        have he1 : D_self.disc.core z₀.1 = C₁.disc.core z₀.2.1 := dist_eq_zero.mp h1
        have he2 : D_self.disc.core z₀.1 = C₁.disc.core z₀.2.2 := dist_eq_zero.mp h2
        have hyne : z₀.2.1 ≠ z₀.2.2 := fun h => by
          have hge : δ_inj ≤ ‖(z₀.2.1 : Euc2) - (z₀.2.2 : Euc2)‖ := hz₀K
          rw [h, sub_self, norm_zero] at hge; linarith
        exact hNoTriple_C z₀.1 z₀.2.1 z₀.2.2 hyne (he1.symm.trans he2) he1.symm
      set m : ℝ := g z₀
      -- Uniform continuity of `C₁.extMap` on compact `ClosedD2 × ClosedD2`:
      have huc : ∀ y : ClosedD2, ∃ U : Set ClosedD2, IsOpen U ∧ y ∈ U ∧ ∃ r : ℝ, 0 < r ∧
          ∀ y' ∈ U, ∀ w : Euc2, ‖w‖ < r → dist (discOffsetCore4D C₁.disc w y'.1) (C₁.disc.core y') < m / 2 := by
        intro y
        have hc : ContinuousAt (fun p : ClosedD2 × Euc2 =>
            dist (discOffsetCore4D C₁.disc p.2 p.1.1) (C₁.disc.core p.1)) (y, 0) :=
          ((C₁.disc.contMDiff_extMap.continuous.comp (continuous_euc2ProdToEuc4.comp
            ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))).dist
            (C₁.disc.core.continuous.comp continuous_fst)).continuousAt
        have hv : {p : ClosedD2 × Euc2 | dist (discOffsetCore4D C₁.disc p.2 p.1.1) (C₁.disc.core p.1) < m / 2} ∈ 𝓝 (y, (0 : Euc2)) :=
          hc.preimage_mem_nhds (Iio_mem_nhds (by
            change dist (C₁.disc.extMap (euc2ProdToEuc4 (y.1, 0))) (C₁.disc.core y) < m / 2
            rw [hcore_eq_ext C₁.disc y, dist_self]; positivity))
        rw [nhds_prod_eq] at hv
        obtain ⟨U, hU, V, hV, hsub⟩ := Filter.mem_prod_iff.mp hv
        obtain ⟨W, hW_sub, hW_open, hyW⟩ := _root_.mem_nhds_iff.mp hU
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hV
        exact ⟨W, hW_open, hyW, r, hr_pos, fun y' hy' w hw =>
          hsub (Set.mk_mem_prod (hW_sub hy') (hr_sub (mem_ball_zero_iff.mpr hw)))⟩
      choose U hU_o hyU r hr_pos hr_spec using huc
      obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover U hU_o (fun y _ => mem_iUnion.mpr ⟨y, hyU y⟩)
      have ht_ne : t.Nonempty := by
        rcases mem_iUnion₂.mp (ht_cov (mem_univ (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2))) with ⟨y, hyt, _⟩
        exact ⟨y, hyt⟩
      let ε_tri : ℝ := t.inf' ht_ne r
      have hε_tri_pos : 0 < ε_tri := (Finset.lt_inf'_iff ht_ne).mpr fun y _ => hr_pos y
      refine ⟨ε_tri, hε_tri_pos, fun x y₁ y₂ w₁ w₂ hw₁ hw₂ hδ hEq1 hEq2 => ?_⟩
      have hd1 : dist (discOffsetCore4D C₁.disc w₁ y₁.1) (C₁.disc.core y₁) < m / 2 := by
        rcases mem_iUnion₂.mp (ht_cov (mem_univ y₁)) with ⟨y, hyt, hy'⟩
        exact hr_spec y y₁ hy' w₁ (lt_of_lt_of_le hw₁ (Finset.inf'_le _ hyt))
      have hd2 : dist (discOffsetCore4D C₁.disc w₂ y₂.1) (C₁.disc.core y₂) < m / 2 := by
        rcases mem_iUnion₂.mp (ht_cov (mem_univ y₂)) with ⟨y, hyt, hy'⟩
        exact hr_spec y y₂ hy' w₂ (lt_of_lt_of_le hw₂ (Finset.inf'_le _ hyt))
      have hmin : m ≤ g (x, (y₁, y₂)) := hz₀_min hδ
      rw [← hEq1] at hd1; rw [← hEq2] at hd2
      have hmax : g (x, (y₁, y₂)) < m / 2 := max_lt hd1 hd2
      linarith
    · exact ⟨1, zero_lt_one, fun x y₁ y₂ _ _ _ _ hδ _ _ => hne3 ⟨(x, (y₁, y₂)), hδ⟩⟩
  obtain ⟨ε_tri, hε_tri_pos, hε_tri_spec⟩ := hε_tri_ex
  -- Step 5: Combine all bounds into one `ε ∈ (0, 1/4]`.
  let _ : Fintype Q := hCross_fin.fintype
  let ε_base : ℝ := min (min (1 / 4) ε_rest) (min ε_dpSelf (min ε_inj ε_tri))
  have hε_base_pos : 0 < ε_base :=
    lt_min (lt_min (by norm_num) hε_rest_pos) (lt_min hε_dpSelf_pos (lt_min hε_inj_pos hε_tri_pos))
  let ε : ℝ := Finset.univ.fold min ε_base ε_p
  obtain ⟨hε_pos, hε_le_base, hε_le_p⟩ := hybrid_finset_fold_min_spec ε_base ε_p hε_base_pos hε_p_pos
  have hε_le_4 : ε ≤ 1 / 4 := hε_le_base.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε_le_rest : ε ≤ ε_rest := hε_le_base.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε_le_dpSelf : ε ≤ ε_dpSelf := hε_le_base.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_le_inj : ε ≤ ε_inj :=
    hε_le_base.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε_le_tri : ε ≤ ε_tri :=
    hε_le_base.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨ε, hε_pos, hε_le_4, ?_, ?_, ?_⟩
  · intro w hw
    let Q' : Set (ClosedD2 × ClosedD2) := {p | D_self.disc.core p.1 = discOffsetCore4D C₁.disc w p.2.1}
    have hcov : Q' ⊆ ⋃ p : Q, Metric.ball p.1 (r_d p) := by
      intro q hq
      by_contra hnot
      have hEq' : D_self.disc.extMap (euc2ProdToEuc4 (q.1.1, 0)) = C₁.disc.extMap (euc2ProdToEuc4 (q.2.1, w)) := by
        rw [hcore_eq_ext D_self.disc q.1]; exact hq
      exact hε_rest_spec q ⟨trivial, hnot⟩ 0 w (by simpa using hε_rest_pos) (hw.trans_le hε_le_rest) hEq'
    refine hybrid_equiv_of_local_unique_boxes
      (sgn := fun p : ClosedD2 × ClosedD2 =>
        manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D C₁.disc) p.1.1 p.2.1)
      (sgn' := fun p : ClosedD2 × ClosedD2 =>
        manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discOffsetCore4D C₁.disc w) p.1.1 p.2.1)
      (fun p : Q => Metric.ball p.1 (r_d p)) hr_d_pw hcov fun p => ?_
    exact hloc_spec p w (hw.trans_le (hε_le_p p))
  · intro x₁ x₂ y w hw hne hEq hEq2
    exact hε_dpSelf_spec (D_self.disc.core x₁, y) ⟨⟨(x₁, x₂), ⟨hne, hEq⟩, rfl⟩, trivial⟩ 0 w
      (by simpa using hε_dpSelf_pos) (hw.trans_le hε_le_dpSelf) hEq2
  · intro x y₁ y₂ w₁ w₂ hw₁ hw₂ hne hEq1 hEq2
    by_cases hδ : δ_inj ≤ ‖(y₁ : Euc2) - (y₂ : Euc2)‖
    · exact hε_tri_spec x y₁ y₂ w₁ w₂ (hw₁.trans_le hε_le_tri) (hw₂.trans_le hε_le_tri) hδ hEq1 hEq2
    · exact hinj y₁ y₂ w₁ w₂ (not_le.mp hδ) (hw₁.trans_le hε_le_inj) (hw₂.trans_le hε_le_inj) hne
        (hEq1.symm.trans hEq2)

/-! ## Part 5 — One-Sided Relative Genericity of `K_A` Against Fixed `D_self_std` -/

/-- Perturbs `K_A : SmoothCap4D b_KA` strictly inside `range K_A.disc.framing` (leaving
`D_self` completely untouched!) so that `K_A'` is self-transverse, finite, self-triple-free,
avoids a finite point set `Z_extra` (such as `p_hit`) and all self-DPs of `D_self`, and is
jointly transverse, finite, and jointly triple-free against `D_self`! -/
theorem hybrid_make_KA_generic_vs_self
    (orient : SmoothOrientation4D M) {K : Set M} {b_self b_KA : FramedDiskBoundary M K}
    (D_self : SmoothCap4D b_self)
    (hSelf_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_self.disc.core p.1 = D_self.disc.core p.2}.Finite)
    (hSelf_disj_bKA : Disjoint (range D_self.disc.core ∪ range b_self.map) (range b_KA.map))
    (K_A : SmoothCap4D b_KA)
    (hKA_disj_bSelf : Disjoint (range K_A.disc.framing) (range b_self.map))
    (hKA_sign : ∀ x y : ClosedD2, x ≠ y → K_A.disc.core x = K_A.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D K_A.disc) (discCoreMap4D K_A.disc) x.1 y.1 ≠ 0)
    (Z_extra : Set M) (hZex_fin : Z_extra.Finite) (hZex_bdy : Disjoint Z_extra (range b_KA.map)) :
    ∃ K_A' : SmoothCap4D b_KA,
      range K_A'.disc.framing ⊆ range K_A.disc.framing ∧
      K_A'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        K_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      Disjoint (range K_A'.disc.core) Z_extra ∧
      (∀ x y : ClosedD2, x ≠ y → K_A'.disc.core x = K_A'.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D K_A'.disc) (discCoreMap4D K_A'.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ K_A'.disc.core p.1 = K_A'.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        K_A'.disc.core x = K_A'.disc.core y → K_A'.disc.core x ≠ K_A'.disc.core z) ∧
      (∀ x y : ClosedD2, D_self.disc.core x = K_A'.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D K_A'.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | D_self.disc.core p.1 = K_A'.disc.core p.2}.Finite ∧
      (∀ x₁ x₂ y : ClosedD2, x₁ ≠ x₂ → D_self.disc.core x₁ = D_self.disc.core x₂ →
        D_self.disc.core x₁ ≠ K_A'.disc.core y) ∧
      (∀ x y₁ y₂ : ClosedD2, y₁ ≠ y₂ → K_A'.disc.core y₁ = K_A'.disc.core y₂ →
        K_A'.disc.core y₁ ≠ D_self.disc.core x) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  -- Thin `D_self` off `range b_KA.map` without changing `D_self`'s core map!
  have hbKA_closed : IsClosed (range b_KA.map) := (isCompact_range b_KA.isEmbedding.continuous).isClosed
  obtain ⟨D_self_t, hDst_open, _, _, hDst_coreMap, hDst_coreEq, _⟩ :=
    D_self.exists_thinning_into_open hbKA_closed.isOpen_compl
      (fun x hx hmem => Set.disjoint_left.mp hSelf_disj_bKA hx hmem)
  have hDst_disj_bKA : Disjoint (range D_self_t.disc.framing) (range b_KA.map) :=
    Set.disjoint_left.mpr fun _ hx hmem => hDst_open hx hmem
  -- Forbidden finite point set: `Z_extra ∪ {self-DPs of D_self}`!
  let Z_selfDP : Set M := (fun p : ClosedD2 × ClosedD2 => D_self.disc.core p.1) ''
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_self.disc.core p.1 = D_self.disc.core p.2}
  let Z : Set M := Z_extra ∪ Z_selfDP
  have hZ_fin : Z.Finite := hZex_fin.union (hSelf_fin.image _)
  have hZ_bdy : Disjoint Z (range b_KA.map) :=
    hZex_bdy.union_left (Set.disjoint_left.mpr fun _ ⟨p, _, hpEq⟩ hmem =>
      Set.disjoint_left.mp hSelf_disj_bKA (Or.inl ⟨p.1, hpEq⟩) hmem)
  have hKA_open : ∀ x y : ClosedD2, x ≠ y → K_A.disc.core x = K_A.disc.core y →
      ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1 := by
    suffices hs : ∀ a c : ClosedD2, a ≠ c → K_A.disc.core a = K_A.disc.core c → ‖(a : Euc2)‖ < 1 from
      fun x y hxy hEq => ⟨hs x y hxy hEq, hs y x hxy.symm hEq.symm⟩
    intro a c hac hEq
    by_contra h
    have ha : ‖(a : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp a.2) (le_of_not_gt h)
    exact hac (Subtype.ext (K_A.zeroSheetPush_boundary_unique ha c.2
      ((K_A.zeroSheetPush_eq_core a).trans (hEq.trans (K_A.zeroSheetPush_eq_core c).symm))).symm)
  let S0 : Fin 0 → CInfFramedSphere M K := Fin.elim0
  let bE : Fin 1 → FramedDiskBoundary M K := fun _ => b_self
  let E : ∀ i : Fin 1, CInfFramedDisc (bE i) := fun _ => D_self_t.disc
  have hKA_int : Disjoint (K_A.disc.framing '' handleInterior) (range b_KA.map) :=
    K_A.open_disj_bdy.mono_left (image_mono fun _ h => h.1)
  obtain ⟨D₂, hD₂sub, hD₂int, hD₂bij, hD₂open, hD₂Z, ⟨e₂, he₂⟩, _, hD₂pair⟩ :=
    disc_make_transverse_to_discs_and_avoid orient orient.chartSign_locallyConstant S0 E
      hZ_fin hZ_bdy (fun l => Fin.elim0 l) (fun _ => hDst_disj_bKA)
      K_A.disc K_A.bij_fderiv hKA_int (fun _ => hKA_disj_bSelf) hKA_open hKA_sign (fun l => Fin.elim0 l)
  have hD₂self : ∀ x y : ClosedD2, x ≠ y → D₂.core x = D₂.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D₂) (discCoreMap4D D₂) x.1 y.1 ≠ 0 := by
    intro x y hne hEq
    let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D₂.core p.1 = D₂.core p.2} := ⟨(x, y), hne, hEq⟩
    have h := he₂ (e₂.symm q)
    rw [Equiv.apply_symm_apply] at h
    change manifoldTransverseSign4D orient (discCoreMap4D D₂) (discCoreMap4D D₂) x.1 y.1 = _ at h
    rw [h]
    exact hKA_sign _ _ (e₂.symm q).2.1 (e₂.symm q).2.2
  obtain ⟨D₃, hD₃sub, hD₃int, hD₃bij, hD₃open, hD₃Z, ⟨e₃, he₃⟩, _, hD₃pairEq, hD₃no3, _, hD₃noE⟩ :=
    disc_eliminate_bad_self_dp orient orient.chartSign_locallyConstant S0 E hZ_fin
      (fun l => Fin.elim0 l) (fun _ => hDst_disj_bKA) D₂ hD₂bij (hKA_int.mono_left hD₂int)
      (fun _ => hKA_disj_bSelf.mono_left hD₂sub) hD₂open hD₂Z hD₂self (fun l => Fin.elim0 l) hD₂pair
  have hD₃self : ∀ x y : ClosedD2, x ≠ y → D₃.core x = D₃.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D₃) (discCoreMap4D D₃) x.1 y.1 ≠ 0 := by
    intro x y hne hEq
    let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D₃.core p.1 = D₃.core p.2} := ⟨(x, y), hne, hEq⟩
    have h := he₃ (e₃.symm q)
    rw [Equiv.apply_symm_apply] at h
    change manifoldTransverseSign4D orient (discCoreMap4D D₃) (discCoreMap4D D₃) x.1 y.1 = _ at h
    rw [h]
    exact hD₂self _ _ (e₃.symm q).2.1 (e₃.symm q).2.2
  have hD₃pair : ∀ x y : ClosedD2, D₃.core x = D_self_t.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D₃) (discCoreMap4D D_self_t.disc) x.1 y.1 ≠ 0 := by
    intro x y hEq
    obtain ⟨e, he⟩ := hD₃pairEq 0
    let q : {p : ClosedD2 × ClosedD2 | D₃.core p.1 = (E 0).core p.2} := ⟨(x, y), hEq⟩
    have h := he (e.symm q)
    rw [Equiv.apply_symm_apply] at h
    change manifoldTransverseSign4D orient (discCoreMap4D D₃) (discCoreMap4D D_self_t.disc) x.1 y.1 = _ at h
    rw [h]
    exact hD₂pair 0 _ _ (e.symm q).2
  obtain ⟨R, hRsub, hRopen, hRbij, _, hRzero, hRcore⟩ := D₃.exists_coreFixed_strictNormalThinning hD₃bij
  have hR_open_sub : R.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      K_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
    hRopen.trans (hD₃int.trans (hD₂int.trans (image_mono fun _ h => h.1)))
  let K_A' : SmoothCap4D b_KA := ⟨R, hRbij, K_A.open_disj_bdy.mono_left hR_open_sub⟩
  have hR_rng_sub : range K_A'.disc.framing ⊆ range K_A.disc.framing :=
    hRsub.trans (hD₃sub.trans hD₂sub)
  have hR_core_eq : ∀ u : ClosedD2, K_A'.disc.core u = D₃.core u := hRcore
  have hR_coreMap : discCoreMap4D K_A'.disc = discCoreMap4D D₃ := hRzero
  have hR_self_tr : ∀ x y : ClosedD2, x ≠ y → K_A'.disc.core x = K_A'.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D K_A'.disc) (discCoreMap4D K_A'.disc) x.1 y.1 ≠ 0 := by
    intro x y hxy hEq; rw [hR_coreMap]; rw [hR_core_eq, hR_core_eq] at hEq; exact hD₃self x y hxy hEq
  have hR_self_open : ∀ x y : ClosedD2, x ≠ y → K_A'.disc.core x = K_A'.disc.core y →
      ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1 := by
    intro x y hxy hEq; rw [hR_core_eq, hR_core_eq] at hEq; exact hD₃open x y hxy hEq
  have hR_self_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ K_A'.disc.core p.1 = K_A'.disc.core p.2}.Finite :=
    (disc_pert_transverse_stability_self orient orient.chartSign_locallyConstant R hRbij hR_self_open hR_self_tr).1
  have hR_pair_open : ∀ x y : ClosedD2, K_A'.disc.core x = D_self_t.disc.core y →
      ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1 := by
    intro x y hEq
    constructor
    · refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp x.2) fun hx1 => ?_
      let p : attachingRegion := ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hx1⟩
      exact Set.disjoint_left.mp hDst_disj_bKA (D_self_t.disc.range_core_subset ⟨y, rfl⟩)
        ⟨p, (K_A'.disc.agrees_boundary p).symm.trans hEq⟩
    · refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp y.2) fun hy1 => ?_
      let p : attachingRegion := ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hy1⟩
      exact Set.disjoint_left.mp (hKA_disj_bSelf.mono_left hR_rng_sub)
        (K_A'.disc.range_core_subset ⟨x, rfl⟩) ⟨p, (D_self_t.disc.agrees_boundary p).symm.trans hEq.symm⟩
  have hR_pair_tr_rev : ∀ x y : ClosedD2, K_A'.disc.core x = D_self_t.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D K_A'.disc) (discCoreMap4D D_self_t.disc) x.1 y.1 ≠ 0 := by
    intro x y hEq; rw [hR_coreMap]; rw [hR_core_eq] at hEq; exact hD₃pair x y hEq
  have hR_pair_fin_rev :=
    (disc_pert_transverse_stability_disc orient orient.chartSign_locallyConstant R hRbij D_self_t.disc hR_pair_open hR_pair_tr_rev).1
  refine ⟨K_A', hR_rng_sub, hR_open_sub, ?_, hR_self_tr, hR_self_fin, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ hxZ
    exact Set.disjoint_left.mp hD₃Z ⟨u, (hR_core_eq u).symm⟩ (Or.inl hxZ)
  · intro x y z hxy hxz hyz hEq
    rw [hR_core_eq x, hR_core_eq y] at hEq
    rw [hR_core_eq x, hR_core_eq z]
    exact hD₃no3 x y z hxy hxz hyz hEq
  · intro x y hEq
    have hEq' : discCoreMap4D D_self.disc x.1 = discCoreMap4D K_A'.disc y.1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq
    rw [← manifoldTransverseSign4D_swap orient hEq', ← hDst_coreMap]
    exact hR_pair_tr_rev y x (hEq.symm.trans (hDst_coreEq x).symm)
  · refine (hR_pair_fin_rev.image Prod.swap).subset ?_
    rintro ⟨x, y⟩ hEq
    exact ⟨(y, x), hEq.symm.trans (hDst_coreEq x).symm, rfl⟩
  · intro x₁ x₂ y hne hEq hEq2
    exact Set.disjoint_left.mp hD₃Z ⟨y, (hR_core_eq y).symm.trans hEq2.symm⟩
      (Or.inr ⟨(x₁, x₂), ⟨hne, hEq⟩, rfl⟩)
  · intro x y₁ y₂ hne hEq hEq2
    rw [hR_core_eq y₁, hR_core_eq y₂] at hEq
    rw [hR_core_eq y₁, ← hDst_coreEq x] at hEq2
    exact hD₃noE 0 y₁ y₂ x hne hEq hEq2

end HybridCrossOffset

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.hybrid_parallelOffset_selfDP_collision_obstruction
#print axioms Poincare4DModern.Core.hybrid_exists_collar_inj_and_disj_half
#print axioms Poincare4DModern.Core.hybrid_cross_parallelOffset_signs
#print axioms Poincare4DModern.Core.hybrid_make_KA_generic_vs_self
