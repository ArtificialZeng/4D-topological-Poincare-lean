import Submission.P4D.Port436
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Compactness.Compact

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Starlike Sets and the Starlike Shrinking Lemma

This module formalizes Chapter 9 of Behrens–Kalmar–Kim–Powell–Ray (2021),
*The Disc Embedding Theorem* (BKKPR), specifically:

* **Definition 9.4 & Example 9.5**: Starlike sets `IsStarlikeAt`, `IsStarlike`, the radial
  function `starlikeRadius`, its upper semicontinuity `upperSemicontinuous_starlikeRadius`,
  and the radial representation `eq_starlikeRadius_repr`.
* **Proposition 9.6**: Continuous interpolation between upper and lower semicontinuous functions
  on a compact metric space (`exists_continuous_between_usc_lsc`) and approximation of a
  starlike set by a starlike ball (`starlikeBall`, `exists_starlikeBall_between`).
* **Lemmas 9.12 & 9.13 (= Meier–Orson–Ray 2023, Lemma 3.1)**: The Starlike Shrinking Lemma
  on Euclidean space (`starlike_shrinking_lemma`) and on the closed unit ball
  (`starlike_shrinking_lemma_closedBall`).
-/

set_option autoImplicit false

open scoped Topology BigOperators

namespace Poincare4DModern.Decomposition

/-! ## Section 1: Ambient Euclidean spaces and radial coordinates -/

/-- Ambient `n`-dimensional Euclidean space `ℝⁿ`. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The closed unit ball `Dⁿ ⊆ ℝⁿ`. -/
abbrev ClosedUnitBall (n : ℕ) : Set (Euc n) := Metric.closedBall (0 : Euc n) 1

/-- The open unit ball `int(Dⁿ) ⊆ ℝⁿ`. -/
abbrev OpenUnitBall (n : ℕ) : Set (Euc n) := Metric.ball (0 : Euc n) 1

/-- The unit sphere `Sⁿ⁻¹ ⊆ ℝⁿ`. -/
abbrev UnitSphere (n : ℕ) : Set (Euc n) := Metric.sphere (0 : Euc n) 1

instance instCompactSpaceUnitSphere (n : ℕ) : CompactSpace (UnitSphere n) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc n) 1)

lemma norm_unitSphere {n : ℕ} (ξ : UnitSphere n) : ‖(ξ : Euc n)‖ = 1 := by
  have h := ξ.2
  simp only [UnitSphere, Metric.mem_sphere, dist_zero_right] at h
  exact h

lemma unitSphere_ne_zero {n : ℕ} (ξ : UnitSphere n) : (ξ : Euc n) ≠ 0 := by
  intro h
  have h1 := norm_unitSphere ξ
  simp [h] at h1

lemma norm_add_smul_sub {n : ℕ} (O : Euc n) (t : ℝ) (ξ : UnitSphere n) :
    ‖(O + t • (ξ : Euc n)) - O‖ = |t| := by
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_unitSphere, mul_one]

lemma dist_add_smul_eq {n : ℕ} (O : Euc n) (s t : ℝ) (ξ : UnitSphere n) :
    dist (O + s • (ξ : Euc n)) (O + t • (ξ : Euc n)) = |s - t| := by
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
    norm_unitSphere, mul_one]

/-- The unit direction vector from `O` to `x` (when `x ≠ O`). -/
noncomputable def unitDir {n : ℕ} (O x : Euc n) (hx : x ≠ O) : UnitSphere n :=
  ⟨‖x - O‖⁻¹ • (x - O), by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))⟩

lemma unitDir_spec {n : ℕ} (O x : Euc n) (hx : x ≠ O) :
    O + ‖x - O‖ • (unitDir O x hx : Euc n) = x := by
  simp only [unitDir, smul_smul]
  rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)), one_smul, add_sub_cancel]

lemma unitDir_add_smul {n : ℕ} (O : Euc n) {t : ℝ} (ht : 0 < t) (ξ : UnitSphere n)
    (hx : O + t • (ξ : Euc n) ≠ O) :
    unitDir O (O + t • (ξ : Euc n)) hx = ξ := by
  apply Subtype.ext
  change ‖(O + t • (ξ : Euc n)) - O‖⁻¹ • ((O + t • (ξ : Euc n)) - O) = (ξ : Euc n)
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht, norm_unitSphere, mul_one,
    smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

lemma add_smul_ne_center {n : ℕ} (O : Euc n) {t : ℝ} (ht : 0 < t) (ξ : UnitSphere n) :
    O + t • (ξ : Euc n) ≠ O := by
  intro h
  have h1 : t • (ξ : Euc n) = 0 := by simpa using congrArg (· - O) h
  rcases smul_eq_zero.mp h1 with rfl | hξ
  · exact ht.ne' rfl
  · exact unitSphere_ne_zero ξ hξ

lemma nonempty_unitSphere_of_pos {n : ℕ} (hn : 0 < n) : Nonempty (UnitSphere n) := by
  refine ⟨⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), ?_⟩⟩
  rw [Metric.mem_sphere, dist_zero_right]
  simp [EuclideanSpace.single, PiLp.norm_single]

lemma continuousOn_unitDir_val {n : ℕ} (O : Euc n) :
    ContinuousOn (fun x : Euc n => ‖x - O‖⁻¹ • (x - O)) ({O}ᶜ) := by
  have hsub : Continuous (fun x : Euc n => x - O) := continuous_id.sub continuous_const
  have hinv : ContinuousOn (fun x : Euc n => ‖x - O‖⁻¹) ({O}ᶜ) :=
    hsub.norm.continuousOn.inv₀ fun x hx => norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  exact hinv.smul hsub.continuousOn

/-! ## Section 2: Starlike sets and upper semicontinuity of `starlikeRadius` -/

/-- BKKPR Definition 9.4: `E ⊆ int(Dⁿ)` is starlike with respect to `O ∈ E` if `E` is compact,
contained in the open unit ball, contains `O`, and contains every line segment from `O` to `x ∈ E`. -/
def IsStarlikeAt {n : ℕ} (O : Euc n) (E : Set (Euc n)) : Prop :=
  IsCompact E ∧ E ⊆ OpenUnitBall n ∧ O ∈ E ∧
    ∀ x ∈ E, ∀ t ∈ Set.Icc (0 : ℝ) 1, O + t • (x - O) ∈ E

/-- BKKPR Definition 9.4: `E` is starlike if it is starlike with respect to some center `O`. -/
def IsStarlike {n : ℕ} (E : Set (Euc n)) : Prop :=
  ∃ O, IsStarlikeAt O E

/-- BKKPR Example 9.5: the radial function `λ : Sⁿ⁻¹ → [0, ∞)` of a set `E` centered at `O`. -/
noncomputable def starlikeRadius {n : ℕ} (O : Euc n) (E : Set (Euc n)) (ξ : UnitSphere n) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ O + t • (ξ : Euc n) ∈ E}

lemma raySet_nonempty {n : ℕ} {O : Euc n} {E : Set (Euc n)}
    (hE : IsStarlikeAt O E) (ξ : UnitSphere n) :
    {t : ℝ | 0 ≤ t ∧ O + t • (ξ : Euc n) ∈ E}.Nonempty :=
  ⟨0, le_rfl, by simpa using hE.2.2.1⟩

lemma raySet_bddAbove {n : ℕ} {O : Euc n} {E : Set (Euc n)}
    (hE : IsStarlikeAt O E) (ξ : UnitSphere n) :
    BddAbove {t : ℝ | 0 ≤ t ∧ O + t • (ξ : Euc n) ∈ E} := by
  refine ⟨2, ?_⟩
  rintro t ⟨ht0, htE⟩
  have hO : ‖O‖ < 1 := by
    simpa [OpenUnitBall, Metric.mem_ball, dist_zero_right] using hE.2.1 hE.2.2.1
  have hx : ‖O + t • (ξ : Euc n)‖ < 1 := by
    simpa [OpenUnitBall, Metric.mem_ball, dist_zero_right] using hE.2.1 htE
  have h1 : t = ‖(O + t • (ξ : Euc n)) - O‖ := by
    rw [norm_add_smul_sub, abs_of_nonneg ht0]
  have h2 : ‖(O + t • (ξ : Euc n)) - O‖ ≤ ‖O + t • (ξ : Euc n)‖ + ‖O‖ := norm_sub_le _ _
  linarith

lemma raySet_isClosed {n : ℕ} {O : Euc n} {E : Set (Euc n)}
    (hE : IsStarlikeAt O E) (ξ : UnitSphere n) :
    IsClosed {t : ℝ | 0 ≤ t ∧ O + t • (ξ : Euc n) ∈ E} := by
  have h1 : IsClosed {t : ℝ | 0 ≤ t} := isClosed_Ici
  have h2 : IsClosed {t : ℝ | O + t • (ξ : Euc n) ∈ E} :=
    hE.1.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const))
  exact h1.inter h2

lemma starlikeRadius_nonneg {n : ℕ} {O : Euc n} {E : Set (Euc n)}
    (hE : IsStarlikeAt O E) (ξ : UnitSphere n) :
    0 ≤ starlikeRadius O E ξ :=
  le_csSup (raySet_bddAbove hE ξ) ⟨le_rfl, by simpa using hE.2.2.1⟩

lemma add_starlikeRadius_smul_mem {n : ℕ} {O : Euc n} {E : Set (Euc n)}
    (hE : IsStarlikeAt O E) (ξ : UnitSphere n) :
    O + starlikeRadius O E ξ • (ξ : Euc n) ∈ E :=
  ((raySet_isClosed hE ξ).csSup_mem (raySet_nonempty hE ξ) (raySet_bddAbove hE ξ)).2

lemma starlikeRadius_lt_two {n : ℕ} {O : Euc n} {E : Set (Euc n)}
    (hE : IsStarlikeAt O E) (ξ : UnitSphere n) :
    starlikeRadius O E ξ < 2 := by
  have hO : ‖O‖ < 1 := by
    simpa [OpenUnitBall, Metric.mem_ball, dist_zero_right] using hE.2.1 hE.2.2.1
  have hx : ‖O + starlikeRadius O E ξ • (ξ : Euc n)‖ < 1 := by
    simpa [OpenUnitBall, Metric.mem_ball, dist_zero_right] using
      hE.2.1 (add_starlikeRadius_smul_mem hE ξ)
  have h1 : starlikeRadius O E ξ = ‖(O + starlikeRadius O E ξ • (ξ : Euc n)) - O‖ := by
    rw [norm_add_smul_sub, abs_of_nonneg (starlikeRadius_nonneg hE ξ)]
  have h2 : ‖(O + starlikeRadius O E ξ • (ξ : Euc n)) - O‖ ≤
      ‖O + starlikeRadius O E ξ • (ξ : Euc n)‖ + ‖O‖ := norm_sub_le _ _
  linarith

lemma mem_of_le_starlikeRadius {n : ℕ} {O : Euc n} {E : Set (Euc n)}
    (hE : IsStarlikeAt O E) {ξ : UnitSphere n} {t : ℝ}
    (ht0 : 0 ≤ t) (htr : t ≤ starlikeRadius O E ξ) :
    O + t • (ξ : Euc n) ∈ E := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simpa using hE.2.2.1
  · have hr_pos : 0 < starlikeRadius O E ξ := lt_of_lt_of_le ht_pos htr
    have hmem := hE.2.2.2 (O + starlikeRadius O E ξ • (ξ : Euc n))
      (add_starlikeRadius_smul_mem hE ξ) (t / starlikeRadius O E ξ)
      ⟨div_nonneg ht0 hr_pos.le, (div_le_one hr_pos).mpr htr⟩
    have heq : O + (t / starlikeRadius O E ξ) • ((O + starlikeRadius O E ξ • (ξ : Euc n)) - O) =
        O + t • (ξ : Euc n) := by
      rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hr_pos.ne']
    rwa [heq] at hmem

lemma le_starlikeRadius_iff {n : ℕ} {O : Euc n} {E : Set (Euc n)}
    (hE : IsStarlikeAt O E) {ξ : UnitSphere n} {a : ℝ} (ha : 0 ≤ a) :
    a ≤ starlikeRadius O E ξ ↔ O + a • (ξ : Euc n) ∈ E :=
  ⟨fun h => mem_of_le_starlikeRadius hE ha h,
   fun h => le_csSup (raySet_bddAbove hE ξ) ⟨ha, h⟩⟩

/-- BKKPR Example 9.5: For a starlike set `E` centered at `O`, the radial function
`starlikeRadius O E : Sⁿ⁻¹ → ℝ` is upper semicontinuous. -/
theorem upperSemicontinuous_starlikeRadius {n : ℕ} {O : Euc n} {E : Set (Euc n)}
    (hE : IsStarlikeAt O E) :
    UpperSemicontinuous (starlikeRadius O E) := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro a
  have hcompl : (starlikeRadius O E ⁻¹' Set.Iio a)ᶜ = {ξ : UnitSphere n | a ≤ starlikeRadius O E ξ} := by
    ext ξ
    simp [not_lt]
  rw [← isClosed_compl_iff, hcompl]
  by_cases ha : 0 ≤ a
  · have heq : {ξ : UnitSphere n | a ≤ starlikeRadius O E ξ} =
        (fun ξ : UnitSphere n => O + a • (ξ : Euc n)) ⁻¹' E := by
      ext ξ
      exact le_starlikeRadius_iff hE ha
    rw [heq]
    have hmap : Continuous (fun ξ : UnitSphere n => O + a • (ξ : Euc n)) :=
      continuous_const.add ((continuous_const (y := a)).smul continuous_subtype_val)
    exact hE.1.isClosed.preimage hmap
  · have heq : {ξ : UnitSphere n | a ≤ starlikeRadius O E ξ} = Set.univ := by
      ext ξ
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact le_trans (le_of_not_ge ha) (starlikeRadius_nonneg hE ξ)
    rw [heq]
    exact isClosed_univ

/-- Exact radial representation of a starlike set (works uniformly for all `n : ℕ`, including `n = 0`). -/
theorem eq_starlikeRadius_repr {n : ℕ} {O : Euc n} {E : Set (Euc n)}
    (hE : IsStarlikeAt O E) :
    E = {O} ∪ {x | ∃ (ξ : UnitSphere n) (t : ℝ),
      0 ≤ t ∧ t ≤ starlikeRadius O E ξ ∧ x = O + t • (ξ : Euc n)} := by
  ext x
  constructor
  · intro hx
    by_cases hxO : x = O
    · exact Or.inl hxO
    · right
      refine ⟨unitDir O x hxO, ‖x - O‖, norm_nonneg _, ?_, (unitDir_spec O x hxO).symm⟩
      rw [le_starlikeRadius_iff hE (norm_nonneg _), unitDir_spec]
      exact hx
  · rintro (rfl | ⟨ξ, t, ht0, htr, rfl⟩)
    · exact hE.2.2.1
    · exact mem_of_le_starlikeRadius hE ht0 htr

/-! ## Section 3: Semicontinuous interpolation and starlike balls (BKKPR Prop 9.6) -/

/-- BKKPR Proposition 9.6 (abstract separation lemma): On a compact metric space `S`,
between any upper semicontinuous `f` and lower semicontinuous `g` with `f < g`,
there exists a continuous function `r` with `f < r < g`. -/
theorem exists_continuous_between_usc_lsc {S : Type*} [MetricSpace S] [CompactSpace S]
    {f g : S → ℝ} (hf : UpperSemicontinuous f) (hg : LowerSemicontinuous g)
    (hfg : ∀ s, f s < g s) :
    ∃ r : S → ℝ, Continuous r ∧ ∀ s, f s < r s ∧ r s < g s := by
  by_cases hS : IsEmpty S
  · exact ⟨fun s => isEmptyElim s, continuous_of_discreteTopology, fun s => isEmptyElim s⟩
  let c : S → ℝ := fun s => (f s + g s) / 2
  have hfc : ∀ s, f s < c s := fun s => by dsimp [c]; linarith [hfg s]
  have hcg : ∀ s, c s < g s := fun s => by dsimp [c]; linarith [hfg s]
  let V : S → Set S := fun i => (f ⁻¹' Set.Iio (c i)) ∩ (g ⁻¹' Set.Ioi (c i))
  have hV_open : ∀ i, IsOpen (V i) := fun i =>
    ((upperSemicontinuous_iff_isOpen_preimage.mp hf) (c i)).inter
      ((lowerSemicontinuous_iff_isOpen_preimage.mp hg) (c i))
  have hV_mem : ∀ i, i ∈ V i := fun i => ⟨hfc i, hcg i⟩
  have hcover : (Set.univ : Set S) ⊆ ⋃ i : S, V i := fun s _ =>
    Set.mem_iUnion.mpr ⟨s, hV_mem s⟩
  obtain ⟨ι, hι⟩ := isCompact_univ.elim_finite_subcover V hV_open hcover
  by_cases huniv : ∃ i ∈ ι, V i = Set.univ
  · rcases huniv with ⟨i, _, hi⟩
    refine ⟨fun _ => c i, continuous_const, fun s => ?_⟩
    have hs : s ∈ V i := by rw [hi]; trivial
    exact hs
  · push Not at huniv
    have hVc_ne : ∀ i ∈ ι, (V i)ᶜ.Nonempty := fun i hi => by
      rw [Set.nonempty_compl]
      exact huniv i hi
    let ψ : S → S → ℝ := fun i s => Metric.infDist s (V i)ᶜ
    have hψ_cont : ∀ i, Continuous (ψ i) := fun i => Metric.continuous_infDist_pt (V i)ᶜ
    have hψ_nonneg : ∀ i s, 0 ≤ ψ i s := fun i s => Metric.infDist_nonneg
    have hψ_pos_iff : ∀ i ∈ ι, ∀ s, 0 < ψ i s ↔ s ∈ V i := fun i hi s => by
      have hclosed : IsClosed (V i)ᶜ := (hV_open i).isClosed_compl
      simpa [ψ, Set.mem_compl_iff] using (hclosed.notMem_iff_infDist_pos (hVc_ne i hi)).symm
    have hsum_pos : ∀ s : S, 0 < ∑ i ∈ ι, ψ i s := by
      intro s
      have hs : s ∈ ⋃ i ∈ ι, V i := hι (Set.mem_univ s)
      rcases Set.mem_iUnion₂.mp hs with ⟨i₀, hi₀, hsV⟩
      exact Finset.sum_pos' (fun i _ => hψ_nonneg i s) ⟨i₀, hi₀, (hψ_pos_iff i₀ hi₀ s).mpr hsV⟩
    refine ⟨fun s => (∑ i ∈ ι, ψ i s * c i) / (∑ i ∈ ι, ψ i s), ?_, ?_⟩
    · exact Continuous.div
        (continuous_finsetSum ι fun i _ => (hψ_cont i).mul continuous_const)
        (continuous_finsetSum ι fun i _ => hψ_cont i)
        (fun s => (hsum_pos s).ne')
    · intro s
      have hden : 0 < ∑ i ∈ ι, ψ i s := hsum_pos s
      have hs : s ∈ ⋃ i ∈ ι, V i := hι (Set.mem_univ s)
      rcases Set.mem_iUnion₂.mp hs with ⟨i₀, hi₀, hsV⟩
      constructor
      · rw [lt_div_iff₀ hden, mul_comm, Finset.sum_mul]
        refine Finset.sum_lt_sum ?_ ⟨i₀, hi₀, ?_⟩
        · intro i hi
          by_cases hpos : 0 < ψ i s
          · have hmem : s ∈ V i := (hψ_pos_iff i hi s).mp hpos
            exact (mul_lt_mul_of_pos_left hmem.1 hpos).le
          · have hzero : ψ i s = 0 := le_antisymm (le_of_not_gt hpos) (hψ_nonneg i s)
            simp [hzero]
        · have hpos : 0 < ψ i₀ s := (hψ_pos_iff i₀ hi₀ s).mpr hsV
          exact mul_lt_mul_of_pos_left hsV.1 hpos
      · rw [div_lt_iff₀ hden, mul_comm (g s), Finset.sum_mul]
        refine Finset.sum_lt_sum ?_ ⟨i₀, hi₀, ?_⟩
        · intro i hi
          by_cases hpos : 0 < ψ i s
          · have hmem : s ∈ V i := (hψ_pos_iff i hi s).mp hpos
            exact (mul_lt_mul_of_pos_left hmem.2 hpos).le
          · have hzero : ψ i s = 0 := le_antisymm (le_of_not_gt hpos) (hψ_nonneg i s)
            simp [hzero]
        · have hpos : 0 < ψ i₀ s := (hψ_pos_iff i₀ hi₀ s).mpr hsV
          exact mul_lt_mul_of_pos_left hsV.2 hpos

/-- Closed starlike ball centered at `O` with radial function `r : Sⁿ⁻¹ → ℝ`. -/
def starlikeBall {n : ℕ} (O : Euc n) (r : UnitSphere n → ℝ) : Set (Euc n) :=
  {x | x = O ∨ ∃ (ξ : UnitSphere n) (t : ℝ), 0 ≤ t ∧ t ≤ r ξ ∧ x = O + t • (ξ : Euc n)}

/-- Open starlike ball centered at `O` with radial function `r : Sⁿ⁻¹ → ℝ`. -/
def openStarlikeBall {n : ℕ} (O : Euc n) (r : UnitSphere n → ℝ) : Set (Euc n) :=
  {x | x = O ∨ ∃ (ξ : UnitSphere n) (t : ℝ), 0 ≤ t ∧ t < r ξ ∧ x = O + t • (ξ : Euc n)}

lemma mem_starlikeBall_self {n : ℕ} (O : Euc n) (r : UnitSphere n → ℝ) :
    O ∈ starlikeBall O r :=
  Or.inl rfl

lemma mem_openStarlikeBall_self {n : ℕ} (O : Euc n) (r : UnitSphere n → ℝ) :
    O ∈ openStarlikeBall O r :=
  Or.inl rfl

lemma mem_starlikeBall_iff_of_ne {n : ℕ} {O x : Euc n} {r : UnitSphere n → ℝ} (hx : x ≠ O) :
    x ∈ starlikeBall O r ↔ ‖x - O‖ ≤ r (unitDir O x hx) := by
  constructor
  · rintro (rfl | ⟨ξ, t, ht0, htr, rfl⟩)
    · exact (hx rfl).elim
    · have ht_pos : 0 < t := by
        rcases eq_or_lt_of_le ht0 with rfl | h
        · exfalso; exact hx (by simp)
        · exact h
      have hdir : unitDir O (O + t • (ξ : Euc n)) hx = ξ := unitDir_add_smul O ht_pos ξ hx
      rw [hdir, norm_add_smul_sub, abs_of_pos ht_pos]
      exact htr
  · intro hle
    right
    exact ⟨unitDir O x hx, ‖x - O‖, norm_nonneg _, hle, (unitDir_spec O x hx).symm⟩

lemma mem_openStarlikeBall_iff_of_ne {n : ℕ} {O x : Euc n} {r : UnitSphere n → ℝ} (hx : x ≠ O) :
    x ∈ openStarlikeBall O r ↔ ‖x - O‖ < r (unitDir O x hx) := by
  constructor
  · rintro (rfl | ⟨ξ, t, ht0, htr, rfl⟩)
    · exact (hx rfl).elim
    · have ht_pos : 0 < t := by
        rcases eq_or_lt_of_le ht0 with rfl | h
        · exfalso; exact hx (by simp)
        · exact h
      have hdir : unitDir O (O + t • (ξ : Euc n)) hx = ξ := unitDir_add_smul O ht_pos ξ hx
      rw [hdir, norm_add_smul_sub, abs_of_pos ht_pos]
      exact htr
  · intro hlt
    right
    exact ⟨unitDir O x hx, ‖x - O‖, norm_nonneg _, hlt, (unitDir_spec O x hx).symm⟩

lemma openStarlikeBall_subset_starlikeBall {n : ℕ} (O : Euc n) (r : UnitSphere n → ℝ) :
    openStarlikeBall O r ⊆ starlikeBall O r := by
  rintro x (rfl | ⟨ξ, t, ht0, htr, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨ξ, t, ht0, htr.le, rfl⟩

lemma isOpen_openStarlikeBall {n : ℕ} {O : Euc n} {r : UnitSphere n → ℝ}
    (hr : Continuous r) (hr_pos : ∀ ξ, 0 < r ξ) :
    IsOpen (openStarlikeBall O r) := by
  rw [Metric.isOpen_iff]
  intro x hx
  by_cases hxO : x = O
  · rw [hxO]
    by_cases hne : (Set.univ : Set (UnitSphere n)).Nonempty
    · obtain ⟨ξ₀, _, hmin⟩ := isCompact_univ.exists_isMinOn hne hr.continuousOn
      refine ⟨r ξ₀, hr_pos ξ₀, ?_⟩
      intro y hy
      by_cases hyO : y = O
      · rw [hyO]; exact mem_openStarlikeBall_self O r
      · rw [mem_openStarlikeBall_iff_of_ne hyO]
        have hy' : ‖y - O‖ < r ξ₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
        exact lt_of_lt_of_le hy' (hmin (Set.mem_univ _))
    · refine ⟨1, zero_lt_one, ?_⟩
      intro y _
      by_cases hyO : y = O
      · rw [hyO]; exact mem_openStarlikeBall_self O r
      · exfalso
        exact hne ⟨unitDir O y hyO, Set.mem_univ _⟩
  · have hlt : ‖x - O‖ < r (unitDir O x hxO) := (mem_openStarlikeBall_iff_of_ne hxO).mp hx
    let φ : ({O}ᶜ : Set (Euc n)) → UnitSphere n := fun y => unitDir O y.1 y.2
    have hφ_cont : Continuous φ := by
      refine Continuous.subtype_mk ?_ _
      exact (continuousOn_unitDir_val O).comp_continuous continuous_subtype_val (fun y => y.2)
    have hopen_sub : IsOpen {y : ({O}ᶜ : Set (Euc n)) | ‖y.1 - O‖ < r (φ y)} :=
      isOpen_lt (continuous_subtype_val.sub continuous_const).norm (hr.comp hφ_cont)
    have hopen_amb : IsOpen (Subtype.val '' {y : ({O}ᶜ : Set (Euc n)) | ‖y.1 - O‖ < r (φ y)}) :=
      isOpen_compl_singleton.isOpenMap_subtype_val _ hopen_sub
    have hx_mem : x ∈ Subtype.val '' {y : ({O}ᶜ : Set (Euc n)) | ‖y.1 - O‖ < r (φ y)} :=
      ⟨⟨x, hxO⟩, hlt, rfl⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen_amb x hx_mem
    refine ⟨δ, hδ, fun y hy => ?_⟩
    rcases hball hy with ⟨⟨y', hy'⟩, hylt, rfl⟩
    exact (mem_openStarlikeBall_iff_of_ne hy').mpr hylt

lemma isClosed_starlikeBall {n : ℕ} {O : Euc n} {r : UnitSphere n → ℝ}
    (hr : Continuous r) :
    IsClosed (starlikeBall O r) := by
  rw [← isOpen_compl_iff]
  let φ : ({O}ᶜ : Set (Euc n)) → UnitSphere n := fun y => unitDir O y.1 y.2
  have hφ_cont : Continuous φ := by
    refine Continuous.subtype_mk ?_ _
    exact (continuousOn_unitDir_val O).comp_continuous continuous_subtype_val (fun y => y.2)
  have hopen_sub : IsOpen {y : ({O}ᶜ : Set (Euc n)) | r (φ y) < ‖y.1 - O‖} :=
    isOpen_lt (hr.comp hφ_cont) (continuous_subtype_val.sub continuous_const).norm
  have hopen_amb : IsOpen (Subtype.val '' {y : ({O}ᶜ : Set (Euc n)) | r (φ y) < ‖y.1 - O‖}) :=
    isOpen_compl_singleton.isOpenMap_subtype_val _ hopen_sub
  convert hopen_amb using 1
  ext x
  constructor
  · intro hx
    have hxO : x ≠ O := fun h => hx (h ▸ mem_starlikeBall_self O r)
    refine ⟨⟨x, hxO⟩, ?_, rfl⟩
    exact lt_of_not_ge fun hle => hx ((mem_starlikeBall_iff_of_ne hxO).mpr hle)
  · rintro ⟨⟨x, hxO⟩, hlt, rfl⟩ hx
    exact (not_le_of_gt hlt) ((mem_starlikeBall_iff_of_ne hxO).mp hx)

lemma isCompact_starlikeBall {n : ℕ} {O : Euc n} {r : UnitSphere n → ℝ}
    (hr : Continuous r) :
    IsCompact (starlikeBall O r) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_starlikeBall hr) ?_
  by_cases hne : (Set.univ : Set (UnitSphere n)).Nonempty
  · obtain ⟨ξ₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn hne hr.continuousOn
    refine (Metric.isBounded_closedBall (x := O) (r := max 0 (r ξ₀))).subset ?_
    rintro x (rfl | ⟨ξ, t, ht0, htr, rfl⟩)
    · simp [Metric.mem_closedBall]
    · rw [Metric.mem_closedBall, dist_eq_norm, norm_add_smul_sub, abs_of_nonneg ht0]
      exact le_trans htr (le_trans (hmax (Set.mem_univ ξ)) (le_max_right _ _))
  · refine (Metric.isBounded_closedBall (x := O) (r := 0)).subset ?_
    rintro x (rfl | ⟨ξ, _, _, _, _⟩)
    · simp
    · exact (hne ⟨ξ, Set.mem_univ ξ⟩).elim

lemma interior_starlikeBall {n : ℕ} {O : Euc n} {r : UnitSphere n → ℝ}
    (hr : Continuous r) (hr_pos : ∀ ξ, 0 < r ξ) :
    interior (starlikeBall O r) = openStarlikeBall O r := by
  apply Set.Subset.antisymm
  · intro x hx
    by_cases hxO : x = O
    · rw [hxO]; exact mem_openStarlikeBall_self O r
    · rw [mem_openStarlikeBall_iff_of_ne hxO]
      have hxball : x ∈ starlikeBall O r := interior_subset hx
      have hle : ‖x - O‖ ≤ r (unitDir O x hxO) := (mem_starlikeBall_iff_of_ne hxO).mp hxball
      refine lt_of_le_of_ne hle ?_
      intro heq
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      let ξ := unitDir O x hxO
      let y := O + (r ξ + δ / 2) • (ξ : Euc n)
      have hy_ball : y ∈ Metric.ball x δ := by
        rw [Metric.mem_ball]
        have hx_eq : x = O + r ξ • (ξ : Euc n) := by
          rw [← heq]; exact (unitDir_spec O x hxO).symm
        rw [hx_eq, dist_add_smul_eq]
        have : r ξ + δ / 2 - r ξ = δ / 2 := by ring
        rw [this, abs_of_pos (half_pos hδ)]
        linarith
      have hy_mem : y ∈ starlikeBall O r := interior_subset (hball hy_ball)
      have hpos_y : 0 < r ξ + δ / 2 := by linarith [hr_pos ξ, half_pos hδ]
      have hyO : y ≠ O := add_smul_ne_center O hpos_y ξ
      have hy_le : ‖y - O‖ ≤ r (unitDir O y hyO) := (mem_starlikeBall_iff_of_ne hyO).mp hy_mem
      rw [unitDir_add_smul O hpos_y ξ hyO, norm_add_smul_sub, abs_of_pos hpos_y] at hy_le
      linarith
  · exact interior_maximal (openStarlikeBall_subset_starlikeBall O r)
      (isOpen_openStarlikeBall hr hr_pos)

lemma frontier_starlikeBall {n : ℕ} {O : Euc n} {r : UnitSphere n → ℝ}
    (hr : Continuous r) (hr_pos : ∀ ξ, 0 < r ξ) :
    frontier (starlikeBall O r) = {x | ∃ ξ : UnitSphere n, x = O + r ξ • (ξ : Euc n)} := by
  rw [frontier, (isClosed_starlikeBall hr).closure_eq, interior_starlikeBall hr hr_pos]
  ext x
  constructor
  · rintro ⟨hx_in, hx_not⟩
    have hxO : x ≠ O := fun h => hx_not (h ▸ mem_openStarlikeBall_self O r)
    have hle : ‖x - O‖ ≤ r (unitDir O x hxO) := (mem_starlikeBall_iff_of_ne hxO).mp hx_in
    have hge : r (unitDir O x hxO) ≤ ‖x - O‖ :=
      le_of_not_gt fun hlt => hx_not ((mem_openStarlikeBall_iff_of_ne hxO).mpr hlt)
    refine ⟨unitDir O x hxO, ?_⟩
    rw [← le_antisymm hle hge, unitDir_spec]
  · rintro ⟨ξ, rfl⟩
    have hxO : O + r ξ • (ξ : Euc n) ≠ O := add_smul_ne_center O (hr_pos ξ) ξ
    constructor
    · exact Or.inr ⟨ξ, r ξ, (hr_pos ξ).le, le_rfl, rfl⟩
    · intro hmem
      have hlt := (mem_openStarlikeBall_iff_of_ne hxO).mp hmem
      rw [unitDir_add_smul O (hr_pos ξ) ξ hxO, norm_add_smul_sub, abs_of_pos (hr_pos ξ)] at hlt
      exact lt_irrefl _ hlt

/-- BKKPR Proposition 9.6: Given a starlike set `E` centered at `O` and an open neighborhood `U`
of `E`, there exists a continuous strictly positive radial function `r : Sⁿ⁻¹ → ℝ` such that
`starlikeRadius O E ξ < r ξ` for all `ξ`, `E ⊆ interior (starlikeBall O r)`, and
`starlikeBall O r ⊆ U`. -/
theorem exists_starlikeBall_between {n : ℕ} {O : Euc n} {E U : Set (Euc n)}
    (hE : IsStarlikeAt O E) (hU : IsOpen U) (hEU : E ⊆ U) :
    ∃ r : UnitSphere n → ℝ,
      Continuous r ∧
      (∀ ξ, 0 < r ξ) ∧
      (∀ ξ, starlikeRadius O E ξ < r ξ) ∧
      E ⊆ interior (starlikeBall O r) ∧
      starlikeBall O r ⊆ U := by
  let gSet : UnitSphere n → Set ℝ :=
    fun ξ => {t : ℝ | 0 ≤ t ∧ t ≤ 2 ∧ ∀ s ∈ Set.Icc (0 : ℝ) t, O + s • (ξ : Euc n) ∈ U}
  let g : UnitSphere n → ℝ := fun ξ => sSup (gSet ξ)
  have hgSet_ne : ∀ ξ, (gSet ξ).Nonempty := fun ξ =>
    ⟨0, le_rfl, by norm_num, fun s hs => by
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      subst hs0
      simpa using hEU hE.2.2.1⟩
  have hgSet_bdd : ∀ ξ, BddAbove (gSet ξ) := fun ξ => ⟨2, fun t ht => ht.2.1⟩
  have hg_nonneg : ∀ ξ, 0 ≤ g ξ := fun ξ =>
    le_csSup (hgSet_bdd ξ) ⟨le_rfl, by norm_num, fun s hs => by
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      subst hs0
      simpa using hEU hE.2.2.1⟩
  have hlt : ∀ ξ, starlikeRadius O E ξ < g ξ := by
    intro ξ
    set ρ := starlikeRadius O E ξ
    have hρ_mem : O + ρ • (ξ : Euc n) ∈ U := hEU (add_starlikeRadius_smul_mem hE ξ)
    have hρ_lt2 : ρ < 2 := starlikeRadius_lt_two hE ξ
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU (O + ρ • (ξ : Euc n)) hρ_mem
    let η := min (δ / 2) (2 - ρ)
    have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (sub_pos.mpr hρ_lt2)
    have hmem_gSet : ρ + η ∈ gSet ξ := by
      refine ⟨by linarith [starlikeRadius_nonneg hE ξ], by linarith [min_le_right (δ / 2) (2 - ρ)], ?_⟩
      intro s hs
      by_cases hsρ : s ≤ ρ
      · exact hEU (mem_of_le_starlikeRadius hE hs.1 hsρ)
      · apply hball
        rw [Metric.mem_ball, dist_add_smul_eq, abs_of_pos (sub_pos.mpr (lt_of_not_ge hsρ))]
        have h1 : s - ρ ≤ η := by linarith [hs.2]
        have h2 : η ≤ δ / 2 := min_le_left _ _
        linarith
    exact lt_of_lt_of_le (by linarith) (le_csSup (hgSet_bdd ξ) hmem_gSet)
  have hg_lsc : LowerSemicontinuous g := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro a
    rw [isOpen_iff_forall_mem_open]
    intro ξ₀ hξ₀
    change a < g ξ₀ at hξ₀
    by_cases ha : a < 0
    · refine ⟨Set.univ, fun ξ _ => lt_of_lt_of_le ha (hg_nonneg ξ), isOpen_univ, trivial⟩
    · obtain ⟨b, hb_mem, hab⟩ := exists_lt_of_lt_csSup (hgSet_ne ξ₀) hξ₀
      let Φ : UnitSphere n × ℝ → Euc n := fun p => O + p.2 • (p.1 : Euc n)
      have hΦ_cont : Continuous Φ :=
        continuous_const.add (continuous_snd.smul (continuous_subtype_val.comp continuous_fst))
      have htube : ({ξ₀} : Set (UnitSphere n)) ×ˢ Set.Icc (0 : ℝ) b ⊆ Φ ⁻¹' U := by
        rintro ⟨ξ, s⟩ ⟨hξ, hs⟩
        rw [Set.mem_singleton_iff] at hξ
        subst hξ
        exact hb_mem.2.2 s hs
      obtain ⟨W, V, hW_open, _, hξW, hIccV, hWV⟩ :=
        generalized_tube_lemma isCompact_singleton isCompact_Icc (hU.preimage hΦ_cont) htube
      refine ⟨W, ?_, hW_open, hξW rfl⟩
      intro ξ hξ
      change a < g ξ
      have hb_in : b ∈ gSet ξ :=
        ⟨hb_mem.1, hb_mem.2.1, fun s hs => hWV (Set.mk_mem_prod hξ (hIccV hs))⟩
      exact lt_of_lt_of_le hab (le_csSup (hgSet_bdd ξ) hb_in)
  obtain ⟨r, hr_cont, hr_between⟩ :=
    exists_continuous_between_usc_lsc (upperSemicontinuous_starlikeRadius hE) hg_lsc hlt
  have hr_pos : ∀ ξ, 0 < r ξ := fun ξ =>
    lt_of_le_of_lt (starlikeRadius_nonneg hE ξ) (hr_between ξ).1
  refine ⟨r, hr_cont, hr_pos, fun ξ => (hr_between ξ).1, ?_, ?_⟩
  · rw [interior_starlikeBall hr_cont hr_pos]
    intro x hx
    by_cases hxO : x = O
    · rw [hxO]; exact mem_openStarlikeBall_self O r
    · rw [mem_openStarlikeBall_iff_of_ne hxO]
      have hle : ‖x - O‖ ≤ starlikeRadius O E (unitDir O x hxO) := by
        rw [le_starlikeRadius_iff hE (norm_nonneg _), unitDir_spec]
        exact hx
      exact lt_of_le_of_lt hle (hr_between _).1
  · rintro x (rfl | ⟨ξ, t, ht0, htr, rfl⟩)
    · exact hEU hE.2.2.1
    · obtain ⟨b, hb_mem, hrb⟩ := exists_lt_of_lt_csSup (hgSet_ne ξ) (hr_between ξ).2
      exact hb_mem.2.2 t ⟨ht0, le_trans htr hrb.le⟩

/-! ## Section 4: Piecewise-linear radial homeomorphisms -/

/-- A single clamped linear ramp mapping `[a₀, a₁]` onto `[0, d₁ - d₀]` (or `0` if `a₀ = a₁`). -/
private noncomputable def segMap (a₀ a₁ d₀ d₁ t : ℝ) : ℝ :=
  if a₀ = a₁ then 0
  else (min (max t a₀) a₁ - a₀) * ((d₁ - d₀) / (a₁ - a₀))

/-- Piecewise-linear radial function with knots `(a k, d k)` for `k : Fin (L + 1)` and identity
above `a (Fin.last L)`. -/
private noncomputable def pwlMap {L : ℕ} (a d : Fin (L + 1) → ℝ) (t : ℝ) : ℝ :=
  (∑ i : Fin L, segMap (a i.castSucc) (a i.succ) (d i.castSucc) (d i.succ) t) +
    max (t - a (Fin.last L)) 0

private lemma segMap_nonneg {a₀ a₁ d₀ d₁ t : ℝ} (ha : a₀ ≤ a₁) (hd : d₀ ≤ d₁) :
    0 ≤ segMap a₀ a₁ d₀ d₁ t := by
  unfold segMap
  split_ifs with h
  · exact le_rfl
  · have ha_lt : a₀ < a₁ := lt_of_le_of_ne ha h
    have h1 : 0 ≤ min (max t a₀) a₁ - a₀ := by
      have : a₀ ≤ min (max t a₀) a₁ := le_min (le_max_right _ _) ha
      linarith
    have h2 : 0 ≤ (d₁ - d₀) / (a₁ - a₀) := div_nonneg (sub_nonneg.mpr hd) (sub_pos.mpr ha_lt).le
    exact mul_nonneg h1 h2

private lemma segMap_le {a₀ a₁ d₀ d₁ t : ℝ} (ha : a₀ ≤ a₁) (hd : d₀ ≤ d₁) :
    segMap a₀ a₁ d₀ d₁ t ≤ d₁ - d₀ := by
  unfold segMap
  split_ifs with h
  · exact sub_nonneg.mpr hd
  · have ha_lt : a₀ < a₁ := lt_of_le_of_ne ha h
    have h1 : min (max t a₀) a₁ - a₀ ≤ a₁ - a₀ := by
      have : min (max t a₀) a₁ ≤ a₁ := min_le_right _ _
      linarith
    have h2 : 0 ≤ (d₁ - d₀) / (a₁ - a₀) := div_nonneg (sub_nonneg.mpr hd) (sub_pos.mpr ha_lt).le
    calc
      (min (max t a₀) a₁ - a₀) * ((d₁ - d₀) / (a₁ - a₀))
          ≤ (a₁ - a₀) * ((d₁ - d₀) / (a₁ - a₀)) := mul_le_mul_of_nonneg_right h1 h2
      _ = d₁ - d₀ := mul_div_cancel₀ _ (sub_pos.mpr ha_lt).ne'

private lemma segMap_of_le {a₀ a₁ d₀ d₁ t : ℝ} (ha : a₀ ≤ a₁) (ht : t ≤ a₀) :
    segMap a₀ a₁ d₀ d₁ t = 0 := by
  unfold segMap
  split_ifs with h
  · rfl
  · rw [max_eq_right ht, min_eq_left ha, sub_self, zero_mul]

private lemma segMap_of_ge {a₀ a₁ d₀ d₁ t : ℝ} (ha : a₀ ≤ a₁) (ht : a₁ ≤ t)
    (heq : a₀ = a₁ → d₀ = d₁) :
    segMap a₀ a₁ d₀ d₁ t = d₁ - d₀ := by
  unfold segMap
  split_ifs with h
  · rw [heq h, sub_self]
  · have ha_lt : a₀ < a₁ := lt_of_le_of_ne ha h
    rw [max_eq_left (le_trans ha ht), min_eq_right ht, mul_div_cancel₀ _ (sub_pos.mpr ha_lt).ne']

private lemma segMap_mono {a₀ a₁ d₀ d₁ : ℝ} (ha : a₀ ≤ a₁) (hd : d₀ ≤ d₁) :
    Monotone (segMap a₀ a₁ d₀ d₁) := by
  intro t₁ t₂ ht
  unfold segMap
  split_ifs with h
  · exact le_rfl
  · have ha_lt : a₀ < a₁ := lt_of_le_of_ne ha h
    have h2 : 0 ≤ (d₁ - d₀) / (a₁ - a₀) := div_nonneg (sub_nonneg.mpr hd) (sub_pos.mpr ha_lt).le
    have h1 : min (max t₁ a₀) a₁ - a₀ ≤ min (max t₂ a₀) a₁ - a₀ :=
      sub_le_sub_right (min_le_min_right _ (max_le_max_right _ ht)) _
    exact mul_le_mul_of_nonneg_right h1 h2

private lemma sum_fin_lt_sub {L : ℕ} (d : Fin (L + 1) → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ L),
      (∑ i : Fin L, if i.val < k then d i.succ - d i.castSucc else 0) =
        d ⟨k, Nat.lt_succ_of_le hk⟩ - d 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    have hkL : k < L := Nat.lt_of_succ_le hk
    let kf : Fin L := ⟨k, hkL⟩
    have hsplit :
        (∑ i : Fin L, if i.val < k + 1 then d i.succ - d i.castSucc else 0) =
          (d kf.succ - d kf.castSucc) +
            ∑ i ∈ Finset.univ.erase kf,
              if i.val < k + 1 then d i.succ - d i.castSucc else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kf)]
      simp [kf]
    have herase :
        (∑ i ∈ Finset.univ.erase kf,
          if i.val < k + 1 then d i.succ - d i.castSucc else 0) =
        ∑ i : Fin L, if i.val < k then d i.succ - d i.castSucc else 0 := by
      rw [← Finset.add_sum_erase _ (fun i : Fin L => if i.val < k then d i.succ - d i.castSucc else 0)
        (Finset.mem_univ kf)]
      simp only [kf, lt_self_iff_false, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i.val ≠ k := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have hiff : i.val < k + 1 ↔ i.val < k := by omega
      simp [hiff]
    rw [hsplit, herase, ih (Nat.le_of_lt hkL)]
    have h1 : kf.succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
    have h2 : kf.castSucc = ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hkL)⟩ := rfl
    rw [h1, h2]
    ring

private lemma pwlMap_mono {L : ℕ} {a d : Fin (L + 1) → ℝ}
    (ha : Monotone a) (hd : Monotone d) :
    Monotone (pwlMap a d) := by
  intro t₁ t₂ ht
  unfold pwlMap
  refine add_le_add ?_ (max_le_max_right 0 (sub_le_sub_right ht _))
  exact Finset.sum_le_sum fun i _ =>
    segMap_mono (ha (Fin.castSucc_le_succ i)) (hd (Fin.castSucc_le_succ i)) ht

private lemma pwlMap_nonneg {L : ℕ} {a d : Fin (L + 1) → ℝ}
    (ha : Monotone a) (hd : Monotone d) (t : ℝ) :
    0 ≤ pwlMap a d t := by
  unfold pwlMap
  refine add_nonneg ?_ (le_max_right _ _)
  exact Finset.sum_nonneg fun i _ =>
    segMap_nonneg (ha (Fin.castSucc_le_succ i)) (hd (Fin.castSucc_le_succ i))

private lemma pwlMap_zero {L : ℕ} {a d : Fin (L + 1) → ℝ}
    (ha0 : a 0 = 0) (ha : Monotone a) :
    pwlMap a d 0 = 0 := by
  unfold pwlMap
  have hsum : (∑ i : Fin L, segMap (a i.castSucc) (a i.succ) (d i.castSucc) (d i.succ) 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    exact segMap_of_le (ha (Fin.castSucc_le_succ i)) (ha0 ▸ ha (Fin.zero_le _))
  have hlast : 0 ≤ a (Fin.last L) := ha0 ▸ ha (Fin.zero_le _)
  rw [hsum, zero_add, max_eq_right (by linarith)]

private lemma pwlMap_of_ge_last {L : ℕ} {a d : Fin (L + 1) → ℝ}
    (hd0 : d 0 = 0) (ha : Monotone a)
    (hlast : a (Fin.last L) = d (Fin.last L))
    (heq : ∀ i : Fin L, a i.castSucc = a i.succ → d i.castSucc = d i.succ)
    {t : ℝ} (ht : a (Fin.last L) ≤ t) :
    pwlMap a d t = t := by
  unfold pwlMap
  have hsum : (∑ i : Fin L, segMap (a i.castSucc) (a i.succ) (d i.castSucc) (d i.succ) t) =
      d (Fin.last L) := by
    have h1 : ∀ i : Fin L,
        segMap (a i.castSucc) (a i.succ) (d i.castSucc) (d i.succ) t =
          if i.val < L then d i.succ - d i.castSucc else 0 := by
      intro i
      rw [ite_eq_left i.isLt]
      exact segMap_of_ge (ha (Fin.castSucc_le_succ i)) (le_trans (ha (Fin.le_last _)) ht) (heq i)
    simp_rw [h1]
    rw [sum_fin_lt_sub d L le_rfl, hd0, sub_zero]
    rfl
  rw [hsum, ← hlast, max_eq_left (sub_nonneg.mpr ht)]
  ring

private lemma pwlMap_on_Icc {L : ℕ} {a d : Fin (L + 1) → ℝ}
    (hd0 : d 0 = 0) (ha : Monotone a)
    (heq : ∀ i : Fin L, a i.castSucc = a i.succ → d i.castSucc = d i.succ)
    {k : Fin L} {t : ℝ} (ht1 : a k.castSucc ≤ t) (ht2 : t ≤ a k.succ) :
    pwlMap a d t =
      d k.castSucc + segMap (a k.castSucc) (a k.succ) (d k.castSucc) (d k.succ) t := by
  unfold pwlMap
  have hmax : max (t - a (Fin.last L)) 0 = 0 :=
    max_eq_right (sub_nonpos.mpr (le_trans ht2 (ha (Fin.le_last _))))
  rw [hmax, add_zero]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have herase :
      (∑ i ∈ Finset.univ.erase k,
        segMap (a i.castSucc) (a i.succ) (d i.castSucc) (d i.succ) t) =
      ∑ i : Fin L, if i.val < k.val then d i.succ - d i.castSucc else 0 := by
    rw [← Finset.add_sum_erase _ (fun i : Fin L => if i.val < k.val then d i.succ - d i.castSucc else 0)
      (Finset.mem_univ k)]
    simp only [lt_self_iff_false, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i.val ≠ k.val := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
    by_cases hlt : i.val < k.val
    · rw [ite_eq_left hlt]
      have hle : i.succ ≤ k.castSucc := Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hlt)
      exact segMap_of_ge (ha (Fin.castSucc_le_succ i)) (le_trans (ha hle) ht1) (heq i)
    · rw [ite_eq_right hlt]
      have hgt : k.val < i.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne)
      have hle : k.succ ≤ i.castSucc := Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hgt)
      exact segMap_of_le (ha (Fin.castSucc_le_succ i)) (le_trans ht2 (ha hle))
  rw [herase, sum_fin_lt_sub d k.val (Nat.le_of_lt k.isLt), hd0, sub_zero]
  have hk : (⟨k.val, Nat.lt_succ_of_le (Nat.le_of_lt k.isLt)⟩ : Fin (L + 1)) = k.castSucc := rfl
  rw [hk]
  ring

private lemma pwlMap_at_knot {L : ℕ} {a d : Fin (L + 1) → ℝ}
    (hd0 : d 0 = 0) (ha : Monotone a)
    (hlast : a (Fin.last L) = d (Fin.last L))
    (heq : ∀ i : Fin L, a i.castSucc = a i.succ → d i.castSucc = d i.succ)
    (k : Fin (L + 1)) :
    pwlMap a d (a k) = d k := by
  by_cases hk : k = Fin.last L
  · subst hk
    rw [pwlMap_of_ge_last hd0 ha hlast heq le_rfl, hlast]
  · have hlt : k.val < L := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) (fun h => hk (Fin.ext h))
    let kf : Fin L := ⟨k.val, hlt⟩
    have hkc : kf.castSucc = k := rfl
    rw [← hkc, pwlMap_on_Icc hd0 ha heq le_rfl (ha (Fin.castSucc_le_succ kf)),
      segMap_of_le (ha (Fin.castSucc_le_succ kf)) le_rfl, add_zero]

private lemma exists_knot_Icc {L : ℕ} (hL : 0 < L) {a : Fin (L + 1) → ℝ}
    (ha : Monotone a) {t : ℝ} (ht1 : a 0 ≤ t) (ht2 : t ≤ a (Fin.last L)) :
    ∃ k : Fin L, a k.castSucc ≤ t ∧ t ≤ a k.succ := by
  let S : Finset (Fin (L + 1)) := Finset.univ.filter (fun j => a j ≤ t)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, ht1⟩⟩
  let m := S.max' hS
  have hm_le : a m ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  by_cases hm : m = Fin.last L
  · refine ⟨⟨L - 1, Nat.sub_lt hL zero_lt_one⟩, ?_, ?_⟩
    · exact le_trans (ha (Fin.le_last _)) (hm ▸ hm_le)
    · have hsucc : (⟨L - 1, Nat.sub_lt hL zero_lt_one⟩ : Fin L).succ = Fin.last L := by
        apply Fin.ext
        dsimp [Fin.succ, Fin.last]
        omega
      rw [hsucc]
      exact ht2
  · have hmlt : m.val < L :=
      Nat.lt_of_le_of_ne (Nat.le_of_lt_succ m.isLt) (fun h => hm (Fin.ext h))
    let k : Fin L := ⟨m.val, hmlt⟩
    have hkc : k.castSucc = m := rfl
    refine ⟨k, hkc ▸ hm_le, ?_⟩
    by_contra hnot
    have hmem : k.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_ge hnot⟩
    have hle : k.succ ≤ m := Finset.le_max' S k.succ hmem
    have : m.val + 1 ≤ m.val := hle
    omega

private lemma exists_knot_Ioc {L : ℕ} {a : Fin (L + 1) → ℝ}
    {t : ℝ} (ht1 : a 0 < t) (ht2 : t ≤ a (Fin.last L)) :
    ∃ k : Fin L, a k.castSucc < t ∧ t ≤ a k.succ := by
  let S : Finset (Fin (L + 1)) := Finset.univ.filter (fun j => t ≤ a j)
  have hS : S.Nonempty := ⟨Fin.last L, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht2⟩⟩
  let m := S.min' hS
  have hm_ge : t ≤ a m := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hm0 : m ≠ 0 := by
    intro h
    rw [h] at hm_ge
    linarith
  have hm_pos : 0 < m.val := Nat.pos_of_ne_zero fun h => hm0 (Fin.ext h)
  let k : Fin L := ⟨m.val - 1, by omega⟩
  have hks : k.succ = m := by
    apply Fin.ext
    dsimp [k, Fin.succ]
    omega
  refine ⟨k, ?_, hks ▸ hm_ge⟩
  by_contra hnot
  have hmem : k.castSucc ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hnot⟩
  have hle : m ≤ k.castSucc := Finset.min'_le S k.castSucc hmem
  have : m.val ≤ m.val - 1 := hle
  omega

private lemma pwlMap_pos_of_pos {L : ℕ} {a d : Fin (L + 1) → ℝ}
    (ha0 : a 0 = 0) (hd0 : d 0 = 0) (ha : Monotone a) (hd : Monotone d)
    (hlast : a (Fin.last L) = d (Fin.last L))
    (hstrict : ∀ i : Fin L, a i.castSucc < a i.succ ↔ d i.castSucc < d i.succ)
    {t : ℝ} (ht : 0 < t) :
    0 < pwlMap a d t := by
  have heq : ∀ i : Fin L, a i.castSucc = a i.succ → d i.castSucc = d i.succ := fun i hi =>
    le_antisymm (hd (Fin.castSucc_le_succ i))
      (le_of_not_gt fun hlt => (lt_irrefl _) (hi ▸ (hstrict i).mpr hlt))
  by_cases hge : a (Fin.last L) ≤ t
  · rw [pwlMap_of_ge_last hd0 ha hlast heq hge]
    exact ht
  · obtain ⟨k, hk1, hk2⟩ := exists_knot_Ioc (ha0.symm ▸ ht) (le_of_not_ge hge)
    rw [pwlMap_on_Icc hd0 ha heq hk1.le hk2]
    have ha_lt : a k.castSucc < a k.succ := lt_of_lt_of_le hk1 hk2
    have hd_lt : d k.castSucc < d k.succ := (hstrict k).mp ha_lt
    have hd_nonneg : 0 ≤ d k.castSucc := hd0 ▸ hd (Fin.zero_le _)
    have hseg_pos : 0 < segMap (a k.castSucc) (a k.succ) (d k.castSucc) (d k.succ) t := by
      unfold segMap
      rw [ite_eq_right ha_lt.ne, max_eq_left hk1.le, min_eq_left hk2]
      exact mul_pos (sub_pos.mpr hk1) (div_pos (sub_pos.mpr hd_lt) (sub_pos.mpr ha_lt))
    linarith

private lemma pwlMap_le_self {L : ℕ} (hL : 0 < L) {a d : Fin (L + 1) → ℝ}
    (ha0 : a 0 = 0) (hd0 : d 0 = 0) (ha : Monotone a)
    (hlast : a (Fin.last L) = d (Fin.last L))
    (heq : ∀ i : Fin L, a i.castSucc = a i.succ → d i.castSucc = d i.succ)
    (hda : ∀ k, d k ≤ a k) {t : ℝ} (ht : 0 ≤ t) :
    pwlMap a d t ≤ t := by
  by_cases hge : a (Fin.last L) ≤ t
  · rw [pwlMap_of_ge_last hd0 ha hlast heq hge]
  · obtain ⟨k, hk1, hk2⟩ := exists_knot_Icc hL ha (ha0.symm ▸ ht) (le_of_not_ge hge)
    rw [pwlMap_on_Icc hd0 ha heq hk1 hk2]
    unfold segMap
    split_ifs with h
    · have ht_eq : t = a k.castSucc := le_antisymm (h ▸ hk2) hk1
      rw [add_zero, ht_eq]
      exact hda k.castSucc
    · have ha_lt : a k.castSucc < a k.succ := lt_of_le_of_ne (ha (Fin.castSucc_le_succ k)) h
      rw [max_eq_left hk1, min_eq_left hk2]
      have hpos : 0 < a k.succ - a k.castSucc := sub_pos.mpr ha_lt
      have h1 : d k.castSucc ≤ a k.castSucc := hda k.castSucc
      have h2 : d k.succ ≤ a k.succ := hda k.succ
      have hmul : (t - a k.castSucc) * (d k.succ - d k.castSucc) ≤
          (t - d k.castSucc) * (a k.succ - a k.castSucc) := by nlinarith
      have hdiv : (t - a k.castSucc) * ((d k.succ - d k.castSucc) / (a k.succ - a k.castSucc)) ≤
          t - d k.castSucc := by
        rw [← mul_div_assoc, div_le_iff₀ hpos]
        exact hmul
      linarith

private lemma pwlMap_comp_pwlMap {L : ℕ} (hL : 0 < L) {a d : Fin (L + 1) → ℝ}
    (ha0 : a 0 = 0) (hd0 : d 0 = 0) (ha : Monotone a) (hd : Monotone d)
    (hlast : a (Fin.last L) = d (Fin.last L))
    (hstrict : ∀ i : Fin L, a i.castSucc < a i.succ ↔ d i.castSucc < d i.succ)
    {t : ℝ} (ht : 0 ≤ t) :
    pwlMap d a (pwlMap a d t) = t := by
  have heq_ad : ∀ i : Fin L, a i.castSucc = a i.succ → d i.castSucc = d i.succ := fun i hi =>
    le_antisymm (hd (Fin.castSucc_le_succ i))
      (le_of_not_gt fun hlt => (lt_irrefl _) (hi ▸ (hstrict i).mpr hlt))
  have heq_da : ∀ i : Fin L, d i.castSucc = d i.succ → a i.castSucc = a i.succ := fun i hi =>
    le_antisymm (ha (Fin.castSucc_le_succ i))
      (le_of_not_gt fun hlt => (lt_irrefl _) (hi ▸ (hstrict i).mp hlt))
  by_cases hge : a (Fin.last L) ≤ t
  · rw [pwlMap_of_ge_last hd0 ha hlast heq_ad hge,
      pwlMap_of_ge_last ha0 hd hlast.symm heq_da (hlast ▸ hge)]
  · obtain ⟨k, hk1, hk2⟩ := exists_knot_Icc hL ha (ha0.symm ▸ ht) (le_of_not_ge hge)
    set s := pwlMap a d t
    have hs_eq : s = d k.castSucc + segMap (a k.castSucc) (a k.succ) (d k.castSucc) (d k.succ) t :=
      pwlMap_on_Icc hd0 ha heq_ad hk1 hk2
    have hs1 : d k.castSucc ≤ s := by
      rw [hs_eq]
      linarith [segMap_nonneg (ha (Fin.castSucc_le_succ k)) (hd (Fin.castSucc_le_succ k)) (t := t)]
    have hs2 : s ≤ d k.succ := by
      rw [hs_eq]
      linarith [segMap_le (ha (Fin.castSucc_le_succ k)) (hd (Fin.castSucc_le_succ k)) (t := t)]
    rw [pwlMap_on_Icc ha0 hd heq_da hs1 hs2]
    by_cases hakeq : a k.castSucc = a k.succ
    · have hdkeq : d k.castSucc = d k.succ := heq_ad k hakeq
      have ht_eq : t = a k.castSucc := le_antisymm (hakeq ▸ hk2) hk1
      rw [segMap, ite_eq_left hdkeq, add_zero, ht_eq]
    · have ha_lt : a k.castSucc < a k.succ := lt_of_le_of_ne (ha (Fin.castSucc_le_succ k)) hakeq
      have hd_lt : d k.castSucc < d k.succ := (hstrict k).mp ha_lt
      have hs_val : s = d k.castSucc +
          (t - a k.castSucc) * ((d k.succ - d k.castSucc) / (a k.succ - a k.castSucc)) := by
        rw [hs_eq, segMap, ite_eq_right ha_lt.ne, max_eq_left hk1, min_eq_left hk2]
      rw [segMap, ite_eq_right hd_lt.ne, max_eq_left hs1, min_eq_left hs2, hs_val]
      have ha_ne : a k.succ - a k.castSucc ≠ 0 := (sub_pos.mpr ha_lt).ne'
      have hd_ne : d k.succ - d k.castSucc ≠ 0 := (sub_pos.mpr hd_lt).ne'
      field_simp [ha_ne, hd_ne]
      ring

private lemma continuous_segMap_family {X : Type*} [TopologicalSpace X]
    {a₀ a₁ d₀ d₁ : X → ℝ}
    (ha₀ : Continuous a₀) (ha₁ : Continuous a₁) (hd₀ : Continuous d₀) (hd₁ : Continuous d₁)
    (ha_le : ∀ x, a₀ x ≤ a₁ x) (hd_le : ∀ x, d₀ x ≤ d₁ x)
    (heq : ∀ x, a₀ x = a₁ x → d₀ x = d₁ x) :
    Continuous (fun p : X × ℝ => segMap (a₀ p.1) (a₁ p.1) (d₀ p.1) (d₁ p.1) p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, t₀⟩
  by_cases h : a₀ x₀ = a₁ x₀
  · have hval : segMap (a₀ x₀) (a₁ x₀) (d₀ x₀) (d₁ x₀) t₀ = 0 := by
      simp [segMap, h]
    rw [ContinuousAt, hval]
    have hupper : Filter.Tendsto (fun p : X × ℝ => d₁ p.1 - d₀ p.1) (𝓝 (x₀, t₀)) (𝓝 0) := by
      have h0 : d₁ x₀ - d₀ x₀ = 0 := sub_eq_zero.mpr (heq x₀ h).symm
      rw [← h0]
      exact ((hd₁.comp continuous_fst).sub (hd₀.comp continuous_fst)).continuousAt
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun p => segMap_nonneg (ha_le p.1) (hd_le p.1))
      (fun p => segMap_le (ha_le p.1) (hd_le p.1))
  · have hopen : IsOpen {p : X × ℝ | a₀ p.1 < a₁ p.1} :=
      isOpen_lt (ha₀.comp continuous_fst) (ha₁.comp continuous_fst)
    have hmem : (x₀, t₀) ∈ {p : X × ℝ | a₀ p.1 < a₁ p.1} := lt_of_le_of_ne (ha_le x₀) h
    let g : X × ℝ → ℝ := fun p =>
      (min (max p.2 (a₀ p.1)) (a₁ p.1) - a₀ p.1) * ((d₁ p.1 - d₀ p.1) / (a₁ p.1 - a₀ p.1))
    have hg_cont : ContinuousAt g (x₀, t₀) := by
      refine ContinuousAt.mul ?_ ?_
      · exact (((continuous_snd.max (ha₀.comp continuous_fst)).min
          (ha₁.comp continuous_fst)).sub (ha₀.comp continuous_fst)).continuousAt
      · refine ContinuousAt.div
          ((hd₁.comp continuous_fst).sub (hd₀.comp continuous_fst)).continuousAt
          ((ha₁.comp continuous_fst).sub (ha₀.comp continuous_fst)).continuousAt ?_
        exact (sub_pos.mpr hmem).ne'
    refine hg_cont.congr ?_
    filter_upwards [hopen.mem_nhds hmem] with p hp
    simp only [g, segMap, ite_eq_right (ne_of_lt hp)]

private lemma continuous_pwlMap_family {X : Type*} [TopologicalSpace X] {L : ℕ}
    {a d : Fin (L + 1) → X → ℝ}
    (ha_cont : ∀ k, Continuous (a k)) (hd_cont : ∀ k, Continuous (d k))
    (ha_mono : ∀ x, Monotone (fun k => a k x)) (hd_mono : ∀ x, Monotone (fun k => d k x))
    (heq : ∀ x (i : Fin L), a i.castSucc x = a i.succ x → d i.castSucc x = d i.succ x) :
    Continuous (fun p : X × ℝ => pwlMap (fun k => a k p.1) (fun k => d k p.1) p.2) := by
  unfold pwlMap
  refine Continuous.add ?_ ?_
  · refine continuous_finsetSum Finset.univ fun i _ => ?_
    exact continuous_segMap_family (ha_cont i.castSucc) (ha_cont i.succ)
      (hd_cont i.castSucc) (hd_cont i.succ)
      (fun x => ha_mono x (Fin.castSucc_le_succ i))
      (fun x => hd_mono x (Fin.castSucc_le_succ i))
      (fun x => heq x i)
  · exact (continuous_snd.sub ((ha_cont (Fin.last L)).comp continuous_fst)).max continuous_const

/-- Radial map on `Euc n` centered at `O` with radial profile `φ : Sⁿ⁻¹ → ℝ → ℝ`. -/
private noncomputable def radialMapFun {n : ℕ} (φ : UnitSphere n → ℝ → ℝ) (O x : Euc n) : Euc n :=
  if hx : x = O then O
  else O + φ (unitDir O x hx) ‖x - O‖ • (unitDir O x hx : Euc n)

private lemma continuous_radialMapFun {n : ℕ} {φ : UnitSphere n → ℝ → ℝ} (O : Euc n)
    (hφ_cont : Continuous (Function.uncurry φ)) (hφ_zero : ∀ ξ, φ ξ 0 = 0) :
    Continuous (radialMapFun φ O) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hx₀ : x₀ = O
  · rw [hx₀, ContinuousAt, radialMapFun, dite_eq_left rfl, Metric.tendsto_nhds]
    intro η hη
    let Wset : Set (UnitSphere n × ℝ) := {p | |φ p.1 p.2| < η}
    have hWopen : IsOpen Wset :=
      isOpen_lt (continuous_abs.comp hφ_cont) continuous_const
    have hsub : (Set.univ : Set (UnitSphere n)) ×ˢ ({0} : Set ℝ) ⊆ Wset := by
      rintro ⟨ξ, t⟩ ⟨_, ht⟩
      rw [Set.mem_singleton_iff] at ht
      subst ht
      simp [Wset, hφ_zero ξ, hη]
    obtain ⟨U, V, _, hV_open, hU_univ, h0V, hUV⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton hWopen hsub
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hV_open 0 (h0V rfl)
    filter_upwards [Metric.ball_mem_nhds O hδ_pos] with x hx
    by_cases hxO : x = O
    · rw [hxO]; simp [radialMapFun, hη]
    · simp only [radialMapFun, dite_eq_right hxO]
      rw [dist_eq_norm, norm_add_smul_sub]
      have hnorm : ‖x - O‖ ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
        simpa [Metric.mem_ball, dist_eq_norm] using hx
      exact hUV (Set.mk_mem_prod (hU_univ (Set.mem_univ _)) (hδ_sub hnorm))
  · let g : ({O}ᶜ : Set (Euc n)) → Euc n := fun y =>
      O + φ (unitDir O y.1 y.2) ‖y.1 - O‖ • (unitDir O y.1 y.2 : Euc n)
    have hdir_cont : Continuous (fun y : ({O}ᶜ : Set (Euc n)) => unitDir O y.1 y.2) := by
      refine Continuous.subtype_mk ?_ _
      exact (continuousOn_unitDir_val O).comp_continuous continuous_subtype_val (fun y => y.2)
    have hscalar_cont : Continuous (fun y : ({O}ᶜ : Set (Euc n)) =>
        φ (unitDir O y.1 y.2) ‖y.1 - O‖) :=
      hφ_cont.comp (hdir_cont.prodMk (continuous_subtype_val.sub continuous_const).norm)
    have hg_cont : Continuous g :=
      continuous_const.add (hscalar_cont.smul (continuous_subtype_val.comp hdir_cont))
    have hopen : IsOpen ({O}ᶜ : Set (Euc n)) := isOpen_compl_singleton
    have hcontOn : ContinuousOn (radialMapFun φ O) ({O}ᶜ) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : Set.domRestrict ({O}ᶜ) (radialMapFun φ O) = g := by
        funext ⟨y, hy⟩
        exact dite_eq_right hy
      rw [heq]
      exact hg_cont
    exact hcontOn.continuousAt (hopen.mem_nhds hx₀)

private lemma radialMapFun_comp {n : ℕ} {φ ψ : UnitSphere n → ℝ → ℝ} (O : Euc n)
    (hφ_pos : ∀ ξ t, 0 < t → 0 < φ ξ t)
    (hcomp : ∀ ξ t, 0 ≤ t → ψ ξ (φ ξ t) = t) (x : Euc n) :
    radialMapFun ψ O (radialMapFun φ O x) = x := by
  by_cases hxO : x = O
  · rw [hxO]; simp [radialMapFun]
  · simp only [radialMapFun, dite_eq_right hxO]
    have ht_pos : 0 < ‖x - O‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxO)
    set ξ := unitDir O x hxO
    set s := φ ξ ‖x - O‖
    have hs_pos : 0 < s := hφ_pos ξ ‖x - O‖ ht_pos
    have hyO : O + s • (ξ : Euc n) ≠ O := add_smul_ne_center O hs_pos ξ
    rw [dite_eq_right hyO, unitDir_add_smul O hs_pos ξ hyO, norm_add_smul_sub, abs_of_pos hs_pos,
      hcomp ξ ‖x - O‖ ht_pos.le]
    exact unitDir_spec O x hxO

/-- Construct a radial homeomorphism `Euc n ≃ₜ Euc n` from mutually inverse radial profiles `φ, ψ`. -/
private noncomputable def radialHomeomorph {n : ℕ} (O : Euc n)
    (φ ψ : UnitSphere n → ℝ → ℝ)
    (hφ_cont : Continuous (Function.uncurry φ)) (hψ_cont : Continuous (Function.uncurry ψ))
    (hφ_zero : ∀ ξ, φ ξ 0 = 0) (hψ_zero : ∀ ξ, ψ ξ 0 = 0)
    (hφ_pos : ∀ ξ t, 0 < t → 0 < φ ξ t) (hψ_pos : ∀ ξ t, 0 < t → 0 < ψ ξ t)
    (hleft : ∀ ξ t, 0 ≤ t → ψ ξ (φ ξ t) = t)
    (hright : ∀ ξ t, 0 ≤ t → φ ξ (ψ ξ t) = t) :
    Euc n ≃ₜ Euc n where
  toFun := radialMapFun φ O
  invFun := radialMapFun ψ O
  left_inv := radialMapFun_comp O hφ_pos hleft
  right_inv := radialMapFun_comp O hψ_pos hright
  continuous_toFun := continuous_radialMapFun O hφ_cont hφ_zero
  continuous_invFun := continuous_radialMapFun O hψ_cont hψ_zero

/-! ## Section 5: Euclidean radial projection and contraction inequalities -/

/-- Radial projection onto the sphere of radius `r > 0` from the exterior is 1-Lipschitz. -/
private lemma norm_radialProj_sub_le {n : ℕ} {r : ℝ} (hr : 0 < r) {u v : Euc n}
    (hu : r ≤ ‖u‖) (hv : r ≤ ‖v‖) :
    ‖(r / ‖u‖) • u - (r / ‖v‖) • v‖ ≤ ‖u - v‖ := by
  have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le hr hu
  have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le hr hv
  set a := ‖u‖
  set b := ‖v‖
  have hab : r ^ 2 ≤ a * b := by nlinarith
  have hcs : inner ℝ u v ≤ a * b := real_inner_le_norm u v
  have hnu : ‖(r / a) • u‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hu_pos), div_mul_cancel₀ _ hu_pos.ne']
  have hnv : ‖(r / b) • v‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hv_pos), div_mul_cancel₀ _ hv_pos.ne']
  have hinner : inner ℝ ((r / a) • u) ((r / b) • v) = (r ^ 2 / (a * b)) * inner ℝ u v := by
    rw [inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    ring
  have hsq : ‖(r / a) • u - (r / b) • v‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, hnu, hnv, hinner]
    have hcoeff : 0 ≤ 1 - r ^ 2 / (a * b) := by
      rw [sub_nonneg, div_le_one (mul_pos hu_pos hv_pos)]
      exact hab
    have hmul : (1 - r ^ 2 / (a * b)) * inner ℝ u v ≤ (1 - r ^ 2 / (a * b)) * (a * b) :=
      mul_le_mul_of_nonneg_left hcs hcoeff
    have hprod : (1 - r ^ 2 / (a * b)) * (a * b) = a * b - r ^ 2 := by
      have hab_ne : a * b ≠ 0 := (mul_pos hu_pos hv_pos).ne'
      field_simp [hab_ne]
    nlinarith [sq_nonneg (a - b)]
  nlinarith [norm_nonneg ((r / a) • u - (r / b) • v), norm_nonneg (u - v)]

/-- Contracting `u` radially toward the origin while staying outside the ball of radius `r`
does not increase the distance to any point `v` inside the ball of radius `r`. -/
private lemma norm_radialShrink_sub_le {n : ℕ} {r lam : ℝ} {u v : Euc n}
    (hv : ‖v‖ ≤ r) (hlu : r ≤ lam * ‖u‖) (hl1 : lam ≤ 1) :
    ‖lam • u - v‖ ≤ ‖u - v‖ := by
  have hr_nonneg : 0 ≤ r := le_trans (norm_nonneg v) hv
  have hu_ge : r ≤ ‖u‖ := le_trans hlu (mul_le_of_le_one_left (norm_nonneg u) hl1)
  have hcs : inner ℝ u v ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
  have hinner : inner ℝ (lam • u) v = lam * inner ℝ u v := by
    rw [inner_smul_left]; simp
  have hsq : ‖lam • u - v‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hinner]
    have h2 : 2 * inner ℝ u v ≤ (1 + lam) * ‖u‖ ^ 2 := by
      have h1 : 2 * inner ℝ u v ≤ 2 * (‖u‖ * r) := by nlinarith [norm_nonneg u]
      have h2' : 2 * (‖u‖ * r) ≤ (1 + lam) * ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
      linarith
    have hdiff : ‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2 -
        (lam ^ 2 * ‖u‖ ^ 2 - 2 * (lam * inner ℝ u v) + ‖v‖ ^ 2) =
        (1 - lam) * ((1 + lam) * ‖u‖ ^ 2 - 2 * inner ℝ u v) := by ring
    have hnonneg : 0 ≤ (1 - lam) * ((1 + lam) * ‖u‖ ^ 2 - 2 * inner ℝ u v) :=
      mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr h2)
    linarith
  nlinarith [norm_nonneg (lam • u - v), norm_nonneg (u - v)]

/-! ## Section 6: Starlike Shrinking Lemma (BKKPR Lemmas 9.12 & 9.13 = MOR Lemma 3.1) -/

/-- One inward step of the nested starlike-ball construction: given `r_next` with
`E ⊆ interior (starlikeBall O r_next)` and `starlikeBall O r_next ⊆ OpenUnitBall n`, find a
smaller continuous positive radial function `r_prev < r_next` so that any bounded `S ∈ T`
meeting `starlikeBall O r_prev` is completely contained in `interior (starlikeBall O r_next)`. -/
private lemma exists_nested_starlike_step {n : ℕ} (hn : 0 < n) {O : Euc n} {E : Set (Euc n)}
    (hE : IsStarlikeAt O E)
    {T : Set (Set (Euc n))} (hT_closed : ∀ S ∈ T, IsClosed S)
    (hT_disj : ∀ S ∈ T, Disjoint S E)
    (hT_null : ∀ ε > 0, {S ∈ T | ε < Metric.diam S}.Finite)
    {r_next : UnitSphere n → ℝ} (hr_cont : Continuous r_next) (hr_pos : ∀ ξ, 0 < r_next ξ)
    (hE_int : E ⊆ interior (starlikeBall O r_next))
    (hsub_ball : starlikeBall O r_next ⊆ OpenUnitBall n) :
    ∃ r_prev : UnitSphere n → ℝ,
      Continuous r_prev ∧
      (∀ ξ, 0 < r_prev ξ) ∧
      (∀ ξ, r_prev ξ < r_next ξ) ∧
      E ⊆ interior (starlikeBall O r_prev) ∧
      starlikeBall O r_prev ⊆ interior (starlikeBall O r_next) ∧
      ∀ S ∈ T, Bornology.IsBounded S →
        (S ∩ starlikeBall O r_prev).Nonempty → S ⊆ interior (starlikeBall O r_next) := by
  let W := interior (starlikeBall O r_next)
  let K := Wᶜ
  have hK_closed : IsClosed K := isOpen_interior.isClosed_compl
  have hK_ne : K.Nonempty := by
    obtain ⟨ξ⟩ := nonempty_unitSphere_of_pos hn
    refine ⟨(ξ : Euc n), ?_⟩
    intro hmem
    have hball : (ξ : Euc n) ∈ OpenUnitBall n := hsub_ball (interior_subset hmem)
    rw [OpenUnitBall, Metric.mem_ball, dist_zero_right, norm_unitSphere] at hball
    exact lt_irrefl 1 hball
  have hE_ne : E.Nonempty := ⟨O, hE.2.2.1⟩
  obtain ⟨e₀, he₀E, hmin⟩ :=
    hE.1.exists_isMinOn hE_ne (Metric.continuous_infDist_pt K).continuousOn
  set d := Metric.infDist e₀ K
  have hd_pos : 0 < d := by
    refine (hK_closed.notMem_iff_infDist_pos hK_ne).mp ?_
    exact fun hK => hK (hE_int he₀E)
  have hdist_ge : ∀ x ∈ E, ∀ y ∈ K, d ≤ dist x y := by
    intro x hx y hy
    exact le_trans (hmin hx) (Metric.infDist_le_dist_of_mem hy)
  let N : Set (Euc n) := {x | Metric.infDist x E < d / 2}
  have hN_open : IsOpen N := isOpen_lt (Metric.continuous_infDist_pt E) continuous_const
  have hE_sub_N : E ⊆ N := by
    intro x hx
    change Metric.infDist x E < d / 2
    rw [Metric.infDist_zero_of_mem hx]
    exact half_pos hd_pos
  have hN_sub_W : N ⊆ W := by
    intro x hx
    by_contra hxK
    have hle : d ≤ Metric.infDist x E := by
      rw [Metric.le_infDist hE_ne]
      intro e he
      rw [dist_comm]
      exact hdist_ge e he x hxK
    have hxlt : Metric.infDist x E < d / 2 := hx
    linarith
  let Bad : Set (Set (Euc n)) := {S ∈ T | d / 2 < Metric.diam S}
  have hBad_fin : Bad.Finite := hT_null (d / 2) (half_pos hd_pos)
  let F : Set (Euc n) := ⋃ S ∈ Bad, S
  have hF_closed : IsClosed F := hBad_fin.isClosed_biUnion fun S hS => hT_closed S hS.1
  let U' : Set (Euc n) := N \ F
  have hU'_open : IsOpen U' := hN_open.sdiff hF_closed
  have hE_sub_U' : E ⊆ U' := by
    intro x hx
    refine ⟨hE_sub_N hx, ?_⟩
    intro hxF
    rcases Set.mem_iUnion₂.mp hxF with ⟨S, hSBad, hxS⟩
    exact Set.disjoint_left.mp (hT_disj S hSBad.1) hxS hx
  obtain ⟨r_prev, hrp_cont, hrp_pos, _, hE_int_prev, hball_sub_U'⟩ :=
    exists_starlikeBall_between hE hU'_open hE_sub_U'
  have hball_sub_W : starlikeBall O r_prev ⊆ W :=
    fun x hx => hN_sub_W (hball_sub_U' hx).1
  refine ⟨r_prev, hrp_cont, hrp_pos, ?_, hE_int_prev, hball_sub_W, ?_⟩
  · intro ξ
    have hx_mem : O + r_prev ξ • (ξ : Euc n) ∈ W :=
      hball_sub_W (Or.inr ⟨ξ, r_prev ξ, (hrp_pos ξ).le, le_rfl, rfl⟩)
    rw [show W = openStarlikeBall O r_next from interior_starlikeBall hr_cont hr_pos] at hx_mem
    have hxO : O + r_prev ξ • (ξ : Euc n) ≠ O := add_smul_ne_center O (hrp_pos ξ) ξ
    have hlt := (mem_openStarlikeBall_iff_of_ne hxO).mp hx_mem
    rwa [unitDir_add_smul O (hrp_pos ξ) ξ hxO, norm_add_smul_sub, abs_of_pos (hrp_pos ξ)] at hlt
  · intro S hST hSbdd ⟨x, hxS, hxprev⟩ y hyS
    by_contra hyK
    have hxU' : x ∈ U' := hball_sub_U' hxprev
    have hxN : Metric.infDist x E < d / 2 := hxU'.1
    obtain ⟨e, heE, hxe⟩ := (Metric.infDist_lt_iff hE_ne).mp hxN
    have hde : d ≤ dist e y := hdist_ge e heE y hyK
    have hxy : d / 2 < dist x y := by
      have htri : dist e y ≤ dist e x + dist x y := dist_triangle e x y
      rw [dist_comm e x] at htri
      linarith
    have hdiam : d / 2 < Metric.diam S :=
      lt_of_lt_of_le hxy (Metric.dist_le_diam_of_mem hSbdd hxS hyS)
    have hSBad : S ∈ Bad := ⟨hST, hdiam⟩
    exact hxU'.2 (Set.mem_iUnion₂.mpr ⟨S, hSBad, hxS⟩)

/-- Nested downward chain of starlike balls `u 0 ⊃ u 1 ⊃ ...` constructed by iterating
`exists_nested_starlike_step`. -/
private structure StarlikeNode {n : ℕ} (O : Euc n) (E : Set (Euc n)) where
  r : UnitSphere n → ℝ
  cont : Continuous r
  pos : ∀ ξ, 0 < r ξ
  E_sub : E ⊆ interior (starlikeBall O r)
  sub_ball : starlikeBall O r ⊆ OpenUnitBall n

private lemma exists_nested_starlike_chain {n : ℕ} (hn : 0 < n) {O : Euc n} {E : Set (Euc n)}
    (hE : IsStarlikeAt O E)
    {T : Set (Set (Euc n))} (hT_closed : ∀ S ∈ T, IsClosed S)
    (hT_disj : ∀ S ∈ T, Disjoint S E)
    (hT_null : ∀ ε > 0, {S ∈ T | ε < Metric.diam S}.Finite)
    (L : ℕ) (hL : 1 ≤ L) (node0 : StarlikeNode O E) :
    ∃ v : Fin (L + 1) → UnitSphere n → ℝ,
      (∀ ξ, v 0 ξ = 0) ∧
      (∀ ξ, v (Fin.last L) ξ = node0.r ξ) ∧
      (∀ k, Continuous (v k)) ∧
      (∀ (i : Fin L) ξ, v i.castSucc ξ < v i.succ ξ) ∧
      (E ⊆ interior (starlikeBall O (v ⟨1, Nat.lt_succ_of_le hL⟩))) ∧
      (∀ (i : Fin L), 1 ≤ i.val →
        ∀ S ∈ T, Bornology.IsBounded S →
          (S ∩ starlikeBall O (v i.castSucc)).Nonempty →
          S ⊆ interior (starlikeBall O (v i.succ))) := by
  let stepFn : ∀ (nd : StarlikeNode O E),
      { next : StarlikeNode O E //
        (∀ ξ, next.r ξ < nd.r ξ) ∧
        (∀ S ∈ T, Bornology.IsBounded S →
          (S ∩ starlikeBall O next.r).Nonempty → S ⊆ interior (starlikeBall O nd.r)) } :=
    fun nd =>
      let h := exists_nested_starlike_step hn hE hT_closed hT_disj hT_null
        nd.cont nd.pos nd.E_sub nd.sub_ball
      ⟨⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.1,
        (Classical.choose_spec h).2.2.2.1,
        fun x hx => nd.sub_ball (interior_subset ((Classical.choose_spec h).2.2.2.2.1 hx))⟩,
       (Classical.choose_spec h).2.2.1, (Classical.choose_spec h).2.2.2.2.2⟩
  let u : ℕ → StarlikeNode O E := fun k => Nat.rec node0 (fun _ prev => (stepFn prev).1) k
  have hu_lt : ∀ k ξ, (u (k + 1)).r ξ < (u k).r ξ := fun k ξ => (stepFn (u k)).2.1 ξ
  have hu_iso : ∀ k S, S ∈ T → Bornology.IsBounded S →
      (S ∩ starlikeBall O (u (k + 1)).r).Nonempty → S ⊆ interior (starlikeBall O (u k).r) :=
    fun k S hST hSbdd hne => (stepFn (u k)).2.2 S hST hSbdd hne
  let v : Fin (L + 1) → UnitSphere n → ℝ := fun k ξ =>
    if k = 0 then 0 else (u (L - k.val)).r ξ
  refine ⟨v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ; simp [v]
  · intro ξ
    have hLne : Fin.last L ≠ (0 : Fin (L + 1)) := by
      intro h
      have hval : L = 0 := congrArg Fin.val h
      omega
    simp [v, hLne, u]
  · intro k
    by_cases hk : k = 0
    · simpa [v, hk] using continuous_const
    · simpa [v, hk] using (u (L - k.val)).cont
  · intro i ξ
    by_cases hi : i.castSucc = (0 : Fin (L + 1))
    · have hi0 : i.val = 0 := congrArg Fin.val hi
      have his : i.succ ≠ 0 := Fin.succ_ne_zero i
      simp only [v, hi, ↓reduceIte, his, Fin.val_succ, hi0]
      exact (u (L - (0 + 1))).pos ξ
    · have his : i.succ ≠ 0 := Fin.succ_ne_zero i
      have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp only [v, hi, ↓reduceIte, his, Fin.val_castSucc, Fin.val_succ]
      have hsub : L - i.val = (L - (i.val + 1)) + 1 := by omega
      rw [hsub]
      exact hu_lt (L - (i.val + 1)) ξ
  · have h1ne : (⟨1, Nat.lt_succ_of_le hL⟩ : Fin (L + 1)) ≠ 0 := by
      intro h
      have hval : 1 = 0 := congrArg Fin.val h
      exact Nat.one_ne_zero hval
    have h1 : v ⟨1, Nat.lt_succ_of_le hL⟩ = (u (L - 1)).r := by
      ext ξ; simp [v, h1ne]
    rw [h1]
    exact (u (L - 1)).E_sub
  · intro i hi S hST hSbdd hne
    have hi0 : i.castSucc ≠ 0 := by
      intro h; have hval : i.val = 0 := congrArg Fin.val h; omega
    have hi1 : i.succ ≠ 0 := Fin.succ_ne_zero i
    have hv1 : v i.castSucc = (u (L - i.val)).r := by
      ext ξ; simp [v, hi0]
    have hv2 : v i.succ = (u (L - (i.val + 1))).r := by
      ext ξ; simp [v, hi1]
    rw [hv1] at hne
    rw [hv2]
    have hsub : L - i.val = (L - (i.val + 1)) + 1 := by omega
    rw [hsub] at hne
    exact hu_iso (L - (i.val + 1)) S hST hSbdd hne

/-- **Starlike Shrinking Lemma** (BKKPR Lemmas 9.12 & 9.13 = Meier–Orson–Ray 2023, Lemma 3.1):
Given a starlike set `E` centered at `O`, an open neighborhood `U ⊆ int(Dⁿ)` of `E`, a null
collection `T` of closed sets disjoint from `E`, and `ε > 0`, there exists a homeomorphism
`h : ℝⁿ ≃ₜ ℝⁿ` fixing `Uᶜ` pointwise such that `diam(h(E)) < ε`, and for every `S ∈ T`,
either `diam(h(S)) < ε` or `h` fixes `S` pointwise. -/
theorem starlike_shrinking_lemma {n : ℕ} {O : Euc n} {E U : Set (Euc n)}
    (hE : IsStarlikeAt O E) (hU : IsOpen U) (hEU : E ⊆ U) (hU_ball : U ⊆ OpenUnitBall n)
    {T : Set (Set (Euc n))} (hT_closed : ∀ S ∈ T, IsClosed S)
    (hT_disj : ∀ S ∈ T, Disjoint S E)
    (hT_null : ∀ ε > 0, {S ∈ T | ε < Metric.diam S}.Finite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : Euc n ≃ₜ Euc n,
      (∀ x, x ∉ U → h x = x) ∧
      Metric.diam (h '' E) < ε ∧
      ∀ S ∈ T, Metric.diam (h '' S) < ε ∨ ∀ x ∈ S, h x = x := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨Homeomorph.refl _, fun _ _ => rfl, ?_, fun S _ => Or.inr (fun _ _ => rfl)⟩
    have h0 : Metric.diam ((Homeomorph.refl (Euc 0)) '' E) ≤ 0 :=
      Metric.diam_le_of_forall_dist_le le_rfl fun x _ y _ => by
        rw [Subsingleton.elim x y, dist_self]
    linarith
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  -- Choose grid size `L ≥ 4` with step `δ = 2 / L < ε / 8`
  let L : ℕ := max 4 (Nat.floor (16 / ε) + 1)
  have hL4 : 4 ≤ L := le_max_left _ _
  have hL1 : 1 ≤ L := by omega
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hL_gt : 16 / ε < (L : ℝ) := by
    have h1 : 16 / ε < (Nat.floor (16 / ε) + 1 : ℕ) := by
      push_cast
      exact Nat.lt_floor_add_one (16 / ε)
    have h2 : ((Nat.floor (16 / ε) + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_max_right 4 _
    linarith
  let δ : ℝ := 2 / (L : ℝ)
  have hδ_pos : 0 < δ := div_pos two_pos hLpos
  have hδ_lt : δ < ε / 8 := by
    dsimp [δ]
    rw [div_lt_div_iff₀ hLpos (by norm_num : (0 : ℝ) < 8)]
    have : 16 < (L : ℝ) * ε := (div_lt_iff₀ hε).mp hL_gt
    linarith
  let b : ℕ → ℝ := fun i => (i : ℝ) * δ
  have hb0 : b 0 = 0 := by simp [b]
  have hbL : b L = 2 := by
    dsimp [b, δ]
    exact mul_div_cancel₀ 2 hLpos.ne'
  have hb_mono : ∀ {i j : ℕ}, i ≤ j → b i ≤ b j := fun hij =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hδ_pos.le
  have hb_strict : ∀ {i j : ℕ}, i < j → b i < b j := fun hij =>
    mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hδ_pos
  have hb_step : ∀ i : ℕ, b (i + 1) - b i = δ := fun i => by
    dsimp [b]; push_cast; ring
  -- Step 1: Shrink `U` to `U₀` by removing the finitely many large sets in `T`
  let Large : Set (Set (Euc n)) := {S ∈ T | ε / 8 < Metric.diam S}
  have hLarge_fin : Large.Finite := hT_null (ε / 8) (by linarith)
  let FLarge : Set (Euc n) := ⋃ S ∈ Large, S
  have hFLarge_closed : IsClosed FLarge := hLarge_fin.isClosed_biUnion fun S hS => hT_closed S hS.1
  let U₀ : Set (Euc n) := U \ FLarge
  have hU₀_open : IsOpen U₀ := hU.sdiff hFLarge_closed
  have hE_U₀ : E ⊆ U₀ := by
    intro x hx
    refine ⟨hEU hx, ?_⟩
    intro hxF
    rcases Set.mem_iUnion₂.mp hxF with ⟨S, hSL, hxS⟩
    exact Set.disjoint_left.mp (hT_disj S hSL.1) hxS hx
  obtain ⟨r₀, hr₀_cont, hr₀_pos, _, hE_r₀, hr₀_sub_U₀⟩ :=
    exists_starlikeBall_between hE hU₀_open hE_U₀
  have hr₀_sub_U : starlikeBall O r₀ ⊆ U := fun x hx => (hr₀_sub_U₀ hx).1
  have hr₀_sub_ball : starlikeBall O r₀ ⊆ OpenUnitBall n := fun x hx => hU_ball (hr₀_sub_U hx)
  have hdiam_meeting_r₀ : ∀ S ∈ T, (S ∩ starlikeBall O r₀).Nonempty → Metric.diam S ≤ ε / 8 := by
    intro S hST ⟨x, hxS, hxr₀⟩
    by_contra hgt
    have hSL : S ∈ Large := ⟨hST, lt_of_not_ge hgt⟩
    exact (hr₀_sub_U₀ hxr₀).2 (Set.mem_iUnion₂.mpr ⟨S, hSL, hxS⟩)
  -- Step 2: Build the nested chain `v 0 = 0 < v 1 < ... < v L = r₀`
  let node0 : StarlikeNode O E := ⟨r₀, hr₀_cont, hr₀_pos, hE_r₀, hr₀_sub_ball⟩
  obtain ⟨v, hv0, hvL, hv_cont, hv_strict, hE_v1, hv_iso⟩ :=
    exists_nested_starlike_chain hn hE hT_closed hT_disj hT_null L hL1 node0
  have hv_mono : ∀ ξ, Monotone (fun k => v k ξ) := fun ξ =>
    Fin.monotone_iff_le_succ.mpr fun i => (hv_strict i ξ).le
  have hvL_lt_two : ∀ ξ, v (Fin.last L) ξ < 2 := by
    intro ξ
    have hvL_eq : v (Fin.last L) ξ = r₀ ξ := hvL ξ
    have hpos : 0 < v (Fin.last L) ξ := by
      rw [hvL_eq]; exact hr₀_pos ξ
    have hxU : O + v (Fin.last L) ξ • (ξ : Euc n) ∈ OpenUnitBall n := by
      apply hr₀_sub_ball
      exact Or.inr ⟨ξ, v (Fin.last L) ξ, hpos.le, hvL_eq.le, rfl⟩
    have hO : ‖O‖ < 1 := by
      simpa [OpenUnitBall, Metric.mem_ball, dist_zero_right] using hE.2.1 hE.2.2.1
    have hx : ‖O + v (Fin.last L) ξ • (ξ : Euc n)‖ < 1 := by
      simpa [OpenUnitBall, Metric.mem_ball, dist_zero_right] using hxU
    have h1 : v (Fin.last L) ξ = ‖(O + v (Fin.last L) ξ • (ξ : Euc n)) - O‖ := by
      rw [norm_add_smul_sub, abs_of_pos hpos]
    have h2 : ‖(O + v (Fin.last L) ξ • (ξ : Euc n)) - O‖ ≤
        ‖O + v (Fin.last L) ξ • (ξ : Euc n)‖ + ‖O‖ := norm_sub_le _ _
    linarith
  -- Step 3: Define clipped target knots `c` and source knots `w`
  let c : Fin (L + 1) → UnitSphere n → ℝ := fun k ξ => min (v (Fin.last L) ξ) (b k.val)
  let w : Fin (L + 1) → UnitSphere n → ℝ := fun k ξ => max (v k ξ) (c k ξ)
  have hc_cont : ∀ k, Continuous (c k) := fun k => (hv_cont (Fin.last L)).min continuous_const
  have hw_cont : ∀ k, Continuous (w k) := fun k => (hv_cont k).max (hc_cont k)
  have hc0 : ∀ ξ, c 0 ξ = 0 := fun ξ => by
    dsimp [c]; rw [hb0, min_eq_right (le_of_lt (by rw [hvL ξ]; exact hr₀_pos ξ))]
  have hw0 : ∀ ξ, w 0 ξ = 0 := fun ξ => by
    dsimp [w]; rw [hv0 ξ, hc0 ξ, max_self]
  have hcL : ∀ ξ, c (Fin.last L) ξ = v (Fin.last L) ξ := fun ξ => by
    dsimp [c]
    rw [hbL, min_eq_left (hvL_lt_two ξ).le]
  have hwL : ∀ ξ, w (Fin.last L) ξ = v (Fin.last L) ξ := fun ξ => by
    dsimp [w]; rw [hcL ξ, max_self]
  have hc_mono : ∀ ξ, Monotone (fun k => c k ξ) := fun ξ i j hij =>
    min_le_min_left _ (hb_mono hij)
  have hw_mono : ∀ ξ, Monotone (fun k => w k ξ) := fun ξ i j hij =>
    max_le_max (hv_mono ξ hij) (hc_mono ξ hij)
  have hcw_le : ∀ k ξ, c k ξ ≤ w k ξ := fun k ξ => le_max_right _ _
  have hstrict_wc : ∀ ξ (i : Fin L), w i.castSucc ξ < w i.succ ξ ↔ c i.castSucc ξ < c i.succ ξ := by
    intro ξ i
    constructor
    · intro hw_lt
      refine lt_of_le_of_ne (hc_mono ξ (Fin.castSucc_le_succ i)) ?_
      intro hceq
      have hv_le_bi : v (Fin.last L) ξ ≤ b i.val := by
        by_contra hgt
        have hbi_lt : b i.val < v (Fin.last L) ξ := lt_of_not_ge hgt
        have hc1 : c i.castSucc ξ = b i.val := min_eq_right hbi_lt.le
        have hc2 : b i.val < c i.succ ξ := lt_min hbi_lt (hb_strict (Nat.lt_succ_self i.val))
        linarith
      have hc1 : c i.castSucc ξ = v (Fin.last L) ξ := min_eq_left hv_le_bi
      have hc2 : c i.succ ξ = v (Fin.last L) ξ :=
        min_eq_left (le_trans hv_le_bi (hb_mono (Nat.le_succ i.val)))
      have hw1 : w i.castSucc ξ = v (Fin.last L) ξ := by
        dsimp [w]; rw [hc1]; exact max_eq_right (hv_mono ξ (Fin.le_last _))
      have hw2 : w i.succ ξ = v (Fin.last L) ξ := by
        dsimp [w]; rw [hc2]; exact max_eq_right (hv_mono ξ (Fin.le_last _))
      linarith
    · intro hc_lt
      exact max_lt (lt_of_lt_of_le (hv_strict i ξ) (le_max_left _ _))
        (lt_of_lt_of_le hc_lt (le_max_right _ _))
  have heq_wc : ∀ ξ (i : Fin L), w i.castSucc ξ = w i.succ ξ → c i.castSucc ξ = c i.succ ξ :=
    fun ξ i h => le_antisymm (hc_mono ξ (Fin.castSucc_le_succ i))
      (le_of_not_gt fun hlt => (lt_irrefl _) (h ▸ (hstrict_wc ξ i).mpr hlt))
  have heq_cw : ∀ ξ (i : Fin L), c i.castSucc ξ = c i.succ ξ → w i.castSucc ξ = w i.succ ξ :=
    fun ξ i h => le_antisymm (hw_mono ξ (Fin.castSucc_le_succ i))
      (le_of_not_gt fun hlt => (lt_irrefl _) (h ▸ (hstrict_wc ξ i).mp hlt))
  -- Step 4: Construct the radial homeomorphism `h : Euc n ≃ₜ Euc n`
  let φ : UnitSphere n → ℝ → ℝ := fun ξ t => pwlMap (fun k => w k ξ) (fun k => c k ξ) t
  let ψ : UnitSphere n → ℝ → ℝ := fun ξ s => pwlMap (fun k => c k ξ) (fun k => w k ξ) s
  have hφ_cont : Continuous (Function.uncurry φ) :=
    continuous_pwlMap_family hw_cont hc_cont hw_mono hc_mono heq_wc
  have hψ_cont : Continuous (Function.uncurry ψ) :=
    continuous_pwlMap_family hc_cont hw_cont hc_mono hw_mono heq_cw
  have hφ_zero : ∀ ξ, φ ξ 0 = 0 := fun ξ => pwlMap_zero (hw0 ξ) (hw_mono ξ)
  have hψ_zero : ∀ ξ, ψ ξ 0 = 0 := fun ξ => pwlMap_zero (hc0 ξ) (hc_mono ξ)
  have hφ_pos : ∀ ξ t, 0 < t → 0 < φ ξ t := fun ξ t ht =>
    pwlMap_pos_of_pos (hw0 ξ) (hc0 ξ) (hw_mono ξ) (hc_mono ξ)
      (by rw [hwL ξ, hcL ξ]) (hstrict_wc ξ) ht
  have hψ_pos : ∀ ξ t, 0 < t → 0 < ψ ξ t := fun ξ t ht =>
    pwlMap_pos_of_pos (hc0 ξ) (hw0 ξ) (hc_mono ξ) (hw_mono ξ)
      (by rw [hcL ξ, hwL ξ]) (fun i => (hstrict_wc ξ i).symm) ht
  have hleft : ∀ ξ t, 0 ≤ t → ψ ξ (φ ξ t) = t := fun ξ t ht =>
    pwlMap_comp_pwlMap hL1 (hw0 ξ) (hc0 ξ) (hw_mono ξ) (hc_mono ξ)
      (by rw [hwL ξ, hcL ξ]) (hstrict_wc ξ) ht
  have hright : ∀ ξ t, 0 ≤ t → φ ξ (ψ ξ t) = t := fun ξ t ht =>
    pwlMap_comp_pwlMap hL1 (hc0 ξ) (hw0 ξ) (hc_mono ξ) (hw_mono ξ)
      (by rw [hcL ξ, hwL ξ]) (fun i => (hstrict_wc ξ i).symm) ht
  let h : Euc n ≃ₜ Euc n :=
    radialHomeomorph O φ ψ hφ_cont hψ_cont hφ_zero hψ_zero hφ_pos hψ_pos hleft hright
  -- Helper properties of `φ` and `h`
  have hφ_mono : ∀ ξ, Monotone (φ ξ) := fun ξ => pwlMap_mono (hw_mono ξ) (hc_mono ξ)
  have hφ_le_self : ∀ ξ t, 0 ≤ t → φ ξ t ≤ t := fun ξ t ht =>
    pwlMap_le_self hL1 (hw0 ξ) (hc0 ξ) (hw_mono ξ) (by rw [hwL ξ, hcL ξ]) (heq_wc ξ)
      (fun k => hcw_le k ξ) ht
  have hφ_knot : ∀ ξ k, φ ξ (w k ξ) = c k ξ := fun ξ k =>
    pwlMap_at_knot (hc0 ξ) (hw_mono ξ) (by rw [hwL ξ, hcL ξ]) (heq_wc ξ) k
  have hφ_fix : ∀ ξ t, v (Fin.last L) ξ ≤ t → φ ξ t = t := fun ξ t ht =>
    pwlMap_of_ge_last (hc0 ξ) (hw_mono ξ) (by rw [hwL ξ, hcL ξ]) (heq_wc ξ) (by rwa [hwL ξ])
  have hnorm_h : ∀ x : Euc n, ‖h x - O‖ =
      if hx : x = O then 0 else φ (unitDir O x hx) ‖x - O‖ := by
    intro x
    change ‖radialMapFun φ O x - O‖ = _
    by_cases hx : x = O
    · simp [radialMapFun, hx]
    · simp only [radialMapFun, dite_eq_right hx]
      rw [norm_add_smul_sub, abs_of_nonneg (pwlMap_nonneg (hw_mono _) (hc_mono _) _)]
  have h_fix_outside_VL : ∀ x, x ∉ starlikeBall O r₀ → h x = x := by
    intro x hx
    have hxO : x ≠ O := fun hEq => hx (hEq ▸ mem_starlikeBall_self O r₀)
    have hgt : r₀ (unitDir O x hxO) < ‖x - O‖ :=
      lt_of_not_ge fun hle => hx ((mem_starlikeBall_iff_of_ne hxO).mpr hle)
    change radialMapFun φ O x = x
    simp only [radialMapFun, dite_eq_right hxO]
    rw [hφ_fix _ _ (by rw [hvL]; exact hgt.le), unitDir_spec]
  have h_norm_le_b_of_mem : ∀ (k : Fin (L + 1)) (x : Euc n),
      x ∈ starlikeBall O (v k) → ‖h x - O‖ ≤ b k.val := by
    intro k x hx
    rw [hnorm_h x]
    split_ifs with hxO
    · exact hb0 ▸ hb_mono (Nat.zero_le k.val)
    · set ξ := unitDir O x hxO
      have hle : ‖x - O‖ ≤ v k ξ := (mem_starlikeBall_iff_of_ne hxO).mp hx
      calc
        φ ξ ‖x - O‖ ≤ φ ξ (w k ξ) := hφ_mono ξ (le_trans hle (le_max_left _ _))
        _ = c k ξ := hφ_knot ξ k
        _ ≤ b k.val := min_le_right _ _
  -- Key displacement lemma (BKKPR Lemma 9.13): if `x ∉ V k` and `‖x - O‖ ≤ b (k + 1)`, then `‖h x - x‖ ≤ δ`
  have h_disp_small : ∀ (k : Fin (L + 1)) (x : Euc n),
      x ∉ starlikeBall O (v k) → ‖x - O‖ ≤ b (k.val + 1) → dist (h x) x ≤ δ := by
    intro k x hxnot hxb
    have hxO : x ≠ O := fun hEq => hxnot (hEq ▸ mem_starlikeBall_self O (v k))
    set ξ := unitDir O x hxO
    set t := ‖x - O‖
    have ht_pos : 0 < t := norm_pos_iff.mpr (sub_ne_zero.mpr hxO)
    have hvk_lt : v k ξ < t :=
      lt_of_not_ge fun hle => hxnot ((mem_starlikeBall_iff_of_ne hxO).mpr hle)
    have hdist_eq : dist (h x) x = t - φ ξ t := by
      change dist (radialMapFun φ O x) x = t - φ ξ t
      simp only [radialMapFun, dite_eq_right hxO]
      have hx_eq : x = O + t • (ξ : Euc n) := (unitDir_spec O x hxO).symm
      conv_lhs => rhs; rw [hx_eq]
      rw [dist_add_smul_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hφ_le_self ξ t ht_pos.le))]
    rw [hdist_eq]
    by_cases htL : v (Fin.last L) ξ ≤ t
    · rw [hφ_fix ξ t htL, sub_self]; exact hδ_pos.le
    · have ht_lt_L : t < v (Fin.last L) ξ := lt_of_not_ge htL
      have ht_lt_2 : t < b L := hbL.symm ▸ lt_trans ht_lt_L (hvL_lt_two ξ)
      -- Find `j : Fin L` with `b j < t ≤ b (j + 1)`
      obtain ⟨j, hj1, hj2⟩ := exists_knot_Ioc (a := fun m : Fin (L + 1) => b m.val)
        (by simpa [hb0] using ht_pos) ht_lt_2.le
      simp only [Fin.val_castSucc, Fin.val_succ] at hj1 hj2
      have hj_le_k : j.val ≤ k.val := by
        by_contra hgt
        have hlt : k.val + 1 ≤ j.val := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
        have hle : b (k.val + 1) ≤ b j.val := hb_mono hlt
        linarith only [hxb, hj1, hle]
      have hcj : c j.castSucc ξ = b j.val := min_eq_right (lt_trans hj1 ht_lt_L).le
      have hvj : v j.castSucc ξ < t :=
        lt_of_le_of_lt (hv_mono ξ (Fin.mk_le_mk.mpr hj_le_k)) hvk_lt
      have hwj : w j.castSucc ξ < t := max_lt hvj (hcj.symm ▸ hj1)
      have hφ_ge : b j.val ≤ φ ξ t := by
        calc
          b j.val = c j.castSucc ξ := hcj.symm
          _ = φ ξ (w j.castSucc ξ) := (hφ_knot ξ j.castSucc).symm
          _ ≤ φ ξ t := hφ_mono ξ hwj.le
      have hstep : b (j.val + 1) - b j.val = δ := hb_step j.val
      linarith only [hj2, hφ_ge, hstep]
  -- Step 5: Assemble the three conclusions of `starlike_shrinking_lemma`
  refine ⟨h, ?_, ?_, ?_⟩
  · -- (1) `h` fixes `Uᶜ`
    intro x hxU
    exact h_fix_outside_VL x (fun hx => hxU (hr₀_sub_U hx))
  · -- (2) `Metric.diam (h '' E) < ε`
    have hdiam_le : Metric.diam (h '' E) ≤ 2 * δ := by
      refine Metric.diam_le_of_forall_dist_le (by linarith only [hδ_pos]) ?_
      rintro _ ⟨x, hxE, rfl⟩ _ ⟨y, hyE, rfl⟩
      have hx1 : x ∈ starlikeBall O (v ⟨1, Nat.lt_succ_of_le hL1⟩) := interior_subset (hE_v1 hxE)
      have hy1 : y ∈ starlikeBall O (v ⟨1, Nat.lt_succ_of_le hL1⟩) := interior_subset (hE_v1 hyE)
      have hnx : ‖h x - O‖ ≤ b 1 := h_norm_le_b_of_mem ⟨1, Nat.lt_succ_of_le hL1⟩ x hx1
      have hny : ‖h y - O‖ ≤ b 1 := h_norm_le_b_of_mem ⟨1, Nat.lt_succ_of_le hL1⟩ y hy1
      have hb1 : b 1 = δ := by simp [b]
      have htri : dist (h x) (h y) ≤ dist (h x) O + dist O (h y) := dist_triangle _ O _
      rw [dist_eq_norm (h x) O, dist_comm O (h y), dist_eq_norm (h y) O] at htri
      linarith only [htri, hnx, hny, hb1]
    linarith only [hdiam_le, hδ_lt, hε]
  · -- (3) For every `S ∈ T`, either `diam (h '' S) < ε` or `h` fixes `S`
    intro S hST
    -- Unbounded `S` has unbounded `h '' S`, hence `Metric.diam (h '' S) = 0 < ε`
    by_cases hSbdd : Bornology.IsBounded S
    swap
    · left
      have hunbdd_img : ¬ Bornology.IsBounded (h '' S) := by
        intro hbdd
        have h1 : Bornology.IsBounded (S \ U) := by
          refine hbdd.subset ?_
          intro x ⟨hxS, hxU⟩
          exact ⟨x, hxS, h_fix_outside_VL x (fun hmem => hxU (hr₀_sub_U hmem))⟩
        have h2 : Bornology.IsBounded U := Metric.isBounded_ball.subset hU_ball
        have h3 : S ⊆ (S \ U) ∪ U := by
          intro x hx
          by_cases hxU : x ∈ U
          · exact Or.inr hxU
          · exact Or.inl ⟨hx, hxU⟩
        exact hSbdd ((h1.union h2).subset h3)
      have hediam : Metric.ediam (h '' S) = ⊤ :=
        not_ne_iff.mp (mt Metric.isBounded_iff_ediam_ne_top.mpr hunbdd_img)
      rw [Metric.diam, hediam, ENNReal.toReal_top]
      exact hε
    -- Bounded `S ∈ T`
    -- Case 0: `S` is disjoint from `V L = starlikeBall O r₀`
    by_cases hS_VL : (S ∩ starlikeBall O r₀).Nonempty
    swap
    · right
      intro x hxS
      refine h_fix_outside_VL x fun hxr₀ => hS_VL ⟨x, hxS, hxr₀⟩
    have hdiam_S : Metric.diam S ≤ ε / 8 := hdiam_meeting_r₀ S hST hS_VL
    left
    -- Case 1: `S` is disjoint from `V (L - 1)`
    let iLm1 : Fin (L + 1) := ⟨L - 1, by omega⟩
    by_cases hS_VLm1 : (S ∩ starlikeBall O (v iLm1)).Nonempty
    swap
    · have hdiam_le : Metric.diam (h '' S) ≤ 2 * δ + ε / 8 := by
        refine Metric.diam_le_of_forall_dist_le (by linarith only [hδ_pos, hε]) ?_
        rintro _ ⟨x, hxS, rfl⟩ _ ⟨y, hyS, rfl⟩
        have hx_not : x ∉ starlikeBall O (v iLm1) := fun hm => hS_VLm1 ⟨x, hxS, hm⟩
        have hy_not : y ∉ starlikeBall O (v iLm1) := fun hm => hS_VLm1 ⟨y, hyS, hm⟩
        have hdisp : ∀ z ∈ S, z ∉ starlikeBall O (v iLm1) → dist (h z) z ≤ δ := by
          intro z _ hz_not
          by_cases hz_in : z ∈ starlikeBall O r₀
          · have hnorm_z : ‖z - O‖ ≤ b (iLm1.val + 1) := by
              have hval : iLm1.val + 1 = L := by dsimp [iLm1]; omega
              rw [hval, hbL]
              have hz_ball : z ∈ OpenUnitBall n := hr₀_sub_ball hz_in
              have hO : ‖O‖ < 1 := by
                simpa [OpenUnitBall, Metric.mem_ball, dist_zero_right] using hE.2.1 hE.2.2.1
              have hz : ‖z‖ < 1 := by
                simpa [OpenUnitBall, Metric.mem_ball, dist_zero_right] using hz_ball
              linarith only [hO, hz, norm_sub_le z O]
            exact h_disp_small iLm1 z hz_not hnorm_z
          · rw [h_fix_outside_VL z hz_in, dist_self]; exact hδ_pos.le
        have hdx : dist (h x) x ≤ δ := hdisp x hxS hx_not
        have hdy : dist (h y) y ≤ δ := hdisp y hyS hy_not
        have hxy : dist x y ≤ ε / 8 := le_trans (Metric.dist_le_diam_of_mem hSbdd hxS hyS) hdiam_S
        have htri1 : dist (h x) (h y) ≤ dist (h x) x + dist x (h y) := dist_triangle _ _ _
        have htri2 : dist x (h y) ≤ dist x y + dist y (h y) := dist_triangle _ _ _
        rw [dist_comm y (h y)] at htri2
        linarith only [htri1, htri2, hdx, hdy, hxy]
      linarith only [hdiam_le, hδ_lt, hε]
    -- Case 2: `S` intersects `V (L - 1)`. Pick minimal `m ∈ {1, ..., L - 1}` with `S ∩ V m ≠ ∅`.
    let P : ℕ → Prop := fun m =>
      1 ≤ m ∧ ∃ hm : m < L, (S ∩ starlikeBall O (v ⟨m, Nat.lt_succ_of_lt hm⟩)).Nonempty
    have hP_ex : ∃ m, P m := ⟨L - 1, by omega, by omega, hS_VLm1⟩
    classical
    let m : ℕ := Nat.find hP_ex
    have hm_spec : P m := Nat.find_spec hP_ex
    have hm_min : ∀ k < m, ¬ P k := fun k hk => Nat.find_min hP_ex hk
    have hm1 : 1 ≤ m := hm_spec.1
    obtain ⟨hmL, hm_ne⟩ := hm_spec.2
    have hS_sub_Vi : S ⊆ starlikeBall O (v ⟨m + 1, by omega⟩) := by
      have hsub_int := hv_iso ⟨m, hmL⟩ hm1 S hST hSbdd hm_ne
      exact fun x hx => interior_subset (hsub_int hx)
    -- Subcase `m ≤ 2`: `S ⊆ V (m + 1) ⊆ V 3`, so `h '' S ⊆ B 3`
    by_cases hm2 : m ≤ 2
    · have hdiam_le : Metric.diam (h '' S) ≤ 6 * δ := by
        refine Metric.diam_le_of_forall_dist_le (by linarith only [hδ_pos]) ?_
        rintro _ ⟨x, hxS, rfl⟩ _ ⟨y, hyS, rfl⟩
        have hnx : ‖h x - O‖ ≤ b (m + 1) := h_norm_le_b_of_mem ⟨m + 1, by omega⟩ x (hS_sub_Vi hxS)
        have hny : ‖h y - O‖ ≤ b (m + 1) := h_norm_le_b_of_mem ⟨m + 1, by omega⟩ y (hS_sub_Vi hyS)
        have hbm : b (m + 1) ≤ b 3 := hb_mono (by omega)
        have hb3 : b 3 = 3 * δ := by simp [b]
        have htri : dist (h x) (h y) ≤ dist (h x) O + dist O (h y) := dist_triangle _ O _
        rw [dist_eq_norm (h x) O, dist_comm O (h y), dist_eq_norm (h y) O] at htri
        linarith only [htri, hnx, hny, hbm, hb3]
      linarith only [hdiam_le, hδ_lt, hε]
    -- Main subcase: `3 ≤ m < L`, so `2 ≤ m - 1 < m` and `i = m + 1 ≤ L`
    have hm3 : 3 ≤ m := by omega
    let im1 : Fin (L + 1) := ⟨m - 1, by omega⟩
    let ip1 : Fin (L + 1) := ⟨m + 1, by omega⟩
    have hS_disj_im1 : ∀ x ∈ S, x ∉ starlikeBall O (v im1) := by
      intro x hxS hxV
      exact hm_min (m - 1) (by omega) ⟨by omega, by omega, ⟨x, hxS, hxV⟩⟩
    have hbm1_pos : 0 < b im1.val := by
      have him1_pos : 0 < im1.val := by dsimp [im1]; omega
      exact mul_pos (Nat.cast_pos.mpr him1_pos) hδ_pos
    -- Key estimates for any `x ∈ S`:
    -- (a) If `‖x - O‖ ≤ b (m - 1)`, then `dist (h x) x ≤ δ` and `‖h x - O‖ ≤ b (m - 1)`
    have h_inside : ∀ x ∈ S, ‖x - O‖ ≤ b im1.val →
        dist (h x) x ≤ δ ∧ ‖h x - O‖ ≤ b im1.val := by
      intro x hxS hxb
      have hxnot : x ∉ starlikeBall O (v im1) := hS_disj_im1 x hxS
      have hle1 : ‖x - O‖ ≤ b (im1.val + 1) := le_trans hxb (hb_mono (Nat.le_succ _))
      refine ⟨h_disp_small im1 x hxnot hle1, ?_⟩
      rw [hnorm_h x]
      split_ifs with hxO
      · exact hbm1_pos.le
      · exact le_trans (hφ_le_self _ _ (norm_nonneg _)) hxb
    -- (b) If `b (m - 1) < ‖x - O‖`, then `b (m - 1) ≤ ‖h x - O‖ ≤ min (b (m + 1)) ‖x - O‖`
    have h_outside : ∀ x ∈ S, b im1.val < ‖x - O‖ →
        b im1.val ≤ ‖h x - O‖ ∧ ‖h x - O‖ ≤ b ip1.val ∧ ‖h x - O‖ ≤ ‖x - O‖ := by
      intro x hxS hxb
      have hxnot : x ∉ starlikeBall O (v im1) := hS_disj_im1 x hxS
      have hxO : x ≠ O := fun hEq => hxnot (hEq ▸ mem_starlikeBall_self O (v im1))
      set ξ := unitDir O x hxO
      set t := ‖x - O‖
      have hv_lt : v im1 ξ < t :=
        lt_of_not_ge fun hle => hxnot ((mem_starlikeBall_iff_of_ne hxO).mpr hle)
      have hnorm_eq : ‖h x - O‖ = φ ξ t := by
        rw [hnorm_h x, dite_eq_right hxO]
      refine ⟨?_, h_norm_le_b_of_mem ip1 x (hS_sub_Vi hxS), ?_⟩
      · rw [hnorm_eq]
        by_cases htL : v (Fin.last L) ξ ≤ t
        · rw [hφ_fix ξ t htL]; exact hxb.le
        · have hcm1 : c im1 ξ = b im1.val := min_eq_right (lt_trans hxb (lt_of_not_ge htL)).le
          have hwm1 : w im1 ξ < t := max_lt hv_lt (hcm1.symm ▸ hxb)
          calc
            b im1.val = c im1 ξ := hcm1.symm
            _ = φ ξ (w im1 ξ) := (hφ_knot ξ im1).symm
            _ ≤ φ ξ t := hφ_mono ξ hwm1.le
      · rw [hnorm_eq]
        exact hφ_le_self ξ t (norm_nonneg _)
    -- Combine all subcases for `x, y ∈ S`
    have hdiam_le : Metric.diam (h '' S) ≤ 4 * δ + ε / 8 := by
      refine Metric.diam_le_of_forall_dist_le (by linarith only [hδ_pos, hε]) ?_
      rintro _ ⟨x, hxS, rfl⟩ _ ⟨y, hyS, rfl⟩
      have hxy : dist x y ≤ ε / 8 := le_trans (Metric.dist_le_diam_of_mem hSbdd hxS hyS) hdiam_S
      by_cases hx_in : ‖x - O‖ ≤ b im1.val <;> by_cases hy_in : ‖y - O‖ ≤ b im1.val
      · -- Subcase 2a: both `x, y ∈ B (m - 1)`
        have hdx := (h_inside x hxS hx_in).1
        have hdy := (h_inside y hyS hy_in).1
        have htri1 : dist (h x) (h y) ≤ dist (h x) x + dist x (h y) := dist_triangle _ _ _
        have htri2 : dist x (h y) ≤ dist x y + dist y (h y) := dist_triangle _ _ _
        rw [dist_comm y (h y)] at htri2
        linarith only [htri1, htri2, hdx, hdy, hxy, hδ_pos]
      · -- Subcase 2c (symmetric): `x ∈ B (m - 1)`, `y ∉ B (m - 1)`
        have ⟨hdx, hnx_le⟩ := h_inside x hxS hx_in
        have ⟨hny_ge, _, hny_le⟩ := h_outside y hyS (lt_of_not_ge hy_in)
        have hyO : y ≠ O := fun hEq =>
          (not_lt_of_ge hbm1_pos.le) (by simpa [hEq] using lt_of_not_ge hy_in)
        have hty_pos : 0 < ‖y - O‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyO)
        set lam := ‖h y - O‖ / ‖y - O‖
        have hhy_eq : h y - O = lam • (y - O) := by
          change radialMapFun φ O y - O = _
          simp only [radialMapFun, dite_eq_right hyO, add_sub_cancel_left]
          have hnorm_y : ‖h y - O‖ = φ (unitDir O y hyO) ‖y - O‖ := by
            rw [hnorm_h y, dite_eq_right hyO]
          dsimp only [lam]
          rw [hnorm_y]
          simp only [unitDir, smul_smul, div_eq_mul_inv]
        have hshrink : ‖h y - h x‖ ≤ ‖y - h x‖ := by
          have h1 : h y - h x = lam • (y - O) - (h x - O) := by rw [← hhy_eq]; abel
          have h2 : y - h x = (y - O) - (h x - O) := by abel
          rw [h1, h2]
          refine norm_radialShrink_sub_le hnx_le ?_ ?_
          · dsimp [lam]; rwa [div_mul_cancel₀ _ hty_pos.ne']
          · dsimp [lam]; exact (div_le_one hty_pos).mpr hny_le
        rw [dist_comm, dist_eq_norm]
        have htri : ‖y - h x‖ ≤ dist y x + dist x (h x) := by
          rw [← dist_eq_norm]; exact dist_triangle y x (h x)
        rw [dist_comm y x, dist_comm x (h x)] at htri
        linarith only [hshrink, htri, hxy, hdx, hδ_pos]
      · -- Subcase 2c: `x ∉ B (m - 1)`, `y ∈ B (m - 1)`
        have ⟨hdy, hny_le⟩ := h_inside y hyS hy_in
        have ⟨hnx_ge, _, hnx_le⟩ := h_outside x hxS (lt_of_not_ge hx_in)
        have hxO : x ≠ O := fun hEq =>
          (not_lt_of_ge hbm1_pos.le) (by simpa [hEq] using lt_of_not_ge hx_in)
        have htx_pos : 0 < ‖x - O‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxO)
        set lam := ‖h x - O‖ / ‖x - O‖
        have hhx_eq : h x - O = lam • (x - O) := by
          change radialMapFun φ O x - O = _
          simp only [radialMapFun, dite_eq_right hxO, add_sub_cancel_left]
          have hnorm_x : ‖h x - O‖ = φ (unitDir O x hxO) ‖x - O‖ := by
            rw [hnorm_h x, dite_eq_right hxO]
          dsimp only [lam]
          rw [hnorm_x]
          simp only [unitDir, smul_smul, div_eq_mul_inv]
        have hshrink : ‖h x - h y‖ ≤ ‖x - h y‖ := by
          have h1 : h x - h y = lam • (x - O) - (h y - O) := by rw [← hhx_eq]; abel
          have h2 : x - h y = (x - O) - (h y - O) := by abel
          rw [h1, h2]
          refine norm_radialShrink_sub_le hny_le ?_ ?_
          · dsimp [lam]; rwa [div_mul_cancel₀ _ htx_pos.ne']
          · dsimp [lam]; exact (div_le_one htx_pos).mpr hnx_le
        rw [dist_eq_norm]
        have htri : ‖x - h y‖ ≤ dist x y + dist y (h y) := by
          rw [← dist_eq_norm]; exact dist_triangle x y (h y)
        rw [dist_comm y (h y)] at htri
        linarith only [hshrink, htri, hxy, hdy, hδ_pos]
      · -- Subcase 2b: both `x, y ∉ B (m - 1)`
        have hx_gt : b im1.val < ‖x - O‖ := lt_of_not_ge hx_in
        have hy_gt : b im1.val < ‖y - O‖ := lt_of_not_ge hy_in
        have ⟨hnx_ge, hnx_le, _⟩ := h_outside x hxS hx_gt
        have ⟨hny_ge, hny_le, _⟩ := h_outside y hyS hy_gt
        have hxO : x ≠ O := fun hEq =>
          (not_lt_of_ge hbm1_pos.le) (by simpa [hEq] using hx_gt)
        have hyO : y ≠ O := fun hEq =>
          (not_lt_of_ge hbm1_pos.le) (by simpa [hEq] using hy_gt)
        set ξx := unitDir O x hxO
        set ξy := unitDir O y hyO
        let x' : Euc n := O + b im1.val • (ξx : Euc n)
        let y' : Euc n := O + b im1.val • (ξy : Euc n)
        have hgap : b ip1.val - b im1.val = 2 * δ := by
          have h1 : ip1.val = im1.val + 1 + 1 := by dsimp [ip1, im1]; omega
          rw [h1]
          linarith only [hb_step (im1.val + 1), hb_step im1.val]
        have hdx' : dist (h x) x' ≤ 2 * δ := by
          change dist (radialMapFun φ O x) x' ≤ 2 * δ
          simp only [radialMapFun, dite_eq_right hxO, x']
          rw [dist_add_smul_eq]
          have hnorm_x : ‖h x - O‖ = φ ξx ‖x - O‖ := by rw [hnorm_h x, dite_eq_right hxO]
          rw [← hnorm_x, abs_of_nonneg (sub_nonneg.mpr hnx_ge)]
          linarith only [hnx_le, hgap]
        have hdy' : dist (h y) y' ≤ 2 * δ := by
          change dist (radialMapFun φ O y) y' ≤ 2 * δ
          simp only [radialMapFun, dite_eq_right hyO, y']
          rw [dist_add_smul_eq]
          have hnorm_y : ‖h y - O‖ = φ ξy ‖y - O‖ := by rw [hnorm_h y, dite_eq_right hyO]
          rw [← hnorm_y, abs_of_nonneg (sub_nonneg.mpr hny_ge)]
          linarith only [hny_le, hgap]
        have hx'y' : dist x' y' ≤ dist x y := by
          rw [dist_eq_norm, dist_eq_norm]
          have h1 : x' - y' =
              (b im1.val / ‖x - O‖) • (x - O) - (b im1.val / ‖y - O‖) • (y - O) := by
            simp only [x', y', ξx, ξy, unitDir, add_sub_add_left_eq_sub, smul_smul, div_eq_mul_inv]
          have h2 : x - y = (x - O) - (y - O) := by abel
          rw [h1, h2]
          exact norm_radialProj_sub_le hbm1_pos hx_gt.le hy_gt.le
        have htri1 : dist (h x) (h y) ≤ dist (h x) x' + dist x' (h y) := dist_triangle _ _ _
        have htri2 : dist x' (h y) ≤ dist x' y' + dist y' (h y) := dist_triangle _ _ _
        rw [dist_comm y' (h y)] at htri2
        linarith only [htri1, htri2, hdx', hdy', hx'y', hxy]
    linarith only [hdiam_le, hδ_lt, hε]

/-- Subtype version of `starlike_shrinking_lemma` on the closed unit ball `Dⁿ = ClosedUnitBall n`:
every `S ∈ T` is a closed subset of `Dⁿ` disjoint from `E`, and the resulting shrinking
homeomorphism is `h : ClosedUnitBall n ≃ₜ ClosedUnitBall n` fixing points outside `U`. -/
theorem starlike_shrinking_lemma_closedBall {n : ℕ} {O : Euc n} {E U : Set (Euc n)}
    (hE : IsStarlikeAt O E) (hU : IsOpen U) (hEU : E ⊆ U) (hU_ball : U ⊆ OpenUnitBall n)
    {T : Set (Set (Euc n))} (hT_closed : ∀ S ∈ T, IsClosed S)
    (hT_ball : ∀ S ∈ T, S ⊆ ClosedUnitBall n)
    (hT_disj : ∀ S ∈ T, Disjoint S E)
    (hT_null : ∀ ε > 0, {S ∈ T | ε < Metric.diam S}.Finite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ClosedUnitBall n ≃ₜ ClosedUnitBall n,
      (∀ x : ClosedUnitBall n, (x : Euc n) ∉ U → h x = x) ∧
      Metric.diam (h '' ((↑) ⁻¹' E)) < ε ∧
      ∀ S ∈ T,
        Metric.diam (h '' ((↑) ⁻¹' S)) < ε ∨
        ∀ x : ClosedUnitBall n, (x : Euc n) ∈ S → h x = x := by
  obtain ⟨h, hfix, hdiamE, hT_out⟩ :=
    starlike_shrinking_lemma hE hU hEU hU_ball hT_closed hT_disj hT_null hε
  have hU_closed : U ⊆ ClosedUnitBall n := fun x hx =>
    Metric.ball_subset_closedBall (hU_ball hx)
  have hiff : ∀ x : Euc n, x ∈ ClosedUnitBall n ↔ h x ∈ ClosedUnitBall n := by
    intro x
    constructor
    · intro hx
      by_contra hnot
      have hfx : h (h x) = h x := hfix (h x) (fun hU' => hnot (hU_closed hU'))
      rw [h.injective hfx] at hnot
      exact hnot hx
    · intro hhx
      by_contra hnot
      have hfx : h x = x := hfix x (fun hU' => hnot (hU_closed hU'))
      exact hnot (hfx ▸ hhx)
  let hB : ClosedUnitBall n ≃ₜ ClosedUnitBall n := h.subtype hiff
  have hval_img : ∀ A : Set (Euc n), A ⊆ ClosedUnitBall n →
      ((↑) : ClosedUnitBall n → Euc n) '' (hB '' ((↑) ⁻¹' A)) = h '' A := by
    intro A hA
    ext y
    constructor
    · rintro ⟨_, ⟨x, hxA, rfl⟩, rfl⟩
      exact ⟨x.1, hxA, rfl⟩
    · rintro ⟨x, hxA, rfl⟩
      exact ⟨hB ⟨x, hA hxA⟩, ⟨⟨x, hA hxA⟩, hxA, rfl⟩, rfl⟩
  have hdiam_eq : ∀ A : Set (Euc n), A ⊆ ClosedUnitBall n →
      Metric.diam (hB '' ((↑) ⁻¹' A)) = Metric.diam (h '' A) := by
    intro A hA
    rw [← (isometry_subtype_coe (s := ClosedUnitBall n)).diam_image, hval_img A hA]
  refine ⟨hB, ?_, ?_, ?_⟩
  · intro x hxU
    exact Subtype.ext (hfix x.1 hxU)
  · rw [hdiam_eq E (fun x hx => Metric.ball_subset_closedBall (hE.2.1 hx))]
    exact hdiamE
  · intro S hST
    rcases hT_out S hST with hdiamS | hfixS
    · left
      rw [hdiam_eq S (hT_ball S hST)]
      exact hdiamS
    · right
      intro x hxS
      exact Subtype.ext (hfixS x.1 hxS)

end Poincare4DModern.Decomposition
