import MajorantComposition
import NullStarLikeRel
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic
noncomputable section
set_option autoImplicit false
namespace Poincare4D.AnnularLayers
open Set Topology Filter Metric
open Poincare4D (LargeFiberValues)

theorem countable_nontrivial {X Y : Type} [MetricSpace X] (q : X → Y)
    (hn : ∀ δ : ℝ, 0 < δ → (LargeFiberValues q δ).Finite) :
    {y | (q ⁻¹' {y}).Nontrivial}.Countable := by
  apply (countable_iUnion (fun n : ℕ => (hn (1/(n+1)) (by positivity)).countable)).mono
  rintro y ⟨x,hx,z,hz,hxz⟩
  obtain ⟨n,hn'⟩ := exists_nat_one_div_lt (dist_pos.2 hxz)
  exact mem_iUnion.2 ⟨n,x,z,hx,hz,hn'.le⟩

theorem avoiding_sequence (N : Set ℝ) (hN : N.Countable) :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ StrictAnti a ∧
      Tendsto a atTop (𝓝 0) ∧ (1/2 : ℝ) < a 0 ∧ ∀ n, a n ∉ N := by
  have hex : ∀ n : ℕ, ∃ c ∈ Nᶜ, (1/2 : ℝ)^(n+1) < c ∧ c < (1/2 : ℝ)^n := by
    intro n
    apply (hN.dense_compl ℝ).exists_between
    rw [pow_succ]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1/2) n]
  choose a ha using hex
  have hp : ∀ n, 0 < a n := fun n => (pow_pos (by norm_num) _).trans (ha n).2.1
  have hlim : Tendsto a atTop (𝓝 0) :=
    squeeze_zero (fun n => (hp n).le) (fun n => (ha n).2.2.le)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  refine ⟨a,hp,strictAnti_nat_of_succ_lt (fun n => ?_),hlim,?_,fun n => (ha n).1⟩
  · exact (ha (n+1)).2.2.trans (ha n).2.1
  · simpa using (ha 0).2.1

/-- Closed compact bands on an open subspace of a compact metric space. -/
structure ScalarBandCover {Y : Type} [MetricSpace Y] (V N : Set Y) where
  band : ℕ → Set Y
  wall : ℕ → Set Y
  closed_band : ∀ n, IsClosed (band n)
  compact_band : ∀ n, IsCompact (band n)
  closed_wall : ∀ n, IsClosed (wall n)
  inside : ∀ n, band n ⊆ V
  cover : ⋃ n, band n = V
  locallyFinite : LocallyFinite (fun n => Subtype.val ⁻¹' band n : ℕ → Set ↥V)
  overlap : ∀ i j, i ≠ j → band i ∩ band j ⊆ wall i
  avoid : ∀ n, Disjoint (wall n) N
  inner : ∀ n, band n ∩ N ⊆ interior (band n)

theorem scalarBandCover_exists {Y : Type} [MetricSpace Y] [CompactSpace Y]
    (V : Set Y) (hV : IsOpen V) (N : Set Y) (hN : N.Countable) :
    Nonempty (ScalarBandCover V N) := by
  classical
  have hG : ∃ G : Y → ℝ, Continuous G ∧ (∀ y, 0 ≤ G y ∧ G y ≤ 1/2) ∧
      ∀ y, 0 < G y ↔ y ∈ V := by
    by_cases hne : Vᶜ.Nonempty
    · refine ⟨fun y => min (1/2) (infDist y Vᶜ), continuous_const.min (continuous_infDist_pt _),?_,?_⟩
      · intro y
        exact ⟨le_min (by norm_num) infDist_nonneg,min_le_left _ _⟩
      · intro y
        rw [lt_min_iff]
        have he := hV.isClosed_compl.notMem_iff_infDist_pos hne (x := y)
        simp only [mem_compl_iff,not_not] at he
        constructor
        · exact fun h => he.2 h.2
        · exact fun h => ⟨by norm_num,he.1 h⟩
    · refine ⟨fun _ => 1/2,continuous_const,fun _ => by norm_num,?_⟩
      intro y
      have hy : y ∈ V := by by_contra hy; exact hne ⟨y,hy⟩
      simp [hy]
  obtain ⟨G,hGc,hGb,hGp⟩ := hG
  obtain ⟨a,hap,haa,halim,ha0,haN⟩ := avoiding_sequence (G '' N) (hN.image G)
  let S : ℕ → Set Y := fun n => {y | a (n+1) ≤ G y ∧ G y ≤ a n}
  let W : ℕ → Set Y := fun n => {y | G y = a n ∨ G y = a (n+1)}
  have hSc : ∀ n, IsClosed (S n) := fun n =>
    (isClosed_le continuous_const hGc).inter (isClosed_le hGc continuous_const)
  have hSin : ∀ n, S n ⊆ V := fun n y hy => (hGp y).1 ((hap (n+1)).trans_le hy.1)
  have hcover : ⋃ n, S n = V := by
    ext y
    constructor
    · intro hy
      obtain ⟨n,hn⟩ := mem_iUnion.1 hy
      exact hSin n hn
    · intro hy
      have hgpos := (hGp y).2 hy
      have hex : ∃ n, a n < G y := (halim.eventually (gt_mem_nhds hgpos)).exists
      have hzero : Nat.find hex ≠ 0 := by
        intro he
        have hh := Nat.find_spec hex
        rw [he] at hh
        linarith [(hGb y).2]
      obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hzero
      apply mem_iUnion.2
      refine ⟨n,?_,?_⟩
      · have hh := Nat.find_spec hex
        rw [hn] at hh
        exact hh.le
      · apply le_of_not_gt
        exact Nat.find_min hex (by omega)
  have hlf : LocallyFinite (fun n => Subtype.val ⁻¹' S n : ℕ → Set ↥V) := by
    intro y
    let O : Set ↥V := {z | G y / 2 < G z}
    have hpos : 0 < G y := (hGp y).2 y.2
    have hO : O ∈ 𝓝 y :=
      (isOpen_lt continuous_const (hGc.comp continuous_subtype_val)).mem_nhds (by dsimp [O]; linarith)
    obtain ⟨n,hn⟩ := eventually_atTop.1 (halim.eventually (gt_mem_nhds (by linarith : 0 < G y / 2)))
    refine ⟨O,hO,(Set.finite_Iio n).subset ?_⟩
    rintro j ⟨z,hz,hzo⟩
    change j < n
    by_contra hj
    have hj' := hn j (le_of_not_gt hj)
    change G y / 2 < G z at hzo
    exact (not_lt_of_ge hz.2) (hj'.trans hzo)
  have hwall : ∀ n, Disjoint (W n) N := by
    intro n
    rw [Set.disjoint_left]
    rintro y (he | he) hy
    · exact haN n ⟨y,hy,he⟩
    · exact haN (n+1) ⟨y,hy,he⟩
  refine ⟨⟨S,W,hSc,fun n => (hSc n).isCompact,fun n =>
    (isClosed_eq hGc continuous_const).union (isClosed_eq hGc continuous_const),
    hSin,hcover,hlf,?_,hwall,?_⟩⟩
  · intro i j hij y hy
    rcases lt_or_gt_of_ne hij with hij | hji
    · have hle : a j ≤ a (i+1) := haa.antitone (by omega)
      exact Or.inr (le_antisymm (hy.2.2.trans hle) hy.1.1)
    · have hle : a i ≤ a (j+1) := haa.antitone (by omega)
      exact Or.inl (le_antisymm hy.1.2 (hle.trans hy.2.1))
  · intro n y hy
    have hw : y ∉ W n := fun hw => Set.disjoint_left.1 (hwall n) hw hy.2
    have hlo : a (n+1) < G y := lt_of_le_of_ne hy.1.1 (fun he => hw (Or.inr he.symm))
    have hhi : G y < a n := lt_of_le_of_ne hy.1.2 (fun he => hw (Or.inl he))
    exact mem_interior.2 ⟨{z | a (n+1) < G z ∧ G z < a n},fun z hz => ⟨hz.1.le,hz.2.le⟩,
      (isOpen_lt continuous_const hGc).inter (isOpen_lt hGc continuous_const),⟨hlo,hhi⟩⟩
end Poincare4D.AnnularLayers
