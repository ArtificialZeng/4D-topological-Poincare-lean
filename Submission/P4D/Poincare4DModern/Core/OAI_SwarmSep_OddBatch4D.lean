import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_Assemble4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Topological part of the second round: once the first geometric
round produces mutually disjoint compact odd-shell carriers, local
finiteness lets us choose all second-round working open sets at once,
inside their assigned bands and off any closed protected set. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open scoped ContDiff Manifold
open Poincare4DModern.DiffTop

/-- Locally finite, pairwise disjoint compacta have disjoint open
neighborhoods even for infinite families. The prescribed open set can
vary with the label. -/
theorem sepLocallyFinite_disjointOpen
    {M : Type} [MetricSpace M] {I : Type}
    (A U : I → Set M) (hA : ∀ i, IsCompact (A i)) (hLF : LocallyFinite A)
    (hPw : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hUo : ∀ i, IsOpen (U i)) (hAU : ∀ i, A i ⊆ U i) :
    ∃ V : I → Set M, (∀ i, IsOpen (V i)) ∧ (∀ i, A i ⊆ V i) ∧
      (∀ i, V i ⊆ U i) ∧ Pairwise (fun i j => Disjoint (V i) (V j)) := by
  classical
  let R (i : I) := ⋃ j : {j : I // j ≠ i}, A j.1
  have hRc (i : I) : IsClosed (R i) :=
    (hLF.comp_injective Subtype.val_injective).isClosed_iUnion fun j => (hA j.1).isClosed
  have hsubR (i j : I) (h : j ≠ i) : A j ⊆ R i :=
    subset_iUnion (fun j : {j : I // j ≠ i} => A j.1) ⟨j,h⟩
  let V (i : I) := if (A i).Nonempty then
    if (R i).Nonempty then U i ∩ {x : M | Metric.infDist x (A i) < Metric.infDist x (R i)}
    else U i
    else ∅
  refine ⟨V,?_,?_,?_,?_⟩
  · intro i
    dsimp only [V]; split_ifs
    · exact (hUo i).inter (isOpen_lt (Metric.continuous_infDist_pt _) (Metric.continuous_infDist_pt _))
    · exact hUo i
    · exact isOpen_empty
  · intro i x hx
    dsimp only [V]
    rw [ite_eq_left (show (A i).Nonempty from ⟨x,hx⟩)]
    split_ifs with hne
    · refine ⟨hAU i hx,?_⟩
      change Metric.infDist x (A i) < Metric.infDist x (R i)
      rw [Metric.infDist_zero_of_mem hx]
      apply ((hRc i).notMem_iff_infDist_pos hne).mp
      intro hr
      obtain ⟨j,hj⟩ := mem_iUnion.mp hr
      exact Set.disjoint_left.mp (hPw j.2) hj hx
    · exact hAU i hx
  · intro i
    dsimp only [V]; split_ifs
    · exact inter_subset_left
    · exact Subset.rfl
    · exact empty_subset _
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    by_cases hi : (A i).Nonempty
    · by_cases hj : (A j).Nonempty
      · have hr_i : (R i).Nonempty := hj.mono (hsubR i j hij.symm)
        have hr_j : (R j).Nonempty := hi.mono (hsubR j i hij)
        have hdi : Metric.infDist x (A i) < Metric.infDist x (R i) := by
          dsimp only [V] at hxi
          rw [ite_eq_left hi,ite_eq_left hr_i] at hxi
          exact hxi.2
        have hdj : Metric.infDist x (A j) < Metric.infDist x (R j) := by
          dsimp only [V] at hxj
          rw [ite_eq_left hj,ite_eq_left hr_j] at hxj
          exact hxj.2
        have h1 : Metric.infDist x (R i) ≤ Metric.infDist x (A j) :=
          Metric.infDist_le_infDist_of_subset (hsubR i j hij.symm) hj
        have h2 : Metric.infDist x (R j) ≤ Metric.infDist x (A i) :=
          Metric.infDist_le_infDist_of_subset (hsubR j i hij) hi
        linarith
      · dsimp only [V] at hxj
        rw [ite_eq_right hj] at hxj
        exact hxj
    · dsimp only [V] at hxi
      rw [ite_eq_right hi] at hxi
      exact hxi

section OddShells

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

def sepOddCarrier (OG : TwoScaleProp16_1Output P δ_out η_fill)
    (A : OG.κ → Set M) (q : ℕ) : Set M :=
  ⋃ k : {k : OG.κ // sepGropeShell OG k = 2*q+1}, A k.1

/-- Grouping a locally finite family by odd shell preserves local finiteness.
Each odd group is compact if the individual carriers are compact. -/
theorem sepOddCarrier_compact_lf
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNlf : LocallyFinite N₀) (A : OG.κ → Set M)
    (hAc : ∀ k, IsCompact (A k)) (hAlf : LocallyFinite A) :
    (∀ q, IsCompact (sepOddCarrier OG A q)) ∧ LocallyFinite (sepOddCarrier OG A) := by
  classical
  constructor
  · intro q
    let _ : Fintype {k : OG.κ // sepGropeShell OG k = 2*q+1} :=
      (sepGropeShell_fiber_finite hGW hNlf (2*q+1)).fintype
    exact isCompact_iUnion fun k : {k : OG.κ // sepGropeShell OG k = 2*q+1} => hAc k.1
  · intro x
    obtain ⟨V,hV,hF⟩ := hAlf x
    refine ⟨V,hV,?_⟩
    apply (hF.image (fun k => sepGropeShell OG k / 2)).subset
    rintro q ⟨y,hy,hyV⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp hy
    refine ⟨k.1,⟨y,hk,hyV⟩,?_⟩
    have he : sepGropeShell OG k.1 = 2*q+1 := k.2
    change sepGropeShell OG k.1 / 2 = q
    rw [he]
    omega

/-- Given round-zero compact odd-shell packets, clear of a closed protected
set and mutually disjoint across distinct odd shells, obtain the disjoint
round-one neighborhoods in the exact controlled bands. This is the
topological scheduling step; the first-round geometry supplies hPw. -/
theorem sepOddCarrier_roundOneOpen
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNlf : LocallyFinite N₀) (A : OG.κ → Set M)
    (hAc : ∀ k, IsCompact (A k)) (hAlf : LocallyFinite A)
    (Z : Set M) (hZc : IsClosed Z)
    (hClear : ∀ k, Disjoint (A k) Z)
    (hBand : ∀ k, A k ⊆ r ⁻¹' sepShellBand δ_out (sepGropeShell OG k))
    (hPw : ∀ k l, sepGropeShell OG k % 2 = 1 → sepGropeShell OG l % 2 = 1 →
      sepGropeShell OG k ≠ sepGropeShell OG l → Disjoint (A k) (A l)) :
    ∃ V : ℕ → Set M,
      (∀ q, IsOpen (V q)) ∧ (∀ q, sepOddCarrier OG A q ⊆ V q) ∧
      (∀ q, V q ⊆ r ⁻¹' sepOddBand δ_out q \ Z) ∧
      Pairwise (fun q q' => Disjoint (V q) (V q')) ∧
      (∀ q, HasControlDiameter r δ_out (V q)) := by
  obtain ⟨hC,hLF⟩ := sepOddCarrier_compact_lf hGW hNlf A hAc hAlf
  let U (q : ℕ) := r ⁻¹' sepOddBand δ_out q \ Z
  have hUo (q : ℕ) : IsOpen (U q) :=
    ((isOpen_sepOddBand δ_out q).preimage P.continuous_r).sdiff hZc
  have hAU (q : ℕ) : sepOddCarrier OG A q ⊆ U q := by
    intro x hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    refine ⟨?_,fun hz => Set.disjoint_left.mp (hClear k.1) hk hz⟩
    have he : sepGropeShell OG k.1 = 2*q+1 := k.2
    have hb := hBand k.1 hk
    change r x ∈ sepShellBand δ_out (sepGropeShell OG k.1) at hb
    rw [he] at hb
    have hm : (2*q+1) % 2 ≠ 0 := by omega
    have hd : (2*q+1) / 2 = q := by omega
    change r x ∈ sepOddBand δ_out q
    simpa only [sepShellBand,ite_eq_right hm,hd] using hb
  have hAPw : Pairwise (fun i j => Disjoint (sepOddCarrier OG A i) (sepOddCarrier OG A j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hi hj
    obtain ⟨k,hk⟩ := mem_iUnion.mp hi
    obtain ⟨l,hl⟩ := mem_iUnion.mp hj
    have he1 : sepGropeShell OG k.1 = 2*i+1 := k.2
    have he2 : sepGropeShell OG l.1 = 2*j+1 := l.2
    exact Set.disjoint_left.mp (hPw k.1 l.1 (by omega) (by omega) (by omega)) hk hl
  obtain ⟨V,hVo,hAV,hVU,hVp⟩ :=
    sepLocallyFinite_disjointOpen (sepOddCarrier OG A) U hC hLF hAPw hUo hAU
  exact ⟨V,hVo,hAV,hVU,hVp,fun q =>
    (hasControlDiameter_sepOddBand δ_out q).mono ((hVU q).trans sdiff_subset)⟩

end OddShells
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.sepLocallyFinite_disjointOpen
#print axioms Poincare4DModern.Core.sepOddCarrier_roundOneOpen
