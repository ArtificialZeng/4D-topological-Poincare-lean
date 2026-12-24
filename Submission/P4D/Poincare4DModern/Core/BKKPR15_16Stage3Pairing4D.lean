import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3GlobalIteration4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4Prop16_1Builder4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Combinatorial Whitney pairing for the clean Stage 3 discs

Choose one ordering of the two distinct disc indices and, on each single
disc, one half of its symmetric self-double-point set. Pair positive and
negative preimages in these sets using algebraic balance. This constructs
the labels for the Whitney discs, not the Whitney discs themselves.
-/

set_option autoImplicit false

noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

/-- Pair all disc–disc and disc self-intersections after the Casson stage.
The covering conclusion records both tagged preimages, up to swapping.
The construction uses one orientation of each sheet pair and one half of
each symmetric self-intersection set; the theorem does not assert uniqueness
of the covering witness or construct disjoint boundary arcs. -/
theorem exists_stage3_whitney_doublePoint_pairs_of_casson
    (A : Stage3CassonGeometricData P δ) :
    ∃ (κ : Type) (pair : κ → Stage3WhitneyDoublePointPair P A.F),
      ∀ i j (x y : ClosedD2), (i, x) ≠ (j, y) →
        (A.F i).core x = (A.F j).core y →
        ∃ k s,
          (((pair k).firstDisc, (pair k).firstPoint s) = (i, x) ∧
            ((pair k).secondDisc, (pair k).secondPoint s) = (j, y)) ∨
          (((pair k).firstDisc, (pair k).firstPoint s) = (j, y) ∧
            ((pair k).secondDisc, (pair k).secondPoint s) = (i, x)) := by
  classical
  obtain ⟨enum, henum⟩ := @exists_injective_nat ι P.countable_index
  let sig (i j : ι) (p : ClosedD2 × ClosedD2) :=
    manifoldTransverseSign4D P.orient (discCoreMap4D (A.F i))
      (discCoreMap4D (A.F j)) p.1.1 p.2.1
  let D (i : ι) : Set (ClosedD2 × ClosedD2) :=
    {p | p.1 ≠ p.2 ∧ (A.F i).core p.1 = (A.F i).core p.2}
  have hhalf (i : ι) :
      ∃ H : Set (ClosedD2 × ClosedD2), H ⊆ D i ∧
        Disjoint H (Prod.swap '' H) ∧ D i = H ∪ Prod.swap '' H ∧
        IsAlgebraicallyBalanced H (sig i i) := by
    refine IsAlgebraicallyBalanced.unordered_of_symmetric (A.FF_self_balanced i)
      (fun p hp => hp.1) (fun p hp => ⟨hp.1.symm, hp.2.symm⟩) ?_
    intro p hp
    change sig i i (p.2, p.1) = sig i i p
    dsimp [sig]
    apply manifoldTransverseSign4D_swap P.orient
    rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]
    exact hp.2
  choose H hHsub hHdisj hHunion hHbal using hhalf
  let C (i j : ι) : Set (ClosedD2 × ClosedD2) :=
    if i = j then H i else if enum i < enum j then
      {p | (A.F i).core p.1 = (A.F j).core p.2}
    else ∅
  have hCbal (i j : ι) : IsAlgebraicallyBalanced (C i j) (sig i j) := by
    by_cases hij : i = j
    · subst j
      simpa [C] using hHbal i
    · by_cases hlt : enum i < enum j
      · simpa [C, hij, hlt, sig] using A.FF_ne_balanced i j hij
      · simpa [C, hij, hlt] using IsAlgebraicallyBalanced.empty (sig i j)
  have hCsub (i j : ι) (p : ClosedD2 × ClosedD2) (hp : p ∈ C i j) :
      (i, p.1) ≠ (j, p.2) ∧ (A.F i).core p.1 = (A.F j).core p.2 := by
    by_cases hij : i = j
    · subst j
      have hp' : p ∈ H i := by simpa [C] using hp
      have h : p ∈ D i := hHsub i hp'
      exact ⟨fun heq => h.1 (congrArg Prod.snd heq), h.2⟩
    · by_cases hlt : enum i < enum j
      · refine ⟨fun heq => hij (congrArg Prod.fst heq), ?_⟩
        simpa [C, hij, hlt] using hp
      · have : p ∈ (∅ : Set (ClosedD2 × ClosedD2)) := by simpa [C, hij, hlt] using hp
        exact this.elim
  let Pos (i j : ι) := {p : ClosedD2 × ClosedD2 // p ∈ C i j ∧ sig i j p = 1}
  let Neg (i j : ι) := {p : ClosedD2 × ClosedD2 // p ∈ C i j ∧ sig i j p = -1}
  let e (i j : ι) : Pos i j ≃ Neg i j := (hCbal i j).2.2.some
  let κ := Σ i : ι, Σ j : ι, Pos i j
  let pt (k : κ) (s : Bool) : ClosedD2 × ClosedD2 :=
    if s then k.2.2.1 else (e k.1 k.2.1 k.2.2).1
  have hpt (k : κ) (s : Bool) : pt k s ∈ C k.1 k.2.1 := by
    cases s
    · simpa [pt] using (e k.1 k.2.1 k.2.2).2.1
    · simpa [pt] using k.2.2.2.1
  have hsign (k : κ) (s : Bool) : sig k.1 k.2.1 (pt k s) = signToInt s := by
    cases s
    · simpa [pt, signToInt] using (e k.1 k.2.1 k.2.2).2.2
    · simpa [pt, signToInt] using k.2.2.2.2
  let pair (k : κ) : Stage3WhitneyDoublePointPair P A.F :=
    { firstDisc := k.1
      secondDisc := k.2.1
      firstPoint := fun s => (pt k s).1
      secondPoint := fun s => (pt k s).2
      distinct := fun s => (hCsub _ _ _ (hpt k s)).1
      same_image := fun s => (hCsub _ _ _ (hpt k s)).2
      signed := hsign k }
  have hhit (i j : ι) (p : ClosedD2 × ClosedD2) (hp : p ∈ C i j) :
      ∃ k : κ, ∃ s : Bool,
        ((pair k).firstDisc, (pair k).firstPoint s) = (i, p.1) ∧
        ((pair k).secondDisc, (pair k).secondPoint s) = (j, p.2) := by
    rcases (hCbal i j).2.1 p hp with hpos | hneg
    · let k : κ := ⟨i, j, ⟨p, hp, hpos⟩⟩
      exact ⟨k, true, rfl, rfl⟩
    · let q : Neg i j := ⟨p, hp, hneg⟩
      let k : κ := ⟨i, j, (e i j).symm q⟩
      refine ⟨k, false, ?_, ?_⟩
      · change (i, ((e i j) ((e i j).symm q)).1.1) = (i, p.1)
        rw [Equiv.apply_symm_apply]
      · change (j, ((e i j) ((e i j).symm q)).1.2) = (j, p.2)
        rw [Equiv.apply_symm_apply]
  refine ⟨κ, pair, ?_⟩
  intro i j x y hne heq
  by_cases hij : i = j
  · subst j
    have hxy : x ≠ y := fun h => hne (by rw [h])
    have hmem : (x, y) ∈ D i := ⟨hxy, heq⟩
    rw [hHunion i] at hmem
    rcases hmem with hH | ⟨p, hp, hp_eq⟩
    · have hp : (x, y) ∈ C i i := by simpa [C] using hH
      obtain ⟨k, s, h1, h2⟩ := hhit i i (x, y) hp
      exact ⟨k, s, Or.inl ⟨h1, h2⟩⟩
    · have hp' : p ∈ C i i := by simpa [C] using hp
      obtain ⟨k, s, h1, h2⟩ := hhit i i p hp'
      have hx : p.2 = x := congrArg Prod.fst hp_eq
      have hy : p.1 = y := congrArg Prod.snd hp_eq
      exact ⟨k, s, Or.inr ⟨by simpa [hy] using h1, by simpa [hx] using h2⟩⟩
  · have henum_ne : enum i ≠ enum j := fun h => hij (henum h)
    rcases lt_or_gt_of_ne henum_ne with hlt | hgt
    · have hp : (x, y) ∈ C i j := by simpa [C, hij, hlt] using heq
      obtain ⟨k, s, h1, h2⟩ := hhit i j (x, y) hp
      exact ⟨k, s, Or.inl ⟨h1, h2⟩⟩
    · have hp : (y, x) ∈ C j i := by simpa [C, (show j ≠ i from fun h => hij h.symm), hgt] using heq.symm
      obtain ⟨k, s, h1, h2⟩ := hhit j i (y, x) hp
      exact ⟨k, s, Or.inr ⟨h1, h2⟩⟩

/-- The exact coverage field required by Stage3CleanDualOutput. -/
theorem exists_stage3_whitney_doublePoint_pairs_cover_of_casson
    (A : Stage3CassonGeometricData P δ) :
    ∃ (κ : Type) (pair : κ → Stage3WhitneyDoublePointPair P A.F),
      ∀ i j (x y : ClosedD2), (i, x) ≠ (j, y) →
        (A.F i).core x = (A.F j).core y →
        ∃ k s, (A.F i).core x =
          (A.F (pair k).firstDisc).core ((pair k).firstPoint s) := by
  obtain ⟨κ, pair, hcover⟩ := exists_stage3_whitney_doublePoint_pairs_of_casson A
  refine ⟨κ, pair, ?_⟩
  intro i j x y hne heq
  obtain ⟨k, s, h | h⟩ := hcover i j x y hne heq
  · exact ⟨k, s, (congrArg (fun p : ι × ClosedD2 => (A.F p.1).core p.2) h.1).symm⟩
  · exact ⟨k, s, heq.trans (congrArg (fun p : ι × ClosedD2 => (A.F p.1).core p.2) h.1).symm⟩

#print axioms exists_stage3_whitney_doublePoint_pairs_of_casson
#print axioms exists_stage3_whitney_doublePoint_pairs_cover_of_casson

end Poincare4DModern.Core
