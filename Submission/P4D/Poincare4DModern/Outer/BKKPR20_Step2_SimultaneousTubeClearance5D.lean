import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_CoreSlabNeighborhood5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Simultaneous positive normal shrinking in a locally finite collection
of prescribed block neighborhoods. Only finitely many compact block zones
meet any individual original tube. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop

abbrev Step2TubeDomain := unitSphere 3 × Metric.closedBall (0 : Euc 2) 2

def step2ScaleTube {M : Type} (T : Step2TubeDomain → M) (ρ : ℝ)
    (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 2) : Step2TubeDomain → M :=
  fun p => T (p.1, ⟨ρ • p.2.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]⟩)

/-- Choose all tube shrink ratios simultaneously, so that each active
tube fits in its prescribed open block and every inactive tube avoids
the closed block zone. No uniform lower bound on the ratios is needed. -/
theorem exists_simultaneous_block_tube_clearance
    {M κ β : Type} [TopologicalSpace M]
    (T : κ → Step2TubeDomain → M) (hT : ∀ k, Continuous (T k))
    (S : β → Set κ) (U K : β → Set M)
    (hUopen : ∀ b, IsOpen (U b)) (hKclosed : ∀ b, IsClosed (K b))
    (hUK : ∀ b, U b ⊆ K b) (hKlf : LocallyFinite K)
    (hactive : ∀ b k, k ∈ S b → ∀ θ : unitSphere 3,
      T k (θ, ⟨0, mem_closedBall_self (by norm_num)⟩) ∈ U b)
    (hinactive : ∀ b k, k ∉ S b → ∀ θ : unitSphere 3,
      T k (θ, ⟨0, mem_closedBall_self (by norm_num)⟩) ∉ K b) :
    ∃ (ρ : κ → ℝ) (hρ : ∀ k, 0 < ρ k) (hρle : ∀ k, ρ k ≤ 1 / 2),
      (∀ b k, k ∈ S b → Set.range (step2ScaleTube (T k) (ρ k) (hρ k) (hρle k)) ⊆ U b) ∧
      (∀ b k, k ∉ S b → Disjoint (K b)
        (Set.range (step2ScaleTube (T k) (ρ k) (hρ k) (hρle k)))) := by
  classical
  letI : CompactSpace (unitSphere 3) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  letI : CompactSpace (Metric.closedBall (0 : Euc 2) 2) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 2)
  let J (k : κ) : Set β := {b | (K b ∩ Set.range (T k)).Nonempty}
  have hJ (k : κ) : (J k).Finite := hKlf.finite_nonempty_inter_compact (isCompact_range (hT k))
  let Z (k : κ) (b : β) : Set M := if k ∈ S b then U b else (K b)ᶜ
  have hZopen (k : κ) (b : β) : IsOpen (Z k b) := by
    dsimp only [Z]
    split_ifs
    · exact hUopen b
    · exact (hKclosed b).isOpen_compl
  let O (k : κ) := ⋂ b ∈ (hJ k).toFinset, Z k b
  have hOopen (k : κ) : IsOpen (O k) :=
    isOpen_biInter_finset fun b _ => hZopen k b
  have hcore (k : κ) (θ : unitSphere 3) :
      T k (θ, ⟨0, mem_closedBall_self (by norm_num)⟩) ∈ O k := by
    apply mem_iInter₂.mpr
    intro b _
    dsimp only [Z]
    split_ifs with h
    · exact hactive b k h θ
    · exact hinactive b k h θ
  have hex (k : κ) : ∃ (ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 2),
      Set.range (step2ScaleTube (T k) ρ hρ hρle) ⊆ O k := by
    obtain ⟨ρ, hρ, hρle, hFit⟩ :=
      exists_scaledTube_range_subset_open (T k) (hT k) (hOopen k) (hcore k)
    refine ⟨ρ, hρ, hρle, ?_⟩
    rintro _ ⟨⟨θ, w⟩, rfl⟩
    exact hFit θ w
  choose ρ hρ hρle hfit using hex
  refine ⟨ρ, hρ, hρle, ?_, ?_⟩
  · intro b k hk x hx
    obtain ⟨p, rfl⟩ := hx
    let z := T k (p.1, ⟨0, mem_closedBall_self (by norm_num)⟩)
    have hb : b ∈ J k := ⟨z, hUK b (hactive b k hk p.1), mem_range_self _⟩
    have hz := hfit k (mem_range_self p)
    have hb' : b ∈ (hJ k).toFinset := (Set.Finite.mem_toFinset (hJ k)).mpr hb
    have hm := mem_iInter₂.mp hz b hb'
    simpa only [Z, if_pos hk] using hm
  · intro b k hk
    apply Set.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨p, rfl⟩ := hx'
    have hR : step2ScaleTube (T k) (ρ k) (hρ k) (hρle k) p ∈ Set.range (T k) := ⟨_, rfl⟩
    have hb : b ∈ J k := ⟨_, hx, hR⟩
    have hb' : b ∈ (hJ k).toFinset := (Set.Finite.mem_toFinset (hJ k)).mpr hb
    have hm := mem_iInter₂.mp (hfit k (mem_range_self p)) b hb'
    have hn : step2ScaleTube (T k) (ρ k) (hρ k) (hρle k) p ∉ K b := by
      simpa only [Z, if_neg hk, mem_compl_iff] using hm
    exact hn hx

#print axioms exists_simultaneous_block_tube_clearance

end Poincare4DModern.Outer
