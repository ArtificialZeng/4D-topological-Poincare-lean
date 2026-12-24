import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18PushDownAcrossCaps4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Local finite actual core separation by successive ambient slides.
A processed cap is fixed when processing every later one. The
remaining target caps are the original ones, so no additional
triple points or finite-intersection assumptions are needed. This
does not promise that the separated cores miss the parent bodies. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

theorem exists_finite_coreSeparatedCaps
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {I : Type} [Finite I] (b : I → FramedDiskBoundary M K)
    (C : ∀ i, SmoothCap4D (b i))
    {N : Set M} (hNo : IsOpen N) (hNK : Disjoint N K)
    (hCN : ∀ i, range (C i).disc.framing ⊆ N)
    (hBoundary : ∀ i j, i ≠ j → Disjoint (range (C i).disc.core) (range (b j).map))
    (hSelfFin : ∀ i, {u : Euc2 | u ∈ ClosedD2 ∧ ∃ v ∈ ClosedD2, v ≠ u ∧
      (C i).zeroSheetPush u = (C i).zeroSheetPush v}.Finite)
    (hCrossFin : ∀ i j, i ≠ j → {u : Euc2 | u ∈ ClosedD2 ∧
      (C i).zeroSheetPush u ∈ range (C j).disc.core}.Finite)
    (hSingle : ∀ i j, i ≠ j → ∀ u ∈ ClosedD2,
      (C i).zeroSheetPush u ∈ range (C j).disc.core →
      ∀ v ∈ ClosedD2, (C i).zeroSheetPush u = (C i).zeroSheetPush v → v = u)
    (hNoTriple : ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      Disjoint (range (C i).disc.core ∩ range (C j).disc.core) (range (C l).disc.core)) :
    ∃ (E : ∀ i, SmoothCap4D (b i)) (Φ : I → SmoothDiffeo4D M),
      Pairwise (fun i j => Disjoint (range (E i).disc.core) (range (E j).disc.core)) ∧
      (∀ i, range (E i).disc.framing ⊆ N) ∧
      (∀ i x, x ∉ N → Φ i x = x) ∧
      (∀ i (p : attachingRegion), Φ i ((b i).map p) = (b i).map p) ∧
      (∀ i p, (E i).disc.framing p = Φ i ((C i).disc.framing p)) ∧
      (∀ i u, (E i).disc.core u = Φ i ((C i).disc.core u)) := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  have hCoreSub (i : I) : range (C i).disc.core ⊆ range (C i).disc.framing := by
    rintro _ ⟨u,rfl⟩
    exact ⟨(u,⟨0,mem_closedBall_self zero_le_one⟩),rfl⟩
  have hBaseCore (i : I) (u : Euc2) (hu : u ∈ ClosedD2) :
      (C i).zeroSheetPush u ∈ range (C i).disc.core :=
    ⟨⟨u,hu⟩,((C i).zeroSheetPush_eq_core ⟨u,hu⟩).symm⟩
  have hBaseBoundary (i : I) {u : Euc2} (hu : u ∈ BoundaryS1) :
      (C i).zeroSheetPush u ∈ range (b i).map := by
    let p : attachingRegion := ⟨(⟨u,sphere_subset_closedBall hu⟩,⟨0,mem_closedBall_self zero_le_one⟩),hu⟩
    refine ⟨p,?_⟩
    rw [← (C i).disc.agrees_boundary p,← (C i).disc.extMap_eq p.1]
    rfl
  have hind (s : Finset I) : ∃ (E : ∀ i, SmoothCap4D (b i)) (Φ : I → SmoothDiffeo4D M),
      (∀ i, i ∉ s → E i = C i) ∧
      (∀ i, i ∈ s → ∀ j, i ≠ j → Disjoint (range (E i).disc.core) (range (E j).disc.core)) ∧
      (∀ i, range (E i).disc.framing ⊆ N) ∧
      (∀ i x, x ∉ N → Φ i x = x) ∧
      (∀ i (p : attachingRegion), Φ i ((b i).map p) = (b i).map p) ∧
      (∀ i p, (E i).disc.framing p = Φ i ((C i).disc.framing p)) ∧
      (∀ i u, (E i).disc.core u = Φ i ((C i).disc.core u)) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨C,fun _ => SmoothDiffeo4D.refl M,by simp,by simp,hCN,fun _ _ _ => rfl,
        fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
    | @insert i s hi ih =>
      obtain ⟨E,Φ,hRem,hDone,hEN,hΦout,hΦb,hΦfr,hΦco⟩ := ih
      let J := {j : I // j ∉ insert i s}
      let D : ∀ j : J, SmoothCap4D (b j.1) := fun j => C j.1
      let Z := range (b i).map ∪ ⋃ j : {j : I // j ∈ s}, range (E j.1).disc.core
      have hZc : IsClosed Z := (isCompact_range (b i).isEmbedding.continuous).isClosed.union
        (isClosed_iUnion_of_finite fun j => (isCompact_range (E j.1).disc.core.continuous).isClosed)
      have hJn (j : J) : j.1 ≠ i := fun h => j.2 (Finset.mem_insert.mpr (Or.inl h))
      have hJs (j : J) : j.1 ∉ s := fun h => j.2 (Finset.mem_insert.mpr (Or.inr h))
      have hDdisj (j : J) : Disjoint (range (D j).disc.core) Z := by
        apply Disjoint.union_right
        · exact hBoundary j.1 i (hJn j)
        · apply disjoint_iUnion_right.mpr
          intro l
          change Disjoint (range (C j.1).disc.core) (range (E l.1).disc.core)
          rw [← hRem j.1 (hJs j)]
          exact (hDone l.1 l.2 j.1 (fun h => hJs j (h ▸ l.2))).symm
      have hDZfin (j : J) : {u : Euc2 | u ∈ ClosedD2 ∧ (D j).zeroSheetPush u ∈ Z}.Finite := by
        apply finite_empty.subset
        rintro u ⟨hu,hz⟩
        exact False.elim (Set.disjoint_left.mp (hDdisj j) (hBaseCore j.1 u hu) hz)
      have hEnd (j : J) (l : J) (hjl : j ≠ l) :
          (D j).zeroSheetPush basePointS1.1 ∉ range (D l).disc.core := by
        intro h
        exact Set.disjoint_left.mp (hBoundary l.1 j.1 (fun he => hjl (Subtype.ext he.symm)))
          h (hBaseBoundary j.1 basePointS1.2)
      obtain ⟨A,Ψ,hΨout,hΨZ,hΨN,hAFr,hAN,hACore,hSep,hProt⟩ :=
        SmoothCap4D.exists_pushDown_across_fixedCaps D (C i) N Z hNo hZc hNK (hCN i)
          subset_union_left (fun j => (hCoreSub j.1).trans (hCN j.1)) hDZfin
          (fun j => (hDdisj j).mono_left inter_subset_right)
          (fun j h => Set.disjoint_left.mp (hDdisj j) (hBaseCore j.1 _ (sphere_subset_closedBall basePointS1.2)) h)
          hEnd
          (fun j u hu h => Set.disjoint_left.mp (hBoundary i j.1 (hJn j).symm) h (hBaseBoundary j.1 hu))
          (fun j => hSelfFin j.1) (fun j => hCrossFin j.1 i (hJn j))
          (fun j l h => hCrossFin j.1 l.1 (fun he => h (Subtype.ext he)))
          (fun j => hSingle j.1 i (hJn j))
          (fun j l h => hNoTriple i j.1 l.1 (hJn j).symm (hJn l).symm (fun he => h (Subtype.ext he)))
      have hImg : Disjoint (Ψ '' range (C i).disc.framing) K := hNK.mono_left (hAFr ▸ hAN)
      have hFix (p : attachingRegion) : Ψ ((b i).map p) = (b i).map p :=
        hΨZ _ (Or.inl ⟨p,rfl⟩)
      let A' := (C i).mapDiffeoRel Ψ hImg hFix
      have hImgs := (C i).mapDiffeoRel_image_eq Ψ hImg hFix
      have hFr : range A'.disc.framing = range A.disc.framing := hImgs.1.trans hAFr.symm
      have hCo : range A'.disc.core = range A.disc.core := hImgs.2.trans hACore.symm
      let E' := Function.update E i A'
      let Φ' := Function.update Φ i Ψ
      have hAdisj (j : I) (hj : j ≠ i) : Disjoint (range A'.disc.core) (range (E j).disc.core) := by
        rw [hCo]
        by_cases hs : j ∈ s
        · have hsub : range (E j).disc.core ⊆ Z :=
            (subset_iUnion (fun l : {j : I // j ∈ s} => range (E l.1).disc.core) ⟨j,hs⟩).trans subset_union_right
          apply Set.disjoint_iff_inter_eq_empty.mpr
          rw [hProt _ hsub,← hRem i hi]
          exact Set.disjoint_iff_inter_eq_empty.mp (hDone j hs i hj).symm
        · rw [hRem j hs]
          exact hSep ⟨j,fun hm => (Finset.mem_insert.mp hm).elim hj hs⟩
      refine ⟨E',Φ',?_,?_,?_,?_,?_,?_,?_⟩ <;> dsimp only [E',Φ']
      · intro j hj
        have hn : j ≠ i := fun h => hj (Finset.mem_insert.mpr (Or.inl h))
        rw [Function.update_of_ne hn]
        exact hRem j (fun h => hj (Finset.mem_insert.mpr (Or.inr h)))
      · intro j hj l hjl
        rcases Finset.mem_insert.mp hj with h | h
        · subst j
          rw [Function.update_self,Function.update_of_ne hjl.symm]
          exact hAdisj l hjl.symm
        · have hn : j ≠ i := fun he => hi (he ▸ h)
          rw [Function.update_of_ne hn]
          by_cases hl : l = i
          · subst l
            rw [Function.update_self]
            exact (hAdisj j hn).symm
          · rw [Function.update_of_ne hl]
            exact hDone j h l hjl
      · intro j
        by_cases h : j = i
        · subst j
          rw [Function.update_self,hFr]
          exact hAN
        · rw [Function.update_of_ne h]
          exact hEN j
      · intro j x hx
        by_cases h : j = i
        · subst j; rw [Function.update_self]; exact hΨout x hx
        · rw [Function.update_of_ne h]; exact hΦout j x hx
      · intro j p
        by_cases h : j = i
        · subst j; rw [Function.update_self]; exact hFix p
        · rw [Function.update_of_ne h]; exact hΦb j p
      · intro j p
        by_cases h : j = i
        · subst j
          rw [Function.update_self,Function.update_self]
          rfl
        · rw [Function.update_of_ne h,Function.update_of_ne h]
          exact hΦfr j p
      · intro j u
        by_cases h : j = i
        · subst j
          rw [Function.update_self,Function.update_self]
          rfl
        · rw [Function.update_of_ne h,Function.update_of_ne h]
          exact hΦco j u
  obtain ⟨E,Φ,_,hDone,hEN,hout,hb,hFr,hCo⟩ := hind Finset.univ
  exact ⟨E,Φ,fun i j hij => hDone i (Finset.mem_univ _) j hij,hEN,hout,hb,hFr,hCo⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.exists_finite_coreSeparatedCaps
