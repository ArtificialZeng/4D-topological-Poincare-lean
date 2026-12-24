import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18RelativeIteratedCapPushDown4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! One moving cap is pushed off all members of a finite fixed cap
family, keeping every unprocessed intersection set and every protected
subset exactly unchanged. All the actual arc supports avoid the other
cores. The exit may enter a parent body: this is not yet a body-relative
cap separation theorem. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

theorem SmoothCap4D.exists_pushDown_across_fixedCaps
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K_D K_C : Set M} {b_C : FramedDiskBoundary M K_C}
    {I : Type} [Finite I] {b : I → FramedDiskBoundary M K_D}
    (D : ∀ i, SmoothCap4D (b i)) (C : SmoothCap4D b_C)
    (N Z₀ : Set M) (hNo : IsOpen N) (hZc : IsClosed Z₀)
    (hNK : Disjoint N K_C) (hCN : range C.disc.framing ⊆ N)
    (hCB : range b_C.map ⊆ Z₀)
    (hDN : ∀ i, range (D i).disc.core ⊆ N)
    (hDZfin : ∀ i, {u : Euc2 | u ∈ ClosedD2 ∧ (D i).zeroSheetPush u ∈ Z₀}.Finite)
    (hCZ : ∀ i, Disjoint (range C.disc.core ∩ range (D i).disc.core) Z₀)
    (hEndZ : ∀ i, (D i).zeroSheetPush basePointS1.1 ∉ Z₀)
    (hEndOther : ∀ i j, i ≠ j →
      (D i).zeroSheetPush basePointS1.1 ∉ range (D j).disc.core)
    (hBd : ∀ i u, u ∈ BoundaryS1 → (D i).zeroSheetPush u ∉ range C.disc.core)
    (hSelfFin : ∀ i, {u : Euc2 | u ∈ ClosedD2 ∧ ∃ v ∈ ClosedD2, v ≠ u ∧
      (D i).zeroSheetPush u = (D i).zeroSheetPush v}.Finite)
    (hCrossFin : ∀ i, {u : Euc2 | u ∈ ClosedD2 ∧
      (D i).zeroSheetPush u ∈ range C.disc.core}.Finite)
    (hOtherFin : ∀ i j, i ≠ j → {u : Euc2 | u ∈ ClosedD2 ∧
      (D i).zeroSheetPush u ∈ range (D j).disc.core}.Finite)
    (hSingle : ∀ i u, u ∈ ClosedD2 → (D i).zeroSheetPush u ∈ range C.disc.core →
      ∀ v ∈ ClosedD2, (D i).zeroSheetPush u = (D i).zeroSheetPush v → v = u)
    (hNoTriple : ∀ i j, i ≠ j →
      Disjoint (range C.disc.core ∩ range (D i).disc.core) (range (D j).disc.core)) :
    ∃ (C' : SmoothCap4D b_C) (Φ : SmoothDiffeo4D M),
      (∀ x ∉ N, Φ x = x) ∧ (∀ x ∈ Z₀, Φ x = x) ∧ MapsTo Φ N N ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧ range C'.disc.framing ⊆ N ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ i, Disjoint (range C'.disc.core) (range (D i).disc.core)) ∧
      (∀ T ⊆ Z₀, range C'.disc.core ∩ T = range C.disc.core ∩ T) := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let R (i : I) := range (D i).disc.core
  let Cross (A : SmoothCap4D b_C) (i : I) := range A.disc.core ∩ R i
  have hRcl (i : I) : IsClosed (R i) := (isCompact_range (D i).disc.core.continuous).isClosed
  have hR (i : I) {u : Euc2} (hu : u ∈ ClosedD2) : (D i).zeroSheetPush u ∈ R i :=
    ⟨⟨u,hu⟩,((D i).zeroSheetPush_eq_core ⟨u,hu⟩).symm⟩
  have hIter (s : Finset I) : ∃ (A : SmoothCap4D b_C) (Φ : SmoothDiffeo4D M),
      (∀ x ∉ N, Φ x = x) ∧ (∀ x ∈ Z₀, Φ x = x) ∧ MapsTo Φ N N ∧
      range A.disc.framing = Φ '' range C.disc.framing ∧ range A.disc.framing ⊆ N ∧
      range A.disc.core = Φ '' range C.disc.core ∧
      (∀ i, i ∈ s → Cross A i = ∅) ∧
      (∀ i, i ∉ s → Cross A i = Cross C i) ∧
      (∀ T ⊆ Z₀, range A.disc.core ∩ T = range C.disc.core ∩ T) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨C,SmoothDiffeo4D.refl M,fun _ _ => rfl,fun _ _ => rfl,fun _ h => h,
        by simp [SmoothDiffeo4D.refl],hCN,by simp [SmoothDiffeo4D.refl],
        by simp,by simp,fun _ _ => rfl⟩
    | @insert i s his ih =>
      obtain ⟨A,Φ,hΦout,hΦZ,hΦN,hAFr,hAN,hACore,hDone,hRemain,hProt⟩ := ih
      let Z := Z₀ ∪ ⋃ j : {j : I // j ≠ i}, R j.1
      let V := N \ Z
      have hZcl : IsClosed Z := hZc.union (isClosed_iUnion_of_finite fun j => hRcl j.1)
      have hVo : IsOpen V := hNo.sdiff hZcl
      have hVN : V ⊆ N := sdiff_subset
      have hVZ : Disjoint V Z := disjoint_sdiff_left
      let B := {u : Euc2 | u ∈ ClosedD2 ∧ (D i).zeroSheetPush u ∈ Z}
      have hB : B.Finite := by
        apply ((hDZfin i).union (Set.finite_iUnion fun j : {j : I // j ≠ i} =>
          hOtherFin i j.1 j.2.symm)).subset
        rintro u ⟨hu,hz⟩
        rcases hz with hz | hz
        · exact Or.inl ⟨hu,hz⟩
        · obtain ⟨j,hj⟩ := mem_iUnion.mp hz
          exact Or.inr (mem_iUnion.mpr ⟨j,hu,hj⟩)
      have hDV : ∀ u ∈ ClosedD2, u ∉ B → (D i).zeroSheetPush u ∈ V :=
        fun u hu hb => ⟨hDN i (hR i hu),fun hz => hb ⟨hu,hz⟩⟩
      have hEqI : Cross A i = Cross C i := hRemain i his
      have hOld (u : Euc2) (hu : u ∈ ClosedD2) (hc : (D i).zeroSheetPush u ∈ range A.disc.core) :
          (D i).zeroSheetPush u ∈ range C.disc.core := by
        have h : (D i).zeroSheetPush u ∈ Cross A i := ⟨hc,hR i hu⟩
        rw [hEqI] at h
        exact h.1
      have hCrossBad : ∀ u ∈ ClosedD2, (D i).zeroSheetPush u ∈ range A.disc.core → u ∉ B := by
        intro u hu hc hb
        have hx : (D i).zeroSheetPush u ∈ Cross C i := ⟨hOld u hu hc,hR i hu⟩
        rcases hb.2 with h | h
        · exact Set.disjoint_left.mp (hCZ i) hx h
        · obtain ⟨j,hj⟩ := mem_iUnion.mp h
          exact Set.disjoint_left.mp (hNoTriple i j.1 j.2.symm) hx hj
      have hEndB : basePointS1.1 ∉ B := by
        intro hb
        rcases hb.2 with h | h
        · exact hEndZ i h
        · obtain ⟨j,hj⟩ := mem_iUnion.mp h
          exact hEndOther i j.1 j.2.symm hj
      have hBdA : ∀ u ∈ BoundaryS1, (D i).zeroSheetPush u ∉ range A.disc.core :=
        fun u hu hc => hBd i u hu (hOld u (sphere_subset_closedBall hu) hc)
      have hCrossFinA : {u : Euc2 | u ∈ ClosedD2 ∧
          (D i).zeroSheetPush u ∈ range A.disc.core}.Finite :=
        (hCrossFin i).subset fun u hu => ⟨hu.1,hOld u hu.1 hu.2⟩
      obtain ⟨A',Ψ,hΨout,hΨZ,hΨN,_,hA'Fr,hA'N,hA'Core,hDi,hP'⟩ :=
        (D i).exists_pushDown_allSimpleCoreCrossings_avoiding_finite A V Z N hVo hVN hVZ
          B hB hDV hAN hCrossBad basePointS1.1 (norm_eq_one_of_boundaryS1 basePointS1)
          hEndB hNK (hCB.trans subset_union_left) hBdA
          (fun u hu h => hSingle i u hu (hOld u hu h)) (hSelfFin i) hCrossFinA
      have hOther (j : I) (hji : j ≠ i) : Cross A' j = Cross A j :=
        hP' (R j) ((subset_iUnion (fun j : {j : I // j ≠ i} => R j.1) ⟨j,hji⟩).trans subset_union_right)
      refine ⟨A',Φ.trans Ψ,?_,?_,?_,?_,hA'N,?_,?_,?_,?_⟩
      · intro x hx
        change Ψ (Φ x) = x
        rw [hΦout x hx,hΨout x (fun h => hx (hVN h))]
      · intro x hx
        change Ψ (Φ x) = x
        rw [hΦZ x hx,hΨZ x (Or.inl hx)]
      · exact fun x hx => hΨN (hΦN hx)
      · change range A'.disc.framing = (Ψ ∘ Φ) '' range C.disc.framing
        rw [hA'Fr,hAFr,image_comp]
      · change range A'.disc.core = (Ψ ∘ Φ) '' range C.disc.core
        rw [hA'Core,hACore,image_comp]
      · intro j hj
        rcases Finset.mem_insert.mp hj with he | hj
        · subst j
          exact Set.disjoint_iff_inter_eq_empty.mp hDi
        · have hn : j ≠ i := fun he => his (he ▸ hj)
          exact (hOther j hn).trans (hDone j hj)
      · intro j hj
        have hn : j ≠ i := fun he => hj (Finset.mem_insert.mpr (Or.inl he))
        exact (hOther j hn).trans (hRemain j (fun h => hj (Finset.mem_insert.mpr (Or.inr h))))
      · intro T hTZ
        exact (hP' T (hTZ.trans subset_union_left)).trans (hProt T hTZ)
  obtain ⟨A,Φ,hout,hZ,hN,hFr,hAN,hCo,hD,_,hP⟩ := hIter Finset.univ
  exact ⟨A,Φ,hout,hZ,hN,hFr,hAN,hCo,fun i =>
    Set.disjoint_iff_inter_eq_empty.mpr (hD i (Finset.mem_univ _)),hP⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.SmoothCap4D.exists_pushDown_across_fixedCaps
