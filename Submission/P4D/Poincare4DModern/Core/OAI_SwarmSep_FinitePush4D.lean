import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_FinitePrep4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18FiniteCoreCapSeparation4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Finite actual push-down of a jointly prepared cross-grope batch.
The protection here is the prescribed open working set and attaching
maps. In particular it does not claim avoidance of old upper bodies at
the arc exits; that is a separate geometric step. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function
open scoped Manifold ContDiff
open Poincare4DModern.DiffTop

theorem sepFinite_batchedCorePush
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M}
    {J : Type} [Finite J] (b : J → FramedDiskBoundary M K)
    (C : ∀ j, SmoothCap4D (b j))
    {N : Set M} (hNo : IsOpen N) (hNK : Disjoint N K)
    (hCN : ∀ j, range (C j).disc.framing ⊆ N)
    (hBdy : ∀ i j, i ≠ j → Disjoint (range (C i).disc.framing) (range (b j).map))
    (hSelf : ∀ i (x y : ClosedD2), x ≠ y → (C i).disc.core x = (C i).disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D (C i).disc)
        (discCoreMap4D (C i).disc) x.1 y.1 ≠ 0) :
    ∃ (E F : ∀ j, SmoothCap4D (b j)) (Φ : J → SmoothDiffeo4D M),
      (∀ j, range (E j).disc.framing ⊆ range (C j).disc.framing) ∧
      Pairwise (fun i j => Disjoint (range (F i).disc.core) (range (F j).disc.core)) ∧
      (∀ j, range (F j).disc.framing ⊆ N) ∧
      (∀ j x, x ∉ N → Φ j x = x) ∧
      (∀ j (p : attachingRegion), Φ j ((b j).map p) = (b j).map p) ∧
      (∀ j p, (F j).disc.framing p = Φ j ((E j).disc.framing p)) ∧
      (∀ j u, (F j).disc.core u = Φ j ((E j).disc.core u)) ∧
      (∀ j x y, (F j).disc.core x = (F j).disc.core y ↔ (E j).disc.core x = (E j).disc.core y) := by
  classical
  obtain ⟨E,hEsub,_,_,hFin,hTriple⟩ := sepFiniteTripleFreeCaps orient b C hBdy hSelf
  have hfSelf (i : J) :
      {u : Euc2 | u ∈ ClosedD2 ∧ ∃ v ∈ ClosedD2, v ≠ u ∧
        (E i).zeroSheetPush u = (E i).zeroSheetPush v}.Finite := by
    apply ((hFin i i).image (fun p : ClosedD2 × ClosedD2 => (p.1 : Euc2))).subset
    rintro u ⟨hu,v,hv,hne,heq⟩
    let a : ClosedD2 := ⟨u,hu⟩
    let d : ClosedD2 := ⟨v,hv⟩
    refine ⟨(a,d),⟨?_,?_⟩,rfl⟩
    · intro h
      exact hne (congrArg (fun p : J × ClosedD2 => (p.2 : Euc2)) h).symm
    · exact ((E i).zeroSheetPush_eq_core a).symm.trans (heq.trans ((E i).zeroSheetPush_eq_core d))
  have hfCross (i j : J) (hij : i ≠ j) :
      {u : Euc2 | u ∈ ClosedD2 ∧ (E i).zeroSheetPush u ∈ range (E j).disc.core}.Finite := by
    apply ((hFin i j).image (fun p : ClosedD2 × ClosedD2 => (p.1 : Euc2))).subset
    rintro u ⟨hu,y,hy⟩
    let a : ClosedD2 := ⟨u,hu⟩
    refine ⟨(a,y),⟨fun h => hij (congrArg Prod.fst h),?_⟩,rfl⟩
    exact ((E i).zeroSheetPush_eq_core a).symm.trans hy.symm
  have hSingle (i j : J) (hij : i ≠ j) :
      ∀ u ∈ ClosedD2, (E i).zeroSheetPush u ∈ range (E j).disc.core →
        ∀ v ∈ ClosedD2, (E i).zeroSheetPush u = (E i).zeroSheetPush v → v = u := by
    intro u hu hcross v hv heq
    obtain ⟨y,hy⟩ := hcross
    by_contra hne
    let a : ClosedD2 := ⟨u,hu⟩
    let d : ClosedD2 := ⟨v,hv⟩
    have heq₁ : (E i).disc.core a = (E j).disc.core y :=
      ((E i).zeroSheetPush_eq_core a).symm.trans hy.symm
    have heq₂ : (E i).disc.core a = (E i).disc.core d :=
      ((E i).zeroSheetPush_eq_core a).symm.trans (heq.trans ((E i).zeroSheetPush_eq_core d))
    exact hTriple i j i a y d (fun h => hij (congrArg Prod.fst h))
      (fun h => hne (congrArg (fun z : J × ClosedD2 => (z.2 : Euc2)) h).symm)
      (fun h => hij (congrArg Prod.fst h).symm) heq₁ heq₂
  obtain ⟨F,Φ,hPw,hFN,hout,hb,hfr,hco⟩ :=
    exists_finite_coreSeparatedCaps b E hNo hNK (fun i => (hEsub i).trans (hCN i))
      (fun i j h => (hBdy i j h).mono_left ((E i).disc.range_core_subset.trans (hEsub i)))
      hfSelf hfCross hSingle
      (by
        intro i j l hij hil hjl
        rw [Set.disjoint_left]
        rintro _ ⟨⟨u,rfl⟩,⟨v,hv⟩⟩ ⟨w,hw⟩
        exact hTriple i j l u v w (fun h => hij (congrArg Prod.fst h))
          (fun h => hil (congrArg Prod.fst h)) (fun h => hjl (congrArg Prod.fst h))
          hv.symm hw.symm)
  refine ⟨E,F,Φ,hEsub,hPw,hFN,hout,hb,hfr,hco,?_⟩
  intro j x y
  rw [hco j x,hco j y]
  exact (Φ j).toHomeomorph.injective.eq_iff

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.sepFinite_batchedCorePush
