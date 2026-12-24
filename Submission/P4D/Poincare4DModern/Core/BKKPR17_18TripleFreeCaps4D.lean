import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16GlobalProp16Unconditional4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18CapArcCorePushDown4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Finite, triple-free preparation of smooth framed caps. The two
existing controlled normal-bundle perturbations are performed only on
the new disc, not on previously prepared discs. The forbidden finite
set contains **all** previous distinct-label double-point images. Thus
no new triple can involve two old labels; the second perturbation
excludes triples involving two or three new labels. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open scoped Manifold ContDiff
open Poincare4DModern.DiffTop

private lemma pair_core_hit_open_of_boundary_disjoint
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b₁ b₂ : FramedDiskBoundary M K}
    (D₁ : CInfFramedDisc b₁) (D₂ : CInfFramedDisc b₂)
    (h₁ : Disjoint (range D₁.framing) (range b₂.map))
    (h₂ : Disjoint (range D₂.framing) (range b₁.map))
    (x y : ClosedD2) (heq : D₁.core x = D₂.core y) :
    ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1 := by
  constructor
  · refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp x.2) fun h1 => ?_
    let p : attachingRegion := ⟨(x,⟨0,mem_closedBall_self zero_le_one⟩),mem_sphere_zero_iff_norm.mpr h1⟩
    exact Set.disjoint_left.mp h₂ (D₂.range_core_subset ⟨y,rfl⟩)
      ⟨p,(D₁.agrees_boundary p).symm.trans heq⟩
  · refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp y.2) fun h1 => ?_
    let p : attachingRegion := ⟨(y,⟨0,mem_closedBall_self zero_le_one⟩),mem_sphere_zero_iff_norm.mpr h1⟩
    exact Set.disjoint_left.mp h₁ (D₁.range_core_subset ⟨x,rfl⟩)
      ⟨p,(D₂.agrees_boundary p).symm.trans heq.symm⟩

/-- Simultaneous transversality and no triple points for a finite family
of genuinely regular smooth framed discs, after perturbing inside each
old framed carrier. Every two *distinct labels* `(i,x)` can intersect
only transversely, the set of such pairs is finite, and no third label
has that image. The same attaching boundary type is preserved. -/
theorem exists_tripleFree_transverse_discFamily
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} (n : ℕ)
    (b : Fin n → FramedDiskBoundary M K) (D : ∀ i, CInfFramedDisc (b i))
    (hDbij : ∀ i (p : StandardHandle), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((D i).extMap (handleToEuc4 p)) ∘ (D i).extMap) (handleToEuc4 p)))
    (hDint : ∀ i, Disjoint ((D i).framing '' handleInterior) (range (b i).map))
    (hDbdy : ∀ i j, i ≠ j → Disjoint (range (D i).framing) (range (b j).map))
    (hDopen : ∀ i (x y : ClosedD2), x ≠ y → (D i).core x = (D i).core y →
      ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1)
    (hDself : ∀ i (x y : ClosedD2), x ≠ y → (D i).core x = (D i).core y →
      manifoldTransverseSign4D orient (discCoreMap4D (D i)) (discCoreMap4D (D i)) x.1 y.1 ≠ 0) :
    ∃ C : ∀ i, CInfFramedDisc (b i),
      (∀ i, range (C i).framing ⊆ range (D i).framing) ∧
      (∀ i, (C i).framing '' handleInterior ⊆ (D i).framing '' handleInterior) ∧
      (∀ i (p : StandardHandle), Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((C i).extMap (handleToEuc4 p)) ∘ (C i).extMap) (handleToEuc4 p))) ∧
      (∀ i (x y : ClosedD2), x ≠ y → (C i).core x = (C i).core y →
        ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1) ∧
      (∀ i j (x y : ClosedD2), (i,x) ≠ (j,y) → (C i).core x = (C j).core y →
        manifoldTransverseSign4D orient (discCoreMap4D (C i)) (discCoreMap4D (C j)) x.1 y.1 ≠ 0) ∧
      (∀ i j, {p : ClosedD2 × ClosedD2 | (i,p.1) ≠ (j,p.2) ∧
        (C i).core p.1 = (C j).core p.2}.Finite) ∧
      (∀ i j k (x y z : ClosedD2), (i,x) ≠ (j,y) → (i,x) ≠ (k,z) → (j,y) ≠ (k,z) →
        (C i).core x = (C j).core y → (C i).core x ≠ (C k).core z) := by
  classical
  induction n with
  | zero =>
    refine ⟨D,fun _ => Subset.rfl,fun _ => Subset.rfl,hDbij,hDopen,?_,?_,?_⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
  | succ n ih =>
    let bE : Fin n → FramedDiskBoundary M K := fun i => b i.castSucc
    let Dold : ∀ i, CInfFramedDisc (bE i) := fun i => D i.castSucc
    obtain ⟨E,hEsub,hEint,hEbij,hEopen,hEsign,hEfin,hEtriple⟩ :=
      ih bE Dold
        (fun i => hDbij i.castSucc) (fun i => hDint i.castSucc)
        (fun i j h => hDbdy i.castSucc j.castSucc (fun he => h (Fin.castSucc_injective n he)))
        (fun i => hDopen i.castSucc) (fun i => hDself i.castSucc)
    let d := D (Fin.last n)
    let Z : Set M := ⋃ i : Fin n, ⋃ j : Fin n,
      (fun p : ClosedD2 × ClosedD2 => (E i).core p.1) ''
        {p | (i,p.1) ≠ (j,p.2) ∧ (E i).core p.1 = (E j).core p.2}
    have hZfin : Z.Finite := Set.finite_iUnion fun i => Set.finite_iUnion fun j => (hEfin i j).image _
    have hE_bdy : ∀ j : Fin n, Disjoint (range (E j).framing) (range (b (Fin.last n)).map) :=
      fun j => (hDbdy j.castSucc (Fin.last n) (Fin.castSucc_ne_last j)).mono_left (hEsub j)
    have hd_bdyE : ∀ j : Fin n, Disjoint (range d.framing) (range (bE j).map) :=
      fun j => hDbdy (Fin.last n) j.castSucc (Fin.castSucc_ne_last j).symm
    have hZbdy : Disjoint Z (range (b (Fin.last n)).map) := by
      rw [Set.disjoint_left]
      intro q hq hbq
      obtain ⟨i,hi⟩ := mem_iUnion.mp hq
      obtain ⟨j,hj⟩ := mem_iUnion.mp hi
      obtain ⟨p,_,rfl⟩ := hj
      exact Set.disjoint_left.mp (hE_bdy i) ((E i).range_core_subset ⟨p.1,rfl⟩) hbq
    let S : Fin 0 → CInfFramedSphere M K := Fin.elim0
    obtain ⟨D₂,hD₂sub,hD₂int,hD₂bij,hD₂open,hD₂Z,⟨e₂,he₂⟩,_,hD₂pair⟩ :=
      disc_make_transverse_to_discs_and_avoid orient orient.chartSign_locallyConstant S E
        hZfin hZbdy (fun l => Fin.elim0 l) hE_bdy d (hDbij (Fin.last n)) (hDint (Fin.last n))
        hd_bdyE (hDopen (Fin.last n)) (hDself (Fin.last n)) (fun l => Fin.elim0 l)
    have hD₂self : ∀ x y : ClosedD2, x ≠ y → D₂.core x = D₂.core y →
        manifoldTransverseSign4D orient (discCoreMap4D D₂) (discCoreMap4D D₂) x.1 y.1 ≠ 0 := by
      intro x y hne heq
      let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D₂.core p.1 = D₂.core p.2} := ⟨(x,y),hne,heq⟩
      have h := he₂ (e₂.symm q)
      rw [Equiv.apply_symm_apply] at h
      change manifoldTransverseSign4D orient (discCoreMap4D D₂) (discCoreMap4D D₂) x.1 y.1 = _ at h
      rw [h]
      exact hDself (Fin.last n) _ _ (e₂.symm q).2.1 (e₂.symm q).2.2
    obtain ⟨D₃,hD₃sub,hD₃int,hD₃bij,hD₃open,hD₃Z,⟨e₃,he₃⟩,_,hD₃pairEq,hD₃no3,_,hD₃noE⟩ :=
      disc_eliminate_bad_self_dp orient orient.chartSign_locallyConstant S E hZfin
        (fun l => Fin.elim0 l) hE_bdy D₂ hD₂bij ((hDint (Fin.last n)).mono_left hD₂int)
        (fun j => (hd_bdyE j).mono_left hD₂sub) hD₂open hD₂Z hD₂self (fun l => Fin.elim0 l) hD₂pair
    have hD₃self : ∀ x y : ClosedD2, x ≠ y → D₃.core x = D₃.core y →
        manifoldTransverseSign4D orient (discCoreMap4D D₃) (discCoreMap4D D₃) x.1 y.1 ≠ 0 := by
      intro x y hne heq
      let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D₃.core p.1 = D₃.core p.2} := ⟨(x,y),hne,heq⟩
      have h := he₃ (e₃.symm q)
      rw [Equiv.apply_symm_apply] at h
      change manifoldTransverseSign4D orient (discCoreMap4D D₃) (discCoreMap4D D₃) x.1 y.1 = _ at h
      rw [h]
      exact hD₂self _ _ (e₃.symm q).2.1 (e₃.symm q).2.2
    have hD₃pair : ∀ (j : Fin n) (x y : ClosedD2), D₃.core x = (E j).core y →
        manifoldTransverseSign4D orient (discCoreMap4D D₃) (discCoreMap4D (E j)) x.1 y.1 ≠ 0 := by
      intro j x y heq
      obtain ⟨e,he⟩ := hD₃pairEq j
      let q : {p : ClosedD2 × ClosedD2 | D₃.core p.1 = (E j).core p.2} := ⟨(x,y),heq⟩
      have h := he (e.symm q)
      rw [Equiv.apply_symm_apply] at h
      change manifoldTransverseSign4D orient (discCoreMap4D D₃) (discCoreMap4D (E j)) x.1 y.1 = _ at h
      rw [h]
      exact hD₂pair j _ _ (e.symm q).2
    have hAvoidOldPair : ∀ i j (x y z : ClosedD2), (i,x) ≠ (j,y) →
        (E i).core x = (E j).core y → D₃.core z ≠ (E i).core x := by
      intro i j x y z hne heq hbad
      have hz : (E i).core x ∈ Z := mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,
        ⟨(x,y),⟨hne,heq⟩,rfl⟩⟩⟩
      exact Set.disjoint_left.mp hD₃Z ⟨z,hbad⟩ hz
    let C : ∀ i, CInfFramedDisc (b i) := Fin.lastCases D₃ E
    have hClast : C (Fin.last n) = D₃ := Fin.lastCases_last
    have hCold (i : Fin n) : C i.castSucc = E i := Fin.lastCases_castSucc i
    have hCsub : ∀ i, range (C i).framing ⊆ range (D i).framing := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [hClast]; exact hD₃sub.trans hD₂sub
      · rw [hCold]; exact hEsub j
    have hCint : ∀ i, (C i).framing '' handleInterior ⊆ (D i).framing '' handleInterior := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [hClast]; exact hD₃int.trans hD₂int
      · rw [hCold]; exact hEint j
    have hCbij : ∀ i (p : StandardHandle), Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((C i).extMap (handleToEuc4 p)) ∘ (C i).extMap) (handleToEuc4 p)) := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [hClast]; exact hD₃bij
      · rw [hCold]; exact hEbij j
    have hCopen : ∀ i (x y : ClosedD2), x ≠ y → (C i).core x = (C i).core y →
        ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1 := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [hClast]; exact hD₃open
      · rw [hCold]; exact hEopen j
    have hcastPairNe {i j : Fin n} {x y : ClosedD2}
        (h : (i.castSucc,x) ≠ (j.castSucc,y)) : (i,x) ≠ (j,y) :=
      fun hh => h (congrArg (fun q : Fin n × ClosedD2 => (q.1.castSucc,q.2)) hh)
    have hCsign : ∀ i j (x y : ClosedD2), (i,x) ≠ (j,y) → (C i).core x = (C j).core y →
        manifoldTransverseSign4D orient (discCoreMap4D (C i)) (discCoreMap4D (C j)) x.1 y.1 ≠ 0 := by
      intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · intro j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro x y hne heq
          rw [hClast] at heq ⊢
          exact hD₃self x y (fun hh => hne (Prod.ext rfl hh)) heq
        · intro x y _ heq
          simp only [hClast,hCold] at heq ⊢
          exact hD₃pair j' x y heq
      · intro j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro x y _ heq
          simp only [hCold,hClast] at heq ⊢
          have hEq : discCoreMap4D D₃ y.1 = discCoreMap4D (E i') x.1 := by
            have h₁ : discCoreMap4D D₃ y.1 = D₃.core y := D₃.extMap_eq (y,⟨0,mem_closedBall_self zero_le_one⟩)
            have h₂ : discCoreMap4D (E i') x.1 = (E i').core x := (E i').extMap_eq (x,⟨0,mem_closedBall_self zero_le_one⟩)
            rw [h₁,h₂]
            exact heq.symm
          rw [manifoldTransverseSign4D_swap orient hEq]
          exact hD₃pair i' y x heq.symm
        · intro x y hne heq
          simp only [hCold] at heq ⊢
          exact hEsign i' j' x y (hcastPairNe hne) heq
    have hCfin : ∀ i j, {p : ClosedD2 × ClosedD2 | (i,p.1) ≠ (j,p.2) ∧
        (C i).core p.1 = (C j).core p.2}.Finite := by
      intro i j
      by_cases hij : i = j
      · subst j
        have hf := (disc_pert_transverse_stability_self orient orient.chartSign_locallyConstant
          (C i) (hCbij i) (hCopen i) (fun x y hne heq => hCsign i i x y
            (fun h => hne (congrArg Prod.snd h)) heq)).1
        exact hf.subset fun p hp => ⟨fun h => hp.1 (Prod.ext rfl h),hp.2⟩
      · have hf := (disc_pert_transverse_stability_disc orient orient.chartSign_locallyConstant
          (C i) (hCbij i) (C j)
          (pair_core_hit_open_of_boundary_disjoint (C i) (C j)
            ((hDbdy i j hij).mono_left (hCsub i)) ((hDbdy j i (Ne.symm hij)).mono_left (hCsub j)))
          (fun x y heq => hCsign i j x y (fun h => hij (congrArg Prod.fst h)) heq)).1
        exact hf.subset fun p hp => hp.2
    refine ⟨C,hCsub,hCint,hCbij,hCopen,hCsign,hCfin,?_⟩
    intro i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · intro j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro k
        refine Fin.lastCases ?_ (fun k' => ?_) k
        · intro x y z hxy hxz hyz hEq₁ hEq₂
          rw [hClast] at hEq₁ hEq₂
          exact hD₃no3 x y z (fun h => hxy (Prod.ext rfl h)) (fun h => hxz (Prod.ext rfl h))
            (fun h => hyz (Prod.ext rfl h)) hEq₁ hEq₂
        · intro x y z hxy _ _ hEq₁ hEq₂
          simp only [hClast,hCold] at hEq₂
          rw [hClast] at hEq₁
          exact hD₃noE k' x y z (fun h => hxy (Prod.ext rfl h)) hEq₁ hEq₂
      · intro k
        refine Fin.lastCases ?_ (fun k' => ?_) k
        · intro x y z _ hxz _ hEq₁ hEq₂
          simp only [hClast,hCold] at hEq₁
          rw [hClast] at hEq₂
          exact hD₃noE j' x z y (fun h => hxz (Prod.ext rfl h)) hEq₂ hEq₁
        · intro x y z _ _ hyz hEq₁ hEq₂
          simp only [hClast,hCold] at hEq₁ hEq₂
          exact hAvoidOldPair j' k' y z x (hcastPairNe hyz) (hEq₁.symm.trans hEq₂) hEq₁
    · intro j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro k
        refine Fin.lastCases ?_ (fun k' => ?_) k
        · intro x y z _ _ hyz hEq₁ hEq₂
          simp only [hCold,hClast] at hEq₁ hEq₂
          exact hD₃noE i' y z x (fun h => hyz (Prod.ext rfl h)) (hEq₁.symm.trans hEq₂) hEq₁.symm
        · intro x y z _ hxz _ hEq₁ hEq₂
          simp only [hCold,hClast] at hEq₁
          simp only [hCold] at hEq₂
          exact hAvoidOldPair i' k' x z y (hcastPairNe hxz) hEq₂ hEq₁.symm
      · intro k
        refine Fin.lastCases ?_ (fun k' => ?_) k
        · intro x y z hxy _ _ hEq₁ hEq₂
          simp only [hCold] at hEq₁
          simp only [hCold,hClast] at hEq₂
          exact hAvoidOldPair i' j' x y z (hcastPairNe hxy) hEq₁ hEq₂.symm
        · intro x y z hxy hxz hyz hEq₁ hEq₂
          simp only [hCold] at hEq₁ hEq₂
          exact hEtriple i' j' k' x y z (hcastPairNe hxy) (hcastPairNe hxz) (hcastPairNe hyz) hEq₁ hEq₂

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.exists_tripleFree_transverse_discFamily
