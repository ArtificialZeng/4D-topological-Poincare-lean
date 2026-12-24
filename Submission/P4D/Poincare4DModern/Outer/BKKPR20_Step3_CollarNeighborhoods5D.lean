import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_A7_Interface5D
import Submission.P4D.Poincare4DModern.Core.Smooth4DSurgeryMoves

set_option maxSynthPendingDepth 3

noncomputable section


/-! Compact, locally finite separated neighborhoods for Whitney circles. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold

/-- Finite incidence preserves local finiteness. -/
theorem step3_locallyFinite_of_finite_incidence
    {M : Type*} [TopologicalSpace M] {ι χ : Type*}
    {F : ι → Set M} (hF : LocallyFinite F) (f : χ → ι)
    (hf : ∀ i, {k | f k = i}.Finite) :
    LocallyFinite (F ∘ f) := by
  intro x
  obtain ⟨U, hU, hfin⟩ := hF x
  refine ⟨U, hU, ?_⟩
  have hUnion : (⋃ i ∈ {i | (F i ∩ U).Nonempty}, {k | f k = i}).Finite :=
    hfin.biUnion fun i _ => hf i
  exact hUnion.subset fun k hk =>
    mem_iUnion₂.mpr ⟨f k, hk, rfl⟩

/-- Disjoint compact locally finite sets have open neighborhoods whose compact
closures are pairwise disjoint and locally finite, with arbitrary prescribed
open clearance around each member. -/
theorem step3_exists_compact_disjoint_neighborhoods
    {M : Type*} [MetricSpace M] [LocallyCompactSpace M] {χ : Type*}
    (F O : χ → Set M)
    (hFc : ∀ k, IsCompact (F k)) (hFne : ∀ k, (F k).Nonempty)
    (hFpw : Pairwise (Disjoint on F)) (hFlf : LocallyFinite F)
    (hOo : ∀ k, IsOpen (O k)) (hFO : ∀ k, F k ⊆ O k) :
    ∃ V : χ → Set M,
      (∀ k, IsOpen (V k)) ∧ (∀ k, F k ⊆ V k) ∧
      (∀ k, closure (V k) ⊆ O k) ∧ (∀ k, IsCompact (closure (V k))) ∧
      Pairwise (Disjoint on fun k => closure (V k)) ∧
      LocallyFinite (fun k => closure (V k)) := by
  classical
  let Other : χ → Set M := fun k => ⋃ j : {j : χ // j ≠ k}, F j.1
  have hOther_closed : ∀ k, IsClosed (Other k) := fun k =>
    (hFlf.comp_injective (g := (Subtype.val : {j : χ // j ≠ k} → χ))
      Subtype.val_injective).isClosed_iUnion fun j => (hFc j.1).isClosed
  let P : χ → Set M := fun k =>
    if _ : ∃ j : χ, j ≠ k then
      {x | Metric.infDist x (F k) < Metric.infDist x (Other k)}
    else Set.univ
  have hPo : ∀ k, IsOpen (P k) := by
    intro k
    dsimp only [P]
    split_ifs
    · exact isOpen_lt (Metric.continuous_infDist_pt _) (Metric.continuous_infDist_pt _)
    · exact isOpen_univ
  have hFP : ∀ k, F k ⊆ P k := by
    intro k
    dsimp only [P]
    split_ifs with hex
    · intro x hx
      have hnot : x ∉ Other k := by
        intro hmem
        rcases mem_iUnion.mp hmem with ⟨⟨j,hjk⟩,hj⟩
        exact Set.disjoint_left.mp (hFpw hjk.symm) hx hj
      have hne : (Other k).Nonempty := by
        obtain ⟨j,hjk⟩ := hex
        obtain ⟨y,hy⟩ := hFne j
        exact ⟨y, mem_iUnion.mpr ⟨⟨j,hjk⟩,hy⟩⟩
      have hpos := ((hOther_closed k).notMem_iff_infDist_pos hne).mp hnot
      change Metric.infDist x (F k) < Metric.infDist x (Other k)
      rw [Metric.infDist_zero_of_mem hx]
      exact hpos
    · exact subset_univ _
  have hPpw : Pairwise (Disjoint on P) := by
    intro i j hij
    change Disjoint (P i) (P j)
    have hexi : ∃ k : χ, k ≠ i := ⟨j,hij.symm⟩
    have hexj : ∃ k : χ, k ≠ j := ⟨i,hij⟩
    rw [Set.disjoint_left]
    intro z hzi hzj
    dsimp only [P] at hzi hzj
    rw [dite_eq_left hexi] at hzi
    rw [dite_eq_left hexj] at hzj
    have hle1 : Metric.infDist z (Other i) ≤ Metric.infDist z (F j) :=
      Metric.infDist_le_infDist_of_subset
        (fun y hy => mem_iUnion.mpr ⟨⟨j,hij.symm⟩,hy⟩) (hFne j)
    have hle2 : Metric.infDist z (Other j) ≤ Metric.infDist z (F i) :=
      Metric.infDist_le_infDist_of_subset
        (fun y hy => mem_iUnion.mpr ⟨⟨i,hij⟩,hy⟩) (hFne i)
    have h1 : Metric.infDist z (F i) < Metric.infDist z (Other i) := hzi
    have h2 : Metric.infDist z (F j) < Metric.infDist z (Other j) := hzj
    linarith
  obtain ⟨W,hWo,hFW,hWlf⟩ := exists_locallyFinite_open_expansion F hFlf
  have hV : ∀ k, ∃ V, IsOpen V ∧ F k ⊆ V ∧
      closure V ⊆ ((O k ∩ P k) ∩ W k) ∧ IsCompact (closure V) := fun k =>
    exists_open_between_and_isCompact_closure (hFc k)
      (((hOo k).inter (hPo k)).inter (hWo k))
      (fun x hx => ⟨⟨hFO k hx,hFP k hx⟩,hFW k hx⟩)
  choose V hVo hFV hVsub hVc using hV
  refine ⟨V,hVo,hFV,fun k x hx => (hVsub k hx).1.1,hVc,?_,?_⟩
  · intro i j hij
    exact (hPpw hij).mono (fun x hx => (hVsub i hx).1.2)
      (fun x hx => (hVsub j hx).1.2)
  · exact hWlf.subset fun k x hx => (hVsub k hx).2

section WhitneyCircles

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {ι κ χ : Type}
  {belt : ι → AnnularCInfFramedSphere M ∅}
  {att : κ → AnnularCInfFramedSphere M ∅}

/-- Closed obstacle union for the Whitney circle with incident spheres
pairX k and pairY k: all diagonal marks, all geometric dual cores, and
all nonincident original sphere cores. -/
def step3WhitneyForbidden
    (G : Step3GeometricDualPackage_A7 belt att) (p : ι → M)
    (i : ι) (j : κ) : Set M :=
    (Set.range p ∪ ⋃ a, Set.range (G.dual a).core) ∪
      ((⋃ a : {a : ι // a ≠ i}, Set.range (belt a.1).core) ∪
       ⋃ b : {b : κ // b ≠ j}, Set.range (att b.1).core)

theorem Step3GeometricDualPackage_A7.belt_core_lf_step3
    (G : Step3GeometricDualPackage_A7 belt att) :
    LocallyFinite (fun i => Set.range (belt i).core) := by
  apply (G.sph_framing_lf.comp_injective (g := Sum.inl) Sum.inl_injective).subset
  intro i x hx
  exact (belt i).range_core_subset hx

theorem Step3GeometricDualPackage_A7.att_core_lf_step3
    (G : Step3GeometricDualPackage_A7 belt att) :
    LocallyFinite (fun j => Set.range (att j).core) := by
  apply (G.sph_framing_lf.comp_injective (g := Sum.inr) Sum.inr_injective).subset
  intro j x hx
  exact (att j).range_core_subset hx

theorem isClosed_step3WhitneyForbidden
    (G : Step3GeometricDualPackage_A7 belt att) (p : ι → M)
    (hp : ∀ i, p i ∈ Set.range (belt i).core) (i : ι) (j : κ) :
    IsClosed (step3WhitneyForbidden G p i j) := by
  have hp_lf : LocallyFinite (fun a => {p a}) :=
    G.belt_core_lf_step3.subset (fun a => singleton_subset_iff.mpr (hp a))
  have hp_cl : IsClosed (Set.range p) := by
    rw [← iUnion_singleton_eq_range]
    exact hp_lf.isClosed_iUnion fun _ => isClosed_singleton
  letI : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hB : IsClosed (⋃ a : {a : ι // a ≠ i}, Set.range (belt a.1).core) :=
    (G.belt_core_lf_step3.comp_injective (g := Subtype.val) Subtype.val_injective).isClosed_iUnion
      (fun a => (isCompact_range (belt a.1).core.continuous).isClosed)
  have hT : IsClosed (⋃ b : {b : κ // b ≠ j}, Set.range (att b.1).core) :=
    (G.att_core_lf_step3.comp_injective (g := Subtype.val) Subtype.val_injective).isClosed_iUnion
      (fun b => (isCompact_range (att b.1).core.continuous).isClosed)
  exact (hp_cl.union G.isClosed_iUnion_dual_core).union (hB.union hT)

/-- Once the paired Whitney arcs are chosen, their compact union has
pairwise disjoint compact neighborhoods escaping locally finitely and with
all the needed obstacle clearance. No additional hypothesis of uniform
width or spread is required. -/
theorem exists_step3WhitneyCircle_neighborhoods
    (G : Step3GeometricDualPackage_A7 belt att) (p : ι → M)
    (hp : ∀ i, p i ∈ Set.range (belt i).core)
    (pairX : χ → ι) (pairY : χ → κ)
    (hXfin : ∀ i, {k | pairX k = i}.Finite)
    (hYfin : ∀ j, {k | pairY k = j}.Finite)
    (K : χ → Set M) (hKc : ∀ k, IsCompact (K k))
    (hKne : ∀ k, (K k).Nonempty)
    (hKpw : Pairwise (Disjoint on K))
    (hKsub : ∀ k, K k ⊆ Set.range (belt (pairX k)).core ∪
      Set.range (att (pairY k)).core)
    (hKbad : ∀ k, Disjoint (K k) (step3WhitneyForbidden G p (pairX k) (pairY k))) :
    ∃ V : χ → Set M,
      (∀ k, IsOpen (V k)) ∧ (∀ k, K k ⊆ V k) ∧
      (∀ k, Disjoint (closure (V k)) (step3WhitneyForbidden G p (pairX k) (pairY k))) ∧
      (∀ k, IsCompact (closure (V k))) ∧
      Pairwise (Disjoint on fun k => closure (V k)) ∧
      LocallyFinite (fun k => closure (V k)) := by
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have hB := step3_locallyFinite_of_finite_incidence G.belt_core_lf_step3 pairX hXfin
  have hT := step3_locallyFinite_of_finite_incidence G.att_core_lf_step3 pairY hYfin
  have hKlf : LocallyFinite K := by
    intro x
    obtain ⟨U,hU,hUf⟩ := hB x
    obtain ⟨V,hV,hVf⟩ := hT x
    refine ⟨U ∩ V, inter_mem hU hV, (hUf.union hVf).subset ?_⟩
    rintro k ⟨y,hyK,hyUV⟩
    rcases hKsub k hyK with hyB | hyT
    · exact Or.inl ⟨y,hyB,hyUV.1⟩
    · exact Or.inr ⟨y,hyT,hyUV.2⟩
  obtain ⟨V,hVo,hKV,hVsub,hVc,hVpw,hVlf⟩ :=
    step3_exists_compact_disjoint_neighborhoods K
      (fun k => (step3WhitneyForbidden G p (pairX k) (pairY k))ᶜ)
      hKc hKne hKpw hKlf
      (fun k => (isClosed_step3WhitneyForbidden G p hp _ _).isOpen_compl)
      (fun k x hx hb => Set.disjoint_left.mp (hKbad k) hx hb)
  exact ⟨V,hVo,hKV,fun k => Set.disjoint_left.mpr
    (fun x hx hb => hVsub k hx hb),hVc,hVpw,hVlf⟩

/-- Local thick collar models on the given Whitney circles give the global
A7 collar package. Compact locally finite carriers and disjointness from
all other original sheets and geometric dual cores are produced here. -/
theorem exists_step3OuterCollarAvoidingDuals_of_local_models
    (G : Step3GeometricDualPackage_A7 belt att) (perm : ι ≃ κ) (p : ι → M)
    (hp : ∀ i, p i ∈ Set.range (belt i).core)
    (pairX : χ → ι) (pairY : χ → κ)
    (hXfin : ∀ i, {k | pairX k = i}.Finite)
    (hYfin : ∀ j, {k | pairY k = j}.Finite)
    (K : χ → Set M) (hKc : ∀ k, IsCompact (K k))
    (hKne : ∀ k, (K k).Nonempty)
    (hKpw : Pairwise (Disjoint on K))
    (hKsub : ∀ k, K k ⊆ Set.range (belt (pairX k)).core ∪
      Set.range (att (pairY k)).core)
    (hKbad : ∀ k, Disjoint (K k) (step3WhitneyForbidden G p (pairX k) (pairY k)))
    (hKcover : ∀ i j m, m ∈ Set.range (att j).core ∩ Set.range (belt i).core →
      ¬ (perm i = j ∧ m = p i) →
      ∃ k, pairX k = i ∧ pairY k = j ∧ m ∈ K k)
    (hlocal : ∀ k (U : Set M), IsOpen U → K k ⊆ U →
      ∃ φ : Euc4 → M,
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ whitneyModelOuterThickOpen ∧
        Topology.IsOpenEmbedding (fun x : whitneyModelOuterThickOpen => φ x.1) ∧
        (∀ x ∈ whitneyModelOuterThickOpen,
          Function.Bijective (fderiv ℝ (chartAt Euc4 (φ x) ∘ φ) x)) ∧
        φ '' whitneyModelOuterThickOpen ⊆ U ∧
        K k ⊆ φ '' whitneyModelOuterCollar ∧
        Set.range (att (pairY k)).core ∩ (φ '' whitneyModelOuterThickOpen) =
          φ '' {x ∈ whitneyModelOuterThickOpen | x 1 = 2 - 2 * x 0 ^ 2 ∧ x 3 = 0} ∧
        Set.range (belt (pairX k)).core ∩ (φ '' whitneyModelOuterThickOpen) =
          φ '' {x ∈ whitneyModelOuterThickOpen | x 1 = 1 ∧ x 2 = 0}) :
    Nonempty (Step3OuterCollarAvoidingDuals_A7 perm p G) := by
  classical
  obtain ⟨V,hVo,hKV,hVbad,hVc,hVpw,hVlf⟩ :=
    exists_step3WhitneyCircle_neighborhoods G p hp pairX pairY hXfin hYfin
      K hKc hKne hKpw hKsub hKbad
  have hmodels : ∀ k, ∃ φ : Euc4 → M,
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ whitneyModelOuterThickOpen ∧
        Topology.IsOpenEmbedding (fun x : whitneyModelOuterThickOpen => φ x.1) ∧
        (∀ x ∈ whitneyModelOuterThickOpen,
          Function.Bijective (fderiv ℝ (chartAt Euc4 (φ x) ∘ φ) x)) ∧
        φ '' whitneyModelOuterThickOpen ⊆ V k ∧
        K k ⊆ φ '' whitneyModelOuterCollar ∧
        Set.range (att (pairY k)).core ∩ (φ '' whitneyModelOuterThickOpen) =
          φ '' {x ∈ whitneyModelOuterThickOpen | x 1 = 2 - 2 * x 0 ^ 2 ∧ x 3 = 0} ∧
        Set.range (belt (pairX k)).core ∩ (φ '' whitneyModelOuterThickOpen) =
          φ '' {x ∈ whitneyModelOuterThickOpen | x 1 = 1 ∧ x 2 = 0} :=
    fun k => hlocal k (V k) (hVo k) (hKV k)
  choose φ hφsm hφopen hφbij hφsub hφcover hφA hφB using hmodels
  have hcarrier : ∀ k, φ k '' whitneyModelOuterThickOpen ⊆ closure (V k) :=
    fun k => (hφsub k).trans subset_closure
  have hsub : ∀ k, φ k '' whitneyModelOuterCollar ⊆ closure (V k) :=
    fun k => (Set.image_mono whitneyModelOuterCollar_subset_outerThickOpen').trans (hcarrier k)
  let C : SmoothOuterCollarSystem (fun _ : M => (0 : HalfLine))
      (ControlRadius.const 1 (by norm_num)) ι κ χ belt att perm p pairX pairY :=
    { φ := φ
      φ_sm := hφsm
      φ_open := hφopen
      φ_bij := hφbij
      φ_pw := fun i j hij => (hVpw hij).mono (hcarrier i) (hcarrier j)
      φ_lf := hVlf.subset hcarrier
      φ_small := by
        intro k x _ y _
        rw [dist_self]
        exact (chainControlRadius (ControlRadius.const 1 (by norm_num)) 4 (by omega)).pos _
      φ_disj_p := fun k => Set.disjoint_left.mpr fun x hx hp' =>
        Set.disjoint_left.mp (hVbad k) (hsub k hx) (Or.inl (Or.inl hp'))
      φ_A_thick := hφA
      φ_B_thick := hφB
      φ_otherA_thick := fun k j hj => Set.disjoint_left.mpr fun x hx hx' =>
        Set.disjoint_left.mp (hVbad k) (hcarrier k hx')
          (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨j,hj⟩,hx⟩)))
      φ_otherB_thick := fun k i hi => Set.disjoint_left.mpr fun x hx hx' =>
        Set.disjoint_left.mp (hVbad k) (hcarrier k hx')
          (Or.inr (Or.inl (mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩)))
      excess_cover := fun i j m hm hnot => by
        obtain ⟨k,hkx,hky,hkm⟩ := hKcover i j m hm hnot
        exact ⟨k,hkx,hky,hφcover k hkm⟩ }
  refine ⟨⟨χ,pairX,pairY,C,fun k => closure (V k),hVc,hVlf,hcarrier,?_⟩⟩
  intro k i
  apply Set.disjoint_left.mpr
  intro m hm hdual
  exact Set.disjoint_left.mp (hVbad k)
    ((closure_minimal (hcarrier k) isClosed_closure) hm)
    (Or.inl (Or.inr (mem_iUnion.mpr ⟨i,hdual⟩)))

end WhitneyCircles

#print axioms step3_locallyFinite_of_finite_incidence
#print axioms step3_exists_compact_disjoint_neighborhoods
#print axioms exists_step3WhitneyCircle_neighborhoods
#print axioms exists_step3OuterCollarAvoidingDuals_of_local_models

end Poincare4DModern.Outer
