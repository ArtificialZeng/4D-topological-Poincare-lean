import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_V2Assembly_SymPrepExt4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (Part 2a): Countable Triple-Free Cap Prep & LocallyFinite Helpers
(`OAI_SwarmP1BDirect_Step1_CountableCaps4D`)

Provides:
1. `step1_locallyFinite_finite_hits`: compactness + `LocallyFinite` ⇒ only finitely many indices hit a compact set.
2. `step1_smoothCap_thinNormal_disj_closed`: thins a `SmoothCap4D b` whose core and boundary avoid a closed set `Z`
   to achieve full framing disjointness `Disjoint (range C'.disc.framing) Z` with unchanged `.core`.
3. `step1_countable_tripleFree_caps`: extends `exists_tripleFree_transverse_discFamily` /
   `v2Asm_prep_caps_against_fixed` to ANY `[Countable I]` family of `SmoothCap4D`s inside open rooms `V i`,
   producing globally self-transverse, pairwise-transverse, finite-intersection, triple-free `SmoothCap4D`s!
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

section CountableCapPrep

/-- A locally finite family of sets hits any compact set in only finitely many indices. -/
lemma step1_locallyFinite_finite_hits {M ι : Type*} [TopologicalSpace M] {A : ι → Set M}
    (hLF : LocallyFinite A) {K_cpt : Set M} (hKcpt : IsCompact K_cpt) :
    {i : ι | (A i ∩ K_cpt).Nonempty}.Finite := by
  choose U hU_nhds hU_fin using hLF
  obtain ⟨s, -, hs_sub⟩ := hKcpt.elim_nhds_subcover U (fun x _ => hU_nhds x)
  refine (s.finite_toSet.biUnion fun x _ => hU_fin x).subset ?_
  rintro i ⟨y, hyA, hyK⟩
  rcases mem_iUnion₂.mp (hs_sub hyK) with ⟨x, hxs, hyU⟩
  exact mem_iUnion₂.mpr ⟨x, hxs, y, hyA, hyU⟩

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Thins any `SmoothCap4D b` whose core and boundary avoid a closed set `Z` to achieve full
framing disjointness `Disjoint (range C'.disc.framing) Z`, keeping `C'.disc.core = C.disc.core`,
`range C'.disc.framing ⊆ range C.disc.framing`, and open-interior inside open-interior! -/
theorem step1_smoothCap_thinNormal_disj_closed
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {Z : Set M} (hZ_closed : IsClosed Z)
    (hCore : Disjoint (Set.range C.disc.core) Z)
    (hBdy : Disjoint (Set.range b.map) Z) :
    ∃ C' : SmoothCap4D b,
      Set.range C'.disc.framing ⊆ Set.range C.disc.framing ∧
      C'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      discCoreMap4D C'.disc = discCoreMap4D C.disc ∧
      (∀ x : ClosedD2, C'.disc.core x = C.disc.core x) ∧
      Disjoint (Set.range C'.disc.framing) Z := by
  obtain ⟨C', hZ_compl, hsub, hopen, hcm, hcore, _⟩ :=
    C.exists_thinning_into_open hZ_closed.isOpen_compl (by
      rintro y (hy | hy) hyZ
      · exact Set.disjoint_left.mp hCore hy hyZ
      · exact Set.disjoint_left.mp hBdy hy hyZ)
  exact ⟨C', hsub, hopen, hcm, hcore, disjoint_compl_left.mono_left hZ_compl⟩

private lemma step1_dp_open_of_smoothCap {K : Set M} {b : FramedDiskBoundary M K}
    (D : SmoothCap4D b) (x y : ClosedD2) (hne : x ≠ y) (hEq : D.disc.core x = D.disc.core y) :
    ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1 := by
  constructor
  · refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp x.2) fun hx1 => ?_
    let px : attachingRegion := ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hx1⟩
    by_cases hy1 : ‖(y : Euc2)‖ = 1
    · let py : attachingRegion := ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hy1⟩
      have hbEq : b.map px = b.map py := by
        rw [← D.disc.agrees_boundary px, ← D.disc.agrees_boundary py]; exact hEq
      exact hne (congrArg (fun p : attachingRegion => p.1.1) (b.isEmbedding.injective hbEq))
    · have hylt : ‖(y : Euc2)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp y.2) hy1
      exact Set.disjoint_left.mp D.open_disj_bdy
        ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hylt,
          hEq.symm.trans (D.disc.agrees_boundary px)⟩
        ⟨px, rfl⟩
  · refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp y.2) fun hy1 => ?_
    let py : attachingRegion := ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hy1⟩
    by_cases hx1 : ‖(x : Euc2)‖ = 1
    · let px : attachingRegion := ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hx1⟩
      have hbEq : b.map px = b.map py := by
        rw [← D.disc.agrees_boundary px, ← D.disc.agrees_boundary py]; exact hEq
      exact hne (congrArg (fun p : attachingRegion => p.1.1) (b.isEmbedding.injective hbEq))
    · have hxlt : ‖(x : Euc2)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp x.2) hx1
      exact Set.disjoint_left.mp D.open_disj_bdy
        ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hxlt,
          hEq.trans (D.disc.agrees_boundary py)⟩
        ⟨py, rfl⟩

private lemma step1_pair_open_of_bdy_disj {K : Set M} {b₁ b₂ : FramedDiskBoundary M K}
    (D₁ : CInfFramedDisc b₁) (D₂ : CInfFramedDisc b₂)
    (h12 : Disjoint (Set.range D₁.framing) (Set.range b₂.map))
    (h21 : Disjoint (Set.range D₂.framing) (Set.range b₁.map))
    (x y : ClosedD2) (hEq : D₁.core x = D₂.core y) :
    ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1 := by
  constructor
  · refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp x.2) fun hx1 => ?_
    let px : attachingRegion := ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hx1⟩
    exact Set.disjoint_left.mp h21 (D₂.range_core_subset ⟨y, rfl⟩) ⟨px, (D₁.agrees_boundary px).symm.trans hEq⟩
  · refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp y.2) fun hy1 => ?_
    let py : attachingRegion := ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hy1⟩
    exact Set.disjoint_left.mp h12 (D₁.range_core_subset ⟨x, rfl⟩) ⟨py, (D₂.agrees_boundary py).symm.trans hEq.symm⟩

private lemma step1_range_subset_open_union_bdy {K : Set M} {b : FramedDiskBoundary M K}
    (D : SmoothCap4D b) {V : Set M}
    (hDV : D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V) :
    Set.range D.disc.framing ⊆ V ∪ Set.range b.map := by
  rintro _ ⟨p, rfl⟩
  by_cases hlt : ‖(p.1 : Euc2)‖ < 1
  · exact Or.inl (hDV ⟨p, mem_ball_zero_iff.mpr hlt, rfl⟩)
  · have h1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
    let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
    exact Or.inr ⟨q, (D.disc.agrees_boundary q).symm⟩

/-- Single inductive extension step for countable triple-free cap preparation: given a finite family
`E : ∀ k : Fin m, SmoothCap4D (bE k)` of already prepared caps and one new self-transverse cap
`d0 : SmoothCap4D b_new` inside `V_new`, perturbs ONLY `d0` strictly inside `range d0.disc.framing`
(leaving all `E k` 100% untouched!) to become self-transverse, transverse to every `E k`, finite-DP,
and completely free of triple points involving `Cnew` and/or any `E k`! -/
private theorem step1_extend_tripleFree_one
    (orient : SmoothOrientation4D M) {K : Set M}
    {m : ℕ} {bE : Fin m → FramedDiskBoundary M K}
    (E : ∀ k : Fin m, SmoothCap4D (bE k))
    (hE_sfin : ∀ k : Fin m,
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (E k).disc.core p.1 = (E k).disc.core p.2}.Finite)
    (hE_pfin : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ →
      {p : ClosedD2 × ClosedD2 | (E k₁).disc.core p.1 = (E k₂).disc.core p.2}.Finite)
    {b_new : FramedDiskBoundary M K} (d0 : SmoothCap4D b_new)
    {V_new : Set M}
    (hd0_V : d0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_new)
    (hd0_self : ∀ x y : ClosedD2, x ≠ y → d0.disc.core x = d0.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D d0.disc) (discCoreMap4D d0.disc) x.1 y.1 ≠ 0)
    (hE_bnew : ∀ k : Fin m, Disjoint (Set.range (E k).disc.framing) (Set.range b_new.map))
    (hd0_bE : ∀ k : Fin m, Disjoint (Set.range d0.disc.framing) (Set.range (bE k).map)) :
    ∃ Cnew : SmoothCap4D b_new,
      Set.range Cnew.disc.framing ⊆ Set.range d0.disc.framing ∧
      Cnew.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_new ∧
      (∀ x y : ClosedD2, x ≠ y → Cnew.disc.core x = Cnew.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D Cnew.disc) (discCoreMap4D Cnew.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Cnew.disc.core p.1 = Cnew.disc.core p.2}.Finite ∧
      (∀ k : Fin m, ∀ x y : ClosedD2, Cnew.disc.core x = (E k).disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D Cnew.disc) (discCoreMap4D (E k).disc) x.1 y.1 ≠ 0) ∧
      (∀ k : Fin m, {p : ClosedD2 × ClosedD2 | Cnew.disc.core p.1 = (E k).disc.core p.2}.Finite) ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        Cnew.disc.core x = Cnew.disc.core y → Cnew.disc.core x ≠ Cnew.disc.core z) ∧
      (∀ k : Fin m, ∀ x y z : ClosedD2, x ≠ y →
        Cnew.disc.core x = Cnew.disc.core y → Cnew.disc.core x ≠ (E k).disc.core z) ∧
      (∀ k₁ k₂ : Fin m, ∀ x y z : ClosedD2, (k₁, x) ≠ (k₂, y) →
        (E k₁).disc.core x = (E k₂).disc.core y → Cnew.disc.core z ≠ (E k₁).disc.core x) := by
  classical
  let E_disc : ∀ k : Fin m, CInfFramedDisc (bE k) := fun k => (E k).disc
  let Z : Set M := ⋃ k₁ : Fin m, ⋃ k₂ : Fin m,
    (fun p : ClosedD2 × ClosedD2 => (E k₁).disc.core p.1) ''
      {p | (k₁, p.1) ≠ (k₂, p.2) ∧ (E k₁).disc.core p.1 = (E k₂).disc.core p.2}
  have hZ_fin : Z.Finite := Set.finite_iUnion fun k₁ => Set.finite_iUnion fun k₂ => by
    by_cases hk : k₁ = k₂
    · subst hk
      exact ((hE_sfin k₁).subset fun p hp =>
        ⟨fun h => (by exact hp.1 (by rw [h])), (by exact hp.2)⟩).image _
    · exact ((hE_pfin k₁ k₂ hk).subset fun p hp => (by exact hp.2)).image _
  have hZ_bdy : Disjoint Z (Set.range b_new.map) :=
    disjoint_iUnion_left.mpr fun k₁ => disjoint_iUnion_left.mpr fun k₂ =>
      (hE_bnew k₁).mono_left (by rintro _ ⟨p, _, rfl⟩; exact (E k₁).disc.range_core_subset ⟨p.1, rfl⟩)
  have hd0_int : Disjoint (d0.disc.framing '' handleInterior) (Set.range b_new.map) :=
    d0.open_disj_bdy.mono_left (image_mono (by exact fun _ hp => hp.1))
  obtain ⟨D₂, hD₂_sub, hD₂_int, hD₂_bij, hD₂_open, hD₂_Z, ⟨e₂, he₂⟩, -, hD₂_pair⟩ :=
    disc_make_transverse_to_discs_and_avoid orient orient.chartSign_locallyConstant
      (Fin.elim0 : Fin 0 → CInfFramedSphere M K) E_disc hZ_fin hZ_bdy
      (fun l => Fin.elim0 l) hE_bnew d0.disc d0.bij_fderiv hd0_int hd0_bE
      (step1_dp_open_of_smoothCap d0) hd0_self (fun l => Fin.elim0 l)
  have hD₂_self : ∀ x y : ClosedD2, x ≠ y → D₂.core x = D₂.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D₂) (discCoreMap4D D₂) x.1 y.1 ≠ 0 := by
    intro x y hne hEq
    let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D₂.core p.1 = D₂.core p.2} := ⟨(x, y), hne, hEq⟩
    have h := he₂ (e₂.symm q)
    rw [Equiv.apply_symm_apply] at h
    change manifoldTransverseSign4D orient (discCoreMap4D D₂) (discCoreMap4D D₂) x.1 y.1 = _ at h
    rw [h]; exact hd0_self _ _ (e₂.symm q).2.1 (e₂.symm q).2.2
  obtain ⟨D₃, hD₃_sub, hD₃_int, hD₃_bij, -, hD₃_Z, ⟨e₃, he₃⟩, -, hD₃_pairEq, hD₃_no3, -, hD₃_noE⟩ :=
    disc_eliminate_bad_self_dp orient orient.chartSign_locallyConstant
      (Fin.elim0 : Fin 0 → CInfFramedSphere M K) E_disc hZ_fin
      (fun l => Fin.elim0 l) hE_bnew D₂ hD₂_bij (hd0_int.mono_left hD₂_int)
      (fun k => (hd0_bE k).mono_left hD₂_sub) hD₂_open hD₂_Z hD₂_self
      (fun l => Fin.elim0 l) hD₂_pair
  have hD₃_openCore : ∀ x : ClosedD2, ‖(x : Euc2)‖ < 1 → D₃.core x ∉ Set.range b_new.map := fun x hx =>
    Set.disjoint_left.mp (hd0_int.mono_left (hD₃_int.trans hD₂_int))
      ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩),
        ⟨mem_ball_zero_iff.mpr hx, mem_ball_zero_iff.mpr (by norm_num)⟩, rfl⟩
  obtain ⟨Cnew, hCnew_sub, hCnew_cm, hCnew_core⟩ := v2Asm_smoothCap_of_disc_openCore D₃ hD₃_bij hD₃_openCore
  have hCnew_sub0 : Set.range Cnew.disc.framing ⊆ Set.range d0.disc.framing :=
    hCnew_sub.trans (hD₃_sub.trans hD₂_sub)
  have hCnew_V : Cnew.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_new := by
    rintro y ⟨p, hp, rfl⟩
    have hmem : Cnew.disc.framing p ∈ V_new ∪ Set.range b_new.map :=
      step1_range_subset_open_union_bdy d0 hd0_V (hCnew_sub0 ⟨p, rfl⟩)
    exact hmem.resolve_right fun hb => Set.disjoint_left.mp Cnew.open_disj_bdy ⟨p, hp, rfl⟩ hb
  have hCnew_self : ∀ x y : ClosedD2, x ≠ y → Cnew.disc.core x = Cnew.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D Cnew.disc) (discCoreMap4D Cnew.disc) x.1 y.1 ≠ 0 := by
    intro x y hne hEq
    rw [hCnew_core, hCnew_core] at hEq; rw [hCnew_cm]
    let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D₃.core p.1 = D₃.core p.2} := ⟨(x, y), hne, hEq⟩
    have h := he₃ (e₃.symm q); rw [Equiv.apply_symm_apply] at h
    change manifoldTransverseSign4D orient (discCoreMap4D D₃) (discCoreMap4D D₃) x.1 y.1 = _ at h
    rw [h]; exact hD₂_self _ _ (e₃.symm q).2.1 (e₃.symm q).2.2
  have hCnew_sfin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Cnew.disc.core p.1 = Cnew.disc.core p.2}.Finite :=
    (disc_pert_transverse_stability_self orient orient.chartSign_locallyConstant
      Cnew.disc Cnew.bij_fderiv (step1_dp_open_of_smoothCap Cnew) hCnew_self).1
  have hCnew_pair : ∀ (k : Fin m) (x y : ClosedD2), Cnew.disc.core x = (E k).disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D Cnew.disc) (discCoreMap4D (E k).disc) x.1 y.1 ≠ 0 := by
    intro k x y hEq
    rw [hCnew_core] at hEq; rw [hCnew_cm]
    obtain ⟨e, he⟩ := hD₃_pairEq k
    let q : {p : ClosedD2 × ClosedD2 | D₃.core p.1 = (E_disc k).core p.2} := ⟨(x, y), hEq⟩
    have h := he (e.symm q); rw [Equiv.apply_symm_apply] at h
    change manifoldTransverseSign4D orient (discCoreMap4D D₃) (discCoreMap4D (E_disc k)) x.1 y.1 = _ at h
    rw [h]; exact hD₂_pair k _ _ (e.symm q).2
  have hCnew_pfin : ∀ k : Fin m,
      {p : ClosedD2 × ClosedD2 | Cnew.disc.core p.1 = (E k).disc.core p.2}.Finite := fun k =>
    (disc_pert_transverse_stability_disc orient orient.chartSign_locallyConstant
      Cnew.disc Cnew.bij_fderiv (E k).disc
      (step1_pair_open_of_bdy_disj Cnew.disc (E k).disc ((hd0_bE k).mono_left hCnew_sub0) (hE_bnew k))
      (hCnew_pair k)).1
  refine ⟨Cnew, hCnew_sub0, hCnew_V, hCnew_self, hCnew_sfin, hCnew_pair, hCnew_pfin, ?_, ?_, ?_⟩
  · intro x y z hxy hxz hyz hEq hEqz
    simp only [hCnew_core] at hEq hEqz
    exact hD₃_no3 x y z hxy hxz hyz hEq hEqz
  · intro k x y z hxy hEq hEqz
    simp only [hCnew_core] at hEq hEqz
    exact hD₃_noE k x y z hxy hEq hEqz
  · intro k₁ k₂ x y z hne hEq hEqz
    rw [hCnew_core] at hEqz
    have hz : (E k₁).disc.core x ∈ Z :=
      mem_iUnion.mpr ⟨k₁, mem_iUnion.mpr ⟨k₂, ⟨(x, y), ⟨hne, hEq⟩, rfl⟩⟩⟩
    exact Set.disjoint_left.mp hD₃_Z ⟨z, hEqz⟩ hz

private structure Step1TFState
    {K : Set M} (orient : SmoothOrientation4D M)
    {I : Type*} (e : I → ℕ)
    (b : I → FramedDiskBoundary M K) (V : I → Set M) (n : ℕ) where
  caps : ∀ i : I, e i < n → SmoothCap4D (b i)
  open_sub : ∀ i (hi : e i < n),
    (caps i hi).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V i
  self_sign : ∀ i (hi : e i < n) (x y : ClosedD2), x ≠ y →
    (caps i hi).disc.core x = (caps i hi).disc.core y →
    manifoldTransverseSign4D orient (discCoreMap4D (caps i hi).disc) (discCoreMap4D (caps i hi).disc) x.1 y.1 ≠ 0
  self_fin : ∀ i (hi : e i < n),
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (caps i hi).disc.core p.1 = (caps i hi).disc.core p.2}.Finite
  pair_sign : ∀ i (hi : e i < n) j (hj : e j < n), i ≠ j → ∀ x y : ClosedD2,
    (caps i hi).disc.core x = (caps j hj).disc.core y →
    manifoldTransverseSign4D orient (discCoreMap4D (caps i hi).disc) (discCoreMap4D (caps j hj).disc) x.1 y.1 ≠ 0
  pair_fin : ∀ i (hi : e i < n) j (hj : e j < n), i ≠ j →
    {p : ClosedD2 × ClosedD2 | (caps i hi).disc.core p.1 = (caps j hj).disc.core p.2}.Finite
  no_triple : ∀ i (hi : e i < n) j (hj : e j < n) k (hk : e k < n) (x y z : ClosedD2),
    (i, x) ≠ (j, y) → (i, x) ≠ (k, z) → (j, y) ≠ (k, z) →
    (caps i hi).disc.core x = (caps j hj).disc.core y →
    (caps i hi).disc.core x ≠ (caps k hk).disc.core z

/-- **Countable Globally Triple-Free Transverse Cap Preparation (`step1_countable_tripleFree_caps`)**:
For ANY countable index type `I`, pairwise-disjoint attaching boundaries `b : I → FramedDiskBoundary M K`,
smooth caps `C : ∀ i, SmoothCap4D (b i)`, and open rooms `V : I → Set M` containing `(C i) '' OpenD2`
and disjoint from `K` and every `Set.range (b j).map`, produces globally self-transverse, pairwise-transverse,
finite-DP, triple-free caps `C' : ∀ i, SmoothCap4D (b i)` with `(C' i) '' OpenD2 ⊆ V i`! -/
theorem step1_countable_tripleFree_caps
    (orient : SmoothOrientation4D M) {K : Set M}
    {I : Type*} [Countable I]
    (b : I → FramedDiskBoundary M K) (C : ∀ i : I, SmoothCap4D (b i))
    (V : I → Set M) (hV_open : ∀ i, IsOpen (V i))
    (hV_sub : ∀ i, (C i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V i)
    (hV_K : ∀ i, Disjoint (V i) K)
    (hV_bdy : ∀ i j, Disjoint (V i) (Set.range (b j).map))
    (hb_pw : Pairwise fun i j : I => Disjoint (Set.range (b i).map) (Set.range (b j).map)) :
    ∃ C' : ∀ i : I, SmoothCap4D (b i),
      (∀ i, (C' i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V i) ∧
      (∀ i, Set.range (C' i).disc.framing ⊆ V i ∪ Set.range (b i).map) ∧
      (∀ i (x y : ClosedD2), x ≠ y →
        IsManifoldTransverseAt 4 (discCoreMap4D (C' i).disc) (discCoreMap4D (C' i).disc) x.1 y.1) ∧
      (∀ i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (C' i).disc.core p.1 = (C' i).disc.core p.2}.Finite) ∧
      (∀ i j, i ≠ j → ∀ x y : ClosedD2,
        IsManifoldTransverseAt 4 (discCoreMap4D (C' i).disc) (discCoreMap4D (C' j).disc) x.1 y.1) ∧
      (∀ i j, i ≠ j → {p : ClosedD2 × ClosedD2 | (C' i).disc.core p.1 = (C' j).disc.core p.2}.Finite) ∧
      (∀ i j k (x y z : ClosedD2), (i, x) ≠ (j, y) → (i, x) ≠ (k, z) → (j, y) ≠ (k, z) →
        (C' i).disc.core x = (C' j).disc.core y → (C' i).disc.core x ≠ (C' k).disc.core z) := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat I
  -- Step 1: Perturb each `C i` independently inside `V i` to be self-transverse (`C0 i`).
  have hC0_ex : ∀ i : I, ∃ C0 : SmoothCap4D (b i),
      C0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V i ∧
      (∀ x y : ClosedD2, x ≠ y → C0.disc.core x = C0.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D C0.disc) (discCoreMap4D C0.disc) x.1 y.1 ≠ 0) := fun i => by
    obtain ⟨Cf, hCf_V, hCf_self, -, -, -, -, -, -, -, -, -, -, -⟩ :=
      v2Asm_prep_caps_against_fixed orient (n := 1) (b_i := fun _ => b i) (C := fun _ => C i)
        (V := fun _ => V i) (fun _ => hV_open i) (fun _ => hV_sub i) (fun _ => hV_K i)
        (fun _ _ => hV_bdy i i) (fun a c hac => absurd (Subsingleton.elim a c) hac)
        (Q := 0) (bE := Fin.elim0) (E_fix := fun q => Fin.elim0 q)
        (fun q => Fin.elim0 q) (fun q => Fin.elim0 q) (fun q => Fin.elim0 q) (fun _ q => Fin.elim0 q)
    refine ⟨Cf 0, hCf_V 0, fun x y hxy hEq => ?_⟩
    have hEq' : discCoreMap4D (Cf 0).disc x.1 = discCoreMap4D (Cf 0).disc y.1 :=
      ((Cf 0).disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).trans
        (hEq.trans ((Cf 0).disc.extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)).symm)
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq').mpr (hCf_self 0 x y hxy)
  choose C0 hC0_V hC0_self using hC0_ex
  -- Step 2: Inductive extension step `Step1TFState n → Step1TFState (n + 1)` keeping `e i < n` IDENTICAL!
  have hStep : ∀ (n : ℕ) (st : Step1TFState orient e b V n),
      ∃ st' : Step1TFState orient e b V (n + 1),
        ∀ i (hi : e i < n), st'.caps i (Nat.lt_succ_of_lt hi) = st.caps i hi := by
    intro n st
    by_cases hex : ∃ i₀ : I, e i₀ = n
    · obtain ⟨i₀, hi₀⟩ := hex
      have hFinOld : Finite {i : I // e i < n} :=
        Finite.of_injective (fun j : {i : I // e i < n} => (⟨e j.1, j.2⟩ : Fin n))
          (fun a c hac => Subtype.ext (he (congrArg Fin.val hac)))
      let _ : Fintype {i : I // e i < n} := Fintype.ofFinite _
      let eqv := Fintype.equivFin {i : I // e i < n}
      let m := Fintype.card {i : I // e i < n}
      let idx : Fin m → {i : I // e i < n} := eqv.symm
      let bE : Fin m → FramedDiskBoundary M K := fun k => b (idx k).1
      let E : ∀ k : Fin m, SmoothCap4D (bE k) := fun k => st.caps (idx k).1 (idx k).2
      have hne_i0 : ∀ k : Fin m, (idx k).1 ≠ i₀ := fun k heq => by
        have hlt := (idx k).2; rw [heq, hi₀] at hlt; exact lt_irrefl n hlt
      have hE_bnew : ∀ k : Fin m, Disjoint (Set.range (E k).disc.framing) (Set.range (b i₀).map) := fun k =>
        Disjoint.mono_left (step1_range_subset_open_union_bdy (E k) (st.open_sub (idx k).1 (idx k).2))
          (Disjoint.union_left (hV_bdy (idx k).1 i₀) (hb_pw (hne_i0 k)))
      have hd0_bE : ∀ k : Fin m, Disjoint (Set.range (C0 i₀).disc.framing) (Set.range (bE k).map) := fun k =>
        Disjoint.mono_left (step1_range_subset_open_union_bdy (C0 i₀) (hC0_V i₀))
          (Disjoint.union_left (hV_bdy i₀ (idx k).1) (hb_pw (hne_i0 k).symm))
      obtain ⟨Cnew, -, hCnew_V, hCnew_self, hCnew_sfin, hCnew_pair, hCnew_pfin,
          hCnew_no3, hCnew_noSC, hCnew_noOld⟩ :=
        step1_extend_tripleFree_one orient E
          (fun k => st.self_fin (idx k).1 (idx k).2)
          (fun k₁ k₂ hk => st.pair_fin (idx k₁).1 (idx k₁).2 (idx k₂).1 (idx k₂).2
            (fun h => hk (eqv.symm.injective (Subtype.ext h))))
          (C0 i₀) (hC0_V i₀) (hC0_self i₀) hE_bnew hd0_bE
      have hE_core : ∀ (j : I) (hj : e j < n),
          (E (eqv ⟨j, hj⟩)).disc.core = (st.caps j hj).disc.core := fun j hj => by
        dsimp only [E, idx]
        have h : ∀ p : {i : I // e i < n}, p = ⟨j, hj⟩ →
            (st.caps p.1 p.2).disc.core = (st.caps j hj).disc.core := by
          rintro _ rfl; rfl
        exact h _ (eqv.symm_apply_apply ⟨j, hj⟩)
      have hE_cm : ∀ (j : I) (hj : e j < n),
          discCoreMap4D (E (eqv ⟨j, hj⟩)).disc = discCoreMap4D (st.caps j hj).disc := fun j hj => by
        dsimp only [E, idx]
        have h : ∀ p : {i : I // e i < n}, p = ⟨j, hj⟩ →
            discCoreMap4D (st.caps p.1 p.2).disc = discCoreMap4D (st.caps j hj).disc := by
          rintro _ rfl; rfl
        exact h _ (eqv.symm_apply_apply ⟨j, hj⟩)
      let caps' : ∀ i : I, e i < n + 1 → SmoothCap4D (b i) := fun i hi =>
        if hlt : e i < n then st.caps i hlt
        else (he (show e i₀ = e i by omega)) ▸ Cnew
      have hcaps'_old : ∀ i (hi : e i < n), caps' i (Nat.lt_succ_of_lt hi) = st.caps i hi := fun i hi =>
        dite_eq_left hi
      have hcaps'_new : ∀ (hi : e i₀ < n + 1), caps' i₀ hi = Cnew := fun hi => by
        dsimp only [caps']; rw [dite_eq_right (by omega)]
      refine ⟨{
        caps := caps'
        open_sub := fun i hi => by
          by_cases hlt : e i < n
          · rw [hcaps'_old i hlt]; exact st.open_sub i hlt
          · have heq : i = i₀ := he (by omega)
            subst heq; rw [hcaps'_new hi]; exact hCnew_V
        self_sign := fun i hi x y hxy hEq => by
          by_cases hlt : e i < n
          · rw [hcaps'_old i hlt] at hEq ⊢; exact st.self_sign i hlt x y hxy hEq
          · have heq : i = i₀ := he (by omega)
            subst heq; rw [hcaps'_new hi] at hEq ⊢; exact hCnew_self x y hxy hEq
        self_fin := fun i hi => by
          by_cases hlt : e i < n
          · simp only [hcaps'_old i hlt]; exact st.self_fin i hlt
          · have heq : i = i₀ := he (by omega)
            subst heq; simp only [hcaps'_new hi]; exact hCnew_sfin
        pair_sign := fun i hi j hj hij x y hEq => by
          by_cases hli : e i < n <;> by_cases hlj : e j < n
          · rw [hcaps'_old i hli, hcaps'_old j hlj] at hEq ⊢; exact st.pair_sign i hli j hlj hij x y hEq
          · have heq : j = i₀ := he (by omega)
            subst heq; rw [hcaps'_old i hli, hcaps'_new hj] at hEq ⊢
            have hEq' : discCoreMap4D (st.caps i hli).disc x.1 = discCoreMap4D Cnew.disc y.1 :=
              ((st.caps i hli).disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).trans
                (hEq.trans (Cnew.disc.extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)).symm)
            rw [← manifoldTransverseSign4D_swap orient hEq', ← hE_cm i hli]
            exact hCnew_pair (eqv ⟨i, hli⟩) y x (by rw [hE_core i hli]; exact hEq.symm)
          · have heq : i = i₀ := he (by omega)
            subst heq; rw [hcaps'_new hi, hcaps'_old j hlj] at hEq ⊢
            rw [← hE_cm j hlj]
            exact hCnew_pair (eqv ⟨j, hlj⟩) x y (by rw [hE_core j hlj]; exact hEq)
          · exact absurd (he (by omega : e i = e j)) hij
        pair_fin := fun i hi j hj hij => by
          by_cases hli : e i < n <;> by_cases hlj : e j < n
          · simp only [hcaps'_old i hli, hcaps'_old j hlj]; exact st.pair_fin i hli j hlj hij
          · have heq : j = i₀ := he (by omega)
            subst heq; simp only [hcaps'_old i hli, hcaps'_new hj]
            have hfin := hCnew_pfin (eqv ⟨i, hli⟩)
            rw [hE_core i hli] at hfin
            exact (hfin.image Prod.swap).subset fun p hp => ⟨p.swap, hp.symm, rfl⟩
          · have heq : i = i₀ := he (by omega)
            subst heq; simp only [hcaps'_new hi, hcaps'_old j hlj]
            have hfin := hCnew_pfin (eqv ⟨j, hlj⟩)
            rwa [hE_core j hlj] at hfin
          · exact absurd (he (by omega : e i = e j)) hij
        no_triple := fun i hi j hj k hk x y z hxy hxz hyz hEq hEqz => by
          by_cases hli : e i < n <;> by_cases hlj : e j < n <;> by_cases hlk : e k < n
          · rw [hcaps'_old i hli, hcaps'_old j hlj] at hEq
            rw [hcaps'_old i hli, hcaps'_old k hlk] at hEqz
            exact st.no_triple i hli j hlj k hlk x y z hxy hxz hyz hEq hEqz
          · have hk0 : k = i₀ := he (by omega); subst hk0
            simp only [hcaps'_old i hli, hcaps'_old j hlj, hcaps'_new] at hEq hEqz
            have hne12 : (eqv ⟨i, hli⟩, x) ≠ (eqv ⟨j, hlj⟩, y) := fun h =>
              hxy (Prod.ext (congrArg Subtype.val (eqv.injective (Prod.mk.inj h).1)) (Prod.mk.inj h).2)
            have hno := hCnew_noOld (eqv ⟨i, hli⟩) (eqv ⟨j, hlj⟩) x y z hne12
            rw [hE_core i hli, hE_core j hlj] at hno
            exact hno hEq hEqz.symm
          · have hj0 : j = i₀ := he (by omega); subst hj0
            simp only [hcaps'_old i hli, hcaps'_old k hlk, hcaps'_new] at hEq hEqz
            have hne12 : (eqv ⟨i, hli⟩, x) ≠ (eqv ⟨k, hlk⟩, z) := fun h =>
              hxz (Prod.ext (congrArg Subtype.val (eqv.injective (Prod.mk.inj h).1)) (Prod.mk.inj h).2)
            have hno := hCnew_noOld (eqv ⟨i, hli⟩) (eqv ⟨k, hlk⟩) x z y hne12
            rw [hE_core i hli, hE_core k hlk] at hno
            exact hno hEqz hEq.symm
          · have hj0 : j = i₀ := he (by omega); have hk0 : k = i₀ := he (by omega); subst hj0; subst hk0
            simp only [hcaps'_old i hli, hcaps'_new] at hEq hEqz
            have hyz' : y ≠ z := fun h => hyz (by rw [h])
            have hno := hCnew_noSC (eqv ⟨i, hli⟩) y z x hyz'
            rw [hE_core i hli] at hno
            exact hno (hEq.symm.trans hEqz) hEq.symm
          · have hi0 : i = i₀ := he (by omega); subst hi0
            simp only [hcaps'_old j hlj, hcaps'_old k hlk, hcaps'_new] at hEq hEqz
            have hne12 : (eqv ⟨j, hlj⟩, y) ≠ (eqv ⟨k, hlk⟩, z) := fun h =>
              hyz (Prod.ext (congrArg Subtype.val (eqv.injective (Prod.mk.inj h).1)) (Prod.mk.inj h).2)
            have hno := hCnew_noOld (eqv ⟨j, hlj⟩) (eqv ⟨k, hlk⟩) y z x hne12
            rw [hE_core j hlj, hE_core k hlk] at hno
            exact hno (hEq.symm.trans hEqz) hEq
          · have hi0 : i = i₀ := he (by omega); have hk0 : k = i₀ := he (by omega); subst hi0; subst hk0
            simp only [hcaps'_old j hlj, hcaps'_new] at hEq hEqz
            have hxz' : x ≠ z := fun h => hxz (by rw [h])
            have hno := hCnew_noSC (eqv ⟨j, hlj⟩) x z y hxz'
            rw [hE_core j hlj] at hno
            exact hno hEqz hEq
          · have hi0 : i = i₀ := he (by omega); have hj0 : j = i₀ := he (by omega); subst hi0; subst hj0
            simp only [hcaps'_old k hlk, hcaps'_new] at hEq hEqz
            have hxy' : x ≠ y := fun h => hxy (by rw [h])
            have hno := hCnew_noSC (eqv ⟨k, hlk⟩) x y z hxy'
            rw [hE_core k hlk] at hno
            exact hno hEq hEqz
          · have hi0 : i = i₀ := he (by omega); have hj0 : j = i₀ := he (by omega); have hk0 : k = i₀ := he (by omega)
            subst hi0; subst hj0; subst hk0
            simp only [hcaps'_new] at hEq hEqz
            exact hCnew_no3 x y z (fun h => hxy (by rw [h])) (fun h => hxz (by rw [h]))
              (fun h => hyz (by rw [h])) hEq hEqz }, hcaps'_old⟩
    · have hlt_of_succ : ∀ i : I, e i < n + 1 → e i < n := fun i hi => by
        by_contra hge; exact hex ⟨i, by omega⟩
      exact ⟨{
        caps := fun i hi => st.caps i (hlt_of_succ i hi)
        open_sub := fun i hi => st.open_sub i (hlt_of_succ i hi)
        self_sign := fun i hi => st.self_sign i (hlt_of_succ i hi)
        self_fin := fun i hi => st.self_fin i (hlt_of_succ i hi)
        pair_sign := fun i hi j hj => st.pair_sign i (hlt_of_succ i hi) j (hlt_of_succ j hj)
        pair_fin := fun i hi j hj => st.pair_fin i (hlt_of_succ i hi) j (hlt_of_succ j hj)
        no_triple := fun i hi j hj k hk =>
          st.no_triple i (hlt_of_succ i hi) j (hlt_of_succ j hj) k (hlt_of_succ k hk) },
        fun _ _ => rfl⟩
  -- Step 3: Build the nested chain `seq : ∀ n, Step1TFState ... n` by `Nat.rec`!
  let st0 : Step1TFState orient e b V 0 :=
    { caps := fun _ h => absurd h (Nat.not_lt_zero _)
      open_sub := fun _ h => absurd h (Nat.not_lt_zero _)
      self_sign := fun _ h => absurd h (Nat.not_lt_zero _)
      self_fin := fun _ h => absurd h (Nat.not_lt_zero _)
      pair_sign := fun _ h => absurd h (Nat.not_lt_zero _)
      pair_fin := fun _ h => absurd h (Nat.not_lt_zero _)
      no_triple := fun _ h => absurd h (Nat.not_lt_zero _) }
  let seq : ∀ n : ℕ, Step1TFState orient e b V n := fun n =>
    Nat.rec st0 (fun m prev => (hStep m prev).choose) n
  have hseq_step : ∀ (m : ℕ) (i : I) (hi : e i < m),
      (seq (m + 1)).caps i (Nat.lt_succ_of_lt hi) = (seq m).caps i hi := fun m =>
    (hStep m (seq m)).choose_spec
  have hseq_mono : ∀ (m N : ℕ) (hmN : m ≤ N) (i : I) (hi : e i < m),
      (seq N).caps i (lt_of_lt_of_le hi hmN) = (seq m).caps i hi := by
    intro m N hmN
    induction hmN with
    | refl => intro _ _; rfl
    | @step k hmk ih =>
      intro i hi
      exact (hseq_step k i (lt_of_lt_of_le hi hmk)).trans (ih i hi)
  let C' : ∀ i : I, SmoothCap4D (b i) := fun i => (seq (e i + 1)).caps i (Nat.lt_succ_self (e i))
  have hC'_eq : ∀ (N : ℕ) (i : I) (hi : e i < N), (seq N).caps i hi = C' i := fun N i hi =>
    hseq_mono (e i + 1) N hi i (Nat.lt_succ_self (e i))
  have to_tr : ∀ {b₁ b₂ : FramedDiskBoundary M K} (D₁ : SmoothCap4D b₁) (D₂ : SmoothCap4D b₂)
      (x y : ClosedD2),
      (D₁.disc.core x = D₂.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D D₁.disc) (discCoreMap4D D₂.disc) x.1 y.1 ≠ 0) →
      IsManifoldTransverseAt 4 (discCoreMap4D D₁.disc) (discCoreMap4D D₂.disc) x.1 y.1 := by
    intro b₁ b₂ D₁ D₂ x y hs hEq
    have hcore : D₁.disc.core x = D₂.disc.core y :=
      (D₁.disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm.trans
        (hEq.trans (D₂.disc.extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)))
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mp (hs hcore) hEq
  refine ⟨C', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact (seq (e i + 1)).open_sub i (Nat.lt_succ_self (e i))
  · intro i; exact step1_range_subset_open_union_bdy (C' i) ((seq (e i + 1)).open_sub i (Nat.lt_succ_self (e i)))
  · intro i x y hxy
    exact to_tr (C' i) (C' i) x y ((seq (e i + 1)).self_sign i (Nat.lt_succ_self (e i)) x y hxy)
  · intro i; exact (seq (e i + 1)).self_fin i (Nat.lt_succ_self (e i))
  · intro i j hij x y
    let N := max (e i) (e j) + 1
    have hi : e i < N := Nat.lt_succ_of_le (le_max_left _ _)
    have hj : e j < N := Nat.lt_succ_of_le (le_max_right _ _)
    exact to_tr (C' i) (C' j) x y (by
      rw [← hC'_eq N i hi, ← hC'_eq N j hj]; exact (seq N).pair_sign i hi j hj hij x y)
  · intro i j hij
    let N := max (e i) (e j) + 1
    have hi : e i < N := Nat.lt_succ_of_le (le_max_left _ _)
    have hj : e j < N := Nat.lt_succ_of_le (le_max_right _ _)
    have h := (seq N).pair_fin i hi j hj hij
    rwa [hC'_eq N i hi, hC'_eq N j hj] at h
  · intro i j k x y z hxy hxz hyz hEq
    let N := max (e i) (max (e j) (e k)) + 1
    have hi : e i < N := Nat.lt_succ_of_le (le_max_left _ _)
    have hj : e j < N := Nat.lt_succ_of_le ((le_max_left _ _).trans (le_max_right _ _))
    have hk : e k < N := Nat.lt_succ_of_le ((le_max_right _ _).trans (le_max_right _ _))
    have h := (seq N).no_triple i hi j hj k hk x y z hxy hxz hyz
    rw [hC'_eq N i hi, hC'_eq N j hj, hC'_eq N k hk] at h
    exact h hEq

end CountableCapPrep

end Poincare4DModern.Core
