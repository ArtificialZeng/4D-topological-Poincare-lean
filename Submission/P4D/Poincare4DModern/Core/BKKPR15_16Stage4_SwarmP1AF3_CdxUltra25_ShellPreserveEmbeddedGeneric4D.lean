import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_03_GeneralPositionAndOuterClear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
The generic sweep with preservation of initially embedded cores.
The frozen generic-family type is unchanged; the new existential theorem
retains an additional certificate. This is a strengthening of its proof
rather than an inference from the final range-subset condition alone.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] in
/-- A disc with injected full framing has injected core. -/
lemma cdxUltra25_core_injective_of_framing {K : Set M} {b : FramedDiskBoundary M K}
    {D : CInfFramedDisc b} (hD : Function.Injective D.framing) :
    Function.Injective D.core := by
  intro x y hEq
  exact congrArg Prod.fst (hD (show D.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) =
      D.framing (y, ⟨0, mem_closedBall_self zero_le_one⟩) from hEq))

omit [SecondCountableTopology M] in
/-- Collar shear composes the old extension with an injective map carrying
the handle into itself, so it preserves injectivity of full framings. -/
lemma cdxUltra25_collarShearDisc_injective {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (hD_inj : Function.Injective D.framing)
    {r₀ R : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R) (hR_le : R ≤ 1)
    (φ : Euc 2 → Euc 2) (hφ : ContDiff ℝ ∞ φ)
    (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
    (hφ_norm : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p))) :
    Function.Injective (collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ hφ_supp hφ_norm hD_bij).framing := by
  intro p₁ p₂ hEq
  obtain ⟨q₁, hq₁, _, _⟩ := collarShearMap4D_maps_handle hr₀_lt hφ_supp hφ_norm p₁
  obtain ⟨q₂, hq₂, _, _⟩ := collarShearMap4D_maps_handle hr₀_lt hφ_supp hφ_norm p₂
  have h1 : D.framing q₁ = D.framing q₂ := by
    rw [← D.extMap_eq q₁, ← D.extMap_eq q₂, ← hq₁, ← hq₂]
    exact hEq
  have hq : q₁ = q₂ := hD_inj h1
  have hz : collarShearMap4D r₀ R φ (handleToEuc4 p₁) = collarShearMap4D r₀ R φ (handleToEuc4 p₂) := by
    rw [hq₁, hq₂, hq]
  have hp4 : handleToEuc4 p₁ = handleToEuc4 p₂ := by
    have := congrArg (collarShearMap4DInv r₀ R φ) hz
    rwa [collarShearMap4D_left_inv, collarShearMap4D_left_inv] at this
  exact isEmbedding_handleToEuc4.injective hp4

private structure CdxUltra25EmbeddedSweepState
    {Idx : Type} {K_obs : Set M}
    (b : Idx → FramedDiskBoundary M K_obs)
    (C₀ : ∀ x : Idx, SmoothCap4D (b x))
    (orient : SmoothOrientation4D M)
    (enum : Idx → ℕ)
    (Z_open : Set M) (Z_core : Idx → Set M)
    (n : ℕ) where
  C : ∀ x : Idx, SmoothCap4D (b x)
  r_col : Idx → ℝ
  hr_col : ∀ x, 1 / 2 ≤ r_col x ∧ r_col x < 1
  sub : ∀ x, Set.range (C x).disc.framing ⊆ Set.range (C₀ x).disc.framing
  collar : ∀ x (p : StandardHandle), r_col x ≤ ‖(p.1 : Euc 2)‖ →
    (C x).disc.framing p = (C₀ x).disc.framing p
  open_disj : ∀ x (u : ClosedD2), (u : Euc 2) ∈ OpenD2 → (C x).disc.core u ∉ Z_open
  core_disj : ∀ x, Disjoint (Set.range (C x).disc.core) (Z_core x)
  unvisited : ∀ x, n ≤ enum x → C x = C₀ x
  embedded_core : ∀ x, Function.Injective (C₀ x).disc.framing → Function.Injective (C x).disc.core
  self_tr : ∀ x, enum x < n → ∀ u v : ClosedD2, u ≠ v → (C x).disc.core u = (C x).disc.core v →
    manifoldTransverseSign4D orient (discCoreMap4D (C x).disc) (discCoreMap4D (C x).disc) u.1 v.1 ≠ 0
  pair_tr : ∀ x y, enum x < n → enum y < n → x ≠ y → ∀ u v : ClosedD2,
    (C x).disc.core u = (C y).disc.core v →
    manifoldTransverseSign4D orient (discCoreMap4D (C x).disc) (discCoreMap4D (C y).disc) u.1 v.1 ≠ 0
  no_triple : ∀ x₁ x₂ x₃, enum x₁ < n → enum x₂ < n → enum x₃ < n →
    ∀ u₁ u₂ u₃ : ClosedD2,
    (x₁, u₁) ≠ (x₂, u₂) → (x₁, u₁) ≠ (x₃, u₃) → (x₂, u₂) ≠ (x₃, u₃) →
    (C x₁).disc.core u₁ = (C x₂).disc.core u₂ → (C x₁).disc.core u₁ ≠ (C x₃).disc.core u₃

set_option maxHeartbeats 2400000 in
/-- The actual locally finite generic-cap sweep admits an additional invariant:
every cap with initially injective framing has injective final core.
The proof keeps all unvisited caps unchanged and uses shear injectivity
and the exact double-point equivalences at each of the next two steps. -/
theorem cdxUltra25_exists_generic_capFamily_preserve_embedded
    {Idx : Type} {K_obs : Set M}
    (b : Idx → FramedDiskBoundary M K_obs)
    (C₀ : ∀ x : Idx, SmoothCap4D (b x))
    (orient : SmoothOrientation4D M)
    (Z_open : Set M) (Z_core : Idx → Set M)
    (hZopen_cl : IsClosed Z_open)
    (hZcore_cl : ∀ x, IsClosed (Z_core x))
    (hBdy_sub_Zopen : ∀ x, Set.range (b x).map ⊆ Z_open)
    (hBdy_pw : Pairwise fun x y : Idx => Disjoint (Set.range (b x).map) (Set.range (b y).map))
    (hInit_lf : LocallyFinite fun x : Idx => Set.range (C₀ x).disc.framing)
    (hInit_open : ∀ x (u : ClosedD2), (u : Euc 2) ∈ OpenD2 → (C₀ x).disc.core u ∉ Z_open)
    (hInit_core : ∀ x, Disjoint (Set.range (C₀ x).disc.core) (Z_core x)) :
    ∃ G : Extra05EGenericCapFamily b C₀ orient Z_open Z_core,
      ∀ x, Function.Injective (C₀ x).disc.framing → Function.Injective (G.C x).disc.core := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hIdx_cnt : Countable Idx :=
    swarmW09B_countable_of_locallyFinite_nonempty hInit_lf fun x =>
      ⟨(C₀ x).disc.framing (⟨0, mem_closedBall_self zero_le_one⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩), ⟨_, rfl⟩⟩
  obtain ⟨enum, henum_inj⟩ := @Countable.exists_injective_nat Idx hIdx_cnt
  -- Helper: any self-hit or mutual hit of caps avoiding `Z_open` on `OpenD2` has both preimages in `OpenD2`
  have hSelf_lt1_of : ∀ (C : ∀ x : Idx, SmoothCap4D (b x)),
      (∀ x (u : ClosedD2), (u : Euc 2) ∈ OpenD2 → (C x).disc.core u ∉ Z_open) →
      ∀ x (u v : ClosedD2), u ≠ v → (C x).disc.core u = (C x).disc.core v →
        ‖(u : Euc 2)‖ < 1 ∧ ‖(v : Euc 2)‖ < 1 := by
    intro C hOpen x u v huv hEq
    have h1 : ‖u.1‖ < 1 := by
      by_contra hge
      have hu1 : ‖u.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hge)
      let au : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      have hbu := (C x).disc.agrees_boundary au
      by_cases hv1 : ‖v.1‖ = 1
      · let av : attachingRegion := ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩
        exact huv (congrArg (fun a : attachingRegion => a.1.1)
          ((b x).isEmbedding.injective (hbu.symm.trans (hEq.trans ((C x).disc.agrees_boundary av)))))
      · exact hOpen x v (mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp v.2) hv1))
          (hEq ▸ hbu ▸ hBdy_sub_Zopen x ⟨au, rfl⟩)
    have h2 : ‖v.1‖ < 1 := by
      by_contra hge
      have hv1 : ‖v.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp v.2) (not_lt.mp hge)
      let av : attachingRegion := ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩
      exact hOpen x u (mem_ball_zero_iff.mpr h1)
        (hEq.symm ▸ (C x).disc.agrees_boundary av ▸ hBdy_sub_Zopen x ⟨av, rfl⟩)
    exact ⟨h1, h2⟩
  have hPair_lt1_of : ∀ (C : ∀ x : Idx, SmoothCap4D (b x)),
      (∀ x (u : ClosedD2), (u : Euc 2) ∈ OpenD2 → (C x).disc.core u ∉ Z_open) →
      ∀ x y, x ≠ y → ∀ u v : ClosedD2, (C x).disc.core u = (C y).disc.core v →
        ‖(u : Euc 2)‖ < 1 ∧ ‖(v : Euc 2)‖ < 1 := by
    intro C hOpen x y hxy u v hEq
    have h1 : ‖u.1‖ < 1 := by
      by_contra hge
      have hu1 : ‖u.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hge)
      let au : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      have hbu := (C x).disc.agrees_boundary au
      by_cases hv1 : ‖v.1‖ = 1
      · let av : attachingRegion := ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩
        exact Set.disjoint_left.mp (hBdy_pw hxy) ⟨au, rfl⟩
          ⟨av, ((C y).disc.agrees_boundary av).symm.trans (hEq.symm.trans hbu)⟩
      · exact hOpen y v (mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp v.2) hv1))
          (hEq ▸ hbu ▸ hBdy_sub_Zopen x ⟨au, rfl⟩)
    have h2 : ‖v.1‖ < 1 := by
      by_contra hge
      have hv1 : ‖v.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp v.2) (not_lt.mp hge)
      let av : attachingRegion := ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩
      exact hOpen x u (mem_ball_zero_iff.mpr h1)
        (hEq.symm ▸ (C y).disc.agrees_boundary av ▸ hBdy_sub_Zopen y ⟨av, rfl⟩)
    exact ⟨h1, h2⟩
  -- Initial state `S₀` (`n = 0`)
  let S₀ : CdxUltra25EmbeddedSweepState b C₀ orient enum Z_open Z_core 0 := {
    C := C₀
    r_col := fun _ => 1 / 2
    hr_col := fun _ => ⟨le_rfl, by norm_num⟩
    sub := fun _ => Subset.rfl
    collar := fun _ _ _ => rfl
    open_disj := hInit_open
    core_disj := hInit_core
    unvisited := fun _ _ => rfl
    embedded_core := fun x h => cdxUltra25_core_injective_of_framing h
    self_tr := fun _ h => (Nat.not_lt_zero _ h).elim
    pair_tr := fun _ _ h => (Nat.not_lt_zero _ h).elim
    no_triple := fun _ _ _ h => (Nat.not_lt_zero _ h).elim }
  -- Inductive step `n → n + 1`
  have hStep : ∀ (n : ℕ) (S : CdxUltra25EmbeddedSweepState b C₀ orient enum Z_open Z_core n),
      ∃ S' : CdxUltra25EmbeddedSweepState b C₀ orient enum Z_open Z_core (n + 1),
        ∀ x : Idx, enum x ≠ n → S'.C x = S.C x ∧ S'.r_col x = S.r_col x := by
    intro n S
    by_cases hex : ∃ x₀ : Idx, enum x₀ = n
    swap
    · refine ⟨{
        C := S.C, r_col := S.r_col, hr_col := S.hr_col, sub := S.sub, collar := S.collar
        open_disj := S.open_disj, core_disj := S.core_disj
        unvisited := fun x hx => S.unvisited x (by omega)
        embedded_core := S.embedded_core
        self_tr := fun x hx => S.self_tr x (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hx) fun h => hex ⟨x, h⟩)
        pair_tr := fun x y hx hy => S.pair_tr x y
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hx) fun h => hex ⟨x, h⟩)
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hy) fun h => hex ⟨y, h⟩)
        no_triple := fun x₁ x₂ x₃ h1 h2 h3 => S.no_triple x₁ x₂ x₃
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) fun h => hex ⟨x₁, h⟩)
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h2) fun h => hex ⟨x₂, h⟩)
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h3) fun h => hex ⟨x₃, h⟩) },
        fun _ _ => ⟨rfl, rfl⟩⟩
    obtain ⟨x₀, hx₀⟩ := hex
    let NearPrev : Set Idx := {y : Idx | enum y < n ∧
      (Set.range (C₀ y).disc.framing ∩ Set.range (C₀ x₀).disc.framing).Nonempty}
    have hNear_fin : NearPrev.Finite :=
      (extra05E_lf_finite_inter_compact hInit_lf
        (isCompact_range (C₀ x₀).disc.framing.continuous)).subset fun _ h => h.2
    let Np : ℕ := hNear_fin.toFinset.card
    let ePrev : Fin Np ≃ NearPrev :=
      (hNear_fin.toFinset.equivFin.symm).trans
        (Equiv.subtypeEquivRight fun _ => Set.Finite.mem_toFinset hNear_fin)
    let bPrev : Fin Np → FramedDiskBoundary M K_obs := fun i => b (ePrev i).1
    let EPrev : ∀ i : Fin Np, CInfFramedDisc (bPrev i) := fun i => (S.C (ePrev i).1).disc
    let ClosedAvoid : Set M := Z_open ∪ Z_core x₀
    have hCl_closed : IsClosed ClosedAvoid := hZopen_cl.union (hZcore_cl x₀)
    have hE_bdy_in_Cl : ∀ (i : Fin Np) (y : ClosedD2), ‖(y : Euc 2)‖ = 1 →
        (EPrev i).core y ∈ ClosedAvoid := by
      intro i y hy1
      let a : attachingRegion := ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hy1⟩
      exact Or.inl (hBdy_sub_Zopen (ePrev i).1 ⟨a, ((EPrev i).agrees_boundary a).symm⟩)
    have hSelf_lt1 := hSelf_lt1_of S.C S.open_disj x₀
    have hMut_lt1 : ∀ (i : Fin Np) (u v : ClosedD2), (S.C x₀).disc.core u = (EPrev i).core v →
        ‖(u : Euc 2)‖ < 1 := fun i u v hEq => by
      have hne_ix : x₀ ≠ (ePrev i).1 := fun h => by
        have := (ePrev i).2.1; rw [← h, hx₀] at this; exact lt_irrefl _ this
      exact (hPair_lt1_of S.C S.open_disj x₀ (ePrev i).1 hne_ix u v hEq).1
    obtain ⟨R_hit, hRhit_lo, hRhit_hi, hSelf_R, hMut_R⟩ :=
      extra05E_exists_hit_radius_lt_one (S.C x₀).disc (S.C x₀).bij_fderiv EPrev hSelf_lt1 hMut_lt1
    let R : ℝ := max R_hit (S.r_col x₀)
    have hR_ge_half : (1 / 2 : ℝ) ≤ R := hRhit_lo.trans (le_max_left _ _)
    have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num) hR_ge_half
    have hR_lt1 : R < 1 := max_lt hRhit_hi (S.hr_col x₀).2
    have hR_le1 : R ≤ 1 := hR_lt1.le
    -- Finite previous double-point set `Z_avoid`
    have hPrev_self_fin : ∀ y ∈ NearPrev,
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (S.C y).disc.core p.1 = (S.C y).disc.core p.2}.Finite :=
      fun y hy => (swarmV5M2_collar_stability_self orient (S.C y).disc (S.C y).bij_fderiv
        (hSelf_lt1_of S.C S.open_disj y) (S.self_tr y hy.1)).1
    have hPrev_pair_fin : ∀ y₁ ∈ NearPrev, ∀ y₂ ∈ NearPrev, y₁ ≠ y₂ →
        {p : ClosedD2 × ClosedD2 | (S.C y₁).disc.core p.1 = (S.C y₂).disc.core p.2}.Finite :=
      fun y₁ hy₁ y₂ hy₂ hne => (swarmV5M2_collar_stability_disc orient (S.C y₁).disc (S.C y₁).bij_fderiv
        (S.C y₂).disc (hPair_lt1_of S.C S.open_disj y₁ y₂ hne) (S.pair_tr y₁ y₂ hy₁.1 hy₂.1 hne)).1
    let Z_avoid : Set M :=
      (⋃ y ∈ NearPrev, (fun p : ClosedD2 × ClosedD2 => (S.C y).disc.core p.1) ''
        {p | p.1 ≠ p.2 ∧ (S.C y).disc.core p.1 = (S.C y).disc.core p.2}) ∪
      (⋃ y₁ ∈ NearPrev, ⋃ y₂ ∈ NearPrev,
        if y₁ = y₂ then (∅ : Set M) else
          (fun p : ClosedD2 × ClosedD2 => (S.C y₁).disc.core p.1) ''
            {p | (S.C y₁).disc.core p.1 = (S.C y₂).disc.core p.2})
    have hZ_fin : Z_avoid.Finite :=
      (hNear_fin.biUnion fun y hy => (hPrev_self_fin y hy).image _).union
        (hNear_fin.biUnion fun y₁ hy₁ => hNear_fin.biUnion fun y₂ hy₂ => by
          split_ifs with hEq
          · exact Set.finite_empty
          · exact (hPrev_pair_fin y₁ hy₁ y₂ hy₂ hEq).image _)
    have hCl_avoid0 : ∀ u : ClosedD2, ‖u.1‖ < R → u.1 ∉ (∅ : Set (Euc 2)) →
        (S.C x₀).disc.core u ∉ ClosedAvoid := by
      intro u hu _ hmem
      rcases hmem with h1 | h2
      · exact S.open_disj x₀ u (mem_ball_zero_iff.mpr (hu.trans hR_lt1)) h1
      · exact Set.disjoint_left.mp (S.core_disj x₀) ⟨u, rfl⟩ h2
    -- Step A: Self-transversality fixing `{R ≤ ‖p.1‖}`
    obtain ⟨ra, hra0, hralt, _, _, _, φa, hφa_cd, hφa_supp, hφa_bd, _, _,
        hDa_selfC, hDa_selfTr, hDa_cl, _⟩ :=
      swarmV5M2_disc_make_self_transverse_fixCompact orient (K_S := (∅ : Set M)) (mS := 0) Fin.elim0
        (S.C x₀).disc hR_pos hR_le1 isClosed_empty (fun j => j.elim0) (S.C x₀).bij_fderiv
        (fun u v huv hEq => ⟨(hSelf_R u v huv hEq).1.trans_le (le_max_left _ _),
          (hSelf_R u v huv hEq).2.trans_le (le_max_left _ _), id, id⟩)
        hCl_closed hCl_avoid0 (fun j => j.elim0) zero_lt_one
    let Da := collarShearDisc (S.C x₀).disc hra0 hralt hR_le1 φa hφa_cd hφa_supp hφa_bd (S.C x₀).bij_fderiv
    have hDa_sub : Set.range Da.framing ⊆ Set.range (C₀ x₀).disc.framing :=
      (collarShearDisc_range_subset _ _ _ _ _ _ _ _ _).trans (S.sub x₀)
    have hDa_col : ∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → Da.framing p = (S.C x₀).disc.framing p :=
      fun p hp => collarShearDisc_framing_eq_of_norm_ge _ _ _ _ _ _ _ _ _ hp
    have hDa_bij := collarShearDisc_bijective_fderiv (S.C x₀).disc hra0 hralt hR_le1 φa hφa_cd hφa_supp hφa_bd
      (S.C x₀).bij_fderiv
    have hDa_EC : ∀ (i : Fin Np) (u v : ClosedD2), Da.core u = (EPrev i).core v →
        ‖u.1‖ < R ∧ ‖v.1‖ < 1 ∧ u.1 ∉ (∅ : Set (Euc 2)) := by
      intro i u v hEq
      have hu_lt : ‖u.1‖ < R := by
        by_contra hge; push Not at hge
        have h1 : Da.core u = (S.C x₀).disc.core u := hDa_col (u, ⟨0, mem_closedBall_self zero_le_one⟩) hge
        exact not_lt_of_ge hge ((hMut_R i u v (h1.symm.trans hEq)).trans_le (le_max_left _ _))
      have hv_lt : ‖v.1‖ < 1 := by
        by_contra hge
        have hv1 : ‖v.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp v.2) (not_lt.mp hge)
        exact hDa_cl u hu_lt id (hEq ▸ hE_bdy_in_Cl i v hv1)
      exact ⟨hu_lt, hv_lt, id⟩
    have hSC_core_eq : ∀ {y₁ y₂ : Idx}, y₁ = y₂ → (S.C y₁).disc.core = (S.C y₂).disc.core :=
      fun h => by subst h; rfl
    have hSC_map_eq : ∀ {y₁ y₂ : Idx}, y₁ = y₂ →
        discCoreMap4D (S.C y₁).disc = discCoreMap4D (S.C y₂).disc :=
      fun h => by subst h; rfl
    have hDa_ZC : ∀ u : ClosedD2, Da.core u ∈ Z_avoid → ‖u.1‖ < R ∧ u.1 ∉ (∅ : Set (Euc 2)) := by
      intro u huZ
      have hex_i : ∃ i : Fin Np, ∃ v : ClosedD2, Da.core u = (EPrev i).core v := by
        rcases huZ with hZs | hZp
        · obtain ⟨y, hy, p, _, hpEq⟩ := mem_iUnion₂.mp hZs
          refine ⟨ePrev.symm ⟨y, hy⟩, p.1, ?_⟩
          have hval : (ePrev (ePrev.symm ⟨y, hy⟩)).1 = y := congrArg Subtype.val (ePrev.apply_symm_apply ⟨y, hy⟩)
          change Da.core u = (S.C (ePrev (ePrev.symm ⟨y, hy⟩)).1).disc.core p.1
          rw [hSC_core_eq hval]; exact hpEq.symm
        · obtain ⟨y₁, hy₁, hy₂⟩ := mem_iUnion₂.mp hZp
          obtain ⟨y₂, _, hmem⟩ := mem_iUnion₂.mp hy₂
          split_ifs at hmem with hEqy
          · exact hmem.elim
          · obtain ⟨p, _, hpEq⟩ := hmem
            refine ⟨ePrev.symm ⟨y₁, hy₁⟩, p.1, ?_⟩
            have hval : (ePrev (ePrev.symm ⟨y₁, hy₁⟩)).1 = y₁ :=
              congrArg Subtype.val (ePrev.apply_symm_apply ⟨y₁, hy₁⟩)
            change Da.core u = (S.C (ePrev (ePrev.symm ⟨y₁, hy₁⟩)).1).disc.core p.1
            rw [hSC_core_eq hval]; exact hpEq.symm
      obtain ⟨i, v, hEq⟩ := hex_i
      exact ⟨(hDa_EC i u v hEq).1, id⟩
    -- Step B: Mutual transversality & avoiding `Z_avoid` fixing `{R ≤ ‖p.1‖}`
    obtain ⟨rb, hrb0, hrblt, _, _, _, φb, hφb_cd, hφb_supp, hφb_bd, _, _,
        hDb_selfC, hDb_EC, hDb_cl, hDb_Z, ⟨eb_self, heb_self⟩, _, hDb_Etr⟩ :=
      swarmV5M2_disc_make_transverse_fixCompact orient (K_S := (∅ : Set M)) (mS := 0) Fin.elim0
        EPrev hZ_fin Da hR_pos hR_le1 isClosed_empty (fun j => j.elim0) hDa_bij
        hDa_selfC hDa_EC hDa_ZC hCl_closed hDa_cl hE_bdy_in_Cl hDa_selfTr (fun j => j.elim0) zero_lt_one
    let Db := collarShearDisc Da hrb0 hrblt hR_le1 φb hφb_cd hφb_supp hφb_bd hDa_bij
    have hDb_sub : Set.range Db.framing ⊆ Set.range (C₀ x₀).disc.framing :=
      (collarShearDisc_range_subset _ _ _ _ _ _ _ _ _).trans hDa_sub
    have hDb_col : ∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → Db.framing p = (S.C x₀).disc.framing p :=
      fun p hp => (collarShearDisc_framing_eq_of_norm_ge _ _ _ _ _ _ _ _ _ hp).trans (hDa_col p hp)
    have hDb_bij := collarShearDisc_bijective_fderiv Da hrb0 hrblt hR_le1 φb hφb_cd hφb_supp hφb_bd hDa_bij
    have hDb_selfTr : ∀ u v : ClosedD2, u ≠ v → Db.core u = Db.core v →
        manifoldTransverseSign4D orient (discCoreMap4D Db) (discCoreMap4D Db) u.1 v.1 ≠ 0 := by
      intro u v huv hEq
      let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Db.core p.1 = Db.core p.2} := ⟨(u, v), huv, hEq⟩
      have h := heb_self (eb_self.symm q); rw [Equiv.apply_symm_apply] at h
      rw [h]; exact hDa_selfTr _ _ (eb_self.symm q).2.1 (eb_self.symm q).2.2
    -- Step C: Eliminate self-triple points & self-double points landing on `EPrev`
    obtain ⟨Dc, _, _, _, _, _, hDc_sub_b, hDc_col_b, hDc_bij, _, _, hDc_cl, hDc_Z,
        ⟨ec_self, hec_self⟩, _, hEc_stab, hDc_no3, _, hDc_noE⟩ :=
      swarmV5M2_disc_eliminate_bad_self_dp_fixCompact orient (K_S := (∅ : Set M)) (mS := 0) Fin.elim0
        EPrev hZ_fin Db hR_pos hR_le1 isClosed_empty (fun j => j.elim0) hDb_bij
        hDb_selfC hDb_EC hCl_closed hDb_cl hE_bdy_in_Cl hDb_Z hDb_selfTr (fun j => j.elim0) hDb_Etr
    have hDc_sub : Set.range Dc.framing ⊆ Set.range (C₀ x₀).disc.framing :=
      hDc_sub_b.trans hDb_sub
    have hDc_col : ∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → Dc.framing p = (S.C x₀).disc.framing p :=
      fun p hp => (hDc_col_b p hp).trans (hDb_col p hp)
    have hDc_selfTr : ∀ u v : ClosedD2, u ≠ v → Dc.core u = Dc.core v →
        manifoldTransverseSign4D orient (discCoreMap4D Dc) (discCoreMap4D Dc) u.1 v.1 ≠ 0 := by
      intro u v huv hEq
      let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Dc.core p.1 = Dc.core p.2} := ⟨(u, v), huv, hEq⟩
      have h := hec_self (ec_self.symm q); rw [Equiv.apply_symm_apply] at h
      rw [h]; exact hDb_selfTr _ _ (ec_self.symm q).2.1 (ec_self.symm q).2.2
    have hDc_Etr : ∀ (i : Fin Np) (u v : ClosedD2), Dc.core u = (EPrev i).core v →
        manifoldTransverseSign4D orient (discCoreMap4D Dc) (discCoreMap4D (EPrev i)) u.1 v.1 ≠ 0 := by
      intro i u v hEq
      obtain ⟨ec_E, hec_E⟩ := hEc_stab i
      let q : {p : ClosedD2 × ClosedD2 | Dc.core p.1 = (EPrev i).core p.2} := ⟨(u, v), hEq⟩
      have h := hec_E (ec_E.symm q); rw [Equiv.apply_symm_apply] at h
      rw [h]; exact hDb_Etr i _ _ (ec_E.symm q).2
    -- Upgrade `Dc` to `SmoothCap4D` preserving `.core` and `discCoreMap4D` identically
    have hDc_core_bdy : ∀ u : ClosedD2, ‖(u : Euc 2)‖ < 1 → Dc.core u ∉ Set.range (b x₀).map := by
      intro u hu hb
      by_cases hlt : ‖(u : Euc 2)‖ < R
      · exact hDc_cl u hlt id (Or.inl (hBdy_sub_Zopen x₀ hb))
      · have h1 : Dc.core u = (S.C x₀).disc.core u :=
          hDc_col (u, ⟨0, mem_closedBall_self zero_le_one⟩) (le_of_not_gt hlt)
        rw [h1] at hb
        exact S.open_disj x₀ u (mem_ball_zero_iff.mpr hu) (hBdy_sub_Zopen x₀ hb)
    obtain ⟨C_new, hCn_core, hCn_map, hCn_sub_c, _, hCn_col_c⟩ :=
      extra05E_mkSmoothCap_of_collar (S.C x₀) Dc hDc_bij hR_pos hR_lt1 hDc_col hDc_core_bdy
    have hCn_sub : Set.range C_new.disc.framing ⊆ Set.range (C₀ x₀).disc.framing :=
      hCn_sub_c.trans hDc_sub
    have hCn_col : ∀ p : StandardHandle, (1 + R) / 2 ≤ ‖(p.1 : Euc 2)‖ →
        C_new.disc.framing p = (C₀ x₀).disc.framing p := fun p hp =>
      (hCn_col_c p hp).trans (S.collar x₀ p ((le_max_right R_hit (S.r_col x₀)).trans (by linarith)))
    have hCn_open : ∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 → C_new.disc.core u ∉ Z_open := by
      intro u hu; rw [hCn_core]
      by_cases hlt : ‖(u : Euc 2)‖ < R
      · exact fun h => hDc_cl u hlt id (Or.inl h)
      · rw [show Dc.core u = (S.C x₀).disc.core u from
          hDc_col (u, ⟨0, mem_closedBall_self zero_le_one⟩) (le_of_not_gt hlt)]
        exact S.open_disj x₀ u hu
    have hCn_core_disj : Disjoint (Set.range C_new.disc.core) (Z_core x₀) := by
      rw [hCn_core, Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hmem
      by_cases hlt : ‖(u : Euc 2)‖ < R
      · exact hDc_cl u hlt id (Or.inr hmem)
      · rw [show Dc.core u = (S.C x₀).disc.core u from
          hDc_col (u, ⟨0, mem_closedBall_self zero_le_one⟩) (le_of_not_gt hlt)] at hmem
        exact Set.disjoint_left.mp (S.core_disj x₀) ⟨u, rfl⟩ hmem
    have hCn_core_inj (hInit : Function.Injective (C₀ x₀).disc.framing) :
        Function.Injective C_new.disc.core := by
      have hOrig : Function.Injective (S.C x₀).disc.framing := by
        rw [S.unvisited x₀ (by omega)]
        exact hInit
      have hDa_inj : Function.Injective Da.framing :=
        cdxUltra25_collarShearDisc_injective (S.C x₀).disc hOrig hra0 hralt hR_le1
          φa hφa_cd hφa_supp hφa_bd (S.C x₀).bij_fderiv
      have hDa_core := cdxUltra25_core_injective_of_framing hDa_inj
      have hDb_core : Function.Injective Db.core := by
        intro u v hEq
        by_contra hne
        let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Db.core p.1 = Db.core p.2} :=
          ⟨(u,v),hne,hEq⟩
        let q' := eb_self.symm q
        exact q'.2.1 (hDa_core q'.2.2)
      rw [hCn_core]
      intro u v hEq
      by_contra hne
      let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Dc.core p.1 = Dc.core p.2} :=
        ⟨(u,v),hne,hEq⟩
      let q' := ec_self.symm q
      exact q'.2.1 (hDb_core q'.2.2)
    -- Update ONLY index `x₀`
    let C' : ∀ x : Idx, SmoothCap4D (b x) := fun x => if h : x = x₀ then h ▸ C_new else S.C x
    let r_col' : Idx → ℝ := fun x => if x = x₀ then (1 + R) / 2 else S.r_col x
    have hC'_eq : C' x₀ = C_new := by simp [C']
    have hC'_ne : ∀ {x}, x ≠ x₀ → C' x = S.C x := fun {x} hne => by simp [C', hne]
    have hNear_of_hit : ∀ {y : Idx} {u v : ClosedD2}, enum y < n →
        Dc.core u = (S.C y).disc.core v → y ∈ NearPrev := fun {y u v} hy hEq =>
      ⟨hy, Dc.core u, S.sub y ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), hEq.symm⟩,
        hDc_sub ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩⟩
    have hEPrev_val : ∀ {y : Idx} (hy : y ∈ NearPrev),
        (EPrev (ePrev.symm ⟨y, hy⟩)).core = (S.C y).disc.core ∧
        discCoreMap4D (EPrev (ePrev.symm ⟨y, hy⟩)) = discCoreMap4D (S.C y).disc := by
      intro y hy
      have hval : (ePrev (ePrev.symm ⟨y, hy⟩)).1 = y := congrArg Subtype.val (ePrev.apply_symm_apply ⟨y, hy⟩)
      exact ⟨hSC_core_eq hval, hSC_map_eq hval⟩
    refine ⟨{
      C := C'
      r_col := r_col'
      hr_col := fun x => by
        by_cases h : x = x₀
        · subst h; simp only [r_col', ↓reduceIte]; constructor <;> linarith
        · simp only [r_col', h, ↓reduceIte]; exact S.hr_col x
      sub := fun x => by
        by_cases h : x = x₀
        · subst h; rw [hC'_eq]; exact hCn_sub
        · rw [hC'_ne h]; exact S.sub x
      collar := fun x p hp => by
        by_cases h : x = x₀
        · subst h; rw [hC'_eq]; exact hCn_col p (by simpa [r_col'] using hp)
        · rw [hC'_ne h]; exact S.collar x p (by simpa [r_col', h] using hp)
      open_disj := fun x => by
        by_cases h : x = x₀
        · subst h; rw [hC'_eq]; exact hCn_open
        · rw [hC'_ne h]; exact S.open_disj x
      core_disj := fun x => by
        by_cases h : x = x₀
        · subst h; rw [hC'_eq]; exact hCn_core_disj
        · rw [hC'_ne h]; exact S.core_disj x
      unvisited := fun x hx => by
        have hne : x ≠ x₀ := by
          intro h
          subst x
          omega
        rw [hC'_ne hne]
        exact S.unvisited x (by omega)
      embedded_core := fun x hInit => by
        by_cases h : x = x₀
        · subst h; rw [hC'_eq]; exact hCn_core_inj hInit
        · rw [hC'_ne h]; exact S.embedded_core x hInit
      self_tr := fun x hx => by
        by_cases h : x = x₀
        · subst h; rw [hC'_eq, hCn_core, hCn_map]; exact hDc_selfTr
        · rw [hC'_ne h]
          exact S.self_tr x (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hx) fun he => h (henum_inj (he.trans hx₀.symm)))
      pair_tr := fun x y hx hy hxy u v hEq => by
        by_cases hx0 : x = x₀
        · subst hx0
          have hy_lt : enum y < n :=
            Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hy) fun he => hxy (henum_inj (hx₀.trans he.symm))
          rw [hC'_eq, hC'_ne (Ne.symm hxy), hCn_core] at hEq
          rw [hC'_eq, hC'_ne (Ne.symm hxy), hCn_map]
          have hyN : y ∈ NearPrev := hNear_of_hit hy_lt hEq
          have htr := hDc_Etr (ePrev.symm ⟨y, hyN⟩) u v (by rw [(hEPrev_val hyN).1]; exact hEq)
          rwa [(hEPrev_val hyN).2] at htr
        · by_cases hy0 : y = x₀
          · subst hy0
            have hx_lt : enum x < n :=
              Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hx) fun he => hx0 (henum_inj (he.trans hx₀.symm))
            rw [hC'_eq, hC'_ne hx0, hCn_core] at hEq
            rw [hC'_eq, hC'_ne hx0, hCn_map]
            have hxN : x ∈ NearPrev := hNear_of_hit hx_lt hEq.symm
            have htr := hDc_Etr (ePrev.symm ⟨x, hxN⟩) v u (by rw [(hEPrev_val hxN).1]; exact hEq.symm)
            rw [(hEPrev_val hxN).2] at htr
            intro h0
            have hEq_map : discCoreMap4D (S.C x).disc u.1 = discCoreMap4D Dc v.1 := by
              rw [show discCoreMap4D (S.C x).disc u.1 = (S.C x).disc.core u from
                    (S.C x).disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩),
                  show discCoreMap4D Dc v.1 = Dc.core v from
                    Dc.extMap_eq (v, ⟨0, mem_closedBall_self zero_le_one⟩)]
              exact hEq
            have hsym := manifoldTransverseSign4D_swap orient hEq_map
            rw [h0] at hsym; exact htr hsym
          · rw [hC'_ne hx0, hC'_ne hy0] at hEq ⊢
            exact S.pair_tr x y
              (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hx) fun he => hx0 (henum_inj (he.trans hx₀.symm)))
              (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hy) fun he => hy0 (henum_inj (he.trans hx₀.symm)))
              hxy u v hEq
      no_triple := fun x₁ x₂ x₃ h1 h2 h3 u₁ u₂ u₃ h12 h13 h23 hEq12 hEq13 => by
        have hlt_of_ne : ∀ {x}, enum x < n + 1 → x ≠ x₀ → enum x < n := fun {x} hx hne =>
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hx) fun he => hne (henum_inj (he.trans hx₀.symm))
        by_cases e1 : x₁ = x₀ <;> by_cases e2 : x₂ = x₀ <;> by_cases e3 : x₃ = x₀
        · subst e1; subst e2; subst e3
          simp only [hC'_eq, hCn_core] at hEq12 hEq13
          exact hDc_no3 u₁ u₂ u₃ (fun h => h12 (by rw [h])) (fun h => h13 (by rw [h]))
            (fun h => h23 (by rw [h])) hEq12 hEq13
        · subst e1; subst e2
          simp only [hC'_eq, hC'_ne e3, hCn_core] at hEq12 hEq13
          have hN3 : x₃ ∈ NearPrev := hNear_of_hit (hlt_of_ne h3 e3) hEq13
          exact hDc_noE (ePrev.symm ⟨x₃, hN3⟩) u₁ u₂ u₃ (fun h => h12 (by rw [h])) hEq12
            (by rw [(hEPrev_val hN3).1]; exact hEq13)
        · subst e1; subst e3
          simp only [hC'_eq, hC'_ne e2, hCn_core] at hEq12 hEq13
          have hN2 : x₂ ∈ NearPrev := hNear_of_hit (hlt_of_ne h2 e2) hEq12
          exact hDc_noE (ePrev.symm ⟨x₂, hN2⟩) u₁ u₃ u₂ (fun h => h13 (by rw [h])) hEq13
            (by rw [(hEPrev_val hN2).1]; exact hEq12)
        · subst e1
          simp only [hC'_eq, hC'_ne e2, hC'_ne e3, hCn_core] at hEq12 hEq13
          have hN2 : x₂ ∈ NearPrev := hNear_of_hit (hlt_of_ne h2 e2) hEq12
          have hN3 : x₃ ∈ NearPrev := hNear_of_hit (hlt_of_ne h3 e3) hEq13
          have h23_eq : (S.C x₂).disc.core u₂ = (S.C x₃).disc.core u₃ := hEq12.symm.trans hEq13
          have hinZ : Dc.core u₁ ∈ Z_avoid := by
            by_cases hx23 : x₂ = x₃
            · subst hx23
              have hu23 : u₂ ≠ u₃ := fun h => h23 (by rw [h])
              exact Or.inl (mem_iUnion₂.mpr ⟨x₂, hN2, (u₂, u₃), ⟨hu23, h23_eq⟩, hEq12.symm⟩)
            · exact Or.inr (mem_iUnion₂.mpr ⟨x₂, hN2, mem_iUnion₂.mpr ⟨x₃, hN3, by
                simp only [hx23, ↓reduceIte]; exact ⟨(u₂, u₃), h23_eq, hEq12.symm⟩⟩⟩)
          exact Set.disjoint_left.mp hDc_Z ⟨u₁, rfl⟩ hinZ
        · subst e2; subst e3
          simp only [hC'_eq, hC'_ne e1, hCn_core] at hEq12 hEq13
          have hN1 : x₁ ∈ NearPrev := hNear_of_hit (hlt_of_ne h1 e1) hEq12.symm
          exact hDc_noE (ePrev.symm ⟨x₁, hN1⟩) u₂ u₃ u₁ (fun h => h23 (by rw [h]))
            (hEq12.symm.trans hEq13) (by rw [(hEPrev_val hN1).1]; exact hEq12.symm)
        · subst e2
          simp only [hC'_eq, hC'_ne e1, hC'_ne e3, hCn_core] at hEq12 hEq13
          have hN1 : x₁ ∈ NearPrev := hNear_of_hit (hlt_of_ne h1 e1) hEq12.symm
          have hN3 : x₃ ∈ NearPrev := hNear_of_hit (hlt_of_ne h3 e3) (hEq12.symm.trans hEq13)
          have hinZ : Dc.core u₂ ∈ Z_avoid := by
            by_cases hx13 : x₁ = x₃
            · subst hx13
              have hu13 : u₁ ≠ u₃ := fun h => h13 (by rw [h])
              exact Or.inl (mem_iUnion₂.mpr ⟨x₁, hN1, (u₁, u₃), ⟨hu13, hEq13⟩, hEq12⟩)
            · exact Or.inr (mem_iUnion₂.mpr ⟨x₁, hN1, mem_iUnion₂.mpr ⟨x₃, hN3, by
                simp only [hx13, ↓reduceIte]; exact ⟨(u₁, u₃), hEq13, hEq12⟩⟩⟩)
          exact Set.disjoint_left.mp hDc_Z ⟨u₂, rfl⟩ hinZ
        · subst e3
          simp only [hC'_eq, hC'_ne e1, hC'_ne e2, hCn_core] at hEq12 hEq13
          have hN1 : x₁ ∈ NearPrev := hNear_of_hit (hlt_of_ne h1 e1) hEq13.symm
          have hN2 : x₂ ∈ NearPrev := hNear_of_hit (hlt_of_ne h2 e2) (hEq13.symm.trans hEq12)
          have hinZ : Dc.core u₃ ∈ Z_avoid := by
            by_cases hx12 : x₁ = x₂
            · subst hx12
              have hu12 : u₁ ≠ u₂ := fun h => h12 (by rw [h])
              exact Or.inl (mem_iUnion₂.mpr ⟨x₁, hN1, (u₁, u₂), ⟨hu12, hEq12⟩, hEq13⟩)
            · exact Or.inr (mem_iUnion₂.mpr ⟨x₁, hN1, mem_iUnion₂.mpr ⟨x₂, hN2, by
                simp only [hx12, ↓reduceIte]; exact ⟨(u₁, u₂), hEq12, hEq13⟩⟩⟩)
          exact Set.disjoint_left.mp hDc_Z ⟨u₃, rfl⟩ hinZ
        · simp only [hC'_ne e1, hC'_ne e2, hC'_ne e3] at hEq12 hEq13
          exact S.no_triple x₁ x₂ x₃ (hlt_of_ne h1 e1) (hlt_of_ne h2 e2) (hlt_of_ne h3 e3)
            u₁ u₂ u₃ h12 h13 h23 hEq12 hEq13 },
      fun x hne => by
        have hxne : x ≠ x₀ := fun h => hne (h ▸ hx₀)
        exact ⟨hC'_ne hxne, by simp [r_col', hxne]⟩⟩
  -- Build the sequence `seq : ∀ n, CdxUltra25EmbeddedSweepState ... n` by recursion on `n`
  let seq : ∀ n : ℕ, CdxUltra25EmbeddedSweepState b C₀ orient enum Z_open Z_core n :=
    Nat.rec S₀ fun n Sn => (hStep n Sn).choose
  have hSeq_fix : ∀ (n : ℕ) (x : Idx), enum x ≠ n →
      (seq (n + 1)).C x = (seq n).C x ∧ (seq (n + 1)).r_col x = (seq n).r_col x :=
    fun n x hx => (hStep n (seq n)).choose_spec x hx
  have hSeq_stable : ∀ (m n : ℕ) (x : Idx), enum x < m → m ≤ n →
      (seq n).C x = (seq m).C x ∧ (seq n).r_col x = (seq m).r_col x := by
    intro m n x hxm hmn
    induction hmn with
    | refl => exact ⟨rfl, rfl⟩
    | @step k hmk ih =>
      have hne : enum x ≠ k := ne_of_lt (lt_of_lt_of_le hxm hmk)
      exact ⟨(hSeq_fix k x hne).1.trans ih.1, (hSeq_fix k x hne).2.trans ih.2⟩
  let C_lim : ∀ x : Idx, SmoothCap4D (b x) := fun x => (seq (enum x + 1)).C x
  let r_lim : Idx → ℝ := fun x => (seq (enum x + 1)).r_col x
  have hClim_at : ∀ {n : ℕ} (x : Idx), enum x < n →
      (seq n).C x = C_lim x ∧ (seq n).r_col x = r_lim x := fun {n} x hxn =>
    hSeq_stable (enum x + 1) n x (Nat.lt_succ_self _) hxn
  have hLim_open : ∀ x (u : ClosedD2), (u : Euc 2) ∈ OpenD2 → (C_lim x).disc.core u ∉ Z_open :=
    fun x => (seq (enum x + 1)).open_disj x
  have hLim_sub : ∀ x, Set.range (C_lim x).disc.framing ⊆ Set.range (C₀ x).disc.framing :=
    fun x => (seq (enum x + 1)).sub x
  have hLim_lf : LocallyFinite fun x : Idx => Set.range (C_lim x).disc.framing :=
    hInit_lf.subset hLim_sub
  have hLim_self_tr : ∀ x (u v : ClosedD2), u ≠ v → (C_lim x).disc.core u = (C_lim x).disc.core v →
      manifoldTransverseSign4D orient (discCoreMap4D (C_lim x).disc) (discCoreMap4D (C_lim x).disc) u.1 v.1 ≠ 0 :=
    fun x => (seq (enum x + 1)).self_tr x (Nat.lt_succ_self _)
  have hLim_pair_tr : ∀ x y, x ≠ y → ∀ u v : ClosedD2, (C_lim x).disc.core u = (C_lim y).disc.core v →
      manifoldTransverseSign4D orient (discCoreMap4D (C_lim x).disc) (discCoreMap4D (C_lim y).disc) u.1 v.1 ≠ 0 := by
    intro x y hxy u v hEq
    let N := max (enum x) (enum y) + 1
    have hxN : enum x < N := Nat.lt_succ_of_le (le_max_left _ _)
    have hyN : enum y < N := Nat.lt_succ_of_le (le_max_right _ _)
    have hcx := (hClim_at x hxN).1
    have hcy := (hClim_at y hyN).1
    rw [← hcx, ← hcy] at hEq ⊢
    exact (seq N).pair_tr x y hxN hyN hxy u v hEq
  have hLim_no_triple : ∀ x₁ x₂ x₃ (u₁ u₂ u₃ : ClosedD2),
      (x₁, u₁) ≠ (x₂, u₂) → (x₁, u₁) ≠ (x₃, u₃) → (x₂, u₂) ≠ (x₃, u₃) →
      (C_lim x₁).disc.core u₁ = (C_lim x₂).disc.core u₂ →
      (C_lim x₁).disc.core u₁ ≠ (C_lim x₃).disc.core u₃ := by
    intro x₁ x₂ x₃ u₁ u₂ u₃ h12 h13 h23 hEq12
    let N := max (max (enum x₁) (enum x₂)) (enum x₃) + 1
    have h1N : enum x₁ < N := Nat.lt_succ_of_le ((le_max_left _ _).trans (le_max_left _ _))
    have h2N : enum x₂ < N := Nat.lt_succ_of_le ((le_max_right _ _).trans (le_max_left _ _))
    have h3N : enum x₃ < N := Nat.lt_succ_of_le (le_max_right _ _)
    rw [← (hClim_at x₁ h1N).1, ← (hClim_at x₂ h2N).1] at hEq12
    rw [← (hClim_at x₁ h1N).1, ← (hClim_at x₃ h3N).1]
    exact (seq N).no_triple x₁ x₂ x₃ h1N h2N h3N u₁ u₂ u₃ h12 h13 h23 hEq12
  have hLim_self_fin : ∀ x,
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (C_lim x).disc.core p.1 = (C_lim x).disc.core p.2}.Finite :=
    fun x => (swarmV5M2_collar_stability_self orient (C_lim x).disc (C_lim x).bij_fderiv
      (hSelf_lt1_of C_lim hLim_open x) (hLim_self_tr x)).1
  have hLim_pair_fin : ∀ x y, x ≠ y →
      {p : ClosedD2 × ClosedD2 | (C_lim x).disc.core p.1 = (C_lim y).disc.core p.2}.Finite :=
    fun x y hxy => (swarmV5M2_collar_stability_disc orient (C_lim x).disc (C_lim x).bij_fderiv
      (C_lim y).disc (hPair_lt1_of C_lim hLim_open x y hxy) (hLim_pair_tr x y hxy)).1
  -- Post-sweep collar tightening: raise `r_col x` to `r_final x ∈ [r_lim x, 1)` strictly above ALL
  -- self-hit and cross-hit preimage norms on `C_lim x`!
  have hR_final_ex (x : Idx) : ∃ r_f : ℝ, r_lim x ≤ r_f ∧ r_f < 1 ∧
      (∀ u v : ClosedD2, u ≠ v → (C_lim x).disc.core u = (C_lim x).disc.core v →
        ‖(u : Euc 2)‖ < r_f ∧ ‖(v : Euc 2)‖ < r_f) ∧
      (∀ y : Idx, x ≠ y → ∀ u v : ClosedD2, (C_lim x).disc.core u = (C_lim y).disc.core v →
        ‖(u : Euc 2)‖ < r_f) := by
    let NearAll : Set Idx := {y : Idx | x ≠ y ∧
      (Set.range (C_lim y).disc.framing ∩ Set.range (C_lim x).disc.framing).Nonempty}
    have hNearAll_fin : NearAll.Finite :=
      (extra05E_lf_finite_inter_compact hLim_lf
        (isCompact_range (C_lim x).disc.framing.continuous)).subset fun _ h => h.2
    let mA : ℕ := hNearAll_fin.toFinset.card
    let eA : Fin mA ≃ NearAll :=
      (hNearAll_fin.toFinset.equivFin.symm).trans
        (Equiv.subtypeEquivRight fun _ => Set.Finite.mem_toFinset hNearAll_fin)
    let EA : ∀ j : Fin mA, CInfFramedDisc (b (eA j).1) := fun j => (C_lim (eA j).1).disc
    obtain ⟨R_all, _, hRall_lt1, hRall_self, hRall_mut⟩ :=
      extra05E_exists_hit_radius_lt_one (C_lim x).disc (C_lim x).bij_fderiv EA
        (hSelf_lt1_of C_lim hLim_open x)
        (fun j u v hEq => (hPair_lt1_of C_lim hLim_open x (eA j).1 (eA j).2.1 u v hEq).1)
    let r_f : ℝ := max (r_lim x) R_all
    refine ⟨r_f, le_max_left _ _, max_lt ((seq (enum x + 1)).hr_col x).2 hRall_lt1,
      fun u v huv hEq => ⟨(hRall_self u v huv hEq).1.trans_le (le_max_right _ _),
        (hRall_self u v huv hEq).2.trans_le (le_max_right _ _)⟩,
      fun y hxy u v hEq => ?_⟩
    have hyN : y ∈ NearAll :=
      ⟨hxy, (C_lim x).disc.core u,
        (C_lim y).disc.range_core_subset ⟨v, hEq.symm⟩,
        (C_lim x).disc.range_core_subset ⟨u, rfl⟩⟩
    have hval : (eA (eA.symm ⟨y, hyN⟩)).1 = y := congrArg Subtype.val (eA.apply_symm_apply ⟨y, hyN⟩)
    have hCore_eq : (EA (eA.symm ⟨y, hyN⟩)).core = (C_lim y).disc.core := by
      change (C_lim (eA (eA.symm ⟨y, hyN⟩)).1).disc.core = (C_lim y).disc.core
      rw [hval]
    exact (hRall_mut (eA.symm ⟨y, hyN⟩) u v (by rw [hCore_eq]; exact hEq)).trans_le (le_max_right _ _)
  choose r_f hrf_ge hrf_lt1 hrf_self hrf_pair using hR_final_ex
  exact ⟨{
    C := C_lim
    r_col := r_f
    hr_col := fun x => ⟨((seq (enum x + 1)).hr_col x).1.trans (hrf_ge x), hrf_lt1 x⟩
    sub := hLim_sub
    collar := fun x p hp => (seq (enum x + 1)).collar x p ((hrf_ge x).trans hp)
    open_disj := hLim_open
    core_disj := fun x => (seq (enum x + 1)).core_disj x
    self_tr := hLim_self_tr
    pair_tr := hLim_pair_tr
    no_triple := hLim_no_triple
    self_fin := hLim_self_fin
    pair_fin := hLim_pair_fin
    hit_lt_rcol_self := hrf_self
    hit_lt_rcol_pair := fun x y hxy u v hEq =>
      ⟨hrf_pair x y hxy u v hEq, hrf_pair y x hxy.symm v u hEq.symm⟩
    lf := hLim_lf
    enum := enum
    enum_inj := henum_inj },
    fun x h => (seq (enum x + 1)).embedded_core x h⟩

#print axioms cdxUltra25_core_injective_of_framing
#print axioms cdxUltra25_collarShearDisc_injective
#print axioms cdxUltra25_exists_generic_capFamily_preserve_embedded

end Poincare4DModern.Core
