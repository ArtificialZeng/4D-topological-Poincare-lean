import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Cap7GenPosHelpers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Module 3B: Global Locally Finite `cap7` General Position

Upgrades any `C1 : P1BDirectOneStoreyCappedTowerV2 D H5` to a globally general-position Level-7
cap family `cap7_gp` on the EXACT same 6-level towers `C1.T6` (inducing `C1_gp` with `T6 = C1.T6`),
preserving every `C1` invariant (`balanced = 0`, `collar`, `cap7_open_disj_base`, `cap7_foreign_base`,
`cap7_disj_obs`, `cap7_small`) while achieving global self-transversality, pairwise transversality,
finiteness of all mutual/self intersections, and zero triple points across ALL `(k, t)`!
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section GlobalCap7GenPos

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma p1bStep3_locallyFinite_inter_compact {α : Type*} {f : α → Set M}
    (hlf : LocallyFinite f) {C : Set M} (hC : IsCompact C) :
    {i : α | (f i ∩ C).Nonempty}.Finite := by
  have hopen : ∀ x ∈ C, IsOpen (interior (hlf x).choose) := fun _ _ => isOpen_interior
  obtain ⟨t, _, ht_fin, ht_cov⟩ := hC.elim_finite_subcover_image hopen (fun x hx =>
    Set.mem_iUnion₂.mpr ⟨x, hx, mem_interior_iff_mem_nhds.mpr (hlf x).choose_spec.1⟩)
  refine (ht_fin.biUnion fun x _ => (hlf x).choose_spec.2).subset ?_
  rintro i ⟨y, hyf, hyC⟩
  obtain ⟨x, hxt, hyU⟩ := Set.mem_iUnion₂.mp (ht_cov hyC)
  exact Set.mem_iUnion₂.mpr ⟨x, hxt, ⟨y, hyf, interior_subset hyU⟩⟩

/-- Boundary circle of `(C1.cap7 k t).disc.disc.core` equals `(C1.T6 k).Φ '' (terminalBoundary t).support`. -/
lemma p1bStep3_cap7_bdyCore_eq (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (k : OG.κ) (t : (C1.T6 k).tower.Terminal) :
    (C1.cap7 k t).disc.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ = 1} =
      (C1.T6 k).Φ '' ((C1.T6 k).tower.terminalBoundary t).support := by
  ext y; constructor
  · rintro ⟨u, hu1, rfl⟩
    let p : complexTwoSpace := (complexToEuc2CLE_A8.symm u.1, 0)
    have hp_att : p ∈ attachingCircle := attachingCircle_iff.mpr ⟨by simp only [p, complexToEuc2CLE_A8_symm_norm]; exact hu1, rfl⟩
    have hp_euc : complexTwoToEuc4CLE_A8 p = handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      simp [p, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
    have hcol := (C1.cap7 k t).collar.self_of_nhdsSet hp_att
    change (C1.T6 k).Φ (((C1.T6 k).tower.terminalBoundary t).chart p) =
      (C1.cap7 k t).disc.disc.extMap (complexTwoToEuc4CLE_A8 p) at hcol
    rw [hp_euc, (C1.cap7 k t).disc.disc.extMap_eq] at hcol
    exact ⟨_, ⟨p, hp_att, rfl⟩, hcol⟩
  · rintro ⟨_, ⟨p, hp_att, rfl⟩, rfl⟩
    have hp := attachingCircle_iff.mp hp_att
    let u : ClosedD2 := ⟨complexToEuc2CLE_A8 p.1, by rw [mem_closedBall_zero_iff, complexToEuc2CLE_A8_norm, hp.1]⟩
    have hu1 : ‖(u : Euc 2)‖ = 1 := by simp [u, hp.1]
    have hp_euc : complexTwoToEuc4CLE_A8 p = handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      simp [u, complexTwoToEuc4CLE_A8_apply, handleToEuc4, hp.2]
    have hcol := (C1.cap7 k t).collar.self_of_nhdsSet hp_att
    change (C1.T6 k).Φ (((C1.T6 k).tower.terminalBoundary t).chart p) =
      (C1.cap7 k t).disc.disc.extMap (complexTwoToEuc4CLE_A8 p) at hcol
    rw [hp_euc, (C1.cap7 k t).disc.disc.extMap_eq] at hcol
    exact ⟨u, hu1, hcol.symm⟩

/-- For any distinct `a ≠ b : Σ k, (C1.T6 k).tower.Terminal`, the core of `cap7 a` is disjoint from
the boundary circle of `cap7 b`. -/
lemma p1bStep3_cap7_core_disj_other_bdy (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    {a b : Σ k : OG.κ, (C1.T6 k).tower.Terminal} (hne : a ≠ b) :
    Disjoint (range (C1.cap7 a.1 a.2).disc.disc.core)
      ((C1.T6 b.1).Φ '' ((C1.T6 b.1).tower.terminalBoundary b.2).support) := by
  have hSb_base : (C1.T6 b.1).Φ '' ((C1.T6 b.1).tower.terminalBoundary b.2).support ⊆
      (C1.T6 b.1).baseCarrier :=
    (image_mono ((C1.T6 b.1).tower.outlet_subset b.2 |>.trans subset_union_left)).trans subset_union_left
  by_cases hk : a.1 = b.1
  · rcases a with ⟨k, t₁⟩; rcases b with ⟨l, t₂⟩; dsimp only at hk; subst hk
    have ht : t₁ ≠ t₂ := fun h => hne (by rw [h])
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ hSb
    by_cases hu : ‖(u : Euc 2)‖ < 1
    · exact Set.disjoint_left.mp (C1.cap7_open_disj_base k t₁ k)
        ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hu, rfl⟩ (hSb_base hSb)
    · have hu1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      have hSa : (C1.cap7 k t₁).disc.disc.core u ∈ (C1.T6 k).Φ '' ((C1.T6 k).tower.terminalBoundary t₁).support := by
        rw [← p1bStep3_cap7_bdyCore_eq C1 k t₁]; exact ⟨u, hu1, rfl⟩
      rcases hSa with ⟨z₁, hz₁, hEq₁⟩; rcases hSb with ⟨z₂, hz₂, hEq₂⟩
      have hz₁W : z₁ ∈ (C1.T6 k).W := (C1.T6 k).base_sub (Or.inl ((C1.T6 k).tower.outlet_subset t₁ hz₁))
      have hz₂W : z₂ ∈ (C1.T6 k).W := (C1.T6 k).base_sub (Or.inl ((C1.T6 k).tower.outlet_subset t₂ hz₂))
      have hzEq := (C1.T6 k).injective hz₁W hz₂W (hEq₁.trans hEq₂.symm)
      exact Set.disjoint_left.mp
        (p1bStep3_terminalBoundary_pw (C1.T6 k).admissible (C1.T6 k).levels (C1.T6 k).uncapped_nonempty ht)
        hz₁ (hzEq ▸ hz₂)
  · exact (C1.cap7_foreign_base a.1 a.2 b.1 hk).mono (C1.cap7 a.1 a.2).disc.disc.range_core_subset hSb_base

/-- Internal state of the deterministic `Nat.rec` countably infinite general-position induction. -/
private structure Cap7GPState (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (R ρ : (Σ k : OG.κ, (C1.T6 k).tower.Terminal) → ℝ)
    (hρ0 : ∀ a, 0 < ρ a) (hρ1 : ∀ a, ρ a ≤ 1)
    (enum : (Σ k : OG.κ, (C1.T6 k).tower.Terminal) → ℕ) (n : ℕ) where
  disc : ∀ a : Σ k : OG.κ, (C1.T6 k).tower.Terminal, CInfFramedDisc (C1.cap7 a.1 a.2).b
  sub : ∀ a, range (disc a).framing ⊆ range (C1.cap7 a.1 a.2).disc.disc.framing
  thin_sub : ∀ a, range (p1bStep3_thinDisc (disc a) (hρ0 a) (hρ1 a)).framing ⊆
    range (p1bStep3_thinDisc (C1.cap7 a.1 a.2).disc.disc (hρ0 a) (hρ1 a)).framing
  openB_sub : ∀ a, (disc a).framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
    (C1.cap7 a.1 a.2).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}
  ext_eq : ∀ a (u v : Euc 2), R a ≤ ‖u‖ →
    (disc a).extMap (euc2ProdToEuc4 (u, v)) = (C1.cap7 a.1 a.2).disc.disc.extMap (euc2ProdToEuc4 (u, v))
  bij : ∀ a (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((disc a).extMap (handleToEuc4 p)) ∘ (disc a).extMap) (handleToEuc4 p))
  self_central : ∀ a (x y : ClosedD2), x ≠ y → (disc a).core x = (disc a).core y → ‖x.1‖ < R a ∧ ‖y.1‖ < R a
  self_tr : ∀ a (x y : ClosedD2), x ≠ y → (disc a).core x = (disc a).core y →
    manifoldTransverseSign4D P.orient (discCoreMap4D (disc a)) (discCoreMap4D (disc a)) x.1 y.1 ≠ 0
  balanced : ∀ a, discSelfInterSignSum P.orient (disc a) = 0
  self_no3 : ∀ a (x₁ x₂ x₃ : ClosedD2), x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
    (disc a).core x₁ = (disc a).core x₂ → (disc a).core x₁ ≠ (disc a).core x₃
  pair_tr : ∀ a b, enum a < n → enum b < n → a ≠ b → ∀ x y : ClosedD2,
    (disc a).core x = (disc b).core y →
    manifoldTransverseSign4D P.orient (discCoreMap4D (disc a)) (discCoreMap4D (disc b)) x.1 y.1 ≠ 0
  no_triple : ∀ a b c (x y z : ClosedD2),
    enum a < n → enum b < n → enum c < n →
    (a, x) ≠ (b, y) → (a, x) ≠ (c, z) → (b, y) ≠ (c, z) →
    (disc a).core x = (disc b).core y → (disc a).core x ≠ (disc c).core z
  init_ge : ∀ a, n ≤ enum a → disc a = (C1.cap7 a.1 a.2).disc.disc

set_option maxHeartbeats 1600000 in
/-- **Global Countably Infinite Locally Finite `cap7` General Position (`p1bStep3_cap7_global_transverse`)**:
Perturbs the entire countably infinite, locally finite family `{C1.cap7 k t}` inside each cap's
open framing interior (fixing a neighborhood of every `attachingCircle` identically!) to produce
`cap7_gp` on the EXACT same 6-level towers `C1.T6` (and hence `C1_gp : P1BDirectOneStoreyCappedTowerV2 D H5`
with `C1_gp.T6 = C1.T6`) having full global self-transversality, pairwise transversality, finiteness
of all mutual/self intersections, and zero triple points across ALL `(k, t)`! -/
theorem p1bStep3_cap7_global_transverse
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5) :
    ∃ cap7_gp : ∀ k (t : (C1.T6 k).tower.Terminal),
        SwarmLevel4OutletDisk P.orient OG.obstacleWExt
          ((C1.T6 k).tower.terminalBoundary t) (C1.T6 k).Φ ((C1.T6 k).D_o t) ((C1.T6 k).U_mod t),
      (∀ (k : OG.κ) (t : (C1.T6 k).tower.Terminal),
        range (cap7_gp k t).disc.disc.framing ⊆ range (C1.cap7 k t).disc.disc.framing) ∧
      (∀ (k : OG.κ) (t : (C1.T6 k).tower.Terminal) (l : OG.κ),
        Disjoint ((cap7_gp k t).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
          (C1.T6 l).baseCarrier) ∧
      (∀ (k : OG.κ) (t : (C1.T6 k).tower.Terminal) (l : OG.κ), k ≠ l →
        Disjoint (range (cap7_gp k t).disc.disc.framing) (C1.T6 l).baseCarrier) ∧
      (∀ (k : OG.κ) (t : (C1.T6 k).tower.Terminal),
        Disjoint (range (cap7_gp k t).disc.disc.framing) OG.obstacleWExt) ∧
      (∀ (k : OG.κ) (t : (C1.T6 k).tower.Terminal),
        HasControlDiameter r (p1bEps1 ε) (range (cap7_gp k t).disc.disc.framing)) ∧
      (∀ (a b : Σ k : OG.κ, (C1.T6 k).tower.Terminal) (x y : ClosedD2),
        (a, x) ≠ (b, y) → (cap7_gp a.1 a.2).disc.disc.core x = (cap7_gp b.1 b.2).disc.disc.core y →
        ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
        manifoldTransverseSign4D P.orient
          (discCoreMap4D (cap7_gp a.1 a.2).disc.disc)
          (discCoreMap4D (cap7_gp b.1 b.2).disc.disc) x.1 y.1 ≠ 0 ∧
        IsManifoldTransverseAt 4
          (discCoreMap4D (cap7_gp a.1 a.2).disc.disc)
          (discCoreMap4D (cap7_gp b.1 b.2).disc.disc) x.1 y.1) ∧
      (∀ (a b : Σ k : OG.κ, (C1.T6 k).tower.Terminal),
        {p : ClosedD2 × ClosedD2 | (a, p.1) ≠ (b, p.2) ∧
          (cap7_gp a.1 a.2).disc.disc.core p.1 = (cap7_gp b.1 b.2).disc.disc.core p.2}.Finite) ∧
      (∀ (a b c : Σ k : OG.κ, (C1.T6 k).tower.Terminal) (x y z : ClosedD2),
        (a, x) ≠ (b, y) → (a, x) ≠ (c, z) → (b, y) ≠ (c, z) →
        (cap7_gp a.1 a.2).disc.disc.core x = (cap7_gp b.1 b.2).disc.disc.core y →
        (cap7_gp a.1 a.2).disc.disc.core x ≠ (cap7_gp c.1 c.2).disc.disc.core z) := by
  classical
  let α := Σ k : OG.κ, (C1.T6 k).tower.Terminal
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  have : Countable α := p1bStep3_terminals_countable C1
  obtain ⟨enum, henum_inj⟩ := exists_injective_nat α
  have hlf : LocallyFinite (fun a : α => range (C1.cap7 a.1 a.2).disc.disc.framing) :=
    p1bStep3_cap7_locallyFinite C1
  let D₀ (a : α) : CInfFramedDisc (C1.cap7 a.1 a.2).b := (C1.cap7 a.1 a.2).disc.disc
  let S_bdy (a : α) : Set M := (C1.T6 a.1).Φ '' ((C1.T6 a.1).tower.terminalBoundary a.2).support
  have hS_cpt (a : α) : IsCompact (S_bdy a) :=
    ((C1.T6 a.1).tower.terminalBoundary a.2).isCompact_image.image_of_continuousOn
      ((C1.T6 a.1).smooth.continuousOn.mono
        (((C1.T6 a.1).tower.outlet_subset a.2).trans (subset_union_left.trans (C1.T6 a.1).base_sub)))
  have hSelf_sign (a : α) (x y : ClosedD2) (hne : x ≠ y) (hEq : (D₀ a).core x = (D₀ a).core y) :
      manifoldTransverseSign4D P.orient (discCoreMap4D (D₀ a)) (discCoreMap4D (D₀ a)) x.1 y.1 ≠ 0 := by
    have htr := (C1.cap7 a.1 a.2).transverse x.1 x.2 y.1 y.2 (fun h => hne (Subtype.ext h))
      (by rwa [discCoreMap4D_eq_core, discCoreMap4D_eq_core])
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
      (by rwa [discCoreMap4D_eq_core, discCoreMap4D_eq_core])).mpr htr
  have hSelf_fin (a : α) : (fab2DP (D₀ a)).Finite :=
    (p1bStep3_collar_stability_self P.orient (D₀ a) (C1.cap7 a.1 a.2).disc.bij_fderiv
      (fun x y hne hEq => (C1.cap7 a.1 a.2).dp_open x.1 x.2 y.1 y.2 (fun h => hne (Subtype.ext h))
        (by rwa [discCoreMap4D_eq_core, discCoreMap4D_eq_core]))
      (hSelf_sign a)).1
  -- Step 1: Choose `R a ∈ (1/2, 1)` isolating all self-dp of `D₀ a` and outer core annulus from `D₀ b.core`.
  have hR_ex : ∀ a : α, ∃ Ra : ℝ, 1 / 2 < Ra ∧ Ra < 1 ∧
      (∀ x y : ClosedD2, x ≠ y → (D₀ a).core x = (D₀ a).core y → ‖x.1‖ < Ra ∧ ‖y.1‖ < Ra) ∧
      (∀ b : α, b ≠ a → Disjoint ((D₀ a).core '' {x : ClosedD2 | Ra ≤ ‖(x : Euc 2)‖}) (range (D₀ b).core)) := by
    intro a
    let N_a : Set α := {b : α | b ≠ a ∧ (range (D₀ b).framing ∩ range (D₀ a).framing).Nonempty}
    have hNa_fin : N_a.Finite :=
      (p1bStep3_locallyFinite_inter_compact hlf (isCompact_range (D₀ a).framing.continuous)).subset (fun _ hb => hb.2)
    let B_a : Set ClosedD2 :=
      (Prod.fst '' fab2DP (D₀ a)) ∪ (⋃ b ∈ N_a, (D₀ a).core ⁻¹' range (D₀ b).core)
    have hBa_cpt : IsCompact B_a :=
      ((hSelf_fin a).image Prod.fst).isClosed.union
        (hNa_fin.isClosed_biUnion fun b _ => (isCompact_range (D₀ b).core.continuous).isClosed.preimage (D₀ a).core.continuous) |>.isCompact
    have hBa_lt1 : ∀ x ∈ B_a, ‖x.1‖ < 1 := fun x hx => by
      rcases hx with ⟨p, hp, rfl⟩ | hxN
      · exact ((C1.cap7 a.1 a.2).dp_open p.1.1 p.1.2 p.2.1 p.2.2 (fun h => hp.1 (Subtype.ext h))
          (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hp.2)).1
      · rcases mem_iUnion₂.mp hxN with ⟨b, hbN, y, hyEq⟩
        by_contra hge
        have h1 : ‖x.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp x.2) (not_lt.mp hge)
        have hxSa : (D₀ a).core x ∈ S_bdy a := by dsimp only [S_bdy]; rw [← p1bStep3_cap7_bdyCore_eq C1 a.1 a.2]; exact ⟨x, h1, rfl⟩
        exact Set.disjoint_left.mp (p1bStep3_cap7_core_disj_other_bdy C1 hbN.1) ⟨y, hyEq⟩ hxSa
    have hr_ex : ∃ rm : ℝ, 1 / 2 ≤ rm ∧ rm < 1 ∧ ∀ x ∈ B_a, ‖x.1‖ ≤ rm := by
      by_cases hne : B_a.Nonempty
      · obtain ⟨xm, hxm, hmax⟩ := hBa_cpt.exists_isMaxOn hne continuous_subtype_val.norm.continuousOn
        exact ⟨max (1 / 2) ‖xm.1‖, le_max_left _ _, max_lt (by norm_num) (hBa_lt1 xm hxm),
          fun x hx => (hmax hx).trans (le_max_right _ _)⟩
      · exact ⟨1 / 2, le_rfl, by norm_num, fun x hx => False.elim (hne ⟨x, hx⟩)⟩
    obtain ⟨rm, hrm_ge, hrm_lt1, hrm_le⟩ := hr_ex
    refine ⟨(1 + rm) / 2, by linarith, by linarith, ?_, ?_⟩
    · intro x y hne hEq
      have hx : ‖x.1‖ ≤ rm := hrm_le x (Or.inl ⟨(x, y), ⟨hne, hEq⟩, rfl⟩)
      have hy : ‖y.1‖ ≤ rm := hrm_le y (Or.inl ⟨(y, x), ⟨hne.symm, hEq.symm⟩, rfl⟩)
      exact ⟨by linarith, by linarith⟩
    · intro b hba
      rw [Set.disjoint_left]; rintro _ ⟨x, hxR, rfl⟩ ⟨y, hyEq⟩
      have hbN : b ∈ N_a := ⟨hba, ⟨(D₀ a).core x, (D₀ b).range_core_subset ⟨y, hyEq⟩, (D₀ a).range_core_subset ⟨x, rfl⟩⟩⟩
      have hx_le : ‖x.1‖ ≤ rm := hrm_le x (Or.inr (mem_iUnion₂.mpr ⟨b, hbN, y, hyEq⟩))
      change (1 + rm) / 2 ≤ ‖x.1‖ at hxR; linarith
  choose R hR_gt hR_lt hR_self hR_core_disj using hR_ex
  -- Step 2: Two-stage normal thinning `0 < ρ a ≤ ρ₁ a ≤ 1`.
  have hρ₁_ex : ∀ a : α, ∃ ρ : ℝ, ∃ (h0 : 0 < ρ) (h1 : ρ ≤ 1),
      (∀ b : α, b ≠ a → Disjoint (range (p1bStep3_thinDisc (D₀ a) h0 h1).framing) (S_bdy b)) ∧
      (∀ b : α, b ≠ a → Disjoint (range (p1bStep3_thinDisc (D₀ a) h0 h1).framing)
        ((D₀ b).core '' {x : ClosedD2 | R b ≤ ‖(x : Euc 2)‖})) := by
    intro a
    let N_a : Set α := {b : α | b ≠ a ∧ (range (D₀ b).framing ∩ range (D₀ a).framing).Nonempty}
    have hNa_fin : N_a.Finite :=
      (p1bStep3_locallyFinite_inter_compact hlf (isCompact_range (D₀ a).framing.continuous)).subset (fun _ hb => hb.2)
    let Z_a : Set M := (⋃ b ∈ N_a, S_bdy b) ∪
      (⋃ b ∈ N_a, (D₀ b).core '' {x : ClosedD2 | R b ≤ ‖(x : Euc 2)‖})
    have hZa_cl : IsClosed Z_a :=
      (hNa_fin.isClosed_biUnion fun b _ => (hS_cpt b).isClosed).union
        (hNa_fin.isClosed_biUnion fun b _ =>
          ((isClosed_le continuous_const continuous_subtype_val.norm).isCompact.image (D₀ b).core.continuous).isClosed)
    have hcore_disj : ∀ x : ClosedD2, (D₀ a).extMap (euc2ProdToEuc4 (x.1, 0)) ∉ Z_a := fun x hxZ => by
      change (D₀ a).extMap (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) ∈ Z_a at hxZ
      rw [(D₀ a).extMap_eq] at hxZ
      rcases hxZ with h1 | h2
      · rcases mem_iUnion₂.mp h1 with ⟨b, hbN, hSb⟩
        exact Set.disjoint_left.mp (p1bStep3_cap7_core_disj_other_bdy C1 hbN.1.symm) ⟨x, rfl⟩ hSb
      · rcases mem_iUnion₂.mp h2 with ⟨b, hbN, hRb⟩
        exact Set.disjoint_left.mp (hR_core_disj b a hbN.1.symm) hRb ⟨x, rfl⟩
    obtain ⟨η, hη_pos, hη_spec⟩ := p1bStep3_compact_avoid_closed
      (F := fun zv : ClosedD2 × Euc 2 => (D₀ a).extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
      ((D₀ a).contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
      hZa_cl hcore_disj
    let ρ : ℝ := min 1 (η / 2)
    have hρ0 : 0 < ρ := lt_min one_pos (half_pos hη_pos)
    have hρ1 : ρ ≤ 1 := min_le_left _ _
    have hAvoid_Za : Disjoint (range (p1bStep3_thinDisc (D₀ a) hρ0 hρ1).framing) Z_a := by
      rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hZ
      have hv_lt : ‖ρ • p.2.1‖ < η := by
        rw [norm_smul, Real.norm_of_nonneg hρ0.le]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2, min_le_right (1 : ℝ) (η / 2), norm_nonneg p.2.1]
      have hEq : (p1bStep3_thinDisc (D₀ a) hρ0 hρ1).framing p = (D₀ a).extMap (euc2ProdToEuc4 (p.1.1, ρ • p.2.1)) := by
        rw [← (p1bStep3_thinDisc (D₀ a) hρ0 hρ1).extMap_eq p]
        change (D₀ a).extMap (scaleV4D ρ (handleToEuc4 p)) = _
        simp [scaleV4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hEq] at hZ; exact hη_spec p.1 (ρ • p.2.1) hv_lt hZ
    refine ⟨ρ, hρ0, hρ1, fun b hba => ?_, fun b hba => ?_⟩
    · rw [Set.disjoint_left]; intro y hy hySb
      have hbN : b ∈ N_a := by
        refine ⟨hba, ⟨y, ?_, p1bStep3_thinDisc_range_subset (D₀ a) hρ0 hρ1 hy⟩⟩
        dsimp only [S_bdy] at hySb
        rw [← p1bStep3_cap7_bdyCore_eq C1 b.1 b.2] at hySb
        rcases hySb with ⟨u, _, rfl⟩; exact (D₀ b).range_core_subset ⟨u, rfl⟩
      exact Set.disjoint_left.mp hAvoid_Za hy (Or.inl (mem_iUnion₂.mpr ⟨b, hbN, hySb⟩))
    · rw [Set.disjoint_left]; intro y hy hyRb
      have hbN : b ∈ N_a := by
        refine ⟨hba, ⟨y, ?_, p1bStep3_thinDisc_range_subset (D₀ a) hρ0 hρ1 hy⟩⟩
        rcases hyRb with ⟨u, _, rfl⟩; exact (D₀ b).range_core_subset ⟨u, rfl⟩
      exact Set.disjoint_left.mp hAvoid_Za hy (Or.inr (mem_iUnion₂.mpr ⟨b, hbN, hyRb⟩))
  choose ρ₁ hρ₁0 hρ₁1 hρ₁_bdy hρ₁_outer using hρ₁_ex
  have hρ_ex : ∀ a : α, ∃ ρ : ℝ, ∃ (h0 : 0 < ρ) (hle : ρ ≤ ρ₁ a),
      ∀ b : α, b ≠ a → Disjoint (range (p1bStep3_thinBoundary (C1.cap7 a.1 a.2).b h0 (hle.trans (hρ₁1 a))).map)
        (range (p1bStep3_thinDisc (D₀ b) (hρ₁0 b) (hρ₁1 b)).framing) := by
    intro a
    let N_a : Set α := {b : α | b ≠ a ∧ (range (D₀ b).framing ∩ range (D₀ a).framing).Nonempty}
    have hNa_fin : N_a.Finite :=
      (p1bStep3_locallyFinite_inter_compact hlf (isCompact_range (D₀ a).framing.continuous)).subset (fun _ hb => hb.2)
    let W_a : Set M := ⋃ b ∈ N_a, range (p1bStep3_thinDisc (D₀ b) (hρ₁0 b) (hρ₁1 b)).framing
    have hWa_cl : IsClosed W_a :=
      hNa_fin.isClosed_biUnion fun b _ => (isCompact_range (p1bStep3_thinDisc (D₀ b) (hρ₁0 b) (hρ₁1 b)).framing.continuous).isClosed
    have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
    have hdisj0 : ∀ u : BoundaryS1, (D₀ a).extMap (euc2ProdToEuc4 (u.1, 0)) ∉ W_a := fun u huW => by
      have hu_eq : (D₀ a).extMap (euc2ProdToEuc4 (u.1, 0)) = (D₀ a).core (boundaryS1ToD2 u) :=
        (D₀ a).extMap_eq (boundaryS1ToD2 u, ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [hu_eq] at huW
      have huSa : (D₀ a).core (boundaryS1ToD2 u) ∈ S_bdy a := by
        dsimp only [S_bdy]; rw [← p1bStep3_cap7_bdyCore_eq C1 a.1 a.2]
        exact ⟨boundaryS1ToD2 u, mem_sphere_zero_iff_norm.mp u.2, rfl⟩
      rcases mem_iUnion₂.mp huW with ⟨b, hbN, hmem⟩
      exact Set.disjoint_left.mp (hρ₁_bdy b a hbN.1.symm) hmem huSa
    obtain ⟨η, hη_pos, hη_spec⟩ := p1bStep3_compact_avoid_closed
      (F := fun zv : BoundaryS1 × Euc 2 => (D₀ a).extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
      ((D₀ a).contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
      hWa_cl hdisj0
    let ρ : ℝ := min (ρ₁ a) (η / 2)
    have hρ0 : 0 < ρ := lt_min (hρ₁0 a) (half_pos hη_pos)
    have hρ_le : ρ ≤ ρ₁ a := min_le_left _ _
    refine ⟨ρ, hρ0, hρ_le, fun b hba => ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hmem
    have hbN : b ∈ N_a := ⟨hba, ⟨_, p1bStep3_thinDisc_range_subset (D₀ b) (hρ₁0 b) (hρ₁1 b) hmem,
      by change (C1.cap7 a.1 a.2).b.map _ ∈ _; rw [← (D₀ a).agrees_boundary]; exact mem_range_self _⟩⟩
    have hEq : (p1bStep3_thinBoundary (C1.cap7 a.1 a.2).b hρ0 (hρ_le.trans (hρ₁1 a))).map p =
        (D₀ a).extMap (euc2ProdToEuc4 (p.1.1.1, ρ • p.1.2.1)) := by
      change (C1.cap7 a.1 a.2).b.map _ = _
      rw [← (D₀ a).agrees_boundary, ← (D₀ a).extMap_eq]; rfl
    rw [hEq] at hmem
    have hv_lt : ‖ρ • p.1.2.1‖ < η := by
      rw [norm_smul, Real.norm_of_nonneg hρ0.le]
      nlinarith [mem_closedBall_zero_iff.mp p.1.2.2, min_le_right (ρ₁ a) (η / 2), norm_nonneg p.1.2.1]
    exact hη_spec ⟨p.1.1.1, p.2⟩ (ρ • p.1.2.1) hv_lt (mem_iUnion₂.mpr ⟨b, hbN, hmem⟩)
  choose ρ hρ0 hρ_le_ρ₁ hρ_bdy_disj using hρ_ex
  have hρ1 (a : α) : ρ a ≤ 1 := (hρ_le_ρ₁ a).trans (hρ₁1 a)
  have hThin_sub_ρ₁ (a : α) : range (p1bStep3_thinDisc (D₀ a) (hρ0 a) (hρ1 a)).framing ⊆
      range (p1bStep3_thinDisc (D₀ a) (hρ₁0 a) (hρ₁1 a)).framing := by
    rintro _ ⟨p, rfl⟩
    let v' : ClosedD2 := ⟨(ρ a / ρ₁ a) • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg (hρ0 a).le (hρ₁0 a).le)]
      have hdiv : ρ a / ρ₁ a ≤ 1 := (div_le_one (hρ₁0 a)).mpr (hρ_le_ρ₁ a)
      nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]⟩
    refine ⟨(p.1, v'), ?_⟩
    change (D₀ a).framing (p.1, ⟨ρ₁ a • ((ρ a / ρ₁ a) • p.2.1), _⟩) = (D₀ a).framing (p.1, ⟨ρ a • p.2.1, _⟩)
    congr 2; exact Subtype.ext (by dsimp only; rw [smul_smul, mul_div_cancel₀ _ (hρ₁0 a).ne'])
  have hPairCentral : ∀ {a b : α}, a ≠ b → ∀ (Da : CInfFramedDisc (C1.cap7 a.1 a.2).b)
      (Db : CInfFramedDisc (C1.cap7 b.1 b.2).b),
      range (p1bStep3_thinDisc Da (hρ0 a) (hρ1 a)).framing ⊆
        range (p1bStep3_thinDisc (D₀ a) (hρ0 a) (hρ1 a)).framing →
      range (p1bStep3_thinDisc Db (hρ0 b) (hρ1 b)).framing ⊆
        range (p1bStep3_thinDisc (D₀ b) (hρ0 b) (hρ1 b)).framing →
      (∀ u v, R a ≤ ‖u‖ → Da.extMap (euc2ProdToEuc4 (u, v)) = (D₀ a).extMap (euc2ProdToEuc4 (u, v))) →
      (∀ u v, R b ≤ ‖u‖ → Db.extMap (euc2ProdToEuc4 (u, v)) = (D₀ b).extMap (euc2ProdToEuc4 (u, v))) →
      ∀ x y : ClosedD2, Da.core x = Db.core y → ‖x.1‖ < R a ∧ ‖y.1‖ < R b := by
    intro a b hab Da Db hthinA hthinB hextA hextB x y hEq
    constructor
    · by_contra hge; push Not at hge
      have hx0 : Da.core x = (D₀ a).core x := by
        change Da.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) =
          (D₀ a).framing (x, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [← Da.extMap_eq, ← (D₀ a).extMap_eq]; exact hextA x.1 0 hge
      have hy_mem : Db.core y ∈ range (p1bStep3_thinDisc (D₀ b) (hρ₁0 b) (hρ₁1 b)).framing := by
        rw [← p1bStep3_thinDisc_core_eq Db (hρ0 b) (hρ1 b)]
        exact hThin_sub_ρ₁ b (hthinB ((p1bStep3_thinDisc Db (hρ0 b) (hρ1 b)).range_core_subset ⟨y, rfl⟩))
      exact Set.disjoint_left.mp (hρ₁_outer b a hab) hy_mem ⟨x, hge, hx0.symm.trans hEq⟩
    · by_contra hge; push Not at hge
      have hy0 : Db.core y = (D₀ b).core y := by
        change Db.framing (y, ⟨0, mem_closedBall_self zero_le_one⟩) =
          (D₀ b).framing (y, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [← Db.extMap_eq, ← (D₀ b).extMap_eq]; exact hextB y.1 0 hge
      have hx_mem : Da.core x ∈ range (p1bStep3_thinDisc (D₀ a) (hρ₁0 a) (hρ₁1 a)).framing := by
        rw [← p1bStep3_thinDisc_core_eq Da (hρ0 a) (hρ1 a)]
        exact hThin_sub_ρ₁ a (hthinA ((p1bStep3_thinDisc Da (hρ0 a) (hρ1 a)).range_core_subset ⟨x, rfl⟩))
      exact Set.disjoint_left.mp (hρ₁_outer a b hab.symm) hx_mem ⟨y, hge, hy0.symm.trans hEq.symm⟩
  -- Step 3: Deterministic `Nat.rec` step preserving all earlier `enum a < n`.
  let st₀ : Cap7GPState C1 R ρ hρ0 hρ1 enum 0 := {
    disc := D₀, sub := fun _ => Subset.rfl, thin_sub := fun _ => Subset.rfl, openB_sub := fun _ => Subset.rfl,
    ext_eq := fun _ _ _ _ => rfl, bij := fun a => (C1.cap7 a.1 a.2).disc.bij_fderiv,
    self_central := hR_self, self_tr := hSelf_sign,
    balanced := fun a => (C1.cap7 a.1 a.2).balanced,
    self_no3 := fun a x₁ x₂ x₃ h12 h13 h23 hEq12 hEq13 => by
      rcases (C1.cap7 a.1 a.2).no_triple x₁.1 x₁.2 x₂.1 x₂.2 x₃.1 x₃.2
        (by rwa [discCoreMap4D_eq_core, discCoreMap4D_eq_core])
        (by rwa [discCoreMap4D_eq_core, discCoreMap4D_eq_core]) with h | h | h
      · exact h12 (Subtype.ext h)
      · exact h13 (Subtype.ext h)
      · exact h23 (Subtype.ext h),
    pair_tr := fun _ _ ha => absurd ha (Nat.not_lt_zero _),
    no_triple := fun _ _ _ _ _ _ ha => absurd ha (Nat.not_lt_zero _),
    init_ge := fun _ _ => rfl }
  have hStepEx : ∀ (n : ℕ) (st : Cap7GPState C1 R ρ hρ0 hρ1 enum n),
      ∃ st' : Cap7GPState C1 R ρ hρ0 hρ1 enum (n + 1), ∀ a, enum a < n → st'.disc a = st.disc a := by
    intro n st
    by_cases hex : ∃ a : α, enum a = n
    · obtain ⟨a₀, ha₀⟩ := hex
      have hDa₀_init : st.disc a₀ = D₀ a₀ := st.init_ge a₀ (le_of_eq ha₀.symm)
      let NE : Set α := {b : α | enum b < n ∧ (range (D₀ b).framing ∩ range (D₀ a₀).framing).Nonempty}
      have hNE_fin : NE.Finite :=
        (p1bStep3_locallyFinite_inter_compact hlf (isCompact_range (D₀ a₀).framing.continuous)).subset (fun _ hb => hb.2)
      have : Fintype NE := hNE_fin.fintype
      let mE : ℕ := Fintype.card NE
      let eE : Fin mE ≃ NE := (Fintype.equivFin NE).symm
      have hNE_ne (j : Fin mE) : (eE j).1 ≠ a₀ := fun h => ne_of_lt (eE j).2.1 (by rw [h, ha₀])
      let E_orig (j : Fin mE) : CInfFramedDisc (C1.cap7 (eE j).1.1 (eE j).1.2).b := st.disc (eE j).1
      let E_thin (j : Fin mE) := p1bStep3_thinDisc (E_orig j) (hρ0 (eE j).1) (hρ1 (eE j).1)
      let D_a₀_thin := p1bStep3_thinDisc (D₀ a₀) (hρ0 a₀) (hρ1 a₀)
      have hE_self_fin (j : Fin mE) : (fab2DP (E_orig j)).Finite :=
        (p1bStep3_collar_stability_self P.orient (E_orig j) (st.bij (eE j).1)
          (fun x y hne hEq => ⟨(st.self_central _ x y hne hEq).1.trans (hR_lt _),
            (st.self_central _ x y hne hEq).2.trans (hR_lt _)⟩)
          (st.self_tr (eE j).1)).1
      have hE_pair_fin (j₁ j₂ : Fin mE) (hne : j₁ ≠ j₂) :
          {p : ClosedD2 × ClosedD2 | (E_orig j₁).core p.1 = (E_orig j₂).core p.2}.Finite := by
        have hab : (eE j₁).1 ≠ (eE j₂).1 := fun h => hne (eE.injective (Subtype.ext h))
        exact (p1bStep3_collar_stability_disc P.orient (E_orig j₁) (st.bij (eE j₁).1) (E_orig j₂)
          (fun x y hEq =>
            have h := hPairCentral hab _ _ (st.thin_sub _) (st.thin_sub _) (st.ext_eq _) (st.ext_eq _) x y hEq
            ⟨h.1.trans (hR_lt _), h.2.trans (hR_lt _)⟩)
          (st.pair_tr _ _ (eE j₁).2.1 (eE j₂).2.1 hab)).1
      let Z_avoid : Set M :=
        (⋃ j : Fin mE, (fun p : ClosedD2 × ClosedD2 => (E_orig j).core p.1) '' fab2DP (E_orig j)) ∪
        (⋃ (j₁ : Fin mE) (j₂ : Fin mE) (_ : j₁ ≠ j₂),
          (fun p : ClosedD2 × ClosedD2 => (E_orig j₁).core p.1) ''
            {p : ClosedD2 × ClosedD2 | (E_orig j₁).core p.1 = (E_orig j₂).core p.2})
      have hZ_fin : Z_avoid.Finite :=
        (Set.finite_iUnion fun j => (hE_self_fin j).image _).union
          (Set.finite_iUnion fun j₁ => Set.finite_iUnion fun j₂ => Set.finite_iUnion fun hne =>
            (hE_pair_fin j₁ j₂ hne).image _)
      have hZ_central : ∀ x : ClosedD2, D_a₀_thin.core x ∈ Z_avoid → ‖x.1‖ < R a₀ := fun x hxZ => by
        rw [p1bStep3_thinDisc_core_eq] at hxZ
        rcases hxZ with h1 | h2
        · rcases mem_iUnion.mp h1 with ⟨j, p, _, hpEq⟩
          exact (hPairCentral (hNE_ne j).symm (D₀ a₀) (E_orig j) Subset.rfl (st.thin_sub _)
            (fun _ _ _ => rfl) (st.ext_eq _) x p.1 hpEq.symm).1
        · rcases mem_iUnion.mp h2 with ⟨j₁, h2⟩
          rcases mem_iUnion.mp h2 with ⟨j₂, h2⟩
          rcases mem_iUnion.mp h2 with ⟨_, p, _, hpEq⟩
          exact (hPairCentral (hNE_ne j₁).symm (D₀ a₀) (E_orig j₁) Subset.rfl (st.thin_sub _)
            (fun _ _ _ => rfl) (st.ext_eq _) x p.1 hpEq.symm).1
      -- Step 3a: Apply `swarmW09B_disc_make_transverse_to_discs_and_avoid_collar` on `D_a₀_thin`.
      obtain ⟨r₀, hr₀_pos, hr₀_lt, φ, hφ_cd, hφ_supp, hφ_bd, _,
          hD_tsh_selfC, hD_tsh_EC, _, hD_tsh_Z, ⟨e1_self, he1_self⟩, _, hD_tsh_E_tr⟩ :=
        swarmW09B_disc_make_transverse_to_discs_and_avoid_collar P.orient
          (K_S := (∅ : Set M)) (mS := 0) Fin.elim0 E_thin hZ_fin D_a₀_thin
          (by linarith [hR_gt a₀]) (hR_lt a₀).le (fun l => l.elim0)
          (p1bStep3_thinDisc_bij_fderiv (D₀ a₀) (hρ0 a₀) (hρ1 a₀) (C1.cap7 a₀.1 a₀.2).disc.bij_fderiv)
          (fun x y hne hEq => hR_self a₀ x y hne (by rwa [p1bStep3_thinDisc_core_eq] at hEq))
          (fun j x y hEq => by
            rw [p1bStep3_thinDisc_core_eq, p1bStep3_thinDisc_core_eq] at hEq
            have h := hPairCentral (hNE_ne j).symm (D₀ a₀) (E_orig j) Subset.rfl (st.thin_sub _)
              (fun _ _ _ => rfl) (st.ext_eq _) x y hEq
            exact ⟨h.1, h.2.trans (hR_lt _)⟩)
          (fun j => (hρ_bdy_disj (eE j).1 a₀ (hNE_ne j).symm).symm.mono_left (hThin_sub_ρ₁ a₀))
          hZ_central isClosed_empty (fun _ _ h => h)
          (fun x y hne hEq => by
            rw [p1bStep3_thinDisc_discCoreMap4D_eq]
            exact hSelf_sign a₀ x y hne (by rwa [p1bStep3_thinDisc_core_eq] at hEq))
          (fun l => l.elim0) zero_lt_one
      -- Lift `D_tsh` back onto the ORIGINAL unthinned `D₀ a₀` via exact commutation!
      let φ' : Euc 2 → Euc 2 := fun u => ρ a₀ • φ u
      have hφ'_cd : ContDiff ℝ ∞ φ' := hφ_cd.const_smul (ρ a₀)
      have hφ'_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ' u = 0 := fun u hu => by simp [φ', hφ_supp u hu]
      have hφ'_bd : ∀ u : Euc 2, ‖φ' u‖ ≤ 1 / 4 := fun u => by
        dsimp only [φ']; rw [norm_smul, Real.norm_of_nonneg (hρ0 a₀).le]
        nlinarith [hφ_bd u, hρ1 a₀, norm_nonneg (φ u)]
      let D₁ : CInfFramedDisc (C1.cap7 a₀.1 a₀.2).b :=
        collarShearDisc (D₀ a₀) hr₀_pos hr₀_lt (hR_lt a₀).le φ' hφ'_cd hφ'_supp hφ'_bd
          (C1.cap7 a₀.1 a₀.2).disc.bij_fderiv
      let D_tsh := collarShearDisc D_a₀_thin hr₀_pos hr₀_lt (hR_lt a₀).le φ hφ_cd hφ_supp hφ_bd
        (p1bStep3_thinDisc_bij_fderiv (D₀ a₀) (hρ0 a₀) (hρ1 a₀) (C1.cap7 a₀.1 a₀.2).disc.bij_fderiv)
      obtain ⟨_, hD₁_thin_fr, hD₁_core_eq, hD₁_map_eq⟩ :=
        p1bStep3_thinDisc_collarShear_eq (D₀ a₀) (hρ0 a₀) (hρ1 a₀) (C1.cap7 a₀.1 a₀.2).disc.bij_fderiv
          hr₀_pos hr₀_lt (hR_lt a₀).le φ hφ_cd hφ_supp hφ_bd
      have hD₁_sub : range D₁.framing ⊆ range (D₀ a₀).framing :=
        collarShearDisc_range_subset (D₀ a₀) hr₀_pos hr₀_lt (hR_lt a₀).le φ' hφ'_cd hφ'_supp hφ'_bd _
      have hD₁_thin_sub : range (p1bStep3_thinDisc D₁ (hρ0 a₀) (hρ1 a₀)).framing ⊆ range D_a₀_thin.framing := by
        rw [hD₁_thin_fr]
        exact collarShearDisc_range_subset D_a₀_thin hr₀_pos hr₀_lt (hR_lt a₀).le φ hφ_cd hφ_supp hφ_bd _
      have hD₁_openB : D₁.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
          (D₀ a₀).framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} :=
        collarShearDisc_openBase_subset (D₀ a₀) hr₀_pos hr₀_lt (hR_lt a₀).le φ' hφ'_cd hφ'_supp hφ'_bd _
      have hD₁_ext : ∀ u v : Euc 2, R a₀ ≤ ‖u‖ →
          D₁.extMap (euc2ProdToEuc4 (u, v)) = (D₀ a₀).extMap (euc2ProdToEuc4 (u, v)) := fun _ _ hu =>
        collarShearDisc_extMap_eq_of_norm_ge (D₀ a₀) hr₀_pos hr₀_lt (hR_lt a₀).le φ' hφ'_cd hφ'_supp hφ'_bd _ hu
      have hD₁_bij := collarShearDisc_bijective_fderiv (D₀ a₀) hr₀_pos hr₀_lt (hR_lt a₀).le φ' hφ'_cd hφ'_supp hφ'_bd
        (C1.cap7 a₀.1 a₀.2).disc.bij_fderiv
      have hD₁_selfC : ∀ x y : ClosedD2, x ≠ y → D₁.core x = D₁.core y → ‖x.1‖ < R a₀ ∧ ‖y.1‖ < R a₀ :=
        fun x y hne hEq => hD_tsh_selfC x y hne (by rwa [← hD₁_core_eq])
      have hD₁_EC : ∀ (j : Fin mE) (x y : ClosedD2), D₁.core x = (E_orig j).core y → ‖x.1‖ < R a₀ ∧ ‖y.1‖ < 1 :=
        fun j x y hEq => hD_tsh_EC j x y (by rw [← hD₁_core_eq, p1bStep3_thinDisc_core_eq]; exact hEq)
      have hD₁_avoid_bdyE : ∀ (j : Fin mE) (p : StandardHandle) (y : BoundaryS1),
          (p1bStep3_thinDisc D₁ (hρ0 a₀) (hρ1 a₀)).framing p ≠ (E_orig j).core (boundaryS1ToD2 y) := by
        intro j p y hEq
        have hy_orig : (E_orig j).core (boundaryS1ToD2 y) = (D₀ (eE j).1).core (boundaryS1ToD2 y) := by
          change (E_orig j).framing (boundaryS1ToD2 y, ⟨0, mem_closedBall_self zero_le_one⟩) =
            (D₀ (eE j).1).framing (boundaryS1ToD2 y, ⟨0, mem_closedBall_self zero_le_one⟩)
          rw [← (E_orig j).extMap_eq, ← (D₀ (eE j).1).extMap_eq]
          exact st.ext_eq (eE j).1 y.1 0 (by rw [mem_sphere_zero_iff_norm.mp y.2]; exact (hR_lt _).le)
        have hy_Sb : (E_orig j).core (boundaryS1ToD2 y) ∈ S_bdy (eE j).1 := by
          dsimp only [S_bdy]; rw [hy_orig, ← p1bStep3_cap7_bdyCore_eq C1 (eE j).1.1 (eE j).1.2]
          exact ⟨boundaryS1ToD2 y, mem_sphere_zero_iff_norm.mp y.2, rfl⟩
        exact Set.disjoint_left.mp (hρ₁_bdy a₀ (eE j).1 (hNE_ne j))
          (hThin_sub_ρ₁ a₀ (hD₁_thin_sub ⟨p, rfl⟩)) (hEq ▸ hy_Sb)
      have hD₁_Z : Disjoint (range D₁.core) Z_avoid := by rw [hD₁_core_eq]; exact hD_tsh_Z
      let e1_self' : fab2DP (D₀ a₀) ≃ fab2DP D₁ :=
        (Equiv.subtypeEquivRight fun p => by
          change (p.1 ≠ p.2 ∧ (D₀ a₀).core p.1 = (D₀ a₀).core p.2) ↔
            (p.1 ≠ p.2 ∧ D_a₀_thin.core p.1 = D_a₀_thin.core p.2)
          dsimp only [D_a₀_thin]; rw [p1bStep3_thinDisc_core_eq]).trans
        (e1_self.trans (Equiv.subtypeEquivRight fun p => by
          change (p.1 ≠ p.2 ∧ D_tsh.core p.1 = D_tsh.core p.2) ↔ (p.1 ≠ p.2 ∧ D₁.core p.1 = D₁.core p.2)
          rw [hD₁_core_eq]))
      have he1_self' : ∀ p : fab2DP (D₀ a₀),
          manifoldTransverseSign4D P.orient (discCoreMap4D D₁) (discCoreMap4D D₁) (e1_self' p).1.1.1 (e1_self' p).1.2.1 =
          manifoldTransverseSign4D P.orient (discCoreMap4D (D₀ a₀)) (discCoreMap4D (D₀ a₀)) p.1.1.1 p.1.2.1 := fun p => by
        dsimp only [e1_self', Equiv.trans_apply, Equiv.subtypeEquivRight_apply]
        rw [hD₁_map_eq, ← p1bStep3_thinDisc_discCoreMap4D_eq (D₀ a₀) (hρ0 a₀) (hρ1 a₀)]
        exact he1_self ⟨p.1, p.2.1, by dsimp only [D_a₀_thin]; rw [p1bStep3_thinDisc_core_eq]; exact p.2.2⟩
      have hD₁_self_tr : ∀ x y : ClosedD2, x ≠ y → D₁.core x = D₁.core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D D₁) (discCoreMap4D D₁) x.1 y.1 ≠ 0 := fun x y hne hEq => by
        let q : fab2DP D₁ := ⟨(x, y), hne, hEq⟩
        have h := he1_self' (e1_self'.symm q)
        have hq : e1_self' (e1_self'.symm q) = q := e1_self'.apply_symm_apply q
        rw [hq] at h; rw [h]
        exact hSelf_sign a₀ _ _ (e1_self'.symm q).2.1 (e1_self'.symm q).2.2
      have hD₁_E_tr : ∀ (j : Fin mE) (x y : ClosedD2), D₁.core x = (E_orig j).core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D D₁) (discCoreMap4D (E_orig j)) x.1 y.1 ≠ 0 := fun j x y hEq => by
        rw [hD₁_map_eq, ← p1bStep3_thinDisc_discCoreMap4D_eq (E_orig j) (hρ0 (eE j).1) (hρ1 (eE j).1)]
        exact hD_tsh_E_tr j x y (by rw [← hD₁_core_eq, p1bStep3_thinDisc_core_eq]; exact hEq)
      -- Step 3b: Eliminate all bad self-double-points `(D₁, D₁, D₁)` and `(D₁, D₁, E_orig j)`!
      obtain ⟨D₂, hD₂_sub, hD₂_thin_sub, _, hD₂_openB, hD₂_ext, hD₂_bij, hD₂_selfC, _, hD₂_Z,
          ⟨e2_self, he2_self⟩, hD₂_E_eq, hD₂_no3, hD₂_noE⟩ :=
        p1bStep3_eliminate_bad_self_dp_extMap P.orient E_orig hZ_fin D₁
          (by linarith [hR_gt a₀]) (hR_lt a₀).le (hρ0 a₀) (hρ1 a₀)
          hD₁_bij hD₁_selfC hD₁_EC hD₁_avoid_bdyE hD₁_Z hD₁_self_tr hD₁_E_tr
      have hD₂_self_tr : ∀ x y : ClosedD2, x ≠ y → D₂.core x = D₂.core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D D₂) (discCoreMap4D D₂) x.1 y.1 ≠ 0 := fun x y hne hEq => by
        let q : fab2DP D₂ := ⟨(x, y), hne, hEq⟩
        have h := he2_self (e2_self.symm q)
        have hq : e2_self (e2_self.symm q) = q := e2_self.apply_symm_apply q
        rw [hq] at h; rw [h]
        exact hD₁_self_tr _ _ (e2_self.symm q).2.1 (e2_self.symm q).2.2
      have hD₂_self_fin : (fab2DP D₂).Finite :=
        (p1bStep3_collar_stability_self P.orient D₂ hD₂_bij
          (fun x y hne hEq => ⟨(hD₂_selfC x y hne hEq).1.trans (hR_lt a₀), (hD₂_selfC x y hne hEq).2.trans (hR_lt a₀)⟩)
          hD₂_self_tr).1
      have hD₂_bal : discSelfInterSignSum P.orient D₂ = 0 := by
        have hbal := fab2_selfInterSignSum_eq_of_engine_equiv P.orient (hSelf_fin a₀) hD₂_self_fin
          (e1_self'.trans e2_self) (fun p => (he2_self (e1_self' p)).trans (he1_self' p))
        rw [← hbal]; exact (C1.cap7 a₀.1 a₀.2).balanced
      have hD₂_E_tr : ∀ (j : Fin mE) (x y : ClosedD2), D₂.core x = (E_orig j).core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D D₂) (discCoreMap4D (E_orig j)) x.1 y.1 ≠ 0 := fun j x y hEq => by
        obtain ⟨e2, he2⟩ := hD₂_E_eq j
        let q : {p : ClosedD2 × ClosedD2 | D₂.core p.1 = (E_orig j).core p.2} := ⟨(x, y), hEq⟩
        have h := he2 (e2.symm q)
        have hq : e2 (e2.symm q) = q := e2.apply_symm_apply q
        rw [hq] at h; rw [h]
        exact hD₁_E_tr j _ _ (e2.symm q).2
      -- Assemble updated state `st'` at `n + 1`:
      let disc' : ∀ a : α, CInfFramedDisc (C1.cap7 a.1 a.2).b :=
        fun a => if h : a = a₀ then h.symm ▸ D₂ else st.disc a
      have hda₀ : disc' a₀ = D₂ := by simp only [disc', ↓reduceDIte]
      have hdne (a : α) (hne : a ≠ a₀) : disc' a = st.disc a := by simp only [disc', hne, ↓reduceDIte]
      have hD₂_sub₀ : range D₂.framing ⊆ range (D₀ a₀).framing := hD₂_sub.trans hD₁_sub
      have hD₂_thin₀ : range (p1bStep3_thinDisc D₂ (hρ0 a₀) (hρ1 a₀)).framing ⊆ range D_a₀_thin.framing :=
        hD₂_thin_sub.trans hD₁_thin_sub
      have hD₂_openB₀ : D₂.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
          (D₀ a₀).framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := hD₂_openB.trans hD₁_openB
      have hD₂_ext₀ : ∀ u v : Euc 2, R a₀ ≤ ‖u‖ →
          D₂.extMap (euc2ProdToEuc4 (u, v)) = (D₀ a₀).extMap (euc2ProdToEuc4 (u, v)) :=
        fun u v hu => (hD₂_ext u v hu).trans (hD₁_ext u v hu)
      have hHit_in_NE : ∀ b : α, enum b < n → ∀ x y : ClosedD2, D₂.core x = (st.disc b).core y → b ∈ NE := by
        intro b hb x y hEq
        exact ⟨hb, ⟨D₂.core x, st.sub b ((st.disc b).range_core_subset ⟨y, hEq.symm⟩),
          hD₂_sub₀ (D₂.range_core_subset ⟨x, rfl⟩)⟩⟩
      refine ⟨{
        disc := disc',
        sub := fun a => by
          by_cases h : a = a₀
          · subst a; rw [hda₀]; exact hD₂_sub₀
          · rw [hdne a h]; exact st.sub a,
        thin_sub := fun a => by
          by_cases h : a = a₀
          · subst a; rw [hda₀]; exact hD₂_thin₀
          · rw [hdne a h]; exact st.thin_sub a,
        openB_sub := fun a => by
          by_cases h : a = a₀
          · subst a; rw [hda₀]; exact hD₂_openB₀
          · rw [hdne a h]; exact st.openB_sub a,
        ext_eq := fun a => by
          by_cases h : a = a₀
          · subst a; rw [hda₀]; exact hD₂_ext₀
          · rw [hdne a h]; exact st.ext_eq a,
        bij := fun a => by
          by_cases h : a = a₀
          · subst a; rw [hda₀]; exact hD₂_bij
          · rw [hdne a h]; exact st.bij a,
        self_central := fun a => by
          by_cases h : a = a₀
          · subst a; rw [hda₀]; exact hD₂_selfC
          · rw [hdne a h]; exact st.self_central a,
        self_tr := fun a => by
          by_cases h : a = a₀
          · subst a; rw [hda₀]; exact hD₂_self_tr
          · rw [hdne a h]; exact st.self_tr a,
        balanced := fun a => by
          by_cases h : a = a₀
          · subst a; rw [hda₀]; exact hD₂_bal
          · rw [hdne a h]; exact st.balanced a,
        self_no3 := fun a => by
          by_cases h : a = a₀
          · subst a; rw [hda₀]; exact hD₂_no3
          · rw [hdne a h]; exact st.self_no3 a,
        pair_tr := fun a b ha hb hab x y hEq => by
          by_cases ha' : a = a₀
          · subst a
            have hb_lt : enum b < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hb) (fun h => hab.symm (henum_inj (h.trans ha₀.symm)))
            rw [hda₀, hdne b hab.symm] at hEq ⊢
            let j : Fin mE := eE.symm ⟨b, hHit_in_NE b hb_lt x y hEq⟩
            have hj : (eE j).1 = b := by simp [j]
            have hEq' : D₂.core x = (E_orig j).core y := by dsimp [E_orig]; rwa [hj]
            have htr := hD₂_E_tr j x y hEq'
            dsimp [E_orig] at htr; rwa [hj] at htr
          · by_cases hb' : b = a₀
            · subst b
              have ha_lt : enum a < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ha) (fun h => ha' (henum_inj (h.trans ha₀.symm)))
              rw [hdne a ha', hda₀] at hEq ⊢
              let j : Fin mE := eE.symm ⟨a, hHit_in_NE a ha_lt y x hEq.symm⟩
              have hj : (eE j).1 = a := by simp [j]
              have hEq' : D₂.core y = (E_orig j).core x := by dsimp [E_orig]; rw [hj]; exact hEq.symm
              have htr := hD₂_E_tr j y x hEq'
              dsimp [E_orig] at htr; rw [hj] at htr
              rw [manifoldTransverseSign4D_symm P.orient (discCoreMap4D D₂) (discCoreMap4D (st.disc a)) y.1 x.1
                (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq.symm)]
              exact htr
            · have ha_lt : enum a < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ha) (fun h => ha' (henum_inj (h.trans ha₀.symm)))
              have hb_lt : enum b < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hb) (fun h => hb' (henum_inj (h.trans ha₀.symm)))
              rw [hdne a ha', hdne b hb'] at hEq ⊢
              exact st.pair_tr a b ha_lt hb_lt hab x y hEq,
        no_triple := fun a b c x y z ha hb hc h12 h13 h23 hEq12 hEq13 => by
          have hlt_of_ne : ∀ d, enum d < n + 1 → d ≠ a₀ → enum d < n := fun d hd hne =>
            Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hd) (fun h => hne (henum_inj (h.trans ha₀.symm)))
          have hNo2_1 : ∀ (x₁ x₂ : ClosedD2) (d : α) (w : ClosedD2), x₁ ≠ x₂ → d ≠ a₀ → enum d < n →
              D₂.core x₁ = D₂.core x₂ → D₂.core x₁ ≠ (st.disc d).core w := fun x₁ x₂ d w hx _ hd hE12 hEd => by
            let j : Fin mE := eE.symm ⟨d, hHit_in_NE d hd x₁ w hEd⟩
            have hj : (eE j).1 = d := by simp [j]
            have hEd' : D₂.core x₁ = (E_orig j).core w := by dsimp [E_orig]; rwa [hj]
            exact hD₂_noE j x₁ x₂ w hx hE12 hEd'
          have hNo1_2 : ∀ (x₁ : ClosedD2) (d₁ d₂ : α) (w₁ w₂ : ClosedD2),
              d₁ ≠ a₀ → d₂ ≠ a₀ → enum d₁ < n → enum d₂ < n → (d₁, w₁) ≠ (d₂, w₂) →
              D₂.core x₁ = (st.disc d₁).core w₁ → D₂.core x₁ ≠ (st.disc d₂).core w₂ := by
            intro x₁ d₁ d₂ w₁ w₂ _ _ hd1 hd2 hne12 hE1 hE2
            let j₁ : Fin mE := eE.symm ⟨d₁, hHit_in_NE d₁ hd1 x₁ w₁ hE1⟩
            let j₂ : Fin mE := eE.symm ⟨d₂, hHit_in_NE d₂ hd2 x₁ w₂ hE2⟩
            have hj₁ : (eE j₁).1 = d₁ := by simp [j₁]
            have hj₂ : (eE j₂).1 = d₂ := by simp [j₂]
            have hmemZ : D₂.core x₁ ∈ Z_avoid := by
              by_cases hj : j₁ = j₂
              · have hd_eq : d₁ = d₂ := hj₁.symm.trans (hj ▸ hj₂)
                subst hd_eq
                have hw_ne : w₁ ≠ w₂ := fun h => hne12 (by rw [h])
                refine Or.inl (mem_iUnion.mpr ⟨j₁, (w₁, w₂), ⟨hw_ne, ?_⟩, ?_⟩)
                · dsimp [E_orig]; rw [hj₁]; exact hE1.symm.trans hE2
                · dsimp [E_orig]; rw [hj₁]; exact hE1.symm
              · refine Or.inr (mem_iUnion.mpr ⟨j₁, mem_iUnion.mpr ⟨j₂, mem_iUnion.mpr ⟨hj, (w₁, w₂), ?_, ?_⟩⟩⟩)
                · dsimp [E_orig]; rw [hj₁, hj₂]; exact hE1.symm.trans hE2
                · dsimp [E_orig]; rw [hj₁]; exact hE1.symm
            exact Set.disjoint_left.mp hD₂_Z ⟨x₁, rfl⟩ hmemZ
          by_cases ha' : a = a₀
          · subst a; rw [hda₀] at hEq12 hEq13
            by_cases hb' : b = a₀
            · subst b; rw [hda₀] at hEq12
              have hxy : x ≠ y := fun h => h12 (by rw [h])
              by_cases hc' : c = a₀
              · subst c; rw [hda₀] at hEq13
                exact hD₂_no3 x y z hxy (fun h => h13 (by rw [h])) (fun h => h23 (by rw [h])) hEq12 hEq13
              · rw [hdne c hc'] at hEq13
                exact hNo2_1 x y c z hxy hc' (hlt_of_ne c hc hc') hEq12 hEq13
            · rw [hdne b hb'] at hEq12
              by_cases hc' : c = a₀
              · subst c; rw [hda₀] at hEq13
                exact hNo2_1 x z b y (fun h => h13 (by rw [h])) hb' (hlt_of_ne b hb hb') hEq13 hEq12
              · rw [hdne c hc'] at hEq13
                exact hNo1_2 x b c y z hb' hc' (hlt_of_ne b hb hb') (hlt_of_ne c hc hc') h23 hEq12 hEq13
          · rw [hdne a ha'] at hEq12 hEq13
            by_cases hb' : b = a₀
            · subst b; rw [hda₀] at hEq12
              by_cases hc' : c = a₀
              · subst c; rw [hda₀] at hEq13
                exact hNo2_1 y z a x (fun h => h23 (by rw [h])) ha' (hlt_of_ne a ha ha')
                  (hEq12.symm.trans hEq13) hEq12.symm
              · rw [hdne c hc'] at hEq13
                exact hNo1_2 y a c x z ha' hc' (hlt_of_ne a ha ha') (hlt_of_ne c hc hc') h13 hEq12.symm
                  (hEq12.symm.trans hEq13)
            · rw [hdne b hb'] at hEq12
              by_cases hc' : c = a₀
              · subst c; rw [hda₀] at hEq13
                exact hNo1_2 z a b x y ha' hb' (hlt_of_ne a ha ha') (hlt_of_ne b hb hb') h12 hEq13.symm
                  (hEq13.symm.trans hEq12)
              · rw [hdne c hc'] at hEq13
                exact st.no_triple a b c x y z (hlt_of_ne a ha ha') (hlt_of_ne b hb hb') (hlt_of_ne c hc hc')
                  h12 h13 h23 hEq12 hEq13,
        init_ge := fun a ha => by
          have hne : a ≠ a₀ := fun h => by subst h; omega
          rw [hdne a hne]; exact st.init_ge a (Nat.le_of_succ_le ha) },
        fun a ha => hdne a (fun h => by subst h; omega)⟩
    · have hne_n : ∀ a : α, enum a ≠ n := fun a h => hex ⟨a, h⟩
      refine ⟨{
        disc := st.disc, sub := st.sub, thin_sub := st.thin_sub, openB_sub := st.openB_sub,
        ext_eq := st.ext_eq, bij := st.bij, self_central := st.self_central, self_tr := st.self_tr,
        balanced := st.balanced, self_no3 := st.self_no3,
        pair_tr := fun a b ha hb => st.pair_tr a b
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ha) (hne_n a))
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hb) (hne_n b)),
        no_triple := fun a b c x y z ha hb hc => st.no_triple a b c x y z
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ha) (hne_n a))
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hb) (hne_n b))
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hc) (hne_n c)),
        init_ge := fun a ha => st.init_ge a (Nat.le_of_succ_le ha) }, fun _ _ => rfl⟩
  let step : ∀ n, Cap7GPState C1 R ρ hρ0 hρ1 enum n → Cap7GPState C1 R ρ hρ0 hρ1 enum (n + 1) :=
    fun n st => (hStepEx n st).choose
  have hstep_fix : ∀ n st a, enum a < n → (step n st).disc a = st.disc a :=
    fun n st => (hStepEx n st).choose_spec
  let S : ∀ n, Cap7GPState C1 R ρ hρ0 hρ1 enum n := Nat.rec st₀ step
  have hStab : ∀ m n a, enum a < n → n ≤ m → (S m).disc a = (S n).disc a := by
    intro m n a han hnm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hnm with rfl | hlt
      · rfl
      · exact (hstep_fix m (S m) a (lt_of_lt_of_le han (Nat.le_of_lt_succ hlt))).trans (ih (Nat.le_of_lt_succ hlt))
  let D_fin (a : α) : CInfFramedDisc (C1.cap7 a.1 a.2).b := (S (enum a + 1)).disc a
  have hD_fin_eq (N : ℕ) (a : α) (ha : enum a < N) : D_fin a = (S N).disc a :=
    (hStab N (enum a + 1) a (Nat.lt_succ_self _) ha).symm
  -- Step 4: Package `cap7_gp` and verify ALL global general-position properties!
  let cap7_gp : ∀ k (t : (C1.T6 k).tower.Terminal),
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((C1.T6 k).tower.terminalBoundary t) (C1.T6 k).Φ ((C1.T6 k).D_o t) ((C1.T6 k).U_mod t) :=
    fun k t =>
      let a : α := ⟨k, t⟩
      let st := S (enum a + 1)
      { b := (C1.cap7 k t).b
        disc := {
          disc := D_fin a
          bij_fderiv := st.bij a
          open_disj_bdy := (C1.cap7 k t).disc.open_disj_bdy.mono_left (st.openB_sub a) }
        dp_open := fun u hu v hv hne hEq => by
          have h := st.self_central a ⟨u, hu⟩ ⟨v, hv⟩ (fun h => hne (congrArg Subtype.val h))
            (by rwa [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core])
          exact ⟨h.1.trans (hR_lt a), h.2.trans (hR_lt a)⟩
        transverse := fun u hu v hv hne hEq =>
          ((manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp
            (st.self_tr a ⟨u, hu⟩ ⟨v, hv⟩ (fun h => hne (congrArg Subtype.val h))
              (by rwa [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core])))
        no_triple := fun u hu v hv w hw h12 h13 => by
          by_contra hnot; push Not at hnot
          exact st.self_no3 a ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩
            (fun h => hnot.1 (congrArg Subtype.val h))
            (fun h => hnot.2.1 (congrArg Subtype.val h))
            (fun h => hnot.2.2 (congrArg Subtype.val h))
            (by rwa [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core])
            (by rwa [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core])
        balanced := st.balanced a
        collar := (C1.cap7 k t).collar.trans
          (p1bStep3_collar_of_extMap_eq_norm_ge (hR_lt a) (st.ext_eq a)).symm
        D_diffeo := (C1.cap7 k t).D_diffeo
        D_germ := (C1.cap7 k t).D_germ
        model_open := (C1.cap7 k t).model_open
        model_disk := (C1.cap7 k t).model_disk }
  have hGlobal_tr : ∀ (a b : α) (x y : ClosedD2), (a, x) ≠ (b, y) →
      (D_fin a).core x = (D_fin b).core y →
      ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
      manifoldTransverseSign4D P.orient (discCoreMap4D (D_fin a)) (discCoreMap4D (D_fin b)) x.1 y.1 ≠ 0 ∧
      IsManifoldTransverseAt 4 (discCoreMap4D (D_fin a)) (discCoreMap4D (D_fin b)) x.1 y.1 := by
    intro a b x y hne hEq
    let N := max (enum a) (enum b) + 1
    have haN : enum a < N := Nat.lt_succ_of_le (le_max_left _ _)
    have hbN : enum b < N := Nat.lt_succ_of_le (le_max_right _ _)
    rw [hD_fin_eq N a haN, hD_fin_eq N b hbN] at hEq ⊢
    have hxy_lt : ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 := by
      by_cases hab : a = b
      · subst hab
        have h := (S N).self_central a x y (fun h => hne (by rw [h])) hEq
        exact ⟨h.1.trans (hR_lt a), h.2.trans (hR_lt a)⟩
      · have h := hPairCentral hab _ _ ((S N).thin_sub a) ((S N).thin_sub b)
          ((S N).ext_eq a) ((S N).ext_eq b) x y hEq
        exact ⟨h.1.trans (hR_lt a), h.2.trans (hR_lt b)⟩
    have hsgn : manifoldTransverseSign4D P.orient (discCoreMap4D ((S N).disc a)) (discCoreMap4D ((S N).disc b)) x.1 y.1 ≠ 0 := by
      by_cases hab : a = b
      · subst hab; exact (S N).self_tr a x y (fun h => hne (by rw [h])) hEq
      · exact (S N).pair_tr a b haN hbN hab x y hEq
    have hEq_map : discCoreMap4D ((S N).disc a) x.1 = discCoreMap4D ((S N).disc b) y.1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq
    exact ⟨hxy_lt.1, hxy_lt.2, hsgn, (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq_map).mp hsgn⟩
  refine ⟨cap7_gp,
    fun k t => (S (enum ⟨k, t⟩ + 1)).sub ⟨k, t⟩,
    fun k t l => (C1.cap7_open_disj_base k t l).mono_left ((S (enum ⟨k, t⟩ + 1)).openB_sub ⟨k, t⟩),
    fun k t l hkl => (C1.cap7_foreign_base k t l hkl).mono_left ((S (enum ⟨k, t⟩ + 1)).sub ⟨k, t⟩),
    fun k t => (C1.cap7_disj_obs k t).mono_left ((S (enum ⟨k, t⟩ + 1)).sub ⟨k, t⟩),
    fun k t x hx y hy => C1.cap7_small k t x ((S (enum ⟨k, t⟩ + 1)).sub ⟨k, t⟩ hx) y ((S (enum ⟨k, t⟩ + 1)).sub ⟨k, t⟩ hy),
    fun a b x y hne hEq => hGlobal_tr a b x y hne hEq,
    fun a b => by
      by_cases hab : a = b
      · subst hab
        have hfin := (p1bStep3_collar_stability_self P.orient (D_fin a) ((S (enum a + 1)).bij a)
          (fun x y hne hEq => ⟨(hGlobal_tr a a x y (fun h => hne (by simpa using h)) hEq).1,
            (hGlobal_tr a a x y (fun h => hne (by simpa using h)) hEq).2.1⟩)
          (fun x y hne hEq => (hGlobal_tr a a x y (fun h => hne (by simpa using h)) hEq).2.2.1)).1
        exact hfin.subset fun p hp => ⟨fun h => hp.1 (by rw [h]), hp.2⟩
      · have hfin := (p1bStep3_collar_stability_disc P.orient (D_fin a) ((S (enum a + 1)).bij a) (D_fin b)
          (fun x y hEq => ⟨(hGlobal_tr a b x y (fun h => hab (congrArg Prod.fst h)) hEq).1,
            (hGlobal_tr a b x y (fun h => hab (congrArg Prod.fst h)) hEq).2.1⟩)
          (fun x y hEq => (hGlobal_tr a b x y (fun h => hab (congrArg Prod.fst h)) hEq).2.2.1)).1
        exact hfin.subset fun p hp => hp.2,
    fun a b c x y z h12 h13 h23 hEq12 => by
      let N := max (enum a) (max (enum b) (enum c)) + 1
      have haN : enum a < N := Nat.lt_succ_of_le (le_max_left _ _)
      have hbN : enum b < N := Nat.lt_succ_of_le ((le_max_left _ _).trans (le_max_right _ _))
      have hcN : enum c < N := Nat.lt_succ_of_le ((le_max_right _ _).trans (le_max_right _ _))
      change (D_fin a).core x = (D_fin b).core y at hEq12
      change (D_fin a).core x ≠ (D_fin c).core z
      rw [hD_fin_eq N a haN, hD_fin_eq N b hbN] at hEq12
      rw [hD_fin_eq N a haN, hD_fin_eq N c hcN]
      exact (S N).no_triple a b c x y z haN hbN hcN h12 h13 h23 hEq12⟩

end GlobalCap7GenPos

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_cap7_bdyCore_eq
#print axioms Poincare4DModern.Core.p1bStep3_cap7_core_disj_other_bdy
#print axioms Poincare4DModern.Core.p1bStep3_cap7_global_transverse
