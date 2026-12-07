import Poincare4DModern.Core.OAI_SwarmSep_V2Assembly_SymPrep4D
import Poincare4DModern.Core.OAI_SwarmSep_V2Assembly_LocalPert4D

/-!
# Bridge Local Batch (Part 2a) — 4D-Cylinder Local Replacement & `w`-Cutoff Normal-Shear Transversality
(`OAI_SwarmSep_BridgeLocalBatch_LocalCyl4D`)

Self-contained 4D-localized perturbation primitives preserving **pointwise** framing agreement
outside `U_amb` (`D.framing p ∉ U_amb → D'.framing p = D.framing p`, even when a neighbor cap's
normal fibers at `‖p.2‖ ≈ 1` exit `U_amb`!):

1. `SmoothCap4D.replaceOnDisjoint4DCyls`: replaces `D` by `Φ i ∘ D` strictly inside pairwise-disjoint
   open 4D cylinders `{‖z.1 - c i‖ < r i ∧ ‖z.2‖ < v i}` fixing their 3D boundary shells.
2. `bridge_sym_selfDP_finite` & `bridge_sym_preimage_fin_finite`: finiteness of self-transverse
   double points and preimages of finite point sets on `ClosedD2`.
3. `normalShearCyl4D` & `SmoothCap4D.normalShearCyl`: smooth `w`-cutoff 4D normal shear
   `(u, w) ↦ (u, w + boxBump2D c r u * v2AsmBallBump2D 0 v₀ w • v)`, globally bijective with
   bijective `fderiv` for small `‖v‖`, identical to `id` outside `ball c (3*r/4) × ball 0 v₀`,
   mapping that cylinder onto itself, and identical to `normalShear4D c r v` on the core `w = 0`.
4. `bridge_localCyl_perturb_transverse`: perturbs `D : SmoothCap4D b` strictly inside a single
   (or finite family of) open 4D cylinders `ball c r × ball 0 v₀` (never leaving `D.extMap '' cyl`!)
   to achieve self-transversality, transversality to a finite list of external 2D sheets `E_ext`,
   and avoidance of a finite point set `P_pts` on `closedBall c r_in`, while preserving ALL
   pre-existing self- and external-transversality!
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter MeasureTheory
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

section LocalCyl4D

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma cyl_fst_mk (u w : Euc2) : (euc4ToEuc2Prod (euc2ProdToEuc4 (u, w))).1 = u := by
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma cyl_snd_mk (u w : Euc2) : (euc4ToEuc2Prod (euc2ProdToEuc4 (u, w))).2 = w := by
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

lemma bridge_sym_core_eq_map {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (x : ClosedD2) :
    D.core x = discCoreMap4D D x.1 :=
  (D.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm

lemma bridge_sym_contMDiffOn_coreMap {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) :
    ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D) Set.univ :=
  (D.contMDiff_extMap.comp
    (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn

lemma bridge_sym_dp_in_openD2 {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    {x y : ClosedD2} (hne : x ≠ y) (heq : D.disc.core x = D.disc.core y) :
    ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1 := by
  suffices h : ∀ a c : ClosedD2, a ≠ c → D.disc.core a = D.disc.core c → ‖(a : Euc2)‖ < 1 from
    ⟨h x y hne heq, h y x hne.symm heq.symm⟩
  intro a c hac hEq
  by_contra hge
  have ha1 : ‖(a : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp a.2) (le_of_not_gt hge)
  have hh : D.zeroSheetPush a.1 = D.zeroSheetPush c.1 :=
    (D.zeroSheetPush_eq_core a).trans (hEq.trans (D.zeroSheetPush_eq_core c).symm)
  exact hac (Subtype.ext (D.zeroSheetPush_boundary_unique ha1 c.2 hh).symm)

/-! ### 1. Disjoint 4D Cylinder Diffeomorphism Replacement -/

/-- Replaces `D.disc.extMap z` by `Φ i (D.disc.extMap z)` on pairwise-disjoint open 4D cylinders
`{‖z.1 - c i‖ < r i ∧ ‖z.2‖ < v i}` fixing their 3D boundary shells. -/
theorem SmoothCap4D.replaceOnDisjoint4DCyls
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    {m : ℕ} (c : Fin m → Euc2) (r v : Fin m → ℝ)
    (hr0 : ∀ i, 0 < r i) (hv0 : ∀ i, 0 < v i)
    (hc_in : ∀ i, ‖c i‖ + r i < 1)
    (hc_disj : Pairwise fun i j => r i + r j < ‖c i - c j‖)
    (Φ : Fin m → SmoothDiffeo4D M)
    (hΦ_shell : ∀ (i : Fin m) (z : Euc4),
      ‖(euc4ToEuc2Prod z).1 - c i‖ < r i → ‖(euc4ToEuc2Prod z).2‖ < v i →
      (r i / 2 < ‖(euc4ToEuc2Prod z).1 - c i‖ ∨ v i / 2 < ‖(euc4ToEuc2Prod z).2‖) →
      Φ i (D.disc.extMap z) = D.disc.extMap z)
    (hΦ_K : ∀ (i : Fin m) (p : StandardHandle),
      ‖(p.1 : Euc2) - c i‖ < r i → ‖(p.2 : Euc2)‖ < v i →
      Φ i (D.disc.framing p) ∉ K)
    (hΦ_bdy : ∀ (i : Fin m) (p : StandardHandle),
      ‖(p.1 : Euc2) - c i‖ < r i → ‖(p.2 : Euc2)‖ < v i →
      Φ i (D.disc.framing p) ∉ Set.range b.map) :
    ∃ D' : SmoothCap4D b,
      (∀ (i : Fin m) (p : StandardHandle),
        ‖(p.1 : Euc2) - c i‖ < r i → ‖(p.2 : Euc2)‖ < v i →
        D'.disc.framing p = Φ i (D.disc.framing p)) ∧
      (∀ p : StandardHandle,
        (∀ i : Fin m, r i ≤ ‖(p.1 : Euc2) - c i‖ ∨ v i ≤ ‖(p.2 : Euc2)‖) →
        D'.disc.framing p = D.disc.framing p) ∧
      (∀ (i : Fin m) (x : ClosedD2), ‖(x : Euc2) - c i‖ < r i →
        D'.disc.core x = Φ i (D.disc.core x)) ∧
      (∀ x : ClosedD2, (∀ i : Fin m, r i / 2 < ‖(x : Euc2) - c i‖) →
        D'.disc.core x = D.disc.core x) ∧
      (∀ (i : Fin m) (u : Euc2), ‖u - c i‖ < r i →
        discCoreMap4D D'.disc =ᶠ[𝓝 u] (Φ i ∘ discCoreMap4D D.disc)) ∧
      (∀ u : Euc2, (∀ i : Fin m, r i / 2 < ‖u - c i‖) →
        discCoreMap4D D'.disc =ᶠ[𝓝 u] discCoreMap4D D.disc) := by
  classical
  have huniq : ∀ (u : Euc2) (i j : Fin m), ‖u - c i‖ < r i → ‖u - c j‖ < r j → i = j := by
    intro u i j hi hj
    by_contra hne
    have hsep := hc_disj hne
    have htri : ‖c i - c j‖ ≤ ‖u - c i‖ + ‖u - c j‖ := by
      have h1 : c i - c j = -(u - c i) + (u - c j) := by abel
      rw [h1]; exact (norm_add_le _ _).trans (by rw [norm_neg])
    linarith only [hsep, htri, hi, hj]
  let inCyl (i : Fin m) (z : Euc4) : Prop :=
    ‖(euc4ToEuc2Prod z).1 - c i‖ < r i ∧ ‖(euc4ToEuc2Prod z).2‖ < v i
  have hopen_cyl : ∀ i : Fin m, IsOpen {z : Euc4 | inCyl i z} := fun i =>
    (isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  let outOpen : Set Euc4 :=
    ⋂ i : Fin m, {z : Euc4 | r i / 2 < ‖(euc4ToEuc2Prod z).1 - c i‖ ∨ v i / 2 < ‖(euc4ToEuc2Prod z).2‖}
  have hopen_out : IsOpen outOpen := isOpen_iInter_of_finite fun i =>
    (isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm).union
      (isOpen_lt continuous_const euc4SndCLM.continuous.norm)
  let F_loc : Euc4 → M := fun z =>
    if h : ∃ i : Fin m, inCyl i z then Φ h.choose (D.disc.extMap z) else D.disc.extMap z
  have hF_in : ∀ (i : Fin m) (z : Euc4), inCyl i z → F_loc z = Φ i (D.disc.extMap z) := fun i z hz => by
    have hex : ∃ j : Fin m, inCyl j z := ⟨i, hz⟩
    dsimp only [F_loc]; rw [dite_eq_left hex]
    rw [huniq _ hex.choose i hex.choose_spec.1 hz.1]
  have hF_out_mem : ∀ z ∈ outOpen, F_loc z = D.disc.extMap z := fun z hz => by
    by_cases hex : ∃ i : Fin m, inCyl i z
    · rcases hex with ⟨i, hi⟩
      rw [hF_in i z hi]
      exact hΦ_shell i z hi.1 hi.2 (mem_iInter.mp hz i)
    · dsimp only [F_loc]; rw [dite_eq_right hex]
  have hF_not : ∀ z : Euc4, (¬ ∃ i : Fin m, inCyl i z) → z ∈ outOpen := fun z hnot => by
    refine mem_iInter.mpr fun i => ?_
    have hi : ¬ inCyl i z := fun h => hnot ⟨i, h⟩
    rw [not_and_or] at hi
    rcases hi with h1 | h2
    · exact Or.inl (by linarith [not_lt.mp h1, hr0 i])
    · exact Or.inr (by linarith [not_lt.mp h2, hv0 i])
  have hF_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_loc := fun z => by
    by_cases hex : ∃ i : Fin m, inCyl i z
    · rcases hex with ⟨i, hi⟩
      have hev : F_loc =ᶠ[𝓝 z] (Φ i ∘ D.disc.extMap) :=
        eventually_of_mem ((hopen_cyl i).mem_nhds hi) fun w hw => hF_in i w hw
      exact ((Φ i).contMDiff_fwd.comp D.disc.contMDiff_extMap).contMDiffAt.congr_of_eventuallyEq hev
    · have hev : F_loc =ᶠ[𝓝 z] D.disc.extMap :=
        eventually_of_mem (hopen_out.mem_nhds (hF_not z hex)) fun w hw => hF_out_mem w hw
      exact D.disc.contMDiff_extMap.contMDiffAt.congr_of_eventuallyEq hev
  have hF_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (F_loc (handleToEuc4 p)) ∘ F_loc) (handleToEuc4 p)) := fun p => by
    let z := handleToEuc4 p
    by_cases hex : ∃ i : Fin m, inCyl i z
    · rcases hex with ⟨i, hi⟩
      have hev : F_loc =ᶠ[𝓝 z] (Φ i ∘ D.disc.extMap) :=
        eventually_of_mem ((hopen_cyl i).mem_nhds hi) fun w hw => hF_in i w hw
      have hval : F_loc z = Φ i (D.disc.extMap z) := hev.eq_of_nhds
      change Function.Bijective (fderiv ℝ (chartAt Euc4 (F_loc z) ∘ F_loc) z)
      rw [hval, (hev.fun_comp (chartAt Euc4 (Φ i (D.disc.extMap z)))).fderiv_eq]
      exact (Φ i).bijective_fderiv_comp D.disc.contMDiff_extMap.contMDiffAt (D.bij_fderiv p)
    · have hev : F_loc =ᶠ[𝓝 z] D.disc.extMap :=
        eventually_of_mem (hopen_out.mem_nhds (hF_not z hex)) fun w hw => hF_out_mem w hw
      have hval : F_loc z = D.disc.extMap z := hev.eq_of_nhds
      change Function.Bijective (fderiv ℝ (chartAt Euc4 (F_loc z) ∘ F_loc) z)
      rw [hval, (hev.fun_comp (chartAt Euc4 (D.disc.extMap z))).fderiv_eq]
      exact D.bij_fderiv p
  have hF_bdy_out : ∀ p : attachingRegion, ¬ ∃ i : Fin m, inCyl i (handleToEuc4 p.1) := by
    rintro p ⟨i, hi, _⟩
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have htri : ‖(p.1.1 : Euc2)‖ ≤ ‖c i‖ + ‖(p.1.1 : Euc2) - c i‖ := by
      have h := norm_add_le (c i) ((p.1.1 : Euc2) - c i)
      rwa [add_sub_cancel] at h
    have hi' : ‖(p.1.1 : Euc2) - c i‖ < r i := by simpa [handleToEuc4, cyl_fst_mk] using hi
    linarith [hc_in i]
  have hF_loc_inj : ∀ p : StandardHandle, ∃ U ∈ 𝓝 p, InjOn (fun q : StandardHandle => F_loc (handleToEuc4 q)) U := by
    intro p
    let z := handleToEuc4 p
    by_cases hex : ∃ i : Fin m, inCyl i z
    · rcases hex with ⟨i, hi⟩
      obtain ⟨U, hU, hinj⟩ := D.disc.locally_injective p
      let V := U ∩ handleToEuc4 ⁻¹' {w : Euc4 | inCyl i w}
      have hV : V ∈ 𝓝 p := Filter.inter_mem hU
        (isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds ((hopen_cyl i).mem_nhds hi))
      refine ⟨V, hV, fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
      dsimp only at hEq
      rw [hF_in i _ hq₁.2, hF_in i _ hq₂.2, D.disc.extMap_eq, D.disc.extMap_eq] at hEq
      exact hinj hq₁.1 hq₂.1 ((Φ i).injective hEq)
    · obtain ⟨U, hU, hinj⟩ := D.disc.locally_injective p
      let V := U ∩ handleToEuc4 ⁻¹' outOpen
      have hV : V ∈ 𝓝 p := Filter.inter_mem hU
        (isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds (hopen_out.mem_nhds (hF_not z hex)))
      refine ⟨V, hV, fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
      dsimp only at hEq
      rw [hF_out_mem _ hq₁.2, hF_out_mem _ hq₂.2, D.disc.extMap_eq, D.disc.extMap_eq] at hEq
      exact hinj hq₁.1 hq₂.1 hEq
  let disc' : CInfFramedDisc b :=
    { framing := ⟨fun p => F_loc (handleToEuc4 p), hF_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := fun p => by
        change F_loc (handleToEuc4 p.1) = b.map p
        rw [hF_out_mem _ (hF_not _ (hF_bdy_out p)), D.disc.extMap_eq, D.disc.agrees_boundary]
      disjoint_K := by
        rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
        change F_loc (handleToEuc4 p) ∈ K at hK
        by_cases hex : ∃ i : Fin m, inCyl i (handleToEuc4 p)
        · rcases hex with ⟨i, hi1, hi2⟩
          rw [hF_in i _ ⟨hi1, hi2⟩, D.disc.extMap_eq] at hK
          exact hΦ_K i p (by simpa [handleToEuc4, cyl_fst_mk] using hi1)
            (by simpa [handleToEuc4, cyl_snd_mk] using hi2) hK
        · rw [hF_out_mem _ (hF_not _ hex), D.disc.extMap_eq] at hK
          exact Set.disjoint_left.mp D.disc.disjoint_K ⟨p, rfl⟩ hK
      locally_injective := hF_loc_inj
      extMap := F_loc
      contMDiff_extMap := hF_cd
      extMap_eq := fun _ => rfl }
  let D' : SmoothCap4D b :=
    { disc := disc'
      bij_fderiv := hF_bij
      open_disj_bdy := by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hb
        change F_loc (handleToEuc4 p) ∈ Set.range b.map at hb
        by_cases hex : ∃ i : Fin m, inCyl i (handleToEuc4 p)
        · rcases hex with ⟨i, hi1, hi2⟩
          rw [hF_in i _ ⟨hi1, hi2⟩, D.disc.extMap_eq] at hb
          exact hΦ_bdy i p (by simpa [handleToEuc4, cyl_fst_mk] using hi1)
            (by simpa [handleToEuc4, cyl_snd_mk] using hi2) hb
        · rw [hF_out_mem _ (hF_not _ hex), D.disc.extMap_eq] at hb
          exact Set.disjoint_left.mp D.open_disj_bdy ⟨p, hp, rfl⟩ hb }
  refine ⟨D', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i p h1 h2
    change F_loc (handleToEuc4 p) = Φ i (D.disc.framing p)
    rw [hF_in i _ ⟨by simpa [handleToEuc4, cyl_fst_mk] using h1,
      by simpa [handleToEuc4, cyl_snd_mk] using h2⟩, D.disc.extMap_eq]
  · intro p hp
    change F_loc (handleToEuc4 p) = D.disc.framing p
    have hnot : ¬ ∃ i : Fin m, inCyl i (handleToEuc4 p) := by
      rintro ⟨i, h1, h2⟩
      have h1' : ‖(p.1 : Euc2) - c i‖ < r i := by simpa [handleToEuc4, cyl_fst_mk] using h1
      have h2' : ‖(p.2 : Euc2)‖ < v i := by simpa [handleToEuc4, cyl_snd_mk] using h2
      rcases hp i with h | h <;> linarith
    rw [hF_out_mem _ (hF_not _ hnot), D.disc.extMap_eq]
  · intro i x hx
    change F_loc (euc2ProdToEuc4 (x.1, 0)) = Φ i (D.disc.core x)
    rw [hF_in i _ ⟨by simpa [cyl_fst_mk] using hx, by simpa [cyl_snd_mk] using hv0 i⟩,
      bridge_sym_core_eq_map]; rfl
  · intro x hx
    change F_loc (euc2ProdToEuc4 (x.1, 0)) = D.disc.core x
    have hm : euc2ProdToEuc4 (x.1, 0) ∈ outOpen :=
      mem_iInter.mpr fun i => Or.inl (by simpa [cyl_fst_mk] using hx i)
    rw [hF_out_mem _ hm, bridge_sym_core_eq_map]; rfl
  · intro i u hu
    have hO : IsOpen {w : Euc2 | ‖w - c i‖ < r i} :=
      isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
    exact eventually_of_mem (hO.mem_nhds hu) fun w hw => by
      change F_loc (euc2ProdToEuc4 (w, 0)) = Φ i (D.disc.extMap (euc2ProdToEuc4 (w, 0)))
      exact hF_in i _ ⟨by simpa [cyl_fst_mk] using hw, by simpa [cyl_snd_mk] using hv0 i⟩
  · intro u hu
    have hO : IsOpen (⋂ i : Fin m, {w : Euc2 | r i / 2 < ‖w - c i‖}) :=
      isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    exact eventually_of_mem (hO.mem_nhds (mem_iInter.mpr hu)) fun w hw => by
      change F_loc (euc2ProdToEuc4 (w, 0)) = D.disc.extMap (euc2ProdToEuc4 (w, 0))
      exact hF_out_mem _ (mem_iInter.mpr fun i => Or.inl (by simpa [cyl_fst_mk] using mem_iInter.mp hw i))

/-! ### 2. Local Open Embedding Around a Point, Self-DP Finiteness, & Finite Preimages -/

/-- Any `SmoothCap4D` whose core is injective on a compact subset `K_u ⊆ ClosedD2` admits a uniform
normal radius `v_e > 0` and smooth open embedding `(W_e, D.disc.extMap, inv_e)` covering
`K_u × closedBall 0 v_e`. -/
lemma bridge_sym_openEmb_of_core_injOn {K : Set M} {b : FramedDiskBoundary M K}
    (D : SmoothCap4D b) {K_u : Set Euc2} (hKu_cpt : IsCompact K_u) (hKu_sub : K_u ⊆ ClosedD2)
    (hKu_inj : InjOn (discCoreMap4D D.disc) K_u) :
    ∃ (v_e : ℝ) (W_e : Set Euc4) (inv_e : M → Euc4),
      0 < v_e ∧ v_e ≤ 1 ∧ IsOpen W_e ∧ IsOpen (D.disc.extMap '' W_e) ∧
      (∀ u ∈ K_u, ∀ w : Euc2, ‖w‖ ≤ v_e → euc2ProdToEuc4 (u, w) ∈ W_e) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_e (D.disc.extMap '' W_e) ∧
      (∀ z ∈ W_e, inv_e (D.disc.extMap z) = z) ∧
      (∀ y ∈ D.disc.extMap '' W_e, D.disc.extMap (inv_e y) = y) := by
  classical
  obtain ⟨U_D, hUD_open, hUD_sub, hUD_bij⟩ := D.exists_open_bij_nhds
  let K0 : Set Euc4 := euc2ProdToEuc4 '' (K_u ×ˢ {(0 : Euc2)})
  have hK0_cpt : IsCompact K0 := (hKu_cpt.prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hK0_sub : K0 ⊆ U_D := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, rfl⟩, rfl⟩
    exact hUD_sub ⟨(⟨u, hKu_sub hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩), trivial, rfl⟩
  have hK0_inj : InjOn D.disc.extMap K0 := by
    rintro _ ⟨⟨u₁, w₁⟩, ⟨hu₁, rfl⟩, rfl⟩ _ ⟨⟨u₂, w₂⟩, ⟨hu₂, rfl⟩, rfl⟩ hEq
    exact congrArg (fun u => euc2ProdToEuc4 (u, 0)) (hKu_inj hu₁ hu₂ hEq)
  obtain ⟨W_e, inv_e, hWe_open, hK0_We, _, _, hFWe_open, hinve_cd, hleft, hright⟩ :=
    exists_open_diffeo_of_compact_injOn hUD_open hK0_cpt hK0_sub
      D.disc.contMDiff_extMap.contMDiffOn hUD_bij hK0_inj
  obtain ⟨δ, hδ0, hδ_sub⟩ := hK0_cpt.exists_thickening_subset_open hWe_open hK0_We
  refine ⟨min (δ / 2) 1, W_e, inv_e, lt_min (half_pos hδ0) zero_lt_one, min_le_right _ _,
    hWe_open, hFWe_open, fun u hu w hw => hδ_sub ?_, hinve_cd, hleft, hright⟩
  refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨hu, rfl⟩, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have hsub : euc2ProdToEuc4 (u, w) - euc2ProdToEuc4 (u, 0) = euc2ProdToEuc4 (0, w) := by
    change euc2ProdToEuc4CLM (u, w) - euc2ProdToEuc4CLM (u, 0) = euc2ProdToEuc4CLM (0, w)
    rw [← map_sub]; simp
  rw [hsub]
  have hn : ‖euc2ProdToEuc4 (0, w)‖ = ‖w‖ := by
    have hsq : ‖euc2ProdToEuc4 (0, w)‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (euc2ProdToEuc4 (0, w)), norm_nonneg w]
  rw [hn]; linarith [hw.trans (min_le_left _ _)]

/-- Any self-transverse `SmoothCap4D` automatically has finitely many self-double points on `ClosedD2`. -/
lemma bridge_sym_selfDP_finite {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    (htr : ∀ x y : ClosedD2, x ≠ y →
      IsManifoldTransverseAt 4 (discCoreMap4D D.disc) (discCoreMap4D D.disc) x.1 y.1) :
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.disc.core p.1 = D.disc.core p.2}.Finite := by
  classical
  have hloc : ∀ x : ClosedD2, ∃ r > 0, InjOn (discCoreMap4D D.disc) (Metric.closedBall x.1 (3 * r)) := fun x => by
    obtain ⟨v_e, W_e, inv_e, hv0, _, hWe_o, _, hWe_cov, _, hleft, _⟩ :=
      bridge_sym_openEmb_of_core_injOn D isCompact_singleton (singleton_subset_iff.mpr x.2) (injOn_singleton _ _)
    obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.mp hWe_o (euc2ProdToEuc4 (x.1, 0))
      (hWe_cov x.1 rfl 0 (by simpa using hv0.le))
    refine ⟨ε / 4, by linarith, fun u₁ hu₁ u₂ hu₂ hEq => ?_⟩
    have hm : ∀ u ∈ Metric.closedBall x.1 (3 * (ε / 4)), euc2ProdToEuc4 (u, 0) ∈ W_e := fun u hu => by
      apply hε_sub; rw [Metric.mem_ball, dist_eq_norm]
      have hsub : euc2ProdToEuc4 (u, 0) - euc2ProdToEuc4 (x.1, 0) = euc2ProdToEuc4 (u - x.1, 0) := by
        change euc2ProdToEuc4CLM (u, 0) - euc2ProdToEuc4CLM (x.1, 0) = euc2ProdToEuc4CLM (u - x.1, 0)
        rw [← map_sub]; simp
      rw [hsub]
      have hn : ‖euc2ProdToEuc4 (u - x.1, 0)‖ = ‖u - x.1‖ := by
        have hsq : ‖euc2ProdToEuc4 (u - x.1, 0)‖ ^ 2 = ‖u - x.1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg (euc2ProdToEuc4 (u - x.1, 0)), norm_nonneg (u - x.1)]
      rw [hn]; have := Metric.mem_closedBall.mp hu; rw [dist_eq_norm] at this; linarith
    have hz := (hleft _ (hm u₁ hu₁)).symm.trans ((congrArg inv_e hEq).trans (hleft _ (hm u₂ hu₂)))
    simpa [cyl_fst_mk] using congrArg (fun z => (euc4ToEuc2Prod z).1) hz
  choose rx hrx_pos hrx_inj using hloc
  obtain ⟨S, hScov⟩ := (isCompact_closedBall (0 : Euc2) 1).elim_finite_subcover
    (fun x : ClosedD2 => Metric.ball x.1 (rx x)) (fun _ => Metric.isOpen_ball)
    (fun u hu => mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (hrx_pos ⟨u, hu⟩)⟩)
  let Pairs := {q : ClosedD2 × ClosedD2 | q.1 ∈ S ∧ q.2 ∈ S ∧
    Disjoint (Metric.closedBall q.1.1 (rx q.1)) (Metric.closedBall q.2.1 (rx q.2))}
  have hPairs_fin : Pairs.Finite := (S.finite_toSet.prod S.finite_toSet).subset fun q hq => ⟨hq.1, hq.2.1⟩
  let hsm := bridge_sym_contMDiffOn_coreMap D.disc
  let _ : Finite Pairs := hPairs_fin.to_subtype
  let Big : Set (Euc2 × Euc2) := ⋃ q : Pairs,
    {p : Euc2 × Euc2 | p.1 ∈ ClosedD2 ∩ Metric.closedBall q.1.1.1 (rx q.1.1) ∧
      p.2 ∈ ClosedD2 ∩ Metric.closedBall q.1.2.1 (rx q.1.2) ∧
      discCoreMap4D D.disc p.1 = discCoreMap4D D.disc p.2}
  have hBig_fin : Big.Finite := finite_iUnion fun q =>
    finite_manifold_transverse_intersections (by omega : 2 + 2 = 4)
      ((isCompact_closedBall _ _).inter_right isClosed_closedBall) isOpen_univ (subset_univ _) hsm
      ((isCompact_closedBall _ _).inter_right isClosed_closedBall) isOpen_univ (subset_univ _) hsm
      (fun u hu v hv => htr ⟨u, hu.1⟩ ⟨v, hv.1⟩ fun hEq => by
        have huv : u = v := congrArg Subtype.val hEq
        subst huv; exact Set.disjoint_left.mp q.2.2.2 hu.2 hv.2)
  have hsub : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.disc.core p.1 = D.disc.core p.2} ⊆
      (fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1)) ⁻¹' Big := by
    rintro ⟨x, y⟩ ⟨hne, hEq⟩
    rw [bridge_sym_core_eq_map, bridge_sym_core_eq_map] at hEq
    rcases mem_iUnion₂.mp (hScov x.2) with ⟨a, haS, hxa⟩
    rcases mem_iUnion₂.mp (hScov y.2) with ⟨b, hbS, hyb⟩
    have hdisj : Disjoint (Metric.closedBall a.1 (rx a)) (Metric.closedBall b.1 (rx b)) := by
      rw [Set.disjoint_left]; intro w hwa hwb
      rcases le_total (rx a) (rx b) with hle | hle
      · have hxb : x.1 ∈ Metric.closedBall b.1 (3 * rx b) := by
          rw [Metric.mem_closedBall]
          have h1 := (Metric.mem_ball.mp hxa).le
          have h2 : dist a.1 w ≤ rx a := by rw [dist_comm]; exact Metric.mem_closedBall.mp hwa
          have h3 := Metric.mem_closedBall.mp hwb
          linarith [dist_triangle x.1 w b.1, dist_triangle x.1 a.1 w]
        exact hne (Subtype.ext (hrx_inj b hxb
          (Metric.closedBall_subset_closedBall (by linarith [hrx_pos b]) (Metric.ball_subset_closedBall hyb)) hEq))
      · have hya : y.1 ∈ Metric.closedBall a.1 (3 * rx a) := by
          rw [Metric.mem_closedBall]
          have h1 := (Metric.mem_ball.mp hyb).le
          have h2 : dist b.1 w ≤ rx b := by rw [dist_comm]; exact Metric.mem_closedBall.mp hwb
          have h3 := Metric.mem_closedBall.mp hwa
          linarith [dist_triangle y.1 w a.1, dist_triangle y.1 b.1 w]
        exact hne (Subtype.ext (hrx_inj a
          (Metric.closedBall_subset_closedBall (by linarith [hrx_pos a]) (Metric.ball_subset_closedBall hxa)) hya hEq))
    exact mem_iUnion.mpr ⟨⟨(a, b), haS, hbS, hdisj⟩,
      ⟨x.2, Metric.ball_subset_closedBall hxa⟩, ⟨y.2, Metric.ball_subset_closedBall hyb⟩, hEq⟩
  exact (hBig_fin.preimage fun p _ q _ h => by
    cases p; cases q
    exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)).subset hsub

/-- Preimage of any finite set `P ⊆ M` under `D.disc.core` is finite. -/
lemma bridge_sym_preimage_fin_finite {K : Set M} {b : FramedDiskBoundary M K}
    (D : SmoothCap4D b) {P : Set M} (hP : P.Finite) :
    {x : ClosedD2 | D.disc.core x ∈ P}.Finite := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  suffices h1 : ∀ q : M, {x : ClosedD2 | D.disc.core x = q}.Finite by
    have hEq : {x : ClosedD2 | D.disc.core x ∈ P} = ⋃ q : P, {x : ClosedD2 | D.disc.core x = q.1} := by
      ext x; simp
    let _ : Finite P := hP.to_subtype
    rw [hEq]; exact finite_iUnion fun q => h1 q.1
  intro q
  have hopen : ∀ x : ClosedD2, ∃ U : Set ClosedD2, IsOpen U ∧ x ∈ U ∧ InjOn D.disc.core U := fun x => by
    obtain ⟨W, hW, hinj⟩ := D.disc.locally_injective (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    obtain ⟨U, hUW, hUo, hxU⟩ := _root_.mem_nhds_iff.mp
      ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hW)
    exact ⟨U, hUo, hxU, fun u₁ hu₁ u₂ hu₂ hEq => congrArg Prod.fst (hinj (hUW hu₁) (hUW hu₂) hEq)⟩
  choose U hUo hxU hUinj using hopen
  obtain ⟨S, hScov⟩ := isCompact_univ.elim_finite_subcover U hUo (fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩)
  have hsub : {x : ClosedD2 | D.disc.core x = q} ⊆ ⋃ a ∈ S, (U a ∩ {x : ClosedD2 | D.disc.core x = q}) :=
    fun x hx => by
      rcases mem_iUnion₂.mp (hScov (mem_univ x)) with ⟨a, haS, hxa⟩
      exact mem_iUnion₂.mpr ⟨a, haS, hxa, hx⟩
  exact (S.finite_toSet.biUnion fun a _ =>
    Set.Subsingleton.finite fun u₁ hu₁ u₂ hu₂ => hUinj a hu₁.1 hu₂.1 (hu₁.2.trans hu₂.2.symm)).subset hsub

/-! ### 3. `w`-Cutoff 4D Normal Shear `normalShearCyl4D` -/

/-- `w`-cutoff 4D normal shear: identical to `normalShear4D c r v` on `w = 0`, and identical to `id`
whenever `u ∉ ball c (3*r/4)` OR `v₀ ≤ ‖w‖`. -/
def normalShearCyl4D (c : Euc2) (r v₀ : ℝ) (v : Euc2) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
    (euc4ToEuc2Prod z).2 +
      (boxBump2D c r (euc4ToEuc2Prod z).1 * v2AsmBallBump2D 0 v₀ (euc4ToEuc2Prod z).2) • v)

lemma contDiff_normalShearCyl4D (c : Euc2) (r v₀ : ℝ) (v : Euc2) :
    ContDiff ℝ ∞ (normalShearCyl4D c r v₀ v) :=
  euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
    (euc4SndCLM.contDiff.add
      ((((contDiff_boxBump2D c r).comp euc4FstCLM.contDiff).mul
        ((contDiff_v2AsmBallBump2D 0 v₀).comp euc4SndCLM.contDiff)).smul contDiff_const)))

lemma normalShearCyl4D_core (c : Euc2) (r : ℝ) {v₀ : ℝ} (hv₀ : 0 < v₀) (v u : Euc2) :
    normalShearCyl4D c r v₀ v (euc2ProdToEuc4 (u, 0)) =
      normalShear4D c r v (euc2ProdToEuc4 (u, 0)) := by
  unfold normalShearCyl4D normalShear4D
  rw [cyl_fst_mk, cyl_snd_mk,
    v2AsmBallBump2D_eq_one hv₀ (by simp; linarith), mul_one]

lemma normalShearCyl4D_eq_id_of_u {c : Euc2} {r : ℝ} (hr : 0 < r) (v₀ : ℝ) (v : Euc2)
    {z : Euc4} (hu : (euc4ToEuc2Prod z).1 ∉ Metric.ball c (3 * r / 4)) :
    normalShearCyl4D c r v₀ v z = z := by
  unfold normalShearCyl4D
  rw [boxBump2D_eq_zero_outside hr hu, zero_mul, zero_smul, add_zero, euc2ProdToEuc4_euc4ToEuc2Prod]

lemma normalShearCyl4D_eq_id_of_w (c : Euc2) (r : ℝ) {v₀ : ℝ} (hv₀ : 0 < v₀) (v : Euc2)
    {z : Euc4} (hw : v₀ ≤ ‖(euc4ToEuc2Prod z).2‖) :
    normalShearCyl4D c r v₀ v z = z := by
  unfold normalShearCyl4D
  rw [v2AsmBallBump2D_eq_zero hv₀ (by simpa using hw), mul_zero, zero_smul, add_zero,
    euc2ProdToEuc4_euc4ToEuc2Prod]

/-- Uniform derivative bound on `v2AsmBallBump2D 0 v₀` over all of `Euc2`. -/
lemma exists_v2AsmBallBump2D_deriv_bound {v₀ : ℝ} (hv₀ : 0 < v₀) :
    ∃ M_d : ℝ, 0 < M_d ∧ ∀ w : Euc2, ‖fderiv ℝ (v2AsmBallBump2D 0 v₀) w‖ ≤ M_d := by
  have hcd : ContDiff ℝ ∞ (v2AsmBallBump2D 0 v₀) := contDiff_v2AsmBallBump2D 0 v₀
  have hcont : Continuous (fun w : Euc2 => ‖fderiv ℝ (v2AsmBallBump2D 0 v₀) w‖) :=
    (hcd.continuous_fderiv (by simp)).norm
  obtain ⟨w_max, _, hmax⟩ := (isCompact_closedBall (0 : Euc2) (v₀ + 1)).exists_isMaxOn
    ⟨0, mem_closedBall_self (by linarith)⟩ hcont.continuousOn
  refine ⟨max 1 ‖fderiv ℝ (v2AsmBallBump2D 0 v₀) w_max‖, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun w => ?_⟩
  by_cases hw : ‖w‖ ≤ v₀ + 1
  · exact (hmax (mem_closedBall_zero_iff.mpr hw)).trans (le_max_right _ _)
  · have hO : IsOpen {x : Euc2 | v₀ < ‖x‖} := isOpen_lt continuous_const continuous_norm
    have hgt : v₀ < ‖w‖ := by linarith [not_le.mp hw]
    have hev : v2AsmBallBump2D 0 v₀ =ᶠ[𝓝 w] Function.const Euc2 (0 : ℝ) :=
      eventually_of_mem (hO.mem_nhds hgt) fun x hx =>
        v2AsmBallBump2D_eq_zero hv₀ (by simpa using hx.le)
    rw [hev.fderiv_eq, fderiv_const, Pi.zero_apply, norm_zero]
    exact le_trans zero_le_one (le_max_left _ _)

/-- For `‖v‖ * M_d ≤ 1 / 2`, `normalShearCyl4D c r v₀ v` is globally injective, preserves
`{‖w‖ < v₀}`, and has bijective `fderiv` everywhere on `Euc4`. -/
lemma normalShearCyl4D_inj_and_bij {c : Euc2} {r v₀ M_d : ℝ} (hv₀ : 0 < v₀)
    (hMd : ∀ w : Euc2, ‖fderiv ℝ (v2AsmBallBump2D 0 v₀) w‖ ≤ M_d)
    {v : Euc2} (hv_bd : ‖v‖ * M_d ≤ 1 / 2) :
    Function.Injective (normalShearCyl4D c r v₀ v) ∧
    (∀ z : Euc4, Function.Bijective (fderiv ℝ (normalShearCyl4D c r v₀ v) z)) ∧
    (∀ z : Euc4, ‖(euc4ToEuc2Prod z).2‖ < v₀ →
      ‖(euc4ToEuc2Prod (normalShearCyl4D c r v₀ v z)).2‖ < v₀) := by
  have hMd_nn : 0 ≤ M_d := le_trans (norm_nonneg _) (hMd 0)
  have hlip : LipschitzWith ⟨M_d, hMd_nn⟩ (v2AsmBallBump2D 0 v₀) :=
    lipschitzWith_of_nnnorm_fderiv_le
      (fun w => (contDiff_v2AsmBallBump2D 0 v₀).differentiable (by simp) w)
      (fun w => by exact_mod_cast hMd w)
  have hinj : Function.Injective (normalShearCyl4D c r v₀ v) := by
    intro z₁ z₂ hEq
    have h1 := congrArg (fun z => (euc4ToEuc2Prod z).1) hEq
    have h2 := congrArg (fun z => (euc4ToEuc2Prod z).2) hEq
    simp only [normalShearCyl4D, cyl_fst_mk, cyl_snd_mk] at h1 h2
    set u := (euc4ToEuc2Prod z₁).1
    set w₁ := (euc4ToEuc2Prod z₁).2
    set w₂ := (euc4ToEuc2Prod z₂).2
    rw [← h1] at h2
    have hsub : w₁ - w₂ = (boxBump2D c r u * (v2AsmBallBump2D 0 v₀ w₂ - v2AsmBallBump2D 0 v₀ w₁)) • v := by
      have hsub1 : w₁ - w₂ = (boxBump2D c r u * v2AsmBallBump2D 0 v₀ w₂) • v -
          (boxBump2D c r u * v2AsmBallBump2D 0 v₀ w₁) • v := by
        apply eq_sub_of_add_eq
        calc (w₁ - w₂) + (boxBump2D c r u * v2AsmBallBump2D 0 v₀ w₁) • v
            = (w₁ + (boxBump2D c r u * v2AsmBallBump2D 0 v₀ w₁) • v) - w₂ := by abel
          _ = (w₂ + (boxBump2D c r u * v2AsmBallBump2D 0 v₀ w₂) • v) - w₂ := by rw [h2]
          _ = (boxBump2D c r u * v2AsmBallBump2D 0 v₀ w₂) • v := by abel
      rw [hsub1, ← sub_smul, ← mul_sub]
    have hbn := boxBump2D_bounds c r u
    have hdist : |v2AsmBallBump2D 0 v₀ w₂ - v2AsmBallBump2D 0 v₀ w₁| ≤ M_d * ‖w₂ - w₁‖ := by
      have h := hlip.dist_le_mul w₂ w₁
      rw [Real.dist_eq, dist_eq_norm] at h
      exact h
    have hnorm : ‖w₁ - w₂‖ ≤ (1 / 2 : ℝ) * ‖w₁ - w₂‖ := by
      calc ‖w₁ - w₂‖
          = |boxBump2D c r u * (v2AsmBallBump2D 0 v₀ w₂ - v2AsmBallBump2D 0 v₀ w₁)| * ‖v‖ := by
              rw [hsub, norm_smul, Real.norm_eq_abs]
        _ = boxBump2D c r u * |v2AsmBallBump2D 0 v₀ w₂ - v2AsmBallBump2D 0 v₀ w₁| * ‖v‖ := by
              rw [abs_mul, abs_of_nonneg hbn.1]
        _ ≤ 1 * (M_d * ‖w₂ - w₁‖) * ‖v‖ := by
              have := mul_le_mul hbn.2 hdist (abs_nonneg _) zero_le_one
              exact mul_le_mul_of_nonneg_right this (norm_nonneg v)
        _ = (‖v‖ * M_d) * ‖w₁ - w₂‖ := by rw [norm_sub_rev]; ring
        _ ≤ (1 / 2 : ℝ) * ‖w₁ - w₂‖ := mul_le_mul_of_nonneg_right hv_bd (norm_nonneg _)
    have hw_eq : w₁ = w₂ := sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith [norm_nonneg (w₁ - w₂)]))
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext h1 hw_eq)
  have hbij : ∀ z : Euc4, Function.Bijective (fderiv ℝ (normalShearCyl4D c r v₀ v) z) := fun z => by
    have hinj_d : Function.Injective (fderiv ℝ (normalShearCyl4D c r v₀ v) z) := by
      rw [injective_iff_map_eq_zero]; intro ξ hξ
      have hcd := contDiff_normalShearCyl4D c r v₀ v
      have hdiff := hcd.differentiable (by simp) z
      have hfst_eq : euc4FstCLM ∘ normalShearCyl4D c r v₀ v = euc4FstCLM := by
        ext q i; simp [normalShearCyl4D, euc4FstCLM]
      have hξ1 : (euc4ToEuc2Prod ξ).1 = 0 := by
        have hf := euc4FstCLM.hasFDerivAt.comp z hdiff.hasFDerivAt
        rw [hfst_eq] at hf
        have h0 := DFunLike.congr_fun (hf.unique euc4FstCLM.hasFDerivAt) ξ
        change euc4FstCLM (fderiv ℝ (normalShearCyl4D c r v₀ v) z ξ) = euc4FstCLM ξ at h0
        rw [hξ, map_zero] at h0
        exact h0.symm
      set u := (euc4ToEuc2Prod z).1
      set w := (euc4ToEuc2Prod z).2
      have hβd : HasFDerivAt (fun q : Euc4 => boxBump2D c r (euc4ToEuc2Prod q).1)
          ((fderiv ℝ (boxBump2D c r) u).comp euc4FstCLM) z := by
        have hEq : (boxBump2D c r ∘ euc4FstCLM) = fun q : Euc4 => boxBump2D c r (euc4ToEuc2Prod q).1 := by
          funext q; simp [euc4FstCLM]
        rw [← hEq]
        exact HasFDerivAt.comp z ((contDiff_boxBump2D c r).differentiable (by simp) (euc4FstCLM z)).hasFDerivAt
          euc4FstCLM.hasFDerivAt
      have hχd : HasFDerivAt (fun q : Euc4 => v2AsmBallBump2D 0 v₀ (euc4ToEuc2Prod q).2)
          ((fderiv ℝ (v2AsmBallBump2D 0 v₀) w).comp euc4SndCLM) z := by
        have hEq : (v2AsmBallBump2D 0 v₀ ∘ euc4SndCLM) = fun q : Euc4 => v2AsmBallBump2D 0 v₀ (euc4ToEuc2Prod q).2 := by
          funext q; simp [euc4SndCLM]
        rw [← hEq]
        exact HasFDerivAt.comp z ((contDiff_v2AsmBallBump2D 0 v₀).differentiable (by simp) (euc4SndCLM z)).hasFDerivAt
          euc4SndCLM.hasFDerivAt
      have hhsnd : HasFDerivAt (euc4SndCLM ∘ normalShearCyl4D c r v₀ v)
          (euc4SndCLM + ((boxBump2D c r u • ((fderiv ℝ (v2AsmBallBump2D 0 v₀) w).comp euc4SndCLM) +
            v2AsmBallBump2D 0 v₀ w • ((fderiv ℝ (boxBump2D c r) u).comp euc4FstCLM)).smulRight v)) z := by
        have hEq : euc4SndCLM ∘ normalShearCyl4D c r v₀ v = fun q =>
            euc4SndCLM q + (boxBump2D c r (euc4ToEuc2Prod q).1 * v2AsmBallBump2D 0 v₀ (euc4ToEuc2Prod q).2) • v := by
          ext q i; simp [normalShearCyl4D, euc4SndCLM]
        rw [hEq]
        exact euc4SndCLM.hasFDerivAt.add ((hβd.mul hχd).smul_const v)
      have hcomp := euc4SndCLM.hasFDerivAt.comp z hdiff.hasFDerivAt
      have hval := DFunLike.congr_fun (hcomp.unique hhsnd) ξ
      simp only [ContinuousLinearMap.comp_apply, hξ, map_zero, add_apply,
        ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
        show euc4FstCLM ξ = 0 from hξ1, mul_zero, add_zero] at hval
      set η := (euc4ToEuc2Prod ξ).2
      have hη_eq : η = (-(boxBump2D c r u * fderiv ℝ (v2AsmBallBump2D 0 v₀) w η)) • v := by
        have h0 : η + (boxBump2D c r u * fderiv ℝ (v2AsmBallBump2D 0 v₀) w η) • v = 0 := hval.symm
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0
      have hbn := boxBump2D_bounds c r u
      have hnorm : ‖η‖ ≤ (1 / 2 : ℝ) * ‖η‖ := by
        calc ‖η‖
            = ‖(-(boxBump2D c r u * fderiv ℝ (v2AsmBallBump2D 0 v₀) w η)) • v‖ := congrArg norm hη_eq
          _ = |-(boxBump2D c r u * fderiv ℝ (v2AsmBallBump2D 0 v₀) w η)| * ‖v‖ := by
                rw [norm_smul, Real.norm_eq_abs]
          _ = boxBump2D c r u * |fderiv ℝ (v2AsmBallBump2D 0 v₀) w η| * ‖v‖ := by
                rw [abs_neg, abs_mul, abs_of_nonneg hbn.1]
          _ ≤ 1 * (M_d * ‖η‖) * ‖v‖ := by
                have hf := (fderiv ℝ (v2AsmBallBump2D 0 v₀) w).le_opNorm η
                have hf' : |fderiv ℝ (v2AsmBallBump2D 0 v₀) w η| ≤ M_d * ‖η‖ := by
                  rw [← Real.norm_eq_abs]; exact hf.trans (mul_le_mul_of_nonneg_right (hMd w) (norm_nonneg η))
                exact mul_le_mul_of_nonneg_right (mul_le_mul hbn.2 hf' (abs_nonneg _) zero_le_one) (norm_nonneg v)
          _ = (‖v‖ * M_d) * ‖η‖ := by ring
          _ ≤ (1 / 2 : ℝ) * ‖η‖ := mul_le_mul_of_nonneg_right hv_bd (norm_nonneg _)
      have hξ2 : (euc4ToEuc2Prod ξ).2 = 0 := norm_le_zero_iff.mp (by linarith [norm_nonneg η])
      have hp0 : euc4ToEuc2Prod ξ = (0, 0) := Prod.ext hξ1 hξ2
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod ξ, hp0]
      exact map_zero euc2ProdToEuc4CLM
    exact ⟨hinj_d, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj_d⟩
  refine ⟨hinj, hbij, fun z hz => ?_⟩
  by_contra hge; push Not at hge
  set w' := (euc4ToEuc2Prod (normalShearCyl4D c r v₀ v z)).2
  let z' := euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, w')
  have h1 : normalShearCyl4D c r v₀ v z' = z' :=
    normalShearCyl4D_eq_id_of_w c r hv₀ v (by simpa [z', cyl_snd_mk] using hge)
  have h2 : normalShearCyl4D c r v₀ v z = z' := by
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod (normalShearCyl4D c r v₀ v z)]
    exact congrArg euc2ProdToEuc4 (Prod.ext (by simp [normalShearCyl4D]) rfl)
  have hzz := hinj (h2.trans h1.symm)
  have : (euc4ToEuc2Prod z).2 = w' := by simpa [z', cyl_snd_mk] using congrArg (fun q => (euc4ToEuc2Prod q).2) hzz
  rw [this] at hz; linarith

private lemma normalShearCyl4D_handle {c : Euc2} {r v₀ M_d : ℝ} (hv₀ : 0 < v₀)
    (hMd : ∀ w : Euc2, ‖fderiv ℝ (v2AsmBallBump2D 0 v₀) w‖ ≤ M_d)
    {v : Euc2} (hv_bd : ‖v‖ * M_d ≤ 1 / 2) (hv₀_le : v₀ ≤ 1) (p : StandardHandle) :
    ∃ q : StandardHandle,
      normalShearCyl4D c r v₀ v (handleToEuc4 p) = handleToEuc4 q ∧ q.1 = p.1 ∧
      (‖(p.2 : Euc2)‖ < v₀ → ‖(q.2 : Euc2)‖ < v₀) := by
  have hlt_all := (normalShearCyl4D_inj_and_bij (c := c) (r := r) hv₀ hMd hv_bd).2.2
  let w' := (euc4ToEuc2Prod (normalShearCyl4D c r v₀ v (handleToEuc4 p))).2
  have hw'_le : ‖w'‖ ≤ 1 := by
    by_cases hw : ‖(p.2 : Euc2)‖ < v₀
    · exact (hlt_all (handleToEuc4 p) (by rw [euc4ToEuc2Prod_handleToEuc4]; exact hw)).le.trans hv₀_le
    · have hid := normalShearCyl4D_eq_id_of_w c r hv₀ v
        (by rw [euc4ToEuc2Prod_handleToEuc4]; exact not_lt.mp hw)
      have hw'_eq : w' = p.2.1 := by dsimp only [w']; rw [hid, euc4ToEuc2Prod_handleToEuc4]
      rw [hw'_eq]; exact mem_closedBall_zero_iff.mp p.2.2
  refine ⟨(p.1, ⟨w', mem_closedBall_zero_iff.mpr hw'_le⟩), ?_, rfl, fun hw =>
    hlt_all (handleToEuc4 p) (by rw [euc4ToEuc2Prod_handleToEuc4]; exact hw)⟩
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod (normalShearCyl4D c r v₀ v (handleToEuc4 p))]
  change euc2ProdToEuc4 _ = euc2ProdToEuc4 (p.1.1, w')
  congr 1; apply Prod.ext
  · unfold normalShearCyl4D; rw [cyl_fst_mk, euc4ToEuc2Prod_handleToEuc4]
  · rfl

/-- Applies `normalShearCyl4D c r v₀ v` to a `SmoothCap4D b`, returning a `SmoothCap4D b`
that fixes EVERY parameter outside `ball c (3*r/4) × ball 0 v₀` identically and maps
that 4D cylinder into itself! -/
def SmoothCap4D.normalShearCyl {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    {c : Euc2} {r v₀ M_d : ℝ} (hr : 0 < r) (hv₀ : 0 < v₀) (hcr : ‖c‖ + r < 1)
    (hMd : ∀ w : Euc2, ‖fderiv ℝ (v2AsmBallBump2D 0 v₀) w‖ ≤ M_d)
    {v : Euc2} (hv_bd : ‖v‖ * M_d ≤ 1 / 2) (hv₀_le : v₀ ≤ 1) : SmoothCap4D b where
  disc :=
    { framing := ⟨fun p => D.disc.extMap (normalShearCyl4D c r v₀ v (handleToEuc4 p)),
        D.disc.contMDiff_extMap.continuous.comp
          ((contDiff_normalShearCyl4D c r v₀ v).continuous.comp isEmbedding_handleToEuc4.continuous)⟩
      agrees_boundary := fun p => by
        change D.disc.extMap (normalShearCyl4D c r v₀ v (handleToEuc4 p.1)) = b.map p
        have hout : (euc4ToEuc2Prod (handleToEuc4 p.1)).1 ∉ Metric.ball c (3 * r / 4) := by
          simp only [handleToEuc4, cyl_fst_mk, Metric.mem_ball, dist_eq_norm, not_lt]
          have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
          have htri := norm_sub_norm_le (p.1.1 : Euc2) c
          linarith
        rw [normalShearCyl4D_eq_id_of_u hr v₀ v hout, D.disc.extMap_eq, D.disc.agrees_boundary]
      disjoint_K := by
        rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
        obtain ⟨q, hq, _, _⟩ := normalShearCyl4D_handle (c := c) (r := r) hv₀ hMd hv_bd hv₀_le p
        change D.disc.extMap (normalShearCyl4D c r v₀ v (handleToEuc4 p)) ∈ K at hK
        rw [hq, D.disc.extMap_eq] at hK
        exact Set.disjoint_left.mp D.disc.disjoint_K ⟨q, rfl⟩ hK
      locally_injective := fun p => by
        have hT_inj := (normalShearCyl4D_inj_and_bij (c := c) (r := r) hv₀ hMd hv_bd).1
        let mapH : StandardHandle → StandardHandle :=
          fun a => (normalShearCyl4D_handle (c := c) (r := r) hv₀ hMd hv_bd hv₀_le a).choose
        have hmapH_eq : ∀ a, handleToEuc4 (mapH a) = normalShearCyl4D c r v₀ v (handleToEuc4 a) :=
          fun a => (normalShearCyl4D_handle (c := c) (r := r) hv₀ hMd hv_bd hv₀_le a).choose_spec.1.symm
        have hmapH_cont : Continuous mapH := by
          rw [isEmbedding_handleToEuc4.continuous_iff]
          have : handleToEuc4 ∘ mapH = normalShearCyl4D c r v₀ v ∘ handleToEuc4 := funext hmapH_eq
          rw [this]; exact (contDiff_normalShearCyl4D c r v₀ v).continuous.comp isEmbedding_handleToEuc4.continuous
        obtain ⟨U, hU, hinj⟩ := D.disc.locally_injective (mapH p)
        refine ⟨mapH ⁻¹' U, hmapH_cont.continuousAt.preimage_mem_nhds hU, fun a₁ ha₁ a₂ ha₂ hEq => ?_⟩
        change D.disc.extMap (normalShearCyl4D c r v₀ v (handleToEuc4 a₁)) =
          D.disc.extMap (normalShearCyl4D c r v₀ v (handleToEuc4 a₂)) at hEq
        rw [← hmapH_eq a₁, ← hmapH_eq a₂, D.disc.extMap_eq, D.disc.extMap_eq] at hEq
        exact isEmbedding_handleToEuc4.injective (hT_inj
          ((hmapH_eq a₁).symm.trans ((congrArg handleToEuc4 (hinj ha₁ ha₂ hEq)).trans (hmapH_eq a₂))))
      extMap := D.disc.extMap ∘ normalShearCyl4D c r v₀ v
      contMDiff_extMap := D.disc.contMDiff_extMap.comp (contDiff_normalShearCyl4D c r v₀ v).contMDiff
      extMap_eq := fun _ => rfl }
  bij_fderiv := fun p => by
    let z := handleToEuc4 p
    obtain ⟨q, hq, _, _⟩ := normalShearCyl4D_handle (c := c) (r := r) hv₀ hMd hv_bd hv₀_le p
    have hT_bij := (normalShearCyl4D_inj_and_bij (c := c) (r := r) hv₀ hMd hv_bd).2.1 z
    have hD_diff : DifferentiableAt ℝ
        (chartAt Euc4 (D.disc.extMap (normalShearCyl4D c r v₀ v z)) ∘ D.disc.extMap)
        (normalShearCyl4D c r v₀ v z) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp _
          D.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ
      ((chartAt Euc4 (D.disc.extMap (normalShearCyl4D c r v₀ v z)) ∘ D.disc.extMap) ∘
        normalShearCyl4D c r v₀ v) z)
    rw [fderiv_comp z hD_diff ((contDiff_normalShearCyl4D c r v₀ v).differentiable (by simp) z)]
    have hbijD : Function.Bijective (fderiv ℝ
        (chartAt Euc4 (D.disc.extMap (normalShearCyl4D c r v₀ v z)) ∘ D.disc.extMap)
        (normalShearCyl4D c r v₀ v z)) := by
      rw [hq]; exact D.bij_fderiv q
    exact hbijD.comp hT_bij
  open_disj_bdy := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hb
    obtain ⟨q, hq, hq1, _⟩ := normalShearCyl4D_handle (c := c) (r := r) hv₀ hMd hv_bd hv₀_le p
    change D.disc.extMap (normalShearCyl4D c r v₀ v (handleToEuc4 p)) ∈ Set.range b.map at hb
    rw [hq, D.disc.extMap_eq] at hb
    have hq_mem : (q.1 : Euc2) ∈ OpenD2 := by rw [hq1]; exact hp
    exact Set.disjoint_left.mp D.open_disj_bdy ⟨q, hq_mem, rfl⟩ hb

lemma SmoothCap4D.normalShearCyl_extMap {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    {c : Euc2} {r v₀ M_d : ℝ} (hr : 0 < r) (hv₀ : 0 < v₀) (hcr : ‖c‖ + r < 1)
    (hMd : ∀ w : Euc2, ‖fderiv ℝ (v2AsmBallBump2D 0 v₀) w‖ ≤ M_d)
    {v : Euc2} (hv_bd : ‖v‖ * M_d ≤ 1 / 2) (hv₀_le : v₀ ≤ 1) (z : Euc4) :
    (D.normalShearCyl hr hv₀ hcr hMd hv_bd hv₀_le).disc.extMap z =
      D.disc.extMap (normalShearCyl4D c r v₀ v z) := rfl

lemma SmoothCap4D.normalShearCyl_coreMap {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    {c : Euc2} {r v₀ M_d : ℝ} (hr : 0 < r) (hv₀ : 0 < v₀) (hcr : ‖c‖ + r < 1)
    (hMd : ∀ w : Euc2, ‖fderiv ℝ (v2AsmBallBump2D 0 v₀) w‖ ≤ M_d)
    {v : Euc2} (hv_bd : ‖v‖ * M_d ≤ 1 / 2) (hv₀_le : v₀ ≤ 1) (u : Euc2) :
    discCoreMap4D (D.normalShearCyl hr hv₀ hcr hMd hv_bd hv₀_le).disc u =
      D.disc.extMap (normalShear4D c r v (euc2ProdToEuc4 (u, 0))) := by
  change D.disc.extMap (normalShearCyl4D c r v₀ v (euc2ProdToEuc4 (u, 0))) = _
  rw [normalShearCyl4D_core c r hv₀ v u]

lemma SmoothCap4D.normalShearCyl_eq_outside {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    {c : Euc2} {r v₀ M_d : ℝ} (hr : 0 < r) (hv₀ : 0 < v₀) (hcr : ‖c‖ + r < 1)
    (hMd : ∀ w : Euc2, ‖fderiv ℝ (v2AsmBallBump2D 0 v₀) w‖ ≤ M_d)
    {v : Euc2} (hv_bd : ‖v‖ * M_d ≤ 1 / 2) (hv₀_le : v₀ ≤ 1) (p : StandardHandle)
    (hout : 3 * r / 4 ≤ ‖(p.1 : Euc2) - c‖ ∨ v₀ ≤ ‖(p.2 : Euc2)‖) :
    (D.normalShearCyl hr hv₀ hcr hMd hv_bd hv₀_le).disc.framing p = D.disc.framing p := by
  change D.disc.extMap (normalShearCyl4D c r v₀ v (handleToEuc4 p)) = D.disc.framing p
  rcases hout with hu | hw
  · rw [normalShearCyl4D_eq_id_of_u hr v₀ v (by simp [handleToEuc4, Metric.mem_ball, dist_eq_norm, hu]),
      D.disc.extMap_eq]
  · rw [normalShearCyl4D_eq_id_of_w c r hv₀ v (by simpa [handleToEuc4, cyl_snd_mk] using hw),
      D.disc.extMap_eq]

lemma SmoothCap4D.normalShearCyl_mem_cyl {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    {c : Euc2} {r v₀ M_d : ℝ} (hr : 0 < r) (hv₀ : 0 < v₀) (hcr : ‖c‖ + r < 1)
    (hMd : ∀ w : Euc2, ‖fderiv ℝ (v2AsmBallBump2D 0 v₀) w‖ ≤ M_d)
    {v : Euc2} (hv_bd : ‖v‖ * M_d ≤ 1 / 2) (hv₀_le : v₀ ≤ 1) (p : StandardHandle)
    (hu : ‖(p.1 : Euc2) - c‖ < r) (hw : ‖(p.2 : Euc2)‖ < v₀) :
    (D.normalShearCyl hr hv₀ hcr hMd hv_bd hv₀_le).disc.framing p ∈
      D.disc.framing '' {q : StandardHandle | ‖(q.1 : Euc2) - c‖ < r ∧ ‖(q.2 : Euc2)‖ < v₀} := by
  have hlt := (normalShearCyl4D_inj_and_bij (c := c) (r := r) hv₀ hMd hv_bd).2.2 (handleToEuc4 p)
    (by simpa [handleToEuc4, cyl_snd_mk] using hw)
  set w' := (euc4ToEuc2Prod (normalShearCyl4D c r v₀ v (handleToEuc4 p))).2
  refine ⟨(p.1, ⟨w', mem_closedBall_zero_iff.mpr (hlt.le.trans hv₀_le)⟩), ⟨hu, hlt⟩, ?_⟩
  change D.disc.framing _ = D.disc.extMap (normalShearCyl4D c r v₀ v (handleToEuc4 p))
  rw [← D.disc.extMap_eq]
  congr 1

/-! ### 4. Multi-Cylinder `w`-Cutoff Transversality & Finite-Point Avoidance -/

set_option maxHeartbeats 1200000 in
private lemma bridge_localCyl_tr_of_reg {K : Set M} {b : FramedDiskBoundary M K}
    (D : SmoothCap4D b) {c : Euc2} {r v₀ M_d : ℝ} (hr : 0 < r) (hv₀ : 0 < v₀) (hcr : ‖c‖ + r < 1)
    (hMd : ∀ w : Euc2, ‖fderiv ℝ (v2AsmBallBump2D 0 v₀) w‖ ≤ M_d)
    {v : Euc2} (hv_bd : ‖v‖ * M_d ≤ 1 / 2) (hv₀_le : v₀ ≤ 1)
    {W_a : Set Euc4} {inv_a : M → Euc4}
    (hWa_open : IsOpen W_a) (hFWa_open : IsOpen (D.disc.extMap '' W_a))
    (hinva_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_a (D.disc.extMap '' W_a))
    (hleft_a : ∀ z ∈ W_a, inv_a (D.disc.extMap z) = z)
    {x : Euc2} (hx : x ∈ Metric.closedBall c (r / 6)) (hzx_Wa : euc2ProdToEuc4 (x, v) ∈ W_a)
    {β : Euc2 → M} {Uβ : Set Euc2} (hUβ : IsOpen Uβ)
    (hβ_cd : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ β Uβ) {y : Euc2} (hy : y ∈ Uβ)
    (hreg : β y ∈ D.disc.extMap '' W_a → (euc4ToEuc2Prod (inv_a (β y))).2 = v →
      LinearMap.det (fderiv ℝ (fun w => (euc4ToEuc2Prod (inv_a (β w))).2) y).toLinearMap ≠ 0) :
    IsManifoldTransverseAt 4 (discCoreMap4D (D.normalShearCyl hr hv₀ hcr hMd hv_bd hv₀_le).disc) β x y := by
  intro hhit
  let D' := D.normalShearCyl hr hv₀ hcr hMd hv_bd hv₀_le
  have hxb : ‖x - c‖ ≤ r / 6 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hbx1 : boxBump2D c r x = 1 := boxBump2D_eq_one_on_core hr hxb
  have hhit' : D.disc.extMap (euc2ProdToEuc4 (x, v)) = β y := by
    have h0 : discCoreMap4D D'.disc x = β y := hhit
    rw [D.normalShearCyl_coreMap] at h0
    simpa [normalShear4D, cyl_fst_mk, cyl_snd_mk, hbx1] using h0
  have hβy_in : β y ∈ D.disc.extMap '' W_a := ⟨euc2ProdToEuc4 (x, v), hzx_Wa, hhit'⟩
  have hinv_v : (euc4ToEuc2Prod (inv_a (β y))).2 = v := by
    rw [← hhit', hleft_a _ hzx_Wa, cyl_snd_mk]
  have hg_surj : Function.Surjective (fderiv ℝ (fun w => (euc4ToEuc2Prod (inv_a (β w))).2) y) :=
    (det_ne_zero_iff_surjective _).mp (hreg hβy_in hinv_v)
  let e := chartAt Euc4 (discCoreMap4D D'.disc x)
  have hinv_diff : DifferentiableAt ℝ (inv_a ∘ e.symm) (e (β y)) :=
    (contMDiffAt_iff_contDiffAt.mp
      ((hinva_cd.contMDiffAt (hFWa_open.mem_nhds (by
        rw [e.left_inv (hhit ▸ mem_chart_source Euc4 _)]; exact hβy_in))).comp _
        ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_target.mem_nhds (e.map_source (hhit ▸ mem_chart_source Euc4 _)))))).differentiableAt (by simp)
  have hF_diff : DifferentiableAt ℝ (e ∘ D.disc.extMap) (euc2ProdToEuc4 (x, v)) :=
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e.open_source.mem_nhds (by rw [hhit', ← hhit]; exact mem_chart_source Euc4 _))).comp _
        D.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
  let L : Euc4 →L[ℝ] Euc4 := fderiv ℝ (inv_a ∘ e.symm) (e (β y))
  have hL_bij : Function.Bijective L := by
    have hev : (inv_a ∘ e.symm) ∘ (e ∘ D.disc.extMap) =ᶠ[𝓝 (euc2ProdToEuc4 (x, v))] id := by
      have hopen := D.disc.contMDiff_extMap.continuous.continuousOn.isOpen_inter_preimage hWa_open e.open_source
      filter_upwards [hopen.mem_nhds ⟨hzx_Wa, by
        change D.disc.extMap _ ∈ e.source; rw [hhit', ← hhit]; exact mem_chart_source Euc4 _⟩] with z hz
      simp only [Function.comp_apply, id_eq]; rw [e.left_inv hz.2, hleft_a z hz.1]
    have h1 : HasFDerivAt (inv_a ∘ e.symm) L ((e ∘ D.disc.extMap) (euc2ProdToEuc4 (x, v))) := by
      change HasFDerivAt _ _ (e (D.disc.extMap (euc2ProdToEuc4 (x, v)))); rw [hhit']; exact hinv_diff.hasFDerivAt
    have hcomp_id := ((h1.comp (euc2ProdToEuc4 (x, v)) hF_diff.hasFDerivAt).congr_of_eventuallyEq hev.symm).unique
      (hasFDerivAt_id _)
    have hsurj : Function.Surjective L := fun z =>
      ⟨fderiv ℝ (e ∘ D.disc.extMap) (euc2ProdToEuc4 (x, v)) z, by
        simpa using congrArg (fun T : Euc4 →L[ℝ] Euc4 => T z) hcomp_id⟩
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩
  have hβ_diff : DifferentiableAt ℝ (e ∘ β) y :=
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e.open_source.mem_nhds (hhit ▸ mem_chart_source Euc4 _))).comp y
        (hβ_cd.contMDiffAt (hUβ.mem_nhds hy)))).differentiableAt (by simp)
  have hα_diff : DifferentiableAt ℝ (e ∘ discCoreMap4D D'.disc) x :=
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp x
        ((bridge_sym_contMDiffOn_coreMap D'.disc).contMDiffAt (isOpen_univ.mem_nhds trivial)))).differentiableAt (by simp)
  have hbox_fd : fderiv ℝ (boxBump2D c r) x = 0 := by
    have hmax : IsLocalMax (boxBump2D c r) x :=
      Filter.Eventually.of_forall fun u => (boxBump2D_bounds c r u).2.trans_eq hbx1.symm
    exact hmax.fderiv_eq_zero
  have hLα : L.comp (fderiv ℝ (e ∘ discCoreMap4D D'.disc) x) =
      euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ Euc2 Euc2) := by
    have hev : (inv_a ∘ e.symm) ∘ (e ∘ discCoreMap4D D'.disc) =ᶠ[𝓝 x]
        fun u => euc2ProdToEuc4 (u, boxBump2D c r u • v) := by
      have hopen1 : IsOpen ((fun u : Euc2 => euc2ProdToEuc4 (u, boxBump2D c r u • v)) ⁻¹' W_a) :=
        hWa_open.preimage (euc2ProdToEuc4CLM.continuous.comp
          (continuous_id.prodMk ((contDiff_boxBump2D c r).continuous.smul continuous_const)))
      have hopen2 : IsOpen (discCoreMap4D D'.disc ⁻¹' e.source) :=
        e.open_source.preimage (D'.disc.contMDiff_extMap.continuous.comp
          (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)))
      filter_upwards [(hopen1.inter hopen2).mem_nhds ⟨by simpa [hbx1] using hzx_Wa, mem_chart_source Euc4 _⟩] with u hu
      dsimp only [Function.comp_apply]
      rw [e.left_inv hu.2, D.normalShearCyl_coreMap]
      simp only [normalShear4D, cyl_fst_mk, cyl_snd_mk, zero_add]
      exact hleft_a _ hu.1
    have h1 : HasFDerivAt (inv_a ∘ e.symm) L ((e ∘ discCoreMap4D D'.disc) x) := by
      change HasFDerivAt _ _ (e (discCoreMap4D D'.disc x)); rw [hhit]; exact hinv_diff.hasFDerivAt
    have h2 : HasFDerivAt (fun u : Euc2 => boxBump2D c r u • v) (0 : Euc2 →L[ℝ] Euc2) x := by
      have h := ((contDiff_boxBump2D c r).differentiable (by simp) x).hasFDerivAt.smul_const v
      rwa [hbox_fd, ContinuousLinearMap.zero_smulRight] at h
    have hp : HasFDerivAt (fun u : Euc2 => (u, boxBump2D c r u • v))
        (ContinuousLinearMap.inl ℝ Euc2 Euc2) x :=
      ((hasFDerivAt_id x).prodMk h2).congr_fderiv (by ext u <;> simp)
    exact ((h1.comp x hα_diff.hasFDerivAt).congr_of_eventuallyEq hev.symm).unique
      (euc2ProdToEuc4CLM.hasFDerivAt.comp x hp)
  have hLβ : euc4SndCLM.comp (L.comp (fderiv ℝ (e ∘ β) y)) =
      fderiv ℝ (fun w => (euc4ToEuc2Prod (inv_a (β w))).2) y := by
    have hev : (euc4SndCLM ∘ (inv_a ∘ e.symm)) ∘ (e ∘ β) =ᶠ[𝓝 y]
        fun w => (euc4ToEuc2Prod (inv_a (β w))).2 := by
      have hopen := hβ_cd.continuousOn.isOpen_inter_preimage hUβ e.open_source
      filter_upwards [hopen.mem_nhds ⟨hy, by change β y ∈ e.source; rw [← hhit]; exact mem_chart_source Euc4 _⟩] with w hw
      simp only [Function.comp_apply, e.left_inv hw.2]; rfl
    exact (((euc4SndCLM.hasFDerivAt.comp (e (β y)) hinv_diff.hasFDerivAt).comp y hβ_diff.hasFDerivAt).congr_of_eventuallyEq
      hev.symm).fderiv.symm
  rw [eq_top_iff]; intro w _
  obtain ⟨u₂, hu₂⟩ := hg_surj (euc4SndCLM (L w))
  let u₁ : Euc2 := euc4FstCLM (L w - L (fderiv ℝ (e ∘ β) y u₂))
  have hLw : L w = L (fderiv ℝ (e ∘ discCoreMap4D D'.disc) x u₁ + fderiv ℝ (e ∘ β) y u₂) := by
    rw [map_add]
    have ha : L (fderiv ℝ (e ∘ discCoreMap4D D'.disc) x u₁) = euc2ProdToEuc4 (u₁, 0) :=
      DFunLike.congr_fun hLα u₁
    have hb : euc4SndCLM (L (fderiv ℝ (e ∘ β) y u₂)) = euc4SndCLM (L w) := by
      have := DFunLike.congr_fun hLβ u₂
      simpa [ContinuousLinearMap.comp_apply, hu₂] using this
    rw [ha, ← euc2ProdToEuc4_euc4ToEuc2Prod (L w),
      ← euc2ProdToEuc4_euc4ToEuc2Prod (L (fderiv ℝ (e ∘ β) y u₂))]
    change euc2ProdToEuc4CLM _ = euc2ProdToEuc4CLM _ + euc2ProdToEuc4CLM _
    rw [← map_add]; congr 1
    apply Prod.ext
    · dsimp only [Prod.fst_add, u₁]
      change (euc4ToEuc2Prod (L w)).1 = euc4FstCLM (L w - L (fderiv ℝ (e ∘ β) y u₂)) +
        (euc4ToEuc2Prod (L (fderiv ℝ (e ∘ β) y u₂))).1
      rw [map_sub]; change (euc4ToEuc2Prod (L w)).1 =
        ((euc4ToEuc2Prod (L w)).1 - (euc4ToEuc2Prod (L (fderiv ℝ (e ∘ β) y u₂))).1) +
        (euc4ToEuc2Prod (L (fderiv ℝ (e ∘ β) y u₂))).1
      abel
    · change (euc4ToEuc2Prod (L w)).2 = 0 + (euc4ToEuc2Prod (L (fderiv ℝ (e ∘ β) y u₂))).2
      rw [zero_add]; exact hb.symm
  rw [hL_bij.1 hLw]
  exact Submodule.add_mem_sup ⟨u₁, rfl⟩ ⟨u₂, rfl⟩

set_option maxHeartbeats 1600000 in
/-- **Multi-Cylinder `w`-Cutoff Self-Transversality, External Transversality, & Point Avoidance
(`bridge_localCyl_perturb_transverse`)**:
Given `D : SmoothCap4D b` with pairwise-disjoint 4D cylinders `(c i, r i, v i)` (`v i ≤ 1`) such that
`D.disc.core` is **injective** on each `closedBall (c i) (r i)` and self-transverse outside
`⋃ i, ball (c i) (r i / 6)`, applies ONE `normalShearCyl` per cylinder (never leaving
`D.disc.framing '' {‖q.1 - c i‖ < r i ∧ ‖q.2‖ < v i}`!) to produce `D' : SmoothCap4D b` that:
1. Fixes EVERY parameter `p` outside `⋃ i, {‖p.1 - c i‖ < 3 * r i / 4 ∧ ‖p.2‖ < v i}` identically,
2. Maps every `p` in cylinder `i` into `D.disc.framing '' {‖q.1 - c i‖ < r i ∧ ‖q.2‖ < v i}`,
3. Is **globally self-transverse** everywhere on `ClosedD2`,
4. Is transverse to every external sheet `E_ext l` on `KE l` (at every `x ∈ ClosedD2` if `D` was
   already transverse to `E_ext l` outside `⋃ i, ball (c i) (r i / 6)`), and
5. Avoids every point of finite `P_pts` on `⋃ i, closedBall (c i) (r i / 6)` (and everywhere on
   `ClosedD2` if `D` already avoided `P_pts` outside `⋃ i, ball (c i) (r i / 6)`)! -/
theorem bridge_localCyl_perturb_transverse
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    {m : ℕ} (c : Fin m → Euc2) (r v_lim : Fin m → ℝ)
    (hr0 : ∀ i, 0 < r i) (hv0 : ∀ i, 0 < v_lim i) (_hv1 : ∀ i, v_lim i ≤ 1)
    (hc_in : ∀ i, ‖c i‖ + r i < 1)
    (hc_disj : Pairwise fun i j => r i + r j < ‖c i - c j‖)
    (hD_inj : ∀ i, InjOn (discCoreMap4D D.disc) (Metric.closedBall (c i) (r i)))
    (hD_out_tr : ∀ x y : ClosedD2, x ≠ y →
      (∀ i, r i / 6 ≤ ‖(x : Euc2) - c i‖) → (∀ i, r i / 6 ≤ ‖(y : Euc2) - c i‖) →
      IsManifoldTransverseAt 4 (discCoreMap4D D.disc) (discCoreMap4D D.disc) x.1 y.1)
    {L : ℕ} {E_ext : Fin L → Euc2 → M} {KE UE : Fin L → Set Euc2}
    (hKE_cpt : ∀ l, IsCompact (KE l)) (hUE_open : ∀ l, IsOpen (UE l)) (hKE_sub : ∀ l, KE l ⊆ UE l)
    (hE_cd : ∀ l, ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (E_ext l) (UE l))
    (hD_out_E : ∀ l (x : ClosedD2) (y : Euc2),
      (∀ i, r i / 6 ≤ ‖(x : Euc2) - c i‖) → y ∈ KE l →
      IsManifoldTransverseAt 4 (discCoreMap4D D.disc) (E_ext l) x.1 y)
    {P_pts : Set M} (hP_fin : P_pts.Finite)
    (hD_out_P : ∀ x : ClosedD2, (∀ i, r i / 6 ≤ ‖(x : Euc2) - c i‖) → D.disc.core x ∉ P_pts) :
    ∃ D' : SmoothCap4D b,
      (∀ p : StandardHandle,
        (∀ i : Fin m, 3 * r i / 4 ≤ ‖(p.1 : Euc2) - c i‖ ∨ v_lim i ≤ ‖(p.2 : Euc2)‖) →
        D'.disc.framing p = D.disc.framing p) ∧
      (∀ (i : Fin m) (p : StandardHandle),
        ‖(p.1 : Euc2) - c i‖ < r i → ‖(p.2 : Euc2)‖ < v_lim i →
        D'.disc.framing p ∈ D.disc.framing '' {q : StandardHandle | ‖(q.1 : Euc2) - c i‖ < r i ∧ ‖(q.2 : Euc2)‖ < v_lim i}) ∧
      (∀ x y : ClosedD2, x ≠ y →
        IsManifoldTransverseAt 4 (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) x.1 y.1) ∧
      (∀ l (x : ClosedD2) (y : Euc2), y ∈ KE l →
        IsManifoldTransverseAt 4 (discCoreMap4D D'.disc) (E_ext l) x.1 y) ∧
      Disjoint (Set.range D'.disc.core) P_pts := by
  classical
  have hcb_sub : ∀ i : Fin m, Metric.closedBall (c i) (r i) ⊆ ClosedD2 := fun i u hu => by
    rw [mem_closedBall_zero_iff]
    have h1 : ‖u - c i‖ ≤ r i := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have htri := norm_add_le (c i) (u - c i)
    rw [add_sub_cancel] at htri; linarith [hc_in i]
  have hball_sep : ∀ {i j : Fin m}, i ≠ j → ∀ {u : Euc2}, ‖u - c i‖ ≤ r i → r j < ‖u - c j‖ := fun {i j} hne u hu => by
    have hsep := hc_disj hne
    have htri : ‖c i - c j‖ ≤ ‖u - c i‖ + ‖u - c j‖ := by
      have h1 : c i - c j = -(u - c i) + (u - c j) := by abel
      rw [h1]; exact (norm_add_le _ _).trans (by rw [norm_neg])
    linarith
  have hind : ∀ k : ℕ, k ≤ m →
      ∃ Dk : SmoothCap4D b,
        (∀ p : StandardHandle,
          (∀ i : Fin m, i.1 < k → 3 * r i / 4 ≤ ‖(p.1 : Euc2) - c i‖ ∨ v_lim i ≤ ‖(p.2 : Euc2)‖) →
          Dk.disc.framing p = D.disc.framing p) ∧
        (∀ i : Fin m, k ≤ i.1 → ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1 - c i‖ ≤ r i →
          Dk.disc.extMap z = D.disc.extMap z) ∧
        (∀ (i : Fin m) (p : StandardHandle),
          ‖(p.1 : Euc2) - c i‖ < r i → ‖(p.2 : Euc2)‖ < v_lim i →
          Dk.disc.framing p ∈ D.disc.framing '' {q : StandardHandle | ‖(q.1 : Euc2) - c i‖ < r i ∧ ‖(q.2 : Euc2)‖ < v_lim i}) ∧
        (∀ i : Fin m, InjOn (discCoreMap4D Dk.disc) (Metric.closedBall (c i) (r i))) ∧
        (∀ x y : ClosedD2, x ≠ y →
          ((∃ i : Fin m, i.1 < k ∧ ‖(x : Euc2) - c i‖ ≤ r i / 6) ∨ (∀ i, r i / 6 ≤ ‖(x : Euc2) - c i‖)) →
          ((∃ i : Fin m, i.1 < k ∧ ‖(y : Euc2) - c i‖ ≤ r i / 6) ∨ (∀ i, r i / 6 ≤ ‖(y : Euc2) - c i‖)) →
          IsManifoldTransverseAt 4 (discCoreMap4D Dk.disc) (discCoreMap4D Dk.disc) x.1 y.1) ∧
        (∀ l (x : ClosedD2) (y : Euc2),
          ((∃ i : Fin m, i.1 < k ∧ ‖(x : Euc2) - c i‖ ≤ r i / 6) ∨ (∀ i, r i / 6 ≤ ‖(x : Euc2) - c i‖)) →
          y ∈ KE l → IsManifoldTransverseAt 4 (discCoreMap4D Dk.disc) (E_ext l) x.1 y) ∧
        (∀ x : ClosedD2,
          ((∃ i : Fin m, i.1 < k ∧ ‖(x : Euc2) - c i‖ ≤ r i / 6) ∨ (∀ i, r i / 6 ≤ ‖(x : Euc2) - c i‖)) →
          Dk.disc.core x ∉ P_pts) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨D, fun _ _ => rfl, fun _ _ _ _ => rfl, fun i p h1 h2 => ⟨p, ⟨h1, h2⟩, rfl⟩, hD_inj,
        fun x y hxy hx hy => hD_out_tr x y hxy (hx.resolve_left (by simp)) (hy.resolve_left (by simp)),
        fun l x y hx hy => hD_out_E l x y (hx.resolve_left (by simp)) hy,
        fun x hx => hD_out_P x (hx.resolve_left (by simp))⟩
    | succ k ih =>
      intro hkm
      obtain ⟨Dk, hDk_out, hDk_rem, hDk_cyl, hDk_inj, hDk_trS, hDk_trE, hDk_P⟩ := ih (Nat.le_of_succ_le hkm)
      let i₀ : Fin m := ⟨k, hkm⟩
      obtain ⟨v_e, W_a, inv_a, hve0, hve1, hWa_open, hFWa_open, hWa_cov, hinva_cd, hleft_a, _⟩ :=
        bridge_sym_openEmb_of_core_injOn Dk (isCompact_closedBall (c i₀) (r i₀)) (hcb_sub i₀) (hDk_inj i₀)
      let v₀ : ℝ := min v_e (v_lim i₀)
      have hv₀_pos : 0 < v₀ := lt_min hve0 (hv0 i₀)
      have hv₀_le_ve : v₀ ≤ v_e := min_le_left _ _
      have hv₀_le_lim : v₀ ≤ v_lim i₀ := min_le_right _ _
      have hv₀_le1 : v₀ ≤ 1 := hv₀_le_ve.trans hve1
      obtain ⟨M_d, hMd_pos, hMd⟩ := exists_v2AsmBallBump2D_deriv_bound hv₀_pos
      let K_done : Set Euc2 :=
        (⋃ j : {j : Fin m // j.1 < k}, Metric.closedBall (c j.1) (r j.1 / 6)) ∪
        (ClosedD2 ∩ ⋂ j : Fin m, {u : Euc2 | r j / 6 ≤ ‖u - c j‖})
      have hKdone_cpt : IsCompact K_done :=
        (isCompact_iUnion fun _ => isCompact_closedBall _ _).union
          ((isCompact_closedBall _ _).inter_right (isClosed_iInter fun j =>
            isClosed_le continuous_const (continuous_id.sub continuous_const).norm))
      have hKdone_iff : ∀ x : ClosedD2, x.1 ∈ K_done ↔
          (∃ i : Fin m, i.1 < k ∧ ‖(x : Euc2) - c i‖ ≤ r i / 6) ∨ (∀ i, r i / 6 ≤ ‖(x : Euc2) - c i‖) := fun x => by
        simp only [K_done, mem_union, mem_iUnion, Metric.mem_closedBall, dist_eq_norm, Subtype.exists,
          mem_inter_iff, mem_iInter, mem_ofPred_eq, x.2, true_and, exists_prop]
      let K_d_in : Set Euc2 := K_done ∩ Metric.closedBall (c i₀) (7 * r i₀ / 8)
      let K_d_out : Set Euc2 := K_done ∩ (Metric.ball (c i₀) (15 * r i₀ / 16))ᶜ
      have hKdin_cpt : IsCompact K_d_in := hKdone_cpt.inter_right isClosed_closedBall
      have hKdout_cpt : IsCompact K_d_out := hKdone_cpt.inter_right Metric.isOpen_ball.isClosed_compl
      have hKdin_sub : K_d_in ⊆ ClosedD2 := fun u hu =>
        hcb_sub i₀ (Metric.closedBall_subset_closedBall (by linarith [hr0 i₀]) hu.2)
      have hKdout_sub : K_d_out ⊆ ClosedD2 := fun u hu => by
        rcases hu.1 with h1 | h2
        · rcases mem_iUnion.mp h1 with ⟨⟨j, _⟩, hj⟩
          exact hcb_sub j (Metric.closedBall_subset_closedBall (by linarith [hr0 j]) hj)
        · exact h2.1
      have htrS_old : ∀ x ∈ K_d_in, ∀ y ∈ K_d_out,
          IsManifoldTransverseAt 4 (discCoreMap4D Dk.disc) (discCoreMap4D Dk.disc) x y := fun x hx y hy => by
        have hxy : x ≠ y := by
          intro hEq; subst hEq
          have h1 : ‖x - c i₀‖ ≤ 7 * r i₀ / 8 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx.2
          have h2 : 15 * r i₀ / 16 ≤ ‖x - c i₀‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hy.2
          linarith [hr0 i₀]
        exact hDk_trS ⟨x, hKdin_sub hx⟩ ⟨y, hKdout_sub hy⟩ (fun h => hxy (congrArg Subtype.val h))
          ((hKdone_iff _).mp hx.1) ((hKdone_iff _).mp hy.1)
      obtain ⟨εS, hεS_pos, hεS⟩ := exists_normalShear_preserves_transverse Dk.disc.extMap
        Dk.disc.contMDiff_extMap (c i₀) (r i₀)
        hKdin_cpt isOpen_univ (subset_univ _) hKdout_cpt isOpen_univ (subset_univ _)
        (fun v u => Dk.disc.extMap (normalShear4D (c i₀) (r i₀) v (euc2ProdToEuc4 (u, 0))))
        (fun v u => Dk.disc.extMap (normalShear4D (c i₀) (r i₀) v (euc2ProdToEuc4 (u, 0))))
        (fun _ _ => rfl) (Or.inl fun _ _ => rfl)
        (fun x hx y hy => by
          have h0 : (fun u => Dk.disc.extMap (normalShear4D (c i₀) (r i₀) 0 (euc2ProdToEuc4 (u, 0)))) =
              discCoreMap4D Dk.disc := funext fun u => by simp [normalShear4D, discCoreMap4D]
          rw [h0]; exact htrS_old x hx y hy)
      have htrE_ex : ∀ l : Fin L, ∃ ε > 0, ∀ v : Euc2, ‖v‖ < ε →
          ∀ x ∈ K_d_in, ∀ y ∈ KE l,
          IsManifoldTransverseAt 4
            (fun u => Dk.disc.extMap (normalShear4D (c i₀) (r i₀) v (euc2ProdToEuc4 (u, 0))))
            (E_ext l) x y := fun l =>
        exists_normalShear_preserves_transverse Dk.disc.extMap Dk.disc.contMDiff_extMap (c i₀) (r i₀)
          hKdin_cpt isOpen_univ (subset_univ _) (hKE_cpt l) (hUE_open l) (hKE_sub l)
          (fun v u => Dk.disc.extMap (normalShear4D (c i₀) (r i₀) v (euc2ProdToEuc4 (u, 0))))
          (fun _ u => E_ext l u) (fun _ _ => rfl) (Or.inr ⟨E_ext l, hE_cd l, fun _ _ => rfl⟩)
          (fun x hx y hy => by
            have h0 : (fun u => Dk.disc.extMap (normalShear4D (c i₀) (r i₀) 0 (euc2ProdToEuc4 (u, 0)))) =
                discCoreMap4D Dk.disc := funext fun u => by simp [normalShear4D, discCoreMap4D]
            rw [h0]; exact hDk_trE l ⟨x, hKdin_sub hx⟩ y ((hKdone_iff _).mp hx.1) hy)
      choose εE hεE_pos hεE using htrE_ex
      -- Margin keeping `K_d_in` disjoint from finite closed `P_pts`:
      have hεP_ex : ∃ ε > 0, ∀ v : Euc2, ‖v‖ < ε → ∀ x ∈ K_d_in,
          Dk.disc.extMap (normalShear4D (c i₀) (r i₀) v (euc2ProdToEuc4 (x, 0))) ∉ P_pts := by
        have hcont : Continuous (fun p : Euc2 × Euc2 =>
            Dk.disc.extMap (normalShear4D (c i₀) (r i₀) p.1 (euc2ProdToEuc4 (p.2, 0)))) := by
          have hEq : (fun p : Euc2 × Euc2 =>
              Dk.disc.extMap (normalShear4D (c i₀) (r i₀) p.1 (euc2ProdToEuc4 (p.2, 0)))) =
              fun p => Dk.disc.extMap (euc2ProdToEuc4 (p.2, boxBump2D (c i₀) (r i₀) p.2 • p.1)) := by
            funext p; simp [normalShear4D]
          rw [hEq]
          exact Dk.disc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
            (continuous_snd.prodMk (((contDiff_boxBump2D (c i₀) (r i₀)).continuous.comp continuous_snd).smul continuous_fst)))
        have hopen : IsOpen ((fun p : Euc2 × Euc2 =>
            Dk.disc.extMap (normalShear4D (c i₀) (r i₀) p.1 (euc2ProdToEuc4 (p.2, 0)))) ⁻¹' P_ptsᶜ) :=
          hP_fin.isClosed.isOpen_compl.preimage hcont
        have h0_in : ({(0 : Euc2)} ×ˢ K_d_in) ⊆ (fun p : Euc2 × Euc2 =>
            Dk.disc.extMap (normalShear4D (c i₀) (r i₀) p.1 (euc2ProdToEuc4 (p.2, 0)))) ⁻¹' P_ptsᶜ := by
          rintro ⟨_, x⟩ ⟨rfl, hx⟩
          change Dk.disc.extMap (normalShear4D (c i₀) (r i₀) 0 (euc2ProdToEuc4 (x, 0))) ∉ P_pts
          have h0 : Dk.disc.extMap (normalShear4D (c i₀) (r i₀) 0 (euc2ProdToEuc4 (x, 0))) =
              Dk.disc.core ⟨x, hKdin_sub hx⟩ := by
            rw [bridge_sym_core_eq_map]; simp [normalShear4D, discCoreMap4D]
          rw [h0]; exact hDk_P ⟨x, hKdin_sub hx⟩ ((hKdone_iff _).mp hx.1)
        obtain ⟨U_v, _, hUv_o, _, h0_Uv, hK_sub, hprod⟩ :=
          generalized_tube_lemma isCompact_singleton hKdin_cpt hopen h0_in
        obtain ⟨ε, hε0, hε_sub⟩ := Metric.isOpen_iff.mp hUv_o 0 (h0_Uv rfl)
        refine ⟨ε, hε0, fun v hv x hx => ?_⟩
        have hv_mem : v ∈ U_v := hε_sub (by rw [Metric.mem_ball, dist_zero_right]; exact hv)
        exact hprod (Set.mk_mem_prod hv_mem (hK_sub hx))
      obtain ⟨εP, hεP_pos, hεP⟩ := hεP_ex
      let s_pos : Finset ℝ := ({v₀ / 2, 1 / (2 * M_d), εS, εP} : Finset ℝ) ∪ Finset.univ.image εE
      have hs_ne : s_pos.Nonempty := ⟨εS, by simp [s_pos]⟩
      let ε_tot : ℝ := s_pos.min' hs_ne
      have hεtot_pos : 0 < ε_tot := by
        dsimp only [ε_tot]; rw [Finset.lt_min'_iff]; intro a ha
        simp only [s_pos, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_univ, true_and] at ha
        rcases ha with (rfl | rfl | rfl | rfl) | ⟨l, rfl⟩
        · positivity
        · positivity
        · exact hεS_pos
        · exact hεP_pos
        · exact hεE_pos l
      -- Equal-dimension Sard in `Euc2` against `E_ext`, `Dk.core` outside `closedBall (c i₀) (7*r i₀/8)`, and finite `P_pts`:
      let U_hitE : Fin L → Set Euc2 := fun l => UE l ∩ E_ext l ⁻¹' (Dk.disc.extMap '' W_a)
      let gE : Fin L → Euc2 → Euc2 := fun l y => (euc4ToEuc2Prod (inv_a (E_ext l y))).2
      let U_outS : Set Euc2 := (Metric.closedBall (c i₀) (7 * r i₀ / 8))ᶜ
      let U_hitS : Set Euc2 := U_outS ∩ discCoreMap4D Dk.disc ⁻¹' (Dk.disc.extMap '' W_a)
      let gS : Euc2 → Euc2 := fun y => (euc4ToEuc2Prod (inv_a (discCoreMap4D Dk.disc y))).2
      have hcritE : ∀ l : Fin L,
          volume (gE l '' {y ∈ U_hitE l | LinearMap.det (fderiv ℝ (gE l) y).toLinearMap = 0}) = 0 := fun l => by
        have hopen : IsOpen (U_hitE l) := (hE_cd l).continuousOn.isOpen_inter_preimage (hUE_open l) hFWa_open
        have hcd : ContDiffOn ℝ ∞ (gE l) (U_hitE l) :=
          euc4SndCLM.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.mp
            (hinva_cd.comp ((hE_cd l).mono inter_subset_left) fun _ hy => hy.2))
        exact volume_image_critical_eq_zero hopen (hcd.differentiableOn (by simp))
      have hcritS : volume (gS '' {y ∈ U_hitS | LinearMap.det (fderiv ℝ gS y).toLinearMap = 0}) = 0 := by
        have hsm := bridge_sym_contMDiffOn_coreMap Dk.disc
        have hopen : IsOpen U_hitS :=
          (hsm.continuousOn.mono (subset_univ _)).isOpen_inter_preimage isClosed_closedBall.isOpen_compl hFWa_open
        have hcd : ContDiffOn ℝ ∞ gS U_hitS :=
          euc4SndCLM.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.mp
            (hinva_cd.comp (hsm.mono (subset_univ _)) fun _ hy => hy.2))
        exact volume_image_critical_eq_zero hopen (hcd.differentiableOn (by simp))
      let BadP : Set Euc2 := (fun q : M => (euc4ToEuc2Prod (inv_a q)).2) '' P_pts
      have hBadP_zero : volume BadP = 0 := (hP_fin.image _).measure_zero volume
      let Bad : Set Euc2 :=
        (⋃ l : Fin L, gE l '' {y ∈ U_hitE l | LinearMap.det (fderiv ℝ (gE l) y).toLinearMap = 0}) ∪
        (gS '' {y ∈ U_hitS | LinearMap.det (fderiv ℝ gS y).toLinearMap = 0}) ∪ BadP
      have hBad_zero : volume Bad = 0 :=
        measure_union_null (measure_union_null (measure_iUnion_null hcritE) hcritS) hBadP_zero
      have hball_pos : 0 < volume (Metric.ball (0 : Euc2) ε_tot) :=
        Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hεtot_pos⟩
      have hne_good : (Metric.ball (0 : Euc2) ε_tot \ Bad).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hle : volume (Metric.ball (0 : Euc2) ε_tot) ≤ volume Bad := measure_mono (Set.sdiff_eq_empty.mp hemp)
        rw [hBad_zero] at hle; exact absurd (lt_of_lt_of_le hball_pos hle) (lt_irrefl 0)
      obtain ⟨v, hv_ball, hv_nbad⟩ := hne_good
      have hv_norm : ‖v‖ < ε_tot := by simpa [Metric.mem_ball, dist_zero_right] using hv_ball
      have hv_v0 : ‖v‖ < v₀ / 2 := lt_of_lt_of_le hv_norm (Finset.min'_le _ _ (by simp [s_pos]))
      have hv_Md : ‖v‖ * M_d ≤ 1 / 2 := by
        have h1 : ‖v‖ < 1 / (2 * M_d) := lt_of_lt_of_le hv_norm (Finset.min'_le _ _ (by simp [s_pos]))
        have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * M_d)).mp h1; linarith
      have hv_S : ‖v‖ < εS := lt_of_lt_of_le hv_norm (Finset.min'_le _ _ (by simp [s_pos]))
      have hv_P : ‖v‖ < εP := lt_of_lt_of_le hv_norm (Finset.min'_le _ _ (by simp [s_pos]))
      have hv_E : ∀ l : Fin L, ‖v‖ < εE l := fun l =>
        lt_of_lt_of_le hv_norm (Finset.min'_le _ _ (by simp [s_pos]))
      let Dk' : SmoothCap4D b := Dk.normalShearCyl (hr0 i₀) hv₀_pos (hc_in i₀) hMd hv_Md hv₀_le1
      have hcore_eq_out : ∀ u : Euc2, 3 * r i₀ / 4 < ‖u - c i₀‖ →
          discCoreMap4D Dk'.disc =ᶠ[𝓝 u] discCoreMap4D Dk.disc := fun u hu => by
        have hO : IsOpen {w : Euc2 | 3 * r i₀ / 4 < ‖w - c i₀‖} :=
          isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
        exact eventually_of_mem (hO.mem_nhds hu) fun w hw => by
          change Dk.disc.extMap (normalShearCyl4D (c i₀) (r i₀) v₀ v (euc2ProdToEuc4 (w, 0))) = _
          have hw' : 3 * r i₀ / 4 < ‖w - c i₀‖ := hw
          rw [normalShearCyl4D_eq_id_of_u (hr0 i₀) v₀ v (by simp [Metric.mem_ball, dist_eq_norm, hw'.le])]
          rfl
      have hcore_val_out : ∀ x : ClosedD2, 3 * r i₀ / 4 ≤ ‖(x : Euc2) - c i₀‖ →
          Dk'.disc.core x = Dk.disc.core x := fun x hx =>
        Dk.normalShearCyl_eq_outside (hr0 i₀) hv₀_pos (hc_in i₀) hMd hv_Md hv₀_le1
          (x, ⟨0, mem_closedBall_self zero_le_one⟩) (Or.inl hx)
      have hDk'_inj : ∀ i : Fin m, InjOn (discCoreMap4D Dk'.disc) (Metric.closedBall (c i) (r i)) := fun i u₁ hu₁ u₂ hu₂ hEq => by
        by_cases hi : i = i₀
        · subst i
          have h1 : ‖u₁ - c i₀‖ ≤ r i₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu₁
          have h2 : ‖u₂ - c i₀‖ ≤ r i₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu₂
          rw [Dk.normalShearCyl_coreMap, Dk.normalShearCyl_coreMap] at hEq
          have hw1 : ‖boxBump2D (c i₀) (r i₀) u₁ • v‖ ≤ v_e := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (boxBump2D_bounds _ _ _).1]
            have := mul_le_mul_of_nonneg_right (boxBump2D_bounds (c i₀) (r i₀) u₁).2 (norm_nonneg v)
            linarith [hv_v0, hv₀_le_ve]
          have hw2 : ‖boxBump2D (c i₀) (r i₀) u₂ • v‖ ≤ v_e := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (boxBump2D_bounds _ _ _).1]
            have := mul_le_mul_of_nonneg_right (boxBump2D_bounds (c i₀) (r i₀) u₂).2 (norm_nonneg v)
            linarith [hv_v0, hv₀_le_ve]
          have hm1 : normalShear4D (c i₀) (r i₀) v (euc2ProdToEuc4 (u₁, 0)) ∈ W_a := by
            simpa [normalShear4D, cyl_fst_mk, cyl_snd_mk] using hWa_cov u₁ hu₁ _ hw1
          have hm2 : normalShear4D (c i₀) (r i₀) v (euc2ProdToEuc4 (u₂, 0)) ∈ W_a := by
            simpa [normalShear4D, cyl_fst_mk, cyl_snd_mk] using hWa_cov u₂ hu₂ _ hw2
          have hz := (hleft_a _ hm1).symm.trans ((congrArg inv_a hEq).trans (hleft_a _ hm2))
          simpa [normalShear4D, cyl_fst_mk] using congrArg (fun z => (euc4ToEuc2Prod z).1) hz
        · have hs1 : 3 * r i₀ / 4 < ‖u₁ - c i₀‖ := by
            have := hball_sep hi (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu₁); linarith [hr0 i₀]
          have hs2 : 3 * r i₀ / 4 < ‖u₂ - c i₀‖ := by
            have := hball_sep hi (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu₂); linarith [hr0 i₀]
          rw [(hcore_eq_out u₁ hs1).self_of_nhds, (hcore_eq_out u₂ hs2).self_of_nhds] at hEq
          exact hDk_inj i hu₁ hu₂ hEq
      have hnew_trE : ∀ l (x : ClosedD2) (y : Euc2), ‖(x : Euc2) - c i₀‖ ≤ r i₀ / 6 → y ∈ KE l →
          IsManifoldTransverseAt 4 (discCoreMap4D Dk'.disc) (E_ext l) x.1 y := fun l x y hx hy =>
        bridge_localCyl_tr_of_reg Dk (hr0 i₀) hv₀_pos (hc_in i₀) hMd hv_Md hv₀_le1
          hWa_open hFWa_open hinva_cd hleft_a
          (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx)
          (hWa_cov x.1 (by simpa [Metric.mem_closedBall, dist_eq_norm] using show ‖x.1 - c i₀‖ ≤ r i₀ by linarith [hr0 i₀])
            v (by linarith [hv_v0, hv₀_le_ve]))
          (hUE_open l) (hE_cd l) (hKE_sub l hy) fun hmem hgv hdet =>
          hv_nbad (Or.inl (Or.inl (mem_iUnion.mpr ⟨l, y, ⟨⟨hKE_sub l hy, hmem⟩, hdet⟩, hgv⟩)))
      have hnew_trS : ∀ x y : ClosedD2, x ≠ y → ‖(x : Euc2) - c i₀‖ ≤ r i₀ / 6 →
          IsManifoldTransverseAt 4 (discCoreMap4D Dk'.disc) (discCoreMap4D Dk'.disc) x.1 y.1 := fun x y hxy hx => by
        by_cases hy : ‖(y : Euc2) - c i₀‖ ≤ r i₀
        · intro hEq; exact absurd (hDk'_inj i₀
            (by simpa [Metric.mem_closedBall, dist_eq_norm] using show ‖x.1 - c i₀‖ ≤ r i₀ by linarith [hr0 i₀])
            (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy) hEq) (fun h => hxy (Subtype.ext h))
        · push Not at hy
          have htr1 : IsManifoldTransverseAt 4 (discCoreMap4D Dk'.disc) (discCoreMap4D Dk.disc) x.1 y.1 :=
            bridge_localCyl_tr_of_reg Dk (hr0 i₀) hv₀_pos (hc_in i₀) hMd hv_Md hv₀_le1
              hWa_open hFWa_open hinva_cd hleft_a
              (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx)
              (hWa_cov x.1 (by simpa [Metric.mem_closedBall, dist_eq_norm] using show ‖x.1 - c i₀‖ ≤ r i₀ by linarith [hr0 i₀])
                v (by linarith [hv_v0, hv₀_le_ve]))
              (Uβ := U_outS) isClosed_closedBall.isOpen_compl ((bridge_sym_contMDiffOn_coreMap Dk.disc).mono (subset_univ _))
              (by simp [U_outS, Metric.mem_closedBall, dist_eq_norm]; linarith [hr0 i₀])
              fun hmem hgv hdet => hv_nbad (Or.inl (Or.inr ⟨y.1, ⟨⟨by simp [U_outS, Metric.mem_closedBall, dist_eq_norm]; linarith [hr0 i₀], hmem⟩, hdet⟩, hgv⟩))
          exact isManifoldTransverseAt_congr_eventuallyEq EventuallyEq.rfl
            (hcore_eq_out y.1 (by linarith [hr0 i₀])).symm htr1
      refine ⟨Dk', ?_, ?_, ?_, hDk'_inj, ?_, ?_, ?_⟩
      · intro p hp
        have hout0 : 3 * r i₀ / 4 ≤ ‖(p.1 : Euc2) - c i₀‖ ∨ v₀ ≤ ‖(p.2 : Euc2)‖ :=
          (hp i₀ (Nat.lt_succ_self k)).imp id fun h => hv₀_le_lim.trans h
        rw [Dk.normalShearCyl_eq_outside (hr0 i₀) hv₀_pos (hc_in i₀) hMd hv_Md hv₀_le1 p hout0]
        exact hDk_out p fun i hi => hp i (Nat.lt_succ_of_lt hi)
      · intro i hi z hz
        have hne : i ≠ i₀ := fun h => by subst h; exact absurd hi (not_le_of_gt (Nat.lt_succ_self k))
        have hs : (euc4ToEuc2Prod z).1 ∉ Metric.ball (c i₀) (3 * r i₀ / 4) := by
          simp only [Metric.mem_ball, dist_eq_norm, not_lt]
          linarith [hball_sep hne hz, hr0 i₀]
        change Dk.disc.extMap (normalShearCyl4D (c i₀) (r i₀) v₀ v z) = D.disc.extMap z
        rw [normalShearCyl4D_eq_id_of_u (hr0 i₀) v₀ v hs]
        exact hDk_rem i (Nat.le_of_succ_le hi) z hz
      · intro i p h1 h2
        by_cases hi : i = i₀
        · subst i
          by_cases hw : ‖(p.2 : Euc2)‖ < v₀
          · rcases Dk.normalShearCyl_mem_cyl (hr0 i₀) hv₀_pos (hc_in i₀) hMd hv_Md hv₀_le1 p h1 hw with
              ⟨q, ⟨hq1, hq2⟩, hqeq⟩
            rw [← hqeq]; exact hDk_cyl i₀ q hq1 (hq2.trans_le hv₀_le_lim)
          · rw [Dk.normalShearCyl_eq_outside (hr0 i₀) hv₀_pos (hc_in i₀) hMd hv_Md hv₀_le1 p (Or.inr (not_lt.mp hw))]
            exact hDk_cyl i₀ p h1 h2
        · have hs : 3 * r i₀ / 4 ≤ ‖(p.1 : Euc2) - c i₀‖ := by
            linarith [hball_sep hi h1.le, hr0 i₀]
          rw [Dk.normalShearCyl_eq_outside (hr0 i₀) hv₀_pos (hc_in i₀) hMd hv_Md hv₀_le1 p (Or.inl hs)]
          exact hDk_cyl i p h1 h2
      · intro x y hxy hx hy
        have hcase : ∀ a : ClosedD2,
            ((∃ i : Fin m, i.1 < k + 1 ∧ ‖(a : Euc2) - c i‖ ≤ r i / 6) ∨ (∀ i, r i / 6 ≤ ‖(a : Euc2) - c i‖)) →
            ‖(a : Euc2) - c i₀‖ ≤ r i₀ / 6 ∨ a.1 ∈ K_done := fun a ha => by
          rcases ha with ⟨i, hik, hia⟩ | hall
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | heq
            · exact Or.inr ((hKdone_iff a).mpr (Or.inl ⟨i, hlt, hia⟩))
            · left; rwa [show i = i₀ from Fin.ext heq] at hia
          · exact Or.inr ((hKdone_iff a).mpr (Or.inr hall))
        rcases hcase x hx with hx0 | hxd
        · exact hnew_trS x y hxy hx0
        · rcases hcase y hy with hy0 | hyd
          · exact v2Asm_isManifoldTransverseAt_symm (hnew_trS y x hxy.symm hy0)
          · by_cases hxin : ‖(x : Euc2) - c i₀‖ ≤ 7 * r i₀ / 8
            · by_cases hyin : ‖(y : Euc2) - c i₀‖ < 15 * r i₀ / 16
              · intro hEq; exact absurd (hDk'_inj i₀
                  (by simpa [Metric.mem_closedBall, dist_eq_norm] using show ‖x.1 - c i₀‖ ≤ r i₀ by linarith [hr0 i₀])
                  (by simpa [Metric.mem_closedBall, dist_eq_norm] using show ‖y.1 - c i₀‖ ≤ r i₀ by linarith [hr0 i₀])
                  hEq) (fun h => hxy (Subtype.ext h))
              · have h := hεS v hv_S x.1 ⟨hxd, by simpa [Metric.mem_closedBall, dist_eq_norm] using hxin⟩
                  y.1 ⟨hyd, by simpa [Metric.mem_ball, dist_eq_norm] using not_lt.mp hyin⟩
                rwa [show (fun u => Dk.disc.extMap (normalShear4D (c i₀) (r i₀) v (euc2ProdToEuc4 (u, 0)))) =
                    discCoreMap4D Dk'.disc from (funext (Dk.normalShearCyl_coreMap (hr0 i₀) hv₀_pos (hc_in i₀) hMd hv_Md hv₀_le1)).symm] at h
            · push Not at hxin
              by_cases hyin : ‖(y : Euc2) - c i₀‖ ≤ 7 * r i₀ / 8
              · by_cases hxin2 : ‖(x : Euc2) - c i₀‖ < 15 * r i₀ / 16
                · intro hEq; exact absurd (hDk'_inj i₀
                    (by simpa [Metric.mem_closedBall, dist_eq_norm] using show ‖x.1 - c i₀‖ ≤ r i₀ by linarith [hr0 i₀])
                    (by simpa [Metric.mem_closedBall, dist_eq_norm] using show ‖y.1 - c i₀‖ ≤ r i₀ by linarith [hr0 i₀])
                    hEq) (fun h => hxy (Subtype.ext h))
                · have h := hεS v hv_S y.1 ⟨hyd, by simpa [Metric.mem_closedBall, dist_eq_norm] using hyin⟩
                    x.1 ⟨hxd, by simpa [Metric.mem_ball, dist_eq_norm] using not_lt.mp hxin2⟩
                  rw [show (fun u => Dk.disc.extMap (normalShear4D (c i₀) (r i₀) v (euc2ProdToEuc4 (u, 0)))) =
                      discCoreMap4D Dk'.disc from (funext (Dk.normalShearCyl_coreMap (hr0 i₀) hv₀_pos (hc_in i₀) hMd hv_Md hv₀_le1)).symm] at h
                  exact v2Asm_isManifoldTransverseAt_symm h
              · push Not at hyin
                exact isManifoldTransverseAt_congr_eventuallyEq
                  (hcore_eq_out x.1 (by linarith [hr0 i₀])).symm
                  (hcore_eq_out y.1 (by linarith [hr0 i₀])).symm
                  (hDk_trS x y hxy ((hKdone_iff x).mp hxd) ((hKdone_iff y).mp hyd))
      · intro l x y hx hy
        have hcase : ‖(x : Euc2) - c i₀‖ ≤ r i₀ / 6 ∨ x.1 ∈ K_done := by
          rcases hx with ⟨i, hik, hia⟩ | hall
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | heq
            · exact Or.inr ((hKdone_iff x).mpr (Or.inl ⟨i, hlt, hia⟩))
            · left; rwa [show i = i₀ from Fin.ext heq] at hia
          · exact Or.inr ((hKdone_iff x).mpr (Or.inr hall))
        rcases hcase with hx0 | hxd
        · exact hnew_trE l x y hx0 hy
        · by_cases hxin : ‖(x : Euc2) - c i₀‖ ≤ 7 * r i₀ / 8
          · have h := hεE l v (hv_E l) x.1 ⟨hxd, by simpa [Metric.mem_closedBall, dist_eq_norm] using hxin⟩ y hy
            rwa [show (fun u => Dk.disc.extMap (normalShear4D (c i₀) (r i₀) v (euc2ProdToEuc4 (u, 0)))) =
                discCoreMap4D Dk'.disc from (funext (Dk.normalShearCyl_coreMap (hr0 i₀) hv₀_pos (hc_in i₀) hMd hv_Md hv₀_le1)).symm] at h
          · push Not at hxin
            exact isManifoldTransverseAt_congr_eventuallyEq
              (hcore_eq_out x.1 (by linarith [hr0 i₀])).symm EventuallyEq.rfl
              (hDk_trE l x y ((hKdone_iff x).mp hxd) hy)
      · intro x hx
        have hcase : ‖(x : Euc2) - c i₀‖ ≤ r i₀ / 6 ∨ x.1 ∈ K_done := by
          rcases hx with ⟨i, hik, hia⟩ | hall
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | heq
            · exact Or.inr ((hKdone_iff x).mpr (Or.inl ⟨i, hlt, hia⟩))
            · left; rwa [show i = i₀ from Fin.ext heq] at hia
          · exact Or.inr ((hKdone_iff x).mpr (Or.inr hall))
        rcases hcase with hx0 | hxd
        · intro hmem
          have hbx1 : boxBump2D (c i₀) (r i₀) x.1 = 1 := boxBump2D_eq_one_on_core (hr0 i₀) hx0
          have hxv : Dk'.disc.core x = Dk.disc.extMap (euc2ProdToEuc4 (x.1, v)) := by
            rw [bridge_sym_core_eq_map, Dk.normalShearCyl_coreMap]
            simp [normalShear4D, hbx1]
          have hwa : euc2ProdToEuc4 (x.1, v) ∈ W_a :=
            hWa_cov x.1 (by simpa [Metric.mem_closedBall, dist_eq_norm] using show ‖x.1 - c i₀‖ ≤ r i₀ by linarith [hr0 i₀])
              v (by linarith [hv_v0, hv₀_le_ve])
          apply hv_nbad; right
          refine ⟨Dk'.disc.core x, hmem, ?_⟩
          dsimp only; rw [hxv, hleft_a _ hwa, cyl_snd_mk]
        · by_cases hxin : ‖(x : Euc2) - c i₀‖ ≤ 7 * r i₀ / 8
          · rw [bridge_sym_core_eq_map, Dk.normalShearCyl_coreMap]
            exact hεP v hv_P x.1 ⟨hxd, by simpa [Metric.mem_closedBall, dist_eq_norm] using hxin⟩
          · push Not at hxin
            rw [hcore_val_out x (by linarith [hr0 i₀])]
            exact hDk_P x ((hKdone_iff x).mp hxd)
  obtain ⟨D', h1, _, h3, _, h5, h6, h7⟩ := hind m le_rfl
  have hall : ∀ x : ClosedD2,
      (∃ i : Fin m, i.1 < m ∧ ‖(x : Euc2) - c i‖ ≤ r i / 6) ∨ (∀ i, r i / 6 ≤ ‖(x : Euc2) - c i‖) := fun x => by
    by_cases h : ∃ i : Fin m, ‖(x : Euc2) - c i‖ < r i / 6
    · rcases h with ⟨i, hi⟩; exact Or.inl ⟨i, i.2, hi.le⟩
    · push Not at h; exact Or.inr h
  refine ⟨D', fun p hp => h1 p fun i _ => hp i, h3,
    fun x y hxy => h5 x y hxy (hall x) (hall y),
    fun l x y hy => h6 l x y (hall x) hy, ?_⟩
  rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hp; exact h7 x (hall x) hp

end LocalCyl4D

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.SmoothCap4D.replaceOnDisjoint4DCyls
#print axioms Poincare4DModern.Core.bridge_sym_openEmb_of_core_injOn
#print axioms Poincare4DModern.Core.bridge_sym_selfDP_finite
#print axioms Poincare4DModern.Core.bridge_sym_preimage_fin_finite
#print axioms Poincare4DModern.Core.SmoothCap4D.normalShearCyl
#print axioms Poincare4DModern.Core.bridge_localCyl_perturb_transverse
