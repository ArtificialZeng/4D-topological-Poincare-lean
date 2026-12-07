import Poincare4DModern.Core.BKKPR15_16Stage3TwoScaleMove4D
import Poincare4DModern.Core.BKKPR16_17UnconditionalPipeline4D
import Poincare4DModern.Core.BKKPR15_16Stage3StripGeometry4D

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

section DisjointOpenDiscPasting

/-- **Simultaneous Pasting of Finitely Many Disjoint-Open-Set `CInfFramedDisc` Modifications**:
Given `D₀ : CInfFramedDisc b` and finitely many modifications `D_k : CInfFramedDisc b` (`k : Fin m`)
supported on compact subsets `K_dom k ⊆ OpenD2` whose images lie in pairwise disjoint open sets
`V k ⊆ M` (with `D_k.extMap = D₀.extMap` outside `K_dom k × Set.univ`), pastes all `D_k` into a
single `CInfFramedDisc b` preserving `bijective fderiv`, exact `core`, and `range ⊆ range D₀ ∪ ⋃ K_supp k`! -/
theorem paste_disc_modifications_disjoint_open_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (D₀ : CInfFramedDisc b)
    (hD₀_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D₀.extMap (handleToEuc4 p)) ∘ D₀.extMap) (handleToEuc4 p)))
    {m : ℕ}
    (D_mod : Fin m → CInfFramedDisc b)
    (hDmod_bij : ∀ k (p : StandardHandle), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((D_mod k).extMap (handleToEuc4 p)) ∘ (D_mod k).extMap) (handleToEuc4 p)))
    (K_dom : Fin m → Set (Euc 2))
    (hKdom_cpt : ∀ k, IsCompact (K_dom k))
    (hKdom_open : ∀ k, K_dom k ⊆ OpenD2)
    (hKdom_pw : Pairwise fun k₁ k₂ => Disjoint (K_dom k₁) (K_dom k₂))
    (hDmod_eq_out : ∀ k (z : Euc4), (euc4ToEuc2Prod z).1 ∉ K_dom k →
      (D_mod k).extMap z = D₀.extMap z)
    (K_supp : Fin m → Set M)
    (hDmod_rng : ∀ k (p : StandardHandle), (p.1 : Euc 2) ∈ K_dom k →
      (D_mod k).framing p ∈ Set.range D₀.framing ∪ K_supp k) :
    ∃ D' : CInfFramedDisc b,
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
      (∀ k (p : StandardHandle), (p.1 : Euc 2) ∈ K_dom k → D'.framing p = (D_mod k).framing p) ∧
      (∀ p : StandardHandle, (∀ k, (p.1 : Euc 2) ∉ K_dom k) → D'.framing p = D₀.framing p) ∧
      (∀ k (u : ClosedD2), u.1 ∈ K_dom k → D'.core u = (D_mod k).core u) ∧
      (∀ u : ClosedD2, (∀ k, u.1 ∉ K_dom k) → D'.core u = D₀.core u) ∧
      Set.range D'.framing ⊆ Set.range D₀.framing ∪ ⋃ k : Fin m, K_supp k ∧
      (∀ k (u : Euc 2), u ∈ K_dom k → discCoreMap4D D' =ᶠ[𝓝 u] discCoreMap4D (D_mod k)) ∧
      (∀ u : Euc 2, (∀ k, u ∉ K_dom k) → discCoreMap4D D' =ᶠ[𝓝 u] discCoreMap4D D₀) := by
  classical
  -- For each `k : Fin m`, build an open neighborhood `U_k ⊃ K_dom k` disjoint from all `K_dom l` (`l ≠ k`)!
  let U_k : Fin m → Set (Euc 2) := fun k => (⋃ l : {l : Fin m // l ≠ k}, K_dom l.1)ᶜ
  have hUk_open : ∀ k, IsOpen (U_k k) := fun k =>
    (isClosed_iUnion_of_finite fun l : {l : Fin m // l ≠ k} => (hKdom_cpt l.1).isClosed).isOpen_compl
  have hKdom_sub_Uk : ∀ k, K_dom k ⊆ U_k k := fun k u hu hmem => by
    rcases Set.mem_iUnion.mp hmem with ⟨⟨l, hne⟩, hl⟩
    exact Set.disjoint_left.mp (hKdom_pw hne.symm) hu hl
  let U_out : Set (Euc 2) := (⋃ k : Fin m, K_dom k)ᶜ
  have hUout_open : IsOpen U_out := (isClosed_iUnion_of_finite fun k => (hKdom_cpt k).isClosed).isOpen_compl
  let extNew : Euc4 → M := fun z =>
    if h : ∃ k : Fin m, (euc4ToEuc2Prod z).1 ∈ K_dom k then (D_mod h.choose).extMap z else D₀.extMap z
  have hext_on_Uk : ∀ k (z : Euc4), (euc4ToEuc2Prod z).1 ∈ U_k k → extNew z = (D_mod k).extMap z := by
    intro k z hz
    dsimp only [extNew]; split_ifs with h
    · have hk : h.choose = k := by
        by_contra hne
        exact hz (Set.mem_iUnion.mpr ⟨⟨h.choose, hne⟩, h.choose_spec⟩)
      rw [hk]
    · push Not at h; exact (hDmod_eq_out k z (h k)).symm
  have hext_on_Uout : ∀ z : Euc4, (euc4ToEuc2Prod z).1 ∈ U_out → extNew z = D₀.extMap z := by
    intro z hz
    dsimp only [extNew]; split_ifs with h
    · exact False.elim (hz (Set.mem_iUnion.mpr h))
    · rfl
  have hext_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extNew := by
    intro z
    by_cases h : ∃ k : Fin m, (euc4ToEuc2Prod z).1 ∈ K_dom k
    · rcases h with ⟨k, hk⟩
      have hopen : IsOpen {w : Euc4 | (euc4ToEuc2Prod w).1 ∈ U_k k} :=
        (hUk_open k).preimage (contDiff_fst.comp euc4ToEuc2Prod_contDiff).continuous
      exact (D_mod k).contMDiff_extMap.contMDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds (hKdom_sub_Uk k hk)) fun w hw => hext_on_Uk k w hw)
    · have hz_out : (euc4ToEuc2Prod z).1 ∈ U_out := fun hm => h (Set.mem_iUnion.mp hm)
      have hopen : IsOpen {w : Euc4 | (euc4ToEuc2Prod w).1 ∈ U_out} :=
        hUout_open.preimage (contDiff_fst.comp euc4ToEuc2Prod_contDiff).continuous
      exact D₀.contMDiff_extMap.contMDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds hz_out) fun w hw => hext_on_Uout w hw)
  have hHandleOut (p : StandardHandle)
      (hp : ∀ k, (p.1:Euc 2) ∉ K_dom k) :
      (euc4ToEuc2Prod (handleToEuc4 p)).1 ∈ U_out := by
    change (euc4ToEuc2Prod (handleToEuc4 p)).1 ∉ ⋃ k, K_dom k
    rw [handleToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4]
    intro hm
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hm
    exact hp k hk
  have hHandleUk (k : Fin m) (p : StandardHandle)
      (hp : (p.1:Euc 2) ∈ K_dom k) :
      (euc4ToEuc2Prod (handleToEuc4 p)).1 ∈ U_k k := by
    rw [handleToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4]
    exact hKdom_sub_Uk k hp
  have hext_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (extNew (handleToEuc4 p)) ∘ extNew) (handleToEuc4 p)) := by
    intro p
    by_cases h : ∃ k : Fin m, (p.1 : Euc 2) ∈ K_dom k
    · rcases h with ⟨k, hk⟩
      have hopen : IsOpen {w : Euc4 | (euc4ToEuc2Prod w).1 ∈ U_k k} :=
        (hUk_open k).preimage (contDiff_fst.comp euc4ToEuc2Prod_contDiff).continuous
      have hmem : handleToEuc4 p ∈ {w : Euc4 | (euc4ToEuc2Prod w).1 ∈ U_k k} := by
        exact hHandleUk k p hk
      have hval : extNew (handleToEuc4 p) = (D_mod k).extMap (handleToEuc4 p) := hext_on_Uk k _ hmem
      have hev : (chartAt Euc4 (extNew (handleToEuc4 p)) ∘ extNew) =ᶠ[𝓝 (handleToEuc4 p)]
          (chartAt Euc4 ((D_mod k).extMap (handleToEuc4 p)) ∘ (D_mod k).extMap) := by
        filter_upwards [hopen.mem_nhds hmem] with w hw
        simp only [Function.comp_apply, hval, hext_on_Uk k w hw]
      rw [hev.fderiv_eq]; exact hDmod_bij k p
    · have hmem : handleToEuc4 p ∈ {w : Euc4 | (euc4ToEuc2Prod w).1 ∈ U_out} := by
        exact hHandleOut p (fun k hk => h ⟨k,hk⟩)
      have hopen : IsOpen {w : Euc4 | (euc4ToEuc2Prod w).1 ∈ U_out} :=
        hUout_open.preimage (contDiff_fst.comp euc4ToEuc2Prod_contDiff).continuous
      have hval : extNew (handleToEuc4 p) = D₀.extMap (handleToEuc4 p) := hext_on_Uout _ hmem
      have hev : (chartAt Euc4 (extNew (handleToEuc4 p)) ∘ extNew) =ᶠ[𝓝 (handleToEuc4 p)]
          (chartAt Euc4 (D₀.extMap (handleToEuc4 p)) ∘ D₀.extMap) := by
        filter_upwards [hopen.mem_nhds hmem] with w hw
        simp only [Function.comp_apply, hval, hext_on_Uout w hw]
      rw [hev.fderiv_eq]; exact hD₀_bij p
  have hext_bdry : ∀ p : attachingRegion, extNew (handleToEuc4 p.1) = b.map p := fun p => by
    have hnot : ∀ k : Fin m, (p.1.1 : Euc 2) ∉ K_dom k := fun k hk => by
      have hlt := mem_ball_zero_iff.mp (hKdom_open k hk)
      have h1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
      linarith only [hlt, h1]
    have hmem : (euc4ToEuc2Prod (handleToEuc4 p.1)).1 ∈ U_out := by
      exact hHandleOut p.1 hnot
    rw [hext_on_Uout _ hmem, D₀.extMap_eq p.1, D₀.agrees_boundary p]
  have hext_disjK : Disjoint (extNew '' (handleToEuc4 '' (Set.univ : Set StandardHandle))) K := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩ hyK
    by_cases h : ∃ k : Fin m, (p.1 : Euc 2) ∈ K_dom k
    · rcases h with ⟨k, hk⟩
      have hmem : (euc4ToEuc2Prod (handleToEuc4 p)).1 ∈ U_k k := by
        exact hHandleUk k p hk
      rw [hext_on_Uk k _ hmem, (D_mod k).extMap_eq p] at hyK
      exact Set.disjoint_left.mp (D_mod k).disjoint_K ⟨p, rfl⟩ hyK
    · have hmem : (euc4ToEuc2Prod (handleToEuc4 p)).1 ∈ U_out := by
        exact hHandleOut p (fun k hk => h ⟨k,hk⟩)
      rw [hext_on_Uout _ hmem, D₀.extMap_eq p] at hyK
      exact Set.disjoint_left.mp D₀.disjoint_K ⟨p, rfl⟩ hyK
  let D' : CInfFramedDisc b := cinfFramedDisc_of_global_immersion_4d b extNew hext_sm hext_bdry hext_disjK
    fun p => ⟨chartAt Euc4 (extNew (handleToEuc4 p)),
      IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _, mem_chart_source Euc4 _, hext_bij p⟩
  have hMatch : ∀ k (p : StandardHandle), (p.1:Euc 2) ∈ K_dom k →
      D'.framing p = (D_mod k).framing p := by
    intro k p hp
    change extNew (handleToEuc4 p) = (D_mod k).framing p
    rw [hext_on_Uk k _ (hHandleUk k p hp),(D_mod k).extMap_eq p]
  have hOut : ∀ (p : StandardHandle), (∀ k, (p.1:Euc 2) ∉ K_dom k) →
      D'.framing p = D₀.framing p := by
    intro p hp
    change extNew (handleToEuc4 p) = D₀.framing p
    rw [hext_on_Uout _ (hHandleOut p hp),D₀.extMap_eq p]
  refine ⟨D', hext_bij, hMatch, hOut, ?_, ?_, ?_, ?_, ?_⟩
  · intro k u hu
    exact hMatch k (u,⟨0,mem_closedBall_self zero_le_one⟩) hu
  · intro u hu
    exact hOut (u,⟨0,mem_closedBall_self zero_le_one⟩) hu
  · rintro _ ⟨p,rfl⟩
    by_cases h : ∃ k : Fin m, (p.1:Euc 2) ∈ K_dom k
    · obtain ⟨k,hk⟩ := h
      rw [hMatch k p hk]
      rcases hDmod_rng k p hk with h0 | hs
      · exact Or.inl h0
      · exact Or.inr (Set.mem_iUnion.mpr ⟨k,hs⟩)
    · left
      rw [hOut p (fun k hk => h ⟨k,hk⟩)]
      exact ⟨p,rfl⟩
  · intro k u hu
    filter_upwards [(hUk_open k).mem_nhds (hKdom_sub_Uk k hu)] with w hw
    change extNew (euc2ProdToEuc4 (w, 0)) = (D_mod k).extMap (euc2ProdToEuc4 (w, 0))
    exact hext_on_Uk k _ (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hw)
  · intro u hu
    have hu_out : u ∈ U_out := fun hm => by rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩; exact hu k hk
    filter_upwards [hUout_open.mem_nhds hu_out] with w hw
    change extNew (euc2ProdToEuc4 (w, 0)) = D₀.extMap (euc2ProdToEuc4 (w, 0))
    exact hext_on_Uout _ (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hw)

#print axioms paste_disc_modifications_disjoint_open_4d

end DisjointOpenDiscPasting

end Poincare4DModern.Core
