import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellPreserveEmbeddedGeneric4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellPreferredSelection4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B1D_PushedCapAdapter4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
Pre-thin the initially embedded/disjoint nonpreferred two-dimensional cores
and their full attaching regions into pairwise disjoint four-dimensional
framings. The generic sweep then preserves their global core injectivity.
The final generic-family type and collar contract refer to the original
unthinned inputs.
-/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 1500000 in
/-- Global simultaneous pre-thinning for a specified class of cores.
No disjointness is required of the original four-dimensional framings. -/
theorem cdxUltra25_prethin_disjoint_embedded_cores
    {Idx : Type} {K_obs : Set M}
    (b : Idx → FramedDiskBoundary M K_obs)
    (C₀ : ∀ x : Idx, SmoothCap4D (b x))
    (Z_open : Set M)
    (hBdy_sub_Zopen : ∀ x, Set.range (b x).map ⊆ Z_open)
    (hBdy_pw : Pairwise fun x y : Idx => Disjoint (Set.range (b x).map) (Set.range (b y).map))
    (hInit_lf : LocallyFinite fun x : Idx => Set.range (C₀ x).disc.framing)
    (hInit_open : ∀ x (u : ClosedD2), (u : Euc 2) ∈ OpenD2 → (C₀ x).disc.core u ∉ Z_open)
    (bad : Idx → Bool)
    (hNoBadHits : ∀ x y (u v : ClosedD2), bad x = true → bad y = true →
      (C₀ x).disc.core u = (C₀ y).disc.core v → (x,u) = (y,v)) :
    ∃ C : ∀ x : Idx, SmoothCap4D (b x), ∃ t : Idx → ℝ,
      (∀ x, 1 / 2 ≤ t x ∧ t x < 1) ∧
      (∀ x, (C x).disc.core = (C₀ x).disc.core) ∧
      (∀ x, Set.range (C x).disc.framing ⊆ Set.range (C₀ x).disc.framing) ∧
      (∀ x (p : StandardHandle), t x ≤ ‖(p.1 : Euc 2)‖ → (C x).disc.framing p = (C₀ x).disc.framing p) ∧
      (∀ x, bad x = true → Function.Injective (C x).disc.framing) ∧
      (∀ x y, x ≠ y → bad x = true → bad y = true →
        Disjoint (Set.range (C x).disc.framing) (Set.range (C y).disc.framing)) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere (x := (0 : Euc 2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  let IB := {x : Idx // bad x = true}
  let Keep (x : IB) : Set M := Set.range (C₀ x.1).disc.core ∪ Set.range (b x.1).map
  have hBdy_sub (x : Idx) : Set.range (b x).map ⊆ Set.range (C₀ x).disc.framing := by
    rintro _ ⟨p,rfl⟩
    exact ⟨p.1,(C₀ x).disc.agrees_boundary p⟩
  have hKeep_sub (x : IB) : Keep x ⊆ Set.range (C₀ x.1).disc.framing :=
    union_subset (C₀ x.1).disc.range_core_subset (hBdy_sub x.1)
  have hKeep_lf : LocallyFinite Keep := (hInit_lf.comp_injective Subtype.val_injective).subset hKeep_sub
  have hKeep_cl (x : IB) : IsClosed (Keep x) :=
    ((isCompact_range (C₀ x.1).disc.core.continuous).union (isCompact_range (b x.1).isEmbedding.continuous)).isClosed
  have hKeep_ne (x : IB) : (Keep x).Nonempty :=
    ⟨(C₀ x.1).disc.core ⟨0, mem_closedBall_self zero_le_one⟩, Or.inl ⟨_,rfl⟩⟩
  have hCrossBdy (x y : Idx) (hxy : x ≠ y) :
      Disjoint (Set.range (C₀ x).disc.core) (Set.range (b y).map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u,rfl⟩ hy
    by_cases hu : ‖(u : Euc 2)‖ = 1
    · let p : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu⟩
      exact Set.disjoint_left.mp (hBdy_pw hxy) ⟨p, ((C₀ x).disc.agrees_boundary p).symm⟩ hy
    · exact hInit_open x u (mem_ball_zero_iff.mpr
        (lt_of_le_of_ne (mem_closedBall_zero_iff.mp u.2) hu)) (hBdy_sub_Zopen y hy)
  have hKeep_pw : Pairwise (Disjoint on Keep) := by
    intro x y hxy
    have hne : x.1 ≠ y.1 := fun he => hxy (Subtype.ext he)
    have hcore : Disjoint (Set.range (C₀ x.1).disc.core) (Set.range (C₀ y.1).disc.core) := by
      rw [Set.disjoint_left]
      rintro _ ⟨u,rfl⟩ ⟨v,hv⟩
      exact hne (congrArg Prod.fst (hNoBadHits x.1 y.1 u v x.2 y.2 hv.symm))
    exact Disjoint.union_left (Disjoint.union_right hcore (hCrossBdy x.1 y.1 hne))
      (Disjoint.union_right (hCrossBdy y.1 x.1 hne.symm).symm (hBdy_pw hne))
  obtain ⟨U,hU_open,hU_sub,hU_pw⟩ :=
    exists_pairwise_disjoint_open_nhds_of_locallyFinite_closed_Boost Keep hKeep_lf hKeep_cl hKeep_ne hKeep_pw
  have hPre (x : IB) : ∃ C : SmoothCap4D (b x.1), ∃ t : ℝ,
      (1 / 2 ≤ t ∧ t < 1) ∧
      C.disc.core = (C₀ x.1).disc.core ∧
      Set.range C.disc.framing ⊆ Set.range (C₀ x.1).disc.framing ∧
      (∀ p : StandardHandle, t ≤ ‖(p.1 : Euc 2)‖ → C.disc.framing p = (C₀ x.1).disc.framing p) ∧
      Function.Injective C.disc.framing ∧ Set.range C.disc.framing ⊆ U x := by
    have hInj : Set.InjOn (C₀ x.1).disc.core Set.univ := by
      intro u _ v _ he
      exact congrArg Prod.snd (hNoBadHits x.1 x.1 u v x.2 x.2 he)
    obtain ⟨ri,ρi,hri0,hri1,hρi0,hρi1,hThinI⟩ :=
      (C₀ x.1).exists_thinNormal_injOn_punctured_v5 isClosed_univ hInj
    have hCore_U : Disjoint ((C₀ x.1).disc.core '' Set.univ) (U x)ᶜ :=
      Set.disjoint_left.mpr fun _ ⟨u,_,he⟩ hnot => hnot (hU_sub x (Or.inl ⟨u,he⟩))
    have hBdy_U : Disjoint (Set.range (b x.1).map) (U x)ᶜ :=
      Set.disjoint_left.mpr fun _ hy hnot => hnot (hU_sub x (Or.inr hy))
    obtain ⟨rd,ρd,hrd0,hrd1,hρd0,hρd1,hThinD⟩ :=
      s2b_exists_thinNormal_disj_closed (C₀ x.1) isClosed_univ (hU_open x).isClosed_compl
        hCore_U hBdy_U
    let r₀ := max ri rd
    let ρ := min ρi ρd
    have hr0 : 0 < r₀ := hri0.trans_le (le_max_left _ _)
    have hr1 : r₀ < 1 := max_lt hri1 hrd1
    have hρ0 : 0 < ρ := lt_min hρi0 hρd0
    have hρ1 : ρ ≤ 1 := (min_le_left _ _).trans hρi1
    let C := (C₀ x.1).thinNormal hρ0 hρ1 hr0 hr1
    refine ⟨C,(1+r₀)/2,⟨by linarith,by linarith⟩,ContinuousMap.ext ((C₀ x.1).thinNormal_core_eq hρ0 hρ1 hr0 hr1),
      (C₀ x.1).thinNormal_range_subset hρ0 hρ1 hr0 hr1,?_,?_,?_⟩
    · intro p hp
      rw [← C.disc.extMap_eq, ← (C₀ x.1).disc.extMap_eq]
      change (C₀ x.1).disc.extMap (thinNormalMap4D ρ r₀ (handleToEuc4 p)) =
        (C₀ x.1).disc.extMap (handleToEuc4 p)
      rw [thinNormalMap4D_eq_id_of_ge hr1 (by simpa [handleToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4] using hp)]
    · intro p q he
      apply isEmbedding_handleToEuc4.injective
      apply hThinI hρ0 hρ1 hr0 hr1 (le_max_left _ _) (min_le_left _ _)
        ⟨p,trivial,rfl⟩ ⟨q,trivial,rfl⟩
      rw [C.disc.extMap_eq, C.disc.extMap_eq]
      exact he
    · rintro _ ⟨p,rfl⟩
      exact by
        by_contra hnot
        exact Set.disjoint_left.mp (hThinD hρ0 hρ1 hr0 hr1 (le_max_right _ _) (min_le_right _ _))
          ⟨p,trivial,rfl⟩ hnot
  choose Cbad tbad htbad hcorebad hsubbad hcolbad hinjbad hUbad using hPre
  let C (x : Idx) : SmoothCap4D (b x) := if h : bad x = true then Cbad ⟨x,h⟩ else C₀ x
  let t (x : Idx) : ℝ := if h : bad x = true then tbad ⟨x,h⟩ else 1/2
  refine ⟨C,t,?_,?_,?_,?_,?_,?_⟩
  · intro x
    by_cases hx : bad x = true
    · simpa [t,hx] using htbad ⟨x,hx⟩
    · simp [t,hx]; norm_num
  · intro x
    by_cases hx : bad x = true
    · simpa [C,hx] using hcorebad ⟨x,hx⟩
    · simp [C,hx]
  · intro x
    by_cases hx : bad x = true
    · simpa [C,hx] using hsubbad ⟨x,hx⟩
    · simp [C,hx]
  · intro x p hp
    by_cases hx : bad x = true
    · simpa [C,hx] using hcolbad ⟨x,hx⟩ p (by simpa [t,hx] using hp)
    · simp [C,hx]
  · intro x hx
    simpa [C,hx] using hinjbad ⟨x,hx⟩
  · intro x y hxy hx hy
    simpa [C,hx,hy] using (hU_pw (show (⟨x,hx⟩ : IB) ≠ ⟨y,hy⟩ from
      fun he => hxy (congrArg Subtype.val he))).mono (hUbad ⟨x,hx⟩) (hUbad ⟨y,hy⟩)

set_option maxHeartbeats 1000000 in
/-- Strengthened generic existence with globally embedded nonpreferred
cores, assuming only their original core-level embedding, not initial
full framing injection or disjointness. -/
theorem cdxUltra25_exists_generic_preserve_disjoint_cores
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
    (hInit_core : ∀ x, Disjoint (Set.range (C₀ x).disc.core) (Z_core x))
    (bad : Idx → Bool)
    (hNoBadHits : ∀ x y (u v : ClosedD2), bad x = true → bad y = true →
      (C₀ x).disc.core u = (C₀ y).disc.core v → (x,u) = (y,v)) :
    ∃ G : Extra05EGenericCapFamily b C₀ orient Z_open Z_core,
      ∀ x y (u v : ClosedD2), bad x = true → bad y = true →
        (G.C x).disc.core u = (G.C y).disc.core v → (x,u) = (y,v) := by
  obtain ⟨C,t,ht,hCore,hSub,hCol,hInj,hPw⟩ :=
    cdxUltra25_prethin_disjoint_embedded_cores b C₀ Z_open hBdy_sub_Zopen hBdy_pw
      hInit_lf hInit_open bad hNoBadHits
  obtain ⟨H,hHInj⟩ := cdxUltra25_exists_generic_capFamily_preserve_embedded b C orient Z_open Z_core
    hZopen_cl hZcore_cl hBdy_sub_Zopen hBdy_pw (hInit_lf.subset hSub)
    (fun x u hu => by rw [hCore x]; exact hInit_open x u hu)
    (fun x => by rw [hCore x]; exact hInit_core x)
  let G : Extra05EGenericCapFamily b C₀ orient Z_open Z_core := {
    C := H.C
    r_col := fun x => max (t x) (H.r_col x)
    hr_col := fun x => ⟨(ht x).1.trans (le_max_left _ _), max_lt (ht x).2 (H.hr_col x).2⟩
    sub := fun x => (H.sub x).trans (hSub x)
    collar := fun x p hp => (H.collar x p ((le_max_right _ _).trans hp)).trans
      (hCol x p ((le_max_left _ _).trans hp))
    open_disj := H.open_disj
    core_disj := H.core_disj
    self_tr := H.self_tr
    pair_tr := H.pair_tr
    no_triple := H.no_triple
    self_fin := H.self_fin
    pair_fin := H.pair_fin
    hit_lt_rcol_self := fun x u v hne he => ⟨(H.hit_lt_rcol_self x u v hne he).1.trans_le (le_max_right _ _),
      (H.hit_lt_rcol_self x u v hne he).2.trans_le (le_max_right _ _)⟩
    hit_lt_rcol_pair := fun x y hne u v he => ⟨(H.hit_lt_rcol_pair x y hne u v he).1.trans_le (le_max_right _ _),
      (H.hit_lt_rcol_pair x y hne u v he).2.trans_le (le_max_right _ _)⟩
    lf := H.lf
    enum := H.enum
    enum_inj := H.enum_inj }
  refine ⟨G,fun x y u v hx hy he => ?_⟩
  by_cases hxy : x = y
  · subst y
    exact Prod.ext rfl (hHInj x (hInj x hx) he)
  · exfalso
    exact Set.disjoint_left.mp (hPw x y hxy hx hy)
      (H.sub x ((H.C x).disc.range_core_subset ⟨u,rfl⟩))
      (H.sub y ((H.C y).disc.range_core_subset ⟨v,he.symm⟩))

#print axioms cdxUltra25_prethin_disjoint_embedded_cores
#print axioms cdxUltra25_exists_generic_preserve_disjoint_cores

end Poincare4DModern.Core
