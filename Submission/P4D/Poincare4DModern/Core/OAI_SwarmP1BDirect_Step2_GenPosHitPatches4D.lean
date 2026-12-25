import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_GenPosPatch4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3TriplePoints4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2 — Module 4C-3a: Tower Hit-Patch Collector (`OAI_SwarmP1BDirect_Step2_GenPosHitPatches4D`)

Given a smooth cap `C₁` already transverse to an embedded OAI `Tower` `T`, constructs a finite family
of thinned local `CInfFramedDisc` target patches `E j` and an open safety room `Ω_T ⊇ range C₁.disc.core`
(`P1BStep2HitPatchPack`) such that any bad-DP-eliminated disc `D'` inside `Ω_T` automatically
satisfies `P1BStep2GoodTowerHits orient ⟨D', ...⟩ T Φ_emb`.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

open private cinfFramedDisc_of_global_smooth_l4 from Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Disk_SmoothApprox4D

section GenPosHitPatches

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ### 1. Normal thinning of a `CInfFramedDisc` into an open boundary neighborhood -/

/-- Thins the normal fiber of a regular `CInfFramedDisc` by `scaleV4D ρ` so `range b'.map ⊆ O_bdy`
while preserving `discCoreMap4D` identically and shrinking `range framing`. -/
lemma p1bStep2_thin_cinfFramedDisc_bdy
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} (E : CInfFramedDisc b)
    (hE_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (E.extMap (handleToEuc4 p)) ∘ E.extMap) (handleToEuc4 p)))
    {O_bdy : Set M} (hObdy_o : IsOpen O_bdy)
    (hCore_bdy : ∀ u : ClosedD2, ‖u.1‖ = 1 → E.core u ∈ O_bdy) :
    ∃ (b' : FramedDiskBoundary M K_obs) (E' : CInfFramedDisc b'),
      (∀ u : Euc2, discCoreMap4D E' u = discCoreMap4D E u) ∧
      (∀ u : ClosedD2, E'.core u = E.core u) ∧
      range E'.framing ⊆ range E.framing ∧
      range b'.map ⊆ O_bdy := by
  let S1_4 : Set Euc4 := euc2ProdToEuc4 '' (Metric.sphere (0 : Euc2) 1 ×ˢ {(0 : Euc2)})
  have hS1_cpt : IsCompact S1_4 :=
    ((isCompact_sphere (0 : Euc2) 1).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hS1_pre : S1_4 ⊆ E.extMap ⁻¹' O_bdy := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have h1 := hCore_bdy ⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩ hu1
    rwa [← discCoreMap4D_eq_core E] at h1
  obtain ⟨η, hη_pos, hη_sub⟩ := hS1_cpt.exists_thickening_subset_open
    (hObdy_o.preimage E.contMDiff_extMap.continuous) hS1_pre
  let ρ : ℝ := min 1 (η / 2)
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (half_pos hη_pos)
  have hρ_le1 : ρ ≤ 1 := min_le_left _ _
  let Eρ : Euc4 → M := E.extMap ∘ scaleV4D ρ
  have hEρ_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Eρ := E.contMDiff_extMap.comp (contDiff_scaleV4D ρ).contMDiff
  let shrinkH (p : StandardHandle) : StandardHandle :=
    (p.1, ⟨ρ • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hρ_pos.le]; nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
  have hsh_eq (p : StandardHandle) : scaleV4D ρ (handleToEuc4 p) = handleToEuc4 (shrinkH p) := by
    unfold scaleV4D handleToEuc4 shrinkH; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hEρ_eq_fr (p : StandardHandle) : Eρ (handleToEuc4 p) = E.framing (shrinkH p) := by
    change E.extMap (scaleV4D ρ (handleToEuc4 p)) = _; rw [hsh_eq p, E.extMap_eq]
  have hEρ_bij (p : StandardHandle) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Eρ (handleToEuc4 p)) ∘ Eρ) (handleToEuc4 p)) := by
    have hE_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (E.extMap (scaleV4D ρ (handleToEuc4 p))) ∘ E.extMap) (scaleV4D ρ (handleToEuc4 p)) :=
      (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        E.contMDiff_extMap.contMDiffAt
    have hch := ((contMDiffAt_iff_contDiffAt.mp hE_at).differentiableAt (by simp)).hasFDerivAt.comp
      (handleToEuc4 p) ((contDiff_scaleV4D ρ).differentiable (by simp) _).hasFDerivAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (E.extMap (scaleV4D ρ (handleToEuc4 p))) ∘ E.extMap) ∘
      scaleV4D ρ) (handleToEuc4 p))
    rw [hch.fderiv, hsh_eq p]
    exact (hE_bij (shrinkH p)).comp (scaleV4D_bijective_fderiv hρ_pos.ne' (handleToEuc4 p))
  have hEρ_sub : Eρ '' (handleToEuc4 '' (Set.univ : Set StandardHandle)) ⊆ range E.framing := by
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩; exact ⟨shrinkH p, (hEρ_eq_fr p).symm⟩
  have hBdy_inj : Injective (fun p : attachingRegion => Eρ (handleToEuc4 p.1)) := fun p q hEq => by
    have h1 : b.map ⟨shrinkH p.1, p.2⟩ = b.map ⟨shrinkH q.1, q.2⟩ := by
      rw [← E.agrees_boundary, ← E.agrees_boundary, ← hEρ_eq_fr, ← hEρ_eq_fr]; exact hEq
    have h2 : shrinkH p.1 = shrinkH q.1 := congrArg Subtype.val (b.isEmbedding.injective h1)
    have hp1 : p.1.1 = q.1.1 := by simpa [shrinkH] using congrArg Prod.fst h2
    have hp2 : ρ • p.1.2.1 = ρ • q.1.2.1 := by simpa [shrinkH] using congrArg (fun x : StandardHandle => x.2.1) h2
    exact Subtype.ext (Prod.ext hp1 (Subtype.ext (smul_right_injective Euc2 hρ_pos.ne' hp2)))
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  let b' : FramedDiskBoundary M K_obs :=
    { map := fun p => Eρ (handleToEuc4 p.1)
      isEmbedding := ((hEρ_cd.continuous.comp
        (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)).isClosedEmbedding hBdy_inj).isEmbedding
      disjoint_obstacle := (E.disjoint_K.mono_left hEρ_sub).mono_left (by
        rintro _ ⟨p, rfl⟩; exact ⟨handleToEuc4 p.1, ⟨p.1, mem_univ _, rfl⟩, rfl⟩) }
  let E' : CInfFramedDisc b' :=
    cinfFramedDisc_of_global_smooth_l4 b' Eρ hEρ_cd (fun _ => rfl) (E.disjoint_K.mono_left hEρ_sub) hEρ_bij
  have hCoreEq : ∀ u : Euc2, discCoreMap4D E' u = discCoreMap4D E u := fun u => by
    change E.extMap (scaleV4D ρ (euc2ProdToEuc4 (u, 0))) = E.extMap (euc2ProdToEuc4 (u, 0))
    congr 1; unfold scaleV4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
  refine ⟨b', E', hCoreEq, fun u => by rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core, hCoreEq],
    fun _ ⟨p, hp⟩ => by subst hp; exact ⟨shrinkH p, (hEρ_eq_fr p).symm⟩, ?_⟩
  rintro _ ⟨p, rfl⟩
  have hdist : dist (scaleV4D ρ (handleToEuc4 p.1)) (euc2ProdToEuc4 (p.1.1.1, 0)) < η := by
    rw [dist_eq_norm]; unfold scaleV4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsub := norm_euc2ProdToEuc4_sub_le p.1.1.1 (ρ • p.1.2.1) p.1.1.1 0
    rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg hρ_pos.le] at hsub
    have hle : ρ * ‖p.1.2.1‖ ≤ ρ := by nlinarith [mem_closedBall_zero_iff.mp p.1.2.2]
    have hlt : ρ < η := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη_pos)
    linarith
  exact hη_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1.1, 0), ⟨(p.1.1.1, 0), ⟨p.2, rfl⟩, rfl⟩, hdist⟩)

/-! ### 2. Composable Hit-Patch Pack Structure -/

/-- Composable package of local target discs `(bE, E)` and open safety room `Ω` guaranteeing a
post-elimination property `P_good` for any disc `D'` produced by `p1bStep2_disc_eliminate_bad_self_dp_rel_collar`. -/
structure P1BStep2HitPatchPack (orient : SmoothOrientation4D M)
    {K_obs : Set M} {b₁ : FramedDiskBoundary M K_obs} (C₁ : SmoothCap4D b₁)
    (P_good : ∀ {b_th : FramedDiskBoundary M K_obs} (D' : CInfFramedDisc b_th),
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) →
      Disjoint (D'.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (range b_th.map) → Prop) where
  mE : ℕ
  bE : Fin mE → FramedDiskBoundary M K_obs
  E : ∀ j : Fin mE, CInfFramedDisc (bE j)
  Ω : Set M
  hΩ_open : IsOpen Ω
  hC₁_Ω : range C₁.disc.core ⊆ Ω
  hE_disjB : ∀ j, Disjoint (range (E j).framing) (range b₁.map)
  hC₁_disjBE : ∀ j, Disjoint (range C₁.disc.core) (range (bE j).map)
  hC₁_trE : ∀ j (x y : ClosedD2), C₁.disc.core x = (E j).core y →
    manifoldTransverseSign4D orient (discCoreMap4D C₁.disc) (discCoreMap4D (E j)) x.1 y.1 ≠ 0
  hGood : ∀ {b_th : FramedDiskBoundary M K_obs} (D' : CInfFramedDisc b_th)
      (hD'_bij : ∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p)))
      (hD'_open : Disjoint (D'.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (range b_th.map)),
    range b_th.map ⊆ range b₁.map →
    range D'.framing ⊆ Ω →
    (∀ j, Disjoint (range D'.framing) (range (bE j).map)) →
    (∀ j, ∃ e_E : {p : ClosedD2 × ClosedD2 | C₁.disc.core p.1 = (E j).core p.2} ≃
        {p : ClosedD2 × ClosedD2 | D'.core p.1 = (E j).core p.2},
      ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D (E j)) (e_E p).1.1.1 (e_E p).1.2.1 =
        manifoldTransverseSign4D orient (discCoreMap4D C₁.disc) (discCoreMap4D (E j)) p.1.1.1 p.1.2.1) →
    (∀ j (x₁ x₂ y : ClosedD2), x₁ ≠ x₂ → D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ (E j).core y) →
    P_good D' hD'_bij hD'_open

private def P1BStep2HitPatchPack.mono {orient : SmoothOrientation4D M}
    {K_obs : Set M} {b₁ : FramedDiskBoundary M K_obs} {C₁ : SmoothCap4D b₁}
    {P₁ P₂ : ∀ {b_th : FramedDiskBoundary M K_obs} (D' : CInfFramedDisc b_th),
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) →
      Disjoint (D'.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (range b_th.map) → Prop}
    (A : P1BStep2HitPatchPack orient C₁ P₁)
    (hImp : ∀ {b_th} D' h1 h2, P₁ (b_th := b_th) D' h1 h2 → P₂ (b_th := b_th) D' h1 h2) :
    P1BStep2HitPatchPack orient C₁ P₂ :=
  { A with hGood := fun D' h1 h2 hb hΩ hB he hN => hImp D' h1 h2 (A.hGood D' h1 h2 hb hΩ hB he hN) }

private def P1BStep2HitPatchPack.empty {orient : SmoothOrientation4D M}
    {K_obs : Set M} {b₁ : FramedDiskBoundary M K_obs} (C₁ : SmoothCap4D b₁) :
    P1BStep2HitPatchPack orient C₁ (fun _ _ _ => True) :=
  { mE := 0
    bE := Fin.elim0
    E := fun j => j.elim0
    Ω := Set.univ
    hΩ_open := isOpen_univ
    hC₁_Ω := subset_univ _
    hE_disjB := fun j => j.elim0
    hC₁_disjBE := fun j => j.elim0
    hC₁_trE := fun j => j.elim0
    hGood := fun _ _ _ _ _ _ _ _ => trivial }

private def P1BStep2HitPatchPack.append {orient : SmoothOrientation4D M}
    {K_obs : Set M} {b₁ : FramedDiskBoundary M K_obs} {C₁ : SmoothCap4D b₁}
    {P₁ P₂ : ∀ {b_th : FramedDiskBoundary M K_obs} (D' : CInfFramedDisc b_th),
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) →
      Disjoint (D'.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (range b_th.map) → Prop}
    (A : P1BStep2HitPatchPack orient C₁ P₁)
    (B : P1BStep2HitPatchPack orient C₁ P₂) :
    P1BStep2HitPatchPack orient C₁ (fun D' h1 h2 => P₁ D' h1 h2 ∧ P₂ D' h1 h2) :=
  let pack : Fin (A.mE + B.mE) → Σ b : FramedDiskBoundary M K_obs, CInfFramedDisc b :=
    Fin.addCases (fun i => ⟨A.bE i, A.E i⟩) (fun j => ⟨B.bE j, B.E j⟩)
  { mE := A.mE + B.mE
    bE := fun k => (pack k).1
    E := fun k => (pack k).2
    Ω := A.Ω ∩ B.Ω
    hΩ_open := A.hΩ_open.inter B.hΩ_open
    hC₁_Ω := subset_inter A.hC₁_Ω B.hC₁_Ω
    hE_disjB := fun k => by
      refine Fin.addCases (motive := fun k => Disjoint (range (pack k).2.framing) (range b₁.map))
        (fun i => by dsimp [pack]; rw [Fin.addCases_left]; exact A.hE_disjB i)
        (fun j => by dsimp [pack]; rw [Fin.addCases_right]; exact B.hE_disjB j) k
    hC₁_disjBE := fun k => by
      refine Fin.addCases (motive := fun k => Disjoint (range C₁.disc.core) (range (pack k).1.map))
        (fun i => by dsimp [pack]; rw [Fin.addCases_left]; exact A.hC₁_disjBE i)
        (fun j => by dsimp [pack]; rw [Fin.addCases_right]; exact B.hC₁_disjBE j) k
    hC₁_trE := fun k => by
      refine Fin.addCases (motive := fun k => ∀ (x y : ClosedD2), C₁.disc.core x = (pack k).2.core y →
          manifoldTransverseSign4D orient (discCoreMap4D C₁.disc) (discCoreMap4D (pack k).2) x.1 y.1 ≠ 0)
        (fun i => by dsimp [pack]; rw [Fin.addCases_left]; exact A.hC₁_trE i)
        (fun j => by dsimp [pack]; rw [Fin.addCases_right]; exact B.hC₁_trE j) k
    hGood := fun D' h1 h2 hb hΩ hB he hN =>
      ⟨A.hGood D' h1 h2 hb (hΩ.trans inter_subset_left)
          (fun i => by have h := hB (Fin.castAdd B.mE i); dsimp [pack] at h; rwa [Fin.addCases_left] at h)
          (fun i => by
            have h := he (Fin.castAdd B.mE i)
            have hp : pack (Fin.castAdd B.mE i) = ⟨A.bE i, A.E i⟩ := Fin.addCases_left i
            generalize pack (Fin.castAdd B.mE i) = pk at h hp; subst hp; exact h)
          (fun i => by
            have h := hN (Fin.castAdd B.mE i)
            have hp : pack (Fin.castAdd B.mE i) = ⟨A.bE i, A.E i⟩ := Fin.addCases_left i
            generalize pack (Fin.castAdd B.mE i) = pk at h hp; subst hp; exact h),
       B.hGood D' h1 h2 hb (hΩ.trans inter_subset_right)
          (fun j => by have h := hB (Fin.natAdd A.mE j); dsimp [pack] at h; rwa [Fin.addCases_right] at h)
          (fun j => by
            have h := he (Fin.natAdd A.mE j)
            have hp : pack (Fin.natAdd A.mE j) = ⟨B.bE j, B.E j⟩ := Fin.addCases_right j
            generalize pack (Fin.natAdd A.mE j) = pk at h hp; subst hp; exact h)
          (fun j => by
            have h := hN (Fin.natAdd A.mE j)
            have hp : pack (Fin.natAdd A.mE j) = ⟨B.bE j, B.E j⟩ := Fin.addCases_right j
            generalize pack (Fin.natAdd A.mE j) = pk at h hp; subst hp; exact h)⟩ }

private def P1BStep2HitPatchPack.ofList {orient : SmoothOrientation4D M}
    {K_obs : Set M} {b₁ : FramedDiskBoundary M K_obs} (C₁ : SmoothCap4D b₁)
    {α : Type*} {Q : α → ∀ {b_th : FramedDiskBoundary M K_obs} (D' : CInfFramedDisc b_th),
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) →
      Disjoint (D'.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (range b_th.map) → Prop}
    (packs : ∀ a : α, P1BStep2HitPatchPack orient C₁ (Q a)) :
    ∀ l : List α, P1BStep2HitPatchPack orient C₁ (fun D' h1 h2 => ∀ a ∈ l, Q a D' h1 h2)
  | [] => (P1BStep2HitPatchPack.empty C₁).mono fun _ _ _ _ _ ha => nomatch ha
  | a :: l => ((packs a).append (P1BStep2HitPatchPack.ofList C₁ packs l)).mono fun _ _ _ h b hb => by
      rcases List.mem_cons.mp hb with rfl | hbl
      · exact h.1
      · exact h.2 b hbl

private def P1BStep2HitPatchPack.ofFinite {orient : SmoothOrientation4D M}
    {K_obs : Set M} {b₁ : FramedDiskBoundary M K_obs} (C₁ : SmoothCap4D b₁)
    {α : Type*} [Fintype α]
    {Q : α → ∀ {b_th : FramedDiskBoundary M K_obs} (D' : CInfFramedDisc b_th),
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) →
      Disjoint (D'.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (range b_th.map) → Prop}
    (packs : ∀ a : α, P1BStep2HitPatchPack orient C₁ (Q a)) :
    P1BStep2HitPatchPack orient C₁ (fun D' h1 h2 => ∀ a : α, Q a D' h1 h2) :=
  (P1BStep2HitPatchPack.ofList C₁ packs Finset.univ.toList).mono fun _ _ _ h a =>
    h a (Finset.mem_toList.mpr (Finset.mem_univ a))

/-! ### 3. Finiteness of transverse regular-interior surface hits & single-surface pack -/

/-- Every compact set of transverse regular-interior hits of `C.disc.core` on an embedded
`FramedSurface` `S` is finite. -/
lemma p1bStep2_finite_transverse_surface_hits
    (orient : SmoothOrientation4D M)
    {K_obs : Set M} (hK_obs : IsClosed K_obs)
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    (S : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hImg_sub : S.image ⊆ W_amb)
    (hHit_tr : ∀ u : ClosedD2, C.disc.core u ∈ Φ_emb '' S.image →
      ∃ x ∈ S.sites.regularInterior,
        Φ_emb (S.parametrization x) = C.disc.core u ∧
        p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C.disc) u.1 x ≠ 0) :
    {u : ClosedD2 | C.disc.core u ∈ Φ_emb '' S.image}.Finite := by
  classical
  let K_h : Set ClosedD2 := {u : ClosedD2 | C.disc.core u ∈ Φ_emb '' S.image}
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hS_cpt : IsCompact (Φ_emb '' S.image) :=
    S.isCompact_image.image_of_continuousOn (hΦ_cd.continuousOn.mono hImg_sub)
  have hKh_cpt : IsCompact K_h := (hS_cpt.isClosed.preimage C.disc.core.continuous).isCompact
  have hIsol : ∀ u₀ ∈ K_h, ∃ W : Set ClosedD2, IsOpen W ∧ u₀ ∈ W ∧ W ∩ K_h = {u₀} := by
    intro u₀ hu₀
    obtain ⟨x₀, hx₀_reg, hx₀_eq, hx₀_sgn⟩ := hHit_tr u₀ hu₀
    have hpt_obs : Φ_emb (S.parametrization x₀) ∉ K_obs := by
      rw [hx₀_eq]; exact fun hk => disjoint_left.mp C.disc.disjoint_K ⟨(u₀, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩ hk
    obtain ⟨_, E_x, U_x, hUx_o, hu₀_Ux, hCore0, hCoreInj, _, _, hUx_sub, _, hSign_iff⟩ :=
      p1bStep2_regularInterior_local_framedDisc orient hK_obs isClosed_empty S hW_open hΦ_cd hΦ_inj hΦ_reg
        hImg_sub hx₀_reg hpt_obs (fun h => h)
    have hEq0 : discCoreMap4D C.disc u₀.1 = E_x.core ⟨0, mem_closedBall_self zero_le_one⟩ := by
      rw [discCoreMap4D_eq_core, hCore0, hx₀_eq]
    have hsgnE : manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D E_x) u₀.1 0 ≠ 0 :=
      (hSign_iff (discCoreMap4D C.disc) u₀.1 ⟨0, mem_closedBall_self zero_le_one⟩ hEq0 x₀ hx₀_reg
        (hx₀_eq.trans (hCore0.trans hx₀_eq).symm)).mpr hx₀_sgn
    have hEq0' : discCoreMap4D C.disc u₀.1 = discCoreMap4D E_x 0 := by
      rw [discCoreMap4D_eq_core E_x ⟨0, mem_closedBall_self zero_le_one⟩]; exact hEq0
    have htr0 := (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq0').mp hsgnE
    let ch := chartAt Euc4 (discCoreMap4D C.disc u₀.1)
    have hcd1 : ContDiffAt ℝ ∞ (ch ∘ discCoreMap4D C.disc) u₀.1 :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffOn_chart.contMDiffAt (ch.open_source.mem_nhds (mem_chart_source Euc4 _))).comp u₀.1
          (C.disc.contMDiff_extMap.contMDiffAt.comp u₀.1
            (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contDiffAt.contMDiffAt))
    have hcd2 : ContDiffAt ℝ ∞ (ch ∘ discCoreMap4D E_x) 0 :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffOn_chart.contMDiffAt (ch.open_source.mem_nhds (hEq0' ▸ mem_chart_source Euc4 _))).comp (0 : Euc2)
          (E_x.contMDiff_extMap.contMDiffAt.comp (0 : Euc2)
            (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contDiffAt.contMDiffAt))
    have htr_sup : LinearMap.range (fderiv ℝ (ch ∘ discCoreMap4D C.disc) u₀.1).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (ch ∘ discCoreMap4D E_x) 0).toLinearMap = ⊤ :=
      htr0 hEq0'
    obtain ⟨r_iso, hr_pos, hr_spec⟩ := isolated_transverse_intersection_euc4 hcd1 hcd2 (congrArg ch hEq0') htr_sup
    let ρ_cut : ℝ := min (r_iso / 2) (1 / 2)
    have hρc_pos : 0 < ρ_cut := lt_min (half_pos hr_pos) (by norm_num)
    let K_far : Set M := E_x.core '' {v : ClosedD2 | ρ_cut ≤ ‖v.1‖}
    have hKfar_cpt : IsCompact K_far :=
      (isClosed_le continuous_const continuous_subtype_val.norm).isCompact.image E_x.core.continuous
    have hu₀_nfar : C.disc.core u₀ ∉ K_far := by
      rintro ⟨v, hv, hvEq⟩
      have hv0 : v = ⟨0, mem_closedBall_self zero_le_one⟩ := hCoreInj (hvEq.trans (hx₀_eq.symm.trans hCore0.symm))
      rw [hv0] at hv; simp at hv; linarith
    let V_x : Set M := (U_x \ K_far) ∩ ch.source
    have hVx_open : IsOpen V_x := (hUx_o.sdiff hKfar_cpt.isClosed).inter ch.open_source
    have hu₀_Vx : C.disc.core u₀ ∈ V_x := ⟨⟨hx₀_eq ▸ hu₀_Ux, hu₀_nfar⟩,
      by rw [← discCoreMap4D_eq_core C.disc u₀]; exact mem_chart_source Euc4 _⟩
    let W : Set ClosedD2 := {u : ClosedD2 | u.1 ∈ Metric.ball u₀.1 r_iso ∧ C.disc.core u ∈ V_x}
    have hW_open : IsOpen W :=
      (Metric.isOpen_ball.preimage continuous_subtype_val).inter (hVx_open.preimage C.disc.core.continuous)
    refine ⟨W, hW_open, ⟨mem_ball_self hr_pos, hu₀_Vx⟩, subset_antisymm ?_ (singleton_subset_iff.mpr ⟨⟨mem_ball_self hr_pos, hu₀_Vx⟩, hu₀⟩)⟩
    rintro u ⟨⟨hu_ball, hu_Vx⟩, hu_Kh⟩
    obtain ⟨v, _, hvEq⟩ := hUx_sub ⟨hu_Vx.1.1, hu_Kh⟩
    have hv_lt : ‖v.1‖ < r_iso := by
      by_contra hge; push Not at hge
      have hge' : ρ_cut ≤ ‖v.1‖ := (min_le_left _ _).trans (by linarith)
      exact hu_Vx.1.2 ⟨v, hge', hvEq⟩
    have hchEq : ch (discCoreMap4D C.disc u.1) = ch (discCoreMap4D E_x v.1) := by
      rw [discCoreMap4D_eq_core C.disc u, discCoreMap4D_eq_core E_x v, hvEq]
    have huEq := (hr_spec u.1 hu_ball v.1 (mem_ball_zero_iff.mpr hv_lt) hchEq).1
    exact mem_singleton_iff.mpr (Subtype.ext huEq)
  choose W_u hW_open hu_W hW_eq using hIsol
  obtain ⟨F, hF_cov⟩ := hKh_cpt.elim_finite_subcover (fun u : K_h => W_u u.1 u.2)
    (fun u => hW_open u.1 u.2) (fun u hu => mem_iUnion.mpr ⟨⟨u, hu⟩, hu_W u hu⟩)
  have hSub : K_h ⊆ (F.image Subtype.val : Set ClosedD2) := fun u hu => by
    obtain ⟨a, haF, huWa⟩ := mem_iUnion₂.mp (hF_cov hu)
    have hua : u = a.1 := mem_singleton_iff.mp (hW_eq a.1 a.2 ▸ ⟨huWa, hu⟩)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a, haF, hua.symm⟩)
  exact (Finset.finite_toSet _).subset hSub

/-- Builds a `P1BStep2HitPatchPack` for a single embedded `FramedSurface` `S`. -/
private theorem p1bStep2_surface_hitPatchPack
    (orient : SmoothOrientation4D M)
    {K_obs : Set M} (hK_obs : IsClosed K_obs)
    {b₁ : FramedDiskBoundary M K_obs} (C₁ : SmoothCap4D b₁)
    (S : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hImg_sub : S.image ⊆ W_amb)
    (hBdy_disj : Disjoint (range b₁.map) (Φ_emb '' S.image))
    (hHit_tr : ∀ u : ClosedD2, C₁.disc.core u ∈ Φ_emb '' S.image →
      ∃ x ∈ S.sites.regularInterior,
        Φ_emb (S.parametrization x) = C₁.disc.core u ∧
        p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C₁.disc) u.1 x ≠ 0) :
    Nonempty (P1BStep2HitPatchPack orient C₁
      (fun D' h1 h2 => P1BStep2GoodSurfaceHits orient ⟨D', h1, h2⟩ S Φ_emb)) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  have hHs_fin : {u : ClosedD2 | C₁.disc.core u ∈ Φ_emb '' S.image}.Finite :=
    p1bStep2_finite_transverse_surface_hits orient hK_obs C₁ S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub hHit_tr
  let Y_S : Set M := C₁.disc.core '' {u : ClosedD2 | C₁.disc.core u ∈ Φ_emb '' S.image}
  have hYS_fin : Y_S.Finite := hHs_fin.image _
  have : Fintype Y_S := hYS_fin.fintype
  have hBuild : ∀ y : Y_S, ∃ (bE_y : FramedDiskBoundary M K_obs) (E_y : CInfFramedDisc bE_y) (U_y : Set M),
      IsOpen U_y ∧ y.1 ∈ U_y ∧ Injective E_y.core ∧
      range E_y.core ⊆ Φ_emb '' (S.parametrization '' S.sites.regularInterior) ∧
      U_y ∩ Φ_emb '' S.image ⊆ E_y.core '' {v : ClosedD2 | v.1 ∈ OpenD2} ∧
      Disjoint (range E_y.framing) (range b₁.map) ∧
      Disjoint (range C₁.disc.core) (range bE_y.map) ∧
      (∀ (α : Euc2 → M) (u : Euc2) (v : ClosedD2), α u = E_y.core v →
        ∀ x_v ∈ S.sites.regularInterior, Φ_emb (S.parametrization x_v) = E_y.core v →
          (manifoldTransverseSign4D orient α (discCoreMap4D E_y) u v.1 ≠ 0 ↔
            p1bStep2_surfaceOrientedSign4D orient S Φ_emb α u x_v ≠ 0)) := by
    intro y
    obtain ⟨u_y, hu_y, hu_eq⟩ := y.2
    obtain ⟨x_y, hx_reg, hx_eq, _⟩ := hHit_tr u_y hu_y
    have hxy_y : Φ_emb (S.parametrization x_y) = y.1 := hx_eq.trans hu_eq
    have hpt_obs : Φ_emb (S.parametrization x_y) ∉ K_obs := by
      rw [hx_eq]; exact fun hk => disjoint_left.mp C₁.disc.disjoint_K ⟨(u_y, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩ hk
    let K_av : Set M := range b₁.map ∪ (Y_S \ {y.1})
    have hKav_cl : IsClosed K_av := (isCompact_range b₁.isEmbedding.continuous).isClosed.union (hYS_fin.sdiff.isClosed)
    have hpt_av : Φ_emb (S.parametrization x_y) ∉ K_av := by
      rintro (hb | hy')
      · exact disjoint_left.mp hBdy_disj hb (hx_eq ▸ hu_y)
      · exact hy'.2 hxy_y
    obtain ⟨bE₀, E₀, U_y, hUy_o, hy_Uy, hCore0, hCoreInj, hE₀_bij, hCoreReg, hUy_sub, hDisjAv, hSignIff⟩ :=
      p1bStep2_regularInterior_local_framedDisc orient hK_obs hKav_cl S hW_open hΦ_cd hΦ_inj hΦ_reg
        hImg_sub hx_reg hpt_obs hpt_av
    have hCoreBdy_av : ∀ v : ClosedD2, ‖v.1‖ = 1 → E₀.core v ∈ (range C₁.disc.core)ᶜ := by
      intro v hv1 ⟨u, huEq⟩
      have huHit : C₁.disc.core u ∈ Φ_emb '' S.image := by
        rw [huEq]
        obtain ⟨_, ⟨x, hx, rfl⟩, hEqx⟩ := hCoreReg (mem_range_self v)
        exact ⟨S.parametrization x, mem_image_of_mem _ hx.1.1, hEqx⟩
      have hvY : E₀.core v ∈ Y_S := ⟨u, huHit, huEq⟩
      have hvy : E₀.core v = y.1 := by
        by_contra hne
        exact disjoint_left.mp hDisjAv ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩ (Or.inr ⟨hvY, hne⟩)
      have hv0 : v = ⟨0, mem_closedBall_self zero_le_one⟩ := hCoreInj (hvy.trans (hCore0.trans hxy_y).symm)
      rw [hv0] at hv1; simp at hv1
    obtain ⟨bE_y, E_y, hCoreEq, hCoreEqC, hFrSub, hbE_av⟩ :=
      p1bStep2_thin_cinfFramedDisc_bdy E₀ hE₀_bij (isCompact_range C₁.disc.core.continuous).isClosed.isOpen_compl hCoreBdy_av
    refine ⟨bE_y, E_y, U_y, hUy_o, hxy_y ▸ hy_Uy,
      fun a b h => hCoreInj (by rw [← hCoreEqC a, ← hCoreEqC b]; exact h),
      by rintro _ ⟨v, rfl⟩; rw [hCoreEqC v]; exact hCoreReg (mem_range_self v),
      by rintro z hz; obtain ⟨v, hv, hveq⟩ := hUy_sub hz; exact ⟨v, hv, (hCoreEqC v).trans hveq⟩,
      (hDisjAv.mono_right subset_union_left).mono_left hFrSub,
      disjoint_compl_right.mono_right hbE_av, fun α u v hEq x_v hx_v hx_eq => ?_⟩
    rw [hCoreEqC v] at hEq hx_eq
    have hEqD : discCoreMap4D E_y = discCoreMap4D E₀ := funext hCoreEq
    rw [hEqD]; exact hSignIff α u v hEq x_v hx_v hx_eq
  choose bE_y E_y U_y hUy_o hy_Uy hCoreInj hCoreReg hUy_sub hDisjB₁ hDisjC₁ hSignIff using hBuild
  let eY : Fin (Fintype.card Y_S) ≃ Y_S := (Fintype.equivFin Y_S).symm
  have hS_cpt : IsCompact (Φ_emb '' S.image) :=
    S.isCompact_image.image_of_continuousOn (hΦ_cd.continuousOn.mono hImg_sub)
  let Ω_S : Set M := (Φ_emb '' S.image \ ⋃ y : Y_S, U_y y)ᶜ
  have hΩS_o : IsOpen Ω_S := (hS_cpt.isClosed.sdiff (isOpen_iUnion hUy_o)).isOpen_compl
  have hC₁_ΩS : range C₁.disc.core ⊆ Ω_S := by
    rintro _ ⟨u, rfl⟩ ⟨huS, hnotU⟩
    exact hnotU (mem_iUnion.mpr ⟨⟨C₁.disc.core u, ⟨u, huS, rfl⟩⟩, hy_Uy ⟨C₁.disc.core u, ⟨u, huS, rfl⟩⟩⟩)
  refine ⟨{
    mE := Fintype.card Y_S
    bE := fun j => bE_y (eY j)
    E := fun j => E_y (eY j)
    Ω := Ω_S
    hΩ_open := hΩS_o
    hC₁_Ω := hC₁_ΩS
    hE_disjB := fun j => hDisjB₁ (eY j)
    hC₁_disjBE := fun j => hDisjC₁ (eY j)
    hC₁_trE := fun j x y hEq => by
      have hxS : C₁.disc.core x ∈ Φ_emb '' S.image := by
        rw [hEq]
        obtain ⟨_, ⟨xv, hxv, rfl⟩, hEqx⟩ := hCoreReg (eY j) (mem_range_self y)
        exact ⟨S.parametrization xv, mem_image_of_mem _ hxv.1.1, hEqx⟩
      obtain ⟨xv, hxv_reg, hxv_eq, hxv_sgn⟩ := hHit_tr x hxS
      exact (hSignIff (eY j) (discCoreMap4D C₁.disc) x.1 y (by rw [discCoreMap4D_eq_core]; exact hEq)
        xv hxv_reg (hxv_eq.trans hEq)).mpr hxv_sgn
    hGood := fun {b_th} D' hD'_bij hD'_open hb_sub hD'_Ω _ he_E hNoBad => by
      have hHit_j : ∀ u : ClosedD2, D'.core u ∈ Φ_emb '' S.image →
          ∃ (j : Fin (Fintype.card Y_S)) (v : ClosedD2), D'.core u = (E_y (eY j)).core v := by
        intro u huS
        have huΩ : D'.core u ∈ Ω_S := hD'_Ω ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
        have huU : D'.core u ∈ ⋃ y : Y_S, U_y y := by
          by_contra hnot; exact huΩ ⟨huS, hnot⟩
        obtain ⟨y, hyU⟩ := mem_iUnion.mp huU
        obtain ⟨v, _, hvEq⟩ := hUy_sub y ⟨hyU, huS⟩
        refine ⟨eY.symm y, v, ?_⟩
        have h1 : eY (eY.symm y) = y := eY.apply_symm_apply y
        rw [h1]; exact hvEq.symm
      have hFin_C1E (j : Fin (Fintype.card Y_S)) :
          {p : ClosedD2 × ClosedD2 | C₁.disc.core p.1 = (E_y (eY j)).core p.2}.Finite := by
        have hinj : InjOn Prod.fst {p : ClosedD2 × ClosedD2 | C₁.disc.core p.1 = (E_y (eY j)).core p.2} := by
          intro p hp q hq hfst
          exact Prod.ext hfst (hCoreInj (eY j) (hp.symm.trans ((congrArg C₁.disc.core hfst).trans hq)))
        refine Finite.of_finite_image (hHs_fin.subset ?_) hinj
        rintro _ ⟨p, hp, rfl⟩
        change C₁.disc.core p.1 ∈ Φ_emb '' S.image; rw [hp]
        obtain ⟨_, ⟨xv, hxv, rfl⟩, hEqx⟩ := hCoreReg (eY j) (mem_range_self p.2)
        exact ⟨S.parametrization xv, mem_image_of_mem _ hxv.1.1, hEqx⟩
      refine ⟨?_, fun u huS => ?_⟩
      · let hitSet (j : Fin (Fintype.card Y_S)) : Set ClosedD2 :=
          Prod.fst '' {p : ClosedD2 × ClosedD2 | D'.core p.1 = (E_y (eY j)).core p.2}
        have hfin_u : (⋃ j : Fin (Fintype.card Y_S), hitSet j).Finite := Set.finite_iUnion fun j => by
          obtain ⟨e, _⟩ := he_E j
          have : Finite {p : ClosedD2 × ClosedD2 | C₁.disc.core p.1 = (E_y (eY j)).core p.2} := (hFin_C1E j).to_subtype
          have : Finite {p : ClosedD2 × ClosedD2 | D'.core p.1 = (E_y (eY j)).core p.2} := Finite.of_equiv _ e
          exact (Set.toFinite _).image Prod.fst
        refine hfin_u.subset fun u huS => ?_
        obtain ⟨j, v, hvEq⟩ := hHit_j u huS
        exact mem_iUnion.mpr ⟨j, ⟨(u, v), hvEq, rfl⟩⟩
      · obtain ⟨j, v, hvEq⟩ := hHit_j u huS
        have hu_open : u.1 ∈ OpenD2 := by
          rw [OpenD2, mem_ball_zero_iff]
          by_contra hge
          have hu1 : ‖u.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hge)
          let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
          exact disjoint_left.mp (hDisjB₁ (eY j)) ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
            (hb_sub ⟨q, (hvEq.symm.trans (D'.agrees_boundary q)).symm⟩)
        have hu_uniq : ∀ u' : ClosedD2, D'.core u' = D'.core u → u' = u := fun u' hu' => by
          by_contra hne; exact hNoBad j u' u v hne hu' (hu'.trans hvEq)
        obtain ⟨_, ⟨x, hx_reg, rfl⟩, hx_eq⟩ := hCoreReg (eY j) (mem_range_self v)
        obtain ⟨e, he_sgn⟩ := he_E j
        let qD : {p : ClosedD2 × ClosedD2 | D'.core p.1 = (E_y (eY j)).core p.2} := ⟨(u, v), hvEq⟩
        let p₀ := e.symm qD
        have hEq_sgn := he_sgn p₀; rw [Equiv.apply_symm_apply] at hEq_sgn
        have hp0_sgn : manifoldTransverseSign4D orient (discCoreMap4D C₁.disc) (discCoreMap4D (E_y (eY j))) p₀.1.1.1 p₀.1.2.1 ≠ 0 := by
          have hpS : C₁.disc.core p₀.1.1 ∈ Φ_emb '' S.image := by
            rw [p₀.2]
            obtain ⟨_, ⟨x0, hx0, rfl⟩, hEq0⟩ := hCoreReg (eY j) (mem_range_self p₀.1.2)
            exact ⟨S.parametrization x0, mem_image_of_mem _ hx0.1.1, hEq0⟩
          obtain ⟨x0, hx0_reg, hx0_eq, hx0_sgn⟩ := hHit_tr p₀.1.1 hpS
          exact (hSignIff (eY j) (discCoreMap4D C₁.disc) p₀.1.1.1 p₀.1.2 (by rw [discCoreMap4D_eq_core]; exact p₀.2)
            x0 hx0_reg (hx0_eq.trans p₀.2)).mpr hx0_sgn
        have hD'_sgn : manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D (E_y (eY j))) u.1 v.1 ≠ 0 :=
          hEq_sgn.symm ▸ hp0_sgn
        refine ⟨hu_open, hu_uniq, x, hx_reg, hx_eq.trans hvEq.symm, ?_⟩
        exact (hSignIff (eY j) (discCoreMap4D D') u.1 v (by rw [discCoreMap4D_eq_core]; exact hvEq)
          x hx_reg hx_eq).mp hD'_sgn
  }⟩

/-! ### 4. Recursive Tower Hit-Patch Pack Builder -/

/-- Builds a `P1BStep2HitPatchPack` for an entire embedded OAI `Tower` `T`. -/
theorem p1bStep2_tower_hitPatchPack
    (orient : SmoothOrientation4D M)
    {K_obs : Set M} (hK_obs : IsClosed K_obs)
    {b₁ : FramedDiskBoundary M K_obs} (C₁ : SmoothCap4D b₁)
    (T : Tower) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hT_sub : T.support ⊆ W_amb)
    (hBdy_disj : Disjoint (range b₁.map) (Φ_emb '' T.support))
    (hTransv : ∀ u : ClosedD2, P1BStep2TowerTransvAt orient (discCoreMap4D C₁.disc) u.1 T Φ_emb) :
    Nonempty (P1BStep2HitPatchPack orient C₁
      (fun D' h1 h2 => P1BStep2GoodTowerHits orient ⟨D', h1, h2⟩ T Φ_emb)) := by
  classical
  induction T with
  | terminal c =>
    have hc_cpt : IsCompact (Φ_emb '' c.support) :=
      (isCompact_attachingCircle.image_of_continuousOn c.diffeoOn.cont).image_of_continuousOn
        (hΦ_cd.continuousOn.mono hT_sub)
    exact ⟨{
      mE := 0
      bE := Fin.elim0
      E := fun j => j.elim0
      Ω := (Φ_emb '' c.support)ᶜ
      hΩ_open := hc_cpt.isClosed.isOpen_compl
      hC₁_Ω := by rintro _ ⟨u, rfl⟩ hu; exact hTransv u (by rw [discCoreMap4D_eq_core]; exact hu)
      hE_disjB := fun j => j.elim0
      hC₁_disjBE := fun j => j.elim0
      hC₁_trE := fun j => j.elim0
      hGood := fun D' _ _ _ hD'_Ω _ _ _ =>
        disjoint_left.mpr fun _ ⟨u, hu⟩ hc => by
          subst hu; exact hD'_Ω ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩ hc
    }⟩
  | @attach m r h ih =>
    have hSurf_sub : r.surface.image ⊆ (Tower.attach r h).support := r.body.trans (Tower.stage h)
    obtain ⟨Ps⟩ := p1bStep2_surface_hitPatchPack orient hK_obs C₁ r.surface hW_open hΦ_cd hΦ_inj hΦ_reg
      (hSurf_sub.trans hT_sub) (hBdy_disj.mono_right (image_mono hSurf_sub))
      (fun u hu => by
        have := (hTransv u).1 (by rw [discCoreMap4D_eq_core]; exact hu)
        simpa [discCoreMap4D_eq_core] using this)
    let CapSite := {p : r.surface.sites.sites // m = .partiallyCapped}
    have hCap_sub (q : CapSite) : (r.cap q.1.1).image ⊆ (Tower.attach r h).support :=
      ((r.caps q.2 q.1.2).trans r.nostrict).trans (Tower.stage h)
    have hCap_pack : ∀ q : CapSite, Nonempty (P1BStep2HitPatchPack orient C₁
        (fun D' h1 h2 => P1BStep2GoodSurfaceHits orient ⟨D', h1, h2⟩ (r.cap q.1.1) Φ_emb)) := fun q =>
      p1bStep2_surface_hitPatchPack orient hK_obs C₁ (r.cap q.1.1) hW_open hΦ_cd hΦ_inj hΦ_reg
        ((hCap_sub q).trans hT_sub) (hBdy_disj.mono_right (image_mono (hCap_sub q)))
        (fun u hu => by
          have := (hTransv u).2.1 q.2 q.1.1 q.1.2 (by rw [discCoreMap4D_eq_core]; exact hu)
          simpa [discCoreMap4D_eq_core] using this)
    have hChild_pack : ∀ i : r.Outlet, Nonempty (P1BStep2HitPatchPack orient C₁
        (fun D' h1 h2 => P1BStep2GoodTowerHits orient ⟨D', h1, h2⟩ (h i) Φ_emb)) := fun i =>
      ih i ((Tower.child_subset h i).trans hT_sub)
        (hBdy_disj.mono_right (image_mono (Tower.child_subset h i)))
        (fun u => (hTransv u).2.2 i)
    have : Fintype r.surface.sites.sites := r.surface.sites.finite.fintype
    have : Fintype CapSite := Fintype.ofFinite CapSite
    have : Fintype r.Outlet := Fintype.ofFinite r.Outlet
    let Pc := P1BStep2HitPatchPack.ofFinite C₁ (fun q => Classical.choice (hCap_pack q))
    let Pi := P1BStep2HitPatchPack.ofFinite C₁ (fun i => Classical.choice (hChild_pack i))
    exact ⟨((Ps.append Pc).append Pi).mono fun _ _ _ ⟨⟨hs, hc⟩, hi⟩ =>
      ⟨hs, fun hm p hp => hc ⟨⟨p, hp⟩, hm⟩, hi⟩⟩

end GenPosHitPatches

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_thin_cinfFramedDisc_bdy
#print axioms Poincare4DModern.Core.p1bStep2_finite_transverse_surface_hits
#print axioms Poincare4DModern.Core.p1bStep2_tower_hitPatchPack
